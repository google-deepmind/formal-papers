module

public import PaperLib.Analysis.Distribution.CausalConvolution.Algebra

import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Convergence
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Inductive-Limit Topology and Continuous Operators on $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$

This module equips `Distribution.LeftSupported` ($\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$) with its
canonical locally convex Hausdorff inductive-limit topology, proves universal linear continuity
criteria and continuity of translation and causal convolution operators, establishes uniform left
support thresholds for von Neumann bounded sets, and proves fixed-threshold $L^1_{\mathrm{loc}}$
convergence in both `LeftSupported →L[ℂ] LeftSupported` and `LeftSupported`:

1. **Inductive-limit seminorms and locally convex Hausdorff topology**: `IsInductiveSeminorm`,
   `inductiveSeminormFamily`, `withSeminorms`, `PolynormableSpace ℂ`, `LocallyConvexSpace ℝ`,
   `toDistributionCLM`, `evalCLM`, `T2Space`, and universal linear continuity criteria out of
   `LeftSupported`.
2. **Continuous shift and causal convolution operators**: `shiftCLM`, `convRightCLM`, and
   `convLeftCLM`, together with the von Neumann boundedness left-threshold theorem
   `exists_dsupport_subset_Ici_of_isVonNBounded`.
3. **Compact test-function support bounds and fixed-threshold $L^1_{\mathrm{loc}}$ convergence**:
   `exists_tsupport_subset_Icc_of_isCompact_testFunction`,
   `tendsto_convRightCLM_ofLocallyIntegrable_of_tendsto_l1`,
   `tendsto_convLeftCLM_ofLocallyIntegrable_of_tendsto_l1`, and
   `tendsto_ofLocallyIntegrable_of_tendsto_l1`.

## Main declarations

* `Distribution.LeftSupported.IsInductiveSeminorm`,
  `Distribution.LeftSupported.inductiveSeminormFamily`,
  `Distribution.LeftSupported.withSeminorms`,
  `Distribution.LeftSupported.continuous_seminorm_iff_isInductiveSeminorm`: canonical
  inductive-limit seminorm family and locally convex topology on `LeftSupported`.
* `Distribution.LeftSupported.continuous_linearMap_iff_withSeminorms`,
  `Distribution.LeftSupported.continuous_linearMap_iff_seminorm`,
  `Distribution.LeftSupported.continuous_linearMap_iff`: universal continuity criteria for
  `ℂ`-linear maps out of `LeftSupported`.
* `Distribution.LeftSupported.toDistributionCLM`, `Distribution.LeftSupported.evalCLM`,
  `Distribution.LeftSupported.instT2Space`, `Distribution.LeftSupported.shiftCLM`,
  `Distribution.LeftSupported.convRightCLM`, `Distribution.LeftSupported.convLeftCLM`: continuous
  inclusion, evaluation, shift, and causal convolution operators, and Hausdorff separation.
* `Distribution.LeftSupported.exists_dsupport_subset_Ici_of_isVonNBounded`: every von Neumann
  bounded set in `LeftSupported` has a common left support bound `Ici b`.
* `Distribution.LeftSupported.exists_tsupport_subset_Icc_of_isCompact_testFunction`,
  `Distribution.LeftSupported.tendsto_convRightCLM_ofLocallyIntegrable_of_tendsto_l1`,
  `Distribution.LeftSupported.tendsto_convLeftCLM_ofLocallyIntegrable_of_tendsto_l1`,
  `Distribution.LeftSupported.tendsto_ofLocallyIntegrable_of_tendsto_l1`: compact test-function
  support bounds and fixed-threshold $L^1_{\mathrm{loc}}$ convergence in
  `LeftSupported →L[ℂ] LeftSupported` and `LeftSupported`.

## References

* Ceren Özden, Arran Fernandez, *Unique axiomatisation of fractional integral operators on the
  real line*, arXiv:2608.00021 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter Function LineDeriv MeasureTheory Metric Set
  TopologicalSpace
open scoped BoundedContinuousFunction CompactConvergenceCLM ContDiff Convolution Distributions
  NNReal Pointwise Topology

namespace Distribution.LeftSupported

/-! ### Compact-supremum seminorms on `𝓓'((⊤ : Opens ℝ), ℂ)` -/

private def compactSupSet (K : Compacts 𝓓((⊤ : Opens ℝ), ℝ)) (T : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    Set ℝ :=
  insert 0 ((fun φ ↦ ‖T φ‖) '' (K : Set 𝓓((⊤ : Opens ℝ), ℝ)))

private theorem bddAbove_compactSupSet (K : Compacts 𝓓((⊤ : Opens ℝ), ℝ))
    (T : 𝓓'((⊤ : Opens ℝ), ℂ)) : BddAbove (compactSupSet K T) :=
  ((K.isCompact.image T.continuous.norm).insert 0).bddAbove

private def compactSupSeminorm (K : Compacts 𝓓((⊤ : Opens ℝ), ℝ)) :
    Seminorm ℂ 𝓓'((⊤ : Opens ℝ), ℂ) where
  toFun T := sSup (compactSupSet K T)
  map_zero' := by
    refine le_antisymm (csSup_le (insert_nonempty _ _) ?_)
      (le_csSup (bddAbove_compactSupSet K 0) (mem_insert 0 _))
    rintro x (rfl | ⟨_, -, rfl⟩) <;> simp
  add_le' T S := by
    refine csSup_le (insert_nonempty _ _) ?_
    rintro x (rfl | ⟨φ, hφ, rfl⟩)
    · exact add_nonneg (le_csSup (bddAbove_compactSupSet K T) (mem_insert 0 _))
        (le_csSup (bddAbove_compactSupSet K S) (mem_insert 0 _))
    · exact (norm_add_le (T φ) (S φ)).trans (add_le_add
        (le_csSup (bddAbove_compactSupSet K T) (mem_insert_of_mem _ ⟨φ, hφ, rfl⟩))
        (le_csSup (bddAbove_compactSupSet K S) (mem_insert_of_mem _ ⟨φ, hφ, rfl⟩)))
  neg' T := by congr 1; ext x; simp [compactSupSet]
  smul' c T := by
    refine le_antisymm (csSup_le (insert_nonempty _ _) ?_) ?_
    · rintro x (rfl | ⟨φ, hφ, rfl⟩)
      · exact mul_nonneg (norm_nonneg c) (le_csSup (bddAbove_compactSupSet K T) (mem_insert 0 _))
      · change ‖c * T φ‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (le_csSup (bddAbove_compactSupSet K T) (mem_insert_of_mem _ ⟨φ, hφ, rfl⟩))
          (norm_nonneg c)
    · rcases eq_or_ne c 0 with rfl | hc
      · simp only [norm_zero, zero_mul, zero_smul]
        exact le_csSup (bddAbove_compactSupSet K 0) (mem_insert 0 _)
      · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        rw [← le_div_iff₀' hc_pos]
        refine csSup_le (insert_nonempty _ _) ?_
        rintro x (rfl | ⟨φ, hφ, rfl⟩)
        · rw [le_div_iff₀' hc_pos, mul_zero]
          exact le_csSup (bddAbove_compactSupSet K (c • T)) (mem_insert 0 _)
        · rw [le_div_iff₀' hc_pos]
          have hmem : ‖(c • T) φ‖ ∈ compactSupSet K (c • T) := mem_insert_of_mem _ ⟨φ, hφ, rfl⟩
          simpa [norm_mul] using le_csSup (bddAbove_compactSupSet K (c • T)) hmem

private theorem compactSupSeminorm_lt_iff (K : Compacts 𝓓((⊤ : Opens ℝ), ℝ))
    (T : 𝓓'((⊤ : Opens ℝ), ℂ)) {ε : ℝ} (hε : 0 < ε) :
    compactSupSeminorm K T < ε ↔ ∀ φ ∈ (K : Set 𝓓((⊤ : Opens ℝ), ℝ)), ‖T φ‖ < ε := by
  refine ⟨fun hlt φ hφ ↦ (le_csSup (bddAbove_compactSupSet K T)
    (mem_insert_of_mem _ ⟨φ, hφ, rfl⟩)).trans_lt hlt, fun hall ↦ ?_⟩
  rcases (K : Set 𝓓((⊤ : Opens ℝ), ℝ)).eq_empty_or_nonempty with hemp | hne
  · have hset : compactSupSet K T = {0} := by simp [compactSupSet, hemp]
    change sSup (compactSupSet K T) < ε
    simpa [hset] using hε
  · obtain ⟨φ₀, hφ₀, hmax⟩ := K.isCompact.exists_isMaxOn hne T.continuous.norm.continuousOn
    refine lt_of_le_of_lt (csSup_le (insert_nonempty _ _) ?_) (hall φ₀ hφ₀)
    rintro x (rfl | ⟨φ, hφ, rfl⟩)
    · exact norm_nonneg _
    · exact hmax hφ

private theorem withSeminorms_distribution :
    WithSeminorms (compactSupSeminorm :
      SeminormFamily ℂ 𝓓'((⊤ : Opens ℝ), ℂ) (Compacts 𝓓((⊤ : Opens ℝ), ℝ))) := by
  let q : SeminormFamily ℂ 𝓓'((⊤ : Opens ℝ), ℂ) (Compacts 𝓓((⊤ : Opens ℝ), ℝ)) :=
    compactSupSeminorm
  refine q.withSeminorms_of_nhds (le_antisymm ?_ ?_)
  · refine ((CompactConvergenceCLM.hasBasis_nhds_zero_of_basis
        Metric.nhds_basis_ball).le_basis_iff
      q.addGroupFilterBasis.toFilterBasis.hasBasis).mpr fun U hU ↦ ?_
    obtain ⟨s, r, hr, rfl⟩ := q.basisSets_iff.mp hU
    let Ks : Set 𝓓((⊤ : Opens ℝ), ℝ) := ⋃ K ∈ s, (K : Set 𝓓((⊤ : Opens ℝ), ℝ))
    refine ⟨(Ks, r), ⟨s.isCompact_biUnion fun K _ ↦ K.isCompact, hr⟩, fun T hT ↦ ?_⟩
    dsimp only [id_eq]
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hr fun K hK ↦
      (compactSupSeminorm_lt_iff K T hr).mpr fun φ hφ ↦ ?_
    simpa [mem_ball_zero_iff] using hT φ (mem_biUnion hK hφ)
  · refine (q.addGroupFilterBasis.toFilterBasis.hasBasis.le_basis_iff
      (CompactConvergenceCLM.hasBasis_nhds_zero_of_basis Metric.nhds_basis_ball)).mpr ?_
    rintro ⟨K, r⟩ ⟨hK, hr⟩
    refine ⟨(q ⟨K, hK⟩).ball 0 r, q.basisSets_singleton_mem ⟨K, hK⟩ hr, fun T hT φ hφ ↦ ?_⟩
    dsimp only [id_eq] at hT
    rw [Seminorm.mem_ball_zero] at hT
    simpa [mem_ball_zero_iff] using (compactSupSeminorm_lt_iff ⟨K, hK⟩ T hr).mp hT φ hφ

/-! ### Stage carrier and inductive-limit topology on `LeftSupported` -/

private structure Stage (a : ℝ) where
  val : LeftSupported
  dsupport_subset : dsupport val.toDistribution ⊆ Ici a

private instance (a : ℝ) : Zero (Stage a) :=
  ⟨⟨0, by
    rw [toDistribution_zero, (dsupport_eq_empty_iff (0 : 𝓓'((⊤ : Opens ℝ), ℂ))).2 rfl]
    exact empty_subset _⟩⟩

private instance (a : ℝ) : Add (Stage a) :=
  ⟨fun T S ↦ ⟨T.val + S.val,
    (dsupport_add_subset ⇑T.val.toDistribution ⇑S.val.toDistribution).trans
      (union_subset T.dsupport_subset S.dsupport_subset)⟩⟩

private instance (a : ℝ) : Neg (Stage a) :=
  ⟨fun T ↦ ⟨-T.val,
    (dsupport_subset_dsupport fun _ _ hvan φ hφ ↦ by simp [hvan φ hφ]).trans T.dsupport_subset⟩⟩

private instance (a : ℝ) : Sub (Stage a) := ⟨fun T S ↦ T + -S⟩

private instance (a : ℝ) : SMul ℕ (Stage a) :=
  ⟨fun n T ↦ ⟨n • T.val,
    (dsupport_subset_dsupport fun _ _ hvan φ hφ ↦ by
      change (n • T.val.toDistribution) φ = 0; simp [hvan φ hφ]).trans T.dsupport_subset⟩⟩

private instance (a : ℝ) : SMul ℤ (Stage a) :=
  ⟨fun n T ↦ ⟨n • T.val,
    (dsupport_subset_dsupport fun _ _ hvan φ hφ ↦ by
      change (n • T.val.toDistribution) φ = 0; simp [hvan φ hφ]).trans T.dsupport_subset⟩⟩

private instance (a : ℝ) : SMul ℂ (Stage a) :=
  ⟨fun c T ↦ ⟨c • T.val,
    (dsupport_subset_dsupport fun _ _ hvan φ hφ ↦ by
      change (c • T.val.toDistribution) φ = 0; simp [hvan φ hφ]).trans T.dsupport_subset⟩⟩

private theorem stage_val_injective (a : ℝ) : Injective (Stage.val (a := a)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl

private instance (a : ℝ) : AddCommGroup (Stage a) :=
  (stage_val_injective a).addCommGroup Stage.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ sub_eq_add_neg _ _ |>.symm) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance (a : ℝ) : Module ℂ (Stage a) :=
  (stage_val_injective a).module ℂ
    { toFun := Stage.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

private def stageValLM (a : ℝ) : Stage a →ₗ[ℂ] LeftSupported where
  toFun := Stage.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def stageToDistLM (a : ℝ) : Stage a →ₗ[ℂ] 𝓓'((⊤ : Opens ℝ), ℂ) :=
  toDistributionLM.comp (stageValLM a)

private instance (a : ℝ) : TopologicalSpace (Stage a) :=
  TopologicalSpace.induced (stageToDistLM a) inferInstance

private instance (a : ℝ) : IsTopologicalAddGroup (Stage a) :=
  isTopologicalAddGroup_induced (stageToDistLM a)

/-- A `ℂ`-seminorm `p` on `LeftSupported` is an inductive-limit seminorm if for every left
threshold `a : ℝ`, its restriction to `{T : LeftSupported // dsupport T.toDistribution ⊆ Ici a}` is
continuous for the subspace topology induced from `𝓓'((⊤ : Opens ℝ), ℂ)`. -/
def IsInductiveSeminorm (p : Seminorm ℂ LeftSupported) : Prop :=
  ∀ a : ℝ, Continuous[TopologicalSpace.induced
    (fun T : {T : LeftSupported // dsupport T.toDistribution ⊆ Ici a} ↦ T.val.toDistribution)
    inferInstance, inferInstance] (fun T ↦ p T.val)

/-- Definitional unfolding of `IsInductiveSeminorm`. -/
theorem isInductiveSeminorm_def (p : Seminorm ℂ LeftSupported) :
    IsInductiveSeminorm p =
      ∀ a : ℝ, Continuous[TopologicalSpace.induced
        (fun T : {T : LeftSupported // dsupport T.toDistribution ⊆ Ici a} ↦ T.val.toDistribution)
        inferInstance, inferInstance] (fun T ↦ p T.val) := by rfl

private theorem continuous_stage_iff {X : Type*} [tX : TopologicalSpace X] (a : ℝ)
    (f : LeftSupported → X) :
    Continuous[TopologicalSpace.induced
      (fun T : {T : LeftSupported // dsupport T.toDistribution ⊆ Ici a} ↦ T.val.toDistribution)
      inferInstance, tX] (fun T ↦ f T.val) ↔
      Continuous (fun T : Stage a ↦ f T.val) := by
  rw [continuous_iff_le_induced, continuous_iff_le_induced]
  let e : Stage a ≃ {T : LeftSupported // dsupport T.toDistribution ⊆ Ici a} :=
    { toFun T := ⟨T.val, T.dsupport_subset⟩
      invFun T := ⟨T.val, T.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have h1 : (instTopologicalSpaceStage a : TopologicalSpace (Stage a)) =
      TopologicalSpace.induced e (TopologicalSpace.induced
        (fun T : {T : LeftSupported // dsupport T.toDistribution ⊆ Ici a} ↦ T.val.toDistribution)
        inferInstance) := by
    change TopologicalSpace.induced (stageToDistLM a) inferInstance = _
    rw [induced_compose]
    congr 1
    funext T
    exact toDistributionLM_apply T.val
  constructor
  · intro h
    calc (instTopologicalSpaceStage a : TopologicalSpace (Stage a))
        = TopologicalSpace.induced e (TopologicalSpace.induced
            (fun T : {T : LeftSupported // dsupport T.toDistribution ⊆ Ici a} ↦
              T.val.toDistribution)
            inferInstance) := h1
      _ ≤ TopologicalSpace.induced e
            (TopologicalSpace.induced (fun T ↦ f T.val) tX) := induced_mono h
      _ = TopologicalSpace.induced (fun T : Stage a ↦ f T.val) tX := by
          rw [induced_compose]; rfl
  · intro h
    calc TopologicalSpace.induced
          (fun T : {T : LeftSupported // dsupport T.toDistribution ⊆ Ici a} ↦
            T.val.toDistribution)
          inferInstance
        = TopologicalSpace.induced e.symm
            (instTopologicalSpaceStage a : TopologicalSpace (Stage a)) := by
          rw [h1, induced_compose, induced_compose]; rfl
      _ ≤ TopologicalSpace.induced e.symm
            (TopologicalSpace.induced (fun T : Stage a ↦ f T.val) tX) :=
          induced_mono h
      _ = TopologicalSpace.induced (fun T ↦ f T.val) tX := by
          rw [induced_compose]; rfl

@[simp, grind =]
theorem isInductiveSeminorm_iff (p : Seminorm ℂ LeftSupported) :
    IsInductiveSeminorm p ↔
      ∀ a : ℝ, Continuous
        (fun S : {S : 𝓓'((⊤ : Opens ℝ), ℂ) // dsupport S ⊆ Ici a} ↦
          p ⟨S.val, a, S.property⟩) := by
  rw [isInductiveSeminorm_def]
  refine forall_congr' fun a ↦ (continuous_stage_iff a p).trans ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · let g : {S : 𝓓'((⊤ : Opens ℝ), ℂ) // dsupport S ⊆ Ici a} → Stage a :=
      fun S ↦ ⟨⟨S.val, a, S.property⟩, S.property⟩
    have hg : Continuous g := by
      rw [continuous_induced_rng]
      have hfun : stageToDistLM a ∘ g = Subtype.val :=
        funext fun S ↦ toDistributionLM_apply ⟨S.val, a, S.property⟩
      rw [hfun]
      exact continuous_subtypeVal
    exact hp.comp hg
  · let g : Stage a → {S : 𝓓'((⊤ : Opens ℝ), ℂ) // dsupport S ⊆ Ici a} :=
      fun T ↦ ⟨T.val.toDistribution, T.dsupport_subset⟩
    have hg : Continuous g := by
      rw [continuous_induced_rng]
      have hfun : Subtype.val ∘ g = stageToDistLM a :=
        funext fun T ↦ (toDistributionLM_apply T.val).symm
      rw [hfun]
      exact continuous_induced_dom
    have heq : (fun T : Stage a ↦ p T.val) =
        (fun S : {S : 𝓓'((⊤ : Opens ℝ), ℂ) // dsupport S ⊆ Ici a} ↦
          p ⟨S.val, a, S.property⟩) ∘ g := by
      ext T
      exact congrArg p (toDistribution_injective rfl)
    rw [heq]
    exact hp.comp hg

/-- Canonical family of all inductive-limit `ℂ`-seminorms on `LeftSupported`. -/
def inductiveSeminormFamily :
    SeminormFamily ℂ LeftSupported {p : Seminorm ℂ LeftSupported // IsInductiveSeminorm p} :=
  fun p ↦ p.val

/-- Definitional unfolding of `inductiveSeminormFamily`. -/
theorem inductiveSeminormFamily_def :
    inductiveSeminormFamily =
      fun p : {p : Seminorm ℂ LeftSupported // IsInductiveSeminorm p} ↦ p.val := by rfl

@[simp, grind =]
theorem inductiveSeminormFamily_apply
    (p : {p : Seminorm ℂ LeftSupported // IsInductiveSeminorm p}) :
    inductiveSeminormFamily p = p.val := by rfl

/-- Canonical locally convex inductive-limit topology on `LeftSupported`. -/
instance instTopologicalSpace : TopologicalSpace LeftSupported :=
  inductiveSeminormFamily.moduleFilterBasis.topology

/-- The topology of `LeftSupported` is generated by `inductiveSeminormFamily`. -/
theorem withSeminorms : WithSeminorms inductiveSeminormFamily := ⟨rfl⟩

/-- `LeftSupported` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup LeftSupported :=
  withSeminorms.isTopologicalAddGroup

/-- Canonical right uniform structure on `LeftSupported`. -/
instance instUniformSpace : UniformSpace LeftSupported :=
  IsTopologicalAddGroup.rightUniformSpace LeftSupported

/-- `LeftSupported` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup LeftSupported :=
  isUniformAddGroup_of_addCommGroup

/-- Continuous `ℂ`-scalar multiplication on `LeftSupported`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ LeftSupported :=
  withSeminorms.continuousSMul

/-- Continuous `ℝ`-scalar multiplication on `LeftSupported`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ LeftSupported where
  continuous_smul := by
    have heq : (fun p : ℝ × LeftSupported ↦ p.1 • p.2) =
        fun p : ℝ × LeftSupported ↦ (p.1 : ℂ) • p.2 := by
      ext ⟨r, T⟩ φ; simp [Complex.real_smul]
    rw [heq]
    exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

/-- `LeftSupported` is a polynormable topological vector space over `ℂ`. -/
instance instPolynormableSpace : PolynormableSpace ℂ LeftSupported :=
  withSeminorms.toPolynormableSpace

/-- `LeftSupported` is a locally convex real topological vector space. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ LeftSupported :=
  withSeminorms.toLocallyConvexSpace

private theorem continuous_stageValLM (a : ℝ) : Continuous (stageValLM a) :=
  withSeminorms.continuous_of_continuous_comp (stageValLM a) fun p ↦
    (continuous_stage_iff a p.val).mp (p.property a)

/-- If a family `u i` and target `T` in `LeftSupported` all have distributional support contained in
a common left half-line `Ici a`, then convergence of `(u i).toDistribution → T.toDistribution` in
`𝓓'((⊤ : Opens ℝ), ℂ)` implies `u i → T` in `LeftSupported`. -/
theorem tendsto_of_stage_dsupport (a : ℝ) {ι : Type*} {l : Filter ι} {u : ι → LeftSupported}
    {T : LeftSupported} (hu : ∀ i, dsupport (u i).toDistribution ⊆ Ici a)
    (hT : dsupport T.toDistribution ⊆ Ici a)
    (hlim : Tendsto (fun i ↦ (u i).toDistribution) l (𝓝 T.toDistribution)) :
    Tendsto u l (𝓝 T) := by
  let su : ι → Stage a := fun i ↦ ⟨u i, hu i⟩
  let sT : Stage a := ⟨T, hT⟩
  have hs : Tendsto su l (𝓝 sT) := by
    rw [nhds_induced, tendsto_comap_iff]
    have hT_eq : stageToDistLM a sT = T.toDistribution := toDistributionLM_apply T
    rw [hT_eq]
    exact hlim.congr fun i ↦ (toDistributionLM_apply (u i)).symm
  exact ((continuous_stageValLM a).tendsto sT).comp hs

/-- A `ℂ`-seminorm on `LeftSupported` is continuous if and only if it is an inductive-limit
seminorm. -/
@[simp, grind =]
theorem continuous_seminorm_iff_isInductiveSeminorm (p : Seminorm ℂ LeftSupported) :
    Continuous p ↔ IsInductiveSeminorm p := by
  refine ⟨fun hp a ↦ (continuous_stage_iff a p).mpr (hp.comp (continuous_stageValLM a)),
    fun hp ↦ ?_⟩
  simpa [inductiveSeminormFamily_apply] using withSeminorms.continuous_seminorm ⟨p, hp⟩

/-! ### Universal linear continuity criteria out of `LeftSupported` -/

/-- Universal linear continuity criterion into a `WithSeminorms` `ℂ`-module `Y`. -/
theorem continuous_linearMap_iff_withSeminorms {Y ι : Type*} [AddCommGroup Y] [Module ℂ Y]
    [TopologicalSpace Y] {q : SeminormFamily ℂ Y ι} (hq : WithSeminorms q)
    (L : LeftSupported →ₗ[ℂ] Y) :
    Continuous L ↔
      ∀ (a : ℝ) (i : ι), Continuous[TopologicalSpace.induced
        (fun T : {T : LeftSupported // dsupport T.toDistribution ⊆ Ici a} ↦ T.val.toDistribution)
        inferInstance, inferInstance] (fun T ↦ q i (L T.val)) := by
  rw [hq.continuous_iff_continuous_comp L]
  simp_rw [continuous_seminorm_iff_isInductiveSeminorm, isInductiveSeminorm_def]
  exact ⟨fun h a i ↦ h i a, fun h i a ↦ h a i⟩

/-- Universal linear continuity criterion into a `PolynormableSpace ℂ` via continuous seminorms. -/
theorem continuous_linearMap_iff_seminorm {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    [TopologicalSpace Y] [PolynormableSpace ℂ Y] (L : LeftSupported →ₗ[ℂ] Y) :
    Continuous L ↔
      ∀ (a : ℝ) {q : Seminorm ℂ Y}, Continuous q →
        Continuous[TopologicalSpace.induced
          (fun T : {T : LeftSupported // dsupport T.toDistribution ⊆ Ici a} ↦ T.val.toDistribution)
          inferInstance, inferInstance] (fun T ↦ q (L T.val)) := by
  rw [continuous_linearMap_iff_withSeminorms (PolynormableSpace.withSeminorms ℂ Y) L]
  exact ⟨fun h a q hq ↦ h a ⟨q, hq⟩, fun h a q ↦ h a q.property⟩

/-- Stagewise universal linear continuity criterion out of `LeftSupported` into any
`PolynormableSpace ℂ`. -/
theorem continuous_linearMap_iff {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [PolynormableSpace ℂ Y] (L : LeftSupported →ₗ[ℂ] Y) :
    Continuous L ↔
      ∀ a : ℝ, Continuous[TopologicalSpace.induced
        (fun T : {T : LeftSupported // dsupport T.toDistribution ⊆ Ici a} ↦ T.val.toDistribution)
        inferInstance, inferInstance] (fun T ↦ L T.val) := by
  rw [continuous_linearMap_iff_withSeminorms (PolynormableSpace.withSeminorms ℂ Y) L]
  refine forall_congr' fun a ↦ ?_
  have h1 : (∀ i : {p : Seminorm ℂ Y // Continuous p},
      Continuous[TopologicalSpace.induced
        (fun T : {T : LeftSupported // dsupport T.toDistribution ⊆ Ici a} ↦ T.val.toDistribution)
        inferInstance, inferInstance] (fun T ↦ i.val (L T.val))) ↔
      ∀ i : {p : Seminorm ℂ Y // Continuous p},
        Continuous (i.val.comp (L.comp (stageValLM a))) :=
    forall_congr' fun i ↦ continuous_stage_iff a (fun T ↦ i.val (L T))
  rw [h1, ← (PolynormableSpace.withSeminorms ℂ Y).continuous_iff_continuous_comp
    (L.comp (stageValLM a))]
  exact (continuous_stage_iff a L).symm

/-- Canonical continuous `ℂ`-linear inclusion `LeftSupported →L[ℂ] 𝓓'((⊤ : Opens ℝ), ℂ)`. -/
def toDistributionCLM : LeftSupported →L[ℂ] 𝓓'((⊤ : Opens ℝ), ℂ) where
  toLinearMap := toDistributionLM
  cont := by
    have : PolynormableSpace ℂ 𝓓'((⊤ : Opens ℝ), ℂ) :=
      withSeminorms_distribution.toPolynormableSpace
    change Continuous ⇑toDistributionLM
    rw [continuous_linearMap_iff toDistributionLM]
    intro a
    rw [continuous_stage_iff a toDistributionLM]
    exact continuous_induced_dom

/-- Definitional unfolding of `toDistributionCLM`. -/
theorem toDistributionCLM_def : toDistributionCLM.toLinearMap = toDistributionLM := by rfl

@[simp, grind =]
theorem toDistributionCLM_apply (T : LeftSupported) :
    toDistributionCLM T = T.toDistribution := by
  change toDistributionLM T = T.toDistribution
  exact toDistributionLM_apply T

/-- Continuous `ℂ`-linear evaluation `T ↦ T φ` at a real test function `φ : 𝓓((⊤ : Opens ℝ), ℝ)`.
-/
def evalCLM (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : LeftSupported →L[ℂ] ℂ where
  toFun T := T φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    have heq : (fun T : LeftSupported ↦ T φ) =
        (fun U : 𝓓'((⊤ : Opens ℝ), ℂ) ↦ U φ) ∘ toDistributionCLM :=
      funext fun T ↦ by simp
    rw [heq]
    exact (continuous_eval_const φ).comp toDistributionCLM.continuous

/-- Definitional unfolding of `evalCLM` at `T`. -/
theorem evalCLM_def (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (T : LeftSupported) :
    evalCLM φ T = toDistributionCLM T φ := by
  rw [toDistributionCLM_apply, toDistribution_apply]
  rfl

@[simp, grind =]
theorem evalCLM_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (T : LeftSupported) :
    evalCLM φ T = T φ := by rfl

/-- `LeftSupported` is a Hausdorff (`T2Space`) topological vector space. -/
instance instT2Space : T2Space LeftSupported :=
  T2Space.of_injective_continuous (f := toDistributionCLM)
    (fun _ _ h ↦ toDistribution_injective (by simpa using h)) toDistributionCLM.continuous

/-! ### Continuous shift and causal convolution operators on `LeftSupported` -/

private theorem continuous_of_stage_factor (L : LeftSupported →ₗ[ℂ] LeftSupported)
    (h : ∀ a : ℝ, ∃ (a' : ℝ) (F : 𝓓'((⊤ : Opens ℝ), ℂ) → 𝓓'((⊤ : Opens ℝ), ℂ)),
      Continuous F ∧ ∀ T : LeftSupported, dsupport T.toDistribution ⊆ Ici a →
        dsupport (L T).toDistribution ⊆ Ici a' ∧ (L T).toDistribution = F T.toDistribution) :
    Continuous L := by
  rw [continuous_linearMap_iff L]
  intro a
  rw [continuous_stage_iff a L]
  obtain ⟨a', F, hF, hLF⟩ := h a
  let g : Stage a → Stage a' := fun T ↦ ⟨L T.val, (hLF T.val T.dsupport_subset).1⟩
  have hg : Continuous g := by
    rw [continuous_induced_rng]
    have heq : stageToDistLM a' ∘ g = F ∘ stageToDistLM a := funext fun T ↦ by
      simpa [g, stageToDistLM, stageValLM] using (hLF T.val T.dsupport_subset).2
    rw [heq]
    exact hF.comp continuous_induced_dom
  exact (continuous_stageValLM a').comp hg

/-- Continuous `ℂ`-linear translation operator `T ↦ shift τ T` on `LeftSupported`. -/
def shiftCLM (τ : ℝ) : LeftSupported →L[ℂ] LeftSupported where
  toLinearMap := shift τ
  cont := continuous_of_stage_factor (shift τ) fun a ↦
    ⟨a + τ, (TestFunction.translateCLM (-τ)).precompCompactConvergenceCLM ℂ,
      ContinuousLinearMap.continuous _, fun T hT ↦
        ⟨dsupport_shift_subset_Ici hT τ, shift_def τ T⟩⟩

/-- Definitional unfolding of `shiftCLM`. -/
theorem shiftCLM_def (τ : ℝ) : (shiftCLM τ).toLinearMap = shift τ := by rfl

@[simp, grind =]
theorem shiftCLM_apply (τ : ℝ) (T : LeftSupported) : shiftCLM τ T = shift τ T := by rfl

/-- Continuous `ℂ`-linear right causal convolution operator `T ↦ T * S` on `LeftSupported`. -/
def convRightCLM (S : LeftSupported) : LeftSupported →L[ℂ] LeftSupported where
  toLinearMap := LinearMap.mulRight ℂ S
  cont := by
    obtain ⟨b, hb⟩ := S.exists_dsupport_subset_Ici
    refine continuous_of_stage_factor (LinearMap.mulRight ℂ S) fun a ↦ ?_
    let R1 : 𝓓'((⊤ : Opens ℝ), ℂ) →L[ℝ] 𝓓'((⊤ : Opens ℝ), ℂ) :=
      (convTestPartCLM S.toDistribution hb a Complex.reCLM).precompCompactConvergenceCLM ℂ
    let R2 : 𝓓'((⊤ : Opens ℝ), ℂ) →L[ℝ] 𝓓'((⊤ : Opens ℝ), ℂ) :=
      (convTestPartCLM S.toDistribution hb a Complex.imCLM).precompCompactConvergenceCLM ℂ
    let mulI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mulLeftRight ℝ ℂ Complex.I 1
    let F : 𝓓'((⊤ : Opens ℝ), ℂ) → 𝓓'((⊤ : Opens ℝ), ℂ) :=
      fun U ↦ R1 U + (Distribution.mapCLM mulI) (R2 U)
    have hF : Continuous F :=
      R1.continuous.add ((Distribution.mapCLM mulI).continuous.comp R2.continuous)
    refine ⟨a + b, F, hF, fun T ha ↦ ⟨dsupport_mul_subset_Ici ha hb, ?_⟩⟩
    ext φ
    change (T * S) φ = (R1 T.toDistribution) φ + mulI ((R2 T.toDistribution) φ)
    rw [mul_comm T S, mul_apply_of_subset hb ha φ]
    have hmulI : ∀ z : ℂ, mulI z = Complex.I * z := fun z ↦ by
      simp [mulI]
    rw [hmulI]
    rfl

/-- Definitional unfolding of `convRightCLM`. -/
theorem convRightCLM_def (S : LeftSupported) :
    (convRightCLM S).toLinearMap = LinearMap.mulRight ℂ S := by rfl

@[simp, grind =]
theorem convRightCLM_apply (S T : LeftSupported) : convRightCLM S T = T * S := by rfl

/-- Continuous `ℂ`-linear left causal convolution operator `S ↦ T * S` on `LeftSupported`. -/
def convLeftCLM (T : LeftSupported) : LeftSupported →L[ℂ] LeftSupported where
  toLinearMap := LinearMap.mulLeft ℂ T
  cont := by
    change Continuous ⇑(LinearMap.mulLeft ℂ T)
    have heq : ⇑(LinearMap.mulLeft ℂ T) = ⇑(convRightCLM T) := funext fun S ↦ mul_comm T S
    rw [heq]
    exact (convRightCLM T).continuous

/-- Definitional unfolding of `convLeftCLM`. -/
theorem convLeftCLM_def (T : LeftSupported) :
    (convLeftCLM T).toLinearMap = LinearMap.mulLeft ℂ T := by rfl

@[simp, grind =]
theorem convLeftCLM_apply (T S : LeftSupported) : convLeftCLM T S = T * S := by rfl

/-- Left and right causal convolution operators coincide by commutativity of `LeftSupported`. -/
theorem convLeftCLM_eq_convRightCLM (T : LeftSupported) : convLeftCLM T = convRightCLM T :=
  ContinuousLinearMap.ext fun S ↦ mul_comm T S

/-! ### Uniform left support threshold for von Neumann bounded sets -/

/-- Every von Neumann bounded subset `B ⊆ LeftSupported` has a uniform left support bound `b : ℝ`
such that `dsupport S.toDistribution ⊆ Ici b` for all `S ∈ B`. -/
theorem exists_dsupport_subset_Ici_of_isVonNBounded {B : Set LeftSupported}
    (hB : IsVonNBounded ℂ B) :
    ∃ b : ℝ, ∀ S ∈ B, dsupport S.toDistribution ⊆ Ici b := by
  by_contra! hnot
  have hex : ∀ k : ℕ, ∃ S ∈ B, ∃ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      tsupport (φ : ℝ → ℝ) ⊆ Iio (-(k : ℝ)) ∧ ‖S φ‖ = (k : ℝ) + 1 := fun k ↦ by
    obtain ⟨S, hSB, hnot_sub⟩ := hnot (-(k : ℝ))
    rw [← compl_Iio, subset_compl_iff_disjoint_left,
      ← isVanishingOn_iff_disjoint_dsupport _ isOpen_Iio] at hnot_sub
    have hex_ψ : ∃ ψ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport (ψ : ℝ → ℝ) ⊆ Iio (-(k : ℝ)) ∧ S ψ ≠ 0 := by
      by_contra! hall; exact hnot_sub fun ψ hψ ↦ hall ψ hψ
    obtain ⟨ψ, hψ_supp, hSψ⟩ := hex_ψ
    let c : ℝ := ((k : ℝ) + 1) / ‖S ψ‖
    let φ : 𝓓((⊤ : Opens ℝ), ℝ) := c • ψ
    have hφ_supp : tsupport (φ : ℝ → ℝ) ⊆ Iio (-(k : ℝ)) := by
      have hcoe : (φ : ℝ → ℝ) = fun x ↦ c • ψ x := rfl
      rw [hcoe]
      exact (tsupport_smul_subset_right (fun _ : ℝ ↦ c) (ψ : ℝ → ℝ)).trans hψ_supp
    have hc_pos : 0 < ‖S ψ‖ := norm_pos_iff.mpr hSψ
    have hSφ : ‖S φ‖ = (k : ℝ) + 1 := by
      have hsmul : S φ = (c : ℂ) * S ψ := by
        rw [← toDistribution_apply, ← toDistribution_apply]
        change S.toDistribution (c • ψ) = _
        rw [map_smul, Complex.real_smul]
      rw [hsmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ c)]
      dsimp [c]
      exact div_mul_cancel₀ _ hc_pos.ne'
    exact ⟨S, hSB, φ, hφ_supp, hSφ⟩
  choose S hSB φ hφ_supp hSφ using hex
  have hvan : ∀ (T : LeftSupported) {a : ℝ}, dsupport T.toDistribution ⊆ Ici a →
      ∀ k : ℕ, -a < (k : ℝ) → T (φ k) = 0 := fun T {a} ha k hk ↦ by
    refine map_eq_zero_of_disjoint_dsupport T.toDistribution ?_
    refine Disjoint.mono (hφ_supp k) ha (disjoint_left.mpr fun x hx1 hx2 ↦ ?_)
    linarith [mem_Iio.mp hx1, mem_Ici.mp hx2]
  have hsum_eq : ∀ (T : LeftSupported) {a : ℝ}, dsupport T.toDistribution ⊆ Ici a →
      ∀ N : ℕ, -a < (N : ℝ) →
        ∑' k : ℕ, ‖T (φ k)‖ = ∑ k ∈ Finset.range N, ‖T (φ k)‖ := fun T {_} ha N hN ↦
    tsum_eq_sum fun k hk ↦ by
      have hge : N ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
      simp [hvan T ha k (hN.trans_le (by exact_mod_cast hge))]
  let p : Seminorm ℂ LeftSupported :=
    { toFun T := ∑' k : ℕ, ‖T (φ k)‖
      map_zero' := by simp
      add_le' T₁ T₂ := by
        obtain ⟨a₁, ha₁⟩ := T₁.exists_dsupport_subset_Ici
        obtain ⟨a₂, ha₂⟩ := T₂.exists_dsupport_subset_Ici
        let a := min a₁ a₂
        have h1 : dsupport T₁.toDistribution ⊆ Ici a :=
          ha₁.trans (Ici_subset_Ici.mpr (min_le_left _ _))
        have h2 : dsupport T₂.toDistribution ⊆ Ici a :=
          ha₂.trans (Ici_subset_Ici.mpr (min_le_right _ _))
        have h12 : dsupport (T₁ + T₂).toDistribution ⊆ Ici a :=
          (dsupport_add_subset ⇑T₁.toDistribution ⇑T₂.toDistribution).trans (union_subset h1 h2)
        obtain ⟨N, hN⟩ := exists_nat_gt (-a)
        rw [hsum_eq (T₁ + T₂) h12 N hN, hsum_eq T₁ h1 N hN, hsum_eq T₂ h2 N hN,
          ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ ↦ norm_add_le (T₁ (φ k)) (T₂ (φ k))
      neg' T := by simp
      smul' c T := by
        obtain ⟨a, ha⟩ := T.exists_dsupport_subset_Ici
        have hc : dsupport (c • T).toDistribution ⊆ Ici a :=
          (dsupport_subset_dsupport fun _ _ hvan' ψ hψ ↦ by simp [hvan' ψ hψ]).trans ha
        obtain ⟨N, hN⟩ := exists_nat_gt (-a)
        change ∑' k : ℕ, ‖(c • T) (φ k)‖ = ‖c‖ * ∑' k : ℕ, ‖T (φ k)‖
        rw [hsum_eq (c • T) hc N hN, hsum_eq T ha N hN, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_apply, norm_mul] }
  have hp : IsInductiveSeminorm p := by
    rw [isInductiveSeminorm_iff]
    intro a
    obtain ⟨N, hN⟩ := exists_nat_gt (-a)
    have heq :
        (fun U : {U : 𝓓'((⊤ : Opens ℝ), ℂ) // dsupport U ⊆ Ici a} ↦ p ⟨U.val, a, U.property⟩) =
        fun U ↦ ∑ k ∈ Finset.range N, ‖U.val (φ k)‖ :=
      funext fun U ↦ hsum_eq ⟨U.val, a, U.property⟩ U.property N hN
    rw [heq]
    exact continuous_finsetSum _ fun k _ ↦
      ((continuous_eval_const (φ k)).comp continuous_subtypeVal).norm
  obtain ⟨r, -, hrB⟩ := (withSeminorms.isVonNBounded_iff_seminorm_bounded.mp hB) ⟨p, hp⟩
  obtain ⟨k, hk⟩ := exists_nat_ge r
  obtain ⟨a, ha⟩ := (S k).exists_dsupport_subset_Ici
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (-a)
  let N := max N₀ (k + 1)
  have hN : -a < (N : ℝ) := hN₀.trans_le (by exact_mod_cast le_max_left N₀ (k + 1))
  have hkN : k ∈ Finset.range N :=
    Finset.mem_range.mpr (lt_of_lt_of_le (lt_add_one k) (le_max_right _ _))
  have hle : ‖S k (φ k)‖ ≤ p (S k) := by
    change ‖S k (φ k)‖ ≤ ∑' j : ℕ, ‖S k (φ j)‖
    rw [hsum_eq (S k) ha N hN]
    exact Finset.single_le_sum (f := fun j ↦ ‖S k (φ j)‖) (fun _ _ ↦ norm_nonneg _) hkN
  have hlt : p (S k) < r := hrB (S k) (hSB k)
  linarith [hSφ k]

/-! ### Compact subsets of `𝓓((⊤ : Opens ℝ), ℝ)` and fixed-threshold $L^1_{\mathrm{loc}}$ limits -/

private def upperSupportBound (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ :=
  sSup (insert 0 (tsupport (φ : ℝ → ℝ)))

private theorem zero_le_upperSupportBound (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    0 ≤ upperSupportBound φ :=
  le_csSup (φ.hasCompactSupport.isCompact.insert 0).bddAbove (mem_insert 0 _)

private theorem le_upperSupportBound {φ : 𝓓((⊤ : Opens ℝ), ℝ)} {x : ℝ}
    (hx : x ∈ tsupport (φ : ℝ → ℝ)) : x ≤ upperSupportBound φ :=
  le_csSup (φ.hasCompactSupport.isCompact.insert 0).bddAbove (mem_insert_of_mem _ hx)

private def pointSeriesCLM (x c : ℕ → ℝ) (hx : ∀ m : ℕ, (m : ℝ) ≤ x m) :
    𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] ℝ :=
  have hsum_eq : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), ∀ N : ℕ, upperSupportBound φ < (N : ℝ) →
      ∑' m : ℕ, c m * φ (x m) = ∑ m ∈ Finset.range N, c m * φ (x m) := fun φ N hN ↦
    tsum_eq_sum fun m hm ↦ by
      have hge : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hm)
      have hlt : upperSupportBound φ < x m := (hN.trans_le hge).trans_le (hx m)
      have h0 : φ (x m) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hlt.not_ge (le_upperSupportBound hmem)
      simp [h0]
  TestFunction.mkCLM ℝ (fun φ ↦ ∑' m : ℕ, c m * φ (x m))
    (fun φ ψ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (max (upperSupportBound φ) (upperSupportBound ψ))
      have hNφ : upperSupportBound φ < (N : ℝ) := (le_max_left _ _).trans_lt hN
      have hNψ : upperSupportBound ψ < (N : ℝ) := (le_max_right _ _).trans_lt hN
      have hNadd : upperSupportBound (φ + ψ) < (N : ℝ) := by
        refine lt_of_le_of_lt (csSup_le (insert_nonempty _ _) ?_) hN
        rintro z (rfl | hz)
        · exact (zero_le_upperSupportBound φ).trans (le_max_left _ _)
        · rcases tsupport_add (φ : ℝ → ℝ) (ψ : ℝ → ℝ) hz with h1 | h2
          · exact (le_upperSupportBound h1).trans (le_max_left _ _)
          · exact (le_upperSupportBound h2).trans (le_max_right _ _)
      rw [hsum_eq (φ + ψ) N hNadd, hsum_eq φ N hNφ, hsum_eq ψ N hNψ, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ mul_add (c m) (φ (x m)) (ψ (x m)))
    (fun r φ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (upperSupportBound φ)
      have hNr : upperSupportBound (r • φ) < (N : ℝ) := by
        refine lt_of_le_of_lt (csSup_le (insert_nonempty _ _) ?_) hN
        rintro z (rfl | hz)
        · exact zero_le_upperSupportBound φ
        · have hcoe : ((r • φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) = fun w ↦ r • φ w := rfl
          rw [hcoe] at hz
          exact le_upperSupportBound
            ((tsupport_smul_subset_right (fun _ : ℝ ↦ r) (φ : ℝ → ℝ)) hz)
      rw [hsum_eq (r • φ) N hNr, hsum_eq φ N hN, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        change c m * (r * φ (x m)) = r * (c m * φ (x m)); ring)
    (fun L hL ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (sSup (insert 0 (L : Set ℝ)))
      have heq : ((fun φ : 𝓓((⊤ : Opens ℝ), ℝ) ↦ ∑' m : ℕ, c m * φ (x m)) ∘
          TestFunction.ofSupportedIn hL) =
          fun f : 𝓓^{⊤}_{L}(ℝ, ℝ) ↦
            ∑ m ∈ Finset.range N, c m * (TestFunction.ofSupportedIn hL f) (x m) := by
        ext f
        refine hsum_eq (TestFunction.ofSupportedIn hL f) N ?_
        refine lt_of_le_of_lt (csSup_le (insert_nonempty _ _) ?_) hN
        rintro z (rfl | hz)
        · exact le_csSup (L.isCompact.insert 0).bddAbove (mem_insert 0 _)
        · exact le_csSup (L.isCompact.insert 0).bddAbove
            (mem_insert_of_mem _ (f.tsupport_subset hz))
      rw [heq]
      exact continuous_finsetSum _ fun m _ ↦
        continuous_const.mul ((continuous_eval_const (x m)).comp
          (TestFunction.continuous_ofSupportedIn hL)))

private structure EscapingState where
  test : 𝓓((⊤ : Opens ℝ), ℝ)
  pt : ℝ
  bound : ℝ

private theorem exists_tsupport_subset_Iic_of_isCompact {K : Set 𝓓((⊤ : Opens ℝ), ℝ)}
    (hK : IsCompact K) : ∃ R : ℝ, ∀ φ ∈ K, tsupport (φ : ℝ → ℝ) ⊆ Iic R := by
  by_contra! hnot
  have hstep : ∀ M : ℝ, ∃ p : 𝓓((⊤ : Opens ℝ), ℝ) × ℝ,
      p.1 ∈ K ∧ M < p.2 ∧ p.1 p.2 ≠ 0 := fun M ↦ by
    obtain ⟨φ, hφK, hnot_sub⟩ := hnot M
    have hex_x : ∃ x : ℝ, M < x ∧ φ x ≠ 0 := by
      by_contra! hall
      refine hnot_sub (closure_minimal (fun x hx ↦ ?_) isClosed_Iic)
      by_contra hxM; exact hx (hall x (not_le.mp hxM))
    obtain ⟨x, hxM, hφx⟩ := hex_x
    exact ⟨(φ, x), hφK, hxM, hφx⟩
  let state : ℕ → EscapingState := fun k ↦
    Nat.recOn k ⟨(hstep 0).choose.1, (hstep 0).choose.2, 0⟩ fun _ prev ↦
      let M' := max (prev.bound + 1) (upperSupportBound prev.test)
      ⟨(hstep M').choose.1, (hstep M').choose.2, M'⟩
  let φ : ℕ → 𝓓((⊤ : Opens ℝ), ℝ) := fun k ↦ (state k).test
  let x : ℕ → ℝ := fun k ↦ (state k).pt
  let M : ℕ → ℝ := fun k ↦ (state k).bound
  have hstate_spec : ∀ k : ℕ, φ k ∈ K ∧ M k < x k ∧ φ k (x k) ≠ 0 := by
    intro k
    cases k with
    | zero => exact (hstep 0).choose_spec
    | succ j => exact (hstep (max (M j + 1) (upperSupportBound (φ j)))).choose_spec
  have hM_succ : ∀ k : ℕ, M k + 1 ≤ M (k + 1) ∧ upperSupportBound (φ k) ≤ M (k + 1) :=
    fun k ↦ ⟨le_max_left (M k + 1) (upperSupportBound (φ k)),
      le_max_right (M k + 1) (upperSupportBound (φ k))⟩
  have hM_mono : Monotone M := monotone_nat_of_le_succ fun k ↦ by linarith [(hM_succ k).1]
  have hx_ge : ∀ k : ℕ, (k : ℝ) ≤ x k := fun k ↦ by
    have hkM : (k : ℝ) ≤ M k := by
      induction k with
      | zero => simp [M, state]
      | succ j ih => push_cast; linarith [(hM_succ j).1]
    linarith [(hstate_spec k).2.1]
  have hlower : ∀ {k m : ℕ}, k < m → φ k (x m) = 0 := fun {k m} hkm ↦ by
    have h1 : upperSupportBound (φ k) ≤ M (k + 1) := (hM_succ k).2
    have h2 : M (k + 1) ≤ M m := hM_mono (Nat.succ_le_of_lt hkm)
    have hlt : upperSupportBound (φ k) < x m := by linarith [(hstate_spec m).2.1]
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hlt.not_ge (le_upperSupportBound hmem)
  let cF : (n : ℕ) → ((m : ℕ) → m < n → ℝ) → ℝ := fun n ih ↦
    ((n : ℝ) - ∑ m ∈ (Finset.range n).attach,
      ih m.val (Finset.mem_range.mp m.property) * φ n (x m.val)) / φ n (x n)
  let c : ℕ → ℝ := WellFounded.fix Nat.lt_wfRel.wf cF
  have hc_eq : ∀ k : ℕ,
      c k = ((k : ℝ) - ∑ m ∈ Finset.range k, c m * φ k (x m)) / φ k (x k) := fun k ↦ by
    have hfix := WellFounded.fix_eq Nat.lt_wfRel.wf cF k
    change c k = cF k (fun y _ ↦ c y) at hfix
    rw [hfix]
    dsimp only [cF]
    rw [Finset.sum_attach (Finset.range k) (fun m ↦ c m * φ k (x m))]
  let Λ := pointSeriesCLM x c hx_ge
  have hΛ_apply : ∀ k : ℕ, Λ (φ k) = (k : ℝ) := fun k ↦ by
    change ∑' m : ℕ, c m * φ k (x m) = (k : ℝ)
    rw [tsum_eq_sum (s := Finset.range (k + 1)) fun m hm ↦ by
      have hgt : k < m := Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hm))
      simp [hlower hgt]]
    rw [Finset.sum_range_succ, hc_eq k, div_mul_cancel₀ _ (hstate_spec k).2.2]
    ring
  obtain ⟨B, hB⟩ := (hK.image Λ.continuous).bddAbove
  obtain ⟨k, hk⟩ := exists_nat_gt B
  linarith [hB ⟨φ k, (hstate_spec k).1, hΛ_apply k⟩]

/-- Every compact subset `K ⊆ 𝓓((⊤ : Opens ℝ), ℝ)` has topological supports contained in a single
compact interval `Icc L R`. -/
theorem exists_tsupport_subset_Icc_of_isCompact_testFunction {K : Set 𝓓((⊤ : Opens ℝ), ℝ)}
    (hK : IsCompact K) : ∃ L R : ℝ, ∀ φ ∈ K, tsupport (φ : ℝ → ℝ) ⊆ Icc L R := by
  obtain ⟨R, hR⟩ := exists_tsupport_subset_Iic_of_isCompact hK
  let refl : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓((⊤ : Opens ℝ), ℝ) :=
    TestFunction.reflectCLM (hΩ := by intro _ _; exact Opens.mem_top _)
  obtain ⟨R', hR'⟩ := exists_tsupport_subset_Iic_of_isCompact (hK.image refl.continuous)
  refine ⟨-R', R, fun φ hφ x hx ↦ ⟨?_, hR φ hφ hx⟩⟩
  have hmem : -x ∈ tsupport (refl φ : ℝ → ℝ) := by
    have hcoe : (refl φ : ℝ → ℝ) = (φ : ℝ → ℝ) ∘ Homeomorph.neg ℝ :=
      funext fun u ↦ TestFunction.reflectCLM_apply _ φ u
    rw [hcoe, tsupport_comp_eq_preimage]
    simpa using hx
  linarith [mem_Iic.mp (hR' (refl φ) (mem_image_of_mem refl hφ) hmem)]

private def iterLineDerivCLM (k : ℕ) : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓((⊤ : Opens ℝ), ℝ) :=
  Nat.recOn k (ContinuousLinearMap.id ℝ 𝓓((⊤ : Opens ℝ), ℝ)) fun _ prev ↦
    (TestFunction.lineDerivCLM ℝ (1 : ℝ)).comp prev

private def iteratedDerivBCFCLM (k : ℕ) : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  (TestFunction.toBoundedContinuousFunctionCLM ℝ).comp (iterLineDerivCLM k)

private theorem iteratedDerivBCFCLM_apply (k : ℕ) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (z : ℝ) :
    iteratedDerivBCFCLM k ψ z = iteratedDeriv k (ψ : ℝ → ℝ) z := by
  have hpow : ∀ j (g : 𝓓((⊤ : Opens ℝ), ℝ)),
      iterLineDerivCLM j g = (LineDeriv.lineDerivOp (1 : ℝ))^[j] g := fun j ↦ by
    induction j with
    | zero => intro _; rfl
    | succ m ihm =>
      intro g
      change TestFunction.lineDerivCLM ℝ (1 : ℝ) (iterLineDerivCLM m g) = _
      rw [ihm, Function.iterate_succ_apply']
      rfl
  change (iterLineDerivCLM k ψ) z = _
  rw [hpow, TestFunction.coe_iterate_lineDerivOp_one, iteratedDeriv_eq_iterate]

private theorem isCompact_image2_translateCLM {K : Set 𝓓((⊤ : Opens ℝ), ℝ)}
    (hK : IsCompact K) (a R : ℝ) :
    IsCompact (Set.image2 (fun y φ ↦ TestFunction.translateCLM (-y) φ) (Icc a R) K) := by
  obtain ⟨L₀, R₀, hLR⟩ := exists_tsupport_subset_Icc_of_isCompact_testFunction hK
  let P := ↥(Icc a R ×ˢ K)
  have hP : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_Icc.prod hK)
  let F : P → 𝓓((⊤ : Opens ℝ), ℝ) := fun p ↦ TestFunction.translateCLM (-p.val.1) p.val.2
  have hsupp_F : ∀ p : P, tsupport (F p : ℝ → ℝ) ⊆ Icc (L₀ - R) (R₀ - a) := fun p x hx ↦ by
    have hfun : (F p : ℝ → ℝ) = fun w ↦ p.val.2 (w - (-p.val.1)) :=
      funext fun w ↦ TestFunction.translateCLM_apply (-p.val.1) p.val.2 w
    rw [hfun, TauCeti.tsupport_comp_sub_right] at hx
    have hx' := hLR p.val.2 p.property.2 (by simpa [sub_neg_eq_add] using hx)
    exact ⟨by linarith [hx'.1, p.property.1.2], by linarith [hx'.2, p.property.1.1]⟩
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro p₀
    refine TestFunction.tendsto_of_tendstoUniformly_iteratedFDeriv
      (K := Icc (L₀ - R) (R₀ - a)) isCompact_Icc (subset_univ _) hsupp_F fun k _ ↦ ?_
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    let B := iteratedDerivBCFCLM k
    have hφ₀_uc : UniformContinuous (iteratedDeriv k (p₀.val.2 : ℝ → ℝ)) := by
      have heq : iteratedDeriv k (p₀.val.2 : ℝ → ℝ) =
          ((LineDeriv.lineDerivOp (1 : ℝ))^[k] p₀.val.2 : 𝓓((⊤ : Opens ℝ), ℝ)) := by
        rw [TestFunction.coe_iterate_lineDerivOp_one, iteratedDeriv_eq_iterate]
      rw [heq]
      exact ((LineDeriv.lineDerivOp (1 : ℝ))^[k] p₀.val.2).hasCompactSupport
        |>.uniformContinuous_of_continuous
          ((LineDeriv.lineDerivOp (1 : ℝ))^[k] p₀.val.2).contDiff.continuous
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hφ₀_uc (ε / 2) (half_pos hε)
    have h1 : ∀ᶠ p : P in 𝓝 p₀, dist p.val.1 p₀.val.1 < δ :=
      ((continuous_fst.comp continuous_subtypeVal).tendsto p₀) (Metric.ball_mem_nhds _ hδ)
    have h2 : ∀ᶠ p : P in 𝓝 p₀, ‖B (p.val.2 - p₀.val.2)‖ < ε / 2 := by
      have hc : Continuous (fun p : P ↦ ‖B (p.val.2 - p₀.val.2)‖) :=
        continuous_norm.comp (B.continuous.comp
          ((continuous_snd.comp continuous_subtypeVal).sub
            (continuous_const (y := p₀.val.2))))
      have h0 : (fun p : P ↦ ‖B (p.val.2 - p₀.val.2)‖) p₀ = 0 := by simp
      exact hc.tendsto p₀ (h0 ▸ Iio_mem_nhds (half_pos hε))
    filter_upwards [h1, h2] with p hp1 hp2 x
    rw [iteratedFDeriv_eq_equiv_comp, iteratedFDeriv_eq_equiv_comp, Function.comp_apply,
      Function.comp_apply, (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).isometry.dist_eq]
    have hFp : ∀ q : P, iteratedDeriv k (F q : ℝ → ℝ) x =
        iteratedDeriv k (q.val.2 : ℝ → ℝ) (x + q.val.1) := fun q ↦ by
      have hfun : (F q : ℝ → ℝ) = fun z ↦ (q.val.2 : ℝ → ℝ) (z + q.val.1) :=
        funext fun z ↦ by simp [F, sub_neg_eq_add]
      rw [hfun, iteratedDeriv_comp_add_const]
    rw [hFp p, hFp p₀, dist_comm, Real.dist_eq]
    have hdiff : iteratedDeriv k (p.val.2 : ℝ → ℝ) (x + p.val.1) -
        iteratedDeriv k (p₀.val.2 : ℝ → ℝ) (x + p₀.val.1) =
        B (p.val.2 - p₀.val.2) (x + p.val.1) +
          (iteratedDeriv k (p₀.val.2 : ℝ → ℝ) (x + p.val.1) -
            iteratedDeriv k (p₀.val.2 : ℝ → ℝ) (x + p₀.val.1)) := by
      rw [map_sub, _root_.sub_apply, iteratedDerivBCFCLM_apply,
        iteratedDerivBCFCLM_apply]
      ring
    rw [hdiff]
    have hb1 : |B (p.val.2 - p₀.val.2) (x + p.val.1)| < ε / 2 :=
      (BoundedContinuousFunction.norm_coe_le_norm (B (p.val.2 - p₀.val.2))
        (x + p.val.1)).trans_lt hp2
    have hb2 : |iteratedDeriv k (p₀.val.2 : ℝ → ℝ) (x + p.val.1) -
        iteratedDeriv k (p₀.val.2 : ℝ → ℝ) (x + p₀.val.1)| < ε / 2 := by
      have hd : dist (x + p.val.1) (x + p₀.val.1) < δ := by simpa [dist_add_left] using hp1
      simpa [Real.dist_eq] using hδ_uc hd
    linarith [abs_add_le (B (p.val.2 - p₀.val.2) (x + p.val.1))
      (iteratedDeriv k (p₀.val.2 : ℝ → ℝ) (x + p.val.1) -
        iteratedDeriv k (p₀.val.2 : ℝ → ℝ) (x + p₀.val.1))]
  have himg : Set.image2 (fun y φ ↦ TestFunction.translateCLM (-y) φ) (Icc a R) K = range F := by
    ext ψ
    constructor
    · rintro ⟨y, hy, φ, hφ, rfl⟩
      exact ⟨⟨(y, φ), hy, hφ⟩, rfl⟩
    · rintro ⟨⟨⟨y, φ⟩, hy, hφ⟩, rfl⟩
      exact ⟨y, hy, φ, hφ, rfl⟩
  rw [himg]
  exact isCompact_range hcont

private theorem norm_integral_translatePairing_mul_le {S : LeftSupported} {b a R₀ M : ℝ}
    (hb : dsupport S.toDistribution ⊆ Ici b) {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφR : tsupport (φ : ℝ → ℝ) ⊆ Iic R₀)
    (hM : ∀ y ∈ Icc a (max a (R₀ - b)), ‖S.toDistribution.translatePairing φ (-y)‖ ≤ M)
    {h : ℝ → ℂ} (hh : LocallyIntegrable h volume) (ha : h =ᵐ[volume.restrict (Iio a)] 0) :
    ‖(S * ofLocallyIntegrable h hh ⟨a, ha⟩) φ‖ ≤
      M * ∫ y in Icc a (max a (R₀ - b)), ‖h y‖ := by
  let R := max a (R₀ - b)
  rw [mul_ofLocallyIntegrable_right_apply]
  have hvan_right : ∀ y : ℝ, R < y → S.toDistribution.translatePairing φ (-y) = 0 :=
    fun y hy ↦ by
      have hyR : R₀ - b < y := (le_max_right a (R₀ - b)).trans_lt hy
      let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := TauCeti.translateTestFunction (h := -y) (mapsTo_univ _ _) φ
      rw [S.toDistribution.translatePairing_eq (φ := ψ) fun z ↦
        TauCeti.translateTestFunction_apply _ _ z]
      refine map_eq_zero_of_disjoint_dsupport S.toDistribution ?_
      refine Disjoint.mono_right hb (disjoint_left.mpr fun z hz hzb ↦ ?_)
      have hfun : (ψ : ℝ → ℝ) = fun w ↦ φ (w - (-y)) :=
        funext fun w ↦ TauCeti.translateTestFunction_apply _ _ w
      rw [hfun, TauCeti.tsupport_comp_sub_right] at hz
      have hzR : z + y ≤ R₀ := mem_Iic.mp (hφR (by simpa [sub_neg_eq_add] using hz))
      linarith [mem_Ici.mp hzb]
  have ha' : ∀ᵐ y ∂volume, y < a → h y = 0 := by
    simpa [EventuallyEq, mem_Iio] using (ae_restrict_iff' measurableSet_Iio).mp ha
  have hint_eq : (∫ y, S.toDistribution.translatePairing φ (-y) * h y) =
      ∫ y in Icc a R, S.toDistribution.translatePairing φ (-y) * h y := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [ha'] with y hy_lt
    by_cases hyI : y ∈ Icc a R
    · simp [hyI]
    · rw [indicator_of_notMem hyI]
      rcases lt_or_ge y a with hlt | hge
      · simp [hy_lt hlt]
      · simp [hvan_right y (lt_of_not_ge fun hle ↦ hyI ⟨hge, hle⟩)]
  rw [hint_eq]
  have hh_int : IntegrableOn (fun y ↦ M * ‖h y‖) (Icc a R) volume :=
    (hh.integrableOn_isCompact isCompact_Icc).norm.const_mul M
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine setIntegral_mono_on ?_ hh_int measurableSet_Icc fun y hy ↦ ?_
  · have hcont_tp : Continuous fun y : ℝ ↦ S.toDistribution.translatePairing φ (-y) := by
      have hc1 : ContDiffOn ℝ ∞ (S.toDistribution.translatePairing φ) univ := by
        simpa using S.toDistribution.contDiffOn_translatePairing (V := (⊤ : Opens ℝ)) φ
      exact (contDiffOn_univ.mp hc1).continuous.comp continuous_neg
    exact Integrable.norm ((hh.integrableOn_isCompact isCompact_Icc).bdd_mul (c := M)
      hcont_tp.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Icc hM))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM y hy) (norm_nonneg _)

/-- Fixed-threshold $L^1_{\mathrm{loc}}$ convergence of `convRightCLM` in the bounded-convergence
operator topology of `LeftSupported →L[ℂ] LeftSupported`. -/
theorem tendsto_convRightCLM_ofLocallyIntegrable_of_tendsto_l1 {ι : Type*} {l : Filter ι} {a : ℝ}
    {g : ι → ℝ → ℂ} {g₀ : ℝ → ℂ} (hg : ∀ i, LocallyIntegrable (g i) volume)
    (hg₀ : LocallyIntegrable g₀ volume) (ha : ∀ i, g i =ᵐ[volume.restrict (Iio a)] 0)
    (ha₀ : g₀ =ᵐ[volume.restrict (Iio a)] 0)
    (hconv : ∀ R ≥ a, Tendsto (fun i ↦ ∫ x in Icc a R, ‖g i x - g₀ x‖) l (𝓝 0)) :
    Tendsto (fun i ↦ convRightCLM (ofLocallyIntegrable (g i) (hg i) ⟨a, ha i⟩)) l
      (𝓝 (convRightCLM (ofLocallyIntegrable g₀ hg₀ ⟨a, ha₀⟩))) := by
  have hsub_ae : ∀ i, (g i - g₀) =ᵐ[volume.restrict (Iio a)] 0 := fun i ↦ by
    filter_upwards [ha i, ha₀] with x hx1 hx2; simp [hx1, hx2]
  let H : ι → LeftSupported := fun i ↦
    ofLocallyIntegrable (g i - g₀) ((hg i).sub hg₀) ⟨a, hsub_ae i⟩
  let G₀ : LeftSupported := ofLocallyIntegrable g₀ hg₀ ⟨a, ha₀⟩
  suffices h0 : Tendsto (fun i ↦ convRightCLM (H i)) l (𝓝 0) by
    have heq : (fun i ↦ convRightCLM (ofLocallyIntegrable (g i) (hg i) ⟨a, ha i⟩)) =
        fun i ↦ convRightCLM (H i) + convRightCLM G₀ := by
      ext i S
      simp [H, G₀, ← mul_add, ← ofLocallyIntegrable_add ((hg i).sub hg₀) hg₀ ⟨a, hsub_ae i⟩
        ⟨a, ha₀⟩ ⟨a, by filter_upwards [hsub_ae i, ha₀] with x h1 h2; simp [h1, h2]⟩]
    rw [heq]
    simpa using h0.add_const (convRightCLM G₀)
  rw [(ContinuousLinearMap.hasBasis_nhds_zero_of_basis
    withSeminorms.hasBasis_zero_ball).tendsto_right_iff]
  rintro ⟨B, I, ε⟩ ⟨hB, hε⟩
  obtain ⟨b, hb⟩ := exists_dsupport_subset_Ici_of_isVonNBounded hB
  let q : Seminorm ℂ LeftSupported := I.sup inductiveSeminormFamily
  have hq_ind : IsInductiveSeminorm q :=
    (continuous_seminorm_iff_isInductiveSeminorm q).mp
      (withSeminorms.continuous_finsetSup_seminorm I)
  let z0 : {U : 𝓓'((⊤ : Opens ℝ), ℂ) // dsupport U ⊆ Ici (b + a)} :=
    ⟨0, by rw [(dsupport_eq_empty_iff (0 : 𝓓'((⊤ : Opens ℝ), ℂ))).2 rfl]; exact empty_subset _⟩
  have hq0 : q ⟨z0.val, b + a, z0.property⟩ = 0 := by
    rw [show (⟨z0.val, b + a, z0.property⟩ : LeftSupported) = 0 from
      toDistribution_injective rfl, map_zero]
  have hopen_pre : {U : {U : 𝓓'((⊤ : Opens ℝ), ℂ) // dsupport U ⊆ Ici (b + a)} |
      q ⟨U.val, b + a, U.property⟩ < ε} ∈ 𝓝 z0 :=
    ((isInductiveSeminorm_iff q).mp hq_ind (b + a)).tendsto z0 (hq0.symm ▸ Iio_mem_nhds hε)
  rw [nhds_subtype_eq_comap, mem_comap] at hopen_pre
  obtain ⟨W, hW0, hWsub⟩ := hopen_pre
  obtain ⟨⟨K, δ⟩, ⟨hK, hδ⟩, hKW⟩ :=
    (CompactConvergenceCLM.hasBasis_nhds_zero_of_basis Metric.nhds_basis_ball).mem_iff.mp hW0
  obtain ⟨R₀, hR₀⟩ := exists_tsupport_subset_Iic_of_isCompact hK
  let R := max a (R₀ - b)
  let K' := Set.image2 (fun y φ ↦ TestFunction.translateCLM (-y) φ) (Icc a R) K
  have hK' : IsCompact K' := isCompact_image2_translateCLM hK a R
  obtain ⟨M, hM_pos, hMB⟩ :=
    (withSeminorms_distribution.isVonNBounded_iff_seminorm_bounded.mp
      (hB.image toDistributionCLM)) ⟨K', hK'⟩
  have hlim := (hconv R (le_max_left a (R₀ - b))).const_mul M
  rw [mul_zero] at hlim
  filter_upwards [hlim (Metric.ball_mem_nhds 0 hδ)] with i hi S hSB
  rw [Seminorm.mem_ball_zero]
  have hsupp_SH : dsupport (S * H i).toDistribution ⊆ Ici (b + a) :=
    dsupport_mul_subset_Ici (hb S hSB)
      (dsupport_ofLocallyIntegrable_subset_Ici ((hg i).sub hg₀) ⟨a, hsub_ae i⟩ (hsub_ae i))
  have hSH_W : (S * H i).toDistribution ∈ W := by
    refine hKW fun φ hφK ↦ ?_
    rw [mem_ball_zero_iff, toDistribution_apply]
    have htp_le : ∀ y ∈ Icc a R, ‖S.toDistribution.translatePairing φ (-y)‖ ≤ M := fun y hy ↦ by
      have hψ_mem : TestFunction.translateCLM (-y) φ ∈ K' := mem_image2_of_mem hy hφK
      have htp_eq : S.toDistribution.translatePairing φ (-y) =
          S.toDistribution (TestFunction.translateCLM (-y) φ) :=
        S.toDistribution.translatePairing_eq (φ := TestFunction.translateCLM (-y) φ) fun z ↦
          TestFunction.translateCLM_apply (-y) φ z
      rw [htp_eq]
      exact ((compactSupSeminorm_lt_iff ⟨K', hK'⟩ S.toDistribution hM_pos).mp
        (hMB S.toDistribution ⟨S, hSB, toDistributionCLM_apply S⟩) _ hψ_mem).le
    have hbnd := norm_integral_translatePairing_mul_le (hb S hSB) (hR₀ φ hφK) htp_le
      ((hg i).sub hg₀) (hsub_ae i)
    have hlt : M * ∫ y in Icc a R, ‖g i y - g₀ y‖ < δ := by
      have hi' : |M * ∫ y in Icc a R, ‖g i y - g₀ y‖| < δ := by
        simpa [mem_ball_zero_iff, Real.norm_eq_abs] using hi
      exact (le_abs_self _).trans_lt hi'
    exact hbnd.trans_lt hlt
  let uSH : {U : 𝓓'((⊤ : Opens ℝ), ℂ) // dsupport U ⊆ Ici (b + a)} :=
    ⟨(S * H i).toDistribution, hsupp_SH⟩
  have hq_lt : q ⟨uSH.val, b + a, uSH.property⟩ < ε := hWsub hSH_W
  have heq_SH : (⟨uSH.val, b + a, uSH.property⟩ : LeftSupported) = S * H i :=
    toDistribution_injective rfl
  rwa [heq_SH] at hq_lt

/-- Fixed-threshold $L^1_{\mathrm{loc}}$ convergence of `convLeftCLM` in
`LeftSupported →L[ℂ] LeftSupported`. -/
theorem tendsto_convLeftCLM_ofLocallyIntegrable_of_tendsto_l1 {ι : Type*} {l : Filter ι} {a : ℝ}
    {g : ι → ℝ → ℂ} {g₀ : ℝ → ℂ} (hg : ∀ i, LocallyIntegrable (g i) volume)
    (hg₀ : LocallyIntegrable g₀ volume) (ha : ∀ i, g i =ᵐ[volume.restrict (Iio a)] 0)
    (ha₀ : g₀ =ᵐ[volume.restrict (Iio a)] 0)
    (hconv : ∀ R ≥ a, Tendsto (fun i ↦ ∫ x in Icc a R, ‖g i x - g₀ x‖) l (𝓝 0)) :
    Tendsto (fun i ↦ convLeftCLM (ofLocallyIntegrable (g i) (hg i) ⟨a, ha i⟩)) l
      (𝓝 (convLeftCLM (ofLocallyIntegrable g₀ hg₀ ⟨a, ha₀⟩))) := by
  simp_rw [convLeftCLM_eq_convRightCLM]
  exact tendsto_convRightCLM_ofLocallyIntegrable_of_tendsto_l1 hg hg₀ ha ha₀ hconv

/-- Fixed-threshold $L^1_{\mathrm{loc}}$ convergence into `LeftSupported`: if `g i` and `g₀` vanish
almost everywhere on `Iio a` and `∫ x in Icc a R, ‖g i x - g₀ x‖ → 0` for every `R ≥ a`, then
`ofLocallyIntegrable (g i) → ofLocallyIntegrable g₀` in `LeftSupported`. -/
theorem tendsto_ofLocallyIntegrable_of_tendsto_l1 {ι : Type*} {l : Filter ι} {a : ℝ}
    {g : ι → ℝ → ℂ} {g₀ : ℝ → ℂ} (hg : ∀ i, LocallyIntegrable (g i) volume)
    (hg₀ : LocallyIntegrable g₀ volume) (ha : ∀ i, g i =ᵐ[volume.restrict (Iio a)] 0)
    (ha₀ : g₀ =ᵐ[volume.restrict (Iio a)] 0)
    (hconv : ∀ R ≥ a, Tendsto (fun i ↦ ∫ x in Icc a R, ‖g i x - g₀ x‖) l (𝓝 0)) :
    Tendsto (fun i ↦ ofLocallyIntegrable (g i) (hg i) ⟨a, ha i⟩) l
      (𝓝 (ofLocallyIntegrable g₀ hg₀ ⟨a, ha₀⟩)) := by
  have hop := tendsto_convRightCLM_ofLocallyIntegrable_of_tendsto_l1 hg hg₀ ha ha₀ hconv
  simpa only [Function.comp_def, convRightCLM_apply, one_mul] using
    ((continuous_eval_const (1 : LeftSupported)).tendsto _).comp hop

end Distribution.LeftSupported

end
