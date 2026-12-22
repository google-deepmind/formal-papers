module

public import PaperLib.Probability.StatisticalMechanics.PreModification.Dobrushin
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Local and Global Cylinder Markov Properties and Pre-Modification Witnesses

Local and global cylinder Markov properties (`IsCylinderLocalMarkov`, `IsCylinderGlobalMarkov`)
relative to exterior hypergraph vertex boundaries `H.vertexBoundary`, proof that every
DLR-compatible measure of a locally finite pre-modification specification satisfies
`IsCylinderLocalMarkov`, and concrete positive and separating witnesses on `ℕ → Bool` and
`Fin 3 → Bool` under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsCylinderLocalMarkov`, `ProbabilityTheory.IsCylinderGlobalMarkov`,
  `ProbabilityTheory.IsCylinderGlobalMarkov.isCylinderLocalMarkov`,
  `ProbabilityTheory.isCylinderLocalMarkov_of_isVolDLRCompatible`.
* `ProbabilityTheory.exists_nontrivial_preMod_dobrushin_witness`,
  `ProbabilityTheory.exists_nontrivial_preMod_dlr_markov_witness`,
  `ProbabilityTheory.exists_not_isLocallyFinite_witness`,
  `ProbabilityTheory.exists_not_isPreModWeights_witness`,
  `ProbabilityTheory.exists_not_isCylinderLocalMarkov_witness`.

## References

* Dorota Kepa-Maksymowicz, Yuri Kozitsky, *Uniqueness of Markov random fields with higher-order
  dependencies*, arXiv:2304.11369 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory Hypergraph

namespace ProbabilityTheory

/-! ### Local and global cylinder Markov properties -/

section MarkovProperties

variable {V S : Type*} [MeasurableSpace S]

/-- Local cylinder Markov property with respect to `H`: for every `Λ : Finset V` and
`cylinderEvents (Λ : Set V)`-measurable `A`, `μ[1_A | F_{Λᶜ}] =ᵐ[μ] μ[1_A | F_{∂Λ}]`. -/
def IsCylinderLocalMarkov (H : Hypergraph V) (μ : Measure (V → S)) : Prop :=
  ∀ (Λ : Finset V) (A : Set (V → S)),
    MeasurableSet[cylinderEvents (X := fun _ : V ↦ S) (Λ : Set V)] A →
      μ[A.indicator (1 : (V → S) → ℝ) | cylinderEvents (X := fun _ : V ↦ S) (Λ : Set V)ᶜ] =ᵐ[μ]
        μ[A.indicator 1 | cylinderEvents (X := fun _ : V ↦ S) (H.vertexBoundary (Λ : Set V))]

/-- Definitional unfolding of `IsCylinderLocalMarkov`. -/
lemma isCylinderLocalMarkov_def (H : Hypergraph V) (μ : Measure (V → S)) :
    IsCylinderLocalMarkov H μ ↔
      ∀ (Λ : Finset V) (A : Set (V → S)),
        MeasurableSet[cylinderEvents (X := fun _ : V ↦ S) (Λ : Set V)] A →
          μ[A.indicator (1 : (V → S) → ℝ) |
              cylinderEvents (X := fun _ : V ↦ S) (Λ : Set V)ᶜ] =ᵐ[μ]
            μ[A.indicator 1 |
              cylinderEvents (X := fun _ : V ↦ S) (H.vertexBoundary (Λ : Set V))] := Iff.rfl

/-- Characterization of `IsCylinderLocalMarkov`. -/
@[simp, grind =]
theorem isCylinderLocalMarkov_iff {H : Hypergraph V} {μ : Measure (V → S)} :
    IsCylinderLocalMarkov H μ ↔
      ∀ (Λ : Finset V) (A : Set (V → S)),
        MeasurableSet[cylinderEvents (X := fun _ : V ↦ S) (Λ : Set V)] A →
          μ[A.indicator (1 : (V → S) → ℝ) |
              cylinderEvents (X := fun _ : V ↦ S) (Λ : Set V)ᶜ] =ᵐ[μ]
            μ[A.indicator 1 |
              cylinderEvents (X := fun _ : V ↦ S) (H.vertexBoundary (Λ : Set V))] := Iff.rfl

/-- Global cylinder Markov property with respect to `H`: for every `Δ : Set V` and
`cylinderEvents Δ`-measurable `A`, `μ[1_A | F_{Δᶜ}] =ᵐ[μ] μ[1_A | F_{∂Δ}]`. -/
def IsCylinderGlobalMarkov (H : Hypergraph V) (μ : Measure (V → S)) : Prop :=
  ∀ (Δ : Set V) (A : Set (V → S)),
    MeasurableSet[cylinderEvents (X := fun _ : V ↦ S) Δ] A →
      μ[A.indicator (1 : (V → S) → ℝ) | cylinderEvents (X := fun _ : V ↦ S) Δᶜ] =ᵐ[μ]
        μ[A.indicator 1 | cylinderEvents (X := fun _ : V ↦ S) (H.vertexBoundary Δ)]

/-- Definitional unfolding of `IsCylinderGlobalMarkov`. -/
lemma isCylinderGlobalMarkov_def (H : Hypergraph V) (μ : Measure (V → S)) :
    IsCylinderGlobalMarkov H μ ↔
      ∀ (Δ : Set V) (A : Set (V → S)),
        MeasurableSet[cylinderEvents (X := fun _ : V ↦ S) Δ] A →
          μ[A.indicator (1 : (V → S) → ℝ) | cylinderEvents (X := fun _ : V ↦ S) Δᶜ] =ᵐ[μ]
            μ[A.indicator 1 | cylinderEvents (X := fun _ : V ↦ S) (H.vertexBoundary Δ)] := Iff.rfl

/-- Characterization of `IsCylinderGlobalMarkov`. -/
@[simp, grind =]
theorem isCylinderGlobalMarkov_iff {H : Hypergraph V} {μ : Measure (V → S)} :
    IsCylinderGlobalMarkov H μ ↔
      ∀ (Δ : Set V) (A : Set (V → S)),
        MeasurableSet[cylinderEvents (X := fun _ : V ↦ S) Δ] A →
          μ[A.indicator (1 : (V → S) → ℝ) | cylinderEvents (X := fun _ : V ↦ S) Δᶜ] =ᵐ[μ]
            μ[A.indicator 1 | cylinderEvents (X := fun _ : V ↦ S) (H.vertexBoundary Δ)] := Iff.rfl

/-- Any globally cylinder-Markov measure is locally cylinder-Markov. -/
theorem IsCylinderGlobalMarkov.isCylinderLocalMarkov {H : Hypergraph V} {μ : Measure (V → S)}
    (hμ : IsCylinderGlobalMarkov H μ) : IsCylinderLocalMarkov H μ :=
  fun Λ A hA ↦ hμ (Λ : Set V) A hA

private lemma indicator_one_eq_of_eqOn_cylinderEvents {Δ : Set V} {E : Set (V → S)}
    (hE : MeasurableSet[cylinderEvents (X := fun _ : V ↦ S) Δ] E) {η ζ : V → S}
    (heq : ∀ k ∈ Δ, η k = ζ k) :
    E.indicator (1 : (V → S) → ℝ) η = E.indicator (1 : (V → S) → ℝ) ζ := by
  have hE' : MeasurableSet[MeasurableSpace.comap
      (fun (ξ : V → S) (k : Δ) ↦ ξ k.val) inferInstance] E :=
    cylinderEvents_eq_comap_restrict (Ξ := fun _ : V ↦ S) Δ ▸ hE
  obtain ⟨B, _, rfl⟩ := hE'
  have hr : (fun k : Δ ↦ η k.val) = fun k : Δ ↦ ζ k.val := funext fun k ↦ heq k.val k.property
  exact indicator_const_eq_indicator_const (by simp [mem_preimage, hr])

/-- Every probability measure DLR-compatible with `preModKernel H hH h χ` satisfies
`IsCylinderLocalMarkov H μ`. -/
theorem isCylinderLocalMarkov_of_isVolDLRCompatible {H : Hypergraph V}
    (hH : H.IsLocallyFinite) {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) {χ : Measure S} [IsProbabilityMeasure χ]
    {μ : Measure (V → S)} [IsProbabilityMeasure μ]
    (hμ : IsVolDLRCompatible (preModKernel H hH h χ) μ) :
    IsCylinderLocalMarkov H μ := by
  intro Λ A hA
  have hmk := isMarkovKernel_preModKernel hH hw χ Λ
  obtain ⟨s₀⟩ := nonempty_of_isProbabilityMeasure χ
  have hm_ext : cylinderEvents (X := fun _ : V ↦ S) (Λ : Set V)ᶜ ≤ MeasurableSpace.pi :=
    cylinderEvents_le_pi
  have hm_bdry : cylinderEvents (X := fun _ : V ↦ S) (H.vertexBoundary (Λ : Set V)) ≤
      MeasurableSpace.pi := cylinderEvents_le_pi
  have hm_le : cylinderEvents (X := fun _ : V ↦ S) (H.vertexBoundary (Λ : Set V)) ≤
      cylinderEvents (X := fun _ : V ↦ S) (Λ : Set V)ᶜ :=
    cylinderEvents_mono (H.vertexBoundary_subset_compl _)
  have hA_pi : MeasurableSet A := cylinderEvents_le_pi A hA
  let f : (V → S) → ℝ := A.indicator 1
  have hf_int : Integrable f μ := Integrable.of_bound
    (measurable_const.indicator hA_pi).aestronglyMeasurable 1 (Eventually.of_forall fun ξ ↦ by
      by_cases hξ : ξ ∈ A <;> simp [f, hξ])
  let g : (V → S) → ℝ := fun ξ ↦ (preModKernel H hH h χ Λ ξ).real A
  have hg_m : Measurable g :=
    ENNReal.measurable_toReal.comp ((preModKernel H hH h χ Λ).measurable_coe hA_pi)
  let ω₀ : V → S := fun _ ↦ s₀
  let proj : (V → S) → (V → S) :=
    fun ξ ↦ spliceSet (H.vertexBoundary (Λ : Set V)) (fun d ↦ ξ d.val) ω₀
  have hproj_m :
      Measurable[cylinderEvents (X := fun _ : V ↦ S) (H.vertexBoundary (Λ : Set V))] proj := by
    rw [@measurable_pi_iff]; intro k
    by_cases hk : k ∈ H.vertexBoundary (Λ : Set V)
    · rw [show (fun ξ ↦ proj ξ k) = fun ξ ↦ ξ k from funext fun ξ ↦ spliceSet_of_mem _ _ hk]
      exact measurable_cylinderEvent_apply hk
    · rw [show (fun ξ ↦ proj ξ k) = fun _ ↦ ω₀ k from funext fun ξ ↦ spliceSet_of_notMem _ _ hk]
      exact measurable_const
  have hg_mbdry :
      Measurable[cylinderEvents (X := fun _ : V ↦ S) (H.vertexBoundary (Λ : Set V))] g := by
    rw [show g = g ∘ proj from funext fun ξ ↦ congrArg ENNReal.toReal <|
      (preModKernel_apply_eq_of_eqOn_vertexBoundary hH hw χ Λ (fun k hk ↦ by
        simp [proj, spliceSet_of_mem _ _ hk]) hA).symm]
    exact hg_m.comp hproj_m
  have hg_int_on : ∀ s, IntegrableOn g s μ := fun s ↦ (Integrable.of_bound
    hg_m.aestronglyMeasurable 1 (Eventually.of_forall fun ξ ↦ by
      have := hmk.isProbabilityMeasure ξ
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq
        (by rw [measureReal_def, measure_univ, ENNReal.toReal_one]))).integrableOn
  have hset_eq : ∀ B : Set (V → S),
      MeasurableSet[cylinderEvents (X := fun _ : V ↦ S) (Λ : Set V)ᶜ] B →
      ∫ ξ in B, g ξ ∂μ = ∫ ξ in B, f ξ ∂μ := fun B hB ↦ by
    have hB_pi := hm_ext B hB
    let φ : (V → S) → ℝ := (B ∩ A).indicator 1
    have hdlr := hμ Λ φ (measurable_const.indicator (hB_pi.inter hA_pi))
      ⟨1, fun ξ ↦ by by_cases hξ : ξ ∈ B ∩ A <;> simp [φ, hξ]⟩
    have hlhs : ∫ ξ, φ ξ ∂μ = ∫ ξ in B, f ξ ∂μ := by
      rw [show φ = B.indicator f from funext fun ξ ↦ by
        by_cases h1 : ξ ∈ B <;> by_cases h2 : ξ ∈ A <;> simp [φ, f, h1, h2],
        integral_indicator hB_pi]
    have hrhs : ∫ ξ, (∫ ξ', φ (spliceConfig Λ ξ' ξ) ∂(preModKernel H hH h χ Λ ξ)) ∂μ =
        ∫ ξ in B, g ξ ∂μ := by
      have hinner : ∀ ξ,
          ∫ ξ', φ (spliceConfig Λ ξ' ξ) ∂(preModKernel H hH h χ Λ ξ) = B.indicator g ξ := fun ξ ↦ by
        have hfun : (fun ξ' ↦ φ (spliceConfig Λ ξ' ξ)) =
            fun ξ' ↦ B.indicator (1 : (V → S) → ℝ) ξ * A.indicator 1 ξ' := funext fun ξ' ↦ by
          have hBeq := indicator_one_eq_of_eqOn_cylinderEvents hB fun k hk ↦
            spliceConfig_of_notMem (by simpa using hk) (ξ' := ξ') (ξ := ξ)
          have hAeq := indicator_one_eq_of_eqOn_cylinderEvents hA fun k hk ↦
            spliceConfig_of_mem (Finset.mem_coe.mp hk) (ξ' := ξ') (ξ := ξ)
          have hsp : φ (spliceConfig Λ ξ' ξ) =
              B.indicator (1 : (V → S) → ℝ) (spliceConfig Λ ξ' ξ) *
                A.indicator 1 (spliceConfig Λ ξ' ξ) := by
            by_cases h1 : spliceConfig Λ ξ' ξ ∈ B <;> by_cases h2 : spliceConfig Λ ξ' ξ ∈ A <;>
              simp [φ, h1, h2]
          rw [hsp, hBeq, hAeq]
        have := hmk
        rw [hfun, integral_const_mul, integral_indicator_one hA_pi]
        by_cases hξB : ξ ∈ B <;> simp [g, hξB]
      simp_rw [hinner, integral_indicator hB_pi]
    linarith
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm_ext hf_int (fun s _ _ ↦ hg_int_on s)
    (fun B hB _ ↦ hset_eq B hB)
    (hg_mbdry.mono hm_le le_rfl).stronglyMeasurable.aestronglyMeasurable).symm.trans
    (ae_eq_condExp_of_forall_setIntegral_eq hm_bdry hf_int (fun s _ _ ↦ hg_int_on s)
      (fun B hB _ ↦ hset_eq B (hm_le B hB)) hg_mbdry.stronglyMeasurable.aestronglyMeasurable)

end MarkovProperties


/-! ### Section 6: Non-vacuity and separating witnesses -/

section Witnesses

private noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := ⟨by
  simp only [fairBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two⟩

/-- Infinite 3-uniform locally finite hypergraph witness on `ℕ → Bool`: non-constant weights `h`
satisfying `IsPreModWeights`, `preModDobrushinBound ≤ 1 / 2 < 1`, and `SatisfiesDobrushin`. -/
theorem exists_nontrivial_preMod_dobrushin_witness :
    Nontrivial (ℕ → Bool) ∧
      ∃ (H : Hypergraph ℕ) (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite)
        (h : ↥E(H) → (ℕ → Bool) → ℝ≥0) (m M : ↥E(H) → ℝ≥0)
        (χ : Measure Bool) (_ : IsProbabilityMeasure χ),
        (∀ e : ↥E(H), (H.edgeVertexFinset hfin e).card = 3) ∧
        (∃ e : ↥E(H), ∃ σ σ' : ℕ → Bool, h e σ ≠ h e σ') ∧
        IsPreModWeights H h m M ∧
        (∃ c < 1, ∀ x : ℕ, preModDobrushinBound H hH hfin m M x ≤ c) ∧
        SatisfiesDobrushin (inducedSiteKernel (preModKernel H hH h χ)) := by
  let block : ℕ → Set ℕ := fun n ↦ {3 * n, 3 * n + 1, 3 * n + 2}
  let H : Hypergraph ℕ := ⟨Set.univ, Set.range block, fun _ _ ↦ Set.subset_univ _⟩
  have hbm : ∀ n k, k ∈ block n ↔ k / 3 = n := fun n k ↦ by
    simp only [block, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hH : H.IsLocallyFinite := fun v ↦ (Set.finite_singleton (block (v / 3))).subset
    fun e ⟨⟨n, hn⟩, hv⟩ ↦ by
      rw [← hn] at hv ⊢
      simp [(hbm n v).mp hv]
  have hfin : ∀ e ∈ E(H), e.Finite := fun _ ⟨_, hn⟩ ↦
    hn ▸ ((Set.finite_singleton _).insert _ |>.insert _)
  let h : ↥E(H) → (ℕ → Bool) → ℝ≥0 := fun e σ ↦
    @ite ℝ≥0 (∀ k ∈ e.val, σ k = true) (Classical.propDecidable _) (5 / 4 : ℝ≥0) 1
  let m : ↥E(H) → ℝ≥0 := fun _ ↦ 1; let M : ↥E(H) → ℝ≥0 := fun _ ↦ 5 / 4
  have hw : IsPreModWeights H h m M := by
    refine ⟨fun e ↦ ?_, fun _ ↦ zero_lt_one, fun e σ ↦ ?_⟩
    · have hs : MeasurableSet[cylinderEvents (X := fun _ : ℕ ↦ Bool) e.val]
          {σ : ℕ → Bool | ∀ k ∈ e.val, σ k = true} := by
        rw [show {σ : ℕ → Bool | ∀ k ∈ e.val, σ k = true} =
          ⋂ k ∈ e.val, (fun σ : ℕ → Bool ↦ σ k) ⁻¹' {true} by ext; simp]
        exact MeasurableSet.biInter (hfin e.val e.property).countable fun k hk ↦
          measurable_cylinderEvent_apply hk (measurableSet_singleton true)
      rw [show h e = ({σ : ℕ → Bool | ∀ k ∈ e.val, σ k = true}).indicator (fun _ ↦ (5 / 4 : ℝ≥0)) +
          ({σ : ℕ → Bool | ∀ k ∈ e.val, σ k = true}ᶜ).indicator (fun _ ↦ (1 : ℝ≥0)) from
        funext fun σ ↦ by
          dsimp only [h, Pi.add_apply]; split_ifs with hσ
          · rw [Set.indicator_of_mem hσ, Set.indicator_of_notMem (not_not.mpr hσ), add_zero]
          · rw [Set.indicator_of_notMem hσ, Set.indicator_of_mem hσ, zero_add]]
      exact (Measurable.indicator measurable_const hs).add
        (Measurable.indicator measurable_const hs.compl)
    · dsimp only [h, m, M]; split_ifs
      · exact ⟨NNReal.coe_le_coe.mp (by norm_num), le_rfl⟩
      · exact ⟨le_rfl, NNReal.coe_le_coe.mp (by norm_num)⟩
  have hcard : ∀ e : ↥E(H), (H.edgeVertexFinset hfin e).card = 3 := by
    rintro ⟨e, ⟨n, rfl⟩⟩
    rw [show H.edgeVertexFinset hfin ⟨block n, ⟨n, rfl⟩⟩ = {3 * n, 3 * n + 1, 3 * n + 2} from
      Finset.ext fun k ↦ by simp [H.mem_edgeVertexFinset_iff, block],
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hnc : ∃ e : ↥E(H), ∃ σ σ' : ℕ → Bool, h e σ ≠ h e σ' :=
    ⟨⟨block 0, ⟨0, rfl⟩⟩, fun _ ↦ true, fun _ ↦ false, fun heq ↦ by
      have h1 : h ⟨block 0, ⟨0, rfl⟩⟩ (fun _ ↦ true) = 5 / 4 := by
        dsimp only [h]; split_ifs with h0
        · rfl
        · exact (h0 fun _ _ ↦ rfl).elim
      have h2 : h ⟨block 0, ⟨0, rfl⟩⟩ (fun _ ↦ false) = 1 := by
        dsimp only [h]; split_ifs with h0
        · exact (Bool.false_ne_true (h0 0 (by simp [block]))).elim
        · rfl
      rw [h1, h2] at heq; norm_num at heq⟩
  have hc : ∀ x : ℕ, preModDobrushinBound H hH hfin m M x ≤ (1 / 2 : ℝ) := fun x ↦ by
    have hinc : H.incEdgesSubFinset hH x = {⟨block (x / 3), ⟨x / 3, rfl⟩⟩} := by
      ext ⟨e, ⟨n, rfl⟩⟩
      rw [H.mem_incEdgesSubFinset_iff, Finset.mem_singleton, hbm n x]
      exact ⟨fun hnx ↦ by subst hnx; rfl, fun heq ↦ ((hbm n x).mp <| by
        have := congrArg Subtype.val heq; simp only at this; rw [this]; exact (hbm _ _).mpr rfl)⟩
    rw [preModDobrushinBound_def, hinc, Finset.sum_singleton, hcard, preModLogOsc_def]
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (5 / 4 : ℝ))
    norm_num [m, M] at h1 ⊢; linarith
  exact ⟨inferInstance, H, hH, hfin, h, m, M, fairBoolMeasure, isProbabilityMeasure_fairBoolMeasure,
    hcard, hnc, hw, ⟨1 / 2, by norm_num, hc⟩,
    @satisfiesDobrushin_inducedSiteKernel_preModKernel _ _ _ H hH hfin h m M hw fairBoolMeasure
      isProbabilityMeasure_fairBoolMeasure ⟨1 / 2, by norm_num, hc⟩⟩

/-- Joint non-vacuity witness on `Fin 3 → Bool` with genuine 3-hyperedge `{0, 1, 2}`:
satisfies `IsLocallyFinite`, finite edges, `IsPreModWeights`, `preModDobrushinBound < 1`,
`SatisfiesDobrushin`, `IsVolDLRCompatible`, `IsCylinderLocalMarkov`, and Dobrushin uniqueness. -/
theorem exists_nontrivial_preMod_dlr_markov_witness :
    Nontrivial (Fin 3 → Bool) ∧
      ∃ (H : Hypergraph (Fin 3)) (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite)
        (h : ↥E(H) → (Fin 3 → Bool) → ℝ≥0) (m M : ↥E(H) → ℝ≥0)
        (χ : Measure Bool) (_ : IsProbabilityMeasure χ)
        (μ : Measure (Fin 3 → Bool)) (_ : IsProbabilityMeasure μ),
        IsPreModWeights H h m M ∧
        (∃ c < 1, ∀ x : Fin 3, preModDobrushinBound H hH hfin m M x ≤ c) ∧
        SatisfiesDobrushin (inducedSiteKernel (preModKernel H hH h χ)) ∧
        IsVolDLRCompatible (preModKernel H hH h χ) μ ∧
        IsCylinderLocalMarkov H μ ∧
        ∀ μ' : Measure (Fin 3 → Bool), IsProbabilityMeasure μ' →
          IsVolDLRCompatible (preModKernel H hH h χ) μ' → μ' = μ := by
  let H : Hypergraph (Fin 3) := ⟨Set.univ, {Set.univ}, fun _ _ ↦ Set.subset_univ _⟩
  have hH : H.IsLocallyFinite := fun _ ↦ Set.toFinite _
  have hfin : ∀ e ∈ E(H), e.Finite := fun _ _ ↦ Set.toFinite _
  let h : ↥E(H) → (Fin 3 → Bool) → ℝ≥0 := fun _ σ ↦
    @ite ℝ≥0 (σ 0 = true ∧ σ 1 = true ∧ σ 2 = true) (Classical.propDecidable _) (5 / 4 : ℝ≥0) 1
  let m : ↥E(H) → ℝ≥0 := fun _ ↦ 1; let M : ↥E(H) → ℝ≥0 := fun _ ↦ 5 / 4
  have hw : IsPreModWeights H h m M := by
    refine ⟨fun e ↦ ?_, fun _ ↦ zero_lt_one, fun e σ ↦ ?_⟩
    · have hs : MeasurableSet[cylinderEvents (X := fun _ : Fin 3 ↦ Bool) e.val]
          {σ : Fin 3 → Bool | σ 0 = true ∧ σ 1 = true ∧ σ 2 = true} := by
        rw [show e.val = Set.univ from e.property, cylinderEvents_univ,
          show {σ : Fin 3 → Bool | σ 0 = true ∧ σ 1 = true ∧ σ 2 = true} =
            ((fun σ : Fin 3 → Bool ↦ σ 0) ⁻¹' {true}) ∩
              (((fun σ : Fin 3 → Bool ↦ σ 1) ⁻¹' {true}) ∩
                ((fun σ : Fin 3 → Bool ↦ σ 2) ⁻¹' {true})) by ext; simp]
        exact (measurable_pi_apply (0 : Fin 3) (measurableSet_singleton true)).inter
          ((measurable_pi_apply (1 : Fin 3) (measurableSet_singleton true)).inter
            (measurable_pi_apply (2 : Fin 3) (measurableSet_singleton true)))
      rw [show h e = ({σ : Fin 3 → Bool | σ 0 = true ∧ σ 1 = true ∧ σ 2 = true}).indicator
          (fun _ ↦ (5 / 4 : ℝ≥0)) +
          ({σ : Fin 3 → Bool | σ 0 = true ∧ σ 1 = true ∧ σ 2 = true}ᶜ).indicator
            (fun _ ↦ (1 : ℝ≥0)) from
        funext fun σ ↦ by
          dsimp only [h, Pi.add_apply]; split_ifs with hσ
          · rw [Set.indicator_of_mem hσ, Set.indicator_of_notMem (not_not.mpr hσ), add_zero]
          · rw [Set.indicator_of_notMem hσ, Set.indicator_of_mem hσ, zero_add]]
      exact (Measurable.indicator measurable_const hs).add
        (Measurable.indicator measurable_const hs.compl)
    · dsimp only [h, m, M]; split_ifs
      · exact ⟨NNReal.coe_le_coe.mp (by norm_num), le_rfl⟩
      · exact ⟨le_rfl, NNReal.coe_le_coe.mp (by norm_num)⟩
  have hc : ∀ x : Fin 3, preModDobrushinBound H hH hfin m M x ≤ (1 / 2 : ℝ) := fun x ↦ by
    let e₀ : ↥E(H) := ⟨Set.univ, rfl⟩
    have hinc : H.incEdgesSubFinset hH x = {e₀} := by
      ext ⟨e, he⟩; simp [H.mem_incEdgesSubFinset_iff, Set.mem_singleton_iff.mp he, e₀]
    have hcard : (H.edgeVertexFinset hfin e₀).card = 3 := by
      rw [show H.edgeVertexFinset hfin e₀ = Finset.univ from Finset.ext fun k ↦ by
        simp [H.mem_edgeVertexFinset_iff, e₀], Finset.card_fin]
    rw [preModDobrushinBound_def, hinc, Finset.sum_singleton, hcard, preModLogOsc_def]
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (5 / 4 : ℝ))
    norm_num [m, M] at h1 ⊢; linarith
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let μ := preModKernel H hH h fairBoolMeasure Finset.univ (fun _ ↦ false)
  have hmk_univ := isMarkovKernel_preModKernel hH hw fairBoolMeasure Finset.univ
  have hμ_prob : IsProbabilityMeasure μ := hmk_univ.isProbabilityMeasure _
  have hμ_dlr : IsVolDLRCompatible (preModKernel H hH h fairBoolMeasure) μ := by
    rw [isVolDLRCompatible_iff]
    intro Γ g hg ⟨M₀, hM₀⟩
    have hmk_Γ := isMarkovKernel_preModKernel hH hw fairBoolMeasure Γ
    have hbind := preModKernel_bind_eq hH hw fairBoolMeasure (Finset.subset_univ Γ) (fun _ ↦ false)
    have hinner : ∀ ξ : Fin 3 → Bool,
        ∫ ξ', g (spliceConfig Γ ξ' ξ) ∂(preModKernel H hH h fairBoolMeasure Γ ξ) =
          ∫ ξ', g ξ' ∂(preModKernel H hH h fairBoolMeasure Γ ξ) := fun ξ ↦ by
      have hm_sp : Measurable (fun ξ' : Fin 3 → Bool ↦ spliceConfig Γ ξ' ξ) :=
        (measurable_uncurry_spliceConfig Γ).comp (measurable_id.prodMk measurable_const)
      change ∫ ξ', (g ∘ fun ξ' ↦ spliceConfig Γ ξ' ξ) ξ'
        ∂(preModKernel H hH h fairBoolMeasure Γ ξ) = _
      rw [integral_preModKernel hH hw fairBoolMeasure Γ ξ (hg.comp hm_sp),
        integral_preModKernel hH hw fairBoolMeasure Γ ξ hg]
      congr 1
      have hm_w := NNReal.continuous_coe.measurable.comp (measurable_preModProdWeight hH hw Γ)
      have hL := integral_preModRefKernel fairBoolMeasure Γ ξ (hm_w.mul (hg.comp hm_sp))
      have hR := integral_preModRefKernel fairBoolMeasure Γ ξ (hm_w.mul hg)
      dsimp only [Pi.mul_apply, Function.comp_apply] at hL hR ⊢
      rw [hL, hR]
      simp_rw [spliceConfig_patchFinset]
    simp_rw [hinner]
    let m_prod := μ.compProd (preModKernel H hH h fairBoolMeasure Γ)
    have hmap : m_prod.map Prod.snd = μ.bind (preModKernel H hH h fairBoolMeasure Γ) := by
      ext A hA
      rw [Measure.map_apply measurable_snd hA,
        Measure.compProd_apply (measurable_snd hA),
        Measure.bind_apply hA (preModKernel H hH h fairBoolMeasure Γ).measurable.aemeasurable]
      rfl
    have hg_int : Integrable g (μ.bind (preModKernel H hH h fairBoolMeasure Γ)) := by
      rw [hbind]
      exact Integrable.of_bound hg.aestronglyMeasurable M₀
        (Eventually.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using hM₀ ξ)
    have hg_prod : Integrable (fun p : (Fin 3 → Bool) × (Fin 3 → Bool) ↦ g p.2) m_prod :=
      (hmap ▸ hg_int).comp_measurable measurable_snd
    calc ∫ ξ, g ξ ∂μ
        = ∫ ξ, g ξ ∂(μ.bind (preModKernel H hH h fairBoolMeasure Γ)) := by
            dsimp only [μ]; rw [hbind]
      _ = ∫ ξ, g ξ ∂(m_prod.map Prod.snd) := by rw [hmap]
      _ = ∫ p, g p.2 ∂m_prod := integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable
      _ = ∫ ξ, (∫ ξ', g ξ' ∂(preModKernel H hH h fairBoolMeasure Γ ξ)) ∂μ :=
            Measure.integral_compProd hg_prod
  exact ⟨inferInstance, H, hH, hfin, h, m, M, fairBoolMeasure, isProbabilityMeasure_fairBoolMeasure,
    μ, hμ_prob, hw, ⟨1 / 2, by norm_num, hc⟩,
    satisfiesDobrushin_inducedSiteKernel_preModKernel hH hfin hw fairBoolMeasure
      ⟨1 / 2, by norm_num, hc⟩,
    hμ_dlr, isCylinderLocalMarkov_of_isVolDLRCompatible hH hw hμ_dlr,
    fun μ' hμ'_prob hμ'_dlr ↦ eq_of_isVolDLRCompatible_preModKernel_of_preModDobrushinBound
      hH hfin hw fairBoolMeasure ⟨1 / 2, by norm_num, hc⟩ hμ'_dlr hμ_dlr⟩

/-- Negative witness for `Hypergraph.IsLocallyFinite`: the infinite star on `ℕ` is not locally
finite at vertex `0`. -/
theorem exists_not_isLocallyFinite_witness : ∃ H : Hypergraph ℕ, ¬ H.IsLocallyFinite := by
  let H : Hypergraph ℕ := ⟨Set.univ, Set.range fun n : ℕ ↦ ({0, n + 1} : Set ℕ),
    fun _ _ ↦ Set.subset_univ _⟩
  refine ⟨H, fun hH ↦ ?_⟩
  have hinj : Function.Injective (fun n : ℕ ↦ ({0, n + 1} : Set ℕ)) := fun a b hab ↦ by
    have hm : a + 1 ∈ ({0, b + 1} : Set ℕ) := by
      rw [show ({0, b + 1} : Set ℕ) = ({0, a + 1} : Set ℕ) from hab.symm]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; omega
  exact Set.infinite_range_of_injective hinj
    ((hH 0).subset fun _ ⟨n, hn⟩ ↦ ⟨⟨n, hn⟩, by simp [← hn]⟩)

/-- Negative witness for `IsPreModWeights`: a weight depending on a coordinate outside `e` fails
`IsPreModWeights`. -/
theorem exists_not_isPreModWeights_witness :
    Nontrivial (Fin 3 → Bool) ∧
      ∃ (H : Hypergraph (Fin 3)) (h : ↥E(H) → (Fin 3 → Bool) → ℝ≥0)
        (m M : ↥E(H) → ℝ≥0), ¬ IsPreModWeights H h m M := by
  let H : Hypergraph (Fin 3) := ⟨Set.univ, {({0, 1} : Set (Fin 3))}, fun _ _ ↦ Set.subset_univ _⟩
  let h : ↥E(H) → (Fin 3 → Bool) → ℝ≥0 := fun _ σ ↦ if σ 2 then 2 else 1
  refine ⟨inferInstance, H, h, fun _ ↦ 1, fun _ ↦ 2, fun hw ↦ ?_⟩
  let e₀ : ↥E(H) := ⟨({0, 1} : Set (Fin 3)), rfl⟩
  let σ₁ : Fin 3 → Bool := fun _ ↦ false
  let σ₂ : Fin 3 → Bool := fun k ↦ if k = 2 then true else false
  have heq : ∀ v ∈ e₀.val, σ₁ v = σ₂ v := fun v hv ↦ by
    rcases hv with rfl | rfl
    · decide
    · decide
  have hval := hw.eq_of_eqOn e₀ heq
  have h1 : h e₀ σ₁ = 1 := ite_eq_right_iff.mpr fun h0 ↦ by cases h0
  have h2 : h e₀ σ₂ = 2 := ite_eq_left_iff.mpr fun h0 ↦ (h0 rfl).elim
  rw [h1, h2] at hval
  have hval_r : (1 : ℝ) = 2 := by simpa using congrArg NNReal.toReal hval
  norm_num at hval_r

private def cexHypergraph : Hypergraph (Fin 3) :=
  ⟨Set.univ, {({0, 1} : Set (Fin 3))}, fun _ _ ↦ Set.subset_univ _⟩

private def cexSigmaT : Fin 3 → Bool := fun _ ↦ true

private def cexSigmaF : Fin 3 → Bool := fun k ↦ if k = 1 then true else false

private noncomputable def cexMeasure : Measure (Fin 3 → Bool) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac cexSigmaT + (1 / 2 : ℝ≥0∞) • Measure.dirac cexSigmaF

private lemma isProbabilityMeasure_cexMeasure : IsProbabilityMeasure cexMeasure := ⟨by
  simp only [cexMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two⟩

private lemma setIntegral_cexMeasure {u : (Fin 3 → Bool) → ℝ} {B : Set (Fin 3 → Bool)}
    (hu : Measurable u) (hB : MeasurableSet B) :
    ∫ σ in B, u σ ∂cexMeasure =
      (1 / 2 : ℝ) * B.indicator u cexSigmaT + (1 / 2 : ℝ) * B.indicator u cexSigmaF := by
  have hsm : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  rw [cexMeasure, ← integral_indicator hB, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure hsm)
    ((integrable_dirac (by simp)).smul_measure hsm),
    integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ (hu.stronglyMeasurable.indicator hB),
    integral_dirac' _ _ (hu.stronglyMeasurable.indicator hB)]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]

/-- Negative witness for `IsCylinderLocalMarkov`: on `Fin 3 → Bool` with hyperedge `{0, 1}`, a
distribution with `σ 1 = true` a.s. and `σ 0 = σ 2` a.s. violates `IsCylinderLocalMarkov`. -/
theorem exists_not_isCylinderLocalMarkov_witness :
    Nontrivial (Fin 3 → Bool) ∧
      ∃ (H : Hypergraph (Fin 3)) (μ : Measure (Fin 3 → Bool)),
        IsProbabilityMeasure μ ∧ ¬ IsCylinderLocalMarkov H μ := by
  have : IsProbabilityMeasure cexMeasure := isProbabilityMeasure_cexMeasure
  refine ⟨inferInstance, cexHypergraph, cexMeasure,
    isProbabilityMeasure_cexMeasure, fun hmarkov ↦ ?_⟩
  let Λ : Finset (Fin 3) := {0}
  let A : Set (Fin 3 → Bool) := (fun σ : Fin 3 → Bool ↦ σ 0) ⁻¹' {true}
  have h0Λ : (0 : Fin 3) ∈ (Λ : Set (Fin 3)) := Finset.mem_coe.mpr (Finset.mem_singleton_self 0)
  have hA : MeasurableSet[cylinderEvents (X := fun _ : Fin 3 ↦ Bool) (Λ : Set (Fin 3))] A :=
    @measurable_cylinderEvent_apply (Fin 3) (fun _ ↦ Bool) _ (Λ : Set (Fin 3)) 0 h0Λ {true}
      (measurableSet_singleton true)
  have hA_pi : MeasurableSet A := cylinderEvents_le_pi A hA
  have hbdry : cexHypergraph.vertexBoundary (Λ : Set (Fin 3)) = {1} := by
    ext y
    simp only [Hypergraph.mem_vertexBoundary_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
      cexHypergraph]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨hy0, x, hx, e, he, _, hye⟩
      rw [he] at hye
      rcases hye with rfl | rfl
      · exact (hy0 (Finset.mem_singleton_self 0)).elim
      · rfl
    · subst hy
      exact ⟨by decide, 0, Finset.mem_singleton_self 0, {0, 1}, rfl, Or.inl rfl, Or.inr rfl⟩
  have h_ae := hmarkov Λ A hA
  rw [hbdry] at h_ae
  have hm_ext : cylinderEvents (X := fun _ : Fin 3 ↦ Bool) (Λ : Set (Fin 3))ᶜ ≤
      MeasurableSpace.pi := cylinderEvents_le_pi
  have hm_bdry : cylinderEvents (X := fun _ : Fin 3 ↦ Bool) ({1} : Set (Fin 3)) ≤
      MeasurableSpace.pi := cylinderEvents_le_pi
  let f : (Fin 3 → Bool) → ℝ := A.indicator 1
  have hf_int : Integrable f cexMeasure := Integrable.of_bound
    (measurable_const.indicator hA_pi).aestronglyMeasurable 1
    (Eventually.of_forall fun σ ↦ by by_cases hσ : σ ∈ A <;> simp [f, hσ])
  let g_bdry : (Fin 3 → Bool) → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have h_bdry_ae : g_bdry =ᵐ[cexMeasure]
      cexMeasure[f | cylinderEvents (X := fun _ : Fin 3 ↦ Bool) ({1} : Set (Fin 3))] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm_bdry hf_int
      (fun s _ _ ↦ (integrable_const _).integrableOn) (fun C hC _ ↦ ?_)
      (measurable_const : Measurable[cylinderEvents (X := fun _ : Fin 3 ↦ Bool)
        ({1} : Set (Fin 3))] g_bdry).stronglyMeasurable.aestronglyMeasurable
    have hC_pi := hm_bdry C hC
    dsimp only [f]
    rw [setIntegral_cexMeasure measurable_const hC_pi,
      setIntegral_cexMeasure (u := A.indicator 1) (measurable_const.indicator hA_pi) hC_pi]
    have hind := indicator_one_eq_of_eqOn_cylinderEvents (η := cexSigmaT) (ζ := cexSigmaF)
      hC fun k hk ↦ by rcases Set.mem_singleton_iff.mp hk with rfl; rfl
    have hfT : A.indicator (1 : (Fin 3 → Bool) → ℝ) cexSigmaT = 1 :=
      Set.indicator_of_mem (rfl : cexSigmaT ∈ A) _
    have hfF : A.indicator (1 : (Fin 3 → Bool) → ℝ) cexSigmaF = 0 :=
      Set.indicator_of_notMem (by simp [A, cexSigmaF]) _
    by_cases hCT : cexSigmaT ∈ C
    · have hCF : cexSigmaF ∈ C := by
        by_contra hCF
        rw [Set.indicator_of_mem hCT, Set.indicator_of_notMem hCF] at hind
        exact one_ne_zero hind
      rw [Set.indicator_of_mem hCT, Set.indicator_of_mem hCF, Set.indicator_of_mem hCT,
        Set.indicator_of_mem hCF, hfT, hfF]
      ring
    · have hCF : cexSigmaF ∉ C := fun hCF ↦ by
        rw [Set.indicator_of_notMem hCT, Set.indicator_of_mem hCF] at hind
        exact zero_ne_one hind
      rw [Set.indicator_of_notMem hCT, Set.indicator_of_notMem hCF,
        Set.indicator_of_notMem hCT, Set.indicator_of_notMem hCF]
  let B : Set (Fin 3 → Bool) := (fun σ : Fin 3 → Bool ↦ σ 2) ⁻¹' {true}
  have h2Λ : (2 : Fin 3) ∈ (Λ : Set (Fin 3))ᶜ := by simp [Λ]
  have hB : MeasurableSet[cylinderEvents (X := fun _ : Fin 3 ↦ Bool) (Λ : Set (Fin 3))ᶜ] B :=
    @measurable_cylinderEvent_apply (Fin 3) (fun _ ↦ Bool) _ (Λ : Set (Fin 3))ᶜ 2 h2Λ {true}
      (measurableSet_singleton true)
  have hB_pi : MeasurableSet B := hm_ext B hB
  have h_lhs : ∫ σ in B,
      (cexMeasure[f | cylinderEvents (X := fun _ : Fin 3 ↦ Bool) (Λ : Set (Fin 3))ᶜ]) σ
        ∂cexMeasure = (1 / 2 : ℝ) := by
    rw [setIntegral_condExp hm_ext hf_int hB]
    dsimp only [f]
    rw [setIntegral_cexMeasure (u := A.indicator 1) (measurable_const.indicator hA_pi) hB_pi]
    have hBT : cexSigmaT ∈ B := rfl
    have hBF : cexSigmaF ∉ B := by simp [B, cexSigmaF]
    have hfT : A.indicator (1 : (Fin 3 → Bool) → ℝ) cexSigmaT = 1 :=
      Set.indicator_of_mem (rfl : cexSigmaT ∈ A) _
    rw [Set.indicator_of_mem hBT, Set.indicator_of_notMem hBF, hfT]; ring
  have h_rhs : ∫ σ in B,
      (cexMeasure[f | cylinderEvents (X := fun _ : Fin 3 ↦ Bool) (Λ : Set (Fin 3))ᶜ]) σ
        ∂cexMeasure = (1 / 4 : ℝ) := by
    calc ∫ σ in B,
          (cexMeasure[f | cylinderEvents (X := fun _ : Fin 3 ↦ Bool) (Λ : Set (Fin 3))ᶜ]) σ
            ∂cexMeasure
        = ∫ σ in B, g_bdry σ ∂cexMeasure :=
            setIntegral_congr_ae hB_pi ((h_ae.trans h_bdry_ae.symm).mono fun _ hx _ ↦ hx)
      _ = (1 / 4 : ℝ) := by
            rw [setIntegral_cexMeasure measurable_const hB_pi]
            have hBT : cexSigmaT ∈ B := rfl
            have hBF : cexSigmaF ∉ B := by simp [B, cexSigmaF]
            rw [Set.indicator_of_mem hBT, Set.indicator_of_notMem hBF]
            ring
  linarith

end Witnesses

end ProbabilityTheory
