module

public import PaperLib.Probability.StatisticalMechanics.PreModification.Markov
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.AddContent
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Nat

/-!
# DLR Existence and Boundary-Conditioned Pre-Modification Specifications

Existence of volume DLR-compatible probability measures for locally finite hypergraph
pre-modification specifications on standard Borel spin spaces (following Georgii),
together with subtype-indexed trace hypergraphs `Hypergraph.subtypeTrace`, boundary-conditioned
weights `boundaryPreModWeight`, identification of `boundarySpecKernel (preModKernel ...)` as a
pre-modification specification on `H.subtypeTrace Δ`, Dobrushin row-sum monotonicity, and DLR
existence for boundary-conditioned specifications.

## Main declarations

* `ProbabilityTheory.preModKernel_apply_eq_of_eqOn_union_vertexBoundary`,
  `ProbabilityTheory.exists_isVolDLRCompatible_preModKernel`.
* `Hypergraph.subtypeTrace`, `Hypergraph.subtypeTrace_def`,
  `Hypergraph.mem_subtypeTrace_edgeSet_iff`, `Hypergraph.IsLocallyFinite.subtypeTrace`,
  `Hypergraph.finite_edges_subtypeTrace`.
* `ProbabilityTheory.boundaryWeightFiber`, `ProbabilityTheory.mem_boundaryWeightFiber_iff`,
  `ProbabilityTheory.nonempty_boundaryWeightFiber`, `ProbabilityTheory.boundaryPreModWeight`,
  `ProbabilityTheory.boundaryPreModWeight_def`, `ProbabilityTheory.boundaryPreModLower`,
  `ProbabilityTheory.boundaryPreModLower_def`, `ProbabilityTheory.boundaryPreModUpper`,
  `ProbabilityTheory.boundaryPreModUpper_def`,
  `ProbabilityTheory.isPreModWeights_boundaryPreModWeight`,
  `ProbabilityTheory.boundarySpecKernel_preModKernel_eq`,
  `ProbabilityTheory.preModDobrushinBound_subtypeTrace_le`,
  `ProbabilityTheory.exists_isVolDLRCompatible_boundarySpecKernel`.

## References

* Dorota Kepa-Maksymowicz, Yuri Kozitsky, *Uniqueness of Markov random fields with higher-order
  dependencies*, arXiv:2304.11369 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology MeasureTheory Hypergraph

namespace ProbabilityTheory

/-! ### Auxiliary measure-theoretic and compactness lemmas -/

section Helpers

private lemma integral_spliceConfig_preModKernel {V S : Type*} [MeasurableSpace S]
    {H : Hypergraph V} (hH : H.IsLocallyFinite) {h : ↥E(H) → (V → S) → ℝ≥0}
    {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M) (χ : Measure S)
    [IsProbabilityMeasure χ] (Γ : Finset V) (ξ : V → S) {g : (V → S) → ℝ} (hg : Measurable g) :
    ∫ ξ', g (spliceConfig Γ ξ' ξ) ∂(preModKernel H hH h χ Γ ξ) =
      ∫ ξ', g ξ' ∂(preModKernel H hH h χ Γ ξ) := by
  have hm_sp : Measurable (fun ξ' : V → S ↦ spliceConfig Γ ξ' ξ) :=
    (measurable_uncurry_spliceConfig Γ).comp (measurable_id.prodMk measurable_const)
  change ∫ ξ', (g ∘ fun ξ' ↦ spliceConfig Γ ξ' ξ) ξ' ∂(preModKernel H hH h χ Γ ξ) = _
  rw [integral_preModKernel hH hw χ Γ ξ (hg.comp hm_sp), integral_preModKernel hH hw χ Γ ξ hg]
  congr 1
  have hm_w := NNReal.continuous_coe.measurable.comp (measurable_preModProdWeight hH hw Γ)
  have hL := integral_preModRefKernel χ Γ ξ (hm_w.mul (hg.comp hm_sp))
  have hR := integral_preModRefKernel χ Γ ξ (hm_w.mul hg)
  dsimp only [Pi.mul_apply, Function.comp_apply] at hL hR ⊢
  rw [hL, hR]; simp_rw [spliceConfig_patchFinset]

private lemma isVolDLRCompatible_preModKernel_of_bind_eq {V S : Type*} [MeasurableSpace S]
    {H : Hypergraph V} (hH : H.IsLocallyFinite) {h : ↥E(H) → (V → S) → ℝ≥0}
    {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M) (χ : Measure S)
    [IsProbabilityMeasure χ] {μ : Measure (V → S)} [IsProbabilityMeasure μ]
    (hbind : ∀ Γ : Finset V, μ.bind (preModKernel H hH h χ Γ) = μ) :
    IsVolDLRCompatible (preModKernel H hH h χ) μ := by
  rw [isVolDLRCompatible_iff]; intro Γ g hg ⟨M₀, hM₀⟩
  have hmk := isMarkovKernel_preModKernel hH hw χ Γ
  simp_rw [integral_spliceConfig_preModKernel hH hw χ Γ _ hg]
  let m_prod := μ.compProd (preModKernel H hH h χ Γ)
  have hmap : m_prod.map Prod.snd = μ.bind (preModKernel H hH h χ Γ) := by
    ext A hA; rw [Measure.map_apply measurable_snd hA, Measure.compProd_apply (measurable_snd hA),
      Measure.bind_apply hA (preModKernel H hH h χ Γ).measurable.aemeasurable]; rfl
  have hg_int : Integrable g (μ.bind (preModKernel H hH h χ Γ)) := by
    rw [hbind Γ]; exact Integrable.of_bound hg.aestronglyMeasurable M₀
      (Eventually.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using hM₀ ξ)
  calc ∫ ξ, g ξ ∂μ = ∫ ξ, g ξ ∂(μ.bind (preModKernel H hH h χ Γ)) := by rw [hbind Γ]
    _ = ∫ ξ, g ξ ∂(m_prod.map Prod.snd) := by rw [hmap]
    _ = ∫ p, g p.2 ∂m_prod := integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable
    _ = ∫ ξ, (∫ ξ', g ξ' ∂(preModKernel H hH h χ Γ ξ)) ∂μ :=
        Measure.integral_compProd ((hmap ▸ hg_int).comp_measurable measurable_snd)

/-- If `η` and `ζ` agree on `Δ ∪ H.vertexBoundary (Γ : Set V)` and `A` is
`cylinderEvents Δ`-measurable, then `preModKernel H hH h χ Γ η A = preModKernel ... Γ ζ A`. -/
theorem preModKernel_apply_eq_of_eqOn_union_vertexBoundary {V S : Type*} [MeasurableSpace S]
    {H : Hypergraph V} (hH : H.IsLocallyFinite) {h : ↥E(H) → (V → S) → ℝ≥0}
    {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M) (χ : Measure S)
    [IsProbabilityMeasure χ] (Γ : Finset V) (Δ : Set V) {η ζ : V → S}
    (heq : ∀ k ∈ Δ ∪ H.vertexBoundary (Γ : Set V), η k = ζ k) {A : Set (V → S)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : V ↦ S) Δ] A) :
    preModKernel H hH h χ Γ η A = preModKernel H hH h χ Γ ζ A := by
  have hA_pi : MeasurableSet A := cylinderEvents_le_pi A hA
  have hA_eq : ∀ ξ : ↥Γ → S, patchFinset Γ ξ η ∈ A ↔ patchFinset Γ ξ ζ ∈ A := fun ξ ↦ by
    obtain ⟨B, _, hB⟩ := (cylinderEvents_eq_comap_restrict (Ξ := fun _ : V ↦ S) Δ ▸ hA :
      MeasurableSet[MeasurableSpace.comap (fun (σ : V → S) (k : Δ) ↦ σ k.val) inferInstance] A)
    have hr : (fun k : Δ ↦ patchFinset Γ ξ η k.val) = fun k : Δ ↦ patchFinset Γ ξ ζ k.val :=
      funext fun k ↦ by
        by_cases hkΓ : k.val ∈ Γ
        · simp [hkΓ]
        · simp [hkΓ, heq k.val (Or.inl k.property)]
    change patchFinset Γ ξ η ∈ A ↔ patchFinset Γ ξ ζ ∈ A; rw [← hB, mem_preimage, mem_preimage, hr]
  have hm_prod : Measurable fun σ ↦ (preModProdWeight H hH h Γ σ : ℝ≥0∞) * A.indicator 1 σ :=
    (measurable_coe_nnreal_ennreal.comp (measurable_preModProdWeight hH hw Γ)).mul
      (measurable_one.indicator hA_pi)
  have hnum :
      ∫⁻ σ, (preModProdWeight H hH h Γ σ : ℝ≥0∞) * A.indicator 1 σ ∂(preModRefKernel χ Γ η) =
        ∫⁻ σ, (preModProdWeight H hH h Γ σ : ℝ≥0∞) * A.indicator 1 σ
          ∂(preModRefKernel χ Γ ζ) := by
    rw [lintegral_preModRefKernel χ Γ η hm_prod, lintegral_preModRefKernel χ Γ ζ hm_prod]
    refine lintegral_congr fun ξ ↦ ?_
    have hw_eq := preModProdWeight_eq_of_eqOn hH hw (Λ := Γ) (σ := patchFinset Γ ξ η)
      (σ' := patchFinset Γ ξ ζ) fun v hv ↦ by
        rcases hv with hvΓ | hvB
        · simp [Finset.mem_coe.mp hvΓ]
        · have hnv : v ∉ Γ := H.vertexBoundary_subset_compl _ hvB
          rw [patchFinset_of_notMem _ _ hnv, patchFinset_of_notMem _ _ hnv]
          exact heq v (Or.inr hvB)
    have hind : A.indicator (1 : (V → S) → ℝ≥0∞) (patchFinset Γ ξ η) =
        A.indicator 1 (patchFinset Γ ξ ζ) := by
      by_cases hmem : patchFinset Γ ξ η ∈ A
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem ((hA_eq ξ).mp hmem)]; rfl
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt (hA_eq ξ).mpr hmem)]
    rw [hw_eq, hind]
  rw [← lintegral_indicator_one hA_pi, ← lintegral_indicator_one hA_pi,
    lintegral_preModKernel hH hw χ Γ η (measurable_one.indicator hA_pi),
    lintegral_preModKernel hH hw χ Γ ζ (measurable_one.indicator hA_pi),
    hnum, preModPartition_eq_of_eqOn_vertexBoundary hH hw χ Γ fun k hk ↦ heq k (Or.inr hk)]

private lemma exists_strictMono_tendsto_of_mem_Icc (f : ℕ → ℕ → ℝ)
    (hf : ∀ m n, f m n ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (ψ : ℕ → ℕ) (l : ℕ → ℝ), StrictMono ψ ∧ (∀ m, l m ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ m, Tendsto (fun k ↦ f m (ψ k)) atTop (𝓝 (l m)) := by
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨l, ψ, hψ, hlim⟩ :=
    CompactSpace.tendsto_subseq fun n m ↦ (⟨f m n, hf m n⟩ : Set.Icc (0 : ℝ) 1)
  exact ⟨ψ, fun m ↦ (l m).val, hψ, fun m ↦ (l m).property, fun m ↦
    continuous_subtypeVal.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hlim) m)⟩

private lemma abs_measureReal_sub_le_symmDiff {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {E B : Set α} (hE : MeasurableSet E) (hB : MeasurableSet B) :
    |ν.real E - ν.real B| ≤ ν.real (symmDiff E B) := by
  classical
  have h1 : ν.real E - ν.real B ≤ ν.real (E \ B) := by
    have hle := measureReal_mono (μ := ν) (show E ⊆ B ∪ (E \ B) from
      fun x hx ↦ if hxb : x ∈ B then Or.inl hxb else Or.inr ⟨hx, hxb⟩)
    rw [measureReal_union disjoint_sdiff_self_right (hE.diff hB)] at hle; linarith
  have h2 : ν.real B - ν.real E ≤ ν.real (B \ E) := by
    have hle := measureReal_mono (μ := ν) (show B ⊆ E ∪ (B \ E) from
      fun x hx ↦ if hxe : x ∈ E then Or.inl hxe else Or.inr ⟨hx, hxe⟩)
    rw [measureReal_union disjoint_sdiff_self_right (hB.diff hE)] at hle; linarith
  have hs1 : ν.real (E \ B) ≤ ν.real (symmDiff E B) :=
    measureReal_mono (show E \ B ⊆ symmDiff E B from fun _ h ↦ Or.inl h)
  have hs2 : ν.real (B \ E) ≤ ν.real (symmDiff E B) :=
    measureReal_mono (show B \ E ⊆ symmDiff E B from fun _ h ↦ Or.inr h)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ) (b : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (a i) atTop (𝓝 (b i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, a i k) atTop (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_integral_of_tendsto_measureReal {α : Type*} [MeasurableSpace α]
    (μ_seq : ℕ → Measure α) (μ : Measure α) [∀ k, IsProbabilityMeasure (μ_seq k)]
    [IsProbabilityMeasure μ]
    (hconv : ∀ E : Set α, MeasurableSet E → Tendsto (fun k ↦ (μ_seq k).real E) atTop (𝓝 (μ.real E)))
    {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Tendsto (fun k ↦ ∫ x, f x ∂(μ_seq k)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  by_cases hM0 : M ≤ 0
  · simp [show f = 0 from funext fun x ↦ abs_nonpos_iff.mp ((hM x).trans hM0)]
  have hMpos : 0 < M := lt_of_not_ge hM0
  let g : α → ℝ := fun x ↦ (f x + M) / (2 * M)
  have hg_m : Measurable g := (hf.add_const M).div_const (2 * M)
  have hg_bdd : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x ↦ by
    have hx := abs_le.mp (hM x)
    exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
  have hg_int_all : ∀ (ν : Measure α) [IsProbabilityMeasure ν], Integrable g ν := fun ν _ ↦
    Integrable.of_bound hg_m.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hg_bdd x).1]; exact (hg_bdd x).2)
  have hg_conv : Tendsto (fun k ↦ ∫ x, g x ∂(μ_seq k)) atTop (𝓝 (∫ x, g x ∂μ)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 4)
    let N' := N + 1
    have hN_lt : 1 / (N' : ℝ) < ε / 4 := by simpa [N'] using hN
    let A : ℕ → Set α := fun j ↦ {x | ((j + 1 : ℕ) : ℝ) / N' ≤ g x}
    have hA_m : ∀ j, MeasurableSet (A j) := fun j ↦ measurableSet_le measurable_const hg_m
    let g_N : α → ℝ := fun x ↦
      (1 / (N' : ℝ)) * ∑ j ∈ Finset.range N', (A j).indicator (fun _ : α ↦ (1 : ℝ)) x
    have hg_N_m : Measurable g_N := measurable_const.mul
      (Finset.measurable_sum _ fun j _ ↦ measurable_one.indicator (hA_m j))
    have happrox : ∀ x, |g x - g_N x| ≤ 1 / (N' : ℝ) ∧ |g_N x| ≤ 1 := fun x ↦ by
      classical
      have h01 := hg_bdd x; have hN_r : (0 : ℝ) < N' := Nat.cast_pos.mpr (Nat.succ_pos N)
      let k : ℕ := min N' (Nat.floor (g x * N'))
      have hfilt : (Finset.range N').filter (fun j ↦ x ∈ A j) = Finset.range k := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, A, Set.mem_ofPred_eq, k, lt_min_iff]
        rw [div_le_iff₀ hN_r, ← Nat.le_floor_iff (mul_nonneg h01.1 hN_r.le), Nat.lt_iff_add_one_le]
        tauto
      have hgN_eq : g_N x = (k : ℝ) / N' := by
        dsimp only [g_N]; rw [Finset.sum_indicator_eq_sum_filter, hfilt]
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_comm]
      have hk_lo : (k : ℝ) / N' ≤ g x := (div_le_iff₀ hN_r).mpr
        (((by exact_mod_cast min_le_right _ _ : (k : ℝ) ≤ Nat.floor (g x * N'))).trans
          (Nat.floor_le (mul_nonneg h01.1 hN_r.le)))
      have hk_hi : g x ≤ (k : ℝ) / N' + 1 / N' := by
        rcases le_or_gt N' (Nat.floor (g x * N')) with hge | hlt
        · dsimp only [k]; rw [min_eq_left hge, div_self hN_r.ne']
          linarith [h01.2, show (0 : ℝ) ≤ 1 / (N' : ℝ) by positivity]
        · have hlt1 : g x * N' < (k : ℝ) + 1 := by
            dsimp only [k]; rw [min_eq_right hlt.le]; exact Nat.lt_floor_add_one _
          rw [← add_div, le_div_iff₀ hN_r]; linarith
      rw [hgN_eq]
      refine ⟨abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ 1 / (N' : ℝ) by positivity], by linarith⟩,
        ?_⟩
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hN_r.le)]
      exact (div_le_one hN_r).mpr (by exact_mod_cast (min_le_left _ _ : k ≤ N'))
    have hint_gN : ∀ (ν : Measure α) [IsProbabilityMeasure ν],
        ∫ x, g_N x ∂ν = (1 / (N' : ℝ)) * ∑ j ∈ Finset.range N', ν.real (A j) := fun ν _ ↦ by
      dsimp only [g_N]; rw [integral_const_mul]; congr 1
      refine (integral_finsetSum _ fun j _ ↦ (integrable_const _).indicator (hA_m j)).trans ?_
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show (fun _ : α ↦ (1 : ℝ)) = (1 : α → ℝ) from rfl, integral_indicator_one (hA_m j)]
    have herr : ∀ (ν : Measure α) [IsProbabilityMeasure ν],
        |∫ x, g x ∂ν - ∫ x, g_N x ∂ν| ≤ 1 / (N' : ℝ) := fun ν _ ↦ by
      have hgN_int : Integrable g_N ν := Integrable.of_bound hg_N_m.aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using (happrox x).2)
      rw [← integral_sub (hg_int_all ν) hgN_int]
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := ν)
        (f := fun x ↦ g x - g_N x) (C := 1 / (N' : ℝ))
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using (happrox x).1)
    have hlim_gN : Tendsto (fun k ↦ ∫ x, g_N x ∂(μ_seq k)) atTop (𝓝 (∫ x, g_N x ∂μ)) := by
      simp_rw [hint_gN]
      exact tendsto_const_nhds.mul (tendsto_finset_sum_real _ _ _ fun j _ ↦ hconv (A j) (hA_m j))
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim_gN (ε / 2) (by positivity)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hmid := hK k hk; rw [Real.dist_eq] at hmid ⊢
    linarith [herr (μ_seq k), herr μ,
      abs_sub_le (∫ x, g x ∂(μ_seq k)) (∫ x, g_N x ∂(μ_seq k)) (∫ x, g x ∂μ),
      abs_sub_le (∫ x, g_N x ∂(μ_seq k)) (∫ x, g_N x ∂μ) (∫ x, g x ∂μ),
      abs_sub_comm (∫ x, g x ∂μ) (∫ x, g_N x ∂μ)]
  have hf_eq : f = fun x ↦ (2 * M) * g x - M := funext fun x ↦ by
    dsimp only [g]; field_simp [hMpos.ne']; ring
  have hint_f : ∀ (ν : Measure α) [IsProbabilityMeasure ν],
      ∫ x, f x ∂ν = (2 * M) * (∫ x, g x ∂ν) - M := fun ν _ ↦ by
    rw [hf_eq, integral_sub ((hg_int_all ν).const_mul (2 * M)) (integrable_const M),
      integral_const_mul, integral_const]; simp
  simp_rw [hint_f]; exact (tendsto_const_nhds.mul hg_conv).sub tendsto_const_nhds

end Helpers

/-! ### DLR Existence Theorem -/

section DLRExistence

private lemma preModKernel_map_frestrictLe_le_const_mul_pi {V S : Type*} [MeasurableSpace S]
    {H : Hypergraph V} (hH : H.IsLocallyFinite) {h : ↥E(H) → (V → S) → ℝ≥0}
    {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M) (χ : Measure S)
    [IsProbabilityMeasure χ] (e : ℕ ≃ V) (a : ℕ) :
    let Λa : Finset V := (Finset.Iic a).map e.toEmbedding
    let C : ℝ≥0 := ∏ ed ∈ H.edgesTouchingFinset hH Λa, (M ed / m ed)
    let Φ : (ℕ → S) ≃ᵐ (V → S) := MeasurableEquiv.piCongrLeft (fun _ : V ↦ S) e
    let χa : Measure (Finset.Iic a → S) := Measure.pi fun _ ↦ χ
    ∀ (σ : V → S) (E : Set (Finset.Iic a → S)), MeasurableSet E →
      ((preModKernel H hH h χ Λa σ).map (Preorder.frestrictLe a ∘ Φ.symm)) E ≤
        (C : ℝ≥0∞) * χa E := by
  intro Λa C Φ χa σ E hE
  have : Nonempty S := nonempty_of_isProbabilityMeasure χ
  have hm_proj : Measurable (Preorder.frestrictLe a ∘ Φ.symm : (V → S) → Finset.Iic a → S) :=
    (Preorder.measurable_frestrictLe a).comp Φ.symm.measurable
  let A : Set (V → S) := (Preorder.frestrictLe a ∘ Φ.symm) ⁻¹' E
  have hA : MeasurableSet A := hm_proj hE
  have hm_prod : Measurable fun σ' : V → S ↦
      (preModProdWeight H hH h Λa σ' : ℝ≥0∞) * A.indicator 1 σ' :=
    (measurable_coe_nnreal_ennreal.comp (measurable_preModProdWeight hH hw Λa)).mul
      (measurable_one.indicator hA)
  rw [Measure.map_apply hm_proj hE, ← lintegral_indicator_one hA,
    lintegral_preModKernel hH hw χ Λa σ (measurable_one.indicator hA)]
  change (∫⁻ σ', (preModProdWeight H hH h Λa σ' : ℝ≥0∞) * A.indicator 1 σ'
      ∂(preModRefKernel χ Λa σ)) / preModPartition H hH h χ Λa σ ≤ _
  rw [lintegral_preModRefKernel χ Λa σ hm_prod]
  let πΛ : Measure (↥Λa → S) := Measure.pi fun _ ↦ χ
  let e_a : Finset.Iic a ≃ ↥Λa :=
    { toFun := fun i ↦ ⟨e i.val, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩
      invFun := fun v ↦ ⟨e.symm v.val, by
        rcases Finset.mem_map.mp v.property with ⟨j, hj, hje⟩; simpa [← hje] using hj⟩
      left_inv := fun i ↦ Subtype.ext (e.symm_apply_apply i.val)
      right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.val) }
  let Ψa : (↥Λa → S) ≃ᵐ (Finset.Iic a → S) :=
    (MeasurableEquiv.piCongrLeft (fun _ : ↥Λa ↦ S) e_a).symm
  have hmp : MeasurePreserving Ψa πΛ χa :=
    (measurePreserving_piCongrLeft (fun _ : ↥Λa ↦ χ) e_a).symm
  have hpatch_proj : ∀ ξ : ↥Λa → S,
      Preorder.frestrictLe a (Φ.symm (patchFinset Λa ξ σ)) = Ψa ξ := fun ξ ↦ by
    ext i
    have hiΛ : e i.val ∈ Λa := Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩
    have h1 : Φ.symm (patchFinset Λa ξ σ) i.val = patchFinset Λa ξ σ (e i.val) :=
      Equiv.piCongrLeft_symm_apply (P := fun _ : V ↦ S) (e := e) (patchFinset Λa ξ σ) i.val
    have h2 : Ψa ξ i = ξ (e_a i) :=
      Equiv.piCongrLeft_symm_apply (P := fun _ : ↥Λa ↦ S) (e := e_a) ξ i
    change Φ.symm (patchFinset Λa ξ σ) i.val = Ψa ξ i; rw [h1, patchFinset_of_mem _ _ hiΛ, h2]; rfl
  let Mprod : ℝ≥0 := ∏ ed ∈ H.edgesTouchingFinset hH Λa, M ed
  let mprod : ℝ≥0 := ∏ ed ∈ H.edgesTouchingFinset hH Λa, m ed
  have hnum_le :
      ∫⁻ ξ : ↥Λa → S, (preModProdWeight H hH h Λa (patchFinset Λa ξ σ) : ℝ≥0∞) *
        A.indicator 1 (patchFinset Λa ξ σ) ∂πΛ ≤ (Mprod : ℝ≥0∞) * χa E := calc
    _ ≤ ∫⁻ ξ : ↥Λa → S, (Mprod : ℝ≥0∞) * E.indicator 1 (Ψa ξ) ∂πΛ := lintegral_mono fun ξ ↦ by
          have hw_le : (preModProdWeight H hH h Λa (patchFinset Λa ξ σ) : ℝ≥0∞) ≤ Mprod :=
            ENNReal.coe_le_coe.mpr (preModProdWeight_le_prod_M hH hw Λa _)
          have hind_eq : A.indicator (1 : (V → S) → ℝ≥0∞) (patchFinset Λa ξ σ) =
              E.indicator 1 (Ψa ξ) := by
            by_cases hmem : Ψa ξ ∈ E <;> simp [A, hpatch_proj, hmem]
          rw [hind_eq]; gcongr
    _ = (Mprod : ℝ≥0∞) * ∫⁻ ξ : ↥Λa → S, E.indicator 1 (Ψa ξ) ∂πΛ :=
          lintegral_const_mul _ ((measurable_one.indicator hE).comp Ψa.measurable)
    _ = (Mprod : ℝ≥0∞) * χa E := by
          rw [← lintegral_map (measurable_one.indicator hE) Ψa.measurable, hmp.map_eq,
            lintegral_indicator_one hE]
  have hden_ge : (mprod : ℝ≥0∞) ≤ preModPartition H hH h χ Λa σ := calc
    (mprod : ℝ≥0∞) = ∫⁻ _ : ↥Λa → S, (mprod : ℝ≥0∞) ∂πΛ := by
      rw [lintegral_const, measure_univ, mul_one]
    _ ≤ preModPartition H hH h χ Λa σ :=
      lintegral_mono fun _ ↦ ENNReal.coe_le_coe.mpr (prod_m_le_preModProdWeight hH hw Λa _)
  calc _ ≤ ((Mprod : ℝ≥0∞) * χa E) / (mprod : ℝ≥0∞) := ENNReal.div_le_div hnum_le hden_ge
    _ = ((Mprod : ℝ≥0∞) / (mprod : ℝ≥0∞)) * χa E := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    _ = (C : ℝ≥0∞) * χa E := by
        rw [show C = Mprod / mprod from by simp [C, Mprod, mprod, Finset.prod_div_distrib],
          ENNReal.coe_div (Finset.prod_pos fun ed _ ↦ hw.m_pos ed).ne']

private lemma exists_subseq_measureReal_tendsto_of_dom {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] (χ : Measure S) [IsProbabilityMeasure χ]
    (Q_le : ℕ → (a : ℕ) → Measure (Finset.Iic a → S))
    [∀ n a, IsProbabilityMeasure (Q_le n a)] (C : ℕ → ℝ≥0)
    (hdom : ∀ a n, a ≤ n → ∀ E : Set (Finset.Iic a → S), MeasurableSet E →
      Q_le n a E ≤ (C a : ℝ≥0∞) * (Measure.pi fun _ : Finset.Iic a ↦ χ) E) :
    ∃ (ψ : ℕ → ℕ) (P : (a : ℕ) → Measure (Finset.Iic a → S)),
      StrictMono ψ ∧ (∀ a, IsProbabilityMeasure (P a)) ∧
      ∀ a (E : Set (Finset.Iic a → S)), MeasurableSet E →
        Tendsto (fun k ↦ (Q_le (ψ k) a).real E) atTop (𝓝 ((P a).real E)) := by
  classical
  let χ_le : (a : ℕ) → Measure (Finset.Iic a → S) := fun a ↦ Measure.pi fun _ ↦ χ
  let 𝒢 : (a : ℕ) → Set (Set (Finset.Iic a → S)) := fun a ↦
    {s | ∃ (i : Finset.Iic a) (k : ℕ),
      s = (fun x : Finset.Iic a → S ↦ x i) ⁻¹' (MeasurableSpace.natGeneratingSequence S k)}
  let 𝒜 : (a : ℕ) → Set (Set (Finset.Iic a → S)) := fun a ↦ generateSetAlgebra (𝒢 a)
  have h𝒢_cnt : ∀ a, (𝒢 a).Countable := fun a ↦ by
    let f : (↥(Finset.Iic a) × ℕ) → Set (Finset.Iic a → S) := fun p ↦
      (fun x ↦ x p.1) ⁻¹' (MeasurableSpace.natGeneratingSequence S p.2)
    rw [show 𝒢 a = range f from by
      ext s; simp only [𝒢, mem_ofPred_eq, mem_range, Prod.exists, f]
      exact ⟨fun ⟨i, k, hk⟩ ↦ ⟨i, k, hk.symm⟩, fun ⟨i, k, hk⟩ ↦ ⟨i, k, hk.symm⟩⟩]
    exact countable_range f
  have h𝒜_alg : ∀ a, IsSetAlgebra (𝒜 a) := fun _ ↦ isSetAlgebra_generateSetAlgebra
  have h𝒜_gen : ∀ a, (MeasurableSpace.pi : MeasurableSpace (Finset.Iic a → S)) =
      MeasurableSpace.generateFrom (𝒜 a) := fun a ↦ by
    dsimp only [𝒜]; rw [generateFrom_generateSetAlgebra_eq]
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s ⟨i, k, hk⟩ ↦
      hk ▸ (measurable_pi_apply i) (MeasurableSpace.measurableSet_natGeneratingSequence k))
    refine iSup_le fun i ↦ ?_
    rw [← MeasurableSpace.generateFrom_natGeneratingSequence S, MeasurableSpace.comap_generateFrom]
    exact MeasurableSpace.generateFrom_mono fun s ⟨_, ⟨k, hk⟩, hs⟩ ↦ ⟨i, k, by rw [← hs, ← hk]⟩
  have h𝒜_meas : ∀ a, ∀ B ∈ 𝒜 a, MeasurableSet B := fun a B hB ↦ by
    rw [h𝒜_gen a]; exact MeasurableSpace.measurableSet_generateFrom hB
  let idxType := Σ a : ℕ, ↥(𝒜 a)
  have : ∀ a, Countable ↥(𝒜 a) := fun a ↦ (countable_generateSetAlgebra (h𝒢_cnt a)).to_subtype
  have hidx_ne : Nonempty idxType := ⟨⟨0, ⟨∅, (h𝒜_alg 0).empty_mem⟩⟩⟩
  obtain ⟨u, hu_surj⟩ := exists_surjective_nat idxType
  obtain ⟨ψ, l_diag, hψ_mono, hl_mem, hψ_lim⟩ := exists_strictMono_tendsto_of_mem_Icc
    (fun m n ↦ (Q_le n (u m).1).real (u m).2.val)
        (fun _ _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
  have hconv_alg : ∀ a : ℕ, ∀ B ∈ 𝒜 a,
      ∃ l ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun k ↦ (Q_le (ψ k) a).real B) atTop (𝓝 l) := by
    intro a B hB; obtain ⟨m, hm⟩ := hu_surj ⟨a, ⟨B, hB⟩⟩
    have heq : ∀ k, (Q_le (ψ k) (u m).1).real (u m).2.val = (Q_le (ψ k) a).real B :=
      fun k ↦ by rw [hm]
    exact ⟨l_diag m, hl_mem m, by simpa only [← heq] using hψ_lim m⟩
  choose L hL_mem hL_lim using fun (a : ℕ) (B : ↥(𝒜 a)) ↦ hconv_alg a B.val B.property
  let m₀ : (a : ℕ) → Set (Finset.Iic a → S) → ℝ≥0∞ := fun a B ↦
    if hB : B ∈ 𝒜 a then ENNReal.ofReal (L a ⟨B, hB⟩) else 0
  have hm₀_eq : ∀ a {B} (hB : B ∈ 𝒜 a), m₀ a B = ENNReal.ofReal (L a ⟨B, hB⟩) :=
    fun a {B} hB ↦ dite_eq_left hB
  let content : (a : ℕ) → AddContent ℝ≥0∞ (𝒜 a) := fun a ↦
    (h𝒜_alg a).isSetRing.addContent_of_union (m₀ a)
      (by
        have h0 : L a ⟨∅, (h𝒜_alg a).empty_mem⟩ = 0 :=
          tendsto_nhds_unique (hL_lim a ⟨∅, (h𝒜_alg a).empty_mem⟩) (by simp)
        rw [hm₀_eq a (h𝒜_alg a).empty_mem, h0, ENNReal.ofReal_zero])
      (fun {s t} hs ht hdisj ↦ by
        have hadd : L a ⟨s ∪ t, (h𝒜_alg a).union_mem hs ht⟩ = L a ⟨s, hs⟩ + L a ⟨t, ht⟩ := by
          have hseq : ∀ k, (Q_le (ψ k) a).real (s ∪ t) =
              (Q_le (ψ k) a).real s + (Q_le (ψ k) a).real t := fun k ↦
            measureReal_union hdisj (h𝒜_meas a t ht)
          have hlim := (hL_lim a ⟨s, hs⟩).add (hL_lim a ⟨t, ht⟩)
          simp_rw [← hseq] at hlim
          exact tendsto_nhds_unique (hL_lim a ⟨s ∪ t, (h𝒜_alg a).union_mem hs ht⟩) hlim
        rw [hm₀_eq a ((h𝒜_alg a).union_mem hs ht), hm₀_eq a hs, hm₀_eq a ht, hadd,
          ENNReal.ofReal_add (hL_mem a ⟨s, hs⟩).1 (hL_mem a ⟨t, ht⟩).1])
  have hcontent_le : ∀ a (B : ↥(𝒜 a)), content a B.val ≤ (C a : ℝ≥0∞) * χ_le a B.val := fun a B ↦ by
    change m₀ a B.val ≤ _; rw [hm₀_eq a B.property]
    have hreal_le : L a B ≤ (C a : ℝ) * (χ_le a).real B.val := by
      refine le_of_tendsto (hL_lim a B) (eventually_atTop.mpr ⟨a, fun k hk ↦ ?_⟩)
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
        (hdom a (ψ k) (hk.trans (hψ_mono.id_le k)) B.val (h𝒜_meas a B.val B.property))
      simpa [measureReal_def, ENNReal.toReal_mul] using h1
    calc ENNReal.ofReal (L a B)
        ≤ ENNReal.ofReal ((C a : ℝ) * (χ_le a).real B.val) := ENNReal.ofReal_le_ofReal hreal_le
      _ = (C a : ℝ≥0∞) * χ_le a B.val := by
          rw [ENNReal.ofReal_mul (C a).coe_nonneg, ENNReal.ofReal_coe_nnreal,
            measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hsigma : ∀ a, (content a).IsSigmaSubadditive := fun a ↦ by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum (h𝒜_alg a).isSetRing ?_
    refine addContent_iUnion_eq_sum_of_tendsto_zero (h𝒜_alg a).isSetRing (content a)
      (fun s hs ↦ by change m₀ a s ≠ ⊤; rw [hm₀_eq a hs]; exact ENNReal.ofReal_ne_top)
      fun {s} hs hanti hinter ↦ ?_
    have h0 : Tendsto (fun n ↦ χ_le a (s n)) atTop (𝓝 (χ_le a (⋂ n, s n))) :=
      tendsto_measure_iInter_atTop (fun n ↦ (h𝒜_meas a _ (hs n)).nullMeasurableSet)
        hanti ⟨0, measure_ne_top _ _⟩
    rw [hinter, measure_empty] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.coe_ne_top))
      (fun n ↦ show (0 : ℝ≥0∞) ≤ content a (s n) from by simp)
      fun n ↦ hcontent_le a ⟨s n, hs n⟩
  let P : (a : ℕ) → Measure (Finset.Iic a → S) := fun a ↦
    (content a).measure (h𝒜_alg a).isSetRing.isSetSemiring (h𝒜_gen a).le (hsigma a)
  have hP_eq_alg : ∀ a (B : ↥(𝒜 a)), P a B.val = ENNReal.ofReal (L a B) := fun a B ↦ by
    rw [AddContent.measure_eq (content a) _ (h𝒜_gen a) (hsigma a) B.property]
    exact hm₀_eq a B.property
  have hP_prob : ∀ a, IsProbabilityMeasure (P a) := fun a ↦ ⟨by
    have huniv : L a ⟨Set.univ, (h𝒜_alg a).univ_mem⟩ = 1 :=
      tendsto_nhds_unique (hL_lim a ⟨Set.univ, (h𝒜_alg a).univ_mem⟩) (by simp)
    rw [hP_eq_alg a ⟨Set.univ, (h𝒜_alg a).univ_mem⟩, huniv, ENNReal.ofReal_one]⟩
  refine ⟨ψ, P, hψ_mono, hP_prob, fun a E hE ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  let ρ : Measure (Finset.Iic a → S) := P a + (C a : ℝ≥0∞) • χ_le a
  have hρ_fin : IsFiniteMeasure ρ := ⟨by simp [ρ, measure_univ, ENNReal.add_lt_top]⟩
  obtain ⟨B, hB, hB_lt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ρ)
    (h𝒜_alg a).isSetRing ⟨{Set.univ}, countable_singleton _,
      singleton_subset_iff.mpr (h𝒜_alg a).univ_mem, by simp⟩
    (h𝒜_gen a) hE (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4))
  rw [symmDiff_comm] at hB_lt
  have hB_m : MeasurableSet B := h𝒜_meas a B hB
  have hP_sym : (P a).real (symmDiff E B) < ε / 4 := by
    rw [measureReal_def]; exact ENNReal.toReal_lt_of_lt_ofReal
      ((by simp [ρ] : P a (symmDiff E B) ≤ ρ (symmDiff E B)).trans_lt hB_lt)
  have hχ_sym : (C a : ℝ) * (χ_le a).real (symmDiff E B) < ε / 4 := by
    simpa [measureReal_def, ENNReal.toReal_mul] using ENNReal.toReal_lt_of_lt_ofReal
      ((by simp [ρ] : (C a : ℝ≥0∞) * χ_le a (symmDiff E B) ≤ ρ (symmDiff E B)).trans_lt hB_lt)
  have hP_B : (P a).real B = L a ⟨B, hB⟩ := by
    rw [measureReal_def, hP_eq_alg a ⟨B, hB⟩, ENNReal.toReal_ofReal (hL_mem a ⟨B, hB⟩).1]
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hL_lim a ⟨B, hB⟩) (ε / 4) (by positivity)
  refine ⟨max a K, fun k hk ↦ ?_⟩
  have hQ_sym : (Q_le (ψ k) a).real (symmDiff E B) < ε / 4 := by
    have hler := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (hdom a (ψ k) ((le_max_left a K).trans hk |>.trans (hψ_mono.id_le k))
        (symmDiff E B) (hE.symmDiff hB_m))
    rw [← measureReal_def, ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def] at hler
    exact hler.trans_lt hχ_sym
  have hmid := hK k ((le_max_right a K).trans hk)
  dsimp only at hmid; rw [Real.dist_eq, ← hP_B] at hmid; rw [Real.dist_eq]
  linarith [abs_measureReal_sub_le_symmDiff (Q_le (ψ k) a) hE hB_m,
    abs_measureReal_sub_le_symmDiff (P a) hE hB_m, abs_sub_comm ((P a).real E) ((P a).real B),
    abs_sub_le ((Q_le (ψ k) a).real E) ((Q_le (ψ k) a).real B) ((P a).real E),
    abs_sub_le ((Q_le (ψ k) a).real B) ((P a).real B) ((P a).real E)]

/-- **DLR existence for pre-modification specifications** (Georgii): on a countable vertex set `V`
and standard Borel spin space `S`, every locally finite hypergraph with finite edges and bounded
positive pre-modification weights `IsPreModWeights H h m M` admits at least one volume
DLR-compatible probability measure for `preModKernel H hH h χ`. -/
theorem exists_isVolDLRCompatible_preModKernel {V S : Type*} [Countable V]
    [MeasurableSpace S] [StandardBorelSpace S] {H : Hypergraph V}
    (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] :
    ∃ μ : Measure (V → S), IsProbabilityMeasure μ ∧
      IsVolDLRCompatible (preModKernel H hH h χ) μ := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure χ
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let ω₀ : V → S := fun _ ↦ s₀
  by_cases hV : Finite V
  · let Λ₀ : Finset V := (Set.finite_univ (α := V)).toFinset
    have hmk₀ := isMarkovKernel_preModKernel hH hw χ Λ₀
    exact ⟨preModKernel H hH h χ Λ₀ ω₀, hmk₀.isProbabilityMeasure ω₀,
      isVolDLRCompatible_preModKernel_of_bind_eq hH hw χ fun Γ ↦
        preModKernel_bind_eq hH hw χ (fun v _ ↦ (Set.Finite.mem_toFinset _).mpr trivial) ω₀⟩
  · have hinf : Infinite V := not_finite_iff_infinite.mp hV
    obtain ⟨hden⟩ := nonempty_denumerable V
    let e : ℕ ≃ V := (@Denumerable.eqv V hden).symm
    let Φ : (ℕ → S) ≃ᵐ (V → S) := MeasurableEquiv.piCongrLeft (fun _ : V ↦ S) e
    let Λ : ℕ → Finset V := fun n ↦ (Finset.Iic n).map e.toEmbedding
    let ν : ℕ → Measure (V → S) := fun n ↦ preModKernel H hH h χ (Λ n) ω₀
    have hν_prob : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦
      (isMarkovKernel_preModKernel hH hw χ (Λ n)).isProbabilityMeasure ω₀
    let Q_le : ℕ → (a : ℕ) → Measure (Finset.Iic a → S) :=
      fun n a ↦ ((ν n).map Φ.symm).map (Preorder.frestrictLe a)
    have hQ_le_prob : ∀ n a, IsProbabilityMeasure (Q_le n a) := fun _ _ ↦ inferInstance
    let C : ℕ → ℝ≥0 := fun a ↦ ∏ ed ∈ H.edgesTouchingFinset hH (Λ a), (M ed / m ed)
    have hdom : ∀ a n, a ≤ n → ∀ E : Set (Finset.Iic a → S), MeasurableSet E →
        Q_le n a E ≤ (C a : ℝ≥0∞) * (Measure.pi fun _ : Finset.Iic a ↦ χ) E :=
      fun a n han E hE ↦ by
        have hbind := preModKernel_bind_eq hH hw χ
          ((Finset.map_subset_map (f := e.toEmbedding)).mpr (Finset.Iic_subset_Iic.mpr han)) ω₀
        change (ν n).bind (preModKernel H hH h χ (Λ a)) = ν n at hbind
        have hm_proj :
            Measurable (Preorder.frestrictLe a ∘ Φ.symm : (V → S) → Finset.Iic a → S) :=
          (Preorder.measurable_frestrictLe a).comp Φ.symm.measurable
        have hmap_eq : Q_le n a =
            ((ν n).bind (preModKernel H hH h χ (Λ a))).map (Preorder.frestrictLe a ∘ Φ.symm) := by
          dsimp only [Q_le]
          rw [Measure.map_map (Preorder.measurable_frestrictLe a) Φ.symm.measurable]
          change (ν n).map (Preorder.frestrictLe a ∘ Φ.symm) = _; rw [hbind]
        rw [hmap_eq, Measure.map_apply hm_proj hE,
          Measure.bind_apply (hm_proj hE) (preModKernel H hH h χ (Λ a)).measurable.aemeasurable]
        calc ∫⁻ σ, preModKernel H hH h χ (Λ a) σ ((Preorder.frestrictLe a ∘ Φ.symm) ⁻¹' E) ∂(ν n)
            = ∫⁻ σ, ((preModKernel H hH h χ (Λ a) σ).map (Preorder.frestrictLe a ∘ Φ.symm)) E
                ∂(ν n) := lintegral_congr fun σ ↦ (Measure.map_apply hm_proj hE).symm
          _ ≤ ∫⁻ _ : V → S, (C a : ℝ≥0∞) * (Measure.pi fun _ : Finset.Iic a ↦ χ) E ∂(ν n) :=
              lintegral_mono fun σ ↦ preModKernel_map_frestrictLe_le_const_mul_pi
                hH hw χ e a σ E hE
          _ = (C a : ℝ≥0∞) * (Measure.pi fun _ : Finset.Iic a ↦ χ) E := by
              rw [lintegral_const, measure_univ, mul_one]
    obtain ⟨ψ, P, hψ_mono, hP_prob, hconv_all⟩ :=
      exists_subseq_measureReal_tendsto_of_dom χ Q_le C hdom
    have hproj : ∀ a, (P (a + 1)).map (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ S) a.le_succ) =
        P a := fun a ↦ by
      ext E hE
      have hm_r : Measurable (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ S) a.le_succ) :=
        Preorder.measurable_frestrictLe₂ (X := fun _ : ℕ ↦ S) a.le_succ
      have h1 := hconv_all (a + 1) (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ S) a.le_succ ⁻¹' E)
        (hm_r hE)
      have hseq : ∀ k, (Q_le (ψ k) (a + 1)).real
            (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ S) a.le_succ ⁻¹' E) =
          (Q_le (ψ k) a).real E := fun k ↦ by
        dsimp only [Q_le, measureReal_def]
        rw [Measure.map_apply (Preorder.measurable_frestrictLe (a + 1)) (hm_r hE),
          Measure.map_apply (Preorder.measurable_frestrictLe a) hE]; rfl
      simp_rw [hseq] at h1; rw [Measure.map_apply hm_r hE]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
        (tendsto_nhds_unique h1 (hconv_all a E hE))
    obtain ⟨Q_lim, hQ_lim_prob, hQ_lim_proj⟩ :=
      TauCeti.Measure.exists_map_frestrictLe_eq (X := fun _ : ℕ ↦ S) P hproj
    let μ : Measure (V → S) := Q_lim.map Φ
    have hμ_prob : IsProbabilityMeasure μ := inferInstance
    have hconv_finset : ∀ (Δ : Finset V) (f : (↥Δ → S) → ℝ),
        Measurable f → (∃ M₀, ∀ τ, |f τ| ≤ M₀) →
        Tendsto (fun k ↦ ∫ σ, f (Δ.restrict σ) ∂(ν (ψ k))) atTop
          (𝓝 (∫ σ, f (Δ.restrict σ) ∂μ)) := by
      intro Δ f hf ⟨M₀, hM₀⟩; classical
      let a : ℕ := (Δ.image e.symm).sup id
      let F : (Finset.Iic a → S) → ℝ := fun u ↦ f fun d : ↥Δ ↦ u ⟨e.symm d.val, Finset.mem_Iic.mpr
        (Finset.le_sup (f := id) (Finset.mem_image_of_mem e.symm d.property))⟩
      have hF_m : Measurable F := hf.comp (measurable_pi_iff.mpr fun d ↦ measurable_pi_apply _)
      have hF_eq : ∀ σ : V → S, F (Preorder.frestrictLe a (Φ.symm σ)) = f (Δ.restrict σ) :=
        fun σ ↦ by
          dsimp only [F]; refine congrArg f <| funext fun d ↦ ?_
          change Φ.symm σ (e.symm d.val) = σ d.val
          exact (Equiv.piCongrLeft_symm_apply (P := fun _ : V ↦ S) (e := e) σ (e.symm d.val)).trans
            (by rw [e.apply_symm_apply])
      have hlim := tendsto_integral_of_tendsto_measureReal (fun k ↦ Q_le (ψ k) a) (P a)
        (hconv_all a) hF_m fun u ↦ hM₀ _
      have hLHS : ∀ k, ∫ u, F u ∂(Q_le (ψ k) a) = ∫ σ, f (Δ.restrict σ) ∂(ν (ψ k)) := fun k ↦ by
        dsimp only [Q_le]
        rw [Measure.map_map (Preorder.measurable_frestrictLe a) Φ.symm.measurable,
          integral_map ((Preorder.measurable_frestrictLe a).comp Φ.symm.measurable).aemeasurable
            hF_m.aestronglyMeasurable]
        exact integral_congr_ae (Eventually.of_forall hF_eq)
      have hRHS : ∫ u, F u ∂(P a) = ∫ σ, f (Δ.restrict σ) ∂μ := by
        have hμ_map : μ.map (Preorder.frestrictLe a ∘ Φ.symm) = P a := by
          dsimp only [μ]
          rw [Measure.map_map ((Preorder.measurable_frestrictLe a).comp Φ.symm.measurable)
            Φ.measurable, show (Preorder.frestrictLe a ∘ Φ.symm) ∘ Φ = Preorder.frestrictLe a from
            funext fun x ↦ funext fun i ↦ by simp [Preorder.frestrictLe], hQ_lim_proj a]
        rw [← hμ_map,
          integral_map ((Preorder.measurable_frestrictLe a).comp Φ.symm.measurable).aemeasurable
            hF_m.aestronglyMeasurable]
        exact integral_congr_ae (Eventually.of_forall hF_eq)
      simpa [hLHS, hRHS] using hlim
    refine ⟨μ, hμ_prob, isVolDLRCompatible_preModKernel_of_bind_eq hH hw χ fun Γ ↦ ?_⟩
    have hmk_Γ := isMarkovKernel_preModKernel hH hw χ Γ
    have hbind_prob : IsProbabilityMeasure (μ.bind (preModKernel H hH h χ Γ)) := inferInstance
    refine ext_of_generate_finite (measurableCylinders fun _ : V ↦ S)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun C hC ↦ ?_) (by simp)
    obtain ⟨Δ, E, hE, rfl⟩ := (mem_measurableCylinders _).mp hC; classical
    let Δ' : Finset V := Δ ∪ (H.finite_vertexBoundary_of_finset hH hfin Γ).toFinset
    have hC_m : MeasurableSet (cylinder (α := fun _ : V ↦ S) Δ E) := hE.cylinder
    have hC_cyl : MeasurableSet[cylinderEvents (X := fun _ : V ↦ S) (Δ : Set V)]
        (cylinder (α := fun _ : V ↦ S) Δ E) := by
      rw [cylinderEvents_eq_comap_restrict]; exact ⟨E, hE, rfl⟩
    let f1 : (↥Δ' → S) → ℝ := fun τ ↦
      (preModKernel H hH h χ Γ (patchFinset Δ' τ ω₀)).real (cylinder (α := fun _ : V ↦ S) Δ E)
    let f2 : (↥Δ' → S) → ℝ := fun τ ↦ E.indicator (1 : (↥Δ → S) → ℝ)
      (fun d : ↥Δ ↦ τ ⟨d.val, Finset.mem_union_left _ d.property⟩)
    have hf1_m : Measurable f1 := ENNReal.measurable_toReal.comp
      (((preModKernel H hH h χ Γ).measurable_coe hC_m).comp (measurable_patchFinset_left Δ' ω₀))
    have hf2_m : Measurable f2 := (measurable_one.indicator hE).comp
      (measurable_pi_iff.mpr fun d ↦ measurable_pi_apply _)
    have hf1_eq : ∀ σ : V → S, f1 (Δ'.restrict σ) =
        (preModKernel H hH h χ Γ σ).real (cylinder (α := fun _ : V ↦ S) Δ E) := fun σ ↦ by
      dsimp only [f1]; rw [measureReal_def, measureReal_def]; congr 1
      refine preModKernel_apply_eq_of_eqOn_union_vertexBoundary hH hw χ Γ (Δ : Set V)
        (fun k hk ↦ ?_) hC_cyl
      have hkΔ' : k ∈ Δ' := hk.elim (fun h ↦ Finset.mem_union_left _ h)
        (fun h ↦ Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h))
      simp [Finset.restrict, hkΔ']
    have hf2_eq : ∀ σ : V → S, f2 (Δ'.restrict σ) =
        (cylinder (α := fun _ : V ↦ S) Δ E).indicator (1 : (V → S) → ℝ) σ := fun σ ↦ by
      have hEσ : (fun d : ↥Δ ↦ Δ'.restrict σ ⟨d.val, Finset.mem_union_left _ d.property⟩) ∈ E ↔
          σ ∈ cylinder (α := fun _ : V ↦ S) Δ E := by rw [mem_cylinder]; rfl
      dsimp only [f2]
      by_cases hσ : σ ∈ cylinder (α := fun _ : V ↦ S) Δ E
      · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem (hEσ.mpr hσ)]; rfl
      · rw [Set.indicator_of_notMem hσ, Set.indicator_of_notMem (mt hEσ.mp hσ)]
    have hlim1 : Tendsto (fun k ↦
          ∫ σ, (preModKernel H hH h χ Γ σ).real (cylinder (α := fun _ : V ↦ S) Δ E) ∂(ν (ψ k)))
        atTop (𝓝 (∫ σ, (preModKernel H hH h χ Γ σ).real (cylinder (α := fun _ : V ↦ S) Δ E)
          ∂μ)) := by
      simpa only [hf1_eq] using hconv_finset Δ' f1 hf1_m ⟨1, fun τ ↦ by
        dsimp only [f1]; rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one⟩
    have hlim2 : Tendsto (fun k ↦ (ν (ψ k)).real (cylinder (α := fun _ : V ↦ S) Δ E))
        atTop (𝓝 (μ.real (cylinder (α := fun _ : V ↦ S) Δ E))) := by
      have h := hconv_finset Δ' f2 hf2_m ⟨1, fun τ ↦ by
        dsimp only [f2]
        by_cases hmem : (fun d : ↥Δ ↦ τ ⟨d.val, Finset.mem_union_left _ d.property⟩) ∈ E <;> simp
            [hmem]⟩
      simpa only [hf2_eq, integral_indicator_one hC_m] using h
    have hbind_real_eq : ∀ (ν' : Measure (V → S)) [IsProbabilityMeasure ν'],
        ∫ σ, (preModKernel H hH h χ Γ σ).real (cylinder (α := fun _ : V ↦ S) Δ E) ∂ν' =
          (ν'.bind (preModKernel H hH h χ Γ)).real (cylinder (α := fun _ : V ↦ S) Δ E) :=
      fun ν' _ ↦ by
        have hmeas := (preModKernel H hH h χ Γ).measurable_coe hC_m
        rw [measureReal_def,
          Measure.bind_apply hC_m (preModKernel H hH h χ Γ).measurable.aemeasurable]
        simp_rw [measureReal_def]
        exact integral_toReal hmeas.aemeasurable (Eventually.of_forall fun _ ↦ measure_lt_top _ _)
    let N₀ : ℕ := (Γ.image e.symm).sup id
    have hbind_real : ∀ k ≥ N₀,
        ∫ σ, (preModKernel H hH h χ Γ σ).real (cylinder (α := fun _ : V ↦ S) Δ E) ∂(ν (ψ k)) =
          (ν (ψ k)).real (cylinder (α := fun _ : V ↦ S) Δ E) := fun k hk ↦ by
      have hΓ_sub : Γ ⊆ Λ (ψ k) := fun v hv ↦ Finset.mem_map.mpr
        ⟨e.symm v, Finset.mem_Iic.mpr
          ((Finset.le_sup (f := id) (Finset.mem_image_of_mem e.symm hv)).trans
            (hk.trans (hψ_mono.id_le k))), e.apply_symm_apply v⟩
      rw [hbind_real_eq (ν (ψ k)), preModKernel_bind_eq hH hw χ hΓ_sub ω₀]
    have hEq_real :=
      tendsto_nhds_unique (hlim1.congr' (eventually_atTop.mpr ⟨N₀, hbind_real⟩)) hlim2
    rw [hbind_real_eq μ] at hEq_real
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hEq_real

end DLRExistence

end ProbabilityTheory

/-! ### Boundary-conditioned trace hypergraphs and existence -/

namespace Hypergraph

section SubtypeTrace

variable {V : Type*}

/-- Subtype-indexed trace hypergraph of `H` on `Δ : Set V`: vertices `↥Δ` and nonempty edge
pullbacks `{f : Set ↥Δ | f.Nonempty ∧ ∃ e ∈ E(H), Subtype.val ⁻¹' e = f}`. -/
def subtypeTrace (H : Hypergraph V) (Δ : Set V) : Hypergraph ↥Δ where
  vertexSet := Set.univ
  edgeSet := {f : Set ↥Δ | f.Nonempty ∧ ∃ e ∈ E(H), (Subtype.val : ↥Δ → V) ⁻¹' e = f}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.subtypeTrace`. -/
lemma subtypeTrace_def (H : Hypergraph V) (Δ : Set V) :
    H.subtypeTrace Δ =
      { vertexSet := Set.univ
        edgeSet := {f : Set ↥Δ | f.Nonempty ∧ ∃ e ∈ E(H), (Subtype.val : ↥Δ → V) ⁻¹' e = f}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

/-- Membership characterization for `E(H.subtypeTrace Δ)`. -/
@[simp, grind =]
theorem mem_subtypeTrace_edgeSet_iff {H : Hypergraph V} {Δ : Set V} {f : Set ↥Δ} :
    f ∈ E(H.subtypeTrace Δ) ↔ f.Nonempty ∧ ∃ e ∈ E(H), (Subtype.val : ↥Δ → V) ⁻¹' e = f :=
  Iff.rfl

/-- Local finiteness is inherited by `H.subtypeTrace Δ`. -/
theorem IsLocallyFinite.subtypeTrace {H : Hypergraph V} (hH : H.IsLocallyFinite) (Δ : Set V) :
    (H.subtypeTrace Δ).IsLocallyFinite := fun x ↦ by
  refine ((hH x.val).image (fun e : Set V ↦ (Subtype.val : ↥Δ → V) ⁻¹' e)).subset ?_
  rintro f ⟨⟨_, e, he, rfl⟩, hxf⟩; exact ⟨e, ⟨he, hxf⟩, rfl⟩

/-- Edge finiteness is inherited by `H.subtypeTrace Δ`. -/
theorem finite_edges_subtypeTrace {H : Hypergraph V} (hfin : ∀ e ∈ E(H), e.Finite) (Δ : Set V) :
    ∀ f ∈ E(H.subtypeTrace Δ), f.Finite := by
  rintro f ⟨_, e, he, rfl⟩; exact (hfin e he).preimage Subtype.val_injective.injOn

end SubtypeTrace

end Hypergraph

namespace ProbabilityTheory

section BoundarySpec

variable {V S : Type*}

/-- Finite set of hyperedges in `↥E(H)` whose pullback to `↥Δ` equals `f.1`. -/
noncomputable def boundaryWeightFiber (H : Hypergraph V) (hH : H.IsLocallyFinite) (Δ : Set V)
    (f : ↥E(H.subtypeTrace Δ)) : Finset ↥E(H) := by
  classical
  exact (H.incEdgesSubFinset hH f.property.1.some.val).filter
    fun e ↦ (Subtype.val : ↥Δ → V) ⁻¹' e.val = f.val

/-- Membership characterization for `boundaryWeightFiber`. -/
@[simp, grind =]
theorem mem_boundaryWeightFiber_iff {H : Hypergraph V} (hH : H.IsLocallyFinite) (Δ : Set V)
    {f : ↥E(H.subtypeTrace Δ)} {e : ↥E(H)} :
    e ∈ boundaryWeightFiber H hH Δ f ↔ (Subtype.val : ↥Δ → V) ⁻¹' e.val = f.val := by
  classical
  simp only [boundaryWeightFiber, Finset.mem_filter, H.mem_incEdgesSubFinset_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨((Set.ext_iff.mp h) f.property.1.some).mpr f.property.1.some_mem, h⟩⟩

/-- `boundaryWeightFiber H hH Δ f` is always nonempty. -/
theorem nonempty_boundaryWeightFiber {H : Hypergraph V} (hH : H.IsLocallyFinite) (Δ : Set V)
    (f : ↥E(H.subtypeTrace Δ)) : (boundaryWeightFiber H hH Δ f).Nonempty := by
  obtain ⟨e, he, hfe⟩ := f.property.2
  exact ⟨⟨e, he⟩, (mem_boundaryWeightFiber_iff hH Δ).mpr hfe⟩

/-- Boundary-conditioned pre-modification weight on `H.subtypeTrace Δ` with exterior
configuration `ω : V → S`. -/
noncomputable def boundaryPreModWeight (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (h : ↥E(H) → (V → S) → ℝ≥0) (Δ : Set V) (ω : V → S)
    (f : ↥E(H.subtypeTrace Δ)) (σΔ : ↥Δ → S) : ℝ≥0 :=
  ∏ e ∈ boundaryWeightFiber H hH Δ f, h e (spliceSet Δ σΔ ω)

/-- Definitional unfolding of `boundaryPreModWeight`. -/
lemma boundaryPreModWeight_def (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (h : ↥E(H) → (V → S) → ℝ≥0) (Δ : Set V) (ω : V → S)
    (f : ↥E(H.subtypeTrace Δ)) (σΔ : ↥Δ → S) :
    boundaryPreModWeight H hH h Δ ω f σΔ =
      ∏ e ∈ boundaryWeightFiber H hH Δ f, h e (spliceSet Δ σΔ ω) := rfl

/-- Boundary-conditioned lower weight bound on `H.subtypeTrace Δ`. -/
noncomputable def boundaryPreModLower (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (m : ↥E(H) → ℝ≥0) (Δ : Set V) (f : ↥E(H.subtypeTrace Δ)) : ℝ≥0 :=
  ∏ e ∈ boundaryWeightFiber H hH Δ f, m e

/-- Definitional unfolding of `boundaryPreModLower`. -/
lemma boundaryPreModLower_def (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (m : ↥E(H) → ℝ≥0) (Δ : Set V) (f : ↥E(H.subtypeTrace Δ)) :
    boundaryPreModLower H hH m Δ f = ∏ e ∈ boundaryWeightFiber H hH Δ f, m e := rfl

/-- Boundary-conditioned upper weight bound on `H.subtypeTrace Δ`. -/
noncomputable def boundaryPreModUpper (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (M : ↥E(H) → ℝ≥0) (Δ : Set V) (f : ↥E(H.subtypeTrace Δ)) : ℝ≥0 :=
  ∏ e ∈ boundaryWeightFiber H hH Δ f, M e

/-- Definitional unfolding of `boundaryPreModUpper`. -/
lemma boundaryPreModUpper_def (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (M : ↥E(H) → ℝ≥0) (Δ : Set V) (f : ↥E(H.subtypeTrace Δ)) :
    boundaryPreModUpper H hH M Δ f = ∏ e ∈ boundaryWeightFiber H hH Δ f, M e := rfl

/-- Under `IsPreModWeights H h m M`, the boundary-conditioned weights on `H.subtypeTrace Δ` satisfy
`IsPreModWeights`. -/
theorem isPreModWeights_boundaryPreModWeight [MeasurableSpace S] {H : Hypergraph V}
    (hH : H.IsLocallyFinite) {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (Δ : Set V) (ω : V → S) :
    IsPreModWeights (H.subtypeTrace Δ) (boundaryPreModWeight H hH h Δ ω)
      (boundaryPreModLower H hH m Δ) (boundaryPreModUpper H hH M Δ) := by
  refine ⟨fun f ↦ Finset.measurable_fun_prod _ fun e he ↦ ?_,
    fun f ↦ Finset.prod_pos fun e _ ↦ hw.m_pos e,
    fun f σΔ ↦ ⟨Finset.prod_le_prod fun e _ ↦ hw.m_le e _,
      Finset.prod_le_prod fun e _ ↦ hw.le_M e _⟩⟩
  have hm_sp : Measurable[cylinderEvents (X := fun _ : ↥Δ ↦ S) f.val,
      cylinderEvents (X := fun _ : V ↦ S) e.val] (fun σΔ : ↥Δ → S ↦ spliceSet Δ σΔ ω) := by
    rw [measurable_cylinderEvents_iff]; intro k hk
    by_cases hkΔ : k ∈ Δ
    · have hkf : (⟨k, hkΔ⟩ : ↥Δ) ∈ f.val := by
        have hk' : (⟨k, hkΔ⟩ : ↥Δ) ∈ (Subtype.val : ↥Δ → V) ⁻¹' e.val := hk
        rwa [(mem_boundaryWeightFiber_iff hH Δ).mp he] at hk'
      simpa [spliceSet_of_mem _ _ hkΔ] using
        measurable_cylinderEvent_apply (X := fun _ : ↥Δ ↦ S) hkf
    · rw [show (fun σΔ : ↥Δ → S ↦ spliceSet Δ σΔ ω k) = fun _ ↦ ω k from
        funext fun σΔ ↦ spliceSet_of_notMem _ _ hkΔ]
      exact measurable_const
  exact (hw.measurable_cylinderEvents e).comp hm_sp

private lemma preModProdWeight_spliceSet_eq_boundaryPreModWeight {H : Hypergraph V}
    (hH : H.IsLocallyFinite) (h : ↥E(H) → (V → S) → ℝ≥0) (Δ : Set V) (ω : V → S)
    (Λ : Finset ↥Δ) (σΔ : ↥Δ → S) :
    preModProdWeight H hH h (Λ.map ⟨Subtype.val, Subtype.val_injective⟩) (spliceSet Δ σΔ ω) =
      preModProdWeight (H.subtypeTrace Δ) (hH.subtypeTrace Δ)
        (boundaryPreModWeight H hH h Δ ω) Λ σΔ := by
  classical
  let ΛV : Finset V := Λ.map ⟨Subtype.val, Subtype.val_injective⟩
  rw [preModProdWeight_apply, preModProdWeight_apply]; simp_rw [boundaryPreModWeight_def]
  rw [← Finset.prod_biUnion fun f₁ _ f₂ _ hne ↦ Finset.disjoint_left.mpr fun e he1 he2 ↦
    hne (Subtype.ext <| by
      rw [← (mem_boundaryWeightFiber_iff hH Δ).mp he1,
        ← (mem_boundaryWeightFiber_iff hH Δ).mp he2])]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext e; simp only [Finset.mem_biUnion, Hypergraph.mem_edgesTouchingFinset_iff_exists,
    mem_boundaryWeightFiber_iff]
  constructor
  · rintro ⟨v, hvΛV, hve⟩; obtain ⟨d, hdΛ, rfl⟩ := Finset.mem_map.mp hvΛV
    exact ⟨⟨(Subtype.val : ↥Δ → V) ⁻¹' e.val, ⟨d, hve⟩, e.val, e.property, rfl⟩, ⟨d, hdΛ, hve⟩, rfl⟩
  · rintro ⟨f, ⟨d, hdΛ, hdf⟩, hge⟩; refine ⟨d.val, Finset.mem_map.mpr ⟨d, hdΛ, rfl⟩, ?_⟩
    change d ∈ (Subtype.val : ↥Δ → V) ⁻¹' e.val; rwa [hge]

/-- `boundarySpecKernel (preModKernel H hH h χ) Δ ω` equals `preModKernel` for the trace
hypergraph `H.subtypeTrace Δ` and boundary weights `boundaryPreModWeight H hH h Δ ω`. -/
theorem boundarySpecKernel_preModKernel_eq [MeasurableSpace S] {H : Hypergraph V}
    (hH : H.IsLocallyFinite) {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (χ : Measure S) [IsProbabilityMeasure χ]
    (Δ : Set V) (ω : V → S) :
    boundarySpecKernel (preModKernel H hH h χ) Δ ω =
      preModKernel (H.subtypeTrace Δ) (hH.subtypeTrace Δ)
        (boundaryPreModWeight H hH h Δ ω) χ := by
  classical
  ext Λ σΔ B hB
  let ΛV : Finset V := Λ.map ⟨Subtype.val, Subtype.val_injective⟩
  have hres_m : Measurable (Δ.domRestrict : (V → S) → (↥Δ → S)) :=
    measurable_pi_iff.mpr fun d ↦ measurable_pi_apply d.val
  have hwΔ := isPreModWeights_boundaryPreModWeight hH hw Δ ω
  rw [boundarySpecKernel_apply, Measure.map_apply hres_m hB,
    ← lintegral_indicator_one (hres_m hB), ← lintegral_indicator_one hB,
    lintegral_preModKernel hH hw χ ΛV (spliceSet Δ σΔ ω) (measurable_one.indicator (hres_m hB)),
    lintegral_preModKernel (hH.subtypeTrace Δ) hwΔ χ Λ σΔ (measurable_one.indicator hB)]
  let eΛ : ↥Λ ≃ ↥ΛV :=
    { toFun := fun d ↦ ⟨d.val.val, Finset.mem_map.mpr ⟨d.val, d.property, rfl⟩⟩
      invFun := fun v ↦
        have hv : v.val ∈ Δ := by
          rcases Finset.mem_map.mp v.property with ⟨d, _, hdv⟩; exact hdv ▸ d.property
        ⟨⟨v.val, hv⟩, by
          rcases Finset.mem_map.mp v.property with ⟨d, hd, hdv⟩
          exact (Subtype.ext hdv : d = ⟨v.val, hv⟩) ▸ hd⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let Ψ : (↥Λ → S) ≃ᵐ (↥ΛV → S) := MeasurableEquiv.piCongrLeft (fun _ : ↥ΛV ↦ S) eΛ
  have hmp : MeasurePreserving Ψ (Measure.pi fun _ ↦ χ) (Measure.pi fun _ ↦ χ) :=
    measurePreserving_piCongrLeft (fun _ : ↥ΛV ↦ χ) eΛ
  have hpatch_res : ∀ ξ : ↥Λ → S,
      Δ.domRestrict (patchFinset ΛV (Ψ ξ) (spliceSet Δ σΔ ω)) = patchFinset Λ ξ σΔ := fun ξ ↦ by
    ext d; by_cases hdΛ : d ∈ Λ
    · have hdΛV : d.val ∈ ΛV := Finset.mem_map.mpr ⟨d, hdΛ, rfl⟩
      have hΨ_eq : Ψ ξ ⟨d.val, hdΛV⟩ = ξ ⟨d, hdΛ⟩ :=
        MeasurableEquiv.piCongrLeft_apply_apply eΛ (β := fun _ : ↥ΛV ↦ S) ξ ⟨d, hdΛ⟩
      simp [hdΛV, hdΛ, hΨ_eq]
    · have hdΛV : d.val ∉ ΛV := fun hm ↦ by
        rcases Finset.mem_map.mp hm with ⟨d', hd', hdd'⟩
        exact hdΛ ((Subtype.ext hdd'.symm) ▸ hd')
      simp [hdΛV, hdΛ, d.property]
  have hsp : ∀ ξ : ↥Λ → S, patchFinset ΛV (Ψ ξ) (spliceSet Δ σΔ ω) =
      spliceSet Δ (patchFinset Λ ξ σΔ) ω := fun ξ ↦ by
    ext k; by_cases hkΔ : k ∈ Δ
    · simpa [spliceSet_of_mem _ _ hkΔ] using congrArg (fun f : ↥Δ → S ↦ f ⟨k, hkΔ⟩) (hpatch_res ξ)
    · have hkΛV : k ∉ ΛV := fun hm ↦ by
        rcases Finset.mem_map.mp hm with ⟨d, _, rfl⟩; exact hkΔ d.property
      simp [hkΛV, hkΔ]
  have hZ_eq : preModPartition H hH h χ ΛV (spliceSet Δ σΔ ω) =
      preModPartition (H.subtypeTrace Δ) (hH.subtypeTrace Δ)
        (boundaryPreModWeight H hH h Δ ω) χ Λ σΔ := by
    have hm_w : Measurable fun ξV : ↥ΛV → S ↦
        (preModProdWeight H hH h ΛV (patchFinset ΛV ξV (spliceSet Δ σΔ ω)) : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp
        ((measurable_preModProdWeight hH hw ΛV).comp (measurable_patchFinset_left ΛV _))
    rw [preModPartition_def, preModPartition_def, ← hmp.map_eq,
      lintegral_map (f := fun ξV : ↥ΛV → S ↦
        (preModProdWeight H hH h ΛV (patchFinset ΛV ξV (spliceSet Δ σΔ ω)) : ℝ≥0∞))
        hm_w Ψ.measurable]
    exact lintegral_congr fun ξ ↦ congrArg ((↑) : ℝ≥0 → ℝ≥0∞)
      (by rw [hsp ξ, preModProdWeight_spliceSet_eq_boundaryPreModWeight])
  have hm_L : Measurable fun σ ↦ (preModProdWeight H hH h ΛV σ : ℝ≥0∞) *
      (Δ.domRestrict ⁻¹' B).indicator 1 σ :=
    (measurable_coe_nnreal_ennreal.comp (measurable_preModProdWeight hH hw ΛV)).mul
      (measurable_one.indicator (hres_m hB))
  have hm_R : Measurable fun σ' ↦ (preModProdWeight (H.subtypeTrace Δ) (hH.subtypeTrace Δ)
      (boundaryPreModWeight H hH h Δ ω) Λ σ' : ℝ≥0∞) * B.indicator 1 σ' :=
    (measurable_coe_nnreal_ennreal.comp
      (measurable_preModProdWeight (hH.subtypeTrace Δ) hwΔ Λ)).mul (measurable_one.indicator hB)
  have hnum_eq :
      ∫⁻ σ, (preModProdWeight H hH h ΛV σ : ℝ≥0∞) *
          (Δ.domRestrict ⁻¹' B).indicator 1 σ ∂(preModRefKernel χ ΛV (spliceSet Δ σΔ ω)) =
        ∫⁻ σ', (preModProdWeight (H.subtypeTrace Δ) (hH.subtypeTrace Δ)
            (boundaryPreModWeight H hH h Δ ω) Λ σ' : ℝ≥0∞) *
            B.indicator 1 σ' ∂(preModRefKernel χ Λ σΔ) := by
    rw [lintegral_preModRefKernel χ ΛV (spliceSet Δ σΔ ω) hm_L,
      lintegral_preModRefKernel χ Λ σΔ hm_R, ← hmp.map_eq]
    have hmap := lintegral_map (μ := Measure.pi fun _ ↦ χ)
      (hm_L.comp (measurable_patchFinset_left ΛV (spliceSet Δ σΔ ω))) Ψ.measurable
    dsimp only [Function.comp_apply] at hmap; rw [hmap]
    refine lintegral_congr fun ξ ↦ ?_
    have hind : (Δ.domRestrict ⁻¹' B).indicator (1 : (V → S) → ℝ≥0∞)
          (patchFinset ΛV (Ψ ξ) (spliceSet Δ σΔ ω)) =
        B.indicator 1 (patchFinset Λ ξ σΔ) := by
      rw [hsp ξ, Set.indicator_apply, Set.indicator_apply, mem_preimage, spliceSet_restrict]; simp
    rw [hind, hsp ξ, preModProdWeight_spliceSet_eq_boundaryPreModWeight]
  rw [hZ_eq, hnum_eq]

/-- Monotonicity of the Dobrushin row-sum bound under boundary restriction `H.subtypeTrace Δ`. -/
theorem preModDobrushinBound_subtypeTrace_le {H : Hypergraph V} (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) {m M : ↥E(H) → ℝ≥0}
    (hmM : ∀ e : ↥E(H), 0 < m e ∧ m e ≤ M e) (Δ : Set V) (x : ↥Δ) :
    preModDobrushinBound (H.subtypeTrace Δ) (hH.subtypeTrace Δ)
        (H.finite_edges_subtypeTrace hfin Δ)
        (boundaryPreModLower H hH m Δ) (boundaryPreModUpper H hH M Δ) x ≤
      preModDobrushinBound H hH hfin m M x.val := by
  classical
  rw [preModDobrushinBound_def, preModDobrushinBound_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hosc_eq : ∀ f : ↥E(H.subtypeTrace Δ),
      preModLogOsc (boundaryPreModLower H hH m Δ f) (boundaryPreModUpper H hH M Δ f) =
        ∑ e ∈ boundaryWeightFiber H hH Δ f, preModLogOsc (m e) (M e) := fun f ↦ by
    rw [preModLogOsc_def, boundaryPreModLower_def, boundaryPreModUpper_def, NNReal.coe_prod,
      NNReal.coe_prod,
      Real.log_prod (fun e _ ↦ (NNReal.coe_pos.mpr ((hmM e).1.trans_le (hmM e).2)).ne'),
      Real.log_prod (fun e _ ↦ (NNReal.coe_pos.mpr (hmM e).1).ne'), ← Finset.sum_sub_distrib]; rfl
  have hcard_le : ∀ f : ↥E(H.subtypeTrace Δ), ∀ e ∈ boundaryWeightFiber H hH Δ f,
      ((H.subtypeTrace Δ).edgeVertexFinset (H.finite_edges_subtypeTrace hfin Δ) f).card ≤
        (H.edgeVertexFinset hfin e).card := fun f e he ↦ by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_le_card fun v hv ↦ ?_
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    rw [H.mem_edgeVertexFinset_iff]
    rw [(H.subtypeTrace Δ).mem_edgeVertexFinset_iff] at hd
    change d ∈ (Subtype.val : ↥Δ → V) ⁻¹' e.val; rwa [(mem_boundaryWeightFiber_iff hH Δ).mp he]
  have hterm_le : ∀ f ∈ (H.subtypeTrace Δ).incEdgesSubFinset (hH.subtypeTrace Δ) x,
      (((H.subtypeTrace Δ).edgeVertexFinset (H.finite_edges_subtypeTrace hfin Δ) f).card -
          1 : ℝ) *
          preModLogOsc (boundaryPreModLower H hH m Δ f) (boundaryPreModUpper H hH M Δ f) ≤
        ∑ e ∈ boundaryWeightFiber H hH Δ f,
          ((H.edgeVertexFinset hfin e).card - 1 : ℝ) * preModLogOsc (m e) (M e) := fun f _ ↦ by
    rw [hosc_eq f, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_right ?_
      (preModLogOsc_nonneg (hmM e).1 (hmM e).2)
    have hcle :
        (((H.subtypeTrace Δ).edgeVertexFinset (H.finite_edges_subtypeTrace hfin Δ) f).card : ℝ) ≤
          ((H.edgeVertexFinset hfin e).card : ℝ) := by exact_mod_cast hcard_le f e he
    linarith
  refine (Finset.sum_le_sum hterm_le).trans_eq ?_
  rw [← Finset.sum_biUnion fun f₁ _ f₂ _ hne ↦ Finset.disjoint_left.mpr fun e he1 he2 ↦
    hne (Subtype.ext <| by
      rw [← (mem_boundaryWeightFiber_iff hH Δ).mp he1,
        ← (mem_boundaryWeightFiber_iff hH Δ).mp he2])]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e; simp only [Finset.mem_biUnion, Hypergraph.mem_incEdgesSubFinset_iff,
    mem_boundaryWeightFiber_iff]
  exact ⟨fun ⟨_, hxf, hfe⟩ ↦ by change x ∈ (Subtype.val : ↥Δ → V) ⁻¹' e.val; rwa [hfe],
    fun hxe ↦ ⟨⟨(Subtype.val : ↥Δ → V) ⁻¹' e.val, ⟨x, hxe⟩, e.val, e.property, rfl⟩, hxe, rfl⟩⟩

/-- Existence of a DLR-compatible probability measure for the boundary-conditioned specification
`boundarySpecKernel (preModKernel H hH h χ) Δ ω`. -/
theorem exists_isVolDLRCompatible_boundarySpecKernel [Countable V]
    [MeasurableSpace S] [StandardBorelSpace S] {H : Hypergraph V}
    (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ] (Δ : Set V) (ω : V → S) :
    ∃ Q : Measure (↥Δ → S), IsProbabilityMeasure Q ∧
      IsVolDLRCompatible (boundarySpecKernel (preModKernel H hH h χ) Δ ω) Q := by
  rw [boundarySpecKernel_preModKernel_eq hH hw χ Δ ω]
  exact exists_isVolDLRCompatible_preModKernel (hH.subtypeTrace Δ)
    (H.finite_edges_subtypeTrace hfin Δ)
    (isPreModWeights_boundaryPreModWeight hH hw Δ ω) χ

end BoundarySpec

end ProbabilityTheory
