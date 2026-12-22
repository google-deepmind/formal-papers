module

public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Banach–Steinhaus Bessel Characterization and ω-Independence

Uniform-boundedness characterizations of Bessel families, square-summable coefficient synthesis,
and ω-independent families in Banach and Hilbert spaces over `𝕜` (`[RCLike 𝕜]` or
`[NontriviallyNormedField 𝕜]`).

## Main declarations

- Sequence embedding (`InnerProductSpace`): `memℓp_two_iff_summable_norm_sq`,
  `lpOfSummableNormSq`, `lpOfSummableNormSq_def`, `coe_lpOfSummableNormSq`,
  `lpOfSummableNormSq_apply`.
- Banach–Steinhaus Bessel characterization (`InnerProductSpace`):
  `isBesselFamily_iff_forall_summable_inner`, `isBesselFamily_iff_summable_sq_smul`,
  `IsBesselFamily.hasSum_of_summable_norm_sq`,
  `IsBesselFamily.synthesisCLM_mem_topologicalClosure_span`,
  `IsBesselFamily.hasSum_smul_mem_topologicalClosure_span`.
- `ω`-independence (`InnerProductSpace`): `OmegaIndependent`, `omegaIndependent_def`,
  `omegaIndependent_iff`, `OmegaIndependent.ne_zero`, `OmegaIndependent.injective`,
  `OmegaIndependent.linearIndependent`, `omegaIndependent_comp_equiv_iff`,
  `OmegaIndependent.of_comp_clm`, `omegaIndependent_map_continuousLinearEquiv_iff`,
  `omegaIndependent_map_linearIsometryEquiv_iff`.
- Frame/basis bridges (`InnerProductSpace`): `IsMinimalFamily.omegaIndependent`,
  `Orthonormal.omegaIndependent`, `IsRieszSequence.omegaIndependent`,
  `IsBesselFamily.injective_synthesisCLM_of_omegaIndependent`,
  `IsHilbertFrame.isRieszBasis_of_omegaIndependent`,
  `isRieszBasis_iff_isHilbertFrame_and_omegaIndependent`.
- Non-vacuity and sharpness witnesses (`InnerProductSpace`):
  `exists_summable_inner_not_isBesselFamily_incomplete`,
  `exists_linearIndependent_not_omegaIndependent_l2`.

## References

* Philipp Grohs, Lukas Liehr, *On foundational discretization barriers in STFT phase retrieval*,
  arXiv:2111.02227 (2021) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Square-summable sequence embedding into `ℓ²` -/

section SequenceEmbedding

variable {ι E : Type*} [NormedAddCommGroup E]

/-- A sequence `c : ι → E` lies in `ℓ²(ι, E)` iff `fun i ↦ ‖c i‖ ^ 2` is summable. -/
theorem memℓp_two_iff_summable_norm_sq {c : ι → E} :
    Memℓp c 2 ↔ Summable (fun i ↦ ‖c i‖ ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; positivity
  simpa [h2, Real.rpow_two] using memℓp_gen_iff (E := fun _ : ι ↦ E) (p := 2) hpos

/-- Embeds a square-summable family `c : ι → E` (`Summable (fun i ↦ ‖c i‖ ^ 2)`) as an element
of `lp (fun _ : ι ↦ E) 2`. -/
def lpOfSummableNormSq {c : ι → E} (hc : Summable (fun i ↦ ‖c i‖ ^ 2)) :
    lp (fun _ : ι ↦ E) 2 :=
  ⟨c, memℓp_two_iff_summable_norm_sq.mpr hc⟩

/-- Definitional equation for `InnerProductSpace.lpOfSummableNormSq`. -/
theorem lpOfSummableNormSq_def {c : ι → E} (hc : Summable (fun i ↦ ‖c i‖ ^ 2)) :
    lpOfSummableNormSq hc = ⟨c, memℓp_two_iff_summable_norm_sq.mpr hc⟩ := by rfl

/-- Underlying sequence of `InnerProductSpace.lpOfSummableNormSq`. -/
@[simp, grind =]
theorem coe_lpOfSummableNormSq {c : ι → E} (hc : Summable (fun i ↦ ‖c i‖ ^ 2)) :
    ((lpOfSummableNormSq hc : lp (fun _ : ι ↦ E) 2) : ι → E) = c := by rfl

/-- Coordinate evaluation of `InnerProductSpace.lpOfSummableNormSq`. -/
@[simp, grind =]
theorem lpOfSummableNormSq_apply {c : ι → E} (hc : Summable (fun i ↦ ‖c i‖ ^ 2)) (i : ι) :
    (lpOfSummableNormSq hc : lp (fun _ : ι ↦ E) 2) i = c i := by rfl

end SequenceEmbedding

/-! ### Banach–Steinhaus characterization of Bessel families -/

section BesselBanachSteinhaus

private def finsetAnalysisCLM {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [DecidableEq ι] (v : ι → H) (F : Finset ι) :
    H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
  ∑ i ∈ F, (innerSL 𝕜 (v i)).smulRight (lp.single 2 i (1 : 𝕜))

private theorem finsetAnalysisCLM_apply {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [DecidableEq ι] (v : ι → H) (F : Finset ι) (x : H) :
    finsetAnalysisCLM (𝕜 := 𝕜) v F x = ∑ i ∈ F, lp.single 2 i ⟪v i, x⟫_𝕜 := by
  simp only [finsetAnalysisCLM, sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext j
  simp [lp.single_apply, Pi.single_apply]

private theorem norm_finsetAnalysisCLM_apply_sq {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [DecidableEq ι] (v : ι → H) (F : Finset ι) (x : H) :
    ‖finsetAnalysisCLM (𝕜 := 𝕜) v F x‖ ^ 2 = ∑ i ∈ F, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hn := lp.norm_sum_single (E := fun _ : ι ↦ 𝕜) (p := 2) (by rw [h2]; positivity)
    (fun i ↦ ⟪v i, x⟫_𝕜) F
  rw [finsetAnalysisCLM_apply]
  rw [h2] at hn
  simpa [Real.rpow_two] using hn

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Banach–Steinhaus Bessel characterization**: in a complete Hilbert space `H`, a family
`v : ι → H` admits a finite Bessel bound `B` iff `i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2` is summable for every
`x : H`. -/
theorem isBesselFamily_iff_forall_summable_inner [CompleteSpace H] {v : ι → H} :
    (∃ B : ℝ, IsBesselFamily 𝕜 v B) ↔ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) := by
  classical
  refine ⟨fun ⟨_, hv⟩ x ↦ hv.summable x, fun hsum ↦ ?_⟩
  have hbdd : ∀ x : H, ∃ M : ℝ, ∀ F : Finset ι,
      ‖finsetAnalysisCLM (𝕜 := 𝕜) v F x‖ ≤ M := fun x ↦ by
    refine ⟨√(∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2), fun F ↦ ?_⟩
    have hfin : ∑ i ∈ F, ‖⟪v i, x⟫_𝕜‖ ^ 2 ≤ ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 :=
      (hsum x).sum_le_tsum F fun _ _ ↦ sq_nonneg _
    rw [← Real.sqrt_sq (norm_nonneg _), norm_finsetAnalysisCLM_apply_sq]
    exact Real.sqrt_le_sqrt hfin
  obtain ⟨C, hC⟩ := banach_steinhaus hbdd
  refine ⟨(max C 0) ^ 2, isBesselFamily_iff.mpr ⟨sq_nonneg _, fun x ↦ ?_⟩⟩
  have hfin : ∀ F : Finset ι, ∑ i ∈ F, ‖⟪v i, x⟫_𝕜‖ ^ 2 ≤ (max C 0) ^ 2 * ‖x‖ ^ 2 := fun F ↦ by
    have hnorm : ‖finsetAnalysisCLM (𝕜 := 𝕜) v F x‖ ≤ max C 0 * ‖x‖ :=
      ((finsetAnalysisCLM (𝕜 := 𝕜) v F).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right ((hC F).trans (le_max_left C 0)) (norm_nonneg x))
    rw [← norm_finsetAnalysisCLM_apply_sq]
    calc ‖finsetAnalysisCLM (𝕜 := 𝕜) v F x‖ ^ 2 ≤ (max C 0 * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (max C 0) ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
  have hs := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

/-- Characterization of Bessel families in a complete Hilbert space by unconditional convergence of
all `ℓ²`-weighted synthesis series `∑' i, c i • v i` expressed via `Summable (‖c ·‖ ^ 2)`. -/
theorem isBesselFamily_iff_summable_sq_smul [CompleteSpace H] {v : ι → H} :
    (∃ B : ℝ, IsBesselFamily 𝕜 v B) ↔
      ∀ c : ι → 𝕜, Summable (fun i ↦ ‖c i‖ ^ 2) → Summable (fun i ↦ c i • v i) := by
  rw [isBesselFamily_iff_summable_lp_smul]
  exact ⟨fun h c hc ↦ h (lpOfSummableNormSq hc),
    fun h c ↦ h c (memℓp_two_iff_summable_norm_sq.mp (lp.memℓp c))⟩

/-- Unconditional synthesis of a square-summable coefficient sequence `c : ι → 𝕜` against a Bessel
family `v` in a complete Hilbert space `H`. -/
theorem IsBesselFamily.hasSum_of_summable_norm_sq [CompleteSpace H] {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) {c : ι → 𝕜} (hc : Summable (fun i ↦ ‖c i‖ ^ 2)) :
    HasSum (fun i ↦ c i • v i) (hv.synthesisCLM (lpOfSummableNormSq hc)) := by
  simpa using hv.hasSum_synthesisCLM (lpOfSummableNormSq hc)

/-- For a Bessel family `v` in a complete Hilbert space `H`, every synthesis vector `T_v^* c` lies
in the closed linear span of `{v i | i : ι}`. -/
theorem IsBesselFamily.synthesisCLM_mem_topologicalClosure_span [CompleteSpace H] {v : ι → H}
    {B : ℝ} (hv : IsBesselFamily 𝕜 v B) (c : lp (fun _ : ι ↦ 𝕜) 2) :
    hv.synthesisCLM c ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure :=
  mem_closure_of_tendsto (hv.hasSum_synthesisCLM c)
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩))

/-- Every square-summable sequence `c : ι → 𝕜` synthesizes unconditionally into the closed linear
span of a Bessel family `v` in a complete Hilbert space `H`. -/
theorem IsBesselFamily.hasSum_smul_mem_topologicalClosure_span [CompleteSpace H] {v : ι → H}
    {B : ℝ} (hv : IsBesselFamily 𝕜 v B) {c : ι → 𝕜} (hc : Summable (fun i ↦ ‖c i‖ ^ 2)) :
    ∃ x ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure, HasSum (fun i ↦ c i • v i) x :=
  ⟨hv.synthesisCLM (lpOfSummableNormSq hc),
    hv.synthesisCLM_mem_topologicalClosure_span (lpOfSummableNormSq hc),
    hv.hasSum_of_summable_norm_sq hc⟩

end BesselBanachSteinhaus

/-! ### `ω`-Independence in topological modules and normed spaces -/

section OmegaIndependentDefs

variable {𝕜 E ι : Type*} [Zero 𝕜] [AddCommMonoid E] [TopologicalSpace E] [SMul 𝕜 E]

variable (𝕜) in
/-- A family `v : ι → E` in a topological `𝕜`-module is `ω`-independent if no nonzero coefficient
family `c : ι → 𝕜` satisfies the unconditionally convergent relation `∑' i, c i • v i = 0`. -/
def OmegaIndependent (v : ι → E) : Prop :=
  ∀ c : ι → 𝕜, HasSum (fun i ↦ c i • v i) 0 → ∀ i : ι, c i = 0

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.OmegaIndependent`. -/
theorem omegaIndependent_def (v : ι → E) :
    OmegaIndependent 𝕜 v = ∀ c : ι → 𝕜, HasSum (fun i ↦ c i • v i) 0 → ∀ i : ι, c i = 0 := by rfl

/-- Characterization of `InnerProductSpace.OmegaIndependent`. -/
@[simp, grind =]
theorem omegaIndependent_iff {v : ι → E} :
    OmegaIndependent 𝕜 v ↔ ∀ c : ι → 𝕜, HasSum (fun i ↦ c i • v i) 0 → ∀ i : ι, c i = 0 := by
  rfl

/-- Equivalence of `OmegaIndependent` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem omegaIndependent_comp_equiv_iff {ι' : Type*} {v : ι → E} (σ : ι' ≃ ι) :
    OmegaIndependent 𝕜 (v ∘ σ) ↔ OmegaIndependent 𝕜 v := by
  refine ⟨fun h c hc i ↦ ?_, fun h c hc i' ↦ ?_⟩
  · have h' : HasSum (fun j' : ι' ↦ c (σ j') • (v ∘ σ) j') 0 :=
      (σ.hasSum_iff (f := fun j ↦ c j • v j)).mpr hc
    simpa using h (c ∘ σ) h' (σ.symm i)
  · have h' : HasSum (fun j : ι ↦ c (σ.symm j) • v j) 0 := by
      rw [← σ.hasSum_iff]
      simpa [Function.comp_def] using hc
    simpa using h (c ∘ σ.symm) h' (σ i')

end OmegaIndependentDefs

section OmegaIndependentBasic

variable {𝕜 E ι : Type*} [Ring 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]

/-- Every element of an `ω`-independent family is nonzero. -/
theorem OmegaIndependent.ne_zero [Nontrivial 𝕜] {v : ι → E} (hω : OmegaIndependent 𝕜 v)
    (i : ι) : v i ≠ 0 := by
  classical
  intro hvi
  let c : ι → 𝕜 := Pi.single i (1 : 𝕜)
  have h0 : (fun j ↦ c j • v j) = 0 := funext fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [hvi]
    · simp [c, Pi.single_eq_of_ne hji]
  have hsum : HasSum (fun j ↦ c j • v j) 0 := by
    rw [h0]
    exact hasSum_zero
  have hc := hω c hsum i
  simp [c] at hc

/-- Every `ω`-independent family is injective. -/
theorem OmegaIndependent.injective [Nontrivial 𝕜] {v : ι → E} (hω : OmegaIndependent 𝕜 v) :
    Function.Injective v := by
  classical
  intro i j hij
  by_contra hne
  let c : ι → 𝕜 := Pi.single i (1 : 𝕜) - Pi.single j (1 : 𝕜)
  have hsupp : ∀ k : ι, k ∉ ({i, j} : Finset ι) → c k • v k = 0 := fun k hk ↦ by
    have hki : k ≠ i := fun h ↦ hk (by simp [h])
    have hkj : k ≠ j := fun h ↦ hk (by simp [h])
    simp [c, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  have hfin : ∑ k ∈ ({i, j} : Finset ι), c k • v k = 0 := by
    rw [Finset.sum_pair hne]
    simp [c, hne, Ne.symm hne, hij]
  have hc := hω c (by simpa [hfin] using hasSum_sum_of_ne_finset_zero hsupp) i
  simp [c, hne] at hc

/-- Every `ω`-independent family is linearly independent over `𝕜`. -/
theorem OmegaIndependent.linearIndependent {v : ι → E} (hω : OmegaIndependent 𝕜 v) :
    LinearIndependent 𝕜 v := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
  have hsupp : ∀ i : ι, i ∉ c.support → c i • v i = 0 := fun i hi ↦ by
    simp [Finsupp.notMem_support_iff.mp hi]
  ext i
  exact hω c (by simpa [hc] using hasSum_sum_of_ne_finset_zero hsupp) i

end OmegaIndependentBasic

section OmegaIndependentTransfer

variable {𝕜 E E' ι : Type*} [Semiring 𝕜]
  [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommMonoid E'] [TopologicalSpace E'] [Module 𝕜 E']

/-- If `f : E →L[𝕜] E'` is continuous `𝕜`-linear and `fun i ↦ f (v i)` is `ω`-independent,
then `v` is `ω`-independent. -/
theorem OmegaIndependent.of_comp_clm {v : ι → E} (f : E →L[𝕜] E')
    (hω : OmegaIndependent 𝕜 (fun i ↦ f (v i))) :
    OmegaIndependent 𝕜 v := fun c hc ↦ hω c (by
  simpa only [Function.comp_def, map_smul, map_zero] using hc.map f f.continuous)

/-- Invariance of `OmegaIndependent` under a continuous linear equivalence `e : E ≃L[𝕜] E'`. -/
theorem omegaIndependent_map_continuousLinearEquiv_iff {v : ι → E} (e : E ≃L[𝕜] E') :
    OmegaIndependent 𝕜 (fun i ↦ e (v i)) ↔ OmegaIndependent 𝕜 v :=
  ⟨fun h ↦ h.of_comp_clm (e : E →L[𝕜] E'),
    fun h ↦ OmegaIndependent.of_comp_clm (e.symm : E' →L[𝕜] E) (by simpa using h)⟩

end OmegaIndependentTransfer

section OmegaIndependentIsometry

variable {𝕜 H H' ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] [NormedAddCommGroup H'] [NormedSpace 𝕜 H']

/-- Invariance of `OmegaIndependent` under a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem omegaIndependent_map_linearIsometryEquiv_iff {v : ι → H} (e : H ≃ₗᵢ[𝕜] H') :
    OmegaIndependent 𝕜 (fun i ↦ e (v i)) ↔ OmegaIndependent 𝕜 v :=
  omegaIndependent_map_continuousLinearEquiv_iff e.toContinuousLinearEquiv

end OmegaIndependentIsometry

/-! ### Minimal, orthonormal, Riesz, and frame bridges -/

section Bridges

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every minimal family in an inner product space is `ω`-independent. -/
theorem IsMinimalFamily.omegaIndependent {v : ι → H} (hm : IsMinimalFamily 𝕜 v) :
    OmegaIndependent 𝕜 v := by
  classical
  intro c hsum i
  by_contra hci
  let g : Finset ι → H := fun F ↦ ∑ j ∈ F.erase i, (-(c i)⁻¹ * c j) • v j
  have hmem : ∀ F : Finset ι, g F ∈ Submodule.span 𝕜 (v '' {j : ι | j ≠ i}) := fun F ↦
    Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.ne_of_mem_erase hj, rfl⟩)
  have htend : Tendsto g atTop (𝓝 (v i)) := by
    have hev : ∀ᶠ F : Finset ι in atTop,
        g F = -(c i)⁻¹ • (∑ j ∈ F, c j • v j) + v i := by
      refine Filter.eventually_atTop.mpr ⟨{i}, fun F hF ↦ ?_⟩
      have hiF : i ∈ F := hF (Finset.mem_singleton_self i)
      have hsplit := Finset.add_sum_erase F (fun j ↦ c j • v j) hiF
      have herase : ∑ j ∈ F.erase i, c j • v j = (∑ j ∈ F, c j • v j) - c i • v i :=
        eq_sub_of_add_eq' hsplit
      calc g F = -(c i)⁻¹ • ∑ j ∈ F.erase i, c j • v j := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
        _ = -(c i)⁻¹ • ((∑ j ∈ F, c j • v j) - c i • v i) := by rw [herase]
        _ = -(c i)⁻¹ • (∑ j ∈ F, c j • v j) + (c i)⁻¹ • (c i • v i) := by
            rw [smul_sub, neg_smul, neg_smul, sub_neg_eq_add]
        _ = -(c i)⁻¹ • (∑ j ∈ F, c j • v j) + v i := by
            rw [smul_smul, inv_mul_cancel₀ hci, one_smul]
    have hlim : Tendsto (fun F : Finset ι ↦ -(c i)⁻¹ • (∑ j ∈ F, c j • v j) + v i) atTop
        (𝓝 (-(c i)⁻¹ • (0 : H) + v i)) :=
      (((continuous_const_smul (-(c i)⁻¹)).tendsto (0 : H)).comp hsum).add_const (v i)
    rw [smul_zero, zero_add] at hlim
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  exact (isMinimalFamily_iff.mp hm) i (mem_closure_of_tendsto htend (Eventually.of_forall hmem))

/-- Every orthonormal family in an inner product space is `ω`-independent. -/
theorem _root_.Orthonormal.omegaIndependent {v : ι → H} (hv : Orthonormal 𝕜 v) :
    OmegaIndependent 𝕜 v :=
  hv.isMinimalFamily.omegaIndependent

/-- Every `(A, B)`-Riesz sequence in an inner product space is `ω`-independent. -/
theorem IsRieszSequence.omegaIndependent {v : ι → H} {A B : ℝ} (hr : IsRieszSequence 𝕜 v A B) :
    OmegaIndependent 𝕜 v :=
  hr.isMinimalFamily.omegaIndependent

/-- The synthesis operator of an `ω`-independent Bessel family in a complete Hilbert space is
injective. -/
theorem IsBesselFamily.injective_synthesisCLM_of_omegaIndependent [CompleteSpace H] {v : ι → H}
    {B : ℝ} (hv : IsBesselFamily 𝕜 v B) (hω : OmegaIndependent 𝕜 v) :
    Function.Injective hv.synthesisCLM := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  ext i
  exact hω c (hc ▸ hv.hasSum_synthesisCLM c) i

/-- Every `ω`-independent `(A, B)`-Hilbert frame in a complete Hilbert space is an `(A, B)`-Riesz
basis with the same frame bounds. -/
theorem IsHilbertFrame.isRieszBasis_of_omegaIndependent [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (hω : OmegaIndependent 𝕜 v) : IsRieszBasis 𝕜 v A B :=
  hf.isRieszBasis_of_injective_synthesisCLM
    (hf.isBesselFamily.injective_synthesisCLM_of_omegaIndependent hω)

/-- Characterization of Riesz bases in a complete Hilbert space: a family is an `(A, B)`-Riesz
basis if and only if it is both an `(A, B)`-Hilbert frame and `ω`-independent. -/
theorem isRieszBasis_iff_isHilbertFrame_and_omegaIndependent [CompleteSpace H] {v : ι → H}
    {A B : ℝ} : IsRieszBasis 𝕜 v A B ↔ IsHilbertFrame 𝕜 v A B ∧ OmegaIndependent 𝕜 v :=
  ⟨fun hb ↦ ⟨hb.isHilbertFrame, (isRieszBasis_iff.mp hb).1.omegaIndependent⟩,
    fun ⟨hf, hω⟩ ↦ hf.isRieszBasis_of_omegaIndependent hω⟩

end Bridges

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def finSuppSpan : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ))

private noncomputable def scaledUnitFinSupp (n : ℕ) : finSuppSpan :=
  ⟨((n : ℂ) + 1) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ),
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)⟩

/-- Sharpness of completeness in `isBesselFamily_iff_forall_summable_inner`: on the incomplete inner
product space of finitely supported `ℓ²(ℕ, ℂ)` sequences, `n ↦ (n + 1) • e_n` has finite
analysis series `∑_n ‖⟪v_n, x⟫‖²` for every `x`, yet fails to be `B`-Bessel for any `B : ℝ`. -/
theorem exists_summable_inner_not_isBesselFamily_incomplete :
    ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S) (v : ℕ → S),
      (∀ x : S, Summable fun n ↦ ‖⟪v n, x⟫_ℂ‖ ^ 2) ∧ ∀ B : ℝ, ¬ IsBesselFamily ℂ v B := by
  refine ⟨finSuppSpan, inferInstance, inferInstance, scaledUnitFinSupp, fun x ↦ ?_, fun B hB ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp x.property
    refine summable_of_ne_finset_zero (s := c.support) fun n hn ↦ ?_
    have hxn : (x.val : ℕ → ℂ) n = 0 := by
      have hval := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (u : ℕ → ℂ) n) hc.symm
      rw [hval, Finsupp.sum]
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        lp.single_apply, Pi.single_apply]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have hkn : n ≠ k := fun h ↦ hn (h ▸ hk)
        simp [hkn]
    have hinner : ⟪scaledUnitFinSupp n, x⟫_ℂ = 0 := by
      rw [Submodule.coe_inner]
      change ⟪((n : ℂ) + 1) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), x.val⟫_ℂ = 0
      rw [inner_smul_left, lp.inner_single_left]
      simp [hxn]
    simp [hinner]
  · obtain ⟨N, hN⟩ := exists_nat_gt B
    let eN : finSuppSpan :=
      ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (1 : ℂ), Submodule.subset_span ⟨N, rfl⟩⟩
    have heN : ‖eN‖ = 1 := by
      change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (1 : ℂ)‖ = 1
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      simp
    have htsum := hB.tsum_le eN
    have hsingle : ‖⟪scaledUnitFinSupp N, eN⟫_ℂ‖ ^ 2 ≤
        ∑' n : ℕ, ‖⟪scaledUnitFinSupp n, eN⟫_ℂ‖ ^ 2 :=
      (hB.summable eN).le_tsum N fun _ _ ↦ sq_nonneg _
    have hval : ‖⟪scaledUnitFinSupp N, eN⟫_ℂ‖ ^ 2 = ((N : ℝ) + 1) ^ 2 := by
      have hinner : ⟪scaledUnitFinSupp N, eN⟫_ℂ = ((N : ℂ) + 1) := by
        rw [Submodule.coe_inner]
        change ⟪((N : ℂ) + 1) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (1 : ℂ),
          lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (1 : ℂ)⟫_ℂ = _
        rw [inner_smul_left, lp.inner_single_left]
        simp [lp.single_apply]
      rw [hinner, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [heN, one_pow, mul_one] at htsum
    rw [hval] at hsingle
    have hsq_le : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    linarith [hsingle.trans htsum]

private noncomputable def geomL2Vec : lp (fun _ : ℕ ↦ ℂ) 2 :=
  lpOfSummableNormSq (c := fun k : ℕ ↦ (2⁻¹ : ℂ) ^ (k + 1)) (by
    have h : (fun k : ℕ ↦ ‖(2⁻¹ : ℂ) ^ (k + 1)‖ ^ 2) = fun k : ℕ ↦ (4⁻¹ : ℝ) * (4⁻¹ : ℝ) ^ k := by
      funext k
      rw [norm_pow, norm_inv, Complex.norm_ofNat, ← pow_mul, mul_comm (k + 1) 2, pow_mul,
        pow_succ']
      norm_num
    rw [h]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

private noncomputable def linIndepNotOmegaSeq : ℕ → lp (fun _ : ℕ ↦ ℂ) 2
  | 0 => geomL2Vec
  | n + 1 => lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)

private lemma geomL2Vec_apply (n : ℕ) :
    (geomL2Vec : ℕ → ℂ) n = (2⁻¹ : ℂ) ^ (n + 1) :=
  lpOfSummableNormSq_apply _ n

private lemma hasSum_geomL2Vec :
    HasSum (fun n : ℕ ↦ ((2⁻¹ : ℂ) ^ (n + 1)) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ))
      geomL2Vec := by
  have hsingle := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top geomL2Vec
  have heq : (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (geomL2Vec n)) =
      fun n : ℕ ↦ ((2⁻¹ : ℂ) ^ (n + 1)) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) := by
    funext n
    have hsmul := lp.single_smul (E := fun _ : ℕ ↦ ℂ) (2 : ℝ≥0∞) n (geomL2Vec n) (1 : ℂ)
    rw [smul_eq_mul, mul_one, geomL2Vec_apply] at hsmul
    exact hsmul
  exact heq ▸ hsingle

/-- Strict separation on `ℓ²(ℕ, ℂ)` between algebraic linear independence and `ω`-independence:
the standard orthonormal basis `n ↦ lp.single 2 n 1` is `ω`-independent, whereas the modified
sequence `v 0 = ∑_{n=0}^∞ 2^{-(n+1)} e_n`, `v (n + 1) = e_n` is `ℂ`-linearly independent yet
fails to be `ω`-independent. -/
theorem exists_linearIndependent_not_omegaIndependent_l2 :
    OmegaIndependent ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) ∧
      ∃ v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2, LinearIndependent ℂ v ∧ ¬ OmegaIndependent ℂ v := by
  classical
  refine ⟨Orthonormal.omegaIndependent (orthonormal_iff_ite.mpr fun i j ↦ ?_),
    ⟨linIndepNotOmegaSeq, ?_, ?_⟩⟩
  · rw [lp.inner_single_left]
    simp [lp.single_apply, Pi.single_apply]
  · rw [linearIndependent_iff]
    intro c hc
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
    have hc0 : c 0 = 0 := by
      let N : ℕ := c.support.sup id + 1
      have hN : ∀ k ∈ c.support, k < N := fun k hk ↦
        Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
      have hcoord := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (u : ℕ → ℂ) N) hc
      simp only [FunLike.coe_sum, FunLike.coe_smul, FunLike.coe_zero, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
      have hzero : ∑ i ∈ c.support, c i * (linIndepNotOmegaSeq i : ℕ → ℂ) N =
          c 0 * (geomL2Vec : ℕ → ℂ) N := by
        by_cases h0 : (0 : ℕ) ∈ c.support
        · have hrest : ∑ k ∈ c.support.erase 0, c k * (linIndepNotOmegaSeq k : ℕ → ℂ) N = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rcases k with _ | m
            · exact absurd rfl (Finset.ne_of_mem_erase hk)
            · have hmk : m ≠ N := by
                have hlt := hN (m + 1) (Finset.mem_of_mem_erase hk)
                omega
              simp [linIndepNotOmegaSeq, lp.single_apply, Pi.single_eq_of_ne hmk.symm]
          rw [← Finset.add_sum_erase _ _ h0, hrest, add_zero]
          rfl
        · rw [Finsupp.notMem_support_iff.mp h0, zero_mul]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rcases k with _ | m
          · exact absurd hk h0
          · have hmk : m ≠ N := by
              have hlt := hN (m + 1) hk
              omega
            simp [linIndepNotOmegaSeq, lp.single_apply, Pi.single_eq_of_ne hmk.symm]
      rw [hzero, geomL2Vec_apply] at hcoord
      exact (mul_eq_zero.mp hcoord).resolve_right (pow_ne_zero _ (inv_ne_zero two_ne_zero))
    ext k
    rcases k with _ | m
    · exact hc0
    · have hcoord := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (u : ℕ → ℂ) m) hc
      simp only [FunLike.coe_sum, FunLike.coe_smul, FunLike.coe_zero, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
      by_cases hm : (m + 1) ∈ c.support
      · rw [← Finset.add_sum_erase _ _ hm] at hcoord
        have hrest : ∑ i ∈ c.support.erase (m + 1), c i * (linIndepNotOmegaSeq i : ℕ → ℂ) m = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rcases k with _ | j
            · simp [hc0]
            · have hjm : j ≠ m := fun h ↦ by subst h; simp at hk
              simp [linIndepNotOmegaSeq, lp.single_apply, Pi.single_eq_of_ne hjm.symm]
        rw [hrest, add_zero] at hcoord
        simpa [linIndepNotOmegaSeq, lp.single_apply] using hcoord
      · exact Finsupp.notMem_support_iff.mp hm
  · intro hω
    let c : ℕ → ℂ
      | 0 => 1
      | n + 1 => -((2⁻¹ : ℂ) ^ (n + 1))
    have hshift : HasSum (fun n : ℕ ↦ c (n + 1) • linIndepNotOmegaSeq (n + 1)) (-geomL2Vec) := by
      simpa only [c, linIndepNotOmegaSeq, neg_smul] using hasSum_geomL2Vec.neg
    have hsum : HasSum (fun n : ℕ ↦ c n • linIndepNotOmegaSeq n) 0 := by
      have hadd := HasSum.zero_add (f := fun k : ℕ ↦ c k • linIndepNotOmegaSeq k) hshift
      simpa [c, linIndepNotOmegaSeq, one_smul] using hadd
    exact one_ne_zero (hω c hsum 0)

end Witnesses

end InnerProductSpace
