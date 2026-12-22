module

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

/-!
# Minimal Families, Biorthogonal Dual Uniqueness, and Frame Perturbation

Characterization of Riesz bases as minimal Hilbert frames, unconditional `HasSum` frame expansions,
biorthogonality and uniqueness of the canonical dual family of a Riesz basis, and the
Christensen–Paley–Wiener perturbation theorem for Hilbert frames and Riesz bases over `𝕜`
(`[RCLike 𝕜]`).

## Main declarations

- Minimal families & witnesses (`InnerProductSpace`): `IsMinimalFamily`, `isMinimalFamily_def`,
  `isMinimalFamily_iff`, `isMinimalFamily_comp_equiv_iff`,
  `isMinimalFamily_map_linearIsometryEquiv_iff`, `IsMinimalFamily.ne_zero`,
  `IsMinimalFamily.injective`, `IsMinimalFamily.linearIndependent`,
  `Orthonormal.isMinimalFamily`, `not_isMinimalFamily_mercedesBenzFrame`,
  `exists_isMinimalFamily_and_not_isMinimalFamily_euclideanFinTwo`.
- Minimal-frame characterization of Riesz bases (`InnerProductSpace`):
  `IsRieszSequence.isMinimalFamily`, `IsHilbertFrame.dense_span_range`,
  `IsBesselFamily.injective_synthesisCLM_of_isMinimalFamily`,
  `IsHilbertFrame.injective_synthesisCLM_of_isMinimalFamily`,
  `IsHilbertFrame.isRieszBasis_of_injective_synthesisCLM`,
  `IsHilbertFrame.isRieszBasis_of_isMinimalFamily`,
  `isRieszBasis_iff_isHilbertFrame_and_isMinimalFamily`.
- Biorthogonality, dual uniqueness, and `HasSum` expansions (`InnerProductSpace`):
  `IsHilbertFrame.hasSum_inner_dualFamily`, `IsHilbertFrame.hasSum_dualFamily_inner`,
  `IsRieszBasis.dualFamily_analysisCLM_comp_synthesisCLM`, `IsRieszBasis.dualFamily_inner_eq_ite`,
  `IsRieszBasis.inner_dualFamily_eq_ite`, `IsRieszBasis.eq_dualFamily_of_hasSum`,
  `IsRieszBasis.eq_dualFamily_of_hasSum_inner`, `IsRieszBasis.eq_dualFamily_of_biorthogonal`.
- Christensen / Paley–Wiener perturbation (`InnerProductSpace`):
  `isBesselFamily_of_finset_synthesis_bound`, `IsHilbertFrame.of_perturbation_synthesis_bound`,
  `IsRieszBasis.of_perturbation_synthesis_bound`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Minimal families in inner product spaces -/

section MinimalFamily

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- An indexed family `v : ι → H` over `𝕜` is minimal if no element `v i` lies in the closed
`𝕜`-linear span of `{v j | j ≠ i}`. -/
def IsMinimalFamily (v : ι → H) : Prop :=
  ∀ i : ι, v i ∉ (Submodule.span 𝕜 (v '' {j : ι | j ≠ i})).topologicalClosure

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsMinimalFamily`. -/
theorem isMinimalFamily_def (v : ι → H) :
    IsMinimalFamily 𝕜 v =
      ∀ i : ι, v i ∉ (Submodule.span 𝕜 (v '' {j : ι | j ≠ i})).topologicalClosure := by rfl

/-- Characterization of `InnerProductSpace.IsMinimalFamily`. -/
@[simp, grind =]
theorem isMinimalFamily_iff {v : ι → H} :
    IsMinimalFamily 𝕜 v ↔
      ∀ i : ι, v i ∉ (Submodule.span 𝕜 (v '' {j : ι | j ≠ i})).topologicalClosure := by rfl

/-- Equivalence of `IsMinimalFamily` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isMinimalFamily_comp_equiv_iff {ι' : Type*} {v : ι → H} (σ : ι' ≃ ι) :
    IsMinimalFamily 𝕜 (v ∘ σ) ↔ IsMinimalFamily 𝕜 v := by
  have himg : ∀ i' : ι', (v ∘ σ) '' {j' : ι' | j' ≠ i'} = v '' {j : ι | j ≠ σ i'} := fun i' ↦ by
    ext x
    simp only [mem_image, mem_ofPred_eq, Function.comp_apply]
    exact ⟨fun ⟨j', hj', hx⟩ ↦ ⟨σ j', fun h ↦ hj' (σ.injective h), hx⟩,
      fun ⟨j, hj, hx⟩ ↦ ⟨σ.symm j, fun h ↦ hj (by simpa using congrArg σ h), by simpa using hx⟩⟩
  refine ⟨fun hm i ↦ ?_, fun hm i' ↦ ?_⟩
  · have h := hm (σ.symm i)
    rw [himg, σ.apply_symm_apply] at h
    simpa [Function.comp_apply] using h
  · rw [Function.comp_apply, himg]
    exact hm (σ i')

/-- Invariance of `IsMinimalFamily` under a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isMinimalFamily_map_linearIsometryEquiv_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {v : ι → H} (e : H ≃ₗᵢ[𝕜] H') :
    IsMinimalFamily 𝕜 (fun i ↦ e (v i)) ↔ IsMinimalFamily 𝕜 v := by
  have hmem : ∀ (i : ι),
      e (v i) ∈ (Submodule.span 𝕜 ((fun j ↦ e (v j)) '' {j : ι | j ≠ i})).topologicalClosure ↔
        v i ∈ (Submodule.span 𝕜 (v '' {j : ι | j ≠ i})).topologicalClosure := fun i ↦ by
    have hpre : e.toHomeomorph ⁻¹'
        (Submodule.span 𝕜 ((fun j ↦ e (v j)) '' {j : ι | j ≠ i}) : Set H') =
        (Submodule.span 𝕜 (v '' {j : ι | j ≠ i}) : Set H) := by
      ext x
      simp only [mem_preimage, SetLike.mem_coe, LinearIsometryEquiv.coe_toHomeomorph]
      have hmap : Submodule.map e.toLinearEquiv.toLinearMap (Submodule.span 𝕜 (v '' {j | j ≠ i})) =
          Submodule.span 𝕜 ((fun j ↦ e (v j)) '' {j | j ≠ i}) := by
        rw [Submodule.map_span, ← Set.image_comp]; rfl
      rw [← hmap, Submodule.mem_map]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hcl : e.toHomeomorph ⁻¹'
        closure (Submodule.span 𝕜 ((fun j ↦ e (v j)) '' {j : ι | j ≠ i}) : Set H') =
        closure (Submodule.span 𝕜 (v '' {j : ι | j ≠ i}) : Set H) := by
      rw [e.toHomeomorph.preimage_closure, hpre]
    have heq := Set.ext_iff.mp hcl (v i)
    simpa only [mem_preimage, LinearIsometryEquiv.coe_toHomeomorph, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe] using heq
  exact forall_congr' fun i ↦ not_congr (hmem i)

/-- Every vector in a minimal family is nonzero. -/
theorem IsMinimalFamily.ne_zero {v : ι → H} (hm : IsMinimalFamily 𝕜 v) (i : ι) : v i ≠ 0 :=
  fun h ↦ hm i (h ▸ Submodule.zero_mem _)

/-- Every minimal family is injective. -/
theorem IsMinimalFamily.injective {v : ι → H} (hm : IsMinimalFamily 𝕜 v) :
    Function.Injective v := by
  intro i j hij
  by_contra hne
  exact hm i (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, Ne.symm hne, hij.symm⟩))

/-- Every minimal family is `𝕜`-linearly independent. -/
theorem IsMinimalFamily.linearIndependent {v : ι → H} (hm : IsMinimalFamily 𝕜 v) :
    LinearIndependent 𝕜 v := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
  ext i
  by_contra hci
  have hi_mem : i ∈ c.support := Finsupp.mem_support_iff.mpr hci
  have hvi : v i = ∑ j ∈ c.support.erase i, (-(c i)⁻¹ * c j) • v j := by
    have hsplit := Finset.add_sum_erase c.support (fun j ↦ c j • v j) hi_mem
    rw [hc] at hsplit
    have h1 : c i • v i = -(∑ j ∈ c.support.erase i, c j • v j) := eq_neg_of_add_eq_zero_left hsplit
    calc v i = (c i)⁻¹ • (c i • v i) := by rw [smul_smul, inv_mul_cancel₀ hci, one_smul]
      _ = (c i)⁻¹ • (-(∑ j ∈ c.support.erase i, c j • v j)) := by rw [h1]
      _ = ∑ j ∈ c.support.erase i, (-(c i)⁻¹ * c j) • v j := by
        rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [neg_mul, neg_smul, smul_smul]
  refine hm i (Submodule.le_topologicalClosure _ ?_)
  rw [hvi]
  exact Submodule.sum_mem _ fun j hj ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.ne_of_mem_erase hj, rfl⟩)

/-- Every orthonormal family is minimal. -/
theorem _root_.Orthonormal.isMinimalFamily {v : ι → H} (hv : Orthonormal 𝕜 v) :
    IsMinimalFamily 𝕜 v := by
  intro i hmem
  have hzero : ∀ x ∈ (Submodule.span 𝕜 (v '' {j : ι | j ≠ i})).topologicalClosure,
      ⟪v i, x⟫_𝕜 = 0 := by
    have hclosed : IsClosed {x : H | ⟪v i, x⟫_𝕜 = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hsub : (Submodule.span 𝕜 (v '' {j : ι | j ≠ i}) : Set H) ⊆ {x : H | ⟪v i, x⟫_𝕜 = 0} := by
      intro x hx
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by
          change ⟪v i, a⟫_𝕜 = 0 at ha; change ⟪v i, b⟫_𝕜 = 0 at hb
          change ⟪v i, a + b⟫_𝕜 = 0; rw [inner_add_right, ha, hb, add_zero])
        (fun c a _ ha ↦ by
          change ⟪v i, a⟫_𝕜 = 0 at ha
          change ⟪v i, c • a⟫_𝕜 = 0; rw [inner_smul_right, ha, mul_zero]) hx
      rintro _ ⟨j, hj, rfl⟩
      exact hv.2 hj.symm
    exact fun x hx ↦ closure_minimal hsub hclosed hx
  have hnorm := hzero (v i) hmem
  rw [inner_self_eq_norm_sq_to_K, hv.1 i] at hnorm
  norm_num at hnorm

/-- Every `(A, B)`-Riesz sequence is a minimal family. -/
theorem IsRieszSequence.isMinimalFamily {v : ι → H} {A B : ℝ} (hr : IsRieszSequence 𝕜 v A B) :
    IsMinimalFamily 𝕜 v := by
  classical
  have hA : 0 < A := (isRieszSequence_iff.mp hr).1
  intro i hmem
  have hdist : ∀ x ∈ Submodule.span 𝕜 (v '' {j : ι | j ≠ i}), √A ≤ dist (v i) x := by
    intro x hx
    have hrng : Set.range (fun j : {j : ι // j ≠ i} ↦ v j.val) = v '' {j : ι | j ≠ i} := by
      ext y; simp
    rw [← hrng] at hx
    obtain ⟨c₀, hc₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    let F : Finset ι := c₀.support.map ⟨Subtype.val, Subtype.val_injective⟩
    have hiF : i ∉ F := by
      intro hi
      obtain ⟨⟨j, hj⟩, _, hji⟩ := Finset.mem_map.mp hi
      exact hj hji
    let d : ι → 𝕜 := fun j ↦ if hj : j = i then 1 else -c₀ ⟨j, hj⟩
    have hvx : v i - x = ∑ j ∈ insert i F, d j • v j := by
      rw [Finset.sum_insert hiF, ← hc₀, Finsupp.sum]
      simp only [d, ↓reduceDIte, one_smul]
      have hrest : ∑ j ∈ F, (if hj : j = i then (1 : 𝕜) else -c₀ ⟨j, hj⟩) • v j =
          -(∑ j ∈ c₀.support, c₀ j • v j.val) := by
        rw [Finset.sum_map, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [j.property]
      rw [hrest, sub_eq_add_neg]
    have hlow := hr.le_norm_sum_sq (insert i F) d
    rw [← hvx] at hlow
    have hone : 1 ≤ ∑ j ∈ insert i F, ‖d j‖ ^ 2 := by
      have hle := Finset.single_le_sum (f := fun j ↦ ‖d j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_insert_self i F)
      simpa [d] using hle
    have hAsq : A ≤ ‖v i - x‖ ^ 2 := (by linarith : A ≤ A * 1).trans
      ((mul_le_mul_of_nonneg_left hone hA.le).trans hlow)
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (v i - x))]
    exact Real.sqrt_le_sqrt hAsq
  obtain ⟨x, hx, hlt⟩ := Metric.mem_closure_iff.mp hmem (√A) (Real.sqrt_pos.mpr hA)
  linarith [hdist x hx]

end MinimalFamily

/-! ### Minimal-frame characterization, biorthogonality, and dual uniqueness -/

section MinimalFrameAndDual

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {v : ι → H} {A B : ℝ}

/-- Every Hilbert frame in a complete Hilbert space has dense `𝕜`-linear span. -/
theorem IsHilbertFrame.dense_span_range (hf : IsHilbertFrame 𝕜 v A B) :
    Dense (Submodule.span 𝕜 (Set.range v) : Set H) := by
  set V : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range v)).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have horth : Vᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    refine hf.eq_zero_of_forall_inner_eq_zero fun i ↦ ?_
    exact (Submodule.mem_orthogonal V x).mp hx (v i)
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  calc V = Vᗮᗮ := V.orthogonal_orthogonal.symm
    _ = (⊥ : Submodule 𝕜 H)ᗮ := by rw [horth]
    _ = ⊤ := Submodule.bot_orthogonal_eq_top

/-- The synthesis operator of a minimal Bessel family is injective. -/
theorem IsBesselFamily.injective_synthesisCLM_of_isMinimalFamily {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (hm : IsMinimalFamily 𝕜 v) :
    Function.Injective hv.synthesisCLM := by
  classical
  rw [injective_iff_map_eq_zero]
  intro c hc
  ext i
  by_contra hci
  have hsum : HasSum (fun j ↦ c j • v j) 0 := hc ▸ hv.hasSum_synthesisCLM c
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
  exact hm i (mem_closure_of_tendsto htend (Eventually.of_forall hmem))

/-- The synthesis operator of a minimal Hilbert frame is injective. -/
theorem IsHilbertFrame.injective_synthesisCLM_of_isMinimalFamily (hf : IsHilbertFrame 𝕜 v A B)
    (hm : IsMinimalFamily 𝕜 v) : Function.Injective hf.isBesselFamily.synthesisCLM :=
  hf.isBesselFamily.injective_synthesisCLM_of_isMinimalFamily hm

/-- A Hilbert frame with injective synthesis operator is a Riesz basis with the same bounds
`(A, B)`. -/
theorem IsHilbertFrame.isRieszBasis_of_injective_synthesisCLM (hf : IsHilbertFrame 𝕜 v A B)
    (hinj : Function.Injective hf.isBesselFamily.synthesisCLM) : IsRieszBasis 𝕜 v A B := by
  classical
  obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
  have hleft : ∀ c : lp (fun _ : ι ↦ 𝕜) 2,
      hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM (hf.isBesselFamily.synthesisCLM c) =
        c := fun c ↦ hinj (hf.synthesisCLM_dualFamily_analysisCLM _)
  refine isRieszBasis_iff.mpr
    ⟨isRieszSequence_iff_finset.mpr ⟨hA, hAB, fun s b ↦ ?_⟩, hf.dense_span_range⟩
  let c : lp (fun _ : ι ↦ 𝕜) 2 := ∑ i ∈ s, lp.single 2 i (b i)
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hc_norm : ‖c‖ ^ 2 = ∑ i ∈ s, ‖b i‖ ^ 2 := by
    have hn := lp.norm_sum_single (E := fun _ : ι ↦ 𝕜) (p := 2) (by rw [h2]; positivity) b s
    rw [h2] at hn; simpa [c, Real.rpow_two] using hn
  have hsyn : hf.isBesselFamily.synthesisCLM c = ∑ i ∈ s, b i • v i :=
    hf.isBesselFamily.synthesisCLM_sum_single s b
  rw [← hc_norm, ← hsyn]
  refine ⟨?_, ?_⟩
  · have hdual :=
      ((isHilbertFrame_iff.mp hf.isHilbertFrame_dualFamily).2.2
        (hf.isBesselFamily.synthesisCLM c)).2.2
    rw [← hf.isHilbertFrame_dualFamily.isBesselFamily.norm_analysisCLM_apply_sq, hleft c] at hdual
    exact (le_inv_mul_iff₀ hA).mp hdual
  · calc ‖hf.isBesselFamily.synthesisCLM c‖ ^ 2
        ≤ (‖hf.isBesselFamily.synthesisCLM‖ * ‖c‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hf.isBesselFamily.synthesisCLM.le_opNorm c) 2
      _ ≤ (√B * ‖c‖) ^ 2 := by gcongr; exact hf.isBesselFamily.norm_synthesisCLM_le
      _ = B * ‖c‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hf.isBesselFamily.nonneg]

/-- Every minimal `(A, B)`-Hilbert frame in a complete Hilbert space is an `(A, B)`-Riesz basis. -/
theorem IsHilbertFrame.isRieszBasis_of_isMinimalFamily (hf : IsHilbertFrame 𝕜 v A B)
    (hm : IsMinimalFamily 𝕜 v) : IsRieszBasis 𝕜 v A B :=
  hf.isRieszBasis_of_injective_synthesisCLM (hf.injective_synthesisCLM_of_isMinimalFamily hm)

/-- Characterization of Riesz bases in a complete Hilbert space: a family is an `(A, B)`-Riesz
basis if and only if it is both an `(A, B)`-Hilbert frame and a minimal family. -/
theorem isRieszBasis_iff_isHilbertFrame_and_isMinimalFamily :
    IsRieszBasis 𝕜 v A B ↔ IsHilbertFrame 𝕜 v A B ∧ IsMinimalFamily 𝕜 v :=
  ⟨fun hb ↦ ⟨hb.isHilbertFrame, (isRieszBasis_iff.mp hb).1.isMinimalFamily⟩,
    fun ⟨hf, hm⟩ ↦ hf.isRieszBasis_of_isMinimalFamily hm⟩

/-- Unconditional `HasSum` frame expansion `∑' i, ⟪v i, x⟫ • \tilde{v}_i = x` using the canonical
dual family. -/
theorem IsHilbertFrame.hasSum_inner_dualFamily (hf : IsHilbertFrame 𝕜 v A B) (x : H) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • hf.dualFamily i) x := by
  simpa only [IsBesselFamily.analysisCLM_apply, hf.dualFamily_synthesisCLM_analysisCLM] using
    hf.isHilbertFrame_dualFamily.isBesselFamily.hasSum_synthesisCLM
      (hf.isBesselFamily.analysisCLM x)

/-- Unconditional `HasSum` frame expansion `∑' i, ⟪\tilde{v}_i, x⟫ • v_i = x` using the canonical
dual family. -/
theorem IsHilbertFrame.hasSum_dualFamily_inner (hf : IsHilbertFrame 𝕜 v A B) (x : H) :
    HasSum (fun i ↦ ⟪hf.dualFamily i, x⟫_𝕜 • v i) x := by
  simpa only [IsBesselFamily.analysisCLM_apply, hf.synthesisCLM_dualFamily_analysisCLM] using
    hf.isBesselFamily.hasSum_synthesisCLM
      (hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x)

/-- For a Riesz basis `v`, the canonical dual analysis operator is the two-sided inverse of the
synthesis operator: `T_{\tilde{v}} ∘ T_v^* = id_{ℓ²}`. -/
theorem IsRieszBasis.dualFamily_analysisCLM_comp_synthesisCLM (hb : IsRieszBasis 𝕜 v A B) :
    hb.isHilbertFrame.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM.comp
      hb.isHilbertFrame.isBesselFamily.synthesisCLM =
      ContinuousLinearMap.id 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) := by
  have hinj := hb.isHilbertFrame.injective_synthesisCLM_of_isMinimalFamily
    (isRieszBasis_iff.mp hb).1.isMinimalFamily
  ext c i
  exact congrArg (fun f : lp (fun _ : ι ↦ 𝕜) 2 ↦ (f : ι → 𝕜) i)
    (hinj (hb.isHilbertFrame.synthesisCLM_dualFamily_analysisCLM _))

/-- Biorthogonality of a Riesz basis and its canonical dual:
`⟪\tilde{v}_i, v_j⟫_𝕜 = if i = j then 1 else 0`. -/
theorem IsRieszBasis.dualFamily_inner_eq_ite [DecidableEq ι] (hb : IsRieszBasis 𝕜 v A B)
    (i j : ι) : ⟪hb.isHilbertFrame.dualFamily i, v j⟫_𝕜 = if i = j then 1 else 0 := by
  have h := DFunLike.congr_fun hb.dualFamily_analysisCLM_comp_synthesisCLM (lp.single 2 j (1 : 𝕜))
  have hi := congrArg (fun f : lp (fun _ : ι ↦ 𝕜) 2 ↦ (f : ι → 𝕜) i) h
  simpa [ContinuousLinearMap.comp_apply, lp.single_apply, Pi.single_apply, eq_comm] using hi

/-- Biorthogonality of a Riesz basis and its canonical dual:
`⟪v_i, \tilde{v}_j⟫_𝕜 = if i = j then 1 else 0`. -/
theorem IsRieszBasis.inner_dualFamily_eq_ite [DecidableEq ι] (hb : IsRieszBasis 𝕜 v A B)
    (i j : ι) : ⟪v i, hb.isHilbertFrame.dualFamily j⟫_𝕜 = if i = j then 1 else 0 := by
  rw [← inner_conj_symm, hb.dualFamily_inner_eq_ite j i]
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := Ne.symm h
    simp [h, hji]

/-- Uniqueness of the biorthogonal dual family of a Riesz basis. -/
theorem IsRieszBasis.eq_dualFamily_of_biorthogonal [DecidableEq ι] (hb : IsRieszBasis 𝕜 v A B)
    {g : ι → H} (hbio : ∀ i j : ι, ⟪g i, v j⟫_𝕜 = if i = j then 1 else 0) :
    g = hb.isHilbertFrame.dualFamily := by
  funext i
  refine sub_eq_zero.mp ?_
  refine hb.isHilbertFrame.eq_zero_of_forall_inner_eq_zero fun j ↦ ?_
  rw [← inner_conj_symm, inner_sub_left, hbio i j, hb.dualFamily_inner_eq_ite i j, sub_self,
    map_zero]

/-- Uniqueness of the dual family for a Riesz basis: any family `g : ι → H` yielding the
unconditional expansion `∑' i, ⟪g i, x⟫ • v i = x` for every `x : H` equals the canonical dual. -/
theorem IsRieszBasis.eq_dualFamily_of_hasSum (hb : IsRieszBasis 𝕜 v A B) {g : ι → H}
    (hg : ∀ x : H, HasSum (fun i ↦ ⟪g i, x⟫_𝕜 • v i) x) :
    g = hb.isHilbertFrame.dualFamily := by
  classical
  funext j
  refine ext_inner_right 𝕜 fun x ↦ ?_
  have hmap := (innerSL 𝕜 (hb.isHilbertFrame.dualFamily j)).hasSum (hg x)
  have hterm : (fun i ↦ innerSL 𝕜 (hb.isHilbertFrame.dualFamily j) (⟪g i, x⟫_𝕜 • v i)) =
      fun i ↦ if i = j then ⟪g j, x⟫_𝕜 else 0 := by
    funext i
    simp only [innerSL_apply_apply, inner_smul_right, hb.dualFamily_inner_eq_ite j i]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  rw [hterm] at hmap
  exact (hasSum_ite_eq j ⟪g j, x⟫_𝕜).unique hmap

/-- Uniqueness of the dual family for a Riesz basis from the transposed expansion: any family
`g : ι → H` yielding `∑' i, ⟪v i, x⟫ • g i = x` for every `x : H` equals the canonical dual. -/
theorem IsRieszBasis.eq_dualFamily_of_hasSum_inner (hb : IsRieszBasis 𝕜 v A B) {g : ι → H}
    (hg : ∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • g i) x) :
    g = hb.isHilbertFrame.dualFamily := by
  classical
  funext j
  have h := hg (hb.isHilbertFrame.dualFamily j)
  have hterm : (fun i ↦ ⟪v i, hb.isHilbertFrame.dualFamily j⟫_𝕜 • g i) =
      fun i ↦ if i = j then g j else 0 := by
    funext i
    rw [hb.inner_dualFamily_eq_ite i j]
    split_ifs with hij
    · subst hij; simp
    · simp
  rw [hterm] at h
  exact (hasSum_ite_eq j (g j)).unique h

end MinimalFrameAndDual

/-! ### Non-vacuity and non-tautology witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- The redundant Mercedes-Benz tight frame on `EuclideanSpace ℂ (Fin 2)` is not minimal. -/
theorem not_isMinimalFamily_mercedesBenzFrame : ¬ IsMinimalFamily ℂ mercedesBenzFrame :=
  fun hm ↦ not_isRieszBasis_mercedesBenzFrame (3 / 2) (3 / 2)
    ((isTightFrame_iff.mp isTightFrame_mercedesBenzFrame).isRieszBasis_of_isMinimalFamily hm)

/-- Non-vacuity and non-tautology witness on `EuclideanSpace ℂ (Fin 2)` exhibiting both a minimal
family and a non-minimal family. -/
theorem exists_isMinimalFamily_and_not_isMinimalFamily_euclideanFinTwo :
    (∃ v : Fin 2 → EuclideanSpace ℂ (Fin 2), IsMinimalFamily ℂ v) ∧
    (∃ w : Fin 3 → EuclideanSpace ℂ (Fin 2), ¬ IsMinimalFamily ℂ w) :=
  ⟨⟨EuclideanSpace.basisFun (Fin 2) ℂ,
      (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.isMinimalFamily⟩,
    ⟨mercedesBenzFrame, not_isMinimalFamily_mercedesBenzFrame⟩⟩

end Witnesses

/-! ### Christensen / Paley–Wiener perturbation for Hilbert frames and Riesz bases -/

section Perturbation

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A family satisfying a finite-sum synthesis upper bound `‖∑ i ∈ s, c i • w i‖ ≤ C * √(∑ ‖c i‖²)`
is a `C ^ 2`-Bessel family. -/
theorem isBesselFamily_of_finset_synthesis_bound {w : ι → H} {C : ℝ}
    (hbound : ∀ (s : Finset ι) (c : ι → 𝕜),
      ‖∑ i ∈ s, c i • w i‖ ≤ C * √(∑ i ∈ s, ‖c i‖ ^ 2)) :
    IsBesselFamily 𝕜 w (C ^ 2) := by
  refine isBesselFamily_iff.mpr ⟨sq_nonneg C, fun x ↦ ?_⟩
  have hfin : ∀ F : Finset ι, ∑ i ∈ F, ‖⟪w i, x⟫_𝕜‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := fun F ↦ by
    set S := ∑ i ∈ F, ‖⟪w i, x⟫_𝕜‖ ^ 2
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hS : S = 0
    · rw [hS]; positivity
    have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS)
    let u := ∑ i ∈ F, ⟪w i, x⟫_𝕜 • w i
    have hux : RCLike.re ⟪u, x⟫_𝕜 = S := by
      simp only [u, S, sum_inner, inner_smul_left, RCLike.conj_mul, ← RCLike.ofReal_pow, map_sum,
        RCLike.ofReal_re]
    have hle1 : S ≤ ‖u‖ * ‖x‖ := hux ▸ (RCLike.re_le_norm _).trans (norm_inner_le_norm u x)
    have hu_sq : ‖u‖ ^ 2 ≤ C ^ 2 * S := by
      calc ‖u‖ ^ 2 ≤ (C * √S) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg u) (hbound F fun i ↦ ⟪w i, x⟫_𝕜) 2
        _ = C ^ 2 * S := by rw [mul_pow, Real.sq_sqrt hS_nonneg]
    have hle2 : S * S ≤ S * (C ^ 2 * ‖x‖ ^ 2) := by
      calc S * S = S ^ 2 := (sq S).symm
        _ ≤ (‖u‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ hS_pos.le hle1 2
        _ = ‖u‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
        _ ≤ (C ^ 2 * S) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hu_sq (sq_nonneg _)
        _ = S * (C ^ 2 * ‖x‖ ^ 2) := by ring
    exact le_of_mul_le_mul_left hle2 hS_pos
  have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

private lemma perturbation_bessel_and_unit [CompleteSpace H] {v w : ι → H} {A B lam μ : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (hθ : lam + μ / √A < 1)
    (hpert : ∀ (s : Finset ι) (c : ι → 𝕜),
      ‖∑ i ∈ s, c i • (v i - w i)‖ ≤
        lam * ‖∑ i ∈ s, c i • v i‖ + μ * √(∑ i ∈ s, ‖c i‖ ^ 2)) :
    ∃ (hw : IsBesselFamily 𝕜 w (B * (1 + lam + μ / √B) ^ 2)) (u : (H →L[𝕜] H)ˣ),
      u.val = hw.synthesisCLM.comp hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM ∧
      ‖u.inv‖ ≤ (1 - (lam + μ / √A))⁻¹ := by
  classical
  obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
  have hB : 0 < B := hA.trans_le hAB
  have hrtB : 0 < √B := Real.sqrt_pos.mpr hB
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hfin_v : ∀ (s : Finset ι) (c : ι → 𝕜),
      ‖∑ i ∈ s, c i • v i‖ ≤ √B * √(∑ i ∈ s, ‖c i‖ ^ 2) := fun s c ↦ by
    let cs : lp (fun _ : ι ↦ 𝕜) 2 := ∑ i ∈ s, lp.single 2 i (c i)
    have hcs_norm : ‖cs‖ = √(∑ i ∈ s, ‖c i‖ ^ 2) := by
      have hn := lp.norm_sum_single (E := fun _ : ι ↦ 𝕜) (p := 2) (by rw [h2]; positivity) c s
      rw [h2] at hn
      have hsq : ‖cs‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by simpa [cs, Real.rpow_two] using hn
      rw [← hsq, Real.sqrt_sq (norm_nonneg cs)]
    rw [← hf.isBesselFamily.synthesisCLM_sum_single s c, ← hcs_norm]
    exact (hf.isBesselFamily.synthesisCLM.le_opNorm cs).trans
      (mul_le_mul_of_nonneg_right hf.isBesselFamily.norm_synthesisCLM_le (norm_nonneg cs))
  let C : ℝ := √B * (1 + lam + μ / √B)
  have hC_sq : C ^ 2 = B * (1 + lam + μ / √B) ^ 2 := by
    simp only [C, mul_pow, Real.sq_sqrt hB.le]
  have hw : IsBesselFamily 𝕜 w (B * (1 + lam + μ / √B) ^ 2) := by
    rw [← hC_sq]
    refine isBesselFamily_of_finset_synthesis_bound fun s c ↦ ?_
    have hsub : ∑ i ∈ s, c i • w i = (∑ i ∈ s, c i • v i) - ∑ i ∈ s, c i • (v i - w i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_sub, sub_sub_cancel]
    have htri : ‖∑ i ∈ s, c i • w i‖ ≤
        ‖∑ i ∈ s, c i • v i‖ + ‖∑ i ∈ s, c i • (v i - w i)‖ := by
      rw [hsub]; exact norm_sub_le _ _
    have hstep := htri.trans (add_le_add le_rfl (hpert s c))
    have hstep2 : (1 + lam) * ‖∑ i ∈ s, c i • v i‖ + μ * √(∑ i ∈ s, ‖c i‖ ^ 2) ≤
        C * √(∑ i ∈ s, ‖c i‖ ^ 2) := by
      have h1 : (1 + lam) * ‖∑ i ∈ s, c i • v i‖ ≤
          (1 + lam) * (√B * √(∑ i ∈ s, ‖c i‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hfin_v s c) (by linarith)
      have hμeq : √B * (μ / √B) = μ := mul_div_cancel₀ μ hrtB.ne'
      have hCeq : C = (1 + lam) * √B + μ := by
        simp only [C]; linear_combination hμeq
      rw [hCeq]
      nlinarith
    linarith
  have hpert_l2 : ∀ c : lp (fun _ : ι ↦ 𝕜) 2,
      ‖hf.isBesselFamily.synthesisCLM c - hw.synthesisCLM c‖ ≤
        lam * ‖hf.isBesselFamily.synthesisCLM c‖ + μ * ‖c‖ := fun c ↦ by
    have hs_v : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, c i • v i) atTop
        (𝓝 (hf.isBesselFamily.synthesisCLM c)) := hf.isBesselFamily.hasSum_synthesisCLM c
    have hs_w : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, c i • w i) atTop
        (𝓝 (hw.synthesisCLM c)) := hw.hasSum_synthesisCLM c
    have hs_diff : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, c i • (v i - w i)) atTop
        (𝓝 (hf.isBesselFamily.synthesisCLM c - hw.synthesisCLM c)) := by
      have h := hs_v.sub hs_w
      refine h.congr fun s ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    have hs_norm : Tendsto (fun s : Finset ι ↦ √(∑ i ∈ s, ‖c i‖ ^ 2)) atTop (𝓝 ‖c‖) := by
      have hn : HasSum (fun i ↦ ‖c i‖ ^ 2) (‖c‖ ^ 2) := by
        simpa [h2, Real.rpow_two] using lp.hasSum_norm (p := 2) (by rw [h2]; positivity) c
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg c)] using
        (Real.continuous_sqrt.tendsto (‖c‖ ^ 2)).comp hn
    exact le_of_tendsto_of_tendsto hs_diff.norm
      ((hs_v.norm.const_mul lam).add (hs_norm.const_mul μ))
      (Eventually.of_forall fun s ↦ hpert s c)
  let L : H →L[𝕜] H := hw.synthesisCLM.comp hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM
  let R : H →L[𝕜] H := 1 - L
  set θ : ℝ := lam + μ / √A
  have hθ_nonneg : 0 ≤ θ := by positivity
  have hR_le : ‖R‖ ≤ θ := by
    refine ContinuousLinearMap.opNorm_le_bound R hθ_nonneg fun x ↦ ?_
    have hRx : R x =
        hf.isBesselFamily.synthesisCLM (hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x) -
          hw.synthesisCLM (hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x) := by
      change x - L x = _
      rw [hf.synthesisCLM_dualFamily_analysisCLM x]; rfl
    have hdual_norm : ‖hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x‖ ≤
        (√A)⁻¹ * ‖x‖ := by
      have hle := hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM.le_opNorm x
      have hop := hf.isHilbertFrame_dualFamily.isBesselFamily.norm_analysisCLM_le
      rw [Real.sqrt_inv] at hop
      exact hle.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg x))
    rw [hRx]
    calc ‖hf.isBesselFamily.synthesisCLM
            (hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x) -
            hw.synthesisCLM (hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x)‖
        ≤ lam * ‖hf.isBesselFamily.synthesisCLM
            (hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x)‖ +
            μ * ‖hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x‖ := hpert_l2 _
      _ = lam * ‖x‖ + μ * ‖hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x‖ := by
          rw [hf.synthesisCLM_dualFamily_analysisCLM x]
      _ ≤ lam * ‖x‖ + μ * ((√A)⁻¹ * ‖x‖) := by gcongr
      _ = θ * ‖x‖ := by simp only [θ, div_eq_mul_inv]; ring
  let u : (H →L[𝕜] H)ˣ := Units.oneSub R (hR_le.trans_lt hθ)
  have hu_eq : u.val = L := by
    change 1 - R = L
    simp [R]
  have hinv_le : ‖u.inv‖ ≤ (1 - θ)⁻¹ := by
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
    refine ContinuousLinearMap.opNorm_le_bound u.inv (inv_nonneg.mpr h1θ.le) fun x ↦ ?_
    have hsplit : u.inv x = x + R (u.inv x) := by
      have hx : L (u.inv x) = x := by
        rw [← hu_eq]; exact DFunLike.congr_fun u.val_inv x
      have hRx : R (u.inv x) = u.inv x - x := by
        change u.inv x - L (u.inv x) = _
        rw [hx]
      rw [hRx]; abel
    have htri : ‖u.inv x‖ ≤ ‖x‖ + θ * ‖u.inv x‖ := by
      calc ‖u.inv x‖ = ‖x + R (u.inv x)‖ := by nth_rw 1 [hsplit]
        _ ≤ ‖x‖ + ‖R (u.inv x)‖ := norm_add_le _ _
        _ ≤ ‖x‖ + ‖R‖ * ‖u.inv x‖ := add_le_add le_rfl (R.le_opNorm _)
        _ ≤ ‖x‖ + θ * ‖u.inv x‖ := by gcongr
    exact (le_inv_mul_iff₀ h1θ).mpr (by linarith)
  exact ⟨hw, u, hu_eq, hinv_le⟩

/-- **Christensen / Paley–Wiener perturbation theorem for Hilbert frames**: if `v` is an
`(A, B)`-Hilbert frame in a complete Hilbert space `H` and `w` satisfies the finite-sum synthesis
perturbation bound with `0 ≤ lam`, `0 ≤ μ`, and `lam + μ / √A < 1`, then `w` is an
`(A * (1 - (lam + μ / √A)) ^ 2, B * (1 + lam + μ / √B) ^ 2)`-Hilbert frame. -/
theorem IsHilbertFrame.of_perturbation_synthesis_bound [CompleteSpace H] {v w : ι → H}
    {A B lam μ : ℝ} (hf : IsHilbertFrame 𝕜 v A B) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (hθ : lam + μ / √A < 1)
    (hpert : ∀ (s : Finset ι) (c : ι → 𝕜),
      ‖∑ i ∈ s, c i • (v i - w i)‖ ≤
        lam * ‖∑ i ∈ s, c i • v i‖ + μ * √(∑ i ∈ s, ‖c i‖ ^ 2)) :
    IsHilbertFrame 𝕜 w (A * (1 - (lam + μ / √A)) ^ 2) (B * (1 + lam + μ / √B) ^ 2) := by
  obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
  obtain ⟨hw, u, hu_eq, hinv_le⟩ := perturbation_bessel_and_unit hf hlam hμ hθ hpert
  set θ : ℝ := lam + μ / √A
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hθ_nonneg : 0 ≤ θ := by positivity
  have hA' : 0 < A * (1 - θ) ^ 2 := mul_pos hA (sq_pos_of_pos h1θ)
  have hAB' : A * (1 - θ) ^ 2 ≤ B * (1 + lam + μ / √B) ^ 2 := by
    have h1 : (1 - θ) ^ 2 ≤ 1 := by nlinarith
    have h2 : 1 ≤ (1 + lam + μ / √B) ^ 2 := by
      have hge : 1 ≤ 1 + lam + μ / √B := by linarith [div_nonneg hμ (Real.sqrt_nonneg B)]
      nlinarith
    calc A * (1 - θ) ^ 2 ≤ A * 1 := mul_le_mul_of_nonneg_left h1 hA.le
      _ = A := mul_one A
      _ ≤ B := hAB
      _ = B * 1 := (mul_one B).symm
      _ ≤ B * (1 + lam + μ / √B) ^ 2 := mul_le_mul_of_nonneg_left h2 (hA.trans_le hAB).le
  refine isHilbertFrame_iff.mpr ⟨hA', hAB', fun x ↦ ⟨hw.summable x, ?_, hw.tsum_le x⟩⟩
  rw [← hw.norm_analysisCLM_apply_sq]
  have hadj_inv : u.inv.adjoint.comp u.val.adjoint = ContinuousLinearMap.id 𝕜 H := by
    rw [← ContinuousLinearMap.adjoint_comp]
    have hmul : u.val.comp u.inv = ContinuousLinearMap.id 𝕜 H := u.val_inv
    rw [hmul, ContinuousLinearMap.adjoint_id]
  have hu_adj : u.val.adjoint =
      hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM.comp hw.analysisCLM := by
    rw [hu_eq, ContinuousLinearMap.adjoint_comp, IsBesselFamily.adjoint_synthesisCLM,
      ← IsBesselFamily.synthesisCLM_def]
  have hx_eq : x = u.inv.adjoint
      (hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM (hw.analysisCLM x)) := by
    have hx := DFunLike.congr_fun hadj_inv x
    rw [hu_adj] at hx
    exact hx.symm
  have hnorm_x : ‖x‖ ≤ (1 - θ)⁻¹ * (√A)⁻¹ * ‖hw.analysisCLM x‖ := by
    have hsyn_norm : ‖hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM‖ ≤ (√A)⁻¹ := by
      simpa [Real.sqrt_inv] using hf.isHilbertFrame_dualFamily.isBesselFamily.norm_synthesisCLM_le
    calc ‖x‖ = ‖u.inv.adjoint
            (hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM (hw.analysisCLM x))‖ := by
          rw [← hx_eq]
      _ ≤ ‖u.inv.adjoint‖ *
            ‖hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM (hw.analysisCLM x)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖u.inv‖ *
            ‖hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM (hw.analysisCLM x)‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ (1 - θ)⁻¹ * ((√A)⁻¹ * ‖hw.analysisCLM x‖) := by
          refine mul_le_mul hinv_le ?_ (norm_nonneg _) (inv_nonneg.mpr h1θ.le)
          exact (hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hsyn_norm (norm_nonneg _))
      _ = (1 - θ)⁻¹ * (√A)⁻¹ * ‖hw.analysisCLM x‖ := by ring
  have hmul : √A * (1 - θ) * ‖x‖ ≤ ‖hw.analysisCLM x‖ := by
    have hpos : 0 < √A * (1 - θ) := mul_pos (Real.sqrt_pos.mpr hA) h1θ
    have hinv : ((1 - θ)⁻¹ * (√A)⁻¹) = (√A * (1 - θ))⁻¹ := by
      rw [mul_inv, mul_comm]
    rw [hinv] at hnorm_x
    exact (le_inv_mul_iff₀ hpos).mp hnorm_x
  calc A * (1 - θ) ^ 2 * ‖x‖ ^ 2 = (√A * (1 - θ) * ‖x‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hA.le]
    _ ≤ ‖hw.analysisCLM x‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmul 2

/-- **Christensen / Paley–Wiener perturbation theorem for Riesz bases**: if `v` is an
`(A, B)`-Riesz basis in a complete Hilbert space `H` and `w` satisfies the finite-sum synthesis
perturbation bound with `0 ≤ lam`, `0 ≤ μ`, and `lam + μ / √A < 1`, then `w` is an
`(A * (1 - (lam + μ / √A)) ^ 2, B * (1 + lam + μ / √B) ^ 2)`-Riesz basis. -/
theorem IsRieszBasis.of_perturbation_synthesis_bound [CompleteSpace H] {v w : ι → H}
    {A B lam μ : ℝ} (hb : IsRieszBasis 𝕜 v A B) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (hθ : lam + μ / √A < 1)
    (hpert : ∀ (s : Finset ι) (c : ι → 𝕜),
      ‖∑ i ∈ s, c i • (v i - w i)‖ ≤
        lam * ‖∑ i ∈ s, c i • v i‖ + μ * √(∑ i ∈ s, ‖c i‖ ^ 2)) :
    IsRieszBasis 𝕜 w (A * (1 - (lam + μ / √A)) ^ 2) (B * (1 + lam + μ / √B) ^ 2) := by
  have hf := hb.isHilbertFrame
  have hwf := hf.of_perturbation_synthesis_bound hlam hμ hθ hpert
  obtain ⟨hw, u, hu_eq, _⟩ := perturbation_bessel_and_unit hf hlam hμ hθ hpert
  refine hwf.isRieszBasis_of_injective_synthesisCLM ?_
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hleft : hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM
      (hf.isBesselFamily.synthesisCLM c) = c :=
    DFunLike.congr_fun hb.dualFamily_analysisCLM_comp_synthesisCLM c
  have hu0 : u.val (hf.isBesselFamily.synthesisCLM c) = 0 := by
    rw [hu_eq, ContinuousLinearMap.comp_apply, hleft]
    exact hc
  have hv0 : hf.isBesselFamily.synthesisCLM c = 0 := by
    have hmul : u.inv (u.val (hf.isBesselFamily.synthesisCLM c)) =
        hf.isBesselFamily.synthesisCLM c := DFunLike.congr_fun u.inv_val _
    rw [hu0, map_zero] at hmul
    exact hmul.symm
  rw [← hleft, hv0, map_zero]

end Perturbation

end InnerProductSpace
