module

public import PaperLib.Analysis.GeneralizedFrame.Operators
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose

/-!
# Operator Characterizations and Pseudoinverses for Generalized Frames

Operator-theoretic characterizations of generalized Bessel families (g-Bessel), generalized frames
(g-frames), and generalized Riesz bases (g-Riesz bases) via their bounded linear analysis and
synthesis operators, together with closed-range properties, explicit Moore–Penrose pseudoinverse
formulas, topological linear equivalences, and the frame-bound characterization of g-Riesz basis
bounds. All results are proved under standard Lean axioms.

## Main declarations

- Generalized Bessel operator characterizations (`InnerProductSpace`):
  `eq_gAnalysisCLM_of_apply`, `isGBessel_iff_exists_analysisCLM`,
  `eq_gSynthesisCLM_of_hasSum`, `isGBessel_iff_exists_synthesisCLM`.
- Generalized frame and g-Riesz basis operator characterizations (`InnerProductSpace`):
  `isGFrame_iff_isGBessel_and_surjective_gSynthesisCLM`,
  `isGFrame_iff_isGBessel_and_injective_closed_range_gAnalysisCLM`,
  `isGRieszBasis_iff_isGBessel_and_bijective_gSynthesisCLM`,
  `isGRieszBasis_iff_isGBessel_and_bijective_gAnalysisCLM`,
  `isClosed_range_gSynthesisCLM_of_isGFrame`,
  `isClosed_range_gAnalysisCLM_of_isGFrame`.
- Moore–Penrose pseudoinverses and g-Riesz basis equivalences (`InnerProductSpace`):
  `moorePenrose_gSynthesisCLM`,
  `moorePenrose_gSynthesisCLM_eq_gAnalysisCLM_canonicalDualGFrame`,
  `moorePenrose_gAnalysisCLM`,
  `moorePenrose_gAnalysisCLM_eq_gSynthesisCLM_canonicalDualGFrame`,
  `gSynthesisEquiv`, `coe_gSynthesisEquiv`, `gSynthesisEquiv_apply`,
  `gSynthesisEquiv_symm_toCLM`, `gAnalysisEquiv`, `coe_gAnalysisEquiv`,
  `gAnalysisEquiv_apply`, `gAnalysisEquiv_symm_toCLM`,
  `isGRieszBasisWithBounds_iff_isGRieszBasis_and_isGFrameWithBounds`.

## References

* Lukas Köhldorfer, Peter Balazs, *On the relation of the frame-related operators of fusion
  frame systems*, arXiv:2303.15129 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Analysis-operator characterization of g-Bessel families -/

section AnalysisBesselCharacterization

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable {Λ : ∀ i : ι, H →L[𝕜] K i}

private lemma norm_sum_single_lp_sq [DecidableEq ι] (s : Finset ι) (g : ∀ i, K i) :
    ‖∑ i ∈ s, lp.single (E := K) 2 i (g i)‖ ^ 2 = ∑ i ∈ s, ‖g i‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hcoord : ∀ j : ι,
      ((∑ i ∈ s, lp.single (E := K) 2 i (g i) : lp K 2) : ∀ k, K k) j =
        if j ∈ s then g j else 0 := by
    intro j
    rw [FunLike.coe_sum, Finset.sum_apply]
    split_ifs with hj
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hnj; exact (hnj hj).elim
    · rw [Finset.sum_eq_zero]
      intro i hi
      have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
      simp [Pi.single_eq_of_ne hji]
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity)
    (∑ i ∈ s, lp.single (E := K) 2 i (g i))
  rw [h2] at hn
  simp_rw [Real.rpow_two, hcoord] at hn
  rw [hn, tsum_eq_sum (s := s) (fun j hj ↦ by simp [hj])]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

private lemma isGBessel_of_exists_analysisCLM_aux {C : H →L[𝕜] lp K 2}
    (hC : ∀ (f : H) (i : ι), (C f : ∀ j, K j) i = Λ i f) : IsGBessel Λ := by
  refine isGBessel_iff.mpr ⟨‖C‖ ^ 2, isGBesselWithBound_iff.mpr ⟨sq_nonneg ‖C‖, fun f ↦ ?_⟩⟩
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun i ↦ ‖(C f : ∀ j, K j) i‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp (C f)).summable (by rw [h2]; positivity)
  have htsum : (∑' i, ‖(C f : ∀ j, K j) i‖ ^ 2) = ‖C f‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (C f)
    rw [h2] at hn
    simpa [Real.rpow_two] using hn.symm
  simp_rw [hC f] at hsum htsum
  refine ⟨hsum, ?_⟩
  rw [htsum]
  calc ‖C f‖ ^ 2 ≤ (‖C‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm f) 2
    _ = ‖C‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ _

/-- Any bounded linear operator `C : H →L[𝕜] lp K 2` satisfying `(C f) i = Λ i f` for all `f` and
`i` necessarily equals `gAnalysisCLM Λ`. -/
theorem eq_gAnalysisCLM_of_apply {C : H →L[𝕜] lp K 2}
    (hC : ∀ (f : H) (i : ι), (C f : ∀ j, K j) i = Λ i f) :
    C = gAnalysisCLM Λ := by
  have hB : IsGBessel Λ := isGBessel_of_exists_analysisCLM_aux hC
  ext f i
  rw [hC f i, gAnalysisCLM_apply hB]

/-- A fiberwise operator family `Λ` is g-Bessel if and only if there exists a bounded linear
analysis operator `C : H →L[𝕜] lp K 2` with `(C f) i = Λ i f` for all `f` and `i`. -/
theorem isGBessel_iff_exists_analysisCLM :
    IsGBessel Λ ↔ ∃ C : H →L[𝕜] lp K 2, ∀ (f : H) (i : ι), (C f : ∀ j, K j) i = Λ i f :=
  ⟨fun hΛ ↦ ⟨gAnalysisCLM Λ, gAnalysisCLM_apply hΛ⟩,
    fun ⟨_, hC⟩ ↦ isGBessel_of_exists_analysisCLM_aux hC⟩

end AnalysisBesselCharacterization

/-! ### Operator characterizations and pseudoinverses of g-frames and g-Riesz bases -/

section GFrameOperators

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [∀ i, CompleteSpace (K i)]
variable {Λ : ∀ i : ι, H →L[𝕜] K i} {A B : ℝ}

private lemma isGBessel_and_adjoint_eq_of_single [DecidableEq ι] {D : lp K 2 →L[𝕜] H}
    (hD : ∀ (i : ι) (x : K i), D (lp.single 2 i x) = (Λ i).adjoint x) :
    IsGBessel Λ ∧ D.adjoint = gAnalysisCLM Λ := by
  have hcoord : ∀ (f : H) (i : ι), (D.adjoint f : ∀ j, K j) i = Λ i f := by
    intro f i
    refine ext_inner_left 𝕜 fun x ↦ ?_
    rw [← lp.inner_single_left (G := K) i x (D.adjoint f),
      ContinuousLinearMap.adjoint_inner_right, hD i x,
      ContinuousLinearMap.adjoint_inner_left]
  have hB : IsGBessel Λ := isGBessel_of_exists_analysisCLM_aux hcoord
  refine ⟨hB, ?_⟩
  ext f i
  rw [hcoord f i, gAnalysisCLM_apply hB]

private lemma single_apply_of_hasSum_synthesis [DecidableEq ι] {D : lp K 2 →L[𝕜] H}
    (hD : ∀ c : lp K 2, HasSum (fun i ↦ (Λ i).adjoint (c i)) (D c)) (i : ι) (x : K i) :
    D (lp.single 2 i x) = (Λ i).adjoint x := by
  have h1 := hD (lp.single 2 i x)
  have h2 : HasSum (fun j : ι ↦ (Λ j).adjoint ((lp.single (E := K) 2 i x : ∀ k, K k) j))
      ((Λ i).adjoint x) := by
    have h0 := hasSum_single i (f := fun j : ι ↦
      (Λ j).adjoint ((lp.single (E := K) 2 i x : ∀ k, K k) j)) fun j hji ↦ by
      simp [Pi.single_eq_of_ne hji]
    simpa only [lp.coeFn_single, Pi.single_eq_same] using h0
  exact h1.unique h2

/-- Any bounded linear operator `D : lp K 2 →L[𝕜] H` realizing the unconditional synthesis series
`HasSum (fun i ↦ (Λ i).adjoint (c i)) (D c)` necessarily equals `gSynthesisCLM Λ`. -/
theorem eq_gSynthesisCLM_of_hasSum {D : lp K 2 →L[𝕜] H}
    (hD : ∀ c : lp K 2, HasSum (fun i ↦ (Λ i).adjoint (c i)) (D c)) :
    D = gSynthesisCLM Λ := by
  classical
  have hadj := (isGBessel_and_adjoint_eq_of_single (single_apply_of_hasSum_synthesis hD)).2
  calc D = D.adjoint.adjoint := D.adjoint_adjoint.symm
    _ = (gAnalysisCLM Λ).adjoint := by rw [hadj]
    _ = gSynthesisCLM Λ := (gSynthesisCLM_def Λ).symm

/-- A fiberwise operator family `Λ` is g-Bessel if and only if there exists a bounded linear
synthesis operator `D : lp K 2 →L[𝕜] H` with `HasSum (fun i ↦ (Λ i).adjoint (c i)) (D c)` for all
`c : lp K 2`. -/
theorem isGBessel_iff_exists_synthesisCLM :
    IsGBessel Λ ↔
      ∃ D : lp K 2 →L[𝕜] H, ∀ c : lp K 2, HasSum (fun i ↦ (Λ i).adjoint (c i)) (D c) := by
  classical
  exact ⟨fun hΛ ↦ ⟨gSynthesisCLM Λ, hasSum_gSynthesisCLM hΛ⟩,
    fun ⟨_, hD⟩ ↦ (isGBessel_and_adjoint_eq_of_single (single_apply_of_hasSum_synthesis hD)).1⟩

private lemma injective_and_isClosed_range_gAnalysisCLM_of_surjective_gSynthesisCLM
    (hsurj : Function.Surjective (gSynthesisCLM Λ)) :
    Function.Injective (gAnalysisCLM Λ) ∧
      IsClosed (LinearMap.range (gAnalysisCLM Λ).toLinearMap : Set (lp K 2)) := by
  have hrange_top : (gSynthesisCLM Λ).range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hclosed_syn : IsClosed ((gSynthesisCLM Λ).range : Set H) := by
    rw [hrange_top]; exact isClosed_univ
  have hclosed_ana : IsClosed ((gAnalysisCLM Λ).range : Set (lp K 2)) := by
    rw [← adjoint_gSynthesisCLM Λ]
    exact (gSynthesisCLM Λ).isClosed_range_adjoint_of_isClosed_range hclosed_syn
  have hker_bot : (gAnalysisCLM Λ).ker = ⊥ := by
    rw [← adjoint_gSynthesisCLM Λ, ← (gSynthesisCLM Λ).orthogonal_range, hrange_top,
      Submodule.top_orthogonal_eq_bot]
  exact ⟨LinearMap.ker_eq_bot.mp hker_bot, hclosed_ana⟩

private lemma isGFrame_of_isGBessel_of_injective_of_isClosed_range
    (hB : IsGBessel Λ) (hinj : Function.Injective (gAnalysisCLM Λ))
    (hclosed : IsClosed (LinearMap.range (gAnalysisCLM Λ).toLinearMap : Set (lp K 2))) :
    IsGFrame Λ := by
  have : CompleteSpace (gAnalysisCLM Λ).range := hclosed.completeSpace_coe
  let T : H →L[𝕜] (gAnalysisCLM Λ).range :=
    (gAnalysisCLM Λ).codRestrict (gAnalysisCLM Λ).range fun f ↦ LinearMap.mem_range_self _ f
  have hT_ker : T.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    apply hinj
    have h0 : T f = 0 := hf
    have hcoe : ((T f : (gAnalysisCLM Λ).range) : lp K 2) = 0 := congrArg Subtype.val h0
    simpa [T] using hcoe
  have hT_range : T.range = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨y, f, rfl⟩
    exact ⟨f, Subtype.ext rfl⟩
  let e : H ≃L[𝕜] (gAnalysisCLM Λ).range := ContinuousLinearEquiv.ofBijective T hT_ker hT_range
  obtain ⟨B₀, hB₀⟩ := isGBessel_iff.mp hB
  let B : ℝ := max B₀ 1
  have hB_ge : 1 ≤ B := le_max_right _ _
  have hB_bound : IsGBesselWithBound Λ B := hB₀.mono (le_max_left _ _)
  let c : ℝ := max ‖(e.symm : (gAnalysisCLM Λ).range →L[𝕜] H)‖ 1
  have hc_ge : 1 ≤ c := le_max_right _ _
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge
  have hA_pos : 0 < (c ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hc_pos)
  have hA_le_B : (c ^ 2)⁻¹ ≤ B := (inv_le_one_of_one_le₀ (by nlinarith)).trans hB_ge
  refine isGFrame_iff.mpr ⟨(c ^ 2)⁻¹, B, isGFrameWithBounds_iff.mpr
    ⟨hA_pos, hA_le_B, fun f ↦ ⟨hB_bound.summable f, ?_, hB_bound.tsum_le f⟩⟩⟩
  have hnorm : ‖f‖ ≤ c * ‖gAnalysisCLM Λ f‖ := by
    calc ‖f‖ = ‖e.symm (e f)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖(e.symm : (gAnalysisCLM Λ).range →L[𝕜] H)‖ * ‖e f‖ :=
        (e.symm : (gAnalysisCLM Λ).range →L[𝕜] H).le_opNorm (e f)
      _ ≤ c * ‖e f‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ = c * ‖gAnalysisCLM Λ f‖ := rfl
  have hsq : ‖f‖ ^ 2 ≤ c ^ 2 * ∑' i, ‖Λ i f‖ ^ 2 := by
    rw [← norm_gAnalysisCLM_apply_sq hB, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg f) hnorm 2
  exact (inv_mul_le_iff₀ (sq_pos_of_pos hc_pos)).mpr hsq

/-- A fiberwise operator family `Λ` is a g-frame if and only if it is g-Bessel and its synthesis
operator `gSynthesisCLM Λ` is surjective. -/
theorem isGFrame_iff_isGBessel_and_surjective_gSynthesisCLM :
    IsGFrame Λ ↔ IsGBessel Λ ∧ Function.Surjective (gSynthesisCLM Λ) := by
  refine ⟨fun hΛ ↦ ⟨hΛ.isGBessel, fun f ↦ ?_⟩, fun ⟨hB, hsurj⟩ ↦ ?_⟩
  · refine ⟨gAnalysisCLM Λ (Ring.inverse (gFrameCLM Λ) f), ?_⟩
    rw [← gFrameCLM_apply, ← ContinuousLinearMap.comp_apply, gFrameCLM_comp_ringInverse hΛ,
      one_apply_eq_self]
  · obtain ⟨hinj, hclosed⟩ :=
      injective_and_isClosed_range_gAnalysisCLM_of_surjective_gSynthesisCLM hsurj
    exact isGFrame_of_isGBessel_of_injective_of_isClosed_range hB hinj hclosed

/-- A fiberwise operator family `Λ` is a g-frame if and only if it is g-Bessel and its analysis
operator `gAnalysisCLM Λ` is injective with closed range. -/
theorem isGFrame_iff_isGBessel_and_injective_closed_range_gAnalysisCLM :
    IsGFrame Λ ↔
      IsGBessel Λ ∧ Function.Injective (gAnalysisCLM Λ) ∧
        IsClosed (LinearMap.range (gAnalysisCLM Λ).toLinearMap : Set (lp K 2)) := by
  refine ⟨fun hΛ ↦ ?_, fun ⟨hB, hinj, hclosed⟩ ↦
    isGFrame_of_isGBessel_of_injective_of_isClosed_range hB hinj hclosed⟩
  obtain ⟨hB, hsurj⟩ := isGFrame_iff_isGBessel_and_surjective_gSynthesisCLM.mp hΛ
  exact ⟨hB, injective_and_isClosed_range_gAnalysisCLM_of_surjective_gSynthesisCLM hsurj⟩

/-- A fiberwise operator family `Λ` is a g-Riesz basis if and only if it is g-Bessel and its
synthesis operator `gSynthesisCLM Λ` is bijective. -/
theorem isGRieszBasis_iff_isGBessel_and_bijective_gSynthesisCLM :
    IsGRieszBasis Λ ↔ IsGBessel Λ ∧ Function.Bijective (gSynthesisCLM Λ) := by
  classical
  refine ⟨fun hΛ ↦ ⟨hΛ.isGRieszSequence.isGBessel, hΛ.bijective_gSynthesisCLM⟩,
    fun ⟨hB, hbij⟩ ↦ ?_⟩
  have hcomplete : IsGComplete Λ := by
    rw [isGComplete_iff_dense_range_gSynthesisCLM hB, hbij.2.range_eq]
    exact dense_univ
  let e : lp K 2 ≃L[𝕜] H := ContinuousLinearEquiv.ofBijective (gSynthesisCLM Λ)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  let c₁ : ℝ := max ‖(e.symm : H →L[𝕜] lp K 2)‖ 1
  let c₂ : ℝ := max ‖gSynthesisCLM Λ‖ 1
  have hc₁_ge : 1 ≤ c₁ := le_max_right _ _
  have hc₂_ge : 1 ≤ c₂ := le_max_right _ _
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le zero_lt_one hc₁_ge
  have hA_pos : 0 < (c₁ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hc₁_pos)
  have hA_le_B : (c₁ ^ 2)⁻¹ ≤ c₂ ^ 2 :=
    (inv_le_one_of_one_le₀ (by nlinarith)).trans (by nlinarith)
  refine isGRieszBasis_iff.mpr ⟨hcomplete, isGRieszSequence_iff.mpr
    ⟨(c₁ ^ 2)⁻¹, c₂ ^ 2, isGRieszSequenceWithBounds_iff.mpr ⟨hA_pos, hA_le_B, fun s g ↦ ?_⟩⟩⟩
  set u : lp K 2 := ∑ i ∈ s, lp.single 2 i (g i)
  have hu_norm : ‖u‖ ^ 2 = ∑ i ∈ s, ‖g i‖ ^ 2 := norm_sum_single_lp_sq s g
  have hu_syn : gSynthesisCLM Λ u = ∑ i ∈ s, (Λ i).adjoint (g i) :=
    gSynthesisCLM_sum_single hB s g
  rw [← hu_norm, ← hu_syn]
  refine ⟨?_, ?_⟩
  · have hlow : ‖u‖ ≤ c₁ * ‖gSynthesisCLM Λ u‖ := by
      calc ‖u‖ = ‖e.symm (e u)‖ := by rw [e.symm_apply_apply]
        _ ≤ ‖(e.symm : H →L[𝕜] lp K 2)‖ * ‖e u‖ := (e.symm : H →L[𝕜] lp K 2).le_opNorm (e u)
        _ ≤ c₁ * ‖gSynthesisCLM Λ u‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    exact (inv_mul_le_iff₀ (sq_pos_of_pos hc₁_pos)).mpr
      (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg u) hlow 2)
  · have hupp : ‖gSynthesisCLM Λ u‖ ≤ c₂ * ‖u‖ :=
      ((gSynthesisCLM Λ).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hupp 2

/-- A fiberwise operator family `Λ` is a g-Riesz basis if and only if it is g-Bessel and its
analysis operator `gAnalysisCLM Λ` is bijective. -/
theorem isGRieszBasis_iff_isGBessel_and_bijective_gAnalysisCLM :
    IsGRieszBasis Λ ↔ IsGBessel Λ ∧ Function.Bijective (gAnalysisCLM Λ) := by
  refine ⟨fun hΛ ↦ ⟨hΛ.isGRieszSequence.isGBessel, hΛ.bijective_gAnalysisCLM⟩,
    fun ⟨hB, hbij⟩ ↦ ?_⟩
  rw [isGRieszBasis_iff_isGBessel_and_bijective_gSynthesisCLM]
  refine ⟨hB, ?_⟩
  let e : H ≃L[𝕜] lp K 2 := ContinuousLinearEquiv.ofBijective (gAnalysisCLM Λ)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  let eInvAdj : H →L[𝕜] lp K 2 := (e.symm : lp K 2 →L[𝕜] H).adjoint
  have hleft : eInvAdj.comp (gSynthesisCLM Λ) = 1 := by
    have h1 : (gAnalysisCLM Λ).comp (e.symm : lp K 2 →L[𝕜] H) = 1 := by
      ext1 c; exact e.apply_symm_apply c
    have h2 := congr_arg ContinuousLinearMap.adjoint h1
    simpa only [ContinuousLinearMap.adjoint_comp, gSynthesisCLM_def, ContinuousLinearMap.one_def,
      ContinuousLinearMap.adjoint_id] using h2
  have hright : (gSynthesisCLM Λ).comp eInvAdj = 1 := by
    have h1 : (e.symm : lp K 2 →L[𝕜] H).comp (gAnalysisCLM Λ) = 1 := by
      ext f; exact e.symm_apply_apply f
    have h2 := congr_arg ContinuousLinearMap.adjoint h1
    simpa only [ContinuousLinearMap.adjoint_comp, gSynthesisCLM_def, ContinuousLinearMap.one_def,
      ContinuousLinearMap.adjoint_id] using h2
  exact ⟨Function.LeftInverse.injective (f := gSynthesisCLM Λ) (g := eInvAdj) fun c ↦
      congr_arg (fun T : lp K 2 →L[𝕜] lp K 2 ↦ T c) hleft,
    Function.RightInverse.surjective (f := gSynthesisCLM Λ) (g := eInvAdj) fun f ↦
      congr_arg (fun T : H →L[𝕜] H ↦ T f) hright⟩

/-- For any g-frame `Λ`, the synthesis operator `gSynthesisCLM Λ` has closed range (equal to `⊤`).
-/
theorem isClosed_range_gSynthesisCLM_of_isGFrame (hΛ : IsGFrame Λ) :
    IsClosed (LinearMap.range (gSynthesisCLM Λ).toLinearMap : Set H) := by
  have hsurj := (isGFrame_iff_isGBessel_and_surjective_gSynthesisCLM.mp hΛ).2
  rw [LinearMap.range_eq_top.mpr hsurj]
  exact isClosed_univ

/-- For any g-frame `Λ`, the analysis operator `gAnalysisCLM Λ` has closed range in `lp K 2`. -/
theorem isClosed_range_gAnalysisCLM_of_isGFrame (hΛ : IsGFrame Λ) :
    IsClosed (LinearMap.range (gAnalysisCLM Λ).toLinearMap : Set (lp K 2)) :=
  (isGFrame_iff_isGBessel_and_injective_closed_range_gAnalysisCLM.mp hΛ).2.2

/-- Explicit Moore–Penrose pseudoinverse formula for the synthesis operator of a g-frame `Λ`:
`(gSynthesisCLM Λ)⁺ = gAnalysisCLM Λ ∘ S_Λ⁻¹`. -/
theorem moorePenrose_gSynthesisCLM (hΛ : IsGFrame Λ)
    (hclosed : IsClosed (LinearMap.range (gSynthesisCLM Λ).toLinearMap : Set H)) :
    (gSynthesisCLM Λ).moorePenrose hclosed =
      (gAnalysisCLM Λ).comp (Ring.inverse (gFrameCLM Λ)) := by
  let Q : H →L[𝕜] lp K 2 := (gAnalysisCLM Λ).comp (Ring.inverse (gFrameCLM Λ))
  have hDQ : (gSynthesisCLM Λ).comp Q = 1 := by
    rw [← ContinuousLinearMap.comp_assoc, ← gFrameCLM_def]
    exact gFrameCLM_comp_ringInverse hΛ
  have hDQD : (gSynthesisCLM Λ).comp (Q.comp (gSynthesisCLM Λ)) = gSynthesisCLM Λ := by
    rw [← ContinuousLinearMap.comp_assoc, hDQ, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp]
  have hQDQ : Q.comp ((gSynthesisCLM Λ).comp Q) = Q := by
    rw [hDQ, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  have hsymDQ : (((gSynthesisCLM Λ).comp Q : H →L[𝕜] H) : H →ₗ[𝕜] H).IsSymmetric := by
    rw [hDQ]; exact (IsSelfAdjoint.one _).isSymmetric
  have hsymQD : ((Q.comp (gSynthesisCLM Λ) : lp K 2 →L[𝕜] lp K 2) :
      lp K 2 →ₗ[𝕜] lp K 2).IsSymmetric := by
    have hsa : IsSelfAdjoint (Q.comp (gSynthesisCLM Λ)) := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_comp, adjoint_gSynthesisCLM, ← gSynthesisCLM_def,
        ← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_ringInverse_gFrameCLM Λ).star_eq,
        ContinuousLinearMap.comp_assoc]
    exact hsa.isSymmetric
  have hmp : LinearMap.IsMoorePenroseInverse
      ((gSynthesisCLM Λ : lp K 2 →L[𝕜] H) : lp K 2 →ₗ[𝕜] H)
      ((Q : H →L[𝕜] lp K 2) : H →ₗ[𝕜] lp K 2) :=
    { comp_comp_self := congrArg ContinuousLinearMap.toLinearMap hDQD
      comp_comp_self' := congrArg ContinuousLinearMap.toLinearMap hQDQ
      isSymmetric_comp := hsymDQ
      isSymmetric_comp' := hsymQD }
  exact (((gSynthesisCLM Λ).eq_moorePenrose_iff_isMoorePenroseInverse hclosed Q).mp hmp).symm

/-- The Moore–Penrose pseudoinverse of `gSynthesisCLM Λ` equals the analysis operator of the
canonical dual g-frame. -/
theorem moorePenrose_gSynthesisCLM_eq_gAnalysisCLM_canonicalDualGFrame (hΛ : IsGFrame Λ)
    (hclosed : IsClosed (LinearMap.range (gSynthesisCLM Λ).toLinearMap : Set H)) :
    (gSynthesisCLM Λ).moorePenrose hclosed = gAnalysisCLM (canonicalDualGFrame Λ) := by
  rw [moorePenrose_gSynthesisCLM hΛ hclosed, gAnalysisCLM_canonicalDualGFrame hΛ]

/-- Explicit Moore–Penrose pseudoinverse formula for the analysis operator of a g-frame `Λ`:
`(gAnalysisCLM Λ)⁺ = S_Λ⁻¹ ∘ gSynthesisCLM Λ`. -/
theorem moorePenrose_gAnalysisCLM (hΛ : IsGFrame Λ)
    (hclosed : IsClosed (LinearMap.range (gAnalysisCLM Λ).toLinearMap : Set (lp K 2))) :
    (gAnalysisCLM Λ).moorePenrose hclosed =
      (Ring.inverse (gFrameCLM Λ)).comp (gSynthesisCLM Λ) := by
  have hclosed_syn : IsClosed ((gSynthesisCLM Λ).range : Set H) :=
    isClosed_range_gSynthesisCLM_of_isGFrame hΛ
  have hadj := (gSynthesisCLM Λ).moorePenrose_adjoint hclosed_syn
  rw [moorePenrose_gSynthesisCLM hΛ hclosed_syn, ContinuousLinearMap.adjoint_comp,
    ← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_ringInverse_gFrameCLM Λ).star_eq,
    ← gSynthesisCLM_def] at hadj
  have heq : (gAnalysisCLM Λ).moorePenrose hclosed =
      (gSynthesisCLM Λ).adjoint.moorePenrose
        ((gSynthesisCLM Λ).isClosed_range_adjoint_of_isClosed_range hclosed_syn) := by
    congr 1
    exact (adjoint_gSynthesisCLM Λ).symm
  exact heq.trans hadj

/-- The Moore–Penrose pseudoinverse of `gAnalysisCLM Λ` equals the synthesis operator of the
canonical dual g-frame. -/
theorem moorePenrose_gAnalysisCLM_eq_gSynthesisCLM_canonicalDualGFrame (hΛ : IsGFrame Λ)
    (hclosed : IsClosed (LinearMap.range (gAnalysisCLM Λ).toLinearMap : Set (lp K 2))) :
    (gAnalysisCLM Λ).moorePenrose hclosed = gSynthesisCLM (canonicalDualGFrame Λ) := by
  rw [moorePenrose_gAnalysisCLM hΛ hclosed, gSynthesisCLM_def (canonicalDualGFrame Λ),
    gAnalysisCLM_canonicalDualGFrame hΛ, ContinuousLinearMap.adjoint_comp,
    ← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_ringInverse_gFrameCLM Λ).star_eq,
    ← gSynthesisCLM_def]

/-- Topological linear equivalence `lp K 2 ≃L[𝕜] H` induced by the synthesis operator of a
g-Riesz basis `Λ`. -/
noncomputable def gSynthesisEquiv (hΛ : IsGRieszBasis Λ) : lp K 2 ≃L[𝕜] H :=
  ContinuousLinearEquiv.ofBijective (gSynthesisCLM Λ)
    (LinearMap.ker_eq_bot.mpr hΛ.bijective_gSynthesisCLM.1)
    (LinearMap.range_eq_top.mpr hΛ.bijective_gSynthesisCLM.2)

/-- The underlying continuous linear map of `gSynthesisEquiv hΛ` is `gSynthesisCLM Λ`. -/
@[simp] theorem coe_gSynthesisEquiv (hΛ : IsGRieszBasis Λ) :
    (gSynthesisEquiv hΛ : lp K 2 →L[𝕜] H) = gSynthesisCLM Λ := by ext1 c; rfl

/-- Pointwise evaluation of `gSynthesisEquiv hΛ` agrees with `gSynthesisCLM Λ`. -/
@[simp] theorem gSynthesisEquiv_apply (hΛ : IsGRieszBasis Λ) (c : lp K 2) :
    gSynthesisEquiv hΛ c = gSynthesisCLM Λ c := by rfl

/-- Inverse formula `(gSynthesisEquiv hΛ).symm = gAnalysisCLM Λ ∘ S_Λ⁻¹` for a g-Riesz basis `Λ`.
-/
theorem gSynthesisEquiv_symm_toCLM (hΛ : IsGRieszBasis Λ) :
    (gSynthesisEquiv hΛ).symm.toContinuousLinearMap =
      (gAnalysisCLM Λ).comp (Ring.inverse (gFrameCLM Λ)) := by
  ext1 f
  apply (gSynthesisEquiv hΛ).injective
  rw [ContinuousLinearEquiv.coe_coe, (gSynthesisEquiv hΛ).apply_symm_apply, gSynthesisEquiv_apply,
    ContinuousLinearMap.comp_apply, ← gFrameCLM_apply, ← ContinuousLinearMap.comp_apply,
    gFrameCLM_comp_ringInverse hΛ.isGFrame, one_apply_eq_self]

/-- Topological linear equivalence `H ≃L[𝕜] lp K 2` induced by the analysis operator of a
g-Riesz basis `Λ`. -/
noncomputable def gAnalysisEquiv (hΛ : IsGRieszBasis Λ) : H ≃L[𝕜] lp K 2 :=
  ContinuousLinearEquiv.ofBijective (gAnalysisCLM Λ)
    (LinearMap.ker_eq_bot.mpr hΛ.bijective_gAnalysisCLM.1)
    (LinearMap.range_eq_top.mpr hΛ.bijective_gAnalysisCLM.2)

/-- The underlying continuous linear map of `gAnalysisEquiv hΛ` is `gAnalysisCLM Λ`. -/
@[simp] theorem coe_gAnalysisEquiv (hΛ : IsGRieszBasis Λ) :
    (gAnalysisEquiv hΛ : H →L[𝕜] lp K 2) = gAnalysisCLM Λ := by ext1 f; rfl

/-- Pointwise evaluation of `gAnalysisEquiv hΛ` agrees with `gAnalysisCLM Λ`. -/
@[simp] theorem gAnalysisEquiv_apply (hΛ : IsGRieszBasis Λ) (f : H) :
    gAnalysisEquiv hΛ f = gAnalysisCLM Λ f := by rfl

/-- Inverse formula `(gAnalysisEquiv hΛ).symm = S_Λ⁻¹ ∘ gSynthesisCLM Λ` for a g-Riesz basis `Λ`.
-/
theorem gAnalysisEquiv_symm_toCLM (hΛ : IsGRieszBasis Λ) :
    (gAnalysisEquiv hΛ).symm.toContinuousLinearMap =
      (Ring.inverse (gFrameCLM Λ)).comp (gSynthesisCLM Λ) := by
  ext1 c
  apply (gAnalysisEquiv hΛ).injective
  have h1 : (gAnalysisCLM Λ).comp ((Ring.inverse (gFrameCLM Λ)).comp (gSynthesisCLM Λ)) = 1 := by
    have hcomp : ((gSynthesisEquiv hΛ).symm : H →L[𝕜] lp K 2).comp (gSynthesisCLM Λ) = 1 := by
      ext1 u; exact (gSynthesisEquiv hΛ).symm_apply_apply u
    rw [gSynthesisEquiv_symm_toCLM hΛ, ContinuousLinearMap.comp_assoc] at hcomp
    exact hcomp
  rw [ContinuousLinearEquiv.coe_coe, (gAnalysisEquiv hΛ).apply_symm_apply, gAnalysisEquiv_apply,
    ← ContinuousLinearMap.comp_apply, h1, one_apply_eq_self]

/-- A fiberwise operator family `Λ` is an `(A, B)`-g-Riesz basis if and only if it is a g-Riesz
basis and an `(A, B)`-g-frame. -/
theorem isGRieszBasisWithBounds_iff_isGRieszBasis_and_isGFrameWithBounds :
    IsGRieszBasisWithBounds Λ A B ↔ IsGRieszBasis Λ ∧ IsGFrameWithBounds Λ A B := by
  classical
  refine ⟨fun h ↦ ⟨h.isGRieszBasis, h.isGFrameWithBounds⟩, fun ⟨hR, hF⟩ ↦ ?_⟩
  refine isGRieszBasisWithBounds_iff.mpr
    ⟨hR.isGComplete, isGRieszSequenceWithBounds_iff.mpr ⟨hF.lower_pos, hF.le, fun s g ↦ ?_⟩⟩
  set u : lp K 2 := ∑ i ∈ s, lp.single 2 i (g i)
  have hu_norm : ‖u‖ ^ 2 = ∑ i ∈ s, ‖g i‖ ^ 2 := norm_sum_single_lp_sq s g
  have hu_syn : gSynthesisCLM Λ u = ∑ i ∈ s, (Λ i).adjoint (g i) :=
    gSynthesisCLM_sum_single hF.isGBessel s g
  rw [← hu_norm, ← hu_syn]
  refine ⟨?_, ?_⟩
  · set f : H := gSynthesisCLM Λ u
    have huf : u = (gAnalysisCLM Λ) (Ring.inverse (gFrameCLM Λ) f) := by
      have hsymm : (gSynthesisEquiv hR).symm f = u := (gSynthesisEquiv hR).symm_apply_apply u
      rw [← hsymm, ← ContinuousLinearEquiv.coe_coe, gSynthesisEquiv_symm_toCLM hR,
        ContinuousLinearMap.comp_apply]
    have hSinv : gFrameCLM Λ (Ring.inverse (gFrameCLM Λ) f) = f := by
      rw [← ContinuousLinearMap.comp_apply, gFrameCLM_comp_ringInverse hF.isGFrame,
        one_apply_eq_self]
    have hu_sq : ‖u‖ ^ 2 ≤ A⁻¹ * ‖f‖ ^ 2 := by
      calc ‖u‖ ^ 2 = ‖gAnalysisCLM Λ (Ring.inverse (gFrameCLM Λ) f)‖ ^ 2 := by rw [huf]
        _ = RCLike.re ⟪gFrameCLM Λ (Ring.inverse (gFrameCLM Λ) f),
              Ring.inverse (gFrameCLM Λ) f⟫_𝕜 := by
            rw [inner_gFrameCLM_left, inner_self_eq_norm_sq]
        _ = RCLike.re ⟪f, Ring.inverse (gFrameCLM Λ) f⟫_𝕜 := by rw [hSinv]
        _ ≤ ‖f‖ * ‖Ring.inverse (gFrameCLM Λ) f‖ :=
            (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖f‖ * (‖Ring.inverse (gFrameCLM Λ)‖ * ‖f‖) :=
            mul_le_mul_of_nonneg_left ((Ring.inverse (gFrameCLM Λ)).le_opNorm f) (norm_nonneg f)
        _ ≤ ‖f‖ * (A⁻¹ * ‖f‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hF.opNorm_ringInverse_gFrameCLM_le (norm_nonneg f))
              (norm_nonneg f)
        _ = A⁻¹ * ‖f‖ ^ 2 := by ring
    exact (le_inv_mul_iff₀ hF.lower_pos).mp hu_sq
  · have hnorm : ‖gSynthesisCLM Λ u‖ ≤ Real.sqrt B * ‖u‖ :=
      ((gSynthesisCLM Λ).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hF.isGBesselWithBound.opNorm_gSynthesisCLM_le (norm_nonneg u))
    calc ‖gSynthesisCLM Λ u‖ ^ 2 ≤ (Real.sqrt B * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = B * ‖u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hF.upper_pos.le]

end GFrameOperators

end InnerProductSpace
