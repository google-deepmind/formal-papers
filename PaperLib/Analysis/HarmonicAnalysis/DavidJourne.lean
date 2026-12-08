module

public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund
public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.Basic
public import Mathlib.Analysis.Distribution.Distribution
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.Distribution.TestFunction.SmulLeft

import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.ZeroReduction
import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.ZeroT1
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Dilation
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Fourier.LpSpace

/-!
# The David–Journé $T(1)$ Theorem, Calderón–Zygmund Consequences, and Sharpness Counterexamples

Formalization of the **David–Journé $T(1)$ Theorem** (David–Journé 1984, Ann. of Math. 120,
371–397) on nontrivial finite-dimensional real inner product spaces `V` over canonical Mathlib and
TauCeti distributions (`𝓓(⊤, ℝ)`, `𝓓'(⊤, ℂ)`), $L^2$ embeddings, and $\mathrm{BMO}$ spaces.

## Main declarations

* `testFunctionToLpComplex`, `lpToDistribution`, `HasOffDiagonalKernelRep`,
  `HasWeakBoundednessProperty`, `HasT1InBMO`, `HasTransposeT1InBMO`: proved in Lean with standard
  axioms, definitions & API
  (re-exported from `DavidJourne.Basic`).
* `isCalderonZygmundOperator_of_distributional_pairing`: proved under standard Lean axioms, CZ
  bridge.
* `david_journe_T1_exists_L2_extension`: pure-proof under standard Lean axioms of the David–Journé
  $T(1)$ theorem, with
  consequences under standard Lean axioms (`exists_calderonZygmundOperator`, `weakType_one_one`,
  `strongType_Lp`,
  `bmo`, `antisymmetric`, `reduced`) and the Hytönen-$A_2$-dependent
  `david_journe_T1_weighted_Ap`.
* `hasWeakBoundednessProperty_of_L2_bounded`, `david_journe_zero_witness`, `mulConstDistOp`,
  `hilbertDistOp`, `derivDistOp`, `mulCoordDistOp`: witnesses under standard Lean axioms &
  sharpness counterexamples.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal FourierTransform NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Distributional Integrability Helper -/

private lemma integrable_ofReal_testFunction
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (φ : 𝓓((⊤ : Opens V), ℝ)) :
    Integrable (fun x : V ↦ (φ x : ℂ)) volume :=
  (Complex.continuous_ofReal.comp φ.continuous).integrable_of_hasCompactSupport
    (φ.hasCompactSupport.comp_left Complex.ofReal_zero)

/-! ### 2. standard Lean axioms Bridge to Calderón–Zygmund Operators -/

section CompactSeparation

private lemma exists_pos_dist_le_of_disjoint_isCompact {V : Type*} [MetricSpace V]
    {s t : Set V} (hs : IsCompact s) (ht : IsCompact t) (hdisj : Disjoint s t) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ s, ∀ y ∈ t, d ≤ dist x y := by
  by_cases hne : (s ×ˢ t).Nonempty
  · obtain ⟨⟨x₀, y₀⟩, hmem, hmin⟩ := (hs.prod ht).exists_isMinOn hne continuous_dist.continuousOn
    exact ⟨dist x₀ y₀, dist_pos.mpr fun heq ↦ hdisj.le_bot ⟨hmem.1, heq ▸ hmem.2⟩,
      fun x hx y hy ↦ hmin (show (x, y) ∈ s ×ˢ t from ⟨hx, hy⟩)⟩
  · exact ⟨1, one_pos, fun x hx y hy ↦ False.elim (hne ⟨(x, y), hx, hy⟩)⟩

private lemma isStandardCZKernel_norm_le_of_dist_ge {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V]
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsStandardCZKernel K C₀ C δ)
    {d : ℝ} (hd : 0 < d) {x y : V} (hxy : d ≤ dist x y) :
    ‖K x y‖ ≤ (C₀ : ℝ) * d ^ (-(Module.finrank ℝ V : ℝ)) := by
  refine (hK.2.2.2.1 x y fun h ↦ by subst h; linarith [dist_self x]).trans
    (mul_le_mul_of_nonneg_left ?_ C₀.coe_nonneg)
  rw [Real.rpow_neg (hd.le.trans hxy), Real.rpow_neg hd.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hd _) (Real.rpow_le_rpow hd.le hxy (Nat.cast_nonneg _))

end CompactSeparation

section CZBridge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma integrable_kernel_slice_and_prod {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) {s t : Set V} {d : ℝ} (hd : 0 < d)
    (hdist : ∀ x ∈ s, ∀ y ∈ t, d ≤ dist x y) {f g : V → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (hfs : ∀ x ∉ s, f x = 0) (hgt : ∀ y ∉ t, g y = 0) :
    Integrable (fun p : V × V ↦ K p.1 p.2 * g p.2 * f p.1) (volume.prod volume) ∧
    ∀ x : V, Integrable (fun y : V ↦ K x y * g y * f x) volume := by
  set M : ℝ := (C₀ : ℝ) * d ^ (-(Module.finrank ℝ V : ℝ))
  have hbound : ∀ x y : V, ‖K x y * g y * f x‖ ≤ M * (‖f x‖ * ‖g y‖) := fun x y ↦ by
    by_cases hx : x ∈ s
    · by_cases hy : y ∈ t
      · rw [norm_mul, norm_mul]
        calc ‖K x y‖ * ‖g y‖ * ‖f x‖ ≤ M * ‖g y‖ * ‖f x‖ := by
              gcongr; exact isStandardCZKernel_norm_le_of_dist_ge hK hd (hdist x hx y hy)
          _ = M * (‖f x‖ * ‖g y‖) := by ring
      · rw [hgt y hy, mul_zero, zero_mul, norm_zero]; positivity
    · rw [hfs x hx, mul_zero, norm_zero]; positivity
  exact ⟨Integrable.mono' ((hf.norm.mul_prod hg.norm).const_mul M)
    ((hK.2.1.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd).mul
      hf.aestronglyMeasurable.comp_fst) (.of_forall fun ⟨x, y⟩ ↦ hbound x y), fun x ↦
    Integrable.mono' (hg.norm.const_mul (M * ‖f x‖))
      (((hK.2.1.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable).mul_const _)
      (.of_forall fun y ↦ by simpa only [mul_assoc] using hbound x y)⟩

private lemma locallyIntegrableOn_kernel_integral {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) (f : Lp ℂ 2 (volume : Measure V)) {s : Set V}
    (hs : IsCompact s) (hf : ∀ᵐ y, y ∉ s → f y = 0) :
    LocallyIntegrableOn (fun x : V ↦ ∫ y : V, K x y * f y) sᶜ volume := by
  rw [locallyIntegrableOn_iff hs.isClosed.isOpen_compl.isLocallyClosed]
  intro W hWs hW
  obtain ⟨d, hd, hdist⟩ := exists_pos_dist_le_of_disjoint_isCompact hW hs
    (Set.disjoint_left.mpr fun x hxW hxs ↦ hWs hxW hxs)
  set M : ℝ := (C₀ : ℝ) * d ^ (-(Module.finrank ℝ V : ℝ))
  have hf_int : Integrable (s.indicator (f : V → ℂ)) volume :=
    (integrable_indicator_iff hs.measurableSet).mpr
      (((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact hs)
  have hae_f : (f : V → ℂ) =ᵐ[volume] s.indicator (f : V → ℂ) :=
    hf.mono fun y hy ↦ by by_cases hys : y ∈ s <;> simp [hys, hy]
  refine Integrable.mono' (integrableOn_const (C := M * ∫ y, ‖s.indicator (f : V → ℂ) y‖)
    hW.measure_lt_top.ne) ((hK.2.1.aestronglyMeasurable.mul
      (hf_int.aestronglyMeasurable.comp_snd (μ := volume.restrict W))).integral_prod_right'.congr
      (.of_forall fun x ↦ integral_congr_ae (hae_f.mono fun y hy ↦ by
        simp only [Pi.mul_apply, Function.uncurry_apply_pair, hy]))) ?_
  filter_upwards [ae_restrict_mem hW.measurableSet] with x hxW
  rw [show ∫ y : V, K x y * f y = ∫ y : V, K x y * s.indicator (f : V → ℂ) y from
    integral_congr_ae (hae_f.mono fun y hy ↦ by simp only [hy])]
  calc ‖∫ y : V, K x y * s.indicator (f : V → ℂ) y‖
      ≤ ∫ y : V, ‖K x y * s.indicator (f : V → ℂ) y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : V, M * ‖s.indicator (f : V → ℂ) y‖ :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hf_int.norm.const_mul M)
          (.of_forall fun y ↦ by
            dsimp only
            by_cases hys : y ∈ s
            · rw [indicator_of_mem hys, norm_mul]
              exact mul_le_mul_of_nonneg_right
                (isStandardCZKernel_norm_le_of_dist_ge hK hd (hdist x hxW y hys)) (norm_nonneg _)
            · simp [hys])
    _ = M * ∫ y : V, ‖s.indicator (f : V → ℂ) y‖ := integral_const_mul _ _

private lemma exists_testFunction_approx_L2 (f : Lp ℂ 2 (volume : Measure V)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : 𝓓((⊤ : Opens V), ℂ),
      ‖TestFunction.ambientToLp (p := 2) (volume : Measure V) Φ - f‖ ≤ ε := by
  obtain ⟨h, hhc, hfh, hcont, _⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  set Cvol : ℝ := (volume (cthickening (1 : ℝ) (tsupport h))).toReal ^ (2⁻¹ : ℝ) + 1
  set η : ℝ := (ε / 2) / Cvol
  have hη_pos : 0 < η := div_pos (half_pos hε) (by positivity)
  obtain ⟨Φ, hΦ_supp, hΦ_dist⟩ := hcont.exists_testFunction_dist_le (Ω := (⊤ : Opens V))
    hhc.isCompact Subset.rfl one_pos (subset_univ _) hη_pos
  have hΦh : eLpNorm (fun x : V ↦ (Φ x : ℂ) - h x) 2 volume ≤ ENNReal.ofReal (ε / 2) := by
    refine (eLpNorm_mono_ae_real (g := (cthickening (1 : ℝ) (tsupport h)).indicator (fun _ ↦ η))
      (p := 2) (μ := volume) (Φ.continuous.sub hcont).aestronglyMeasurable (.of_forall fun x ↦ by
        dsimp only [Pi.sub_apply]
        by_cases hx : x ∈ cthickening (1 : ℝ) (tsupport h)
        · rw [indicator_of_mem hx, ← dist_eq_norm]; exact hΦ_dist x
        · rw [indicator_of_notMem hx,
            image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hΦ_supp hm)),
            image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (self_subset_cthickening _ hm)),
            sub_self, norm_zero])).trans ?_
    rw [eLpNorm_indicator_const isClosed_cthickening.measurableSet.nullMeasurableSet
        (by norm_num) (by norm_num), Real.eNorm_eq_ofReal hη_pos.le, ENNReal.toReal_ofNat,
      ← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        hhc.isCompact.cthickening.measure_lt_top.ne),
      ← ENNReal.toReal_rpow, ← ENNReal.ofReal_mul hη_pos.le]
    exact ENNReal.ofReal_le_ofReal <| (mul_le_mul_of_nonneg_left
      (by simpa only [one_div] using le_add_of_nonneg_right zero_le_one) hη_pos.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  refine ⟨Φ, ?_⟩
  rw [Lp.norm_def]; refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
  rw [eLpNorm_congr_ae (g := (fun x : V ↦ (Φ x : ℂ) - h x) + (h - (f : V → ℂ))) (by
    filter_upwards [Lp.coeFn_sub (TestFunction.ambientToLp (p := 2) (volume : Measure V) Φ) f,
      TestFunction.coeFn_ambientToLp (p := 2) (ν := (volume : Measure V)) Φ] with x h1 h2
    dsimp only [Pi.add_apply, Pi.sub_apply]; rw [h1, Pi.sub_apply, h2]; ring)]
  exact (eLpNorm_add_le (by norm_num)).trans ((add_le_add hΦh
    (by simpa only [eLpNorm_sub_comm] using hfh)).trans_eq
    (by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]))

private lemma l1_norm_le_sqrt_vol_mul_l2 {K : Set V} (hK : IsCompact K)
    {u : Lp ℂ 2 (volume : Measure V)} (hu : ∀ᵐ y, y ∉ K → u y = 0) :
    ∫ y : V, ‖u y‖ ≤ Real.sqrt (volume K).toReal * ‖u‖ := by
  have h1 : MemLp (K.indicator (fun _ : V ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hK.measurableSet.nullMeasurableSet 1 (Or.inr hK.measure_lt_top.ne)
  have h2 : MemLp (fun y : V ↦ ‖u y‖) 2 volume := (Lp.memLp u).norm
  have hinner : ∫ y : V, ‖u y‖ = inner ℝ (h1.toLp _) (h2.toLp _) := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp, hu] with y hy1 hy2 hyu
    simp only [hy1, hy2, RCLike.inner_apply, conj_trivial]; by_cases hyK : y ∈ K <;> simp [hyK, hyu]
  have hn1 : ‖h1.toLp _‖ = Real.sqrt (volume K).toReal := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1; rw [show ∫ y : V, inner ℝ (h1.toLp _ y) (h1.toLp _ y) =
        ∫ y : V, K.indicator (fun _ : V ↦ (1 : ℝ)) y from
      integral_congr_ae (h1.coeFn_toLp.mono fun y hy ↦ by
        simp only [hy, RCLike.inner_apply, conj_trivial]; by_cases hyK : y ∈ K <;> simp [hyK]),
      integral_indicator_const _ hK.measurableSet, smul_eq_mul, mul_one, Measure.real_def]
  rw [hinner, ← hn1, ← show ‖h2.toLp _‖ = ‖u‖ by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae h2.coeFn_toLp,
      eLpNorm_norm (u : V → ℂ) (Lp.aestronglyMeasurable u)]]
  exact real_inner_le_norm _ _

private lemma pairing_complexTestFunction_of_offDiagonal
    {S : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsStandardCZKernel K C₀ C δ)
    (hoff : ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      Disjoint (tsupport (φ : V → ℝ)) (tsupport (ψ : V → ℝ)) →
      ∫ x : V, S (testFunctionToLpComplex φ) x * (ψ x : ℂ) =
        ∫ x : V, ∫ y : V, K x y * (φ y : ℂ) * (ψ x : ℂ))
    {Kχ : Set V} {d : ℝ} (hd : 0 < d) (ψ : 𝓓((⊤ : Opens V), ℝ))
    (hdist_Kχ : ∀ x ∈ tsupport (ψ : V → ℝ), ∀ y ∈ Kχ, d ≤ dist x y)
    (Φc : 𝓓((⊤ : Opens V), ℂ)) (hΦc_supp : tsupport (Φc : V → ℂ) ⊆ Kχ) :
    ∫ x : V, S (TestFunction.ambientToLp (p := 2) (volume : Measure V) Φc) x * (ψ x : ℂ) =
      ∫ x : V, (∫ y : V, K x y * Φc y) * (ψ x : ℂ) := by
  let φ₁ : 𝓓((⊤ : Opens V), ℝ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM Φc
  let φ₂ : 𝓓((⊤ : Opens V), ℝ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM Φc
  have hsub : ∀ L : ℂ →L[ℝ] ℝ, tsupport ((TestFunction.postcompCLM (𝕜 := ℝ) L Φc) : V → ℝ) ⊆ Kχ :=
    fun L ↦ (tsupport_comp_subset (map_zero L) _).trans hΦc_supp
  have hdisj : ∀ φ : 𝓓((⊤ : Opens V), ℝ), tsupport (φ : V → ℝ) ⊆ Kχ →
      Disjoint (tsupport (φ : V → ℝ)) (tsupport (ψ : V → ℝ)) := fun φ hφK ↦
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hdist_Kχ x hx2 x (hφK hx1), dist_self x]
  have hu_split : TestFunction.ambientToLp (p := 2) (volume : Measure V) Φc =
      testFunctionToLpComplex φ₁ + Complex.I • testFunctionToLpComplex φ₂ := by
    apply Lp.ext
    filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := (volume : Measure V)) Φc,
      Lp.coeFn_add (testFunctionToLpComplex φ₁) (Complex.I • testFunctionToLpComplex φ₂),
      coeFn_testFunctionToLpComplex φ₁, Lp.coeFn_smul Complex.I (testFunctionToLpComplex φ₂),
      coeFn_testFunctionToLpComplex φ₂] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, h5, smul_eq_mul]
    simp only [φ₁, φ₂, TestFunction.postcompCLM_apply, Function.comp_apply,
      Complex.reCLM_apply, Complex.imCLM_apply]
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [← inner_testFunctionToLpComplex, hu_split, map_add, map_smul, inner_add_right,
    inner_smul_right, inner_testFunctionToLpComplex, inner_testFunctionToLpComplex,
    hoff φ₁ ψ (hdisj φ₁ (hsub _)), hoff φ₂ ψ (hdisj φ₂ (hsub _))]
  have hint_φ : ∀ φ : 𝓓((⊤ : Opens V), ℝ), tsupport (φ : V → ℝ) ⊆ Kχ →
      Integrable (fun x : V ↦ ∫ y : V, K x y * (φ y : ℂ) * (ψ x : ℂ)) volume ∧
      ∀ x : V, Integrable (fun y : V ↦ K x y * (φ y : ℂ) * (ψ x : ℂ)) volume := fun φ hφK ↦ by
    obtain ⟨hp, hs⟩ := integrable_kernel_slice_and_prod hK hd hdist_Kχ
      (integrable_ofReal_testFunction ψ) (integrable_ofReal_testFunction φ)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
      (fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hφK hm)])
    exact ⟨hp.integral_prod_left, hs⟩
  obtain ⟨h1x, h1y⟩ := hint_φ φ₁ (hsub _); obtain ⟨h2x, h2y⟩ := hint_φ φ₂ (hsub _)
  rw [← integral_const_mul, ← integral_add h1x (h2x.const_mul Complex.I)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  rw [← integral_const_mul, ← integral_add (h1y x) ((h2y x).const_mul Complex.I),
    ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [φ₁, φ₂, TestFunction.postcompCLM_apply, Function.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply]
  rw [show K x y * ((Φc y).re : ℂ) * (ψ x : ℂ) +
      Complex.I * (K x y * ((Φc y).im : ℂ) * (ψ x : ℂ)) =
    K x y * (((Φc y).re : ℂ) + ((Φc y).im : ℂ) * Complex.I) * (ψ x : ℂ) by ring, Complex.re_add_im]

private lemma tendsto_kernel_pairing_of_approx {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) {f : Lp ℂ 2 (volume : Measure V)} {s : Set V}
    (hs : IsCompact s) (hf : ∀ᵐ y, y ∉ s → f y = 0) {d : ℝ} (hd : 0 < d)
    (ψ : 𝓓((⊤ : Opens V), ℝ))
    (hK_int : Integrable (fun x : V ↦ (∫ y : V, K x y * f y) * (ψ x : ℂ)) volume)
    (hdist_Kχ : ∀ x ∈ tsupport (ψ : V → ℝ), ∀ y ∈ cthickening d s, d ≤ dist x y)
    {Φc : ℕ → 𝓓((⊤ : Opens V), ℂ)} (hΦc_supp : ∀ k, tsupport (Φc k : V → ℂ) ⊆ cthickening d s)
    (hu_tend : Tendsto (fun k ↦ TestFunction.ambientToLp (p := 2) (volume : Measure V) (Φc k))
      atTop (𝓝 f)) :
    Tendsto (fun k ↦ ∫ x : V, (∫ y : V, K x y * Φc k y) * (ψ x : ℂ)) atTop
      (𝓝 (∫ x : V, (∫ y : V, K x y * f y) * (ψ x : ℂ))) := by
  set Kχ : Set V := cthickening d s
  set M : ℝ := (C₀ : ℝ) * d ^ (-(Module.finrank ℝ V : ℝ))
  let u : ℕ → Lp ℂ 2 (volume : Measure V) := fun k ↦
    TestFunction.ambientToLp (p := 2) (volume : Measure V) (Φc k)
  have hL1_tend : Tendsto (fun k ↦ ∫ y : V, ‖(u k - f : Lp ℂ 2 volume) y‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦
      l1_norm_le_sqrt_vol_mul_l2 hs.cthickening (by
        filter_upwards [Lp.coeFn_sub (u k) f,
          TestFunction.coeFn_ambientToLp (p := 2) (ν := (volume : Measure V)) (Φc k), hf]
          with y h1 h2 hfy hyK
        rw [h1, Pi.sub_apply, h2, image_eq_zero_of_notMem_tsupport fun hm ↦ hyK (hΦc_supp k hm),
          hfy fun hys ↦ hyK (self_subset_cthickening _ hys), sub_self]))
      (by simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hu_tend).const_mul (Real.sqrt (volume Kχ).toReal))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa only [mul_zero] using hL1_tend.const_mul (M * ∫ x : V, ‖ψ x‖))
  have hΦc_int : Integrable (fun y : V ↦ Φc k y) volume :=
    (Φc k).continuous.integrable_of_hasCompactSupport (Φc k).hasCompactSupport
  have hf_int : Integrable (s.indicator (f : V → ℂ)) volume :=
    (integrable_indicator_iff hs.measurableSet).mpr
      (((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact hs)
  have hf_ae : (f : V → ℂ) =ᵐ[volume] s.indicator (f : V → ℂ) :=
    hf.mono fun y hy ↦ by by_cases hys : y ∈ s <;> simp [hys, hy]
  obtain ⟨hKΦ_p, hKΦ_y⟩ := integrable_kernel_slice_and_prod hK hd hdist_Kχ
    (integrable_ofReal_testFunction ψ) hΦc_int
    (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    (fun y hy ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hΦc_supp k hm))
  obtain ⟨_, hKf_y⟩ := integrable_kernel_slice_and_prod hK hd hdist_Kχ
    (integrable_ofReal_testFunction ψ) hf_int
    (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    (fun y hy ↦ indicator_of_notMem (fun hys ↦ hy (self_subset_cthickening _ hys)) _)
  rw [← integral_sub (hKΦ_p.integral_prod_left.congr
    (.of_forall fun x ↦ by dsimp only; exact integral_mul_const _ _)) hK_int]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hdiff_ae : (fun y : V ↦ ‖Φc k y - s.indicator (f : V → ℂ) y‖) =ᵐ[volume]
      fun y : V ↦ ‖(u k - f : Lp ℂ 2 volume) y‖ := by
    filter_upwards [Lp.coeFn_sub (u k) f,
      TestFunction.coeFn_ambientToLp (p := 2) (ν := (volume : Measure V)) (Φc k), hf_ae]
      with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    ((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm.const_mul
      (M * ∫ y : V, ‖(u k - f : Lp ℂ 2 volume) y‖)) (.of_forall fun x ↦ ?_)).trans_eq
    (by rw [integral_const_mul]; ring)
  dsimp only
  rw [show ∫ y : V, K x y * f y = ∫ y : V, K x y * s.indicator (f : V → ℂ) y from
      integral_congr_ae (hf_ae.mono fun y hy ↦ by simp only [hy]),
    ← integral_mul_const, ← integral_mul_const, ← integral_sub (hKΦ_y x) (hKf_y x)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_congr_ae hdiff_ae]
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    ((hΦc_int.sub hf_int).norm.const_mul (M * ‖ψ x‖)) (.of_forall fun y ↦ ?_)).trans_eq
    (by rw [integral_const_mul]; simp only [Pi.sub_apply]; ring)
  dsimp only
  by_cases hx : x ∈ tsupport (ψ : V → ℝ)
  · by_cases hy : y ∈ Kχ
    · rw [show K x y * Φc k y * (ψ x : ℂ) - K x y * s.indicator (f : V → ℂ) y * (ψ x : ℂ) =
        K x y * (Φc k y - s.indicator (f : V → ℂ) y) * (ψ x : ℂ) by ring,
        norm_mul, norm_mul, Complex.norm_real]
      calc ‖K x y‖ * ‖Φc k y - s.indicator (f : V → ℂ) y‖ * ‖ψ x‖
          ≤ M * ‖Φc k y - s.indicator (f : V → ℂ) y‖ * ‖ψ x‖ := by
            gcongr; exact isStandardCZKernel_norm_le_of_dist_ge hK hd (hdist_Kχ x hx y hy)
        _ = M * ‖ψ x‖ * ‖Φc k y - s.indicator (f : V → ℂ) y‖ := by ring
    · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hΦc_supp k hm),
        indicator_of_notMem (fun hys ↦ hy (self_subset_cthickening _ hys)) _]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma hasCZKernelRep_of_distributional_offDiagonal
    {S : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsStandardCZKernel K C₀ C δ)
    (hoff : ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      Disjoint (tsupport (φ : V → ℝ)) (tsupport (ψ : V → ℝ)) →
      ∫ x : V, S (testFunctionToLpComplex φ) x * (ψ x : ℂ) =
        ∫ x : V, ∫ y : V, K x y * (φ y : ℂ) * (ψ x : ℂ)) :
    HasCZKernelRep (S.restrictScalars ℝ) (fun x y ↦ K x y • ContinuousLinearMap.id ℝ ℂ) := by
  intro f s hs hf
  have hloc : LocallyIntegrableOn (fun x : V ↦ S f x - ∫ y : V, K x y * f y) sᶜ volume :=
    (((Lp.memLp (S f)).locallyIntegrable (by norm_num)).locallyIntegrableOn sᶜ).sub
      (locallyIntegrableOn_kernel_integral hK f hs hf)
  have hae := hs.isClosed.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    fun g hg hgc hgs ↦ ?_
  · filter_upwards [hae] with x hx hxs
    simpa only [ContinuousLinearMap.coe_restrictScalars', smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, sub_eq_zero] using hx hxs
  let ψ : 𝓓((⊤ : Opens V), ℝ) := ⟨g, hg.of_le (by exact_mod_cast le_top), hgc, subset_univ _⟩
  have hK_int : Integrable (fun x : V ↦ g x • ∫ y : V, K x y * f y) volume :=
    TestFunction.integrable_smul (Ω := ⟨sᶜ, hs.isClosed.isOpen_compl⟩) (n := (⊤ : ℕ∞))
      ⟨g, hg.of_le (by exact_mod_cast le_top), hgc, hgs⟩
      (locallyIntegrableOn_kernel_integral hK f hs hf)
  simp_rw [smul_sub]
  rw [integral_sub (((Lp.memLp (S f)).locallyIntegrable
    (by norm_num)).integrable_smul_left_of_hasCompactSupport hg.continuous hgc) hK_int, sub_eq_zero]
  have hsmul_eq : ∀ u : V → ℂ, (fun x : V ↦ g x • u x) = fun x : V ↦ u x * (ψ x : ℂ) :=
    fun u ↦ funext fun x ↦ by simp only [Complex.real_smul, mul_comm]; rfl
  rw [hsmul_eq (S f), hsmul_eq (fun x ↦ ∫ y, K x y * f y)]
  obtain ⟨d, hd, hdist⟩ := exists_pos_dist_le_of_disjoint_isCompact hgc.isCompact hs
    (Set.disjoint_left.mpr fun x hxW hxs ↦ hgs hxW hxs)
  obtain ⟨χ, hχ_diff, hχ_range, hχ_supp, hχ_one⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (isOpen_thickening : IsOpen (thickening (d / 2) s)) hs.isClosed
    (self_subset_thickening (half_pos hd) s)
  have htsupp_χ : tsupport χ ⊆ cthickening (d / 2) s := by
    rw [tsupport, hχ_supp]; exact closure_thickening_subset_cthickening (d / 2) s
  have hdist_Kχ : ∀ x ∈ tsupport (ψ : V → ℝ), ∀ y ∈ cthickening (d / 2) s, d / 2 ≤ dist x y :=
    fun x hx y hy ↦ by
      by_cases hs_ne : s.Nonempty
      · obtain ⟨z, hz, hzy⟩ := hs.exists_infDist_eq_dist hs_ne y
        have hle : dist y z ≤ d / 2 := by
          rw [← hzy]
          exact ENNReal.toReal_le_of_le_ofReal (half_pos hd).le (mem_cthickening_iff.mp hy)
        linarith [hdist x hx z hz, dist_triangle x y z]
      · rw [Set.not_nonempty_iff_eq_empty] at hs_ne; simp [hs_ne] at hy
  choose Φ hΦ using fun k : ℕ ↦ exists_testFunction_approx_L2 f (ε := (k + 1 : ℝ)⁻¹) (by positivity)
  let Φc : ℕ → 𝓓((⊤ : Opens V), ℂ) := fun k ↦
    TestFunction.smulLeftCLM (hχ_diff.of_le (by exact_mod_cast le_top)) (Φ k)
  let u : ℕ → Lp ℂ 2 (volume : Measure V) := fun k ↦
    TestFunction.ambientToLp (p := 2) (volume : Measure V) (Φc k)
  have hΦc_supp : ∀ k, tsupport (Φc k : V → ℂ) ⊆ cthickening (d / 2) s := fun k ↦
    (TestFunction.tsupport_smulLeftCLM_subset _ _).trans (inter_subset_left.trans htsupp_χ)
  have hu_tend : Tendsto u atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have hle : ‖u k - f‖ ≤ ‖TestFunction.ambientToLp (p := 2) (volume : Measure V) (Φ k) - f‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [Lp.coeFn_sub (u k) f,
        TestFunction.coeFn_ambientToLp (p := 2) (ν := (volume : Measure V)) (Φc k),
        Lp.coeFn_sub (TestFunction.ambientToLp (p := 2) (volume : Measure V) (Φ k)) f,
        TestFunction.coeFn_ambientToLp (p := 2) (ν := (volume : Measure V)) (Φ k), hf]
        with x h1 h2 h3 h4 hfx
      rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply, h4]
      simp only [Φc, TestFunction.smulLeftCLM_apply]
      have hχf : χ x • f x = f x := by
        by_cases hxs : x ∈ s
        · rw [(hχ_one x).mp hxs, one_smul]
        · rw [hfx hxs, smul_zero]
      conv_lhs => rw [← hχf, ← smul_sub, norm_smul]
      have hr := hχ_range (mem_range_self x)
      exact mul_le_of_le_one_left (norm_nonneg _)
        (show ‖χ x‖ ≤ 1 by rw [Real.norm_of_nonneg hr.1]; exact hr.2)
    simpa only [one_div] using hle.trans (hΦ k)
  have hLHS : Tendsto (fun k ↦ ∫ x : V, S (u k) x * (ψ x : ℂ)) atTop
      (𝓝 (∫ x : V, S f x * (ψ x : ℂ))) := by
    simp_rw [← inner_testFunctionToLpComplex]
    exact (continuous_inner.comp (continuous_const.prodMk S.continuous)).continuousAt.tendsto.comp
      hu_tend
  exact tendsto_nhds_unique
    (hLHS.congr fun k ↦ pairing_complexTestFunction_of_offDiagonal hK hoff (half_pos hd) ψ
      hdist_Kχ (Φc k) (hΦc_supp k))
    (tendsto_kernel_pairing_of_approx hK hs hf (half_pos hd) ψ
      (by simpa only [hsmul_eq] using hK_int) hdist_Kχ hΦc_supp hu_tend)

/-- **Under standard Lean axioms, bridge to Calderón–Zygmund operators**: any bounded
complex-linear operator
`T₂ : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume` whose distributional pairing on real test functions agrees
with an operator `T` associated off the diagonal with a standard Calderón–Zygmund kernel `K` is a
Calderón–Zygmund operator with kernel `(x, y) ↦ K x y • id_ℂ`. -/
theorem isCalderonZygmundOperator_of_distributional_pairing
    {T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}
    {T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)}
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) (hrep : HasOffDiagonalKernelRep T K)
    (hpair : ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      ∫ x : V, T₂ (testFunctionToLpComplex φ) x * (ψ x : ℂ) = T φ ψ) :
    IsCalderonZygmundOperator (T₂.restrictScalars ℝ)
      (fun x y ↦ K x y • ContinuousLinearMap.id ℝ ℂ) := by
  have hrepT := hasCZKernelRep_of_distributional_offDiagonal (S := T₂) hK fun φ ψ hdisj ↦
    (hpair φ ψ).trans (hrep φ ψ hdisj)
  have hadj_T : ContinuousLinearMap.adjoint (T₂.restrictScalars ℝ) =
      (ContinuousLinearMap.adjoint T₂).restrictScalars ℝ := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    have hre : ∀ a b : Lp ℂ 2 (volume : Measure V), inner ℝ a b = Complex.re (inner ℂ a b) :=
      fun a b ↦ by
        rw [L2.inner_def, L2.inner_def]
        exact Complex.reCLM.integral_comp_comm (L2.integrable_inner a b)
    rw [ContinuousLinearMap.adjoint_inner_left, hre, hre, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.adjoint_inner_left]
  have hadj_K : (fun x y : V ↦ ContinuousLinearMap.adjoint (K y x • ContinuousLinearMap.id ℝ ℂ)) =
      fun x y : V ↦ starRingEnd ℂ (K y x) • ContinuousLinearMap.id ℝ ℂ := by
    ext x y z; refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Complex.inner,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hK_star : IsStandardCZKernel (fun x y : V ↦ starRingEnd ℂ (K y x)) C₀ C δ := by
    rcases hK.swap with ⟨hfin, hm, hδ, hsize, hs₂, hs₁⟩
    exact ⟨hfin, Complex.conjCLE.continuous.comp_stronglyMeasurable hm, hδ,
      fun x y hxy ↦ by simpa only [Complex.norm_conj] using hsize x y hxy,
      fun x y y' h ↦ by simpa only [← map_sub, Complex.norm_conj] using hs₂ x y y' h,
      fun x x' y h ↦ by simpa only [← map_sub, Complex.norm_conj] using hs₁ x x' y h⟩
  have hoff_adj : ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      Disjoint (tsupport (φ : V → ℝ)) (tsupport (ψ : V → ℝ)) →
      ∫ x : V, (ContinuousLinearMap.adjoint T₂) (testFunctionToLpComplex φ) x * (ψ x : ℂ) =
        ∫ x : V, ∫ y : V, starRingEnd ℂ (K y x) * (φ y : ℂ) * (ψ x : ℂ) := by
    intro φ ψ hdisj
    rw [← inner_testFunctionToLpComplex, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, inner_testFunctionToLpComplex, hpair ψ φ, hrep ψ φ hdisj.symm]
    obtain ⟨d, hd, hdist⟩ := exists_pos_dist_le_of_disjoint_isCompact
      φ.hasCompactSupport.isCompact ψ.hasCompactSupport.isCompact hdisj
    obtain ⟨hp, hs⟩ := integrable_kernel_slice_and_prod hK hd hdist
      (integrable_ofReal_testFunction φ) (integrable_ofReal_testFunction ψ)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
      (fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy])
    have hconj : starRingEnd ℂ (∫ x : V, ∫ y : V, K x y * (ψ y : ℂ) * (φ x : ℂ)) =
        ∫ x : V, ∫ y : V, starRingEnd ℂ (K x y) * (φ x : ℂ) * (ψ y : ℂ) := by
      change (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) _ = _
      rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hp.integral_prod_left]
      refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
      rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hs x)]
      exact integral_congr_ae (.of_forall fun y ↦ by
        simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
          Complex.conj_ofReal]; ring)
    rw [hconj]
    refine integral_integral_swap ((Complex.conjCLE.toContinuousLinearMap.integrable_comp hp).congr
      (.of_forall fun ⟨x, y⟩ ↦ by
        simp only [Function.uncurry_apply_pair, ContinuousLinearEquiv.coe_coe,
          Complex.conjCLE_apply, map_mul, Complex.conj_ofReal]; ring))
  exact ⟨⟨C₀, C, δ, hK.smul_id⟩, hrepT, by
    rw [hadj_T, hadj_K]; exact hasCZKernelRep_of_distributional_offDiagonal hK_star hoff_adj⟩

end CZBridge

/-! ### 3. David–Journé $T(1)$ Theorem and Calderón–Zygmund Corollaries -/

section DavidJourneTheorem

/-- **David–Journé $T(1)$ Theorem** (David–Journé 1984, Ann. of Math. 120, 371–397):
let `V` be a nontrivial finite-dimensional real inner product space, and let
`T : 𝓓(⊤, ℝ) →L[ℝ] 𝓓'(⊤, ℂ)` be a continuous linear operator associated off the diagonal with a
standard Calderón–Zygmund kernel `K : V → V → ℂ`. If `T` satisfies the Weak Boundedness Property
and both `T(1) ∈ BMO(V)` and `T^t(1) ∈ BMO(V)`, then `T` extends to a bounded `ℂ`-linear
operator `T₂ : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume` agreeing with `T` in the distributional pairing
on real test functions. -/
theorem david_journe_T1_exists_L2_extension
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ))
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ)
    (hrep : HasOffDiagonalKernelRep T K)
    (hwbp : HasWeakBoundednessProperty T)
    (hT1 : HasT1InBMO T K)
    (hT1t : HasTransposeT1InBMO T K) :
    ∃ T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V),
      ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        ∫ x : V, T₂ (testFunctionToLpComplex φ) x * (ψ x : ℂ) = T φ ψ := by
  obtain ⟨T₀, K₀, C₀', C', δ', P, _, hδ'_half, hK₀, hrep₀, hwbp₀, hT0_1, hT0_1t, hsplit⟩ :=
    david_journe_reduce_to_zero_T1 T hK hrep hwbp hT1 hT1t
  obtain ⟨T₀_L2, hT₀_L2⟩ :=
    david_journe_zero_T1_exists_L2_extension T₀ hK₀ hδ'_half hrep₀ hwbp₀ hT0_1 hT0_1t
  refine ⟨T₀_L2 + P, fun φ ψ ↦ ?_⟩
  rw [← inner_testFunctionToLpComplex, add_apply, inner_add_right,
    inner_testFunctionToLpComplex, inner_testFunctionToLpComplex, hT₀_L2 φ ψ, hsplit φ ψ]

end DavidJourneTheorem

section DavidJourneCorollaries

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
  (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ))
  {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
  (hK : IsStandardCZKernel K C₀ C δ) (hrep : HasOffDiagonalKernelRep T K)
  (hwbp : HasWeakBoundednessProperty T)

include hK hrep hwbp

section FullHypotheses

variable (hT1 : HasT1InBMO T K) (hT1t : HasTransposeT1InBMO T K)
include hT1 hT1t

/-- The $L^2$ extension from the David–Journé $T(1)$ Theorem is a Calderón–Zygmund operator. -/
theorem david_journe_T1_exists_calderonZygmundOperator :
    ∃ T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V),
      (∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        ∫ x : V, T₂ (testFunctionToLpComplex φ) x * (ψ x : ℂ) = T φ ψ) ∧
      IsCalderonZygmundOperator (T₂.restrictScalars ℝ)
        (fun x y ↦ K x y • ContinuousLinearMap.id ℝ ℂ) :=
  let ⟨T₂, hpair⟩ := david_journe_T1_exists_L2_extension T hK hrep hwbp hT1 hT1t
  ⟨T₂, hpair, isCalderonZygmundOperator_of_distributional_pairing hK hrep hpair⟩

/-- Weak-type $(1, 1)$ boundedness of the $L^2$ extension from the David–Journé $T(1)$ Theorem. -/
theorem david_journe_T1_weakType_one_one :
    ∃ (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) (A : ℝ≥0),
      (∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        ∫ x : V, T₂ (testFunctionToLpComplex φ) x * (ψ x : ℂ) = T φ ψ) ∧
      ∀ (f : Lp ℂ 2 (volume : Measure V)) (t : ℝ≥0∞),
        t * volume {x | t < ‖T₂ f x‖ₑ} ≤ A * ∫⁻ x, ‖f x‖ₑ :=
  let ⟨T₂, hpair, hCZ⟩ := david_journe_T1_exists_calderonZygmundOperator T hK hrep hwbp hT1 hT1t
  let ⟨A, hA⟩ := hCZ.exists_weakType_one_one; ⟨T₂, A, hpair, hA⟩

/-- Strong-type $(p, p)$ boundedness and continuous $L^p$ extension (`1 < p < ∞`). -/
theorem david_journe_T1_strongType_Lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V))
      (M : ℝ≥0) (S : Lp ℂ p (volume : Measure V) →L[ℝ] Lp ℂ p (volume : Measure V)),
      (∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        ∫ x : V, T₂ (testFunctionToLpComplex φ) x * (ψ x : ℂ) = T φ ψ) ∧
      ‖S‖ ≤ M ∧
      (∀ f : Lp ℂ 2 (volume : Measure V), eLpNorm (T₂ f) p volume ≤ M * eLpNorm f p volume) ∧
      ∀ (f : Lp ℂ 2 (volume : Measure V)) (hf : MemLp f p volume),
        (S (hf.toLp f) : V → ℂ) =ᵐ[volume] T₂ f := by
  obtain ⟨T₂, hpair, hCZ⟩ := david_journe_T1_exists_calderonZygmundOperator T hK hrep hwbp hT1 hT1t
  obtain ⟨M₁, hM₁⟩ := hCZ.exists_eLpNorm_le hp hp_top
  obtain ⟨M₂, S, hS_norm, hS_eq⟩ := hCZ.exists_strongTypeExtension hp hp_top
  refine ⟨T₂, max M₁ M₂, S, hpair, hS_norm.trans (by exact_mod_cast le_max_right M₁ M₂),
    fun f ↦ (hM₁ f).trans (mul_le_mul_left (by exact_mod_cast le_max_left M₁ M₂) _), hS_eq⟩

/-- $L^\infty \to \mathrm{BMO}$ boundedness of the $L^2$ extension from David–Journé. -/
theorem david_journe_T1_bmo :
    ∃ (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) (M : ℝ≥0),
      (∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        ∫ x : V, T₂ (testFunctionToLpComplex φ) x * (ψ x : ℂ) = T φ ψ) ∧
      ∀ f : Lp ℂ 2 (volume : Measure V),
        TauCeti.bmoSeminorm (T₂ f) volume ≤ M * eLpNorm f ∞ volume :=
  let ⟨T₂, hpair, hCZ⟩ := david_journe_T1_exists_calderonZygmundOperator T hK hrep hwbp hT1 hT1t
  let ⟨M, hM⟩ := hCZ.exists_bmoSeminorm_le; ⟨T₂, M, hpair, hM⟩

/-- Weighted $A_p$ boundedness (`1 < p < ∞`) combining David–Journé with Hytönen's $A_2$ theorem. -/
theorem david_journe_T1_weighted_Ap {p : ℝ} (hp : 1 < p) :
    ∃ (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) (N : ℝ≥0 → ℝ≥0),
      (∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        ∫ x : V, T₂ (testFunctionToLpComplex φ) x * (ψ x : ℂ) = T φ ψ) ∧
      Monotone N ∧
      ∀ (w : V → ℝ≥0∞) (κ : ℝ≥0), IsMuckenhouptWeight (volume : Measure V) p w →
        muckenhouptConst (volume : Measure V) p w ≤ κ →
        ∀ f : Lp ℂ 2 (volume : Measure V),
          (∫⁻ x, ‖T₂ f x‖ₑ ^ p * w x) ^ (1 / p) ≤
            (N κ : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ p * w x) ^ (1 / p) :=
  let ⟨T₂, hpair, hCZ⟩ := david_journe_T1_exists_calderonZygmundOperator T hK hrep hwbp hT1 hT1t
  let ⟨N, hN_mono, hN⟩ := hCZ.exists_weighted_Lp_bound hp; ⟨T₂, N, hpair, hN_mono, hN⟩

end FullHypotheses

/-- **Antisymmetric David–Journé $T(1)$ Theorem**: `T^t(1) ∈ BMO` follows from `T(1) ∈ BMO`. -/
theorem david_journe_T1_antisymmetric (hT1 : HasT1InBMO T K)
    (hT_anti : ∀ φ ψ, T φ ψ = -T ψ φ) (hK_anti : ∀ x y, K y x = -K x y) :
    ∃ T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V),
      (∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        ∫ x : V, T₂ (testFunctionToLpComplex φ) x * (ψ x : ℂ) = T φ ψ) ∧
      IsCalderonZygmundOperator (T₂.restrictScalars ℝ)
        (fun x y ↦ K x y • ContinuousLinearMap.id ℝ ℂ) :=
  david_journe_T1_exists_calderonZygmundOperator T hK hrep hwbp hT1
    (hT1.hasTransposeT1InBMO_of_antisymm hT_anti hK_anti)

/-- **Reduced David–Journé $T(1)$ Theorem** ($T(1) = 0$ and $T^t(1) = 0$). -/
theorem david_journe_T1_reduced
    (hT1_zero : ∀ (ψ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R → ∫ x : V, ψ x = 0 →
      tsupport (ψ : V → ℝ) ⊆ Metric.ball x₀ R → (∀ x ∈ Metric.ball x₀ (2 * R), η x = 1) →
      T η ψ + ∫ x : V, ∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ) = 0)
    (hT1t_zero : ∀ (φ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R → ∫ x : V, φ x = 0 →
      tsupport (φ : V → ℝ) ⊆ Metric.ball x₀ R → (∀ x ∈ Metric.ball x₀ (2 * R), η x = 1) →
      T φ η + ∫ x : V, ∫ y : V, (K y x - K y x₀) * (1 - (η y : ℂ)) * (φ x : ℂ) = 0) :
    ∃ T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V),
      (∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        ∫ x : V, T₂ (testFunctionToLpComplex φ) x * (ψ x : ℂ) = T φ ψ) ∧
      IsCalderonZygmundOperator (T₂.restrictScalars ℝ)
        (fun x y ↦ K x y • ContinuousLinearMap.id ℝ ℂ) :=
  david_journe_T1_exists_calderonZygmundOperator T hK hrep hwbp
    ⟨0, TauCeti.memBMO_zero, fun ψ η x₀ R hR hm hs hη ↦ by
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using
        (hT1_zero ψ η x₀ R hR hm hs hη).symm⟩
    ⟨0, TauCeti.memBMO_zero, fun φ η x₀ R hR hm hs hη ↦ by
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using
        (hT1t_zero φ η x₀ R hR hm hs hη).symm⟩

end DavidJourneCorollaries

/-! ### 4. standard Lean axioms Necessary Direction and Base-Case Witnesses -/

section BaseCaseWitnesses

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Base-Case (under standard Lean axioms) Witness 1 (Zero operator)**: satisfies all $T(1)$
hypotheses and extends
to `0` on `L²(V; ℂ)`. -/
theorem david_journe_zero_witness :
    IsStandardCZKernel (0 : V → V → ℂ) 0 0 1 ∧
      HasOffDiagonalKernelRep (0 : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) 0 ∧
      HasWeakBoundednessProperty (0 : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) ∧
      HasT1InBMO (0 : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) 0 ∧
      HasTransposeT1InBMO (0 : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) 0 ∧
      ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        ∫ x : V, (0 : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V))
          (testFunctionToLpComplex φ) x * (ψ x : ℂ) =
          (0 : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) φ ψ :=
  ⟨isStandardCZKernel_zero 0 0 one_pos, hasOffDiagonalKernelRep_zero,
    hasWeakBoundednessProperty_zero, hasT1InBMO_zero, hasTransposeT1InBMO_zero, fun _ ψ ↦ by
      rw [zero_apply, zero_apply, zero_apply, ← inner_testFunctionToLpComplex, inner_zero_right]⟩

/-- Distributional scalar multiplication `T_c φ ψ = ∫ x, c * (φ x : ℂ) * (ψ x : ℂ)`. -/
@[expose] noncomputable def mulConstDistOp (c : ℂ) :
    𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ) :=
  lpToDistribution.comp (((c • ContinuousLinearMap.id ℂ
    (Lp ℂ 2 (volume : Measure V))).restrictScalars ℝ).comp testFunctionToLpComplex)

/-- Definitional unfolding of `MeasureTheory.mulConstDistOp`. -/
theorem mulConstDistOp_def (c : ℂ) :
    (mulConstDistOp c : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) =
      lpToDistribution.comp (((c • ContinuousLinearMap.id ℂ
        (Lp ℂ 2 (volume : Measure V))).restrictScalars ℝ).comp testFunctionToLpComplex) := rfl

@[simp, grind =]
theorem mulConstDistOp_apply (c : ℂ) (φ ψ : 𝓓((⊤ : Opens V), ℝ)) :
    mulConstDistOp c φ ψ = ∫ x : V, c * (φ x : ℂ) * (ψ x : ℂ) := by
  rw [mulConstDistOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    lpToDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (testFunctionToLpComplex φ),
    coeFn_testFunctionToLpComplex φ] with x hx1 hx2
  simp only [ContinuousLinearMap.coe_restrictScalars', smul_apply, ContinuousLinearMap.id_apply,
    hx1, Pi.smul_apply, smul_eq_mul, hx2]

/-- **Base-Case (under standard Lean axioms) Witness 2**: `mulConstDistOp c` has off-diagonal kernel
`0`. -/
theorem hasOffDiagonalKernelRep_mulConstDistOp (c : ℂ) :
    HasOffDiagonalKernelRep (mulConstDistOp (V := V) c) 0 := fun φ ψ hdisj ↦ by
  rw [mulConstDistOp_apply]
  simp [show ∀ x : V, c * (φ x : ℂ) * (ψ x : ℂ) = 0 from fun x ↦ by
    by_cases hx : x ∈ tsupport (φ : V → ℝ)
    · simp [image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp hdisj hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]]

/-- **Base-Case (under standard Lean axioms) Witness 2**: `mulConstDistOp c` extends directly to `c
  •
id`. -/
theorem exists_L2_extension_mulConstDistOp (c : ℂ) :
    ∃ T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V),
      ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        ∫ x : V, T₂ (testFunctionToLpComplex φ) x * (ψ x : ℂ) = mulConstDistOp c φ ψ :=
  ⟨c • ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure V)), fun φ ψ ↦ by
    rw [mulConstDistOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      lpToDistribution_apply]; rfl⟩

/-- **Base-Case (under standard Lean axioms) Witness 2**: `mulConstDistOp c` satisfies WBP. -/
theorem hasWeakBoundednessProperty_mulConstDistOp (c : ℂ) :
    HasWeakBoundednessProperty (mulConstDistOp (V := V) c) :=
  let ⟨T₂, hpair⟩ := exists_L2_extension_mulConstDistOp (V := V) c
  hasWeakBoundednessProperty_of_L2_bounded T₂ hpair

/-- **Base-Case (under standard Lean axioms) Witness 2**: `mulConstDistOp c` satisfies `T(1) ∈ BMO`.
-/
theorem hasT1InBMO_mulConstDistOp (c : ℂ) : HasT1InBMO (mulConstDistOp (V := V) c) 0 := by
  refine ⟨fun _ ↦ c, TauCeti.memBMO_const c, fun ψ η x₀ R hR _ hsupp hη ↦ ?_⟩
  simp only [Pi.zero_apply, sub_self, zero_mul, integral_zero, add_zero, mulConstDistOp_apply]
  exact integral_congr_ae (.of_forall fun x ↦ by
    by_cases hx : x ∈ tsupport (ψ : V → ℝ)
    · simp [hη x (Metric.ball_subset_ball (by linarith) (hsupp hx))]
    · simp [image_eq_zero_of_notMem_tsupport hx])

/-- **Base-Case (under standard Lean axioms) Witness 2**: `mulConstDistOp c` satisfies `T^t(1) ∈
BMO`. -/
theorem hasTransposeT1InBMO_mulConstDistOp (c : ℂ) :
    HasTransposeT1InBMO (mulConstDistOp (V := V) c) 0 := by
  rcases hasT1InBMO_mulConstDistOp (V := V) c with ⟨b, hb, hpair⟩
  refine ⟨b, hb, fun φ η x₀ R hR hm hs hη ↦ ?_⟩
  rw [hpair φ η x₀ R hR hm hs hη]; simp only [mulConstDistOp_apply, Pi.zero_apply, sub_self,
    zero_mul, integral_zero, add_zero]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

end BaseCaseWitnesses

section HilbertWitness

/-- Distributional operator induced by the canonical Hilbert transform on `ℝ`. -/
@[expose] noncomputable def hilbertDistOp : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓'((⊤ : Opens ℝ), ℂ) :=
  lpToDistribution.comp ((hilbertTransform.restrictScalars ℝ).comp testFunctionToLpComplex)

/-- Definitional unfolding of `MeasureTheory.hilbertDistOp`. -/
theorem hilbertDistOp_def : hilbertDistOp =
    lpToDistribution.comp ((hilbertTransform.restrictScalars ℝ).comp testFunctionToLpComplex) :=
  rfl

@[simp, grind =]
theorem hilbertDistOp_apply (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    hilbertDistOp φ ψ = ∫ x : ℝ, hilbertTransform (testFunctionToLpComplex φ) x * (ψ x : ℂ) :=
  lpToDistribution_apply (hilbertTransform (testFunctionToLpComplex φ)) ψ

/-- The complex-valued Hilbert kernel `(x, y) ↦ ((π * (x - y))⁻¹ : ℂ)` is a standard kernel. -/
theorem isStandardCZKernel_hilbertKernel :
    IsStandardCZKernel (fun x y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℂ))
      (TauCeti.rieszConst ℝ * ‖(1 : ℝ)‖).toNNReal
      (TauCeti.rieszConst ℝ * ((Module.finrank ℝ ℝ + 2) * 4 ^ (Module.finrank ℝ ℝ + 1)) *
        ‖(1 : ℝ)‖).toNNReal 1 := by
  rcases isStandardCZKernel_rieszKernel (V := ℝ) (1 : ℝ) with ⟨hfin, hm, hδ, hsize, hs₂, hs₁⟩
  rw [show (fun x y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℂ)) =
      fun x y : ℝ ↦ ((TauCeti.rieszKernel (1 : ℝ) (x - y) : ℝ) : ℂ) by
    ext x y; simp [rieszKernel_real_one]]
  exact ⟨hfin, Complex.continuous_ofReal.comp_stronglyMeasurable hm, hδ,
    fun x y hxy ↦ by simpa only [Complex.norm_real] using hsize x y hxy,
    fun x y y' h ↦ by simpa only [← Complex.ofReal_sub, Complex.norm_real] using hs₂ x y y' h,
    fun x x' y h ↦ by simpa only [← Complex.ofReal_sub, Complex.norm_real] using hs₁ x x' y h⟩

/-- **Base-Case (under standard Lean axioms) Witness 3**: `hilbertDistOp` has off-diagonal Hilbert
kernel. -/
theorem hasOffDiagonalKernelRep_hilbertDistOp :
    HasOffDiagonalKernelRep hilbertDistOp (fun x y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℂ)) := by
  intro φ ψ hdisj; rw [hilbertDistOp_apply]
  have hvan : ∀ᵐ y : ℝ, y ∉ tsupport (φ : ℝ → ℝ) → testFunctionToLpComplex φ y = 0 :=
    (coeFn_testFunctionToLpComplex φ).mono fun y hy hyns ↦ by
      dsimp only at hy; rw [hy, image_eq_zero_of_notMem_tsupport hyns, Complex.ofReal_zero]
  refine integral_congr_ae ?_
  filter_upwards [ae_hilbertTransform_eq_integral (testFunctionToLpComplex φ)
    φ.hasCompactSupport.isCompact hvan] with x hx
  by_cases hxφ : x ∈ tsupport (φ : ℝ → ℝ)
  · simp [image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp hdisj hxφ)]
  · rw [hx hxφ, ← integral_mul_const]
    exact integral_congr_ae ((coeFn_testFunctionToLpComplex φ).mono fun y hy ↦ by
      simp only [hy, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sub])

/-- **Base-Case (under standard Lean axioms) Witness 3**: `hilbertDistOp` satisfies the Weak
Boundedness Property. -/
theorem hasWeakBoundednessProperty_hilbertDistOp : HasWeakBoundednessProperty hilbertDistOp :=
  hasWeakBoundednessProperty_of_L2_bounded hilbertTransform fun φ ψ ↦ (hilbertDistOp_apply φ ψ).symm

/-- **Base-Case (under standard Lean axioms) Witness 3**: `hilbertDistOp` is antisymmetric on real
test functions. -/
theorem hilbertDistOp_antisymm (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    hilbertDistOp φ ψ = -hilbertDistOp ψ φ := by
  have hFT_real : ∀ η : 𝓓((⊤ : Opens ℝ), ℝ),
      ∀ᵐ ξ : ℝ, 𝓕 (testFunctionToLpComplex η) (-ξ) =
        starRingEnd ℂ (𝓕 (testFunctionToLpComplex η) ξ) := fun η ↦ by
    have hη_L2 : MemLp (fun x : ℝ ↦ (η x : ℂ)) 2 volume :=
      (Complex.continuous_ofReal.comp η.continuous).memLp_of_hasCompactSupport
        (η.hasCompactSupport.comp_left Complex.ofReal_zero)
    have hae := (integrable_ofReal_testFunction η).coeFn_fourier_toLp hη_L2
    have hae_neg :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp hae
    rw [show testFunctionToLpComplex η = hη_L2.toLp (fun x : ℝ ↦ (η x : ℂ)) from
      Lp.ext ((coeFn_testFunctionToLpComplex η).trans hη_L2.coeFn_toLp.symm)]
    filter_upwards [hae, hae_neg] with ξ hξ hξneg
    dsimp only [Function.comp_apply] at hξneg
    rw [hξ, hξneg, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    change _ = (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ)
      (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • (η v : ℂ))
    rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm]
    · refine integral_congr_ae (.of_forall fun v ↦ ?_)
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, map_mul,
        ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
      congr 2; push_cast; ring
    · exact Integrable.mono' (integrable_ofReal_testFunction η).norm (by fun_prop)
        (.of_forall fun v ↦ by rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hinner_eq : ∀ a b : 𝓓((⊤ : Opens ℝ), ℝ), hilbertDistOp a b = ∫ ξ : ℝ,
      TauCeti.rieszSymbol (1 : ℝ) ξ * 𝓕 (testFunctionToLpComplex a) ξ *
        starRingEnd ℂ (𝓕 (testFunctionToLpComplex b) ξ) := fun a b ↦ by
    rw [hilbertDistOp_apply, ← inner_testFunctionToLpComplex,
      ← Lp.inner_fourier_eq (testFunctionToLpComplex b)
        (hilbertTransform (testFunctionToLpComplex a)),
      hilbertTransform_def, TauCeti.fourier_rieszTransform, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ))
        (𝓕 (testFunctionToLpComplex a)), TauCeti.coeFn_rieszSymbolLp (1 : ℝ)] with ξ h1 h2
    rw [RCLike.inner_apply, h1, Pi.smul_apply', h2, smul_eq_mul]
  have hneg_comp : ∀ F : ℝ → ℂ, ∫ ξ : ℝ, F (-ξ) = ∫ ξ : ℝ, F ξ := fun F ↦ by
    simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] using
      Measure.integral_comp_mul_left F (-1 : ℝ)
  rw [hinner_eq φ ψ, hinner_eq ψ φ, ← hneg_comp (fun ξ : ℝ ↦ TauCeti.rieszSymbol (1 : ℝ) ξ *
    𝓕 (testFunctionToLpComplex φ) ξ * starRingEnd ℂ (𝓕 (testFunctionToLpComplex ψ) ξ)),
    ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hFT_real φ, hFT_real ψ] with ξ hφξ hψξ
  have hodd : TauCeti.rieszSymbol (1 : ℝ) (-ξ) = -TauCeti.rieszSymbol (1 : ℝ) ξ := by
    simp only [TauCeti.rieszSymbol_apply, inner_neg_left, norm_neg, neg_div, Complex.ofReal_neg]
    ring
  rw [hodd, hφξ, hψξ, starRingEnd_self_apply]; ring

end HilbertWitness

/-! ### 5. Sharpness Counterexamples (under standard Lean axioms) -/

section SharpnessCounterexamples

/-- First-derivative operator `derivDistOp φ ψ = ∫ x, (deriv φ x : ℂ) * (ψ x : ℂ)`. -/
@[expose] noncomputable def derivDistOp : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓'((⊤ : Opens ℝ), ℂ) :=
  lpToDistribution.comp (testFunctionToLpComplex.comp (TestFunction.lineDerivCLM ℝ (1 : ℝ)))

/-- Definitional unfolding of `MeasureTheory.derivDistOp`. -/
theorem derivDistOp_def : derivDistOp =
    lpToDistribution.comp (testFunctionToLpComplex.comp (TestFunction.lineDerivCLM ℝ (1 : ℝ))) :=
  rfl

@[simp, grind =]
theorem derivDistOp_apply (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    derivDistOp φ ψ = ∫ x : ℝ, ((deriv (φ : ℝ → ℝ) x : ℝ) : ℂ) * (ψ x : ℂ) := by
  rw [derivDistOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    lpToDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_testFunctionToLpComplex (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ)] with x hx
  rw [hx, show (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ : ℝ → ℝ) x = deriv (φ : ℝ → ℝ) x from
    TestFunction.lineDerivOp_one_apply_eq_deriv φ x]

/-- **Sharpness Counterexample 1**: `derivDistOp` has off-diagonal kernel `0`. -/
theorem hasOffDiagonalKernelRep_derivDistOp :
    HasOffDiagonalKernelRep derivDistOp 0 := fun φ ψ hdisj ↦ by
  rw [derivDistOp_apply]
  simp [show ∀ x : ℝ, ((deriv (φ : ℝ → ℝ) x : ℝ) : ℂ) * (ψ x : ℂ) = 0 from fun x ↦ by
    by_cases hx : x ∈ tsupport (φ : ℝ → ℝ)
    · simp [image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp hdisj hx)]
    · simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (tsupport_deriv_subset hm))]]

/-- **Sharpness Counterexample 1**: `derivDistOp` satisfies `T(1) = 0 ∈ BMO(ℝ)`. -/
theorem hasT1InBMO_derivDistOp : HasT1InBMO derivDistOp 0 := by
  refine ⟨0, TauCeti.memBMO_zero, fun ψ η x₀ R hR _ hsupp hη ↦ ?_⟩
  simp only [Pi.zero_apply, zero_mul, integral_zero, sub_self, add_zero, derivDistOp_apply]
  symm; refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_); dsimp only
  by_cases hx : x ∈ tsupport (ψ : ℝ → ℝ)
  · have hev : (η : ℝ → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) (hsupp hx))) hη
    rw [hev.deriv_eq, deriv_const]; simp
  · rw [image_eq_zero_of_notMem_tsupport hx]; simp

/-- **Sharpness Counterexample 1**: `derivDistOp` satisfies `T^t(1) = 0 ∈ BMO(ℝ)`. -/
theorem hasTransposeT1InBMO_derivDistOp : HasTransposeT1InBMO derivDistOp 0 := by
  refine ⟨0, TauCeti.memBMO_zero, fun φ η x₀ R hR _ hsupp hη ↦ ?_⟩
  simp only [Pi.zero_apply, zero_mul, integral_zero, sub_self, add_zero, derivDistOp_apply]
  rw [show (fun x : ℝ ↦ ((deriv (φ : ℝ → ℝ) x : ℝ) : ℂ) * (η x : ℂ)) =
        fun x : ℝ ↦ Complex.ofRealCLM (deriv (φ : ℝ → ℝ) x) from funext fun x ↦ by
      by_cases hx : x ∈ tsupport (φ : ℝ → ℝ)
      · simp [hη x (Metric.ball_subset_ball (by linarith) (hsupp hx))]
      · simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (tsupport_deriv_subset hm))],
    Complex.ofRealCLM.integral_comp_comm ((φ.contDiff.continuous_deriv
      (by simp)).integrable_of_hasCompactSupport φ.hasCompactSupport.deriv),
    show ∫ x : ℝ, deriv (φ : ℝ → ℝ) x = 0 from (integral_congr_ae (.of_forall fun x ↦ by
      rw [← TestFunction.lineDerivOp_one_apply_eq_deriv φ x, TestFunction.lineDerivOp_apply])).trans
      (TestFunction.integral_lineDeriv_eq_zero (μ := (volume : Measure ℝ)) φ (1 : ℝ)), map_zero]

private lemma exists_unitBump_deriv_sq_pos :
    ∃ φ₀ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport (φ₀ : ℝ → ℝ) ⊆ Metric.closedBall 0 1 ∧
      0 < ∫ x : ℝ, (deriv (φ₀ : ℝ → ℝ) x) ^ 2 ∧ 0 < ∫ x : ℝ, (φ₀ x) ^ 2 := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ₀ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨β, β.contDiff, β.hasCompactSupport, subset_univ _⟩
  have h1 : φ₀ 0 = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have h2 : φ₀ 2 = 0 := β.zero_of_le_dist (by norm_num)
  obtain ⟨x₁, hx₁⟩ : ∃ x : ℝ, deriv (φ₀ : ℝ → ℝ) x ≠ 0 := by
    by_contra hall; push Not at hall
    have := is_const_of_deriv_eq_zero (φ₀.contDiff.differentiable (by simp)) hall 0 2; linarith
  have hcont : Continuous (deriv (φ₀ : ℝ → ℝ)) := φ₀.contDiff.continuous_deriv (by simp)
  exact ⟨φ₀, by change tsupport (β : ℝ → ℝ) ⊆ _; rw [β.tsupport_eq],
    integral_pos_of_integrable_nonneg_ne_zero (x := x₁) (hcont.pow 2)
      ((hcont.pow 2).integrable_of_hasCompactSupport
        (φ₀.hasCompactSupport.deriv.comp_left (zero_pow two_ne_zero)))
      (fun _ ↦ sq_nonneg _) (pow_ne_zero 2 hx₁),
    integral_pos_of_integrable_nonneg_ne_zero (x := 0) (φ₀.continuous.pow 2)
      ((φ₀.continuous.pow 2).integrable_of_hasCompactSupport
        (φ₀.hasCompactSupport.comp_left (zero_pow two_ne_zero)))
      (fun _ ↦ sq_nonneg _) (by simp [h1])⟩

/-- **Sharpness Counterexample 1 (under standard Lean axioms)**: `derivDistOp` fails the Weak
Boundedness Property. -/
theorem not_hasWeakBoundednessProperty_derivDistOp : ¬ HasWeakBoundednessProperty derivDistOp := by
  rintro ⟨_, C, N, hCN⟩
  obtain ⟨φ₀, hφ₀_supp, hA, _⟩ := exists_unitBump_deriv_sq_pos
  set A : ℝ := ∫ x : ℝ, (deriv (φ₀ : ℝ → ℝ) x) ^ 2
  let ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) φ₀
  have hψ₀_eq : ∀ x, ψ₀ x = deriv (φ₀ : ℝ → ℝ) x := TestFunction.lineDerivOp_one_apply_eq_deriv φ₀
  have hbound : ∀ k : ℕ, ∃ m : ℝ, 0 ≤ m ∧ ∀ x : ℝ, ‖iteratedFDeriv ℝ k (φ₀ : ℝ → ℝ) x‖ ≤ m ∧
      ‖iteratedFDeriv ℝ k (ψ₀ : ℝ → ℝ) x‖ ≤ m := fun k ↦ by
    have h1 : ∀ η : 𝓓((⊤ : Opens ℝ), ℝ), ∃ m, ∀ x, ‖iteratedFDeriv ℝ k (η : ℝ → ℝ) x‖ ≤ m :=
      fun η ↦ by
        obtain ⟨m, hm⟩ := (η.hasCompactSupport.iteratedFDeriv k).norm.exists_bound_of_continuous
          (η.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
        exact ⟨m, fun x ↦ by have h := hm x; rwa [Real.norm_of_nonneg (norm_nonneg _)] at h⟩
    obtain ⟨m₁, hm₁⟩ := h1 φ₀; obtain ⟨m₂, hm₂⟩ := h1 ψ₀
    exact ⟨max 0 (max m₁ m₂), le_max_left _ _, fun x ↦
      ⟨(hm₁ x).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hm₂ x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  choose mk hmk_nn hmk using hbound
  let M : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), mk k
  have hM_pos : 0 < M := by
    linarith [Finset.sum_nonneg (s := Finset.range (N + 1)) fun k _ ↦ hmk_nn k]
  have hle_M : ∀ k ≤ N, mk k ≤ M := fun k hk ↦ by
    have hmem := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    linarith [Finset.single_le_sum (fun j _ ↦ hmk_nn j) hmem]
  let r : ℝ := (M⁻¹ ^ 2 * A) / (2 * ((C : ℝ) + 1)); have hr : 0 < r := by positivity
  have hmaps : MapsTo (fun x : ℝ ↦ r • x) ((⊤ : Opens ℝ) : Set ℝ) ((⊤ : Opens ℝ) : Set ℝ) :=
    fun _ _ ↦ trivial
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) := M⁻¹ • TauCeti.dilateTestFunction hr.ne' hmaps φ₀
  let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := M⁻¹ • TauCeti.dilateTestFunction hr.ne' hmaps ψ₀
  have hsupp_dil : ∀ η : 𝓓((⊤ : Opens ℝ), ℝ), tsupport (η : ℝ → ℝ) ⊆ Metric.closedBall 0 1 →
      tsupport ((M⁻¹ • TauCeti.dilateTestFunction hr.ne' hmaps η :
        𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) ⊆ Metric.closedBall 0 r := fun η hη x hx ↦ by
    have hx' := tsupport_smul_subset_right (fun _ ↦ M⁻¹) _ hx
    rw [show (TauCeti.dilateTestFunction hr.ne' hmaps η : ℝ → ℝ) =
        (η : ℝ → ℝ) ∘ Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne') from
      funext fun y ↦ by simp [TauCeti.dilateTestFunction_apply], tsupport_comp_eq_preimage] at hx'
    have h1 : ‖r⁻¹ • x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hη hx')
    rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_le_iff₀ hr, mul_one] at h1
    exact mem_closedBall_zero_iff.mpr h1
  have hderiv_dil : ∀ η : 𝓓((⊤ : Opens ℝ), ℝ),
      (∀ k ≤ N, ∀ x : ℝ, ‖iteratedFDeriv ℝ k (η : ℝ → ℝ) x‖ ≤ M) →
      ∀ k ≤ N, ∀ x : ℝ, ‖iteratedFDeriv ℝ k ((M⁻¹ • TauCeti.dilateTestFunction hr.ne' hmaps η :
        𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) x‖ ≤ r ^ (-(k : ℝ)) := fun η hη k hk x ↦ by
    let g : ℝ →L[ℝ] ℝ := r⁻¹ • ContinuousLinearMap.id ℝ ℝ
    rw [show ((M⁻¹ • TauCeti.dilateTestFunction hr.ne' hmaps η :
          𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) = M⁻¹ • ((η : ℝ → ℝ) ∘ g) from
        funext fun y ↦ by simp [g, TauCeti.dilateTestFunction_apply],
      iteratedFDeriv_const_smul_apply
        ((η.contDiff.comp g.contDiff).contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    have hg_norm : ‖g‖ ≤ r⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) ContinuousLinearMap.norm_id_le
    calc M⁻¹ * ‖iteratedFDeriv ℝ k ((η : ℝ → ℝ) ∘ g) x‖
        ≤ M⁻¹ * (‖iteratedFDeriv ℝ k (η : ℝ → ℝ) (g x)‖ * ‖g‖ ^ k) :=
          mul_le_mul_of_nonneg_left (g.norm_iteratedFDeriv_comp_right_le η.contDiff x
            (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))) (by positivity)
      _ ≤ M⁻¹ * (M * (r⁻¹) ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hη k hk (g x))
            (pow_le_pow_left₀ (norm_nonneg g) hg_norm k) (by positivity) hM_pos.le) (by positivity)
      _ = r ^ (-(k : ℝ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul, Real.rpow_neg hr.le,
            Real.rpow_natCast, inv_pow]
  have hwbp_le := hCN 0 r hr φ ψ (hsupp_dil φ₀ hφ₀_supp)
    (hsupp_dil ψ₀ ((TestFunction.tsupport_lineDerivOp_subset φ₀ 1).trans hφ₀_supp))
    (hderiv_dil φ₀ (fun k hk x ↦ (hmk k x).1.trans (hle_M k hk)))
    (hderiv_dil ψ₀ (fun k hk x ↦ (hmk k x).2.trans (hle_M k hk)))
  rw [Module.finrank_self, pow_one] at hwbp_le
  have hderiv_φ : ∀ x : ℝ, deriv (φ : ℝ → ℝ) x = M⁻¹ * r⁻¹ * ψ₀ (r⁻¹ * x) := fun x ↦ by
    change deriv (fun y ↦ M⁻¹ * (TauCeti.dilateTestFunction hr.ne' hmaps φ₀ : ℝ → ℝ) y) x = _
    rw [deriv_const_mul _
      ((TauCeti.dilateTestFunction hr.ne' hmaps φ₀).contDiff.differentiable (by simp) x)]
    have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      (TauCeti.fderiv_dilateTestFunction hr.ne' hmaps φ₀ x)
    simp only [fderiv_apply_one_eq_deriv, smul_apply, smul_eq_mul] at h; rw [h, hψ₀_eq]; ring
  have hval : derivDistOp φ ψ = ((M⁻¹ ^ 2 * A : ℝ) : ℂ) := by
    rw [derivDistOp_apply, show (fun x : ℝ ↦ ((deriv (φ : ℝ → ℝ) x : ℝ) : ℂ) * (ψ x : ℂ)) =
        fun x : ℝ ↦ Complex.ofRealCLM (M⁻¹ ^ 2 * r⁻¹ * (ψ₀ (r⁻¹ * x)) ^ 2) from funext fun x ↦ by
      rw [hderiv_φ x, show ψ x = M⁻¹ * ψ₀ (r⁻¹ * x) by simp [ψ, TauCeti.dilateTestFunction_apply],
        Complex.ofRealCLM_apply]; push_cast; ring]
    have hint : Integrable (fun x : ℝ ↦ M⁻¹ ^ 2 * r⁻¹ * (ψ₀ (r⁻¹ * x)) ^ 2) volume :=
      (((ψ₀.continuous.comp (continuous_const.mul continuous_id)).pow 2
        ).integrable_of_hasCompactSupport ((ψ₀.hasCompactSupport.comp_homeomorph
        (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))).comp_left
        (zero_pow two_ne_zero))).const_mul _
    rw [Complex.ofRealCLM.integral_comp_comm hint, integral_const_mul,
      Measure.integral_comp_mul_left (fun y : ℝ ↦ (ψ₀ y) ^ 2) r⁻¹, inv_inv, abs_of_pos hr]
    simp only [smul_eq_mul, hψ₀_eq]
    change (((M⁻¹ ^ 2 * r⁻¹ * (r * A) : ℝ) : ℂ)) = _; congr 1; field_simp [hr.ne']
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hwbp_le
  have hlt : (C : ℝ) * r < M⁻¹ ^ 2 * A := by
    dsimp [r]
    calc (C : ℝ) * ((M⁻¹ ^ 2 * A) / (2 * ((C : ℝ) + 1)))
        = (C : ℝ) / (2 * ((C : ℝ) + 1)) * (M⁻¹ ^ 2 * A) := by ring
      _ < 1 * (M⁻¹ ^ 2 * A) := mul_lt_mul_of_pos_right
          ((div_lt_one (by positivity)).mpr (by linarith [C.coe_nonneg])) (by positivity)
      _ = M⁻¹ ^ 2 * A := one_mul _
  linarith

/-- **Sharpness Counterexample 1 (WBP necessity — failure of $L^2$ extension)**: although
`derivDistOp` has standard off-diagonal kernel `0` and satisfies `T(1) = T^t(1) = 0 ∈ BMO`, it
admits NO bounded `L²(ℝ; ℂ)` extension. -/
theorem not_exists_L2_extension_derivDistOp :
    ¬ ∃ T₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ φ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
        ∫ x : ℝ, T₂ (testFunctionToLpComplex φ) x * (ψ x : ℂ) = derivDistOp φ ψ :=
  fun ⟨T₂, hpair⟩ ↦ not_hasWeakBoundednessProperty_derivDistOp
    (hasWeakBoundednessProperty_of_L2_bounded T₂ hpair)

/-- Coordinate multiplication `mulCoordDistOp φ ψ = ∫ x, (x : ℂ) * (φ x : ℂ) * (ψ x : ℂ)`. -/
@[expose] noncomputable def mulCoordDistOp : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓'((⊤ : Opens ℝ), ℂ) :=
  lpToDistribution.comp (testFunctionToLpComplex.comp
    (TestFunction.smulLeftCLM (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ x))))

/-- Definitional unfolding of `MeasureTheory.mulCoordDistOp`. -/
theorem mulCoordDistOp_def :
    mulCoordDistOp = lpToDistribution.comp (testFunctionToLpComplex.comp
      (TestFunction.smulLeftCLM (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ x)))) := rfl

@[simp, grind =]
theorem mulCoordDistOp_apply (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    mulCoordDistOp φ ψ = ∫ x : ℝ, (x : ℂ) * (φ x : ℂ) * (ψ x : ℂ) := by
  rw [mulCoordDistOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    lpToDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_testFunctionToLpComplex
    (TestFunction.smulLeftCLM (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ x)) φ)] with x hx
  simp only [hx, TestFunction.smulLeftCLM_apply, id_eq, smul_eq_mul, Complex.ofReal_mul]

/-- **Sharpness Counterexample 2**: `mulCoordDistOp` has off-diagonal kernel `0`. -/
theorem hasOffDiagonalKernelRep_mulCoordDistOp :
    HasOffDiagonalKernelRep mulCoordDistOp 0 := fun φ ψ hdisj ↦ by
  rw [mulCoordDistOp_apply]
  simp [show ∀ x : ℝ, (x : ℂ) * (φ x : ℂ) * (ψ x : ℂ) = 0 from fun x ↦ by
    by_cases hx : x ∈ tsupport (φ : ℝ → ℝ)
    · simp [image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp hdisj hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]]

/-- **Sharpness Counterexample 2 (under standard Lean axioms)**: `x ↦ (x : ℂ)` does not belong to
`BMO(ℝ)`. -/
theorem not_memBMO_id_real : ¬ TauCeti.MemBMO (fun x : ℝ ↦ (x : ℂ)) (volume : Measure ℝ) := by
  intro hbmo; have hlt := hbmo.bmoSeminorm_lt_top
  set M : ℝ := (TauCeti.bmoSeminorm (fun x : ℝ ↦ (x : ℂ)) (volume : Measure ℝ)).toReal
  let R : ℝ := 8 * (M + 1); have hR : 0 < R := by positivity
  have havg : ⨍ z in Metric.ball (0 : ℝ) R, (z : ℂ) ∂volume = 0 := by
    rw [setAverage_eq, Real.ball_eq_Ioo, zero_sub, zero_add]
    have hreal : ∫ z in Set.Ioo (-R) R, z = 0 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -R ≤ R), integral_id]; ring
    have hint : ∫ z in Set.Ioo (-R) R, (z : ℂ) = 0 := by
      change ∫ z in Set.Ioo (-R) R, Complex.ofRealCLM z = 0
      rw [Complex.ofRealCLM.integral_comp_comm (φ := fun z : ℝ ↦ z)
        (continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self),
        hreal, map_zero]
    rw [hint, smul_zero]
  have hle := TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm
    (fun x : ℝ ↦ (x : ℂ)) (volume : Measure ℝ) 0 R
  rw [havg] at hle
  have hosc : ENNReal.ofReal (R / 8) ≤ ⨍⁻ y in Metric.ball (0 : ℝ) R, ‖(y : ℂ) - 0‖ₑ ∂volume := by
    rw [setLAverage_eq, show (volume : Measure ℝ) (Metric.ball (0 : ℝ) R) = ENNReal.ofReal (2 * R)
      by rw [Real.ball_eq_Ioo, Real.volume_Ioo]; congr 1; ring]
    have hlow : ENNReal.ofReal (R / 2) * ENNReal.ofReal (R / 2) ≤
        ∫⁻ y in Metric.ball (0 : ℝ) R, ‖(y : ℂ) - 0‖ₑ :=
      calc ENNReal.ofReal (R / 2) * ENNReal.ofReal (R / 2)
          = ∫⁻ _ in Set.Ioo (R / 2) R, ENNReal.ofReal (R / 2) := by
            rw [setLIntegral_const, Real.volume_Ioo, show R - R / 2 = R / 2 by ring]
        _ ≤ ∫⁻ y in Set.Ioo (R / 2) R, ‖(y : ℂ) - 0‖ₑ :=
            setLIntegral_mono' measurableSet_Ioo fun y hy ↦ by
              rw [sub_zero, ← ofReal_norm, Complex.norm_real,
                Real.norm_of_nonneg (by linarith [hy.1])]
              exact ENNReal.ofReal_le_ofReal hy.1.le
        _ ≤ ∫⁻ y in Metric.ball (0 : ℝ) R, ‖(y : ℂ) - 0‖ₑ := lintegral_mono_set (by
            rw [Real.ball_eq_Ioo, zero_sub, zero_add]
            exact Set.Ioo_subset_Ioo (by linarith) le_rfl)
    refine (?_ : ENNReal.ofReal (R / 8) ≤
      ENNReal.ofReal (R / 2) * ENNReal.ofReal (R / 2) / ENNReal.ofReal (2 * R)).trans
      (ENNReal.div_le_div_right hlow _)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; ring))
  have hfin := ENNReal.toReal_mono hlt.ne (hosc.trans hle)
  rw [ENNReal.toReal_ofReal (by positivity)] at hfin; dsimp [R, M] at hfin; linarith

/-- **Sharpness Counterexample 2 (under standard Lean axioms)**: `mulCoordDistOp` does NOT satisfy
`T(1) ∈ BMO(ℝ)`. -/
theorem not_hasT1InBMO_mulCoordDistOp : ¬ HasT1InBMO mulCoordDistOp 0 := by
  rintro ⟨b, hb, hpair⟩
  have hInt_b : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun x : ℝ ↦ b x * (f x : ℂ)) volume := fun f hfc hfs ↦ by
    simpa only [Complex.real_smul, mul_comm] using
      hb.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hfc hfs
  have hInt_id : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun x : ℝ ↦ (x : ℂ) * (f x : ℂ)) volume := fun f hfc hfs ↦
    (Complex.continuous_ofReal.mul
      (Complex.continuous_ofReal.comp hfc)).integrable_of_hasCompactSupport
      ((hfs.comp_left Complex.ofReal_zero).mul_left)
  have hint_sub : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun x : ℝ ↦ (b x - (x : ℂ)) * (f x : ℂ)) volume := fun f hfc hfs ↦
    ((hInt_b f hfc hfs).sub (hInt_id f hfc hfs)).congr
      (.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  have hzero_mean : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ), ∫ x : ℝ, ψ x = 0 →
      ∫ x : ℝ, (b x - (x : ℂ)) * (ψ x : ℂ) = 0 := fun ψ hψ_mean ↦ by
    obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℝ)
    let R : ℝ := max R₀ 1; have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hsupp : tsupport (ψ : ℝ → ℝ) ⊆ Metric.ball (0 : ℝ) R :=
      hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
    let β : ContDiffBump (0 : ℝ) := ⟨2 * R, 3 * R, by positivity, by linarith⟩
    let η : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨β, β.contDiff, β.hasCompactSupport, subset_univ _⟩
    have hη : ∀ x ∈ Metric.ball (0 : ℝ) (2 * R), η x = 1 := fun x hx ↦
      β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    have h1 := hpair ψ η 0 R hR hψ_mean hsupp hη
    simp only [Pi.zero_apply, sub_self, zero_mul, integral_zero, add_zero,
      mulCoordDistOp_apply] at h1
    rw [show ∫ x : ℝ, (x : ℂ) * (η x : ℂ) * (ψ x : ℂ) = ∫ x : ℝ, (x : ℂ) * (ψ x : ℂ) from
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; by_cases hx : x ∈ tsupport (ψ : ℝ → ℝ)
        · rw [hη x (Metric.ball_subset_ball (by linarith) (hsupp hx))]; simp
        · simp [image_eq_zero_of_notMem_tsupport hx])] at h1
    simp_rw [sub_mul]
    rw [integral_sub (hInt_b ψ ψ.continuous ψ.hasCompactSupport)
      (hInt_id ψ ψ.continuous ψ.hasCompactSupport), h1, sub_self]
  let β₁ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ρ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    ⟨β₁.normed volume, β₁.contDiff_normed, β₁.hasCompactSupport_normed, subset_univ _⟩
  set c : ℂ := ∫ y : ℝ, (b y - (y : ℂ)) * (ρ y : ℂ)
  have hae : ∀ᵐ x : ℝ, b x - (x : ℂ) - c = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hb.locallyIntegrable.sub Complex.continuous_ofReal.locallyIntegrable).sub
        (locallyIntegrable_const c)) fun g hg hgc ↦ ?_
    let gD : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨g, hg.of_le (by exact_mod_cast le_top), hgc, subset_univ _⟩
    let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := gD - (∫ y : ℝ, g y) • ρ
    have hg_int : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hgc
    have h0 := hzero_mean ψ (by
      change ∫ x : ℝ, (g x - (∫ y : ℝ, g y) * β₁.normed volume x) = 0
      rw [integral_sub hg_int ((β₁.continuous_normed.integrable_of_hasCompactSupport
        β₁.hasCompactSupport_normed).const_mul _),
        integral_const_mul, β₁.integral_normed, mul_one, sub_self])
    have hint1 := hint_sub g hg.continuous hgc
    rw [show (fun x : ℝ ↦ (b x - (x : ℂ)) * (ψ x : ℂ)) = fun x : ℝ ↦ (b x - (x : ℂ)) * (g x : ℂ) -
        ((∫ y : ℝ, g y : ℝ) : ℂ) * ((b x - (x : ℂ)) * (ρ x : ℂ)) from funext fun x ↦ by
      change (b x - (x : ℂ)) * (((g x - (∫ y : ℝ, g y) * ρ x : ℝ) : ℂ)) = _; push_cast; ring,
      integral_sub hint1 ((hint_sub ρ ρ.continuous ρ.hasCompactSupport).const_mul _),
      integral_const_mul] at h0
    have hgc_int : Integrable (fun x : ℝ ↦ (g x : ℂ) * c) volume :=
      ((Complex.continuous_ofReal.comp hg.continuous).integrable_of_hasCompactSupport
        (hgc.comp_left Complex.ofReal_zero)).mul_const c
    rw [show (fun x : ℝ ↦ g x • (b x - (x : ℂ) - c)) =
        fun x : ℝ ↦ (b x - (x : ℂ)) * (g x : ℂ) - (g x : ℂ) * c from
      funext fun x ↦ by rw [Complex.real_smul]; ring,
      integral_sub hint1 hgc_int, integral_mul_const,
      show ∫ x : ℝ, (g x : ℂ) = Complex.ofRealCLM (∫ x : ℝ, g x) from
        Complex.ofRealCLM.integral_comp_comm hg_int]
    simpa only [Complex.ofRealCLM_apply, c, mul_comm] using h0
  exact not_memBMO_id_real ((hb.sub (TauCeti.memBMO_const c)).congr_ae
    (hae.mono fun x hx ↦ by dsimp only [Pi.sub_apply]; linear_combination hx))

/-- **Sharpness Counterexample 2 ($T(1) \in \mathrm{BMO}$ and $L^2$ failure)**: `mulCoordDistOp`
has standard off-diagonal kernel `0` yet admits NO bounded `L²(ℝ; ℂ)` extension. -/
theorem not_exists_L2_extension_mulCoordDistOp :
    ¬ ∃ T₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ φ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
        ∫ x : ℝ, T₂ (testFunctionToLpComplex φ) x * (ψ x : ℂ) = mulCoordDistOp φ ψ := by
  rintro ⟨T₂, hpair⟩
  obtain ⟨φ₀, hφ₀_supp, _, hB⟩ := exists_unitBump_deriv_sq_pos
  set B : ℝ := ∫ x : ℝ, (φ₀ x) ^ 2; let R : ℝ := ‖T₂‖ + 2
  have hmaps : MapsTo (· + R) ((⊤ : Opens ℝ) : Set ℝ) ((⊤ : Opens ℝ) : Set ℝ) := fun _ _ ↦ trivial
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) := TauCeti.translateTestFunction hmaps φ₀
  have hI_φ : ∫ x : ℝ, (φ x) ^ 2 = B := by
    rw [show (fun x : ℝ ↦ (φ x) ^ 2) = fun x : ℝ ↦ (φ₀ (x - R)) ^ 2 from
      funext fun x ↦ by simp only [φ, TauCeti.translateTestFunction_apply]]
    exact integral_sub_right_eq_self (fun y : ℝ ↦ (φ₀ y) ^ 2) R
  have hsq_supp : HasCompactSupport (fun x : ℝ ↦ (φ x) ^ 2) :=
    φ.hasCompactSupport.comp_left (zero_pow two_ne_zero)
  have hint_x : Integrable (fun x : ℝ ↦ x * (φ x) ^ 2) volume :=
    (continuous_id.mul (φ.continuous.pow 2)).integrable_of_hasCompactSupport hsq_supp.mul_left
  have hlow : (R - 1) * B ≤ ∫ x : ℝ, x * (φ x) ^ 2 := by
    rw [← hI_φ, ← integral_const_mul]
    refine integral_mono (((φ.continuous.pow 2).integrable_of_hasCompactSupport
      hsq_supp).const_mul _) hint_x fun x ↦ ?_
    by_cases hx : x - R ∈ tsupport (φ₀ : ℝ → ℝ)
    · have h1 : |x - R| ≤ 1 := by
        simpa only [mem_closedBall_zero_iff, Real.norm_eq_abs] using hφ₀_supp hx
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp h1).1]) (sq_nonneg _)
    · have h0 : φ x = 0 := by
        rw [TauCeti.translateTestFunction_apply]; exact image_eq_zero_of_notMem_tsupport hx
      simp [h0]
  have hval : mulCoordDistOp φ φ = ((∫ x : ℝ, x * (φ x) ^ 2 : ℝ) : ℂ) := by
    rw [mulCoordDistOp_apply, show (fun x : ℝ ↦ (x : ℂ) * (φ x : ℂ) * (φ x : ℂ)) =
        fun x : ℝ ↦ Complex.ofRealCLM (x * (φ x) ^ 2) from
      funext fun x ↦ by rw [Complex.ofRealCLM_apply]; push_cast; ring,
      Complex.ofRealCLM.integral_comp_comm hint_x]; rfl
  have hcs : (R - 1) * B ≤ ‖T₂‖ * B := by
    have hnn : 0 ≤ ∫ x : ℝ, x * (φ x) ^ 2 :=
      le_trans (mul_nonneg (by dsimp [R]; linarith [norm_nonneg T₂]) hB.le) hlow
    refine hlow.trans ?_
    rw [← show ‖mulCoordDistOp φ φ‖ = ∫ x : ℝ, x * (φ x) ^ 2 by
      rw [hval, Complex.norm_real, Real.norm_of_nonneg hnn],
      ← hpair φ φ, ← inner_testFunctionToLpComplex]
    have hnorm_φ : ‖testFunctionToLpComplex φ‖ ^ 2 = B := by
      rw [norm_testFunctionToLpComplex_sq]; simpa only [Real.norm_eq_abs, sq_abs] using hI_φ
    calc ‖inner ℂ (testFunctionToLpComplex φ) (T₂ (testFunctionToLpComplex φ))‖
        ≤ ‖testFunctionToLpComplex φ‖ * (‖T₂‖ * ‖testFunctionToLpComplex φ‖) :=
          (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (T₂.le_opNorm _) (norm_nonneg _))
      _ = ‖T₂‖ * B := by rw [← hnorm_φ]; ring
  have : R - 1 ≤ ‖T₂‖ := le_of_mul_le_mul_right hcs hB; dsimp [R] at this; linarith

end SharpnessCounterexamples

end MeasureTheory

end
