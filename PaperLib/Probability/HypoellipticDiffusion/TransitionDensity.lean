module

public import PaperLib.Probability.HypoellipticDiffusion.GaussianFourier
public import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckEntropy

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Hypoelliptic Transition Kernel and Evolved Densities

This module constructs the transition density kernel `B.transitionKernel`, the evolved Lebesgue
density `B.evolvedRho`, the evolved Gaussian-reference density `B.evolvedDensity`, and the evolved
probability measure `B.evolvedMeasure` for a hypoelliptic linear-bulk `BoundaryLangevinDiffusion`.
It establishes joint continuity of all `iteratedFDeriv` of `gaussDensity`, proves $C^\infty$
smoothness, strict positivity, unit mass, and differentiation under the integral sign for both
`transitionKernel` and `evolvedRho`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
  PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion Filter Set Finset Topology TauCeti
  TauCeti.Probability
open scoped NNReal ENNReal Matrix BigOperators Matrix.Norms.Elementwise

namespace ProbabilityTheory

/-! ### Section 1: Joint Continuity of Gaussian Derivatives and Flow/Mean/Covariance Helpers -/

section JointContinuityAndFlowHelpers

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Composition of a function continuous on an open set `U` with a measurable map landing a.e. in
`U` is `AEStronglyMeasurable`. -/
lemma aestronglyMeasurable_comp_of_continuousOn
    {α X E : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    {U : Set X} (hU : IsOpen U) (hU_ne : U.Nonempty)
    {g : X → E} (hg : ContinuousOn g U)
    {h : α → X} (hh : Measurable h) (hmem : ∀ᵐ a ∂μ, h a ∈ U) :
    AEStronglyMeasurable (fun a ↦ g (h a)) μ := by
  classical
  obtain ⟨q₀, hq₀⟩ := hU_ne
  let gSub : U → E := fun q ↦ g q.val
  have hgSub : Continuous gSub := hg.domRestrict
  let hSub : α → U := fun a ↦
    ⟨if h a ∈ U then h a else q₀, by split_ifs with ha <;> assumption⟩
  have hhSub : Measurable hSub :=
    Measurable.subtype_mk (Measurable.ite (hU.measurableSet.preimage hh) hh measurable_const)
  have hsm : StronglyMeasurable (fun a ↦ gSub (hSub a)) :=
    hgSub.stronglyMeasurable.comp_measurable hhSub
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [hmem] with a ha
  simp [gSub, hSub, ha]

/-- Elementary bound `(√r)⁻¹ ^ k ≤ 1 + r⁻¹ ^ k` for `r > 0`, avoiding parity splits on inverse
square roots. -/
lemma inv_sqrt_pow_le_one_add_inv_pow {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (Real.sqrt r)⁻¹ ^ k ≤ 1 + r⁻¹ ^ k := by
  rcases le_total 1 r with h1 | h1
  · have hsq : 1 ≤ Real.sqrt r := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    have hinv : (Real.sqrt r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq
    have hpow : (Real.sqrt r)⁻¹ ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (Real.sqrt_nonneg r)) hinv
    linarith [pow_nonneg (inv_nonneg.mpr hr.le) k]
  · have hle : r ≤ Real.sqrt r := by
      have := Real.mul_self_sqrt hr.le
      have hsq_le : r ^ 2 ≤ r := by nlinarith
      calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr.le).symm
        _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hsq_le
    have hinv : (Real.sqrt r)⁻¹ ≤ r⁻¹ := inv_anti₀ hr hle
    have hpow : (Real.sqrt r)⁻¹ ^ k ≤ r⁻¹ ^ k :=
      pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg r)) hinv k
    linarith

omit [DecidableEq ι] in
/-- Polynomial-decay integrability `(1 + y · y)⁻¹ ^ |ι| ∈ L¹(volume)` on `ι → ℝ`. -/
lemma integrable_inv_one_add_dotProduct_pow :
    Integrable (fun y : ι → ℝ ↦ (1 + dotProduct y y)⁻¹ ^ Fintype.card ι) volume := by
  have hprod : Integrable (fun y : ι → ℝ ↦ ∏ i : ι, (1 + (y i) ^ 2)⁻¹) volume := by
    have hvol : (volume : Measure (ι → ℝ)) = Measure.pi (fun _ : ι ↦ (volume : Measure ℝ)) := rfl
    rw [hvol]
    exact Integrable.fintype_prod (fun _ : ι ↦ integrable_inv_one_add_sq)
  have hcont : Continuous (fun y : ι → ℝ ↦ (1 + dotProduct y y)⁻¹ ^ Fintype.card ι) := by
    have hd : Continuous (fun y : ι → ℝ ↦ dotProduct y y) := by
      simp only [dotProduct]; fun_prop
    refine (Continuous.inv₀ (continuous_const.add hd) fun y ↦ ?_).pow _
    have hy : 0 ≤ dotProduct y y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
    change (1 : ℝ) + dotProduct y y ≠ 0
    linarith
  refine hprod.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hy : 0 ≤ dotProduct y y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith)) _)]
  have hterm (i : ι) : (1 + dotProduct y y)⁻¹ ≤ (1 + (y i) ^ 2)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    have h1 : (y i) ^ 2 ≤ dotProduct y y := sq_le_dotProduct_self y i
    linarith
  calc (1 + dotProduct y y)⁻¹ ^ Fintype.card ι
      = ∏ _i : ι, (1 + dotProduct y y)⁻¹ := by simp [Finset.prod_const]
    _ ≤ ∏ i : ι, (1 + (y i) ^ 2)⁻¹ := Finset.prod_le_prod₀
        (fun _ _ ↦ inv_nonneg.mpr (by linarith)) (fun i _ ↦ hterm i)

private lemma contDiff_matrix_det : ContDiff ℝ (⊤ : ℕ∞) (fun C : Matrix ι ι ℝ ↦ C.det) := by
  have hrew : (fun C : Matrix ι ι ℝ ↦ C.det) = fun C ↦
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, C (σ i) i := by
    ext C
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hrew]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  exact (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).comp (contDiff_apply ℝ (fun _ : ι ↦ ι → ℝ) (σ i))

private lemma contDiff_matrix_adjugate :
    ContDiff ℝ (⊤ : ℕ∞) (fun C : Matrix ι ι ℝ ↦ C.adjugate) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  have hrew : (fun C : Matrix ι ι ℝ ↦ C.adjugate i j) =
      fun C ↦ (C.updateRow j (Pi.single i (1 : ℝ))).det :=
    funext fun C ↦ Matrix.adjugate_apply C i j
  rw [hrew]
  refine contDiff_matrix_det.comp (contDiff_pi.mpr fun a ↦ contDiff_pi.mpr fun b ↦ ?_)
  by_cases h : a = j
  · subst h
    have heq : (fun C : Matrix ι ι ℝ ↦ C.updateRow a (Pi.single i (1 : ℝ)) a b) =
        fun _ : Matrix ι ι ℝ ↦ (Pi.single i (1 : ℝ) : ι → ℝ) b :=
      funext fun C ↦ by simp [Matrix.updateRow_self]
    rw [heq]; exact contDiff_const
  · have heq : (fun C : Matrix ι ι ℝ ↦ C.updateRow j (Pi.single i (1 : ℝ)) a b) =
        fun C ↦ C a b := funext fun C ↦ by simp [Matrix.updateRow_ne h]
    rw [heq]
    exact (contDiff_apply ℝ (fun _ : ι ↦ ℝ) b).comp (contDiff_apply ℝ (fun _ : ι ↦ ι → ℝ) a)

/-- Joint `ContinuousOn` of `(m, C, y) ↦ iteratedFDeriv ℝ n (gaussDensity m C) y` on the open set
`{0 < C.det}` for every derivative order `n : ℕ`. -/
theorem continuousOn_iteratedFDeriv_gaussDensity (n : ℕ) :
    ContinuousOn
      (fun q : ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) ↦
        iteratedFDeriv ℝ n (gaussDensity q.1.1 q.1.2) q.2)
      ((Set.univ ×ˢ {C : Matrix ι ι ℝ | 0 < C.det}) ×ˢ Set.univ) := by
  let U : Set (Matrix ι ι ℝ) := {C | 0 < C.det}
  let S : Set (((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ)) := (Set.univ ×ˢ U) ×ˢ Set.univ
  have hU_open : IsOpen U := isOpen_lt continuous_const contDiff_matrix_det.continuous
  have hS_open : IsOpen S := (isOpen_univ.prod hU_open).prod isOpen_univ
  let G : ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) → ℝ :=
    fun q ↦ gaussDensity q.1.1 q.1.2 q.2
  let G' : ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) → ℝ := fun q ↦
    (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Real.sqrt q.1.2.det)⁻¹ *
      Real.exp (-(1 / 2 : ℝ) * dotProduct (q.2 - q.1.1)
        ((q.1.2.det⁻¹ • q.1.2.adjugate).mulVec (q.2 - q.1.1)))
  have hG_eq : EqOn G G' S := fun q hq ↦ by
    have hdet : q.1.2.det ≠ 0 := hq.1.2.ne'
    have hinv : q.1.2⁻¹ = q.1.2.det⁻¹ • q.1.2.adjugate := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp only [G, G', gaussDensity_apply, hinv]
  have hG'_cd : ContDiffOn ℝ (⊤ : ℕ∞) G' S := by
    have hcd_m : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) ↦ q.1.1) S :=
      (contDiff_fst.comp contDiff_fst).contDiffOn
    have hcd_C : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) ↦ q.1.2) S :=
      (contDiff_snd.comp contDiff_fst).contDiffOn
    have hcd_y : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) ↦ q.2) S :=
      contDiff_snd.contDiffOn
    have hcd_det : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) ↦ q.1.2.det) S :=
      contDiff_matrix_det.comp_contDiffOn hcd_C
    have hcd_adj : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) ↦ q.1.2.adjugate) S :=
      contDiff_matrix_adjugate.comp_contDiffOn hcd_C
    have hcd_sqrt_inv : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) ↦ (Real.sqrt q.1.2.det)⁻¹) S :=
      (hcd_det.rpow_const_of_ne (p := -(1 / 2 : ℝ)) fun q hq ↦ hq.1.2.ne').congr fun q hq ↦ by
        rw [Real.rpow_neg hq.1.2.le, ← Real.sqrt_eq_rpow]
    have hcd_inv : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) ↦ q.1.2.det⁻¹ • q.1.2.adjugate) S :=
      (hcd_det.inv fun q hq ↦ hq.1.2.ne').smul hcd_adj
    have hcd_diff : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) ↦ q.2 - q.1.1) S :=
      hcd_y.sub hcd_m
    have hcd_quad : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) ↦
        dotProduct (q.2 - q.1.1) ((q.1.2.det⁻¹ • q.1.2.adjugate).mulVec (q.2 - q.1.1))) S := by
      simp only [dotProduct, Matrix.mulVec]
      refine ContDiffOn.sum fun a _ ↦ ?_
      refine ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) a).comp_contDiffOn hcd_diff).mul
        (ContDiffOn.sum fun b _ ↦ ?_)
      have hent : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) ↦ (q.1.2.det⁻¹ • q.1.2.adjugate) a b) S :=
        ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) b).comp
          (contDiff_apply ℝ (fun _ : ι ↦ ι → ℝ) a)).comp_contDiffOn hcd_inv
      exact hent.mul ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) b).comp_contDiffOn hcd_diff)
    exact (contDiffOn_const.mul hcd_sqrt_inv).mul
      (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hcd_quad))
  have hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G S := hG'_cd.congr hG_eq
  have hG_taylor := hG_cd.ftaylorSeriesWithin hS_open.uniqueDiffOn
  let inrL : (ι → ℝ) →L[ℝ] ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) :=
    ContinuousLinearMap.inr ℝ ((ι → ℝ) × Matrix ι ι ℝ) (ι → ℝ)
  have hident : EqOn
      (fun q : ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) ↦
        iteratedFDeriv ℝ n (gaussDensity q.1.1 q.1.2) q.2)
      (fun q ↦ (ftaylorSeriesWithin ℝ G S q n).compContinuousLinearMap fun _ ↦ inrL) S := by
    intro q hq
    let aff : (ι → ℝ) →ᴬ[ℝ] ((ι → ℝ) × Matrix ι ι ℝ) × (ι → ℝ) :=
      inrL.toContinuousAffineMap + ContinuousAffineMap.const ℝ (ι → ℝ) (q.1, (0 : ι → ℝ))
    have haff_apply (y : ι → ℝ) : aff y = (q.1, y) := by
      ext <;> simp [aff, inrL]
    have haff_lin : aff.contLinear = inrL := by
      simp [aff]
    have hpre : (⇑aff) ⁻¹' S = Set.univ := by
      ext y; simp [S, haff_apply, hq.1.2]
    have hcomp := hasFTaylorSeriesUpToOn_univ_iff.mp (hpre ▸ hG_taylor.comp_continuousAffineMap aff)
    have heq := hcomp.eq_iteratedFDeriv (m := n) (by simp) q.2
    have hfun : (G ∘ ⇑aff) = gaussDensity q.1.1 q.1.2 := funext fun y ↦ by
      simp [G, haff_apply]
    have hiter : iteratedFDeriv ℝ n (G ∘ ⇑aff) q.2 =
        iteratedFDeriv ℝ n (gaussDensity q.1.1 q.1.2) q.2 :=
      congrArg (fun f ↦ iteratedFDeriv ℝ n f q.2) hfun
    have heq1 : iteratedFDeriv ℝ n (gaussDensity q.1.1 q.1.2) q.2 =
        (ftaylorSeriesWithin ℝ G S (aff q.2) n).compContinuousLinearMap fun _ ↦ aff.contLinear :=
      hiter.symm.trans heq.symm
    rw [haff_apply, haff_lin] at heq1
    exact heq1
  have hcont_rhs : ContinuousOn
      (fun q ↦ (ftaylorSeriesWithin ℝ G S q n).compContinuousLinearMap fun _ ↦ inrL) S :=
    (isBoundedLinearMap_continuousMultilinearMap_comp_linear inrL).continuous.comp_continuousOn
      (hG_taylor.cont n (by simp))
  exact hcont_rhs.congr hident

lemma BoundaryLangevinDiffusion.measurable_flowMat [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ≥0) :
    Measurable (fun ω : MultiWienerSpace κ ↦ flowMat B t ω) := by
  refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
  exact (((isStronglyPredictable_flowMat B a b).stronglyAdapted t).mono
    ((multiWienerFiltration κ).le t)).measurable

/-- Duhamel forcing integral $\int_0^t \Psi_s(\omega) b(s) \, ds$ for
`B : BoundaryLangevinDiffusion ι κ`. -/
noncomputable def BoundaryLangevinDiffusion.forcingIntegral [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ≥0) (ω : MultiWienerSpace κ) : ι → ℝ :=
  affineForcingIntegral (invFlowMat B) (fun s ↦ B.vecB (s : ℝ)) t ω

/-- Pointwise evaluation of `BoundaryLangevinDiffusion.forcingIntegral`. -/
@[simp] lemma BoundaryLangevinDiffusion.forcingIntegral_apply [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ≥0) (ω : MultiWienerSpace κ) (a : ι) :
    B.forcingIntegral t ω a =
      ∫ s in Set.Ioc 0 t, ((invFlowMat B s ω).mulVec (B.vecB (s : ℝ))) a ∂nnvolume := by
  rw [BoundaryLangevinDiffusion.forcingIntegral, affineForcingIntegral_apply]

/-- Conditional Gaussian mean $m_t(\omega, x) = \Phi_t(\omega) (x + \int_0^t \Psi_s(\omega) b(s)
\, ds)$ for `B : BoundaryLangevinDiffusion ι κ`. -/
noncomputable def BoundaryLangevinDiffusion.condMean [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ≥0) (ω : MultiWienerSpace κ) (x : ι → ℝ) : ι → ℝ :=
  affineCondMean (flowMat B) (invFlowMat B) (fun s ↦ B.vecB (s : ℝ)) t ω x

/-- Definitional equation for `BoundaryLangevinDiffusion.condMean`. -/
lemma BoundaryLangevinDiffusion.condMean_def [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ≥0) (ω : MultiWienerSpace κ) (x : ι → ℝ) :
    B.condMean t ω x = (flowMat B t ω).mulVec (x + B.forcingIntegral t ω) := by
  rw [BoundaryLangevinDiffusion.condMean, affineCondMean_def]
  rfl

private lemma BoundaryLangevinDiffusion.measurable_vecB
    (B : BoundaryLangevinDiffusion ι κ) (c : ι) :
    Measurable (fun s : ℝ≥0 ↦ B.vecB (s : ℝ) c) := by
  have hcont : Continuous (fun s : ℝ≥0 ↦ B.vecB (s : ℝ) c) := by
    simp only [BoundaryLangevinDiffusion.vecB_def, Pi.smul_apply, smul_eq_mul]
    exact (continuous_const.mul (B.contDiff_τExt.continuous.comp NNReal.continuous_coe)).mul
      continuous_const
  exact hcont.measurable

private lemma BoundaryLangevinDiffusion.local_bound_vecB
    (B : BoundaryLangevinDiffusion ι κ) (T : ℝ≥0) :
    ∃ M : ℝ, ∀ s ≤ T, ∀ c : ι, |B.vecB (s : ℝ) c| ≤ M := by
  obtain ⟨Mτ, hMτ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (B.contDiff_τExt.continuous.continuousOn (s := Set.Icc 0 (T : ℝ)))
  refine ⟨B.scale * max 0 Mτ, fun s hs c ↦ ?_⟩
  simp only [BoundaryLangevinDiffusion.vecB_def, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs
  · rw [mul_one, abs_mul, abs_of_pos B.scale_pos]
    have h1 : |B.τExt (s : ℝ)| ≤ Mτ := by
      simpa only [Real.norm_eq_abs] using hMτ (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
    exact mul_le_mul_of_nonneg_left (h1.trans (le_max_right _ _)) B.scale_pos.le
  · rw [mul_zero, abs_zero]; exact mul_nonneg B.scale_pos.le (le_max_left _ _)

/-- Each coordinate of `B.forcingIntegral` is a locally bounded multi-Brownian Itô process. -/
lemma BoundaryLangevinDiffusion.isBoundedMultiItoProcess_forcingIntegral [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (a : ι) :
    IsBoundedMultiItoProcess (fun t ω ↦ B.forcingIntegral t ω a) (fun _ ↦ 0)
      (fun s ω ↦ ((invFlowMat B s ω).mulVec (B.vecB (s : ℝ))) a) (fun _ _ _ ↦ 0) :=
  isBoundedMultiItoProcess_affineForcingIntegral
    (fun p q ↦ (isBoundedMultiItoProcess_invFlowMat B hA₀ hX p q).isStronglyPredictable_X)
    (fun p q T ↦ (isBoundedMultiItoProcess_invFlowMat B hA₀ hX p q).local_bound_X T)
    B.measurable_vecB B.local_bound_vecB a

/-- Conditional covariance SDE for `covMat B`. -/
lemma BoundaryLangevinDiffusion.isBoundedMultiItoProcess_covMat [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (a b : ι) :
    IsBoundedMultiItoProcess (fun t ω ↦ covMat B t ω a b) (fun _ ↦ 0)
      (fun s ω ↦ (B.matD * covMat B s ω + covMat B s ω * B.matDᵀ + B.matQ +
        ∑ k : κ, B.matN k * covMat B s ω * (B.matN k)ᵀ) a b)
      (fun k s ω ↦ (B.matN k * covMat B s ω + covMat B s ω * (B.matN k)ᵀ) a b) := by
  have hcov_eq : covMat B = affineCondCov (flowMat B) (invFlowMat B) B.matQ := by
    ext t ω p q
    simp only [covMat_def, affineCondCov_def, Matrix.mul_apply, gramianMat_apply,
      malliavinGramian_apply]
  rw [hcov_eq]
  exact isBoundedMultiItoProcess_affineCondCov
    (isBoundedMultiItoProcess_flowMat B hA₀ hX)
    (fun p q ↦ (isBoundedMultiItoProcess_invFlowMat B hA₀ hX p q).isStronglyPredictable_X)
    (fun p q T ↦ (isBoundedMultiItoProcess_invFlowMat B hA₀ hX p q).local_bound_X T)
    ((ae_forall_flowMat_props B hA₀ hX).mono fun ω h s ↦ (h.2.2.2.2.1 s).2) B.matQ a b

/-- Almost-sure initial value and sample-path continuity of `B.condMean`. -/
lemma BoundaryLangevinDiffusion.ae_forall_condMean_zero_cont [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∀ᵐ ω ∂(multiWienerMeasure κ),
      (∀ x : ι → ℝ, B.condMean 0 ω x = x) ∧
      (∀ x : ι → ℝ, Continuous (fun t : ℝ≥0 ↦ B.condMean t ω x)) := by
  have hΦ0_ae : ∀ᵐ ω ∂(multiWienerMeasure κ), flowMat B 0 ω = 1 := by
    have hent (a b : ι) : (fun ω ↦ flowMat B 0 ω a b) =ᵐ[multiWienerMeasure κ]
        fun _ ↦ (1 : Matrix ι ι ℝ) a b :=
      (isBoundedMultiItoProcess_flowMat B hA₀ hX a b).zero_ae_eq
    filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ hent a b] with ω hω
    ext a b; exact hω a b
  exact ae_forall_affineCondMean_zero_cont hΦ0_ae
    ((ae_forall_flowMat_props B hA₀ hX).mono fun ω h ↦ h.1)
    (fun p q ↦ (isBoundedMultiItoProcess_invFlowMat B hA₀ hX p q).isStronglyPredictable_X)
    (fun p q T ↦ (isBoundedMultiItoProcess_invFlowMat B hA₀ hX p q).local_bound_X T)
    B.measurable_vecB B.local_bound_vecB

private lemma BoundaryLangevinDiffusion.charFun_affine_rewrites [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    B.condMean = affineCondMean (flowMat B) (invFlowMat B) (fun s ↦ B.vecB (s : ℝ)) ∧
    covMat B = affineCondCov (flowMat B) (invFlowMat B) B.matQ ∧
    (∀ ξ m C, B.charFunDriftCoeffRe ξ m C =
      affineCharFunDriftCoeffRe B.matD B.matN B.matQ ξ m C) ∧
    (∀ t ξ m C, B.charFunDriftCoeffIm t ξ m C =
      affineCharFunDriftCoeffIm B.matD B.matN (B.vecB t) ξ m C) := by
  refine ⟨?_, ?_, fun ξ m C ↦ ?_, fun t ξ m C ↦ ?_⟩
  · ext t ω x a
    have hF : B.forcingIntegral t ω =
        affineForcingIntegral (invFlowMat B) (fun s ↦ B.vecB (s : ℝ)) t ω :=
      funext fun c ↦ by
        rw [BoundaryLangevinDiffusion.forcingIntegral_apply, affineForcingIntegral_apply]
    rw [BoundaryLangevinDiffusion.condMean_def, affineCondMean_def, hF]
  · ext t ω a b
    simp only [covMat_def, affineCondCov_def, Matrix.mul_apply, gramianMat_apply,
      malliavinGramian_apply]
  · rw [BoundaryLangevinDiffusion.charFunDriftCoeffRe_apply, affineCharFunDriftCoeffRe_apply]
    have hterm (k : κ) : dotProduct ((B.matN k)ᵀ.mulVec ξ) (C.mulVec ((B.matN k)ᵀ.mulVec ξ)) =
        dotProduct ((B.matN k).mulVec ξ) (C.mulVec ((B.matN k).mulVec ξ)) := by
      rw [B.matN_transpose hX k, Matrix.neg_mulVec, neg_dotProduct, Matrix.mulVec_neg,
        dotProduct_neg, neg_neg]
    simp_rw [hterm]
  · rw [BoundaryLangevinDiffusion.charFunDriftCoeffIm_apply, affineCharFunDriftCoeffIm_apply]

/-- Integrated cosine characteristic-function Dynkin identity for `B`. -/
lemma BoundaryLangevinDiffusion.integral_charFunRe_eq [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (ξ x : ι → ℝ) (t : ℝ≥0) :
    (∫ ω, charFunRe ξ (B.condMean t ω x) (covMat B t ω) ∂(multiWienerMeasure κ)) -
        Real.cos (dotProduct ξ x) =
      ∫ s in Set.Ioc 0 t,
        (∫ ω, (charFunRe ξ (B.condMean s ω x) (covMat B s ω) *
            B.charFunDriftCoeffRe ξ (B.condMean s ω x) (covMat B s ω) -
          charFunIm ξ (B.condMean s ω x) (covMat B s ω) *
            B.charFunDriftCoeffIm (s : ℝ) ξ (B.condMean s ω x) (covMat B s ω))
          ∂(multiWienerMeasure κ)) ∂nnvolume := by
  obtain ⟨hcm, hcc, hre, him⟩ := B.charFun_affine_rewrites hX
  simp_rw [hcm, hcc, hre, him]
  exact integral_affineCharFunRe_eq (isBoundedMultiItoProcess_flowMat B hA₀ hX)
    (fun p q ↦ (isBoundedMultiItoProcess_invFlowMat B hA₀ hX p q).isStronglyPredictable_X)
    (fun p q T ↦ (isBoundedMultiItoProcess_invFlowMat B hA₀ hX p q).local_bound_X T)
    ((ae_forall_flowMat_props B hA₀ hX).mono fun ω h s ↦ (h.2.2.2.2.1 s).2)
    B.matQ_transpose B.measurable_vecB B.local_bound_vecB ξ x t

/-- Integrated sine characteristic-function Dynkin identity for `B`. -/
lemma BoundaryLangevinDiffusion.integral_charFunIm_eq [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (ξ x : ι → ℝ) (t : ℝ≥0) :
    (∫ ω, charFunIm ξ (B.condMean t ω x) (covMat B t ω) ∂(multiWienerMeasure κ)) -
        Real.sin (dotProduct ξ x) =
      ∫ s in Set.Ioc 0 t,
        (∫ ω, (charFunIm ξ (B.condMean s ω x) (covMat B s ω) *
            B.charFunDriftCoeffRe ξ (B.condMean s ω x) (covMat B s ω) +
          charFunRe ξ (B.condMean s ω x) (covMat B s ω) *
            B.charFunDriftCoeffIm (s : ℝ) ξ (B.condMean s ω x) (covMat B s ω))
          ∂(multiWienerMeasure κ)) ∂nnvolume := by
  obtain ⟨hcm, hcc, hre, him⟩ := B.charFun_affine_rewrites hX
  simp_rw [hcm, hcc, hre, him]
  exact integral_affineCharFunIm_eq (isBoundedMultiItoProcess_flowMat B hA₀ hX)
    (fun p q ↦ (isBoundedMultiItoProcess_invFlowMat B hA₀ hX p q).isStronglyPredictable_X)
    (fun p q T ↦ (isBoundedMultiItoProcess_invFlowMat B hA₀ hX p q).local_bound_X T)
    ((ae_forall_flowMat_props B hA₀ hX).mono fun ω h s ↦ (h.2.2.2.2.1 s).2)
    B.matQ_transpose B.measurable_vecB B.local_bound_vecB ξ x t

lemma BoundaryLangevinDiffusion.measurable_forcingIntegral [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (t : ℝ≥0) :
    Measurable (fun ω : MultiWienerSpace κ ↦ B.forcingIntegral t ω) := by
  refine Measurable.of_eval fun a ↦ ?_
  exact (((B.isBoundedMultiItoProcess_forcingIntegral hA₀ hX a).isStronglyPredictable_X
    |>.stronglyAdapted t).mono ((multiWienerFiltration κ).le t)).measurable

lemma BoundaryLangevinDiffusion.measurable_condMean [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (t : ℝ≥0) :
    Measurable (fun p : (ι → ℝ) × MultiWienerSpace κ ↦ B.condMean t p.2 p.1) := by
  refine Measurable.of_eval fun a ↦ ?_
  have hrew : (fun p : (ι → ℝ) × MultiWienerSpace κ ↦ B.condMean t p.2 p.1 a) =
      fun p ↦ ∑ b : ι, flowMat B t p.2 a b * (p.1 b + B.forcingIntegral t p.2 b) :=
    funext fun p ↦ by simp [BoundaryLangevinDiffusion.condMean_def, Matrix.mulVec, dotProduct]
  rw [hrew]
  refine Finset.measurable_sum Finset.univ fun b _ ↦ ?_
  have hΦ : Measurable (fun p : (ι → ℝ) × MultiWienerSpace κ ↦ flowMat B t p.2 a b) :=
    ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
      (B.measurable_flowMat t))).comp measurable_snd
  have hx : Measurable (fun p : (ι → ℝ) × MultiWienerSpace κ ↦ p.1 b) :=
    (measurable_pi_apply b).comp measurable_fst
  have hF : Measurable (fun p : (ι → ℝ) × MultiWienerSpace κ ↦ B.forcingIntegral t p.2 b) :=
    ((measurable_pi_apply b).comp (B.measurable_forcingIntegral hA₀ hX t)).comp measurable_snd
  exact hΦ.mul (hx.add hF)

lemma BoundaryLangevinDiffusion.measurable_covMat [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ≥0) :
    Measurable (fun ω : MultiWienerSpace κ ↦ covMat B t ω) := by
  refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
  have hrew : (fun ω : MultiWienerSpace κ ↦ covMat B t ω a b) =
      fun ω ↦ ∑ d : ι, ∑ c : ι, flowMat B t ω a c * gramianMat B t ω c d * flowMat B t ω b d :=
    funext fun ω ↦ by
      simp only [covMat_def, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [hrew]
  refine Finset.measurable_sum Finset.univ fun d _ ↦
    Finset.measurable_sum Finset.univ fun c _ ↦ ?_
  exact (((measurable_pi_apply c).comp ((measurable_pi_apply a).comp (B.measurable_flowMat t))).mul
    ((measurable_pi_apply d).comp ((measurable_pi_apply c).comp (B.measurable_gramianMat t)))).mul
    ((measurable_pi_apply d).comp ((measurable_pi_apply b).comp (B.measurable_flowMat t)))

/-- Deterministic $O(t^2)$ bound on `dotProduct (B.forcingIntegral t ω) (B.forcingIntegral t ω)`
uniformly in `t ≤ T` and `ω`. -/
theorem BoundaryLangevinDiffusion.exists_forcingIntegral_dot_le_mul_sq [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (T : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≤ T, ∀ ω : MultiWienerSpace κ,
      dotProduct (B.forcingIntegral t ω) (B.forcingIntegral t ω) ≤ K * (t : ℝ) ^ 2 := by
  obtain ⟨Mτ, hMτ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (B.contDiff_τExt.continuous.continuousOn (s := Set.Icc 0 (T : ℝ)))
  let Mτ' : ℝ := max 0 Mτ
  let E : ℝ := Real.exp ((B.scale * B.γTilde / 2) * (T : ℝ))
  let M : ℝ := (Fintype.card ι : ℝ) * E * (B.scale * Mτ')
  have hM_nn : 0 ≤ M := by
    have := B.scale_pos; positivity
  refine ⟨(Fintype.card ι : ℝ) * M ^ 2, by positivity, fun t ht ω ↦ ?_⟩
  have hr_nn : 0 ≤ B.scale * B.γTilde / 2 := by
    have := B.scale_pos; have := B.γTilde_pos; positivity
  have hcoord (a : ι) : |B.forcingIntegral t ω a| ≤ M * (t : ℝ) := by
    rw [BoundaryLangevinDiffusion.forcingIntegral_apply]
    have hbd (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 t) :
        ‖((invFlowMat B s ω).mulVec (B.vecB (s : ℝ))) a‖ ≤ M := by
      rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (c : ι) : |invFlowMat B s ω a c * B.vecB (s : ℝ) c| ≤ E * (B.scale * Mτ') := by
        rw [abs_mul]
        have hsT : s ≤ T := hs.2.trans ht
        have hΨ : |invFlowMat B s ω a c| ≤ E :=
          (abs_invFlowMat_le B s ω a c).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hsT) hr_nn))
        have hb : |B.vecB (s : ℝ) c| ≤ B.scale * Mτ' := by
          simp only [BoundaryLangevinDiffusion.vecB_def, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply]
          split_ifs
          · rw [mul_one, abs_mul, abs_of_pos B.scale_pos]
            have h1 : |B.τExt (s : ℝ)| ≤ Mτ := by
              simpa only [Real.norm_eq_abs] using
                hMτ (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hsT⟩
            exact mul_le_mul_of_nonneg_left (h1.trans (le_max_right _ _)) B.scale_pos.le
          · rw [mul_zero, abs_zero]; exact mul_nonneg B.scale_pos.le (le_max_left _ _)
        exact mul_le_mul hΨ hb (abs_nonneg _) (Real.exp_pos _).le
      calc ∑ c : ι, |invFlowMat B s ω a c * B.vecB (s : ℝ) c|
          ≤ ∑ _c : ι, E * (B.scale * Mτ') := Finset.sum_le_sum fun c _ ↦ hterm c
        _ = M := by simp [M]; ring
    have hnorm := norm_setIntegral_le_of_norm_le_const
      (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top) hbd
    simpa only [Real.norm_eq_abs, measureReal_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
      using hnorm
  calc dotProduct (B.forcingIntegral t ω) (B.forcingIntegral t ω)
      = ∑ a : ι, |B.forcingIntegral t ω a| ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ by rw [sq_abs, sq]
    _ ≤ ∑ _a : ι, (M * (t : ℝ)) ^ 2 := Finset.sum_le_sum fun a _ ↦
        pow_le_pow_left₀ (abs_nonneg _) (hcoord a) 2
    _ = (Fintype.card ι : ℝ) * M ^ 2 * (t : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]; ring

/-- Simultaneous sample-path continuity and quadratic growth bounds for `B.forcingIntegral`,
`B.condMean`, and `covMat B`. -/
theorem BoundaryLangevinDiffusion.ae_forall_condMean_covMat_cont [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∀ᵐ ω ∂(multiWienerMeasure κ),
      Continuous (fun t : ℝ≥0 ↦ B.forcingIntegral t ω) ∧
      B.forcingIntegral 0 ω = 0 ∧
      (∀ x : ι → ℝ, Continuous (fun t : ℝ≥0 ↦ B.condMean t ω x)) ∧
      (∀ x : ι → ℝ, B.condMean 0 ω x = x) ∧
      Continuous (fun t : ℝ≥0 ↦ covMat B t ω) ∧
      covMat B 0 ω = 0 := by
  have hcF : ∀ᵐ ω ∂(multiWienerMeasure κ), Continuous (fun t : ℝ≥0 ↦ B.forcingIntegral t ω) := by
    filter_upwards [ae_all_iff.mpr fun a ↦
      (B.isBoundedMultiItoProcess_forcingIntegral hA₀ hX a).ae_continuous_X] with ω hω
    exact continuous_pi hω
  have hcC : ∀ᵐ ω ∂(multiWienerMeasure κ), Continuous (fun t : ℝ≥0 ↦ covMat B t ω) := by
    filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦
      (B.isBoundedMultiItoProcess_covMat hA₀ hX a b).ae_continuous_X] with ω hω
    exact continuous_pi fun a ↦ continuous_pi fun b ↦ hω a b
  filter_upwards [B.ae_forall_condMean_zero_cont hA₀ hX, hcF, hcC] with ω hcm hF hC
  have hF0 : B.forcingIntegral 0 ω = 0 := by
    ext a; simp [BoundaryLangevinDiffusion.forcingIntegral_apply]
  have hC0 : covMat B 0 ω = 0 := by
    have hG0 : gramianMat B 0 ω = 0 := by
      ext a b; simp [gramianMat_apply]
    rw [covMat_def, hG0, Matrix.mul_zero, Matrix.zero_mul]
  exact ⟨hF, hF0, hcm.2, hcm.1, hC, hC0⟩

end JointContinuityAndFlowHelpers

/-! ### Section 2: Hypoelliptic Transition Kernel `transitionKernel` -/

section TransitionKernel

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Hypoelliptic transition density kernel
$p_t(x, y) = \mathbb{E}_P\bigl[\mathcal{N}(m_t(\omega, x), C_t(\omega))(y)\bigr]$. -/
def BoundaryLangevinDiffusion.transitionKernel
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) (x y : ι → ℝ) : ℝ :=
  ∫ ω, gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y
    ∂(multiWienerMeasure κ)

@[simp] lemma BoundaryLangevinDiffusion.transitionKernel_apply
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ) (x y : ι → ℝ) :
    B.transitionKernel t x y =
      ∫ ω, gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y
        ∂(multiWienerMeasure κ) := rfl

lemma BoundaryLangevinDiffusion.aestronglyMeasurable_iteratedFDeriv_gaussDensity_omega
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ} (ht : 0 < t) (x y : ι → ℝ) (n : ℕ) :
    AEStronglyMeasurable
      (fun ω : MultiWienerSpace κ ↦
        iteratedFDeriv ℝ n (gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω)) y)
      (multiWienerMeasure κ) := by
  let U : Set (((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ)) :=
    (Set.univ ×ˢ {C : ι → ι → ℝ | 0 < Matrix.det C}) ×ˢ Set.univ
  have hU : IsOpen U :=
    (isOpen_univ.prod (isOpen_lt continuous_const contDiff_matrix_det.continuous)).prod isOpen_univ
  have hU_ne : U.Nonempty :=
    ⟨((0, ((1 : Matrix ι ι ℝ) : ι → ι → ℝ)), 0),
      ⟨⟨Set.mem_univ _, by change 0 < Matrix.det (1 : Matrix ι ι ℝ); simp⟩, Set.mem_univ _⟩⟩
  have hmeas : Measurable (fun ω : MultiWienerSpace κ ↦
      (((B.condMean t.toNNReal ω x, (covMat B t.toNNReal ω : ι → ι → ℝ)), y) :
        ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ))) :=
    (((B.measurable_condMean hA₀ hX t.toNNReal).comp (measurable_const.prodMk measurable_id)).prodMk
      (B.measurable_covMat t.toNNReal)).prodMk measurable_const
  have hmem : ∀ᵐ ω ∂(multiWienerMeasure κ),
      (((B.condMean t.toNNReal ω x, (covMat B t.toNNReal ω : ι → ι → ℝ)), y) :
        ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ)) ∈ U := by
    filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
    exact ⟨⟨Set.mem_univ _, (hpos t.toNNReal (Real.toNNReal_pos.mpr ht)).det_pos⟩, Set.mem_univ _⟩
  exact aestronglyMeasurable_comp_of_continuousOn hU hU_ne
    (continuousOn_iteratedFDeriv_gaussDensity n) hmeas hmem

/-- Full Taylor series of `y ↦ B.transitionKernel t x y` for `t > 0`, obtained by differentiating
under the Wiener expectation. -/
theorem BoundaryLangevinDiffusion.hasFTaylorSeriesUpTo_transitionKernel
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    HasFTaylorSeriesUpTo (⊤ : ℕ∞) (B.transitionKernel t x)
      (fun y i ↦ ∫ ω, iteratedFDeriv ℝ i
        (gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω)) y
        ∂(multiWienerMeasure κ)) := by
  have : Nonempty ι := ⟨B.iMinus⟩
  have ht' : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
  choose K hK_nn hK_bd using fun i : ℕ ↦ exists_norm_iteratedFDeriv_gaussDensity_le (ι := ι) i
  refine hasFTaylorSeriesUpToOn_univ_iff.mp ?_
  refine hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ
    (fun y _ i _ ↦ B.aestronglyMeasurable_iteratedFDeriv_gaussDensity_omega hA₀ hX ht x y i)
    ?_ (fun i _ ↦ ((integrable_const (1 : ℝ)).add
      (B.integrable_inv_minQuadForm_covMat_pow hA₀ hX ht' (Fintype.card ι + i))).const_mul (K i))
    ?_
  · filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos y _ i _
    have hC : (covMat B t.toNNReal ω).PosDef := hpos t.toNNReal ht'
    have h1 := hK_bd i (m := B.condMean t.toNNReal ω x) hC y
    have h2 := inv_sqrt_pow_le_one_add_inv_pow (minQuadForm_pos_of_posDef hC) (Fintype.card ι + i)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (hK_nn i))
  · refine ae_of_all _ fun ω ↦ ?_
    exact hasFTaylorSeriesUpToOn_univ_iff.mpr
      (contDiff_gaussDensity (B.condMean t.toNNReal ω x)
        (covMat B t.toNNReal ω)).ftaylorSeries

theorem BoundaryLangevinDiffusion.contDiff_transitionKernel
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (B.transitionKernel t x) :=
  (B.hasFTaylorSeriesUpTo_transitionKernel hA₀ hX ht x).contDiff

theorem BoundaryLangevinDiffusion.iteratedFDeriv_transitionKernel
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ} (ht : 0 < t) (x y : ι → ℝ) (n : ℕ) :
    iteratedFDeriv ℝ n (B.transitionKernel t x) y =
      ∫ ω, iteratedFDeriv ℝ n
        (gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω)) y
        ∂(multiWienerMeasure κ) :=
  ((B.hasFTaylorSeriesUpTo_transitionKernel hA₀ hX ht x).eq_iteratedFDeriv (by simp) y).symm

/-- Uniform-in-`(x, y)` bound on `‖iteratedFDeriv ℝ n (B.transitionKernel t x) y‖` at fixed `t > 0`.
-/
theorem BoundaryLangevinDiffusion.exists_norm_iteratedFDeriv_transitionKernel_le
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : ι → ℝ, ‖iteratedFDeriv ℝ n (B.transitionKernel t x) y‖ ≤ M := by
  have : Nonempty ι := ⟨B.iMinus⟩
  have ht' : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
  obtain ⟨K, hK_nn, hK⟩ := exists_norm_iteratedFDeriv_gaussDensity_le (ι := ι) n
  let bd : MultiWienerSpace κ → ℝ := fun ω ↦
    K * (1 + (minQuadForm (covMat B t.toNNReal ω))⁻¹ ^ (Fintype.card ι + n))
  have hbd_int : Integrable bd (multiWienerMeasure κ) :=
    ((integrable_const (1 : ℝ)).add
      (B.integrable_inv_minQuadForm_covMat_pow hA₀ hX ht' (Fintype.card ι + n))).const_mul K
  have hbd_nn : ∀ᵐ ω ∂(multiWienerMeasure κ), 0 ≤ bd ω := by
    filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
    have hmin := (minQuadForm_pos_of_posDef (hpos t.toNNReal ht')).le
    dsimp only [bd]; positivity
  refine ⟨∫ ω, bd ω ∂(multiWienerMeasure κ), integral_nonneg_of_ae hbd_nn, fun x y ↦ ?_⟩
  rw [B.iteratedFDeriv_transitionKernel hA₀ hX ht x y n]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_norm : Integrable (fun ω ↦ ‖iteratedFDeriv ℝ n
      (gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω)) y‖)
      (multiWienerMeasure κ) :=
    hbd_int.mono' (B.aestronglyMeasurable_iteratedFDeriv_gaussDensity_omega hA₀ hX ht x y n).norm
      (by
        filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
        have hC := hpos t.toNNReal ht'
        rw [norm_norm]
        exact (hK hC y).trans (mul_le_mul_of_nonneg_left
          (inv_sqrt_pow_le_one_add_inv_pow (minQuadForm_pos_of_posDef hC) _) hK_nn))
  refine integral_mono_ae hint_norm hbd_int ?_
  filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
  have hC := hpos t.toNNReal ht'
  exact (hK hC y).trans (mul_le_mul_of_nonneg_left
    (inv_sqrt_pow_le_one_add_inv_pow (minQuadForm_pos_of_posDef hC) _) hK_nn)

theorem BoundaryLangevinDiffusion.transitionKernel_pos
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ} (ht : 0 < t) (x y : ι → ℝ) :
    0 < B.transitionKernel t x y := by
  have : Nonempty ι := ⟨B.iMinus⟩
  have ht' : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
  obtain ⟨K, hK_nn, hK⟩ := exists_norm_iteratedFDeriv_gaussDensity_le (ι := ι) 0
  have hint : Integrable (fun ω ↦
      gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y)
      (multiWienerMeasure κ) := by
    have hbd : Integrable (fun ω ↦
        K * (1 + (minQuadForm (covMat B t.toNNReal ω))⁻¹ ^ (Fintype.card ι + 0)))
        (multiWienerMeasure κ) :=
      ((integrable_const (1 : ℝ)).add
        (B.integrable_inv_minQuadForm_covMat_pow hA₀ hX ht' _)).const_mul K
    refine hbd.mono' ?_ ?_
    · have hmeas := B.aestronglyMeasurable_iteratedFDeriv_gaussDensity_omega hA₀ hX ht x y 0
      have hcont : Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ ι → ℝ) ℝ ↦
          L 0) := continuous_eval_const 0
      refine (hcont.comp_aestronglyMeasurable hmeas).congr (ae_of_all _ fun ω ↦ ?_)
      simp [iteratedFDeriv_zero_apply]
    · filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
      have hC := hpos t.toNNReal ht'
      have h1 := hK (m := B.condMean t.toNNReal ω x) hC y
      rw [norm_iteratedFDeriv_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (inv_sqrt_pow_le_one_add_inv_pow (minQuadForm_pos_of_posDef hC) _) hK_nn)
  have hpos_ae : ∀ᵐ ω ∂(multiWienerMeasure κ),
      0 < gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y := by
    filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
    exact gaussDensity_pos (hpos t.toNNReal ht') y
  rw [BoundaryLangevinDiffusion.transitionKernel_apply,
    integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le) hint]
  have hsupp : Function.support
      (fun ω ↦ gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y) =ᵐ[
        multiWienerMeasure κ] (Set.univ : Set (MultiWienerSpace κ)) := by
    filter_upwards [hpos_ae] with ω hω
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ hω.ne'⟩
  rw [measure_congr hsupp, measure_univ]
  exact zero_lt_one

lemma BoundaryLangevinDiffusion.aestronglyMeasurable_gaussDensity_prod_y_omega
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    AEStronglyMeasurable
      (fun p : (ι → ℝ) × MultiWienerSpace κ ↦
        gaussDensity (B.condMean t.toNNReal p.2 x) (covMat B t.toNNReal p.2) p.1)
      ((volume : Measure (ι → ℝ)).prod (multiWienerMeasure κ)) := by
  let U : Set (((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ)) :=
    (Set.univ ×ˢ {C : ι → ι → ℝ | 0 < Matrix.det C}) ×ˢ Set.univ
  have hU : IsOpen U :=
    (isOpen_univ.prod (isOpen_lt continuous_const contDiff_matrix_det.continuous)).prod isOpen_univ
  have hU_ne : U.Nonempty :=
    ⟨((0, ((1 : Matrix ι ι ℝ) : ι → ι → ℝ)), 0),
      ⟨⟨Set.mem_univ _, by change 0 < Matrix.det (1 : Matrix ι ι ℝ); simp⟩, Set.mem_univ _⟩⟩
  have hg_cont : ContinuousOn (fun q : ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ) ↦
      gaussDensity q.1.1 (q.1.2 : Matrix ι ι ℝ) q.2) U := by
    have h0 := continuousOn_iteratedFDeriv_gaussDensity (ι := ι) 0
    have heval : Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ ι → ℝ) ℝ ↦ L 0) :=
      continuous_eval_const 0
    exact (heval.comp_continuousOn h0).congr
      (fun q _ ↦ (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := gaussDensity q.1.1 q.1.2)
        (x := q.2) (m := 0)).symm)
  have hmeas : Measurable (fun p : (ι → ℝ) × MultiWienerSpace κ ↦
      (((B.condMean t.toNNReal p.2 x, (covMat B t.toNNReal p.2 : ι → ι → ℝ)), p.1) :
        ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ))) :=
    ((((B.measurable_condMean hA₀ hX t.toNNReal).comp
      (measurable_const.prodMk measurable_id)).comp measurable_snd).prodMk
      ((B.measurable_covMat t.toNNReal).comp measurable_snd)).prodMk measurable_fst
  have hmem : ∀ᵐ p : (ι → ℝ) × MultiWienerSpace κ
      ∂((volume : Measure (ι → ℝ)).prod (multiWienerMeasure κ)),
      (((B.condMean t.toNNReal p.2 x, (covMat B t.toNNReal p.2 : ι → ι → ℝ)), p.1) :
        ((ι → ℝ) × (ι → ι → ℝ)) × (ι → ℝ)) ∈ U := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (B.ae_forall_covMat_posDef hA₀ hX)] with p hpos
    exact ⟨⟨Set.mem_univ _, (hpos t.toNNReal (Real.toNNReal_pos.mpr ht)).det_pos⟩, Set.mem_univ _⟩
  exact aestronglyMeasurable_comp_of_continuousOn hU hU_ne hg_cont hmeas hmem

theorem BoundaryLangevinDiffusion.integrable_transitionKernel
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    Integrable (B.transitionKernel t x) volume := by
  have ht' : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hprod : Integrable (fun p : (ι → ℝ) × MultiWienerSpace κ ↦
      gaussDensity (B.condMean t.toNNReal p.2 x) (covMat B t.toNNReal p.2) p.1)
      ((volume : Measure (ι → ℝ)).prod (multiWienerMeasure κ)) := by
    refine (integrable_prod_iff'
      (B.aestronglyMeasurable_gaussDensity_prod_y_omega hA₀ hX ht x)).mpr ⟨?_, ?_⟩
    · filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
      exact integrable_gaussDensity (hpos t.toNNReal ht')
    · refine (integrable_const (1 : ℝ)).congr ?_
      filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
      have hC := hpos t.toNNReal ht'
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (gaussDensity_nonneg hC _)]
      exact (integral_gaussDensity hC).symm
  exact hprod.integral_prod_left

theorem BoundaryLangevinDiffusion.integral_transitionKernel
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    ∫ y, B.transitionKernel t x y = 1 := by
  have ht' : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hprod : Integrable (fun p : (ι → ℝ) × MultiWienerSpace κ ↦
      gaussDensity (B.condMean t.toNNReal p.2 x) (covMat B t.toNNReal p.2) p.1)
      ((volume : Measure (ι → ℝ)).prod (multiWienerMeasure κ)) := by
    refine (integrable_prod_iff'
      (B.aestronglyMeasurable_gaussDensity_prod_y_omega hA₀ hX ht x)).mpr ⟨?_, ?_⟩
    · filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
      exact integrable_gaussDensity (hpos t.toNNReal ht')
    · refine (integrable_const (1 : ℝ)).congr ?_
      filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
      have hC := hpos t.toNNReal ht'
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (gaussDensity_nonneg hC _)]
      exact (integral_gaussDensity hC).symm
  calc ∫ y, B.transitionKernel t x y
      = ∫ p, gaussDensity (B.condMean t.toNNReal p.2 x) (covMat B t.toNNReal p.2) p.1
          ∂((volume : Measure (ι → ℝ)).prod (multiWienerMeasure κ)) :=
        (integral_prod _ hprod).symm
    _ = ∫ ω, (∫ y, gaussDensity (B.condMean t.toNNReal ω x) (covMat B t.toNNReal ω) y)
          ∂(multiWienerMeasure κ) := integral_prod_symm _ hprod
    _ = ∫ _ω, (1 : ℝ) ∂(multiWienerMeasure κ) := by
        refine integral_congr_ae ?_
        filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
        exact integral_gaussDensity (hpos t.toNNReal ht')
    _ = 1 := by simp

end TransitionKernel

/-! ### Section 3: Evolved Densities `evolvedRho`, `evolvedDensity`, and Measure `evolvedMeasure` -/

section EvolvedDensities

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Evolved Lebesgue density $\rho_t(y)$ starting from initial Gaussian-reference density $f_0$. -/
def BoundaryLangevinDiffusion.evolvedRho
    (B : BoundaryLangevinDiffusion ι κ) (f₀ : (ι → ℝ) → ℝ) (t : ℝ) (y : ι → ℝ) : ℝ :=
  if t ≤ 0 then f₀ y * gaussianRefDensity ι B.TPlus y
  else ∫ x, f₀ x * B.transitionKernel t x y ∂(gaussianRefMeasure ι B.TPlus)

/-- Evolved density $f_t(y) = \rho_t(y) / g_{T_+}(y)$ relative to `gaussianRefMeasure ι B.TPlus`. -/
def BoundaryLangevinDiffusion.evolvedDensity
    (B : BoundaryLangevinDiffusion ι κ) (f₀ : (ι → ℝ) → ℝ) (t : ℝ) (y : ι → ℝ) : ℝ :=
  if t ≤ 0 then f₀ y
  else B.evolvedRho f₀ t y / gaussianRefDensity ι B.TPlus y

/-- Evolved probability measure $\mu_t = f_t \, \nu_{T_+}$. -/
def BoundaryLangevinDiffusion.evolvedMeasure
    (B : BoundaryLangevinDiffusion ι κ) (f₀ : (ι → ℝ) → ℝ) (t : ℝ) : Measure (ι → ℝ) :=
  (gaussianRefMeasure ι B.TPlus).withDensity (fun y ↦ ENNReal.ofReal (B.evolvedDensity f₀ t y))

@[simp] lemma BoundaryLangevinDiffusion.evolvedRho_of_le_zero
    (B : BoundaryLangevinDiffusion ι κ) (f₀ : (ι → ℝ) → ℝ) {t : ℝ} (ht : t ≤ 0) (y : ι → ℝ) :
    B.evolvedRho f₀ t y = f₀ y * gaussianRefDensity ι B.TPlus y := by
  simp [BoundaryLangevinDiffusion.evolvedRho, ht]

@[simp] lemma BoundaryLangevinDiffusion.evolvedRho_of_pos
    (B : BoundaryLangevinDiffusion ι κ) (f₀ : (ι → ℝ) → ℝ) {t : ℝ} (ht : 0 < t) (y : ι → ℝ) :
    B.evolvedRho f₀ t y =
      ∫ x, f₀ x * B.transitionKernel t x y ∂(gaussianRefMeasure ι B.TPlus) := by
  simp [BoundaryLangevinDiffusion.evolvedRho, not_le.mpr ht]

lemma BoundaryLangevinDiffusion.evolvedRho_zero
    (B : BoundaryLangevinDiffusion ι κ) (f₀ : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    B.evolvedRho f₀ 0 y = f₀ y * gaussianRefDensity ι B.TPlus y :=
  B.evolvedRho_of_le_zero f₀ le_rfl y

@[simp] lemma BoundaryLangevinDiffusion.evolvedDensity_of_le_zero
    (B : BoundaryLangevinDiffusion ι κ) (f₀ : (ι → ℝ) → ℝ) {t : ℝ} (ht : t ≤ 0) (y : ι → ℝ) :
    B.evolvedDensity f₀ t y = f₀ y := by
  simp [BoundaryLangevinDiffusion.evolvedDensity, ht]

@[simp] lemma BoundaryLangevinDiffusion.evolvedDensity_of_pos
    (B : BoundaryLangevinDiffusion ι κ) (f₀ : (ι → ℝ) → ℝ) {t : ℝ} (ht : 0 < t) (y : ι → ℝ) :
    B.evolvedDensity f₀ t y = B.evolvedRho f₀ t y / gaussianRefDensity ι B.TPlus y := by
  simp [BoundaryLangevinDiffusion.evolvedDensity, not_le.mpr ht]

@[simp] lemma BoundaryLangevinDiffusion.evolvedDensity_zero
    (B : BoundaryLangevinDiffusion ι κ) (f₀ : (ι → ℝ) → ℝ) :
    B.evolvedDensity f₀ 0 = f₀ :=
  funext fun y ↦ B.evolvedDensity_of_le_zero f₀ le_rfl y

lemma BoundaryLangevinDiffusion.evolvedDensity_mul_gaussianRefDensity
    (B : BoundaryLangevinDiffusion ι κ) (f₀ : (ι → ℝ) → ℝ) (t : ℝ) (y : ι → ℝ) :
    B.evolvedDensity f₀ t y * gaussianRefDensity ι B.TPlus y = B.evolvedRho f₀ t y := by
  by_cases ht : t ≤ 0
  · rw [B.evolvedDensity_of_le_zero f₀ ht y, B.evolvedRho_of_le_zero f₀ ht y]
  · rw [B.evolvedDensity_of_pos f₀ (not_le.mp ht) y,
      div_mul_cancel₀ _ (gaussianRefDensity_pos B.TPlus_ne_zero y).ne']

@[simp] lemma BoundaryLangevinDiffusion.evolvedMeasure_def
    (B : BoundaryLangevinDiffusion ι κ) (f₀ : (ι → ℝ) → ℝ) (t : ℝ) :
    B.evolvedMeasure f₀ t =
      (gaussianRefMeasure ι B.TPlus).withDensity
        (fun y ↦ ENNReal.ofReal (B.evolvedDensity f₀ t y)) := rfl

lemma BoundaryLangevinDiffusion.continuous_iteratedFDeriv_transitionKernel_x
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ} (ht : 0 < t) (y : ι → ℝ) (n : ℕ) :
    Continuous (fun x : ι → ℝ ↦ iteratedFDeriv ℝ n (B.transitionKernel t x) y) := by
  have : Nonempty ι := ⟨B.iMinus⟩
  have ht' : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
  obtain ⟨K, hK_nn, hK⟩ := exists_norm_iteratedFDeriv_gaussDensity_le (ι := ι) n
  let bd : MultiWienerSpace κ → ℝ := fun ω ↦
    K * (1 + (minQuadForm (covMat B t.toNNReal ω))⁻¹ ^ (Fintype.card ι + n))
  have hbd_int : Integrable bd (multiWienerMeasure κ) :=
    ((integrable_const (1 : ℝ)).add
      (B.integrable_inv_minQuadForm_covMat_pow hA₀ hX ht' (Fintype.card ι + n))).const_mul K
  simp_rw [B.iteratedFDeriv_transitionKernel hA₀ hX ht _ y n]
  refine continuous_of_dominated
    (fun x ↦ B.aestronglyMeasurable_iteratedFDeriv_gaussDensity_omega hA₀ hX ht x y n)
    (fun x ↦ ?_) hbd_int ?_
  · filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
    have hC := hpos t.toNNReal ht'
    exact (hK hC y).trans (mul_le_mul_of_nonneg_left
      (inv_sqrt_pow_le_one_add_inv_pow (minQuadForm_pos_of_posDef hC) _) hK_nn)
  · filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
    have hC := hpos t.toNNReal ht'
    have hcont_m : Continuous (fun x : ι → ℝ ↦ B.condMean t.toNNReal ω x) := by
      have hrew : (fun x : ι → ℝ ↦ B.condMean t.toNNReal ω x) =
          fun x ↦ (Matrix.mulVecLin (flowMat B t.toNNReal ω)).toContinuousLinearMap
            (x + B.forcingIntegral t.toNNReal ω) := funext fun x ↦ rfl
      rw [hrew]
      exact (Matrix.mulVecLin (flowMat B t.toNNReal ω)).toContinuousLinearMap.continuous.comp
        (continuous_id.add continuous_const)
    exact (continuousOn_iteratedFDeriv_gaussDensity n).comp_continuous
      ((hcont_m.prodMk continuous_const).prodMk continuous_const)
      fun x ↦ ⟨⟨Set.mem_univ _, hC.det_pos⟩, Set.mem_univ _⟩

/-- Full Taylor series of `y ↦ B.evolvedRho f₀ t y` for `t > 0`, obtained by differentiating under
the `gaussianRefMeasure ι B.TPlus` integral. -/
theorem BoundaryLangevinDiffusion.hasFTaylorSeriesUpTo_evolvedRho
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 < t) :
    HasFTaylorSeriesUpTo (⊤ : ℕ∞) (B.evolvedRho f₀ t)
      (fun y i ↦ ∫ x, f₀ x • iteratedFDeriv ℝ i (B.transitionKernel t x) y
        ∂(gaussianRefMeasure ι B.TPlus)) := by
  have hf₀_int : Integrable f₀ (gaussianRefMeasure ι B.TPlus) := by
    have h1 := hf₀.2.2.2.1 continuous_const (hasPolynomialGrowth_const 1)
    simpa only [one_mul] using h1
  choose M hM_nn hM_bd using fun i : ℕ ↦
    B.exists_norm_iteratedFDeriv_transitionKernel_le hA₀ hX ht i
  have hfun : B.evolvedRho f₀ t = fun y ↦
      ∫ x, f₀ x * B.transitionKernel t x y ∂(gaussianRefMeasure ι B.TPlus) :=
    funext fun y ↦ B.evolvedRho_of_pos f₀ ht y
  rw [hfun]
  refine hasFTaylorSeriesUpToOn_univ_iff.mp ?_
  refine hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ
    (fun y _ i _ ↦ (hf₀.1.continuous.smul
      (B.continuous_iteratedFDeriv_transitionKernel_x hA₀ hX ht y i)).aestronglyMeasurable)
    (ae_of_all _ fun x y _ i _ ↦ ?_)
    (fun i _ ↦ hf₀_int.mul_const (M i))
    (ae_of_all _ fun x ↦ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hf₀.2.1 x)]
    exact mul_le_mul_of_nonneg_left (hM_bd i x y) (hf₀.2.1 x).le
  · refine hasFTaylorSeriesUpToOn_univ_iff.mpr ?_
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ f₀ x * B.transitionKernel t x y) :=
      contDiff_const.mul (B.contDiff_transitionKernel hA₀ hX ht x)
    have htay := hcd.ftaylorSeries
    have hser : ftaylorSeries ℝ (fun y ↦ f₀ x * B.transitionKernel t x y) =
        fun y k ↦ f₀ x • iteratedFDeriv ℝ k (B.transitionKernel t x) y := by
      funext y k
      change iteratedFDeriv ℝ k (fun y ↦ f₀ x • B.transitionKernel t x y) y =
        f₀ x • iteratedFDeriv ℝ k (B.transitionKernel t x) y
      exact iteratedFDeriv_const_smul_apply (a := f₀ x) (i := k)
        ((B.contDiff_transitionKernel hA₀ hX ht x).contDiffAt.of_le (by simp))
    exact hser ▸ htay

theorem BoundaryLangevinDiffusion.iteratedFDeriv_evolvedRho
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 < t) (y : ι → ℝ) (n : ℕ) :
    iteratedFDeriv ℝ n (B.evolvedRho f₀ t) y =
      ∫ x, f₀ x • iteratedFDeriv ℝ n (B.transitionKernel t x) y
        ∂(gaussianRefMeasure ι B.TPlus) :=
  ((B.hasFTaylorSeriesUpTo_evolvedRho hA₀ hX hf₀ ht).eq_iteratedFDeriv (by simp) y).symm

theorem BoundaryLangevinDiffusion.contDiff_evolvedRho
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ (⊤ : ℕ∞) (B.evolvedRho f₀ t) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hrew : B.evolvedRho f₀ 0 = fun y ↦ f₀ y * gaussianRefDensity ι B.TPlus y :=
      funext (B.evolvedRho_zero f₀)
    rw [hrew]
    exact hf₀.1.mul (contDiff_gaussianRefDensity B.TPlus)
  · exact (B.hasFTaylorSeriesUpTo_evolvedRho hA₀ hX hf₀ hpos).contDiff

theorem BoundaryLangevinDiffusion.evolvedRho_pos
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 ≤ t) (y : ι → ℝ) :
    0 < B.evolvedRho f₀ t y := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [B.evolvedRho_zero]
    exact mul_pos (hf₀.2.1 y) (gaussianRefDensity_pos B.TPlus_ne_zero y)
  · rw [B.evolvedRho_of_pos f₀ hpos y]
    obtain ⟨M, hM_nn, hM⟩ := B.exists_norm_iteratedFDeriv_transitionKernel_le hA₀ hX hpos 0
    have hf₀_int : Integrable f₀ (gaussianRefMeasure ι B.TPlus) := by
      simpa only [one_mul] using hf₀.2.2.2.1 continuous_const (hasPolynomialGrowth_const 1)
    have hcont_k : Continuous (fun x : ι → ℝ ↦ B.transitionKernel t x y) := by
      have h0 := B.continuous_iteratedFDeriv_transitionKernel_x hA₀ hX hpos y 0
      have heval : Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ ι → ℝ) ℝ ↦
          L 0) := continuous_eval_const 0
      exact (heval.comp h0).congr fun x ↦ by simp [iteratedFDeriv_zero_apply]
    have hint : Integrable (fun x ↦ f₀ x * B.transitionKernel t x y)
        (gaussianRefMeasure ι B.TPlus) :=
      (hf₀_int.mul_const M).mono' (hf₀.1.continuous.mul hcont_k).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hf₀.2.1 x)]
          have hk := hM x y
          rw [norm_iteratedFDeriv_zero] at hk
          exact mul_le_mul_of_nonneg_left hk (hf₀.2.1 x).le)
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x ↦ mul_nonneg (hf₀.2.1 x).le (B.transitionKernel_pos hA₀ hX hpos x y).le)
      hint]
    have hsupp : Function.support (fun x ↦ f₀ x * B.transitionKernel t x y) = Set.univ := by
      ext x
      exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦
        (mul_pos (hf₀.2.1 x) (B.transitionKernel_pos hA₀ hX hpos x y)).ne'⟩
    rw [hsupp, measure_univ]
    exact zero_lt_one

theorem BoundaryLangevinDiffusion.contDiff_evolvedDensity
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ (⊤ : ℕ∞) (B.evolvedDensity f₀ t) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [B.evolvedDensity_zero]; exact hf₀.1
  · have hrew : B.evolvedDensity f₀ t =
        fun y ↦ B.evolvedRho f₀ t y / gaussianRefDensity ι B.TPlus y :=
      funext (B.evolvedDensity_of_pos f₀ hpos)
    rw [hrew]
    exact (B.contDiff_evolvedRho hA₀ hX hf₀ ht).div (contDiff_gaussianRefDensity B.TPlus)
      fun y ↦ (gaussianRefDensity_pos B.TPlus_ne_zero y).ne'

theorem BoundaryLangevinDiffusion.evolvedDensity_pos
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 ≤ t) (y : ι → ℝ) :
    0 < B.evolvedDensity f₀ t y := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [B.evolvedDensity_zero]; exact hf₀.2.1 y
  · rw [B.evolvedDensity_of_pos f₀ hpos y]
    exact div_pos (B.evolvedRho_pos hA₀ hX hf₀ ht y) (gaussianRefDensity_pos B.TPlus_ne_zero y)

/-- Joint continuity of `(y, x) ↦ B.transitionKernel t x y` for fixed `t > 0`. -/
lemma BoundaryLangevinDiffusion.continuous_transitionKernel_prod
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦ B.transitionKernel t p.2 p.1) := by
  have : Nonempty ι := ⟨B.iMinus⟩
  have ht' : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
  obtain ⟨K, hK_nn, hK⟩ := exists_norm_iteratedFDeriv_gaussDensity_le (ι := ι) 0
  let bd : MultiWienerSpace κ → ℝ := fun ω ↦
    K * (1 + (minQuadForm (covMat B t.toNNReal ω))⁻¹ ^ (Fintype.card ι + 0))
  have hbd_int : Integrable bd (multiWienerMeasure κ) :=
    ((integrable_const (1 : ℝ)).add
      (B.integrable_inv_minQuadForm_covMat_pow hA₀ hX ht' _)).const_mul K
  refine continuous_of_dominated (fun p ↦ ?_) (fun p ↦ ?_) hbd_int ?_
  · have hmeas := B.aestronglyMeasurable_iteratedFDeriv_gaussDensity_omega hA₀ hX ht p.2 p.1 0
    have heval : Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ ι → ℝ) ℝ ↦
        L 0) := continuous_eval_const 0
    exact (heval.comp_aestronglyMeasurable hmeas).congr (ae_of_all _ fun ω ↦ by
      simp [iteratedFDeriv_zero_apply])
  · filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
    have hC := hpos t.toNNReal ht'
    have h1 := hK (m := B.condMean t.toNNReal ω p.2) hC p.1
    rw [norm_iteratedFDeriv_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (inv_sqrt_pow_le_one_add_inv_pow (minQuadForm_pos_of_posDef hC) _) hK_nn)
  · filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
    have hC := hpos t.toNNReal ht'
    have hrew : (fun p : (ι → ℝ) × (ι → ℝ) ↦
        gaussDensity (B.condMean t.toNNReal ω p.2) (covMat B t.toNNReal ω) p.1) =
        fun p ↦ gaussDensity 0 (covMat B t.toNNReal ω)
          (p.1 - (Matrix.mulVecLin (flowMat B t.toNNReal ω)).toContinuousLinearMap p.2 -
            (flowMat B t.toNNReal ω).mulVec (B.forcingIntegral t.toNNReal ω)) := by
      ext ⟨y, x⟩
      simp only [gaussDensity_apply, sub_zero, BoundaryLangevinDiffusion.condMean_def,
        Matrix.mulVec_add, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
        sub_add_eq_sub_sub]
    rw [hrew]
    exact (contDiff_gaussDensity 0 (covMat B t.toNNReal ω)).continuous.comp
      ((continuous_fst.sub
        ((Matrix.mulVecLin (flowMat B t.toNNReal ω)).toContinuousLinearMap.continuous.comp
          continuous_snd)).sub continuous_const)

theorem BoundaryLangevinDiffusion.integrable_evolvedRho_and_integral_eq_one
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (B.evolvedRho f₀ t) volume ∧ ∫ y, B.evolvedRho f₀ t y = 1 := by
  have hf₀_int : Integrable f₀ (gaussianRefMeasure ι B.TPlus) := by
    simpa only [one_mul] using hf₀.2.2.2.1 continuous_const (hasPolynomialGrowth_const 1)
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hrew : B.evolvedRho f₀ 0 = fun y ↦ f₀ y * gaussianRefDensity ι B.TPlus y :=
      funext (B.evolvedRho_zero f₀)
    rw [hrew]
    have hwd := gaussianRefMeasure_eq_withDensity (ι := ι) B.TPlus_ne_zero
    have hm := (contDiff_gaussianRefDensity (ι := ι) B.TPlus).continuous.measurable.ennreal_ofReal
    have hlt : ∀ᵐ y ∂(volume : Measure (ι → ℝ)),
        ENNReal.ofReal (gaussianRefDensity ι B.TPlus y) < ⊤ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    constructor
    · rw [hwd, integrable_withDensity_iff hm hlt] at hf₀_int
      refine hf₀_int.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (gaussianRefDensity_nonneg B.TPlus y), mul_comm]
    · have h1 := hf₀.2.2.1
      rw [hwd, integral_withDensity_eq_integral_toReal_smul hm hlt] at h1
      rw [← h1]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussianRefDensity_nonneg B.TPlus y), mul_comm]
  · have hprod : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
        f₀ p.2 * B.transitionKernel t p.2 p.1)
        ((volume : Measure (ι → ℝ)).prod (gaussianRefMeasure ι B.TPlus)) := by
      have hcont : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦
          f₀ p.2 * B.transitionKernel t p.2 p.1) :=
        (hf₀.1.continuous.comp continuous_snd).mul (B.continuous_transitionKernel_prod hA₀ hX hpos)
      refine (integrable_prod_iff' hcont.aestronglyMeasurable).mpr
        ⟨ae_of_all _ fun x ↦ (B.integrable_transitionKernel hA₀ hX hpos x).const_mul (f₀ x), ?_⟩
      have heq : (fun x : ι → ℝ ↦ ∫ y, ‖f₀ x * B.transitionKernel t x y‖) = f₀ := funext fun x ↦ by
        simp_rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hf₀.2.1 x),
          abs_of_pos (B.transitionKernel_pos hA₀ hX hpos x _)]
        rw [integral_const_mul, B.integral_transitionKernel hA₀ hX hpos x, mul_one]
      rw [heq]; exact hf₀_int
    have hrew : B.evolvedRho f₀ t =
        fun y ↦ ∫ x, f₀ x * B.transitionKernel t x y ∂(gaussianRefMeasure ι B.TPlus) :=
      funext (B.evolvedRho_of_pos f₀ hpos)
    rw [hrew]
    refine ⟨hprod.integral_prod_left, ?_⟩
    calc ∫ y, ∫ x, f₀ x * B.transitionKernel t x y ∂(gaussianRefMeasure ι B.TPlus)
        = ∫ p, f₀ p.2 * B.transitionKernel t p.2 p.1
            ∂((volume : Measure (ι → ℝ)).prod (gaussianRefMeasure ι B.TPlus)) :=
          (integral_prod _ hprod).symm
      _ = ∫ x, (∫ y, f₀ x * B.transitionKernel t x y) ∂(gaussianRefMeasure ι B.TPlus) :=
          integral_prod_symm _ hprod
      _ = ∫ x, f₀ x ∂(gaussianRefMeasure ι B.TPlus) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [integral_const_mul, B.integral_transitionKernel hA₀ hX hpos x, mul_one]
      _ = 1 := hf₀.2.2.1

theorem BoundaryLangevinDiffusion.integrable_evolvedDensity_and_integral_eq_one
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (B.evolvedDensity f₀ t) (gaussianRefMeasure ι B.TPlus) ∧
      ∫ y, B.evolvedDensity f₀ t y ∂(gaussianRefMeasure ι B.TPlus) = 1 := by
  obtain ⟨hρ_int, hρ_mass⟩ := B.integrable_evolvedRho_and_integral_eq_one hA₀ hX hf₀ ht
  have hwd := gaussianRefMeasure_eq_withDensity (ι := ι) B.TPlus_ne_zero
  have hm := (contDiff_gaussianRefDensity (ι := ι) B.TPlus).continuous.measurable.ennreal_ofReal
  have hlt : ∀ᵐ y ∂(volume : Measure (ι → ℝ)),
      ENNReal.ofReal (gaussianRefDensity ι B.TPlus y) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  constructor
  · rw [hwd, integrable_withDensity_iff hm hlt]
    refine hρ_int.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (gaussianRefDensity_nonneg B.TPlus y),
      B.evolvedDensity_mul_gaussianRefDensity]
  · rw [hwd, integral_withDensity_eq_integral_toReal_smul hm hlt, ← hρ_mass]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussianRefDensity_nonneg B.TPlus y), mul_comm,
      B.evolvedDensity_mul_gaussianRefDensity]

theorem BoundaryLangevinDiffusion.isProbabilityMeasure_evolvedMeasure
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 ≤ t) :
    IsProbabilityMeasure (B.evolvedMeasure f₀ t) := by
  obtain ⟨hf_int, hf_mass⟩ := B.integrable_evolvedDensity_and_integral_eq_one hA₀ hX hf₀ ht
  refine ⟨?_⟩
  rw [BoundaryLangevinDiffusion.evolvedMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_of_all _ fun y ↦ (B.evolvedDensity_pos hA₀ hX hf₀ ht y).le),
    hf_mass, ENNReal.ofReal_one]

theorem BoundaryLangevinDiffusion.evolvedMeasure_eq_volume_withDensity_evolvedRho
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 ≤ t) :
    B.evolvedMeasure f₀ t =
      (volume : Measure (ι → ℝ)).withDensity (fun y ↦ ENNReal.ofReal (B.evolvedRho f₀ t y)) := by
  rw [BoundaryLangevinDiffusion.evolvedMeasure_def,
    gaussianRefMeasure_eq_withDensity (ι := ι) B.TPlus_ne_zero,
    ← withDensity_mul (volume : Measure (ι → ℝ))
      (contDiff_gaussianRefDensity (ι := ι) B.TPlus).continuous.measurable.ennreal_ofReal
      (B.contDiff_evolvedDensity hA₀ hX hf₀ ht).continuous.measurable.ennreal_ofReal]
  congr 1 with y
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (gaussianRefDensity_nonneg B.TPlus y), mul_comm,
    B.evolvedDensity_mul_gaussianRefDensity]

end EvolvedDensities

end ProbabilityTheory
