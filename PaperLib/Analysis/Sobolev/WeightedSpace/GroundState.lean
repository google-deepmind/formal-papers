module

public import PaperLib.Analysis.Sobolev.WeightedSpace.Basic
public import PaperLib.Analysis.Sobolev.WeightedSpace.Local

import PaperLib.Analysis.Sobolev.Hardy.Operator
import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Truncation Density and the $\sqrt{w}$-Ground-State Bridge on `WeightedH1`

Two-sided Stampacchia clamping, smooth cutoff multiplication, norm density of bounded compactly
supported functions, local weighted Hardy integrability, and the $\sqrt{w}$-ground-state product
lift from `WeightedSobolev.WeightedH1 w (⊤ : Opens E)` into `TauCeti.W1p volume (⊤ : Opens E) 2`

## References

* A. Canale, *Multipolar potentials and weighted Hardy inequalities*, arXiv:2212.00835 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace WeightedSobolev

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Topology

section Helpers

private lemma max_min_eq_min_max {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    max a (min b t) = min (max t a) b := by simp only [max_def, min_def]; split_ifs <;> linarith

private lemma abs_max_min_le_abs {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (t : ℝ) :
    |max a (min b t)| ≤ |t| := abs_le.mpr
  ⟨le_max_of_le_right (le_min ((neg_nonpos.mpr (abs_nonneg t)).trans hb) (neg_abs_le t)),
    max_le (ha.trans (abs_nonneg t)) ((min_le_right b t).trans (le_abs_self t))⟩

private lemma tendsto_lp_of_ae {E F G ι : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {μ : Measure E} {l : Filter ι} [l.IsCountablyGenerated]
    {U : ι → Lp F 2 μ} {u : Lp F 2 μ} {f : ι → E → F} {bound : E → G} {C : ℝ≥0}
    (hf_ae : ∀ i, ⇑(U i) =ᵐ[μ] f i) (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hb : MemLp bound 2 μ) (hdom : ∀ i, ∀ᵐ x ∂μ, ‖f i x - u x‖ ≤ (C : ℝ) * ‖bound x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (u x))) : Tendsto U l (𝓝 u) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofNat_ne_top (Eventually.of_forall hf_meas)
    hb (C := C) (Eventually.of_forall fun i ↦ (hdom i).mono fun x hx ↦ ?_) hlim).congr
      fun i ↦ eLpNorm_congr_ae ((hf_ae i).mono fun x hx ↦ by rw [Pi.sub_apply, Pi.sub_apply, hx])
  have h := ENNReal.ofReal_le_ofReal hx
  rwa [ofReal_norm, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm] at h

private lemma cutoff_eq_one_grad_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {χ : E → ℝ} {s : Set E} (hs : s ⊆ interior (χ ⁻¹' {1})) {x : E}
    (hx : x ∈ s) : χ x = 1 ∧ ∇ χ x = 0 :=
  have hn : χ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds (hs hx)) fun _ hy ↦ interior_subset hy
  ⟨hn.eq_of_nhds, hn.gradient_eq.trans (gradient_fun_const x 1)⟩

private lemma ae_vol_of_weighted_top {E : Type*} [TopologicalSpace E] [MeasureSpace E] {w : E → ℝ}
    (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ x ∂volume, 0 < w x) {P : E → Prop}
    (h : ∀ᵐ x ∂(weightedLebesgue w).restrict (⊤ : Opens E), P x) : ∀ᵐ x ∂volume, P x :=
  (ae_weightedLebesgue_iff hw_meas hw_pos).mp
    (ae_mono (le_of_eq (by rw [Opens.coe_top, Measure.restrict_univ])) h)

end Helpers

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-! ### Local Stampacchia clamping on `HasWeakFDerivOn volume ⊤` -/

section WeakDerivClamp

/-- Two-sided Stampacchia chain rule on `(⊤ : Opens E)`. -/
theorem hasWeakFDerivOn_clamp_top {u : E → ℝ} {g : E → E}
    (hd : HasWeakFDerivOn volume (⊤ : Opens E) u (fun x ↦ innerSL ℝ (g x)))
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    HasWeakFDerivOn volume (⊤ : Opens E) (fun x ↦ max a (min b (u x)))
      ({x | a < u x ∧ u x < b}.indicator (fun x ↦ innerSL ℝ (g x))) := by
  have hu_loc : MemW1pLoc 1 (⊤ : Opens E) u := memW1pLoc_iff.mpr
    ⟨isLocallyMemLpOn_one_iff.mpr hd.locallyIntegrableOn, g, isLocallyMemLpOn_one_iff.mpr <|
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.locallyIntegrableOn_comp
        hd.locallyIntegrableOn_deriv).congr (Eventually.of_forall fun _ ↦ (InnerProductSpace.toDual
          ℝ E).symm_apply_apply _), hd⟩
  rw [hasWeakFDerivOn_iff_forall_isCompact_closure]; intro V hVc _
  obtain ⟨χ, hχ, _, hχ1, hχc, _⟩ := hVc.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  obtain ⟨w_cut, hwv, hwg⟩ := hu_loc.exists_w1p_top_contDiff_mul hχ hχc (subset_univ _)
  have hres : volume.restrict (V : Set E) ≤ volume.restrict ((⊤ : Opens E) : Set E) :=
    Measure.restrict_mono (subset_univ _) le_rfl
  have hχ_eq := fun x (hx : x ∈ (V : Set E)) ↦ cutoff_eq_one_grad_zero hχ1 (subset_closure hx)
  have hwv_V : ⇑(W1p.value w_cut) =ᵐ[volume.restrict (V : Set E)] u := by
    filter_upwards [ae_mono hres hwv, ae_restrict_mem V.isOpen.measurableSet] with x hv hxV
    rw [hv, (hχ_eq x hxV).1, one_mul]
  have hwg_V : ⇑(W1p.gradient w_cut) =ᵐ[volume.restrict (V : Set E)] g := by
    filter_upwards [ae_mono hres hwg, ae_mono hres (locWeakGrad_ae_eq_of_hasWeakFDerivOn hd),
      ae_restrict_mem V.isOpen.measurableSet] with x hg hlg hxV
    rw [hg, hlg, (hχ_eq x hxV).1, (hχ_eq x hxV).2, one_smul, smul_zero, add_zero]
  refine (((W1p.hasWeakFDerivOn (W1p.clamp ENNReal.one_ne_top ha hb w_cut)).mono
      (le_top : V ≤ ⊤)).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [ae_mono hres (W1p.value_clamp_ae ENNReal.one_ne_top ha hb w_cut), hwv_V]
      with x hcl hv; rw [hcl, hv, ← max_min_eq_min_max (ha.trans hb)]
  · filter_upwards [ae_mono hres (W1p.gradient_clamp_ae ENNReal.one_ne_top ha hb w_cut),
      hwv_V, hwg_V] with x hcl hv hg
    rw [hcl]; by_cases hx : a < u x ∧ u x < b <;> simp [hv, hx, hg]

/-- Gradient-representative form of `WeightedSobolev.hasWeakFDerivOn_clamp_top`. -/
theorem hasWeakFDerivOn_clamp_top_innerSL {u : E → ℝ} {g : E → E}
    (hd : HasWeakFDerivOn volume (⊤ : Opens E) u (fun x ↦ innerSL ℝ (g x)))
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    HasWeakFDerivOn volume (⊤ : Opens E) (fun x ↦ max a (min b (u x)))
      (fun x ↦ innerSL ℝ ({y | a < u y ∧ u y < b}.indicator g x)) :=
  (hasWeakFDerivOn_clamp_top hd ha hb).congr_ae_deriv
    (Eventually.of_forall fun x ↦ by by_cases hx : a < u x ∧ u x < b <;> simp [hx])

end WeakDerivClamp

/-! ### Two-sided Stampacchia clamping, smooth cutoffs, and density on `WeightedH1` -/

namespace WeightedH1

/-- Two-sided Stampacchia clamping `x ↦ max a (min b (u x))` on `WeightedH1 w (⊤ : Opens E)`. -/
def clamp {w : E → ℝ} (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ x ∂volume, 0 < w x)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (u : WeightedH1 w (⊤ : Opens E)) :
    WeightedH1 w (⊤ : Opens E) :=
  mkOfMemLp (fun x ↦ max a (min b (value u x)))
    ({x | a < value u x ∧ value u x < b}.indicator (gradient u))
    (MemLp.of_le (Lp.memLp (value u)) ((continuous_const.max
      (continuous_const.min continuous_id)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun _ ↦ by
        simpa only [Real.norm_eq_abs] using abs_max_min_le_abs ha hb _))
    (MemLp.of_le (Lp.memLp (gradient u)) ((Lp.aestronglyMeasurable (gradient u)).indicator₀
      ((Lp.aestronglyMeasurable (value u)).aemeasurable.nullMeasurable measurableSet_Ioo))
      (Eventually.of_forall fun x ↦ norm_indicator_le_norm_self _ x))
    (hasWeakFDerivOn_clamp_top_innerSL (u.hasWeakFDerivOn hw_meas (ae_restrict_of_ae hw_pos)) ha hb)

/-- Pointwise value of `WeightedH1.clamp` a.e. under `(weightedLebesgue w).restrict ⊤`. -/
theorem value_clamp_ae {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : WeightedH1 w (⊤ : Opens E)) :
    ⇑(value (clamp hw_meas hw_pos ha hb u)) =ᵐ[(weightedLebesgue w).restrict (⊤ : Opens E)]
      fun x ↦ max a (min b (value u x)) := value_mkOfMemLp_ae _ _ _ _ _

/-- Pointwise value of `WeightedH1.clamp` a.e. with respect to `volume`. -/
theorem value_clamp_ae_volume {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : WeightedH1 w (⊤ : Opens E)) :
    ⇑(value (clamp hw_meas hw_pos ha hb u)) =ᵐ[volume] fun x ↦ max a (min b (value u x)) :=
  ae_vol_of_weighted_top hw_meas hw_pos (value_clamp_ae hw_meas hw_pos ha hb u)

/-- Weak gradient of `WeightedH1.clamp` a.e. under `(weightedLebesgue w).restrict ⊤`. -/
theorem gradient_clamp_ae {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : WeightedH1 w (⊤ : Opens E)) :
    ⇑(gradient (clamp hw_meas hw_pos ha hb u)) =ᵐ[(weightedLebesgue w).restrict (⊤ : Opens E)]
      {x | a < value u x ∧ value u x < b}.indicator (gradient u) :=
  gradient_mkOfMemLp_ae _ _ _ _ _

/-- Clamping at thresholds `0` and `0` maps every `u : WeightedH1 w (⊤ : Opens E)` to `0`. -/
@[simp, grind =] theorem clamp_zero_zero {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) (u : WeightedH1 w (⊤ : Opens E)) :
    clamp hw_meas hw_pos (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) u = 0 :=
  ext_value hw_meas (ae_restrict_of_ae hw_pos) <| Lp.ext <| by
    filter_upwards [value_clamp_ae hw_meas hw_pos (le_refl 0) (le_refl 0) u,
      Lp.coeFn_zero ℝ 2 ((weightedLebesgue w).restrict (⊤ : Opens E))] with x h1 h2
    simp only [value_zero, Pi.zero_apply] at h2 ⊢; rw [h1, h2, max_eq_left (min_le_left _ _)]

/-- Two-sided Stampacchia clamping is a norm contraction on `WeightedH1 w (⊤ : Opens E)`. -/
theorem norm_clamp_le {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : WeightedH1 w (⊤ : Opens E)) : ‖clamp hw_meas hw_pos ha hb u‖ ≤ ‖u‖ := by
  have hv : ‖value (clamp hw_meas hw_pos ha hb u)‖ ≤ ‖value u‖ := Lp.norm_le_norm_of_ae_le
    ((value_clamp_ae hw_meas hw_pos ha hb u).mono fun _ hx ↦ by
      rw [hx, Real.norm_eq_abs, Real.norm_eq_abs]; exact abs_max_min_le_abs ha hb _)
  have hg : ‖gradient (clamp hw_meas hw_pos ha hb u)‖ ≤ ‖gradient u‖ := Lp.norm_le_norm_of_ae_le
    ((gradient_clamp_ae hw_meas hw_pos ha hb u).mono fun x hx ↦
      hx ▸ norm_indicator_le_norm_self _ x)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    u.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hv 2) (pow_le_pow_left₀ (norm_nonneg _) hg 2)

/-- Continuous-threshold clamping convergence `T_{-M, M}(u) → u` in `WeightedH1 w ⊤`. -/
theorem tendsto_clamp_atTop {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) (u : WeightedH1 w (⊤ : Opens E)) :
    Tendsto (fun M : ℝ ↦ clamp hw_meas hw_pos (neg_nonpos.mpr (le_max_right M 0))
      (le_max_right M 0) u) atTop (𝓝 u) := by
  rw [tendsto_iff_value_gradient]
  have hM (x : E) : ∀ᶠ M in atTop, |value u x| < max M 0 :=
    (eventually_gt_atTop |value u x|).mono fun _ h ↦ h.trans_le (le_max_left _ 0)
  refine ⟨tendsto_lp_of_ae (f := fun M x ↦ max (-(max M 0)) (min (max M 0) (value u x)))
    (bound := ⇑(value u)) (C := 2) (fun _ ↦ value_clamp_ae hw_meas hw_pos _ _ u) (fun _ ↦
      (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (value u))) (Lp.memLp _) (fun M ↦ Eventually.of_forall fun x ↦ by
      have := abs_max_min_le_abs (neg_nonpos.mpr (le_max_right M 0)) (le_max_right M 0) (value u x)
      refine (norm_sub_le _ _).trans ?_; simp only [Real.norm_eq_abs, NNReal.coe_ofNat]; linarith)
    (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| (hM x).mono fun _ h ↦ by
      have := abs_lt.mp h; simp [this.1.le, this.2.le]),
    tendsto_lp_of_ae (f := fun M ↦ {x | -(max M 0) < value u x ∧ value u x < max M 0}.indicator
      (gradient u)) (bound := ⇑(gradient u)) (C := 1) (fun _ ↦ gradient_clamp_ae hw_meas hw_pos
        _ _ u) (fun _ ↦ (Lp.aestronglyMeasurable (gradient u)).indicator₀
          ((Lp.aestronglyMeasurable (value u)).aemeasurable.nullMeasurable measurableSet_Ioo))
      (Lp.memLp _) (fun M ↦ Eventually.of_forall fun x ↦ by
        rw [NNReal.coe_one, one_mul, Set.indicator_apply]; split_ifs <;> simp)
    (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| (hM x).mono fun M h ↦
      (indicator_of_mem (s := {y | -(max M 0) < value u y ∧ value u y < max M 0})
        (abs_lt.mp h) _).symm)⟩

/-- Discrete-threshold clamping convergence `T_{-k, k}(u) → u` in `WeightedH1 w ⊤`. -/
theorem tendsto_clamp_nat_atTop {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) (u : WeightedH1 w (⊤ : Opens E)) :
    Tendsto (fun k : ℕ ↦ clamp hw_meas hw_pos (neg_nonpos.mpr (Nat.cast_nonneg k))
      (Nat.cast_nonneg k) u) atTop (𝓝 u) :=
  ((tendsto_clamp_atTop hw_meas hw_pos u).comp tendsto_natCast_atTop_atTop).congr fun k ↦
    ext_value hw_meas (ae_restrict_of_ae hw_pos) (Lp.ext <| by
      filter_upwards [value_clamp_ae hw_meas hw_pos _ _ u, value_clamp_ae hw_meas hw_pos
        (neg_nonpos.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg k) u] with x h1 h2
      simp only [Function.comp_apply] at h1 ⊢; rw [h1, h2, max_eq_left (Nat.cast_nonneg k)])

/-- Multiply `u : WeightedH1 w Ω` by a smooth function `θ` with bounded value and gradient. -/
def contDiffSMul {w : E → ℝ} {Ω : Opens E} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < w x) (θ : E → ℝ) (hθ : ContDiff ℝ ∞ θ)
    {A B : ℝ} (hθA : ∀ x, |θ x| ≤ A) (hθB : ∀ x, ‖∇ θ x‖ ≤ B) (u : WeightedH1 w Ω) :
    WeightedH1 w Ω :=
  mkOfMemLp (fun x ↦ θ x * value u x) (fun x ↦ θ x • gradient u x + value u x • ∇ θ x)
    (MemLp.of_le_mul (c := A) (Lp.memLp (value u)) (hθ.continuous.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (value u))) (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right (hθA x) (abs_nonneg _)))
    ((MemLp.of_le_mul (c := A) (Lp.memLp (gradient u)) (hθ.continuous.aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable (gradient u))) (Eventually.of_forall fun x ↦ by
          simpa [norm_smul, Real.norm_eq_abs] using
            mul_le_mul_of_nonneg_right (hθA x) (norm_nonneg (gradient u x)))).add
      (MemLp.of_le_mul (c := B) (Lp.memLp (value u)) ((Lp.aestronglyMeasurable (value u)).smul
          (ContDiff.continuous_gradient hθ (by simp)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_comm B]
          exact mul_le_mul_of_nonneg_left (hθB x) (abs_nonneg (value u x)))))
    (by simpa only [smul_eq_mul] using (u.hasWeakFDerivOn hw_meas hw_pos).contDiff_smul_gradient hθ)

/-- Value component of `WeightedH1.contDiffSMul` a.e. under `(weightedLebesgue w).restrict Ω`. -/
theorem value_contDiffSMul_ae {w : E → ℝ} {Ω : Opens E} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < w x) (θ : E → ℝ) (hθ : ContDiff ℝ ∞ θ)
    {A B : ℝ} (hθA : ∀ x, |θ x| ≤ A) (hθB : ∀ x, ‖∇ θ x‖ ≤ B) (u : WeightedH1 w Ω) :
    ⇑(value (contDiffSMul hw_meas hw_pos θ hθ hθA hθB u)) =ᵐ[(weightedLebesgue w).restrict Ω]
      fun x ↦ θ x * value u x := value_mkOfMemLp_ae _ _ _ _ _

/-- Weak gradient of `WeightedH1.contDiffSMul` a.e. under `(weightedLebesgue w).restrict Ω`. -/
theorem gradient_contDiffSMul_ae {w : E → ℝ} {Ω : Opens E} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < w x) (θ : E → ℝ) (hθ : ContDiff ℝ ∞ θ)
    {A B : ℝ} (hθA : ∀ x, |θ x| ≤ A) (hθB : ∀ x, ‖∇ θ x‖ ≤ B) (u : WeightedH1 w Ω) :
    ⇑(gradient (contDiffSMul hw_meas hw_pos θ hθ hθA hθB u)) =ᵐ[(weightedLebesgue w).restrict Ω]
      fun x ↦ θ x • gradient u x + value u x • ∇ θ x := gradient_mkOfMemLp_ae _ _ _ _ _

private lemma tendsto_cutoff_contDiffSMul {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) {θ : ℕ → E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hθ_sm : ∀ n, ContDiff ℝ ∞ (θ n)) (hθ_abs : ∀ n x, |θ n x| ≤ 1)
    (hθ_grad : ∀ n x, ‖∇ (θ n) x‖ ≤ C)
    (hθ_ev1 : ∀ (n : ℕ) (x : E), ‖x‖ < (n : ℝ) + 1 → θ n =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ))
    (u : WeightedH1 w (⊤ : Opens E)) :
    Tendsto (fun n : ℕ ↦ contDiffSMul hw_meas (ae_restrict_of_ae hw_pos) (θ n) (hθ_sm n)
      (hθ_abs n) (hθ_grad n) u) atTop (𝓝 u) := by
  set J : Sobolev1JetLp (weightedLebesgue w) (⊤ : Opens E) 2 := subtypeₗᵢ u
  have hsub : ∀ n x, |θ n x - 1| ≤ 2 :=
    fun n x ↦ (abs_sub (θ n x) 1).trans (by linarith [hθ_abs n x, (abs_one : |(1 : ℝ)| = 1)])
  rw [tendsto_iff_value_gradient]
  refine ⟨tendsto_lp_of_ae (f := fun n x ↦ θ n x * value u x) (bound := ⇑(value u)) (C := 2)
    (fun n ↦ value_contDiffSMul_ae hw_meas (ae_restrict_of_ae hw_pos) _ _ _ _ u)
    (fun n ↦ (hθ_sm n).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (value u)))
    (Lp.memLp _) (fun n ↦ Eventually.of_forall fun x ↦ by
      rw [show θ n x * value u x - value u x = (θ n x - 1) * value u x by ring, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, NNReal.coe_ofNat]; exact mul_le_mul_of_nonneg_right (hsub n x)
        (abs_nonneg _)) (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <|
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖).mono fun n hn ↦ by
        simp [(hθ_ev1 n x (by linarith)).eq_of_nhds]),
    tendsto_lp_of_ae (f := fun n x ↦ θ n x • gradient u x + value u x • ∇ (θ n) x)
    (bound := ⇑J) (C := NNReal.mk (2 + C) (by linarith)) (fun n ↦ gradient_contDiffSMul_ae hw_meas
      (ae_restrict_of_ae hw_pos) _ _ _ _ u)
    (fun n ↦ ((hθ_sm n).continuous.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable (gradient u))).add ((Lp.aestronglyMeasurable (value u)).smul
        (ContDiff.continuous_gradient (hθ_sm n) (by simp)).aestronglyMeasurable)) (Lp.memLp J)
    (fun n ↦ ?_) (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <|
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖).mono fun n hn ↦ by
        have hev := hθ_ev1 n x (by linarith)
        simp [hev.eq_of_nhds, hev.gradient_eq.trans (gradient_fun_const x 1)])⟩
  filter_upwards [Sobolev1JetLp.value_apply_ae J, Sobolev1JetLp.gradient_apply_ae J] with x hv hg
  rw [value_subtypeₗᵢ] at hv; rw [gradient_subtypeₗᵢ] at hg
  rw [show θ n x • gradient u x + value u x • ∇ (θ n) x - gradient u x = (θ n x - 1) • gradient u x
    + value u x • ∇ (θ n) x by simp only [sub_smul, one_smul]; abel, NNReal.coe_mk]
  refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq (add_mul 2 C ‖J x‖).symm)
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (hsub n x)
      (by rw [hg]; exact WithLp.norm_snd_le ℝ (J x)) (norm_nonneg _) zero_le_two
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]; exact mul_le_mul (hθ_grad n x)
      (by simpa [Real.norm_eq_abs, hv] using WithLp.norm_fst_le ℝ (J x)) (abs_nonneg _) hC

/-- Norm density of bounded compactly supported functions in `WeightedH1 w (⊤ : Opens E)`. -/
theorem exists_bdd_compactSupport_approx {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) (u : WeightedH1 w (⊤ : Opens E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : WeightedH1 w (⊤ : Opens E)) (M : ℝ) (K : Set E), 0 ≤ M ∧ IsCompact K ∧
      (∀ᵐ x ∂volume, |value v x| ≤ M) ∧
      (∀ᵐ x ∂volume, x ∉ K → value v x = 0 ∧ gradient v x = 0) ∧ ‖u - v‖ < ε := by
  obtain ⟨k, hk⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_clamp_nat_atTop hw_meas hw_pos u)).eventually (gt_mem_nhds (half_pos hε))).exists
  set u_k := clamp hw_meas hw_pos (neg_nonpos.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg k) u
  obtain ⟨C, hC0, hC_cut⟩ := exists_cutoff_fderiv_bound (E := E)
  choose θ _ hθ_sm hθ_01 hθ_1 hθ_0 hθ_fd hθ_bd _ _ using
    fun n : ℕ ↦ hC_cut (0 : E) ((n : ℝ) + 1) (by positivity)
  have hθ_abs : ∀ n x, |θ n x| ≤ 1 := fun n x ↦ (abs_of_nonneg (hθ_01 n x).1).symm ▸ (hθ_01 n x).2
  have hθ_grad : ∀ n x, ‖∇ (θ n) x‖ ≤ C := fun n x ↦ by
    rw [norm_gradient_eq_norm_fderiv, (hθ_fd n x).fderiv]
    exact (hθ_bd n x).trans (mul_le_of_le_one_right hC0 (inv_le_one_of_one_le₀ (by linarith)))
  obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_cutoff_contDiffSMul hw_meas
    hw_pos hC0 (fun m ↦ hθ_sm m ⊤) hθ_abs hθ_grad (fun m x hx ↦ Filter.eventually_of_mem
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)) fun y hy ↦ hθ_1 m y
        (ball_subset_closedBall hy)) u_k)).eventually (gt_mem_nhds (half_pos hε))).exists
  let v := contDiffSMul hw_meas (ae_restrict_of_ae hw_pos) (θ n) (hθ_sm n ⊤)
    (hθ_abs n) (hθ_grad n) u_k
  have hv_val := ae_vol_of_weighted_top hw_meas hw_pos (value_contDiffSMul_ae hw_meas
    (ae_restrict_of_ae hw_pos) _ (hθ_sm n ⊤) (hθ_abs n) (hθ_grad n) u_k)
  refine ⟨v, (k : ℝ), closedBall (0 : E) (2 * ((n : ℝ) + 1)), Nat.cast_nonneg k,
    isCompact_closedBall _ _, ?_, ?_, (norm_sub_le_norm_sub_add_norm_sub u u_k v).trans_lt
      (by linarith [norm_sub_rev u u_k, norm_sub_rev u_k v])⟩
  · filter_upwards [hv_val, value_clamp_ae_volume hw_meas hw_pos
      (neg_nonpos.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg k) u] with x hv huk
    rw [hv, huk, abs_mul]; exact (mul_le_mul (hθ_abs n x) (abs_le.mpr ⟨le_max_left _ _,
      max_le (neg_le_self (Nat.cast_nonneg k)) (min_le_left _ _)⟩)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · filter_upwards [hv_val, ae_vol_of_weighted_top hw_meas hw_pos (gradient_contDiffSMul_ae hw_meas
      (ae_restrict_of_ae hw_pos) _ (hθ_sm n ⊤) (hθ_abs n) (hθ_grad n) u_k)] with x hv hg hxK
    have hev : θ n =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
      (isClosed_closedBall.isOpen_compl.mem_nhds
        (by simpa only [mem_compl_iff, mem_closedBall] using hxK))
      fun y hy ↦ hθ_0 n y (by simpa only [mem_compl_iff, mem_closedBall, not_le] using hy)
    exact ⟨by rw [hv, hev.eq_of_nhds, zero_mul], by rw [hg, hev.eq_of_nhds,
      hev.gradient_eq.trans (gradient_fun_const x 0), zero_smul, smul_zero, add_zero]⟩

/-- Sequential norm density of bounded compactly supported elements in `WeightedH1 w ⊤`. -/
theorem exists_seq_bdd_compactSupport_tendsto {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) (u : WeightedH1 w (⊤ : Opens E)) :
    ∃ (v : ℕ → WeightedH1 w (⊤ : Opens E)) (M : ℕ → ℝ) (K : ℕ → Set E),
      (∀ n, 0 ≤ M n) ∧ (∀ n, IsCompact (K n)) ∧ (∀ n, ∀ᵐ x ∂volume, |value (v n) x| ≤ M n) ∧
      (∀ n, ∀ᵐ x ∂volume, x ∉ K n → value (v n) x = 0 ∧ gradient (v n) x = 0) ∧
      Tendsto v atTop (𝓝 u) := by
  choose v M K hM0 hK hbdd hsupp hdist using fun n : ℕ ↦ exists_bdd_compactSupport_approx
    hw_meas hw_pos u (inv_pos.mpr (by positivity : (0 : ℝ) < n + 1))
  exact ⟨v, M, K, hM0, hK, hbdd, hsupp, tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by rw [norm_sub_rev]; exact (hdist n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _)⟩

end WeightedH1

/-! ### Local weighted Hardy integrability and vanishing ball averages -/

section WeightedHardyLocal

/-- Under `3 ≤ Module.finrank ℝ E`, `w ≥ 0` a.e., and `√w ∈ W^{1,2}_loc(E)`, the kernel
`x ↦ w x / ‖x - x₀‖ ^ 2` is locally integrable on `E`. -/
theorem locallyIntegrable_div_norm_sub_sq_of_memW1pLoc_sqrt {w : E → ℝ}
    (hw_nonneg : ∀ᵐ x ∂volume, 0 ≤ w x) (hw_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(w x)))
    (hdim : 3 ≤ Module.finrank ℝ E) (x₀ : E) :
    LocallyIntegrable (fun x ↦ w x / ‖x - x₀‖ ^ 2) volume := by
  rw [← isLocallyMemLpOn_one_top_iff, isLocallyMemLpOn_top_iff]; intro K hK
  rw [memLp_one_iff_integrable]
  obtain ⟨χ, hχ, _, hχ1, hχc, _⟩ := hK.exists_contDiff_cutoff isOpen_univ (subset_univ K)
  obtain ⟨u_cut, huv, _⟩ := hw_sqrt.exists_w1p_top_contDiff_mul hχ hχc (subset_univ _)
  have hpn : (2 : ℝ≥0∞).toReal < (Module.finrank ℝ E : ℝ) := by
    rw [ENNReal.toReal_ofNat]; linarith [(Nat.ofNat_le_cast (α := ℝ)).mpr hdim]
  have huv' : ⇑(W1p.value u_cut) =ᵐ[volume] fun x ↦ χ x * √(w x) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using huv
  refine ((W1p.memLp_value_div_norm_sub x₀ ENNReal.ofNat_ne_top hpn (W1p.mem_w1p0Submodule_top
    ENNReal.ofNat_ne_top u_cut)).mono_measure (by simp)).integrable_sq.integrableOn.congr_fun_ae ?_
  filter_upwards [ae_restrict_of_ae huv', ae_restrict_of_ae hw_nonneg,
    ae_restrict_mem hK.isClosed.measurableSet] with x hv hn hxK
  rw [hv, interior_subset (hχ1 hxK), one_mul, div_pow, Real.sq_sqrt hn]

/-- Under `3 ≤ Module.finrank ℝ E`, `w ≥ 0` a.e., and `√w ∈ W^{1,2}_loc(E)`, normalized ball
averages `δ⁻² ∫_{B(x₀, δ)} w(x) dx → 0` as `δ → 0⁺`. -/
theorem tendsto_inv_sq_mul_setIntegral_ball_of_memW1pLoc_sqrt {w : E → ℝ}
    (hw_nonneg : ∀ᵐ x ∂volume, 0 ≤ w x) (hw_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(w x)))
    (hdim : 3 ≤ Module.finrank ℝ E) (x₀ : E) :
    Tendsto (fun δ : ℝ ↦ δ⁻¹ ^ 2 * ∫ x in ball x₀ δ, w x ∂volume) (𝓝[>] 0) (𝓝 0) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  set F : E → ℝ := fun x ↦ w x / ‖x - x₀‖ ^ 2
  have hF1 : IntegrableOn F (ball x₀ 1) volume :=
    ((locallyIntegrable_div_norm_sub_sq_of_memW1pLoc_sqrt hw_nonneg hw_sqrt hdim
      x₀).integrableOn_isCompact (isCompact_closedBall x₀ 1)).mono_set ball_subset_closedBall
  have hFi := hF1.integrable_indicator measurableSet_ball
  have hw1 : IntegrableOn w (closedBall x₀ 1) volume := ((isLocallyMemLpOn_top_iff.mp
    hw_sqrt.isLocallyMemLpOn _ (isCompact_closedBall x₀ 1)).integrable_sq).congr
    ((ae_restrict_of_ae hw_nonneg).mono fun _ hx ↦ Real.sq_sqrt hx)
  have hne : ∀ᵐ x ∂(volume : Measure E), x ≠ x₀ := by rw [ae_iff]; simp [measure_singleton]
  have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hind {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
      (ball x₀ δ).indicator F = (ball x₀ δ).indicator ((ball x₀ 1).indicator F) := funext fun x ↦
    by by_cases hx : x ∈ ball x₀ δ <;> simp [hx, fun h ↦ ball_subset_ball hδ.2.le h]
  have hlim : Tendsto (fun δ : ℝ ↦ ∫ x, (ball x₀ δ).indicator F x ∂volume) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_integral_filter_of_dominated_convergence (bound := fun x ↦ ‖(ball x₀ 1).indicator F x‖)
      (Filter.eventually_of_mem hI fun δ hδ ↦ (hind hδ) ▸ hFi.aestronglyMeasurable.indicator
        measurableSet_ball) (Filter.eventually_of_mem hI fun δ hδ ↦ Eventually.of_forall fun x ↦ by
        rw [hind hδ]; exact norm_indicator_le_norm_self _ x) hFi.norm (hne.mono fun x hx ↦
        tendsto_const_nhds.congr' <| Filter.eventually_of_mem (Ioo_mem_nhdsGT (norm_sub_pos_iff.mpr
          hx)) fun δ hδ ↦ (indicator_of_notMem (by rw [mem_ball, dist_eq_norm, not_lt]; exact
          hδ.2.le) F).symm)).trans (by simp)
  refine squeeze_zero' (Eventually.of_forall fun δ ↦ mul_nonneg (sq_nonneg _)
      (integral_nonneg_of_ae (ae_restrict_of_ae hw_nonneg)))
    (Filter.eventually_of_mem hI fun δ hδ ↦ ?_) hlim
  rw [← integral_const_mul, ← integral_indicator measurableSet_ball]
  refine integral_mono_ae (IntegrableOn.integrable_indicator ((hw1.mono_set ((ball_subset_ball
      hδ.2.le).trans ball_subset_closedBall)).const_mul (δ⁻¹ ^ 2)) measurableSet_ball)
    ((hF1.mono_set (ball_subset_ball hδ.2.le)).integrable_indicator measurableSet_ball) ?_
  filter_upwards [hw_nonneg, hne] with x hx_nn hx_ne
  by_cases hx : x ∈ ball x₀ δ
  · have hpos : 0 < ‖x - x₀‖ := norm_sub_pos_iff.mpr hx_ne
    rw [indicator_of_mem hx, indicator_of_mem hx, inv_pow, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left hx_nn (pow_pos hpos 2)
      (pow_le_pow_left₀ hpos.le (by simpa [mem_ball, dist_eq_norm] using hx : ‖x - x₀‖ < δ).le 2)
  · simp [indicator_of_notMem hx]

end WeightedHardyLocal

/-! ### Ground-state `√w`-product lift into `W1p volume ⊤ 2` -/

namespace WeightedH1

/-- If `u : WeightedH1 w ⊤` vanishes a.e. outside closed `K`, then `∇u = 0` a.e. outside `K`. -/
theorem gradient_ae_eq_zero_top_of_isClosed {w : E → ℝ} {K : Set E}
    (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ x ∂volume, 0 < w x) (hK : IsClosed K)
    {u : WeightedH1 w (⊤ : Opens E)} (hu : ∀ᵐ x ∂volume, x ∉ K → value u x = 0) :
    ∀ᵐ x ∂volume, x ∉ K → gradient u x = 0 := by
  set V : Opens E := ⟨((⊤ : Opens E) : Set E) \ K, (⊤ : Opens E).isOpen.sdiff hK⟩
  have hderiv := ((u.hasWeakFDerivOn hw_meas (ae_restrict_of_ae hw_pos)).mono
    Set.sdiff_subset).ae_eq (hasWeakFDerivOn_zero.congr_ae (((ae_restrict_iff'
      V.isOpen.measurableSet).mpr (hu.mono fun _ hx hxV ↦ hx hxV.2)).mono fun _ h ↦ h.symm))
  exact ((ae_restrict_iff' V.isOpen.measurableSet).mp (hderiv.mono fun _ hx ↦ innerSL_inj.mp
    (hx.trans (map_zero _).symm))).mono fun _ hx hxK ↦ hx ⟨trivial, hxK⟩

private lemma aestronglyMeasurable_vol {F : Type*} [NormedAddCommGroup F] {w : E → ℝ}
    (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ x ∂volume, 0 < w x) {f : E → F}
    (hf : AEStronglyMeasurable f ((weightedLebesgue w).restrict (⊤ : Opens E))) :
    AEStronglyMeasurable f volume :=
  (hf.mono_measure (le_of_eq (by rw [Opens.coe_top, Measure.restrict_univ]))).mono_ac (.mk
    fun _ _ hs ↦ by rwa [measure_eq_zero_iff_ae_notMem, ← ae_weightedLebesgue_iff hw_meas hw_pos,
      ← measure_eq_zero_iff_ae_notMem])

private lemma memLp_vol_smul_sqrt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : E → ℝ}
    (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ x ∂volume, 0 < w x) {f : E → F}
    (hf : MemLp f 2 ((weightedLebesgue w).restrict (⊤ : Opens E))) :
    MemLp (fun x ↦ √(w x) • f x) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (hw_meas.sqrt.aestronglyMeasurable.smul
    (aestronglyMeasurable_vol hw_meas hw_pos hf.aestronglyMeasurable))).mpr
    (((integrable_weightedLebesgue_iff hw_meas.aestronglyMeasurable (hw_pos.mono fun _ h ↦ h.le)).mp
      ((hf.mono_measure (le_of_eq (by rw [Opens.coe_top,
        Measure.restrict_univ]))).integrable_norm_pow two_ne_zero)).congr (hw_pos.mono fun x hx ↦
      by simp [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hx.le]))

private lemma memLp_mulSqrt_val {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) (ψ : WeightedH1 w (⊤ : Opens E)) :
    MemLp (fun x ↦ value ψ x * √(w x)) 2 (volume.restrict (⊤ : Opens E)) :=
  ((memLp_vol_smul_sqrt hw_meas hw_pos (Lp.memLp (value ψ))).ae_eq
    (Eventually.of_forall fun _ ↦ mul_comm _ _)).mono_measure (by simp)

private lemma memLp_psi_smul_locWeakGrad_sqrt {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) (hw_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(w x)))
    (ψ : WeightedH1 w (⊤ : Opens E)) {M : ℝ} (hψ_bdd : ∀ᵐ x ∂volume, |value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hψ_supp : ∀ᵐ x ∂volume, x ∉ K → value ψ x = 0) :
    MemLp (fun x ↦ value ψ x • locWeakGrad (⊤ : Opens E) (fun y ↦ √(w y)) x) 2 volume := by
  have hgK : MemLp (K.indicator (locWeakGrad (⊤ : Opens E) (fun y ↦ √(w y)))) 2 volume :=
    (memLp_indicator_iff_restrict hK.isClosed.measurableSet.nullMeasurableSet).mpr
      (isLocallyMemLpOn_top_iff.mp hw_sqrt.isLocallyMemLpOn_locWeakGrad K hK)
  refine (MemLp.of_le_mul (c := M) hgK ((aestronglyMeasurable_vol hw_meas hw_pos
    (Lp.aestronglyMeasurable (value ψ))).smul hgK.aestronglyMeasurable) (hψ_bdd.mono fun x hx ↦ by
      simpa [norm_smul, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_right hx (norm_nonneg _))).ae_eq
    (hψ_supp.mono fun x hx ↦ by by_cases hxK : x ∈ K <;> [simp [hxK]; simp [hxK, hx hxK]])

private lemma memLp_mulSqrt_gradient {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) (hw_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(w x)))
    (ψ : WeightedH1 w (⊤ : Opens E)) {M : ℝ} (hψ_bdd : ∀ᵐ x ∂volume, |value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hψ_supp : ∀ᵐ x ∂volume, x ∉ K → value ψ x = 0) :
    MemLp (fun x ↦ √(w x) • gradient ψ x + value ψ x •
      locWeakGrad (⊤ : Opens E) (fun y ↦ √(w y)) x) 2 (volume.restrict (⊤ : Opens E)) :=
  ((memLp_vol_smul_sqrt hw_meas hw_pos (Lp.memLp (gradient ψ))).add
    (memLp_psi_smul_locWeakGrad_sqrt hw_meas hw_pos hw_sqrt ψ hψ_bdd hK hψ_supp)).mono_measure
    (by simp)

private lemma tendsto_int_bdd_mul {b : ℕ → E → ℝ} {b₀ g : E → ℝ} {C : ℝ} (hi : Integrable g volume)
    (hb_meas : ∀ j, AEStronglyMeasurable (b j) volume) (hb_bdd : ∀ j x, |b j x| ≤ C)
    (hb_lim : ∀ᵐ x ∂volume, Tendsto (fun j ↦ b j x) atTop (𝓝 (b₀ x))) :
    Tendsto (fun j ↦ ∫ x, b j x * g x ∂volume) atTop (𝓝 (∫ x, b₀ x * g x ∂volume)) :=
  tendsto_integral_of_dominated_convergence (fun x ↦ C * |g x|)
    (fun j ↦ (hb_meas j).mul hi.aestronglyMeasurable) (hi.norm.const_mul C)
    (fun j ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hb_bdd j x) (abs_nonneg _))
    (hb_lim.mono fun x hx ↦ hx.mul_const (g x))

private lemma exists_smooth_clamp_mollified_seq (W_σ : W1p volume (⊤ : Opens E) 2)
    {L : ℝ} (hL : 0 < L) (hWσ_nn : ∀ᵐ x ∂volume, 0 ≤ W1p.value W_σ x) :
    ∃ σ_seq : ℕ → E → ℝ, (∀ j, ContDiff ℝ ∞ (σ_seq j)) ∧
      (∀ j x, 0 ≤ σ_seq j x ∧ σ_seq j x ≤ L) ∧
      (∀ᵐ x ∂volume, Tendsto (fun j ↦ σ_seq j x) atTop (𝓝 (min (W1p.value W_σ x) L))) ∧
      (∀ {a : E → ℝ}, MemLp a 2 volume → ∀ e : E, Tendsto (fun j ↦ ∫ x, a x * ⟪∇ (σ_seq j) x, e⟫_ℝ)
        atTop (𝓝 (∫ x, a x *
          ⟪{y | W1p.value W_σ y < L}.indicator (⇑(W1p.gradient W_σ)) x, e⟫_ℝ))) := by
  have htop : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by simp
  have : ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)).IsAddHaarMeasure :=
    htop ▸ inferInstance
  set f_L := fun x ↦ max 0 (min (W1p.value W_σ x) L)
  set W_L := W1p.clamp ENNReal.ofNat_ne_top (by norm_num : (-1 : ℝ) ≤ 0) hL.le W_σ
  have hWL_val : ⇑(W1p.value W_L) =ᵐ[volume] f_L := by
    filter_upwards [ae_mono htop.symm.le (W1p.value_clamp_ae ENNReal.ofNat_ne_top _ hL.le W_σ),
      hWσ_nn] with x hx hnn
    dsimp only [f_L]; rw [hx, max_eq_left (by linarith), max_eq_right (le_min hnn hL.le)]
  have hWL_grad : ⇑(W1p.gradient W_L) =ᵐ[volume]
      {y | W1p.value W_σ y < L}.indicator (⇑(W1p.gradient W_σ)) := by
    filter_upwards [ae_mono htop.symm.le (W1p.gradient_clamp_ae ENNReal.ofNat_ne_top _ hL.le W_σ),
      hWσ_nn] with x hx hnn
    rw [hx]; by_cases hlt : W1p.value W_σ x < L
    · simp [hlt, (by norm_num : (-1 : ℝ) < 0).trans_le hnn]
    · simp [hlt]
  have hf_L_mem := ((Lp.memLp (W1p.value W_L)).mono_measure htop.symm.le).ae_eq hWL_val
  let ρ : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨(((k : ℝ) + 1)⁻¹) / 2, ((k : ℝ) + 1)⁻¹, by positivity, half_lt_self (by positivity)⟩
  set raw := fun k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f_L
  have hraw_sm : ∀ k, ContDiff ℝ ∞ (raw k) := fun k ↦ (ρ k).hasCompactSupport_normed
    |>.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (ρ k).contDiff_normed
      (hf_L_mem.locallyIntegrable one_le_two)
  have hraw_bd : ∀ k x, 0 ≤ raw k x ∧ raw k x ≤ L := fun k x ↦ by
    simp only [raw, convolution_lsmul, smul_eq_mul]
    refine ⟨integral_nonneg fun t ↦ mul_nonneg ((ρ k).nonneg_normed t) (le_max_left _ _), ?_⟩
    by_cases hi : Integrable (fun t ↦ (ρ k).normed volume t * f_L (x - t)) volume
    · exact (integral_mono hi ((ρ k).integrable_normed.mul_const L) fun t ↦
        mul_le_mul_of_nonneg_left (max_le hL.le (min_le_right _ _))
          ((ρ k).nonneg_normed t)).trans_eq
        (by rw [integral_mul_const, (ρ k).integral_normed, one_mul])
    · rw [integral_undef hi]; exact hL.le
  set U := fun k ↦ W1p.normedBumpL ENNReal.ofNat_ne_top (ρ k) W_L
  have hf_L_top := hf_L_mem.mono_measure htop.le
  have hU_val : ∀ k, ⇑(W1p.value (U k)) =ᵐ[volume] raw k := fun k ↦ by
    rw [show U k = W1p.normedBumpL ENNReal.ofNat_ne_top (ρ k) W_L from rfl,
      W1p.value_normedBumpL ENNReal.ofNat_ne_top (ρ k) W_L, show W1p.value W_L = hf_L_top.toLp f_L
        from Lp.ext (ae_mono htop.le
          (hWL_val.trans (ae_mono htop.symm.le hf_L_top.coeFn_toLp.symm)))]
    filter_upwards [ae_mono htop.symm.le (normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top
      (ρ k) hf_L_top)] with x hx; rw [hx]; simp only [raw, Opens.coe_top, Measure.restrict_univ]
  have hU_grad : ∀ k, ⇑(W1p.gradient (U k)) =ᵐ[volume] ∇ (raw k) := fun k ↦ ae_mono htop.symm.le <|
    (((W1p.hasWeakFDerivOn (U k)).congr_ae (ae_mono htop.le (hU_val k))).ae_eq
      (hasWeakFDerivOn_gradient_of_contDiffOn ((hraw_sm k).of_le (by simp)).contDiffOn)).mono
      fun _ hx ↦ innerSL_inj.mp hx
  have hrOut : Tendsto (fun k : ℕ ↦ (ρ k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦ one_div ((k : ℝ) + 1)
  rcases W1p.tendsto_iff_value_gradient.mp (W1p.tendsto_normedBumpL ENNReal.ofNat_ne_top hrOut W_L)
    with ⟨hval_tend, hgrad_tend⟩
  obtain ⟨ns, hns, hae_sub⟩ := (tendstoInMeasure_of_tendsto_Lp hval_tend).exists_seq_tendsto_ae
  refine ⟨fun j ↦ raw (ns j), fun j ↦ hraw_sm (ns j), fun j x ↦ hraw_bd (ns j) x, ?_, ?_⟩
  · filter_upwards [ae_mono htop.symm.le hae_sub, hWL_val, hWσ_nn,
      ae_all_iff.mpr fun j ↦ hU_val (ns j)] with x hlim hWL hnn hUj
    rw [hWL] at hlim; dsimp only [f_L] at hlim; rw [max_eq_right (le_min hnn hL.le)] at hlim
    exact hlim.congr fun j ↦ hUj j
  · intro a ha e
    let μtop := volume.restrict ((⊤ : Opens E) : Set E); have ha_top := ha.mono_measure htop.le
    let proj : Lp E 2 μtop →L[ℝ] Lp ℝ 2 μtop := (innerSLFlip ℝ e).compLpL 2 μtop
    have hinner := (((continuous_const (y := ha_top.toLp a)).inner (𝕜 := ℝ)
      proj.continuous).tendsto (W1p.gradient W_L)).comp (hgrad_tend.comp hns.tendsto_atTop)
    have hpair (g : Lp E 2 μtop) {G₀ : E → E} (hg : ⇑g =ᵐ[volume] G₀) :
        ⟪ha_top.toLp a, proj g⟫_ℝ = ∫ x, a x * ⟪G₀ x, e⟫_ℝ ∂volume := by
      have hc : (fun x ↦ ⟪(ha_top.toLp a) x, (proj g) x⟫_ℝ) =ᵐ[μtop]
          fun x ↦ a x * ⟪G₀ x, e⟫_ℝ := by
        filter_upwards [ha_top.coeFn_toLp, (innerSLFlip ℝ e).coeFn_compLpL (μ := μtop) (p := 2) g,
          ae_mono htop.le hg] with x hax hpx hgx
        rw [RCLike.inner_apply, hax, hpx, hgx]; simp [mul_comm]
      rw [L2.inner_def, integral_congr_ae hc]; dsimp [μtop]; rw [setIntegral_univ]
    rw [hpair _ hWL_grad] at hinner; exact hinner.congr fun j ↦ hpair _ (hU_grad (ns j))

private lemma integrable_phi_mul_ind_grad_inner {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(w x))) (φ : 𝓓((⊤ : Opens E), ℝ)) (e : E)
    {ψ₀ : E → ℝ} (ha_mem : MemLp (fun x ↦ (φ : E → ℝ) x * ψ₀ x) 2 volume) (L : ℝ) :
    Integrable (fun x ↦ (φ : E → ℝ) x * (ψ₀ x * ⟪{y | √(w y) < L}.indicator
      (locWeakGrad (⊤ : Opens E) (fun z ↦ √(w z))) x, e⟫_ℝ)) volume := by
  have hgσ_φ := (memLp_indicator_iff_restrict (isClosed_tsupport _).measurableSet.nullMeasurableSet
    ).mpr (isLocallyMemLpOn_top_iff.mp hw_sqrt.isLocallyMemLpOn_locWeakGrad _ φ.hasCompactSupport)
  have hg_m := (isLocallyMemLpOn_one_top_iff.mp
    (hw_sqrt.isLocallyMemLpOn_locWeakGrad.mono_exponent one_le_two)).aestronglyMeasurable
  refine (ha_mem.integrable_mul (hgσ_φ.inner_const (𝕜 := ℝ) e)).norm.mono'
    ((ha_mem.aestronglyMeasurable.mul ((hg_m.indicator₀ (hw_meas.sqrt.nullMeasurable
      (measurableSet_Iio (a := L)))).inner (𝕜 := ℝ) aestronglyMeasurable_const)).congr
        (Eventually.of_forall fun _ ↦ mul_assoc _ _ _)) (Eventually.of_forall fun x ↦ ?_)
  by_cases hxφ : x ∈ tsupport (φ : E → ℝ)
  · simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, indicator_of_mem hxφ, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
    by_cases hlt : √(w x) < L <;> simp [hlt, abs_nonneg _]
  · simp [image_eq_zero_of_notMem_tsupport hxφ]

private lemma integral_ibp_mul_min_sqrt {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) (hw_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(w x)))
    (ψ : WeightedH1 w (⊤ : Opens E)) {M : ℝ} (hψ_bdd : ∀ᵐ x ∂volume, |value ψ x| ≤ M)
    (φ : 𝓓((⊤ : Opens E), ℝ)) (e : E) {L : ℝ} (hL : 0 < L) :
    ∫ x, lineDeriv ℝ (φ : E → ℝ) x e * (min (√(w x)) L * value ψ x) ∂volume =
      -∫ x, (φ : E → ℝ) x * (min (√(w x)) L * ⟪gradient ψ x, e⟫_ℝ + value ψ x *
        ⟪{y | √(w y) < L}.indicator (locWeakGrad (⊤ : Opens E) (fun z ↦ √(w z))) x, e⟫_ℝ) := by
  set σ := fun x ↦ √(w x); set g_σ := locWeakGrad (⊤ : Opens E) σ; classical
  set ψ₀ := ⇑(value ψ); set g_ψ := ⇑(gradient ψ)
  have hψ_d := ψ.hasWeakFDerivOn hw_meas (ae_restrict_of_ae hw_pos)
  obtain ⟨R₀, hSR₀⟩ := φ.hasCompactSupport.isBounded.subset_ball (0 : E)
  obtain ⟨χ, hχ, hχ_r, hχ1, hχc, _⟩ :=
    (isCompact_closedBall (0 : E) (max R₀ 1 + 1)).exists_contDiff_cutoff isOpen_univ (subset_univ _)
  obtain ⟨W_σ, hWσ_v, hWσ_g⟩ := hw_sqrt.exists_w1p_top_contDiff_mul hχ hχc (subset_univ _)
  have hWσ_val : ⇑(W1p.value W_σ) =ᵐ[volume] fun x ↦ χ x * σ x := by simpa using hWσ_v
  have hWσ_grad : ⇑(W1p.gradient W_σ) =ᵐ[volume] fun x ↦ χ x • g_σ x + σ x • ∇ χ x := by
    simpa using hWσ_g
  obtain ⟨σ_seq, hσ_sm, hσ_bd, hσ_ae, hσ_gt⟩ := exists_smooth_clamp_mollified_seq W_σ hL
    (hWσ_val.mono fun x hx ↦ hx.symm ▸ mul_nonneg (hχ_r (mem_range_self x)).1 (Real.sqrt_nonneg _))
  have hi_ld : Integrable (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x e * ψ₀ x) volume := by
    simpa [smul_eq_mul] using
      integrable_lineDeriv_smul_of_locallyIntegrableOn hψ_d.locallyIntegrableOn φ e
  have hi_gψ : Integrable (fun x ↦ (φ : E → ℝ) x * ⟪g_ψ x, e⟫_ℝ) volume := by
    simpa [innerSL_apply_apply, smul_eq_mul] using
      φ.integrable_smul (hψ_d.hasWeakLineDerivOn e).locallyIntegrableOn_deriv
  have hi_φψ : Integrable (fun x ↦ (φ : E → ℝ) x * ψ₀ x) volume := by
    simpa [smul_eq_mul] using φ.integrable_smul hψ_d.locallyIntegrableOn
  have ha_mem : MemLp (fun x ↦ (φ : E → ℝ) x * ψ₀ x) 2 volume := MemLp.of_le_mul (c := max M 0)
    ((memLp_two_iff_integrable_sq_norm φ.continuous.aestronglyMeasurable).mpr <|
      ((φ.continuous.mul φ.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_left).congr (Eventually.of_forall fun _ ↦ by simp [sq]))
    hi_φψ.aestronglyMeasurable (hψ_bdd.mono fun x hx ↦ by
      simpa [Real.norm_eq_abs, mul_comm (max M 0)] using
        mul_le_mul_of_nonneg_left (hx.trans (le_max_left _ _)) (abs_nonneg _))
  have hσ_abs : ∀ j x, |σ_seq j x| ≤ L := fun j x ↦
    (abs_of_nonneg (hσ_bd j x).1).symm ▸ (hσ_bd j x).2
  have h_ibp (j : ℕ) : ∫ x, σ_seq j x * (lineDeriv ℝ (φ : E → ℝ) x e * ψ₀ x) ∂volume =
      -(∫ x, σ_seq j x * ((φ : E → ℝ) x * ⟪g_ψ x, e⟫_ℝ) ∂volume +
        ∫ x, (φ : E → ℝ) x * ψ₀ x * ⟪∇ (σ_seq j) x, e⟫_ℝ ∂volume) := by
    have hgc := (ContDiff.continuous_gradient (hσ_sm j) (by simp)).inner (𝕜 := ℝ)
      (continuous_const : Continuous fun _ : E ↦ e)
    obtain ⟨C_g, hCg⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn hgc.continuousOn
    have hi3 : Integrable (fun x ↦ (φ : E → ℝ) x * ψ₀ x * ⟪∇ (σ_seq j) x, e⟫_ℝ) volume :=
      (hi_φψ.norm.mul_const (max C_g 0)).mono' (hi_φψ.aestronglyMeasurable.mul
        hgc.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
          by_cases hxφ : x ∈ tsupport (φ : E → ℝ)
          · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (((Real.norm_eq_abs _).symm.trans_le
              (hCg x hxφ)).trans (le_max_left _ _)) (abs_nonneg _)
          · simp [image_eq_zero_of_notMem_tsupport hxφ])
    rw [← integral_add (hi_gψ.bdd_mul (hσ_sm j).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hσ_abs j x)) hi3]
    convert ((hψ_d.hasWeakLineDerivOn e).contDiff_smul
      (hσ_sm j)).integral_lineDeriv_smul_eq_neg_integral_smul φ using 2
    · ext x; simp only [smul_eq_mul]; ring
    · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hfd : fderiv ℝ (σ_seq j) x e = ⟪∇ (σ_seq j) x, e⟫_ℝ := by rw [← toDual_gradient]; rfl
      simp only [innerSL_apply_apply, smul_eq_mul, hfd]; ring
  have hlim_eq := tendsto_nhds_unique
    (tendsto_int_bdd_mul hi_ld (fun j ↦ (hσ_sm j).continuous.aestronglyMeasurable) hσ_abs hσ_ae)
    (((tendsto_int_bdd_mul hi_gψ (fun j ↦ (hσ_sm j).continuous.aestronglyMeasurable) hσ_abs hσ_ae
      ).add (hσ_gt ha_mem e)).neg.congr fun j ↦ (h_ibp j).symm)
  have hW_on : ∀ᵐ x ∂volume, x ∈ tsupport (φ : E → ℝ) →
      W1p.value W_σ x = σ x ∧ W1p.gradient W_σ x = g_σ x := by
    filter_upwards [hWσ_val, hWσ_grad] with x hv hg hxφ
    obtain ⟨h1, h0⟩ := cutoff_eq_one_grad_zero hχ1 ((hSR₀.trans (ball_subset_ball
      (le_max_left R₀ 1))).trans (ball_subset_closedBall.trans (closedBall_subset_closedBall
        (by linarith))) hxφ)
    exact ⟨by rw [hv, h1, one_mul], by rw [hg, h1, h0, one_smul, smul_zero, add_zero]⟩
  have hrhs1_i : Integrable (fun x ↦ (φ : E → ℝ) x * (min (σ x) L * ⟪g_ψ x, e⟫_ℝ)) volume :=
    (hi_gψ.bdd_mul ((continuous_id.min (continuous_const : Continuous fun _ : ℝ ↦ L)
      ).comp_aestronglyMeasurable hw_meas.sqrt.aestronglyMeasurable) (c := L)
      (Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (le_min (Real.sqrt_nonneg _)
        hL.le)).trans_le (min_le_right _ _))).congr
      (Eventually.of_forall fun _ ↦ mul_left_comm _ _ _)
  have heq1 : ∫ x, lineDeriv ℝ (φ : E → ℝ) x e * (min (σ x) L * ψ₀ x) ∂volume =
      ∫ x, min (W1p.value W_σ x) L * (lineDeriv ℝ (φ : E → ℝ) x e * ψ₀ x) ∂volume :=
    integral_congr_ae (hW_on.mono fun x hx ↦ if hxφ : x ∈ tsupport (φ : E → ℝ) then by
      dsimp only; rw [(hx hxφ).1, mul_left_comm] else by simp [lineDeriv_of_notMem_tsupport hxφ])
  have heq2 : ∫ x, min (W1p.value W_σ x) L * ((φ : E → ℝ) x * ⟪g_ψ x, e⟫_ℝ) ∂volume +
        ∫ x, ((φ : E → ℝ) x * ψ₀ x) *
          ⟪{y | W1p.value W_σ y < L}.indicator (⇑(W1p.gradient W_σ)) x, e⟫_ℝ ∂volume =
      ∫ x, (φ : E → ℝ) x * (min (σ x) L * ⟪g_ψ x, e⟫_ℝ) ∂volume +
        ∫ x, (φ : E → ℝ) x * (ψ₀ x * ⟪{y | σ y < L}.indicator g_σ x, e⟫_ℝ) ∂volume :=
    congrArg₂ (· + ·) (integral_congr_ae (hW_on.mono fun x hx ↦
      if hxφ : x ∈ tsupport (φ : E → ℝ) then by dsimp only; rw [(hx hxφ).1, mul_left_comm]
      else by simp [image_eq_zero_of_notMem_tsupport hxφ]))
      (integral_congr_ae (hW_on.mono fun x hx ↦ if hxφ : x ∈ tsupport (φ : E → ℝ) then by
        obtain ⟨hv1, hg1⟩ := hx hxφ; by_cases hlt : σ x < L <;> simp [hv1, hlt, hg1, mul_assoc]
      else by simp [image_eq_zero_of_notMem_tsupport hxφ]))
  rw [heq1, hlim_eq, heq2, ← integral_add hrhs1_i (integrable_phi_mul_ind_grad_inner hw_meas hw_sqrt
    φ e ha_mem L)]; exact congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only [g_σ, σ]; rw [mul_add]))

/-- Global weak Fréchet derivative of the `√w`-ground-state product `ψ * √w`. -/
theorem hasWeakFDerivOn_mulSqrt {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) (hw_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(w x)))
    (ψ : WeightedH1 w (⊤ : Opens E)) {M : ℝ} (hψ_bdd : ∀ᵐ x ∂volume, |value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hψ_supp : ∀ᵐ x ∂volume, x ∉ K → value ψ x = 0) :
    HasWeakFDerivOn volume (⊤ : Opens E) (fun x ↦ value ψ x * √(w x))
      (fun x ↦ innerSL ℝ (√(w x) • gradient ψ x +
        value ψ x • locWeakGrad (⊤ : Opens E) (fun y ↦ √(w y)) x)) := by
  let σ := fun x ↦ √(w x); let g_σ := locWeakGrad (⊤ : Opens E) σ
  let ψ₀ := ⇑(value ψ); let g_ψ := ⇑(gradient ψ)
  have hv₀_lp : MemLp (fun x ↦ ψ₀ x * σ x) 2 volume := (memLp_vol_smul_sqrt hw_meas hw_pos
    (Lp.memLp (value ψ))).ae_eq (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hG1_lp := memLp_vol_smul_sqrt hw_meas hw_pos (Lp.memLp (gradient ψ))
  have hG2_lp := memLp_psi_smul_locWeakGrad_sqrt hw_meas hw_pos hw_sqrt ψ hψ_bdd hK hψ_supp
  refine hasWeakFDerivOn_iff.mpr fun e ↦ hasWeakLineDerivOn_iff_testFunction.mpr
    ⟨inferInstance, (hv₀_lp.locallyIntegrable one_le_two).locallyIntegrableOn _, ?_, fun φ ↦ ?_⟩
  · simpa only [innerSL_apply_apply, Pi.add_apply] using (((hG1_lp.add hG2_lp).locallyIntegrable
      one_le_two).inner_const (𝕜 := ℝ) e).locallyIntegrableOn _
  set L : ℕ → ℝ := fun m ↦ (m : ℝ) + 1; have hL_pos : ∀ m, 0 < L m := fun m ↦ by positivity
  have hψ_m := aestronglyMeasurable_vol hw_meas hw_pos (Lp.aestronglyMeasurable (value ψ))
  have hgψ_m := aestronglyMeasurable_vol hw_meas hw_pos (Lp.aestronglyMeasurable (gradient ψ))
  have hg_m := (isLocallyMemLpOn_one_top_iff.mp
    (hw_sqrt.isLocallyMemLpOn_locWeakGrad.mono_exponent one_le_two)).aestronglyMeasurable
  have hld_c : Continuous (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x e) := (show (fun x ↦
    lineDeriv ℝ (φ : E → ℝ) x e) = fun x ↦ fderiv ℝ (φ : E → ℝ) x e from funext fun x ↦
      ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x).lineDeriv_eq_fderiv) ▸
    ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hmin_c (m : ℕ) : Continuous (fun t : ℝ ↦ min t (L m)) := continuous_id.min continuous_const
  have hlim_lhs : Tendsto (fun m : ℕ ↦
      ∫ x, lineDeriv ℝ (φ : E → ℝ) x e * (min (σ x) (L m) * ψ₀ x) ∂volume) atTop
      (𝓝 (∫ x, lineDeriv ℝ (φ : E → ℝ) x e • (ψ₀ x * σ x) ∂volume)) :=
    tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖lineDeriv ℝ (φ : E → ℝ) x e • (ψ₀ x * σ x)‖)
      (fun m ↦ hld_c.aestronglyMeasurable.mul
        (((hmin_c m).comp_aestronglyMeasurable hw_meas.sqrt.aestronglyMeasurable).mul hψ_m))
      (integrable_lineDeriv_smul_of_locallyIntegrableOn
        ((hv₀_lp.locallyIntegrable one_le_two).locallyIntegrableOn _) φ e).norm
      (fun m ↦ Eventually.of_forall fun x ↦ by
        simp only [σ, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [abs_of_nonneg (le_min (Real.sqrt_nonneg _) (hL_pos m).le)]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring))
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <|
        (tendsto_natCast_atTop_atTop.eventually_gt_atTop (σ x)).mono fun m hm ↦ by
          dsimp only [σ, L]; rw [min_eq_left (by linarith), smul_eq_mul, mul_comm (√(w x))])
  have hi_dom (F : E → E) (hF : MemLp F 2 volume) :
      Integrable (fun x ↦ |(φ : E → ℝ) x| * (‖F x‖ * ‖e‖)) volume := by
    simpa [norm_smul, Real.norm_eq_abs, mul_assoc] using
      (φ.integrable_smul ((hF.locallyIntegrable one_le_two).locallyIntegrableOn _)).norm.mul_const _
  have hlim_rhs : Tendsto (fun m : ℕ ↦ ∫ x, (φ : E → ℝ) x * (min (σ x) (L m) * ⟪g_ψ x, e⟫_ℝ +
      ψ₀ x * ⟪{y | σ y < L m}.indicator g_σ x, e⟫_ℝ) ∂volume) atTop
      (𝓝 (∫ x, (φ : E → ℝ) x * ⟪σ x • g_ψ x + ψ₀ x • g_σ x, e⟫_ℝ ∂volume)) :=
    tendsto_integral_of_dominated_convergence
      (fun x ↦ |(φ : E → ℝ) x| * (‖σ x • g_ψ x‖ * ‖e‖) + |(φ : E → ℝ) x| * (‖ψ₀ x • g_σ x‖ * ‖e‖))
      (fun m ↦ φ.continuous.aestronglyMeasurable.mul ((((hmin_c m).comp_aestronglyMeasurable
        hw_meas.sqrt.aestronglyMeasurable).mul (hgψ_m.inner (𝕜 := ℝ)
          aestronglyMeasurable_const)).add (hψ_m.mul ((hg_m.indicator₀ (hw_meas.sqrt.nullMeasurable
            (measurableSet_Iio (a := L m)))).inner (𝕜 := ℝ) aestronglyMeasurable_const))))
      ((hi_dom _ hG1_lp).add (hi_dom _ hG2_lp)) (fun m ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, ← mul_add]; refine mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
        · rw [abs_mul, abs_of_nonneg (le_min (Real.sqrt_nonneg _) (hL_pos m).le), norm_smul,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
          exact mul_le_mul (min_le_left _ _) (abs_real_inner_le_norm (g_ψ x) e) (abs_nonneg _)
            (Real.sqrt_nonneg _)
        · rw [abs_mul, norm_smul, Real.norm_eq_abs, mul_assoc]
          exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ e).trans
            (mul_le_mul_of_nonneg_right (norm_indicator_le_norm_self g_σ x) (norm_nonneg e)))
            (abs_nonneg _))
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| (tendsto_natCast_atTop_atTop
        |>.eventually_gt_atTop (σ x)).mono fun m hm ↦ by
          dsimp only [σ, L]; have hlt : √(w x) < (m : ℝ) + 1 := by linarith
          rw [min_eq_left hlt.le, indicator_of_mem hlt]
          simp [inner_add_left, real_inner_smul_left])
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.neg.congr fun m ↦
    (integral_ibp_mul_min_sqrt hw_meas hw_pos hw_sqrt ψ hψ_bdd φ e (hL_pos m)).symm)

/-- The `√w`-ground-state product lift into `W1p volume (⊤ : Opens E) 2`. -/
def mulSqrtW1p {w : E → ℝ} (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ x ∂volume, 0 < w x)
    (hw_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(w x))) (ψ : WeightedH1 w (⊤ : Opens E))
    {M : ℝ} (hψ_bdd : ∀ᵐ x ∂volume, |value ψ x| ≤ M) {K : Set E} (hK : IsCompact K)
    (hψ_supp : ∀ᵐ x ∂volume, x ∉ K → value ψ x = 0) : W1p volume (⊤ : Opens E) 2 :=
  have hv := memLp_mulSqrt_val hw_meas hw_pos ψ
  have hg := memLp_mulSqrt_gradient hw_meas hw_pos hw_sqrt ψ hψ_bdd hK hψ_supp
  W1p.mk (hv.toLp _) (hg.toLp _) (((hasWeakFDerivOn_mulSqrt hw_meas hw_pos hw_sqrt ψ hψ_bdd hK
    hψ_supp).congr_ae hv.coeFn_toLp.symm).congr_ae_deriv
    (hg.coeFn_toLp.symm.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]))

/-- Pointwise value of `WeightedH1.mulSqrtW1p` a.e. under `volume`. -/
theorem value_mulSqrtW1p_ae {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) (hw_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(w x)))
    (ψ : WeightedH1 w (⊤ : Opens E)) {M : ℝ} (hψ_bdd : ∀ᵐ x ∂volume, |value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hψ_supp : ∀ᵐ x ∂volume, x ∉ K → value ψ x = 0) :
    ⇑(W1p.value (mulSqrtW1p hw_meas hw_pos hw_sqrt ψ hψ_bdd hK hψ_supp)) =ᵐ[volume]
      fun x ↦ value ψ x * √(w x) := by
  rw [mulSqrtW1p, W1p.value_mk]; simpa using (memLp_mulSqrt_val hw_meas hw_pos ψ).coeFn_toLp

/-- Weak gradient of `WeightedH1.mulSqrtW1p` a.e. under `volume`. -/
theorem gradient_mulSqrtW1p_ae {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) (hw_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(w x)))
    (ψ : WeightedH1 w (⊤ : Opens E)) {M : ℝ} (hψ_bdd : ∀ᵐ x ∂volume, |value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hψ_supp : ∀ᵐ x ∂volume, x ∉ K → value ψ x = 0) :
    ⇑(W1p.gradient (mulSqrtW1p hw_meas hw_pos hw_sqrt ψ hψ_bdd hK hψ_supp)) =ᵐ[volume]
      fun x ↦ √(w x) • gradient ψ x + value ψ x • locWeakGrad (⊤ : Opens E) (fun y ↦ √(w y)) x := by
  rw [mulSqrtW1p, W1p.gradient_mk]
  simpa using (memLp_mulSqrt_gradient hw_meas hw_pos hw_sqrt ψ hψ_bdd hK hψ_supp).coeFn_toLp

/-- Existential form of the `√w`-ground-state product lift into `W1p volume (⊤ : Opens E) 2`. -/
theorem exists_w1p_mul_sqrt {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) (hw_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(w x)))
    (ψ : WeightedH1 w (⊤ : Opens E)) {M : ℝ} (hψ_bdd : ∀ᵐ x ∂volume, |value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hψ_supp : ∀ᵐ x ∂volume, x ∉ K → value ψ x = 0) :
    ∃ v : W1p volume (⊤ : Opens E) 2, (⇑(W1p.value v) =ᵐ[volume] fun x ↦ value ψ x * √(w x)) ∧
      (⇑(W1p.gradient v) =ᵐ[volume] fun x ↦ √(w x) • gradient ψ x +
        value ψ x • locWeakGrad (⊤ : Opens E) (fun y ↦ √(w y)) x) :=
  ⟨_, value_mulSqrtW1p_ae hw_meas hw_pos hw_sqrt ψ hψ_bdd hK hψ_supp,
    gradient_mulSqrtW1p_ae hw_meas hw_pos hw_sqrt ψ hψ_bdd hK hψ_supp⟩

end WeightedH1
end WeightedSobolev
end
