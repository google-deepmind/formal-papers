module

public import PaperLib.Probability.LevyProcess.IsotropicStable.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Isotropic $\alpha$-Stable Densities, Tail Decay, Negative Moments, and Pruitt–Taylor Cube Covers

Density properties and the Pruitt–Taylor uniform dyadic-cube cover bound for multidimensional
isotropic $\alpha$-stable càdlàg Lévy processes on `EuclideanSpace ℝ (Fin d)` ($0 < \alpha \le 2$,
$C > 0$).

## Main declarations

- `ProbabilityTheory.stableTimeOneDensity_nonneg`, `ProbabilityTheory.stableTimeOneDensity_pos`,
  `ProbabilityTheory.continuous_stableTimeOneDensity`,
  `ProbabilityTheory.measurable_stableTimeOneDensity`,
  `ProbabilityTheory.integral_stableTimeOneDensity_eq_one`,
  `ProbabilityTheory.exists_stableTimeOneDensity_le`,
  `ProbabilityTheory.stableTimeOneDensity_linearIsometryEquiv`,
  `ProbabilityTheory.stableTimeOneDensity_antitoneOn_norm`: positivity, regularity, boundedness,
  isotropy, and radial unimodality of the unit-time transition density.
- `ProbabilityTheory.exists_stableTimeOneDensity_le_norm_rpow`: Blumenthal–Getoor [BG60] tail decay
  $p_1(x) \le K \|x\|^{-d - \alpha}$.
- `ProbabilityTheory.integrable_norm_rpow_neg_stableTimeOneDensity`,
  `ProbabilityTheory.IsIsotropicStableLevyProcess.lintegral_edist_rpow_neg_lt_top`,
  `ProbabilityTheory.IsIsotropicStableLevyProcess.integrable_norm_rpow_neg`: [BMS] negative
  fractional moments $\mathbb{E}[\|X_1\|^{-\beta}] < \infty$ for $0 \le \beta < d$.
- `ProbabilityTheory.stableBoxOneProb`, `ProbabilityTheory.stableBoxOneProb_pos`,
  `ProbabilityTheory.stableBoxOneProb_le_one`,
  `ProbabilityTheory.IsIsotropicStableLevyProcess.probReal_box_open_one_eq`,
  `ProbabilityTheory.IsIsotropicStableLevyProcess.probReal_box_one_pos`: unit-cube survival
  probability positivity.
- `ProbabilityTheory.closedGridCube`, `ProbabilityTheory.dyadicPathCubeSet`,
  `ProbabilityTheory.measurableSet_closedGridCube`,
  `ProbabilityTheory.measurableSet_mem_dyadicPathCubeSet`,
  `ProbabilityTheory.measurable_encard_dyadicPathCubeSet`,
  `ProbabilityTheory.finite_dyadicPathCubeSet`,
  `ProbabilityTheory.mem_biUnion_dyadicPathCubeSet`,
  `ProbabilityTheory.IsIsotropicStableLevyProcess.expected_dyadicPathCubeSet_encard_le`,
  `ProbabilityTheory.exists_stable_expected_cube_cover`: Pruitt–Taylor [PT69] uniform
  expected dyadic-cube cover theorem.

## References

* Peter Kern, Leonard Pleschberger, *Parabolic Fractal Geometry of Stable L\'evy Processes with
  Drift*, arXiv:2312.13800 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Density Properties: Unimodality, [BG60] Tail Decay, [BMS] Moments, and Box Positivity -/

section DensityProperties

theorem stableTimeOneDensity_nonneg (d : ℕ) (α C : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ stableTimeOneDensity d α C x := by
  rw [stableTimeOneDensity_def]; split_ifs
  · exact gaussianWholeSpaceKernel_nonneg _ _ _
  · exact isotropicStableKernel_nonneg _ _ _ _

theorem stableTimeOneDensity_pos {d : ℕ} {α C : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hC : 0 < C)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < stableTimeOneDensity d α C x := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · rw [stableTimeOneDensity_two]; exact gaussianWholeSpaceKernel_pos (by positivity) _ _
  · rw [stableTimeOneDensity_of_lt_two hαlt]; exact isotropicStableKernel_pos hα0 hα2 hC _ _

theorem continuous_stableTimeOneDensity {d : ℕ} {α C : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hC : 0 < C) : Continuous (stableTimeOneDensity d α C) := by
  have hc_sub : ∀ {t : ℝ}, 0 < t →
      Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ isotropicStableKernel d α t 0 x) :=
    fun ht ↦ (continuousOn_isotropicStableKernel (d := d) hα0 hα2).comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun _ ↦ ⟨ht, trivial, trivial⟩)
  rcases hα2.eq_or_lt with rfl | hαlt
  · simpa only [funext (stableTimeOneDensity_two d C), isotropicStableKernel_two] using
      hc_sub (mul_pos two_pos hC)
  · simpa only [funext (stableTimeOneDensity_of_lt_two hαlt C)] using hc_sub hC

@[fun_prop]
theorem measurable_stableTimeOneDensity {d : ℕ} {α C : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hC : 0 < C) : Measurable (stableTimeOneDensity d α C) :=
  (continuous_stableTimeOneDensity hα0 hα2 hC).measurable

theorem integral_stableTimeOneDensity_eq_one {d : ℕ} {α C : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hC : 0 < C) : ∫ x : EuclideanSpace ℝ (Fin d), stableTimeOneDensity d α C x = 1 := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · simp_rw [stableTimeOneDensity_two]
    exact integral_gaussianWholeSpaceKernel_eq_one (by positivity) 0
  · simp_rw [stableTimeOneDensity_of_lt_two hαlt]
    exact integral_isotropicStableKernel_eq_one hα0 hα2 hC 0

theorem exists_stableTimeOneDensity_le {d : ℕ} {α C : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hC : 0 < C) :
    ∃ M > 0, ∀ x : EuclideanSpace ℝ (Fin d), stableTimeOneDensity d α C x ≤ M := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · obtain ⟨M, hM, hbd⟩ := exists_isotropicStableKernel_le (d := d) zero_lt_two le_rfl
      (mul_pos two_pos hC)
    exact ⟨M, hM, fun x ↦ by
      simpa only [stableTimeOneDensity_two, isotropicStableKernel_two] using hbd _ le_rfl 0 x⟩
  · obtain ⟨M, hM, hbd⟩ := exists_isotropicStableKernel_le (d := d) hα0 hα2 hC
    exact ⟨M, hM, fun x ↦ by
      simpa only [stableTimeOneDensity_of_lt_two hαlt] using hbd _ le_rfl 0 x⟩

theorem stableTimeOneDensity_linearIsometryEquiv {d : ℕ} (α C : ℝ)
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    stableTimeOneDensity d α C (L x) = stableTimeOneDensity d α C x := by
  rw [stableTimeOneDensity_def, stableTimeOneDensity_def]; split_ifs
  · simpa only [map_zero] using gaussianWholeSpaceKernel_linearIsometryEquiv L (2 * C) 0 x
  · simpa only [map_zero] using isotropicStableKernel_linearIsometryEquiv L α C 0 x

/-- Radial unimodality of `stableTimeOneDensity`: `‖x‖ ≤ ‖y‖` implies `p(y) ≤ p(x)`. -/
theorem stableTimeOneDensity_antitoneOn_norm {d : ℕ} {α C : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hC : 0 < C) {x y : EuclideanSpace ℝ (Fin d)} (hxy : ‖x‖ ≤ ‖y‖) :
    stableTimeOneDensity d α C y ≤ stableTimeOneDensity d α C x := by
  have hgauss : ∀ {t : ℝ}, 0 < t →
      gaussianWholeSpaceKernel t 0 y ≤ gaussianWholeSpaceKernel t 0 x := fun ht ↦ by
    rw [gaussianWholeSpaceKernel_of_pos ht, gaussianWholeSpaceKernel_of_pos ht,
      zero_sub, zero_sub, TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, norm_neg, norm_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) hxy 2)) (by positivity))) (by positivity)
  rcases hα2.eq_or_lt with rfl | hαlt
  · simp only [stableTimeOneDensity_two]; exact hgauss (by positivity)
  · simp only [stableTimeOneDensity_of_lt_two hαlt, isotropicStableKernel_of_lt_two hαlt hC]
    have hint (z : EuclideanSpace ℝ (Fin d)) : IntegrableOn
        (fun s : ℝ ↦ gaussianWholeSpaceKernel (2 * s) 0 z * stableSubDensity α C s)
        (Ioi 0) volume := Integrable.of_integral_ne_zero (by
      rw [← isotropicStableKernel_of_lt_two hαlt hC]
      exact (isotropicStableKernel_pos hα0 hα2 hC 0 z).ne')
    exact setIntegral_mono_on (hint y) (hint x) measurableSet_Ioi fun s (hs : 0 < s) ↦
      mul_le_mul_of_nonneg_right (hgauss (by positivity)) (stableSubDensity_nonneg α C s)

private lemma exp_neg_le_factorial_mul_rpow (n : ℕ) {v : ℝ} (hv : 0 < v) :
    Real.exp (-v) ≤ (n.factorial : ℝ) * v ^ (-(n : ℝ)) := by
  have hterm : v ^ n / (n.factorial : ℝ) ≤ Real.exp v :=
    (Finset.single_le_sum (f := fun i ↦ v ^ i / (i.factorial : ℝ))
      (fun i _ ↦ div_nonneg (pow_nonneg hv.le i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (Real.sum_le_exp_of_nonneg hv.le (n + 1))
  have hfn : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [Real.rpow_neg hv.le, Real.rpow_natCast, Real.exp_neg]
  exact (inv_anti₀ (div_pos (pow_pos hv n) hfn) hterm).trans_eq
    (by field_simp [hfn.ne', (pow_pos hv n).ne'])

private lemma lintegral_inv_exp_rpow {c q : ℝ} (hc : 0 < c) (hq : -1 < q) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (c * s ^ (-q - 2) * Real.exp (-c * s⁻¹)) =
      ENNReal.ofReal (c ^ (-q) * Real.Gamma (q + 1)) := by
  let ψ : ℝ → ℝ := fun u ↦ c * u⁻¹
  have himg : ψ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s; refine ⟨?_, fun (hs : 0 < s) ↦ ⟨c * s⁻¹, mul_pos hc (inv_pos.mpr hs), ?_⟩⟩
    · rintro ⟨u, (hu : 0 < u), rfl⟩; exact mul_pos hc (inv_pos.mpr hu)
    · dsimp [ψ]; field_simp [hc.ne', hs.ne']
  have hinj : InjOn ψ (Ioi 0) := fun u₁ _ u₂ _ heq ↦ inv_injective (mul_left_cancel₀ hc.ne' heq)
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (-c / u ^ 2) (Ioi 0) u :=
    fun u (hu : 0 < u) ↦ by
      simpa [ψ, div_eq_mul_inv, neg_mul] using
        ((hasDerivAt_inv hu.ne').const_mul c).hasDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  have hcongr : ∀ u ∈ Ioi (0 : ℝ), ENNReal.ofReal |-c / u ^ 2| *
      ENNReal.ofReal (c * (ψ u) ^ (-q - 2) * Real.exp (-c * (ψ u)⁻¹)) =
      ENNReal.ofReal (c ^ (-q) * (u ^ q * Real.exp (-u))) := by
    intro u (hu : 0 < u)
    have habs : |-c / u ^ 2| = c * u ^ (-2 : ℝ) := by
      rw [abs_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (sq_pos_of_pos hu)), neg_div,
        neg_neg, div_eq_mul_inv, ← Real.rpow_two, ← Real.rpow_neg hu.le]
    have hpow : (ψ u) ^ (-q - 2) = c ^ (-q - 2) * u ^ (q + 2) := by
      dsimp [ψ]; rw [Real.mul_rpow hc.le (inv_nonneg.mpr hu.le), Real.inv_rpow hu.le,
        ← Real.rpow_neg hu.le, show -(-q - 2) = q + 2 by ring]
    rw [← ENNReal.ofReal_mul (abs_nonneg _), habs, hpow,
      show -c * (ψ u)⁻¹ = -u by dsimp [ψ]; field_simp [hc.ne', hu.ne']]
    congr 1
    calc c * u ^ (-2 : ℝ) * (c * (c ^ (-q - 2) * u ^ (q + 2)) * Real.exp (-u))
        = (c ^ (1 : ℝ) * c ^ (1 : ℝ) * c ^ (-q - 2)) * ((u ^ (-2 : ℝ) * u ^ (q + 2)) *
            Real.exp (-u)) := by simp only [Real.rpow_one]; ring
      _ = c ^ (-q) * (u ^ q * Real.exp (-u)) := by
          rw [← Real.rpow_add hc, ← Real.rpow_add hc, ← Real.rpow_add hu]
          congr 2
          · ring
          · congr 1; ring
  have hint_g : IntegrableOn (fun u : ℝ ↦ c ^ (-q) * (u ^ q * Real.exp (-u))) (Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_rpow (p := 1) hq one_pos |>.congr_fun
      (fun u _ ↦ by simp) measurableSet_Ioi).const_mul _
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint_g
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ by positivity),
    integral_const_mul, show ∫ u in Ioi (0 : ℝ), u ^ q * Real.exp (-u) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ ((q + 1) - 1) from
        setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring_nf,
    ← Real.Gamma_eq_integral (by linarith)]

private lemma stableSubDensity_tail_le {α C s : ℝ} (hα0 : 0 < α) (hαlt : α < 2) (hC : 0 < C)
    (hs : 0 < s) :
    ∫⁻ S in Ioi s, ENNReal.ofReal (stableSubDensity α C S) ≤
      ENNReal.ofReal (2 * C * s ^ (-α / 2)) := by
  have he_neg1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hint_exp : IntegrableOn (fun S : ℝ ↦ Real.exp (-(s⁻¹ * S)) * stableSubDensity α C S)
      (Ioi 0) volume := by
    refine (integrableOn_stableSubDensity α C).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
        (measurable_stableSubDensity α C)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with S (hS : 0 < S)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg α C S))]
    exact mul_le_of_le_one_left (stableSubDensity_nonneg α C S)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hint_one_sub : IntegrableOn
      (fun S : ℝ ↦ (1 - Real.exp (-(s⁻¹ * S))) * stableSubDensity α C S) (Ioi 0) volume := by
    rw [show (fun S : ℝ ↦ (1 - Real.exp (-(s⁻¹ * S))) * stableSubDensity α C S) =
        fun S ↦ stableSubDensity α C S - Real.exp (-(s⁻¹ * S)) * stableSubDensity α C S by
          ext S; ring]
    exact (integrableOn_stableSubDensity α C).sub hint_exp
  have h1 : (1 / 2 : ℝ) * ∫ S in Ioi s, stableSubDensity α C S ≤
      ∫ S in Ioi s, (1 - Real.exp (-(s⁻¹ * S))) * stableSubDensity α C S := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      ((integrableOn_stableSubDensity α C).mono_set (Ioi_subset_Ioi hs.le) |>.const_mul _)
      (hint_one_sub.mono_set (Ioi_subset_Ioi hs.le)) measurableSet_Ioi fun S (hS : s < S) ↦ ?_
    have hge1 : 1 ≤ s⁻¹ * S := by rw [mul_comm, ← div_eq_mul_inv, one_le_div hs]; linarith
    exact mul_le_mul_of_nonneg_right
      (by linarith [(Real.exp_le_exp.mpr (neg_le_neg hge1)).trans he_neg1])
      (stableSubDensity_nonneg α C S)
  have h2 : ∫ S in Ioi s, (1 - Real.exp (-(s⁻¹ * S))) * stableSubDensity α C S ≤
      ∫ S in Ioi 0, (1 - Real.exp (-(s⁻¹ * S))) * stableSubDensity α C S :=
    setIntegral_mono_set hint_one_sub
      (ae_restrict_of_forall_mem measurableSet_Ioi fun S (hS : 0 < S) ↦
        mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
          (stableSubDensity_nonneg α C S))
      (Eventually.of_forall fun S hS ↦ hs.trans hS)
  have h3 : ∫ S in Ioi 0, (1 - Real.exp (-(s⁻¹ * S))) * stableSubDensity α C S =
      1 - Real.exp (-(C * s ^ (-α / 2))) := by
    rw [show (fun S : ℝ ↦ (1 - Real.exp (-(s⁻¹ * S))) * stableSubDensity α C S) =
        fun S ↦ stableSubDensity α C S - Real.exp (-(s⁻¹ * S)) * stableSubDensity α C S by
          ext S; ring,
      integral_sub (integrableOn_stableSubDensity α C) hint_exp,
      setIntegral_stableSubDensity_Ioi hα0 hαlt hC,
      laplace_stableSubDensity hα0 hαlt hC (inv_nonneg.mpr hs.le),
      Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, neg_div]
  have h4 : 1 - Real.exp (-(C * s ^ (-α / 2))) ≤ C * s ^ (-α / 2) := by
    linarith [Real.add_one_le_exp (-(C * s ^ (-α / 2)))]
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_stableSubDensity α C).mono_set (Ioi_subset_Ioi hs.le))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun S _ ↦ stableSubDensity_nonneg α C S)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma rpow_neg_half_mul_exp_le_lintegral (d : ℕ) {c S : ℝ} (hc : 0 < c) (hS : 0 < S) :
    ENNReal.ofReal (S ^ (-(d : ℝ) / 2) * Real.exp (-c * S⁻¹)) ≤
      ∫⁻ s in Ioc 0 S, ENNReal.ofReal (c * s ^ (-(d : ℝ) / 2 - 2) * Real.exp (-c * s⁻¹)) := by
  let g : ℝ → ℝ := fun s ↦ s ^ (-(d : ℝ) / 2) * Real.exp (-c * s⁻¹)
  let f : ℝ → ℝ := fun s ↦ c * s ^ (-(d : ℝ) / 2 - 2) * Real.exp (-c * s⁻¹)
  have hf_int_Ioi : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (f s) < ∞ := by
    have h1 := lintegral_inv_exp_rpow hc (q := (d : ℝ) / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) d])
    rw [show f = fun s ↦ c * s ^ (-((d : ℝ) / 2) - 2) * Real.exp (-c * s⁻¹) from by
      ext s; simp [f, neg_div], h1]
    exact ENNReal.ofReal_lt_top
  have hfin_Ioc : ∫⁻ s in Ioc 0 S, ENNReal.ofReal (f s) ≠ ∞ :=
    ((lintegral_mono_set Ioc_subset_Ioi_self).trans_lt hf_int_Ioi).ne
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / 2) c hc).comp
      tendsto_inv_nhdsGT_zero
    refine hlim.congr'
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s (hs : 0 < s) ↦ ?_))
    simp only [Function.comp_def, g, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, neg_div, neg_mul]
  have hreal_le : g S ≤ (∫⁻ s in Ioc 0 S, ENNReal.ofReal (f s)).toReal := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨ε, hε_lim, ⟨hε_pos, hεS⟩⟩ :=
      ((hg_lim.eventually (Metric.ball_mem_nhds 0 hδ)).and (Ioo_mem_nhdsGT hS)).exists
    have hgε : g ε ≤ δ := by
      have h0 : 0 ≤ g ε := by dsimp [g]; positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hε_lim; exact hε_lim.le
    let g' : ℝ → ℝ := fun s ↦ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2 - 1) * Real.exp (-c * s⁻¹) + f s
    have hinv_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-c * s⁻¹)) (Icc ε S) :=
      Real.continuous_exp.comp_continuousOn (ContinuousOn.mul continuousOn_const
        (continuousOn_inv₀.mono fun s hs ↦ (hε_pos.trans_le hs.1).ne'))
    have hrpow_cont : ∀ p : ℝ, ContinuousOn (fun s : ℝ ↦ s ^ p) (Icc ε S) := fun p ↦
      ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (hε_pos.trans_le hs.1).ne'
    have hg'_cont : ContinuousOn g' (Icc ε S) :=
      ((continuousOn_const.mul (hrpow_cont _)).mul hinv_cont).add
        ((continuousOn_const.mul (hrpow_cont _)).mul hinv_cont)
    have hf_cont : ContinuousOn f (Icc ε S) :=
      (continuousOn_const.mul (hrpow_cont _)).mul hinv_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := g) (f' := g') (a := ε) (b := S)
      (fun s hs ↦ by
        rw [uIcc_of_le hεS.le] at hs
        have hpos : 0 < s := hε_pos.trans_le hs.1
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (-(d : ℝ) / 2))
            (-(d : ℝ) / 2 * s ^ (-(d : ℝ) / 2 - 1)) s := by
          simpa using (hasDerivAt_id s).rpow_const (Or.inl hpos.ne')
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t⁻¹))
            (Real.exp (-c * s⁻¹) * (c * (s ^ 2)⁻¹)) s := by
          simpa [neg_mul, neg_neg] using ((hasDerivAt_inv hpos.ne').const_mul (-c)).exp
        convert h1.mul h2 using 1; dsimp only [g', f]
        have hs2 : s ^ (-(d : ℝ) / 2) * (c * (s ^ 2)⁻¹) = c * s ^ (-(d : ℝ) / 2 - 2) := by
          rw [← Real.rpow_two, ← Real.rpow_neg hpos.le, mul_left_comm, ← Real.rpow_add hpos]
          congr 2
        rw [← hs2]; ring)
      (hg'_cont.intervalIntegrable_of_Icc hεS.le)
    have hle_int : ∫ s in ε..S, g' s ≤ ∫ s in ε..S, f s :=
      intervalIntegral.integral_mono_on hεS.le (hg'_cont.intervalIntegrable_of_Icc hεS.le)
        (hf_cont.intervalIntegrable_of_Icc hεS.le) fun s hs ↦ by
          have hs_pos : 0 < s := hε_pos.trans_le hs.1
          have hnonpos : (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2 - 1) * Real.exp (-c * s⁻¹) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two)
              (Real.rpow_nonneg hs_pos.le _)) (Real.exp_pos _).le
          dsimp [g']; linarith
    have hf_toReal : ∫ s in ε..S, f s ≤ (∫⁻ s in Ioc 0 S, ENNReal.ofReal (f s)).toReal := by
      rw [intervalIntegral.integral_of_le hεS.le]
      refine (ENNReal.ofReal_le_iff_le_toReal hfin_Ioc).mp ?_
      rw [ofReal_integral_eq_lintegral_ofReal
        (hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
          dsimp [f]; have : 0 < s := hε_pos.trans hs.1; positivity)]
      exact lintegral_mono_set (Ioc_subset_Ioc_left hε_pos.le)
    linarith
  exact (ENNReal.ofReal_le_ofReal hreal_le).trans_eq (ENNReal.ofReal_toReal hfin_Ioc)

/-- **Blumenthal–Getoor [BG60] tail decay**: for every $d \in \mathbb{N}$, $\alpha \in (0, 2]$,
and $C > 0$, there exists $K > 0$ such that $p_1(x) \le K \|x\|^{-d - \alpha}$ for all
$x \ne 0$. -/
theorem exists_stableTimeOneDensity_le_norm_rpow {d : ℕ} {α C : ℝ} (hα0 : 0 < α)
    (hα2 : α ≤ 2) (hC : 0 < C) :
    ∃ K > 0, ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      stableTimeOneDensity d α C x ≤ K * ‖x‖ ^ (-(d : ℝ) - α) := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · let K : ℝ := (4 * Real.pi * C) ^ (-(d : ℝ) / 2) * (((d + 1).factorial : ℝ) + 1) *
      (4 * C) ^ ((d : ℝ) / 2 + 1)
    refine ⟨K, by positivity, fun x hx ↦ ?_⟩
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : ℝ := ‖x‖ ^ 2 / (4 * C)
    have hu : 0 < u := by dsimp [u]; positivity
    have hexp_le : Real.exp (-u) ≤ (((d + 1).factorial : ℝ) + 1) * u ^ (-(d : ℝ) / 2 - 1) := by
      rcases le_or_gt u 1 with hu1 | hu1
      · have hp : 1 ≤ u ^ (-(d : ℝ) / 2 - 1) := by
          simpa using Real.rpow_le_rpow_of_nonpos hu hu1
            (by linarith [Nat.cast_nonneg (α := ℝ) d])
        calc Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          _ ≤ (((d + 1).factorial : ℝ) + 1) * 1 := by
              linarith [Nat.cast_nonneg (α := ℝ) (d + 1).factorial]
          _ ≤ (((d + 1).factorial : ℝ) + 1) * u ^ (-(d : ℝ) / 2 - 1) := by gcongr
      · have hp : u ^ (-((d + 1 : ℕ) : ℝ)) ≤ u ^ (-(d : ℝ) / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_le hu1.le
            (by push_cast; linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d])
        calc Real.exp (-u) ≤ ((d + 1).factorial : ℝ) * u ^ (-((d + 1 : ℕ) : ℝ)) :=
              exp_neg_le_factorial_mul_rpow (d + 1) hu
          _ ≤ (((d + 1).factorial : ℝ) + 1) * u ^ (-(d : ℝ) / 2 - 1) :=
              mul_le_mul (by linarith) hp (by positivity) (by positivity)
    have hur : u ^ (-(d : ℝ) / 2 - 1) =
        (4 * C) ^ ((d : ℝ) / 2 + 1) * ‖x‖ ^ (-(d : ℝ) - 2) := by
      dsimp [u]
      rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg _) (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.rpow_two,
        ← Real.rpow_mul hr.le, mul_comm, show -(-(d : ℝ) / 2 - 1) = (d : ℝ) / 2 + 1 by ring,
        show (2 : ℝ) * (-(d : ℝ) / 2 - 1) = -(d : ℝ) - 2 by ring]
    rw [stableTimeOneDensity_two, gaussianWholeSpaceKernel_of_pos (by positivity), zero_sub,
      TauCeti.heatKernel_neg, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
      show 4 * Real.pi * (2 * C / 2) = 4 * Real.pi * C by ring,
      show -‖x‖ ^ 2 / (4 * (2 * C / 2)) = -u by dsimp [u]; ring]
    exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq
      (by rw [hur]; dsimp [K]; ring)
  · have hgam_pos : 0 < Real.Gamma ((d + α) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    let K : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * C) * 4 ^ (((d : ℝ) + α) / 2) *
      Real.Gamma (((d : ℝ) + α) / 2 + 1)
    refine ⟨K, by positivity, fun x hx ↦ ?_⟩
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let c : ℝ := ‖x‖ ^ 2 / 4
    have hc : 0 < c := by dsimp [c]; positivity
    let f : ℝ → ℝ := fun s ↦ c * s ^ (-(d : ℝ) / 2 - 2) * Real.exp (-c * s⁻¹)
    have hf_nn : ∀ s > 0, 0 ≤ f s := fun s hs ↦ by dsimp [f]; positivity
    have hf_meas : Measurable f := (measurable_const.mul (measurable_id.pow_const _)).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_inv))
    let F' : ℝ → ℝ → ℝ≥0∞ := fun s S ↦
      if s ≤ S then ENNReal.ofReal (f s * stableSubDensity α C S) else 0
    have hF_meas : Measurable (Function.uncurry F') :=
      Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        (ENNReal.measurable_ofReal.comp ((hf_meas.comp measurable_fst).mul
          ((measurable_stableSubDensity α C).comp measurable_snd))) measurable_const
    have hleft : ∫⁻ S in Ioi (0 : ℝ), ENNReal.ofReal
          (S ^ (-(d : ℝ) / 2) * Real.exp (-c * S⁻¹) * stableSubDensity α C S) ≤
        ∫⁻ S in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), F' s S := by
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun S (hS : 0 < S) ↦ ?_)
      have hinner : ∫⁻ s in Ioi (0 : ℝ), F' s S =
          (∫⁻ s in Ioc 0 S, ENNReal.ofReal (f s)) * ENNReal.ofReal (stableSubDensity α C S) := by
        rw [← lintegral_mul_const _ hf_meas.ennreal_ofReal, ← lintegral_indicator measurableSet_Ioc,
          ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs : 0 < s <;> by_cases hsS : s ≤ S
        · simp [F', hs, hsS, ENNReal.ofReal_mul (hf_nn s hs)]
        · simp [F', hs, hsS]
        · simp [F', hs, hsS]
        · simp [F', hs, hsS]
      rw [ENNReal.ofReal_mul (by positivity), hinner]
      gcongr; exact rpow_neg_half_mul_exp_le_lintegral d hc hS
    have hright : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ S in Ioi (0 : ℝ), F' s S ≤
        ENNReal.ofReal (2 * C * c ^ (-((d : ℝ) + α) / 2) *
          Real.Gamma (((d : ℝ) + α) / 2 + 1)) := by
      have houter : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∫⁻ S in Ioi (0 : ℝ), F' s S ≤
          ENNReal.ofReal (2 * C) *
            ENNReal.ofReal (c * s ^ (-((d : ℝ) + α) / 2 - 2) * Real.exp (-c * s⁻¹)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        have hinner : ∫⁻ S in Ioi (0 : ℝ), F' s S =
            ENNReal.ofReal (f s) * ∫⁻ S in Ioi s, ENNReal.ofReal (stableSubDensity α C S) := by
          rw [← lintegral_const_mul _ (measurable_stableSubDensity α C).ennreal_ofReal,
            ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({s} : Set ℝ) = 0)] with S hSs
          by_cases hS0 : 0 < S <;> by_cases hSs' : s ≤ S
          · simp [F', hS0, hSs', lt_of_le_of_ne hSs' (Ne.symm hSs), ENNReal.ofReal_mul (hf_nn s hs)]
          · simp [F', hS0, hSs', show ¬ s < S from fun h ↦ hSs' h.le]
          · exact absurd (hs.trans_le hSs') hS0
          · simp [F', hS0, show ¬ s < S from fun h ↦ hS0 (hs.trans h)]
        rw [hinner]
        calc ENNReal.ofReal (f s) * ∫⁻ S in Ioi s, ENNReal.ofReal (stableSubDensity α C S)
            ≤ ENNReal.ofReal (f s) * ENNReal.ofReal (2 * C * s ^ (-α / 2)) := by
              gcongr; exact stableSubDensity_tail_le hα0 hαlt hC hs
          _ = ENNReal.ofReal (2 * C) *
                ENNReal.ofReal (c * s ^ (-((d : ℝ) + α) / 2 - 2) * Real.exp (-c * s⁻¹)) := by
              rw [← ENNReal.ofReal_mul (hf_nn s hs), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; dsimp only [f]
              have hpow : s ^ (-(d : ℝ) / 2 - 2) * s ^ (-α / 2) =
                  s ^ (-((d : ℝ) + α) / 2 - 2) := by
                rw [← Real.rpow_add hs]; congr 1; ring
              rw [← hpow]; ring
      calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ S in Ioi (0 : ℝ), F' s S
          ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (2 * C) *
              ENNReal.ofReal (c * s ^ (-((d : ℝ) + α) / 2 - 2) * Real.exp (-c * s⁻¹)) :=
            lintegral_mono_ae houter
        _ = ENNReal.ofReal (2 * C) * ∫⁻ s in Ioi (0 : ℝ),
              ENNReal.ofReal (c * s ^ (-((d : ℝ) + α) / 2 - 2) * Real.exp (-c * s⁻¹)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (2 * C * c ^ (-((d : ℝ) + α) / 2) *
              Real.Gamma (((d : ℝ) + α) / 2 + 1)) := by
            have hgam := lintegral_inv_exp_rpow hc (q := ((d : ℝ) + α) / 2)
              (by linarith [Nat.cast_nonneg (α := ℝ) d])
            rw [show (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
                (c * s ^ (-((d : ℝ) + α) / 2 - 2) * Real.exp (-c * s⁻¹))) =
                ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
                  (c * s ^ (-(((d : ℝ) + α) / 2) - 2) * Real.exp (-c * s⁻¹)) from
                  lintegral_congr fun s ↦ by rw [neg_div],
              hgam, ← ENNReal.ofReal_mul (by positivity), neg_div]
            congr 1; ring
    have hint_g : IntegrableOn
        (fun S : ℝ ↦ gaussianWholeSpaceKernel (2 * S) 0 x * stableSubDensity α C S)
        (Ioi 0) volume := Integrable.of_integral_ne_zero (by
      rw [← isotropicStableKernel_of_lt_two hαlt hC]
      exact (isotropicStableKernel_pos hα0 hα2 hC 0 x).ne')
    have hker_eq : ENNReal.ofReal (stableTimeOneDensity d α C x) =
        ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2)) * ∫⁻ S in Ioi (0 : ℝ),
          ENNReal.ofReal (S ^ (-(d : ℝ) / 2) * Real.exp (-c * S⁻¹) * stableSubDensity α C S) := by
      rw [stableTimeOneDensity_of_lt_two hαlt, isotropicStableKernel_of_lt_two hαlt hC,
        ofReal_integral_eq_lintegral_ofReal hint_g (ae_restrict_of_forall_mem measurableSet_Ioi
          fun S _ ↦ mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _)
            (stableSubDensity_nonneg α C S))]
      have hcon : ∫⁻ S in Ioi (0 : ℝ),
            ENNReal.ofReal (gaussianWholeSpaceKernel (2 * S) 0 x * stableSubDensity α C S) =
          ∫⁻ S in Ioi (0 : ℝ), ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2)) *
            ENNReal.ofReal (S ^ (-(d : ℝ) / 2) * Real.exp (-c * S⁻¹) *
              stableSubDensity α C S) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun S (hS : 0 < S) ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), gaussianWholeSpaceKernel_of_pos (by positivity),
          zero_sub, TauCeti.heatKernel_neg, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
          show 4 * Real.pi * (2 * S / 2) = 4 * Real.pi * S by ring,
          show -‖x‖ ^ 2 / (4 * (2 * S / 2)) = -c * S⁻¹ by dsimp [c]; ring,
          Real.mul_rpow (by positivity) hS.le]
        congr 1; ring
      rw [hcon, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hc_pow : c ^ (-((d : ℝ) + α) / 2) = 4 ^ (((d : ℝ) + α) / 2) * ‖x‖ ^ (-(d : ℝ) - α) := by
      dsimp [c]
      rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg _) (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.rpow_two,
        ← Real.rpow_mul hr.le,
        show -(-((d : ℝ) + α) / 2) = ((d : ℝ) + α) / 2 by ring,
        show (2 : ℝ) * (-((d : ℝ) + α) / 2) = -(d : ℝ) - α by ring, mul_comm]
    have hfin_enn : ENNReal.ofReal (stableTimeOneDensity d α C x) ≤
        ENNReal.ofReal (K * ‖x‖ ^ (-(d : ℝ) - α)) := by
      calc ENNReal.ofReal (stableTimeOneDensity d α C x)
          = ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2)) * ∫⁻ S in Ioi (0 : ℝ), ENNReal.ofReal
              (S ^ (-(d : ℝ) / 2) * Real.exp (-c * S⁻¹) * stableSubDensity α C S) := hker_eq
        _ ≤ ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2)) *
              ∫⁻ S in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), F' s S := by gcongr
        _ = ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2)) *
              ∫⁻ s in Ioi (0 : ℝ), ∫⁻ S in Ioi (0 : ℝ), F' s S := by
            rw [lintegral_lintegral_swap hF_meas.aemeasurable]
        _ ≤ ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2)) *
              ENNReal.ofReal (2 * C * c ^ (-((d : ℝ) + α) / 2) *
                Real.Gamma (((d : ℝ) + α) / 2 + 1)) := by gcongr
        _ = ENNReal.ofReal (K * ‖x‖ ^ (-(d : ℝ) - α)) := by
            rw [← ENNReal.ofReal_mul (by positivity), hc_pow]; congr 1; dsimp [K]; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin_enn

/-- **[BMS] negative fractional moment finiteness** for the unit-time density: for $d \ge 1$ and
$0 \le \beta < d$, $\int_{\mathbb{R}^d} p_1(x)\,\|x\|^{-\beta}\,dx < \infty$. -/
theorem integrable_norm_rpow_neg_stableTimeOneDensity {d : ℕ} [NeZero d] {α C β : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hC : 0 < C) (hβ0 : 0 ≤ β) (hβd : β < d) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (stableTimeOneDensity d α C x) * edist x 0 ^ (-β) < ⊤ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, 0, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, NeZero.pos d⟩) h; simp at h0⟩⟩
  obtain ⟨M, _, hM⟩ := exists_stableTimeOneDensity_le (d := d) hα0 hα2 hC
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (stableTimeOneDensity d α C x) * edist x 0 ^ (-β)
  have hsplit : ∫⁻ x, f x ≤ (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, f x) +
      ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ, f x := by
    rw [← lintegral_add_compl f measurableSet_ball]
  have hout : ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ, f x ≤ 1 := by
    have hle : ∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
        f x ≤ ENNReal.ofReal (stableTimeOneDensity d α C x) := fun x hx ↦ by
      have h1x : (1 : ℝ≥0∞) ≤ edist x 0 := by
        simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
        simpa [edist_zero_right, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg x)] using
          ENNReal.ofReal_le_ofReal hx
      have hp : edist x 0 ^ (-β) ≤ 1 := by
        rcases hβ0.eq_or_lt with rfl | hβpos
        · simp
        · rw [ENNReal.rpow_neg]; exact ENNReal.inv_le_one.mpr (ENNReal.one_le_rpow h1x hβpos)
      dsimp only [f]; calc _ ≤ ENNReal.ofReal (stableTimeOneDensity d α C x) * 1 := by gcongr
        _ = _ := mul_one _
    calc ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ, f x
        ≤ ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
            ENNReal.ofReal (stableTimeOneDensity d α C x) :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_ball.compl hle)
      _ ≤ ∫⁻ x, ENNReal.ofReal (stableTimeOneDensity d α C x) := setLIntegral_le_lintegral _ _
      _ = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal
              (Integrable.of_integral_ne_zero (by
                rw [integral_stableTimeOneDensity_eq_one hα0 hα2 hC]; exact one_ne_zero))
              (ae_of_all _ (stableTimeOneDensity_nonneg d α C)),
            integral_stableTimeOneDensity_eq_one hα0 hα2 hC, ENNReal.ofReal_one]
  have hin : ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, f x < ⊤ := by
    have hrad : IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) • y ^ (-β)) (Ioo 0 1) volume := by
      have hi := (intervalIntegral.intervalIntegrable_rpow'
        (by linarith : -1 < ((d : ℝ) - 1 - β)) (a := 0) (b := 1)).1
      refine (hi.mono_set Ioo_subset_Ioc_self).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
      rw [smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hy.1,
        Nat.cast_sub (NeZero.pos d), Nat.cast_one]
      congr 1
    have hball_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (-β))
        (Metric.ball 0 1) volume := by
      simpa only [sub_zero] using (TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume)
        (f := fun y : ℝ ↦ y ^ (-β)) (c := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).mpr
        (by simpa [finrank_euclideanSpace_fin] using hrad)
    have hae_edist : (fun x : EuclideanSpace ℝ (Fin d) ↦ edist x 0 ^ (-β)) =ᵐ[volume]
        fun x ↦ ENNReal.ofReal (‖x‖ ^ (-β)) := by
      filter_upwards [compl_mem_ae_iff.mpr
        (by simp : volume ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0)] with x hx
      rw [edist_zero_right, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg x),
        ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hx)]
    have hle_in : ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, f x ≤
        ENNReal.ofReal M *
          ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, edist x 0 ^ (-β) := by
      rw [← lintegral_const_mul _ (measurable_edist_left.pow_const _)]
      exact lintegral_mono_ae (ae_of_all _ fun x ↦ by dsimp only [f]; gcongr; exact hM x)
    have hball_lt : ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, edist x 0 ^ (-β) < ⊤ := by
      rw [lintegral_congr_ae (ae_restrict_of_ae hae_edist)]
      calc ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ENNReal.ofReal (‖x‖ ^ (-β))
          = ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖‖x‖ ^ (-β)‖ₑ :=
            setLIntegral_congr_fun measurableSet_ball fun x _ ↦
              (Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)).symm
        _ < ⊤ := hball_int.2
    exact hle_in.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hball_lt)
  exact hsplit.trans_lt (ENNReal.add_lt_top.mpr ⟨hin, hout.trans_lt ENNReal.one_lt_top⟩)

namespace IsIsotropicStableLevyProcess

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
  {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}

/-- **[BMS] negative fractional moment bound** in `ℝ≥0∞`: for `d ≥ 1` and `0 ≤ β < d`,
$\int_\Omega \mathrm{edist}(X_1(\omega), 0)^{-\beta}\,d\mathbb{P}(\omega) < \infty$. -/
theorem lintegral_edist_rpow_neg_lt_top [NeZero d] (h : IsIsotropicStableLevyProcess P X α C)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβd : β < d) :
    ∫⁻ ω, edist (X 1 ω) 0 ^ (-β) ∂P < ⊤ := by
  have hm : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ edist y 0 ^ (-β)) :=
    measurable_edist_left.pow_const _
  rw [show (∫⁻ ω, edist (X 1 ω) 0 ^ (-β) ∂P) =
      ∫⁻ y : EuclideanSpace ℝ (Fin d), edist y 0 ^ (-β) ∂(P.map (X 1)) from
      (lintegral_map hm (h.isLevyProcess.measurable_eval zero_le_one)).symm,
    h.map_one_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _
      ((measurable_stableTimeOneDensity h.alpha_pos h.alpha_le_two h.scale_pos).ennreal_ofReal) hm]
  simp only [Pi.mul_apply]
  exact integrable_norm_rpow_neg_stableTimeOneDensity h.alpha_pos h.alpha_le_two h.scale_pos hβ0 hβd

/-- **[BMS] negative fractional moment integrability**: for `d ≥ 1` and `0 ≤ β < d`,
$\omega \mapsto \|X_1(\omega)\|^{-\beta}$ is $\mathbb{P}$-integrable. -/
theorem integrable_norm_rpow_neg [NeZero d] (h : IsIsotropicStableLevyProcess P X α C)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβd : β < d) :
    Integrable (fun ω ↦ ‖X 1 ω‖ ^ (-β)) P := by
  refine ⟨((h.isLevyProcess.measurable_eval zero_le_one).norm.pow_const _).aestronglyMeasurable, ?_⟩
  have hle : ∀ ω, ‖‖X 1 ω‖ ^ (-β)‖ₑ ≤ edist (X 1 ω) 0 ^ (-β) := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _), edist_zero_right, ← eNorm_norm,
      Real.eNorm_eq_ofReal (norm_nonneg _)]
    rcases eq_or_ne ‖X 1 ω‖ 0 with h0 | hne
    · rcases hβ0.eq_or_lt with rfl | hβpos
      · simp [h0]
      · rw [h0, Real.zero_rpow (neg_ne_zero.mpr hβpos.ne'), ENNReal.ofReal_zero]; exact bot_le
    · rw [ENNReal.ofReal_rpow_of_pos (lt_of_le_of_ne (norm_nonneg _) hne.symm)]
  exact (lintegral_mono hle).trans_lt (h.lintegral_edist_rpow_neg_lt_top hβ0 hβd)

end IsIsotropicStableLevyProcess

/-- Unit open-box hitting probability `P(|X 1 j| < 1 for all j)` under `stableTimeOneDensity`. -/
def stableBoxOneProb (d : ℕ) (α C : ℝ) : ℝ :=
  (volume.withDensity (fun y : EuclideanSpace ℝ (Fin d) ↦
    ENNReal.ofReal (stableTimeOneDensity d α C y))).real
      {y : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, |y j| < 1}

theorem stableBoxOneProb_def (d : ℕ) (α C : ℝ) :
    stableBoxOneProb d α C =
      (volume.withDensity (fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (stableTimeOneDensity d α C y))).real
          {y : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, |y j| < 1} := rfl

theorem stableBoxOneProb_pos {d : ℕ} {α C : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hC : 0 < C) :
    0 < stableBoxOneProb d α C := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ j : Fin d, |y j| < 1}
  let B_half : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ j : Fin d, |y j| ≤ 1 / 2}
  have hB_sub : B_half ⊆ B := fun y hy j ↦ (hy j).trans_lt (by norm_num)
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hB_half_pre : B_half = e ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Icc (-1 / 2 : ℝ) (1 / 2)) := by
    ext y
    simp only [B_half, mem_ofPred_eq, mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Icc, e, MeasurableEquiv.coe_toLp_symm]
    exact forall_congr' fun j ↦ by rw [abs_le]; constructor <;> intro h <;> constructor <;> linarith
  have hB_half_vol : volume B_half = 1 := by
    rw [hB_half_pre, hmp.measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    simp [Real.volume_Icc]; norm_num
  have hB_half_comp : IsCompact B_half := by
    have heq : B_half = (WithLp.equiv 2 (Fin d → ℝ)).symm ''
        (Set.univ.pi fun _ : Fin d ↦ Icc (-1 / 2 : ℝ) (1 / 2)) := by
      ext y
      simp only [B_half, mem_ofPred_eq, mem_image, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_Icc]
      refine ⟨fun h ↦ ⟨y.ofLp, fun j ↦ ⟨by linarith [(abs_le.mp (h j)).1],
          by linarith [(abs_le.mp (h j)).2]⟩, rfl⟩, ?_⟩
      rintro ⟨v, hv, rfl⟩ j; change |v j| ≤ 1 / 2
      rw [abs_le]; exact ⟨by linarith [(hv j).1], by linarith [(hv j).2]⟩
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
  obtain ⟨x₀, -, hmin⟩ := hB_half_comp.exists_isMinOn ⟨0, fun _ ↦ by norm_num⟩
    (continuous_stableTimeOneDensity hα0 hα2 hC).continuousOn
  let m : ℝ := stableTimeOneDensity d α C x₀
  have hm_pos : 0 < m := stableTimeOneDensity_pos hα0 hα2 hC x₀
  have hle_univ : (volume.withDensity fun y ↦
      ENNReal.ofReal (stableTimeOneDensity d α C y)) B ≤ 1 := by
    refine (measure_mono (subset_univ B)).trans_eq ?_
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_integral_ne_zero (by
          rw [integral_stableTimeOneDensity_eq_one hα0 hα2 hC]; exact one_ne_zero))
        (ae_of_all _ (stableTimeOneDensity_nonneg d α C)),
      integral_stableTimeOneDensity_eq_one hα0 hα2 hC, ENNReal.ofReal_one]
  have hlow : ENNReal.ofReal m ≤ (volume.withDensity fun y ↦
      ENNReal.ofReal (stableTimeOneDensity d α C y)) B := by
    calc ENNReal.ofReal m = ∫⁻ _ in B_half, ENNReal.ofReal m := by
          rw [setLIntegral_const, hB_half_vol, mul_one]
      _ ≤ ∫⁻ y in B_half, ENNReal.ofReal (stableTimeOneDensity d α C y) :=
          lintegral_mono_ae (ae_restrict_of_forall_mem hB_half_comp.measurableSet fun y hy ↦
            ENNReal.ofReal_le_ofReal (hmin hy))
      _ = (volume.withDensity fun y ↦ ENNReal.ofReal (stableTimeOneDensity d α C y)) B_half :=
          (withDensity_apply _ hB_half_comp.measurableSet).symm
      _ ≤ (volume.withDensity fun y ↦ ENNReal.ofReal (stableTimeOneDensity d α C y)) B :=
          measure_mono hB_sub
  rw [stableBoxOneProb_def, Measure.real, ENNReal.toReal_pos_iff]
  exact ⟨(ENNReal.ofReal_pos.mpr hm_pos).trans_le hlow, hle_univ.trans_lt ENNReal.one_lt_top⟩

theorem stableBoxOneProb_le_one {d : ℕ} {α C : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hC : 0 < C) :
    stableBoxOneProb d α C ≤ 1 := by
  let ν := volume.withDensity (fun y : EuclideanSpace ℝ (Fin d) ↦
    ENNReal.ofReal (stableTimeOneDensity d α C y))
  have : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_integral_ne_zero (by
          rw [integral_stableTimeOneDensity_eq_one hα0 hα2 hC]; exact one_ne_zero))
        (ae_of_all _ (stableTimeOneDensity_nonneg d α C)),
      integral_stableTimeOneDensity_eq_one hα0 hα2 hC, ENNReal.ofReal_one]⟩
  exact measureReal_le_one

namespace IsIsotropicStableLevyProcess

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
  {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}

theorem probReal_box_open_one_eq (h : IsIsotropicStableLevyProcess P X α C) :
    P.real {ω | ∀ j : Fin d, |X 1 ω j| < 1} = stableBoxOneProb d α C := by
  have hB_meas : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, |y j| < 1} := by
    rw [show {y : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, |y j| < 1} =
        ⋂ j : Fin d, {y : EuclideanSpace ℝ (Fin d) | |y j| < 1} from by ext y; simp]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt
      (continuous_abs.measurable.comp (PiLp.continuous_apply 2 _ j).measurable) measurable_const
  rw [stableBoxOneProb_def, ← h.map_one_eq_withDensity, Measure.real, Measure.real,
    Measure.map_apply (h.isLevyProcess.measurable_eval zero_le_one) hB_meas]; rfl

/-- Strict positivity of the unit-cube survival probability at time `1`:
`0 < P.real {ω | ∀ j : Fin d, |X 1 ω j| ≤ 1}`. -/
theorem probReal_box_one_pos (h : IsIsotropicStableLevyProcess P X α C) :
    0 < P.real {ω | ∀ j : Fin d, |X 1 ω j| ≤ 1} := by
  have : IsProbabilityMeasure P := h.isLevyProcess.isProbabilityMeasure
  calc 0 < stableBoxOneProb d α C := stableBoxOneProb_pos h.alpha_pos h.alpha_le_two h.scale_pos
    _ = P.real {ω | ∀ j : Fin d, |X 1 ω j| < 1} := h.probReal_box_open_one_eq.symm
    _ ≤ P.real {ω | ∀ j : Fin d, |X 1 ω j| ≤ 1} :=
        measureReal_mono fun ω hω j ↦ (hω j).le

end IsIsotropicStableLevyProcess

end DensityProperties

/-! ### Pruitt–Taylor [PT69] Uniform Expected Dyadic-Cube Cover Bound -/

section PruittTaylorCover

/-- Closed axis-aligned grid cube of side length `a` indexed by `z : Fin d → ℤ`:
$\prod_{j=1}^d [z_j a, (z_j + 1) a] \subseteq \mathbb{R}^d$. -/
def closedGridCube (d : ℕ) (a : ℝ) (z : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ j : Fin d, (z j : ℝ) * a ≤ y j ∧ y j ≤ ((z j : ℝ) + 1) * a}

theorem closedGridCube_def (d : ℕ) (a : ℝ) (z : Fin d → ℤ) :
    closedGridCube d a z =
      {y | ∀ j : Fin d, (z j : ℝ) * a ≤ y j ∧ y j ≤ ((z j : ℝ) + 1) * a} := rfl

@[simp, grind =]
theorem mem_closedGridCube_iff {d : ℕ} {a : ℝ} {z : Fin d → ℤ}
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ closedGridCube d a z ↔
      ∀ j : Fin d, (z j : ℝ) * a ≤ y j ∧ y j ≤ ((z j : ℝ) + 1) * a := Iff.rfl

@[measurability]
theorem measurableSet_closedGridCube (d : ℕ) (a : ℝ) (z : Fin d → ℤ) :
    MeasurableSet (closedGridCube d a z) := by
  rw [closedGridCube_def, show {y : EuclideanSpace ℝ (Fin d) |
      ∀ j : Fin d, (z j : ℝ) * a ≤ y j ∧ y j ≤ ((z j : ℝ) + 1) * a} =
      ⋂ j : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) ⁻¹'
        Icc ((z j : ℝ) * a) (((z j : ℝ) + 1) * a) from by ext y; simp]
  exact MeasurableSet.iInter fun j ↦ measurableSet_Icc.preimage
    (PiLp.continuous_apply 2 _ j).measurable

/-- Countable dyadic-sample grid-cube index cover of the path `X` over `[s₀, s₀ + c]` at side
length `a`: all `z : Fin d → ℤ` hit by `X (s₀ + k / 2 ^ n * c) ω` for some `n : ℕ` and
`k : Fin (2 ^ n + 1)`. -/
def dyadicPathCubeSet {Ω : Type*} {d : ℕ} (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (s₀ c a : ℝ) (ω : Ω) : Set (Fin d → ℤ) :=
  ⋃ n : ℕ, {z | ∃ k : Fin (2 ^ n + 1),
    X (s₀ + (k.val : ℝ) / (2 ^ n : ℝ) * c) ω ∈ closedGridCube d a z}

theorem dyadicPathCubeSet_def {Ω : Type*} {d : ℕ} (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (s₀ c a : ℝ) (ω : Ω) :
    dyadicPathCubeSet X s₀ c a ω = ⋃ n : ℕ, {z | ∃ k : Fin (2 ^ n + 1),
      X (s₀ + (k.val : ℝ) / (2 ^ n : ℝ) * c) ω ∈ closedGridCube d a z} := rfl

@[simp, grind =]
theorem mem_dyadicPathCubeSet_iff {Ω : Type*} {d : ℕ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {s₀ c a : ℝ} {ω : Ω} {z : Fin d → ℤ} :
    z ∈ dyadicPathCubeSet X s₀ c a ω ↔ ∃ n : ℕ, ∃ k : Fin (2 ^ n + 1),
      X (s₀ + (k.val : ℝ) / (2 ^ n : ℝ) * c) ω ∈ closedGridCube d a z := by
  simp [dyadicPathCubeSet_def]

private lemma dyadic_time_mem_Icc {s₀ c : ℝ} (hc : 0 < c) (n : ℕ) (k : Fin (2 ^ n + 1)) :
    s₀ + (k.val : ℝ) / (2 ^ n : ℝ) * c ∈ Icc s₀ (s₀ + c) := by
  have hk : (k.val : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  have hdiv : (k.val : ℝ) / (2 ^ n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hk
  exact ⟨le_add_of_nonneg_right (by positivity),
    add_le_add_right (mul_le_of_le_one_left hc.le hdiv) s₀⟩

theorem measurableSet_mem_dyadicPathCubeSet {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C s₀ c a : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hs₀ : 0 ≤ s₀) (hc : 0 < c) (z : Fin d → ℤ) :
    MeasurableSet {ω | z ∈ dyadicPathCubeSet X s₀ c a ω} := by
  have heq : {ω | z ∈ dyadicPathCubeSet X s₀ c a ω} = ⋃ n : ℕ, ⋃ k : Fin (2 ^ n + 1),
      (X (s₀ + (k.val : ℝ) / (2 ^ n : ℝ) * c)) ⁻¹' closedGridCube d a z := by
    ext ω; simp [dyadicPathCubeSet_def]
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun k ↦
    (measurableSet_closedGridCube d a z).preimage (hX.isLevyProcess.measurable_eval ?_)
  exact hs₀.trans (dyadic_time_mem_Icc hc n k).1

private lemma encard_toENNReal_eq_tsum_indicator {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (s : Set α) :
    ((s.encard : ℕ∞) : ℝ≥0∞) = ∑' z : α, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
  have hs : MeasurableSet s := s.to_countable.measurableSet
  rw [← Measure.count_apply hs, Measure.count, Measure.sum_apply _ hs]
  exact tsum_congr fun z ↦ Measure.dirac_apply' _ hs

@[fun_prop]
theorem measurable_encard_dyadicPathCubeSet {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C s₀ c a : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hs₀ : 0 ≤ s₀) (hc : 0 < c) :
    Measurable (fun ω ↦ ((dyadicPathCubeSet X s₀ c a ω).encard : ℝ≥0∞)) := by
  have heq : (fun ω ↦ ((dyadicPathCubeSet X s₀ c a ω).encard : ℝ≥0∞)) =
      fun ω ↦ ∑' z : Fin d → ℤ, ({ω' | z ∈ dyadicPathCubeSet X s₀ c a ω'}).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω := funext fun ω ↦ by
    rw [encard_toENNReal_eq_tsum_indicator]
    exact tsum_congr fun z ↦ by
      by_cases hz : z ∈ dyadicPathCubeSet X s₀ c a ω
      · rw [indicator_of_mem hz, indicator_of_mem (show ω ∈ {ω' | z ∈ _} from hz)]
      · rw [indicator_of_notMem hz, indicator_of_notMem (show ω ∉ {ω' | z ∈ _} from hz)]
  rw [heq]
  exact Measurable.tsum fun z ↦ measurable_const.indicator
    (measurableSet_mem_dyadicPathCubeSet hX hs₀ hc z)

/-- For every sample path `ω`, `dyadicPathCubeSet X s₀ c a ω` is a finite set of grid cubes. -/
theorem finite_dyadicPathCubeSet {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C s₀ c a : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hs₀ : 0 ≤ s₀) (hc : 0 < c) (ha : 0 < a)
    (ω : Ω) : (dyadicPathCubeSet X s₀ c a ω).Finite := by
  let a₀ : ℝ≥0 := ⟨s₀, hs₀⟩
  let b₀ : ℝ≥0 := ⟨s₀ + c, by linarith⟩
  have hbd := isBounded_image_of_isCadlag_of_isCompact (hX.isLevyProcess.isCadlag ω)
    (isCompact_Icc (a := a₀) (b := b₀))
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let F : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (⌈-R / a⌉ - 1) ⌊R / a⌋
  refine F.finite_toSet.subset fun z hz ↦ ?_
  rw [dyadicPathCubeSet_def, mem_iUnion] at hz
  obtain ⟨n, k, hk⟩ := hz
  let q : ℝ := s₀ + (k.val : ℝ) / (2 ^ n : ℝ) * c
  have hq : q ∈ Icc s₀ (s₀ + c) := dyadic_time_mem_Icc hc n k
  have hnorm : ‖X q ω‖ ≤ R := by
    have hmem : X q ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
      hR ⟨⟨q, hs₀.trans hq.1⟩, ⟨hq.1, hq.2⟩, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro j
  have hj_abs : |X q ω j| ≤ R := (PiLp.norm_apply_le (X q ω) j).trans hnorm
  have hj_cube := hk j
  rw [Finset.mem_Icc]
  constructor
  · rw [sub_le_iff_le_add, Int.ceil_le]; push_cast
    have h1 : -R ≤ ((z j : ℝ) + 1) * a := (neg_le_of_abs_le hj_abs).trans hj_cube.2
    linarith [(div_le_iff₀ ha).mpr h1]
  · rw [Int.le_floor]
    have h1 : (z j : ℝ) * a ≤ R := hj_cube.1.trans (le_of_abs_le hj_abs)
    exact (le_div_iff₀ ha).mpr h1

/-- Every point `X t ω` for `t ∈ [s₀, s₀ + c]` lies in at least one closed cube indexed by
`dyadicPathCubeSet X s₀ c a ω`. -/
theorem mem_biUnion_dyadicPathCubeSet {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C s₀ c a : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hs₀ : 0 ≤ s₀) (hc : 0 < c) (ha : 0 < a)
    (ω : Ω) {t : ℝ} (ht : t ∈ Icc s₀ (s₀ + c)) :
    X t ω ∈ ⋃ z ∈ dyadicPathCubeSet X s₀ c a ω, closedGridCube d a z := by
  rcases ht.2.eq_or_lt with rfl | ht_lt
  · refine mem_biUnion (x := fun j : Fin d ↦ ⌊X (s₀ + c) ω j / a⌋) ?_ ?_
    · refine mem_iUnion.mpr ⟨0, ⟨1, by decide⟩, ?_⟩
      have heq : s₀ + ((1 : ℕ) : ℝ) / ((2 : ℝ) ^ 0) * c = s₀ + c := by norm_num
      rw [heq]; intro j
      exact ⟨(le_div_iff₀ ha).mp (Int.floor_le _),
        (div_lt_iff₀ ha).mp (Int.lt_floor_add_one _) |>.le⟩
    · intro j
      exact ⟨(le_div_iff₀ ha).mp (Int.floor_le _),
        (div_lt_iff₀ ha).mp (Int.lt_floor_add_one _) |>.le⟩
  · have hcoord : ∀ j : Fin d, ∃ δ > 0, ∀ u : ℝ, |u - X t ω j| < δ →
        ∃ z : ℤ, (z : ℝ) * a ≤ X t ω j ∧ X t ω j ≤ ((z : ℝ) + 1) * a ∧
          (z : ℝ) * a ≤ u ∧ u ≤ ((z : ℝ) + 1) * a := by
      intro j
      by_cases hmult : ∃ m : ℤ, X t ω j = (m : ℝ) * a
      · rcases hmult with ⟨m, hm⟩
        refine ⟨a / 2, half_pos ha, fun u hu ↦ ?_⟩
        rw [abs_lt] at hu
        rcases le_or_gt u (X t ω j) with hux | hxu
        · refine ⟨m - 1, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
        · refine ⟨m, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
      · let m : ℤ := ⌊X t ω j / a⌋
        have hml : (m : ℝ) * a < X t ω j := lt_of_le_of_ne ((le_div_iff₀ ha).mp (Int.floor_le _))
          (fun h ↦ hmult ⟨m, h.symm⟩)
        have hmu : X t ω j < ((m : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one _)
        refine ⟨min (X t ω j - (m : ℝ) * a) (((m : ℝ) + 1) * a - X t ω j),
          lt_min (sub_pos.mpr hml) (sub_pos.mpr hmu), fun u hu ↦ ?_⟩
        rw [lt_min_iff, abs_lt, abs_lt] at hu
        exact ⟨m, hml.le, hmu.le, by linarith, by linarith⟩
    choose δ hδ_pos hδ_prop using hcoord
    let ε₀ : ℝ := if hd : 0 < d then
      (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ δ else 1
    have hε₀_pos : 0 < ε₀ := by
      dsimp [ε₀]; split_ifs with hd
      · exact (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_pos j
      · exact one_pos
    have hrc := continuousWithinAt_Ioi_of_isCadlag (f := fun r ↦ X r ω)
      (hX.isLevyProcess.isCadlag ω) (hs₀.trans ht.1)
    rw [Metric.continuousWithinAt_iff] at hrc
    obtain ⟨η, hη_pos, hball⟩ := hrc ε₀ hε₀_pos
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c / min η (s₀ + c - t)) one_lt_two
    have hc_div : c / (2 : ℝ) ^ n < min η (s₀ + c - t) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mpr
        ((div_lt_iff₀ (lt_min hη_pos (sub_pos.mpr ht_lt))).mp hn |>.trans_eq (mul_comm _ _))
    let kNat : ℕ := ⌊(t - s₀) / c * (2 : ℝ) ^ n⌋₊ + 1
    have hk_lt_pow : kNat < 2 ^ n + 1 := by
      have hfrac : (t - s₀) / c < 1 := (div_lt_one hc).mpr (by linarith)
      have hmul : (t - s₀) / c * (2 : ℝ) ^ n < (2 : ℝ) ^ n := by
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
      have hfl : ⌊(t - s₀) / c * (2 : ℝ) ^ n⌋₊ < 2 ^ n :=
        (Nat.floor_lt (mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) hc.le) (by positivity))).mpr
          (by exact_mod_cast hmul)
      omega
    let k : Fin (2 ^ n + 1) := ⟨kNat, hk_lt_pow⟩
    let q : ℝ := s₀ + (k.val : ℝ) / (2 ^ n : ℝ) * c
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have ht_lt_q : t < q := by
      have h1 : (t - s₀) / c * (2 : ℝ) ^ n < (k.val : ℝ) := by
        dsimp [k, kNat]; push_cast; exact Nat.lt_floor_add_one _
      have h2 : t - s₀ < (k.val : ℝ) / (2 ^ n : ℝ) * c := by
        have h1' : (t - s₀) / c < (k.val : ℝ) / (2 ^ n : ℝ) := (lt_div_iff₀ h2n).mpr h1
        calc t - s₀ = (t - s₀) / c * c := by field_simp [hc.ne']
          _ < (k.val : ℝ) / (2 ^ n : ℝ) * c := mul_lt_mul_of_pos_right h1' hc
      dsimp [q]; linarith
    have hq_le : q ≤ t + c / (2 : ℝ) ^ n := by
      have h1 : (⌊(t - s₀) / c * (2 : ℝ) ^ n⌋₊ : ℝ) ≤ (t - s₀) / c * (2 : ℝ) ^ n :=
        Nat.floor_le (mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) hc.le) h2n.le)
      have h2 : (k.val : ℝ) / (2 ^ n : ℝ) * c ≤ (t - s₀) + c / (2 : ℝ) ^ n := by
        dsimp [k, kNat]; push_cast
        calc ((⌊(t - s₀) / c * (2 : ℝ) ^ n⌋₊ : ℝ) + 1) / (2 ^ n : ℝ) * c
            ≤ ((t - s₀) / c * (2 : ℝ) ^ n + 1) / (2 ^ n : ℝ) * c := by gcongr
          _ = (t - s₀) + c / (2 : ℝ) ^ n := by field_simp [hc.ne', h2n.ne']
      dsimp [q]; linarith
    have hdist_q : dist q t < η := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_lt_q)]
      linarith [hc_div.trans_le (min_le_left η (s₀ + c - t))]
    have hXq_norm : ‖X q ω - X t ω‖ < ε₀ := by
      simpa [dist_eq_norm] using hball ht_lt_q hdist_q
    have hpair : ∀ j : Fin d, ∃ z : ℤ, (z : ℝ) * a ≤ X t ω j ∧ X t ω j ≤ ((z : ℝ) + 1) * a ∧
        (z : ℝ) * a ≤ X q ω j ∧ X q ω j ≤ ((z : ℝ) + 1) * a := fun j ↦ by
      have hd : 0 < d := Fin.pos j
      have hεj : ε₀ ≤ δ j := by
        dsimp [ε₀]; split_ifs
        exact Finset.inf'_le _ (Finset.mem_univ j)
      have hdiff : |X q ω j - X t ω j| < δ j :=
        ((PiLp.norm_apply_le (X q ω - X t ω) j).trans_lt (hXq_norm.trans_le hεj))
      exact hδ_prop j (X q ω j) hdiff
    choose z hz using hpair
    exact mem_biUnion (mem_iUnion.mpr ⟨n, k, fun j ↦ ⟨(hz j).2.2.1, (hz j).2.2.2⟩⟩)
      (fun j ↦ ⟨(hz j).1, (hz j).2.1⟩)

namespace IsIsotropicStableLevyProcess

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
  {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}

/-- **Pruitt–Taylor uniform dyadic-cube cover bound** [PT69]: for any isotropic $\alpha$-stable Lévy
process on $\mathbb{R}^d$, uniformly in all $s_0 \ge 0$ and $c > 0$ (with grid scale
$a = c^{1/\alpha}$),
$$\mathbb{E}\bigl[\#\{z \in \mathbb{Z}^d : Q_z \text{ hit by dyadic samples on }
  [s_0, s_0+c]\}\bigr] \le \frac{3^d}{\mathrm{stableBoxOneProb}(d, \alpha, C)} < \infty.$$ -/
theorem expected_dyadicPathCubeSet_encard_le (hX : IsIsotropicStableLevyProcess P X α C)
    {s₀ c : ℝ} (hs₀ : 0 ≤ s₀) (hc : 0 < c) :
    ∫⁻ ω, ((dyadicPathCubeSet X s₀ c (c ^ (1 / α)) ω).encard : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal ((3 : ℝ) ^ d / stableBoxOneProb d α C) := by
  have : IsProbabilityMeasure P := hX.isLevyProcess.isProbabilityMeasure
  let a : ℝ := c ^ (1 / α)
  have ha : 0 < a := Real.rpow_pos_of_pos hc _
  have hbp : 0 < stableBoxOneProb d α C :=
    stableBoxOneProb_pos hX.alpha_pos hX.alpha_le_two hX.scale_pos
  let S_n (n : ℕ) (ω : Ω) : Set (Fin d → ℤ) := {z | ∃ k : Fin (2 ^ n + 1),
    X (s₀ + (k.val : ℝ) / (2 ^ n : ℝ) * c) ω ∈ closedGridCube d a z}
  have hSn_mono : ∀ n ω, S_n n ω ⊆ S_n (n + 1) ω := by
    intro n ω z ⟨k, hk⟩
    refine ⟨⟨2 * k.val, by have := k.isLt; rw [pow_succ]; omega⟩, ?_⟩
    have hq_eq : s₀ + ((⟨2 * k.val, by have := k.isLt; rw [pow_succ]; omega⟩ :
          Fin (2 ^ (n + 1) + 1)).val : ℝ) / (2 ^ (n + 1) : ℝ) * c =
        s₀ + (k.val : ℝ) / (2 ^ n : ℝ) * c := by
      push_cast; rw [pow_succ]; ring
    rwa [hq_eq]
  have hSn_mono' : ∀ ω, Monotone (fun n ↦ S_n n ω) := fun ω ↦
    monotone_nat_of_le_succ fun n ↦ hSn_mono n ω
  have h_sup : (fun ω ↦ ((dyadicPathCubeSet X s₀ c a ω).encard : ℝ≥0∞)) =
      fun ω ↦ ⨆ n : ℕ, ((S_n n ω).encard : ℝ≥0∞) := funext fun ω ↦ by
    have hcov : dyadicPathCubeSet X s₀ c a ω = ⋃ n : ℕ, S_n n ω := rfl
    have hSn_m : ∀ n, MeasurableSet (S_n n ω) := fun n ↦ (S_n n ω).to_countable.measurableSet
    rw [hcov, ← Measure.count_apply (⋃ n : ℕ, S_n n ω).to_countable.measurableSet,
      (hSn_mono' ω).measure_iUnion]
    exact iSup_congr fun n ↦ Measure.count_apply (hSn_m n)
  have hSn_meas_encard : ∀ n, Measurable (fun ω ↦ ((S_n n ω).encard : ℝ≥0∞)) := fun n ↦ by
    have heq : (fun ω ↦ ((S_n n ω).encard : ℝ≥0∞)) =
        fun ω ↦ ∑' z : Fin d → ℤ, ({ω' | z ∈ S_n n ω'}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
      funext fun ω ↦ by
        rw [encard_toENNReal_eq_tsum_indicator]
        exact tsum_congr fun z ↦ by by_cases hz : z ∈ S_n n ω <;> simp [hz]
    rw [heq]
    refine Measurable.tsum fun z ↦ measurable_const.indicator ?_
    have hz_eq : {ω | z ∈ S_n n ω} = ⋃ k : Fin (2 ^ n + 1),
        (X (s₀ + (k.val : ℝ) / (2 ^ n : ℝ) * c)) ⁻¹' closedGridCube d a z := by
      ext ω; simp [S_n]
    rw [hz_eq]
    exact MeasurableSet.iUnion fun k ↦ (measurableSet_closedGridCube d a z).preimage
      (hX.isLevyProcess.measurable_eval (hs₀.trans (dyadic_time_mem_Icc hc n k).1))
  have h_step : ∀ n : ℕ, ∫⁻ ω, ((S_n n ω).encard : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal ((3 : ℝ) ^ d / stableBoxOneProb d α C) := by
    intro n
    let q (k : Fin (2 ^ n + 1)) : ℝ := s₀ + (k.val : ℝ) / (2 ^ n : ℝ) * c
    have hq_mem : ∀ k : Fin (2 ^ n + 1), q k ∈ Icc s₀ (s₀ + c) := fun k ↦
      dyadic_time_mem_Icc hc n k
    have hq_nonneg : ∀ k : Fin (2 ^ n + 1), 0 ≤ q k := fun k ↦ hs₀.trans (hq_mem k).1
    let A (z : Fin d → ℤ) (k : Fin (2 ^ n + 1)) : Set Ω :=
      {ω | X (q k) ω ∈ closedGridCube d a z ∧
        ∀ i : Fin (2 ^ n + 1), i < k → X (q i) ω ∉ closedGridCube d a z}
    let B (k : Fin (2 ^ n + 1)) : Set Ω :=
      {ω | ∀ j : Fin d, |X (s₀ + c) ω j - X (q k) ω j| < a}
    have hA_disj : ∀ z, Pairwise (Disjoint on A z) := fun z k₁ k₂ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]
      intro ω h₁ h₂
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact h₂.2 k₁ hlt h₁.1
      · exact hne rfl
      · exact h₁.2 k₂ hgt h₂.1
    have hA_meas : ∀ z k, MeasurableSet (A z k) := fun z k ↦ by
      have heq : A z k = (X (q k) ⁻¹' closedGridCube d a z) ∩
          ⋂ i : Fin (2 ^ n + 1), ⋂ (_ : i < k), (X (q i) ⁻¹' closedGridCube d a z)ᶜ := by
        ext ω; simp [A]
      rw [heq]
      exact ((measurableSet_closedGridCube d a z).preimage
        (hX.isLevyProcess.measurable_eval (hq_nonneg k))).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
          ((measurableSet_closedGridCube d a z).preimage
            (hX.isLevyProcess.measurable_eval (hq_nonneg i))).compl)
    have hA_union : ∀ z, {ω | z ∈ S_n n ω} = ⋃ k : Fin (2 ^ n + 1), A z k := by
      intro z; ext ω; constructor
      · intro hz
        classical
        let P_hit (m : ℕ) : Prop :=
          ∃ hm : m < 2 ^ n + 1, X (q ⟨m, hm⟩) ω ∈ closedGridCube d a z
        have hex : ∃ m, P_hit m := by rcases hz with ⟨k, hk⟩; exact ⟨k.val, k.isLt, hk⟩
        let m₀ : ℕ := Nat.find hex
        obtain ⟨hm₀, hit⟩ := Nat.find_spec hex
        refine mem_iUnion.mpr ⟨⟨m₀, hm₀⟩, hit, fun i hi hhit ↦ ?_⟩
        exact Nat.find_min hex (show i.val < m₀ from hi) ⟨i.isLt, hhit⟩
      · intro h; rcases mem_iUnion.mp h with ⟨k, hk, _⟩; exact ⟨k, hk⟩
    let qnn (j : Fin (2 ^ n + 1)) : ℝ≥0 := ⟨q j, hq_nonneg j⟩
    let τ : Fin (2 ^ n + 2) → ℝ≥0 := Fin.cases 0 qnn
    have hτ0 : (τ 0 : ℝ) = 0 := rfl
    have hτs : ∀ j : Fin (2 ^ n + 1), (τ j.succ : ℝ) = q j := fun j ↦ by
      change ((Fin.cases 0 qnn j.succ : ℝ≥0) : ℝ) = q j
      rw [Fin.cases_succ]; rfl
    have hτ_mono : Monotone τ := by
      refine Fin.cases (fun j _ ↦ bot_le) (fun i ↦ Fin.cases ?_ fun j hij ↦ ?_)
      · intro h; exact absurd (le_antisymm h bot_le) (Fin.succ_ne_zero _)
      · rw [← NNReal.coe_le_coe, hτs i, hτs j]
        dsimp only [q]; gcongr; exact Fin.succ_le_succ_iff.mp hij
    let Δ : Fin (2 ^ n + 1) → Ω → EuclideanSpace ℝ (Fin d) :=
      fun m ω ↦ X (τ m.succ : ℝ) ω - X (τ m.castSucc : ℝ) ω
    have hΔm : ∀ m, Measurable (Δ m) := fun m ↦
      (hX.isLevyProcess.measurable_eval (τ m.succ).val_nonneg).sub
        (hX.isLevyProcess.measurable_eval (τ m.castSucc).val_nonneg)
    have h_ind : iIndepFun Δ P := hX.isLevyProcess.hasIndepIncrements (2 ^ n + 1) τ hτ_mono
    have h_tel : ∀ (m : ℕ) (hm : m < 2 ^ n + 1) (ω : Ω),
        ∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ n + 1) ↦ r.val ≤ m), Δ r ω =
          X (q ⟨m, hm⟩) ω := by
      intro m
      induction m with
      | zero =>
        intro hm ω
        have hflt : Finset.univ.filter (fun r : Fin (2 ^ n + 1) ↦ r.val ≤ 0) = {⟨0, hm⟩} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hflt, Finset.sum_singleton]
        change X (τ (0 : Fin (2 ^ n + 1)).succ : ℝ) ω -
            X (τ (0 : Fin (2 ^ n + 1)).castSucc : ℝ) ω = _
        rw [hτs 0, show (0 : Fin (2 ^ n + 1)).castSucc = 0 from rfl, hτ0,
          hX.isLevyProcess.zero_apply ω, sub_zero]; rfl
      | succ m ih =>
        intro hm ω
        have hm' : m < 2 ^ n + 1 := Nat.lt_of_succ_lt hm
        have hflt : Finset.univ.filter (fun r : Fin (2 ^ n + 1) ↦ r.val ≤ m + 1) =
            insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun r : Fin (2 ^ n + 1) ↦ r.val ≤ m)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnot : (⟨m + 1, hm⟩ : Fin (2 ^ n + 1)) ∉
            Finset.univ.filter (fun r : Fin (2 ^ n + 1) ↦ r.val ≤ m) := fun h ↦
          Nat.not_succ_le_self m (Finset.mem_filter.mp h).2
        rw [hflt, Finset.sum_insert hnot, ih hm' ω]
        have hΔeq : Δ ⟨m + 1, hm⟩ ω = X (q ⟨m + 1, hm⟩) ω - X (q ⟨m, hm'⟩) ω := by
          change X (τ (⟨m + 1, hm⟩ : Fin (2 ^ n + 1)).succ : ℝ) ω -
              X (τ (⟨m + 1, hm⟩ : Fin (2 ^ n + 1)).castSucc : ℝ) ω = _
          rw [hτs ⟨m + 1, hm⟩,
            show (⟨m + 1, hm⟩ : Fin (2 ^ n + 1)).castSucc =
              (⟨m, hm'⟩ : Fin (2 ^ n + 1)).succ from Fin.ext rfl,
            hτs ⟨m, hm'⟩]
        rw [hΔeq]; abel
    have h_indep_AB : ∀ z k, P (A z k ∩ B k) = P (A z k) * P (B k) := by
      intro z k
      let I₁ : Finset (Fin (2 ^ n + 1)) :=
        Finset.univ.filter (fun m : Fin (2 ^ n + 1) ↦ m.val ≤ k.val)
      let I₂ : Finset (Fin (2 ^ n + 1)) :=
        Finset.univ.filter (fun m : Fin (2 ^ n + 1) ↦ k.val < m.val)
      have hdisj : Disjoint I₁ I₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hind := h_ind.indepFun_finset I₁ I₂ hdisj hΔm
      let S₁ : Set (I₁ → EuclideanSpace ℝ (Fin d)) :=
        {v | (∑ m : I₁, v m) ∈ closedGridCube d a z ∧ ∀ i : Fin (2 ^ n + 1), i < k →
          (∑ m : I₁, if m.val.val ≤ i.val then v m else 0) ∉ closedGridCube d a z}
      let S₂ : Set (I₂ → EuclideanSpace ℝ (Fin d)) :=
        {v | ∀ j : Fin d, |(∑ m : I₂, v m) j| < a}
      have hS₁ : MeasurableSet S₁ := by
        have heq : S₁ = ((fun v : I₁ → EuclideanSpace ℝ (Fin d) ↦ ∑ m : I₁, v m) ⁻¹'
              closedGridCube d a z) ∩
            ⋂ i : Fin (2 ^ n + 1), ⋂ (_ : i < k),
              ((fun v : I₁ → EuclideanSpace ℝ (Fin d) ↦
                ∑ m : I₁, if m.val.val ≤ i.val then v m else 0) ⁻¹' closedGridCube d a z)ᶜ := by
          ext v; simp [S₁]
        rw [heq]
        refine ((measurableSet_closedGridCube d a z).preimage
            (Finset.measurable_sum Finset.univ fun m _ ↦ measurable_pi_apply m)).inter ?_
        exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
          ((measurableSet_closedGridCube d a z).preimage
            (Finset.measurable_sum Finset.univ fun m _ ↦ by
              by_cases hm : m.val.val ≤ i.val
              · simp only [hm, ↓reduceIte]; exact measurable_pi_apply m
              · simp [hm])).compl
      have hS₂ : MeasurableSet S₂ := by
        rw [show S₂ = ⋂ j : Fin d, (fun v : I₂ → EuclideanSpace ℝ (Fin d) ↦
            |(∑ m : I₂, v m) j|) ⁻¹' Iio a from by ext v; simp [S₂]]
        exact MeasurableSet.iInter fun j ↦ measurableSet_Iio.preimage
          (continuous_abs.measurable.comp ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp
            (Finset.measurable_sum Finset.univ fun m _ ↦ measurable_pi_apply m)))
      have hA_pre : A z k = (fun ω (m : I₁) ↦ Δ m.val ω) ⁻¹' S₁ := by
        ext ω
        have hsum_i : ∀ (i : Fin (2 ^ n + 1)), i ≤ k →
            ∑ m : I₁, (if m.val.val ≤ i.val then Δ m.val ω else 0) = X (q i) ω := fun i hik ↦ by
          rw [Finset.univ_eq_attach, Finset.sum_attach I₁
            (fun m ↦ if m.val ≤ i.val then Δ m ω else 0),
            ← Finset.sum_filter]
          have hflt : I₁.filter (fun m : Fin (2 ^ n + 1) ↦ m.val ≤ i.val) =
              Finset.univ.filter (fun m : Fin (2 ^ n + 1) ↦ m.val ≤ i.val) := by
            ext m; simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
            · intro h; exact h.2
            · intro h; exact ⟨h.trans hik, h⟩
          rw [hflt]; exact h_tel i.val i.isLt ω
        have hsum_k : ∑ m : I₁, Δ m.val ω = X (q k) ω := by
          have hcon : ∑ m : I₁, Δ m.val ω =
              ∑ m : I₁, (if m.val.val ≤ k.val then Δ m.val ω else 0) :=
            Finset.sum_congr rfl fun m _ ↦ by simp [(Finset.mem_filter.mp m.property).2]
          exact hcon.trans (hsum_i k le_rfl)
        simp only [mem_preimage, S₁, mem_ofPred_eq, hsum_k]
        exact and_congr_right fun _ ↦ forall₂_congr fun i hik ↦ by rw [hsum_i i hik.le]
      have hB_pre : B k = (fun ω (m : I₂) ↦ Δ m.val ω) ⁻¹' S₂ := by
        ext ω
        have hsplit_univ : ∑ m : Fin (2 ^ n + 1), Δ m ω =
            (∑ m ∈ I₁, Δ m ω) + (∑ m ∈ I₂, Δ m ω) := by
          rw [← Finset.sum_union hdisj, show I₁ ∪ I₂ = Finset.univ from by
            ext m; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, iff_true]; exact le_or_gt m.val k.val]
        have hsum_all : ∑ m : Fin (2 ^ n + 1), Δ m ω = X (s₀ + c) ω := by
          have h_univ : (Finset.univ : Finset (Fin (2 ^ n + 1))) =
              Finset.univ.filter (fun r : Fin (2 ^ n + 1) ↦ r.val ≤ 2 ^ n) := by
            ext r; simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
            exact Nat.lt_succ_iff.mp r.isLt
          rw [h_univ, h_tel (2 ^ n) (Nat.lt_succ_self (2 ^ n)) ω]
          congr 2; dsimp [q]; push_cast; rw [div_self (by positivity), one_mul]
        have hsum_I₁ : ∑ m ∈ I₁, Δ m ω = X (q k) ω := h_tel k.val k.isLt ω
        have hsum_I₂ : ∑ m : I₂, Δ m ω = X (s₀ + c) ω - X (q k) ω := by
          rw [Finset.univ_eq_attach, Finset.sum_attach I₂ (fun m ↦ Δ m ω)]
          exact eq_sub_of_add_eq' (hsum_I₁ ▸ hsplit_univ.symm.trans hsum_all)
        simp only [B, S₂, mem_preimage, mem_ofPred_eq, hsum_I₂, PiLp.sub_apply]
      rw [hA_pre, hB_pre]
      exact hind.measure_inter_preimage_eq_mul S₁ S₂ hS₁ hS₂
    have hB_lb : ∀ k : Fin (2 ^ n + 1), ENNReal.ofReal (stableBoxOneProb d α C) ≤ P (B k) := by
      intro k
      let U : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ j : Fin d, |y j| < a}
      have hU_meas : MeasurableSet U := by
        rw [show U = ⋂ j : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ |y j|) ⁻¹' Iio a from by
          ext y; simp [U]]
        exact MeasurableSet.iInter fun j ↦ measurableSet_Iio.preimage
          (continuous_abs.measurable.comp (PiLp.continuous_apply 2 _ j).measurable)
      have hBk_eq : B k = (fun ω ↦ X (s₀ + c) ω - X (q k) ω) ⁻¹' U := rfl
      let r : ℝ := (s₀ + c) - q k
      have hr0 : 0 ≤ r := sub_nonneg.mpr (hq_mem k).2
      have hrc : r ≤ c := by have := (hq_mem k).1; dsimp [r]; linarith
      rw [hBk_eq, ← Measure.map_apply (f := fun ω ↦ X (s₀ + c) ω - X (q k) ω)
          ((hX.isLevyProcess.measurable_eval (by linarith)).fun_sub
            (hX.isLevyProcess.measurable_eval (hq_nonneg k))) hU_meas,
        hX.isLevyProcess.map_sub_eq (hq_nonneg k) (hq_mem k).2]
      rcases hr0.eq_or_lt with hr_zero | hr_pos
      · rw [show s₀ + c - q k = 0 from hr_zero.symm,
          Measure.map_apply (hX.isLevyProcess.measurable_eval le_rfl) hU_meas]
        have huniv : (X 0) ⁻¹' U = Set.univ := by
          ext ω; simp [U, hX.isLevyProcess.zero_apply ω, ha]
        rw [huniv, measure_univ]
        exact ENNReal.ofReal_le_one.mpr (stableBoxOneProb_le_one hX.alpha_pos hX.alpha_le_two
          hX.scale_pos)
      · have hscale : r ^ (1 / α) ≤ a := Real.rpow_le_rpow hr_pos.le hrc
          (div_nonneg zero_le_one hX.alpha_pos.le)
        let U₁ : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ j : Fin d, |y j| < 1}
        have hU₁_meas : MeasurableSet U₁ := by
          rw [show U₁ = ⋂ j : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ |y j|) ⁻¹' Iio 1 from by
            ext y; simp [U₁]]
          exact MeasurableSet.iInter fun j ↦ measurableSet_Iio.preimage
            (continuous_abs.measurable.comp (PiLp.continuous_apply 2 _ j).measurable)
        have hU₁_sub : U₁ ⊆ (fun x : EuclideanSpace ℝ (Fin d) ↦ r ^ (1 / α) • x) ⁻¹' U := by
          intro y hy j
          have hrpos : 0 < r ^ (1 / α) := Real.rpow_pos_of_pos hr_pos _
          simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hrpos]
          calc r ^ (1 / α) * |y j| < r ^ (1 / α) * 1 := mul_lt_mul_of_pos_left (hy j) hrpos
            _ ≤ a := by rw [mul_one]; exact hscale
        calc ENNReal.ofReal (stableBoxOneProb d α C)
            = ENNReal.ofReal (P.real {ω | ∀ j : Fin d, |X 1 ω j| < 1}) := by
              rw [hX.probReal_box_open_one_eq]
          _ = P {ω | ∀ j : Fin d, |X 1 ω j| < 1} := by
              rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
          _ = (P.map (X 1)) U₁ :=
              (Measure.map_apply (hX.isLevyProcess.measurable_eval zero_le_one) hU₁_meas).symm
          _ ≤ (P.map (X 1)) ((fun x : EuclideanSpace ℝ (Fin d) ↦ r ^ (1 / α) • x) ⁻¹' U) :=
              measure_mono hU₁_sub
          _ = (P.map (X r)) U := by
              rw [hX.map_eq_smul_map_one hr_pos.le,
                Measure.map_apply (continuous_const_smul _).measurable hU_meas]
    let E_end (z : Fin d → ℤ) : Set Ω :=
      {ω | ∀ j : Fin d, ((z j : ℝ) - 1) * a < X (s₀ + c) ω j ∧
        X (s₀ + c) ω j < ((z j : ℝ) + 2) * a}
    have hE_sub : ∀ z, (⋃ k : Fin (2 ^ n + 1), A z k ∩ B k) ⊆ E_end z := by
      intro z ω hω
      rcases mem_iUnion.mp hω with ⟨k, hAk, hBk⟩
      intro j
      have hcube := hAk.1 j
      have hdiff := abs_lt.mp (hBk j)
      constructor <;> linarith
    have h_card_end : ∀ ω, {z : Fin d → ℤ | ω ∈ E_end z}.encard ≤ (3 : ℝ≥0∞) ^ d := by
      intro ω
      let F : Finset (Fin d → ℤ) := Fintype.piFinset fun j : Fin d ↦
        Finset.Icc (⌊X (s₀ + c) ω j / a - 2⌋ + 1) (⌊X (s₀ + c) ω j / a - 2⌋ + 3)
      have hsub : {z : Fin d → ℤ | ω ∈ E_end z} ⊆ (F : Set (Fin d → ℤ)) := by
        intro z hz
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro j
        have hj := hz j
        have hlow : (⌊X (s₀ + c) ω j / a - 2⌋ : ℝ) < (z j : ℝ) :=
          (Int.floor_le _).trans_lt (by linarith [(div_lt_iff₀ ha).mpr hj.2])
        have hhi : (z j : ℝ) < (⌊X (s₀ + c) ω j / a - 2⌋ : ℝ) + 4 := by
          have hfl : X (s₀ + c) ω j / a - 2 < (⌊X (s₀ + c) ω j / a - 2⌋ : ℝ) + 1 :=
            Int.lt_floor_add_one _
          linarith [(lt_div_iff₀ ha).mpr hj.1]
        have hlow_z : ⌊X (s₀ + c) ω j / a - 2⌋ < z j := by exact_mod_cast hlow
        have hhi_z : z j < ⌊X (s₀ + c) ω j / a - 2⌋ + 4 := by exact_mod_cast hhi
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcard_F : (F.card : ℝ≥0∞) = (3 : ℝ≥0∞) ^ d := by
        have hc_eq : F.card = ∏ j : Fin d, 3 := by
          dsimp [F]; rw [Fintype.card_piFinset]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [Int.card_Icc]; omega
        rw [hc_eq, Finset.prod_const, Finset.card_fin]; norm_cast
      calc (({z : Fin d → ℤ | ω ∈ E_end z}.encard : ℕ∞) : ℝ≥0∞)
          ≤ ((F : Set (Fin d → ℤ)).encard : ℝ≥0∞) := by gcongr
        _ = (F.card : ℝ≥0∞) := by simp
        _ = (3 : ℝ≥0∞) ^ d := hcard_F
    have hE_meas : ∀ z, MeasurableSet (E_end z) := fun z ↦ by
      rw [show E_end z = ⋂ j : Fin d, ((fun y : EuclideanSpace ℝ (Fin d) ↦ y j) ∘ X (s₀ + c)) ⁻¹'
          Ioo (((z j : ℝ) - 1) * a) (((z j : ℝ) + 2) * a) from by ext ω; simp [E_end]]
      exact MeasurableSet.iInter fun j ↦ measurableSet_Ioo.preimage
        ((PiLp.continuous_apply 2 _ j).measurable.comp
          (hX.isLevyProcess.measurable_eval (by linarith)))
    have h_tsum_bound : ∑' z : Fin d → ℤ, P (E_end z) ≤ (3 : ℝ≥0∞) ^ d := by
      have h_ind_eq : ∀ z, P (E_end z) =
          ∫⁻ ω, (E_end z).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P := fun z ↦
        (lintegral_indicator_one (hE_meas z)).symm
      simp_rw [h_ind_eq]
      rw [← lintegral_tsum fun z ↦ (measurable_const.indicator (hE_meas z)).aemeasurable]
      calc ∫⁻ ω, ∑' z : Fin d → ℤ, (E_end z).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P
          = ∫⁻ ω, (({z : Fin d → ℤ | ω ∈ E_end z}.encard : ℕ∞) : ℝ≥0∞) ∂P := by
            refine lintegral_congr fun ω ↦ ?_
            rw [encard_toENNReal_eq_tsum_indicator]
            exact tsum_congr fun z ↦ by by_cases hz : ω ∈ E_end z <;> simp [hz]
        _ ≤ ∫⁻ _, (3 : ℝ≥0∞) ^ d ∂P := lintegral_mono h_card_end
        _ = (3 : ℝ≥0∞) ^ d := by simp
    have h_mul_chain : ENNReal.ofReal (stableBoxOneProb d α C) *
        ∫⁻ ω, ((S_n n ω).encard : ℝ≥0∞) ∂P ≤ (3 : ℝ≥0∞) ^ d := by
      have h_lhs : ∫⁻ ω, ((S_n n ω).encard : ℝ≥0∞) ∂P =
          ∑' z : Fin d → ℤ, P {ω | z ∈ S_n n ω} := by
        have heq : (fun ω ↦ ((S_n n ω).encard : ℝ≥0∞)) =
            fun ω ↦ ∑' z : Fin d → ℤ, ({ω' | z ∈ S_n n ω'}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
          funext fun ω ↦ by
            rw [encard_toENNReal_eq_tsum_indicator]
            exact tsum_congr fun z ↦ by by_cases hz : z ∈ S_n n ω <;> simp [hz]
        have hm_set : ∀ z, MeasurableSet {ω | z ∈ S_n n ω} := fun z ↦ by
          rw [hA_union z]; exact MeasurableSet.iUnion fun k ↦ hA_meas z k
        rw [heq, lintegral_tsum fun z ↦ (measurable_const.indicator (hm_set z)).aemeasurable]
        exact tsum_congr fun z ↦ lintegral_indicator_one (hm_set z)
      rw [h_lhs, ← ENNReal.tsum_mul_left]
      calc ∑' z : Fin d → ℤ, ENNReal.ofReal (stableBoxOneProb d α C) * P {ω | z ∈ S_n n ω}
          = ∑' z : Fin d → ℤ,
              ∑' k : Fin (2 ^ n + 1), ENNReal.ofReal (stableBoxOneProb d α C) * P (A z k) := by
            refine tsum_congr fun z ↦ ?_
            rw [hA_union z, measure_iUnion (hA_disj z) (hA_meas z), tsum_fintype,
              Finset.mul_sum, tsum_fintype]
        _ ≤ ∑' z : Fin d → ℤ, ∑' k : Fin (2 ^ n + 1), P (A z k) * P (B k) := by
            refine tsum_le_tsum fun z ↦ tsum_le_tsum fun k ↦ ?_
            rw [mul_comm (ENNReal.ofReal _)]; gcongr; exact hB_lb k
        _ = ∑' z : Fin d → ℤ, P (⋃ k : Fin (2 ^ n + 1), A z k ∩ B k) := by
            refine tsum_congr fun z ↦ ?_
            have hdisj_AB : Pairwise (Disjoint on fun k ↦ A z k ∩ B k) := fun k₁ k₂ hne ↦
              (hA_disj z hne).mono inter_subset_left inter_subset_left
            have hm_B : ∀ k, MeasurableSet (B k) := fun k ↦ by
              rw [show B k = ⋂ j : Fin d, (fun ω ↦ |X (s₀ + c) ω j - X (q k) ω j|) ⁻¹' Iio a from
                by ext ω; simp [B]]
              exact MeasurableSet.iInter fun j ↦ measurableSet_Iio.preimage
                (continuous_abs.measurable.comp ((PiLp.continuous_apply 2 _ j).measurable.comp
                  ((hX.isLevyProcess.measurable_eval (by linarith)).sub
                    (hX.isLevyProcess.measurable_eval (hq_nonneg k)))))
            rw [measure_iUnion hdisj_AB (fun k ↦ (hA_meas z k).inter (hm_B k))]
            exact tsum_congr fun k ↦ (h_indep_AB z k).symm
        _ ≤ ∑' z : Fin d → ℤ, P (E_end z) :=
            tsum_le_tsum fun z ↦ measure_mono (hE_sub z)
        _ ≤ (3 : ℝ≥0∞) ^ d := h_tsum_bound
    have hbp_ne0 : ENNReal.ofReal (stableBoxOneProb d α C) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hbp).ne'
    calc ∫⁻ ω, ((S_n n ω).encard : ℝ≥0∞) ∂P
        ≤ (3 : ℝ≥0∞) ^ d / ENNReal.ofReal (stableBoxOneProb d α C) :=
          ENNReal.le_div_iff_mul_le (Or.inl hbp_ne0) (Or.inl ENNReal.ofReal_ne_top) |>.mpr
            (by rw [mul_comm]; exact h_mul_chain)
      _ = ENNReal.ofReal ((3 : ℝ) ^ d / stableBoxOneProb d α C) := by
          rw [ENNReal.ofReal_div_of_pos hbp, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [h_sup, lintegral_iSup hSn_meas_encard (fun m n hmn ω ↦ by
    gcongr; exact hSn_mono' ω hmn)]
  exact iSup_le h_step

end IsIsotropicStableLevyProcess

/-- **Uniform expected dyadic-cube cover theorem** (Pruitt–Taylor [PT69]): for every
`d : ℕ` and isotropic `α`-stable Lévy process `X` on `ℝ^d` (`0 < α ≤ 2`, `C > 0`), there exists
`C_cov : ℝ` (depending only on `d, α, C`) such that for all `s₀ ≥ 0` and `c > 0`, the random
dyadic cube cover `S = dyadicPathCubeSet X s₀ c (c ^ (1 / α))` has finite cardinality bounded by
a measurable `M : Ω → ℝ≥0∞` with `∫⁻ ω, M ω ∂P ≤ ENNReal.ofReal C_cov`, and covers the entire
path image `X ([s₀, s₀ + c]) ω`. -/
theorem exists_stable_expected_cube_cover {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) :
    ∃ C_cov : ℝ, 0 < C_cov ∧ ∀ {s₀ c : ℝ}, 0 ≤ s₀ → 0 < c →
      ∃ (M : Ω → ℝ≥0∞) (S : Ω → Set (Fin d → ℤ)),
        Measurable M ∧
        (∫⁻ ω, M ω ∂P ≤ ENNReal.ofReal C_cov) ∧
        (∀ ω, (S ω).Finite ∧ ((S ω).ncard : ℝ≥0∞) ≤ M ω) ∧
        ∀ ω, ∀ t ∈ Icc s₀ (s₀ + c),
          X t ω ∈ ⋃ z ∈ S ω, closedGridCube d (c ^ (1 / α)) z := by
  have hbp : 0 < stableBoxOneProb d α C :=
    stableBoxOneProb_pos hX.alpha_pos hX.alpha_le_two hX.scale_pos
  refine ⟨(3 : ℝ) ^ d / stableBoxOneProb d α C, div_pos (by positivity) hbp,
    fun {s₀ c} hs₀ hc ↦ ?_⟩
  let a : ℝ := c ^ (1 / α)
  have ha : 0 < a := Real.rpow_pos_of_pos hc _
  refine ⟨fun ω ↦ ((dyadicPathCubeSet X s₀ c a ω).encard : ℝ≥0∞),
    dyadicPathCubeSet X s₀ c a,
    measurable_encard_dyadicPathCubeSet hX hs₀ hc,
    hX.expected_dyadicPathCubeSet_encard_le hs₀ hc,
    fun ω ↦ ⟨finite_dyadicPathCubeSet hX hs₀ hc ha ω, ?_⟩,
    fun ω _ ht ↦ mem_biUnion_dyadicPathCubeSet hX hs₀ hc ha ω ht⟩
  rw [Set.ncard_def]
  exact ENat.toENNReal_mono (ENat.natCast_toNat_le_self _)

end PruittTaylorCover

end ProbabilityTheory
