module

public import PaperLib.Analysis.HyperbolicHarmonic.BoundaryJacobian

import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison

/-!
# Euclidean Poisson Bridge for `genPoissonIntegral 1 (dim E / 2)`

This module establishes the Euclidean Poisson bridge `(α, β) = (1, dim E / 2)` on top of
`PaperLib.Analysis.HyperbolicHarmonic.BoundaryJacobian`:

* `InnerProductSpace.genPoissonKernel_one_half_dim_euclideanSpace`:
  identification of `genPoissonKernel 1 (n / 2)` on `EuclideanSpace ℝ (Fin n)` (`n ≠ 0`) with
  `n * volume.real (ball 0 1) * TauCeti.ballPoissonKernel n`.
* `InnerProductSpace.harmonicOnNhd_genPoissonKernel_one_half_dim`,
  `InnerProductSpace.contDiffOn_genPoissonIntegral_one_half_dim`,
  `InnerProductSpace.harmonicOnNhd_genPoissonIntegral_one_half_dim`:
  Euclidean harmonicity of `genPoissonKernel 1 (dim E / 2)` on `{y}ᶜ` and `C^∞` smoothness plus
  Euclidean harmonicity of `genPoissonIntegral 1 (dim E / 2) f` on `Metric.ball (0 : E) 1`.
* `InnerProductSpace.tendsto_genPoissonIntegral_one_half_dim_nhdsWithin_ball`,
  `InnerProductSpace.tendsto_uniformly_genPoissonIntegral_one_half_dim_smul`:
  boundary attainment and uniform radial convergence for continuous sphere data `f`.
* `InnerProductSpace.exists_harmonicOnNhd_continuousOn_closedBall_eq_genPoissonIntegral`,
  `InnerProductSpace.eqOn_genPoissonIntegral_one_half_dim_of_harmonicOnNhd_continuousOn`:
  continuous Dirichlet existence and representation on `Metric.ball (0 : E) 1`.

## References

* Adel Khalfallah, Bojana Purtić, Miodrag Mateljević, *Schwarz-Pick Lemma for Harmonic and
  Hyperbolic Harmonic Functions*, arXiv:2111.02618 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace InnerProductSpace

open Filter Function Laplacian MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

section EuclideanBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- On `EuclideanSpace ℝ (Fin n)` with `n ≠ 0`, the generalized `(1, n / 2)`-Poisson kernel equals
`n * volume.real (ball 0 1) * TauCeti.ballPoissonKernel n x y`. -/
theorem genPoissonKernel_one_half_dim_euclideanSpace (n : ℕ) (hn0 : n ≠ 0)
    (x y : EuclideanSpace ℝ (Fin n)) :
    genPoissonKernel 1 ((n : ℝ) / 2) x y =
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) *
        TauCeti.ballPoissonKernel n x y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hvol_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    TauCeti.volume_real_unitBall_pos n
  rw [genPoissonKernel_def, TauCeti.ballPoissonKernel_def, Real.rpow_one,
    show 2 * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast]
  field_simp [hn_pos.ne', hvol_pos.ne']

/-- **Harmonicity of the Euclidean Poisson kernel `genPoissonKernel 1 (dim E / 2)`**:
for every `y ∈ sphere (0 : E) 1`, `x ↦ genPoissonKernel 1 (dim E / 2) x y` is Euclidean harmonic
on `{y}ᶜ`, hence throughout `ball (0 : E) 1`. -/
theorem harmonicOnNhd_genPoissonKernel_one_half_dim {y : E} (hy : y ∈ sphere (0 : E) 1) :
    HarmonicOnNhd (fun x : E ↦ genPoissonKernel 1 ((Module.finrank ℝ E : ℝ) / 2) x y) {y}ᶜ := by
  let n : ℕ := Module.finrank ℝ E
  have hn0 : n ≠ 0 := by
    intro h0
    have : Subsingleton E := Module.finrank_zero_iff.mp h0
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    rw [Subsingleton.elim y 0, norm_zero] at hy1; norm_num at hy1
  let L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
  have hLy_norm : ‖L y‖ = 1 := by rw [L.norm_map]; exact mem_sphere_zero_iff_norm.mp hy
  let c : ℝ := (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hball : HarmonicOnNhd
      (fun z : EuclideanSpace ℝ (Fin n) ↦ c • TauCeti.ballPoissonKernel n z (L y)) {L y}ᶜ := by
    have hK := TauCeti.harmonicOnNhd_ballPoissonKernel_left (n := n) hLy_norm
    intro z hz
    exact (hK z hz).const_smul
  have hpre : L ⁻¹' ({L y}ᶜ : Set (EuclideanSpace ℝ (Fin n))) = ({y}ᶜ : Set E) := by
    ext x; simp [L.injective.eq_iff]
  have hcomp := (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff L).mpr hball
  rw [hpre] at hcomp
  intro x hx
  refine (harmonicAt_congr_nhds (eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hx)
    fun z _ ↦ ?_)).mp (hcomp x hx)
  dsimp only [Function.comp_apply]
  rw [smul_eq_mul, ← genPoissonKernel_one_half_dim_euclideanSpace n hn0 (L z) (L y),
    genPoissonKernel_linearIsometryEquiv]

variable [MeasurableSpace E] [BorelSpace E]

/-- **Smoothness (`C^∞`) of `genPoissonIntegral 1 (dim E / 2) f`** on `ball (0 : E) 1` for
integrable boundary data `f`. -/
theorem contDiffOn_genPoissonIntegral_one_half_dim {f : sphere (0 : E) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure E)) :
    ContDiffOn ℝ ∞ (genPoissonIntegral 1 ((Module.finrank ℝ E : ℝ) / 2) f) (ball (0 : E) 1) :=
  contDiffOn_genPoissonIntegral 1 ((Module.finrank ℝ E : ℝ) / 2) hf

/-- **Euclidean harmonicity of `genPoissonIntegral 1 (dim E / 2) f`** on `ball (0 : E) 1`. -/
theorem harmonicOnNhd_genPoissonIntegral_one_half_dim (f : sphere (0 : E) 1 → ℝ) :
    HarmonicOnNhd (genPoissonIntegral 1 ((Module.finrank ℝ E : ℝ) / 2) f) (ball (0 : E) 1) := by
  let n : ℕ := Module.finrank ℝ E
  let L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
  let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun w ↦ f ⟨L.symm w, by simp⟩
  have hbridge : genPoissonIntegral 1 ((n : ℝ) / 2) f = (TauCeti.ballPoissonIntegral g) ∘ L := by
    ext x
    rw [Function.comp_apply, ← genPoissonIntegral_one_half_dim_eq_ballPoissonIntegral n g (L x),
      ← genPoissonIntegral_comp_linearIsometryEquiv 1 ((n : ℝ) / 2) L g x]
    congr 1; ext y; simp [g]
  have hball_pre : L ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ball (0 : E) 1 := by ext x; simp
  have hg_harm : HarmonicOnNhd (TauCeti.ballPoissonIntegral g)
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    TauCeti.harmonicOnNhd_ballPoissonIntegral.mono fun z hz hs ↦
      (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp hs)
  have hcomp := (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff L).mpr hg_harm
  rw [hball_pre] at hcomp
  change HarmonicOnNhd (genPoissonIntegral 1 ((n : ℝ) / 2) f) (ball (0 : E) 1)
  rwa [hbridge]

/-- **Boundary attainment of `genPoissonIntegral 1 (dim E / 2) f`** at every `ζ ∈ sphere 0 1`
for continuous `f`. -/
theorem tendsto_genPoissonIntegral_one_half_dim_nhdsWithin_ball
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) (ζ : sphere (0 : E) 1) :
    Tendsto (genPoissonIntegral 1 ((Module.finrank ℝ E : ℝ) / 2) f)
      (𝓝[ball (0 : E) 1] (ζ : E)) (𝓝 (f ζ)) := by
  let n : ℕ := Module.finrank ℝ E
  let L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
  let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun w ↦ f ⟨L.symm w, by simp⟩
  have hL_cont : Continuous (fun w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (⟨L.symm (w : EuclideanSpace ℝ (Fin n)), by simp⟩ : sphere (0 : E) 1)) :=
    (L.symm.continuous.comp continuous_subtypeVal).subtype_mk _
  have hg_cont : Continuous g := hf.comp hL_cont
  let Lζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨L ζ, by simp⟩
  have hlim := TauCeti.tendsto_ballPoissonIntegral hg_cont Lζ
  have hmap : Tendsto L (𝓝[ball (0 : E) 1] (ζ : E))
      (𝓝[ball (0 : EuclideanSpace ℝ (Fin n)) 1] (Lζ : EuclideanSpace ℝ (Fin n))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(L.continuous.tendsto (ζ : E)).mono_left nhdsWithin_le_nhds,
      ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    rwa [mem_ball_zero_iff, L.norm_map, ← mem_ball_zero_iff]
  have hcomp := hlim.comp hmap
  have hbridge : genPoissonIntegral 1 ((n : ℝ) / 2) f =
      (TauCeti.ballPoissonIntegral g) ∘ L := by
    ext x
    rw [Function.comp_apply, ← genPoissonIntegral_one_half_dim_eq_ballPoissonIntegral n g (L x),
      ← genPoissonIntegral_comp_linearIsometryEquiv 1 ((n : ℝ) / 2) L g x]
    congr 1; ext y; simp [g]
  have hgLζ : g Lζ = f ζ := by simp [g, Lζ]
  change Tendsto (genPoissonIntegral 1 ((n : ℝ) / 2) f) (𝓝[ball (0 : E) 1] (ζ : E)) (𝓝 (f ζ))
  simpa only [← hbridge, hgLζ] using hcomp

private lemma abs_genPoissonIntegral_one_half_dim_sub_le (hd : 1 ≤ Module.finrank ℝ E)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) {M ε δ : ℝ}
    (hM_nn : 0 ≤ M) (hM : ∀ y : sphere (0 : E) 1, |f y| ≤ M)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ)
    (hnear_f : ∀ y ζ : sphere (0 : E) 1, dist y ζ < δ → |f y - f ζ| < ε)
    {x : E} (hx : x ∈ ball (0 : E) 1) {ζ : sphere (0 : E) 1}
    (hxζ : ‖x - (ζ : E)‖ ≤ δ / 2) :
    |genPoissonIntegral 1 ((Module.finrank ℝ E : ℝ) / 2) f x - f ζ| ≤
      ε + 2 * M * (2 * ‖x - (ζ : E)‖ / (δ / 2) ^ (Module.finrank ℝ E)) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set σ := TauCeti.Probability.uniformSphereMeasure E
  set n : ℕ := Module.finrank ℝ E
  have hf_int : Integrable f σ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hP_nn : ∀ y : sphere (0 : E) 1,
      0 ≤ genPoissonKernel 1 ((n : ℝ) / 2) x (y : E) :=
    fun y ↦ genPoissonKernel_nonneg 1 ((n : ℝ) / 2) hx y.property
  have hP_int : Integrable (fun y : sphere (0 : E) 1 ↦
      genPoissonKernel 1 ((n : ℝ) / 2) x (y : E)) σ :=
    (continuous_genPoissonKernel_on_sphere 1 ((n : ℝ) / 2) hx).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hP_tot : ∫ y : sphere (0 : E) 1, genPoissonKernel 1 ((n : ℝ) / 2) x (y : E) ∂σ = 1 :=
    integral_genPoissonKernel_one_half_dim hd hx
  have hdiff : genPoissonIntegral 1 ((n : ℝ) / 2) f x - f ζ =
      ∫ y : sphere (0 : E) 1,
        genPoissonKernel 1 ((n : ℝ) / 2) x (y : E) * (f y - f ζ) ∂σ := by
    have hconst : genPoissonIntegral 1 ((n : ℝ) / 2) (fun _ ↦ f ζ) x = f ζ := by
      rw [genPoissonIntegral_def, integral_mul_const, hP_tot, one_mul]
    conv_lhs => rw [← hconst]
    rw [← genPoissonIntegral_sub 1 ((n : ℝ) / 2) hx hf_int (integrable_const _),
      genPoissonIntegral_def]
    rfl
  have hsub_int : Integrable (fun y : sphere (0 : E) 1 ↦
      genPoissonKernel 1 ((n : ℝ) / 2) x (y : E) * (f y - f ζ)) σ :=
    integrable_genPoissonKernel_mul 1 ((n : ℝ) / 2) hx (hf_int.sub (integrable_const _))
  set B : ℝ := 2 * M * (2 * ‖x - (ζ : E)‖ / (δ / 2) ^ n)
  have hB_nn : 0 ≤ B := by positivity
  have hpw : ∀ y : sphere (0 : E) 1,
      ‖genPoissonKernel 1 ((n : ℝ) / 2) x (y : E) * (f y - f ζ)‖ ≤
        ε * genPoissonKernel 1 ((n : ℝ) / 2) x (y : E) + B := fun y ↦ by
    rw [norm_mul, Real.norm_of_nonneg (hP_nn y), Real.norm_eq_abs]
    by_cases hyζ : dist y ζ < δ
    · have hlt := (hnear_f y ζ hyζ).le
      have h1 := mul_le_mul_of_nonneg_left hlt (hP_nn y)
      linarith
    · have hyζ_ge : δ ≤ ‖(y : E) - (ζ : E)‖ := by
        simpa [Subtype.dist_eq, dist_eq_norm] using not_lt.mp hyζ
      have hxy_ge : δ / 2 ≤ ‖x - (y : E)‖ := by
        have htri : ‖(y : E) - (ζ : E)‖ ≤ ‖(y : E) - x‖ + ‖x - (ζ : E)‖ :=
          norm_sub_le_norm_sub_add_norm_sub (y : E) x (ζ : E)
        rw [norm_sub_rev (y : E) x] at htri
        linarith
      have h1x2_le : 1 - ‖x‖ ^ 2 ≤ 2 * ‖x - (ζ : E)‖ := by
        have hζ1 : ‖(ζ : E)‖ = 1 := norm_eq_of_mem_sphere ζ
        have h1x : 1 - ‖x‖ ≤ ‖x - (ζ : E)‖ := by
          simpa only [hζ1, norm_sub_rev] using norm_sub_norm_le (ζ : E) x
        have hx_norm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
        nlinarith [norm_nonneg x]
      have hK_le : genPoissonKernel 1 ((n : ℝ) / 2) x (y : E) ≤
          2 * ‖x - (ζ : E)‖ / (δ / 2) ^ n := by
        rw [genPoissonKernel_def, Real.rpow_one,
          show 2 * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast]
        refine div_le_div₀ (by positivity) h1x2_le (by positivity) ?_
        exact pow_le_pow_left₀ (by positivity) hxy_ge n
      have hf_le : |f y - f ζ| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hM y, hM ζ])
      have hmul := mul_le_mul hK_le hf_le (abs_nonneg _) (by positivity)
      have hmul' : genPoissonKernel 1 ((n : ℝ) / 2) x (y : E) * |f y - f ζ| ≤ B := by
        simpa only [B, mul_comm (2 * M)] using hmul
      linarith [mul_nonneg hε (hP_nn y)]
  rw [hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hsub_int.norm
    ((hP_int.const_mul ε).add (integrable_const B)) hpw).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add (hP_int.const_mul ε) (integrable_const B), integral_const_mul,
    hP_tot, mul_one, integral_const, probReal_univ, one_smul]

/-- **Uniform radial boundary convergence of `genPoissonIntegral 1 (dim E / 2)`**: in dimension
`1 ≤ Module.finrank ℝ E`, for every continuous `f : sphere (0 : E) 1 → ℝ`,
`r ↦ (ζ ↦ genPoissonIntegral 1 (dim E / 2) f (r • ζ))` converges uniformly to `f` as
`r → 1⁻`. -/
theorem tendsto_uniformly_genPoissonIntegral_one_half_dim_smul (hd : 1 ≤ Module.finrank ℝ E)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    TendstoUniformly
      (fun (r : ℝ) (ζ : sphere (0 : E) 1) ↦
        genPoissonIntegral 1 ((Module.finrank ℝ E : ℝ) / 2) f (r • (ζ : E)))
      f (𝓝[<] 1) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨ζ₀, hζ₀⟩ := (NormedSpace.sphere_nonempty (E := E)).mpr (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hM' : ∀ y : sphere (0 : E) 1, |f y| ≤ M :=
    fun y ↦ by simpa [Real.norm_eq_abs] using hM y (mem_univ y)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM' ⟨ζ₀, hζ₀⟩)
  set n : ℕ := Module.finrank ℝ E
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε / 2) (half_pos hε)
  have hlim0 : Tendsto (fun r : ℝ ↦ 2 * M * (2 * (1 - r) / (δ / 2) ^ n)) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ 2 * M * (2 * (1 - r) / (δ / 2) ^ n)) := by fun_prop
    simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT (max_lt (zero_lt_one : (0 : ℝ) < 1)
      (sub_lt_self 1 (half_pos hδ_pos))),
    hlim0.eventually (Iio_mem_nhds (half_pos hε))] with r hr hr_small ζ
  have hr0 : 0 < r := lt_of_le_of_lt (le_max_left 0 _) hr.1
  have hr1 : r < 1 := hr.2
  have hr_ball : r • (ζ : E) ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere ζ, mul_one]
    exact hr1
  have hnorm_sub : ‖r • (ζ : E) - (ζ : E)‖ = 1 - r := by
    rw [show r • (ζ : E) - (ζ : E) = (r - 1) • (ζ : E) by rw [sub_smul, one_smul],
      norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hr1), neg_sub]
  have hxζ : ‖r • (ζ : E) - (ζ : E)‖ ≤ δ / 2 := by
    rw [hnorm_sub]; linarith [le_of_max_le_right hr.1.le]
  have hbd := abs_genPoissonIntegral_one_half_dim_sub_le hd hf hM_nn hM' (half_pos hε).le hδ_pos
    (fun y z hyz ↦ by simpa [Real.dist_eq] using hδ hyz) hr_ball hxζ
  rw [hnorm_sub] at hbd
  rw [Real.dist_eq, abs_sub_comm]
  exact hbd.trans_lt (by linarith [mem_Iio.mp hr_small])

/-- **Continuous Dirichlet existence for `Δ` on the unit ball via `genPoissonIntegral 1
(dim E / 2)`**: for continuous `f : sphere (0 : E) 1 → ℝ`, extending
`genPoissonIntegral 1 (dim E / 2) f` by `f` on `sphere (0 : E) 1` produces a function harmonic on
`ball (0 : E) 1`, continuous on `closedBall (0 : E) 1`, and equal to `f` on `sphere (0 : E) 1`. -/
theorem exists_harmonicOnNhd_continuousOn_closedBall_eq_genPoissonIntegral
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    ∃ u : E → ℝ, HarmonicOnNhd u (ball (0 : E) 1) ∧ ContinuousOn u (closedBall (0 : E) 1) ∧
      (∀ ζ : sphere (0 : E) 1, u ζ = f ζ) ∧
        EqOn u (genPoissonIntegral 1 ((Module.finrank ℝ E : ℝ) / 2) f) (ball (0 : E) 1) := by
  classical
  let P : E → ℝ := genPoissonIntegral 1 ((Module.finrank ℝ E : ℝ) / 2) f
  let u : E → ℝ := fun x ↦ if hx : x ∈ sphere (0 : E) 1 then f ⟨x, hx⟩ else P x
  have hball : ∀ x ∈ ball (0 : E) 1, x ∉ sphere (0 : E) 1 := fun x hx hs ↦
    (mem_ball_zero_iff.mp hx).ne (mem_sphere_zero_iff_norm.mp hs)
  have hu : EqOn u P (ball (0 : E) 1) := fun x hx ↦ dite_eq_right (hball x hx)
  have hP : HarmonicOnNhd P (ball (0 : E) 1) := harmonicOnNhd_genPoissonIntegral_one_half_dim f
  have huP : ∀ x ∈ ball (0 : E) 1, u =ᶠ[𝓝 x] P :=
    fun x hx ↦ Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hu
  refine ⟨u, fun x hx ↦ (harmonicAt_congr_nhds (huP x hx)).2 (hP x hx), ?_,
    fun ζ ↦ dite_eq_left ζ.property, hu⟩
  rw [← ball_union_sphere]
  intro x hx
  rcases hx with hx | hx
  · exact ((hP x hx).1.continuousAt.congr (huP x hx).symm).continuousWithinAt
  · have hux : u x = f ⟨x, hx⟩ := dite_eq_left hx
    refine continuousWithinAt_union.mpr ⟨?_, ?_⟩
    · rw [ContinuousWithinAt, hux]
      exact (tendsto_genPoissonIntegral_one_half_dim_nhdsWithin_ball hf ⟨x, hx⟩).congr'
        (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hu hy).symm)
    · have hres : (sphere (0 : E) 1).domRestrict u = f := funext fun ζ ↦ dite_eq_left ζ.property
      exact (continuousOn_iff_continuous_domRestrict.mpr (hres ▸ hf)) x hx

/-- **Continuous Dirichlet representation for Euclidean harmonic functions**: in dimension
`1 ≤ Module.finrank ℝ E`, every function `u` harmonic on `ball (0 : E) 1` and continuous on
`closedBall (0 : E) 1` coincides on `ball (0 : E) 1` with `genPoissonIntegral 1 (dim E / 2)` of
its boundary trace. -/
theorem eqOn_genPoissonIntegral_one_half_dim_of_harmonicOnNhd_continuousOn
    (hd : 1 ≤ Module.finrank ℝ E) {u : E → ℝ}
    (hu : HarmonicOnNhd u (ball (0 : E) 1)) (hcont : ContinuousOn u (closedBall (0 : E) 1)) :
    EqOn u (genPoissonIntegral 1 ((Module.finrank ℝ E : ℝ) / 2)
      (fun ζ : sphere (0 : E) 1 ↦ u ζ)) (ball (0 : E) 1) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv_harm, hv_cont, hv_sph, hv_eq⟩ :=
    exists_harmonicOnNhd_continuousOn_closedBall_eq_genPoissonIntegral
      (hcont.comp_continuous continuous_subtypeVal fun ζ ↦ sphere_subset_closedBall ζ.property)
  have huv := _root_.TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier (isCompact_closedBall (0 : E) 1)
    hcont hv_cont (by rwa [interior_closedBall _ one_ne_zero])
    (by rwa [interior_closedBall _ one_ne_zero])
    fun x hx ↦ by rw [frontier_closedBall _ one_ne_zero] at hx; exact (hv_sph ⟨x, hx⟩).symm
  exact fun x hx ↦ (huv (ball_subset_closedBall hx)).trans (hv_eq hx)

end EuclideanBridge

end InnerProductSpace
