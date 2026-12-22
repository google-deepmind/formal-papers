/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.Defs
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Laplacian

/-!
# Sobolev Coulomb-Hardy Bounds, Real/Imaginary Splitting, and Caccioppoli Estimates

Sobolev regularity and energy estimates for $N$-particle multi-center Coulomb Schrödinger
operators $H = -\Delta + V$ on `Config N`, building on
`PaperLib.Analysis.PDE.CoulombEigenfunction.Defs`:

* Sharp three-dimensional Hardy inequality lifted from $C_c^1(\mathbb{R}^3)$ to
  $W^{1,2}(\mathbb{R}^3)$ and, via Fubini and particle splitting, to $N$-body nuclear and pair
  Hardy inequalities on $W^{1,2}(\mathrm{Config}\,N)$, the global quadratic Coulomb-Hardy bound
  $\int V^2 u^2 \le C_{\mathrm{Hardy}}(N, Z) \int \|\nabla u\|^2$, and infinitesimal Kato
  form-boundedness $\int |V| u^2 \le \varepsilon \int \|\nabla u\|^2 + C_\varepsilon \int u^2$.
* Conjugation invariance and exact real/imaginary part decomposition
  `isWeakCoulombEigenfunction_iff_re_im` for complex weak Coulomb eigenfunctions.
* Exact $W^{1,2}$ variational characterization (`isWeakCoulombEigenfunction_w1p_iff`), $W^{2,2}$
  almost-everywhere PDE characterization (`isWeakCoulombEigenfunction_wkp_two_iff`), global $L^2$
  trace-Hessian bound, and interior / cylindrical-cutoff Caccioppoli gradient inequalities across
  all nuclear and pair singularities for real and complex solutions.

## Main declarations

* `hardy_ineq_w1p_three_sub`, `hardy_ineq_particle_w1p`, `hardy_ineq_pair_w1p`: $W^{1,2}$ 3D,
  $N$-body nuclear, and $N$-body pair Hardy inequalities.
* `coulombHardyConst`, `coulombPotential_sq_mul_le_gradient_sq`, `memLp_coulombPotential_mul_w1p`,
  `integrable_coulombPotential_mul_w1p`, `abs_coulombPotential_mul_le_gradient_sq`: quadratic
  Coulomb-Hardy bound and infinitesimal Kato form-boundedness on $W^{1,2}(\mathrm{Config}\,N)$.
* `IsWeakCoulombEigenfunction.conj`, `isWeakCoulombEigenfunction_re`,
  `isWeakCoulombEigenfunction_im`, `isWeakCoulombEigenfunction_iff_re_im`: conjugation closure
  and real/imaginary splitting.
* `isWeakCoulombEigenfunction_w1p_iff`, `isWeakCoulombEigenfunction_wkp_two_iff`,
  `integral_trace_hessian_sq_le_of_wkp_two`, `caccioppoli_coulomb_w1p`,
  `caccioppoli_coulomb_hasCompactSupport`, `caccioppoli_partial_coulomb_w1p`,
  `caccioppoli_coulomb_complex`: Sobolev characterizations and Caccioppoli energy inequalities.
-/

@[expose] public section

noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace

/-! ### Sobolev $N$-Body Hardy Inequalities and Kato Form-Boundedness -/

section SobolevHardy

private abbrev OtherParticles {N : ℕ} (j : Fin N) : Type :=
  PiLp 2 fun _ : {i : Fin N // i ≠ j} ↦ EuclideanSpace ℝ (Fin 3)

private def splitIns {N : ℕ} (j : Fin N) (xHat : OtherParticles j)
    (v : EuclideanSpace ℝ (Fin 3)) : Config N :=
  (splitParticleEquiv j).symm (WithLp.toLp 2 (v, xHat))

private lemma norm_splitIns_sq {N : ℕ} (j : Fin N) (xHat : OtherParticles j)
    (v : EuclideanSpace ℝ (Fin 3)) : ‖splitIns j xHat v‖ ^ 2 = ‖v‖ ^ 2 + ‖xHat‖ ^ 2 := by
  rw [splitIns, (splitParticleEquiv j).symm.norm_map, WithLp.prod_norm_sq_eq_of_L2]; rfl

private def splitInsCLM {N : ℕ} (j : Fin N) : EuclideanSpace ℝ (Fin 3) →L[ℝ] Config N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ splitIns j 0 v
      map_add' := fun v w ↦ by
        simp only [splitIns, ← map_add]; congr 1
        apply WithLp.ofLp_injective; rw [WithLp.ofLp_add]; exact Prod.ext rfl (by simp)
      map_smul' := fun c v ↦ by
        simp only [splitIns, ← map_smul]; congr 1
        apply WithLp.ofLp_injective; rw [WithLp.ofLp_smul]; exact Prod.ext rfl (by simp) }

private lemma splitInsCLM_apply_self {N : ℕ} (j : Fin N) (w : EuclideanSpace ℝ (Fin 3)) :
    splitInsCLM j w j = w := by
  change (splitParticleEquiv j).symm (WithLp.toLp 2 (w, 0)) j = w
  simp

private lemma splitInsCLM_apply_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (w : EuclideanSpace ℝ (Fin 3)) : splitInsCLM j w i = 0 := by
  change (splitParticleEquiv j).symm (WithLp.toLp 2 (w, 0)) i = 0
  simp [hij]

private lemma splitIns_eq_add_splitInsCLM {N : ℕ} (j : Fin N) (xHat : OtherParticles j)
    (v : EuclideanSpace ℝ (Fin 3)) :
    splitIns j xHat v = splitIns j xHat 0 + splitInsCLM j v := by
  change splitIns j xHat v = splitIns j xHat 0 + splitIns j 0 v
  simp only [splitIns, ← map_add]; congr 1
  apply WithLp.ofLp_injective; rw [WithLp.ofLp_add]; exact Prod.ext (by simp) (by simp)

private lemma slice_splitIns_props {N : ℕ} (j : Fin N) {u : Config N → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (xHat : OtherParticles j) :
    ContDiff ℝ 1 (fun v ↦ u (splitIns j xHat v)) ∧
      HasCompactSupport (fun v ↦ u (splitIns j xHat v)) ∧
      ∀ v, ‖fderiv ℝ (fun w ↦ u (splitIns j xHat w)) v‖ ≤
        ‖(∇ u (splitIns j xHat v)) j‖ := by
  have haff : (fun v ↦ u (splitIns j xHat v)) =
      fun v ↦ u (splitIns j xHat 0 + splitInsCLM j v) :=
    funext fun v ↦ congrArg u (splitIns_eq_add_splitInsCLM j xHat v)
  have hcd : ContDiff ℝ 1 (fun v ↦ u (splitIns j xHat v)) := by
    rw [haff]; exact hu.comp (contDiff_const.add (splitInsCLM j).contDiff)
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Config N)
  have hcpt : HasCompactSupport (fun v ↦ u (splitIns j xHat v)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) R) fun v hv ↦ by
      have hmem := hR (subset_tsupport u (Function.mem_support.mpr hv))
      rw [mem_closedBall_zero_iff] at hmem ⊢
      have hle : ‖v‖ ^ 2 ≤ ‖splitIns j xHat v‖ ^ 2 := by
        rw [norm_splitIns_sq]; linarith [sq_nonneg ‖xHat‖]
      nlinarith [norm_nonneg v, norm_nonneg (splitIns j xHat v)]
  refine ⟨hcd, hcpt, fun v ↦ ?_⟩
  have hdf : HasFDerivAt (fun w ↦ u (splitIns j xHat w))
      ((fderiv ℝ u (splitIns j xHat v)).comp (splitInsCLM j)) v := by
    rw [haff]
    have hd : HasFDerivAt u (fderiv ℝ u (splitIns j xHat v))
        (splitIns j xHat 0 + splitInsCLM j v) := by
      rw [← splitIns_eq_add_splitInsCLM]
      exact (hu.differentiable one_ne_zero _).hasFDerivAt
    exact (hd.comp v ((hasFDerivAt_const _ v).add (splitInsCLM j).hasFDerivAt)).congr_fderiv
      (by ext w; simp)
  rw [hdf.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  have hfd : fderiv ℝ u (splitIns j xHat v) (splitInsCLM j w) =
      ⟪∇ u (splitIns j xHat v), splitInsCLM j w⟫_ℝ := by
    rw [← InnerProductSpace.toDual_apply_apply (x := ∇ u (splitIns j xHat v))
      (y := splitInsCLM j w), gradient, (InnerProductSpace.toDual ℝ (Config N)).apply_symm_apply]
  have hinn : ⟪∇ u (splitIns j xHat v), splitInsCLM j w⟫_ℝ =
      ⟪(∇ u (splitIns j xHat v)) j, w⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)).trans
      (by rw [splitInsCLM_apply_self])
    rw [splitInsCLM_apply_ne hij, inner_zero_right]
  change ‖fderiv ℝ u (splitIns j xHat v) (splitInsCLM j w)‖ ≤ _
  rw [hfd, hinn, Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

private lemma hardy_ineq_slice {N : ℕ} (j : Fin N) (a : OtherParticles j → EuclideanSpace ℝ (Fin 3))
    (ha_int : LocallyIntegrable (fun x : Config N ↦
      (1 : ℝ) / ‖x j - a (splitParticleEquiv j x).snd‖ ^ 2) volume)
    {u : Config N → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    ∫ x : Config N, (u x) ^ 2 / ‖x j - a (splitParticleEquiv j x).snd‖ ^ 2 ≤
      4 * ∫ x : Config N, ‖(∇ u x) j‖ ^ 2 := by
  have hcu2 : HasCompactSupport (fun x : Config N ↦ (u x) ^ 2) :=
    hc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)
  have hint_lhs : Integrable (fun x : Config N ↦
      (u x) ^ 2 / ‖x j - a (splitParticleEquiv j x).snd‖ ^ 2) volume :=
    (ha_int.integrable_smul_left_of_hasCompactSupport (hu.continuous.pow 2) hcu2).congr
      (ae_of_all _ fun _ ↦ by simp [div_eq_mul_inv])
  have hint_rhs : Integrable (fun x : Config N ↦ ‖(∇ u x) j‖ ^ 2) volume :=
    Continuous.integrable_of_hasCompactSupport
      (f := fun x : Config N ↦ ‖(∇ u x) j‖ ^ 2)
      (((PiLp.continuous_apply 2 _ j).comp (hu.continuous_gradient one_ne_zero)).norm.pow 2)
      (hc.gradient.comp_left (g := fun y : Config N ↦ ‖y j‖ ^ 2) (by simp))
  let e : Config N ≃ᵐ EuclideanSpace ℝ (Fin 3) × OtherParticles j :=
    (splitParticleEquiv j).toHomeomorph.toMeasurableEquiv.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3))
        (OtherParticles j)).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 3)) (OtherParticles j)).comp
      (measurePreserving_splitParticleEquiv j)
  have hrhs_prod : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × OtherParticles j ↦
      ‖(∇ u (splitIns j p.2 p.1)) j‖ ^ 2) (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_rhs
  have hlhs_prod : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × OtherParticles j ↦
      (u (splitIns j p.2 p.1)) ^ 2 /
        ‖(splitIns j p.2 p.1) j - a (splitParticleEquiv j (splitIns j p.2 p.1)).snd‖ ^ 2)
      (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_lhs
  have hint_eq : ∀ (f : Config N → ℝ), Integrable f volume →
      (∫ x : Config N, f x) = ∫ xHat : OtherParticles j, ∫ v : EuclideanSpace ℝ (Fin 3),
        f (splitIns j xHat v) := fun f hf ↦ by
    rw [← hmp.symm.integral_comp' (f := e.symm) (g := f)]
    change (∫ p : EuclideanSpace ℝ (Fin 3) × OtherParticles j,
      f (e.symm p) ∂(volume.prod volume)) = _
    have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × OtherParticles j ↦ f (e.symm p))
        (volume.prod volume) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
    exact integral_prod_symm _ hprod
  rw [hint_eq _ hint_lhs, hint_eq _ hint_rhs, ← integral_const_mul]
  refine integral_mono hlhs_prod.integral_prod_right (hrhs_prod.integral_prod_right.const_mul 4)
    fun xHat ↦ ?_
  obtain ⟨hcd, hcpt, hnorm⟩ := slice_splitIns_props j hu hc xHat
  have hslice_int : Integrable (fun v ↦ ‖(∇ u (splitIns j xHat v)) j‖ ^ 2) volume := by
    have hcont : Continuous (fun v ↦ ‖(∇ u (splitIns j xHat v)) j‖ ^ 2) :=
      ((PiLp.continuous_apply 2 _ j).comp ((hu.continuous_gradient one_ne_zero).comp
        ((splitParticleEquiv j).symm.continuous.comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3))
            (OtherParticles j)).symm.continuous.comp
            (continuous_id.prodMk continuous_const))))).norm.pow 2
    obtain ⟨R, hR⟩ := hc.gradient.isCompact.isBounded.subset_closedBall (0 : Config N)
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) R) fun v hv ↦ ?_)
    have hfv : ∇ u (splitIns j xHat v) ≠ 0 := fun h0 ↦
      hv (by dsimp only; rw [h0, PiLp.zero_apply, norm_zero, zero_pow two_ne_zero])
    have hmem := hR (subset_tsupport _ (Function.mem_support.mpr hfv))
    rw [mem_closedBall_zero_iff] at hmem ⊢
    have hle : ‖v‖ ^ 2 ≤ ‖splitIns j xHat v‖ ^ 2 := by
      rw [norm_splitIns_sq]; linarith [sq_nonneg ‖xHat‖]
    nlinarith [norm_nonneg v, norm_nonneg (splitIns j xHat v)]
  have hdom_slice : Integrable (fun v ↦
      ‖fderiv ℝ (fun w ↦ u (splitIns j xHat w)) v‖ ^ 2) volume :=
    Continuous.integrable_of_hasCompactSupport
      ((hcd.continuous_fderiv one_ne_zero).norm.pow 2)
      ((hcpt.fderiv ℝ).comp_left (g := fun L ↦ ‖L‖ ^ 2) (by simp))
  have h1 := hardy_ineq_three_sub (a xHat) hcd hcpt
  simp only [Real.norm_eq_abs, sq_abs] at h1
  have hfst : ∀ v, (splitIns j xHat v) j = v := fun v ↦ by simp [splitIns]
  have hsnd : ∀ v, (splitParticleEquiv j (splitIns j xHat v)).snd = xHat := fun v ↦ by
    simp [splitIns]
  calc ∫ v, (u (splitIns j xHat v)) ^ 2 /
        ‖(splitIns j xHat v) j - a (splitParticleEquiv j (splitIns j xHat v)).snd‖ ^ 2
      = ∫ v, (u (splitIns j xHat v)) ^ 2 / ‖v - a xHat‖ ^ 2 := by simp_rw [hfst, hsnd]
    _ ≤ 4 * ∫ v, ‖fderiv ℝ (fun w ↦ u (splitIns j xHat w)) v‖ ^ 2 := h1
    _ ≤ 4 * ∫ v, ‖(∇ u (splitIns j xHat v)) j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (integral_mono hdom_slice hslice_int fun v ↦
          pow_le_pow_left₀ (norm_nonneg _) (hnorm v) 2) (by norm_num)

private lemma integral_norm_gradient_apply_sq_le {N : ℕ} (j : Fin N)
    {u : Config N → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    ∫ x : Config N, ‖(∇ u x) j‖ ^ 2 ≤ ∫ x : Config N, ‖fderiv ℝ u x‖ ^ 2 := by
  have hint_l : Integrable (fun x : Config N ↦ ‖(∇ u x) j‖ ^ 2) volume :=
    Continuous.integrable_of_hasCompactSupport
      (((PiLp.continuous_apply 2 _ j).comp (hu.continuous_gradient one_ne_zero)).norm.pow 2)
      (hc.gradient.comp_left (g := fun y : Config N ↦ ‖y j‖ ^ 2) (by simp))
  have hint_r : Integrable (fun x : Config N ↦ ‖fderiv ℝ u x‖ ^ 2) volume :=
    Continuous.integrable_of_hasCompactSupport
      ((hu.continuous_fderiv one_ne_zero).norm.pow 2)
      ((hc.fderiv ℝ).comp_left (g := fun L ↦ ‖L‖ ^ 2) (by simp))
  refine integral_mono hint_l hint_r fun x ↦ ?_
  rw [← TauCeti.norm_gradient_eq_norm_fderiv]
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (∇ u x) j) 2

private lemma hardy_w1p_of_smooth_bound {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {w : E → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) {C : ℝ} (hC : 0 ≤ C)
    (hsmooth : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      Integrable (fun x ↦ (φ x) ^ 2 * w x) volume ∧
        ∫ x, (φ x) ^ 2 * w x ≤ C * ∫ x, ‖fderiv ℝ φ x‖ ^ 2)
    (u : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    Integrable (fun x ↦ (TauCeti.W1p.value u x) ^ 2 * w x) volume ∧
      ∫ x, (TauCeti.W1p.value u x) ^ 2 * w x ≤
        C * ∫ x, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  have hd := TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure E))
    (p := 2) (by simp)
  obtain ⟨φ, hφ⟩ := mem_closure_iff_seq_limit.mp (hd u)
  have hφ_lim : ∃ ψ : ℕ → 𝓓((⊤ : Opens E), ℝ),
      Tendsto (fun n ↦ TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (ψ n)) atTop (𝓝 u) := by
    have : ∀ n, φ n ∈ range (TauCeti.W1p.ofTestFunctionₗ (volume : Measure E) ⊤ 2) := fun n ↦ hφ.1 n
    choose ψ hψ using this
    exact ⟨ψ, by simp_rw [hψ]; exact hφ.2⟩
  rcases hφ_lim with ⟨ψ, hψ⟩
  have hval := (TauCeti.W1p.tendsto_iff_value_gradient.mp hψ).1
  have hgrad := (TauCeti.W1p.tendsto_iff_value_gradient.mp hψ).2
  have hinm := tendstoInMeasure_of_tendsto_Lp hval
  obtain ⟨ns, hns_mono, hns_ae⟩ := hinm.exists_seq_tendsto_ae
  have hns_univ : ∀ᵐ x ∂(volume : Measure E),
      Tendsto (fun k ↦ TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (ψ (ns k))) x)
        atTop (𝓝 (TauCeti.W1p.value u x)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hns_ae
  have hψ_ae : ∀ k, ∀ᵐ x ∂(volume : Measure E),
      TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (ψ (ns k))) x = ψ (ns k) x :=
    fun k ↦ TauCeti.W1p.value_ofTestFunctionₗ_top_ae (p := 2) (ψ (ns k))
  have hae_lim : ∀ᵐ x ∂(volume : Measure E),
      Tendsto (fun k ↦ (ψ (ns k) x) ^ 2 * w x) atTop (𝓝 ((TauCeti.W1p.value u x) ^ 2 * w x)) := by
    filter_upwards [hns_univ, ae_all_iff.mpr hψ_ae] with x hx hval_eq
    have hx' : Tendsto (fun k ↦ ψ (ns k) x) atTop (𝓝 (TauCeti.W1p.value u x)) :=
      hx.congr fun k ↦ hval_eq k
    exact (hx'.pow 2).mul tendsto_const_nhds
  let F : ℕ → E → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal ((ψ (ns k) x) ^ 2 * w x)
  have hF_meas : ∀ k, AEMeasurable (F k) volume := fun k ↦
    (((ψ (ns k)).continuous.pow 2).measurable.mul hw_meas).ennreal_ofReal.aemeasurable
  have hfatou := lintegral_liminf_le' (u := atTop) hF_meas
  have hliminf : ∀ᵐ x ∂(volume : Measure E),
      ENNReal.ofReal ((TauCeti.W1p.value u x) ^ 2 * w x) ≤ liminf (fun k ↦ F k x) atTop := by
    filter_upwards [hae_lim] with x hx
    exact le_of_eq (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq.symm
  have hl_le : ∫⁻ x, ENNReal.ofReal ((TauCeti.W1p.value u x) ^ 2 * w x) ≤
      liminf (fun k ↦ ∫⁻ x, F k x) atTop :=
    (lintegral_mono_ae hliminf).trans hfatou
  have hgrad_lim : Tendsto (fun k ↦ C * ∫ x, ‖fderiv ℝ (ψ (ns k)) x‖ ^ 2) atTop
      (𝓝 (C * ∫ x, ‖TauCeti.W1p.gradient u x‖ ^ 2)) := by
    have hg_norm : Tendsto (fun k ↦
        ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (ψ (ns k)))‖ ^ 2)
        atTop (𝓝 (‖TauCeti.W1p.gradient u‖ ^ 2)) :=
      ((continuous_norm.tendsto _).comp (hgrad.comp hns_mono.tendsto_atTop)).pow 2
    simp_rw [TauCeti.W1p.norm_gradient_ofTestFunctionₗ_top_sq] at hg_norm
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq] at hg_norm
    simp only [Opens.coe_top, Measure.restrict_univ] at hg_norm
    exact hg_norm.const_mul C
  have hF_bound : ∀ k, ∫⁻ x, F k x ≤
      ENNReal.ofReal (C * ∫ x, ‖fderiv ℝ (ψ (ns k)) x‖ ^ 2) := fun k ↦ by
    obtain ⟨hint_k, hle_k⟩ := hsmooth (ψ (ns k))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k
      (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hw_nn x))]
    exact ENNReal.ofReal_le_ofReal hle_k
  have hrhs_lim : Tendsto (fun k ↦ ENNReal.ofReal (C * ∫ x, ‖fderiv ℝ (ψ (ns k)) x‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (C * ∫ x, ‖TauCeti.W1p.gradient u x‖ ^ 2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hgrad_lim
  have hfinal_enn : ∫⁻ x, ENNReal.ofReal ((TauCeti.W1p.value u x) ^ 2 * w x) ≤
      ENNReal.ofReal (C * ∫ x, ‖TauCeti.W1p.gradient u x‖ ^ 2) := by
    calc ∫⁻ x, ENNReal.ofReal ((TauCeti.W1p.value u x) ^ 2 * w x)
        ≤ liminf (fun k ↦ ∫⁻ x, F k x) atTop := hl_le
      _ ≤ liminf (fun k ↦ ENNReal.ofReal (C * ∫ x, ‖fderiv ℝ (ψ (ns k)) x‖ ^ 2)) atTop :=
          liminf_le_liminf (Eventually.of_forall hF_bound)
      _ = ENNReal.ofReal (C * ∫ x, ‖TauCeti.W1p.gradient u x‖ ^ 2) := hrhs_lim.liminf_eq
  have hf_nn : ∀ x, 0 ≤ (TauCeti.W1p.value u x) ^ 2 * w x :=
    fun x ↦ mul_nonneg (sq_nonneg _) (hw_nn x)
  have hint_u : Integrable (fun x ↦ (TauCeti.W1p.value u x) ^ 2 * w x) volume := by
    refine ⟨(((TauCeti.W1p.memLp_value u).aestronglyMeasurable).pow 2).mul
      hw_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)]
    exact lt_of_le_of_lt hfinal_enn ENNReal.ofReal_lt_top
  refine ⟨hint_u, ?_⟩
  have hgrad_nn : 0 ≤ C * ∫ x, ‖TauCeti.W1p.gradient u x‖ ^ 2 :=
    mul_nonneg hC (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ hf_nn)] at hfinal_enn
  exact (ENNReal.ofReal_le_ofReal_iff hgrad_nn).mp hfinal_enn

/-- **Three-dimensional Hardy inequality on $W^{1,2}(\mathbb{R}^3)$** for any pole `a ∈ ℝ³`. -/
theorem hardy_ineq_w1p_three_sub (a : EuclideanSpace ℝ (Fin 3))
    (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2) :
    Integrable (fun x ↦ (TauCeti.W1p.value u x) ^ 2 / ‖x - a‖ ^ 2) volume ∧
      ∫ x, (TauCeti.W1p.value u x) ^ 2 / ‖x - a‖ ^ 2 ≤
        4 * ∫ x, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  have h := hardy_w1p_of_smooth_bound (w := fun x : EuclideanSpace ℝ (Fin 3) ↦ 1 / ‖x - a‖ ^ 2)
    (by fun_prop) (fun _ ↦ by positivity) (by norm_num : (0 : ℝ) ≤ 4)
    (fun φ ↦ ⟨((locallyIntegrable_inv_norm_sq_sub a).integrable_smul_left_of_hasCompactSupport
        (show Continuous fun x ↦ φ x ^ 2 from φ.continuous.pow 2)
        (φ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)))
        |>.congr (ae_of_all _ fun _ ↦ by simp [mul_comm, div_eq_mul_inv]),
      by
        have h1 := hardy_ineq_three_sub a (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
        simpa [div_eq_mul_inv] using h1⟩) u
  simpa only [mul_one_div] using h

/-- **$N$-body nuclear Hardy inequality on $W^{1,2}(\mathrm{Config}\,N)$:**
$\int |u(\mathbf{x})|^2 / \|x_j - a\|^2 \le 4 \int \|\nabla u(\mathbf{x})\|^2$. -/
theorem hardy_ineq_particle_w1p {N : ℕ} (j : Fin N) (a : EuclideanSpace ℝ (Fin 3))
    (u : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2) :
    Integrable (fun x : Config N ↦ (TauCeti.W1p.value u x) ^ 2 / ‖x j - a‖ ^ 2) volume ∧
      ∫ x : Config N, (TauCeti.W1p.value u x) ^ 2 / ‖x j - a‖ ^ 2 ≤
        4 * ∫ x : Config N, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  have h := hardy_w1p_of_smooth_bound (w := fun x : Config N ↦ 1 / ‖x j - a‖ ^ 2)
    (by fun_prop) (fun _ ↦ by positivity) (by norm_num : (0 : ℝ) ≤ 4)
    (fun φ ↦ ⟨((locallyIntegrable_inv_norm_particle_sub_sq j a)
        |>.integrable_smul_left_of_hasCompactSupport
          (show Continuous fun x ↦ φ x ^ 2 from φ.continuous.pow 2)
          (φ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)))
        |>.congr (ae_of_all _ fun _ ↦ by simp [div_eq_mul_inv]),
      by
        have hcd : ContDiff ℝ 1 (φ : Config N → ℝ) := φ.contDiff.of_le (by simp)
        have h1 := (hardy_ineq_slice j (fun _ ↦ a) (locallyIntegrable_inv_norm_particle_sub_sq j a)
          hcd φ.hasCompactSupport).trans (mul_le_mul_of_nonneg_left
            (integral_norm_gradient_apply_sq_le j hcd φ.hasCompactSupport) (by norm_num))
        simpa [div_eq_mul_inv] using h1⟩) u
  simpa only [mul_one_div] using h

/-- **$N$-body pair Hardy inequality on $W^{1,2}(\mathrm{Config}\,N)$:** for `j ≠ k`,
$\int |u(\mathbf{x})|^2 / \|x_j - x_k\|^2 \le 4 \int \|\nabla u(\mathbf{x})\|^2$. -/
theorem hardy_ineq_pair_w1p {N : ℕ} {j k : Fin N} (hjk : j ≠ k)
    (u : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2) :
    Integrable (fun x : Config N ↦ (TauCeti.W1p.value u x) ^ 2 / ‖x j - x k‖ ^ 2) volume ∧
      ∫ x : Config N, (TauCeti.W1p.value u x) ^ 2 / ‖x j - x k‖ ^ 2 ≤
        4 * ∫ x : Config N, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  have hxk : ∀ x : Config N, (splitParticleEquiv j x).snd ⟨k, hjk.symm⟩ = x k := fun x ↦ by
    simp
  have h := hardy_w1p_of_smooth_bound (w := fun x : Config N ↦ 1 / ‖x j - x k‖ ^ 2)
    (by fun_prop) (fun _ ↦ by positivity) (by norm_num : (0 : ℝ) ≤ 4)
    (fun φ ↦ ⟨((locallyIntegrable_inv_norm_pair_sub_sq hjk)
        |>.integrable_smul_left_of_hasCompactSupport
          (show Continuous fun x ↦ φ x ^ 2 from φ.continuous.pow 2)
          (φ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)))
        |>.congr (ae_of_all _ fun _ ↦ by simp [div_eq_mul_inv]),
      by
        have hloc : LocallyIntegrable (fun x : Config N ↦
            (1 : ℝ) / ‖x j - (splitParticleEquiv j x).snd ⟨k, hjk.symm⟩‖ ^ 2) volume := by
          simp_rw [hxk]; exact locallyIntegrable_inv_norm_pair_sub_sq hjk
        have hcd : ContDiff ℝ 1 (φ : Config N → ℝ) := φ.contDiff.of_le (by simp)
        have h1 := (hardy_ineq_slice j (fun xHat ↦ xHat ⟨k, hjk.symm⟩) hloc
          hcd φ.hasCompactSupport).trans (mul_le_mul_of_nonneg_left
            (integral_norm_gradient_apply_sq_le j hcd φ.hasCompactSupport) (by norm_num))
        simp_rw [hxk] at h1; simpa [div_eq_mul_inv] using h1⟩) u
  simpa only [mul_one_div] using h

private lemma hardy_ineq_sum_particles_w1p {N : ℕ} (a : EuclideanSpace ℝ (Fin 3))
    (u : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2) :
    Integrable (fun x : Config N ↦
      ∑ j : Fin N, (TauCeti.W1p.value u x) ^ 2 / ‖x j - a‖ ^ 2) volume ∧
      ∫ x : Config N, (∑ j : Fin N, (TauCeti.W1p.value u x) ^ 2 / ‖x j - a‖ ^ 2) ≤
        4 * ∫ x : Config N, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  have h := hardy_w1p_of_smooth_bound (w := fun x : Config N ↦ ∑ j : Fin N, 1 / ‖x j - a‖ ^ 2)
    (by fun_prop) (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num : (0 : ℝ) ≤ 4)
    (fun φ ↦ by
      have hint_j : ∀ j : Fin N,
          Integrable (fun x : Config N ↦ (φ x) ^ 2 / ‖x j - a‖ ^ 2) volume := fun j ↦
        ((locallyIntegrable_inv_norm_particle_sub_sq j a)
          |>.integrable_smul_left_of_hasCompactSupport
            (show Continuous fun x ↦ φ x ^ 2 from φ.continuous.pow 2)
            (φ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)))
          |>.congr (ae_of_all _ fun _ ↦ by simp [div_eq_mul_inv])
      have hint : Integrable (fun x : Config N ↦
          (φ x) ^ 2 * ∑ j : Fin N, 1 / ‖x j - a‖ ^ 2) volume :=
        (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j).congr
          (ae_of_all _ fun _ ↦ by simp only [Finset.mul_sum, mul_one_div])
      refine ⟨hint, ?_⟩
      have hcd : ContDiff ℝ 1 (φ : Config N → ℝ) := φ.contDiff.of_le (by simp)
      have hint_g : ∀ j : Fin N,
          Integrable (fun x : Config N ↦ ‖(∇ (φ : Config N → ℝ) x) j‖ ^ 2) volume := fun j ↦
        Continuous.integrable_of_hasCompactSupport
          (((PiLp.continuous_apply 2 _ j).comp (hcd.continuous_gradient one_ne_zero)).norm.pow 2)
          (φ.hasCompactSupport.gradient.comp_left (g := fun y : Config N ↦ ‖y j‖ ^ 2) (by simp))
      calc ∫ x : Config N, (φ x) ^ 2 * ∑ j : Fin N, 1 / ‖x j - a‖ ^ 2
          = ∫ x : Config N, ∑ j : Fin N, (φ x) ^ 2 / ‖x j - a‖ ^ 2 :=
            integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [Finset.mul_sum, mul_one_div])
        _ = ∑ j : Fin N, ∫ x : Config N, (φ x) ^ 2 / ‖x j - a‖ ^ 2 :=
            integral_finsetSum Finset.univ fun j _ ↦ hint_j j
        _ ≤ ∑ j : Fin N, 4 * ∫ x : Config N, ‖(∇ (φ : Config N → ℝ) x) j‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦
              hardy_ineq_slice j (fun _ ↦ a) (locallyIntegrable_inv_norm_particle_sub_sq j a)
                hcd φ.hasCompactSupport
        _ = 4 * ∑ j : Fin N, ∫ x : Config N, ‖(∇ (φ : Config N → ℝ) x) j‖ ^ 2 := by
            rw [Finset.mul_sum]
        _ = 4 * ∫ x : Config N, ∑ j : Fin N, ‖(∇ (φ : Config N → ℝ) x) j‖ ^ 2 := by
            rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_g j]
        _ = 4 * ∫ x : Config N, ‖fderiv ℝ (φ : Config N → ℝ) x‖ ^ 2 := by
            congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only; rw [← PiLp.norm_sq_eq_of_L2, TauCeti.norm_gradient_eq_norm_fderiv]) u
  simpa only [Finset.mul_sum, mul_one_div] using h

/-- Explicit quadratic Hardy constant for the $N$-body multi-center Coulomb potential:
`8 * N * ((∑ l, |Z l|) ^ 2 + N ^ 3)`. -/
def coulombHardyConst (N : ℕ) {M : ℕ} (Z : Fin M → ℝ) : ℝ :=
  8 * (N : ℝ) * ((∑ l : Fin M, |Z l|) ^ 2 + (N : ℝ) ^ 3)

theorem coulombHardyConst_def (N : ℕ) {M : ℕ} (Z : Fin M → ℝ) :
    coulombHardyConst N Z = 8 * (N : ℝ) * ((∑ l : Fin M, |Z l|) ^ 2 + (N : ℝ) ^ 3) := rfl

theorem coulombHardyConst_nonneg (N : ℕ) {M : ℕ} (Z : Fin M → ℝ) :
    0 ≤ coulombHardyConst N Z := by rw [coulombHardyConst_def]; positivity

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f

private lemma measurable_coulombPotential {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) : Measurable (coulombPotential (N := N) R Z) := by
  have h : coulombPotential (N := N) R Z = fun x ↦
      -∑ l : Fin M, ∑ j : Fin N, Z l / ‖x j - R l‖ +
        ∑ j : Fin N, ∑ k : Fin N, if j < k then (1 : ℝ) / ‖x j - x k‖ else 0 :=
    funext (coulombPotential_def R Z)
  rw [h]; fun_prop

/-- **Quadratic Coulomb-Hardy inequality on $W^{1,2}(\mathrm{Config}\,N)$:** for every
$u \in W^{1,2}(\mathrm{Config}\,N)$, $V u \in L^2$ and
$\int V(\mathbf{x})^2 u(\mathbf{x})^2 \le C_{\mathrm{Hardy}}(N, Z) \int \|\nabla u(\mathbf{x})\|^2$.
-/
theorem coulombPotential_sq_mul_le_gradient_sq {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (u : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2) :
    Integrable (fun x : Config N ↦ (coulombPotential R Z x) ^ 2 * (TauCeti.W1p.value u x) ^ 2)
        volume ∧
      ∫ x : Config N, (coulombPotential R Z x) ^ 2 * (TauCeti.W1p.value u x) ^ 2 ≤
        coulombHardyConst N Z * ∫ x : Config N, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  have hpt : ∀ x : Config N, (coulombPotential R Z x) ^ 2 ≤
      2 * (N : ℝ) * (∑ l : Fin M, |Z l|) *
        (∑ l : Fin M, ∑ j : Fin N, |Z l| / ‖x j - R l‖ ^ 2) +
      2 * (N : ℝ) ^ 2 *
        ∑ j : Fin N, ∑ k : Fin N, if j < k then (1 : ℝ) / ‖x j - x k‖ ^ 2 else 0 := fun x ↦ by
    set A := -∑ l : Fin M, ∑ j : Fin N, Z l / ‖x j - R l‖
    set B := ∑ j : Fin N, ∑ k : Fin N, if j < k then (1 : ℝ) / ‖x j - x k‖ else 0
    have hAB : (coulombPotential R Z x) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
      rw [coulombPotential_def]; nlinarith [sq_nonneg (A - B)]
    have hA : A ^ 2 ≤ (N : ℝ) * (∑ l : Fin M, |Z l|) *
        ∑ l : Fin M, ∑ j : Fin N, |Z l| / ‖x j - R l‖ ^ 2 := by
      have habs : |A| ≤ ∑ l : Fin M, |Z l| * ∑ j : Fin N, (1 : ℝ) / ‖x j - R l‖ := by
        dsimp [A]; rw [abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_div, abs_of_nonneg (norm_nonneg _), mul_one_div]
      have hsqA : A ^ 2 ≤ (∑ l : Fin M, √(|Z l|) *
          (√(|Z l|) * ∑ j : Fin N, (1 : ℝ) / ‖x j - R l‖)) ^ 2 := by
        rw [← sq_abs A]
        refine pow_le_pow_left₀ (abs_nonneg A) (habs.trans (le_of_eq ?_)) 2
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l : Fin M ↦ √(|Z l|))
        (fun l : Fin M ↦ √(|Z l|) * ∑ j : Fin N, (1 : ℝ) / ‖x j - R l‖)
      have h1 : (∑ l : Fin M, √(|Z l|) ^ 2) = ∑ l : Fin M, |Z l| :=
        Finset.sum_congr rfl fun l _ ↦ Real.sq_sqrt (abs_nonneg _)
      have h2 : ∑ l : Fin M, (√(|Z l|) * ∑ j : Fin N, (1 : ℝ) / ‖x j - R l‖) ^ 2 ≤
          (N : ℝ) * ∑ l : Fin M, ∑ j : Fin N, |Z l| / ‖x j - R l‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        calc (√(|Z l|) * ∑ j : Fin N, (1 : ℝ) / ‖x j - R l‖) ^ 2
            = |Z l| * (∑ j : Fin N, (1 : ℝ) / ‖x j - R l‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
          _ ≤ |Z l| * ((N : ℝ) * ∑ j : Fin N, ((1 : ℝ) / ‖x j - R l‖) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              simpa [Finset.card_univ, Fintype.card_fin] using
                sq_sum_le_card_mul_sum_sq Finset.univ (fun j : Fin N ↦ (1 : ℝ) / ‖x j - R l‖)
          _ = (N : ℝ) * ∑ j : Fin N, |Z l| / ‖x j - R l‖ ^ 2 := by
              rw [mul_left_comm, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [div_pow, one_pow, mul_one_div]
      calc A ^ 2
          ≤ (∑ l : Fin M, √(|Z l|) ^ 2) *
              ∑ l : Fin M, (√(|Z l|) * ∑ j : Fin N, (1 : ℝ) / ‖x j - R l‖) ^ 2 :=
            hsqA.trans hcs
        _ ≤ (∑ l : Fin M, |Z l|) *
              ((N : ℝ) * ∑ l : Fin M, ∑ j : Fin N, |Z l| / ‖x j - R l‖ ^ 2) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        _ = (N : ℝ) * (∑ l : Fin M, |Z l|) *
              ∑ l : Fin M, ∑ j : Fin N, |Z l| / ‖x j - R l‖ ^ 2 := by ring
    have hB : B ^ 2 ≤ (N : ℝ) ^ 2 *
        ∑ j : Fin N, ∑ k : Fin N, if j < k then (1 : ℝ) / ‖x j - x k‖ ^ 2 else 0 := by
      have h1 := sq_sum_le_card_mul_sum_sq (Finset.univ ×ˢ Finset.univ)
        (fun p : Fin N × Fin N ↦ if p.1 < p.2 then (1 : ℝ) / ‖x p.1 - x p.2‖ else 0)
      rw [Finset.sum_product, Finset.sum_product, Finset.card_product, Finset.card_univ,
        Fintype.card_fin, Nat.cast_mul, ← sq] at h1
      refine h1.trans (le_of_eq ?_)
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    nlinarith
  have hnuc_int : ∀ l j, Integrable (fun x : Config N ↦
      (|Z l| / ‖x j - R l‖ ^ 2) * (TauCeti.W1p.value u x) ^ 2) volume := fun l j ↦
    ((hardy_ineq_particle_w1p j (R l) u).1.const_mul |Z l|).congr
      (ae_of_all _ fun _ ↦ by ring)
  have hpair_int : ∀ j k, Integrable (fun x : Config N ↦
      (if j < k then (1 : ℝ) / ‖x j - x k‖ ^ 2 else 0) * (TauCeti.W1p.value u x) ^ 2) volume :=
    fun j k ↦ by
      split_ifs with hjk
      · exact (hardy_ineq_pair_w1p (ne_of_lt hjk) u).1.congr
          (ae_of_all _ fun _ ↦ by ring)
      · simp
  let dom : Config N → ℝ := fun x ↦
    (2 * (N : ℝ) * (∑ l : Fin M, |Z l|) *
        (∑ l : Fin M, ∑ j : Fin N, |Z l| / ‖x j - R l‖ ^ 2) +
      2 * (N : ℝ) ^ 2 *
        ∑ j : Fin N, ∑ k : Fin N, if j < k then (1 : ℝ) / ‖x j - x k‖ ^ 2 else 0) *
      (TauCeti.W1p.value u x) ^ 2
  have hdom_int : Integrable dom volume := by
    have h1 : Integrable (fun x : Config N ↦ 2 * (N : ℝ) * (∑ l : Fin M, |Z l|) *
        (∑ l : Fin M, ∑ j : Fin N, |Z l| / ‖x j - R l‖ ^ 2) *
        (TauCeti.W1p.value u x) ^ 2) volume :=
      (((integrable_finsetSum Finset.univ fun l _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hnuc_int l j).const_mul
          (2 * (N : ℝ) * ∑ l : Fin M, |Z l|))).congr (ae_of_all _ fun x ↦ by
        dsimp only; simp_rw [← Finset.sum_mul]; ring)
    have h2 : Integrable (fun x : Config N ↦ 2 * (N : ℝ) ^ 2 *
        (∑ j : Fin N, ∑ k : Fin N, if j < k then (1 : ℝ) / ‖x j - x k‖ ^ 2 else 0) *
        (TauCeti.W1p.value u x) ^ 2) volume :=
      (((integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hpair_int j k).const_mul
          (2 * (N : ℝ) ^ 2))).congr (ae_of_all _ fun x ↦ by
        dsimp only; simp_rw [← Finset.sum_mul]; ring)
    exact (h1.add h2).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply, dom]; ring)
  have hint_V : Integrable (fun x : Config N ↦
      (coulombPotential R Z x) ^ 2 * (TauCeti.W1p.value u x) ^ 2) volume :=
    hdom_int.mono' (((measurable_coulombPotential R Z).pow_const 2).aestronglyMeasurable.mul
      (((TauCeti.W1p.memLp_value u).aestronglyMeasurable).pow 2))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (hpt x) (sq_nonneg _))
  refine ⟨hint_V, ?_⟩
  set G := ∫ x : Config N, ‖TauCeti.W1p.gradient u x‖ ^ 2
  have hG_nn : 0 ≤ G := integral_nonneg fun _ ↦ sq_nonneg _
  have hnuc_le : ∫ x : Config N, (∑ l : Fin M, ∑ j : Fin N,
      (|Z l| / ‖x j - R l‖ ^ 2) * (TauCeti.W1p.value u x) ^ 2) ≤
      4 * (∑ l : Fin M, |Z l|) * G := by
    rw [integral_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hnuc_int l j]
    calc ∑ l : Fin M, ∫ x, ∑ j : Fin N, (|Z l| / ‖x j - R l‖ ^ 2) * (TauCeti.W1p.value u x) ^ 2
        = ∑ l : Fin M, |Z l| *
            ∫ x, ∑ j : Fin N, (TauCeti.W1p.value u x) ^ 2 / ‖x j - R l‖ ^ 2 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ ≤ ∑ l : Fin M, |Z l| * (4 * G) :=
          Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left (hardy_ineq_sum_particles_w1p (R l) u).2 (abs_nonneg _)
      _ = 4 * (∑ l : Fin M, |Z l|) * G := by rw [← Finset.sum_mul]; ring
  have hpair_le : ∫ x : Config N, (∑ j : Fin N, ∑ k : Fin N,
      (if j < k then (1 : ℝ) / ‖x j - x k‖ ^ 2 else 0) * (TauCeti.W1p.value u x) ^ 2) ≤
      4 * (N : ℝ) ^ 2 * G := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hpair_int j k]
    calc ∑ j : Fin N, ∫ x, ∑ k : Fin N,
            (if j < k then (1 : ℝ) / ‖x j - x k‖ ^ 2 else 0) * (TauCeti.W1p.value u x) ^ 2
        = ∑ j : Fin N, ∑ k : Fin N,
            ∫ x, (if j < k then (1 : ℝ) / ‖x j - x k‖ ^ 2 else 0) * (TauCeti.W1p.value u x) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ integral_finsetSum Finset.univ fun k _ ↦ hpair_int j k
      _ ≤ ∑ _j : Fin N, ∑ _k : Fin N, 4 * G :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
            split_ifs with hjk
            · exact (integral_congr_ae (ae_of_all _ fun _ ↦ by
                rw [mul_comm, mul_one_div])).le.trans (hardy_ineq_pair_w1p (ne_of_lt hjk) u).2
            · simp [hG_nn]
      _ = 4 * (N : ℝ) ^ 2 * G := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hdom_le : ∫ x, dom x ≤ coulombHardyConst N Z * G := by
    have hdom_eq : (∫ x, dom x) =
        2 * (N : ℝ) * (∑ l : Fin M, |Z l|) *
          (∫ x, ∑ l : Fin M, ∑ j : Fin N,
            (|Z l| / ‖x j - R l‖ ^ 2) * (TauCeti.W1p.value u x) ^ 2) +
        2 * (N : ℝ) ^ 2 *
          ∫ x, ∑ j : Fin N, ∑ k : Fin N,
            (if j < k then (1 : ℝ) / ‖x j - x k‖ ^ 2 else 0) * (TauCeti.W1p.value u x) ^ 2 := by
      have hI1 := integrable_finsetSum Finset.univ fun l _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hnuc_int l j
      have hI2 := integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hpair_int j k
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hI1.const_mul _)
        (hI2.const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [Pi.add_apply, dom]; simp_rw [← Finset.sum_mul]; ring
    rw [hdom_eq, coulombHardyConst_def]
    have hZ_nn : 0 ≤ ∑ l : Fin M, |Z l| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hnuc_le (by positivity : 0 ≤ 2 * (N : ℝ) * ∑ l, |Z l|),
      mul_le_mul_of_nonneg_left hpair_le (by positivity : 0 ≤ 2 * (N : ℝ) ^ 2)]
  exact (integral_mono hint_V hdom_int fun x ↦
    mul_le_mul_of_nonneg_right (hpt x) (sq_nonneg _)).trans hdom_le

/-- For $u \in W^{1,2}(\mathrm{Config}\,N)$, $V u \in L^2(\mathrm{Config}\,N)$. -/
theorem memLp_coulombPotential_mul_w1p {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (u : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2) :
    MemLp (fun x : Config N ↦ coulombPotential R Z x * TauCeti.W1p.value u x) 2 volume := by
  refine (memLp_two_iff_integrable_sq
    ((measurable_coulombPotential R Z).aestronglyMeasurable.mul
      (TauCeti.W1p.memLp_value u).aestronglyMeasurable)).mpr ?_
  exact (coulombPotential_sq_mul_le_gradient_sq R Z u).1.congr
    (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; ring)

/-- For $u, v \in W^{1,2}(\mathrm{Config}\,N)$, $V u v \in L^1(\mathrm{Config}\,N)$. -/
theorem integrable_coulombPotential_mul_w1p {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (u v : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2) :
    Integrable (fun x : Config N ↦
      coulombPotential R Z x * TauCeti.W1p.value u x * TauCeti.W1p.value v x) volume :=
  (memLp_coulombPotential_mul_w1p R Z u).integrable_mul (TauCeti.W1p.memLp_value v)

/-- **Infinitesimal Kato form-boundedness of `coulombPotential` on $W^{1,2}(\mathrm{Config}\,N)$:**
for every $\varepsilon > 0$,
$\int |V| u^2 \le \varepsilon \int \|\nabla u\|^2 + \frac{C_{\mathrm{Hardy}}(N, Z)}{4\varepsilon}
\int u^2$. -/
theorem abs_coulombPotential_mul_le_gradient_sq {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2) :
    ∫ x : Config N, |coulombPotential R Z x| * (TauCeti.W1p.value u x) ^ 2 ≤
      ε * (∫ x : Config N, ‖TauCeti.W1p.gradient u x‖ ^ 2) +
        (coulombHardyConst N Z / (4 * ε)) * ∫ x : Config N, (TauCeti.W1p.value u x) ^ 2 := by
  by_cases hC0 : coulombHardyConst N Z = 0
  · have hVsq0 : ∫ x : Config N, (coulombPotential R Z x) ^ 2 * (TauCeti.W1p.value u x) ^ 2 ≤ 0 :=
      (coulombPotential_sq_mul_le_gradient_sq R Z u).2.trans (by rw [hC0, zero_mul])
    have hae0 : (fun x : Config N ↦ (coulombPotential R Z x) ^ 2 * (TauCeti.W1p.value u x) ^ 2)
        =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity)
        (coulombPotential_sq_mul_le_gradient_sq R Z u).1).mp
        (le_antisymm hVsq0 (integral_nonneg fun _ ↦ by positivity))
    have hae_abs : (fun x : Config N ↦ |coulombPotential R Z x| * (TauCeti.W1p.value u x) ^ 2)
        =ᵐ[volume] 0 := by
      filter_upwards [hae0] with x hx
      dsimp only [Pi.zero_apply] at hx ⊢
      rcases mul_eq_zero.mp hx with hV | hu2
      · rw [sq_eq_zero_iff.mp hV, abs_zero, zero_mul]
      · rw [hu2, mul_zero]
    rw [integral_congr_ae hae_abs]
    simp only [Pi.zero_apply, integral_zero, hC0, zero_div, zero_mul, add_zero]
    exact mul_nonneg hε.le (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hC_pos : 0 < coulombHardyConst N Z :=
      lt_of_le_of_ne (coulombHardyConst_nonneg N Z) (Ne.symm hC0)
    set δ := ε / coulombHardyConst N Z
    have hδ : 0 < δ := div_pos hε hC_pos
    have hint_lhs : Integrable (fun x : Config N ↦
        |coulombPotential R Z x| * (TauCeti.W1p.value u x) ^ 2) volume :=
      (integrable_coulombPotential_mul_w1p R Z u u).abs.congr (ae_of_all _ fun _ ↦ by
        dsimp only; rw [abs_mul, abs_mul, mul_assoc, ← sq, sq_abs])
    have hint_u2 : Integrable (fun x : Config N ↦ (TauCeti.W1p.value u x) ^ 2) volume :=
      (TauCeti.W1p.memLp_value u).integrable_sq
    have hint_V2 := (coulombPotential_sq_mul_le_gradient_sq R Z u).1
    have hyoung : ∀ x : Config N, |coulombPotential R Z x| * (TauCeti.W1p.value u x) ^ 2 ≤
        δ * ((coulombPotential R Z x) ^ 2 * (TauCeti.W1p.value u x) ^ 2) +
          (1 / (4 * δ)) * (TauCeti.W1p.value u x) ^ 2 := fun x ↦ by
      have hsq : 0 ≤ (√δ * |coulombPotential R Z x| - 1 / (2 * √δ)) ^ 2 := sq_nonneg _
      have h1 : √δ ^ 2 = δ := Real.sq_sqrt hδ.le
      have h2 : √δ * (1 / (2 * √δ)) = 1 / 2 := by field_simp [(Real.sqrt_pos.mpr hδ).ne']
      have h3 : (1 / (2 * √δ)) ^ 2 = 1 / (4 * δ) := by
        field_simp [(Real.sqrt_pos.mpr hδ).ne']; rw [h1]; ring
      have hV : |coulombPotential R Z x| ≤ δ * (coulombPotential R Z x) ^ 2 + 1 / (4 * δ) := by
        have hexp : 0 ≤ δ * |coulombPotential R Z x| ^ 2 - |coulombPotential R Z x| +
            1 / (4 * δ) := by
          calc 0 ≤ (√δ * |coulombPotential R Z x| - 1 / (2 * √δ)) ^ 2 := hsq
            _ = √δ ^ 2 * |coulombPotential R Z x| ^ 2 -
                2 * (√δ * (1 / (2 * √δ))) * |coulombPotential R Z x| + (1 / (2 * √δ)) ^ 2 := by ring
            _ = δ * |coulombPotential R Z x| ^ 2 - |coulombPotential R Z x| + 1 / (4 * δ) := by
                rw [h1, h2, h3]; ring
        rw [sq_abs] at hexp; linarith
      exact (mul_le_mul_of_nonneg_right hV (sq_nonneg _)).trans (le_of_eq (by ring))
    have hc1 : δ * coulombHardyConst N Z = ε := by dsimp [δ]; field_simp [hC_pos.ne']
    have hc2 : 1 / (4 * δ) = coulombHardyConst N Z / (4 * ε) := by
      dsimp [δ]; field_simp [hC_pos.ne', hε.ne']
    calc ∫ x, |coulombPotential R Z x| * (TauCeti.W1p.value u x) ^ 2
        ≤ ∫ x, (δ * ((coulombPotential R Z x) ^ 2 * (TauCeti.W1p.value u x) ^ 2) +
            (1 / (4 * δ)) * (TauCeti.W1p.value u x) ^ 2) :=
          integral_mono hint_lhs ((hint_V2.const_mul δ).add (hint_u2.const_mul _)) hyoung
      _ = δ * (∫ x, (coulombPotential R Z x) ^ 2 * (TauCeti.W1p.value u x) ^ 2) +
            (1 / (4 * δ)) * ∫ x, (TauCeti.W1p.value u x) ^ 2 := by
          rw [integral_add (hint_V2.const_mul δ) (hint_u2.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ δ * (coulombHardyConst N Z * ∫ x, ‖TauCeti.W1p.gradient u x‖ ^ 2) +
            (1 / (4 * δ)) * ∫ x, (TauCeti.W1p.value u x) ^ 2 := by
          gcongr; exact (coulombPotential_sq_mul_le_gradient_sq R Z u).2
      _ = ε * (∫ x, ‖TauCeti.W1p.gradient u x‖ ^ 2) +
            (coulombHardyConst N Z / (4 * ε)) * ∫ x, (TauCeti.W1p.value u x) ^ 2 := by
          rw [← mul_assoc, hc1, hc2]

end SobolevHardy

/-! ### Conjugation and Real/Imaginary Splitting of Weak Eigenfunctions -/

section RealImaginary

variable {N M : ℕ} {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ}

/-- Complex conjugation preserves weak Coulomb eigenfunctions because $V$ and $E$ are real. -/
theorem IsWeakCoulombEigenfunction.conj {ψ : Config N → ℂ}
    (h : IsWeakCoulombEigenfunction R Z E ψ) :
    IsWeakCoulombEigenfunction R Z E (fun x ↦ starRingEnd ℂ (ψ x)) := by
  rw [isWeakCoulombEigenfunction_iff_real] at h ⊢
  refine ⟨Complex.conjCLE.toContinuousLinearMap.comp_memLp' h.1, fun φ hφ hφc ↦ ?_⟩
  have h1 := congrArg (starRingEnd ℂ) (h.2 φ hφ hφc)
  have hΔc : Continuous (fun x : Config N ↦ (-(Δ φ x : ℂ))) :=
    (Complex.ofRealCLM.continuous.comp
      (hφ.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_laplacian).neg
  have hΔs : HasCompactSupport (fun x : Config N ↦ (-(Δ φ x : ℂ))) :=
    (hφc.laplacian.comp_left Complex.ofReal_zero).neg
  have hφC : Continuous (fun x : Config N ↦ (φ x : ℂ)) :=
    Complex.ofRealCLM.continuous.comp hφ.continuous
  have hφs : HasCompactSupport (fun x : Config N ↦ (φ x : ℂ)) :=
    hφc.comp_left Complex.ofReal_zero
  rw [map_add, map_mul, Complex.conj_ofReal] at h1
  have hc1 := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
    (h.1.integrable_mul (hΔc.memLp_of_hasCompactSupport (p := 2) hΔs))
  have hc2 := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
    (integrable_coulombPotential_mul_of_memLp R Z h.1 hφC hφs)
  have hc3 := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
    (h.1.integrable_mul (hφC.memLp_of_hasCompactSupport (p := 2) hφs))
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Pi.mul_apply, map_mul,
    map_neg, Complex.conj_ofReal] at hc1 hc2 hc3
  rw [← hc1, ← hc2, ← hc3] at h1
  exact h1

/-- The real part `fun x ↦ (ψ x).re` of a complex weak Coulomb eigenfunction is a weak Coulomb
eigenfunction. -/
theorem isWeakCoulombEigenfunction_re {ψ : Config N → ℂ}
    (h : IsWeakCoulombEigenfunction R Z E ψ) :
    IsWeakCoulombEigenfunction R Z E (fun x ↦ ((ψ x).re : ℂ)) := by
  have hsum := (h.add h.conj).smul (1 / 2 : ℂ)
  refine hsum.congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Complex.add_conj]; push_cast; ring

/-- The imaginary part `fun x ↦ (ψ x).im` of a complex weak Coulomb eigenfunction is a weak Coulomb
eigenfunction. -/
theorem isWeakCoulombEigenfunction_im {ψ : Config N → ℂ}
    (h : IsWeakCoulombEigenfunction R Z E ψ) :
    IsWeakCoulombEigenfunction R Z E (fun x ↦ ((ψ x).im : ℂ)) := by
  have hdiff := (h.add (h.conj.smul (-1 : ℂ))).smul (-Complex.I / 2)
  refine hdiff.congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  have hsub : ψ x + -1 * (starRingEnd ℂ) (ψ x) = 2 * ((ψ x).im : ℂ) * Complex.I := by
    simpa [sub_eq_add_neg] using Complex.sub_conj (ψ x)
  rw [hsub, mul_comm (-Complex.I / 2), mul_assoc]
  have hI : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
    rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]
  rw [hI]; ring

/-- Exact real/imaginary decomposition: `ψ` is a weak Coulomb eigenfunction iff both `(ψ ·).re`
and `(ψ ·).im` are weak Coulomb eigenfunctions. -/
theorem isWeakCoulombEigenfunction_iff_re_im (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (E : ℝ) (ψ : Config N → ℂ) :
    IsWeakCoulombEigenfunction R Z E ψ ↔
      IsWeakCoulombEigenfunction R Z E (fun x ↦ ((ψ x).re : ℂ)) ∧
        IsWeakCoulombEigenfunction R Z E (fun x ↦ ((ψ x).im : ℂ)) := by
  refine ⟨fun h ↦ ⟨isWeakCoulombEigenfunction_re h, isWeakCoulombEigenfunction_im h⟩,
    fun ⟨hre, him⟩ ↦ ?_⟩
  refine (hre.add (him.smul Complex.I)).congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [mul_comm Complex.I, Complex.re_add_im]

end RealImaginary

/-! ### Sobolev $W^{1,2}$ / $W^{2,2}$ Characterizations and Caccioppoli Energy Bounds -/

section Caccioppoli

variable {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (E : ℝ)

private lemma w1p_real_eq_iff_complex (u : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2)
    {φ : Config N → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ((∫ x : Config N, ((TauCeti.W1p.value u x : ℂ) * (-(Δ φ x : ℂ)))) +
        (∫ x : Config N, (coulombPotential R Z x : ℂ) * (TauCeti.W1p.value u x : ℂ) * (φ x : ℂ)) =
        (E : ℂ) * ∫ x : Config N, (TauCeti.W1p.value u x : ℂ) * (φ x : ℂ)) ↔
      (∫ x : Config N, TauCeti.W1p.value u x * (-Δ φ x)) +
          (∫ x : Config N, coulombPotential R Z x * TauCeti.W1p.value u x * φ x) =
        E * ∫ x : Config N, TauCeti.W1p.value u x * φ x := by
  have hI1 : Integrable (fun x : Config N ↦ TauCeti.W1p.value u x * (-Δ φ x)) volume :=
    (TauCeti.W1p.memLp_value u).integrable_mul
      ((hφ.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_laplacian.neg
        |>.memLp_of_hasCompactSupport (p := 2) hφc.laplacian.neg)
  have hI2 : Integrable (fun x : Config N ↦
      coulombPotential R Z x * TauCeti.W1p.value u x * φ x) volume :=
    (memLp_coulombPotential_mul_w1p R Z u).integrable_mul
      (hφ.continuous.memLp_of_hasCompactSupport (p := 2) hφc)
  have hI3 : Integrable (fun x : Config N ↦ TauCeti.W1p.value u x * φ x) volume :=
    (TauCeti.W1p.memLp_value u).integrable_mul
      (hφ.continuous.memLp_of_hasCompactSupport (p := 2) hφc)
  have hc1 := Complex.ofRealCLM.integral_comp_comm hI1
  have hc2 := Complex.ofRealCLM.integral_comp_comm hI2
  have hc3 := Complex.ofRealCLM.integral_comp_comm hI3
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_neg] at hc1 hc2 hc3
  rw [hc1, hc2, hc3, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_inj]

private lemma integrable_sq_mul_norm_gradient_sq
    {f : Config N → ℝ} (hf : Continuous f) {K : ℝ} (hf_bdd : ∀ x, |f x| ≤ K)
    (w : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2) :
    Integrable (fun x : Config N ↦ (f x) ^ 2 * ‖TauCeti.W1p.gradient w x‖ ^ 2) volume :=
  ((by simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq :
      Integrable (fun x : Config N ↦ ‖TauCeti.W1p.gradient w x‖ ^ 2) volume).const_mul
    (K ^ 2)).mono'
    ((hf.pow 2).aestronglyMeasurable.mul
      ((by simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.aestronglyMeasurable (TauCeti.W1p.gradient w) :
        AEStronglyMeasurable (TauCeti.W1p.gradient w : Config N → _) volume).norm.pow 2))
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd x) 2) (sq_nonneg _))

private lemma integrable_sq_mul_value_sq
    {f : Config N → ℝ} (hf : Continuous f) {K : ℝ} (hf_bdd : ∀ x, |f x| ≤ K)
    (w : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2) :
    Integrable (fun x : Config N ↦ (f x) ^ 2 * (TauCeti.W1p.value w x) ^ 2) volume :=
  ((TauCeti.W1p.memLp_value w).integrable_sq.const_mul (K ^ 2)).mono'
    ((hf.pow 2).aestronglyMeasurable.mul (((TauCeti.W1p.memLp_value w).aestronglyMeasurable).pow 2))
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd x) 2) (sq_nonneg _))

private lemma integral_value_mul_neg_laplacian_eq_inner_gradient
    (u : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2)
    (φ : 𝓓((⊤ : Opens (Config N)), ℝ)) :
    ∫ x : Config N, TauCeti.W1p.value u x * (-Δ (φ : Config N → ℝ) x) =
      ∫ x : Config N, ⟪TauCeti.W1p.gradient u x,
        TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) x⟫_ℝ := by
  have h1 := (TauCeti.W1p.hasWeakFDerivOn u).integral_laplacian_smul_eq_neg_integral_inner φ
  have hL : (∫ x : Config N, TauCeti.W1p.value u x * (-Δ (φ : Config N → ℝ) x)) =
      -∫ x : Config N, Δ (φ : Config N → ℝ) x • TauCeti.W1p.value u x := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [mul_comm])
  rw [hL, h1, neg_neg]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) φ] with x hx
  rw [hx, real_inner_comm]

private lemma isClosed_coulomb_variational_set
    (u : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2) :
    IsClosed {w : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2 |
      (∫ x, ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient w x⟫_ℝ) +
        (∫ x, coulombPotential R Z x * TauCeti.W1p.value u x * TauCeti.W1p.value w x) =
        E * ∫ x, TauCeti.W1p.value u x * TauCeti.W1p.value w x} := by
  have hVu_mem : MemLp (fun x : Config N ↦
      coulombPotential R Z x * TauCeti.W1p.value u x) 2
      (volume.restrict ((⊤ : Opens (Config N)) : Set (Config N))) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using memLp_coulombPotential_mul_w1p R Z u
  obtain ⟨Vu_lp, hVu_ae⟩ :
      ∃ Vu_lp : Lp ℝ 2 (volume.restrict ((⊤ : Opens (Config N)) : Set (Config N))),
        (Vu_lp : Config N → ℝ) =ᵐ[volume]
          fun x ↦ coulombPotential R Z x * TauCeti.W1p.value u x :=
    ⟨hVu_mem.toLp _, by simpa only [Opens.coe_top, Measure.restrict_univ] using hVu_mem.coeFn_toLp⟩
  have h1 : ∀ w : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2,
      (∫ x : Config N, ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient w x⟫_ℝ) =
        ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ := fun w ↦ by
    rw [L2.inner_def]; simp only [Opens.coe_top, Measure.restrict_univ]
  have h2 : ∀ w : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2,
      (∫ x : Config N, coulombPotential R Z x * TauCeti.W1p.value u x *
        TauCeti.W1p.value w x) = ⟪Vu_lp, TauCeti.W1p.value w⟫_ℝ := fun w ↦ by
    rw [L2.inner_def]; simp only [Opens.coe_top, Measure.restrict_univ]
    exact integral_congr_ae (hVu_ae.mono fun x hx ↦ by
      dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm])
  have h3 : ∀ w : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2,
      (E * ∫ x : Config N, TauCeti.W1p.value u x * TauCeti.W1p.value w x) =
        E * ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ := fun w ↦ by
    congr 1; rw [TauCeti.W1p.inner_value_eq_setIntegral]
    simp only [Opens.coe_top, Measure.restrict_univ]
  refine isClosed_eq ?_ ?_
  · have heq : (fun w : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2 ↦
        (∫ x : Config N, ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient w x⟫_ℝ) +
          ∫ x : Config N, coulombPotential R Z x * TauCeti.W1p.value u x *
            TauCeti.W1p.value w x) =
        fun w ↦ ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ +
          ⟪Vu_lp, TauCeti.W1p.value w⟫_ℝ :=
      funext fun w ↦ congrArg₂ (· + ·) (h1 w) (h2 w)
    rw [heq]
    exact (continuous_const.inner TauCeti.W1p.gradient.continuous).add
      (continuous_const.inner TauCeti.W1p.value.continuous)
  · rw [show (fun w : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2 ↦
        E * ∫ x : Config N, TauCeti.W1p.value u x * TauCeti.W1p.value w x) =
        fun w ↦ E * ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ from funext h3]
    exact continuous_const.mul (continuous_const.inner TauCeti.W1p.value.continuous)

/-- **Sobolev $W^{1,2}$ variational characterization:** for $u \in W^{1,2}(\mathrm{Config}\,N)$,
`u` is a weak Coulomb eigenfunction of energy `E` iff for all $v \in W^{1,2}(\mathrm{Config}\,N)$,
$\int \langle \nabla u, \nabla v \rangle + \int V u v = E \int u v$. -/
theorem isWeakCoulombEigenfunction_w1p_iff
    (u : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2) :
    IsWeakCoulombEigenfunction R Z E (fun x ↦ (TauCeti.W1p.value u x : ℂ)) ↔
      ∀ v : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2,
        (∫ x : Config N, ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ) +
          (∫ x : Config N, coulombPotential R Z x * TauCeti.W1p.value u x *
            TauCeti.W1p.value v x) =
          E * ∫ x : Config N, TauCeti.W1p.value u x * TauCeti.W1p.value v x := by
  have hu_mem : MemLp (fun x : Config N ↦ (TauCeti.W1p.value u x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (TauCeti.W1p.memLp_value u)
  rw [isWeakCoulombEigenfunction_iff_real]
  constructor
  · rintro ⟨_, hEq⟩ v
    have htest : ∀ φ : 𝓓((⊤ : Opens (Config N)), ℝ),
        (∫ x : Config N, ⟪TauCeti.W1p.gradient u x,
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) x⟫_ℝ) +
          (∫ x : Config N, coulombPotential R Z x * TauCeti.W1p.value u x *
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) x) =
          E * ∫ x : Config N, TauCeti.W1p.value u x *
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) x := fun φ ↦ by
      have hR := (w1p_real_eq_iff_complex R Z E u φ.contDiff φ.hasCompactSupport).mp
        (hEq φ φ.contDiff φ.hasCompactSupport)
      rw [integral_value_mul_neg_laplacian_eq_inner_gradient u φ] at hR
      have hv_ae := TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ
      have hR2 : (∫ x, coulombPotential R Z x * TauCeti.W1p.value u x *
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) x) =
          ∫ x, coulombPotential R Z x * TauCeti.W1p.value u x * φ x :=
        integral_congr_ae (hv_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      have hR3 : (∫ x, TauCeti.W1p.value u x *
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) x) =
          ∫ x, TauCeti.W1p.value u x * φ x :=
        integral_congr_ae (hv_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [hR2, hR3]; exact hR
    exact TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_coulomb_variational_set R Z E u) htest
      (TauCeti.W1p.mem_w1p0Submodule_top (by simp) v)
  · refine fun hvar ↦ ⟨hu_mem, fun φ hφ hφc ↦ ?_⟩
    let Φ : 𝓓((⊤ : Opens (Config N)), ℝ) := ⟨φ, hφ, hφc, subset_univ _⟩
    have hv := hvar (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 Φ)
    have hv_ae := TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) Φ
    have hR1 : (∫ x : Config N, TauCeti.W1p.value u x * (-Δ φ x)) =
        ∫ x : Config N, ⟪TauCeti.W1p.gradient u x,
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 Φ) x⟫_ℝ :=
      integral_value_mul_neg_laplacian_eq_inner_gradient u Φ
    have hR2 : (∫ x : Config N, coulombPotential R Z x * TauCeti.W1p.value u x *
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 Φ) x) =
        ∫ x : Config N, coulombPotential R Z x * TauCeti.W1p.value u x * φ x :=
      integral_congr_ae (hv_ae.mono fun x hx ↦ by dsimp only [Φ] at hx ⊢; rw [hx]; rfl)
    have hR3 : (∫ x : Config N, TauCeti.W1p.value u x *
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 Φ) x) =
        ∫ x : Config N, TauCeti.W1p.value u x * φ x :=
      integral_congr_ae (hv_ae.mono fun x hx ↦ by dsimp only [Φ] at hx ⊢; rw [hx]; rfl)
    have hv_real : (∫ x : Config N, TauCeti.W1p.value u x * (-Δ φ x)) +
          (∫ x : Config N, coulombPotential R Z x * TauCeti.W1p.value u x * φ x) =
        E * ∫ x : Config N, TauCeti.W1p.value u x * φ x := by
      rw [hR1, ← hR2, hv, hR3]
    exact (w1p_real_eq_iff_complex R Z E u hφ hφc).mpr hv_real

/-- **Sobolev $W^{2,2}$ strong characterization:** for $u \in W^{2,2}(\mathrm{Config}\,N)$, `u` is
a weak Coulomb eigenfunction of energy `E` iff $-\mathrm{tr}(D^2 u) + V u = E u$ holds almost
everywhere on `Config N`. -/
theorem isWeakCoulombEigenfunction_wkp_two_iff
    (u : TauCeti.Wkp (volume : Measure (Config N)) ⊤ 2 2) :
    IsWeakCoulombEigenfunction R Z E (fun x ↦ (TauCeti.Wkp.value 2 u x : ℂ)) ↔
      ∀ᵐ x : Config N ∂volume,
        -LinearMap.trace ℝ (Config N) (TauCeti.Wkp.iteratedGradient 1 u x) +
          coulombPotential R Z x * TauCeti.Wkp.value 2 u x = E * TauCeti.Wkp.value 2 u x := by
  let f : Config N → ℝ := fun x ↦ (coulombPotential R Z x - E) * TauCeti.Wkp.value 2 u x
  let u1 : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2 := TauCeti.Wkp.lowerOrder 1 u
  have hu1_val : TauCeti.W1p.value u1 = TauCeti.Wkp.value 2 u := TauCeti.Wkp.value_lowerOrder_one u
  have hf_memLp : MemLp f 2 volume := by
    have h1 : MemLp (fun x : Config N ↦ coulombPotential R Z x * TauCeti.Wkp.value 2 u x) 2
        volume := by
      rw [← hu1_val]; exact memLp_coulombPotential_mul_w1p R Z u1
    have h2 : MemLp (fun x : Config N ↦ E * TauCeti.Wkp.value 2 u x) 2 volume := by
      rw [← hu1_val]; exact (TauCeti.W1p.memLp_value u1).const_mul E
    exact (h1.sub h2).ae_eq (ae_of_all _ fun _ ↦ by dsimp [f]; ring)
  have hf_loc : LocallyIntegrableOn f (⊤ : Opens (Config N)) volume :=
    (hf_memLp.locallyIntegrable one_le_two).locallyIntegrableOn _
  have hwkp := TauCeti.Wkp.forall_integral_laplacian_smul_value_eq_iff u hf_loc
  simp only [Opens.coe_top, Measure.restrict_univ] at hwkp
  have hu_mem : MemLp (fun x : Config N ↦ (TauCeti.Wkp.value 2 u x : ℂ)) 2 volume := by
    rw [← hu1_val]; exact Complex.ofRealCLM.comp_memLp' (TauCeti.W1p.memLp_value u1)
  have hreal_eq : ∀ (φ : Config N → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (((∫ x, Δ φ x • TauCeti.Wkp.value 2 u x) = ∫ x, φ x • f x) ↔
      ((∫ x, TauCeti.Wkp.value 2 u x * (-Δ φ x)) +
        (∫ x, coulombPotential R Z x * TauCeti.Wkp.value 2 u x * φ x) =
        E * ∫ x, TauCeti.Wkp.value 2 u x * φ x)) := fun φ hφ hφc ↦ by
    have hI2 : Integrable (fun x : Config N ↦
        coulombPotential R Z x * TauCeti.Wkp.value 2 u x * φ x) volume := by
      rw [← hu1_val]
      exact (memLp_coulombPotential_mul_w1p R Z u1).integrable_mul
        (hφ.continuous.memLp_of_hasCompactSupport hφc : MemLp φ 2 volume)
    have hI3 : Integrable (fun x : Config N ↦ TauCeti.Wkp.value 2 u x * φ x) volume := by
      rw [← hu1_val]
      exact (TauCeti.W1p.memLp_value u1).integrable_mul
        (hφ.continuous.memLp_of_hasCompactSupport hφc : MemLp φ 2 volume)
    have hL_eq : (∫ x, Δ φ x • TauCeti.Wkp.value 2 u x) =
        -∫ x, TauCeti.Wkp.value 2 u x * (-Δ φ x) := by
      rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by
        dsimp only [Pi.neg_apply]; rw [smul_eq_mul]; ring)
    have hR_eq : (∫ x, φ x • f x) =
        (∫ x, coulombPotential R Z x * TauCeti.Wkp.value 2 u x * φ x) -
          E * ∫ x, TauCeti.Wkp.value 2 u x * φ x := by
      rw [← integral_const_mul, ← integral_sub hI2 (hI3.const_mul E)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by
        dsimp only [Pi.sub_apply, f]; rw [smul_eq_mul]; ring)
    rw [hL_eq, hR_eq]
    constructor <;> intro h <;> linarith
  rw [isWeakCoulombEigenfunction_iff_real]
  refine ⟨fun ⟨_, hEq⟩ ↦ ?_, fun hae ↦ ⟨hu_mem, fun φ hφ hφc ↦ ?_⟩⟩
  · have htest : ∀ φ : 𝓓((⊤ : Opens (Config N)), ℝ),
        ∫ x : Config N, Δ (φ : Config N → ℝ) x • TauCeti.Wkp.value 2 u x =
          ∫ x : Config N, (φ : Config N → ℝ) x • f x := fun φ ↦ by
      have hC : (∫ x : Config N, (TauCeti.W1p.value u1 x : ℂ) * (-(Δ (φ : Config N → ℝ) x : ℂ))) +
            (∫ x : Config N, (coulombPotential R Z x : ℂ) * (TauCeti.W1p.value u1 x : ℂ) *
              ((φ : Config N → ℝ) x : ℂ)) =
            (E : ℂ) * ∫ x : Config N, (TauCeti.W1p.value u1 x : ℂ) *
              ((φ : Config N → ℝ) x : ℂ) := by
        simpa only [hu1_val] using hEq φ φ.contDiff φ.hasCompactSupport
      have hR := (w1p_real_eq_iff_complex R Z E u1 φ.contDiff φ.hasCompactSupport).mp hC
      simp only [hu1_val] at hR
      exact (hreal_eq φ φ.contDiff φ.hasCompactSupport).mpr hR
    filter_upwards [hwkp.mp htest] with x hx
    dsimp [f] at hx; linarith
  · have hfeq : (fun x ↦ LinearMap.trace ℝ (Config N) (TauCeti.Wkp.iteratedGradient 1 u x))
        =ᵐ[volume] f := by
      filter_upwards [hae] with x hx; dsimp [f]; linarith
    let Φ : 𝓓((⊤ : Opens (Config N)), ℝ) := ⟨φ, hφ, hφc, subset_univ _⟩
    have htest := hwkp.mpr hfeq Φ
    have hR := (hreal_eq φ hφ hφc).mp htest
    simp only [← hu1_val] at hR ⊢
    exact (w1p_real_eq_iff_complex R Z E u1 hφ hφc).mpr hR

/-- **Global $L^2$ trace-Hessian bound for $W^{2,2}$ Coulomb eigenfunctions:**
$\int (\mathrm{tr}\,D^2 u)^2 \le 2 C_{\mathrm{Hardy}}(N, Z) \int \|\nabla u\|^2 + 2 E^2 \int u^2$.
-/
theorem integral_trace_hessian_sq_le_of_wkp_two
    (u : TauCeti.Wkp (volume : Measure (Config N)) ⊤ 2 2)
    (h : IsWeakCoulombEigenfunction R Z E (fun x ↦ (TauCeti.Wkp.value 2 u x : ℂ))) :
    ∫ x : Config N, (LinearMap.trace ℝ (Config N) (TauCeti.Wkp.iteratedGradient 1 u x)) ^ 2 ≤
      2 * coulombHardyConst N Z *
          (∫ x : Config N, ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) x‖ ^ 2) +
        2 * E ^ 2 * ∫ x : Config N, (TauCeti.Wkp.value 2 u x) ^ 2 := by
  have hae := (isWeakCoulombEigenfunction_wkp_two_iff R Z E u).mp h
  set u1 := TauCeti.Wkp.lowerOrder 1 u
  have hu1_val : TauCeti.W1p.value u1 = TauCeti.Wkp.value 2 u := TauCeti.Wkp.value_lowerOrder_one u
  have htr_mem : MemLp (fun x : Config N ↦
      LinearMap.trace ℝ (Config N) (TauCeti.Wkp.iteratedGradient 1 u x)) 2 volume := by
    have hg : MemLp (TauCeti.Wkp.iteratedGradient 1 u) 2 volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.memLp (TauCeti.Wkp.iteratedGradient 1 u)
    exact ((TauCeti.traceCLM ℝ (Config N)).comp_memLp' hg).ae_eq
      (ae_of_all _ fun _ ↦ TauCeti.traceCLM_apply _)
  have hI_V2 := (coulombPotential_sq_mul_le_gradient_sq R Z u1).1
  have hI_u2 : Integrable (fun x : Config N ↦ (TauCeti.Wkp.value 2 u x) ^ 2) volume := by
    rw [← hu1_val]; exact (TauCeti.W1p.memLp_value u1).integrable_sq
  have hle_ae : ∀ᵐ x : Config N ∂volume,
      (LinearMap.trace ℝ (Config N) (TauCeti.Wkp.iteratedGradient 1 u x)) ^ 2 ≤
        2 * ((coulombPotential R Z x) ^ 2 * (TauCeti.W1p.value u1 x) ^ 2) +
          2 * E ^ 2 * (TauCeti.Wkp.value 2 u x) ^ 2 := by
    filter_upwards [hae] with x hx
    have htr_eq : LinearMap.trace ℝ (Config N) (TauCeti.Wkp.iteratedGradient 1 u x) =
        coulombPotential R Z x * TauCeti.Wkp.value 2 u x - E * TauCeti.Wkp.value 2 u x := by
      linarith
    rw [htr_eq, hu1_val]
    nlinarith [sq_nonneg (coulombPotential R Z x * TauCeti.Wkp.value 2 u x +
      E * TauCeti.Wkp.value 2 u x)]
  calc ∫ x, (LinearMap.trace ℝ (Config N) (TauCeti.Wkp.iteratedGradient 1 u x)) ^ 2
      ≤ ∫ x, (2 * ((coulombPotential R Z x) ^ 2 * (TauCeti.W1p.value u1 x) ^ 2) +
          2 * E ^ 2 * (TauCeti.Wkp.value 2 u x) ^ 2) :=
        integral_mono_ae htr_mem.integrable_sq
          ((hI_V2.const_mul 2).add (hI_u2.const_mul (2 * E ^ 2))) hle_ae
    _ = 2 * (∫ x, (coulombPotential R Z x) ^ 2 * (TauCeti.W1p.value u1 x) ^ 2) +
          2 * E ^ 2 * ∫ x, (TauCeti.Wkp.value 2 u x) ^ 2 := by
        rw [integral_add (hI_V2.const_mul 2) (hI_u2.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * (coulombHardyConst N Z * ∫ x, ‖TauCeti.W1p.gradient u1 x‖ ^ 2) +
          2 * E ^ 2 * ∫ x, (TauCeti.Wkp.value 2 u x) ^ 2 := by
        gcongr; exact (coulombPotential_sq_mul_le_gradient_sq R Z u1).2
    _ = _ := by ring

private lemma sq_le_three_halves_sq_add_three_sq {a b c : ℝ} (ha : 0 ≤ a) (h : a ≤ b + c) :
    a ^ 2 ≤ (3 / 2 : ℝ) * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [pow_le_pow_left₀ ha h 2, sq_nonneg (b - 2 * c)]

private lemma caccioppoli_coulomb_w1p_aux
    {u w v : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2}
    (hu : IsWeakCoulombEigenfunction R Z E (fun x ↦ (TauCeti.W1p.value u x : ℂ)))
    {χ : Config N → ℝ} (hχ : ContDiff ℝ ∞ χ) {K : ℝ}
    (hχ_bdd : ∀ x : Config N, |χ x| ≤ K) (hgrad_χ_bdd : ∀ x : Config N, ‖∇ χ x‖ ≤ K)
    (hw_val : ∀ᵐ x : Config N ∂volume, TauCeti.W1p.value w x = χ x * TauCeti.W1p.value u x)
    (hw_grad : ∀ᵐ x : Config N ∂volume,
      TauCeti.W1p.gradient w x =
        χ x • TauCeti.W1p.gradient u x + TauCeti.W1p.value u x • ∇ χ x)
    (hv_val : ∀ᵐ x : Config N ∂volume,
      TauCeti.W1p.value v x = (χ x) ^ 2 * TauCeti.W1p.value u x)
    (hv_grad : ∀ᵐ x : Config N ∂volume,
      TauCeti.W1p.gradient v x =
        (χ x) ^ 2 • TauCeti.W1p.gradient u x +
          (2 * χ x * TauCeti.W1p.value u x) • ∇ χ x) :
    ∫ x : Config N, (χ x) ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2 ≤
      9 * (∫ x : Config N, ‖∇ χ x‖ ^ 2 * (TauCeti.W1p.value u x) ^ 2) +
        (2 * |E| + 4 * coulombHardyConst N Z) *
          ∫ x : Config N, (χ x) ^ 2 * (TauCeti.W1p.value u x) ^ 2 := by
  have hvar := (isWeakCoulombEigenfunction_w1p_iff R Z E u).mp hu v
  have hI_g := integrable_sq_mul_norm_gradient_sq hχ.continuous hχ_bdd u
  have hI_dχ := integrable_sq_mul_value_sq (K := K)
    (hχ.continuous_gradient (by simp)).norm (fun x ↦ by rw [abs_norm]; exact hgrad_χ_bdd x) u
  have hI_gw : Integrable (fun x : Config N ↦ ‖TauCeti.W1p.gradient w x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq
  have hI_Vu := integrable_coulombPotential_mul_w1p R Z u v
  have hI_absVw : Integrable (fun x : Config N ↦
      |coulombPotential R Z x| * (TauCeti.W1p.value w x) ^ 2) volume :=
    (integrable_coulombPotential_mul_w1p R Z w w).abs.congr (ae_of_all _ fun _ ↦ by
      dsimp only; rw [abs_mul, abs_mul, mul_assoc, ← sq, sq_abs])
  have h_ims : (∫ x : Config N, ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ) =
      (∫ x : Config N, ‖TauCeti.W1p.gradient w x‖ ^ 2) -
        ∫ x : Config N, ‖∇ χ x‖ ^ 2 * (TauCeti.W1p.value u x) ^ 2 := by
    rw [← integral_sub hI_gw hI_dχ]
    refine integral_congr_ae ?_
    filter_upwards [hw_grad, hv_grad] with x hwx hvx
    rw [hvx, ← real_inner_self_eq_norm_sq, hwx]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (∇ χ x) (TauCeti.W1p.gradient u x)]; ring
  have hV_bound : -(∫ x : Config N, coulombPotential R Z x * TauCeti.W1p.value u x *
      TauCeti.W1p.value v x) ≤
      ∫ x : Config N, |coulombPotential R Z x| * (TauCeti.W1p.value w x) ^ 2 := by
    rw [← integral_neg]
    refine integral_mono_ae hI_Vu.neg hI_absVw ?_
    filter_upwards [hw_val, hv_val] with x hwx hvx
    rw [hvx, hwx]
    have hrew : -(coulombPotential R Z x * TauCeti.W1p.value u x *
        ((χ x) ^ 2 * TauCeti.W1p.value u x)) =
        -(coulombPotential R Z x) * (χ x * TauCeti.W1p.value u x) ^ 2 := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg _)
  have hE_bound : E * (∫ x : Config N, TauCeti.W1p.value u x * TauCeti.W1p.value v x) ≤
      |E| * ∫ x : Config N, (χ x) ^ 2 * (TauCeti.W1p.value u x) ^ 2 := by
    have huv_eq : (∫ x : Config N, TauCeti.W1p.value u x * TauCeti.W1p.value v x) =
        ∫ x : Config N, (χ x) ^ 2 * (TauCeti.W1p.value u x) ^ 2 :=
      integral_congr_ae (hv_val.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
    rw [huv_eq]
    exact mul_le_mul_of_nonneg_right (le_abs_self E) (integral_nonneg fun _ ↦ by positivity)
  have hkato := abs_coulombPotential_mul_le_gradient_sq R Z (ε := 1 / 4) (by norm_num) w
  have hw_u2 : (∫ x : Config N, (TauCeti.W1p.value w x) ^ 2) =
      ∫ x : Config N, (χ x) ^ 2 * (TauCeti.W1p.value u x) ^ 2 :=
    integral_congr_ae (hw_val.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
  rw [hw_u2, show coulombHardyConst N Z / (4 * (1 / 4 : ℝ)) = coulombHardyConst N Z by ring]
    at hkato
  have hu_le : (∫ x : Config N, (χ x) ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2) ≤
      (3 / 2 : ℝ) * (∫ x : Config N, ‖TauCeti.W1p.gradient w x‖ ^ 2) +
        3 * ∫ x : Config N, ‖∇ χ x‖ ^ 2 * (TauCeti.W1p.value u x) ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI_gw.const_mul (3 / 2)) (hI_dχ.const_mul 3)]
    refine integral_mono_ae hI_g ((hI_gw.const_mul (3 / 2)).add (hI_dχ.const_mul 3)) ?_
    filter_upwards [hw_grad] with x hwx
    have hcu : χ x • TauCeti.W1p.gradient u x =
        TauCeti.W1p.gradient w x - TauCeti.W1p.value u x • ∇ χ x := eq_sub_of_add_eq hwx.symm
    have hnorm := norm_sub_le (TauCeti.W1p.gradient w x) (TauCeti.W1p.value u x • ∇ χ x)
    rw [← hcu, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    have hstep := sq_le_three_halves_sq_add_three_sq (by positivity) hnorm
    simpa only [mul_pow, sq_abs, mul_comm (TauCeti.W1p.value u x ^ 2)] using hstep
  have hY_nn : 0 ≤ ∫ x : Config N, ‖∇ χ x‖ ^ 2 * (TauCeti.W1p.value u x) ^ 2 :=
    integral_nonneg fun _ ↦ by positivity
  have hZ_nn : 0 ≤ coulombHardyConst N Z *
      ∫ x : Config N, (χ x) ^ 2 * (TauCeti.W1p.value u x) ^ 2 :=
    mul_nonneg (coulombHardyConst_nonneg N Z) (integral_nonneg fun _ ↦ by positivity)
  rw [add_mul, mul_assoc (2 : ℝ), mul_assoc (4 : ℝ)]
  linarith only [hvar, h_ims, hV_bound, hE_bound, hkato, hu_le, hY_nn, hZ_nn]

/-- **Interior Caccioppoli gradient inequality across all Coulomb singularities:**
for any $u \in W^{1,2}(\mathrm{Config}\,N)$ solving the weak Coulomb equation and any smooth cutoff
$\chi$ with $|\chi| \le K$ and $\|\nabla \chi\| \le K$,
$\int \chi^2 \|\nabla u\|^2 \le 9 \int \|\nabla \chi\|^2 u^2 + (2 |E| + 4 C_{\mathrm{Hardy}}(N, Z))
\int \chi^2 u^2$. -/
theorem caccioppoli_coulomb_w1p
    {u : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2}
    (hu : IsWeakCoulombEigenfunction R Z E (fun x ↦ (TauCeti.W1p.value u x : ℂ)))
    {χ : Config N → ℝ} (hχ : ContDiff ℝ ∞ χ) {K : ℝ} (hK : 0 ≤ K)
    (hχ_bdd : ∀ x : Config N, |χ x| ≤ K) (hgrad_χ_bdd : ∀ x : Config N, ‖∇ χ x‖ ≤ K) :
    ∫ x : Config N, (χ x) ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2 ≤
      9 * (∫ x : Config N, ‖∇ χ x‖ ^ 2 * (TauCeti.W1p.value u x) ^ 2) +
        (2 * |E| + 4 * coulombHardyConst N Z) *
          ∫ x : Config N, (χ x) ^ 2 * (TauCeti.W1p.value u x) ^ 2 := by
  have hχM : ∀ x ∈ (⊤ : Opens (Config N)), |χ x| ≤ K := fun x _ ↦ hχ_bdd x
  have hgrad_χM : ∀ x ∈ (⊤ : Opens (Config N)), ‖∇ χ x‖ ≤ K := fun x _ ↦ hgrad_χ_bdd x
  let w := TauCeti.W1p.contDiffSMul χ hχ hK hχM hgrad_χM u
  let v := TauCeti.W1p.contDiffSMul χ hχ hK hχM hgrad_χM w
  have hw_val : ∀ᵐ x : Config N ∂volume, TauCeti.W1p.value w x = χ x * TauCeti.W1p.value u x := by
    simpa only [Opens.coe_top, Measure.restrict_univ, smul_eq_mul] using
      TauCeti.W1p.value_contDiffSMul_ae hχ hK hχM hgrad_χM u
  have hw_grad : ∀ᵐ x : Config N ∂volume,
      TauCeti.W1p.gradient w x =
        χ x • TauCeti.W1p.gradient u x + TauCeti.W1p.value u x • ∇ χ x := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      TauCeti.W1p.gradient_contDiffSMul_ae hχ hK hχM hgrad_χM u
  have hv_val : ∀ᵐ x : Config N ∂volume,
      TauCeti.W1p.value v x = (χ x) ^ 2 * TauCeti.W1p.value u x := by
    have h1 := TauCeti.W1p.value_contDiffSMul_ae hχ hK hχM hgrad_χM w
    simp only [Opens.coe_top, Measure.restrict_univ, smul_eq_mul] at h1
    filter_upwards [h1, hw_val] with x hx1 hx2
    rw [hx1, hx2]; ring
  have hv_grad : ∀ᵐ x : Config N ∂volume,
      TauCeti.W1p.gradient v x =
        (χ x) ^ 2 • TauCeti.W1p.gradient u x +
          (2 * χ x * TauCeti.W1p.value u x) • ∇ χ x := by
    have h1 := TauCeti.W1p.gradient_contDiffSMul_ae hχ hK hχM hgrad_χM w
    simp only [Opens.coe_top, Measure.restrict_univ] at h1
    filter_upwards [h1, hw_val, hw_grad] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, smul_add, smul_smul, smul_smul, add_assoc]
    congr 1
    · rw [sq]
    · rw [← add_smul]; congr 1; ring
  exact caccioppoli_coulomb_w1p_aux R Z E hu hχ hχ_bdd hgrad_χ_bdd hw_val hw_grad hv_val hv_grad

/-- **Caccioppoli gradient inequality for compactly supported smooth cutoffs** $\chi \in
C_c^\infty(\mathrm{Config}\,N, \mathbb{R})$ (no explicit bound parameter needed). -/
theorem caccioppoli_coulomb_hasCompactSupport
    {u : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2}
    (hu : IsWeakCoulombEigenfunction R Z E (fun x ↦ (TauCeti.W1p.value u x : ℂ)))
    {χ : Config N → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∫ x : Config N, (χ x) ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2 ≤
      9 * (∫ x : Config N, ‖∇ χ x‖ ^ 2 * (TauCeti.W1p.value u x) ^ 2) +
        (2 * |E| + 4 * coulombHardyConst N Z) *
          ∫ x : Config N, (χ x) ^ 2 * (TauCeti.W1p.value u x) ^ 2 := by
  obtain ⟨K₁, hK₁⟩ := hχc.exists_bound_of_continuousOn hχ.continuous.continuousOn
  have hgrad_c : HasCompactSupport (∇ χ) := hχc.gradient
  obtain ⟨K₂, hK₂⟩ := hgrad_c.exists_bound_of_continuousOn
    (hχ.continuous_gradient (by simp)).continuousOn
  let K := max 0 (max K₁ K₂)
  refine caccioppoli_coulomb_w1p R Z E hu hχ (K := K) (le_max_left 0 _) (fun x ↦ ?_) (fun x ↦ ?_)
  · by_cases hx : x ∈ tsupport χ
    · exact (Real.norm_eq_abs _ ▸ hK₁ x hx).trans ((le_max_left K₁ K₂).trans (le_max_right 0 _))
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_left 0 _
  · by_cases hx : x ∈ tsupport (∇ χ)
    · exact (hK₂ x hx).trans ((le_max_right K₁ K₂).trans (le_max_right 0 _))
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_left 0 _

/-- **Partial-$x_j$ cylindrical cutoff Caccioppoli inequality:** for smooth bounded
$b : (\mathbb{R}^3)^{N-1} \to \mathbb{R}$ ($|b| \le K_b$, $\|\nabla b\| \le K_b$) and
$\eta : \mathbb{R}^3 \to \mathbb{R}$ ($|\eta| \le K_\eta$, $\|\nabla \eta\| \le K_\eta$), setting
$\chi(\mathbf{x}) = b(\hat{\mathbf{x}}_j) \eta(x_j)$ bounds the weighted gradient energy across all
nuclear and pair singularities. -/
theorem caccioppoli_partial_coulomb_w1p (j : Fin N)
    {u : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2}
    (hu : IsWeakCoulombEigenfunction R Z E (fun x ↦ (TauCeti.W1p.value u x : ℂ)))
    {b : (PiLp 2 fun _ : {i : Fin N // i ≠ j} ↦ EuclideanSpace ℝ (Fin 3)) → ℝ}
    (hb : ContDiff ℝ ∞ b) {Kb : ℝ} (hKb : 0 ≤ Kb)
    (hb_bdd : ∀ xHat, |b xHat| ≤ Kb) (hgrad_b_bdd : ∀ xHat, ‖∇ b xHat‖ ≤ Kb)
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη : ContDiff ℝ ∞ η) {Kη : ℝ} (hKη : 0 ≤ Kη)
    (hη_bdd : ∀ y, |η y| ≤ Kη) (hgrad_η_bdd : ∀ y, ‖∇ η y‖ ≤ Kη) :
    let χ : Config N → ℝ := fun x ↦ b (splitParticleEquiv j x).snd * η (x j)
    (∫ x : Config N, (χ x) ^ 2 * ‖(TauCeti.W1p.gradient u x) j‖ ^ 2 ≤
      ∫ x : Config N, (χ x) ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2) ∧
    (∫ x : Config N, (χ x) ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2 ≤
      18 * (∫ x : Config N, ((η (x j)) ^ 2 * ‖∇ b (splitParticleEquiv j x).snd‖ ^ 2 +
          (b (splitParticleEquiv j x).snd) ^ 2 * ‖∇ η (x j)‖ ^ 2) *
          (TauCeti.W1p.value u x) ^ 2) +
        (2 * |E| + 4 * coulombHardyConst N Z) *
          ∫ x : Config N, (χ x) ^ 2 * (TauCeti.W1p.value u x) ^ 2) := by
  intro χ
  let Rest := PiLp 2 fun _ : {i : Fin N // i ≠ j} ↦ EuclideanSpace ℝ (Fin 3)
  let P₁ : Config N →L[ℝ] Rest :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 3)) Rest).comp
      (splitParticleEquiv j).toContinuousLinearMap
  let P₂ : Config N →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) j
  have hP₁_norm : ∀ v : Config N, ‖P₁ v‖ ≤ ‖v‖ := fun v ↦ by
    change ‖((splitParticleEquiv j) v).snd‖ ≤ ‖v‖
    exact (WithLp.norm_snd_le (x := (splitParticleEquiv j) v)).trans
      ((splitParticleEquiv j).norm_map v).le
  have hP₂_norm : ∀ v : Config N, ‖P₂ v‖ ≤ ‖v‖ := fun v ↦ PiLp.norm_apply_le v j
  have hχ_cd : ContDiff ℝ ∞ χ := (hb.comp P₁.contDiff).mul (hη.comp P₂.contDiff)
  have hgrad_χ_le : ∀ x : Config N,
      ‖∇ χ x‖ ≤ |η (x j)| * ‖∇ b (splitParticleEquiv j x).snd‖ +
        |b (splitParticleEquiv j x).snd| * ‖∇ η (x j)‖ := fun x ↦ by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    have hd1 : HasFDerivAt (b ∘ P₁) ((fderiv ℝ b (P₁ x)).comp P₁) x :=
      ((hb.differentiable (by simp) (P₁ x)).hasFDerivAt).comp x P₁.hasFDerivAt
    have hd2 : HasFDerivAt (η ∘ P₂) ((fderiv ℝ η (P₂ x)).comp P₂) x :=
      ((hη.differentiable (by simp) (P₂ x)).hasFDerivAt).comp x P₂.hasFDerivAt
    have hderiv : HasFDerivAt χ
        (b (P₁ x) • ((fderiv ℝ η (P₂ x)).comp P₂) +
          η (P₂ x) • ((fderiv ℝ b (P₁ x)).comp P₁)) x := hd1.mul hd2
    rw [hderiv.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    calc ‖b (P₁ x) * fderiv ℝ η (P₂ x) (P₂ v) + η (P₂ x) * fderiv ℝ b (P₁ x) (P₁ v)‖
        ≤ ‖b (P₁ x) * fderiv ℝ η (P₂ x) (P₂ v)‖ + ‖η (P₂ x) * fderiv ℝ b (P₁ x) (P₁ v)‖ :=
          norm_add_le _ _
      _ ≤ |b (P₁ x)| * (‖fderiv ℝ η (P₂ x)‖ * ‖P₂ v‖) +
            |η (P₂ x)| * (‖fderiv ℝ b (P₁ x)‖ * ‖P₁ v‖) := by
          rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add
            (mul_le_mul_of_nonneg_left ((fderiv ℝ η (P₂ x)).le_opNorm _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left ((fderiv ℝ b (P₁ x)).le_opNorm _) (abs_nonneg _))
      _ ≤ (|η (x j)| * ‖∇ b (splitParticleEquiv j x).snd‖ +
            |b (splitParticleEquiv j x).snd| * ‖∇ η (x j)‖) * ‖v‖ := by
          rw [← TauCeti.norm_gradient_eq_norm_fderiv, ← TauCeti.norm_gradient_eq_norm_fderiv]
          have hP1x : P₁ x = (splitParticleEquiv j x).snd := rfl
          have hP2x : P₂ x = x j := rfl
          have h1 := mul_le_mul_of_nonneg_left (hP₂_norm v)
            (mul_nonneg (abs_nonneg (b (P₁ x))) (norm_nonneg (∇ η (P₂ x))))
          have h2 := mul_le_mul_of_nonneg_left (hP₁_norm v)
            (mul_nonneg (abs_nonneg (η (P₂ x))) (norm_nonneg (∇ b (P₁ x))))
          rw [hP1x, hP2x] at h1 h2
          rw [hP1x, hP2x, ← mul_assoc, ← mul_assoc]
          linarith
  let K := 2 * Kb * Kη
  have hK : 0 ≤ K := by positivity
  have hχ_bdd : ∀ x : Config N, |χ x| ≤ K := fun x ↦ by
    dsimp [χ, K]; rw [abs_mul]
    calc |b (splitParticleEquiv j x).snd| * |η (x j)|
        ≤ Kb * Kη := mul_le_mul (hb_bdd _) (hη_bdd _) (abs_nonneg _) hKb
      _ ≤ 2 * Kb * Kη := by nlinarith
  have hgrad_χ_bdd : ∀ x : Config N, ‖∇ χ x‖ ≤ K := fun x ↦ by
    refine (hgrad_χ_le x).trans ?_
    have h1 : |η (x j)| * ‖∇ b (splitParticleEquiv j x).snd‖ ≤ Kη * Kb :=
      mul_le_mul (hη_bdd _) (hgrad_b_bdd _) (norm_nonneg _) hKη
    have h2 : |b (splitParticleEquiv j x).snd| * ‖∇ η (x j)‖ ≤ Kb * Kη :=
      mul_le_mul (hb_bdd _) (hgrad_η_bdd _) (norm_nonneg _) hKb
    dsimp [K]; linarith
  have hI_g := integrable_sq_mul_norm_gradient_sq hχ_cd.continuous hχ_bdd u
  have hI_gj : Integrable (fun x : Config N ↦
      (χ x) ^ 2 * ‖(TauCeti.W1p.gradient u x) j‖ ^ 2) volume := by
    have hgrad_ae : AEStronglyMeasurable (TauCeti.W1p.gradient u : Config N → _) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)
    refine hI_g.mono' (((hχ_cd.continuous.pow 2).aestronglyMeasurable).mul
      (((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable hgrad_ae).norm.pow 2))
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ j) 2) (sq_nonneg _)
  refine ⟨integral_mono hI_gj hI_g fun x ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ j) 2) (sq_nonneg _), ?_⟩
  have hcac := caccioppoli_coulomb_w1p R Z E hu hχ_cd hK hχ_bdd hgrad_χ_bdd
  have hI_dχ := integrable_sq_mul_value_sq (K := K)
    (hχ_cd.continuous_gradient (by simp)).norm (fun x ↦ by rw [abs_norm]; exact hgrad_χ_bdd x) u
  have hI_rhs : Integrable (fun x : Config N ↦
      ((η (x j)) ^ 2 * ‖∇ b (splitParticleEquiv j x).snd‖ ^ 2 +
        (b (splitParticleEquiv j x).snd) ^ 2 * ‖∇ η (x j)‖ ^ 2) *
        (TauCeti.W1p.value u x) ^ 2) volume := by
    refine (((TauCeti.W1p.memLp_value u).integrable_sq.const_mul (2 * Kη ^ 2 * Kb ^ 2)).mono'
      ?_ ?_)
    · have hc1 : Continuous (fun x : Config N ↦
          (η (x j)) ^ 2 * ‖∇ b (splitParticleEquiv j x).snd‖ ^ 2 +
            (b (splitParticleEquiv j x).snd) ^ 2 * ‖∇ η (x j)‖ ^ 2) :=
        (((hη.continuous.comp P₂.continuous).pow 2).mul
          (((hb.continuous_gradient (by simp)).comp P₁.continuous).norm.pow 2)).add
        (((hb.continuous.comp P₁.continuous).pow 2).mul
          (((hη.continuous_gradient (by simp)).comp P₂.continuous).norm.pow 2))
      exact hc1.aestronglyMeasurable.mul (((TauCeti.W1p.memLp_value u).aestronglyMeasurable).pow 2)
    · refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : (η (x j)) ^ 2 ≤ Kη ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hη_bdd _) 2
      have h2 : ‖∇ b (splitParticleEquiv j x).snd‖ ^ 2 ≤ Kb ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hgrad_b_bdd _) 2
      have h3 : (b (splitParticleEquiv j x).snd) ^ 2 ≤ Kb ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb_bdd _) 2
      have h4 : ‖∇ η (x j)‖ ^ 2 ≤ Kη ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgrad_η_bdd _) 2
      nlinarith [mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg Kη),
        mul_le_mul h3 h4 (sq_nonneg _) (sq_nonneg Kb)]
  have hd_le : (∫ x : Config N, ‖∇ χ x‖ ^ 2 * (TauCeti.W1p.value u x) ^ 2) ≤
      2 * ∫ x : Config N, ((η (x j)) ^ 2 * ‖∇ b (splitParticleEquiv j x).snd‖ ^ 2 +
        (b (splitParticleEquiv j x).snd) ^ 2 * ‖∇ η (x j)‖ ^ 2) *
        (TauCeti.W1p.value u x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono hI_dχ (hI_rhs.const_mul 2) fun x ↦ ?_
    dsimp only
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hgrad_χ_le x) 2
    have hle2 : (|η (x j)| * ‖∇ b (splitParticleEquiv j x).snd‖ +
        |b (splitParticleEquiv j x).snd| * ‖∇ η (x j)‖) ^ 2 ≤
        2 * ((η (x j)) ^ 2 * ‖∇ b (splitParticleEquiv j x).snd‖ ^ 2 +
          (b (splitParticleEquiv j x).snd) ^ 2 * ‖∇ η (x j)‖ ^ 2) := by
      nlinarith [sq_nonneg (|η (x j)| * ‖∇ b (splitParticleEquiv j x).snd‖ -
        |b (splitParticleEquiv j x).snd| * ‖∇ η (x j)‖),
        sq_abs (η (x j)), sq_abs (b (splitParticleEquiv j x).snd)]
    have hmul := mul_le_mul_of_nonneg_right (hsq.trans hle2) (sq_nonneg (TauCeti.W1p.value u x))
    linarith
  linarith

/-- **Complex Caccioppoli gradient inequality:** for any complex weak Coulomb eigenfunction $\psi$
whose real and imaginary parts are represented by $u_{\mathrm{re}}, u_{\mathrm{im}} \in
W^{1,2}(\mathrm{Config}\,N)$, the combined gradient energy is controlled by $\|\nabla \chi\|^2
\|\psi\|^2$ and $\chi^2 \|\psi\|^2$. -/
theorem caccioppoli_coulomb_complex {ψ : Config N → ℂ}
    (hψ : IsWeakCoulombEigenfunction R Z E ψ)
    {uRe uIm : TauCeti.W1p (volume : Measure (Config N)) ⊤ 2}
    (hRe : ∀ᵐ x : Config N ∂volume, TauCeti.W1p.value uRe x = (ψ x).re)
    (hIm : ∀ᵐ x : Config N ∂volume, TauCeti.W1p.value uIm x = (ψ x).im)
    {χ : Config N → ℝ} (hχ : ContDiff ℝ ∞ χ) {K : ℝ} (hK : 0 ≤ K)
    (hχ_bdd : ∀ x : Config N, |χ x| ≤ K) (hgrad_χ_bdd : ∀ x : Config N, ‖∇ χ x‖ ≤ K) :
    ∫ x : Config N, (χ x) ^ 2 *
        (‖TauCeti.W1p.gradient uRe x‖ ^ 2 + ‖TauCeti.W1p.gradient uIm x‖ ^ 2) ≤
      9 * (∫ x : Config N, ‖∇ χ x‖ ^ 2 * ‖ψ x‖ ^ 2) +
        (2 * |E| + 4 * coulombHardyConst N Z) *
          ∫ x : Config N, (χ x) ^ 2 * ‖ψ x‖ ^ 2 := by
  have huRe : IsWeakCoulombEigenfunction R Z E (fun x ↦ (TauCeti.W1p.value uRe x : ℂ)) :=
    (isWeakCoulombEigenfunction_re hψ).congr_ae (hRe.mono fun _ hx ↦ by dsimp only; rw [hx])
  have huIm : IsWeakCoulombEigenfunction R Z E (fun x ↦ (TauCeti.W1p.value uIm x : ℂ)) :=
    (isWeakCoulombEigenfunction_im hψ).congr_ae (hIm.mono fun _ hx ↦ by dsimp only; rw [hx])
  have h1 := caccioppoli_coulomb_w1p R Z E huRe hχ hK hχ_bdd hgrad_χ_bdd
  have h2 := caccioppoli_coulomb_w1p R Z E huIm hχ hK hχ_bdd hgrad_χ_bdd
  have hnorm_ae : ∀ᵐ x : Config N ∂volume,
      (TauCeti.W1p.value uRe x) ^ 2 + (TauCeti.W1p.value uIm x) ^ 2 = ‖ψ x‖ ^ 2 := by
    filter_upwards [hRe, hIm] with x hx1 hx2
    rw [hx1, hx2, Complex.sq_norm, Complex.normSq_apply]; ring
  have hlhs : (∫ x : Config N, (χ x) ^ 2 *
        (‖TauCeti.W1p.gradient uRe x‖ ^ 2 + ‖TauCeti.W1p.gradient uIm x‖ ^ 2)) =
      (∫ x, (χ x) ^ 2 * ‖TauCeti.W1p.gradient uRe x‖ ^ 2) +
        ∫ x, (χ x) ^ 2 * ‖TauCeti.W1p.gradient uIm x‖ ^ 2 := by
    simp_rw [mul_add]
    exact integral_add (integrable_sq_mul_norm_gradient_sq hχ.continuous hχ_bdd uRe)
      (integrable_sq_mul_norm_gradient_sq hχ.continuous hχ_bdd uIm)
  have hgrad_χ_c : Continuous fun x ↦ ‖∇ χ x‖ := (hχ.continuous_gradient (by simp)).norm
  have hrhs1 : (∫ x, ‖∇ χ x‖ ^ 2 * (TauCeti.W1p.value uRe x) ^ 2) +
        (∫ x, ‖∇ χ x‖ ^ 2 * (TauCeti.W1p.value uIm x) ^ 2) =
      ∫ x, ‖∇ χ x‖ ^ 2 * ‖ψ x‖ ^ 2 := by
    rw [← integral_add
      (integrable_sq_mul_value_sq (K := K) hgrad_χ_c
        (fun x ↦ by rw [abs_norm]; exact hgrad_χ_bdd x) uRe)
      (integrable_sq_mul_value_sq (K := K) hgrad_χ_c
        (fun x ↦ by rw [abs_norm]; exact hgrad_χ_bdd x) uIm)]
    exact integral_congr_ae
      (hnorm_ae.mono fun x hx ↦ by dsimp only [Pi.add_apply]; rw [← mul_add, hx])
  have hrhs2 : (∫ x, (χ x) ^ 2 * (TauCeti.W1p.value uRe x) ^ 2) +
        (∫ x, (χ x) ^ 2 * (TauCeti.W1p.value uIm x) ^ 2) =
      ∫ x, (χ x) ^ 2 * ‖ψ x‖ ^ 2 := by
    rw [← integral_add (integrable_sq_mul_value_sq hχ.continuous hχ_bdd uRe)
      (integrable_sq_mul_value_sq hχ.continuous hχ_bdd uIm)]
    exact integral_congr_ae
      (hnorm_ae.mono fun x hx ↦ by dsimp only [Pi.add_apply]; rw [← mul_add, hx])
  calc ∫ x : Config N, (χ x) ^ 2 *
        (‖TauCeti.W1p.gradient uRe x‖ ^ 2 + ‖TauCeti.W1p.gradient uIm x‖ ^ 2)
      = (∫ x, (χ x) ^ 2 * ‖TauCeti.W1p.gradient uRe x‖ ^ 2) +
          ∫ x, (χ x) ^ 2 * ‖TauCeti.W1p.gradient uIm x‖ ^ 2 := hlhs
    _ ≤ (9 * (∫ x, ‖∇ χ x‖ ^ 2 * (TauCeti.W1p.value uRe x) ^ 2) +
          (2 * |E| + 4 * coulombHardyConst N Z) *
            ∫ x, (χ x) ^ 2 * (TauCeti.W1p.value uRe x) ^ 2) +
        (9 * (∫ x, ‖∇ χ x‖ ^ 2 * (TauCeti.W1p.value uIm x) ^ 2) +
          (2 * |E| + 4 * coulombHardyConst N Z) *
            ∫ x, (χ x) ^ 2 * (TauCeti.W1p.value uIm x) ^ 2) := add_le_add h1 h2
    _ = 9 * ((∫ x, ‖∇ χ x‖ ^ 2 * (TauCeti.W1p.value uRe x) ^ 2) +
          ∫ x, ‖∇ χ x‖ ^ 2 * (TauCeti.W1p.value uIm x) ^ 2) +
        (2 * |E| + 4 * coulombHardyConst N Z) *
          ((∫ x, (χ x) ^ 2 * (TauCeti.W1p.value uRe x) ^ 2) +
            ∫ x, (χ x) ^ 2 * (TauCeti.W1p.value uIm x) ^ 2) := by ring
    _ = 9 * (∫ x : Config N, ‖∇ χ x‖ ^ 2 * ‖ψ x‖ ^ 2) +
        (2 * |E| + 4 * coulombHardyConst N Z) *
          ∫ x : Config N, (χ x) ^ 2 * ‖ψ x‖ ^ 2 := by rw [hrhs1, hrhs2]

end Caccioppoli

end CoulombEigenfunction
