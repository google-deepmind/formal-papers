module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Gradient
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Topology.Maps.OpenQuotient
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial

/-!
# Periodic Cube Integration Bridge, Transport Operators, and Divergence-Free Skew-Symmetry

This module develops the periodic cube Bochner integral bridge
`integral_periodicBoxMeasure_eq_setIntegral_cube`, Fréchet derivatives of rescaled real
trigonometric plane waves (`hasFDerivAt_mFourier_div_re`, `hasFDerivAt_mFourier_div_im`), the
bounded transport operator `periodicTransportCLM`, divergence-free transport skew-symmetry
(`integral_inner_periodicGradL2_mul_eq_zero`, `integral_inner_periodicGradL2_mul_eq_neg`), and
concrete 2D divergence-free vs. non-divergence-free sharpness witnesses on `UnitAddTorus (Fin d)`.

## Main declarations

* `UnitAddTorus.integral_periodicBoxMeasure_eq_setIntegral_cube`: equivalence between Bochner
  integration against `periodicBoxMeasure d L` and Euclidean integration over $(0, L]^d$.
* `UnitAddTorus.hasFDerivAt_mFourier_div_re`, `UnitAddTorus.hasFDerivAt_mFourier_div_im`:
  Fréchet derivatives of rescaled real cosine and sine plane waves on $\mathbb{R}^d$.
* `UnitAddTorus.periodicTransportCLM`, `UnitAddTorus.periodicTransportCLM_apply_ae`,
  `UnitAddTorus.inner_periodicTransportCLM_toL2`, `UnitAddTorus.norm_periodicTransportCLM_le`,
  `UnitAddTorus.periodicTransportCLM_sub`: bounded transport operator
  $u \mapsto \langle b, \nabla u \rangle$ from $H^1_{\mathrm{per}}([0, L]^d)$ into
  $L^2(\mathbb{T}^d, \mu_{d, L})$.
* `UnitAddTorus.integral_inner_periodicGradL2_mul_eq_zero`,
  `UnitAddTorus.integral_inner_periodicGradL2_mul_eq_neg`: divergence-free transport
  skew-symmetry and integration by parts.
* `UnitAddTorus.exists_divFree_and_nonDivFree_skew_witness`: concrete 2D divergence-free vs.
  non-divergence-free sharpness witness.

## References

* Shengbo Ma, Luhao Xue, Zhiwen Zhang, *Parametric Sensitivity of POD Reduced-Order Models for
  Semilinear Evolution Equations with Applications to G-Equations*, arXiv:2607.23212 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace UnitAddTorus

/-! ### 1. Cube Integral Bridge and Trigonometric Mode Derivatives -/

section CubeAndModes

/-- Bochner integral against `periodicBoxMeasure d L` equals the set integral over the open-closed
periodic cube `(0, L]^d` in `EuclideanSpace ℝ (Fin d)`. -/
theorem integral_periodicBoxMeasure_eq_setIntegral_cube {d : ℕ} {L : ℝ} (hL : 0 < L)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddTorus (Fin d) → E) :
    ∫ z : UnitAddTorus (Fin d), f z ∂(periodicBoxMeasure d L) =
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioc 0 L},
        f (fun i ↦ ((x i / L : ℝ) : UnitAddCircle)) := by
  let Q : Set (Fin d → ℝ) := {y | ∀ i : Fin d, y i ∈ Set.Ioc 0 L}
  have hstep1 :
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioc 0 L},
          f (fun i ↦ ((x i / L : ℝ) : UnitAddCircle)) =
        ∫ y in Q, f (fun i ↦ ((y i / L : ℝ) : UnitAddCircle)) := by
    simpa [Q] using (PiLp.volume_preserving_ofLp (Fin d)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
      (fun y : Fin d → ℝ ↦ f (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))) Q
  let e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    (Homeomorph.smul (Units.mk0 L⁻¹ (inv_ne_zero hL.ne'))).toMeasurableEquiv
  have he_map : Measure.map e (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal (L ^ d) • (volume : Measure (Fin d → ℝ)) := by
    change Measure.map (fun y : Fin d → ℝ ↦ L⁻¹ • y) volume = _
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hL.ne'), Module.finrank_pi,
      Fintype.card_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hL d)]
  let Q1 : Set (Fin d → ℝ) := {y : Fin d → ℝ | ∀ i : Fin d, y i ∈ Set.Ioc (0 : ℝ) 1}
  have hpre : e ⁻¹' Q1 = Q := by
    ext y; simp only [Q, Q1, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc]
    refine forall_congr' fun i ↦ ?_
    change 0 < L⁻¹ * y i ∧ L⁻¹ * y i ≤ 1 ↔ 0 < y i ∧ y i ≤ L
    conv_lhs => rw [← mul_zero L⁻¹, show (1 : ℝ) = L⁻¹ * L by field_simp [hL.ne']]
    rw [mul_lt_mul_iff_right₀ (inv_pos.2 hL), mul_le_mul_iff_right₀ (inv_pos.2 hL)]
  have hfn (y : Fin d → ℝ) :
      f (fun i ↦ ((y i / L : ℝ) : UnitAddCircle)) =
        f (fun i ↦ ((e y i : ℝ) : UnitAddCircle)) := by
    congr 1; funext i
    change ((y i / L : ℝ) : UnitAddCircle) = ((L⁻¹ * y i : ℝ) : UnitAddCircle)
    rw [div_eq_inv_mul]
  have hmap_eq :
      ∫ y in e ⁻¹' Q1, f (fun i ↦ ((e y i : ℝ) : UnitAddCircle)) =
        ∫ z in Q1, f (fun i ↦ ((z i : ℝ) : UnitAddCircle)) ∂(Measure.map e volume) := by
    rw [e.measurableEmbedding.setIntegral_map]
  have hpre0 : ∫ z : UnitAddTorus (Fin d), f z =
      ∫ y in Q1, f (fun i ↦ ((y i : ℝ) : UnitAddCircle)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact (UnitAddTorus.integral_preimage f 0).trans (by congr 1; ext x; simp [Q1])
  rw [hstep1]
  simp_rw [hfn]
  rw [← hpre, hmap_eq, he_map, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg hL.le d), integral_periodicBoxMeasure hL.le f, hpre0]

private theorem mFourier_div_L_re_im {d : ℕ} (L : ℝ) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (mFourier k (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))).re =
        Real.cos (2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * x i) ∧
      (mFourier k (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))).im =
        Real.sin (2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * x i) := by
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
  have harg : (2 * ↑Real.pi * I * ∑ i : Fin d, (k i : ℂ) * ((x i / L : ℝ) : ℂ)) =
      ((2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * x i : ℝ) : ℂ) * I := by
    push_cast; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact ⟨by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero],
    by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]⟩

private theorem hasFDerivAt_mFourier_theta {d : ℕ} (L : ℝ) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * y i)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 fun i : Fin d ↦ 2 * Real.pi * (k i : ℝ) / L)) x := by
  let vk : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦ 2 * Real.pi * (k i : ℝ) / L
  have hEq : (fun y : EuclideanSpace ℝ (Fin d) ↦ 2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * y i) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) vk := by
    funext y; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [vk, RCLike.inner_apply, conj_trivial]
    change 2 * Real.pi / L * (↑(k i) * y.ofLp i) = y.ofLp i * (2 * Real.pi * ↑(k i) / L); ring
  rw [hEq]; exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) vk).hasFDerivAt

/-- Fréchet derivative of the real cosine mode
`x ↦ (mFourier k (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))).re` on `EuclideanSpace ℝ (Fin d)`. -/
theorem hasFDerivAt_mFourier_div_re {d : ℕ} (L : ℝ) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        (mFourier k (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))).re)
      (-(mFourier k (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))).im •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (WithLp.toLp 2 fun i : Fin d ↦ 2 * Real.pi * (k i : ℝ) / L)) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦
      (mFourier k (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))).re) =
      fun y ↦ Real.cos (2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * y i) from
    funext fun y ↦ (mFourier_div_L_re_im L k y).1, (mFourier_div_L_re_im L k x).2]
  exact (Real.hasDerivAt_cos _).comp_hasFDerivAt x (hasFDerivAt_mFourier_theta L k x)

/-- Fréchet derivative of the real sine mode
`x ↦ (mFourier k (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))).im` on `EuclideanSpace ℝ (Fin d)`. -/
theorem hasFDerivAt_mFourier_div_im {d : ℕ} (L : ℝ) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        (mFourier k (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))).im)
      ((mFourier k (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))).re •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (WithLp.toLp 2 fun i : Fin d ↦ 2 * Real.pi * (k i : ℝ) / L)) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦
      (mFourier k (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))).im) =
      fun y ↦ Real.sin (2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * y i) from
    funext fun y ↦ (mFourier_div_L_re_im L k y).2, (mFourier_div_L_re_im L k x).1]
  exact (Real.hasDerivAt_sin _).comp_hasFDerivAt x (hasFDerivAt_mFourier_theta L k x)

end CubeAndModes

/-! ### 2. Bounded Transport Operator and Divergence-Free Skew-Symmetry -/

section TransportAndSkew

private theorem mem_symmClosure_iff_div {d : ℕ} (S : Finset (Fin d → ℤ)) (k : Fin d → ℤ) :
    -k ∈ S ∪ S.image Neg.neg ↔ k ∈ S ∪ S.image Neg.neg := by
  simp only [Finset.mem_union, Finset.mem_image]
  refine ⟨fun h ↦ h.elim (fun hk ↦ .inr ⟨-k, hk, neg_neg k⟩)
      (fun ⟨_, hj, hjk⟩ ↦ .inl (neg_inj.1 hjk ▸ hj)),
    fun h ↦ h.elim (fun hk ↦ .inr ⟨k, hk, rfl⟩) ?_⟩
  rintro ⟨j, hj, hjk⟩; rw [← hjk, neg_neg]; exact .inl hj

private def realTrigSum {d : ℕ} (T : Finset (Fin d → ℤ)) (c s : (Fin d → ℤ) → ℝ)
    (z : UnitAddTorus (Fin d)) : ℝ :=
  ∑ k ∈ T, (c k * (mFourier k z).re - s k * (mFourier k z).im)

private theorem continuous_realTrigSum {d : ℕ} (T : Finset (Fin d → ℤ))
    (c s : (Fin d → ℤ) → ℝ) : Continuous (realTrigSum T c s) := by
  change Continuous fun z ↦ ∑ k ∈ T, (c k * (mFourier k z).re - s k * (mFourier k z).im)
  fun_prop

private theorem torusCoeff_realTrigSum {d : ℕ} (T : Finset (Fin d → ℤ))
    (hT : ∀ k, -k ∈ T ↔ k ∈ T) (c s : (Fin d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k) (n : Fin d → ℤ) :
    torusCosCoeff (realTrigSum T c s) n = (if n ∈ T then c n else 0) ∧
      torusSinCoeff (realTrigSum T c s) n = (if n ∈ T then s n else 0) := by
  let g : UnitAddTorus (Fin d) → ℂ := fun z ↦ ∑ k ∈ T, ((c k : ℂ) + (s k : ℂ) * I) * mFourier k z
  have hg_im (z : UnitAddTorus (Fin d)) : (g z).im = 0 := by
    have hconj : star (g z) = g z := by
      simp only [g, Complex.star_def, map_sum, map_mul, map_add, conj_ofReal, conj_I,
        ← mFourier_neg]
      refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ (hT k).2 hk)
        (fun _ _ _ _ h ↦ neg_inj.1 h) (fun k hk ↦ ⟨-k, (hT k).2 hk, neg_neg k⟩)
        fun k _ ↦ by rw [hc k, hs k]; simp [mul_neg]
    have him : -(g z).im = (g z).im := by simpa using congrArg Complex.im hconj
    linarith
  have hg_eq (z : UnitAddTorus (Fin d)) : ((realTrigSum T c s z : ℝ) : ℂ) = g z := by
    apply Complex.ext
    · simp only [ofReal_re, realTrigSum, g, Complex.re_sum, Complex.mul_re, Complex.add_re,
        Complex.add_im, Complex.mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, mul_one, zero_add]
    · simp [hg_im z]
  have hint_c : Integrable (fun z ↦ mFourier (-n) z * ((realTrigSum T c s z : ℝ) : ℂ)) :=
    ((mFourier (-n)).continuous.mul (Complex.continuous_ofReal.comp
      (continuous_realTrigSum T c s))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_g : ∫ z : UnitAddTorus (Fin d), mFourier (-n) z * ((realTrigSum T c s z : ℝ) : ℂ) =
      if n ∈ T then (c n : ℂ) + (s n : ℂ) * I else 0 := by
    simp_rw [hg_eq, g, Finset.mul_sum]
    rw [integral_finsetSum (f := fun k z ↦
        mFourier (-n) z * (((c k : ℂ) + (s k : ℂ) * I) * mFourier k z)) T fun k _ ↦
      ((mFourier (-n)).continuous.mul (continuous_const.mul
        (mFourier k).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)]
    have hterm (k : Fin d → ℤ) :
        ∫ z : UnitAddTorus (Fin d), mFourier (-n) z * (((c k : ℂ) + (s k : ℂ) * I) * mFourier k z) =
          ((c k : ℂ) + (s k : ℂ) * I) * (if k = n then (1 : ℂ) else 0) := by
      have hfun : (fun z : UnitAddTorus (Fin d) ↦
            mFourier (-n) z * (((c k : ℂ) + (s k : ℂ) * I) * mFourier k z)) =
          fun z ↦ ((c k : ℂ) + (s k : ℂ) * I) * mFourier (-n + k) z := by
        funext z; rw [mFourier_add]; ring
      rw [hfun, integral_const_mul, TauCeti.UnitAddTorus.integral_mFourier]
      rw [if_congr ⟨fun h ↦ (neg_add_eq_zero.1 h).symm, fun h ↦ by simp [h]⟩ rfl rfl]
    simp_rw [hterm]; by_cases hn : n ∈ T <;> simp [hn]
  have hcos : torusCosCoeff (realTrigSum T c s) n =
      (∫ z : UnitAddTorus (Fin d), mFourier (-n) z * ((realTrigSum T c s z : ℝ) : ℂ)).re := by
    rw [torusCosCoeff_def, show (∫ z, mFourier (-n) z * ((realTrigSum T c s z : ℝ) : ℂ)).re =
        Complex.reCLM (∫ z, mFourier (-n) z * ((realTrigSum T c s z : ℝ) : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint_c]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [Complex.mul_re])
  have hsin : torusSinCoeff (realTrigSum T c s) n =
      (∫ z : UnitAddTorus (Fin d), mFourier (-n) z * ((realTrigSum T c s z : ℝ) : ℂ)).im := by
    rw [torusSinCoeff_def, show (∫ z, mFourier (-n) z * ((realTrigSum T c s z : ℝ) : ℂ)).im =
        Complex.imCLM (∫ z, mFourier (-n) z * ((realTrigSum T c s z : ℝ) : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm hint_c]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [Complex.mul_im])
  rw [hcos, hsin, hint_g]; split_ifs <;> simp

private theorem continuous_of_continuous_div_lift {d : ℕ} {L : ℝ} (hL : 0 < L)
    {E : Type*} [TopologicalSpace E] {b : UnitAddTorus (Fin d) → E}
    (hb : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      b (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))) : Continuous b := by
  let q1 : (EuclideanSpace ℝ (Fin d)) ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.trans
      (Homeomorph.piCongrRight fun _ ↦ Homeomorph.smul (Units.mk0 L⁻¹ (inv_ne_zero hL.ne')))
  let q2 : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun y i ↦ (y i : UnitAddCircle)
  have hq : IsOpenQuotientMap (q2 ∘ q1) :=
    (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).comp
      q1.isOpenQuotientMap
  rw [← hq.continuous_comp_iff]
  refine hb.congr fun x ↦ ?_
  congr 1; funext i
  change ((x i / L : ℝ) : UnitAddCircle) = ((L⁻¹ * x i : ℝ) : UnitAddCircle)
  rw [div_eq_inv_mul]

private theorem memLp_bDotGrad {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) (hb : Continuous b)
    (w : PeriodicSobolev d L 1) :
    MemLp (fun z ↦ ⟪b z, periodicGradL2 d L w z⟫_ℝ) 2 (periodicBoxMeasure d L) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  exact (Lp.memLp (periodicGradL2 d L w)).of_le_mul (c := max M 0)
    (hb.aestronglyMeasurable.inner (Lp.aestronglyMeasurable _))
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hM z (Set.mem_univ z)).trans (le_max_left _ _))
          (norm_nonneg _)))

/-- Bounded linear transport operator `u ↦ ⟪b, ∇u⟫_ℝ` from `PeriodicSobolev d L 1` into
`Lp ℝ 2 (periodicBoxMeasure d L)` for a continuous periodic vector field
`b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
def periodicTransportCLM {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) (hb : Continuous b) :
    PeriodicSobolev d L 1 →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
  let hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : UnitAddTorus (Fin d), ‖b z‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun z ↦ (hM z (Set.mem_univ z)).trans (le_max_left _ _)⟩
  let M : ℝ := hbd.choose
  have hM0 : 0 ≤ M := hbd.choose_spec.1
  have hMb : ∀ z, ‖b z‖ ≤ M := hbd.choose_spec.2
  let raw : PeriodicSobolev d L 1 → Lp ℝ 2 (periodicBoxMeasure d L) := fun w ↦
    (memLp_bDotGrad b hb w).toLp (fun z ↦ ⟪b z, periodicGradL2 d L w z⟫_ℝ)
  LinearMap.mkContinuous
    { toFun := raw
      map_add' := fun u v ↦ Lp.ext (by
        filter_upwards [(memLp_bDotGrad b hb (u + v)).coeFn_toLp,
          (memLp_bDotGrad b hb u).coeFn_toLp, (memLp_bDotGrad b hb v).coeFn_toLp,
          Lp.coeFn_add (raw u) (raw v), (periodicGradL2 d L).map_add u v ▸
            Lp.coeFn_add (periodicGradL2 d L u) (periodicGradL2 d L v)] with z huv hu hv hadd hg
        change (raw (u + v) z) = (raw u + raw v) z
        rw [hadd, Pi.add_apply, huv, hu, hv, hg, Pi.add_apply, inner_add_right])
      map_smul' := fun c u ↦ Lp.ext (by
        filter_upwards [(memLp_bDotGrad b hb (c • u)).coeFn_toLp,
          (memLp_bDotGrad b hb u).coeFn_toLp, Lp.coeFn_smul c (raw u),
          (periodicGradL2 d L).map_smul c u ▸ Lp.coeFn_smul c (periodicGradL2 d L u)]
          with z hcu hu hsmul hg
        change (raw (c • u) z) = (c • raw u) z
        rw [hsmul, Pi.smul_apply, smul_eq_mul, hcu, hu, hg, Pi.smul_apply, inner_smul_right]) }
    M fun w ↦ by
      change ‖raw w‖ ≤ M * ‖w‖
      have hle : eLpNorm (raw w : UnitAddTorus (Fin d) → ℝ) 2 (periodicBoxMeasure d L) ≤
          ENNReal.ofReal M * eLpNorm (periodicGradL2 d L w : UnitAddTorus (Fin d) →
            EuclideanSpace ℝ (Fin d)) 2 (periodicBoxMeasure d L) := by
        rw [eLpNorm_congr_ae (memLp_bDotGrad b hb w).coeFn_toLp]
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (hb.aestronglyMeasurable.inner (Lp.aestronglyMeasurable _))
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hMb z) (norm_nonneg _))) 2
      have hnorm : ‖raw w‖ ≤ M * ‖periodicGradL2 d L w‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (Lp.eLpNorm_ne_top (periodicGradL2 d L w))) hle
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0] at htr
      exact hnorm.trans (mul_le_mul_of_nonneg_left (norm_periodicGradL2_le w) hM0)

/-- Almost-everywhere evaluation of `periodicTransportCLM`. -/
theorem periodicTransportCLM_apply_ae {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) (hb : Continuous b)
    (u : PeriodicSobolev d L 1) :
    (periodicTransportCLM b hb u : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      fun z ↦ ⟪b z, periodicGradL2 d L u z⟫_ℝ :=
  (memLp_bDotGrad b hb u).coeFn_toLp

/-- Explicit $L^2$ norm bound for `periodicTransportCLM` in terms of an $L^\infty$ bound `M` on
`b`: `‖periodicTransportCLM b hb u‖ ≤ M * ‖periodicGradL2 d L u‖`. -/
theorem norm_periodicTransportCLM_le {d : ℕ} {L : ℝ} [Fact (0 < L)]
    {b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : Continuous b)
    {M : ℝ} (hM : ∀ z, ‖b z‖ ≤ M) (u : PeriodicSobolev d L 1) :
    ‖periodicTransportCLM b hb u‖ ≤ M * ‖periodicGradL2 d L u‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg (b 0)).trans (hM 0)
  have hle : eLpNorm (periodicTransportCLM b hb u : UnitAddTorus (Fin d) → ℝ) 2
        (periodicBoxMeasure d L) ≤
      ENNReal.ofReal M * eLpNorm (periodicGradL2 d L u : UnitAddTorus (Fin d) →
        EuclideanSpace ℝ (Fin d)) 2 (periodicBoxMeasure d L) := by
    rw [eLpNorm_congr_ae (periodicTransportCLM_apply_ae b hb u)]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hb.aestronglyMeasurable.inner (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))) 2
  rw [Lp.norm_def, Lp.norm_def]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Lp.eLpNorm_ne_top (periodicGradL2 d L u))) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0] at htr

/-- Subtraction identity for `periodicTransportCLM` in the velocity field. -/
theorem periodicTransportCLM_sub {d : ℕ} {L : ℝ} [Fact (0 < L)]
    {b₁ b₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb₁ : Continuous b₁) (hb₂ : Continuous b₂) (u : PeriodicSobolev d L 1) :
    periodicTransportCLM (fun z ↦ b₁ z - b₂ z) (hb₁.sub hb₂) u =
      periodicTransportCLM b₁ hb₁ u - periodicTransportCLM b₂ hb₂ u := by
  refine Lp.ext ?_
  filter_upwards [periodicTransportCLM_apply_ae (fun z ↦ b₁ z - b₂ z) (hb₁.sub hb₂) u,
    periodicTransportCLM_apply_ae b₁ hb₁ u, periodicTransportCLM_apply_ae b₂ hb₂ u,
    Lp.coeFn_sub (periodicTransportCLM b₁ hb₁ u) (periodicTransportCLM b₂ hb₂ u)] with
      z h12 h1 h2 hs
  rw [hs, Pi.sub_apply, h12, h1, h2, inner_sub_left]

/-- Inner product representation of `periodicTransportCLM` against `PeriodicSobolev.toL2 v`. -/
theorem inner_periodicTransportCLM_toL2 {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) (hb : Continuous b)
    (u v : PeriodicSobolev d L 1) :
    ⟪periodicTransportCLM b hb u, PeriodicSobolev.toL2 v⟫_ℝ =
      ∫ z, ⟪b z, periodicGradL2 d L u z⟫_ℝ * (PeriodicSobolev.toL2 v z)
        ∂(periodicBoxMeasure d L) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [periodicTransportCLM_apply_ae b hb u] with z hz
  change ⟪periodicTransportCLM b hb u z, PeriodicSobolev.toL2 v z⟫_ℝ = _
  rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem lp_ae_eq_realTrigSum {d : ℕ} {L : ℝ} (hL : 0 < L)
    (T : Finset (Fin d → ℤ)) (hT : ∀ k, -k ∈ T ↔ k ∈ T)
    (c s : (Fin d → ℤ) → ℝ) (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k)
    (f : Lp ℝ 2 (periodicBoxMeasure d L))
    (hf_cos : ∀ k, torusCosCoeff f k = if k ∈ T then c k else 0)
    (hf_sin : ∀ k, torusSinCoeff f k = if k ∈ T then s k else 0) :
    (f : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L] realTrigSum T c s := by
  have hmem : MemLp (realTrigSum T c s) 2 (periodicBoxMeasure d L) :=
    (continuous_realTrigSum T c s).memLp_of_hasCompactSupport (.of_compactSpace _)
  have heq : f = hmem.toLp (realTrigSum T c s) := by
    refine eq_of_torusCoeff_eq_periodic hL (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [hf_cos, torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 hmem.coeFn_toLp)]
      exact (torusCoeff_realTrigSum T hT c s hc hs k).1.symm
    · rw [hf_sin, torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 hmem.coeFn_toLp)]
      exact (torusCoeff_realTrigSum T hT c s hc hs k).2.symm
  rw [heq]; exact hmem.coeFn_toLp

private theorem hasFDerivAt_realTrigSum_div {d : ℕ} (L : ℝ) (T : Finset (Fin d → ℤ))
    (c s : (Fin d → ℤ) → ℝ) (y : Fin d → ℝ) :
    let q : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun w i ↦ ((w i / L : ℝ) : UnitAddCircle)
    ∃ f' : (Fin d → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun w ↦ realTrigSum T c s (q w)) f' y ∧
        ∀ j : Fin d, f' (Pi.single j 1) =
          realTrigSum T (fun k ↦ -(2 * Real.pi * (k j : ℝ) / L * s k))
            (fun k ↦ 2 * Real.pi * (k j : ℝ) / L * c k) (q y) := by
  intro q
  let toEuc : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap
  have hL : ∀ x : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦
        realTrigSum T c s (fun i ↦ ((w i / L : ℝ) : UnitAddCircle)))
        (∑ k ∈ T, (c k • (-(mFourier k (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))).im •
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
              (WithLp.toLp 2 fun i : Fin d ↦ 2 * Real.pi * (k i : ℝ) / L)) -
          s k • ((mFourier k (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))).re •
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
              (WithLp.toLp 2 fun i : Fin d ↦ 2 * Real.pi * (k i : ℝ) / L)))) x := fun x ↦
    HasFDerivAt.fun_sum fun k _ ↦
      ((hasFDerivAt_mFourier_div_re L k x).const_smul (c k)).sub
        ((hasFDerivAt_mFourier_div_im L k x).const_smul (s k))
  refine ⟨_, (hL (toEuc y)).comp y toEuc.hasFDerivAt, fun j ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    sub_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  have hto : toEuc (Pi.single j 1) = EuclideanSpace.basisFun (Fin d) ℝ j := by
    ext i; simp [toEuc, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  rw [hto]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hre : (mFourier k (fun i ↦ ((toEuc y i / L : ℝ) : UnitAddCircle))).re =
      (mFourier k (q y)).re := rfl
  have him : (mFourier k (fun i ↦ ((toEuc y i / L : ℝ) : UnitAddCircle))).im =
      (mFourier k (q y)).im := rfl
  have hinn : ⟪(WithLp.toLp 2 fun i : Fin d ↦ 2 * Real.pi * (k i : ℝ) / L),
      EuclideanSpace.basisFun (Fin d) ℝ j⟫_ℝ = 2 * Real.pi * (k j : ℝ) / L := by
    rw [EuclideanSpace.inner_basisFun_real]
  rw [hre, him, hinn]; ring

private theorem realTrigSum_div_sq_integral_eq_zero {n : ℕ} {L : ℝ} (hL : 0 < L)
    (b : UnitAddTorus (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (hb_diff : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      b (fun i ↦ ((x i / L : ℝ) : UnitAddCircle)))
    (hb_div : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      ∑ j : Fin (n + 1), (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        b (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))) x
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) j = 0)
    (T : Finset (Fin (n + 1) → ℤ)) (c s : (Fin (n + 1) → ℤ) → ℝ) :
    let uPoly := realTrigSum T c s
    let gPoly : Fin (n + 1) → UnitAddTorus (Fin (n + 1)) → ℝ := fun j ↦
      realTrigSum T (fun k ↦ -(2 * Real.pi * (k j : ℝ) / L * s k))
        (fun k ↦ 2 * Real.pi * (k j : ℝ) / L * c k)
    ∫ x in {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i : Fin (n + 1), x i ∈ Set.Ioc 0 L},
        (∑ j : Fin (n + 1), b (fun i ↦ ((x i / L : ℝ) : UnitAddCircle)) j *
          gPoly j (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))) *
          uPoly (fun i ↦ ((x i / L : ℝ) : UnitAddCircle)) = 0 := by
  intro uPoly gPoly
  let q : (Fin (n + 1) → ℝ) → UnitAddTorus (Fin (n + 1)) := fun y i ↦
    ((y i / L : ℝ) : UnitAddCircle)
  let toEuc : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearMap
  let bLift : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun w ↦
    b (fun i ↦ ((w i / L : ℝ) : UnitAddCircle))
  have hto (j : Fin (n + 1)) :
      toEuc (Pi.single j 1) = EuclideanSpace.basisFun (Fin (n + 1)) ℝ j := by
    ext i; simp [toEuc, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  let uE : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ uPoly (q y)
  let bE : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) := fun y ↦ b (q y)
  have huE_diff (y : Fin (n + 1) → ℝ) := hasFDerivAt_realTrigSum_div L T c s y
  have hbE_diff (y : Fin (n + 1) → ℝ) :
      HasFDerivAt bE ((fderiv ℝ bLift (toEuc y)).comp toEuc) y :=
    ((hb_diff.differentiable one_ne_zero) (toEuc y)).hasFDerivAt.comp y toEuc.hasFDerivAt
  let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun j y ↦ (uE y) ^ 2 * bE y j
  let f' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun j y ↦
    (2 * uE y * bE y j) • Classical.choose (huE_diff y) +
      (uE y ^ 2) • ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
        ((fderiv ℝ bLift (toEuc y)).comp toEuc))
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    (0 : Fin (n + 1) → ℝ) (fun _ ↦ L) (fun _ ↦ hL.le) f f' ∅ Set.countable_empty
    (fun j ↦ (((continuous_realTrigSum T _ _).comp (by fun_prop)).pow 2).continuousOn.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        (hb_diff.continuous.comp toEuc.continuous)).continuousOn)
    (fun y _ j ↦ by
      have h1 := (Classical.choose_spec (huE_diff y)).1
      have hsq : HasFDerivAt (fun z ↦ uE z ^ 2) ((2 * uE y) • Classical.choose (huE_diff y)) y := by
        rw [show (fun z ↦ uE z ^ 2) = fun z ↦ uE z * uE z from funext fun z ↦ sq _]
        convert h1.mul h1 using 1; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
      refine (hsq.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp y
        (hbE_diff y))).congr_fderiv ?_
      ext v; simp only [f', add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
      change uE y ^ 2 * (fderiv ℝ bLift (toEuc y) (toEuc v)).ofLp j +
          (bE y).ofLp j * ((2 * uE y) * Classical.choose (huE_diff y) v) =
        (2 * uE y * (bE y).ofLp j) * Classical.choose (huE_diff y) v +
          uE y ^ 2 * (fderiv ℝ bLift (toEuc y) (toEuc v)).ofLp j; ring)
    (by
      have hterm_cont (j : Fin (n + 1)) : Continuous (fun y ↦ f' j y (Pi.single j 1)) := by
        have hdiv_sum : (fun y ↦ f' j y (Pi.single j 1)) = fun y ↦
            2 * uE y * bE y j * gPoly j (q y) + uE y ^ 2 *
              (fderiv ℝ bLift (toEuc y) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) j := by
          funext y
          simp only [f', add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
            (Classical.choose_spec (huE_diff y)).2 j, hto j]
          change (2 * uE y * bE y j) * gPoly j (q y) + uE y ^ 2 *
            (fderiv ℝ bLift (toEuc y) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)).ofLp j = _
          ring
        rw [hdiv_sum]
        have h1 : Continuous uE := (continuous_realTrigSum T _ _).comp (by fun_prop)
        have h2 : Continuous bE := hb_diff.continuous.comp toEuc.continuous
        have h3 : Continuous (fun y ↦ gPoly j (q y)) :=
          (continuous_realTrigSum T _ _).comp (by fun_prop)
        have h4 : Continuous fun y ↦ (fderiv ℝ bLift (toEuc y)
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) j :=
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
            (((hb_diff.continuous_fderiv one_ne_zero).comp toEuc.continuous).clm_apply
              continuous_const)
        exact (((continuous_const.mul h1).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
          h2)).mul h3).add ((h1.pow 2).mul h4)
      exact Continuous.integrableOn_Icc (by fun_prop))
  have hrhs_zero : ∑ j : Fin (n + 1),
      ((∫ x in Set.Icc ((0 : Fin (n + 1) → ℝ) ∘ Fin.succAbove j)
            ((fun _ ↦ L) ∘ Fin.succAbove j), f j (Fin.insertNth j L x)) -
        ∫ x in Set.Icc ((0 : Fin (n + 1) → ℝ) ∘ Fin.succAbove j)
            ((fun _ ↦ L) ∘ Fin.succAbove j),
          f j (Fin.insertNth j ((0 : Fin (n + 1) → ℝ) j) x)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ sub_eq_zero.2 (congrArg _ (funext fun x ↦ ?_))
    have hq_eq : q (Fin.insertNth j L x) = q (Fin.insertNth j ((0 : Fin (n + 1) → ℝ) j) x) := by
      funext i; by_cases hi : i = j
      · subst hi; simp only [q, Fin.insertNth_apply_same, Pi.zero_apply, div_self hL.ne', zero_div]
        exact AddCircle.coe_period 1
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi; simp [q]
    simp only [f, uE, bE, hq_eq]
  rw [hrhs_zero] at hdiv
  have hlhs_eq : (fun y ↦ ∑ j : Fin (n + 1), f' j y (Pi.single j 1)) =
      fun y ↦ 2 * ((∑ j : Fin (n + 1), b (q y) j * gPoly j (q y)) * uPoly (q y)) := by
    funext y
    have hterm (j : Fin (n + 1)) : f' j y (Pi.single j 1) =
        2 * (b (q y) j * gPoly j (q y) * uPoly (q y)) + uPoly (q y) ^ 2 *
          (fderiv ℝ bLift (toEuc y) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) j := by
      simp only [f', add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        (Classical.choose_spec (huE_diff y)).2 j, hto j]
      change (2 * uPoly (q y) * b (q y) j) * gPoly j (q y) + uPoly (q y) ^ 2 *
        (fderiv ℝ bLift (toEuc y) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)).ofLp j = _; ring
    have hb_div' : ∑ j : Fin (n + 1),
        (fderiv ℝ bLift (toEuc y) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) j = 0 :=
      hb_div (toEuc y)
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hb_div', mul_zero,
      add_zero, Finset.sum_mul]
  rw [hlhs_eq, integral_const_mul, mul_eq_zero, or_iff_right two_ne_zero] at hdiv
  have h1 := (PiLp.volume_preserving_ofLp (Fin (n + 1))).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.measurableEmbedding
    (fun y : Fin (n + 1) → ℝ ↦ (∑ j : Fin (n + 1), b (q y) j * gPoly j (q y)) * uPoly (q y))
    {y : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), y i ∈ Set.Ioc 0 L}
  change (∫ (x : EuclideanSpace ℝ (Fin (n + 1))) in
        {x | ∀ (i : Fin (n + 1)), x.ofLp i ∈ Set.Ioc 0 L},
      (∑ j, (b (q x.ofLp)).ofLp j * gPoly j (q x.ofLp)) * uPoly (q x.ofLp)) =
      ∫ (y : Fin (n + 1) → ℝ) in {y | ∀ (i : Fin (n + 1)), y i ∈ Set.Ioc 0 L},
        (∑ j, (b (q y)).ofLp j * gPoly j (q y)) * uPoly (q y) at h1
  rw [show ({y : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), y i ∈ Set.Ioc 0 L}) =
      Set.univ.pi (fun _ : Fin (n + 1) ↦ Set.Ioc 0 L) by ext y; simp] at h1
  have h2 : (∫ (y : Fin (n + 1) → ℝ) in Set.univ.pi (fun _ : Fin (n + 1) ↦ Set.Ioc 0 L),
        (∑ j, (b (q y)).ofLp j * gPoly j (q y)) * uPoly (q y)) =
      ∫ (y : Fin (n + 1) → ℝ) in Set.Icc (0 : Fin (n + 1) → ℝ) (fun _ ↦ L),
        (∑ j, (b (q y)).ofLp j * gPoly j (q y)) * uPoly (q y) := by
    rw [volume_pi]; exact setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc
  exact h1.trans (h2.trans hdiv)

private theorem integral_inner_periodicGradL2_mul_freqTrunc {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (hb_diff : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin d) ↦
      b (fun i ↦ ((x i / L : ℝ) : UnitAddCircle)))
    (hb_div : ∀ x : EuclideanSpace ℝ (Fin d),
      ∑ j : Fin d, (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
        b (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))) x (EuclideanSpace.basisFun (Fin d) ℝ j)) j = 0)
    (S : Finset (Fin d → ℤ)) (u : PeriodicSobolev d L 1) :
    ∫ z, ⟪b z, periodicGradL2 d L (PeriodicSobolev.freqTrunc S u) z⟫_ℝ *
        (PeriodicSobolev.toL2 (PeriodicSobolev.freqTrunc S u) z) ∂(periodicBoxMeasure d L) = 0 := by
  cases d with
  | zero =>
    have hae : (fun z ↦ ⟪b z, periodicGradL2 0 L (PeriodicSobolev.freqTrunc S u) z⟫_ℝ *
        (PeriodicSobolev.toL2 (PeriodicSobolev.freqTrunc S u) z)) = fun _ ↦ 0 := funext fun z ↦
      by rw [Subsingleton.elim (periodicGradL2 0 L _ z) 0, inner_zero_right, zero_mul]
    rw [hae, integral_zero]
  | succ n =>
    let T : Finset (Fin (n + 1) → ℤ) := S ∪ S.image Neg.neg
    let uPoly := realTrigSum T (torusCosCoeff u.val) (torusSinCoeff u.val)
    let gPoly : Fin (n + 1) → UnitAddTorus (Fin (n + 1)) → ℝ := fun j ↦
      realTrigSum T (fun k ↦ -(2 * Real.pi * (k j : ℝ) / L * torusSinCoeff u.val k))
        (fun k ↦ 2 * Real.pi * (k j : ℝ) / L * torusCosCoeff u.val k)
    have hu_ae : (PeriodicSobolev.toL2 (PeriodicSobolev.freqTrunc S u) :
        UnitAddTorus (Fin (n + 1)) → ℝ) =ᵐ[periodicBoxMeasure (n + 1) L] uPoly :=
      lp_ae_eq_realTrigSum hL.out T (mem_symmClosure_iff_div S) _ _
        (torusCosCoeff_neg _) (torusSinCoeff_neg _) _
        (fun k ↦ by rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.torusCosCoeff_freqTrunc])
        (fun k ↦ by rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.torusSinCoeff_freqTrunc])
    have hg_ae (j : Fin (n + 1)) :
        (periodicPartialDerivL2 (n + 1) L j (PeriodicSobolev.freqTrunc S u) :
          UnitAddTorus (Fin (n + 1)) → ℝ) =ᵐ[periodicBoxMeasure (n + 1) L] gPoly j :=
      lp_ae_eq_realTrigSum hL.out T (mem_symmClosure_iff_div S) _ _
        (fun r ↦ by simp only [Pi.neg_apply, Int.cast_neg, torusSinCoeff_neg]; ring)
        (fun r ↦ by simp only [Pi.neg_apply, Int.cast_neg, torusCosCoeff_neg]; ring) _
        (fun k ↦ by
          rw [torusCosCoeff_periodicPartialDerivL2, PeriodicSobolev.torusSinCoeff_freqTrunc]
          dsimp only [T]; by_cases hk : k ∈ S ∪ S.image Neg.neg <;> simp [hk])
        (fun k ↦ by
          rw [torusSinCoeff_periodicPartialDerivL2, PeriodicSobolev.torusCosCoeff_freqTrunc]
          dsimp only [T]; by_cases hk : k ∈ S ∪ S.image Neg.neg <;> simp [hk])
    have hint_ae :
        (fun z ↦ ⟪b z, periodicGradL2 (n + 1) L (PeriodicSobolev.freqTrunc S u) z⟫_ℝ *
            (PeriodicSobolev.toL2 (PeriodicSobolev.freqTrunc S u) z)) =ᵐ[
            periodicBoxMeasure (n + 1) L]
          fun z ↦ (∑ j : Fin (n + 1), b z j * gPoly j z) * uPoly z := by
      filter_upwards [periodicGradL2_apply_ae (PeriodicSobolev.freqTrunc S u),
        ae_all_iff.2 hg_ae, hu_ae] with z hgrad hg hu
      rw [PiLp.inner_apply, hu]
      exact congrArg (· * uPoly z) (Finset.sum_congr rfl fun j _ ↦ by
        rw [hgrad j, hg j, RCLike.inner_apply, conj_trivial, mul_comm])
    rw [integral_congr_ae hint_ae, integral_periodicBoxMeasure_eq_setIntegral_cube hL.out]
    exact realTrigSum_div_sq_integral_eq_zero hL.out b hb_diff hb_div T
      (torusCosCoeff u.val) (torusSinCoeff u.val)

/-- **Divergence-free skew-symmetry on `UnitAddTorus (Fin d)`**: if a vector field
`b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)` has $C^1$ lift
`bLift x := b (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))` with vanishing Euclidean divergence
`∑ j, (fderiv ℝ bLift x (EuclideanSpace.basisFun (Fin d) ℝ j)) j = 0`, then
`∫ z, ⟪b z, periodicGradL2 d L u z⟫_ℝ * (PeriodicSobolev.toL2 u z) ∂(periodicBoxMeasure d L) = 0`
for every `u ∈ PeriodicSobolev d L 1`. -/
theorem integral_inner_periodicGradL2_mul_eq_zero {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (hb_diff : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin d) ↦
      b (fun i ↦ ((x i / L : ℝ) : UnitAddCircle)))
    (hb_div : ∀ x : EuclideanSpace ℝ (Fin d),
      ∑ j : Fin d, (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
        b (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))) x (EuclideanSpace.basisFun (Fin d) ℝ j)) j = 0)
    (u : PeriodicSobolev d L 1) :
    ∫ z, ⟪b z, periodicGradL2 d L u z⟫_ℝ * (PeriodicSobolev.toL2 u z) ∂(periodicBoxMeasure d L) =
      0 := by
  have hb_cont : Continuous b := continuous_of_continuous_div_lift hL.out hb_diff.continuous
  rw [← inner_periodicTransportCLM_toL2 b hb_cont u u]
  have htend : Tendsto (fun S : Finset (Fin d → ℤ) ↦
      ⟪periodicTransportCLM b hb_cont (PeriodicSobolev.freqTrunc S u),
        PeriodicSobolev.toL2 (PeriodicSobolev.freqTrunc S u)⟫_ℝ)
      atTop (𝓝 ⟪periodicTransportCLM b hb_cont u, PeriodicSobolev.toL2 u⟫_ℝ) :=
    ((periodicTransportCLM b hb_cont).continuous.tendsto u |>.comp
      (PeriodicSobolev.tendsto_freqTrunc u)).inner
      ((PeriodicSobolev.toL2.continuous.tendsto u).comp (PeriodicSobolev.tendsto_freqTrunc u))
  have hzero : (fun S : Finset (Fin d → ℤ) ↦
      ⟪periodicTransportCLM b hb_cont (PeriodicSobolev.freqTrunc S u),
        PeriodicSobolev.toL2 (PeriodicSobolev.freqTrunc S u)⟫_ℝ) = fun _ ↦ 0 := funext fun S ↦ by
    rw [inner_periodicTransportCLM_toL2]
    exact integral_inner_periodicGradL2_mul_freqTrunc b hb_diff hb_div S u
  rw [hzero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- **Divergence-free integration-by-parts skew-symmetry**: under the hypotheses of
`integral_inner_periodicGradL2_mul_eq_zero`, for all `u, v ∈ PeriodicSobolev d L 1`,
`∫ ⟪b, ∇u⟫ * v = - ∫ ⟪b, ∇v⟫ * u`. -/
theorem integral_inner_periodicGradL2_mul_eq_neg {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (hb_diff : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin d) ↦
      b (fun i ↦ ((x i / L : ℝ) : UnitAddCircle)))
    (hb_div : ∀ x : EuclideanSpace ℝ (Fin d),
      ∑ j : Fin d, (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
        b (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))) x (EuclideanSpace.basisFun (Fin d) ℝ j)) j = 0)
    (u v : PeriodicSobolev d L 1) :
    ∫ z, ⟪b z, periodicGradL2 d L u z⟫_ℝ * (PeriodicSobolev.toL2 v z) ∂(periodicBoxMeasure d L) =
      -∫ z, ⟪b z, periodicGradL2 d L v z⟫_ℝ *
        (PeriodicSobolev.toL2 u z) ∂(periodicBoxMeasure d L) := by
  have hb_cont : Continuous b := continuous_of_continuous_div_lift hL.out hb_diff.continuous
  let B := periodicTransportCLM (d := d) (L := L) b hb_cont
  have h0_uv : ⟪B (u + v), PeriodicSobolev.toL2 (u + v)⟫_ℝ = 0 := by
    rw [inner_periodicTransportCLM_toL2]
    exact integral_inner_periodicGradL2_mul_eq_zero b hb_diff hb_div (u + v)
  have h0_u : ⟪B u, PeriodicSobolev.toL2 u⟫_ℝ = 0 := by
    rw [inner_periodicTransportCLM_toL2]
    exact integral_inner_periodicGradL2_mul_eq_zero b hb_diff hb_div u
  have h0_v : ⟪B v, PeriodicSobolev.toL2 v⟫_ℝ = 0 := by
    rw [inner_periodicTransportCLM_toL2]
    exact integral_inner_periodicGradL2_mul_eq_zero b hb_diff hb_div v
  rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right, h0_u, h0_v] at h0_uv
  rw [← inner_periodicTransportCLM_toL2 b hb_cont u v,
    ← inner_periodicTransportCLM_toL2 b hb_cont v u]
  linarith

end TransportAndSkew

/-! ### 3. Divergence-Free vs. Non-Divergence-Free Sharpness Witness -/

section DivWitness

private theorem divFree_shear_witness (L : ℝ) :
    let k01 : Fin 2 → ℤ := fun i ↦ if i = 0 then 0 else 1
    let b₀ : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ (mFourier k01 z).re • EuclideanSpace.basisFun (Fin 2) ℝ 0
    (ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 2) ↦
        b₀ (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        ∑ j : Fin 2, (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          b₀ (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))) x
            (EuclideanSpace.basisFun (Fin 2) ℝ j)) j = 0) := by
  intro k01 b₀
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ b₀ (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))) =
        fun x ↦ Real.cos (2 * Real.pi / L * ∑ i : Fin 2, (k01 i : ℝ) * x i) •
          EuclideanSpace.basisFun (Fin 2) ℝ 0 from
      funext fun x ↦ by simp [b₀, (mFourier_div_L_re_im L k01 x).1]]
    exact (Real.contDiff_cos.comp (contDiff_const.mul (ContDiff.sum fun i _ ↦
      contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff))).smul contDiff_const
  · have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (mFourier k01 (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))).re •
          EuclideanSpace.basisFun (Fin 2) ℝ 0)
        ((-(mFourier k01 (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))).im •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
            (WithLp.toLp 2 fun i : Fin 2 ↦ 2 * Real.pi * (k01 i : ℝ) / L)).smulRight
          (EuclideanSpace.basisFun (Fin 2) ℝ 0)) x :=
      (hasFDerivAt_mFourier_div_re L k01 x).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 0)
    change ∑ j : Fin 2, (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (mFourier k01 (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))).re •
          EuclideanSpace.basisFun (Fin 2) ℝ 0) x
          (EuclideanSpace.basisFun (Fin 2) ℝ j)) j = 0
    rw [hf0.fderiv, Fin.sum_univ_two]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_basisFun_real]
    simp [k01, EuclideanSpace.basisFun_apply]

private theorem nonDivFree_skew_witness (L : ℝ) [hL : Fact (0 < L)]
    (u : PeriodicSobolev 2 L 1)
    (hc_even : ∀ k : Fin 2 → ℤ,
      (if k = (fun i ↦ if i = 0 then (1 : ℤ) else 0) ∨
          k = -(fun i ↦ if i = 0 then (1 : ℤ) else 0) then (1 : ℝ) else 0) =
        (if -k = (fun i ↦ if i = 0 then (1 : ℤ) else 0) ∨
            -k = -(fun i ↦ if i = 0 then (1 : ℤ) else 0) then 1 else 0))
    (hu_eq : ∀ k : Fin 2 → ℤ,
      torusCosCoeff u.val k =
          (if k = (fun i ↦ if i = 0 then (1 : ℤ) else 0) ∨
              k = -(fun i ↦ if i = 0 then (1 : ℤ) else 0) then (1 : ℝ) else 0) ∧
        torusSinCoeff u.val k = 0) :
    let k2 : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 0
    let b₁ : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ (mFourier k2 z).im • EuclideanSpace.basisFun (Fin 2) ℝ 0
    (ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 2) ↦
        b₁ (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))) ∧
      (∃ x : EuclideanSpace ℝ (Fin 2),
        ∑ j : Fin 2, (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          b₁ (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))) x
            (EuclideanSpace.basisFun (Fin 2) ℝ j)) j ≠ 0) ∧
      ∫ z, ⟪b₁ z, periodicGradL2 2 L u z⟫_ℝ * (PeriodicSobolev.toL2 u z)
        ∂(periodicBoxMeasure 2 L) ≠ 0 := by
  let k1 : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
  let c : (Fin 2 → ℤ) → ℝ := fun k ↦ if k = k1 ∨ k = -k1 then 1 else 0
  have hc_even' : ∀ k, c (-k) = c k := fun k ↦ (hc_even k).symm
  intro k2 b₁
  have hne : k1 ≠ -k1 := fun h ↦ by have h0 := congrFun h 0; simp [k1] at h0
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ b₁ (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))) =
        fun x ↦ Real.sin (2 * Real.pi / L * ∑ i : Fin 2, (k2 i : ℝ) * x i) •
          EuclideanSpace.basisFun (Fin 2) ℝ 0 from
      funext fun x ↦ by simp [b₁, (mFourier_div_L_re_im L k2 x).2]]
    exact (Real.contDiff_sin.comp (contDiff_const.mul (ContDiff.sum fun i _ ↦
      contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff))).smul contDiff_const
  · refine ⟨0, ?_⟩
    have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (mFourier k2 (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))).im •
          EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (((mFourier k2 (fun i ↦ (((0 : EuclideanSpace ℝ (Fin 2)) i / L : ℝ) : UnitAddCircle))).re •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
            (WithLp.toLp 2 fun i : Fin 2 ↦ 2 * Real.pi * (k2 i : ℝ) / L)).smulRight
          (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0 :=
      (hasFDerivAt_mFourier_div_im L k2 0).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 0)
    change ∑ j : Fin 2, (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (mFourier k2 (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))).im •
          EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 (EuclideanSpace.basisFun (Fin 2) ℝ j)) j ≠ 0
    rw [hf1.fderiv, Fin.sum_univ_two]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_basisFun_real]
    have hmz : (mFourier k2 (fun i ↦
        (((0 : EuclideanSpace ℝ (Fin 2)) i / L : ℝ) : UnitAddCircle))).re = 1 := by simp [mFourier]
    rw [hmz]
    simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.single_apply,
      ↓reduceIte, one_mul, mul_one, show (1 : Fin 2) ≠ 0 by decide, mul_zero, add_zero, k2,
      Int.cast_ofNat]
    exact div_ne_zero (by positivity) hL.out.ne'
  · let T : Finset (Fin 2 → ℤ) := {k1, -k1}
    have hT : ∀ k, -k ∈ T ↔ k ∈ T := fun k ↦ by
      simpa [T, Finset.mem_union, Finset.mem_singleton] using mem_symmClosure_iff_div {k1} k
    let uPoly : UnitAddTorus (Fin 2) → ℝ := fun z ↦ 2 * (mFourier k1 z).re
    let gPoly0 : UnitAddTorus (Fin 2) → ℝ := fun z ↦ -(4 * Real.pi / L) * (mFourier k1 z).im
    have hu_ae : (PeriodicSobolev.toL2 u : UnitAddTorus (Fin 2) → ℝ) =ᵐ[
        periodicBoxMeasure 2 L] uPoly := by
      rw [show uPoly = realTrigSum T c (fun _ ↦ 0) from funext fun z ↦ by
        simp only [realTrigSum, T, Finset.sum_pair hne, c, true_or, or_true, ↓reduceIte, one_mul,
          zero_mul, sub_zero, mFourier_neg, conj_re, uPoly]; ring]
      exact lp_ae_eq_realTrigSum hL.out T hT c (fun _ ↦ 0) hc_even' (fun _ ↦ by simp) _
        (fun k ↦ by
          rw [PeriodicSobolev.toL2_apply, (hu_eq k).1]
          by_cases hk : k ∈ T
          · simp [hk, c, k1]
          · simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [hk, T, c, k1])
        (fun k ↦ by rw [PeriodicSobolev.toL2_apply, (hu_eq k).2]; simp)
    let sD0 : (Fin 2 → ℤ) → ℝ := fun k ↦ 2 * Real.pi * (k 0 : ℝ) / L * c k
    have hg0_ae : (periodicPartialDerivL2 2 L 0 u : UnitAddTorus (Fin 2) → ℝ) =ᵐ[
        periodicBoxMeasure 2 L] gPoly0 := by
      rw [show gPoly0 = realTrigSum T (fun _ ↦ 0) sD0 from funext fun z ↦ by
        simp only [realTrigSum, T, Finset.sum_pair hne, zero_mul, zero_sub, sD0, c, true_or,
          or_true, ↓reduceIte, k1, Pi.neg_apply, Int.cast_neg, Int.cast_one, mul_one, mul_neg,
          mFourier_neg, conj_im, neg_neg, gPoly0]; ring]
      exact lp_ae_eq_realTrigSum hL.out T hT (fun _ ↦ 0) sD0 (fun _ ↦ rfl)
        (fun r ↦ by simp only [sD0, Pi.neg_apply, Int.cast_neg, hc_even']; ring) _
        (fun k ↦ by rw [torusCosCoeff_periodicPartialDerivL2, (hu_eq k).2]; simp)
        (fun k ↦ by
          rw [torusSinCoeff_periodicPartialDerivL2, (hu_eq k).1]
          by_cases hk : k ∈ T
          · simp [hk, sD0, c, k1]
          · simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [hk, T, k1, sD0])
    have hprod_ae : (fun z ↦ ⟪b₁ z, periodicGradL2 2 L u z⟫_ℝ * (PeriodicSobolev.toL2 u z)) =ᵐ[
        periodicBoxMeasure 2 L] fun z ↦ -(4 * Real.pi / L) * ((mFourier k2 z).im ^ 2) := by
      filter_upwards [periodicGradL2_apply_ae u, hg0_ae, hu_ae] with z hgrad hg0 hu
      have hb1_inner : ⟪b₁ z, periodicGradL2 2 L u z⟫_ℝ = (mFourier k2 z).im * gPoly0 z := by
        rw [show b₁ z = (mFourier k2 z).im • EuclideanSpace.basisFun (Fin 2) ℝ 0 from rfl,
          real_inner_smul_left, EuclideanSpace.basisFun_inner, hgrad 0, hg0]
      have hk2_eq : k2 = k1 + k1 := by ext i; fin_cases i <;> simp [k2, k1]
      have him2 : (mFourier k2 z).im = 2 * (mFourier k1 z).re * (mFourier k1 z).im := by
        rw [hk2_eq, mFourier_add, Complex.mul_im]; ring
      rw [hb1_inner, hu]
      change (mFourier k2 z).im * (-(4 * Real.pi / L) * (mFourier k1 z).im) *
          (2 * (mFourier k1 z).re) = -(4 * Real.pi / L) * (mFourier k2 z).im ^ 2
      rw [him2]; ring
    rw [integral_congr_ae hprod_ae, integral_periodicBoxMeasure_real hL.out.le, integral_const_mul]
    have hpos_int : 0 < ∫ z : UnitAddTorus (Fin 2), (mFourier k2 z).im ^ 2 := by
      let z0 : UnitAddTorus (Fin 2) := fun i ↦ if i = 0 then ((1 / 8 : ℝ) : UnitAddCircle) else 0
      have hz0 : (mFourier k2 z0).im ^ 2 ≠ 0 := by
        have hm : mFourier k2 z0 = Complex.I := by
          simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, z0, k2, ↓reduceIte,
            show (1 : Fin 2) ≠ 0 by decide, AddCircle.fourier_zero, mul_one,
                AddCircle.fourier_coe_apply]
          have harg : (2 * ↑Real.pi * I * ↑(2 : ℤ) * ↑(1 / 8 : ℝ) / ↑(1 : ℝ)) =
              ↑Real.pi / 2 * I := by push_cast; ring
          rw [harg, Complex.exp_pi_div_two_mul_I]
        rw [hm, Complex.I_im, one_pow]; exact one_ne_zero
      exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (by fun_prop)
        (.of_compactSpace _) (fun _ ↦ sq_nonneg _) (x := z0) hz0
    exact (mul_neg_of_pos_of_neg (pow_pos hL.out 2)
      (mul_neg_of_neg_of_pos (neg_lt_zero.2 (div_pos (by positivity) hL.out)) hpos_int)).ne

/-- Sharpness witness for divergence-free skew-symmetry in 2D: for every period `L > 0`,
there exist a nonzero `u ∈ PeriodicSobolev 2 L 1`, a non-constant divergence-free $C^1$ periodic
vector field `b₀` satisfying `∫ ⟪b₀, ∇u⟫ * u = 0`, and a non-divergence-free $C^1$ periodic
vector field `b₁` satisfying `∫ ⟪b₁, ∇u⟫ * u ≠ 0`. -/
theorem exists_divFree_and_nonDivFree_skew_witness (L : ℝ) [hL : Fact (0 < L)] :
    ∃ (u : PeriodicSobolev 2 L 1)
      (b₀ b₁ : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      u ≠ 0 ∧
      (ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 2) ↦
        b₀ (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        ∑ j : Fin 2, (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          b₀ (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))) x
            (EuclideanSpace.basisFun (Fin 2) ℝ j)) j = 0) ∧
      (∫ z, ⟪b₀ z, periodicGradL2 2 L u z⟫_ℝ * (PeriodicSobolev.toL2 u z)
        ∂(periodicBoxMeasure 2 L) = 0) ∧
      (ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 2) ↦
        b₁ (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))) ∧
      (∃ x : EuclideanSpace ℝ (Fin 2),
        ∑ j : Fin 2, (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          b₁ (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))) x
            (EuclideanSpace.basisFun (Fin 2) ℝ j)) j ≠ 0) ∧
      ∫ z, ⟪b₁ z, periodicGradL2 2 L u z⟫_ℝ * (PeriodicSobolev.toL2 u z)
        ∂(periodicBoxMeasure 2 L) ≠ 0 := by
  let k1 : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
  let k01 : Fin 2 → ℤ := fun i ↦ if i = 0 then 0 else 1
  let c : (Fin 2 → ℤ) → ℝ := fun k ↦ if k = k1 ∨ k = -k1 then 1 else 0
  have hc_even : ∀ k, c (-k) = c k := fun k ↦ by
    by_cases h1 : k = k1
    · subst h1; simp [c]
    · by_cases h2 : k = -k1
      · subst h2; simp [c]
      · simp [c, h1, h2, show -k ≠ k1 from fun h ↦ h2 (by rw [← h, neg_neg]),
          show -k ≠ -k1 from fun h ↦ h1 (neg_inj.1 h)]
  let u : PeriodicSobolev 2 L 1 := PeriodicSobolev.ofRealFourierCoeffs c (fun _ ↦ 0)
    hc_even (fun _ ↦ by simp) (summable_of_ne_finset_zero (s := {k1, -k1}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [c, hk.1, hk.2])
  have hu_eq : ∀ k, torusCosCoeff u.val k = c k ∧ torusSinCoeff u.val k = 0 := fun k ↦ by
    refine ⟨?_, ?_⟩
    · change torusCosCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k = _
      exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k
    · change torusSinCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k = _
      exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hc0 := congrArg (fun w : PeriodicSobolev 2 L 1 ↦ torusCosCoeff w.val k1) h0
    rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out, (hu_eq k1).1] at hc0
    simp [c] at hc0
  let b₀ : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ (mFourier k01 z).re • EuclideanSpace.basisFun (Fin 2) ℝ 0
  obtain ⟨hb0_diff, hb0_div⟩ := divFree_shear_witness L
  obtain ⟨hb1_diff, hb1_div, hb1_int⟩ :=
    nonDivFree_skew_witness L u (fun k ↦ (hc_even k).symm) hu_eq
  exact ⟨u, b₀, _, hu_ne, hb0_diff, hb0_div,
    integral_inner_periodicGradL2_mul_eq_zero b₀ hb0_diff hb0_div u,
    hb1_diff, hb1_div, hb1_int⟩

end DivWitness

end UnitAddTorus
