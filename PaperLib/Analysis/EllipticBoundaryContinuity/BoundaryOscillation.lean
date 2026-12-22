module

public import PaperLib.Analysis.EllipticBoundaryContinuity.ExteriorDensity
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Truncation

import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.DirichletBall
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.LowerOrder
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.SignChangingMass
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.SmallLowerOrder
import TauCeti.Analysis.PDE.Regularity.Oscillation
import TauCeti.Analysis.SpecificLimits.DecayIteration
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.EssSup.Iic
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Zero-Extension Subsolutions and De Giorgi Boundary Oscillation Decay

Zero-extension weak subsolutions and boundary De Giorgi--Stampacchia oscillation decay for
nonsymmetric second-order divergence-form uniformly elliptic equations. Extending `(H - k₀)⁺ ∈
W_0^{1,2}(Ω, μ)` (`k₀ ≥ 0`) by zero across `∂Ω` and extending `a` outside `Ω ∩ B` by `λ • 1` yields
a global weak subsolution on `B`, forcing geometric contraction and power-law boundary decay under
exterior ball measure density.

## Main declarations

* `TauCeti.PDE.extendEllipticMatrix`, `TauCeti.PDE.UniformlyEllipticOn.extendEllipticMatrix_univ`,
  `MeasureTheory.AEStronglyMeasurable.extendEllipticMatrix`,
  `TauCeti.PDE.exists_extendEllipticMatrix_uniformlyEllipticOn_univ`.
* `TauCeti.PDE.energyFormH1_extendByZeroL_posPartAbove_nonpos`: zero-extending `(H - k₀)⁺`
  (`k₀ ≥ 0`) of a weak subsolution on `Ω ∩ B` yields a global weak subsolution on `B`.
* `TauCeti.PDE.exists_ae_abs_value_le_one_sub_mul_of_ball_diff`,
  `TauCeti.PDE.exists_ae_abs_value_le_mul_div_rpow_of_ball_diff`,
  `TauCeti.PDE.exists_ae_abs_value_le_mul_div_rpow_of_hasExteriorMeasureDensityAt`: homogeneous
  De Giorgi boundary contraction and power-law decay.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Metric Module Set TopologicalSpace
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

section CoefficientExtension

variable {ι : Type*} [DecidableEq ι]

/-- Principal-identity extension of a matrix coefficient field `a` outside a set `S`, agreeing with
`a` on `S` and equal to `lam • 1` on `Sᶜ`. -/
noncomputable def extendEllipticMatrix {X : Type*} (S : Set X) (lam : ℝ)
    (a : X → Matrix ι ι ℝ) (x : X) : Matrix ι ι ℝ := by
  classical exact if x ∈ S then a x else lam • 1

/-- Pointwise unfolding equation for `TauCeti.PDE.extendEllipticMatrix`. -/
theorem extendEllipticMatrix_def {X : Type*} (S : Set X) (lam : ℝ) (a : X → Matrix ι ι ℝ) (x : X) :
    extendEllipticMatrix S lam a x =
      @ite _ (x ∈ S) (Classical.propDecidable _) (a x) (lam • 1) := by
  rfl

/-- On `S`, the isotropic extension `TauCeti.PDE.extendEllipticMatrix S lam a` agrees with `a`. -/
@[simp, grind =]
theorem extendEllipticMatrix_of_mem {X : Type*} {S : Set X} {lam : ℝ} {a : X → Matrix ι ι ℝ}
    {x : X} (hx : x ∈ S) : extendEllipticMatrix S lam a x = a x := by
  classical rw [extendEllipticMatrix_def]; exact ite_eq_left_iff.2 fun h ↦ (h hx).elim

/-- Outside `S`, the isotropic extension `TauCeti.PDE.extendEllipticMatrix S lam a` equals
`lam • 1`. -/
@[simp, grind =]
theorem extendEllipticMatrix_of_notMem {X : Type*} {S : Set X} {lam : ℝ} {a : X → Matrix ι ι ℝ}
    {x : X} (hx : x ∉ S) : extendEllipticMatrix S lam a x = lam • 1 := by
  classical rw [extendEllipticMatrix_def]; exact ite_eq_right_iff.2 fun h ↦ (hx h).elim

/-- The `lam`-isotropic extension `extendEllipticMatrix S lam a` agrees with `a` on `S`. -/
theorem eqOn_extendEllipticMatrix {X : Type*} (S : Set X) (lam : ℝ) (a : X → Matrix ι ι ℝ) :
    EqOn (extendEllipticMatrix S lam a) a S := fun _ hx ↦ extendEllipticMatrix_of_mem hx

/-- Extending an `S`-restricted a.e. strongly measurable matrix field by `lam • 1` across a
measurable set `S` yields an a.e. strongly measurable field on the whole space. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.extendEllipticMatrix {X : Type*}
    [MeasurableSpace X] {ν : Measure X} {S : Set X} {lam : ℝ} {a : X → Matrix ι ι ℝ}
    (hS : MeasurableSet S) (ha : AEStronglyMeasurable a (ν.restrict S)) :
    AEStronglyMeasurable (TauCeti.PDE.extendEllipticMatrix S lam a) ν := by
  classical
  have hpeq : TauCeti.PDE.extendEllipticMatrix S lam a = S.piecewise a (fun _ ↦ lam • 1) := by
    ext x i j; by_cases hx : x ∈ S <;> simp [hx, Set.piecewise]
  exact hpeq ▸ ha.piecewise hS.nullMeasurableSet aestronglyMeasurable_const

variable [Fintype ι]

/-- Extending a uniformly `(lam, Lam)`-elliptic coefficient field on `S` by `lam • 1` outside `S`
produces a uniformly `(lam, Lam)`-elliptic field on the whole space with the same constants. -/
theorem UniformlyEllipticOn.extendEllipticMatrix_univ {X : Type*} {S : Set X}
    {a : X → Matrix ι ι ℝ} {lam Lam : ℝ} (h : UniformlyEllipticOn S a lam Lam) :
    UniformlyEllipticOn Set.univ (extendEllipticMatrix S lam a) lam Lam := by
  have h1 := uniformlyEllipticOn_const_smul_one (n := ι) (Set.univ : Set X) h.pos le_rfl h.le
  refine UniformlyEllipticOn.of_bounds h.pos h.le (fun {x} _ ξ ↦ ?_) (fun {x} _ η ξ ↦ ?_)
  · by_cases hx : x ∈ S
    · rw [extendEllipticMatrix_of_mem hx]; exact h.lower_bound hx ξ
    · rw [extendEllipticMatrix_of_notMem hx]; exact h1.lower_bound (mem_univ x) ξ
  · by_cases hx : x ∈ S
    · rw [extendEllipticMatrix_of_mem hx]; exact h.upper_bound hx η ξ
    · rw [extendEllipticMatrix_of_notMem hx]; exact h1.upper_bound (mem_univ x) η ξ

/-- Non-vacuity witness: extending `(2 : ℝ) • 1` outside the open unit ball in `ℝ²` by `1` yields a
globally `(1, 2)`-elliptic matrix field that is non-constant across `∂B₁(0)`. -/
theorem exists_extendEllipticMatrix_uniformlyEllipticOn_univ :
    ∃ a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ,
      let S := ball (0 : EuclideanSpace ℝ (Fin 2)) 1
      UniformlyEllipticOn Set.univ (extendEllipticMatrix S 1 a) 1 2 ∧
        extendEllipticMatrix S 1 a 0 ≠ extendEllipticMatrix S 1 a (EuclideanSpace.single 0 2) := by
  refine ⟨fun _ ↦ (2 : ℝ) • 1,
    (uniformlyEllipticOn_const_smul_one _ zero_lt_one one_le_two le_rfl).extendEllipticMatrix_univ,
    fun heq ↦ ?_⟩
  rw [extendEllipticMatrix_of_mem (mem_ball_self zero_lt_one),
    extendEllipticMatrix_of_notMem (by simp)] at heq
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
  norm_num at h00

end CoefficientExtension

section SmoothCutoffAndComp

private noncomputable def smoothCutoff (m : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (((m : ℝ) + 1) * t)

private theorem contDiff_smoothCutoff (m : ℕ) : ContDiff ℝ 1 (smoothCutoff m) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

private theorem smoothCutoff_zero (m : ℕ) : smoothCutoff m 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by simp)

private theorem smoothCutoff_nonneg (m : ℕ) (t : ℝ) : 0 ≤ smoothCutoff m t :=
  Real.smoothTransition.nonneg _

private theorem smoothCutoff_le_one (m : ℕ) (t : ℝ) : smoothCutoff m t ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem deriv_smoothCutoff_nonneg (m : ℕ) (t : ℝ) : 0 ≤ deriv (smoothCutoff m) t :=
  Monotone.deriv_nonneg fun _ _ hxy ↦
    Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left hxy (by positivity))

private theorem exists_nnnorm_deriv_smoothCutoff_le (m : ℕ) :
    ∃ K : ℝ≥0, ∀ t, ‖deriv (smoothCutoff m) t‖₊ ≤ K := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (contDiff_one_iff_deriv.mp (contDiff_smoothCutoff m)).2.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨by norm_num, by norm_num⟩)
  refine ⟨C.toNNReal, fun t ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC0]
  rcases lt_or_ge t (-1) with ht | ht
  · have hev : smoothCutoff m =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := Filter.mem_of_superset
      (Iio_mem_nhds (by linarith : t < 0)) fun _ (hs : _ < 0) ↦ Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs.le)
    rw [hev.deriv_eq, deriv_const, norm_zero]; exact hC0
  rcases le_or_gt t 2 with ht' | ht'
  · exact hC t ⟨ht, ht'⟩
  · have hev : smoothCutoff m =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := Filter.mem_of_superset
      (Ioi_mem_nhds (by linarith : (1 : ℝ) < t)) fun s (hs : 1 < s) ↦
        Real.smoothTransition.one_of_one_le (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    rw [hev.deriv_eq, deriv_const, norm_zero]; exact hC0

private theorem tendsto_smoothCutoff {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ ↦ smoothCutoff m t) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt t⁻¹
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun m hm ↦ ?_)
  have hNt : 1 < t * (N : ℝ) := by simpa [mul_inv_cancel₀ ht.ne'] using mul_lt_mul_of_pos_left hN ht
  exact (Real.smoothTransition.one_of_one_le (by nlinarith [Nat.cast_le (α := ℝ).mpr hm])).symm

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

private def compJet (F : ℝ → ℝ) (z : Sobolev1Jet (EuclideanSpace ℝ ι)) :
    Sobolev1Jet (EuclideanSpace ℝ ι) := WithLp.toLp 2 (F z.fst, deriv F z.fst • z.snd)

private theorem norm_compJet_le {F : ℝ → ℝ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) (z : Sobolev1Jet (EuclideanSpace ℝ ι)) :
    ‖compJet F z‖ ≤ (M : ℝ) * ‖z‖ := by
  have hval : ‖F z.fst‖ ≤ (M : ℝ) * ‖z.fst‖ := by
    simpa [hF0, dist_zero_right] using
      (lipschitzWith_of_nnNorm_deriv_le (hF.differentiable one_ne_zero) hM).dist_le_mul z.fst 0
  have hdrv : ‖deriv F z.fst • z.snd‖ ≤ (M : ℝ) * ‖z.snd‖ := norm_smul (deriv F z.fst) z.snd ▸
    mul_le_mul_of_nonneg_right (by simpa [← NNReal.coe_le_coe] using hM z.fst) (norm_nonneg _)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [compJet, WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hval 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hdrv 2
  rw [mul_pow] at h1 h2; linarith

private theorem contDiffComp_coe_ae {F : ℝ → ℝ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) (u : W1p mu Omega 2) :
    ⇑(W1p.contDiffComp (by norm_num) hF hM hF0 u : Sobolev1JetLp mu Omega 2) =ᵐ[mu.restrict Omega]
      fun x ↦ compJet F ((u : Sobolev1JetLp mu Omega 2) x) := by
  filter_upwards [W1p.value_apply_ae (W1p.contDiffComp (by norm_num) hF hM hF0 u),
    W1p.gradient_apply_ae (W1p.contDiffComp (by norm_num) hF hM hF0 u), W1p.value_apply_ae u,
    W1p.gradient_apply_ae u, W1p.value_contDiffComp_ae (by norm_num) hF hM hF0 u,
    W1p.gradient_contDiffComp_ae (by norm_num) hF hM hF0 u] with x hv hg huv hug hvc hgc
  exact WithLp.ofLp_injective 2 (Prod.ext (by simp [compJet, ← hv, hvc, huv])
    (by simp [compJet, ← hg, hgc, huv, hug]))

private theorem contDiffComp_mem_w1p0Submodule {F : ℝ → ℝ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) {u : W1p mu Omega 2}
    (hu : u ∈ w1p0Submodule mu Omega 2) :
    W1p.contDiffComp (by norm_num) hF hM hF0 u ∈ w1p0Submodule mu Omega 2 := by
  have hp : (2 : ENNReal) ≠ ∞ := by norm_num
  have hcj : Continuous (compJet (ι := ι) F) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.continuous.comp
      ((hF.continuous.comp (WithLp.continuous_fst 2 ℝ _)).prodMk
        (((contDiff_one_iff_deriv.mp hF).2.comp (WithLp.continuous_fst 2 ℝ _)).smul
          (WithLp.continuous_snd 2 ℝ _)))
  have hcont : Continuous (W1p.contDiffComp (mu := mu) (Omega := Omega) hp hF hM hF0) := by
    rw [continuous_iff_seqContinuous]; intro a v ha
    refine tendsto_subtype_rng.mpr (tendsto_of_subseq_tendsto fun ns hns ↦ ?_)
    have hsrc := (tendsto_subtype_rng.mp ha).comp hns
    obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hsrc).exists_seq_tendsto_ae
    let f : ℕ → Sobolev1JetLp mu Omega 2 := fun n ↦ a (ns (ms n))
    let g : ℕ → Sobolev1JetLp mu Omega 2 := fun n ↦ W1p.contDiffComp hp hF hM hF0 (a (ns (ms n)))
    have hMf := ((continuous_const_smul (M : ℝ)).tendsto _).comp (hsrc.comp hms.tendsto_atTop)
    have hvitali := (tendstoInMeasure_iff_tendsto_Lp (Fact.out : 1 ≤ (2 : ENNReal)) hp
      (fun n ↦ Lp.memLp ((M : ℝ) • f n))
      (Lp.memLp ((M : ℝ) • (v : Sobolev1JetLp mu Omega 2)))).mpr
        ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hMf)
    have hnorm (n : ℕ) : ∀ᵐ x ∂mu.restrict Omega, ‖g n x‖ₑ ≤ ‖((M : ℝ) • f n) x‖ₑ := by
      filter_upwards [contDiffComp_coe_ae hF hM hF0 (a (ns (ms n))),
        Lp.coeFn_smul (M : ℝ) (f n)] with x hx hsm
      simp only [g, f, ← ofReal_norm] at hx hsm ⊢
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hx, hsm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg M.coe_nonneg]
      exact norm_compJet_le hF hM hF0 _
    refine ⟨ms, (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr <|
      tendsto_Lp_of_tendsto_ae (Fact.out : 1 ≤ (2 : ENNReal)) hp
        (fun n ↦ (Lp.memLp (g n)).aestronglyMeasurable)
        (Lp.memLp (W1p.contDiffComp hp hF hM hF0 v : Sobolev1JetLp mu Omega 2))
        (hvitali.2.1.ae_mono (fun n ↦ (Lp.memLp (g n)).aestronglyMeasurable) hnorm)
        (hvitali.2.2.ae_mono (fun n ↦ (Lp.memLp (g n)).aestronglyMeasurable) hnorm) ?_⟩
    filter_upwards [hae, ae_all_iff.mpr (fun n ↦ contDiffComp_coe_ae hF hM hF0 (a (ns (ms n)))),
      contDiffComp_coe_ae hF hM hF0 v] with x hx hg hv'
    exact hv' ▸ ((hcj.tendsto _).comp hx).congr' (Eventually.of_forall fun n ↦ (hg n).symm)
  refine w1p0Submodule_subset_of_isClosed ((w1p0Submodule mu Omega 2).isClosed.preimage hcont)
    (fun phi ↦ ?_) hu
  refine W1p.mem_w1p0Submodule_of_isCompact hp phi.hasCompactSupport phi.tsupport_subset ?_
  filter_upwards [W1p.value_contDiffComp_ae hp hF hM hF0 (W1p.ofTestFunctionₗ mu Omega 2 phi),
    testFunctionLp_apply_ae (mu := mu) 2 phi] with x hx hphi hxK
  rw [hx, W1p.value_ofTestFunctionₗ, hphi, image_eq_zero_of_notMem_tsupport hxK, hF0]

end SmoothCutoffAndComp

section ZeroExtensionSubsolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

omit [mu.IsAddHaarMeasure] in
private theorem memLp_energyIntegrand_principal {U : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (U : Set _) a lam Lam) (ha : AEStronglyMeasurable a (mu.restrict U)) :
    MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x))
      ⊤ (mu.restrict U) :=
  memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) h.upper_nonneg ha
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hxU eta xi ↦ h.upper_bound hxU eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

omit [DecidableEq ι] in
private theorem restrictL_smul_mem_w1p0Submodule_inf {Omega B : Opens (EuclideanSpace ℝ ι)}
    (Ψ : 𝓓(B, ℝ)) {M : ℝ} (hM : 0 ≤ M) (hΨM : ∀ x ∈ Omega, |(Ψ : _ → ℝ) x| ≤ M)
    (hgradM : ∀ x ∈ Omega, ‖∇ (Ψ : _ → ℝ) x‖ ≤ M) {u : W1p mu Omega 2}
    (hu : u ∈ w1p0Submodule mu Omega 2) :
    W1p.restrictL (inf_le_left : Omega ⊓ B ≤ Omega)
      (W1p.contDiffSMul Ψ Ψ.contDiff hM hΨM hgradM u) ∈ w1p0Submodule mu (Omega ⊓ B) 2 := by
  let L := (W1p.restrictL (inf_le_left : Omega ⊓ B ≤ Omega)).comp
    (W1p.contDiffSMulL (mu := mu) (p := (2 : ℝ≥0∞)) Ψ Ψ.contDiff hM hΨM hgradM)
  suffices hL : ∀ phi : 𝓓(Omega, ℝ), L (W1p.ofTestFunctionₗ mu Omega 2 phi) ∈
      w1p0Submodule mu (Omega ⊓ B) 2 by
    simpa only [L, Set.mem_preimage, SetLike.mem_coe, ContinuousLinearMap.comp_apply,
      W1p.contDiffSMulL_apply] using w1p0Submodule_subset_of_isClosed
      ((w1p0Submodule mu (Omega ⊓ B) 2).isClosed.preimage L.continuous) hL hu
  intro phi
  let PhiO : 𝓓(Omega, ℝ) := ⟨(Ψ : _ → ℝ) * phi, Ψ.contDiff.mul phi.contDiff,
    phi.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans phi.tsupport_subset⟩
  let PhiI : 𝓓(Omega ⊓ B, ℝ) := ⟨(Ψ : _ → ℝ) * phi, Ψ.contDiff.mul phi.contDiff,
    phi.hasCompactSupport.mul_left, subset_inter
      (tsupport_mul_subset_right.trans phi.tsupport_subset)
      (tsupport_mul_subset_left.trans Ψ.tsupport_subset)⟩
  have hres : W1p.restrictL (inf_le_left : Omega ⊓ B ≤ Omega)
      (W1p.ofTestFunctionₗ mu Omega 2 PhiO) = W1p.ofTestFunctionₗ mu (Omega ⊓ B) 2 PhiI :=
    W1p.ext_value <| Lp.ext <| (W1p.value_restrictL_ofTestFunctionₗ_ae inf_le_left PhiO).trans
      (W1p.value_ofTestFunctionₗ_ae PhiI).symm
  simp only [L, ContinuousLinearMap.comp_apply, W1p.contDiffSMulL_apply,
    W1p.contDiffSMul_ofTestFunctionₗ Ψ.contDiff hM hΨM hgradM phi PhiO TestFunction.coe_mk, hres,
    W1p.ofTestFunctionₗ_mem_w1p0Submodule]

omit [DecidableEq ι] in
private theorem exists_nonneg_testFunction_tendsto {B : Opens (EuclideanSpace ℝ ι)}
    {u : W1p mu B 2} {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ B)
    (hu_nn : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value u x)
    (hu_sp : ∀ᵐ x ∂mu.restrict B, x ∉ K → W1p.value u x = 0) :
    ∃ Ψ : ℕ → 𝓓(B, ℝ), (∀ k x, 0 ≤ Ψ k x) ∧
      Tendsto (fun k ↦ W1p.ofTestFunctionₗ mu B 2 (Ψ k)) atTop (𝓝 u) := by
  let nu := mu.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set _)
  have : nu.IsAddHaarMeasure := by
    dsimp only [nu]; rw [Opens.coe_top, Measure.restrict_univ]; infer_instance
  have hp : (2 : ENNReal) ≠ ∞ := by norm_num
  have hu0 : u ∈ w1p0Submodule mu B 2 := W1p.mem_w1p0Submodule_of_isCompact hp hK hKB hu_sp
  let U : W1p mu ⊤ 2 := (W1p0.extendByZeroL (le_top : B ≤ ⊤) ⟨u, hu0⟩ : W1p mu ⊤ 2)
  have hBm := B.isOpen.measurableSet
  have hU_val : ⇑(W1p.value U) =ᵐ[nu] (B : Set _).indicator (W1p.value u : _ → ℝ) :=
    W1p0.value_extendByZeroL (le_top : B ≤ ⊤) ⟨u, hu0⟩ ▸
      coeFn_extendByZeroLpₗᵢ ℝ hBm.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : B ≤ ⊤)) (W1p.value u)
  let fn : EuclideanSpace ℝ ι → ℝ := fun z ↦ max (K.indicator (W1p.value U) z) 0
  have hfn_sp : ∀ z ∉ K, fn z = 0 := fun z hz ↦ by simp [fn, indicator_of_notMem hz]
  have hfn_ae : fn =ᵐ[nu] W1p.value U := by
    filter_upwards [hU_val, ae_restrict_of_ae ((ae_restrict_iff' hBm).1 hu_nn),
      ae_restrict_of_ae ((ae_restrict_iff' hBm).1 hu_sp)] with z hz hnn hsp
    by_cases hzB : z ∈ (B : Set _) <;> by_cases hzK : z ∈ K
    · simp [fn, hz, indicator_of_mem hzK, indicator_of_mem hzB, max_eq_left (hnn hzB)]
    · simp [fn, hz, indicator_of_notMem hzK, indicator_of_mem hzB, hsp hzB hzK]
    · exact False.elim (hzB (hKB hzK))
    · simp [fn, hz, indicator_of_notMem hzB, indicator_of_notMem hzK]
  have hfn_mem : MemLp fn 2 nu := (Lp.memLp (W1p.value U)).ae_eq hfn_ae.symm
  have hfn_toLp : hfn_mem.toLp fn = W1p.value U := Lp.ext (hfn_mem.coeFn_toLp.trans hfn_ae)
  obtain ⟨δ, hδ_pos, hδB⟩ := hK.exists_cthickening_subset_open B.isOpen hKB
  let r : ℕ → ℝ := fun k ↦ min δ (1 / ((k : ℝ) + 1))
  have hr_pos : ∀ k, 0 < r k := fun k ↦ lt_min hδ_pos (by positivity)
  have hr_lim : Tendsto r atTop (𝓝 0) := squeeze_zero (fun k ↦ (hr_pos k).le)
    (fun _ ↦ min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  let phi : ℕ → ContDiffBump (0 : EuclideanSpace ℝ ι) := fun k ↦
    ⟨r k / 2, r k, half_pos (hr_pos k), half_lt_self (hr_pos k)⟩
  let conv : ℕ → _ → ℝ := fun k ↦ (phi k).normed nu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, nu] fn
  have hts (k : ℕ) : tsupport (conv k) ⊆ B := by
    refine (closure_minimal (fun x hx ↦ ?_) isClosed_cthickening).trans hδB
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp
      ((support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := nu)) hx)
    rw [(phi k).support_normed_eq, mem_ball_zero_iff] at hy
    refine mem_cthickening_of_dist_le (y + z) z δ K (by_contra fun hzK ↦ hz (hfn_sp z hzK)) ?_
    rw [dist_eq_norm, add_sub_cancel_right]; exact hy.le.trans (min_le_left _ _)
  let Ψ : ℕ → 𝓓(B, ℝ) := fun k ↦ ⟨conv k,
    (phi k).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (phi k).contDiff_normed (hfn_mem.locallyIntegrable Fact.out),
    (phi k).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (HasCompactSupport.intro hK hfn_sp), hts k⟩
  have hΨ_eq (k : ℕ) : W1p.restrictL (le_top : B ≤ ⊤) (W1p.normedBumpL hp (phi k) U) =
      W1p.ofTestFunctionₗ mu B 2 (Ψ k) := W1p.ext_value <| Lp.ext <| by
    have hbr : ⇑(W1p.value (W1p.normedBumpL hp (phi k) U)) =ᵐ[nu] conv k :=
      W1p.value_normedBumpL hp (phi k) U ▸ hfn_toLp ▸
        normedBumpLp_ae_eq_convolution hp (phi k) hfn_mem
    exact (((W1p.value_restrictL_ae (le_top : B ≤ ⊤) _).trans (hbr.filter_mono (ae_mono
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (le_top : B ≤ ⊤)) le_rfl)))).trans
      (W1p.value_ofTestFunctionₗ_ae (p := 2) (Ψ k)).symm)
  refine ⟨Ψ, fun k _ ↦ integral_nonneg fun t ↦ mul_nonneg ((phi k).nonneg_normed t)
    (le_max_right _ _), ?_⟩
  have hlim_B := ((W1p.restrictL (le_top : B ≤ ⊤)).continuous.tendsto U).comp
    (W1p.tendsto_normedBumpL (phi := phi) hp hr_lim U)
  rw [Function.comp_def] at hlim_B
  exact (by simpa only [U, W1p0.restrictL_extendByZeroL (le_top : B ≤ ⊤) ⟨u, hu0⟩] using hlim_B :
    Tendsto _ atTop (𝓝 u)).congr hΨ_eq

private theorem energyFormH1_extendByZeroL_ofTestFunctionₗ_eq_setIntegral
    {Omega B : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam : ℝ}
    {w₀ : W1p mu Omega 2} (hw₀ : w₀ ∈ w1p0Submodule mu Omega 2) (Ψ : 𝓓(B, ℝ)) :
    energyFormH1 (extendEllipticMatrix ((Omega ⊓ B : Opens _) : Set _) lam a) 0 0
      (W1p.restrictL (le_top : B ≤ ⊤)
        (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) ⟨w₀, hw₀⟩ : W1p mu ⊤ 2))
      (W1p.ofTestFunctionₗ mu B 2 Ψ) =
      ∫ x in (Omega ⊓ B : Opens _),
        matrixBilinearForm (a x) (∇ (Ψ : _ → ℝ) x) (W1p.gradient w₀ x) ∂mu := by
  have hOm := Omega.isOpen.measurableSet
  rw [energyFormH1_zero_zero_eq_setIntegral]
  have hext : ⇑(W1p.gradient (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) ⟨w₀, hw₀⟩ : W1p mu ⊤ 2))
      =ᵐ[mu.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set _)]
      (Omega : Set _).indicator (W1p.gradient w₀ : _ → _) :=
    W1p0.gradient_extendByZeroL (le_top : Omega ≤ ⊤) ⟨w₀, hw₀⟩ ▸
      coeFn_extendByZeroLpₗᵢ ℝ hOm.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : Omega ≤ ⊤)) _
  have hind : ∫ x in B, matrixBilinearForm (extendEllipticMatrix ((Omega ⊓ B : Opens _) : Set _)
        lam a x) (W1p.gradient (W1p.ofTestFunctionₗ mu B 2 Ψ) x)
        (W1p.gradient (W1p.restrictL (le_top : B ≤ ⊤)
          (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) ⟨w₀, hw₀⟩ : W1p mu ⊤ 2)) x) ∂mu =
      ∫ x in B, (Omega : Set _).indicator (fun x ↦ matrixBilinearForm (a x)
        (∇ (Ψ : _ → ℝ) x) (W1p.gradient w₀ x)) x ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [(W1p.gradient_restrictL_ae (le_top : B ≤ ⊤) _).trans (hext.filter_mono
        (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (le_top : B ≤ ⊤)) le_rfl))),
      W1p.gradient_ofTestFunctionₗ (mu := mu) (Omega := B) (p := 2) Ψ ▸
        gradientTestFunctionLp_apply_ae (mu := mu) 2 Ψ,
      ae_restrict_mem B.isOpen.measurableSet] with x hWg hΨg hxB
    rw [hWg, hΨg]
    by_cases hxO : x ∈ (Omega : Set _)
    · simp only [indicator_of_mem hxO,
        extendEllipticMatrix_of_mem (show x ∈ ((Omega ⊓ B : Opens _) : Set _) from ⟨hxO, hxB⟩)]
    · rw [indicator_of_notMem hxO, indicator_of_notMem hxO, map_zero]
  rw [hind, integral_indicator hOm, Measure.restrict_restrict hOm]; rfl

private theorem energyFormH1_extendByZeroL_posPartAbove_ofTestFunctionₗ_nonpos
    {Omega B : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (((Omega ⊓ B : Opens _) : Set _)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict (Omega ⊓ B : Opens _)))
    (H : W1p mu Omega 2) {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    (hw₀ : W1p.posPartAbove (by norm_num) hk₀ H ∈ w1p0Submodule mu Omega 2)
    (hH : ∀ v : W1p0 mu (Omega ⊓ B) 2,
      (∀ᵐ x ∂mu.restrict (Omega ⊓ B : Opens _), 0 ≤ W1p.value (v : W1p mu (Omega ⊓ B) 2) x) →
        energyFormH1 a 0 0 (W1p.restrictL inf_le_left H) (v : W1p mu (Omega ⊓ B) 2) ≤ 0)
    (Ψ : 𝓓(B, ℝ)) (hΨ : ∀ x, 0 ≤ Ψ x) :
    energyFormH1 (extendEllipticMatrix ((Omega ⊓ B : Opens _) : Set _) lam a) 0 0
      (W1p.restrictL (le_top : B ≤ ⊤) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤)
        ⟨W1p.posPartAbove (by norm_num) hk₀ H, hw₀⟩ : W1p mu ⊤ 2))
      (W1p.ofTestFunctionₗ mu B 2 Ψ) ≤ 0 := by
  let U : Opens (EuclideanSpace ℝ ι) := Omega ⊓ B
  let w₀ : W1p mu Omega 2 := W1p.posPartAbove (by norm_num) hk₀ H
  obtain ⟨M, hM, hΨM, hgradM⟩ :=
    (Ψ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le Ψ.hasCompactSupport
  rw [energyFormH1_extendByZeroL_ofTestFunctionₗ_eq_setIntegral hw₀ Ψ]
  have hres_UO := Measure.restrict_mono (μ := mu)
    (SetLike.coe_subset_coe.mpr (inf_le_left : U ≤ Omega)) le_rfl
  have hmono_UO : ae (mu.restrict U) ≤ ae (mu.restrict Omega) := ae_mono hres_UO
  have hbound_int : Integrable (fun x ↦ Lam * ‖∇ (Ψ : _ → ℝ) x‖ * ‖W1p.gradient w₀ x‖)
      (mu.restrict U) :=
    ((((memLp_gradient_testFunction (mu := mu) 2 Ψ).mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (inf_le_right : U ≤ B))
        le_rfl)).norm.integrable_mul
      ((Lp.memLp (W1p.gradient w₀)).mono_measure hres_UO).norm).const_mul Lam).congr
      (Eventually.of_forall fun _ ↦ by simp [Pi.mul_apply, mul_assoc])
  have hmeas (m : ℕ) : AEStronglyMeasurable (fun x ↦ smoothCutoff m (W1p.value w₀ x) *
      matrixBilinearForm (a x) (∇ (Ψ : _ → ℝ) x) (W1p.gradient w₀ x)) (mu.restrict U) :=
    ((contDiff_smoothCutoff m).continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (W1p.value w₀)).mono_measure hres_UO)).mul
      (aestronglyMeasurable_matrixBilinearForm_apply
        (continuous_matrixBilinearForm.comp_aestronglyMeasurable ha)
        (continuous_gradient_testFunction Ψ).aestronglyMeasurable
        ((Lp.aestronglyMeasurable (W1p.gradient w₀)).mono_measure hres_UO))
  have hdom (m : ℕ) : ∀ᵐ x ∂mu.restrict U,
      ‖smoothCutoff m (W1p.value w₀ x) *
        matrixBilinearForm (a x) (∇ (Ψ : _ → ℝ) x) (W1p.gradient w₀ x)‖ ≤
        Lam * ‖∇ (Ψ : _ → ℝ) x‖ * ‖W1p.gradient w₀ x‖ :=
    (ae_restrict_mem U.isOpen.measurableSet).mono fun x hxU ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (smoothCutoff_nonneg m _), ← Real.norm_eq_abs]
      simpa only [one_mul] using mul_le_mul (smoothCutoff_le_one m _)
        (h.norm_point_matrixBilinearForm_le hxU _ _) (norm_nonneg _) zero_le_one
  have hstep (m : ℕ) : ∫ x in U, smoothCutoff m (W1p.value w₀ x) *
      matrixBilinearForm (a x) (∇ (Ψ : _ → ℝ) x) (W1p.gradient w₀ x) ∂mu ≤ 0 := by
    obtain ⟨Km, hKm⟩ := exists_nnnorm_deriv_smoothCutoff_le m
    let z_m := W1p.contDiffComp (by norm_num) (contDiff_smoothCutoff m) hKm (smoothCutoff_zero m) w₀
    let y_m := W1p.contDiffSMul Ψ Ψ.contDiff hM (fun x _ ↦ hΨM x) (fun x _ ↦ hgradM x) z_m
    let v_m : W1p0 mu U 2 := ⟨W1p.restrictL (inf_le_left : U ≤ Omega) y_m,
      restrictL_smul_mem_w1p0Submodule_inf Ψ hM (fun x _ ↦ hΨM x) (fun x _ ↦ hgradM x)
        (contDiffComp_mem_w1p0Submodule (contDiff_smoothCutoff m) hKm (smoothCutoff_zero m) hw₀)⟩
    have hvm_nn : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v_m : W1p mu U 2) x :=
      ((W1p.value_restrictL_ae (inf_le_left : U ≤ Omega) y_m).and
        (((W1p.value_contDiffSMul_ae Ψ.contDiff hM (fun x _ ↦ hΨM x) (fun x _ ↦ hgradM x)
          z_m).filter_mono hmono_UO).and ((W1p.value_contDiffComp_ae (by norm_num)
          (contDiff_smoothCutoff m) hKm (smoothCutoff_zero m) w₀).filter_mono hmono_UO))).mono
        fun x ⟨h1, h2, h3⟩ ↦ by
          dsimp only [v_m]; rw [h1, h2, h3, smul_eq_mul]
          exact mul_nonneg (hΨ x) (smoothCutoff_nonneg m _)
    have htest := hH v_m hvm_nn
    rw [energyFormH1_zero_zero_eq_setIntegral] at htest
    refine (integral_mono_ae (hbound_int.mono' (hmeas m) (hdom m))
      ((integrable_energyIntegrand_jetField (memLp_energyIntegrand_principal h ha)
        (W1p.restrictL (inf_le_left : U ≤ Omega) H) (v_m : W1p mu U 2)).congr
        (Eventually.of_forall fun _ ↦ by simp)) ?_).trans htest
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet,
      W1p.gradient_restrictL_ae (inf_le_left : U ≤ Omega) H,
      W1p.gradient_restrictL_ae (inf_le_left : U ≤ Omega) y_m,
      (W1p.gradient_contDiffSMul_ae Ψ.contDiff hM (fun x _ ↦ hΨM x)
        (fun x _ ↦ hgradM x) z_m).filter_mono hmono_UO,
      (W1p.value_contDiffComp_ae (by norm_num) (contDiff_smoothCutoff m) hKm
        (smoothCutoff_zero m) w₀).filter_mono hmono_UO,
      (W1p.gradient_contDiffComp_ae (by norm_num) (contDiff_smoothCutoff m) hKm
        (smoothCutoff_zero m) w₀).filter_mono hmono_UO,
      (W1p.value_posPartAbove_ae (by norm_num) hk₀ H).filter_mono hmono_UO,
      (W1p.gradient_posPartAbove_ae (by norm_num) hk₀ H).filter_mono hmono_UO,
      (W1p.gradient_ae_eq_zero_on_level_set (by norm_num) w₀ 0).filter_mono hmono_UO]
      with x hxU hHg hvmg hymg hzmv hzmg hw₀v hw₀g hw₀_zero
    dsimp only [v_m] at hvmg ⊢; rw [hHg, hvmg, hymg, hzmv, hzmg]
    by_cases hpos : k₀ < W1p.value H x
    · have hg_eq : W1p.gradient w₀ x = W1p.gradient H x := by
        dsimp only [w₀]; rw [hw₀g, indicator_of_mem (s := {y | k₀ < W1p.value H y}) hpos]
      rw [← hg_eq, map_add, add_apply, smul_smul, map_smul, smul_apply,
        map_smul, smul_apply, smul_eq_mul, smul_eq_mul, matrixBilinearForm_self]
      linarith [mul_nonneg (mul_nonneg (hΨ x) (deriv_smoothCutoff_nonneg m (W1p.value w₀ x)))
        (h.quadraticForm_nonneg hxU (W1p.gradient w₀ x))]
    · have hw₀_eq0 : W1p.value w₀ x = 0 := by
        dsimp only [w₀]; rw [hw₀v, max_eq_right (sub_nonpos.mpr (not_lt.mp hpos))]
      simp [hw₀_eq0, hw₀_zero hw₀_eq0, smoothCutoff_zero m]
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence _ hmeas hbound_int hdom ?_)
    (Eventually.of_forall hstep)
  filter_upwards [(W1p.value_posPartAbove_ae (by norm_num) hk₀ H).filter_mono hmono_UO,
    (W1p.gradient_ae_eq_zero_on_level_set (by norm_num) w₀ 0).filter_mono hmono_UO]
    with x hw₀v hw₀_zero
  rcases (show 0 ≤ W1p.value w₀ x from hw₀v.symm ▸ le_max_right _ _).eq_or_lt with heq0 | hgt0
  · rw [hw₀_zero heq0.symm, map_zero]; simp only [mul_zero, tendsto_const_nhds]
  · simpa only [one_mul] using (tendsto_smoothCutoff hgt0).mul_const
      (matrixBilinearForm (a x) (∇ (Ψ : _ → ℝ) x) (W1p.gradient w₀ x))

/-- Extending a nonnegative boundary-vanishing truncation `(H - k₀)⁺ ∈ W_0^{1,2}(Ω, μ)` (`k₀ ≥ 0`)
by zero across `∂Ω` and restricting to an open set `B` produces a global weak subsolution on `B`
for the `lam`-isotropic coefficient extension outside `Ω ∩ B`, whenever `H|_{Ω ∩ B}` is a weak
subsolution of `-div(a ∇H) ≤ 0` on `Ω ∩ B`. -/
theorem energyFormH1_extendByZeroL_posPartAbove_nonpos
    (Omega B : Opens (EuclideanSpace ℝ ι)) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (((Omega ⊓ B : Opens _) : Set (EuclideanSpace ℝ ι))) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict (Omega ⊓ B : Opens _)))
    (H : W1p mu Omega 2) {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    (hw₀ : W1p.posPartAbove (by norm_num) hk₀ H ∈ w1p0Submodule mu Omega 2)
    (hH : ∀ v : W1p0 mu (Omega ⊓ B) 2,
      (∀ᵐ x ∂mu.restrict (Omega ⊓ B : Opens _), 0 ≤ W1p.value (v : W1p mu (Omega ⊓ B) 2) x) →
        energyFormH1 a 0 0 (W1p.restrictL inf_le_left H) (v : W1p mu (Omega ⊓ B) 2) ≤ 0) :
    ∀ ζ : W1p0 mu B 2, (∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (ζ : W1p mu B 2) x) →
      energyFormH1 (extendEllipticMatrix ((Omega ⊓ B : Opens _) : Set _) lam a) 0 0
        (W1p.restrictL (le_top : B ≤ ⊤) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤)
          ⟨W1p.posPartAbove (by norm_num) hk₀ H, hw₀⟩ : W1p mu ⊤ 2))
        (ζ : W1p mu B 2) ≤ 0 := by
  let L : W1p mu B 2 →L[ℝ] ℝ := energyFormH1L (memLp_energyIntegrand_principal
    (h.extendEllipticMatrix_univ.mono_set (subset_univ (B : Set (EuclideanSpace ℝ ι))))
    ((ha.extendEllipticMatrix (Omega ⊓ B).isOpen.measurableSet).mono_measure
      Measure.restrict_le_self))
    (W1p.restrictL (le_top : B ≤ ⊤) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤)
      ⟨W1p.posPartAbove (by norm_num) hk₀ H, hw₀⟩ : W1p mu ⊤ 2))
  have hclosed : IsClosed {v : W1p mu B 2 | L v ≤ 0} := isClosed_le L.continuous continuous_const
  intro ζ hζ
  suffices hmem : (ζ : W1p mu B 2) ∈ {v : W1p mu B 2 | L v ≤ 0} by
    rw [mem_ofPred_eq] at hmem; dsimp only [L] at hmem; rwa [energyFormH1L_apply] at hmem
  have hζ_cl : (ζ : W1p mu B 2) ∈ closure (Set.range (W1p.ofTestFunctionₗ mu B 2)) := by
    rw [← coe_w1p0Submodule (mu := mu) (Omega := B) (p := (2 : ℝ≥0∞))]; exact ζ.property
  obtain ⟨u_seq, hu_range, hu_lim⟩ := mem_closure_iff_seq_limit.mp hζ_cl
  choose phi hphi using hu_range
  have hpos_lim := ((W1p.continuous_posPart (by norm_num)).tendsto _).comp hu_lim
  rw [W1p.posPart_eq_self_of_ae_nonneg (by norm_num) hζ] at hpos_lim
  refine hclosed.mem_of_tendsto hpos_lim (Eventually.of_forall fun j ↦ ?_)
  rw [Function.comp_apply, ← hphi j]
  let uj := W1p.posPart (by norm_num) (W1p.ofTestFunctionₗ mu B 2 (phi j))
  have huj_nn : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value uj x :=
    W1p.value_posPart (by norm_num) (W1p.ofTestFunctionₗ mu B 2 (phi j)) ▸
      (Lp.coeFn_posPart _).mono fun _ hx ↦ hx ▸ le_max_right _ _
  have huj_sp : ∀ᵐ x ∂mu.restrict B, x ∉ tsupport (phi j) → W1p.value uj x = 0 := by
    dsimp only [uj]; rw [W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value (W1p.ofTestFunctionₗ mu B 2 (phi j))),
      W1p.value_ofTestFunctionₗ_ae (p := 2) (phi j)] with x hx hphix hxK
    rw [hx, hphix, image_eq_zero_of_notMem_tsupport hxK, max_self]
  obtain ⟨Ψ, hΨ_nn, hΨ_lim⟩ := exists_nonneg_testFunction_tendsto
    (phi j).hasCompactSupport (phi j).tsupport_subset huj_nn huj_sp
  refine hclosed.mem_of_tendsto hΨ_lim (Eventually.of_forall fun k ↦ ?_)
  rw [mem_ofPred_eq]; dsimp only [L]; rw [energyFormH1L_apply]
  exact energyFormH1_extendByZeroL_posPartAbove_ofTestFunctionₗ_nonpos h ha H hk₀ hw₀ hH
    (Ψ k) (hΨ_nn k)

end ZeroExtensionSubsolution

private theorem ae_inter_ball_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {mu : Measure X} {Omega : Opens X} {S : Set X} {P : X → Prop} :
    (∀ᵐ x ∂mu.restrict ((Omega : Set X) ∩ S), P x) ↔
      ∀ᵐ x ∂mu.restrict S, x ∈ (Omega : Set X) → P x := by
  rw [← Measure.restrict_restrict Omega.isOpen.measurableSet,
    ae_restrict_iff' Omega.isOpen.measurableSet]

section BoundaryDecay

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

private theorem one_sided_boundary_contraction {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam θ₀ δ : ℝ}
    (hred : ∀ {U : Opens (EuclideanSpace ℝ ι)} {a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {u : W1p mu U 2} {x₀ : EuclideanSpace ℝ ι} {R k M : ℝ},
      UniformlyEllipticOn (U : Set _) a' lam Lam → AEStronglyMeasurable a' (mu.restrict U) →
      (∀ v : W1p0 mu U 2, (∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) →
        energyFormH1 a' 0 0 u (v : W1p mu U 2) ≤ 0) →
      0 < R → ball x₀ (2 * R) ⊆ (U : Set _) → k ≤ M →
      (∀ᵐ x ∂mu.restrict (ball x₀ (2 * R)), W1p.value u x ≤ M) →
      θ₀ * mu.real (ball x₀ R) ≤ (mu.restrict (ball x₀ R)).real {x | W1p.value u x ≤ k} →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), W1p.value u x ≤ M - δ * (M - k))
    (h : UniformlyEllipticOn (Omega : Set _) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {x₀ : EuclideanSpace ℝ ι} {R M₀ : ℝ} (hR : 0 < R) (hM₀ : 0 ≤ M₀)
    (hdens : θ₀ * mu.real (ball x₀ R) ≤ mu.real (ball x₀ R \ (Omega : Set _)))
    {H : W1p mu Omega 2} (hH0 : W1p.posPart (by norm_num) H ∈ w1p0Submodule mu Omega 2)
    (hH_sub : ∀ v : W1p0 mu (Omega ⊓ ⟨ball x₀ (2 * R), isOpen_ball⟩) 2,
      (∀ᵐ x ∂mu.restrict (Omega ⊓ ⟨ball x₀ (2 * R), isOpen_ball⟩ : Opens _),
        0 ≤ W1p.value (v : W1p mu (Omega ⊓ ⟨ball x₀ (2 * R), isOpen_ball⟩) 2) x) →
        energyFormH1 a 0 0 (W1p.restrictL inf_le_left H)
          (v : W1p mu (Omega ⊓ ⟨ball x₀ (2 * R), isOpen_ball⟩) 2) ≤ 0)
    (hHM₀ : ∀ᵐ x ∂mu.restrict ((Omega : Set _) ∩ ball x₀ (2 * R)), W1p.value H x ≤ M₀) :
    ∀ᵐ x ∂mu.restrict ((Omega : Set _) ∩ ball x₀ (R / 2)), W1p.value H x ≤ (1 - δ) * M₀ := by
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ (2 * R), isOpen_ball⟩
  let U : Opens (EuclideanSpace ℝ ι) := Omega ⊓ B
  have hw₀ : W1p.posPartAbove (by norm_num) (le_refl (0 : ℝ)) H ∈ w1p0Submodule mu Omega 2 := by
    rwa [W1p.posPartAbove_zero]
  let W_ext : W1p mu ⊤ 2 := W1p0.extendByZeroL (le_top : Omega ≤ ⊤)
    ⟨W1p.posPartAbove (by norm_num) (le_refl (0 : ℝ)) H, hw₀⟩
  let W : W1p mu B 2 := W1p.restrictL (le_top : B ≤ ⊤) W_ext
  have hU_ell := h.mono_set (SetLike.coe_subset_coe.mpr (inf_le_left : U ≤ Omega))
  have haU := ha.mono_measure
    (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (inf_le_left : U ≤ Omega)) le_rfl)
  have hW_sub :=
    energyFormH1_extendByZeroL_posPartAbove_nonpos Omega B hU_ell haU H le_rfl hw₀ hH_sub
  have hOm := Omega.isOpen.measurableSet
  have hW_val : ∀ᵐ x ∂mu.restrict (ball x₀ (2 * R)),
      W1p.value W x = (Omega : Set _).indicator (fun y ↦ max (W1p.value H y) 0) x := by
    have hext : ⇑(W1p.value W_ext) =ᵐ[mu.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set _)]
        (Omega : Set _).indicator
          (W1p.value (W1p.posPartAbove (by norm_num) (le_refl (0 : ℝ)) H) : _ → ℝ) := by
      dsimp only [W_ext]; rw [W1p0.value_extendByZeroL]
      exact coeFn_extendByZeroLpₗᵢ ℝ hOm.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : Omega ≤ ⊤)) _
    filter_upwards [W1p.value_restrictL_ae (mu := mu) (p := 2) (le_top : B ≤ ⊤) W_ext,
      hext.filter_mono (ae_mono (Measure.restrict_mono
        (SetLike.coe_subset_coe.mpr (le_top : B ≤ ⊤)) le_rfl)),
      ae_restrict_of_ae ((ae_restrict_iff' hOm).1
        (W1p.value_posPartAbove_ae (by norm_num) le_rfl H))] with x h1 h2 h3
    dsimp only [W]; rw [h1, h2]
    by_cases hxO : x ∈ (Omega : Set _)
    · rw [indicator_of_mem hxO, indicator_of_mem hxO, h3 hxO, sub_zero]
    · rw [indicator_of_notMem hxO, indicator_of_notMem hxO]
  have hWM₀ : ∀ᵐ x ∂mu.restrict (ball x₀ (2 * R)), W1p.value W x ≤ M₀ :=
    (hW_val.and (ae_inter_ball_iff.mp hHM₀)).mono fun x ⟨hWx, hHx⟩ ↦ by
      rw [hWx]; by_cases hxO : x ∈ (Omega : Set _)
      · rw [indicator_of_mem hxO]; exact max_le (hHx hxO) hM₀
      · rw [indicator_of_notMem hxO]; exact hM₀
  have hθW : θ₀ * mu.real (ball x₀ R) ≤
      (mu.restrict (ball x₀ R)).real {x | W1p.value W x ≤ 0} := by
    have hmeas_le : (mu.restrict (ball x₀ R)) ((Omega : Set _)ᶜ) ≤
        (mu.restrict (ball x₀ R)) {x | W1p.value W x ≤ 0} :=
      measure_mono_ae <|
        (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hW_val).mono
          fun x hWx (hxO : x ∉ (Omega : Set _)) ↦
            show W1p.value W x ≤ 0 by rw [hWx, indicator_of_notMem hxO]
    have hfin : (mu.restrict (ball x₀ R)) {x | W1p.value W x ≤ 0} ≠ ∞ :=
      ((measure_mono (subset_univ _)).trans_lt
        (by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top)).ne
    have hdiff_eq : (mu.restrict (ball x₀ R)).real ((Omega : Set _)ᶜ) =
        mu.real (ball x₀ R \ (Omega : Set _)) := by
      rw [measureReal_restrict_apply hOm.compl, sdiff_eq_compl_inter, inter_comm]
    exact hdens.trans (hdiff_eq ▸ ENNReal.toReal_mono hfin hmeas_le)
  rw [ae_inter_ball_iff]
  filter_upwards [hred (hU_ell.extendEllipticMatrix_univ.mono_set
      (subset_univ (B : Set (EuclideanSpace ℝ ι))))
      ((haU.extendEllipticMatrix U.isOpen.measurableSet).mono_measure Measure.restrict_le_self)
      hW_sub hR subset_rfl hM₀ hWM₀ hθW,
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hW_val] with x hx hWx hxO
  rw [hWx, indicator_of_mem hxO] at hx
  exact (le_max_left _ _).trans (by linarith)

variable [Nonempty ι]

/-- **Homogeneous De Giorgi one-step boundary supremum contraction.** If `B_R(x₀) \ Ω` occupies at
least `θ₀ > 0` of `B_R(x₀)` and `H ∈ W_0^{1,2}(Ω, μ)` solves `-div(a ∇H) = 0` weakly on
`Ω ∩ B_{2R}(x₀)` with `|H| ≤ M₀` a.e. there, then `|H| ≤ (1 - δ) M₀` a.e. on `Ω ∩ B_{R/2}(x₀)` for
`δ ∈ (0, 1)` depending only on `n, λ, Λ, θ₀`, and `mu`. -/
theorem exists_ae_abs_value_le_one_sub_mul_of_ball_diff {lam Lam θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : _ → Matrix ι ι ℝ} {H : W1p0 mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R M₀ : ℝ},
      UniformlyEllipticOn (Omega : Set _) a lam Lam → AEStronglyMeasurable a (mu.restrict Omega) →
      0 < R → 0 ≤ M₀ → θ₀ * mu.real (ball x₀ R) ≤ mu.real (ball x₀ R \ (Omega : Set _)) →
      (∀ v : W1p0 mu (Omega ⊓ ⟨ball x₀ (2 * R), isOpen_ball⟩) 2, energyFormH1 a 0 0
        (W1p.restrictL inf_le_left (H : W1p mu Omega 2))
          (v : W1p mu (Omega ⊓ ⟨ball x₀ (2 * R), isOpen_ball⟩) 2) = 0) →
      (∀ᵐ x ∂mu.restrict ((Omega : Set _) ∩ ball x₀ (2 * R)),
        |W1p.value (H : W1p mu Omega 2) x| ≤ M₀) →
      ∀ᵐ x ∂mu.restrict ((Omega : Set _) ∩ ball x₀ (R / 2)),
        |W1p.value (H : W1p mu Omega 2) x| ≤ (1 - δ) * M₀ := by
  obtain ⟨δ, hδ0, hδ1, hred⟩ :=
    exists_ae_value_le_sub_mul_sub (mu := mu) (lam := lam) (Lam := Lam) hθ₀
  refine ⟨δ, hδ0, hδ1, fun {Omega a H x₀ R M₀} h ha hR hM₀ hdens hH_eq hHM₀ ↦ ?_⟩
  have hup := one_sided_boundary_contraction (@hred) h ha hR hM₀ hdens
    (W1p.posPart_mem_w1p0Submodule (by norm_num) H.property)
    (fun v _ ↦ (hH_eq v).le) (hHM₀.mono fun _ hx ↦ (abs_le.mp hx).2)
  have hlo := one_sided_boundary_contraction (@hred) h ha hR hM₀ hdens
    (W1p.posPart_mem_w1p0Submodule (by norm_num) ((w1p0Submodule mu Omega 2).neg_mem H.property))
    (fun v _ ↦ by rw [map_neg, energyFormH1_neg_left, hH_eq v, neg_zero])
    ((hHM₀.and (ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (W1p.value_neg_ae (H : W1p mu Omega 2)))).mono fun x ⟨hx, hnx⟩ ↦ by
        rw [hnx, Pi.neg_apply]; linarith [(abs_le.mp hx).1])
  filter_upwards [hup, hlo, ae_restrict_of_ae_restrict_of_subset inter_subset_left
    (W1p.value_neg_ae (H : W1p mu Omega 2))] with x h1 h2 hnx
  rw [hnx, Pi.neg_apply] at h2; exact abs_le.mpr ⟨by linarith, h1⟩

/-- **Homogeneous De Giorgi boundary power-law decay.** Under exterior ball density `θ₀ > 0` up to
scale `R₀ > 0`, any weak solution `H ∈ W_0^{1,2}(Ω, μ)` of `-div(a ∇H) = 0` on `Ω ∩ B_ρ(x₀)`
(`0 < ρ ≤ R₀`) with `|H| ≤ M₀` a.e. decays as `|H(x)| ≤ C₀ (s / ρ)^{α₀} M₀` a.e. on `Ω ∩ B_s(x₀)`
(`0 < s ≤ ρ`). -/
theorem exists_ae_abs_value_le_mul_div_rpow_of_ball_diff {lam Lam θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∃ α₀ C₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ 0 < C₀ ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : _ → Matrix ι ι ℝ} {H : W1p0 mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R₀ ρ s M₀ : ℝ},
      UniformlyEllipticOn (Omega : Set _) a lam Lam → AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ R, 0 < R → R ≤ R₀ → θ₀ * mu.real (ball x₀ R) ≤ mu.real (ball x₀ R \ (Omega : Set _))) →
      0 < s → s ≤ ρ → ρ ≤ R₀ → 0 ≤ M₀ →
      (∀ v : W1p0 mu (Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩) 2, energyFormH1 a 0 0
        (W1p.restrictL inf_le_left (H : W1p mu Omega 2))
          (v : W1p mu (Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩) 2) = 0) →
      (∀ᵐ x ∂mu.restrict ((Omega : Set _) ∩ ball x₀ ρ), |W1p.value (H : W1p mu Omega 2) x| ≤ M₀) →
      ∀ᵐ x ∂mu.restrict ((Omega : Set _) ∩ ball x₀ s),
        |W1p.value (H : W1p mu Omega 2) x| ≤ C₀ * (s / ρ) ^ α₀ * M₀ := by
  obtain ⟨δ, hδ0, hδ1, hstep⟩ :=
    exists_ae_abs_value_le_one_sub_mul_of_ball_diff (mu := mu) (lam := lam) (Lam := Lam) hθ₀
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  set α₁ := Real.logb 4 (1 - δ)⁻¹
  have hα₁ : 0 < α₁ := Real.logb_pos (by norm_num) ((one_lt_inv₀ h1δ).mpr (by linarith))
  have h4α₁ : (4 : ℝ) ^ (-α₁) = 1 - δ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr h1δ),
      inv_inv]
  set α₀ := min α₁ 1
  have hα₀ : 0 < α₀ := lt_min hα₁ one_pos
  refine ⟨α₀, 4 ^ α₀, hα₀, min_le_right _ _, by positivity,
    fun {Omega a H x₀ R₀ ρ s M₀} h ha hdens hs hsρ hρR₀ hM₀ hH_eq hHM₀ ↦ ?_⟩
  have hρ : 0 < ρ := hs.trans_le hsρ
  have hiter : ∀ j : ℕ, ∀ᵐ x ∂mu.restrict ((Omega : Set _) ∩ ball x₀ (ρ / 4 ^ j)),
      |W1p.value (H : W1p mu Omega 2) x| ≤ (1 - δ) ^ j * M₀ := by
    intro j; induction j with
    | zero => simpa using hHM₀
    | succ j ih =>
      set R_j := ρ / (2 * 4 ^ j) with hRj_def
      have hRj_pos : 0 < R_j := by positivity
      have h2Rj : 2 * R_j = ρ / 4 ^ j := by rw [hRj_def]; ring
      have h2Rj_le : 2 * R_j ≤ ρ := h2Rj ▸ div_le_self hρ.le (one_le_pow₀ (by norm_num))
      let U_ρ : Opens (EuclideanSpace ℝ ι) := Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩
      let U_j : Opens (EuclideanSpace ℝ ι) := Omega ⊓ ⟨ball x₀ (2 * R_j), isOpen_ball⟩
      have hUj_le : U_j ≤ U_ρ := inf_le_inf_left Omega (ball_subset_ball h2Rj_le)
      have hH_j : ∀ v : W1p0 mu U_j 2, energyFormH1 a 0 0
          (W1p.restrictL inf_le_left (H : W1p mu Omega 2)) (v : W1p mu U_j 2) = 0 := fun v ↦ by
        rw [← W1p.restrictL_restrictL (inf_le_left : U_ρ ≤ Omega) hUj_le,
          energyFormH1_restrictL a 0 0 hUj_le]
        exact hH_eq (W1p0.extendByZeroL hUj_le v)
      have hnext := hstep h ha hRj_pos (mul_nonneg (pow_nonneg h1δ.le j) hM₀)
        (hdens R_j hRj_pos (by linarith)) hH_j (by rwa [h2Rj])
      rw [show R_j / 2 = ρ / 4 ^ (j + 1) by rw [hRj_def, pow_succ]; ring] at hnext
      exact hnext.mono fun _ hx ↦ hx.trans_eq (by rw [pow_succ']; ring)
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ((one_le_div hs).mpr hsρ) (by norm_num : (1 : ℝ) < 4)
  have hsub : (Omega : Set _) ∩ ball x₀ s ⊆ (Omega : Set _) ∩ ball x₀ (ρ / 4 ^ j) :=
    inter_subset_inter_right _ <| ball_subset_ball <| by
      rwa [le_div_iff₀ (by positivity), mul_comm, ← le_div_iff₀ hs]
  have hpow : (1 - δ) ^ j ≤ 4 ^ α₀ * (s / ρ) ^ α₀ := by
    have h1 : (1 - δ) ^ j ≤ ((4 : ℝ) ^ j)⁻¹ ^ α₀ := by
      rw [← h4α₁, Real.rpow_pow_comm (by norm_num), Real.rpow_neg_eq_inv_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) (min_le_left _ _)
    have h2 : ((4 : ℝ) ^ j)⁻¹ ≤ 4 * (s / ρ) := by
      rw [show ((4 : ℝ) ^ j)⁻¹ = 4 * (1 / 4 ^ (j + 1)) by rw [pow_succ]; field_simp,
        ← one_div_div ρ s]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (div_pos hρ hs) hj'.le)
        (by norm_num)
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact h1.trans (Real.rpow_le_rpow (by positivity) h2 hα₀.le)
  exact (ae_restrict_of_ae_restrict_of_subset hsub (hiter j)).mono fun _ hx ↦
    hx.trans (mul_le_mul_of_nonneg_right hpow hM₀)

/-- **Homogeneous De Giorgi boundary power-law decay under `HasExteriorMeasureDensityAt`.** -/
theorem exists_ae_abs_value_le_mul_div_rpow_of_hasExteriorMeasureDensityAt
    {lam Lam θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∃ α₀ C₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ 0 < C₀ ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : _ → Matrix ι ι ℝ} {H : W1p0 mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R₀ ρ s M₀ : ℝ},
      UniformlyEllipticOn (Omega : Set _) a lam Lam → AEStronglyMeasurable a (mu.restrict Omega) →
      HasExteriorMeasureDensityAt mu (Omega : Set _) θ₀ R₀ x₀ → 0 < s → s ≤ ρ → ρ ≤ R₀ → 0 ≤ M₀ →
      (∀ v : W1p0 mu (Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩) 2, energyFormH1 a 0 0
        (W1p.restrictL inf_le_left (H : W1p mu Omega 2))
          (v : W1p mu (Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩) 2) = 0) →
      (∀ᵐ x ∂mu.restrict ((Omega : Set _) ∩ ball x₀ ρ), |W1p.value (H : W1p mu Omega 2) x| ≤ M₀) →
      ∀ᵐ x ∂mu.restrict ((Omega : Set _) ∩ ball x₀ s),
        |W1p.value (H : W1p mu Omega 2) x| ≤ C₀ * (s / ρ) ^ α₀ * M₀ :=
  let ⟨α₀, C₀, hα₀, hα₀1, hC₀, hhom⟩ :=
    exists_ae_abs_value_le_mul_div_rpow_of_ball_diff (mu := mu) (lam := lam) (Lam := Lam) hθ₀
  ⟨α₀, C₀, hα₀, hα₀1, hC₀, fun h ha hdens ↦ hhom h ha fun _ ↦ hdens.measureReal_ball_le⟩

end BoundaryDecay

end TauCeti.PDE
