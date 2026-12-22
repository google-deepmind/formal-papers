module

public import PaperLib.Analysis.VortexFilament.PeriodicCurve
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Laurent
public import TauCeti.Analysis.Sobolev.Circle.Rotation

import PaperLib.Analysis.VortexFilament.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial

/-!
# Sobolev Cross Products, Arclength Periodic Curves, Fluid Impulse, and Circles

Pointwise cross product `crossPeriodic` on periodic curves $H^s(\mathbb{T}_L, \mathbb{R}^3)$,
arclength-parametrized periodic filaments `IsArclengthPeriodicCurve` with Parseval identities,
the periodic fluid impulse functional `fluidImpulse` and its $H^1$ quadratic stability estimate,
and the canonical circular vortex filament profile `circularProfile`.

## Main declarations

- **Sobolev cross products**:
  `VortexFilament.crossPeriodic`, `VortexFilament.crossPeriodic_isRealPeriodic`,
  `VortexFilament.derivative_crossPeriodic`,
  `VortexFilament.matMulSobolevC3_crossPeriodic_of_mem_specialOrthogonalGroup`.
- **Arclength curves**:
  `VortexFilament.IsArclengthPeriodicCurve`, `VortexFilament.hasSum_arclength_coeff`,
  `VortexFilament.re_inner_deriv_deriv2_eq_zero`, `VortexFilament.sum_deriv_mul_deriv2_eq_zero`.
- **Fluid impulse**:
  `VortexFilament.l2CrossIntegral`, `VortexFilament.fluidImpulseBilC`,
  `VortexFilament.fluidImpulseC`, `VortexFilament.fluidImpulse`,
  `VortexFilament.fluidImpulseC_eq_intervalIntegral`,
  `VortexFilament.fluidImpulse_eq_intervalIntegral`,
  `VortexFilament.fluidImpulse_matMulSobolevC3`, `VortexFilament.fluidImpulse_rotate`,
  `VortexFilament.fluidImpulse_eq_projPm1_add_projHigh`,
  `VortexFilament.norm_fluidImpulse_sub_le`.
- **Circular vortex filament**:
  `VortexFilament.circularVecC1`, `VortexFilament.circularProfile`,
  `VortexFilament.toContinuousMap_circularProfile`,
  `VortexFilament.isArclengthPeriodicCurve_circularProfile`,
  `VortexFilament.matMulSobolevC3_rotZ_circularProfile`,
  `VortexFilament.fluidImpulse_circularProfile`.

## References

* Masashi Aiki, Mitsuo Higaki, *Stability of the Shape for Circular Vortex Filaments under
  Non-Symmetric Perturbations*, arXiv:2602.18155 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace VortexFilament

open Complex Matrix Real TauCeti TauCeti.CircleSobolev

local notation "E₃" => EuclideanSpace ℂ (Fin 3)
local notation "R₃" => EuclideanSpace ℝ (Fin 3)

section FluidImpulseAndCircle

/-- Pointwise cross product on $H^s(\mathbb{T}_L, \mathbb{C}^3)$ for $s > 1/2$. -/
noncomputable def crossPeriodic {s : ℝ} (hs : 1 / 2 < s) :
    CircleSobolev s E₃ →L[ℂ] CircleSobolev s E₃ →L[ℂ] CircleSobolev s E₃ :=
  CircleSobolev.convolution hs crossC3

theorem crossPeriodic_def {s : ℝ} (hs : 1 / 2 < s) :
    crossPeriodic hs = CircleSobolev.convolution hs crossC3 := rfl

@[simp] theorem coeff_crossPeriodic_apply {s : ℝ} (hs : 1 / 2 < s)
    (u v : CircleSobolev s E₃) (n : ℤ) :
    (crossPeriodic hs u v).coeff n = ∑' m : ℤ, crossC3 (u.coeff (n - m)) (v.coeff m) :=
  coeff_convolution_apply hs crossC3 u v n

@[simp] theorem toContinuousMap_crossPeriodic (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (u v : CircleSobolev s E₃) (θ : AddCircle L) :
    toContinuousMap L hs (crossPeriodic hs u v) θ =
      crossC3 (toContinuousMap L hs u θ) (toContinuousMap L hs v θ) :=
  toContinuousMap_convolution_apply L hs crossC3 u v θ

theorem crossPeriodic_isRealPeriodic {s : ℝ} (hs : 1 / 2 < s) {u v : CircleSobolev s E₃}
    (hu : IsRealPeriodic u) (hv : IsRealPeriodic v) : IsRealPeriodic (crossPeriodic hs u v) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  rw [isRealPeriodic_iff_forall_im_eq_zero 1 hs]; intro θ i
  rw [toContinuousMap_crossPeriodic 1 hs, toContinuousMap_eq_ofRealE3_realRep 1 hs hu,
    toContinuousMap_eq_ofRealE3_realRep 1 hs hv, crossC3_ofRealE3, ofRealE3_apply,
    Complex.ofReal_im]

private lemma isBoundedBilinearMap_crossC3_real :
    IsBoundedBilinearMap ℝ (fun p : E₃ × E₃ ↦ crossC3 p.1 p.2) where
  add_left _ _ _ := by simp
  smul_left _ _ _ := by simp [← Complex.coe_smul]
  add_right _ _ _ := by simp
  smul_right _ _ _ := by simp [← Complex.coe_smul]
  bound := ⟨1, zero_lt_one, fun x y ↦ by simpa using norm_crossC3_le x y⟩

/-- Leibniz rule for `crossPeriodic`: $(u \wedge v)' = u' \wedge v + u \wedge v'$. -/
theorem derivative_crossPeriodic (L : ℝ) [Fact (0 < L)] {s t : ℝ} (hs : 1 / 2 < s) (h : s + 1 ≤ t)
    (u v : CircleSobolev t E₃) :
    CircleSobolev.derivative L h (crossPeriodic (hs.trans_le (by linarith)) u v) =
      crossPeriodic hs (CircleSobolev.derivative L h u) (CircleSobolev.inclusion (by linarith) v) +
        crossPeriodic hs (CircleSobolev.inclusion (by linarith) u)
          (CircleSobolev.derivative L h v) := by
  refine toContinuousMap_injective L hs (ContinuousMap.ext fun θ ↦ ?_)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have ht : 1 / 2 < t := hs.trans_le (by linarith)
  have hder := hasDerivAt_toContinuousMap L hs h (crossPeriodic ht u v) x
  have hprod := (isBoundedBilinearMap_crossC3_real.hasFDerivAt
    (toContinuousMap L ht u (x : AddCircle L),
      toContinuousMap L ht v (x : AddCircle L))).comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_toContinuousMap L hs h u x)
      (hasDerivAt_toContinuousMap L hs h v x))
  have heq : (fun y : ℝ ↦ toContinuousMap L ht (crossPeriodic ht u v) (y : AddCircle L)) =
      fun y : ℝ ↦ crossC3 (toContinuousMap L ht u (y : AddCircle L))
        (toContinuousMap L ht v (y : AddCircle L)) :=
    funext fun y ↦ toContinuousMap_crossPeriodic L ht u v (y : AddCircle L)
  rw [heq] at hder; have huniq := hder.unique hprod
  simp only [IsBoundedBilinearMap.deriv_apply] at huniq
  rw [add_comm] at huniq; simpa [toContinuousMap_inclusion] using huniq

theorem matMulSobolevC3_crossPeriodic_of_mem_orthogonalGroup {s : ℝ} (hs : 1 / 2 < s)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (u v : CircleSobolev s E₃) :
    matMulSobolevC3 Q (crossPeriodic hs u v) =
      (Q.det : ℂ) • crossPeriodic hs (matMulSobolevC3 Q u) (matMulSobolevC3 Q v) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hQQt : Q * Qᵀ = 1 := hQ.2
  have hsq : Q.det * Q.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hQQt
  refine toContinuousMap_injective 1 hs (ContinuousMap.ext fun θ ↦ ?_)
  rw [toContinuousMap_matMulSobolevC3, toContinuousMap_crossPeriodic,
    ContinuousLinearMap.map_smul (CircleSobolev.toContinuousMap 1 hs), smul_apply,
    toContinuousMap_crossPeriodic, toContinuousMap_matMulSobolevC3,
    toContinuousMap_matMulSobolevC3, crossC3_matMulC3_of_mem_orthogonalGroup hQ,
    smul_smul, ← Complex.ofReal_mul, hsq, Complex.ofReal_one, one_smul]

theorem matMulSobolevC3_crossPeriodic_of_mem_specialOrthogonalGroup {s : ℝ} (hs : 1 / 2 < s)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : CircleSobolev s E₃) :
    matMulSobolevC3 Q (crossPeriodic hs u v) =
      crossPeriodic hs (matMulSobolevC3 Q u) (matMulSobolevC3 Q v) := by
  have hdet : Q.det = 1 := hQ.2
  rw [matMulSobolevC3_crossPeriodic_of_mem_orthogonalGroup hs hQ.1, hdet, Complex.ofReal_one,
    one_smul]

/-- Arclength parametrization predicate for periodic curves $u \in H^s(\mathbb{T}_L, \mathbb{C}^3)$
($s > 3/2$): $\|\partial_s u(\theta)\| = 1$ for all $\theta \in \mathbb{T}_L$. -/
def IsArclengthPeriodicCurve (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 3 / 2 < s)
    (u : CircleSobolev s E₃) : Prop :=
  ∀ θ : AddCircle L,
    ‖toContinuousMap L (by linarith)
      (CircleSobolev.derivative L (by linarith : (s - 1) + 1 ≤ s) u) θ‖ = 1

theorem isArclengthPeriodicCurve_def (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 3 / 2 < s)
    (u : CircleSobolev s E₃) : IsArclengthPeriodicCurve L hs u ↔ ∀ θ : AddCircle L,
      ‖toContinuousMap L (by linarith)
        (CircleSobolev.derivative L (by linarith : (s - 1) + 1 ≤ s) u) θ‖ = 1 := Iff.rfl

@[simp] theorem isArclengthPeriodicCurve_iff (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 3 / 2 < s)
    (u : CircleSobolev s E₃) : IsArclengthPeriodicCurve L hs u ↔ ∀ θ : AddCircle L,
      ‖toContinuousMap L (by linarith)
        (CircleSobolev.derivative L (by linarith : (s - 1) + 1 ≤ s) u) θ‖ = 1 := Iff.rfl

/-- Parseval identity for arclength-parametrized periodic curves:
$\sum_{n \in \mathbb{Z}} (2\pi n / L)^2 \|u_n\|^2 = 1$. -/
theorem hasSum_arclength_coeff (L : ℝ) [hL : Fact (0 < L)] {s : ℝ} (hs : 3 / 2 < s)
    {u : CircleSobolev s E₃} (harc : IsArclengthPeriodicCurve L hs u) :
    HasSum (fun n : ℤ ↦ (2 * π * (n : ℝ) / L) ^ 2 * ‖u.coeff n‖ ^ 2) 1 := by
  have hs1 : 1 / 2 < s - 1 := by linarith
  let v := CircleSobolev.derivative L (by linarith : (s - 1) + 1 ≤ s) u
  let F := toContinuousMap L hs1 v
  have hcomp (i : Fin 3) : HasSum (fun n : ℤ ↦ ‖v.coeff n i‖ ^ 2)
      (∫ θ : AddCircle L, ‖F θ i‖ ^ 2 ∂AddCircle.haarAddCircle) := by
    let pᵢ := EuclideanSpace.proj (𝕜 := ℂ) i
    let fᵢ : C(AddCircle L, ℂ) := ⟨fun θ ↦ pᵢ (F θ), pᵢ.continuous.comp F.continuous⟩
    have hL2 := AddCircle.hasSum_sq_fourierCoeff
      (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := L)) ℂ fᵢ)
    have hcoeff (n : ℤ) :
        AddCircle.fourierCoeff (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := L)) ℂ fᵢ) n =
          v.coeff n i := by
      rw [AddCircle.fourierCoeff_toLp]
      exact (pᵢ.fourierCoeff_comp (F.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) n).trans
        (congrArg (fun z : E₃ ↦ z i) (fourierCoeff_toContinuousMap L hs1 v n))
    have hint : ∫ θ : AddCircle L,
          ‖(ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := L)) ℂ fᵢ) θ‖ ^ 2
          ∂AddCircle.haarAddCircle =
        ∫ θ : AddCircle L, ‖F θ i‖ ^ 2 ∂AddCircle.haarAddCircle := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toAEEqFun
        (AddCircle.haarAddCircle (T := L)) fᵢ] with θ hθ
      change ‖(ContinuousMap.toAEEqFun AddCircle.haarAddCircle fᵢ) θ‖ ^ 2 = ‖F θ i‖ ^ 2
      rw [hθ]; rfl
    simpa only [hcoeff, hint] using hL2
  have hsum := hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) ↦ hcomp i
  have hint_eq : ∑ i : Fin 3, ∫ θ : AddCircle L, ‖F θ i‖ ^ 2 ∂AddCircle.haarAddCircle = 1 := by
    rw [← MeasureTheory.integral_finsetSum]
    · have hnorm (θ : AddCircle L) : ∑ i : Fin 3, ‖F θ i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq (F θ), harc θ, one_pow]
      simp [hnorm]
    · intro i _
      exact (((PiLp.continuous_apply 2 _ i).comp F.continuous).norm.pow
        2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hint_eq] at hsum; refine hsum.congr_fun fun n ↦ ?_
  rw [← EuclideanSpace.norm_sq_eq (v.coeff n)]
  simp only [v, coeff_derivative, norm_smul, mul_pow, norm_div, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, norm_I, Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    abs_of_pos hL.out, mul_one, div_pow, sq_abs]

/-- For an arclength curve in $H^s$ ($s > 5/2$), $\mathrm{Re}\langle x_s, x_{ss} \rangle = 0$. -/
theorem re_inner_deriv_deriv2_eq_zero (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 5 / 2 < s)
    {u : CircleSobolev s E₃} (harc : IsArclengthPeriodicCurve L (by linarith) u)
    (θ : AddCircle L) :
    (inner ℂ
      (toContinuousMap L (by linarith)
        (derivIter (s := s - 1) L 1 (by push_cast; rw [sub_add_cancel]) u) θ)
      (toContinuousMap L (by linarith)
        (derivIter (s := s - 2) L 2 (by push_cast; rw [sub_add_cancel]) u) θ)).re = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  let u1 : CircleSobolev (s - 1) E₃ :=
    derivIter (s := s - 1) L 1 (by push_cast; rw [sub_add_cancel]) u
  let f : ℝ → E₃ := fun y ↦ toContinuousMap L (by linarith) u1 (y : AddCircle L)
  have hf : HasDerivAt f (toContinuousMap L (by linarith)
      (derivIter (s := s - 2) L 2 (by push_cast; rw [sub_add_cancel]) u) (x : AddCircle L)) x := by
    have hd := hasDerivAt_toContinuousMap L (by linarith : 1 / 2 < s - 2)
      (by linarith : (s - 2) + 1 ≤ s - 1) u1 x
    have h2 : CircleSobolev.derivative L (by linarith : (s - 2) + 1 ≤ s - 1) u1 =
        derivIter (s := s - 2) L 2 (by push_cast; rw [sub_add_cancel]) u :=
      CircleSobolev.ext (funext fun n ↦ by simp [u1, sq, mul_smul])
    simpa only [h2] using hd
  have hconst : (fun y : ℝ ↦ inner ℂ (f y) (f y)) = fun _ ↦ (1 : ℂ) := by
    funext y; have hy : ‖f y‖ = 1 := by simpa [f, u1, derivIter_one] using harc (y : AddCircle L)
    rw [inner_self_eq_norm_sq_to_K, hy]; simp
  have hre := congrArg Complex.re ((hf.inner ℂ hf).unique (hconst ▸ hasDerivAt_const x (1 : ℂ)))
  simp only [Complex.add_re, Complex.zero_re] at hre
  rw [← inner_conj_symm _ (f x), Complex.conj_re] at hre; linarith

private lemma realRep_derivIter_eq_of_isRealPeriodic (L : ℝ) [Fact (0 < L)] {s t : ℝ} (j : ℕ)
    (hs₁ hs₂ : 1 / 2 < s) (h₁ h₂ : s + j ≤ t) {u : CircleSobolev t E₃}
    (hu : IsRealPeriodic u) (θ : AddCircle L) :
    toContinuousMap L hs₁ (derivIter L j h₁ u) θ =
      ofRealE3 (realRep L hs₂ (derivIter L j h₂ u) θ) := by
  rw [toContinuousMap_eq_ofRealE3_realRep L hs₁ (derivIter_isRealPeriodic L j h₁ hu)]

theorem sum_deriv_mul_deriv2_eq_zero (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 5 / 2 < s)
    {u : CircleSobolev s E₃} (hu : IsRealPeriodic u)
    (harc : IsArclengthPeriodicCurve L (by linarith) u) (θ : AddCircle L) :
    ∑ i : Fin 3,
      realRep L (by linarith)
          (derivIter (s := s - 1) L 1 (by push_cast; rw [sub_add_cancel]) u) θ i *
        realRep L (by linarith)
          (derivIter (s := s - 2) L 2 (by push_cast; rw [sub_add_cancel]) u) θ i = 0 := by
  have hre := re_inner_deriv_deriv2_eq_zero L hs harc θ
  rw [realRep_derivIter_eq_of_isRealPeriodic L 1 _ (by linarith) _
      (by push_cast; rw [sub_add_cancel]) hu,
    realRep_derivIter_eq_of_isRealPeriodic L 2 _ (by linarith) _
      (by push_cast; rw [sub_add_cancel]) hu,
    inner_ofRealE3, Complex.ofReal_re, PiLp.inner_apply] at hre
  simp only [RCLike.inner_apply, conj_trivial] at hre
  exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans hre

private lemma summable_cross_coeff (u v : CircleSobolev 0 E₃) :
    Summable (fun n : ℤ ↦ crossC3 (u.coeff (-n)) (v.coeff n)) ∧
      ‖∑' n : ℤ, crossC3 (u.coeff (-n)) (v.coeff n)‖ ≤ ‖u‖ * ‖v‖ := by
  have hu : HasSum (fun n : ℤ ↦ ‖u.coeff (-n)‖ ^ (2 : ℝ)) (‖u‖ ^ (2 : ℝ)) := by
    simpa [Real.rpow_two, Function.comp_def] using (Equiv.neg ℤ).hasSum_iff.2 (hasSum_norm_sq u)
  have hv : HasSum (fun n : ℤ ↦ ‖v.coeff n‖ ^ (2 : ℝ)) (‖v‖ ^ (2 : ℝ)) := by
    simpa [Real.rpow_two] using hasSum_norm_sq v
  obtain ⟨C, _, hCle, hCsum⟩ := Real.inner_le_Lp_mul_Lq_hasSum_of_nonneg
    Real.HolderConjugate.two_two (norm_nonneg u) (norm_nonneg v)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hu hv
  have hnorm : Summable fun n : ℤ ↦ ‖crossC3 (u.coeff (-n)) (v.coeff n)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_crossC3_le _ _) hCsum.summable
  refine ⟨hnorm.of_norm, ?_⟩
  calc ‖∑' n : ℤ, crossC3 (u.coeff (-n)) (v.coeff n)‖
      ≤ ∑' n : ℤ, ‖crossC3 (u.coeff (-n)) (v.coeff n)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℤ, ‖u.coeff (-n)‖ * ‖v.coeff n‖ :=
      hnorm.tsum_le_tsum (fun n ↦ norm_crossC3_le _ _) hCsum.summable
    _ = C := hCsum.tsum_eq
    _ ≤ ‖u‖ * ‖v‖ := hCle

/-- Normalized $L^2(\mathbb{T}_L)$ cross-product integral
$L \sum_{n \in \mathbb{Z}} u_{-n} \wedge v_n$ on $H^0(\mathbb{T}_L, \mathbb{C}^3)$. -/
noncomputable def l2CrossIntegral (L : ℝ) [hL : Fact (0 < L)] :
    CircleSobolev 0 E₃ →L[ℂ] CircleSobolev 0 E₃ →L[ℂ] E₃ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun u v ↦ (L : ℂ) • ∑' n : ℤ, crossC3 (u.coeff (-n)) (v.coeff n))
      (fun u₁ u₂ v ↦ by
        simp only [coeff_add, Pi.add_apply, map_add, add_apply]
        rw [(summable_cross_coeff u₁ v).1.tsum_add (summable_cross_coeff u₂ v).1, smul_add])
      (fun c u v ↦ by
        simp only [coeff_smul, Pi.smul_apply, map_smul, smul_apply]
        rw [(summable_cross_coeff u v).1.tsum_const_smul, smul_comm])
      (fun u v₁ v₂ ↦ by
        simp only [coeff_add, Pi.add_apply, map_add]
        rw [(summable_cross_coeff u v₁).1.tsum_add (summable_cross_coeff u v₂).1, smul_add])
      (fun c u v ↦ by
        simp only [coeff_smul, Pi.smul_apply, map_smul]
        rw [(summable_cross_coeff u v).1.tsum_const_smul, smul_comm]))
    L (by
      intro u v; rw [LinearMap.mk₂_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hL.out.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (summable_cross_coeff u v).2 hL.out.le)

theorem l2CrossIntegral_def (L : ℝ) [Fact (0 < L)] (u v : CircleSobolev 0 E₃) :
    l2CrossIntegral L u v = (L : ℂ) • ∑' n : ℤ, crossC3 (u.coeff (-n)) (v.coeff n) := rfl

theorem norm_l2CrossIntegral_le (L : ℝ) [hL : Fact (0 < L)] (u v : CircleSobolev 0 E₃) :
    ‖l2CrossIntegral L u v‖ ≤ L * ‖u‖ * ‖v‖ := by
  rw [l2CrossIntegral_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg hL.out.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (summable_cross_coeff u v).2 hL.out.le

theorem l2CrossIntegral_eq_intervalIntegral (L : ℝ) [hL : Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (u v : CircleSobolev s E₃) :
    l2CrossIntegral L (CircleSobolev.inclusion (show (0 : ℝ) ≤ s by linarith) u)
        (CircleSobolev.inclusion (show (0 : ℝ) ≤ s by linarith) v) =
      ∫ x in (0 : ℝ)..L, crossC3 (toContinuousMap L hs u x) (toContinuousMap L hs v x) := by
  have hc : (crossPeriodic hs u v).coeff 0 = ∑' m : ℤ, crossC3 (u.coeff (-m)) (v.coeff m) := by
    simp [coeff_crossPeriodic_apply]
  have hf := fourierCoeff_toContinuousMap L hs (crossPeriodic hs u v) 0
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ 0 0, zero_add] at hf
  rw [l2CrossIntegral_def]; simp only [coeff_inclusion, ← hc, ← hf]
  rw [← Complex.coe_smul, smul_smul, one_div, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hL.out.ne', Complex.ofReal_one, one_smul]
  exact intervalIntegral.integral_congr fun x _ ↦ by simp [toContinuousMap_crossPeriodic]

/-- Bilinear complex fluid impulse form $(u, v) \mapsto \frac{1}{2} \int_0^L u \wedge v_x\,dx$
on $H^1(\mathbb{T}_L, \mathbb{C}^3)$. -/
noncomputable def fluidImpulseBilC (L : ℝ) [hL : Fact (0 < L)] :
    CircleSobolev 1 E₃ →L[ℂ] CircleSobolev 1 E₃ →L[ℂ] E₃ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ
      (fun u v ↦ (1 / 2 : ℂ) •
        l2CrossIntegral L (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) u)
          (CircleSobolev.derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num) v))
      (fun _ _ _ ↦ by rw [map_add, map_add, add_apply, smul_add])
      (fun _ _ _ ↦ by rw [map_smul, map_smul, smul_apply, smul_comm])
      (fun _ _ _ ↦ by rw [map_add, map_add, smul_add])
      (fun _ _ _ ↦ by rw [map_smul, map_smul, smul_comm]))
    π (by
      intro u v; rw [LinearMap.mk₂_apply, norm_smul, norm_div, norm_one, Complex.norm_ofNat]
      have hinc := norm_inclusion_le (show (0 : ℝ) ≤ 1 by norm_num) u
      have hder := norm_derivative_le L (show (0 : ℝ) + 1 ≤ 1 by norm_num) v
      calc (1 / 2 : ℝ) * ‖l2CrossIntegral L
              (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) u)
              (CircleSobolev.derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num) v)‖
          ≤ (1 / 2 : ℝ) * (L * ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) u‖ *
              ‖CircleSobolev.derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num) v‖) := by
            gcongr; exact norm_l2CrossIntegral_le L _ _
        _ ≤ (1 / 2 : ℝ) * (L * ‖u‖ * (2 * π / L * ‖v‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hinc hL.out.le)
              hder (norm_nonneg _) (mul_nonneg hL.out.le (norm_nonneg _))) (by norm_num)
        _ = π * ‖u‖ * ‖v‖ := by field_simp [hL.out.ne'])

theorem fluidImpulseBilC_def (L : ℝ) [Fact (0 < L)] (u v : CircleSobolev 1 E₃) :
    fluidImpulseBilC L u v =
      (1 / 2 : ℂ) • l2CrossIntegral L (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) u)
        (CircleSobolev.derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num) v) := rfl

private theorem hasSum_fluidImpulseBilC (L : ℝ) [hL : Fact (0 < L)] (u v : CircleSobolev 1 E₃) :
    HasSum (fun n : ℤ ↦ (π * Complex.I * n : ℂ) • crossC3 (u.coeff (-n)) (v.coeff n))
      (fluidImpulseBilC L u v) := by
  have hsum := ((summable_cross_coeff
    (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) u)
    (CircleSobolev.derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num) v)).1.hasSum).const_smul
    ((1 / 2 : ℂ) * (L : ℂ))
  have heq : ((1 / 2 : ℂ) * (L : ℂ)) • ∑' n : ℤ, crossC3
        ((CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) u).coeff (-n))
        ((CircleSobolev.derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num) v).coeff n) =
      fluidImpulseBilC L u v := by rw [fluidImpulseBilC_def, l2CrossIntegral_def, smul_smul]
  rw [heq] at hsum; refine hsum.congr_fun fun n ↦ ?_
  simp only [coeff_inclusion, coeff_derivative, map_smul, smul_smul]
  congr 1; field_simp [Complex.ofReal_ne_zero.mpr hL.out.ne']

theorem fluidImpulseBilC_symm (L : ℝ) [Fact (0 < L)] (u v : CircleSobolev 1 E₃) :
    fluidImpulseBilC L u v = fluidImpulseBilC L v u := by
  have h1 := hasSum_fluidImpulseBilC L u v
  have h2 := (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_fluidImpulseBilC L v u)
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  simp only [Function.comp_def, Equiv.neg_apply, neg_neg]
  rw [crossC3_anticomm (v.coeff n) (u.coeff (-n)), smul_neg]
  simp only [Int.cast_neg, mul_neg, neg_smul, neg_neg]

/-- Complex fluid impulse functional $I(u) = \frac{1}{2} \int_0^L u \wedge u_x\,dx$. -/
noncomputable def fluidImpulseC (L : ℝ) [Fact (0 < L)] (u : CircleSobolev 1 E₃) : E₃ :=
  fluidImpulseBilC L u u

theorem fluidImpulseC_def (L : ℝ) [Fact (0 < L)] (u : CircleSobolev 1 E₃) :
    fluidImpulseC L u = fluidImpulseBilC L u u := rfl

/-- Real fluid impulse vector $\mathrm{Re}(I(u)) \in \mathbb{R}^3$. -/
noncomputable def fluidImpulse (L : ℝ) [Fact (0 < L)] (u : CircleSobolev 1 E₃) : R₃ :=
  reE3 (fluidImpulseC L u)

theorem fluidImpulse_def (L : ℝ) [Fact (0 < L)] (u : CircleSobolev 1 E₃) :
    fluidImpulse L u = reE3 (fluidImpulseC L u) := rfl

theorem hasSum_fluidImpulseC (L : ℝ) [Fact (0 < L)] (u : CircleSobolev 1 E₃) :
    HasSum (fun n : ℤ ↦ (π * Complex.I * n : ℂ) • crossC3 (u.coeff (-n)) (u.coeff n))
      (fluidImpulseC L u) := hasSum_fluidImpulseBilC L u u

theorem fluidImpulseC_eq_ofRealE3_fluidImpulse (L : ℝ) [Fact (0 < L)]
    {u : CircleSobolev 1 E₃} (hu : IsRealPeriodic u) :
    fluidImpulseC L u = ofRealE3 (fluidImpulse L u) := by
  refine eq_ofRealE3_iff_conjVec3_eq.mpr ?_
  have h1 := (hasSum_fluidImpulseC L u).mapL conjVec3.toContinuousLinearMap
  have h2 := (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_fluidImpulseC L u)
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  simp only [Function.comp_def, Equiv.neg_apply, neg_neg, ContinuousLinearEquiv.coe_coe]
  rw [conjVec3_smul, conjVec3_crossC3, ← isRealPeriodic_iff_conjVec3.mp hu n,
    ← isRealPeriodic_iff_conjVec3.mp hu (-n), neg_neg]; congr 1; simp

theorem fluidImpulseC_eq_intervalIntegral (L : ℝ) [Fact (0 < L)] (u : CircleSobolev 2 E₃) :
    fluidImpulseC L (CircleSobolev.inclusion (show (1 : ℝ) ≤ 2 by norm_num) u) =
      (1 / 2 : ℂ) • ∫ x in (0 : ℝ)..L,
        crossC3 (toContinuousMap L (by norm_num) u x)
          (toContinuousMap L (by norm_num)
            (CircleSobolev.derivative L (show (1 : ℝ) + 1 ≤ 2 by norm_num) u) x) := by
  rw [fluidImpulseC_def, fluidImpulseBilC_def]
  have hint := l2CrossIntegral_eq_intervalIntegral L (s := 1) (by norm_num)
    (CircleSobolev.inclusion (show (1 : ℝ) ≤ 2 by norm_num) u)
    (CircleSobolev.derivative L (show (1 : ℝ) + 1 ≤ 2 by norm_num) u)
  simp only [inclusion_inclusion, toContinuousMap_inclusion] at hint
  have hint' : l2CrossIntegral L (CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) u)
      (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num)
        (CircleSobolev.derivative L (show (1 : ℝ) + 1 ≤ 2 by norm_num) u)) =
      l2CrossIntegral L (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num)
        (CircleSobolev.inclusion (show (1 : ℝ) ≤ 2 by norm_num) u))
        (CircleSobolev.derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num)
          (CircleSobolev.inclusion (show (1 : ℝ) ≤ 2 by norm_num) u)) := by
    simp [inclusion_inclusion, derivative_inclusion]
  rw [← hint', hint]

theorem fluidImpulse_eq_intervalIntegral (L : ℝ) [Fact (0 < L)] (u : CircleSobolev 2 E₃) :
    fluidImpulse L (CircleSobolev.inclusion (show (1 : ℝ) ≤ 2 by norm_num) u) =
      (1 / 2 : ℝ) • reE3 (∫ x in (0 : ℝ)..L,
        crossC3 (toContinuousMap L (by norm_num) u x)
          (toContinuousMap L (by norm_num)
            (CircleSobolev.derivative L (show (1 : ℝ) + 1 ≤ 2 by norm_num) u) x)) := by
  rw [fluidImpulse_def, fluidImpulseC_eq_intervalIntegral]; ext i; simp

theorem fluidImpulse_matMulSobolevC3_of_mem_orthogonalGroup (L : ℝ) [Fact (0 < L)]
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (u : CircleSobolev 1 E₃) :
    fluidImpulse L (matMulSobolevC3 Q u) = Q.det • matMulR3 Q (fluidImpulse L u) := by
  have hC : fluidImpulseC L (matMulSobolevC3 Q u) =
      (Q.det : ℂ) • matMulC3 Q (fluidImpulseC L u) := by
    refine (hasSum_fluidImpulseC L (matMulSobolevC3 Q u)).unique
      (((hasSum_fluidImpulseC L u).mapL ((Q.det : ℂ) • matMulC3 Q)).congr_fun fun n ↦ ?_)
    simp [map_smul, crossC3_matMulC3_of_mem_orthogonalGroup hQ, mul_comm]
  rw [fluidImpulse_def, hC, Complex.coe_smul, map_smul, reE3_matMulC3, fluidImpulse_def]

theorem fluidImpulse_matMulSobolevC3 (L : ℝ) [Fact (0 < L)] {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u : CircleSobolev 1 E₃) :
    fluidImpulse L (matMulSobolevC3 Q u) = matMulR3 Q (fluidImpulse L u) := by
  have hdet : Q.det = 1 := hQ.2
  rw [fluidImpulse_matMulSobolevC3_of_mem_orthogonalGroup L hQ.1 u, hdet, one_smul]

@[simp] theorem fluidImpulse_rotate (L : ℝ) [Fact (0 < L)] (θ : AddCircle L)
    (u : CircleSobolev 1 E₃) : fluidImpulse L (CircleSobolev.rotate θ u) = fluidImpulse L u := by
  have hC : fluidImpulseC L (CircleSobolev.rotate θ u) = fluidImpulseC L u := by
    refine (hasSum_fluidImpulseC L (CircleSobolev.rotate θ u)).unique
      ((hasSum_fluidImpulseC L u).congr_fun fun n ↦ ?_)
    simp only [coeff_rotate, map_smul, smul_apply, smul_smul]; congr 1
    rw [mul_comm (AddCircle.fourier n θ) (AddCircle.fourier (-n) θ), fourier_neg_mul_fourier,
      mul_one]
  rw [fluidImpulse_def, hC, fluidImpulse_def]

private theorem fluidImpulseBilC_projZero_left (L : ℝ) [Fact (0 < L)]
    (u v : CircleSobolev 1 E₃) : fluidImpulseBilC L (projZero u) v = 0 := by
  rw [fluidImpulseBilC_symm]
  refine (hasSum_fluidImpulseBilC L v (projZero u)).unique
    ((hasSum_zero (α := E₃)).congr_fun fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn <;> simp [*]

private theorem fluidImpulseBilC_eq_zero_of_disjoint (L : ℝ) [Fact (0 < L)]
    {S₁ S₂ : Set ℤ} (hS₁ : ∀ n, n ∈ S₁ → -n ∈ S₁) (hdisj : Disjoint S₁ S₂)
    (u v : CircleSobolev 1 E₃) : fluidImpulseBilC L (projSet S₁ u) (projSet S₂ v) = 0 := by
  refine (hasSum_fluidImpulseBilC L (projSet S₁ u) (projSet S₂ v)).unique
    ((hasSum_zero (α := E₃)).congr_fun fun n ↦ ?_)
  classical
  simp only [coeff_projSet, Set.indicator_apply]
  by_cases hn : n ∈ S₂
  · simp [show -n ∉ S₁ from fun h ↦ Set.disjoint_left.mp hdisj (by simpa using hS₁ (-n) h) hn]
  · simp [hn]

theorem fluidImpulse_projZero_add_pm1 (L : ℝ) [Fact (0 < L)] (u : CircleSobolev 1 E₃) :
    fluidImpulse L (projZero u + projPm1 u) = fluidImpulse L (projPm1 u) := by
  have hC : fluidImpulseC L (projZero u + projPm1 u) = fluidImpulseC L (projPm1 u) := by
    simp only [fluidImpulseC_def, map_add, add_apply, fluidImpulseBilC_projZero_left]
    rw [fluidImpulseBilC_symm L (projPm1 u) (projZero u), fluidImpulseBilC_projZero_left]; simp
  rw [fluidImpulse_def, hC, fluidImpulse_def]

theorem fluidImpulse_eq_projPm1_add_projHigh (L : ℝ) [Fact (0 < L)] (u : CircleSobolev 1 E₃) :
    fluidImpulse L u = fluidImpulse L (projPm1 u) + fluidImpulse L (projHigh 2 u) := by
  have hdisj : Disjoint ({n : ℤ | n.natAbs ≤ 1} : Set ℤ) {n : ℤ | 2 ≤ n.natAbs} := by
    refine Set.disjoint_left.mpr fun n h1 h2 ↦ ?_; simp only [Set.mem_ofPred_eq] at h1 h2; omega
  have hC : fluidImpulseC L u = fluidImpulseC L (projPm1 u) + fluidImpulseC L (projHigh 2 u) := by
    conv_lhs => rw [← projLe1_add_projHigh_two u]
    have h0 : fluidImpulseBilC L (projLe1 u) (projHigh 2 u) = 0 :=
      fluidImpulseBilC_eq_zero_of_disjoint L (fun n (hn : n.natAbs ≤ 1) ↦ by simpa using hn)
        hdisj u u
    have h0' : fluidImpulseBilC L (projHigh 2 u) (projLe1 u) = 0 := by
      rw [fluidImpulseBilC_symm]; exact h0
    simp only [fluidImpulseC_def, map_add, add_apply, h0, h0', add_zero, zero_add]
    congr 1; rw [projLe1_eq_projZero_add_projPm1]
    simp only [map_add, add_apply, fluidImpulseBilC_projZero_left]
    rw [fluidImpulseBilC_symm L (projPm1 u) (projZero u), fluidImpulseBilC_projZero_left]; simp
  rw [fluidImpulse_def, hC, map_add, fluidImpulse_def, fluidImpulse_def]

/-- Quadratic stability bound for the fluid impulse difference in $H^1(\mathbb{T}_L)$. -/
theorem norm_fluidImpulse_sub_le (L : ℝ) [hL : Fact (0 < L)] (u v : CircleSobolev 1 E₃) :
    ‖fluidImpulse L u - fluidImpulse L v‖ ≤
      (1 / 2 : ℝ) *
        hmNorm L 1 (CircleSobolev.inclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ 1) (u - v)) *
        (hmNorm L 1 (CircleSobolev.inclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ 1) u) +
          hmNorm L 1 (CircleSobolev.inclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ 1) v)) := by
  have hdiff : fluidImpulseC L u - fluidImpulseC L v = fluidImpulseBilC L (u - v) (u + v) := by
    simp only [fluidImpulseC_def, map_sub, map_add, sub_apply]
    rw [fluidImpulseBilC_symm L v u]; abel
  have hjet (j : Fin 2) (a : CircleSobolev ((1 : ℕ) : ℝ) E₃) :
      l2Norm L (derivIter (s := (0 : ℝ)) (t := ((1 : ℕ) : ℝ)) L j.val
        (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) a) ≤
        hmNorm L 1 a := by
    have hsq : l2Norm L (derivIter (s := (0 : ℝ)) (t := ((1 : ℕ) : ℝ)) L j.val
        (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) a) ^ 2 ≤
          hmNorm L 1 a ^ 2 := by
      rw [hmNorm_sq_eq_sum]
      exact Finset.single_le_sum (f := fun k : Fin 2 ↦ l2Norm L (derivIter (s := (0 : ℝ))
        (t := ((1 : ℕ) : ℝ)) L k.val
          (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)) a) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (hmNorm_nonneg L 1 a) two_ne_zero).1 hsq
  have hl2_0 : Real.sqrt L * ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) (u - v)‖ ≤
      hmNorm L 1 (CircleSobolev.inclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ 1) (u - v)) := by
    have h := hjet 0 (CircleSobolev.inclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ 1) (u - v))
    simpa [l2Norm_def, derivIter_zero, inclusion_inclusion] using h
  have hl2_1 :
      Real.sqrt L * ‖CircleSobolev.derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num) (u + v)‖ ≤
        hmNorm L 1 (CircleSobolev.inclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ 1) (u + v)) := by
    have h := hjet 1 (CircleSobolev.inclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ 1) (u + v))
    have hder : derivIter (s := (0 : ℝ)) (t := ((1 : ℕ) : ℝ)) L (1 : Fin 2).val
        (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (1 : Fin 2).isLt))
          (CircleSobolev.inclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ 1) (u + v)) =
        CircleSobolev.derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num) (u + v) :=
      CircleSobolev.ext (funext fun n ↦ by simp)
    rw [hder, l2Norm_def] at h; exact h
  have hadd : hmNorm L 1 (CircleSobolev.inclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ 1) (u + v)) ≤
      hmNorm L 1 (CircleSobolev.inclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ 1) u) +
        hmNorm L 1 (CircleSobolev.inclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ 1) v) := by
    rw [hmNorm_def, hmNorm_def, hmNorm_def, map_add, map_add]; exact norm_add_le _ _
  let n0 := ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) (u - v)‖
  let n1 := ‖CircleSobolev.derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num) (u + v)‖
  have hLsq : (1 / 2 : ℝ) * (L * n0 * n1) =
      (1 / 2 : ℝ) * ((Real.sqrt L * n0) * (Real.sqrt L * n1)) := by
    calc (1 / 2 : ℝ) * (L * n0 * n1)
        = (1 / 2 : ℝ) * ((Real.sqrt L * Real.sqrt L) * n0 * n1) := by
          rw [Real.mul_self_sqrt hL.out.le]
      _ = (1 / 2 : ℝ) * ((Real.sqrt L * n0) * (Real.sqrt L * n1)) := by ring
  calc ‖fluidImpulse L u - fluidImpulse L v‖
      = ‖reE3 (fluidImpulseC L u - fluidImpulseC L v)‖ := by
        rw [fluidImpulse_def, fluidImpulse_def, ← map_sub]
    _ ≤ ‖fluidImpulseC L u - fluidImpulseC L v‖ := norm_reE3_le _
    _ = (1 / 2 : ℝ) * ‖l2CrossIntegral L
          (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) (u - v))
          (CircleSobolev.derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num) (u + v))‖ := by
        rw [hdiff, fluidImpulseBilC_def, norm_smul, norm_div, norm_one, Complex.norm_ofNat]
    _ ≤ (1 / 2 : ℝ) * (L * n0 * n1) := by gcongr; exact norm_l2CrossIntegral_le L _ _
    _ = (1 / 2 : ℝ) * ((Real.sqrt L * n0) * (Real.sqrt L * n1)) := hLsq
    _ ≤ (1 / 2 : ℝ) *
          (hmNorm L 1 (CircleSobolev.inclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ 1) (u - v)) *
            hmNorm L 1 (CircleSobolev.inclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ 1) (u + v))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hl2_0 hl2_1 (by positivity) (hmNorm_nonneg L 1 _))
          (by norm_num)
    _ ≤ (1 / 2 : ℝ) *
          hmNorm L 1 (CircleSobolev.inclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ 1) (u - v)) *
          (hmNorm L 1 (CircleSobolev.inclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ 1) u) +
            hmNorm L 1 (CircleSobolev.inclusion (by norm_num : ((1 : ℕ) : ℝ) ≤ 1) v)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hadd (hmNorm_nonneg L 1 _))
          (by norm_num)

/-- First Fourier mode $\frac{R}{2}(e_0 - i e_1) \in \mathbb{C}^3$ of the circular filament. -/
noncomputable def circularVecC1 (R : ℝ) : E₃ :=
  ((R / 2 : ℝ) : ℂ) • (e3CBasis 0 - Complex.I • e3CBasis 1)

theorem circularVecC1_def (R : ℝ) :
    circularVecC1 R = ((R / 2 : ℝ) : ℂ) • (e3CBasis 0 - Complex.I • e3CBasis 1) := rfl

@[simp] theorem circularVecC1_apply (R : ℝ) (i : Fin 3) :
    circularVecC1 R i = match i with
      | 0 => ((R / 2 : ℝ) : ℂ) | 1 => -(Complex.I * ((R / 2 : ℝ) : ℂ)) | 2 => 0 := by
  fin_cases i <;> simp [circularVecC1, mul_comm]

/-- Canonical circular vortex filament profile of radius $R$ in $H^s(\mathbb{T}_{2\pi R})$. -/
noncomputable def circularProfile (R s : ℝ) : CircleSobolev s E₃ :=
  CircleSobolev.single 1 (circularVecC1 R) + CircleSobolev.single (-1) (conjVec3 (circularVecC1 R))

theorem circularProfile_def (R s : ℝ) :
    circularProfile R s =
      CircleSobolev.single 1 (circularVecC1 R) +
        CircleSobolev.single (-1) (conjVec3 (circularVecC1 R)) := rfl

@[simp] theorem coeff_circularProfile (R s : ℝ) (n : ℤ) :
    (circularProfile R s).coeff n =
      if n = 1 then circularVecC1 R else if n = -1 then conjVec3 (circularVecC1 R) else 0 := by
  simp only [circularProfile, coeff_add, Pi.add_apply, coeff_single, Pi.single_apply]
  split_ifs with h1 h2 <;> simp_all

private lemma fourier_pm1_two_pi_mul (R x : ℝ) (hR : R ≠ 0) :
    AddCircle.fourier 1 (x : AddCircle (2 * π * R)) =
        Real.cos (x / R) + Real.sin (x / R) * Complex.I ∧
      AddCircle.fourier (-1) (x : AddCircle (2 * π * R)) =
        Real.cos (x / R) - Real.sin (x / R) * Complex.I := by
  have harg : 2 * π * ((1 : ℤ) : ℝ) * x / (2 * π * R) = x / R := by
    push_cast; field_simp [Real.pi_ne_zero, hR]
  exact ⟨by rw [fourier_coe_apply_eq_cos_add_sin, harg],
    by rw [fourier_neg_coe_apply_eq_cos_sub_sin, harg]⟩

private lemma toContinuousMap_single_coe (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (n : ℤ) (v : E₃) (x : ℝ) :
    toContinuousMap L hs (CircleSobolev.single n v) (x : AddCircle L) =
      AddCircle.fourier n (x : AddCircle L) • v := by simp

theorem toContinuousMap_circularProfile (R : ℝ) [hL : Fact (0 < 2 * π * R)] {s : ℝ}
    (hs : 1 / 2 < s) (x : ℝ) :
    toContinuousMap (2 * π * R) hs (circularProfile R s) (x : AddCircle (2 * π * R)) =
      ofRealE3 ((R * Real.cos (x / R)) • e3Basis 0 + (R * Real.sin (x / R)) • e3Basis 1) := by
  have hR_ne : R ≠ 0 := fun h0 ↦ by have := hL.out; simp [h0] at this
  obtain ⟨hf1, hfm1⟩ := fourier_pm1_two_pi_mul R x hR_ne
  rw [circularProfile_def, map_add, add_apply,
    toContinuousMap_single_coe, toContinuousMap_single_coe, hf1, hfm1]
  ext i; fin_cases i
  · simp [circularVecC1_apply, map_ofNat]; ring
  · simp [circularVecC1_apply, map_ofNat]; ring_nf; simp [Complex.I_sq]
  · simp

theorem isRealPeriodic_circularProfile (R s : ℝ) : IsRealPeriodic (circularProfile R s) :=
  isRealPeriodic_single_add_neg 1 (circularVecC1 R)

theorem deriv_circularProfile (R : ℝ) [hL : Fact (0 < 2 * π * R)] {s t : ℝ} (h : s + 1 ≤ t) :
    CircleSobolev.derivative (2 * π * R) h (circularProfile R t) =
      CircleSobolev.single 1 ((1 / 2 : ℂ) • (Complex.I • e3CBasis 0 + e3CBasis 1)) +
        CircleSobolev.single (-1) ((1 / 2 : ℂ) • (-Complex.I • e3CBasis 0 + e3CBasis 1)) := by
  have hRc : (R : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fun h0 ↦ by have := hL.out; simp [h0] at this)
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha : (2 * π * I * (1 : ℤ) / (2 * π * R) : ℂ) * ((R / 2 : ℝ) : ℂ) = 2⁻¹ * I := by
    push_cast; field_simp [hRc, hpi]
  have hb : (2 * π * I * (1 : ℤ) / (2 * π * R) : ℂ) * (-(I * ((R / 2 : ℝ) : ℂ))) = 2⁻¹ := by
    push_cast; field_simp [hRc, hpi]; simp [Complex.I_sq]
  have hc : (2 * π * I * (-1 : ℤ) / (2 * π * R) : ℂ) * ((R / 2 : ℝ) : ℂ) = -(2⁻¹ * I) := by
    push_cast; field_simp [hRc, hpi]
  have hd : (2 * π * I * (-1 : ℤ) / (2 * π * R) : ℂ) * (I * ((R / 2 : ℝ) : ℂ)) = 2⁻¹ := by
    push_cast; field_simp [hRc, hpi]; simp [Complex.I_sq]
  refine CircleSobolev.ext (funext fun n ↦ ?_); ext i
  rcases eq_or_ne n 1 with rfl | hn1
  · fin_cases i
    · simpa [coeff_derivative, coeff_circularProfile, circularVecC1_apply] using ha
    · simpa [coeff_derivative, coeff_circularProfile, circularVecC1_apply] using hb
    · simp
  · rcases eq_or_ne n (-1) with rfl | hnm1
    · fin_cases i
      · simpa [coeff_derivative, coeff_circularProfile, circularVecC1_apply, one_div, neg_mul,
          map_ofNat] using hc
      · simpa [coeff_derivative, coeff_circularProfile, circularVecC1_apply, one_div,
          map_ofNat] using hd
      · simp
    · simp [hn1, hnm1]

theorem deriv2_circularProfile (R : ℝ) [hL : Fact (0 < 2 * π * R)] {s t : ℝ} (h : s + 2 ≤ t) :
    derivIter (2 * π * R) 2 h (circularProfile R t) =
      (-(1 / (R : ℂ) ^ 2)) • circularProfile R s := by
  have hRc : (R : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fun h0 ↦ by have := hL.out; simp [h0] at this)
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rcases eq_or_ne n 1 with rfl | hn1
  · simp only [coeff_derivIter, coeff_circularProfile, ↓reduceIte, coeff_smul, Pi.smul_apply]
    congr 1; push_cast; field_simp [hRc, hpi]; simp [Complex.I_sq]
  · rcases eq_or_ne n (-1) with rfl | hnm1
    · simp only [coeff_derivIter, coeff_circularProfile, coeff_smul, Pi.smul_apply,
        show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte]
      congr 1; push_cast; field_simp [hRc, hpi]; simp [Complex.I_sq]
    · simp [hn1, hnm1]

theorem isArclengthPeriodicCurve_circularProfile (R : ℝ) [hL : Fact (0 < 2 * π * R)] {s : ℝ}
    (hs : 3 / 2 < s) : IsArclengthPeriodicCurve (2 * π * R) hs (circularProfile R s) := by
  have hR_ne : R ≠ 0 := fun h0 ↦ by have := hL.out; simp [h0] at this
  rw [isArclengthPeriodicCurve_iff]; intro θ; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [deriv_circularProfile R (by linarith)]
  obtain ⟨hf1, hfm1⟩ := fourier_pm1_two_pi_mul R x hR_ne
  have hval : toContinuousMap (2 * π * R) (by linarith : 1 / 2 < s - 1)
        (CircleSobolev.single 1 ((1 / 2 : ℂ) • (Complex.I • e3CBasis 0 + e3CBasis 1)) +
          CircleSobolev.single (-1) ((1 / 2 : ℂ) • (-Complex.I • e3CBasis 0 + e3CBasis 1)))
        (x : AddCircle (2 * π * R)) =
      ofRealE3 ((-Real.sin (x / R)) • e3Basis 0 + Real.cos (x / R) • e3Basis 1) := by
    rw [map_add, add_apply, toContinuousMap_single_coe, toContinuousMap_single_coe,
      hf1, hfm1]
    ext i; fin_cases i
    · simp; ring_nf; simp [Complex.I_sq]
    · simp; ring
    · simp
  rw [hval, norm_ofRealE3, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3Basis_apply,
    Fin.isValue, ite_true, ite_false, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add]
  rw [show (-Real.sin (x / R)) ^ 2 + Real.cos (x / R) ^ 2 = 1 by
    nlinarith [Real.sin_sq_add_cos_sq (x / R)]]
  norm_num

theorem matMulSobolevC3_rotZ_circularProfile (R α s : ℝ) (hR : R ≠ 0) :
    matMulSobolevC3 (rotZ α) (circularProfile R s) =
      CircleSobolev.rotate ((R * α : ℝ) : AddCircle (2 * π * R)) (circularProfile R s) := by
  have hf1 : AddCircle.fourier 1 ((R * α : ℝ) : AddCircle (2 * π * R)) =
      (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
    rw [AddCircle.fourier_coe_apply]; push_cast
    rw [show 2 * ↑π * I * 1 * (↑R * ↑α) / (2 * ↑π * ↑R) = (α : ℂ) * Complex.I by
      field_simp [Real.pi_ne_zero, hR], Complex.exp_mul_I]
  have hfm1 : AddCircle.fourier (-1) ((R * α : ℝ) : AddCircle (2 * π * R)) =
      (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I := by
    rw [AddCircle.fourier_coe_apply]; push_cast
    rw [show 2 * ↑π * I * (-1) * (↑R * ↑α) / (2 * ↑π * ↑R) = ((-α : ℝ) : ℂ) * Complex.I by
      push_cast; field_simp [Real.pi_ne_zero, hR], Complex.exp_mul_I]
    simp; ring
  refine CircleSobolev.ext (funext fun n ↦ ?_); ext i
  rcases eq_or_ne n 1 with rfl | hn1
  · fin_cases i
    · simp [rotZ_apply, Fin.sum_univ_three, hf1]; ring
    · simp [rotZ_apply, Fin.sum_univ_three, hf1]; ring_nf; simp [Complex.I_sq]; ring
    · simp [rotZ_apply, Fin.sum_univ_three]
  · rcases eq_or_ne n (-1) with rfl | hnm1
    · fin_cases i
      · simp [rotZ_apply, Fin.sum_univ_three, hfm1, map_ofNat]; ring
      · simp [rotZ_apply, Fin.sum_univ_three, hfm1, map_ofNat]; ring_nf; simp [Complex.I_sq]; ring
      · simp [rotZ_apply, Fin.sum_univ_three]
    · simp [hn1, hnm1]

theorem fluidImpulse_circularProfile (R : ℝ) [Fact (0 < 2 * π * R)] :
    fluidImpulse (2 * π * R) (circularProfile R 1) = (π * R ^ 2) • e3Basis 2 := by
  have hsum := hasSum_fluidImpulseC (2 * π * R) (circularProfile R 1)
  have hfin : ∀ n : ℤ, n ∉ ({-1, 1} : Finset ℤ) → (π * Complex.I * n : ℂ) •
      crossC3 ((circularProfile R 1).coeff (-n)) ((circularProfile R 1).coeff n) = 0 := by
    intro n hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [hn.1, hn.2]
  have hsupp : (∑' n : ℤ, (π * Complex.I * n : ℂ) •
        crossC3 ((circularProfile R 1).coeff (-n)) ((circularProfile R 1).coeff n)) =
      ((π * R ^ 2 : ℝ) : ℂ) • e3CBasis 2 := by
    rw [tsum_eq_sum hfin, Finset.sum_pair (by norm_num)]
    ext i; fin_cases i
    · simp [cross_apply, circularVecC1]
    · simp [cross_apply, circularVecC1]
    · simp [cross_apply, circularVecC1, map_ofNat]; ring_nf; simp [Complex.I_sq]
  have hC : fluidImpulseC (2 * π * R) (circularProfile R 1) = ((π * R ^ 2 : ℝ) : ℂ) • e3CBasis 2 :=
    hsum.tsum_eq.symm.trans hsupp
  rw [fluidImpulse_def, hC]; ext i; fin_cases i
  · simp
  · simp
  · simp [-Complex.ofReal_pow, -Complex.ofReal_mul]

theorem hmNorm_circularProfile_sq (R : ℝ) (hR : 0 < R) [Fact (0 < 2 * π * R)] (m : ℕ) :
    hmNorm (2 * π * R) m (circularProfile R m) ^ 2 =
      2 * π * R ^ 3 * ∑ j : Fin (m + 1), (1 / R) ^ (2 * j.val) := by
  have hsum := hasSum_hmNorm_sq (2 * π * R) m (circularProfile R m)
  have hfin : ∀ n : ℤ, n ∉ ({-1, 1} : Finset ℤ) →
      2 * π * R * (∑ j : Fin (m + 1), (2 * π * |(n : ℝ)| / (2 * π * R)) ^ (2 * j.val)) *
        ‖(circularProfile R m).coeff n‖ ^ 2 = 0 := by
    intro n hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [hn.1, hn.2]
  have hval1 : ‖circularVecC1 R‖ ^ 2 = R ^ 2 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [circularVecC1_apply]
    ring_nf; rw [sq_abs]
  have hvalm1 : ‖conjVec3 (circularVecC1 R)‖ ^ 2 = R ^ 2 / 2 := by
    rw [norm_conjVec3, hval1]
  have hpiR : 2 * π * (1 : ℝ) / (2 * π * R) = 1 / R := by field_simp [Real.pi_ne_zero, hR.ne']
  rw [← hsum.tsum_eq, tsum_eq_sum hfin, Finset.sum_pair (by norm_num)]
  simp only [coeff_circularProfile, show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte,
    abs_neg, abs_one, Int.cast_neg, Int.cast_one, hpiR, hval1, hvalm1]
  ring

theorem crossC3_deriv_deriv2_circularProfile (R : ℝ) [hL : Fact (0 < 2 * π * R)] {s t : ℝ}
    (h1 : 1 / 2 < s) (h2 : s + 1 ≤ t) (h2' : s + 2 ≤ t) (x : ℝ) :
    crossC3
      (toContinuousMap (2 * π * R) h1
        (CircleSobolev.derivative (2 * π * R) h2 (circularProfile R t)) (x : AddCircle (2 * π * R)))
      (toContinuousMap (2 * π * R) h1
        (derivIter (2 * π * R) 2 h2' (circularProfile R t)) (x : AddCircle (2 * π * R))) =
      ((1 / R : ℝ) : ℂ) • e3CBasis 2 := by
  have hR_ne : R ≠ 0 := fun h0 ↦ by have := hL.out; simp [h0] at this
  obtain ⟨hf1, hfm1⟩ := fourier_pm1_two_pi_mul R x hR_ne
  rw [deriv_circularProfile R h2, deriv2_circularProfile R h2']
  have hval2 : toContinuousMap (2 * π * R) h1 ((-(1 / (R : ℂ) ^ 2)) • circularProfile R s)
        (x : AddCircle (2 * π * R)) =
      (-(1 / (R : ℂ) ^ 2)) •
        ofRealE3 ((R * Real.cos (x / R)) • e3Basis 0 + (R * Real.sin (x / R)) • e3Basis 1) := by
    rw [(toContinuousMap (2 * π * R) h1).map_smul, smul_apply,
      toContinuousMap_circularProfile R h1 x]
  have hval1 : toContinuousMap (2 * π * R) h1
        (CircleSobolev.single 1 ((1 / 2 : ℂ) • (Complex.I • e3CBasis 0 + e3CBasis 1)) +
          CircleSobolev.single (-1) ((1 / 2 : ℂ) • (-Complex.I • e3CBasis 0 + e3CBasis 1)))
        (x : AddCircle (2 * π * R)) =
      ofRealE3 ((-Real.sin (x / R)) • e3Basis 0 + Real.cos (x / R) • e3Basis 1) := by
    rw [map_add, add_apply, toContinuousMap_single_coe, toContinuousMap_single_coe,
      hf1, hfm1]
    ext i; fin_cases i
    · simp; ring_nf; simp [Complex.I_sq]
    · simp; ring
    · simp
  have hcross : crossR3
      ((-Real.sin (x / R)) • e3Basis 0 + Real.cos (x / R) • e3Basis 1)
      ((R * Real.cos (x / R)) • e3Basis 0 + (R * Real.sin (x / R)) • e3Basis 1) =
      (-R) • e3Basis 2 := by
    ext i; fin_cases i
    · simp [cross_apply]
    · simp [cross_apply]
    · simp [cross_apply]
      linear_combination -R * Real.sin_sq_add_cos_sq (x / R)
  rw [hval1, hval2, map_smul, crossC3_ofRealE3, hcross, map_smul, ofRealE3_e3Basis,
    ← Complex.coe_smul, smul_smul]
  congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hR_ne]

end FluidImpulseAndCircle

end VortexFilament

end
