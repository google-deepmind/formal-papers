module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaSystem
public import PaperLib.Analysis.PseudodifferentialHyperbolic.SobolevOperators
public import PaperLib.Meta.Megatheorem
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.PseudodifferentialHyperbolic.FriedrichsKato
import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaMaximal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Friedrichs–Kato–Majda Symmetric Hyperbolic Systems

Linear and quasilinear Friedrichs symmetric hyperbolic systems on `CoordinateSpace d`: proved in
standard Lean axioms, system and classical `H^s` solution predicates with complete `@[simp,
grind =] _iff` APIs and
positive/negative non-tautology witnesses, base cases under standard Lean axioms (trivial and
damped linear systems,
trivial quasilinear system), (under standard Lean axioms) hypothesis-sharpness counterexamples
(Cauchy–Riemann
Hadamard instability for arbitrary horizon `T > 0` in both `H^s` and `L²`, and finite-time Riccati
ODE blow-up), and the canonical Friedrichs–Kato and Kato–Majda `megatheorem`s with their standard
`@[megatheorem_corollary]` consequences.

Constant-coefficient weighted `L²` energy coercivity, inhomogeneous Grönwall stability, and
uniqueness live in the companion module under standard Lean axioms
`PaperLib.Analysis.PseudodifferentialHyperbolic.SymmetricHyperbolicEnergy`.

## Main declarations

* `TauCeti.IsUniformLinearSymmetricHyperbolic`,
  `TauCeti.isUniformLinearSymmetricHyperbolic_iff`,
  `TauCeti.IsLinearSymmetricHyperbolicSolution`,
  `TauCeti.isLinearSymmetricHyperbolicSolution_iff`,
  `TauCeti.IsSmoothQuasilinearSymmetricHyperbolic`,
  `TauCeti.isSmoothQuasilinearSymmetricHyperbolic_iff`,
  `TauCeti.quasilinearTimeDom`, `TauCeti.sobolevVectorRep`,
  `TauCeti.IsQuasilinearSymmetricHyperbolicSolution`,
  `TauCeti.isQuasilinearSymmetricHyperbolicSolution_iff`
* `TauCeti.isUniformLinearSymmetricHyperbolic_id_zero`,
  `TauCeti.not_isUniformLinearSymmetricHyperbolic_zero`,
  `TauCeti.isLinearSymmetricHyperbolicSolution_zero`,
  `TauCeti.not_isLinearSymmetricHyperbolicSolution_const_damped`,
  `TauCeti.isSmoothQuasilinearSymmetricHyperbolic_id_zero`,
  `TauCeti.not_isSmoothQuasilinearSymmetricHyperbolic_const_one`,
  `TauCeti.isQuasilinearSymmetricHyperbolicSolution_zero`,
  `TauCeti.not_isQuasilinearSymmetricHyperbolicSolution_const_damped`
* `TauCeti.linear_symmetricHyperbolic_trivial_solution`,
  `TauCeti.linear_symmetricHyperbolic_damped_solution`,
  `TauCeti.quasilinear_trivial_global_solution`
* `TauCeti.not_linear_energy_bound_cauchyRiemann`,
  `TauCeti.exists_riccati_blowup_datum`,
  `TauCeti.not_global_quasilinear_solution_riccati`
* `TauCeti.friedrichsKato_linear_symmetricHyperbolic`,
  `TauCeti.katoMajda_quasilinear_symmetricHyperbolic`
* `TauCeti.linearSymmetricHyperbolic_existsUnique`,
  `TauCeti.linearSymmetricHyperbolic_energy_bound`,
  `TauCeti.linearSymmetricHyperbolic_eq_zero_of_zero_data`,
  `TauCeti.quasilinear_global_or_compact_escape_or_grad_unbounded`,
  `TauCeti.quasilinear_global_of_compact_and_grad_bounded`
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform TemperedDistribution Set
open BesselPotentialSpace (inclusion besselLineDerivCLM toZeroAtInftyCLM toLpₗᵢ)
open EuclideanSpace (single)
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace InnerProductSpace
  LineDeriv ContDiff ZeroAtInfty Topology

namespace TauCeti

/-! ### Algebraic and Sobolev helpers -/

section Helpers
variable {d M : ℕ}

private lemma re_dotProduct_star_one_mulVec (v : Fin M → ℂ) :
    (dotProduct (star v) ((1 : Matrix (Fin M) (Fin M) ℂ).mulVec v)).re = ∑ α, ‖v α‖ ^ 2 := by
  simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma norm_iteratedFDerivWithin_const_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Set E) (c : ℂ) (k : ℕ) (p : E) :
    ‖iteratedFDerivWithin ℝ k (fun _ : E ↦ c) s p‖ ≤ ‖c‖ := by
  cases k with
  | zero => simp [norm_iteratedFDerivWithin_zero]
  | succ k => rw [iteratedFDerivWithin_const_of_ne k.succ_ne_zero c s]; simp

private def besselToL2CLM {r : ℝ} (hr : 0 ≤ r) :
    H^{r}(CoordinateSpace d, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
  (toLpₗᵢ (CoordinateSpace d) ℂ 0 2).toLinearIsometry.toContinuousLinearMap ∘L inclusion hr

private lemma besselToL2CLM_apply {r : ℝ} (hr : 0 ≤ r) (u : H^{r}(CoordinateSpace d, ℂ)) :
    besselToL2CLM hr u = (inclusion hr u).toLp := by simp [besselToL2CLM]

private lemma besselToL2CLM_injective {r : ℝ} (hr : 0 ≤ r) :
    Function.Injective (besselToL2CLM (d := d) hr) := fun _ _ h ↦
  BesselPotentialSpace.eq_of_inclusion_toLp_ae_eq hr
    (Lp.ext_iff.mp (by simpa [besselToL2CLM_apply] using h))

private def besselCoordDerivToL2CLM {s : ℝ} (hs : 1 ≤ s) (j : Fin d) :
    H^{s}(CoordinateSpace d, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
  besselToL2CLM (sub_nonneg.mpr hs) ∘L besselLineDerivCLM s (single j (1 : ℝ))

private lemma besselCoordDerivToL2CLM_apply {s : ℝ} (hs : 1 ≤ s) (j : Fin d)
    (u : H^{s}(CoordinateSpace d, ℂ)) : besselCoordDerivToL2CLM hs j u =
      (inclusion (sub_nonneg.mpr hs) (besselLineDerivCLM s (single j (1 : ℝ)) u)).toLp := by
  simp [besselCoordDerivToL2CLM, besselToL2CLM_apply]

private lemma inclusion_inclusion_eq {s₁ s₂ s₃ : ℝ} (h₁₂ : s₁ ≤ s₂) (h₂₃ : s₂ ≤ s₃)
    (u : H^{s₃}(CoordinateSpace d, ℂ)) :
    inclusion h₁₂ (inclusion h₂₃ u) = inclusion (h₁₂.trans h₂₃) u :=
  BesselPotentialSpace.ext (by simp)

private lemma toTemperedDistribution_lp_injective
    {f g : Lp ℂ 2 (volume : Measure (CoordinateSpace d))}
    (h : (f : 𝓢'(CoordinateSpace d, ℂ)) = (g : 𝓢'(CoordinateSpace d, ℂ))) : f = g := by
  have htoD : ∀ z : Lp ℂ 2 (volume : Measure (CoordinateSpace d)),
      ((toLpₗᵢ (CoordinateSpace d) ℂ 0 2).symm z).toDistr = (z : 𝓢'(CoordinateSpace d, ℂ)) :=
    fun z ↦ by
      have hb := ((toLpₗᵢ (CoordinateSpace d) ℂ 0 2).symm z).bessel_toDistr_eq_toLp
      rwa [besselPotential_zero, ContinuousLinearMap.id_apply, ← BesselPotentialSpace.toLpₗᵢ_apply,
        LinearIsometryEquiv.apply_symm_apply] at hb
  exact (toLpₗᵢ (CoordinateSpace d) ℂ 0 2).symm.injective
    (BesselPotentialSpace.ext (by rw [htoD, htoD, h]))

private lemma besselToL2CLM_toDistr_eq {r : ℝ} (hr : 0 ≤ r) (u : H^{r}(CoordinateSpace d, ℂ)) :
    (besselToL2CLM hr u : 𝓢'(CoordinateSpace d, ℂ)) = u.toDistr := by
  rw [besselToL2CLM_apply, ← (inclusion hr u).bessel_toDistr_eq_toLp, besselPotential_zero,
    ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_inclusion]

private lemma fourier_besselCoordDerivToL2_ae_eq {s : ℝ} (hs : 1 ≤ s) (j : Fin d)
    (u : H^{s}(CoordinateSpace d, ℂ)) :
    ((𝓕 (besselCoordDerivToL2CLM hs j u) : Lp ℂ 2 volume) : _ → ℂ) =ᵐ[volume] fun ξ ↦
      2 * π * Complex.I * (⟪ξ, single j (1 : ℝ)⟫_ℝ : ℂ) *
        ((𝓕 (besselToL2CLM (zero_le_one.trans hs) u) : Lp ℂ 2 volume) : _ → ℂ) ξ := by
  simpa only [besselCoordDerivToL2CLM_apply, besselToL2CLM_apply, smul_eq_mul] using
    BesselPotentialSpace.fourier_inclusion_besselLineDerivCLM_ae_eq hs (single j (1 : ℝ)) u

private lemma coeFn_sum_smul_lp {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : ι → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    ((∑ i ∈ s, c i • f i : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) : _ → ℂ) =ᵐ[volume]
      fun x ↦ ∑ i ∈ s, c i * (f i : _ → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 volume
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ i ∈ s, c i • f i),
      Lp.coeFn_smul (c a) (f a), ih] with x hadd hsmul hih
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih, Finset.sum_insert ha]

private lemma constCoeff_ae_pde_iff_lp {s : ℝ} (hs1 : 1 ≤ s) (A₀_c : Matrix (Fin M) (Fin M) ℂ)
    (A_c : Fin d → Matrix (Fin M) (Fin M) ℂ) (B_t : Matrix (Fin M) (Fin M) ℂ)
    {U_t F_t : Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {dtU_t : Fin M → H^{s - 1}(CoordinateSpace d, ℂ)} (α : Fin M) :
    (∀ᵐ x : CoordinateSpace d ∂volume,
      (∑ β, A₀_c α β * ((inclusion (sub_nonneg.mpr hs1) (dtU_t β)).toLp : _ → ℂ) x) +
        (∑ j, ∑ β, A_c j α β * ((inclusion (sub_nonneg.mpr hs1)
          (besselLineDerivCLM s (single j (1 : ℝ)) (U_t β))).toLp : _ → ℂ) x) +
        (∑ β, B_t α β * ((inclusion (zero_le_one.trans hs1) (U_t β)).toLp : _ → ℂ) x) =
        ((inclusion (zero_le_one.trans hs1) (F_t α)).toLp : _ → ℂ) x) ↔
    (∑ β, A₀_c α β • besselToL2CLM (sub_nonneg.mpr hs1) (dtU_t β)) +
      (∑ j, ∑ β, A_c j α β • besselCoordDerivToL2CLM hs1 j (U_t β)) +
      (∑ β, B_t α β • besselToL2CLM (zero_le_one.trans hs1) (U_t β)) =
      besselToL2CLM (zero_le_one.trans hs1) (F_t α) := by
  let S₁ := ∑ β, A₀_c α β • besselToL2CLM (sub_nonneg.mpr hs1) (dtU_t β)
  let S₂j := fun j ↦ ∑ β, A_c j α β • besselCoordDerivToL2CLM hs1 j (U_t β)
  let S₂ := ∑ j, S₂j j; let S₃ := ∑ β, B_t α β • besselToL2CLM (zero_le_one.trans hs1) (U_t β)
  have hS₂ : ((S₂ : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) : _ → ℂ) =ᵐ[volume]
      fun x ↦ ∑ j, (S₂j j : _ → ℂ) x := by
    simpa only [one_smul, one_mul] using coeFn_sum_smul_lp Finset.univ (fun _ ↦ (1 : ℂ)) S₂j
  have hLHS : ((S₁ + S₂ + S₃ : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) : _ → ℂ) =ᵐ[volume]
      fun x ↦ (∑ β, A₀_c α β * ((inclusion (sub_nonneg.mpr hs1) (dtU_t β)).toLp : _ → ℂ) x) +
        (∑ j, ∑ β, A_c j α β * ((inclusion (sub_nonneg.mpr hs1)
          (besselLineDerivCLM s (single j (1 : ℝ)) (U_t β))).toLp : _ → ℂ) x) +
        (∑ β, B_t α β * ((inclusion (zero_le_one.trans hs1) (U_t β)).toLp : _ → ℂ) x) := by
    filter_upwards [Lp.coeFn_add (S₁ + S₂) S₃, Lp.coeFn_add S₁ S₂,
      coeFn_sum_smul_lp Finset.univ (fun β ↦ A₀_c α β) _, hS₂,
      eventually_all.mpr fun j ↦ coeFn_sum_smul_lp Finset.univ (fun β ↦ A_c j α β) _,
      coeFn_sum_smul_lp Finset.univ (fun β ↦ B_t α β) _] with x ha1 ha2 h1 h2 h2j h3
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, h1, h2, h3]; simp_rw [besselToL2CLM_apply]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h2j j]; simp_rw [besselCoordDerivToL2CLM_apply]
  rw [Lp.ext_iff, besselToL2CLM_apply]; exact ⟨fun h ↦ hLHS.trans h, fun h ↦ hLHS.symm.trans h⟩

private lemma exists_bump_bessel_ne_zero (d : ℕ) (s : ℝ) :
    ∃ (φ : 𝓢(CoordinateSpace d, ℂ)), φ 0 = 1 ∧
      SchwartzMap.toBesselPotentialSpaceCLM s 2 φ ≠ 0 := by
  let b : ContDiffBump (0 : CoordinateSpace d) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : 𝓢(CoordinateSpace d, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero)
    |>.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨φ, by
    rw [show φ 0 = (b 0 : ℂ) from HasCompactSupport.toSchwartzMap_toFun _ _ 0,
      b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), Complex.ofReal_one],
    fun h ↦ ?_⟩
  have htd := congrArg (fun u : H^{s}(CoordinateSpace d, ℂ) ↦ u.toDistr φ) h
  rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM, BesselPotentialSpace.toDistr_zero,
    SchwartzMap.toTemperedDistributionCLM_apply_apply volume, zero_apply,
    show (∫ x : CoordinateSpace d, φ x • φ x) = ((∫ x : CoordinateSpace d, b x ^ 2 : ℝ) : ℂ) from
      (integral_congr_ae (.of_forall fun x ↦ by
        change (b x : ℂ) * (b x : ℂ) = ((b x ^ 2 : ℝ) : ℂ); rw [sq, Complex.ofReal_mul])).trans
        (integral_ofReal (𝕜 := ℂ)), Complex.ofReal_eq_zero] at htd
  exact (integral_pos_of_integrable_nonneg_ne_zero (x := 0) (b.continuous.pow 2)
    ((b.continuous.pow 2).integrable_of_hasCompactSupport
      (by simpa only [sq] using b.hasCompactSupport.mul_right (f := fun x ↦ b x)))
    (fun x ↦ sq_nonneg (b x))
    (by simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)])).ne' htd
end Helpers

/-! ### Linear and quasilinear symmetric hyperbolic predicates -/

/-- Uniformly coercive smooth linear Friedrichs symmetric hyperbolic system `(A₀, A, B)` on
`[0, T] × ℝ^d` with coercivity bounds `0 < c₀ ≤ C₀`. -/
def IsUniformLinearSymmetricHyperbolic {d M : ℕ} (T c₀ C₀ : ℝ)
    (A₀ : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ)
    (A : Fin d → ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ)
    (B : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  0 < T ∧ 0 < c₀ ∧ c₀ ≤ C₀ ∧ (∀ t ∈ Icc 0 T, ∀ x, (A₀ t x).IsHermitian) ∧
  (∀ j t, t ∈ Icc 0 T → ∀ x, (A j t x).IsHermitian) ∧
  (∀ t ∈ Icc 0 T, ∀ (x : CoordinateSpace d) (v : Fin M → ℂ),
    c₀ * (∑ α, ‖v α‖ ^ 2) ≤ (dotProduct (star v) ((A₀ t x).mulVec v)).re ∧
    (dotProduct (star v) ((A₀ t x).mulVec v)).re ≤ C₀ * (∑ α, ‖v α‖ ^ 2)) ∧
  (∀ α β, ContDiffOn ℝ ∞ (fun p : ℝ × _ ↦ A₀ p.1 p.2 α β) (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × _ ↦ B p.1 p.2 α β) (Icc 0 T ×ˢ univ) ∧
    ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × _ ↦ A j p.1 p.2 α β) (Icc 0 T ×ˢ univ)) ∧
  (∀ k : ℕ, ∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ t ∈ Icc 0 T, ∀ x α β,
    ‖iteratedFDerivWithin ℝ k (fun p : ℝ × _ ↦ A₀ p.1 p.2 α β) (Icc 0 T ×ˢ univ) (t, x)‖ ≤ M_k ∧
    ‖iteratedFDerivWithin ℝ k (fun p : ℝ × _ ↦ B p.1 p.2 α β) (Icc 0 T ×ˢ univ) (t, x)‖ ≤ M_k ∧
    ∀ j, ‖iteratedFDerivWithin ℝ k (fun p : ℝ × _ ↦ A j p.1 p.2 α β) (Icc 0 T ×ˢ univ) (t, x)‖
      ≤ M_k)

/-- Classical `H^s(ℝ^d, ℂ)^M` (`s ≥ 1`) solution `U` of `A₀ ∂_t U + ∑_j A_j ∂_j U + B U = F`
on `[0, T]` with initial datum `U 0 = U₀`. -/
def IsLinearSymmetricHyperbolicSolution {d M : ℕ} (T s : ℝ)
    (A₀ : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ)
    (A : Fin d → ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ)
    (B : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ)
    (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)) (F U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    Prop :=
  ∃ (hs : 1 ≤ s) (dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
    ContinuousOn U (Icc 0 T) ∧ ContinuousOn dtU (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, ∀ α, HasDerivWithinAt
      (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α)) (dtU t α) (Icc 0 T) t) ∧
    U 0 = U₀ ∧ ∀ t ∈ Icc 0 T, ∀ α, ∀ᵐ x : CoordinateSpace d ∂volume,
      (∑ β, A₀ t x α β * ((inclusion (sub_nonneg.mpr hs) (dtU t β)).toLp : _ → ℂ) x) +
        (∑ j, ∑ β, A j t x α β * ((inclusion (sub_nonneg.mpr hs)
          (besselLineDerivCLM s (single j (1 : ℝ)) (U t β))).toLp : _ → ℂ) x) +
        (∑ β, B t x α β * ((inclusion (zero_le_one.trans hs) (U t β)).toLp : _ → ℂ) x) =
        ((inclusion (zero_le_one.trans hs) (F t α)).toLp : _ → ℂ) x

/-- Half-open lifespan `[0, T^*) := {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T^*}`. -/
def quasilinearTimeDom (Tstar : WithTop ℝ) : Set ℝ := {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tstar}

/-- Set-level unfolding of `TauCeti.quasilinearTimeDom`. -/
theorem quasilinearTimeDom_def (Tstar : WithTop ℝ) :
    quasilinearTimeDom Tstar = {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tstar} := by rfl

/-- Membership characterization for `TauCeti.quasilinearTimeDom`. -/
@[simp, grind =]
theorem mem_quasilinearTimeDom_iff {Tstar : WithTop ℝ} {t : ℝ} :
    t ∈ quasilinearTimeDom Tstar ↔ 0 ≤ t ∧ (t : WithTop ℝ) < Tstar := by rfl

/-- Continuous vector-valued Sobolev representative `ℝ^d → ℂ^M` of `U : Fin M → H^s` (`s > d/2`). -/
def sobolevVectorRep {d M : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) (x : CoordinateSpace d) (α : Fin M) : ℂ :=
  toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith) (U α) x

/-- Function-level unfolding of `TauCeti.sobolevVectorRep`. -/
theorem sobolevVectorRep_def {d M : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) : sobolevVectorRep hs U = fun x α ↦
      toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith) (U α) x := by rfl

/-- Componentwise evaluation of `TauCeti.sobolevVectorRep`. -/
@[simp, grind =]
theorem sobolevVectorRep_apply {d M : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) (x : CoordinateSpace d) (α : Fin M) :
    sobolevVectorRep hs U x α =
      toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith) (U α) x := by rfl

/-- Classical `H^s(ℝ^d, ℂ)^M` (`s > d / 2 + 1`) solution `U` on `quasilinearTimeDom Tstar` of
`𝒜₀(u) ∂_t u + ∑_j 𝒜_j(u) ∂_j u = ℱ(u)` with state domain `𝒪` and initial datum `U 0 = U₀`. -/
def IsQuasilinearSymmetricHyperbolicSolution {d M : ℕ} (Tstar : WithTop ℝ) (s : ℝ)
    (𝒪 : Set (Fin M → ℂ)) (𝒜₀ : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ)
    (𝒜 : Fin d → (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ) (ℱ : (Fin M → ℂ) → (Fin M → ℂ))
    (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)) (U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    Prop :=
  ∃ (hs : (d : ℝ) / 2 + 1 < s) (dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
    (0 : WithTop ℝ) < Tstar ∧ ContinuousOn U (quasilinearTimeDom Tstar) ∧
    ContinuousOn dtU (quasilinearTimeDom Tstar) ∧
    (∀ t ∈ quasilinearTimeDom Tstar, ∀ α, HasDerivWithinAt
      (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α))
      (dtU t α) (quasilinearTimeDom Tstar) t) ∧ U 0 = U₀ ∧
    ContDiffOn ℝ 1 (Function.uncurry fun t ↦ sobolevVectorRep (by linarith) (U t))
      (quasilinearTimeDom Tstar ×ˢ univ) ∧
    (∀ t ∈ quasilinearTimeDom Tstar, ∀ x, sobolevVectorRep (by linarith) (U t) x ∈ 𝒪 ∧
      DifferentiableAt ℝ (sobolevVectorRep (by linarith) (U t)) x ∧
      ∀ α, HasDerivWithinAt (fun τ ↦ sobolevVectorRep (by linarith) (U τ) x α)
        (sobolevVectorRep (by linarith) (dtU t) x α) (quasilinearTimeDom Tstar) t) ∧
    ∀ t ∈ quasilinearTimeDom Tstar, ∀ x α,
      (∑ β, 𝒜₀ (sobolevVectorRep (by linarith) (U t) x) α β *
          sobolevVectorRep (by linarith) (dtU t) x β) +
        (∑ j, ∑ β, 𝒜 j (sobolevVectorRep (by linarith) (U t) x) α β *
          fderiv ℝ (fun y ↦ sobolevVectorRep (by linarith) (U t) y β) x (single j (1 : ℝ))) =
        ℱ (sobolevVectorRep (by linarith) (U t) x) α

section PredAPI
variable {d M : ℕ} {T c₀ C₀ s : ℝ} {Tstar : WithTop ℝ}
  {A₀ : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
  {A : Fin d → ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
  {B : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
  {U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)} {F U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
  {𝒪 : Set (Fin M → ℂ)} {𝒜₀ : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ}
  {𝒜 : Fin d → (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ} {ℱ : (Fin M → ℂ) → (Fin M → ℂ)}

/-- Definitional characterization of `TauCeti.IsUniformLinearSymmetricHyperbolic`. -/
@[simp, grind =]
theorem isUniformLinearSymmetricHyperbolic_iff :
    IsUniformLinearSymmetricHyperbolic T c₀ C₀ A₀ A B ↔
  0 < T ∧ 0 < c₀ ∧ c₀ ≤ C₀ ∧ (∀ t ∈ Icc 0 T, ∀ x, (A₀ t x).IsHermitian) ∧
  (∀ j t, t ∈ Icc 0 T → ∀ x, (A j t x).IsHermitian) ∧
  (∀ t ∈ Icc 0 T, ∀ (x : CoordinateSpace d) (v : Fin M → ℂ),
    c₀ * (∑ α, ‖v α‖ ^ 2) ≤ (dotProduct (star v) ((A₀ t x).mulVec v)).re ∧
    (dotProduct (star v) ((A₀ t x).mulVec v)).re ≤ C₀ * (∑ α, ‖v α‖ ^ 2)) ∧
  (∀ α β, ContDiffOn ℝ ∞ (fun p : ℝ × _ ↦ A₀ p.1 p.2 α β) (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × _ ↦ B p.1 p.2 α β) (Icc 0 T ×ˢ univ) ∧
    ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × _ ↦ A j p.1 p.2 α β) (Icc 0 T ×ˢ univ)) ∧
  (∀ k : ℕ, ∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ t ∈ Icc 0 T, ∀ x α β,
    ‖iteratedFDerivWithin ℝ k (fun p : ℝ × _ ↦ A₀ p.1 p.2 α β) (Icc 0 T ×ˢ univ) (t, x)‖ ≤ M_k ∧
    ‖iteratedFDerivWithin ℝ k (fun p : ℝ × _ ↦ B p.1 p.2 α β) (Icc 0 T ×ˢ univ) (t, x)‖ ≤ M_k ∧
    ∀ j, ‖iteratedFDerivWithin ℝ k (fun p : ℝ × _ ↦ A j p.1 p.2 α β) (Icc 0 T ×ˢ univ) (t, x)‖
      ≤ M_k) := by rfl

/-- Definitional characterization of `TauCeti.IsLinearSymmetricHyperbolicSolution`. -/
@[simp, grind =]
theorem isLinearSymmetricHyperbolicSolution_iff :
    IsLinearSymmetricHyperbolicSolution T s A₀ A B U₀ F U ↔
  ∃ (hs : 1 ≤ s) (dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
    ContinuousOn U (Icc 0 T) ∧ ContinuousOn dtU (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, ∀ α, HasDerivWithinAt
      (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α)) (dtU t α) (Icc 0 T) t) ∧
    U 0 = U₀ ∧ ∀ t ∈ Icc 0 T, ∀ α, ∀ᵐ x : CoordinateSpace d ∂volume,
      (∑ β, A₀ t x α β * ((inclusion (sub_nonneg.mpr hs) (dtU t β)).toLp : _ → ℂ) x) +
        (∑ j, ∑ β, A j t x α β * ((inclusion (sub_nonneg.mpr hs)
          (besselLineDerivCLM s (single j (1 : ℝ)) (U t β))).toLp : _ → ℂ) x) +
        (∑ β, B t x α β * ((inclusion (zero_le_one.trans hs) (U t β)).toLp : _ → ℂ) x) =
        ((inclusion (zero_le_one.trans hs) (F t α)).toLp : _ → ℂ) x := by rfl

/-- Definitional characterization of `TauCeti.IsSmoothQuasilinearSymmetricHyperbolic`. -/
@[simp, grind =]
theorem isSmoothQuasilinearSymmetricHyperbolic_iff :
    IsSmoothQuasilinearSymmetricHyperbolic 𝒪 𝒜₀ 𝒜 ℱ ↔
  IsOpen 𝒪 ∧ (0 : Fin M → ℂ) ∈ 𝒪 ∧ (∀ α β, ContDiffOn ℝ ∞ (fun w ↦ 𝒜₀ w α β) 𝒪) ∧
  (∀ j α β, ContDiffOn ℝ ∞ (fun w ↦ 𝒜 j w α β) 𝒪) ∧ ContDiffOn ℝ ∞ ℱ 𝒪 ∧ ℱ 0 = 0 ∧
  ∀ w ∈ 𝒪, (𝒜₀ w).IsHermitian ∧ (∀ j, (𝒜 j w).IsHermitian) ∧
    ∀ v : Fin M → ℂ, v ≠ 0 → 0 < (dotProduct (star v) ((𝒜₀ w).mulVec v)).re := by rfl

/-- Definitional characterization of `TauCeti.IsQuasilinearSymmetricHyperbolicSolution`. -/
@[simp, grind =]
theorem isQuasilinearSymmetricHyperbolicSolution_iff :
    IsQuasilinearSymmetricHyperbolicSolution Tstar s 𝒪 𝒜₀ 𝒜 ℱ U₀ U ↔
  ∃ (hs : (d : ℝ) / 2 + 1 < s) (dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
    (0 : WithTop ℝ) < Tstar ∧ ContinuousOn U (quasilinearTimeDom Tstar) ∧
    ContinuousOn dtU (quasilinearTimeDom Tstar) ∧
    (∀ t ∈ quasilinearTimeDom Tstar, ∀ α, HasDerivWithinAt
      (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α))
      (dtU t α) (quasilinearTimeDom Tstar) t) ∧ U 0 = U₀ ∧
    ContDiffOn ℝ 1 (Function.uncurry fun t ↦ sobolevVectorRep (by linarith) (U t))
      (quasilinearTimeDom Tstar ×ˢ univ) ∧
    (∀ t ∈ quasilinearTimeDom Tstar, ∀ x, sobolevVectorRep (by linarith) (U t) x ∈ 𝒪 ∧
      DifferentiableAt ℝ (sobolevVectorRep (by linarith) (U t)) x ∧
      ∀ α, HasDerivWithinAt (fun τ ↦ sobolevVectorRep (by linarith) (U τ) x α)
        (sobolevVectorRep (by linarith) (dtU t) x α) (quasilinearTimeDom Tstar) t) ∧
    ∀ t ∈ quasilinearTimeDom Tstar, ∀ x α,
      (∑ β, 𝒜₀ (sobolevVectorRep (by linarith) (U t) x) α β *
          sobolevVectorRep (by linarith) (dtU t) x β) +
        (∑ j, ∑ β, 𝒜 j (sobolevVectorRep (by linarith) (U t) x) α β *
          fderiv ℝ (fun y ↦ sobolevVectorRep (by linarith) (U t) y β) x (single j (1 : ℝ))) =
        ℱ (sobolevVectorRep (by linarith) (U t) x) α := by rfl

private lemma isUniformLinearSymmetricHyperbolic_const_one (hT : 0 < T)
    (B_c : Matrix (Fin M) (Fin M) ℂ) (hB : ∀ α β, ‖B_c α β‖ ≤ 1) :
    IsUniformLinearSymmetricHyperbolic T 1 1 (fun _ (_ : CoordinateSpace d) ↦ 1)
      (fun _ _ _ ↦ 0) (fun _ _ ↦ B_c) :=
  ⟨hT, zero_lt_one, le_rfl, fun _ _ _ ↦ Matrix.isHermitian_one,
    fun _ _ _ _ ↦ Matrix.isHermitian_zero,
    fun _ _ _ v ↦ by rw [re_dotProduct_star_one_mulVec, one_mul]; exact ⟨le_rfl, le_rfl⟩,
    fun _ _ ↦ ⟨contDiffOn_const, contDiffOn_const, fun _ ↦ contDiffOn_const⟩,
    fun k ↦ ⟨1, zero_le_one, fun t _ x α β ↦
      ⟨(norm_iteratedFDerivWithin_const_le _ _ k (t, x)).trans
        (by by_cases h : α = β <;> simp [Matrix.one_apply, h]),
      (norm_iteratedFDerivWithin_const_le _ _ k (t, x)).trans (hB α β),
      fun _ ↦ (norm_iteratedFDerivWithin_const_le _ 0 k (t, x)).trans (by simp)⟩⟩⟩

/-- Non-vacuity witness: `(A₀ = 1, A = 0, B = 0)` is uniformly symmetric hyperbolic on `[0, T]`. -/
theorem isUniformLinearSymmetricHyperbolic_id_zero (hT : 0 < T) :
    IsUniformLinearSymmetricHyperbolic T 1 1
      (fun _ (_ : CoordinateSpace d) ↦ (1 : Matrix (Fin M) (Fin M) ℂ))
      (fun _ _ _ ↦ (0 : Matrix (Fin M) (Fin M) ℂ)) (fun _ _ ↦ (0 : Matrix (Fin M) (Fin M) ℂ)) :=
  isUniformLinearSymmetricHyperbolic_const_one hT 0 (fun _ _ ↦ by simp)

/-- Non-tautology witness: `A₀ = 0` fails `IsUniformLinearSymmetricHyperbolic` for `M ≥ 1`. -/
theorem not_isUniformLinearSymmetricHyperbolic_zero (d M : ℕ) [NeZero M] (T c₀ C₀ : ℝ) :
    ¬ IsUniformLinearSymmetricHyperbolic T c₀ C₀
      (fun _ (_ : CoordinateSpace d) ↦ (0 : Matrix (Fin M) (Fin M) ℂ))
      (fun _ _ _ ↦ (0 : Matrix (Fin M) (Fin M) ℂ)) (fun _ _ ↦ (0 : Matrix (Fin M) (Fin M) ℂ)) := by
  rintro ⟨hT, hc₀, _, _, _, hcoerc, _, _⟩; let i₀ : Fin M := ⟨0, NeZero.pos M⟩
  have hb := (hcoerc 0 ⟨le_rfl, hT.le⟩ 0 (fun α ↦ if α = i₀ then 1 else 0)).1
  have hsum : (∑ α : Fin M, ‖(if α = i₀ then (1 : ℂ) else 0)‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single i₀ (fun _ _ h ↦ by simp [h]) (by simp)]; simp
  simp only [Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, hsum, mul_one] at hb; linarith

/-- Non-vacuity witness: `U ≡ 0` solves every homogeneous linear system with zero initial data. -/
theorem isLinearSymmetricHyperbolicSolution_zero (hs : 1 ≤ s)
    (A₀ : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ)
    (A : Fin d → ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ)
    (B : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ) :
    IsLinearSymmetricHyperbolicSolution T s A₀ A B 0 0 0 :=
  ⟨hs, 0, continuousOn_const, continuousOn_const, fun t _ _ ↦ by
      simpa using hasDerivWithinAt_const t (Icc 0 T) (0 : H^{s - 1}(CoordinateSpace d, ℂ)),
    rfl, fun _ _ _ ↦ (Lp.coeFn_zero ℂ 2 (volume : Measure (CoordinateSpace d))).mono fun _ _ ↦ by
      simp [BesselPotentialSpace.toLp_zero]⟩

/-- Non-tautology witness: a nonzero constant-in-time profile fails `∂_t U + U = 0`. -/
theorem not_isLinearSymmetricHyperbolicSolution_const_damped (d M : ℕ) [NeZero M] (hs : 1 ≤ s) :
    ∃ U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ), U₀ ≠ 0 ∧
      ¬ IsLinearSymmetricHyperbolicSolution 1 s
          (fun _ (_ : CoordinateSpace d) ↦ (1 : Matrix (Fin M) (Fin M) ℂ))
          (fun _ _ _ ↦ (0 : Matrix (Fin M) (Fin M) ℂ))
          (fun _ _ ↦ (1 : Matrix (Fin M) (Fin M) ℂ)) U₀ 0 (fun _ ↦ U₀) := by
  obtain ⟨φ, _, hu₀_ne⟩ := exists_bump_bessel_ne_zero d s; let i₀ : Fin M := ⟨0, NeZero.pos M⟩
  let U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ) :=
    fun α ↦ if α = i₀ then SchwartzMap.toBesselPotentialSpaceCLM s 2 φ else 0
  refine ⟨U₀, fun h ↦ hu₀_ne (by simpa [U₀] using congrFun h i₀), ?_⟩
  rintro ⟨_, dtU, _, _, hD, _, hPDE⟩; have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hdt0 : ∀ β, dtU 0 β = 0 := fun β ↦
    ((hD 0 ht0 β).derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ht0)).symm.trans
      ((hasDerivWithinAt_const 0 _ _).derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ht0))
  have hlp := (constCoeff_ae_pde_iff_lp hs 1 (fun _ ↦ 0) 1 i₀).mp (hPDE 0 ht0 i₀)
  simp only [hdt0, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, add_zero,
    Pi.zero_apply, map_zero, smul_zero] at hlp
  rw [Finset.sum_eq_single i₀ (fun _ _ h ↦ by simp [Matrix.one_apply_ne' h]) (by simp)] at hlp
  simp only [Matrix.one_apply_eq, one_smul, U₀, ↓reduceIte] at hlp
  exact hu₀_ne (besselToL2CLM_injective (zero_le_one.trans hs) (hlp.trans (map_zero _).symm))

/-- Non-vacuity witness: `(𝒪 = univ, 𝒜₀ = 1, 𝒜 = 0, ℱ = 0)` is smooth quasilinear hyperbolic. -/
theorem isSmoothQuasilinearSymmetricHyperbolic_id_zero (d M : ℕ) :
    IsSmoothQuasilinearSymmetricHyperbolic (univ : Set (Fin M → ℂ))
      (fun _ ↦ (1 : Matrix (Fin M) (Fin M) ℂ))
      (fun (_ : Fin d) _ ↦ (0 : Matrix (Fin M) (Fin M) ℂ)) (fun _ ↦ 0) :=
  ⟨isOpen_univ, mem_univ _, fun _ _ ↦ contDiffOn_const, fun _ _ _ ↦ contDiffOn_const,
    contDiffOn_const, rfl, fun _ _ ↦ ⟨Matrix.isHermitian_one, fun _ ↦ Matrix.isHermitian_zero,
      fun v hv ↦ by
        rw [re_dotProduct_star_one_mulVec]; obtain ⟨α, hα⟩ := Function.ne_iff.mp hv
        exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hα) 2)
          (Finset.single_le_sum (fun β _ ↦ sq_nonneg ‖v β‖) (Finset.mem_univ α))⟩⟩

/-- Non-tautology witness: nonzero reaction `ℱ ≡ 1` at `0` fails quasilinear hyperbolicity. -/
theorem not_isSmoothQuasilinearSymmetricHyperbolic_const_one (d M : ℕ) [NeZero M] :
    ¬ IsSmoothQuasilinearSymmetricHyperbolic (univ : Set (Fin M → ℂ))
      (fun _ ↦ (1 : Matrix (Fin M) (Fin M) ℂ))
      (fun (_ : Fin d) _ ↦ (0 : Matrix (Fin M) (Fin M) ℂ)) (fun _ _ ↦ 1) := by
  rintro ⟨_, _, _, _, _, h0, _⟩; exact one_ne_zero (congrFun h0 ⟨0, NeZero.pos M⟩)

/-- **standard Lean axioms Quasilinear Base Case 1**: for every smooth quasilinear symmetric
hyperbolic system
`(𝒜₀, 𝒜, ℱ)` on `𝒪` and `s > d / 2 + 1`, `U ≡ 0` is a global (`T^* = ⊤`) classical solution. -/
theorem isQuasilinearSymmetricHyperbolicSolution_zero
    (hSys : IsSmoothQuasilinearSymmetricHyperbolic 𝒪 𝒜₀ 𝒜 ℱ) (hs : (d : ℝ) / 2 + 1 < s) :
    IsQuasilinearSymmetricHyperbolicSolution ⊤ s 𝒪 𝒜₀ 𝒜 ℱ 0 0 := by
  have hrep0 : sobolevVectorRep (d := d) (M := M) (by linarith : (d : ℝ) / 2 < s) 0 = 0 := by
    ext x α; simp [sobolevVectorRep_apply]
  have hunc0 : (Function.uncurry fun t ↦ sobolevVectorRep (by linarith : (d : ℝ) / 2 < s)
      ((0 : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)) t)) = fun _ ↦ 0 := by
    ext ⟨t, x⟩ α; simp [sobolevVectorRep_apply]
  exact ⟨hs, 0, WithTop.coe_lt_top (0 : ℝ), continuousOn_const, continuousOn_const, fun t _ _ ↦ by
      simpa using hasDerivWithinAt_const t (quasilinearTimeDom ⊤)
        (0 : H^{s - 1}(CoordinateSpace d, ℂ)),
    rfl, hunc0 ▸ contDiffOn_const, fun t _ x ↦ ⟨by simpa [hrep0] using hSys.2.1,
      by simp only [Pi.zero_apply, hrep0]; exact differentiableAt_const _, fun α ↦ by
        simpa [sobolevVectorRep_apply] using hasDerivWithinAt_const t (quasilinearTimeDom ⊤) 0⟩,
    fun _ _ _ _ ↦ by simp [sobolevVectorRep_apply, hrep0, hSys.2.2.2.2.2.1]⟩

/-- Non-tautology witness: a nonzero constant-in-time profile fails `∂_t u = -u`. -/
theorem not_isQuasilinearSymmetricHyperbolicSolution_const_damped (d M : ℕ) [NeZero M]
    (hs : (d : ℝ) / 2 + 1 < s) :
    ∃ (𝒜₀ : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ)
      (𝒜 : Fin d → (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ)
      (ℱ : (Fin M → ℂ) → (Fin M → ℂ)) (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)),
      IsSmoothQuasilinearSymmetricHyperbolic univ 𝒜₀ 𝒜 ℱ ∧ U₀ ≠ 0 ∧
      ¬ IsQuasilinearSymmetricHyperbolicSolution (1 : WithTop ℝ) s univ 𝒜₀ 𝒜 ℱ U₀ (fun _ ↦ U₀) := by
  have h0 := isSmoothQuasilinearSymmetricHyperbolic_id_zero d M
  obtain ⟨φ, hφ0, hu₀_ne⟩ := exists_bump_bessel_ne_zero d s
  let u₀ := SchwartzMap.toBesselPotentialSpaceCLM s 2 φ; let i₀ : Fin M := ⟨0, NeZero.pos M⟩
  let U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ) := fun α ↦ if α = i₀ then u₀ else 0
  refine ⟨fun _ ↦ 1, fun _ _ ↦ 0, fun w ↦ -w, U₀,
    ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, contDiffOn_id.neg, neg_zero, h0.2.2.2.2.2.2⟩,
    fun h ↦ hu₀_ne (by simpa [U₀] using congrFun h i₀), ?_⟩
  rintro ⟨_, dtU, _, _, _, hD, _, _, _, hPDE⟩
  have hdom : quasilinearTimeDom (1 : WithTop ℝ) = Ico (0 : ℝ) 1 := by
    ext t; simp [quasilinearTimeDom]
  have ht0 : (0 : ℝ) ∈ quasilinearTimeDom (1 : WithTop ℝ) := hdom ▸ ⟨le_rfl, zero_lt_one⟩
  have hud : UniqueDiffWithinAt ℝ (quasilinearTimeDom (1 : WithTop ℝ)) 0 :=
    hdom ▸ uniqueDiffOn_Ico 0 1 0 ⟨le_rfl, zero_lt_one⟩
  have hdt0 : ∀ β, dtU 0 β = 0 := fun β ↦
    ((hD 0 ht0 β).derivWithin hud).symm.trans ((hasDerivWithinAt_const 0 _ _).derivWithin hud)
  have hp := hPDE 0 ht0 0 i₀
  have hsum0 : (∑ β : Fin M, (1 : Matrix (Fin M) (Fin M) ℂ) i₀ β *
      sobolevVectorRep (by linarith) (dtU 0) 0 β) = 0 :=
    Finset.sum_eq_zero fun β _ ↦ by simp [sobolevVectorRep_apply, hdt0 β]
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Pi.neg_apply,
    hsum0, zero_eq_neg] at hp
  have hu₀_val : toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith) u₀ 0 = 1 := by
    rw [BesselPotentialSpace.toZeroAtInftyCLM_toBesselPotentialSpaceCLM]; exact hφ0
  simp [sobolevVectorRep_apply, U₀, hu₀_val] at hp
end PredAPI

/-! ### Base cases (under standard Lean axioms) -/

/-- **standard Lean axioms Linear Base Case 1**: `∂_t U = 0` (`A₀ = 1, A = 0, B = 0, F = 0`) is
uniformly
symmetric hyperbolic and yields `U(t) = U₀` with exact `H^s` energy conservation. -/
theorem linear_symmetricHyperbolic_trivial_solution {d M : ℕ} {T s : ℝ} (hT : 0 < T) (hs : 1 ≤ s)
    (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    IsUniformLinearSymmetricHyperbolic T 1 1
        (fun _ (_ : CoordinateSpace d) ↦ (1 : Matrix (Fin M) (Fin M) ℂ))
        (fun _ _ _ ↦ (0 : Matrix (Fin M) (Fin M) ℂ)) (fun _ _ ↦ (0 : Matrix (Fin M) (Fin M) ℂ)) ∧
      IsLinearSymmetricHyperbolicSolution T s
        (fun _ (_ : CoordinateSpace d) ↦ (1 : Matrix (Fin M) (Fin M) ℂ))
        (fun _ _ _ ↦ (0 : Matrix (Fin M) (Fin M) ℂ))
        (fun _ _ ↦ (0 : Matrix (Fin M) (Fin M) ℂ)) U₀ 0 (fun _ ↦ U₀) ∧
      ∀ t ∈ Icc 0 T, (∑ α, ‖(fun _ ↦ U₀) t α‖ ^ 2) = ∑ α, ‖U₀ α‖ ^ 2 := by
  refine ⟨isUniformLinearSymmetricHyperbolic_id_zero hT,
    ⟨hs, 0, continuousOn_const, continuousOn_const, fun t _ α ↦ by
      simpa using hasDerivWithinAt_const t (Icc 0 T) (inclusion (sub_le_self s zero_le_one) (U₀ α)),
      rfl, fun _ _ _ ↦ (Lp.coeFn_zero ℂ 2 (volume : Measure (CoordinateSpace d))).mono fun _ _ ↦ by
        simp [BesselPotentialSpace.toLp_zero]⟩, fun _ _ ↦ rfl⟩

/-- **standard Lean axioms Linear Base Case 2**: `∂_t U + U = 0` (`A₀ = 1, A = 0, B = 1, F =
0`) is uniformly
symmetric hyperbolic and yields `U(t) = e^{-t} U₀` with exact exponential `H^s` decay. -/
theorem linear_symmetricHyperbolic_damped_solution {d M : ℕ} {T s : ℝ} (hT : 0 < T) (hs : 1 ≤ s)
    (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    IsUniformLinearSymmetricHyperbolic T 1 1
        (fun _ (_ : CoordinateSpace d) ↦ (1 : Matrix (Fin M) (Fin M) ℂ))
        (fun _ _ _ ↦ (0 : Matrix (Fin M) (Fin M) ℂ)) (fun _ _ ↦ (1 : Matrix (Fin M) (Fin M) ℂ)) ∧
      IsLinearSymmetricHyperbolicSolution T s
        (fun _ (_ : CoordinateSpace d) ↦ (1 : Matrix (Fin M) (Fin M) ℂ))
        (fun _ _ _ ↦ (0 : Matrix (Fin M) (Fin M) ℂ)) (fun _ _ ↦ (1 : Matrix (Fin M) (Fin M) ℂ))
        U₀ 0 (fun t α ↦ ((exp (-t) : ℝ) : ℂ) • U₀ α) ∧
      ∀ t ∈ Icc 0 T, (∑ α, ‖((exp (-t) : ℝ) : ℂ) • U₀ α‖ ^ 2) = exp (-2 * t) * ∑ α, ‖U₀ α‖ ^ 2 := by
  let dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun t α ↦
    ((-exp (-t) : ℝ) : ℂ) • inclusion (sub_le_self s zero_le_one) (U₀ α)
  refine ⟨isUniformLinearSymmetricHyperbolic_const_one (d := d) hT 1 fun α β ↦ by
      by_cases h : α = β <;> simp [Matrix.one_apply, h],
    ⟨hs, dtU, continuousOn_pi.mpr fun _ ↦ ((Complex.continuous_ofReal.comp
        (continuous_exp.comp continuous_neg)).smul continuous_const).continuousOn,
      continuousOn_pi.mpr fun _ ↦ ((Complex.continuous_ofReal.comp
        (continuous_exp.comp continuous_neg).neg).smul continuous_const).continuousOn,
      fun t _ α ↦ ?_, by ext α; simp, fun t _ α ↦ ?_⟩, fun t _ ↦ ?_⟩
  · rw [show (fun τ ↦ inclusion (sub_le_self s zero_le_one) (((exp (-τ) : ℝ) : ℂ) • U₀ α)) =
        fun τ ↦ ((exp (-τ) : ℝ) : ℂ) • inclusion (sub_le_self s zero_le_one) (U₀ α) from
        funext fun _ ↦ map_smul _ _ _]
    have hexp : HasDerivAt (fun τ : ℝ ↦ ((exp (-τ) : ℝ) : ℂ)) (((-exp (-t) : ℝ) : ℂ)) t := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, mul_neg_one] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_neg t).exp)
    exact ((((ContinuousLinearMap.id ℂ ℂ).smulRight
      (inclusion (sub_le_self s zero_le_one) (U₀ α))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t hexp).hasDerivWithinAt
  · refine (constCoeff_ae_pde_iff_lp hs 1 (fun _ ↦ 0) 1 α).mpr ?_
    simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, Pi.zero_apply,
      map_zero]
    rw [Finset.sum_eq_single α (fun _ _ h ↦ by simp [Matrix.one_apply_ne' h]) (by simp),
      Finset.sum_eq_single α (fun _ _ h ↦ by simp [Matrix.one_apply_ne' h]) (by simp)]
    simp only [Matrix.one_apply_eq, one_smul, dtU, besselToL2CLM_apply, map_smul,
      inclusion_inclusion_eq]
    rw [Complex.ofReal_neg, neg_smul, neg_add_cancel]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [norm_smul, Complex.norm_real, norm_of_nonneg (exp_pos _).le, mul_pow, ← exp_natCast_mul]
    congr 2; ring

private lemma contDiff_one_sobolevVectorRep {d M : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    ContDiff ℝ 1 (sobolevVectorRep (by linarith) U) := by
  refine contDiff_pi.mpr fun α ↦ ?_
  have h0 : (0 : ℝ) ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hd : (((inclusion h0 (U α)).toLp :
      Lp ℂ 2 (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) =
      (U α).toDistr := by simp
  obtain ⟨g, hg_cd, hg_ae⟩ := (hd ▸ (U α).memSobolev_toDistr).exists_contDiff_ae_eq
    (show (Module.finrank ℝ (CoordinateSpace d) : ℝ) + 2 * (1 : ℕ) < 2 * s by
      rw [finrank_euclideanSpace_fin]; push_cast; linarith)
  have heq : (fun x ↦ toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith) (U α) x) =
      g := (Continuous.ae_eq_iff_eq (volume : Measure (CoordinateSpace d))
    (toZeroAtInftyCLM _ (U α)).continuous hg_cd.continuous).mp
    ((BesselPotentialSpace.ae_eq_toZeroAtInftyCLM
      (by rw [finrank_euclideanSpace_fin]; linarith) (U α)).symm.trans hg_ae)
  simp_rw [sobolevVectorRep_apply]; rw [heq]; exact hg_cd

/-- **standard Lean axioms Quasilinear Base Case 2**: `∂_t u = 0` (`𝒪 = univ, 𝒜₀ = 1, 𝒜 = 0, ℱ
= 0`) is smooth
quasilinear symmetric hyperbolic and yields the global constant solution `U(t) = U₀`. -/
theorem quasilinear_trivial_global_solution {d M : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    IsSmoothQuasilinearSymmetricHyperbolic (univ : Set (Fin M → ℂ))
        (fun _ ↦ (1 : Matrix (Fin M) (Fin M) ℂ))
        (fun (_ : Fin d) _ ↦ (0 : Matrix (Fin M) (Fin M) ℂ)) (fun _ ↦ 0) ∧
      IsQuasilinearSymmetricHyperbolicSolution ⊤ s univ
        (fun _ ↦ (1 : Matrix (Fin M) (Fin M) ℂ))
        (fun (_ : Fin d) _ ↦ (0 : Matrix (Fin M) (Fin M) ℂ)) (fun _ ↦ 0) U₀ (fun _ ↦ U₀) := by
  have hcd := contDiff_one_sobolevVectorRep hs U₀
  refine ⟨isSmoothQuasilinearSymmetricHyperbolic_id_zero d M,
    ⟨hs, 0, WithTop.coe_lt_top (0 : ℝ), continuousOn_const, continuousOn_const, fun t _ α ↦ by
        simpa using hasDerivWithinAt_const t (quasilinearTimeDom ⊤)
          (inclusion (sub_le_self s zero_le_one) (U₀ α)),
      rfl, (hcd.comp contDiff_snd).contDiffOn,
      fun t _ x ↦ ⟨mem_univ _, hcd.differentiable one_ne_zero x, fun α ↦ by
        have h0 : sobolevVectorRep (by linarith) ((0 : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ))
            t) x α = 0 := by simp [sobolevVectorRep_apply]
        rw [h0]; exact hasDerivWithinAt_const t (quasilinearTimeDom ⊤) _⟩,
      fun _ _ _ _ ↦ by simp [sobolevVectorRep_apply]⟩⟩

/-! ### Under standard Lean axioms, hypothesis-sharpness counterexamples -/

private def cauchyRiemannMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

private lemma cauchyRiemann_exp_deriv_bound (r t h : ℝ) (hrh : |r * h| ≤ 1) :
    |exp (r * (t + h)) - exp (r * t) - h * (r * exp (r * t))| ≤ h ^ 2 * (r ^ 2 * exp (r * t)) := by
  have hb := exp_bound hrh (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.succ_eq_add_one,
    Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at hb
  rw [show exp (r * (t + h)) - exp (r * t) - h * (r * exp (r * t)) =
      exp (r * t) * (exp (r * h) - (1 + r * h)) by rw [mul_add, exp_add]; ring,
    abs_mul, abs_of_pos (exp_pos _)]
  have hb' : |exp (r * h) - (1 + r * h)| ≤ (r * h) ^ 2 :=
    hb.trans (by rw [sq_abs]; nlinarith [sq_nonneg (r * h)])
  exact (mul_le_mul_of_nonneg_left hb' (exp_pos _).le).trans (le_of_eq (by ring))

private lemma inclusion_iso_fourierInv_eq {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    {f₁ f₂ : Lp ℂ 2 (volume : Measure (CoordinateSpace 1))}
    (hrel : ∀ᵐ ξ : CoordinateSpace 1 ∂volume,
      (f₂ : _ → ℂ) ξ = (((1 + ‖ξ‖ ^ 2) ^ ((r₂ - r₁) / 2) : ℝ) : ℂ) * (f₁ : _ → ℂ) ξ) :
    (inclusion hr ((toLpₗᵢ (CoordinateSpace 1) ℂ r₂ 2).symm (𝓕⁻ f₂))).toLp = 𝓕⁻ f₁ := by
  let w : ℝ → CoordinateSpace 1 → ℂ := fun α ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (α / 2) : ℝ) : ℂ)
  have hw_tg : ∀ α, (w α).HasTemperateGrowth := fun α ↦ by dsimp only [w]; fun_prop
  have hw_mul : ∀ α β, w α * w β = w (α + β) := fun α β ↦ by
    ext ξ; simp only [w, Pi.mul_apply, ← Complex.ofReal_mul]
    rw [← rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]; congr 2; ring
  let u := (toLpₗᵢ (CoordinateSpace 1) ℂ r₂ 2).symm (𝓕⁻ f₂)
  have hmul : smulLeftCLM ℂ (w (r₂ - r₁))
        ((𝓕 (inclusion hr u).toLp : Lp ℂ 2 volume) : 𝓢'(CoordinateSpace 1, ℂ)) =
      smulLeftCLM ℂ (w (r₂ - r₁)) ((𝓕 (𝓕⁻ f₁) : Lp ℂ 2 volume) : 𝓢'(CoordinateSpace 1, ℂ)) := by
    have h1 : (𝓕 u.toLp : Lp ℂ 2 volume) = f₂ := by
      dsimp only [u]; rw [← BesselPotentialSpace.toLpₗᵢ_apply,
        LinearIsometryEquiv.apply_symm_apply, fourier_fourierInv_eq]
    have hF1 : ((𝓕 (inclusion hr u).toLp : Lp ℂ 2 volume) : 𝓢'(CoordinateSpace 1, ℂ)) =
        smulLeftCLM ℂ (w r₁) (𝓕 u.toDistr) := by
      dsimp only [w]; rw [← Lp.fourier_toTemperedDistribution_eq,
        ← (inclusion hr u).bessel_toDistr_eq_toLp,
        fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        BesselPotentialSpace.toDistr_inclusion]
    rw [hF1, smulLeftCLM_smulLeftCLM_apply (hw_tg r₁) (hw_tg (r₂ - r₁)), hw_mul,
      show r₁ + (r₂ - r₁) = r₂ by ring]
    dsimp only [w]; rw [← fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
      u.bessel_toDistr_eq_toLp, Lp.fourier_toTemperedDistribution_eq, h1, fourier_fourierInv_eq]
    ext φ; rw [Lp.toTemperedDistribution_apply,
      Lp.smulLeftCLM_toTemperedDistribution_apply (hw_tg (r₂ - r₁))]
    exact integral_congr_ae (hrel.mono fun ξ hξ ↦ by simp only [w, hξ, smul_eq_mul])
  have hcancel := congrArg (smulLeftCLM ℂ (w (-(r₂ - r₁)))) hmul
  rw [smulLeftCLM_smulLeftCLM_apply (hw_tg _) (hw_tg _),
    smulLeftCLM_smulLeftCLM_apply (hw_tg _) (hw_tg _), hw_mul,
    show (r₂ - r₁) + -(r₂ - r₁) = 0 by ring,
    show w 0 = fun _ ↦ 1 from by ext ξ; simp [w]] at hcancel
  refine (Lp.fourierTransformₗᵢ (CoordinateSpace 1) ℂ).injective
    (toTemperedDistribution_lp_injective ?_)
  ext φ; have h1tg : (fun _ : CoordinateSpace 1 ↦ (1 : ℂ)).HasTemperateGrowth := by fun_prop
  have h1φ : SchwartzMap.smulLeftCLM ℂ (fun _ : CoordinateSpace 1 ↦ (1 : ℂ)) φ = φ := by
    ext x; rw [SchwartzMap.smulLeftCLM_apply_apply h1tg]; simp
  have hφ := congrArg (fun T : 𝓢'(CoordinateSpace 1, ℂ) ↦ T φ) hcancel
  simp only [smulLeftCLM_apply_apply, h1φ] at hφ
  exact hφ

private def cauchyRiemannBall (k : ℕ) : Set (CoordinateSpace 1) :=
  Metric.ball (single (0 : Fin 1) ((k : ℝ) + 1)) (1 / 2)

private def cauchyRiemannModeFn (k m : ℕ) (r t : ℝ) (ξ : CoordinateSpace 1) : ℂ :=
  (cauchyRiemannBall k).indicator (fun η ↦
    (((1 + ‖η‖ ^ 2) ^ (r / 2) * (2 * π * η 0) ^ m * exp (2 * π * η 0 * t) : ℝ) : ℂ)) ξ

private lemma cauchyRiemannBall_coord {k : ℕ} {ξ : CoordinateSpace 1}
    (hξ : ξ ∈ cauchyRiemannBall k) :
    (k : ℝ) ≤ ξ 0 ∧ ξ 0 ≤ (k : ℝ) + 2 ∧ ‖ξ‖ ≤ (k : ℝ) + 2 := by
  have h0 : |ξ 0 - ((k : ℝ) + 1)| < 1 / 2 := by
    have hle := PiLp.norm_apply_le (ξ - single (0 : Fin 1) ((k : ℝ) + 1)) 0
    have hlt : ‖ξ - single (0 : Fin 1) ((k : ℝ) + 1)‖ < 1 / 2 := by
      simpa [cauchyRiemannBall, Metric.mem_ball, dist_eq_norm] using hξ
    simpa [norm_eq_abs] using hle.trans_lt hlt
  have h1 : ‖ξ‖ = |ξ 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, norm_eq_abs, sq_abs, sqrt_sq_eq_abs]
  exact ⟨by linarith [(abs_lt.mp h0).1], by linarith [(abs_lt.mp h0).2], by
    rw [h1, abs_of_nonneg (by linarith [(abs_lt.mp h0).1, Nat.cast_nonneg (α := ℝ) k])]
    linarith [(abs_lt.mp h0).2]⟩

private lemma cauchyRiemannModeFn_memLp (k m : ℕ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    MemLp (cauchyRiemannModeFn k m r t) 2 volume := by
  let B := cauchyRiemannBall k
  let R : ℝ := (k : ℝ) + 2
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_vol_lt : volume B < ⊤ := lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
    (ProperSpace.isCompact_closedBall _ _).measure_lt_top
  have hcont : Continuous (fun η : CoordinateSpace 1 ↦
      (((1 + ‖η‖ ^ 2) ^ (r / 2) * (2 * π * η 0) ^ m * exp (2 * π * η 0 * t) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun x ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne').mul
      ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).pow m)).mul (continuous_exp.comp
      ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).mul continuous_const)))
  refine (memLp_two_iff_integrable_sq_norm (hcont.aestronglyMeasurable.indicator hB_meas)).mpr <|
    ((integrableOn_const (C := ((1 + R ^ 2) ^ (r / 2) * (2 * π * R) ^ m *
        exp (2 * π * R * |t|)) ^ 2) hB_vol_lt.ne).integrable_indicator hB_meas).mono'
      ((hcont.aestronglyMeasurable.indicator hB_meas).norm.pow 2) (.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ B
  · have hcoord := cauchyRiemannBall_coord hξ
    have hω0 : 0 ≤ 2 * π * ξ 0 := mul_nonneg (by positivity)
      (by linarith [hcoord.1, Nat.cast_nonneg (α := ℝ) k])
    have hωR : 2 * π * ξ 0 ≤ 2 * π * R := mul_le_mul_of_nonneg_left hcoord.2.1 (by positivity)
    have hnn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (r / 2) * (2 * π * ξ 0) ^ m * exp (2 * π * ξ 0 * t) :=
      mul_nonneg (mul_nonneg (rpow_nonneg (by positivity) _) (pow_nonneg hω0 m)) (exp_pos _).le
    simp only [B, indicator_of_mem hξ, norm_of_nonneg (sq_nonneg _),
      Complex.norm_real, norm_eq_abs, abs_of_nonneg hnn]
    exact pow_le_pow_left₀ hnn (mul_le_mul
      (mul_le_mul (rpow_le_rpow (by positivity) (by gcongr; exact hcoord.2.2) (by positivity))
        (pow_le_pow_left₀ hω0 hωR m) (pow_nonneg hω0 m) (by positivity))
      (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (le_abs_self t) hω0).trans
        (mul_le_mul_of_nonneg_right hωR (abs_nonneg t)))) (exp_pos _).le (by positivity)) 2
  · simp [B, indicator_of_notMem hξ]

private lemma hasDerivAt_cauchyRiemannModeFn_toLp (k m : ℕ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    HasDerivAt (fun τ ↦ (cauchyRiemannModeFn_memLp k m hr τ).toLp)
      (cauchyRiemannModeFn_memLp k (m + 1) hr t).toLp t := by
  let B := cauchyRiemannBall k
  let R : ℝ := (k : ℝ) + 2
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_vol_lt : volume B < ⊤ := lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
    (ProperSpace.isCompact_closedBall _ _).measure_lt_top
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  let K₀ : ℝ := (1 + R ^ 2) ^ (r / 2) * (2 * π * R) ^ (m + 2) * exp (2 * π * R * |t|)
  let C₀ : ℝ := K₀ * sqrt (volume B).toReal
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min (inv_pos.mpr (by positivity :
    0 < 2 * π * R)) (div_pos hc (by positivity : 0 < C₀ + 1)))] with h hh
  simp only [Metric.mem_ball, dist_zero_right, norm_eq_abs] at hh
  set D := (cauchyRiemannModeFn_memLp k m hr (t + h)).toLp -
    (cauchyRiemannModeFn_memLp k m hr t).toLp - h • (cauchyRiemannModeFn_memLp k (m + 1) hr t).toLp
  have hD_le : ‖D‖ ≤ C₀ * |h| ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity); rw [← Lp.integral_norm_sq_eq_norm_sq D]
    refine (integral_mono_ae ((Lp.memLp D).norm.integrable_sq)
      ((integrableOn_const (C := (h ^ 2 * K₀) ^ 2) hB_vol_lt.ne).integrable_indicator hB_meas)
      ?_).trans ?_
    · filter_upwards [Lp.coeFn_sub ((cauchyRiemannModeFn_memLp k m hr (t + h)).toLp -
          (cauchyRiemannModeFn_memLp k m hr t).toLp)
          (h • (cauchyRiemannModeFn_memLp k (m + 1) hr t).toLp),
        Lp.coeFn_sub (cauchyRiemannModeFn_memLp k m hr (t + h)).toLp
          (cauchyRiemannModeFn_memLp k m hr t).toLp,
        Lp.coeFn_smul h (cauchyRiemannModeFn_memLp k (m + 1) hr t).toLp,
        (cauchyRiemannModeFn_memLp k m hr (t + h)).coeFn_toLp,
        (cauchyRiemannModeFn_memLp k m hr t).coeFn_toLp,
        (cauchyRiemannModeFn_memLp k (m + 1) hr t).coeFn_toLp] with ξ hsub1 hsub2 hsm h1 h2 h3
      rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hsm, Pi.smul_apply, h1, h2, h3]
      by_cases hξ : ξ ∈ B
      · have hcoord := cauchyRiemannBall_coord hξ
        have hω0 : 0 ≤ 2 * π * ξ 0 := mul_nonneg (by positivity)
          (by linarith [hcoord.1, Nat.cast_nonneg (α := ℝ) k])
        have hωR : 2 * π * ξ 0 ≤ 2 * π * R := mul_le_mul_of_nonneg_left hcoord.2.1 (by positivity)
        simp only [cauchyRiemannModeFn, B, indicator_of_mem hξ, Complex.real_smul]
        rw [show (((1 + ‖ξ‖ ^ 2) ^ (r / 2) * (2 * π * ξ 0) ^ m * exp (2 * π * ξ 0 * (t + h)) :
            ℝ) : ℂ) - (((1 + ‖ξ‖ ^ 2) ^ (r / 2) * (2 * π * ξ 0) ^ m * exp (2 * π * ξ 0 * t) :
            ℝ) : ℂ) - (h : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ (r / 2) * (2 * π * ξ 0) ^ (m + 1) *
            exp (2 * π * ξ 0 * t) : ℝ) : ℂ) = (((1 + ‖ξ‖ ^ 2) ^ (r / 2) * (2 * π * ξ 0) ^ m *
            (exp (2 * π * ξ 0 * (t + h)) - exp (2 * π * ξ 0 * t) - h * (2 * π * ξ 0 *
            exp (2 * π * ξ 0 * t))) : ℝ) : ℂ) by rw [pow_succ]; push_cast; ring,
          Complex.norm_real, norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (rpow_nonneg (by positivity) _) (pow_nonneg hω0 m))]
        have hrh : |2 * π * ξ 0 * h| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hω0]
          exact (mul_le_mul hωR (lt_of_lt_of_le hh (min_le_left _ _)).le (abs_nonneg h)
            (by positivity)).trans (by rw [mul_inv_cancel₀ (by positivity)])
        have hpre : (1 + ‖ξ‖ ^ 2) ^ (r / 2) * (2 * π * ξ 0) ^ m ≤
            (1 + R ^ 2) ^ (r / 2) * (2 * π * R) ^ m := mul_le_mul
          (rpow_le_rpow (by positivity) (by gcongr; exact hcoord.2.2) (by positivity))
          (pow_le_pow_left₀ hω0 hωR m) (pow_nonneg hω0 m) (by positivity)
        have hexp : exp (2 * π * ξ 0 * t) ≤ exp (2 * π * R * |t|) :=
          exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (le_abs_self t) hω0).trans
            (mul_le_mul_of_nonneg_right hωR (abs_nonneg t)))
        exact pow_le_pow_left₀ (by positivity) ((mul_le_mul hpre
          ((cauchyRiemann_exp_deriv_bound (2 * π * ξ 0) t h hrh).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hω0 hωR 2) hexp
              (exp_pos _).le (by positivity)) (sq_nonneg h))) (abs_nonneg _) (by positivity)).trans
          (le_of_eq (by dsimp only [K₀]; rw [pow_add]; ring))) 2
      · simp [cauchyRiemannModeFn, B, indicator_of_notMem hξ]
    · rw [integral_indicator_const _ hB_meas, Measure.real, smul_eq_mul]
      exact le_of_eq (by simp only [C₀, sq_abs, mul_pow, sq_sqrt ENNReal.toReal_nonneg]; ring)
  rw [norm_eq_abs]; exact (hD_le.trans (by nlinarith [sq_nonneg |h|])).trans
    (mul_le_mul_of_nonneg_right (((lt_div_iff₀' (by positivity : 0 < C₀ + 1)).mp
      (lt_of_lt_of_le hh (min_le_right _ _))).le) (abs_nonneg h))

private lemma cauchyRiemannModeFn_rel (k m : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (t : ℝ) :
    ∀ᵐ ξ : CoordinateSpace 1 ∂volume, ((cauchyRiemannModeFn_memLp k m hr₂ t).toLp : _ → ℂ) ξ =
      (((1 + ‖ξ‖ ^ 2) ^ ((r₂ - r₁) / 2) : ℝ) : ℂ) *
        ((cauchyRiemannModeFn_memLp k m hr₁ t).toLp : _ → ℂ) ξ := by
  filter_upwards [(cauchyRiemannModeFn_memLp k m hr₂ t).coeFn_toLp,
    (cauchyRiemannModeFn_memLp k m hr₁ t).coeFn_toLp] with ξ h2 h1
  rw [h2, h1]
  by_cases hξ : ξ ∈ cauchyRiemannBall k
  · simp only [cauchyRiemannModeFn, indicator_of_mem hξ, ← Complex.ofReal_mul]
    congr 1; rw [← mul_assoc, ← mul_assoc, ← rpow_add (by positivity)]; congr 3; ring
  · simp [cauchyRiemannModeFn, indicator_of_notMem hξ]

private lemma cauchyRiemann_mode_norm_growth {k : ℕ} {r T : ℝ} (hr : 0 ≤ r) (hT : 0 < T) :
    0 < ∫ ξ : CoordinateSpace 1, ‖cauchyRiemannModeFn k 0 r 0 ξ‖ ^ 2 ∧
      exp (2 * π * (k : ℝ) * T) ^ 2 *
          (∫ ξ : CoordinateSpace 1, ‖cauchyRiemannModeFn k 0 r 0 ξ‖ ^ 2) ≤
        ∫ ξ : CoordinateSpace 1, ‖cauchyRiemannModeFn k 0 r T ξ‖ ^ 2 := by
  let B := cauchyRiemannBall k
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_vol_pos : 0 < volume B := Metric.measure_ball_pos volume _ (by norm_num)
  have hB_vol_lt : volume B < ⊤ := lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
    (ProperSpace.isCompact_closedBall _ _).measure_lt_top
  refine ⟨lt_of_lt_of_le (b := ∫ _ in B, (1 : ℝ)) (by
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one]
      exact ENNReal.toReal_pos hB_vol_pos.ne' hB_vol_lt.ne) (by
      rw [← integral_indicator hB_meas]
      refine integral_mono_ae ((integrableOn_const hB_vol_lt.ne).integrable_indicator hB_meas)
        ((cauchyRiemannModeFn_memLp k 0 hr 0).norm.integrable_sq) (.of_forall fun ξ ↦ ?_)
      by_cases hξ : ξ ∈ B
      · simp only [cauchyRiemannModeFn, B, indicator_of_mem hξ, pow_zero, mul_one, mul_zero,
          exp_zero, Complex.norm_real, norm_eq_abs, sq_abs]
        nlinarith [one_le_rpow (by nlinarith [norm_nonneg ξ] : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)
          (by positivity : (0 : ℝ) ≤ r / 2)]
      · simp [cauchyRiemannModeFn, B, indicator_of_notMem hξ]), ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae (((cauchyRiemannModeFn_memLp k 0 hr 0).norm.integrable_sq).const_mul _)
    ((cauchyRiemannModeFn_memLp k 0 hr T).norm.integrable_sq) (.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ B
  · simp only [cauchyRiemannModeFn, B, indicator_of_mem hξ, pow_zero, mul_one, mul_zero, exp_zero,
      Complex.norm_real, norm_eq_abs, sq_abs, mul_pow]
    rw [mul_comm (((1 + ‖ξ‖ ^ 2) ^ (r / 2)) ^ 2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cauchyRiemannBall_coord hξ).1 (by positivity)) hT.le)) 2)
      (sq_nonneg _)
  · simp [cauchyRiemannModeFn, B, indicator_of_notMem hξ]

private lemma exists_cauchyRiemann_growing_mode {T s : ℝ} (hT : 0 < T) (hs : 1 ≤ s) (k : ℕ) :
    ∃ (U₀ : Fin 2 → H^{s}(CoordinateSpace 1, ℂ)) (U : ℝ → Fin 2 → H^{s}(CoordinateSpace 1, ℂ)),
      IsLinearSymmetricHyperbolicSolution T s
        (fun _ (_ : CoordinateSpace 1) ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (fun _ _ _ ↦ cauchyRiemannMatrix) (fun _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ)) U₀ 0 U ∧
      0 < sqrt (∑ α, ‖U₀ α‖ ^ 2) ∧
      exp (2 * π * (k : ℝ) * T) * sqrt (∑ α, ‖U₀ α‖ ^ 2) ≤ sqrt (∑ α, ‖U T α‖ ^ 2) ∧
      0 < sqrt (∑ α, ‖(inclusion (zero_le_one.trans hs) (U₀ α)).toLp‖ ^ 2) ∧
      exp (2 * π * (k : ℝ) * T) *
          sqrt (∑ α, ‖(inclusion (zero_le_one.trans hs) (U₀ α)).toLp‖ ^ 2) ≤
        sqrt (∑ α, ‖(inclusion (zero_le_one.trans hs) (U T α)).toLp‖ ^ 2) := by
  let hs0 : 0 ≤ s := zero_le_one.trans hs; let hs_sub : 0 ≤ s - 1 := sub_nonneg.mpr hs
  let iso : ∀ r : ℝ, Lp ℂ 2 (volume : Measure (CoordinateSpace 1)) →L[ℝ]
      H^{r}(CoordinateSpace 1, ℂ) := fun r ↦
    ContinuousLinearMap.restrictScalars ℝ
      ((Lp.fourierTransformₗᵢ (CoordinateSpace 1) ℂ).symm.trans
        (toLpₗᵢ (CoordinateSpace 1) ℂ r 2).symm).toLinearIsometry.toContinuousLinearMap
  have hiso_apply : ∀ (r : ℝ) (f : Lp ℂ 2 (volume : Measure (CoordinateSpace 1))),
      iso r f = (toLpₗᵢ (CoordinateSpace 1) ℂ r 2).symm (𝓕⁻ f) := fun _ _ ↦ rfl
  let u_fn : ℝ → H^{s}(CoordinateSpace 1, ℂ) := fun t ↦
    iso s (cauchyRiemannModeFn_memLp k 0 hs0 t).toLp
  let du_fn : ℝ → H^{s - 1}(CoordinateSpace 1, ℂ) := fun t ↦
    iso (s - 1) (cauchyRiemannModeFn_memLp k 1 hs_sub t).toLp
  let c : Fin 2 → ℂ := fun α ↦ if α = 0 then 1 else -Complex.I
  let U : ℝ → Fin 2 → H^{s}(CoordinateSpace 1, ℂ) := fun t α ↦ c α • u_fn t
  let dtU : ℝ → Fin 2 → H^{s - 1}(CoordinateSpace 1, ℂ) := fun t α ↦ c α • du_fn t
  have hderiv_u : ∀ t, HasDerivAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (u_fn τ))
      (du_fn t) t := fun t ↦ by
    rw [show (fun τ ↦ inclusion (sub_le_self s zero_le_one) (u_fn τ)) =
        fun τ ↦ iso (s - 1) (cauchyRiemannModeFn_memLp k 0 hs_sub τ).toLp from funext fun τ ↦
        (toLpₗᵢ (CoordinateSpace 1) ℂ (s - 1) 2).injective (by
          dsimp only [u_fn]; rw [BesselPotentialSpace.toLpₗᵢ_apply, hiso_apply, hiso_apply,
            inclusion_iso_fourierInv_eq (sub_le_self s zero_le_one)
              (cauchyRiemannModeFn_rel k 0 hs_sub hs0 τ)]
          exact (LinearIsometryEquiv.apply_symm_apply _ _).symm)]
    exact (iso (s - 1)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_cauchyRiemannModeFn_toLp k 0 hs_sub t)
  have hF : ∀ (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ),
      (𝓕 (besselToL2CLM hr (iso r (cauchyRiemannModeFn_memLp k m hr t).toLp)) : Lp ℂ 2 volume) =
        (cauchyRiemannModeFn_memLp k m le_rfl t).toLp := fun m r hr t ↦ by
    rw [besselToL2CLM_apply, hiso_apply,
      inclusion_iso_fourierInv_eq hr (cauchyRiemannModeFn_rel k m le_rfl hr t),
      fourier_fourierInv_eq]
  have hdx_u : ∀ t, besselCoordDerivToL2CLM hs 0 (u_fn t) =
      Complex.I • besselToL2CLM hs_sub (du_fn t) := fun t ↦ by
    apply (Lp.fourierTransformₗᵢ (CoordinateSpace 1) ℂ).injective; apply Lp.ext_iff.mpr
    have hF1 : (Lp.fourierTransformₗᵢ (CoordinateSpace 1) ℂ) (besselToL2CLM hs_sub (du_fn t)) =
        (cauchyRiemannModeFn_memLp k 1 le_rfl t).toLp := hF 1 hs_sub t
    rw [map_smul, hF1]
    filter_upwards [fourier_besselCoordDerivToL2_ae_eq hs 0 (u_fn t),
      Lp.coeFn_smul Complex.I (cauchyRiemannModeFn_memLp k 1 le_rfl t).toLp,
      (cauchyRiemannModeFn_memLp k 0 le_rfl t).coeFn_toLp,
      (cauchyRiemannModeFn_memLp k 1 le_rfl t).coeFn_toLp] with ξ h1 h2 h3 h4
    change ((𝓕 (besselCoordDerivToL2CLM hs 0 (u_fn t)) : Lp ℂ 2 volume) : _ → ℂ) ξ = _
    rw [h1, hF 0 hs0 t, h3, h2, Pi.smul_apply, smul_eq_mul, h4]
    by_cases hξ : ξ ∈ cauchyRiemannBall k
    · simp only [cauchyRiemannModeFn, indicator_of_mem hξ, EuclideanSpace.inner_single_right,
        one_mul, starRingEnd_apply, star_trivial, zero_div, rpow_zero, pow_zero, pow_one]
      push_cast; ring
    · simp [cauchyRiemannModeFn, indicator_of_notMem hξ]
  have hSol : IsLinearSymmetricHyperbolicSolution T s
      (fun _ (_ : CoordinateSpace 1) ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (fun _ _ _ ↦ cauchyRiemannMatrix) (fun _ _ ↦ 0) (U 0) 0 U := by
    refine ⟨hs, dtU,
      continuousOn_pi.mpr fun α ↦ (((iso s).continuous.comp (continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_cauchyRiemannModeFn_toLp k 0 hs0 t).continuousAt)).const_smul
          (c α)).continuousOn,
      continuousOn_pi.mpr fun α ↦ (((iso (s - 1)).continuous.comp (continuous_iff_continuousAt.mpr
        fun t ↦ (hasDerivAt_cauchyRiemannModeFn_toLp k 1 hs_sub t).continuousAt)).const_smul
          (c α)).continuousOn,
      fun t _ α ↦ by
        rw [show (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α)) =
            fun τ ↦ c α • inclusion (sub_le_self s zero_le_one) (u_fn τ) from
            funext fun _ ↦ map_smul _ _ _]
        exact ((hderiv_u t).const_smul (c α)).hasDerivWithinAt,
      rfl, fun t _ α ↦ (constCoeff_ae_pde_iff_lp hs 1 (fun _ ↦ cauchyRiemannMatrix) 0 α).mpr ?_⟩
    fin_cases α <;>
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta, Fin.mk_one, U, dtU, c,
        ↓reduceIte, Matrix.zero_apply, Pi.zero_apply, map_zero, map_smul, hdx_u t,
        Matrix.one_apply, cauchyRiemannMatrix, Matrix.of_apply, false_and, true_and,
        zero_ne_one, one_ne_zero, smul_smul]
    · simp only [one_mul, zero_mul, zero_smul, add_zero, zero_add, one_smul]
      rw [show (-1 : ℂ) * -Complex.I * Complex.I = -1 by simp, neg_one_smul, add_neg_cancel]
    · simp only [one_mul, zero_mul, zero_smul, add_zero, zero_add, neg_smul, neg_add_cancel]
  have hnorm_Hs : ∀ t, ‖u_fn t‖ ^ 2 =
      ∫ ξ : CoordinateSpace 1, ‖cauchyRiemannModeFn k 0 s t ξ‖ ^ 2 := fun t ↦ by
      dsimp only [u_fn]; rw [hiso_apply]
      rw [show ‖((toLpₗᵢ (CoordinateSpace 1) ℂ s 2).symm
            (𝓕⁻ (cauchyRiemannModeFn_memLp k 0 hs0 t).toLp))‖ =
          ‖𝓕⁻ (cauchyRiemannModeFn_memLp k 0 hs0 t).toLp‖ from LinearIsometryEquiv.norm_map _ _,
        ← (Lp.fourierTransformₗᵢ (CoordinateSpace 1) ℂ).norm_map
          (𝓕⁻ (cauchyRiemannModeFn_memLp k 0 hs0 t).toLp)]
      change ‖𝓕 (𝓕⁻ (cauchyRiemannModeFn_memLp k 0 hs0 t).toLp)‖ ^ 2 = _
      rw [fourier_fourierInv_eq, ← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae ((cauchyRiemannModeFn_memLp k 0 hs0 t).coeFn_toLp.mono
        fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hnorm_L2 : ∀ t, ‖(inclusion hs0 (u_fn t)).toLp‖ ^ 2 =
      ∫ ξ : CoordinateSpace 1, ‖cauchyRiemannModeFn k 0 0 t ξ‖ ^ 2 := fun t ↦ by
    rw [← besselToL2CLM_apply, ← (Lp.fourierTransformₗᵢ (CoordinateSpace 1) ℂ).norm_map]
    change ‖(𝓕 (besselToL2CLM hs0 (u_fn t)) : Lp ℂ 2 volume)‖ ^ 2 = _
    rw [hF 0 hs0 t, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae ((cauchyRiemannModeFn_memLp k 0 le_rfl t).coeFn_toLp.mono
      fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hnorm_U_Hs : ∀ t, (∑ α, ‖U t α‖ ^ 2) = 2 * ‖u_fn t‖ ^ 2 := fun t ↦ by
    rw [Fin.sum_univ_two]; simp [U, c, norm_smul]; ring
  have hnorm_U_L2 : ∀ t, (∑ α, ‖(inclusion hs0 (U t α)).toLp‖ ^ 2) =
      2 * ‖(inclusion hs0 (u_fn t)).toLp‖ ^ 2 := fun t ↦ by
    rw [Fin.sum_univ_two]; simp [U, c, map_smul, norm_smul]; ring
  obtain ⟨hpos_Hs, hgrow_Hs⟩ := cauchyRiemann_mode_norm_growth (k := k) hs0 hT
  obtain ⟨hpos_L2, hgrow_L2⟩ := cauchyRiemann_mode_norm_growth (k := k) le_rfl hT
  refine ⟨U 0, U, hSol, sqrt_pos.mpr (by rw [hnorm_U_Hs 0, hnorm_Hs 0]; linarith), ?_,
    sqrt_pos.mpr (by rw [hnorm_U_L2 0, hnorm_L2 0]; linarith), ?_⟩
  · rw [hnorm_U_Hs 0, hnorm_U_Hs T, hnorm_Hs 0, hnorm_Hs T,
      ← sqrt_sq (exp_pos (2 * π * (k : ℝ) * T)).le, ← sqrt_mul (sq_nonneg _)]
    exact sqrt_le_sqrt (by linarith)
  · rw [hnorm_U_L2 0, hnorm_U_L2 T, hnorm_L2 0, hnorm_L2 T,
      ← sqrt_sq (exp_pos (2 * π * (k : ℝ) * T)).le, ← sqrt_mul (sq_nonneg _)]
    exact sqrt_le_sqrt (by linarith)

/-- **standard Lean axioms Linear Sharpness (Hadamard instability for Cauchy–Riemann)**: for
every time horizon
`T > 0` and Sobolev order `s ≥ 1`, the elliptic `2 × 2` Cauchy–Riemann system
`∂_t U + [[0, -1], [1, 0]] ∂_x U = 0` on `ℝ¹` fails `IsUniformLinearSymmetricHyperbolic` and
refutes every uniform exponential `H^s` and `L²` energy bound on `[0, T]`. -/
theorem not_linear_energy_bound_cauchyRiemann {T s : ℝ} (hT : 0 < T) (hs : 1 ≤ s) :
    (∀ c₀ C₀ : ℝ, ¬ IsUniformLinearSymmetricHyperbolic T c₀ C₀
        (fun _ (_ : CoordinateSpace 1) ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (fun _ _ _ ↦ Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 1 then (-1 : ℂ) else if i = 1 ∧ j = 0 then 1 else 0)
        (fun _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
      (¬ ∃ (C_E γ : ℝ), ∀ (U₀ : Fin 2 → H^{s}(CoordinateSpace 1, ℂ))
          (U : ℝ → Fin 2 → H^{s}(CoordinateSpace 1, ℂ)),
          IsLinearSymmetricHyperbolicSolution T s
            (fun _ (_ : CoordinateSpace 1) ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))
            (fun _ _ _ ↦ Matrix.of fun i j : Fin 2 ↦
              if i = 0 ∧ j = 1 then (-1 : ℂ) else if i = 1 ∧ j = 0 then 1 else 0)
            (fun _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ)) U₀ 0 U →
          sqrt (∑ α, ‖U T α‖ ^ 2) ≤ C_E * exp (γ * T) * sqrt (∑ α, ‖U₀ α‖ ^ 2)) ∧
      (¬ ∃ (C_E γ : ℝ), ∀ (U₀ : Fin 2 → H^{s}(CoordinateSpace 1, ℂ))
          (U : ℝ → Fin 2 → H^{s}(CoordinateSpace 1, ℂ)),
          IsLinearSymmetricHyperbolicSolution T s
            (fun _ (_ : CoordinateSpace 1) ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))
            (fun _ _ _ ↦ Matrix.of fun i j : Fin 2 ↦
              if i = 0 ∧ j = 1 then (-1 : ℂ) else if i = 1 ∧ j = 0 then 1 else 0)
            (fun _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ)) U₀ 0 U →
          sqrt (∑ α, ‖(inclusion (zero_le_one.trans hs) (U T α)).toLp‖ ^ 2) ≤
            C_E * exp (γ * T) *
              sqrt (∑ α, ‖(inclusion (zero_le_one.trans hs) (U₀ α)).toLp‖ ^ 2)) := by
  refine ⟨fun c₀ C₀ hSys ↦ by
      have h01 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ ↦ m 0 1)
        (hSys.2.2.2.2.1 0 0 ⟨le_rfl, hT.le⟩ 0)
      simp [Matrix.conjTranspose_apply] at h01; norm_num at h01, ?_, ?_⟩
  · rintro ⟨C_E, γ, hbd⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (log (max 1 (C_E * exp (γ * T) + 1)) / (2 * π * T))
    obtain ⟨U₀, U, hSol, hpos, hgrow, -, -⟩ := exists_cauchyRiemann_growing_mode hT hs k
    have hcancel := le_of_mul_le_mul_right (hgrow.trans (hbd U₀ U hSol)) hpos
    have hlt : max 1 (C_E * exp (γ * T) + 1) < exp (2 * π * (k : ℝ) * T) := by
      rw [← exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
      have hmul := (div_lt_iff₀' (by positivity : 0 < 2 * π * T)).mp hk
      exact exp_lt_exp.mpr (by linarith)
    linarith [le_max_right 1 (C_E * exp (γ * T) + 1)]
  · rintro ⟨C_E, γ, hbd⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (log (max 1 (C_E * exp (γ * T) + 1)) / (2 * π * T))
    obtain ⟨U₀, U, hSol, -, -, hpos, hgrow⟩ := exists_cauchyRiemann_growing_mode hT hs k
    have hcancel := le_of_mul_le_mul_right (hgrow.trans (hbd U₀ U hSol)) hpos
    have hlt : max 1 (C_E * exp (γ * T) + 1) < exp (2 * π * (k : ℝ) * T) := by
      rw [← exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
      have hmul := (div_lt_iff₀' (by positivity : 0 < 2 * π * T)).mp hk
      exact exp_lt_exp.mpr (by linarith)
    linarith [le_max_right 1 (C_E * exp (γ * T) + 1)]

private lemma riccati_ode_blowup {y₀ : ℝ} (hy₀ : 0 < y₀) {z : ℝ → ℂ} (hz0 : z 0 = (y₀ : ℂ))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt z (z t ^ 2) (Ici 0) t) : False := by
  let T₀ : ℝ := y₀⁻¹; have hT₀ : 0 < T₀ := inv_pos.mpr hy₀
  have hcont : ContinuousOn z (Ici 0) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hinv_const : ∀ {S : Set ℝ}, Convex ℝ S → UniqueDiffOn ℝ S → S ⊆ Ici 0 → (0 : ℝ) ∈ S →
      (∀ t ∈ S, z t ≠ 0) → ∀ t ∈ S, (z t)⁻¹ + (t : ℂ) = ((y₀⁻¹ : ℝ) : ℂ) :=
    fun {S} hS_conv hS_ud hS_sub h0S hne t ht ↦ by
      have hg_deriv : ∀ τ ∈ S, HasDerivWithinAt (fun σ : ℝ ↦ (z σ)⁻¹ + (σ : ℂ)) 0 S τ := fun τ hτ ↦
        (((hderiv τ (hS_sub hτ)).mono hS_sub).inv (hne τ hτ) |>.add
          Complex.ofRealCLM.hasDerivAt.hasDerivWithinAt).congr_deriv
          (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one]; field_simp [hne τ hτ]; norm_num)
      simpa [hz0, Complex.ofReal_inv] using (hS_conv.is_const_of_fderivWithin_eq_zero
        (fun τ hτ ↦ (hg_deriv τ hτ).differentiableWithinAt)
        (fun τ hτ ↦ by rw [(hg_deriv τ hτ).hasFDerivWithinAt.fderivWithin (hS_ud τ hτ)]; simp)
        h0S ht).symm
  let E : Set ℝ := Icc 0 T₀ ∩ z ⁻¹' {0}
  by_cases hE : E.Nonempty
  · have hE_bdd : BddBelow E := ⟨0, fun _ h ↦ h.1.1⟩
    have ht₁_mem : sInf E ∈ E := ((hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton).csInf_mem hE hE_bdd
    have hzt₁ : z (sInf E) = 0 := mem_singleton_iff.mp ht₁_mem.2
    have ht₁_pos : 0 < sInf E := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦
      Complex.ofReal_ne_zero.mpr hy₀.ne' (hz0 ▸ (h0 ▸ hzt₁))
    have hne_ico : ∀ t ∈ Ico 0 (sInf E), z t ≠ 0 := fun t ht hzt ↦
      notMem_of_lt_csInf ht.2 hE_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, hzt⟩
    have : NeBot (𝓝[Ico 0 (sInf E)] sInf E) := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ico ht₁_pos.ne]; exact right_mem_Icc.mpr ht₁_pos.le)
    exact zero_ne_one ((by simp [hzt₁] : z (sInf E) * (((y₀⁻¹ - sInf E : ℝ) : ℂ)) = 0).symm.trans
      (tendsto_nhds_unique ((((hcont.mono Icc_subset_Ici_self).mul (Complex.continuous_ofReal.comp
          (continuous_const.sub continuous_id)).continuousOn) (sInf E)
          (right_mem_Icc.mpr ht₁_pos.le)).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self))
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by
          have hc := hinv_const (convex_Ico 0 (sInf E)) (uniqueDiffOn_Ico 0 (sInf E))
            Ico_subset_Ici_self ⟨le_rfl, ht₁_pos⟩ hne_ico t ht
          dsimp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, id_eq]
          rw [← (show (z t)⁻¹ = (((y₀⁻¹ - t : ℝ) : ℂ)) by
            rw [Complex.ofReal_sub]; linear_combination hc), mul_inv_cancel₀ (hne_ico t ht)]))))
  · have hne_icc : ∀ t ∈ Icc 0 T₀, z t ≠ 0 := fun t ht hzt ↦ hE ⟨t, ht, hzt⟩
    have hc := hinv_const (convex_Icc 0 T₀) (uniqueDiffOn_Icc hT₀) Icc_subset_Ici_self
      (left_mem_Icc.mpr hT₀.le) hne_icc T₀ (right_mem_Icc.mpr hT₀.le)
    exact inv_ne_zero (hne_icc T₀ (right_mem_Icc.mpr hT₀.le))
      (by dsimp only [T₀] at hc; linear_combination hc)

/-- Non-vacuity witness for Riccati blow-up: for every `d` and `s > d / 2 + 1`, there exists
`U₀ : Fin 1 → H^s(ℝ^d, ℂ)` with `sobolevVectorRep U₀ 0 0 = 1`. -/
theorem exists_riccati_blowup_datum (d : ℕ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s) :
    ∃ U₀ : Fin 1 → H^{s}(CoordinateSpace d, ℂ),
      (sobolevVectorRep (by linarith) U₀ 0 0).im = 0 ∧
      0 < (sobolevVectorRep (by linarith) U₀ 0 0).re := by
  obtain ⟨φ, hφ0, _⟩ := exists_bump_bessel_ne_zero d s
  have hval : sobolevVectorRep (by linarith) (fun _ : Fin 1 ↦
      SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) 0 0 = 1 := by
    rw [sobolevVectorRep_apply, BesselPotentialSpace.toZeroAtInftyCLM_toBesselPotentialSpaceCLM]
    exact hφ0
  exact ⟨fun _ ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 φ,
    by rw [hval]; norm_num, by rw [hval]; norm_num⟩

/-- **standard Lean axioms Quasilinear Sharpness (Riccati finite-time blow-up)**: `∂_t u = u²`
on `ℝ^d`
(`M = 1, 𝒪 = univ, 𝒜₀ = 1, 𝒜 = 0, ℱ(w) = w²`) is smooth quasilinear symmetric hyperbolic with
`ℱ 0 = 0`, yet admits no global (`T^* = ⊤`) classical `H^s` solution when `u₀(0) ∈ (0, ∞)`. -/
theorem not_global_quasilinear_solution_riccati {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U₀ : Fin 1 → H^{s}(CoordinateSpace d, ℂ))
    (him : (sobolevVectorRep (by linarith) U₀ 0 0).im = 0)
    (hre : 0 < (sobolevVectorRep (by linarith) U₀ 0 0).re) :
    IsSmoothQuasilinearSymmetricHyperbolic (univ : Set (Fin 1 → ℂ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (fun (_ : Fin d) _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) (fun w _ ↦ (w 0) ^ 2) ∧
      ¬ ∃ U : ℝ → Fin 1 → H^{s}(CoordinateSpace d, ℂ),
          IsQuasilinearSymmetricHyperbolicSolution ⊤ s univ
            (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
            (fun (_ : Fin d) _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) (fun w _ ↦ (w 0) ^ 2) U₀ U := by
  have h0 := isSmoothQuasilinearSymmetricHyperbolic_id_zero d 1
  refine ⟨⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1,
    contDiffOn_pi.mpr fun _ ↦ ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℂ) 0).pow 2).contDiffOn,
    by ext _; simp, h0.2.2.2.2.2.2⟩, ?_⟩
  rintro ⟨U, _, dtU, _, _, _, _, hInit, _, hPt, hPDE⟩
  have hdom : quasilinearTimeDom ⊤ = Ici (0 : ℝ) := by ext t; simp [quasilinearTimeDom]
  refine riccati_ode_blowup hre (z := fun t ↦ sobolevVectorRep (by linarith) (U t) 0 0)
    (by rw [hInit]; exact Complex.ext rfl (by simpa [sobolevVectorRep_apply] using him))
    fun t ht ↦ ?_
  have ht_dom : t ∈ quasilinearTimeDom ⊤ := by rwa [hdom]
  have hd := (hPt t ht_dom 0).2.2 0; have hp := hPDE t ht_dom 0 0
  simp only [Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero] at hp
  rwa [hp, hdom] at hd

/-! ### Canonical megatheorems and corollaries -/

/-- **Friedrichs–Kato Global `H^s` Well-Posedness for Linear Symmetric Hyperbolic Systems.**
For every uniformly coercive smooth linear symmetric hyperbolic system `(A₀, A, B)` on
`[0, T] × ℝ^d` and `s ≥ 1`, there exist uniform `C_E > 0`, `γ ≥ 0` such that for every `U₀ ∈ H^s`
and `F ∈ C([0, T]; H^s)`, the Cauchy problem admits a classical `H^s` solution `U` on `[0, T]`,
unique on `[0, T]`, obeying
`‖U(t)‖_{H^s} ≤ C_E exp(γ t) (‖U₀‖_{H^s} + ∫_0^t ‖F(τ)‖_{H^s} dτ)`.

References: Friedrichs (1954); Lax–Phillips (1960); Kato (1970); Taylor, *PDE III*, Prop. 16.1.4. -/
theorem friedrichsKato_linear_symmetricHyperbolic {d M : ℕ} {T c₀ C₀ s : ℝ}
    {A₀ : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
    {A : Fin d → ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
    {B : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
    (hSys : IsUniformLinearSymmetricHyperbolic T c₀ C₀ A₀ A B) (hs : 1 ≤ s) :
    ∃ (C_E γ : ℝ), 0 < C_E ∧ 0 ≤ γ ∧
      ∀ (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ))
        (F : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)), ContinuousOn F (Icc 0 T) →
        ∃ U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
          IsLinearSymmetricHyperbolicSolution T s A₀ A B U₀ F U ∧
          (∀ V : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
            IsLinearSymmetricHyperbolicSolution T s A₀ A B U₀ F V → ∀ t ∈ Icc 0 T, V t = U t) ∧
          ∀ t ∈ Icc 0 T, sqrt (∑ α, ‖U t α‖ ^ 2) ≤
            C_E * exp (γ * t) * (sqrt (∑ α, ‖U₀ α‖ ^ 2) +
              ∫ τ in (0 : ℝ)..t, sqrt (∑ α, ‖F τ α‖ ^ 2)) := by
  rcases hSys with ⟨hT, hc₀, hc₀C₀, hA₀_herm, hA_herm, hCoerc, hSmooth, hBdd⟩
  obtain ⟨C_E, γ, hCE, hγ, hAll⟩ :=
    friedrichsKato_linear_symmetricHyperbolic_aux hT hc₀ hc₀C₀ hA₀_herm hA_herm hCoerc hSmooth
      hBdd hs
  refine ⟨C_E, γ, hCE, hγ, fun U₀ F hF ↦ ?_⟩
  obtain ⟨U, ⟨dtU, hU_cont, hdtU_cont, hU_d, hU0, hU_pde⟩, hUniq, hEst⟩ := hAll U₀ F hF
  refine ⟨U, ⟨hs, dtU, hU_cont, hdtU_cont, hU_d, hU0, hU_pde⟩, ?_, hEst⟩
  intro V ⟨_, dtV, hV_cont, hdtV_cont, hV_d, hV0, hV_pde⟩
  exact hUniq V ⟨dtV, hV_cont, hdtV_cont, hV_d, hV0, hV_pde⟩

/-- **Kato–Majda Local `H^s` Well-Posedness and Continuation Criterion for Quasilinear Symmetric
Hyperbolic Systems (canonical megatheorem).** For every smooth quasilinear symmetric hyperbolic
system `(𝒜₀, 𝒜, ℱ)` on `𝒪 ⊆ ℂ^M`, `s > d / 2 + 1`, and `U₀ ∈ H^s` with continuous representative
in a compact `K₀ ⊆ 𝒪`, there exist `T^* ∈ (0, ∞]` and a maximal classical `H^s` solution `U` on
`[0, T^*)`, unique on every `[0, T')` (`0 < T' ≤ T^*`), such that either `T^* = ⊤`, or `u` escapes
every compact `K ⊆ 𝒪`, or `‖d_x u(t, x)‖` is unbounded on `[0, T^*) × ℝ^d`.

References: Kato (1975); Majda (1984); Taylor, *PDE III*, Ch. 16. -/
theorem katoMajda_quasilinear_symmetricHyperbolic {d M : ℕ}
    {𝒪 : Set (Fin M → ℂ)} {𝒜₀ : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ}
    {𝒜 : Fin d → (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ} {ℱ : (Fin M → ℂ) → (Fin M → ℂ)}
    (hSys : IsSmoothQuasilinearSymmetricHyperbolic 𝒪 𝒜₀ 𝒜 ℱ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)) {K₀ : Set (Fin M → ℂ)} (hK₀ : IsCompact K₀)
    (hK₀_sub : K₀ ⊆ 𝒪) (hU₀ : ∀ x, sobolevVectorRep (by linarith) U₀ x ∈ K₀) :
    ∃ (Tstar : WithTop ℝ) (U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)),
      (0 : WithTop ℝ) < Tstar ∧ IsQuasilinearSymmetricHyperbolicSolution Tstar s 𝒪 𝒜₀ 𝒜 ℱ U₀ U ∧
      (∀ T' : ℝ, 0 < T' → (T' : WithTop ℝ) ≤ Tstar →
        ∀ V : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
          IsQuasilinearSymmetricHyperbolicSolution (T' : WithTop ℝ) s 𝒪 𝒜₀ 𝒜 ℱ U₀ V →
          ∀ t ∈ Ico 0 T', V t = U t) ∧
      (Tstar = ⊤ ∨
        (∀ K : Set (Fin M → ℂ), IsCompact K → K ⊆ 𝒪 →
          ∃ t ∈ quasilinearTimeDom Tstar, ∃ x, sobolevVectorRep (by linarith) (U t) x ∉ K) ∨
        (∀ M_grad : ℝ, ∃ t ∈ quasilinearTimeDom Tstar, ∃ x,
          M_grad < ‖fderiv ℝ (sobolevVectorRep (by linarith) (U t)) x‖)) := by
  obtain ⟨Tstar, U, dtU, hTpos, hUc, hdtUc, hderiv, hU0, hC1, hpt, hpde, huniq, hcont⟩ :=
    exists_km_maximal_solution hSys hs U₀ hK₀ hK₀_sub hU₀
  refine ⟨Tstar, U, hTpos, ⟨hs, dtU, hTpos, hUc, hdtUc, hderiv, hU0, hC1, hpt, hpde⟩, ?_, hcont⟩
  intro T' hT'pos hT'le V ⟨_, dtV, _, hVc, hdtVc, hVd, hV0, _, hVpt, hVpde⟩
  have hdom : quasilinearTimeDom (T' : WithTop ℝ) = Ico 0 T' := by
    ext t; simp [quasilinearTimeDom]
  rw [hdom] at hVc hdtVc hVd hVpt hVpde
  exact huniq T' hT'pos hT'le V dtV hVc hdtVc hVd hV0 (fun t ht x ↦ (hVpt t ht x).1) hVpde

section LinearCorollaries
variable {d M : ℕ} {T c₀ C₀ s : ℝ}
  {A₀ : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
  {A : Fin d → ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
  {B : ℝ → CoordinateSpace d → Matrix (Fin M) (Fin M) ℂ}
/-- Existence and `[0, T]`-uniqueness of classical `H^s` solutions to uniformly coercive smooth
linear symmetric hyperbolic Cauchy problems (`s ≥ 1`). -/
theorem linearSymmetricHyperbolic_existsUnique
    (hSys : IsUniformLinearSymmetricHyperbolic T c₀ C₀ A₀ A B) (hs : 1 ≤ s)
    (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ))
    (F : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)) (hF : ContinuousOn F (Icc 0 T)) :
    ∃ U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
      IsLinearSymmetricHyperbolicSolution T s A₀ A B U₀ F U ∧
      ∀ V : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
        IsLinearSymmetricHyperbolicSolution T s A₀ A B U₀ F V → ∀ t ∈ Icc 0 T, V t = U t := by
  obtain ⟨_, _, _, _, hAll⟩ := friedrichsKato_linear_symmetricHyperbolic hSys hs
  obtain ⟨U, hSol, hUniq, _⟩ := hAll U₀ F hF; exact ⟨U, hSol, hUniq⟩

/-- Uniform exponential `H^s` energy bound for all classical `H^s` solutions of a uniformly coercive
smooth linear symmetric hyperbolic system (`s ≥ 1`), with constants independent of `(U₀, F)`. -/
theorem linearSymmetricHyperbolic_energy_bound
    (hSys : IsUniformLinearSymmetricHyperbolic T c₀ C₀ A₀ A B) (hs : 1 ≤ s) :
    ∃ (C_E γ : ℝ), 0 < C_E ∧ 0 ≤ γ ∧
      ∀ (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ))
        (F : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)), ContinuousOn F (Icc 0 T) →
        ∀ U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
          IsLinearSymmetricHyperbolicSolution T s A₀ A B U₀ F U →
          ∀ t ∈ Icc 0 T, sqrt (∑ α, ‖U t α‖ ^ 2) ≤
            C_E * exp (γ * t) * (sqrt (∑ α, ‖U₀ α‖ ^ 2) +
              ∫ τ in (0 : ℝ)..t, sqrt (∑ α, ‖F τ α‖ ^ 2)) := by
  obtain ⟨C_E, γ, hC, hγ, hAll⟩ := friedrichsKato_linear_symmetricHyperbolic hSys hs
  refine ⟨C_E, γ, hC, hγ, fun U₀ F hF U hSol t ht ↦ ?_⟩
  obtain ⟨_, _, hUniq, hBound⟩ := hAll U₀ F hF; rw [hUniq U hSol t ht]; exact hBound t ht

/-- Zero-data uniqueness: every classical `H^s` solution of a homogeneous uniformly coercive smooth
linear symmetric hyperbolic system with zero initial datum vanishes identically on `[0, T]`. -/
theorem linearSymmetricHyperbolic_eq_zero_of_zero_data
    (hSys : IsUniformLinearSymmetricHyperbolic T c₀ C₀ A₀ A B) (hs : 1 ≤ s)
    {U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    (hSol : IsLinearSymmetricHyperbolicSolution T s A₀ A B 0 0 U)
    {t : ℝ} (ht : t ∈ Icc 0 T) : U t = 0 := by
  obtain ⟨_, _, hUniq⟩ := linearSymmetricHyperbolic_existsUnique hSys hs 0 0 continuousOn_const
  exact (hUniq U hSol t ht).trans
    (hUniq 0 (isLinearSymmetricHyperbolicSolution_zero hs A₀ A B) t ht).symm
end LinearCorollaries

section QuasilinearCorollaries
variable {d M : ℕ} {𝒪 : Set (Fin M → ℂ)}
  {𝒜₀ : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ}
  {𝒜 : Fin d → (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ} {ℱ : (Fin M → ℂ) → (Fin M → ℂ)}
/-- Global existence versus compact-escape or spatial-gradient blow-up dichotomy for smooth
quasilinear symmetric hyperbolic Cauchy problems (`s > d / 2 + 1`). -/
theorem quasilinear_global_or_compact_escape_or_grad_unbounded
    (hSys : IsSmoothQuasilinearSymmetricHyperbolic 𝒪 𝒜₀ 𝒜 ℱ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)} {K₀ : Set (Fin M → ℂ)} (hK₀ : IsCompact K₀)
    (hK₀_sub : K₀ ⊆ 𝒪) (hU₀ : ∀ x, sobolevVectorRep (by linarith) U₀ x ∈ K₀) :
    ∃ (Tstar : WithTop ℝ) (U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)),
      (0 : WithTop ℝ) < Tstar ∧ IsQuasilinearSymmetricHyperbolicSolution Tstar s 𝒪 𝒜₀ 𝒜 ℱ U₀ U ∧
      (Tstar = ⊤ ∨
        (Tstar < ⊤ ∧
          ((∀ K : Set (Fin M → ℂ), IsCompact K → K ⊆ 𝒪 →
              ∃ t ∈ quasilinearTimeDom Tstar, ∃ x, sobolevVectorRep (by linarith) (U t) x ∉ K) ∨
            (∀ M_grad : ℝ, ∃ t ∈ quasilinearTimeDom Tstar, ∃ x,
              M_grad < ‖fderiv ℝ (sobolevVectorRep (by linarith) (U t)) x‖)))) := by
  obtain ⟨Tstar, U, hTpos, hSol, _, hCont⟩ :=
    katoMajda_quasilinear_symmetricHyperbolic hSys hs U₀ hK₀ hK₀_sub hU₀
  refine ⟨Tstar, U, hTpos, hSol, ?_⟩
  rcases eq_or_lt_of_le (le_top : Tstar ≤ ⊤) with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr ⟨hlt, hCont.resolve_left hlt.ne⟩

/-- **Global existence from a priori compact-range and gradient bounds**: if every classical `H^s`
solution stays within a fixed compact subset `K ⊆ 𝒪` with uniformly bounded spatial Fréchet
derivative, then a global solution exists on `[0, ∞)`. -/
theorem quasilinear_global_of_compact_and_grad_bounded
    (hSys : IsSmoothQuasilinearSymmetricHyperbolic 𝒪 𝒜₀ 𝒜 ℱ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)} {K₀ : Set (Fin M → ℂ)} (hK₀ : IsCompact K₀)
    (hK₀_sub : K₀ ⊆ 𝒪) (hU₀ : ∀ x, sobolevVectorRep (by linarith) U₀ x ∈ K₀)
    {K : Set (Fin M → ℂ)} (hK : IsCompact K) (hK_sub : K ⊆ 𝒪) (M_grad : ℝ)
    (hapriori : ∀ (T' : WithTop ℝ) (V : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)),
      IsQuasilinearSymmetricHyperbolicSolution T' s 𝒪 𝒜₀ 𝒜 ℱ U₀ V →
      ∀ t ∈ quasilinearTimeDom T', ∀ x,
        sobolevVectorRep (by linarith) (V t) x ∈ K ∧
        ‖fderiv ℝ (sobolevVectorRep (by linarith) (V t)) x‖ ≤ M_grad) :
    ∃ U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
      IsQuasilinearSymmetricHyperbolicSolution ⊤ s 𝒪 𝒜₀ 𝒜 ℱ U₀ U := by
  obtain ⟨Tstar, U, _, hSol, _, hCont⟩ :=
    katoMajda_quasilinear_symmetricHyperbolic hSys hs U₀ hK₀ hK₀_sub hU₀
  rcases hCont with rfl | hEsc | hGrad
  · exact ⟨U, hSol⟩
  · obtain ⟨t, ht, x, hx⟩ := hEsc K hK hK_sub; exact (hx (hapriori Tstar U hSol t ht x).1).elim
  · obtain ⟨t, ht, x, hx⟩ := hGrad M_grad
    exact (not_lt_of_ge (hapriori Tstar U hSol t ht x).2 hx).elim
end QuasilinearCorollaries
end TauCeti
