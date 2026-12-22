module

public import PaperLib.Dynamics.NonautonomousDichotomy.CaratheodorySmooth
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Quadratic Lyapunov Forms and Hyperbolic Cone Decay

This module develops the geometric and analytic Lyapunov-cone machinery for Step 3 of the
nonautonomous Sternberg-type smooth linearization theorem:

- operator-norm continuity of invertible whole-line linear evolution families on finite-dimensional
  real normed spaces and their uniform exponential dichotomy projections;
- quadratic Lyapunov forms $V_+(t, v)$ and $V_-(t, v)$ built from a Euclidean coordinate
  equivalence, their uniform quadratic equivalence $c_1 \|v\|^2 \le V_+ + V_- \le c_2 \|v\|^2$,
  smoothness and uniform derivative bounds, and almost-everywhere time differentiation along mild
  Carathéodory trajectories;
- global monotonicity of the cone functional $2 V_+ - V_-$ (and symmetrically $2 V_- - V_+$) under
  small-Lipschitz perturbations, yielding forward/backward cone invariance and exponential decay
  along trajectories entering the stable/unstable sectors.

## Main declarations

- `Dynamics.FlatConjLyapEquiv`: Euclidean coordinate equivalence equipped with an invertible
  exponentially-bounded whole-line evolution family and uniform exponential dichotomy projection.
- `Dynamics.FlatConjLyapEquiv.VPlus`, `Dynamics.FlatConjLyapEquiv.VMinus`: quadratic Lyapunov forms
  $V_+(t, v)$ and $V_-(t, v)$ with uniform coercivity, smoothness, and derivative bounds.
- `Dynamics.FlatConjLyapEquiv.norm_le_coneDecay_forward`,
  `Dynamics.FlatConjLyapEquiv.norm_le_coneDecay_backward`: forward and backward sector exponential
  decay along mild Carathéodory trajectories.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace NNReal Pointwise Topology

namespace Dynamics

/-! ### 1. Operator-norm continuity of finite-dimensional invertible evolution families -/

section EvolContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real normed space, pointwise continuity of a family of continuous
linear maps implies operator-norm continuity. -/
theorem flatConj_continuous_clm_of_apply {α F : Type*} [TopologicalSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : α → E →L[ℝ] F}
    (hg : ∀ v : E, Continuous (fun a ↦ g a v)) : Continuous g := by
  let d := Module.finrank ℝ E
  let e₁ : E ≃L[ℝ] Fin d → ℝ := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let e₂ : (E →L[ℝ] F) ≃L[ℝ] Fin d → F :=
    (e₁.arrowCongr (ContinuousLinearEquiv.refl ℝ F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  have hcomp : g = fun a ↦ e₂.symm (e₂ (g a)) := by ext a v; simp
  rw [hcomp]
  refine e₂.symm.continuous.comp (continuous_pi fun i ↦ ?_)
  have heval : (fun a ↦ e₂ (g a) i) = fun a ↦ g a (e₁.symm (Pi.single i 1)) := by ext a; rfl
  rw [heval]; exact hg (e₁.symm (Pi.single i 1))

/-- For an invertible whole-line evolution family on a finite-dimensional real normed space,
$t \mapsto T(t, s)$ is operator-norm continuous. -/
theorem flatConj_continuous_evol_fst {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsInvertibleWholeLineEvol T)
    (s : ℝ) : Continuous (fun t ↦ T t s) :=
  flatConj_continuous_clm_of_apply (hT.continuous s)

/-- For an invertible whole-line evolution family on a finite-dimensional real normed space,
$s \mapsto T(t, s)$ is operator-norm continuous. -/
theorem flatConj_continuous_evol_snd {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsInvertibleWholeLineEvol T)
    (t : ℝ) : Continuous (fun s ↦ T t s) := by
  have h0_inv : Continuous (fun s ↦ T 0 s) := by
    rw [continuous_iff_continuousAt]
    intro s₀
    have hinv : ∀ s, (T s 0).IsInvertible := fun s ↦
      ⟨{ toLinearMap := (T s 0).toLinearMap
         invFun := T 0 s
         left_inv := hT.comp_symm_apply 0 s
         right_inv := hT.comp_symm_apply s 0
         continuous_toFun := (T s 0).continuous
         continuous_invFun := (T 0 s).continuous }, rfl⟩
    have hinv_eq : ∀ s, (T s 0).inverse = T 0 s := fun s ↦ by
      obtain ⟨e, he⟩ := hinv s
      ext v
      have h1 : (T s 0) ((T s 0).inverse v) = v := by
        rw [← he, ContinuousLinearMap.inverse_equiv]
        exact e.apply_symm_apply v
      have h2 := congrArg (T 0 s) h1
      simpa only [hT.comp_symm_apply 0 s] using h2
    have hcd : ContinuousAt (fun s : ℝ ↦ (T s 0).inverse) s₀ :=
      (ContDiffAt.clm_inverse (n := 0) (𝕜 := ℝ)
        (contDiffAt_zero.mpr ⟨univ, univ_mem,
          (flatConj_continuous_evol_fst hT 0).continuousOn⟩) (hinv s₀)).continuousAt
    exact hcd.congr (Eventually.of_forall hinv_eq)
  have heq : (fun s ↦ T t s) = fun s ↦ (T t 0).comp (T 0 s) := by
    ext s v; exact (hT.comp_apply t 0 s v).symm
  rw [heq]
  exact (ContinuousLinearMap.compL ℝ E E E (T t 0)).continuous.comp h0_inv

/-- Joint operator-norm continuity of $(t, s) \mapsto T(t, s)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem flatConj_continuous_evol_uncurry {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) : Continuous (fun p : ℝ × ℝ ↦ T p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ T p.1 p.2) = fun p ↦ (T p.1 0).comp (T 0 p.2) := by
    ext ⟨t, s⟩ v; exact (hT.comp_apply t 0 s v).symm
  rw [heq]
  exact (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
    (((flatConj_continuous_evol_fst hT 0).comp continuous_fst).prodMk
      ((flatConj_continuous_evol_snd hT 0).comp continuous_snd))

/-- Operator-norm continuity of the dichotomy projection $t \mapsto P(t)$ whenever
$T(t, s) \circ P(s) = P(t) \circ T(t, s)$ for all $t, s$. -/
theorem flatConj_continuous_proj {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsInvertibleWholeLineEvol T)
    {P : ℝ → E →L[ℝ] E} (hcomm : ∀ t s, (T t s).comp (P s) = (P t).comp (T t s)) :
    Continuous P := by
  have heq : P = fun t ↦ (T t 0).comp ((P 0).comp (T 0 t)) := by
    ext t v
    have hc := DFunLike.congr_fun (hcomm t 0) (T 0 t v)
    simp only [ContinuousLinearMap.comp_apply, hT.comp_symm_apply t 0] at hc
    exact hc.symm
  rw [heq]
  exact (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
    ((flatConj_continuous_evol_fst hT 0).prodMk
      ((ContinuousLinearMap.compL ℝ E E E (P 0)).continuous.comp
        (flatConj_continuous_evol_snd hT 0)))

end EvolContinuity

/-! ### 2. Quadratic Lyapunov forms $V_+$, $V_-$ and their analytic properties -/

section LyapunovForms

/-- Exponential decay integral on $(t, \infty)$:
$\int_t^\infty c e^{r t} e^{-r \tau} d\tau = c / r$. -/
private lemma flatConj_integral_exp_Ioi {c r t : ℝ} (hr : 0 < r) :
    IntegrableOn (fun τ : ℝ ↦ c * Real.exp (r * t) * Real.exp (-r * τ)) (Ioi t) ∧
      ∫ τ in Ioi t, c * Real.exp (r * t) * Real.exp (-r * τ) = c / r := by
  refine ⟨(integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) t).const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr) t]
  have hexp : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc c * Real.exp (r * t) * (-Real.exp (-r * t) / -r)
      = c * (Real.exp (r * t) * Real.exp (-r * t)) / r := by ring
    _ = c / r := by rw [hexp, mul_one]

/-- Exponential decay integral on $(-\infty, t]$:
$\int_{-\infty}^t c e^{-r t} e^{r \tau} d\tau = c / r$. -/
private lemma flatConj_integral_exp_Iic {c r t : ℝ} (hr : 0 < r) :
    IntegrableOn (fun τ : ℝ ↦ c * Real.exp (-r * t) * Real.exp (r * τ)) (Iic t) ∧
      ∫ τ in Iic t, c * Real.exp (-r * t) * Real.exp (r * τ) = c / r := by
  refine ⟨(integrableOn_exp_mul_Iic hr t).const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Iic hr t]
  have hexp : Real.exp (-r * t) * Real.exp (r * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc c * Real.exp (-r * t) * (Real.exp (r * t) / r)
      = c * (Real.exp (-r * t) * Real.exp (r * t)) / r := by ring
    _ = c / r := by rw [hexp, mul_one]

private lemma flatConj_hasDerivAt_integral_Ioi {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → F} (hf_cont : Continuous f)
    (hf_int : ∀ s : ℝ, IntegrableOn f (Ioi s)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ τ in Ioi s, f τ) (-f t) t := by
  have heq : (fun s ↦ ∫ τ in Ioi s, f τ) =
      fun s ↦ (∫ τ in Ioi 0, f τ) - ∫ τ in (0 : ℝ)..s, f τ :=
    funext fun s ↦
      eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi (hf_int 0) (hf_int s))
  rw [heq]
  exact ((hasDerivAt_const t _).sub
    (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt)).congr_deriv
    (zero_sub _)

private lemma flatConj_hasDerivAt_integral_Iic {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → F} (hf_cont : Continuous f)
    (hf_int : ∀ s : ℝ, IntegrableOn f (Iic s)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ τ in Iic s, f τ) (f t) t := by
  have heq : (fun s ↦ ∫ τ in Iic s, f τ) =
      fun s ↦ (∫ τ in Iic 0, f τ) + ∫ τ in (0 : ℝ)..s, f τ :=
    funext fun s ↦ eq_add_of_sub_eq' (intervalIntegral.integral_Iic_sub_Iic (hf_int 0) (hf_int s))
  rw [heq]
  exact ((hasDerivAt_const t _).add
    (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt)).congr_deriv
    (zero_add _)

/-- Smoothness and explicit derivatives of any quadratic form $x \mapsto B x x$. -/
private lemma flatConj_contDiff_quadForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) : ContDiff ℝ ∞ (fun x : F ↦ B x x) :=
  B.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)

private lemma flatConj_hasFDerivAt_quadForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : F →L[ℝ] F →L[ℝ] ℝ} (hsym : ∀ u v, B u v = B v u) (x : F) :
    HasFDerivAt (fun y : F ↦ B y y) ((2 : ℝ) • B x) x := by
  have h := B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
  refine h.congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, id_eq]
  rw [hsym v x]; ring

lemma flatConj_norm_iteratedFDeriv_quadForm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hsym : ∀ u v, B u v = B v u) (j : ℕ) (x : F) :
    ‖iteratedFDeriv ℝ j (fun y : F ↦ B y y) x‖ ≤
      match j with
      | 0 => ‖B‖ * ‖x‖ ^ 2
      | 1 => 2 * ‖B‖ * ‖x‖
      | 2 => 2 * ‖B‖
      | _ + 3 => 0 := by
  have hfd : fderiv ℝ (fun y : F ↦ B y y) = ((2 : ℝ) • B : F →L[ℝ] F →L[ℝ] ℝ) := by
    ext y v; rw [(flatConj_hasFDerivAt_quadForm hsym y).fderiv]; rfl
  match j with
  | 0 =>
    rw [norm_iteratedFDeriv_zero]
    simpa [mul_assoc, sq] using B.le_opNorm₂ x x
  | 1 =>
    rw [norm_iteratedFDeriv_one, hfd]
    change ‖(2 : ℝ) • B x‖ ≤ 2 * ‖B‖ * ‖x‖
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (B.le_opNorm x) zero_le_two
  | 2 =>
    rw [show (2 : ℕ) = 1 + 1 from rfl, norm_iteratedFDeriv_fderiv.symm, hfd]
    rw [norm_iteratedFDeriv_one, ((2 : ℝ) • B).fderiv, norm_smul, Real.norm_of_nonneg zero_le_two]
  | m + 3 =>
    rw [show m + 3 = (m + 2) + 1 from rfl, ← norm_iteratedFDeriv_fderiv, hfd]
    rw [show m + 2 = (m + 1) + 1 from rfl, ← norm_iteratedFDeriv_fderiv]
    have hconst : fderiv ℝ (fun y : F ↦ ((2 : ℝ) • B : F →L[ℝ] F →L[ℝ] ℝ) y) =
        fun _ ↦ ((2 : ℝ) • B : F →L[ℝ] F →L[ℝ] ℝ) :=
      funext fun y ↦ ((2 : ℝ) • B).fderiv (x := y)
    rw [hconst, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]

/-- Euclidean coordinate equivalence $e_E : E \simeq_L \mathbb{R}^d$ equipped with an invertible
exponentially-bounded whole-line evolution family $T$ and a uniform exponential dichotomy
projection $P$ with rate $\gamma_0 > 0$ and constant $N \ge 1$. -/
structure FlatConjLyapEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] where
  /-- Whole-line invertible linear evolution family. -/
  T : ℝ → ℝ → E →L[ℝ] E
  /-- Invertible evolution family witness for `T`. -/
  hT : IsInvertibleWholeLineEvol T
  /-- Two-sided exponential norm prefactor. -/
  K : ℝ
  /-- Two-sided exponential growth rate. -/
  a : ℝ
  /-- Positivity of `K`. -/
  hK : 0 < K
  /-- Positivity of `a`. -/
  ha : 0 < a
  /-- Two-sided exponential operator norm bound for `T`. -/
  hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|)
  /-- Uniform exponential dichotomy decay rate. -/
  γ₀ : ℝ
  /-- Uniform exponential dichotomy prefactor. -/
  N : ℝ
  /-- Uniform exponential dichotomy projection family. -/
  P : ℝ → E →L[ℝ] E
  /-- Positivity of `γ₀`. -/
  hγ₀ : 0 < γ₀
  /-- Lower bound `1 ≤ N`. -/
  hN : 1 ≤ N
  /-- Idempotence of each dichotomy projection `P t`. -/
  hidem : ∀ t : ℝ, IsIdempotentElem (P t)
  /-- Equivariance of `T` and `P`. -/
  hcomm : ∀ t s : ℝ, (T t s).comp (P s) = (P t).comp (T t s)
  /-- Forward exponential decay on the stable subspace. -/
  hfwd : ∀ t s : ℝ, s ≤ t → ‖(T t s).comp (P s)‖ ≤ N * Real.exp (-γ₀ * (t - s))
  /-- Backward exponential decay on the unstable subspace. -/
  hbwd : ∀ t s : ℝ, t ≤ s →
    ‖(T t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤ N * Real.exp (-γ₀ * (s - t))
  /-- Linear homeomorphism to `EuclideanSpace ℝ (Fin d)`. -/
  eE : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

namespace FlatConjLyapEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Construct `FlatConjLyapEquiv` from `IsInvertibleWholeLineEvol`, exponential growth bounds, and
`HasUniformContMuDichotomyOn univ T Real.exp`. -/
noncomputable def ofDichotomy {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsInvertibleWholeLineEvol T)
    {K a : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    (h0 : HasUniformContMuDichotomyOn univ T Real.exp) : FlatConjLyapEquiv E := by
  let ν := Classical.choose h0
  have hν_spec := Classical.choose_spec h0
  let N := Classical.choose hν_spec
  have hN_spec := Classical.choose_spec hν_spec
  let P := Classical.choose hN_spec
  have hdich : HasContMuDichotomyOnWith univ T P Real.exp ν 0 N := Classical.choose_spec hN_spec
  have hdich_sh : HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp 0) P Real.exp ν 0 N :=
    hdich.congr_evol fun t _ s _ ↦ by simp [shiftedEvol_exp]
  have hcomm := hdich_sh.comm_all hT
  have hidem : ∀ t : ℝ, IsIdempotentElem (P t) := fun t ↦ hdich.2.2.2.1 t (mem_univ _)
  have hfwd : ∀ t s : ℝ, s ≤ t → ‖(T t s).comp (P s)‖ ≤ N * Real.exp (-ν * (t - s)) :=
    fun t s hst ↦ by
      have hf := hdich.2.2.2.2.2.2.1 t (mem_univ _) s (mem_univ _) hst
      rwa [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul, mul_comm (t - s) (-ν)] at hf
  have hbwd : ∀ t s : ℝ, t ≤ s →
      ‖(T t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤ N * Real.exp (-ν * (s - t)) :=
    fun t s hts ↦ by
      have hb := hdich.2.2.2.2.2.2.2 t (mem_univ _) s (mem_univ _) hts
      rw [hT.contEvolBack_eq (hidem s) (hcomm s t)] at hb
      have hQQ : ((T t s).comp (ContinuousLinearMap.id ℝ E - P s)).comp
          (ContinuousLinearMap.id ℝ E - P s) =
          (T t s).comp (ContinuousLinearMap.id ℝ E - P s) := by
        ext x
        have hPP : P s (P s x) = P s x := DFunLike.congr_fun (hidem s).eq x
        simp [hPP]
      rwa [hQQ, Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul,
        mul_comm (s - t) (-ν)] at hb
  exact
    { T := T, hT := hT, K := K, a := a, hK := hK, ha := ha, hbound := hbound
      γ₀ := ν, N := N, P := P, hγ₀ := hdich.1, hN := hdich.2.2.1, hidem := hidem
      hcomm := hcomm, hfwd := hfwd, hbwd := hbwd
      eE := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm }

variable (D : FlatConjLyapEquiv E)

/-- Complementary unstable projection $Q(t) = \mathrm{Id} - P(t)$. -/
noncomputable def Q (t : ℝ) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - D.P t

/-- Half dichotomy rate $\gamma' = \gamma_0 / 2 > 0$. -/
noncomputable def γ' : ℝ := D.γ₀ / 2

lemma γ'_pos : 0 < D.γ' := half_pos D.hγ₀

lemma two_mul_γ' : 2 * D.γ' = D.γ₀ := by dsimp only [γ']; ring

lemma Q_idem (t : ℝ) : IsIdempotentElem (D.Q t) := by
  ext x
  have hPP : D.P t (D.P t x) = D.P t x := DFunLike.congr_fun (D.hidem t).eq x
  simp [Q, hPP]

lemma Q_comm (t s : ℝ) : (D.T t s).comp (D.Q s) = (D.Q t).comp (D.T t s) := by
  ext x
  have hc := DFunLike.congr_fun (D.hcomm t s) x
  simp only [Q, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    map_sub] at hc ⊢
  rw [hc]

lemma P_norm_le (t : ℝ) : ‖D.P t‖ ≤ D.N := by
  simpa [D.hT.diag t] using D.hfwd t t le_rfl

lemma Q_norm_le (t : ℝ) : ‖D.Q t‖ ≤ D.N := by
  simpa [Q, D.hT.diag t] using D.hbwd t t le_rfl

lemma P_conj (t : ℝ) : D.P t = (D.T t 0).comp ((D.P 0).comp (D.T 0 t)) := by
  ext x
  have hc := DFunLike.congr_fun (D.hcomm t 0) (D.T 0 t x)
  simp only [ContinuousLinearMap.comp_apply, D.hT.comp_symm_apply t 0] at hc
  exact hc.symm

lemma Q_conj (t : ℝ) : D.Q t = (D.T t 0).comp ((D.Q 0).comp (D.T 0 t)) := by
  ext x
  have hc := DFunLike.congr_fun (D.Q_comm t 0) (D.T 0 t x)
  simp only [ContinuousLinearMap.comp_apply, D.hT.comp_symm_apply t 0] at hc
  exact hc.symm

lemma TP_eq (τ t : ℝ) : (D.T τ t).comp (D.P t) = ((D.T τ 0).comp (D.P 0)).comp (D.T 0 t) := by
  rw [D.P_conj t, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
    D.hT.comp τ t 0]

lemma TQ_eq (τ t : ℝ) : (D.T τ t).comp (D.Q t) = ((D.T τ 0).comp (D.Q 0)).comp (D.T 0 t) := by
  rw [D.Q_conj t, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
    D.hT.comp τ t 0]

/-- Symmetric continuous bilinear form kernel on $E$ pulling back the Euclidean inner product via a
linear operator $L : E \to_L E$: $(u, v) \mapsto \langle e_E(L u), e_E(L v) \rangle$. -/
noncomputable def gramBilin (L : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).bilinearComp
    (D.eE.toContinuousLinearMap.comp L) (D.eE.toContinuousLinearMap.comp L)

@[simp]
lemma gramBilin_apply (L : E →L[ℝ] E) (u v : E) :
    D.gramBilin L u v = ⟪D.eE (L u), D.eE (L v)⟫_ℝ := rfl

lemma gramBilin_diag (L : E →L[ℝ] E) (v : E) :
    D.gramBilin L v v = ‖D.eE (L v)‖ ^ 2 := by
  rw [gramBilin_apply, real_inner_self_eq_norm_sq]

lemma gramBilin_symm (L : E →L[ℝ] E) (u v : E) :
    D.gramBilin L u v = D.gramBilin L v u := by
  rw [gramBilin_apply, gramBilin_apply, real_inner_comm]

lemma norm_gramBilin_le (L : E →L[ℝ] E) :
    ‖D.gramBilin L‖ ≤ ‖D.eE.toContinuousLinearMap‖ ^ 2 * ‖L‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [gramBilin_apply]
  have h1 : ‖D.eE (L u)‖ ≤ ‖D.eE.toContinuousLinearMap‖ * (‖L‖ * ‖u‖) :=
    (D.eE.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (L.le_opNorm u) (norm_nonneg _))
  have h2 : ‖D.eE (L v)‖ ≤ ‖D.eE.toContinuousLinearMap‖ * (‖L‖ * ‖v‖) :=
    (D.eE.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg _))
  calc ‖⟪D.eE (L u), D.eE (L v)⟫_ℝ‖ ≤ ‖D.eE (L u)‖ * ‖D.eE (L v)‖ := norm_inner_le_norm _ _
    _ ≤ (‖D.eE.toContinuousLinearMap‖ * (‖L‖ * ‖u‖)) *
        (‖D.eE.toContinuousLinearMap‖ * (‖L‖ * ‖v‖)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = ‖D.eE.toContinuousLinearMap‖ ^ 2 * ‖L‖ ^ 2 * ‖u‖ * ‖v‖ := by ring

lemma continuous_gramBilin {g : ℝ → E →L[ℝ] E} (hg : Continuous g) :
    Continuous (fun τ ↦ D.gramBilin (g τ)) := by
  refine flatConj_continuous_clm_of_apply fun u ↦ flatConj_continuous_clm_of_apply fun v ↦ ?_
  simp only [gramBilin_apply]
  have hgu : Continuous (fun τ ↦ D.eE (g τ u)) :=
    D.eE.continuous.comp ((ContinuousLinearMap.apply ℝ E u).continuous.comp hg)
  have hgv : Continuous (fun τ ↦ D.eE (g τ v)) :=
    D.eE.continuous.comp ((ContinuousLinearMap.apply ℝ E v).continuous.comp hg)
  exact hgu.inner hgv

/-- Forward bilinear Lyapunov form
$B_+(t) = \int_t^\infty e^{2\gamma'(\tau - t)} \langle e_E(T(\tau, t) P(t) \cdot),
e_E(T(\tau, t) P(t) \cdot) \rangle\,d\tau$. -/
noncomputable def BPlus (t : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∫ τ in Ioi t, Real.exp (2 * D.γ' * (τ - t)) • D.gramBilin ((D.T τ t).comp (D.P t))

/-- Backward bilinear Lyapunov form
$B_-(t) = \int_{-\infty}^t e^{2\gamma'(t - \tau)} \langle e_E(T(\tau, t) Q(t) \cdot),
e_E(T(\tau, t) Q(t) \cdot) \rangle\,d\tau$. -/
noncomputable def BMinus (t : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∫ τ in Iic t, Real.exp (2 * D.γ' * (t - τ)) • D.gramBilin ((D.T τ t).comp (D.Q t))

/-- Forward quadratic Lyapunov form $V_+(t, v) = B_+(t)(v, v)$. -/
noncomputable def VPlus (t : ℝ) (v : E) : ℝ := D.BPlus t v v

/-- Backward quadratic Lyapunov form $V_-(t, v) = B_-(t)(v, v)$. -/
noncomputable def VMinus (t : ℝ) (v : E) : ℝ := D.BMinus t v v

/-- Uniform operator-norm bound $C_V$ for $\|B_+(t)\|$ and $\|B_-(t)\|$. -/
noncomputable def lyapBilinBound : ℝ := ‖D.eE.toContinuousLinearMap‖ ^ 2 * D.N ^ 2 / D.γ₀

lemma lyapBilinBound_nonneg : 0 ≤ D.lyapBilinBound := by
  have := D.hγ₀; dsimp only [lyapBilinBound]; positivity

private lemma BPlus_integrand_cont (t : ℝ) :
    Continuous (fun τ ↦ Real.exp (2 * D.γ' * (τ - t)) •
      D.gramBilin ((D.T τ t).comp (D.P t))) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).smul
    (D.continuous_gramBilin (((ContinuousLinearMap.compL ℝ E E E).flip (D.P t)).continuous.comp
      (flatConj_continuous_evol_fst D.hT t)))

private lemma BMinus_integrand_cont (t : ℝ) :
    Continuous (fun τ ↦ Real.exp (2 * D.γ' * (t - τ)) •
      D.gramBilin ((D.T τ t).comp (D.Q t))) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).smul
    (D.continuous_gramBilin (((ContinuousLinearMap.compL ℝ E E E).flip (D.Q t)).continuous.comp
      (flatConj_continuous_evol_fst D.hT t)))

lemma BPlus_integrableOn_and_norm_le (t : ℝ) :
    IntegrableOn (fun τ ↦ Real.exp (2 * D.γ' * (τ - t)) •
        D.gramBilin ((D.T τ t).comp (D.P t))) (Ioi t) ∧
      ‖D.BPlus t‖ ≤ D.lyapBilinBound := by
  set c : ℝ := ‖D.eE.toContinuousLinearMap‖ ^ 2 * D.N ^ 2
  obtain ⟨hexp_i, hexp_v⟩ := flatConj_integral_exp_Ioi (c := c) (r := D.γ₀) (t := t) D.hγ₀
  have hdom : ∀ᵐ τ ∂volume.restrict (Ioi t),
      ‖Real.exp (2 * D.γ' * (τ - t)) • D.gramBilin ((D.T τ t).comp (D.P t))‖ ≤
        c * Real.exp (D.γ₀ * t) * Real.exp (-D.γ₀ * τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc Real.exp (2 * D.γ' * (τ - t)) * ‖D.gramBilin ((D.T τ t).comp (D.P t))‖
        ≤ Real.exp (2 * D.γ' * (τ - t)) *
            (‖D.eE.toContinuousLinearMap‖ ^ 2 * ‖(D.T τ t).comp (D.P t)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (D.norm_gramBilin_le _) (Real.exp_nonneg _)
      _ ≤ Real.exp (2 * D.γ' * (τ - t)) *
            (‖D.eE.toContinuousLinearMap‖ ^ 2 * (D.N * Real.exp (-D.γ₀ * (τ - t))) ^ 2) := by
            gcongr; exact D.hfwd τ t (le_of_lt hτ)
      _ = c * Real.exp (D.γ₀ * t) * Real.exp (-D.γ₀ * τ) := by
            rw [mul_pow, ← Real.exp_natCast_mul, D.two_mul_γ',
              show D.N ^ 2 * Real.exp ((2 : ℕ) * (-D.γ₀ * (τ - t))) =
                D.N ^ 2 * Real.exp ((2 : ℕ) * (-D.γ₀ * (τ - t))) from rfl]
            have h1 : Real.exp (D.γ₀ * (τ - t)) * Real.exp ((2 : ℕ) * (-D.γ₀ * (τ - t))) =
                Real.exp (D.γ₀ * t) * Real.exp (-D.γ₀ * τ) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
            dsimp only [c]; linear_combination c * h1
  exact ⟨hexp_i.mono' (D.BPlus_integrand_cont t).aestronglyMeasurable hdom,
    (MeasureTheory.norm_integral_le_of_norm_le hexp_i hdom).trans_eq hexp_v⟩

lemma BMinus_integrableOn_and_norm_le (t : ℝ) :
    IntegrableOn (fun τ ↦ Real.exp (2 * D.γ' * (t - τ)) •
        D.gramBilin ((D.T τ t).comp (D.Q t))) (Iic t) ∧
      ‖D.BMinus t‖ ≤ D.lyapBilinBound := by
  set c : ℝ := ‖D.eE.toContinuousLinearMap‖ ^ 2 * D.N ^ 2
  obtain ⟨hexp_i, hexp_v⟩ := flatConj_integral_exp_Iic (c := c) (r := D.γ₀) (t := t) D.hγ₀
  have hdom : ∀ᵐ τ ∂volume.restrict (Iic t),
      ‖Real.exp (2 * D.γ' * (t - τ)) • D.gramBilin ((D.T τ t).comp (D.Q t))‖ ≤
        c * Real.exp (-D.γ₀ * t) * Real.exp (D.γ₀ * τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with τ hτ
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc Real.exp (2 * D.γ' * (t - τ)) * ‖D.gramBilin ((D.T τ t).comp (D.Q t))‖
        ≤ Real.exp (2 * D.γ' * (t - τ)) *
            (‖D.eE.toContinuousLinearMap‖ ^ 2 * ‖(D.T τ t).comp (D.Q t)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (D.norm_gramBilin_le _) (Real.exp_nonneg _)
      _ ≤ Real.exp (2 * D.γ' * (t - τ)) *
            (‖D.eE.toContinuousLinearMap‖ ^ 2 * (D.N * Real.exp (-D.γ₀ * (t - τ))) ^ 2) := by
            gcongr; exact D.hbwd τ t hτ
      _ = c * Real.exp (-D.γ₀ * t) * Real.exp (D.γ₀ * τ) := by
            rw [mul_pow, ← Real.exp_natCast_mul, D.two_mul_γ']
            have h1 : Real.exp (D.γ₀ * (t - τ)) * Real.exp ((2 : ℕ) * (-D.γ₀ * (t - τ))) =
                Real.exp (-D.γ₀ * t) * Real.exp (D.γ₀ * τ) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
            dsimp only [c]; linear_combination c * h1
  exact ⟨hexp_i.mono' (D.BMinus_integrand_cont t).aestronglyMeasurable hdom,
    (MeasureTheory.norm_integral_le_of_norm_le hexp_i hdom).trans_eq hexp_v⟩

lemma norm_BPlus_le (t : ℝ) : ‖D.BPlus t‖ ≤ D.lyapBilinBound :=
  (D.BPlus_integrableOn_and_norm_le t).2

lemma norm_BMinus_le (t : ℝ) : ‖D.BMinus t‖ ≤ D.lyapBilinBound :=
  (D.BMinus_integrableOn_and_norm_le t).2

/-- Evaluation linear map $B \mapsto B u v$ on continuous bilinear forms. -/
private noncomputable def evalBilin (u v : E) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)

lemma BPlus_apply (t : ℝ) (u v : E) :
    D.BPlus t u v =
      ∫ τ in Ioi t, Real.exp (2 * D.γ' * (τ - t)) * ⟪D.eE (D.T τ t (D.P t u)),
        D.eE (D.T τ t (D.P t v))⟫_ℝ := by
  change evalBilin u v (D.BPlus t) = _
  rw [BPlus, ← (evalBilin u v).integral_comp_comm (D.BPlus_integrableOn_and_norm_le t).1]; rfl

lemma BMinus_apply (t : ℝ) (u v : E) :
    D.BMinus t u v =
      ∫ τ in Iic t, Real.exp (2 * D.γ' * (t - τ)) * ⟪D.eE (D.T τ t (D.Q t u)),
        D.eE (D.T τ t (D.Q t v))⟫_ℝ := by
  change evalBilin u v (D.BMinus t) = _
  rw [BMinus, ← (evalBilin u v).integral_comp_comm (D.BMinus_integrableOn_and_norm_le t).1]; rfl

lemma BPlus_symm (t : ℝ) (u v : E) : D.BPlus t u v = D.BPlus t v u := by
  rw [D.BPlus_apply, D.BPlus_apply]
  exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by rw [real_inner_comm]

lemma BMinus_symm (t : ℝ) (u v : E) : D.BMinus t u v = D.BMinus t v u := by
  rw [D.BMinus_apply, D.BMinus_apply]
  exact setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ by rw [real_inner_comm]

lemma VPlus_eq_integral (t : ℝ) (v : E) :
    D.VPlus t v =
      ∫ τ in Ioi t, Real.exp (2 * D.γ' * (τ - t)) * ‖D.eE (D.T τ t (D.P t v))‖ ^ 2 := by
  rw [VPlus, D.BPlus_apply]
  exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by rw [real_inner_self_eq_norm_sq]

lemma VMinus_eq_integral (t : ℝ) (v : E) :
    D.VMinus t v =
      ∫ τ in Iic t, Real.exp (2 * D.γ' * (t - τ)) * ‖D.eE (D.T τ t (D.Q t v))‖ ^ 2 := by
  rw [VMinus, D.BMinus_apply]
  exact setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ by rw [real_inner_self_eq_norm_sq]

lemma VPlus_nonneg (t : ℝ) (v : E) : 0 ≤ D.VPlus t v := by
  rw [D.VPlus_eq_integral]; exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity

lemma VMinus_nonneg (t : ℝ) (v : E) : 0 ≤ D.VMinus t v := by
  rw [D.VMinus_eq_integral]; exact setIntegral_nonneg measurableSet_Iic fun _ _ ↦ by positivity

lemma VPlus_smul (t c : ℝ) (v : E) : D.VPlus t (c • v) = c ^ 2 * D.VPlus t v := by
  simp only [VPlus, map_smul, smul_apply, smul_eq_mul]; ring

lemma VMinus_smul (t c : ℝ) (v : E) : D.VMinus t (c • v) = c ^ 2 * D.VMinus t v := by
  simp only [VMinus, map_smul, smul_apply, smul_eq_mul]; ring

/-- Lower norm bound on $E$ from the Euclidean frame $e_E$. -/
lemma norm_le_norm_eE_symm_mul (v : E) :
    ‖v‖ ≤ ‖D.eE.symm.toContinuousLinearMap‖ * ‖D.eE v‖ := by
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
    D.eE.symm.toContinuousLinearMap.le_opNorm (D.eE v)

/-- Uniform quadratic upper constant $c_2 > 0$ such that
$V_+(t, v) + V_-(t, v) \le c_2 \|v\|^2$. -/
noncomputable def lyapUpperConst : ℝ := 2 * D.lyapBilinBound + 1

lemma lyapUpperConst_pos : 0 < D.lyapUpperConst := by
  linarith [D.lyapBilinBound_nonneg, show D.lyapUpperConst = 2 * D.lyapBilinBound + 1 from rfl]

lemma VPlus_add_VMinus_le (t : ℝ) (v : E) :
    D.VPlus t v + D.VMinus t v ≤ D.lyapUpperConst * ‖v‖ ^ 2 := by
  have h1 : D.VPlus t v ≤ D.lyapBilinBound * ‖v‖ ^ 2 := by
    have hb : ‖D.VPlus t v‖ ≤ D.lyapBilinBound * ‖v‖ * ‖v‖ :=
      ((D.BPlus t).le_opNorm₂ v v).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (D.norm_BPlus_le t) (norm_nonneg v)) (norm_nonneg v))
    rw [Real.norm_of_nonneg (D.VPlus_nonneg t v)] at hb; simpa [mul_assoc, sq] using hb
  have h2 : D.VMinus t v ≤ D.lyapBilinBound * ‖v‖ ^ 2 := by
    have hb : ‖D.VMinus t v‖ ≤ D.lyapBilinBound * ‖v‖ * ‖v‖ :=
      ((D.BMinus t).le_opNorm₂ v v).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (D.norm_BMinus_le t) (norm_nonneg v)) (norm_nonneg v))
    rw [Real.norm_of_nonneg (D.VMinus_nonneg t v)] at hb; simpa [mul_assoc, sq] using hb
  dsimp only [lyapUpperConst]; nlinarith [sq_nonneg ‖v‖]

/-- Uniform quadratic lower constant $c_1 > 0$ such that
$c_1 \|v\|^2 \le V_+(t, v) + V_-(t, v)$. -/
noncomputable def lyapLowerConst : ℝ :=
  1 / (2 * (‖D.eE.symm.toContinuousLinearMap‖ + 1) ^ 2 * (D.K ^ 2 * (2 * D.a)))

lemma lyapLowerConst_pos : 0 < D.lyapLowerConst := by
  have h1 : 0 < ‖D.eE.symm.toContinuousLinearMap‖ + 1 := by
    linarith [norm_nonneg D.eE.symm.toContinuousLinearMap]
  have hK := D.hK; have ha := D.ha; dsimp only [lyapLowerConst]; positivity

lemma lyapLowerConst_mul_le_VPlus_add_VMinus (t : ℝ) (v : E) :
    D.lyapLowerConst * ‖v‖ ^ 2 ≤ D.VPlus t v + D.VMinus t v := by
  set S : ℝ := ‖D.eE.symm.toContinuousLinearMap‖ + 1
  have hS_pos : 0 < S := by linarith [norm_nonneg D.eE.symm.toContinuousLinearMap]
  have hpt_low : ∀ τ : ℝ, ∀ w : E,
      (1 / (S ^ 2 * D.K ^ 2)) * Real.exp (-2 * D.a * |t - τ|) * ‖w‖ ^ 2 ≤
        ‖D.eE (D.T τ t w)‖ ^ 2 := fun τ w ↦ by
    have hK_nn : 0 ≤ D.K * Real.exp (D.a * |t - τ|) := mul_nonneg D.hK.le (Real.exp_nonneg _)
    have h1 : ‖w‖ ≤ D.K * Real.exp (D.a * |t - τ|) * (S * ‖D.eE (D.T τ t w)‖) := by
      calc ‖w‖ = ‖D.T t τ (D.T τ t w)‖ := by rw [D.hT.comp_symm_apply t τ w]
        _ ≤ ‖D.T t τ‖ * ‖D.T τ t w‖ := (D.T t τ).le_opNorm _
        _ ≤ D.K * Real.exp (D.a * |t - τ|) * ‖D.T τ t w‖ :=
            mul_le_mul_of_nonneg_right (D.hbound t τ) (norm_nonneg _)
        _ ≤ D.K * Real.exp (D.a * |t - τ|) * (S * ‖D.eE (D.T τ t w)‖) :=
            mul_le_mul_of_nonneg_left
              ((D.norm_le_norm_eE_symm_mul _).trans
                (mul_le_mul_of_nonneg_right (by dsimp only [S]; linarith) (norm_nonneg _))) hK_nn
    have hsq := pow_le_pow_left₀ (norm_nonneg w) h1 2
    rw [mul_pow, mul_pow, mul_pow, ← Real.exp_natCast_mul] at hsq
    have hK := D.hK
    have hcancel : Real.exp (-2 * D.a * |t - τ|) * Real.exp ((2 : ℕ) * (D.a * |t - τ|)) = 1 := by
      rw [← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
    have hmul := mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (by positivity : 0 ≤ 1 / (S ^ 2 * D.K ^ 2))
        (Real.exp_nonneg (-2 * D.a * |t - τ|)))
    have hSK : S ^ 2 * D.K ^ 2 ≠ 0 := mul_ne_zero (by positivity) (by positivity)
    exact hmul.trans_eq (by
      linear_combination (1 / (S ^ 2 * D.K ^ 2) * (S ^ 2 * D.K ^ 2)) * ‖D.eE (D.T τ t w)‖ ^ 2 *
        hcancel + ‖D.eE (D.T τ t w)‖ ^ 2 * one_div_mul_cancel hSK)
  have hintP : IntegrableOn (fun τ ↦ Real.exp (2 * D.γ' * (τ - t)) *
      ‖D.eE (D.T τ t (D.P t v))‖ ^ 2) (Ioi t) :=
    ((evalBilin v v).integrable_comp (D.BPlus_integrableOn_and_norm_le t).1).congr
      (Eventually.of_forall fun τ ↦ by
        change Real.exp (2 * D.γ' * (τ - t)) *
          ⟪D.eE (D.T τ t (D.P t v)), D.eE (D.T τ t (D.P t v))⟫_ℝ = _
        rw [real_inner_self_eq_norm_sq])
  have hintQ : IntegrableOn (fun τ ↦ Real.exp (2 * D.γ' * (t - τ)) *
      ‖D.eE (D.T τ t (D.Q t v))‖ ^ 2) (Iic t) :=
    ((evalBilin v v).integrable_comp (D.BMinus_integrableOn_and_norm_le t).1).congr
      (Eventually.of_forall fun τ ↦ by
        change Real.exp (2 * D.γ' * (t - τ)) *
          ⟪D.eE (D.T τ t (D.Q t v)), D.eE (D.T τ t (D.Q t v))⟫_ℝ = _
        rw [real_inner_self_eq_norm_sq])
  have hlowP : ‖D.P t v‖ ^ 2 / (S ^ 2 * D.K ^ 2 * (2 * D.a)) ≤ D.VPlus t v := by
    obtain ⟨hexp_i, hexp_v⟩ := flatConj_integral_exp_Ioi
      (c := 1 / (S ^ 2 * D.K ^ 2) * ‖D.P t v‖ ^ 2) (r := 2 * D.a) (t := t) (by linarith [D.ha])
    rw [D.VPlus_eq_integral, show ‖D.P t v‖ ^ 2 / (S ^ 2 * D.K ^ 2 * (2 * D.a)) =
        (1 / (S ^ 2 * D.K ^ 2) * ‖D.P t v‖ ^ 2) / (2 * D.a) by field_simp, ← hexp_v]
    refine setIntegral_mono_on hexp_i hintP measurableSet_Ioi fun τ hτ ↦ ?_
    have hge1 : 1 ≤ Real.exp (2 * D.γ' * (τ - t)) :=
      Real.one_le_exp (mul_nonneg (by linarith [D.γ'_pos]) (sub_nonneg.mpr (le_of_lt hτ)))
    have habs : |t - τ| = τ - t := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hτ))]
    have he : Real.exp (2 * D.a * t) * Real.exp (-(2 * D.a) * τ) =
        Real.exp (-2 * D.a * |t - τ|) := by rw [habs, ← Real.exp_add]; congr 1; ring
    exact (by linear_combination 1 / (S ^ 2 * D.K ^ 2) * ‖D.P t v‖ ^ 2 * he :
      1 / (S ^ 2 * D.K ^ 2) * ‖D.P t v‖ ^ 2 * Real.exp (2 * D.a * t) * Real.exp (-(2 * D.a) * τ) =
        1 / (S ^ 2 * D.K ^ 2) * Real.exp (-2 * D.a * |t - τ|) * ‖D.P t v‖ ^ 2).trans_le
      ((hpt_low τ (D.P t v)).trans (le_mul_of_one_le_left (sq_nonneg _) hge1))
  have hlowQ : ‖D.Q t v‖ ^ 2 / (S ^ 2 * D.K ^ 2 * (2 * D.a)) ≤ D.VMinus t v := by
    obtain ⟨hexp_i, hexp_v⟩ := flatConj_integral_exp_Iic
      (c := 1 / (S ^ 2 * D.K ^ 2) * ‖D.Q t v‖ ^ 2) (r := 2 * D.a) (t := t) (by linarith [D.ha])
    rw [D.VMinus_eq_integral, show ‖D.Q t v‖ ^ 2 / (S ^ 2 * D.K ^ 2 * (2 * D.a)) =
        (1 / (S ^ 2 * D.K ^ 2) * ‖D.Q t v‖ ^ 2) / (2 * D.a) by field_simp, ← hexp_v]
    refine setIntegral_mono_on hexp_i hintQ measurableSet_Iic fun τ hτ ↦ ?_
    have hge1 : 1 ≤ Real.exp (2 * D.γ' * (t - τ)) :=
      Real.one_le_exp (mul_nonneg (by linarith [D.γ'_pos]) (sub_nonneg.mpr hτ))
    have habs : |t - τ| = t - τ := abs_of_nonneg (sub_nonneg.mpr hτ)
    have he : Real.exp (-(2 * D.a) * t) * Real.exp (2 * D.a * τ) =
        Real.exp (-2 * D.a * |t - τ|) := by rw [habs, ← Real.exp_add]; congr 1; ring
    exact (by linear_combination 1 / (S ^ 2 * D.K ^ 2) * ‖D.Q t v‖ ^ 2 * he :
      1 / (S ^ 2 * D.K ^ 2) * ‖D.Q t v‖ ^ 2 * Real.exp (-(2 * D.a) * t) * Real.exp (2 * D.a * τ) =
        1 / (S ^ 2 * D.K ^ 2) * Real.exp (-2 * D.a * |t - τ|) * ‖D.Q t v‖ ^ 2).trans_le
      ((hpt_low τ (D.Q t v)).trans (le_mul_of_one_le_left (sq_nonneg _) hge1))
  have hsum : ‖v‖ ^ 2 ≤ 2 * (‖D.P t v‖ ^ 2 + ‖D.Q t v‖ ^ 2) := by
    have htri : ‖v‖ ≤ ‖D.P t v‖ + ‖D.Q t v‖ :=
      (by simp [Q] : ‖v‖ = ‖D.P t v + D.Q t v‖).trans_le (norm_add_le _ _)
    nlinarith [pow_le_pow_left₀ (norm_nonneg v) htri 2, sq_nonneg (‖D.P t v‖ - ‖D.Q t v‖)]
  have hden : 0 < S ^ 2 * D.K ^ 2 * (2 * D.a) := by have := D.hK; have := D.ha; positivity
  calc D.lyapLowerConst * ‖v‖ ^ 2
      = ‖v‖ ^ 2 / (2 * (S ^ 2 * D.K ^ 2 * (2 * D.a))) := by dsimp only [lyapLowerConst, S]; ring
    _ ≤ (2 * (‖D.P t v‖ ^ 2 + ‖D.Q t v‖ ^ 2)) / (2 * (S ^ 2 * D.K ^ 2 * (2 * D.a))) :=
          div_le_div_of_nonneg_right hsum (by positivity)
    _ = ‖D.P t v‖ ^ 2 / (S ^ 2 * D.K ^ 2 * (2 * D.a)) +
        ‖D.Q t v‖ ^ 2 / (S ^ 2 * D.K ^ 2 * (2 * D.a)) := by field_simp
    _ ≤ D.VPlus t v + D.VMinus t v := add_le_add hlowP hlowQ

/-- Base-frame shifted bilinear forms $B_+^0(t)$ and $B_-^0(t)$ such that
$e^{2\gamma' t} B_+(t)(u, v) = B_+^0(t)(T(0, t) u, T(0, t) v)$ and
$e^{-2\gamma' t} B_-(t)(u, v) = B_-^0(t)(T(0, t) u, T(0, t) v)$. -/
private noncomputable def BPlus0 (t : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∫ τ in Ioi t, Real.exp (2 * D.γ' * τ) • D.gramBilin ((D.T τ 0).comp (D.P 0))

private noncomputable def BMinus0 (t : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∫ τ in Iic t, Real.exp (-2 * D.γ' * τ) • D.gramBilin ((D.T τ 0).comp (D.Q 0))

private noncomputable def pullbackBilin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] F) : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ F F (F →L[ℝ] ℝ)).flip L).comp
    (ContinuousLinearMap.compL ℝ F (F →L[ℝ] ℝ) (F →L[ℝ] ℝ)
      ((ContinuousLinearMap.compL ℝ F F ℝ).flip L))

private lemma pullbackBilin_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] F) (B : F →L[ℝ] F →L[ℝ] ℝ) (u v : F) :
    pullbackBilin L B u v = B (L u) (L v) := rfl

private lemma BPlus0_integrableOn (t : ℝ) :
    IntegrableOn (fun τ ↦ Real.exp (2 * D.γ' * τ) •
      D.gramBilin ((D.T τ 0).comp (D.P 0))) (Ioi t) := by
  have h1 := ((pullbackBilin (D.T t 0)).integrable_comp
    (D.BPlus_integrableOn_and_norm_le t).1).smul (Real.exp (2 * D.γ' * t))
  refine h1.congr (Eventually.of_forall fun τ ↦ ?_)
  ext u v
  simp only [Pi.smul_apply, map_smul, smul_apply,
    pullbackBilin_apply, gramBilin_apply, ContinuousLinearMap.comp_apply,
    D.TP_eq τ t, D.hT.comp_symm_apply 0 t, smul_eq_mul]
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma BMinus0_integrableOn (t : ℝ) :
    IntegrableOn (fun τ ↦ Real.exp (-2 * D.γ' * τ) •
      D.gramBilin ((D.T τ 0).comp (D.Q 0))) (Iic t) := by
  have h1 := ((pullbackBilin (D.T t 0)).integrable_comp
    (D.BMinus_integrableOn_and_norm_le t).1).smul (Real.exp (-2 * D.γ' * t))
  refine h1.congr (Eventually.of_forall fun τ ↦ ?_)
  ext u v
  simp only [Pi.smul_apply, map_smul, smul_apply,
    pullbackBilin_apply, gramBilin_apply, ContinuousLinearMap.comp_apply,
    D.TQ_eq τ t, D.hT.comp_symm_apply 0 t, smul_eq_mul]
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma exp_mul_BPlus_eq (t : ℝ) (u v : E) :
    Real.exp (2 * D.γ' * t) * D.BPlus t u v = D.BPlus0 t (D.T 0 t u) (D.T 0 t v) := by
  have h1 : Real.exp (2 * D.γ' * t) • D.BPlus t = pullbackBilin (D.T 0 t) (D.BPlus0 t) := by
    rw [BPlus, BPlus0, ← (pullbackBilin (D.T 0 t)).integral_comp_comm (D.BPlus0_integrableOn t),
      ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    ext x y
    simp only [smul_apply, pullbackBilin_apply, gramBilin_apply,
      ContinuousLinearMap.comp_apply, D.TP_eq τ t, smul_eq_mul]
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  simpa only [smul_apply, smul_eq_mul, pullbackBilin_apply] using
    DFunLike.congr_fun (DFunLike.congr_fun h1 u) v

private lemma exp_neg_mul_BMinus_eq (t : ℝ) (u v : E) :
    Real.exp (-2 * D.γ' * t) * D.BMinus t u v = D.BMinus0 t (D.T 0 t u) (D.T 0 t v) := by
  have h1 : Real.exp (-2 * D.γ' * t) • D.BMinus t = pullbackBilin (D.T 0 t) (D.BMinus0 t) := by
    rw [BMinus, BMinus0, ← (pullbackBilin (D.T 0 t)).integral_comp_comm (D.BMinus0_integrableOn t),
      ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ ?_
    ext x y
    simp only [smul_apply, pullbackBilin_apply, gramBilin_apply,
      ContinuousLinearMap.comp_apply, D.TQ_eq τ t, smul_eq_mul]
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  simpa only [smul_apply, smul_eq_mul, pullbackBilin_apply] using
    DFunLike.congr_fun (DFunLike.congr_fun h1 u) v

private lemma BPlus0_symm (t : ℝ) (u v : E) : D.BPlus0 t u v = D.BPlus0 t v u := by
  have h := D.exp_mul_BPlus_eq t (D.T t 0 u) (D.T t 0 v)
  have h' := D.exp_mul_BPlus_eq t (D.T t 0 v) (D.T t 0 u)
  simp only [D.hT.comp_symm_apply 0 t] at h h'
  rw [← h, ← h', D.BPlus_symm]

private lemma BMinus0_symm (t : ℝ) (u v : E) : D.BMinus0 t u v = D.BMinus0 t v u := by
  have h := D.exp_neg_mul_BMinus_eq t (D.T t 0 u) (D.T t 0 v)
  have h' := D.exp_neg_mul_BMinus_eq t (D.T t 0 v) (D.T t 0 u)
  simp only [D.hT.comp_symm_apply 0 t] at h h'
  rw [← h, ← h', D.BMinus_symm]

private lemma hasDerivAt_BPlus0 (t : ℝ) :
    HasDerivAt D.BPlus0
      (-(Real.exp (2 * D.γ' * t) • D.gramBilin ((D.T t 0).comp (D.P 0)))) t :=
  flatConj_hasDerivAt_integral_Ioi
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (D.continuous_gramBilin (((ContinuousLinearMap.compL ℝ E E E).flip (D.P 0)).continuous.comp
        (flatConj_continuous_evol_fst D.hT 0))))
    D.BPlus0_integrableOn t

private lemma hasDerivAt_BMinus0 (t : ℝ) :
    HasDerivAt D.BMinus0
      (Real.exp (-2 * D.γ' * t) • D.gramBilin ((D.T t 0).comp (D.Q 0))) t :=
  flatConj_hasDerivAt_integral_Iic
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (D.continuous_gramBilin (((ContinuousLinearMap.compL ℝ E E E).flip (D.Q 0)).continuous.comp
        (flatConj_continuous_evol_fst D.hT 0))))
    D.BMinus0_integrableOn t

private lemma contDiff_BPlus0 : ContDiff ℝ 1 D.BPlus0 := contDiff_one_iff_deriv.mpr
  ⟨fun t ↦ (D.hasDerivAt_BPlus0 t).differentiableAt, by
    have heq : deriv D.BPlus0 = fun t ↦
        -(Real.exp (2 * D.γ' * t) • D.gramBilin ((D.T t 0).comp (D.P 0))) :=
      funext fun t ↦ (D.hasDerivAt_BPlus0 t).deriv
    rw [heq]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (D.continuous_gramBilin (((ContinuousLinearMap.compL ℝ E E E).flip (D.P 0)).continuous.comp
        (flatConj_continuous_evol_fst D.hT 0)))).neg⟩

private lemma contDiff_BMinus0 : ContDiff ℝ 1 D.BMinus0 := contDiff_one_iff_deriv.mpr
  ⟨fun t ↦ (D.hasDerivAt_BMinus0 t).differentiableAt, by
    have heq : deriv D.BMinus0 = fun t ↦
        Real.exp (-2 * D.γ' * t) • D.gramBilin ((D.T t 0).comp (D.Q 0)) :=
      funext fun t ↦ (D.hasDerivAt_BMinus0 t).deriv
    rw [heq]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (D.continuous_gramBilin (((ContinuousLinearMap.compL ℝ E E E).flip (D.Q 0)).continuous.comp
        (flatConj_continuous_evol_fst D.hT 0)))⟩

private lemma continuous_exp_pullbackBilin {c : ℝ} {B0 : ℝ → E →L[ℝ] E →L[ℝ] ℝ}
    (hB0 : Continuous B0) :
    Continuous (fun t ↦ Real.exp (c * t) • pullbackBilin (D.T 0 t) (B0 t)) := by
  refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul ?_
  refine flatConj_continuous_clm_of_apply fun u ↦ flatConj_continuous_clm_of_apply fun v ↦ ?_
  simp only [pullbackBilin_apply]
  have hT0 : Continuous (fun t ↦ D.T 0 t) := flatConj_continuous_evol_snd D.hT 0
  have h1 : Continuous (fun t ↦ B0 t (D.T 0 t u)) :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)).isBoundedBilinearMap.continuous.comp
      (hB0.prodMk ((ContinuousLinearMap.apply ℝ E u).continuous.comp hT0))
  exact (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).isBoundedBilinearMap.continuous.comp
    (h1.prodMk ((ContinuousLinearMap.apply ℝ E v).continuous.comp hT0))

/-- Operator-norm continuity of $t \mapsto B_+(t)$ and $t \mapsto B_-(t)$. -/
lemma continuous_BPlus : Continuous D.BPlus := by
  have heq : D.BPlus = fun t ↦
      Real.exp (-2 * D.γ' * t) • pullbackBilin (D.T 0 t) (D.BPlus0 t) := by
    ext t u v
    simp only [smul_apply, pullbackBilin_apply, smul_eq_mul]
    rw [← D.exp_mul_BPlus_eq t u v, ← mul_assoc, ← Real.exp_add,
      show -2 * D.γ' * t + 2 * D.γ' * t = 0 by ring, Real.exp_zero, one_mul]
  rw [heq]; exact D.continuous_exp_pullbackBilin D.contDiff_BPlus0.continuous

lemma continuous_BMinus : Continuous D.BMinus := by
  have heq : D.BMinus = fun t ↦
      Real.exp (2 * D.γ' * t) • pullbackBilin (D.T 0 t) (D.BMinus0 t) := by
    ext t u v
    simp only [smul_apply, pullbackBilin_apply, smul_eq_mul]
    rw [← D.exp_neg_mul_BMinus_eq t u v, ← mul_assoc, ← Real.exp_add,
      show 2 * D.γ' * t + -2 * D.γ' * t = 0 by ring, Real.exp_zero, one_mul]
  rw [heq]; exact D.continuous_exp_pullbackBilin D.contDiff_BMinus0.continuous

lemma contDiff_VPlus (t : ℝ) : ContDiff ℝ ∞ (D.VPlus t) := flatConj_contDiff_quadForm (D.BPlus t)

lemma contDiff_VMinus (t : ℝ) : ContDiff ℝ ∞ (D.VMinus t) := flatConj_contDiff_quadForm (D.BMinus t)

lemma hasFDerivAt_VPlus (t : ℝ) (v : E) :
    HasFDerivAt (D.VPlus t) ((2 : ℝ) • D.BPlus t v) v :=
  flatConj_hasFDerivAt_quadForm (D.BPlus_symm t) v

lemma hasFDerivAt_VMinus (t : ℝ) (v : E) :
    HasFDerivAt (D.VMinus t) ((2 : ℝ) • D.BMinus t v) v :=
  flatConj_hasFDerivAt_quadForm (D.BMinus_symm t) v

/-! ### 3. Cone monotonicity and exponential decay along mild Carathéodory trajectories -/

private lemma absCont_id (a₀ b₀ : ℝ) : AbsolutelyContinuousOnInterval (fun τ : ℝ ↦ τ) a₀ b₀ := by
  have h := (intervalIntegrable_const (c := (1 : ℝ)) (a := a₀) (b := b₀) (μ := volume)
    ).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hadd : AbsolutelyContinuousOnInterval (fun τ : ℝ ↦ a₀ + ∫ _ in a₀..τ, (1 : ℝ)) a₀ b₀ :=
    (isometry_add_left a₀).lipschitzWith.comp_absolutelyContinuousOnInterval h
  exact hadd.congr fun τ _ ↦ by simp

omit [FiniteDimensional ℝ E] in
private lemma absCont_bilin_eval {a₀ b₀ : ℝ} {B : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {w : ℝ → E}
    (hB : ContDiff ℝ 1 B) (hw : AbsolutelyContinuousOnInterval w a₀ b₀) :
    AbsolutelyContinuousOnInterval (fun τ ↦ B τ (w τ) (w τ)) a₀ b₀ := by
  have hpair : AbsolutelyContinuousOnInterval (fun τ : ℝ ↦ (τ, w τ)) a₀ b₀ :=
    (absCont_id a₀ b₀).prodMk hw
  have hcd : ContDiff ℝ 1 (fun p : ℝ × E ↦ B p.1 p.2 p.2) := by
    have h1 : ContDiff ℝ 1 (fun p : ℝ × E ↦ B p.1 p.2) :=
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)).isBoundedBilinearMap.contDiff.comp
        ((hB.comp contDiff_fst).prodMk contDiff_snd)
    exact (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).isBoundedBilinearMap.contDiff.comp
      (h1.prodMk contDiff_snd)
  exact hpair.comp_of_contDiffAt fun _ _ ↦ hcd.contDiffAt

omit [FiniteDimensional ℝ E] in
private lemma hasDerivAt_bilin_eval {B : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {B' : E →L[ℝ] E →L[ℝ] ℝ}
    {w : ℝ → E} {w' : E} {τ : ℝ} (hsym : ∀ u v, B τ u v = B τ v u)
    (hB : HasDerivAt B B' τ) (hw : HasDerivAt w w' τ) :
    HasDerivAt (fun s ↦ B s (w s) (w s)) (B' (w τ) (w τ) + 2 * B τ (w τ) w') τ := by
  have h1 : HasDerivAt (fun s ↦ B s (w s)) (B' (w τ) + B τ w') τ := by
    simpa only [add_comm] using hB.clm_apply hw
  have h2 := h1.clm_apply hw
  refine h2.congr_deriv ?_
  simp only [add_apply]
  rw [hsym w' (w τ)]
  ring

/-- Almost-everywhere time differentiation of $V_+(t, u(t))$ and $V_-(t, u(t))$ along any mild
trajectory $u(\tau) = T(\tau, t_0) z + \int_{t_0}^\tau T(\tau, \sigma) g(\sigma)\,d\sigma$. -/
lemma absCont_and_ae_hasDerivAt_VPlus_VMinus {u g : ℝ → E} {a₀ b₀ t₀ : ℝ}
    (hg : IntervalIntegrable g volume a₀ b₀)
    (hu : ∀ τ ∈ uIcc a₀ b₀, u τ = D.T τ t₀ (u t₀) + ∫ σ in t₀..τ, D.T τ σ (g σ))
    (ht₀ : t₀ ∈ uIcc a₀ b₀) :
    AbsolutelyContinuousOnInterval (fun τ ↦ D.VPlus τ (u τ)) a₀ b₀ ∧
    AbsolutelyContinuousOnInterval (fun τ ↦ D.VMinus τ (u τ)) a₀ b₀ ∧
    (∀ᵐ τ ∂volume, τ ∈ uIoc a₀ b₀ →
      HasDerivAt (fun s ↦ D.VPlus s (u s))
        (-2 * D.γ' * D.VPlus τ (u τ) - ‖D.eE (D.P τ (u τ))‖ ^ 2 +
          2 * D.BPlus τ (u τ) (g τ)) τ ∧
      HasDerivAt (fun s ↦ D.VMinus s (u s))
        (2 * D.γ' * D.VMinus τ (u τ) + ‖D.eE (D.Q τ (u τ))‖ ^ 2 +
          2 * D.BMinus τ (u τ) (g τ)) τ) := by
  set h : ℝ → E := fun σ ↦ D.T 0 σ (g σ)
  have hT0_cont : Continuous (fun σ ↦ D.T 0 σ) := flatConj_continuous_evol_snd D.hT 0
  have hh_int : IntervalIntegrable h volume a₀ b₀ := by
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hT0_cont.continuousOn
    have hg_uIoc : IntegrableOn g (uIoc a₀ b₀) volume := intervalIntegrable_iff.1 hg
    have hmeas : AEStronglyMeasurable h (volume.restrict (uIoc a₀ b₀)) :=
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
        hT0_cont.aestronglyMeasurable.restrict hg_uIoc.aestronglyMeasurable
    have hdom : ∀ᵐ σ ∂volume.restrict (uIoc a₀ b₀), ‖h σ‖ ≤ max C 0 * ‖g σ‖ := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with σ hσ
      exact ((D.T 0 σ).le_opNorm (g σ)).trans
        (mul_le_mul_of_nonneg_right
          ((hC σ (uIoc_subset_uIcc hσ)).trans (le_max_left _ _)) (norm_nonneg _))
    exact intervalIntegrable_iff.2 ((hg_uIoc.norm.const_mul (max C 0)).mono' hmeas hdom)
  set w : ℝ → E := fun τ ↦ D.T 0 t₀ (u t₀) + ∫ σ in t₀..τ, h σ
  have hw_ac : AbsolutelyContinuousOnInterval w a₀ b₀ :=
    (isometry_add_left (D.T 0 t₀ (u t₀))).lipschitzWith.comp_absolutelyContinuousOnInterval
      (hh_int.absolutelyContinuousOnInterval_intervalIntegral' ht₀)
  have hw_deriv : ∀ᵐ τ ∂volume, τ ∈ uIoc a₀ b₀ → HasDerivAt w (h τ) τ := by
    filter_upwards [hh_int.ae_hasDerivAt_integral] with τ hτ hmem
    exact (hτ (uIoc_subset_uIcc hmem) t₀ ht₀).const_add (D.T 0 t₀ (u t₀))
  have hu_eq : ∀ τ ∈ uIcc a₀ b₀, u τ = D.T τ 0 (w τ) := fun τ hτ ↦ by
    have hsub : uIcc t₀ τ ⊆ uIcc a₀ b₀ := uIcc_subset_uIcc ht₀ hτ
    have hint_t0τ : IntervalIntegrable h volume t₀ τ := hh_int.mono_set hsub
    have hcomm_int : D.T τ 0 (∫ σ in t₀..τ, h σ) = ∫ σ in t₀..τ, D.T τ 0 (h σ) :=
      ((D.T τ 0).intervalIntegral_comp_comm hint_t0τ).symm
    have hing_eq : (∫ σ in t₀..τ, D.T τ 0 (h σ)) = ∫ σ in t₀..τ, D.T τ σ (g σ) :=
      intervalIntegral.integral_congr fun σ _ ↦ D.hT.comp_apply τ 0 σ (g σ)
    rw [hu τ hτ]
    simp only [w, map_add, D.hT.comp_apply τ 0 t₀ (u t₀), hcomm_int, hing_eq]
  have hw_eq : ∀ τ ∈ uIcc a₀ b₀, w τ = D.T 0 τ (u τ) := fun τ hτ ↦ by
    rw [hu_eq τ hτ, D.hT.comp_symm_apply 0 τ (w τ)]
  have hVP_eq : ∀ τ ∈ uIcc a₀ b₀,
      D.VPlus τ (u τ) = Real.exp (-2 * D.γ' * τ) * D.BPlus0 τ (w τ) (w τ) := fun τ hτ ↦ by
    rw [VPlus, hw_eq τ hτ, ← D.exp_mul_BPlus_eq τ (u τ) (u τ), ← mul_assoc, ← Real.exp_add,
      show -2 * D.γ' * τ + 2 * D.γ' * τ = 0 by ring, Real.exp_zero, one_mul]
  have hVM_eq : ∀ τ ∈ uIcc a₀ b₀,
      D.VMinus τ (u τ) = Real.exp (2 * D.γ' * τ) * D.BMinus0 τ (w τ) (w τ) := fun τ hτ ↦ by
    rw [VMinus, hw_eq τ hτ, ← D.exp_neg_mul_BMinus_eq τ (u τ) (u τ), ← mul_assoc, ← Real.exp_add,
      show 2 * D.γ' * τ + -2 * D.γ' * τ = 0 by ring, Real.exp_zero, one_mul]
  have hexp_ac : ∀ c : ℝ, AbsolutelyContinuousOnInterval (fun τ ↦ Real.exp (c * τ)) a₀ b₀ :=
    fun c ↦ (absCont_id a₀ b₀).comp_of_contDiffAt
      (φ := fun τ ↦ Real.exp (c * τ)) fun _ _ ↦ (by fun_prop)
  have hVP_ac : AbsolutelyContinuousOnInterval (fun τ ↦ D.VPlus τ (u τ)) a₀ b₀ :=
    ((hexp_ac (-2 * D.γ')).mul (absCont_bilin_eval D.contDiff_BPlus0 hw_ac)).congr
      fun τ hτ ↦ (hVP_eq τ hτ).symm
  have hVM_ac : AbsolutelyContinuousOnInterval (fun τ ↦ D.VMinus τ (u τ)) a₀ b₀ :=
    ((hexp_ac (2 * D.γ')).mul (absCont_bilin_eval D.contDiff_BMinus0 hw_ac)).congr
      fun τ hτ ↦ (hVM_eq τ hτ).symm
  refine ⟨hVP_ac, hVM_ac, ?_⟩
  filter_upwards [hw_deriv, volume.ae_ne a₀, volume.ae_ne b₀] with τ hτ hne_a hne_b hmem
  have hopen : uIoo a₀ b₀ ∈ 𝓝 τ := by
    have hlt1 : min a₀ b₀ < τ := lt_of_le_of_ne (uIoc_subset_uIcc hmem).1 (by
      intro heq
      rcases min_choice a₀ b₀ with hm | hm
      · exact hne_a (hm ▸ heq.symm)
      · exact hne_b (hm ▸ heq.symm))
    have hlt2 : τ < max a₀ b₀ := lt_of_le_of_ne (uIoc_subset_uIcc hmem).2 (by
      intro heq
      rcases max_choice a₀ b₀ with hm | hm
      · exact hne_a (hm ▸ heq)
      · exact hne_b (hm ▸ heq))
    exact isOpen_Ioo.mem_nhds ⟨hlt1, hlt2⟩
  have hτ_icc : τ ∈ uIcc a₀ b₀ := uIoc_subset_uIcc hmem
  have hVP_ev : (fun s ↦ D.VPlus s (u s)) =ᶠ[𝓝 τ]
      (fun s ↦ Real.exp (-2 * D.γ' * s) * D.BPlus0 s (w s) (w s)) :=
    Filter.eventually_of_mem hopen fun s hs ↦ hVP_eq s (Ioo_subset_Icc_self hs)
  have hVM_ev : (fun s ↦ D.VMinus s (u s)) =ᶠ[𝓝 τ]
      (fun s ↦ Real.exp (2 * D.γ' * s) * D.BMinus0 s (w s) (w s)) :=
    Filter.eventually_of_mem hopen fun s hs ↦ hVM_eq s (Ioo_subset_Icc_self hs)
  have hdp : HasDerivAt (fun s ↦ D.BPlus0 s (w s) (w s))
      ((-(Real.exp (2 * D.γ' * τ) • D.gramBilin ((D.T τ 0).comp (D.P 0)))) (w τ) (w τ) +
        2 * D.BPlus0 τ (w τ) (h τ)) τ :=
    hasDerivAt_bilin_eval (D.BPlus0_symm τ) (D.hasDerivAt_BPlus0 τ) (hτ hmem)
  have hdm : HasDerivAt (fun s ↦ D.BMinus0 s (w s) (w s))
      ((Real.exp (-2 * D.γ' * τ) • D.gramBilin ((D.T τ 0).comp (D.Q 0))) (w τ) (w τ) +
        2 * D.BMinus0 τ (w τ) (h τ)) τ :=
    hasDerivAt_bilin_eval (D.BMinus0_symm τ) (D.hasDerivAt_BMinus0 τ) (hτ hmem)
  have hexp_d : ∀ c : ℝ, HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * τ)) τ :=
    fun c ↦ by
      simpa only [id_eq, mul_one, mul_comm] using
        (((hasDerivAt_id τ).const_mul c).exp).congr_deriv (by simp [mul_comm])
  constructor
  · refine ((hexp_d (-2 * D.γ')).mul hdp).congr_of_eventuallyEq hVP_ev |>.congr_deriv ?_
    have hP0w : D.T τ 0 (D.P 0 (w τ)) = D.P τ (u τ) := by
      have hc := DFunLike.congr_fun (D.hcomm τ 0) (w τ)
      simp only [ContinuousLinearMap.comp_apply] at hc
      rw [hc, ← hu_eq τ hτ_icc]
    have hB0ww : D.BPlus0 τ (w τ) (w τ) = Real.exp (2 * D.γ' * τ) * D.VPlus τ (u τ) := by
      rw [hw_eq τ hτ_icc, ← D.exp_mul_BPlus_eq, VPlus]
    have hB0wh : D.BPlus0 τ (w τ) (h τ) = Real.exp (2 * D.γ' * τ) * D.BPlus τ (u τ) (g τ) := by
      rw [hw_eq τ hτ_icc, ← D.exp_mul_BPlus_eq]
    have hexp_c : Real.exp (-2 * D.γ' * τ) * Real.exp (2 * D.γ' * τ) = 1 := by
      rw [← Real.exp_add, show -2 * D.γ' * τ + 2 * D.γ' * τ = 0 by ring, Real.exp_zero]
    simp only [neg_apply, smul_apply, smul_eq_mul, gramBilin_diag, ContinuousLinearMap.comp_apply,
      hP0w, hB0ww, hB0wh]
    calc -2 * D.γ' * Real.exp (-2 * D.γ' * τ) * (Real.exp (2 * D.γ' * τ) * D.VPlus τ (u τ)) +
          Real.exp (-2 * D.γ' * τ) *
            (-(Real.exp (2 * D.γ' * τ) * ‖D.eE (D.P τ (u τ))‖ ^ 2) +
              2 * (Real.exp (2 * D.γ' * τ) * D.BPlus τ (u τ) (g τ)))
        = (Real.exp (-2 * D.γ' * τ) * Real.exp (2 * D.γ' * τ)) *
          (-2 * D.γ' * D.VPlus τ (u τ) - ‖D.eE (D.P τ (u τ))‖ ^ 2 + 2 * D.BPlus τ (u τ) (g τ)) := by
            ring
      _ = -2 * D.γ' * D.VPlus τ (u τ) - ‖D.eE (D.P τ (u τ))‖ ^ 2 + 2 * D.BPlus τ (u τ) (g τ) := by
            rw [hexp_c, one_mul]
  · refine ((hexp_d (2 * D.γ')).mul hdm).congr_of_eventuallyEq hVM_ev |>.congr_deriv ?_
    have hQ0w : D.T τ 0 (D.Q 0 (w τ)) = D.Q τ (u τ) := by
      have hc := DFunLike.congr_fun (D.Q_comm τ 0) (w τ)
      simp only [ContinuousLinearMap.comp_apply] at hc
      rw [hc, ← hu_eq τ hτ_icc]
    have hB0ww : D.BMinus0 τ (w τ) (w τ) = Real.exp (-2 * D.γ' * τ) * D.VMinus τ (u τ) := by
      rw [hw_eq τ hτ_icc, ← D.exp_neg_mul_BMinus_eq, VMinus]
    have hB0wh : D.BMinus0 τ (w τ) (h τ) = Real.exp (-2 * D.γ' * τ) * D.BMinus τ (u τ) (g τ) := by
      rw [hw_eq τ hτ_icc, ← D.exp_neg_mul_BMinus_eq]
    have hexp_c : Real.exp (2 * D.γ' * τ) * Real.exp (-2 * D.γ' * τ) = 1 := by
      rw [← Real.exp_add, show 2 * D.γ' * τ + -2 * D.γ' * τ = 0 by ring, Real.exp_zero]
    simp only [smul_apply, smul_eq_mul, gramBilin_diag, ContinuousLinearMap.comp_apply,
      hQ0w, hB0ww, hB0wh]
    calc 2 * D.γ' * Real.exp (2 * D.γ' * τ) * (Real.exp (-2 * D.γ' * τ) * D.VMinus τ (u τ)) +
          Real.exp (2 * D.γ' * τ) *
            (Real.exp (-2 * D.γ' * τ) * ‖D.eE (D.Q τ (u τ))‖ ^ 2 +
              2 * (Real.exp (-2 * D.γ' * τ) * D.BMinus τ (u τ) (g τ)))
        = (Real.exp (2 * D.γ' * τ) * Real.exp (-2 * D.γ' * τ)) *
          (2 * D.γ' * D.VMinus τ (u τ) + ‖D.eE (D.Q τ (u τ))‖ ^ 2 +
            2 * D.BMinus τ (u τ) (g τ)) := by
            ring
      _ = 2 * D.γ' * D.VMinus τ (u τ) + ‖D.eE (D.Q τ (u τ))‖ ^ 2 + 2 * D.BMinus τ (u τ) (g τ) := by
            rw [hexp_c, one_mul]

/-- Small-Lipschitz threshold $\varepsilon_{\mathrm{cone}} > 0$ guaranteeing global cone
monotonicity and exponential decay inside the stable and unstable sectors. -/
noncomputable def coneEps : ℝ := D.γ' * D.lyapLowerConst / (6 * (D.lyapBilinBound + 1))

lemma coneEps_pos : 0 < D.coneEps := by
  have h1 := D.γ'_pos; have h2 := D.lyapLowerConst_pos; have h3 := D.lyapBilinBound_nonneg
  dsimp only [coneEps]; positivity

/-- Cone exponential decay constant $C_* > 0$. -/
noncomputable def coneDecayConst : ℝ := Real.sqrt (3 * D.lyapUpperConst / D.lyapLowerConst)

lemma coneDecayConst_pos : 0 < D.coneDecayConst := by
  have h1 := D.lyapUpperConst_pos; have h2 := D.lyapLowerConst_pos
  dsimp only [coneDecayConst]; positivity

/-- Helper: an absolutely continuous real function on $[a, b]$ with a.e. nonpositive derivative is
monotone decreasing on $[a, b]$. -/
private lemma antitone_of_absCont_ae_deriv_nonpos {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : AbsolutelyContinuousOnInterval φ a b)
    (hderiv : ∀ᵐ τ ∂volume, τ ∈ Ioc a b → HasDerivAt φ (φ' τ) τ)
    (hnonpos : ∀ᵐ τ ∂volume, τ ∈ Ioc a b → φ' τ ≤ 0) : φ b ≤ φ a := by
  have hftc : ∫ τ in a..b, φ' τ = φ b - φ a := by
    refine hφ.integral_eq_sub_of_ae_hasDerivAt ?_
    filter_upwards [hderiv] with τ hτ hmem
    rw [uIoc_of_le hab] at hmem
    exact hτ hmem
  have hint_nonpos : ∫ τ in a..b, φ' τ ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_nonpos_ae measurableSet_Ioc
      (by filter_upwards [hnonpos] with τ hτ hmem; exact hτ hmem)
  linarith

private lemma flatConj_bilin_cone_bound {u g : ℝ → E} {σ : ℝ}
    (hgs : ‖g σ‖ ≤ D.coneEps * ‖u σ‖) :
    |2 * D.BPlus σ (u σ) (g σ)| ≤ (D.γ' / 3) * (D.VPlus σ (u σ) + D.VMinus σ (u σ)) ∧
    |2 * D.BMinus σ (u σ) (g σ)| ≤ (D.γ' / 3) * (D.VPlus σ (u σ) + D.VMinus σ (u σ)) := by
  have hcoeff : 2 * D.lyapBilinBound * D.coneEps ≤ D.γ' / 3 * D.lyapLowerConst := by
    have h1 := D.γ'_pos; have h2 := D.lyapLowerConst_pos; have h3 := D.lyapBilinBound_nonneg
    have hpos : (0 : ℝ) < D.lyapBilinBound + 1 := by linarith
    have heq : 2 * D.lyapBilinBound * D.coneEps =
        (D.γ' / 3 * D.lyapLowerConst) * (D.lyapBilinBound / (D.lyapBilinBound + 1)) := by
      dsimp only [coneEps]; field_simp; ring
    rw [heq]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one hpos]; linarith)
  have hlow := D.lyapLowerConst_mul_le_VPlus_add_VMinus σ (u σ)
  have hstep : ∀ B : E →L[ℝ] E →L[ℝ] ℝ, ‖B‖ ≤ D.lyapBilinBound →
      |2 * B (u σ) (g σ)| ≤ (D.γ' / 3) * (D.VPlus σ (u σ) + D.VMinus σ (u σ)) := fun B hB ↦ by
    have h1 : ‖B (u σ) (g σ)‖ ≤ D.lyapBilinBound * ‖u σ‖ * (D.coneEps * ‖u σ‖) :=
      (B.le_opNorm₂ (u σ) (g σ)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right hB (norm_nonneg _)) hgs (norm_nonneg _)
          (mul_nonneg D.lyapBilinBound_nonneg (norm_nonneg _)))
    rw [Real.norm_eq_abs] at h1
    calc |2 * B (u σ) (g σ)| = 2 * |B (u σ) (g σ)| := by rw [abs_mul, abs_of_nonneg zero_le_two]
      _ ≤ 2 * (D.lyapBilinBound * ‖u σ‖ * (D.coneEps * ‖u σ‖)) :=
          mul_le_mul_of_nonneg_left h1 zero_le_two
      _ = (2 * D.lyapBilinBound * D.coneEps) * ‖u σ‖ ^ 2 := by ring
      _ ≤ (D.γ' / 3 * D.lyapLowerConst) * ‖u σ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = (D.γ' / 3) * (D.lyapLowerConst * ‖u σ‖ ^ 2) := by ring
      _ ≤ (D.γ' / 3) * (D.VPlus σ (u σ) + D.VMinus σ (u σ)) :=
          mul_le_mul_of_nonneg_left hlow (by linarith [D.γ'_pos])
  exact ⟨hstep (D.BPlus σ) (D.norm_BPlus_le σ), hstep (D.BMinus σ) (D.norm_BMinus_le σ)⟩

/-- Forward sector exponential decay: along any mild trajectory $u(\tau)$ on $[t, \tau_1]$ driven
by a perturbation $g$ satisfying $\|g(\sigma)\| \le \varepsilon_{\mathrm{cone}} \|u(\sigma)\|$ a.e.,
whenever $V_-(\tau_1, u(\tau_1)) < 2 V_+(\tau_1, u(\tau_1))$, one has
$\|u(\tau_1)\| \le C_* e^{-(\gamma'/2)(\tau_1 - t)} \|u(t)\|$. -/
theorem norm_le_coneDecay_forward {u g : ℝ → E} {t τ₁ : ℝ} (htτ : t ≤ τ₁)
    (hg : IntervalIntegrable g volume t τ₁)
    (hu : ∀ σ ∈ Icc t τ₁, u σ = D.T σ t (u t) + ∫ r in t..σ, D.T σ r (g r))
    (hsmall : ∀ᵐ σ ∂volume, σ ∈ Ioc t τ₁ → ‖g σ‖ ≤ D.coneEps * ‖u σ‖)
    (hcone : D.VMinus τ₁ (u τ₁) < 2 * D.VPlus τ₁ (u τ₁)) :
    ‖u τ₁‖ ≤ D.coneDecayConst * Real.exp (-(D.γ' / 2) * (τ₁ - t)) * ‖u t‖ := by
  have hu' : ∀ σ ∈ uIcc t τ₁, u σ = D.T σ t (u t) + ∫ r in t..σ, D.T σ r (g r) := by
    rwa [uIcc_of_le htτ]
  obtain ⟨hVP_ac, hVM_ac, hae_d⟩ := D.absCont_and_ae_hasDerivAt_VPlus_VMinus hg hu' left_mem_uIcc
  -- Step 1: `2 V_+ - V_-` is antitone on `[t, τ₁]`.
  have hcone_all : ∀ σ ∈ Icc t τ₁, D.VMinus σ (u σ) ≤ 2 * D.VPlus σ (u σ) := by
    intro σ hσ
    have hφ_ac : AbsolutelyContinuousOnInterval
        (fun s ↦ 2 * D.VPlus s (u s) - D.VMinus s (u s)) σ τ₁ :=
      ((hVP_ac.const_mul 2).sub hVM_ac).mono
        (by rw [uIcc_of_le hσ.2, uIcc_of_le htτ]; exact Icc_subset_Icc_left hσ.1)
    have hle : 2 * D.VPlus τ₁ (u τ₁) - D.VMinus τ₁ (u τ₁) ≤
        2 * D.VPlus σ (u σ) - D.VMinus σ (u σ) := by
      refine antitone_of_absCont_ae_deriv_nonpos hσ.2 hφ_ac
        (φ' := fun r ↦ 2 * (-2 * D.γ' * D.VPlus r (u r) - ‖D.eE (D.P r (u r))‖ ^ 2 +
            2 * D.BPlus r (u r) (g r)) -
          (2 * D.γ' * D.VMinus r (u r) + ‖D.eE (D.Q r (u r))‖ ^ 2 +
            2 * D.BMinus r (u r) (g r))) ?_ ?_
      · filter_upwards [hae_d] with r hr hmem
        have hr' : r ∈ uIoc t τ₁ := by
          rw [uIoc_of_le htτ]; exact ⟨lt_of_le_of_lt hσ.1 hmem.1, hmem.2⟩
        exact ((hr hr').1.const_mul 2).sub (hr hr').2
      · filter_upwards [hsmall] with r hr hmem
        have hr' : r ∈ Ioc t τ₁ := ⟨lt_of_le_of_lt hσ.1 hmem.1, hmem.2⟩
        obtain ⟨h1, h2⟩ := D.flatConj_bilin_cone_bound (hr hr')
        have hp := D.VPlus_nonneg r (u r); have hm := D.VMinus_nonneg r (u r)
        have hγ := D.γ'_pos
        have ha1 := le_abs_self (2 * D.BPlus r (u r) (g r))
        have ha2 := neg_le_abs (2 * D.BMinus r (u r) (g r))
        nlinarith [sq_nonneg ‖D.eE (D.P r (u r))‖, sq_nonneg ‖D.eE (D.Q r (u r))‖]
    linarith
  -- Step 2: `exp(γ' * σ) * V_+(σ, u(σ))` is antitone on `[t, τ₁]`.
  have hψ_ac : AbsolutelyContinuousOnInterval
      (fun s ↦ Real.exp (D.γ' * s) * D.VPlus s (u s)) t τ₁ :=
    (((absCont_id t τ₁).comp_of_contDiffAt
      (φ := fun s ↦ Real.exp (D.γ' * s)) fun _ _ ↦ by fun_prop)).mul hVP_ac
  have hψ_le : Real.exp (D.γ' * τ₁) * D.VPlus τ₁ (u τ₁) ≤
      Real.exp (D.γ' * t) * D.VPlus t (u t) := by
    refine antitone_of_absCont_ae_deriv_nonpos htτ hψ_ac
      (φ' := fun r ↦ Real.exp (D.γ' * r) * (D.γ' * D.VPlus r (u r) +
        (-2 * D.γ' * D.VPlus r (u r) - ‖D.eE (D.P r (u r))‖ ^ 2 +
          2 * D.BPlus r (u r) (g r)))) ?_ ?_
    · filter_upwards [hae_d] with r hr hmem
      have hr' : r ∈ uIoc t τ₁ := by rwa [uIoc_of_le htτ]
      have hexp_d : HasDerivAt (fun s ↦ Real.exp (D.γ' * s)) (D.γ' * Real.exp (D.γ' * r)) r := by
        simpa only [id_eq, mul_one, mul_comm] using
          (((hasDerivAt_id r).const_mul D.γ').exp).congr_deriv (by simp [mul_comm])
      exact (hexp_d.mul (hr hr').1).congr_deriv (by ring)
    · filter_upwards [hsmall] with r hr hmem
      obtain ⟨h1, -⟩ := D.flatConj_bilin_cone_bound (hr hmem)
      have hcr : D.VMinus r (u r) ≤ 2 * D.VPlus r (u r) := hcone_all r ⟨hmem.1.le, hmem.2⟩
      have ha1 := le_abs_self (2 * D.BPlus r (u r) (g r))
      have hγ := D.γ'_pos
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
      nlinarith [sq_nonneg ‖D.eE (D.P r (u r))‖]
  have hVP_decay : D.VPlus τ₁ (u τ₁) ≤ Real.exp (-D.γ' * (τ₁ - t)) * D.VPlus t (u t) := by
    have hmul := mul_le_mul_of_nonneg_left hψ_le (Real.exp_nonneg (-D.γ' * τ₁))
    have hc1 : Real.exp (-D.γ' * τ₁) * Real.exp (D.γ' * τ₁) = 1 := by
      rw [← Real.exp_add, show -D.γ' * τ₁ + D.γ' * τ₁ = 0 by ring, Real.exp_zero]
    have hc2 : Real.exp (-D.γ' * τ₁) * Real.exp (D.γ' * t) = Real.exp (-D.γ' * (τ₁ - t)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← mul_assoc, hc1, one_mul, ← mul_assoc, hc2] at hmul
    exact hmul
  have hsq : ‖u τ₁‖ ^ 2 ≤ (D.coneDecayConst * Real.exp (-(D.γ' / 2) * (τ₁ - t)) * ‖u t‖) ^ 2 := by
    have hc1 := D.lyapLowerConst_pos; have hc2 := D.lyapUpperConst_pos
    have hlow := D.lyapLowerConst_mul_le_VPlus_add_VMinus τ₁ (u τ₁)
    have hup := D.VPlus_add_VMinus_le t (u t)
    have hVP_t : D.VPlus t (u t) ≤ D.lyapUpperConst * ‖u t‖ ^ 2 := by
      linarith [D.VMinus_nonneg t (u t)]
    have hstep : D.lyapLowerConst * ‖u τ₁‖ ^ 2 ≤
        3 * Real.exp (-D.γ' * (τ₁ - t)) * (D.lyapUpperConst * ‖u t‖ ^ 2) := by
      calc D.lyapLowerConst * ‖u τ₁‖ ^ 2
          ≤ D.VPlus τ₁ (u τ₁) + D.VMinus τ₁ (u τ₁) := hlow
        _ ≤ 3 * D.VPlus τ₁ (u τ₁) := by linarith
        _ ≤ 3 * (Real.exp (-D.γ' * (τ₁ - t)) * D.VPlus t (u t)) :=
            mul_le_mul_of_nonneg_left hVP_decay (by norm_num)
        _ ≤ 3 * (Real.exp (-D.γ' * (τ₁ - t)) * (D.lyapUpperConst * ‖u t‖ ^ 2)) := by
            gcongr
        _ = 3 * Real.exp (-D.γ' * (τ₁ - t)) * (D.lyapUpperConst * ‖u t‖ ^ 2) := by ring
    have hdiv : ‖u τ₁‖ ^ 2 ≤
        (3 * D.lyapUpperConst / D.lyapLowerConst) * Real.exp (-D.γ' * (τ₁ - t)) * ‖u t‖ ^ 2 := by
      rw [show (3 * D.lyapUpperConst / D.lyapLowerConst) * Real.exp (-D.γ' * (τ₁ - t)) *
          ‖u t‖ ^ 2 = (3 * Real.exp (-D.γ' * (τ₁ - t)) * (D.lyapUpperConst * ‖u t‖ ^ 2)) /
          D.lyapLowerConst by ring]
      exact (le_div_iff₀ hc1).2 (by linarith)
    refine hdiv.trans_eq ?_
    rw [mul_pow, mul_pow, coneDecayConst, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
    rw [show -D.γ' * (τ₁ - t) = ((2 : ℕ) : ℝ) * (-(D.γ' / 2) * (τ₁ - t)) by push_cast; ring]
  have hcdc := D.coneDecayConst_pos
  exact le_of_sq_le_sq hsq (by positivity)

/-- Backward sector exponential decay: along any mild trajectory $u(\tau)$ on $[\tau_1, t]$ driven
by a perturbation $g$ satisfying $\|g(\sigma)\| \le \varepsilon_{\mathrm{cone}} \|u(\sigma)\|$ a.e.,
whenever $V_+(\tau_1, u(\tau_1)) < 2 V_-(\tau_1, u(\tau_1))$, one has
$\|u(\tau_1)\| \le C_* e^{-(\gamma'/2)(t - \tau_1)} \|u(t)\|$. -/
theorem norm_le_coneDecay_backward {u g : ℝ → E} {τ₁ t : ℝ} (hτt : τ₁ ≤ t)
    (hg : IntervalIntegrable g volume τ₁ t)
    (hu : ∀ σ ∈ Icc τ₁ t, u σ = D.T σ t (u t) + ∫ r in t..σ, D.T σ r (g r))
    (hsmall : ∀ᵐ σ ∂volume, σ ∈ Ioc τ₁ t → ‖g σ‖ ≤ D.coneEps * ‖u σ‖)
    (hcone : D.VPlus τ₁ (u τ₁) < 2 * D.VMinus τ₁ (u τ₁)) :
    ‖u τ₁‖ ≤ D.coneDecayConst * Real.exp (-(D.γ' / 2) * (t - τ₁)) * ‖u t‖ := by
  have hu' : ∀ σ ∈ uIcc τ₁ t, u σ = D.T σ t (u t) + ∫ r in t..σ, D.T σ r (g r) := by
    rwa [uIcc_of_le hτt]
  obtain ⟨hVP_ac, hVM_ac, hae_d⟩ := D.absCont_and_ae_hasDerivAt_VPlus_VMinus hg hu' right_mem_uIcc
  -- Step 1: `V_+ - 2 V_-` is antitone on `[τ₁, t]`.
  have hcone_all : ∀ σ ∈ Icc τ₁ t, D.VPlus σ (u σ) ≤ 2 * D.VMinus σ (u σ) := by
    intro σ hσ
    have hφ_ac : AbsolutelyContinuousOnInterval
        (fun s ↦ D.VPlus s (u s) - 2 * D.VMinus s (u s)) τ₁ σ :=
      (hVP_ac.sub (hVM_ac.const_mul 2)).mono
        (by rw [uIcc_of_le hσ.1, uIcc_of_le hτt]; exact Icc_subset_Icc_right hσ.2)
    have hle : D.VPlus σ (u σ) - 2 * D.VMinus σ (u σ) ≤
        D.VPlus τ₁ (u τ₁) - 2 * D.VMinus τ₁ (u τ₁) := by
      refine antitone_of_absCont_ae_deriv_nonpos hσ.1 hφ_ac
        (φ' := fun r ↦ (-2 * D.γ' * D.VPlus r (u r) - ‖D.eE (D.P r (u r))‖ ^ 2 +
            2 * D.BPlus r (u r) (g r)) -
          2 * (2 * D.γ' * D.VMinus r (u r) + ‖D.eE (D.Q r (u r))‖ ^ 2 +
            2 * D.BMinus r (u r) (g r))) ?_ ?_
      · filter_upwards [hae_d] with r hr hmem
        have hr' : r ∈ uIoc τ₁ t := by
          rw [uIoc_of_le hτt]; exact ⟨hmem.1, hmem.2.trans hσ.2⟩
        exact (hr hr').1.sub ((hr hr').2.const_mul 2)
      · filter_upwards [hsmall] with r hr hmem
        have hr' : r ∈ Ioc τ₁ t := ⟨hmem.1, hmem.2.trans hσ.2⟩
        obtain ⟨h1, h2⟩ := D.flatConj_bilin_cone_bound (hr hr')
        have hp := D.VPlus_nonneg r (u r); have hm := D.VMinus_nonneg r (u r)
        have hγ := D.γ'_pos
        have ha1 := le_abs_self (2 * D.BPlus r (u r) (g r))
        have ha2 := neg_le_abs (2 * D.BMinus r (u r) (g r))
        nlinarith [sq_nonneg ‖D.eE (D.P r (u r))‖, sq_nonneg ‖D.eE (D.Q r (u r))‖]
    linarith
  -- Step 2: `-exp(-γ' * σ) * V_-(σ, u(σ))` is antitone on `[τ₁, t]`.
  have hψ_ac : AbsolutelyContinuousOnInterval
      (fun s ↦ -(Real.exp (-D.γ' * s) * D.VMinus s (u s))) τ₁ t :=
    ((((absCont_id τ₁ t).comp_of_contDiffAt
      (φ := fun s ↦ Real.exp (-D.γ' * s)) fun _ _ ↦ by fun_prop)).mul hVM_ac).neg
  have hψ_le : -(Real.exp (-D.γ' * t) * D.VMinus t (u t)) ≤
      -(Real.exp (-D.γ' * τ₁) * D.VMinus τ₁ (u τ₁)) := by
    refine antitone_of_absCont_ae_deriv_nonpos
      (φ := fun s ↦ -(Real.exp (-D.γ' * s) * D.VMinus s (u s)))
      (φ' := fun r ↦ -(Real.exp (-D.γ' * r) * (-D.γ' * D.VMinus r (u r) +
        (2 * D.γ' * D.VMinus r (u r) + ‖D.eE (D.Q r (u r))‖ ^ 2 +
          2 * D.BMinus r (u r) (g r))))) hτt hψ_ac ?_ ?_
    · filter_upwards [hae_d] with r hr hmem
      have hr' : r ∈ uIoc τ₁ t := by rwa [uIoc_of_le hτt]
      have hexp_d : HasDerivAt (fun s ↦ Real.exp (-D.γ' * s))
          (-D.γ' * Real.exp (-D.γ' * r)) r := by
        simpa only [id_eq, mul_one, mul_comm] using
          (((hasDerivAt_id r).const_mul (-D.γ')).exp).congr_deriv (by simp [mul_comm])
      exact (hexp_d.mul (hr hr').2).neg.congr_deriv (by ring)
    · filter_upwards [hsmall] with r hr hmem
      obtain ⟨-, h2⟩ := D.flatConj_bilin_cone_bound (hr hmem)
      have hcr : D.VPlus r (u r) ≤ 2 * D.VMinus r (u r) := hcone_all r ⟨hmem.1.le, hmem.2⟩
      have ha2 := neg_le_abs (2 * D.BMinus r (u r) (g r))
      have hγ := D.γ'_pos
      refine neg_nonpos.mpr (mul_nonneg (Real.exp_nonneg _) ?_)
      nlinarith [sq_nonneg ‖D.eE (D.Q r (u r))‖]
  have hVM_decay : D.VMinus τ₁ (u τ₁) ≤ Real.exp (-D.γ' * (t - τ₁)) * D.VMinus t (u t) := by
    have h1 : Real.exp (-D.γ' * τ₁) * D.VMinus τ₁ (u τ₁) ≤
        Real.exp (-D.γ' * t) * D.VMinus t (u t) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (D.γ' * τ₁))
    have hc1 : Real.exp (D.γ' * τ₁) * Real.exp (-D.γ' * τ₁) = 1 := by
      rw [← Real.exp_add, show D.γ' * τ₁ + -D.γ' * τ₁ = 0 by ring, Real.exp_zero]
    have hc2 : Real.exp (D.γ' * τ₁) * Real.exp (-D.γ' * t) = Real.exp (-D.γ' * (t - τ₁)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← mul_assoc, hc1, one_mul, ← mul_assoc, hc2] at hmul
    exact hmul
  have hsq : ‖u τ₁‖ ^ 2 ≤ (D.coneDecayConst * Real.exp (-(D.γ' / 2) * (t - τ₁)) * ‖u t‖) ^ 2 := by
    have hc1 := D.lyapLowerConst_pos; have hc2 := D.lyapUpperConst_pos
    have hlow := D.lyapLowerConst_mul_le_VPlus_add_VMinus τ₁ (u τ₁)
    have hup := D.VPlus_add_VMinus_le t (u t)
    have hVM_t : D.VMinus t (u t) ≤ D.lyapUpperConst * ‖u t‖ ^ 2 := by
      linarith [D.VPlus_nonneg t (u t)]
    have hstep : D.lyapLowerConst * ‖u τ₁‖ ^ 2 ≤
        3 * Real.exp (-D.γ' * (t - τ₁)) * (D.lyapUpperConst * ‖u t‖ ^ 2) := by
      calc D.lyapLowerConst * ‖u τ₁‖ ^ 2
          ≤ D.VPlus τ₁ (u τ₁) + D.VMinus τ₁ (u τ₁) := hlow
        _ ≤ 3 * D.VMinus τ₁ (u τ₁) := by linarith
        _ ≤ 3 * (Real.exp (-D.γ' * (t - τ₁)) * D.VMinus t (u t)) :=
            mul_le_mul_of_nonneg_left hVM_decay (by norm_num)
        _ ≤ 3 * (Real.exp (-D.γ' * (t - τ₁)) * (D.lyapUpperConst * ‖u t‖ ^ 2)) := by
            gcongr
        _ = 3 * Real.exp (-D.γ' * (t - τ₁)) * (D.lyapUpperConst * ‖u t‖ ^ 2) := by ring
    have hdiv : ‖u τ₁‖ ^ 2 ≤
        (3 * D.lyapUpperConst / D.lyapLowerConst) * Real.exp (-D.γ' * (t - τ₁)) * ‖u t‖ ^ 2 := by
      rw [show (3 * D.lyapUpperConst / D.lyapLowerConst) * Real.exp (-D.γ' * (t - τ₁)) *
          ‖u t‖ ^ 2 = (3 * Real.exp (-D.γ' * (t - τ₁)) * (D.lyapUpperConst * ‖u t‖ ^ 2)) /
          D.lyapLowerConst by ring]
      exact (le_div_iff₀ hc1).2 (by linarith)
    refine hdiv.trans_eq ?_
    rw [mul_pow, mul_pow, coneDecayConst, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
    rw [show -D.γ' * (t - τ₁) = ((2 : ℕ) : ℝ) * (-(D.γ' / 2) * (t - τ₁)) by push_cast; ring]
  have hcdc := D.coneDecayConst_pos
  exact le_of_sq_le_sq hsq (by positivity)

end FlatConjLyapEquiv

end LyapunovForms

end Dynamics
