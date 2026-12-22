module

public import PaperLib.Analysis.Distribution.Homogeneous.Euler
public import PaperLib.Analysis.Distribution.SphereSingleLayer
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.LinearEquiv
public import TauCeti.Analysis.Distribution.Restriction

import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Distribution.Order
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Polar Jet Vanishing, 1D Degree-Zero Jump Representation, and Spherical Radial Averages

This module establishes the foundational ingredients for degree-zero positively homogeneous
distributions: vanishing of point-supported degree-zero distributions on nontrivial
finite-dimensional spaces, the one-dimensional Heaviside jump representation and even constant
specialization, and the continuous spherical radial-average operator
`TestFunction.sphereRadialAverage` into `SphereTestFunction E` together with its dilation scaling
law.

## Main declarations

* `TestFunction.iteratedFDeriv_eulerCLM`, `TestFunction.iteratedFDeriv_eulerCLM_zero`: exact
  iterated Fréchet derivative formula for the radial Euler operator on test functions and its
  simplification at the origin.
* `Distribution.eq_zero_of_dsupport_subset_zero_of_eulerOp_eq_zero`,
  `Distribution.eq_zero_of_dsupport_subset_zero_of_isPosHomogeneous_zero`: every point-supported
  degree-zero positively homogeneous distribution on a nontrivial finite-dimensional space vanishes.
* `Distribution.heavisidePosReal`, `Distribution.heavisideNegReal`,
  `Distribution.existsUnique_eq_jump_of_isPosHomogeneous_zero_real`,
  `Distribution.existsUnique_apply_eq_jump_of_isPosHomogeneous_zero_real`,
  `Distribution.existsUnique_eq_ofFun_const_of_isEven_of_isPosHomogeneous_zero_real`: 1D
  Heaviside jump representation and even constant specialization.
* `SphereTestFunction.integral_sphereBump1D_mul_pow_pos`, `SphereTestFunction.extendToTestCLM`,
  `TestFunction.sphereRadialAverageComplexCLM`, `TestFunction.sphereRadialAverage`,
  `TestFunction.sphereRadialAverage_dilateCLM`: smooth radial-bump polar test/averaging
  machinery and its positive dilation scaling law.

## References

* Ricardo Estrada, Kevin Kellinsky-Gonzalez, *Distributional point values and delta sequences*,
  arXiv:2102.13641 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Interval NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### Point-supported degree-zero homogeneous distributions vanish -/

namespace TestFunction

section EulerJet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma fin_cons_snoc_eq_snoc_cons (a x : E) {m : ℕ} (w : Fin m → E) :
    Fin.cons a (Fin.snoc (α := fun _ ↦ E) w x) =
      Fin.snoc (α := fun _ ↦ E) (Fin.cons a w) x := by
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, ← Fin.castSucc_zero, Fin.snoc_castSucc, Fin.cons_zero]
  | succ j =>
    cases j using Fin.lastCases with
    | last => rw [Fin.cons_succ, Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
    | cast k =>
      rw [Fin.cons_succ, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.cons_succ]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma update_fin_snoc_last {m : ℕ} (w : Fin m → E) (x y : E) :
    Function.update (Fin.snoc (α := fun _ ↦ E) w x) (Fin.last m) y =
      Fin.snoc (α := fun _ ↦ E) w y := by
  ext i
  cases i using Fin.lastCases with
  | last => simp
  | cast j => simp [Function.update, Fin.castSucc_ne_last]

private lemma iteratedFDeriv_snoc_swap {f : E → F} (hf : ContDiff ℝ ∞ f)
    {m : ℕ} (x a : E) (w : Fin m → E) :
    iteratedFDeriv ℝ (m + 1) f x (Fin.snoc (α := fun _ ↦ E) w a) =
      iteratedFDeriv ℝ (m + 1) f x (Fin.cons a w) := by
  have hperm : List.Perm (List.ofFn (Fin.snoc (α := fun _ ↦ E) w a))
      (List.ofFn (Fin.cons a w)) := by
    rw [List.ofFn_succ', List.ofFn_succ]
    simp only [Fin.snoc_last, Fin.cons_zero, List.concat_eq_append]
    simp
  have h1 := TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (𝕜 := ℝ)
    (hf.of_le (mod_cast le_top)) (Fin.snoc (α := fun _ ↦ E) w a) x
  have h2 := TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (𝕜 := ℝ)
    (hf.of_le (mod_cast le_top)) (Fin.cons a w) x
  rw [← h1, ← h2]
  exact congrFun (hperm.iteratedFDerivAlong_eq hf (by simp)) x

private def updateLastCLM {m : ℕ} (u : Fin (m + 1) → E) :
    (E [×(m + 1)]→L[ℝ] F) →L[ℝ] E →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun M ↦
        { toFun := fun z ↦ M (Function.update u (Fin.last m) z)
          map_add' := fun z₁ z₂ ↦ M.map_update_add u (Fin.last m) z₁ z₂
          map_smul' := fun c z ↦ M.map_update_smul u (Fin.last m) c z
          cont := M.cont.comp (continuous_const.update (Fin.last m) continuous_id) }
      map_add' := fun _ _ ↦ by ext z; rfl
      map_smul' := fun _ _ ↦ by ext z; rfl }
    (∏ i ∈ Finset.univ.erase (Fin.last m), ‖u i‖) fun M ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
      refine (M.le_opNorm (Function.update u (Fin.last m) z)).trans_eq ?_
      have hprod : ∏ i : Fin (m + 1), ‖Function.update u (Fin.last m) z i‖ =
          ‖z‖ * ∏ i ∈ Finset.univ.erase (Fin.last m), ‖u i‖ := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ‖Function.update u (Fin.last m) z i‖)
          (Finset.mem_univ (Fin.last m)), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hprod]
      ring

private lemma iteratedFDeriv_fderiv_self {f : E → F} (hf : ContDiff ℝ ∞ f)
    (m : ℕ) (x : E) (v : Fin m → E) :
    iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ f y y) x v =
      (m : ℝ) • iteratedFDeriv ℝ m f x v +
        iteratedFDeriv ℝ (m + 1) f x (Fin.snoc (α := fun _ ↦ E) v x) := by
  induction m generalizing x with
  | zero =>
    simp [iteratedFDeriv_one_apply, Fin.snoc]
  | succ m ih =>
    set a : E := v 0
    set w : Fin m → E := Fin.tail v
    have hv : v = Fin.cons a w := (Fin.cons_self_tail v).symm
    have hg : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ f y y) :=
      ((hf.fderiv_right (by simp)).clm_apply contDiff_id)
    have hgm : DifferentiableAt ℝ (iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ f y y)) x :=
      (hg.differentiable_iteratedFDeriv (m := m) (mod_cast WithTop.coe_lt_top m)) x
    have hlhs : iteratedFDeriv ℝ (m + 1) (fun y ↦ fderiv ℝ f y y) x v =
        fderiv ℝ (fun y ↦ iteratedFDeriv ℝ m (fun z ↦ fderiv ℝ f z z) y w) x a := by
      rw [hv, iteratedFDeriv_succ_apply_left, fderiv_continuousMultilinear_apply_const_apply hgm]
      rfl
    have hfun : (fun y ↦ iteratedFDeriv ℝ m (fun z ↦ fderiv ℝ f z z) y w) =
        fun y ↦ (m : ℝ) • iteratedFDeriv ℝ m f y w +
          updateLastCLM (F := F) (Fin.snoc (α := fun _ ↦ E) w x)
            (iteratedFDeriv ℝ (m + 1) f y) y := by
      ext y
      rw [ih y w]
      congr 1
      change iteratedFDeriv ℝ (m + 1) f y (Fin.snoc (α := fun _ ↦ E) w y) =
        iteratedFDeriv ℝ (m + 1) f y
          (Function.update (Fin.snoc (α := fun _ ↦ E) w x) (Fin.last m) y)
      rw [update_fin_snoc_last]
    have hfm : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) x :=
      (hf.differentiable_iteratedFDeriv (m := m) (mod_cast WithTop.coe_lt_top m)) x
    have hfm1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
      (hf.differentiable_iteratedFDeriv (m := m + 1) (mod_cast WithTop.coe_lt_top (m + 1))) x
    have hd1 : HasFDerivAt (fun y ↦ (m : ℝ) • iteratedFDeriv ℝ m f y w)
        (((m : ℝ) • ContinuousLinearMap.id ℝ F) ∘L
          (fderiv ℝ (fun y ↦ iteratedFDeriv ℝ m f y w) x)) x :=
      ((m : ℝ) • ContinuousLinearMap.id ℝ F).hasFDerivAt.comp x
        (hfm.continuousMultilinear_apply_const w).hasFDerivAt
    have hd2 : HasFDerivAt
        (fun y ↦ updateLastCLM (F := F) (Fin.snoc (α := fun _ ↦ E) w x)
          (iteratedFDeriv ℝ (m + 1) f y) y) _ x :=
      ((updateLastCLM (F := F) (Fin.snoc (α := fun _ ↦ E) w x)).hasFDerivAt.comp x
        hfm1.hasFDerivAt).clm_apply (hasFDerivAt_id x)
    have hfd : fderiv ℝ (fun y ↦ iteratedFDeriv ℝ m (fun z ↦ fderiv ℝ f z z) y w) x =
        ((m : ℝ) • ContinuousLinearMap.id ℝ F) ∘L
            (fderiv ℝ (fun y ↦ iteratedFDeriv ℝ m f y w) x) +
          (((⇑(updateLastCLM (F := F) (Fin.snoc (α := fun _ ↦ E) w x)) ∘
              iteratedFDeriv ℝ (m + 1) f) x).comp (ContinuousLinearMap.id ℝ E) +
            ((updateLastCLM (F := F) (Fin.snoc (α := fun _ ↦ E) w x) ∘L
              fderiv ℝ (iteratedFDeriv ℝ (m + 1) f) x).flip (id x))) := by
      rw [hfun]
      exact (hd1.add hd2).fderiv
    rw [hlhs, hfd, add_apply,
      ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      fderiv_continuousMultilinear_apply_const_apply hfm]
    have hsucc : fderiv ℝ (iteratedFDeriv ℝ m f) x a w =
        iteratedFDeriv ℝ (m + 1) f x v := by
      rw [hv, iteratedFDeriv_succ_apply_left]
      rfl
    rw [hsucc]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply,
      Function.comp_apply, id_eq, updateLastCLM, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_mk', update_fin_snoc_last]
    have hswap : iteratedFDeriv ℝ (m + 1) f x (Fin.snoc (α := fun _ ↦ E) w a) =
        iteratedFDeriv ℝ (m + 1) f x v := by
      rw [hv]
      exact iteratedFDeriv_snoc_swap hf x a w
    have hnext : fderiv ℝ (iteratedFDeriv ℝ (m + 1) f) x a (Fin.snoc (α := fun _ ↦ E) w x) =
        iteratedFDeriv ℝ (m + 2) f x (Fin.snoc (α := fun _ ↦ E) v x) := by
      rw [hv, ← fin_cons_snoc_eq_snoc_cons, iteratedFDeriv_succ_apply_left]
      rfl
    rw [hswap, hnext]
    push_cast
    rw [add_smul, one_smul]
    abel

/-- Exact iterated Fréchet derivative formula for the radial Euler operator `TestFunction.eulerCLM`:
`D^m (eulerCLM φ)(x)(v) = m • D^m φ(x)(v) + D^{m + 1} φ(x)(Fin.snoc v x)`. -/
theorem iteratedFDeriv_eulerCLM (φ : 𝓓(Ω, F)) (m : ℕ) (x : E) (v : Fin m → E) :
    iteratedFDeriv ℝ m (eulerCLM φ : E → F) x v =
      (m : ℝ) • iteratedFDeriv ℝ m (φ : E → F) x v +
        iteratedFDeriv ℝ (m + 1) (φ : E → F) x (Fin.snoc (α := fun _ ↦ E) v x) := by
  have hcoe : (eulerCLM φ : E → F) = fun y ↦ fderiv ℝ (φ : E → F) y y :=
    funext (eulerCLM_apply φ)
  rw [hcoe]
  exact iteratedFDeriv_fderiv_self φ.contDiff m x v

/-- At the origin, the `m`-th Fréchet derivative of `TestFunction.eulerCLM φ` scales by `m`:
`D^m (eulerCLM φ)(0) = m • D^m φ(0)`. -/
theorem iteratedFDeriv_eulerCLM_zero (φ : 𝓓(Ω, F)) (m : ℕ) :
    iteratedFDeriv ℝ m (eulerCLM φ : E → F) 0 =
      (m : ℝ) • iteratedFDeriv ℝ m (φ : E → F) 0 := by
  ext v
  rw [iteratedFDeriv_eulerCLM, smul_apply]
  have h0 : iteratedFDeriv ℝ (m + 1) (φ : E → F) 0 (Fin.snoc (α := fun _ ↦ E) v 0) = 0 :=
    (iteratedFDeriv ℝ (m + 1) (φ : E → F) 0).map_coord_zero (Fin.last m) (by simp)
  rw [h0, add_zero]

end EulerJet

end TestFunction

namespace Distribution

section ZeroPointHomogeneous

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pushing a positively homogeneous distribution forward along a continuous `ℝ`-linear map
preserves the degree of positive homogeneity. -/
theorem IsPosHomogeneous.mapCLM {Ω : Opens E} {n : ℕ∞} {hΩ : IsOpenCone Ω} {deg : ℝ}
    {F₁ F₂ : Type*} [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
    [IsTopologicalAddGroup F₁] [ContinuousSMul ℝ F₁]
    [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
    [IsTopologicalAddGroup F₂] [ContinuousSMul ℝ F₂]
    (L : F₁ →L[ℝ] F₂) {T : 𝓓'^{n}(Ω, F₁)} (hT : IsPosHomogeneous hΩ deg T) :
    IsPosHomogeneous hΩ deg (mapCLM L T) := by
  rw [isPosHomogeneous_iff_apply] at hT ⊢
  intro r hr φ
  rw [mapCLM_apply, hT hr φ, map_smul, mapCLM_apply]

/-- Restriction commutes with directional differentiation on distributions when `Ω' ≤ Ω`. -/
theorem lineDerivOp_restrictCLM {Ω Ω' : Opens E} (h : Ω' ≤ Ω)
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] (T : 𝓓'(Ω, F)) (v : E) :
    ∂_{v} (restrictCLM T : 𝓓'(Ω', F)) = restrictCLM (∂_{v} T) := by
  ext φ
  rw [lineDerivOp_apply_apply, restrictCLM_apply, restrictCLM_apply, lineDerivOp_apply_apply]
  congr 1
  ext x
  simp [h]

private lemma isPosHomogeneous_restrictCLM {Ω Ω' : Opens E} (h : Ω' ≤ Ω)
    {hΩ : IsOpenCone Ω} {hΩ' : IsOpenCone Ω'} {deg : ℝ}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] {T : 𝓓'(Ω, F)} (hT : IsPosHomogeneous hΩ deg T) :
    IsPosHomogeneous hΩ' deg (restrictCLM T : 𝓓'(Ω', F)) := by
  rw [isPosHomogeneous_iff_apply] at hT ⊢
  intro r hr φ
  rw [restrictCLM_apply, restrictCLM_apply, ← hT hr (TestFunction.monoCLM ℝ φ)]
  congr 1
  ext x
  simp [h]

variable [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every distribution `S : 𝓓'((⊤ : Opens E), F)` supported in `{0}` and annihilated by `eulerOp`
on a nontrivial finite-dimensional space vanishes identically. -/
theorem eq_zero_of_dsupport_subset_zero_of_eulerOp_eq_zero (S : 𝓓'((⊤ : Opens E), F))
    (hsupp : dsupport S ⊆ {0}) (hE : eulerOp S = 0) : S = 0 := by
  obtain ⟨N, hN⟩ := exists_apply_eq_zero_of_iteratedFDeriv_eq_zero S
    (trivial : (0 : E) ∈ (⊤ : Opens E)) hsupp
  have hdesc : ∀ m : ℕ, m ≤ N + 1 → ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      (∀ i < N + 1 - m, iteratedFDeriv ℝ i (φ : E → ℝ) 0 = 0) → S φ = 0 := by
    intro m
    induction m with
    | zero => exact fun _ φ hφ ↦ hN φ fun i hi ↦ hφ i (Nat.lt_succ_of_le hi)
    | succ m ih =>
      intro hm φ hφ
      let k : ℕ := N + 1 - (m + 1)
      have hkm : N + 1 - m = k + 1 := by omega
      let ψ : 𝓓((⊤ : Opens E), ℝ) := TestFunction.eulerCLM φ - (k : ℝ) • φ
      have hψ_jet : ∀ i < N + 1 - m, iteratedFDeriv ℝ i (ψ : E → ℝ) 0 = 0 := by
        intro i hi
        rw [hkm] at hi
        have hsub : (ψ : E → ℝ) = (TestFunction.eulerCLM φ : E → ℝ) -
            (fun x ↦ (k : ℝ) • (φ : E → ℝ) x) := rfl
        have h1 : ContDiffAt ℝ i (TestFunction.eulerCLM φ : E → ℝ) 0 :=
          (TestFunction.eulerCLM φ).contDiff.contDiffAt.of_le (mod_cast le_top)
        have h2 : ContDiffAt ℝ i (fun x ↦ (k : ℝ) • (φ : E → ℝ) x) 0 :=
          (φ.contDiff.const_smul (k : ℝ)).contDiffAt.of_le (mod_cast le_top)
        rw [hsub, iteratedFDeriv_sub_apply h1 h2, TestFunction.iteratedFDeriv_eulerCLM_zero,
          iteratedFDeriv_const_smul_apply' (φ.contDiff.contDiffAt.of_le (mod_cast le_top))]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
        · simp [hφ i hik]
        · simp
      have hSψ : S ψ = 0 := ih (by omega) ψ hψ_jet
      have hSe : S (TestFunction.eulerCLM φ) = (k : ℝ) • S φ :=
        sub_eq_zero.mp (by simpa [ψ, map_sub, map_smul] using hSψ)
      have hEφ : eulerOp S φ = 0 := by rw [hE]; rfl
      rw [eulerOp_apply, map_add, map_smul, hSe, neg_eq_zero, ← add_smul] at hEφ
      have hpos : (0 : ℝ) < (k : ℝ) + (Module.finrank ℝ E : ℝ) := by
        have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
        positivity
      simpa [smul_smul, hpos.ne'] using
        congrArg (((k : ℝ) + (Module.finrank ℝ E : ℝ))⁻¹ • ·) hEφ
  ext φ
  rw [hdesc (N + 1) le_rfl φ fun i hi ↦ by simp at hi, zero_apply]

/-- **Vanishing of point-supported degree-zero homogeneous distributions**: on a nontrivial
finite-dimensional real normed space `E`, any distribution `S : 𝓓'((⊤ : Opens E), F)` with
`dsupport S ⊆ {0}` and `IsPosHomogeneous isOpenCone_top 0 S` vanishes identically. -/
theorem eq_zero_of_dsupport_subset_zero_of_isPosHomogeneous_zero (S : 𝓓'((⊤ : Opens E), F))
    (hsupp : dsupport S ⊆ {0}) (hS : IsPosHomogeneous isOpenCone_top 0 S) : S = 0 :=
  eq_zero_of_dsupport_subset_zero_of_eulerOp_eq_zero S hsupp
    (by simpa using (isPosHomogeneous_iff_eulerOp_eq_smul isOpenCone_top 0 S).1 hS)

end ZeroPointHomogeneous

/-! ### One-dimensional degree-zero jump representation -/

section OneDimJump

/-- The positive-ray Heaviside distribution `φ ↦ ∫ x in Ioi 0, φ x` on `ℝ`. -/
@[expose] def heavisidePosReal : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  ofFun (⊤ : Opens ℝ) ((Ioi (0 : ℝ)).indicator 1) volume ⊤

/-- The negative-ray Heaviside distribution `φ ↦ ∫ x in Iio 0, φ x` on `ℝ`. -/
@[expose] def heavisideNegReal : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  ofFun (⊤ : Opens ℝ) ((Iio (0 : ℝ)).indicator 1) volume ⊤

/-- Definitional unfolding of `Distribution.heavisidePosReal`. -/
theorem heavisidePosReal_def :
    heavisidePosReal = ofFun (⊤ : Opens ℝ) ((Ioi (0 : ℝ)).indicator 1) volume ⊤ := rfl

/-- Definitional unfolding of `Distribution.heavisideNegReal`. -/
theorem heavisideNegReal_def :
    heavisideNegReal = ofFun (⊤ : Opens ℝ) ((Iio (0 : ℝ)).indicator 1) volume ⊤ := rfl

private lemma locallyIntegrableOn_indicator_one {s : Set ℝ} (hs : MeasurableSet s) :
    LocallyIntegrableOn (s.indicator (1 : ℝ → ℝ)) (⊤ : Opens ℝ) volume :=
  ((locallyIntegrable_const (1 : ℝ)).indicator hs).locallyIntegrableOn _

/-- Evaluation of `Distribution.heavisidePosReal` on a real test function. -/
@[simp, grind =]
theorem heavisidePosReal_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    heavisidePosReal φ = ∫ x in Ioi (0 : ℝ), φ x := by
  rw [heavisidePosReal_def, ofFun_apply (locallyIntegrableOn_indicator_one measurableSet_Ioi),
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [hx]

/-- Evaluation of `Distribution.heavisideNegReal` on a real test function. -/
@[simp, grind =]
theorem heavisideNegReal_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    heavisideNegReal φ = ∫ x in Iio (0 : ℝ), φ x := by
  rw [heavisideNegReal_def, ofFun_apply (locallyIntegrableOn_indicator_one measurableSet_Iio),
    ← integral_indicator measurableSet_Iio]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Iio (0 : ℝ) <;> simp [hx]

/-- The sum `heavisideNegReal + heavisidePosReal` is integration against the constant `1`. -/
theorem heavisideNegReal_add_heavisidePosReal :
    heavisideNegReal + heavisidePosReal = ofFun (⊤ : Opens ℝ) (fun _ ↦ (1 : ℝ)) volume ⊤ := by
  rw [heavisideNegReal_def, heavisidePosReal_def,
    ← ofFun_add (locallyIntegrableOn_indicator_one measurableSet_Iio)
      (locallyIntegrableOn_indicator_one measurableSet_Ioi)]
  refine ofFun_congr_ae ?_
  have hcompl : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae hcompl] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · simp [hlt, not_lt.mpr hlt.le]
  · simp [hgt, not_lt.mpr hgt.le]

/-- `heavisidePosReal` is positively homogeneous of degree `0`. -/
theorem isPosHomogeneous_heavisidePosReal :
    IsPosHomogeneous isOpenCone_top 0 heavisidePosReal := by
  rw [isPosHomogeneous_iff_homothetyPullbackCLM]
  intro r hr
  rw [Real.rpow_zero, one_smul, heavisidePosReal_def,
    homothetyPullbackCLM_ofFun hr (isOpenCone_top hr) volume
      (locallyIntegrableOn_indicator_one measurableSet_Ioi)]
  congr 1
  ext x
  by_cases hx : 0 < x <;> simp [hx, mul_pos_iff_of_pos_left hr]

/-- `heavisideNegReal` is positively homogeneous of degree `0`. -/
theorem isPosHomogeneous_heavisideNegReal :
    IsPosHomogeneous isOpenCone_top 0 heavisideNegReal := by
  rw [isPosHomogeneous_iff_homothetyPullbackCLM]
  intro r hr
  rw [Real.rpow_zero, one_smul, heavisideNegReal_def,
    homothetyPullbackCLM_ofFun hr (isOpenCone_top hr) volume
      (locallyIntegrableOn_indicator_one measurableSet_Iio)]
  congr 1
  ext x
  by_cases hx : x < 0
  · simp [hx, mul_neg_of_pos_of_neg hr hx]
  · have hmul : ¬ r * x < 0 := by nlinarith
    simp [hx, hmul]

/-- Reflection swaps `heavisidePosReal` to `heavisideNegReal`. -/
@[simp]
theorem reflectCLM_heavisidePosReal (hsym : Set.MapsTo Neg.neg ((⊤ : Opens ℝ) : Set ℝ)
    (⊤ : Opens ℝ)) :
    reflectCLM hsym heavisidePosReal = heavisideNegReal := by
  ext φ
  rw [reflectCLM_apply, heavisidePosReal_apply, heavisideNegReal_apply,
    TestFunction.reflectCLM_eq_dilateCLM, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Iio,
    ← integral_neg_eq_self (fun x : ℝ ↦ (Iio (0 : ℝ)).indicator (φ : ℝ → ℝ) x)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : 0 < x
  · simp [hx, neg_lt_zero.mpr hx]
  · have hneg : ¬ -x < 0 := not_lt.mpr (neg_nonneg.mpr (not_lt.mp hx))
    simp [hx, hneg]

/-- Reflection swaps `heavisideNegReal` to `heavisidePosReal`. -/
@[simp]
theorem reflectCLM_heavisideNegReal (hsym : Set.MapsTo Neg.neg ((⊤ : Opens ℝ) : Set ℝ)
    (⊤ : Opens ℝ)) :
    reflectCLM hsym heavisideNegReal = heavisidePosReal := by
  rw [← reflectCLM_heavisidePosReal hsym, reflectCLM_reflectCLM]

/-- The open positive half-line `(0, ∞)` is an open cone. -/
theorem isOpenCone_Ioi : IsOpenCone (⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ) :=
  fun _ hr _ hx ↦ mul_pos hr hx

/-- The open negative half-line `(-∞, 0)` is an open cone. -/
theorem isOpenCone_Iio : IsOpenCone (⟨Iio (0 : ℝ), isOpen_Iio⟩ : Opens ℝ) :=
  fun _ hr _ hx ↦ mul_neg_of_pos_of_neg hr hx

private lemma eulerOp_real_eq_smulLeftCLM_lineDerivOp {Ω : Opens ℝ}
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] (T : 𝓓'(Ω, F)) :
    eulerOp T = smulLeftCLM Ω F ⊤ id (∂_{(1 : ℝ)} T) := by
  have h := eulerOp_eq_sum_basis (Module.Basis.singleton Unit ℝ) T
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    Module.Basis.singleton_apply] at h
  rw [h]
  ext φ
  simp only [smulLeftCLM_apply_apply]
  congr 1
  ext x
  rw [TestFunction.smulLeftCLM_apply_apply (ContinuousLinearMap.contDiff _),
    TestFunction.smulLeftCLM_apply_apply contDiff_id]
  simp

private lemma lineDerivOp_eq_zero_of_isPosHomogeneous_zero_on_halfLine
    {Ω : Opens ℝ} (h0 : (0 : ℝ) ∉ Ω) (hΩ : IsOpenCone Ω)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : 𝓓'(Ω, F)) (hU : IsPosHomogeneous hΩ 0 U) (v : ℝ) :
    ∂_{v} U = 0 := by
  have h1 : ∂_{(1 : ℝ)} U = 0 := by
    have hE : eulerOp U = 0 := by
      simpa using (isPosHomogeneous_iff_eulerOp_eq_smul hΩ 0 U).1 hU
    rw [eulerOp_real_eq_smulLeftCLM_lineDerivOp] at hE
    ext φ
    have hinv : ContDiffOn ℝ ∞ (fun x : ℝ ↦ x⁻¹) (Ω : Set ℝ) := fun x hx ↦
      (contDiffAt_inv ℝ fun h ↦ h0 (h ▸ hx)).contDiffWithinAt
    obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hinv φ
    have hmul : TestFunction.smulLeftCLM Ω ℝ ⊤ id ψ = φ := by
      ext x
      rw [TestFunction.smulLeftCLM_apply_apply contDiff_id, hψ]
      change x * (x⁻¹ * φ x) = φ x
      by_cases hx : x ∈ Ω
      · exact mul_inv_cancel_left₀ (fun h ↦ h0 (h ▸ hx)) (φ x)
      · simp [φ.zero_on_compl hx]
    have h0' := congrArg (fun S : 𝓓'(Ω, F) ↦ S ψ) hE
    rw [smulLeftCLM_apply_apply, hmul, zero_apply] at h0'
    exact h0'
  rw [show v = v • (1 : ℝ) by simp, LineDerivLeftSMul.lineDerivOp_left_smul, h1, smul_zero]

/-- A Banach-valued degree-zero positively homogeneous distribution on `(0, ∞)` is integration
against a unique constant. -/
theorem existsUnique_eq_ofFun_const_on_Ioi_of_isPosHomogeneous_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (U : 𝓓'(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, F))
    (hU : IsPosHomogeneous isOpenCone_Ioi 0 U) :
    ∃! c : F, U = ofFun ⟨Ioi (0 : ℝ), isOpen_Ioi⟩ (fun _ ↦ c) volume ⊤ :=
  existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero U volume isConnected_Ioi
    (lineDerivOp_eq_zero_of_isPosHomogeneous_zero_on_halfLine (by simp) isOpenCone_Ioi U hU)

/-- A Banach-valued degree-zero positively homogeneous distribution on `(-∞, 0)` is integration
against a unique constant. -/
theorem existsUnique_eq_ofFun_const_on_Iio_of_isPosHomogeneous_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (U : 𝓓'(⟨Iio (0 : ℝ), isOpen_Iio⟩, F))
    (hU : IsPosHomogeneous isOpenCone_Iio 0 U) :
    ∃! c : F, U = ofFun ⟨Iio (0 : ℝ), isOpen_Iio⟩ (fun _ ↦ c) volume ⊤ :=
  existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero U volume isConnected_Iio
    (lineDerivOp_eq_zero_of_isPosHomogeneous_zero_on_halfLine (by simp) isOpenCone_Iio U hU)

private lemma isVanishingOn_halfLine_of_sub_eq_const
    (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {s : Set ℝ} (hs : IsOpen s)
    (c : ℝ) (hconst : (restrictCLM T : 𝓓'(⟨s, hs⟩, ℝ)) =
      ofFun ⟨s, hs⟩ (fun _ ↦ c) volume ⊤)
    (H : 𝓓'((⊤ : Opens ℝ), ℝ))
    (hH : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport φ ⊆ s →
      H φ = c * ∫ x in s, φ x) :
    IsVanishingOn (T - H) s := by
  intro φ hφ
  let Ωs : Opens ℝ := ⟨s, hs⟩
  let φ' : 𝓓(Ωs, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have hmono : TestFunction.monoCLM ℝ φ' = φ := by ext x; simp [φ']
  have hTφ : T φ = c * ∫ x in s, φ x := by
    have := congrArg (fun U : 𝓓'(Ωs, ℝ) ↦ U φ') hconst
    rw [restrictCLM_apply, hmono, ofFun_apply (locallyIntegrableOn_const c)] at this
    rw [this, integral_smul_const, smul_eq_mul, mul_comm,
      ← integral_indicator hs.measurableSet]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s
    · simp [hx, φ']
    · simp [hx, φ'.zero_on_compl (by simpa [Ωs] using hx)]
  change T φ - H φ = 0
  rw [hTφ, hH φ hφ, sub_self]

/-- **One-dimensional degree-zero jump representation**: every degree-zero positively homogeneous
real distribution on `ℝ` is a unique linear combination
`c₁ • heavisideNegReal + c₂ • heavisidePosReal`. -/
theorem existsUnique_eq_jump_of_isPosHomogeneous_zero_real
    (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (hT : IsPosHomogeneous isOpenCone_top 0 T) :
    ∃! p : ℝ × ℝ, T = p.1 • heavisideNegReal + p.2 • heavisidePosReal := by
  obtain ⟨c₂, hc₂, -⟩ := existsUnique_eq_ofFun_const_on_Ioi_of_isPosHomogeneous_zero _
    (isPosHomogeneous_restrictCLM le_top hT)
  obtain ⟨c₁, hc₁, -⟩ := existsUnique_eq_ofFun_const_on_Iio_of_isPosHomogeneous_zero _
    (isPosHomogeneous_restrictCLM le_top hT)
  let J : 𝓓'((⊤ : Opens ℝ), ℝ) := c₁ • heavisideNegReal + c₂ • heavisidePosReal
  let S : 𝓓'((⊤ : Opens ℝ), ℝ) := T - J
  have hdisj_zero : ∀ {s t : Set ℝ} {φ : 𝓓((⊤ : Opens ℝ), ℝ)}, Disjoint s t →
      tsupport φ ⊆ t → ∫ x in s, φ x = 0 := fun hst hφ ↦
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ image_eq_zero_of_notMem_tsupport
      fun hm ↦ hst.notMem_of_mem_left hx (hφ hm)
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
  have hS_pos : IsVanishingOn S (Ioi 0) :=
    isVanishingOn_halfLine_of_sub_eq_const T isOpen_Ioi c₂ hc₂ J fun φ hφ ↦ by
      have h0 : heavisideNegReal φ = 0 :=
        (heavisideNegReal_apply φ).trans (hdisj_zero hdisj hφ)
      change c₁ * heavisideNegReal φ + c₂ * heavisidePosReal φ = _
      rw [h0, heavisidePosReal_apply, mul_zero, zero_add]
  have hS_neg : IsVanishingOn S (Iio 0) :=
    isVanishingOn_halfLine_of_sub_eq_const T isOpen_Iio c₁ hc₁ J fun φ hφ ↦ by
      have h0 : heavisidePosReal φ = 0 :=
        (heavisidePosReal_apply φ).trans (hdisj_zero hdisj.symm hφ)
      change c₁ * heavisideNegReal φ + c₂ * heavisidePosReal φ = _
      rw [h0, heavisideNegReal_apply, mul_zero, add_zero]
  have hS0 : S = 0 := eq_zero_of_dsupport_subset_zero_of_isPosHomogeneous_zero S
    (fun x hx ↦ by
      rw [mem_singleton_iff]; by_contra hx0
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · exact Set.disjoint_left.mp (hS_neg.disjoint_dsupport isOpen_Iio) hlt hx
      · exact Set.disjoint_left.mp (hS_pos.disjoint_dsupport isOpen_Ioi) hgt hx)
    (hT.sub ((isPosHomogeneous_heavisideNegReal.smul c₁).add
      (isPosHomogeneous_heavisidePosReal.smul c₂)))
  refine ⟨(c₁, c₂), sub_eq_zero.mp hS0, ?_⟩
  rintro ⟨d₁, d₂⟩ hd
  have heq : d₁ • heavisideNegReal + d₂ • heavisidePosReal =
      c₁ • heavisideNegReal + c₂ • heavisidePosReal := hd.symm.trans (sub_eq_zero.mp hS0)
  obtain ⟨χneg, hχneg_supp, -, hχneg_int⟩ :=
    TestFunction.exists_nonneg_integral_eq_one (Ω := (⊤ : Opens ℝ)) (μ := volume) (n := ⊤)
      (isOpen_Iio (a := (0 : ℝ))) ⟨-1, by norm_num⟩ (subset_univ _)
  obtain ⟨χpos, hχpos_supp, -, hχpos_int⟩ :=
    TestFunction.exists_nonneg_integral_eq_one (Ω := (⊤ : Opens ℝ)) (μ := volume) (n := ⊤)
      (isOpen_Ioi (a := (0 : ℝ))) ⟨1, by norm_num⟩ (subset_univ _)
  have hint_one : ∀ {s : Set ℝ} {χ : 𝓓((⊤ : Opens ℝ), ℝ)},
      tsupport χ ⊆ s → ∫ x, χ x = 1 → ∫ x in s, χ x = 1 := fun hχ h1 ↦
    h1 ▸ setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hχ hm)
  have h1 := congrArg (fun U : 𝓓'((⊤ : Opens ℝ), ℝ) ↦ U χneg) heq
  have h2 := congrArg (fun U : 𝓓'((⊤ : Opens ℝ), ℝ) ↦ U χpos) heq
  simp only [add_apply, smul_apply, smul_eq_mul, heavisidePosReal_apply, heavisideNegReal_apply,
    hdisj_zero hdisj.symm hχneg_supp, hint_one hχneg_supp hχneg_int,
    hdisj_zero hdisj hχpos_supp, hint_one hχpos_supp hχpos_int,
    mul_zero, mul_one, add_zero, zero_add] at h1 h2
  exact Prod.ext h1 h2

/-- Pairing formulation of the 1D degree-zero jump representation. -/
theorem existsUnique_apply_eq_jump_of_isPosHomogeneous_zero_real
    (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (hT : IsPosHomogeneous isOpenCone_top 0 T) :
    ∃! p : ℝ × ℝ, ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      T φ = p.1 * (∫ x in Iio (0 : ℝ), φ x) + p.2 * (∫ x in Ioi (0 : ℝ), φ x) := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_eq_jump_of_isPosHomogeneous_zero_real T hT
  refine ⟨p, fun φ ↦ ?_, fun q hq ↦ huniq q ?_⟩
  · simpa [heavisideNegReal_apply, heavisidePosReal_apply] using
      congrArg (fun U : 𝓓'((⊤ : Opens ℝ), ℝ) ↦ U φ) hp
  · ext φ; simpa [heavisideNegReal_apply, heavisidePosReal_apply] using hq φ

/-- Even specialization on `ℝ`: an even, degree-zero positively homogeneous real distribution on `ℝ`
is integration against a unique constant. -/
theorem existsUnique_eq_ofFun_const_of_isEven_of_isPosHomogeneous_zero_real
    {hsym : Set.MapsTo Neg.neg ((⊤ : Opens ℝ) : Set ℝ) (⊤ : Opens ℝ)}
    (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (heven : IsEven hsym T)
    (hT : IsPosHomogeneous isOpenCone_top 0 T) :
    ∃! c : ℝ, T = ofFun (⊤ : Opens ℝ) (fun _ ↦ c) volume ⊤ := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_eq_jump_of_isPosHomogeneous_zero_real T hT
  have hrefl : reflectCLM hsym T = p.2 • heavisideNegReal + p.1 • heavisidePosReal := by
    rw [hp, map_add, map_smul, map_smul, reflectCLM_heavisideNegReal, reflectCLM_heavisidePosReal,
      add_comm]
  rw [isEven_iff] at heven
  have hp12 : p.1 = p.2 :=
    (congrArg Prod.fst (huniq (p.2, p.1) (heven.symm.trans hrefl))).symm
  have hTc : T = ofFun (⊤ : Opens ℝ) (fun _ ↦ p.1) volume ⊤ := by
    rw [hp, ← hp12, ← smul_add, heavisideNegReal_add_heavisidePosReal, ← ofFun_smul]
    congr 1; ext _; simp
  refine ⟨p.1, hTc, fun c hc ↦ ?_⟩
  have hae := ofFun_injective (locallyIntegrableOn_const c) (locallyIntegrableOn_const p.1)
    (hc.symm.trans hTc)
  rw [Opens.coe_top, Measure.restrict_univ] at hae
  exact hae.exists.choose_spec

end OneDimJump

end Distribution

/-! ### Smooth radial-bump polar representation of degree-zero homogeneous distributions -/

section PolarMachinery

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace SphereTestFunction

/-- Positivity of the radially weighted integral `∫ r in Ioi 0, sphereBump1D r * r ^ k`. -/
theorem integral_sphereBump1D_mul_pow_pos (k : ℕ) :
    0 < ∫ r in Ioi (0 : ℝ), sphereBump1D r * r ^ k := by
  have hsupp : ∀ r ∉ Ioi (0 : ℝ), sphereBump1D r * r ^ k = 0 := fun r hr ↦ by
    have h0 : sphereBump1D r = 0 := sphereBump1D.zero_of_le_dist <| by
      rw [Real.dist_eq, show sphereBump1D.rOut = 1 / 2 by rfl,
        abs_of_nonpos (by linarith [not_lt.mp hr])]
      linarith [not_lt.mp hr]
    simp [h0]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hcont : Continuous fun r : ℝ ↦ sphereBump1D r * r ^ k :=
    sphereBump1D.continuous.mul (continuous_pow k)
  have h1 : sphereBump1D 1 = 1 := sphereBump1D.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, show sphereBump1D.rIn = 1 / 4 by rfl]; norm_num)
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 1) hcont
    (hcont.integrable_of_hasCompactSupport sphereBump1D.hasCompactSupport.mul_right)
    (fun r ↦ ?_) (by simp [h1])
  by_cases hr : 0 < r
  · exact mul_nonneg sphereBump1D.nonneg (pow_nonneg hr.le k)
  · simp [hsupp r hr]

variable [FiniteDimensional ℝ E]

/-- Continuous `ℂ`-linear inclusion `SphereTestFunction E →L[ℂ] 𝓓((⊤ : Opens E), ℂ)` via
`SphereTestFunction.extendCLM`. -/
@[expose] def extendToTestCLM : SphereTestFunction E →L[ℂ] 𝓓((⊤ : Opens E), ℂ) :=
  let K : Compacts E := ⟨Metric.closedBall 0 2, isCompact_closedBall 0 2⟩
  let L : SphereTestFunction E →ₗ[ℂ] 𝓓^{⊤}_{K}(E, ℂ) :=
    { toFun := fun τ ↦ ⟨extendCLM τ, (extendCLM τ).smooth ⊤, fun _ hx ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (ball_subset_closedBall (tsupport_extendCLM_subset τ hm).1)⟩
      map_add' := fun τ₁ τ₂ ↦ ContDiffMapSupportedIn.ext fun x ↦ by
        change extendCLM (τ₁ + τ₂) x = extendCLM τ₁ x + extendCLM τ₂ x; simp
      map_smul' := fun c τ ↦ ContDiffMapSupportedIn.ext fun x ↦ by
        change extendCLM (c • τ) x = c * extendCLM τ x; simp }
  (TestFunction.ofSupportedInCLM ℂ (K := K) (subset_univ _)).comp
    { toLinearMap := L
      cont := by
        refine WithSeminorms.continuous_of_isBounded (withSeminorms_sphereTestSeminorm (E := E))
          (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K) L fun i ↦ ⟨{i}, 1, fun τ ↦ ?_⟩
        rw [Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_one, one_mul]
        refine ((L τ).seminorm_le_iff ℂ (apply_nonneg _ _) i).2 fun _ x _ ↦ ?_
        change ‖iteratedFDeriv ℝ i (extendCLM τ : E → ℂ) x‖ ≤ sphereTestSeminorm i τ
        rw [sphereTestSeminorm_eq_seminorm_extendCLM]
        simpa using (extendCLM τ).le_seminorm ℂ 0 i x }

/-- Pointwise evaluation of `SphereTestFunction.extendToTestCLM`. -/
@[simp, grind =]
theorem extendToTestCLM_apply (τ : SphereTestFunction E) (x : E) :
    extendToTestCLM τ x = extendCLM τ x := rfl

end SphereTestFunction

end PolarMachinery

namespace TestFunction

section SphereRadialAverage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_radius_tsupport_subset_ball {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ψ : 𝓓((⊤ : Opens E), F)) :
    ∃ R : ℝ, 0 < R ∧ tsupport (ψ : E → F) ⊆ Metric.ball (0 : E) R := by
  obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E)
  exact ⟨max R₀ 1 + 1, by positivity, fun x hx ↦ mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp (hR₀ hx)).trans_lt
      (lt_add_of_le_of_pos (le_max_left _ _) one_pos))⟩

private lemma sphereRadialAverage_eq_intervalIntegral (ψ : 𝓓((⊤ : Opens E), ℂ)) {R : ℝ}
    (hR : 0 ≤ R) (hK : tsupport (ψ : E → ℂ) ⊆ Metric.ball (0 : E) R)
    (θ : Metric.sphere (0 : E) 1) :
    (∫ r in Ioi (0 : ℝ), (r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (r • (θ : E))) =
      ∫ r in (0 : ℝ)..R, (r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (r • (θ : E)) := by
  rw [intervalIntegral.integral_of_le hR, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  by_cases hr0 : 0 < r
  · by_cases hrR : r ≤ R
    · simp [hr0, hrR]
    · have hnot : r • (θ : E) ∉ Metric.ball (0 : E) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
          Real.norm_of_nonneg hr0.le]
        exact not_lt.mpr (le_of_not_ge hrR)
      simp [hr0, hrR, image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hK hm)]
  · simp [hr0]

private lemma integrableOn_radialSlice (ψ : 𝓓((⊤ : Opens E), ℂ))
    (θ : Metric.sphere (0 : E) 1) :
    IntegrableOn (fun r : ℝ ↦ (r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (r • (θ : E)))
      (Ioi (0 : ℝ)) := by
  obtain ⟨R, hR, hK⟩ := exists_radius_tsupport_subset_ball ψ
  have hcs : HasCompactSupport fun r : ℝ ↦
      (r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (r • (θ : E)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun r hr ↦ by
      by_contra hnot; apply hr
      have hgt : R ≤ |r| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith [hR])]; linarith
        · exact h2.le.trans (le_abs_self r)
      have hball : r • (θ : E) ∉ Metric.ball (0 : E) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
          Real.norm_eq_abs]
        exact not_lt.mpr hgt
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hball (hK hm)]
  exact ((continuous_pow _).smul
    (ψ.continuous.comp (continuous_id.smul continuous_const))).integrable_of_hasCompactSupport
      hcs |>.integrableOn

private lemma contDiff_radialKernel (ψ : 𝓓((⊤ : Opens E), ℂ)) :
    ContDiff ℝ ∞ (fun p : ℝ × E ↦ (sphereCutoff E p.2 : ℂ) *
      ((p.1 ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (p.1 • radialProj p.2))) := by
  refine contDiff_of_contDiffOn_union_of_isOpen (s := {p : ℝ × E | ‖p.2‖ < 1 / 2})
    (t := Set.univ ×ˢ {ξ : E | 1 / 4 < ‖ξ‖}) ?_ ?_ (Set.eq_univ_of_forall fun p ↦
      (lt_or_ge ‖p.2‖ (1 / 2)).elim Or.inl fun h ↦ Or.inr ⟨trivial, by
        change (1 / 4 : ℝ) < ‖p.2‖; linarith⟩)
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
    (isOpen_univ.prod (isOpen_lt continuous_const continuous_norm))
  · exact (contDiffOn_const (c := (0 : ℂ))).congr fun p hp ↦ by
      rw [sphereCutoff_eq_zero_of_norm_le (le_of_lt hp), Complex.ofReal_zero, zero_mul]
  · have hcut : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ (sphereCutoff E p.2 : ℂ))
        (Set.univ ×ˢ {ξ : E | 1 / 4 < ‖ξ‖}) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_sphereCutoff.comp contDiff_snd)).contDiffOn
    have hpow : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ ((p.1 ^ (Module.finrank ℝ E - 1) : ℝ) : ℂ))
        (Set.univ ×ˢ {ξ : E | 1 / 4 < ‖ξ‖}) :=
      ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.pow _)).of_le (mod_cast le_top)).contDiffOn
    have hproj : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ radialProj p.2)
        (Set.univ ×ˢ {ξ : E | 1 / 4 < ‖ξ‖}) :=
      contDiffOn_radialProj.comp contDiff_snd.contDiffOn fun p hp ↦
        norm_ne_zero_iff.mp (by linarith [show 1 / 4 < ‖p.2‖ from hp.2])
    simpa [Complex.real_smul] using
      hcut.mul (hpow.mul (ψ.contDiff.comp_contDiffOn (contDiff_fst.contDiffOn.smul hproj)))

private lemma iteratedFDeriv_prod_slice {P G H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : P × G → H} (hF : ContDiff ℝ ∞ F) (k : ℕ) (p : P) (x : G) :
    iteratedFDeriv ℝ k (fun y ↦ F (p, y)) x =
      (iteratedFDeriv ℝ k F (p, x)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ P G) := by
  let g : P × G → H := fun z ↦ F ((p, (0 : G)) + z)
  have hg : ContDiff ℝ k g := (hF.comp (contDiff_const.add contDiff_id)).of_le (mod_cast le_top)
  have hcomp : (fun y : G ↦ F (p, y)) = g ∘ ContinuousLinearMap.inr ℝ P G := by ext y; simp [g]
  rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.inr ℝ P G)
    hg x le_rfl]
  congr 1; simp [g, iteratedFDeriv_comp_add_left]

private lemma continuous_iteratedFDeriv_prod_slice {P G H : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {F : P × G → H} (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    Continuous fun q : P × G ↦ iteratedFDeriv ℝ k (fun y ↦ F (q.1, y)) q.2 := by
  let L : (P × G [×k]→L[ℝ] H) →L[ℝ] (G [×k]→L[ℝ] H) :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M.compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inr ℝ P G)
        map_add' := fun _ _ ↦ by ext v; simp
        map_smul' := fun _ _ ↦ by ext v; simp }
      (‖ContinuousLinearMap.inr ℝ P G‖ ^ k) fun M ↦
        (M.norm_compContinuousLinearMap_le _).trans_eq
          (by rw [Finset.prod_const, Finset.card_fin, mul_comm])
  exact (L.continuous.comp (hF.continuous_iteratedFDeriv (mod_cast le_top))).congr
    fun q ↦ (iteratedFDeriv_prod_slice hF k q.1 q.2).symm

variable [FiniteDimensional ℝ E]

private lemma sphereRadialAverage_smooth_and_eq (ψ : 𝓓((⊤ : Opens E), ℂ)) {R : ℝ}
    (hR : 0 < R) (hK : tsupport (ψ : E → ℂ) ⊆ Metric.ball (0 : E) R) :
    ContDiff ℝ ∞ (sphereRadialExtend (sphereCutoff E)
      (fun θ : Metric.sphere (0 : E) 1 ↦
        ∫ r in Ioi (0 : ℝ), (r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (r • (θ : E)))) ∧
    ∀ m : ℕ, ∀ ξ : E,
      iteratedFDeriv ℝ m (sphereRadialExtend (sphereCutoff E)
        (fun θ : Metric.sphere (0 : E) 1 ↦
          ∫ r in Ioi (0 : ℝ), (r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (r • (θ : E)))) ξ =
        ∫ r in (0 : ℝ)..R, iteratedFDeriv ℝ m (fun η : E ↦ (sphereCutoff E η : ℂ) *
          ((r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (r • radialProj η))) ξ := by
  let u : ℝ → E → ℂ := fun r η ↦
    (sphereCutoff E η : ℂ) * ((r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (r • radialProj η))
  have heq : sphereRadialExtend (sphereCutoff E)
      (fun θ : Metric.sphere (0 : E) 1 ↦
        ∫ r in Ioi (0 : ℝ), (r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (r • (θ : E))) =
      fun ξ ↦ ∫ r in (0 : ℝ)..R, u r ξ := by
    ext ξ; by_cases hξ : ξ = 0
    · subst hξ; simp [u, sphereCutoff_eq_zero_of_norm_le (by norm_num : ‖(0 : E)‖ ≤ 1 / 2)]
    · rw [sphereRadialExtend_of_ne _ _ hξ]
      have hsub := sphereRadialAverage_eq_intervalIntegral ψ hR.le hK
        ⟨‖ξ‖⁻¹ • ξ, radialProj_mem_sphere hξ⟩
      change (sphereCutoff E ξ : ℂ) * (∫ r in Ioi (0 : ℝ),
          (r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (r • radialProj ξ)) = _
      rw [show radialProj ξ = (⟨‖ξ‖⁻¹ • ξ, radialProj_mem_sphere hξ⟩ : Metric.sphere (0 : E) 1).val
        from rfl, hsub, ← intervalIntegral.integral_const_mul]; rfl
  rw [heq]
  have hu_joint : ContDiff ℝ ∞ (Function.uncurry u) := contDiff_radialKernel ψ
  have hDcont : ∀ k : ℕ, Continuous fun p : ℝ × E ↦ iteratedFDeriv ℝ k (u p.1) p.2 :=
    fun k ↦ continuous_iteratedFDeriv_prod_slice hu_joint k
  have hbound : ∀ k : ℕ, ∃ B : ℝ, ∀ r ∈ Set.Icc (0 : ℝ) R, ∀ x : E,
      ‖iteratedFDeriv ℝ k (u r) x‖ ≤ B := fun k ↦ by
    obtain ⟨B, hB⟩ :=
      (isCompact_Icc.prod (isCompact_closedBall (0 : E) 2)).exists_bound_of_continuousOn
        (hDcont k).norm.continuousOn
    refine ⟨max B 0, fun r hr x ↦ ?_⟩
    by_cases hx : x ∈ Metric.closedBall (0 : E) 2
    · have h1 := hB (r, x) ⟨hr, hx⟩; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    · have hzero : u r =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem ((isOpen_compl_iff.mpr isClosed_closedBall).mem_nhds hx)
          fun y hy ↦ by
            rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
            simp [u, sphereCutoff_eq_zero_of_le_norm (by linarith : 3 / 2 ≤ ‖y‖)]
      rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact le_max_right _ _
  have hub_all : ∀ N : ℕ, ∃ bound : ℕ → ℝ → ℝ,
      (∀ k ≤ N, IntervalIntegrable (bound k) volume 0 R) ∧ (∀ k ≤ N, ∀ᵐ s ∂volume.restrict (Ι 0 R),
        ∀ x : E, ‖iteratedFDeriv ℝ k (u s) x‖ ≤ bound k s) := fun N ↦ by
    choose B hB using hbound
    refine ⟨fun k _ ↦ B k, fun _ _ ↦ intervalIntegrable_const, fun k _ ↦ ?_⟩
    rw [ae_restrict_iff' measurableSet_uIoc]
    exact Eventually.of_forall fun r hr x ↦ hB k r
      (by rw [Set.uIoc_of_le hR.le] at hr; exact ⟨hr.1.le, hr.2⟩) x
  refine ⟨contDiff_infty.mpr fun N ↦ ?_, fun m ξ ↦ ?_⟩
  · obtain ⟨bound, hb, hub⟩ := hub_all N
    exact TauCeti.contDiff_intervalIntegral (Eventually.of_forall fun s ↦
      (hu_joint.comp (contDiff_const.prodMk contDiff_id)).of_le (mod_cast le_top))
      (fun k _ x ↦ ((hDcont k).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      hb hub
  · obtain ⟨bound, hb, hub⟩ := hub_all m
    exact congrFun (TauCeti.iteratedFDeriv_intervalIntegral (u := u) (Eventually.of_forall fun s ↦
      (hu_joint.comp (contDiff_const.prodMk contDiff_id)).of_le (mod_cast le_top))
      (fun k _ x ↦ ((hDcont k).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      hb hub le_rfl) ξ

private lemma exists_bound_sphereRadialAverage_supportedIn (K : Compacts E) (m : ℕ) :
    ∃ (R : ℝ) (C : ℝ), 0 < R ∧ (K : Set E) ⊆ Metric.ball (0 : E) R ∧ 0 ≤ C ∧
      ∀ (ψ : 𝓓^{⊤}_{K}(E, ℂ)) (r : ℝ), r ∈ Set.Icc (0 : ℝ) R → ∀ ξ : E,
        ‖iteratedFDeriv ℝ m (fun η : E ↦ (sphereCutoff E η : ℂ) *
          ((r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (r • radialProj η))) ξ‖ ≤
          C * ((Finset.Iic m).sup fun j ↦
            ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K j) ψ := by
  obtain ⟨R₀, hR₀⟩ := K.isCompact.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1 + 1
  have hKR : (K : Set E) ⊆ Metric.ball (0 : E) R := fun x hx ↦ mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp (hR₀ hx)).trans_lt (lt_add_of_le_of_pos (le_max_left _ _) one_pos))
  let A : Set E := {ξ : E | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 3 / 2}
  have hA_cpt : IsCompact A := isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (isBounded_iff_forall_norm_le.mpr ⟨3 / 2, fun _ h ↦ h.2⟩)
  have hcut_cd : ContDiff ℝ ∞ (fun η : E ↦ (sphereCutoff E η : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_sphereCutoff
  have hcut_bd : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ ∈ tsupport (sphereCutoff E),
      ‖iteratedFDeriv ℝ j (fun η : E ↦ (sphereCutoff E η : ℂ)) ξ‖ ≤ B := fun j ↦ by
    obtain ⟨B, hB⟩ := hasCompactSupport_sphereCutoff.isCompact.exists_bound_of_continuousOn
      ((hcut_cd.continuous_iteratedFDeriv (mod_cast le_top) :
        Continuous (iteratedFDeriv ℝ j _)).norm.continuousOn)
    refine ⟨max B 0, le_max_right _ _, fun ξ hξ ↦ ?_⟩
    have h1 := hB ξ hξ
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  have hproj_bd : ∀ j : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ ξ ∈ A,
      ‖iteratedFDerivWithin ℝ j (radialProj (E := E)) ({0}ᶜ) ξ‖ ≤ D := fun j ↦ by
    obtain ⟨D, hD⟩ := hA_cpt.exists_bound_of_continuousOn
      (((contDiffOn_radialProj.continuousOn_iteratedFDerivWithin (m := j) (mod_cast le_top)
        isOpen_compl_singleton.uniqueDiffOn).norm).mono fun ξ hξ ↦
          norm_ne_zero_iff.mp (by linarith [hξ.1]))
    refine ⟨max D 0, le_max_right _ _, fun ξ hξ ↦ ?_⟩
    have h1 := hD ξ hξ
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  choose B hB0 hB using hcut_bd
  choose Dj _ hDj using hproj_bd
  let D' : ℝ := (insert 1 ((Finset.Icc 1 m).image Dj)).max' (Finset.insert_nonempty _ _)
  have hD'1 : 1 ≤ D' := Finset.le_max' _ 1 (Finset.mem_insert_self _ _)
  let Rpow : ℝ := max 1 R
  let C : ℝ := ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * B j * (R ^ (Module.finrank ℝ E - 1) *
    (((m - j).factorial : ℝ) * Rpow ^ (m - j) * D' ^ (m - j)))
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ by have := hB0 j; positivity
  refine ⟨R, C, by positivity, hKR, hC0, fun ψ r hr ξ ↦ ?_⟩
  by_cases hξ : ξ ∈ tsupport (sphereCutoff E)
  · have hξA : ξ ∈ A := tsupport_sphereCutoff_subset_annulus hξ
    have hξ0 : ξ ∈ ({0}ᶜ : Set E) := (tsupport_sphereCutoff_subset hξ).2
    let g : E → ℂ := fun y ↦ ψ (r • y)
    let f : E → ℂ := fun y ↦ (r ^ (Module.finrank ℝ E - 1) : ℝ) • g y
    have hg_cd : ContDiff ℝ ∞ g := ψ.contDiff.comp (contDiff_const_smul r)
    have hf : ContDiff ℝ ∞ f := (hg_cd.const_smul (r ^ (Module.finrank ℝ E - 1))).of_le
      (mod_cast le_top)
    rw [show (fun η : E ↦ (sphereCutoff E η : ℂ) *
        ((r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (r • radialProj η))) =
        fun η ↦ (sphereCutoff E η : ℂ) * (f ∘ radialProj) η from rfl,
      ← iteratedFDerivWithin_of_isOpen m isOpen_compl_singleton hξ0]
    refine (norm_iteratedFDerivWithin_mul_le hcut_cd.contDiffOn
      (hf.contDiffOn.comp contDiffOn_radialProj (mapsTo_univ _ _))
      isOpen_compl_singleton.uniqueDiffOn hξ0 (mod_cast le_top)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let Msup := ((Finset.Iic m).sup fun i ↦ ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K i) ψ
    have h1 : ‖iteratedFDerivWithin ℝ j (fun η : E ↦ (sphereCutoff E η : ℂ)) ({0}ᶜ) ξ‖ ≤ B j := by
      rw [iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton hξ0]; exact hB j ξ hξ
    have h2 : ‖iteratedFDerivWithin ℝ (m - j) (f ∘ radialProj) ({0}ᶜ) ξ‖ ≤
        ((m - j).factorial : ℝ) * (R ^ (Module.finrank ℝ E - 1) * Rpow ^ (m - j) * Msup) *
          D' ^ (m - j) := by
      refine norm_iteratedFDerivWithin_comp_le hf.contDiffOn contDiffOn_radialProj
        (by simp) uniqueDiffOn_univ isOpen_compl_singleton.uniqueDiffOn (mapsTo_univ _ _) hξ0
        (fun i hi ↦ ?_) fun i hi1 him ↦ ((hDj i ξ hξA).trans (Finset.le_max' _ (Dj i)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Dj
            (Finset.mem_Icc.mpr ⟨hi1, him.trans (Nat.sub_le m j)⟩))))).trans
              (le_self_pow₀ hD'1 (Nat.ne_of_gt hi1))
      rw [iteratedFDerivWithin_univ]
      change ‖iteratedFDeriv ℝ i (fun y ↦ (r ^ (Module.finrank ℝ E - 1) : ℝ) • g y)
        (radialProj ξ)‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' (hg_cd.contDiffAt.of_le (mod_cast le_top)), norm_smul,
        TauCeti.norm_iteratedFDeriv_comp_const_smul (ψ : E → ℂ) r (radialProj ξ) i,
        Real.norm_of_nonneg (pow_nonneg hr.1 _), Real.norm_of_nonneg hr.1]
      have hψ_le : ‖iteratedFDeriv ℝ i (ψ : E → ℂ) (r • radialProj ξ)‖ ≤ Msup :=
        (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
          (Seminorm.le_finset_sup_apply (Finset.mem_Iic.2 (hi.trans (Nat.sub_le m j))))
      have hr_le : r ^ i ≤ Rpow ^ (m - j) :=
        (pow_le_pow_left₀ hr.1 (hr.2.trans (le_max_right _ _)) i).trans
          (pow_le_pow_right₀ (le_max_left _ _) hi)
      have h0 : 0 ≤ r ^ (Module.finrank ℝ E - 1) := pow_nonneg hr.1 _
      have hM : 0 ≤ Msup := apply_nonneg _ _
      refine (mul_le_mul_of_nonneg_left (mul_le_mul hr_le hψ_le (norm_nonneg _)
        (by positivity)) h0).trans ?_
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1 hr.2 _)
        (by positivity)).trans_eq (by ring)
    have hB_nn : 0 ≤ (m.choose j : ℝ) * B j := mul_nonneg (Nat.cast_nonneg _) (hB0 j)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
      hB_nn).trans_eq (by ring)
  · have hzero : (fun η : E ↦ (sphereCutoff E η : ℂ) *
        ((r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (r • radialProj η))) =ᶠ[𝓝 ξ] 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hξ) fun y hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport (f := sphereCutoff E) hy]
    rw [(hzero.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg hC0 (apply_nonneg _ _)

omit [FiniteDimensional ℝ E] in
private lemma sphereRadialAverageFun_add_apply (ψ₁ ψ₂ : 𝓓((⊤ : Opens E), ℂ))
    (θ : Metric.sphere (0 : E) 1) :
    (∫ r in Ioi (0 : ℝ), (r ^ (Module.finrank ℝ E - 1) : ℝ) • (ψ₁ + ψ₂) (r • (θ : E))) =
      (∫ r in Ioi (0 : ℝ), (r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ₁ (r • (θ : E))) +
      (∫ r in Ioi (0 : ℝ), (r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ₂ (r • (θ : E))) := by
  simpa [smul_add] using integral_add (integrableOn_radialSlice ψ₁ θ)
    (integrableOn_radialSlice ψ₂ θ)

omit [FiniteDimensional ℝ E] in
private lemma sphereRadialAverageFun_smul_apply (c : ℂ) (ψ : 𝓓((⊤ : Opens E), ℂ))
    (θ : Metric.sphere (0 : E) 1) :
    (∫ r in Ioi (0 : ℝ), (r ^ (Module.finrank ℝ E - 1) : ℝ) • (c • ψ) (r • (θ : E))) =
      c * ∫ r in Ioi (0 : ℝ), (r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (r • (θ : E)) := by
  simp_rw [smul_apply, smul_eq_mul, Complex.real_smul, ← mul_assoc, mul_comm _ c, mul_assoc]
  exact integral_const_mul c _

/-- Continuous `ℂ`-linear spherical radial-average map
`𝓓((⊤ : Opens E), ℂ) →L[ℂ] SphereTestFunction E`, sending `ψ` to
`θ ↦ ∫ r in Ioi 0, r ^ (finrank ℝ E - 1) • ψ (r • θ)`. -/
def sphereRadialAverageComplexCLM : 𝓓((⊤ : Opens E), ℂ) →L[ℂ] SphereTestFunction E :=
  TestFunction.mkCLM ℂ
    (fun ψ ↦ ⟨fun θ ↦ ∫ r in Ioi (0 : ℝ), (r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (r • (θ : E)),
      by obtain ⟨_, hR, hsub⟩ := exists_radius_tsupport_subset_ball ψ
         exact (sphereRadialAverage_smooth_and_eq ψ hR hsub).1⟩)
    (fun ψ₁ ψ₂ ↦ by ext θ; exact sphereRadialAverageFun_add_apply ψ₁ ψ₂ θ)
    (fun c ψ ↦ by ext θ; exact sphereRadialAverageFun_smul_apply c ψ θ)
    (fun K hK ↦ by
      let P : 𝓓^{⊤}_{K}(E, ℂ) →ₗ[ℂ] SphereTestFunction E :=
        { toFun := fun ψ ↦
            ⟨fun θ ↦ ∫ r in Ioi (0 : ℝ),
                (r ^ (Module.finrank ℝ E - 1) : ℝ) • (ofSupportedIn hK ψ) (r • (θ : E)),
              by obtain ⟨_, hR, hsub⟩ := exists_radius_tsupport_subset_ball (ofSupportedIn hK ψ)
                 exact (sphereRadialAverage_smooth_and_eq (ofSupportedIn hK ψ) hR hsub).1⟩
          map_add' := fun ψ₁ ψ₂ ↦ by
            ext θ
            exact sphereRadialAverageFun_add_apply (ofSupportedIn hK ψ₁) (ofSupportedIn hK ψ₂) θ
          map_smul' := fun c ψ ↦ by
            ext θ; exact sphereRadialAverageFun_smul_apply c (ofSupportedIn hK ψ) θ }
      change Continuous P
      refine WithSeminorms.continuous_of_isBounded
        (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K)
        (SphereTestFunction.withSeminorms_sphereTestSeminorm (E := E)) P (.of_real fun m ↦ ?_)
      obtain ⟨R, C, hR, hKR, hC0, hbd⟩ := exists_bound_sphereRadialAverage_supportedIn K m
      refine ⟨Finset.Iic m, R * C, fun ψ ↦ ?_⟩
      rw [SphereTestFunction.sphereTestSeminorm_apply]
      refine ciSup_le fun ξ ↦ ?_
      by_cases hξ : ξ ∈ Metric.ball (0 : E) 2
      · rw [ciSup_pos hξ]
        have heq := (sphereRadialAverage_smooth_and_eq (ofSupportedIn hK ψ) hR
          ((ContDiffMapSupportedIn.tsupport_subset ψ).trans hKR)).2 m ξ
        change ‖iteratedFDeriv ℝ m (sphereRadialExtend (sphereCutoff E) fun θ ↦
            ∫ r in Ioi (0 : ℝ),
              (r ^ (Module.finrank ℝ E - 1) : ℝ) • (ofSupportedIn hK ψ) (r • (θ : E))) ξ‖ ≤ _
        rw [heq]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R)
          (C := C * ((Finset.Iic m).sup fun j ↦
            ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K j) ψ) fun r hr ↦ ?_).trans
            (by rw [sub_zero, abs_of_pos hR]; exact le_of_eq (by ring))
        rw [Set.uIoc_of_le hR.le] at hr; exact hbd ψ r ⟨hr.1.le, hr.2⟩ ξ
      · rw [ciSup_neg hξ, Real.sSup_empty]
        exact mul_nonneg (mul_nonneg hR.le hC0) (apply_nonneg _ _))

/-- Evaluation of `TestFunction.sphereRadialAverageComplexCLM`. -/
@[simp, grind =]
theorem sphereRadialAverageComplexCLM_apply (ψ : 𝓓((⊤ : Opens E), ℂ))
    (θ : Metric.sphere (0 : E) 1) :
    sphereRadialAverageComplexCLM ψ θ =
      ∫ r in Ioi (0 : ℝ), (r ^ (Module.finrank ℝ E - 1) : ℝ) • ψ (r • (θ : E)) := by
  simp [sphereRadialAverageComplexCLM]; rfl

/-- Continuous `ℝ`-linear spherical radial-average map
`𝓓((⊤ : Opens E), ℝ) →L[ℝ] SphereTestFunction E`, sending `φ` to
`θ ↦ ∫ r in Ioi 0, r ^ (finrank ℝ E - 1) * φ (r • θ)`. -/
@[expose] def sphereRadialAverage : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] SphereTestFunction E :=
  (sphereRadialAverageComplexCLM.restrictScalars ℝ).comp
    (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM)

/-- Definitional unfolding of `TestFunction.sphereRadialAverage`. -/
theorem sphereRadialAverage_def :
    (sphereRadialAverage : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] SphereTestFunction E) =
      (sphereRadialAverageComplexCLM.restrictScalars ℝ).comp
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM) := rfl

/-- Evaluation of `TestFunction.sphereRadialAverage` as the complexified radial integral. -/
@[simp, grind =]
theorem sphereRadialAverage_apply (φ : 𝓓((⊤ : Opens E), ℝ)) (θ : Metric.sphere (0 : E) 1) :
    sphereRadialAverage φ θ =
      ((∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * φ (r • (θ : E)) : ℝ) : ℂ) := by
  rw [sphereRadialAverage_def, ContinuousLinearMap.comp_apply]
  change sphereRadialAverageComplexCLM
      (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) θ = _
  rw [sphereRadialAverageComplexCLM_apply]
  have hof : (fun r : ℝ ↦ (r ^ (Module.finrank ℝ E - 1) : ℝ) •
      (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) (r • (θ : E))) =
      fun r : ℝ ↦ ((r ^ (Module.finrank ℝ E - 1) * φ (r • (θ : E)) : ℝ) : ℂ) := by
    ext r; simp [Complex.real_smul]
  rw [hof]; exact integral_ofReal (𝕜 := ℂ)

/-- Scaling law for `TestFunction.sphereRadialAverage` under positive dilations when `E` is
nontrivial:
`sphereRadialAverage (dilateCLM hr hΩ φ) = (r ^ finrank ℝ E) • sphereRadialAverage φ`. -/
theorem sphereRadialAverage_dilateCLM [Nontrivial E] {r : ℝ} (hr : 0 < r)
    (hΩ : Set.MapsTo (fun x : E ↦ r • x) ((⊤ : Opens E) : Set E) (⊤ : Opens E))
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    sphereRadialAverage (dilateCLM hr.ne' hΩ φ) =
      (r ^ Module.finrank ℝ E) • sphereRadialAverage φ := by
  ext θ
  rw [sphereRadialAverage_apply, FunLike.coe_smul, Pi.smul_apply, sphereRadialAverage_apply,
    Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  simp_rw [dilateCLM_apply, smul_smul]
  let g : ℝ → ℝ := fun u ↦ u ^ (Module.finrank ℝ E - 1) * φ (u • (θ : E))
  have heq : (fun t : ℝ ↦ t ^ (Module.finrank ℝ E - 1) * φ ((r⁻¹ * t) • (θ : E))) =
      fun t : ℝ ↦ r ^ (Module.finrank ℝ E - 1) * g (r⁻¹ * t) := funext fun t ↦ by
    simp only [g, mul_pow, inv_pow]; field_simp [pow_ne_zero (Module.finrank ℝ E - 1) hr.ne']
  rw [heq, integral_const_mul]
  have hint := congrArg (r ^ Module.finrank ℝ E * ·)
    (integral_comp_mul_left_Ioi' g 0 (inv_pos.2 hr))
  simp only [mul_zero, smul_eq_mul] at hint
  have hpow : r ^ Module.finrank ℝ E * r⁻¹ = r ^ (Module.finrank ℝ E - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Module.finrank_pos (R := ℝ) (M := E)), pow_succ]
    rw [mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
  rwa [← mul_assoc, hpow] at hint

end SphereRadialAverage

end TestFunction

end
