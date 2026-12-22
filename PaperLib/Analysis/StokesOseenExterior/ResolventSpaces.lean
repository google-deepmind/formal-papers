module

public import PaperLib.Analysis.StokesOseenExterior.BoundaryHierarchy
public import PaperLib.Analysis.StokesOseenExterior.LatticeAmplification
public import PaperLib.Analysis.StokesOseenExterior.SpatialOperators

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Spatial Oseen Resolvent Spaces, Zero Dirichlet Trace, and Distributional Resolvent PDEs

This module formalizes zero Dirichlet boundary trace, exterior rotating Oseen velocity and
pressure resolvent spaces, distributional rotating Oseen and Dirichlet Stokes resolvent PDEs,
local truncated-domain drift and frequency estimates, negative-Sobolev duality bounds, zero-trace
divergence-flux vanishing, and Hermitian Hölder/Young energy helpers on open domains
$\Omega \subseteq \mathbb{R}^3$.

## Main declarations

* `TauCeti.PDE.HasZeroDirichletTraceOn`, `TauCeti.PDE.MemResolventVelSpace`,
  `TauCeti.PDE.resolventVelNorm`, `TauCeti.PDE.MemResolventPresSpace`,
  `TauCeti.PDE.resolventPresNorm`: zero Dirichlet trace and exterior resolvent spaces with full API.
* `TauCeti.PDE.IsDistributionalOseenResolventOn`, `TauCeti.PDE.IsDirichletStokesResolventOn`,
  `TauCeti.PDE.isDistributionalOseenResolventOn_of_smooth_solenoidal`: distributional rotating
  Oseen and Dirichlet Stokes resolvent PDEs with monotonicity, linearity, and smooth solutions.
* `TauCeti.PDE.re_dot_crossE1Vec3C_self`, `TauCeti.PDE.re_dot_imag_resolvent_self`,
  `TauCeti.PDE.lpNorm_rotationalDriftVal_truncatedDomain_le`,
  `TauCeti.PDE.abs_mul_lpNorm_truncatedDomain_le`: skew-symmetry and local $L^q(\Omega_R)$ bounds.
* `TauCeti.PDE.bddAbove_negSobolevSet_of_memLp`, `TauCeti.PDE.negSobolevNormOn_le_lpNorm`,
  `TauCeti.PDE.exists_negSobolevNormOn_pos`: dual $W^{-1,q}$ boundedness and strict positivity.
* `TauCeti.PDE.divOfGrad_ae_eq_zero_of_weak_div_zero`,
  `TauCeti.PDE.setIntegral_sum_mul_partialDeriv_eq_zero_of_hasZeroDirichletTraceOn`,
  `TauCeti.PDE.setIntegral_sum_mul_partialDeriv_eq_zero_of_trace_and_weak_div`: zero-trace
  divergence-flux vanishing on truncated domains.
* `TauCeti.PDE.norm_sum_mul_vec3_le`, `TauCeti.PDE.norm_sum_mul_conj_vec3_le`,
  `TauCeti.PDE.abs_integral_re_dot_conj_le`, `TauCeti.PDE.young_oseen_proj_bound`: Hermitian
  Hölder and Young energy closure helpers.
* Positive and negative non-degeneracy witnesses (`exists_not_ae_zero_*`,
  `not_hasZeroDirichletTraceOn_const_nonzero_ball`, `not_memResolventVelSpace_const_e1`,
  `not_memResolventPresSpace_const_one`,
  `not_isDistributionalOseenResolventOn_zero_nonzero_forcing`,
  `not_isDirichletStokesResolventOn_zero_nonzero_forcing`).
-/

@[expose] public section

namespace TauCeti.PDE

/-! ### Zero Dirichlet Trace and Exterior Resolvent Function Spaces -/

section ResolventFunctionSpaces

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Topology

private lemma isSmoothCompactSupportedOn_zero (Ω : Set Euclid3) :
    IsSmoothCompactSupportedOn Ω (fun _ : Euclid3 ↦ (0 : ℝ)) :=
  ⟨HasCompactSupport.zero, contDiff_const, by simp⟩

private lemma isSmoothCompactVec3TestOn_zero (Ω : Set Euclid3) : IsSmoothCompactVec3TestOn Ω 0 :=
  fun _ ↦ ⟨isSmoothCompactSupportedOn_zero Ω, isSmoothCompactSupportedOn_zero Ω⟩

/-- Zero Dirichlet boundary trace $v|_{\partial\Omega} = 0$ in
$W^{1,q}_{\mathrm{loc}}(\overline{\Omega})$: for every $R > 0$ and every smooth cutoff
$\psi \in C_c^\infty(B(0, R))$, $\psi \cdot v$ lies in the $W^{1,q}(\Omega_R)$-closure of
$C_c^\infty(\Omega_R; \mathbb{C}^3)$, where $\Omega_R = \Omega \cap B(0, R)$. -/
def HasZeroDirichletTraceOn (Ω : Set Euclid3) (q : ℝ)
    (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) : Prop :=
  ∀ R : ℝ, 0 < R →
    MemLp v (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ∧
    MemLp Dv (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ∧
    ∀ ψ : Euclid3 → ℝ, IsSmoothCompactSupportedOn (ball 0 R) ψ →
      ∃ Φseq : ℕ → Euclid3 → Vec3C,
        (∀ n : ℕ, IsSmoothCompactVec3TestOn (truncatedDomain Ω R) (Φseq n)) ∧
        Tendsto (fun n : ℕ ↦ sobolevW1qNormOn q (truncatedDomain Ω R)
          (fun x ↦ (ψ x : ℂ) • v x - Φseq n x)
          (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
            v x p.1 * (partialDerivReal p.2 ψ x : ℂ) +
              (ψ x : ℂ) * Dv x p - classicalGradVec3C (Φseq n) x p))) atTop (𝓝 0)

/-- Characterization of `HasZeroDirichletTraceOn`. -/
@[simp, grind =]
lemma hasZeroDirichletTraceOn_iff {Ω : Set Euclid3} {q : ℝ}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} :
    HasZeroDirichletTraceOn Ω q v Dv ↔
      ∀ R : ℝ, 0 < R →
        MemLp v (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ∧
        MemLp Dv (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ∧
        ∀ ψ : Euclid3 → ℝ, IsSmoothCompactSupportedOn (ball 0 R) ψ →
          ∃ Φseq : ℕ → Euclid3 → Vec3C,
            (∀ n : ℕ, IsSmoothCompactVec3TestOn (truncatedDomain Ω R) (Φseq n)) ∧
            Tendsto (fun n : ℕ ↦ sobolevW1qNormOn q (truncatedDomain Ω R)
              (fun x ↦ (ψ x : ℂ) • v x - Φseq n x)
              (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
                v x p.1 * (partialDerivReal p.2 ψ x : ℂ) +
                  (ψ x : ℂ) * Dv x p - classicalGradVec3C (Φseq n) x p))) atTop (𝓝 0) := Iff.rfl

/-- The zero pair $(0, 0)$ satisfies `HasZeroDirichletTraceOn` on every $\Omega$ and $q$. -/
theorem hasZeroDirichletTraceOn_zero (Ω : Set Euclid3) (q : ℝ) :
    HasZeroDirichletTraceOn Ω q 0 0 := fun R _ ↦
  ⟨MemLp.zero, MemLp.zero, fun _ _ ↦ ⟨fun _ ↦ 0, fun _ ↦ isSmoothCompactVec3TestOn_zero _,
    tendsto_const_nhds.congr fun _ ↦ Eq.symm (by
      convert sobolevW1qNormOn_zero q (truncatedDomain Ω R) using 2 <;>
        [ext x j; ext x p] <;> simp)⟩⟩

/-- Invariance of `HasZeroDirichletTraceOn` under almost-everywhere equality on $\Omega$. -/
theorem HasZeroDirichletTraceOn.congr_ae {Ω : Set Euclid3} {q : ℝ}
    {v₁ v₂ : Euclid3 → Vec3C} {Dv₁ Dv₂ : Euclid3 → Mat3C}
    (h : HasZeroDirichletTraceOn Ω q v₁ Dv₁)
    (hv : v₁ =ᵐ[volume.restrict Ω] v₂) (hDv : Dv₁ =ᵐ[volume.restrict Ω] Dv₂) :
    HasZeroDirichletTraceOn Ω q v₂ Dv₂ := by
  intro R hR
  obtain ⟨hv_mem, hDv_mem, happrox⟩ := h R hR
  have hvR := ae_restrict_of_ae_restrict_of_subset (truncatedDomain_subset Ω R) hv
  have hDvR := ae_restrict_of_ae_restrict_of_subset (truncatedDomain_subset Ω R) hDv
  refine ⟨hv_mem.ae_eq hvR, hDv_mem.ae_eq hDvR, fun ψ hψ ↦ ?_⟩
  obtain ⟨Φseq, hΦ, htend⟩ := happrox ψ hψ
  refine ⟨Φseq, hΦ, htend.congr fun n ↦ ?_⟩
  have h1 : (fun x ↦ (ψ x : ℂ) • v₁ x - Φseq n x) =ᵐ[volume.restrict (truncatedDomain Ω R)]
      fun x ↦ (ψ x : ℂ) • v₂ x - Φseq n x := hvR.mono fun _ hx ↦ by simp [hx]
  have h2 : (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
      v₁ x p.1 * (partialDerivReal p.2 ψ x : ℂ) +
        (ψ x : ℂ) * Dv₁ x p - classicalGradVec3C (Φseq n) x p))
      =ᵐ[volume.restrict (truncatedDomain Ω R)]
      fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
        v₂ x p.1 * (partialDerivReal p.2 ψ x : ℂ) +
          (ψ x : ℂ) * Dv₂ x p - classicalGradVec3C (Φseq n) x p) := by
    filter_upwards [hvR, hDvR] with _ hxv hxDv; simp [hxv, hxDv]
  rw [sobolevW1qNormOn_def, sobolevW1qNormOn_def, lpNorm, lpNorm, lpNorm, lpNorm,
    eLpNorm_congr_ae h1, eLpNorm_congr_ae h2]

/-- Every smooth compactly supported test field $v \in C_c^\infty(\Omega; \mathbb{C}^3)$ satisfies
`HasZeroDirichletTraceOn` with its classical gradient for every exponent $q \in \mathbb{R}$. -/
theorem hasZeroDirichletTraceOn_of_isSmoothCompactVec3TestOn {Ω : Set Euclid3} (q : ℝ)
    {v : Euclid3 → Vec3C} (hv : IsSmoothCompactVec3TestOn Ω v) :
    HasZeroDirichletTraceOn Ω q v (classicalGradVec3C v) := by
  intro R _
  obtain ⟨hm_v, hm_dv, _⟩ :=
    memLp_of_isSmoothCompactVec3TestOn_lp hv (ENNReal.ofReal q) (U := truncatedDomain Ω R)
  refine ⟨hm_v, hm_dv, fun ψ hψ ↦ ⟨fun _ x ↦ (ψ x : ℂ) • v x, fun _ j ↦ ?_, ?_⟩⟩
  · rw [isSmoothCompactComplexTestOn_iff,
      show (fun x ↦ (((ψ x : ℂ) • v x) j).re) = fun x ↦ ψ x * (v x j).re by ext; simp,
      show (fun x ↦ (((ψ x : ℂ) • v x) j).im) = fun x ↦ ψ x * (v x j).im by ext; simp]
    refine ⟨⟨hψ.1.mul_right, hψ.2.1.mul (hv j).1.2.1, ?_⟩,
      ⟨hψ.1.mul_right, hψ.2.1.mul (hv j).2.2.1, ?_⟩⟩ <;> rw [truncatedDomain_def]
    · exact subset_inter (tsupport_mul_subset_right.trans (hv j).1.2.2)
        (tsupport_mul_subset_left.trans hψ.2.2)
    · exact subset_inter (tsupport_mul_subset_right.trans (hv j).2.2.2)
        (tsupport_mul_subset_left.trans hψ.2.2)
  · have hprod_grad (x : Euclid3) :
        WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
          v x p.1 * (partialDerivReal p.2 ψ x : ℂ) + (ψ x : ℂ) * classicalGradVec3C v x p -
            classicalGradVec3C (fun y ↦ (ψ y : ℂ) • v y) x p) = 0 := by
      ext ⟨j, k⟩
      have hd (g : Euclid3 → ℝ) (hg : ContDiff ℝ ∞ g) :
          partialDerivReal k (fun y ↦ ψ y * g y) x =
            g x * partialDerivReal k ψ x + ψ x * partialDerivReal k g x := by
        rw [partialDerivReal_apply, partialDerivReal_apply, partialDerivReal_apply,
          fderiv_fun_mul (hψ.2.1.differentiable (by simp) x) (hg.differentiable (by simp) x)]
        simp; ring
      simp only [PiLp.zero_apply, classicalGradVec3C_apply,
        show (fun y ↦ (((ψ y : ℂ) • v y) j).re) = fun y ↦ ψ y * (v y j).re by ext; simp,
        show (fun y ↦ (((ψ y : ℂ) • v y) j).im) = fun y ↦ ψ y * (v y j).im by ext; simp,
        hd _ (hv j).1.2.1, hd _ (hv j).2.2.1]
      rw [← Complex.re_add_im (v x j)]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
      push_cast; ring
    refine tendsto_const_nhds.congr fun _ ↦ Eq.symm ?_
    convert sobolevW1qNormOn_zero q (truncatedDomain Ω R) using 2
    · ext x j; simp
    · exact funext hprod_grad

/-- Homogeneous rotating Oseen resolvent velocity space $\mathrm{X}^q_{\lambda,\omega,s}(\Omega)$
for $q \in (1, 2)$, $\lambda, \omega > 0$, and $s \in \mathbb{R}$, encoding weak second-order
spatial derivatives, zero Dirichlet trace on $\partial\Omega$, and anisotropic global integrability
of $\mathrm{dist}(s, \omega\mathbb{Z}) v$, $i s v + \omega \mathrm{T}^{\mathrm{rot}} v$,
$\nabla^2 v$, $\lambda \partial_1 v$, $\nabla v$, and $v$. -/
def MemResolventVelSpace (Ω : Set Euclid3) (q lam om s : ℝ)
    (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) (D2v : Euclid3 → Hess3C) : Prop :=
  HasWeakSpatialHessVec Ω v Dv D2v ∧ HasZeroDirichletTraceOn Ω q v Dv ∧
    MemLp (fun x ↦ (latticeDist om s : ℂ) • v x) (ENNReal.ofReal q) (volume.restrict Ω) ∧
    MemLp (fun x ↦ (Complex.I * (s : ℂ)) • v x + (om : ℂ) • rotationalDriftVal x (v x) (Dv x))
      (ENNReal.ofReal q) (volume.restrict Ω) ∧
    MemLp D2v (ENNReal.ofReal q) (volume.restrict Ω) ∧
    MemLp (fun x ↦ (lam : ℂ) • gradCol (Dv x) 0) (ENNReal.ofReal q) (volume.restrict Ω) ∧
    MemLp Dv (ENNReal.ofReal (4 * q / (4 - q))) (volume.restrict Ω) ∧
    MemLp v (ENNReal.ofReal (2 * q / (2 - q))) (volume.restrict Ω)

/-- Characterization of `MemResolventVelSpace`. -/
@[simp, grind =]
lemma memResolventVelSpace_iff {Ω : Set Euclid3} {q lam om s : ℝ}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C} :
    MemResolventVelSpace Ω q lam om s v Dv D2v ↔
      HasWeakSpatialHessVec Ω v Dv D2v ∧ HasZeroDirichletTraceOn Ω q v Dv ∧
        MemLp (fun x ↦ (latticeDist om s : ℂ) • v x) (ENNReal.ofReal q) (volume.restrict Ω) ∧
        MemLp (fun x ↦ (Complex.I * (s : ℂ)) • v x +
            (om : ℂ) • rotationalDriftVal x (v x) (Dv x))
          (ENNReal.ofReal q) (volume.restrict Ω) ∧
        MemLp D2v (ENNReal.ofReal q) (volume.restrict Ω) ∧
        MemLp (fun x ↦ (lam : ℂ) • gradCol (Dv x) 0) (ENNReal.ofReal q) (volume.restrict Ω) ∧
        MemLp Dv (ENNReal.ofReal (4 * q / (4 - q))) (volume.restrict Ω) ∧
        MemLp v (ENNReal.ofReal (2 * q / (2 - q))) (volume.restrict Ω) := Iff.rfl

/-- Every element of `MemResolventVelSpace` has weak spatial gradient and Hessian on $\Omega$. -/
theorem MemResolventVelSpace.hasWeakSpatialHessVec {Ω : Set Euclid3} {q lam om s : ℝ}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    (h : MemResolventVelSpace Ω q lam om s v Dv D2v) : HasWeakSpatialHessVec Ω v Dv D2v := h.1

/-- Every element of `MemResolventVelSpace` satisfies zero Dirichlet trace on $\partial\Omega$. -/
theorem MemResolventVelSpace.hasZeroDirichletTraceOn {Ω : Set Euclid3} {q lam om s : ℝ}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    (h : MemResolventVelSpace Ω q lam om s v Dv D2v) : HasZeroDirichletTraceOn Ω q v Dv := h.2.1

/-- The zero triple $(0, 0, 0)$ belongs to `MemResolventVelSpace` for all parameters. -/
theorem memResolventVelSpace_zero (Ω : Set Euclid3) (q lam om s : ℝ) :
    MemResolventVelSpace Ω q lam om s 0 0 0 :=
  ⟨hasWeakSpatialHessVec_zero Ω, hasZeroDirichletTraceOn_zero Ω q,
    by simp, by simp, MemLp.zero, by simp, MemLp.zero, MemLp.zero⟩

private lemma continuous_of_isSmoothCompactVec3TestOn {Ω : Set Euclid3} {v : Euclid3 → Vec3C}
    (hv : IsSmoothCompactVec3TestOn Ω v) :
    Continuous v ∧ Continuous (classicalGradVec3C v) ∧ Continuous (classicalHessVec3C v) := by
  have hc {a b : Euclid3 → ℝ} (ha : Continuous a) (hb : Continuous b) :
      Continuous (fun x ↦ (a x : ℂ) + Complex.I * (b x : ℂ)) :=
    (Complex.continuous_ofReal.comp ha).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hb))
  refine ⟨?_, (PiLp.continuous_toLp 2 _).comp (continuous_pi fun jk ↦
      hc ((hv jk.1).1.partialDerivReal jk.2).2.1.continuous
        ((hv jk.1).2.partialDerivReal jk.2).2.1.continuous),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun jkl ↦
      hc ((hv jkl.1).1.multiIndexPartialDeriv
          (unitMultiIndex jkl.2.1 + unitMultiIndex jkl.2.2)).2.1.continuous
        ((hv jkl.1).2.multiIndexPartialDeriv
          (unitMultiIndex jkl.2.1 + unitMultiIndex jkl.2.2)).2.1.continuous)⟩
  rw [show v = fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
      ((v x j).re : ℂ) + Complex.I * ((v x j).im : ℂ) by ext x j; apply Complex.ext <;> simp]
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ hc (hv j).1.2.1.continuous (hv j).2.2.1.continuous)

private lemma continuous_hasCompactSupport_rotationalDrift {Ω : Set Euclid3} {v : Euclid3 → Vec3C}
    (hv : IsSmoothCompactVec3TestOn Ω v) :
    Continuous (fun x ↦ rotationalDriftVal x (v x) (classicalGradVec3C v x)) ∧
      HasCompactSupport (fun x ↦ rotationalDriftVal x (v x) (classicalGradVec3C v x)) := by
  obtain ⟨hv_cont, hdv_cont, _⟩ := continuous_of_isSmoothCompactVec3TestOn hv
  refine ⟨continuous_rotationalDriftVal.comp (continuous_id.prodMk (hv_cont.prodMk hdv_cont)),
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun j : Fin 3 ↦ (hv j).1.1.isCompact.union (hv j).2.1.isCompact)
      fun x hx ↦ ?_⟩
  rw [Function.mem_support] at hx; by_contra hnot; apply hx
  have hv0 : v x = 0 := by
    ext j; exact Complex.ext
      (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (v y j).re) fun hm ↦
        hnot (mem_iUnion.mpr ⟨j, Or.inl hm⟩))
      (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (v y j).im) fun hm ↦
        hnot (mem_iUnion.mpr ⟨j, Or.inr hm⟩))
  have hdv0 : classicalGradVec3C v x = 0 := by
    ext ⟨j, k⟩
    simp only [classicalGradVec3C_apply, PiLp.zero_apply,
      image_eq_zero_of_notMem_tsupport (f := partialDerivReal k (fun y ↦ (v y j).re)) fun hm ↦
        hnot (mem_iUnion.mpr ⟨j, Or.inl (tsupport_partialDerivReal_subset _ _ hm)⟩),
      image_eq_zero_of_notMem_tsupport (f := partialDerivReal k (fun y ↦ (v y j).im)) fun hm ↦
        hnot (mem_iUnion.mpr ⟨j, Or.inr (tsupport_partialDerivReal_subset _ _ hm)⟩),
      Complex.ofReal_zero, mul_zero, add_zero]
  rw [hv0, hdv0, rotationalDriftVal_zero]

/-- Every smooth compactly supported test field $v \in C_c^\infty(\Omega; \mathbb{C}^3)$ together
with its classical gradient and Hessian belongs to `MemResolventVelSpace`. -/
theorem memResolventVelSpace_of_isSmoothCompactVec3TestOn {Ω : Set Euclid3} (q lam om s : ℝ)
    {v : Euclid3 → Vec3C} (hv : IsSmoothCompactVec3TestOn Ω v) :
    MemResolventVelSpace Ω q lam om s v (classicalGradVec3C v) (classicalHessVec3C v) := by
  obtain ⟨hv_q, hdv_q, hd2v_q⟩ :=
    memLp_of_isSmoothCompactVec3TestOn_lp hv (ENNReal.ofReal q) (U := Ω)
  obtain ⟨hrot_cont, hrot_supp⟩ := continuous_hasCompactSupport_rotationalDrift hv
  exact ⟨hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn hv,
    hasZeroDirichletTraceOn_of_isSmoothCompactVec3TestOn q hv,
    hv_q.const_smul (latticeDist om s : ℂ),
    (hv_q.const_smul (Complex.I * (s : ℂ))).add
      (((hrot_cont.memLp_of_hasCompactSupport hrot_supp).restrict Ω).const_smul (om : ℂ)),
    hd2v_q,
    (hdv_q.norm.mono' ((continuous_gradCol 0).comp_aestronglyMeasurable hdv_q.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ norm_gradCol_le (classicalGradVec3C v x) 0)).const_smul
      (lam : ℂ),
    (memLp_of_isSmoothCompactVec3TestOn_lp hv (ENNReal.ofReal (4 * q / (4 - q))) (U := Ω)).2.1,
    (memLp_of_isSmoothCompactVec3TestOn_lp hv (ENNReal.ofReal (2 * q / (2 - q))) (U := Ω)).1⟩

/-- Homogeneous resolvent velocity norm on $\mathrm{X}^q_{\lambda,\omega,s}(\Omega)$. -/
noncomputable def resolventVelNorm (Ω : Set Euclid3) (q lam om s : ℝ)
    (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) (D2v : Euclid3 → Hess3C) : ℝ :=
  latticeDist om s * lpNorm v (ENNReal.ofReal q) (volume.restrict Ω) +
    lpNorm (fun x ↦ (Complex.I * (s : ℂ)) • v x + (om : ℂ) • rotationalDriftVal x (v x) (Dv x))
      (ENNReal.ofReal q) (volume.restrict Ω) +
    lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) +
    lam * lpNorm (fun x ↦ gradCol (Dv x) 0) (ENNReal.ofReal q) (volume.restrict Ω) +
    lam ^ (1 / (4 : ℝ)) * lpNorm Dv (ENNReal.ofReal (4 * q / (4 - q))) (volume.restrict Ω) +
    lam ^ (1 / (2 : ℝ)) * lpNorm v (ENNReal.ofReal (2 * q / (2 - q))) (volume.restrict Ω)

/-- Definitional unfolding of `resolventVelNorm`. -/
lemma resolventVelNorm_def (Ω : Set Euclid3) (q lam om s : ℝ)
    (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) (D2v : Euclid3 → Hess3C) :
    resolventVelNorm Ω q lam om s v Dv D2v =
      latticeDist om s * lpNorm v (ENNReal.ofReal q) (volume.restrict Ω) +
        lpNorm (fun x ↦ (Complex.I * (s : ℂ)) • v x +
            (om : ℂ) • rotationalDriftVal x (v x) (Dv x))
          (ENNReal.ofReal q) (volume.restrict Ω) +
        lpNorm D2v (ENNReal.ofReal q) (volume.restrict Ω) +
        lam * lpNorm (fun x ↦ gradCol (Dv x) 0) (ENNReal.ofReal q) (volume.restrict Ω) +
        lam ^ (1 / (4 : ℝ)) * lpNorm Dv (ENNReal.ofReal (4 * q / (4 - q))) (volume.restrict Ω) +
        lam ^ (1 / (2 : ℝ)) * lpNorm v (ENNReal.ofReal (2 * q / (2 - q))) (volume.restrict Ω) := rfl

/-- Nonnegativity of `resolventVelNorm` whenever $\lambda \ge 0$. -/
theorem resolventVelNorm_nonneg (Ω : Set Euclid3) (q : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (om s : ℝ)
    (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) (D2v : Euclid3 → Hess3C) :
    0 ≤ resolventVelNorm Ω q lam om s v Dv D2v :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (latticeDist_nonneg om s) lpNorm_nonneg) lpNorm_nonneg) lpNorm_nonneg)
    (mul_nonneg hlam lpNorm_nonneg))
    (mul_nonneg (Real.rpow_nonneg hlam _) lpNorm_nonneg))
    (mul_nonneg (Real.rpow_nonneg hlam _) lpNorm_nonneg)

/-- The homogeneous resolvent velocity norm of the zero triple $(0, 0, 0)$ vanishes. -/
@[simp]
theorem resolventVelNorm_zero (Ω : Set Euclid3) (q lam om s : ℝ) :
    resolventVelNorm Ω q lam om s 0 0 0 = 0 := by simp [resolventVelNorm, Pi.zero_def]

/-- Homogeneous pressure Sobolev space $\mathrm{Y}^q(\Omega)$ for $q \in (1, 3)$, requiring weak
spatial gradient `HasWeakGradScalarOn Ω p Dp` with $Dp \in L^q(\Omega)^3$ and critical Sobolev
integrability $p \in L^{3q/(3-q)}(\Omega)$. -/
def MemResolventPresSpace (Ω : Set Euclid3) (q : ℝ)
    (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C) : Prop :=
  HasWeakGradScalarOn Ω p Dp ∧ MemLp Dp (ENNReal.ofReal q) (volume.restrict Ω) ∧
    MemLp p (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω)

/-- Characterization of `MemResolventPresSpace`. -/
@[simp, grind =]
lemma memResolventPresSpace_iff {Ω : Set Euclid3} {q : ℝ}
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C} :
    MemResolventPresSpace Ω q p Dp ↔
      HasWeakGradScalarOn Ω p Dp ∧ MemLp Dp (ENNReal.ofReal q) (volume.restrict Ω) ∧
        MemLp p (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω) := Iff.rfl

/-- The zero pressure pair $(0, 0)$ belongs to `MemResolventPresSpace` on every $\Omega$ and $q$. -/
theorem memResolventPresSpace_zero (Ω : Set Euclid3) (q : ℝ) : MemResolventPresSpace Ω q 0 0 :=
  ⟨fun k ↦ ⟨hasMultiIndexWeakDeriv_zero_fun Ω (unitMultiIndex k),
    hasMultiIndexWeakDeriv_zero_fun Ω (unitMultiIndex k)⟩, MemLp.zero, MemLp.zero⟩

/-- Every smooth compactly supported complex scalar test function
$p \in C_c^\infty(\Omega; \mathbb{C})$ with its classical gradient `classicalGradScalar3C p`
belongs to `MemResolventPresSpace`. -/
theorem memResolventPresSpace_of_isSmoothCompactComplexTestOn {Ω : Set Euclid3} (q : ℝ)
    {p : Euclid3 → ℂ} (hp : IsSmoothCompactComplexTestOn Ω p) :
    MemResolventPresSpace Ω q p (classicalGradScalar3C p) := by
  have hp_cd := contDiff_of_isSmoothCompactComplexTestOn hp
  have hp_cs := hasCompactSupport_of_isSmoothCompactComplexTestOn hp
  refine ⟨fun k ↦ ?_, ((show Continuous (classicalGradScalar3C p) from
      (PiLp.continuous_toLp 2 _).comp (continuous_pi
        (continuous_partialDerivComplex hp_cd))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion fun j : Fin 3 ↦
        (hasCompactSupport_partialDerivComplex hp_cs j).isCompact) fun x hx ↦ by
        rw [Function.mem_support] at hx; by_contra hnot; apply hx; ext j
        rw [classicalGradScalar3C_apply]
        exact image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (mem_iUnion.mpr ⟨j, hm⟩))).restrict Ω,
    (hp_cd.continuous.memLp_of_hasCompactSupport hp_cs).restrict Ω⟩
  have hre_im (x : Euclid3) :=
    (classicalGradScalar3C_apply p x k).trans (partialDerivComplex_eq_re_add_I_im hp_cd k x)
  rw [hasComplexMultiIndexWeakDeriv_iff,
    show (fun x ↦ (classicalGradScalar3C p x k).re) =
        multiIndexPartialDeriv (unitMultiIndex k) (fun y ↦ (p y).re) by
      ext x; rw [hre_im x, multiIndexPartialDeriv_unitMultiIndex]; simp,
    show (fun x ↦ (classicalGradScalar3C p x k).im) =
        multiIndexPartialDeriv (unitMultiIndex k) (fun y ↦ (p y).im) by
      ext x; rw [hre_im x, multiIndexPartialDeriv_unitMultiIndex]; simp]
  exact ⟨hasMultiIndexWeakDeriv_of_contDiff (unitMultiIndex k) hp.1.2.1,
    hasMultiIndexWeakDeriv_of_contDiff (unitMultiIndex k) hp.2.2.1⟩

/-- Homogeneous pressure norm $\|\nabla p\|_{L^q(\Omega)} + \|p\|_{L^{3q/(3-q)}(\Omega)}$. -/
noncomputable def resolventPresNorm (Ω : Set Euclid3) (q : ℝ)
    (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C) : ℝ :=
  lpNorm Dp (ENNReal.ofReal q) (volume.restrict Ω) +
    lpNorm p (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω)

/-- Definitional unfolding of `resolventPresNorm`. -/
lemma resolventPresNorm_def (Ω : Set Euclid3) (q : ℝ) (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C) :
    resolventPresNorm Ω q p Dp = lpNorm Dp (ENNReal.ofReal q) (volume.restrict Ω) +
      lpNorm p (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω) := rfl

/-- Nonnegativity of `resolventPresNorm`. -/
theorem resolventPresNorm_nonneg (Ω : Set Euclid3) (q : ℝ)
    (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C) : 0 ≤ resolventPresNorm Ω q p Dp :=
  add_nonneg lpNorm_nonneg lpNorm_nonneg

/-- The homogeneous pressure norm of the zero pair $(0, 0)$ vanishes. -/
@[simp] theorem resolventPresNorm_zero (Ω : Set Euclid3) (q : ℝ) :
    resolventPresNorm Ω q 0 0 = 0 := by simp [resolventPresNorm]

end ResolventFunctionSpaces

/-! ### Distributional Oseen and Dirichlet Stokes Resolvent Equations -/

section DistributionalResolventEquations

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal

/-- Distributional solution $(v, p) \in L^1_{\mathrm{loc}}(\Omega)^{3+1}$ of the rotating Oseen
resolvent system $i s v + \omega \mathrm{T}^{\mathrm{rot}} v - \Delta v - \lambda \partial_1 v +
\nabla p = g$, $\mathrm{div}\,v = 0$ on $\Omega \subseteq \mathbb{R}^3$. -/
def IsDistributionalOseenResolventOn (Ω : Set Euclid3) (lam om s : ℝ)
    (g v : Euclid3 → Vec3C) (p : Euclid3 → ℂ) : Prop :=
  LocallyIntegrableOn v Ω volume ∧ LocallyIntegrableOn p Ω volume ∧
    LocallyIntegrableOn g Ω volume ∧
    (∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω φ →
      ∫ x in Ω, ∑ k : Fin 3, v x k * (partialDerivReal k φ x : ℂ) = 0) ∧
    ∀ Φ : Euclid3 → Fin 3 → ℝ, (∀ j : Fin 3, IsSmoothCompactSupportedOn Ω (fun x ↦ Φ x j)) →
      ∫ x in Ω, ((∑ j : Fin 3, v x j *
        ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
          (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
          (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
            (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
          (∑ k : Fin 3, (multiIndexPartialDeriv
            (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ)) +
          (lam : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ))) -
        p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
        ∫ x in Ω, ∑ j : Fin 3, g x j * (Φ x j : ℂ)

/-- Characterization of `IsDistributionalOseenResolventOn`. -/
@[simp, grind =]
lemma isDistributionalOseenResolventOn_iff {Ω : Set Euclid3} {lam om s : ℝ}
    {g v : Euclid3 → Vec3C} {p : Euclid3 → ℂ} :
    IsDistributionalOseenResolventOn Ω lam om s g v p ↔
      LocallyIntegrableOn v Ω volume ∧ LocallyIntegrableOn p Ω volume ∧
        LocallyIntegrableOn g Ω volume ∧
        (∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω φ →
          ∫ x in Ω, ∑ k : Fin 3, v x k * (partialDerivReal k φ x : ℂ) = 0) ∧
        ∀ Φ : Euclid3 → Fin 3 → ℝ, (∀ j : Fin 3, IsSmoothCompactSupportedOn Ω (fun x ↦ Φ x j)) →
          ∫ x in Ω, ((∑ j : Fin 3, v x j *
            ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
              (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
              (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
                (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
              (∑ k : Fin 3, (multiIndexPartialDeriv
                (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ)) +
              (lam : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ))) -
            p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
            ∫ x in Ω, ∑ j : Fin 3, g x j * (Φ x j : ℂ) := Iff.rfl

/-- The trivial zero tuple $(0, 0, 0)$ solves `IsDistributionalOseenResolventOn`. -/
theorem isDistributionalOseenResolventOn_zero (Ω : Set Euclid3) (lam om s : ℝ) :
    IsDistributionalOseenResolventOn Ω lam om s 0 0 0 :=
  ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, locallyIntegrableOn_const 0,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private noncomputable def oseenTestWeight (lam om s : ℝ) (Φ : Euclid3 → Fin 3 → ℝ)
    (j : Fin 3) (x : Euclid3) : ℂ :=
  (Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
    (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
    (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
      (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
    (∑ k : Fin 3, (multiIndexPartialDeriv
      (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ)) +
    (lam : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ)

private lemma oseenTestWeight_eq_zero_of_notMem {Ω : Set Euclid3} (lam om s : ℝ)
    {Φ : Euclid3 → Fin 3 → ℝ} (hΦ : ∀ j : Fin 3, tsupport (fun x ↦ Φ x j) ⊆ Ω)
    {x : Euclid3} (hx : x ∉ Ω) (j : Fin 3) : oseenTestWeight lam om s Φ j x = 0 := by
  have hΦ0 (i : Fin 3) : Φ x i = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y ↦ Φ y i) fun hm ↦ hx (hΦ i hm)
  have hd0 (k : Fin 3) : partialDerivReal k (fun y ↦ Φ y j) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hΦ j (tsupport_partialDerivReal_subset k _ hm))
  have hdd0 (k : Fin 3) :
      multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hx (hΦ j (tsupport_multiIndexPartialDeriv_subset _ _ hm))
  have hcr0 : crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j = 0 := by fin_cases j <;> simp [hΦ0]
  simp only [oseenTestWeight, hΦ0, hd0, hdd0, hcr0, Complex.ofReal_zero, mul_zero,
    Finset.sum_const_zero, sub_self, add_zero]

private lemma oseenTestWeight_props {Ω : Set Euclid3} (lam om s : ℝ)
    {Φ : Euclid3 → Fin 3 → ℝ} (hΦ : ∀ j : Fin 3, IsSmoothCompactSupportedOn Ω (fun x ↦ Φ x j))
    (j : Fin 3) :
    Continuous (oseenTestWeight lam om s Φ j) ∧
      HasCompactSupport (oseenTestWeight lam om s Φ j) ∧
      tsupport (oseenTestWeight lam om s Φ j) ⊆ Ω := by
  set K := ⋃ i : Fin 3, tsupport (fun x ↦ Φ x i)
  have hK : IsCompact K := isCompact_iUnion fun i ↦ (hΦ i).1.isCompact
  have hsupp : Function.support (oseenTestWeight lam om s Φ j) ⊆ K := fun x hx ↦ by
    rw [Function.mem_support] at hx; by_contra hnot
    exact hx (oseenTestWeight_eq_zero_of_notMem lam om s
      (fun i ↦ subset_iUnion_of_subset i Subset.rfl) hnot j)
  have hcont : Continuous (oseenTestWeight lam om s Φ j) := by
    have hc_cx (k : Fin 3) : Continuous (fun x : Euclid3 ↦ (crossE1Euclid3 x k : ℂ)) :=
      Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ k).comp continuous_crossE1Euclid3)
    have hc_cr : Continuous (fun x : Euclid3 ↦
        ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).comp
        (continuous_crossE1Euclid3.comp ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i ↦ (hΦ i).2.1.continuous))))
    refine ((((continuous_const.mul (Complex.continuous_ofReal.comp (hΦ j).2.1.continuous)).sub
      (continuous_const.mul hc_cr)).add (continuous_const.mul (continuous_finsetSum _ fun k _ ↦
        (hc_cx k).mul (Complex.continuous_ofReal.comp ((hΦ j).partialDerivReal k).2.1.continuous)))
      ).sub (continuous_finsetSum _ fun k _ ↦ Complex.continuous_ofReal.comp
        ((hΦ j).multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)).2.1.continuous)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((hΦ j).partialDerivReal 0).2.1.continuous))
  exact ⟨hcont, HasCompactSupport.of_support_subset_isCompact hK hsupp,
    (closure_minimal hsupp hK.isClosed).trans (iUnion_subset fun i ↦ (hΦ i).2.2)⟩

/-- Restriction of `IsDistributionalOseenResolventOn` along $\Omega_1 \subseteq \Omega_2$. -/
theorem IsDistributionalOseenResolventOn.mono {Ω₁ Ω₂ : Set Euclid3} {lam om s : ℝ}
    {g v : Euclid3 → Vec3C} {p : Euclid3 → ℂ}
    (h : IsDistributionalOseenResolventOn Ω₂ lam om s g v p) (hsub : Ω₁ ⊆ Ω₂) :
    IsDistributionalOseenResolventOn Ω₁ lam om s g v p := by
  refine ⟨h.1.mono_set hsub, h.2.1.mono_set hsub, h.2.2.1.mono_set hsub, fun φ hφ ↦ ?_,
    fun Φ hΦ ↦ ?_⟩
  · have hvan {S : Set Euclid3} (hS : tsupport φ ⊆ S) :
        ∫ x in S, ∑ k : Fin 3, v x k * (partialDerivReal k φ x : ℂ) =
          ∫ x, ∑ k : Fin 3, v x k * (partialDerivReal k φ x : ℂ) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ Finset.sum_eq_zero fun k _ ↦ by
        simp only [image_eq_zero_of_notMem_tsupport (f := partialDerivReal k φ) fun hm ↦
          hx (hS (tsupport_partialDerivReal_subset k φ hm)), Complex.ofReal_zero, mul_zero]
    rw [hvan hφ.2.2, ← hvan (hφ.2.2.trans hsub)]
    exact h.2.2.2.1 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hsub⟩
  · have hvan_l {S : Set Euclid3} (hS : ∀ j : Fin 3, tsupport (fun x ↦ Φ x j) ⊆ S) :
        ∫ x in S, ((∑ j : Fin 3, v x j * oseenTestWeight lam om s Φ j x) -
            p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
        ∫ x, ((∑ j : Fin 3, v x j * oseenTestWeight lam om s Φ j x) -
            p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hw0 (j : Fin 3) := oseenTestWeight_eq_zero_of_notMem lam om s hS hx j
        have hd0 (k : Fin 3) : partialDerivReal k (fun y ↦ Φ y k) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦
            hx (hS k (tsupport_partialDerivReal_subset k _ hm))
        simp only [hw0, hd0, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, sub_self]
    have hvan_r {S : Set Euclid3} (hS : ∀ j : Fin 3, tsupport (fun x ↦ Φ x j) ⊆ S) :
        ∫ x in S, ∑ j : Fin 3, g x j * (Φ x j : ℂ) = ∫ x, ∑ j : Fin 3, g x j * (Φ x j : ℂ) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp only [image_eq_zero_of_notMem_tsupport (f := fun y ↦ Φ y j) fun hm ↦ hx (hS j hm),
          Complex.ofReal_zero, mul_zero]
    change ∫ x in Ω₁, ((∑ j : Fin 3, v x j * oseenTestWeight lam om s Φ j x) -
        p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) = _
    rw [hvan_l fun j ↦ (hΦ j).2.2, ← hvan_l fun j ↦ (hΦ j).2.2.trans hsub,
      hvan_r fun j ↦ (hΦ j).2.2, ← hvan_r fun j ↦ (hΦ j).2.2.trans hsub]
    exact h.2.2.2.2 Φ fun j ↦ ⟨(hΦ j).1, (hΦ j).2.1, (hΦ j).2.2.trans hsub⟩

private lemma integrableOn_vec3C_coord_mul {Ω : Set Euclid3} {v : Euclid3 → Vec3C}
    (hv : LocallyIntegrableOn v Ω volume) (j : Fin 3) {ψ : Euclid3 → ℂ}
    (hψ_cont : Continuous ψ) (hψ_cs : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ω) :
    IntegrableOn (fun x ↦ v x j * ψ x) Ω volume :=
  (((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).integrable_comp
    (hv.integrable_smul_left_of_hasCompactSupport hψ_cont.continuousOn hψ_cs hψ_sub)).integrableOn
      (s := Ω)).congr (EventuallyEq.of_eq (funext fun _ ↦ by simp [mul_comm]))

private lemma integrableOn_oseen_lhs {Ω : Set Euclid3} (lam om s : ℝ)
    {v : Euclid3 → Vec3C} {p : Euclid3 → ℂ}
    (hv : LocallyIntegrableOn v Ω volume) (hp : LocallyIntegrableOn p Ω volume)
    {Φ : Euclid3 → Fin 3 → ℝ} (hΦ : ∀ j : Fin 3, IsSmoothCompactSupportedOn Ω (fun x ↦ Φ x j)) :
    IntegrableOn (fun x ↦ (∑ j : Fin 3, v x j * oseenTestWeight lam om s Φ j x) -
        p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) Ω volume := by
  have hint_p : IntegrableOn (fun x ↦ ∑ k : Fin 3,
      p x * (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) Ω volume :=
    integrable_finsetSum Finset.univ fun k _ ↦ by
      have hd := (hΦ k).partialDerivReal k
      exact ((hp.integrable_smul_left_of_hasCompactSupport
        (Complex.continuous_ofReal.comp hd.2.1.continuous).continuousOn
        (hd.1.comp_left Complex.ofReal_zero)
        ((tsupport_comp_subset Complex.ofReal_zero _).trans hd.2.2)).integrableOn
          (s := Ω)).congr (EventuallyEq.of_eq (funext fun _ ↦ by simp [mul_comm]))
  refine (integrable_finsetSum Finset.univ fun j _ ↦ ?_).sub
    (hint_p.congr (EventuallyEq.of_eq (funext fun _ ↦ by simp [Finset.mul_sum])))
  obtain ⟨hc, hcs, hsub⟩ := oseenTestWeight_props lam om s hΦ j
  exact integrableOn_vec3C_coord_mul hv j hc hcs hsub

private lemma integrableOn_oseen_rhs {Ω : Set Euclid3} {g : Euclid3 → Vec3C}
    (hg : LocallyIntegrableOn g Ω volume) {Φ : Euclid3 → Fin 3 → ℝ}
    (hΦ : ∀ j : Fin 3, IsSmoothCompactSupportedOn Ω (fun x ↦ Φ x j)) :
    IntegrableOn (fun x ↦ ∑ j : Fin 3, g x j * (Φ x j : ℂ)) Ω volume :=
  integrable_finsetSum Finset.univ fun j _ ↦
    integrableOn_vec3C_coord_mul hg j (Complex.continuous_ofReal.comp (hΦ j).2.1.continuous)
      ((hΦ j).1.comp_left Complex.ofReal_zero)
      ((tsupport_comp_subset Complex.ofReal_zero _).trans (hΦ j).2.2)

/-- Superposition (additivity) of distributional rotating Oseen resolvent solutions. -/
theorem IsDistributionalOseenResolventOn.add {Ω : Set Euclid3} {lam om s : ℝ}
    {g₁ g₂ v₁ v₂ : Euclid3 → Vec3C} {p₁ p₂ : Euclid3 → ℂ}
    (h₁ : IsDistributionalOseenResolventOn Ω lam om s g₁ v₁ p₁)
    (h₂ : IsDistributionalOseenResolventOn Ω lam om s g₂ v₂ p₂) :
    IsDistributionalOseenResolventOn Ω lam om s (g₁ + g₂) (v₁ + v₂) (p₁ + p₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, h₁.2.2.1.add h₂.2.2.1, fun φ hφ ↦ ?_,
    fun Φ hΦ ↦ ?_⟩
  · have hi (w : Euclid3 → Vec3C) (hw : LocallyIntegrableOn w Ω volume) :
        IntegrableOn (fun x ↦ ∑ k : Fin 3, w x k * (partialDerivReal k φ x : ℂ)) Ω volume :=
      integrable_finsetSum Finset.univ fun k _ ↦ integrableOn_vec3C_coord_mul hw k
        (Complex.continuous_ofReal.comp (hφ.partialDerivReal k).2.1.continuous)
        ((hφ.partialDerivReal k).1.comp_left Complex.ofReal_zero)
        ((tsupport_comp_subset Complex.ofReal_zero _).trans (hφ.partialDerivReal k).2.2)
    rw [show (fun x ↦ ∑ k : Fin 3, (v₁ + v₂) x k * (partialDerivReal k φ x : ℂ)) =
        fun x ↦ (∑ k : Fin 3, v₁ x k * (partialDerivReal k φ x : ℂ)) +
          ∑ k : Fin 3, v₂ x k * (partialDerivReal k φ x : ℂ) by
        ext x; simp [add_mul, Finset.sum_add_distrib],
      integral_add (hi v₁ h₁.1) (hi v₂ h₂.1), h₁.2.2.2.1 φ hφ, h₂.2.2.2.1 φ hφ, add_zero]
  · change ∫ x in Ω, ((∑ j : Fin 3, (v₁ + v₂) x j * oseenTestWeight lam om s Φ j x) -
        (p₁ + p₂) x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) = _
    rw [show (fun x ↦ (∑ j : Fin 3, (v₁ + v₂) x j * oseenTestWeight lam om s Φ j x) -
          (p₁ + p₂) x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
        fun x ↦ ((∑ j : Fin 3, v₁ x j * oseenTestWeight lam om s Φ j x) -
            p₁ x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) +
          ((∑ j : Fin 3, v₂ x j * oseenTestWeight lam om s Φ j x) -
            p₂ x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) by
        ext x; simp only [Pi.add_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]; ring,
      show (fun x ↦ ∑ j : Fin 3, (g₁ + g₂) x j * (Φ x j : ℂ)) =
        fun x ↦ (∑ j : Fin 3, g₁ x j * (Φ x j : ℂ)) + ∑ j : Fin 3, g₂ x j * (Φ x j : ℂ) by
        ext x; simp [add_mul, Finset.sum_add_distrib],
      integral_add (integrableOn_oseen_lhs lam om s h₁.1 h₁.2.1 hΦ)
        (integrableOn_oseen_lhs lam om s h₂.1 h₂.2.1 hΦ),
      integral_add (integrableOn_oseen_rhs h₁.2.2.1 hΦ) (integrableOn_oseen_rhs h₂.2.2.1 hΦ)]
    exact congrArg₂ (· + ·) (h₁.2.2.2.2 Φ hΦ) (h₂.2.2.2.2 Φ hΦ)

/-- Complex scalar homogeneity of distributional rotating Oseen resolvent solutions. -/
theorem IsDistributionalOseenResolventOn.smul (c : ℂ) {Ω : Set Euclid3} {lam om s : ℝ}
    {g v : Euclid3 → Vec3C} {p : Euclid3 → ℂ}
    (h : IsDistributionalOseenResolventOn Ω lam om s g v p) :
    IsDistributionalOseenResolventOn Ω lam om s (c • g) (c • v) (c • p) := by
  refine ⟨h.1.smul c, h.2.1.smul c, h.2.2.1.smul c, fun φ hφ ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · rw [show (fun x ↦ ∑ k : Fin 3, (c • v) x k * (partialDerivReal k φ x : ℂ)) =
        fun x ↦ c * ∑ k : Fin 3, v x k * (partialDerivReal k φ x : ℂ) by
        ext x; simp [Finset.mul_sum, mul_assoc],
      integral_const_mul, h.2.2.2.1 φ hφ, mul_zero]
  · change ∫ x in Ω, ((∑ j : Fin 3, (c • v) x j * oseenTestWeight lam om s Φ j x) -
        (c • p) x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) = _
    rw [show (fun x ↦ (∑ j : Fin 3, (c • v) x j * oseenTestWeight lam om s Φ j x) -
          (c • p) x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
        fun x ↦ c * ((∑ j : Fin 3, v x j * oseenTestWeight lam om s Φ j x) -
          p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) by
        ext x; simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum,
          mul_assoc],
      show (fun x ↦ ∑ j : Fin 3, (c • g) x j * (Φ x j : ℂ)) =
        fun x ↦ c * ∑ j : Fin 3, g x j * (Φ x j : ℂ) by ext x; simp [Finset.mul_sum, mul_assoc],
      integral_const_mul, integral_const_mul]
    exact congrArg (c * ·) (h.2.2.2.2 Φ hΦ)

/-- Subtraction closure of distributional rotating Oseen resolvent solutions. -/
theorem IsDistributionalOseenResolventOn.sub {Ω : Set Euclid3} {lam om s : ℝ}
    {g₁ g₂ v₁ v₂ : Euclid3 → Vec3C} {p₁ p₂ : Euclid3 → ℂ}
    (h₁ : IsDistributionalOseenResolventOn Ω lam om s g₁ v₁ p₁)
    (h₂ : IsDistributionalOseenResolventOn Ω lam om s g₂ v₂ p₂) :
    IsDistributionalOseenResolventOn Ω lam om s (g₁ - g₂) (v₁ - v₂) (p₁ - p₂) := by
  have hsum := h₁.add (h₂.smul (-1))
  rwa [show g₁ + (-1 : ℂ) • g₂ = g₁ - g₂ by ext x j; simp [sub_eq_add_neg],
    show v₁ + (-1 : ℂ) • v₂ = v₁ - v₂ by ext x j; simp [sub_eq_add_neg],
    show p₁ + (-1 : ℂ) • p₂ = p₁ - p₂ by ext x; simp [sub_eq_add_neg]] at hsum

private lemma setIntegral_ibp_unit {Ω : Set Euclid3} {k : Fin 3} {f df : Euclid3 → ℂ}
    (h : HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) f df)
    {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn Ω ψ) :
    ∫ x in Ω, f x * (partialDerivReal k ψ x : ℂ) = -∫ x in Ω, df x * (ψ x : ℂ) := by
  have hm := h.setIntegral_mul_eq hψ
  rwa [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
    neg_one_mul] at hm

private lemma setIntegral_rotational_convect_ibp {Ω : Set Euclid3} (hΩ : IsOpen Ω) (om : ℝ)
    {v : Euclid3 → Vec3C} (hv : IsSmoothCompactVec3TestOn Ω v) (j k : Fin 3)
    {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn Ω ψ) :
    ∫ x in Ω, ((om : ℂ) * v x j * (crossE1Euclid3 x k : ℂ)) * (partialDerivReal k ψ x : ℂ) =
      -∫ x in Ω, ((om : ℂ) * (crossE1Euclid3 x k : ℂ) * classicalGradVec3C v x (j, k)) *
        (ψ x : ℂ) := by
  have hcx_diff : ContDiff ℝ ∞ (fun x : Euclid3 ↦ crossE1Euclid3 x k) := by
    fin_cases k
    · exact contDiff_const
    · exact ((EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff).neg
    · exact (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff
  have hcx_dk (x : Euclid3) : partialDerivReal k (fun y : Euclid3 ↦ crossE1Euclid3 y k) x = 0 := by
    fin_cases k
    · exact congrFun (partialDerivReal_const 0 0) x
    · change (fderiv ℝ (fun y : Euclid3 ↦
        (-(EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)) y) x)
        (EuclideanSpace.single 1 1) = 0; rw [ContinuousLinearMap.fderiv]; simp
    · change (fderiv ℝ (fun y : Euclid3 ↦ (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ) y) x)
        (EuclideanSpace.single 2 1) = 0; rw [ContinuousLinearMap.fderiv]; simp
  have hd_prod (f : Euclid3 → ℝ) (hf : ContDiff ℝ ∞ f) (x : Euclid3) :
      multiIndexPartialDeriv (unitMultiIndex k) (fun y ↦ f y * crossE1Euclid3 y k) x =
        partialDerivReal k f x * crossE1Euclid3 x k := by
    rw [multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_apply,
      fderiv_fun_mul (hf.differentiable (by simp) x) (hcx_diff.differentiable (by simp) x)]
    have h0k := hcx_dk x; rw [partialDerivReal_apply] at h0k
    simp [partialDerivReal_apply, h0k, mul_comm]
  have hw_deriv : HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k)
      (fun x ↦ v x j * (crossE1Euclid3 x k : ℂ))
      (fun x ↦ classicalGradVec3C v x (j, k) * (crossE1Euclid3 x k : ℂ)) :=
    ⟨(hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) (unitMultiIndex k)
        ((hv j).1.2.1.mul hcx_diff)).congr_ae (EventuallyEq.of_eq (funext fun _ ↦ by simp))
        (EventuallyEq.of_eq (funext fun x ↦ by
          rw [hd_prod _ (hv j).1.2.1 x]; simp [classicalGradVec3C_apply])),
      (hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) (unitMultiIndex k)
        ((hv j).2.2.1.mul hcx_diff)).congr_ae (EventuallyEq.of_eq (funext fun _ ↦ by simp))
        (EventuallyEq.of_eq (funext fun x ↦ by
          rw [hd_prod _ (hv j).2.2.1 x]; simp [classicalGradVec3C_apply]))⟩
  rw [setIntegral_congr_fun hΩ.measurableSet fun x _ ↦
      show ((om : ℂ) * v x j * (crossE1Euclid3 x k : ℂ)) * (partialDerivReal k ψ x : ℂ) =
        (om : ℂ) * ((v x j * (crossE1Euclid3 x k : ℂ)) * (partialDerivReal k ψ x : ℂ)) by ring,
    integral_const_mul, setIntegral_ibp_unit hw_deriv hψ, mul_neg, ← integral_const_mul]
  congr 1; exact setIntegral_congr_fun hΩ.measurableSet fun _ _ ↦ by ring

/-- Every smooth compactly supported divergence-free velocity field $v \in C_c^\infty(\Omega;
\mathbb{C}^3)$ and smooth compactly supported scalar pressure $p \in C_c^\infty(\Omega; \mathbb{C})$
solve `IsDistributionalOseenResolventOn` for the classical forcing
$g = i s v + \omega \mathrm{T}^{\mathrm{rot}} v - \Delta v - \lambda \partial_1 v + \nabla p$. -/
theorem isDistributionalOseenResolventOn_of_smooth_solenoidal {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (lam om s : ℝ) {v : Euclid3 → Vec3C} (hv : IsSmoothCompactVec3TestOn Ω v)
    (hdiv : ∀ x, divOfGrad (classicalGradVec3C v x) = 0)
    {p : Euclid3 → ℂ} (hp : IsSmoothCompactComplexTestOn Ω p) :
    let Dv := classicalGradVec3C v
    let D2v := classicalHessVec3C v
    let Dp := classicalGradScalar3C p
    let g : Euclid3 → Vec3C := fun x ↦
      (Complex.I * (s : ℂ)) • v x + (om : ℂ) • rotationalDriftVal x (v x) (Dv x) -
        laplacianOfHess (D2v x) - (lam : ℂ) • gradCol (Dv x) 0 + Dp x
    IsDistributionalOseenResolventOn Ω lam om s g v p := by
  intro Dv D2v Dp g
  have hhess := hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn hv
  have hp_grad : HasWeakGradScalarOn Ω p Dp :=
    (memResolventPresSpace_of_isSmoothCompactComplexTestOn 2 hp).1
  obtain ⟨hv_cont, hdv_cont, hd2v_cont⟩ := continuous_of_isSmoothCompactVec3TestOn hv
  obtain ⟨hrot_cont, _⟩ := continuous_hasCompactSupport_rotationalDrift hv
  have hp_cd := contDiff_of_isSmoothCompactComplexTestOn hp
  have hDp_cont : Continuous Dp :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi (continuous_partialDerivComplex hp_cd))
  have hv_c (j : Fin 3) : Continuous (fun x ↦ v x j) := (PiLp.continuous_apply 2 _ j).comp hv_cont
  have hdv_c (j k : Fin 3) : Continuous (fun x ↦ Dv x (j, k)) :=
    (PiLp.continuous_apply 2 _ (j, k)).comp hdv_cont
  have hd2v_c (j k l : Fin 3) : Continuous (fun x ↦ D2v x (j, k, l)) :=
    (PiLp.continuous_apply 2 _ (j, k, l)).comp hd2v_cont
  have hDp_c (j : Fin 3) : Continuous (fun x ↦ Dp x j) :=
    (PiLp.continuous_apply 2 _ j).comp hDp_cont
  have hcx_c (k : Fin 3) : Continuous (fun x : Euclid3 ↦ (crossE1Euclid3 x k : ℂ)) :=
    Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ k).comp continuous_crossE1Euclid3)
  have hg_cont : Continuous g :=
    ((((hv_cont.const_smul (Complex.I * (s : ℂ))).add (hrot_cont.const_smul (om : ℂ))).sub
      (continuous_laplacianOfHess.comp hd2v_cont)).sub
      (((continuous_gradCol 0).comp hdv_cont).const_smul (lam : ℂ))).add hDp_cont
  have hint_c {f : Euclid3 → ℂ} {ψ : Euclid3 → ℝ} (hf : Continuous f)
      (hψ : IsSmoothCompactSupportedOn Ω ψ) :
      Integrable (fun x ↦ f x * (ψ x : ℂ)) (volume.restrict Ω) :=
    ((hf.mul (Complex.continuous_ofReal.comp hψ.2.1.continuous)).integrable_of_hasCompactSupport
      (hψ.1.comp_left Complex.ofReal_zero).mul_left).integrableOn
  refine ⟨hv_cont.locallyIntegrable.locallyIntegrableOn Ω,
    hp_cd.continuous.locallyIntegrable.locallyIntegrableOn Ω,
    hg_cont.locallyIntegrable.locallyIntegrableOn Ω, fun φ hφ ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · rw [integral_finsetSum Finset.univ fun k _ ↦ hint_c (hv_c k) (hφ.partialDerivReal k)]
    simp_rw [setIntegral_ibp_unit (hhess.1 _ _) hφ]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun k _ ↦ hint_c (hdv_c k k) hφ,
      show (fun x : Euclid3 ↦ ∑ k : Fin 3, Dv x (k, k) * (φ x : ℂ)) = 0 from funext fun x ↦ by
        rw [← Finset.sum_mul]; change divOfGrad (Dv x) * (φ x : ℂ) = 0; rw [hdiv x, zero_mul]]
    simp
  · have hsum1 {F : Fin 3 → Euclid3 → ℂ} (hF : ∀ j, Integrable (F j) (volume.restrict Ω)) :
        Integrable (fun x ↦ ∑ j : Fin 3, F j x) (volume.restrict Ω) ∧
        ∫ x in Ω, (∑ j : Fin 3, F j x) = ∑ j : Fin 3, ∫ x in Ω, F j x :=
      ⟨integrable_finsetSum _ fun j _ ↦ hF j, integral_finsetSum _ fun j _ ↦ hF j⟩
    have hsum2 {F : Fin 3 → Fin 3 → Euclid3 → ℂ}
        (hF : ∀ j k, Integrable (F j k) (volume.restrict Ω)) :
        Integrable (fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3, F j k x) (volume.restrict Ω) ∧
        ∫ x in Ω, (∑ j : Fin 3, ∑ k : Fin 3, F j k x) =
          ∑ j : Fin 3, ∑ k : Fin 3, ∫ x in Ω, F j k x :=
      ⟨integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hF j k, by
        rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hF j k]
        exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hF j k⟩
    have hi_add {a b : Euclid3 → ℂ} (ha : Integrable a (volume.restrict Ω))
        (hb : Integrable b (volume.restrict Ω)) :
        Integrable (fun x ↦ a x + b x) (volume.restrict Ω) ∧
        ∫ x in Ω, (a x + b x) = (∫ x in Ω, a x) + ∫ x in Ω, b x := ⟨ha.add hb, integral_add ha hb⟩
    have hi_sub {a b : Euclid3 → ℂ} (ha : Integrable a (volume.restrict Ω))
        (hb : Integrable b (volume.restrict Ω)) :
        Integrable (fun x ↦ a x - b x) (volume.restrict Ω) ∧
        ∫ x in Ω, (a x - b x) = (∫ x in Ω, a x) - ∫ x in Ω, b x := ⟨ha.sub hb, integral_sub ha hb⟩
    let L₁ : Euclid3 → ℂ := fun x ↦ ∑ j : Fin 3,
      ((Complex.I * (s : ℂ)) * v x j + (om : ℂ) * crossE1Vec3C (v x) j) * (Φ x j : ℂ)
    let L₂ : Euclid3 → ℂ := fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3,
      ((om : ℂ) * v x j * (crossE1Euclid3 x k : ℂ)) * (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)
    let L₃ : Euclid3 → ℂ := fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3, v x j *
      (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ)
    let L₄ : Euclid3 → ℂ := fun x ↦ ∑ j : Fin 3,
      ((lam : ℂ) * v x j) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ)
    let L₅ : Euclid3 → ℂ := fun x ↦ ∑ k : Fin 3, p x * (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)
    let R₂ : Euclid3 → ℂ := fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3,
      ((om : ℂ) * (crossE1Euclid3 x k : ℂ) * Dv x (j, k)) * (Φ x j : ℂ)
    let R₃ : Euclid3 → ℂ := fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3, D2v x (j, k, k) * (Φ x j : ℂ)
    let R₄ : Euclid3 → ℂ := fun x ↦ ∑ j : Fin 3, ((lam : ℂ) * Dv x (j, 0)) * (Φ x j : ℂ)
    let R₅ : Euclid3 → ℂ := fun x ↦ ∑ j : Fin 3, Dp x j * (Φ x j : ℂ)
    have hL₁ := hsum1 fun j ↦ hint_c
      ((continuous_const (y := Complex.I * (s : ℂ)).mul (hv_c j)).add
        (continuous_const (y := (om : ℂ)).mul
          ((PiLp.continuous_apply 2 _ j).comp (continuous_crossE1Vec3C.comp hv_cont)))) (hΦ j)
    have hL₂ := hsum2 fun j k ↦ hint_c
      ((continuous_const (y := (om : ℂ)).mul (hv_c j)).mul (hcx_c k)) ((hΦ j).partialDerivReal k)
    have hL₃ := hsum2 fun j k ↦ hint_c (hv_c j)
      ((hΦ j).multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k))
    have hL₄ := hsum1 fun j ↦
      hint_c (continuous_const (y := (lam : ℂ)).mul (hv_c j)) ((hΦ j).partialDerivReal 0)
    have hL₅ := hsum1 fun k ↦ hint_c hp_cd.continuous ((hΦ k).partialDerivReal k)
    have hR₂ := hsum2 fun j k ↦
      hint_c ((continuous_const (y := (om : ℂ)).mul (hcx_c k)).mul (hdv_c j k)) (hΦ j)
    have hR₃ := hsum2 fun j k ↦ hint_c (hd2v_c j k k) (hΦ j)
    have hR₄ := hsum1 fun j ↦ hint_c (continuous_const (y := (lam : ℂ)).mul (hdv_c j 0)) (hΦ j)
    have hR₅ := hsum1 fun j ↦ hint_c (hDp_c j) (hΦ j)
    dsimp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply] at hL₁ hL₂ hL₄ hR₂ hR₄
    have hI₂ : ∫ x in Ω, L₂ x = -∫ x in Ω, R₂ x := by
      rw [hL₂.2, hR₂.2, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ setIntegral_rotational_convect_ibp hΩ om hv j k (hΦ j)
    have hI₃ : ∫ x in Ω, L₃ x = ∫ x in Ω, R₃ x := by
      rw [hL₃.2, hR₃.2]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hm := (hhess.2 j k k).1.setIntegral_mul_eq (hΦ j)
      rw [show multiIndexAbs (unitMultiIndex k + unitMultiIndex k) = 2 by
        rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]] at hm
      simpa only [neg_one_sq, one_mul] using hm
    have hI₄ : ∫ x in Ω, L₄ x = -∫ x in Ω, R₄ x := by
      rw [hL₄.2, hR₄.2, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [setIntegral_congr_fun hΩ.measurableSet fun x _ ↦
          show ((lam : ℂ) * v x j) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ) =
            (lam : ℂ) * (v x j * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ)) by ring,
        integral_const_mul, setIntegral_ibp_unit (hhess.1 j 0) (hΦ j), mul_neg,
        ← integral_const_mul]
      congr 1; exact setIntegral_congr_fun hΩ.measurableSet fun _ _ ↦ by ring
    have hI₅ : ∫ x in Ω, L₅ x = -∫ x in Ω, R₅ x := by
      rw [hL₅.2, hR₅.2, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ setIntegral_ibp_unit (hp_grad k) (hΦ k)
    change ∫ x in Ω, ((∑ j : Fin 3, v x j * oseenTestWeight lam om s Φ j x) -
        p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) = _
    simp_rw [show ∀ x : Euclid3, ((∑ j : Fin 3, v x j * oseenTestWeight lam om s Φ j x) -
          p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
        L₁ x + L₂ x - L₃ x + L₄ x - L₅ x from fun x ↦ by
      simp only [oseenTestWeight, L₁, L₂, L₃, L₄, L₅, Fin.sum_univ_three,
        crossE1Euclid3_zero, crossE1Euclid3_one, crossE1Euclid3_two,
        crossE1Vec3C_zero, crossE1Vec3C_one, crossE1Vec3C_two,
        Complex.ofReal_zero, Complex.ofReal_neg]; ring]
    rw [(hi_sub (hi_add (hi_sub (hi_add hL₁.1 hL₂.1).1 hL₃.1).1 hL₄.1).1 hL₅.1).2,
      (hi_add (hi_sub (hi_add hL₁.1 hL₂.1).1 hL₃.1).1 hL₄.1).2,
      (hi_sub (hi_add hL₁.1 hL₂.1).1 hL₃.1).2, (hi_add hL₁.1 hL₂.1).2,
      hI₂, hI₃, hI₄, hI₅, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_neg_eq_add,
      ← (hi_sub hL₁.1 hR₂.1).2, ← (hi_sub (hi_sub hL₁.1 hR₂.1).1 hR₃.1).2,
      ← (hi_sub (hi_sub (hi_sub hL₁.1 hR₂.1).1 hR₃.1).1 hR₄.1).2,
      ← (hi_add (hi_sub (hi_sub (hi_sub hL₁.1 hR₂.1).1 hR₃.1).1 hR₄.1).1 hR₅.1).2]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    simp only [g, Fin.sum_univ_three, rotationalDriftVal_def, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, directionalConvect_apply, laplacianOfHess_apply,
      gradCol_apply]; ring

/-- Homogeneous-Dirichlet distributional Stokes resolvent solution
$(i s - \Delta) u + \nabla \pi = F$, $\mathrm{div}\,u = 0$ on $D \subseteq \mathbb{R}^3$. -/
def IsDirichletStokesResolventOn (D : Set Euclid3) (q s : ℝ)
    (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
    (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C) : Prop :=
  IsDistributionalOseenResolventOn D 0 0 s F u pi ∧ HasZeroDirichletTraceOn D q u Du ∧
    HasWeakSpatialHessVec D u Du D2u ∧ HasWeakGradScalarOn D pi Dpi

/-- Characterization of `IsDirichletStokesResolventOn`. -/
@[simp, grind =]
lemma isDirichletStokesResolventOn_iff {D : Set Euclid3} {q s : ℝ}
    {F u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C} :
    IsDirichletStokesResolventOn D q s F u Du D2u pi Dpi ↔
      IsDistributionalOseenResolventOn D 0 0 s F u pi ∧ HasZeroDirichletTraceOn D q u Du ∧
        HasWeakSpatialHessVec D u Du D2u ∧ HasWeakGradScalarOn D pi Dpi := Iff.rfl

/-- The zero tuple solves `IsDirichletStokesResolventOn` on every $D \subseteq \mathbb{R}^3$. -/
theorem isDirichletStokesResolventOn_zero (D : Set Euclid3) (q s : ℝ) :
    IsDirichletStokesResolventOn D q s 0 0 0 0 0 0 :=
  ⟨isDistributionalOseenResolventOn_zero D 0 0 s, hasZeroDirichletTraceOn_zero D q,
    hasWeakSpatialHessVec_zero D, fun k ↦ ⟨hasMultiIndexWeakDeriv_zero_fun D (unitMultiIndex k),
      hasMultiIndexWeakDeriv_zero_fun D (unitMultiIndex k)⟩⟩

end DistributionalResolventEquations

/-! ### Local Bounds, Negative-Sobolev Duality, Flux Vanishing, and Algebraic Energy Helpers -/

section LocalBoundsDualityAndEnergyHelpers

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal

/-- Skew-symmetry $\mathrm{Re}\langle e_1 \times v, v \rangle_{\mathbb{C}^3} = 0$. -/
theorem re_dot_crossE1Vec3C_self (v : Vec3C) :
    (∑ j : Fin 3, crossE1Vec3C v j * starRingEnd ℂ (v j)).re = 0 := by
  rw [Fin.sum_univ_three]; simp [crossE1Vec3C_zero, crossE1Vec3C_one, crossE1Vec3C_two]; ring

/-- Skew-symmetry $\mathrm{Re}\langle i s v, v \rangle_{\mathbb{C}^3} = 0$. -/
theorem re_dot_imag_resolvent_self (s : ℝ) (v : Vec3C) :
    (∑ j : Fin 3, ((Complex.I * (s : ℂ)) * v j) * starRingEnd ℂ (v j)).re = 0 := by
  rw [Fin.sum_univ_three]; simp; ring

/-- Strong measurability of `rotationalDriftVal` when $v$ and $Dv$ are strongly measurable. -/
theorem aestronglyMeasurable_rotationalDriftVal {μ : Measure Euclid3}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv : AEStronglyMeasurable v μ) (hDv : AEStronglyMeasurable Dv μ) :
    AEStronglyMeasurable (fun x ↦ rotationalDriftVal x (v x) (Dv x)) μ :=
  continuous_rotationalDriftVal.comp_aestronglyMeasurable
    (aestronglyMeasurable_id.prodMk (hv.prodMk hDv))

private lemma ae_norm_rotationalDriftVal_truncatedDomain_le (Ω : Set Euclid3) (R : ℝ)
    (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) :
    ∀ᵐ x ∂(volume.restrict (truncatedDomain Ω R)),
      ‖rotationalDriftVal x (v x) (Dv x)‖ ≤ ‖v x‖ + R * ‖Dv x‖ :=
  ae_restrict_of_ae_restrict_of_subset (truncatedDomain_subset_ball Ω R)
    ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
      (norm_rotationalDriftVal_le x (v x) (Dv x)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hx).le
          (norm_nonneg _)) _))

/-- Membership in $L^q(\Omega_R)^3$ of $\mathrm{T}^{\mathrm{rot}}(x, v, Dv)$. -/
theorem memLp_rotationalDriftVal_truncatedDomain {Ω : Set Euclid3} {R q : ℝ}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv : MemLp v (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDv : MemLp Dv (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R))) :
    MemLp (fun x ↦ rotationalDriftVal x (v x) (Dv x))
      (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) :=
  (hv.norm.add (hDv.norm.const_mul R)).mono'
    (aestronglyMeasurable_rotationalDriftVal hv.aestronglyMeasurable hDv.aestronglyMeasurable)
    (ae_norm_rotationalDriftVal_truncatedDomain_le Ω R v Dv)

/-- Local $L^q(\Omega_R)$ rotational-drift bound ($R \ge 0$, $q \ge 1$). -/
theorem lpNorm_rotationalDriftVal_truncatedDomain_le {Ω : Set Euclid3} {R q : ℝ}
    (hR : 0 ≤ R) (hq : 1 ≤ q) {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv : MemLp v (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDv : MemLp Dv (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R))) :
    lpNorm (fun x ↦ rotationalDriftVal x (v x) (Dv x))
        (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ≤
      lpNorm v (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) +
        R * lpNorm Dv (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) := by
  set μ := volume.restrict (truncatedDomain Ω R); set p := ENNReal.ofReal q
  refine (ENNReal.toReal_mono (hv.norm.add (hDv.norm.const_mul R)).eLpNorm_ne_top
    (eLpNorm_mono_ae_real
      (aestronglyMeasurable_rotationalDriftVal hv.aestronglyMeasurable hDv.aestronglyMeasurable)
      (ae_norm_rotationalDriftVal_truncatedDomain_le Ω R v Dv))).trans ?_
  have h2 := lpNorm_add_le (g := fun x ↦ R * ‖Dv x‖) hv.norm (ENNReal.one_le_ofReal.mpr hq)
  rw [lpNorm_norm hv.aestronglyMeasurable,
    show lpNorm (fun x ↦ R * ‖Dv x‖) p μ = R * lpNorm Dv p μ by
      change lpNorm (R • fun x ↦ ‖Dv x‖) p μ = R * lpNorm Dv p μ
      rw [lpNorm_const_smul, Real.nnNorm_of_nonneg hR, NNReal.coe_mk,
        lpNorm_norm hDv.aestronglyMeasurable]] at h2
  exact h2

/-- Local $L^q(\Omega_R)$ resolvent-frequency control ($R \ge 0$, $0 \le \omega \le \omega_0$,
$q \ge 1$). -/
theorem abs_mul_lpNorm_truncatedDomain_le {Ω : Set Euclid3} {R om om₀ s q : ℝ}
    (hR : 0 ≤ R) (hom0 : 0 ≤ om) (hom : om ≤ om₀) (hq : 1 ≤ q)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv : MemLp v (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDv : MemLp Dv (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R))) :
    |s| * lpNorm v (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ≤
      lpNorm (fun x ↦ (Complex.I * (s : ℂ)) • v x +
          (om : ℂ) • rotationalDriftVal x (v x) (Dv x))
        (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) +
      om₀ * (lpNorm v (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) +
        R * lpNorm Dv (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R))) := by
  set μ := volume.restrict (truncatedDomain Ω R); set p := ENNReal.ofReal q
  have htri : lpNorm ((Complex.I * (s : ℂ)) • v) p μ ≤
      lpNorm (fun x ↦ (Complex.I * (s : ℂ)) • v x +
          (om : ℂ) • rotationalDriftVal x (v x) (Dv x)) p μ +
        lpNorm (fun x ↦ (om : ℂ) • rotationalDriftVal x (v x) (Dv x)) p μ :=
    lpNorm_le_add_lpNorm_add ((memLp_rotationalDriftVal_truncatedDomain hv hDv).const_smul (om : ℂ))
      (ENNReal.one_le_ofReal.mpr hq)
  rw [lpNorm_const_smul, show (‖Complex.I * (s : ℂ)‖₊ : ℝ) = |s| by
    change ‖Complex.I * (s : ℂ)‖ = |s|; simp] at htri
  have hrhs : lpNorm (fun x ↦ (om : ℂ) • rotationalDriftVal x (v x) (Dv x)) p μ ≤
      om₀ * (lpNorm v p μ + R * lpNorm Dv p μ) := by
    change lpNorm ((om : ℂ) • fun x ↦ rotationalDriftVal x (v x) (Dv x)) p μ ≤ _
    rw [lpNorm_const_smul, show (‖(om : ℂ)‖₊ : ℝ) = om by
      change ‖(om : ℂ)‖ = om; rw [Complex.norm_real, Real.norm_of_nonneg hom0]]
    exact (mul_le_mul_of_nonneg_left (lpNorm_rotationalDriftVal_truncatedDomain_le hR hq hv hDv)
      hom0).trans (mul_le_mul_of_nonneg_right hom
      (add_nonneg lpNorm_nonneg (mul_nonneg hR lpNorm_nonneg)))
  linarith

/-- Lower bound $\|v\|_{L^q(U)} \le \|v\|_{1,q;U}$ for `sobolevW1qNormOn`. -/
theorem lpNorm_le_sobolevW1qNormOn (q : ℝ) (U : Set Euclid3)
    (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) :
    lpNorm v (ENNReal.ofReal q) (volume.restrict U) ≤ sobolevW1qNormOn q U v Dv :=
  le_add_of_nonneg_right lpNorm_nonneg

private lemma integrable_and_integral_mul_norm_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hinv : p⁻¹ + q⁻¹ = (1 : ℝ)⁻¹) {μ : Measure Euclid3}
    {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    {f : Euclid3 → α} {g : Euclid3 → β}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ ∧
      ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ lpNorm f (ENNReal.ofReal p) μ * lpNorm g (ENNReal.ofReal q) μ := by
  have ht : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal 1) :=
    ⟨by rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
      ← ENNReal.ofReal_inv_of_pos zero_lt_one,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp.le) (inv_nonneg.mpr hq.le), hinv]⟩
  have hprod : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ := by
    simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using
      hf.norm.fun_mul hg.norm (hpqr := ht)
  have hhold : lpNorm (fun x ↦ ‖f x‖ * ‖g x‖) (ENNReal.ofReal 1) μ ≤
      lpNorm (fun x ↦ ‖f x‖) (ENNReal.ofReal p) μ *
        lpNorm (fun x ↦ ‖g x‖) (ENNReal.ofReal q) μ := by
    rw [lpNorm, lpNorm, lpNorm, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono
      (ENNReal.mul_ne_top hf.norm.eLpNorm_lt_top.ne hg.norm.eLpNorm_lt_top.ne) ?_
    change eLpNorm ((fun x ↦ ‖f x‖) • fun x ↦ ‖g x‖) _ _ ≤ _
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr zero_lt_one) (hpqr := ht)
  rw [ENNReal.ofReal_one, lpNorm_one_eq_integral_norm hprod.aestronglyMeasurable,
    lpNorm_norm hf.aestronglyMeasurable, lpNorm_norm hg.aestronglyMeasurable] at hhold
  exact ⟨hprod, by simpa only [norm_mul, norm_norm] using hhold⟩

/-- Pointwise Hermitian Cauchy--Schwarz inequality on $\mathbb{C}^3$. -/
theorem norm_sum_mul_conj_vec3_le (a b : Vec3C) :
    ‖∑ j : Fin 3, a j * starRingEnd ℂ (b j)‖ ≤ ‖a‖ * ‖b‖ := by
  rw [show (∑ j : Fin 3, a j * starRingEnd ℂ (b j)) = inner ℂ b a by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp]
  exact (norm_inner_le_norm b a).trans_eq (mul_comm _ _)

/-- Pointwise bilinear Cauchy--Schwarz inequality on $\mathbb{C}^3$. -/
theorem norm_sum_mul_vec3_le (a b : Vec3C) : ‖∑ j : Fin 3, a j * b j‖ ≤ ‖a‖ * ‖b‖ := by
  set c : Vec3C := WithLp.toLp 2 fun j : Fin 3 ↦ starRingEnd ℂ (b j)
  have hsq : ‖c‖ ^ 2 = ‖b‖ ^ 2 := by simp [c, PiLp.norm_sq_eq_of_L2]
  have hc : ‖c‖ = ‖b‖ := by nlinarith [norm_nonneg c, norm_nonneg b]
  simpa [c, hc] using norm_sum_mul_conj_vec3_le a c

private lemma norm_setIntegral_mul_le_lpNorm {q : ℝ} (hq : 1 < q) {U : Set Euclid3}
    {v Φ : Euclid3 → Vec3C} (hv : MemLp v (ENNReal.ofReal q) (volume.restrict U))
    (hΦ : IsSmoothCompactVec3TestOn U Φ)
    (hnorm1 : sobolevW1qNormOn (q / (q - 1)) U Φ (classicalGradVec3C Φ) ≤ 1) :
    ‖∫ x in U, ∑ j : Fin 3, v x j * Φ x j‖ ≤ lpNorm v (ENNReal.ofReal q) (volume.restrict U) := by
  set q' := q / (q - 1)
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq'0 : 0 < q' := div_pos hq0 (sub_pos.mpr hq)
  have hinv : q⁻¹ + q'⁻¹ = (1 : ℝ)⁻¹ := by dsimp [q']; rw [inv_div]; field_simp [hq0.ne']; ring
  obtain ⟨hprod, hhold⟩ := integrable_and_integral_mul_norm_le hq0 hq'0 hinv hv
    (memLp_of_isSmoothCompactVec3TestOn_lp hΦ (ENNReal.ofReal q')).1
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hprod
      (Eventually.of_forall fun x ↦ norm_sum_mul_vec3_le (v x) (Φ x))).trans <| hhold.trans <|
    (mul_le_mul_of_nonneg_left ((lpNorm_le_sobolevW1qNormOn q' U Φ _).trans hnorm1)
      lpNorm_nonneg).trans_eq (mul_one _)

/-- Boundedness above of the dual pairing set in `negSobolevNormOn` ($1 < q < \infty$). -/
theorem bddAbove_negSobolevSet_of_memLp {q : ℝ} (hq : 1 < q) {U : Set Euclid3}
    {v : Euclid3 → Vec3C} (hv : MemLp v (ENNReal.ofReal q) (volume.restrict U)) :
    BddAbove {r : ℝ | ∃ Φ : Euclid3 → Vec3C, IsSmoothCompactVec3TestOn U Φ ∧
      sobolevW1qNormOn (q / (q - 1)) U Φ (classicalGradVec3C Φ) ≤ 1 ∧
      r = ‖∫ x in U, ∑ j : Fin 3, v x j * Φ x j‖} :=
  ⟨lpNorm v (ENNReal.ofReal q) (volume.restrict U), by
    rintro r ⟨Φ, hΦ, hnorm1, rfl⟩; exact norm_setIntegral_mul_le_lpNorm hq hv hΦ hnorm1⟩

/-- Continuous embedding $L^q(U)^3 \hookrightarrow W^{-1,q}(U)^3$ ($1 < q < \infty$). -/
theorem negSobolevNormOn_le_lpNorm {q : ℝ} (hq : 1 < q) {U : Set Euclid3}
    {v : Euclid3 → Vec3C} (hv : MemLp v (ENNReal.ofReal q) (volume.restrict U)) :
    negSobolevNormOn q U v ≤ lpNorm v (ENNReal.ofReal q) (volume.restrict U) :=
  csSup_le ⟨0, 0, isSmoothCompactVec3TestOn_zero U, by simp, by simp⟩
    fun _ ⟨_, hΦ, hnorm1, hr⟩ ↦ hr ▸ norm_setIntegral_mul_le_lpNorm hq hv hΦ hnorm1

/-- Non-degenerate positive witness for `negSobolevNormOn` on any nonempty open $U$ ($q > 1$). -/
theorem exists_negSobolevNormOn_pos {q : ℝ} (hq : 1 < q) {U : Set Euclid3}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ v : Euclid3 → Vec3C, IsSmoothCompactVec3TestOn U v ∧ 0 < negSobolevNormOn q U v := by
  rcases hne with ⟨x₀, hx₀⟩
  obtain ⟨χ, hχ_d, _, hχ_one, hχ_s, hχ_U⟩ :=
    isCompact_singleton.exists_contDiff_cutoff hU (singleton_subset_iff.mpr hx₀)
  have hmk {f : Euclid3 → ℝ} (hf : IsSmoothCompactSupportedOn U f) :
      IsSmoothCompactVec3TestOn U (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
        if j = 0 then (f x : ℂ) else 0) := fun j ↦ by
    fin_cases j
    · exact ⟨by simpa using hf, by simpa using isSmoothCompactSupportedOn_zero U⟩
    all_goals exact ⟨by simpa using isSmoothCompactSupportedOn_zero U,
      by simpa using isSmoothCompactSupportedOn_zero U⟩
  set v : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ if j = 0 then (χ x : ℂ) else 0
  have hv_test : IsSmoothCompactVec3TestOn U v := hmk ⟨hχ_s, hχ_d, hχ_U⟩
  set M := sobolevW1qNormOn (q / (q - 1)) U v (classicalGradVec3C v) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (sobolevW1qNormOn_nonneg _ _ _ _) zero_lt_one
  set Φ : Euclid3 → Vec3C := (M⁻¹ : ℝ) • v
  have hΦ_test : IsSmoothCompactVec3TestOn U Φ :=
    (show Φ = fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
        if j = 0 then ((M⁻¹ * χ x : ℝ) : ℂ) else 0 by
      ext x j; fin_cases j <;> simp [Φ, v, Complex.real_smul]) ▸
    hmk ⟨hχ_s.mul_left, contDiff_const.mul hχ_d,
      fun _ hx ↦ hχ_U (tsupport_mul_subset_right (f := fun _ : Euclid3 ↦ M⁻¹) (g := χ) hx)⟩
  have hΦ_norm : sobolevW1qNormOn (q / (q - 1)) U Φ (classicalGradVec3C Φ) ≤ 1 := by
    have hgrad : classicalGradVec3C Φ = (M⁻¹ : ℝ) • classicalGradVec3C v := by
      ext x ⟨j, k⟩
      have hd (f : Euclid3 → ℝ) (hf : ContDiff ℝ ∞ f) :
          partialDerivReal k (M⁻¹ • f) x = M⁻¹ * partialDerivReal k f x := by
        rw [partialDerivReal_apply, partialDerivReal_apply,
          fderiv_const_smul (hf.differentiable (by simp) x)]; simp
      simp only [Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, classicalGradVec3C_apply,
        show (fun y ↦ (Φ y j).re) = M⁻¹ • fun y ↦ (v y j).re by ext y; simp [Φ],
        show (fun y ↦ (Φ y j).im) = M⁻¹ • fun y ↦ (v y j).im by ext y; simp [Φ],
        hd _ (hv_test j).1.2.1, hd _ (hv_test j).2.2.1, Complex.ofReal_mul]; ring
    rw [sobolevW1qNormOn_def, hgrad, show Φ = (M⁻¹ : ℝ) • v from rfl,
      lpNorm_const_smul, lpNorm_const_smul, Real.nnNorm_of_nonneg (inv_nonneg.mpr hM_pos.le),
      NNReal.coe_mk, ← mul_add, ← sobolevW1qNormOn_def, inv_mul_le_iff₀ hM_pos, mul_one]
    exact le_add_of_nonneg_right zero_le_one
  have hint_pos : 0 < ∫ x in U, χ x ^ 2 := by
    have hcont_sq : Continuous (fun x ↦ χ x ^ 2) := hχ_d.continuous.pow 2
    refine (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hcont_sq.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hχ_s.isCompact fun x hx ↦
          subset_tsupport χ (by simpa [Function.mem_support] using hx))).integrableOn).mpr ?_
    obtain ⟨δ, hδ, hball_U⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    obtain ⟨ε, hε, hball_pos⟩ := Metric.eventually_nhds_iff_ball.mp
      (hcont_sq.continuousAt.eventually
        (lt_mem_nhds (show 0 < χ x₀ ^ 2 by rw [interior_subset (hχ_one rfl)]; norm_num)))
    exact (measure_ball_pos volume x₀ (lt_min hδ hε)).trans_le (measure_mono fun x hx ↦
      ⟨(hball_pos x (ball_subset_ball (min_le_right δ ε) hx)).ne',
        hball_U (ball_subset_ball (min_le_left δ ε) hx)⟩)
  refine ⟨v, hv_test, (mul_pos (inv_pos.mpr hM_pos) hint_pos).trans_le
    (le_csSup (bddAbove_negSobolevSet_of_memLp hq
      (memLp_of_isSmoothCompactVec3TestOn_lp hv_test (ENNReal.ofReal q)).1)
      ⟨Φ, hΦ_test, hΦ_norm, Eq.symm ?_⟩)⟩
  rw [show (fun x ↦ ∑ j : Fin 3, v x j * Φ x j) = fun x ↦ ((M⁻¹ * χ x ^ 2 : ℝ) : ℂ) by
      ext x; rw [Fin.sum_univ_three]; simp [Φ, v, sq]; ring,
    show ∫ x in U, ((M⁻¹ * χ x ^ 2 : ℝ) : ℂ) = ((∫ x in U, M⁻¹ * χ x ^ 2 : ℝ) : ℂ) from
      integral_ofReal,
    Complex.norm_real, integral_const_mul,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hM_pos.le) hint_pos.le)]

private lemma integrable_complex_mul_of_locallyIntegrableOn {U : Set Euclid3}
    {f : Euclid3 → ℂ} {ψ : Euclid3 → ℝ}
    (hre : LocallyIntegrableOn (fun x ↦ (f x).re) U volume)
    (him : LocallyIntegrableOn (fun x ↦ (f x).im) U volume)
    (hψ : IsSmoothCompactSupportedOn U ψ) :
    Integrable (fun x ↦ f x * (ψ x : ℂ)) (volume.restrict U) := by
  rw [show (fun x ↦ f x * (ψ x : ℂ)) =
      fun x ↦ (((f x).re * ψ x : ℝ) : ℂ) + Complex.I * (((f x).im * ψ x : ℝ) : ℂ) by
    ext x; apply Complex.ext <;> simp]
  exact (Complex.ofRealCLM.integrable_comp (hre.integrable_smul_right_of_hasCompactSupport
    hψ.2.1.continuous.continuousOn hψ.1 hψ.2.2).integrableOn).add
    ((Complex.ofRealCLM.integrable_comp (him.integrable_smul_right_of_hasCompactSupport
      hψ.2.1.continuous.continuousOn hψ.1 hψ.2.2).integrableOn).const_mul Complex.I)

/-- Weak divergence-freeness on an open set $U \subseteq \mathbb{R}^3$ implies
$\mathrm{div}(Dv) = 0$ almost everywhere on $U$. -/
theorem divOfGrad_ae_eq_zero_of_weak_div_zero {U : Set Euclid3} (hU : IsOpen U)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} (hgrad : HasWeakSpatialGradVec U v Dv)
    (hdiv : ∀ ψ : Euclid3 → ℝ, IsSmoothCompactSupportedOn U ψ →
      ∫ x in U, ∑ k : Fin 3, v x k * (partialDerivReal k ψ x : ℂ) = 0) :
    ∀ᵐ x ∂(volume.restrict U), divOfGrad (Dv x) = 0 := by
  have hloc_re : LocallyIntegrableOn (fun x ↦ (divOfGrad (Dv x)).re) U volume := by
    convert ((hgrad 0 0).1.2.1.add (hgrad 1 1).1.2.1).add (hgrad 2 2).1.2.1 using 1
    ext x; simp [divOfGrad_def, Fin.sum_univ_three, add_assoc]
  have hloc_im : LocallyIntegrableOn (fun x ↦ (divOfGrad (Dv x)).im) U volume := by
    convert ((hgrad 0 0).2.2.1.add (hgrad 1 1).2.2.1).add (hgrad 2 2).2.2.1 using 1
    ext x; simp [divOfGrad_def, Fin.sum_univ_three, add_assoc]
  have hint_c (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn U ψ) :
      ∫ x in U, divOfGrad (Dv x) * (ψ x : ℂ) = 0 := by
    rw [show ∫ x in U, divOfGrad (Dv x) * (ψ x : ℂ) =
        ∑ k : Fin 3, ∫ x in U, Dv x (k, k) * (ψ x : ℂ) by
        simp only [divOfGrad_def, Finset.sum_mul]
        exact integral_finsetSum Finset.univ fun k _ ↦
          integrable_complex_mul_of_locallyIntegrableOn (hgrad k k).1.2.1 (hgrad k k).2.2.1 hψ,
      Finset.sum_congr rfl fun k _ ↦
        (neg_eq_iff_eq_neg.mpr (setIntegral_ibp_unit (hgrad k k) hψ)).symm,
      Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun k _ ↦
        integrable_complex_mul_of_locallyIntegrableOn
          (hgrad k k).1.1 (hgrad k k).2.1 (hψ.partialDerivReal k), hdiv ψ hψ, neg_zero]
  have hae_real {f : Euclid3 → ℝ} (hf : LocallyIntegrableOn f U volume)
      (h0 : ∀ ψ : Euclid3 → ℝ, IsSmoothCompactSupportedOn U ψ → ∫ x in U, f x * ψ x = 0) :
      f =ᵐ[volume.restrict U] 0 :=
    (ae_restrict_iff' hU.measurableSet).mpr
      (hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf fun φ hφ_cd hφ_cs hφ_sub ↦ by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφ_sub hm)]]
        simpa only [smul_eq_mul, mul_comm] using h0 φ ⟨hφ_cs, hφ_cd, hφ_sub⟩)
  have hc_int (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn U ψ) :=
    integrable_complex_mul_of_locallyIntegrableOn hloc_re hloc_im hψ
  filter_upwards [hae_real hloc_re fun ψ hψ ↦ by
      simpa using (Complex.reCLM.integral_comp_comm (hc_int ψ hψ)).trans
        (congrArg Complex.re (hint_c ψ hψ)),
    hae_real hloc_im fun ψ hψ ↦ by
      simpa using (Complex.imCLM.integral_comp_comm (hc_int ψ hψ)).trans
        (congrArg Complex.im (hint_c ψ hψ))] with x hx_re hx_im
  exact Complex.ext hx_re hx_im

private lemma memLp_piLp_apply {ι : Type*} [Fintype ι] {μ : Measure Euclid3} {p : ℝ≥0∞}
    {F : Euclid3 → EuclideanSpace ℂ ι} (hF : MemLp F p μ) (i : ι) :
    MemLp (fun x ↦ F x i) p μ :=
  hF.norm.mono' ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hF.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (F x) i)

private lemma memLp_mul_ofReal_of_hasCompactSupport {μ : Measure Euclid3} {p : ℝ≥0∞}
    {f : Euclid3 → ℂ} {ψ : Euclid3 → ℝ} (hf : MemLp f p μ)
    (hψ_supp : HasCompactSupport ψ) (hψ_cont : Continuous ψ) :
    MemLp (fun x ↦ f x * (ψ x : ℂ)) p μ := by
  have hψc : Continuous fun x ↦ (ψ x : ℂ) := Complex.continuous_ofReal.comp hψ_cont
  obtain ⟨C, hC⟩ := (hψ_supp.comp_left Complex.ofReal_zero).exists_bound_of_continuous hψc
  exact (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hψc.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

/-- Zero Dirichlet trace ($1 < q < \infty$) combined with $\mathrm{div}(Dv) = 0$ a.e. on
$\Omega_R$ implies $\int_{\Omega_R} \sum_{k=0}^2 v_k\,\partial_k\varphi\,dx = 0$ for every
$\varphi \in C_c^\infty(B(0, R); \mathbb{R})$. -/
theorem setIntegral_sum_mul_partialDeriv_eq_zero_of_hasZeroDirichletTraceOn
    {Ω : Set Euclid3} {q R : ℝ} (hq : 1 < q) (hR : 0 < R)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (htrace : HasZeroDirichletTraceOn Ω q v Dv)
    (hdiv : ∀ᵐ x ∂(volume.restrict (truncatedDomain Ω R)), divOfGrad (Dv x) = 0)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn (ball 0 R) φ) :
    ∫ x in truncatedDomain Ω R, ∑ k : Fin 3, v x k * (partialDerivReal k φ x : ℂ) = 0 := by
  set ΩR := truncatedDomain Ω R; set μ := volume.restrict ΩR; set q' := q / (q - 1)
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact volume_truncatedDomain_lt_top Ω R⟩
  obtain ⟨hv_mem, hDv_mem, happrox⟩ := htrace R hR
  obtain ⟨Φseq, hΦ_test, hlim⟩ := happrox φ hφ
  set G : ℕ → Euclid3 → Mat3C := fun n x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
    v x p.1 * (partialDerivReal p.2 φ x : ℂ) + (φ x : ℂ) * Dv x p -
      classicalGradVec3C (Φseq n) x p
  have hG_lim : Tendsto (fun n ↦ lpNorm (G n) (ENNReal.ofReal q) μ) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun _ ↦ le_add_of_nonneg_left lpNorm_nonneg) hlim
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq'0 : 0 < q' := div_pos hq0 (sub_pos.mpr hq)
  have hinv : q⁻¹ + q'⁻¹ = (1 : ℝ)⁻¹ := by dsimp [q']; rw [inv_div]; field_simp [hq0.ne']; ring
  have hq_ge1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  have hv_mem_q (j l : Fin 3) := memLp_mul_ofReal_of_hasCompactSupport
    (memLp_piLp_apply hv_mem j) (hφ.partialDerivReal l).1 (hφ.partialDerivReal l).2.1.continuous
  have hDv_mem_q (j l : Fin 3) : MemLp (fun x ↦ (φ x : ℂ) * Dv x (j, l)) (ENNReal.ofReal q) μ := by
    simpa only [mul_comm] using memLp_mul_ofReal_of_hasCompactSupport
      (memLp_piLp_apply (μ := μ) hDv_mem (j, l)) hφ.1 hφ.2.1.continuous
  have hΦ_mem_q (n : ℕ) (j l : Fin 3) := memLp_piLp_apply
    (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_test n) (ENNReal.ofReal q) (U := ΩR)).2.1 (j, l)
  have hG_entry_mem (n : ℕ) (j l : Fin 3) : MemLp (fun x ↦ G n x (j, l)) (ENNReal.ofReal q) μ :=
    ((hv_mem_q j l).add (hDv_mem_q j l)).sub (hΦ_mem_q n j l)
  have hG_mem (n : ℕ) : MemLp (G n) (ENNReal.ofReal q) μ :=
    (memLp_finsetSum (Finset.univ : Finset (Fin 3 × Fin 3))
      fun p _ ↦ (hG_entry_mem n p.1 p.2).norm).mono'
      ((PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
        (aestronglyMeasurable_iff_aemeasurable.mpr (AEMeasurable.of_eval fun p ↦
          (hG_entry_mem n p.1 p.2).aestronglyMeasurable.aemeasurable)))
      (Eventually.of_forall fun x ↦ by
        have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          fun (p : Fin 3 × Fin 3) _ ↦ norm_nonneg (G n x p)
        rw [← PiLp.norm_sq_eq_of_L2] at hsq
        nlinarith [norm_nonneg (G n x),
          Finset.sum_nonneg (s := Finset.univ) fun (p : Fin 3 × Fin 3) _ ↦ norm_nonneg (G n x p)])
  have hΦ_zero (n : ℕ) (k : Fin 3) : ∫ x, classicalGradVec3C (Φseq n) x (k, k) ∂μ = 0 := by
    have hpart {f : Euclid3 → ℝ} (hf : IsSmoothCompactSupportedOn ΩR f) :
        Integrable (fun x ↦ (partialDerivReal k f x : ℂ)) μ ∧
          ∫ x, (partialDerivReal k f x : ℂ) ∂μ = 0 :=
      ⟨Complex.ofRealCLM.integrable_comp (((hf.partialDerivReal k).2.1.continuous
          |>.integrable_of_hasCompactSupport (hf.partialDerivReal k).1).integrableOn), by
        rw [show (∫ x, (partialDerivReal k f x : ℂ) ∂μ) =
          ((∫ x, partialDerivReal k f x ∂μ : ℝ) : ℂ) from integral_ofReal,
          setIntegral_partialDeriv_eq_zero_of_isSmoothCompactSupportedOn hf k]; simp⟩
    obtain ⟨hre, hzr⟩ := hpart ((hΦ_test n) k).1; obtain ⟨him, hzi⟩ := hpart ((hΦ_test n) k).2
    rw [show (fun x ↦ classicalGradVec3C (Φseq n) x (k, k)) =
        fun x ↦ (partialDerivReal k (fun y ↦ (Φseq n y k).re) x : ℂ) +
          Complex.I * (partialDerivReal k (fun y ↦ (Φseq n y k).im) x : ℂ) by
        ext x; simp [classicalGradVec3C_apply],
      integral_add hre (him.const_mul Complex.I), integral_const_mul, hzr, hzi]; simp
  set I₀ : ℂ := ∫ x, ∑ k : Fin 3, v x k * (partialDerivReal k φ x : ℂ) ∂μ
  have htr_eq (n : ℕ) : ∫ x, ∑ k : Fin 3, G n x (k, k) ∂μ = I₀ := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hG_entry_mem n k k).integrable hq_ge1,
      Finset.sum_congr rfl fun k _ ↦ show ∫ x, G n x (k, k) ∂μ =
          ∫ x, v x k * (partialDerivReal k φ x : ℂ) ∂μ + ∫ x, (φ x : ℂ) * Dv x (k, k) ∂μ by
        have hi1 := (hv_mem_q k k).integrable hq_ge1; have hi2 := (hDv_mem_q k k).integrable hq_ge1
        rw [show ∫ x, G n x (k, k) ∂μ =
            ∫ x, (v x k * (partialDerivReal k φ x : ℂ) + (φ x : ℂ) * Dv x (k, k)) ∂μ -
              ∫ x, classicalGradVec3C (Φseq n) x (k, k) ∂μ from
            integral_sub (hi1.add hi2) ((hΦ_mem_q n k k).integrable hq_ge1),
          integral_add hi1 hi2, hΦ_zero n k, sub_zero],
      Finset.sum_add_distrib,
      ← integral_finsetSum Finset.univ fun k _ ↦ (hv_mem_q k k).integrable hq_ge1,
      ← integral_finsetSum Finset.univ fun k _ ↦ (hDv_mem_q k k).integrable hq_ge1,
      integral_eq_zero_of_ae (hdiv.mono fun x hx ↦ show ∑ k : Fin 3, (φ x : ℂ) * Dv x (k, k) = 0 by
        rw [← Finset.mul_sum]; exact mul_eq_zero_of_right _ hx), add_zero]
  have h1_mem : MemLp (fun _ : Euclid3 ↦ (1 : ℝ)) (ENNReal.ofReal q') μ := memLp_const 1
  set C₁ : ℝ := (3 : ℝ) * lpNorm (fun _ : Euclid3 ↦ (1 : ℝ)) (ENNReal.ofReal q') μ
  have hnorm_le (n : ℕ) : ‖I₀‖ ≤ C₁ * lpNorm (G n) (ENNReal.ofReal q) μ := by
    rw [← htr_eq n, integral_finsetSum Finset.univ fun k _ ↦ (hG_entry_mem n k k).integrable hq_ge1]
    refine (norm_sum_le Finset.univ _).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ lpNorm (fun _ : Euclid3 ↦ (1 : ℝ)) (ENNReal.ofReal q') μ *
          lpNorm (G n) (ENNReal.ofReal q) μ) fun k _ ↦ ?_).trans_eq (by simp [C₁, mul_assoc])
    have hGk := hG_entry_mem n k k
    obtain ⟨_, hhold⟩ := integrable_and_integral_mul_norm_le hq0 hq'0 hinv hGk h1_mem
    simp only [norm_one, mul_one] at hhold
    exact (norm_integral_le_integral_norm _).trans <| hhold.trans <|
      (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (hG_mem n).eLpNorm_ne_top
        (eLpNorm_mono_ae hGk.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (G n x) (k, k))))
        lpNorm_nonneg).trans_eq (mul_comm _ _)
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds
    (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le (by simpa using hG_lim.const_mul C₁)))

/-- Zero Dirichlet trace and weak divergence-freeness imply flux vanishing on $\Omega_R$. -/
theorem setIntegral_sum_mul_partialDeriv_eq_zero_of_trace_and_weak_div
    {Ω : Set Euclid3} (hΩ : IsOpen Ω) {q R : ℝ} (hq : 1 < q) (hR : 0 < R)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (htrace : HasZeroDirichletTraceOn Ω q v Dv) (hgrad : HasWeakSpatialGradVec Ω v Dv)
    (hdiv : ∀ ψ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω ψ →
      ∫ x in Ω, ∑ k : Fin 3, v x k * (partialDerivReal k ψ x : ℂ) = 0)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn (ball 0 R) φ) :
    ∫ x in truncatedDomain Ω R, ∑ k : Fin 3, v x k * (partialDerivReal k φ x : ℂ) = 0 :=
  setIntegral_sum_mul_partialDeriv_eq_zero_of_hasZeroDirichletTraceOn hq hR htrace
    (ae_restrict_of_ae_restrict_of_subset (truncatedDomain_subset Ω R)
      (divOfGrad_ae_eq_zero_of_weak_div_zero hΩ hgrad hdiv)) hφ

/-- Hölder bound on real-part Hermitian pairings ($p_1, p_2 > 0$, $p_1^{-1} + p_2^{-1} = 1$). -/
theorem abs_integral_re_dot_conj_le {μ : Measure Euclid3} {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hinv : p₁⁻¹ + p₂⁻¹ = (1 : ℝ)⁻¹)
    {a b : Euclid3 → Vec3C} (ha : MemLp a (ENNReal.ofReal p₁) μ)
    (hb : MemLp b (ENNReal.ofReal p₂) μ) :
    |∫ x, (∑ j : Fin 3, a x j * starRingEnd ℂ (b x j)).re ∂μ| ≤
      lpNorm a (ENNReal.ofReal p₁) μ * lpNorm b (ENNReal.ofReal p₂) μ := by
  obtain ⟨hprod, hhold⟩ := integrable_and_integral_mul_norm_le hp₁ hp₂ hinv ha hb
  exact (Real.norm_eq_abs _).symm.trans_le <| (norm_integral_le_integral_norm _).trans <|
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hprod
      (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le
        ((Complex.abs_re_le_norm _).trans (norm_sum_mul_conj_vec3_le (a x) (b x))))).trans hhold

/-- Pure real algebraic Young-inequality closure for invading-domain energy estimates. -/
theorem young_oseen_proj_bound {X A G2 G65 om lam C_rot C_H C_Sob : ℝ}
    (hA : 0 ≤ A) (hG2 : 0 ≤ G2) (hG65 : 0 ≤ G65)
    (hom : 0 ≤ om) (hCrot : 0 ≤ C_rot) (hCH : 0 ≤ C_H) (hCSob : 0 ≤ C_Sob)
    (hA_le : A ≤ C_Sob * G65)
    (hX_sq : X ^ 2 ≤ om * (C_rot * A * (C_H * (X + A) + A)) + lam * (A * X) + G2 * X) :
    C_H * (X + A) ≤
      C_H * ((((om * C_rot * C_H + lam) ^ 2 + om * C_rot * (C_H + 1) + 1) + 1) * C_Sob + 2) *
        (G65 + G2) := by
  set K₀ : ℝ := (om * C_rot * C_H + lam) ^ 2 + om * C_rot * (C_H + 1); set K₁ : ℝ := K₀ + 1
  have hK₀ : 0 ≤ K₀ := by positivity
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hhalf : X ^ 2 / 2 ≤ K₀ * A ^ 2 + G2 ^ 2 := by
    nlinarith [sq_nonneg (X / 2 - (om * C_rot * C_H + lam) * A), sq_nonneg (X / 2 - G2)]
  have hX_le : X ≤ K₁ * A + 2 * G2 := by
    have : 2 * K₀ ≤ K₁ ^ 2 := by dsimp [K₁]; nlinarith
    nlinarith [mul_nonneg (mul_nonneg hK₁ hA) hG2,
      add_nonneg (mul_nonneg hK₁ hA) (mul_nonneg zero_le_two hG2)]
  have hm : (K₁ + 1) * A ≤ (K₁ + 1) * C_Sob * G65 := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hA_le (by positivity : 0 ≤ K₁ + 1)
  exact (mul_le_mul_of_nonneg_left (by nlinarith [show 0 ≤ (K₁ + 1) * C_Sob * G2 by positivity] :
    X + A ≤ ((K₁ + 1) * C_Sob + 2) * (G65 + G2)) hCH).trans_eq (by ring)

end LocalBoundsDualityAndEnergyHelpers

/-! ### Positive and Negative Non-Degeneracy Witnesses -/

section Witnesses

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

private lemma curlBumpVec3_not_ae_zero {Ω : Set Euclid3} {χ : Euclid3 → ℝ}
    (hd2 : ¬ (partialDerivReal 2 χ =ᵐ[volume.restrict Ω] 0)) :
    ¬ (curlBumpVec3 χ =ᵐ[volume.restrict Ω] 0) :=
  fun hae ↦ hd2 (hae.mono fun _ hx ↦ Complex.ofReal_eq_zero.mp
    (by simpa using congrArg (fun v : Vec3C ↦ v 1) hx))

/-- Positive solenoidal witness for `MemResolventVelSpace` on any nonempty open $\Omega$. -/
theorem exists_not_ae_zero_memResolventVelSpace {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) (q lam om s : ℝ) :
    ∃ (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) (D2v : Euclid3 → Hess3C),
      ¬ (v =ᵐ[volume.restrict Ω] 0) ∧ MemResolventVelSpace Ω q lam om s v Dv D2v := by
  obtain ⟨χ, hχ, _, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hΩ hne
  exact ⟨curlBumpVec3 χ, classicalGradVec3C (curlBumpVec3 χ), classicalHessVec3C (curlBumpVec3 χ),
    curlBumpVec3_not_ae_zero (hd_ne 2),
    memResolventVelSpace_of_isSmoothCompactVec3TestOn q lam om s
      (isSmoothCompactVec3TestOn_curlBumpVec3 hχ)⟩

/-- Positive solenoidal witness for `HasZeroDirichletTraceOn` on any nonempty open $\Omega$. -/
theorem exists_not_ae_zero_hasZeroDirichletTraceOn {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) (q : ℝ) :
    ∃ (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C),
      ¬ (v =ᵐ[volume.restrict Ω] 0) ∧ HasZeroDirichletTraceOn Ω q v Dv :=
  let ⟨v, Dv, _, hnz, hmem⟩ := exists_not_ae_zero_memResolventVelSpace hΩ hne q 0 0 0
  ⟨v, Dv, hnz, hmem.hasZeroDirichletTraceOn⟩

/-- Negative witness ($q > 1$): $v \equiv e_0$, $Dv = 0$ on $B(0, 1)$ fails zero Dirichlet trace. -/
theorem not_hasZeroDirichletTraceOn_const_nonzero_ball {q : ℝ} (hq : 1 < q) :
    ¬ HasZeroDirichletTraceOn (ball (0 : Euclid3) 1) q (fun _ ↦ EuclideanSpace.single 0 1) 0 := by
  intro htr
  obtain ⟨χ, hχ_d, _, hχ_one, hχ_s, hχ_sub⟩ :=
    (isCompact_closedBall (0 : Euclid3) 1).exists_contDiff_cutoff
      (isOpen_ball (x := (0 : Euclid3)) (ε := 2)) (closedBall_subset_ball one_lt_two)
  let φ : Euclid3 → ℝ := fun x ↦ x 0 * χ x
  have hzero := setIntegral_sum_mul_partialDeriv_eq_zero_of_hasZeroDirichletTraceOn (φ := φ)
    hq zero_lt_two htr (Eventually.of_forall fun _ ↦ divOfGrad_zero)
    ⟨hχ_s.mul_left, ((EuclideanSpace.proj (0 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff).mul hχ_d,
      tsupport_mul_subset_right.trans hχ_sub⟩
  rw [truncatedDomain_def, inter_eq_left.mpr (ball_subset_ball one_le_two)] at hzero
  have hd_one : ∀ x ∈ ball (0 : Euclid3) 1, partialDerivReal 0 φ x = 1 := fun x hx ↦ by
    have hnhds : φ =ᶠ[𝓝 x] (EuclideanSpace.proj (0 : Fin 3) : Euclid3 →L[ℝ] ℝ) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp (hχ_one (ball_subset_closedBall hx))] with y hy
      simp only [φ, mem_preimage, mem_singleton_iff] at hy ⊢; simp [hy]
    rw [partialDerivReal_apply, hnhds.fderiv_eq, ContinuousLinearMap.fderiv]; simp
  rw [setIntegral_congr_fun isOpen_ball.measurableSet fun x hx ↦ show _ = (1 : ℂ) by
      rw [Fin.sum_univ_three]
      simp only [PiLp.single_apply, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, add_zero,
        hd_one x hx, Complex.ofReal_one],
    show ∫ _x in ball (0 : Euclid3) 1, (1 : ℂ) =
      ((volume (ball (0 : Euclid3) 1)).toReal : ℂ) by simp [Measure.real],
    Complex.ofReal_eq_zero] at hzero
  exact (ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne'
    measure_ball_lt_top.ne).ne' hzero

/-- Negative witness ($1 < q < 2$): $v \equiv e_0$ fails `MemResolventVelSpace` outside $B_1$. -/
theorem not_memResolventVelSpace_const_e1 {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (lam om s : ℝ) :
    ¬ MemResolventVelSpace (closedBall (0 : Euclid3) 1)ᶜ q lam om s
        (fun _ ↦ EuclideanSpace.single 0 1) 0 0 := fun hmem ↦
  one_ne_zero (by
    simpa using congrArg (fun w : Vec3C ↦ w 0) (eq_zero_of_ae_eq_const_of_memLp_exterior (by omega)
      (isExteriorOpenSet_compl_closedBall zero_le_one)
      (ENNReal.ofReal_pos.mpr (div_pos (by linarith) (by linarith) : 0 < 2 * q / (2 - q))).ne'
      ENNReal.ofReal_ne_top hmem.2.2.2.2.2.2.2 EventuallyEq.rfl) : (1 : ℂ) = 0)

/-- Positive witness for `MemResolventPresSpace` on any nonempty open $\Omega$. -/
theorem exists_not_ae_zero_memResolventPresSpace {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) (q : ℝ) :
    ∃ (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C),
      ¬ (p =ᵐ[volume.restrict Ω] 0) ∧ MemResolventPresSpace Ω q p Dp := by
  obtain ⟨χ, hχ, hχ_ne, _⟩ := exists_smoothBump_partialDeriv_not_ae_zero hΩ hne
  exact ⟨fun x ↦ (χ x : ℂ), classicalGradScalar3C (fun x ↦ (χ x : ℂ)),
    fun hae ↦ hχ_ne (hae.mono fun _ hx ↦ Complex.ofReal_eq_zero.mp hx),
    memResolventPresSpace_of_isSmoothCompactComplexTestOn q
      ⟨by simpa using hχ, by simpa using isSmoothCompactSupportedOn_zero Ω⟩⟩

/-- Negative witness ($1 < q < 3$): $p \equiv 1$ fails `MemResolventPresSpace` outside $B_1$. -/
theorem not_memResolventPresSpace_const_one {q : ℝ} (hq1 : 1 < q) (hq3 : q < 3) :
    ¬ MemResolventPresSpace (closedBall (0 : Euclid3) 1)ᶜ q (fun _ ↦ 1) 0 := fun hmem ↦
  one_ne_zero (eq_zero_of_ae_eq_const_of_memLp_exterior (by omega)
    (isExteriorOpenSet_compl_closedBall zero_le_one)
    (ENNReal.ofReal_pos.mpr (div_pos (by linarith) (by linarith) : 0 < 3 * q / (3 - q))).ne'
    ENNReal.ofReal_ne_top hmem.2.2 EventuallyEq.rfl)

/-- Positive solenoidal witness for `IsDistributionalOseenResolventOn` on nonempty open $\Omega$. -/
theorem exists_not_ae_zero_isDistributionalOseenResolventOn {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) (lam om s : ℝ) :
    ∃ (g v : Euclid3 → Vec3C) (p : Euclid3 → ℂ),
      ¬ (v =ᵐ[volume.restrict Ω] 0) ∧ ¬ (p =ᵐ[volume.restrict Ω] 0) ∧
      IsDistributionalOseenResolventOn Ω lam om s g v p := by
  obtain ⟨χ, hχ, hχ_ne, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hΩ hne
  exact ⟨_, curlBumpVec3 χ, fun x ↦ (χ x : ℂ), curlBumpVec3_not_ae_zero (hd_ne 2),
    fun hae ↦ hχ_ne (hae.mono fun _ hx ↦ Complex.ofReal_eq_zero.mp hx),
    isDistributionalOseenResolventOn_of_smooth_solenoidal hΩ lam om s
      (isSmoothCompactVec3TestOn_curlBumpVec3 hχ) (divOfGrad_classicalGrad_curlBumpVec3 hχ.2.1)
      ⟨by simpa using hχ, by simpa using isSmoothCompactSupportedOn_zero Ω⟩⟩

/-- Negative witness: $(0, 0)$ fails `IsDistributionalOseenResolventOn` with $g \equiv e_0$. -/
theorem not_isDistributionalOseenResolventOn_zero_nonzero_forcing {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) (lam om s : ℝ) :
    ¬ IsDistributionalOseenResolventOn Ω lam om s (fun _ ↦ EuclideanSpace.single 0 1) 0 0 := by
  intro hsol
  obtain ⟨χ, hχ, hpos⟩ := exists_cutoff_pos_integral hΩ hne
  let Φ : Euclid3 → Fin 3 → ℝ := fun x j ↦ if j = 0 then χ x else 0
  have heq := hsol.2.2.2.2 Φ fun j ↦ by
    fin_cases j <;> first | simpa [Φ] using hχ | simpa [Φ] using isSmoothCompactSupportedOn_zero Ω
  simp only [Pi.zero_apply, WithLp.ofLp_zero, zero_mul, Finset.sum_const_zero, sub_zero,
    integral_zero] at heq
  simp_rw [show ∀ x : Euclid3, ∑ j : Fin 3,
      (EuclideanSpace.single (0 : Fin 3) (1 : ℂ) : Vec3C) j * (Φ x j : ℂ) = (χ x : ℂ) from
    fun x ↦ by rw [Fin.sum_univ_three]; simp [Φ]] at heq
  exact (Complex.ofReal_eq_zero.mp
    ((show ∫ x in Ω, (χ x : ℂ) = ((∫ x in Ω, χ x : ℝ) : ℂ) from integral_ofReal).symm.trans
      heq.symm)).not_gt hpos

/-- Positive solenoidal witness for `IsDirichletStokesResolventOn` on any nonempty open $D$. -/
theorem exists_not_ae_zero_isDirichletStokesResolventOn {D : Set Euclid3} (hD : IsOpen D)
    (hne : D.Nonempty) (q s : ℝ) :
    ∃ (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
      (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
      ¬ (u =ᵐ[volume.restrict D] 0) ∧ ¬ (pi =ᵐ[volume.restrict D] 0) ∧
      IsDirichletStokesResolventOn D q s F u Du D2u pi Dpi := by
  obtain ⟨χ, hχ, hχ_ne, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hD hne
  have hu := isSmoothCompactVec3TestOn_curlBumpVec3 hχ
  have hpi : IsSmoothCompactComplexTestOn D (fun x ↦ (χ x : ℂ)) :=
    ⟨by simpa using hχ, by simpa using isSmoothCompactSupportedOn_zero D⟩
  exact ⟨_, curlBumpVec3 χ, classicalGradVec3C (curlBumpVec3 χ),
    classicalHessVec3C (curlBumpVec3 χ), fun x ↦ (χ x : ℂ),
    classicalGradScalar3C (fun x ↦ (χ x : ℂ)), curlBumpVec3_not_ae_zero (hd_ne 2),
    fun hae ↦ hχ_ne (hae.mono fun _ hx ↦ Complex.ofReal_eq_zero.mp hx),
    isDistributionalOseenResolventOn_of_smooth_solenoidal hD 0 0 s hu
      (divOfGrad_classicalGrad_curlBumpVec3 hχ.2.1) hpi,
    hasZeroDirichletTraceOn_of_isSmoothCompactVec3TestOn q hu,
    hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn hu,
    (memResolventPresSpace_of_isSmoothCompactComplexTestOn q hpi).1⟩

/-- Negative witness for `IsDirichletStokesResolventOn` on any nonempty open $D$. -/
theorem not_isDirichletStokesResolventOn_zero_nonzero_forcing {D : Set Euclid3} (hD : IsOpen D)
    (hne : D.Nonempty) (q s : ℝ) :
    ¬ IsDirichletStokesResolventOn D q s (fun _ ↦ EuclideanSpace.single 0 1) 0 0 0 0 0 :=
  fun h ↦ not_isDistributionalOseenResolventOn_zero_nonzero_forcing hD hne 0 0 s h.1

end Witnesses

end TauCeti.PDE
