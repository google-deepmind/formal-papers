/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Probability.Concentration.SpecialUnitaryLie
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Bakry–Émery Curvature-Dimension Inequality on the Special Unitary Group

This module defines the left-invariant directional derivatives, carré du champ $\Gamma$, Casimir
Laplacian $L$, and iterated carré du champ $\Gamma_2$ on `Matrix.specialUnitaryGroup (Fin m) ℂ`,
proves the Bakry–Émery curvature-dimension inequality $\Gamma_2(f) \ge \frac{m}{2} \Gamma(f, f)$,
and establishes Haar integration by parts for functions smooth on neighborhoods of $\mathsf{SU}(m)$.

## Main definitions

* `PaperLib.Probability.suDirDeriv`: left-invariant directional derivative $(D_X f)(U)$.
* `PaperLib.Probability.suGamma`: carré du champ $\Gamma(f, g)(U) = \sum_a (D_{E_a} f)(D_{E_a} g)$.
* `PaperLib.Probability.suLaplacian`: Casimir Laplacian $(L f)(U) = \sum_a (D_{E_a}^2 f)(U)$.
* `PaperLib.Probability.suGamma2`: iterated carré du champ
  $\Gamma_2(f) = \frac{1}{2} L(\Gamma(f, f)) - \Gamma(f, L f)$.

## Main results

* `PaperLib.Probability.suGamma2_ge_half_card_mul_suGamma`: the Bakry–Émery curvature-dimension
  bound $\Gamma_2(f)(U) \ge \frac{m}{2} \Gamma(f, f)(U)$ for every $C^3$ function $f$ near $U$.
* `PaperLib.Probability.integral_suLaplacian_mul`: Haar integration by parts
  $\int_{\mathsf{SU}(m)} (L f) g \, \mathrm{d}\mu = -\int_{\mathsf{SU}(m)} \Gamma(f, g) \,
  \mathrm{d}\mu$.
* `PaperLib.Probability.integral_suLaplacian_symm`: symmetry of the Casimir Laplacian in
  $L^2(\mathsf{SU}(m), \mu)$.

## References

* D. Bakry and M. Émery (1985), *Diffusions hypercontractives*, Séminaire de probabilités XIX,
  Lecture Notes in Mathematics 1123, Springer, pp. 177–206, doi:10.1007/BFb0075847.
* E. S. Meckes (2019), *The Random Matrix Theory of the Classical Compact Groups*, Cambridge Tracts
  in Mathematics 218, Cambridge University Press, Chapter 5, doi:10.1017/9781108303453.
* Shima Bab Hadiashar, Ashwin Nayak, *On the Entanglement Cost of One-Shot Compression*,
  arXiv:1905.02110 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Probability

open Matrix MeasureTheory
open scoped ComplexOrder ENNReal

/-! ### Left-Invariant Derivatives, $\Gamma$, Laplacian $L$, and $\Gamma_2 \ge \frac{m}{2}\Gamma$ -/

/-- Left-invariant directional derivative `(D_X f)(U)` computed via the Frobenius Euclidean
coordinates `suFrobEquiv m`. -/
noncomputable def suDirDeriv {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (f : Matrix (Fin m) (Fin m) ℂ → ℝ) (U : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  fderiv ℝ (f ∘ (suFrobEquiv m).symm) (suFrobEquiv m U) (suFrobEquiv m (U * X))

/-- Carré du champ operator `Γ(f, g)(U) = ∑ a, (D_{E_a} f)(U) * (D_{E_a} g)(U)`. -/
noncomputable def suGamma {m : ℕ} (f g : Matrix (Fin m) (Fin m) ℂ → ℝ)
    (U : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ∑ a, suDirDeriv (suE m a) f U * suDirDeriv (suE m a) g U

/-- Casimir Laplacian `L f = ∑ a, D_{E_a}² f`. -/
noncomputable def suLaplacian {m : ℕ} (f : Matrix (Fin m) (Fin m) ℂ → ℝ)
    (U : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ∑ a, suDirDeriv (suE m a) (suDirDeriv (suE m a) f) U

/-- Iterated carré du champ `Γ₂(f)(U) = (1/2) L(Γ(f, f))(U) - Γ(f, L f)(U)`. -/
noncomputable def suGamma2 {m : ℕ} (f : Matrix (Fin m) (Fin m) ℂ → ℝ)
    (U : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  (1 / 2 : ℝ) * suLaplacian (fun V ↦ suGamma f f V) U - suGamma f (suLaplacian f) U

theorem suDirDeriv_apply {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (f : Matrix (Fin m) (Fin m) ℂ → ℝ) (U : Matrix (Fin m) (Fin m) ℂ) :
    suDirDeriv X f U =
      fderiv ℝ (f ∘ (suFrobEquiv m).symm) (suFrobEquiv m U) (suFrobEquiv m (U * X)) := by rfl

theorem suGamma_apply {m : ℕ} (f g : Matrix (Fin m) (Fin m) ℂ → ℝ)
    (U : Matrix (Fin m) (Fin m) ℂ) :
    suGamma f g U = ∑ a, suDirDeriv (suE m a) f U * suDirDeriv (suE m a) g U := by rfl

theorem suLaplacian_apply {m : ℕ} (f : Matrix (Fin m) (Fin m) ℂ → ℝ)
    (U : Matrix (Fin m) (Fin m) ℂ) :
    suLaplacian f U = ∑ a, suDirDeriv (suE m a) (suDirDeriv (suE m a) f) U := by rfl

theorem suGamma2_apply {m : ℕ} (f : Matrix (Fin m) (Fin m) ℂ → ℝ)
    (U : Matrix (Fin m) (Fin m) ℂ) :
    suGamma2 f U =
      (1 / 2 : ℝ) * suLaplacian (fun V ↦ suGamma f f V) U - suGamma f (suLaplacian f) U := by rfl

private noncomputable def mulRightCLM {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) :
    EuclideanSpace ℝ (Fin m × Fin m × Bool) →L[ℝ] EuclideanSpace ℝ (Fin m × Fin m × Bool) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ suFrobEquiv m ((suFrobEquiv m).symm v * X)
      map_add' := fun u v ↦ by simp [Matrix.add_mul]
      map_smul' := fun c v ↦ by simp }

theorem hasDerivAt_comp_suExp {m : ℕ} {f : Matrix (Fin m) (Fin m) ℂ → ℝ}
    {U X : Matrix (Fin m) (Fin m) ℂ} (hX : IsSUAlg X) {t : ℝ}
    (hf : DifferentiableAt ℝ (f ∘ (suFrobEquiv m).symm)
      (suFrobEquiv m (U * (suExp (t • X) (isSUAlg_smul t hX) : Matrix (Fin m) (Fin m) ℂ)))) :
    HasDerivAt (fun s : ℝ ↦ f (U * (suExp (s • X) (isSUAlg_smul s hX) :
        Matrix (Fin m) (Fin m) ℂ)))
      (suDirDeriv X f (U * (suExp (t • X) (isSUAlg_smul t hX) : Matrix (Fin m) (Fin m) ℂ))) t := by
  have h := hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_suFrobEquiv_mul_suExp U hX t)
  simpa [Function.comp_def, suDirDeriv] using h

theorem hasDerivAt_comp_suExp_zero {m : ℕ} {f : Matrix (Fin m) (Fin m) ℂ → ℝ}
    {U X : Matrix (Fin m) (Fin m) ℂ} (hX : IsSUAlg X)
    (hf : DifferentiableAt ℝ (f ∘ (suFrobEquiv m).symm) (suFrobEquiv m U)) :
    HasDerivAt (fun s : ℝ ↦ f (U * (suExp (s • X) (isSUAlg_smul s hX) :
        Matrix (Fin m) (Fin m) ℂ)))
      (suDirDeriv X f U) 0 := by
  have h0 : (suExp ((0 : ℝ) • X) (isSUAlg_smul 0 hX) : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    rw [suExp_zero X hX]; rfl
  have hf0 : DifferentiableAt ℝ (f ∘ (suFrobEquiv m).symm)
      (suFrobEquiv m (U * (suExp ((0 : ℝ) • X) (isSUAlg_smul 0 hX) :
        Matrix (Fin m) (Fin m) ℂ))) := by
    rw [h0, Matrix.mul_one]
    exact hf
  have h := hasDerivAt_comp_suExp (t := 0) (f := f) (U := U) hX hf0
  rw [h0, Matrix.mul_one] at h
  exact h

/-- If two differentiable functions agree on `SU(m)`, their left-invariant derivatives agree on
`SU(m)`. -/
theorem suDirDeriv_eq_of_eq_on_su {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ} (hX : IsSUAlg X)
    {f g : Matrix (Fin m) (Fin m) ℂ → ℝ} (U : Matrix.specialUnitaryGroup (Fin m) ℂ)
    (hf : DifferentiableAt ℝ (f ∘ (suFrobEquiv m).symm)
      (suFrobEquiv m (U : Matrix (Fin m) (Fin m) ℂ)))
    (hg : DifferentiableAt ℝ (g ∘ (suFrobEquiv m).symm)
      (suFrobEquiv m (U : Matrix (Fin m) (Fin m) ℂ)))
    (heq : ∀ V : Matrix.specialUnitaryGroup (Fin m) ℂ,
      f (V : Matrix (Fin m) (Fin m) ℂ) = g (V : Matrix (Fin m) (Fin m) ℂ)) :
    suDirDeriv X f (U : Matrix (Fin m) (Fin m) ℂ) =
      suDirDeriv X g (U : Matrix (Fin m) (Fin m) ℂ) := by
  have h1 := hasDerivAt_comp_suExp_zero (U := (U : Matrix (Fin m) (Fin m) ℂ)) hX hf
  have h2 := hasDerivAt_comp_suExp_zero (U := (U : Matrix (Fin m) (Fin m) ℂ)) hX hg
  have hfn : (fun s : ℝ ↦ f ((U : Matrix (Fin m) (Fin m) ℂ) *
      (suExp (s • X) (isSUAlg_smul s hX) : Matrix (Fin m) (Fin m) ℂ))) =
      fun s : ℝ ↦ g ((U : Matrix (Fin m) (Fin m) ℂ) *
        (suExp (s • X) (isSUAlg_smul s hX) : Matrix (Fin m) (Fin m) ℂ)) := by
    funext s
    exact heq (U * suExp (s • X) (isSUAlg_smul s hX))
  rw [hfn] at h1
  exact h1.unique h2

theorem contDiffAt_suDirDeriv {m : ℕ} {n m' : WithTop ℕ∞} {X : Matrix (Fin m) (Fin m) ℂ}
    {f : Matrix (Fin m) (Fin m) ℂ → ℝ} {v : EuclideanSpace ℝ (Fin m × Fin m × Bool)}
    (hnm : n + 1 ≤ m') (hf : ContDiffAt ℝ m' (f ∘ (suFrobEquiv m).symm) v) :
    ContDiffAt ℝ n (suDirDeriv X f ∘ (suFrobEquiv m).symm) v := by
  have hf' : ContDiffAt ℝ n (fderiv ℝ (f ∘ (suFrobEquiv m).symm)) v := hf.fderiv_right hnm
  have hfn : (suDirDeriv X f ∘ (suFrobEquiv m).symm) =
      fun w ↦ (fderiv ℝ (f ∘ (suFrobEquiv m).symm) w) (mulRightCLM X w) := by
    funext w
    simp [suDirDeriv, mulRightCLM]
  rw [hfn]
  exact hf'.clm_apply (mulRightCLM X).contDiff.contDiffAt

theorem contDiffOn_suDirDeriv {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ}
    {f : Matrix (Fin m) (Fin m) ℂ → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin m × Fin m × Bool))}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ (suFrobEquiv m).symm) Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (suDirDeriv X f ∘ (suFrobEquiv m).symm) Ω := by
  intro v hv
  have h := contDiffAt_suDirDeriv (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (X := X) (by simp)
    (hf.contDiffAt (hΩ.mem_nhds hv))
  exact h.contDiffWithinAt

theorem suDirDeriv_sum_X {m : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (X : ι → Matrix (Fin m) (Fin m) ℂ)
    (f : Matrix (Fin m) (Fin m) ℂ → ℝ) (U : Matrix (Fin m) (Fin m) ℂ) :
    suDirDeriv (∑ i ∈ s, c i • X i) f U = ∑ i ∈ s, c i * suDirDeriv (X i) f U := by
  simp only [suDirDeriv, Matrix.mul_sum, Matrix.mul_smul, map_sum, map_smul, smul_eq_mul]

@[simp]
theorem suDirDeriv_const {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) (c : ℝ)
    (U : Matrix (Fin m) (Fin m) ℂ) :
    suDirDeriv X (fun _ ↦ c) U = 0 := by
  simp [suDirDeriv, Function.comp_def]

theorem suDirDeriv_add {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    {f g : Matrix (Fin m) (Fin m) ℂ → ℝ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hf : DifferentiableAt ℝ (f ∘ (suFrobEquiv m).symm) (suFrobEquiv m U))
    (hg : DifferentiableAt ℝ (g ∘ (suFrobEquiv m).symm) (suFrobEquiv m U)) :
    suDirDeriv X (fun V ↦ f V + g V) U = suDirDeriv X f U + suDirDeriv X g U := by
  change fderiv ℝ (fun v ↦ (f ∘ (suFrobEquiv m).symm) v + (g ∘ (suFrobEquiv m).symm) v)
    (suFrobEquiv m U) (suFrobEquiv m (U * X)) = _
  rw [fderiv_fun_add hf hg]
  rfl

theorem suDirDeriv_smul {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) (c : ℝ)
    {f : Matrix (Fin m) (Fin m) ℂ → ℝ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hf : DifferentiableAt ℝ (f ∘ (suFrobEquiv m).symm) (suFrobEquiv m U)) :
    suDirDeriv X (fun V ↦ c * f V) U = c * suDirDeriv X f U := by
  change fderiv ℝ (fun v ↦ c * (f ∘ (suFrobEquiv m).symm) v)
    (suFrobEquiv m U) (suFrobEquiv m (U * X)) = _
  rw [fderiv_const_mul hf]
  rfl

theorem suDirDeriv_mul {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    {f g : Matrix (Fin m) (Fin m) ℂ → ℝ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hf : DifferentiableAt ℝ (f ∘ (suFrobEquiv m).symm) (suFrobEquiv m U))
    (hg : DifferentiableAt ℝ (g ∘ (suFrobEquiv m).symm) (suFrobEquiv m U)) :
    suDirDeriv X (fun V ↦ f V * g V) U = suDirDeriv X f U * g U + f U * suDirDeriv X g U := by
  change fderiv ℝ (fun v ↦ (f ∘ (suFrobEquiv m).symm) v * (g ∘ (suFrobEquiv m).symm) v)
    (suFrobEquiv m U) (suFrobEquiv m (U * X)) = _
  rw [fderiv_fun_mul hf hg]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Function.comp_apply, LinearEquiv.symm_apply_apply, suDirDeriv]
  ring

theorem suDirDeriv_sum {m : ℕ} {ι : Type*} (s : Finset ι) (X : Matrix (Fin m) (Fin m) ℂ)
    (f : ι → Matrix (Fin m) (Fin m) ℂ → ℝ) {U : Matrix (Fin m) (Fin m) ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i ∘ (suFrobEquiv m).symm) (suFrobEquiv m U)) :
    suDirDeriv X (fun V ↦ ∑ i ∈ s, f i V) U = ∑ i ∈ s, suDirDeriv X (f i) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hfa : DifferentiableAt ℝ (f a ∘ (suFrobEquiv m).symm) (suFrobEquiv m U) :=
      hf a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ ((fun V ↦ ∑ i ∈ s, f i V) ∘ (suFrobEquiv m).symm)
        (suFrobEquiv m U) :=
      DifferentiableAt.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [suDirDeriv_add X hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem suDirDeriv_log {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    {g : Matrix (Fin m) (Fin m) ℂ → ℝ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hg : DifferentiableAt ℝ (g ∘ (suFrobEquiv m).symm) (suFrobEquiv m U)) (hg_ne : g U ≠ 0) :
    suDirDeriv X (fun V ↦ Real.log (g V)) U = suDirDeriv X g U / g U := by
  have h1 := (Real.hasDerivAt_log (x := (g ∘ (suFrobEquiv m).symm) (suFrobEquiv m U))
    (by simpa using hg_ne)).comp_hasFDerivAt (suFrobEquiv m U) hg.hasFDerivAt
  change fderiv ℝ (Real.log ∘ g ∘ (suFrobEquiv m).symm) (suFrobEquiv m U)
    (suFrobEquiv m (U * X)) = _
  rw [h1.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, LinearEquiv.symm_apply_apply, Function.comp_apply,
    smul_eq_mul, suDirDeriv, div_eq_inv_mul]

private lemma suDirDeriv_suDirDeriv_eq {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    {f : Matrix (Fin m) (Fin m) ℂ → ℝ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hf : ContDiffAt ℝ 2 (f ∘ (suFrobEquiv m).symm) (suFrobEquiv m U)) :
    suDirDeriv A (suDirDeriv B f) U =
      fderiv ℝ (fderiv ℝ (f ∘ (suFrobEquiv m).symm)) (suFrobEquiv m U)
        (suFrobEquiv m (U * A)) (suFrobEquiv m (U * B)) +
      fderiv ℝ (f ∘ (suFrobEquiv m).symm) (suFrobEquiv m U) (suFrobEquiv m (U * (A * B))) := by
  set F := f ∘ (suFrobEquiv m).symm
  set v := suFrobEquiv m U
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ F) v :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hclm := hfd_diff.hasFDerivAt.clm_apply (mulRightCLM B).hasFDerivAt
  have hfn : (suDirDeriv B f ∘ (suFrobEquiv m).symm) =
    fun w ↦ (fderiv ℝ F w) (mulRightCLM B w) := by
    funext w; simp [suDirDeriv, mulRightCLM, F]
  change fderiv ℝ (suDirDeriv B f ∘ (suFrobEquiv m).symm) v (suFrobEquiv m (U * A)) = _
  rw [hfn, hclm.fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, mulRightCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, v, LinearEquiv.symm_apply_apply, Matrix.mul_assoc]
  ring

private lemma suDirDeriv_comm {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    {f : Matrix (Fin m) (Fin m) ℂ → ℝ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hf : ContDiffAt ℝ 2 (f ∘ (suFrobEquiv m).symm) (suFrobEquiv m U)) :
    suDirDeriv A (suDirDeriv B f) U - suDirDeriv B (suDirDeriv A f) U =
      suDirDeriv (A * B - B * A) f U := by
  rw [suDirDeriv_suDirDeriv_eq A B hf, suDirDeriv_suDirDeriv_eq B A hf]
  have hsymm : IsSymmSndFDerivAt ℝ (f ∘ (suFrobEquiv m).symm) (suFrobEquiv m U) :=
    hf.isSymmSndFDerivAt (by simp)
  rw [hsymm.eq (suFrobEquiv m (U * A)) (suFrobEquiv m (U * B))]
  simp only [suDirDeriv, Matrix.mul_sub, map_sub]
  ring

private lemma suLaplacian_suDirDeriv_comm {m : ℕ} {f : Matrix (Fin m) (Fin m) ℂ → ℝ}
    {U : Matrix (Fin m) (Fin m) ℂ}
    (hf : ContDiffAt ℝ 3 (f ∘ (suFrobEquiv m).symm) (suFrobEquiv m U))
    (b : Fin (Module.finrank ℝ (suSubmodule m))) :
    suLaplacian (suDirDeriv (suE m b) f) U = suDirDeriv (suE m b) (suLaplacian f) U := by
  have hf2 : ContDiffAt ℝ 2 (f ∘ (suFrobEquiv m).symm) (suFrobEquiv m U) := hf.of_le (by norm_num)
  have hfd2 : ∀ a, ContDiffAt ℝ 2 (suDirDeriv (suE m a) f ∘ (suFrobEquiv m).symm)
      (suFrobEquiv m U) := fun a ↦ contDiffAt_suDirDeriv (n := 2) (by norm_num) hf
  have hfd1 : ∀ a, DifferentiableAt ℝ
      (suDirDeriv (suE m a) (suDirDeriv (suE m a) f) ∘ (suFrobEquiv m).symm)
      (suFrobEquiv m U) := fun a ↦
    (contDiffAt_suDirDeriv (n := 1) (by norm_num) (hfd2 a)).differentiableAt (by norm_num)
  have hdiff_rhs : suDirDeriv (suE m b) (suLaplacian f) U =
      ∑ a, suDirDeriv (suE m b) (suDirDeriv (suE m a) (suDirDeriv (suE m a) f)) U :=
    suDirDeriv_sum Finset.univ (suE m b) _ fun a _ ↦ hfd1 a
  rw [hdiff_rhs]
  unfold suLaplacian
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hterm : ∀ a,
      suDirDeriv (suE m a) (suDirDeriv (suE m a) (suDirDeriv (suE m b) f)) U -
        suDirDeriv (suE m b) (suDirDeriv (suE m a) (suDirDeriv (suE m a) f)) U =
      ∑ c, (((suE m a * suE m b - suE m b * suE m a)ᴴ * suE m c).trace.re) *
        (suDirDeriv (suE m a) (suDirDeriv (suE m c) f) U +
          suDirDeriv (suE m c) (suDirDeriv (suE m a) f) U) := by
    intro a
    have hcomm1 : (suDirDeriv (suE m a) (suDirDeriv (suE m b) f) ∘ (suFrobEquiv m).symm) =ᶠ[
        nhds (suFrobEquiv m U)]
        fun v ↦ (suDirDeriv (suE m b) (suDirDeriv (suE m a) f) ∘ (suFrobEquiv m).symm) v +
          (suDirDeriv (suE m a * suE m b - suE m b * suE m a) f ∘ (suFrobEquiv m).symm) v := by
      have h3ev : ∀ᶠ v in nhds (suFrobEquiv m U), ContDiffAt ℝ 2 (f ∘ (suFrobEquiv m).symm) v :=
        (hf.eventually (by simp)).mono fun v hv ↦ hv.of_le (by norm_num)
      refine h3ev.mono fun v hv ↦ ?_
      have hv' : ContDiffAt ℝ 2 (f ∘ (suFrobEquiv m).symm)
          (suFrobEquiv m ((suFrobEquiv m).symm v)) := by simpa using hv
      simp only [Function.comp_apply]
      linarith [suDirDeriv_comm (suE m a) (suE m b) hv']
    have hstep1 : suDirDeriv (suE m a) (suDirDeriv (suE m a) (suDirDeriv (suE m b) f)) U =
        suDirDeriv (suE m a) (suDirDeriv (suE m b) (suDirDeriv (suE m a) f)) U +
          suDirDeriv (suE m a) (suDirDeriv (suE m a * suE m b - suE m b * suE m a) f) U := by
      have hfd_eq := hcomm1.fderiv_eq (𝕜 := ℝ)
      change fderiv ℝ (suDirDeriv (suE m a) (suDirDeriv (suE m b) f) ∘ (suFrobEquiv m).symm)
        (suFrobEquiv m U) (suFrobEquiv m (U * suE m a)) = _
      rw [hfd_eq]
      exact suDirDeriv_add (suE m a)
        ((contDiffAt_suDirDeriv (n := 1) (by norm_num) (hfd2 a)).differentiableAt (by norm_num))
        ((contDiffAt_suDirDeriv (n := 1) (by norm_num) hf2).differentiableAt (by norm_num))
    have hstep2 : suDirDeriv (suE m a) (suDirDeriv (suE m b) (suDirDeriv (suE m a) f)) U -
        suDirDeriv (suE m b) (suDirDeriv (suE m a) (suDirDeriv (suE m a) f)) U =
        suDirDeriv (suE m a * suE m b - suE m b * suE m a) (suDirDeriv (suE m a) f) U :=
      suDirDeriv_comm (suE m a) (suE m b) (hfd2 a)
    have hcomb : suDirDeriv (suE m a) (suDirDeriv (suE m a) (suDirDeriv (suE m b) f)) U -
        suDirDeriv (suE m b) (suDirDeriv (suE m a) (suDirDeriv (suE m a) f)) U =
        suDirDeriv (suE m a) (suDirDeriv (suE m a * suE m b - suE m b * suE m a) f) U +
          suDirDeriv (suE m a * suE m b - suE m b * suE m a) (suDirDeriv (suE m a) f) U := by
      linarith
    rw [hcomb]
    have hbr_su : IsSUAlg (suE m a * suE m b - suE m b * suE m a) :=
      isSUAlg_lieBracket (isSUAlg_suE m a) (isSUAlg_suE m b)
    have hexp := suE_expansion hbr_su
    have hpart1 : suDirDeriv (suE m a) (suDirDeriv (suE m a * suE m b - suE m b * suE m a) f) U =
        ∑ c, (((suE m a * suE m b - suE m b * suE m a)ᴴ * suE m c).trace.re) *
          suDirDeriv (suE m a) (suDirDeriv (suE m c) f) U := by
      have hfn : suDirDeriv (suE m a * suE m b - suE m b * suE m a) f =
          fun V ↦ ∑ c, (((suE m a * suE m b - suE m b * suE m a)ᴴ * suE m c).trace.re) *
            suDirDeriv (suE m c) f V := by
        funext V
        conv_lhs => rw [hexp]
        exact suDirDeriv_sum_X Finset.univ _ _ f V
      rw [hfn, suDirDeriv_sum Finset.univ (suE m a) _ fun c _ ↦
        ((contDiffAt_suDirDeriv (n := 1) (by norm_num) hf2).differentiableAt
          (by norm_num)).const_mul _]
      refine Finset.sum_congr rfl fun c _ ↦
        suDirDeriv_smul (suE m a) _
          ((contDiffAt_suDirDeriv (n := 1) (by norm_num) hf2).differentiableAt (by norm_num))
    have hpart2 : suDirDeriv (suE m a * suE m b - suE m b * suE m a) (suDirDeriv (suE m a) f) U =
        ∑ c, (((suE m a * suE m b - suE m b * suE m a)ᴴ * suE m c).trace.re) *
          suDirDeriv (suE m c) (suDirDeriv (suE m a) f) U := by
      conv_lhs => rw [hexp]
      exact suDirDeriv_sum_X Finset.univ _ _ (suDirDeriv (suE m a) f) U
    rw [hpart1, hpart2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  simp_rw [hterm]
  have hanti : ∀ a c,
      (((suE m a * suE m b - suE m b * suE m a)ᴴ * suE m c).trace.re) *
        (suDirDeriv (suE m a) (suDirDeriv (suE m c) f) U +
          suDirDeriv (suE m c) (suDirDeriv (suE m a) f) U) =
      -((((suE m c * suE m b - suE m b * suE m c)ᴴ * suE m a).trace.re) *
        (suDirDeriv (suE m c) (suDirDeriv (suE m a) f) U +
          suDirDeriv (suE m a) (suDirDeriv (suE m c) f) U)) := fun a c ↦ by
    rw [frobInner_comm_skew (isSUAlg_suE m a) (isSUAlg_suE m b) (isSUAlg_suE m c)]
    ring
  set S := ∑ a, ∑ c,
      (((suE m a * suE m b - suE m b * suE m a)ᴴ * suE m c).trace.re) *
        (suDirDeriv (suE m a) (suDirDeriv (suE m c) f) U +
          suDirDeriv (suE m c) (suDirDeriv (suE m a) f) U)
  have hS : S = -S := by
    calc S = ∑ a, ∑ c, -((((suE m c * suE m b - suE m b * suE m c)ᴴ * suE m a).trace.re) *
              (suDirDeriv (suE m c) (suDirDeriv (suE m a) f) U +
                suDirDeriv (suE m a) (suDirDeriv (suE m c) f) U)) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ hanti a c
      _ = -(∑ a, ∑ c, (((suE m c * suE m b - suE m b * suE m c)ᴴ * suE m a).trace.re) *
              (suDirDeriv (suE m c) (suDirDeriv (suE m a) f) U +
                suDirDeriv (suE m a) (suDirDeriv (suE m c) f) U)) := by
            simp only [Finset.sum_neg_distrib]
      _ = -S := by rw [Finset.sum_comm]
  linarith

/-- **Bakry–Émery Curvature-Dimension Inequality `CD(m/2, ∞)` on `SU(m)`**:
For every `C³` function `f` near `U`, `Γ₂(f)(U) ≥ (m / 2) * Γ(f, f)(U)`. -/
theorem suGamma2_ge_half_card_mul_suGamma {m : ℕ} {f : Matrix (Fin m) (Fin m) ℂ → ℝ}
    {U : Matrix (Fin m) (Fin m) ℂ}
    (hf : ContDiffAt ℝ 3 (f ∘ (suFrobEquiv m).symm) (suFrobEquiv m U)) :
    ((m : ℝ) / 2) * suGamma f f U ≤ suGamma2 f U := by
  have hf2 : ContDiffAt ℝ 2 (f ∘ (suFrobEquiv m).symm) (suFrobEquiv m U) := hf.of_le (by norm_num)
  have hfd2 : ∀ b, ContDiffAt ℝ 2 (suDirDeriv (suE m b) f ∘ (suFrobEquiv m).symm)
      (suFrobEquiv m U) := fun b ↦ contDiffAt_suDirDeriv (n := 2) (by norm_num) hf
  have hL_gamma : suLaplacian (fun V ↦ suGamma f f V) U =
      2 * (∑ a, ∑ b, (suDirDeriv (suE m a) (suDirDeriv (suE m b) f) U) ^ 2) +
        2 * (∑ b, suDirDeriv (suE m b) f U * suLaplacian (suDirDeriv (suE m b) f) U) := by
    have hD_gamma : ∀ a,
        (suDirDeriv (suE m a) (fun W ↦ suGamma f f W) ∘ (suFrobEquiv m).symm) =ᶠ[
          nhds (suFrobEquiv m U)]
        fun v ↦ ∑ b, 2 * ((suDirDeriv (suE m b) f ∘ (suFrobEquiv m).symm) v *
          (suDirDeriv (suE m a) (suDirDeriv (suE m b) f) ∘ (suFrobEquiv m).symm) v) := by
      intro a
      have hev : ∀ᶠ v in nhds (suFrobEquiv m U), ContDiffAt ℝ 2 (f ∘ (suFrobEquiv m).symm) v :=
        (hf.eventually (by simp)).mono fun v hv ↦ hv.of_le (by norm_num)
      refine hev.mono fun v hv ↦ ?_
      have hv' : ContDiffAt ℝ 2 (f ∘ (suFrobEquiv m).symm)
          (suFrobEquiv m ((suFrobEquiv m).symm v)) := by simpa using hv
      have hd1 : ∀ b, DifferentiableAt ℝ (suDirDeriv (suE m b) f ∘ (suFrobEquiv m).symm)
          (suFrobEquiv m ((suFrobEquiv m).symm v)) := fun b ↦
        (contDiffAt_suDirDeriv (n := 1) (by norm_num) hv').differentiableAt (by norm_num)
      simp only [Function.comp_apply]
      have hgam : (fun W ↦ suGamma f f W) =
          fun W ↦ ∑ b, (fun Z ↦ suDirDeriv (suE m b) f Z * suDirDeriv (suE m b) f Z) W := rfl
      rw [hgam, suDirDeriv_sum Finset.univ (suE m a)
        (fun b Z ↦ suDirDeriv (suE m b) f Z * suDirDeriv (suE m b) f Z)
        fun b _ ↦ (hd1 b).mul (hd1 b)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [suDirDeriv_mul (suE m a) (hd1 b) (hd1 b)]
      ring
    have hDD_gamma : ∀ a,
        suDirDeriv (suE m a) (suDirDeriv (suE m a) (fun W ↦ suGamma f f W)) U =
          ∑ b, (2 * (suDirDeriv (suE m a) (suDirDeriv (suE m b) f) U) ^ 2 +
            2 * (suDirDeriv (suE m b) f U *
              suDirDeriv (suE m a) (suDirDeriv (suE m a) (suDirDeriv (suE m b) f)) U)) := by
      intro a
      have hfd_eq := (hD_gamma a).fderiv_eq (𝕜 := ℝ)
      change fderiv ℝ (suDirDeriv (suE m a) (fun W ↦ suGamma f f W) ∘ (suFrobEquiv m).symm)
        (suFrobEquiv m U) (suFrobEquiv m (U * suE m a)) = _
      rw [hfd_eq]
      have hd1 : ∀ b, DifferentiableAt ℝ (suDirDeriv (suE m b) f ∘ (suFrobEquiv m).symm)
          (suFrobEquiv m U) := fun b ↦ (hfd2 b).differentiableAt (by norm_num)
      have hd2 : ∀ b, DifferentiableAt ℝ
          (suDirDeriv (suE m a) (suDirDeriv (suE m b) f) ∘ (suFrobEquiv m).symm)
          (suFrobEquiv m U) := fun b ↦
        (contDiffAt_suDirDeriv (n := 1) (by norm_num) (hfd2 b)).differentiableAt (by norm_num)
      change suDirDeriv (suE m a)
        (fun V ↦ ∑ b, 2 * (suDirDeriv (suE m b) f V *
          suDirDeriv (suE m a) (suDirDeriv (suE m b) f) V)) U = _
      rw [suDirDeriv_sum Finset.univ (suE m a)
        (fun b V ↦ 2 * (suDirDeriv (suE m b) f V *
          suDirDeriv (suE m a) (suDirDeriv (suE m b) f) V))
        fun b _ ↦ ((hd1 b).mul (hd2 b)).const_mul 2]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [suDirDeriv_smul (suE m a) 2
          (f := fun V ↦ suDirDeriv (suE m b) f V * suDirDeriv (suE m a) (suDirDeriv (suE m b) f) V)
          ((hd1 b).fun_mul (hd2 b)),
        suDirDeriv_mul (suE m a) (hd1 b) (hd2 b)]
      ring
    unfold suLaplacian
    simp_rw [hDD_gamma, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun b _ ↦ ?_)
    rw [Finset.mul_sum]
  have hgamma2_eq : suGamma2 f U =
      ∑ a, ∑ b, (suDirDeriv (suE m a) (suDirDeriv (suE m b) f) U) ^ 2 := by
    unfold suGamma2
    rw [hL_gamma]
    have hcancel : ∑ b, suDirDeriv (suE m b) f U * suLaplacian (suDirDeriv (suE m b) f) U =
        suGamma f (suLaplacian f) U := by
      unfold suGamma
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [suLaplacian_suDirDeriv_comm hf b]
    rw [hcancel]
    ring
  rw [hgamma2_eq]
  let M : Fin (Module.finrank ℝ (suSubmodule m)) → Fin (Module.finrank ℝ (suSubmodule m)) → ℝ :=
    fun a b ↦ suDirDeriv (suE m a) (suDirDeriv (suE m b) f) U
  have hanti_lb : (1 / 4 : ℝ) * (∑ a, ∑ b, (M a b - M b a) ^ 2) ≤ ∑ a, ∑ b, (M a b) ^ 2 := by
    have hsym : ∑ a, ∑ b, (M b a) ^ 2 = ∑ a, ∑ b, (M a b) ^ 2 := Finset.sum_comm
    have hpt : ∀ a b,
        (1 / 4 : ℝ) * (M a b - M b a) ^ 2 ≤ (1 / 2 : ℝ) * ((M a b) ^ 2 + (M b a) ^ 2) :=
      fun a b ↦ by nlinarith [sq_nonneg (M a b + M b a)]
    calc (1 / 4 : ℝ) * (∑ a, ∑ b, (M a b - M b a) ^ 2)
        = ∑ a, ∑ b, (1 / 4 : ℝ) * (M a b - M b a) ^ 2 := by simp_rw [Finset.mul_sum]
      _ ≤ ∑ a, ∑ b, (1 / 2 : ℝ) * ((M a b) ^ 2 + (M b a) ^ 2) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hpt a b
      _ = (1 / 2 : ℝ) * ((∑ a, ∑ b, (M a b) ^ 2) + (∑ a, ∑ b, (M b a) ^ 2)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ a, ∑ b, (M a b) ^ 2 := by rw [hsym]; ring
  let Y : Matrix (Fin m) (Fin m) ℂ := ∑ c, (suDirDeriv (suE m c) f U) • suE m c
  have hY_su : IsSUAlg Y := by
    have : ∀ s : Finset (Fin (Module.finrank ℝ (suSubmodule m))),
        IsSUAlg (∑ c ∈ s, (suDirDeriv (suE m c) f U) • suE m c) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using isSUAlg_zero m
      | insert c s hc ih =>
        rw [Finset.sum_insert hc]
        exact isSUAlg_add (isSUAlg_smul _ (isSUAlg_suE m c)) ih
    exact this Finset.univ
  have hdir_Y : ∀ Z : Matrix (Fin m) (Fin m) ℂ, IsSUAlg Z →
      suDirDeriv Z f U = (Zᴴ * Y).trace.re := by
    intro Z hZ
    conv_lhs => rw [suE_expansion hZ]
    rw [suDirDeriv_sum_X, ← suFrobEquiv_inner]
    have hY_frob : suFrobEquiv m Y =
        ∑ c, (suDirDeriv (suE m c) f U) • suFrobEquiv m (suE m c) := by
      simp only [Y, map_sum, map_smul]
    rw [hY_frob, inner_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [inner_smul_right, suFrobEquiv_inner]
    ring
  have hY_norm : ‖suFrobEquiv m Y‖ ^ 2 = suGamma f f U := by
    have hY_frob : suFrobEquiv m Y =
        ∑ c, (suDirDeriv (suE m c) f U) • (suBasis m c : EuclideanSpace ℝ (Fin m × Fin m × Bool))
          := by
      simp only [Y, map_sum, map_smul, suFrobEquiv_suE]
    rw [hY_frob, ← real_inner_self_eq_norm_sq, inner_sum]
    unfold suGamma
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [sum_inner, Finset.sum_eq_single c]
    · rw [inner_smul_left, inner_smul_right, ← Submodule.coe_inner, real_inner_self_eq_norm_sq,
        (suBasis m).orthonormal.1 c]
      simp
    · intro c' _ hc'
      rw [inner_smul_left, inner_smul_right, ← Submodule.coe_inner,
        (suBasis m).orthonormal.2 hc']
      simp
    · intro hc; exact absurd (Finset.mem_univ c) hc
  have hcomm_sum : ∑ a, ∑ b, (M a b - M b a) ^ 2 = 2 * (m : ℝ) * suGamma f f U := by
    have hpt : ∀ a b, (M a b - M b a) ^ 2 =
        (((suE m a * Y - Y * suE m a)ᴴ * suE m b).trace.re) ^ 2 := by
      intro a b
      have hc : M a b - M b a = suDirDeriv (suE m a * suE m b - suE m b * suE m a) f U :=
        suDirDeriv_comm (suE m a) (suE m b) hf2
      rw [hc, hdir_Y _ (isSUAlg_lieBracket (isSUAlg_suE m a) (isSUAlg_suE m b)),
        frobInner_comm_adj (isSUAlg_suE m a) (isSUAlg_suE m b), neg_sq]
      rw [← suFrobEquiv_inner, real_inner_comm, suFrobEquiv_inner]
    simp_rw [hpt]
    have hinner_a : ∀ a,
        ∑ b, (((suE m a * Y - Y * suE m a)ᴴ * suE m b).trace.re) ^ 2 =
          ‖suFrobEquiv m (suE m a * Y - Y * suE m a)‖ ^ 2 := fun a ↦
      sum_sq_frobInner_suE (isSUAlg_lieBracket (isSUAlg_suE m a) hY_su)
    simp_rw [hinner_a]
    rw [sum_frobNormSq_lieBracket_suE hY_su, hY_norm]
  calc ((m : ℝ) / 2) * suGamma f f U
      = (1 / 4 : ℝ) * (2 * (m : ℝ) * suGamma f f U) := by ring
    _ = (1 / 4 : ℝ) * (∑ a, ∑ b, (M a b - M b a) ^ 2) := by rw [hcomm_sum]
    _ ≤ ∑ a, ∑ b, (M a b) ^ 2 := hanti_lb

/-! ### Integration by Parts on $SU(m)$ -/

/-- Haar integration of any left-invariant derivative vanishes for functions smooth on an open
neighborhood of `SU(m)`. -/
theorem integral_suDirDeriv_eq_zero (m : ℕ)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    (μ : Measure (Matrix.specialUnitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure μ] [Measure.IsHaarMeasure μ]
    {X : Matrix (Fin m) (Fin m) ℂ} (hX : IsSUAlg X)
    {Ω : Set (EuclideanSpace ℝ (Fin m × Fin m × Bool))} (hΩ : IsOpen Ω)
    (hSU : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suFrobEquiv m (U : Matrix (Fin m) (Fin m) ℂ) ∈ Ω)
    {f : Matrix (Fin m) (Fin m) ℂ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ (suFrobEquiv m).symm) Ω) :
    ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ, suDirDeriv X f (U : Matrix (Fin m) (Fin m) ℂ) ∂μ =
      0 := by
  have _ : μ.IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  let F : ℝ → Matrix.specialUnitaryGroup (Fin m) ℂ → ℝ :=
    fun t U ↦ f ((U : Matrix (Fin m) (Fin m) ℂ) *
      (suExp (t • X) (isSUAlg_smul t hX) : Matrix (Fin m) (Fin m) ℂ))
  let F' : ℝ → Matrix.specialUnitaryGroup (Fin m) ℂ → ℝ :=
    fun t U ↦ suDirDeriv X f ((U : Matrix (Fin m) (Fin m) ℂ) *
      (suExp (t • X) (isSUAlg_smul t hX) : Matrix (Fin m) (Fin m) ℂ))
  have hconst : ∀ t : ℝ, ∫ U, F t U ∂μ = ∫ U, F 0 U ∂μ := by
    intro t
    let gt : Matrix.specialUnitaryGroup (Fin m) ℂ := suExp (t • X) (isSUAlg_smul t hX)
    have hpt : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        F t U = f ((U * gt : Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) :=
      fun _ ↦ rfl
    simp_rw [hpt]
    rw [MeasureTheory.integral_mul_right_eq_self
      (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦ f (U : Matrix (Fin m) (Fin m) ℂ)) gt]
    have h0 : (suExp ((0 : ℝ) • X) (isSUAlg_smul 0 hX) : Matrix (Fin m) (Fin m) ℂ) = 1 := by
      rw [suExp_zero X hX]; rfl
    have hF0 : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        F 0 U = f (U : Matrix (Fin m) (Fin m) ℂ) := fun U ↦ by
      simp only [F, h0, Matrix.mul_one]
    simp_rw [hF0]
  have hcont_F : ∀ t, Continuous (F t) := fun t ↦ by
    have hmul : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        suFrobEquiv m ((U * suExp (t • X) (isSUAlg_smul t hX) :
          Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)) :=
      (continuous_suFrobEquiv m).comp
        (continuous_subtypeVal.comp (continuous_id.mul continuous_const))
    have hmem : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        suFrobEquiv m ((U * suExp (t • X) (isSUAlg_smul t hX) :
          Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) ∈ Ω :=
      fun _ ↦ hSU _
    have hcomp := hf.continuousOn.comp_continuous hmul hmem
    simpa [F, Function.comp_def] using hcomp
  have hcont_F' : Continuous (Function.uncurry F') := by
    have hmul : Continuous (fun p : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ ↦
        suFrobEquiv m ((p.2 * suExp (p.1 • X) (isSUAlg_smul p.1 hX) :
          Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)) :=
      (continuous_suFrobEquiv m).comp (continuous_subtypeVal.comp
        (continuous_snd.mul ((continuous_suExp_smul hX).comp continuous_fst)))
    have hmem : ∀ p : ℝ × Matrix.specialUnitaryGroup (Fin m) ℂ,
        suFrobEquiv m ((p.2 * suExp (p.1 • X) (isSUAlg_smul p.1 hX) :
          Matrix.specialUnitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) ∈ Ω :=
      fun _ ↦ hSU _
    have hcomp := (contDiffOn_suDirDeriv (X := X) hΩ hf).continuousOn.comp_continuous hmul hmem
    exact hcomp.congr fun p ↦ by simp [Function.uncurry, F', Function.comp_def]
  have hcomp_set : IsCompact
      (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (Matrix.specialUnitaryGroup (Fin m) ℂ))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hcomp_set.exists_bound_of_continuousOn hcont_F'.continuousOn
  have hderiv : HasDerivAt (fun t ↦ ∫ U, F t U ∂μ) (∫ U, F' 0 U ∂μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.Icc (-1 : ℝ) 1)
      (Icc_mem_nhds (by norm_num) (by norm_num))
      (Filter.Eventually.of_forall fun t ↦ (hcont_F t).aestronglyMeasurable)
      ((hcont_F 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hcont_F'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun U t ht ↦ hC (t, U) ⟨ht, Set.mem_univ U⟩)
      (integrable_const C)
      (Filter.Eventually.of_forall fun U t _ ↦
        hasDerivAt_comp_suExp hX
          ((hf.contDiffAt (hΩ.mem_nhds
            (hSU (U * suExp (t • X) (isSUAlg_smul t hX))))).differentiableAt (by simp)))).2
  have hderiv0 : HasDerivAt (fun t ↦ ∫ U, F t U ∂μ) 0 0 := by
    have heq : (fun t ↦ ∫ U, F t U ∂μ) = fun _ ↦ ∫ U, F 0 U ∂μ := funext hconst
    rw [heq]
    exact hasDerivAt_const 0 _
  have h0 : (suExp ((0 : ℝ) • X) (isSUAlg_smul 0 hX) : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    rw [suExp_zero X hX]; rfl
  have hF'0 : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      F' 0 U = suDirDeriv X f (U : Matrix (Fin m) (Fin m) ℂ) := fun U ↦ by
    simp only [F', h0, Matrix.mul_one]
  have hres := hderiv.unique hderiv0
  simp_rw [hF'0] at hres
  exact hres

theorem integral_suDirDeriv_mul (m : ℕ)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    (μ : Measure (Matrix.specialUnitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure μ] [Measure.IsHaarMeasure μ]
    {X : Matrix (Fin m) (Fin m) ℂ} (hX : IsSUAlg X)
    {Ω : Set (EuclideanSpace ℝ (Fin m × Fin m × Bool))} (hΩ : IsOpen Ω)
    (hSU : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suFrobEquiv m (U : Matrix (Fin m) (Fin m) ℂ) ∈ Ω)
    {f g : Matrix (Fin m) (Fin m) ℂ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ (suFrobEquiv m).symm) Ω)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ (suFrobEquiv m).symm) Ω) :
    ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        suDirDeriv X f (U : Matrix (Fin m) (Fin m) ℂ) * g (U : Matrix (Fin m) (Fin m) ℂ) ∂μ =
      - ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        f (U : Matrix (Fin m) (Fin m) ℂ) * suDirDeriv X g (U : Matrix (Fin m) (Fin m) ℂ) ∂μ := by
  have h0 := integral_suDirDeriv_eq_zero m μ hX hΩ hSU (f := fun V ↦ f V * g V) (hf.mul hg)
  have hpt : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suDirDeriv X (fun V ↦ f V * g V) (U : Matrix (Fin m) (Fin m) ℂ) =
        suDirDeriv X f (U : Matrix (Fin m) (Fin m) ℂ) * g (U : Matrix (Fin m) (Fin m) ℂ) +
        f (U : Matrix (Fin m) (Fin m) ℂ) * suDirDeriv X g (U : Matrix (Fin m) (Fin m) ℂ) := fun U ↦
    suDirDeriv_mul X
      ((hf.contDiffAt (hΩ.mem_nhds (hSU U))).differentiableAt (by simp))
      ((hg.contDiffAt (hΩ.mem_nhds (hSU U))).differentiableAt (by simp))
  simp_rw [hpt] at h0
  have hcont_f : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      f (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simpa [Function.comp_def] using
      hf.continuousOn.comp_continuous ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
  have hcont_g : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      g (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simpa [Function.comp_def] using
      hg.continuousOn.comp_continuous ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
  have hcont_df : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suDirDeriv X f (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simpa [Function.comp_def] using
      (contDiffOn_suDirDeriv (X := X) hΩ hf).continuousOn.comp_continuous
        ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
  have hcont_dg : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suDirDeriv X g (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simpa [Function.comp_def] using
      (contDiffOn_suDirDeriv (X := X) hΩ hg).continuousOn.comp_continuous
        ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
  have hint1 : Integrable (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suDirDeriv X f (U : Matrix (Fin m) (Fin m) ℂ) * g (U : Matrix (Fin m) (Fin m) ℂ)) μ :=
    (hcont_df.mul hcont_g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      f (U : Matrix (Fin m) (Fin m) ℂ) * suDirDeriv X g (U : Matrix (Fin m) (Fin m) ℂ)) μ :=
    (hcont_f.mul hcont_dg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_add hint1 hint2] at h0
  linarith

theorem integral_suLaplacian_mul (m : ℕ)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    (μ : Measure (Matrix.specialUnitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure μ] [Measure.IsHaarMeasure μ]
    {Ω : Set (EuclideanSpace ℝ (Fin m × Fin m × Bool))} (hΩ : IsOpen Ω)
    (hSU : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suFrobEquiv m (U : Matrix (Fin m) (Fin m) ℂ) ∈ Ω)
    {f g : Matrix (Fin m) (Fin m) ℂ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ (suFrobEquiv m).symm) Ω)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ (suFrobEquiv m).symm) Ω) :
    ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        suLaplacian f (U : Matrix (Fin m) (Fin m) ℂ) * g (U : Matrix (Fin m) (Fin m) ℂ) ∂μ =
      - ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        suGamma f g (U : Matrix (Fin m) (Fin m) ℂ) ∂μ := by
  have hcont_g : Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      g (U : Matrix (Fin m) (Fin m) ℂ)) := by
    simpa [Function.comp_def] using
      hg.continuousOn.comp_continuous ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
  have hcont_df : ∀ a, Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suDirDeriv (suE m a) f (U : Matrix (Fin m) (Fin m) ℂ)) := fun a ↦ by
    simpa [Function.comp_def] using
      (contDiffOn_suDirDeriv (X := suE m a) hΩ hf).continuousOn.comp_continuous
        ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
  have hcont_dg : ∀ a, Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suDirDeriv (suE m a) g (U : Matrix (Fin m) (Fin m) ℂ)) := fun a ↦ by
    simpa [Function.comp_def] using
      (contDiffOn_suDirDeriv (X := suE m a) hΩ hg).continuousOn.comp_continuous
        ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
  have hcont_ddf : ∀ a, Continuous (fun U : Matrix.specialUnitaryGroup (Fin m) ℂ ↦
      suDirDeriv (suE m a) (suDirDeriv (suE m a) f) (U : Matrix (Fin m) (Fin m) ℂ)) := fun a ↦ by
    simpa [Function.comp_def] using
      (contDiffOn_suDirDeriv (X := suE m a) hΩ
        (contDiffOn_suDirDeriv (X := suE m a) hΩ hf)).continuousOn.comp_continuous
        ((continuous_suFrobEquiv m).comp continuous_subtypeVal) hSU
  unfold suLaplacian suGamma
  simp_rw [Finset.sum_mul]
  rw [MeasureTheory.integral_finsetSum Finset.univ
      (f := fun a (U : Matrix.specialUnitaryGroup (Fin m) ℂ) ↦
        suDirDeriv (suE m a) (suDirDeriv (suE m a) f) (U : Matrix (Fin m) (Fin m) ℂ) *
          g (U : Matrix (Fin m) (Fin m) ℂ))
      (fun a _ ↦ ((hcont_ddf a).mul hcont_g).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
    MeasureTheory.integral_finsetSum Finset.univ
      (f := fun a (U : Matrix.specialUnitaryGroup (Fin m) ℂ) ↦
        suDirDeriv (suE m a) f (U : Matrix (Fin m) (Fin m) ℂ) *
          suDirDeriv (suE m a) g (U : Matrix (Fin m) (Fin m) ℂ))
      (fun a _ ↦ ((hcont_df a).mul (hcont_dg a)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact integral_suDirDeriv_mul m μ (isSUAlg_suE m a) hΩ hSU
    (contDiffOn_suDirDeriv (X := suE m a) hΩ hf) hg

theorem integral_suLaplacian_symm (m : ℕ)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin m) ℂ)]
    (μ : Measure (Matrix.specialUnitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure μ] [Measure.IsHaarMeasure μ]
    {Ω : Set (EuclideanSpace ℝ (Fin m × Fin m × Bool))} (hΩ : IsOpen Ω)
    (hSU : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suFrobEquiv m (U : Matrix (Fin m) (Fin m) ℂ) ∈ Ω)
    {f g : Matrix (Fin m) (Fin m) ℂ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ (suFrobEquiv m).symm) Ω)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ (suFrobEquiv m).symm) Ω) :
    ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        suLaplacian f (U : Matrix (Fin m) (Fin m) ℂ) * g (U : Matrix (Fin m) (Fin m) ℂ) ∂μ =
      ∫ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
        f (U : Matrix (Fin m) (Fin m) ℂ) * suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ) ∂μ := by
  rw [integral_suLaplacian_mul m μ hΩ hSU hf hg]
  have hsym : ∀ U, suGamma f g U = suGamma g f U := fun U ↦ by
    unfold suGamma
    refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  simp_rw [hsym]
  have h2 := integral_suLaplacian_mul m μ hΩ hSU hg hf
  have hmul : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ) * f (U : Matrix (Fin m) (Fin m) ℂ) =
      f (U : Matrix (Fin m) (Fin m) ℂ) * suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ) :=
    fun _ ↦ mul_comm _ _
  simp_rw [hmul] at h2
  linarith

theorem suGamma_nonneg {m : ℕ} (f : Matrix (Fin m) (Fin m) ℂ → ℝ)
    (U : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ suGamma f f U :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem suGamma_comm {m : ℕ} (f g : Matrix (Fin m) (Fin m) ℂ → ℝ)
    (U : Matrix (Fin m) (Fin m) ℂ) : suGamma f g U = suGamma g f U :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem contDiffOn_suLaplacian {m : ℕ} {f : Matrix (Fin m) (Fin m) ℂ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin m × Fin m × Bool))} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ (suFrobEquiv m).symm) Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (suLaplacian f ∘ (suFrobEquiv m).symm) Ω := by
  have hfn : (suLaplacian f ∘ (suFrobEquiv m).symm) =
      fun v ↦ ∑ a, (suDirDeriv (suE m a) (suDirDeriv (suE m a) f) ∘ (suFrobEquiv m).symm) v := rfl
  rw [hfn]
  exact ContDiffOn.sum fun a _ ↦
    contDiffOn_suDirDeriv (X := suE m a) hΩ (contDiffOn_suDirDeriv (X := suE m a) hΩ hf)

theorem suLaplacian_eq_of_eq_on_su {m : ℕ} {f g : Matrix (Fin m) (Fin m) ℂ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin m × Fin m × Bool))} (hΩ : IsOpen Ω)
    (hSU : ∀ U : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suFrobEquiv m (U : Matrix (Fin m) (Fin m) ℂ) ∈ Ω)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ (suFrobEquiv m).symm) Ω)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ (suFrobEquiv m).symm) Ω)
    (heq : ∀ V : Matrix.specialUnitaryGroup (Fin m) ℂ,
      f (V : Matrix (Fin m) (Fin m) ℂ) = g (V : Matrix (Fin m) (Fin m) ℂ))
    (U : Matrix.specialUnitaryGroup (Fin m) ℂ) :
    suLaplacian f (U : Matrix (Fin m) (Fin m) ℂ) =
      suLaplacian g (U : Matrix (Fin m) (Fin m) ℂ) := by
  unfold suLaplacian
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : ∀ V : Matrix.specialUnitaryGroup (Fin m) ℂ,
      suDirDeriv (suE m a) f (V : Matrix (Fin m) (Fin m) ℂ) =
        suDirDeriv (suE m a) g (V : Matrix (Fin m) (Fin m) ℂ) := fun V ↦
    suDirDeriv_eq_of_eq_on_su (isSUAlg_suE m a) V
      ((hf.contDiffAt (hΩ.mem_nhds (hSU V))).differentiableAt (by simp))
      ((hg.contDiffAt (hΩ.mem_nhds (hSU V))).differentiableAt (by simp)) heq
  exact suDirDeriv_eq_of_eq_on_su (isSUAlg_suE m a) U
    (((contDiffOn_suDirDeriv (X := suE m a) hΩ hf).contDiffAt
      (hΩ.mem_nhds (hSU U))).differentiableAt (by simp))
    (((contDiffOn_suDirDeriv (X := suE m a) hΩ hg).contDiffAt
      (hΩ.mem_nhds (hSU U))).differentiableAt (by simp)) h1

theorem suLaplacian_add {m : ℕ} {f g : Matrix (Fin m) (Fin m) ℂ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin m × Fin m × Bool))} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ (suFrobEquiv m).symm) Ω)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ (suFrobEquiv m).symm) Ω)
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : suFrobEquiv m U ∈ Ω) :
    suLaplacian (fun V ↦ f V + g V) U = suLaplacian f U + suLaplacian g U := by
  unfold suLaplacian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : (suDirDeriv (suE m a) (fun V ↦ f V + g V) ∘ (suFrobEquiv m).symm) =ᶠ[
      nhds (suFrobEquiv m U)]
      fun v ↦ (suDirDeriv (suE m a) f ∘ (suFrobEquiv m).symm) v +
        (suDirDeriv (suE m a) g ∘ (suFrobEquiv m).symm) v := by
    refine Filter.Eventually.mono (hΩ.mem_nhds hU) fun v hv ↦ ?_
    have hv' : suFrobEquiv m ((suFrobEquiv m).symm v) ∈ Ω := by simpa using hv
    simp only [Function.comp_apply]
    exact suDirDeriv_add (suE m a)
      ((hf.contDiffAt (hΩ.mem_nhds hv')).differentiableAt (by simp))
      ((hg.contDiffAt (hΩ.mem_nhds hv')).differentiableAt (by simp))
  change fderiv ℝ (suDirDeriv (suE m a) (fun V ↦ f V + g V) ∘ (suFrobEquiv m).symm)
    (suFrobEquiv m U) (suFrobEquiv m (U * suE m a)) = _
  rw [h1.fderiv_eq (𝕜 := ℝ)]
  exact suDirDeriv_add (suE m a)
    (((contDiffOn_suDirDeriv (X := suE m a) hΩ hf).contDiffAt (hΩ.mem_nhds hU)).differentiableAt
      (by simp))
    (((contDiffOn_suDirDeriv (X := suE m a) hΩ hg).contDiffAt (hΩ.mem_nhds hU)).differentiableAt
      (by simp))

theorem suLaplacian_smul {m : ℕ} (c : ℝ) {f : Matrix (Fin m) (Fin m) ℂ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin m × Fin m × Bool))} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ (suFrobEquiv m).symm) Ω)
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : suFrobEquiv m U ∈ Ω) :
    suLaplacian (fun V ↦ c * f V) U = c * suLaplacian f U := by
  unfold suLaplacian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : (suDirDeriv (suE m a) (fun V ↦ c * f V) ∘ (suFrobEquiv m).symm) =ᶠ[
      nhds (suFrobEquiv m U)]
      fun v ↦ c * (suDirDeriv (suE m a) f ∘ (suFrobEquiv m).symm) v := by
    refine Filter.Eventually.mono (hΩ.mem_nhds hU) fun v hv ↦ ?_
    have hv' : suFrobEquiv m ((suFrobEquiv m).symm v) ∈ Ω := by simpa using hv
    simp only [Function.comp_apply]
    exact suDirDeriv_smul (suE m a) c
      ((hf.contDiffAt (hΩ.mem_nhds hv')).differentiableAt (by simp))
  change fderiv ℝ (suDirDeriv (suE m a) (fun V ↦ c * f V) ∘ (suFrobEquiv m).symm)
    (suFrobEquiv m U) (suFrobEquiv m (U * suE m a)) = _
  rw [h1.fderiv_eq (𝕜 := ℝ)]
  exact suDirDeriv_smul (suE m a) c
    (((contDiffOn_suDirDeriv (X := suE m a) hΩ hf).contDiffAt (hΩ.mem_nhds hU)).differentiableAt
      (by simp))

@[simp]
theorem suLaplacian_const {m : ℕ} (c : ℝ) (U : Matrix (Fin m) (Fin m) ℂ) :
    suLaplacian (fun _ ↦ c) U = 0 := by
  unfold suLaplacian
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have h1 : suDirDeriv (suE m a) (fun _ ↦ c) = fun _ ↦ 0 := by
    funext V; exact suDirDeriv_const _ c V
  rw [h1]
  exact suDirDeriv_const _ 0 U

theorem suLaplacian_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin m) ℂ → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin m × Fin m × Bool))} (hΩ : IsOpen Ω)
    (hf : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f i ∘ (suFrobEquiv m).symm) Ω)
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : suFrobEquiv m U ∈ Ω) :
    suLaplacian (fun V ↦ ∑ i ∈ s, f i V) U = ∑ i ∈ s, suLaplacian (f i) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ContDiffOn ℝ (⊤ : ℕ∞) ((fun V ↦ ∑ j ∈ s, f j V) ∘ (suFrobEquiv m).symm) Ω :=
      ContDiffOn.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [suLaplacian_add hΩ hfi hfs hU, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-! ### Matrix Polynomials and Invariance Under `suDirDeriv` and `suLaplacian` -/

/-- A single real or imaginary coordinate of an `m × m` complex matrix, matching `suFrobEquiv m`. -/
noncomputable def matCoord (m : ℕ) (idx : Fin m × Fin m × Bool)
    (A : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  suFrobEquiv m A idx

/-- A degree-`≤ k` monomial in the real and imaginary coordinates of an `m × m` complex matrix. -/
noncomputable def matMonom (m k : ℕ) (w : Fin k → Option (Fin m × Fin m × Bool))
    (A : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ∏ r : Fin k, match w r with
    | none => 1
    | some idx => matCoord m idx A

/-- The finite-dimensional real vector space of polynomials of degree `≤ k` in the real and
imaginary entries of an `m × m` complex matrix. -/
noncomputable def matPoly (m k : ℕ) : Submodule ℝ (Matrix (Fin m) (Fin m) ℂ → ℝ) :=
  Submodule.span ℝ (Set.range (matMonom m k))

theorem matCoord_apply (m : ℕ) (idx : Fin m × Fin m × Bool) (A : Matrix (Fin m) (Fin m) ℂ) :
    matCoord m idx A = suFrobEquiv m A idx := by rfl

theorem matMonom_apply (m k : ℕ) (w : Fin k → Option (Fin m × Fin m × Bool))
    (A : Matrix (Fin m) (Fin m) ℂ) :
    matMonom m k w A = ∏ r : Fin k, match w r with
      | none => 1
      | some idx => matCoord m idx A := by rfl

theorem matMonom_mem_matPoly (m k : ℕ) (w : Fin k → Option (Fin m × Fin m × Bool)) :
    matMonom m k w ∈ matPoly m k := by
  exact Submodule.subset_span ⟨w, rfl⟩

theorem finiteDimensional_matPoly (m k : ℕ) : FiniteDimensional ℝ (matPoly m k) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range (matMonom m k))

theorem one_mem_matPoly (m k : ℕ) : (fun _ : Matrix (Fin m) (Fin m) ℂ ↦ (1 : ℝ)) ∈ matPoly m k := by
  refine Submodule.subset_span ⟨fun _ ↦ none, ?_⟩
  funext A
  simp [matMonom]

theorem matCoord_mem_matPoly {m k : ℕ} (hk : 1 ≤ k) (idx : Fin m × Fin m × Bool) :
    matCoord m idx ∈ matPoly m k := by
  let r0 : Fin k := ⟨0, hk⟩
  refine Submodule.subset_span ⟨fun r ↦ if r = r0 then some idx else none, ?_⟩
  funext A
  unfold matMonom
  rw [Finset.prod_eq_single r0]
  · simp
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ r0) h

theorem matPoly_mono {m k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : matPoly m k₁ ≤ matPoly m k₂ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, rfl⟩
  let w' : Fin k₂ → Option (Fin m × Fin m × Bool) :=
    fun r ↦ if hr : r.val < k₁ then w ⟨r.val, hr⟩ else none
  refine Submodule.subset_span ⟨w', ?_⟩
  funext A
  unfold matMonom
  let f : Fin k₂ → ℝ := fun r ↦ match w' r with | none => 1 | some idx => matCoord m idx A
  have hsplit : ∏ r : Fin k₂, f r =
      ∏ r ∈ Finset.univ.filter (fun r : Fin k₂ ↦ r.val < k₁), f r := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
    have hnot : ¬ r.val < k₁ := by simpa [Finset.mem_filter] using hr
    simp [f, w', hnot]
  change ∏ r : Fin k₂, f r = _
  rw [hsplit]
  symm
  refine Finset.prod_bij (fun (r : Fin k₁) _ ↦ Fin.castLE h r)
    (fun r _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, r.isLt⟩) ?_ ?_ ?_
  · intro r₁ _ r₂ _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro r hr
    have h1 : r.val < k₁ := (Finset.mem_filter.1 hr).2
    exact ⟨⟨r.val, h1⟩, Finset.mem_univ _, rfl⟩
  · intro r _
    simp [f, w', r.isLt]

theorem mul_mem_matPoly {m k₁ k₂ : ℕ} {f g : Matrix (Fin m) (Fin m) ℂ → ℝ}
    (hf : f ∈ matPoly m k₁) (hg : g ∈ matPoly m k₂) :
    (fun A ↦ f A * g A) ∈ matPoly m (k₁ + k₂) := by
  refine Submodule.span_induction (p := fun f _ ↦ (fun A ↦ f A * g A) ∈ matPoly m (k₁ + k₂))
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨w₁, rfl⟩
    refine Submodule.span_induction
      (p := fun g _ ↦ (fun A ↦ matMonom m k₁ w₁ A * g A) ∈ matPoly m (k₁ + k₂))
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨w₂, rfl⟩
      refine Submodule.subset_span ⟨Fin.append w₁ w₂, ?_⟩
      funext A
      unfold matMonom
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        simp [Fin.append_left]
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        simp [Fin.append_right]
    · convert (matPoly m (k₁ + k₂)).zero_mem using 1; funext A; simp
    · intro x y _ _ hx hy
      convert (matPoly m (k₁ + k₂)).add_mem hx hy using 1; funext A; simp [mul_add]
    · intro c x _ hx
      convert (matPoly m (k₁ + k₂)).smul_mem c hx using 1; funext A; simp [mul_left_comm]
  · convert (matPoly m (k₁ + k₂)).zero_mem using 1; funext A; simp
  · intro x y _ _ hx hy
    convert (matPoly m (k₁ + k₂)).add_mem hx hy using 1; funext A; simp [add_mul]
  · intro c x _ hx
    convert (matPoly m (k₁ + k₂)).smul_mem c hx using 1; funext A; simp [mul_assoc]

theorem pow_mem_matPoly {m k : ℕ} {f : Matrix (Fin m) (Fin m) ℂ → ℝ}
    (hf : f ∈ matPoly m k) : ∀ n : ℕ, (fun A ↦ f A ^ n) ∈ matPoly m (k * n)
  | 0 => by simpa using one_mem_matPoly m 0
  | n + 1 => by
    have hfn : (fun A ↦ f A ^ (n + 1)) = fun A ↦ f A ^ n * f A := by
      funext A; exact pow_succ _ _
    rw [hfn, Nat.mul_succ]
    exact mul_mem_matPoly (pow_mem_matPoly hf n) hf

private lemma contDiff_matCoord (m : ℕ) (idx : Fin m × Fin m × Bool) :
    ContDiff ℝ (⊤ : ℕ∞) (matCoord m idx ∘ (suFrobEquiv m).symm) := by
  have hfn : matCoord m idx ∘ (suFrobEquiv m).symm = EuclideanSpace.proj idx := by
    funext v; simp [matCoord]
  rw [hfn]
  exact (EuclideanSpace.proj (𝕜 := ℝ) idx).contDiff

theorem contDiff_of_mem_matPoly {m k : ℕ} {f : Matrix (Fin m) (Fin m) ℂ → ℝ}
    (hf : f ∈ matPoly m k) :
    ContDiff ℝ (⊤ : ℕ∞) (f ∘ (suFrobEquiv m).symm) := by
  refine Submodule.span_induction (p := fun f _ ↦ ContDiff ℝ (⊤ : ℕ∞) (f ∘ (suFrobEquiv m).symm))
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨w, rfl⟩
    have hfn : matMonom m k w ∘ (suFrobEquiv m).symm =
        fun v ↦ ∏ r : Fin k, match w r with
          | none => (1 : ℝ)
          | some idx => (matCoord m idx ∘ (suFrobEquiv m).symm) v := by
      funext v; simp [matMonom]
    rw [hfn]
    refine contDiff_prod fun r _ ↦ ?_
    cases h : w r with
    | none => exact contDiff_const
    | some idx => exact contDiff_matCoord m idx
  · exact contDiff_const
  · intro x y _ _ hx hy; exact hx.add hy
  · intro c x _ hx; exact contDiff_const.mul hx

private lemma differentiableAt_finset_prod_local {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → Matrix (Fin m) (Fin m) ℂ → ℝ) {U : Matrix (Fin m) (Fin m) ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i ∘ (suFrobEquiv m).symm) (suFrobEquiv m U)) :
    DifferentiableAt ℝ ((fun V ↦ ∏ i ∈ s, f i V) ∘ (suFrobEquiv m).symm) (suFrobEquiv m U) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hfn : ((fun V ↦ ∏ i ∈ (∅ : Finset ι), f i V) ∘ (suFrobEquiv m).symm) = fun _ ↦ 1 := by
      funext v; simp
    rw [hfn]; exact differentiableAt_const 1
  | insert a s ha ih =>
    have hfn : ((fun V ↦ ∏ i ∈ insert a s, f i V) ∘ (suFrobEquiv m).symm) =
        fun v ↦ (f a ∘ (suFrobEquiv m).symm) v *
          ((fun V ↦ ∏ i ∈ s, f i V) ∘ (suFrobEquiv m).symm) v := by
      funext v; simp [Finset.prod_insert ha]
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).fun_mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma suDirDeriv_prod {m : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (X : Matrix (Fin m) (Fin m) ℂ) (f : ι → Matrix (Fin m) (Fin m) ℂ → ℝ)
    {U : Matrix (Fin m) (Fin m) ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i ∘ (suFrobEquiv m).symm) (suFrobEquiv m U)) :
    suDirDeriv X (fun V ↦ ∏ i ∈ s, f i V) U =
      ∑ i ∈ s, suDirDeriv X (f i) U * ∏ j ∈ s.erase i, f j U := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a ∘ (suFrobEquiv m).symm) (suFrobEquiv m U) :=
      hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, DifferentiableAt ℝ (f i ∘ (suFrobEquiv m).symm) (suFrobEquiv m U) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_diff := differentiableAt_finset_prod_local s f hfs
    have hfn : (fun V ↦ ∏ i ∈ insert a s, f i V) = fun V ↦ f a V * ∏ i ∈ s, f i V := by
      funext V; exact Finset.prod_insert ha
    rw [hfn, suDirDeriv_mul X hfa hprod_diff, ih hfs, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]
    ring

private lemma suDirDeriv_matCoord_eq {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (idx : Fin m × Fin m × Bool) (A : Matrix (Fin m) (Fin m) ℂ) :
    suDirDeriv X (matCoord m idx) A = matCoord m idx (A * X) := by
  have hfn : matCoord m idx ∘ (suFrobEquiv m).symm = EuclideanSpace.proj idx := by
    funext v; simp [matCoord]
  unfold suDirDeriv
  rw [hfn, (EuclideanSpace.proj (𝕜 := ℝ) idx).fderiv]
  rfl

private lemma suDirDeriv_matCoord_expand {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (idx : Fin m × Fin m × Bool) :
    ∃ c : Fin m × Fin m × Bool → ℝ,
      suDirDeriv X (matCoord m idx) = fun A ↦ ∑ idx', c idx' * matCoord m idx' A := by
  rcases idx with ⟨i, j, b⟩
  cases b with
  | true =>
    refine ⟨fun p ↦ if p.1 = i then
        if p.2.2 then (X p.2.1 j).re else -(X p.2.1 j).im else 0, ?_⟩
    funext A
    rw [suDirDeriv_matCoord_eq]
    have hlhs : matCoord m (i, j, true) (A * X) = ((A * X) i j).re :=
      suFrobEquiv_apply_true (A * X) i j
    rw [hlhs, Matrix.mul_apply, Complex.re_sum]
    have hsum : ∑ p : Fin m × Fin m × Bool,
        (if p.1 = i then if p.2.2 then (X p.2.1 j).re else -(X p.2.1 j).im else 0) *
          matCoord m p A =
        ∑ l : Fin m, ((X l j).re * (A i l).re + (-(X l j).im) * (A i l).im) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, matCoord, suFrobEquiv_apply_true,
          suFrobEquiv_apply_false]
      · intro i' _ hi'; simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [Complex.mul_re]; ring
  | false =>
    refine ⟨fun p ↦ if p.1 = i then
        if p.2.2 then (X p.2.1 j).im else (X p.2.1 j).re else 0, ?_⟩
    funext A
    rw [suDirDeriv_matCoord_eq]
    have hlhs : matCoord m (i, j, false) (A * X) = ((A * X) i j).im :=
      suFrobEquiv_apply_false (A * X) i j
    rw [hlhs, Matrix.mul_apply, Complex.im_sum]
    have hsum : ∑ p : Fin m × Fin m × Bool,
        (if p.1 = i then if p.2.2 then (X p.2.1 j).im else (X p.2.1 j).re else 0) *
          matCoord m p A =
        ∑ l : Fin m, ((X l j).im * (A i l).re + (X l j).re * (A i l).im) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, matCoord, suFrobEquiv_apply_true,
          suFrobEquiv_apply_false]
      · intro i' _ hi'; simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [Complex.mul_im]; ring

/-- Every left-invariant derivative `suDirDeriv X` preserves `matPoly m k`. -/
theorem suDirDeriv_mem_matPoly {m k : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    {f : Matrix (Fin m) (Fin m) ℂ → ℝ} (hf : f ∈ matPoly m k) :
    suDirDeriv X f ∈ matPoly m k := by
  refine Submodule.span_induction (p := fun f _ ↦ suDirDeriv X f ∈ matPoly m k) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨w, rfl⟩
    let fac : Fin k → Matrix (Fin m) (Fin m) ℂ → ℝ := fun r A ↦
      match w r with | none => 1 | some idx => matCoord m idx A
    have hfac_diff : ∀ r U, DifferentiableAt ℝ (fac r ∘ (suFrobEquiv m).symm) (suFrobEquiv m U) :=
      fun r U ↦ by
        cases h : w r with
        | none =>
          have hfn : fac r ∘ (suFrobEquiv m).symm = fun _ ↦ (1 : ℝ) := by
            funext v; simp [fac, h]
          rw [hfn]; exact differentiableAt_const 1
        | some idx =>
          have hfn : fac r ∘ (suFrobEquiv m).symm = matCoord m idx ∘ (suFrobEquiv m).symm := by
            funext v; simp [fac, h]
          rw [hfn]; exact (contDiff_matCoord m idx).contDiffAt.differentiableAt (by simp)
    have hderiv : suDirDeriv X (matMonom m k w) =
        ∑ r : Fin k, fun A ↦ suDirDeriv X (fac r) A * ∏ s ∈ Finset.univ.erase r, fac s A := by
      funext A
      rw [Finset.sum_apply]
      exact suDirDeriv_prod Finset.univ X fac fun r _ ↦ hfac_diff r A
    rw [hderiv]
    refine Submodule.sum_mem (matPoly m k) fun r _ ↦ ?_
    cases hw : w r with
    | none =>
      have hzero : (fun A ↦ suDirDeriv X (fac r) A * ∏ s ∈ Finset.univ.erase r, fac s A) = 0 := by
        funext A
        have hfac1 : fac r = fun _ ↦ 1 := by funext B; simp [fac, hw]
        simp [hfac1]
      rw [hzero]
      exact (matPoly m k).zero_mem
    | some idx =>
      obtain ⟨c, hc⟩ := suDirDeriv_matCoord_expand X idx
      have hfac_eq : fac r = matCoord m idx := by funext B; simp [fac, hw]
      have hterm : (fun A ↦ suDirDeriv X (fac r) A * ∏ s ∈ Finset.univ.erase r, fac s A) =
          ∑ idx', c idx' • matMonom m k (Function.update w r (some idx')) := by
        funext A
        rw [Finset.sum_apply, hfac_eq, hc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun idx' _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc]
        congr 1
        unfold matMonom
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        simp only [Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hne : s ≠ r := (Finset.mem_erase.1 hs).1
        simp [fac, Function.update_of_ne hne]
      rw [hterm]
      refine Submodule.sum_mem (matPoly m k) fun idx' _ ↦ ?_
      exact (matPoly m k).smul_mem (c idx') (Submodule.subset_span ⟨_, rfl⟩)
  · have h0 : suDirDeriv X (0 : Matrix (Fin m) (Fin m) ℂ → ℝ) = 0 := by
      funext A; exact suDirDeriv_const X 0 A
    rw [h0]; exact (matPoly m k).zero_mem
  · intro x y hx hy ihx ihy
    have hadd : suDirDeriv X (x + y) = suDirDeriv X x + suDirDeriv X y := by
      funext A
      exact suDirDeriv_add X
        ((contDiff_of_mem_matPoly hx).contDiffAt.differentiableAt (by simp))
        ((contDiff_of_mem_matPoly hy).contDiffAt.differentiableAt (by simp))
    rw [hadd]; exact (matPoly m k).add_mem ihx ihy
  · intro c x hx ihx
    have hsmul : suDirDeriv X (c • x) = c • suDirDeriv X x := by
      funext A
      exact suDirDeriv_smul X c ((contDiff_of_mem_matPoly hx).contDiffAt.differentiableAt (by simp))
    rw [hsmul]; exact (matPoly m k).smul_mem c ihx

/-- The Casimir Laplacian `suLaplacian` preserves `matPoly m k`. -/
theorem suLaplacian_mem_matPoly {m k : ℕ} {f : Matrix (Fin m) (Fin m) ℂ → ℝ}
    (hf : f ∈ matPoly m k) : suLaplacian f ∈ matPoly m k := by
  have hfn : suLaplacian f = ∑ a, suDirDeriv (suE m a) (suDirDeriv (suE m a) f) := by
    funext A; simp [suLaplacian_apply]
  rw [hfn]
  exact Submodule.sum_mem (matPoly m k) fun a _ ↦
    suDirDeriv_mem_matPoly (suE m a) (suDirDeriv_mem_matPoly (suE m a) hf)

end PaperLib.Probability
