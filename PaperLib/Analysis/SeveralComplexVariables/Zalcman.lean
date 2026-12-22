/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import PaperLib.Analysis.SeveralComplexVariables.Marty
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Normal Families and Zalcman's Lemma in Several Complex Variables

This module defines normal families of scalar holomorphic functions on subsets of a complex normed
space (`Complex.IsNormalFamilyOn` and `Complex.IsNormalFamilyAt`), proves locally uniform
convergence of Fréchet derivatives and spherical derivatives under locally uniform convergence of
holomorphic functions, establishes the full equivalence of Marty's criterion with normality and
localization, proves Zalcman's rescaling lemma in several complex variables (Dovbush 2020), and
provides two unmarked rescaling/normality witnesses on `ℂ² = EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `Complex.IsNormalFamilyOn`, `Complex.isNormalFamilyOn_def`, `Complex.isNormalFamilyOn_iff`,
  `Complex.IsNormalFamilyOn.comp_strictMono`, `Complex.IsNormalFamilyOn.mono`: normality on `U`
  (every subsequence has a further subsequence either converging locally uniformly on `U` to a
  holomorphic function or diverging locally uniformly to `∞` on `U`).
* `Complex.IsNormalFamilyAt`, `Complex.isNormalFamilyAt_def`, `Complex.isNormalFamilyAt_iff`,
  `Complex.IsNormalFamilyOn.isNormalFamilyAt`: local normality on a neighborhood ball inside `U`.
* `Complex.tendstoLocallyUniformlyOn_fderiv`, `Complex.tendsto_fderiv_of_tendstoLocallyUniformlyOn`,
  `Complex.tendsto_fderiv_comp_of_tendstoLocallyUniformlyOn`, `Complex.continuousOn_sphericalDeriv`,
  `Complex.tendsto_sphericalDeriv_of_tendstoLocallyUniformlyOn`,
  `Complex.tendsto_sphericalDeriv_comp_of_tendstoLocallyUniformlyOn`: locally uniform convergence of
  complex Fréchet derivatives and convergence of spherical derivatives.
* `Complex.isNormalFamilyOn_of_bounded_sphericalDeriv`,
  `Complex.bounded_sphericalDeriv_of_isNormalFamilyOn`,
  `Complex.isNormalFamilyOn_iff_bounded_sphericalDeriv`,
  `Complex.isNormalFamilyOn_iff_forall_isNormalFamilyAt`,
  `Complex.exists_tendsto_sphericalDeriv_of_not_isNormalFamilyAt`: Marty's criterion equivalence,
  localization to points, and spherical-derivative blow-up at points of non-normality.
* `Complex.zalcman_lemma_of_tendsto_sphericalDeriv`, `Complex.zalcman_lemma_at`,
  `Complex.zalcman_lemma`: Zalcman's rescaling lemma in several complex variables.
* `Complex.exists_zalcman_rescaling_finTwo_witness`, `Complex.not_zalcman_rescaling_finTwo_proj`:
  nontrivial Zalcman rescaling witness and normal projection counterexample on
  `EuclideanSpace ℂ (Fin 2)`.

## References

* P. V. Dovbush, *Generalization of Lohwater-Pommerenke's Theorem*, arXiv:2303.10246 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Complex

section NormalFamilies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A sequence `f : ℕ → E → ℂ` is a **normal family on `U`** if every subsequence `f ∘ ψ`
(`StrictMono ψ`) admits a further subsequence `f ∘ ψ ∘ φ` (`StrictMono φ`) that either converges
locally uniformly on `U` to a complex-differentiable function `g` on `U` or diverges locally
uniformly to `∞` on `U`. -/
def IsNormalFamilyOn (f : ℕ → E → ℂ) (U : Set E) : Prop :=
  ∀ ψ : ℕ → ℕ, StrictMono ψ →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ g : E → ℂ, DifferentiableOn ℂ g U ∧
          TendstoLocallyUniformlyOn (fun k ↦ f (ψ (φ k))) g atTop U) ∨
        (∀ M : ℝ, ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, M ≤ ‖f (ψ (φ k)) z‖))

theorem isNormalFamilyOn_def (f : ℕ → E → ℂ) (U : Set E) :
    IsNormalFamilyOn f U =
      (∀ ψ : ℕ → ℕ, StrictMono ψ →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ((∃ g : E → ℂ, DifferentiableOn ℂ g U ∧
              TendstoLocallyUniformlyOn (fun k ↦ f (ψ (φ k))) g atTop U) ∨
            (∀ M : ℝ, ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, M ≤ ‖f (ψ (φ k)) z‖))) :=
  rfl

@[simp, grind =]
theorem isNormalFamilyOn_iff (f : ℕ → E → ℂ) (U : Set E) :
    IsNormalFamilyOn f U ↔
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ((∃ g : E → ℂ, DifferentiableOn ℂ g U ∧
              TendstoLocallyUniformlyOn (fun k ↦ f (ψ (φ k))) g atTop U) ∨
            (∀ M : ℝ, ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, M ≤ ‖f (ψ (φ k)) z‖)) :=
  Iff.rfl

/-- Normality is preserved under extracting a subsequence. -/
theorem IsNormalFamilyOn.comp_strictMono {f : ℕ → E → ℂ} {U : Set E} (hf : IsNormalFamilyOn f U)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsNormalFamilyOn (fun k ↦ f (ψ k)) U := by
  intro τ hτ
  obtain ⟨φ, hφ, hcase⟩ := (isNormalFamilyOn_iff f U).mp hf (ψ ∘ τ) (hψ.comp hτ)
  exact ⟨φ, hφ, hcase⟩

/-- Normality is inherited by subsets. -/
theorem IsNormalFamilyOn.mono {f : ℕ → E → ℂ} {U V : Set E} (hf : IsNormalFamilyOn f U)
    (hVU : V ⊆ U) :
    IsNormalFamilyOn f V := by
  intro ψ hψ
  obtain ⟨φ, hφ, ⟨g, hg, hconv⟩ | hdiv⟩ := (isNormalFamilyOn_iff f U).mp hf ψ hψ
  · exact ⟨φ, hφ, Or.inl ⟨g, hg.mono hVU, hconv.mono hVU⟩⟩
  · exact ⟨φ, hφ, Or.inr fun M K hKV hK ↦ hdiv M K (hKV.trans hVU) hK⟩

/-- A sequence `f : ℕ → E → ℂ` is **normal at `ζ₀ ∈ U`** (relative to `U`) if there exists
`r > 0` with `Metric.ball ζ₀ r ⊆ U` on which `f` is a normal family. -/
def IsNormalFamilyAt (f : ℕ → E → ℂ) (U : Set E) (ζ₀ : E) : Prop :=
  ∃ r > 0, ball ζ₀ r ⊆ U ∧ IsNormalFamilyOn f (ball ζ₀ r)

theorem isNormalFamilyAt_def (f : ℕ → E → ℂ) (U : Set E) (ζ₀ : E) :
    IsNormalFamilyAt f U ζ₀ = (∃ r > 0, ball ζ₀ r ⊆ U ∧ IsNormalFamilyOn f (ball ζ₀ r)) :=
  rfl

@[simp, grind =]
theorem isNormalFamilyAt_iff (f : ℕ → E → ℂ) (U : Set E) (ζ₀ : E) :
    IsNormalFamilyAt f U ζ₀ ↔ ∃ r > 0, ball ζ₀ r ⊆ U ∧ IsNormalFamilyOn f (ball ζ₀ r) :=
  Iff.rfl

/-- Normality on an open set `U` implies local normality at every point `ζ₀ ∈ U`. -/
theorem IsNormalFamilyOn.isNormalFamilyAt {f : ℕ → E → ℂ} {U : Set E} (hf : IsNormalFamilyOn f U)
    (hU : IsOpen U) {ζ₀ : E} (hz₀ : ζ₀ ∈ U) :
    IsNormalFamilyAt f U ζ₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU ζ₀ hz₀
  exact ⟨r, hr, hball, hf.mono hball⟩

end NormalFamilies

section HolomorphicDerivativeLimits

private lemma norm_fderiv_inv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {z : E} (hf : DifferentiableAt ℂ f z) (hfz : f z ≠ 0) :
    ‖fderiv ℂ (fun y ↦ (f y)⁻¹) z‖ = (1 + ‖f z‖⁻¹ ^ 2) * sphericalDeriv f z := by
  have hinv : HasFDerivAt (fun y ↦ (f y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(f z ^ 2)⁻¹)).comp (fderiv ℂ f z)) z :=
    (hasFDerivAt_inv hfz).comp z hf.hasFDerivAt
  have hclm : (ContinuousLinearMap.toSpanSingleton ℂ (-(f z ^ 2)⁻¹)).comp (fderiv ℂ f z) =
      (-(f z ^ 2)⁻¹) • fderiv ℂ f z := by
    ext v
    simp [smul_eq_mul, mul_comm]
  rw [hinv.fderiv, hclm, norm_smul, norm_neg, norm_inv, norm_pow, sphericalDeriv_def]
  have hfz_pos : 0 < ‖f z‖ := norm_pos_iff.mpr hfz
  have hden : 1 + ‖f z‖ ^ 2 ≠ 0 := by positivity
  field_simp [hfz_pos.ne', hden]
  ring

private lemma tendsto_norm_fderiv_inv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℕ → E → ℂ} {c : ℕ → E} {r : ℝ} (hr : 0 < r)
    (hF : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (c k) r))
    (hdiv : ∀ M : ℝ, ∀ᶠ k in atTop, ∀ y ∈ ball (c k) r, M ≤ ‖F k y‖) :
    Tendsto (fun k ↦ ‖fderiv ℂ (fun y ↦ (F k y)⁻¹) (c k)‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := max 1 (4 / (r * ε))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hF.and (hdiv M))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hFk, hMk⟩ := hN k hk
  have hnz : ∀ y ∈ ball (c k) r, F k y ≠ 0 := fun y hy hz ↦ by
    have hle := hMk y hy; rw [hz, norm_zero] at hle; linarith
  have hinv_diff : DifferentiableOn ℂ (fun y ↦ (F k y)⁻¹) (ball (c k) r) :=
    fun y hy ↦ (hFk y hy).inv (hnz y hy)
  have hcauchy := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hinv_diff hr fun y hy ↦ by
    rw [norm_inv]; exact inv_anti₀ hM (hMk y hy)
  have hinv_le : M⁻¹ ≤ (r * ε) / 4 := by
    rw [inv_le_comm₀ hM (by positivity), inv_div]
    exact le_max_right 1 (4 / (r * ε))
  have h4 : 2 * M⁻¹ / r ≤ ε / 2 := calc
    2 * M⁻¹ / r ≤ 2 * ((r * ε) / 4) / r :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by positivity)) hr.le
    _ = ε / 2 := by field_simp [hr.ne']; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact lt_of_le_of_lt (hcauchy.trans h4) (half_lt_self hε)

variable {E F κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Locally uniform convergence of complex Fréchet derivatives**: on an open subset `U` of a
locally compact complex normed space `E`, locally uniform convergence `F_seq i → g` of holomorphic
maps implies locally uniform convergence `fderiv ℂ (F_seq i) → fderiv ℂ g` on `U`. -/
theorem tendstoLocallyUniformlyOn_fderiv [LocallyCompactSpace E] [CompleteSpace F]
    {l : Filter κ} {F_seq : κ → E → F} {g : E → F} {U : Set E}
    (hU : IsOpen U) (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F_seq i) U)
    (hconv : TendstoLocallyUniformlyOn F_seq g l U) :
    TendstoLocallyUniformlyOn (fun i ↦ fderiv ℂ (F_seq i)) (fderiv ℂ g) l U := by
  rcases eq_or_neBot l with rfl | _
  · exact fun _ _ _ _ ↦ ⟨U, self_mem_nhdsWithin, eventually_bot⟩
  have hg : DifferentiableOn ℂ g U := tendstoLocallyUniformlyOn_differentiableOn hconv hF hU
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx ↦ ?_
  obtain ⟨K, hKc, hxK, hKU⟩ := exists_compact_subset hU hx
  obtain ⟨R, hR, hball_K⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hxK)
  have hball_U : ball x R ⊆ U := hball_K.trans (interior_subset.trans hKU)
  have hunif : TendstoUniformlyOn F_seq g l (ball x R) :=
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv K hKU hKc).mono
      (hball_K.trans interior_subset)
  have hr : 0 < R / 2 := half_pos hR
  refine ⟨ball x (R / 2), nhdsWithin_le_nhds (ball_mem_nhds x hr), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif _ (by positivity : 0 < ε * (R / 2) / 4), hF] with i hi hFi z hz
  have hsub : ball z (R / 2) ⊆ ball x R := ball_subset_ball' (by linarith [mem_ball.mp hz])
  have hcauchy := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
    ((hFi.sub hg).mono (hsub.trans hball_U)) hr fun y hy ↦ by
      simpa [dist_eq_norm, norm_sub_rev] using (hi y (hsub hy)).le
  have hzU : z ∈ U := hball_U (hsub (mem_ball_self hr))
  rw [fderiv_sub ((hFi z hzU).differentiableAt (hU.mem_nhds hzU))
    ((hg z hzU).differentiableAt (hU.mem_nhds hzU))] at hcauchy
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖fderiv ℂ (F_seq i) z - fderiv ℂ g z‖ ≤ 2 * (ε * (R / 2) / 4) / (R / 2) := hcauchy
    _ = ε / 2 := by field_simp [hr.ne']; ring
    _ < ε := half_lt_self hε

/-- Pointwise convergence of complex Fréchet derivatives under locally uniform convergence. -/
theorem tendsto_fderiv_of_tendstoLocallyUniformlyOn [LocallyCompactSpace E] [CompleteSpace F]
    {l : Filter κ} {F_seq : κ → E → F} {g : E → F} {U : Set E}
    (hU : IsOpen U) (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F_seq i) U)
    (hconv : TendstoLocallyUniformlyOn F_seq g l U) {z₀ : E} (hz₀ : z₀ ∈ U) :
    Tendsto (fun i ↦ fderiv ℂ (F_seq i) z₀) l (𝓝 (fderiv ℂ g z₀)) :=
  (tendstoLocallyUniformlyOn_fderiv hU hF hconv).tendsto_at hz₀

/-- Convergence of complex Fréchet derivatives along a converging sequence `w i → z₀ ∈ U` under
locally uniform convergence of holomorphic functions. -/
theorem tendsto_fderiv_comp_of_tendstoLocallyUniformlyOn [LocallyCompactSpace E] [CompleteSpace F]
    {l : Filter κ} {F_seq : κ → E → F} {g : E → F} {U : Set E}
    (hU : IsOpen U) (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F_seq i) U)
    (hconv : TendstoLocallyUniformlyOn F_seq g l U) {w : κ → E} {z₀ : E} (hz₀ : z₀ ∈ U)
    (hw : Tendsto w l (𝓝 z₀)) :
    Tendsto (fun i ↦ fderiv ℂ (F_seq i) (w i)) l (𝓝 (fderiv ℂ g z₀)) := by
  rcases eq_or_neBot l with rfl | _
  · simp
  have hg : DifferentiableOn ℂ g U := tendstoLocallyUniformlyOn_differentiableOn hconv hF hU
  have hfin : FiniteDimensional ℂ E := .of_locallyCompactSpace ℂ
  have hcont : ContinuousOn (fderiv ℂ g) U :=
    (hg.contDiffOn_of_finiteDimensional (n := 2) hU).continuousOn_fderiv_of_isOpen hU
      (by norm_num)
  exact (tendstoLocallyUniformlyOn_fderiv hU hF hconv).tendsto_comp
    (hcont.continuousWithinAt hz₀) hz₀ (hU.nhdsWithin_eq hz₀ ▸ hw)

/-- On an open subset `U` of a locally compact complex normed space `E`, the spherical derivative
of any holomorphic function `f : E → ℂ` on `U` is continuous on `U`. -/
theorem continuousOn_sphericalDeriv [LocallyCompactSpace E] {U : Set E} (hU : IsOpen U)
    {f : E → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContinuousOn (fun z ↦ sphericalDeriv f z) U := by
  have hfin : FiniteDimensional ℂ E := .of_locallyCompactSpace ℂ
  have hfd : ContinuousOn (fderiv ℂ f) U :=
    (hf.contDiffOn_of_finiteDimensional (n := 2) hU).continuousOn_fderiv_of_isOpen hU
      (by norm_num)
  have heq : (fun z ↦ sphericalDeriv f z) = fun z ↦ ‖fderiv ℂ f z‖ / (1 + ‖f z‖ ^ 2) := by
    ext z
    exact sphericalDeriv_def f z
  rw [heq]
  exact hfd.norm.div (continuousOn_const.add (hf.continuousOn.norm.pow 2)) fun z _ ↦ by positivity

/-- Pointwise convergence of spherical derivatives under locally uniform convergence of holomorphic
functions. -/
theorem tendsto_sphericalDeriv_of_tendstoLocallyUniformlyOn [LocallyCompactSpace E]
    {l : Filter κ} {F_seq : κ → E → ℂ} {g : E → ℂ} {U : Set E}
    (hU : IsOpen U) (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F_seq i) U)
    (hconv : TendstoLocallyUniformlyOn F_seq g l U) {z₀ : E} (hz₀ : z₀ ∈ U) :
    Tendsto (fun i ↦ sphericalDeriv (F_seq i) z₀) l (𝓝 (sphericalDeriv g z₀)) := by
  simp_rw [sphericalDeriv_def]
  exact (tendsto_fderiv_of_tendstoLocallyUniformlyOn hU hF hconv hz₀).norm.div
    (tendsto_const_nhds.add ((hconv.tendsto_at hz₀).norm.pow 2)) (by positivity)

/-- Convergence of spherical derivatives along a converging sequence `w i → z₀ ∈ U` under locally
uniform convergence of holomorphic functions. -/
theorem tendsto_sphericalDeriv_comp_of_tendstoLocallyUniformlyOn [LocallyCompactSpace E]
    {l : Filter κ} {F_seq : κ → E → ℂ} {g : E → ℂ} {U : Set E}
    (hU : IsOpen U) (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F_seq i) U)
    (hconv : TendstoLocallyUniformlyOn F_seq g l U) {w : κ → E} {z₀ : E} (hz₀ : z₀ ∈ U)
    (hw : Tendsto w l (𝓝 z₀)) :
    Tendsto (fun i ↦ sphericalDeriv (F_seq i) (w i)) l (𝓝 (sphericalDeriv g z₀)) := by
  rcases eq_or_neBot l with rfl | _
  · simp
  have hg : DifferentiableOn ℂ g U := tendstoLocallyUniformlyOn_differentiableOn hconv hF hU
  have hg_w : Tendsto (fun i ↦ F_seq i (w i)) l (𝓝 (g z₀)) :=
    hconv.tendsto_comp (hg.continuousOn.continuousWithinAt hz₀) hz₀ (hU.nhdsWithin_eq hz₀ ▸ hw)
  have hfd_w : Tendsto (fun i ↦ fderiv ℂ (F_seq i) (w i)) l (𝓝 (fderiv ℂ g z₀)) :=
    tendsto_fderiv_comp_of_tendstoLocallyUniformlyOn hU hF hconv hz₀ hw
  simp_rw [sphericalDeriv_def]
  exact hfd_w.norm.div (tendsto_const_nhds.add (hg_w.norm.pow 2)) (by positivity)

end HolomorphicDerivativeLimits

section MartyEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Sufficiency direction of Marty's criterion packaged as `Complex.IsNormalFamilyOn`. -/
theorem isNormalFamilyOn_of_bounded_sphericalDeriv [ProperSpace E] {U : Set E}
    (hU : IsOpen U) (hconn : IsPreconnected U) {f : ℕ → E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, sphericalDeriv (f n) z ≤ M) :
    IsNormalFamilyOn f U := by
  intro ψ hψ
  exact exists_subseq_marty_of_bounded_sphericalDeriv hU hconn (fun k ↦ hf (ψ k))
    fun K hKU hK ↦ let ⟨M, hM⟩ := hbd K hKU hK; ⟨M, fun k z hz ↦ hM (ψ k) z hz⟩

private lemma exists_ge_sphericalDeriv_on_compact [LocallyCompactSpace E] {U : Set E}
    (hU : IsOpen U) {f : ℕ → E → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    {K : Set E} (hKU : K ⊆ U) (hK : IsCompact K)
    (hunb : ¬ ∃ M : ℝ, ∀ n, ∀ z ∈ K, sphericalDeriv (f n) z ≤ M) :
    ∀ N : ℕ, ∀ M : ℝ, ∃ n ≥ N, ∃ z ∈ K, M ≤ sphericalDeriv (f n) z := by
  intro N M
  have hbound : ∀ n : ℕ, ∃ B : ℝ, ∀ z ∈ K, sphericalDeriv (f n) z ≤ B := fun n ↦ by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      ((continuousOn_sphericalDeriv hU (hf n)).mono hKU)
    exact ⟨B, fun z hz ↦ (le_abs_self _).trans (hB z hz)⟩
  choose B hB using hbound
  let M₀ : ℝ := max M (∑ n ∈ Finset.range N, max (B n) 0)
  by_contra hnone
  push Not at hnone
  apply hunb
  refine ⟨M₀, fun n z hz ↦ ?_⟩
  by_cases hn : n < N
  · have hsum : B n ≤ ∑ m ∈ Finset.range N, max (B m) 0 :=
      (le_max_left _ _).trans <| Finset.single_le_sum (f := fun m ↦ max (B m) 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.mpr hn)
    exact (hB n z hz).trans (hsum.trans (le_max_right M _))
  · exact (hnone n (Nat.le_of_not_lt hn) z hz).le.trans (le_max_left _ _)

private lemma exists_strictMono_pair_of_step {α : Type*} (P : ℕ → ℕ → α → Prop)
    (hstep : ∀ k N : ℕ, ∃ n ≥ N, ∃ x : α, P k n x) :
    ∃ (ψ : ℕ → ℕ) (x : ℕ → α), StrictMono ψ ∧ ∀ k : ℕ, P k (ψ k) (x k) := by
  let build : ℕ → Σ' _n : ℕ, α := Nat.rec
    ⟨(hstep 0 0).choose, (hstep 0 0).choose_spec.2.choose⟩
    (fun k prev ↦
      let hk := hstep (k + 1) (prev.1 + 1)
      ⟨hk.choose, hk.choose_spec.2.choose⟩)
  have hspec : ∀ k : ℕ, P k (build k).1 (build k).2 := fun k ↦ by
    induction k with
    | zero => simpa [build] using (hstep 0 0).choose_spec.2.choose_spec
    | succ k _ =>
      simpa [build] using (hstep (k + 1) ((build k).1 + 1)).choose_spec.2.choose_spec
  have hmono : StrictMono (fun k ↦ (build k).1) := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hstep (k + 1) ((build k).1 + 1)).choose_spec.1
  exact ⟨fun k ↦ (build k).1, fun k ↦ (build k).2, hmono, hspec⟩

private lemma tendsto_atTop_of_subseq_ge {g : ℕ → ℝ} {φ τ : ℕ → ℕ} (hφ : StrictMono φ)
    (hτ : StrictMono τ) (hg : ∀ k : ℕ, (k : ℝ) + 1 ≤ g k) :
    Tendsto (fun j ↦ g (φ (τ j))) atTop atTop :=
  tendsto_atTop_mono (fun j ↦ by
    have hle : (j : ℝ) + 1 ≤ (φ (τ j) : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ ((hφ.comp hτ).id_le j)
    exact hle.trans (hg (φ (τ j)))) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- **Converse of Marty's criterion**: every normal family of holomorphic functions on an open set
`U` in a locally compact complex normed space `E` has uniformly bounded spherical derivatives on
every compact subset `K ⊆ U`. -/
theorem bounded_sphericalDeriv_of_isNormalFamilyOn [LocallyCompactSpace E] {U : Set E}
    (hU : IsOpen U) {f : ℕ → E → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hnorm : IsNormalFamilyOn f U) :
    ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, sphericalDeriv (f n) z ≤ M := by
  intro K hKU hK
  by_contra hunb
  have hstep := exists_ge_sphericalDeriv_on_compact hU hf hKU hK hunb
  obtain ⟨ψ, z, hψ, hmem_sph⟩ := exists_strictMono_pair_of_step
    (fun k n z ↦ z ∈ K ∧ (k : ℝ) + 1 ≤ sphericalDeriv (f n) z)
    fun k N ↦ hstep N ((k : ℝ) + 1)
  have hzK : ∀ k, z k ∈ K := fun k ↦ (hmem_sph k).1
  have hsph : ∀ k : ℕ, (k : ℝ) + 1 ≤ sphericalDeriv (f (ψ k)) (z k) := fun k ↦ (hmem_sph k).2
  obtain ⟨φ, hφ, ⟨g, _, hconv⟩ | hdiv⟩ := (isNormalFamilyOn_iff f U).mp hnorm ψ hψ
  · obtain ⟨z₀, hz₀K, τ, hτ, hz_lim⟩ := hK.tendsto_subseq (fun k ↦ hzK (φ k))
    have hconv_τ : TendstoLocallyUniformlyOn (fun j ↦ f (ψ (φ (τ j)))) g atTop U :=
      fun u hu x hx ↦ let ⟨t, ht, H⟩ := hconv u hu x hx; ⟨t, ht, hτ.tendsto_atTop.eventually H⟩
    have hsph_lim := tendsto_sphericalDeriv_comp_of_tendstoLocallyUniformlyOn hU
      (Eventually.of_forall fun _ ↦ hf _) hconv_τ (hKU hz₀K) hz_lim
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_atTop_of_subseq_ge hφ hτ hsph) (sphericalDeriv g z₀) hsph_lim
  · obtain ⟨z₀, hz₀K, τ, hτ, hz_lim⟩ := hK.tendsto_subseq (fun k ↦ hzK (φ k))
    obtain ⟨K', hK'_cpt, hz₀_int, hK'U⟩ := exists_compact_subset hU (hKU hz₀K)
    obtain ⟨r, hr, hball_K'⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz₀_int)
    have hr2 : 0 < r / 2 := half_pos hr
    have hev_ball : ∀ᶠ j in atTop, ball (z (φ (τ j))) (r / 2) ⊆ K' := by
      filter_upwards [hz_lim.eventually (ball_mem_nhds z₀ hr2)] with j hj y hy
      exact interior_subset (hball_K' (ball_subset_ball' (by dsimp at hj; linarith) hy))
    have hF_diff : ∀ᶠ j in atTop,
        DifferentiableOn ℂ (fun y ↦ f (ψ (φ (τ j))) y) (ball (z (φ (τ j))) (r / 2)) :=
      hev_ball.mono fun j hj ↦ (hf _).mono (hj.trans hK'U)
    have hdiv_ball : ∀ M : ℝ, ∀ᶠ j in atTop,
        ∀ y ∈ ball (z (φ (τ j))) (r / 2), M ≤ ‖f (ψ (φ (τ j))) y‖ := fun M ↦ by
      filter_upwards [hτ.tendsto_atTop.eventually (hdiv M K' hK'U hK'_cpt), hev_ball]
        with j hj hsub y hy using hj y (hsub hy)
    have hinv_zero := tendsto_norm_fderiv_inv_zero hr2 hF_diff hdiv_ball
    have hle_inv : ∀ᶠ j in atTop,
        sphericalDeriv (f (ψ (φ (τ j)))) (z (φ (τ j))) ≤
          ‖fderiv ℂ (fun y ↦ (f (ψ (φ (τ j))) y)⁻¹) (z (φ (τ j)))‖ := by
      filter_upwards [hF_diff, hdiv_ball 1] with j hFj h1j
      have hmem : z (φ (τ j)) ∈ ball (z (φ (τ j))) (r / 2) := mem_ball_self hr2
      have hfat := (hFj _ hmem).differentiableAt (isOpen_ball.mem_nhds hmem)
      have hnz : f (ψ (φ (τ j))) (z (φ (τ j))) ≠ 0 := fun hz ↦ by
        have h1 := h1j _ hmem; rw [hz, norm_zero] at h1; linarith
      rw [norm_fderiv_inv_eq hfat hnz]
      exact le_mul_of_one_le_left (sphericalDeriv_nonneg _ _) (le_add_of_nonneg_right (sq_nonneg _))
    have hsph_zero : Tendsto
        (fun j ↦ sphericalDeriv (f (ψ (φ (τ j)))) (z (φ (τ j)))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_zero
        (Eventually.of_forall fun _ ↦ sphericalDeriv_nonneg _ _) hle_inv
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_atTop_of_subseq_ge hφ hτ hsph) 0 hsph_zero

/-- **Full Marty normal-families criterion**: on an open preconnected subset `U` of a proper
complex normed space `E`, a sequence of holomorphic functions is a normal family on `U` if and
only if its spherical derivatives are uniformly bounded on every compact subset `K ⊆ U`. -/
theorem isNormalFamilyOn_iff_bounded_sphericalDeriv [ProperSpace E] {U : Set E}
    (hU : IsOpen U) (hconn : IsPreconnected U) {f : ℕ → E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) :
    IsNormalFamilyOn f U ↔
      ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, sphericalDeriv (f n) z ≤ M :=
  ⟨fun hnorm ↦ bounded_sphericalDeriv_of_isNormalFamilyOn hU hf hnorm,
    fun hbd ↦ isNormalFamilyOn_of_bounded_sphericalDeriv hU hconn hf hbd⟩

/-- **Localization of normality**: on an open preconnected subset `U` of a proper complex normed
space `E`, a sequence of holomorphic functions is normal on `U` if and only if it is normal at
every point `ζ₀ ∈ U`. -/
theorem isNormalFamilyOn_iff_forall_isNormalFamilyAt [ProperSpace E] {U : Set E}
    (hU : IsOpen U) (hconn : IsPreconnected U) {f : ℕ → E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) :
    IsNormalFamilyOn f U ↔ ∀ ζ₀ ∈ U, IsNormalFamilyAt f U ζ₀ := by
  constructor
  · exact fun h ζ₀ hz₀ ↦ h.isNormalFamilyAt hU hz₀
  · intro hloc
    refine isNormalFamilyOn_of_bounded_sphericalDeriv hU hconn hf fun K hKU hK ↦ ?_
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ hx ↦ hx.elim⟩
    have hball_bd : ∀ z : E, ∃ r > 0, ∃ M : ℝ,
        z ∈ K → (ball z r ⊆ U ∧ ∀ n, ∀ w ∈ ball z r, sphericalDeriv (f n) w ≤ M) := by
      intro z
      by_cases hzK : z ∈ K
      · obtain ⟨r, hr, hsub, hnorm_ball⟩ := (isNormalFamilyAt_iff f U z).mp (hloc z (hKU hzK))
        have hcpt : IsCompact (closedBall z (r / 2)) := isCompact_closedBall z (r / 2)
        have hcb_sub : closedBall z (r / 2) ⊆ ball z r := closedBall_subset_ball (by linarith)
        obtain ⟨M, hM⟩ := bounded_sphericalDeriv_of_isNormalFamilyOn isOpen_ball
          (fun n ↦ (hf n).mono hsub) hnorm_ball (closedBall z (r / 2)) hcb_sub hcpt
        exact ⟨r / 2, half_pos hr, M, fun _ ↦
          ⟨(ball_subset_closedBall.trans hcb_sub).trans hsub,
            fun n w hw ↦ hM n w (ball_subset_closedBall hw)⟩⟩
      · exact ⟨1, one_pos, 0, fun h ↦ (hzK h).elim⟩
    choose r hr M hM using hball_bd
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover_image
      (fun z _ ↦ isOpen_ball) (fun z hz ↦ mem_biUnion hz (mem_ball_self (hr z)))
    have hkne : ht.2.1.toFinset.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hKne
      obtain ⟨z, hzt, _⟩ := mem_iUnion₂.mp (ht.2.2 hz₀)
      exact ⟨z, ht.2.1.mem_toFinset.mpr hzt⟩
    let M₀ : ℝ := ht.2.1.toFinset.sup' hkne M
    refine ⟨M₀, fun n w hw ↦ ?_⟩
    obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.mp (ht.2.2 hw)
    exact ((hM z (ht.1 hzt)).2 n w hwz).trans
      (Finset.le_sup' M (ht.2.1.mem_toFinset.mpr hzt))

/-- **Spherical-derivative blow-up at a point of non-normality**: if `f` fails to be normal at
`ζ₀ ∈ U`, then there exist a strictly monotone subsequence `φ` and points `w k → ζ₀` such that
`sphericalDeriv (f (φ k)) (w k) → ∞`. -/
theorem exists_tendsto_sphericalDeriv_of_not_isNormalFamilyAt [ProperSpace E] {U : Set E}
    (hU : IsOpen U) {ζ₀ : E} (hz₀ : ζ₀ ∈ U) {f : ℕ → E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) (hnot : ¬ IsNormalFamilyAt f U ζ₀) :
    ∃ (φ : ℕ → ℕ) (w : ℕ → E),
      StrictMono φ ∧ Tendsto w atTop (𝓝 ζ₀) ∧
        Tendsto (fun k ↦ sphericalDeriv (f (φ k)) (w k)) atTop atTop := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU ζ₀ hz₀
  have hstep : ∀ k N : ℕ, ∃ n ≥ N, ∃ w ∈ ball ζ₀ (r₀ / ((k : ℝ) + 1)),
      (k : ℝ) + 1 ≤ sphericalDeriv (f n) w := by
    intro k N
    let rk : ℝ := r₀ / ((k : ℝ) + 1)
    have hrk : 0 < rk := div_pos hr₀ (by positivity)
    have hsub : ball ζ₀ rk ⊆ U := (ball_subset_ball (div_le_self hr₀.le (by linarith))).trans hball₀
    have hnot_ball : ¬ IsNormalFamilyOn f (ball ζ₀ rk) :=
      fun hnorm ↦ hnot ((isNormalFamilyAt_iff f U ζ₀).mpr ⟨rk, hrk, hsub, hnorm⟩)
    have hunb_all : ¬ ∀ K ⊆ ball ζ₀ rk, IsCompact K →
        ∃ M : ℝ, ∀ n, ∀ z ∈ K, sphericalDeriv (f n) z ≤ M := fun hbd ↦
      hnot_ball (isNormalFamilyOn_of_bounded_sphericalDeriv isOpen_ball
        (convex_ball ζ₀ rk).isPreconnected (fun n ↦ (hf n).mono hsub) hbd)
    have hunb_K : ∃ K ⊆ ball ζ₀ rk, IsCompact K ∧
        ¬ ∃ M : ℝ, ∀ n, ∀ z ∈ K, sphericalDeriv (f n) z ≤ M := by
      by_contra hnone
      exact hunb_all fun K hKU hK ↦ by_contra fun hn ↦ hnone ⟨K, hKU, hK, hn⟩
    obtain ⟨K, hKU, hK, hunbK⟩ := hunb_K
    obtain ⟨n, hnN, w, hwK, hwM⟩ :=
      exists_ge_sphericalDeriv_on_compact isOpen_ball (fun n ↦ (hf n).mono hsub) hKU hK hunbK
        N ((k : ℝ) + 1)
    exact ⟨n, hnN, w, hKU hwK, hwM⟩
  obtain ⟨φ, w, hmono, hw_spec⟩ := exists_strictMono_pair_of_step
    (fun k n w ↦ w ∈ ball ζ₀ (r₀ / ((k : ℝ) + 1)) ∧ (k : ℝ) + 1 ≤ sphericalDeriv (f n) w)
    hstep
  refine ⟨φ, w, hmono, ?_, tendsto_atTop_mono (fun k ↦ (hw_spec k).2)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hr₀)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_ball := (hw_spec k).1
  rw [mem_ball] at hk_ball
  have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
  calc
    dist (w k) ζ₀ < r₀ / ((k : ℝ) + 1) := hk_ball
    _ = r₀ * (1 / ((k : ℝ) + 1)) := by ring
    _ ≤ r₀ * (1 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 hr₀.le
    _ < r₀ * (ε / r₀) := mul_lt_mul_of_pos_left hN hr₀
    _ = ε := mul_div_cancel₀ ε hr₀.ne'

end MartyEquivalence

section ZalcmanLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma exists_max_weighted_sphericalDeriv [ProperSpace E] {U : Set E}
    (hU : IsOpen U) {ζ₀ w : E} {r : ℝ} (hr : 0 < r) (hsub : closedBall ζ₀ r ⊆ U)
    (hw : ‖w - ζ₀‖ < r) {fn : E → ℂ} (hfn : DifferentiableOn ℂ fn U)
    (hsph_w : 1 ≤ sphericalDeriv fn w) :
    ∃ ζ ∈ ball ζ₀ r, 0 < sphericalDeriv fn ζ ∧
      Real.sqrt (sphericalDeriv fn w) * ((r - ‖w - ζ₀‖) * Real.sqrt (sphericalDeriv fn w)) ≤
        (r - ‖ζ - ζ₀‖) * sphericalDeriv fn ζ ∧
      ∀ z ∈ closedBall ζ₀ r,
        (r - ‖z - ζ₀‖) * sphericalDeriv fn z ≤ (r - ‖ζ - ζ₀‖) * sphericalDeriv fn ζ := by
  let Φ : E → ℝ := fun z ↦ (r - ‖z - ζ₀‖) * sphericalDeriv fn z
  have hΦ_cont : ContinuousOn Φ (closedBall ζ₀ r) :=
    (continuousOn_const.sub (continuous_id.sub continuous_const).norm.continuousOn).mul
      ((continuousOn_sphericalDeriv hU hfn).mono hsub)
  obtain ⟨ζ, hζ_cb, hmax⟩ :=
    (isCompact_closedBall ζ₀ r).exists_isMaxOn ⟨ζ₀, mem_closedBall_self hr.le⟩ hΦ_cont
  have hΦ_ge_w : Φ w ≤ Φ ζ := hmax (by rw [mem_closedBall, dist_eq_norm]; exact hw.le)
  have hΦ_pos : 0 < Φ w := mul_pos (sub_pos.mpr hw) (by linarith)
  have hζ_ball : ζ ∈ ball ζ₀ r := by
    rw [mem_ball, dist_eq_norm]; rw [mem_closedBall, dist_eq_norm] at hζ_cb
    refine lt_of_le_of_ne hζ_cb fun heq ↦ ?_
    have hzero : Φ ζ = 0 := by simp [Φ, heq]
    linarith
  have hζ_sub_pos : 0 < r - ‖ζ - ζ₀‖ := by rw [mem_ball, dist_eq_norm] at hζ_ball; linarith
  have hsph_pos : 0 < sphericalDeriv fn ζ := by
    by_contra hle; push Not at hle
    have hnp : Φ ζ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hζ_sub_pos.le hle
    linarith
  refine ⟨ζ, hζ_ball, hsph_pos, ?_, fun z hz ↦ hmax hz⟩
  calc
    Real.sqrt (sphericalDeriv fn w) * ((r - ‖w - ζ₀‖) * Real.sqrt (sphericalDeriv fn w))
      = (r - ‖w - ζ₀‖) * (Real.sqrt (sphericalDeriv fn w) ^ 2) := by ring
    _ = Φ w := by rw [Real.sq_sqrt (by linarith)]
    _ ≤ Φ ζ := hΦ_ge_w

private lemma not_diverge_univ_of_sphericalDeriv_origin_one [ProperSpace E] {G : ℕ → E → ℂ}
    (hG_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (G k) (ball (0 : E) 1))
    (hG_sph0 : ∀ k, sphericalDeriv (G k) 0 = 1)
    (hdiv : ∀ M : ℝ, ∀ K : Set E, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, M ≤ ‖G k z‖) : False := by
  have hdiv_ball : ∀ M : ℝ, ∀ᶠ k in atTop, ∀ y ∈ ball (0 : E) 1, M ≤ ‖G k y‖ := fun M ↦
    (hdiv M (closedBall (0 : E) 1) (isCompact_closedBall 0 1)).mono fun _ hk y hy ↦
      hk y (ball_subset_closedBall hy)
  have hinv_zero := tendsto_norm_fderiv_inv_zero (c := fun _ ↦ (0 : E)) one_pos hG_diff hdiv_ball
  have hge_one : ∀ᶠ k in atTop, 1 ≤ ‖fderiv ℂ (fun y ↦ (G k y)⁻¹) 0‖ := by
    filter_upwards [hG_diff, hdiv_ball 1] with k hGk h1k
    have h0 : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self one_pos
    have hG0 := (hGk 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
    have hnz : G k 0 ≠ 0 := fun hz ↦ by have h1 := h1k 0 h0; rw [hz, norm_zero] at h1; linarith
    rw [norm_fderiv_inv_eq hG0 hnz, hG_sph0 k, mul_one]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hcontra : (1 : ℝ) ≤ 0 := ge_of_tendsto hinv_zero hge_one
  linarith

private lemma rescaled_mem_ball_of_lt {ζ₀ ζ : E} {r ρ R : ℝ} (hρ : 0 < ρ)
    (hR : ‖ζ - ζ₀‖ + ρ * R ≤ r) {z : E} (hz : z ∈ ball (0 : E) R) :
    ζ + (ρ : ℂ) • z ∈ ball ζ₀ r := by
  rw [mem_ball, dist_eq_norm]
  have hnorm_rho : ‖(ρ : ℂ)‖ = ρ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hlt : ρ * ‖z‖ < ρ * R := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hρ
  calc ‖(ζ + (ρ : ℂ) • z) - ζ₀‖ = ‖(ζ - ζ₀) + (ρ : ℂ) • z‖ := by congr 1; abel
    _ ≤ ‖ζ - ζ₀‖ + ρ * ‖z‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, hnorm_rho])
    _ < r := by linarith

private lemma exists_zalcman_rescaling_params [ProperSpace E] {U : Set E}
    (hU : IsOpen U) {ζ₀ : E} (hz₀ : ζ₀ ∈ U) {f : ℕ → E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) {w : ℕ → E}
    (hw : Tendsto w atTop (𝓝 ζ₀))
    (hsph : Tendsto (fun n ↦ sphericalDeriv (f n) (w n)) atTop atTop) :
    ∃ (N : ℕ) (r : ℕ → ℝ) (ζ_s : ℕ → E) (ρ_s : ℕ → ℝ) (R_s : ℕ → ℝ),
      (∀ m, 0 < r m ∧ closedBall ζ₀ (r m) ⊆ U) ∧
      (∀ m, ζ_s m ∈ ball ζ₀ (r m) ∧ ζ_s m ∈ U) ∧
      (∀ m, 0 < sphericalDeriv (f (m + N)) (ζ_s m) ∧
        ρ_s m = (sphericalDeriv (f (m + N)) (ζ_s m))⁻¹ ∧ 0 < ρ_s m) ∧
      (∀ m, r m - ‖ζ_s m - ζ₀‖ = ρ_s m * R_s m) ∧
      (∀ m z, z ∈ closedBall ζ₀ (r m) →
        (r m - ‖z - ζ₀‖) * sphericalDeriv (f (m + N)) z ≤ R_s m) ∧
      Tendsto R_s atTop atTop ∧
      Tendsto ζ_s atTop (𝓝 ζ₀) ∧
      Tendsto ρ_s atTop (𝓝 0) := by
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU ζ₀ hz₀
  let r₀ : ℝ := r₁ / 2
  have hr₀ : 0 < r₀ := half_pos hr₁
  have hcb₀ : closedBall ζ₀ r₀ ⊆ U :=
    (closedBall_subset_ball (show r₀ < r₁ from half_lt_self hr₁)).trans hball₁
  have hsqrt_atTop := Real.tendsto_sqrt_atTop.comp hsph
  have hinv_sqrt_zero :
      Tendsto (fun n ↦ (Real.sqrt (sphericalDeriv (f n) (w n)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_atTop
  have hw_norm_zero : Tendsto (fun n ↦ ‖w n - ζ₀‖) atTop (𝓝 0) := by
    simpa [dist_eq_norm] using tendsto_iff_norm_sub_tendsto_zero.mp hw
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (hw_norm_zero.eventually (gt_mem_nhds (half_pos hr₀))).and
      ((hsph.eventually (eventually_ge_atTop 1)).and
        (hinv_sqrt_zero.eventually (gt_mem_nhds (half_pos hr₀))))
  let r : ℕ → ℝ := fun m ↦
    ‖w (m + N) - ζ₀‖ + (Real.sqrt (sphericalDeriv (f (m + N)) (w (m + N))))⁻¹
  have hr_pos : ∀ m, 0 < r m := fun m ↦ by
    have hm := hN (m + N) (Nat.le_add_left N m)
    have hsq_pos : 0 < Real.sqrt (sphericalDeriv (f (m + N)) (w (m + N))) :=
      Real.sqrt_pos.mpr (by linarith [hm.2.1])
    linarith [norm_nonneg (w (m + N) - ζ₀), inv_pos.mpr hsq_pos]
  have hr_lt : ∀ m, r m < r₀ := fun m ↦ by
    have hm := hN (m + N) (Nat.le_add_left N m)
    dsimp only [r]; linarith [hm.1, hm.2.2]
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (hw_norm_zero.comp (tendsto_add_atTop_nat N)).add
      (hinv_sqrt_zero.comp (tendsto_add_atTop_nat N))
  have hchoice : ∀ m : ℕ, ∃ ζm ∈ ball ζ₀ (r m),
      0 < sphericalDeriv (f (m + N)) ζm ∧
      Real.sqrt (sphericalDeriv (f (m + N)) (w (m + N))) ≤
        (r m - ‖ζm - ζ₀‖) * sphericalDeriv (f (m + N)) ζm ∧
      ∀ z ∈ closedBall ζ₀ (r m),
        (r m - ‖z - ζ₀‖) * sphericalDeriv (f (m + N)) z ≤
          (r m - ‖ζm - ζ₀‖) * sphericalDeriv (f (m + N)) ζm := fun m ↦ by
    have hm := hN (m + N) (Nat.le_add_left N m)
    have hsq_pos : 0 < Real.sqrt (sphericalDeriv (f (m + N)) (w (m + N))) :=
      Real.sqrt_pos.mpr (by linarith [hm.2.1])
    have hw_lt : ‖w (m + N) - ζ₀‖ < r m := by dsimp only [r]; linarith [inv_pos.mpr hsq_pos]
    obtain ⟨ζm, hζm_ball, hsph_pos, hge, hmax⟩ := exists_max_weighted_sphericalDeriv hU
      (hr_pos m) ((closedBall_subset_closedBall (hr_lt m).le).trans hcb₀) hw_lt (hf (m + N)) hm.2.1
    have hfac :
        (r m - ‖w (m + N) - ζ₀‖) * Real.sqrt (sphericalDeriv (f (m + N)) (w (m + N))) = 1 := by
      dsimp only [r]; field_simp [hsq_pos.ne']; ring
    rw [hfac, mul_one] at hge
    exact ⟨ζm, hζm_ball, hsph_pos, hge, hmax⟩
  choose ζ_s hζ_ball hζ_pos hR_ge hmax_s using hchoice
  let ρ_s : ℕ → ℝ := fun m ↦ (sphericalDeriv (f (m + N)) (ζ_s m))⁻¹
  let R_s : ℕ → ℝ := fun m ↦ (r m - ‖ζ_s m - ζ₀‖) * sphericalDeriv (f (m + N)) (ζ_s m)
  have hρ_pos : ∀ m, 0 < ρ_s m := fun m ↦ inv_pos.mpr (hζ_pos m)
  have hR_eq : ∀ m, r m - ‖ζ_s m - ζ₀‖ = ρ_s m * R_s m := fun m ↦ by
    dsimp only [ρ_s, R_s]; field_simp [(hζ_pos m).ne']
  have hR_atTop : Tendsto R_s atTop atTop :=
    tendsto_atTop_mono hR_ge (hsqrt_atTop.comp (tendsto_add_atTop_nat N))
  have hζ_U : ∀ m, ζ_s m ∈ U := fun m ↦
    hcb₀ (closedBall_subset_closedBall (hr_lt m).le (ball_subset_closedBall (hζ_ball m)))
  have hζ_lim : Tendsto ζ_s atTop (𝓝 ζ₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hr_tendsto.eventually (gt_mem_nhds hε))
    refine ⟨M, fun m hm ↦ (mem_ball.mp (hζ_ball m)).trans ?_⟩
    simpa [Real.dist_eq, sub_zero, abs_of_pos (hr_pos m)] using hM m hm
  have hρ_lim : Tendsto ρ_s atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr_tendsto
      (Eventually.of_forall fun m ↦ (hρ_pos m).le) (Eventually.of_forall fun m ↦ ?_)
    have h1 : 1 ≤ R_s m :=
      (Real.one_le_sqrt.mpr (hN (m + N) (Nat.le_add_left N m)).2.1).trans (hR_ge m)
    calc
      ρ_s m ≤ ρ_s m * R_s m := le_mul_of_one_le_right (hρ_pos m).le h1
      _ = r m - ‖ζ_s m - ζ₀‖ := (hR_eq m).symm
      _ ≤ r m := sub_le_self _ (norm_nonneg _)
  exact ⟨N, r, ζ_s, ρ_s, R_s,
    fun m ↦ ⟨hr_pos m, (closedBall_subset_closedBall (hr_lt m).le).trans hcb₀⟩,
    fun m ↦ ⟨hζ_ball m, hζ_U m⟩, fun m ↦ ⟨hζ_pos m, rfl, hρ_pos m⟩,
    hR_eq, hmax_s, hR_atTop, hζ_lim, hρ_lim⟩

/-- **Zalcman's Lemma in Several Complex Variables** (Dovbush 2020): given a sequence of
holomorphic functions `f n` on an open subset `U` of a proper complex normed space `E` and points
`w n → ζ₀ ∈ U` with `sphericalDeriv (f n) (w n) → ∞`, there exist a subsequence `φ`, centers
`ζ k → ζ₀`, scales `ρ k = (sphericalDeriv (f (φ k)) (ζ k))⁻¹ → 0`, and a non-constant entire
function `g : E → ℂ` such that `f (φ k) (ζ k + ρ k • z) → g z` locally uniformly on `E`,
`sphericalDeriv g 0 = 1`, and `sphericalDeriv g z ≤ sphericalDeriv g 0` for all `z : E`. -/
theorem zalcman_lemma_of_tendsto_sphericalDeriv [ProperSpace E] {U : Set E}
    (hU : IsOpen U) {ζ₀ : E} (hz₀ : ζ₀ ∈ U) {f : ℕ → E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) {w : ℕ → E}
    (hw : Tendsto w atTop (𝓝 ζ₀))
    (hsph : Tendsto (fun n ↦ sphericalDeriv (f n) (w n)) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (ζ : ℕ → E) (ρ : ℕ → ℝ) (g : E → ℂ),
      StrictMono φ ∧
      (∀ k, ζ k ∈ U ∧ 0 < sphericalDeriv (f (φ k)) (ζ k) ∧
        ρ k = (sphericalDeriv (f (φ k)) (ζ k))⁻¹) ∧
      Tendsto ζ atTop (𝓝 ζ₀) ∧
      Tendsto ρ atTop (𝓝 0) ∧
      (∀ R > 0, ∀ᶠ k in atTop, ∀ z ∈ ball (0 : E) R, ζ k + (ρ k : ℂ) • z ∈ U) ∧
      Differentiable ℂ g ∧
      ¬ (∃ c : ℂ, ∀ z, g z = c) ∧
      TendstoLocallyUniformlyOn (fun k z ↦ f (φ k) (ζ k + (ρ k : ℂ) • z)) g atTop Set.univ ∧
      (∀ z : E, sphericalDeriv g z ≤ sphericalDeriv g 0) ∧
      sphericalDeriv g 0 = 1 := by
  obtain ⟨N, r, ζ_s, ρ_s, R_s, hr_sub, hζ_mem, hρ_spec, hR_eq, hmax_s,
    hR_atTop, hζ_lim, hρ_lim⟩ := exists_zalcman_rescaling_params hU hz₀ hf hw hsph
  let G : ℕ → E → ℂ := fun m z ↦ f (m + N) (ζ_s m + (ρ_s m : ℂ) • z)
  have hG_maps : ∀ R > 0, ∀ᶠ m in atTop,
      ∀ z ∈ ball (0 : E) R, ζ_s m + (ρ_s m : ℂ) • z ∈ ball ζ₀ (r m) := by
    intro R hR
    filter_upwards [hR_atTop.eventually (eventually_ge_atTop R)] with m hmR z hz
    refine rescaled_mem_ball_of_lt (hρ_spec m).2.2 ?_ hz
    have hprod : ρ_s m * R ≤ ρ_s m * R_s m := mul_le_mul_of_nonneg_left hmR (hρ_spec m).2.2.le
    linarith [hR_eq m]
  have hG_diff : ∀ R > 0, ∀ᶠ m in atTop, DifferentiableOn ℂ (G m) (ball (0 : E) R) := by
    intro R hR
    filter_upwards [hG_maps R hR] with m hm z hz
    have hzU : ζ_s m + (ρ_s m : ℂ) • z ∈ U :=
      (hr_sub m).2 (ball_subset_closedBall (hm z hz))
    have hf_at : DifferentiableAt ℂ (f (m + N)) (ζ_s m + (ρ_s m : ℂ) • z) :=
      ((hf (m + N)) _ hzU).differentiableAt (hU.mem_nhds hzU)
    have haff : DifferentiableAt ℂ (fun w : E ↦ ζ_s m + (ρ_s m : ℂ) • w) z :=
      (differentiableAt_id.const_smul (ρ_s m : ℂ)).const_add (ζ_s m)
    exact (hf_at.comp z haff).differentiableWithinAt
  have hG_sph_bound : ∀ {m : ℕ} {z : E}, ‖z‖ < R_s m →
      sphericalDeriv (G m) z ≤ R_s m / (R_s m - ‖z‖) := fun {m z} hz ↦ by
    have hz_cb : ζ_s m + (ρ_s m : ℂ) • z ∈ closedBall ζ₀ (r m) := ball_subset_closedBall
      (rescaled_mem_ball_of_lt (hρ_spec m).2.2 (by linarith [hR_eq m]) (mem_ball_zero_iff.mpr hz))
    have hf_at : DifferentiableAt ℂ (f (m + N)) (ζ_s m + (ρ_s m : ℂ) • z) :=
      ((hf (m + N)) _ ((hr_sub m).2 hz_cb)).differentiableAt (hU.mem_nhds ((hr_sub m).2 hz_cb))
    have hnorm_rho : ‖(ρ_s m : ℂ)‖ = ρ_s m := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ_spec m).2.2]
    have hsph_eq : sphericalDeriv (G m) z =
        ρ_s m * sphericalDeriv (f (m + N)) (ζ_s m + (ρ_s m : ℂ) • z) := by
      have hcomp := sphericalDeriv_comp_affine (ρ_s m : ℂ) hf_at
      rw [hnorm_rho] at hcomp; exact hcomp
    have hdist_sub : ρ_s m * (R_s m - ‖z‖) ≤ r m - ‖(ζ_s m + (ρ_s m : ℂ) • z) - ζ₀‖ := by
      have htri : ‖(ζ_s m + (ρ_s m : ℂ) • z) - ζ₀‖ ≤ ‖ζ_s m - ζ₀‖ + ρ_s m * ‖z‖ := calc
        ‖(ζ_s m + (ρ_s m : ℂ) • z) - ζ₀‖ = ‖(ζ_s m - ζ₀) + (ρ_s m : ℂ) • z‖ := by congr 1; abel
        _ ≤ ‖ζ_s m - ζ₀‖ + ρ_s m * ‖z‖ :=
          (norm_add_le (ζ_s m - ζ₀) ((ρ_s m : ℂ) • z)).trans_eq (by rw [norm_smul, hnorm_rho])
      linarith [hR_eq m]
    have hmul := (mul_le_mul_of_nonneg_right hdist_sub (sphericalDeriv_nonneg _ _)).trans
      (hmax_s m _ hz_cb)
    rw [hsph_eq, le_div_iff₀ (sub_pos.mpr hz)]
    linarith
  have hG_ball : ∀ R > 0, ∃ M : ℝ, ∀ᶠ m in atTop,
      DifferentiableOn ℂ (G m) (ball (0 : E) R) ∧
        ∀ z ∈ ball (0 : E) R, sphericalDeriv (G m) z ≤ M := fun R hR ↦ ⟨2, by
    filter_upwards [hG_diff R hR, hR_atTop.eventually (eventually_ge_atTop (2 * R))]
      with m hm_diff hm_R
    refine ⟨hm_diff, fun z hz ↦ ?_⟩
    have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
    have hlt : ‖z‖ < R_s m := lt_of_lt_of_le hzR (by linarith)
    refine (hG_sph_bound hlt).trans ?_
    rw [div_le_iff₀ (sub_pos.mpr hlt)]; linarith⟩
  have hG_sph0 : ∀ m, sphericalDeriv (G m) 0 = 1 := fun m ↦ by
    have hf_at : DifferentiableAt ℂ (f (m + N)) (ζ_s m + (ρ_s m : ℂ) • (0 : E)) := by
      simpa using ((hf (m + N)) _ (hζ_mem m).2).differentiableAt (hU.mem_nhds (hζ_mem m).2)
    have hnorm_rho : ‖(ρ_s m : ℂ)‖ = ρ_s m := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ_spec m).2.2]
    have hcomp := sphericalDeriv_comp_affine (ρ_s m : ℂ) hf_at
    simp only [smul_zero, add_zero, hnorm_rho] at hcomp
    change sphericalDeriv (G m) 0 = _ at hcomp
    rw [hcomp, (hρ_spec m).2.1]
    exact inv_mul_cancel₀ (hρ_spec m).1.ne'
  obtain ⟨τ, hτ, hmarty⟩ := exists_subseq_marty_entire_of_eventually hG_ball
  rcases hmarty with ⟨g, hg_diff, hconv⟩ | hdiv
  · let φ : ℕ → ℕ := fun k ↦ τ k + N
    have hsph_conv : ∀ z : E,
        Tendsto (fun k ↦ sphericalDeriv (G (τ k)) z) atTop (𝓝 (sphericalDeriv g z)) := fun z ↦
      tendsto_sphericalDeriv_of_tendstoLocallyUniformlyOn isOpen_ball
        (hτ.tendsto_atTop.eventually (hG_diff (‖z‖ + 1) (by positivity)))
        (hconv.mono (subset_univ _)) (by simp)
    have hsph0 : sphericalDeriv g 0 = 1 :=
      tendsto_nhds_unique (hsph_conv 0) (tendsto_const_nhds.congr fun k ↦ (hG_sph0 (τ k)).symm)
    have hsph_le : ∀ z : E, sphericalDeriv g z ≤ sphericalDeriv g 0 := fun z ↦ by
      rw [hsph0]
      have hR_lim : Tendsto (fun k ↦ R_s (τ k)) atTop atTop := hR_atTop.comp hτ.tendsto_atTop
      have hratio : Tendsto (fun k ↦ R_s (τ k) / (R_s (τ k) - ‖z‖)) atTop (𝓝 1) := by
        have h1_sub : Tendsto (fun k ↦ 1 - ‖z‖ / R_s (τ k)) atTop (𝓝 ((1 : ℝ) - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hR_lim)
        have hinv := h1_sub.inv₀ (by norm_num)
        rw [sub_zero, inv_one] at hinv
        refine hinv.congr' ((hR_lim.eventually (eventually_gt_atTop ‖z‖)).mono fun k hk ↦ ?_)
        have hRk : R_s (τ k) ≠ 0 := by linarith [norm_nonneg z]
        field_simp [hRk]
      exact le_of_tendsto_of_tendsto (hsph_conv z) hratio
        ((hR_lim.eventually (eventually_gt_atTop ‖z‖)).mono fun _ hk ↦ hG_sph_bound hk)
    have hnonconst : ¬ (∃ c : ℂ, ∀ z, g z = c) := by
      rintro ⟨c, hc⟩
      have h0 : sphericalDeriv g 0 = 0 :=
        (sphericalDeriv_eq_zero_iff g 0).mpr (by rw [funext hc]; simp)
      linarith
    refine ⟨φ, fun k ↦ ζ_s (τ k), fun k ↦ ρ_s (τ k), g,
      fun _ _ hab ↦ Nat.add_lt_add_right (hτ hab) N,
      fun k ↦ ⟨(hζ_mem (τ k)).2, (hρ_spec (τ k)).1, (hρ_spec (τ k)).2.1⟩,
      hζ_lim.comp hτ.tendsto_atTop, hρ_lim.comp hτ.tendsto_atTop, ?_, hg_diff, hnonconst, hconv,
      hsph_le, hsph0⟩
    intro R hR
    filter_upwards [hτ.tendsto_atTop.eventually (hG_maps R hR)] with k hk z hz
    exact (hr_sub (τ k)).2 (ball_subset_closedBall (hk z hz))
  · exact (not_diverge_univ_of_sphericalDeriv_origin_one
      (hτ.tendsto_atTop.eventually (hG_diff 1 one_pos)) (fun k ↦ hG_sph0 (τ k)) hdiv).elim

/-- **Zalcman's Lemma at a point of non-normality**: if `f` fails to be normal at `ζ₀ ∈ U` on an
open subset `U` of a proper complex normed space `E`, then Zalcman rescaling yields a non-constant
entire limit `g : E → ℂ` with `sphericalDeriv g z ≤ sphericalDeriv g 0 = 1`. -/
theorem zalcman_lemma_at [ProperSpace E] {U : Set E}
    (hU : IsOpen U) {ζ₀ : E} (hz₀ : ζ₀ ∈ U) {f : ℕ → E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) (hnot : ¬ IsNormalFamilyAt f U ζ₀) :
    ∃ (φ : ℕ → ℕ) (ζ : ℕ → E) (ρ : ℕ → ℝ) (g : E → ℂ),
      StrictMono φ ∧
      (∀ k, ζ k ∈ U ∧ 0 < sphericalDeriv (f (φ k)) (ζ k) ∧
        ρ k = (sphericalDeriv (f (φ k)) (ζ k))⁻¹) ∧
      Tendsto ζ atTop (𝓝 ζ₀) ∧
      Tendsto ρ atTop (𝓝 0) ∧
      (∀ R > 0, ∀ᶠ k in atTop, ∀ z ∈ ball (0 : E) R, ζ k + (ρ k : ℂ) • z ∈ U) ∧
      Differentiable ℂ g ∧
      ¬ (∃ c : ℂ, ∀ z, g z = c) ∧
      TendstoLocallyUniformlyOn (fun k z ↦ f (φ k) (ζ k + (ρ k : ℂ) • z)) g atTop Set.univ ∧
      (∀ z : E, sphericalDeriv g z ≤ sphericalDeriv g 0) ∧
      sphericalDeriv g 0 = 1 := by
  obtain ⟨ψ, w, hψ, hw, hsph⟩ :=
    exists_tendsto_sphericalDeriv_of_not_isNormalFamilyAt hU hz₀ hf hnot
  obtain ⟨φ, ζ, ρ, g, hφ, hres⟩ :=
    zalcman_lemma_of_tendsto_sphericalDeriv hU hz₀ (fun k ↦ hf (ψ k)) hw hsph
  exact ⟨ψ ∘ φ, ζ, ρ, g, hψ.comp hφ, hres⟩

/-- **Zalcman's Lemma on open preconnected domains**: if `f` is not a normal family on an open
preconnected subset `U` of a proper complex normed space `E`, then there exists `ζ₀ ∈ U` admitting a
Zalcman rescaling sequence `f (φ k) (ζ k + ρ k • z)` converging locally uniformly on `E` to a
non-constant entire function `g` with `sphericalDeriv g z ≤ sphericalDeriv g 0 = 1`. -/
theorem zalcman_lemma [ProperSpace E] {U : Set E}
    (hU : IsOpen U) (hconn : IsPreconnected U) {f : ℕ → E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) (hnot : ¬ IsNormalFamilyOn f U) :
    ∃ (ζ₀ : E) (φ : ℕ → ℕ) (ζ : ℕ → E) (ρ : ℕ → ℝ) (g : E → ℂ),
      ζ₀ ∈ U ∧
      StrictMono φ ∧
      (∀ k, ζ k ∈ U ∧ 0 < sphericalDeriv (f (φ k)) (ζ k) ∧
        ρ k = (sphericalDeriv (f (φ k)) (ζ k))⁻¹) ∧
      Tendsto ζ atTop (𝓝 ζ₀) ∧
      Tendsto ρ atTop (𝓝 0) ∧
      (∀ R > 0, ∀ᶠ k in atTop, ∀ z ∈ ball (0 : E) R, ζ k + (ρ k : ℂ) • z ∈ U) ∧
      Differentiable ℂ g ∧
      ¬ (∃ c : ℂ, ∀ z, g z = c) ∧
      TendstoLocallyUniformlyOn (fun k z ↦ f (φ k) (ζ k + (ρ k : ℂ) • z)) g atTop Set.univ ∧
      (∀ z : E, sphericalDeriv g z ≤ sphericalDeriv g 0) ∧
      sphericalDeriv g 0 = 1 := by
  have hnot_at : ¬ ∀ ζ₀ ∈ U, IsNormalFamilyAt f U ζ₀ := fun h ↦
    hnot ((isNormalFamilyOn_iff_forall_isNormalFamilyAt hU hconn hf).mpr h)
  push Not at hnot_at
  obtain ⟨ζ₀, hz₀, hnot_ζ₀⟩ := hnot_at
  obtain ⟨φ, ζ, ρ, g, hdata⟩ := zalcman_lemma_at hU hz₀ hf hnot_ζ₀
  exact ⟨ζ₀, φ, ζ, ρ, g, hz₀, hdata⟩

end ZalcmanLemma

section Witness

private lemma opNorm_euclidean_proj_zero :
    ‖(EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simpa using PiLp.norm_apply_le v 0
  · have he : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by simp
    have hle := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).le_opNorm (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    simpa [he] using hle

/-- **Nontrivial Zalcman rescaling witness on `ℂ²`**: the family `f n z = (n + 1) * z 0` on
`ball (0 : EuclideanSpace ℂ (Fin 2)) 1` is not normal and admits the explicit Zalcman rescaling
`ζ k = 0`, `ρ k = (k + 1)⁻¹`, `g z = z 0`. -/
theorem exists_zalcman_rescaling_finTwo_witness :
    let f : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ := fun n z ↦ ((n + 1 : ℝ) : ℂ) * z 0
    (∀ n, DifferentiableOn ℂ (f n) (ball (0 : EuclideanSpace ℂ (Fin 2)) 1)) ∧
      ¬ IsNormalFamilyOn f (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) ∧
      ∃ (φ : ℕ → ℕ) (ζ : ℕ → EuclideanSpace ℂ (Fin 2)) (ρ : ℕ → ℝ)
          (g : EuclideanSpace ℂ (Fin 2) → ℂ),
        StrictMono φ ∧
        (∀ k, ζ k ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1 ∧
          0 < sphericalDeriv (f (φ k)) (ζ k) ∧
          ρ k = (sphericalDeriv (f (φ k)) (ζ k))⁻¹) ∧
        Tendsto ζ atTop (𝓝 0) ∧
        Tendsto ρ atTop (𝓝 0) ∧
        Differentiable ℂ g ∧
        ¬ (∃ c : ℂ, ∀ z, g z = c) ∧
        TendstoLocallyUniformlyOn (fun k z ↦ f (φ k) (ζ k + (ρ k : ℂ) • z)) g atTop Set.univ ∧
        (∀ z, sphericalDeriv g z ≤ sphericalDeriv g 0) ∧
        sphericalDeriv g 0 = 1 := by
  let f : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ := fun n z ↦ ((n + 1 : ℝ) : ℂ) * z 0
  let g : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ z 0
  have hf_diff : ∀ n, Differentiable ℂ (f n) := fun n ↦
    (((n + 1 : ℝ) : ℂ) • (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)).differentiable
  have hg_diff : Differentiable ℂ g :=
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).differentiable
  have hnot : ¬ IsNormalFamilyOn f (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
    intro hnorm
    obtain ⟨φ, hφ, ⟨h, _, hconv⟩ | hdiv⟩ :=
      (isNormalFamilyOn_iff f (ball 0 1)).mp hnorm id strictMono_id
    · let z₁ : EuclideanSpace ℂ (Fin 2) := (1 / 2 : ℂ) • EuclideanSpace.single (0 : Fin 2) 1
      have hz₁ : z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
        rw [mem_ball_zero_iff, norm_smul]; norm_num
      have heq : (fun k ↦ ‖f (φ k) z₁‖) = fun k ↦ ((φ k : ℝ) + 1) / 2 := by
        ext k
        have hpos : (0 : ℝ) ≤ (φ k : ℝ) + 1 := by positivity
        simp only [f, z₁, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
          smul_eq_mul, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_div,
          Complex.norm_ofNat, norm_one, abs_of_nonneg hpos]
        ring
      have hunb : Tendsto (fun k ↦ ‖f (φ k) z₁‖) atTop atTop := by
        rw [heq]
        exact ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add
          tendsto_const_nhds).atTop_div_const (by norm_num)
      exact not_tendsto_nhds_of_tendsto_atTop hunb ‖h z₁‖ (hconv.tendsto_at hz₁).norm
    · obtain ⟨k, hk⟩ := eventually_atTop.mp <| hdiv 1 {(0 : EuclideanSpace ℂ (Fin 2))}
        (singleton_subset_iff.mpr (mem_ball_self zero_lt_one)) isCompact_singleton
      have h0 := hk k le_rfl 0 (mem_singleton 0)
      simp only [f, PiLp.zero_apply, mul_zero, norm_zero] at h0; linarith
  have hsph_f0 : ∀ n : ℕ, sphericalDeriv (f n) 0 = (n : ℝ) + 1 := fun n ↦ by
    let L : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
      ((n + 1 : ℝ) : ℂ) • EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)
    have hL : HasFDerivAt (f n) L 0 := L.hasFDerivAt
    rw [sphericalDeriv_def, hL.fderiv]
    have h0 : f n 0 = 0 := by simp [f]
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [h0, norm_zero, norm_smul, opNorm_euclidean_proj_zero, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hpos]
    norm_num
  have hsph_g : ∀ z, sphericalDeriv g z ≤ sphericalDeriv g 0 := fun z ↦ by
    let L : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)
    have hL : HasFDerivAt g L z := L.hasFDerivAt
    rw [sphericalDeriv_finTwo_proj_zero, sphericalDeriv_def, hL.fderiv, opNorm_euclidean_proj_zero]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg ‖g z‖]) (by positivity)
  have hres_eq : ∀ (k : ℕ) (z : EuclideanSpace ℂ (Fin 2)),
      f (id k) ((fun _ : ℕ ↦ (0 : EuclideanSpace ℂ (Fin 2))) k +
        (((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)) • z) = g z := fun k z ↦ by
    have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [f, g, id_eq, zero_add, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_inv,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  refine ⟨fun n ↦ (hf_diff n).differentiableOn, hnot, id, fun _ ↦ 0,
    fun k ↦ ((k : ℝ) + 1)⁻¹, g, strictMono_id, fun k ↦ ?_, tendsto_const_nhds,
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
    hg_diff, ?_, ?_, hsph_g, sphericalDeriv_finTwo_proj_zero⟩
  · refine ⟨mem_ball_self zero_lt_one, ?_, ?_⟩
    · rw [hsph_f0]; positivity
    · rw [hsph_f0]; rfl
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc (EuclideanSpace.single (0 : Fin 2) 1)
    simp only [g, PiLp.zero_apply, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte] at h0 h1
    exact zero_ne_one (h0.trans h1.symm)
  · have hconst : TendstoLocallyUniformlyOn (fun _ : ℕ ↦ g) g atTop Set.univ :=
      (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
        Eventually.of_forall fun _ _ _ ↦ by simpa using hε).tendstoLocallyUniformlyOn
    exact hconst.congr fun k z _ ↦ (hres_eq k z).symm

/-- **Normal family admitting no Zalcman rescaling**: the constant sequence `f n z = z 0` on
`ball (0 : EuclideanSpace ℂ (Fin 2)) 1` is a normal family and admits no Zalcman rescaling
sequence with `ζ k → ζ₀`, `ρ k → 0`, and non-constant limit `g`. -/
theorem not_zalcman_rescaling_finTwo_proj :
    let f : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ := fun _ z ↦ z 0
    (∀ n, DifferentiableOn ℂ (f n) (ball (0 : EuclideanSpace ℂ (Fin 2)) 1)) ∧
      IsNormalFamilyOn f (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) ∧
      ¬ ∃ (ζ₀ : EuclideanSpace ℂ (Fin 2)) (φ : ℕ → ℕ)
          (ζ : ℕ → EuclideanSpace ℂ (Fin 2)) (ρ : ℕ → ℝ) (g : EuclideanSpace ℂ (Fin 2) → ℂ),
        ζ₀ ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1 ∧
        Tendsto ζ atTop (𝓝 ζ₀) ∧ Tendsto ρ atTop (𝓝 0) ∧
        ¬ (∃ c : ℂ, ∀ z, g z = c) ∧
        TendstoLocallyUniformlyOn (fun k z ↦ f (φ k) (ζ k + (ρ k : ℂ) • z)) g atTop Set.univ := by
  let f : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ := fun _ z ↦ z 0
  let L : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)
  refine ⟨fun _ ↦ L.differentiable.differentiableOn, ?_, ?_⟩
  · intro ψ _
    refine ⟨id, strictMono_id, Or.inl ⟨fun z ↦ z 0, L.differentiable.differentiableOn, ?_⟩⟩
    exact (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
      Eventually.of_forall fun _ _ _ ↦ by simpa [f] using hε).tendstoLocallyUniformlyOn
  · rintro ⟨ζ₀, φ, ζ, ρ, g, _, hζ, hρ, hnc, hconv⟩
    apply hnc
    refine ⟨ζ₀ 0, fun z ↦ ?_⟩
    have hζ0 : Tendsto (fun k ↦ ζ k 0) atTop (𝓝 (ζ₀ 0)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 0).continuousAt.tendsto.comp hζ
    have hρ0 : Tendsto (fun k ↦ (ρ k : ℂ) * z 0) atTop (𝓝 0) := by
      have hc : Tendsto (fun k ↦ (ρ k : ℂ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hρ
      simpa using hc.mul_const (z 0)
    have hlim_c : Tendsto (fun k ↦ f (φ k) (ζ k + (ρ k : ℂ) • z)) atTop (𝓝 (ζ₀ 0)) := by
      have heq : (fun k ↦ f (φ k) (ζ k + (ρ k : ℂ) • z)) = fun k ↦ ζ k 0 + (ρ k : ℂ) * z 0 := by
        ext k; simp [f]
      rw [heq]; simpa using hζ0.add hρ0
    exact tendsto_nhds_unique (hconv.tendsto_at (mem_univ z)) hlim_c

end Witness

end Complex
