module

public import PaperLib.Analysis.PDE.DirichletSpectrum
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.Semigroups.Generation.LimitSemigroup
public import TauCeti.MeasureTheory.Function.Lp.Order

import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Sobolev.W1p.Truncation

/-!
# The Dirichlet Laplacian Semigroup on $L^2(\Omega)$

Constructs the weak Dirichlet form, Lax–Milgram resolvent, self-adjoint $m$-dissipative Dirichlet
Laplacian generator, and Dirichlet Laplacian $C_0$-contraction semigroup on $L^2(\Omega)$ for an
arbitrary open subset $\Omega$ of a finite-dimensional real inner product space $E$, establishes
symmetry, positivity, and sub-Markovianity via Stampacchia truncation and Yosida approximation,
and identifies the semigroup with the spectral `modalParabolicSemigroup` whenever a monotone
Dirichlet eigenbasis exists.

## Main declarations

* `TauCeti.PDE.dirichletForm`, `TauCeti.PDE.isCoercive_dirichletForm`,
  `TauCeti.PDE.dirichletResolventW1p0`, `TauCeti.PDE.dirichletResolventL2`
* `TauCeti.PDE.smul_dirichletResolventL2_le_const`, `TauCeti.PDE.dirichletResolventL2_le_const`,
  `TauCeti.PDE.abs_dirichletResolventL2_le`, `TauCeti.PDE.dirichletResolventL2_nonneg`
* `TauCeti.PDE.dirichletLaplacianL2`, `TauCeti.PDE.isSelfAdjoint_dirichletLaplacianL2`,
  `TauCeti.PDE.isMDissipative_dirichletLaplacianL2`, `TauCeti.PDE.dirichletSemigroupL2`
* `TauCeti.PDE.hasSum_exp_yosida`, `TauCeti.PDE.isClosed_nonneg_Lp`,
  `TauCeti.PDE.dirichletSemigroupL2_symm`, `TauCeti.PDE.dirichletSemigroupL2_le_const`,
  `TauCeti.PDE.dirichletSemigroupL2_nonneg`, `TauCeti.PDE.dirichletSemigroupL2_mono`
* `TauCeti.PDE.dirichletResolventL2_basis`, `TauCeti.PDE.dirichletSemigroupL2_basis`,
  `TauCeti.PDE.dirichletSemigroupL2_eq_modalParabolicSemigroup`
-/

@[expose] public section
noncomputable section
namespace TauCeti.PDE

open Filter _root_.MeasureTheory NormedSpace Set TopologicalSpace TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Section 1: Weak Dirichlet form, Lax–Milgram resolvent, and $L^2$-semigroup -/

/-- The shifted Dirichlet form `a_λ(u, v) = ⟪∇u, ∇v⟫_{L²} + λ ⟪u, v⟫_{L²}` on `W^{1,2}_0(Ω)`. -/
def dirichletForm (Ω : Opens E) (lam : ℝ) :
    W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2 →L[ℝ] ℝ :=
  let sub := (w1p0Submodule (volume : Measure E) Ω 2).toSubmodule.subtypeL
  let gL := (W1p.gradient (mu := volume) (Omega := Ω) (p := 2)).comp sub
  let vL := W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
  (innerSL ℝ (E := Lp E 2 (volume.restrict (Ω : Set E)))).bilinearComp gL gL +
    lam • (innerSL ℝ (E := Lp ℝ 2 (volume.restrict (Ω : Set E)))).bilinearComp vL vL

/-- Definitional expansion of `dirichletForm` as a sum of continuous bilinear forms. -/
theorem dirichletForm_def (Ω : Opens E) (lam : ℝ) :
    dirichletForm Ω lam =
      (innerSL ℝ (E := Lp E 2 (volume.restrict (Ω : Set E)))).bilinearComp
          ((W1p.gradient (mu := volume) (Omega := Ω) (p := 2)).comp
            (w1p0Submodule (volume : Measure E) Ω 2).toSubmodule.subtypeL)
          ((W1p.gradient (mu := volume) (Omega := Ω) (p := 2)).comp
            (w1p0Submodule (volume : Measure E) Ω 2).toSubmodule.subtypeL) +
        lam • (innerSL ℝ (E := Lp ℝ 2 (volume.restrict (Ω : Set E)))).bilinearComp
          (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))
          (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) := by
  rfl

/-- Evaluation of `dirichletForm` in terms of `L²` inner products of weak gradients and values. -/
@[simp] theorem dirichletForm_apply (Ω : Opens E) (lam : ℝ) (u v : W1p0 volume Ω 2) :
    dirichletForm Ω lam u v =
      ⟪W1p.gradient (u : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ +
        lam * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  simp [dirichletForm]

/-- Integral representation of `dirichletForm` over `Ω`. -/
theorem dirichletForm_eq_setIntegral (Ω : Opens E) (lam : ℝ) (u v : W1p0 volume Ω 2) :
    dirichletForm Ω lam u v = ∫ x in (Ω : Set E),
      (⟪W1p.gradient (u : W1p volume Ω 2) x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ +
        lam * (W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x)) := by
  have h2 : Integrable (fun x ↦ lam * (W1p.value (u : W1p volume Ω 2) x *
      W1p.value (v : W1p volume Ω 2) x)) (volume.restrict (Ω : Set E)) :=
    ((Lp.memLp (W1p.value (u : W1p volume Ω 2))).integrable_mul
      (Lp.memLp (W1p.value (v : W1p volume Ω 2)))).const_mul lam
  rw [dirichletForm_apply, L2.inner_def, W1p.inner_value_eq_setIntegral, ← integral_const_mul,
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) _ _) h2]

/-- Symmetry of the Dirichlet form. -/
theorem dirichletForm_symm (Ω : Opens E) (lam : ℝ) (u v : W1p0 volume Ω 2) :
    dirichletForm Ω lam u v = dirichletForm Ω lam v u := by
  simp only [dirichletForm_apply, real_inner_comm]

/-- For every `λ > 0`, the shifted Dirichlet form is coercive on `W^{1,2}_0(Ω)` with constant
`min 1 λ`. -/
theorem isCoercive_dirichletForm (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam) :
    IsCoercive (dirichletForm Ω lam) := by
  refine ⟨min 1 lam, lt_min one_pos hlam, fun u ↦ ?_⟩
  rw [dirichletForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_assoc,
    ← sq, show ‖u‖ = ‖(u : W1p volume Ω 2)‖ from rfl,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : W1p volume Ω 2)]
  nlinarith [min_le_left 1 lam, min_le_right 1 lam,
    sq_nonneg ‖W1p.gradient (u : W1p volume Ω 2)‖, sq_nonneg ‖W1p.value (u : W1p volume Ω 2)‖]

/-- The weak Dirichlet resolvent into `W^{1,2}_0(Ω)`: for `λ > 0` and `f ∈ L²(Ω)`, the unique
`u ∈ W^{1,2}_0(Ω)` satisfying `a_λ(u, v) = ⟪f, v⟫` for all `v ∈ W^{1,2}_0(Ω)`. -/
def dirichletResolventW1p0 (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam) :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) →L[ℝ] W1p0 volume Ω 2 :=
  (isCoercive_dirichletForm Ω hlam).formSolutionMap
    (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))

/-- Definitional expansion of `dirichletResolventW1p0` via `IsCoercive.formSolutionMap`. -/
theorem dirichletResolventW1p0_def (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam) :
    dirichletResolventW1p0 Ω hlam =
      (isCoercive_dirichletForm Ω hlam).formSolutionMap
        (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) := (rfl)

/-- Weak Dirichlet variational equation for `dirichletResolventW1p0`. -/
theorem dirichletForm_dirichletResolventW1p0 (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) (v : W1p0 volume Ω 2) :
    dirichletForm Ω lam (dirichletResolventW1p0 Ω hlam f) v =
      ⟪f, W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  simp [dirichletResolventW1p0]

/-- Uniqueness of the weak Dirichlet solution in `W^{1,2}_0(Ω)`. -/
theorem eq_dirichletResolventW1p0 (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))} {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2,
      dirichletForm Ω lam u v = ⟪f, W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    u = dirichletResolventW1p0 Ω hlam f :=
  (isCoercive_dirichletForm Ω hlam).eq_formSolutionMap
    (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) fun v ↦ by simpa using hu v

/-- The `L²`-valued weak Dirichlet resolvent `R₂(λ) : L²(Ω) →L[ℝ] L²(Ω)` for `λ > 0`. -/
def dirichletResolventL2 (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam) :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp (dirichletResolventW1p0 Ω hlam)

/-- Definitional expansion of `dirichletResolventL2` as `W1p0.valueL ∘ dirichletResolventW1p0`. -/
theorem dirichletResolventL2_def (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam) :
    dirichletResolventL2 Ω hlam =
      (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp (dirichletResolventW1p0 Ω hlam) := by
  rfl

/-- Evaluation of `dirichletResolventL2` as the value component of `dirichletResolventW1p0`. -/
@[simp] theorem dirichletResolventL2_apply (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    dirichletResolventL2 Ω hlam f =
      W1p.value (dirichletResolventW1p0 Ω hlam f : W1p volume Ω 2) := by
  simp [dirichletResolventL2]

/-- Symmetry of `dirichletResolventL2` in `L²(Ω)`. -/
theorem dirichletResolventL2_symm (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    (f g : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ⟪dirichletResolventL2 Ω hlam f, g⟫_ℝ = ⟪f, dirichletResolventL2 Ω hlam g⟫_ℝ := by
  rw [dirichletResolventL2_apply, dirichletResolventL2_apply, real_inner_comm,
    ← dirichletForm_dirichletResolventW1p0 Ω hlam g, dirichletForm_symm,
    dirichletForm_dirichletResolventW1p0 Ω hlam f]

/-- `L²` contraction bound `λ ‖R₂(λ) f‖ ≤ ‖f‖`. -/
theorem mul_norm_dirichletResolventL2_le (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    lam * ‖dirichletResolventL2 Ω hlam f‖ ≤ ‖f‖ := by
  set u := dirichletResolventW1p0 Ω hlam f
  have hdiag := dirichletForm_dirichletResolventW1p0 Ω hlam f u
  rw [dirichletForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hdiag
  have hle : lam * ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2 ≤ ‖f‖ * ‖W1p.value (u : W1p volume Ω 2)‖ :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans (hdiag.trans_le (real_inner_le_norm _ _))
  rw [dirichletResolventL2_apply]
  rcases eq_or_lt_of_le (norm_nonneg (W1p.value (u : W1p volume Ω 2))) with h0 | _
  · simp [u, ← h0]
  · nlinarith

/-- Operator-norm bound `‖R₂(λ) f‖ ≤ λ⁻¹ ‖f‖`. -/
theorem norm_dirichletResolventL2_le (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ‖dirichletResolventL2 Ω hlam f‖ ≤ lam⁻¹ * ‖f‖ := by
  rw [inv_mul_eq_div, le_div_iff₀' hlam]; exact mul_norm_dirichletResolventL2_le Ω hlam f

/-- Operator norm bound `‖R₂(λ)‖ ≤ λ⁻¹`. -/
theorem opNorm_dirichletResolventL2_le (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam) :
    ‖dirichletResolventL2 Ω hlam‖ ≤ lam⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam.le)
    (norm_dirichletResolventL2_le Ω hlam)

private theorem eq_zero_of_inner_w1p0_eq_zero {Ω : Opens E}
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hf : ∀ w : W1p0 volume Ω 2, ⟪f, W1p.value (w : W1p volume Ω 2)⟫_ℝ = 0) : f = 0 := by
  have h0 : ∀ g : Lp ℝ 2 (volume.restrict (Ω : Set E)), ⟪f, g⟫_ℝ = 0 := fun g ↦
    W1p0.denseRange_valueL_two.induction_on g
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
      fun w ↦ by simpa [W1p0.valueL_apply] using hf w
  exact inner_self_eq_zero.mp (h0 f)

/-- Injectivity of `dirichletResolventL2`: if `R₂(λ) f = 0`, then `f = 0`. -/
theorem dirichletResolventL2_injective (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (dirichletResolventL2 Ω hlam) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  have hu0 : dirichletResolventW1p0 Ω hlam f = 0 := Subtype.ext <| W1p.ext_value (by
    rw [Submodule.coe_zero, map_zero]
    simpa [dirichletResolventL2_apply] using hf)
  refine eq_zero_of_inner_w1p0_eq_zero fun w ↦ ?_
  have h := dirichletForm_dirichletResolventW1p0 Ω hlam f w
  rw [hu0, map_zero, zero_apply] at h; exact h.symm

/-- First resolvent identity for `dirichletResolventL2`. -/
theorem dirichletResolventL2_sub_dirichletResolventL2 (Ω : Opens E) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) :
    dirichletResolventL2 Ω hlam - dirichletResolventL2 Ω hmu =
      (mu - lam) • ((dirichletResolventL2 Ω hlam).comp (dirichletResolventL2 Ω hmu)) := by
  ext f : 1
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, dirichletResolventL2_apply]
  have hW : dirichletResolventW1p0 Ω hlam f - dirichletResolventW1p0 Ω hmu f =
      (mu - lam) • dirichletResolventW1p0 Ω hlam (dirichletResolventL2 Ω hmu f) := by
    rw [← map_smul]; refine eq_dirichletResolventW1p0 Ω hlam fun v ↦ ?_
    rw [map_sub, sub_apply, dirichletForm_dirichletResolventW1p0 Ω hlam f v]
    have h1 := dirichletForm_dirichletResolventW1p0 Ω hmu f v
    rw [dirichletForm_apply] at h1 ⊢
    rw [inner_smul_left]; simp only [conj_trivial, dirichletResolventL2_apply]; linarith
  simpa only [map_sub, map_smul, W1p0.valueL_apply, dirichletResolventL2_apply] using
    congrArg (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) hW

private theorem nonneg_of_neg_le_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Lp ℝ 2 μ} (h : ∀ᵐ x ∂μ, (-f : Lp ℝ 2 μ) x ≤ 0) : 0 ≤ f :=
  (Lp.coeFn_nonneg f).1 <| by
    filter_upwards [h, Lp.coeFn_neg f] with x hx hn
    rw [hn, Pi.neg_apply] at hx; rw [Pi.zero_apply]; linarith

private theorem neg_le_zero_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Lp ℝ 2 μ} (hf : 0 ≤ f) : ∀ᵐ x ∂μ, (-f : Lp ℝ 2 μ) x ≤ 0 := by
  filter_upwards [(Lp.coeFn_nonneg f).2 hf, Lp.coeFn_neg f] with x hfx hn
  rw [hn, Pi.neg_apply]; rw [Pi.zero_apply] at hfx; linarith

/-- **Sub-Markovianity of the weak Dirichlet resolvent.** For `c ≥ 0`, if `f ≤ c` a.e. on `Ω`,
then `λ R₂(λ) f ≤ c` a.e. on `Ω`. -/
theorem smul_dirichletResolventL2_le_const (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    {c : ℝ} (hc : 0 ≤ c) {f : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set E), f x ≤ c) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), lam * dirichletResolventL2 Ω hlam f x ≤ c := by
  let μ := volume.restrict (Ω : Set E); set u := dirichletResolventW1p0 Ω hlam f; set k := c / lam
  have hk : 0 ≤ k := div_nonneg hc hlam.le
  set vW : W1p volume Ω 2 := W1p.posPartAbove ENNReal.ofNat_ne_top hk (u : W1p volume Ω 2)
  set v : W1p0 volume Ω 2 :=
    ⟨vW, W1p.posPartAbove_mem_w1p0Submodule ENNReal.ofNat_ne_top hk u.property⟩
  have hint_u : Integrable (fun x ↦ ⟪W1p.gradient (u : W1p volume Ω 2) x, W1p.gradient vW x⟫_ℝ +
      lam * (W1p.value (u : W1p volume Ω 2) x * W1p.value vW x)) μ :=
    (L2.integrable_inner (𝕜 := ℝ) _ _).add (((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul _)
  have hint_f : Integrable (fun x ↦ f x * W1p.value vW x) μ :=
    (Lp.memLp f).integrable_mul (Lp.memLp _)
  have hint_grad : Integrable (fun x ↦ ‖W1p.gradient vW x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (W1p.gradient vW)).aestronglyMeasurable).1
      (Lp.memLp (W1p.gradient vW))
  have hint_v : Integrable (fun x ↦ ‖W1p.gradient vW x‖ ^ 2 + lam * W1p.value vW x ^ 2) μ :=
    hint_grad.add (((Lp.memLp _).integrable_sq).const_mul lam)
  have hdiff : ∫ x, ((⟪W1p.gradient (u : W1p volume Ω 2) x, W1p.gradient vW x⟫_ℝ +
      lam * (W1p.value (u : W1p volume Ω 2) x * W1p.value vW x)) -
        f x * W1p.value vW x) ∂μ = 0 := by
    rw [integral_sub hint_u hint_f, ← dirichletForm_eq_setIntegral Ω lam u v,
      dirichletForm_dirichletResolventW1p0, L2.inner_def,
      show ∫ x, ⟪f x, W1p.value vW x⟫_ℝ ∂μ = ∫ x, f x * W1p.value vW x ∂μ from
        integral_congr_ae (ae_of_all _ fun _ ↦ by simp [RCLike.inner_apply, mul_comm]), sub_self]
  have hle : ∫ x, (‖W1p.gradient vW x‖ ^ 2 + lam * W1p.value vW x ^ 2) ∂μ ≤ 0 := by
    rw [← hdiff]; refine integral_mono_ae hint_v (hint_u.sub hint_f) ?_
    filter_upwards [hf, W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hk (u : W1p volume Ω 2),
      W1p.gradient_posPartAbove_ae ENNReal.ofNat_ne_top hk (u : W1p volume Ω 2)] with
      x hfx hval hgrad
    rw [hval, hgrad]
    by_cases hx : k < W1p.value (u : W1p volume Ω 2) x
    · rw [Set.indicator_of_mem (show x ∈ {y | k < W1p.value (u : W1p volume Ω 2) y} from hx),
        max_eq_left (sub_nonneg.mpr hx.le), real_inner_self_eq_norm_sq]
      nlinarith [mul_div_cancel₀ c hlam.ne',
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfx) (sub_nonneg.mpr hx.le)]
    · rw [Set.indicator_of_notMem (show x ∉ {y | k < W1p.value (u : W1p volume Ω 2) y} from hx),
        max_eq_right (sub_nonpos.mpr (not_lt.mp hx))]; simp
  rw [integral_add hint_grad
      (((Lp.memLp (W1p.value vW)).integrable_sq).const_mul lam), integral_const_mul,
    W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    W1p.integral_value_sq_eq_norm_value_sq] at hle
  have hv0 : W1p.value vW = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg ‖W1p.gradient vW‖, sq_nonneg ‖W1p.value vW‖]
  filter_upwards [W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hk (u : W1p volume Ω 2),
    Lp.coeFn_zero ℝ 2 μ] with x hvx hz
  rw [hv0, hz, Pi.zero_apply] at hvx; rw [dirichletResolventL2_apply]
  exact (mul_le_mul_of_nonneg_left
    (sub_nonpos.mp (by linarith [le_max_left (W1p.value (u : W1p volume Ω 2) x - k) 0]))
    hlam.le).trans_eq (mul_div_cancel₀ c hlam.ne')

/-- Pointwise upper bound for `dirichletResolventL2`: for `λ > 0` and `c ≥ 0`, if `f ≤ c` a.e. on
`Ω`, then `R₂(λ) f ≤ λ⁻¹ c` a.e. on `Ω`. -/
theorem dirichletResolventL2_le_const (Ω : Opens E) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set E), f x ≤ c) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), dirichletResolventL2 Ω hlam f x ≤ lam⁻¹ * c :=
  (smul_dirichletResolventL2_le_const Ω hlam hc hf).mono fun _ hx ↦ by
    rwa [inv_mul_eq_div, le_div_iff₀' hlam]

/-- Two-sided essential-supremum contraction for `dirichletResolventL2`: for `λ > 0`, if
`|f| ≤ M` a.e. on `Ω`, then `|R₂(λ) f| ≤ λ⁻¹ M` a.e. on `Ω`. -/
theorem abs_dirichletResolventL2_le (Ω : Opens E) {lam M : ℝ} (hlam : 0 < lam)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set E), |f x| ≤ M) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), |dirichletResolventL2 Ω hlam f x| ≤ lam⁻¹ * M := by
  by_cases hM : 0 ≤ M
  · have hpos := dirichletResolventL2_le_const Ω hlam hM (hf.mono fun _ hx ↦ le_of_abs_le hx)
    have hneg : ∀ᵐ x ∂volume.restrict (Ω : Set E),
        (-f : Lp ℝ 2 (volume.restrict (Ω : Set E))) x ≤ M := by
      filter_upwards [hf, Lp.coeFn_neg f] with x hx hn
      rw [hn, Pi.neg_apply]; exact (neg_le_abs _).trans hx
    filter_upwards [hpos, dirichletResolventL2_le_const Ω hlam hM hneg,
      Lp.coeFn_neg (dirichletResolventL2 Ω hlam f)] with x h1 h2 hn
    rw [map_neg, hn, Pi.neg_apply] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  · exact hf.mono fun x hx ↦ False.elim (hM ((abs_nonneg (f x)).trans hx))

/-- **Positivity of the weak Dirichlet resolvent.** If `0 ≤ f` in `L²(Ω)`, then `0 ≤ R₂(λ) f`. -/
theorem dirichletResolventL2_nonneg (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))} (hf : 0 ≤ f) :
    0 ≤ dirichletResolventL2 Ω hlam f :=
  nonneg_of_neg_le_zero <| by
    filter_upwards [smul_dirichletResolventL2_le_const Ω hlam le_rfl (neg_le_zero_of_nonneg hf)]
      with x hx; rw [map_neg] at hx; nlinarith

/-- The Dirichlet Laplacian `Δ_{D,2}` on `L²(Ω)` as a densely defined unbounded linear operator,
defined as the inverse shift `u = R₂(1) g ↦ u - g` of the unit weak Dirichlet resolvent. -/
def dirichletLaplacianL2 (Ω : Opens E) :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) →ₗ.[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)) where
  domain := LinearMap.range (dirichletResolventL2 Ω one_pos).toLinearMap
  toFun :=
    { toFun := fun u ↦ (u : Lp ℝ 2 (volume.restrict (Ω : Set E))) - Classical.choose u.property
      map_add' := fun u v ↦ by
        have hch : Classical.choose (u + v).property =
          Classical.choose u.property + Classical.choose v.property :=
          dirichletResolventL2_injective Ω one_pos <| by
            rw [map_add]; exact (Classical.choose_spec (u + v).property).trans
              (congrArg₂ (· +
                ·) (Classical.choose_spec u.property).symm (Classical.choose_spec v.property).symm)
        rw [hch, Submodule.coe_add]; abel
      map_smul' := fun c u ↦ by
        have hch : Classical.choose (c • u).property = c • Classical.choose u.property :=
          dirichletResolventL2_injective Ω one_pos <| by
            rw [map_smul]; exact (Classical.choose_spec (c • u).property).trans
              (congrArg (c • ·) (Classical.choose_spec u.property).symm)
        rw [hch, Submodule.coe_smul, RingHom.id_apply, smul_sub] }

/-- Definitional characterization of `(dirichletLaplacianL2 Ω).domain` as the range of `R₂(1)`. -/
theorem dirichletLaplacianL2_domain_def (Ω : Opens E) :
    (dirichletLaplacianL2 Ω).domain =
      LinearMap.range (dirichletResolventL2 Ω one_pos).toLinearMap := by
  rfl

/-- Definitional characterization of `dirichletLaplacianL2 Ω`: on `u = R₂(1) g`,
`Δ_{D,2} u = u - g`. -/
theorem dirichletLaplacianL2_def (Ω : Opens E) {u : (dirichletLaplacianL2 Ω).domain}
    {g : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hg : dirichletResolventL2 Ω one_pos g = u) :
    dirichletLaplacianL2 Ω u = (u : Lp ℝ 2 (volume.restrict (Ω : Set E))) - g := by
  rcases u with ⟨u, hu⟩
  have h1 : dirichletResolventL2 Ω one_pos (Classical.choose hu) = u := Classical.choose_spec hu
  change u - Classical.choose hu = u - g
  rw [dirichletResolventL2_injective Ω one_pos (h1.trans hg.symm)]

/-- The range of `dirichletResolventL2 Ω one_pos` lies in `(dirichletLaplacianL2 Ω).domain`. -/
theorem dirichletResolventL2_mem_domain (Ω : Opens E)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    dirichletResolventL2 Ω one_pos g ∈ (dirichletLaplacianL2 Ω).domain := ⟨g, rfl⟩

/-- Evaluation of `dirichletLaplacianL2` on the range of `dirichletResolventL2 Ω one_pos`. -/
theorem dirichletLaplacianL2_apply_resolvent_one (Ω : Opens E)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    dirichletLaplacianL2 Ω ⟨dirichletResolventL2 Ω one_pos g, dirichletResolventL2_mem_domain Ω g⟩
      = dirichletResolventL2 Ω one_pos g - g := by
  have hg : dirichletResolventL2 Ω one_pos g ∈
      LinearMap.range (dirichletResolventL2 Ω one_pos).toLinearMap := ⟨g, rfl⟩
  change dirichletResolventL2 Ω one_pos g - Classical.choose hg = _
  rw [dirichletResolventL2_injective Ω one_pos (Classical.choose_spec hg)]

/-- Variational characterization of the domain and action of `dirichletLaplacianL2`. -/
theorem mem_dirichletLaplacianL2_domain_iff (Ω : Opens E)
    (u : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    u ∈ (dirichletLaplacianL2 Ω).domain ↔
      ∃ uW : W1p0 volume Ω 2, W1p.value (uW : W1p volume Ω 2) = u ∧
        ∃ f : Lp ℝ 2 (volume.restrict (Ω : Set E)), ∀ v : W1p0 volume Ω 2,
          ⟪W1p.gradient (uW : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
            -⟪f, W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  change u ∈ LinearMap.range (dirichletResolventL2 Ω one_pos).toLinearMap ↔ _
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨uW, huW, f, hf⟩ ↦ ?_⟩
  · subst hg
    refine ⟨dirichletResolventW1p0 Ω one_pos g, (dirichletResolventL2_apply Ω one_pos g).symm,
      dirichletResolventL2 Ω one_pos g - g, fun v ↦ ?_⟩
    have h := dirichletForm_dirichletResolventW1p0 Ω one_pos g v
    rw [dirichletForm_apply, one_mul] at h
    rw [inner_sub_left, dirichletResolventL2_apply]; linarith
  · subst huW
    have huW := eq_dirichletResolventW1p0 Ω one_pos (u := uW)
      (f := W1p.value (uW : W1p volume Ω 2) - f) fun v ↦ by
        rw [dirichletForm_apply, one_mul, hf v, inner_sub_left]; ring
    exact ⟨W1p.value (uW : W1p volume Ω 2) - f, by simpa [dirichletResolventL2_apply] using
      (congrArg (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) huW).symm⟩

/-- For every `u ∈ dom(Δ_{D,2})`, there is a `W^{1,2}_0(Ω)` lift satisfying
`⟪∇u, ∇v⟫ = -⟪Δ_{D,2} u, v⟫` for all `v ∈ W^{1,2}_0(Ω)`. -/
theorem exists_w1p0_of_mem_dirichletLaplacianL2_domain (Ω : Opens E)
    (u : (dirichletLaplacianL2 Ω).domain) :
    ∃ uW : W1p0 volume Ω 2, W1p.value (uW : W1p volume Ω 2) = u ∧ ∀ v : W1p0 volume Ω 2,
      ⟪W1p.gradient (uW : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
        -⟪dirichletLaplacianL2 Ω u, W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  rcases u with ⟨u, hu⟩; obtain ⟨g, rfl⟩ : ∃ g, dirichletResolventL2 Ω one_pos g = u := hu
  refine ⟨dirichletResolventW1p0 Ω one_pos g, (dirichletResolventL2_apply Ω one_pos g).symm,
    fun v ↦ ?_⟩
  rw [dirichletLaplacianL2_apply_resolvent_one, inner_sub_left, dirichletResolventL2_apply]
  have h := dirichletForm_dirichletResolventW1p0 Ω one_pos g v
  rw [dirichletForm_apply, one_mul] at h; linarith

/-- Symmetry of the Dirichlet Laplacian on `L²(Ω)`. -/
theorem dirichletLaplacianL2_symm (Ω : Opens E) (u v : (dirichletLaplacianL2 Ω).domain) :
    ⟪dirichletLaplacianL2 Ω u, (v : Lp ℝ 2 (volume.restrict (Ω : Set E)))⟫_ℝ =
      ⟪(u : Lp ℝ 2 (volume.restrict (Ω : Set E))), dirichletLaplacianL2 Ω v⟫_ℝ := by
  obtain ⟨uW, huW, hu⟩ := exists_w1p0_of_mem_dirichletLaplacianL2_domain Ω u
  obtain ⟨vW, hvW, hv⟩ := exists_w1p0_of_mem_dirichletLaplacianL2_domain Ω v
  rw [← hvW, ← neg_neg ⟪dirichletLaplacianL2 Ω u, W1p.value (vW : W1p volume Ω 2)⟫_ℝ, ← hu vW,
    real_inner_comm (W1p.gradient (vW : W1p volume Ω 2)), hv uW, neg_neg, huW, real_inner_comm]

/-- The domain of `dirichletLaplacianL2` is dense in `L²(Ω)`. -/
theorem dense_dirichletLaplacianL2_domain (Ω : Opens E) :
    Dense ((dirichletLaplacianL2 Ω).domain : Set (Lp ℝ 2 (volume.restrict (Ω : Set E)))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  have h0 : ⟪dirichletResolventL2 Ω one_pos f, f⟫_ℝ = 0 := hf _ ⟨f, rfl⟩
  have hu := dirichletForm_dirichletResolventW1p0 Ω one_pos f (dirichletResolventW1p0 Ω one_pos f)
  rw [dirichletForm_apply, one_mul, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm, ← dirichletResolventL2_apply, h0] at hu
  refine dirichletResolventL2_injective Ω one_pos ((norm_eq_zero.mp ?_).trans (map_zero _).symm)
  nlinarith [norm_nonneg (dirichletResolventL2 Ω one_pos f),
    sq_nonneg ‖W1p.gradient (dirichletResolventW1p0 Ω one_pos f : W1p volume Ω 2)‖,
    sq_nonneg ‖W1p.value (dirichletResolventW1p0 Ω one_pos f : W1p volume Ω 2)‖,
    dirichletResolventL2_apply Ω one_pos f]

/-- Self-adjointness of `dirichletLaplacianL2 Ω` on `L²(Ω)`. -/
theorem isSelfAdjoint_dirichletLaplacianL2 (Ω : Opens E) :
    IsSelfAdjoint (dirichletLaplacianL2 Ω) := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hd := dense_dirichletLaplacianL2_domain Ω
  have hfa : (dirichletLaplacianL2 Ω).IsFormalAdjoint (dirichletLaplacianL2 Ω) :=
    dirichletLaplacianL2_symm Ω
  have hle : dirichletLaplacianL2 Ω ≤ (dirichletLaplacianL2 Ω).adjoint := hfa.le_adjoint hd
  refine le_antisymm ?_ hle
  refine ⟨fun y hy ↦ ?_, fun _ _ hxy ↦ (hle.2 hxy.symm).symm⟩
  set g := y - (dirichletLaplacianL2 Ω).adjoint ⟨y, hy⟩
  set u := dirichletResolventL2 Ω one_pos g
  have hu_mem : u ∈ (dirichletLaplacianL2 Ω).domain := dirichletResolventL2_mem_domain Ω g
  have hu_eq : u - dirichletLaplacianL2 Ω ⟨u, hu_mem⟩ = g := by
    rw [dirichletLaplacianL2_apply_resolvent_one, sub_sub_cancel]
  have hdiff : ∀ z : (dirichletLaplacianL2 Ω).domain,
      ⟪u - y, (z : Lp ℝ 2 (volume.restrict (Ω : Set E))) - dirichletLaplacianL2 Ω z⟫_ℝ = 0 := by
    intro z
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      ← dirichletLaplacianL2_symm Ω ⟨u, hu_mem⟩ z,
      ← (LinearPMap.adjoint_isFormalAdjoint hd) ⟨y, hy⟩ z]
    have h1 : ⟪u, (z : Lp ℝ 2 (volume.restrict (Ω : Set E)))⟫_ℝ -
        ⟪dirichletLaplacianL2 Ω ⟨u, hu_mem⟩, (z : Lp ℝ 2 (volume.restrict (Ω : Set E)))⟫_ℝ =
        ⟪g, (z : Lp ℝ 2 (volume.restrict (Ω : Set E)))⟫_ℝ := by rw [← inner_sub_left, hu_eq]
    have h2 : ⟪y, (z : Lp ℝ 2 (volume.restrict (Ω : Set E)))⟫_ℝ -
        ⟪(dirichletLaplacianL2 Ω).adjoint ⟨y, hy⟩, (z : Lp ℝ 2 (volume.restrict (Ω : Set E)))⟫_ℝ =
        ⟪g, (z : Lp ℝ 2 (volume.restrict (Ω : Set E)))⟫_ℝ := by rw [← inner_sub_left]
    linarith
  have huy : u - y = 0 := inner_self_eq_zero.mp <| by
    have hz := hdiff ⟨dirichletResolventL2 Ω one_pos (u - y),
      dirichletResolventL2_mem_domain Ω (u - y)⟩
    rwa [dirichletLaplacianL2_apply_resolvent_one, sub_sub_cancel] at hz
  rwa [← sub_eq_zero.mp huy]

/-- The Dirichlet Laplacian on `L²(Ω)` is `m`-dissipative. -/
theorem isMDissipative_dirichletLaplacianL2 (Ω : Opens E) :
    IsMDissipative (dirichletLaplacianL2 Ω) := by
  refine IsDissipative.isMDissipative (lambda := 1) ?_ one_pos fun g ↦
    ⟨⟨dirichletResolventL2 Ω one_pos g, dirichletResolventL2_mem_domain Ω g⟩, by
      dsimp only; rw [one_smul, dirichletLaplacianL2_apply_resolvent_one, sub_sub_cancel]⟩
  rw [isDissipative_iff_real_inner_nonpos]; intro u
  obtain ⟨uW, huW, hu⟩ := exists_w1p0_of_mem_dirichletLaplacianL2_domain Ω u
  rw [← huW]; have h := hu uW; rw [real_inner_self_eq_norm_sq] at h
  linarith [sq_nonneg ‖W1p.gradient (uW : W1p volume Ω 2)‖]

/-- For every `λ > 0`, `LinearPMap.resolvent (dirichletLaplacianL2 Ω) λ` equals
`dirichletResolventL2 Ω`. -/
theorem resolvent_eq_dirichletResolventL2 (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam) :
    LinearPMap.resolvent (dirichletLaplacianL2 Ω) lam = dirichletResolventL2 Ω hlam := by
  have hm := isMDissipative_dirichletLaplacianL2 Ω
  ext f : 1; set u := dirichletResolventW1p0 Ω hlam f
  have hu_mem : W1p.value (u : W1p volume Ω 2) ∈ (dirichletLaplacianL2 Ω).domain :=
    (mem_dirichletLaplacianL2_domain_iff Ω _).mpr ⟨u, rfl,
      lam • W1p.value (u : W1p volume Ω 2) - f, fun v ↦ by
        have h := dirichletForm_dirichletResolventW1p0 Ω hlam f v
        rw [dirichletForm_apply] at h; rw [inner_sub_left, inner_smul_left]; simp; linarith⟩
  have hu_act : dirichletLaplacianL2 Ω ⟨W1p.value (u : W1p volume Ω 2), hu_mem⟩ =
      lam • W1p.value (u : W1p volume Ω 2) - f := by
    obtain ⟨uW', huW', hact⟩ :=
      exists_w1p0_of_mem_dirichletLaplacianL2_domain Ω ⟨W1p.value (u : W1p volume Ω 2), hu_mem⟩
    obtain rfl : uW' = u := Subtype.ext (W1p.ext_value huW')
    refine sub_eq_zero.mp (eq_zero_of_inner_w1p0_eq_zero fun w ↦ ?_)
    rw [inner_sub_left, inner_sub_left, inner_smul_left]; simp only [conj_trivial]
    have h1 := hact w; have h2 := dirichletForm_dirichletResolventW1p0 Ω hlam f w
    rw [dirichletForm_apply] at h2; linarith
  have hinv := LinearPMap.resolvent_smul_sub_apply (hm.mem_continuousResolventSet hlam)
    ⟨W1p.value (u : W1p volume Ω 2), hu_mem⟩
  rw [hu_act, sub_sub_cancel] at hinv; simpa [dirichletResolventL2_apply] using hinv

/-- **The Dirichlet Laplacian contraction semigroup on `L²(Ω)`**. -/
def dirichletSemigroupL2 (Ω : Opens E) :
    ContractionSemigroup (Lp ℝ 2 (volume.restrict (Ω : Set E))) :=
  (isMDissipative_dirichletLaplacianL2 Ω).yosidaLimitSemigroup (dense_dirichletLaplacianL2_domain Ω)

/-- Definitional construction of `dirichletSemigroupL2` as the Yosida limit semigroup of
`dirichletLaplacianL2`. -/
theorem dirichletSemigroupL2_def (Ω : Opens E) :
    dirichletSemigroupL2 Ω =
      (isMDissipative_dirichletLaplacianL2 Ω).yosidaLimitSemigroup
        (dense_dirichletLaplacianL2_domain Ω) := by
  rfl

/-- The generator of `dirichletSemigroupL2 Ω` is `dirichletLaplacianL2 Ω`. -/
@[simp] theorem dirichletSemigroupL2_generator_eq (Ω : Opens E) :
    (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.generator = dirichletLaplacianL2 Ω :=
  (isMDissipative_dirichletLaplacianL2 Ω).yosidaLimitSemigroup_generator
    (dense_dirichletLaplacianL2_domain Ω)

/-- The semigroup resolvent of `dirichletSemigroupL2 Ω` at `λ > 0` equals
`dirichletResolventL2 Ω`. -/
@[simp] theorem dirichletSemigroupL2_resolvent (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam) :
    (dirichletSemigroupL2 Ω).resolvent lam hlam = dirichletResolventL2 Ω hlam := by
  rw [← (dirichletSemigroupL2 Ω).generator_resolvent_eq hlam, dirichletSemigroupL2_generator_eq,
    resolvent_eq_dirichletResolventL2 Ω hlam]

/-- Strong convergence of Yosida exponentials to `dirichletSemigroupL2 Ω t f` as `λ → ∞`. -/
theorem tendsto_exp_yosidaApproximation_dirichletSemigroupL2 (Ω : Opens E) (t : ℝ≥0)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    Tendsto
      (fun lam : ℝ ↦ exp ((t : ℝ) • LinearPMap.yosidaApproximation (dirichletLaplacianL2 Ω) lam) f)
      atTop (𝓝 (dirichletSemigroupL2 Ω t f)) :=
  (isMDissipative_dirichletLaplacianL2 Ω).tendsto_yosidaLimitSemigroup
    (dense_dirichletLaplacianL2_domain Ω) t f

private theorem hasSum_real_exp (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

/-- Power-series expansion of `exp (t • A.yosidaApproximation λ) f` in terms of iterates of the
normalized resolvent `λ • A.resolvent λ` on a real Banach space. -/
theorem hasSum_exp_yosida {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : X →ₗ.[ℝ] X) (lam t : ℝ) (f : X) :
    HasSum (fun k : ℕ ↦ (Real.exp (-(t * lam)) * (t * lam) ^ k / (k.factorial : ℝ)) •
        ((lam • LinearPMap.resolvent A lam) ^ k) f)
      (exp (t • LinearPMap.yosidaApproximation A lam) f) := by
  rw [exp_yosidaApproximation, NormedSpace.exp_real_smul_one, mul_apply_eq_comp, smul_apply,
    one_apply_eq_self]
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  have hexp : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ •
      ((t * lam ^ 2) • LinearPMap.resolvent A lam) ^ k)
      (exp ((t * lam ^ 2) • LinearPMap.resolvent A lam)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((t * lam ^ 2) • LinearPMap.resolvent A lam)
  refine (((ContinuousLinearMap.apply ℝ _ f).hasSum hexp).const_smul
    (Real.exp (-(t * lam)))).congr_fun fun k ↦ ?_
  simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_pow, smul_smul]; congr 1
  rw [mul_pow, mul_pow, show (lam ^ 2) ^ k = lam ^ k * lam ^ k by rw [← pow_mul, two_mul, pow_add]]
  ring

private theorem clm_pow_preserves {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X → Prop} {T : X →L[ℝ] X} (hT : ∀ x, P x → P (T x)) (k : ℕ) {x : X} (hx : P x) :
    P ((T ^ k) x) :=
  Nat.rec (by simpa [ContinuousLinearMap.one_def] using hx)
    (fun _ ih ↦ by rw [pow_succ', mul_apply_eq_comp]; exact hT _ ih) k

private theorem isClosed_ae_le_const {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (c : ℝ) : IsClosed {f : Lp ℝ p μ | ∀ᵐ x ∂μ, f x ≤ c} := by
  rw [← isSeqClosed_iff_isClosed]; intro u f hu hlim
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.mpr fun k ↦ hu (ns k)] with x hx hle; exact le_of_tendsto' hx hle

/-- The nonnegative cone `{g : Lp ℝ p μ | 0 ≤ g}` is closed in `L^p(μ)` for every `1 ≤ p`. -/
theorem isClosed_nonneg_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] : IsClosed {g : Lp ℝ p μ | 0 ≤ g} := by
  convert (isClosed_ae_le_const (p := p) (μ := μ) 0).preimage continuous_neg using 1
  ext g; simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← Lp.coeFn_nonneg]
  constructor <;> intro h <;> filter_upwards [h, Lp.coeFn_neg g] with x hx hn
  · rw [hn, Pi.neg_apply]; rw [Pi.zero_apply] at hx; linarith
  · rw [hn, Pi.neg_apply] at hx; rw [Pi.zero_apply]; linarith

/-- **Symmetry of `dirichletSemigroupL2`.** -/
theorem dirichletSemigroupL2_symm (Ω : Opens E) (t : ℝ≥0)
    (f g : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ⟪dirichletSemigroupL2 Ω t f, g⟫_ℝ = ⟪f, dirichletSemigroupL2 Ω t g⟫_ℝ := by
  refine tendsto_nhds_unique (((continuous_id.inner continuous_const).tendsto _).comp
      (tendsto_exp_yosidaApproximation_dirichletSemigroupL2 Ω t f))
    ((((continuous_const.inner continuous_id).tendsto _).comp
      (tendsto_exp_yosidaApproximation_dirichletSemigroupL2 Ω t g)).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  set S := lam • LinearPMap.resolvent (dirichletLaplacianL2 Ω) lam
  have hS : ∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ := fun u v ↦ by
    simp only [S, resolvent_eq_dirichletResolventL2 Ω hlam, smul_apply, real_inner_smul_left,
      real_inner_smul_right, dirichletResolventL2_symm]
  have hpow : ∀ k u v, ⟪(S ^ k) u, v⟫_ℝ = ⟪u, (S ^ k) v⟫_ℝ := fun k ↦ by
    induction k with
    | zero => intro _ _; simp [ContinuousLinearMap.one_def]
    | succ k ih =>
      intro u v
      rw [pow_succ', mul_apply_eq_comp, hS, ih, ← mul_apply_eq_comp, ← pow_succ, pow_succ']
  refine tendsto_nhds_unique
    ((innerSL ℝ f).hasSum (hasSum_exp_yosida (dirichletLaplacianL2 Ω) lam t g)).tendsto_sum_nat
    ((((innerSL ℝ).flip g).hasSum
      (hasSum_exp_yosida (dirichletLaplacianL2 Ω) lam t f)).tendsto_sum_nat.congr
      fun N ↦ Finset.sum_congr rfl fun k _ ↦ by
        simp only [ContinuousLinearMap.flip_apply, innerSL_apply_apply, real_inner_smul_left,
          real_inner_smul_right]
        exact congrArg (_ * ·) (hpow k f g))

/-- **Sub-Markovianity of `dirichletSemigroupL2`.** For `c ≥ 0`, if `f ≤ c` a.e. on `Ω`, then
`T₂(t) f ≤ c` a.e. on `Ω`. -/
theorem dirichletSemigroupL2_le_const (Ω : Opens E) (t : ℝ≥0) {c : ℝ} (hc : 0 ≤ c)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set E), f x ≤ c) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), dirichletSemigroupL2 Ω t f x ≤ c := by
  let μ := volume.restrict (Ω : Set E)
  refine (isClosed_ae_le_const c).mem_of_tendsto
    (tendsto_exp_yosidaApproximation_dirichletSemigroupL2 Ω t f) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  set S := lam • LinearPMap.resolvent (dirichletLaplacianL2 Ω) lam
  have hS : ∀ g : Lp ℝ 2 μ, (∀ᵐ x ∂μ, g x ≤ c) → ∀ᵐ x ∂μ, S g x ≤ c := fun g hg ↦ by
    filter_upwards [Lp.coeFn_smul lam (dirichletResolventL2 Ω hlam g),
      smul_dirichletResolventL2_le_const Ω hlam hc hg] with x hsm hle
    rwa [show S g = lam • dirichletResolventL2 Ω hlam g by
      simp [S, resolvent_eq_dirichletResolventL2 Ω hlam], hsm, Pi.smul_apply, smul_eq_mul]
  refine (isClosed_ae_le_const c).mem_of_tendsto
    (hasSum_exp_yosida (dirichletLaplacianL2 Ω) lam t f).tendsto_sum_nat
    (Eventually.of_forall fun N ↦ ?_)
  set w : ℕ → ℝ := fun k ↦ Real.exp (-(t * lam)) * ((t : ℝ) * lam) ^ k / (k.factorial : ℝ)
  have hsum_ae : ∀ M : ℕ, ((∑ k ∈ Finset.range M, w k • (S ^ k) f : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ]
      fun x ↦ ∑ k ∈ Finset.range M, w k * (S ^ k) f x := fun M ↦ by
    induction M with
    | zero => exact (Lp.coeFn_zero ℝ 2 μ).mono fun _ hx ↦ by simpa using hx
    | succ M ih =>
      filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range M, w k • (S ^ k) f)
        (w M • (S ^ M) f), Lp.coeFn_smul (w M) ((S ^ M) f), ih] with x ha hsm hih
      simp only [Finset.sum_range_succ, ha, Pi.add_apply, hih, hsm, Pi.smul_apply, smul_eq_mul]
  have hsum_le : ∑ k ∈ Finset.range N, w k ≤ 1 := by
    have h1 := ((hasSum_real_exp ((t : ℝ) * lam)).mul_left (Real.exp (-(t * lam)))).congr_fun
      fun k ↦ (by ring : w k = Real.exp (-(t * lam)) * (((t : ℝ) * lam) ^ k / (k.factorial : ℝ)))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    exact sum_le_hasSum (Finset.range N) (fun _ _ ↦ by positivity) h1
  filter_upwards [hsum_ae N, ae_all_iff.mpr fun k ↦ clm_pow_preserves hS k hf] with x hsum hle
  rw [hsum]
  exact ((Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle k) (by positivity)).trans_eq
    (Finset.sum_mul ..).symm).trans ((mul_le_mul_of_nonneg_right hsum_le hc).trans_eq (one_mul c))

/-- **Positivity of `dirichletSemigroupL2`.** -/
theorem dirichletSemigroupL2_nonneg (Ω : Opens E) (t : ℝ≥0)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))} (hf : 0 ≤ f) :
    0 ≤ dirichletSemigroupL2 Ω t f :=
  nonneg_of_neg_le_zero <| by
    simpa only [map_neg] using dirichletSemigroupL2_le_const Ω t le_rfl (neg_le_zero_of_nonneg hf)

/-- Monotonicity of `dirichletSemigroupL2` in `L²(Ω)`. -/
theorem dirichletSemigroupL2_mono (Ω : Opens E) (t : ℝ≥0)
    {f g : Lp ℝ 2 (volume.restrict (Ω : Set E))} (hfg : f ≤ g) :
    dirichletSemigroupL2 Ω t f ≤ dirichletSemigroupL2 Ω t g := by
  have := dirichletSemigroupL2_nonneg Ω t (sub_nonneg.mpr hfg)
  rwa [map_sub, sub_nonneg] at this

/-! ### Section 2: Identification with `modalParabolicSemigroup` -/

/-- Action of `dirichletResolventL2` on a Dirichlet eigenfunction `basis k` with eigenvalue
`κ k ≥ 0`: `R₂(λ) e_k = (λ + κ_k)⁻¹ e_k`. -/
theorem dirichletResolventL2_basis (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E)))}
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hu_val : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (hu_eig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      ⟪W1p.gradient (u k : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
        κ k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) (k : ℕ) :
    dirichletResolventL2 Ω hlam (basis k) = (lam + κ k)⁻¹ • basis k := by
  have hκ_nn : 0 ≤ κ k := by
    have hk := hu_eig k (u k)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu_val k, basis.orthonormal.1 k,
      one_pow, mul_one] at hk
    linarith [sq_nonneg ‖W1p.gradient (u k : W1p volume Ω 2)‖]
  have hpos : 0 < lam + κ k := by linarith
  have hW : (lam + κ k)⁻¹ • u k = dirichletResolventW1p0 Ω hlam (basis k) := by
    refine eq_dirichletResolventW1p0 Ω hlam fun v ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, dirichletForm_apply, hu_eig k v, hu_val k]
    have hmul : (lam + κ k)⁻¹ * (κ k * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ +
        lam * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ) =
        ((lam + κ k)⁻¹ * (lam + κ k)) * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ := by ring
    rw [hmul, inv_mul_cancel₀ hpos.ne', one_mul]
  rw [dirichletResolventL2_apply, ← hW, ← W1p0.valueL_apply, map_smul, W1p0.valueL_apply, hu_val k]

/-- Action of `dirichletSemigroupL2` on a Dirichlet eigenfunction `basis k`:
`T₂(t) e_k = exp(-t κ_k) e_k`. -/
theorem dirichletSemigroupL2_basis (Ω : Opens E) (t : ℝ≥0)
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E)))}
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hu_val : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (hu_eig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      ⟪W1p.gradient (u k : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
        κ k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) (k : ℕ) :
    dirichletSemigroupL2 Ω t (basis k) = Real.exp (-(t : ℝ) * κ k) • basis k := by
  have hκ_nn : 0 ≤ κ k := by
    have hk := hu_eig k (u k)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu_val k, basis.orthonormal.1 k,
      one_pow, mul_one] at hk
    linarith [sq_nonneg ‖W1p.gradient (u k : W1p volume Ω 2)‖]
  have hyos : ∀ {lam : ℝ} (hlam : 0 < lam),
      exp ((t : ℝ) • LinearPMap.yosidaApproximation (dirichletLaplacianL2 Ω) lam) (basis k) =
        Real.exp (-(t : ℝ) * lam * κ k / (lam + κ k)) • basis k := fun {lam} hlam ↦ by
    have hpos : 0 < lam + κ k := by linarith
    set α : ℝ := lam * (lam + κ k)⁻¹
    have hpow : ∀ n : ℕ, ((lam • LinearPMap.resolvent (dirichletLaplacianL2 Ω) lam) ^ n)
        (basis k) = α ^ n • basis k := fun n ↦ by
      induction n with
      | zero => simp [ContinuousLinearMap.one_def]
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, smul_apply, resolvent_eq_dirichletResolventL2 Ω hlam,
          map_smul, dirichletResolventL2_basis Ω hlam hu_val hu_eig, smul_smul, smul_smul,
          pow_succ']; congr 1; dsimp only [α]; ring
    have hsum1 := (hasSum_exp_yosida (dirichletLaplacianL2 Ω) lam t (basis k)).congr_fun fun n ↦ by
      rw [hpow n, smul_smul]
    have hsum2 := ((hasSum_real_exp ((t : ℝ) * lam * α)).mul_left
      (Real.exp (-((t : ℝ) * lam)))).smul_const (basis k)
    have hsum_eq : (Real.exp (-((t : ℝ) * lam)) * Real.exp ((t : ℝ) * lam * α)) • basis k =
        Real.exp (-(t : ℝ) * lam * κ k / (lam + κ k)) • basis k := by
      congr 1; rw [← Real.exp_add]; congr 1; dsimp only [α]; field_simp [hpos.ne']; ring
    rw [hsum_eq] at hsum2
    exact hsum1.unique (hsum2.congr_fun fun n ↦ by congr 1; rw [mul_pow]; ring)
  have hlim_exp : Tendsto (fun lam : ℝ ↦ Real.exp (-(t : ℝ) * lam * κ k / (lam + κ k)) • basis k)
      atTop (𝓝 (Real.exp (-(t : ℝ) * κ k) • basis k)) := by
    refine ((Real.continuous_exp.tendsto _).comp ?_).smul_const (basis k)
    have hdiv : Tendsto (fun lam : ℝ ↦ (-(t : ℝ) * κ k) / (1 + κ k / lam)) atTop
        (𝓝 ((-(t : ℝ) * κ k) / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
    rw [add_zero, div_one] at hdiv
    refine hdiv.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦ ?_)
    have hpos : 0 < lam + κ k := by linarith
    field_simp [hlam.ne', hpos.ne']
  exact tendsto_nhds_unique (tendsto_exp_yosidaApproximation_dirichletSemigroupL2 Ω t (basis k))
    (hlim_exp.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦ (hyos hlam).symm))

/-- Identification of `dirichletSemigroupL2 Ω` with `modalParabolicSemigroup basis κ` for any
monotone Dirichlet eigenbasis of `-Δ` on `W^{1,2}_0(Ω)`. -/
theorem dirichletSemigroupL2_eq_modalParabolicSemigroup (Ω : Opens E)
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E)))}
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2} (hmono : Monotone κ)
    (hu_val : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (hu_eig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      ⟪W1p.gradient (u k : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
        κ k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    ∀ t : ℝ≥0, (dirichletSemigroupL2 Ω).toFun t = modalParabolicSemigroup basis κ t := by
  intro t; ext f : 1
  apply basis.repr.injective; ext k
  rw [basis.repr_apply_apply, basis.repr_apply_apply,
    inner_basis_modalParabolicSemigroup basis hmono t.coe_nonneg f k,
    show (dirichletSemigroupL2 Ω).toFun t f = dirichletSemigroupL2 Ω t f from rfl,
    real_inner_comm, dirichletSemigroupL2_symm Ω t f (basis k),
    dirichletSemigroupL2_basis Ω t hu_val hu_eig k, real_inner_smul_right, real_inner_comm]

end TauCeti.PDE
end
