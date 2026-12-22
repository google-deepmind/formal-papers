module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.MeasureTheory.Function.Lp.Dual
public import TauCeti.MeasureTheory.Function.Lp.Order
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# The Neumann Laplacian Contraction Semigroup on $L^p(\Omega)$

Constructs the Neumann Laplacian $C_0$-semigroup on $L^p(\Omega)$ ($1 \le p < \infty$) for open
subsets $\Omega$ of a finite-dimensional real inner product space $E$ (with $\mathrm{vol}(\Omega) <
\infty$ for $L^p$ extrapolation), together with positivity, sub-Markovianity, and $L^p$–$L^q$
duality.

## Main declarations

* `TauCeti.PDE.neumannForm`, `TauCeti.PDE.isCoercive_neumannForm`,
  `TauCeti.PDE.neumannResolventW1p`, `TauCeti.PDE.neumannResolventL2`,
  `TauCeti.PDE.neumannLaplacianL2`, `TauCeti.PDE.neumannSemigroupL2`,
  `TauCeti.PDE.eLpNorm_apply_le_of_pos_symm_subMarkov`, `TauCeti.PDE.neumannSemigroupLp`,
  `TauCeti.PDE.dualEquiv_comp_neumannSemigroupLp`

## References

* Thomas Dick, Stephan Schmidt, Nicolas R. Gauger, *Combining Sobolev Smoothing with
  Parameterized Shape Optimization*, arXiv:2109.15279 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter _root_.MeasureTheory NormedSpace Set TopologicalSpace TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Weak Neumann form and $L^2$-resolvent -/

section WeakResolvent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The shifted Neumann Dirichlet form `a_λ(u, v) = ⟪∇u, ∇v⟫_{L²} + λ ⟪u, v⟫_{L²}` on
`W^{1,2}(Ω)`. -/
def neumannForm (Ω : Opens E) (lam : ℝ) : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (innerSL ℝ (E := Lp E 2 (volume.restrict (Ω : Set E)))).bilinearComp
      (W1p.gradient (mu := volume) (Omega := Ω) (p := 2))
      (W1p.gradient (mu := volume) (Omega := Ω) (p := 2)) +
    lam • (innerSL ℝ (E := Lp ℝ 2 (volume.restrict (Ω : Set E)))).bilinearComp
      (W1p.value (mu := volume) (Omega := Ω) (p := 2))
      (W1p.value (mu := volume) (Omega := Ω) (p := 2))

/-- Evaluation of `neumannForm` in terms of `L²` inner products of weak gradients and values. -/
@[simp] theorem neumannForm_apply (Ω : Opens E) (lam : ℝ) (u v : W1p volume Ω 2) :
    neumannForm Ω lam u v =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + lam * ⟪W1p.value u, W1p.value v⟫_ℝ := by
  simp [neumannForm]

/-- Integral representation of `neumannForm` over `Ω`. -/
theorem neumannForm_eq_setIntegral (Ω : Opens E) (lam : ℝ) (u v : W1p volume Ω 2) :
    neumannForm Ω lam u v = ∫ x in (Ω : Set E), (⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
      lam * (W1p.value u x * W1p.value v x)) := by
  have h2 : Integrable (fun x ↦ lam * (W1p.value u x * W1p.value v x))
      (volume.restrict (Ω : Set E)) :=
    ((Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.value v))).const_mul lam
  rw [neumannForm_apply, L2.inner_def, W1p.inner_value_eq_setIntegral, ← integral_const_mul,
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) (W1p.gradient u) (W1p.gradient v)) h2]

/-- Symmetry of the Neumann Dirichlet form. -/
theorem neumannForm_symm (Ω : Opens E) (lam : ℝ) (u v : W1p volume Ω 2) :
    neumannForm Ω lam u v = neumannForm Ω lam v u := by
  simp only [neumannForm_apply, real_inner_comm]

/-- For every `λ > 0`, the shifted Neumann form is coercive on `W^{1,2}(Ω)` with constant
`min 1 λ`. -/
theorem isCoercive_neumannForm (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam) :
    IsCoercive (neumannForm Ω lam) := by
  refine ⟨min 1 lam, lt_min one_pos hlam, fun u ↦ ?_⟩
  rw [neumannForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    mul_assoc, ← sq, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
  nlinarith [min_le_left 1 lam, min_le_right 1 lam, sq_nonneg ‖W1p.gradient u‖,
    sq_nonneg ‖W1p.value u‖]

private def neumannForcingL (Ω : Opens E) :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) →L[ℝ] StrongDual ℝ (W1p volume Ω 2) :=
  (ContinuousLinearMap.compL ℝ (W1p volume Ω 2) (Lp ℝ 2 (volume.restrict (Ω : Set E))) ℝ).flip
    (W1p.value (mu := volume) (Omega := Ω) (p := 2)) |>.comp (innerSL ℝ)

/-- The weak Neumann resolvent into `W^{1,2}(Ω)`: for `λ > 0` and `f ∈ L²(Ω)`, the unique
`u ∈ W^{1,2}(Ω)` satisfying `a_λ(u, v) = ⟪f, v⟫` for all `v ∈ W^{1,2}(Ω)`. -/
def neumannResolventW1p (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam) :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) →L[ℝ] W1p volume Ω 2 :=
  (isCoercive_neumannForm Ω hlam).solutionOfFunctional.comp (neumannForcingL Ω)

/-- Weak Neumann variational equation for `neumannResolventW1p`. -/
theorem neumannForm_neumannResolventW1p (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) (v : W1p volume Ω 2) :
    neumannForm Ω lam (neumannResolventW1p Ω hlam f) v = ⟪f, W1p.value v⟫_ℝ := by
  simp [neumannResolventW1p, IsCoercive.apply_solutionOfFunctional_eq, neumannForcingL]

/-- Uniqueness of the weak Neumann solution in `W^{1,2}(Ω)`. -/
theorem eq_neumannResolventW1p (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))} {u : W1p volume Ω 2}
    (hu : ∀ v : W1p volume Ω 2, neumannForm Ω lam u v = ⟪f, W1p.value v⟫_ℝ) :
    u = neumannResolventW1p Ω hlam f :=
  (isCoercive_neumannForm Ω hlam).eq_solutionOfFunctional fun v ↦ by
    simpa [neumannForcingL] using hu v

/-- The `L²`-valued weak Neumann resolvent `R₂(λ) : L²(Ω) →L[ℝ] L²(Ω)` for `λ > 0`. -/
def neumannResolventL2 (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam) :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  (W1p.value (mu := volume) (Omega := Ω) (p := 2)).comp (neumannResolventW1p Ω hlam)

/-- Evaluation of `neumannResolventL2` as the value component of `neumannResolventW1p`. -/
@[simp] theorem neumannResolventL2_apply (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    neumannResolventL2 Ω hlam f = W1p.value (neumannResolventW1p Ω hlam f) := by
  simp [neumannResolventL2]

/-- Symmetry of `neumannResolventL2` in `L²(Ω)`. -/
theorem neumannResolventL2_symm (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    (f g : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ⟪neumannResolventL2 Ω hlam f, g⟫_ℝ = ⟪f, neumannResolventL2 Ω hlam g⟫_ℝ := by
  rw [neumannResolventL2_apply, neumannResolventL2_apply, real_inner_comm,
    ← neumannForm_neumannResolventW1p Ω hlam g, neumannForm_symm,
    neumannForm_neumannResolventW1p Ω hlam f]

/-- `L²` contraction bound `λ ‖R₂(λ) f‖ ≤ ‖f‖`. -/
theorem mul_norm_neumannResolventL2_le (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) : lam * ‖neumannResolventL2 Ω hlam f‖ ≤ ‖f‖ := by
  set u := neumannResolventW1p Ω hlam f
  have hdiag := neumannForm_neumannResolventW1p Ω hlam f u
  rw [neumannForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hdiag
  have hle : lam * ‖W1p.value u‖ ^ 2 ≤ ‖f‖ * ‖W1p.value u‖ :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans (hdiag.trans_le (real_inner_le_norm _ _))
  rw [neumannResolventL2_apply]
  rcases eq_or_lt_of_le (norm_nonneg (W1p.value u)) with h0 | _
  · simp [u, ← h0]
  · nlinarith

/-- Operator-norm bound `‖R₂(λ) f‖ ≤ λ⁻¹ ‖f‖`. -/
theorem norm_neumannResolventL2_le (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) : ‖neumannResolventL2 Ω hlam f‖ ≤ lam⁻¹ * ‖f‖ := by
  rw [inv_mul_eq_div, le_div_iff₀' hlam]; exact mul_norm_neumannResolventL2_le Ω hlam f

private theorem eq_zero_of_inner_w1p0_eq_zero {Ω : Opens E}
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hf : ∀ w : W1p0 volume Ω 2, ⟪f, W1p0.valueL w⟫_ℝ = 0) : f = 0 := by
  have h0 : ∀ g : Lp ℝ 2 (volume.restrict (Ω : Set E)), ⟪f, g⟫_ℝ = 0 := fun g ↦
    W1p0.denseRange_valueL_two.induction_on g
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hf
  exact inner_self_eq_zero.mp (h0 f)

/-- Injectivity of `neumannResolventL2`: if `R₂(λ) f = 0`, then `f = 0`. -/
theorem neumannResolventL2_injective (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (neumannResolventL2 Ω hlam) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  have hu0 : neumannResolventW1p Ω hlam f = 0 := W1p.ext_value (by
    rw [map_zero]
    simpa [neumannResolventL2_apply] using hf)
  refine eq_zero_of_inner_w1p0_eq_zero fun w ↦ ?_
  have h := neumannForm_neumannResolventW1p Ω hlam f (w : W1p volume Ω 2)
  rw [hu0, map_zero, zero_apply] at h; rw [W1p0.valueL_apply]; exact h.symm

/-! ### Section 2: Positivity and sub-Markovianity of the weak Neumann resolvent -/

private theorem nonneg_of_neg_le_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Lp ℝ 2 μ} (h : ∀ᵐ x ∂μ, (-f : Lp ℝ 2 μ) x ≤ 0) : 0 ≤ f :=
  (Lp.coeFn_nonneg f).1 <| by
    filter_upwards [h, Lp.coeFn_neg f] with x hx hn
    rw [hn, Pi.neg_apply] at hx; rw [Pi.zero_apply]; linarith

private theorem neg_le_zero_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Lp ℝ 2 μ} (hf : 0 ≤ f) : ∀ᵐ x ∂μ, (-f : Lp ℝ 2 μ) x ≤ 0 := by
  filter_upwards [(Lp.coeFn_nonneg f).2 hf, Lp.coeFn_neg f] with x hfx hn
  rw [hn, Pi.neg_apply]; rw [Pi.zero_apply] at hfx; linarith

/-- **Sub-Markovianity of the weak Neumann resolvent.** For `c ≥ 0`, if `f ≤ c` a.e. on `Ω`, then
`λ R₂(λ) f ≤ c` a.e. on `Ω`. -/
theorem smul_neumannResolventL2_le_const (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    {c : ℝ} (hc : 0 ≤ c) {f : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set E), f x ≤ c) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), lam * neumannResolventL2 Ω hlam f x ≤ c := by
  let μ := volume.restrict (Ω : Set E); set u := neumannResolventW1p Ω hlam f; set k := c / lam
  have hk : 0 ≤ k := div_nonneg hc hlam.le; set v := W1p.posPartAbove ENNReal.ofNat_ne_top hk u
  have hint_u : Integrable (fun x ↦ ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
      lam * (W1p.value u x * W1p.value v x)) μ :=
    (L2.integrable_inner (𝕜 := ℝ) _ _).add (((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul _)
  have hint_f : Integrable (fun x ↦ f x * W1p.value v x) μ :=
    (Lp.memLp f).integrable_mul (Lp.memLp (W1p.value v))
  have hgrad_v : Integrable (fun x ↦ ‖W1p.gradient v x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (W1p.gradient v)).aestronglyMeasurable).1
      (Lp.memLp (W1p.gradient v))
  have hint_v : Integrable (fun x ↦ ‖W1p.gradient v x‖ ^ 2 + lam * W1p.value v x ^ 2) μ :=
    hgrad_v.add (((Lp.memLp (W1p.value v)).integrable_sq).const_mul lam)
  have hdiff : ∫ x, ((⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
      lam * (W1p.value u x * W1p.value v x)) - f x * W1p.value v x) ∂μ = 0 := by
    rw [integral_sub hint_u hint_f, ← neumannForm_eq_setIntegral, neumannForm_neumannResolventW1p,
      L2.inner_def, show ∫ x, ⟪f x, W1p.value v x⟫_ℝ ∂μ = ∫ x, f x * W1p.value v x ∂μ from
        integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm]),
      sub_self]
  have hle : ∫ x, (‖W1p.gradient v x‖ ^ 2 + lam * W1p.value v x ^ 2) ∂μ ≤ 0 := by
    rw [← hdiff]; refine integral_mono_ae hint_v (hint_u.sub hint_f) ?_
    filter_upwards [hf, W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hk u,
      W1p.gradient_posPartAbove_ae ENNReal.ofNat_ne_top hk u] with x hfx hval hgrad
    rw [hval, hgrad]
    by_cases hx : k < W1p.value u x
    · rw [Set.indicator_of_mem (show x ∈ {y | k < W1p.value u y} from hx),
        max_eq_left (sub_nonneg.mpr hx.le), real_inner_self_eq_norm_sq]
      nlinarith [mul_div_cancel₀ c hlam.ne',
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfx) (sub_nonneg.mpr hx.le)]
    · rw [Set.indicator_of_notMem (show x ∉ {y | k < W1p.value u y} from hx),
        max_eq_right (sub_nonpos.mpr (not_lt.mp hx))]; simp
  rw [integral_add hgrad_v
      (((Lp.memLp (W1p.value v)).integrable_sq).const_mul lam), integral_const_mul,
    W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    W1p.integral_value_sq_eq_norm_value_sq] at hle
  have hv0 : W1p.value v = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg ‖W1p.gradient v‖, sq_nonneg ‖W1p.value v‖]
  filter_upwards [W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hk u, Lp.coeFn_zero ℝ 2 μ] with
    x hvx hz
  rw [hv0, hz, Pi.zero_apply] at hvx; rw [neumannResolventL2_apply]
  exact (mul_le_mul_of_nonneg_left (sub_nonpos.mp (by linarith [le_max_left (W1p.value u x - k) 0]))
    hlam.le).trans_eq (mul_div_cancel₀ c hlam.ne')

/-- **Positivity of the weak Neumann resolvent.** If `0 ≤ f` in `L²(Ω)`, then `0 ≤ R₂(λ) f`. -/
theorem neumannResolventL2_nonneg (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))} (hf : 0 ≤ f) : 0 ≤ neumannResolventL2 Ω hlam f :=
  nonneg_of_neg_le_zero <| by
    filter_upwards [smul_neumannResolventL2_le_const Ω hlam le_rfl (neg_le_zero_of_nonneg hf)] with
      x hx
    rw [map_neg] at hx; nlinarith

/-! ### Section 3: The Neumann Laplacian and $L^2$-semigroup -/

/-- The Neumann Laplacian `Δ_{N,2}` on `L²(Ω)` as a densely defined unbounded linear operator,
defined as the inverse shift `u = R₂(1) g ↦ u - g` of the unit weak Neumann resolvent. -/
def neumannLaplacianL2 (Ω : Opens E) :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) →ₗ.[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)) where
  domain := LinearMap.range (neumannResolventL2 Ω one_pos).toLinearMap
  toFun :=
    { toFun := fun u ↦ (u : Lp ℝ 2 (volume.restrict (Ω : Set E))) - Classical.choose u.property
      map_add' := fun u v ↦ by
        have hch : Classical.choose (u + v).property =
          Classical.choose u.property + Classical.choose v.property :=
          neumannResolventL2_injective Ω one_pos <| by
            rw [map_add]; exact (Classical.choose_spec (u + v).property).trans
              (congrArg₂ (· +
                ·) (Classical.choose_spec u.property).symm (Classical.choose_spec v.property).symm)
        rw [hch, Submodule.coe_add]; abel
      map_smul' := fun c u ↦ by
        have hch : Classical.choose (c • u).property = c • Classical.choose u.property :=
          neumannResolventL2_injective Ω one_pos <| by
            rw [map_smul]; exact (Classical.choose_spec (c • u).property).trans
              (congrArg (c • ·) (Classical.choose_spec u.property).symm)
        rw [hch, Submodule.coe_smul, RingHom.id_apply, smul_sub] }

/-- The range of `neumannResolventL2 Ω one_pos` lies in `(neumannLaplacianL2 Ω).domain`. -/
theorem neumannResolventL2_mem_domain (Ω : Opens E)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    neumannResolventL2 Ω one_pos g ∈ (neumannLaplacianL2 Ω).domain :=
  ⟨g, rfl⟩

/-- Evaluation of `neumannLaplacianL2` on the range of `neumannResolventL2 Ω one_pos`. -/
theorem neumannLaplacianL2_apply_resolvent_one (Ω : Opens E)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    neumannLaplacianL2 Ω ⟨neumannResolventL2 Ω one_pos g, neumannResolventL2_mem_domain Ω g⟩ =
      neumannResolventL2 Ω one_pos g - g := by
  have hg : neumannResolventL2 Ω one_pos g ∈
      LinearMap.range (neumannResolventL2 Ω one_pos).toLinearMap := ⟨g, rfl⟩
  change neumannResolventL2 Ω one_pos g - Classical.choose hg = _
  rw [neumannResolventL2_injective Ω one_pos (Classical.choose_spec hg)]

/-- Variational characterization of the domain and action of `neumannLaplacianL2`. -/
theorem mem_neumannLaplacianL2_domain_iff (Ω : Opens E)
    (u : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    u ∈ (neumannLaplacianL2 Ω).domain ↔
      ∃ uW : W1p volume Ω 2, W1p.value uW = u ∧
        ∃ f : Lp ℝ 2 (volume.restrict (Ω : Set E)),
          ∀ v : W1p volume Ω 2, ⟪W1p.gradient uW, W1p.gradient v⟫_ℝ = -⟪f, W1p.value v⟫_ℝ := by
  change u ∈ LinearMap.range (neumannResolventL2 Ω one_pos).toLinearMap ↔ _
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨uW, huW, f, hf⟩ ↦ ?_⟩
  · subst hg
    refine ⟨neumannResolventW1p Ω one_pos g, (neumannResolventL2_apply Ω one_pos g).symm,
      neumannResolventL2 Ω one_pos g - g, fun v ↦ ?_⟩
    have h := neumannForm_neumannResolventW1p Ω one_pos g v
    rw [neumannForm_apply, one_mul] at h; rw [inner_sub_left, neumannResolventL2_apply]; linarith
  · subst huW
    have huW := eq_neumannResolventW1p Ω one_pos (u := uW) (f := W1p.value uW - f) fun v ↦ by
      rw [neumannForm_apply, one_mul, hf v, inner_sub_left]; ring
    exact ⟨W1p.value uW - f,
      by simpa [neumannResolventL2_apply] using (congrArg W1p.value huW).symm⟩

/-- For every `u ∈ dom(Δ_{N,2})`, there is a unique `W^{1,2}(Ω)` lift satisfying
`⟪∇u, ∇v⟫ = -⟪Δ_{N,2} u, v⟫` for all `v ∈ W^{1,2}(Ω)`. -/
theorem exists_w1p_of_mem_neumannLaplacianL2_domain (Ω : Opens E)
    (u : (neumannLaplacianL2 Ω).domain) :
    ∃ uW : W1p volume Ω 2, W1p.value uW = u ∧
      ∀ v : W1p volume Ω 2,
        ⟪W1p.gradient uW, W1p.gradient v⟫_ℝ = -⟪neumannLaplacianL2 Ω u, W1p.value v⟫_ℝ := by
  rcases u with ⟨u, hu⟩; obtain ⟨g, rfl⟩ : ∃ g, neumannResolventL2 Ω one_pos g = u := hu
  refine ⟨neumannResolventW1p Ω one_pos g, (neumannResolventL2_apply Ω one_pos g).symm, fun v ↦ ?_⟩
  rw [neumannLaplacianL2_apply_resolvent_one, inner_sub_left, neumannResolventL2_apply]
  have h := neumannForm_neumannResolventW1p Ω one_pos g v; rw [neumannForm_apply, one_mul] at h
  linarith

/-- Symmetry of the Neumann Laplacian on `L²(Ω)`. -/
theorem neumannLaplacianL2_symm (Ω : Opens E) (u v : (neumannLaplacianL2 Ω).domain) :
    ⟪neumannLaplacianL2 Ω u, (v : Lp ℝ 2 (volume.restrict (Ω : Set E)))⟫_ℝ =
      ⟪(u : Lp ℝ 2 (volume.restrict (Ω : Set E))), neumannLaplacianL2 Ω v⟫_ℝ := by
  obtain ⟨uW, huW, hu⟩ := exists_w1p_of_mem_neumannLaplacianL2_domain Ω u
  obtain ⟨vW, hvW, hv⟩ := exists_w1p_of_mem_neumannLaplacianL2_domain Ω v
  rw [← hvW, ← neg_neg ⟪neumannLaplacianL2 Ω u, W1p.value vW⟫_ℝ, ← hu vW,
    real_inner_comm (W1p.gradient vW), hv uW, neg_neg, huW, real_inner_comm]

/-- The domain of `neumannLaplacianL2` is dense in `L²(Ω)`. -/
theorem dense_neumannLaplacianL2_domain (Ω : Opens E) :
    Dense ((neumannLaplacianL2 Ω).domain : Set (Lp ℝ 2 (volume.restrict (Ω : Set E)))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  have h0 : ⟪neumannResolventL2 Ω one_pos f, f⟫_ℝ = 0 := hf _ ⟨f, rfl⟩
  have hu := neumannForm_neumannResolventW1p Ω one_pos f (neumannResolventW1p Ω one_pos f)
  rw [neumannForm_apply, one_mul, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm, ← neumannResolventL2_apply, h0] at hu
  refine neumannResolventL2_injective Ω one_pos ((norm_eq_zero.mp ?_).trans (map_zero _).symm)
  nlinarith [norm_nonneg (neumannResolventL2 Ω one_pos f),
    sq_nonneg ‖W1p.gradient (neumannResolventW1p Ω one_pos f)‖,
    sq_nonneg ‖W1p.value (neumannResolventW1p Ω one_pos f)‖, neumannResolventL2_apply Ω one_pos f]

/-- The Neumann Laplacian on `L²(Ω)` is `m`-dissipative. -/
theorem isMDissipative_neumannLaplacianL2 (Ω : Opens E) :
    IsMDissipative (neumannLaplacianL2 Ω) := by
  refine IsDissipative.isMDissipative (lambda := 1) ?_ one_pos fun g ↦
    ⟨⟨neumannResolventL2 Ω one_pos g, neumannResolventL2_mem_domain Ω g⟩, by
      dsimp only; rw [one_smul, neumannLaplacianL2_apply_resolvent_one, sub_sub_cancel]⟩
  rw [isDissipative_iff_real_inner_nonpos]; intro u
  obtain ⟨uW, huW, hu⟩ := exists_w1p_of_mem_neumannLaplacianL2_domain Ω u
  rw [← huW]; have h := hu uW; rw [real_inner_self_eq_norm_sq] at h
  linarith [sq_nonneg ‖W1p.gradient uW‖]

/-- For every `λ > 0`, `LinearPMap.resolvent (neumannLaplacianL2 Ω) λ = neumannResolventL2 Ω`. -/
theorem neumannLaplacianL2_resolvent_eq (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam) :
    LinearPMap.resolvent (neumannLaplacianL2 Ω) lam = neumannResolventL2 Ω hlam := by
  have hm := isMDissipative_neumannLaplacianL2 Ω; ext f : 1; set u := neumannResolventW1p Ω hlam f
  have hu_mem : W1p.value u ∈ (neumannLaplacianL2 Ω).domain := (mem_neumannLaplacianL2_domain_iff
    Ω _).mpr ⟨u, rfl, lam • W1p.value u - f, fun v ↦ by
      have h := neumannForm_neumannResolventW1p Ω hlam f v; rw [neumannForm_apply] at h
      rw [inner_sub_left, inner_smul_left]; simp only [conj_trivial]; linarith⟩
  have hu_act : neumannLaplacianL2 Ω ⟨W1p.value u, hu_mem⟩ = lam • W1p.value u - f := by
    obtain ⟨uW', huW', hact⟩ :=
      exists_w1p_of_mem_neumannLaplacianL2_domain Ω ⟨W1p.value u, hu_mem⟩
    obtain rfl : uW' = u := W1p.ext_value huW'
    refine sub_eq_zero.mp (eq_zero_of_inner_w1p0_eq_zero fun w ↦ ?_)
    rw [W1p0.valueL_apply, inner_sub_left, inner_sub_left, inner_smul_left]
    simp only [conj_trivial]
    have h1 := hact (w : W1p volume Ω 2)
    have h2 := neumannForm_neumannResolventW1p Ω hlam f (w : W1p volume Ω 2)
    rw [neumannForm_apply] at h2; linarith
  have hinv := LinearPMap.resolvent_smul_sub_apply
    (hm.mem_continuousResolventSet hlam) ⟨W1p.value u, hu_mem⟩
  rw [hu_act, sub_sub_cancel] at hinv; simpa [neumannResolventL2_apply] using hinv

/-- **The Neumann Laplacian contraction semigroup on `L²(Ω)`**. -/
def neumannSemigroupL2 (Ω : Opens E) :
    ContractionSemigroup (Lp ℝ 2 (volume.restrict (Ω : Set E))) :=
  (isMDissipative_neumannLaplacianL2 Ω).yosidaLimitSemigroup (dense_neumannLaplacianL2_domain Ω)

/-- The generator of `neumannSemigroupL2 Ω` is `neumannLaplacianL2 Ω`. -/
@[simp] theorem neumannSemigroupL2_generator (Ω : Opens E) :
    (neumannSemigroupL2 Ω).toStronglyContinuousSemigroup.generator = neumannLaplacianL2 Ω :=
  (isMDissipative_neumannLaplacianL2 Ω).yosidaLimitSemigroup_generator
    (dense_neumannLaplacianL2_domain Ω)

/-- The semigroup resolvent of `neumannSemigroupL2 Ω` at `λ > 0` equals `neumannResolventL2 Ω`. -/
@[simp] theorem neumannSemigroupL2_resolvent (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam) :
    (neumannSemigroupL2 Ω).resolvent lam hlam = neumannResolventL2 Ω hlam := by
  rw [← (neumannSemigroupL2 Ω).generator_resolvent_eq hlam, neumannSemigroupL2_generator,
    neumannLaplacianL2_resolvent_eq Ω hlam]

private theorem hasSum_real_exp (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

private theorem hasSum_exp_yosida_neumann (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    (t : ℝ) (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    HasSum (fun k : ℕ ↦ (Real.exp (-(t * lam)) * (t * lam) ^ k / (k.factorial : ℝ)) •
        ((lam • neumannResolventL2 Ω hlam) ^ k) f)
      (exp (t • LinearPMap.yosidaApproximation (neumannLaplacianL2 Ω) lam) f) := by
  rw [exp_yosidaApproximation, neumannLaplacianL2_resolvent_eq Ω hlam,
    NormedSpace.exp_real_smul_one, mul_apply_eq_comp, smul_apply, one_apply_eq_self]
  let +nondep : NormedAlgebra ℚ (Lp ℝ 2 (volume.restrict (Ω : Set E)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set E))) := .restrictScalars ℚ ℝ _
  have hexp : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ •
      ((t * lam ^ 2) • neumannResolventL2 Ω hlam) ^ k))
      (exp ((t * lam ^ 2) • neumannResolventL2 Ω hlam)) :=
    NormedSpace.exp_series_hasSum_exp' ((t * lam ^ 2) • neumannResolventL2 Ω hlam)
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

/-- **Symmetry of `neumannSemigroupL2`.** -/
theorem neumannSemigroupL2_symm (Ω : Opens E) (t : ℝ≥0)
    (f g : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ⟪neumannSemigroupL2 Ω t f, g⟫_ℝ = ⟪f, neumannSemigroupL2 Ω t g⟫_ℝ := by
  have hm := isMDissipative_neumannLaplacianL2 Ω; have hd := dense_neumannLaplacianL2_domain Ω
  refine tendsto_nhds_unique (((continuous_id.inner continuous_const).tendsto _).comp
      (hm.tendsto_yosidaLimitSemigroup hd t f))
    ((((continuous_const.inner continuous_id).tendsto _).comp
      (hm.tendsto_yosidaLimitSemigroup hd t g)).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  set S := lam • neumannResolventL2 Ω hlam
  have hS : ∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ := fun u v ↦ by
    simp only [S, smul_apply, real_inner_smul_left, real_inner_smul_right, neumannResolventL2_symm]
  have hpow : ∀ k u v, ⟪(S ^ k) u, v⟫_ℝ = ⟪u, (S ^ k) v⟫_ℝ := fun k ↦ by
    induction k with
    | zero => intro _ _; simp [ContinuousLinearMap.one_def]
    | succ k ih =>
      intro u v
      rw [pow_succ', mul_apply_eq_comp, hS, ih, ← mul_apply_eq_comp, ← pow_succ, pow_succ']
  refine tendsto_nhds_unique
    ((innerSL ℝ f).hasSum (hasSum_exp_yosida_neumann Ω hlam t g)).tendsto_sum_nat
    ((((innerSL ℝ).flip g).hasSum (hasSum_exp_yosida_neumann Ω hlam t f)).tendsto_sum_nat.congr
      fun N ↦ Finset.sum_congr rfl fun k _ ↦ by
        simp only [ContinuousLinearMap.flip_apply, innerSL_apply_apply, real_inner_smul_left,
          real_inner_smul_right]
        exact congrArg (_ * ·) (hpow k f g))

/-- **Sub-Markovianity of `neumannSemigroupL2`.** For `c ≥ 0`, if `f ≤ c` a.e. on `Ω`, then
`T₂(t) f ≤ c` a.e. on `Ω`. -/
theorem neumannSemigroupL2_le_const (Ω : Opens E) (t : ℝ≥0) {c : ℝ} (hc : 0 ≤ c)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))} (hf : ∀ᵐ x ∂volume.restrict (Ω : Set E), f x ≤ c) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), neumannSemigroupL2 Ω t f x ≤ c := by
  let μ := volume.restrict (Ω : Set E)
  refine (isClosed_ae_le_const c).mem_of_tendsto
    ((isMDissipative_neumannLaplacianL2 Ω).tendsto_yosidaLimitSemigroup
      (dense_neumannLaplacianL2_domain Ω) t f) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  set S := lam • neumannResolventL2 Ω hlam
  have hS : ∀ g : Lp ℝ 2 μ, (∀ᵐ x ∂μ, g x ≤ c) → ∀ᵐ x ∂μ, S g x ≤ c := fun g hg ↦ by
    filter_upwards [Lp.coeFn_smul lam (neumannResolventL2 Ω hlam g),
      smul_neumannResolventL2_le_const Ω hlam hc hg] with x hsm hle
    rwa [show S g = lam • neumannResolventL2 Ω hlam g from rfl, hsm, Pi.smul_apply, smul_eq_mul]
  refine (isClosed_ae_le_const c).mem_of_tendsto
    (hasSum_exp_yosida_neumann Ω hlam t f).tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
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

/-- **Positivity of `neumannSemigroupL2`.** -/
theorem neumannSemigroupL2_nonneg (Ω : Opens E) (t : ℝ≥0)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))} (hf : 0 ≤ f) : 0 ≤ neumannSemigroupL2 Ω t f :=
  nonneg_of_neg_le_zero <| by
    simpa only [map_neg] using neumannSemigroupL2_le_const Ω t le_rfl (neg_le_zero_of_nonneg hf)

end WeakResolvent

/-! ### Section 4: Elementary $L^p$-contractivity for positive symmetric sub-Markovian operators -/

section MarkovLpContractivity

/-- **Elementary $L^p$-contractivity for positive symmetric sub-Markovian operators.**
On a finite measure space, every positive, symmetric, sub-Markovian bounded operator
`T : L²(μ) →L[ℝ] L²(μ)` is an $L^p$-contraction on $L^2(\mu) \cap L^p(\mu)$ for all
`1 ≤ p < ∞`. -/
theorem eLpNorm_apply_le_of_pos_symm_subMarkov {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hpos : ∀ f : Lp ℝ 2 μ, 0 ≤ f → 0 ≤ T f)
    (hsymm : ∀ f g : Lp ℝ 2 μ, ⟪T f, g⟫_ℝ = ⟪f, T g⟫_ℝ)
    (hsub : ∀ (c : ℝ), 0 ≤ c → ∀ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, f x ≤ c) → ∀ᵐ x ∂μ, T f x ≤ c)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (f : Lp ℝ 2 μ) (_hf : MemLp f p μ) :
    eLpNorm (T f) p μ ≤ eLpNorm f p μ := by
  have hmono : ∀ a b : Lp ℝ 2 μ, a ≤ b → T a ≤ T b := fun a b hab ↦ by
    have := hpos (b - a) (sub_nonneg.mpr hab); rwa [map_sub, sub_nonneg] at this
  have hone_m : MemLp (fun _ : α ↦ (1 : ℝ)) 2 μ := memLp_const 1; set oneLp := hone_m.toLp _
  have hT1 : ∀ᵐ x ∂μ, T oneLp x ≤ 1 :=
    hsub 1 zero_le_one oneLp (hone_m.coeFn_toLp.mono fun _ hx ↦ hx.le)
  have hL1 : ∀ h : Lp ℝ 2 μ, 0 ≤ h → ∫ x, T h x ∂μ ≤ ∫ x, h x ∂μ := fun h hh ↦ by
    rw [show ∫ x, T h x ∂μ = ⟪T h, oneLp⟫_ℝ from by
      rw [L2.inner_def]; exact integral_congr_ae (hone_m.coeFn_toLp.mono fun x hx ↦ by
        simp [RCLike.inner_apply, show oneLp x = 1 from hx]), hsymm, L2.inner_def]
    refine integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) h (T oneLp))
      ((Lp.memLp h).integrable one_le_two) ?_
    filter_upwards [(Lp.coeFn_nonneg h).2 hh, hT1] with x hhx h1x
    rw [Pi.zero_apply] at hhx
    simpa [RCLike.inner_apply] using (mul_le_mul_of_nonneg_right h1x hhx).trans_eq (one_mul _)
  suffices ∀ g : SimpleFunc α ℝ, ∀ hg2 : MemLp g 2 μ,
      eLpNorm (T (hg2.toLp g)) p μ ≤ 1 * eLpNorm g p μ by
    simpa only [one_mul] using T.continuous.eLpNorm_apply_le_of_forall_simpleFunc
      ENNReal.ofNat_ne_top (C := 1) this f
  intro g hg2; rw [one_mul]; set G : Lp ℝ 2 μ := hg2.toLp g
  have habs_m : MemLp (fun x ↦ |G x|) 2 μ := (Lp.memLp G).abs; set absG := habs_m.toLp _
  have habsG_ae : (absG : α → ℝ) =ᵐ[μ] fun x ↦ |g x| :=
    habs_m.coeFn_toLp.trans (hg2.coeFn_toLp.mono fun _ hx ↦ congrArg abs hx)
  have habsG_nn : 0 ≤ absG := (Lp.coeFn_nonneg absG).1
    (habs_m.coeFn_toLp.mono fun _ hx ↦ by rw [Pi.zero_apply, hx]; exact abs_nonneg _)
  have hTabsG_nn : 0 ≤ T absG := hpos absG habsG_nn
  have habs_le : ∀ᵐ x ∂μ, |T G x| ≤ T absG x := by
    have h1 := (Lp.coeFn_le _ _).2 (hmono G absG ((Lp.coeFn_le _ _).1
      (habs_m.coeFn_toLp.mono fun _ hx ↦ hx ▸ le_abs_self _)))
    have h2 := (Lp.coeFn_le _ _).2 (hmono (-G) absG ((Lp.coeFn_le _ _).1 <| by
      filter_upwards [Lp.coeFn_neg G, habs_m.coeFn_toLp] with x hn hx
      rw [hn, Pi.neg_apply, hx]; exact neg_le_abs _))
    filter_upwards [h1, h2, Lp.coeFn_neg (T G)] with x h1x h2x hn
    rw [map_neg, hn, Pi.neg_apply] at h2x; exact abs_le.mpr ⟨by linarith, h1x⟩
  refine (eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) habs_le).trans ?_
  rw [show eLpNorm g p μ = eLpNorm absG p μ from
    (eLpNorm_norm (g : α → ℝ) g.aestronglyMeasurable).symm.trans (eLpNorm_congr_ae habsG_ae.symm)]
  rcases eq_or_lt_of_le hp1 with rfl | hp_gt
  · have hen : ∀ u : Lp ℝ 2 μ, 0 ≤ u → ∫⁻ x, ‖u x‖ₑ ∂μ = ENNReal.ofReal (∫ x, u x ∂μ) :=
      fun u hu ↦ (lintegral_congr_ae (((Lp.coeFn_nonneg u).2 hu).mono fun _ hx ↦
        Real.eNorm_eq_ofReal hx)).trans (ofReal_integral_eq_lintegral_ofReal
        ((Lp.memLp u).integrable one_le_two) ((Lp.coeFn_nonneg u).2 hu)).symm
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), hen _ hTabsG_nn, hen _ habsG_nn]
    exact ENNReal.ofReal_le_ofReal (hL1 absG habsG_nn)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans hp_gt).ne'
    have hpr : 1 < p.toReal := by
      rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mpr hp_gt
    have hpq : p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) :=
      Real.holderConjugate_iff.mpr ⟨hpr, by field_simp [show p.toReal - 1 ≠ 0 by linarith]; ring⟩
    have hgp_m : MemLp (fun x ↦ |g x| ^ p.toReal) 2 μ :=
      ((g.map (fun y ↦ |y| ^ p.toReal)).memLp_top μ).mono_exponent le_top
    set gp : Lp ℝ 2 μ := hgp_m.toLp _
    have hgp_nn : 0 ≤ gp := (Lp.coeFn_nonneg gp).1
      (hgp_m.coeFn_toLp.mono fun _ hx ↦ by rw [Pi.zero_apply, hx]; positivity)
    have hjensen_rat : ∀ r : ℚ, ∀ᵐ x ∂μ,
        p.toReal * (max (r : ℝ) 0) ^ (p.toReal - 1) * T absG x ≤
          T gp x + (p.toReal - 1) * (max (r : ℝ) 0) ^ p.toReal := fun r ↦ by
      set t : ℝ := max (r : ℝ) 0; set a : ℝ := p.toReal * t ^ (p.toReal - 1)
      set b : ℝ := (p.toReal - 1) * t ^ p.toReal
      have hTle := (Lp.coeFn_le _ _).2 (hmono (a • absG) (gp + b • oneLp) <|
        (Lp.coeFn_le _ _).1 <| by
          filter_upwards [Lp.coeFn_smul a absG, Lp.coeFn_add gp (b • oneLp), Lp.coeFn_smul b oneLp,
            habsG_ae, hgp_m.coeFn_toLp, hone_m.coeFn_toLp] with x h1 h2 h3 ha hg1 ho
          rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ha,
            hg1, ho, mul_one]
          have hy := Real.young_inequality_of_nonneg (abs_nonneg (g x))
            (Real.rpow_nonneg (le_max_right (r : ℝ) 0) (p.toReal - 1)) hpq
          rw [← Real.rpow_mul (le_max_right _ _), mul_div_cancel₀ _ (by linarith)] at hy
          have hm := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ p.toReal)
          rw [mul_add, mul_div_cancel₀ _ (by linarith), show p.toReal * (t ^ p.toReal /
            (p.toReal / (p.toReal - 1))) = b by field_simp [show p.toReal ≠ 0 by linarith]; ring]
            at hm; linarith)
      rw [map_smul, map_add, map_smul] at hTle
      filter_upwards [hTle, Lp.coeFn_smul a (T absG), Lp.coeFn_add (T gp) (b • T oneLp),
        Lp.coeFn_smul b (T oneLp), hT1] with x hx h1 h2 h3 ho
      rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hx
      have hb0 : 0 ≤ b := mul_nonneg (by linarith) (Real.rpow_nonneg (le_max_right (r : ℝ) 0) _)
      linarith [mul_le_mul_of_nonneg_left ho hb0]
    have hjensen : ∀ᵐ x ∂μ, (T absG x) ^ p.toReal ≤ T gp x := by
      filter_upwards [ae_all_iff.mpr hjensen_rat, (Lp.coeFn_nonneg _).2 hTabsG_nn] with x hall hnn
      rw [Pi.zero_apply] at hnn
      choose r hr_lt hr_gt using fun n : ℕ ↦ exists_rat_btwn
        (lt_add_of_pos_right (T absG x) (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
      have hlim : Tendsto (fun n : ℕ ↦ (r n : ℝ)) atTop (𝓝 (T absG x)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa [one_div] using
            (tendsto_const_nhds (x := T absG x)).add tendsto_one_div_add_atTop_nhds_zero_nat)
          (fun n ↦ (hr_lt n).le) (fun n ↦ (hr_gt n).le)
      have hL : Continuous (fun u : ℝ ↦ p.toReal * u ^ (p.toReal - 1) * T absG x) :=
        (continuous_const.mul (Real.continuous_rpow_const (by linarith))).mul continuous_const
      have hR : Continuous (fun u : ℝ ↦ T gp x + (p.toReal - 1) * u ^ p.toReal) :=
        continuous_const.add (continuous_const.mul (Real.continuous_rpow_const (by linarith)))
      have hle := le_of_tendsto_of_tendsto' (hL.continuousAt.tendsto.comp hlim)
        (hR.continuousAt.tendsto.comp hlim) fun n ↦ by
          dsimp only [Function.comp_apply]
          simpa only [max_eq_left (hnn.trans (hr_lt n).le)] using hall (r n)
      have hpow : (T absG x) ^ (p.toReal - 1) * T absG x = (T absG x) ^ p.toReal := by
        rcases eq_or_lt_of_le hnn with h0 | hpos
        · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
        · rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
      linarith [show p.toReal * (T absG x) ^ (p.toReal - 1) * T absG x =
        p.toReal * (T absG x) ^ p.toReal by rw [mul_assoc, hpow]]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable _),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable _)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∫⁻ x, ‖T absG x‖ₑ ^ p.toReal ∂μ
        = ∫⁻ x, ENNReal.ofReal ((T absG x) ^ p.toReal) ∂μ := lintegral_congr_ae <|
          ((Lp.coeFn_nonneg _).2 hTabsG_nn).mono fun x hx ↦ by
            rw [Pi.zero_apply] at hx; dsimp only
            rw [Real.eNorm_eq_ofReal hx, ENNReal.ofReal_rpow_of_nonneg hx (by linarith)]
      _ ≤ ∫⁻ x, ENNReal.ofReal (T gp x) ∂μ :=
          lintegral_mono_ae (hjensen.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)
      _ = ENNReal.ofReal (∫ x, T gp x ∂μ) := (ofReal_integral_eq_lintegral_ofReal
          ((Lp.memLp (T gp)).integrable one_le_two) ((Lp.coeFn_nonneg _).2 (hpos gp hgp_nn))).symm
      _ ≤ ENNReal.ofReal (∫ x, gp x ∂μ) := ENNReal.ofReal_le_ofReal (hL1 gp hgp_nn)
      _ = ∫⁻ x, ENNReal.ofReal (gp x) ∂μ := ofReal_integral_eq_lintegral_ofReal
          ((Lp.memLp gp).integrable one_le_two) ((Lp.coeFn_nonneg _).2 hgp_nn)
      _ = ∫⁻ x, ‖absG x‖ₑ ^ p.toReal ∂μ := lintegral_congr_ae <| by
          filter_upwards [hgp_m.coeFn_toLp, habsG_ae] with x hgx hax
          rw [hgx, hax, Real.eNorm_eq_ofReal (abs_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]

end MarkovLpContractivity

/-! ### Section 5: Consistent $L^p$-extension (`1 ≤ p < ∞`) and $L^p$–$L^q$ duality -/

section LpSemigroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Strong-type contraction bound for `neumannSemigroupL2 Ω t` in `L^p(Ω)` for `1 ≤ p < ∞`. -/
theorem eLpNorm_neumannSemigroupL2_le (Ω : Opens E) (hΩ : volume (Ω : Set E) ≠ ∞)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (t : ℝ≥0)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) (hf : MemLp f p (volume.restrict (Ω : Set E))) :
    eLpNorm (neumannSemigroupL2 Ω t f) p (volume.restrict (Ω : Set E)) ≤
      1 * eLpNorm f p (volume.restrict (Ω : Set E)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) := isFiniteMeasure_restrict.mpr hΩ
  rw [one_mul]; exact eLpNorm_apply_le_of_pos_symm_subMarkov (neumannSemigroupL2 Ω t)
    (fun _ hg ↦ neumannSemigroupL2_nonneg Ω t hg) (neumannSemigroupL2_symm Ω t)
    (fun c hc _ hg ↦ neumannSemigroupL2_le_const Ω t hc hg) hp1 hp f hf

private def neumannSemigroupLpOp (Ω : Opens E) (hΩ : volume (Ω : Set E) ≠ ∞) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (t : ℝ≥0) :
    Lp ℝ p (volume.restrict (Ω : Set E)) →L[ℝ] Lp ℝ p (volume.restrict (Ω : Set E)) :=
  LinearMap.strongTypeExtension (neumannSemigroupL2 Ω t).toLinearMap 1
    (eLpNorm_neumannSemigroupL2_le Ω hΩ Fact.out hp t)

private theorem neumannSemigroupLpOp_apply_ae_of_memLp_two (Ω : Opens E)
    (hΩ : volume (Ω : Set E) ≠ ∞) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (t : ℝ≥0)
    (f : Lp ℝ p (volume.restrict (Ω : Set E))) (hf2 : MemLp f 2 (volume.restrict (Ω : Set E))) :
    (neumannSemigroupLpOp Ω hΩ p hp t f : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      neumannSemigroupL2 Ω t (hf2.toLp f) := by
  have hf2p : MemLp (hf2.toLp f) p (volume.restrict (Ω : Set E)) :=
    (Lp.memLp f).ae_eq hf2.coeFn_toLp.symm
  have hst := LinearMap.strongTypeExtension_apply_of_memLp (neumannSemigroupL2 Ω t).toLinearMap 1
    (eLpNorm_neumannSemigroupL2_le Ω hΩ Fact.out hp t) hp (hf2.toLp f) hf2p
  rwa [show hf2p.toLp (hf2.toLp f) = f from Lp.ext (hf2p.coeFn_toLp.trans hf2.coeFn_toLp)] at hst

private theorem neumannSemigroupLpOp_zero (Ω : Opens E) (hΩ : volume (Ω : Set E) ≠ ∞)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    neumannSemigroupLpOp Ω hΩ p hp 0 = ContinuousLinearMap.id ℝ _ := by
  symm; refine LinearMap.strongTypeExtension_unique_of_ae _ _ _ hp _ fun f hf ↦ ?_
  rw [ContinuousLinearMap.id_apply, ← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    (neumannSemigroupL2 Ω).toStronglyContinuousSemigroup.map_zero,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply]
  exact hf.coeFn_toLp

private theorem tendsto_neumannSemigroupLpOp_zero_of_memLp_top (Ω : Opens E)
    (hΩ : volume (Ω : Set E) ≠ ∞) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℝ p (volume.restrict (Ω : Set E))) (hf_top : MemLp f ∞ (volume.restrict (Ω : Set E))) :
    Tendsto (fun t : ℝ≥0 ↦ neumannSemigroupLpOp Ω hΩ p hp t f) (𝓝 0) (𝓝 f) := by
  let μ := volume.restrict (Ω : Set E); have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ
  have hf2 : MemLp f 2 μ := hf_top.mono_exponent le_top; set f2 := hf2.toLp f
  have ht2 : Tendsto (fun t : ℝ≥0 ↦ ‖neumannSemigroupL2 Ω t f2 - f2‖) (𝓝 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      ((neumannSemigroupL2 Ω).toStronglyContinuousSemigroup.continuousAt_zero_tendsto f2)
  have hdiff_ae : ∀ t : ℝ≥0, ((neumannSemigroupLpOp Ω hΩ p hp t f - f : Lp ℝ p μ) : E → ℝ)
      =ᵐ[μ] (neumannSemigroupL2 Ω t f2 - f2 : Lp ℝ 2 μ) := fun t ↦ by
    filter_upwards [Lp.coeFn_sub _ f, neumannSemigroupLpOp_apply_ae_of_memLp_two Ω hΩ p hp t f hf2,
      hf2.coeFn_toLp, Lp.coeFn_sub (neumannSemigroupL2 Ω t f2) f2] with x hsub h1 h2 hsub2
    rw [hsub, hsub2, Pi.sub_apply, Pi.sub_apply, h1, h2]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rcases le_total p 2 with hp2 | h2p
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (by simpa only [mul_zero] using
        ht2.const_mul ((volume (Ω : Set E)).toReal ^ (p.toReal⁻¹ - (2 : ℝ)⁻¹)))
    have hle2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp2
      (Lp.aestronglyMeasurable (neumannSemigroupL2 Ω t f2 - f2))
    rw [Lp.norm_def, eLpNorm_congr_ae (hdiff_ae t), Lp.norm_def]
    have hfin : eLpNorm (neumannSemigroupL2 Ω t f2 - f2) 2 μ *
        μ univ ^ (p.toReal⁻¹ - (2 : ℝ)⁻¹) ≠ ∞ := ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) (by
      rw [Measure.restrict_apply_univ]
      exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr ((inv_le_inv₀ two_pos hpr).mpr hle2)) hΩ)
    have hto := ENNReal.toReal_mono hfin (by simpa only [one_div, ENNReal.toReal_ofNat] using h1)
    rwa [ENNReal.toReal_mul, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow, mul_comm] at hto
  · set M := (eLpNorm (f2 : E → ℝ) ∞ μ).toReal
    have hM_ae : ∀ᵐ x ∂μ, |f2 x| ≤ M := by
      have hne := (hf_top.ae_eq hf2.coeFn_toLp.symm).eLpNorm_ne_top
      have htop := eLpNorm_exponent_top (Lp.aestronglyMeasurable f2); rw [htop] at hne
      exact (ae_le_eLpNormEssSup (f := (f2 : E → ℝ)) (μ := μ)).mono fun _ hx ↦ by
        simpa [M, htop, Real.norm_eq_abs] using ENNReal.toReal_mono hne hx
    have h2pr : (2 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hp h2p
    have ht_pow : Tendsto (fun t : ℝ≥0 ↦ ‖neumannSemigroupL2 Ω t f2 - f2‖ ^ (2 / p.toReal))
        (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ ↦ y ^ (2 / p.toReal)) :=
        Real.continuous_rpow_const (by positivity)
      simpa only [Function.comp_def, Real.zero_rpow (x := 2 / p.toReal) (by positivity)] using
        hc.continuousAt.tendsto.comp ht2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (by simpa only [mul_zero] using ht_pow.const_mul ((2 * M) ^ ((p.toReal - 2) / p.toReal)))
    set d := neumannSemigroupL2 Ω t f2 - f2
    have hdiff_bd : ∀ᵐ x ∂μ, ‖d x‖ₑ ≤ ENNReal.ofReal (2 * M) := by
      have h1 := neumannSemigroupL2_le_const Ω t ENNReal.toReal_nonneg
        (hM_ae.mono fun _ hx ↦ (abs_le.mp hx).2)
      have h2 := neumannSemigroupL2_le_const Ω t ENNReal.toReal_nonneg (f := -f2) (by
        filter_upwards [Lp.coeFn_neg f2, hM_ae] with x hn hx
        rw [hn, Pi.neg_apply]; linarith [(abs_le.mp hx).1])
      filter_upwards [h1, h2, Lp.coeFn_neg (neumannSemigroupL2 Ω t f2), hM_ae,
        Lp.coeFn_sub (neumannSemigroupL2 Ω t f2) f2] with x hx1 hx2 hn hfx hsub2
      rw [map_neg, hn, Pi.neg_apply] at hx2; rw [hsub2, Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal
        ((abs_sub _ _).trans (by linarith [abs_le.mpr ⟨by linarith, hx1⟩]))
    have hlin : ∫⁻ x, ‖d x‖ₑ ^ p.toReal ∂μ ≤
        ENNReal.ofReal (2 * M) ^ (p.toReal - 2) * ∫⁻ x, ‖d x‖ₑ ^ (2 : ℝ) ∂μ := by
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
        ENNReal.ofReal_ne_top)]
      refine lintegral_mono_ae (hdiff_bd.mono fun x hx ↦ ?_)
      rw [show ‖d x‖ₑ ^ p.toReal = ‖d x‖ₑ ^ (p.toReal - 2) * ‖d x‖ₑ ^ (2 : ℝ) from by
        rw [← ENNReal.rpow_add_of_nonneg (p.toReal - 2) 2 (by linarith) two_pos.le]; ring_nf]
      exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hx (by linarith)) zero_le
    have heLp : eLpNorm d p μ ≤ ENNReal.ofReal (2 * M) ^ ((p.toReal - 2) / p.toReal) *
        eLpNorm d 2 μ ^ (2 / p.toReal) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable d),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable d), ENNReal.toReal_ofNat]
      refine (ENNReal.rpow_le_rpow hlin (by positivity)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      congr 2 <;> field_simp
    rw [Lp.norm_def, eLpNorm_congr_ae (hdiff_ae t), Lp.norm_def]
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (Lp.eLpNorm_ne_top d))) heLp
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (by positivity)] at hto

/-- **The Neumann Laplacian contraction semigroup on `L^p(Ω)`** for `1 ≤ p < ∞` on any open set
`Ω` of finite Lebesgue measure. -/
def neumannSemigroupLp (Ω : Opens E) (hΩ : volume (Ω : Set E) ≠ ∞) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ∞) : ContractionSemigroup (Lp ℝ p (volume.restrict (Ω : Set E))) where
  toFun := neumannSemigroupLpOp Ω hΩ p hp
  map_zero' := neumannSemigroupLpOp_zero Ω hΩ p hp
  map_add' s t := by
    symm; refine LinearMap.strongTypeExtension_unique_of_ae _ _ _ hp _ fun f hf ↦ ?_
    have hTf : MemLp (neumannSemigroupL2 Ω t f) p (volume.restrict (Ω : Set E)) :=
      (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').mpr <|
        (eLpNorm_neumannSemigroupL2_le Ω hΩ Fact.out hp t f hf).trans_lt
          (ENNReal.mul_lt_top ENNReal.one_lt_top hf.eLpNorm_lt_top)
    have h1 := LinearMap.strongTypeExtension_apply_of_memLp (neumannSemigroupL2 Ω t).toLinearMap 1
      (eLpNorm_neumannSemigroupL2_le Ω hΩ Fact.out hp t) hp f hf
    rw [ContinuousLinearMap.comp_apply,
      show neumannSemigroupLpOp Ω hΩ p hp t (hf.toLp f) = hTf.toLp (neumannSemigroupL2 Ω t f) from
        Lp.ext (h1.trans hTf.coeFn_toLp.symm),
      ContinuousLinearMap.coe_coe,
      show neumannSemigroupL2 Ω (s + t) f = neumannSemigroupL2 Ω s (neumannSemigroupL2 Ω t f) from
        by rw [← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
          (neumannSemigroupL2 Ω).toStronglyContinuousSemigroup.map_add,
          ContinuousLinearMap.comp_apply]; rfl]
    exact LinearMap.strongTypeExtension_apply_of_memLp
      (neumannSemigroupL2 Ω s).toLinearMap 1 (eLpNorm_neumannSemigroupL2_le Ω hΩ Fact.out hp s) hp
      _ hTf
  continuousAt_zero' x := by
    rw [ContinuousAt, neumannSemigroupLpOp_zero, ContinuousLinearMap.id_apply, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨g, hg_mem, hgx⟩ := Metric.mem_closure_iff.mp
      (Lp.simpleFunc.dense (E := ℝ) (p := p) (μ := volume.restrict (Ω : Set E)) hp x)
      (ε / 3) (by positivity)
    have hg_top : MemLp (g : E → ℝ) ∞ (volume.restrict (Ω : Set E)) :=
      ((Lp.simpleFunc.toSimpleFunc ⟨g, hg_mem⟩).memLp_top _).ae_eq
        (Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨g, hg_mem⟩)
    filter_upwards [Metric.tendsto_nhds.mp
      (tendsto_neumannSemigroupLpOp_zero_of_memLp_top Ω hΩ p hp g hg_top) (ε / 3) (by positivity)]
      with t ht
    rw [dist_eq_norm] at hgx ht ⊢
    have hT_le : ‖neumannSemigroupLpOp Ω hΩ p hp t (x - g)‖ ≤ ‖x - g‖ := by
      have hnorm : ‖neumannSemigroupLpOp Ω hΩ p hp t‖ ≤ 1 := by
        simpa [neumannSemigroupLpOp] using LinearMap.norm_strongTypeExtension_le
          (neumannSemigroupL2 Ω t).toLinearMap 1 (eLpNorm_neumannSemigroupL2_le Ω hΩ Fact.out hp t)
      simpa only [one_mul] using ((neumannSemigroupLpOp Ω hΩ p hp t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    have htri := (norm_add_le (neumannSemigroupLpOp Ω hΩ p hp t (x - g) +
      (neumannSemigroupLpOp Ω hΩ p hp t g - g)) (g - x)).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [show neumannSemigroupLpOp Ω hΩ p hp t x - x = neumannSemigroupLpOp Ω hΩ p hp t (x - g) +
      (neumannSemigroupLpOp Ω hΩ p hp t g - g) + (g - x) by rw [map_sub]; abel_nf]
    rw [norm_sub_rev g x] at htri; linarith
  contracting t := by
    simpa [neumannSemigroupLpOp] using LinearMap.norm_strongTypeExtension_le
      (neumannSemigroupL2 Ω t).toLinearMap 1 (eLpNorm_neumannSemigroupL2_le Ω hΩ Fact.out hp t)

/-- Consistency of `neumannSemigroupLp` with `neumannSemigroupL2` on `L²(Ω) ∩ L^p(Ω)`. -/
theorem neumannSemigroupLp_apply_of_memLp (Ω : Opens E) (hΩ : volume (Ω : Set E) ≠ ∞)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (t : ℝ≥0)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) (hf : MemLp f p (volume.restrict (Ω : Set E))) :
    (neumannSemigroupLp Ω hΩ p hp t (hf.toLp f) : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      neumannSemigroupL2 Ω t f :=
  LinearMap.strongTypeExtension_apply_of_memLp (neumannSemigroupL2 Ω t).toLinearMap 1
    (eLpNorm_neumannSemigroupL2_le Ω hΩ Fact.out hp t) hp f hf

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem nonneg_of_consistent_L2 {μ : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (Sp : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (S2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hS2 : ∀ f : Lp ℝ 2 μ, 0 ≤ f → 0 ≤ S2 f)
    (hcons : ∀ (f : Lp ℝ 2 μ) (hf : MemLp f p μ), (Sp (hf.toLp f) : E → ℝ) =ᵐ[μ] S2 f)
    {f : Lp ℝ p μ} (hf : 0 ≤ f) : 0 ≤ Sp f := by
  have hclosed : IsClosed {g : Lp ℝ p μ | 0 ≤ g} := by
    convert (isClosed_ae_le_const (p := p) (μ := μ) 0).preimage continuous_neg using 1
    ext g; simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← Lp.coeFn_nonneg]
    constructor <;> intro h <;> filter_upwards [h, Lp.coeFn_neg g] with x hx hn
    · rw [hn, Pi.neg_apply]; rw [Pi.zero_apply] at hx; linarith
    · rw [hn, Pi.neg_apply] at hx; rw [Pi.zero_apply]; linarith
  rw [← sup_eq_left.mpr hf]
  refine (hclosed.preimage (Sp.continuous.comp (continuous_id.sup
    continuous_const))).closure_subset_iff.mpr (fun g hg2 ↦ ?_)
    (Lp.dense_setOf_memLp (E := ℝ) (p := p) (μ := μ) hp 2 f)
  change 0 ≤ Sp (g ⊔ 0)
  have hsup2 : MemLp ((g ⊔ 0 : Lp ℝ p μ) : E → ℝ) 2 μ :=
    (hg2.sup MemLp.zero).ae_eq (by
      filter_upwards [Lp.coeFn_sup g 0, Lp.coeFn_zero ℝ p μ] with x h1 h2
      simp only [h1, h2, Pi.sup_apply, Pi.zero_apply])
  set g2 := hsup2.toLp _; have hg2p : MemLp g2 p μ := (Lp.memLp _).ae_eq hsup2.coeFn_toLp.symm
  have hg2_nn : 0 ≤ g2 := (Lp.coeFn_nonneg g2).1 (by
    filter_upwards [hsup2.coeFn_toLp, Lp.coeFn_sup g 0, Lp.coeFn_zero ℝ p μ] with x h1 h2 h3
    rw [Pi.zero_apply, h1, h2, Pi.sup_apply, h3, Pi.zero_apply]; exact le_sup_right)
  rw [show g ⊔ 0 = hg2p.toLp g2 from Lp.ext (hg2p.coeFn_toLp.trans hsup2.coeFn_toLp).symm,
    ← Lp.coeFn_nonneg]
  filter_upwards [hcons g2 hg2p, (Lp.coeFn_nonneg _).2 (hS2 g2 hg2_nn)] with x h1 h2
  rwa [Pi.zero_apply, h1]

/-- **Positivity of `neumannSemigroupLp`.** -/
theorem neumannSemigroupLp_nonneg (Ω : Opens E) (hΩ : volume (Ω : Set E) ≠ ∞) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (t : ℝ≥0) {f : Lp ℝ p (volume.restrict (Ω : Set E))} (hf : 0 ≤ f) :
    0 ≤ neumannSemigroupLp Ω hΩ p hp t f :=
  nonneg_of_consistent_L2 hp (neumannSemigroupLp Ω hΩ p hp t) (neumannSemigroupL2 Ω t)
    (fun _ hg ↦ neumannSemigroupL2_nonneg Ω t hg) (neumannSemigroupLp_apply_of_memLp Ω hΩ p hp t) hf

/-- **Sub-Markovianity of `neumannSemigroupLp`.** For `c ≥ 0`, if `f ≤ c` a.e. on `Ω`, then
`T_p(t) f ≤ c` a.e. on `Ω`. -/
theorem neumannSemigroupLp_le_const (Ω : Opens E) (hΩ : volume (Ω : Set E) ≠ ∞) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (t : ℝ≥0) {c : ℝ} (hc : 0 ≤ c)
    {f : Lp ℝ p (volume.restrict (Ω : Set E))} (hf : ∀ᵐ x ∂volume.restrict (Ω : Set E), f x ≤ c) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), neumannSemigroupLp Ω hΩ p hp t f x ≤ c := by
  let μ := volume.restrict (Ω : Set E); have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ
  have hc2 : MemLp (fun _ : E ↦ c) 2 μ := memLp_const c; set c2 := hc2.toLp (fun _ ↦ c)
  have hc2p : MemLp c2 p μ := (memLp_const c).ae_eq hc2.coeFn_toLp.symm
  have hle : f ≤ hc2p.toLp c2 := (Lp.coeFn_le _ _).1 (by
    filter_upwards [hf, hc2p.coeFn_toLp, hc2.coeFn_toLp] with x hx h1 h2; rwa [h1, h2])
  have hmono : neumannSemigroupLp Ω hΩ p hp t f ≤ neumannSemigroupLp Ω hΩ p hp t (hc2p.toLp c2) :=
    sub_nonneg.mp <| by
      rw [← map_sub]; exact neumannSemigroupLp_nonneg Ω hΩ p hp t (sub_nonneg.mpr hle)
  filter_upwards [(Lp.coeFn_le _ _).2 hmono, neumannSemigroupLp_apply_of_memLp Ω hΩ p hp t c2 hc2p,
    neumannSemigroupL2_le_const Ω t hc (hc2.coeFn_toLp.mono fun _ hx ↦ hx.le)] with x h1 h2 h3
  exact h1.trans (h2 ▸ h3)

/-- **$L^p$–$L^q$ integral duality for `neumannSemigroupLp`.** For Hölder conjugate exponents
`1 < p, q < ∞`, `∫_Ω (T_p(t) f) g = ∫_Ω f (T_q(t) g)`. -/
theorem neumannSemigroupLp_integral_mul_comm (Ω : Opens E) (hΩ : volume (Ω : Set E) ≠ ∞)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (t : ℝ≥0) (f : Lp ℝ p (volume.restrict (Ω : Set E)))
    (g : Lp ℝ q (volume.restrict (Ω : Set E))) :
    ∫ x in (Ω : Set E), neumannSemigroupLp Ω hΩ p hp t f x * g x =
      ∫ x in (Ω : Set E), f x * neumannSemigroupLp Ω hΩ q hq t g x := by
  let μ := volume.restrict (Ω : Set E)
  have hL : ∀ h : Lp ℝ q μ, Continuous (fun u : Lp ℝ p μ ↦ ∫ x, u x * h x ∂μ) := fun h ↦ by
    convert (Lp.toDual ℝ μ q p h).continuous using 1
    ext u; rw [Lp.toDual_apply]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hR : ∀ u : Lp ℝ p μ, Continuous (fun h : Lp ℝ q μ ↦ ∫ x, u x * h x ∂μ) := fun u ↦ by
    convert (Lp.toDual ℝ μ p q u).continuous using 1; ext h; rw [Lp.toDual_apply]
  refine (isClosed_eq ((hL g).comp (neumannSemigroupLp Ω hΩ p hp t).continuous)
    (hL (neumannSemigroupLp Ω hΩ q hq t g))).closure_subset_iff.mpr (fun f₀ hf₀2 ↦ ?_)
    (Lp.dense_setOf_memLp (E := ℝ) (p := p) (μ := μ) hp 2 f)
  refine (isClosed_eq (hR (neumannSemigroupLp Ω hΩ p hp t f₀))
    ((hR f₀).comp (neumannSemigroupLp Ω hΩ q hq t).continuous)).closure_subset_iff.mpr
    (fun g₀ hg₀2 ↦ ?_) (Lp.dense_setOf_memLp (E := ℝ) (p := q) (μ := μ) hq 2 g)
  have hsymm := neumannSemigroupL2_symm Ω t (hf₀2.toLp f₀) (hg₀2.toLp g₀)
  rw [L2.inner_def, L2.inner_def] at hsymm
  refine (integral_congr_ae ?_).trans (hsymm.trans (integral_congr_ae ?_))
  · filter_upwards [neumannSemigroupLpOp_apply_ae_of_memLp_two Ω hΩ p hp t f₀ hf₀2,
      hg₀2.coeFn_toLp] with x h1 h2
    change neumannSemigroupLpOp Ω hΩ p hp t f₀ x * g₀ x = _
    simp [RCLike.inner_apply, h1, h2, mul_comm]
  · filter_upwards [hf₀2.coeFn_toLp,
      neumannSemigroupLpOp_apply_ae_of_memLp_two Ω hΩ q hq t g₀ hg₀2] with x h1 h2
    change _ = f₀ x * neumannSemigroupLpOp Ω hΩ q hq t g₀ x
    simp [RCLike.inner_apply, h1, h2, mul_comm]

/-- Under the canonical `L^q ≃ (L^p)*` duality equivalence (`1 ≤ p, q < ∞`), precomposition by
`neumannSemigroupLp Ω hΩ p hp t` (the Banach-space adjoint) corresponds to
`neumannSemigroupLp Ω hΩ q hq t`. -/
theorem dualEquiv_comp_neumannSemigroupLp (Ω : Opens E) (hΩ : volume (Ω : Set E) ≠ ∞)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (hq : q ≠ ∞) (t : ℝ≥0) (g : Lp ℝ q (volume.restrict (Ω : Set E))) :
    (Lp.dualEquiv ℝ (volume.restrict (Ω : Set E)) q p hp g).comp
        (neumannSemigroupLp Ω hΩ p hp t) =
      Lp.dualEquiv ℝ (volume.restrict (Ω : Set E)) q p hp
        (neumannSemigroupLp Ω hΩ q hq t g) := by
  ext f; rw [ContinuousLinearMap.comp_apply, Lp.dualEquiv_apply, Lp.dualEquiv_apply]
  simpa only [mul_comm] using neumannSemigroupLp_integral_mul_comm Ω hΩ hp hq t f g

/-- **Resolvent consistency**: on `L²(Ω) ∩ L^p(Ω)`, the `L^p`-resolvent of `neumannSemigroupLp`
agrees a.e. with `neumannResolventL2`. -/
theorem neumannSemigroupLp_resolvent_apply_of_memLp (Ω : Opens E) (hΩ : volume (Ω : Set E) ≠ ∞)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) (hf : MemLp f p (volume.restrict (Ω : Set E))) :
    ((neumannSemigroupLp Ω hΩ p hp).resolvent lam hlam (hf.toLp f) : E → ℝ)
      =ᵐ[volume.restrict (Ω : Set E)] neumannResolventL2 Ω hlam f := by
  let μ := volume.restrict (Ω : Set E); let Tp := neumannSemigroupLp Ω hΩ p hp
  let T2 := neumannSemigroupL2 Ω; have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable Fact.out) ((Lp.memLp _).integrable one_le_two) fun s _ hs ↦ ?_
  set ip := Set.setIntegralLp (𝕜 := ℝ) (F := ℝ) (p := p) (μ := μ) s hs
  set i2 := Set.setIntegralLp (𝕜 := ℝ) (F := ℝ) (p := 2) (μ := μ) s hs
  rw [← Set.setIntegralLp_apply (𝕜 := ℝ) s hs, ← Set.setIntegralLp_apply (𝕜 := ℝ) s hs,
    ← neumannSemigroupL2_resolvent Ω hlam, Tp.resolvent_apply, T2.resolvent_apply,
    ← ip.integral_comp_comm (Tp.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
      Tp.hasGrowthBound lam hlam _),
    ← i2.integral_comp_comm (T2.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
      T2.hasGrowthBound lam hlam _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [map_smul, smul_eq_mul, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply, ip, i2, Set.setIntegralLp_apply]
  congr 1; exact integral_congr_ae (ae_restrict_of_ae
    (neumannSemigroupLp_apply_of_memLp Ω hΩ p hp t.toNNReal f hf))

/-- **Positivity of the `L^p`-resolvent** of `neumannSemigroupLp`. -/
theorem neumannSemigroupLp_resolvent_nonneg (Ω : Opens E) (hΩ : volume (Ω : Set E) ≠ ∞)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℝ p (volume.restrict (Ω : Set E))} (hf : 0 ≤ f) :
    0 ≤ (neumannSemigroupLp Ω hΩ p hp).resolvent lam hlam f :=
  nonneg_of_consistent_L2 hp ((neumannSemigroupLp Ω hΩ p hp).resolvent lam hlam)
    (neumannResolventL2 Ω hlam) (fun _ hg ↦ neumannResolventL2_nonneg Ω hlam hg)
    (neumannSemigroupLp_resolvent_apply_of_memLp Ω hΩ p hp hlam) hf

/-- Non-vacuity witness: on any open set `Ω` of finite measure, constant functions are fixed by
`neumannSemigroupL2 Ω t`, illustrating Markovianity on bounded domains. -/
theorem neumannSemigroupL2_const (Ω : Opens E) (hΩ : volume (Ω : Set E) ≠ ∞) (c : ℝ) (t : ℝ≥0) :
    let : IsFiniteMeasure (volume.restrict (Ω : Set E)) := isFiniteMeasure_restrict.mpr hΩ
    neumannSemigroupL2 Ω t ((memLp_const c).toLp (fun _ ↦ c)) = (memLp_const c).toLp (fun _ ↦ c) :=
  by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) := isFiniteMeasure_restrict.mpr hΩ
  set cLp : Lp ℝ 2 (volume.restrict (Ω : Set E)) := (memLp_const c).toLp (fun _ ↦ c)
  set cW : W1p volume Ω 2 := W1p.const c; have hcW : W1p.value cW = cLp := W1p.value_const c
  have hres : ∀ {lam : ℝ} (hlam : 0 < lam), (lam • neumannResolventL2 Ω hlam) cLp = cLp :=
    fun {lam} hlam ↦ by
      have hW : lam⁻¹ • cW = neumannResolventW1p Ω hlam cLp :=
        eq_neumannResolventW1p Ω hlam fun v ↦ by
          rw [neumannForm_apply, show W1p.gradient (lam⁻¹ • cW) = 0 from by
            rw [map_smul, W1p.gradient_const, smul_zero], inner_zero_left, zero_add,
            show W1p.value (lam⁻¹ • cW) = lam⁻¹ • cLp from by rw [map_smul, hcW], inner_smul_left]
          simp [hlam.ne']
      rw [smul_apply, neumannResolventL2_apply, ← hW, map_smul, hcW, smul_smul,
        mul_inv_cancel₀ hlam.ne', one_smul]
  refine tendsto_nhds_unique ((isMDissipative_neumannLaplacianL2 Ω).tendsto_yosidaLimitSemigroup
    (dense_neumannLaplacianL2_domain Ω) t cLp) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hsum := (hasSum_exp_yosida_neumann Ω hlam t cLp).congr_fun fun k ↦ by
    rw [clm_pow_preserves (P := (· = cLp)) (fun _ hx ↦ hx ▸ hres hlam) k rfl]
  have hsum2 := ((hasSum_real_exp ((t : ℝ) * lam)).mul_left (Real.exp (-(t * lam)))).smul_const cLp
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at hsum2
  exact (hsum.unique (hsum2.congr_fun fun k ↦ by congr 1; ring)).symm

end LpSemigroup

end TauCeti.PDE
end
