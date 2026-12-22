module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Continuous Smoluchowski Coagulation Kernels, Operators, and Tail-Flux Identities

This module develops the one-dimensional continuous Smoluchowski coagulation equation on cluster
volumes $v \in (0, \infty)$: admissible symmetric coagulation kernels with power-growth and
half-interval submonotonicity bounds, concrete physical kernels (constant, additive, gravitational
sedimentation, and the hydrodynamic rain kernel) together with a diagonal Gaussian counterexample
to half-interval submonotonicity, the gain, folded-gain, and loss collision operators, the
Filbet–Laurençot–Norris truncated first-moment tail-flux identity on $(0, M)$, and quantitative
vanishing of the tail mass flux under algebraic decay $(1 + v)^{-q}$ for $q > \max(2, 1 + \gamma)$.

## Main declarations

* `Coagulation.IsSymmetricKernel`, `Coagulation.HasPowerGrowthBound`,
  `Coagulation.IsSubmonotoneOnHalf`, `Coagulation.IsCoagulationKernel`: Borel-measurable
  nonnegative symmetric kernels on $(0, \infty)^2$, power-growth bounds, half-interval
  submonotonicity on $0 < w \le v / 2$, and the bundled kernel typeclass.
* `Coagulation.constKernel`, `Coagulation.sumKernel`, `Coagulation.sedimentationKernel`,
  `Coagulation.rainKernel`, `Coagulation.diagGaussianKernel`: constant, additive, gravitational
  sedimentation, hydrodynamic rain ($\beta = 2/3$, $\gamma = 4/3$), and diagonal Gaussian kernels.
* `Coagulation.gainOp`, `Coagulation.foldedGainOp`, `Coagulation.lossRate`,
  `Coagulation.lossOp`, `Coagulation.smoluchowskiOp`, `Coagulation.gainOp_eq_foldedGainOp`:
  continuous Smoluchowski operators and the folded-gain reflection identity on $(0, v / 2)$.
* `Coagulation.setIntegral_mul_smoluchowskiOp_Ioo`: exact truncated first-moment tail-flux identity
  $\int_0^M v Q(K, f)(v) \, dv = -\int_0^M \int_{M-w}^\infty w K(w, u) f(w) f(u) \, du \, dw$.
* `Coagulation.tailEnvelopeIntegral`, `Coagulation.tailEnvelopeIntegral_le`,
  `Coagulation.tendsto_tailEnvelopeIntegral_zero`,
  `Coagulation.abs_setIntegral_mul_smoluchowskiOp_Ioo_le`,
  `Coagulation.tendsto_tailFlux_zero_of_rpow_bound`,
  `Coagulation.tendsto_setIntegral_mul_smoluchowskiOp_zero_of_rpow_bound`: quantitative algebraic
  tail-flux envelope decay and asymptotic mass conservation under $(1 + v)^{-q}$ bounds.

## References

* Iulia Cristian, Barbara Niethammer, Juan J. L. Velázquez, *On an inhomogeneous coagulation
  model with a differential sedimentation kernel*, arXiv:2404.11418 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Coagulation

/-! ### Section 1: Kernel Properties and Typeclass on $(0, \infty)^2$ -/

section KernelClass

/-- A binary kernel $K : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a symmetric coagulation
kernel on $(0, \infty)^2$ if $(v, w) \mapsto K(v, w)$ is Borel measurable on $\mathbb{R}^2$ and
nonnegative and symmetric on $(0, \infty)^2$. -/
def IsSymmetricKernel (K : ℝ → ℝ → ℝ) : Prop :=
  Measurable (uncurry K) ∧ (∀ ⦃v w : ℝ⦄, 0 < v → 0 < w → 0 ≤ K v w) ∧
    (∀ ⦃v w : ℝ⦄, 0 < v → 0 < w → K v w = K w v)

/-- Definitional unfolding of `IsSymmetricKernel`. -/
lemma isSymmetricKernel_def (K : ℝ → ℝ → ℝ) :
    IsSymmetricKernel K ↔ Measurable (uncurry K) ∧ (∀ ⦃v w : ℝ⦄, 0 < v → 0 < w → 0 ≤ K v w) ∧
      (∀ ⦃v w : ℝ⦄, 0 < v → 0 < w → K v w = K w v) := Iff.rfl

@[simp, grind =]
lemma isSymmetricKernel_iff {K : ℝ → ℝ → ℝ} :
    IsSymmetricKernel K ↔ Measurable (uncurry K) ∧ (∀ ⦃v w : ℝ⦄, 0 < v → 0 < w → 0 ≤ K v w) ∧
      (∀ ⦃v w : ℝ⦄, 0 < v → 0 < w → K v w = K w v) := Iff.rfl

/-- Joint Borel measurability of $(v, w) \mapsto K(v, w)$ for a symmetric kernel. -/
lemma IsSymmetricKernel.measurable_uncurry {K : ℝ → ℝ → ℝ} (hK : IsSymmetricKernel K) :
    Measurable (uncurry K) := hK.1

/-- Measurability of the left slice $v \mapsto K(v, w)$ for fixed $w \in \mathbb{R}$. -/
lemma IsSymmetricKernel.measurable_left {K : ℝ → ℝ → ℝ} (hK : IsSymmetricKernel K) (w : ℝ) :
    Measurable (fun v ↦ K v w) := hK.measurable_uncurry.comp (measurable_id.prodMk measurable_const)

/-- Measurability of the right slice $w \mapsto K(v, w)$ for fixed $v \in \mathbb{R}$. -/
lemma IsSymmetricKernel.measurable_right {K : ℝ → ℝ → ℝ} (hK : IsSymmetricKernel K) (v : ℝ) :
    Measurable (fun w ↦ K v w) := hK.measurable_uncurry.comp (measurable_const.prodMk measurable_id)

/-- Measurability of the shifted gain slice $w \mapsto K(v - w, w)$ for fixed $v \in \mathbb{R}$. -/
lemma IsSymmetricKernel.measurable_sub_left {K : ℝ → ℝ → ℝ} (hK : IsSymmetricKernel K) (v : ℝ) :
    Measurable (fun w ↦ K (v - w) w) :=
  hK.measurable_uncurry.comp ((measurable_const.sub measurable_id).prodMk measurable_id)

/-- Pointwise nonnegativity $0 \le K(v, w)$ on $(0, \infty)^2$. -/
lemma IsSymmetricKernel.nonneg {K : ℝ → ℝ → ℝ} (hK : IsSymmetricKernel K)
    {v w : ℝ} (hv : 0 < v) (hw : 0 < w) : 0 ≤ K v w := hK.2.1 hv hw

/-- Pointwise symmetry $K(v, w) = K(w, v)$ on $(0, \infty)^2$. -/
lemma IsSymmetricKernel.symm {K : ℝ → ℝ → ℝ} (hK : IsSymmetricKernel K)
    {v w : ℝ} (hv : 0 < v) (hw : 0 < w) : K v w = K w v := hK.2.2 hv hw

/-- Power-growth bound on $(0, \infty)^2$: $\kappa \ge 0$ and
$K(v, w) \le \kappa (1 + v^\gamma + w^\gamma)$ for all $v, w > 0$. -/
def HasPowerGrowthBound (K : ℝ → ℝ → ℝ) (γ κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∀ ⦃v w : ℝ⦄, 0 < v → 0 < w → K v w ≤ κ * (1 + v ^ γ + w ^ γ)

/-- Definitional unfolding of `HasPowerGrowthBound`. -/
lemma hasPowerGrowthBound_def (K : ℝ → ℝ → ℝ) (γ κ : ℝ) :
    HasPowerGrowthBound K γ κ ↔
      0 ≤ κ ∧ ∀ ⦃v w : ℝ⦄, 0 < v → 0 < w → K v w ≤ κ * (1 + v ^ γ + w ^ γ) := Iff.rfl

@[simp, grind =]
lemma hasPowerGrowthBound_iff {K : ℝ → ℝ → ℝ} {γ κ : ℝ} :
    HasPowerGrowthBound K γ κ ↔
      0 ≤ κ ∧ ∀ ⦃v w : ℝ⦄, 0 < v → 0 < w → K v w ≤ κ * (1 + v ^ γ + w ^ γ) := Iff.rfl

/-- Nonnegativity of $\kappa$ in `HasPowerGrowthBound K γ κ`. -/
lemma HasPowerGrowthBound.nonneg {K : ℝ → ℝ → ℝ} {γ κ : ℝ}
    (hK : HasPowerGrowthBound K γ κ) : 0 ≤ κ := hK.1

/-- Pointwise upper bound $K(v, w) \le \kappa (1 + v^\gamma + w^\gamma)$ on $(0, \infty)^2$. -/
lemma HasPowerGrowthBound.le {K : ℝ → ℝ → ℝ} {γ κ : ℝ}
    (hK : HasPowerGrowthBound K γ κ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    K v w ≤ κ * (1 + v ^ γ + w ^ γ) := hK.2 hv hw

/-- Gain-interval upper bound: if `HasPowerGrowthBound K γ κ` holds with $\gamma \ge 0$, then
$K(v - w, w) \le \kappa (1 + 2 v^\gamma)$ whenever $0 < w < v$. -/
lemma HasPowerGrowthBound.sub_le {K : ℝ → ℝ → ℝ} {γ κ : ℝ}
    (hK : HasPowerGrowthBound K γ κ) (hγ : 0 ≤ γ) {v w : ℝ} (hw : 0 < w) (hwv : w < v) :
    K (v - w) w ≤ κ * (1 + 2 * v ^ γ) := by
  have hvw : 0 < v - w := sub_pos.mpr hwv
  have h1 : (v - w) ^ γ ≤ v ^ γ := Real.rpow_le_rpow hvw.le (by linarith) hγ
  have h2 : w ^ γ ≤ v ^ γ := Real.rpow_le_rpow hw.le hwv.le hγ
  exact (hK.le hvw hw).trans (mul_le_mul_of_nonneg_left (by linarith) hK.nonneg)

/-- Half-interval submonotonicity on $(0, \infty)$: $\kappa > 0$ and
$K(v - w, w) \le \kappa K(v, w)$ whenever $0 < v$, $0 < w$, and $w \le v / 2$. -/
def IsSubmonotoneOnHalf (K : ℝ → ℝ → ℝ) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ ⦃v w : ℝ⦄, 0 < v → 0 < w → w ≤ v / 2 → K (v - w) w ≤ κ * K v w

/-- Definitional unfolding of `IsSubmonotoneOnHalf`. -/
lemma isSubmonotoneOnHalf_def (K : ℝ → ℝ → ℝ) (κ : ℝ) :
    IsSubmonotoneOnHalf K κ ↔
      0 < κ ∧ ∀ ⦃v w : ℝ⦄, 0 < v → 0 < w → w ≤ v / 2 → K (v - w) w ≤ κ * K v w := Iff.rfl

@[simp, grind =]
lemma isSubmonotoneOnHalf_iff {K : ℝ → ℝ → ℝ} {κ : ℝ} :
    IsSubmonotoneOnHalf K κ ↔
      0 < κ ∧ ∀ ⦃v w : ℝ⦄, 0 < v → 0 < w → w ≤ v / 2 → K (v - w) w ≤ κ * K v w := Iff.rfl

/-- Strict positivity of $\kappa$ in `IsSubmonotoneOnHalf K κ`. -/
lemma IsSubmonotoneOnHalf.pos {K : ℝ → ℝ → ℝ} {κ : ℝ} (hK : IsSubmonotoneOnHalf K κ) : 0 < κ := hK.1

/-- Nonnegativity of $\kappa$ in `IsSubmonotoneOnHalf K κ`. -/
lemma IsSubmonotoneOnHalf.nonneg {K : ℝ → ℝ → ℝ} {κ : ℝ} (hK : IsSubmonotoneOnHalf K κ) :
    0 ≤ κ := hK.pos.le

/-- Pointwise bound $K(v - w, w) \le \kappa K(v, w)$ for $0 < w \le v / 2$. -/
lemma IsSubmonotoneOnHalf.le {K : ℝ → ℝ → ℝ} {κ : ℝ} (hK : IsSubmonotoneOnHalf K κ)
    {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (hwv : w ≤ v / 2) : K (v - w) w ≤ κ * K v w :=
  hK.2 hv hw hwv

/-- Admissible continuous coagulation kernel of growth exponent $\gamma \ge 0$ on $(0, \infty)^2$,
bundling measurability, nonnegativity, symmetry, power growth, and half-interval submonotonicity. -/
class IsCoagulationKernel (K : ℝ → ℝ → ℝ) (γ : ℝ) : Prop where
  /-- Nonnegativity of the growth exponent $\gamma$. -/
  gamma_nonneg : 0 ≤ γ
  /-- Measurability on $\mathbb{R}^2$ and nonnegativity and symmetry on $(0, \infty)^2$. -/
  isSymmetricKernel : IsSymmetricKernel K
  /-- Existence of an algebraic growth constant of order $\gamma$. -/
  exists_hasPowerGrowthBound : ∃ κ, HasPowerGrowthBound K γ κ
  /-- Existence of a half-interval submonotonicity constant on $0 < w \le v / 2$. -/
  exists_isSubmonotoneOnHalf : ∃ κ, IsSubmonotoneOnHalf K κ

/-- Characterization of `IsCoagulationKernel K γ` in terms of its four defining conditions. -/
theorem isCoagulationKernel_iff {K : ℝ → ℝ → ℝ} {γ : ℝ} :
    IsCoagulationKernel K γ ↔ 0 ≤ γ ∧ IsSymmetricKernel K ∧
      (∃ κ, HasPowerGrowthBound K γ κ) ∧ (∃ κ, IsSubmonotoneOnHalf K κ) :=
  ⟨fun h ↦ ⟨h.gamma_nonneg, h.isSymmetricKernel, h.exists_hasPowerGrowthBound,
      h.exists_isSubmonotoneOnHalf⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

end KernelClass

/-! ### Section 2: Concrete Physical Coagulation Kernels and Separation Witnesses -/

section ConcreteKernels

/-- Constant coagulation kernel $K_c(v, w) = c$. -/
def constKernel (c : ℝ) (_v _w : ℝ) : ℝ := c

/-- Definitional unfolding of `constKernel`. -/
lemma constKernel_def (c : ℝ) : constKernel c = fun _ _ ↦ c := rfl

@[simp, grind =]
lemma constKernel_apply (c v w : ℝ) : constKernel c v w = c := rfl

/-- For $c \ge 0$, `constKernel c` is a symmetric coagulation kernel. -/
lemma isSymmetricKernel_constKernel {c : ℝ} (hc : 0 ≤ c) : IsSymmetricKernel (constKernel c) :=
  ⟨measurable_const, fun _ _ _ _ ↦ hc, fun _ _ _ _ ↦ rfl⟩

/-- For $c \ge 0$, `constKernel c` satisfies `HasPowerGrowthBound (constKernel c) 0 c`. -/
lemma hasPowerGrowthBound_constKernel {c : ℝ} (hc : 0 ≤ c) :
    HasPowerGrowthBound (constKernel c) 0 c :=
  ⟨hc, fun _ _ _ _ ↦ by simp only [constKernel_apply, Real.rpow_zero]; linarith⟩

/-- For every $c \in \mathbb{R}$, `constKernel c` satisfies `IsSubmonotoneOnHalf` with $\kappa = 1$.
-/
lemma isSubmonotoneOnHalf_constKernel (c : ℝ) : IsSubmonotoneOnHalf (constKernel c) 1 :=
  ⟨zero_lt_one, fun _ _ _ _ _ ↦ by simp⟩

/-- For $c \ge 0$, `constKernel c` is an admissible coagulation kernel of growth exponent $0$. -/
theorem isCoagulationKernel_constKernel {c : ℝ} (hc : 0 ≤ c) :
    IsCoagulationKernel (constKernel c) 0 :=
  ⟨le_rfl, isSymmetricKernel_constKernel hc, ⟨c, hasPowerGrowthBound_constKernel hc⟩,
    ⟨1, isSubmonotoneOnHalf_constKernel c⟩⟩

/-- `constKernel c` satisfies `IsCoagulationKernel` at $\gamma = 0$ if and only if $0 \le c$. -/
theorem isCoagulationKernel_constKernel_iff {c : ℝ} :
    IsCoagulationKernel (constKernel c) 0 ↔ 0 ≤ c :=
  ⟨fun h ↦ h.isSymmetricKernel.nonneg zero_lt_one zero_lt_one, isCoagulationKernel_constKernel⟩

/-- Additive power coagulation kernel $K_{\mathrm{sum},\gamma}(v, w) = v^\gamma + w^\gamma$. -/
noncomputable def sumKernel (γ : ℝ) (v w : ℝ) : ℝ := v ^ γ + w ^ γ

/-- Definitional unfolding of `sumKernel`. -/
lemma sumKernel_def (γ : ℝ) : sumKernel γ = fun v w ↦ v ^ γ + w ^ γ := rfl

@[simp, grind =]
lemma sumKernel_apply (γ v w : ℝ) : sumKernel γ v w = v ^ γ + w ^ γ := rfl

/-- For every $\gamma \in \mathbb{R}$, `sumKernel γ` is a symmetric kernel on $(0, \infty)^2$. -/
lemma isSymmetricKernel_sumKernel (γ : ℝ) : IsSymmetricKernel (sumKernel γ) :=
  ⟨(measurable_fst.pow_const γ).add (measurable_snd.pow_const γ),
    fun _ _ hv hw ↦ add_nonneg (Real.rpow_nonneg hv.le γ) (Real.rpow_nonneg hw.le γ),
    fun v w _ _ ↦ add_comm (v ^ γ) (w ^ γ)⟩

/-- `sumKernel γ` satisfies `HasPowerGrowthBound (sumKernel γ) γ 1` for all $\gamma \in \mathbb{R}$.
-/
lemma hasPowerGrowthBound_sumKernel (γ : ℝ) : HasPowerGrowthBound (sumKernel γ) γ 1 :=
  ⟨zero_le_one, fun _ _ _ _ ↦ by simp only [sumKernel_apply, one_mul]; linarith⟩

/-- For $\gamma \ge 0$, `sumKernel γ` satisfies `IsSubmonotoneOnHalf` with $\kappa = 1$. -/
lemma isSubmonotoneOnHalf_sumKernel {γ : ℝ} (hγ : 0 ≤ γ) : IsSubmonotoneOnHalf (sumKernel γ) 1 := by
  refine ⟨zero_lt_one, fun v w _ hw hwv ↦ ?_⟩
  simp only [sumKernel_apply, one_mul]
  linarith [Real.rpow_le_rpow (by linarith : 0 ≤ v - w) (by linarith : v - w ≤ v) hγ]

/-- For $\gamma \ge 0$, `sumKernel γ` is an admissible coagulation kernel of exponent $\gamma$. -/
theorem isCoagulationKernel_sumKernel {γ : ℝ} (hγ : 0 ≤ γ) :
    IsCoagulationKernel (sumKernel γ) γ :=
  ⟨hγ, isSymmetricKernel_sumKernel γ, ⟨1, hasPowerGrowthBound_sumKernel γ⟩,
    ⟨1, isSubmonotoneOnHalf_sumKernel hγ⟩⟩

/-- Generalized gravitational sedimentation kernel
$K_{\beta, \gamma}(v, w) = (v^\beta + w^\beta)
  \lvert v^{\gamma - \beta} - w^{\gamma - \beta} \rvert$. -/
noncomputable def sedimentationKernel (β γ : ℝ) (v w : ℝ) : ℝ :=
  (v ^ β + w ^ β) * |v ^ (γ - β) - w ^ (γ - β)|

/-- Definitional unfolding of `sedimentationKernel`. -/
lemma sedimentationKernel_def (β γ : ℝ) :
    sedimentationKernel β γ = fun v w ↦ (v ^ β + w ^ β) * |v ^ (γ - β) - w ^ (γ - β)| := rfl

@[simp, grind =]
lemma sedimentationKernel_apply (β γ v w : ℝ) :
    sedimentationKernel β γ v w = (v ^ β + w ^ β) * |v ^ (γ - β) - w ^ (γ - β)| := rfl

/-- For all $\beta, \gamma \in \mathbb{R}$, `sedimentationKernel β γ` is a symmetric kernel. -/
lemma isSymmetricKernel_sedimentationKernel (β γ : ℝ) :
    IsSymmetricKernel (sedimentationKernel β γ) := by
  have hm : Measurable (uncurry (sedimentationKernel β γ)) :=
    ((measurable_fst.pow_const β).add (measurable_snd.pow_const β)).mul
      (continuous_abs.measurable.comp
        ((measurable_fst.pow_const (γ - β)).sub (measurable_snd.pow_const (γ - β))))
  refine ⟨hm, fun _ _ hv hw ↦ mul_nonneg (add_nonneg (Real.rpow_nonneg hv.le β)
    (Real.rpow_nonneg hw.le β)) (abs_nonneg _), fun v w _ _ ↦ ?_⟩
  simp only [sedimentationKernel_apply, add_comm (v ^ β) (w ^ β), abs_sub_comm]

private lemma sedimentationKernel_le_two_mul_rpow_of_le {β γ u w : ℝ}
    (hβ : 0 ≤ β) (hβγ : β ≤ γ) (hu : 0 < u) (huw : u ≤ w) :
    sedimentationKernel β γ u w ≤ 2 * w ^ γ := by
  have hw : 0 < w := hu.trans_le huw
  have h1 : u ^ β ≤ w ^ β := Real.rpow_le_rpow hu.le huw hβ
  have h2 : u ^ (γ - β) ≤ w ^ (γ - β) := Real.rpow_le_rpow hu.le huw (sub_nonneg.mpr hβγ)
  have hu_nn : 0 ≤ u ^ (γ - β) := Real.rpow_nonneg hu.le (γ - β)
  have hw_β_nn : 0 ≤ w ^ β := Real.rpow_nonneg hw.le β
  have habs : |u ^ (γ - β) - w ^ (γ - β)| ≤ w ^ (γ - β) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)]; linarith
  calc sedimentationKernel β γ u w ≤ (2 * w ^ β) * w ^ (γ - β) :=
        mul_le_mul (by linarith) habs (abs_nonneg _) (by linarith)
    _ = 2 * (w ^ β * w ^ (γ - β)) := by ring
    _ = 2 * w ^ γ := by rw [← Real.rpow_add hw, add_sub_cancel]

/-- For $0 \le \beta \le \gamma$, `sedimentationKernel β γ` has power-growth bound of order $\gamma$
with $\kappa = 2$. -/
lemma hasPowerGrowthBound_sedimentationKernel {β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) :
    HasPowerGrowthBound (sedimentationKernel β γ) γ 2 := by
  refine ⟨by norm_num, fun v w hv hw ↦ ?_⟩
  have hvγ : 0 ≤ v ^ γ := Real.rpow_nonneg hv.le γ
  have hwγ : 0 ≤ w ^ γ := Real.rpow_nonneg hw.le γ
  rcases le_total v w with hvw | hwv
  · linarith [sedimentationKernel_le_two_mul_rpow_of_le hβ hβγ hv hvw]
  · linarith [(isSymmetricKernel_sedimentationKernel β γ).symm hv hw,
      sedimentationKernel_le_two_mul_rpow_of_le hβ hβγ hw hwv]

/-- For $0 \le \beta \le \gamma$, `sedimentationKernel β γ` satisfies `IsSubmonotoneOnHalf` with
$\kappa = 1$. -/
lemma isSubmonotoneOnHalf_sedimentationKernel {β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) :
    IsSubmonotoneOnHalf (sedimentationKernel β γ) 1 := by
  refine ⟨zero_lt_one, fun v w _ hw hwv ↦ ?_⟩
  have hvw_ge : w ≤ v - w := by linarith
  have hvw_le : v - w ≤ v := by linarith
  have hvw_pos : 0 < v - w := hw.trans_le hvw_ge
  have hβ_le : (v - w) ^ β ≤ v ^ β := Real.rpow_le_rpow hvw_pos.le hvw_le hβ
  have hγβ : 0 ≤ γ - β := sub_nonneg.mpr hβγ
  have hd1 : w ^ (γ - β) ≤ (v - w) ^ (γ - β) := Real.rpow_le_rpow hw.le hvw_ge hγβ
  have hd2 : (v - w) ^ (γ - β) ≤ v ^ (γ - β) := Real.rpow_le_rpow hvw_pos.le hvw_le hγβ
  simp only [sedimentationKernel_apply, one_mul,
    abs_of_nonneg (sub_nonneg.mpr hd1), abs_of_nonneg (sub_nonneg.mpr (hd1.trans hd2))]
  exact mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr hd1)
    (add_nonneg (Real.rpow_nonneg (hvw_pos.trans_le hvw_le).le β) (Real.rpow_nonneg hw.le β))

/-- For $0 \le \beta \le \gamma$, `sedimentationKernel β γ` is an admissible coagulation kernel. -/
theorem isCoagulationKernel_sedimentationKernel {β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) :
    IsCoagulationKernel (sedimentationKernel β γ) γ :=
  ⟨hβ.trans hβγ, isSymmetricKernel_sedimentationKernel β γ,
    ⟨2, hasPowerGrowthBound_sedimentationKernel hβ hβγ⟩,
    ⟨1, isSubmonotoneOnHalf_sedimentationKernel hβ hβγ⟩⟩

/-- Physical hydrodynamic rain coagulation kernel
$K_{\mathrm{rain}}(v, w) = (v^{2/3} + w^{2/3}) \lvert v^{2/3} - w^{2/3} \rvert$. -/
noncomputable def rainKernel : ℝ → ℝ → ℝ := sedimentationKernel (2 / 3) (4 / 3)

/-- Definitional unfolding of `rainKernel`. -/
lemma rainKernel_def : rainKernel = sedimentationKernel (2 / 3) (4 / 3) := rfl

@[simp, grind =]
lemma rainKernel_apply (v w : ℝ) :
    rainKernel v w = (v ^ (2 / 3 : ℝ) + w ^ (2 / 3 : ℝ)) *
      |v ^ ((4 : ℝ) / 3 - 2 / 3) - w ^ ((4 : ℝ) / 3 - 2 / 3)| := rfl

/-- `rainKernel` is a symmetric kernel on $(0, \infty)^2$. -/
lemma isSymmetricKernel_rainKernel : IsSymmetricKernel rainKernel :=
  isSymmetricKernel_sedimentationKernel (2 / 3) (4 / 3)

/-- `rainKernel` satisfies `HasPowerGrowthBound rainKernel (4 / 3) 2`. -/
lemma hasPowerGrowthBound_rainKernel : HasPowerGrowthBound rainKernel (4 / 3) 2 :=
  hasPowerGrowthBound_sedimentationKernel (by norm_num) (by norm_num)

/-- `rainKernel` satisfies `IsSubmonotoneOnHalf rainKernel 1`. -/
lemma isSubmonotoneOnHalf_rainKernel : IsSubmonotoneOnHalf rainKernel 1 :=
  isSubmonotoneOnHalf_sedimentationKernel (by norm_num) (by norm_num)

/-- `rainKernel` is an admissible coagulation kernel of growth exponent $4 / 3$. -/
instance instIsCoagulationKernelRainKernel : IsCoagulationKernel rainKernel (4 / 3) :=
  isCoagulationKernel_sedimentationKernel (by norm_num) (by norm_num)

/-- Theorem alias for `instIsCoagulationKernelRainKernel`. -/
theorem isCoagulationKernel_rainKernel : IsCoagulationKernel rainKernel (4 / 3) := inferInstance

/-- Diagonal Gaussian kernel $K_{\mathrm{diag}}(v, w) = \exp(-(v - w)^2)$, which concentrates along
equal-size collisions $v = w$ and violates half-interval submonotonicity at $w = v / 2$. -/
noncomputable def diagGaussianKernel (v w : ℝ) : ℝ := Real.exp (-(v - w) ^ 2)

/-- Definitional unfolding of `diagGaussianKernel`. -/
lemma diagGaussianKernel_def : diagGaussianKernel = fun v w ↦ Real.exp (-(v - w) ^ 2) := rfl

@[simp, grind =]
lemma diagGaussianKernel_apply (v w : ℝ) : diagGaussianKernel v w = Real.exp (-(v - w) ^ 2) := rfl

/-- `diagGaussianKernel` is Borel measurable, nonnegative, and symmetric on $(0, \infty)^2$. -/
lemma isSymmetricKernel_diagGaussianKernel : IsSymmetricKernel diagGaussianKernel := by
  refine ⟨(((measurable_fst.sub measurable_snd).pow_const 2).neg).exp,
    fun _ _ _ _ ↦ (Real.exp_pos _).le, fun v w _ _ ↦ ?_⟩
  simp only [diagGaussianKernel_apply]; congr 1; ring

/-- `diagGaussianKernel` satisfies `HasPowerGrowthBound diagGaussianKernel 0 1`. -/
lemma hasPowerGrowthBound_diagGaussianKernel : HasPowerGrowthBound diagGaussianKernel 0 1 := by
  refine ⟨zero_le_one, fun v w _ _ ↦ ?_⟩
  simp only [diagGaussianKernel_apply, Real.rpow_zero, one_mul]
  have hexp : Real.exp (-(v - w) ^ 2) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (v - w)])
  linarith

/-- `diagGaussianKernel` fails `IsSubmonotoneOnHalf` for every constant $\kappa$: evaluating at
$v = 2\kappa > 0$ and $w = \kappa = v / 2$ yields $1 \le \kappa e^{-\kappa^2}$, contradicting
$e^{\kappa^2} \ge \kappa^2 + 1 > \kappa$. -/
theorem not_exists_isSubmonotoneOnHalf_diagGaussianKernel :
    ¬ ∃ κ, IsSubmonotoneOnHalf diagGaussianKernel κ := by
  rintro ⟨κ, hκ⟩
  have hle := hκ.le (v := 2 * κ) (w := κ) (by linarith [hκ.pos]) hκ.pos (by linarith)
  simp only [diagGaussianKernel_apply, show 2 * κ - κ = κ by ring, sub_self] at hle
  norm_num at hle
  have hmul : Real.exp (κ ^ 2) ≤ κ * (Real.exp (-κ ^ 2) * Real.exp (κ ^ 2)) := by
    nlinarith [Real.exp_pos (κ ^ 2)]
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  nlinarith [Real.add_one_le_exp (κ ^ 2), sq_nonneg (κ - 1 / 2)]

/-- `diagGaussianKernel` is not an admissible `IsCoagulationKernel` for any exponent $\gamma$. -/
theorem not_isCoagulationKernel_diagGaussianKernel (γ : ℝ) :
    ¬ IsCoagulationKernel diagGaussianKernel γ :=
  fun h ↦ not_exists_isSubmonotoneOnHalf_diagGaussianKernel h.exists_isSubmonotoneOnHalf

/-- Non-vacuity and non-tautology witnesses for `IsCoagulationKernel` at $\gamma = 0$. -/
theorem exists_isCoagulationKernel_and_not_isCoagulationKernel :
    (∃ K : ℝ → ℝ → ℝ, IsCoagulationKernel K 0) ∧ (∃ K : ℝ → ℝ → ℝ, ¬ IsCoagulationKernel K 0) :=
  ⟨⟨constKernel 1, isCoagulationKernel_constKernel zero_le_one⟩,
    ⟨diagGaussianKernel, not_isCoagulationKernel_diagGaussianKernel 0⟩⟩

end ConcreteKernels

/-! ### Section 3: Continuous Smoluchowski Gain, Folded-Gain, and Loss Operators -/

section Operators

/-- Continuous Smoluchowski gain operator
$Q^+(K, f)(v) = \frac{1}{2} \int_0^v K(v - w, w) f(v - w) f(w) \, dw$. -/
noncomputable def gainOp (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  (1 / 2) * ∫ w in Ioo 0 v, K (v - w) w * f (v - w) * f w

/-- Definitional unfolding of `gainOp`. -/
lemma gainOp_def (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) :
    gainOp K f = fun v ↦ (1 / 2) * ∫ w in Ioo 0 v, K (v - w) w * f (v - w) * f w := rfl

@[simp, grind =]
lemma gainOp_apply (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (v : ℝ) :
    gainOp K f v = (1 / 2) * ∫ w in Ioo 0 v, K (v - w) w * f (v - w) * f w := rfl

/-- Bilinear folded Smoluchowski gain operator
$Q^+_{\mathrm{fold}}(K, f, g)(v) = \int_0^{v / 2} K(v - w, w) f(w) g(v - w) \, dw$. -/
noncomputable def foldedGainOp (K : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ w in Ioo 0 (v / 2), K (v - w) w * f w * g (v - w)

/-- Definitional unfolding of `foldedGainOp`. -/
lemma foldedGainOp_def (K : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) :
    foldedGainOp K f g = fun v ↦ ∫ w in Ioo 0 (v / 2), K (v - w) w * f w * g (v - w) := rfl

@[simp, grind =]
lemma foldedGainOp_apply (K : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) (v : ℝ) :
    foldedGainOp K f g v = ∫ w in Ioo 0 (v / 2), K (v - w) w * f w * g (v - w) := rfl

/-- Continuous Smoluchowski loss collision rate $L(K, f)(v) = \int_0^\infty K(v, w) f(w) \, dw$. -/
noncomputable def lossRate (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ := ∫ w in Ioi 0, K v w * f w

/-- Definitional unfolding of `lossRate`. -/
lemma lossRate_def (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) :
    lossRate K f = fun v ↦ ∫ w in Ioi 0, K v w * f w := rfl

@[simp, grind =]
lemma lossRate_apply (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (v : ℝ) :
    lossRate K f v = ∫ w in Ioi 0, K v w * f w := rfl

/-- Continuous Smoluchowski loss operator $Q^-(K, f)(v) = f(v) \int_0^\infty K(v, w) f(w) \, dw$. -/
noncomputable def lossOp (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ := f v * lossRate K f v

/-- Definitional unfolding of `lossOp`. -/
lemma lossOp_def (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : lossOp K f = fun v ↦ f v * lossRate K f v := rfl

@[simp, grind =]
lemma lossOp_apply (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (v : ℝ) : lossOp K f v = f v * lossRate K f v := rfl

/-- Full continuous Smoluchowski coagulation operator $Q(K, f)(v) = Q^+(K, f)(v) - Q^-(K, f)(v)$. -/
noncomputable def smoluchowskiOp (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  gainOp K f v - lossOp K f v

/-- Definitional unfolding of `smoluchowskiOp`. -/
lemma smoluchowskiOp_def (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) :
    smoluchowskiOp K f = fun v ↦ gainOp K f v - lossOp K f v := rfl

@[simp, grind =]
lemma smoluchowskiOp_apply (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (v : ℝ) :
    smoluchowskiOp K f v = gainOp K f v - lossOp K f v := rfl

/-- `gainOp K f v = 0` for nonpositive cluster volume $v \le 0$. -/
lemma gainOp_eq_zero_of_nonpos (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) {v : ℝ} (hv : v ≤ 0) :
    gainOp K f v = 0 := by rw [gainOp_apply, Ioo_eq_empty_of_le hv, setIntegral_empty, mul_zero]

/-- `foldedGainOp K f g v = 0` for nonpositive cluster volume $v \le 0$. -/
lemma foldedGainOp_eq_zero_of_nonpos (K : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) {v : ℝ} (hv : v ≤ 0) :
    foldedGainOp K f g v = 0 := by
  rw [foldedGainOp_apply, Ioo_eq_empty_of_le (by linarith : v / 2 ≤ 0), setIntegral_empty]

/-- Nonnegativity of `gainOp K f v` when $K$ and $f$ are nonnegative on $(0, \infty)$. -/
lemma gainOp_nonneg {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hK : ∀ ⦃u w : ℝ⦄, 0 < u → 0 < w → 0 ≤ K u w) (hf : ∀ ⦃u : ℝ⦄, 0 < u → 0 ≤ f u) (v : ℝ) :
    0 ≤ gainOp K f v := by
  rw [gainOp_apply]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun w hw ↦ ?_)
  exact mul_nonneg (mul_nonneg (hK (sub_pos.mpr hw.2) hw.1) (hf (sub_pos.mpr hw.2))) (hf hw.1)

/-- Nonnegativity of `foldedGainOp K f g v` when $K, f, g \ge 0$ on $(0, \infty)$. -/
lemma foldedGainOp_nonneg {K : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hK : ∀ ⦃u w : ℝ⦄, 0 < u → 0 < w → 0 ≤ K u w)
    (hf : ∀ ⦃u : ℝ⦄, 0 < u → 0 ≤ f u) (hg : ∀ ⦃u : ℝ⦄, 0 < u → 0 ≤ g u) (v : ℝ) :
    0 ≤ foldedGainOp K f g v := by
  rw [foldedGainOp_apply]
  refine setIntegral_nonneg measurableSet_Ioo fun w hw ↦ ?_
  have hvw : 0 < v - w := by linarith [hw.1, hw.2]
  exact mul_nonneg (mul_nonneg (hK hvw hw.1) (hf hw.1)) (hg hvw)

/-- Nonnegativity of `lossRate K f v` when $K(v, \cdot)$ and $f$ are nonnegative on $(0, \infty)$.
-/
lemma lossRate_nonneg {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {v : ℝ}
    (hK : ∀ ⦃w : ℝ⦄, 0 < w → 0 ≤ K v w) (hf : ∀ ⦃w : ℝ⦄, 0 < w → 0 ≤ f w) :
    0 ≤ lossRate K f v :=
  setIntegral_nonneg measurableSet_Ioi fun _ (hw : 0 < _) ↦ mul_nonneg (hK hw) (hf hw)

/-- Nonnegativity of `lossOp K f v` when $f(v) \ge 0$ and $K(v, \cdot), f \ge 0$ on $(0, \infty)$.
-/
lemma lossOp_nonneg {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {v : ℝ} (hfv : 0 ≤ f v)
    (hK : ∀ ⦃w : ℝ⦄, 0 < w → 0 ≤ K v w) (hf : ∀ ⦃w : ℝ⦄, 0 < w → 0 ≤ f w) : 0 ≤ lossOp K f v :=
  mul_nonneg hfv (lossRate_nonneg hK hf)

/-- Borel measurability of `gainOp K f` for a symmetric kernel $K$ and measurable $f$. -/
lemma measurable_gainOp {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hK : IsSymmetricKernel K) (hf : Measurable f) : Measurable (gainOp K f) := by
  let S : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1}
  have hS : MeasurableSet S := ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_fst)).measurableSet
  let G : ℝ × ℝ → ℝ := S.indicator fun p ↦ K (p.1 - p.2) p.2 * f (p.1 - p.2) * f p.2
  have hG : Measurable G :=
    (((hK.measurable_uncurry.comp ((measurable_fst.sub measurable_snd).prodMk measurable_snd)).mul
      (hf.comp (measurable_fst.sub measurable_snd))).mul (hf.comp measurable_snd)).indicator hS
  have hEq : gainOp K f = fun v ↦ (1 / 2) * ∫ w, G (v, w) := by
    ext v; rw [gainOp_apply]; congr 1
    rw [← integral_indicator (s := Ioo 0 v) measurableSet_Ioo]; rfl
  rw [hEq]; exact measurable_const.mul hG.stronglyMeasurable.integral_prod_right'.measurable

/-- Borel measurability of `foldedGainOp K f g` for a symmetric kernel $K$ and measurable $f, g$. -/
lemma measurable_foldedGainOp {K : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hK : IsSymmetricKernel K) (hf : Measurable f) (hg : Measurable g) :
    Measurable (foldedGainOp K f g) := by
  let S : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1 / 2}
  have hS : MeasurableSet S := ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd (continuous_fst.div_const 2))).measurableSet
  let G : ℝ × ℝ → ℝ := S.indicator fun p ↦ K (p.1 - p.2) p.2 * f p.2 * g (p.1 - p.2)
  have hG : Measurable G :=
    (((hK.measurable_uncurry.comp ((measurable_fst.sub measurable_snd).prodMk measurable_snd)).mul
      (hf.comp measurable_snd)).mul (hg.comp (measurable_fst.sub measurable_snd))).indicator hS
  have hEq : foldedGainOp K f g = fun v ↦ ∫ w, G (v, w) := by
    ext v; rw [foldedGainOp_apply, ← integral_indicator (s := Ioo 0 (v / 2)) measurableSet_Ioo]; rfl
  rw [hEq]; exact hG.stronglyMeasurable.integral_prod_right'.measurable

/-- Borel measurability of `lossRate K f` for a symmetric kernel $K$ and measurable $f$. -/
lemma measurable_lossRate {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hK : IsSymmetricKernel K) (hf : Measurable f) : Measurable (lossRate K f) :=
  ((hK.measurable_uncurry.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Ioi 0))).measurable

/-- Borel measurability of `lossOp K f` for a symmetric kernel $K$ and measurable $f$. -/
lemma measurable_lossOp {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hK : IsSymmetricKernel K) (hf : Measurable f) : Measurable (lossOp K f) :=
  hf.mul (measurable_lossRate hK hf)

/-- Borel measurability of `smoluchowskiOp K f` for a symmetric kernel $K$ and measurable $f$. -/
lemma measurable_smoluchowskiOp {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hK : IsSymmetricKernel K) (hf : Measurable f) : Measurable (smoluchowskiOp K f) :=
  (measurable_gainOp hK hf).sub (measurable_lossOp hK hf)

end Operators

/-! ### Section 4: Folded-Gain Reflection Symmetry and Integrability Equivalence -/

section FoldedSymmetry

private def subLeftEquiv (v : ℝ) : ℝ ≃ᵐ ℝ where
  toEquiv := ⟨fun w ↦ v - w, fun w ↦ v - w, sub_sub_cancel v, sub_sub_cancel v⟩
  measurable_toFun := measurable_const.sub measurable_id
  measurable_invFun := measurable_const.sub measurable_id

@[simp] private lemma subLeftEquiv_apply (v w : ℝ) : subLeftEquiv v w = v - w := rfl

private lemma measurePreserving_subLeftEquiv (v : ℝ) :
    MeasurePreserving (subLeftEquiv v) volume volume := Measure.measurePreserving_sub_left volume v

private lemma preimage_subLeftEquiv_Ioo_half (v : ℝ) :
    subLeftEquiv v ⁻¹' Ioo 0 (v / 2) = Ioo (v / 2) v := by
  ext w; simp only [mem_preimage, subLeftEquiv_apply, mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma preimage_subLeftEquiv_Ioo_self (M : ℝ) :
    subLeftEquiv M ⁻¹' Ioo 0 M = Ioo 0 M := by
  ext w; simp only [mem_preimage, subLeftEquiv_apply, mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma Ioo_union_Ico_half (v : ℝ) : Ioo 0 (v / 2) ∪ Ico (v / 2) v = Ioo 0 v := by
  ext w; simp only [mem_union, mem_Ioo, mem_Ico]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · exact (lt_or_ge w (v / 2)).imp (⟨h1, ·⟩) (⟨·, h2⟩)

/-- For any kernel $K$ symmetric on $(0, \infty)^2$, the gain integrand on $(0, v)$ is integrable
if and only if the folded-gain integrand on $(0, v / 2)$ is integrable. -/
theorem integrableOn_gainIntegrand_Ioo_iff_half {K : ℝ → ℝ → ℝ}
    (hK : ∀ ⦃u w : ℝ⦄, 0 < u → 0 < w → K u w = K w u) (f : ℝ → ℝ) (v : ℝ) :
    IntegrableOn (fun w ↦ K (v - w) w * f (v - w) * f w) (Ioo 0 v) ↔
      IntegrableOn (fun w ↦ K (v - w) w * f w * f (v - w)) (Ioo 0 (v / 2)) := by
  rw [show (fun w ↦ K (v - w) w * f (v - w) * f w) =
    fun w ↦ K (v - w) w * f w * f (v - w) by ext w; ring]
  rcases le_or_gt v 0 with hv | hv
  · simp [Ioo_eq_empty_of_le hv, Ioo_eq_empty_of_le (by linarith : v / 2 ≤ 0)]
  let G : ℝ → ℝ := fun w ↦ K (v - w) w * f w * f (v - w)
  have hcomp_eq : EqOn (G ∘ subLeftEquiv v) G (Ioo (v / 2) v) := fun w hw ↦ by
    simp only [G, Function.comp_apply, subLeftEquiv_apply, sub_sub_cancel]
    rw [hK (by linarith [hw.1]) (sub_pos.mpr hw.2)]; ring
  have hupper_iff : IntegrableOn G (Ioo (v / 2) v) ↔ IntegrableOn G (Ioo 0 (v / 2)) := by
    rw [← integrableOn_congr_fun hcomp_eq measurableSet_Ioo, ← preimage_subLeftEquiv_Ioo_half v]
    exact (measurePreserving_subLeftEquiv v).integrableOn_comp_preimage
      (subLeftEquiv v).measurableEmbedding
  rw [← Ioo_union_Ico_half v, integrableOn_union, integrableOn_Ico_iff_integrableOn_Ioo,
    hupper_iff, and_self]

/-- Reflection symmetry of the Smoluchowski gain operator: for any kernel $K$ symmetric on
$(0, \infty)^2$ and any $f : \mathbb{R} \to \mathbb{R}$,
$Q^+(K, f)(v) = Q^+_{\mathrm{fold}}(K, f, f)(v)$. -/
theorem gainOp_eq_foldedGainOp {K : ℝ → ℝ → ℝ}
    (hK : ∀ ⦃u w : ℝ⦄, 0 < u → 0 < w → K u w = K w u) (f : ℝ → ℝ) (v : ℝ) :
    gainOp K f v = foldedGainOp K f f v := by
  rcases le_or_gt v 0 with hv | hv
  · rw [gainOp_eq_zero_of_nonpos K f hv, foldedGainOp_eq_zero_of_nonpos K f f hv]
  let G : ℝ → ℝ := fun w ↦ K (v - w) w * f w * f (v - w)
  have hG_eq : (fun w ↦ K (v - w) w * f (v - w) * f w) = G := by ext w; ring
  by_cases hInt : IntegrableOn G (Ioo 0 (v / 2))
  · have hInt_Ico : IntegrableOn G (Ico (v / 2) v) :=
      ((hG_eq ▸ (integrableOn_gainIntegrand_Ioo_iff_half hK f v).mpr hInt)).mono_set
        (by rw [← Ioo_union_Ico_half v]; exact subset_union_right)
    have hupper : ∫ w in Ioo (v / 2) v, G w = ∫ w in Ioo 0 (v / 2), G w := by
      have hcongr : ∫ w in Ioo (v / 2) v, G w = ∫ w in Ioo (v / 2) v, (G ∘ subLeftEquiv v) w :=
        setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ by
          simp only [G, Function.comp_apply, subLeftEquiv_apply, sub_sub_cancel]
          rw [hK (by linarith [hw.1]) (sub_pos.mpr hw.2)]; ring
      rw [hcongr, ← preimage_subLeftEquiv_Ioo_half v]
      exact (measurePreserving_subLeftEquiv v).setIntegral_preimage_emb
        (subLeftEquiv v).measurableEmbedding G (Ioo 0 (v / 2))
    have hdisj : Disjoint (Ioo 0 (v / 2)) (Ico (v / 2) v) :=
      disjoint_left.mpr fun _ hw1 hw2 ↦ not_lt_of_ge hw2.1 hw1.2
    rw [gainOp_apply, foldedGainOp_apply, hG_eq, ← Ioo_union_Ico_half v,
      setIntegral_union hdisj measurableSet_Ico hInt hInt_Ico,
      integral_Ico_eq_integral_Ioo, hupper]
    ring
  · have hNotFull : ¬ IntegrableOn (fun w ↦ K (v - w) w * f (v - w) * f w) (Ioo 0 v) :=
      mt (integrableOn_gainIntegrand_Ioo_iff_half hK f v).mp hInt
    rw [gainOp_apply, foldedGainOp_apply, integral_undef hNotFull, integral_undef hInt, mul_zero]

end FoldedSymmetry

/-! ### Section 5: Truncated First-Moment / Tail-Flux Identity on $(0, M)$ -/

section TruncatedFlux

private def shearSubLeftEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  MeasurableEquiv.prodComm.trans
    ((MeasurableEquiv.shearSubRight ℝ).trans MeasurableEquiv.prodComm)

@[simp] private lemma shearSubLeftEquiv_apply (p : ℝ × ℝ) :
    shearSubLeftEquiv p = (p.1 - p.2, p.2) := rfl

private lemma measurePreserving_shearSubLeftEquiv :
    MeasurePreserving shearSubLeftEquiv volume volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]; exact measurePreserving_sub_prod volume volume

private lemma measurableSet_gainTriangle (M : ℝ) :
    MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < M} :=
  ((isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))).measurableSet

private lemma measurableSet_gainShearDomain (M : ℝ) :
    MeasurableSet {q : ℝ × ℝ | q.1 ∈ Ioo 0 M ∧ q.2 ∈ Ioo 0 q.1} :=
  (((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_fst))).measurableSet

private lemma measurableSet_tailRegion (M : ℝ) :
    MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo 0 M ∧ M - p.1 ≤ p.2} :=
  (((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).measurableSet).inter
    (isClosed_le (continuous_const.sub continuous_fst) continuous_snd).measurableSet

private lemma preimage_shearSubLeftEquiv_gainTriangle (M : ℝ) :
    shearSubLeftEquiv ⁻¹' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < M} =
      {q : ℝ × ℝ | q.1 ∈ Ioo 0 M ∧ q.2 ∈ Ioo 0 q.1} := by
  ext ⟨v, w⟩; simp only [mem_preimage, shearSubLeftEquiv_apply, mem_ofPred, mem_Ioo]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨h2, by linarith⟩⟩,
    fun ⟨⟨_, hvM⟩, ⟨hw0, hwv⟩⟩ ↦ ⟨by linarith, hw0, by linarith⟩⟩

private lemma tailRegion_subset_strip (M : ℝ) :
    {p : ℝ × ℝ | p.1 ∈ Ioo 0 M ∧ M - p.1 ≤ p.2} ⊆ Ioo 0 M ×ˢ Ioi 0 :=
  fun ⟨w, u⟩ ⟨hw, hu⟩ ↦ ⟨hw, show 0 < u by linarith [hw.2, hu]⟩

private lemma gainTriangle_union_tailRegion (M : ℝ) :
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < M} ∪
        {p : ℝ × ℝ | p.1 ∈ Ioo 0 M ∧ M - p.1 ≤ p.2} = Ioo 0 M ×ˢ Ioi 0 := by
  ext ⟨w, u⟩; simp only [mem_union, mem_ofPred, mem_Ioo, mem_prod, mem_Ioi]
  refine ⟨fun h ↦ ?_, fun ⟨⟨hw0, hwM⟩, hu0⟩ ↦ ?_⟩
  · rcases h with ⟨hw0, hu0, hsum⟩ | ⟨⟨hw0, hwM⟩, hMw⟩
    · exact ⟨⟨hw0, by linarith⟩, hu0⟩
    · exact ⟨⟨hw0, hwM⟩, by linarith⟩
  · exact (lt_or_ge (w + u) M).imp (⟨hw0, hu0, ·⟩) fun hge ↦ ⟨⟨hw0, hwM⟩, by linarith⟩

private lemma indicator_tailRegion_slice {F : ℝ × ℝ → ℝ} {M w : ℝ} (hw : w ∈ Ioo 0 M) :
    (fun u ↦ {p : ℝ × ℝ | p.1 ∈ Ioo 0 M ∧ M - p.1 ≤ p.2}.indicator F (w, u)) =
      (Ici (M - w)).indicator (fun u ↦ F (w, u)) := by
  let R : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo 0 M ∧ M - p.1 ≤ p.2}
  ext u; by_cases hu : u ∈ Ici (M - w)
  · have hmem : (w, u) ∈ R := ⟨hw, hu⟩
    rw [indicator_of_mem hmem, indicator_of_mem hu]
  · have hnmem : (w, u) ∉ R := fun h ↦ hu h.2
    rw [indicator_of_notMem hnmem, indicator_of_notMem hu]

private lemma integrableOn_iterated_tailRegion {F : ℝ × ℝ → ℝ} {M : ℝ}
    (hF : IntegrableOn F {p : ℝ × ℝ | p.1 ∈ Ioo 0 M ∧ M - p.1 ≤ p.2}) :
    IntegrableOn (fun w ↦ ∫ u in Ici (M - w), F (w, u)) (Ioo 0 M) := by
  have hInd : Integrable ({p : ℝ × ℝ | p.1 ∈ Ioo 0 M ∧ M - p.1 ≤ p.2}.indicator F)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ, integrable_indicator_iff (measurableSet_tailRegion M)]
    exact hF
  refine IntegrableOn.congr_fun hInd.integral_prod_left.integrableOn (fun w hw ↦ ?_)
    measurableSet_Ioo
  simp only [indicator_tailRegion_slice hw, integral_indicator measurableSet_Ici]

private lemma setIntegral_tailRegion_eq_iterated {F : ℝ × ℝ → ℝ} {M : ℝ}
    (hF : IntegrableOn F {p : ℝ × ℝ | p.1 ∈ Ioo 0 M ∧ M - p.1 ≤ p.2}) :
    ∫ p in {p : ℝ × ℝ | p.1 ∈ Ioo 0 M ∧ M - p.1 ≤ p.2}, F p =
      ∫ w in Ioo 0 M, ∫ u in Ici (M - w), F (w, u) := by
  let R : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo 0 M ∧ M - p.1 ≤ p.2}
  have hInd : Integrable (R.indicator F) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ, integrable_indicator_iff (measurableSet_tailRegion M)]
    exact hF
  calc ∫ p in R, F p
      = ∫ p, R.indicator F p ∂(volume.prod volume) := by
        rw [← Measure.volume_eq_prod ℝ ℝ, integral_indicator (measurableSet_tailRegion M)]
    _ = ∫ w, ∫ u, R.indicator F (w, u) := integral_prod _ hInd
    _ = ∫ w in Ioo 0 M, ∫ u in Ici (M - w), F (w, u) := by
        rw [← integral_indicator measurableSet_Ioo]; congr 1 with w
        by_cases hw : w ∈ Ioo 0 M
        · simp only [R, indicator_of_mem hw, indicator_tailRegion_slice hw,
            integral_indicator measurableSet_Ici]
        · rw [indicator_of_notMem hw]
          have hzero : (fun u ↦ R.indicator F (w, u)) = fun _ ↦ 0 :=
            funext fun u ↦ indicator_of_notMem (fun h : (w, u) ∈ R ↦ hw h.1) F
          simp [hzero]

private lemma integrableOn_and_setIntegral_mul_gainOp_Ioo {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hK : IsSymmetricKernel K)
    (hInt : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * K p.1 p.2 * f p.1 * f p.2) (Ioo 0 M ×ˢ Ioi 0)) :
    IntegrableOn (fun v ↦ v * gainOp K f v) (Ioo 0 M) ∧
      ∫ v in Ioo 0 M, v * gainOp K f v =
        ∫ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < M},
          p.1 * K p.1 p.2 * f p.1 * f p.2 := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦ p.1 * K p.1 p.2 * f p.1 * f p.2
  let T : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < M}
  let S : Set (ℝ × ℝ) := {q | q.1 ∈ Ioo 0 M ∧ q.2 ∈ Ioo 0 q.1}
  have hΦ_T : IntegrableOn Φ T := hInt.mono_set fun ⟨u, w⟩ ⟨hu, hw, huw⟩ ↦ ⟨⟨hu, by linarith⟩, hw⟩
  have hswap_mp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]; exact Measure.measurePreserving_swap
  have hswap_T : Prod.swap ⁻¹' T = T := by
    ext ⟨u, w⟩; simp only [T, mem_preimage, Prod.swap_prod_mk, mem_ofPred, add_comm u w]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩
  have hΦswap_T : IntegrableOn (Φ ∘ Prod.swap) T := by
    rw [← hswap_T]
    exact (hswap_mp.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding).mpr
      hΦ_T
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ (p.1 + p.2) * K p.1 p.2 * f p.1 * f p.2
  have hΨ_eq : EqOn Ψ (fun p ↦ Φ p + (Φ ∘ Prod.swap) p) T := fun ⟨u, w⟩ ⟨hu, hw, _⟩ ↦ by
    dsimp [Ψ, Φ]; rw [hK.symm hw hu]; ring
  have hΨ_T : IntegrableOn Ψ T :=
    (hΦ_T.add hΦswap_T).congr_fun hΨ_eq.symm (measurableSet_gainTriangle M)
  have hΨ_int : ∫ p in T, Ψ p = 2 * ∫ p in T, Φ p := by
    rw [setIntegral_congr_fun (measurableSet_gainTriangle M) hΨ_eq, integral_add hΦ_T hΦswap_T]
    have hswap_int : ∫ p in T, (Φ ∘ Prod.swap) p = ∫ p in T, Φ p := by
      conv_lhs => rw [← hswap_T]
      exact hswap_mp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding Φ T
    linarith
  let G : ℝ × ℝ → ℝ := fun q ↦ q.1 * K (q.1 - q.2) q.2 * f (q.1 - q.2) * f q.2
  have hG_comp : G = Ψ ∘ shearSubLeftEquiv := by ext ⟨v, w⟩; simp [G, Ψ]
  have hG_S : IntegrableOn G S := by
    dsimp only [S]; rw [hG_comp, ← preimage_shearSubLeftEquiv_gainTriangle M]
    exact (measurePreserving_shearSubLeftEquiv.integrableOn_comp_preimage
      shearSubLeftEquiv.measurableEmbedding).mpr hΨ_T
  have hG_int : ∫ q in S, G q = ∫ p in T, Ψ p := by
    dsimp only [S]; rw [hG_comp, ← preimage_shearSubLeftEquiv_gainTriangle M]
    exact measurePreserving_shearSubLeftEquiv.setIntegral_preimage_emb
      shearSubLeftEquiv.measurableEmbedding Ψ T
  let H : ℝ × ℝ → ℝ := S.indicator G
  have hH_int : Integrable H (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ, integrable_indicator_iff (measurableSet_gainShearDomain M)]
    exact hG_S
  have hslice : ∀ v ∈ Ioo 0 M, (1 / 2) * (∫ w, H (v, w)) = v * gainOp K f v := fun v hv ↦ by
    have h1 : (fun w ↦ H (v, w)) = (Ioo 0 v).indicator (fun w ↦ G (v, w)) := by
      ext w; by_cases hw : w ∈ Ioo 0 v
      · have hmem : (v, w) ∈ S := ⟨hv, hw⟩
        rw [indicator_of_mem hw]; exact indicator_of_mem hmem G
      · have hnmem : (v, w) ∉ S := fun h ↦ hw h.2
        rw [indicator_of_notMem hw]; exact indicator_of_notMem hnmem G
    have h2 : ∫ w in Ioo 0 v, G (v, w) = v * ∫ w in Ioo 0 v, K (v - w) w * f (v - w) * f w := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ by dsimp [G]; ring
    rw [h1, integral_indicator measurableSet_Ioo, h2, gainOp_apply]; ring
  refine ⟨IntegrableOn.congr_fun (hH_int.integral_prod_left.const_mul (1 / 2)).integrableOn
    hslice measurableSet_Ioo, ?_⟩
  have hFubini : ∫ v in Ioo 0 M, v * gainOp K f v = (1 / 2) * ∫ q in S, G q := by
    rw [← setIntegral_congr_fun measurableSet_Ioo hslice, integral_const_mul]; congr 1
    calc ∫ v in Ioo 0 M, ∫ w, H (v, w)
        = ∫ v, ∫ w, H (v, w) := by
          rw [← integral_indicator measurableSet_Ioo]; congr 1 with v
          by_cases hv : v ∈ Ioo 0 M
          · rw [indicator_of_mem hv]
          · rw [indicator_of_notMem hv]
            have hzero : (fun w ↦ H (v, w)) = fun _ ↦ 0 :=
              funext fun w ↦ indicator_of_notMem (fun h : (v, w) ∈ S ↦ hv h.1) G
            simp [hzero]
      _ = ∫ q, H q ∂(volume.prod volume) := (integral_prod H hH_int).symm
      _ = ∫ q in S, G q := by
          rw [← Measure.volume_eq_prod ℝ ℝ, integral_indicator (measurableSet_gainShearDomain M)]
  rw [hFubini, hG_int, hΨ_int]; ring

/-- For a symmetric kernel $K$ and $(w, u) \mapsto w K(w, u) f(w) f(u)$ integrable on
$(0, M) \times (0, \infty)$, $v \mapsto v Q^+(K, f)(v)$ is integrable on $(0, M)$. -/
theorem integrableOn_mul_gainOp_Ioo {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hK : IsSymmetricKernel K)
    (hInt : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * K p.1 p.2 * f p.1 * f p.2) (Ioo 0 M ×ˢ Ioi 0)) :
    IntegrableOn (fun v ↦ v * gainOp K f v) (Ioo 0 M) :=
  (integrableOn_and_setIntegral_mul_gainOp_Ioo hK hInt).1

/-- For $(w, u) \mapsto w K(w, u) f(w) f(u)$ integrable on $(0, M) \times (0, \infty)$,
$v \mapsto v Q^-(K, f)(v)$ is integrable on $(0, M)$. -/
theorem integrableOn_mul_lossOp_Ioo {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hInt : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * K p.1 p.2 * f p.1 * f p.2) (Ioo 0 M ×ˢ Ioi 0)) :
    IntegrableOn (fun v ↦ v * lossOp K f v) (Ioo 0 M) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ p.1 * K p.1 p.2 * f p.1 * f p.2)
      ((volume.restrict (Ioo 0 M)).prod (volume.restrict (Ioi 0))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
  refine IntegrableOn.congr_fun hprod.integral_prod_left (fun v _ ↦ ?_) measurableSet_Ioo
  rw [lossOp_apply, lossRate_apply, ← mul_assoc, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only; ring

/-- For a symmetric kernel $K$ and $(w, u) \mapsto w K(w, u) f(w) f(u)$ integrable on
$(0, M) \times (0, \infty)$, $v \mapsto v Q(K, f)(v)$ is integrable on $(0, M)$. -/
theorem integrableOn_mul_smoluchowskiOp_Ioo {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hK : IsSymmetricKernel K)
    (hInt : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * K p.1 p.2 * f p.1 * f p.2) (Ioo 0 M ×ˢ Ioi 0)) :
    IntegrableOn (fun v ↦ v * smoluchowskiOp K f v) (Ioo 0 M) := by
  rw [show (fun v ↦ v * smoluchowskiOp K f v) =
    fun v ↦ v * gainOp K f v - v * lossOp K f v by ext v; simp [smoluchowskiOp_apply, mul_sub]]
  exact (integrableOn_mul_gainOp_Ioo hK hInt).sub (integrableOn_mul_lossOp_Ioo hInt)

/-- Truncated first-moment / tail-flux identity for the continuous Smoluchowski coagulation
operator:
$\int_0^M v Q(K, f)(v) \, dv = -\int_0^M \int_{M - w}^\infty w K(w, u) f(w) f(u) \, du \, dw$. -/
theorem setIntegral_mul_smoluchowskiOp_Ioo {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hK : IsSymmetricKernel K)
    (hInt : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * K p.1 p.2 * f p.1 * f p.2) (Ioo 0 M ×ˢ Ioi 0)) :
    ∫ v in Ioo 0 M, v * smoluchowskiOp K f v =
      -∫ w in Ioo 0 M, ∫ u in Ici (M - w), w * K w u * f w * f u := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦ p.1 * K p.1 p.2 * f p.1 * f p.2
  let T : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < M}
  let R : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo 0 M ∧ M - p.1 ≤ p.2}
  obtain ⟨hGainInt, hGainEq⟩ := integrableOn_and_setIntegral_mul_gainOp_Ioo hK hInt
  have hLossEq : ∫ v in Ioo 0 M, v * lossOp K f v = ∫ p in Ioo 0 M ×ˢ Ioi 0, Φ p := by
    have hprod : IntegrableOn Φ (Ioo 0 M ×ˢ Ioi 0) (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod ℝ ℝ]
    rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod Φ hprod]
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
    rw [lossOp_apply, lossRate_apply, ← mul_assoc, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp [Φ]; ring
  have hTR_union : T ∪ R = Ioo 0 M ×ˢ Ioi 0 := gainTriangle_union_tailRegion M
  have hTR_disj : Disjoint T R :=
    disjoint_left.mpr fun ⟨_, _⟩ hwT hwR ↦ by linarith [hwT.2.2, hwR.2]
  have hΦ_T : IntegrableOn Φ T := hInt.mono_set (by rw [← hTR_union]; exact subset_union_left)
  have hΦ_R : IntegrableOn Φ R := hInt.mono_set (by rw [← hTR_union]; exact subset_union_right)
  have hSplit : ∫ p in Ioo 0 M ×ˢ Ioi 0, Φ p = (∫ p in T, Φ p) + ∫ p in R, Φ p := by
    rw [← hTR_union, setIntegral_union hTR_disj (measurableSet_tailRegion M) hΦ_T hΦ_R]
  rw [show (fun v ↦ v * smoluchowskiOp K f v) =
      fun v ↦ v * gainOp K f v - v * lossOp K f v by ext v; simp [smoluchowskiOp_apply, mul_sub],
    integral_sub hGainInt (integrableOn_mul_lossOp_Ioo hInt), hGainEq, hLossEq, hSplit,
    setIntegral_tailRegion_eq_iterated hΦ_R]
  ring

end TruncatedFlux

/-! ### Section 6: Quantitative Tail-Envelope Bound and Vanishing Tail Flux -/

section TailFluxDecay

/-- Kernel-independent tail-flux envelope integral
$\mathcal{E}_{\gamma, q}(M) = \int_0^M \int_{M - w}^\infty w (1 + w^\gamma + u^\gamma)
  (1 + w)^{-q} (1 + u)^{-q} \, du \, dw$. -/
noncomputable def tailEnvelopeIntegral (γ q M : ℝ) : ℝ :=
  ∫ w in Ioo 0 M, ∫ u in Ici (M - w),
    w * (1 + w ^ γ + u ^ γ) * (1 + w) ^ (-q) * (1 + u) ^ (-q)

/-- Definitional unfolding of `tailEnvelopeIntegral`. -/
lemma tailEnvelopeIntegral_def (γ q : ℝ) :
    tailEnvelopeIntegral γ q = fun M ↦ ∫ w in Ioo 0 M, ∫ u in Ici (M - w),
      w * (1 + w ^ γ + u ^ γ) * (1 + w) ^ (-q) * (1 + u) ^ (-q) := rfl

@[simp, grind =]
lemma tailEnvelopeIntegral_apply (γ q M : ℝ) :
    tailEnvelopeIntegral γ q M = ∫ w in Ioo 0 M, ∫ u in Ici (M - w),
      w * (1 + w ^ γ + u ^ γ) * (1 + w) ^ (-q) * (1 + u) ^ (-q) := rfl

/-- `tailEnvelopeIntegral γ q M ≥ 0` for all $\gamma, q, M \in \mathbb{R}$. -/
lemma tailEnvelopeIntegral_nonneg (γ q M : ℝ) : 0 ≤ tailEnvelopeIntegral γ q M := by
  rw [tailEnvelopeIntegral_apply]
  refine setIntegral_nonneg measurableSet_Ioo fun w hw ↦
    setIntegral_nonneg measurableSet_Ici fun u (hu : M - w ≤ u) ↦ ?_
  have hw0 : 0 < w := hw.1
  have hu0 : 0 < u := by linarith [hw.2, hu]
  positivity

private def addOneEquiv : ℝ ≃ᵐ ℝ where
  toEquiv := Equiv.addLeft 1
  measurable_toFun := measurable_const.add measurable_id
  measurable_invFun := measurable_const.add measurable_id

@[simp] private lemma addOneEquiv_apply (x : ℝ) : addOneEquiv x = 1 + x := rfl

private lemma integrableOn_one_add_rpow_Ioi {r c : ℝ} (hr : r < -1) (hc : -1 < c) :
    IntegrableOn (fun x : ℝ ↦ (1 + x) ^ r) (Ioi c) := by
  simpa [add_comm] using integrableOn_add_rpow_Ioi_of_lt (m := 1) hr hc

private lemma integrableOn_one_add_rpow_Ici {r c : ℝ} (hr : r < -1) (hc : -1 < c) :
    IntegrableOn (fun x : ℝ ↦ (1 + x) ^ r) (Ici c) :=
  Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_one_add_rpow_Ioi hr hc)

private lemma setIntegral_one_add_rpow_Ici {r c : ℝ} (hr : r < -1) (hc : -1 < c) :
    ∫ x : ℝ in Ici c, (1 + x) ^ r = (1 + c) ^ (r + 1) / (-r - 1) := by
  have he : MeasurePreserving addOneEquiv volume volume := measurePreserving_add_left volume 1
  have hpre : addOneEquiv ⁻¹' Ioi (1 + c) = Ioi c := by ext x; simp [mem_Ioi]
  rw [integral_Ici_eq_integral_Ioi, show (∫ x : ℝ in Ioi c, (1 + x) ^ r) =
      ∫ y : ℝ in Ioi (1 + c), y ^ r by
    rw [← hpre]; exact he.setIntegral_preimage_emb addOneEquiv.measurableEmbedding
      (fun y : ℝ ↦ y ^ r) (Ioi (1 + c)),
    integral_Ioi_rpow_of_lt hr (by linarith : 0 < 1 + c)]
  field_simp [show r + 1 ≠ 0 by linarith, show -r - 1 ≠ 0 by linarith]; ring

private lemma envelope_pointwise_le {γ q w u : ℝ} (hγ : 0 ≤ γ) (hw : 0 < w) (hu : 0 < u) :
    w * (1 + w ^ γ + u ^ γ) * (1 + w) ^ (-q) * (1 + u) ^ (-q) ≤
      2 * (1 + w) ^ (1 + γ - q) * (1 + u) ^ (-q) + (1 + w) ^ (1 - q) * (1 + u) ^ (γ - q) := by
  have hw1 : 0 < 1 + w := by linarith
  have hu1 : 0 < 1 + u := by linarith
  have hw_le : w ≤ (1 + w) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
  have h1_wγ : 1 + w ^ γ ≤ 2 * (1 + w) ^ γ := by
    linarith [Real.one_le_rpow (by linarith : 1 ≤ 1 + w) hγ,
      Real.rpow_le_rpow hw.le (by linarith : w ≤ 1 + w) hγ]
  have huγ : u ^ γ ≤ (1 + u) ^ γ := Real.rpow_le_rpow hu.le (by linarith : u ≤ 1 + u) hγ
  have hA : w * (1 + w ^ γ) * (1 + w) ^ (-q) ≤ 2 * (1 + w) ^ (1 + γ - q) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hw_le h1_wγ (by positivity) (by positivity))
      (by positivity)).trans_eq ?_
    rw [show (1 + w) ^ (1 : ℝ) * (2 * (1 + w) ^ γ) * (1 + w) ^ (-q) =
      2 * ((1 + w) ^ (1 : ℝ) * (1 + w) ^ γ * (1 + w) ^ (-q)) by ring,
      ← Real.rpow_add hw1, ← Real.rpow_add hw1, sub_eq_add_neg]
  have hB1 : w * (1 + w) ^ (-q) ≤ (1 + w) ^ (1 - q) :=
    (mul_le_mul_of_nonneg_right hw_le (by positivity)).trans_eq
      (by rw [← Real.rpow_add hw1, sub_eq_add_neg])
  have hB2 : u ^ γ * (1 + u) ^ (-q) ≤ (1 + u) ^ (γ - q) :=
    (mul_le_mul_of_nonneg_right huγ (by positivity)).trans_eq
      (by rw [← Real.rpow_add hu1, sub_eq_add_neg])
  rw [show w * (1 + w ^ γ + u ^ γ) * (1 + w) ^ (-q) * (1 + u) ^ (-q) =
    (w * (1 + w ^ γ) * (1 + w) ^ (-q)) * (1 + u) ^ (-q) +
      (w * (1 + w) ^ (-q)) * (u ^ γ * (1 + u) ^ (-q)) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right hA (by positivity))
    (mul_le_mul hB1 hB2 (by positivity) (by positivity))

private lemma integrableOn_one_add_rpow_Ioo {r M : ℝ} (hr : r ≤ 0) :
    IntegrableOn (fun w : ℝ ↦ (1 + w) ^ r) (Ioo 0 M) := by
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
    ((measurable_const.add measurable_id).pow_const r).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  have hw1 : 0 < 1 + w := by linarith [hw.1]
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hw.1]) hr

/-- For $\gamma \ge 0$ and $q > 1 + \gamma$, the envelope integrand is integrable on the
semi-infinite strip $(0, M) \times (0, \infty)$. -/
theorem integrableOn_tailEnvelope_strip {γ q : ℝ} (hγ : 0 ≤ γ) (hqγ : 1 + γ < q) (M : ℝ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 * (1 + p.1 ^ γ + p.2 ^ γ) * (1 + p.1) ^ (-q) * (1 + p.2) ^ (-q))
      (Ioo 0 M ×ˢ Ioi 0) := by
  have hwA := (integrableOn_one_add_rpow_Ioo (M := M) (by linarith : 1 + γ - q ≤ 0)).const_mul 2
  have hwB := integrableOn_one_add_rpow_Ioo (M := M) (by linarith : 1 - q ≤ 0)
  have huA := integrableOn_one_add_rpow_Ioi (c := 0) (by linarith : -q < -1) (by norm_num)
  have huB := integrableOn_one_add_rpow_Ioi (c := 0) (by linarith : γ - q < -1) (by norm_num)
  have hMaj : IntegrableOn
      (fun p : ℝ × ℝ ↦ 2 * (1 + p.1) ^ (1 + γ - q) * (1 + p.2) ^ (-q) +
        (1 + p.1) ^ (1 - q) * (1 + p.2) ^ (γ - q)) (Ioo 0 M ×ˢ Ioi 0) := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact (hwA.mul_prod huA).add (hwB.mul_prod huB)
  have hMeas : Measurable (fun p : ℝ × ℝ ↦
      p.1 * (1 + p.1 ^ γ + p.2 ^ γ) * (1 + p.1) ^ (-q) * (1 + p.2) ^ (-q)) :=
    (((measurable_fst.mul ((measurable_const.add (measurable_fst.pow_const γ)).add
      (measurable_snd.pow_const γ))).mul ((measurable_const.add measurable_fst).pow_const (-q))).mul
      ((measurable_const.add measurable_snd).pow_const (-q)))
  refine hMaj.mono' hMeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with ⟨w, u⟩ ⟨hw, hu⟩
  have hw0 : 0 < w := hw.1
  have hu0 : 0 < u := hu
  rw [Real.norm_of_nonneg (by positivity)]; exact envelope_pointwise_le hγ hw0 hu0

/-- For $\gamma \ge 0$ and $q > 1 + \gamma$, the tail-envelope integrand is jointly integrable on
$\{(w, u) : w \in (0, M), \, M - w \le u\}$. -/
theorem integrableOn_tailEnvelope_region {γ q : ℝ} (hγ : 0 ≤ γ) (hqγ : 1 + γ < q) (M : ℝ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 * (1 + p.1 ^ γ + p.2 ^ γ) * (1 + p.1) ^ (-q) * (1 + p.2) ^ (-q))
      {p : ℝ × ℝ | p.1 ∈ Ioo 0 M ∧ M - p.1 ≤ p.2} :=
  (integrableOn_tailEnvelope_strip hγ hqγ M).mono_set (tailRegion_subset_strip M)

private lemma integrableOn_convEnvelope {γ q M : ℝ} (hq2 : 2 < q) (hqγ : 1 + γ < q) :
    IntegrableOn (fun w ↦ (1 + w) ^ (1 + γ - q) * (1 + (M - w)) ^ (1 - q)) (Ioo 0 M) := by
  have hm : Measurable (fun w : ℝ ↦ (1 + w) ^ (1 + γ - q) * (1 + (M - w)) ^ (1 - q)) :=
    ((measurable_const.add measurable_id).pow_const _).mul
      ((measurable_const.add (measurable_const.sub measurable_id)).pow_const _)
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hw.1]) _)
    (Real.rpow_nonneg (by linarith [hw.2]) _))]
  exact (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hw.1]) (by linarith))
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hw.2]) (by linarith))
    (Real.rpow_nonneg (by linarith [hw.2]) _) zero_le_one).trans_eq (mul_one 1)

private lemma convEnvelope_integral_le {γ q M : ℝ}
    (hq2 : 2 < q) (hqγ : 1 + γ < q) (hM : 0 < M) :
    (∫ w in Ioo 0 M, (1 + w) ^ (1 + γ - q) * (1 + (M - w)) ^ (1 - q)) ≤
      (1 + M / 2) ^ (2 - q) + (1 / (q - 2)) * (1 + M / 2) ^ (1 + γ - q) := by
  let fA : ℝ → ℝ := fun w ↦ (1 + w) ^ (1 + γ - q) * (1 + (M - w)) ^ (1 - q)
  have hfA_int : IntegrableOn fA (Ioo 0 M) := integrableOn_convEnvelope hq2 hqγ
  have hInt1 : IntegrableOn fA (Ioo 0 (M / 2)) :=
    hfA_int.mono_set (by rw [← Ioo_union_Ico_half M]; exact subset_union_left)
  have hInt2 : IntegrableOn fA (Ico (M / 2) M) :=
    hfA_int.mono_set (by rw [← Ioo_union_Ico_half M]; exact subset_union_right)
  have hdisj : Disjoint (Ioo 0 (M / 2)) (Ico (M / 2) M) :=
    disjoint_left.mpr fun _ hw1 hw2 ↦ not_lt_of_ge hw2.1 hw1.2
  rw [← Ioo_union_Ico_half M, setIntegral_union hdisj measurableSet_Ico hInt1 hInt2,
    integral_Ico_eq_integral_Ioo]
  have hLeft : ∫ w in Ioo 0 (M / 2), fA w ≤ (1 + M / 2) ^ (2 - q) := by
    have hbound : ∀ w ∈ Ioo 0 (M / 2), fA w ≤ (1 + M / 2) ^ (1 - q) := fun w hw ↦
      (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hw.1]) (by linarith))
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hw.2]) (by linarith))
        (Real.rpow_nonneg (by linarith [hw.2]) _) zero_le_one).trans_eq (one_mul _)
    calc ∫ w in Ioo 0 (M / 2), fA w
        ≤ ∫ _w in Ioo 0 (M / 2), (1 + M / 2) ^ (1 - q) :=
          setIntegral_mono_on hInt1 (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo hbound
      _ = (M / 2) * (1 + M / 2) ^ (1 - q) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero,
            max_eq_left (by linarith)]
      _ ≤ (1 + M / 2) ^ (1 : ℝ) * (1 + M / 2) ^ (1 - q) :=
          mul_le_mul_of_nonneg_right (by rw [Real.rpow_one]; linarith)
            (Real.rpow_nonneg (by linarith) _)
      _ = (1 + M / 2) ^ (2 - q) := by
          rw [← Real.rpow_add (by linarith : 0 < 1 + M / 2)]; congr 1; ring
  have hRight : ∫ w in Ioo (M / 2) M, fA w ≤ (1 / (q - 2)) * (1 + M / 2) ^ (1 + γ - q) := by
    let gZ : ℝ → ℝ := fun z ↦ (1 + z) ^ (1 - q)
    let gR : ℝ → ℝ := gZ ∘ subLeftEquiv M
    have hz_half : IntegrableOn gZ (Ioo 0 (M / 2)) :=
      (integrableOn_one_add_rpow_Ioi (by linarith) (by norm_num)).mono_set Ioo_subset_Ioi_self
    have hgR_int : IntegrableOn gR (Ioo (M / 2) M) := by
      rw [← preimage_subLeftEquiv_Ioo_half M]
      exact ((measurePreserving_subLeftEquiv M).integrableOn_comp_preimage
        (subLeftEquiv M).measurableEmbedding).mpr hz_half
    have hbound : ∀ w ∈ Ioo (M / 2) M, fA w ≤ (1 + M / 2) ^ (1 + γ - q) * gR w := fun w hw ↦ by
      simp only [fA, gR, gZ, Function.comp_apply, subLeftEquiv_apply]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hw.1]) (by linarith))
        (Real.rpow_nonneg (by linarith [hw.2]) _)
    have hgR_le : ∫ w in Ioo (M / 2) M, gR w ≤ 1 / (q - 2) := by
      have hshift : ∫ w in Ioo (M / 2) M, gR w = ∫ z in Ioo 0 (M / 2), gZ z := by
        rw [← preimage_subLeftEquiv_Ioo_half M]
        exact (measurePreserving_subLeftEquiv M).setIntegral_preimage_emb
          (subLeftEquiv M).measurableEmbedding gZ (Ioo 0 (M / 2))
      have hnn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] gZ := by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with z (hz : 0 ≤ z)
        exact Real.rpow_nonneg (by linarith) _
      rw [hshift]
      calc ∫ z in Ioo 0 (M / 2), gZ z
          ≤ ∫ z in Ici (0 : ℝ), gZ z :=
            setIntegral_mono_set (integrableOn_one_add_rpow_Ici (by linarith) (by norm_num)) hnn
              (Eventually.of_forall fun _ hz ↦ le_of_lt hz.1)
        _ = 1 / (q - 2) := by
            dsimp [gZ]; rw [setIntegral_one_add_rpow_Ici (by linarith) (by norm_num)]
            simp only [add_zero, Real.one_rpow]; congr 1; ring
    calc ∫ w in Ioo (M / 2) M, fA w
        ≤ ∫ w in Ioo (M / 2) M, (1 + M / 2) ^ (1 + γ - q) * gR w :=
          setIntegral_mono_on (hInt2.mono_set Ioo_subset_Ico_self) (hgR_int.const_mul _)
            measurableSet_Ioo hbound
      _ = (1 + M / 2) ^ (1 + γ - q) * ∫ w in Ioo (M / 2) M, gR w := integral_const_mul _ _
      _ ≤ (1 + M / 2) ^ (1 + γ - q) * (1 / (q - 2)) :=
          mul_le_mul_of_nonneg_left hgR_le (Real.rpow_nonneg (by linarith) _)
      _ = (1 / (q - 2)) * (1 + M / 2) ^ (1 + γ - q) := mul_comm _ _
  exact add_le_add hLeft hRight

/-- Explicit algebraic upper bound on `tailEnvelopeIntegral γ q M` for $\gamma \ge 0$,
$q > \max(2, 1 + \gamma)$, and $M > 0$. -/
theorem tailEnvelopeIntegral_le {γ q M : ℝ}
    (hγ : 0 ≤ γ) (hq : max 2 (1 + γ) < q) (hM : 0 < M) :
    tailEnvelopeIntegral γ q M ≤
      (2 / (q - 1) + 1 / (q - 1 - γ)) *
        ((1 + M / 2) ^ (2 - q) + (1 / (q - 2)) * (1 + M / 2) ^ (1 + γ - q)) := by
  have hq2 : 2 < q := (le_max_left 2 (1 + γ)).trans_lt hq
  have hqγ : 1 + γ < q := (le_max_right 2 (1 + γ)).trans_lt hq
  let E : ℝ × ℝ → ℝ :=
    fun p ↦ p.1 * (1 + p.1 ^ γ + p.2 ^ γ) * (1 + p.1) ^ (-q) * (1 + p.2) ^ (-q)
  let fA : ℝ → ℝ := fun w ↦ (1 + w) ^ (1 + γ - q) * (1 + (M - w)) ^ (1 - q)
  let fB : ℝ → ℝ := fun w ↦ (1 + w) ^ (1 - q) * (1 + (M - w)) ^ (1 + γ - q)
  have hfA_int : IntegrableOn fA (Ioo 0 M) := integrableOn_convEnvelope hq2 hqγ
  have hfB_eq : EqOn fB (fA ∘ subLeftEquiv M) (Ioo 0 M) := fun w _ ↦ by
    simp only [fA, fB, Function.comp_apply, subLeftEquiv_apply, sub_sub_cancel, mul_comm]
  have hfB_int : IntegrableOn fB (Ioo 0 M) := by
    refine IntegrableOn.congr_fun ?_ hfB_eq.symm measurableSet_Ioo
    rw [← preimage_subLeftEquiv_Ioo_self M]
    exact ((measurePreserving_subLeftEquiv M).integrableOn_comp_preimage
      (subLeftEquiv M).measurableEmbedding).mpr hfA_int
  have hfB_integral : ∫ w in Ioo 0 M, fB w = ∫ w in Ioo 0 M, fA w := by
    rw [setIntegral_congr_fun measurableSet_Ioo hfB_eq]
    conv_lhs => rw [← preimage_subLeftEquiv_Ioo_self M]
    exact (measurePreserving_subLeftEquiv M).setIntegral_preimage_emb
      (subLeftEquiv M).measurableEmbedding fA (Ioo 0 M)
  have hInner_int : IntegrableOn (fun w ↦ ∫ u in Ici (M - w), E (w, u)) (Ioo 0 M) :=
    integrableOn_iterated_tailRegion (integrableOn_tailEnvelope_region hγ hqγ M)
  have hInner_le : ∀ w ∈ Ioo 0 M,
      (∫ u in Ici (M - w), E (w, u)) ≤ (2 / (q - 1)) * fA w + (1 / (q - 1 - γ)) * fB w := by
    intro w hw
    have hMw : -1 < M - w := by linarith [hw.2]
    have hu1 := integrableOn_one_add_rpow_Ici (c := M - w) (by linarith : -q < -1) hMw
    have hu2 := integrableOn_one_add_rpow_Ici (c := M - w) (by linarith : γ - q < -1) hMw
    let gMaj : ℝ → ℝ := fun u ↦
      2 * (1 + w) ^ (1 + γ - q) * (1 + u) ^ (-q) + (1 + w) ^ (1 - q) * (1 + u) ^ (γ - q)
    have hgMaj_int : IntegrableOn gMaj (Ici (M - w)) := (hu1.const_mul _).add (hu2.const_mul _)
    have hE_slice : IntegrableOn (fun u ↦ E (w, u)) (Ici (M - w)) := by
      have hmeas : Measurable (fun u : ℝ ↦ E (w, u)) := by
        dsimp [E]
        exact (((measurable_const.mul ((measurable_const.add measurable_const).add
          (measurable_id.pow_const γ))).mul measurable_const).mul
          ((measurable_const.add measurable_id).pow_const (-q)))
      refine hgMaj_int.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with u (hu : M - w ≤ u)
      have hw0 : 0 < w := hw.1
      have hu0 : 0 < u := by linarith [hw.2, hu]
      rw [Real.norm_of_nonneg (show 0 ≤ E (w, u) by dsimp [E]; positivity)]
      exact envelope_pointwise_le hγ hw0 hu0
    calc ∫ u in Ici (M - w), E (w, u)
        ≤ ∫ u in Ici (M - w), gMaj u :=
          setIntegral_mono_on hE_slice hgMaj_int measurableSet_Ici fun u (hu : M - w ≤ u) ↦
            envelope_pointwise_le hγ hw.1 (by linarith [hw.2, hu])
      _ = 2 * (1 + w) ^ (1 + γ - q) * (∫ u in Ici (M - w), (1 + u) ^ (-q)) +
            (1 + w) ^ (1 - q) * (∫ u in Ici (M - w), (1 + u) ^ (γ - q)) := by
          dsimp [gMaj]; rw [integral_add (hu1.const_mul _) (hu2.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = (2 / (q - 1)) * fA w + (1 / (q - 1 - γ)) * fB w := by
          rw [setIntegral_one_add_rpow_Ici (by linarith) hMw,
            setIntegral_one_add_rpow_Ici (by linarith) hMw]
          dsimp [fA, fB]
          rw [show - -q - 1 = q - 1 by ring, show -q + 1 = 1 - q by ring,
            show -(γ - q) - 1 = q - 1 - γ by ring, show γ - q + 1 = 1 + γ - q by ring]
          ring
  rw [tailEnvelopeIntegral_apply]
  calc (∫ w in Ioo 0 M, ∫ u in Ici (M - w), E (w, u))
      ≤ ∫ w in Ioo 0 M, ((2 / (q - 1)) * fA w + (1 / (q - 1 - γ)) * fB w) :=
        setIntegral_mono_on hInner_int ((hfA_int.const_mul _).add (hfB_int.const_mul _))
          measurableSet_Ioo hInner_le
    _ = (2 / (q - 1) + 1 / (q - 1 - γ)) * ∫ w in Ioo 0 M, fA w := by
        rw [integral_add (hfA_int.const_mul _) (hfB_int.const_mul _),
          integral_const_mul, integral_const_mul, hfB_integral]; ring
    _ ≤ (2 / (q - 1) + 1 / (q - 1 - γ)) *
          ((1 + M / 2) ^ (2 - q) + (1 / (q - 2)) * (1 + M / 2) ^ (1 + γ - q)) :=
        mul_le_mul_of_nonneg_left (convEnvelope_integral_le hq2 hqγ hM)
          (add_nonneg (div_nonneg zero_le_two (by linarith)) (div_nonneg zero_le_one (by linarith)))

/-- When $\gamma \ge 0$ and $q > \max(2, 1 + \gamma)$, `tailEnvelopeIntegral γ q M → 0` as
$M \to \infty$. -/
theorem tendsto_tailEnvelopeIntegral_zero {γ q : ℝ} (hγ : 0 ≤ γ) (hq : max 2 (1 + γ) < q) :
    Tendsto (tailEnvelopeIntegral γ q) atTop (𝓝 0) := by
  have hq2 : 2 < q := (le_max_left 2 (1 + γ)).trans_lt hq
  have hqγ : 1 + γ < q := (le_max_right 2 (1 + γ)).trans_lt hq
  have hBase : Tendsto (fun M : ℝ ↦ 1 + M / 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_div_const zero_lt_two)
  have h1 : Tendsto (fun M : ℝ ↦ (1 + M / 2) ^ (2 - q)) atTop (𝓝 0) := by
    rw [show (2 - q : ℝ) = -(q - 2) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < q - 2)).comp hBase
  have h2 : Tendsto (fun M : ℝ ↦ (1 + M / 2) ^ (1 + γ - q)) atTop (𝓝 0) := by
    rw [show (1 + γ - q : ℝ) = -(q - 1 - γ) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < q - 1 - γ)).comp hBase
  have hUpper : Tendsto
      (fun M : ℝ ↦ (2 / (q - 1) + 1 / (q - 1 - γ)) *
        ((1 + M / 2) ^ (2 - q) + (1 / (q - 2)) * (1 + M / 2) ^ (1 + γ - q))) atTop (𝓝 0) := by
    simpa using (h1.add (h2.const_mul (1 / (q - 2)))).const_mul (2 / (q - 1) + 1 / (q - 1 - γ))
  refine squeeze_zero' (Eventually.of_forall (tailEnvelopeIntegral_nonneg γ q)) ?_ hUpper
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  exact tailEnvelopeIntegral_le hγ hq hM

private lemma nonneg_const_of_rpow_bound {A q : ℝ} {f : ℝ → ℝ}
    (hf_le : ∀ v > 0, |f v| ≤ A * (1 + v) ^ (-q)) : 0 ≤ A := by
  nlinarith [(abs_nonneg (f 1)).trans (hf_le 1 zero_lt_one),
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 + 1) (-q)]

private lemma kernel_rpow_pointwise_le {K : ℝ → ℝ → ℝ} {γ κ q A B w u : ℝ} {f g : ℝ → ℝ}
    (hKg : HasPowerGrowthBound K γ κ) (hf_le : ∀ v > 0, |f v| ≤ A * (1 + v) ^ (-q))
    (hg_le : ∀ v > 0, |g v| ≤ B * (1 + v) ^ (-q)) (hw0 : 0 < w) (hu0 : 0 < u) :
    w * K w u * |f w| * |g u| ≤
      κ * A * B * (w * (1 + w ^ γ + u ^ γ) * (1 + w) ^ (-q) * (1 + u) ^ (-q)) := by
  have hA : 0 ≤ A := nonneg_const_of_rpow_bound hf_le
  have hκ_nn : 0 ≤ κ := hKg.nonneg
  have h1 : w * K w u ≤ w * (κ * (1 + w ^ γ + u ^ γ)) :=
    mul_le_mul_of_nonneg_left (hKg.le hw0 hu0) hw0.le
  have h2 : w * K w u * |f w| ≤ w * (κ * (1 + w ^ γ + u ^ γ)) * (A * (1 + w) ^ (-q)) :=
    mul_le_mul h1 (hf_le w hw0) (abs_nonneg _) (by positivity)
  exact (mul_le_mul h2 (hg_le u hu0) (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Product integrability on $(0, M) \times (0, \infty)$ for measurable $f, g$ satisfying
$\lvert f(v) \rvert \le A (1 + v)^{-q}$ and $\lvert g(v) \rvert \le B (1 + v)^{-q}$
($q > 1 + \gamma$). -/
theorem integrableOn_mul_kernel_prod_of_rpow_bound {K : ℝ → ℝ → ℝ} {γ κ q A B : ℝ}
    {f g : ℝ → ℝ} (hγ : 0 ≤ γ) (hqγ : 1 + γ < q)
    (hKg : HasPowerGrowthBound K γ κ) (hKs : IsSymmetricKernel K)
    (hf : Measurable f) (hg : Measurable g)
    (hf_le : ∀ v > 0, |f v| ≤ A * (1 + v) ^ (-q))
    (hg_le : ∀ v > 0, |g v| ≤ B * (1 + v) ^ (-q)) (M : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * K p.1 p.2 * f p.1 * g p.2) (Ioo 0 M ×ˢ Ioi 0) := by
  have hMeas : Measurable (fun p : ℝ × ℝ ↦ p.1 * K p.1 p.2 * f p.1 * g p.2) :=
    (((measurable_fst.mul hKs.measurable_uncurry).mul (hf.comp measurable_fst)).mul
      (hg.comp measurable_snd))
  refine ((integrableOn_tailEnvelope_strip hγ hqγ M).const_mul (κ * A * B)).mono'
    hMeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with ⟨w, u⟩ ⟨hw, hu⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hw.1,
    abs_of_nonneg (hKs.nonneg hw.1 hu)]
  exact kernel_rpow_pointwise_le hKg hf_le hg_le hw.1 hu

/-- Pointwise bilinear tail-flux domination by `tailEnvelopeIntegral γ q M` for $\gamma \ge 0$ and
$q > 1 + \gamma$. -/
theorem setIntegral_tailFlux_abs_le_tailEnvelopeIntegral {K : ℝ → ℝ → ℝ} {γ κ q A B : ℝ}
    {f g : ℝ → ℝ} (hγ : 0 ≤ γ) (hqγ : 1 + γ < q)
    (hKg : HasPowerGrowthBound K γ κ) (hKs : IsSymmetricKernel K)
    (hf : Measurable f) (hg : Measurable g)
    (hf_le : ∀ v > 0, |f v| ≤ A * (1 + v) ^ (-q))
    (hg_le : ∀ v > 0, |g v| ≤ B * (1 + v) ^ (-q)) (M : ℝ) :
    (∫ w in Ioo 0 M, ∫ u in Ici (M - w), w * K w u * |f w| * |g u|) ≤
      κ * A * B * tailEnvelopeIntegral γ q M := by
  have hF_R : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * K p.1 p.2 * |f p.1| * |g p.2|)
      {p | p.1 ∈ Ioo 0 M ∧ M - p.1 ≤ p.2} :=
    (integrableOn_mul_kernel_prod_of_rpow_bound hγ hqγ hKg hKs
      (continuous_abs.measurable.comp hf) (continuous_abs.measurable.comp hg)
      (fun v hv ↦ by simpa using hf_le v hv) (fun v hv ↦ by simpa using hg_le v hv) M).mono_set
      (tailRegion_subset_strip M)
  have hE_R := integrableOn_tailEnvelope_region hγ hqγ M
  rw [← setIntegral_tailRegion_eq_iterated hF_R, tailEnvelopeIntegral_apply,
    ← setIntegral_tailRegion_eq_iterated hE_R, ← integral_const_mul]
  refine setIntegral_mono_on hF_R (hE_R.const_mul (κ * A * B)) (measurableSet_tailRegion M) ?_
  rintro ⟨w, u⟩ ⟨hw, hu⟩; dsimp only at hw hu
  exact kernel_rpow_pointwise_le hKg hf_le hg_le hw.1 (by linarith [hw.2, hu])

private lemma abs_setIntegral_tailFlux_le_abs {K : ℝ → ℝ → ℝ} {γ κ q A B : ℝ}
    {f g : ℝ → ℝ} (hγ : 0 ≤ γ) (hqγ : 1 + γ < q)
    (hKg : HasPowerGrowthBound K γ κ) (hKs : IsSymmetricKernel K)
    (hf : Measurable f) (hg : Measurable g)
    (hf_le : ∀ v > 0, |f v| ≤ A * (1 + v) ^ (-q))
    (hg_le : ∀ v > 0, |g v| ≤ B * (1 + v) ^ (-q)) (M : ℝ) :
    |∫ w in Ioo 0 M, ∫ u in Ici (M - w), w * K w u * f w * g u| ≤
      κ * A * B * tailEnvelopeIntegral γ q M := by
  let R : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo 0 M ∧ M - p.1 ≤ p.2}
  have hFG_R : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * K p.1 p.2 * f p.1 * g p.2) R :=
    (integrableOn_mul_kernel_prod_of_rpow_bound hγ hqγ hKg hKs hf hg hf_le hg_le M).mono_set
      (tailRegion_subset_strip M)
  have hAbs_R : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * K p.1 p.2 * |f p.1| * |g p.2|) R :=
    (integrableOn_mul_kernel_prod_of_rpow_bound hγ hqγ hKg hKs
      (continuous_abs.measurable.comp hf) (continuous_abs.measurable.comp hg)
      (fun v hv ↦ by simpa using hf_le v hv) (fun v hv ↦ by simpa using hg_le v hv) M).mono_set
      (tailRegion_subset_strip M)
  rw [← setIntegral_tailRegion_eq_iterated hFG_R, ← Real.norm_eq_abs]
  calc ‖∫ p in R, p.1 * K p.1 p.2 * f p.1 * g p.2‖
      ≤ ∫ p in R, ‖p.1 * K p.1 p.2 * f p.1 * g p.2‖ := norm_integral_le_integral_norm _
    _ = ∫ p in R, p.1 * K p.1 p.2 * |f p.1| * |g p.2| :=
        setIntegral_congr_fun (measurableSet_tailRegion M) fun ⟨w, u⟩ ⟨hw, hu⟩ ↦ by
          dsimp only at hw hu ⊢
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hw.1,
            abs_of_nonneg (hKs.nonneg hw.1 (by linarith [hw.2, hu]))]
    _ = ∫ w in Ioo 0 M, ∫ u in Ici (M - w), w * K w u * |f w| * |g u| :=
        setIntegral_tailRegion_eq_iterated hAbs_R
    _ ≤ κ * A * B * tailEnvelopeIntegral γ q M :=
        setIntegral_tailFlux_abs_le_tailEnvelopeIntegral hγ hqγ hKg hKs hf hg hf_le hg_le M

/-- Quantitative bound on the truncated first moment of `smoluchowskiOp K f`: for $\gamma \ge 0$,
$q > 1 + \gamma$, and $\lvert f(v) \rvert \le A (1 + v)^{-q}$ on $(0, \infty)$,
$\lvert \int_0^M v Q(K, f)(v) \, dv \rvert \le \kappa A^2 \mathcal{E}_{\gamma, q}(M)$. -/
theorem abs_setIntegral_mul_smoluchowskiOp_Ioo_le {K : ℝ → ℝ → ℝ} {γ κ q A : ℝ}
    {f : ℝ → ℝ} (hγ : 0 ≤ γ) (hqγ : 1 + γ < q)
    (hKg : HasPowerGrowthBound K γ κ) (hKs : IsSymmetricKernel K)
    (hf : Measurable f) (hf_le : ∀ v > 0, |f v| ≤ A * (1 + v) ^ (-q)) (M : ℝ) :
    |∫ v in Ioo 0 M, v * smoluchowskiOp K f v| ≤ κ * A ^ 2 * tailEnvelopeIntegral γ q M := by
  have hInt := integrableOn_mul_kernel_prod_of_rpow_bound hγ hqγ hKg hKs hf hf hf_le hf_le M
  rw [setIntegral_mul_smoluchowskiOp_Ioo hKs hInt, abs_neg]
  exact (abs_setIntegral_tailFlux_le_abs hγ hqγ hKg hKs hf hf hf_le hf_le M).trans_eq (by ring)

/-- Bilinear vanishing tail-flux theorem: for $\gamma \ge 0$, $q > \max(2, 1 + \gamma)$, and
measurable $f, g$ satisfying $\lvert f(v) \rvert, \lvert g(v) \rvert \le C (1 + v)^{-q}$ on
$(0, \infty)$,
$\lim_{M \to \infty} \int_0^M \int_{M - w}^\infty w K(w, u) f(w) g(u) \, du \, dw = 0$. -/
theorem tendsto_tailFlux_zero_of_rpow_bound {K : ℝ → ℝ → ℝ} {γ κ q C : ℝ}
    {f g : ℝ → ℝ} (hγ : 0 ≤ γ) (hq : max 2 (1 + γ) < q)
    (hKg : HasPowerGrowthBound K γ κ) (hKs : IsSymmetricKernel K)
    (hf : Measurable f) (hg : Measurable g)
    (hf_le : ∀ v > 0, |f v| ≤ C * (1 + v) ^ (-q))
    (hg_le : ∀ v > 0, |g v| ≤ C * (1 + v) ^ (-q)) :
    Tendsto (fun M ↦ ∫ w in Ioo 0 M, ∫ u in Ici (M - w), w * K w u * f w * g u)
      atTop (𝓝 0) := by
  have hqγ : 1 + γ < q := (le_max_right 2 (1 + γ)).trans_lt hq
  have hUpper : Tendsto (fun M ↦ κ * C * C * tailEnvelopeIntegral γ q M) atTop (𝓝 0) := by
    simpa using (tendsto_tailEnvelopeIntegral_zero hγ hq).const_mul (κ * C * C)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun M ↦ ?_) hUpper)
  rw [Real.norm_eq_abs]
  exact abs_setIntegral_tailFlux_le_abs hγ hqγ hKg hKs hf hg hf_le hg_le M

/-- Asymptotic mass conservation for `smoluchowskiOp K f`: for $\gamma \ge 0$,
$q > \max(2, 1 + \gamma)$, and measurable $f$ satisfying $\lvert f(v) \rvert \le A (1 + v)^{-q}$ on
$(0, \infty)$, $\lim_{M \to \infty} \int_0^M v Q(K, f)(v) \, dv = 0$. -/
theorem tendsto_setIntegral_mul_smoluchowskiOp_zero_of_rpow_bound
    {K : ℝ → ℝ → ℝ} {γ κ q A : ℝ} {f : ℝ → ℝ}
    (hγ : 0 ≤ γ) (hq : max 2 (1 + γ) < q)
    (hKg : HasPowerGrowthBound K γ κ) (hKs : IsSymmetricKernel K)
    (hf : Measurable f) (hf_le : ∀ v > 0, |f v| ≤ A * (1 + v) ^ (-q)) :
    Tendsto (fun M ↦ ∫ v in Ioo 0 M, v * smoluchowskiOp K f v) atTop (𝓝 0) := by
  have hqγ : 1 + γ < q := (le_max_right 2 (1 + γ)).trans_lt hq
  have hUpper : Tendsto (fun M ↦ κ * A ^ 2 * tailEnvelopeIntegral γ q M) atTop (𝓝 0) := by
    simpa using (tendsto_tailEnvelopeIntegral_zero hγ hq).const_mul (κ * A ^ 2)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun M ↦ ?_) hUpper)
  rw [Real.norm_eq_abs]
  exact abs_setIntegral_mul_smoluchowskiOp_Ioo_le hγ hqγ hKg hKs hf hf_le M

end TailFluxDecay

end Coagulation
