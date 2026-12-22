module

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Normed.Operator.Completeness
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Yosida Approximations, Set-Valued Strong Monotonicity, and Resolvent Calculus

Set-valued strong monotonicity, Yosida approximations, closedness and convexity of values and zero
sets of maximally monotone operators, Moreau inverse-resolvent identities, strong monotonicity
versus resolvent cocoercivity and Banach contraction, asymptotic resolvent and Yosida limits as
$\gamma \to 0^+$ and $\gamma \to \infty$, quadratically regularized convex indicator
subdifferentials, and the Neumann-series resolvent expansion for linear nonexpansive displacements
$I - S$ on Banach and Hilbert spaces.

## Main declarations

- Strong monotonicity & value geometry: `IsSetStronglyMonotone`, `isSetStronglyMonotone_ofFun_iff`,
  `isSetStronglyMonotone_iff_sub_smul_id`, `IsSetStronglyMonotone.isSetMonotone`,
  `IsSetStronglyMonotone.opSmul`, `isSetStronglyMonotone_opInv_ofFun_iff`,
  `IsMaximalMonotone.isClosed_apply`, `IsMaximalMonotone.convex_apply`,
  `IsMaximalMonotone.isClosed_zeroSet`, `IsMaximalMonotone.convex_zeroSet`,
  `IsMaximalMonotone.nearestPointProj_apply_mem`, `IsMaximalMonotone.nearestPointProj_zeroSet_mem`.
- Yosida approximation & Moreau identities: `yosidaApprox`, `yosidaApprox_mem_resolvent`,
  `IsMaximalMonotone.isCocoercive_yosidaApprox`, `IsMaximalMonotone.lipschitzWith_yosidaApprox`,
  `IsMaximalMonotone.opInv_resolvent_sub_id`, `IsMaximalMonotone.opInv_resolvent_one_sub_id`,
  `IsMaximalMonotone.resolvent_opInv_eq`, `IsMaximalMonotone.yosidaApprox_opInv_eq`,
  `resolvent_opInv_ofFun_clm`, `yosidaApprox_opInv_ofFun_clm`.
- Resolvent cocoercivity, contraction & asymptotics:
  `IsMaximalMonotone.isSetStronglyMonotone_iff_isCocoercive_resolvent`,
  `IsMaximalMonotone.tfae_isSetStronglyMonotone_resolvent`,
  `IsMaximalMonotone.contractingWith_resolvent_of_isSetStronglyMonotone`,
  `IsMaximalMonotone.not_contractingWith_resolvent_of_two_zeros`,
  `IsMaximalMonotone.tendsto_resolvent_nhdsGT_zero`,
  `IsMaximalMonotone.tendsto_yosidaApprox_nhdsGT_zero`, `IsMaximalMonotone.tendsto_resolvent_atTop`.
- Quadratic indicator & Neumann displacement resolvent: `indicatorEReal`, `quadIndicator`,
  `subdifferential_quadIndicator_eq`, `subdifferential_indicatorEReal_eq_convexNormalCone`,
  `isUnit_one_add_smul_one_sub`, `displacementResolventCLM`, `hasSum_displacementResolventCLM`,
  `displacementResolventCLM_eq_tsum`, `isMaximalMonotone_ofFun_one_sub`,
  `resolvent_ofFun_one_sub_eq`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Set-Valued Strong Monotonicity -/

section SetStrongMonotonicity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is *$\mu$-strongly monotone* if
$\mu \|x - y\|^2 \le \langle x - y, u - v \rangle$ for all $(x, u), (y, v) \in \mathrm{gra}(A)$. -/
def IsSetStronglyMonotone (μ : ℝ) (A : H → Set H) : Prop :=
  ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ

/-- Definitional unfolding of `MonotoneOperator.IsSetStronglyMonotone`. -/
theorem isSetStronglyMonotone_def (μ : ℝ) (A : H → Set H) :
    IsSetStronglyMonotone μ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsSetStronglyMonotone`. -/
@[simp, grind =] theorem isSetStronglyMonotone_iff {μ : ℝ} {A : H → Set H} :
    IsSetStronglyMonotone μ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := Iff.rfl

/-- `ofFun B` is set-valued $\mu$-strongly monotone iff `IsStronglyMonotoneOperator μ B`. -/
theorem isSetStronglyMonotone_ofFun_iff {μ : ℝ} {B : H → H} :
    IsSetStronglyMonotone μ (ofFun B) ↔ IsStronglyMonotoneOperator μ B := by
  simp only [isSetStronglyMonotone_iff, mem_ofFun_iff, isStronglyMonotoneOperator_iff]
  exact ⟨fun h x y ↦ by rw [real_inner_comm]; exact h rfl rfl,
    fun h x y u v hu hv ↦ by subst hu; subst hv; rw [real_inner_comm]; exact h x y⟩

/-- A set-valued operator $A$ is $\mu$-strongly monotone if and only if $A - \mu I$ is monotone. -/
theorem isSetStronglyMonotone_iff_sub_smul_id {μ : ℝ} {A : H → Set H} :
    IsSetStronglyMonotone μ A ↔ IsSetMonotone (opAdd A (ofFun fun x ↦ -(μ • x))) := by
  simp only [isSetStronglyMonotone_iff, isSetMonotone_iff, mem_opAdd_iff, mem_ofFun_iff]
  have hrew : ∀ x y u v : H,
      ⟪x - y, (u + -(μ • x)) - (v + -(μ • y))⟫_ℝ = ⟪x - y, u - v⟫_ℝ - μ * ‖x - y‖ ^ 2 := by
    intro x y u v
    rw [show (u + -(μ • x)) - (v + -(μ • y)) = (u - v) - μ • (x - y) by rw [smul_sub]; abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  constructor
  · rintro hA x y _ _ ⟨u, hu, _, rfl, rfl⟩ ⟨v, hv, _, rfl, rfl⟩
    rw [hrew, sub_nonneg]; exact hA hu hv
  · intro hmono x y u v hu hv
    have hineq := hmono (x := x) (y := y) (u := u + -(μ • x)) (v := v + -(μ • y))
      ⟨u, hu, -(μ • x), rfl, rfl⟩ ⟨v, hv, -(μ • y), rfl, rfl⟩
    rwa [hrew, sub_nonneg] at hineq

/-- Every $\mu$-strongly monotone set-valued operator with $\mu \ge 0$ is monotone. -/
theorem IsSetStronglyMonotone.isSetMonotone {μ : ℝ} {A : H → Set H}
    (hA : IsSetStronglyMonotone μ A) (hμ : 0 ≤ μ) : IsSetMonotone A :=
  fun _ _ _ _ hu hv ↦ (mul_nonneg hμ (sq_nonneg _)).trans (hA hu hv)

/-- Scaling a $\mu$-strongly monotone operator by $\gamma \ge 0$ is $(\gamma \mu)$-strongly
monotone. -/
theorem IsSetStronglyMonotone.opSmul {γ μ : ℝ} {A : H → Set H}
    (hA : IsSetStronglyMonotone μ A) (hγ : 0 ≤ γ) :
    IsSetStronglyMonotone (γ * μ) (MonotoneOperator.opSmul γ A) := by
  rintro x y _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  rw [← smul_sub, real_inner_smul_right, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA hu hv) hγ

/-- The relational inverse of `ofFun B` is $\mu$-strongly monotone iff `B` is $\mu$-cocoercive. -/
theorem isSetStronglyMonotone_opInv_ofFun_iff {μ : ℝ} {B : H → H} :
    IsSetStronglyMonotone μ (opInv (ofFun B)) ↔ IsCocoercive μ B := by
  simp only [isSetStronglyMonotone_iff, mem_opInv_iff, mem_ofFun_iff, isCocoercive_iff]
  exact ⟨fun h u v ↦ h rfl rfl, fun h x y u v hx hy ↦ by subst hx; subst hy; exact h u v⟩

/-! ### Closedness and Convexity of Values and Zero Sets -/

/-- Every value $A(x)$ of a maximally monotone operator on a real inner product space is closed. -/
theorem IsMaximalMonotone.isClosed_apply {A : H → Set H} (hA : IsMaximalMonotone A) (x : H) :
    IsClosed (A x) := by
  have heq : A x = ⋂ p : H × H, ⋂ (_ : p ∈ graph A), {u : H | 0 ≤ ⟪x - p.1, u - p.2⟫_ℝ} := by
    ext u; simp only [Set.mem_iInter, Set.mem_ofPred_eq, mem_graph_iff]
    exact ⟨fun hu _ hp ↦ hA.isSetMonotone hu hp,
      fun h ↦ hA.mem_of_monotone fun y v hv ↦ h (y, v) hv⟩
  rw [heq]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (continuous_const.inner (continuous_id.sub continuous_const))

/-- Every value $A(x)$ of a maximally monotone operator on a real inner product space is convex. -/
theorem IsMaximalMonotone.convex_apply {A : H → Set H} (hA : IsMaximalMonotone A) (x : H) :
    Convex ℝ (A x) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  refine hA.mem_of_monotone fun y v hv ↦ ?_
  have hcomb : (a • u₁ + b • u₂) - v = a • (u₁ - v) + b • (u₂ - v) := by
    have hv' : v = (a + b) • v := by rw [hab, one_smul]
    calc a • u₁ + b • u₂ - v = a • u₁ + b • u₂ - (a + b) • v := by rw [← hv']
      _ = a • (u₁ - v) + b • (u₂ - v) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha (hA.isSetMonotone hu₁ hv))
    (mul_nonneg hb (hA.isSetMonotone hu₂ hv))

/-- The zero set $\mathrm{zer}(A)$ of a maximally monotone operator is closed. -/
theorem IsMaximalMonotone.isClosed_zeroSet {A : H → Set H} (hA : IsMaximalMonotone A) :
    IsClosed (zeroSet A) := hA.opInv.isClosed_apply 0

/-- The zero set $\mathrm{zer}(A)$ of a maximally monotone operator is convex. -/
theorem IsMaximalMonotone.convex_zeroSet {A : H → Set H} (hA : IsMaximalMonotone A) :
    Convex ℝ (zeroSet A) := hA.opInv.convex_apply 0

/-- On a real Hilbert space, `Metric.nearestPointProj (A x) y ∈ A x` whenever `(A x).Nonempty`. -/
theorem IsMaximalMonotone.nearestPointProj_apply_mem [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {x : H} (hx : (A x).Nonempty) (y : H) :
    Metric.nearestPointProj (A x) y ∈ A x :=
  Metric.nearestPointProj_mem_of_mem_unpSet <| by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hx (hA.isClosed_apply x) (hA.convex_apply x)]
    trivial

/-- On a real Hilbert space, `Metric.nearestPointProj (zeroSet A) x ∈ zeroSet A` whenever
`(zeroSet A).Nonempty`. -/
theorem IsMaximalMonotone.nearestPointProj_zeroSet_mem [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty) (x : H) :
    Metric.nearestPointProj (zeroSet A) x ∈ zeroSet A :=
  hA.opInv.nearestPointProj_apply_mem hzer x
end SetStrongMonotonicity

/-! ### Yosida Approximation -/

section YosidaApproxDef
variable {H : Type*} [AddCommGroup H] [Module ℝ H]
/-- The Yosida approximation ${}^\gamma A(x) = \gamma^{-1} (x - J_{\gamma A}(x))$ of $A$. -/
noncomputable def yosidaApprox (A : H → Set H) (γ : ℝ) (x : H) : H := γ⁻¹ • (x - resolvent A γ x)

/-- Definitional unfolding of `MonotoneOperator.yosidaApprox`. -/
theorem yosidaApprox_def (A : H → Set H) (γ : ℝ) :
    yosidaApprox A γ = fun x ↦ γ⁻¹ • (x - resolvent A γ x) := rfl

/-- Pointwise evaluation formula for `MonotoneOperator.yosidaApprox`. -/
@[simp, grind =] theorem yosidaApprox_apply (A : H → Set H) (γ : ℝ) (x : H) :
    yosidaApprox A γ x = γ⁻¹ • (x - resolvent A γ x) := rfl
end YosidaApproxDef

section HilbertResolventCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For maximally monotone $A$ and $\gamma > 0$, ${}^\gamma A(x) \in A(J_{\gamma A}(x))$. -/
theorem yosidaApprox_mem_resolvent {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) (x : H) : yosidaApprox A γ x ∈ A (resolvent A γ x) :=
  hA.sub_resolvent_mem hγ x

/-- For maximally monotone $A$ and $\gamma > 0$, ${}^\gamma A$ is $\gamma$-cocoercive. -/
theorem IsMaximalMonotone.isCocoercive_yosidaApprox {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) : IsCocoercive γ (yosidaApprox A γ) := by
  intro x y
  have hmono := hA.isSetMonotone (yosidaApprox_mem_resolvent hA hγ x)
    (yosidaApprox_mem_resolvent hA hγ y)
  have hdecomp : x - y = (resolvent A γ x - resolvent A γ y) +
      γ • (yosidaApprox A γ x - yosidaApprox A γ y) := by
    simp only [yosidaApprox_apply, ← smul_sub, smul_inv_smul₀ hγ.ne']; abel
  rw [hdecomp, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (resolvent A γ x - resolvent A γ y)]
  linarith

/-- For maximally monotone $A$ and $\gamma > 0$, ${}^\gamma A$ is $\gamma^{-1}$-Lipschitz. -/
theorem IsMaximalMonotone.lipschitzWith_yosidaApprox {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) : LipschitzWith ⟨γ⁻¹, inv_nonneg.mpr hγ.le⟩ (yosidaApprox A γ) := by
  have heq : (⟨γ⁻¹, inv_nonneg.mpr hγ.le⟩ : ℝ≥0) = Real.toNNReal γ⁻¹ :=
    Nonneg.ext (Real.coe_toNNReal _ (inv_nonneg.mpr hγ.le)).symm
  rw [heq]; exact (hA.isCocoercive_yosidaApprox hγ).lipschitzWith hγ

/-! ### Resolvent Recovery and Moreau Inverse-Resolvent Identities -/

/-- Resolvent recovery identity: $J_{\gamma A}^{-1} - \mathrm{Id} = \gamma A$ for $\gamma > 0$. -/
theorem IsMaximalMonotone.opInv_resolvent_sub_id {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) :
    opAdd (MonotoneOperator.opInv (ofFun (resolvent A γ))) (ofFun fun x ↦ -x) =
      MonotoneOperator.opSmul γ A := by
  funext x; ext w
  simp only [mem_opAdd_iff, mem_opInv_iff, mem_ofFun_iff, mem_opSmul_iff]
  constructor
  · rintro ⟨y, hxy, _, rfl, rfl⟩
    obtain ⟨u, hu, heq⟩ := (hA.eq_resolvent_iff hγ).mp hxy
    exact ⟨u, hu, by rw [← heq]; abel⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨x + γ • u, (hA.eq_resolvent_iff hγ).mpr ⟨u, hu, rfl⟩, -x, rfl, by abel⟩

/-- Unit-step resolvent recovery identity: $J_A^{-1} - \mathrm{Id} = A$. -/
theorem IsMaximalMonotone.opInv_resolvent_one_sub_id {A : H → Set H} (hA : IsMaximalMonotone A) :
    opAdd (MonotoneOperator.opInv (ofFun (resolvent A 1))) (ofFun fun x ↦ -x) = A := by
  simpa using hA.opInv_resolvent_sub_id zero_lt_one

/-- **Moreau inverse-resolvent identity**:
$J_{\gamma A^{-1}}(x) = x - \gamma J_{\gamma^{-1} A}(\gamma^{-1} x)$ for $\gamma > 0$. -/
theorem IsMaximalMonotone.resolvent_opInv_eq {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) (x : H) :
    resolvent (MonotoneOperator.opInv A) γ x = x - γ • resolvent A γ⁻¹ (γ⁻¹ • x) := by
  symm; rw [hA.opInv.eq_resolvent_iff_mem hγ, mem_opInv_iff]
  have hmem := hA.sub_resolvent_mem (inv_pos.mpr hγ) (γ⁻¹ • x)
  rw [inv_inv, smul_sub, smul_inv_smul₀ hγ.ne'] at hmem
  simpa [sub_sub_cancel, inv_smul_smul₀ hγ.ne'] using hmem

/-- **Moreau inverse-Yosida identity**:
${}^\gamma(A^{-1})(x) = J_{\gamma^{-1} A}(\gamma^{-1} x)$ for $\gamma > 0$. -/
theorem IsMaximalMonotone.yosidaApprox_opInv_eq {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) (x : H) :
    yosidaApprox (MonotoneOperator.opInv A) γ x = resolvent A γ⁻¹ (γ⁻¹ • x) := by
  rw [yosidaApprox_apply, hA.resolvent_opInv_eq hγ x, sub_sub_cancel, inv_smul_smul₀ hγ.ne']

private lemma resolvent_ofFun_clm_smul {M : H →L[ℝ] H} (hM : ∀ x : H, 0 ≤ ⟪x, M x⟫_ℝ)
    {α : ℝ} (hα : 0 < α) (c : ℝ) (x : H) :
    resolvent (ofFun M) α (c • x) = c • resolvent (ofFun M) α x := by
  have hmax := isMaximalMonotone_ofFun_continuousLinearMap hM
  symm; rw [hmax.eq_resolvent_iff hα]
  obtain ⟨u, hu, heq⟩ := hmax.resolvent_spec hα x
  rw [mem_ofFun_iff] at hu; subst hu
  exact ⟨M (c • resolvent (ofFun M) α x), rfl, by rw [map_smul, smul_comm α c, ← smul_add, heq]⟩

/-- Linear Moreau inverse-resolvent identity: $J_{\gamma M^{-1}}(x) = x - J_{\gamma^{-1} M}(x)$. -/
theorem resolvent_opInv_ofFun_clm {M : H →L[ℝ] H} (hM : ∀ x : H, 0 ≤ ⟪x, M x⟫_ℝ)
    {γ : ℝ} (hγ : 0 < γ) (x : H) :
    resolvent (opInv (ofFun M)) γ x = x - resolvent (ofFun M) γ⁻¹ x := by
  rw [(isMaximalMonotone_ofFun_continuousLinearMap hM).resolvent_opInv_eq hγ x,
    resolvent_ofFun_clm_smul hM (inv_pos.mpr hγ) γ⁻¹ x, smul_inv_smul₀ hγ.ne']

/-- Linear Moreau inverse-Yosida identity:
${}^\gamma(M^{-1})(x) = \gamma^{-1} J_{\gamma^{-1} M}(x)$. -/
theorem yosidaApprox_opInv_ofFun_clm {M : H →L[ℝ] H} (hM : ∀ x : H, 0 ≤ ⟪x, M x⟫_ℝ)
    {γ : ℝ} (hγ : 0 < γ) (x : H) :
    yosidaApprox (opInv (ofFun M)) γ x = γ⁻¹ • resolvent (ofFun M) γ⁻¹ x := by
  rw [(isMaximalMonotone_ofFun_continuousLinearMap hM).yosidaApprox_opInv_eq hγ x,
    resolvent_ofFun_clm_smul hM (inv_pos.mpr hγ) γ⁻¹ x]

/-! ### Strong Monotonicity, Resolvent Cocoercivity, and Banach Contraction -/

/-- Maximally monotone $A$ is $\mu$-strongly monotone iff $J_{\gamma A}$ ($\gamma > 0$) is
$(1 + \gamma \mu)$-cocoercive. -/
theorem IsMaximalMonotone.isSetStronglyMonotone_iff_isCocoercive_resolvent {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ μ : ℝ} (hγ : 0 < γ) :
    IsSetStronglyMonotone μ A ↔ IsCocoercive (1 + γ * μ) (resolvent A γ) := by
  constructor
  · intro hstrong x y
    have hineq := hstrong (hA.sub_resolvent_mem hγ x) (hA.sub_resolvent_mem hγ y)
    rw [show γ⁻¹ • (x - resolvent A γ x) - γ⁻¹ • (y - resolvent A γ y) =
        γ⁻¹ • ((x - y) - (resolvent A γ x - resolvent A γ y)) by rw [← smul_sub]; congr 1; abel,
      real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq] at hineq
    have hmul := mul_le_mul_of_nonneg_left hineq hγ.le
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at hmul; linarith
  · intro hcoc x y u v hu hv
    have hx : x = resolvent A γ (x + γ • u) := (hA.eq_resolvent_iff hγ).mpr ⟨u, hu, rfl⟩
    have hy : y = resolvent A γ (y + γ • v) := (hA.eq_resolvent_iff hγ).mpr ⟨v, hv, rfl⟩
    have hineq := hcoc (x + γ • u) (y + γ • v)
    rw [← hx, ← hy, show (x + γ • u) - (y + γ • v) = (x - y) + γ • (u - v) by rw [smul_sub]; abel,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right] at hineq
    exact le_of_mul_le_mul_left (by linarith) hγ

/-- Five-way equivalence linking $\mu$-strong monotonicity of $A$, scalar shifts, $\gamma$-scaling,
and $(1 + \gamma \mu)$-cocoercivity of $J_{\gamma A}$. -/
theorem IsMaximalMonotone.tfae_isSetStronglyMonotone_resolvent {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ μ : ℝ} (hγ : 0 < γ) :
    List.TFAE [
      IsSetStronglyMonotone μ A,
      IsSetMonotone (opAdd A (ofFun fun x ↦ -(μ • x))),
      IsSetStronglyMonotone (γ * μ) (MonotoneOperator.opSmul γ A),
      IsSetMonotone (opAdd (MonotoneOperator.opSmul γ A) (ofFun fun x ↦ -((γ * μ) • x))),
      IsCocoercive (1 + γ * μ) (resolvent A γ)] := by
  have hscale :
      IsSetStronglyMonotone μ A ↔ IsSetStronglyMonotone (γ * μ) (MonotoneOperator.opSmul γ A) := by
    refine ⟨fun h ↦ h.opSmul hγ.le, fun h x y u v hu hv ↦ ?_⟩
    have hineq := h (show γ • u ∈ MonotoneOperator.opSmul γ A x from ⟨u, hu, rfl⟩)
      (show γ • v ∈ MonotoneOperator.opSmul γ A y from ⟨v, hv, rfl⟩)
    rw [← smul_sub, real_inner_smul_right, mul_assoc] at hineq
    exact le_of_mul_le_mul_left hineq hγ
  refine List.tfae_of_forall (b := IsSetStronglyMonotone μ A) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact isSetStronglyMonotone_iff_sub_smul_id.symm
  · exact hscale.symm
  · exact isSetStronglyMonotone_iff_sub_smul_id.symm.trans hscale.symm
  · exact (hA.isSetStronglyMonotone_iff_isCocoercive_resolvent hγ).symm

/-- If $A$ is maximally monotone and $\mu$-strongly monotone ($\mu > 0$), then $J_{\gamma A}$
($\gamma > 0$) is a Banach contraction with constant $(1 + \gamma \mu)^{-1}$. -/
theorem IsMaximalMonotone.contractingWith_resolvent_of_isSetStronglyMonotone {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    (hstrong : IsSetStronglyMonotone μ A) :
    ContractingWith ⟨(1 + γ * μ)⁻¹, inv_nonneg.mpr (by positivity)⟩ (resolvent A γ) := by
  have hpos : 0 < 1 + γ * μ := by positivity
  have hlt : (1 + γ * μ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [mul_pos hγ hμ])
  have heq : (⟨(1 + γ * μ)⁻¹, inv_nonneg.mpr hpos.le⟩ : ℝ≥0) = Real.toNNReal (1 + γ * μ)⁻¹ :=
    Nonneg.ext (Real.coe_toNNReal _ (inv_nonneg.mpr hpos.le)).symm
  refine ⟨by exact_mod_cast hlt, ?_⟩
  rw [heq]
  exact ((hA.isSetStronglyMonotone_iff_isCocoercive_resolvent hγ).mp hstrong).lipschitzWith hpos

/-- If maximally monotone $A$ has two distinct zeros, $J_{\gamma A}$ ($\gamma > 0$) is not
`ContractingWith K` for any $K$. -/
theorem IsMaximalMonotone.not_contractingWith_resolvent_of_two_zeros {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) {x y : H}
    (hxy : x ≠ y) (hx : x ∈ zeroSet A) (hy : y ∈ zeroSet A) :
    ∀ K : ℝ≥0, ¬ ContractingWith K (resolvent A γ) := fun _ hK ↦
  hxy (hK.fixedPoint_unique' ((hA.isFixedPt_resolvent_iff hγ).mpr hx)
    ((hA.isFixedPt_resolvent_iff hγ).mpr hy))

end HilbertResolventCalculus

/-! ### Asymptotic Limits of Resolvents and Yosida Approximations -/

section WeakClusterDemiclosed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma mem_of_tendsto_of_mapClusterPt_toWeakSpace {α : Type*} {l : Filter α}
    {A : H → Set H} (hA : IsMaximalMonotone A) {x u : α → H} {x₀ u₀ : H}
    (hx : Tendsto x l (𝓝 x₀)) (hu_bd : ∃ R : ℝ, ∀ᶠ a in l, ‖u a‖ ≤ R)
    (hu_cl : MapClusterPt (toWeakSpace ℝ H u₀) l (fun a ↦ toWeakSpace ℝ H (u a)))
    (hmem : ∀ᶠ a in l, u a ∈ A (x a)) : u₀ ∈ A x₀ := by
  obtain ⟨R, hR⟩ := hu_bd
  refine hA.mem_of_monotone fun y v hv ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hnorm_x : Tendsto (fun a ↦ ‖x a - x₀‖ * (max 0 R + ‖v‖)) l (𝓝 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp
      (by simpa using hx.sub (tendsto_const_nhds (x := x₀)))).mul_const (max 0 R + ‖v‖)
  have hev : ∀ᶠ a in l, ⟪x₀ - y, u a - v⟫_ℝ ∈ Set.Ici (-ε) := by
    filter_upwards [hmem, hR, hnorm_x.eventually (gt_mem_nhds hε)] with a ha hRa hsm
    have hmono : 0 ≤ ⟪x a - y, u a - v⟫_ℝ := hA.isSetMonotone ha hv
    have hsplit : ⟪x a - y, u a - v⟫_ℝ = ⟪x a - x₀, u a - v⟫_ℝ + ⟪x₀ - y, u a - v⟫_ℝ := by
      rw [← inner_add_left, sub_add_sub_cancel]
    have huv : ‖u a - v‖ ≤ max 0 R + ‖v‖ := by
      linarith [norm_sub_le (u a) v, hRa.trans (le_max_right 0 R)]
    have hcs : ⟪x a - x₀, u a - v⟫_ℝ ≤ ‖x a - x₀‖ * (max 0 R + ‖v‖) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left huv (norm_nonneg _))
    rw [Set.mem_Ici]; linarith
  let φ : WeakSpace ℝ H → ℝ := fun z ↦
    WeakSpace.pairing ℝ H z (innerSL ℝ (x₀ - y)) - ⟪x₀ - y, v⟫_ℝ
  have hφ_cont : Continuous φ :=
    (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ H) (innerSL ℝ (x₀ - y))).sub
      continuous_const
  have hφ_apply : ∀ w : H, φ (toWeakSpace ℝ H w) = ⟪x₀ - y, w - v⟫_ℝ := fun w ↦ by
    simp only [φ, WeakSpace.pairing_apply_toWeakSpace_apply, innerSL_apply_apply, inner_sub_right]
  have hcl_real : ClusterPt ⟪x₀ - y, u₀ - v⟫_ℝ (map (fun a ↦ ⟪x₀ - y, u a - v⟫_ℝ) l) := by
    have hmap := hu_cl.tendsto_comp (hφ_cont.tendsto _)
    simpa only [MapClusterPt, Function.comp_def, hφ_apply] using hmap
  have hclosed_Ici : IsClosed (Set.Ici (-ε)) := isClosed_le continuous_const continuous_id
  have hmem_Ici : ⟪x₀ - y, u₀ - v⟫_ℝ ∈ Set.Ici (-ε) :=
    hclosed_Ici.closure_eq ▸
      mem_closure_iff_clusterPt.mpr (hcl_real.mono (le_principal_iff.mpr hev))
  linarith [Set.mem_Ici.mp hmem_Ici]

end WeakClusterDemiclosed

section AsymptoticLimits

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma norm_sub_resolvent_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) {x u : H} (hu : u ∈ A x) :
    ‖yosidaApprox A γ x‖ ^ 2 ≤ ⟪yosidaApprox A γ x, u⟫_ℝ ∧
      ‖yosidaApprox A γ x‖ ≤ ‖u‖ ∧ ‖resolvent A γ x - x‖ ≤ γ * ‖u‖ := by
  have hmono := hA.isSetMonotone (yosidaApprox_mem_resolvent hA hγ x) hu
  have hpx : resolvent A γ x - x = -(γ • yosidaApprox A γ x) := by
    rw [yosidaApprox_apply, smul_inv_smul₀ hγ.ne']; abel
  rw [hpx, inner_neg_left, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq,
    neg_nonneg] at hmono
  have hsq : ‖yosidaApprox A γ x‖ ^ 2 ≤ ⟪yosidaApprox A γ x, u⟫_ℝ := by
    linarith [nonpos_of_mul_nonpos_right hmono hγ]
  have hnorm : ‖yosidaApprox A γ x‖ ≤ ‖u‖ := by
    have hcs := hsq.trans (real_inner_le_norm (yosidaApprox A γ x) u)
    rcases eq_or_lt_of_le (norm_nonneg (yosidaApprox A γ x)) with h0 | hpos
    · rw [← h0]; exact norm_nonneg u
    · nlinarith
  refine ⟨hsq, hnorm, ?_⟩
  rw [hpx, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le]
  exact mul_le_mul_of_nonneg_left hnorm hγ.le

/-- As $\gamma \to 0^+$, $J_{\gamma A}(x) \to x$ strongly whenever $A(x)$ is nonempty. -/
theorem IsMaximalMonotone.tendsto_resolvent_nhdsGT_zero {A : H → Set H}
    (hA : IsMaximalMonotone A) {x : H} (hx : (A x).Nonempty) :
    Tendsto (fun γ ↦ resolvent A γ x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  obtain ⟨u, hu⟩ := hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.mono self_mem_nhdsWithin fun γ hγ ↦ (norm_sub_resolvent_le hA hγ hu).2.2)
    (by simpa using (continuous_id.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds).mul_const ‖u‖)

/-- As $\gamma \to 0^+$, ${}^\gamma A(x)$ converges strongly to the minimum-norm element
$P_{A(x)}(0) \in A(x)$ whenever $A(x)$ is nonempty. -/
theorem IsMaximalMonotone.tendsto_yosidaApprox_nhdsGT_zero {A : H → Set H}
    (hA : IsMaximalMonotone A) {x : H} (hx : (A x).Nonempty) :
    Tendsto (fun γ ↦ yosidaApprox A γ x) (𝓝[>] (0 : ℝ)) (𝓝 (Metric.nearestPointProj (A x) 0)) := by
  set u₀ : H := Metric.nearestPointProj (A x) 0
  have hu₀_mem : u₀ ∈ A x := hA.nearestPointProj_apply_mem hx 0
  have hnormal : ∀ w ∈ A x, ‖u₀‖ ^ 2 ≤ ⟪u₀, w⟫_ℝ := fun w hw ↦ by
    have hn := (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      hx (hA.isClosed_apply x) (hA.convex_apply x) 0).2 w hw
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hn; linarith
  have hK_comp : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) ‖u₀‖) :=
    TauCeti.isCompact_toWeakSpace_closedBall
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace 0 ‖u₀‖
  have hmem_K : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), toWeakSpace ℝ H (yosidaApprox A γ x) ∈
      toWeakSpace ℝ H '' Metric.closedBall (0 : H) ‖u₀‖ :=
    Filter.Eventually.mono self_mem_nhdsWithin fun γ hγ ↦ mem_image_of_mem _ <| by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (norm_sub_resolvent_le hA hγ hu₀_mem).2.1
  have hweak : Tendsto (fun γ ↦ toWeakSpace ℝ H (yosidaApprox A γ x)) (𝓝[>] (0 : ℝ))
      (𝓝 (toWeakSpace ℝ H u₀)) := by
    refine hK_comp.tendsto_nhds_of_unique_mapClusterPt hmem_K ?_
    rintro _ ⟨w, hw_ball, rfl⟩ hcl
    have hw_norm : ‖w‖ ≤ ‖u₀‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball
    have hw_mem : w ∈ A x := mem_of_tendsto_of_mapClusterPt_toWeakSpace hA
      (hA.tendsto_resolvent_nhdsGT_zero hx)
      ⟨‖u₀‖, Filter.Eventually.mono self_mem_nhdsWithin fun γ hγ ↦
        (norm_sub_resolvent_le hA hγ hu₀_mem).2.1⟩
      hcl (Filter.Eventually.mono self_mem_nhdsWithin fun γ hγ ↦ yosidaApprox_mem_resolvent hA hγ x)
    have hsq0 : ‖w - u₀‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_comm u₀ w]
      linarith [pow_le_pow_left₀ (norm_nonneg w) hw_norm 2, hnormal w hw_mem]
    have hweq : w = u₀ := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w - u₀)]))
    rw [hweq]
  have hinner : Tendsto (fun γ ↦ ‖u₀‖ ^ 2 - ⟪yosidaApprox A γ x, u₀⟫_ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := ‖u₀‖ ^ 2)).sub
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (innerSL ℝ u₀))
    simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, sub_self] at h0
    exact h0.congr fun γ ↦ by rw [real_inner_comm]
  have hsq : Tendsto (fun γ ↦ ‖yosidaApprox A γ x - u₀‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.mono self_mem_nhdsWithin fun γ hγ ↦ by
        rw [norm_sub_sq_real]; linarith [(norm_sub_resolvent_le hA hγ hu₀_mem).1]) hinner
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- As $\gamma \to \infty$, $J_{\gamma A}(x) \to P_{\mathrm{zer}(A)}(x)$ strongly whenever
$\mathrm{zer}(A)$ is nonempty. -/
theorem IsMaximalMonotone.tendsto_resolvent_atTop {A : H → Set H}
    (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty) (x : H) :
    Tendsto (fun γ ↦ resolvent A γ x) atTop (𝓝 (Metric.nearestPointProj (zeroSet A) x)) := by
  let Ax : H → Set H := fun y ↦ A (y + x)
  have hAx : IsMaximalMonotone Ax := by
    refine ⟨fun y₁ y₂ u v hu hv ↦ ?_, fun y u h ↦ hA.mem_of_monotone fun z v hv ↦ ?_⟩
    · simpa [add_sub_add_right_eq_sub] using hA.isSetMonotone hu hv
    · have := h (y := z - x) (v := v) (by simpa [Ax, sub_add_cancel] using hv)
      rwa [show y - (z - x) = (y + x) - z by abel] at this
  have hne : (MonotoneOperator.opInv Ax 0).Nonempty :=
    let ⟨z, hz⟩ := hzer; ⟨z - x, by simpa [Ax, sub_add_cancel] using hz⟩
  have hlim : Tendsto (fun γ : ℝ ↦ x + yosidaApprox (MonotoneOperator.opInv Ax) γ⁻¹ 0) atTop
      (𝓝 (x + Metric.nearestPointProj (MonotoneOperator.opInv Ax 0) 0)) :=
    tendsto_const_nhds.add ((hAx.opInv.tendsto_yosidaApprox_nhdsGT_zero hne).comp
      tendsto_inv_atTop_nhdsGT_zero)
  have heq_proj : x + Metric.nearestPointProj (MonotoneOperator.opInv Ax 0) 0 =
      Metric.nearestPointProj (zeroSet A) x := by
    set p : H := Metric.nearestPointProj (MonotoneOperator.opInv Ax 0) 0
    have hp_mem : p ∈ MonotoneOperator.opInv Ax 0 := hAx.opInv.nearestPointProj_apply_mem hne 0
    have hxp_mem : x + p ∈ zeroSet A := by simpa [Ax, add_comm] using hp_mem
    have hnorm : x - (x + p) ∈ VariationalAnalysis.convexNormalCone (zeroSet A) (x + p) := by
      refine ⟨hxp_mem, fun z hz ↦ ?_⟩
      have hn := (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hne
        (hAx.opInv.isClosed_apply 0) (hAx.opInv.convex_apply 0) 0).2 (z - x)
        (by simpa [Ax, sub_add_cancel] using hz)
      simpa only [zero_sub, sub_add_cancel_left, show z - (x + p) = z - x - p by abel] using hn
    simpa [add_sub_cancel] using ((VariationalAnalysis.mem_convexNormalCone_iff_proj_eq
      hzer hA.isClosed_zeroSet hA.convex_zeroSet hxp_mem).mp hnorm).symm
  rw [heq_proj] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun γ hγ ↦ ?_)
  rw [hAx.yosidaApprox_opInv_eq (inv_pos.mpr hγ) 0, inv_inv, smul_zero, hA.eq_resolvent_iff_mem hγ,
    show x - (x + resolvent Ax γ 0) = 0 - resolvent Ax γ 0 by abel, add_comm x]
  exact hAx.sub_resolvent_mem hγ 0
end AsymptoticLimits

/-! ### Quadratically Regularized Indicator Subdifferential -/

section IndicatorDefs
variable {α : Type*}
/-- The extended-real indicator $\iota_C : \alpha \to \overline{\mathbb{R}}$ ($0$ on $C$,
$+\infty$ outside $C$). -/
noncomputable def indicatorEReal (C : Set α) (x : α) : EReal := by
  classical exact if x ∈ C then 0 else ⊤

/-- Definitional unfolding of `MonotoneOperator.indicatorEReal`. -/
theorem indicatorEReal_def (C : Set α) (x : α) :
    indicatorEReal C x = by classical exact if x ∈ C then 0 else ⊤ := rfl

/-- Evaluation of `indicatorEReal C` on points inside `C`. -/
@[simp] theorem indicatorEReal_of_mem {C : Set α} {x : α} (hx : x ∈ C) :
    indicatorEReal C x = 0 := by classical simp [indicatorEReal_def, hx]

/-- Evaluation of `indicatorEReal C` on points outside `C`. -/
@[simp] theorem indicatorEReal_of_notMem {C : Set α} {x : α} (hx : x ∉ C) :
    indicatorEReal C x = ⊤ := by classical simp [indicatorEReal_def, hx]
end IndicatorDefs

section QuadIndicatorDefs
variable {H : Type*} [Norm H]
/-- The quadratically regularized indicator $x \mapsto \frac{c}{2} \|x\|^2 + \iota_C(x)$. -/
noncomputable def quadIndicator (c : ℝ) (C : Set H) (x : H) : EReal := by
  classical exact if x ∈ C then (((c / 2) * ‖x‖ ^ 2 : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `MonotoneOperator.quadIndicator`. -/
theorem quadIndicator_def (c : ℝ) (C : Set H) (x : H) :
    quadIndicator c C x = by
      classical exact if x ∈ C then (((c / 2) * ‖x‖ ^ 2 : ℝ) : EReal) else ⊤ := rfl

/-- Evaluation of `quadIndicator c C` on points inside `C`. -/
@[simp] theorem quadIndicator_of_mem {c : ℝ} {C : Set H} {x : H} (hx : x ∈ C) :
    quadIndicator c C x = (((c / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  classical simp [quadIndicator_def, hx]

/-- Evaluation of `quadIndicator c C` on points outside `C`. -/
@[simp] theorem quadIndicator_of_notMem {c : ℝ} {C : Set H} {x : H} (hx : x ∉ C) :
    quadIndicator c C x = ⊤ := by classical simp [quadIndicator_def, hx]

/-- At $c = 0$, `quadIndicator 0 C` coincides with `indicatorEReal C`. -/
theorem quadIndicator_zero (C : Set H) : quadIndicator (0 : ℝ) C = indicatorEReal C := by
  funext x; by_cases hx : x ∈ C <;> simp [hx]
end QuadIndicatorDefs

section QuadIndicatorSubdiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- For convex $C \subseteq H$ and $c \ge 0$,
$\partial\bigl(\frac{c}{2}\|\cdot\|^2 + \iota_C\bigr) = c I + N_C$. -/
theorem subdifferential_quadIndicator_eq {C : Set H} (hC : Convex ℝ C) {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.subdifferential (innerₗ H) (quadIndicator c C) =
      opAdd (ofFun fun x ↦ c • x) (VariationalAnalysis.convexNormalCone C) := by
  classical
  funext x; ext g
  simp only [mem_opAdd_iff, mem_ofFun_iff, VariationalAnalysis.mem_convexNormalCone_iff]
  by_cases hx : x ∈ C
  · have hite : TauCeti.subdifferential (innerₗ H) (quadIndicator c C) x =
        {w : H | ∀ y ∈ C, (c / 2) * ‖x‖ ^ 2 + ⟪y - x, w⟫_ℝ ≤ (c / 2) * ‖y‖ ^ 2} := by
      have hfun : quadIndicator c C =
          fun z : H ↦ if z ∈ C then (((c / 2) * ‖z‖ ^ 2 : ℝ) : EReal) else ⊤ := by
        funext z; by_cases hz : z ∈ C <;> simp [hz]
      ext w
      rw [hfun, TauCeti.mem_subdifferential_ite_iff (B := innerₗ H)
        (u := fun z : H ↦ (c / 2) * ‖z‖ ^ 2) hx (y := w)]
      simp only [innerₗ_apply_apply, Set.mem_ofPred_eq]
    rw [hite, Set.mem_ofPred_eq]
    have hquad : ∀ y : H, (c / 2) * ‖y‖ ^ 2 - (c / 2) * ‖x‖ ^ 2 =
        ⟪c • x, y - x⟫_ℝ + (c / 2) * ‖y - x‖ ^ 2 := fun y ↦ by
      have hny : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
        simpa [add_sub_cancel] using norm_add_sq_real x (y - x)
      rw [hny, real_inner_smul_left]; ring
    refine ⟨fun hg ↦ ⟨c • x, rfl, g - c • x, ⟨hx, fun y hy ↦
      le_of_forall_pos_le_add fun ε hε ↦ ?_⟩, add_sub_cancel _ _⟩,
      fun ⟨_, h1, v, ⟨_, hv⟩, h2⟩ y hy ↦ by
        subst h1; subst h2; rw [real_inner_comm (c • x + v) (y - x), inner_add_left]
        have hnn : 0 ≤ (c / 2) * ‖y - x‖ ^ 2 := by positivity
        linarith [hquad y, hv y hy]⟩
    let M : ℝ := (c / 2) * ‖y - x‖ ^ 2
    have hM : 0 ≤ M := by positivity
    let t : ℝ := min 1 (ε / (M + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by positivity))
    have hyt_mem : (1 - t) • x + t • y ∈ C :=
      hC hx hy (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (sub_add_cancel 1 t)
    have hyt_sub : ((1 - t) • x + t • y) - x = t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hineq := hg _ hyt_mem; have hq := hquad ((1 - t) • x + t • y)
    rw [hyt_sub, real_inner_comm g (t • (y - x)), inner_smul_right] at hineq
    rw [hyt_sub, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hq
    have hdiv : ⟪g - c • x, y - x⟫_ℝ ≤ t * M :=
      le_of_mul_le_mul_left (by rw [inner_sub_left, mul_sub]; dsimp only [M]; linarith) ht_pos
    have htM : t * M ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) hM).trans <| by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < M + 1)]; nlinarith
    linarith
  · exact ⟨fun hg ↦ False.elim (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hg
      (quadIndicator_of_notMem hx)), fun ⟨_, _, _, ⟨hxC, _⟩, _⟩ ↦ False.elim (hx hxC)⟩

/-- For any subset $C \subseteq H$, $\partial \iota_C = N_C$. -/
theorem subdifferential_indicatorEReal_eq_convexNormalCone (C : Set H) :
    TauCeti.subdifferential (innerₗ H) (indicatorEReal C) =
      VariationalAnalysis.convexNormalCone C := by
  classical
  funext x; ext g; rw [VariationalAnalysis.mem_convexNormalCone_iff]
  by_cases hx : x ∈ C
  · have hfun : (fun z : H ↦ if z ∈ C then ((0 : ℝ) : EReal) else ⊤) = indicatorEReal C := by
      funext z; by_cases hz : z ∈ C <;> simp [hz]
    have hite := TauCeti.mem_subdifferential_ite_iff (B := innerₗ H) (Ω := C)
      (u := fun _ : H ↦ (0 : ℝ)) hx (y := g)
    rw [hfun] at hite; rw [hite]; simp only [zero_add, innerₗ_apply_apply, hx, true_and]
    exact forall₂_congr fun _ _ ↦ by rw [real_inner_comm]
  · exact ⟨fun hg ↦ False.elim (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hg
      (indicatorEReal_of_notMem hx)), fun ⟨hxC, _⟩ ↦ False.elim (hx hxC)⟩

end QuadIndicatorSubdiff

/-! ### Neumann-Series Resolvent of Linear Nonexpansive Displacement `1 - S` -/

section DisplacementResolventNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous linear resolvent $(I + \gamma (I - S))^{-1} \in E \to_L E$. -/
noncomputable def displacementResolventCLM (S : E →L[ℝ] E) (γ : ℝ) : E →L[ℝ] E :=
  Ring.inverse ((1 : E →L[ℝ] E) + γ • (1 - S))

/-- Definitional unfolding of `MonotoneOperator.displacementResolventCLM`. -/
theorem displacementResolventCLM_def (S : E →L[ℝ] E) (γ : ℝ) :
    displacementResolventCLM S γ = Ring.inverse ((1 : E →L[ℝ] E) + γ • (1 - S)) := rfl

private lemma norm_div_one_add_smul_lt_one {S : E →L[ℝ] E} (hS : ‖S‖ ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    ‖(γ / (1 + γ)) • S‖ < 1 := by
  have h1γ : 0 < 1 + γ := by linarith
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hlt : γ / (1 + γ) < 1 := (div_lt_one h1γ).mpr (by linarith)
  calc γ / (1 + γ) * ‖S‖ ≤ γ / (1 + γ) * 1 := mul_le_mul_of_nonneg_left hS (by positivity)
    _ < 1 := by linarith

private lemma one_add_smul_one_sub_eq_smul_sub (S : E →L[ℝ] E) {γ : ℝ} (hγ : 0 < γ) :
    (1 : E →L[ℝ] E) + γ • (1 - S) = (1 + γ) • (1 - (γ / (1 + γ)) • S) := by
  have h1γ : 0 < 1 + γ := by linarith
  ext x; simp only [add_apply, one_apply_eq_self, smul_apply, sub_apply, smul_sub, smul_smul]
  rw [mul_div_cancel₀ γ h1γ.ne', add_smul, one_smul]; abel

variable [CompleteSpace E]

/-- On a real Banach space, if $\|S\| \le 1$ and $\gamma > 0$, then $I + \gamma(I - S)$ is a unit.
-/
theorem isUnit_one_add_smul_one_sub {S : E →L[ℝ] E} (hS : ‖S‖ ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    IsUnit ((1 : E →L[ℝ] E) + γ • (1 - S)) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hu1 : IsUnit ((1 + γ) • (1 : E →L[ℝ] E)) := by
    refine ⟨⟨(1 + γ) • 1, (1 + γ)⁻¹ • 1, ?_, ?_⟩, rfl⟩ <;>
    · ext x; simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, smul_smul]
      first | rw [mul_inv_cancel₀ h1γ.ne', one_smul] | rw [inv_mul_cancel₀ h1γ.ne', one_smul]
  rw [one_add_smul_one_sub_eq_smul_sub S hγ, ← one_mul (1 - (γ / (1 + γ)) • S), ← smul_mul_assoc]
  exact hu1.mul (Units.oneSub ((γ / (1 + γ)) • S) (norm_div_one_add_smul_lt_one hS hγ)).isUnit

/-- Right-inverse identity `(1 + γ • (1 - S)).comp (displacementResolventCLM S γ) = 1`. -/
theorem one_add_smul_one_sub_comp_displacementResolventCLM {S : E →L[ℝ] E} (hS : ‖S‖ ≤ 1)
    {γ : ℝ} (hγ : 0 < γ) :
    ((1 : E →L[ℝ] E) + γ • (1 - S)).comp (displacementResolventCLM S γ) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_one_add_smul_one_sub hS hγ)

/-- Left-inverse identity `(displacementResolventCLM S γ).comp (1 + γ • (1 - S)) = 1`. -/
theorem displacementResolventCLM_comp_one_add_smul_one_sub {S : E →L[ℝ] E} (hS : ‖S‖ ≤ 1)
    {γ : ℝ} (hγ : 0 < γ) :
    (displacementResolventCLM S γ).comp ((1 : E →L[ℝ] E) + γ • (1 - S)) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_one_add_smul_one_sub hS hγ)

/-- **Neumann series expansion**: for $\|S\| \le 1$ and $\gamma > 0$ on a real Banach space,
$\sum_{k=0}^\infty \frac{\gamma^k}{(1 + \gamma)^{k+1}} S^k$ converges in operator norm to
`displacementResolventCLM S γ`. -/
theorem hasSum_displacementResolventCLM {S : E →L[ℝ] E} (hS : ‖S‖ ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    HasSum (fun k : ℕ ↦ (γ ^ k / (1 + γ) ^ (k + 1)) • S ^ k) (displacementResolventCLM S γ) := by
  have h1γ : 0 < 1 + γ := by linarith
  let T : E →L[ℝ] E := (γ / (1 + γ)) • S
  have hT : ‖T‖ < 1 := norm_div_one_add_smul_lt_one hS hγ
  have hsumT : HasSum (fun k : ℕ ↦ T ^ k) (Ring.inverse (1 - T)) := by
    rw [NormedRing.inverse_one_sub T hT]; exact (summable_geometric_of_norm_lt_one hT).hasSum
  have hinv_eq : displacementResolventCLM S γ = (1 + γ)⁻¹ • Ring.inverse (1 - T) := by
    have hunit := isUnit_one_add_smul_one_sub hS hγ
    have hmul : ((1 : E →L[ℝ] E) + γ • (1 - S)) * ((1 + γ)⁻¹ • Ring.inverse (1 - T)) = 1 := by
      rw [one_add_smul_one_sub_eq_smul_sub S hγ, smul_mul_smul_comm, mul_inv_cancel₀ h1γ.ne',
        one_smul, Ring.mul_inverse_cancel (1 - T) (Units.oneSub T hT).isUnit]
    exact hunit.mul_left_cancel ((Ring.mul_inverse_cancel _ hunit).trans hmul.symm)
  rw [hinv_eq]
  refine (hsumT.const_smul (1 + γ)⁻¹).congr_fun fun k ↦ ?_
  dsimp only [T]; rw [smul_pow, smul_smul, div_pow, pow_succ, inv_mul_eq_div, div_div]

/-- `tsum` form of the Neumann series expansion of `displacementResolventCLM S γ`. -/
theorem displacementResolventCLM_eq_tsum {S : E →L[ℝ] E} (hS : ‖S‖ ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    displacementResolventCLM S γ = ∑' k : ℕ, (γ ^ k / (1 + γ) ^ (k + 1)) • S ^ k :=
  (hasSum_displacementResolventCLM hS hγ).tsum_eq.symm

end DisplacementResolventNormed

section DisplacementResolventHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For nonexpansive linear $S : H \to_L H$ ($\|S\| \le 1$), `ofFun (1 - S)` is maximally monotone.
-/
theorem isMaximalMonotone_ofFun_one_sub {S : H →L[ℝ] H} (hS : ‖S‖ ≤ 1) :
    IsMaximalMonotone (ofFun ((1 : H →L[ℝ] H) - S)) := by
  refine isMaximalMonotone_ofFun_continuousLinearMap fun x ↦ ?_
  simp only [sub_apply, one_apply_eq_self, inner_sub_right, real_inner_self_eq_norm_sq, sub_nonneg]
  calc ⟪x, S x⟫_ℝ ≤ ‖x‖ * ‖S x‖ := real_inner_le_norm x (S x)
    _ ≤ ‖x‖ * (‖S‖ * ‖x‖) := mul_le_mul_of_nonneg_left (S.le_opNorm x) (norm_nonneg x)
    _ ≤ ‖x‖ * (1 * ‖x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS (norm_nonneg x)) (norm_nonneg x)
    _ = ‖x‖ ^ 2 := by ring

/-- On a real Hilbert space, `resolvent (ofFun (1 - S)) γ` agrees with `displacementResolventCLM`
for $\|S\| \le 1$ and $\gamma > 0$. -/
theorem resolvent_ofFun_one_sub_eq [CompleteSpace H] {S : H →L[ℝ] H} (hS : ‖S‖ ≤ 1)
    {γ : ℝ} (hγ : 0 < γ) (x : H) :
    resolvent (ofFun ((1 : H →L[ℝ] H) - S)) γ x = displacementResolventCLM S γ x := by
  symm; rw [(isMaximalMonotone_ofFun_one_sub hS).eq_resolvent_iff hγ]
  refine ⟨((1 : H →L[ℝ] H) - S) (displacementResolventCLM S γ x), rfl, ?_⟩
  have hcomp := congrArg (fun L : H →L[ℝ] H ↦ L x)
    (one_add_smul_one_sub_comp_displacementResolventCLM hS hγ)
  simpa only [ContinuousLinearMap.comp_apply, add_apply, one_apply_eq_self, smul_apply] using hcomp

end DisplacementResolventHilbert

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The identity operator `ofFun id` is $1$-strongly monotone on any real inner product space. -/
theorem isSetStronglyMonotone_ofFun_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : IsSetStronglyMonotone (1 : ℝ) (ofFun (id : H → H)) := by
  rw [isSetStronglyMonotone_ofFun_iff, isStronglyMonotoneOperator_iff]; intro x y; simp

/-- On a nontrivial real inner product space, `ofFun 0` is not $\mu$-strongly monotone ($\mu > 0$).
-/
theorem not_isSetStronglyMonotone_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {μ : ℝ} (hμ : 0 < μ) :
    ¬ IsSetStronglyMonotone μ (ofFun (0 : H → H)) := by
  intro h; obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hineq := h (x := v) (y := 0) (u := 0) (v := 0) rfl rfl
  simp only [sub_zero, sub_self, inner_zero_right] at hineq
  linarith [mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hv))]

/-- Nontrivial positive witness for `IsSetStronglyMonotone`. -/
theorem exists_nontrivial_isSetStronglyMonotone (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (μ : ℝ) (A : H → Set H), 0 < μ ∧ (∃ x : H, x ≠ 0 ∧ x ∈ A x) ∧
      IsSetStronglyMonotone μ A :=
  let ⟨v, hv⟩ := exists_ne (0 : H)
  ⟨1, ofFun id, zero_lt_one, ⟨v, hv, rfl⟩, isSetStronglyMonotone_ofFun_id⟩

/-- Nontrivial sharpness witness separating `IsSetMonotone` from `IsSetStronglyMonotone`. -/
theorem exists_nontrivial_isSetMonotone_not_isSetStronglyMonotone (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ A : H → Set H, (graph A).Nonempty ∧ IsSetMonotone A ∧
      ∀ μ : ℝ, 0 < μ → ¬ IsSetStronglyMonotone μ A :=
  ⟨ofFun 0, ⟨(0, 0), rfl⟩, isMaximalMonotone_zero.isSetMonotone,
    fun _ hμ ↦ not_isSetStronglyMonotone_zero hμ⟩

/-- Nontrivial positive witness of a strictly contractive resolvent (`ofFun id` at $\gamma = 1$). -/
theorem exists_nontrivial_contractingWith_resolvent (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (A : H → Set H) (K : ℝ≥0) (x : H), x ≠ 0 ∧ x ∈ A x ∧
      IsMaximalMonotone A ∧ ContractingWith K (resolvent A 1) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact ⟨ofFun id, ⟨(1 + (1 : ℝ) * 1)⁻¹, inv_nonneg.mpr (by norm_num)⟩, v, hv, rfl,
    isMaximalMonotone_ofFun_id,
    isMaximalMonotone_ofFun_id.contractingWith_resolvent_of_isSetStronglyMonotone
      zero_lt_one zero_lt_one isSetStronglyMonotone_ofFun_id⟩

/-- Nontrivial negative witness of a maximally monotone operator (`ofFun 0`, with
$\mathrm{zer}(A) = H$) whose resolvent is not a contraction for any $K$ at any $\gamma > 0$. -/
theorem exists_nontrivial_not_contractingWith_resolvent (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ A : H → Set H, IsMaximalMonotone A ∧ zeroSet A = Set.univ ∧
      ∀ γ : ℝ, 0 < γ → ∀ K : ℝ≥0, ¬ ContractingWith K (resolvent A γ) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact ⟨ofFun 0, isMaximalMonotone_zero, by simp, fun γ hγ ↦
    isMaximalMonotone_zero.not_contractingWith_resolvent_of_two_zeros hγ hv.symm
      (by simp) (by simp)⟩

end Witnesses

end MonotoneOperator
