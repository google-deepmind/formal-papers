module

public import PaperLib.Optimization.MonotoneOperator.Fitzpatrick
public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Baire.CompleteMetrizable
import PaperLib.Optimization.GameTheory.InverseVariationalInequality
import PaperLib.Optimization.MonotoneOperator.Perturbation
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Metric-Preconditioned Resolvents and Adjoint-Composition Maximal Monotonicity

This module develops metric-preconditioned resolvents $J^E_{\mathcal{F}} := (E + \mathcal{F})^{-1}$
on real Hilbert spaces and Pennanen's maximal monotonicity theorem for adjoint compositions
$C^* \circ \mathcal{B} \circ C$:

1. **Metric-preconditioned resolvents (`metricResolvent`)**: for a maximally monotone operator
   $\mathcal{F} : H \to \mathcal{P}(H)$ and a strongly monotone bounded linear operator
   $E : H \to_L H$ ($\langle x, E x \rangle \ge c \|x\|^2$, $c > 0$), reduction to
   `precondResolvent` yields unique existence of $y = J^E_{\mathcal{F}}(x)$ characterized by
   $x - E y \in \mathcal{F}(y)$, together with $c^{-1}$-Lipschitz continuity and identification
   $J^{\mathrm{Id}_H}_{\mathcal{F}} = J_{\mathcal{F}}$.
2. **Adjoint-composition maximal monotonicity (`adjointCompOp`)**: for a maximally monotone
   operator $\mathcal{B} : H_2 \to \mathcal{P}(H_2)$ and a bounded linear operator
   $C : H_1 \to_L H_2$ satisfying $0 \in \mathrm{ri}(\mathrm{rge}(C) - \mathrm{dom}(\mathcal{B}))$
   in the closed affine hull (`closedRelInterior`, or `intrinsicInterior ℝ` when $H_2$ is
   finite-dimensional), the composition $C^* \circ \mathcal{B} \circ C$ is maximally monotone via
   Yosida regularization, Baire category uniform bounding, and Minty's criterion.
3. **Non-vacuity and sharpness witnesses**: scalar scaling identity
   $J^{\gamma \mathrm{Id}}_{\mathcal{F}} = J_{\gamma^{-1}\mathcal{F}} \circ \gamma^{-1}\mathrm{Id}$
   and a planar tangent-disk witness showing maximal monotonicity of $C^* \circ \mathcal{B} \circ C$
   fails when $0 \notin \mathrm{ri}(\mathrm{rge}(C) - \mathrm{dom}(\mathcal{B}))$.

## Main declarations

- Metric-preconditioned resolvents: `metricResolvent`, `metricResolvent_def`,
  `metricResolvent_eq_zero_of_not_exists`, `metricResolvent_spec_of_exists`,
  `precondResolvent_one_eq_metricResolvent`, `metricResolvent_eq_precondResolvent_of_eq`,
  `IsMaximalMonotone.existsUnique_metricResolvent_mem`,
  `IsMaximalMonotone.metricResolvent_spec`, `IsMaximalMonotone.eq_metricResolvent_iff`,
  `IsMaximalMonotone.norm_metricResolvent_sub_le`,
  `IsMaximalMonotone.lipschitzWith_metricResolvent`, `metricResolvent_id_eq_resolvent_one`.
- Adjoint-composition maximal monotonicity: `adjointCompOp`, `adjointCompOp_def`,
  `mem_adjointCompOp_iff`, `isSetMonotone_adjointCompOp`, `IsMaximalMonotone.adjointCompOp`,
  `IsMaximalMonotone.adjointCompOp_of_finiteDimensional`.
- Witnesses: `metricResolvent_smul_id_eq_resolvent`,
  `not_isMaximalMonotone_adjointCompOp_tangentDisk`.

## References

* Teemu Pennanen, *Dualization of Generalized Equations of Maximal Monotone Type*, SIAM Journal on
  Optimization (2000), doi:10.1137/s1052623498340448.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., Springer, Cham, 2017, doi:10.1007/978-3-319-48311-5.
* R. Tyrrell Rockafellar and Roger J.-B. Wets, *Variational Analysis*, Springer-Verlag, Berlin,
  1998, doi:10.1007/978-3-642-02431-3.
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal Pointwise

namespace MonotoneOperator

/-! ### Metric-Preconditioned Resolvents -/

section MetricResolventDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The $E$-preconditioned resolvent $J^E_{\mathcal{F}} := (E + \mathcal{F})^{-1}$ of a
set-valued operator $\mathcal{F} : H \to \mathcal{P}(H)$ with respect to a bounded linear operator
$E : H \to_L H$, returning $y \in H$ with $x - E y \in \mathcal{F}(y)$ when one exists (and $0$
otherwise). -/
@[expose] noncomputable def metricResolvent (E : H →L[ℝ] H) (A : H → Set H) (x : H) : H := by
  classical
  exact if h : ∃ y : H, x - E y ∈ A y then Classical.choose h else 0

/-- Definitional unfolding of `MonotoneOperator.metricResolvent`. -/
theorem metricResolvent_def (E : H →L[ℝ] H) (A : H → Set H) (x : H) :
    metricResolvent E A x = by
      classical
      exact if h : ∃ y : H, x - E y ∈ A y then Classical.choose h else 0 :=
  rfl

/-- Default value of `MonotoneOperator.metricResolvent` outside $\mathrm{rge}(E + \mathcal{F})$. -/
theorem metricResolvent_eq_zero_of_not_exists {E : H →L[ℝ] H} {A : H → Set H} {x : H}
    (h : ¬ ∃ y : H, x - E y ∈ A y) : metricResolvent E A x = 0 := by
  classical
  simpa only [metricResolvent_def] using dite_eq_right_iff.mpr fun hx ↦ False.elim (h hx)

/-- Witness property of `MonotoneOperator.metricResolvent` on $\mathrm{rge}(E + \mathcal{F})$. -/
theorem metricResolvent_spec_of_exists {E : H →L[ℝ] H} {A : H → Set H} {x : H}
    (h : ∃ y : H, x - E y ∈ A y) : x - E (metricResolvent E A x) ∈ A (metricResolvent E A x) := by
  classical
  have hdef : metricResolvent E A x = Classical.choose h := by
    rw [metricResolvent_def]
    split_ifs
    rfl
  rw [hdef]
  exact Classical.choose_spec h

/-- Bridge between `precondResolvent` (with $\sigma = 1$) and `metricResolvent`:
$P_{A}^E(z) = J_A^E(E z)$. -/
theorem precondResolvent_one_eq_metricResolvent (E : H →L[ℝ] H) (A : H → Set H) (z : H) :
    precondResolvent E A 1 z = metricResolvent E A (E z) := by
  classical
  have heqv : ∀ w : H, (1 / 1 : ℝ) • E (z - w) ∈ A w ↔ E z - E w ∈ A w := fun w ↦ by
    simp only [one_div, inv_one, one_smul, map_sub]
  by_cases h : ∃ w : H, (1 / 1 : ℝ) • E (z - w) ∈ A w
  · have h' : ∃ w : H, E z - E w ∈ A w := let ⟨w, hw⟩ := h; ⟨w, (heqv w).mp hw⟩
    simp only [precondResolvent_def, metricResolvent_def, h', ↓reduceDIte,
      funext fun w ↦ propext (heqv w)]
  · rw [precondResolvent_eq_zero_of_not_exists h,
      metricResolvent_eq_zero_of_not_exists fun ⟨w, hw⟩ ↦ h ⟨w, (heqv w).mpr hw⟩]

/-- Whenever $E z = x$, `metricResolvent E A x = precondResolvent E A 1 z`. -/
theorem metricResolvent_eq_precondResolvent_of_eq {E : H →L[ℝ] H} (A : H → Set H) {x z : H}
    (hz : E z = x) : metricResolvent E A x = precondResolvent E A 1 z :=
  hz ▸ (precondResolvent_one_eq_metricResolvent E A z).symm

/-- For $E = \mathrm{Id}_H$, the metric-preconditioned resolvent coincides with the unit-step
resolvent $J_{\mathcal{F}}$. -/
theorem metricResolvent_id_eq_resolvent_one (A : H → Set H) :
    metricResolvent (ContinuousLinearMap.id ℝ H) A = resolvent A 1 := by
  funext z
  simpa using (precondResolvent_one_eq_metricResolvent (ContinuousLinearMap.id ℝ H) A z).symm.trans
    (congrFun (precondResolvent_id_one_eq_resolvent_one A) z)

end MetricResolventDefs

section MetricResolventHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Unique existence for $E$-preconditioned resolvents**: if $\mathcal{F} : H \to \mathcal{P}(H)$
is maximally monotone and $E : H \to_L H$ satisfies $\langle y, E y \rangle \ge c \|y\|^2$ with
$c > 0$, then for every $x \in H$ there exists a unique $y \in H$ such that
$x - E y \in \mathcal{F}(y)$. -/
theorem IsMaximalMonotone.existsUnique_metricResolvent_mem {A : H → Set H}
    (hA : IsMaximalMonotone A) {E : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hE : ∀ y : H, c * ‖y‖ ^ 2 ≤ ⟪y, E y⟫_ℝ) (x : H) :
    ∃! y : H, x - E y ∈ A y := by
  obtain ⟨z, rfl⟩ := (bijective_of_coercive hc hE).2 x
  simpa only [one_div, inv_one, one_smul, map_sub] using
    hA.existsUnique_precondResolvent_mem_of_coercive hc hE zero_lt_one z

/-- Defining inclusion $x - E(J^E_{\mathcal{F}}(x)) \in \mathcal{F}(J^E_{\mathcal{F}}(x))$ for
maximally monotone $\mathcal{F}$ and positive definite $E$. -/
theorem IsMaximalMonotone.metricResolvent_spec {A : H → Set H} (hA : IsMaximalMonotone A)
    {E : H →L[ℝ] H} {c : ℝ} (hc : 0 < c) (hE : ∀ y : H, c * ‖y‖ ^ 2 ≤ ⟪y, E y⟫_ℝ) (x : H) :
    x - E (metricResolvent E A x) ∈ A (metricResolvent E A x) :=
  metricResolvent_spec_of_exists (hA.existsUnique_metricResolvent_mem hc hE x).exists

/-- Equivalence $y = J^E_{\mathcal{F}}(x) \iff x - E y \in \mathcal{F}(y)$ for maximally monotone
$\mathcal{F}$ and positive definite $E$. -/
theorem IsMaximalMonotone.eq_metricResolvent_iff {A : H → Set H} (hA : IsMaximalMonotone A)
    {E : H →L[ℝ] H} {c : ℝ} (hc : 0 < c) (hE : ∀ y : H, c * ‖y‖ ^ 2 ≤ ⟪y, E y⟫_ℝ) {x y : H} :
    y = metricResolvent E A x ↔ x - E y ∈ A y := by
  obtain ⟨y₀, hy₀, huniq⟩ := hA.existsUnique_metricResolvent_mem hc hE x
  have hres_eq : metricResolvent E A x = y₀ :=
    huniq (metricResolvent E A x) (hA.metricResolvent_spec hc hE x)
  rw [hres_eq]
  exact ⟨fun h ↦ h ▸ hy₀, fun h ↦ huniq y h⟩

/-- Norm Lipschitz bound
$\|J^E_{\mathcal{F}}(x_1) - J^E_{\mathcal{F}}(x_2)\| \le c^{-1} \|x_1 - x_2\|$
when $\langle y, E y \rangle \ge c \|y\|^2$ ($c > 0$). -/
theorem IsMaximalMonotone.norm_metricResolvent_sub_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {E : H →L[ℝ] H} {c : ℝ} (hc : 0 < c) (hE : ∀ y : H, c * ‖y‖ ^ 2 ≤ ⟪y, E y⟫_ℝ)
    (x₁ x₂ : H) :
    ‖metricResolvent E A x₁ - metricResolvent E A x₂‖ ≤ c⁻¹ * ‖x₁ - x₂‖ := by
  obtain ⟨z₁, rfl⟩ := (bijective_of_coercive hc hE).2 x₁
  obtain ⟨z₂, rfl⟩ := (bijective_of_coercive hc hE).2 x₂
  simpa only [← precondResolvent_one_eq_metricResolvent] using
    hA.norm_precondResolvent_sub_le_of_coercive hc hE zero_lt_one z₁ z₂

/-- $J^E_{\mathcal{F}}$ is $c^{-1}$-Lipschitz continuous (`LipschitzWith`). -/
theorem IsMaximalMonotone.lipschitzWith_metricResolvent {A : H → Set H} (hA : IsMaximalMonotone A)
    {E : H →L[ℝ] H} {c : ℝ} (hc : 0 < c) (hE : ∀ y : H, c * ‖y‖ ^ 2 ≤ ⟪y, E y⟫_ℝ) :
    LipschitzWith (Real.toNNReal c⁻¹) (metricResolvent E A) :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le)]
    exact hA.norm_metricResolvent_sub_le hc hE x₁ x₂

end MetricResolventHilbert

/-! ### Adjoint-Composition Maximal Monotonicity (Pennanen's Theorem) -/

section AdjointComposition

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The adjoint composition $(C^* \circ \mathcal{B} \circ C)(x) :=
\{ C^* v \mid v \in \mathcal{B}(Cx) \}$ for $C : H_1 \to_L H_2$ and
$\mathcal{B} : H_2 \to \mathcal{P}(H_2)$. -/
@[expose] noncomputable def adjointCompOp (C : H₁ →L[ℝ] H₂) (B : H₂ → Set H₂) (x : H₁) :
    Set H₁ :=
  (ContinuousLinearMap.adjoint C) '' B (C x)

/-- Definitional unfolding of `MonotoneOperator.adjointCompOp`. -/
theorem adjointCompOp_def (C : H₁ →L[ℝ] H₂) (B : H₂ → Set H₂) (x : H₁) :
    adjointCompOp C B x = (ContinuousLinearMap.adjoint C) '' B (C x) :=
  rfl

/-- Membership characterization for `MonotoneOperator.adjointCompOp`. -/
@[simp, grind =]
theorem mem_adjointCompOp_iff {C : H₁ →L[ℝ] H₂} {B : H₂ → Set H₂} {x u : H₁} :
    u ∈ adjointCompOp C B x ↔ ∃ v ∈ B (C x), ContinuousLinearMap.adjoint C v = u :=
  Iff.rfl

/-- Adjoint composition preserves set-valued monotonicity. -/
theorem isSetMonotone_adjointCompOp (C : H₁ →L[ℝ] H₂) {B : H₂ → Set H₂}
    (hB : IsSetMonotone B) : IsSetMonotone (adjointCompOp C B) := by
  rintro x₁ x₂ u₁ u₂ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
  rw [← map_sub, ContinuousLinearMap.adjoint_inner_right, map_sub]
  exact hB hv₁ hv₂

private lemma exists_yosida_adjointComp_sol {C : H₁ →L[ℝ] H₂} {B : H₂ → Set H₂}
    (hB : IsMaximalMonotone B) {ε : ℝ} (hε : 0 < ε) (z : H₁) :
    ∃ x : H₁, x + ContinuousLinearMap.adjoint C (yosidaApprox B ε (C x)) = z := by
  let T : H₁ → H₁ := fun x ↦ ContinuousLinearMap.adjoint C (yosidaApprox B ε (C x))
  have hT_mono : IsMonotoneOperator T := fun x₁ x₂ ↦ by
    dsimp [T]
    rw [← map_sub, ContinuousLinearMap.adjoint_inner_left, map_sub]
    exact (hB.isCocoercive_yosidaApprox hε).isMonotoneOperator hε.le (C x₁) (C x₂)
  let K : ℝ≥0 := ⟨‖ContinuousLinearMap.adjoint C‖ * ε⁻¹ * ‖C‖, by positivity⟩
  have hT_lip : LipschitzWith K T := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    dsimp [T, K]
    rw [← map_sub]
    have hyos : ‖yosidaApprox B ε (C x₁) - yosidaApprox B ε (C x₂)‖ ≤ ε⁻¹ * ‖C x₁ - C x₂‖ := by
      have hd := (hB.lipschitzWith_yosidaApprox hε).dist_le_mul (C x₁) (C x₂)
      rw [dist_eq_norm, dist_eq_norm] at hd
      exact hd
    calc ‖ContinuousLinearMap.adjoint C (yosidaApprox B ε (C x₁) - yosidaApprox B ε (C x₂))‖
        ≤ ‖ContinuousLinearMap.adjoint C‖ *
            ‖yosidaApprox B ε (C x₁) - yosidaApprox B ε (C x₂)‖ :=
          (ContinuousLinearMap.adjoint C).le_opNorm _
      _ ≤ ‖ContinuousLinearMap.adjoint C‖ * (ε⁻¹ * ‖C x₁ - C x₂‖) :=
          mul_le_mul_of_nonneg_left hyos (norm_nonneg _)
      _ ≤ ‖ContinuousLinearMap.adjoint C‖ * (ε⁻¹ * (‖C‖ * ‖x₁ - x₂‖)) := by
          rw [← map_sub]
          gcongr
          exact C.le_opNorm (x₁ - x₂)
      _ = ‖ContinuousLinearMap.adjoint C‖ * ε⁻¹ * ‖C‖ * ‖x₁ - x₂‖ := by ring
  have hT_max : IsMaximalMonotone (ofFun T) := by
    have h0 := (isMaximalMonotone_zero (H := H₁)).add_ofFun_of_lipschitzWith hT_mono hT_lip
    simpa [opAdd_ofFun] using h0
  obtain ⟨x, hx⟩ := hT_max.surjective_id_add z
  rw [mem_ofFun_iff] at hx
  change z - x = T x at hx
  exact ⟨x, add_eq_of_eq_sub' hx.symm⟩

private lemma master_adjointComp_ineq {C : H₁ →L[ℝ] H₂} {B : H₂ → Set H₂}
    (hB : IsMaximalMonotone B) {ε : ℝ} (hε : 0 < ε) {z x : H₁}
    (hx : x + ContinuousLinearMap.adjoint C (yosidaApprox B ε (C x)) = z)
    {y : H₂} {a : H₁} {b q : H₂} (hy : y = C a - b) (hq : q ∈ B b) :
    ‖x‖ ^ 2 + ε * ‖yosidaApprox B ε (C x)‖ ^ 2 ≤
      ⟪y, yosidaApprox B ε (C x)⟫_ℝ + ⟪x, z + a⟫_ℝ - ⟪a, z⟫_ℝ -
        ⟪C (x - a), q⟫_ℝ - ⟪y, q⟫_ℝ + ε * ⟪yosidaApprox B ε (C x), q⟫_ℝ := by
  set v := yosidaApprox B ε (C x)
  set w := resolvent B ε (C x)
  have hv_mem : v ∈ B w := hB.sub_resolvent_mem hε (C x)
  have hw_eq : C x - w = ε • v := by
    change C x - w = ε • (ε⁻¹ • (C x - w))
    rw [smul_inv_smul₀ hε.ne']
  have hCadj : ContinuousLinearMap.adjoint C v = z - x := eq_sub_of_add_eq' hx
  have hmono : 0 ≤ ⟪w - b, v - q⟫_ℝ := hB.isSetMonotone hv_mem hq
  have hwb : w - b = C (x - a) + y - ε • v := by
    have hw' : w = C x - ε • v := eq_sub_of_add_eq (by rw [add_comm, ← hw_eq]; abel)
    rw [hw', hy, map_sub]
    abel
  have hCxv : ⟪C (x - a), v⟫_ℝ = -‖x‖ ^ 2 + ⟪x, z + a⟫_ℝ - ⟪a, z⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hCadj, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, inner_add_right, real_inner_comm a x]
    ring
  rw [hwb, inner_sub_right, inner_sub_left, inner_add_left, inner_sub_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, hCxv, real_inner_self_eq_norm_sq] at hmono
  linarith

private lemma quad_bound_of_le {x v α β γ : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hquad : x ^ 2 + v ^ 2 ≤ α * x + β * v + γ) :
    x ≤ α + β + Real.sqrt γ + 1 ∧ v ≤ α + β + Real.sqrt γ + 1 := by
  have hsr_nn : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  have hsr_sq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ
  constructor
  · by_contra hgt
    push Not at hgt
    have h1 : β ^ 2 + γ + 1 ≤ x * (x - α) := by
      have hxa : α + β + Real.sqrt γ + 1 ≤ x := hgt.le
      have hxb : β + Real.sqrt γ + 1 ≤ x - α := by linarith
      nlinarith
    nlinarith [sq_nonneg (v - β)]
  · by_contra hgt
    push Not at hgt
    have h1 : α ^ 2 + γ + 1 ≤ v * (v - β) := by
      have hvb : α + β + Real.sqrt γ + 1 ≤ v := hgt.le
      have hva : α + Real.sqrt γ + 1 ≤ v - β := by linarith
      nlinarith
    nlinarith [sq_nonneg (x - α)]

private lemma baire_adjointComp_bound {V : Submodule ℝ H₂} (hV_closed : IsClosed (V : Set H₂))
    {v : ℕ → H₂} {r : ℝ} (hr : 0 < r)
    (hcover : ∀ w : V, ‖w‖ < r → ∃ n : ℕ, ∀ k : ℕ, ⟪(w : H₂), v k⟫_ℝ ≤ (n : ℝ)) :
    ∃ δ > 0, ∃ K : ℝ, ∀ w : V, ‖w‖ ≤ δ → ∀ k : ℕ, ⟪(w : H₂), v k⟫_ℝ ≤ K := by
  have : CompleteSpace V := hV_closed.completeSpace_coe
  let F : ℕ → Set V := fun n ↦ {w : V | ∀ k : ℕ, ⟪(w : H₂), v k⟫_ℝ ≤ (n : ℝ)}
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦ by
    have heq : F n = ⋂ k : ℕ, {w : V | ⟪(w : H₂), v k⟫_ℝ ≤ (n : ℝ)} := by
      ext w
      simp [F]
    rw [heq]
    exact isClosed_iInter fun k ↦
      isClosed_le (continuous_subtypeVal.inner continuous_const) continuous_const
  let C : ℕ → Set V := fun n ↦ F n ∩ Metric.closedBall (0 : V) (r / 2)
  have hC_int : ∃ n₀ : ℕ, (interior (C n₀)).Nonempty := by
    by_contra hnone
    push Not at hnone
    have hd_inter := dense_iInter_of_isOpen_nat (f := fun n ↦ (C n)ᶜ)
      (fun n ↦ ((hF_closed n).inter Metric.isClosed_closedBall).isOpen_compl)
      (fun n x ↦ by rw [closure_compl, hnone n]; exact Set.notMem_empty x)
    obtain ⟨w, hw_ball, hw_inter⟩ := hd_inter.inter_open_nonempty
      (Metric.ball (0 : V) (r / 2)) Metric.isOpen_ball ⟨0, Metric.mem_ball_self (by positivity)⟩
    have hw_lt : ‖w‖ < r := by
      have : ‖w‖ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
      linarith
    obtain ⟨n, hn⟩ := hcover w hw_lt
    exact (mem_iInter.mp hw_inter n) ⟨hn, Metric.ball_subset_closedBall hw_ball⟩
  obtain ⟨n₀, w₀, hw₀_int⟩ := hC_int
  have hw₀_norm : ‖w₀‖ ≤ r / 2 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using (interior_subset hw₀_int).2
  obtain ⟨n₁, hn₁⟩ := hcover (-w₀) (by rw [norm_neg]; linarith)
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp <|
    mem_interior_iff_mem_nhds.mp (interior_mono inter_subset_left hw₀_int)
  refine ⟨ρ / 4, by positivity, ((n₀ : ℝ) + (n₁ : ℝ)) / 2, fun w hw k ↦ ?_⟩
  have hw2 : w₀ + (2 : ℝ) • w ∈ Metric.ball w₀ ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have h1 := hρ_ball hw2 k
  have h2 := hn₁ k
  have halg : (w : H₂) = (1 / 2 : ℝ) •
      ((((w₀ + (2 : ℝ) • w : V) : H₂)) + (((-w₀ : V) : H₂))) := by
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_neg]
    module
  rw [halg, real_inner_smul_left, inner_add_left]
  linarith

/-- **Pennanen's composition maximal monotonicity theorem**: if
$\mathcal{B} : H_2 \to \mathcal{P}(H_2)$ is maximally monotone, $C : H_1 \to_L H_2$ is bounded
linear, and $0 \in \mathrm{closedRelInterior}(\mathrm{rge}(C) - \mathrm{dom}(\mathcal{B}))$, then
$C^* \circ \mathcal{B} \circ C$ is maximally monotone. -/
theorem IsMaximalMonotone.adjointCompOp {B : H₂ → Set H₂} (hB : IsMaximalMonotone B)
    (C : H₁ →L[ℝ] H₂) (hqual : (0 : H₂) ∈ closedRelInterior (Set.range C - effectiveDomain B)) :
    IsMaximalMonotone (MonotoneOperator.adjointCompOp C B) := by
  refine (isSetMonotone_adjointCompOp C hB.isSetMonotone).isMaximalMonotone_of_surjective_id_add
    fun z ↦ ?_
  set S : Set H₂ := Set.range C - effectiveDomain B
  have h0S : (0 : H₂) ∈ S := closedRelInterior_subset S hqual
  obtain ⟨_, ⟨a₀, rfl⟩, b₀, ⟨q₀, hq₀⟩, hb₀_eq⟩ := h0S
  have hb₀ : b₀ = C a₀ := (sub_eq_zero.mp hb₀_eq).symm
  let V₀ : Submodule ℝ H₂ := Submodule.span ℝ S
  let V : Submodule ℝ H₂ := V₀.topologicalClosure
  have haff_V : closure (affineSpan ℝ S : Set H₂) = (V : Set H₂) := by
    have haff : (affineSpan ℝ S : Set H₂) = (V₀ : Set H₂) := by
      ext w
      change w ∈ affineSpan ℝ S ↔ w ∈ V₀
      refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · let K : AffineSubspace ℝ H₂ := AffineSubspace.mk' 0 V₀
        have hSK : S ⊆ (K : Set H₂) := fun u hu ↦ by
          change u - 0 ∈ V₀
          rw [sub_zero]
          exact Submodule.subset_span hu
        simpa [K] using (affineSpan_le.mpr hSK) hw
      · have h0_aff : (0 : H₂) ∈ affineSpan ℝ S :=
          subset_affineSpan ℝ S ⟨C a₀, ⟨a₀, rfl⟩, b₀, ⟨q₀, hq₀⟩, hb₀_eq⟩
        have hsub : V₀ ≤ (affineSpan ℝ S).direction := Submodule.span_le.mpr fun u hu ↦ by
          simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hu) h0_aff
        simpa using AffineSubspace.vadd_mem_of_mem_direction (hsub hw) h0_aff
    rw [haff]
    exact Submodule.topologicalClosure_coe V₀
  obtain ⟨_, r, hr, hball_S⟩ := mem_closedRelInterior_iff_exists_ball.mp hqual
  rw [haff_V] at hball_S
  let eps : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have heps_pos : ∀ k : ℕ, 0 < eps k := fun k ↦ by positivity
  have heps_le : ∀ k : ℕ, eps k ≤ 1 := fun k ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  choose xs hxs using fun k : ℕ ↦ exists_yosida_adjointComp_sol hB (heps_pos k) z
  let vs : ℕ → H₂ := fun k ↦ yosidaApprox B (eps k) (C (xs k))
  let ws : ℕ → H₂ := fun k ↦ resolvent B (eps k) (C (xs k))
  let α₀ : ℝ := ‖z + a₀‖ + ‖C‖ * ‖q₀‖
  let β₀ : ℝ := ‖q₀‖
  let γ₀ : ℝ := ‖a₀‖ * ‖z‖ + ‖C a₀‖ * ‖q₀‖
  let Mx : ℝ := α₀ + β₀ + Real.sqrt γ₀ + 1
  let Mv : ℝ := α₀ + β₀ + Real.sqrt γ₀ + 1
  have h0_repr : (0 : H₂) = C a₀ - b₀ := hb₀_eq.symm
  have hbdd_xv : ∀ k : ℕ, ‖xs k‖ ≤ Mx ∧ Real.sqrt (eps k) * ‖vs k‖ ≤ Mv := fun k ↦ by
    have hm := master_adjointComp_ineq hB (heps_pos k) (hxs k) h0_repr hq₀
    rw [inner_zero_left, inner_zero_left, zero_add, sub_zero] at hm
    have h1 : ⟪xs k, z + a₀⟫_ℝ ≤ ‖xs k‖ * ‖z + a₀‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have h2 : -⟪a₀, z⟫_ℝ ≤ ‖a₀‖ * ‖z‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h3 : -⟪C (xs k - a₀), q₀⟫_ℝ ≤ ‖C‖ * ‖q₀‖ * ‖xs k‖ + ‖C a₀‖ * ‖q₀‖ := by
      rw [map_sub, inner_sub_left]
      have ha : -⟪C (xs k), q₀⟫_ℝ ≤ ‖C‖ * ‖q₀‖ * ‖xs k‖ := by
        have := (neg_le_abs _).trans (abs_real_inner_le_norm (C (xs k)) q₀)
        nlinarith [C.le_opNorm (xs k), norm_nonneg q₀]
      have hb : ⟪C a₀, q₀⟫_ℝ ≤ ‖C a₀‖ * ‖q₀‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      linarith
    have h4 : eps k * ⟪vs k, q₀⟫_ℝ ≤ β₀ * (Real.sqrt (eps k) * ‖vs k‖) := by
      have hi : ⟪vs k, q₀⟫_ℝ ≤ ‖vs k‖ * ‖q₀‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have hsq : eps k = Real.sqrt (eps k) * Real.sqrt (eps k) :=
        (Real.mul_self_sqrt (heps_pos k).le).symm
      have hsr_le : Real.sqrt (eps k) ≤ 1 := Real.sqrt_le_one.mpr (heps_le k)
      calc eps k * ⟪vs k, q₀⟫_ℝ
          ≤ eps k * (‖vs k‖ * ‖q₀‖) := mul_le_mul_of_nonneg_left hi (heps_pos k).le
        _ = Real.sqrt (eps k) * (‖q₀‖ * (Real.sqrt (eps k) * ‖vs k‖)) := by
            conv_lhs => rw [hsq]
            ring
        _ ≤ 1 * (‖q₀‖ * (Real.sqrt (eps k) * ‖vs k‖)) :=
            mul_le_mul_of_nonneg_right hsr_le (by positivity)
        _ = β₀ * (Real.sqrt (eps k) * ‖vs k‖) := by ring
    have heps_sq : eps k * ‖vs k‖ ^ 2 = (Real.sqrt (eps k) * ‖vs k‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (heps_pos k).le]
    have hquad : ‖xs k‖ ^ 2 + (Real.sqrt (eps k) * ‖vs k‖) ^ 2 ≤
        α₀ * ‖xs k‖ + β₀ * (Real.sqrt (eps k) * ‖vs k‖) + γ₀ := by
      dsimp [α₀, β₀, γ₀]
      nlinarith
    exact quad_bound_of_le (norm_nonneg _) (by positivity) (by positivity) (by positivity)
      (by positivity) hquad
  obtain ⟨δ, hδ_pos, K, hbound_V⟩ :=
    baire_adjointComp_bound (Submodule.isClosed_topologicalClosure V₀) hr fun w hwnorm ↦ by
      have hw_neg_S : -(w : H₂) ∈ S := by
        refine hball_S ⟨?_, V.neg_mem w.property⟩
        rw [Metric.mem_ball, dist_zero_right, norm_neg]
        exact hwnorm
      obtain ⟨_, ⟨a, rfl⟩, b, ⟨q, hq⟩, hwb_eq⟩ := hw_neg_S
      let M : ℝ := Mx * (‖z + a‖ + ‖C‖ * ‖q‖) + ‖a‖ * ‖z‖ + ‖C a‖ * ‖q‖ +
        ‖-(w : H₂)‖ * ‖q‖ + Mv * ‖q‖
      obtain ⟨n, hn⟩ := exists_nat_ge M
      refine ⟨n, fun k ↦ ?_⟩
      have hm := master_adjointComp_ineq hB (heps_pos k) (hxs k) hwb_eq.symm hq
      have hxk := (hbdd_xv k).1
      have hvk := (hbdd_xv k).2
      have h1 : ⟪xs k, z + a⟫_ℝ ≤ Mx * ‖z + a‖ :=
        ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
          (mul_le_mul_of_nonneg_right hxk (norm_nonneg _))
      have h2 : -⟪a, z⟫_ℝ ≤ ‖a‖ * ‖z‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have h3 : -⟪C (xs k - a), q⟫_ℝ ≤ Mx * (‖C‖ * ‖q‖) + ‖C a‖ * ‖q‖ := by
        rw [map_sub, inner_sub_left]
        have ha : -⟪C (xs k), q⟫_ℝ ≤ Mx * (‖C‖ * ‖q‖) := by
          have := (neg_le_abs _).trans (abs_real_inner_le_norm (C (xs k)) q)
          have hC := (C.le_opNorm (xs k)).trans (mul_le_mul_of_nonneg_left hxk (norm_nonneg C))
          nlinarith [norm_nonneg q]
        have hb : ⟪C a, q⟫_ℝ ≤ ‖C a‖ * ‖q‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        linarith
      have h4 : -⟪-(w : H₂), q⟫_ℝ ≤ ‖-(w : H₂)‖ * ‖q‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have h5 : eps k * ⟪vs k, q⟫_ℝ ≤ Mv * ‖q‖ := by
        have hi : ⟪vs k, q⟫_ℝ ≤ ‖vs k‖ * ‖q‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        have hsr_le : Real.sqrt (eps k) ≤ 1 := Real.sqrt_le_one.mpr (heps_le k)
        have hsq : eps k = Real.sqrt (eps k) * Real.sqrt (eps k) :=
          (Real.mul_self_sqrt (heps_pos k).le).symm
        calc eps k * ⟪vs k, q⟫_ℝ
            ≤ eps k * (‖vs k‖ * ‖q‖) := mul_le_mul_of_nonneg_left hi (heps_pos k).le
          _ = Real.sqrt (eps k) * ((Real.sqrt (eps k) * ‖vs k‖) * ‖q‖) := by
              conv_lhs => rw [hsq]
              ring
          _ ≤ 1 * (Mv * ‖q‖) := by
              gcongr
          _ = Mv * ‖q‖ := one_mul _
      have hnn : 0 ≤ ‖xs k‖ ^ 2 + eps k * ‖vs k‖ ^ 2 := by positivity
      rw [inner_neg_left] at hm
      linarith
  let vtilde : ℕ → H₂ := fun k ↦ Submodule.starProjection V (vs k)
  let Bv : ℝ := max 0 (K / δ)
  have hvtilde_bdd : ∀ k : ℕ, ‖vtilde k‖ ≤ Bv := fun k ↦ by
    let pk : V := ⟨Submodule.starProjection V (vs k), Submodule.starProjection_apply_mem V (vs k)⟩
    by_cases hpk : pk = 0
    · have hv0 : vtilde k = 0 := congrArg Subtype.val hpk
      rw [hv0, norm_zero]
      exact le_max_left _ _
    · have hnorm_pos : 0 < ‖pk‖ := norm_pos_iff.mpr hpk
      let w : V := (δ / ‖pk‖) • pk
      have hw_norm : ‖w‖ ≤ δ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hnorm_pos.ne']
      have hbw := hbound_V w hw_norm k
      have hid : ⟪(w : H₂), vs k⟫_ℝ = δ * ‖pk‖ := by
        have horth : ⟪(w : H₂), vs k - (pk : H₂)⟫_ℝ = 0 :=
          Submodule.inner_right_of_mem_orthogonal w.property
            (Submodule.sub_starProjection_mem_orthogonal (vs k))
        have heq : ⟪(w : H₂), vs k⟫_ℝ = ⟪(w : H₂), (pk : H₂)⟫_ℝ :=
          sub_eq_zero.mp (by rw [← inner_sub_right]; exact horth)
        rw [heq]
        change ⟪(δ / ‖pk‖) • (pk : H₂), (pk : H₂)⟫_ℝ = δ * ‖pk‖
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        change (δ / ‖pk‖) * ‖pk‖ ^ 2 = δ * ‖pk‖
        field_simp
      rw [hid] at hbw
      change ‖pk‖ ≤ Bv
      exact le_trans ((le_div_iff₀ hδ_pos).mpr (by linarith)) (le_max_right _ _)
  obtain ⟨-, ⟨xStar, -, rfl⟩, φ₁, hφ₁, hx_weak⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall
      (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ)) (0 : H₁) Mx)
    (fun k ↦ mem_image_of_mem _ (by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hbdd_xv k).1))
  obtain ⟨-, ⟨vStar, -, rfl⟩, φ₂, hφ₂, hv_weak⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall
      (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ)) (0 : H₂) Bv)
    (fun k ↦ mem_image_of_mem _ (by
      simpa [Metric.mem_closedBall, dist_zero_right] using hvtilde_bdd (φ₁ k)))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hx_sub : Tendsto (fun k ↦ toWeakSpace ℝ H₁ (xs (φ k))) atTop (𝓝 (toWeakSpace ℝ H₁ xStar)) :=
    hx_weak.comp hφ₂.tendsto_atTop
  have hv_sub :
      Tendsto (fun k ↦ toWeakSpace ℝ H₂ (vtilde (φ k))) atTop (𝓝 (toWeakSpace ℝ H₂ vStar)) :=
    hv_weak
  have hmem_V_neg : ∀ p : H₂, p ∈ effectiveDomain B → p ∈ V := fun p hp ↦ by
    have hneg : -p ∈ S := ⟨C 0, ⟨0, rfl⟩, p, hp, by simp⟩
    simpa using V.neg_mem (V₀.le_topologicalClosure (Submodule.subset_span hneg))
  have hinner_vtilde : ∀ {u : H₂}, u ∈ V → ∀ k : ℕ, ⟪u, vtilde k⟫_ℝ = ⟪u, vs k⟫_ℝ := by
    intro u hu k
    have horth : ⟪u, vs k - vtilde k⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hu
        (Submodule.sub_starProjection_mem_orthogonal (vs k))
    have hneg : ⟪u, vtilde k - vs k⟫_ℝ = 0 := by
      rw [← neg_sub (vs k), inner_neg_right, horth, neg_zero]
    exact sub_eq_zero.mp (by rw [← inner_sub_right]; exact hneg)
  have hC_mem_V : ∀ a : H₁, C a ∈ V := fun a ↦ by
    have h1 : C a - b₀ ∈ V :=
      V₀.le_topologicalClosure (Submodule.subset_span ⟨C a, ⟨a, rfl⟩, b₀, ⟨q₀, hq₀⟩, rfl⟩)
    have h2 : b₀ ∈ V := hmem_V_neg b₀ ⟨q₀, hq₀⟩
    simpa using V.add_mem h1 h2
  have hCadj_vtilde : ∀ k : ℕ, ContinuousLinearMap.adjoint C (vtilde k) = z - xs k := fun k ↦ by
    have heq : ContinuousLinearMap.adjoint C (vtilde k) = ContinuousLinearMap.adjoint C (vs k) := by
      refine ext_inner_left ℝ fun a ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
      exact hinner_vtilde (hC_mem_V a) k
    rw [heq]
    exact eq_sub_of_add_eq' (hxs k)
  have hz_eq : z - xStar = ContinuousLinearMap.adjoint C vStar := by
    have hlim1 : Tendsto (fun k ↦ toWeakSpace ℝ H₁ (ContinuousLinearMap.adjoint C (vtilde (φ k))))
        atTop (𝓝 (toWeakSpace ℝ H₁ (ContinuousLinearMap.adjoint C vStar))) := by
      rw [tendsto_toWeakSpace_iff_forall_inner_tendsto]
      intro y
      have h_inner := tendsto_inner_of_tendsto_toWeakSpace hv_sub (C y)
      simpa only [ContinuousLinearMap.adjoint_inner_right] using h_inner
    have hlim2 : Tendsto (fun k ↦ toWeakSpace ℝ H₁ (z - xs (φ k))) atTop
        (𝓝 (toWeakSpace ℝ H₁ (z - xStar))) :=
      ((isWeakSeqContinuous_const z).sub isWeakSeqContinuous_id) (fun k ↦ xs (φ k)) xStar hx_sub
    have hlim1' : Tendsto (fun k ↦ toWeakSpace ℝ H₁ (z - xs (φ k))) atTop
        (𝓝 (toWeakSpace ℝ H₁ (ContinuousLinearMap.adjoint C vStar))) := by
      refine hlim1.congr fun k ↦ ?_
      rw [hCadj_vtilde (φ k)]
    exact (toWeakSpace ℝ H₁).injective (tendsto_nhds_unique hlim2 hlim1')
  refine ⟨xStar, ⟨vStar, hB.mem_of_monotone fun p q hq ↦ ?_, hz_eq.symm⟩⟩
  have hpV : p ∈ V := hmem_V_neg p ⟨q, hq⟩
  have hw_sub_lim : Tendsto (fun k ↦ ws (φ k) - C (xs (φ k))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (g := fun k ↦ Real.sqrt (eps (φ k)) * Mv) (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ?_
    · have hw_eq : ws (φ k) - C (xs (φ k)) = -(eps (φ k) • vs (φ k)) := by
        have : C (xs (φ k)) - ws (φ k) = eps (φ k) • vs (φ k) := by
          change C (xs (φ k)) - ws (φ k) =
            eps (φ k) • ((eps (φ k))⁻¹ • (C (xs (φ k)) - ws (φ k)))
          rw [smul_inv_smul₀ (heps_pos (φ k)).ne']
        rw [← this]
        abel
      rw [hw_eq, norm_neg, norm_smul, Real.norm_of_nonneg (heps_pos (φ k)).le]
      have hsq : eps (φ k) = Real.sqrt (eps (φ k)) * Real.sqrt (eps (φ k)) :=
        (Real.mul_self_sqrt (heps_pos (φ k)).le).symm
      calc eps (φ k) * ‖vs (φ k)‖
          = Real.sqrt (eps (φ k)) * (Real.sqrt (eps (φ k)) * ‖vs (φ k)‖) := by
            conv_lhs => rw [hsq]
            ring
        _ ≤ Real.sqrt (eps (φ k)) * Mv :=
            mul_le_mul_of_nonneg_left (hbdd_xv (φ k)).2 (Real.sqrt_nonneg _)
    · have heps_zero : Tendsto (fun k ↦ eps (φ k)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).congr fun k ↦ by
          simp [eps, one_div]
      simpa [Real.sqrt_zero, zero_mul] using
        ((Real.continuous_sqrt.tendsto 0).comp heps_zero).mul_const Mv
  have hlim_sub : Tendsto (fun k ↦ ⟪xs (φ k), z⟫_ℝ - ⟪p, vtilde (φ k)⟫_ℝ -
      ⟪ws (φ k) - p, q⟫_ℝ) atTop
      (𝓝 (⟪xStar, z⟫_ℝ - ⟪p, vStar⟫_ℝ - ⟪C xStar - p, q⟫_ℝ)) := by
    have h1 : Tendsto (fun k ↦ ⟪xs (φ k), z⟫_ℝ) atTop (𝓝 ⟪xStar, z⟫_ℝ) := by
      simpa only [real_inner_comm] using tendsto_inner_of_tendsto_toWeakSpace hx_sub z
    have h2 : Tendsto (fun k ↦ ⟪p, vtilde (φ k)⟫_ℝ) atTop (𝓝 ⟪p, vStar⟫_ℝ) :=
      tendsto_inner_of_tendsto_toWeakSpace hv_sub p
    have h3 : Tendsto (fun k ↦ ⟪ws (φ k) - p, q⟫_ℝ) atTop (𝓝 ⟪C xStar - p, q⟫_ℝ) := by
      have h3a : Tendsto (fun k ↦ ⟪ws (φ k) - C (xs (φ k)), q⟫_ℝ) atTop (𝓝 ⟪(0 : H₂), q⟫_ℝ) :=
        hw_sub_lim.inner tendsto_const_nhds
      have h3b : Tendsto (fun k ↦ ⟪xs (φ k), ContinuousLinearMap.adjoint C q⟫_ℝ) atTop
          (𝓝 ⟪xStar, ContinuousLinearMap.adjoint C q⟫_ℝ) := by
        simpa only [real_inner_comm] using
          tendsto_inner_of_tendsto_toWeakSpace hx_sub (ContinuousLinearMap.adjoint C q)
      have h3c := (h3a.add h3b).sub (tendsto_const_nhds (x := ⟪p, q⟫_ℝ))
      refine h3c.congr' (Eventually.of_forall fun k ↦ ?_) |>.trans ?_
      · have hsplit : ws (φ k) - p = (ws (φ k) - C (xs (φ k))) + C (xs (φ k)) - p := by abel
        simp only [hsplit, inner_sub_left, inner_add_left, ContinuousLinearMap.adjoint_inner_right]
      · rw [inner_zero_left, zero_add, ContinuousLinearMap.adjoint_inner_right, ← inner_sub_left]
    exact (h1.sub h2).sub h3
  have hlim_lhs : Tendsto (fun k ↦ 2 * ⟪xs (φ k), xStar⟫_ℝ - ‖xStar‖ ^ 2) atTop
      (𝓝 (‖xStar‖ ^ 2)) := by
    have h1 : Tendsto (fun k ↦ ⟪xs (φ k), xStar⟫_ℝ) atTop (𝓝 ⟪xStar, xStar⟫_ℝ) := by
      simpa only [real_inner_comm] using tendsto_inner_of_tendsto_toWeakSpace hx_sub xStar
    have hlim2 := (tendsto_const_nhds (x := (2 : ℝ)).mul h1).sub
      (tendsto_const_nhds (x := ‖xStar‖ ^ 2))
    convert hlim2 using 2
    rw [real_inner_self_eq_norm_sq]
    ring
  have hineq : ‖xStar‖ ^ 2 ≤ ⟪xStar, z⟫_ℝ - ⟪p, vStar⟫_ℝ - ⟪C xStar - p, q⟫_ℝ := by
    refine le_of_tendsto_of_tendsto' hlim_lhs hlim_sub fun k ↦ ?_
    have hsq_nn : 0 ≤ ‖xs (φ k) - xStar‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq_nn
    have hmono_k : 0 ≤ ⟪ws (φ k) - p, vs (φ k) - q⟫_ℝ :=
      hB.isSetMonotone (hB.sub_resolvent_mem (heps_pos (φ k)) (C (xs (φ k)))) hq
    have hw_eq_k : ws (φ k) = C (xs (φ k)) - eps (φ k) • vs (φ k) := by
      have hsub : C (xs (φ k)) - ws (φ k) = eps (φ k) • vs (φ k) := by
        change C (xs (φ k)) - ws (φ k) =
          eps (φ k) • ((eps (φ k))⁻¹ • (C (xs (φ k)) - ws (φ k)))
        rw [smul_inv_smul₀ (heps_pos (φ k)).ne']
      exact eq_sub_of_add_eq (by rw [add_comm, ← hsub]; abel)
    have hCadj_k : ⟪C (xs (φ k)), vs (φ k)⟫_ℝ = ⟪xs (φ k), z⟫_ℝ - ‖xs (φ k)‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, eq_sub_of_add_eq' (hxs (φ k)),
        inner_sub_right, real_inner_self_eq_norm_sq]
    have hvt_k : ⟪p, vs (φ k)⟫_ℝ = ⟪p, vtilde (φ k)⟫_ℝ := (hinner_vtilde hpV (φ k)).symm
    have heps_nn : 0 ≤ eps (φ k) * ⟪vs (φ k), vs (φ k)⟫_ℝ :=
      mul_nonneg (heps_pos (φ k)).le (real_inner_self_nonneg)
    rw [inner_sub_left, inner_sub_right, inner_sub_right] at hmono_k
    have hw_v : ⟪ws (φ k), vs (φ k)⟫_ℝ =
        ⟪C (xs (φ k)), vs (φ k)⟫_ℝ - eps (φ k) * ⟪vs (φ k), vs (φ k)⟫_ℝ := by
      rw [hw_eq_k, inner_sub_left, real_inner_smul_left]
    rw [inner_sub_left]
    linarith
  have hCx_v : ⟪C xStar, vStar⟫_ℝ = ⟪xStar, z⟫_ℝ - ‖xStar‖ ^ 2 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← hz_eq, inner_sub_right,
      real_inner_self_eq_norm_sq]
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  rw [inner_sub_left] at hineq
  linarith

/-- Finite-dimensional specialization of Pennanen's composition maximal monotonicity theorem using
Mathlib's `intrinsicInterior ℝ`. -/
theorem IsMaximalMonotone.adjointCompOp_of_finiteDimensional [FiniteDimensional ℝ H₂]
    {B : H₂ → Set H₂} (hB : IsMaximalMonotone B) (C : H₁ →L[ℝ] H₂)
    (hqual : (0 : H₂) ∈ intrinsicInterior ℝ (Set.range C - effectiveDomain B)) :
    IsMaximalMonotone (MonotoneOperator.adjointCompOp C B) := by
  rw [← closedRelInterior_eq_intrinsicInterior] at hqual
  exact hB.adjointCompOp C hqual

end AdjointComposition

/-! ### Non-Vacuity and Qualification-Sharpness Witnesses -/

section Witnesses

/-- For any scalar $\gamma > 0$ and any set-valued operator $\mathcal{F} : H \to \mathcal{P}(H)$,
$J^{\gamma \mathrm{Id}_H}_{\mathcal{F}}(x) = J_{\gamma^{-1}\mathcal{F}}(\gamma^{-1} x)$
(generalizing `metricResolvent_id_eq_resolvent_one`). -/
theorem metricResolvent_smul_id_eq_resolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {γ : ℝ} (hγ : 0 < γ) (A : H → Set H) (x : H) :
    metricResolvent (γ • ContinuousLinearMap.id ℝ H) A x =
      resolvent (opSmul γ⁻¹ A) 1 (γ⁻¹ • x) := by
  rw [metricResolvent_eq_precondResolvent_of_eq A
    (show (γ • ContinuousLinearMap.id ℝ H) (γ⁻¹ • x) = x by
      rw [smul_apply, ContinuousLinearMap.id_apply, smul_inv_smul₀ hγ.ne']),
    precondResolvent_smul_id_one_eq_resolvent hγ.ne']

/-- **Tangency sharpness witness for Pennanen's qualification condition**: on $H_1 = \mathbb{R}$,
$H_2 = \mathbb{R}^2$, $C(t) = (0, t)$, and $\mathcal{B} = N_D$ where
$D = \overline{B}((1, 0), 1) \subseteq \mathbb{R}^2$, $\mathcal{B}$ is maximally monotone,
$0 \notin \mathrm{ri}(\mathrm{rge}(C) - \mathrm{dom}(\mathcal{B}))$, and
$C^* \circ \mathcal{B} \circ C$ has graph $\{(0, 0)\} \subsetneq \mathbb{R} \times \{0\}$, so
$C^* \circ \mathcal{B} \circ C$ is not maximally monotone. -/
theorem not_isMaximalMonotone_adjointCompOp_tangentDisk :
    let center : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall center 1
    let C : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun t ↦ WithLp.toLp 2 ![0, t]
        map_add' := fun a b ↦ by
          ext i
          fin_cases i <;> simp
        map_smul' := fun a b ↦ by
          ext i
          fin_cases i <;> simp
        cont := by
          have hlin : Continuous (fun t : ℝ ↦ (![0, t] : Fin 2 → ℝ)) :=
            continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hlin }
    let B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      VariationalAnalysis.convexNormalCone D
    IsMaximalMonotone B ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉
        closedRelInterior (Set.range C - effectiveDomain B) ∧
      (∀ t u : ℝ, u ∈ adjointCompOp C B t ↔ t = 0 ∧ u = 0) ∧
      ¬ IsMaximalMonotone (adjointCompOp C B) := by
  intro center D C B
  have hD_ne : D.Nonempty := ⟨center, Metric.mem_closedBall_self zero_le_one⟩
  have hD_closed : IsClosed D := Metric.isClosed_closedBall
  have hD_conv : Convex ℝ D := convex_closedBall center 1
  have hB : IsMaximalMonotone B := isMaximalMonotone_convexNormalCone hD_ne hD_closed hD_conv
  have hdom_B : effectiveDomain B = D := by
    ext y
    rw [mem_effectiveDomain_iff]
    refine ⟨fun ⟨v, hv⟩ ↦ hv.1, fun hy ↦ ⟨0, VariationalAnalysis.zero_mem_convexNormalCone hy⟩⟩
  have hD_coord : ∀ y : EuclideanSpace ℝ (Fin 2), y ∈ D →
      (y.ofLp 0 - 1) ^ 2 + (y.ofLp 1) ^ 2 ≤ 1 ∧ 0 ≤ y.ofLp 0 := by
    intro y hy
    have hdist : dist y center ≤ 1 := Metric.mem_closedBall.mp hy
    have hsq : (y.ofLp 0 - 1) ^ 2 + (y.ofLp 1) ^ 2 ≤ 1 := by
      have hnorm_sq : ‖y - center‖ ^ 2 ≤ 1 := by
        rw [← dist_eq_norm]
        nlinarith [dist_nonneg (x := y) (y := center)]
      rw [EuclideanSpace.norm_sq_eq] at hnorm_sq
      simpa [Fin.sum_univ_two, center] using hnorm_sq
    refine ⟨hsq, ?_⟩
    nlinarith [sq_nonneg (y.ofLp 0 - 1), sq_nonneg (y.ofLp 1)]
  have hnot_ri :
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ closedRelInterior (Set.range C - effectiveDomain B) := by
    intro h0
    rw [mem_closedRelInterior_iff_exists_ball] at h0
    rcases h0 with ⟨_, r, hr_pos, hr_sub⟩
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r / 2, 0]
    have hp_span : p ∈ closure (affineSpan ℝ (Set.range C - effectiveDomain B) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
      let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have hu₂ : u₂ ∈ D := Metric.mem_closedBall_self (x := center) zero_le_one
      have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Set.range C - effectiveDomain B := by
        refine ⟨C 0, Set.mem_range_self 0, 0, hdom_B.symm ▸ ?_, by simp⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - center‖ ^ 2 ≤ 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [center]
        nlinarith [norm_nonneg ((0 : EuclideanSpace ℝ (Fin 2)) - center)]
      have hm2 : (-u₂ : EuclideanSpace ℝ (Fin 2)) ∈ Set.range C - effectiveDomain B := by
        refine ⟨C 0, Set.mem_range_self 0, u₂, hdom_B.symm ▸ hu₂, ?_⟩
        ext i
        fin_cases i <;> simp [C, u₂]
      have hp_line :
          p = AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin 2)) (-u₂) (-r / 2) := by
        ext i
        fin_cases i <;> simp [AffineMap.lineMap_apply, p, u₂]; ring
      have hp_mem : p ∈ affineSpan ℝ (Set.range C - effectiveDomain B) := by
        rw [hp_line]
        exact affineSpan_mono ℝ (Set.pair_subset h0_mem hm2)
          (AffineMap.lineMap_mem_affineSpan_pair (-r / 2) 0 (-u₂))
      exact subset_closure hp_mem
    have hp_ball : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
      rw [Metric.mem_ball, dist_zero_right]
      have hp_norm_sq : ‖p‖ ^ 2 = (r / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [p, abs_of_pos hr_pos]
      have hp_norm : ‖p‖ = r / 2 := by
        nlinarith [norm_nonneg p, hr_pos]
      linarith
    have hp_diff : p ∈ Set.range C - effectiveDomain B := hr_sub ⟨hp_ball, hp_span⟩
    rcases hp_diff with ⟨_, ⟨t, rfl⟩, y, hy, hpy⟩
    have hy0 : 0 ≤ y.ofLp 0 := (hD_coord y (hdom_B ▸ hy)).2
    have h0_coord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hpy
    simp [p, C] at h0_coord
    linarith
  have hC_adj : ∀ v : EuclideanSpace ℝ (Fin 2), ContinuousLinearMap.adjoint C v = v.ofLp 1 := by
    intro v
    have hinner : inner ℝ (1 : ℝ) (ContinuousLinearMap.adjoint C v) = inner ℝ (C 1) v :=
      ContinuousLinearMap.adjoint_inner_right C (1 : ℝ) v
    simp only [RCLike.inner_apply, conj_trivial, mul_one] at hinner
    rw [hinner, EuclideanSpace.inner_eq_star_dotProduct]
    simp [C, dotProduct, Fin.sum_univ_two]
  have hgraph : ∀ t u : ℝ, u ∈ adjointCompOp C B t ↔ t = 0 ∧ u = 0 := by
    intro t u
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hCt : C t ∈ D := hv.1
      have hcoord : (0 - 1) ^ 2 + t ^ 2 ≤ 1 := by
        have hc := hD_coord (C t) hCt
        simpa [C] using hc.1
      have ht : t = 0 := by
        have hsq : t ^ 2 ≤ 0 := by nlinarith [hcoord]
        nlinarith [sq_nonneg t]
      subst ht
      refine ⟨rfl, ?_⟩
      rw [hC_adj v]
      by_contra hv1
      have hmem_arc : ∀ s : ℝ, |s| ≤ 1 → WithLp.toLp 2 ![s ^ 2, s] ∈ D := by
        intro s hs
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hs_le : s ^ 2 ≤ 1 := by
          have habs := abs_le.mp hs
          nlinarith
        have hnsq : ‖WithLp.toLp 2 ![s ^ 2, s] - center‖ ^ 2 ≤ 1 ^ 2 := by
          suffices hgoal : (s ^ 2 - 1) ^ 2 + s ^ 2 ≤ 1 ^ 2 by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simpa [center] using hgoal
          have hrem : 0 ≤ s ^ 2 * (1 - s ^ 2) := mul_nonneg (sq_nonneg s) (by linarith)
          nlinarith
        nlinarith [norm_nonneg (WithLp.toLp 2 ![s ^ 2, s] - center)]
      have hv1_pos : 0 < |v.ofLp 1| := abs_pos.mpr hv1
      let δ : ℝ := min 1 (|v.ofLp 1| / (2 * (|v.ofLp 0| + 1)))
      have hδ_pos : 0 < δ := lt_min one_pos (div_pos hv1_pos (by positivity))
      have hδ_le_one : δ ≤ 1 := min_le_left _ _
      have hδ_le_rat : δ ≤ |v.ofLp 1| / (2 * (|v.ofLp 0| + 1)) := min_le_right _ _
      let s : ℝ := if 0 ≤ v.ofLp 1 then δ else -δ
      have hs_abs : |s| = δ := by
        by_cases hsign : 0 ≤ v.ofLp 1
        · simp [s, hsign, abs_of_pos hδ_pos]
        · simp [s, hsign, abs_neg, abs_of_pos hδ_pos]
      have hw_mem := hmem_arc s (hs_abs.symm ▸ hδ_le_one)
      have hle : s ^ 2 * v.ofLp 0 + s * v.ofLp 1 ≤ 0 := by
        have hle0 := hv.2 (WithLp.toLp 2 ![s ^ 2, s]) hw_mem
        rw [map_zero C, sub_zero, EuclideanSpace.inner_eq_star_dotProduct] at hle0
        simpa [dotProduct, Fin.sum_univ_two] using hle0
      have hs_sq : s ^ 2 = δ ^ 2 := by
        by_cases hsign : 0 ≤ v.ofLp 1 <;> simp [s, hsign]
      have hsv : s * v.ofLp 1 = δ * |v.ofLp 1| := by
        by_cases hsign : 0 ≤ v.ofLp 1
        · simp [s, hsign, abs_of_nonneg hsign]
        · have hneg : v.ofLp 1 < 0 := lt_of_not_ge hsign
          simp [s, hsign, abs_of_neg hneg]
      rw [hs_sq, hsv] at hle
      have hden_pos : (0 : ℝ) < 2 * (|v.ofLp 0| + 1) := by positivity
      have hδ_mul : δ * (2 * (|v.ofLp 0| + 1)) ≤ |v.ofLp 1| :=
        (le_div_iff₀ hden_pos).mp hδ_le_rat
      have hv0_abs : -(v.ofLp 0) ≤ |v.ofLp 0| := neg_le_abs (v.ofLp 0)
      have hstrict : -(v.ofLp 0) * δ < |v.ofLp 1| := by nlinarith
      nlinarith [mul_pos hδ_pos (sub_pos.mpr hstrict)]
    · rintro ⟨rfl, rfl⟩
      refine ⟨0, VariationalAnalysis.zero_mem_convexNormalCone ?_, map_zero _⟩
      rw [map_zero, Metric.mem_closedBall, dist_eq_norm]
      have hnsq : ‖(0 : EuclideanSpace ℝ (Fin 2)) - center‖ ^ 2 ≤ 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [center]
      nlinarith [norm_nonneg ((0 : EuclideanSpace ℝ (Fin 2)) - center)]
  have hnot_max : ¬ IsMaximalMonotone (adjointCompOp C B) := by
    intro hmax
    have hmem : (0 : ℝ) ∈ adjointCompOp C B 1 :=
      hmax.mem_of_monotone fun y v hv ↦ by
        obtain ⟨rfl, rfl⟩ := (hgraph y v).mp hv
        simp
    obtain ⟨h10, _⟩ := (hgraph 1 0).mp hmem
    norm_num at h10
  exact ⟨hB, hnot_ri, hgraph, hnot_max⟩

end Witnesses

end MonotoneOperator
