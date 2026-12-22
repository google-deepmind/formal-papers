module

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Box-Constrained Quadratic Control Minimization and Forward-Backward Sweep Contraction

This module develops the variational characterization of box-constrained quadratic Hamiltonian
minimization via `Set.projIcc`, separable multi-control extensions with parallel-resistor quadratic
cost splitting, and abstract contraction and convergence theory for the Forward-Backward Sweep
Method (FBSM) — both unrelaxed and Krasnoselskii–Mann / Lenhart–Workman convex-combination relaxed
— on closed complete subsets and Banach spaces, without synthetic bundled system structures.

## Main declarations

- `Dynamics.quadControlObjective`, `Dynamics.quadControlMinimizer`,
  `Dynamics.quadControlObjective_minimizer_add_sq_le`, `Dynamics.isMinOn_quadControlObjective`,
  `Dynamics.eq_quadControlMinimizer_of_isMinOn`, `Dynamics.isMinOn_quadControlObjective_iff`,
  `Dynamics.quadControlMinimizer_eq_left_iff`, `Dynamics.quadControlMinimizer_eq_right_iff`,
  `Dynamics.quadControlMinimizer_mem_Ioo_iff`, `Dynamics.quadControlMinimizer_eq_div_of_mem`,
  `Dynamics.hasDerivAt_quadControlObjective_zero_of_mem_Ioo`,
  `Dynamics.abs_quadControlMinimizer_sub_le`, `Dynamics.quadControlMinimizer_monotone_in_linear`,
  `Dynamics.isMinOn_pontryaginHamiltonian_controlAffine`: scalar box-constrained quadratic
  minimization, strong-convexity gap, three-regime optimality, Lipschitz stability, and
  control-affine Pontryagin Hamiltonian minimization.
- `Dynamics.separableQuadObjective`, `Dynamics.separableQuadMinimizer`,
  `Dynamics.separableQuadObjective_minimizer_add_sum_sq_le`,
  `Dynamics.isMinOn_separableQuadObjective`, `Dynamics.eq_separableQuadMinimizer_of_isMinOn`,
  `Dynamics.dist_separableQuadMinimizer_le`, `Dynamics.quadCostSplit_eq_add_sq`,
  `Dynamics.quadCostSplit_le`, `Dynamics.quadCostSplit_lt_min`: separable multi-control quadratic
  box minimization and strict harmonic-mean quadratic cost splitting.
- `Dynamics.contractingWith_restrict_fbsm`, `Dynamics.existsUnique_fixedPoint_fbsm`,
  `Dynamics.dist_iterate_fbsm_le`, `Dynamics.tendsto_iterate_fbsm`, `Dynamics.fbsmSweep`,
  `Dynamics.dist_fbsmSweep_le`, `Dynamics.existsUnique_fixedPoint_coupled_fbsm`,
  `Dynamics.relaxedSweep`, `Dynamics.dist_relaxedSweep_le`,
  `Dynamics.existsUnique_fixedPoint_relaxedSweep`,
  `Dynamics.fbsm_lipschitz_lt_one_of_horizon_bound`,
  `Dynamics.exists_small_horizon_fbsm_contraction`,
  `Dynamics.existsUnique_fixedPoint_coupled_fbsm_small_horizon`: abstract unrelaxed, relaxed,
  coupled, and small-horizon FBSM contraction, uniqueness, and geometric convergence.
- `Dynamics.witness_quadControlMinimizer_three_regimes`,
  `Dynamics.witness_quadCostSplit_strict_reduction`,
  `Dynamics.witness_fbsm_contraction_and_relaxed`,
  `Dynamics.witness_fbsm_noncontractive_nonunique`: concrete non-vacuity and sharpness witnesses.

## References

* Ouassim Bara, Seddik Djouadi, Judy Day, Suzanne Lenhart, *Immune Therapeutic Strategies Using
  Optimal Controls with $L^1$ and $L^2$ Type Objectives*, arXiv:1610.06655 (2016) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Dynamics

/-! ### Scalar box-constrained quadratic control minimization -/

section ScalarBoxControl

/-- The scalar quadratic control objective `B * v ^ 2 - a * v + c` arising from control-affine
Pontryagin Hamiltonians with quadratic control cost weight `B`, linear switching coefficient `a`,
and control-independent remainder `c`. -/
def quadControlObjective (B a c v : ℝ) : ℝ := B * v ^ 2 - a * v + c

lemma quadControlObjective_def (B a c : ℝ) :
    quadControlObjective B a c = fun v ↦ B * v ^ 2 - a * v + c := rfl

@[simp, grind =]
lemma quadControlObjective_apply (B a c v : ℝ) :
    quadControlObjective B a c v = B * v ^ 2 - a * v + c := rfl

/-- Derivative of `Dynamics.quadControlObjective B a c` at any `v : ℝ` is `2 * B * v - a`. -/
theorem hasDerivAt_quadControlObjective (B a c v : ℝ) :
    HasDerivAt (quadControlObjective B a c) (2 * B * v - a) v := by
  have h₁ : HasDerivAt (fun x : ℝ ↦ B * x ^ 2) (2 * B * v) v := by
    have h := (hasDerivAt_pow 2 v).const_mul B
    rwa [show B * ((2 : ℕ) * v ^ (2 - 1)) = 2 * B * v by norm_num; ring] at h
  have h₂ : HasDerivAt (fun x : ℝ ↦ a * x) a v := by
    simpa only [mul_one] using (hasDerivAt_id' v).const_mul a
  exact (h₁.sub h₂).add_const c

/-- Exact second-order Taylor expansion of `quadControlObjective B a c` around any `w : ℝ`. -/
theorem quadControlObjective_sub_eq (B a c v w : ℝ) :
    quadControlObjective B a c v - quadControlObjective B a c w =
      B * (v - w) ^ 2 + (2 * B * w - a) * (v - w) := by
  simp only [quadControlObjective_apply]; ring

/-- Canonical box-constrained minimizer `(Set.projIcc l u hlu (a / (2 * B)) : ℝ)` of
`v ↦ B * v ^ 2 - a * v + c` over `[l, u]` (`hlu : l ≤ u`). -/
noncomputable def quadControlMinimizer {l u : ℝ} (hlu : l ≤ u) (B a : ℝ) : ℝ :=
  (Set.projIcc l u hlu (a / (2 * B)) : ℝ)

lemma quadControlMinimizer_def {l u : ℝ} (hlu : l ≤ u) (B a : ℝ) :
    quadControlMinimizer hlu B a = (Set.projIcc l u hlu (a / (2 * B)) : ℝ) := rfl

@[simp, grind =]
lemma quadControlMinimizer_apply {l u : ℝ} (hlu : l ≤ u) (B a : ℝ) :
    quadControlMinimizer hlu B a = (Set.projIcc l u hlu (a / (2 * B)) : ℝ) := rfl

/-- `Dynamics.quadControlMinimizer hlu B a` always belongs to the box `Icc l u`. -/
theorem quadControlMinimizer_mem_Icc {l u : ℝ} (hlu : l ≤ u) (B a : ℝ) :
    quadControlMinimizer hlu B a ∈ Icc l u :=
  (Set.projIcc l u hlu (a / (2 * B))).property

private lemma projIcc_sub_mul_sub_nonneg {l u : ℝ} (hlu : l ≤ u) {x v : ℝ} (hv : v ∈ Icc l u) :
    0 ≤ ((Set.projIcc l u hlu x : ℝ) - x) * (v - Set.projIcc l u hlu x) := by
  rcases le_total x l with hxl | hxl
  · rw [Set.projIcc_of_le_left hlu hxl]
    exact mul_nonneg (sub_nonneg.mpr hxl) (sub_nonneg.mpr hv.1)
  · rcases le_total x u with hxu | hxu
    · rw [Set.projIcc_of_mem hlu ⟨hxl, hxu⟩, sub_self, zero_mul]
    · rw [Set.projIcc_of_right_le hlu hxu]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxu) (sub_nonpos.mpr hv.2)

/-- **Strong-convexity variational gap for scalar box-constrained quadratic minimization.**
For `0 < B` and any `v ∈ Icc l u`,
`quadControlObjective B a c u* + B * (v - u*) ^ 2 ≤ quadControlObjective B a c v`, where
`u* = quadControlMinimizer hlu B a`. -/
theorem quadControlObjective_minimizer_add_sq_le {l u : ℝ} (hlu : l ≤ u) {B a c v : ℝ}
    (hB : 0 < B) (hv : v ∈ Icc l u) :
    quadControlObjective B a c (quadControlMinimizer hlu B a) +
        B * (v - quadControlMinimizer hlu B a) ^ 2 ≤
      quadControlObjective B a c v := by
  set uStar := quadControlMinimizer hlu B a
  have hdiff := quadControlObjective_sub_eq B a c v uStar
  have hvi : 0 ≤ (uStar - a / (2 * B)) * (v - uStar) := projIcc_sub_mul_sub_nonneg hlu hv
  have hlin : (2 * B * uStar - a) * (v - uStar) =
      2 * B * ((uStar - a / (2 * B)) * (v - uStar)) := by field_simp [hB.ne']
  have hnonneg : 0 ≤ (2 * B * uStar - a) * (v - uStar) :=
    hlin ▸ mul_nonneg (by linarith) hvi
  linarith

/-- Global optimality of `Dynamics.quadControlMinimizer hlu B a` on `Icc l u` when `0 < B`. -/
theorem isMinOn_quadControlObjective {l u : ℝ} (hlu : l ≤ u) {B : ℝ} (hB : 0 < B) (a c : ℝ) :
    IsMinOn (quadControlObjective B a c) (Icc l u) (quadControlMinimizer hlu B a) := by
  rw [isMinOn_iff]
  intro v hv
  have hgap := quadControlObjective_minimizer_add_sq_le hlu (a := a) (c := c) hB hv
  linarith [mul_nonneg hB.le (sq_nonneg (v - quadControlMinimizer hlu B a))]

/-- Uniqueness of the minimizer of `quadControlObjective B a c` on `Icc l u` when `0 < B`. -/
theorem eq_quadControlMinimizer_of_isMinOn {l u : ℝ} (hlu : l ≤ u) {B a c v : ℝ}
    (hB : 0 < B) (hv : v ∈ Icc l u) (hmin : IsMinOn (quadControlObjective B a c) (Icc l u) v) :
    v = quadControlMinimizer hlu B a := by
  have hle := isMinOn_iff.mp hmin _ (quadControlMinimizer_mem_Icc hlu B a)
  have hgap := quadControlObjective_minimizer_add_sq_le hlu (a := a) (c := c) hB hv
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))

/-- Complete equivalence characterizing minimization of `quadControlObjective B a c` on `Icc l u`
for `0 < B`. -/
theorem isMinOn_quadControlObjective_iff {l u : ℝ} (hlu : l ≤ u) {B a c v : ℝ}
    (hB : 0 < B) (hv : v ∈ Icc l u) :
    IsMinOn (quadControlObjective B a c) (Icc l u) v ↔ v = quadControlMinimizer hlu B a :=
  ⟨eq_quadControlMinimizer_of_isMinOn hlu hB hv,
    fun h ↦ h ▸ isMinOn_quadControlObjective hlu hB a c⟩

/-- Lower saturation sufficient condition: `0 < B` and `a ≤ 2 * B * l` imply minimizer `l`. -/
theorem quadControlMinimizer_eq_left_of_le {l u : ℝ} (hlu : l ≤ u) {B a : ℝ}
    (hB : 0 < B) (ha : a ≤ 2 * B * l) : quadControlMinimizer hlu B a = l := by
  have hdiv : a / (2 * B) ≤ l := (div_le_iff₀ (by linarith)).mpr (by linarith)
  simp only [quadControlMinimizer_apply, Set.projIcc_of_le_left hlu hdiv]

/-- Upper saturation sufficient condition: `0 < B` and `2 * B * u ≤ a` imply minimizer `u`. -/
theorem quadControlMinimizer_eq_right_of_ge {l u : ℝ} (hlu : l ≤ u) {B a : ℝ}
    (hB : 0 < B) (ha : 2 * B * u ≤ a) : quadControlMinimizer hlu B a = u := by
  have hdiv : u ≤ a / (2 * B) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  simp only [quadControlMinimizer_apply, Set.projIcc_of_right_le hlu hdiv]

/-- Exact characterization of lower saturation on a nondegenerate box `l < u` with `0 < B`. -/
theorem quadControlMinimizer_eq_left_iff {l u : ℝ} (hlu : l < u) {B a : ℝ} (hB : 0 < B) :
    quadControlMinimizer hlu.le B a = l ↔ a ≤ 2 * B * l := by
  have h2B : 0 < 2 * B := by linarith
  have hsub : (Set.projIcc l u hlu.le (a / (2 * B)) : ℝ) = l ↔
      Set.projIcc l u hlu.le (a / (2 * B)) = ⟨l, left_mem_Icc.mpr hlu.le⟩ :=
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  rw [quadControlMinimizer_apply, hsub, Set.projIcc_eq_left hlu, div_le_iff₀ h2B,
    mul_comm l (2 * B)]

/-- Exact characterization of upper saturation on a nondegenerate box `l < u` with `0 < B`. -/
theorem quadControlMinimizer_eq_right_iff {l u : ℝ} (hlu : l < u) {B a : ℝ} (hB : 0 < B) :
    quadControlMinimizer hlu.le B a = u ↔ 2 * B * u ≤ a := by
  have h2B : 0 < 2 * B := by linarith
  have hsub : (Set.projIcc l u hlu.le (a / (2 * B)) : ℝ) = u ↔
      Set.projIcc l u hlu.le (a / (2 * B)) = ⟨u, right_mem_Icc.mpr hlu.le⟩ :=
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  rw [quadControlMinimizer_apply, hsub, Set.projIcc_eq_right hlu, le_div_iff₀ h2B,
    mul_comm u (2 * B)]

/-- Unclipped formula: when `0 < B` and `a ∈ Icc (2 * B * l) (2 * B * u)`,
`quadControlMinimizer hlu B a = a / (2 * B)`. -/
theorem quadControlMinimizer_eq_div_of_mem {l u : ℝ} (hlu : l ≤ u) {B a : ℝ}
    (hB : 0 < B) (ha : a ∈ Icc (2 * B * l) (2 * B * u)) :
    quadControlMinimizer hlu B a = a / (2 * B) := by
  have h2B : 0 < 2 * B := by linarith
  have hmem : a / (2 * B) ∈ Icc l u :=
    ⟨(le_div_iff₀ h2B).mpr (by linarith [ha.1]), (div_le_iff₀ h2B).mpr (by linarith [ha.2])⟩
  simp only [quadControlMinimizer_apply, Set.projIcc_of_mem hlu hmem]

/-- Exact characterization of strict interior optimality: `quadControlMinimizer hlu B a ∈ Ioo l u`
iff `2 * B * l < a ∧ a < 2 * B * u` (valid for all `l ≤ u` and `0 < B`). -/
theorem quadControlMinimizer_mem_Ioo_iff {l u : ℝ} (hlu : l ≤ u) {B a : ℝ} (hB : 0 < B) :
    quadControlMinimizer hlu B a ∈ Ioo l u ↔ 2 * B * l < a ∧ a < 2 * B * u := by
  have h2B : 0 < 2 * B := by linarith
  refine ⟨fun hmem ↦ ?_, fun ⟨hl, hu⟩ ↦ ?_⟩
  · have heq : a / (2 * B) = quadControlMinimizer hlu B a := Set.eq_of_coe_projIcc_eq rfl hmem
    rw [← heq] at hmem
    exact ⟨by linarith [(lt_div_iff₀ h2B).mp hmem.1], by linarith [(div_lt_iff₀ h2B).mp hmem.2]⟩
  · rw [quadControlMinimizer_eq_div_of_mem hlu hB ⟨hl.le, hu.le⟩]
    exact ⟨(lt_div_iff₀ h2B).mpr (by linarith), (div_lt_iff₀ h2B).mpr (by linarith)⟩

/-- First-order stationarity in the interior: whenever `0 < B` and
`quadControlMinimizer hlu B a ∈ Ioo l u`, `quadControlObjective B a c` has derivative `0` at the
minimizer. -/
theorem hasDerivAt_quadControlObjective_zero_of_mem_Ioo {l u : ℝ} (hlu : l ≤ u) {B a c : ℝ}
    (hB : 0 < B) (hmem : quadControlMinimizer hlu B a ∈ Ioo l u) :
    HasDerivAt (quadControlObjective B a c) 0 (quadControlMinimizer hlu B a) := by
  have h0 : 2 * B * quadControlMinimizer hlu B a - a = 0 := by
    rw [quadControlMinimizer_apply, (Set.eq_of_coe_projIcc_eq rfl hmem).symm]
    field_simp [hB.ne']; ring
  simpa only [h0] using hasDerivAt_quadControlObjective B a c (quadControlMinimizer hlu B a)

/-- **`(1 / (2 * B))`-Lipschitz stability of `quadControlMinimizer` in the linear coefficient `a`**
via nonexpansiveness of `Set.projIcc`. -/
theorem abs_quadControlMinimizer_sub_le {l u : ℝ} (hlu : l ≤ u) {B : ℝ} (hB : 0 < B)
    (a₁ a₂ : ℝ) :
    |quadControlMinimizer hlu B a₁ - quadControlMinimizer hlu B a₂| ≤ |a₁ - a₂| / (2 * B) := by
  have h2B : 0 < 2 * B := by linarith
  calc
    |quadControlMinimizer hlu B a₁ - quadControlMinimizer hlu B a₂|
        ≤ |a₁ / (2 * B) - a₂ / (2 * B)| := Set.abs_projIcc_sub_projIcc hlu
    _ = |(a₁ - a₂) / (2 * B)| := by rw [sub_div]
    _ = |a₁ - a₂| / (2 * B) := by rw [abs_div, abs_of_pos h2B]

/-- Monotonicity of `a ↦ quadControlMinimizer hlu B a` when `0 < B`. -/
theorem quadControlMinimizer_monotone_in_linear {l u : ℝ} (hlu : l ≤ u) {B : ℝ} (hB : 0 < B) :
    Monotone (quadControlMinimizer hlu B) := fun _ _ hab ↦
  Set.monotone_projIcc hlu (div_le_div_of_nonneg_right hab (by linarith))

/-- Reduction of a scalar control-affine Pontryagin Hamiltonian with quadratic running cost to
`Dynamics.quadControlObjective`. -/
theorem pontryaginHamiltonian_controlAffine_eq_quadControlObjective
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f₀ g : ℝ → H → H) (L₀ d : ℝ → H → ℝ) (B t : ℝ) (x p : H) (v : ℝ) :
    pontryaginHamiltonian (fun s y w ↦ f₀ s y + w • g s y)
        (fun s y w ↦ L₀ s y + B * w ^ 2 + d s y * w) t x p v =
      quadControlObjective B (-(d t x + inner ℝ p (g t x))) (L₀ t x + inner ℝ p (f₀ t x)) v := by
  simp only [pontryaginHamiltonian_apply, quadControlObjective_apply, inner_add_right,
    inner_smul_right]
  ring

/-- Pointwise box minimization of a control-affine Pontryagin Hamiltonian with strictly convex
quadratic control cost `B > 0` is uniquely achieved by `Dynamics.quadControlMinimizer`. -/
theorem isMinOn_pontryaginHamiltonian_controlAffine
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l u : ℝ} (hlu : l ≤ u) (f₀ g : ℝ → H → H) (L₀ d : ℝ → H → ℝ) {B : ℝ} (hB : 0 < B)
    (t : ℝ) (x p : H) :
    IsMinOn (fun v ↦ pontryaginHamiltonian (fun s y w ↦ f₀ s y + w • g s y)
        (fun s y w ↦ L₀ s y + B * w ^ 2 + d s y * w) t x p v) (Icc l u)
      (quadControlMinimizer hlu B (-(d t x + inner ℝ p (g t x)))) := by
  have hfun : (fun v ↦ pontryaginHamiltonian (fun s y w ↦ f₀ s y + w • g s y)
        (fun s y w ↦ L₀ s y + B * w ^ 2 + d s y * w) t x p v) =
      quadControlObjective B (-(d t x + inner ℝ p (g t x))) (L₀ t x + inner ℝ p (f₀ t x)) :=
    funext fun v ↦ pontryaginHamiltonian_controlAffine_eq_quadControlObjective f₀ g L₀ d B t x p v
  exact hfun ▸ isMinOn_quadControlObjective hlu hB _ _

end ScalarBoxControl

/-! ### Separable multi-control quadratic box minimization and quadratic cost splitting -/

section MultiControlBox

/-- Separable multi-control quadratic objective `(∑ i, (B i * v i ^ 2 - a i * v i)) + c` over a
finite control index set `ι`. -/
def separableQuadObjective {ι : Type*} [Fintype ι] (B a : ι → ℝ) (c : ℝ) (v : ι → ℝ) : ℝ :=
  (∑ i, (B i * v i ^ 2 - a i * v i)) + c

lemma separableQuadObjective_def {ι : Type*} [Fintype ι] (B a : ι → ℝ) (c : ℝ) :
    separableQuadObjective B a c = fun v ↦ (∑ i, (B i * v i ^ 2 - a i * v i)) + c := rfl

@[simp, grind =]
lemma separableQuadObjective_apply {ι : Type*} [Fintype ι] (B a : ι → ℝ) (c : ℝ) (v : ι → ℝ) :
    separableQuadObjective B a c v = (∑ i, (B i * v i ^ 2 - a i * v i)) + c := rfl

/-- Coordinatewise box-constrained quadratic minimizer
`fun i ↦ quadControlMinimizer (hlu i) (B i) (a i)`. -/
noncomputable def separableQuadMinimizer {ι : Type*} {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i)
    (B a : ι → ℝ) : ι → ℝ :=
  fun i ↦ quadControlMinimizer (hlu i) (B i) (a i)

lemma separableQuadMinimizer_def {ι : Type*} {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i)
    (B a : ι → ℝ) :
    separableQuadMinimizer hlu B a = fun i ↦ quadControlMinimizer (hlu i) (B i) (a i) := rfl

@[simp, grind =]
lemma separableQuadMinimizer_apply {ι : Type*} {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i)
    (B a : ι → ℝ) (i : ι) :
    separableQuadMinimizer hlu B a i = quadControlMinimizer (hlu i) (B i) (a i) := rfl

/-- `Dynamics.separableQuadMinimizer hlu B a` belongs to the product box. -/
theorem separableQuadMinimizer_mem {ι : Type*} {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i)
    (B a : ι → ℝ) :
    separableQuadMinimizer hlu B a ∈ {v : ι → ℝ | ∀ i, v i ∈ Icc (l i) (u i)} :=
  fun i ↦ quadControlMinimizer_mem_Icc (hlu i) (B i) (a i)

/-- **Strong-convexity gap for separable multi-control quadratic box minimization.** -/
theorem separableQuadObjective_minimizer_add_sum_sq_le {ι : Type*} [Fintype ι]
    {l u B a : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (hB : ∀ i, 0 < B i) (c : ℝ)
    {v : ι → ℝ} (hv : v ∈ {w : ι → ℝ | ∀ i, w i ∈ Icc (l i) (u i)}) :
    separableQuadObjective B a c (separableQuadMinimizer hlu B a) +
        ∑ i, B i * (v i - separableQuadMinimizer hlu B a i) ^ 2 ≤
      separableQuadObjective B a c v := by
  simp only [separableQuadObjective_apply, separableQuadMinimizer_apply]
  have hsum : ∑ i, (quadControlObjective (B i) (a i) 0 (quadControlMinimizer (hlu i) (B i) (a i)) +
        B i * (v i - quadControlMinimizer (hlu i) (B i) (a i)) ^ 2) ≤
      ∑ i, quadControlObjective (B i) (a i) 0 (v i) :=
    Finset.sum_le_sum fun i _ ↦ quadControlObjective_minimizer_add_sq_le (hlu i) (hB i) (hv i)
  simp only [quadControlObjective_apply, add_zero, Finset.sum_add_distrib] at hsum
  linarith

/-- Global optimality of `Dynamics.separableQuadMinimizer` on the product box
`{v | ∀ i, v i ∈ Icc (l i) (u i)}` when `∀ i, 0 < B i`. -/
theorem isMinOn_separableQuadObjective {ι : Type*} [Fintype ι]
    {l u B : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (hB : ∀ i, 0 < B i) (a : ι → ℝ) (c : ℝ) :
    IsMinOn (separableQuadObjective B a c) {v : ι → ℝ | ∀ i, v i ∈ Icc (l i) (u i)}
      (separableQuadMinimizer hlu B a) := by
  rw [isMinOn_iff]
  intro v hv
  have hgap := separableQuadObjective_minimizer_add_sum_sq_le (a := a) hlu hB c hv
  have hsq : 0 ≤ ∑ i, B i * (v i - separableQuadMinimizer hlu B a i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hB i).le (sq_nonneg _)
  linarith

/-- Uniqueness of the minimizer of `separableQuadObjective B a c` on the product box. -/
theorem eq_separableQuadMinimizer_of_isMinOn {ι : Type*} [Fintype ι]
    {l u B a : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (hB : ∀ i, 0 < B i) (c : ℝ)
    {v : ι → ℝ} (hv : v ∈ {w : ι → ℝ | ∀ i, w i ∈ Icc (l i) (u i)})
    (hmin : IsMinOn (separableQuadObjective B a c)
      {w : ι → ℝ | ∀ i, w i ∈ Icc (l i) (u i)} v) :
    v = separableQuadMinimizer hlu B a := by
  have hle := isMinOn_iff.mp hmin _ (separableQuadMinimizer_mem hlu B a)
  have hgap := separableQuadObjective_minimizer_add_sum_sq_le (a := a) hlu hB c hv
  have hsum_zero : ∑ i, B i * (v i - separableQuadMinimizer hlu B a i) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hB i).le (sq_nonneg _))
  ext i
  have hi : B i * (v i - separableQuadMinimizer hlu B a i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hB j).le (sq_nonneg _)).mp hsum_zero i (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (hB i).ne'))

/-- Complete characterization of minimizers of `separableQuadObjective B a c` on the product box. -/
theorem isMinOn_separableQuadObjective_iff {ι : Type*} [Fintype ι]
    {l u B a : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (hB : ∀ i, 0 < B i) (c : ℝ)
    {v : ι → ℝ} (hv : v ∈ {w : ι → ℝ | ∀ i, w i ∈ Icc (l i) (u i)}) :
    IsMinOn (separableQuadObjective B a c) {w : ι → ℝ | ∀ i, w i ∈ Icc (l i) (u i)} v ↔
      v = separableQuadMinimizer hlu B a :=
  ⟨eq_separableQuadMinimizer_of_isMinOn hlu hB c hv,
    fun h ↦ h ▸ isMinOn_separableQuadObjective hlu hB a c⟩

/-- Uniform `sup`-metric Lipschitz bound for `separableQuadMinimizer hlu B` with respect to the
linear coefficient vector `a` when all quadratic weights satisfy `0 < B_min ≤ B i`. -/
theorem dist_separableQuadMinimizer_le {ι : Type*} [Fintype ι]
    {l u B : ι → ℝ} (hlu : ∀ i, l i ≤ u i) {B_min : ℝ} (hB_min : 0 < B_min)
    (hB : ∀ i, B_min ≤ B i) (a₁ a₂ : ι → ℝ) :
    dist (separableQuadMinimizer hlu B a₁) (separableQuadMinimizer hlu B a₂) ≤
      dist a₁ a₂ / (2 * B_min) := by
  have h2B_min : 0 < 2 * B_min := by linarith
  rw [dist_pi_le_iff (div_nonneg dist_nonneg h2B_min.le)]
  intro i
  have hBi : 0 < B i := lt_of_lt_of_le hB_min (hB i)
  calc
    dist (separableQuadMinimizer hlu B a₁ i) (separableQuadMinimizer hlu B a₂ i)
        = |quadControlMinimizer (hlu i) (B i) (a₁ i) -
            quadControlMinimizer (hlu i) (B i) (a₂ i)| := Real.dist_eq _ _
    _ ≤ |a₁ i - a₂ i| / (2 * B i) := abs_quadControlMinimizer_sub_le (hlu i) hBi (a₁ i) (a₂ i)
    _ ≤ dist a₁ a₂ / (2 * B i) := by gcongr; rw [← Real.dist_eq]; exact dist_le_pi_dist a₁ a₂ i
    _ ≤ dist a₁ a₂ / (2 * B_min) :=
          div_le_div_of_nonneg_left dist_nonneg h2B_min (by linarith [hB i])

/-- **Exact completion-of-squares identity for quadratic cost splitting.** For `0 < B₁`, `0 < B₂`
and any `u₁ + u₂ = S`, the total quadratic cost `B₁ * u₁ ^ 2 + B₂ * u₂ ^ 2` equals the parallel
harmonic cost `(B₁ * B₂ / (B₁ + B₂)) * S ^ 2` plus `(B₁ + B₂) * (u₁ - B₂ / (B₁ + B₂) * S) ^ 2`. -/
theorem quadCostSplit_eq_add_sq {B₁ B₂ u₁ u₂ S : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hsum : u₁ + u₂ = S) :
    B₁ * u₁ ^ 2 + B₂ * u₂ ^ 2 =
      (B₁ * B₂ / (B₁ + B₂)) * S ^ 2 + (B₁ + B₂) * (u₁ - B₂ / (B₁ + B₂) * S) ^ 2 := by
  have hB12 : B₁ + B₂ ≠ 0 := by linarith
  rw [show u₂ = S - u₁ by linarith]; field_simp [hB12]; ring

/-- The optimal proportional split `(B₂ / (B₁ + B₂) * S, B₁ / (B₁ + B₂) * S)` sums to `S` and
attains the exact parallel quadratic cost `(B₁ * B₂ / (B₁ + B₂)) * S ^ 2`. -/
theorem quadCostSplit_optimal_value {B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (S : ℝ) :
    B₂ / (B₁ + B₂) * S + B₁ / (B₁ + B₂) * S = S ∧
      B₁ * (B₂ / (B₁ + B₂) * S) ^ 2 + B₂ * (B₁ / (B₁ + B₂) * S) ^ 2 =
        (B₁ * B₂ / (B₁ + B₂)) * S ^ 2 := by
  have hB12 : B₁ + B₂ ≠ 0 := by linarith
  exact ⟨by field_simp [hB12]; ring, by field_simp [hB12]; ring⟩

/-- **Global optimality and uniqueness of proportional quadratic cost splitting.** For `0 < B₁`,
`0 < B₂`, and `u₁ + u₂ = S`, `(B₁ * B₂ / (B₁ + B₂)) * S ^ 2 ≤ B₁ * u₁ ^ 2 + B₂ * u₂ ^ 2`, with
equality iff `u₁ = B₂ / (B₁ + B₂) * S ∧ u₂ = B₁ / (B₁ + B₂) * S`. -/
theorem quadCostSplit_le {B₁ B₂ u₁ u₂ S : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hsum : u₁ + u₂ = S) :
    (B₁ * B₂ / (B₁ + B₂)) * S ^ 2 ≤ B₁ * u₁ ^ 2 + B₂ * u₂ ^ 2 ∧
      (B₁ * u₁ ^ 2 + B₂ * u₂ ^ 2 = (B₁ * B₂ / (B₁ + B₂)) * S ^ 2 ↔
        u₁ = B₂ / (B₁ + B₂) * S ∧ u₂ = B₁ / (B₁ + B₂) * S) := by
  have hid := quadCostSplit_eq_add_sq hB₁ hB₂ hsum
  have hB12 : 0 < B₁ + B₂ := by linarith
  refine ⟨by linarith [mul_nonneg hB12.le (sq_nonneg (u₁ - B₂ / (B₁ + B₂) * S))],
    ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ (quadCostSplit_optimal_value hB₁ hB₂ S).2⟩⟩
  have hsq : (B₁ + B₂) * (u₁ - B₂ / (B₁ + B₂) * S) ^ 2 = 0 := by linarith
  have hu₁ : u₁ = B₂ / (B₁ + B₂) * S :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left hB12.ne'))
  exact ⟨hu₁, by linarith [(quadCostSplit_optimal_value hB₁ hB₂ S).1]⟩

/-- **Strict parallel-resistor quadratic cost reduction.** For `0 < B₁`, `0 < B₂`, and any nonzero
total effort `S ≠ 0`, `(B₁ * B₂ / (B₁ + B₂)) * S ^ 2 < min (B₁ * S ^ 2) (B₂ * S ^ 2)`. -/
theorem quadCostSplit_lt_min {B₁ B₂ S : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hS : S ≠ 0) :
    (B₁ * B₂ / (B₁ + B₂)) * S ^ 2 < min (B₁ * S ^ 2) (B₂ * S ^ 2) := by
  have hS2 : 0 < S ^ 2 := sq_pos_of_ne_zero hS
  have hB12 : 0 < B₁ + B₂ := by linarith
  exact lt_min (mul_lt_mul_of_pos_right ((div_lt_iff₀ hB12).mpr (by nlinarith)) hS2)
    (mul_lt_mul_of_pos_right ((div_lt_iff₀ hB12).mpr (by nlinarith)) hS2)

end MultiControlBox

/-! ### Abstract Forward-Backward Sweep Method (FBSM) contraction and convergence -/

section ForwardBackwardSweep

/-- Restriction of a self-map `Φ` on a forward-invariant set `K` satisfying an `L`-Lipschitz bound
with `0 ≤ L < 1` is `ContractingWith (NNReal.mk L hL0)`. -/
theorem contractingWith_restrict_fbsm {M : Type*} [MetricSpace M] {K : Set M} {Φ : M → M} {L : ℝ}
    (hMaps : MapsTo Φ K K) (hLip : ∀ u ∈ K, ∀ v ∈ K, dist (Φ u) (Φ v) ≤ L * dist u v)
    (hL0 : 0 ≤ L) (hL1 : L < 1) :
    ContractingWith (NNReal.mk L hL0) (hMaps.restrict Φ K K) :=
  ⟨by exact_mod_cast hL1, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ hLip u.val u.property v.val
      v.property⟩

/-- **Geometric error bound for iterates of a contractive (or Lipschitz) sweep operator** on a
forward-invariant subset `K` of a metric space. -/
theorem dist_iterate_fbsm_le {M : Type*} [MetricSpace M] {K : Set M} {Φ : M → M} {L : ℝ}
    (hMaps : MapsTo Φ K K) (hLip : ∀ u ∈ K, ∀ v ∈ K, dist (Φ u) (Φ v) ≤ L * dist u v)
    (hL0 : 0 ≤ L) {u₀ u_star : M} (hu₀ : u₀ ∈ K) (hu_star : u_star ∈ K)
    (hfix : Φ u_star = u_star) (n : ℕ) :
    dist (Φ^[n] u₀) u_star ≤ L ^ n * dist u₀ u_star := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      calc
        dist (Φ (Φ^[k] u₀)) u_star = dist (Φ (Φ^[k] u₀)) (Φ u_star) := by rw [hfix]
        _ ≤ L * dist (Φ^[k] u₀) u_star := hLip _ (hMaps.iterate k hu₀) _ hu_star
        _ ≤ L * (L ^ k * dist u₀ u_star) := mul_le_mul_of_nonneg_left ih hL0

/-- **Convergence of unrelaxed FBSM iterates** from any `u₀ ∈ K` to a fixed point `u_star ∈ K`
when `0 ≤ L < 1`. -/
theorem tendsto_iterate_fbsm {M : Type*} [MetricSpace M] {K : Set M} {Φ : M → M} {L : ℝ}
    (hMaps : MapsTo Φ K K) (hLip : ∀ u ∈ K, ∀ v ∈ K, dist (Φ u) (Φ v) ≤ L * dist u v)
    (hL0 : 0 ≤ L) (hL1 : L < 1) {u₀ u_star : M} (hu₀ : u₀ ∈ K) (hu_star : u_star ∈ K)
    (hfix : Φ u_star = u_star) :
    Tendsto (fun n ↦ Φ^[n] u₀) atTop (𝓝 u_star) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hupper : Tendsto (fun n : ℕ ↦ L ^ n * dist u₀ u_star) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hL0 hL1).mul_const (dist u₀ u_star)
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (dist_iterate_fbsm_le hMaps hLip hL0 hu₀ hu_star hfix) hupper

/-- **Existence and uniqueness of a fixed point for a contractive FBSM sweep operator** on a closed
nonempty subset `K` of a complete metric space `M`. -/
theorem existsUnique_fixedPoint_fbsm {M : Type*} [MetricSpace M] [CompleteSpace M]
    {K : Set M} (hK : IsClosed K) (hKne : K.Nonempty) {Φ : M → M} {L : ℝ}
    (hMaps : MapsTo Φ K K) (hLip : ∀ u ∈ K, ∀ v ∈ K, dist (Φ u) (Φ v) ≤ L * dist u v)
    (hL0 : 0 ≤ L) (hL1 : L < 1) :
    ∃! u, u ∈ K ∧ Φ u = u := by
  have hcontr := contractingWith_restrict_fbsm hMaps hLip hL0 hL1
  obtain ⟨u₀, hu₀⟩ := hKne
  obtain ⟨u_star, hu_star, hfix, -, -⟩ :=
    hcontr.exists_fixedPoint' hK.isComplete hMaps hu₀ (edist_ne_top u₀ (Φ u₀))
  refine ⟨u_star, ⟨hu_star, hfix⟩, fun v ⟨hvK, hvfix⟩ ↦ ?_⟩
  exact congrArg Subtype.val <| hcontr.fixedPoint_unique' (x := ⟨v, hvK⟩) (y := ⟨u_star, hu_star⟩)
    (Subtype.ext hvfix) (Subtype.ext hfix)

/-- Composite **Forward-Backward Sweep operator** `u ↦ R (F u) (G u (F u))` coupling a forward state
solver `F : M → X`, a backward adjoint solver `G : M → X → Y`, and a control update map
`R : X → Y → M`. -/
def fbsmSweep {M X Y : Type*} (F : M → X) (G : M → X → Y) (R : X → Y → M) (u : M) : M :=
  R (F u) (G u (F u))

lemma fbsmSweep_def {M X Y : Type*} (F : M → X) (G : M → X → Y) (R : X → Y → M) :
    fbsmSweep F G R = fun u ↦ R (F u) (G u (F u)) := rfl

@[simp, grind =]
lemma fbsmSweep_apply {M X Y : Type*} (F : M → X) (G : M → X → Y) (R : X → Y → M) (u : M) :
    fbsmSweep F G R u = R (F u) (G u (F u)) := rfl

/-- **Composite Lipschitz bound for the coupled Forward-Backward Sweep operator**
`Φ u = R (F u) (G u (F u))`: Lipschitz constant `L_Rx * L_F + L_Rp * (L_Gu + L_Gx * L_F)` on `K`.
-/
theorem dist_fbsmSweep_le {M X Y : Type*} [MetricSpace M] [MetricSpace X] [MetricSpace Y]
    {K : Set M} {F : M → X} {G : M → X → Y} {R : X → Y → M}
    {L_F L_Gu L_Gx L_Rx L_Rp : ℝ} (hL_Gx : 0 ≤ L_Gx) (hL_Rx : 0 ≤ L_Rx) (hL_Rp : 0 ≤ L_Rp)
    (hF : ∀ u ∈ K, ∀ v ∈ K, dist (F u) (F v) ≤ L_F * dist u v)
    (hG : ∀ u ∈ K, ∀ v ∈ K,
      dist (G u (F u)) (G v (F v)) ≤ L_Gu * dist u v + L_Gx * dist (F u) (F v))
    (hR : ∀ u ∈ K, ∀ v ∈ K,
      dist (R (F u) (G u (F u))) (R (F v) (G v (F v))) ≤
        L_Rx * dist (F u) (F v) + L_Rp * dist (G u (F u)) (G v (F v)))
    {u v : M} (hu : u ∈ K) (hv : v ∈ K) :
    dist (fbsmSweep F G R u) (fbsmSweep F G R v) ≤
      (L_Rx * L_F + L_Rp * (L_Gu + L_Gx * L_F)) * dist u v := by
  have h1 := hR u hu v hv
  have h2 := hG u hu v hv
  have h3 := hF u hu v hv
  have h4 := mul_le_mul_of_nonneg_left h3 hL_Rx
  have h5 := mul_le_mul_of_nonneg_left h3 hL_Gx
  have h6 : L_Rp * dist (G u (F u)) (G v (F v)) ≤
      L_Rp * (L_Gu * dist u v + L_Gx * (L_F * dist u v)) :=
    mul_le_mul_of_nonneg_left (by linarith) hL_Rp
  simp only [fbsmSweep_apply]
  linarith

/-- **Coupled FBSM existence, uniqueness, and geometric convergence theorem.** If `fbsmSweep F G R`
preserves a closed nonempty subset `K` of a complete metric space and satisfies
`L_Φ = L_Rx * L_F + L_Rp * (L_Gu + L_Gx * L_F) < 1`, then there is a unique fixed point `u_star ∈ K`
and every iterate sequence from `u₀ ∈ K` converges geometrically to `u_star`. -/
theorem existsUnique_fixedPoint_coupled_fbsm
    {M X Y : Type*} [MetricSpace M] [CompleteSpace M] [MetricSpace X] [MetricSpace Y]
    {K : Set M} (hK : IsClosed K) (hKne : K.Nonempty)
    {F : M → X} {G : M → X → Y} {R : X → Y → M}
    {L_F L_Gu L_Gx L_Rx L_Rp : ℝ}
    (hL_F : 0 ≤ L_F) (hL_Gu : 0 ≤ L_Gu) (hL_Gx : 0 ≤ L_Gx) (hL_Rx : 0 ≤ L_Rx) (hL_Rp : 0 ≤ L_Rp)
    (hMaps : MapsTo (fbsmSweep F G R) K K)
    (hF : ∀ u ∈ K, ∀ v ∈ K, dist (F u) (F v) ≤ L_F * dist u v)
    (hG : ∀ u ∈ K, ∀ v ∈ K,
      dist (G u (F u)) (G v (F v)) ≤ L_Gu * dist u v + L_Gx * dist (F u) (F v))
    (hR : ∀ u ∈ K, ∀ v ∈ K,
      dist (R (F u) (G u (F u))) (R (F v) (G v (F v))) ≤
        L_Rx * dist (F u) (F v) + L_Rp * dist (G u (F u)) (G v (F v)))
    (hcontr : L_Rx * L_F + L_Rp * (L_Gu + L_Gx * L_F) < 1) :
    let L_Φ := L_Rx * L_F + L_Rp * (L_Gu + L_Gx * L_F)
    ∃ u_star ∈ K, fbsmSweep F G R u_star = u_star ∧
      (∀ v ∈ K, fbsmSweep F G R v = v → v = u_star) ∧
      ∀ u₀ ∈ K,
        (∀ n : ℕ, dist ((fbsmSweep F G R)^[n] u₀) u_star ≤ L_Φ ^ n * dist u₀ u_star) ∧
        Tendsto (fun n ↦ (fbsmSweep F G R)^[n] u₀) atTop (𝓝 u_star) := by
  intro L_Φ
  have hL0 : 0 ≤ L_Φ := by positivity
  have hLip : ∀ u ∈ K, ∀ v ∈ K, dist (fbsmSweep F G R u) (fbsmSweep F G R v) ≤ L_Φ * dist u v :=
    fun u hu v hv ↦ dist_fbsmSweep_le hL_Gx hL_Rx hL_Rp hF hG hR hu hv
  obtain ⟨u_star, ⟨hu_star, hfix⟩, huniq⟩ :=
    existsUnique_fixedPoint_fbsm hK hKne hMaps hLip hL0 hcontr
  exact ⟨u_star, hu_star, hfix, fun v hvK hvfix ↦ huniq v ⟨hvK, hvfix⟩,
    fun u₀ hu₀ ↦ ⟨dist_iterate_fbsm_le hMaps hLip hL0 hu₀ hu_star hfix,
      tendsto_iterate_fbsm hMaps hLip hL0 hcontr hu₀ hu_star hfix⟩⟩

/-- **Relaxed (Krasnoselskii–Mann / Lenhart–Workman convex-combination) sweep operator**
`u ↦ (1 - ω) • u + ω • Φ u` with relaxation parameter `ω : ℝ`. -/
def relaxedSweep {E : Type*} [AddCommGroup E] [Module ℝ E] (ω : ℝ) (Φ : E → E) (u : E) : E :=
  (1 - ω) • u + ω • Φ u

lemma relaxedSweep_def {E : Type*} [AddCommGroup E] [Module ℝ E] (ω : ℝ) (Φ : E → E) :
    relaxedSweep ω Φ = fun u ↦ (1 - ω) • u + ω • Φ u := rfl

@[simp, grind =]
lemma relaxedSweep_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (ω : ℝ) (Φ : E → E) (u : E) :
    relaxedSweep ω Φ u = (1 - ω) • u + ω • Φ u := rfl

lemma relaxedSweep_one {E : Type*} [AddCommGroup E] [Module ℝ E] (Φ : E → E) (u : E) :
    relaxedSweep 1 Φ u = Φ u := by simp [relaxedSweep_apply]

/-- Convexity preserves forward-invariance under `relaxedSweep ω Φ` for `ω ∈ Icc 0 1`. -/
theorem mapsTo_relaxedSweep {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    (hK_conv : Convex ℝ K) {Φ : E → E} (hMaps : MapsTo Φ K K) {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 1) :
    MapsTo (relaxedSweep ω Φ) K K := fun _ hu ↦
  hK_conv hu (hMaps hu) (sub_nonneg.mpr hω.2) hω.1 (sub_add_cancel 1 ω)

/-- For any nonzero relaxation weight `ω ≠ 0`, `relaxedSweep ω Φ` and `Φ` have the exact same fixed
points. -/
theorem isFixedPt_relaxedSweep_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {ω : ℝ} (hω : ω ≠ 0)
    (Φ : E → E) (u : E) :
    relaxedSweep ω Φ u = u ↔ Φ u = u := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [relaxedSweep_apply, h, ← add_smul, sub_add_cancel, one_smul]⟩
  have hdiff : ω • (Φ u - u) = 0 := by
    calc
      ω • (Φ u - u) = (1 - ω) • u + ω • Φ u - u := by module
      _ = 0 := sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hω)

/-- **Lipschitz contraction factor of `relaxedSweep ω Φ`**: if `Φ` is `L`-Lipschitz on `K` and
`ω ∈ Icc 0 1`, then `relaxedSweep ω Φ` is `(1 - ω * (1 - L))`-Lipschitz on `K`. -/
theorem dist_relaxedSweep_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {Φ : E → E} {L ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 1)
    (hLip : ∀ u ∈ K, ∀ v ∈ K, dist (Φ u) (Φ v) ≤ L * dist u v)
    {u v : E} (hu : u ∈ K) (hv : v ∈ K) :
    dist (relaxedSweep ω Φ u) (relaxedSweep ω Φ v) ≤ (1 - ω * (1 - L)) * dist u v := by
  rw [dist_eq_norm, relaxedSweep_apply, relaxedSweep_apply,
    show ((1 - ω) • u + ω • Φ u) - ((1 - ω) • v + ω • Φ v) =
      (1 - ω) • (u - v) + ω • (Φ u - Φ v) by module]
  have htri := norm_add_le ((1 - ω) • (u - v)) (ω • (Φ u - Φ v))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hω.2),
    Real.norm_of_nonneg hω.1, ← dist_eq_norm u v, ← dist_eq_norm (Φ u) (Φ v)] at htri
  linarith [mul_le_mul_of_nonneg_left (hLip u hu v hv) hω.1]

/-- **Relaxed FBSM contraction, shared unique fixed point, and geometric convergence.** On a closed,
convex, nonempty subset `K` of a real Banach space `E`, if `Φ` preserves `K` and is `L`-Lipschitz on
`K` (`0 ≤ L < 1`), then for any `ω ∈ Ioc 0 1`, `relaxedSweep ω Φ` contracts on `K` with factor
`1 - ω * (1 - L) < 1`, shares the unique fixed point `u_star ∈ K` with `Φ`, and converges
geometrically from every `u₀ ∈ K`. -/
theorem existsUnique_fixedPoint_relaxedSweep
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hKne : K.Nonempty)
    {Φ : E → E} {L ω : ℝ} (hMaps : MapsTo Φ K K)
    (hLip : ∀ u ∈ K, ∀ v ∈ K, dist (Φ u) (Φ v) ≤ L * dist u v)
    (hL0 : 0 ≤ L) (hL1 : L < 1) (hω : ω ∈ Ioc (0 : ℝ) 1) :
    let L_ω := 1 - ω * (1 - L)
    0 ≤ L_ω ∧ L_ω < 1 ∧
      ∃ u_star ∈ K, Φ u_star = u_star ∧ relaxedSweep ω Φ u_star = u_star ∧
        (∀ v ∈ K, Φ v = v → v = u_star) ∧
        (∀ v ∈ K, relaxedSweep ω Φ v = v → v = u_star) ∧
        ∀ u₀ ∈ K,
          (∀ n : ℕ, dist ((relaxedSweep ω Φ)^[n] u₀) u_star ≤ L_ω ^ n * dist u₀ u_star) ∧
          Tendsto (fun n ↦ (relaxedSweep ω Φ)^[n] u₀) atTop (𝓝 u_star) := by
  intro L_ω
  have hL_ω0 : 0 ≤ L_ω := by dsimp only [L_ω]; nlinarith [hω.1, hω.2]
  have hL_ω1 : L_ω < 1 := by dsimp only [L_ω]; nlinarith [hω.1, hL1]
  have hMaps_ω := mapsTo_relaxedSweep hK_conv hMaps ⟨hω.1.le, hω.2⟩
  have hLip_ω : ∀ u ∈ K, ∀ v ∈ K,
      dist (relaxedSweep ω Φ u) (relaxedSweep ω Φ v) ≤ L_ω * dist u v :=
    fun u hu v hv ↦ dist_relaxedSweep_le ⟨hω.1.le, hω.2⟩ hLip hu hv
  obtain ⟨u_star, ⟨hu_star, hfix_ω⟩, huniq_ω⟩ :=
    existsUnique_fixedPoint_fbsm hK_closed hKne hMaps_ω hLip_ω hL_ω0 hL_ω1
  have hfix : Φ u_star = u_star := (isFixedPt_relaxedSweep_iff hω.1.ne' Φ u_star).mp hfix_ω
  refine ⟨hL_ω0, hL_ω1, u_star, hu_star, hfix, hfix_ω,
    fun v hvK hvfix ↦ huniq_ω v ⟨hvK, (isFixedPt_relaxedSweep_iff hω.1.ne' Φ v).mpr hvfix⟩,
    fun v hvK hvfix ↦ huniq_ω v ⟨hvK, hvfix⟩,
    fun u₀ hu₀ ↦ ⟨dist_iterate_fbsm_le hMaps_ω hLip_ω hL_ω0 hu₀ hu_star hfix_ω,
      tendsto_iterate_fbsm hMaps_ω hLip_ω hL_ω0 hL_ω1 hu₀ hu_star hfix_ω⟩⟩

/-- **Explicit small-horizon contraction inequality** for coupled FBSM under Grönwall-linear horizon
bounds `L_F ≤ C_F * T`, `L_Gu ≤ C_Gu * T`, `L_Gx ≤ C_Gx * T` on `0 ≤ T ≤ T_max`. -/
theorem fbsm_lipschitz_lt_one_of_horizon_bound
    {C_F C_Gu C_Gx L_Rx L_Rp L_F L_Gu L_Gx T T_max : ℝ}
    (hC_F : 0 ≤ C_F) (hC_Gx : 0 ≤ C_Gx) (hL_Rx : 0 ≤ L_Rx) (hL_Rp : 0 ≤ L_Rp)
    (hL_F0 : 0 ≤ L_F) (hT0 : 0 ≤ T) (hT_max : T ≤ T_max)
    (hF_bnd : L_F ≤ C_F * T) (hGu_bnd : L_Gu ≤ C_Gu * T) (hGx_bnd : L_Gx ≤ C_Gx * T)
    (hsmall : T * (L_Rx * C_F + L_Rp * (C_Gu + C_Gx * C_F * T_max)) < 1) :
    L_Rx * L_F + L_Rp * (L_Gu + L_Gx * L_F) < 1 := by
  have hprod : L_Gx * L_F ≤ C_Gx * C_F * T_max * T := by
    have h1 : L_Gx * L_F ≤ (C_Gx * T) * (C_F * T) := by
      rcases le_total 0 L_Gx with hGx0 | hGx0
      · exact mul_le_mul hGx_bnd hF_bnd hL_F0 (mul_nonneg hC_Gx hT0)
      · exact (mul_nonpos_of_nonpos_of_nonneg hGx0 hL_F0).trans (by positivity)
    have hT_sq : T * T ≤ T_max * T := mul_le_mul_of_nonneg_right hT_max hT0
    have hcoeff : 0 ≤ C_Gx * C_F := mul_nonneg hC_Gx hC_F
    nlinarith
  have hRx := mul_le_mul_of_nonneg_left hF_bnd hL_Rx
  have hRp := mul_le_mul_of_nonneg_left (add_le_add hGu_bnd hprod) hL_Rp
  linarith

/-- **Unconditional existence of a strictly positive small-horizon contraction threshold `T₀ > 0`**
for any nonnegative Grönwall sensitivity constants `C_F, C_Gu, C_Gx, L_Rx, L_Rp`. -/
theorem exists_small_horizon_fbsm_contraction
    {C_F C_Gu C_Gx L_Rx L_Rp : ℝ}
    (hC_F : 0 ≤ C_F) (hC_Gu : 0 ≤ C_Gu) (hC_Gx : 0 ≤ C_Gx)
    (hL_Rx : 0 ≤ L_Rx) (hL_Rp : 0 ≤ L_Rp) :
    ∃ T₀ > 0, ∀ {T L_F L_Gu L_Gx : ℝ}, 0 ≤ T → T < T₀ → 0 ≤ L_F →
      L_F ≤ C_F * T → L_Gu ≤ C_Gu * T → L_Gx ≤ C_Gx * T →
      L_Rx * L_F + L_Rp * (L_Gu + L_Gx * L_F) < 1 := by
  let D : ℝ := L_Rx * C_F + L_Rp * (C_Gu + C_Gx * C_F) + 1
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨min 1 (1 / D), lt_min zero_lt_one (one_div_pos.mpr hD), ?_⟩
  intro T L_F L_Gu L_Gx hT0 hT_lt hL_F0 hF_bnd hGu_bnd hGx_bnd
  have hTD : T * D < 1 := by linarith [(lt_div_iff₀ hD).mp (lt_min_iff.mp hT_lt).2]
  exact fbsm_lipschitz_lt_one_of_horizon_bound hC_F hC_Gx hL_Rx hL_Rp hL_F0 hT0
    (lt_min_iff.mp hT_lt).1.le hF_bnd hGu_bnd hGx_bnd (by dsimp only [D] at hTD; nlinarith)

/-- **Small-horizon coupled FBSM convergence corollary.** Under Grönwall-linear horizon bounds on
`0 ≤ T ≤ T_max` satisfying `T * (L_Rx * C_F + L_Rp * (C_Gu + C_Gx * C_F * T_max)) < 1`, the coupled
FBSM operator has a unique fixed point in `K` and converges geometrically from every `u₀ ∈ K`. -/
theorem existsUnique_fixedPoint_coupled_fbsm_small_horizon
    {M X Y : Type*} [MetricSpace M] [CompleteSpace M] [MetricSpace X] [MetricSpace Y]
    {K : Set M} (hK : IsClosed K) (hKne : K.Nonempty)
    {F : M → X} {G : M → X → Y} {R : X → Y → M}
    {C_F C_Gu C_Gx L_Rx L_Rp L_F L_Gu L_Gx T T_max : ℝ}
    (hC_F : 0 ≤ C_F) (hC_Gx : 0 ≤ C_Gx)
    (hL_F : 0 ≤ L_F) (hL_Gu : 0 ≤ L_Gu) (hL_Gx : 0 ≤ L_Gx) (hL_Rx : 0 ≤ L_Rx) (hL_Rp : 0 ≤ L_Rp)
    (hT0 : 0 ≤ T) (hT_max : T ≤ T_max)
    (hF_bnd : L_F ≤ C_F * T) (hGu_bnd : L_Gu ≤ C_Gu * T) (hGx_bnd : L_Gx ≤ C_Gx * T)
    (hsmall : T * (L_Rx * C_F + L_Rp * (C_Gu + C_Gx * C_F * T_max)) < 1)
    (hMaps : MapsTo (fbsmSweep F G R) K K)
    (hF : ∀ u ∈ K, ∀ v ∈ K, dist (F u) (F v) ≤ L_F * dist u v)
    (hG : ∀ u ∈ K, ∀ v ∈ K,
      dist (G u (F u)) (G v (F v)) ≤ L_Gu * dist u v + L_Gx * dist (F u) (F v))
    (hR : ∀ u ∈ K, ∀ v ∈ K,
      dist (R (F u) (G u (F u))) (R (F v) (G v (F v))) ≤
        L_Rx * dist (F u) (F v) + L_Rp * dist (G u (F u)) (G v (F v))) :
    let L_Φ := L_Rx * L_F + L_Rp * (L_Gu + L_Gx * L_F)
    ∃ u_star ∈ K, fbsmSweep F G R u_star = u_star ∧
      (∀ v ∈ K, fbsmSweep F G R v = v → v = u_star) ∧
      ∀ u₀ ∈ K,
        (∀ n : ℕ, dist ((fbsmSweep F G R)^[n] u₀) u_star ≤ L_Φ ^ n * dist u₀ u_star) ∧
        Tendsto (fun n ↦ (fbsmSweep F G R)^[n] u₀) atTop (𝓝 u_star) :=
  existsUnique_fixedPoint_coupled_fbsm hK hKne hL_F hL_Gu hL_Gx hL_Rx hL_Rp hMaps hF hG hR
    (fbsm_lipschitz_lt_one_of_horizon_bound hC_F hC_Gx hL_Rx hL_Rp hL_F hT0 hT_max
      hF_bnd hGu_bnd hGx_bnd hsmall)

end ForwardBackwardSweep

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete scalar witness on `[0, 1]` at `B = 1` exhibiting all three optimality regimes:
lower saturation (`a = -1`, minimizer `0`), strict interior optimum (`a = 1`, minimizer `1 / 2` with
vanishing derivative), and upper saturation (`a = 3`, minimizer `1`). -/
theorem witness_quadControlMinimizer_three_regimes :
    quadControlMinimizer (zero_le_one : (0 : ℝ) ≤ 1) 1 (-1) = 0 ∧
      quadControlMinimizer (zero_le_one : (0 : ℝ) ≤ 1) 1 1 = 1 / 2 ∧
      HasDerivAt (quadControlObjective 1 1 0) 0 (1 / 2) ∧
      quadControlMinimizer (zero_le_one : (0 : ℝ) ≤ 1) 1 3 = 1 := by
  have heq : quadControlMinimizer (zero_le_one : (0 : ℝ) ≤ 1) 1 1 = 1 / 2 := by
    linarith [quadControlMinimizer_eq_div_of_mem (zero_le_one : (0 : ℝ) ≤ 1) zero_lt_one
      (a := 1) ⟨by norm_num, by norm_num⟩]
  have hmem : quadControlMinimizer (zero_le_one : (0 : ℝ) ≤ 1) 1 1 ∈ Ioo (0 : ℝ) 1 :=
    (quadControlMinimizer_mem_Ioo_iff zero_le_one zero_lt_one).mpr ⟨by norm_num, by norm_num⟩
  exact ⟨quadControlMinimizer_eq_left_of_le zero_le_one zero_lt_one (by norm_num), heq,
    heq ▸ hasDerivAt_quadControlObjective_zero_of_mem_Ioo zero_le_one zero_lt_one (c := 0) hmem,
    quadControlMinimizer_eq_right_of_ge zero_le_one zero_lt_one (by norm_num)⟩

/-- Concrete two-control quadratic cost splitting witness (`B₁ = 1`, `B₂ = 2`, total effort
`S = 3`): the proportional split `(2, 1)` attains cost `6 < min 9 18`. -/
theorem witness_quadCostSplit_strict_reduction :
    (1 : ℝ) * 2 ^ 2 + 2 * 1 ^ 2 = ((1 : ℝ) * 2 / (1 + 2)) * 3 ^ 2 ∧
      ((1 : ℝ) * 2 / (1 + 2)) * 3 ^ 2 < min ((1 : ℝ) * 3 ^ 2) ((2 : ℝ) * 3 ^ 2) :=
  ⟨by norm_num, quadCostSplit_lt_min zero_lt_one two_pos (by norm_num)⟩

/-- Active contractive FBSM witness on `Icc (0 : ℝ) 1`: `Φ u = (1 / 2) * u + 1 / 4` preserves
`Icc 0 1`, contracts with factor `1 / 2`, has unique fixed point `1 / 2`, and its `ω = 1 / 2`
relaxed iterates converge geometrically to `1 / 2` with factor `3 / 4`. -/
theorem witness_fbsm_contraction_and_relaxed :
    let Φ : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u + 1 / 4
    (∀ v ∈ Icc (0 : ℝ) 1, Φ v = v ↔ v = 1 / 2) ∧
      Tendsto (fun n ↦ Φ^[n] (0 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) ∧
      Tendsto (fun n ↦ (relaxedSweep (1 / 2 : ℝ) Φ)^[n] (0 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  intro Φ
  have hMaps : MapsTo Φ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun _ hu ↦
    ⟨by dsimp only [Φ]; linarith [hu.1], by dsimp only [Φ]; linarith [hu.2]⟩
  have hLip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      dist (Φ u) (Φ v) ≤ (1 / 2 : ℝ) * dist u v := fun u _ v _ ↦ by
    dsimp only [Φ]
    rw [Real.dist_eq, Real.dist_eq,
      show (1 / 2 : ℝ) * u + 1 / 4 - ((1 / 2 : ℝ) * v + 1 / 4) = (1 / 2 : ℝ) * (u - v) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hfix : Φ (1 / 2) = 1 / 2 := by dsimp only [Φ]; norm_num
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨-, -, u_star, -, -, -, huniq, -, hconv⟩ :=
    existsUnique_fixedPoint_relaxedSweep (ω := (1 / 2 : ℝ)) isClosed_Icc (convex_Icc (0 : ℝ) 1)
      ⟨0, h0⟩ hMaps hLip (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
  have hu_eq : u_star = 1 / 2 := (huniq (1 / 2) hmem hfix).symm
  exact ⟨fun v _ ↦ ⟨fun hfv ↦ by dsimp only [Φ] at hfv; linarith, fun hv_eq ↦ hv_eq ▸ hfix⟩,
    tendsto_iterate_fbsm hMaps hLip (by norm_num) (by norm_num) h0 hmem hfix,
    hu_eq ▸ (hconv 0 h0).2⟩

/-- **Sharpness counterexample at `L = 1`**: on the closed convex nonempty set `Icc (0 : ℝ) 1`, the
identity map `id` is `1`-Lipschitz and preserves `Icc 0 1`, yet fails uniqueness of fixed points
(`0` and `1` are distinct fixed points). -/
theorem witness_fbsm_noncontractive_nonunique :
    MapsTo (id : ℝ → ℝ) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, dist (id u) (id v) ≤ (1 : ℝ) * dist u v) ∧
      ¬ ∃! u : ℝ, u ∈ Icc (0 : ℝ) 1 ∧ id u = u := by
  refine ⟨mapsTo_id _, fun _ _ _ _ ↦ by simp, ?_⟩
  rintro ⟨u, -, huniq⟩
  have h0 : (0 : ℝ) = u := huniq 0 ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
  have h1 : (1 : ℝ) = u := huniq 1 ⟨⟨zero_le_one, le_rfl⟩, rfl⟩
  linarith

end Witnesses

end Dynamics
