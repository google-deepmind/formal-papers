module

public import PaperLib.Optimization.Control.SoftMinBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Soft-Min Extended Control Barrier Functions on Unbounded Sets

Core/tail tube decompositions, tail growth and exponential domination criteria, unique-active-index
radial gap bounds, and uniform extended control barrier function (eCBF) certification thresholds
for soft-min barrier functions on general (possibly unbounded) safe sets.

## References

* Anil Alan, Bart De Schutter, *Uniform Feasibility For Smoothed Backup Control Barrier
  Functions*, arXiv:2511.13499 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped RealInnerProductSpace

namespace Dynamics

/-! ## 1. Core and Tail Decomposition of the $\varepsilon$-Tube -/

section CoreAndTail

variable {E : Type*} [NormedAddCommGroup E] {N : ℕ} [NeZero N]

/-- Compact core region `T_ε ∩ B_R = {x ∈ epsTube h ε | ‖x‖ ≤ R}`. -/
@[expose] noncomputable def coreTube (h : Fin N → E → ℝ) (ε R : ℝ) : Set E :=
  epsTube h ε ∩ Metric.closedBall 0 R

theorem coreTube_def (h : Fin N → E → ℝ) (ε R : ℝ) :
    coreTube h ε R = epsTube h ε ∩ Metric.closedBall 0 R := rfl

@[simp, grind =] theorem mem_coreTube_iff {h : Fin N → E → ℝ} {ε R : ℝ} {x : E} :
    x ∈ coreTube h ε R ↔ x ∈ epsTube h ε ∧ ‖x‖ ≤ R := by
  rw [coreTube_def, Set.mem_inter_iff, mem_closedBall_zero_iff]

/-- Unbounded tail region `T_ε ∩ B_Rᶜ = {x ∈ epsTube h ε | R < ‖x‖}`. -/
@[expose] noncomputable def tailTube (h : Fin N → E → ℝ) (ε R : ℝ) : Set E :=
  epsTube h ε ∩ (Metric.closedBall 0 R)ᶜ

theorem tailTube_def (h : Fin N → E → ℝ) (ε R : ℝ) :
    tailTube h ε R = epsTube h ε ∩ (Metric.closedBall 0 R)ᶜ := rfl

@[simp, grind =] theorem mem_tailTube_iff {h : Fin N → E → ℝ} {ε R : ℝ} {x : E} :
    x ∈ tailTube h ε R ↔ x ∈ epsTube h ε ∧ R < ‖x‖ := by
  rw [tailTube_def, Set.mem_inter_iff, Set.mem_compl_iff, mem_closedBall_zero_iff, not_le]

/-- Decomposition `epsTube h ε = coreTube h ε R ∪ tailTube h ε R`. -/
theorem coreTube_union_tailTube (h : Fin N → E → ℝ) (ε R : ℝ) :
    coreTube h ε R ∪ tailTube h ε R = epsTube h ε := by
  rw [coreTube_def, tailTube_def, ← Set.inter_union_distrib_left, Set.union_compl_self,
    Set.inter_univ]

/-- Disjointness of `Dynamics.coreTube` and `Dynamics.tailTube`. -/
theorem disjoint_coreTube_tailTube (h : Fin N → E → ℝ) (ε R : ℝ) :
    Disjoint (coreTube h ε R) (tailTube h ε R) :=
  Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right

/-- Compactness of `Dynamics.coreTube h ε R` in finite dimensions when each `h i` is continuous. -/
theorem isCompact_coreTube [NormedSpace ℝ E] [FiniteDimensional ℝ E] {h : Fin N → E → ℝ}
    (hh : ∀ i, Continuous (h i)) (ε R : ℝ) : IsCompact (coreTube h ε R) :=
  (isCompact_closedBall (0 : E) R).inter_left (isClosed_epsTube hh ε)

end CoreAndTail

/-! ## 2. Unbounded Tail Assumptions and Exponential Domination -/

section TailAssumptions

/-- Radial gap growth, polynomial inactive Lie-derivative growth, and uniform positive active
Lie-derivative lower bound on `tailTube h ε R`. -/
structure UnboundedTailAssumption {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : ℕ} [NeZero N] (h : Fin N → E → ℝ) (F : E → E) where
  /-- Tube half-width parameter $\varepsilon > 0$. -/
  ε : ℝ
  /-- Core radius $R > 0$ separating core and tail regions. -/
  R : ℝ
  /-- Radial gap lower-bound function $\eta : [R, \infty) \to \mathbb{R}_{>0}$. -/
  η : ℝ → ℝ
  /-- Polynomial growth constant $C \ge 0$ for inactive Lie derivatives on the tail. -/
  C : ℝ
  /-- Polynomial growth exponent $p \ge 0$ for inactive Lie derivatives on the tail. -/
  p : ℝ
  /-- Uniform positive lower bound $r_\infty > 0$ for active Lie derivatives on the tail. -/
  rInf : ℝ
  /-- Positivity of $\varepsilon$. -/
  ε_pos : 0 < ε
  /-- Positivity of $R$. -/
  R_pos : 0 < R
  /-- Positivity of $\eta(r)$ for all $r \ge R$. -/
  η_pos : ∀ r ≥ R, 0 < η r
  /-- Monotonicity of $\eta$ on $[R, \infty)$. -/
  η_mono : MonotoneOn η (Set.Ici R)
  /-- Coercivity $\eta(r) \to \infty$ as $r \to \infty$. -/
  η_tendsto : Tendsto η atTop atTop
  /-- Tail gap lower bound $\delta_j(x) \ge \eta(\|x\|)$ for inactive indices. -/
  gap_ge : ∀ x ∈ tailTube h ε R, ∀ j ∈ inactiveSet h x, η ‖x‖ ≤ constraintGap h j x
  /-- Nonnegativity of $C$. -/
  C_nonneg : 0 ≤ C
  /-- Nonnegativity of $p$. -/
  p_nonneg : 0 ≤ p
  /-- Polynomial bound $|L_F h_j(x)| \le C (1 + \|x\|)^p$ for inactive indices on the tail. -/
  inact_lie_le : ∀ x ∈ tailTube h ε R, ∀ j ∈ inactiveSet h x,
    |lieDeriv F (h j) x| ≤ C * (1 + ‖x‖) ^ p
  /-- Positivity of $r_\infty$. -/
  rInf_pos : 0 < rInf
  /-- Uniform positive lower bound $L_F h_i(x) \ge r_\infty$ for active indices on the tail. -/
  act_lie_ge : ∀ x ∈ tailTube h ε R, ∀ i ∈ activeSet h x, rInf ≤ lieDeriv F (h i) x

section Domination

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} [NeZero N] {h : Fin N → E → ℝ} {F : E → E}

/-- Uniform exponential domination of `(1 + r) ^ p` by `exp (-θ₀ * η r)` on `[R, ∞)`. -/
@[expose] def TailExponentialDomination (A : UnboundedTailAssumption h F) : Prop :=
  ∃ θ₀ > (0 : ℝ), ∃ B : ℝ, ∀ r ≥ A.R, (1 + r) ^ A.p * Real.exp (-θ₀ * A.η r) ≤ B

theorem tailExponentialDomination_def (A : UnboundedTailAssumption h F) :
    TailExponentialDomination A =
      (∃ θ₀ > (0 : ℝ), ∃ B : ℝ, ∀ r ≥ A.R, (1 + r) ^ A.p * Real.exp (-θ₀ * A.η r) ≤ B) := rfl

theorem tailExponentialDomination_iff {A : UnboundedTailAssumption h F} :
    TailExponentialDomination A ↔
      ∃ θ₀ > (0 : ℝ), ∃ B : ℝ, ∀ r ≥ A.R, (1 + r) ^ A.p * Real.exp (-θ₀ * A.η r) ≤ B := Iff.rfl

/-- When `p = 0`, `Dynamics.TailExponentialDomination` holds automatically. -/
theorem tailExponentialDomination_of_p_eq_zero {A : UnboundedTailAssumption h F}
    (hp : A.p = 0) : TailExponentialDomination A :=
  ⟨1, zero_lt_one, 1, fun r hr ↦ by
    rw [hp, Real.rpow_zero, one_mul, Real.exp_le_one_iff]; nlinarith [A.η_pos r hr]⟩

/-- When `η r / Real.log (1 + r) → ∞` as `r → ∞`, `Dynamics.TailExponentialDomination` holds for
every `p ≥ 0`. -/
theorem tailExponentialDomination_of_superlog_gap {A : UnboundedTailAssumption h F}
    (hsuper : Tendsto (fun r ↦ A.η r / Real.log (1 + r)) atTop atTop) :
    TailExponentialDomination A := by
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hsuper) A.p)
  let R₂ : ℝ := max A.R R₁
  refine ⟨1, zero_lt_one, max 1 ((1 + R₂) ^ A.p), fun r hr ↦ ?_⟩
  have h1r : 0 < 1 + r := by linarith [A.R_pos]
  by_cases hr_le : r ≤ R₂
  · exact (mul_le_mul (Real.rpow_le_rpow h1r.le (by linarith) A.p_nonneg)
      (Real.exp_le_one_iff.mpr (by nlinarith [A.η_pos r hr])) (Real.exp_pos _).le
      (Real.rpow_nonneg (by linarith [A.R_pos] : 0 ≤ 1 + R₂) A.p)).trans
      (by rw [mul_one]; exact le_max_right _ _)
  · push Not at hr_le
    have hmul : A.p * Real.log (1 + r) ≤ A.η r := (le_div_iff₀ (Real.log_pos (by
      linarith [A.R_pos, le_max_left A.R R₁]))).mp (hR₁ r ((le_max_right A.R R₁).trans hr_le.le))
    rw [Real.rpow_def_of_pos h1r, ← Real.exp_add]
    exact (Real.exp_le_one_iff.mpr (by linarith [mul_comm (Real.log (1 + r)) A.p])).trans
      (le_max_left _ _)

end Domination

end TailAssumptions

/-! ## 3. Unique-Active-Index Condition on the Tail -/

section UniqueActiveTail

variable {E : Type*} [NormedAddCommGroup E]

/-- If `iStar` is uniquely active on `{x ∈ epsTube h ε | R ≤ ‖x‖}` and every off-index gap
`h j x - h iStar x` (`j ≠ iStar`) tends to `+∞` as `‖x‖ → ∞` along `tailTube h ε R`, then
there exists a positive nondecreasing coercive `η : [R, ∞) → ℝ` bounding `constraintGap h j x`
from below on `tailTube h ε R`. -/
theorem tailGap_of_unique_active [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} [NeZero N] {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i)) {ε R : ℝ}
    (hR : 0 < R) (iStar : Fin N)
    (huniq : ∀ x ∈ epsTube h ε, R ≤ ‖x‖ → activeSet h x = {iStar})
    (hcoercive : ∀ j ≠ iStar, ∀ M : ℝ, ∃ R₁ : ℝ,
      ∀ x ∈ tailTube h ε R, R₁ ≤ ‖x‖ → M ≤ h j x - h iStar x) :
    ∃ η : ℝ → ℝ, (∀ r ≥ R, 0 < η r) ∧ MonotoneOn η (Set.Ici R) ∧ Tendsto η atTop atTop ∧
      ∀ x ∈ tailTube h ε R, ∀ j ∈ inactiveSet h x, η ‖x‖ ≤ constraintGap h j x := by
  classical
  let off : Finset (Fin N) := Finset.univ.erase iStar
  have hj_off : ∀ x ∈ tailTube h ε R, ∀ j ∈ inactiveSet h x, j ∈ off := fun x hx j hj ↦
    Finset.mem_erase.mpr ⟨fun hEq ↦ (Finset.disjoint_left.mp (disjoint_activeSet_inactiveSet h x)
      (by simp [huniq x (mem_tailTube_iff.mp hx).1 (mem_tailTube_iff.mp hx).2.le, hEq])) hj,
      Finset.mem_univ j⟩
  rcases off.eq_empty_or_nonempty with hoff_empty | hoff_ne
  · exact ⟨fun r ↦ r - R + 1, fun r hr ↦ by linarith, fun _ _ _ _ hle ↦ by linarith,
      by simpa [sub_eq_add_neg, add_assoc] using
        Filter.tendsto_atTop_add_const_right atTop (-R + 1) tendsto_id,
      fun x hx j hj ↦ absurd (hoff_empty ▸ hj_off x hx j hj) (Finset.notMem_empty j)⟩
  · have hgap_eq : ∀ x ∈ epsTube h ε, R ≤ ‖x‖ → ∀ j ∈ off,
        constraintGap h j x = h j x - h iStar x := fun x hx_tube hx_norm j _ ↦ by
      rw [constraintGap_def, (mem_activeSet_iff h x iStar).mp (by simp [huniq x hx_tube hx_norm])]
    have hcoercive_all : ∀ M : ℝ, ∃ R_M : ℝ, R + 1 ≤ R_M ∧
        ∀ x ∈ tailTube h ε R, R_M ≤ ‖x‖ → ∀ j ∈ off, M ≤ h j x - h iStar x := fun M ↦ by
      have hM : ∀ j : Fin N, ∃ Rj : ℝ,
          j ∈ off → ∀ x ∈ tailTube h ε R, Rj ≤ ‖x‖ → M ≤ h j x - h iStar x := fun j ↦
        if hj : j ∈ off then let ⟨Rj, hRj⟩ := hcoercive j (Finset.mem_erase.mp hj).1 M
          ⟨Rj, fun _ ↦ hRj⟩ else ⟨R, fun h ↦ (hj h).elim⟩
      choose R_fn hR_fn using hM
      exact ⟨max (R + 1) (off.sup' hoff_ne R_fn), le_max_left _ _, fun x hx hxr j hj ↦
        hR_fn j hj x hx ((Finset.le_sup' R_fn hj).trans ((le_max_right _ _).trans hxr))⟩
    obtain ⟨R₁, _, hR₁⟩ := hcoercive_all 1
    obtain ⟨m₀_ann, hm₀_ann_pos, hm₀_ann⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧
        ∀ x ∈ coreTube h ε R₁ ∩ {x : E | R ≤ ‖x‖}, ∀ j ∈ off, m₀ ≤ h j x - h iStar x := by
      rcases (coreTube h ε R₁ ∩ {x : E | R ≤ ‖x‖}).eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, zero_lt_one, fun x hx ↦ (hemp ▸ hx).elim⟩
      · obtain ⟨x₀, hx₀, hmin⟩ := ((isCompact_coreTube hh ε R₁).inter_right
          (isClosed_le continuous_const continuous_norm)).exists_isMinOn hne
          (Continuous.finset_inf'_apply hoff_ne fun j _ ↦ (hh j).sub (hh iStar)).continuousOn
        refine ⟨off.inf' hoff_ne (fun j ↦ h j x₀ - h iStar x₀), (Finset.lt_inf'_iff _).mpr
          fun j hj ↦ ?_, fun x hx j hj ↦ (hmin hx).trans (Finset.inf'_le _ hj)⟩
        rw [← hgap_eq x₀ (mem_coreTube_iff.mp hx₀.1).1 hx₀.2 j hj,
          constraintGap_pos_iff_mem_inactiveSet, inactiveSet_def, Finset.mem_sdiff,
          huniq x₀ (mem_coreTube_iff.mp hx₀.1).1 hx₀.2, Finset.mem_singleton]
        exact ⟨Finset.mem_univ j, (Finset.mem_erase.mp hj).1⟩
    let m₀ : ℝ := min 1 m₀_ann
    have hm₀ : ∀ x ∈ tailTube h ε R, ∀ j ∈ off, m₀ ≤ h j x - h iStar x := fun x hx j hj ↦
      if hxR₁ : ‖x‖ ≤ R₁ then (min_le_right _ _).trans (hm₀_ann x ⟨mem_coreTube_iff.mpr
        ⟨(mem_tailTube_iff.mp hx).1, hxR₁⟩, (mem_tailTube_iff.mp hx).2.le⟩ j hj)
      else (min_le_left _ _).trans (hR₁ x hx (not_le.mp hxR₁).le j hj)
    let D : ℝ → Set ℝ := fun r ↦
      {y : ℝ | ∃ x ∈ tailTube h ε R, r ≤ ‖x‖ ∧ ∃ j ∈ off, y = h j x - h iStar x}
    have hD_bdd : ∀ r, BddBelow (D r) :=
      fun r ↦ ⟨m₀, fun y ⟨x, hx, _, j, hj, hy⟩ ↦ hy ▸ hm₀ x hx j hj⟩
    by_cases hall_ne : ∀ r ≥ R, (D r).Nonempty
    · exact ⟨fun r ↦ sInf (D r), fun r hr ↦ lt_of_lt_of_le (lt_min zero_lt_one hm₀_ann_pos)
          (le_csInf (hall_ne r hr) fun y ⟨x, hx, _, j, hj, hy⟩ ↦ hy ▸ hm₀ x hx j hj),
        fun r₁ _ r₂ hr₂ hle ↦ csInf_le_csInf (hD_bdd r₁) (hall_ne r₂ hr₂)
          fun y ⟨x, hx, hxr, j, hj, hy⟩ ↦ ⟨x, hx, hle.trans hxr, j, hj, hy⟩,
        Filter.tendsto_atTop.mpr fun M ↦ let ⟨R_M, _, hR_M⟩ := hcoercive_all M
          Filter.eventually_atTop.mpr ⟨R_M, fun r hr ↦ le_csInf (hall_ne r (by linarith))
            fun y ⟨x, hx, hxr, j, hj, hy⟩ ↦ hy ▸ hR_M x hx (hr.trans hxr) j hj⟩,
        fun x hx j hj ↦ (hgap_eq x (mem_tailTube_iff.mp hx).1 (mem_tailTube_iff.mp hx).2.le j
          (hj_off x hx j hj)) ▸ csInf_le (hD_bdd ‖x‖) ⟨x, hx, le_rfl, j, hj_off x hx j hj, rfl⟩⟩
    · push Not at hall_ne; obtain ⟨r₀, hr₀_ge, hr₀_empty⟩ := hall_ne; obtain ⟨j₀, hj₀⟩ := hoff_ne
      have hx_lt : ∀ x ∈ tailTube h ε R, ‖x‖ < r₀ := fun x hx ↦ by_contra fun hge ↦ by
        have hmem : h j₀ x - h iStar x ∈ D r₀ := ⟨x, hx, not_lt.mp hge, j₀, hj₀, rfl⟩
        rwa [hr₀_empty] at hmem
      have hs : 0 < m₀ / r₀ := div_pos (lt_min zero_lt_one hm₀_ann_pos) (hR.trans_le hr₀_ge)
      exact ⟨fun r ↦ (m₀ / r₀) * r, fun r hr ↦ mul_pos hs (hR.trans_le hr),
        fun _ _ _ _ hle ↦ mul_le_mul_of_nonneg_left hle hs.le,
        Filter.Tendsto.const_mul_atTop hs tendsto_id, fun x hx j hj ↦ (hgap_eq x
          (mem_tailTube_iff.mp hx).1 (mem_tailTube_iff.mp hx).2.le j (hj_off x hx j hj)) ▸
          ((mul_le_mul_of_nonneg_left (hx_lt x hx).le hs.le).trans_eq
            (div_mul_cancel₀ m₀ (hR.trans_le hr₀_ge).ne')).trans (hm₀ x hx j (hj_off x hx j hj))⟩

/-- Tail-tube formulation of `Dynamics.tailGap_of_unique_active` on `tailTube h ε (R + 1)`. -/
theorem tailGap_of_unique_active_tailTube [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} [NeZero N] {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i)) {ε R : ℝ}
    (hR : 0 ≤ R) (iStar : Fin N) (huniq : ∀ x ∈ tailTube h ε R, activeSet h x = {iStar})
    (hcoercive : ∀ j ≠ iStar, ∀ M : ℝ, ∃ R₁ : ℝ,
      ∀ x ∈ tailTube h ε R, R₁ ≤ ‖x‖ → M ≤ h j x - h iStar x) :
    ∃ η : ℝ → ℝ, (∀ r ≥ R + 1, 0 < η r) ∧ MonotoneOn η (Set.Ici (R + 1)) ∧ Tendsto η atTop atTop ∧
      ∀ x ∈ tailTube h ε (R + 1), ∀ j ∈ inactiveSet h x, η ‖x‖ ≤ constraintGap h j x :=
  tailGap_of_unique_active hh (by linarith) iStar
    (fun x hx _ ↦ huniq x (mem_tailTube_iff.mpr ⟨hx, by linarith⟩))
    fun j hj M ↦ let ⟨R₁, hR₁⟩ := hcoercive j hj M; ⟨R₁, fun x hx hr ↦ hR₁ x
      (mem_tailTube_iff.mpr ⟨(mem_tailTube_iff.mp hx).1, by linarith [(mem_tailTube_iff.mp hx).2]⟩)
      hr⟩

end UniqueActiveTail

/-! ## 4. Uniform Extended CBF Certification on Unbounded Safe Sets -/

section UnboundedThreshold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_coreTube_partitionBounds {N : ℕ} [NeZero N]
    {h : Fin N → E → ℝ} {F : E → E} (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hF : Continuous F) (hpos : StrictLieBoundaryOnZeroSet h F) {ε R : ℝ} (hε : 0 < ε) :
    ∃ ε_core M r d : ℝ, 0 < ε_core ∧ ε_core ≤ ε ∧ 0 < M ∧ 0 < r ∧ 0 < d ∧
      ∀ x ∈ coreTube h ε_core R, ∃ I : Finset (Fin N),
        activeSet h x ⊆ I ∧ (∀ i ∈ I, r ≤ lieDeriv F (h i) x) ∧
        (∀ j ∈ Finset.univ \ I, |lieDeriv F (h j) x| ≤ M ∧ d ≤ constraintGap h j x) := by
  have hh_cont : ∀ i : Fin N, Continuous (h i) := fun i ↦ (hh i).continuous
  have hK₁ : IsCompact (coreTube h ε R) := isCompact_coreTube hh_cont ε R
  have hMi_ex : ∀ i : Fin N, ∃ Mi : ℝ, ∀ x ∈ coreTube h ε R, |lieDeriv F (h i) x| ≤ Mi :=
    fun i ↦ (coreTube h ε R).eq_empty_or_nonempty.elim
      (fun hemp ↦ ⟨1, fun x hx ↦ (hemp.subset hx).elim⟩) fun _ ↦
        let ⟨Mi, hMi⟩ := hK₁.bddAbove_image (continuousOn_lieDeriv (hh i) hF.continuousOn).norm
        ⟨Mi, fun x hx ↦ hMi ⟨x, hx, rfl⟩⟩
  choose Mi hMi using hMi_ex
  let M : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty Mi)
  have hlocal : ∀ z ∈ coreTube h 0 R, ∃ (rz dz : ℝ) (Uz : Set E), 0 < rz ∧ 0 < dz ∧
      IsOpen Uz ∧ z ∈ Uz ∧ ∀ x ∈ Uz, (∀ i ∈ activeSet h z, rz ≤ lieDeriv F (h i) x) ∧
        (∀ j ∈ Finset.univ \ activeSet h z, dz < constraintGap h j x) := fun z hz ↦ by
    have hz0 : pointwiseMin h z = 0 := by
      rw [mem_coreTube_iff, mem_epsTube_iff] at hz; exact le_antisymm hz.1.2 hz.1.1
    let Iz := activeSet h z; let Jz := Finset.univ \ Iz
    let rz0 : ℝ := Iz.inf' (activeSet_nonempty h z) (fun k ↦ lieDeriv F (h k) z)
    have hrz0_pos : 0 < rz0 := (Finset.lt_inf'_iff _).mpr fun i hi ↦ hpos z hz0 i hi
    let rz : ℝ := rz0 / 2
    obtain ⟨dz, hdz_pos, hdz_lt⟩ : ∃ dz : ℝ, 0 < dz ∧ ∀ j ∈ Jz, 2 * dz < constraintGap h j z :=
      Jz.eq_empty_or_nonempty.elim
        (fun hemp ↦ ⟨1, zero_lt_one, fun j hj ↦ absurd (hemp ▸ hj) (Finset.notMem_empty j)⟩)
        fun hne ↦ ⟨Jz.inf' hne (fun k ↦ constraintGap h k z) / 4,
          div_pos ((Finset.lt_inf'_iff _).mpr fun j hj ↦
            (constraintGap_pos_iff_mem_inactiveSet h j z).mpr hj) (by norm_num),
          fun j hj ↦ by
            have hle := Finset.inf'_le (fun k ↦ constraintGap h k z) hj
            have hlt := (Finset.lt_inf'_iff hne).mpr fun k hk ↦
              (constraintGap_pos_iff_mem_inactiveSet h k z).mpr hk
            linarith⟩
    refine ⟨rz, dz, (⋂ i ∈ Iz, {x : E | rz < lieDeriv F (h i) x}) ∩
        (⋂ j ∈ Jz, {x : E | dz < constraintGap h j x}), half_pos hrz0_pos, hdz_pos,
      (isOpen_biInter_finset fun i _ ↦ isOpen_lt continuous_const
        (continuousOn_univ.mp (continuousOn_lieDeriv (hh i) hF.continuousOn))).inter
        (isOpen_biInter_finset fun j _ ↦ isOpen_lt continuous_const
          (continuous_constraintGap hh_cont j)),
      ⟨mem_iInter₂.mpr fun i hi ↦ by
         have hle : rz0 ≤ lieDeriv F (h i) z := Finset.inf'_le _ hi; dsimp [rz]; linarith,
       mem_iInter₂.mpr fun j hj ↦ (by linarith : dz < 2 * dz).trans (hdz_lt j hj)⟩,
      fun x hx ↦ ⟨fun i hi ↦ (mem_iInter₂.mp hx.1 i hi).le, fun j hj ↦ mem_iInter₂.mp hx.2 j hj⟩⟩
  choose! rz dz Uz hrz_pos hdz_pos hUz_open hz_Uz hx_Uz using hlocal
  obtain ⟨s, hsZ, hs_fin, hs_cov⟩ := (isCompact_coreTube hh_cont 0 R).elim_finite_subcover_image
    hUz_open fun z hz ↦ mem_iUnion₂.mpr ⟨z, hz, hz_Uz z hz⟩
  let Fcov : Finset E := hs_fin.toFinset
  let r : ℝ := if hne : Fcov.Nonempty then Fcov.inf' hne rz else 1
  let d : ℝ := if hne : Fcov.Nonempty then Fcov.inf' hne dz else 1
  have hr_pos : 0 < r := by dsimp [r]; split_ifs; exacts
    [(Finset.lt_inf'_iff _).mpr fun z hz ↦ hrz_pos z (hsZ (hs_fin.mem_toFinset.mp hz)), zero_lt_one]
  have hd_pos : 0 < d := by dsimp [d]; split_ifs; exacts
    [(Finset.lt_inf'_iff _).mpr fun z hz ↦ hdz_pos z (hsZ (hs_fin.mem_toFinset.mp hz)), zero_lt_one]
  obtain ⟨ε_core, hε_core_pos, hε_core_le, hε_core_sub⟩ :
      ∃ ε_core : ℝ, 0 < ε_core ∧ ε_core ≤ ε ∧ coreTube h ε_core R ⊆ ⋃ z ∈ Fcov, Uz z := by
    let U : Set E := ⋃ z ∈ Fcov, Uz z
    rcases (coreTube h ε R \ U).eq_empty_or_nonempty with hemp | hne
    · exact ⟨ε, hε, le_rfl, fun x hx ↦ by_contra fun hxU ↦ by
        have hmem : x ∈ coreTube h ε R \ U := ⟨hx, hxU⟩; rwa [hemp] at hmem⟩
    · obtain ⟨x_rem, hx_rem, hmin⟩ := (hK₁.diff (isOpen_biUnion fun z hz ↦
        hUz_open z (hsZ (hs_fin.mem_toFinset.mp hz)))).exists_isMinOn
        hne (continuous_pointwiseMin hh_cont).continuousOn
      have hm_pos : 0 < pointwiseMin h x_rem := by
        have ht := (mem_epsTube_iff h ε x_rem).mp (mem_coreTube_iff.mp hx_rem.1).1
        refine ht.1.eq_or_lt.elim (fun h0 ↦ absurd ?_ hx_rem.2) id
        obtain ⟨z, hzs, hxU⟩ := mem_iUnion₂.mp (hs_cov (mem_coreTube_iff.mpr
          ⟨⟨ht.1, h0.ge⟩, (mem_coreTube_iff.mp hx_rem.1).2⟩))
        exact mem_iUnion₂.mpr ⟨z, hs_fin.mem_toFinset.mpr hzs, hxU⟩
      refine ⟨min ε (pointwiseMin h x_rem / 2), lt_min hε (half_pos hm_pos), min_le_left _ _,
        fun x hx ↦ by_contra fun hxU ↦ ?_⟩
      have ht := (mem_epsTube_iff h (min ε (pointwiseMin h x_rem / 2)) x).mp
        (mem_coreTube_iff.mp hx).1
      have hmin_le : pointwiseMin h x_rem ≤ pointwiseMin h x := hmin ⟨mem_coreTube_iff.mpr
        ⟨⟨ht.1, ht.2.trans (min_le_left _ _)⟩, (mem_coreTube_iff.mp hx).2⟩, hxU⟩
      have hmin_r : pointwiseMin h x ≤ pointwiseMin h x_rem / 2 := ht.2.trans (min_le_right _ _)
      linarith
  refine ⟨ε_core, M, r, d, hε_core_pos, hε_core_le, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hr_pos, hd_pos, fun x hx ↦ ?_⟩
  obtain ⟨z, hzF, hxU⟩ := mem_iUnion₂.mp (hε_core_sub hx)
  have hr_le : r ≤ rz z := by
    dsimp [r]; split_ifs with hne
    · exact Finset.inf'_le rz hzF
    · exact absurd ⟨z, hzF⟩ hne
  have hd_le : d ≤ dz z := by
    dsimp [d]; split_ifs with hne
    · exact Finset.inf'_le dz hzF
    · exact absurd ⟨z, hzF⟩ hne
  have hx_b := hx_Uz z (hsZ (hs_fin.mem_toFinset.mp hzF)) x hxU
  refine ⟨activeSet h z, fun i hi ↦ by_contra fun hi_not ↦ ?_,
    fun i hi ↦ hr_le.trans (hx_b.1 i hi), fun j hj ↦ ⟨(hMi j x (mem_coreTube_iff.mpr
      ⟨⟨((mem_epsTube_iff h ε_core x).mp (mem_coreTube_iff.mp hx).1).1,
        ((mem_epsTube_iff h ε_core x).mp (mem_coreTube_iff.mp hx).1).2.trans hε_core_le⟩,
        (mem_coreTube_iff.mp hx).2⟩)).trans ((Finset.le_sup' Mi (Finset.mem_univ j)).trans
        (le_max_right _ _)), hd_le.trans (le_of_lt (hx_b.2 j hj))⟩⟩
  linarith [(constraintGap_eq_zero_iff h i x).mpr hi, lt_of_lt_of_le hd_pos
    (hd_le.trans (le_of_lt (hx_b.2 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_not⟩))))]

private lemma lieDeriv_softMin_pos_tail {N : ℕ} [NeZero N] {h : Fin N → E → ℝ} {F : E → E}
    (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i)) (A : UnboundedTailAssumption h F) {θ₀ B : ℝ}
    (hθ₀ : 0 < θ₀) (hB : ∀ r ≥ A.R, (1 + r) ^ A.p * Real.exp (-θ₀ * A.η r) ≤ B) :
    ∃ θ_tail > (0 : ℝ), ∀ θ > θ_tail, ∀ x ∈ tailTube h A.ε A.R,
      0 < lieDeriv F (softMin h θ) x := by
  let num : ℝ := (N : ℝ) * (A.rInf + A.C * max B 1)
  have hratio : 1 ≤ num / A.rInf := (one_le_div A.rInf_pos).mpr (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
    dsimp [num]; nlinarith [A.rInf_pos,
      mul_nonneg A.C_nonneg (zero_le_one.trans (le_max_right B 1))])
  let θ_tail : ℝ := θ₀ + (1 / A.η A.R) * Real.log (num / A.rInf)
  have hηR : 0 < A.η A.R := A.η_pos A.R le_rfl
  refine ⟨θ_tail, add_pos_of_pos_of_nonneg hθ₀
    (mul_nonneg (one_div_nonneg.mpr hηR.le) (Real.log_nonneg hratio)), fun θ hθ_gt x hx ↦ ?_⟩
  have hθ₀_lt : θ₀ < θ := by
    dsimp [θ_tail] at hθ_gt; nlinarith [one_div_pos.mpr hηR, Real.log_nonneg hratio]
  have hθ_pos : 0 < θ := hθ₀.trans hθ₀_lt
  have hx_ge : A.R ≤ ‖x‖ := (mem_tailTube_iff.mp hx).2.le
  have hη_ge : A.η A.R ≤ A.η ‖x‖ := A.η_mono le_rfl hx_ge hx_ge
  have hlie_decomp : lieDeriv F (softMin h θ) x =
      ∑ i ∈ activeSet h x, softMinWeight h θ i x * lieDeriv F (h i) x +
        ∑ j ∈ inactiveSet h x, softMinWeight h θ j x * lieDeriv F (h j) x := by
    rw [lieDeriv_eq_inner_gradient, inner_gradient_softMin_decomp hθ_pos.ne'
      (fun i ↦ (hh i).differentiable one_ne_zero x) (F x)]; simp only [lieDeriv_eq_inner_gradient]
  let M_x : ℝ := A.C * (1 + ‖x‖) ^ A.p
  have hw_inact : ∑ j ∈ inactiveSet h x, softMinWeight h θ j x ≤
      (N : ℝ) * Real.exp (-θ * A.η ‖x‖) := by
    refine (Finset.sum_le_sum fun j hj ↦ (softMinWeight_le_exp_neg_mul_constraintGap θ h j x).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (A.gap_ge x hx j hj)
        (by linarith)))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (by simpa using Finset.card_le_univ (inactiveSet h x) : (inactiveSet h x).card ≤ N))
      (Real.exp_pos _).le
  have hexp_le : Real.exp (-θ * A.η ‖x‖) ≤ Real.exp (-(θ - θ₀) * A.η A.R) :=
    Real.exp_le_exp.mpr (by have : 0 < A.η ‖x‖ := hηR.trans_le hη_ge; nlinarith)
  have herr_le : (A.rInf + M_x) * ∑ j ∈ inactiveSet h x, softMinWeight h θ j x ≤
      num * Real.exp (-(θ - θ₀) * A.η A.R) := by
    have hdom_x : M_x * Real.exp (-θ * A.η ‖x‖) ≤
        (A.C * max B 1) * Real.exp (-(θ - θ₀) * A.η A.R) := by
      rw [show -θ * A.η ‖x‖ = -θ₀ * A.η ‖x‖ + -(θ - θ₀) * A.η ‖x‖ by ring, Real.exp_add]
      calc A.C * (1 + ‖x‖) ^ A.p * (Real.exp (-θ₀ * A.η ‖x‖) * Real.exp (-(θ - θ₀) * A.η ‖x‖))
          = A.C * ((1 + ‖x‖) ^ A.p * Real.exp (-θ₀ * A.η ‖x‖)) *
              Real.exp (-(θ - θ₀) * A.η ‖x‖) := by ring
        _ ≤ A.C * max B 1 * Real.exp (-(θ - θ₀) * A.η A.R) := mul_le_mul
            (mul_le_mul_of_nonneg_left ((hB ‖x‖ hx_ge).trans (le_max_left B 1)) A.C_nonneg)
            (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
            (mul_nonneg A.C_nonneg (zero_le_one.trans (le_max_right B 1)))
    refine (mul_le_mul_of_nonneg_left hw_inact (add_nonneg A.rInf_pos.le
      (mul_nonneg A.C_nonneg (Real.rpow_nonneg (by linarith [A.R_pos]) A.p)))).trans ?_
    calc (A.rInf + M_x) * ((N : ℝ) * Real.exp (-θ * A.η ‖x‖))
        = (N : ℝ) * (A.rInf * Real.exp (-θ * A.η ‖x‖) + M_x * Real.exp (-θ * A.η ‖x‖)) := by ring
      _ ≤ (N : ℝ) * ((A.rInf + A.C * max B 1) * Real.exp (-(θ - θ₀) * A.η A.R)) :=
          mul_le_mul_of_nonneg_left ((add_le_add (mul_le_mul_of_nonneg_left hexp_le
            A.rInf_pos.le) hdom_x).trans_eq (add_mul _ _ _).symm) (by positivity)
      _ = num * Real.exp (-(θ - θ₀) * A.η A.R) := by dsimp [num]; ring
  have hfinal_lt : num * Real.exp (-(θ - θ₀) * A.η A.R) < A.rInf := by
    have hlog_lt : Real.log (num / A.rInf) < (θ - θ₀) * A.η A.R := by
      dsimp [θ_tail] at hθ_gt; rw [one_div] at hθ_gt
      linarith [(inv_mul_lt_iff₀ hηR).mp (by
        linarith : (A.η A.R)⁻¹ * Real.log (num / A.rInf) < θ - θ₀), mul_comm (A.η A.R) (θ - θ₀)]
    have hexp_lt : num / A.rInf < Real.exp ((θ - θ₀) * A.η A.R) := by
      simpa [Real.exp_log (lt_of_lt_of_le zero_lt_one hratio)] using Real.exp_lt_exp.mpr hlog_lt
    rw [show -(θ - θ₀) * A.η A.R = -((θ - θ₀) * A.η A.R) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos ((θ - θ₀) * A.η A.R))]
    linarith [(div_lt_iff₀ A.rInf_pos).mp hexp_lt]
  have hact_lower : A.rInf * (1 - ∑ j ∈ inactiveSet h x, softMinWeight h θ j x) ≤
      ∑ i ∈ activeSet h x, softMinWeight h θ i x * lieDeriv F (h i) x := by
    have hpart := Finset.sum_sdiff (f := fun i ↦ softMinWeight h θ i x)
      (Finset.subset_univ (activeSet h x))
    rw [← inactiveSet_def] at hpart
    have hsum1 : ∑ i ∈ activeSet h x, softMinWeight h θ i x =
        1 - ∑ j ∈ inactiveSet h x, softMinWeight h θ j x := by
          linarith [sum_softMinWeight_eq_one h θ x]
    rw [← hsum1, Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [mul_comm A.rInf]; exact mul_le_mul_of_nonneg_left (A.act_lie_ge x hx i hi)
      (softMinWeight_pos h θ i x).le
  have hinact_lower : -M_x * ∑ j ∈ inactiveSet h x, softMinWeight h θ j x ≤
      ∑ j ∈ inactiveSet h x, softMinWeight h θ j x * lieDeriv F (h j) x := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [mul_comm (-M_x)]; exact mul_le_mul_of_nonneg_left
      (neg_le.mp ((neg_le_abs _).trans (A.inact_lie_le x hx j hj)))
      (softMinWeight_pos h θ j x).le
  linarith [show A.rInf * (1 - ∑ j ∈ inactiveSet h x, softMinWeight h θ j x) -
    M_x * ∑ j ∈ inactiveSet h x, softMinWeight h θ j x =
    A.rInf - (A.rInf + M_x) * ∑ j ∈ inactiveSet h x, softMinWeight h θ j x by ring]

/-- Uniform extended CBF certification on general (possibly unbounded) safe sets. -/
theorem isECBF_softMin_general {N : ℕ} [NeZero N] {h : Fin N → E → ℝ} {F : E → E}
    (hF : LocallyLipschitz F) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hpos : StrictLieBoundaryOnZeroSet h F) (A : UnboundedTailAssumption h F)
    (hdom : TailExponentialDomination A) :
    ∃ θ_star > (0 : ℝ), ∀ θ > θ_star, IsECBF (fun x (_ : Unit) ↦ F x) univ (softMin h θ) := by
  obtain ⟨ε_core, M, r, d, hε_core, hε_core_le, hM, hr, hd, hcore_bounds⟩ :=
    exists_coreTube_partitionBounds hh hF.continuous hpos A.ε_pos
  obtain ⟨θ₀, hθ₀, B, hB⟩ := hdom
  obtain ⟨θ_tail, _, htail_pos⟩ := lieDeriv_softMin_pos_tail hh A hθ₀ hB
  let θ_star : ℝ := max (thetaStarCompact N ε_core r M d) θ_tail
  have hθ_star_pos : 0 < θ_star :=
    lt_max_of_lt_left (thetaStarCompact_pos (Nat.succ_le_of_lt (NeZero.pos N)) hr hM hd)
  refine ⟨θ_star, hθ_star_pos, fun θ hθ_gt ↦ ?_⟩
  have hθ_pos : 0 < θ := hθ_star_pos.trans hθ_gt
  have hθ_compact : thetaStarCompact N ε_core r M d < θ := (le_max_left _ _).trans_lt hθ_gt
  have hlie_zero : ∀ x : E, softMin h θ x = 0 → 0 < lieDeriv F (softMin h θ) x := fun x hx0 ↦ by
    have hx_tube := mem_epsTube_of_softMin_eq_zero hε_core hθ_pos
      ((le_max_left (Real.log N / ε_core) (thetaStarCore N r M d)).trans hθ_compact.le) hx0
    rw [← coreTube_union_tailTube h ε_core A.R] at hx_tube
    rcases hx_tube with hx_core | hx_tail
    · obtain ⟨I, _, hI, hJ⟩ := hcore_bounds x hx_core
      exact lieDeriv_softMin_pos_of_partitionBounds hr hM hd hθ_pos
        ((le_max_right (Real.log N / ε_core) (thetaStarCore N r M d)).trans_lt hθ_compact)
        (fun i ↦ (hh i).differentiable one_ne_zero x) hI hJ
    · rw [mem_tailTube_iff] at hx_tail
      have htube_sub := (mem_epsTube_iff h ε_core x).mp hx_tail.1
      exact htail_pos θ ((le_max_right _ _).trans_lt hθ_gt) x
        (mem_tailTube_iff.mpr ⟨⟨htube_sub.1, htube_sub.2.trans hε_core_le⟩, hx_tail.2⟩)
  have hreg : IsRegularValue (softMin h θ) 0 := fun x hx hgrad ↦ by
    have hlt := hlie_zero x hx; rw [lieDeriv_eq_inner_gradient, hgrad, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  refine converse_general (contDiff_softMin hh hθ_pos.ne') hreg (fun _ ↦ ())
    (fun _ _ ↦ mem_univ ()) hF.continuous.continuousOn fun x₀ hx₀ ↦ ?_
  obtain ⟨δ, hδ, x, hx_sol⟩ :=
    ODE.exists_localForwardODESol isOpen_univ hF.locallyLipschitzOn (mem_univ x₀)
  exact ⟨δ, hδ, x, hx_sol.apply_zero, fun t ht ↦
    ⟨(hx_sol.hasDerivWithinAt ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2)) fun _ hs ↦
        ⟨hs.1, hs.2.le⟩), ht.1.eq_or_lt.elim (fun h0 ↦ by rwa [← h0, hx_sol.apply_zero])
      fun ht_pos ↦ (mem_safeSet_iff _ _).mpr (le_of_lt
        (strictlyInside_Ioc_of_lieDeriv_pos_zeroSet (contDiff_softMin hh hθ_pos.ne')
          hlie_zero hx₀ hx_sol t ⟨ht_pos, ht.2.le⟩))⟩⟩

/-- Specialization of `Dynamics.isECBF_softMin_general` to `p = 0`. -/
theorem isECBF_softMin_general_of_p_eq_zero {N : ℕ} [NeZero N] {h : Fin N → E → ℝ} {F : E → E}
    (hF : LocallyLipschitz F) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hpos : StrictLieBoundaryOnZeroSet h F) (A : UnboundedTailAssumption h F) (hp : A.p = 0) :
    ∃ θ_star > (0 : ℝ), ∀ θ > θ_star, IsECBF (fun x (_ : Unit) ↦ F x) univ (softMin h θ) :=
  isECBF_softMin_general hF hh hpos A (tailExponentialDomination_of_p_eq_zero hp)

omit [FiniteDimensional ℝ E] in
/-- Lifting a closed-loop extended CBF certificate under feedback `k : E → U` to `(f, Uset)`. -/
theorem IsECBF.of_feedback {U : Type*} {f : E → U → E} {Uset : Set U} {k : E → U} {b : E → ℝ}
    (hclosed : IsECBF (fun x (_ : Unit) ↦ f x (k x)) univ b)
    (hk_mem : ∀ x ∈ safeSet b, k x ∈ Uset) : IsECBF f Uset b := by
  rcases hclosed with ⟨hb, γ, hγ, hspec⟩
  exact ⟨hb, γ, hγ, fun x hx ε hε ↦ let ⟨_, _, hlt⟩ := hspec x hx ε hε; ⟨k x, hk_mem x hx, hlt⟩⟩

/-- Open-loop control system certification for soft-min barriers on general unbounded safe sets. -/
theorem isECBF_softMin_general_openLoop {U : Type*} {N : ℕ} [NeZero N]
    {f : E → U → E} {Uset : Set U} {k : E → U} {h : Fin N → E → ℝ}
    (hF : LocallyLipschitz (fun x ↦ f x (k x))) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hk_mem : ∀ x ∈ safeSet (pointwiseMin h), k x ∈ Uset)
    (hpos : StrictLieBoundaryOnZeroSet h (fun x ↦ f x (k x)))
    (A : UnboundedTailAssumption h (fun x ↦ f x (k x))) (hdom : TailExponentialDomination A) :
    ∃ θ_star > (0 : ℝ), ∀ θ > θ_star, IsECBF f Uset (softMin h θ) := by
  obtain ⟨θ_star, hθ_star_pos, hclosed⟩ := isECBF_softMin_general hF hh hpos A hdom
  exact ⟨θ_star, hθ_star_pos, fun θ hθ ↦ (hclosed θ hθ).of_feedback fun x hx ↦ hk_mem x
    ((mem_safeSet_iff _ _).mpr
      (softMinSet_subset_pointwiseSafeSet (hθ_star_pos.trans hθ) h ((mem_safeSet_iff _ _).mp hx)))⟩

end UnboundedThreshold

/-! ## 5. Non-Degenerate Planar Witness Separating eCBF from CBF -/

section Witness2D

/-- Non-degenerate planar witness on `EuclideanSpace ℝ (Fin 2)` separating `Dynamics.IsECBF`
from `Dynamics.IsCBF` on an unbounded safe set with `p = 2 > 0` and `η r = r ^ 2`. -/
theorem witness_unbounded_softMin_fin2 :
    let h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := ![fun x ↦ x 1, fun x ↦ x 1 + 1 + x 0 ^ 2]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0, 1 - (x 1 - 1) * x 0 ^ 2]
    (∀ i : Fin 2, ContDiff ℝ 1 (h i)) ∧ ContDiff ℝ 1 F ∧
    ¬ Bornology.IsBounded (safeSet (pointwiseMin h)) ∧ (safeSet (pointwiseMin h)).Nonempty ∧
    StrictLieBoundaryOnZeroSet h F ∧ ∃ A : UnboundedTailAssumption h F, 0 < A.p ∧
      TailExponentialDomination A ∧ ∃ θ_star > (0 : ℝ), ∀ θ > θ_star,
        IsECBF (fun x (_ : Unit) ↦ F x) univ (softMin h θ) ∧
          ¬ IsCBF (fun x (_ : Unit) ↦ F x) univ (softMin h θ) := by
  intro h F
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2); let p1 := EuclideanSpace.proj (𝕜 :=
    ℝ) (1 : Fin 2)
  have hh : ∀ i : Fin 2, ContDiff ℝ 1 (h i) := fun i ↦ by
    fin_cases i
    · exact p1.contDiff
    · exact (p1.contDiff.add contDiff_const).add (p0.contDiff.pow 2)
  have hF : ContDiff ℝ 1 F := by
    rw [show F = fun x ↦ (x 0) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (1 - (x 1 - 1) * x 0 ^ 2) • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) from by
      ext x i; fin_cases i <;> simp [F]]
    exact (p0.contDiff.smul contDiff_const).add
      ((contDiff_const.sub ((p1.contDiff.sub contDiff_const).mul (p0.contDiff.pow 2))).smul
        contDiff_const)
  have hmin_act : ∀ x : EuclideanSpace ℝ (Fin 2), pointwiseMin h x = x 1 ∧ activeSet h x = {0} ∧
      inactiveSet h x = {1} ∧ constraintGap h 1 x = 1 + x 0 ^ 2 := fun x ↦ by
    have hlt : h 0 x < h 1 x := by dsimp [h]; nlinarith [sq_nonneg (x 0)]
    have hmin : pointwiseMin h x = x 1 := le_antisymm (pointwiseMin_le h x 0)
      ((le_pointwiseMin_iff h x (x 1)).mpr fun i ↦ by fin_cases i <;> [exact le_rfl; exact hlt.le])
    have hact : activeSet h x = {0} := by
      ext i; rw [mem_activeSet_iff, Finset.mem_singleton, hmin]; fin_cases i
      · simp [h]
      · simp [h]; nlinarith [sq_nonneg (x 0)]
    exact ⟨hmin, hact, by rw [inactiveSet_def, hact]; decide,
      by rw [constraintGap_def, hmin]; dsimp [h]; ring⟩
  have hlie : ∀ x : EuclideanSpace ℝ (Fin 2), lieDeriv F (h 0) x = 1 - (x 1 - 1) * x 0 ^ 2 ∧
      lieDeriv F (h 1) x = 1 - (x 1 - 1) * x 0 ^ 2 + 2 * x 0 ^ 2 := fun x ↦ by
    refine ⟨by change lieDeriv F p1 x = _; rw [lieDeriv_def, p1.fderiv]; rfl, ?_⟩
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ p0 y ^ 2) ((2 * x 0) • p0) x :=
      ((p0.hasFDerivAt (x := x)).pow 2).congr_fderiv (by ext w; simp [p0])
    rw [lieDeriv_def]; change (fderiv ℝ ((fun y ↦ p1 y + 1) + fun y ↦ p0 y ^ 2) x) (F x) = _
    rw [(((p1.hasFDerivAt (x := x)).add_const 1).add hd).fderiv]
    change p1 (F x) + (2 * x 0) * p0 (F x) = _; dsimp [p0, p1, F]; ring
  have htail : ∀ x ∈ tailTube h (1 / 2) 2, 0 ≤ x 1 ∧ x 1 ≤ 1 / 2 := fun x hx ↦ by
    have ht := (mem_epsTube_iff h (1 / 2) x).mp (mem_tailTube_iff.mp hx).1
    rwa [(hmin_act x).1] at ht
  let A : UnboundedTailAssumption h F := {
    ε := 1 / 2, R := 2, η := fun r ↦ r ^ 2, C := 3, p := 2, rInf := 1,
    ε_pos := by norm_num, R_pos := by norm_num, η_pos := fun r hr ↦ by nlinarith,
    η_mono := fun r₁ hr₁ _ _ hle ↦ by nlinarith [show (2 : ℝ) ≤ r₁ from hr₁],
    η_tendsto := tendsto_pow_atTop (by norm_num), C_nonneg := by norm_num,
    p_nonneg := by norm_num, rInf_pos := by norm_num,
    gap_ge := fun x hx j hj ↦ by
      rw [(hmin_act x).2.2.1, Finset.mem_singleton] at hj; subst hj
      have hnsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [(hmin_act x).2.2.2]; nlinarith [htail x hx],
    inact_lie_le := fun x hx j hj ↦ by
      rw [(hmin_act x).2.2.1, Finset.mem_singleton] at hj; subst hj
      have hx0 : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
        have h := PiLp.norm_apply_le x (0 : Fin 2); rw [Real.norm_eq_abs] at h
        simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg x)])
      rw [(hlie x).2, abs_of_nonneg (by nlinarith [htail x hx, sq_nonneg (x 0)]), Real.rpow_ofNat]
      nlinarith [norm_nonneg x, htail x hx, sq_nonneg (x 0)],
    act_lie_ge := fun x hx i hi ↦ by
      rw [(hmin_act x).2.1, Finset.mem_singleton] at hi; subst hi
      rw [(hlie x).1]; nlinarith [htail x hx, sq_nonneg (x 0)] }
  have hunb : ¬ Bornology.IsBounded (safeSet (pointwiseMin h)) := fun hbd ↦ by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbd
    let xR : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![max C 0 + 1, 0]
    have hdist := hC ((mem_safeSet_iff _ _).mpr (by rw [(hmin_act xR).1]; exact le_rfl))
      ((mem_safeSet_iff _ _).mpr (by rw [(hmin_act 0).1]; simp))
    have hle := PiLp.norm_apply_le xR (0 : Fin 2); rw [Real.norm_eq_abs] at hle
    rw [show xR 0 = max C 0 + 1 from rfl, abs_of_nonneg (by linarith [le_max_right C 0])] at hle
    rw [dist_zero_right] at hdist; linarith [le_max_left C 0]
  have hne : (safeSet (pointwiseMin h)).Nonempty :=
    ⟨0, (mem_safeSet_iff _ _).mpr (by rw [(hmin_act 0).1]; simp)⟩
  have hpos : StrictLieBoundaryOnZeroSet h F := fun x hx0 i hi ↦ by
    rw [(hmin_act x).2.1, Finset.mem_singleton] at hi; subst hi
    rw [(hmin_act x).1] at hx0; rw [(hlie x).1, hx0]; nlinarith [sq_nonneg (x 0)]
  have hdom : TailExponentialDomination A := by
    refine tailExponentialDomination_of_superlog_gap (tendsto_atTop_mono' atTop ?_ tendsto_id)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr
    have hlog : Real.log (1 + r) ≤ r := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + r)]
    calc id r = r ^ 2 / r := by rw [id, sq, mul_div_cancel_right₀ r (by linarith)]
      _ ≤ A.η r / Real.log (1 + r) :=
        div_le_div_of_nonneg_left (sq_nonneg r) (Real.log_pos (by linarith)) hlog
  obtain ⟨θ₀, hθ₀_pos, hECBF⟩ := isECBF_softMin_general hF.locallyLipschitz hh hpos A hdom
  refine ⟨hh, hF, hunb, hne, hpos, A, by norm_num [A], hdom,
    max θ₀ 1, lt_max_of_lt_left hθ₀_pos, fun θ hθ ↦ ⟨hECBF θ ((le_max_left _ _).trans_lt hθ), ?_⟩⟩
  have hθ1 : 1 < θ := (le_max_right _ _).trans_lt hθ; have hθ_pos : 0 < θ := zero_lt_one.trans hθ1
  rintro ⟨_, α, _, hspec⟩
  let t : ℝ := |-(α 2) - 1| + 3
  have htsq : 2 * |-(α 2) - 1| + 6 < t ^ 2 := by dsimp [t]; nlinarith [abs_nonneg (-(α 2) - 1)]
  let φ : ℝ → ℝ := fun s ↦ softMin h θ (WithLp.toLp 2 ![t, s])
  have hφ_cont : Continuous φ := by
    have hφeq : φ = fun s ↦ softMin h θ ((WithLp.toLp 2 ![t, 0] : EuclideanSpace ℝ (Fin 2)) +
        s • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))) := by
      funext s; refine congrArg (softMin h θ) (PiLp.ext fun i ↦ ?_); fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; change t = t + s * 0; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; change s = 0 + s * 1; ring
    rw [hφeq]; exact (continuous_softMin (fun i ↦ (hh i).continuous) θ).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hφ2 : φ 2 ≤ 2 := by
    change softMin h θ (WithLp.toLp 2 ![t, 2]) ≤ 2
    exact (softMin_le_pointwiseMin hθ_pos h (WithLp.toLp 2 ![t, 2])).trans_eq
      (by simpa using (hmin_act (WithLp.toLp 2 ![t, 2])).1)
  have hφ3 : 2 < φ 3 := by
    have hge := pointwiseMin_sub_log_div_le_softMin hθ_pos h (WithLp.toLp 2 ![t, 3])
    rw [(hmin_act (WithLp.toLp 2 ![t, 3])).1] at hge
    have hlog2 : Real.log 2 < 1 := by
      simpa [Real.log_exp] using Real.log_lt_log zero_lt_two
        (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)] : (2 : ℝ) < Real.exp 1)
    have hdiv : Real.log 2 / θ < 1 := (div_lt_one hθ_pos).mpr (hlog2.trans hθ1)
    change (3 : ℝ) - Real.log ↑(2 : ℕ) / θ ≤ φ 3 at hge; norm_num at hge; linarith
  obtain ⟨s, hs, hφs⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3)
    hφ_cont.continuousOn ⟨hφ2, hφ3.le⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, s]
  obtain ⟨_, _, hlt⟩ := hspec x ((mem_safeSet_iff _ _).mpr (by change 0 ≤ φ s; linarith [hφs]))
    1 one_pos
  change -(α (φ s)) - 1 < lieDeriv F (softMin h θ) x at hlt; rw [hφs] at hlt
  have hlie_eq : lieDeriv F (softMin h θ) x = softMinWeight h θ 0 x * lieDeriv F (h 0) x +
      softMinWeight h θ 1 x * lieDeriv F (h 1) x := by
    rw [lieDeriv_eq_inner_gradient,
      gradient_softMin hθ_pos.ne' fun i ↦ (hh i).differentiable one_ne_zero x,
      sum_inner, Fin.sum_univ_two]
    simp only [real_inner_smul_left, lieDeriv_eq_inner_gradient]
  have hw_sum : softMinWeight h θ 0 x + softMinWeight h θ 1 x = 1 := by
    have hsum := sum_softMinWeight_eq_one h θ x
    rwa [Fin.sum_univ_two] at hsum
  have hw1_le : softMinWeight h θ 1 x ≤ (t ^ 2)⁻¹ := by
    have hexp : softMinWeight h θ 1 x ≤ Real.exp (-(t ^ 2)) :=
      (softMinWeight_le_exp_neg_mul_constraintGap θ h 1 x).trans (Real.exp_le_exp.mpr
        (by rw [(hmin_act x).2.2.2]; change -θ * (1 + t ^ 2) ≤ -(t ^ 2); nlinarith [sq_nonneg t]))
    rw [Real.exp_neg] at hexp
    exact hexp.trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (by linarith [Real.add_one_le_exp (t ^ 2)]))
  have h4 : (4 : ℝ) ≤ t ^ 2 := by linarith [abs_nonneg (-(α 2) - 1)]
  have h0 : softMinWeight h θ 0 x * lieDeriv F (h 0) x ≤ (1 / 2) * (1 - t ^ 2) := by
    have hw0 : 1 / 2 ≤ softMinWeight h θ 0 x := by
      have hinv4 : (t ^ 2)⁻¹ ≤ (4 : ℝ)⁻¹ :=
        (inv_le_inv₀ (by positivity : (0 : ℝ) < t ^ 2) (by norm_num : (0 : ℝ) < 4)).mpr h4
      linarith
    have hl0 : lieDeriv F (h 0) x ≤ 1 - t ^ 2 := by
      rw [(hlie x).1]; change 1 - (s - 1) * t ^ 2 ≤ 1 - t ^ 2; nlinarith [hs.1, sq_nonneg t]
    have h1 : softMinWeight h θ 0 x * lieDeriv F (h 0) x ≤ softMinWeight h θ 0 x * (1 - t ^ 2) :=
      mul_le_mul_of_nonneg_left hl0 (softMinWeight_pos h θ 0 x).le
    have h2 : softMinWeight h θ 0 x * (1 - t ^ 2) ≤ (1 / 2) * (1 - t ^ 2) := by nlinarith
    linarith
  have h1 : softMinWeight h θ 1 x * lieDeriv F (h 1) x ≤ 2 := by
    have hl1 : lieDeriv F (h 1) x ≤ 1 + t ^ 2 := by
      rw [(hlie x).2]; change 1 - (s - 1) * t ^ 2 + 2 * t ^ 2 ≤
        1 + t ^ 2; nlinarith [hs.1, sq_nonneg t]
    have hm := (mul_le_mul_of_nonneg_left hl1 (softMinWeight_pos h θ 1 x).le).trans
      (mul_le_mul_of_nonneg_right hw1_le (by positivity))
    have ht_ne : t ^ 2 ≠ 0 := by positivity
    have hdiv : (t ^ 2)⁻¹ * (1 + t ^ 2) = (t ^ 2)⁻¹ + 1 := by
      rw [mul_add, mul_one, inv_mul_cancel₀ ht_ne]
    have hle1 : (t ^ 2)⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr (by linarith))
    linarith
  linarith [neg_abs_le (-(α 2) - 1)]

end Witness2D

end Dynamics
