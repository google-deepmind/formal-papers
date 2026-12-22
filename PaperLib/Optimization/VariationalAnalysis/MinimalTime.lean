module

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Normed.Module.Dual

import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Convex Minimal Time Functions, Minkowski Gauge Calculus, and Subdifferential Decomposition

Convex minimal time functional $\mathcal{T}^F_\Omega$ for an admissible dynamics set $F$ and target
$\Omega$ in a real normed space $E$: Minkowski gauge/support/polar calculus, projections,
subdifferentials, normal-cone plus gauge-contact decomposition, shifted-seminorm ball formulas,
and `[Nontrivial]` / concrete `ℝ` witnesses.

## Main declarations
- `VariationalAnalysis.dualNormalCone`, `VariationalAnalysis.realSupportFun`,
  `VariationalAnalysis.oneSidedPolar`, `VariationalAnalysis.IsAdmissibleDynamics`,
  `VariationalAnalysis.minimalTime`, `VariationalAnalysis.minimalTimeProj`,
  `VariationalAnalysis.minimalTimeSubgradSet`, `VariationalAnalysis.normalConeContactSet`,
  `VariationalAnalysis.gaugeContactCone`.
- `VariationalAnalysis.dualNormalCone_eq_subdifferential_charIndicator`,
  `VariationalAnalysis.dualNormalCone_eq_frechetNormalCone_of_convex`,
  `VariationalAnalysis.gauge_oneSidedPolar_eq_realSupportFun`,
  `VariationalAnalysis.apply_le_realSupportFun_mul_gauge`,
  `VariationalAnalysis.mem_subdifferential_gauge_iff`,
  `VariationalAnalysis.minimalTime_eq_sInf_gauge`,
  `VariationalAnalysis.subdifferential_minimalTime_of_mem`,
  `VariationalAnalysis.subdifferential_minimalTime_of_mem_proj`,
  `VariationalAnalysis.minimalTimeSubgradSet_eq_normalConeContactSet_add_gaugeContactCone`.
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology NNReal

namespace VariationalAnalysis

section DualNormalCone
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global convex normal cone to `Ω : Set E` at `x : E` in `StrongDual ℝ E`. -/
def dualNormalCone (Ω : Set E) (x : E) : Set (StrongDual ℝ E) :=
  {xStar | x ∈ Ω ∧ ∀ y ∈ Ω, xStar (y - x) ≤ 0}

theorem dualNormalCone_def (Ω : Set E) (x : E) :
    dualNormalCone Ω x = {xStar | x ∈ Ω ∧ ∀ y ∈ Ω, xStar (y - x) ≤ 0} := rfl

@[simp, grind =] theorem mem_dualNormalCone_iff {Ω : Set E} {x : E} {xStar : StrongDual ℝ E} :
    xStar ∈ dualNormalCone Ω x ↔ x ∈ Ω ∧ ∀ y ∈ Ω, xStar (y - x) ≤ 0 := Iff.rfl

/-- Outside `Ω`, `dualNormalCone Ω x` is empty. -/
theorem dualNormalCone_of_notMem {Ω : Set E} {x : E} (hx : x ∉ Ω) : dualNormalCone Ω x = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦ hx h.1

/-- Zero belongs to `dualNormalCone Ω x` if and only if `x ∈ Ω`. -/
theorem zero_mem_dualNormalCone_iff {Ω : Set E} {x : E} :
    (0 : StrongDual ℝ E) ∈ dualNormalCone Ω x ↔ x ∈ Ω := by simp

/-- The dual normal cone `dualNormalCone Ω x` is convex. -/
theorem convex_dualNormalCone (Ω : Set E) (x : E) : Convex ℝ (dualNormalCone Ω x) := by
  rintro xStar₁ hx₁ xStar₂ hx₂ a b ha hb _; refine ⟨hx₁.1, fun y hy ↦ ?_⟩
  change a * xStar₁ (y - x) + b * xStar₂ (y - x) ≤ 0
  linarith [mul_nonpos_of_nonneg_of_nonpos ha (hx₁.2 y hy),
    mul_nonpos_of_nonneg_of_nonpos hb (hx₂.2 y hy)]

/-- The dual normal cone `dualNormalCone Ω x` is norm-closed in `StrongDual ℝ E`. -/
theorem isClosed_dualNormalCone (Ω : Set E) (x : E) : IsClosed (dualNormalCone Ω x) := by
  by_cases hx : x ∈ Ω
  · have hEq : dualNormalCone Ω x =
        ⋂ y ∈ Ω, (fun xStar : StrongDual ℝ E ↦ xStar (y - x)) ⁻¹' Set.Iic 0 := by ext; simp [hx]
    exact hEq ▸ isClosed_biInter fun y _ ↦
      isClosed_Iic.preimage (ContinuousLinearMap.apply ℝ ℝ (y - x)).continuous
  · exact dualNormalCone_of_notMem hx ▸ isClosed_empty

/-- `dualNormalCone Ω x` equals `∂(charIndicator Ω)(x)` under `(topDualPairing ℝ E).flip`. -/
theorem dualNormalCone_eq_subdifferential_charIndicator (Ω : Set E) (x : E) :
    dualNormalCone Ω x = TauCeti.subdifferential (topDualPairing ℝ E).flip (charIndicator Ω) x := by
  ext xStar; rw [mem_dualNormalCone_iff, mem_subdifferential_charIndicator_iff]; rfl

end DualNormalCone

/-- For convex `Ω` in a normed space, `dualNormalCone Ω x = frechetNormalCone Ω x`. -/
theorem dualNormalCone_eq_frechetNormalCone_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} (hΩ : Convex ℝ Ω) (x : E) :
    dualNormalCone Ω x = frechetNormalCone Ω x := by
  by_cases hx : x ∈ Ω
  · ext xStar; rw [mem_dualNormalCone_iff, mem_frechetNormalCone_iff_of_convex hΩ hx]
    exact and_iff_right hx
  · rw [dualNormalCone_of_notMem hx, frechetNormalCone_of_notMem hx]

section SupportPolarGauge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real-valued support function $\sigma_F(x^*) := \sup_{x \in F} \langle x^*, x \rangle$. -/
noncomputable def realSupportFun (F : Set E) (xStar : StrongDual ℝ E) : ℝ :=
  sSup ((fun x : E ↦ xStar x) '' F)

theorem realSupportFun_def (F : Set E) (xStar : StrongDual ℝ E) :
    realSupportFun F xStar = sSup ((fun x : E ↦ xStar x) '' F) := rfl

/-- One-sided polar $F^\circ := \{x^* \in E^* \mid \forall x \in F,\ x^*(x) \le 1\}$. -/
def oneSidedPolar (F : Set E) : Set (StrongDual ℝ E) := {xStar | ∀ x ∈ F, xStar x ≤ 1}

theorem oneSidedPolar_def (F : Set E) : oneSidedPolar F = {xStar | ∀ x ∈ F, xStar x ≤ 1} := rfl

@[simp, grind =] theorem mem_oneSidedPolar_iff {F : Set E} {xStar : StrongDual ℝ E} :
    xStar ∈ oneSidedPolar F ↔ ∀ x ∈ F, xStar x ≤ 1 := Iff.rfl

/-- Admissibility of a dynamics set `F : Set E`: closed, bounded, convex, and `0 ∈ interior F`. -/
def IsAdmissibleDynamics (F : Set E) : Prop :=
  IsClosed F ∧ Bornology.IsBounded F ∧ Convex ℝ F ∧ (0 : E) ∈ interior F

theorem isAdmissibleDynamics_def (F : Set E) :
    IsAdmissibleDynamics F ↔
      IsClosed F ∧ Bornology.IsBounded F ∧ Convex ℝ F ∧ (0 : E) ∈ interior F := Iff.rfl

@[simp, grind =] theorem isAdmissibleDynamics_iff {F : Set E} :
    IsAdmissibleDynamics F ↔
      IsClosed F ∧ Bornology.IsBounded F ∧ Convex ℝ F ∧ (0 : E) ∈ interior F := Iff.rfl

private lemma bddAbove_image_apply_of_isBounded {F : Set E} (hF : Bornology.IsBounded F)
    (xStar : StrongDual ℝ E) : BddAbove ((fun x : E ↦ xStar x) '' F) := by
  obtain ⟨R, hR⟩ := hF.subset_closedBall (0 : E); refine ⟨‖xStar‖ * max R 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (le_abs_self (xStar x)).trans ((xStar.le_opNorm x).trans (mul_le_mul_of_nonneg_left
    ((mem_closedBall_zero_iff.1 (hR hx)).trans (le_max_left R 0)) (norm_nonneg xStar)))

private lemma IsAdmissibleDynamics.mem_nhds_zero {F : Set E} (hF : IsAdmissibleDynamics F) :
    F ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.1 hF.2.2.2

private lemma IsAdmissibleDynamics.zero_mem {F : Set E} (hF : IsAdmissibleDynamics F) :
    (0 : E) ∈ F := interior_subset hF.2.2.2

private lemma IsAdmissibleDynamics.nonempty {F : Set E} (hF : IsAdmissibleDynamics F) :
    F.Nonempty := ⟨0, hF.zero_mem⟩

private lemma IsAdmissibleDynamics.absorbent {F : Set E} (hF : IsAdmissibleDynamics F) :
    Absorbent ℝ F := absorbent_nhds_zero hF.mem_nhds_zero

private lemma IsAdmissibleDynamics.isVonNBounded {F : Set E} (hF : IsAdmissibleDynamics F) :
    Bornology.IsVonNBounded ℝ F := (NormedSpace.isVonNBounded_iff ℝ).2 hF.2.1

/-- For nonempty bounded `F`, `xStar ∈ oneSidedPolar F ↔ realSupportFun F xStar ≤ 1`. -/
theorem mem_oneSidedPolar_iff_realSupportFun_le_one {F : Set E} (hFne : F.Nonempty)
    (hFbdd : Bornology.IsBounded F) {xStar : StrongDual ℝ E} :
    xStar ∈ oneSidedPolar F ↔ realSupportFun F xStar ≤ 1 := by
  rw [mem_oneSidedPolar_iff, realSupportFun_def]
  exact ⟨fun h ↦ csSup_le (hFne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx),
    fun h x hx ↦ (le_csSup (bddAbove_image_apply_of_isBounded hFbdd xStar) ⟨x, hx, rfl⟩).trans h⟩

/-- The support function of `Metric.closedBall (0 : E) 1` equals `‖xStar‖`. -/
theorem realSupportFun_closedBall_one (xStar : StrongDual ℝ E) :
    realSupportFun (Metric.closedBall (0 : E) 1) xStar = ‖xStar‖ := by
  rw [realSupportFun_def]
  have hbdd := bddAbove_image_apply_of_isBounded
    (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)) xStar
  refine le_antisymm (csSup_le ⟨xStar 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩ ?_)
    (ContinuousLinearMap.opNorm_le_bound _
      (le_csSup hbdd ⟨0, Metric.mem_closedBall_self zero_le_one, xStar.map_zero⟩) fun x ↦ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact (le_abs_self (xStar x)).trans ((xStar.le_opNorm x).trans
      (by simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) (norm_nonneg xStar)))
  · by_cases hx : x = 0
    · simp [hx]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hmem : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxpos.le),
          inv_mul_cancel₀ hxpos.ne']
      have hpos := le_csSup hbdd ⟨_, hmem, rfl⟩
      have hneg := le_csSup hbdd ⟨_, by
        rwa [mem_closedBall_zero_iff, norm_neg, ← mem_closedBall_zero_iff], rfl⟩
      dsimp only at hpos hneg; rw [xStar.map_neg, neg_le] at hneg
      have habs : ‖xStar (‖x‖⁻¹ • x)‖ ≤ sSup ((fun z : E ↦ xStar z) '' Metric.closedBall 0 1) := by
        rw [Real.norm_eq_abs, abs_le]; exact ⟨hneg, hpos⟩
      rw [xStar.map_smul, smul_eq_mul, norm_mul,
        Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_le_iff₀ hxpos] at habs; linarith

/-- The one-sided polar of `Metric.closedBall (0 : E) 1` is `Metric.closedBall 0 1`. -/
theorem oneSidedPolar_closedBall_one :
    oneSidedPolar (Metric.closedBall (0 : E) 1) = Metric.closedBall (0 : StrongDual ℝ E) 1 := by
  ext xStar; rw [mem_oneSidedPolar_iff_realSupportFun_le_one
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isBounded_closedBall,
    realSupportFun_closedBall_one, mem_closedBall_zero_iff]

/-- The Minkowski gauge of `Metric.closedBall (0 : E) 1` equals `‖x‖`. -/
theorem gauge_closedBall_one (x : E) : gauge (Metric.closedBall (0 : E) 1) x = ‖x‖ := by
  rw [gauge_closedBall zero_le_one, div_one]

/-- Under `IsAdmissibleDynamics F`, `gauge F x = 0 ↔ x = 0`. -/
theorem gauge_eq_zero_iff {F : Set E} (hF : IsAdmissibleDynamics F) (x : E) :
    gauge F x = 0 ↔ x = 0 := gauge_eq_zero hF.absorbent hF.isVonNBounded

/-- Under `IsAdmissibleDynamics F`, `0 < gauge F x ↔ x ≠ 0`. -/
theorem gauge_pos_iff {F : Set E} (hF : IsAdmissibleDynamics F) (x : E) :
    0 < gauge F x ↔ x ≠ 0 := gauge_pos hF.absorbent hF.isVonNBounded

/-- Under `IsAdmissibleDynamics F`, every `x : E` satisfies `x ∈ gauge F x • F`. -/
theorem mem_gauge_smul_self {F : Set E} (hF : IsAdmissibleDynamics F) (x : E) :
    x ∈ gauge F x • F := by
  by_cases hx : x = 0
  · subst hx; rw [gauge_zero]; exact ⟨0, hF.zero_mem, by simp⟩
  · have hmem := (gauge_le_iff_mem_smul_closure hF.2.2.1 hF.mem_nhds_zero
      ((gauge_pos_iff hF x).2 hx)).1 le_rfl
    rwa [hF.1.closure_eq] at hmem

/-- Under `IsAdmissibleDynamics F`, `gauge F` is convex on `Set.univ`. -/
theorem convexOn_gauge {F : Set E} (hF : IsAdmissibleDynamics F) : ConvexOn ℝ Set.univ (gauge F) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ (gauge_add_le hF.2.2.1 hF.absorbent _ _).trans_eq <| by
    rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul]⟩

/-- Under `IsAdmissibleDynamics F`, `gauge F` is globally Lipschitz continuous. -/
theorem exists_lipschitzWith_gauge {F : Set E} (hF : IsAdmissibleDynamics F) :
    ∃ K : ℝ≥0, LipschitzWith K (gauge F) := hF.2.2.1.lipschitz_gauge hF.mem_nhds_zero

/-- Under `IsAdmissibleDynamics F`, `realSupportFun F xStar ≥ 0`. -/
theorem realSupportFun_nonneg {F : Set E} (hF : IsAdmissibleDynamics F)
    (xStar : StrongDual ℝ E) : 0 ≤ realSupportFun F xStar :=
  le_csSup (bddAbove_image_apply_of_isBounded hF.2.1 xStar) ⟨0, hF.zero_mem, xStar.map_zero⟩

/-- Under `IsAdmissibleDynamics F`, `realSupportFun F xStar = 0 ↔ xStar = 0`. -/
theorem realSupportFun_eq_zero_iff {F : Set E} (hF : IsAdmissibleDynamics F)
    (xStar : StrongDual ℝ E) : realSupportFun F xStar = 0 ↔ xStar = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext v; by_cases hv : v = 0
    · simp [hv]
    · obtain ⟨r, hrpos, hr⟩ := Metric.mem_nhds_iff.1 hF.mem_nhds_zero
      let c : ℝ := r / (2 * ‖v‖)
      have hcpos : 0 < c := div_pos hrpos (by positivity)
      have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hcnorm : ‖c • v‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg hcpos.le]
        exact (by field_simp : (r / (2 * ‖v‖)) * ‖v‖ = r / 2).trans_lt (half_lt_self hrpos)
      have hbdd := bddAbove_image_apply_of_isBounded hF.2.1 xStar
      have h1 : xStar (c • v) ≤ 0 := h ▸ le_csSup hbdd ⟨_, hr (mem_ball_zero_iff.2 hcnorm), rfl⟩
      have h2 : xStar (-(c • v)) ≤ 0 :=
        h ▸ le_csSup hbdd ⟨_, hr (mem_ball_zero_iff.2 (by rwa [norm_neg])), rfl⟩
      have h0 : xStar (c • v) = 0 := by linarith [xStar.map_neg (c • v)]
      rw [xStar.map_smul, smul_eq_mul, mul_eq_zero] at h0; exact h0.resolve_left hcpos.ne'
  · subst h; refine le_antisymm (csSup_le (hF.nonempty.image _) ?_) (realSupportFun_nonneg hF 0)
    rintro _ ⟨_, -, rfl⟩; simp

/-- Under `IsAdmissibleDynamics F`, `0 < realSupportFun F xStar ↔ xStar ≠ 0`. -/
theorem realSupportFun_pos_iff {F : Set E} (hF : IsAdmissibleDynamics F)
    (xStar : StrongDual ℝ E) : 0 < realSupportFun F xStar ↔ xStar ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, realSupportFun_eq_zero_iff hF]
  exact and_iff_right (realSupportFun_nonneg hF xStar)

/-- Positive homogeneity of `realSupportFun` for any `c ≥ 0`. -/
theorem realSupportFun_smul_of_nonneg (F : Set E) {c : ℝ} (hc : 0 ≤ c)
    (xStar : StrongDual ℝ E) : realSupportFun F (c • xStar) = c * realSupportFun F xStar := by
  have hImg : (fun x : E ↦ (c • xStar) x) '' F = c • ((fun x : E ↦ xStar x) '' F) := by
    ext r; simp [Set.mem_smul_set, smul_eq_mul]
  rw [realSupportFun_def, realSupportFun_def, hImg, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-- Subadditivity of `realSupportFun` for nonempty bounded `F`. -/
theorem realSupportFun_add_le {F : Set E} (hFne : F.Nonempty) (hFbdd : Bornology.IsBounded F)
    (xStar yStar : StrongDual ℝ E) :
    realSupportFun F (xStar + yStar) ≤ realSupportFun F xStar + realSupportFun F yStar :=
  csSup_le (hFne.image _) <| by
    rintro _ ⟨x, hx, rfl⟩
    exact add_le_add (le_csSup (bddAbove_image_apply_of_isBounded hFbdd xStar) ⟨x, hx, rfl⟩)
      (le_csSup (bddAbove_image_apply_of_isBounded hFbdd yStar) ⟨x, hx, rfl⟩)

/-- Dual gauge identity: `gauge (oneSidedPolar F) xStar = realSupportFun F xStar`. -/
theorem gauge_oneSidedPolar_eq_realSupportFun {F : Set E} (hF : IsAdmissibleDynamics F)
    (xStar : StrongDual ℝ E) : gauge (oneSidedPolar F) xStar = realSupportFun F xStar := by
  by_cases h0 : xStar = 0
  · subst h0; rw [gauge_zero, (realSupportFun_eq_zero_iff hF 0).2 rfl]
  · have hpos : 0 < realSupportFun F xStar := (realSupportFun_pos_iff hF xStar).2 h0
    have hbdd := bddAbove_image_apply_of_isBounded hF.2.1 xStar
    have hmem : xStar ∈ realSupportFun F xStar • oneSidedPolar F := by
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne', mem_oneSidedPolar_iff]; intro x hx
      change (realSupportFun F xStar)⁻¹ * xStar x ≤ 1
      exact (inv_mul_le_iff₀ hpos).2 ((le_csSup hbdd ⟨x, hx, rfl⟩).trans_eq (mul_one _).symm)
    refine le_antisymm (gauge_le_of_mem hpos.le hmem) (le_csInf ⟨_, hpos, hmem⟩ ?_)
    rintro t ⟨ht, yStar, hyStar, hty⟩; refine csSup_le (hF.nonempty.image _) ?_
    rintro _ ⟨x, hx, rfl⟩; have hty' : t • yStar = xStar := hty; rw [← hty']
    change t * yStar x ≤ t; exact mul_le_of_le_one_right ht.le (hyStar x hx)

/-- Pairing-support-gauge inequality: `xStar x ≤ realSupportFun F xStar * gauge F x`. -/
theorem apply_le_realSupportFun_mul_gauge {F : Set E} (hF : IsAdmissibleDynamics F)
    (x : E) (xStar : StrongDual ℝ E) : xStar x ≤ realSupportFun F xStar * gauge F x := by
  obtain ⟨u, hu, hux⟩ := mem_gauge_smul_self hF x; have hux' : gauge F x • u = x := hux
  have hle := le_csSup (bddAbove_image_apply_of_isBounded hF.2.1 xStar) ⟨u, hu, rfl⟩
  calc xStar x = xStar (gauge F x • u) := by rw [hux']
    _ = xStar u * gauge F x := by rw [xStar.map_smul, smul_eq_mul, mul_comm]
    _ ≤ realSupportFun F xStar * gauge F x := mul_le_mul_of_nonneg_right hle (gauge_nonneg x)

/-- Subdifferential of `gauge F` at `x : E` under `IsAdmissibleDynamics F`. -/
theorem mem_subdifferential_gauge_iff {F : Set E} (hF : IsAdmissibleDynamics F)
    {x : E} {xStar : StrongDual ℝ E} :
    xStar ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (gauge F z : EReal)) x ↔
      xStar ∈ oneSidedPolar F ∧ xStar x = gauge F x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  change (∀ x', gauge F x + xStar (x' - x) ≤ gauge F x') ↔ _
  refine ⟨fun h ↦ ⟨fun z hz ↦ ?_, ?_⟩, fun ⟨hpol, heq⟩ y ↦ ?_⟩
  · have hy := h (x + z); rw [add_sub_cancel_left] at hy
    linarith [gauge_add_le hF.2.2.1 hF.absorbent x z, gauge_le_one_of_mem hz]
  · have h0 := h 0; have h2 := h ((2 : ℝ) • x); rw [zero_sub, map_neg, gauge_zero] at h0
    rw [show (2 : ℝ) • x - x = x by rw [two_smul, add_sub_cancel_right],
      gauge_smul_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2), smul_eq_mul] at h2; linarith
  · rw [map_sub]
    have hsup := (mem_oneSidedPolar_iff_realSupportFun_le_one hF.nonempty hF.2.1).1 hpol
    linarith [(apply_le_realSupportFun_mul_gauge hF y xStar).trans
      (mul_le_of_le_one_left (gauge_nonneg y) hsup)]

/-- At the origin, the subdifferential of `gauge F` equals `oneSidedPolar F`. -/
theorem subdifferential_gauge_zero {F : Set E} (hF : IsAdmissibleDynamics F) :
    TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (gauge F z : EReal)) 0 =
      oneSidedPolar F := by ext; simp [mem_subdifferential_gauge_iff hF]

/-- Away from `0`, `∂(gauge F)(x) = {xStar | realSupportFun F xStar = 1 ∧ xStar x = gauge F x}`. -/
theorem subdifferential_gauge_of_ne_zero {F : Set E} (hF : IsAdmissibleDynamics F)
    {x : E} (hx : x ≠ 0) :
    TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (gauge F z : EReal)) x =
      {xStar | realSupportFun F xStar = 1 ∧ xStar x = gauge F x} := by
  ext xStar; rw [mem_subdifferential_gauge_iff hF, mem_oneSidedPolar_iff_realSupportFun_le_one
    hF.nonempty hF.2.1, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hle, heq⟩ ↦ ⟨le_antisymm hle ?_, heq⟩, fun ⟨heq1, heq⟩ ↦ ⟨heq1.le, heq⟩⟩
  have hpos := (gauge_pos_iff hF x).2 hx
  have hbd := apply_le_realSupportFun_mul_gauge hF x xStar; rw [heq] at hbd; nlinarith

end SupportPolarGauge

section MinimalTime
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Minimal time function $\mathcal{T}^F_\Omega(x) := \inf\{t \ge 0 \mid \Omega \cap (x + t F)
\ne \emptyset\}$. -/
noncomputable def minimalTime (F Ω : Set E) (x : E) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ (Ω ∩ ({x} + t • F)).Nonempty}

theorem minimalTime_def (F Ω : Set E) :
    minimalTime F Ω = fun x ↦ sInf {t : ℝ | 0 ≤ t ∧ (Ω ∩ ({x} + t • F)).Nonempty} := rfl

theorem minimalTime_apply (F Ω : Set E) (x : E) :
    minimalTime F Ω x = sInf {t : ℝ | 0 ≤ t ∧ (Ω ∩ ({x} + t • F)).Nonempty} := rfl

/-- Minimal time projection $P^F_\Omega(x) := (x + \mathcal{T}^F_\Omega(x) F) \cap \Omega$. -/
noncomputable def minimalTimeProj (F Ω : Set E) (x : E) : Set E :=
  ({x} + minimalTime F Ω x • F) ∩ Ω

theorem minimalTimeProj_def (F Ω : Set E) (x : E) :
    minimalTimeProj F Ω x = ({x} + minimalTime F Ω x • F) ∩ Ω := rfl

@[simp, grind =] theorem mem_minimalTimeProj_iff {F Ω : Set E} {x ω : E} :
    ω ∈ minimalTimeProj F Ω x ↔ ω ∈ {x} + minimalTime F Ω x • F ∧ ω ∈ Ω := Iff.rfl

/-- `minimalTime F Ω x` is always nonnegative. -/
theorem minimalTime_nonneg (F Ω : Set E) (x : E) : 0 ≤ minimalTime F Ω x :=
  Real.sInf_nonneg fun _ h ↦ h.1

private lemma mem_singleton_add_gauge_smul {F : Set E} (hF : IsAdmissibleDynamics F) (x ω : E) :
    ω ∈ {x} + gauge F (ω - x) • F := by
  obtain ⟨u, hu, hux⟩ := mem_gauge_smul_self hF (ω - x)
  have hux' : gauge F (ω - x) • u = ω - x := hux
  exact ⟨x, rfl, gauge F (ω - x) • u, ⟨u, hu, rfl⟩, by change x + _ = ω; rw [hux', add_sub_cancel]⟩

private lemma bddBelow_image_gauge (F Ω : Set E) (x : E) :
    BddBelow ((fun ω ↦ gauge F (ω - x)) '' Ω) := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact gauge_nonneg _⟩

/-- Gauge-infimum representation: `minimalTime F Ω x = sInf ((fun ω ↦ gauge F (ω - x)) '' Ω)`. -/
theorem minimalTime_eq_sInf_gauge {F Ω : Set E} (hF : IsAdmissibleDynamics F) (hΩ : Ω.Nonempty)
    (x : E) : minimalTime F Ω x = sInf ((fun ω ↦ gauge F (ω - x)) '' Ω) := by
  obtain ⟨ω₀, hω₀⟩ := hΩ; rw [minimalTime_apply]
  refine le_antisymm (le_csInf ⟨gauge F (ω₀ - x), ω₀, hω₀, rfl⟩ ?_)
    (le_csInf ⟨gauge F (ω₀ - x), gauge_nonneg _, ω₀, hω₀,
      mem_singleton_add_gauge_smul hF x ω₀⟩ ?_)
  · rintro _ ⟨ω, hω, rfl⟩
    exact csInf_le ⟨0, fun _ ht ↦ ht.1⟩ ⟨gauge_nonneg _, ω, hω, mem_singleton_add_gauge_smul hF x ω⟩
  · rintro t ⟨ht, ω, hω, z, hz, y, ⟨u, hu, huy⟩, hzy⟩; rw [Set.mem_singleton_iff] at hz; subst hz
    have hzy' : z + t • u = ω := by have huy' : t • u = y := huy; rwa [huy']
    have hsub : ω - z ∈ t • F := ⟨u, hu, by change t • u = ω - z; rw [← hzy', add_sub_cancel_left]⟩
    exact (csInf_le (bddBelow_image_gauge F Ω z) ⟨ω, hω, rfl⟩).trans (gauge_le_of_mem ht hsub)

/-- When `F = Metric.closedBall 0 1`, `minimalTime F Ω x` equals `Metric.infDist x Ω`. -/
theorem minimalTime_closedBall_one_eq_infDist (Ω : Set E) (x : E) :
    minimalTime (Metric.closedBall (0 : E) 1) Ω x = Metric.infDist x Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · simp [minimalTime_apply, Metric.infDist_empty]
  · have hF : IsAdmissibleDynamics (Metric.closedBall (0 : E) 1) :=
      ⟨Metric.isClosed_closedBall, Metric.isBounded_closedBall, convex_closedBall 0 1,
        by rw [interior_closedBall 0 one_ne_zero]; exact Metric.mem_ball_self zero_lt_one⟩
    have hEq : (fun ω ↦ gauge (Metric.closedBall (0 : E) 1) (ω - x)) '' Ω = (dist x ·) '' Ω := by
      ext r; simp only [Set.mem_image, dist_eq_norm, gauge_closedBall_one, norm_sub_rev]
    rw [minimalTime_eq_sInf_gauge hF hΩ, hEq]; exact (Metric.isGLB_infDist hΩ).sInf_eq

/-- On `Ω`, `minimalTime F Ω x = 0` under `IsAdmissibleDynamics F`. -/
theorem minimalTime_of_mem {F Ω : Set E} (hF : IsAdmissibleDynamics F) {x : E} (hx : x ∈ Ω) :
    minimalTime F Ω x = 0 := by
  rw [minimalTime_eq_sInf_gauge hF ⟨x, hx⟩]
  exact le_antisymm (by simpa using csInf_le (bddBelow_image_gauge F Ω x) ⟨x, hx, by simp⟩)
    (Real.sInf_nonneg (by rintro _ ⟨_, _, rfl⟩; exact gauge_nonneg _))

/-- For admissible `F` and nonempty closed `Ω`, `minimalTime F Ω x = 0 ↔ x ∈ Ω`. -/
theorem minimalTime_eq_zero_iff {F Ω : Set E} (hF : IsAdmissibleDynamics F) (hΩne : Ω.Nonempty)
    (hΩcl : IsClosed Ω) (x : E) : minimalTime F Ω x = 0 ↔ x ∈ Ω := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ minimalTime_of_mem hF hx⟩
  rw [minimalTime_eq_sInf_gauge hF hΩne] at h0
  obtain ⟨R, hR⟩ := hF.2.1.subset_closedBall (0 : E)
  have hRpos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hFR := hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  have hseq : ∀ n : ℕ, ∃ ω ∈ Ω, gauge F (ω - x) < 1 / (n + 1 : ℝ) := fun n ↦ by
    obtain ⟨_, ⟨ω, hω, rfl⟩, hωlt⟩ := (csInf_lt_iff (bddBelow_image_gauge F Ω x) (hΩne.image _)).1
      (by rw [h0]; positivity : sInf ((fun ω ↦ gauge F (ω - x)) '' Ω) < 1 / (n + 1 : ℝ))
    exact ⟨ω, hω, hωlt⟩
  choose ω hωmem hωlt using hseq
  refine hΩcl.mem_of_tendsto (Metric.tendsto_atTop.2 fun ε hε ↦ ?_) (Eventually.of_forall hωmem)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hRpos); refine ⟨N, fun n hn ↦ ?_⟩
  have hnorm := (div_le_iff₀' hRpos).1
    (le_gauge_of_subset_closedBall hF.absorbent hRpos.le hFR (x := ω n - x))
  have hdiv : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by gcongr
  rw [dist_eq_norm]
  calc ‖ω n - x‖ ≤ max R 1 * (1 / (n + 1 : ℝ)) :=
        (hnorm.trans_lt (mul_lt_mul_of_pos_left (hωlt n) hRpos)).le
    _ < max R 1 * (ε / max R 1) :=
        (mul_le_mul_of_nonneg_left hdiv hRpos.le).trans_lt (mul_lt_mul_of_pos_left hN hRpos)
    _ = ε := mul_div_cancel₀ ε hRpos.ne'

/-- For admissible `F` and nonempty closed `Ω`, `0 < minimalTime F Ω x ↔ x ∉ Ω`. -/
theorem minimalTime_pos_iff {F Ω : Set E} (hF : IsAdmissibleDynamics F) (hΩne : Ω.Nonempty)
    (hΩcl : IsClosed Ω) (x : E) : 0 < minimalTime F Ω x ↔ x ∉ Ω := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, minimalTime_eq_zero_iff hF hΩne hΩcl]
  exact and_iff_right (minimalTime_nonneg F Ω x)

/-- Under `IsAdmissibleDynamics F`, `Ω.Nonempty`, and `Convex ℝ Ω`, `minimalTime F Ω` is convex. -/
theorem convexOn_minimalTime {F Ω : Set E} (hF : IsAdmissibleDynamics F) (hΩne : Ω.Nonempty)
    (hΩconv : Convex ℝ Ω) : ConvexOn ℝ Set.univ (minimalTime F Ω) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp_rw [minimalTime_eq_sInf_gauge hF hΩne]; refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨ω₁, hω₁, rfl⟩, h₁⟩ := (csInf_lt_iff (bddBelow_image_gauge F Ω x) (hΩne.image _)).1
    (lt_add_of_pos_right _ hε)
  obtain ⟨_, ⟨ω₂, hω₂, rfl⟩, h₂⟩ := (csInf_lt_iff (bddBelow_image_gauge F Ω y) (hΩne.image _)).1
    (lt_add_of_pos_right _ hε)
  have hstep : sInf ((fun ω ↦ gauge F (ω - (a • x + b • y))) '' Ω) ≤
      a * gauge F (ω₁ - x) + b * gauge F (ω₂ - y) := by
    refine (csInf_le (bddBelow_image_gauge F Ω _) ⟨_, hΩconv hω₁ hω₂ ha hb hab, rfl⟩).trans ?_
    dsimp only; rw [show a • ω₁ + b • ω₂ - (a • x + b • y) = a • (ω₁ - x) + b • (ω₂ - y) by
      simp only [smul_sub]; abel]
    exact (gauge_add_le hF.2.2.1 hF.absorbent _ _).trans_eq <| by
      rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul]
  have hstrict : a * gauge F (ω₁ - x) + b * gauge F (ω₂ - y) <
      a * (sInf ((fun ω ↦ gauge F (ω - x)) '' Ω) + ε) +
        b * (sInf ((fun ω ↦ gauge F (ω - y)) '' Ω) + ε) := by
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using h₂
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ ha')
        (mul_le_mul_of_nonneg_left h₂.le hb)
  have hεeq : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]; linarith

/-- Under `IsAdmissibleDynamics F` and `Ω.Nonempty`, `minimalTime F Ω` is globally Lipschitz. -/
theorem exists_lipschitzWith_minimalTime {F Ω : Set E} (hF : IsAdmissibleDynamics F)
    (hΩne : Ω.Nonempty) : ∃ K : ℝ≥0, LipschitzWith K (minimalTime F Ω) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_gauge hF
  refine ⟨K, LipschitzWith.of_le_add_mul _ fun x y ↦ ?_⟩
  simp_rw [minimalTime_eq_sInf_gauge hF hΩne]
  have hsub : sInf ((fun ω ↦ gauge F (ω - x)) '' Ω) - (K : ℝ) * dist x y ≤
      sInf ((fun ω ↦ gauge F (ω - y)) '' Ω) := by
    refine le_csInf (hΩne.image _) ?_; rintro _ ⟨ω, hω, rfl⟩; dsimp only
    have hxy := hK.dist_le_mul (ω - x) (ω - y)
    rw [Real.dist_eq, abs_le, show dist (ω - x) (ω - y) = dist x y by
      simp [dist_eq_norm, norm_sub_rev]] at hxy
    linarith [hxy.2, csInf_le (bddBelow_image_gauge F Ω x) ⟨ω, hω, rfl⟩]
  linarith

/-- Under `IsAdmissibleDynamics F` and `Ω.Nonempty`, `minimalTime F Ω` is continuous. -/
theorem continuous_minimalTime {F Ω : Set E} (hF : IsAdmissibleDynamics F) (hΩne : Ω.Nonempty) :
    Continuous (minimalTime F Ω) :=
  let ⟨_, hK⟩ := exists_lipschitzWith_minimalTime hF hΩne; hK.continuous

/-- Quantitative norm lower bound for `minimalTime F Ω` when `Ω` is nonempty and bounded. -/
theorem exists_pos_div_sub_one_le_minimalTime {F Ω : Set E} (hF : IsAdmissibleDynamics F)
    (hΩne : Ω.Nonempty) (hΩbdd : Bornology.IsBounded Ω) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x : E, ‖x‖ / γ - 1 ≤ minimalTime F Ω x := by
  obtain ⟨R, hR⟩ := hF.2.1.subset_closedBall (0 : E)
  obtain ⟨M, hM⟩ := hΩbdd.subset_closedBall (0 : E); let γ : ℝ := max (max R M) 1
  have hγpos : 0 < γ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hFR := hR.trans (Metric.closedBall_subset_closedBall
    ((le_max_left R M).trans (le_max_left _ 1)))
  have hΩM := hM.trans (Metric.closedBall_subset_closedBall
    ((le_max_right R M).trans (le_max_left _ 1)))
  refine ⟨γ, hγpos, fun x ↦ ?_⟩; rw [minimalTime_eq_sInf_gauge hF hΩne]
  refine le_csInf (hΩne.image _) ?_; rintro _ ⟨ω, hω, rfl⟩
  have hωnorm : ‖ω‖ ≤ γ := mem_closedBall_zero_iff.1 (hΩM hω)
  have hrev := norm_sub_norm_le x ω; rw [norm_sub_rev] at hrev
  exact (by field_simp : ‖x‖ / γ - 1 = (‖x‖ - γ) / γ).trans_le
    ((div_le_div_of_nonneg_right (by linarith) hγpos.le).trans
      (le_gauge_of_subset_closedBall hF.absorbent hγpos.le hFR))

/-- Distance lower bound for `minimalTime F Ω` under `IsAdmissibleDynamics F` and `Ω.Nonempty`. -/
theorem inv_mul_infDist_le_minimalTime {F Ω : Set E} (hF : IsAdmissibleDynamics F)
    (hΩne : Ω.Nonempty) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x : E, γ⁻¹ * Metric.infDist x Ω ≤ minimalTime F Ω x := by
  obtain ⟨R, hR⟩ := hF.2.1.subset_closedBall (0 : E); let γ : ℝ := max R 1
  have hγpos : 0 < γ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hFR := hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  refine ⟨γ, hγpos, fun x ↦ ?_⟩; rw [minimalTime_eq_sInf_gauge hF hΩne]
  refine le_csInf (hΩne.image _) ?_; rintro _ ⟨ω, hω, rfl⟩
  have hdist : Metric.infDist x Ω ≤ ‖ω - x‖ := by
    simpa [dist_eq_norm, norm_sub_rev] using Metric.infDist_le_dist_of_mem (x := x) hω
  exact (mul_le_mul_of_nonneg_left hdist (inv_nonneg.2 hγpos.le)).trans
    ((by rw [div_eq_inv_mul, mul_comm] : γ⁻¹ * ‖ω - x‖ = ‖ω - x‖ / γ).trans_le
      (le_gauge_of_subset_closedBall hF.absorbent hγpos.le hFR))

/-- Sublevel sets `{x : E | minimalTime F Ω x ≤ t}` are bounded when `Ω` is nonempty and bounded. -/
theorem isBounded_sublevel_minimalTime {F Ω : Set E} (hF : IsAdmissibleDynamics F)
    (hΩne : Ω.Nonempty) (hΩbdd : Bornology.IsBounded Ω) (t : ℝ) :
    Bornology.IsBounded {x : E | minimalTime F Ω x ≤ t} := by
  obtain ⟨γ, hγpos, hγ⟩ := exists_pos_div_sub_one_le_minimalTime hF hΩne hΩbdd
  refine (Metric.isBounded_iff_subset_closedBall (0 : E)).2 ⟨γ * (max t 0 + 1), fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff, mul_comm]
  exact (div_le_iff₀ hγpos).1 (by linarith [(hγ x).trans hx, le_max_left t 0])

/-- Norm coercivity along `Bornology.cobounded E` when `Ω` is nonempty and bounded. -/
theorem tendsto_minimalTime_cobounded {F Ω : Set E} (hF : IsAdmissibleDynamics F)
    (hΩne : Ω.Nonempty) (hΩbdd : Bornology.IsBounded Ω) :
    Tendsto (fun x : E ↦ (minimalTime F Ω x : EReal)) (Bornology.cobounded E) (𝓝 ⊤) := by
  obtain ⟨γ, hγpos, hγ⟩ := exists_pos_div_sub_one_le_minimalTime hF hΩne hΩbdd
  refine EReal.tendsto_nhds_top_iff_real.2 fun M ↦ Filter.eventually_iff_exists_mem.2
    ⟨(Metric.closedBall (0 : E) (γ * (max M 0 + 2)))ᶜ,
      Bornology.isBounded_compl_iff.1 (by simpa using Metric.isBounded_closedBall), fun x hx ↦ ?_⟩
  rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
  have hlt : max M 0 + 2 < ‖x‖ / γ := by rw [lt_div_iff₀ hγpos]; linarith
  exact EReal.coe_lt_coe_iff.2 ((by linarith [le_max_left M 0] : M < ‖x‖ / γ - 1).trans_le (hγ x))

/-- Gauge characterization of `minimalTimeProj`. -/
theorem mem_minimalTimeProj_iff_gauge_eq {F Ω : Set E} (hF : IsAdmissibleDynamics F)
    (hΩne : Ω.Nonempty) {x ω : E} :
    ω ∈ minimalTimeProj F Ω x ↔ ω ∈ Ω ∧ gauge F (ω - x) = minimalTime F Ω x := by
  rw [mem_minimalTimeProj_iff]
  refine ⟨fun ⟨⟨z, hz, y, ⟨u, hu, huy⟩, hzy⟩, hω⟩ ↦ ⟨hω, le_antisymm ?_ ?_⟩,
    fun ⟨hω, heq⟩ ↦ ⟨heq ▸ mem_singleton_add_gauge_smul hF x ω, hω⟩⟩
  · rw [Set.mem_singleton_iff] at hz; subst hz
    have hzy' : z + minimalTime F Ω z • u = ω := by
      have huy' : minimalTime F Ω z • u = y := huy; rwa [huy']
    exact gauge_le_of_mem (minimalTime_nonneg F Ω z)
      ⟨u, hu, by change minimalTime F Ω z • u = ω - z; rw [← hzy', add_sub_cancel_left]⟩
  · rw [minimalTime_eq_sInf_gauge hF hΩne]; exact csInf_le (bddBelow_image_gauge F Ω x) ⟨ω, hω, rfl⟩

/-- At any `x ∈ Ω`, the minimal time projection is `{x}`. -/
theorem minimalTimeProj_of_mem {F Ω : Set E} (hF : IsAdmissibleDynamics F) {x : E}
    (hx : x ∈ Ω) : minimalTimeProj F Ω x = {x} := by
  ext ω; rw [mem_minimalTimeProj_iff_gauge_eq hF ⟨x, hx⟩, minimalTime_of_mem hF hx,
    gauge_eq_zero_iff hF, sub_eq_zero, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.symm ▸ hx, h⟩⟩

/-- Every nonempty compact target `Ω` admits a minimal time projection for every `x : E`. -/
theorem nonempty_minimalTimeProj_of_isCompact {F Ω : Set E} (hF : IsAdmissibleDynamics F)
    (hΩne : Ω.Nonempty) (hΩcpt : IsCompact Ω) (x : E) : (minimalTimeProj F Ω x).Nonempty := by
  obtain ⟨ω, hω, hmin⟩ := hΩcpt.exists_isMinOn hΩne
    (((continuous_gauge hF.2.2.1 hF.mem_nhds_zero).comp
      (continuous_id.sub continuous_const)).continuousOn)
  refine ⟨ω, (mem_minimalTimeProj_iff_gauge_eq hF hΩne).2 ⟨hω, ?_⟩⟩
  rw [minimalTime_eq_sInf_gauge hF hΩne]
  exact le_antisymm (le_csInf (hΩne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hmin hw))
    (csInf_le (bddBelow_image_gauge F Ω x) ⟨ω, hω, rfl⟩)

end MinimalTime

section SubdifferentialMinimalTime
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normal-cone projection criterion: if `x ∈ Ω`, `0 ≠ xStar ∈ dualNormalCone Ω x`, `z ≠ 0`, and
`xStar z = realSupportFun F (-xStar) * gauge F (-z)`, then `x + z ∉ Ω`,
`minimalTime F Ω (x + z) = gauge F (-z)`, and `x ∈ minimalTimeProj F Ω (x + z)`. -/
theorem notMem_and_minimalTime_eq_and_mem_minimalTimeProj_of_mem_dualNormalCone
    {F Ω : Set E} (hF : IsAdmissibleDynamics F) {x z : E} {xStar : StrongDual ℝ E}
    (hx : x ∈ Ω) (hxStar : xStar ∈ dualNormalCone Ω x) (hxStar_ne : xStar ≠ 0)
    (hz_ne : z ≠ 0) (heq : xStar z = realSupportFun F (-xStar) * gauge F (-z)) :
    x + z ∉ Ω ∧ minimalTime F Ω (x + z) = gauge F (-z) ∧ x ∈ minimalTimeProj F Ω (x + z) := by
  have hσpos := (realSupportFun_pos_iff hF (-xStar)).2 (neg_ne_zero.2 hxStar_ne)
  have hgpos := (gauge_pos_iff hF (-z)).2 (neg_ne_zero.2 hz_ne)
  have hnot : x + z ∉ Ω := fun hmem ↦ (mul_pos hσpos hgpos).not_ge <| by
    have hle := hxStar.2 (x + z) hmem; rwa [add_sub_cancel_left, heq] at hle
  have hxsub : x - (x + z) = -z := by abel
  have htime : minimalTime F Ω (x + z) = gauge F (-z) := by
    rw [minimalTime_eq_sInf_gauge hF ⟨x, hx⟩]
    refine le_antisymm (csInf_le (bddBelow_image_gauge F Ω _) ⟨x, hx, by dsimp only; rw [hxsub]⟩)
      (le_csInf (Set.Nonempty.image _ ⟨x, hx⟩) ?_)
    rintro _ ⟨ω, hω, rfl⟩
    have h1 := apply_le_realSupportFun_mul_gauge hF (ω - (x + z)) (-xStar)
    have h3 : (-xStar) (ω - (x + z)) = xStar z - xStar (ω - x) := by
      change -(xStar (ω - (x + z))) = xStar z - xStar (ω - x); simp only [map_sub, map_add]; ring
    exact le_of_mul_le_mul_left (by linarith [hxStar.2 ω hω]) hσpos
  exact ⟨hnot, htime, (mem_minimalTimeProj_iff_gauge_eq hF ⟨x, hx⟩).2 ⟨hx, by rw [htime, hxsub]⟩⟩

/-- At any `x₀ ∈ Ω`, `∂(minimalTime F Ω)(x₀) = dualNormalCone Ω x₀ ∩ (- oneSidedPolar F)`. -/
theorem subdifferential_minimalTime_of_mem {F Ω : Set E} (hF : IsAdmissibleDynamics F)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    TauCeti.subdifferential (topDualPairing ℝ E).flip (fun x ↦ (minimalTime F Ω x : EReal)) x₀ =
      dualNormalCone Ω x₀ ∩ (- oneSidedPolar F) := by
  ext xStar; rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_inter_iff, mem_dualNormalCone_iff,
    Set.mem_neg, mem_oneSidedPolar_iff, minimalTime_of_mem hF hx₀]
  change (∀ y, 0 + xStar (y - x₀) ≤ minimalTime F Ω y) ↔ _
  refine ⟨fun h ↦ ⟨⟨hx₀, fun y hy ↦ ?_⟩, fun u hu ↦ ?_⟩, fun ⟨hN, hpol⟩ y ↦ ?_⟩
  · have hy' := h y; rwa [minimalTime_of_mem hF hy, zero_add] at hy'
  · have hy' := h (x₀ - u)
    rw [show x₀ - u - x₀ = -u by abel, zero_add, map_neg,
      minimalTime_eq_sInf_gauge hF ⟨x₀, hx₀⟩] at hy'
    exact hy'.trans ((csInf_le (bddBelow_image_gauge F Ω _) ⟨x₀, hx₀, rfl⟩).trans
      (by dsimp only; rw [show x₀ - (x₀ - u) = u by abel]; exact gauge_le_one_of_mem hu))
  · rw [zero_add, minimalTime_eq_sInf_gauge hF ⟨x₀, hx₀⟩]
    have hbd := (mem_oneSidedPolar_iff_realSupportFun_le_one hF.nonempty hF.2.1).1 hpol
    refine le_csInf (Set.Nonempty.image _ ⟨x₀, hx₀⟩) ?_; rintro _ ⟨ω, hω, rfl⟩
    have h2 := (apply_le_realSupportFun_mul_gauge hF (ω - y) (-xStar)).trans
      (mul_le_of_le_one_left (gauge_nonneg _) hbd)
    have hsplit : xStar (y - x₀) = (-xStar) (ω - y) + xStar (ω - x₀) := by
      change xStar (y - x₀) = -(xStar (ω - y)) + xStar (ω - x₀); simp only [map_sub]; ring
    linarith [hN.2 ω hω]

/-- At any `x₀ : E` admitting `p ∈ minimalTimeProj F Ω x₀`,
`∂(minimalTime F Ω)(x₀) = dualNormalCone Ω p ∩ (- ∂(gauge F)(p - x₀))`. -/
theorem subdifferential_minimalTime_of_mem_proj {F Ω : Set E} (hF : IsAdmissibleDynamics F)
    {x₀ p : E} (hp : p ∈ minimalTimeProj F Ω x₀) :
    TauCeti.subdifferential (topDualPairing ℝ E).flip (fun x ↦ (minimalTime F Ω x : EReal)) x₀ =
      dualNormalCone Ω p ∩ (- TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ (gauge F z : EReal)) (p - x₀)) := by
  have hpΩ : p ∈ Ω := hp.2; have hgp := ((mem_minimalTimeProj_iff_gauge_eq hF ⟨p, hpΩ⟩).1 hp).2
  ext xStar; rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_inter_iff, mem_dualNormalCone_iff,
    Set.mem_neg, TauCeti.mem_subdifferential_coe_iff]
  change (∀ y, minimalTime F Ω x₀ + xStar (y - x₀) ≤ minimalTime F Ω y) ↔
    (p ∈ Ω ∧ ∀ ω ∈ Ω, xStar (ω - p) ≤ 0) ∧
      ∀ z, gauge F (p - x₀) + (-xStar) (z - (p - x₀)) ≤ gauge F z
  refine ⟨fun h ↦ ⟨⟨hpΩ, fun ω hω ↦ ?_⟩, fun z ↦ ?_⟩, fun ⟨hN, hgauge⟩ y ↦ ?_⟩
  · have hy := h (x₀ + (ω - p))
    have hle : minimalTime F Ω (x₀ + (ω - p)) ≤ minimalTime F Ω x₀ := by
      rw [minimalTime_eq_sInf_gauge hF ⟨p, hpΩ⟩, ← hgp]
      exact csInf_le (bddBelow_image_gauge F Ω _)
        ⟨ω, hω, by dsimp only; rw [show ω - (x₀ + (ω - p)) = p - x₀ by abel]⟩
    rw [show x₀ + (ω - p) - x₀ = ω - p by abel] at hy; linarith
  · have hy := h (p - z)
    have hle : minimalTime F Ω (p - z) ≤ gauge F z := by
      rw [minimalTime_eq_sInf_gauge hF ⟨p, hpΩ⟩]
      exact csInf_le (bddBelow_image_gauge F Ω _)
        ⟨p, hpΩ, by dsimp only; rw [show p - (p - z) = z by abel]⟩
    have hlin : (-xStar) (z - (p - x₀)) = xStar (p - z - x₀) := by
      change -(xStar (z - (p - x₀))) = xStar (p - z - x₀); simp only [map_sub]; ring
    linarith [hgp, hlin]
  · rw [minimalTime_eq_sInf_gauge hF ⟨p, hpΩ⟩ y]
    refine le_csInf (Set.Nonempty.image _ ⟨p, hpΩ⟩) ?_; rintro _ ⟨ω, hω, rfl⟩
    have hlin : xStar (y - x₀) = (-xStar) ((ω - y) - (p - x₀)) + xStar (ω - p) := by
      change xStar (y - x₀) = -(xStar ((ω - y) - (p - x₀))) + xStar (ω - p)
      simp only [map_sub]; ring
    linarith [hgauge (ω - y), hN.2 ω hω, hgp, hlin]
end SubdifferentialMinimalTime

section SubgradLocusDecomposition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Subgradient locus $\{x \in E \mid x^* \in \partial \mathcal{T}^F_\Omega(x)\}$. -/
def minimalTimeSubgradSet (F Ω : Set E) (xStar : StrongDual ℝ E) : Set E :=
  {x | xStar ∈
    TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (minimalTime F Ω z : EReal)) x}

theorem minimalTimeSubgradSet_def (F Ω : Set E) (xStar : StrongDual ℝ E) :
    minimalTimeSubgradSet F Ω xStar = {x | xStar ∈
      TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (minimalTime F Ω z : EReal)) x} :=
  rfl

@[simp, grind =] theorem mem_minimalTimeSubgradSet_iff {F Ω : Set E} {xStar : StrongDual ℝ E}
    {x : E} : x ∈ minimalTimeSubgradSet F Ω xStar ↔ xStar ∈ TauCeti.subdifferential
      (topDualPairing ℝ E).flip (fun z ↦ (minimalTime F Ω z : EReal)) x := Iff.rfl

/-- Normal-cone contact set $\{x \in \Omega \mid x^* \in N_\Omega(x)\}$. -/
def normalConeContactSet (Ω : Set E) (xStar : StrongDual ℝ E) : Set E :=
  {x ∈ Ω | xStar ∈ dualNormalCone Ω x}

theorem normalConeContactSet_def (Ω : Set E) (xStar : StrongDual ℝ E) :
    normalConeContactSet Ω xStar = {x ∈ Ω | xStar ∈ dualNormalCone Ω x} := rfl

@[simp, grind =] theorem mem_normalConeContactSet_iff {Ω : Set E} {xStar : StrongDual ℝ E}
    {x : E} : x ∈ normalConeContactSet Ω xStar ↔ x ∈ Ω ∧ xStar ∈ dualNormalCone Ω x := Iff.rfl

/-- Gauge contact cone $\mathrm{T}(F, x^*) := \{z \in E \mid x^*(z) = \rho_F(-z)\}$. -/
def gaugeContactCone (F : Set E) (xStar : StrongDual ℝ E) : Set E :=
  {z : E | xStar z = gauge F (-z)}

theorem gaugeContactCone_def (F : Set E) (xStar : StrongDual ℝ E) :
    gaugeContactCone F xStar = {z : E | xStar z = gauge F (-z)} := rfl

@[simp, grind =] theorem mem_gaugeContactCone_iff {F : Set E} {xStar : StrongDual ℝ E} {z : E} :
    z ∈ gaugeContactCone F xStar ↔ xStar z = gauge F (-z) := Iff.rfl

/-- Subgradient-locus decomposition: under `IsAdmissibleDynamics F`, `realSupportFun F (-xStar) ≤ 1`
and universal existence of minimal time projections,
`minimalTimeSubgradSet F Ω xStar = normalConeContactSet Ω xStar + gaugeContactCone F xStar`. -/
theorem minimalTimeSubgradSet_eq_normalConeContactSet_add_gaugeContactCone {F Ω : Set E}
    (hF : IsAdmissibleDynamics F) {xStar : StrongDual ℝ E} (hσ : realSupportFun F (-xStar) ≤ 1)
    (hP : ∀ x : E, (minimalTimeProj F Ω x).Nonempty) :
    minimalTimeSubgradSet F Ω xStar = normalConeContactSet Ω xStar + gaugeContactCone F xStar := by
  ext x; rw [mem_minimalTimeSubgradSet_iff, Set.mem_add]; refine ⟨fun hx ↦ ?_, ?_⟩
  · by_cases hxΩ : x ∈ Ω
    · rw [subdifferential_minimalTime_of_mem hF hxΩ] at hx
      exact ⟨x, ⟨hxΩ, hx.1⟩, 0, by simp [mem_gaugeContactCone_iff], add_zero x⟩
    · obtain ⟨p, hp⟩ := hP x; rw [subdifferential_minimalTime_of_mem_proj hF hp] at hx
      have hne : p - x ≠ 0 := sub_ne_zero.2 fun h ↦ hxΩ (h ▸ hp.2)
      have hxg := hx.2; rw [Set.mem_neg, subdifferential_gauge_of_ne_zero hF hne] at hxg
      exact ⟨p, ⟨hp.2, hx.1⟩, x - p, by
        rw [mem_gaugeContactCone_iff, show -(x - p) = p - x by abel, ← hxg.2]; simp,
        add_sub_cancel p x⟩
  · rintro ⟨p, ⟨hpΩ, hpN⟩, z, hz, rfl⟩; rw [mem_gaugeContactCone_iff] at hz
    by_cases hz0 : z = 0
    · subst hz0; rw [add_zero, subdifferential_minimalTime_of_mem hF hpΩ]
      exact ⟨hpN, (mem_oneSidedPolar_iff_realSupportFun_le_one hF.nonempty hF.2.1).2 hσ⟩
    · have hgp : 0 < gauge F (-z) := (gauge_pos_iff hF (-z)).2 (neg_ne_zero.2 hz0)
      have hbd : gauge F (-z) ≤ realSupportFun F (-xStar) * gauge F (-z) := by
        simpa [hz] using apply_le_realSupportFun_mul_gauge hF (-z) (-xStar)
      have hEq1 : realSupportFun F (-xStar) = 1 := le_antisymm hσ (by nlinarith)
      have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by
        have := (realSupportFun_eq_zero_iff hF (-xStar)).2 (by simp [h0]); linarith
      have h27 := notMem_and_minimalTime_eq_and_mem_minimalTimeProj_of_mem_dualNormalCone
        hF hpΩ hpN hxStar_ne hz0 (by rw [hz, hEq1, one_mul])
      rw [subdifferential_minimalTime_of_mem_proj hF h27.2.2]; refine ⟨hpN, ?_⟩
      rw [Set.mem_neg, subdifferential_gauge_of_ne_zero hF (by simp [hz0])]
      exact ⟨hEq1, by rw [show p - (p + z) = -z by abel]; simpa using hz⟩

end SubgradLocusDecomposition

section ShiftedSeminormBall
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma continuous_seminorm_of_le (φ : Seminorm ℝ E) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hφ : ∀ x, φ x ≤ c₂ * ‖x‖) : Continuous φ :=
  continuous_iff_continuousAt.2 fun x ↦ Metric.continuousAt_iff.2 fun ε hε ↦
    ⟨ε / c₂, div_pos hε hc₂, fun y hy ↦ by
      rw [Real.dist_eq]; rw [dist_eq_norm] at hy
      exact (by simpa [Real.norm_eq_abs] using φ.norm_sub_map_le_sub y x : |φ y - φ x| ≤ _).trans_lt
        ((hφ (y - x)).trans_lt (by rwa [lt_div_iff₀ hc₂, mul_comm] at hy))⟩

/-- Closed unit ball `{x : E | φ x ≤ 1}` of an equivalent seminorm `φ` is admissible. -/
theorem isAdmissibleDynamics_setOf_seminorm_le_one (φ : Seminorm ℝ E)
    (hc₁ : ∃ c₁ > (0 : ℝ), ∀ x, c₁ * ‖x‖ ≤ φ x) (hc₂ : ∃ c₂ > (0 : ℝ), ∀ x, φ x ≤ c₂ * ‖x‖) :
    IsAdmissibleDynamics {x : E | φ x ≤ 1} := by
  obtain ⟨c₁, hc₁pos, hφ₁⟩ := hc₁; obtain ⟨c₂, hc₂pos, hφ₂⟩ := hc₂
  refine ⟨isClosed_le (continuous_seminorm_of_le φ hc₂pos hφ₂) continuous_const,
    (Metric.isBounded_iff_subset_closedBall (0 : E)).2 ⟨c₁⁻¹, fun x hx ↦ ?_⟩, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, inv_eq_one_div, le_div_iff₀' hc₁pos]; exact (hφ₁ x).trans hx
  · intro x hx y hy a b ha hb hab; rw [Set.mem_ofPred_eq] at hx hy ⊢
    exact (map_add_le_add φ _ _).trans <| by
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  · refine interior_mono (s := Metric.ball (0 : E) c₂⁻¹) (fun x hx ↦ ?_) ?_
    · rw [mem_ball_zero_iff] at hx
      exact (hφ₂ x).trans
        (by simpa [mul_inv_cancel₀ hc₂pos.ne'] using (mul_lt_mul_of_pos_left hx hc₂pos).le)
    · rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self (inv_pos.2 hc₂pos)

/-- The Minkowski gauge of `{x : E | φ x ≤ 1}` equals `φ`. -/
theorem gauge_setOf_seminorm_le_one (φ : Seminorm ℝ E) (x : E) :
    gauge {z : E | φ z ≤ 1} x = φ x := by
  by_cases hx : φ x = 0
  · refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (hx ▸ gauge_nonneg x)
    have hmem : x ∈ (ε / 2) • {z : E | φ z ≤ 1} := by
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (half_pos hε).ne', Set.mem_ofPred_eq,
        map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 (half_pos hε).le), hx, mul_zero]
      exact zero_le_one
    linarith [gauge_le_of_mem (half_pos hε).le hmem, hx]
  · have hxpos : 0 < φ x := (apply_nonneg φ x).lt_of_ne' hx
    have hmem : x ∈ φ x • {z : E | φ z ≤ 1} := by
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hxpos.ne', Set.mem_ofPred_eq, map_smul_eq_mul,
        Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_cancel₀ hxpos.ne']
    refine le_antisymm (gauge_le_of_mem hxpos.le hmem) (le_csInf ⟨φ x, hxpos, hmem⟩ ?_)
    rintro t ⟨ht, y, hy, htx⟩; rw [Set.mem_ofPred_eq] at hy; have htx' : t • y = x := htx
    rw [← htx', map_smul_eq_mul, Real.norm_of_nonneg ht.le]; exact mul_le_of_le_one_right ht.le hy

/-- The shifted `r`-dilate `{x₀} + r • {x | φ x ≤ 1}` equals `{x | φ (x - x₀) ≤ r}`. -/
theorem shiftedSeminormBall_eq (φ : Seminorm ℝ E) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    {x₀} + r • {x : E | φ x ≤ 1} = {x : E | φ (x - x₀) ≤ r} := by
  ext x; simp only [Set.mem_add, Set.mem_singleton_iff, exists_eq_left,
    Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', Set.mem_ofPred_eq]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x - x₀, ?_, add_sub_cancel x₀ x⟩⟩
  · rwa [show x - x₀ = y by rw [← hyx, add_sub_cancel_left], ← mul_one r, ← inv_mul_le_iff₀ hr,
      ← Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← map_smul_eq_mul]
  · rwa [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_iff₀ hr, mul_one]

/-- Closedness of the shifted seminorm ball `{x₀} + r • {x | φ x ≤ 1}`. -/
theorem isClosed_shiftedSeminormBall (φ : Seminorm ℝ E)
    (hc₂ : ∃ c₂ > (0 : ℝ), ∀ x, φ x ≤ c₂ * ‖x‖) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    IsClosed ({x₀} + r • {x : E | φ x ≤ 1}) := by
  obtain ⟨c₂, hc₂pos, hφ₂⟩ := hc₂; rw [shiftedSeminormBall_eq φ x₀ hr]
  exact isClosed_le ((continuous_seminorm_of_le φ hc₂pos hφ₂).comp
    (continuous_id.sub continuous_const)) continuous_const

/-- Boundedness of the shifted seminorm ball `{x₀} + r • {x | φ x ≤ 1}`. -/
theorem isBounded_shiftedSeminormBall (φ : Seminorm ℝ E)
    (hc₁ : ∃ c₁ > (0 : ℝ), ∀ x, c₁ * ‖x‖ ≤ φ x) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    Bornology.IsBounded ({x₀} + r • {x : E | φ x ≤ 1}) := by
  obtain ⟨c₁, hc₁pos, hφ₁⟩ := hc₁; rw [shiftedSeminormBall_eq φ x₀ hr]
  refine (Metric.isBounded_iff_subset_closedBall x₀).2 ⟨r / c₁, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀' hc₁pos]; exact (hφ₁ (x - x₀)).trans hx

/-- Convexity of the shifted seminorm ball `{x₀} + r • {x | φ x ≤ 1}`. -/
theorem convex_shiftedSeminormBall (φ : Seminorm ℝ E) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    Convex ℝ ({x₀} + r • {x : E | φ x ≤ 1}) := by
  rw [shiftedSeminormBall_eq φ x₀ hr]; intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq] at hx hy ⊢
  have hsub : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub]; exact (map_add_le_add φ _ _).trans <| by
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith

/-- Nonemptiness of the shifted seminorm ball `{x₀} + r • {x | φ x ≤ 1}`. -/
theorem nonempty_shiftedSeminormBall (φ : Seminorm ℝ E) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ({x₀} + r • {x : E | φ x ≤ 1}).Nonempty := by
  rw [shiftedSeminormBall_eq φ x₀ hr]; exact ⟨x₀, by simp [hr.le]⟩

private lemma radialProj_mem_and_seminorm (φ : Seminorm ℝ E) (x₀ x : E) {r : ℝ} (hr : 0 < r)
    (hx : r < φ (x - x₀)) :
    let p := x₀ + (r / φ (x - x₀)) • (x - x₀)
    p ∈ {x₀} + r • {z : E | φ z ≤ 1} ∧ φ (p - x) = φ (x - x₀) - r := by
  have hφpos : 0 < φ (x - x₀) := hr.trans hx
  let α : ℝ := r / φ (x - x₀); let p : E := x₀ + α • (x - x₀)
  have hαpos : 0 < α := div_pos hr hφpos; have hαlt : α < 1 := (div_lt_one hφpos).2 hx
  refine ⟨?_, ?_⟩
  · rw [shiftedSeminormBall_eq φ x₀ hr, Set.mem_ofPred_eq, show p - x₀ = α • (x - x₀) by simp [p],
      map_smul_eq_mul, Real.norm_of_nonneg hαpos.le]; simp [α, div_mul_cancel₀ _ hφpos.ne']
  · rw [show p - x = -(1 - α) • (x - x₀) by dsimp [p]; rw [neg_smul, sub_smul, one_smul]; abel,
      neg_smul, map_neg_eq_map, map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.2 hαlt.le),
      sub_mul, one_mul]; simp [α, div_mul_cancel₀ _ hφpos.ne']

/-- Minimal time formula for a shifted seminorm ball: `max (φ (x - x₀) - r) 0`. -/
theorem minimalTime_shiftedSeminormBall (φ : Seminorm ℝ E)
    (hc₁ : ∃ c₁ > (0 : ℝ), ∀ x, c₁ * ‖x‖ ≤ φ x) (hc₂ : ∃ c₂ > (0 : ℝ), ∀ x, φ x ≤ c₂ * ‖x‖)
    (x₀ : E) {r : ℝ} (hr : 0 < r) (x : E) :
    minimalTime {z : E | φ z ≤ 1} ({x₀} + r • {z : E | φ z ≤ 1}) x = max (φ (x - x₀) - r) 0 := by
  have hF := isAdmissibleDynamics_setOf_seminorm_le_one φ hc₁ hc₂
  have hΩne := nonempty_shiftedSeminormBall φ x₀ hr
  rw [minimalTime_eq_sInf_gauge hF hΩne]; simp_rw [gauge_setOf_seminorm_le_one φ]
  have hbdd : BddBelow ((fun ω ↦ φ (ω - x)) '' ({x₀} + r • {z : E | φ z ≤ 1})) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact apply_nonneg φ _⟩
  by_cases hx : φ (x - x₀) ≤ r
  · have hxmem : x ∈ {x₀} + r • {z : E | φ z ≤ 1} := (shiftedSeminormBall_eq φ x₀ hr).symm ▸ hx
    have h0 : sInf ((fun ω ↦ φ (ω - x)) '' ({x₀} + r • {z : E | φ z ≤ 1})) = 0 :=
      le_antisymm (by simpa using csInf_le hbdd ⟨x, hxmem, by simp⟩)
        (Real.sInf_nonneg (by rintro _ ⟨_, _, rfl⟩; exact apply_nonneg φ _))
    rw [h0, max_eq_right (sub_nonpos.2 hx)]
  · have hxlt : r < φ (x - x₀) := lt_of_not_ge hx
    obtain ⟨hpΩ, hφp⟩ := radialProj_mem_and_seminorm φ x₀ x hr hxlt
    rw [max_eq_left (sub_nonneg.2 hxlt.le)]
    refine le_antisymm (hφp ▸ csInf_le hbdd ⟨_, hpΩ, rfl⟩) (le_csInf (hΩne.image _) ?_)
    rintro _ ⟨ω, hω, rfl⟩; rw [shiftedSeminormBall_eq φ x₀ hr, Set.mem_ofPred_eq] at hω
    have htri := map_add_le_add φ (ω - x) (x₀ - ω)
    rw [show (ω - x) + (x₀ - ω) = -(x - x₀) by abel, map_neg_eq_map, ← neg_sub ω x₀,
      map_neg_eq_map] at htri; linarith

/-- Minimal time projections onto a shifted seminorm ball are everywhere nonempty. -/
theorem nonempty_minimalTimeProj_shiftedSeminormBall (φ : Seminorm ℝ E)
    (hc₁ : ∃ c₁ > (0 : ℝ), ∀ x, c₁ * ‖x‖ ≤ φ x) (hc₂ : ∃ c₂ > (0 : ℝ), ∀ x, φ x ≤ c₂ * ‖x‖)
    (x₀ : E) {r : ℝ} (hr : 0 < r) (x : E) :
    (minimalTimeProj {z : E | φ z ≤ 1} ({x₀} + r • {z : E | φ z ≤ 1}) x).Nonempty := by
  have hF := isAdmissibleDynamics_setOf_seminorm_le_one φ hc₁ hc₂
  by_cases hx : φ (x - x₀) ≤ r
  · rw [minimalTimeProj_of_mem hF ((shiftedSeminormBall_eq φ x₀ hr).symm ▸ hx)]; exact ⟨x, rfl⟩
  · have hxlt : r < φ (x - x₀) := lt_of_not_ge hx
    obtain ⟨hpΩ, hφp⟩ := radialProj_mem_and_seminorm φ x₀ x hr hxlt
    refine ⟨_, (mem_minimalTimeProj_iff_gauge_eq hF (nonempty_shiftedSeminormBall φ x₀ hr)).2
      ⟨hpΩ, ?_⟩⟩
    rw [gauge_setOf_seminorm_le_one φ, minimalTime_shiftedSeminormBall φ hc₁ hc₂ x₀ hr,
      max_eq_left (sub_nonneg.2 hxlt.le), hφp]

/-- Subdifferential of `minimalTime` for a shifted seminorm ball when `r < φ (bar_x - x₀)`. -/
theorem subdifferential_minimalTime_shiftedSeminormBall (φ : Seminorm ℝ E)
    (hc₁ : ∃ c₁ > (0 : ℝ), ∀ x, c₁ * ‖x‖ ≤ φ x) (hc₂ : ∃ c₂ > (0 : ℝ), ∀ x, φ x ≤ c₂ * ‖x‖)
    (x₀ bar_x : E) {r : ℝ} (hr : 0 < r) (hfar : r < φ (bar_x - x₀)) :
    TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun x ↦ (minimalTime {z : E | φ z ≤ 1} ({x₀} + r • {z : E | φ z ≤ 1}) x : EReal))
        bar_x =
      {xStar | realSupportFun {z : E | φ z ≤ 1} xStar = 1 ∧
        xStar (bar_x - x₀) = φ (bar_x - x₀)} := by
  let F : Set E := {z : E | φ z ≤ 1}; let Ω : Set E := {x₀} + r • F
  have hF := isAdmissibleDynamics_setOf_seminorm_le_one φ hc₁ hc₂
  have hφpos : 0 < φ (bar_x - x₀) := hr.trans hfar
  let α : ℝ := r / φ (bar_x - x₀); let p : E := x₀ + α • (bar_x - x₀)
  obtain ⟨hpΩ, hφp⟩ := radialProj_mem_and_seminorm φ x₀ bar_x hr hfar
  have hpsub : p - bar_x = -(1 - α) • (bar_x - x₀) := by
    dsimp [p]; rw [neg_smul, sub_smul, one_smul]; abel
  have hp_proj : p ∈ minimalTimeProj F Ω bar_x :=
    (mem_minimalTimeProj_iff_gauge_eq hF ⟨p, hpΩ⟩).2 ⟨hpΩ, by
      rw [gauge_setOf_seminorm_le_one φ, minimalTime_shiftedSeminormBall φ hc₁ hc₂ x₀ hr,
        max_eq_left (sub_nonneg.2 hfar.le), hφp]⟩
  have hne : p - bar_x ≠ 0 := fun h0 ↦ by
    have h0' : φ (p - bar_x) = 0 := by rw [h0, map_zero]
    linarith [hφp]
  have hsymm : ∀ xStar : StrongDual ℝ E, realSupportFun F (-xStar) = realSupportFun F xStar := by
    intro xStar; rw [realSupportFun_def, realSupportFun_def]; congr 1; ext t
    refine ⟨?_, ?_⟩ <;> rintro ⟨u, hu, rfl⟩ <;>
      exact ⟨-u, by simpa [F, map_neg_eq_map] using hu, by simp⟩
  rw [subdifferential_minimalTime_of_mem_proj hF hp_proj, subdifferential_gauge_of_ne_zero hF hne]
  ext xStar; rw [Set.mem_inter_iff, mem_dualNormalCone_iff, Set.mem_neg, Set.mem_ofPred_eq,
    Set.mem_ofPred_eq]
  change (p ∈ Ω ∧ ∀ y ∈ Ω, xStar (y - p) ≤ 0) ∧
      (realSupportFun F (-xStar) = 1 ∧ (-xStar) (p - bar_x) = gauge F (p - bar_x)) ↔ _
  have h1α : 0 < 1 - α := sub_pos.2 ((div_lt_one hφpos).2 hfar)
  have hφ_eq : φ (p - bar_x) = (1 - α) * φ (bar_x - x₀) := by
    rw [hpsub, neg_smul, map_neg_eq_map, map_smul_eq_mul, Real.norm_of_nonneg h1α.le]
  have hx_eq : (-xStar) (p - bar_x) = (1 - α) * xStar (bar_x - x₀) := by
    change -(xStar (p - bar_x)) = _; rw [hpsub, neg_smul, map_neg, neg_neg, xStar.map_smul]
    rfl
  rw [hsymm xStar, gauge_setOf_seminorm_le_one φ, hφ_eq, hx_eq, mul_right_inj' h1α.ne']
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hsup, hpair⟩ ↦ ⟨⟨hpΩ, fun y hy ↦ ?_⟩, hsup, hpair⟩⟩
  rw [show Ω = {x₀} + r • F from rfl, shiftedSeminormBall_eq φ x₀ hr, Set.mem_ofPred_eq] at hy
  have hybd := apply_le_realSupportFun_mul_gauge hF (y - x₀) xStar
  rw [hsup, one_mul, gauge_setOf_seminorm_le_one φ] at hybd
  have hpx₀ : xStar (p - x₀) = r := by
    rw [show p - x₀ = α • (bar_x - x₀) by simp [p], xStar.map_smul, smul_eq_mul, hpair]
    simp [α, div_mul_cancel₀ _ hφpos.ne']
  have hsplit : xStar (y - p) = xStar (y - x₀) - xStar (p - x₀) := by simp only [map_sub]; ring
  linarith

end ShiftedSeminormBall

section Witnesses
/-- Closed unit ball `Metric.closedBall (0 : E) 1` is an admissible dynamics set. -/
theorem isAdmissibleDynamics_closedBall_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsAdmissibleDynamics (Metric.closedBall (0 : E) 1) :=
  ⟨Metric.isClosed_closedBall, Metric.isBounded_closedBall, convex_closedBall 0 1,
    by rw [interior_closedBall 0 one_ne_zero]; exact Metric.mem_ball_self zero_lt_one⟩

/-- Every nontrivial real normed space admits both an admissible dynamics set (`closedBall 0 1`)
and a compact convex set (`{0}`) failing `IsAdmissibleDynamics`. -/
theorem exists_isAdmissibleDynamics_and_not (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ F₁ F₂ : Set E, IsAdmissibleDynamics F₁ ∧ ¬ IsAdmissibleDynamics F₂ := by
  refine ⟨Metric.closedBall 0 1, {0}, isAdmissibleDynamics_closedBall_one E, fun h ↦ ?_⟩
  obtain ⟨r, hrpos, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h.2.2.2)
  obtain ⟨x, hx0⟩ := exists_ne (0 : E); have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hmem : (r / (2 * ‖x‖)) • x ∈ Metric.ball (0 : E) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (by field_simp : (r / (2 * ‖x‖)) * ‖x‖ = r / 2).trans_lt (half_lt_self hrpos)
  have hzero := smul_eq_zero.1 (Set.mem_singleton_iff.1 (hball hmem))
  exact (div_pos hrpos (mul_pos zero_lt_two hxpos)).ne' (hzero.resolve_right hx0)

/-- Concrete 1D witness on `ℝ`: `normalConeContactSet [-1, 0] id = {0}`. -/
theorem normalConeContactSet_Icc_real :
    normalConeContactSet (Set.Icc (-1 : ℝ) 0) (ContinuousLinearMap.id ℝ ℝ) = {0} := by
  ext x; rw [mem_normalConeContactSet_iff, mem_dualNormalCone_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, _, h⟩ ↦ ?_, fun hx ↦ ?_⟩
  · linarith [hx.2, show (0 : ℝ) - x ≤ 0 by simpa using h 0 ⟨by norm_num, le_rfl⟩]
  · subst hx; exact ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩, fun y hy ↦ by simpa using hy.2⟩

/-- Concrete 1D witness on `ℝ`: `gaugeContactCone [-1, 1] id = Set.Ici 0`. -/
theorem gaugeContactCone_Icc_real :
    gaugeContactCone (Set.Icc (-1 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ) = Set.Ici 0 := by
  have hF : Set.Icc (-1 : ℝ) 1 = Metric.closedBall (0 : ℝ) 1 := by ext z; simp [abs_le]
  ext z; rw [mem_gaugeContactCone_iff, hF, gauge_closedBall_one, ContinuousLinearMap.id_apply,
    norm_neg, Real.norm_eq_abs, Set.mem_Ici]
  exact ⟨fun h ↦ h ▸ abs_nonneg z, fun h ↦ (abs_of_nonneg h).symm⟩

/-- Concrete 1D witness on `ℝ`: `minimalTimeSubgradSet [-1, 1] [-1, 0] id = Set.Ici 0`. -/
theorem minimalTimeSubgradSet_Icc_real :
    minimalTimeSubgradSet (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 0)
      (ContinuousLinearMap.id ℝ ℝ) = Set.Ici 0 := by
  have hF_eq : Set.Icc (-1 : ℝ) 1 = Metric.closedBall (0 : ℝ) 1 := by ext z; simp [abs_le]
  have hF : IsAdmissibleDynamics (Set.Icc (-1 : ℝ) 1) :=
    hF_eq ▸ isAdmissibleDynamics_closedBall_one ℝ
  have hΩne : (Set.Icc (-1 : ℝ) 0).Nonempty := ⟨0, by norm_num, le_rfl⟩
  have hσ : realSupportFun (Set.Icc (-1 : ℝ) 1) (-(ContinuousLinearMap.id ℝ ℝ)) ≤ 1 := by
    rw [hF_eq, realSupportFun_closedBall_one, norm_neg]; exact ContinuousLinearMap.norm_id_le
  rw [minimalTimeSubgradSet_eq_normalConeContactSet_add_gaugeContactCone hF hσ
    (nonempty_minimalTimeProj_of_isCompact hF hΩne isCompact_Icc),
    normalConeContactSet_Icc_real, gaugeContactCone_Icc_real, Set.singleton_add]; simp
end Witnesses
end VariationalAnalysis
