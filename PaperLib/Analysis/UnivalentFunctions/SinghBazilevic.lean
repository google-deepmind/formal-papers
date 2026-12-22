module

public import PaperLib.Analysis.UnivalentFunctions.BazilevicUnivalence
public import PaperLib.Analysis.UnivalentFunctions.PinchukPadmanabhan

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Singh Subclasses of Bazilevič Functions

Defines Singh's subclasses $\mathcal{B}_1(\vartheta, \rho)$ (`Complex.IsBazilevicTypeOne`) and
$\mathcal{B}_2(\vartheta, \rho)$ (`Complex.IsBazilevicTypeTwo`) on `Metric.ball (0 : ℂ) 1`,
proves the principal-power monodromy dichotomy for $\mathcal{B}_1(\vartheta, \rho)$, establishes
the inclusions $\mathcal{B}_2(\vartheta, 0) \subseteq \mathcal{B}_1(\vartheta, 0) \subseteq
\mathcal{B} \subseteq \mathcal{S}$ for $\vartheta > 0$, identifies the boundary subclasses
$\mathcal{B}_2(0, \rho) = \mathcal{S}^*(\rho)$ and $\mathcal{B}_2(1, 0) = \mathcal{P}'$
(Noshiro–Warschawski), and provides positive and negative witnesses under standard Lean axioms.

## Main declarations

- `Complex.IsBazilevicTypeOne`, `Complex.isBazilevicTypeOne_def`,
  `Complex.isBazilevicTypeOne_iff`, `Complex.IsBazilevicTypeOne.isNormalizedAnalytic`,
  `Complex.IsBazilevicTypeOne.dslope_ne_zero`, `Complex.IsBazilevicTypeOne.lt_one`,
  `Complex.IsBazilevicTypeOne.congr`, `Complex.IsBazilevicTypeOne.mono`,
  `Complex.IsBazilevicTypeOne.cpow_dichotomy`, `Complex.IsBazilevicTypeOne.isBazilevic`,
  `Complex.IsBazilevicTypeOne.isSchlicht`.
- `Complex.IsBazilevicTypeTwo`, `Complex.isBazilevicTypeTwo_def`,
  `Complex.isBazilevicTypeTwo_iff`, `Complex.IsBazilevicTypeTwo.isNormalizedAnalytic`,
  `Complex.IsBazilevicTypeTwo.dslope_ne_zero`, `Complex.IsBazilevicTypeTwo.lt_one`,
  `Complex.IsBazilevicTypeTwo.congr`, `Complex.IsBazilevicTypeTwo.mono`,
  `Complex.IsBazilevicTypeTwo.isBazilevicTypeOne`, `Complex.IsBazilevicTypeTwo.isBazilevic`,
  `Complex.IsBazilevicTypeTwo.isSchlicht`.
- Boundary characterizations and witnesses: `Complex.isBazilevicTypeTwo_zero_iff`,
  `Complex.isBazilevicTypeTwo_one_iff_of_nonneg`, `Complex.isBazilevicTypeTwo_one_zero_iff`,
  `Complex.isBazilevicTypeTwo_id`, `Complex.exists_isBazilevicTypeTwo`,
  `Complex.exists_not_isBazilevicTypeTwo`, `Complex.exists_not_isBazilevicTypeOne`.

## References

* Om Ahuja, Asena Çetinkaya, Naveen Kumar Jain, *Mittag-Leffler Operator Connected with Certain
  Subclasses of Bazilevič functions*, arXiv:2109.13509 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

private lemma dslope_eqOn_ball_of_eqOn {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, dslope_same,
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz,
      heq (mem_ball_self one_pos)]

private lemma logDerivNormalized_eqOn_ball_of_eqOn {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (logDerivNormalized f₁) (logDerivNormalized f₂) (Metric.ball 0 1) := fun z hz ↦ by
  have hd : Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) :=
    dslope_eqOn_ball_of_eqOn heq
  rw [logDerivNormalized_def, logDerivNormalized_def, hd hz,
    (hd.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]

private lemma dslope_id_eq_one (z : ℂ) : dslope (id : ℂ → ℂ) 0 z = 1 := by
  by_cases hz : z = 0
  · subst hz; simp [dslope_same]
  · rw [dslope_of_ne _ hz, slope_def_field]; simp [div_self hz]

private lemma logDerivNormalized_id_eq_one (z : ℂ) : logDerivNormalized (id : ℂ → ℂ) z = 1 := by
  rw [logDerivNormalized_def, funext dslope_id_eq_one]; simp

/-! ### 1. Singh's First Bazilevič Subclass $\mathcal{B}_1(\vartheta, \rho)$ -/

/-- Singh's first Bazilevič subclass $\mathcal{B}_1(\vartheta, \rho)$: functions $f \in \mathcal{A}$
with $f(z)/z \ne 0$ on `Metric.ball 0 1` for which there exists $g \in \mathcal{S}^*(0)$ such that
$z f'(z) / (f(z)^{1-\vartheta} g(z)^\vartheta) = \mathrm{logDerivNormalized}\ f\ z \cdot
(f(z)/z)^\vartheta / (g(z)/z)^\vartheta \in \mathcal{P}(\rho)$. -/
def IsBazilevicTypeOne (ϑ ρ : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∃ g : ℂ → ℂ, IsStarlikeOfOrder 0 g ∧
      IsCaratheodoryOfOrder ρ (fun z ↦
        logDerivNormalized f z * dslope f 0 z ^ (ϑ : ℂ) / dslope g 0 z ^ (ϑ : ℂ))

/-- Unapplied definitional unfolding of `Complex.IsBazilevicTypeOne`. -/
theorem isBazilevicTypeOne_def {ϑ ρ : ℝ} {f : ℂ → ℂ} :
    IsBazilevicTypeOne ϑ ρ f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∃ g : ℂ → ℂ, IsStarlikeOfOrder 0 g ∧
          IsCaratheodoryOfOrder ρ (fun z ↦
            logDerivNormalized f z * dslope f 0 z ^ (ϑ : ℂ) / dslope g 0 z ^ (ϑ : ℂ)) := by
  rw [IsBazilevicTypeOne]

/-- Characterization of `Complex.IsBazilevicTypeOne`. -/
@[simp, grind =]
theorem isBazilevicTypeOne_iff {ϑ ρ : ℝ} {f : ℂ → ℂ} :
    IsBazilevicTypeOne ϑ ρ f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∃ g : ℂ → ℂ, IsStarlikeOfOrder 0 g ∧
          IsCaratheodoryOfOrder ρ (fun z ↦
            logDerivNormalized f z * dslope f 0 z ^ (ϑ : ℂ) / dslope g 0 z ^ (ϑ : ℂ)) :=
  isBazilevicTypeOne_def

/-- Normalization projection from `Complex.IsBazilevicTypeOne`. -/
theorem IsBazilevicTypeOne.isNormalizedAnalytic {ϑ ρ : ℝ} {f : ℂ → ℂ}
    (hf : IsBazilevicTypeOne ϑ ρ f) : IsNormalizedAnalytic f := hf.1

/-- Nonvanishing of `dslope f 0` on `Metric.ball 0 1` for `Complex.IsBazilevicTypeOne`. -/
theorem IsBazilevicTypeOne.dslope_ne_zero {ϑ ρ : ℝ} {f : ℂ → ℂ} (hf : IsBazilevicTypeOne ϑ ρ f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := hf.2.1 z hz

/-- Order bound `ρ < 1` from `Complex.IsBazilevicTypeOne`. -/
theorem IsBazilevicTypeOne.lt_one {ϑ ρ : ℝ} {f : ℂ → ℂ} (hf : IsBazilevicTypeOne ϑ ρ f) :
    ρ < 1 :=
  let ⟨_, _, hp⟩ := hf.2.2; hp.lt_one

/-- Congruence of `Complex.IsBazilevicTypeOne` under agreement on `Metric.ball 0 1`. -/
theorem IsBazilevicTypeOne.congr {ϑ ρ : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsBazilevicTypeOne ϑ ρ f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsBazilevicTypeOne ϑ ρ f₂ := by
  obtain ⟨hf₁, hne₁, g, hg, hp⟩ := isBazilevicTypeOne_iff.mp hf
  have hd := dslope_eqOn_ball_of_eqOn heq
  have hl := logDerivNormalized_eqOn_ball_of_eqOn heq
  refine isBazilevicTypeOne_iff.mpr ⟨hf₁.congr heq, fun z hz ↦ (hd hz) ▸ hne₁ z hz, g, hg,
    hp.congr fun z hz ↦ ?_⟩
  dsimp only
  rw [hl hz, hd hz]

/-- Monotonicity of `Complex.IsBazilevicTypeOne` in the order `ρ`. -/
theorem IsBazilevicTypeOne.mono {ϑ ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) {f : ℂ → ℂ}
    (hf : IsBazilevicTypeOne ϑ ρ₂ f) : IsBazilevicTypeOne ϑ ρ₁ f := by
  obtain ⟨hfA, hne, g, hg, hp⟩ := isBazilevicTypeOne_iff.mp hf
  exact isBazilevicTypeOne_iff.mpr ⟨hfA, hne, g, hg, hp.mono hρ⟩

/-- Principal-power monodromy dichotomy for `Complex.IsBazilevicTypeOne`: when `0 < ϑ` and
`0 ≤ ρ`, either `ϑ` is a positive integer or `dslope f 0` maps `Metric.ball 0 1` into
`Complex.slitPlane`, and in both cases `exp (ϑ * holomorphicLogBall (dslope f 0) z) =
dslope f 0 z ^ (ϑ : ℂ)` on `Metric.ball 0 1`. -/
theorem IsBazilevicTypeOne.cpow_dichotomy {ϑ ρ : ℝ} (hϑ : 0 < ϑ) (hρ : 0 ≤ ρ) {f : ℂ → ℂ}
    (hf : IsBazilevicTypeOne ϑ ρ f) :
    ((∃ n : ℕ, 1 ≤ n ∧ ϑ = (n : ℝ)) ∨
        ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ∈ Complex.slitPlane) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.exp ((ϑ : ℂ) * holomorphicLogBall (dslope f 0) z) = dslope f 0 z ^ (ϑ : ℂ) := by
  obtain ⟨hfA, hne, g, hg, hp⟩ := isBazilevicTypeOne_iff.mp hf
  let p : ℂ → ℂ := fun z ↦
    logDerivNormalized f z * dslope f 0 z ^ (ϑ : ℂ) / dslope g 0 z ^ (ϑ : ℂ)
  have hlog_diff : DifferentiableOn ℂ (logDerivNormalized f) (Metric.ball 0 1) := by
    have hd := hfA.differentiableOn_dslope
    have hEq : Set.EqOn (logDerivNormalized f)
        (fun z ↦ 1 + z * deriv (dslope f 0) z / dslope f 0 z) (Metric.ball 0 1) :=
      fun z _ ↦ logDerivNormalized_def f z
    exact ((differentiableOn_const 1).add
      ((differentiableOn_id.mul (hd.deriv isOpen_ball)).div hd hne)).congr hEq
  have hlog_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z ≠ 0 := by
    intro z hz h0
    have hp_re : 0 < (p z).re := hρ.trans_lt (hp.re_gt hz)
    have hp0 : p z = 0 := by simp [p, h0]
    rw [hp0, zero_re] at hp_re
    exact lt_irrefl 0 hp_re
  have hcont_cpow : ContinuousOn (fun z ↦ dslope f 0 z ^ (ϑ : ℂ)) (Metric.ball 0 1) := by
    have hcont_rhs : ContinuousOn
        (fun z ↦ p z * dslope g 0 z ^ (ϑ : ℂ) / logDerivNormalized f z) (Metric.ball 0 1) :=
      (hp.differentiableOn.continuousOn.mul
        (hg.differentiableOn_dslope_cpow ϑ).continuousOn).div
        hlog_diff.continuousOn hlog_ne
    refine hcont_rhs.congr fun z hz ↦ ?_
    have hg_ne : dslope g 0 z ^ (ϑ : ℂ) ≠ 0 :=
      (Complex.cpow_def_of_ne_zero
        (Complex.slitPlane_ne_zero (hg.dslope_mem_slitPlane le_rfl hz)) (ϑ : ℂ)).symm ▸
          Complex.exp_ne_zero _
    dsimp only [p]
    field_simp [hlog_ne z hz, hg_ne]
  have hdich := cpow_dichotomy_of_continuousOn_cpow one_pos hϑ hfA.differentiableOn_dslope
    hfA.dslope_zero hcont_cpow
  refine ⟨hdich, fun z hz ↦ ?_⟩
  rcases hdich with ⟨n, _, rfl⟩ | hslit
  · rw [show (((n : ℝ) : ℂ)) = (n : ℂ) by norm_cast, Complex.cpow_natCast,
      Complex.exp_natCast_mul, exp_holomorphicLogBall hfA.differentiableOn_dslope hfA.dslope_zero
        hne hz]
  · rw [holomorphicLogBall_eq_log_of_mapsTo_slitPlane hfA.differentiableOn_dslope hfA.dslope_zero
      (fun w hw ↦ hslit w hw) hz, mul_comm, ← Complex.cpow_def_of_ne_zero (hne z hz)]

/-- Every function in Singh's class $\mathcal{B}_1(\vartheta, 0)$ ($\vartheta > 0$) is Bazilevič. -/
theorem IsBazilevicTypeOne.isBazilevic {ϑ : ℝ} (hϑ : 0 < ϑ) {f : ℂ → ℂ}
    (hf : IsBazilevicTypeOne ϑ 0 f) : IsBazilevic f := by
  obtain ⟨hfA, hne, g, hg, hp⟩ := isBazilevicTypeOne_iff.mp hf
  have hexp := (hf.cpow_dichotomy hϑ le_rfl).2
  let p : ℂ → ℂ := fun z ↦
    logDerivNormalized f z * dslope f 0 z ^ (ϑ : ℂ) / dslope g 0 z ^ (ϑ : ℂ)
  refine isBazilevic_iff.mpr ⟨ϑ, 0, g, p, isBazilevicWith_iff_differential.mpr
    ⟨hϑ, hfA, hg, isCaratheodoryOfOrder_zero_iff.mp hp, hne, fun z hz ↦ ?_⟩⟩
  have hg_ne : dslope g 0 z ^ (ϑ : ℂ) ≠ 0 :=
    (Complex.cpow_def_of_ne_zero
      (Complex.slitPlane_ne_zero (hg.dslope_mem_slitPlane le_rfl hz)) (ϑ : ℂ)).symm ▸
        Complex.exp_ne_zero _
  simp only [ofReal_zero, zero_mul, add_zero]
  rw [hexp z hz]
  dsimp only [p]
  exact (div_mul_cancel₀ _ hg_ne).symm

/-- Every function in Singh's class $\mathcal{B}_1(\vartheta, 0)$ ($\vartheta > 0$) is univalent
on `Metric.ball 0 1` (`Complex.IsSchlicht`). -/
theorem IsBazilevicTypeOne.isSchlicht {ϑ : ℝ} (hϑ : 0 < ϑ) {f : ℂ → ℂ}
    (hf : IsBazilevicTypeOne ϑ 0 f) : IsSchlicht f :=
  (hf.isBazilevic hϑ).isSchlicht

/-! ### 2. Singh's Second Bazilevič Subclass $\mathcal{B}_2(\vartheta, \rho)$ -/

/-- Singh's second Bazilevič subclass $\mathcal{B}_2(\vartheta, \rho)$ (obtained from
$\mathcal{B}_1(\vartheta, \rho)$ at $g = \mathrm{id}$): functions $f \in \mathcal{A}$ with
$f(z)/z \ne 0$ on `Metric.ball 0 1` such that
$\mathrm{logDerivNormalized}\ f\ z \cdot (f(z)/z)^\vartheta \in \mathcal{P}(\rho)$. -/
def IsBazilevicTypeTwo (ϑ ρ : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    IsCaratheodoryOfOrder ρ (fun z ↦ logDerivNormalized f z * dslope f 0 z ^ (ϑ : ℂ))

/-- Unapplied definitional unfolding of `Complex.IsBazilevicTypeTwo`. -/
theorem isBazilevicTypeTwo_def {ϑ ρ : ℝ} {f : ℂ → ℂ} :
    IsBazilevicTypeTwo ϑ ρ f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        IsCaratheodoryOfOrder ρ (fun z ↦ logDerivNormalized f z * dslope f 0 z ^ (ϑ : ℂ)) := by
  rw [IsBazilevicTypeTwo]

/-- Characterization of `Complex.IsBazilevicTypeTwo`. -/
@[simp, grind =]
theorem isBazilevicTypeTwo_iff {ϑ ρ : ℝ} {f : ℂ → ℂ} :
    IsBazilevicTypeTwo ϑ ρ f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        IsCaratheodoryOfOrder ρ (fun z ↦ logDerivNormalized f z * dslope f 0 z ^ (ϑ : ℂ)) :=
  isBazilevicTypeTwo_def

/-- Normalization projection from `Complex.IsBazilevicTypeTwo`. -/
theorem IsBazilevicTypeTwo.isNormalizedAnalytic {ϑ ρ : ℝ} {f : ℂ → ℂ}
    (hf : IsBazilevicTypeTwo ϑ ρ f) : IsNormalizedAnalytic f := hf.1

/-- Nonvanishing of `dslope f 0` on `Metric.ball 0 1` for `Complex.IsBazilevicTypeTwo`. -/
theorem IsBazilevicTypeTwo.dslope_ne_zero {ϑ ρ : ℝ} {f : ℂ → ℂ} (hf : IsBazilevicTypeTwo ϑ ρ f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := hf.2.1 z hz

/-- Order bound `ρ < 1` from `Complex.IsBazilevicTypeTwo`. -/
theorem IsBazilevicTypeTwo.lt_one {ϑ ρ : ℝ} {f : ℂ → ℂ} (hf : IsBazilevicTypeTwo ϑ ρ f) :
    ρ < 1 := hf.2.2.lt_one

/-- Congruence of `Complex.IsBazilevicTypeTwo` under agreement on `Metric.ball 0 1`. -/
theorem IsBazilevicTypeTwo.congr {ϑ ρ : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsBazilevicTypeTwo ϑ ρ f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsBazilevicTypeTwo ϑ ρ f₂ := by
  obtain ⟨hf₁, hne₁, hp⟩ := isBazilevicTypeTwo_iff.mp hf
  have hd := dslope_eqOn_ball_of_eqOn heq
  have hl := logDerivNormalized_eqOn_ball_of_eqOn heq
  refine isBazilevicTypeTwo_iff.mpr ⟨hf₁.congr heq, fun z hz ↦ (hd hz) ▸ hne₁ z hz,
    hp.congr fun z hz ↦ ?_⟩
  dsimp only
  rw [hl hz, hd hz]

/-- Monotonicity of `Complex.IsBazilevicTypeTwo` in the order `ρ`. -/
theorem IsBazilevicTypeTwo.mono {ϑ ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) {f : ℂ → ℂ}
    (hf : IsBazilevicTypeTwo ϑ ρ₂ f) : IsBazilevicTypeTwo ϑ ρ₁ f :=
  isBazilevicTypeTwo_iff.mpr ⟨hf.1, hf.2.1, hf.2.2.mono hρ⟩

/-- Inclusion $\mathcal{B}_2(\vartheta, \rho) \subseteq \mathcal{B}_1(\vartheta, \rho)$ via
$g = \mathrm{id} \in \mathcal{S}^*(0)$. -/
theorem IsBazilevicTypeTwo.isBazilevicTypeOne {ϑ ρ : ℝ} {f : ℂ → ℂ}
    (hf : IsBazilevicTypeTwo ϑ ρ f) : IsBazilevicTypeOne ϑ ρ f := by
  obtain ⟨hfA, hne, hp⟩ := isBazilevicTypeTwo_iff.mp hf
  refine isBazilevicTypeOne_iff.mpr ⟨hfA, hne, id, isStarlikeOfOrder_id zero_lt_one,
    hp.congr fun z _ ↦ ?_⟩
  dsimp only
  rw [dslope_id_eq_one, Complex.one_cpow, div_one]

/-- Every function in Singh's class $\mathcal{B}_2(\vartheta, 0)$ ($\vartheta > 0$) is Bazilevič. -/
theorem IsBazilevicTypeTwo.isBazilevic {ϑ : ℝ} (hϑ : 0 < ϑ) {f : ℂ → ℂ}
    (hf : IsBazilevicTypeTwo ϑ 0 f) : IsBazilevic f :=
  hf.isBazilevicTypeOne.isBazilevic hϑ

/-- Every function in Singh's class $\mathcal{B}_2(\vartheta, 0)$ ($\vartheta > 0$) is univalent
on `Metric.ball 0 1` (`Complex.IsSchlicht`). -/
theorem IsBazilevicTypeTwo.isSchlicht {ϑ : ℝ} (hϑ : 0 < ϑ) {f : ℂ → ℂ}
    (hf : IsBazilevicTypeTwo ϑ 0 f) : IsSchlicht f :=
  (hf.isBazilevic hϑ).isSchlicht

/-! ### 3. Boundary Specializations ($\mathcal{B}_3$, $\mathcal{B}_4$) and Witnesses -/

/-- Boundary characterization $\mathcal{B}_3(\rho) := \mathcal{B}_2(0, \rho) =
\mathcal{S}^*(\rho)$. -/
theorem isBazilevicTypeTwo_zero_iff {ρ : ℝ} {f : ℂ → ℂ} :
    IsBazilevicTypeTwo 0 ρ f ↔ IsStarlikeOfOrder ρ f := by
  constructor
  · intro hf
    obtain ⟨hfA, hne, hp⟩ := isBazilevicTypeTwo_iff.mp hf
    refine ⟨isNormalizedHolomorphicOn_ball_iff.mpr hfA, hne, fun z hz ↦ ?_⟩
    simpa only [ofReal_zero, Complex.cpow_zero, mul_one] using hp.re_gt hz
  · rintro ⟨hfH, hne, hre⟩
    have hfA : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hfH
    have hd := hfA.differentiableOn_dslope
    have hlog_diff : DifferentiableOn ℂ (logDerivNormalized f) (Metric.ball 0 1) := by
      have hEq : Set.EqOn (logDerivNormalized f)
          (fun z ↦ 1 + z * deriv (dslope f 0) z / dslope f 0 z) (Metric.ball 0 1) :=
        fun z _ ↦ logDerivNormalized_def f z
      exact ((differentiableOn_const 1).add
        ((differentiableOn_id.mul (hd.deriv isOpen_ball)).div hd hne)).congr hEq
    refine isBazilevicTypeTwo_iff.mpr ⟨hfA, hne, isCaratheodoryOfOrder_iff.mpr
      ⟨hlog_diff.congr fun z _ ↦ by simp, by simp [logDerivNormalized_zero], fun z hz ↦ by
        simpa only [ofReal_zero, Complex.cpow_zero, mul_one] using hre z hz⟩⟩

/-- Boundary characterization $\mathcal{B}_4(\rho) := \mathcal{B}_2(1, \rho) = \mathcal{P}'(\rho)$
for nonnegative order `0 ≤ ρ`. -/
theorem isBazilevicTypeTwo_one_iff_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℂ → ℂ} :
    IsBazilevicTypeTwo 1 ρ f ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ρ < (deriv f z).re := by
  constructor
  · intro hf
    obtain ⟨hfA, hne, hp⟩ := isBazilevicTypeTwo_iff.mp hf
    refine ⟨hfA, fun z hz ↦ ?_⟩
    have hgt := hp.re_gt hz
    rw [ofReal_one, Complex.cpow_one, hfA.logDerivNormalized_eq_deriv_div_dslope hz (hne z hz),
      div_mul_cancel₀ _ (hne z hz)] at hgt
    exact hgt
  · rintro ⟨hfA, hre⟩
    have hnw : IsNoshiroWarschawski f :=
      isNoshiroWarschawski_iff_deriv_re_pos.mpr ⟨hfA, fun z hz ↦ hρ.trans_lt (hre z hz)⟩
    have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 :=
      fun _ hz ↦ hnw.isSchlicht.dslope_ne_zero hz
    have heq : Set.EqOn (deriv f)
        (fun z ↦ logDerivNormalized f z * dslope f 0 z ^ ((1 : ℝ) : ℂ)) (Metric.ball 0 1) :=
      fun z hz ↦ by
        dsimp only
        rw [ofReal_one, Complex.cpow_one, hfA.logDerivNormalized_eq_deriv_div_dslope hz (hne z hz),
          div_mul_cancel₀ _ (hne z hz)]
    have hcara : IsCaratheodoryOfOrder ρ (deriv f) :=
      isCaratheodoryOfOrder_iff.mpr ⟨hfA.differentiableOn.deriv isOpen_ball, hfA.deriv_zero, hre⟩
    exact isBazilevicTypeTwo_iff.mpr ⟨hfA, hne, hcara.congr heq⟩

/-- Identification $\mathcal{B}_4(0) := \mathcal{B}_2(1, 0) = \mathcal{P}'$ with the
Noshiro–Warschawski class `Complex.IsNoshiroWarschawski`. -/
theorem isBazilevicTypeTwo_one_zero_iff {f : ℂ → ℂ} :
    IsBazilevicTypeTwo 1 0 f ↔ IsNoshiroWarschawski f :=
  (isBazilevicTypeTwo_one_iff_of_nonneg le_rfl).trans isNoshiroWarschawski_iff_deriv_re_pos.symm

/-- The identity map belongs to `Complex.IsBazilevicTypeTwo ϑ ρ id` whenever `ρ < 1`. -/
theorem isBazilevicTypeTwo_id {ϑ ρ : ℝ} (hρ : ρ < 1) : IsBazilevicTypeTwo ϑ ρ id := by
  refine isBazilevicTypeTwo_iff.mpr ⟨isNormalizedAnalytic_id,
    fun z _ ↦ by rw [dslope_id_eq_one]; exact one_ne_zero, ?_⟩
  have h1 : IsCaratheodoryOfOrder ρ (fun _ : ℂ ↦ (1 : ℂ)) :=
    isCaratheodoryOfOrder_iff.mpr ⟨differentiableOn_const 1, rfl, fun _ _ ↦ hρ⟩
  exact h1.congr fun z _ ↦ by
    dsimp only
    rw [logDerivNormalized_id_eq_one, dslope_id_eq_one, Complex.one_cpow, mul_one]

/-- Non-identity positive witness for `Complex.IsBazilevicTypeTwo`:
$f(z) = z + \frac{1}{4} z^2$ belongs to $\mathcal{B}_2(1, 0)$ (and is not `id`). -/
theorem exists_isBazilevicTypeTwo :
    ∃ f : ℂ → ℂ, f ≠ id ∧ IsBazilevicTypeTwo 1 0 f := by
  let f : ℂ → ℂ := fun z ↦ z + (1 / 4 : ℂ) * z ^ 2
  have hne : f ≠ id := fun h ↦ by
    have h1 := congrFun h 1
    norm_num [f] at h1
  have hderiv : ∀ z : ℂ, HasDerivAt f (1 + (1 / 2 : ℂ) * z) z := fun z ↦ by
    have h1 := (hasDerivAt_id' z).add ((hasDerivAt_pow 2 z).const_mul (1 / 4 : ℂ))
    exact h1.congr_deriv (by ring)
  have hfA : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_iff.mpr ⟨fun z _ ↦ (hderiv z).differentiableAt.differentiableWithinAt,
      by simp [f], by simpa using (hderiv 0).deriv⟩
  refine ⟨f, hne, (isBazilevicTypeTwo_one_iff_of_nonneg le_rfl).mpr ⟨hfA, fun z hz ↦ ?_⟩⟩
  rw [(hderiv z).deriv, add_re, one_re]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hnorm : ‖(1 / 2 : ℂ) * z‖ < 1 / 2 := by
    rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    linarith
  linarith [neg_abs_le ((1 / 2 : ℂ) * z).re,
    (Complex.abs_re_le_norm ((1 / 2 : ℂ) * z)).trans_lt hnorm]

/-- Negative witness for `Complex.IsBazilevicTypeTwo`: `fun z ↦ z ^ 2` fails `f'(0) = 1`. -/
theorem exists_not_isBazilevicTypeTwo (ϑ ρ : ℝ) :
    ∃ f : ℂ → ℂ, ¬ IsBazilevicTypeTwo ϑ ρ f :=
  ⟨fun z ↦ z ^ 2, fun hf ↦ one_ne_zero (hf.isNormalizedAnalytic.deriv_zero.symm.trans (by simp))⟩

/-- Negative witness for `Complex.IsBazilevicTypeOne`: `fun z ↦ z ^ 2` fails `f'(0) = 1`. -/
theorem exists_not_isBazilevicTypeOne (ϑ ρ : ℝ) :
    ∃ f : ℂ → ℂ, ¬ IsBazilevicTypeOne ϑ ρ f :=
  ⟨fun z ↦ z ^ 2, fun hf ↦ one_ne_zero (hf.isNormalizedAnalytic.deriv_zero.symm.trans (by simp))⟩

end Complex
