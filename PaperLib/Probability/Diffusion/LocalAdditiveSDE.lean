module

public import PaperLib.Probability.Diffusion.AdditiveNoise
public import PaperLib.Probability.Diffusion.LampertiTransform
public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local Pathwise Additive SDEs, Non-Explosion Bounds, and Bounded-Interval Lamperti Lifts

Pathwise well-posedness and Itô lifting for 1D locally Lipschitz additive-noise SDEs and
bounded-interval diffusions under standard Lean axioms:

1. **Wiener path-law uniqueness**: `map_continuousPath_eq_canonicalWienerMeasure`,
   `exists_continuousPath_ae_eq_and_map_eq_canonicalWienerMeasure`.
2. **Locally Lipschitz pathwise gluing**: `clampSymm`,
   `eq_of_solvesPathwiseAdditiveSDE_of_locallyLipschitz`, `localAdditiveSDESolution`,
   `isStronglyPredictable_localAdditiveSDESolution`,
   `isItoProcess_localAdditiveSDESolution_of_ae_solves`,
   `isItoProcess_comp_lampertiInv_of_solvesPathwiseAdditiveSDE`.
3. **Global non-explosion**:
   `solvesPathwiseAdditiveSDE_localAdditiveSDESolution_of_bddAbove_bddBelow_Iic`,
   `existsUnique_solvesPathwiseAdditiveSDE_of_bddAbove_bddBelow_Iic`.
4. **Bounded-interval $C^2$ Lamperti lift**: `boundedIntervalLampertiOrderIso`,
   `boundedIntervalLampertiInv`, `contDiff_boundedIntervalLampertiInv`,
   `isItoProcess_boundedIntervalLampertiInv_of_ae_solves`,
   `exists_boundedInterval_itoProcess_of_bddAbove_bddBelow_Iic`.
5. **Witnesses**: `exists_nontrivial_localAdditiveSDESolution_isItoProcess`,
   `not_solvesPathwiseAdditiveSDE_localAdditiveSDESolution_sq`.

## References

* Sebastian Builes, Jhoana P Romero-Leiton, Leon A. Valencia, *A comparative study of three
  mathematical approaches applied to the reversal of AMR*, arXiv:2411.05235 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Continuous Pre-Brownian Path-Law Uniqueness on `C(ℝ≥0, ℝ)` -/

section WienerPathUniqueness

/-- Pushing `P` forward along a continuous pre-Brownian motion produces `canonicalWienerMeasure`. -/
theorem map_continuousPath_eq_canonicalWienerMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hc : ∀ ω, Continuous (fun t ↦ W t ω)) :
    P.map (fun ω ↦ (⟨fun t ↦ W t ω, hc ω⟩ : C(ℝ≥0, ℝ))) = canonicalWienerMeasure := by
  let Φ : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ W t ω, hc ω⟩
  have hΦ_ae : AEMeasurable Φ P :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense (T := ℝ≥0) (E := ℝ) dense_univ).mpr
      fun t _ ↦ (hW.hasLaw_eval t).aemeasurable
  let _ : IsProbabilityMeasure (P.map Φ) := (Measure.isProbabilityMeasure_map_iff hΦ_ae).mpr ‹_›
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ ?_
  have hcomp : ContinuousMap.evalFinset I ∘ Φ = fun ω ↦ I.restrict (fun t ↦ W t ω) := by
    ext ω i; simp [ContinuousMap.evalFinset_apply, Φ]
  rw [((ContinuousMap.measurable_evalFinset I).aemeasurable).map_map_of_aemeasurable hΦ_ae,
    hcomp, funext (ContinuousMap.evalFinset_def I)]
  exact (hW.hasLaw I).map_eq.trans
    (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw I).map_eq.symm

/-- Every `P`-a.s. continuous pre-Brownian motion admits an a.e.-equal path map into `C(ℝ≥0, ℝ)`
with pushforward law `canonicalWienerMeasure`. -/
theorem exists_continuousPath_ae_eq_and_map_eq_canonicalWienerMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    ∃ Φ : Ω → C(ℝ≥0, ℝ), AEMeasurable Φ P ∧ (∀ᵐ ω ∂P, ∀ t, Φ ω t = W t ω) ∧
      P.map Φ = canonicalWienerMeasure := by
  classical
  let Φ : Ω → C(ℝ≥0, ℝ) := fun ω ↦ if h : Continuous (fun t ↦ W t ω) then ⟨_, h⟩ else 0
  have hae : ∀ᵐ ω ∂P, ∀ t, Φ ω t = W t ω := hc.mono fun ω hω t ↦ by simp [Φ, hω]
  have hW' : IsPreBrownianReal (fun t ω ↦ Φ ω t) P :=
    hW.congr fun t ↦ hae.mono fun _ hω ↦ (hω t).symm
  have hΦ_ae : AEMeasurable Φ P :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense (T := ℝ≥0) (E := ℝ) dense_univ).mpr
      fun t _ ↦ (hW'.hasLaw_eval t).aemeasurable
  have heq : (fun ω ↦ (⟨fun t ↦ Φ ω t, (Φ ω).continuous⟩ : C(ℝ≥0, ℝ))) = Φ := by ext ω t; rfl
  exact ⟨Φ, hΦ_ae, hae,
    by simpa only [heq] using map_continuousPath_eq_canonicalWienerMeasure hW' fun ω ↦
        (Φ ω).continuous_toFun⟩

end WienerPathUniqueness

/-! ### 2. Locally Lipschitz Pathwise Additive SDE Gluing on Raw Filtrations -/

section LocallyLipschitzPathwiseSDE

/-- Symmetrically clamped drift $y \mapsto b(\max(-m, \min(m, y)))$. -/
def clampSymm (m : ℕ) (b : ℝ → ℝ) (y : ℝ) : ℝ := b (max (-(m : ℝ)) (min (m : ℝ) y))

/-- Definitional function equality for `ProbabilityTheory.clampSymm`. -/
lemma clampSymm_def (m : ℕ) (b : ℝ → ℝ) :
    clampSymm m b = fun y ↦ b (max (-(m : ℝ)) (min (m : ℝ) y)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.clampSymm`. -/
@[simp, grind =]
lemma clampSymm_apply (m : ℕ) (b : ℝ → ℝ) (y : ℝ) :
    clampSymm m b y = b (max (-(m : ℝ)) (min (m : ℝ) y)) := by rfl

/-- When $|y| \le m$, `clampSymm m b y` coincides with `b y`. -/
lemma clampSymm_eq_self_of_abs_le {m : ℕ} (b : ℝ → ℝ) {y : ℝ} (hy : |y| ≤ (m : ℝ)) :
    clampSymm m b y = b y := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hy
  rw [clampSymm_apply, min_eq_right hhi, max_eq_right hlo]

private lemma lipschitzWith_clampProj (m : ℕ) :
    LipschitzWith 1 (fun y : ℝ ↦ max (-(m : ℝ)) (min (m : ℝ) y)) := by
  simpa using (LipschitzWith.const (-(m : ℝ))).max
    ((LipschitzWith.const (m : ℝ)).min LipschitzWith.id)

private lemma mem_Icc_clampProj (m : ℕ) (y : ℝ) :
    max (-(m : ℝ)) (min (m : ℝ) y) ∈ Icc (-(m : ℝ)) (m : ℝ) :=
  ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) (min_le_left _ _)⟩

/-- If `b` is $K$-Lipschitz on $[-m, m]$, then `clampSymm m b` is globally $K$-Lipschitz. -/
theorem lipschitzWith_clampSymm_of_lipschitzOnWith {m : ℕ} {b : ℝ → ℝ} {K : ℝ≥0}
    (hb : LipschitzOnWith K b (Icc (-(m : ℝ)) (m : ℝ))) :
    LipschitzWith K (clampSymm m b) := by
  intro y₁ y₂
  calc edist (clampSymm m b y₁) (clampSymm m b y₂)
      ≤ K * edist (max (-(m : ℝ)) (min (m : ℝ) y₁)) (max (-(m : ℝ)) (min (m : ℝ) y₂)) :=
        hb (mem_Icc_clampProj m y₁) (mem_Icc_clampProj m y₂)
    _ ≤ K * ((1 : ℝ≥0) * edist y₁ y₂) := by gcongr; exact lipschitzWith_clampProj m y₁ y₂
    _ = K * edist y₁ y₂ := by simp

/-- Any locally Lipschitz function on $\mathbb{R}$ is Lipschitz on every compact subset. -/
theorem LocallyLipschitz.lipschitzOnWith_of_isCompact {b : ℝ → ℝ} (hb : LocallyLipschitz b)
    {s : Set ℝ} (hs : IsCompact s) : ∃ K : ℝ≥0, LipschitzOnWith K b s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, lipschitzOnWith_empty 0 b⟩
  have hb_cont : Continuous b := hb.continuous
  choose Kx Ux hUx hKL using hb
  choose rx hrx hball using fun x ↦ Metric.mem_nhds_iff.mp (hUx x)
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover (fun x : s ↦ Metric.ball x.val (rx x.val))
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrx x)⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric hs (ι := t)
    (c := fun c ↦ Metric.ball c.val.val (rx c.val.val)) (fun _ ↦ Metric.isOpen_ball) fun x hx ↦ by
      obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (ht hx); exact mem_iUnion.mpr ⟨⟨c, hct⟩, hxc⟩
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hb_cont.continuousOn
  let K₁ : ℝ≥0 := t.sup fun c ↦ Kx c.val
  let K₂ : ℝ≥0 := (2 * max M 0 / δ).toNNReal
  refine ⟨max K₁ K₂, fun x hx y hy ↦ ?_⟩
  have hdist_le : dist (b x) (b y) ≤ (max K₁ K₂ : ℝ) * dist x y := by
    by_cases hxy : dist x y < δ
    · obtain ⟨c, hc⟩ := hδ x hx
      have hloc : dist (b x) (b y) ≤ (Kx c.val.val : ℝ) * dist x y :=
        (hKL c.val.val).dist_le_mul x (hball c.val.val (hc (Metric.mem_ball_self hδ_pos))) y
          (hball c.val.val (hc (by simpa [Metric.mem_ball, dist_comm] using hxy)))
      have hKc : Kx c.val.val ≤ K₁ := Finset.le_sup (f := fun z : s ↦ Kx z.val) c.property
      exact hloc.trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (hKc.trans (le_max_left _ _))) dist_nonneg)
    · have hbx : |b x| ≤ max M 0 := (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _)
      have hby : |b y| ≤ max M 0 := (Real.norm_eq_abs _ ▸ hM y hy).trans (le_max_left _ _)
      have htri : dist (b x) (b y) ≤ 2 * max M 0 :=
        Real.dist_eq (b x) (b y) ▸ (abs_sub _ _).trans (by linarith)
      have h2 : 2 * max M 0 ≤ (K₂ : ℝ) * dist x y := by
        rw [Real.coe_toNNReal _ (by positivity)]
        calc 2 * max M 0 = (2 * max M 0 / δ) * δ := by field_simp [hδ_pos.ne']
          _ ≤ (2 * max M 0 / δ) * dist x y :=
            mul_le_mul_of_nonneg_left (not_lt.mp hxy) (by positivity)
      exact htri.trans (h2.trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg))
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hdist_le

/-- For any locally Lipschitz drift `b : ℝ → ℝ` and `m : ℕ`, `clampSymm m b` is globally
Lipschitz on $\mathbb{R}$. -/
theorem LocallyLipschitz.exists_lipschitzWith_clampSymm {b : ℝ → ℝ} (hb : LocallyLipschitz b)
    (m : ℕ) : ∃ K : ℝ≥0, LipschitzWith K (clampSymm m b) :=
  let ⟨K, hK⟩ := LocallyLipschitz.lipschitzOnWith_of_isCompact hb
    (isCompact_Icc : IsCompact (Icc (-(m : ℝ)) (m : ℝ)))
  ⟨K, lipschitzWith_clampSymm_of_lipschitzOnWith hK⟩

private lemma eq_on_Icc_of_clamped_integral {b : ℝ → ℝ} (hb : LocallyLipschitz b)
    (y₀ : ℝ) (w : ℝ≥0 → ℝ) {Y₁ Y₂ : ℝ≥0 → ℝ} {T : ℝ≥0} (m : ℕ)
    (hY₁_cont : Continuous Y₁) (hY₂_cont : Continuous Y₂)
    (hY₁_eq : ∀ r ≤ T,
      Y₁ r = y₀ + (∫ s in (0 : ℝ)..(r : ℝ), clampSymm m b (Y₁ s.toNNReal)) + (w r - w 0))
    (hY₂_eq : ∀ r ≤ T,
      Y₂ r = y₀ + (∫ s in (0 : ℝ)..(r : ℝ), clampSymm m b (Y₂ s.toNNReal)) + (w r - w 0))
    {t : ℝ≥0} (ht : t ≤ T) : Y₁ t = Y₂ t := by
  obtain ⟨K, hK_lip⟩ := LocallyLipschitz.exists_lipschitzWith_clampSymm hb m
  let w₁ : ℝ≥0 → ℝ := fun r ↦ Y₁ r - y₀ - ∫ s in (0 : ℝ)..(r : ℝ), clampSymm m b (Y₁ s.toNNReal)
  let w₂ : ℝ≥0 → ℝ := fun r ↦ Y₂ r - y₀ - ∫ s in (0 : ℝ)..(r : ℝ), clampSymm m b (Y₂ s.toNNReal)
  have hw₁_zero : w₁ 0 = 0 := by
    have h0 : Y₁ 0 = y₀ := by simpa using hY₁_eq 0 zero_le
    simp [w₁, h0]
  have hw₂_zero : w₂ 0 = 0 := by
    have h0 : Y₂ 0 = y₀ := by simpa using hY₂_eq 0 zero_le
    simp [w₂, h0]
  have hsol₁ : SolvesPathwiseAdditiveSDE (clampSymm m b) y₀ w₁ Y₁ :=
    ⟨hY₁_cont, fun r ↦ by rw [hw₁_zero]; dsimp [w₁]; ring⟩
  have hsol₂ : SolvesPathwiseAdditiveSDE (clampSymm m b) y₀ w₂ Y₂ :=
    ⟨hY₂_cont, fun r ↦ by rw [hw₂_zero]; dsimp [w₂]; ring⟩
  have hle := abs_sub_le_of_solvesPathwiseAdditiveSDE_of_bound K.coe_nonneg
    (fun z₁ z₂ ↦ by simpa [Real.dist_eq] using hK_lip.dist_le_mul z₁ z₂)
    hsol₁ hsol₂ (T := T) (Δ := 0) (fun s hs ↦ by
      have h1 : w₁ s = w s - w 0 := by dsimp [w₁]; linarith [hY₁_eq s hs]
      have h2 : w₂ s = w s - w 0 := by dsimp [w₂]; linarith [hY₂_eq s hs]
      simp [hw₁_zero, hw₂_zero, h1, h2]) ht
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by simpa using hle) (abs_nonneg _)))

/-- Pathwise uniqueness on $\mathbb{R}_{\ge 0}$ for the additive-noise integral SDE under a locally
Lipschitz drift `b : ℝ → ℝ`. -/
theorem eq_of_solvesPathwiseAdditiveSDE_of_locallyLipschitz {b : ℝ → ℝ}
    (hb : LocallyLipschitz b) {y₀ : ℝ} {w Y₁ Y₂ : ℝ≥0 → ℝ}
    (hY₁ : SolvesPathwiseAdditiveSDE b y₀ w Y₁)
    (hY₂ : SolvesPathwiseAdditiveSDE b y₀ w Y₂) : Y₁ = Y₂ := by
  ext T
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn
    hY₁.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn
    hY₂.continuous.continuousOn
  obtain ⟨m, hm⟩ := exists_nat_ge (max M₁ M₂)
  have hbd₁ : ∀ s ≤ T, |Y₁ s| ≤ (m : ℝ) := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hM₁ s ⟨zero_le, hs⟩).trans ((le_max_left M₁ M₂).trans hm)
  have hbd₂ : ∀ s ≤ T, |Y₂ s| ≤ (m : ℝ) := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hM₂ s ⟨zero_le, hs⟩).trans ((le_max_right M₁ M₂).trans hm)
  refine eq_on_Icc_of_clamped_integral hb y₀ w m hY₁.continuous hY₂.continuous
    (fun r hr ↦ ?_) (fun r hr ↦ ?_) le_rfl
  · rw [intervalIntegral.integral_congr fun s hs ↦ clampSymm_eq_self_of_abs_le b (hbd₁ s.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr ((uIcc_of_le r.coe_nonneg ▸ hs).2.trans
        (NNReal.coe_le_coe.mpr hr))))]
    exact hY₁.eq_at r
  · rw [intervalIntegral.integral_congr fun s hs ↦ clampSymm_eq_self_of_abs_le b (hbd₂ s.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr ((uIcc_of_le r.coe_nonneg ▸ hs).2.trans
        (NNReal.coe_le_coe.mpr hr))))]
    exact hY₂.eq_at r

private def clampedPathBound (n : ℕ) (b : ℝ → ℝ) (y₀ : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop :=
  |y₀| ≤ (n : ℝ) ∧ ∀ q : ℚ, 0 ≤ q → (q : ℝ) < (t : ℝ) →
    |pathwiseAdditiveSDESolution (clampSymm n b) y₀ w (q : ℝ).toNNReal| ≤ (n : ℝ)

/-- Canonical glued pathwise solution of the additive-noise integral SDE with drift `b`, initial
state `y₀`, and driving path `w`, gluing the clamped Picard solutions along rational bound events
on `[0, t)`. -/
noncomputable def localAdditiveSDESolution (b : ℝ → ℝ) (y₀ : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, clampedPathBound n b y₀ w t then
    pathwiseAdditiveSDESolution (clampSymm (Nat.find h) b) y₀ w t else 0

/-- At `t = 0`, `ProbabilityTheory.localAdditiveSDESolution` starts at `y₀`. -/
@[simp, grind =]
lemma localAdditiveSDESolution_apply_zero (b : ℝ → ℝ) (y₀ : ℝ) (w : ℝ≥0 → ℝ) :
    localAdditiveSDESolution b y₀ w 0 = y₀ := by
  classical
  have hex : ∃ n : ℕ, clampedPathBound n b y₀ w 0 :=
    let ⟨n, hn⟩ := exists_nat_ge |y₀|
    ⟨n, hn, fun _ hq hlt ↦ absurd (Rat.cast_nonneg.mpr hq) (not_le_of_gt (NNReal.coe_zero ▸ hlt))⟩
  simp [localAdditiveSDESolution, hex]

private lemma abs_le_of_clampedPathBound {b : ℝ → ℝ} (hb : LocallyLipschitz b)
    {y₀ : ℝ} {w : ℝ≥0 → ℝ} (hw : Continuous w) {n : ℕ} {t : ℝ≥0}
    (hbd : clampedPathBound n b y₀ w t) :
    ∀ s ≤ t, |pathwiseAdditiveSDESolution (clampSymm n b) y₀ w s| ≤ (n : ℝ) := by
  let Yn := pathwiseAdditiveSDESolution (clampSymm n b) y₀ w
  obtain ⟨K, hK⟩ := LocallyLipschitz.exists_lipschitzWith_clampSymm hb n
  have hYn_sol := hK.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution y₀ hw
  intro s hst
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · rw [le_antisymm hst zero_le]; simpa [Yn] using hbd.1
  · rw [← not_lt]; intro hgt
    obtain ⟨ε, _, hball⟩ := Metric.mem_nhds_iff.mp
      ((continuous_abs.comp hYn_sol.continuous).isOpen_preimage _ isOpen_Ioi |>.mem_nhds hgt)
    let a : ℝ := max (0 : ℝ) ((s : ℝ) - ε / 2)
    let c : ℝ := min (t : ℝ) ((s : ℝ) + ε / 2)
    have hac : a < c := max_lt
      (lt_min (NNReal.coe_pos.mpr ht_pos) (by linarith [s.coe_nonneg]))
      (lt_min (by linarith [NNReal.coe_le_coe.mpr hst]) (by linarith))
    obtain ⟨q, hqa, hqc⟩ := exists_rat_btwn hac
    have hq_nn : 0 ≤ q := Rat.cast_nonneg.mp ((le_max_left (0 : ℝ) _).trans_lt hqa).le
    have hmem : ((q : ℝ).toNNReal) ∈ Metric.ball s ε := by
      rw [Metric.mem_ball, NNReal.dist_eq, Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq_nn), abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) ((s : ℝ) - ε / 2)],
        by linarith [min_le_right (t : ℝ) ((s : ℝ) + ε / 2)]⟩
    exact absurd (hbd.2 q hq_nn (hqc.trans_le (min_le_left _ _))) (not_le_of_gt (hball hmem))

private lemma clampedPathSolution_eq_of_bounds {b : ℝ → ℝ} (hb : LocallyLipschitz b)
    {y₀ : ℝ} {w : ℝ≥0 → ℝ} (hw : Continuous w) {n₁ n₂ : ℕ} {t : ℝ≥0}
    (h₁ : clampedPathBound n₁ b y₀ w t) (h₂ : clampedPathBound n₂ b y₀ w t)
    {s : ℝ≥0} (hs : s ≤ t) :
    pathwiseAdditiveSDESolution (clampSymm n₁ b) y₀ w s =
      pathwiseAdditiveSDESolution (clampSymm n₂ b) y₀ w s := by
  let m : ℕ := max n₁ n₂
  obtain ⟨K₁, hK₁⟩ := LocallyLipschitz.exists_lipschitzWith_clampSymm hb n₁
  obtain ⟨K₂, hK₂⟩ := LocallyLipschitz.exists_lipschitzWith_clampSymm hb n₂
  have hs₁ := hK₁.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution y₀ hw
  have hs₂ := hK₂.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution y₀ hw
  have hbd₁ := abs_le_of_clampedPathBound hb hw h₁
  have hbd₂ := abs_le_of_clampedPathBound hb hw h₂
  have hbd₁m : ∀ r ≤ t, |pathwiseAdditiveSDESolution (clampSymm n₁ b) y₀ w r| ≤ (m : ℝ) :=
    fun r hr ↦ (hbd₁ r hr).trans (Nat.cast_le.mpr (le_max_left n₁ n₂))
  have hbd₂m : ∀ r ≤ t, |pathwiseAdditiveSDESolution (clampSymm n₂ b) y₀ w r| ≤ (m : ℝ) :=
    fun r hr ↦ (hbd₂ r hr).trans (Nat.cast_le.mpr (le_max_right n₁ n₂))
  refine eq_on_Icc_of_clamped_integral hb y₀ w m hs₁.continuous hs₂.continuous
    (fun r hr ↦ ?_) (fun r hr ↦ ?_) hs
  · rw [intervalIntegral.integral_congr fun u hu ↦ by
      have hu_le : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr
        ((uIcc_of_le r.coe_nonneg ▸ hu).2.trans (NNReal.coe_le_coe.mpr hr))
      exact (clampSymm_eq_self_of_abs_le b (hbd₁m _ hu_le)).trans
        (clampSymm_eq_self_of_abs_le b (hbd₁ _ hu_le)).symm]
    exact hs₁.eq_at r
  · rw [intervalIntegral.integral_congr fun u hu ↦ by
      have hu_le : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr
        ((uIcc_of_le r.coe_nonneg ▸ hu).2.trans (NNReal.coe_le_coe.mpr hr))
      exact (clampSymm_eq_self_of_abs_le b (hbd₂m _ hu_le)).trans
        (clampSymm_eq_self_of_abs_le b (hbd₂ _ hu_le)).symm]
    exact hs₂.eq_at r

/-- If `Y : ℝ≥0 → ℝ` solves `SolvesPathwiseAdditiveSDE b y₀ w Y` for a locally Lipschitz drift `b`
and continuous driver `w`, then `Y` coincides everywhere on `ℝ≥0` with
`ProbabilityTheory.localAdditiveSDESolution b y₀ w`. -/
theorem eq_localAdditiveSDESolution_of_solvesPathwiseAdditiveSDE {b : ℝ → ℝ}
    (hb : LocallyLipschitz b) {y₀ : ℝ} {w Y : ℝ≥0 → ℝ} (hw : Continuous w)
    (hY : SolvesPathwiseAdditiveSDE b y₀ w Y) :
    Y = localAdditiveSDESolution b y₀ w := by
  classical
  ext T
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn
    hY.continuous.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_ge (max M |y₀|)
  have hy₀_le : |y₀| ≤ (n : ℝ) := (le_max_right M |y₀|).trans hn
  have hY_bd : ∀ s ≤ T, |Y s| ≤ (n : ℝ) := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hM s ⟨zero_le, hs⟩).trans ((le_max_left M |y₀|).trans hn)
  obtain ⟨K, hK⟩ := LocallyLipschitz.exists_lipschitzWith_clampSymm hb n
  let Yn : ℝ≥0 → ℝ := pathwiseAdditiveSDESolution (clampSymm n b) y₀ w
  have hYn_sol := hK.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution y₀ hw
  have heq_on : ∀ s ≤ T, Y s = Yn s := fun s hs ↦
    eq_on_Icc_of_clamped_integral hb y₀ w n hY.continuous hYn_sol.continuous (fun r hr ↦ by
      rw [intervalIntegral.integral_congr fun u hu ↦ clampSymm_eq_self_of_abs_le b
        (hY_bd u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
          ((uIcc_of_le r.coe_nonneg ▸ hu).2.trans (NNReal.coe_le_coe.mpr hr))))]
      exact hY.eq_at r) (fun r _ ↦ hYn_sol.eq_at r) hs
  have hbd_n : clampedPathBound n b y₀ w T := ⟨hy₀_le, fun q _ hqt ↦ by
    have hle : (q : ℝ).toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hqt.le
    change |Yn (q : ℝ).toNNReal| ≤ (n : ℝ)
    rw [← heq_on _ hle]; exact hY_bd _ hle⟩
  have hex : ∃ k : ℕ, clampedPathBound k b y₀ w T := ⟨n, hbd_n⟩
  have hloc_eq : localAdditiveSDESolution b y₀ w T =
      pathwiseAdditiveSDESolution (clampSymm (Nat.find hex) b) y₀ w T := by
    simp only [localAdditiveSDESolution, hex, ↓reduceDIte]
  rw [heq_on T le_rfl, hloc_eq]
  exact clampedPathSolution_eq_of_bounds hb hw hbd_n (Nat.find_spec hex) le_rfl

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral_toNNReal (t : ℝ≥0) (g : ℝ≥0 → ℝ) :
    ∫ s in Ioc (0 : ℝ≥0) t, g s ∂nnvolume = ∫ u in (0 : ℝ)..(t : ℝ), g u.toNNReal := by
  let F : ℝ → ℝ := fun u ↦ g u.toNNReal
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
  have hrestr : (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (t : ℝ)) =
      (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    rw [TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hsub]
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc (0 : ℝ≥0) t := by ext x; simp [mem_Ioc]
  change ∫ s in Ioc (0 : ℝ≥0) t, g s ∂nnvolume = ∫ u in Ioc (0 : ℝ) (t : ℝ), F u
  rw [setIntegral_congr_fun measurableSet_Ioc (fun s _ ↦ (by simp [F] : g s = F (s : ℝ))),
    ← hpre, ← he.setIntegral_map F (Ioc (0 : ℝ) (t : ℝ)), ← hrestr]

/-- Strong `(ℱ_t)`-predictability of `ProbabilityTheory.localAdditiveSDESolution` on any raw
filtration `ℱ` when `b` is locally Lipschitz and `W` is strongly adapted with continuous paths. -/
theorem isStronglyPredictable_localAdditiveSDESolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {b : ℝ → ℝ} (hb : LocallyLipschitz b) (y₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW_adap : StronglyAdapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    IsStronglyPredictable ℱ (fun t ω ↦ localAdditiveSDESolution b y₀ (fun s ↦ W s ω) t) := by
  classical
  let Yn : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦
    pathwiseAdditiveSDESolution (clampSymm n b) y₀ (fun s ↦ W s ω) t
  have hYn_adap : ∀ n, StronglyAdapted ℱ (Yn n) := fun n ↦
    let ⟨_, hK⟩ := LocallyLipschitz.exists_lipschitzWith_clampSymm hb n
    hK.stronglyAdapted_pathwiseAdditiveSDESolution y₀ hW_adap hW_cont
  have hYn_pred : ∀ n, IsStronglyPredictable ℱ (Yn n) := fun n ↦
    let ⟨_, hK⟩ := LocallyLipschitz.exists_lipschitzWith_clampSymm hb n
    (hYn_adap n).isStronglyPredictable_of_continuous fun ω ↦
      (hK.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution y₀ (hW_cont ω)).continuous
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let A : ℕ → Set (ℝ≥0 × Ω) := fun n ↦ {p | clampedPathBound n b y₀ (fun s ↦ W s p.2) p.1}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦ by
    have hA_eq : A n = {p : ℝ≥0 × Ω | |y₀| ≤ (n : ℝ)} ∩ ⋂ q : ℚ, ⋂ _ : 0 ≤ q,
        {p : ℝ≥0 × Ω | (q : ℝ) < (p.1 : ℝ) → |Yn n (q : ℝ).toNNReal p.2| ≤ (n : ℝ)} := by
      ext ⟨t, ω⟩; simp [A, clampedPathBound, Yn]
    rw [hA_eq]
    have hconst : MeasurableSet {p : ℝ≥0 × Ω | |y₀| ≤ (n : ℝ)} := by
      by_cases hy : |y₀| ≤ (n : ℝ) <;> simp [hy]
    refine hconst.inter (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun hq ↦ ?_)
    let sq : ℝ≥0 := (q : ℝ).toNNReal
    have hsq_coe : (sq : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq)
    let E : Set Ω := {ω : Ω | |Yn n sq ω| ≤ (n : ℝ)}
    have hE : MeasurableSet[ℱ sq] E :=
      measurableSet_Iic.preimage (continuous_abs.measurable.comp (hYn_adap n sq).measurable)
    have hrect : {p : ℝ≥0 × Ω | (q : ℝ) < (p.1 : ℝ) → |Yn n sq p.2| ≤ (n : ℝ)} =
        (Ioi sq ×ˢ (univ : Set Ω))ᶜ ∪ (Ioi sq ×ˢ E) := by
      ext ⟨t, ω⟩
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_prod, mem_Ioi, mem_univ, and_true, E]
      rw [← hsq_coe, NNReal.coe_lt_coe]; tauto
    rw [hrect]
    exact (measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := sq) MeasurableSet.univ).compl.union
      (measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := sq) hE)
  let B : ℕ → Set (ℝ≥0 × Ω) := fun n ↦ A n \ ⋃ k : Fin n, A k.val
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    (hA_meas n).diff (MeasurableSet.iUnion fun k ↦ hA_meas k.val)
  refine Measurable.stronglyMeasurable fun U hU ↦ ?_
  have hpre :
      Function.uncurry (fun t ω ↦ localAdditiveSDESolution b y₀ (fun s ↦ W s ω) t) ⁻¹' U =
        (⋃ n : ℕ, B n ∩ Function.uncurry (Yn n) ⁻¹' U) ∪
          ((⋃ n : ℕ, A n)ᶜ ∩ (fun _ : ℝ≥0 × Ω ↦ (0 : ℝ)) ⁻¹' U) := by
    ext ⟨t, ω⟩
    simp only [mem_preimage, Function.uncurry_apply_pair, mem_union, mem_iUnion, mem_inter_iff,
      mem_compl_iff]
    by_cases hex : ∃ n : ℕ, clampedPathBound n b y₀ (fun s ↦ W s ω) t
    · have hexA : ∃ n : ℕ, (t, ω) ∈ A n := hex
      have hloc : localAdditiveSDESolution b y₀ (fun s ↦ W s ω) t = Yn (Nat.find hex) t ω := by
        simp only [localAdditiveSDESolution, hex, ↓reduceDIte, Yn]
      rw [hloc]
      have hmemB : (t, ω) ∈ B (Nat.find hex) :=
        ⟨Nat.find_spec hex, by
          simp only [mem_iUnion, not_exists]; exact fun k ↦ Nat.find_min hex k.isLt⟩
      have huniqB : ∀ m : ℕ, (t, ω) ∈ B m → m = Nat.find hex := fun m hm ↦ by
        refine le_antisymm ?_ (Nat.find_min' hex hm.1)
        by_contra! hlt; exact hm.2 (mem_iUnion.mpr ⟨⟨Nat.find hex, hlt⟩, Nat.find_spec hex⟩)
      exact ⟨fun hmemU ↦ Or.inl ⟨Nat.find hex, hmemB, hmemU⟩,
        fun h ↦ h.elim (fun ⟨m, hmB, hmU⟩ ↦ huniqB m hmB ▸ hmU) (fun ⟨hnA, _⟩ ↦ (hnA hexA).elim)⟩
    · have hnotA : ¬ ∃ n : ℕ, (t, ω) ∈ A n := hex
      have hloc : localAdditiveSDESolution b y₀ (fun s ↦ W s ω) t = 0 := by
        simp only [localAdditiveSDESolution, hex, ↓reduceDIte]
      rw [hloc]
      exact ⟨fun h0U ↦ Or.inr ⟨hnotA, h0U⟩,
        fun h ↦ h.elim (fun ⟨m, hmB, _⟩ ↦ (hnotA ⟨m, hmB.1⟩).elim) And.right⟩
  rw [hpre]
  exact (MeasurableSet.iUnion fun n ↦ (hB_meas n).inter ((hYn_pred n).measurable hU)).union
    ((MeasurableSet.iUnion hA_meas).compl.inter (measurable_const hU))

private lemma isItoProcess_of_stronglyPredictable_ae_solvesPathwiseAdditiveSDE
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W Y : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hY_pred : IsStronglyPredictable ℱ Y)
    {b : ℝ → ℝ} (hb_cont : Continuous b) {y₀ : ℝ}
    (hsol : ∀ᵐ ω ∂P, SolvesPathwiseAdditiveSDE b y₀ (fun t ↦ W t ω) (fun t ↦ Y t ω)) :
    IsItoProcess ℱ W P Y (fun t ω ↦ b (Y t ω)) 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hW, hW_cont, hY_pred, hsol.mono fun _ hω ↦ hω.continuous,
    hb_cont.comp_stronglyMeasurable hY_pred,
    hsol.mono fun ω hω T ↦ (hb_cont.comp hω.continuous).integrableOn_Ioc,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hsol, hW.eval_zero_ae_eq_zero, hW.localItoIntegral_one_indist hW_cont]
    with ω hω hW0 h1 t
  rw [hω.apply_zero, setIntegral_Ioc_nnvolume_eq_intervalIntegral_toNNReal t (fun s ↦ b (Y s ω)),
    h1 t]
  simpa [hW0] using hω.eq_at t

/-- When `localAdditiveSDESolution` solves the pathwise SDE `P`-a.s., it is an `IsItoProcess`. -/
theorem isItoProcess_localAdditiveSDESolution_of_ae_solves
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) {b : ℝ → ℝ} (hb : LocallyLipschitz b) {y₀ : ℝ}
    (hsol : ∀ᵐ ω ∂P, SolvesPathwiseAdditiveSDE b y₀ (fun t ↦ W t ω)
      (localAdditiveSDESolution b y₀ (fun s ↦ W s ω))) :
    IsItoProcess ℱ W P (fun t ω ↦ localAdditiveSDESolution b y₀ (fun s ↦ W s ω) t)
      (fun t ω ↦ b (localAdditiveSDESolution b y₀ (fun s ↦ W s ω) t)) 1 :=
  isItoProcess_of_stronglyPredictable_ae_solvesPathwiseAdditiveSDE hW (.of_forall hW_cont)
    (isStronglyPredictable_localAdditiveSDESolution hb y₀ hW.adapted.stronglyAdapted hW_cont)
    hb.continuous hsol

/-- **Lamperti Itô-process transport on `ℝ`** along `ProbabilityTheory.lampertiInv`. -/
theorem isItoProcess_comp_lampertiInv_of_solvesPathwiseAdditiveSDE
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W Y : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hY_pred : IsStronglyPredictable ℱ Y)
    {b σ : ℝ → ℝ} {x₀ x₀' : ℝ} (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x)
    (htop : Tendsto (lampertiTransform σ x₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ x₀) atBot atBot)
    (hb_red : Continuous (lampertiReducedDrift b σ x₀))
    (hsol : ∀ᵐ ω ∂P, SolvesPathwiseAdditiveSDE (lampertiReducedDrift b σ x₀)
      (lampertiTransform σ x₀ x₀') (fun t ↦ W t ω) (fun t ↦ Y t ω)) :
    IsItoProcess ℱ W P (fun t ω ↦ lampertiInv σ x₀ (Y t ω))
      (fun t ω ↦ b (lampertiInv σ x₀ (Y t ω))) (fun t ω ↦ σ (lampertiInv σ x₀ (Y t ω))) := by
  have hcomp := (isItoProcess_of_stronglyPredictable_ae_solvesPathwiseAdditiveSDE
    hW hW_cont hY_pred hb_red hsol).comp_contDiff (contDiff_lampertiInv hσ hσ_pos htop hbot)
  have hμ_eq : (fun t ω ↦ deriv (lampertiInv σ x₀) (Y t ω) * lampertiReducedDrift b σ x₀ (Y t ω) +
        (1 / 2) * deriv (deriv (lampertiInv σ x₀)) (Y t ω) * ((1 : ℝ≥0 → Ω → ℝ) t ω) ^ 2) =
      fun t ω ↦ b (lampertiInv σ x₀ (Y t ω)) := by
    ext t ω; rw [deriv_lampertiInv hσ hσ_pos htop hbot,
      deriv_deriv_lampertiInv hσ hσ_pos htop hbot, lampertiReducedDrift_apply]
    simp only [Pi.one_apply, one_pow, mul_one]
    have hne : σ (lampertiInv σ x₀ (Y t ω)) ≠ 0 := (hσ_pos _).ne'; field_simp [hne]; ring
  have hσ_eq : (fun t ω ↦ deriv (lampertiInv σ x₀) (Y t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω) =
      fun t ω ↦ σ (lampertiInv σ x₀ (Y t ω)) := by
    ext t ω; rw [deriv_lampertiInv hσ hσ_pos htop hbot]; simp only [Pi.one_apply, mul_one]
  rwa [hμ_eq, hσ_eq] at hcomp

end LocallyLipschitzPathwiseSDE

/-! ### 3. Global Pathwise Non-Explosion Under Upper and Half-Line Lower Drift Bounds -/

section NonExplosionCriterion

private lemma exists_clamped_coincidence_of_bddAbove_bddBelow_Iic
    {b : ℝ → ℝ} (hb : LocallyLipschitz b) (h_hi : ∃ C_hi : ℝ, ∀ y : ℝ, b y ≤ C_hi)
    (h_lo : ∀ B : ℝ, ∃ C_lo : ℝ, ∀ y : ℝ, y ≤ B → C_lo ≤ b y)
    (y₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (T : ℝ≥0) :
    ∃ m : ℕ, (∀ s ≤ T, |pathwiseAdditiveSDESolution (clampSymm m b) y₀ w s| ≤ (m : ℝ)) ∧
      (∀ s ≤ T, localAdditiveSDESolution b y₀ w s =
        pathwiseAdditiveSDESolution (clampSymm m b) y₀ w s) := by
  classical
  obtain ⟨C_hi, hC_hi⟩ := h_hi
  let K_hi : ℝ := max C_hi 0
  obtain ⟨W₀, hW₀⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn
    (hw.sub continuous_const).continuousOn
  let W_max : ℝ := max W₀ 0
  have hW_bd : ∀ s ≤ T, |w s - w 0| ≤ W_max := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hW₀ s ⟨zero_le, hs⟩).trans (le_max_left W₀ 0)
  let B_T : ℝ := y₀ + K_hi * (T : ℝ) + W_max
  have hYm_le_BT : ∀ (m : ℕ) {s : ℝ≥0}, s ≤ T →
      pathwiseAdditiveSDESolution (clampSymm m b) y₀ w s ≤ B_T := fun m {s} hs ↦ by
    obtain ⟨K, hK⟩ := LocallyLipschitz.exists_lipschitzWith_clampSymm hb m
    have hsol := hK.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution y₀ hw
    have hint_le : ∫ u in (0 : ℝ)..(s : ℝ),
        clampSymm m b (pathwiseAdditiveSDESolution (clampSymm m b) y₀ w u.toNNReal) ≤
          K_hi * (T : ℝ) :=
      (intervalIntegral.integral_mono_on s.coe_nonneg
        ((hK.continuous.comp (hsol.continuous.comp continuous_real_toNNReal)).intervalIntegrable
          0 (s : ℝ)) intervalIntegrable_const fun _ _ ↦ (hC_hi _).trans (le_max_left C_hi 0)).trans
        (by simp; nlinarith [le_max_right C_hi 0, NNReal.coe_le_coe.mpr hs])
    linarith [hsol.eq_at s, (le_abs_self (w s - w 0)).trans (hW_bd s hs)]
  obtain ⟨C_lo, hC_lo⟩ := h_lo B_T
  let K_lo : ℝ := min C_lo 0
  let A_T : ℝ := y₀ + K_lo * (T : ℝ) - W_max
  obtain ⟨m, hm⟩ := exists_nat_ge (max |y₀| (max |A_T| |B_T|))
  have hy₀_le : |y₀| ≤ (m : ℝ) := (le_max_left _ _).trans hm
  have hAT_le : |A_T| ≤ (m : ℝ) := ((le_max_left |A_T| |B_T|).trans (le_max_right |y₀| _)).trans hm
  have hBT_le : |B_T| ≤ (m : ℝ) := ((le_max_right |A_T| |B_T|).trans (le_max_right |y₀| _)).trans hm
  let Ym := pathwiseAdditiveSDESolution (clampSymm m b) y₀ w
  obtain ⟨Km, hKm⟩ := LocallyLipschitz.exists_lipschitzWith_clampSymm hb m
  have hYm_sol := hKm.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution y₀ hw
  have hYm_ge_AT : ∀ s ≤ T, A_T ≤ Ym s := fun s hs ↦ by
    have hint_ge : K_lo * (T : ℝ) ≤ ∫ u in (0 : ℝ)..(s : ℝ), clampSymm m b (Ym u.toNNReal) :=
      (show K_lo * (T : ℝ) ≤ ∫ _ in (0 : ℝ)..(s : ℝ), K_lo by
        simp; nlinarith [min_le_right C_lo 0, NNReal.coe_le_coe.mpr hs]).trans
        (intervalIntegral.integral_mono_on s.coe_nonneg intervalIntegrable_const
          ((hKm.continuous.comp (hYm_sol.continuous.comp
            continuous_real_toNNReal)).intervalIntegrable 0 (s : ℝ)) fun u hu ↦
          (min_le_left C_lo 0).trans <| hC_lo _ <| max_le
            (by linarith [(neg_le_abs B_T).trans hBT_le]) ((min_le_right _ _).trans (hYm_le_BT m
              (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans (NNReal.coe_le_coe.mpr hs))))))
    linarith [hYm_sol.eq_at s, neg_le_of_abs_le (hW_bd s hs)]
  have hYm_abs : ∀ s ≤ T, |Ym s| ≤ (m : ℝ) := fun s hs ↦
    abs_le.mpr ⟨by linarith [(neg_le_abs A_T).trans hAT_le, hYm_ge_AT s hs],
      (hYm_le_BT m hs).trans ((le_abs_self B_T).trans hBT_le)⟩
  refine ⟨m, hYm_abs, fun s hs ↦ ?_⟩
  have hbd_s : clampedPathBound m b y₀ w s := ⟨hy₀_le, fun q _ hqs ↦
    hYm_abs _ (Real.toNNReal_le_iff_le_coe.mpr (hqs.le.trans (NNReal.coe_le_coe.mpr hs)))⟩
  have hex_s : ∃ k : ℕ, clampedPathBound k b y₀ w s := ⟨m, hbd_s⟩
  have hloc_s : localAdditiveSDESolution b y₀ w s =
      pathwiseAdditiveSDESolution (clampSymm (Nat.find hex_s) b) y₀ w s := by
    simp only [localAdditiveSDESolution, hex_s, ↓reduceDIte]
  rw [hloc_s]; exact clampedPathSolution_eq_of_bounds hb hw (Nat.find_spec hex_s) hbd_s le_rfl

/-- **Global pathwise non-explosion under upper and downward half-line lower drift bounds**:
if `b : ℝ → ℝ` is locally Lipschitz, globally bounded above, and bounded below on every `(-∞, B]`,
then `localAdditiveSDESolution b y₀ w` globally solves `SolvesPathwiseAdditiveSDE b y₀ w`. -/
theorem solvesPathwiseAdditiveSDE_localAdditiveSDESolution_of_bddAbove_bddBelow_Iic
    {b : ℝ → ℝ} (hb : LocallyLipschitz b) (h_hi : ∃ C_hi : ℝ, ∀ y : ℝ, b y ≤ C_hi)
    (h_lo : ∀ B : ℝ, ∃ C_lo : ℝ, ∀ y : ℝ, y ≤ B → C_lo ≤ b y)
    (y₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    SolvesPathwiseAdditiveSDE b y₀ w (localAdditiveSDESolution b y₀ w) := by
  refine solvesPathwiseAdditiveSDE_iff.mpr ⟨continuous_iff_continuousAt.mpr fun t ↦ ?_, fun T ↦ ?_⟩
  · obtain ⟨m, _, heq⟩ :=
      exists_clamped_coincidence_of_bddAbove_bddBelow_Iic hb h_hi h_lo y₀ hw (t + 1)
    obtain ⟨_, hK⟩ := LocallyLipschitz.exists_lipschitzWith_clampSymm hb m
    refine (hK.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution y₀ hw).continuous
      |>.continuousAt.congr ?_
    filter_upwards [isOpen_Iio.mem_nhds (lt_add_one t)] with s hs; exact (heq s hs.le).symm
  · obtain ⟨m, habs, heq⟩ :=
      exists_clamped_coincidence_of_bddAbove_bddBelow_Iic hb h_hi h_lo y₀ hw T
    obtain ⟨_, hK⟩ := LocallyLipschitz.exists_lipschitzWith_clampSymm hb m
    rw [heq T le_rfl, (hK.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution y₀ hw).eq_at T,
      intervalIntegral.integral_congr fun s hs ↦ by
        have hs_le : s.toNNReal ≤ T :=
          Real.toNNReal_le_iff_le_coe.mpr (uIcc_of_le T.coe_nonneg ▸ hs).2
        exact (clampSymm_eq_self_of_abs_le b (habs _ hs_le)).trans (congrArg b (heq _ hs_le).symm)]

/-- Global pathwise existence and uniqueness for `ProbabilityTheory.SolvesPathwiseAdditiveSDE`
under a locally Lipschitz drift bounded above globally and bounded below on every `(-∞, B]`. -/
theorem existsUnique_solvesPathwiseAdditiveSDE_of_bddAbove_bddBelow_Iic
    {b : ℝ → ℝ} (hb : LocallyLipschitz b) (h_hi : ∃ C_hi : ℝ, ∀ y : ℝ, b y ≤ C_hi)
    (h_lo : ∀ B : ℝ, ∃ C_lo : ℝ, ∀ y : ℝ, y ≤ B → C_lo ≤ b y)
    (y₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    ∃! Y : ℝ≥0 → ℝ, SolvesPathwiseAdditiveSDE b y₀ w Y :=
  ⟨localAdditiveSDESolution b y₀ w,
    solvesPathwiseAdditiveSDE_localAdditiveSDESolution_of_bddAbove_bddBelow_Iic hb h_hi h_lo y₀ hw,
    fun _ hY ↦ eq_localAdditiveSDESolution_of_solvesPathwiseAdditiveSDE hb hw hY⟩

end NonExplosionCriterion

/-! ### 4. Bounded-Interval $C^2$ Lamperti Diffeomorphism and Itô-Process Lift -/

section BoundedIntervalLamperti

/-- Strict derivative `(σ x)⁻¹` of `ProbabilityTheory.lampertiTransform σ x₀` at `x ∈ Ioo l r`. -/
theorem hasStrictDerivAt_lampertiTransform_of_mem_Ioo {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r)
    {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x)
    {x : ℝ} (hx : x ∈ Ioo l r) : HasStrictDerivAt (lampertiTransform σ x₀) ((σ x)⁻¹) x := by
  have hinv : ContinuousOn (fun u ↦ (σ u)⁻¹) (Ioo l r) :=
    hσ_cont.inv₀ fun u hu ↦ (hσ_pos u hu).ne'
  have hint : IntervalIntegrable (fun u ↦ (σ u)⁻¹) volume x₀ x :=
    (hinv.mono (Icc_subset_Ioo (lt_min hx₀.1 hx.1) (max_lt hx₀.2 hx.2))).intervalIntegrable
  have hca : ContinuousAt (fun u ↦ (σ u)⁻¹) x := hinv.continuousAt (isOpen_Ioo.mem_nhds hx)
  exact intervalIntegral.integral_hasStrictDerivAt_right hint
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun _ hu ↦ hinv.continuousAt (isOpen_Ioo.mem_nhds hu)) x hx) hca

/-- Continuity of `ProbabilityTheory.lampertiTransform σ x₀` on `Ioo l r`. -/
theorem continuousOn_lampertiTransform_Ioo {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r) {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x) :
    ContinuousOn (lampertiTransform σ x₀) (Ioo l r) :=
  fun _ hx ↦ (hasStrictDerivAt_lampertiTransform_of_mem_Ioo hx₀ hσ_cont hσ_pos hx).hasDerivAt
    |>.continuousAt.continuousWithinAt

/-- Strict monotonicity of `ProbabilityTheory.lampertiTransform σ x₀` on `Ioo l r`. -/
theorem strictMonoOn_lampertiTransform_Ioo {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r) {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x) :
    StrictMonoOn (lampertiTransform σ x₀) (Ioo l r) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo l r)
    (continuousOn_lampertiTransform_Ioo hx₀ hσ_cont hσ_pos) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [(hasStrictDerivAt_lampertiTransform_of_mem_Ioo hx₀ hσ_cont hσ_pos hx).hasDerivAt.deriv]
  exact inv_pos.mpr (hσ_pos x hx)

private lemma surjective_lampertiTransform_Ioo {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r) {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x)
    (hbot : Tendsto (lampertiTransform σ x₀) (𝓝[>] l) atBot)
    (htop : Tendsto (lampertiTransform σ x₀) (𝓝[<] r) atTop) :
    Function.Surjective (fun x : Ioo l r ↦ lampertiTransform σ x₀ x.val) := fun y ↦ by
  have hlr : l < r := hx₀.1.trans hx₀.2
  have : (𝓝[>] l).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have : (𝓝[<] r).NeBot := nhdsWithin_Iio_neBot le_rfl
  obtain ⟨a, ha_mem, ha_le⟩ := (Filter.Eventually.and
    (inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hlr)) (hbot.eventually_le_atBot y)).exists
  obtain ⟨c, hc_mem, hc_ge⟩ := (Filter.Eventually.and
    (inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hlr)) self_mem_nhdsWithin)
    (htop.eventually_ge_atTop y)).exists
  obtain ⟨x, hx_mem, hx_eq⟩ := isPreconnected_Ioo.intermediate_value ha_mem hc_mem
    (continuousOn_lampertiTransform_Ioo hx₀ hσ_cont hσ_pos) ⟨ha_le, hc_ge⟩
  exact ⟨⟨x, hx_mem⟩, hx_eq⟩

/-- Bounded-interval Lamperti order isomorphism `Ioo l r ≃o ℝ` induced by `lampertiTransform`. -/
noncomputable def boundedIntervalLampertiOrderIso {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r) {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x)
    (hbot : Tendsto (lampertiTransform σ x₀) (𝓝[>] l) atBot)
    (htop : Tendsto (lampertiTransform σ x₀) (𝓝[<] r) atTop) : Ioo l r ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun x : Ioo l r ↦ lampertiTransform σ x₀ x.val)
    (fun u v huv ↦ strictMonoOn_lampertiTransform_Ioo hx₀ hσ_cont hσ_pos u.property v.property huv)
    (surjective_lampertiTransform_Ioo hx₀ hσ_cont hσ_pos hbot htop)

/-- Pointwise evaluation of `ProbabilityTheory.boundedIntervalLampertiOrderIso`. -/
@[simp, grind =]
lemma boundedIntervalLampertiOrderIso_apply {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r) {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x)
    (hbot : Tendsto (lampertiTransform σ x₀) (𝓝[>] l) atBot)
    (htop : Tendsto (lampertiTransform σ x₀) (𝓝[<] r) atTop) (x : Ioo l r) :
    boundedIntervalLampertiOrderIso hx₀ hσ_cont hσ_pos hbot htop x =
      lampertiTransform σ x₀ x.val := by rfl

/-- Functional inverse $\Psi : \mathbb{R} \to \mathbb{R}$ of `ProbabilityTheory.lampertiTransform`
restricted to $(l, r)$, mapping into $(l, r)$ whenever $x_0 \in (l, r)$ and agreeing with the
inverse of `ProbabilityTheory.boundedIntervalLampertiOrderIso` when $\Lambda$ is surjective. -/
noncomputable def boundedIntervalLampertiInv (l r : ℝ) (σ : ℝ → ℝ) (x₀ y : ℝ) : ℝ := by
  classical
  exact if h : ∃ x ∈ Ioo l r, lampertiTransform σ x₀ x = y then h.choose else x₀

/-- Definitional unfolding of `ProbabilityTheory.boundedIntervalLampertiInv`. -/
lemma boundedIntervalLampertiInv_def (l r : ℝ) (σ : ℝ → ℝ) (x₀ y : ℝ) :
    boundedIntervalLampertiInv l r σ x₀ y =
      @dite ℝ (∃ x ∈ Ioo l r, lampertiTransform σ x₀ x = y) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ x₀) := by rfl

/-- Whenever `x₀ ∈ Ioo l r`, `boundedIntervalLampertiInv l r σ x₀ y ∈ Ioo l r` for all `y : ℝ`. -/
theorem boundedIntervalLampertiInv_mem_Ioo {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r) (σ : ℝ → ℝ) (y : ℝ) :
    boundedIntervalLampertiInv l r σ x₀ y ∈ Ioo l r := by
  classical
  rw [boundedIntervalLampertiInv_def]; split_ifs with h
  · exact h.choose_spec.1
  · exact hx₀

/-- At `y = 0`, `ProbabilityTheory.boundedIntervalLampertiInv l r σ x₀ 0 = x₀`. -/
theorem boundedIntervalLampertiInv_zero {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r) {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x) :
    boundedIntervalLampertiInv l r σ x₀ 0 = x₀ := by
  classical
  have hex : ∃ x ∈ Ioo l r, lampertiTransform σ x₀ x = 0 := ⟨x₀, hx₀, lampertiTransform_self σ x₀⟩
  simp only [boundedIntervalLampertiInv_def, hex, ↓reduceDIte]
  exact (strictMonoOn_lampertiTransform_Ioo hx₀ hσ_cont hσ_pos).injOn hex.choose_spec.1 hx₀
    (hex.choose_spec.2.trans (lampertiTransform_self σ x₀).symm)

/-- Left-inverse identity `boundedIntervalLampertiInv l r σ x₀ (lampertiTransform σ x₀ x) = x`. -/
theorem boundedIntervalLampertiInv_lampertiTransform {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r) {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x)
    {x : ℝ} (hx : x ∈ Ioo l r) :
    boundedIntervalLampertiInv l r σ x₀ (lampertiTransform σ x₀ x) = x := by
  classical
  have hex : ∃ z ∈ Ioo l r, lampertiTransform σ x₀ z = lampertiTransform σ x₀ x := ⟨x, hx, rfl⟩
  simp only [boundedIntervalLampertiInv_def, hex, ↓reduceDIte]
  exact (strictMonoOn_lampertiTransform_Ioo hx₀ hσ_cont hσ_pos).injOn
    hex.choose_spec.1 hx hex.choose_spec.2

/-- Agreement of `boundedIntervalLampertiInv` with `(boundedIntervalLampertiOrderIso ...).symm`. -/
theorem boundedIntervalLampertiInv_eq_orderIso_symm {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r) {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x)
    (hbot : Tendsto (lampertiTransform σ x₀) (𝓝[>] l) atBot)
    (htop : Tendsto (lampertiTransform σ x₀) (𝓝[<] r) atTop) (y : ℝ) :
    boundedIntervalLampertiInv l r σ x₀ y =
      ((boundedIntervalLampertiOrderIso hx₀ hσ_cont hσ_pos hbot htop).symm y).val := by
  let Λ_iso := boundedIntervalLampertiOrderIso hx₀ hσ_cont hσ_pos hbot htop
  have happly : lampertiTransform σ x₀ (Λ_iso.symm y).val = y := Λ_iso.apply_symm_apply y
  conv_lhs => rw [← happly]
  exact boundedIntervalLampertiInv_lampertiTransform hx₀ hσ_cont hσ_pos (Λ_iso.symm y).property

/-- Right-inverse identity `lampertiTransform σ x₀ (boundedIntervalLampertiInv l r σ x₀ y) = y`. -/
theorem lampertiTransform_boundedIntervalLampertiInv {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r) {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x)
    (hbot : Tendsto (lampertiTransform σ x₀) (𝓝[>] l) atBot)
    (htop : Tendsto (lampertiTransform σ x₀) (𝓝[<] r) atTop) (y : ℝ) :
    lampertiTransform σ x₀ (boundedIntervalLampertiInv l r σ x₀ y) = y := by
  rw [boundedIntervalLampertiInv_eq_orderIso_symm hx₀ hσ_cont hσ_pos hbot htop y]
  exact (boundedIntervalLampertiOrderIso hx₀ hσ_cont hσ_pos hbot htop).apply_symm_apply y

/-- Continuity of `ProbabilityTheory.boundedIntervalLampertiInv l r σ x₀` on `ℝ`. -/
theorem continuous_boundedIntervalLampertiInv {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r) {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x)
    (hbot : Tendsto (lampertiTransform σ x₀) (𝓝[>] l) atBot)
    (htop : Tendsto (lampertiTransform σ x₀) (𝓝[<] r) atTop) :
    Continuous (boundedIntervalLampertiInv l r σ x₀) := by
  rw [funext (boundedIntervalLampertiInv_eq_orderIso_symm hx₀ hσ_cont hσ_pos hbot htop)]
  exact continuous_subtypeVal.comp
    (boundedIntervalLampertiOrderIso hx₀ hσ_cont hσ_pos hbot htop).symm.continuous

private lemma hasDerivAt_boundedIntervalLampertiInv {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r) {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x)
    (hbot : Tendsto (lampertiTransform σ x₀) (𝓝[>] l) atBot)
    (htop : Tendsto (lampertiTransform σ x₀) (𝓝[<] r) atTop) (y : ℝ) :
    HasDerivAt (boundedIntervalLampertiInv l r σ x₀)
      (σ (boundedIntervalLampertiInv l r σ x₀ y)) y := by
  let Ψ := boundedIntervalLampertiInv l r σ x₀
  have hΨ_mem := boundedIntervalLampertiInv_mem_Ioo hx₀ σ y
  have hd := (hasStrictDerivAt_lampertiTransform_of_mem_Ioo hx₀ hσ_cont hσ_pos hΨ_mem).hasDerivAt
  have hcont := continuous_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos hbot htop
  simpa [Ψ] using hd.of_local_left_inverse hcont.continuousAt
    (inv_ne_zero (hσ_pos (Ψ y) hΨ_mem).ne')
    (Eventually.of_forall
      (lampertiTransform_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos hbot htop))

/-- First derivative formula `deriv (boundedIntervalLampertiInv l r σ x₀) y = σ (Ψ y)`. -/
theorem deriv_boundedIntervalLampertiInv {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r) {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x)
    (hbot : Tendsto (lampertiTransform σ x₀) (𝓝[>] l) atBot)
    (htop : Tendsto (lampertiTransform σ x₀) (𝓝[<] r) atTop) (y : ℝ) :
    deriv (boundedIntervalLampertiInv l r σ x₀) y = σ (boundedIntervalLampertiInv l r σ x₀ y) :=
  (hasDerivAt_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos hbot htop y).deriv

/-- Global $C^2(\mathbb{R})$ smoothness of `boundedIntervalLampertiInv` for $C^1$ positive `σ`. -/
theorem contDiff_boundedIntervalLampertiInv {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r) {σ : ℝ → ℝ}
    (hσ_reg : ContDiffOn ℝ 1 σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x)
    (hbot : Tendsto (lampertiTransform σ x₀) (𝓝[>] l) atBot)
    (htop : Tendsto (lampertiTransform σ x₀) (𝓝[<] r) atTop) :
    ContDiff ℝ 2 (boundedIntervalLampertiInv l r σ x₀) := by
  have hσ_cont : ContinuousOn σ (Ioo l r) := hσ_reg.continuousOn
  have hd_eq : deriv (boundedIntervalLampertiInv l r σ x₀) =
      σ ∘ boundedIntervalLampertiInv l r σ x₀ :=
    funext (deriv_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos hbot htop)
  have hΨ_c1 : ContDiff ℝ 1 (boundedIntervalLampertiInv l r σ x₀) :=
    contDiff_one_iff_deriv.mpr ⟨fun y ↦
      (hasDerivAt_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos hbot htop y).differentiableAt,
      hd_eq ▸ hσ_cont.comp_continuous (continuous_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos
        hbot htop) (boundedIntervalLampertiInv_mem_Ioo hx₀ σ)⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun y ↦
    (hasDerivAt_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos hbot htop y).differentiableAt,
    by simp, ?_⟩
  rw [hd_eq, contDiff_iff_contDiffAt]
  exact fun y ↦ (hσ_reg.contDiffAt
    (isOpen_Ioo.mem_nhds (boundedIntervalLampertiInv_mem_Ioo hx₀ σ y))).comp y hΨ_c1.contDiffAt

/-- Second derivative formula `deriv (deriv Ψ) y = σ (Ψ y) * deriv σ (Ψ y)` for
`Ψ = ProbabilityTheory.boundedIntervalLampertiInv l r σ x₀`. -/
theorem deriv_deriv_boundedIntervalLampertiInv {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r) {σ : ℝ → ℝ}
    (hσ_reg : ContDiffOn ℝ 1 σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x)
    (hbot : Tendsto (lampertiTransform σ x₀) (𝓝[>] l) atBot)
    (htop : Tendsto (lampertiTransform σ x₀) (𝓝[<] r) atTop) (y : ℝ) :
    deriv (deriv (boundedIntervalLampertiInv l r σ x₀)) y =
      σ (boundedIntervalLampertiInv l r σ x₀ y) *
        deriv σ (boundedIntervalLampertiInv l r σ x₀ y) := by
  let Ψ := boundedIntervalLampertiInv l r σ x₀
  have hσ_cont : ContinuousOn σ (Ioo l r) := hσ_reg.continuousOn
  have hd1 : deriv Ψ = σ ∘ Ψ :=
    funext (deriv_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos hbot htop)
  have hσ_diff : DifferentiableAt ℝ σ (Ψ y) :=
    (hσ_reg.contDiffAt (isOpen_Ioo.mem_nhds (boundedIntervalLampertiInv_mem_Ioo hx₀ σ y)))
      |>.differentiableAt one_ne_zero
  rw [hd1, (hσ_diff.hasDerivAt.comp y
    (hasDerivAt_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos hbot htop y)).deriv, mul_comm]

/-- **Bounded-interval Lamperti Itô-process lift under almost-sure pathwise solvability**. -/
theorem isItoProcess_boundedIntervalLampertiInv_of_ae_solves
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) {l r x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r)
    {b σ b_tilde : ℝ → ℝ} (hσ_reg : ContDiffOn ℝ 1 σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x)
    (hbot : Tendsto (lampertiTransform σ x₀) (𝓝[>] l) atBot)
    (htop : Tendsto (lampertiTransform σ x₀) (𝓝[<] r) atTop)
    (hb_tilde_lip : LocallyLipschitz b_tilde)
    (hb_tilde_eq : ∀ x ∈ Ioo l r,
      b_tilde (lampertiTransform σ x₀ x) = b x / σ x - (1 / 2 : ℝ) * deriv σ x)
    (hsol : ∀ᵐ ω ∂P, SolvesPathwiseAdditiveSDE b_tilde y₀ (fun t ↦ W t ω)
      (localAdditiveSDESolution b_tilde y₀ (fun s ↦ W s ω))) :
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦
      boundedIntervalLampertiInv l r σ x₀ (localAdditiveSDESolution b_tilde y₀ (fun s ↦ W s ω) t)
    IsItoProcess ℱ W P X (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ (X t ω)) := by
  intro X
  let Ψ := boundedIntervalLampertiInv l r σ x₀
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ localAdditiveSDESolution b_tilde y₀ (fun s ↦ W s ω) t
  have hσ_cont : ContinuousOn σ (Ioo l r) := hσ_reg.continuousOn
  have hcomp := (isItoProcess_localAdditiveSDESolution_of_ae_solves hW hW_cont hb_tilde_lip
    hsol).comp_contDiff (contDiff_boundedIntervalLampertiInv hx₀ hσ_reg hσ_pos hbot htop)
  have hμ : (fun t ω ↦ deriv Ψ (Y t ω) * b_tilde (Y t ω) +
        (1 / 2) * deriv (deriv Ψ) (Y t ω) * ((1 : ℝ≥0 → Ω → ℝ) t ω) ^ 2) =
      fun t ω ↦ b (X t ω) := by
    ext t ω; simp only [Pi.one_apply, one_pow, mul_one, X]
    have hmem := boundedIntervalLampertiInv_mem_Ioo hx₀ σ (Y t ω)
    have hbt := hb_tilde_eq (Ψ (Y t ω)) hmem
    rw [lampertiTransform_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos hbot htop (Y t ω)] at hbt
    dsimp only [Ψ, Y] at hbt ⊢
    rw [deriv_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos hbot htop,
      deriv_deriv_boundedIntervalLampertiInv hx₀ hσ_reg hσ_pos hbot htop, hbt]
    have hne : σ (boundedIntervalLampertiInv l r σ x₀
        (localAdditiveSDESolution b_tilde y₀ (fun s ↦ W s ω) t)) ≠ 0 := (hσ_pos _ hmem).ne'
    field_simp [hne]; ring
  have hσ_eq : (fun t ω ↦ deriv Ψ (Y t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω) = fun t ω ↦ σ (X t ω) := by
    ext t ω; dsimp only [Ψ, X, Y]
    rw [deriv_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos hbot htop]
    simp only [Pi.one_apply, mul_one]
  rwa [hμ, hσ_eq] at hcomp

/-- **Bounded-interval Itô-process existence on any filtered pre-Brownian space** under upper and
downward half-line lower drift bounds on `b_tilde`. -/
theorem exists_boundedInterval_itoProcess_of_bddAbove_bddBelow_Iic
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r)
    {b σ b_tilde : ℝ → ℝ} (hσ_reg : ContDiffOn ℝ 1 σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x)
    (hbot : Tendsto (lampertiTransform σ x₀) (𝓝[>] l) atBot)
    (htop : Tendsto (lampertiTransform σ x₀) (𝓝[<] r) atTop)
    (hb_tilde_lip : LocallyLipschitz b_tilde) (h_hi : ∃ C_hi : ℝ, ∀ y : ℝ, b_tilde y ≤ C_hi)
    (h_lo : ∀ B : ℝ, ∃ C_lo : ℝ, ∀ y : ℝ, y ≤ B → C_lo ≤ b_tilde y)
    (hb_tilde_eq : ∀ x ∈ Ioo l r,
      b_tilde (lampertiTransform σ x₀ x) = b x / σ x - (1 / 2 : ℝ) * deriv σ x) :
    ∃ X : ℝ≥0 → Ω → ℝ, (∀ t ω, X t ω ∈ Ioo l r) ∧ (∀ ω, X 0 ω = x₀) ∧
      (∀ ω, SolvesPathwiseAdditiveSDE b_tilde 0 (fun s ↦ W s ω)
        (fun t ↦ lampertiTransform σ x₀ (X t ω))) ∧
      IsItoProcess ℱ W P X (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ (X t ω)) := by
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ localAdditiveSDESolution b_tilde 0 (fun s ↦ W s ω) t
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ boundedIntervalLampertiInv l r σ x₀ (Y t ω)
  have hσ_cont : ContinuousOn σ (Ioo l r) := hσ_reg.continuousOn
  have hY_sol : ∀ ω, SolvesPathwiseAdditiveSDE b_tilde 0 (fun s ↦ W s ω) (fun t ↦ Y t ω) :=
    fun ω ↦ solvesPathwiseAdditiveSDE_localAdditiveSDESolution_of_bddAbove_bddBelow_Iic
      hb_tilde_lip h_hi h_lo 0 (hW_cont ω)
  exact ⟨X, fun t ω ↦ boundedIntervalLampertiInv_mem_Ioo hx₀ σ (Y t ω),
    fun ω ↦ by simp [X, Y, boundedIntervalLampertiInv_zero hx₀ hσ_cont hσ_pos],
    fun ω ↦ (hY_sol ω).congr (fun _ ↦ rfl) (fun _ ↦ rfl) fun t ↦
      (lampertiTransform_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos hbot htop (Y t ω)).symm,
    isItoProcess_boundedIntervalLampertiInv_of_ae_solves hW hW_cont hx₀ hσ_reg hσ_pos
      hbot htop hb_tilde_lip hb_tilde_eq (.of_forall hY_sol)⟩

end BoundedIntervalLamperti

/-! ### 5. Domain-Authentic Witnesses Under Standard Lean Axioms -/

section Witnesses

/-- **Linear-drift `localAdditiveSDESolution` coincidence and Wiener-space Itô-process witness**. -/
theorem exists_nontrivial_localAdditiveSDESolution_isItoProcess (y₀ : ℝ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
      let _ : MeasurableSpace Ω := mΩ
      ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℝ≥0 mΩ)
        (W : ℝ≥0 → Ω → ℝ), Nontrivial Ω ∧
        (∀ ω, localAdditiveSDESolution (fun y ↦ -y) y₀ (fun s ↦ W s ω) =
          pathwiseAdditiveSDESolution (fun y ↦ -y) y₀ (fun s ↦ W s ω)) ∧
        IsItoProcess ℱ W P
          (fun t ω ↦ localAdditiveSDESolution (fun y ↦ -y) y₀ (fun s ↦ W s ω) t)
          (fun t ω ↦ -localAdditiveSDESolution (fun y ↦ -y) y₀ (fun s ↦ W s ω) t) 1 := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hlip : LipschitzWith 1 (fun y : ℝ ↦ -y) := LipschitzWith.id.neg
  have hcoincide : ∀ ω, localAdditiveSDESolution (fun y ↦ -y) y₀ (fun s ↦ gluedWienerProcess s ω) =
      pathwiseAdditiveSDESolution (fun y ↦ -y) y₀ (fun s ↦ gluedWienerProcess s ω) := fun ω ↦
    (eq_localAdditiveSDESolution_of_solvesPathwiseAdditiveSDE hlip.locallyLipschitz
      (continuous_gluedWienerProcess ω) (hlip.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution
        y₀ (continuous_gluedWienerProcess ω))).symm
  have hsol : ∀ᵐ ω ∂stdWienerInfinitePi,
      SolvesPathwiseAdditiveSDE (fun y ↦ -y) y₀ (fun t ↦ gluedWienerProcess t ω)
        (localAdditiveSDESolution (fun y ↦ -y) y₀ (fun s ↦ gluedWienerProcess s ω)) :=
    Eventually.of_forall fun ω ↦ hcoincide ω ▸
      hlip.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution y₀
        (continuous_gluedWienerProcess ω)
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    Filtration.natural gluedWienerProcess hm, gluedWienerProcess,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    hcoincide, isItoProcess_localAdditiveSDESolution_of_ae_solves hW continuous_gluedWienerProcess
      hlip.locallyLipschitz hsol⟩

/-- **Riccati quadratic blowup sharpness** for $b(y) = y^2$. -/
theorem not_solvesPathwiseAdditiveSDE_localAdditiveSDESolution_sq :
    LocallyLipschitz (fun y : ℝ ↦ y ^ 2) ∧
    ¬ SolvesPathwiseAdditiveSDE (fun y ↦ y ^ 2) 1 0
      (localAdditiveSDESolution (fun y ↦ y ^ 2) 1 0) :=
  ⟨((contDiff_id (𝕜 := ℝ)).pow 2).locallyLipschitz,
    fun h ↦ not_exists_solvesPathwiseAdditiveSDE_sq ⟨_, h⟩⟩

end Witnesses

end ProbabilityTheory

end
