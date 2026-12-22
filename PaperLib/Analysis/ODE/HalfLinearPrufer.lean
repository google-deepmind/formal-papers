module

public import PaperLib.Analysis.SpecialFunctions.GeneralizedSine
public import Mathlib.Analysis.ODE.Gronwall

import PaperLib.Analysis.ODE.GlobalRay
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.ODE.Gronwall

/-!
# Half-Linear Second-Order ODEs and the $p$-Prüfer Transformation

General theory of second-order half-linear Sturm–Liouville ODEs
`d/dt Φ_p(w'(t)) - T(t) Φ_p(w'(t)) + λ Φ_p(w(t)) = 0` (`p > 1`, `λ > 0`, `Φ_p(s) = |s|^{p-2} s`)
and their $p$-Prüfer phase-amplitude reduction on `Real.sinP`, `Real.cosP`, `Real.piP`, and
`TauCeti.Manifold.signedPower`:

1. Half-linear and $p$-Prüfer predicates, divergence-form equivalence (`T = -μ'/μ`), and
   closed-form integral amplitude `ODE.pPruferAmp`.
2. Bidirectional $p$-Prüfer correspondence (`ODE.prufer_to_halfLinear`, `ODE.halfLinear_to_prufer`),
   energy derivative identity, nonvanishing dichotomy, and Cauchy uniqueness.
3. Global $p$-Prüfer well-posedness on `Ioo`, `Ioi`, `univ`, Grönwall stability, and local uniform
   continuous parameter dependence.
4. Forward nonstrict and strict $p$-Prüfer phase comparison theorems (via
   `PaperLib.Analysis.ODE.NonlinearComparison`) plus positive and negative witnesses.

## Main declarations

- `ODE.IsHalfLinearSolOn`, `ODE.IsHalfLinearSol`, `ODE.isHalfLinearSol_iff_on`,
  `ODE.isHalfLinearSol_iff_divergence`, `ODE.IsHalfLinearSol.contDiffOn_one`.
- `ODE.pruferRhs`, `ODE.abs_pruferRhs_sub_le`, `ODE.lipschitzWith_pruferRhs`,
  `ODE.IsPPruferPhaseSolOn`, `ODE.IsPPruferPhaseSol`, `ODE.IsPPruferAmpSolOn`,
  `ODE.IsPPruferAmpSol`, `ODE.pPruferAmp`, `ODE.isPPruferAmpSol_pPruferAmp`,
  `ODE.eqOn_pPruferAmp_of_isPPruferAmpSolOn`.
- `ODE.prufer_to_halfLinear_within`, `ODE.prufer_to_halfLinearOn`, `ODE.prufer_to_halfLinear`,
  `ODE.hasDerivAt_halfLinearEnergy`, `ODE.eq_zero_of_isHalfLinearSol`,
  `ODE.halfLinear_to_prufer`, `ODE.eqOn_of_isHalfLinearSol`.
- `ODE.eqOn_of_isPPruferPhaseSolOn`, `ODE.existsUnique_pPruferPhase_Ioo`,
  `ODE.existsUnique_pPruferPhase_Ioi`, `ODE.existsUnique_pPruferPhase_univ`,
  `ODE.pPruferPhase_dist_le_gronwall`, `ODE.tendsto_pPruferPhase_uniformOn_Icc`,
  `ODE.tendsto_pPruferAmp_uniformOn_Icc`, `ODE.tendsto_halfLinear_uniformOn_Icc`.
- `ODE.pPruferPhase_le_of_le`, `ODE.pPruferPhase_le_of_init_le`,
  `ODE.pPruferPhase_lt_of_le_of_strict`, `ODE.exists_isHalfLinearSol_and_prufer_witness`,
  `ODE.not_isHalfLinearSol_and_prufer_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.Manifold
open scoped NNReal Topology

namespace ODE

/-! ### Private calculus, periodicity, and uniform-convergence helpers -/

private lemma conj_gt_one {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) := by
  rw [one_lt_div (sub_pos.mpr hp)]; linarith

private lemma signedPower_conj_signedPower {p : ℝ} (hp : 1 < p) (s : ℝ) :
    signedPower (p / (p - 1)) (signedPower p s) = s := by
  have hq := conj_gt_one hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hexp : (p - 1) * (p / (p - 1) - 1) = 1 := by field_simp [hp1.ne']; ring
  rcases le_or_gt 0 s with hs | hs
  · rw [signedPower_of_nonneg hp hs, signedPower_of_nonneg hq (rpow_nonneg hs _),
      ← rpow_mul hs, hexp, rpow_one]
  · have hpos : 0 < -s := neg_pos.mpr hs
    rw [signedPower_of_neg p hs, signedPower_neg,
      signedPower_of_nonneg hq (rpow_nonneg hpos.le _), ← rpow_mul hpos.le, hexp, rpow_one,
      neg_neg]

private lemma rpow_p_mul_sub_one {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam) :
    (p - 1) * ((lam / (p - 1)) ^ (1 / p)) ^ p = lam := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [← rpow_mul (div_pos hlam hp1).le, one_div_mul_cancel (zero_lt_one.trans hp).ne', rpow_one,
    mul_div_cancel₀ _ hp1.ne']

private lemma hasDerivAt_abs_rpow_aux {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * signedPower p s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine ((((hasDerivAt_id s).neg).rpow_const (p := p)
      (Or.inl (neg_pos.mpr hs).ne')).congr_of_eventuallyEq
      (by filter_upwards [gt_mem_nhds hs] with t ht; simp [abs_of_neg ht])).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq, signedPower_of_neg p hs]; ring
  · rw [signedPower_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm' ?_ (by
      simpa [Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using
        ((continuousAt_id (x := (0 : ℝ))).abs.rpow_const
          (Or.inr (sub_pos.mpr hp).le)).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < |t| := abs_pos.mpr (mem_compl_singleton_iff.mp ht)
    rw [slope_def_field, sub_zero, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', sub_zero,
      Real.norm_eq_abs, abs_div, abs_of_nonneg (rpow_nonneg ht0.le _),
      show |t| ^ p = |t| ^ (p - 1) * |t| by rw [← rpow_add_one ht0.ne']; congr 1; ring,
      mul_div_cancel_right₀ _ ht0.ne']
  · exact ((hasDerivAt_rpow_const (Or.inl hs.ne')).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds hs] with t ht; rw [abs_of_pos ht])).congr_deriv
      (by rw [signedPower_of_nonneg hp hs.le])

private lemma periodic_add_int {f : ℝ → ℝ} {T : ℝ} (h : ∀ x, f (x + T) = f x) (x : ℝ) (k : ℤ) :
    f (x + k * T) = f x := Function.Periodic.int_mul h k x

private lemma exists_int_two_piP_of_sinP_cosP_eq {p x y : ℝ} (hp : 1 < p)
    (hsin : sinP p x = sinP p y) (hcos : cosP p x = cosP p y) :
    ∃ k : ℤ, x - y = k * (2 * piP p) := by
  have h2T : 0 < 2 * piP p := by linarith [piP_pos hp]
  let sh : ℝ → ℤ := fun z ↦ ⌊(z + piP p / 2) / (2 * piP p)⌋
  let red : ℝ → ℝ := fun z ↦ z - sh z * (2 * piP p)
  have hmem : ∀ z, red z ∈ Ico (-(piP p / 2)) (3 * piP p / 2) := fun z ↦
    ⟨by have := (le_div_iff₀ h2T).mp (Int.floor_le ((z + piP p / 2) / (2 * piP p)))
        dsimp [red]; linarith,
     by have := (div_lt_iff₀ h2T).mp (Int.lt_floor_add_one ((z + piP p / 2) / (2 * piP p)))
        dsimp [red]; linarith⟩
  have hsin' : ∀ z, sinP p (red z) = sinP p z := fun z ↦ by
    simpa [red, sub_eq_add_neg, neg_mul] using periodic_add_int (sinP_add_two_piP hp) z (-sh z)
  have hcos' : ∀ z, cosP p (red z) = cosP p z := fun z ↦ by
    simpa [red, sub_eq_add_neg, neg_mul] using periodic_add_int (cosP_add_two_piP hp) z (-sh z)
  have hcs : ∀ z ∈ Ico (-(piP p / 2)) (3 * piP p / 2),
      (z ≤ piP p / 2 → 0 ≤ cosP p z) ∧ (piP p / 2 < z → cosP p z < 0) := fun z hz ↦
    ⟨fun hle ↦ by
      rcases eq_or_lt_of_le hz.1 with rfl | h1
      · rw [cosP_neg_piP_div_two hp]
      · rcases eq_or_lt_of_le hle with rfl | h2
        · rw [cosP_piP_div_two hp]
        · exact (cosP_pos_of_mem_Ioo hp ⟨h1, h2⟩).le,
     fun hgt ↦ by
      have hpos := cosP_pos_of_mem_Ioo (x := piP p - z) hp ⟨by linarith [hz.2], by linarith⟩
      rw [cosP_piP_sub hp] at hpos; linarith⟩
  have heq : red x = red y := by
    have hx := hmem x; have hy := hmem y
    have hs : sinP p (red x) = sinP p (red y) := by rw [hsin', hsin', hsin]
    have hc : cosP p (red x) = cosP p (red y) := by rw [hcos', hcos', hcos]
    rcases le_or_gt (red x) (piP p / 2) with hx1 | hx2 <;>
      rcases le_or_gt (red y) (piP p / 2) with hy1 | hy2
    · exact (strictMonoOn_sinP hp).injOn ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩ hs
    · linarith [(hcs _ hx).1 hx1, (hcs _ hy).2 hy2]
    · linarith [(hcs _ hx).2 hx2, (hcs _ hy).1 hy1]
    · linarith [(strictMonoOn_sinP hp).injOn (x₁ := piP p - red x) (x₂ := piP p - red y)
        ⟨by linarith [hx.2], by linarith⟩ ⟨by linarith [hy.2], by linarith⟩
        (by rw [sinP_piP_sub hp, sinP_piP_sub hp, hs])]
  exact ⟨sh x - sh y, by push_cast; dsimp [red] at heq; linarith⟩

private lemma tendstoUniformlyOn_comp_Icc {ι β : Type*} [NormedAddCommGroup β] [ProperSpace β]
    {l : Filter ι} {t₁ t₂ : ℝ} {f : β → ℝ} {g : ℝ → β} {gm : ι → ℝ → β} (hf : Continuous f)
    (hg : ContinuousOn g (Icc t₁ t₂)) (hgm : TendstoUniformlyOn gm g l (Icc t₁ t₂)) :
    TendstoUniformlyOn (fun m t ↦ f (gm m t)) (fun t ↦ f (g t)) l (Icc t₁ t₂) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have huc := (isCompact_closedBall (0 : β) (max R 0 + 1)).uniformContinuousOn_of_continuous
    hf.continuousOn
  rw [Metric.tendstoUniformlyOn_iff] at hgm ⊢; intro ε hε
  obtain ⟨δ, hδ, huc'⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [hgm (min 1 δ) (lt_min zero_lt_one hδ)] with m hm t ht
  have hgt : ‖g t‖ ≤ max R 0 := (hR t ht).trans (le_max_left _ _)
  have hds := hm t ht
  have hlt : dist (gm m t) (g t) < 1 := (dist_comm (g t) _ ▸ hds).trans_le (min_le_left _ _)
  exact huc' (g t) (by rw [Metric.mem_closedBall, dist_zero_right]; linarith) (gm m t)
    (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [dist_triangle (gm m t) (g t) 0,
      dist_zero_right (g t), dist_zero_right (gm m t)]) (hds.trans_le (min_le_right _ _))

private lemma tendstoUniformlyOn_mul_Icc {ι : Type*} {l : Filter ι} {t₁ t₂ : ℝ}
    {f g : ℝ → ℝ} {fm gm : ι → ℝ → ℝ} (hf : ContinuousOn f (Icc t₁ t₂))
    (hg : ContinuousOn g (Icc t₁ t₂)) (hfm : TendstoUniformlyOn fm f l (Icc t₁ t₂))
    (hgm : TendstoUniformlyOn gm g l (Icc t₁ t₂)) :
    TendstoUniformlyOn (fun m t ↦ fm m t * gm m t) (fun t ↦ f t * g t) l (Icc t₁ t₂) := by
  have hprod : TendstoUniformlyOn (fun m t ↦ (fm m t, gm m t)) (fun t ↦ (f t, g t)) l
      (Icc t₁ t₂) := by
    rw [Metric.tendstoUniformlyOn_iff] at hfm hgm ⊢; intro ε hε
    filter_upwards [hfm ε hε, hgm ε hε] with m hm1 hm2 t ht; exact max_lt (hm1 t ht) (hm2 t ht)
  exact tendstoUniformlyOn_comp_Icc (f := fun q : ℝ × ℝ ↦ q.1 * q.2) continuous_mul
    (hf.prodMk hg) hprod

private lemma tendstoUniformlyOn_const_of_tendsto {ι : Type*} {l : Filter ι} {s : Set ℝ}
    {c : ℝ} {cm : ι → ℝ} (h : Tendsto cm l (𝓝 c)) :
    TendstoUniformlyOn (fun m _ ↦ cm m) (fun _ ↦ c) l s := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp h) ε hε] with m hm _ _; rwa [dist_comm]

private lemma abs_signedPower_cosP_mul_sinP_le_one {p : ℝ} (hp : 1 < p) (φ : ℝ) :
    |signedPower p (cosP p φ) * sinP p φ| ≤ 1 := by
  rw [abs_mul, abs_signedPower hp]
  exact (mul_le_mul ((rpow_le_rpow (abs_nonneg _) (abs_cosP_le_one hp φ)
    (sub_pos.mpr hp).le).trans_eq (one_rpow _)) (abs_sinP_le_one hp φ)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-! ### Section 1: Predicates for Half-Linear ODEs and $p$-Prüfer Systems -/

section Definitions

/-- Half-linear Sturm–Liouville ODE solution predicate on `I ⊆ ℝ`. -/
def IsHalfLinearSolOn (p lam : ℝ) (T : ℝ → ℝ) (I : Set ℝ) (w : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ w I ∧ ∀ t ∈ I, HasDerivWithinAt (fun s ↦ signedPower p (derivWithin w I s))
    (T t * signedPower p (derivWithin w I t) - lam * signedPower p (w t)) I t

@[simp, grind =]
theorem isHalfLinearSolOn_iff {p lam : ℝ} {T : ℝ → ℝ} {I : Set ℝ} {w : ℝ → ℝ} :
    IsHalfLinearSolOn p lam T I w ↔ DifferentiableOn ℝ w I ∧ ∀ t ∈ I,
      HasDerivWithinAt (fun s ↦ signedPower p (derivWithin w I s))
        (T t * signedPower p (derivWithin w I t) - lam * signedPower p (w t)) I t := Iff.rfl

/-- Two-sided (`HasDerivAt`) half-linear ODE solution predicate on `I ⊆ ℝ`. -/
def IsHalfLinearSol (p lam : ℝ) (T : ℝ → ℝ) (I : Set ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt w (deriv w t) t ∧ HasDerivAt (fun s ↦ signedPower p (deriv w s))
    (T t * signedPower p (deriv w t) - lam * signedPower p (w t)) t

@[simp, grind =]
theorem isHalfLinearSol_iff {p lam : ℝ} {T : ℝ → ℝ} {I : Set ℝ} {w : ℝ → ℝ} :
    IsHalfLinearSol p lam T I w ↔ ∀ t ∈ I, HasDerivAt w (deriv w t) t ∧
      HasDerivAt (fun s ↦ signedPower p (deriv w s))
        (T t * signedPower p (deriv w t) - lam * signedPower p (w t)) t := Iff.rfl

theorem IsHalfLinearSol.mono {p lam : ℝ} {T : ℝ → ℝ} {I J : Set ℝ} {w : ℝ → ℝ}
    (hw : IsHalfLinearSol p lam T I w) (hJI : J ⊆ I) : IsHalfLinearSol p lam T J w :=
  fun t ht ↦ hw t (hJI ht)

theorem IsHalfLinearSol.neg {p lam : ℝ} {T : ℝ → ℝ} {I : Set ℝ} {w : ℝ → ℝ}
    (hw : IsHalfLinearSol p lam T I w) : IsHalfLinearSol p lam T I (-w) := fun t ht ↦ by
  have hd : deriv (-w) = fun s ↦ -deriv w s := funext fun _ ↦ deriv.neg
  refine ⟨by simpa only [hd] using (hw t ht).1.neg, ?_⟩
  rw [show (fun s ↦ signedPower p (deriv (-w) s)) = fun s ↦ -signedPower p (deriv w s) by
    ext s; rw [hd, signedPower_neg], hd, Pi.neg_apply, signedPower_neg, signedPower_neg]
  exact (hw t ht).2.neg.congr_deriv (by ring)

/-- On an open set `I`, `ODE.IsHalfLinearSol` and `ODE.IsHalfLinearSolOn` are equivalent. -/
theorem isHalfLinearSol_iff_on {p lam : ℝ} {T : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {w : ℝ → ℝ} :
    IsHalfLinearSol p lam T I w ↔ IsHalfLinearSolOn p lam T I w := by
  rw [isHalfLinearSol_iff, isHalfLinearSolOn_iff]; constructor
  · intro hw; refine ⟨fun t ht ↦ (hw t ht).1.differentiableAt.differentiableWithinAt, fun t ht ↦ ?_⟩
    have heq : EqOn (fun s ↦ signedPower p (derivWithin w I s))
        (fun s ↦ signedPower p (deriv w s)) I :=
      fun s hs ↦ by simp only [derivWithin_of_isOpen hI hs]
    rw [derivWithin_of_isOpen hI ht]; exact (hw t ht).2.hasDerivWithinAt.congr heq (heq ht)
  · intro ⟨hdiff, hsol⟩ t ht; have hnhds := hI.mem_nhds ht
    refine ⟨((hdiff t ht).differentiableAt hnhds).hasDerivAt, ?_⟩
    have hev : (fun s ↦ signedPower p (deriv w s)) =ᶠ[𝓝 t]
        (fun s ↦ signedPower p (derivWithin w I s)) := by
      filter_upwards [hnhds] with s hs; simp only [derivWithin_of_isOpen hI hs]
    have h1 := (hsol t ht).hasDerivAt hnhds; rw [derivWithin_of_isOpen hI ht] at h1
    exact h1.congr_of_eventuallyEq hev

theorem IsHalfLinearSolOn.continuousOn_derivWithin {p lam : ℝ} (hp : 1 < p) {T : ℝ → ℝ}
    {I : Set ℝ} {w : ℝ → ℝ} (hw : IsHalfLinearSolOn p lam T I w) :
    ContinuousOn (derivWithin w I) I :=
  ((continuous_signedPower (conj_gt_one hp)).comp_continuousOn fun t ht ↦
    (hw.2 t ht).continuousWithinAt).congr fun _ _ ↦ (signedPower_conj_signedPower hp _).symm

theorem IsHalfLinearSol.continuousOn_deriv {p lam : ℝ} (hp : 1 < p) {T : ℝ → ℝ}
    {I : Set ℝ} {w : ℝ → ℝ} (hw : IsHalfLinearSol p lam T I w) :
    ContinuousOn (deriv w) I :=
  ((continuous_signedPower (conj_gt_one hp)).comp_continuousOn fun t ht ↦
    (hw t ht).2.continuousAt.continuousWithinAt).congr fun _ _ ↦
      (signedPower_conj_signedPower hp _).symm

/-- **Equivalence with divergence form:** for positive differentiable `μ` with `T = -μ' / μ` on `I`,
`ODE.IsHalfLinearSol p lam T I w` iff `(μ · Φ_p(w'))' = -lam * μ * Φ_p(w)` on `I`. -/
theorem isHalfLinearSol_iff_divergence {p lam : ℝ} {T μ μ' : ℝ → ℝ} {I : Set ℝ} {w : ℝ → ℝ}
    (hμ_pos : ∀ t ∈ I, 0 < μ t) (hμ_deriv : ∀ t ∈ I, HasDerivAt μ (μ' t) t)
    (hT : ∀ t ∈ I, T t = -(μ' t) / μ t) :
    IsHalfLinearSol p lam T I w ↔ ∀ t ∈ I, HasDerivAt w (deriv w t) t ∧
      HasDerivAt (fun s ↦ μ s * signedPower p (deriv w s))
        (-lam * μ t * signedPower p (w t)) t := by
  rw [isHalfLinearSol_iff]; constructor
  · intro hw t ht; refine ⟨(hw t ht).1, ((hμ_deriv t ht).mul (hw t ht).2).congr_deriv ?_⟩
    rw [hT t ht]; field_simp [(hμ_pos t ht).ne']; ring
  · intro hdiv t ht; have hμ0 : μ t ≠ 0 := (hμ_pos t ht).ne'
    refine ⟨(hdiv t ht).1, (((hdiv t ht).2.div (hμ_deriv t ht) hμ0).congr_of_eventuallyEq (by
      filter_upwards [(hμ_deriv t ht).continuousAt.eventually (lt_mem_nhds (hμ_pos t ht))]
        with s hs; exact (mul_div_cancel_left₀ _ hs.ne').symm)).congr_deriv ?_⟩
    rw [hT t ht]; field_simp [hμ0]; ring

/-- Right-hand side of the $p$-Prüfer phase ODE. -/
def pruferRhs (p α : ℝ) (T : ℝ → ℝ) (t φ : ℝ) : ℝ :=
  α - T t / (p - 1) * (signedPower p (cosP p φ) * sinP p φ)

@[simp, grind =]
theorem pruferRhs_def (p α : ℝ) (T : ℝ → ℝ) (t φ : ℝ) :
    pruferRhs p α T t φ = α - T t / (p - 1) * (signedPower p (cosP p φ) * sinP p φ) := by
  rw [pruferRhs]

theorem pruferRhs_add_piP {p : ℝ} (hp : 1 < p) (α : ℝ) (T : ℝ → ℝ) (t φ : ℝ) :
    pruferRhs p α T t (φ + piP p) = pruferRhs p α T t φ := by
  simp only [pruferRhs_def, signedPower_cosP_mul_sinP_add_piP hp]

/-- Global Lipschitz bound for `ODE.pruferRhs` in `φ`. -/
theorem abs_pruferRhs_sub_le {p : ℝ} (hp : 1 < p) (α : ℝ) (T : ℝ → ℝ) (t φ₁ φ₂ : ℝ) :
    |pruferRhs p α T t φ₁ - pruferRhs p α T t φ₂| ≤
      |T t| / (p - 1) * max 1 (p - 1) * |φ₁ - φ₂| := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hlip := (lipschitzWith_signedPower_cosP_mul_sinP hp).dist_le_mul φ₁ φ₂
  rw [Real.dist_eq, Real.dist_eq,
    Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left _ _))] at hlip
  rw [show pruferRhs p α T t φ₁ - pruferRhs p α T t φ₂ = -(T t / (p - 1)) *
      (signedPower p (cosP p φ₁) * sinP p φ₁ - signedPower p (cosP p φ₂) * sinP p φ₂) by
        simp only [pruferRhs_def]; ring,
    abs_mul, abs_neg, abs_div, abs_of_pos hp1, mul_assoc]
  exact mul_le_mul_of_nonneg_left hlip (div_nonneg (abs_nonneg _) hp1.le)

theorem lipschitzWith_pruferRhs {p : ℝ} (hp : 1 < p) (α : ℝ) (T : ℝ → ℝ) (t : ℝ) :
    LipschitzWith (Real.toNNReal (|T t| / (p - 1) * max 1 (p - 1))) (pruferRhs p α T t) := by
  refine LipschitzWith.of_dist_le_mul fun φ₁ φ₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg
    (div_nonneg (abs_nonneg _) (sub_pos.mpr hp).le) (le_trans zero_le_one (le_max_left _ _)))]
  exact abs_pruferRhs_sub_le hp α T t φ₁ φ₂

/-- $p$-Prüfer phase ODE solution predicate on `I ⊆ ℝ`. -/
def IsPPruferPhaseSolOn (p α : ℝ) (T : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt φ (pruferRhs p α T t (φ t)) I t

@[simp, grind =]
theorem isPPruferPhaseSolOn_iff {p α : ℝ} {T : ℝ → ℝ} {I : Set ℝ} {φ : ℝ → ℝ} :
    IsPPruferPhaseSolOn p α T I φ ↔
      ∀ t ∈ I, HasDerivWithinAt φ (pruferRhs p α T t (φ t)) I t := Iff.rfl

/-- Two-sided (`HasDerivAt`) $p$-Prüfer phase ODE solution predicate on `I ⊆ ℝ`. -/
def IsPPruferPhaseSol (p α : ℝ) (T : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt φ (pruferRhs p α T t (φ t)) t

@[simp, grind =]
theorem isPPruferPhaseSol_iff {p α : ℝ} {T : ℝ → ℝ} {I : Set ℝ} {φ : ℝ → ℝ} :
    IsPPruferPhaseSol p α T I φ ↔
      ∀ t ∈ I, HasDerivAt φ (pruferRhs p α T t (φ t)) t := Iff.rfl

theorem IsPPruferPhaseSolOn.mono {p α : ℝ} {T : ℝ → ℝ} {I J : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsPPruferPhaseSolOn p α T I φ) (hJI : J ⊆ I) : IsPPruferPhaseSolOn p α T J φ :=
  fun t ht ↦ (hφ t (hJI ht)).mono hJI

theorem IsPPruferPhaseSolOn.continuousOn {p α : ℝ} {T : ℝ → ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsPPruferPhaseSolOn p α T I φ) : ContinuousOn φ I :=
  fun t ht ↦ (hφ t ht).continuousWithinAt

theorem IsPPruferPhaseSol.mono {p α : ℝ} {T : ℝ → ℝ} {I J : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsPPruferPhaseSol p α T I φ) (hJI : J ⊆ I) : IsPPruferPhaseSol p α T J φ :=
  fun t ht ↦ hφ t (hJI ht)

theorem IsPPruferPhaseSol.isPPruferPhaseSolOn {p α : ℝ} {T : ℝ → ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsPPruferPhaseSol p α T I φ) : IsPPruferPhaseSolOn p α T I φ :=
  fun t ht ↦ (hφ t ht).hasDerivWithinAt

theorem isPPruferPhaseSol_iff_on {p α : ℝ} {T : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {φ : ℝ → ℝ} :
    IsPPruferPhaseSol p α T I φ ↔ IsPPruferPhaseSolOn p α T I φ :=
  ⟨fun h ↦ h.isPPruferPhaseSolOn, fun h t ht ↦ (h t ht).hasDerivAt (hI.mem_nhds ht)⟩

theorem IsPPruferPhaseSolOn.add_int_mul_piP {p α : ℝ} (hp : 1 < p) {T : ℝ → ℝ} {I : Set ℝ}
    {φ : ℝ → ℝ} (hφ : IsPPruferPhaseSolOn p α T I φ) (k : ℤ) :
    IsPPruferPhaseSolOn p α T I (fun t ↦ φ t + k * piP p) := fun t ht ↦ by
  simpa only [pruferRhs_def, periodic_add_int (f := fun x ↦ signedPower p (cosP p x) * sinP p x)
    (signedPower_cosP_mul_sinP_add_piP hp) (φ t) k] using (hφ t ht).add_const (k * piP p)

/-- $p$-Prüfer amplitude ODE solution predicate on `I ⊆ ℝ`. -/
def IsPPruferAmpSolOn (p : ℝ) (T : ℝ → ℝ) (I : Set ℝ) (φ e : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, 0 < e t ∧ HasDerivWithinAt e (T t / (p - 1) * |cosP p (φ t)| ^ p * e t) I t

@[simp, grind =]
theorem isPPruferAmpSolOn_iff {p : ℝ} {T : ℝ → ℝ} {I : Set ℝ} {φ e : ℝ → ℝ} :
    IsPPruferAmpSolOn p T I φ e ↔
      ∀ t ∈ I, 0 < e t ∧ HasDerivWithinAt e (T t / (p - 1) * |cosP p (φ t)| ^ p * e t) I t :=
  Iff.rfl

/-- Two-sided (`HasDerivAt`) $p$-Prüfer amplitude ODE solution predicate on `I ⊆ ℝ`. -/
def IsPPruferAmpSol (p : ℝ) (T : ℝ → ℝ) (I : Set ℝ) (φ e : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, 0 < e t ∧ HasDerivAt e (T t / (p - 1) * |cosP p (φ t)| ^ p * e t) t

@[simp, grind =]
theorem isPPruferAmpSol_iff {p : ℝ} {T : ℝ → ℝ} {I : Set ℝ} {φ e : ℝ → ℝ} :
    IsPPruferAmpSol p T I φ e ↔
      ∀ t ∈ I, 0 < e t ∧ HasDerivAt e (T t / (p - 1) * |cosP p (φ t)| ^ p * e t) t := Iff.rfl

theorem IsPPruferAmpSolOn.mono {p : ℝ} {T : ℝ → ℝ} {I J : Set ℝ} {φ e : ℝ → ℝ}
    (he : IsPPruferAmpSolOn p T I φ e) (hJI : J ⊆ I) : IsPPruferAmpSolOn p T J φ e :=
  fun t ht ↦ ⟨(he t (hJI ht)).1, (he t (hJI ht)).2.mono hJI⟩

theorem IsPPruferAmpSolOn.continuousOn {p : ℝ} {T : ℝ → ℝ} {I : Set ℝ} {φ e : ℝ → ℝ}
    (he : IsPPruferAmpSolOn p T I φ e) : ContinuousOn e I :=
  fun t ht ↦ (he t ht).2.continuousWithinAt

theorem IsPPruferAmpSol.isPPruferAmpSolOn {p : ℝ} {T : ℝ → ℝ} {I : Set ℝ} {φ e : ℝ → ℝ}
    (he : IsPPruferAmpSol p T I φ e) : IsPPruferAmpSolOn p T I φ e :=
  fun t ht ↦ ⟨(he t ht).1, (he t ht).2.hasDerivWithinAt⟩

/-- Closed-form exponential integral representation of the $p$-Prüfer amplitude anchored at `a`. -/
def pPruferAmp (p : ℝ) (T φ : ℝ → ℝ) (a e₀ t : ℝ) : ℝ :=
  e₀ * exp (∫ s in a..t, T s / (p - 1) * |cosP p (φ s)| ^ p)

theorem pPruferAmp_def (p : ℝ) (T φ : ℝ → ℝ) (a e₀ t : ℝ) :
    pPruferAmp p T φ a e₀ t = e₀ * exp (∫ s in a..t, T s / (p - 1) * |cosP p (φ s)| ^ p) := by
  rw [pPruferAmp]

@[simp, grind =]
theorem pPruferAmp_self (p : ℝ) (T φ : ℝ → ℝ) (a e₀ : ℝ) : pPruferAmp p T φ a e₀ a = e₀ := by
  simp [pPruferAmp_def]

theorem pPruferAmp_pos {p : ℝ} {T φ : ℝ → ℝ} {a e₀ : ℝ} (he₀ : 0 < e₀) (t : ℝ) :
    0 < pPruferAmp p T φ a e₀ t := mul_pos he₀ (exp_pos _)

private lemma hasDerivAt_ampIntegral {p : ℝ} (hp : 1 < p) {T φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected) {a t : ℝ} (ha : a ∈ I) (ht : t ∈ I)
    (hT : ContinuousOn T I) (hφ : ContinuousOn φ I) :
    HasDerivAt (fun r ↦ ∫ s in a..r, T s / (p - 1) * |cosP p (φ s)| ^ p)
      (T t / (p - 1) * |cosP p (φ t)| ^ p) t := by
  have hg : ContinuousOn (fun s ↦ T s / (p - 1) * |cosP p (φ s)| ^ p) I :=
    (hT.div_const (p - 1)).mul (((continuous_cosP hp).comp_continuousOn hφ).abs.rpow_const
      fun _ _ ↦ Or.inr (zero_lt_one.trans hp).le)
  exact intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (hI_ord.uIcc_subset ha ht)).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter hI_open t ht) (hg.continuousAt (hI_open.mem_nhds ht))

/-- `ODE.pPruferAmp` solves `ODE.IsPPruferAmpSol` on any open `OrdConnected` interval `I`. -/
theorem isPPruferAmpSol_pPruferAmp {p : ℝ} (hp : 1 < p) {T φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected) {a e₀ : ℝ} (ha : a ∈ I) (he₀ : 0 < e₀)
    (hT : ContinuousOn T I) (hφ : ContinuousOn φ I) :
    IsPPruferAmpSol p T I φ (pPruferAmp p T φ a e₀) := fun t ht ↦
  ⟨pPruferAmp_pos he₀ t, (((hasDerivAt_ampIntegral hp hI_open hI_ord ha ht hT hφ).exp).const_mul
    e₀).congr_deriv (by dsimp [pPruferAmp]; ring)⟩

/-- Uniqueness of $p$-Prüfer amplitude solutions on open `OrdConnected` intervals. -/
theorem eqOn_pPruferAmp_of_isPPruferAmpSolOn {p : ℝ} (hp : 1 < p) {T φ e : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected) {a : ℝ} (ha : a ∈ I)
    (hT : ContinuousOn T I) (hφ : ContinuousOn φ I) (he : IsPPruferAmpSol p T I φ e) :
    EqOn e (pPruferAmp p T φ a (e a)) I := by
  let q : ℝ → ℝ := fun t ↦ e t * exp (-(∫ s in a..t, T s / (p - 1) * |cosP p (φ s)| ^ p))
  have hq : ∀ t ∈ I, HasDerivAt q 0 t := fun t ht ↦
    ((he t ht).2.mul (hasDerivAt_ampIntegral hp hI_open hI_ord ha ht hT hφ).neg.exp).congr_deriv
      (by ring)
  intro t ht
  have hc := hI_open.is_const_of_deriv_eq_zero hI_ord.isPreconnected
    (fun s hs ↦ (hq s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hq s hs).deriv) ht ha
  dsimp only [q] at hc
  rw [intervalIntegral.integral_same, neg_zero, exp_zero, mul_one] at hc
  rw [pPruferAmp_def, ← hc, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

end Definitions

/-! ### Section 2: Bidirectional $p$-Prüfer Correspondence -/

section PruferCorrespondence

/-- **Forward $p$-Prüfer correspondence (`HasDerivWithinAt` version).** -/
theorem prufer_to_halfLinear_within {p α lam : ℝ} (hp : 1 < p) (hα : 0 < α)
    (hlam : (p - 1) * α ^ p = lam) {T φ e : ℝ → ℝ} {I : Set ℝ}
    (hφ : IsPPruferPhaseSolOn p α T I φ) (he : IsPPruferAmpSolOn p T I φ e) :
    (∀ t ∈ I, HasDerivWithinAt (fun s ↦ e s / α * sinP p (φ s)) (e t * cosP p (φ t)) I t) ∧
    (∀ t ∈ I, HasDerivWithinAt (fun s ↦ signedPower p (e s * cosP p (φ s)))
      (T t * signedPower p (e t * cosP p (φ t)) -
        lam * signedPower p (e t / α * sinP p (φ t))) I t) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine (((he t ht).2.div_const α).mul
      ((hasDerivAt_sinP hp (φ t)).comp_hasDerivWithinAt t (hφ t ht))).congr_deriv ?_
    simp only [Function.comp_apply, pruferRhs_def]
    rw [show T t / (p - 1) * |cosP p (φ t)| ^ p * e t / α * sinP p (φ t) + e t / α *
      (cosP p (φ t) * (α - T t / (p - 1) * (signedPower p (cosP p (φ t)) * sinP p (φ t)))) =
      e t * cosP p (φ t) + T t / (p - 1) * (e t / α) * sinP p (φ t) *
        (|cosP p (φ t)| ^ p - signedPower p (cosP p (φ t)) * cosP p (φ t)) by
          field_simp [hα.ne', hp1.ne']; ring,
      signedPower_mul_self hp (cosP p (φ t)), sub_self, mul_zero, add_zero]
  · have het : 0 < e t := (he t ht).1
    have he_pow : HasDerivWithinAt (fun s ↦ (e s) ^ (p - 1))
        (T t * |cosP p (φ t)| ^ p * (e t) ^ (p - 1)) I t :=
      ((he t ht).2.rpow_const (p := p - 1) (Or.inl het.ne')).congr_deriv (by
        rw [show T t / (p - 1) * |cosP p (φ t)| ^ p * e t * (p - 1) * (e t) ^ (p - 1 - 1) =
          ((p - 1) * (T t / (p - 1))) * |cosP p (φ t)| ^ p * ((e t) ^ (p - 1 - 1) * e t) by ring,
          mul_div_cancel₀ _ hp1.ne', show (e t) ^ (p - 1 - 1) * e t = (e t) ^ (p - 1) by
            rw [← rpow_add_one het.ne']; congr 1; ring])
    have hcos_pow : HasDerivWithinAt (fun s ↦ signedPower p (cosP p (φ s)))
        (-(p - 1) * signedPower p (sinP p (φ t)) * pruferRhs p α T t (φ t)) I t :=
      (hasDerivAt_signedPower_cosP hp (φ t)).comp_hasDerivWithinAt t (hφ t ht)
    have hfun : EqOn (fun s ↦ signedPower p (e s * cosP p (φ s)))
        (fun s ↦ (e s) ^ (p - 1) * signedPower p (cosP p (φ s))) I := fun s hs ↦ by
      dsimp only; rw [signedPower_mul, signedPower_of_nonneg hp (he s hs).1.le]
    refine ((he_pow.mul hcos_pow).congr hfun (hfun ht)).congr_deriv ?_
    have hlam_eq : lam / α ^ (p - 1) = (p - 1) * α := by
      rw [← hlam, show α ^ p = α ^ (p - 1) * α by rw [← rpow_add_one hα.ne']; congr 1; ring]
      field_simp [(rpow_pos_of_pos hα (p - 1)).ne']
    rw [signedPower_mul, signedPower_of_nonneg hp het.le, signedPower_mul,
      signedPower_of_nonneg hp (div_pos het hα).le, div_rpow het.le hα.le, pruferRhs_def,
      show (e t) ^ (p - 1) * (-(p - 1) * signedPower p (sinP p (φ t)) *
        (α - T t / (p - 1) * (signedPower p (cosP p (φ t)) * sinP p (φ t)))) =
        -(p - 1) * α * (e t) ^ (p - 1) * signedPower p (sinP p (φ t)) +
          T t * (signedPower p (sinP p (φ t)) * sinP p (φ t)) *
            ((e t) ^ (p - 1) * signedPower p (cosP p (φ t))) by field_simp [hp1.ne']; ring,
      signedPower_mul_self hp (sinP p (φ t)),
      show lam * ((e t) ^ (p - 1) / α ^ (p - 1) * signedPower p (sinP p (φ t))) =
        (lam / α ^ (p - 1)) * (e t) ^ (p - 1) * signedPower p (sinP p (φ t)) by ring, hlam_eq,
      show T t * |cosP p (φ t)| ^ p * (e t) ^ (p - 1) * signedPower p (cosP p (φ t)) +
        (-(p - 1) * α * (e t) ^ (p - 1) * signedPower p (sinP p (φ t)) +
          T t * |sinP p (φ t)| ^ p * ((e t) ^ (p - 1) * signedPower p (cosP p (φ t)))) =
        T t * (|sinP p (φ t)| ^ p + |cosP p (φ t)| ^ p) *
          ((e t) ^ (p - 1) * signedPower p (cosP p (φ t))) -
          (p - 1) * α * (e t) ^ (p - 1) * signedPower p (sinP p (φ t)) by ring,
      abs_sinP_rpow_add_abs_cosP_rpow hp (φ t), mul_one]

/-- **Forward $p$-Prüfer correspondence (`ODE.IsHalfLinearSolOn`).** -/
theorem prufer_to_halfLinearOn {p α lam : ℝ} (hp : 1 < p) (hα : 0 < α)
    (hlam : (p - 1) * α ^ p = lam) {T φ e : ℝ → ℝ} {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hφ : IsPPruferPhaseSolOn p α T I φ) (he : IsPPruferAmpSolOn p T I φ e) :
    IsHalfLinearSolOn p lam T I (fun s ↦ e s / α * sinP p (φ s)) ∧
      ∀ t ∈ I, derivWithin (fun s ↦ e s / α * sinP p (φ s)) I t = e t * cosP p (φ t) := by
  obtain ⟨hw', hode⟩ := prufer_to_halfLinear_within hp hα hlam hφ he
  have hd : ∀ t ∈ I, derivWithin (fun s ↦ e s / α * sinP p (φ s)) I t = e t * cosP p (φ t) :=
    fun t ht ↦ (hw' t ht).derivWithin (hI t ht)
  exact ⟨⟨fun t ht ↦ (hw' t ht).differentiableWithinAt, fun t ht ↦ by
    rw [hd t ht]; exact (hode t ht).congr (fun s hs ↦ by rw [hd s hs]) (by rw [hd t ht])⟩, hd⟩

/-- **Forward $p$-Prüfer correspondence on open sets (`ODE.IsHalfLinearSol`).** -/
theorem prufer_to_halfLinear {p α lam : ℝ} (hp : 1 < p) (hα : 0 < α)
    (hlam : (p - 1) * α ^ p = lam) {T φ e : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hφ : IsPPruferPhaseSol p α T I φ) (he : IsPPruferAmpSol p T I φ e) :
    IsHalfLinearSol p lam T I (fun s ↦ e s / α * sinP p (φ s)) ∧
      ∀ t ∈ I, deriv (fun s ↦ e s / α * sinP p (φ s)) t = e t * cosP p (φ t) := by
  obtain ⟨hsolOn, hd⟩ := prufer_to_halfLinearOn hp hα hlam hI.uniqueDiffOn
    hφ.isPPruferPhaseSolOn he.isPPruferAmpSolOn
  exact ⟨(isHalfLinearSol_iff_on hI).mpr hsolOn,
    fun t ht ↦ by rw [← derivWithin_of_isOpen hI ht, hd t ht]⟩

/-- Regularity upgrade: `w ∈ C^1(I)` and `Φ_p ∘ w' ∈ C^1(I)` when `T` is continuous on open `I`. -/
theorem IsHalfLinearSol.contDiffOn_one {p lam : ℝ} (hp : 1 < p) {T : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hT : ContinuousOn T I) {w : ℝ → ℝ} (hw : IsHalfLinearSol p lam T I w) :
    ContDiffOn ℝ 1 w I ∧ ContDiffOn ℝ 1 (fun s ↦ signedPower p (deriv w s)) I := by
  have hwc : ContinuousOn w I := fun t ht ↦ (hw t ht).1.continuousAt.continuousWithinAt
  have hspc : ContinuousOn (fun s ↦ signedPower p (deriv w s)) I :=
    fun t ht ↦ (hw t ht).2.continuousAt.continuousWithinAt
  rw [contDiffOn_one_iff_derivWithin hI.uniqueDiffOn,
    contDiffOn_one_iff_derivWithin hI.uniqueDiffOn]
  exact ⟨⟨fun t ht ↦ (hw t ht).1.differentiableAt.differentiableWithinAt,
      (hw.continuousOn_deriv hp).congr fun t ht ↦ derivWithin_of_isOpen hI ht⟩,
    ⟨fun t ht ↦ (hw t ht).2.differentiableAt.differentiableWithinAt,
      ((hT.mul hspc).sub ((continuousOn_const (c := lam)).mul
        ((continuous_signedPower hp).comp_continuousOn hwc))).congr fun t ht ↦ by
          rw [derivWithin_of_isOpen hI ht, (hw t ht).2.deriv]; rfl⟩⟩

/-- **Half-linear energy derivative identity.** -/
theorem hasDerivAt_halfLinearEnergy {p α lam : ℝ} (hp : 1 < p) (hα : 0 < α)
    (hlam : (p - 1) * α ^ p = lam) {T : ℝ → ℝ} {I : Set ℝ} {w : ℝ → ℝ}
    (hw : IsHalfLinearSol p lam T I w) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ |α * w s| ^ p + |deriv w s| ^ p)
      (p / (p - 1) * T t * |deriv w t| ^ p) t := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1 : HasDerivAt (fun s ↦ |α * w s| ^ p)
      (p * signedPower p (α * w t) * (α * deriv w t)) t := by
    simpa only [Function.comp_def] using
      (hasDerivAt_abs_rpow_aux hp (α * w t)).comp t ((hw t ht).1.const_mul α)
  have h2 : HasDerivAt (fun s ↦ |deriv w s| ^ p) (p / (p - 1) * deriv w t *
      (T t * signedPower p (deriv w t) - lam * signedPower p (w t))) t := by
    rw [show (fun s ↦ |deriv w s| ^ p) = fun s ↦ |signedPower p (deriv w s)| ^ (p / (p - 1)) by
      ext s; rw [abs_signedPower hp, ← rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp1.ne']]
    exact ((hasDerivAt_abs_rpow_aux (conj_gt_one hp) (signedPower p (deriv w t))).comp t
      (hw t ht).2).congr_deriv (by rw [signedPower_conj_signedPower hp])
  refine (h1.add h2).congr_deriv ?_
  rw [signedPower_mul, signedPower_of_nonneg hp hα.le, ← hlam,
    show p * (α ^ (p - 1) * signedPower p (w t)) * (α * deriv w t) +
      p / (p - 1) * deriv w t *
        (T t * signedPower p (deriv w t) - (p - 1) * α ^ p * signedPower p (w t)) =
      p / (p - 1) * T t * (signedPower p (deriv w t) * deriv w t) +
        p * (α ^ (p - 1) * α - α ^ p) * signedPower p (w t) * deriv w t by
          field_simp [hp1.ne']; ring,
    show α ^ (p - 1) * α = α ^ p by rw [← rpow_add_one hα.ne']; congr 1; ring,
    sub_self, mul_zero, zero_mul, zero_mul, add_zero, signedPower_mul_self hp (deriv w t)]

/-- **Nonvanishing / zero-uniqueness dichotomy for half-linear ODEs.** -/
theorem eq_zero_of_isHalfLinearSol {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam) {T : ℝ → ℝ}
    {I : Set ℝ} (hI_ord : I.OrdConnected) (hT : ContinuousOn T I) {w : ℝ → ℝ}
    (hw : IsHalfLinearSol p lam T I w) {a : ℝ} (ha : a ∈ I)
    (hwa : w a = 0) (hw'a : deriv w a = 0) :
    ∀ t ∈ I, w t = 0 ∧ deriv w t = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set α : ℝ := (lam / (p - 1)) ^ (1 / p)
  have hα : 0 < α := rpow_pos_of_pos (div_pos hlam hp1) _
  let E : ℝ → ℝ := fun s ↦ |α * w s| ^ p + |deriv w s| ^ p
  intro t ht
  have hsub : Icc (min a t) (max a t) ⊆ I := hI_ord.uIcc_subset ha ht
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hT.mono hsub)
  let K : ℝ := p / (p - 1) * max M 0
  have hE0 := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (f := E)
    (f' := fun s ↦ p / (p - 1) * T s * |deriv w s| ^ p) (K := K)
    (fun s hs ↦ (hasDerivAt_halfLinearEnergy hp hα (rpow_p_mul_sub_one hp hlam) hw
      (hsub hs)).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (rpow_nonneg (abs_nonneg _) p) (rpow_nonneg (abs_nonneg _) p)),
        abs_mul, abs_mul, abs_of_pos (div_pos hp0 hp1),
        abs_of_nonneg (rpow_nonneg (abs_nonneg _) p)]
      have hTs : |T s| ≤ max M 0 :=
        (by simpa [Real.norm_eq_abs] using hM s hs : |T s| ≤ M).trans (le_max_left _ _)
      have hdw : |deriv w s| ^ p ≤ E s := le_add_of_nonneg_left (rpow_nonneg (abs_nonneg _) p)
      dsimp only [K]; gcongr)
    ⟨min_le_left _ _, le_max_left _ _⟩ (by simp [E, hwa, hw'a, Real.zero_rpow hp0.ne'])
    t ⟨min_le_right _ _, le_max_right _ _⟩
  have h1 := le_antisymm (by linarith [rpow_nonneg (abs_nonneg (deriv w t)) p, hE0])
    (rpow_nonneg (abs_nonneg (α * w t)) p)
  have h2 := le_antisymm (by linarith [rpow_nonneg (abs_nonneg (α * w t)) p, hE0])
    (rpow_nonneg (abs_nonneg (deriv w t)) p)
  have hz1 : α * w t = 0 := abs_eq_zero.mp ((rpow_eq_zero (abs_nonneg _) hp0.ne').mp h1)
  exact ⟨(mul_eq_zero.mp hz1).resolve_left hα.ne',
    abs_eq_zero.mp ((rpow_eq_zero (abs_nonneg _) hp0.ne').mp h2)⟩

end PruferCorrespondence

/-! ### Section 3: Global Existence, Uniqueness, and Continuous Dependence -/

section GlobalExistence

/-- **Uniqueness of $p$-Prüfer phase solutions on `OrdConnected` intervals.** -/
theorem eqOn_of_isPPruferPhaseSolOn {p α : ℝ} (hp : 1 < p) {T : ℝ → ℝ} {I : Set ℝ}
    (hI_ord : I.OrdConnected) (hT : ContinuousOn T I) {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IsPPruferPhaseSolOn p α T I φ₁) (h₂ : IsPPruferPhaseSolOn p α T I φ₂)
    {a : ℝ} (ha : a ∈ I) (hinit : φ₁ a = φ₂ a) :
    EqOn φ₁ φ₂ I := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; intro t ht
  have hsub : Icc (min a t) (max a t) ⊆ I := hI_ord.uIcc_subset ha ht
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hT.mono hsub)
  let K : ℝ := max M 0 / (p - 1) * max 1 (p - 1)
  exact sub_eq_zero.mp <| TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    (f := fun s ↦ φ₁ s - φ₂ s)
    (f' := fun s ↦ pruferRhs p α T s (φ₁ s) - pruferRhs p α T s (φ₂ s)) (K := K)
    (fun s hs ↦ ((h₁ s (hsub hs)).sub (h₂ s (hsub hs))).mono hsub)
    (fun s hs ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hTs : |T s| ≤ max M 0 :=
        (by simpa [Real.norm_eq_abs] using hM s hs : |T s| ≤ M).trans (le_max_left _ _)
      have hM1 : 0 ≤ max 1 (p - 1) := le_trans zero_le_one (le_max_left _ _)
      exact (abs_pruferRhs_sub_le hp α T s (φ₁ s) (φ₂ s)).trans (by dsimp only [K]; gcongr))
    ⟨min_le_left _ _, le_max_left _ _⟩ (sub_eq_zero.mpr hinit) t
    ⟨min_le_right _ _, le_max_right _ _⟩

private lemma exists_pPruferPhase_Ici {p α : ℝ} (hp : 1 < p) {T : ℝ → ℝ} {a : ℝ}
    (hT : ContinuousOn T (Ici a)) (φ₀ : ℝ) :
    ∃ φ : ℝ → ℝ, φ a = φ₀ ∧ IsPPruferPhaseSolOn p α T (Ici a) φ := by
  have hT_sh : ContinuousOn (fun u ↦ T (a + u)) (Ici 0) :=
    hT.comp (continuous_const.add continuous_id).continuousOn fun _ hu ↦ by
      simp only [mem_Ici] at hu ⊢; linarith
  obtain ⟨Y, hY, _⟩ := existsUnique_isGlobalODESolutionIci
    (f := fun u y ↦ pruferRhs p α T (a + u) y)
    (L := fun u ↦ |T (a + u)| / (p - 1) * max 1 (p - 1))
    (((continuous_abs.comp_continuousOn hT_sh).div_const (p - 1)).mul continuousOn_const)
    (fun _ ↦ continuousOn_const.sub ((hT_sh.div_const (p - 1)).mul continuousOn_const))
    (fun u _ y₁ y₂ ↦ by
      simpa only [Real.norm_eq_abs] using abs_pruferRhs_sub_le hp α T (a + u) y₁ y₂) φ₀
  refine ⟨fun t ↦ Y (t - a), by simpa using hY.apply_zero, fun t ht ↦ ?_⟩
  have hmaps : MapsTo (fun s ↦ s - a) (Ici a) (Ici 0) := fun _ hs ↦ sub_nonneg.mpr hs
  simpa only [add_sub_cancel, mul_one, Function.comp_def, id_eq] using
    (hY.hasDerivWithinAt (sub_nonneg.mpr ht)).comp t
      ((hasDerivAt_id t).sub_const a).hasDerivWithinAt hmaps

private lemma exists_pPruferPhase_Iic {p α : ℝ} (hp : 1 < p) {T : ℝ → ℝ} {a : ℝ}
    (hT : ContinuousOn T (Iic a)) (φ₀ : ℝ) :
    ∃ φ : ℝ → ℝ, φ a = φ₀ ∧ IsPPruferPhaseSolOn p α T (Iic a) φ := by
  have hT_neg : ContinuousOn (fun s ↦ -T (-s)) (Ici (-a)) :=
    (hT.comp continuous_neg.continuousOn fun _ hs ↦ neg_le.mp hs).neg
  obtain ⟨ψ, hψa, hψ⟩ := exists_pPruferPhase_Ici hp (α := -α) (a := -a) hT_neg φ₀
  exact ⟨fun t ↦ ψ (-t), hψa, fun t ht ↦ ((hψ (-t) (neg_le_neg ht)).comp t
    (hasDerivAt_id t).neg.hasDerivWithinAt fun _ hs ↦ neg_le_neg hs).congr_deriv
    (by simp only [pruferRhs_def, neg_neg]; ring)⟩

private lemma exists_pPruferPhase_Ico {p α : ℝ} (hp : 1 < p) {T : ℝ → ℝ} {a d : ℝ} (had : a < d)
    (hT : ContinuousOn T (Ico a d)) (φ₀ : ℝ) :
    ∃ φ : ℝ → ℝ, φ a = φ₀ ∧ IsPPruferPhaseSolOn p α T (Ico a d) φ := by
  have hd_pos : 0 < d - a := sub_pos.mpr had
  let τ : ℝ → ℝ := fun u ↦ d - (d - a) * exp (-u)
  have hTτ : ContinuousOn (fun u ↦ T (τ u)) (Ici 0) :=
    hT.comp (by fun_prop : Continuous τ).continuousOn fun u hu ↦
      ⟨by dsimp [τ]; nlinarith [exp_le_one_iff.mpr (neg_nonpos.mpr hu)],
       by dsimp [τ]; nlinarith [exp_pos (-u)]⟩
  obtain ⟨Y, hY, _⟩ := existsUnique_isGlobalODESolutionIci
    (f := fun u y ↦ (d - a) * exp (-u) * pruferRhs p α T (τ u) y)
    (L := fun u ↦ (d - a) * exp (-u) * (|T (τ u)| / (p - 1) * max 1 (p - 1)))
    (((continuous_const.mul (continuous_exp.comp continuous_neg)).continuousOn).mul
      (((continuous_abs.comp_continuousOn hTτ).div_const (p - 1)).mul continuousOn_const))
    (fun _ ↦ ((continuous_const.mul (continuous_exp.comp continuous_neg)).continuousOn).mul
      (continuousOn_const.sub ((hTτ.div_const (p - 1)).mul continuousOn_const)))
    (fun u _ y₁ y₂ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_pos (mul_pos hd_pos (exp_pos _)), mul_assoc ((d - a) * exp (-u))]
      exact mul_le_mul_of_nonneg_left (abs_pruferRhs_sub_le hp α T (τ u) y₁ y₂)
        (mul_pos hd_pos (exp_pos (-u))).le) φ₀
  let σ : ℝ → ℝ := fun t ↦ -log ((d - t) / (d - a))
  have hσ_maps : MapsTo σ (Ico a d) (Ici 0) := fun t ht ↦ neg_nonneg.mpr
    (log_nonpos (div_pos (sub_pos.mpr ht.2) hd_pos).le
      ((div_le_one hd_pos).mpr (by linarith [ht.1])))
  refine ⟨fun t ↦ Y (σ t), by simp [σ, div_self hd_pos.ne', hY.apply_zero], fun t ht ↦ ?_⟩
  have hdt : 0 < d - t := sub_pos.mpr ht.2; have hq : 0 < (d - t) / (d - a) := div_pos hdt hd_pos
  have hlin : HasDerivAt (fun s ↦ (d - s) / (d - a)) (-1 / (d - a)) t :=
    (((hasDerivAt_const t d).sub (hasDerivAt_id t)).div_const (d - a)).congr_deriv (by ring)
  have hσ_d : HasDerivAt σ (d - t)⁻¹ t :=
    (hlin.log hq.ne').neg.congr_deriv (by field_simp [hdt.ne', hd_pos.ne'])
  refine ((hY.hasDerivWithinAt (hσ_maps ht)).comp t hσ_d.hasDerivWithinAt hσ_maps).congr_deriv ?_
  rw [show τ (σ t) = t by simp [τ, σ, exp_log hq, mul_div_cancel₀ _ hd_pos.ne'],
    show (d - a) * exp (-σ t) = d - t by simp [σ, exp_log hq, mul_div_cancel₀ _ hd_pos.ne']]
  field_simp [hdt.ne']

private lemma exists_pPruferPhase_Ioc {p α : ℝ} (hp : 1 < p) {T : ℝ → ℝ} {c a : ℝ} (hca : c < a)
    (hT : ContinuousOn T (Ioc c a)) (φ₀ : ℝ) :
    ∃ φ : ℝ → ℝ, φ a = φ₀ ∧ IsPPruferPhaseSolOn p α T (Ioc c a) φ := by
  have hT_neg : ContinuousOn (fun s ↦ -T (-s)) (Ico (-a) (-c)) :=
    (hT.comp continuous_neg.continuousOn fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩).neg
  obtain ⟨ψ, hψa, hψ⟩ := exists_pPruferPhase_Ico hp (α := -α) (neg_lt_neg hca) hT_neg φ₀
  refine ⟨fun t ↦ ψ (-t), hψa, fun t ht ↦ ?_⟩
  have hmaps : MapsTo (fun s ↦ -s) (Ioc c a) (Ico (-a) (-c)) := fun _ hs ↦
    ⟨neg_le_neg hs.2, neg_lt_neg hs.1⟩
  exact ((hψ (-t) (hmaps ht)).comp t (hasDerivAt_id t).neg.hasDerivWithinAt hmaps).congr_deriv
    (by simp only [pruferRhs_def, neg_neg]; ring)

private lemma glue_pPruferPhase {p α : ℝ} {T φL φR : ℝ → ℝ} {I : Set ℝ} {a φ₀ : ℝ}
    (hI : IsOpen I) (ha : a ∈ I) (hLa : φL a = φ₀) (hRa : φR a = φ₀)
    (hL : IsPPruferPhaseSolOn p α T (I ∩ Iic a) φL)
    (hR : IsPPruferPhaseSolOn p α T (I ∩ Ici a) φR) :
    let φ : ℝ → ℝ := fun t ↦ if t ≤ a then φL t else φR t
    φ a = φ₀ ∧ IsPPruferPhaseSol p α T I φ := by
  intro φ; refine ⟨by simp [φ, hLa], fun t ht ↦ ?_⟩
  rcases lt_trichotomy t a with hlt | rfl | hgt
  · simpa only [φ, hlt.le, ↓reduceIte] using
      ((hL t ⟨ht, hlt.le⟩).hasDerivAt (Filter.inter_mem (hI.mem_nhds ht)
        (mem_of_superset (Iio_mem_nhds hlt) Iio_subset_Iic_self))).congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds hlt] with s hs; simp [hs.le])
  · have hleft : HasDerivWithinAt φ (pruferRhs p α T t φ₀) (Iic t) t :=
      ((show HasDerivWithinAt φL (pruferRhs p α T t φ₀) (I ∩ Iic t) t by
          simpa only [hLa] using hL t ⟨ha, le_rfl⟩).mono_of_mem_nhdsWithin
        (by rw [inter_comm]; exact inter_mem_nhdsWithin (Iic t) (hI.mem_nhds ha))).congr
        (fun s hs ↦ by simp [φ, mem_Iic.mp hs]) (by simp [φ])
    have hright : HasDerivWithinAt φ (pruferRhs p α T t φ₀) (Ici t) t :=
      ((show HasDerivWithinAt φR (pruferRhs p α T t φ₀) (I ∩ Ici t) t by
          simpa only [hRa] using hR t ⟨ha, le_rfl⟩).mono_of_mem_nhdsWithin
        (by rw [inter_comm]; exact inter_mem_nhdsWithin (Ici t) (hI.mem_nhds ha))).congr
        (fun s hs ↦ by rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | h <;>
          [simp [φ, hLa, hRa]; simp [φ, h.not_ge]]) (by simp [φ, hLa, hRa])
    simpa only [φ, le_refl, ↓reduceIte, hLa, Iic_union_Ici, hasDerivWithinAt_univ] using
      hleft.union hright
  · simpa only [φ, hgt.not_ge, ↓reduceIte] using
      ((hR t ⟨ht, hgt.le⟩).hasDerivAt (Filter.inter_mem (hI.mem_nhds ht)
        (mem_of_superset (Ioi_mem_nhds hgt) Ioi_subset_Ici_self))).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [hs.not_ge])

/-- **Global existence and uniqueness of $p$-Prüfer phase solutions on `(c, d)`.** -/
theorem existsUnique_pPruferPhase_Ioo {p α c d a : ℝ} (hp : 1 < p) {T : ℝ → ℝ}
    (ha : a ∈ Ioo c d) (hT : ContinuousOn T (Ioo c d)) (φ₀ : ℝ) :
    ∃ φ : ℝ → ℝ, φ a = φ₀ ∧ IsPPruferPhaseSol p α T (Ioo c d) φ ∧
      ∀ ψ : ℝ → ℝ, ψ a = φ₀ → IsPPruferPhaseSol p α T (Ioo c d) ψ → EqOn ψ φ (Ioo c d) := by
  obtain ⟨φL, hLa, hL⟩ := exists_pPruferPhase_Ioc hp (α := α) ha.1
    (hT.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ha.2⟩) φ₀
  obtain ⟨φR, hRa, hR⟩ := exists_pPruferPhase_Ico hp (α := α) ha.2
    (hT.mono fun _ hs ↦ ⟨ha.1.trans_le hs.1, hs.2⟩) φ₀
  obtain ⟨hφa, hφ⟩ := glue_pPruferPhase isOpen_Ioo ha hLa hRa
    (hL.mono fun _ hs ↦ ⟨hs.1.1, hs.2⟩) (hR.mono fun _ hs ↦ ⟨hs.2, hs.1.2⟩)
  exact ⟨_, hφa, hφ, fun ψ hψa hψ ↦ eqOn_of_isPPruferPhaseSolOn hp ordConnected_Ioo hT
    hψ.isPPruferPhaseSolOn hφ.isPPruferPhaseSolOn ha (hψa.trans hφa.symm)⟩

/-- **Global existence and uniqueness of $p$-Prüfer phase solutions on `(c, ∞)`.** -/
theorem existsUnique_pPruferPhase_Ioi {p α c a : ℝ} (hp : 1 < p) {T : ℝ → ℝ}
    (ha : a ∈ Ioi c) (hT : ContinuousOn T (Ioi c)) (φ₀ : ℝ) :
    ∃ φ : ℝ → ℝ, φ a = φ₀ ∧ IsPPruferPhaseSol p α T (Ioi c) φ ∧
      ∀ ψ : ℝ → ℝ, ψ a = φ₀ → IsPPruferPhaseSol p α T (Ioi c) ψ → EqOn ψ φ (Ioi c) := by
  obtain ⟨φL, hLa, hL⟩ := exists_pPruferPhase_Ioc hp (α := α) ha (hT.mono fun _ hs ↦ hs.1) φ₀
  obtain ⟨φR, hRa, hR⟩ := exists_pPruferPhase_Ici hp (α := α)
    (hT.mono fun _ hs ↦ ha.trans_le hs) φ₀
  obtain ⟨hφa, hφ⟩ := glue_pPruferPhase isOpen_Ioi ha hLa hRa
    (hL.mono fun _ hs ↦ ⟨hs.1, hs.2⟩) (hR.mono fun _ hs ↦ hs.2)
  exact ⟨_, hφa, hφ, fun ψ hψa hψ ↦ eqOn_of_isPPruferPhaseSolOn hp ordConnected_Ioi hT
    hψ.isPPruferPhaseSolOn hφ.isPPruferPhaseSolOn ha (hψa.trans hφa.symm)⟩

/-- **Global existence and uniqueness of $p$-Prüfer phase solutions on `ℝ`.** -/
theorem existsUnique_pPruferPhase_univ {p α a : ℝ} (hp : 1 < p) {T : ℝ → ℝ}
    (hT : Continuous T) (φ₀ : ℝ) :
    ∃ φ : ℝ → ℝ, φ a = φ₀ ∧ IsPPruferPhaseSol p α T univ φ ∧
      ∀ ψ : ℝ → ℝ, ψ a = φ₀ → IsPPruferPhaseSol p α T univ ψ → ψ = φ := by
  obtain ⟨φL, hLa, hL⟩ := exists_pPruferPhase_Iic hp (α := α) hT.continuousOn φ₀
  obtain ⟨φR, hRa, hR⟩ := exists_pPruferPhase_Ici hp (α := α) hT.continuousOn φ₀
  obtain ⟨hφa, hφ⟩ := glue_pPruferPhase isOpen_univ (mem_univ a) hLa hRa
    (hL.mono fun _ hs ↦ hs.2) (hR.mono fun _ hs ↦ hs.2)
  exact ⟨_, hφa, hφ, fun ψ hψa hψ ↦ funext fun t ↦ eqOn_of_isPPruferPhaseSolOn hp ordConnected_univ
    hT.continuousOn hψ.isPPruferPhaseSolOn hφ.isPPruferPhaseSolOn (mem_univ a)
    (hψa.trans hφa.symm) (mem_univ t)⟩

private lemma halfLinearAmp_props {p α lam : ℝ} (hp : 1 < p) (hα : 0 < α)
    (hlam : (p - 1) * α ^ p = lam) {T w : ℝ → ℝ} {I : Set ℝ}
    (hw : IsHalfLinearSol p lam T I w) (hE : ∀ t ∈ I, 0 < |α * w t| ^ p + |deriv w t| ^ p) :
    let e : ℝ → ℝ := fun t ↦ (|α * w t| ^ p + |deriv w t| ^ p) ^ (1 / p)
    let u : ℝ → ℝ := fun t ↦ α * w t / e t; let v : ℝ → ℝ := fun t ↦ deriv w t / e t
    (∀ t ∈ I, 0 < e t) ∧ (∀ t ∈ I, |u t| ^ p + |v t| ^ p = 1) ∧
    (∀ t ∈ I, HasDerivAt e (T t / (p - 1) * |v t| ^ p * e t) t) ∧
    (∀ t ∈ I, HasDerivAt u (v t * (α - T t / (p - 1) * (signedPower p (v t) * u t))) t) := by
  intro e u v
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have he_pos : ∀ t ∈ I, 0 < e t := fun t ht ↦ rpow_pos_of_pos (hE t ht) _
  have he_p : ∀ t ∈ I, (e t) ^ p = |α * w t| ^ p + |deriv w t| ^ p := fun t ht ↦ by
    dsimp [e]; rw [← rpow_mul (hE t ht).le, one_div_mul_cancel hp0.ne', rpow_one]
  have he_d : ∀ t ∈ I, HasDerivAt e (T t / (p - 1) * |v t| ^ p * e t) t := fun t ht ↦ by
    have h1 : HasDerivAt e (1 / p * (|α * w t| ^ p + |deriv w t| ^ p) ^ (1 / p - 1) *
        (p / (p - 1) * T t * |deriv w t| ^ p)) t := by
      simpa only [Function.comp_def] using
        (hasDerivAt_rpow_const (p := 1 / p) (Or.inl (hE t ht).ne')).comp t
          (hasDerivAt_halfLinearEnergy hp hα hlam hw ht)
    refine h1.congr_deriv ?_
    rw [show (|α * w t| ^ p + |deriv w t| ^ p) ^ (1 / p - 1) = e t / (e t) ^ p by
        rw [he_p t ht, rpow_sub (hE t ht), rpow_one],
      show |v t| ^ p = |deriv w t| ^ p / (e t) ^ p by
        dsimp [v]; rw [abs_div, abs_of_pos (he_pos t ht), div_rpow (abs_nonneg _) (he_pos t ht).le]]
    field_simp [hp0.ne', hp1.ne', (rpow_pos_of_pos (he_pos t ht) p).ne']
  refine ⟨he_pos, fun t ht ↦ ?_, he_d, fun t ht ↦ ?_⟩
  · dsimp [u, v]
    rw [abs_div, abs_div, abs_of_pos (he_pos t ht), div_rpow (abs_nonneg _) (he_pos t ht).le,
      div_rpow (abs_nonneg _) (he_pos t ht).le, ← add_div, he_p t ht, div_self (hE t ht).ne']
  · refine (((hw t ht).1.const_mul α).div (he_d t ht) (he_pos t ht).ne').congr_deriv ?_
    have het0 : e t ≠ 0 := (he_pos t ht).ne'; dsimp [u, v]
    rw [show (α * deriv w t * e t - α * w t * (T t / (p - 1) * |v t| ^ p * e t)) / (e t) ^ 2 =
        (deriv w t / e t) * α - (α * w t / e t) * (T t / (p - 1) * |v t| ^ p) by
          field_simp [het0], ← signedPower_mul_self hp (v t)]
    dsimp [u, v]; ring

private lemma isOpen_prufer_agree_pos {p α lam : ℝ} (hp : 1 < p) (hα : 0 < α)
    (hlam : (p - 1) * α ^ p = lam) {T w φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hT : ContinuousOn T I) (hw : IsHalfLinearSol p lam T I w)
    (hφ : IsPPruferPhaseSol p α T I φ) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hE_pos : ∀ t ∈ I, 0 < |α * w t| ^ p + |deriv w t| ^ p)
    (hag : α * w t₀ / (|α * w t₀| ^ p + |deriv w t₀| ^ p) ^ (1 / p) = sinP p (φ t₀) ∧
      deriv w t₀ / (|α * w t₀| ^ p + |deriv w t₀| ^ p) ^ (1 / p) = cosP p (φ t₀))
    (hcase : 0 < deriv w t₀ / (|α * w t₀| ^ p + |deriv w t₀| ^ p) ^ (1 / p) ∨
      (deriv w t₀ / (|α * w t₀| ^ p + |deriv w t₀| ^ p) ^ (1 / p) = 0 ∧
        α * w t₀ / (|α * w t₀| ^ p + |deriv w t₀| ^ p) ^ (1 / p) = 1)) :
    let e : ℝ → ℝ := fun t ↦ (|α * w t| ^ p + |deriv w t| ^ p) ^ (1 / p)
    ∃ δ > 0, Ioo (t₀ - δ) (t₀ + δ) ⊆
      {t ∈ I | α * w t / e t = sinP p (φ t) ∧ deriv w t / e t = cosP p (φ t)} := by
  intro e; let u : ℝ → ℝ := fun t ↦ α * w t / e t; let v : ℝ → ℝ := fun t ↦ deriv w t / e t
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨he_pos, huv_pyth, he_d, hu_d⟩ := halfLinearAmp_props hp hα hlam hw hE_pos
  have hu_le : ∀ t ∈ I, |u t| ≤ 1 := fun t ht ↦ by
    by_contra hgt; push Not at hgt
    linarith [rpow_lt_rpow zero_le_one hgt hp0, one_rpow p, huv_pyth t ht,
      rpow_nonneg (abs_nonneg (v t)) p]
  have hv_c : ContinuousOn v I := (hw.continuousOn_deriv hp).div
    (fun t ht ↦ (he_d t ht).continuousAt.continuousWithinAt) (fun t ht ↦ (he_pos t ht).ne')
  have hu_c : ContinuousOn u I := fun t ht ↦ (hu_d t ht).continuousAt.continuousWithinAt
  have hbr : ∀ {t : ℝ}, t ∈ I → v t ≠ 0 →
      sinP p (arcsinP p (u t)) = u t ∧ cosP p (arcsinP p (u t)) = |v t| ∧
        HasDerivAt (fun s ↦ arcsinP p (u s))
          (|v t|⁻¹ * (v t * (α - T t / (p - 1) * (signedPower p (v t) * u t)))) t := by
    intro t ht hvt
    have hu_lt : |u t| < 1 := by
      by_contra hge; push Not at hge
      linarith [rpow_le_rpow zero_le_one hge hp0.le, one_rpow p, huv_pyth t ht,
        rpow_pos_of_pos (abs_pos.mpr hvt) p]
    have hs0 : sinP p (arcsinP p (u t)) = u t := sinP_arcsinP hp (abs_le.mp (hu_le t ht))
    have hc_pos : 0 < cosP p (arcsinP p (u t)) := cosP_pos_of_mem_Ioo hp
      ⟨by rw [← arcsinP_neg_one hp]; exact strictMonoOn_arcsinP hp (by norm_num)
            (abs_le.mp (hu_le t ht)) (abs_lt.mp hu_lt).1,
       by rw [← arcsinP_one hp]; exact strictMonoOn_arcsinP hp (abs_le.mp (hu_le t ht))
            (by norm_num) (abs_lt.mp hu_lt).2⟩
    have hc : cosP p (arcsinP p (u t)) = |v t| := by
      have hcp : (cosP p (arcsinP p (u t))) ^ p = |v t| ^ p := by
        have h1 := abs_sinP_rpow_add_abs_cosP_rpow hp (arcsinP p (u t))
        rw [hs0, abs_of_pos hc_pos] at h1; linarith [huv_pyth t ht]
      simpa only [← rpow_mul hc_pos.le, ← rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne',
        rpow_one] using congrArg (· ^ (1 / p)) hcp
    exact ⟨hs0, hc, ((hasDerivAt_arcsinP hp (abs_lt.mp hu_lt)).comp t (hu_d t ht)).congr_deriv
      (by rw [show 1 - |u t| ^ p = |v t| ^ p by linarith [huv_pyth t ht],
        ← rpow_mul (abs_nonneg _), show p * -(1 / p) = -1 by field_simp [hp0.ne'], rpow_neg_one])⟩
  have hpos_b : ∀ {t : ℝ}, t ∈ I → 0 < v t → u t = sinP p (arcsinP p (u t)) ∧
      v t = cosP p (arcsinP p (u t)) ∧
      HasDerivAt (fun s ↦ arcsinP p (u s)) (pruferRhs p α T t (arcsinP p (u t))) t := by
    intro t ht hvt; obtain ⟨hs, hc, hd⟩ := hbr ht hvt.ne'; rw [abs_of_pos hvt] at hc hd
    exact ⟨hs.symm, hc.symm, hd.congr_deriv (by rw [pruferRhs_def, hs, hc]; field_simp [hvt.ne'])⟩
  have hneg_b : ∀ {t : ℝ}, t ∈ I → v t < 0 → u t = sinP p (piP p - arcsinP p (u t)) ∧
      v t = cosP p (piP p - arcsinP p (u t)) ∧
      HasDerivAt (fun s ↦ piP p - arcsinP p (u s))
        (pruferRhs p α T t (piP p - arcsinP p (u t))) t := by
    intro t ht hvt; obtain ⟨hs, hc, hd⟩ := hbr ht hvt.ne; rw [abs_of_neg hvt] at hc hd
    have hs' : sinP p (piP p - arcsinP p (u t)) = u t := by rw [sinP_piP_sub hp, hs]
    have hc' : cosP p (piP p - arcsinP p (u t)) = v t := by rw [cosP_piP_sub hp, hc, neg_neg]
    exact ⟨hs'.symm, hc'.symm, ((hasDerivAt_const t (piP p)).sub hd).congr_deriv
      (by rw [pruferRhs_def, hs', hc']; field_simp [hvt.ne]; ring)⟩
  have hlift : ∃ δ > 0, Icc (t₀ - δ) (t₀ + δ) ⊆ I ∧ ∃ θ : ℝ → ℝ,
      ContinuousOn θ (Icc (t₀ - δ) (t₀ + δ)) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), u t = sinP p (θ t) ∧ v t = cosP p (θ t)) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), t ≠ t₀ → HasDerivAt θ (pruferRhs p α T t (θ t)) t) := by
    rcases hcase with hpos | ⟨hv0, hu1⟩
    · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp <| Filter.inter_mem
        (hI_open.mem_nhds ht₀) ((hv_c.continuousAt (hI_open.mem_nhds ht₀)).eventually
          (lt_mem_nhds hpos))
      have hm : ∀ t ∈ Icc (t₀ - r / 2) (t₀ + r / 2), t ∈ I ∧ 0 < v t := fun t ht ↦ hball (y := t)
        (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact ⟨r / 2, half_pos hr, fun t ht ↦ (hm t ht).1, fun s ↦ arcsinP p (u s),
        (continuousOn_arcsinP hp).comp (hu_c.mono fun t ht ↦ (hm t ht).1)
          (fun t ht ↦ abs_le.mp (hu_le t (hm t ht).1)),
        fun t ht ↦ ⟨(hpos_b (hm t ht).1 (hm t ht).2).1, (hpos_b (hm t ht).1 (hm t ht).2).2.1⟩,
        fun t ht _ ↦ (hpos_b (hm t (Ioo_subset_Icc_self ht)).1
          (hm t (Ioo_subset_Icc_self ht)).2).2.2⟩
    · change v t₀ = 0 at hv0; change u t₀ = 1 at hu1
      have hsp_v : HasDerivAt (fun s ↦ signedPower p (v s)) (-(p - 1) * α) t₀ := by
        have he_pow : HasDerivAt (fun s ↦ (e s) ^ (p - 1))
            ((p - 1) * (e t₀) ^ (p - 1 - 1) * (T t₀ / (p - 1) * |v t₀| ^ p * e t₀)) t₀ := by
          simpa only [Function.comp_def] using
            (hasDerivAt_rpow_const (p := p - 1) (Or.inl (he_pos t₀ ht₀).ne')).comp t₀ (he_d t₀ ht₀)
        refine (((hw t₀ ht₀).2.div he_pow
          (rpow_pos_of_pos (he_pos t₀ ht₀) (p - 1)).ne').congr_of_eventuallyEq (by
            filter_upwards [hI_open.mem_nhds ht₀] with s hs
            dsimp [v]; rw [div_eq_mul_inv, signedPower_mul,
              signedPower_of_nonneg hp (inv_pos.mpr (he_pos s hs)).le, inv_rpow (he_pos s hs).le,
              ← div_eq_mul_inv])).congr_deriv ?_
        have hdw0 : deriv w t₀ = 0 := (div_eq_zero_iff.mp hv0).resolve_right (he_pos t₀ ht₀).ne'
        have hwt₀ : w t₀ = e t₀ / α :=
          (eq_div_iff hα.ne').mpr (by linarith [(div_eq_one_iff_eq (he_pos t₀ ht₀).ne').mp hu1])
        have hsp_w : signedPower p (w t₀) = (e t₀) ^ (p - 1) / α ^ (p - 1) := by
          rw [hwt₀, signedPower_of_nonneg hp (div_pos (he_pos t₀ ht₀) hα).le,
            div_rpow (he_pos t₀ ht₀).le hα.le]
        rw [hdw0, signedPower_zero, mul_zero, zero_sub, zero_mul, sub_zero, hsp_w, ← hlam,
          show α ^ p = α ^ (p - 1) * α by rw [← rpow_add_one hα.ne']; congr 1; ring]
        field_simp [(rpow_pos_of_pos (he_pos t₀ ht₀) (p - 1)).ne',
          (rpow_pos_of_pos hα (p - 1)).ne']
        rw [div_self (rpow_pos_of_pos (he_pos t₀ ht₀) (p - 1)).ne']
      have hslope : Tendsto (fun t ↦ signedPower p (v t) / (t - t₀)) (𝓝[≠] t₀)
          (𝓝 (-(p - 1) * α)) := hsp_v.tendsto_slope.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t _
        simp [slope_def_field, hv0, signedPower_zero])
      have hev_sign : ∀ᶠ t in 𝓝[≠] t₀, signedPower p (v t) / (t - t₀) < 0 :=
        hslope.eventually (gt_mem_nhds (by nlinarith [mul_pos hp1 hα]))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_sign
      obtain ⟨δ₁, hδ₁, hsubI⟩ := Metric.isOpen_iff.mp hI_open t₀ ht₀
      obtain ⟨δ₂, hδ₂, hsign⟩ := hev_sign
      let δ := min δ₁ δ₂ / 2; have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
      have hδ1 : δ < δ₁ := by dsimp [δ]; linarith [min_le_left δ₁ δ₂]
      have hδ2 : δ < δ₂ := by dsimp [δ]; linarith [min_le_right δ₁ δ₂]
      have hdist : ∀ {r t : ℝ}, δ < r → t ∈ Icc (t₀ - δ) (t₀ + δ) → dist t t₀ < r :=
        fun hr ht ↦ by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsub : Icc (t₀ - δ) (t₀ + δ) ⊆ I := fun t ht ↦ hsubI (hdist hδ1 ht)
      have hv_sign : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), (t < t₀ → 0 < v t) ∧ (t₀ < t → v t < 0) :=
        fun t ht ↦ ⟨fun hlt ↦ by
          have hq := hsign (hdist hδ2 ht) (mem_compl_singleton_iff.mpr hlt.ne)
          have hsp_p : 0 < signedPower p (v t) := by
            by_contra hle; push Not at hle; linarith [div_nonneg_of_nonpos hle (sub_neg.mpr hlt).le]
          exact lt_of_le_of_ne ((signedPower_nonneg_iff p _).mp hsp_p.le)
            (fun h ↦ by rw [← h, signedPower_zero] at hsp_p; exact lt_irrefl 0 hsp_p),
         fun hgt ↦ by
          have hq := hsign (hdist hδ2 ht) (mem_compl_singleton_iff.mpr hgt.ne')
          have hsp_n : signedPower p (v t) < 0 := by
            by_contra hge; push Not at hge; linarith [div_nonneg hge (sub_pos.mpr hgt).le]
          by_contra hge; push Not at hge; linarith [(signedPower_nonneg_iff p _).mpr hge]⟩
      let θ : ℝ → ℝ := fun t ↦ if t ≤ t₀ then arcsinP p (u t) else piP p - arcsinP p (u t)
      have h1 : ContinuousOn (fun s ↦ arcsinP p (u s)) (Icc (t₀ - δ) (t₀ + δ)) :=
        (continuousOn_arcsinP hp).comp (hu_c.mono hsub) (fun s hs ↦ abs_le.mp (hu_le s (hsub hs)))
      have hθ_c : ContinuousOn θ (Icc (t₀ - δ) (t₀ + δ)) := by
        rw [← Icc_union_Icc_eq_Icc (b := t₀) (by linarith) (by linarith)]
        refine ((h1.mono (Icc_subset_Icc_right (by linarith))).congr
          (fun s hs ↦ by simp [θ, hs.2])).union_of_isClosed
          ((((continuousOn_const (c := piP p)).sub h1).mono
            (Icc_subset_Icc_left (by linarith))).congr fun s hs ↦ by
              rcases eq_or_lt_of_le hs.1 with rfl | hgt
              · simp [θ, hu1, arcsinP_one hp]; ring
              · simp [θ, hgt.not_ge]) isClosed_Icc isClosed_Icc
      refine ⟨δ, hδ, hsub, θ, hθ_c, fun t ht ↦ ?_, fun t ht hne ↦ ?_⟩
      · rcases lt_trichotomy t t₀ with hlt | rfl | hgt
        · obtain ⟨hs, hc, _⟩ := hpos_b (hsub ht) ((hv_sign t ht).1 hlt)
          simp only [θ, hlt.le, ↓reduceIte]; exact ⟨hs, hc⟩
        · simp [θ, hu1, arcsinP_one hp, sinP_piP_div_two hp, cosP_piP_div_two hp, hv0]
        · obtain ⟨hs, hc, _⟩ := hneg_b (hsub ht) ((hv_sign t ht).2 hgt)
          simp only [θ, hgt.not_ge, ↓reduceIte]; exact ⟨hs, hc⟩
      · have htc := Ioo_subset_Icc_self ht
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simpa only [θ, hlt.le, ↓reduceIte] using
            (hpos_b (hsub htc) ((hv_sign t htc).1 hlt)).2.2.congr_of_eventuallyEq
              (by filter_upwards [Iio_mem_nhds hlt] with s hs; simp [hs.le])
        · simpa only [θ, hgt.not_ge, ↓reduceIte] using
            (hneg_b (hsub htc) ((hv_sign t htc).2 hgt)).2.2.congr_of_eventuallyEq
              (by filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [hs.not_ge])
  obtain ⟨δ, hδ, hsub, θ, hθc, hθuv, hθd⟩ := hlift
  have ht₀_m : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨k, hk⟩ := exists_int_two_piP_of_sinP_cosP_eq hp
    ((hθuv t₀ ht₀_m).1.symm.trans hag.1) ((hθuv t₀ ht₀_m).2.symm.trans hag.2)
  let θ' : ℝ → ℝ := fun t ↦ θ t + (-k : ℤ) * (2 * piP p)
  have hθ'0 : θ' t₀ - φ t₀ = 0 := by dsimp [θ']; push_cast; linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hT.mono hsub)
  let K : ℝ := max M 0 / (p - 1) * max 1 (p - 1)
  have hθ'd : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), t ≠ t₀ →
      HasDerivAt (fun s ↦ θ' s - φ s) (pruferRhs p α T t (θ' t) - pruferRhs p α T t (φ t)) t := by
    intro t ht hne
    have hper : pruferRhs p α T t (θ' t) = pruferRhs p α T t (θ t) := by
      simp only [θ', pruferRhs_def]
      rw [show θ t + ((-k : ℤ) : ℝ) * (2 * piP p) = θ t + ((-2 * k : ℤ) : ℝ) * piP p by
        push_cast; ring, periodic_add_int (f := fun x ↦ signedPower p (cosP p x) * sinP p x)
        (signedPower_cosP_mul_sinP_add_piP hp) (θ t) (-2 * k)]
    rw [hper]; exact ((hθd t ht hne).add_const _).sub (hφ t (hsub (Ioo_subset_Icc_self ht)))
  have hbd : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      ‖pruferRhs p α T t (θ' t) - pruferRhs p α T t (φ t)‖ ≤ K * ‖θ' t - φ t‖ + 0 := by
    intro t ht; rw [add_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    have hTs : |T t| ≤ max M 0 :=
      (by simpa [Real.norm_eq_abs] using hM t ht : |T t| ≤ M).trans (le_max_left _ _)
    have hM1 : 0 ≤ max 1 (p - 1) := le_trans zero_le_one (le_max_left _ _)
    exact (abs_pruferRhs_sub_le hp α T t (θ' t) (φ t)).trans (by dsimp only [K]; gcongr)
  have hdc : ContinuousOn (fun s ↦ θ' s - φ s) (Icc (t₀ - δ) (t₀ + δ)) :=
    (hθc.add continuousOn_const).sub (hφ.mono hsub).isPPruferPhaseSolOn.continuousOn
  have hθ'_eq : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), θ' t = φ t := fun t ht ↦ by
    have hgr : ∀ {a' b' : ℝ}, t₀ ∈ Icc a' b' → Icc a' b' ⊆ Icc (t₀ - δ) (t₀ + δ) →
        Ioo a' b' ⊆ Ioo (t₀ - δ) (t₀ + δ) → (∀ s ∈ Ioo a' b', s ≠ t₀) → t ∈ Icc a' b' →
        θ' t = φ t := fun h0 hsub' hIoo hne ht' ↦ by
      have h := TauCeti.norm_le_gronwallBound_of_norm_deriv_le h0 (hdc.mono hsub')
        (fun s hs ↦ hθ'd s (hIoo hs) (hne s hs)) (by rw [hθ'0, norm_zero])
        (fun s hs ↦ hbd s (hsub' (Ioo_subset_Icc_self hs))) t ht'
      rw [gronwallBound_ε0_δ0, norm_le_zero_iff] at h; exact sub_eq_zero.mp h
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact hgr ⟨by linarith, le_rfl⟩ (Icc_subset_Icc_right (by linarith))
        (Ioo_subset_Ioo_right (by linarith)) (fun _ hs ↦ hs.2.ne) ⟨ht.1.le, hlt.le⟩
    · exact sub_eq_zero.mp hθ'0
    · exact hgr ⟨le_rfl, by linarith⟩ (Icc_subset_Icc_left (by linarith))
        (Ioo_subset_Ioo_left (by linarith)) (fun _ hs ↦ hs.1.ne') ⟨hgt.le, ht.2.le⟩
  refine ⟨δ, hδ, fun t ht ↦ ⟨hsub (Ioo_subset_Icc_self ht), ?_, ?_⟩⟩
  · rw [← hθ'_eq t ht, show θ' t = θ t + (-k : ℤ) * (2 * piP p) from rfl,
      periodic_add_int (sinP_add_two_piP hp)]; exact (hθuv t (Ioo_subset_Icc_self ht)).1
  · rw [← hθ'_eq t ht, show θ' t = θ t + (-k : ℤ) * (2 * piP p) from rfl,
      periodic_add_int (cosP_add_two_piP hp)]; exact (hθuv t (Ioo_subset_Icc_self ht)).2

/-- **Backward $p$-Prüfer correspondence (`ODE.halfLinear_to_prufer`).** -/
theorem halfLinear_to_prufer {p α lam : ℝ} (hp : 1 < p) (hα : 0 < α)
    (hlam : (p - 1) * α ^ p = lam) {T w φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (hT : ContinuousOn T I)
    (hw : IsHalfLinearSol p lam T I w) (hφ : IsPPruferPhaseSol p α T I φ)
    {a : ℝ} (ha : a ∈ I) (hnontriv : (w a, deriv w a) ≠ (0, 0))
    (hinit_w : α * w a = (|α * w a| ^ p + |deriv w a| ^ p) ^ (1 / p) * sinP p (φ a))
    (hinit_w' : deriv w a = (|α * w a| ^ p + |deriv w a| ^ p) ^ (1 / p) * cosP p (φ a)) :
    let e : ℝ → ℝ := fun t ↦ (|α * w t| ^ p + |deriv w t| ^ p) ^ (1 / p)
    IsPPruferAmpSol p T I φ e ∧ (∀ t ∈ I, e t = pPruferAmp p T φ a (e a) t) ∧
      (∀ t ∈ I, w t = e t / α * sinP p (φ t) ∧ deriv w t = e t * cosP p (φ t)) := by
  intro e; have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hlam_pos : 0 < lam := by rw [← hlam]; exact mul_pos hp1 (rpow_pos_of_pos hα p)
  have hE_pos : ∀ t ∈ I, 0 < |α * w t| ^ p + |deriv w t| ^ p := fun t ht ↦ by
    have hne : w t ≠ 0 ∨ deriv w t ≠ 0 := by
      by_contra h; push Not at h
      have hz := eq_zero_of_isHalfLinearSol hp hlam_pos hI_ord hT hw ht h.1 h.2 a ha
      exact hnontriv (Prod.ext hz.1 hz.2)
    rcases hne with h1 | h2
    · exact add_pos_of_pos_of_nonneg (rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero hα.ne' h1)) p)
        (rpow_nonneg (abs_nonneg _) p)
    · exact add_pos_of_nonneg_of_pos (rpow_nonneg (abs_nonneg _) p)
        (rpow_pos_of_pos (abs_pos.mpr h2) p)
  obtain ⟨he_pos, huv_pyth, he_d, _⟩ := halfLinearAmp_props hp hα hlam hw hE_pos
  let u : ℝ → ℝ := fun t ↦ α * w t / e t; let v : ℝ → ℝ := fun t ↦ deriv w t / e t
  let S : Set ℝ := {t ∈ I | u t = sinP p (φ t) ∧ v t = cosP p (φ t)}
  have haS : a ∈ S := ⟨ha, (div_eq_iff (he_pos a ha).ne').mpr (hinit_w.trans (mul_comm _ _)),
    (div_eq_iff (he_pos a ha).ne').mpr (hinit_w'.trans (mul_comm _ _))⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]; intro t₀ ht₀
    have hdn : ∀ t, deriv (-w) t = -deriv w t := fun _ ↦ deriv.neg
    have hE_neg : ∀ t ∈ I, 0 < |α * (-w) t| ^ p + |deriv (-w) t| ^ p := fun t ht ↦ by
      simpa only [Pi.neg_apply, hdn, mul_neg, abs_neg] using hE_pos t ht
    have hφ_shift : IsPPruferPhaseSol p α T I (fun t ↦ φ t + piP p) := fun t ht ↦ by
      simpa only [pruferRhs_add_piP hp] using (hφ t ht).add_const (piP p)
    have hneg_wrap : (0 < -v t₀ ∨ (-v t₀ = 0 ∧ -u t₀ = 1)) → ∃ U ⊆ S, IsOpen U ∧ t₀ ∈ U := by
      intro hc
      have hre : deriv (-w) t₀ / (|α * (-w) t₀| ^ p + |deriv (-w) t₀| ^ p) ^ (1 / p) = -v t₀ ∧
          α * (-w) t₀ / (|α * (-w) t₀| ^ p + |deriv (-w) t₀| ^ p) ^ (1 / p) = -u t₀ := by
        simp [u, v, e, hdn, neg_div]
      obtain ⟨δ, hδ, hsub⟩ := isOpen_prufer_agree_pos hp hα hlam hI_open hT hw.neg hφ_shift
        ht₀.1 hE_neg (by rw [hre.1, hre.2, sinP_add_piP hp, cosP_add_piP hp]
                         exact ⟨congrArg (-·) ht₀.2.1, congrArg (-·) ht₀.2.2⟩)
        (by rwa [hre.1, hre.2])
      refine ⟨Ioo (t₀ - δ) (t₀ + δ), fun t ht ↦ ?_, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
      have h := hsub ht
      simp only [Set.mem_ofPred_eq, Pi.neg_apply, hdn, mul_neg, abs_neg, neg_div, sinP_add_piP hp,
        cosP_add_piP hp] at h
      exact ⟨h.1, by dsimp [u, e]; linarith [h.2.1], by dsimp [v, e]; linarith [h.2.2]⟩
    rcases lt_trichotomy (v t₀) 0 with hneg | hzero | hpos
    · exact hneg_wrap (Or.inl (neg_pos.mpr hneg))
    · have hpyth : |u t₀| ^ p + |v t₀| ^ p = 1 := huv_pyth t₀ ht₀.1
      rw [hzero, abs_zero, Real.zero_rpow hp0.ne', add_zero] at hpyth
      have hu_abs : |u t₀| = 1 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [rpow_lt_rpow (abs_nonneg _) hlt hp0, one_rpow p]
        · linarith [rpow_lt_rpow zero_le_one hgt hp0, one_rpow p]
      rcases eq_or_eq_neg_of_abs_eq hu_abs with hu1 | hum1
      · obtain ⟨δ, hδ, hsub⟩ := isOpen_prufer_agree_pos hp hα hlam hI_open hT hw hφ ht₀.1 hE_pos
          ht₀.2 (Or.inr ⟨hzero, hu1⟩)
        exact ⟨Ioo (t₀ - δ) (t₀ + δ), hsub, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
      · exact hneg_wrap (Or.inr ⟨neg_eq_zero.mpr hzero, by linarith⟩)
    · obtain ⟨δ, hδ, hsub⟩ := isOpen_prufer_agree_pos hp hα hlam hI_open hT hw hφ ht₀.1 hE_pos
        ht₀.2 (Or.inl hpos)
      exact ⟨Ioo (t₀ - δ) (t₀ + δ), hsub, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
  have he_c : ContinuousOn e I := fun t ht ↦ (he_d t ht).continuousAt.continuousWithinAt
  have hφ_c : ContinuousOn φ I := hφ.isPPruferPhaseSolOn.continuousOn
  have hS_closed : IsOpen (I \ S) := by
    have hc : ContinuousOn (fun t ↦ (u t - sinP p (φ t), v t - cosP p (φ t))) I :=
      (((continuousOn_const.mul fun t ht ↦ (hw t ht).1.continuousAt.continuousWithinAt).div he_c
        (fun t ht ↦ (he_pos t ht).ne')).sub ((continuous_sinP hp).comp_continuousOn hφ_c)).prodMk
      (((hw.continuousOn_deriv hp).div he_c (fun t ht ↦ (he_pos t ht).ne')).sub
        ((continuous_cosP hp).comp_continuousOn hφ_c))
    rw [show I \ S = I ∩ (fun t ↦ (u t - sinP p (φ t), v t - cosP p (φ t))) ⁻¹'
        ({(0, 0)}ᶜ : Set (ℝ × ℝ)) by
      ext t; simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_compl_iff,
        mem_singleton_iff, Prod.mk.injEq, sub_eq_zero, S, Set.mem_ofPred_eq, not_and]; tauto]
    exact hc.isOpen_inter_preimage hI_open isClosed_singleton.isOpen_compl
  have hI_sub_S : I ⊆ S := fun t ht ↦ by
    by_contra htS
    obtain ⟨x, _, hxS, hxD⟩ := hI_ord.isPreconnected S (I \ S) hS_open hS_closed
      (fun s hs ↦ by by_cases h : s ∈ S <;> [exact Or.inl h; exact Or.inr ⟨hs, h⟩])
      ⟨a, ha, haS⟩ ⟨t, ht, ht, htS⟩
    exact hxD.2 hxS
  have he_amp : IsPPruferAmpSol p T I φ e := fun t ht ↦ ⟨he_pos t ht, (he_d t ht).congr_deriv (by
    change T t / (p - 1) * |v t| ^ p * e t = _; rw [(hI_sub_S ht).2.2])⟩
  refine ⟨he_amp, eqOn_pPruferAmp_of_isPPruferAmpSolOn hp hI_open hI_ord ha hT hφ_c he_amp,
    fun t ht ↦ ?_⟩
  have hw_eq : α * w t = e t * sinP p (φ t) :=
    ((div_eq_iff (he_pos t ht).ne').mp (hI_sub_S ht).2.1).trans (mul_comm _ _)
  exact ⟨by rw [← mul_div_right_comm, ← hw_eq, mul_div_cancel_left₀ _ hα.ne'],
    ((div_eq_iff (he_pos t ht).ne').mp (hI_sub_S ht).2.2).trans (mul_comm _ _)⟩

/-- **Cauchy uniqueness for half-linear second-order ODEs on open `OrdConnected` intervals.** -/
theorem eqOn_of_isHalfLinearSol {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam) {T : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (hT : ContinuousOn T I) {w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsHalfLinearSol p lam T I w₁) (hw₂ : IsHalfLinearSol p lam T I w₂)
    {a : ℝ} (ha : a ∈ I) (hinit_w : w₁ a = w₂ a) (hinit_w' : deriv w₁ a = deriv w₂ a) :
    EqOn w₁ w₂ I := by
  by_cases hzero : (w₁ a, deriv w₁ a) = (0, 0)
  · have h1 := Prod.mk.inj hzero; intro t ht
    rw [(eq_zero_of_isHalfLinearSol hp hlam hI_ord hT hw₁ ha h1.1 h1.2 t ht).1,
      (eq_zero_of_isHalfLinearSol hp hlam hI_ord hT hw₂ ha (hinit_w ▸ h1.1)
        (hinit_w' ▸ h1.2) t ht).1]
  · set α : ℝ := (lam / (p - 1)) ^ (1 / p)
    have hα : 0 < α := rpow_pos_of_pos (div_pos hlam (sub_pos.mpr hp)) _
    have huv_ne : (α * w₁ a, deriv w₁ a) ≠ (0, 0) := fun h ↦
      hzero (Prod.ext ((mul_eq_zero.mp (Prod.mk.inj h).1).resolve_left hα.ne') (Prod.mk.inj h).2)
    obtain ⟨e₀, _, he₀_eq, φ₀, _, hsin₀, hcos₀⟩ := exists_pPolar hp huv_ne
    intro t ht
    have hmin_I : min a t ∈ I := by
      rcases le_total a t with h | h <;> [rwa [min_eq_left h]; rwa [min_eq_right h]]
    have hmax_I : max a t ∈ I := by
      rcases le_total a t with h | h <;> [rwa [max_eq_right h]; rwa [max_eq_left h]]
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp hI_open (min a t) hmin_I
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.isOpen_iff.mp hI_open (max a t) hmax_I
    let δ := min δ₁ δ₂ / 2; have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
    have hδ1 : δ < δ₁ := by dsimp [δ]; linarith [min_le_left δ₁ δ₂]
    have hδ2 : δ < δ₂ := by dsimp [δ]; linarith [min_le_right δ₁ δ₂]
    have hsub : Ioo (min a t - δ) (max a t + δ) ⊆ I := Ioo_subset_Icc_self.trans (hI_ord.out
      (hsub₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))
      (hsub₂ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)))
    have ha_in : a ∈ Ioo (min a t - δ) (max a t + δ) :=
      ⟨by linarith [min_le_left a t], by linarith [le_max_left a t]⟩
    have ht_in : t ∈ Ioo (min a t - δ) (max a t + δ) :=
      ⟨by linarith [min_le_right a t], by linarith [le_max_right a t]⟩
    obtain ⟨φ, hφa, hφ, _⟩ := existsUnique_pPruferPhase_Ioo hp ha_in (hT.mono hsub) φ₀
    have hw₁_p := halfLinear_to_prufer hp hα (rpow_p_mul_sub_one hp hlam) isOpen_Ioo
      ordConnected_Ioo (hT.mono hsub) (hw₁.mono hsub) hφ ha_in hzero
      (by rw [hφa, ← he₀_eq]; exact hsin₀) (by rw [hφa, ← he₀_eq]; exact hcos₀)
    have hw₂_p := halfLinear_to_prufer hp hα (rpow_p_mul_sub_one hp hlam) isOpen_Ioo
      ordConnected_Ioo (hT.mono hsub) (hw₂.mono hsub) hφ ha_in (by rwa [← hinit_w, ← hinit_w'])
      (by rw [hφa, ← hinit_w, ← hinit_w', ← he₀_eq]; exact hsin₀)
      (by rw [hφa, ← hinit_w, ← hinit_w', ← he₀_eq]; exact hcos₀)
    rw [(hw₁_p.2.2 t ht_in).1, (hw₂_p.2.2 t ht_in).1, hw₁_p.2.1 t ht_in, hw₂_p.2.1 t ht_in]
    dsimp only; rw [hinit_w, hinit_w']

/-- **Two-sided Grönwall stability bound for $p$-Prüfer phase solutions on `[t₁, t₂]`.** -/
theorem pPruferPhase_dist_le_gronwall {p α₁ α₂ t₁ t₂ a M₂ δT : ℝ} (hp : 1 < p)
    {T₁ T₂ φ₁ φ₂ : ℝ → ℝ} (ha : a ∈ Icc t₁ t₂)
    (hφ₁ : IsPPruferPhaseSolOn p α₁ T₁ (Icc t₁ t₂) φ₁)
    (hφ₂ : IsPPruferPhaseSolOn p α₂ T₂ (Icc t₁ t₂) φ₂)
    (hM₂ : ∀ s ∈ Icc t₁ t₂, |T₂ s| ≤ M₂) (hδT : ∀ s ∈ Icc t₁ t₂, |T₁ s - T₂ s| ≤ δT) :
    ∀ t ∈ Icc t₁ t₂, |φ₁ t - φ₂ t| ≤ gronwallBound |φ₁ a - φ₂ a|
      (M₂ / (p - 1) * max 1 (p - 1)) (|α₁ - α₂| + δT / (p - 1)) |t - a| := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hM1 : 0 ≤ max 1 (p - 1) := le_trans zero_le_one (le_max_left _ _)
  intro t ht
  simpa only [Real.norm_eq_abs] using TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
    (f := fun s ↦ φ₁ s - φ₂ s)
    (f' := fun s ↦ pruferRhs p α₁ T₁ s (φ₁ s) - pruferRhs p α₂ T₂ s (φ₂ s))
    (K := M₂ / (p - 1) * max 1 (p - 1)) (ε := |α₁ - α₂| + δT / (p - 1))
    ha (fun s hs ↦ (hφ₁ s hs).sub (hφ₂ s hs)) (by rw [Real.norm_eq_abs])
    (fun s hs ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      set q := signedPower p (cosP p (φ₁ s)) * sinP p (φ₁ s)
      have ht1 : |(T₁ s - T₂ s) / (p - 1) * q| ≤ δT / (p - 1) := by
        rw [abs_mul, abs_div, abs_of_pos hp1]
        exact ((mul_le_mul_of_nonneg_left (abs_signedPower_cosP_mul_sinP_le_one hp _)
          (div_nonneg (abs_nonneg _) hp1.le)).trans_eq (mul_one _)).trans
            (div_le_div_of_nonneg_right (hδT s hs) hp1.le)
      have ht2 : |pruferRhs p α₂ T₂ s (φ₁ s) - pruferRhs p α₂ T₂ s (φ₂ s)| ≤
          M₂ / (p - 1) * max 1 (p - 1) * |φ₁ s - φ₂ s| :=
        (abs_pruferRhs_sub_le hp α₂ T₂ s (φ₁ s) (φ₂ s)).trans (by have := hM₂ s hs; gcongr)
      rw [show pruferRhs p α₁ T₁ s (φ₁ s) - pruferRhs p α₂ T₂ s (φ₂ s) =
          (α₁ - α₂) - (T₁ s - T₂ s) / (p - 1) * q +
            (pruferRhs p α₂ T₂ s (φ₁ s) - pruferRhs p α₂ T₂ s (φ₂ s)) by
              simp only [pruferRhs_def, q]; ring]
      linarith [abs_add_le ((α₁ - α₂) - (T₁ s - T₂ s) / (p - 1) * q)
        (pruferRhs p α₂ T₂ s (φ₁ s) - pruferRhs p α₂ T₂ s (φ₂ s)),
        abs_sub (α₁ - α₂) ((T₁ s - T₂ s) / (p - 1) * q)]) t ht

/-- **Uniform continuous dependence of $p$-Prüfer phases on `[t₁, t₂]`.** -/
theorem tendsto_pPruferPhase_uniformOn_Icc {ι : Type*} {l : Filter ι} {p t₁ t₂ a α : ℝ}
    (hp : 1 < p) (ha : a ∈ Icc t₁ t₂) {T φ : ℝ → ℝ}
    (hT : ContinuousOn T (Icc t₁ t₂)) (hφ : IsPPruferPhaseSolOn p α T (Icc t₁ t₂) φ)
    {Tm φm : ι → ℝ → ℝ} {αm am : ι → ℝ}
    (hφm : ∀ᶠ m in l, IsPPruferPhaseSolOn p (αm m) (Tm m) (Icc t₁ t₂) (φm m))
    (ham_mem : ∀ᶠ m in l, am m ∈ Icc t₁ t₂) (hTm : TendstoUniformlyOn Tm T l (Icc t₁ t₂))
    (hαm : Tendsto αm l (𝓝 α)) (ham : Tendsto am l (𝓝 a))
    (hinit : Tendsto (fun m ↦ φm m (am m)) l (𝓝 (φ a))) :
    TendstoUniformlyOn φm φ l (Icc t₁ t₂) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hT; set M₂ : ℝ := max M 0
  have hM₂ : ∀ s ∈ Icc t₁ t₂, |T s| ≤ M₂ := fun s hs ↦
    (by simpa [Real.norm_eq_abs] using hM s hs : |T s| ≤ M).trans (le_max_left _ _)
  set K : ℝ := M₂ / (p - 1) * max 1 (p - 1); set L : ℝ := t₂ - t₁
  have hK : 0 ≤ K := mul_nonneg (div_nonneg (le_max_right _ _) hp1.le)
    (le_trans zero_le_one (le_max_left _ _))
  have hL : 0 ≤ L := sub_nonneg.mpr (ha.1.trans ha.2)
  rw [Metric.tendstoUniformlyOn_iff] at hTm ⊢; intro ε hε
  set E_e : ℝ := exp (K * L); set B_d : ℝ := (|α| + 1) + (M₂ + 1) / (p - 1)
  set η : ℝ := ε / (4 * E_e * max L 1)
  have hE : 0 < E_e := exp_pos _; have hB : 0 < B_d := by positivity
  have hη : 0 < η := by positivity
  filter_upwards [hφm, ham_mem, hTm (min 1 (η * (p - 1))) (lt_min zero_lt_one (mul_pos hη hp1)),
    (Metric.tendsto_nhds.mp hαm) (min 1 η) (lt_min zero_lt_one hη),
    (Metric.tendsto_nhds.mp ham) (η / (2 * B_d)) (by positivity),
    (Metric.tendsto_nhds.mp hinit) (η / 2) (half_pos hη)]
    with m hmφ hm_a hT_b hα_b ha_b hinit_b t ht
  rw [Real.dist_eq] at hα_b ha_b hinit_b ⊢
  have hm_d : ∀ s ∈ Icc t₁ t₂, |pruferRhs p (αm m) (Tm m) s (φm m s)| ≤ B_d := fun s hs ↦ by
    have hTms : |Tm m s| ≤ M₂ + 1 := by
      have h1 : |T s - Tm m s| < 1 :=
        (by simpa [Real.dist_eq] using hT_b s hs : |T s - Tm m s| < _).trans_le (min_le_left _ _)
      linarith [hM₂ s hs, abs_sub_abs_le_abs_sub (Tm m s) (T s), abs_sub_comm (Tm m s) (T s)]
    have hαms : |αm m| ≤ |α| + 1 := by
      linarith [hα_b.trans_le (min_le_left _ _), abs_sub_abs_le_abs_sub (αm m) α]
    have h1 := mul_le_mul (div_le_div_of_nonneg_right hTms hp1.le)
      (abs_signedPower_cosP_mul_sinP_le_one hp (φm m s)) (abs_nonneg _)
      (div_nonneg (by positivity) hp1.le)
    have h2 := abs_sub (αm m)
      (Tm m s / (p - 1) * (signedPower p (cosP p (φm m s)) * sinP p (φm m s)))
    rw [abs_mul, abs_div, abs_of_pos hp1] at h2; simp only [pruferRhs_def]; dsimp [B_d]; linarith
  have hjump : |φm m a - φm m (am m)| ≤ B_d * |a - am m| := by
    simpa [Real.norm_eq_abs] using (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_hasDerivWithin_le
      hmφ (fun s hs ↦ by simpa [Real.norm_eq_abs] using hm_d s hs) hm_a ha
  have hdiff_a : |φm m a - φ a| ≤ η := by
    rw [abs_sub_comm a (am m)] at hjump; have := mul_le_mul_of_nonneg_left ha_b.le hB.le
    have hsum : B_d * (η / (2 * B_d)) + η / 2 = η := by field_simp [hB.ne']; ring
    linarith [abs_sub_le (φm m a) (φm m (am m)) (φ a)]
  have hgr := pPruferPhase_dist_le_gronwall hp ha hmφ hφ hM₂ (fun s hs ↦ by
    rw [abs_sub_comm]
    exact (by simpa [Real.dist_eq] using hT_b s hs : |T s - Tm m s| < _).le.trans
      (min_le_right _ _)) t ht
  have hta : |t - a| ≤ L := abs_le.mpr ⟨by linarith [ht.1, ha.2], by linarith [ht.2, ha.1]⟩
  have hsplit : gronwallBound |φm m a - φ a| K (|αm m - α| + η * (p - 1) / (p - 1)) |t - a| =
      |φm m a - φ a| * exp (K * |t - a|) +
        gronwallBound 0 K (|αm m - α| + η * (p - 1) / (p - 1)) |t - a| := by
    unfold gronwallBound; split_ifs with hK0 <;> [simp [hK0]; ring]
  have h2 := TauCeti.gronwallBound_zero_le_mul_exp (ε := |αm m - α| + η * (p - 1) / (p - 1)) hK
    (add_nonneg (abs_nonneg _) (div_nonneg (mul_nonneg hη.le hp1.le) hp1.le)) (x := |t - a|)
  have h3 : |αm m - α| + η * (p - 1) / (p - 1) ≤ 2 * η := by
    rw [mul_div_cancel_right₀ _ hp1.ne']; linarith [hα_b.le.trans (min_le_right _ _)]
  have hexp : exp (K * |t - a|) ≤ E_e := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hta hK)
  have h4 : (|αm m - α| + η * (p - 1) / (p - 1)) * |t - a| * exp (K * |t - a|) ≤
      2 * η * L * E_e := by gcongr
  have h5 : (3 * η * max L 1) * E_e = 3 / 4 * ε := by
    dsimp [η]; field_simp [hE.ne', (lt_of_lt_of_le zero_lt_one (le_max_right L 1)).ne']
  rw [abs_sub_comm]; rw [hsplit] at hgr
  have h6 : (η + 2 * η * L) * E_e ≤ (3 * η * max L 1) * E_e :=
    mul_le_mul_of_nonneg_right (by nlinarith [le_max_left L 1, le_max_right L 1, hη]) hE.le
  linarith [mul_le_mul hdiff_a hexp (exp_pos _).le hη.le]

/-- **Uniform continuous dependence of $p$-Prüfer amplitudes on `[t₁, t₂]`.** -/
theorem tendsto_pPruferAmp_uniformOn_Icc {ι : Type*} {l : Filter ι} {p t₁ t₂ a e₀ : ℝ}
    (hp : 1 < p) (ha : a ∈ Icc t₁ t₂) {T φ : ℝ → ℝ}
    (hT : ContinuousOn T (Icc t₁ t₂)) (hφ : ContinuousOn φ (Icc t₁ t₂))
    {Tm φm : ι → ℝ → ℝ} {am e₀m : ι → ℝ} (ham_mem : ∀ᶠ m in l, am m ∈ Icc t₁ t₂)
    (hTm_cont : ∀ᶠ m in l, ContinuousOn (Tm m) (Icc t₁ t₂))
    (hφm_cont : ∀ᶠ m in l, ContinuousOn (φm m) (Icc t₁ t₂))
    (hTm : TendstoUniformlyOn Tm T l (Icc t₁ t₂)) (hφm : TendstoUniformlyOn φm φ l (Icc t₁ t₂))
    (ham : Tendsto am l (𝓝 a)) (he₀m : Tendsto e₀m l (𝓝 e₀)) :
    TendstoUniformlyOn (fun m t ↦ pPruferAmp p (Tm m) (φm m) (am m) (e₀m m) t)
      (pPruferAmp p T φ a e₀) l (Icc t₁ t₂) := by
  have hcos_p : Continuous (fun x : ℝ ↦ |cosP p x| ^ p) :=
    (continuous_cosP hp).abs.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hp).le
  let g : ℝ → ℝ := fun s ↦ T s / (p - 1) * |cosP p (φ s)| ^ p
  let gm : ι → ℝ → ℝ := fun m s ↦ Tm m s / (p - 1) * |cosP p (φm m s)| ^ p
  have hg_c : ContinuousOn g (Icc t₁ t₂) :=
    (hT.div_const (p - 1)).mul (hcos_p.comp_continuousOn hφ)
  have hgm_u : TendstoUniformlyOn gm g l (Icc t₁ t₂) :=
    tendstoUniformlyOn_mul_Icc (hT.div_const (p - 1)) (hcos_p.comp_continuousOn hφ)
      (tendstoUniformlyOn_comp_Icc (continuous_id.div_const (p - 1)) hT hTm)
      (tendstoUniformlyOn_comp_Icc hcos_p hφ hφm)
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_c
  set Mg' := max Mg 0; set L := t₂ - t₁
  have hJ_u : TendstoUniformlyOn (fun m t ↦ ∫ s in am m..t, gm m s)
      (fun t ↦ ∫ s in a..t, g s) l (Icc t₁ t₂) := by
    rw [Metric.tendstoUniformlyOn_iff] at hgm_u ⊢; intro ε hε
    filter_upwards [ham_mem, hTm_cont, hφm_cont, hgm_u (ε / (2 * max L 1)) (by positivity),
      (Metric.tendsto_nhds.mp ham) (ε / (2 * (Mg' + 1))) (by positivity)]
      with m hma hTmc hφmc hgm_b ha_b t ht
    rw [Real.dist_eq] at ha_b ⊢
    have hgm_c : ContinuousOn (gm m) (Icc t₁ t₂) :=
      (hTmc.div_const (p - 1)).mul (hcos_p.comp_continuousOn hφmc)
    have h1 : IntervalIntegrable g volume a (am m) :=
      (hg_c.mono (ordConnected_Icc.uIcc_subset ha hma)).intervalIntegrable
    have h2 : IntervalIntegrable g volume (am m) t :=
      (hg_c.mono (ordConnected_Icc.uIcc_subset hma ht)).intervalIntegrable
    have hm : IntervalIntegrable (gm m) volume (am m) t :=
      (hgm_c.mono (ordConnected_Icc.uIcc_subset hma ht)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      show (∫ s in a..am m, g s) + (∫ s in am m..t, g s) - ∫ s in am m..t, gm m s =
        (∫ s in a..am m, g s) + ∫ s in am m..t, (g s - gm m s) by
          rw [intervalIntegral.integral_sub h2 hm]; ring]
    have hb1 : |∫ s in a..am m, g s| ≤ Mg' * |am m - a| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (f := g) (a := a) (b := am m) (C := Mg') fun s hs ↦
          (hMg s (ordConnected_Icc.uIcc_subset ha hma (uIoc_subset_uIcc hs))).trans
            (le_max_left _ _)
    have hb2 : |∫ s in am m..t, (g s - gm m s)| ≤ (ε / (2 * max L 1)) * |t - am m| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s ↦ g s - gm m s) (a := am m) (b := t) (C := ε / (2 * max L 1)) fun s hs ↦ by
          have hs' := ordConnected_Icc.uIcc_subset hma ht (uIoc_subset_uIcc hs)
          exact (by simpa [Real.dist_eq] using hgm_b s hs' : |g s - gm m s| < _).le
    have hta : |t - am m| ≤ L := abs_le.mpr ⟨by linarith [ht.1, hma.2], by linarith [ht.2, hma.1]⟩
    have hlt1 : Mg' * |am m - a| < (Mg' + 1) * (ε / (2 * (Mg' + 1))) :=
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left ha_b (by positivity))
    have hle2 : (ε / (2 * max L 1)) * |t - am m| ≤ (ε / (2 * max L 1)) * max L 1 := by
      gcongr; exact hta.trans (le_max_left _ _)
    have heq : (Mg' + 1) * (ε / (2 * (Mg' + 1))) + (ε / (2 * max L 1)) * max L 1 = ε := by
      field_simp [(show (0 : ℝ) < Mg' + 1 by positivity).ne',
        (lt_of_lt_of_le zero_lt_one (le_max_right L 1)).ne']; ring
    linarith [abs_add_le (∫ s in a..am m, g s) (∫ s in am m..t, (g s - gm m s))]
  have hJ_c : ContinuousOn (fun t ↦ ∫ s in a..t, g s) (Icc t₁ t₂) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (hg_c.mono (by rw [uIcc_of_le (ha.1.trans ha.2)])).intervalIntegrable
      (by rwa [uIcc_of_le (ha.1.trans ha.2)])
    rwa [uIcc_of_le (ha.1.trans ha.2)] at h1
  exact tendstoUniformlyOn_mul_Icc continuousOn_const (continuous_exp.comp_continuousOn hJ_c)
    (tendstoUniformlyOn_const_of_tendsto he₀m)
    (tendstoUniformlyOn_comp_Icc continuous_exp hJ_c hJ_u)

/-- **Uniform continuous dependence of half-linear solutions `w` and derivatives `w'` on
`[t₁, t₂]`.** -/
theorem tendsto_halfLinear_uniformOn_Icc {ι : Type*} {l : Filter ι} {p t₁ t₂ α : ℝ}
    (hp : 1 < p) (hα : 0 < α) {φ e : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc t₁ t₂)) (he : ContinuousOn e (Icc t₁ t₂))
    {φm em : ι → ℝ → ℝ} {αm : ι → ℝ} (hφm : TendstoUniformlyOn φm φ l (Icc t₁ t₂))
    (hem : TendstoUniformlyOn em e l (Icc t₁ t₂)) (hαm : Tendsto αm l (𝓝 α)) :
    TendstoUniformlyOn (fun m t ↦ em m t / αm m * sinP p (φm m t))
      (fun t ↦ e t / α * sinP p (φ t)) l (Icc t₁ t₂) ∧
    TendstoUniformlyOn (fun m t ↦ em m t * cosP p (φm m t))
      (fun t ↦ e t * cosP p (φ t)) l (Icc t₁ t₂) := by
  have he_div : TendstoUniformlyOn (fun m t ↦ em m t / αm m) (fun t ↦ e t / α) l (Icc t₁ t₂) := by
    simpa only [div_eq_mul_inv] using tendstoUniformlyOn_mul_Icc he continuousOn_const hem
      (tendstoUniformlyOn_const_of_tendsto (hαm.inv₀ hα.ne'))
  exact ⟨tendstoUniformlyOn_mul_Icc (he.div_const α) ((continuous_sinP hp).comp_continuousOn hφ)
      he_div (tendstoUniformlyOn_comp_Icc (continuous_sinP hp) hφ hφm),
    tendstoUniformlyOn_mul_Icc he ((continuous_cosP hp).comp_continuousOn hφ)
      hem (tendstoUniformlyOn_comp_Icc (continuous_cosP hp) hφ hφm)⟩

end GlobalExistence

/-! ### Section 4: $p$-Prüfer Phase Comparison Theorems -/

section Comparison

/-- **Forward comparison for $p$-Prüfer phases.** -/
theorem pPruferPhase_le_of_le {p α₁ α₂ a b M₂ : ℝ} (hp : 1 < p) {T₁ T₂ φ₁ φ₂ : ℝ → ℝ}
    (hφ₁_c : ContinuousOn φ₁ (Icc a b)) (hφ₂_c : ContinuousOn φ₂ (Icc a b))
    (hφ₁ : IsPPruferPhaseSol p α₁ T₁ (Ioo a b) φ₁) (hφ₂ : IsPPruferPhaseSol p α₂ T₂ (Ioo a b) φ₂)
    (hM₂ : ∀ t ∈ Ioo a b, |T₂ t| ≤ M₂)
    (hrhs : ∀ t ∈ Ioo a b, pruferRhs p α₁ T₁ t (φ₁ t) ≤ pruferRhs p α₂ T₂ t (φ₁ t))
    (hinit : φ₁ a ≤ φ₂ a) :
    ∀ t ∈ Icc a b, φ₁ t ≤ φ₂ t := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hM1 : 0 ≤ max 1 (p - 1) := by positivity
  exact ode_comparison_le_of_le (F := pruferRhs p α₂ T₂) (K := max M₂ 0 / (p - 1) * max 1 (p - 1))
    (mul_nonneg (div_nonneg (le_max_right _ _) hp1.le) hM1) hφ₁_c hφ₂_c hφ₁ hφ₂
    (fun t ht y₁ y₂ hy ↦ by
      have h := abs_pruferRhs_sub_le hp α₂ T₂ t y₁ y₂
      rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h
      have hT : |T₂ t| ≤ max M₂ 0 := (hM₂ t ht).trans (le_max_left _ _)
      exact (le_abs_self _).trans (h.trans (by have := sub_nonneg.mpr hy; gcongr)))
    hrhs (fun _ _ ↦ le_rfl) hinit

/-- **Monotonicity of $p$-Prüfer phase in initial value** (same `α` and `T`). -/
theorem pPruferPhase_le_of_init_le {p α a b M : ℝ} (hp : 1 < p) {T φ₁ φ₂ : ℝ → ℝ}
    (hφ₁_c : ContinuousOn φ₁ (Icc a b)) (hφ₂_c : ContinuousOn φ₂ (Icc a b))
    (hφ₁ : IsPPruferPhaseSol p α T (Ioo a b) φ₁) (hφ₂ : IsPPruferPhaseSol p α T (Ioo a b) φ₂)
    (hM : ∀ t ∈ Ioo a b, |T t| ≤ M) (hinit : φ₁ a ≤ φ₂ a) :
    ∀ t ∈ Icc a b, φ₁ t ≤ φ₂ t :=
  pPruferPhase_le_of_le hp hφ₁_c hφ₂_c hφ₁ hφ₂ hM (fun _ _ ↦ le_rfl) hinit

/-- **Strict forward comparison for $p$-Prüfer phases under strict RHS comparison on `(a, b)`.** -/
theorem pPruferPhase_lt_of_le_of_strict {p α₁ α₂ a b M₂ : ℝ} (hp : 1 < p) {T₁ T₂ φ₁ φ₂ : ℝ → ℝ}
    (hφ₁_c : ContinuousOn φ₁ (Icc a b)) (hφ₂_c : ContinuousOn φ₂ (Icc a b))
    (hφ₁ : IsPPruferPhaseSol p α₁ T₁ (Ioo a b) φ₁) (hφ₂ : IsPPruferPhaseSol p α₂ T₂ (Ioo a b) φ₂)
    (hM₂ : ∀ t ∈ Ioo a b, |T₂ t| ≤ M₂)
    (hrhs : ∀ t ∈ Ioo a b, pruferRhs p α₁ T₁ t (φ₁ t) < pruferRhs p α₂ T₂ t (φ₁ t))
    (hinit : φ₁ a ≤ φ₂ a) :
    ∀ t ∈ Ioc a b, φ₁ t < φ₂ t := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hM1 : 0 ≤ max 1 (p - 1) := by positivity
  exact ode_comparison_lt_of_le_of_strict (F := pruferRhs p α₂ T₂)
    (K := max M₂ 0 / (p - 1) * max 1 (p - 1))
    (mul_nonneg (div_nonneg (le_max_right _ _) hp1.le) hM1) hφ₁_c hφ₂_c hφ₁ hφ₂
    (fun t ht y₁ y₂ ↦ (abs_pruferRhs_sub_le hp α₂ T₂ t y₁ y₂).trans (by
      have hT : |T₂ t| ≤ max M₂ 0 := (hM₂ t ht).trans (le_max_left _ _); gcongr))
    hrhs (fun _ _ ↦ le_rfl) hinit

end Comparison

/-! ### Section 5: Non-Vacuity and Negative Witnesses -/

section Witnesses

/-- Positive witness: for `T ≡ 0`, `p > 1`, `α > 0`, `φ(t) = α t`, `e(t) = 1`, and
`w(t) = sinP p (α t) / α` form a nontrivial global $p$-Prüfer and half-linear ODE solution. -/
theorem exists_isHalfLinearSol_and_prufer_witness {p α : ℝ} (hp : 1 < p) (hα : 0 < α) :
    let lam := (p - 1) * α ^ p
    ∃ (φ e w : ℝ → ℝ), IsPPruferPhaseSol p α 0 univ φ ∧ IsPPruferAmpSol p 0 univ φ e ∧
      IsHalfLinearSol p lam 0 univ w ∧ w (piP p / (2 * α)) ≠ 0 := by
  have hφ : IsPPruferPhaseSol p α 0 univ (fun t ↦ α * t) := fun t _ ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
      simpa only [id_def, mul_one] using (hasDerivAt_id t).const_mul α
    simpa only [pruferRhs_def, Pi.zero_apply, zero_div, zero_mul, sub_zero] using hd
  have he : IsPPruferAmpSol p 0 univ (fun t ↦ α * t) (fun _ ↦ 1) := fun t _ ↦
    ⟨zero_lt_one, by simpa only [Pi.zero_apply, zero_div, zero_mul] using hasDerivAt_const t 1⟩
  refine ⟨fun t ↦ α * t, fun _ ↦ 1, fun s ↦ (1 : ℝ) / α * sinP p (α * s), hφ, he,
    (prufer_to_halfLinear hp hα rfl isOpen_univ hφ he).1, ?_⟩
  dsimp only
  rw [show α * (piP p / (2 * α)) = piP p / 2 by field_simp [hα.ne'], sinP_piP_div_two hp, mul_one]
  exact (one_div_pos.mpr hα).ne'

/-- Negative witnesses showing `IsHalfLinearSol`, `IsPPruferPhaseSol`, and `IsPPruferAmpSol` are
nontrivial predicates. -/
theorem not_isHalfLinearSol_and_prufer_witness :
    ¬ IsHalfLinearSol 2 1 0 univ (fun _ ↦ 1) ∧
    ¬ IsPPruferPhaseSol 2 1 0 univ (fun _ ↦ 0) ∧
    ¬ IsPPruferAmpSol 2 0 univ (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ lt_irrefl 0 (h 0 (mem_univ 0)).1⟩
  · have h0 := (h 0 (mem_univ 0)).2
    rw [show (fun s : ℝ ↦ signedPower 2 (deriv (fun _ : ℝ ↦ (1 : ℝ)) s)) = fun _ ↦ 0 by
      ext s; simp [signedPower_zero]] at h0
    have hd := h0.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    simp [signedPower_of_nonneg (by norm_num : (1 : ℝ) < 2) zero_le_one] at hd
  · have h0 := (h 0 (mem_univ 0)).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    simp [pruferRhs_def] at h0

end Witnesses

end ODE

end
