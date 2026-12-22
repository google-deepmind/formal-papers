module

public import PaperLib.Dynamics.CenterManifoldReduction.WeightedSpace.Basic
public import PaperLib.Dynamics.SingularPerturbation.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Support

import PaperLib.Dynamics.CenterManifoldReduction.WeightedSpace.HyperbolicGreen
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Precompact Smooth Cutoffs and Slowly-Varying Hyperbolic Green's Operators

Analytic localization and nonautonomous linear dichotomy foundations for finite-dimensional
Fenichel geometric singular perturbation theory on $E_f \times E_s$:

1. **Precompact smooth cutoffs, confinement, radial ball cutoffs, and $C^\infty$ approximation
   (`Dynamics.mem_of_hasDerivAt_tsupport_smul`, `Dynamics.exists_contDiff_top_ball_cutoff`,
   `Dynamics.exists_contDiff_top_approx_on_compact`,
   `Dynamics.exists_precompact_cutoff_and_smooth_approx`)**: nested precompact open neighborhoods
   $K_s \subseteq V_s \subseteq \overline{V_s} \subseteq W_s \subseteq \overline{W_s} \subseteq
   U_s$, uniform tubular inclusions into $U_f$, smooth plateau cutoffs $\chi_s \in C^\infty_c(E_s)$
   with trajectory confinement inside $W_s$, smooth radial unit-ball cutoffs on $E_f$, and uniform
   $C^\infty_c(E_s, E_f)$ approximations of continuous critical manifolds on compact sets.
2. **Uniform hyperbolic dichotomy and slowly-varying Green's operators
   (`Dynamics.exists_hyperbolicDichotomy_of_complexifiedSpectrum_re_ne_zero`,
   `Dynamics.exists_slowlyVarying_expWeightedGreenCLM`,
   `Dynamics.castLE_eq_of_hasDerivAt_expWeighted`)**: frozen-time smooth partition of unity and
   Neumann series inversion yielding bounded two-sided Green's operators
   $G_u \in \mathcal{L}(C_\eta(\mathbb{R}, E_f))$ solving $z'(\tau) = L(u(\tau)) z(\tau) +
   \xi(\tau)$ uniquely across $0 \le \eta \le \alpha_0$ along any slowly-varying base curve
   $u \colon \mathbb{R} \to K_{\mathrm{base}}$ with $\|u'(\tau)\| \le c_{\mathrm{slow}}$.
3. **Domain-authentic `[Nontrivial]` witness
   (`Dynamics.exists_nontrivial_slowlyVarying_expWeightedGreenCLM`)**: concrete nonautonomous
   slowly-varying Green's operator on any nontrivial finite-dimensional fiber $E_f$ along an
   oscillatory slow curve.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Dynamics.mem_of_hasDerivAt_tsupport_smul`, `Dynamics.exists_contDiff_top_ball_cutoff`,
  `Dynamics.exists_contDiff_top_approx_on_compact`,
  `Dynamics.exists_precompact_cutoff_and_smooth_approx`.
* `Dynamics.exists_hyperbolicDichotomy_of_complexifiedSpectrum_re_ne_zero`,
  `Dynamics.exists_slowlyVarying_expWeightedGreenCLM`,
  `Dynamics.castLE_eq_of_hasDerivAt_expWeighted`.
* `Dynamics.exists_nontrivial_slowlyVarying_expWeightedGreenCLM`.
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology Metric

/-! ### Part 1: Precompact neighborhoods, smooth cutoffs, and $C^\infty$ approximation -/

section CutoffsAndApproximation

private lemma mem_of_hasDerivAt_tsupport_smul_nonneg {Es : Type*} [NormedAddCommGroup Es]
    [NormedSpace ℝ Es] {Ws : Set Es} {χs : Es → ℝ} (htsupp : tsupport χs ⊆ Ws)
    {u v : ℝ → Es} (hu_deriv : ∀ τ : ℝ, HasDerivAt u (χs (u τ) • v τ) τ) (hu0 : u 0 ∈ Ws)
    {τ : ℝ} (hτ : 0 ≤ τ) : u τ ∈ Ws := by
  by_contra huτ
  have hu_cont : Continuous u := continuous_iff_continuousAt.2 fun s ↦ (hu_deriv s).continuousAt
  let S : Set ℝ := Icc 0 τ ∩ {t : ℝ | u t = u τ}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_eq hu_cont continuous_const)
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀S : t₀ ∈ S := hS_closed.csInf_mem ⟨τ, ⟨hτ, le_rfl⟩, rfl⟩ hS_bdd
  have ht₀_eq : u t₀ = u τ := ht₀S.2
  have ht₀_pos : 0 < t₀ :=
    lt_of_le_of_ne ht₀S.1.1 fun h0 ↦ huτ (ht₀_eq ▸ h0 ▸ hu0)
  have hopen_out : IsOpen (u ⁻¹' (tsupport χs)ᶜ) :=
    (isClosed_tsupport χs).isOpen_compl.preimage hu_cont
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.1 hopen_out t₀
    (fun hmem ↦ huτ (ht₀_eq ▸ htsupp hmem))
  let t₁ : ℝ := max 0 (t₀ - δ / 2)
  have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith)
  have hu_zero : ∀ s ∈ Icc t₁ t₀, HasDerivWithinAt u (0 : Es) (Icc t₁ t₀) s := by
    intro s hs
    have hs_ball : s ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      linarith [hs.1, le_max_right 0 (t₀ - δ / 2)]
    have hχ0 : χs (u s) = 0 :=
      Function.notMem_support.1 fun hsupp ↦ hδ_ball hs_ball (subset_tsupport χs hsupp)
    exact ((hu_deriv s).congr_deriv (by simp [hχ0])).hasDerivWithinAt
  have hmvt := (convex_Icc t₁ t₀).norm_image_sub_le_of_norm_hasDerivWithin_le
    hu_zero (C := 0) (fun _ _ ↦ by simp) ⟨ht₁_lt.le, le_rfl⟩ ⟨le_rfl, ht₁_lt.le⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
  exact not_le_of_gt ht₁_lt
    (csInf_le hS_bdd ⟨⟨le_max_left _ _, ht₁_lt.le.trans ht₀S.1.2⟩, hmvt.trans ht₀_eq⟩)

/-- **Support confinement along cutoff vector fields.** If $\mathrm{tsupport}(\chi_s) \subseteq
W_s$ and $u \colon \mathbb{R} \to E_s$ satisfies $u'(\tau) = \chi_s(u(\tau)) \cdot v(\tau)$ for all
$\tau \in \mathbb{R}$ with $u(0) \in W_s$, then $u(\tau) \in W_s$ for all $\tau \in \mathbb{R}$. -/
theorem mem_of_hasDerivAt_tsupport_smul {Es : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {Ws : Set Es} {χs : Es → ℝ} (htsupp : tsupport χs ⊆ Ws)
    {u v : ℝ → Es} (hu_deriv : ∀ τ : ℝ, HasDerivAt u (χs (u τ) • v τ) τ)
    (hu0 : u 0 ∈ Ws) (τ : ℝ) : u τ ∈ Ws := by
  rcases le_or_gt 0 τ with hτ | hτ
  · exact mem_of_hasDerivAt_tsupport_smul_nonneg htsupp hu_deriv hu0 hτ
  · have hrev : ∀ s : ℝ, HasDerivAt (fun r ↦ u (-r)) (χs (u (-s)) • (-v (-s))) s := fun s ↦
      ((hu_deriv (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp [smul_neg])
    simpa using mem_of_hasDerivAt_tsupport_smul_nonneg htsupp hrev (by simpa using hu0)
      (show 0 ≤ -τ by linarith)

/-- **Smooth radial unit-ball cutoff on a finite-dimensional real normed space.** There exists
$\chi_f \in C^\infty_c(E_f, \mathbb{R})$ taking values in $[0, 1]$, equal to $1$ on
$\{\|z\| \le 1\}$, and vanishing on $\{\|z\| \ge 2\}$. -/
theorem exists_contDiff_top_ball_cutoff (Ef : Type*) [NormedAddCommGroup Ef]
    [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef] :
    ∃ χf : Ef → ℝ, ContDiff ℝ (⊤ : ℕ∞) χf ∧ (∀ z, 0 ≤ χf z ∧ χf z ≤ 1) ∧
      (∀ z, ‖z‖ ≤ 1 → χf z = 1) ∧ (∀ z, 2 ≤ ‖z‖ → χf z = 0) ∧ HasCompactSupport χf := by
  let b : ContDiffBump (0 : Ef) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨b, b.contDiff, fun _ ↦ ⟨b.nonneg, b.le_one⟩, ?_, ?_, b.hasCompactSupport⟩
  · exact fun _ hz ↦ b.one_of_mem_closedBall (Metric.mem_closedBall.2 (by simpa using hz))
  · exact fun _ hz ↦ b.zero_of_le_dist (by simpa [b] using hz)

private lemma closure_biUnion_ball_subset {ι E : Type*} [PseudoMetricSpace E]
    (t : Finset ι) (c : ι → E) (r : ι → ℝ) :
    closure (⋃ i ∈ t, Metric.ball (c i) (r i)) ⊆ ⋃ i ∈ t, Metric.closedBall (c i) (r i) :=
  closure_minimal (Set.biUnion_mono Subset.rfl fun _ _ ↦ Metric.ball_subset_closedBall)
    (t.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall)

private lemma contDiff_finset_prod {ι Es : Type*} [NormedAddCommGroup Es]
    [NormedSpace ℝ Es] (t : Finset ι) (f : ι → Es → ℝ)
    (hf : ∀ i ∈ t, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ∏ i ∈ t, f i y) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Es ↦ (1 : ℝ)))
  | @insert a s ha ih =>
    have hfun : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y :=
      funext fun _ ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_one {ι : Type*} (t : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ t, 0 ≤ f i) (h1 : ∀ i ∈ t, f i ≤ 1) : ∏ i ∈ t, f i ≤ 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_mul (h1 a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)) zero_le_one).trans_eq
      (one_mul 1)

private lemma finset_bump_cutoff_properties {ι Es : Type*}
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    (t : Finset ι) (c : ι → Es) (rIn rOut : ι → ℝ)
    (hrIn : ∀ i, 0 < rIn i) (hrlt : ∀ i, rIn i < rOut i) :
    ∃ χ : Es → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      (∀ y ∈ ⋃ i ∈ t, Metric.closedBall (c i) (rIn i), χ y = 1) ∧
      (∀ y, y ∉ ⋃ i ∈ t, Metric.ball (c i) (rOut i) → χ y = 0) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ ⋃ i ∈ t, Metric.closedBall (c i) (rOut i) := by
  let b : ∀ i : ι, ContDiffBump (c i) := fun i ↦ ⟨rIn i, rOut i, hrIn i, hrlt i⟩
  let χ : Es → ℝ := fun y ↦ 1 - ∏ i ∈ t, (1 - b i y)
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ :=
    contDiff_const.sub (contDiff_finset_prod t _ fun i _ ↦ contDiff_const.sub (b i).contDiff)
  have hχ_bounds : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1 := fun y ↦
    ⟨sub_nonneg.2 (finset_prod_le_one t (fun i ↦ 1 - b i y)
      (fun i _ ↦ sub_nonneg.2 (b i).le_one) (fun i _ ↦ sub_le_self 1 (b i).nonneg)),
     sub_le_self 1 (Finset.prod_nonneg fun i _ ↦ sub_nonneg.2 (b i).le_one)⟩
  have hχ_one : ∀ y ∈ ⋃ i ∈ t, Metric.closedBall (c i) (rIn i), χ y = 1 := by
    intro y hy
    rcases Set.mem_iUnion₂.1 hy with ⟨i, hit, hyi⟩
    have hprod0 : ∏ j ∈ t, (1 - b j y) = 0 :=
      Finset.prod_eq_zero hit (by rw [(b i).one_of_mem_closedBall hyi, sub_self])
    simp [χ, hprod0]
  have hχ_zero : ∀ y, y ∉ ⋃ i ∈ t, Metric.ball (c i) (rOut i) → χ y = 0 := by
    intro y hy
    have hprod1 : ∏ i ∈ t, (1 - b i y) = 1 := Finset.prod_eq_one fun i hit ↦ by
      have hyi : y ∉ Metric.ball (c i) (rOut i) := fun hmem ↦ hy (Set.mem_biUnion hit hmem)
      rw [(b i).zero_of_le_dist (not_lt.1 (mt Metric.mem_ball.2 hyi)), sub_zero]
    simp [χ, hprod1]
  have hsupp_sub : Function.support χ ⊆ ⋃ i ∈ t, Metric.ball (c i) (rOut i) := fun y hy ↦ by
    by_contra hnot
    exact hy (hχ_zero y hnot)
  have htsupp_sub : tsupport χ ⊆ ⋃ i ∈ t, Metric.closedBall (c i) (rOut i) :=
    (closure_mono hsupp_sub).trans (closure_biUnion_ball_subset t c rOut)
  have hχ_cpt : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact
      (t.isCompact_biUnion fun i _ ↦ isCompact_closedBall (c i) (rOut i))
      ((subset_tsupport χ).trans htsupp_sub)
  exact ⟨χ, hχ_smooth, hχ_bounds, hχ_one, hχ_zero, hχ_cpt, htsupp_sub⟩

/-- **Uniform $C^\infty_c$ approximation of a continuous map on a compact subset.** Given an open
set $U_s \subseteq E_s$, a compact subset $K \subseteq U_s$, a map $h_0 \colon E_s \to E_f$
continuous on $U_s$, and $\delta_0 > 0$, there exists $h_{\mathrm{ref}} \in C^\infty_c(E_s, E_f)$
such that $\|h_{\mathrm{ref}}(y) - h_0(y)\| \le \delta_0$ for all $y \in K$. -/
theorem exists_contDiff_top_approx_on_compact {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    {Us K : Set Es} (hUs : IsOpen Us) (hK : IsCompact K) (hKUs : K ⊆ Us)
    {h0 : Es → Ef} (hh0 : ContinuousOn h0 Us) (δ₀ : ℝ) (hδ₀ : 0 < δ₀) :
    ∃ h_ref : Es → Ef, ContDiff ℝ (⊤ : ℕ∞) h_ref ∧ HasCompactSupport h_ref ∧
      ∀ y ∈ K, ‖h_ref y - h0 y‖ ≤ δ₀ := by
  classical
  have hloc : ∀ x : K, ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ Metric.ball (x : Es) (2 * r), ‖h0 y - h0 x‖ ≤ δ₀ := by
    intro x
    obtain ⟨r₂, hr₂_pos, hr₂_bd⟩ := Metric.continuousAt_iff.1
      (hh0.continuousAt (hUs.mem_nhds (hKUs x.property))) δ₀ hδ₀
    refine ⟨r₂ / 3, by positivity, fun y hy ↦ ?_⟩
    have hlt : dist y x < r₂ := lt_of_lt_of_le (Metric.mem_ball.1 hy) (by linarith)
    simpa only [dist_eq_norm] using (hr₂_bd hlt).le
  choose r hr_pos hr_dist using hloc
  obtain ⟨t, hK_cov⟩ := hK.elim_finite_subcover (fun i : K ↦ Metric.ball (i : Es) (r i / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion_of_mem ⟨x, hx⟩ (Metric.mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))))
  obtain ⟨χK, hχK_smooth, hχK_bounds, hχK_one, hχK_zero, hχK_cpt, _⟩ :=
    finset_bump_cutoff_properties t Subtype.val (fun i ↦ r i / 2) r
      (fun i ↦ half_pos (hr_pos i)) (fun i ↦ half_lt_self (hr_pos i))
  let b : ∀ i : K, ContDiffBump (i : Es) :=
    fun i ↦ ⟨r i, 2 * r i, hr_pos i, by linarith [hr_pos i]⟩
  let D : Es → ℝ := fun y ↦ (∑ i ∈ t, b i y) + (1 - χK y)
  have hD_smooth : ContDiff ℝ (⊤ : ℕ∞) D :=
    (ContDiff.sum fun i _ ↦ (b i).contDiff).add (contDiff_const.sub hχK_smooth)
  have hD_ge_one : ∀ y : Es, 1 ≤ D y := by
    intro y
    by_cases hy_ball : y ∈ ⋃ i ∈ t, Metric.ball (i : Es) (r i)
    · rcases Set.mem_iUnion₂.1 hy_ball with ⟨i₀, hi₀t, hyi₀⟩
      have hbi₀ : b i₀ y = 1 := (b i₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hyi₀)
      have hsum_ge : 1 ≤ ∑ i ∈ t, b i y :=
        hbi₀ ▸ Finset.single_le_sum (fun i _ ↦ (b i).nonneg) hi₀t
      dsimp only [D]
      linarith [(hχK_bounds y).2]
    · have hsum_nn : 0 ≤ ∑ i ∈ t, b i y := Finset.sum_nonneg fun i _ ↦ (b i).nonneg
      dsimp only [D]
      linarith [hχK_zero y hy_ball]
  let h_ref : Es → Ef := fun y ↦ (χK y * (D y)⁻¹) • ∑ i ∈ t, b i y • h0 i
  have hhref_smooth : ContDiff ℝ (⊤ : ℕ∞) h_ref :=
    (hχK_smooth.mul (hD_smooth.inv fun y ↦ by linarith [hD_ge_one y])).smul
      (ContDiff.sum fun i _ ↦ (b i).contDiff.smul contDiff_const)
  have hhref_cpt : HasCompactSupport h_ref :=
    HasCompactSupport.of_support_subset_isCompact hχK_cpt fun y hy ↦
      subset_tsupport χK (Function.mem_support.2 fun h0_χ ↦ Function.mem_support.1 hy
        (by simp [h_ref, h0_χ]))
  refine ⟨h_ref, hhref_smooth, hhref_cpt, fun y hyK ↦ ?_⟩
  have hχ1 : χK y = 1 := by
    rcases Set.mem_iUnion₂.1 (hK_cov hyK) with ⟨i, hit, hyi⟩
    exact hχK_one y (Set.mem_biUnion hit (Metric.ball_subset_closedBall hyi))
  have hDy_eq : D y = ∑ i ∈ t, b i y := by simp [D, hχ1]
  have hDy_pos : 0 < D y := lt_of_lt_of_le zero_lt_one (hD_ge_one y)
  have hdiff_eq : h_ref y - h0 y = (D y)⁻¹ • ∑ i ∈ t, b i y • (h0 i - h0 y) := by
    have hsum_h0 : ∑ i ∈ t, b i y • (h0 i - h0 y) =
        (∑ i ∈ t, b i y • h0 i) - (∑ i ∈ t, b i y) • h0 y := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ smul_sub (b i y) (h0 i) (h0 y)
    rw [hsum_h0, ← hDy_eq, smul_sub, smul_smul, inv_mul_cancel₀ hDy_pos.ne', one_smul]
    simp [h_ref, hχ1]
  have hterm_le : ∀ i ∈ t, ‖b i y • (h0 i - h0 y)‖ ≤ b i y * δ₀ := by
    intro i _
    rw [norm_smul, Real.norm_of_nonneg (b i).nonneg]
    by_cases hbi0 : b i y = 0
    · simp [hbi0]
    · have hy_supp : y ∈ Metric.ball (i : Es) (2 * r i) := by
        rw [← (b i).support_eq]
        exact Function.mem_support.2 hbi0
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (hr_dist i y hy_supp) (b i).nonneg
  have hsum_norm : ‖∑ i ∈ t, b i y • (h0 i - h0 y)‖ ≤ D y * δ₀ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_le).trans_eq
      (by rw [hDy_eq, ← Finset.sum_mul]))
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hDy_pos.le)]
  exact (mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.2 hDy_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hDy_pos.ne' δ₀)

/-- **Precompact cutoff neighborhoods, tubular radius, confinement, radial cutoff, and $C^\infty$
reference approximation.** Given open $U_s \subseteq E_s$, compact $K_s \subseteq U_s$, open
$U_f \subseteq E_f$, and $h_0 \colon E_s \to E_f$ continuous on $U_s$ with $h_0(U_s) \subseteq
U_f$, there exist open sets $V_s, W_s \subseteq E_s$, $r_{\mathrm{tube}} > 0$, $\chi_s \in
C^\infty_c(E_s, \mathbb{R})$, and $\chi_f \in C^\infty_c(E_f, \mathbb{R})$ satisfying nested
precompact inclusions, uniform closed-ball inclusions into $U_f$, plateau/support bounds, ODE
confinement in $W_s$, and arbitrary-precision $C^\infty_c(E_s, E_f)$ approximations on
$\overline{W_s}$. -/
theorem exists_precompact_cutoff_and_smooth_approx {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    {Us Ks : Set Es} {Uf : Set Ef} {h0 : Es → Ef}
    (hUs : IsOpen Us) (hKs : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hUf : IsOpen Uf) (hh0_cont : ContinuousOn h0 Us) (hh0_mem : ∀ y ∈ Us, h0 y ∈ Uf) :
    ∃ (Vs Ws : Set Es) (r_tube : ℝ) (χs : Es → ℝ) (χf : Ef → ℝ),
      IsOpen Vs ∧ IsOpen Ws ∧
      Ks ⊆ Vs ∧ closure Vs ⊆ Ws ∧ closure Ws ⊆ Us ∧
      IsCompact (closure Vs) ∧ IsCompact (closure Ws) ∧
      0 < r_tube ∧ (∀ y ∈ closure Ws, Metric.closedBall (h0 y) (2 * r_tube) ⊆ Uf) ∧
      ContDiff ℝ (⊤ : ℕ∞) χs ∧ (∀ y, 0 ≤ χs y ∧ χs y ≤ 1) ∧
      (∀ y ∈ closure Vs, χs y = 1) ∧ HasCompactSupport χs ∧ tsupport χs ⊆ Ws ∧
      (∀ {u v : ℝ → Es}, (∀ τ : ℝ, HasDerivAt u (χs (u τ) • v τ) τ) →
        u 0 ∈ Ws → ∀ τ : ℝ, u τ ∈ Ws) ∧
      ContDiff ℝ (⊤ : ℕ∞) χf ∧ (∀ z, 0 ≤ χf z ∧ χf z ≤ 1) ∧
      (∀ z, ‖z‖ ≤ 1 → χf z = 1) ∧ (∀ z, 2 ≤ ‖z‖ → χf z = 0) ∧ HasCompactSupport χf ∧
      (∀ δ₀ : ℝ, 0 < δ₀ → ∃ h_ref : Es → Ef,
        ContDiff ℝ (⊤ : ℕ∞) h_ref ∧ HasCompactSupport h_ref ∧
          ∀ y ∈ closure Ws, ‖h_ref y - h0 y‖ ≤ δ₀) := by
  classical
  have hrad_loc : ∀ x : Ks, ∃ r : ℝ, 0 < r ∧ Metric.closedBall (x : Es) (3 * r) ⊆ Us := by
    intro x
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hUs x (hKs_sub x.property)
    refine ⟨r₀ / 4, by positivity, fun y hy ↦ hr₀_sub (Metric.mem_ball.2 ?_)⟩
    linarith [Metric.mem_closedBall.1 hy]
  choose r hr_pos hr_sub using hrad_loc
  obtain ⟨t, hKs_cov⟩ := hKs.elim_finite_subcover (fun i : Ks ↦ Metric.ball (i : Es) (r i))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion_of_mem ⟨x, hx⟩ (Metric.mem_ball_self (hr_pos ⟨x, hx⟩)))
  let Vs : Set Es := ⋃ i ∈ t, Metric.ball (i : Es) (r i)
  let Ws : Set Es := ⋃ i ∈ t, Metric.ball (i : Es) (3 * r i)
  have hVs_open : IsOpen Vs := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hWs_open : IsOpen Ws := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hcl_Vs_sub_balls : closure Vs ⊆ ⋃ i ∈ t, Metric.closedBall (i : Es) (r i) :=
    closure_biUnion_ball_subset t Subtype.val r
  have hcl_Ws_sub_balls : closure Ws ⊆ ⋃ i ∈ t, Metric.closedBall (i : Es) (3 * r i) :=
    closure_biUnion_ball_subset t Subtype.val (fun i ↦ 3 * r i)
  have hcl_Vs_Ws : closure Vs ⊆ Ws :=
    hcl_Vs_sub_balls.trans (Set.biUnion_mono Subset.rfl fun i _ _ hy ↦
      Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by linarith [hr_pos i])))
  have hcl_Ws_Us : closure Ws ⊆ Us :=
    hcl_Ws_sub_balls.trans (Set.iUnion₂_subset fun i _ ↦ hr_sub i)
  have hVs_cpt : IsCompact (closure Vs) :=
    (t.isCompact_biUnion fun i _ ↦ isCompact_closedBall (i : Es) (r i)).of_isClosed_subset
      isClosed_closure hcl_Vs_sub_balls
  have hWs_cpt : IsCompact (closure Ws) :=
    (t.isCompact_biUnion fun i _ ↦ isCompact_closedBall (i : Es) (3 * r i)).of_isClosed_subset
      isClosed_closure hcl_Ws_sub_balls
  obtain ⟨χs, hχs_smooth, hχs_bounds, hχs_one_balls, _, hχs_cpt, hχs_tsupp_balls⟩ :=
    finset_bump_cutoff_properties t Subtype.val r (fun i ↦ 2 * r i) hr_pos
      (fun i ↦ by linarith [hr_pos i])
  have hχs_tsupp_Ws : tsupport χs ⊆ Ws :=
    hχs_tsupp_balls.trans (Set.biUnion_mono Subset.rfl fun i _ _ hy ↦
      Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by linarith [hr_pos i])))
  have htube : ∃ r_tube : ℝ, 0 < r_tube ∧
      ∀ y ∈ closure Ws, Metric.closedBall (h0 y) (2 * r_tube) ⊆ Uf := by
    let K_img : Set Ef := h0 '' closure Ws
    have hK_img : IsCompact K_img := hWs_cpt.image_of_continuousOn (hh0_cont.mono hcl_Ws_Us)
    rcases K_img.eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, zero_lt_one, fun y hy ↦ False.elim ?_⟩
      have hmem : h0 y ∈ K_img := Set.mem_image_of_mem h0 hy
      rw [hemp] at hmem
      exact hmem
    · have hrad_f : ∀ z : K_img, ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall (z : Ef) (2 * ρ) ⊆ Uf := by
        intro z
        rcases z.property with ⟨y, hy, hzy⟩
        obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.1 hUf z (hzy ▸ hh0_mem y (hcl_Ws_Us hy))
        refine ⟨ρ₀ / 3, by positivity, fun w hw ↦ hρ₀_sub (Metric.mem_ball.2 ?_)⟩
        linarith [Metric.mem_closedBall.1 hw]
      choose ρ hρ_pos hρ_sub using hrad_f
      obtain ⟨tf, hcov_f⟩ := hK_img.elim_finite_subcover
        (fun z : K_img ↦ Metric.ball (z : Ef) (ρ z)) (fun _ ↦ Metric.isOpen_ball)
        (fun z hz ↦ Set.mem_iUnion_of_mem ⟨z, hz⟩ (Metric.mem_ball_self (hρ_pos ⟨z, hz⟩)))
      have htf_ne : tf.Nonempty := by
        rcases hne with ⟨z₀, hz₀⟩
        rcases Set.mem_iUnion₂.1 (hcov_f hz₀) with ⟨z₁, hz₁, _⟩
        exact ⟨z₁, hz₁⟩
      let r_tube : ℝ := tf.inf' htf_ne ρ / 2
      refine ⟨r_tube, half_pos ((Finset.lt_inf'_iff _).2 fun z _ ↦ hρ_pos z), fun y hy w hw ↦ ?_⟩
      rcases Set.mem_iUnion₂.1 (hcov_f (Set.mem_image_of_mem h0 hy)) with ⟨z, hztf, hyz⟩
      refine hρ_sub z (Metric.mem_closedBall.2 ?_)
      have h2r_le : 2 * r_tube ≤ ρ z := by
        dsimp only [r_tube]
        linarith [Finset.inf'_le ρ hztf]
      exact (dist_triangle w (h0 y) z).trans
        ((add_le_add (Metric.mem_closedBall.1 hw) (Metric.mem_ball.1 hyz).le).trans (by linarith))
  obtain ⟨r_tube, hr_tube_pos, hr_tube_sub⟩ := htube
  obtain ⟨χf, hχf_smooth, hχf_bounds, hχf_one, hχf_zero, hχf_cpt⟩ :=
    exists_contDiff_top_ball_cutoff Ef
  refine ⟨Vs, Ws, r_tube, χs, χf, hVs_open, hWs_open, hKs_cov, hcl_Vs_Ws, hcl_Ws_Us,
    hVs_cpt, hWs_cpt, hr_tube_pos, hr_tube_sub, hχs_smooth, hχs_bounds,
    fun y hy ↦ hχs_one_balls y (hcl_Vs_sub_balls hy), hχs_cpt, hχs_tsupp_Ws,
    fun hd hu0 τ ↦ mem_of_hasDerivAt_tsupport_smul hχs_tsupp_Ws hd hu0 τ,
    hχf_smooth, hχf_bounds, hχf_one, hχf_zero, hχf_cpt,
    fun δ₀ hδ₀ ↦ exists_contDiff_top_approx_on_compact hUs hWs_cpt hcl_Ws_Us hh0_cont δ₀ hδ₀⟩

end CutoffsAndApproximation

/-! ### Part 2: Uniform hyperbolic dichotomy and slowly-varying Green's operators -/

section SlowlyVaryingGreen

/-- **Pointwise hyperbolic dichotomy from complexified spectrum off the imaginary axis.** If every
complexified eigenvalue of $A \in \mathcal{L}(E_f)$ on a finite-dimensional real normed space
$E_f$ has nonzero real part, then $A$ admits an idempotent commuting projection $P_s$ with
rate $\alpha > 0$ and constant $K_h \ge 1$ satisfying two-sided exponential dichotomy bounds. -/
theorem exists_hyperbolicDichotomy_of_complexifiedSpectrum_re_ne_zero {Ef : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef] (A : Ef →L[ℝ] Ef)
    (hspec : ∀ z ∈ complexifiedSpectrum A.toLinearMap, z.re ≠ 0) :
    ∃ (Ps : Ef →L[ℝ] Ef) (α Kh : ℝ), 0 < α ∧ 1 ≤ Kh ∧ IsIdempotentElem Ps ∧ Commute A Ps ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : Ef,
        ‖NormedSpace.exp (t • A) (Ps v)‖ ≤ Kh * Real.exp (-α * t) * ‖v‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ v : Ef,
        ‖NormedSpace.exp (t • A) (v - Ps v)‖ ≤ Kh * Real.exp (α * t) * ‖v‖) := by
  have hchar : ∀ z : ℂ, Polynomial.aeval z (A : Ef →ₗ[ℝ] Ef).charpoly = 0 → z.re ≠ 0 :=
    fun z hz ↦ hspec z ((mem_complexifiedSpectrum_iff_aeval_charpoly A.toLinearMap z).mpr hz)
  obtain ⟨Ps, hPs, hcomm, K, α, _, hα_pos, hs, hu⟩ :=
    A.exists_projection_exponential_bounds_of_charpoly hchar
  refine ⟨Ps, (α : ℝ), max (K : ℝ) 1, hα_pos, le_max_right _ _, hPs, hcomm, ?_, ?_⟩
  · exact fun t ht v ↦ (hs t ht v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)) (norm_nonneg v))
  · exact fun t ht v ↦ (hu t ht v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)) (norm_nonneg v))

private lemma postcompExpWeighted_bound {Ef : Type*} [NormedAddCommGroup Ef]
    [NormedSpace ℝ Ef] (η : ℝ) (T : Ef →L[ℝ] Ef) (z : ExpWeightedMap η Ef) (τ : ℝ) :
    Real.exp (-η * |τ|) * ‖T (z τ)‖ ≤ ‖T‖ * ‖z‖ := by
  calc Real.exp (-η * |τ|) * ‖T (z τ)‖
      ≤ Real.exp (-η * |τ|) * (‖T‖ * ‖z τ‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm (z τ)) (Real.exp_nonneg _)
    _ = ‖T‖ * (Real.exp (-η * |τ|) * ‖z τ‖) := by ring
    _ ≤ ‖T‖ * ‖z‖ :=
        mul_le_mul_of_nonneg_left (z.exp_neg_mul_norm_apply_le τ) (norm_nonneg T)

private noncomputable def postcompExpWeightedCLM {Ef : Type*} [NormedAddCommGroup Ef]
    [NormedSpace ℝ Ef] (η : ℝ) (T : Ef →L[ℝ] Ef) :
    ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ ExpWeightedMap.mkOfBound (fun τ ↦ T (z τ))
        (T.continuous.comp (map_continuous z)) (‖T‖ * ‖z‖)
        (postcompExpWeighted_bound η T z)
      map_add' := fun z₁ z₂ ↦ ExpWeightedMap.ext fun τ ↦ map_add T (z₁ τ) (z₂ τ)
      map_smul' := fun c z ↦ ExpWeightedMap.ext fun τ ↦ map_smul T c (z τ) }
    ‖T‖ fun z ↦ ExpWeightedMap.norm_mkOfBound_le _ _ _ (postcompExpWeighted_bound η T z)

private lemma postcompExpWeightedCLM_apply {Ef : Type*} [NormedAddCommGroup Ef]
    [NormedSpace ℝ Ef] (η : ℝ) (T : Ef →L[ℝ] Ef) (z : ExpWeightedMap η Ef) (τ : ℝ) :
    postcompExpWeightedCLM η T z τ = T (z τ) :=
  rfl

private lemma norm_postcompExpWeightedCLM_le {Ef : Type*} [NormedAddCommGroup Ef]
    [NormedSpace ℝ Ef] (η : ℝ) (T : Ef →L[ℝ] Ef) :
    ‖postcompExpWeightedCLM η T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

private lemma exists_right_inv_add_id_of_norm_le_half {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (E : X →L[ℝ] X) (hE : ‖E‖ ≤ 1 / 2) :
    ∃ J : X →L[ℝ] X, (∀ w : X, J w + E (J w) = w) ∧ ‖J‖ ≤ 2 := by
  have hlt : ‖-E‖ < 1 := by
    rw [norm_neg]
    linarith
  let U : (X →L[ℝ] X)ˣ := Units.oneSub (-E) hlt
  let J : X →L[ℝ] X := U.inv
  have hUJ : (1 + E) * J = 1 := by
    have hval : (U : X →L[ℝ] X) = 1 + E := by
      rw [Units.val_oneSub, sub_neg_eq_add]
    simpa only [J, hval] using U.val_inv
  have happly : ∀ w : X, J w + E (J w) = w := fun w ↦ by
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, add_apply,
      one_apply_eq_self] using DFunLike.congr_fun hUJ w
  refine ⟨J, happly, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_⟩
  have h1 : ‖J w‖ ≤ ‖w‖ + ‖E (J w)‖ :=
    (congrArg norm (eq_sub_of_add_eq (happly w))).le.trans (norm_sub_le _ _)
  have h2 : ‖E (J w)‖ ≤ (1 / 2) * ‖J w‖ :=
    (E.le_opNorm (J w)).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  linarith

private lemma exists_uniform_autonomous_green_on_compact {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [NormedAddCommGroup Es]
    {K_base : Set Es} (hK : IsCompact K_base) {L : Es → (Ef →L[ℝ] Ef)}
    (hL_cont : ContinuousOn L K_base)
    (hspec : ∀ y ∈ K_base, ∀ z ∈ complexifiedSpectrum (L y).toLinearMap, z.re ≠ 0) :
    ∃ (α₀ M₀ : ℝ), 0 < α₀ ∧ 1 ≤ M₀ ∧
      ∀ y ∈ K_base, ∀ η : ℝ, η ∈ Icc 0 α₀ →
        ∃ G_y : ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef,
          ‖G_y‖ ≤ M₀ ∧
          (∀ ξ : ExpWeightedMap η Ef, ∀ τ : ℝ, HasDerivAt (G_y ξ) (L y (G_y ξ τ) + ξ τ) τ) ∧
          (∀ z ξ : ExpWeightedMap η Ef,
            (∀ τ : ℝ, HasDerivAt z (L y (z τ) + ξ τ) τ) ↔ z = G_y ξ) := by
  classical
  rcases K_base.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, 1, zero_lt_one, le_rfl, fun _ hy ↦ False.elim hy⟩
  have hpt : ∀ x : K_base, ∃ (U : Set Es) (αx Mx : ℝ),
      IsOpen U ∧ (x : Es) ∈ U ∧ 0 < αx ∧ 1 ≤ Mx ∧
      ∀ y ∈ K_base ∩ U, ∀ η : ℝ, η ∈ Icc 0 αx →
        ∃ G_y : ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef,
          ‖G_y‖ ≤ Mx ∧
          (∀ ξ : ExpWeightedMap η Ef, ∀ τ : ℝ, HasDerivAt (G_y ξ) (L y (G_y ξ τ) + ξ τ) τ) ∧
          (∀ z ξ : ExpWeightedMap η Ef,
            (∀ τ : ℝ, HasDerivAt z (L y (z τ) + ξ τ) τ) ↔ z = G_y ξ) := by
    intro x
    obtain ⟨Ps, α, Kh, hα, hKh, _, hcomm, hs, hu⟩ :=
      exists_hyperbolicDichotomy_of_complexifiedSpectrum_re_ne_zero (L x) (hspec x x.property)
    let M₁ : ℝ := max (4 * Kh / α) 1
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨ρ, hρ_pos, hρ_bd⟩ := Metric.continuousWithinAt_iff.1 (hL_cont x x.property)
      (1 / (2 * M₁)) (by positivity)
    refine ⟨Metric.ball (x : Es) ρ, α / 2, 2 * M₁, Metric.isOpen_ball,
      Metric.mem_ball_self hρ_pos, half_pos hα, by linarith [le_max_right (4 * Kh / α) 1],
      fun y hy η hη ↦ ?_⟩
    have hdiff_L : ‖L y - L x‖ ≤ 1 / (2 * M₁) := by
      simpa only [dist_eq_norm] using (hρ_bd hy.1 hy.2).le
    have hη_lt_α : η < α := lt_of_le_of_lt hη.2 (half_lt_self hα)
    let G₀ : ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef :=
      hyperbolicGreenCLM (L x) Ps (by linarith) hs hu hη.1 hη_lt_α
    have hG₀_norm : ‖G₀‖ ≤ M₁ := by
      have hle1 := norm_hyperbolicGreenCLM_le (L x) Ps (by linarith) hs hu hη.1 hη_lt_α
      have hle2 : 2 * Kh / (α - η) ≤ 4 * Kh / α :=
        (div_le_div_of_nonneg_left (by linarith) (half_pos hα) (by linarith [hη.2])).trans_eq
          (by ring)
      exact (hle1.trans hle2).trans (le_max_left _ _)
    let Δ : ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef := postcompExpWeightedCLM η (L y - L x)
    have hΔ_norm : ‖Δ‖ ≤ 1 / (2 * M₁) := (norm_postcompExpWeightedCLM_le η _).trans hdiff_L
    have hE_norm : ‖-(Δ.comp G₀)‖ ≤ 1 / 2 := by
      rw [norm_neg]
      exact (ContinuousLinearMap.opNorm_comp_le Δ G₀).trans
        ((mul_le_mul hΔ_norm hG₀_norm (norm_nonneg _) (by positivity)).trans_eq
          (by field_simp [hM₁_pos.ne']))
    obtain ⟨J, hJ_inv, hJ_norm⟩ := exists_right_inv_add_id_of_norm_le_half (-(Δ.comp G₀)) hE_norm
    let G_y : ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef := G₀.comp J
    have hGy_norm : ‖G_y‖ ≤ 2 * M₁ :=
      (ContinuousLinearMap.opNorm_comp_le G₀ J).trans
        ((mul_le_mul hG₀_norm hJ_norm (norm_nonneg _) hM₁_pos.le).trans_eq (by ring))
    have hGy_deriv : ∀ ξ : ExpWeightedMap η Ef, ∀ τ : ℝ,
        HasDerivAt (G_y ξ) (L y (G_y ξ τ) + ξ τ) τ := by
      intro ξ τ
      have hJξ : J ξ τ = (L y - L x) (G_y ξ τ) + ξ τ := by
        have hw := congrArg (fun w : ExpWeightedMap η Ef ↦ w τ) (hJ_inv ξ)
        simp only [ExpWeightedMap.add_apply, neg_apply, ExpWeightedMap.neg_apply,
          ContinuousLinearMap.comp_apply] at hw
        have hw' : J ξ τ - (L y - L x) (G_y ξ τ) = ξ τ := by
          rw [sub_eq_add_neg]
          simpa only [Δ, G_y, ContinuousLinearMap.comp_apply,
            postcompExpWeightedCLM_apply] using hw
        exact eq_add_of_sub_eq' hw'
      refine (hasDerivAt_hyperbolicGreenCLM (L x) Ps (by linarith) hs hu hη.1 hη_lt_α (J ξ)
        τ).congr_deriv ?_
      change L x (G_y ξ τ) + J ξ τ = L y (G_y ξ τ) + ξ τ
      rw [hJξ, sub_apply]
      abel
    refine ⟨G_y, hGy_norm, hGy_deriv, fun z ξ ↦ ⟨fun hz ↦ ?_, fun hEq τ ↦ hEq ▸ hGy_deriv ξ τ⟩⟩
    let w : ExpWeightedMap η Ef := z - G_y ξ
    have hw_deriv : ∀ τ : ℝ, HasDerivAt w (L x (w τ) + Δ w τ) τ := fun τ ↦ by
      refine ((hz τ).sub (hGy_deriv ξ τ)).congr_deriv ?_
      dsimp only [Δ]
      rw [postcompExpWeightedCLM_apply]
      simp only [w, ExpWeightedMap.sub_apply, map_sub, sub_apply]
      abel
    have hw_eq : w = G₀ (Δ w) :=
      (eq_hyperbolicGreenCLM_iff (L x) Ps (by linarith) hs hu hcomm hη.1 hη_lt_α (Δ w) w).mp
        hw_deriv
    have hw_norm : ‖w‖ ≤ (1 / 2) * ‖w‖ := by
      calc ‖w‖ = ‖(G₀.comp Δ) w‖ := congrArg norm hw_eq
        _ ≤ (‖G₀‖ * ‖Δ‖) * ‖w‖ :=
            ((G₀.comp Δ).le_opNorm w).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le G₀ Δ) (norm_nonneg w))
        _ ≤ (M₁ * (1 / (2 * M₁))) * ‖w‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hG₀_norm hΔ_norm (norm_nonneg _) hM₁_pos.le) (norm_nonneg w)
        _ = (1 / 2) * ‖w‖ := by
            have hc : M₁ * (1 / (2 * M₁)) = 1 / 2 := by field_simp [hM₁_pos.ne']
            rw [hc]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg w]))
  choose U αx Mx hU_open hxU hαx hMx hspec_loc using hpt
  obtain ⟨t, hK_cov⟩ := hK.elim_finite_subcover U hU_open
    (fun y hy ↦ Set.mem_iUnion_of_mem ⟨y, hy⟩ (hxU ⟨y, hy⟩))
  have ht_ne : t.Nonempty := by
    rcases hK_ne with ⟨y₀, hy₀⟩
    rcases Set.mem_iUnion₂.1 (hK_cov hy₀) with ⟨i, hit, _⟩
    exact ⟨i, hit⟩
  have hM₀_ge : 1 ≤ t.sup' ht_ne Mx := by
    rcases ht_ne with ⟨i₀, hi₀⟩
    exact (hMx i₀).trans (Finset.le_sup' Mx hi₀)
  refine ⟨t.inf' ht_ne αx, t.sup' ht_ne Mx, (Finset.lt_inf'_iff _).2 fun i _ ↦ hαx i,
    hM₀_ge, fun y hyK η hη ↦ ?_⟩
  rcases Set.mem_iUnion₂.1 (hK_cov hyK) with ⟨i, hit, hyU⟩
  obtain ⟨G_y, hGy_norm, hGy_deriv, hGy_uniq⟩ :=
    hspec_loc i y ⟨hyK, hyU⟩ η ⟨hη.1, hη.2.trans (Finset.inf'_le αx hit)⟩
  exact ⟨G_y, hGy_norm.trans (Finset.le_sup' Mx hit), hGy_deriv, hGy_uniq⟩

private lemma two_term_eq_four_term {α : Type*} [AddCommMonoid α] (s s₀ : ℝ)
    (hs : |s - s₀| < 1 / 12) (Φ : ℤ → α)
    (hzero : ∀ k : ℤ, 2 / 3 ≤ |s - (k : ℝ)| → Φ k = 0) :
    Φ ⌊s⌋ + Φ (⌊s⌋ + 1) = Φ (⌊s₀⌋ - 1) + Φ ⌊s₀⌋ + Φ (⌊s₀⌋ + 1) + Φ (⌊s₀⌋ + 2) := by
  let m : ℤ := ⌊s₀⌋
  have hs₀_lo : (m : ℝ) ≤ s₀ := Int.floor_le s₀
  have hs₀_hi : s₀ < (m : ℝ) + 1 := Int.lt_floor_add_one s₀
  have hs_abs := abs_lt.1 hs
  have hfl_lo : m - 1 ≤ ⌊s⌋ := by
    have hlt_r : ((m - 2 : ℤ) : ℝ) < (⌊s⌋ : ℝ) := by
      push_cast
      linarith [Int.lt_floor_add_one s, hs_abs.1]
    have hlt_z : m - 2 < ⌊s⌋ := Int.cast_lt.1 hlt_r
    omega
  have hfl_hi : ⌊s⌋ ≤ m + 1 := by
    have hlt_r : (⌊s⌋ : ℝ) < ((m + 2 : ℤ) : ℝ) := by
      push_cast
      linarith [Int.floor_le s, hs_abs.2]
    have hlt_z : ⌊s⌋ < m + 2 := Int.cast_lt.1 hlt_r
    omega
  have hcases : ⌊s⌋ = m - 1 ∨ ⌊s⌋ = m ∨ ⌊s⌋ = m + 1 := by omega
  rcases hcases with h1 | h2 | h3
  · have hslt : s < (m : ℝ) := by
      have h := Int.lt_floor_add_one s
      rw [h1] at h
      push_cast at h
      linarith
    have h_m1 : Φ (m + 1) = 0 := hzero (m + 1) (by
      have hnp : s - ((m + 1 : ℤ) : ℝ) ≤ 0 := by
        push_cast
        linarith
      rw [abs_of_nonpos hnp]
      push_cast
      linarith)
    have h_m2 : Φ (m + 2) = 0 := hzero (m + 2) (by
      have hnp : s - ((m + 2 : ℤ) : ℝ) ≤ 0 := by
        push_cast
        linarith
      rw [abs_of_nonpos hnp]
      push_cast
      linarith)
    have hm_eq : m - 1 + 1 = m := by omega
    rw [h1, hm_eq, h_m1, h_m2, add_zero, add_zero]
  · have hsge : (m : ℝ) ≤ s := h2 ▸ Int.floor_le s
    have hslt : s < (m : ℝ) + 1 := h2 ▸ Int.lt_floor_add_one s
    have h_mm1 : Φ (m - 1) = 0 := hzero (m - 1) (by
      have hnn : 0 ≤ s - ((m - 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      rw [abs_of_nonneg hnn]
      push_cast
      linarith)
    have h_m2 : Φ (m + 2) = 0 := hzero (m + 2) (by
      have hnp : s - ((m + 2 : ℤ) : ℝ) ≤ 0 := by
        push_cast
        linarith
      rw [abs_of_nonpos hnp]
      push_cast
      linarith)
    rw [h2, h_mm1, h_m2, zero_add, add_zero]
  · have hsge : (m : ℝ) + 1 ≤ s := by
      have h := Int.floor_le s
      rw [h3] at h
      push_cast at h
      linarith
    have h_mm1 : Φ (m - 1) = 0 := hzero (m - 1) (by
      have hnn : 0 ≤ s - ((m - 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      rw [abs_of_nonneg hnn]
      push_cast
      linarith)
    have h_m0 : Φ m = 0 := hzero m (by
      rw [abs_of_nonneg (by linarith)]
      linarith)
    have hm_eq : m + 1 + 1 = m + 2 := by omega
    rw [h3, hm_eq, h_mm1, h_m0, zero_add, zero_add]

private lemma exists_integer_smooth_partition_of_unity :
    ∃ (θ : ℝ → ℝ) (C_θ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ 1 ≤ C_θ ∧
      (∀ s : ℝ, 0 ≤ θ s ∧ θ s ≤ 1) ∧
      (∀ s : ℝ, 2 / 3 ≤ |s| → θ s = 0) ∧
      (∀ s : ℝ, 3 / 4 ≤ |s| → deriv θ s = 0) ∧
      (∀ s : ℝ, |deriv θ s| ≤ C_θ) ∧
      (∀ s : ℝ, θ (s - (⌊s⌋ : ℝ)) + θ (s - ((⌊s⌋ + 1 : ℤ) : ℝ)) = 1) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 2 / 3, by norm_num, by norm_num⟩
  have hb_zero : ∀ x : ℝ, 2 / 3 ≤ |x| → b x = 0 := fun x hx ↦
    b.zero_of_le_dist (by simpa [b, Real.dist_eq] using hx)
  have hb_one : ∀ x : ℝ, |x| ≤ 1 / 2 → b x = 1 := fun x hx ↦
    b.one_of_mem_closedBall (Metric.mem_closedBall.2 (by
      rw [Real.dist_eq, sub_zero]
      exact hx))
  let S : ℝ → ℝ := fun s ↦ b (s - (⌊s⌋ : ℝ)) + b (s - ((⌊s⌋ + 1 : ℤ) : ℝ))
  have hS_smooth : ContDiff ℝ (⊤ : ℕ∞) S := by
    rw [contDiff_iff_contDiffAt]
    intro s₀
    let m : ℤ := ⌊s₀⌋
    have hloc_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦
        b (s - ((m - 1 : ℤ) : ℝ)) + b (s - (m : ℝ)) +
          b (s - ((m + 1 : ℤ) : ℝ)) + b (s - ((m + 2 : ℤ) : ℝ))) :=
      (((b.contDiff.comp (contDiff_id.sub contDiff_const)).add
        (b.contDiff.comp (contDiff_id.sub contDiff_const))).add
        (b.contDiff.comp (contDiff_id.sub contDiff_const))).add
        (b.contDiff.comp (contDiff_id.sub contDiff_const))
    refine hloc_cd.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1 / 12)] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    exact two_term_eq_four_term s s₀ hs (fun k ↦ b (s - (k : ℝ))) fun _ hk ↦ hb_zero _ hk
  have hS_ge_one : ∀ s : ℝ, 1 ≤ S s := by
    intro s
    rcases le_or_gt (s - (⌊s⌋ : ℝ)) (1 / 2) with hhalf | hhalf
    · have hb1 : b (s - (⌊s⌋ : ℝ)) = 1 := hb_one _ (abs_le.2 ⟨by linarith [Int.floor_le s], hhalf⟩)
      dsimp only [S]
      linarith [b.nonneg' (s - ((⌊s⌋ + 1 : ℤ) : ℝ))]
    · have hb2 : b (s - ((⌊s⌋ + 1 : ℤ) : ℝ)) = 1 := by
        refine hb_one _ (abs_le.2 ⟨?_, ?_⟩)
        · push_cast
          linarith
        · push_cast
          linarith [Int.lt_floor_add_one s]
      dsimp only [S]
      linarith [b.nonneg' (s - (⌊s⌋ : ℝ))]
  have hS_sub_int : ∀ (s : ℝ) (k : ℤ), S (s - (k : ℝ)) = S s := by
    intro s k
    have hfl : ⌊s - (k : ℝ)⌋ = ⌊s⌋ - k := by
      refine Int.floor_eq_iff.2 ⟨?_, ?_⟩
      · push_cast
        linarith [Int.floor_le s]
      · push_cast
        linarith [Int.lt_floor_add_one s]
    dsimp only [S]
    rw [hfl]
    congr 1
    · congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring
  let θ : ℝ → ℝ := fun s ↦ b s / S s
  have hθ_smooth : ContDiff ℝ (⊤ : ℕ∞) θ :=
    b.contDiff.div hS_smooth fun s ↦ by linarith [hS_ge_one s]
  have hθ_zero : ∀ s : ℝ, 2 / 3 ≤ |s| → θ s = 0 := fun s hs ↦ by simp [θ, hb_zero s hs]
  have hθ_sum : ∀ s : ℝ, θ (s - (⌊s⌋ : ℝ)) + θ (s - ((⌊s⌋ + 1 : ℤ) : ℝ)) = 1 := by
    intro s
    have hpos : 0 < S s := lt_of_lt_of_le zero_lt_one (hS_ge_one s)
    dsimp only [θ]
    rw [hS_sub_int s ⌊s⌋, hS_sub_int s (⌊s⌋ + 1), ← add_div]
    exact div_self hpos.ne'
  have hθ_bounds : ∀ s : ℝ, 0 ≤ θ s ∧ θ s ≤ 1 := by
    intro s
    have hpos : 0 < S s := lt_of_lt_of_le zero_lt_one (hS_ge_one s)
    refine ⟨div_nonneg b.nonneg hpos.le, ?_⟩
    rcases le_or_gt (2 / 3) |s| with hout | hin
    · rw [hθ_zero s hout]
      exact zero_le_one
    · have habs := abs_lt.1 hin
      have hlo : (-1 : ℤ) ≤ ⌊s⌋ := by
        have hr : ((-2 : ℤ) : ℝ) < (⌊s⌋ : ℝ) := by
          push_cast
          linarith [Int.lt_floor_add_one s, habs.1]
        have hz : (-2 : ℤ) < ⌊s⌋ := Int.cast_lt.1 hr
        omega
      have hhi : ⌊s⌋ ≤ 0 := by
        have hr : (⌊s⌋ : ℝ) < ((1 : ℤ) : ℝ) := by
          push_cast
          linarith [Int.floor_le s, habs.2]
        have hz : ⌊s⌋ < 1 := Int.cast_lt.1 hr
        omega
      have hcases : ⌊s⌋ = -1 ∨ ⌊s⌋ = 0 := by omega
      have hsum1 := hθ_sum s
      rcases hcases with hm1 | h0
      · have heq0 : s - ((⌊s⌋ + 1 : ℤ) : ℝ) = s := by
          rw [hm1]
          norm_num
        have hnn : 0 ≤ θ (s - (⌊s⌋ : ℝ)) :=
          div_nonneg b.nonneg (lt_of_lt_of_le zero_lt_one (hS_ge_one _)).le
        rw [heq0] at hsum1
        linarith
      · have heq0 : s - (⌊s⌋ : ℝ) = s := by
          rw [h0]
          simp
        have hnn : 0 ≤ θ (s - ((⌊s⌋ + 1 : ℤ) : ℝ)) :=
          div_nonneg b.nonneg (lt_of_lt_of_le zero_lt_one (hS_ge_one _)).le
        rw [heq0] at hsum1
        linarith
  have hθ_deriv_zero : ∀ s : ℝ, 3 / 4 ≤ |s| → deriv θ s = 0 := by
    intro s hs
    refine HasDerivAt.deriv ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Metric.ball_mem_nhds s (by norm_num : (0 : ℝ) < 1 / 12)] with x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hx
    have htri : |s| ≤ |s - x| + |x| := by
      simpa only [sub_add_cancel] using abs_add_le (s - x) x
    exact hθ_zero x (by linarith)
  have hderiv_cont : Continuous (deriv θ) :=
    (hθ_smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_deriv le_rfl
  obtain ⟨M_d, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hderiv_cont.continuousOn
  refine ⟨θ, max M_d 1, hθ_smooth, le_max_right _ _, hθ_bounds, hθ_zero, hθ_deriv_zero, fun s ↦ ?_,
    hθ_sum⟩
  by_cases hs1 : |s| ≤ 1
  · have h1 := hMd s (abs_le.1 hs1)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  · push Not at hs1
    rw [hθ_deriv_zero s (by linarith), abs_zero]
    linarith [le_max_right M_d 1]

/-- **Slowly-varying nonautonomous hyperbolic Green's operator on $C_\eta(\mathbb{R}, E_f)$.**
Given compact $K_{\mathrm{base}} \subseteq E_s$ and $L \colon E_s \to \mathcal{L}(E_f)$ continuous
on $K_{\mathrm{base}}$ whose complexified spectrum avoids $i\mathbb{R}$ throughout
$K_{\mathrm{base}}$, there exist $\alpha_0 > 0$, $M_K \ge 1$, and $c_{\mathrm{slow}} > 0$ such that
for every differentiable curve $u \colon \mathbb{R} \to E_s$ staying in $K_{\mathrm{base}}$ with
$\|u'(\tau)\| \le c_{\mathrm{slow}}$ and every $\eta \in [0, \alpha_0]$, there exists a bounded
linear Green's operator $G_{\mathrm{op}} \in \mathcal{L}(C_\eta(\mathbb{R}, E_f))$ with
$\|G_{\mathrm{op}}\| \le M_K$ solving $(G_{\mathrm{op}} \xi)'(\tau) = L(u(\tau))
(G_{\mathrm{op}} \xi)(\tau) + \xi(\tau)$ uniquely in $C_\eta(\mathbb{R}, E_f)$. -/
theorem exists_slowlyVarying_expWeightedGreenCLM {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {K_base : Set Es} (hK_base : IsCompact K_base)
    {L : Es → (Ef →L[ℝ] Ef)} (hL_cont : ContinuousOn L K_base)
    (hspec : ∀ y ∈ K_base, ∀ z ∈ complexifiedSpectrum (L y).toLinearMap, z.re ≠ 0) :
    ∃ (α₀ M_K c_slow : ℝ), 0 < α₀ ∧ 1 ≤ M_K ∧ 0 < c_slow ∧
      ∀ {u : ℝ → Es}, Differentiable ℝ u → (∀ τ : ℝ, u τ ∈ K_base) →
        (∀ τ : ℝ, ‖deriv u τ‖ ≤ c_slow) →
        ∀ η : ℝ, η ∈ Icc 0 α₀ →
          ∃ G_op : ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef,
            ‖G_op‖ ≤ M_K ∧
            (∀ ξ : ExpWeightedMap η Ef, ∀ τ : ℝ,
              HasDerivAt (G_op ξ) (L (u τ) (G_op ξ τ) + ξ τ) τ) ∧
            (∀ z ξ : ExpWeightedMap η Ef,
              (∀ τ : ℝ, HasDerivAt z (L (u τ) (z τ) + ξ τ) τ) ↔ z = G_op ξ) := by
  obtain ⟨α₀, M₀, hα₀_pos, hM₀_ge, haut⟩ :=
    exists_uniform_autonomous_green_on_compact hK_base hL_cont hspec
  obtain ⟨θ, C_θ, hθ_smooth, hCθ_ge, hθ_bounds, hθ_zero, hθ_deriv_zero, hθ_deriv_le, hθ_sum⟩ :=
    exists_integer_smooth_partition_of_unity
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_ge
  let T : ℝ := 16 * C_θ * M₀ + 1
  have hT_pos : 0 < T := by positivity
  let δ_L : ℝ := 1 / (8 * M₀)
  obtain ⟨ρ_L, hρ_L_pos, hρ_L_bd⟩ := Metric.uniformContinuousOn_iff.1
    (hK_base.uniformContinuousOn_of_continuous hL_cont) δ_L (by positivity)
  let c_slow : ℝ := ρ_L / (2 * T)
  have hc_slow_pos : 0 < c_slow := by positivity
  have hcoeff_M : (C_θ / T + δ_L) * M₀ ≤ 1 / 4 := by
    have h1 : (C_θ / T) * M₀ ≤ 1 / 16 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hT_pos]
      dsimp only [T]
      nlinarith
    have h2 : δ_L * M₀ = 1 / 8 := by
      dsimp only [δ_L]
      field_simp [hM₀_pos.ne']
    linarith
  refine ⟨α₀, 2 * M₀, c_slow, hα₀_pos, by linarith, hc_slow_pos,
    fun {u} hu_diff hu_mem hu_deriv η hη ↦ ?_⟩
  have hLu_cont : Continuous (fun s : ℝ ↦ L (u s)) :=
    hL_cont.comp_continuous hu_diff.continuous hu_mem
  have hL_drift : ∀ (s : ℝ) (k : ℤ), |s / T - (k : ℝ)| ≤ 3 / 4 →
      ‖L (u s) - L (u ((k : ℝ) * T))‖ ≤ δ_L := by
    intro s k hsk
    have hdist_t : |s - (k : ℝ) * T| ≤ T := by
      have heq : s - (k : ℝ) * T = (s / T - (k : ℝ)) * T := by field_simp [hT_pos.ne']
      rw [heq, abs_mul, abs_of_pos hT_pos]
      nlinarith
    have hmvt : ‖u s - u ((k : ℝ) * T)‖ ≤ c_slow * ‖s - (k : ℝ) * T‖ :=
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun r _ ↦ hu_diff r)
        (fun r _ ↦ hu_deriv r) (mem_univ _) (mem_univ _)
    have hlt_ρ : dist (u s) (u ((k : ℝ) * T)) < ρ_L := by
      rw [dist_eq_norm]
      rw [Real.norm_eq_abs] at hmvt
      have hcT : c_slow * T = ρ_L / 2 := by
        dsimp only [c_slow]
        field_simp [hT_pos.ne']
      have hprod : c_slow * |s - (k : ℝ) * T| ≤ ρ_L / 2 :=
        (mul_le_mul_of_nonneg_left hdist_t hc_slow_pos.le).trans_eq hcT
      linarith
    simpa only [dist_eq_norm] using
      (hρ_L_bd (u s) (hu_mem s) (u ((k : ℝ) * T)) (hu_mem _) hlt_ρ).le
  have hcomm_est : ∀ (B₁ B₂ : Ef →L[ℝ] Ef) (k : ℤ) (s : ℝ) (v : Ef),
      (abs (s / T - (k : ℝ)) ≤ 3 / 4 → ‖B₁ - B₂‖ ≤ δ_L) →
      ‖(deriv θ (s / T - (k : ℝ)) / T) • v + θ (s / T - (k : ℝ)) • (B₁ - B₂) v‖ ≤
        (C_θ / T + δ_L) * ‖v‖ := by
    intro B₁ B₂ k s v hB
    by_cases hout : 3 / 4 ≤ |s / T - (k : ℝ)|
    · rw [hθ_zero _ (by linarith), hθ_deriv_zero _ hout]
      simp only [zero_div, zero_smul, add_zero, norm_zero]
      positivity
    · push Not at hout
      have hdθ : |deriv θ (s / T - (k : ℝ)) / T| ≤ C_θ / T := by
        rw [abs_div, abs_of_pos hT_pos]
        exact div_le_div_of_nonneg_right (hθ_deriv_le _) hT_pos.le
      have hθ1 : |θ (s / T - (k : ℝ))| ≤ 1 := by
        rw [abs_of_nonneg (hθ_bounds _).1]
        exact (hθ_bounds _).2
      have h1 : ‖(deriv θ (s / T - (k : ℝ)) / T) • v‖ ≤ (C_θ / T) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hdθ (norm_nonneg v)
      have h2 : ‖θ (s / T - (k : ℝ)) • (B₁ - B₂) v‖ ≤ 1 * (δ_L * ‖v‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hθ1
          (((B₁ - B₂).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hB hout.le) (norm_nonneg v)))
          (norm_nonneg _) zero_le_one
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  choose G_k hGk_norm hGk_deriv hGk_uniq using
    fun k : ℤ ↦ haut (u ((k : ℝ) * T)) (hu_mem _) η hη
  let R₀_fun : ExpWeightedMap η Ef → ℝ → Ef := fun ξ τ ↦
    θ (τ / T - (⌊τ / T⌋ : ℝ)) • G_k ⌊τ / T⌋ ξ τ +
      θ (τ / T - ((⌊τ / T⌋ + 1 : ℤ) : ℝ)) • G_k (⌊τ / T⌋ + 1) ξ τ
  have hθ_scale_deriv : ∀ (k : ℤ) (τ : ℝ),
      HasDerivAt (fun s : ℝ ↦ θ (s / T - (k : ℝ))) (deriv θ (τ / T - (k : ℝ)) / T) τ := by
    intro k τ
    have hθd : HasDerivAt θ (deriv θ (τ / T - (k : ℝ))) (τ / T - (k : ℝ)) :=
      (hθ_smooth.differentiable (by simp) _).hasDerivAt
    exact (hθd.comp τ (((hasDerivAt_id τ).div_const T).sub
      (hasDerivAt_const τ (k : ℝ)))).congr_deriv (by ring)
  let errTerm : ExpWeightedMap η Ef → ℤ → ℝ → Ef := fun ξ k τ ↦
    (deriv θ (τ / T - (k : ℝ)) / T) • G_k k ξ τ +
      θ (τ / T - (k : ℝ)) • (L (u ((k : ℝ) * T)) - L (u τ)) (G_k k ξ τ)
  let E_fun : ExpWeightedMap η Ef → ℝ → Ef := fun ξ τ ↦
    errTerm ξ ⌊τ / T⌋ τ + errTerm ξ (⌊τ / T⌋ + 1) τ
  have hR₀_loc : ∀ (ξ : ExpWeightedMap η Ef) (τ₀ : ℝ),
      R₀_fun ξ =ᶠ[𝓝 τ₀] fun τ ↦
        θ (τ / T - ((⌊τ₀ / T⌋ - 1 : ℤ) : ℝ)) • G_k (⌊τ₀ / T⌋ - 1) ξ τ +
          θ (τ / T - (⌊τ₀ / T⌋ : ℝ)) • G_k ⌊τ₀ / T⌋ ξ τ +
          θ (τ / T - ((⌊τ₀ / T⌋ + 1 : ℤ) : ℝ)) • G_k (⌊τ₀ / T⌋ + 1) ξ τ +
          θ (τ / T - ((⌊τ₀ / T⌋ + 2 : ℤ) : ℝ)) • G_k (⌊τ₀ / T⌋ + 2) ξ τ := by
    intro ξ τ₀
    filter_upwards [Metric.ball_mem_nhds τ₀ (div_pos hT_pos (by norm_num : (0 : ℝ) < 12))]
      with τ hτ
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have hs : |τ / T - τ₀ / T| < 1 / 12 := by
      rw [show τ / T - τ₀ / T = (τ - τ₀) / T by ring, abs_div, abs_of_pos hT_pos]
      exact (div_lt_div_iff₀ hT_pos (by norm_num)).2 (by linarith)
    exact two_term_eq_four_term (τ / T) (τ₀ / T) hs
      (fun k ↦ θ (τ / T - (k : ℝ)) • G_k k ξ τ) (fun _ hk ↦ by simp [hθ_zero _ hk])
  have hd_piece : ∀ (ξ : ExpWeightedMap η Ef) (k : ℤ) (τ : ℝ),
      HasDerivAt (fun s ↦ θ (s / T - (k : ℝ)) • G_k k ξ s)
        ((deriv θ (τ / T - (k : ℝ)) / T) • G_k k ξ τ +
          θ (τ / T - (k : ℝ)) • (L (u ((k : ℝ) * T)) (G_k k ξ τ) + ξ τ)) τ := fun ξ k τ ↦ by
    refine ((hθ_scale_deriv k τ).smul (hGk_deriv k ξ τ)).congr_deriv ?_
    abel
  have hR₀_deriv : ∀ (ξ : ExpWeightedMap η Ef) (τ : ℝ),
      HasDerivAt (R₀_fun ξ) (L (u τ) (R₀_fun ξ τ) + ξ τ + E_fun ξ τ) τ := by
    intro ξ τ₀
    let m : ℤ := ⌊τ₀ / T⌋
    have hd_k : ∀ k : ℤ, HasDerivAt (fun τ ↦ θ (τ / T - (k : ℝ)) • G_k k ξ τ)
        (L (u τ₀) (θ (τ₀ / T - (k : ℝ)) • G_k k ξ τ₀) +
          θ (τ₀ / T - (k : ℝ)) • ξ τ₀ + errTerm ξ k τ₀) τ₀ := fun k ↦ by
      refine (hd_piece ξ k τ₀).congr_deriv ?_
      dsimp only [errTerm]
      simp only [sub_apply, map_smul, smul_add, smul_sub]
      abel
    have hd_loc := ((((hd_k (m - 1)).add (hd_k m)).add (hd_k (m + 1))).add
      (hd_k (m + 2))).congr_of_eventuallyEq (hR₀_loc ξ τ₀)
    have herr_zero : ∀ k : ℤ, 3 / 4 ≤ |τ₀ / T - (k : ℝ)| → errTerm ξ k τ₀ = 0 := by
      intro k hk
      have hθ0 : θ (τ₀ / T - (k : ℝ)) = 0 := hθ_zero _ (by linarith)
      have hdθ0 : deriv θ (τ₀ / T - (k : ℝ)) = 0 := hθ_deriv_zero _ hk
      simp [errTerm, hθ0, hdθ0]
    have h_mm1 : 3 / 4 ≤ |τ₀ / T - ((m - 1 : ℤ) : ℝ)| := by
      have hge : (m : ℝ) ≤ τ₀ / T := Int.floor_le (τ₀ / T)
      have hnn : 0 ≤ τ₀ / T - ((m - 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      rw [abs_of_nonneg hnn]
      push_cast
      linarith
    have h_m2 : 3 / 4 ≤ |τ₀ / T - ((m + 2 : ℤ) : ℝ)| := by
      have hlt : τ₀ / T < (m : ℝ) + 1 := Int.lt_floor_add_one (τ₀ / T)
      have hnp : τ₀ / T - ((m + 2 : ℤ) : ℝ) ≤ 0 := by
        push_cast
        linarith
      rw [abs_of_nonpos hnp]
      push_cast
      linarith
    have hθ_mm1 : θ (τ₀ / T - ((m - 1 : ℤ) : ℝ)) = 0 := hθ_zero _ (by linarith [h_mm1])
    have hθ_m2 : θ (τ₀ / T - ((m + 2 : ℤ) : ℝ)) = 0 := hθ_zero _ (by linarith [h_m2])
    have herr_mm1 : errTerm ξ (m - 1) τ₀ = 0 := herr_zero (m - 1) h_mm1
    have herr_m2 : errTerm ξ (m + 2) τ₀ = 0 := herr_zero (m + 2) h_m2
    refine hd_loc.congr_deriv ?_
    rw [hθ_mm1, hθ_m2, herr_mm1, herr_m2]
    dsimp only [R₀_fun, E_fun, m]
    simp only [zero_smul, map_zero, zero_add, add_zero]
    have hsum_ξ : θ (τ₀ / T - (⌊τ₀ / T⌋ : ℝ)) • ξ τ₀ +
        θ (τ₀ / T - ((⌊τ₀ / T⌋ + 1 : ℤ) : ℝ)) • ξ τ₀ = ξ τ₀ := by
      rw [← add_smul, hθ_sum (τ₀ / T), one_smul]
    calc _ = L (u τ₀) (θ (τ₀ / T - (⌊τ₀ / T⌋ : ℝ)) • G_k ⌊τ₀ / T⌋ ξ τ₀ +
              θ (τ₀ / T - ((⌊τ₀ / T⌋ + 1 : ℤ) : ℝ)) • G_k (⌊τ₀ / T⌋ + 1) ξ τ₀) +
            (θ (τ₀ / T - (⌊τ₀ / T⌋ : ℝ)) • ξ τ₀ +
              θ (τ₀ / T - ((⌊τ₀ / T⌋ + 1 : ℤ) : ℝ)) • ξ τ₀) +
            (errTerm ξ ⌊τ₀ / T⌋ τ₀ + errTerm ξ (⌊τ₀ / T⌋ + 1) τ₀) := by
          rw [map_add]
          abel
      _ = L (u τ₀) (R₀_fun ξ τ₀) + ξ τ₀ + E_fun ξ τ₀ := by
          dsimp only [R₀_fun, E_fun]
          rw [hsum_ξ]
  have hR₀_cont : ∀ ξ : ExpWeightedMap η Ef, Continuous (R₀_fun ξ) :=
    fun ξ ↦ continuous_iff_continuousAt.2 fun τ ↦ (hR₀_deriv ξ τ).continuousAt
  have hR₀_bound : ∀ (ξ : ExpWeightedMap η Ef) (τ : ℝ),
      Real.exp (-η * |τ|) * ‖R₀_fun ξ τ‖ ≤ M₀ * ‖ξ‖ := by
    intro ξ τ
    let k₀ : ℤ := ⌊τ / T⌋
    have hw_k : ∀ k : ℤ, Real.exp (-η * |τ|) * ‖G_k k ξ τ‖ ≤ M₀ * ‖ξ‖ := fun k ↦
      ((G_k k ξ).exp_neg_mul_norm_apply_le τ).trans
        (((G_k k).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right (hGk_norm k) (norm_nonneg ξ)))
    have hθ0_nn : 0 ≤ θ (τ / T - (k₀ : ℝ)) := (hθ_bounds _).1
    have hθ1_nn : 0 ≤ θ (τ / T - ((k₀ + 1 : ℤ) : ℝ)) := (hθ_bounds _).1
    have htri : ‖R₀_fun ξ τ‖ ≤
        θ (τ / T - (k₀ : ℝ)) * ‖G_k k₀ ξ τ‖ +
          θ (τ / T - ((k₀ + 1 : ℤ) : ℝ)) * ‖G_k (k₀ + 1) ξ τ‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ0_nn, Real.norm_of_nonneg hθ1_nn]
    calc Real.exp (-η * |τ|) * ‖R₀_fun ξ τ‖
        ≤ θ (τ / T - (k₀ : ℝ)) * (Real.exp (-η * |τ|) * ‖G_k k₀ ξ τ‖) +
            θ (τ / T - ((k₀ + 1 : ℤ) : ℝ)) * (Real.exp (-η * |τ|) * ‖G_k (k₀ + 1) ξ τ‖) :=
          (mul_le_mul_of_nonneg_left htri (Real.exp_nonneg _)).trans_eq (by ring)
      _ ≤ θ (τ / T - (k₀ : ℝ)) * (M₀ * ‖ξ‖) +
            θ (τ / T - ((k₀ + 1 : ℤ) : ℝ)) * (M₀ * ‖ξ‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (hw_k k₀) hθ0_nn)
            (mul_le_mul_of_nonneg_left (hw_k (k₀ + 1)) hθ1_nn)
      _ = M₀ * ‖ξ‖ := by rw [← add_mul, hθ_sum (τ / T), one_mul]
  let R₀ : ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef :=
    LinearMap.mkContinuous
      { toFun := fun ξ ↦ ExpWeightedMap.mkOfBound (R₀_fun ξ) (hR₀_cont ξ) (M₀ * ‖ξ‖) (hR₀_bound ξ)
        map_add' := fun _ _ ↦ ExpWeightedMap.ext fun τ ↦ by
          dsimp only [R₀_fun, ExpWeightedMap.mkOfBound_apply, ExpWeightedMap.add_apply]
          simp only [map_add, ExpWeightedMap.add_apply, smul_add]
          abel
        map_smul' := fun c _ ↦ ExpWeightedMap.ext fun τ ↦ by
          dsimp only [R₀_fun, ExpWeightedMap.mkOfBound_apply, RingHom.id_apply,
            ExpWeightedMap.smul_apply]
          simp only [map_smul, ExpWeightedMap.smul_apply, smul_comm c, smul_add] }
      M₀ fun ξ ↦ ExpWeightedMap.norm_mkOfBound_le _ _ _ (hR₀_bound ξ)
  have hR₀_norm : ‖R₀‖ ≤ M₀ := LinearMap.mkContinuous_norm_le _ hM₀_pos.le _
  have hE_cont : ∀ ξ : ExpWeightedMap η Ef, Continuous (E_fun ξ) := by
    intro ξ
    have heq : E_fun ξ = fun τ ↦ deriv (R₀_fun ξ) τ - L (u τ) (R₀_fun ξ τ) - ξ τ :=
      funext fun τ ↦ by
        rw [(hR₀_deriv ξ τ).deriv]
        abel
    rw [heq]
    have hd_cont : Continuous (deriv (R₀_fun ξ)) := by
      rw [continuous_iff_continuousAt]
      intro τ₀
      let m : ℤ := ⌊τ₀ / T⌋
      let f4 : ℝ → Ef := fun τ ↦
        θ (τ / T - ((m - 1 : ℤ) : ℝ)) • G_k (m - 1) ξ τ + θ (τ / T - (m : ℝ)) • G_k m ξ τ +
          θ (τ / T - ((m + 1 : ℤ) : ℝ)) • G_k (m + 1) ξ τ +
          θ (τ / T - ((m + 2 : ℤ) : ℝ)) • G_k (m + 2) ξ τ
      let g4 : ℤ → ℝ → Ef := fun k τ ↦
        (deriv θ (τ / T - (k : ℝ)) / T) • G_k k ξ τ +
          θ (τ / T - (k : ℝ)) • (L (u ((k : ℝ) * T)) (G_k k ξ τ) + ξ τ)
      have hd_each : ∀ k : ℤ, Continuous (g4 k) := fun k ↦
        (((((hθ_smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_deriv
          le_rfl).comp ((continuous_id.div_const T).sub continuous_const)).div_const T).smul
          (map_continuous (G_k k ξ))).add
          ((hθ_smooth.continuous.comp ((continuous_id.div_const T).sub continuous_const)).smul
            (((L (u ((k : ℝ) * T))).continuous.comp (map_continuous (G_k k ξ))).add
              (map_continuous ξ)))
      have hf4_deriv : ∀ τ : ℝ, HasDerivAt f4
          (g4 (m - 1) τ + g4 m τ + g4 (m + 1) τ + g4 (m + 2) τ) τ := fun τ ↦
        ((((hd_piece ξ (m - 1) τ).add (hd_piece ξ m τ)).add
          (hd_piece ξ (m + 1) τ)).add (hd_piece ξ (m + 2) τ))
      have hf4_cont : Continuous (deriv f4) := by
        rw [funext fun τ ↦ (hf4_deriv τ).deriv]
        exact (((hd_each (m - 1)).add (hd_each m)).add (hd_each (m + 1))).add (hd_each (m + 2))
      exact hf4_cont.continuousAt.congr (hR₀_loc ξ τ₀).deriv.symm
    exact (hd_cont.sub (hLu_cont.clm_apply (hR₀_cont ξ))).sub (map_continuous ξ)
  have herr_bound : ∀ (ξ : ExpWeightedMap η Ef) (k : ℤ) (τ : ℝ),
      Real.exp (-η * |τ|) * ‖errTerm ξ k τ‖ ≤ (1 / 4) * ‖ξ‖ := by
    intro ξ k τ
    have hw : Real.exp (-η * |τ|) * ‖G_k k ξ τ‖ ≤ M₀ * ‖ξ‖ :=
      ((G_k k ξ).exp_neg_mul_norm_apply_le τ).trans
        (((G_k k).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right (hGk_norm k) (norm_nonneg ξ)))
    have hpt := hcomm_est (L (u ((k : ℝ) * T))) (L (u τ)) k τ (G_k k ξ τ)
      fun hk ↦ norm_sub_rev (L (u ((k : ℝ) * T))) (L (u τ)) ▸ hL_drift τ k hk
    calc Real.exp (-η * |τ|) * ‖errTerm ξ k τ‖
        ≤ (C_θ / T + δ_L) * (Real.exp (-η * |τ|) * ‖G_k k ξ τ‖) :=
          (mul_le_mul_of_nonneg_left hpt (Real.exp_nonneg _)).trans_eq (by ring)
      _ ≤ ((C_θ / T + δ_L) * M₀) * ‖ξ‖ :=
          (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring)
      _ ≤ (1 / 4) * ‖ξ‖ := mul_le_mul_of_nonneg_right hcoeff_M (norm_nonneg ξ)
  have hE_bound : ∀ (ξ : ExpWeightedMap η Ef) (τ : ℝ),
      Real.exp (-η * |τ|) * ‖E_fun ξ τ‖ ≤ (1 / 2) * ‖ξ‖ := fun ξ τ ↦
    ((mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)).trans_eq
      (mul_add _ _ _)).trans
      ((add_le_add (herr_bound ξ ⌊τ / T⌋ τ) (herr_bound ξ (⌊τ / T⌋ + 1) τ)).trans_eq (by ring))
  let E_op : ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef :=
    LinearMap.mkContinuous
      { toFun := fun ξ ↦ ExpWeightedMap.mkOfBound (E_fun ξ) (hE_cont ξ)
          ((1 / 2) * ‖ξ‖) (hE_bound ξ)
        map_add' := fun _ _ ↦ ExpWeightedMap.ext fun τ ↦ by
          dsimp only [E_fun, errTerm, ExpWeightedMap.mkOfBound_apply, ExpWeightedMap.add_apply]
          simp only [map_add, ExpWeightedMap.add_apply, smul_add]
          abel
        map_smul' := fun c _ ↦ ExpWeightedMap.ext fun τ ↦ by
          dsimp only [E_fun, errTerm, ExpWeightedMap.mkOfBound_apply, RingHom.id_apply,
            ExpWeightedMap.smul_apply]
          simp only [map_smul, ExpWeightedMap.smul_apply, smul_comm c, smul_add] }
      (1 / 2) fun ξ ↦ ExpWeightedMap.norm_mkOfBound_le _ _ _ (hE_bound ξ)
  obtain ⟨J, hJ_inv, hJ_norm⟩ := exists_right_inv_add_id_of_norm_le_half E_op
    (LinearMap.mkContinuous_norm_le _ (by norm_num) _)
  let G_op : ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef := R₀.comp J
  have hG_norm : ‖G_op‖ ≤ 2 * M₀ :=
    (ContinuousLinearMap.opNorm_comp_le R₀ J).trans
      ((mul_le_mul hR₀_norm hJ_norm (norm_nonneg _) hM₀_pos.le).trans_eq (by ring))
  have hG_deriv : ∀ ξ : ExpWeightedMap η Ef, ∀ τ : ℝ,
      HasDerivAt (G_op ξ) (L (u τ) (G_op ξ τ) + ξ τ) τ := by
    intro ξ τ
    have hJξ : J ξ τ + E_fun (J ξ) τ = ξ τ :=
      congrArg (fun w : ExpWeightedMap η Ef ↦ w τ) (hJ_inv ξ)
    refine (hR₀_deriv (J ξ) τ).congr_deriv ?_
    change L (u τ) (G_op ξ τ) + J ξ τ + E_fun (J ξ) τ = L (u τ) (G_op ξ τ) + ξ τ
    rw [add_assoc, hJξ]
  refine ⟨G_op, hG_norm, hG_deriv, fun z ξ ↦ ⟨fun hz ↦ ?_, fun hEq τ ↦ hEq ▸ hG_deriv ξ τ⟩⟩
  let w : ExpWeightedMap η Ef := z - G_op ξ
  have hw_deriv : ∀ τ : ℝ, HasDerivAt w (L (u τ) (w τ)) τ := fun τ ↦ by
    refine ((hz τ).sub (hG_deriv ξ τ)).congr_deriv ?_
    simp only [w, ExpWeightedMap.sub_apply, map_sub]
    abel
  have hw_piece : ∀ (k : ℤ) (τ : ℝ),
      Real.exp (-η * |τ|) * ‖θ (τ / T - (k : ℝ)) • w τ‖ ≤ (1 / 4) * ‖w‖ := by
    intro k τ
    let zk : ExpWeightedMap η Ef := ExpWeightedMap.mkOfBound
      (fun s ↦ θ (s / T - (k : ℝ)) • w s)
      ((hθ_smooth.continuous.comp ((continuous_id.div_const T).sub continuous_const)).smul
        (map_continuous w))
      ‖w‖ fun s ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hθ_bounds _).1, ← mul_assoc,
          mul_comm (Real.exp (-η * |s|)), mul_assoc]
        exact (mul_le_mul (hθ_bounds _).2 (w.exp_neg_mul_norm_apply_le s)
          (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) zero_le_one).trans_eq (one_mul _)
    let gk_fun : ℝ → Ef := fun s ↦
      (deriv θ (s / T - (k : ℝ)) / T) • w s +
        θ (s / T - (k : ℝ)) • (L (u s) - L (u ((k : ℝ) * T))) (w s)
    have hgk_cont : Continuous gk_fun :=
      ((((((hθ_smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_deriv
        le_rfl).comp ((continuous_id.div_const T).sub continuous_const)).div_const T).smul
        (map_continuous w))).add
        ((hθ_smooth.continuous.comp ((continuous_id.div_const T).sub continuous_const)).smul
          ((hLu_cont.sub continuous_const).clm_apply (map_continuous w)))
    have hgk_bd : ∀ s : ℝ, Real.exp (-η * |s|) * ‖gk_fun s‖ ≤ (C_θ / T + δ_L) * ‖w‖ := fun s ↦ by
      have hpt := hcomm_est (L (u s)) (L (u ((k : ℝ) * T))) k s (w s) (hL_drift s k)
      exact ((mul_le_mul_of_nonneg_left hpt (Real.exp_nonneg _)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left (w.exp_neg_mul_norm_apply_le s) (by positivity))
    let gk : ExpWeightedMap η Ef :=
      ExpWeightedMap.mkOfBound gk_fun hgk_cont ((C_θ / T + δ_L) * ‖w‖) hgk_bd
    have hzk_eq : zk = G_k k gk := (hGk_uniq k zk gk).mp fun s ↦
      ((hθ_scale_deriv k s).smul (hw_deriv s)).congr_deriv (by
        dsimp only [zk, gk, gk_fun, ExpWeightedMap.mkOfBound_apply]
        simp only [sub_apply, map_smul, smul_sub]
        abel)
    have hgk_norm : ‖gk‖ ≤ (C_θ / T + δ_L) * ‖w‖ :=
      ExpWeightedMap.norm_mkOfBound_le _ _ _ hgk_bd
    calc Real.exp (-η * |τ|) * ‖θ (τ / T - (k : ℝ)) • w τ‖
        = Real.exp (-η * |τ|) * ‖G_k k gk τ‖ := by
          change Real.exp (-η * |τ|) * ‖zk τ‖ = _
          rw [hzk_eq]
      _ ≤ M₀ * ‖gk‖ := ((G_k k gk).exp_neg_mul_norm_apply_le τ).trans
          (((G_k k).le_opNorm gk).trans (mul_le_mul_of_nonneg_right (hGk_norm k) (norm_nonneg gk)))
      _ ≤ ((C_θ / T + δ_L) * M₀) * ‖w‖ :=
          (mul_le_mul_of_nonneg_left hgk_norm hM₀_pos.le).trans_eq (by ring)
      _ ≤ (1 / 4) * ‖w‖ := mul_le_mul_of_nonneg_right hcoeff_M (norm_nonneg w)
  have hw_norm : ‖w‖ ≤ (1 / 2) * ‖w‖ := by
    refine ExpWeightedMap.norm_le.2 fun τ ↦ ?_
    have hsplit : w τ = θ (τ / T - (⌊τ / T⌋ : ℝ)) • w τ +
        θ (τ / T - ((⌊τ / T⌋ + 1 : ℤ) : ℝ)) • w τ := by
      rw [← add_smul, hθ_sum (τ / T), one_smul]
    have htri : ‖w τ‖ ≤
        ‖θ (τ / T - (⌊τ / T⌋ : ℝ)) • w τ‖ + ‖θ (τ / T - ((⌊τ / T⌋ + 1 : ℤ) : ℝ)) • w τ‖ :=
      (congrArg norm hsplit).le.trans (norm_add_le _ _)
    exact ((mul_le_mul_of_nonneg_left htri (Real.exp_nonneg _)).trans_eq (mul_add _ _ _)).trans
      ((add_le_add (hw_piece ⌊τ / T⌋ τ) (hw_piece (⌊τ / T⌋ + 1) τ)).trans_eq (by ring))
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg w]))

/-- **Scale compatibility of weighted Green's operators.** If $G_1$ solves
$z'(\tau) = \mathcal{A}(\tau) z(\tau) + \xi(\tau)$ in $C_{\eta_1}(\mathbb{R}, E_f)$ and $G_2$ is
the unique solution operator in $C_{\eta_2}(\mathbb{R}, E_f)$ ($\eta_1 \le \eta_2$), then
$\mathrm{castLE}\,h_\eta\,(G_1 \xi) = G_2(\mathrm{castLE}\,h_\eta\,\xi)$. -/
theorem castLE_eq_of_hasDerivAt_expWeighted {Ef : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) {A_curve : ℝ → (Ef →L[ℝ] Ef)}
    {G₁ : ExpWeightedMap η₁ Ef →L[ℝ] ExpWeightedMap η₁ Ef}
    {G₂ : ExpWeightedMap η₂ Ef →L[ℝ] ExpWeightedMap η₂ Ef}
    (hG₁ : ∀ ξ : ExpWeightedMap η₁ Ef, ∀ τ : ℝ, HasDerivAt (G₁ ξ) (A_curve τ (G₁ ξ τ) + ξ τ) τ)
    (hG₂_uniq : ∀ z ξ : ExpWeightedMap η₂ Ef,
      (∀ τ : ℝ, HasDerivAt z (A_curve τ (z τ) + ξ τ) τ) ↔ z = G₂ ξ)
    (ξ : ExpWeightedMap η₁ Ef) :
    ExpWeightedMap.castLE hη (G₁ ξ) = G₂ (ExpWeightedMap.castLE hη ξ) :=
  (hG₂_uniq (ExpWeightedMap.castLE hη (G₁ ξ)) (ExpWeightedMap.castLE hη ξ)).mp (hG₁ ξ)

end SlowlyVaryingGreen

/-! ### Part 3: Domain-authentic `[Nontrivial]` witness -/

section Witness

/-- **Nontrivial slowly-varying Green's operator witness.** On any nontrivial finite-dimensional
real normed space $E_f$, the nonautonomous scalar-modulated operator family
$L(y) = -(2 + \sin y)\,\mathrm{id}_{E_f}$ over $K_{\mathrm{base}} = [-1, 1] \subseteq \mathbb{R}$
admits a bounded slowly-varying Green's operator $G_{\mathrm{op}} \ne 0$ on $C_0(\mathbb{R}, E_f)$
along a nonconstant oscillatory curve $u(\tau) = a \sin \tau$. -/
theorem exists_nontrivial_slowlyVarying_expWeightedGreenCLM (Ef : Type*)
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef] [Nontrivial Ef] :
    ∃ (α₀ M_K c_slow : ℝ) (u : ℝ → ℝ)
      (G_op : ExpWeightedMap 0 Ef →L[ℝ] ExpWeightedMap 0 Ef),
      0 < α₀ ∧ 1 ≤ M_K ∧ 0 < c_slow ∧
      Differentiable ℝ u ∧ u 0 ≠ u (Real.pi / 2) ∧
      (∀ τ : ℝ, u τ ∈ Icc (-1 : ℝ) 1) ∧ (∀ τ : ℝ, ‖deriv u τ‖ ≤ c_slow) ∧
      ‖G_op‖ ≤ M_K ∧ G_op ≠ 0 ∧
      (∀ ξ : ExpWeightedMap 0 Ef, ∀ τ : ℝ,
        HasDerivAt (G_op ξ) ((-(2 + Real.sin (u τ))) • G_op ξ τ + ξ τ) τ) := by
  let L : ℝ → (Ef →L[ℝ] Ef) := fun y ↦ (-(2 + Real.sin y)) • ContinuousLinearMap.id ℝ Ef
  have hL_cont : ContinuousOn L (Icc (-1 : ℝ) 1) :=
    ((continuous_const.add Real.continuous_sin).neg.smul continuous_const).continuousOn
  have hspec : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ complexifiedSpectrum (L y).toLinearMap, z.re ≠ 0 := by
    intro y _ z hz
    have hlin : (L y).toLinearMap = (-(2 + Real.sin y)) • (LinearMap.id : Ef →ₗ[ℝ] Ef) := rfl
    rw [hlin] at hz
    have hzeq := eq_coe_of_mem_complexifiedSpectrum_smul_id hz
    rw [hzeq, Complex.ofReal_re]
    linarith [Real.neg_one_le_sin y]
  obtain ⟨α₀, M_K, c_slow, hα₀, hMK, hc_slow, hgreen⟩ :=
    exists_slowlyVarying_expWeightedGreenCLM isCompact_Icc hL_cont hspec
  let a : ℝ := min (c_slow / 2) (1 / 2)
  have ha_pos : 0 < a := lt_min (half_pos hc_slow) (by norm_num)
  let u : ℝ → ℝ := fun τ ↦ a * Real.sin τ
  have hu_hasDeriv : ∀ τ : ℝ, HasDerivAt u (a * Real.cos τ) τ :=
    fun τ ↦ (Real.hasDerivAt_sin τ).const_mul a
  have hu_diff : Differentiable ℝ u := fun τ ↦ (hu_hasDeriv τ).differentiableAt
  have hu_mem : ∀ τ : ℝ, u τ ∈ Icc (-1 : ℝ) 1 := fun τ ↦ by
    have habs : |u τ| ≤ 1 := by
      dsimp only [u]
      rw [abs_mul, abs_of_pos ha_pos]
      have ha_le : a ≤ 1 / 2 := min_le_right _ _
      nlinarith [Real.abs_sin_le_one τ]
    exact abs_le.1 habs
  have hu_deriv_le : ∀ τ : ℝ, ‖deriv u τ‖ ≤ c_slow := fun τ ↦ by
    rw [(hu_hasDeriv τ).deriv, Real.norm_eq_abs, abs_mul, abs_of_pos ha_pos]
    have ha_le : a ≤ c_slow / 2 := min_le_left _ _
    nlinarith [Real.abs_cos_le_one τ]
  obtain ⟨G_op, hG_norm, hG_deriv, _⟩ := hgreen hu_diff hu_mem hu_deriv_le 0 ⟨le_rfl, hα₀.le⟩
  obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : Ef)
  let ξ₀ : ExpWeightedMap 0 Ef := ExpWeightedMap.mkOfBound (fun _ ↦ v₀) continuous_const ‖v₀‖
    fun _ ↦ by simp
  have hG_ne : G_op ≠ 0 := by
    intro h0
    have hd := hG_deriv ξ₀ 0
    rw [h0] at hd
    simp only [zero_apply, ExpWeightedMap.zero_apply, map_zero, zero_add] at hd
    have hv0_eq : ξ₀ 0 = 0 := hd.unique (hasDerivAt_const (0 : ℝ) (0 : Ef))
    exact hv₀_ne hv0_eq
  have hu_nonconst : u 0 ≠ u (Real.pi / 2) := by
    simp only [u, Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one]
    exact ha_pos.ne
  refine ⟨α₀, M_K, c_slow, u, G_op, hα₀, hMK, hc_slow, hu_diff, hu_nonconst, hu_mem,
    hu_deriv_le, hG_norm, hG_ne, fun ξ τ ↦ ?_⟩
  simpa only [L, smul_apply, ContinuousLinearMap.id_apply] using hG_deriv ξ τ

end Witness

end Dynamics
