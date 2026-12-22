module

public import PaperLib.Analysis.Complex.ProperHolomorphicDegree
public import PaperLib.Dynamics.Complex.QuadraticBoettcherExt

import PaperLib.Topology.Connected.ExteriorUniformization
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.FilledHull

/-!
# Global Quadratic Böttcher Coordinates, the Douady–Hubbard Map, and Mandelbrot Connectivity

This module constructs global dynamical Böttcher coordinates for $q_c(z) = z^2 + c$ down to the
critical Green level $G_{Q_c}(0)$ via iterative square-root halving, defines the Douady–Hubbard
map $\Phi(c) := \varphi_c(c)$ on $\mathbb{C} \setminus \mathcal{M}$, proves that $\Phi$ is a
conformal biholomorphism onto $\{w \in \mathbb{C} \mid 1 < \lVert w \rVert\}$, and deduces the
connectivity of the Mandelbrot set $\mathcal{M} \subseteq \mathbb{C}$.

## Main definitions

- `PaperLib.Dynamics.Complex.quadraticGreenSuperlevel`,
`PaperLib.Dynamics.Complex.exteriorAnnulus`, `PaperLib.Dynamics.Complex.quadraticBoettcherInv`,
`PaperLib.Dynamics.Complex.quadraticBoettcherCoord`, `PaperLib.Dynamics.Complex.douadyHubbardMap`.

## Main results

- `PaperLib.Dynamics.Complex.continuousOn_sqrt_branch_prod`,
  `PaperLib.Dynamics.Complex.exists_halved_boettcherInv`: square-root joint continuity and the
  halving extension step $A(e^R) \to A(e^{R/2})$.
- `PaperLib.Dynamics.Complex.bijOn_quadraticBoettcherInv`,
  `PaperLib.Dynamics.Complex.bijOn_quadraticBoettcherCoord`,
  `PaperLib.Dynamics.Complex.quadraticBoettcherCoord_quadraticMap`,
  `PaperLib.Dynamics.Complex.norm_quadraticBoettcherCoord_eq_exp_dynamicalGreen`,
  `PaperLib.Dynamics.Complex.continuousOn_quadraticBoettcherInv_prod`: global Böttcher properties.
- `PaperLib.Dynamics.Complex.norm_douadyHubbardMap_eq_exp`,
  `PaperLib.Dynamics.Complex.continuousOn_douadyHubbardMap`,
  `PaperLib.Dynamics.Complex.differentiableOn_douadyHubbardMap`,
  `PaperLib.Dynamics.Complex.douadyHubbardMap_eq_quadraticBoettcherExt_of_ten_lt`,
  `PaperLib.Dynamics.Complex.isCompact_preimage_douadyHubbardMap`,
  `PaperLib.Dynamics.Complex.multiplicityFiberCount_douadyHubbardMap_eq_one`,
  `PaperLib.Dynamics.Complex.bijOn_douadyHubbardMap`,
  `PaperLib.Dynamics.Complex.isConnected_mandelbrotSet`: uniformization and connectivity of
  $\mathcal{M}$.

## References

- A. Douady and J. H. Hubbard, *Itération des polynômes quadratiques complexes*,
  C. R. Acad. Sci. Paris Sér. I Math. **294** (1982), no. 3, 123–126.
- L. Carleson and T. W. Gamelin, *Complex Dynamics*, Springer, 1993, Ch. VIII, §1.
- J. Milnor, *Dynamics in One Complex Variable*, 3rd ed., Princeton Univ. Press, 2006, §18.
* Nicolae Mihalache, Francois Vigneron, *Factorization of the quadratic Misiurewicz-Thurston
  polynomials*, arXiv:2506.17662 (2025) (CC BY 4.0).
-/

public section

open Filter Function Metric Polynomial Set
open scoped Topology

namespace PaperLib.Dynamics.Complex

/-! ### Domains and Elementary Helpers -/

section DomainsAndHelpers

/-- The quadratic Green superlevel set $U_c(r) := \{z \in \mathbb{C} \mid G_{Q_c}(z) > r\}$. -/
@[expose] def quadraticGreenSuperlevel (c : ℂ) (r : ℝ) : Set ℂ :=
  {z : ℂ | r < (_root_.Complex.quadraticPoly c).dynamicalGreen z}

/-- Membership characterization for the quadratic Green superlevel set $U_c(r)$. -/
@[simp] theorem mem_quadraticGreenSuperlevel {c z : ℂ} {r : ℝ} :
    z ∈ quadraticGreenSuperlevel c r ↔ r < (_root_.Complex.quadraticPoly c).dynamicalGreen z :=
  Iff.rfl

/-- The exterior annulus $A(e^r) := \{w \in \mathbb{C} \mid \lVert w \rVert > \exp(r)\}$. -/
@[expose] def exteriorAnnulus (r : ℝ) : Set ℂ := {w : ℂ | Real.exp r < ‖w‖}

/-- Membership characterization for the exterior annulus $A(e^r)$. -/
@[simp] theorem mem_exteriorAnnulus {r : ℝ} {w : ℂ} :
    w ∈ exteriorAnnulus r ↔ Real.exp r < ‖w‖ := Iff.rfl

private lemma isOpen_exteriorAnnulus (r : ℝ) : IsOpen (exteriorAnnulus r) :=
  isOpen_lt continuous_const continuous_norm

private lemma exteriorAnnulus_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    exteriorAnnulus r₂ ⊆ exteriorAnnulus r₁ := fun _ hw ↦ (Real.exp_le_exp.mpr h).trans_lt hw

private lemma log_norm_gt_of_mem_exteriorAnnulus {r : ℝ} {w : ℂ} (hw : w ∈ exteriorAnnulus r) :
    r < Real.log ‖w‖ := by simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos r) hw

private lemma mem_exteriorAnnulus_of_log_lt {r : ℝ} {w : ℂ} (hw : 0 < ‖w‖)
    (h : r < Real.log ‖w‖) : w ∈ exteriorAnnulus r := by
  change Real.exp r < ‖w‖; simpa only [Real.exp_log hw] using Real.exp_lt_exp.mpr h

private lemma inv_mem_ball_of_mem_exteriorAnnulus {R : ℝ} {w : ℂ}
    (hw : w ∈ exteriorAnnulus (R / 2)) : w⁻¹ ∈ Metric.ball (0 : ℂ) (Real.exp (-(R / 2))) := by
  rw [mem_ball_zero_iff, norm_inv, Real.exp_neg]
  exact (inv_lt_inv₀ ((Real.exp_pos _).trans hw) (Real.exp_pos _)).mpr hw

private lemma inv_sq_mem_exteriorAnnulus {R : ℝ} {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) (Real.exp (-(R / 2)))) (hu0 : u ≠ 0) :
    (u ^ 2)⁻¹ ∈ exteriorAnnulus R := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0; change Real.exp R < ‖(u ^ 2)⁻¹‖
  rw [norm_inv, norm_pow, lt_inv_comm₀ (Real.exp_pos R) (pow_pos hu_pos 2),
    show (Real.exp R)⁻¹ = Real.exp (-(R / 2)) ^ 2 by
      rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring]
  exact pow_lt_pow_left₀ (mem_ball_zero_iff.mp hu) hu_pos.le two_ne_zero

private lemma sq_mem_exteriorAnnulus {R : ℝ} {w : ℂ} (hw : w ∈ exteriorAnnulus (R / 2)) :
    w ^ 2 ∈ exteriorAnnulus R := by
  change Real.exp R < ‖w ^ 2‖; rw [norm_pow, show Real.exp R = Real.exp (R / 2) ^ 2 by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring]
  exact pow_lt_pow_left₀ hw (Real.exp_pos _).le two_ne_zero

private lemma sq_mem_exteriorAnnulus_self {r : ℝ} (hr : 0 ≤ r) {w : ℂ}
    (hw : w ∈ exteriorAnnulus r) : w ^ 2 ∈ exteriorAnnulus r := by
  change Real.exp r < ‖w ^ 2‖; have : Real.exp r < ‖w‖ := hw; rw [norm_pow]
  nlinarith [Real.one_le_exp hr]

private lemma isConnected_exteriorAnnulus (r : ℝ) : IsConnected (exteriorAnnulus r) := by
  set S : Set ℂ := {s : ℂ | r < s.re}
  have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb hab ↦ by
    simp only [S, mem_ofPred_eq, _root_.Complex.add_re, _root_.Complex.real_smul,
      _root_.Complex.mul_re, _root_.Complex.ofReal_re, _root_.Complex.ofReal_im,
      zero_mul, sub_zero] at hx hy ⊢
    have h1 := mul_le_mul_of_nonneg_left (min_le_left x.re y.re) ha
    have h2 := mul_le_mul_of_nonneg_left (min_le_right x.re y.re) hb
    have h3 : r < (a + b) * min x.re y.re := by rw [hab, one_mul]; exact lt_min hx hy
    linarith
  have himg : _root_.Complex.exp '' S = exteriorAnnulus r := by
    ext w; simp only [mem_image, mem_ofPred_eq, S, exteriorAnnulus]
    exact ⟨by rintro ⟨s, hs, rfl⟩; rw [_root_.Complex.norm_exp]; exact Real.exp_lt_exp.mpr hs,
      fun hw ↦ ⟨_root_.Complex.log w, by
        rw [_root_.Complex.log_re]; exact log_norm_gt_of_mem_exteriorAnnulus hw,
        _root_.Complex.exp_log (norm_ne_zero_iff.mp ((Real.exp_pos r).trans hw).ne')⟩⟩
  rw [← himg]
  exact IsConnected.image ⟨⟨((r + 1 : ℝ) : ℂ), by simp [S]⟩, hS_conv.isPreconnected⟩
    _root_.Complex.exp _root_.Complex.continuous_exp.continuousOn

private lemma eqOn_exteriorAnnulus_of_eqOn_large {f g : ℂ → ℂ} {r M : ℝ} (hrM : r ≤ M)
    (hf : DifferentiableOn ℂ f (exteriorAnnulus r))
    (hg : DifferentiableOn ℂ g (exteriorAnnulus r))
    (heq : Set.EqOn f g (exteriorAnnulus M)) : Set.EqOn f g (exteriorAnnulus r) := by
  have hw₀M : ((Real.exp M + 1 : ℝ) : ℂ) ∈ exteriorAnnulus M := by
    change Real.exp M < ‖((Real.exp M + 1 : ℝ) : ℂ)‖
    rw [_root_.Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  exact (hf.analyticOnNhd (isOpen_exteriorAnnulus r)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (isOpen_exteriorAnnulus r)) (isConnected_exteriorAnnulus r).isPreconnected
    (exteriorAnnulus_mono hrM hw₀M)
    (Filter.mem_of_superset ((isOpen_exteriorAnnulus M).mem_nhds hw₀M) heq)

private lemma isSimplyConnected_ball (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (Metric.ball z₀ r) :=
  let _ := Convex.contractibleSpace (convex_ball z₀ r) (Metric.nonempty_ball.mpr hr)
  SimplyConnectedSpace.ofContractible _

private lemma eventually_cobounded_norm_gt (R : ℝ) :
    ∀ᶠ w : ℂ in Bornology.cobounded ℂ, R < ‖w‖ := tendsto_norm_cobounded_atTop.eventually_gt_atTop R

private lemma tendsto_inv_sq_cobounded :
    Tendsto (fun u : ℂ ↦ (u ^ 2)⁻¹) (𝓝[≠] (0 : ℂ)) (Bornology.cobounded ℂ) := by
  rw [(hasBasis_cobounded_compl_ball (0 : ℂ)).tendsto_right_iff]; intro R _
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ)
    (lt_min zero_lt_one (inv_pos.mpr (by positivity : 0 < max R 0 + 1)))] with u hu hu0
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0; have hu_lt := mem_ball_zero_iff.mp hu
  have h1 : ‖u‖ < 1 := hu_lt.trans_le (min_le_left _ _)
  have hinv := (lt_inv_comm₀ (by positivity : 0 < max R 0 + 1) hu_pos).mpr
    (hu_lt.trans_le (min_le_right _ _))
  have hsq : ‖u‖⁻¹ < (‖u‖ ^ 2)⁻¹ := (inv_lt_inv₀ hu_pos (pow_pos hu_pos 2)).mpr (by nlinarith)
  simp only [mem_compl_iff, mem_ball_zero_iff, norm_inv, norm_pow, not_lt]
  linarith [le_max_left R 0]

private lemma eq_one_of_pow_eq_one_of_isPreconnected {s : Set ℂ} {g : ℂ → ℂ} {n : ℕ}
    (hn : n ≠ 0) (hs : IsPreconnected s) (hg : ContinuousOn g s)
    (hpow : ∀ z ∈ s, g z ^ n = 1) {z₀ : ℂ} (hz₀ : z₀ ∈ s) (hg₀ : g z₀ = 1) :
    ∀ z ∈ s, g z = 1 := by
  let P : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.range n, w ^ j
  have hP_cont : Continuous P := by fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hP_cont.continuousAt ‖P 1‖
    (norm_pos_iff.mpr (by simp [P, hn]))
  have hP_ne : ∀ w ∈ Metric.ball (1 : ℂ) δ, P w ≠ 0 := fun w hw h0 ↦ by
    have hlt := hδ (by simpa [Metric.mem_ball] using hw)
    rw [h0, dist_zero_left] at hlt; exact lt_irrefl _ hlt
  have hzero_or : ∀ z ∈ s, g z = 1 ∨ P (g z) = 0 := fun z hz ↦
    (mul_eq_zero.mp (show (g z - 1) * P (g z) = 0 by
      have hgeom := mul_geom_sum (g z) n; have h1 := sub_eq_zero.mpr (hpow z hz)
      dsimp only [P]; linear_combination hgeom + h1)).imp sub_eq_zero.mp id
  have hsubU₁ : g '' s ⊆ Metric.ball (1 : ℂ) (δ / 2) :=
    (hs.image g hg).subset_left_of_subset_union Metric.isOpen_ball
      Metric.isClosed_closedBall.isOpen_compl
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 (Metric.ball_subset_closedBall h1)) (by
        rintro _ ⟨z, hz, rfl⟩
        rcases hzero_or z hz with h1 | hP0
        · left; rw [h1]; exact Metric.mem_ball_self (half_pos hδ_pos)
        · right
          exact fun hcb ↦ hP_ne _ (Metric.closedBall_subset_ball (half_lt_self hδ_pos) hcb) hP0)
      ⟨1, ⟨z₀, hz₀, hg₀⟩, Metric.mem_ball_self (half_pos hδ_pos)⟩
  exact fun z hz ↦ (hzero_or z hz).resolve_right fun hP0 ↦
    hP_ne (g z) (Metric.ball_subset_ball (half_le_self hδ_pos.le) (hsubU₁ ⟨z, hz, rfl⟩)) hP0

private lemma dynamicalGreen_quadraticMap (c z : ℂ) :
    (_root_.Complex.quadraticPoly c).dynamicalGreen (_root_.Complex.quadraticMap c z) =
      2 * (_root_.Complex.quadraticPoly c).dynamicalGreen z := by
  simpa only [_root_.Complex.eval_quadraticPoly, _root_.Complex.natDegree_quadraticPoly,
    Nat.cast_ofNat] using Polynomial.dynamicalGreen_eval (P := _root_.Complex.quadraticPoly c)
      (by simp) z

private lemma dynamicalGreen_iterate_quadraticMap (c : ℂ) (k : ℕ) (z : ℂ) :
    (_root_.Complex.quadraticPoly c).dynamicalGreen ((_root_.Complex.quadraticMap c)^[k] z) =
      (2 : ℝ) ^ k * (_root_.Complex.quadraticPoly c).dynamicalGreen z := by
  simpa only [_root_.Complex.eval_quadraticPoly_eq_quadraticMap,
    _root_.Complex.natDegree_quadraticPoly, Nat.cast_ofNat] using
    Polynomial.dynamicalGreen_iterate_eval (P := _root_.Complex.quadraticPoly c) (by simp) k z

private lemma dynamicalGreen_self_eq_two_mul_zero (c : ℂ) :
    (_root_.Complex.quadraticPoly c).dynamicalGreen c =
      2 * (_root_.Complex.quadraticPoly c).dynamicalGreen 0 := by
  simpa only [_root_.Complex.quadraticMap_zero_right] using dynamicalGreen_quadraticMap c 0

private lemma dynamicalGreen_zero_pos_of_notMem_mandelbrotSet {c : ℂ}
    (hc : c ∉ _root_.Complex.mandelbrotSet) :
    0 < (_root_.Complex.quadraticPoly c).dynamicalGreen 0 :=
  lt_of_le_of_ne (Polynomial.dynamicalGreen_nonneg (by simp) 0)
    (Ne.symm (mt _root_.Complex.mem_mandelbrotSet_iff_dynamicalGreen_eq_zero.mpr hc))

private lemma dynamicalGreen_zero_lt_exteriorBoettcherLevel {R : ℝ} (hR : 2 ≤ R) {c : ℂ}
    (hc : ‖c‖ ≤ R) :
    (_root_.Complex.quadraticPoly c).dynamicalGreen 0 < exteriorBoettcherLevel R := by
  have hG := abs_quadraticDynamicalGreen_sub_log_max_le hR hc 0
  rw [norm_zero, max_eq_left (by linarith)] at hG
  have hL : 2 * Real.log (R + 2) + 1 ≤ exteriorBoettcherLevel R := le_max_right _ _
  linarith [(abs_le.mp hG).2]

end DomainsAndHelpers

/-! ### Joint Continuity of Normalized Square-Root Branches -/

section SqrtJointContinuity

/-- Joint continuity of normalized square-root branches: if $K$ is jointly continuous and
nonvanishing on $U \times B(0, \rho)$ with $K(x, 0) = 1$, and for each $x \in U$ the slice
$u \mapsto L(x, u)$ is continuous on $B(0, \rho)$ with $L(x, 0) = 1$ and $L(x, u)^2 = K(x, u)$,
then $L$ is jointly continuous on $U \times B(0, \rho)$. -/
theorem continuousOn_sqrt_branch_prod {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    {ρ : ℝ} (hρ : 0 < ρ) {K L : X → ℂ → ℂ}
    (hK_cont : ContinuousOn (fun p : X × ℂ ↦ K p.1 p.2) (U ×ˢ Metric.ball (0 : ℂ) ρ))
    (hK0 : ∀ x ∈ U, K x 0 = 1)
    (hK_ne : ∀ x ∈ U, ∀ u ∈ Metric.ball (0 : ℂ) ρ, K x u ≠ 0)
    (hL_cont : ∀ x ∈ U, ContinuousOn (L x) (Metric.ball (0 : ℂ) ρ))
    (hL0 : ∀ x ∈ U, L x 0 = 1)
    (hL_sq : ∀ x ∈ U, ∀ u ∈ Metric.ball (0 : ℂ) ρ, (L x u) ^ 2 = K x u) :
    ContinuousOn (fun p : X × ℂ ↦ L p.1 p.2) (U ×ˢ Metric.ball (0 : ℂ) ρ) := by
  rintro ⟨c₀, u₀⟩ ⟨hc₀, hu₀⟩
  let r : ℝ := (‖u₀‖ + ρ) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg u₀, hρ]
  have hu₀_lt := mem_ball_zero_iff.mp hu₀
  have hu₀_r : u₀ ∈ Metric.ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; dsimp only [r]; linarith
  set D : Set ℂ := Metric.closedBall (0 : ℂ) r
  have hD_sub : D ⊆ Metric.ball (0 : ℂ) ρ :=
    Metric.closedBall_subset_ball (by dsimp only [r]; linarith)
  have h0D : (0 : ℂ) ∈ D := Metric.mem_closedBall_self hr_pos.le
  let Q : X × ℂ → ℂ := fun p ↦ K p.1 p.2 / K c₀ p.2
  have hUB_open : IsOpen (U ×ˢ Metric.ball (0 : ℂ) ρ) := hU.prod Metric.isOpen_ball
  have hQ_cont : ContinuousOn Q (U ×ˢ Metric.ball (0 : ℂ) ρ) :=
    hK_cont.div ((hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun u hu ↦ ⟨hc₀, hu⟩).comp continuousOn_snd fun _ hp ↦ hp.2)
      fun p hp ↦ hK_ne c₀ hc₀ p.2 hp.2
  have hW_open : IsOpen {p : X × ℂ | p ∈ U ×ˢ Metric.ball (0 : ℂ) ρ ∧ ‖Q p - 1‖ < 1 / 2} :=
    isOpen_iff_mem_nhds.mpr fun p ⟨hpUB, hpQ⟩ ↦ by
      filter_upwards [hUB_open.mem_nhds hpUB,
        ((hQ_cont.continuousAt (hUB_open.mem_nhds hpUB)).sub continuousAt_const).norm
          (isOpen_Iio.mem_nhds hpQ)] with q hq1 hq2; exact ⟨hq1, hq2⟩
  obtain ⟨V, V', hV_open, _, hc₀V, hDV', hVV'⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) r) hW_open (by
      rintro ⟨c, u⟩ ⟨hc, hu⟩; have hc_eq : c = c₀ := mem_singleton_iff.mp hc
      exact ⟨⟨hc_eq ▸ hc₀, hD_sub hu⟩, by simp [Q, hc_eq, div_self (hK_ne c₀ hc₀ u (hD_sub hu))]⟩)
  let S : ℂ → ℂ := fun z ↦ _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log z)
  have hQ_slit : ∀ c ∈ V, ∀ u ∈ D, Q (c, u) ∈ _root_.Complex.slitPlane := fun c hc u hu ↦ by
    have hnorm : ‖Q (c, u) - 1‖ < 1 / 2 := (hVV' (show (c, u) ∈ V ×ˢ V' from ⟨hc, hDV' hu⟩)).2
    have hre : -(1 / 2 : ℝ) < (Q (c, u) - 1).re := by
      linarith [neg_abs_le (Q (c, u) - 1).re, _root_.Complex.abs_re_le_norm (Q (c, u) - 1)]
    rw [_root_.Complex.mem_slitPlane_iff]; left
    simp only [_root_.Complex.sub_re, _root_.Complex.one_re] at hre; linarith
  have hformula : ∀ c ∈ V, ∀ u ∈ D, L c u = L c₀ u * S (Q (c, u)) := fun c hc ↦ by
    have hcU : c ∈ U := (hVV' (show (c, (0 : ℂ)) ∈ V ×ˢ V' from ⟨hc, hDV' h0D⟩)).1.1
    have hL₀_ne : ∀ u ∈ D, L c₀ u ≠ 0 := fun u hu h0 ↦ by
      have hsq := hL_sq c₀ hc₀ u (hD_sub hu); rw [h0, zero_pow two_ne_zero] at hsq
      exact hK_ne c₀ hc₀ u (hD_sub hu) hsq.symm
    have hQc : ContinuousOn (fun u ↦ Q (c, u)) D :=
      hQ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨hcU, hD_sub hu⟩
    have hlog : ContinuousOn (fun u ↦ _root_.Complex.log (Q (c, u))) D := fun u hu ↦
      ContinuousAt.comp_continuousWithinAt (f := fun u ↦ Q (c, u))
        (_root_.Complex.differentiableAt_log (hQ_slit c hc u hu)).continuousAt (hQc u hu)
    have hg1 := eq_one_of_pow_eq_one_of_isPreconnected two_ne_zero
      (convex_closedBall (0 : ℂ) r).isPreconnected
      (((hL_cont c hcU).mono hD_sub).div (((hL_cont c₀ hc₀).mono hD_sub).mul
        (_root_.Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hlog)))
        fun u hu ↦ mul_ne_zero (hL₀_ne u hu) (_root_.Complex.exp_ne_zero _))
      (fun u hu ↦ by
        change (L c u / (L c₀ u * S (Q (c, u)))) ^ 2 = 1
        have hS2 : (S (Q (c, u))) ^ 2 = Q (c, u) := by
          dsimp only [S]
          rw [sq, ← _root_.Complex.exp_add, show (1 / 2 : ℂ) * _root_.Complex.log (Q (c, u)) +
            (1 / 2 : ℂ) * _root_.Complex.log (Q (c, u)) = _root_.Complex.log (Q (c, u)) by ring,
            _root_.Complex.exp_log (_root_.Complex.slitPlane_ne_zero (hQ_slit c hc u hu))]
        rw [div_pow, mul_pow, hL_sq c hcU u (hD_sub hu), hL_sq c₀ hc₀ u (hD_sub hu), hS2]
        dsimp only [Q]
        rw [mul_div_cancel₀ _ (hK_ne c₀ hc₀ u (hD_sub hu)), div_self (hK_ne c hcU u (hD_sub hu))])
      h0D (by change L c 0 / (L c₀ 0 * S (Q (c, 0))) = 1
              simp [S, Q, hK0 c hcU, hK0 c₀ hc₀, hL0 c hcU, hL0 c₀ hc₀])
    exact fun u hu ↦
      (div_eq_one_iff_eq (mul_ne_zero (hL₀_ne u hu) (_root_.Complex.exp_ne_zero _))).mp (hg1 u hu)
  have hRHS_at : ContinuousAt (fun p : X × ℂ ↦ L c₀ p.2 * S (Q p)) (c₀, u₀) :=
    (((hL_cont c₀ hc₀).continuousAt (Metric.isOpen_ball.mem_nhds hu₀)).comp continuousAt_snd).mul
      ((_root_.Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (_root_.Complex.differentiableAt_log
          (hQ_slit c₀ (hc₀V rfl) u₀ (Metric.ball_subset_closedBall hu₀_r))).continuousAt)).comp
        (hQ_cont.continuousAt (hUB_open.mem_nhds ⟨hc₀, hu₀⟩)))
  exact (hRHS_at.congr (Filter.mem_of_superset
    ((hV_open.prod Metric.isOpen_ball).mem_nhds ⟨hc₀V rfl, hu₀_r⟩) fun p hp ↦
      (hformula p.1 hp.1 p.2 (Metric.ball_subset_closedBall hp.2)).symm)).continuousWithinAt

end SqrtJointContinuity

/-! ### Single Halving Step for the Inverse Böttcher Map -/

section HalvingStep

/-- Single halving step for the inverse dynamical Böttcher map: given a holomorphic bijection
$\psi \colon A(e^R) \to U_c(R)$ satisfying $G_{Q_c}(\psi(w)) = \log \lVert w \rVert$,
$q_c(\psi(w)) = \psi(w^2)$, and $\psi(w) / w \to 1$ at infinity with $R > 0$ and
$2 G_{Q_c}(0) \le R$, there exists a unique holomorphic extension $\tilde{\psi}$ to $A(e^{R/2})$
satisfying the same properties at radius $R / 2$, explicitly given by
$\tilde{\psi}(w) = w L(w^{-1})$ via the normalized holomorphic square root $L$ on
$B(0, e^{-R/2})$. -/
theorem exists_halved_boettcherInv {c : ℂ} {R : ℝ} (hR_pos : 0 < R)
    (hR_crit : 2 * (_root_.Complex.quadraticPoly c).dynamicalGreen 0 ≤ R)
    {ψ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (exteriorAnnulus R))
    (hψ_bij : Set.BijOn ψ (exteriorAnnulus R) (quadraticGreenSuperlevel c R))
    (hψ_green : ∀ w ∈ exteriorAnnulus R,
      (_root_.Complex.quadraticPoly c).dynamicalGreen (ψ w) = Real.log ‖w‖)
    (hψ_func : ∀ w ∈ exteriorAnnulus R, _root_.Complex.quadraticMap c (ψ w) = ψ (w ^ 2))
    (hψ_asymp : Tendsto (fun w : ℂ ↦ ψ w / w) (Bornology.cobounded ℂ) (𝓝 1)) :
    ∃ (ψ' L : ℂ → ℂ),
      DifferentiableOn ℂ L (Metric.ball (0 : ℂ) (Real.exp (-(R / 2)))) ∧
      L 0 = 1 ∧
      (∀ u ∈ Metric.ball (0 : ℂ) (Real.exp (-(R / 2))),
        (L u) ^ 2 = if u = 0 then 1 else u ^ 2 * (ψ (u ^ 2)⁻¹ - c)) ∧
      (∀ u ∈ Metric.ball (0 : ℂ) (Real.exp (-(R / 2))), L (-u) = L u) ∧
      (∀ w ∈ exteriorAnnulus (R / 2), ψ' w = w * L w⁻¹) ∧
      (∀ w ∈ exteriorAnnulus (R / 2), ψ' (-w) = -ψ' w) ∧
      DifferentiableOn ℂ ψ' (exteriorAnnulus (R / 2)) ∧
      Set.BijOn ψ' (exteriorAnnulus (R / 2)) (quadraticGreenSuperlevel c (R / 2)) ∧
      (∀ w ∈ exteriorAnnulus (R / 2),
        (_root_.Complex.quadraticPoly c).dynamicalGreen (ψ' w) = Real.log ‖w‖) ∧
      (∀ w ∈ exteriorAnnulus (R / 2), _root_.Complex.quadraticMap c (ψ' w) = ψ' (w ^ 2)) ∧
      Tendsto (fun w : ℂ ↦ ψ' w / w) (Bornology.cobounded ℂ) (𝓝 1) ∧
      Set.EqOn ψ' ψ (exteriorAnnulus R) ∧
      (∀ ψ₂ : ℂ → ℂ, DifferentiableOn ℂ ψ₂ (exteriorAnnulus (R / 2)) →
        Set.EqOn ψ₂ ψ (exteriorAnnulus R) → Set.EqOn ψ₂ ψ' (exteriorAnnulus (R / 2))) := by
  set ρ : ℝ := Real.exp (-(R / 2))
  have hρ_pos : 0 < ρ := Real.exp_pos _
  set B : Set ℂ := Metric.ball (0 : ℂ) ρ
  let K : ℂ → ℂ := fun u ↦ if u = 0 then 1 else u ^ 2 * (ψ (u ^ 2)⁻¹ - c)
  have hK_diff : DifferentiableOn ℂ K B := by
    rw [← _root_.Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.ball_mem_nhds (0 : ℂ) hρ_pos)]
    refine ⟨DifferentiableOn.congr (f := fun u : ℂ ↦ u ^ 2 * (ψ (u ^ 2)⁻¹ - c))
      (fun u hu ↦ ?_) (fun u hu ↦ by simp [K, show u ≠ 0 from hu.2]), ?_⟩
    · have hu_ne : u ≠ 0 := hu.2
      have hψ_at := hψ_diff.differentiableAt ((isOpen_exteriorAnnulus R).mem_nhds
        (inv_sq_mem_exteriorAnnulus hu.1 hu_ne))
      exact ((differentiableAt_id.pow 2).mul ((hψ_at.comp u
        ((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hu_ne))).sub
        (differentiableAt_const c))).differentiableWithinAt
    · have h2 : Tendsto (fun u : ℂ ↦ c * u ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        have hc : Continuous (fun u : ℂ ↦ c * u ^ 2) := continuous_const.mul (continuous_id.pow 2)
        simpa only [zero_pow two_ne_zero, mul_zero] using
          (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
      have hsub : Tendsto (fun u : ℂ ↦ ψ (u ^ 2)⁻¹ / (u ^ 2)⁻¹ - c * u ^ 2)
          (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
        simpa only [Function.comp_def, sub_zero] using
          (hψ_asymp.comp tendsto_inv_sq_cobounded).sub h2
      have hne_tend : Tendsto K (𝓝[≠] (0 : ℂ)) (𝓝 1) := hsub.congr'
        (Filter.mem_of_superset self_mem_nhdsWithin fun u hu ↦ by
          have hu0 : u ≠ 0 := hu; change _ = K u
          simp only [K, hu0, ite_false, div_inv_eq_mul]; ring)
      rw [ContinuousAt, show K 0 = 1 by simp [K], Metric.tendsto_nhds]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp hne_tend) ε hε))
      exact Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun u hu ↦ by
        by_cases hu0 : u = 0
        · simp [K, hu0, hε]
        · exact hδ hu hu0⟩
  have hK_ne : ∀ u ∈ B, K u ≠ 0 := fun u hu ↦ by
    by_cases hu0 : u = 0
    · simp [K, hu0]
    · intro h0; simp only [K, hu0, ite_false] at h0
      rcases mul_eq_zero.mp h0 with hsq0 | hsub0
      · exact pow_ne_zero 2 hu0 hsq0
      · have hcU : c ∈ quadraticGreenSuperlevel c R :=
          (sub_eq_zero.mp hsub0) ▸ hψ_bij.mapsTo (inv_sq_mem_exteriorAnnulus hu hu0)
        linarith [show R < (_root_.Complex.quadraticPoly c).dynamicalGreen c from hcU,
          dynamicalGreen_self_eq_two_mul_zero c]
  obtain ⟨L₀, hL₀_diff, hL₀_sq⟩ := TauCeti.exists_differentiableOn_pow_eq
    (isSimplyConnected_ball 0 hρ_pos) Metric.isOpen_ball hK_diff
    (by rintro ⟨u, hu, hu0⟩; exact hK_ne u hu hu0) two_ne_zero
  have h0B : (0 : ℂ) ∈ B := Metric.mem_ball_self hρ_pos
  have hL₀0_sq : L₀ 0 ^ 2 = 1 := by simpa [K] using hL₀_sq h0B
  have hL₀0_ne : L₀ 0 ≠ 0 := fun h0 ↦ by rw [h0] at hL₀0_sq; norm_num at hL₀0_sq
  let L : ℂ → ℂ := fun u ↦ (L₀ 0)⁻¹ * L₀ u
  have hL_diff : DifferentiableOn ℂ L B := hL₀_diff.const_mul (L₀ 0)⁻¹
  have hL0 : L 0 = 1 := inv_mul_cancel₀ hL₀0_ne
  have hL_sq : ∀ u ∈ B, (L u) ^ 2 = K u := fun u hu ↦ by
    dsimp only [L]; rw [mul_pow, inv_pow, hL₀0_sq, inv_one, one_mul]; exact hL₀_sq hu
  have hL_ne : ∀ u ∈ B, L u ≠ 0 := fun u hu h0 ↦ by
    have h := hL_sq u hu; rw [h0, zero_pow two_ne_zero] at h; exact hK_ne u hu h.symm
  have hL_even : ∀ u ∈ B, L (-u) = L u := by
    have hneg : Set.MapsTo Neg.neg B B := fun u hu ↦ by simpa [B, mem_ball_zero_iff] using hu
    have hg1 := eq_one_of_pow_eq_one_of_isPreconnected two_ne_zero
      (convex_ball (0 : ℂ) ρ).isPreconnected
      ((hL_diff.continuousOn.comp continuousOn_neg hneg).div hL_diff.continuousOn hL_ne)
      (fun u hu ↦ by
        change (L (-u) / L u) ^ 2 = 1
        rw [div_pow, hL_sq (-u) (hneg hu), hL_sq u hu,
          show K (-u) = K u by by_cases hu0 : u = 0 <;> simp [K, hu0], div_self (hK_ne u hu)])
      h0B (by simp [hL0])
    exact fun u hu ↦ (div_eq_one_iff_eq (hL_ne u hu)).mp (hg1 u hu)
  let ψ' : ℂ → ℂ := fun w ↦ w * L w⁻¹
  have hψ'_odd : ∀ w ∈ exteriorAnnulus (R / 2), ψ' (-w) = -ψ' w := fun w hw ↦ by
    dsimp only [ψ']; rw [inv_neg, hL_even w⁻¹ (inv_mem_ball_of_mem_exteriorAnnulus hw), neg_mul]
  have hψ'_diff : DifferentiableOn ℂ ψ' (exteriorAnnulus (R / 2)) := fun w hw ↦
    (differentiableAt_id.mul ((hL_diff.differentiableAt
      (Metric.isOpen_ball.mem_nhds (inv_mem_ball_of_mem_exteriorAnnulus hw))).comp w
      (differentiableAt_inv (norm_ne_zero_iff.mp ((Real.exp_pos _).trans hw).ne')))
      |>.differentiableWithinAt)
  have hψ'_func_orig : ∀ w ∈ exteriorAnnulus (R / 2),
      _root_.Complex.quadraticMap c (ψ' w) = ψ (w ^ 2) := fun w hw ↦ by
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp ((Real.exp_pos _).trans hw).ne'
    rw [_root_.Complex.quadraticMap_def]; dsimp only [ψ']
    rw [mul_pow, hL_sq w⁻¹ (inv_mem_ball_of_mem_exteriorAnnulus hw)]
    simp only [K, inv_ne_zero hw_ne, ite_false, inv_pow, inv_inv]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hw_ne), one_mul, sub_add_cancel]
  have hψ'_green : ∀ w ∈ exteriorAnnulus (R / 2),
      (_root_.Complex.quadraticPoly c).dynamicalGreen (ψ' w) = Real.log ‖w‖ := fun w hw ↦ by
    have h2 : 2 * (_root_.Complex.quadraticPoly c).dynamicalGreen (ψ' w) = 2 * Real.log ‖w‖ := by
      rw [← dynamicalGreen_quadraticMap c (ψ' w), hψ'_func_orig w hw,
        hψ_green (w ^ 2) (sq_mem_exteriorAnnulus hw), norm_pow, Real.log_pow]; push_cast; rfl
    linarith
  have hψ'_asymp : Tendsto (fun w : ℂ ↦ ψ' w / w) (Bornology.cobounded ℂ) (𝓝 1) := by
    have hL_tend : Tendsto (fun w : ℂ ↦ L w⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
      simpa only [Function.comp_def, hL0] using
        (hL_diff.continuousOn.continuousAt (Metric.ball_mem_nhds (0 : ℂ) hρ_pos)).tendsto.comp
          tendsto_inv₀_cobounded
    exact hL_tend.congr' (Filter.mem_of_superset (eventually_cobounded_norm_gt 0) fun w hw ↦
      (mul_div_cancel_left₀ (L w⁻¹) (norm_ne_zero_iff.mp hw.ne')).symm)
  have hAR_sub : exteriorAnnulus R ⊆ exteriorAnnulus (R / 2) := exteriorAnnulus_mono (by linarith)
  have hψ'_eq : Set.EqOn ψ' ψ (exteriorAnnulus R) := by
    have hψ_ne : ∀ w ∈ exteriorAnnulus R, ψ w ≠ 0 := fun w hw h0 ↦ by
      have hG := hψ_green w hw; rw [h0] at hG
      linarith [log_norm_gt_of_mem_exteriorAnnulus hw,
        Polynomial.dynamicalGreen_nonneg (P := _root_.Complex.quadraticPoly c) (by simp) 0]
    let q : ℂ → ℂ := fun w ↦ ψ' w / ψ w
    have hq_sq : ∀ w ∈ exteriorAnnulus R, q w ^ 2 = 1 := fun w hw ↦ by
      have h1 := hψ'_func_orig w (hAR_sub hw); have h2 := hψ_func w hw
      rw [_root_.Complex.quadraticMap_def] at h1 h2; dsimp only [q]
      rw [div_pow, show ψ' w ^ 2 = ψ w ^ 2 by linear_combination h1 - h2,
        div_self (pow_ne_zero 2 (hψ_ne w hw))]
    have hq_tend : Tendsto q (Bornology.cobounded ℂ) (𝓝 1) := by
      have hdiv : Tendsto (fun w : ℂ ↦ (ψ' w / w) / (ψ w / w))
          (Bornology.cobounded ℂ) (𝓝 (1 / 1)) := hψ'_asymp.div hψ_asymp one_ne_zero
      rw [div_one] at hdiv; refine hdiv.congr' ?_
      filter_upwards [eventually_cobounded_norm_gt 0] with w hw
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw.ne'; dsimp only [q]; field_simp [hw_ne]
    obtain ⟨w₀, hw₀R, hw₀_lt⟩ := (eventually_cobounded_norm_gt (Real.exp R) |>.and
      ((Metric.tendsto_nhds.mp hq_tend) 1 zero_lt_one)).exists
    have hq_w₀ : q w₀ = 1 := (sq_eq_one_iff.mp (hq_sq w₀ hw₀R)).resolve_right fun hm1 ↦ by
      rw [dist_eq_norm, hm1, show (-1 : ℂ) - 1 = -2 by ring, norm_neg,
        _root_.Complex.norm_ofNat] at hw₀_lt; linarith
    have hq1 := eq_one_of_pow_eq_one_of_isPreconnected two_ne_zero
      (isConnected_exteriorAnnulus R).isPreconnected
      ((hψ'_diff.mono hAR_sub).continuousOn.div hψ_diff.continuousOn hψ_ne) hq_sq hw₀R hq_w₀
    exact fun w hw ↦ (div_eq_one_iff_eq (hψ_ne w hw)).mp (hq1 w hw)
  refine ⟨ψ', L, hL_diff, hL0, hL_sq, hL_even, fun _ _ ↦ rfl, hψ'_odd, hψ'_diff,
    ⟨fun w hw ↦ by
        change R / 2 < (_root_.Complex.quadraticPoly c).dynamicalGreen (ψ' w)
        rw [hψ'_green w hw]; exact log_norm_gt_of_mem_exteriorAnnulus hw,
     fun w₁ hw₁ w₂ hw₂ heq ↦ by
        have hw_sq : w₁ ^ 2 = w₂ ^ 2 := hψ_bij.injOn (sq_mem_exteriorAnnulus hw₁)
          (sq_mem_exteriorAnnulus hw₂) (by rw [← hψ'_func_orig w₁ hw₁, ← hψ'_func_orig w₂ hw₂, heq])
        refine (sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq).resolve_right fun hm1 ↦ ?_
        have hneg : ψ' w₁ = -ψ' w₁ := by
          nth_rw 1 [heq]; rw [show w₂ = -w₁ by rw [hm1, neg_neg], hψ'_odd w₁ hw₁]
        have hG := hψ'_green w₁ hw₁; rw [show ψ' w₁ = 0 by linear_combination hneg / 2] at hG
        linarith [log_norm_gt_of_mem_exteriorAnnulus hw₁],
     fun z hz ↦ by
        obtain ⟨v, hvR, hv_eq⟩ := hψ_bij.surjOn (show _root_.Complex.quadraticMap c z ∈
            quadraticGreenSuperlevel c R by
          change R < _; rw [dynamicalGreen_quadraticMap]; linarith [show R / 2 < _ from hz])
        set w : ℂ := _root_.Complex.exp (_root_.Complex.log v / 2)
        have hw_sq : w ^ 2 = v := by
          dsimp only [w]; rw [sq, ← _root_.Complex.exp_add, add_halves,
            _root_.Complex.exp_log (norm_ne_zero_iff.mp ((Real.exp_pos R).trans hvR).ne')]
        have hw_mem : w ∈ exteriorAnnulus (R / 2) := by
          change Real.exp (R / 2) < ‖w‖
          have h1 : Real.exp (R / 2) ^ 2 < ‖w‖ ^ 2 := by
            rw [← norm_pow, hw_sq, ← Real.exp_natCast_mul]; push_cast
            rw [show (2 : ℝ) * (R / 2) = R by ring]; exact hvR
          nlinarith [norm_nonneg w, Real.exp_pos (R / 2)]
        have hsq_z : ψ' w ^ 2 = z ^ 2 := by
          have h1 := hψ'_func_orig w hw_mem
          rw [hw_sq, hv_eq, _root_.Complex.quadraticMap_def, _root_.Complex.quadraticMap_def] at h1
          linear_combination h1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_z with heq | hneg
        · exact ⟨w, hw_mem, heq⟩
        · exact ⟨-w, by simpa [exteriorAnnulus] using hw_mem,
            by rw [hψ'_odd w hw_mem, hneg, neg_neg]⟩⟩,
    hψ'_green, fun w hw ↦ (hψ'_func_orig w hw).trans (hψ'_eq (sq_mem_exteriorAnnulus hw)).symm,
    hψ'_asymp, hψ'_eq,
    fun ψ₂ hψ₂_diff hψ₂_eq ↦ eqOn_exteriorAnnulus_of_eqOn_large (by linarith) hψ₂_diff hψ'_diff
      fun w hw ↦ (hψ₂_eq hw).trans (hψ'_eq hw).symm⟩

end HalvingStep

/-! ### Global Dynamical Böttcher Uniformization and Joint Continuity -/

section GlobalBoettcher

private def IsBoettcherInvAt (c : ℂ) (r : ℝ) (ψ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ ψ (exteriorAnnulus r) ∧
  Set.BijOn ψ (exteriorAnnulus r) (quadraticGreenSuperlevel c r) ∧
  (∀ w ∈ exteriorAnnulus r,
    (_root_.Complex.quadraticPoly c).dynamicalGreen (ψ w) = Real.log ‖w‖) ∧
  (∀ w ∈ exteriorAnnulus r, _root_.Complex.quadraticMap c (ψ w) = ψ (w ^ 2)) ∧
  Tendsto (fun w : ℂ ↦ ψ w / w) (Bornology.cobounded ℂ) (𝓝 1)

private lemma exists_boettcherInv_at_level (c : ℂ) {r : ℝ}
    (hr : (_root_.Complex.quadraticPoly c).dynamicalGreen 0 < r) :
    ∃ ψ : ℂ → ℂ, IsBoettcherInvAt c r ψ ∧
      Set.EqOn ψ (quadraticBoettcherExtInv (max ‖c‖ 2) c)
        (exteriorAnnulus (max r (exteriorBoettcherLevel (max ‖c‖ 2)))) := by
  set R₀ : ℝ := max ‖c‖ 2
  have hR₀ : 2 ≤ R₀ := le_max_right _ _; have hcR₀ : ‖c‖ ≤ R₀ := le_max_left _ _
  set L₀ : ℝ := exteriorBoettcherLevel R₀
  have haux : ∀ (n : ℕ) (r : ℝ), (_root_.Complex.quadraticPoly c).dynamicalGreen 0 < r →
      L₀ ≤ (2 : ℝ) ^ n * r → ∃ ψ : ℂ → ℂ, IsBoettcherInvAt c r ψ ∧
        Set.EqOn ψ (quadraticBoettcherExtInv R₀ c) (exteriorAnnulus (max r L₀)) := fun n ↦ by
    induction n with
    | zero =>
      intro r _ hLr; simp only [pow_zero, one_mul] at hLr
      obtain ⟨hsuper, hbij, hleft, hright, hinv_diff, hasymp⟩ :=
        bijOn_quadraticBoettcherExt_superlevel hR₀ hcR₀
      let ψ : ℂ → ℂ := quadraticBoettcherExtInv R₀ c
      have hAr_sub : exteriorAnnulus r ⊆ exteriorAnnulus L₀ := exteriorAnnulus_mono hLr
      have hψ_green : ∀ w ∈ exteriorAnnulus L₀,
          (_root_.Complex.quadraticPoly c).dynamicalGreen (ψ w) = Real.log ‖w‖ := fun w hw ↦ by
        have hdom := hsuper (ψ w) (hbij.surjOn.mapsTo_invFunOn hw)
        have hnorm : Real.exp ((_root_.Complex.quadraticPoly c).dynamicalGreen (ψ w)) = ‖w‖ := by
          rw [← norm_quadraticBoettcherExt_eq_exp_dynamicalGreen (by linarith [hdom.1]) hdom.2,
            hright hw]
        rw [← hnorm, Real.log_exp]
      refine ⟨ψ, ⟨hinv_diff.mono hAr_sub,
        ⟨fun w hw ↦ by
            change r < (_root_.Complex.quadraticPoly c).dynamicalGreen (ψ w)
            rw [hψ_green w (hAr_sub hw)]; exact log_norm_gt_of_mem_exteriorAnnulus hw,
         fun w₁ hw₁ w₂ hw₂ heq ↦ by
            dsimp only [ψ] at heq; rw [← hright (hAr_sub hw₁), ← hright (hAr_sub hw₂), heq],
         fun z hz ↦ by
            have hzL₀ : L₀ < (_root_.Complex.quadraticPoly c).dynamicalGreen z := hLr.trans_lt hz
            have hdom := hsuper z hzL₀
            refine ⟨quadraticBoettcherExt c z, ?_, hleft hzL₀⟩
            change Real.exp r < ‖quadraticBoettcherExt c z‖
            rw [norm_quadraticBoettcherExt_eq_exp_dynamicalGreen (by linarith [hdom.1]) hdom.2]
            exact Real.exp_lt_exp.mpr hz⟩,
        fun w hw ↦ hψ_green w (hAr_sub hw),
        fun w hw ↦ by
          have hwL₀ := hAr_sub hw
          have hL₀_pos : 0 < L₀ := (Polynomial.dynamicalGreen_nonneg (by simp) 0).trans_lt
            (dynamicalGreen_zero_lt_exteriorBoettcherLevel hR₀ hcR₀)
          have hw2L₀ := sq_mem_exteriorAnnulus_self hL₀_pos.le hwL₀
          have hzU : L₀ < (_root_.Complex.quadraticPoly c).dynamicalGreen (ψ w) :=
            hbij.surjOn.mapsTo_invFunOn hwL₀
          have hdom := hsuper (ψ w) hzU
          refine hbij.injOn (by change L₀ < _; rw [dynamicalGreen_quadraticMap]; linarith)
            (hbij.surjOn.mapsTo_invFunOn hw2L₀) ?_
          rw [quadraticBoettcherExt_quadraticMap (by linarith [hdom.1]) hdom.2, hright hwL₀,
            hright hw2L₀],
        by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Filter.mem_of_superset (eventually_cobounded_norm_gt (Real.exp L₀)) hasymp)
            (tendsto_const_nhds.div_atTop tendsto_norm_cobounded_atTop :
              Tendsto (fun w : ℂ ↦ (4 : ℝ) / ‖w‖) (Bornology.cobounded ℂ) (𝓝 0))⟩,
        fun _ _ ↦ rfl⟩
    | succ n ih =>
      intro r hr hLr
      have hr_pos : 0 < r := (Polynomial.dynamicalGreen_nonneg (by simp) 0).trans_lt hr
      obtain ⟨ψ, ⟨hψ_diff, hψ_bij, hψ_green, hψ_func, hψ_asymp⟩, hψ_ext⟩ :=
        ih (2 * r) (by linarith) (by calc L₀ ≤ (2 : ℝ) ^ (n + 1) * r := hLr
          _ = (2 : ℝ) ^ n * (2 * r) := by rw [pow_succ]; ring)
      obtain ⟨ψ', _, _, _, _, _, _, _, hψ'_diff, hψ'_bij, hψ'_green, hψ'_func, hψ'_asymp,
        hψ'_eq, _⟩ := exists_halved_boettcherInv (R := 2 * r) (by linarith) (by linarith)
          hψ_diff hψ_bij hψ_green hψ_func hψ_asymp
      rw [show (2 * r) / 2 = r by ring] at hψ'_diff hψ'_bij hψ'_green hψ'_func
      exact ⟨ψ', ⟨hψ'_diff, hψ'_bij, hψ'_green, hψ'_func, hψ'_asymp⟩,
        eqOn_exteriorAnnulus_of_eqOn_large (max_le_max_right L₀ (by linarith))
          (hψ'_diff.mono (exteriorAnnulus_mono (le_max_left r L₀)))
          ((bijOn_quadraticBoettcherExt_superlevel hR₀ hcR₀).2.2.2.2.1.mono
            (exteriorAnnulus_mono (le_max_right r L₀)))
          fun w hw ↦ (hψ'_eq (exteriorAnnulus_mono (le_max_left (2 * r) L₀) hw)).trans (hψ_ext hw)⟩
  have hr_pos : 0 < r := (Polynomial.dynamicalGreen_nonneg (by simp) 0).trans_lt hr
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hr_pos) L₀).exists
  exact haux N r hr hN

private noncomputable def boettcherInvLevel (c : ℂ) (r : ℝ) : ℂ → ℂ := by
  classical
  exact if h : (_root_.Complex.quadraticPoly c).dynamicalGreen 0 < r then
    Classical.choose (exists_boettcherInv_at_level c h)
  else fun _ ↦ 0

private lemma boettcherInvLevel_spec {c : ℂ} {r : ℝ}
    (hr : (_root_.Complex.quadraticPoly c).dynamicalGreen 0 < r) :
    IsBoettcherInvAt c r (boettcherInvLevel c r) ∧
    Set.EqOn (boettcherInvLevel c r) (quadraticBoettcherExtInv (max ‖c‖ 2) c)
      (exteriorAnnulus (max r (exteriorBoettcherLevel (max ‖c‖ 2)))) := by
  classical
  rw [boettcherInvLevel, dite_eq_left_of_eq_true (eq_true hr)]
  exact Classical.choose_spec (exists_boettcherInv_at_level c hr)

/-- Canonical global inverse dynamical Böttcher map
$\psi_c \colon A(e^{G_{Q_c}(0)}) \to U_c(G_{Q_c}(0))$ for the quadratic polynomial $q_c$. -/
noncomputable def quadraticBoettcherInv (c w : ℂ) : ℂ :=
  boettcherInvLevel c (((_root_.Complex.quadraticPoly c).dynamicalGreen 0 + Real.log ‖w‖) / 2) w

/-- Canonical global dynamical Böttcher coordinate
$\varphi_c \colon U_c(G_{Q_c}(0)) \to A(e^{G_{Q_c}(0)})$, defined as the inverse of
`quadraticBoettcherInv c` on $A(e^{G_{Q_c}(0)})$. -/
noncomputable def quadraticBoettcherCoord (c : ℂ) : ℂ → ℂ :=
  Function.invFunOn (quadraticBoettcherInv c)
    (exteriorAnnulus ((_root_.Complex.quadraticPoly c).dynamicalGreen 0))

private lemma quadraticBoettcherInv_eqOn_level {c : ℂ} {r : ℝ}
    (hr : (_root_.Complex.quadraticPoly c).dynamicalGreen 0 < r) :
    Set.EqOn (quadraticBoettcherInv c) (boettcherInvLevel c r) (exteriorAnnulus r) := fun w hw ↦ by
  have hlog := log_norm_gt_of_mem_exteriorAnnulus hw
  let r' : ℝ := ((_root_.Complex.quadraticPoly c).dynamicalGreen 0 + Real.log ‖w‖) / 2
  have h1 := boettcherInvLevel_spec (c := c) (r := r') (by dsimp only [r']; linarith)
  have h2 := boettcherInvLevel_spec hr
  exact eqOn_exteriorAnnulus_of_eqOn_large (le_max_left (max r' r) _)
    (h1.1.1.mono (exteriorAnnulus_mono (le_max_left _ _)))
    (h2.1.1.mono (exteriorAnnulus_mono (le_max_right _ _)))
    (fun w' hw' ↦
      (h1.2 (exteriorAnnulus_mono (max_le ((le_max_left r' r).trans (le_max_left _ _))
        (le_max_right _ _)) hw')).trans
      (h2.2 (exteriorAnnulus_mono (max_le ((le_max_right r' r).trans (le_max_left _ _))
        (le_max_right _ _)) hw')).symm)
    (mem_exteriorAnnulus_of_log_lt ((Real.exp_pos r).trans hw)
      (max_lt (by dsimp only [r']; linarith) hlog))

private lemma exists_mid_annulus {r : ℝ} {w : ℂ} (hw : w ∈ exteriorAnnulus r) :
    ∃ r' : ℝ, r < r' ∧ w ∈ exteriorAnnulus r' := by
  obtain ⟨r', hr', hlog⟩ := exists_between (log_norm_gt_of_mem_exteriorAnnulus hw)
  exact ⟨r', hr', mem_exteriorAnnulus_of_log_lt ((Real.exp_pos r).trans hw) hlog⟩

private lemma quadraticBoettcherInv_green {c w : ℂ}
    (hw : w ∈ exteriorAnnulus ((_root_.Complex.quadraticPoly c).dynamicalGreen 0)) :
    (_root_.Complex.quadraticPoly c).dynamicalGreen (quadraticBoettcherInv c w) =
      Real.log ‖w‖ := by
  obtain ⟨r, hr, hwr⟩ := exists_mid_annulus hw
  rw [quadraticBoettcherInv_eqOn_level hr hwr]; exact (boettcherInvLevel_spec hr).1.2.2.1 w hwr

private lemma quadraticBoettcherInv_func {c w : ℂ}
    (hw : w ∈ exteriorAnnulus ((_root_.Complex.quadraticPoly c).dynamicalGreen 0)) :
    _root_.Complex.quadraticMap c (quadraticBoettcherInv c w) =
      quadraticBoettcherInv c (w ^ 2) := by
  obtain ⟨r, hr, hwr⟩ := exists_mid_annulus hw
  have hw2r := sq_mem_exteriorAnnulus_self
    ((Polynomial.dynamicalGreen_nonneg (by simp) 0).trans hr.le) hwr
  rw [quadraticBoettcherInv_eqOn_level hr hwr, quadraticBoettcherInv_eqOn_level hr hw2r]
  exact (boettcherInvLevel_spec hr).1.2.2.2.1 w hwr

/-- The global inverse Böttcher map $\psi_c$ maps $A(e^{G_{Q_c}(0)})$ biholomorphically onto
$U_c(G_{Q_c}(0))$ and agrees with $\psi^{\mathrm{ext}}_c$ on $A(e^{L_0(R)})$ whenever $R \ge 2$
and $\lVert c \rVert \le R$. -/
theorem bijOn_quadraticBoettcherInv (c : ℂ) :
    Set.BijOn (quadraticBoettcherInv c)
      (exteriorAnnulus ((_root_.Complex.quadraticPoly c).dynamicalGreen 0))
      (quadraticGreenSuperlevel c ((_root_.Complex.quadraticPoly c).dynamicalGreen 0)) ∧
    DifferentiableOn ℂ (quadraticBoettcherInv c)
      (exteriorAnnulus ((_root_.Complex.quadraticPoly c).dynamicalGreen 0)) ∧
    ∀ {R : ℝ}, 2 ≤ R → ‖c‖ ≤ R →
      Set.EqOn (quadraticBoettcherInv c) (quadraticBoettcherExtInv R c)
        (exteriorAnnulus (exteriorBoettcherLevel R)) := by
  set G₀ : ℝ := (_root_.Complex.quadraticPoly c).dynamicalGreen 0
  have hdiff : DifferentiableOn ℂ (quadraticBoettcherInv c) (exteriorAnnulus G₀) := fun w hw ↦ by
    obtain ⟨r, hr, hwr⟩ := exists_mid_annulus hw
    exact (((boettcherInvLevel_spec hr).1.1.differentiableAt
      ((isOpen_exteriorAnnulus r).mem_nhds hwr)).congr_of_eventuallyEq
      (Filter.mem_of_superset ((isOpen_exteriorAnnulus r).mem_nhds hwr)
        (quadraticBoettcherInv_eqOn_level hr))).differentiableWithinAt
  refine ⟨⟨fun w hw ↦ by
      change G₀ < (_root_.Complex.quadraticPoly c).dynamicalGreen (quadraticBoettcherInv c w)
      rw [quadraticBoettcherInv_green hw]; exact log_norm_gt_of_mem_exteriorAnnulus hw,
    fun w₁ hw₁ w₂ hw₂ heq ↦ by
      obtain ⟨r, hr, hlt⟩ := exists_between (lt_min (log_norm_gt_of_mem_exteriorAnnulus hw₁)
        (log_norm_gt_of_mem_exteriorAnnulus hw₂))
      have hw₁r := mem_exteriorAnnulus_of_log_lt ((Real.exp_pos G₀).trans hw₁)
        (hlt.trans_le (min_le_left _ _))
      have hw₂r := mem_exteriorAnnulus_of_log_lt ((Real.exp_pos G₀).trans hw₂)
        (hlt.trans_le (min_le_right _ _))
      rw [quadraticBoettcherInv_eqOn_level hr hw₁r, quadraticBoettcherInv_eqOn_level hr hw₂r] at heq
      exact (boettcherInvLevel_spec hr).1.2.1.injOn hw₁r hw₂r heq,
    fun z hz ↦ by
      obtain ⟨r, hr, hzr⟩ := exists_between (show G₀ < _ from hz)
      obtain ⟨w, hwr, hwz⟩ := (boettcherInvLevel_spec hr).1.2.1.surjOn hzr
      exact ⟨w, exteriorAnnulus_mono hr.le hwr,
        (quadraticBoettcherInv_eqOn_level hr hwr).trans hwz⟩⟩,
    hdiff, fun {R} hR hcR ↦ ?_⟩
  have hG0_lt := dynamicalGreen_zero_lt_exteriorBoettcherLevel hR hcR
  set R₀ : ℝ := max ‖c‖ 2
  have hR₀ : 2 ≤ R₀ := le_max_right _ _; have hcR₀ : ‖c‖ ≤ R₀ := le_max_left _ _
  refine eqOn_exteriorAnnulus_of_eqOn_large
    (le_max_left (exteriorBoettcherLevel R) (exteriorBoettcherLevel R₀))
    (hdiff.mono (exteriorAnnulus_mono hG0_lt.le))
    (bijOn_quadraticBoettcherExt_superlevel hR hcR).2.2.2.2.1 fun w hw ↦ ?_
  have hwR := exteriorAnnulus_mono (le_max_left _ _) hw
  have hwR₀ := exteriorAnnulus_mono (le_max_right _ _) hw
  rw [(quadraticBoettcherInv_eqOn_level hG0_lt hwR).trans ((boettcherInvLevel_spec hG0_lt).2 hw)]
  obtain ⟨_, hbijR, _, hrightR, _, _⟩ := bijOn_quadraticBoettcherExt_superlevel hR hcR
  obtain ⟨hsuperR₀, hbijR₀, _, hrightR₀, _, _⟩ := bijOn_quadraticBoettcherExt_superlevel hR₀ hcR₀
  have hdom₀ : 16 < ‖quadraticBoettcherExtInv R₀ c w‖ ∧
      ‖c‖ < (3 / 2 : ℝ) * ‖quadraticBoettcherExtInv R₀ c w‖ :=
    hsuperR₀ _ (hbijR₀.surjOn.mapsTo_invFunOn hwR₀)
  have hz₀UR : exteriorBoettcherLevel R <
      (_root_.Complex.quadraticPoly c).dynamicalGreen (quadraticBoettcherExtInv R₀ c w) := by
    rw [← Real.exp_lt_exp,
      ← norm_quadraticBoettcherExt_eq_exp_dynamicalGreen (by linarith [hdom₀.1]) hdom₀.2,
      hrightR₀ hwR₀]
    exact hwR
  exact hbijR.injOn hz₀UR (hbijR.surjOn.mapsTo_invFunOn hwR)
    ((hrightR₀ hwR₀).trans (hrightR hwR).symm)

/-- The global dynamical Böttcher coordinate $\varphi_c$ maps $U_c(G_{Q_c}(0))$ biholomorphically
onto $A(e^{G_{Q_c}(0)})$, is two-sided inverse to $\psi_c$, and agrees with
$\varphi^{\mathrm{ext}}_c$ on $U_c(L_0(R))$ whenever $R \ge 2$ and $\lVert c \rVert \le R$. -/
theorem bijOn_quadraticBoettcherCoord (c : ℂ) :
    Set.BijOn (quadraticBoettcherCoord c)
      (quadraticGreenSuperlevel c ((_root_.Complex.quadraticPoly c).dynamicalGreen 0))
      (exteriorAnnulus ((_root_.Complex.quadraticPoly c).dynamicalGreen 0)) ∧
    DifferentiableOn ℂ (quadraticBoettcherCoord c)
      (quadraticGreenSuperlevel c ((_root_.Complex.quadraticPoly c).dynamicalGreen 0)) ∧
    Set.LeftInvOn (quadraticBoettcherCoord c) (quadraticBoettcherInv c)
      (exteriorAnnulus ((_root_.Complex.quadraticPoly c).dynamicalGreen 0)) ∧
    Set.RightInvOn (quadraticBoettcherCoord c) (quadraticBoettcherInv c)
      (quadraticGreenSuperlevel c ((_root_.Complex.quadraticPoly c).dynamicalGreen 0)) ∧
    ∀ {R : ℝ}, 2 ≤ R → ‖c‖ ≤ R →
      Set.EqOn (quadraticBoettcherCoord c) (quadraticBoettcherExt c)
        (quadraticGreenSuperlevel c (exteriorBoettcherLevel R)) := by
  set G₀ : ℝ := (_root_.Complex.quadraticPoly c).dynamicalGreen 0
  obtain ⟨hbijInv, hdiffInv, hextInv⟩ := bijOn_quadraticBoettcherInv c
  have hleft : Set.LeftInvOn (quadraticBoettcherCoord c) (quadraticBoettcherInv c)
      (exteriorAnnulus G₀) := hbijInv.injOn.leftInvOn_invFunOn
  have hright : Set.RightInvOn (quadraticBoettcherCoord c) (quadraticBoettcherInv c)
      (quadraticGreenSuperlevel c G₀) := hbijInv.surjOn.rightInvOn_invFunOn
  refine ⟨⟨hbijInv.surjOn.mapsTo_invFunOn,
    fun _ hz₁ _ hz₂ heq ↦ by rw [← hright hz₁, ← hright hz₂, heq],
    fun w hw ↦ ⟨quadraticBoettcherInv c w, hbijInv.mapsTo hw, hleft hw⟩⟩,
    by rw [← hbijInv.image_eq]; exact hdiffInv.invFunOn (isOpen_exteriorAnnulus G₀) hbijInv.injOn,
    hleft, hright, fun {R} hR hcR z hz ↦ ?_⟩
  obtain ⟨_, hbijExt, hleftExt, _, _, _⟩ := bijOn_quadraticBoettcherExt_superlevel hR hcR
  have hwR := hbijExt.mapsTo hz
  nth_rw 1 [← (hextInv hR hcR hwR).trans (hleftExt hz)]
  exact hleft (exteriorAnnulus_mono (dynamicalGreen_zero_lt_exteriorBoettcherLevel hR hcR).le hwR)

/-- Global Böttcher functional equation $\varphi_c(q_c(z)) = (\varphi_c(z))^2$ on
$U_c(G_{Q_c}(0))$. -/
theorem quadraticBoettcherCoord_quadraticMap {c z : ℂ}
    (hz : z ∈ quadraticGreenSuperlevel c ((_root_.Complex.quadraticPoly c).dynamicalGreen 0)) :
    quadraticBoettcherCoord c (_root_.Complex.quadraticMap c z) =
      (quadraticBoettcherCoord c z) ^ 2 := by
  obtain ⟨hbij, _, hleft, hright, _⟩ := bijOn_quadraticBoettcherCoord c
  have hw := hbij.mapsTo hz
  rw [show _root_.Complex.quadraticMap c z =
      quadraticBoettcherInv c ((quadraticBoettcherCoord c z) ^ 2) by
    rw [← quadraticBoettcherInv_func hw, hright hz],
    hleft (sq_mem_exteriorAnnulus_self (Polynomial.dynamicalGreen_nonneg (by simp) 0) hw)]

/-- Global Green norm identity $\lVert \varphi_c(z) \rVert = \exp(G_{Q_c}(z))$ on
$U_c(G_{Q_c}(0))$. -/
theorem norm_quadraticBoettcherCoord_eq_exp_dynamicalGreen {c z : ℂ}
    (hz : z ∈ quadraticGreenSuperlevel c ((_root_.Complex.quadraticPoly c).dynamicalGreen 0)) :
    ‖quadraticBoettcherCoord c z‖ =
      Real.exp ((_root_.Complex.quadraticPoly c).dynamicalGreen z) := by
  obtain ⟨hbij, _, _, hright, _⟩ := bijOn_quadraticBoettcherCoord c
  have hw := hbij.mapsTo hz
  rw [show (_root_.Complex.quadraticPoly c).dynamicalGreen z =
      Real.log ‖quadraticBoettcherCoord c z‖ by
    nth_rw 1 [← hright hz]; exact quadraticBoettcherInv_green hw,
    Real.exp_log ((Real.exp_pos _).trans hw)]

/-- Joint continuity of the global inverse Böttcher map $(c, w) \mapsto \psi_c(w)$ on
$U \times A(e^r)$ for every bounded open $U \subseteq \mathbb{C}$ and $r > 0$ with
$G_{Q_c}(0) < r$ for all $c \in U$. -/
theorem continuousOn_quadraticBoettcherInv_prod {U : Set ℂ} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) {r : ℝ} (hr_pos : 0 < r)
    (hr_gt : ∀ c ∈ U, (_root_.Complex.quadraticPoly c).dynamicalGreen 0 < r) :
    ContinuousOn (fun p : ℂ × ℂ ↦ quadraticBoettcherInv p.1 p.2) (U ×ˢ exteriorAnnulus r) := by
  obtain ⟨R', hR'⟩ := hU_bdd.subset_ball (0 : ℂ)
  set R : ℝ := max R' 2; have hR : 2 ≤ R := le_max_right _ _
  have hU_ball : U ⊆ Metric.ball (0 : ℂ) R := hR'.trans (Metric.ball_subset_ball (le_max_left _ _))
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hr_pos)
    (exteriorBoettcherLevel R)).exists
  suffices hstep : ∀ j : ℕ, j ≤ N →
      ContinuousOn (fun p : ℂ × ℂ ↦ quadraticBoettcherInv p.1 p.2)
        (U ×ˢ exteriorAnnulus ((2 : ℝ) ^ (N - j) * r)) by
    simpa only [Nat.sub_self, pow_zero, one_mul] using hstep N le_rfl
  intro j; induction j with
  | zero =>
    intro _; simp only [Nat.sub_zero]
    exact ((continuousOn_quadraticBoettcherExtInv_prod hR).mono
      (Set.prod_mono hU_ball (exteriorAnnulus_mono hN))).congr fun ⟨c, w⟩ ⟨hcU, hw⟩ ↦
        (bijOn_quadraticBoettcherInv c).2.2 hR (mem_ball_zero_iff.mp (hU_ball hcU)).le
          (exteriorAnnulus_mono hN hw)
  | succ j ih =>
    intro hj; have hIH := ih (Nat.lt_of_succ_le hj).le
    set Rj : ℝ := (2 : ℝ) ^ (N - j) * r
    have hsub_eq : N - j = (N - (j + 1)) + 1 := by omega
    have hRj_half : Rj / 2 = (2 : ℝ) ^ (N - (j + 1)) * r := by
      dsimp only [Rj]; rw [hsub_eq, pow_succ]; ring
    have hRj_ge_2r : 2 * r ≤ Rj := by
      dsimp only [Rj]; rw [hsub_eq, pow_succ]
      nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := N - (j + 1))]
    set ρ : ℝ := Real.exp (-(Rj / 2)); have hρ_pos : 0 < ρ := Real.exp_pos _
    let K : ℂ → ℂ → ℂ := fun c u ↦
      if u = 0 then 1 else u ^ 2 * (quadraticBoettcherInv c (u ^ 2)⁻¹ - c)
    have hL_ex : ∀ c : ℂ, ∃ Lc : ℂ → ℂ, c ∈ U →
        ContinuousOn Lc (Metric.ball (0 : ℂ) ρ) ∧ Lc 0 = 1 ∧
        (∀ u ∈ Metric.ball (0 : ℂ) ρ, (Lc u) ^ 2 = K c u) ∧
        (∀ w ∈ exteriorAnnulus (Rj / 2), quadraticBoettcherInv c w = w * Lc w⁻¹) := fun c ↦ by
      by_cases hcU : c ∈ U
      · have hGc_lt := hr_gt c hcU
        have hRj_gt : (_root_.Complex.quadraticPoly c).dynamicalGreen 0 < Rj := by linarith
        have hspec := (boettcherInvLevel_spec hRj_gt).1
        have hpsi_eq := quadraticBoettcherInv_eqOn_level hRj_gt
        have hasymp : Tendsto (fun w : ℂ ↦ quadraticBoettcherInv c w / w)
            (Bornology.cobounded ℂ) (𝓝 1) := by
          refine hspec.2.2.2.2.congr' ?_
          filter_upwards [eventually_cobounded_norm_gt (Real.exp Rj)] with w hw; rw [hpsi_eq hw]
        obtain ⟨ψ', Lc, hLc_diff, hLc0, hLc_sq, _, hψ'_form, _, _, _, _, _, _, _, huniq⟩ :=
          exists_halved_boettcherInv (by linarith) (by linarith)
            ((bijOn_quadraticBoettcherInv c).2.1.mono (exteriorAnnulus_mono hRj_gt.le))
            ⟨fun w hw ↦ hpsi_eq hw ▸ hspec.2.1.mapsTo hw,
             fun w₁ hw₁ w₂ hw₂ heq ↦ by
               rw [hpsi_eq hw₁, hpsi_eq hw₂] at heq; exact hspec.2.1.injOn hw₁ hw₂ heq,
             fun z hz ↦ by
               obtain ⟨w, hw, hwz⟩ := hspec.2.1.surjOn hz; exact ⟨w, hw, (hpsi_eq hw).trans hwz⟩⟩
            (fun w hw ↦ quadraticBoettcherInv_green (exteriorAnnulus_mono hRj_gt.le hw))
            (fun w hw ↦ quadraticBoettcherInv_func (exteriorAnnulus_mono hRj_gt.le hw)) hasymp
        have hψ'_eq := huniq (quadraticBoettcherInv c)
          ((bijOn_quadraticBoettcherInv c).2.1.mono (exteriorAnnulus_mono (by linarith)))
          (fun _ _ ↦ rfl)
        exact ⟨Lc, fun _ ↦ ⟨hLc_diff.continuousOn, hLc0, hLc_sq,
          fun w hw ↦ (hψ'_eq hw).trans (hψ'_form w hw)⟩⟩
      · exact ⟨fun _ ↦ 0, fun h ↦ (hcU h).elim⟩
    choose L hL_spec using hL_ex
    have hK_ne : ∀ c ∈ U, ∀ u ∈ Metric.ball (0 : ℂ) ρ, K c u ≠ 0 := fun c hcU u hu ↦ by
      by_cases hu0 : u = 0
      · simp [K, hu0]
      · intro h0; simp only [K, hu0, ite_false] at h0
        rcases mul_eq_zero.mp h0 with hsq0 | hsub0
        · exact pow_ne_zero 2 hu0 hsq0
        · have hmem := inv_sq_mem_exteriorAnnulus hu hu0
          have hG := quadraticBoettcherInv_green
            (exteriorAnnulus_mono (by linarith [hr_gt c hcU]) hmem)
          rw [sub_eq_zero.mp hsub0, dynamicalGreen_self_eq_two_mul_zero] at hG
          linarith [hr_gt c hcU, log_norm_gt_of_mem_exteriorAnnulus hmem]
    have hK_cont : ContinuousOn (fun p : ℂ × ℂ ↦ K p.1 p.2) (U ×ˢ Metric.ball (0 : ℂ) ρ) := by
      rintro ⟨c₀, u₀⟩ ⟨hc₀, hu₀⟩
      by_cases hu₀0 : u₀ = 0
      · subst hu₀0
        set ρ₀ : ℝ := min ρ (Real.exp (-(exteriorBoettcherLevel R / 2)))
        have hbound : ∀ p ∈ U ×ˢ Metric.ball (0 : ℂ) ρ₀,
            ‖K p.1 p.2 - 1‖ ≤ (4 + R) * ‖p.2‖ ^ 2 := fun ⟨c, u⟩ ⟨hcU, hu⟩ ↦ by
          by_cases hu0 : u = 0
          · simp [K, hu0]
          · have hu2_ext := inv_sq_mem_exteriorAnnulus
              (Metric.ball_subset_ball (min_le_right _ _) hu) hu0
            have hcR : ‖c‖ ≤ R := (mem_ball_zero_iff.mp (hU_ball hcU)).le
            have hinv_eq := (bijOn_quadraticBoettcherInv c).2.2 hR hcR hu2_ext
            have h1 : ‖quadraticBoettcherExtInv R c (u ^ 2)⁻¹ / (u ^ 2)⁻¹ - 1‖ ≤ 4 * ‖u‖ ^ 2 := by
              simpa only [norm_inv, norm_pow, div_inv_eq_mul] using
                (bijOn_quadraticBoettcherExt_superlevel hR hcR).2.2.2.2.2 _ hu2_ext
            have h2 : ‖c * u ^ 2‖ ≤ R * ‖u‖ ^ 2 := by
              rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right hcR (sq_nonneg _)
            rw [show K c u - 1 =
              (quadraticBoettcherExtInv R c (u ^ 2)⁻¹ / (u ^ 2)⁻¹ - 1) - c * u ^ 2
              by simp only [K, hu0, ite_false, hinv_eq, div_inv_eq_mul]; ring]
            linarith [norm_sub_le (quadraticBoettcherExtInv R c (u ^ 2)⁻¹ / (u ^ 2)⁻¹ - 1)
              (c * u ^ 2)]
        rw [ContinuousWithinAt, show K c₀ 0 = 1 by simp [K], tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (eventually_nhdsWithin_of_eventually_nhds (Filter.mem_of_superset
            ((hU_open.prod Metric.isOpen_ball).mem_nhds
              ⟨hc₀, Metric.mem_ball_self (lt_min hρ_pos (Real.exp_pos _))⟩) hbound))
          (by simpa only [ContinuousAt, norm_zero, zero_pow two_ne_zero, mul_zero] using
            (((continuous_snd.norm.fun_pow 2).const_mul (4 + R)).continuousAt
              (x := (c₀, (0 : ℂ)))).tendsto.mono_left nhdsWithin_le_nhds)
      · have hcomp : ContinuousAt (fun p : ℂ × ℂ ↦ quadraticBoettcherInv p.1 (p.2 ^ 2)⁻¹)
            (c₀, u₀) :=
          ContinuousAt.comp (g := fun p : ℂ × ℂ ↦ quadraticBoettcherInv p.1 p.2)
            (f := fun p : ℂ × ℂ ↦ (p.1, (p.2 ^ 2)⁻¹))
            (hIH.continuousAt ((hU_open.prod (isOpen_exteriorAnnulus Rj)).mem_nhds
              (show (c₀, (u₀ ^ 2)⁻¹) ∈ _ from ⟨hc₀, inv_sq_mem_exteriorAnnulus hu₀ hu₀0⟩)))
            (continuousAt_fst.prodMk ((continuousAt_snd.fun_pow 2).inv₀ (pow_ne_zero 2 hu₀0)))
        have hraw : ContinuousAt
            (fun p : ℂ × ℂ ↦ p.2 ^ 2 * (quadraticBoettcherInv p.1 (p.2 ^ 2)⁻¹ - p.1))
            (c₀, u₀) := (continuousAt_snd.fun_pow 2).mul (hcomp.sub continuousAt_fst)
        have heq : (fun p : ℂ × ℂ ↦ K p.1 p.2) =ᶠ[𝓝 (c₀, u₀)]
            (fun p : ℂ × ℂ ↦ p.2 ^ 2 * (quadraticBoettcherInv p.1 (p.2 ^ 2)⁻¹ - p.1)) :=
          Filter.mem_of_superset
            ((hU_open.prod (Metric.isOpen_ball.sdiff isClosed_singleton)).mem_nhds ⟨hc₀, hu₀, hu₀0⟩)
            fun p hp ↦ by
              have hp0 : p.2 ≠ 0 := hp.2.2; change K p.1 p.2 = _; simp only [K, hp0, ite_false]
        exact (hraw.congr heq.symm).continuousWithinAt
    have hL_cont := continuousOn_sqrt_branch_prod hU_open hρ_pos hK_cont
      (fun _ _ ↦ by simp [K]) hK_ne (fun c hc ↦ (hL_spec c hc).1)
      (fun c hc ↦ (hL_spec c hc).2.1) (fun c hc ↦ (hL_spec c hc).2.2.1)
    rw [← hRj_half]
    have hinv_cont : ContinuousOn (fun p : ℂ × ℂ ↦ p.2⁻¹) (U ×ˢ exteriorAnnulus (Rj / 2)) :=
      continuousOn_snd.inv₀ fun p hp ↦ norm_ne_zero_iff.mp ((Real.exp_pos _).trans hp.2).ne'
    exact (continuousOn_snd.mul (hL_cont.comp (continuousOn_fst.prodMk hinv_cont)
      fun p hp ↦ ⟨hp.1, inv_mem_ball_of_mem_exteriorAnnulus hp.2⟩)).congr
      fun p hp ↦ (hL_spec p.1 hp.1).2.2.2 p.2 hp.2

end GlobalBoettcher

/-! ### The Douady–Hubbard Uniformizing Map and Connectivity of the Mandelbrot Set -/

section DouadyHubbard

/-- The Douady–Hubbard uniformizing map $\Phi(c) := \varphi_c(c)$ on
$\mathbb{C} \setminus \mathcal{M}$. -/
@[expose] noncomputable def douadyHubbardMap (c : ℂ) : ℂ :=
  quadraticBoettcherCoord c c

private lemma self_mem_superlevel_of_notMem_mandelbrotSet {c : ℂ}
    (hc : c ∉ _root_.Complex.mandelbrotSet) :
    c ∈ quadraticGreenSuperlevel c ((_root_.Complex.quadraticPoly c).dynamicalGreen 0) := by
  change (_root_.Complex.quadraticPoly c).dynamicalGreen 0 < _
  rw [dynamicalGreen_self_eq_two_mul_zero]
  linarith [dynamicalGreen_zero_pos_of_notMem_mandelbrotSet hc]

/-- Modulus identity $\lVert \Phi(c) \rVert = \exp(2 G_{Q_c}(0))$ for
$c \in \mathbb{C} \setminus \mathcal{M}$. -/
theorem norm_douadyHubbardMap_eq_exp {c : ℂ} (hc : c ∉ _root_.Complex.mandelbrotSet) :
    ‖douadyHubbardMap c‖ = Real.exp (2 * (_root_.Complex.quadraticPoly c).dynamicalGreen 0) := by
  rw [douadyHubbardMap,
    norm_quadraticBoettcherCoord_eq_exp_dynamicalGreen
      (self_mem_superlevel_of_notMem_mandelbrotSet hc), dynamicalGreen_self_eq_two_mul_zero]

/-- Continuity of the Douady–Hubbard map $\Phi$ on $\mathbb{C} \setminus \mathcal{M}$. -/
theorem continuousOn_douadyHubbardMap :
    ContinuousOn douadyHubbardMap _root_.Complex.mandelbrotSetᶜ := by
  intro c₀ hc₀
  set ε : ℝ := (_root_.Complex.quadraticPoly c₀).dynamicalGreen 0
  have hε_pos : 0 < ε := dynamicalGreen_zero_pos_of_notMem_mandelbrotSet hc₀
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    continuous_quadraticDynamicalGreen_zero.continuousAt (ε / 4) (by linarith)
  have hG_bounds : ∀ c ∈ Metric.ball c₀ δ,
      (3 / 4 : ℝ) * ε < (_root_.Complex.quadraticPoly c).dynamicalGreen 0 ∧
      (_root_.Complex.quadraticPoly c).dynamicalGreen 0 < (5 / 4 : ℝ) * ε := fun c hc ↦ by
    rcases abs_lt.mp (by simpa only [Real.dist_eq] using hδ (Metric.mem_ball.mp hc)) with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  let r : ℝ := (5 / 4 : ℝ) * ε
  have hψ_cont := continuousOn_quadraticBoettcherInv_prod Metric.isOpen_ball Metric.isBounded_ball
    (show 0 < r by dsimp only [r]; linarith) fun c hc ↦ (hG_bounds c hc).2
  set Kann : Set ℂ := Metric.closedBall (0 : ℂ) (Real.exp ((5 / 2 : ℝ) * ε)) ∩
    {w : ℂ | Real.exp ((3 / 2 : ℝ) * ε) ≤ ‖w‖}
  have hKann_sub : Kann ⊆ exteriorAnnulus r := fun _ hw ↦
    (Real.exp_lt_exp.mpr (by dsimp only [r]; linarith)).trans_le hw.2
  have hnotM_ball : ∀ c ∈ Metric.ball c₀ δ, c ∉ _root_.Complex.mandelbrotSet := fun c hc ↦ by
    rw [_root_.Complex.mem_mandelbrotSet_iff_dynamicalGreen_eq_zero]; linarith [(hG_bounds c hc).1]
  suffices hcontAt : ContinuousAt douadyHubbardMap c₀ from hcontAt.continuousWithinAt
  rw [Metric.continuousAt_iff]; by_contra hnot; push Not at hnot
  obtain ⟨η, hη_pos, hη⟩ := hnot
  choose seq hseq_dist hseq_far using fun n : ℕ ↦
    hη (min δ (1 / ((n : ℝ) + 1))) (lt_min hδ_pos (by positivity))
  have hseq_ball : ∀ n, seq n ∈ Metric.ball c₀ δ := fun n ↦
    Metric.mem_ball.mpr ((hseq_dist n).trans_le (min_le_left _ _))
  have hseq_tend : Tendsto seq atTop (𝓝 c₀) := Metric.tendsto_atTop.mpr fun ρ hρ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hρ
    refine ⟨N, fun n hn ↦ ((hseq_dist n).trans_le (min_le_right _ _)).trans_le ?_ |>.trans hN⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hKann_cpt : IsCompact Kann :=
    (isCompact_closedBall (0 : ℂ) _).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨w₀, hw₀_Kann, φ, hφ_mono, hφ_tend⟩ := hKann_cpt.tendsto_subseq fun n ↦ by
    have hGb := hG_bounds (seq n) (hseq_ball n)
    have hnorm := norm_douadyHubbardMap_eq_exp (hnotM_ball _ (hseq_ball n))
    exact ⟨by rw [mem_closedBall_zero_iff, hnorm]; exact Real.exp_le_exp.mpr (by linarith),
      by change Real.exp _ ≤ ‖douadyHubbardMap (seq n)‖; rw [hnorm]
         exact Real.exp_le_exp.mpr (by linarith)⟩
  have hlim1 := (hψ_cont.continuousAt ((Metric.isOpen_ball.prod (isOpen_exteriorAnnulus r)).mem_nhds
    (show (c₀, w₀) ∈ Metric.ball c₀ δ ×ˢ exteriorAnnulus r from
      ⟨Metric.mem_ball_self hδ_pos, hKann_sub hw₀_Kann⟩))).tendsto.comp
    ((hseq_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_tend)
  have hlim2 : Tendsto (fun k ↦ quadraticBoettcherInv (seq (φ k)) (douadyHubbardMap (seq (φ k))))
      atTop (𝓝 c₀) := (hseq_tend.comp hφ_mono.tendsto_atTop).congr fun k ↦
    ((bijOn_quadraticBoettcherCoord (seq (φ k))).2.2.2.1
      (self_mem_superlevel_of_notMem_mandelbrotSet (hnotM_ball _ (hseq_ball (φ k))))).symm
  have hw₀_eq : w₀ = douadyHubbardMap c₀ := (bijOn_quadraticBoettcherInv c₀).1.injOn
    (exteriorAnnulus_mono (by dsimp only [r]; linarith) (hKann_sub hw₀_Kann))
    ((bijOn_quadraticBoettcherCoord c₀).1.mapsTo (self_mem_superlevel_of_notMem_mandelbrotSet hc₀))
    ((tendsto_nhds_unique hlim1 hlim2).trans
      ((bijOn_quadraticBoettcherCoord c₀).2.2.2.1
        (self_mem_superlevel_of_notMem_mandelbrotSet hc₀)).symm)
  rw [hw₀_eq] at hφ_tend
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hφ_tend) η hη_pos
  exact not_lt_of_ge (hseq_far (φ K)) (hK K le_rfl)

private lemma quadraticBoettcherCoord_iterate {c z : ℂ}
    (hz : z ∈ quadraticGreenSuperlevel c ((_root_.Complex.quadraticPoly c).dynamicalGreen 0))
    (k : ℕ) :
    quadraticBoettcherCoord c ((_root_.Complex.quadraticMap c)^[k] z) =
      (quadraticBoettcherCoord c z) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hiter_mem : (_root_.Complex.quadraticMap c)^[k] z ∈
        quadraticGreenSuperlevel c ((_root_.Complex.quadraticPoly c).dynamicalGreen 0) := by
      change (_root_.Complex.quadraticPoly c).dynamicalGreen 0 < _
      rw [dynamicalGreen_iterate_quadraticMap]
      have hz' : (_root_.Complex.quadraticPoly c).dynamicalGreen 0 <
          (_root_.Complex.quadraticPoly c).dynamicalGreen z := hz
      nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := k),
        Polynomial.dynamicalGreen_nonneg (P := _root_.Complex.quadraticPoly c) (by simp) 0]
    rw [Function.iterate_succ_apply', quadraticBoettcherCoord_quadraticMap hiter_mem, ih,
      ← pow_mul, pow_succ]

/-- Holomorphicity of the Douady–Hubbard map $\Phi$ on $\mathbb{C} \setminus \mathcal{M}$. -/
theorem differentiableOn_douadyHubbardMap :
    DifferentiableOn ℂ douadyHubbardMap _root_.Complex.mandelbrotSetᶜ := by
  intro c₀ hc₀
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.isOpen_iff.mp _root_.Complex.isClosed_mandelbrotSet.isOpen_compl c₀ hc₀
  set R : ℝ := max (‖c₀‖ + δ) 2; have hR : 2 ≤ R := le_max_right _ _
  have hG0_pos := dynamicalGreen_zero_pos_of_notMem_mandelbrotSet hc₀
  obtain ⟨k, hk⟩ := (tendsto_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (by linarith :
      0 < 2 * (_root_.Complex.quadraticPoly c₀).dynamicalGreen 0))
    (exteriorBoettcherLevel R + 1)).exists
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const (continuous_const.mul (continuous_const.mul
      continuous_quadraticDynamicalGreen_zero))).mem_nhds
        (show exteriorBoettcherLevel R < (2 : ℝ) ^ k * (2 * _) by linarith))
  set δ₁ : ℝ := min δ δ'; have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos hδ'_pos
  set B₁ : Set ℂ := Metric.ball c₀ δ₁
  have hB₁_sub : B₁ ⊆ _root_.Complex.mandelbrotSetᶜ :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hδ_sub
  have hB₁_norm : ∀ c ∈ B₁, ‖c‖ ≤ R := fun c hc ↦ by
    have hdist : ‖c - c₀‖ < δ := by
      simpa only [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_left _ _) hc
    have htri := norm_add_le (c - c₀) c₀; rw [sub_add_cancel] at htri
    exact (by linarith : ‖c‖ ≤ ‖c₀‖ + δ).trans (le_max_left _ _)
  have hB₁_iter_eq : ∀ c : ℂ, (_root_.Complex.mandelbrotPoly (k + 1)).eval c =
      (_root_.Complex.quadraticMap c)^[k] c := fun c ↦ by
    rw [_root_.Complex.eval_mandelbrotPoly, Function.iterate_succ_apply,
      _root_.Complex.quadraticMap_zero_right]
  have hB₁_super : ∀ c ∈ B₁, exteriorBoettcherLevel R <
      (_root_.Complex.quadraticPoly c).dynamicalGreen
        ((_root_.Complex.mandelbrotPoly (k + 1)).eval c) := fun c hc ↦ by
    rw [hB₁_iter_eq c, dynamicalGreen_iterate_quadraticMap, dynamicalGreen_self_eq_two_mul_zero]
    exact hδ' (Metric.ball_subset_ball (min_le_right _ _) hc)
  let g : ℂ → ℂ := fun c ↦ quadraticBoettcherExt c ((_root_.Complex.mandelbrotPoly (k + 1)).eval c)
  have hg_diff : DifferentiableOn ℂ g B₁ :=
    differentiableOn_quadraticBoettcherExt_mandelbrotPoly Metric.isOpen_ball fun c hc ↦ by
      have hdom := (bijOn_quadraticBoettcherExt_superlevel hR (hB₁_norm c hc)).1 _ (hB₁_super c hc)
      exact ⟨by linarith [hdom.1], hdom.2⟩
  have hg_eq_pow : ∀ c ∈ B₁, g c = (douadyHubbardMap c) ^ (2 ^ k) := fun c hc ↦ by
    dsimp only [g, douadyHubbardMap]
    rw [← (bijOn_quadraticBoettcherCoord c).2.2.2.2 hR (hB₁_norm c hc) (hB₁_super c hc),
      hB₁_iter_eq c,
      quadraticBoettcherCoord_iterate (self_mem_superlevel_of_notMem_mandelbrotSet (hB₁_sub hc)) k]
  have hΦ_ne : ∀ c ∈ B₁, douadyHubbardMap c ≠ 0 := fun c hc ↦ norm_ne_zero_iff.mp
    (by rw [norm_douadyHubbardMap_eq_exp (hB₁_sub hc)]; exact (Real.exp_pos _).ne')
  have hpow_ne : (2 ^ k : ℕ) ≠ 0 := pow_ne_zero k two_ne_zero
  obtain ⟨h₀, hh₀_diff, hh₀_pow_eq⟩ := TauCeti.exists_differentiableOn_pow_eq
    (isSimplyConnected_ball c₀ hδ₁_pos) Metric.isOpen_ball hg_diff
    (by rintro ⟨c, hc, hc0⟩; rw [hg_eq_pow c hc] at hc0; exact pow_ne_zero _ (hΦ_ne c hc) hc0)
    hpow_ne
  have hh₀_pow : ∀ c ∈ B₁, h₀ c ^ (2 ^ k) = g c := fun c hc ↦ hh₀_pow_eq hc
  have hc₀B₁ : c₀ ∈ B₁ := Metric.mem_ball_self hδ₁_pos
  have hh₀_ne : ∀ c ∈ B₁, h₀ c ≠ 0 := fun c hc h0 ↦ by
    have hp := hh₀_pow c hc; rw [h0, zero_pow hpow_ne, hg_eq_pow c hc] at hp
    exact pow_ne_zero _ (hΦ_ne c hc) hp.symm
  set ζ : ℂ := douadyHubbardMap c₀ / h₀ c₀
  have hζ_pow : ζ ^ (2 ^ k) = 1 := by
    dsimp only [ζ]
    rw [div_pow, hh₀_pow c₀ hc₀B₁, hg_eq_pow c₀ hc₀B₁, div_self (pow_ne_zero _ (hΦ_ne c₀ hc₀B₁))]
  have hh_ne : ∀ c ∈ B₁, ζ * h₀ c ≠ 0 := fun c hc ↦
    mul_ne_zero (div_ne_zero (hΦ_ne c₀ hc₀B₁) (hh₀_ne c₀ hc₀B₁)) (hh₀_ne c hc)
  have hq1 := eq_one_of_pow_eq_one_of_isPreconnected hpow_ne (convex_ball c₀ δ₁).isPreconnected
    ((continuousOn_douadyHubbardMap.mono hB₁_sub).div (hh₀_diff.const_mul ζ).continuousOn hh_ne)
    (fun c hc ↦ by
      change (douadyHubbardMap c / (ζ * h₀ c)) ^ (2 ^ k) = 1
      rw [div_pow, mul_pow, hζ_pow, one_mul, hh₀_pow c hc, hg_eq_pow c hc,
        div_self (pow_ne_zero _ (hΦ_ne c hc))])
    hc₀B₁ (by change douadyHubbardMap c₀ / (ζ * h₀ c₀) = 1
              rw [div_mul_cancel₀ _ (hh₀_ne c₀ hc₀B₁), div_self (hΦ_ne c₀ hc₀B₁)])
  exact (((hh₀_diff.const_mul ζ).differentiableAt (Metric.ball_mem_nhds c₀ hδ₁_pos))
    |>.congr_of_eventuallyEq (Filter.mem_of_superset (Metric.ball_mem_nhds c₀ hδ₁_pos) fun c hc ↦
      (div_eq_one_iff_eq (hh_ne c hc)).mp (hq1 c hc))).differentiableWithinAt

/-- Near infinity ($\lVert c \rVert > 10$), the Douady–Hubbard map agrees with the explicit
exterior Böttcher series $\varphi^{\mathrm{ext}}_c(c)$ and satisfies the quantitative asymptotic
bounds $\lVert \Phi(c) / c - 1 \rVert \le 4 / \lVert c \rVert$ and
$\frac{1}{2} \lVert c \rVert \le \lVert \Phi(c) \rVert \le 2 \lVert c \rVert$. -/
theorem douadyHubbardMap_eq_quadraticBoettcherExt_of_ten_lt {c : ℂ} (hc : 10 < ‖c‖) :
    c ∉ _root_.Complex.mandelbrotSet ∧
    douadyHubbardMap c = quadraticBoettcherExt c c ∧
    ‖douadyHubbardMap c / c - 1‖ ≤ 4 / ‖c‖ ∧
    ‖c‖ / 2 ≤ ‖douadyHubbardMap c‖ ∧
    ‖douadyHubbardMap c‖ ≤ 2 * ‖c‖ := by
  have hc_notM : c ∉ _root_.Complex.mandelbrotSet := fun hcM ↦ by
    linarith [_root_.Complex.norm_le_two_of_mem_mandelbrotSet hcM]
  set W : Set ℂ := exteriorAnnulus (Real.log (‖c‖ - 1))
  have hW_mem : ∀ z : ℂ, z ∈ W ↔ ‖c‖ - 1 < ‖z‖ := fun z ↦ by
    simp only [W, exteriorAnnulus, mem_ofPred_eq, Real.exp_log (by linarith : (0 : ℝ) < ‖c‖ - 1)]
  have hW_dom : ∀ z ∈ W, 8 ≤ ‖z‖ ∧ ‖c‖ < (3 / 2 : ℝ) * ‖z‖ := fun z hz ↦ by
    have hgt := (hW_mem z).mp hz; exact ⟨by linarith, by linarith⟩
  have hW_norm : ∀ z ∈ W, ‖z‖ / 2 < ‖quadraticBoettcherExt c z‖ ∧
      ‖quadraticBoettcherExt c z‖ < 2 * ‖z‖ := fun z hz ↦ by
    have hdom := hW_dom z hz; have hz_pos : 0 < ‖z‖ := by linarith [hdom.1]
    have hlt_half : ‖quadraticBoettcherExt c z / z - 1‖ < 1 / 2 :=
      (norm_quadraticBoettcherExt_div_sub_one_le hdom.1 hdom.2).trans_lt
        (by rw [div_lt_iff₀ hz_pos]; linarith [(hW_mem z).mp hz])
    have h1 : 1 / 2 < ‖quadraticBoettcherExt c z / z‖ := by
      have htri := norm_add_le (1 - quadraticBoettcherExt c z / z) (quadraticBoettcherExt c z / z)
      rw [sub_add_cancel, norm_one, norm_sub_rev] at htri; linarith
    have h2 : ‖quadraticBoettcherExt c z / z‖ < 2 := by
      have htri := norm_add_le (quadraticBoettcherExt c z / z - 1) 1
      rw [sub_add_cancel, norm_one] at htri; linarith
    rw [norm_div, lt_div_iff₀ hz_pos] at h1; rw [norm_div, div_lt_iff₀ hz_pos] at h2
    exact ⟨by linarith, h2⟩
  have hcW : c ∈ W := (hW_mem c).mpr (by linarith)
  have hW_sub : W ⊆
      quadraticGreenSuperlevel c ((_root_.Complex.quadraticPoly c).dynamicalGreen 0) :=
    fun z hz ↦ by
      have hdom_c := hW_dom c hcW; have hdom_z := hW_dom z hz
      have hexp0_sq :
          Real.exp ((_root_.Complex.quadraticPoly c).dynamicalGreen 0) ^ 2 < 2 * ‖c‖ := by
        rw [← Real.exp_natCast_mul]; push_cast
        rw [← dynamicalGreen_self_eq_two_mul_zero,
          ← norm_quadraticBoettcherExt_eq_exp_dynamicalGreen (by linarith [hdom_c.1]) hdom_c.2]
        exact (hW_norm c hcW).2
      have hexp_z :
          (‖c‖ - 1) / 2 < Real.exp ((_root_.Complex.quadraticPoly c).dynamicalGreen z) := by
        rw [← norm_quadraticBoettcherExt_eq_exp_dynamicalGreen (by linarith [hdom_z.1]) hdom_z.2]
        linarith [(hW_mem z).mp hz, (hW_norm z hz).1]
      exact Real.exp_lt_exp.mp (by
        nlinarith [Real.exp_pos ((_root_.Complex.quadraticPoly c).dynamicalGreen 0),
          Real.exp_pos ((_root_.Complex.quadraticPoly c).dynamicalGreen z)])
  have hR_ge : 2 ≤ ‖c‖ := by linarith
  set Lc : ℝ := exteriorBoettcherLevel ‖c‖
  have hLc_pos : 0 < Lc := (Polynomial.dynamicalGreen_nonneg (by simp) 0).trans_lt
    (dynamicalGreen_zero_lt_exteriorBoettcherLevel hR_ge le_rfl)
  set z₀ : ℂ := (((‖c‖ + 2) * Real.exp (Lc + 1) : ℝ) : ℂ)
  have hz₀_norm : ‖z₀‖ = (‖c‖ + 2) * Real.exp (Lc + 1) := by
    rw [_root_.Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hexp1 : 1 < Real.exp (Lc + 1) := by
    simpa [Real.exp_zero] using Real.exp_lt_exp.mpr (by linarith)
  have hz₀U : z₀ ∈ quadraticGreenSuperlevel c Lc := by
    change Lc < (_root_.Complex.quadraticPoly c).dynamicalGreen z₀
    have hG := (abs_le.mp (abs_quadraticDynamicalGreen_sub_log_max_le hR_ge le_rfl z₀)).1
    rw [hz₀_norm, max_eq_right (by nlinarith), Real.log_mul (by linarith) (Real.exp_pos _).ne',
      Real.log_exp] at hG; linarith
  have hΦ_eq : douadyHubbardMap c = quadraticBoettcherExt c c :=
    (((bijOn_quadraticBoettcherCoord c).2.1.mono hW_sub).analyticOnNhd
      (isOpen_exteriorAnnulus _)).eqOn_of_preconnected_of_eventuallyEq
      (((differentiableOn_quadraticBoettcherExt c).mono fun z hz ↦
        ⟨by linarith [(hW_dom z hz).1], (hW_dom z hz).2⟩).analyticOnNhd (isOpen_exteriorAnnulus _))
      (isConnected_exteriorAnnulus _).isPreconnected
      ((hW_mem z₀).mpr (by rw [hz₀_norm]; nlinarith))
      (Filter.mem_of_superset ((isOpen_lt continuous_const
        (Polynomial.continuous_dynamicalGreen (by simp))).mem_nhds hz₀U)
        ((bijOn_quadraticBoettcherCoord c).2.2.2.2 hR_ge le_rfl)) hcW
  have h4 := norm_quadraticBoettcherExt_div_sub_one_le (hW_dom c hcW).1 (hW_dom c hcW).2
  have hnb := hW_norm c hcW; rw [← hΦ_eq] at h4 hnb
  exact ⟨hc_notM, hΦ_eq, h4, hnb.1.le, hnb.2.le⟩

/-- Properness of the Douady–Hubbard map $\Phi \colon \mathbb{C} \setminus \mathcal{M} \to
\{w \in \mathbb{C} \mid 1 < \lVert w \rVert\}$. -/
theorem isCompact_preimage_douadyHubbardMap {K : Set ℂ} (hK_sub : K ⊆ {w : ℂ | 1 < ‖w‖})
    (hK_cpt : IsCompact K) :
    IsCompact (_root_.Complex.mandelbrotSetᶜ ∩ douadyHubbardMap ⁻¹' K) := by
  by_cases hK_ne : K.Nonempty
  · obtain ⟨w₁, hw₁K, hmin⟩ := hK_cpt.exists_isMinOn hK_ne continuous_norm.continuousOn
    obtain ⟨w₂, _, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne continuous_norm.continuousOn
    have hr₁_gt : 1 < ‖w₁‖ := hK_sub hw₁K
    refine Metric.isCompact_of_isClosed_isBounded
      (IsSeqClosed.isClosed fun u c hu htend ↦ ?_)
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := max 10 (2 * ‖w₂‖))).subset
        fun c ⟨_, hcK⟩ ↦ by
          rw [mem_closedBall_zero_iff]
          by_cases h10 : 10 < ‖c‖
          · have hlo := (douadyHubbardMap_eq_quadraticBoettcherExt_of_ten_lt h10).2.2.2.1
            have hhi : ‖douadyHubbardMap c‖ ≤ ‖w₂‖ := hmax hcK
            exact (by linarith : ‖c‖ ≤ 2 * ‖w₂‖).trans (le_max_right _ _)
          · exact (le_of_not_gt h10).trans (le_max_left _ _))
    have hG_lim : Tendsto (fun n ↦ 2 * (_root_.Complex.quadraticPoly (u n)).dynamicalGreen 0)
        atTop (𝓝 (2 * (_root_.Complex.quadraticPoly c).dynamicalGreen 0)) :=
      (continuous_const.mul continuous_quadraticDynamicalGreen_zero).continuousAt.tendsto.comp htend
    have hGc_ge : Real.log ‖w₁‖ ≤ 2 * (_root_.Complex.quadraticPoly c).dynamicalGreen 0 :=
      ge_of_tendsto hG_lim (Eventually.of_forall fun n ↦ by
        have h1 : ‖w₁‖ ≤ ‖douadyHubbardMap (u n)‖ := hmin (hu n).2
        rw [norm_douadyHubbardMap_eq_exp (hu n).1] at h1
        simpa only [Real.log_exp] using Real.log_le_log (zero_lt_one.trans hr₁_gt) h1)
    have hc_notM : c ∉ _root_.Complex.mandelbrotSet := by
      rw [_root_.Complex.mem_mandelbrotSet_iff_dynamicalGreen_eq_zero]
      linarith [Real.log_pos hr₁_gt]
    exact ⟨hc_notM, hK_cpt.isClosed.mem_of_tendsto ((continuousOn_douadyHubbardMap.continuousAt
      (_root_.Complex.isClosed_mandelbrotSet.isOpen_compl.mem_nhds hc_notM)).tendsto.comp htend)
      (Eventually.of_forall fun n ↦ (hu n).2)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne; simp [hK_ne]

private lemma analyticOrderNatAt_eq_one_of_deriv_ne_zero {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hf0 : f z₀ = 0) (hderiv : deriv f z₀ ≠ 0) :
    analyticOrderNatAt f z₀ = 1 := by
  have hnetop : analyticOrderAt f z₀ ≠ ⊤ := fun htop ↦ by
    have hev : f =ᶠ[𝓝 z₀] 0 := analyticOrderAt_eq_top.mp htop
    exact hderiv (by rw [hev.deriv_eq]; simp)
  set n : ℕ := analyticOrderNatAt f z₀
  have hn_pos : 1 ≤ n := ENat.toNat_pos (hf.analyticOrderAt_ne_zero.mpr hf0) hnetop
  obtain ⟨g, hg_ana, _, hev⟩ := hf.analyticOrderAt_eq_natCast.mp (ENat.natCast_toNat hnetop).symm
  by_contra hn_ne1
  have h1 : HasDerivAt (fun z : ℂ ↦ (z - z₀) ^ n) (↑n * (z₀ - z₀) ^ (n - 1)) z₀ := by
    have h := ((hasDerivAt_id' z₀).sub_const z₀).pow n; rw [mul_one] at h; exact h
  have hev' : f =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ n * g z := hev
  refine hderiv ?_
  rw [((h1.mul hg_ana.differentiableAt.hasDerivAt).congr_of_eventuallyEq hev').deriv, sub_self,
    zero_pow (by omega : n - 1 ≠ 0), zero_pow (by omega : n ≠ 0)]; ring

/-- Existence of a target value $w_0$ with $\lVert w_0 \rVert > 1$ at which the
multiplicity-weighted fiber count of $\Phi$ on $\mathbb{C} \setminus \mathcal{M}$ equals $1$. -/
theorem multiplicityFiberCount_douadyHubbardMap_eq_one :
    ∃ w₀ : ℂ, 1 < ‖w₀‖ ∧
      PaperLib.Analysis.Complex.multiplicityFiberCount douadyHubbardMap
        _root_.Complex.mandelbrotSetᶜ w₀ = 1 := by
  let hΦ : ℂ → ℂ := fun u ↦ if u = 0 then 0 else (douadyHubbardMap u⁻¹)⁻¹
  let hErr : ℂ → ℂ := fun u ↦ hΦ u - u
  have hhΦ0 : hΦ 0 = 0 := by simp [hΦ]
  have hhErr0 : hErr 0 = 0 := by simp [hErr, hhΦ0]
  have hhErr_bound : ∀ u ∈ Metric.ball (0 : ℂ) (1 / 10 : ℝ), ‖hErr u‖ ≤ 8 * ‖u‖ ^ 2 := fun u hu ↦ by
    by_cases hu0 : u = 0
    · subst hu0; simp [hhErr0]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have h10 : 10 < ‖u⁻¹‖ := by
        rw [norm_inv, lt_inv_comm₀ (by norm_num) hu_pos]; linarith [mem_ball_zero_iff.mp hu]
      obtain ⟨_, _, h4, hlo, _⟩ := douadyHubbardMap_eq_quadraticBoettcherExt_of_ten_lt h10
      have hΦ_ne : douadyHubbardMap u⁻¹ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hrat_ge : 1 / 2 ≤ ‖douadyHubbardMap u⁻¹ / u⁻¹‖ := by
        rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr (inv_ne_zero hu0))]; linarith
      have hid : hErr u = -u * (douadyHubbardMap u⁻¹ / u⁻¹ - 1) / (douadyHubbardMap u⁻¹ / u⁻¹) := by
        dsimp only [hErr]; simp only [hΦ, hu0, ite_false]; field_simp [hu0, hΦ_ne]; ring
      have h4' : ‖douadyHubbardMap u⁻¹ / u⁻¹ - 1‖ ≤ 4 * ‖u‖ :=
        h4.trans_eq (by rw [norm_inv, div_inv_eq_mul])
      rw [hid, norm_div, norm_mul, norm_neg, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (douadyHubbardMap u⁻¹ / u⁻¹ - 1)]
  have hhErr_diff : DifferentiableOn ℂ hErr (Metric.ball (0 : ℂ) (1 / 10 : ℝ)) := by
    rw [← _root_.Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.ball_mem_nhds (0 : ℂ) (by norm_num))]
    refine ⟨DifferentiableOn.congr (f := fun u : ℂ ↦ (douadyHubbardMap u⁻¹)⁻¹ - u)
      (fun u hu ↦ ?_) (fun u hu ↦ by simp [hErr, hΦ, show u ≠ 0 from hu.2]), ?_⟩
    · have hu_ne : u ≠ 0 := hu.2
      have h10 : 10 < ‖u⁻¹‖ := by
        rw [norm_inv, lt_inv_comm₀ (by norm_num) (norm_pos_iff.mpr hu_ne)]
        linarith [mem_ball_zero_iff.mp hu.1]
      have hnotM := (douadyHubbardMap_eq_quadraticBoettcherExt_of_ten_lt h10).1
      have hΦ_ne : douadyHubbardMap u⁻¹ ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [norm_douadyHubbardMap_eq_exp hnotM]; exact (Real.exp_pos _).ne')
      exact ((((differentiableOn_douadyHubbardMap.differentiableAt
        (_root_.Complex.isClosed_mandelbrotSet.isOpen_compl.mem_nhds hnotM)).comp u
        (differentiableAt_inv hu_ne)).inv hΦ_ne).sub differentiableAt_id).differentiableWithinAt
    · rw [ContinuousAt, hhErr0]
      exact squeeze_zero_norm' (Filter.mem_of_superset
        (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 10)) hhErr_bound)
        (by simpa only [ContinuousAt, norm_zero, zero_pow two_ne_zero, mul_zero] using
          ((continuous_norm.fun_pow 2).const_mul (8 : ℝ)).continuousAt (x := (0 : ℂ)))
  have hsub_ball : ∀ u ∈ Metric.ball (0 : ℂ) (1 / 128 : ℝ),
      Metric.ball u (1 / 128 : ℝ) ⊆ Metric.ball (0 : ℂ) (1 / 64 : ℝ) := fun u hu y hy ↦ by
    rw [mem_ball_zero_iff] at hu ⊢; rw [Metric.mem_ball, dist_eq_norm] at hy
    have htri := norm_add_le (y - u) u; rw [sub_add_cancel] at htri; linarith
  have h2r₂_sub : Metric.ball (0 : ℂ) (1 / 64 : ℝ) ⊆ Metric.ball (0 : ℂ) (1 / 10 : ℝ) :=
    Metric.ball_subset_ball (by norm_num)
  have hfderiv_le : ∀ u ∈ Metric.ball (0 : ℂ) (1 / 128 : ℝ), ‖fderiv ℂ hErr u‖ ≤ 1 / 2 :=
    fun u hu ↦ by
      have hcauchy := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
        (hhErr_diff.mono ((hsub_ball u hu).trans h2r₂_sub)) (by norm_num : (0 : ℝ) < 1 / 128)
        (M := 1 / 512) fun y hy ↦ by
          have hy2 := hsub_ball u hu hy; have hyn : ‖y‖ < 1 / 64 := mem_ball_zero_iff.mp hy2
          exact (hhErr_bound y (h2r₂_sub hy2)).trans (by nlinarith [norm_nonneg y])
      norm_num at hcauchy ⊢; exact hcauchy
  have hdiffAt_err : ∀ u ∈ Metric.ball (0 : ℂ) (1 / 128 : ℝ), DifferentiableAt ℂ hErr u :=
    fun u hu ↦ hhErr_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
      (h2r₂_sub (hsub_ball u hu (Metric.mem_ball_self (by norm_num)))))
  have hlip : ∀ u₁ ∈ Metric.ball (0 : ℂ) (1 / 128 : ℝ), ∀ u₂ ∈ Metric.ball (0 : ℂ) (1 / 128 : ℝ),
      ‖hErr u₁ - hErr u₂‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := fun u₁ hu₁ u₂ hu₂ ↦ by
    simpa only [norm_sub_rev] using Convex.norm_image_sub_le_of_norm_fderiv_le
      hdiffAt_err hfderiv_le (convex_ball (0 : ℂ) (1 / 128 : ℝ)) hu₁ hu₂
  have hhΦ_inj : Set.InjOn hΦ (Metric.ball (0 : ℂ) (1 / 128 : ℝ)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have htri : ‖u₁ - u₂‖ ≤ ‖hΦ u₁ - hΦ u₂‖ + ‖hErr u₁ - hErr u₂‖ := by
      rw [show u₁ - u₂ = (hΦ u₁ - hΦ u₂) - (hErr u₁ - hErr u₂) by dsimp only [hErr]; ring]
      exact norm_sub_le _ _
    rw [heq, sub_self, norm_zero] at htri
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith [hlip u₁ hu₁ u₂ hu₂])
      (norm_nonneg _)))
  have hhΦ_deriv_ne : ∀ u ∈ Metric.ball (0 : ℂ) (1 / 128 : ℝ), deriv hΦ u ≠ 0 := fun u hu h0 ↦ by
    have hd : deriv hΦ u = deriv hErr u + 1 := by
      rw [show hΦ = fun y ↦ hErr y + y from funext fun y ↦ by dsimp only [hErr]; ring]
      exact ((hdiffAt_err u hu).hasDerivAt.add (hasDerivAt_id u)).deriv
    rw [hd] at h0
    have herr_norm : ‖deriv hErr u‖ ≤ 1 / 2 := by
      simpa only [norm_deriv_eq_norm_fderiv] using hfderiv_le u hu
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one] at herr_norm; linarith
  obtain ⟨cmax, _, hmax⟩ := (isCompact_closedBall (0 : ℂ) 128).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
    continuous_quadraticDynamicalGreen_zero.continuousOn
  set M : ℝ := max ((_root_.Complex.quadraticPoly cmax).dynamicalGreen 0) 0
  set W₀ : ℝ := max 512 (Real.exp (2 * M)) + 1
  have hW₀_gt : 512 < W₀ ∧ Real.exp (2 * M) < W₀ := by
    dsimp only [W₀]; exact ⟨by linarith [le_max_left 512 (Real.exp (2 * M))],
      by linarith [le_max_right 512 (Real.exp (2 * M))]⟩
  set w₀ : ℂ := (W₀ : ℂ); set v₀ : ℂ := w₀⁻¹
  have hw₀_norm : ‖w₀‖ = W₀ := by rw [_root_.Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hv₀_ne : v₀ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mp (by linarith))
  have hv₀_lt : ‖v₀‖ < 1 / 512 := by
    rw [norm_inv, hw₀_norm, one_div, inv_lt_inv₀ (by linarith) (by norm_num)]; exact hW₀_gt.1
  set K₀ : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 256 : ℝ)
  have hK₀_sub : K₀ ⊆ Metric.ball (0 : ℂ) (1 / 128 : ℝ) :=
    Metric.closedBall_subset_ball (by norm_num)
  let T : ℂ → ℂ := fun u ↦ v₀ - hErr u
  have hT_maps : Set.MapsTo T K₀ K₀ := fun u hu ↦ by
    have herr_le : ‖hErr u‖ ≤ (1 / 2 : ℝ) * ‖u‖ := by
      simpa only [hhErr0, sub_zero] using hlip u (hK₀_sub hu) 0 (Metric.mem_ball_self (by norm_num))
    rw [mem_closedBall_zero_iff] at hu ⊢; exact (norm_sub_le v₀ (hErr u)).trans (by linarith)
  have hcontract : ContractingWith (1 / 2 : NNReal) (hT_maps.restrict T K₀ K₀) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [Subtype.dist_eq, dist_eq_norm, MapsTo.val_restrict_apply]
      rw [show T x.val - T y.val = hErr y.val - hErr x.val by dsimp [T]; ring]
      simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, norm_sub_rev] using
        hlip y.val (hK₀_sub y.property) x.val (hK₀_sub x.property)⟩
  obtain ⟨u₀, hu₀K₀, hfix, -, -⟩ := hcontract.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hT_maps
    (Metric.mem_closedBall_self (by norm_num)) (edist_ne_top 0 (T 0))
  have hu₀_ball : u₀ ∈ Metric.ball (0 : ℂ) (1 / 128 : ℝ) := hK₀_sub hu₀K₀
  have hhΦ_u₀ : hΦ u₀ = v₀ := by
    have hEq : v₀ - hErr u₀ = u₀ := hfix; dsimp only [hErr] at hEq; linear_combination -hEq
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, hhΦ0] at hhΦ_u₀; exact hv₀_ne hhΦ_u₀.symm
  set c₀ : ℂ := u₀⁻¹
  have hc₀_gt : 128 < ‖c₀‖ := by
    dsimp only [c₀]; rw [norm_inv, lt_inv_comm₀ (by norm_num) (norm_pos_iff.mpr hu₀_ne)]
    simpa only [one_div] using mem_ball_zero_iff.mp hu₀_ball
  have hc₀_notM : c₀ ∉ _root_.Complex.mandelbrotSet :=
    (douadyHubbardMap_eq_quadraticBoettcherExt_of_ten_lt (by linarith)).1
  have hΦ_c₀ : douadyHubbardMap c₀ = w₀ :=
    inv_injective (by simpa only [hΦ, hu₀_ne, ite_false, c₀, v₀] using hhΦ_u₀)
  have hfiber_eq : {c ∈ _root_.Complex.mandelbrotSetᶜ | douadyHubbardMap c = w₀} = {c₀} := by
    ext c; simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨?_, by rintro rfl; exact ⟨hc₀_notM, hΦ_c₀⟩⟩
    rintro ⟨hc_notM, hΦc⟩
    have hc_gt : 128 < ‖c‖ := by
      by_contra hle; push Not at hle
      have hnorm := norm_douadyHubbardMap_eq_exp hc_notM; rw [hΦc, hw₀_norm] at hnorm
      have hMc : (_root_.Complex.quadraticPoly c).dynamicalGreen 0 ≤ M :=
        (hmax (mem_closedBall_zero_iff.mpr hle)).trans (le_max_left _ _)
      linarith [Real.exp_le_exp.mpr (by linarith :
        2 * (_root_.Complex.quadraticPoly c).dynamicalGreen 0 ≤ 2 * M)]
    have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hcinv_ball : c⁻¹ ∈ Metric.ball (0 : ℂ) (1 / 128 : ℝ) := by
      rw [mem_ball_zero_iff, norm_inv, one_div]
      exact (inv_lt_inv₀ (norm_pos_iff.mpr hc_ne) (by norm_num)).mpr hc_gt
    exact inv_injective (show c⁻¹ = c₀⁻¹ by simpa [c₀] using hhΦ_inj hcinv_ball hu₀_ball (by
      rw [hhΦ_u₀]; simp only [hΦ, inv_ne_zero hc_ne, ite_false, inv_inv, hΦc, v₀]))
  have hΦ_deriv_ne : deriv douadyHubbardMap c₀ ≠ 0 := by
    have hc₀_ne : c₀ ≠ 0 := inv_ne_zero hu₀_ne
    have hhΦ_at : DifferentiableAt ℂ hΦ u₀ := by
      rw [show hΦ = fun y ↦ hErr y + y from funext fun y ↦ by dsimp only [hErr]; ring]
      exact (hdiffAt_err u₀ hu₀_ball).add differentiableAt_id
    have hev : douadyHubbardMap =ᶠ[𝓝 c₀] (fun c ↦ (hΦ c⁻¹)⁻¹) :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hc₀_gt)
        fun c hc ↦ by
          have hc' : 128 < ‖c‖ := hc; change douadyHubbardMap c = (hΦ c⁻¹)⁻¹
          have hne : c⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mp (by linarith))
          simp only [hΦ, hne, ite_false, inv_inv]
    have h2 : HasDerivAt (fun c : ℂ ↦ hΦ c⁻¹) (deriv hΦ u₀ * -(c₀ ^ 2)⁻¹) c₀ :=
      (show HasDerivAt hΦ (deriv hΦ u₀) c₀⁻¹ by simpa [c₀] using hhΦ_at.hasDerivAt).comp c₀
        (hasDerivAt_inv hc₀_ne)
    have h3 : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-(hΦ u₀ ^ 2)⁻¹) (hΦ c₀⁻¹) := by
      simpa [c₀] using hasDerivAt_inv (by simpa [c₀, hhΦ_u₀] using hv₀_ne : hΦ c₀⁻¹ ≠ 0)
    rw [((h3.comp c₀ h2).congr_of_eventuallyEq hev).deriv]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (hhΦ_u₀ ▸ hv₀_ne))))
      (mul_ne_zero (hhΦ_deriv_ne u₀ hu₀_ball)
        (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hc₀_ne))))
  refine ⟨w₀, by rw [hw₀_norm]; linarith, ?_⟩
  change (∑ᶠ (c : ℂ) (_ : c ∈ {c ∈ _root_.Complex.mandelbrotSetᶜ | douadyHubbardMap c = w₀}),
    analyticOrderNatAt (fun ζ ↦ douadyHubbardMap ζ - w₀) c) = 1
  rw [hfiber_eq, finsum_mem_singleton]
  exact analyticOrderNatAt_eq_one_of_deriv_ne_zero
    (((differentiableOn_douadyHubbardMap.analyticOnNhd
      _root_.Complex.isClosed_mandelbrotSet.isOpen_compl) c₀ hc₀_notM).sub analyticAt_const)
    (sub_eq_zero.mpr hΦ_c₀)
    (((differentiableOn_douadyHubbardMap.differentiableAt
      (_root_.Complex.isClosed_mandelbrotSet.isOpen_compl.mem_nhds hc₀_notM)).hasDerivAt.sub_const
      w₀).deriv ▸ hΦ_deriv_ne)

private lemma isConnected_compl_mandelbrotSet_aux :
    IsConnected _root_.Complex.mandelbrotSetᶜ := by
  have hfill : TauCeti.filledHull _root_.Complex.mandelbrotSet ⊆
      _root_.Complex.polynomialHull _root_.Complex.mandelbrotSet := fun z hz ↦ by
    by_cases hzM : z ∈ _root_.Complex.mandelbrotSet
    · exact _root_.Complex.subset_polynomialHull _ hzM
    · intro Q C hQC
      have hfr : frontier (connectedComponentIn _root_.Complex.mandelbrotSetᶜ z) ⊆
          _root_.Complex.mandelbrotSet := fun w hw ↦ by
        simpa only [compl_compl] using TauCeti.frontier_connectedComponentIn_subset_compl
          _root_.Complex.isClosed_mandelbrotSet.isOpen_compl z hw
      exact _root_.Complex.norm_le_of_forall_mem_frontier_norm_le (TauCeti.mem_filledHull_iff.mp hz)
        Q.differentiable.diffContOnCl (fun w hw ↦ hQC w (hfr hw))
        (subset_closure (mem_connectedComponentIn hzM))
  have hfill_eq : TauCeti.filledHull _root_.Complex.mandelbrotSet = _root_.Complex.mandelbrotSet :=
    Subset.antisymm (hfill.trans _root_.Complex.isPolynomiallyConvex_mandelbrotSet)
      TauCeti.subset_filledHull
  rw [← hfill_eq]
  exact TauCeti.isConnected_compl_filledHull (by rw [_root_.Complex.rank_real_complex]; norm_num)
    _root_.Complex.isCompact_mandelbrotSet.isBounded

/-- The Douady–Hubbard map $\Phi$ is a conformal biholomorphism from
$\mathbb{C} \setminus \mathcal{M}$ onto $\{w \in \mathbb{C} \mid 1 < \lVert w \rVert\}$. -/
theorem bijOn_douadyHubbardMap :
    Set.BijOn douadyHubbardMap _root_.Complex.mandelbrotSetᶜ {w : ℂ | 1 < ‖w‖} ∧
    DifferentiableOn ℂ (Function.invFunOn douadyHubbardMap _root_.Complex.mandelbrotSetᶜ)
      {w : ℂ | 1 < ‖w‖} := by
  have hE_eq : {w : ℂ | 1 < ‖w‖} = exteriorAnnulus 0 := by simp [exteriorAnnulus]
  obtain ⟨w₀, hw₀, hdeg⟩ := multiplicityFiberCount_douadyHubbardMap_eq_one
  have hbij := PaperLib.Analysis.Complex.bijOn_of_multiplicityFiberCount_eq_one
    _root_.Complex.isClosed_mandelbrotSet.isOpen_compl
    isConnected_compl_mandelbrotSet_aux.isPreconnected (hE_eq ▸ isOpen_exteriorAnnulus 0)
    (hE_eq ▸ isConnected_exteriorAnnulus 0) differentiableOn_douadyHubbardMap
    (fun c hc ↦ by
      change 1 < ‖douadyHubbardMap c‖; rw [norm_douadyHubbardMap_eq_exp hc]
      have hpos := dynamicalGreen_zero_pos_of_notMem_mandelbrotSet hc
      simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (by linarith : (0 : ℝ) < 2 * _))
    (by
      have h11 := douadyHubbardMap_eq_quadraticBoettcherExt_of_ten_lt (c := (11 : ℂ))
        (by rw [_root_.Complex.norm_ofNat]; norm_num)
      have h100 := douadyHubbardMap_eq_quadraticBoettcherExt_of_ten_lt (c := (100 : ℂ))
        (by rw [_root_.Complex.norm_ofNat]; norm_num)
      refine ⟨11, h11.1, 100, h100.1, fun heq ↦ ?_⟩
      have := congrArg norm heq; rw [_root_.Complex.norm_ofNat] at h11 h100
      linarith [h11.2.2.2.2, h100.2.2.2.1])
    (fun _ hsub hcpt ↦ isCompact_preimage_douadyHubbardMap hsub hcpt) hw₀ hdeg
  exact ⟨hbij, by
    rw [← hbij.image_eq]
    exact differentiableOn_douadyHubbardMap.invFunOn
      _root_.Complex.isClosed_mandelbrotSet.isOpen_compl hbij.injOn⟩

/-- The Douady–Hubbard theorem: the Mandelbrot set $\mathcal{M} \subseteq \mathbb{C}$ is
connected. -/
theorem isConnected_mandelbrotSet : IsConnected _root_.Complex.mandelbrotSet := by
  obtain ⟨hbij, hdiff_inv⟩ := bijOn_douadyHubbardMap
  exact PaperLib.Topology.Connected.isConnected_of_exterior_uniformization_of_potential
    _root_.Complex.mandelbrotSet_nonempty _root_.Complex.isCompact_mandelbrotSet
    (continuous_const.mul continuous_quadraticDynamicalGreen_zero)
    (fun _ hc ↦ by simp [_root_.Complex.mem_mandelbrotSet_iff_dynamicalGreen_eq_zero.mp hc])
    hbij hbij.injOn.leftInvOn_invFunOn hbij.surjOn.rightInvOn_invFunOn hdiff_inv.continuousOn
    (fun _ hc ↦ norm_douadyHubbardMap_eq_exp hc)
    ⟨10, 5, by norm_num, fun _ _ hc10 ↦ by
      linarith [(douadyHubbardMap_eq_quadraticBoettcherExt_of_ten_lt hc10).2.2.2.1]⟩

end DouadyHubbard

end PaperLib.Dynamics.Complex
