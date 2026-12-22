module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicMetric

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.Analysis.ConstantSpeed

/-!
# Frontier Distance, Visual Boundaries, and Weighted Hardy Inequalities

Under standard Lean axioms, this module develops the metric and analytic foundations for weighted
$(p, \beta)$-Hardy inequalities and curve-based visual boundaries:

1. **Topological frontier distance (`Metric.infDist · (frontier ·)`)**: nonemptiness of the
   frontier on proper nonempty sets in real normed spaces, coincidence with distance to the
   complement and `Metric.boundaryDist` on open sets, strict positivity on proper open sets, open
   ball containment, and the exact formula $R - \mathrm{dist}(x, x_0)$ on open balls.
2. **Weighted $(p, \beta)$-Hardy inequality (`MeasureTheory.AdmitsWeightedHardy`)**: $L^p$
   gradient coercivity against $\mathrm{dist}(x, \partial\Omega)^{\beta - p}$ over smooth
   compactly supported test functions in $\Omega$, equivalence with the operator norm of
   `fderiv ℝ u`, and integrability of both weighted integrals on proper open sets.
3. **Cigar and John visual boundaries (`Metric.visualBoundary`, `Metric.johnVisualBoundary`)**:
   unit-speed curve accessibility predicates on pseudometric spaces, monotonicity in the constant
   $c$, and the quantitative localization theorem
   `Metric.johnVisualBoundary_subset_visualBoundary_inter_ball` showing that John-curve visual
   boundaries lie inside `Metric.visualBoundary Ω x c ∩ B(x, 2 c d_Ω(x))`.

## Main declarations

* `Metric.frontier_nonempty_of_proper`, `Metric.infDist_frontier_eq_infDist_compl`,
  `Metric.infDist_frontier_eq_boundaryDist`, `Metric.infDist_frontier_pos`,
  `Metric.ball_subset_of_le_infDist_frontier`, `Metric.infDist_frontier_ball`.
* `MeasureTheory.AdmitsWeightedHardy`, `MeasureTheory.admitsWeightedHardy_def`,
  `MeasureTheory.admitsWeightedHardy_iff`, `MeasureTheory.admitsWeightedHardy_iff_fderiv`,
  `MeasureTheory.integrableOn_weightedHardy_lhs`, `MeasureTheory.integrableOn_weightedHardy_rhs`.
* `Metric.visualBoundary`, `Metric.visualBoundary_def`, `Metric.mem_visualBoundary_iff`,
  `Metric.visualBoundary_subset_frontier`, `Metric.visualBoundary_mono`,
  `Metric.johnVisualBoundary`, `Metric.johnVisualBoundary_def`,
  `Metric.mem_johnVisualBoundary_iff`,
  `Metric.johnVisualBoundary_subset_visualBoundary_inter_ball`.

## References

* H. Abbas, A. Azzouz, *Rectifiability of the straight visible boundary and the limits of
  segment-based Hardy criteria*, arXiv:2609.22407 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace Metric

section FrontierDistance

variable {E : Type*}

/-- In any real normed space, the topological frontier of a proper nonempty set is nonempty. -/
theorem frontier_nonempty_of_proper [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ_ne : Ω.Nonempty) (hΩ_proper : Ω ≠ Set.univ) :
    (frontier Ω).Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty] at h_empty
  rcases frontier_eq_empty_iff.mp h_empty with h | h
  · exact hΩ_ne.ne_empty h
  · exact hΩ_proper h

/-- On an open set $\Omega$ in a real normed space, $\mathrm{dist}(x, \partial\Omega) =
\mathrm{dist}(x, \Omega^c)$ for every $x \in \Omega$. -/
theorem infDist_frontier_eq_infDist_compl [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ_open : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    Metric.infDist x (frontier Ω) = Metric.infDist x Ωᶜ := by
  by_cases hΩ_univ : Ω = Set.univ
  · subst hΩ_univ; simp
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_proper ⟨x, hx⟩ hΩ_univ
  have hfr_sub : frontier Ω ⊆ Ωᶜ := fun _ h ↦ (hΩ_open.frontier_eq ▸ h).2
  refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset hfr_sub hfr_ne)
  have hcompl_ne : Ωᶜ.Nonempty := nonempty_compl.mpr hΩ_univ
  refine Metric.le_infDist hcompl_ne |>.mpr fun y hy ↦ ?_
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ Ω}
  have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [γ] using hy⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csInf hS_ne fun _ ht ↦ ht.1.1,
      csInf_le hS_bdd ⟨⟨zero_le_one, le_rfl⟩, by simpa [γ] using hy⟩⟩
  have hγ_cont : Continuous γ := by fun_prop
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (hΩ_open.isClosed_compl.preimage hγ_cont)
  have ht₀_S : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    by_contra hle
    have ht₀0 : t₀ = 0 := le_antisymm (not_lt.mp hle) ht₀_mem.1
    rw [ht₀0] at ht₀_S
    exact ht₀_S.2 (by simpa [γ] using hx)
  have h_mem_Ico : ∀ t ∈ Ico 0 t₀, γ t ∈ Ω := fun t ht ↦ by
    by_contra h_not
    have ht_S : t ∈ S := ⟨⟨ht.1, ht.2.le.trans ht₀_mem.2⟩, h_not⟩
    exact (csInf_le hS_bdd ht_S).not_gt ht.2
  have ht₀_clos : γ t₀ ∈ closure Ω := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun k : ℕ ↦ γ (t₀ * (1 - 1 / ((k : ℝ) + 2))), fun k ↦ h_mem_Ico _ ⟨?_, ?_⟩, ?_⟩
    · have h1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact mul_nonneg ht₀_pos.le (sub_nonneg.mpr h1)
    · have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      nlinarith
    · refine hγ_cont.continuousAt.tendsto.comp ?_
      have h_tend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using
        (tendsto_const_nhds (x := t₀)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h_tend)
  have ht₀_fr : γ t₀ ∈ frontier Ω := by
    rw [hΩ_open.frontier_eq]
    exact ⟨ht₀_clos, ht₀_S.2⟩
  refine (Metric.infDist_le_dist_of_mem ht₀_fr).trans ?_
  have hdist : dist x (γ t₀) = t₀ * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : x - γ t₀ = t₀ • (x - y) := by
      dsimp [γ]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg ht₀_mem.1]
  rw [hdist]
  exact mul_le_of_le_one_left dist_nonneg ht₀_mem.2

/-- On an open set $\Omega$ in a real normed space, $\mathrm{dist}(x, \partial\Omega)$ agrees with
`Metric.boundaryDist Ω x` for every $x \in \Omega$. -/
theorem infDist_frontier_eq_boundaryDist [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ_open : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    Metric.infDist x (frontier Ω) = Metric.boundaryDist Ω x := by
  rw [Metric.boundaryDist_def]
  exact infDist_frontier_eq_infDist_compl hΩ_open hx

/-- Strict positivity $\mathrm{dist}(x, \partial\Omega) > 0$ at every point $x$ of a proper open
set $\Omega$ in a real normed space. -/
theorem infDist_frontier_pos [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ) {x : E} (hx : x ∈ Ω) :
    0 < Metric.infDist x (frontier Ω) := by
  rw [infDist_frontier_eq_infDist_compl hΩ_open hx,
    ← hΩ_open.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr hΩ_proper)]
  exact notMem_compl_iff.mpr hx

/-- Any open ball of radius $r \le \mathrm{dist}(x, \partial\Omega)$ centered at $x \in \Omega$
lies inside $\Omega$. -/
theorem ball_subset_of_le_infDist_frontier [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ_open : IsOpen Ω) {x : E} (hx : x ∈ Ω)
    {r : ℝ} (hr : r ≤ Metric.infDist x (frontier Ω)) :
    Metric.ball x r ⊆ Ω := fun y hy ↦ by
  by_contra hyΩ
  have h_le : Metric.infDist x (frontier Ω) ≤ dist x y := by
    rw [infDist_frontier_eq_infDist_compl hΩ_open hx]
    exact Metric.infDist_le_dist_of_mem hyΩ
  rw [Metric.mem_ball, dist_comm] at hy
  linarith

/-- On an open ball $\Omega = B(x_0, R)$ ($R > 0$) in a nontrivial real normed space, the frontier
distance satisfies $\mathrm{dist}(x, \partial\Omega) = R - \mathrm{dist}(x, x_0)$. -/
theorem infDist_frontier_ball [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {x₀ x : E} {R : ℝ} (hx : x ∈ Metric.ball x₀ R) :
    Metric.infDist x (frontier (Metric.ball x₀ R)) = R - dist x x₀ := by
  classical
  have hR_pos : 0 < R := pos_of_mem_ball hx
  rw [frontier_ball x₀ hR_pos.ne']
  obtain ⟨e, he⟩ := exists_norm_eq E one_pos.le
  refine le_antisymm ?_ ?_
  · let u : E := if x = x₀ then e else (dist x x₀)⁻¹ • (x - x₀)
    have hu_norm : ‖u‖ = 1 := by
      by_cases h : x = x₀
      · simp [u, h, he]
      · have hd : 0 < dist x x₀ := dist_pos.mpr h
        simp only [u, h, ↓reduceIte, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
        rw [← dist_eq_norm, inv_mul_cancel₀ hd.ne']
    let ξ : E := x₀ + R • u
    have hξ_mem : ξ ∈ Metric.sphere x₀ R := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR_pos.le,
        hu_norm, mul_one]
    refine (Metric.infDist_le_dist_of_mem hξ_mem).trans_eq ?_
    rw [dist_eq_norm]
    by_cases h : x = x₀
    · subst h
      simp [ξ, u, norm_smul, Real.norm_of_nonneg hR_pos.le, he]
    · have hd : 0 < dist x x₀ := dist_pos.mpr h
      have hu_eq : u = (dist x x₀)⁻¹ • (x - x₀) := by simp [u, h]
      have hsub : x - ξ = (dist x x₀ - R) • u := by
        calc x - ξ = x - (x₀ + R • u) := rfl
          _ = (x - x₀) - R • u := by abel
          _ = dist x x₀ • ((dist x x₀)⁻¹ • (x - x₀)) - R • u := by
              rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
          _ = dist x x₀ • u - R • u := by rw [← hu_eq]
          _ = (dist x x₀ - R) • u := (sub_smul _ _ _).symm
      have hle : dist x x₀ ≤ R := (mem_ball.mp hx).le
      rw [hsub, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr hle), hu_norm, mul_one, neg_sub]
  · refine Metric.le_infDist (NormedSpace.sphere_nonempty.mpr hR_pos.le) |>.mpr fun ξ hξ ↦ ?_
    rw [mem_sphere_iff_norm, ← dist_eq_norm] at hξ
    have htri : dist ξ x₀ ≤ dist ξ x + dist x x₀ := dist_triangle ξ x x₀
    rw [hξ, dist_comm ξ x] at htri
    linarith

end FrontierDistance

section VisualBoundary

/-- The cigar *visual boundary* $v_x(c)\text{--}\partial\Omega$ of $\Omega \subseteq X$ from $x$
with constant $c$: the set of $\xi \in \partial\Omega$ joined to $x$ by a unit-speed curve
$\gamma : [0, \ell] \to \Omega \cup \{\xi\}$ of length $\ell \le c\,\mathrm{dist}(x, \xi)$
satisfying $\mathrm{dist}(\gamma(t), \partial\Omega) \ge c^{-1} \min\{t, \ell - t\}$ for all
$t \in (0, \ell)$. -/
def visualBoundary {X : Type*} [PseudoMetricSpace X] (Ω : Set X) (x : X) (c : ℝ) : Set X :=
  {ξ ∈ frontier Ω | ∃ (ℓ : ℝ) (γ : ℝ → X),
    0 ≤ ℓ ∧ HasUnitSpeedOn γ (Set.Icc 0 ℓ) ∧
    γ 0 = x ∧ γ ℓ = ξ ∧
    (∀ t ∈ Set.Icc 0 ℓ, γ t ∈ insert ξ Ω) ∧
    ℓ ≤ c * dist x ξ ∧
    ∀ t ∈ Set.Ioo 0 ℓ, c⁻¹ * min t (ℓ - t) ≤ Metric.infDist (γ t) (frontier Ω)}

/-- Definitional unfolding of `Metric.visualBoundary`. -/
theorem visualBoundary_def {X : Type*} [PseudoMetricSpace X] (Ω : Set X) (x : X) (c : ℝ) :
    visualBoundary Ω x c =
      {ξ ∈ frontier Ω | ∃ (ℓ : ℝ) (γ : ℝ → X),
        0 ≤ ℓ ∧ HasUnitSpeedOn γ (Set.Icc 0 ℓ) ∧
        γ 0 = x ∧ γ ℓ = ξ ∧
        (∀ t ∈ Set.Icc 0 ℓ, γ t ∈ insert ξ Ω) ∧
        ℓ ≤ c * dist x ξ ∧
        ∀ t ∈ Set.Ioo 0 ℓ, c⁻¹ * min t (ℓ - t) ≤ Metric.infDist (γ t) (frontier Ω)} := by
  unfold visualBoundary
  rfl

/-- Membership characterization for `Metric.visualBoundary`. -/
@[simp]
theorem mem_visualBoundary_iff {X : Type*} [PseudoMetricSpace X]
    {Ω : Set X} {x ξ : X} {c : ℝ} :
    ξ ∈ visualBoundary Ω x c ↔
      ξ ∈ frontier Ω ∧ ∃ (ℓ : ℝ) (γ : ℝ → X),
        0 ≤ ℓ ∧ HasUnitSpeedOn γ (Set.Icc 0 ℓ) ∧
        γ 0 = x ∧ γ ℓ = ξ ∧
        (∀ t ∈ Set.Icc 0 ℓ, γ t ∈ insert ξ Ω) ∧
        ℓ ≤ c * dist x ξ ∧
        ∀ t ∈ Set.Ioo 0 ℓ, c⁻¹ * min t (ℓ - t) ≤ Metric.infDist (γ t) (frontier Ω) := by
  unfold visualBoundary
  rfl

/-- Inclusion of `visualBoundary` into the topological frontier. -/
theorem visualBoundary_subset_frontier {X : Type*} [PseudoMetricSpace X]
    (Ω : Set X) (x : X) (c : ℝ) :
    visualBoundary Ω x c ⊆ frontier Ω := by
  unfold visualBoundary
  exact fun _ h ↦ h.1

/-- Monotonicity of `visualBoundary` in the parameter $0 < c_1 \le c_2$. -/
theorem visualBoundary_mono {X : Type*} [PseudoMetricSpace X]
    (Ω : Set X) (x : X) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    visualBoundary Ω x c₁ ⊆ visualBoundary Ω x c₂ := by
  intro ξ hξ
  rcases mem_visualBoundary_iff.mp hξ with ⟨hξ_fr, ℓ, γ, hℓ, hunit, h0, hℓ_eq, himg, hlen, hdist⟩
  refine mem_visualBoundary_iff.mpr ⟨hξ_fr, ℓ, γ, hℓ, hunit, h0, hℓ_eq, himg,
    hlen.trans (mul_le_mul_of_nonneg_right hc dist_nonneg), fun t ht ↦ ?_⟩
  have hmin_nn : 0 ≤ min t (ℓ - t) := le_min ht.1.le (sub_nonneg.mpr ht.2.le)
  have hinv : c₂⁻¹ ≤ c₁⁻¹ := inv_anti₀ hc₁ hc
  exact (mul_le_mul_of_nonneg_right hinv hmin_nn).trans (hdist t ht)

/-- The John-curve *visual boundary* of $\Omega \subseteq X$ from $x$ with constant $c$: the set
of $\xi \in \partial\Omega$ joined to $x$ by a unit-speed curve $\gamma : [0, \ell] \to
\Omega \cup \{\xi\}$ satisfying $\mathrm{dist}(\gamma(t), \partial\Omega) \ge c^{-1}(\ell - t)$ for
all $t \in [0, \ell]$. -/
def johnVisualBoundary {X : Type*} [PseudoMetricSpace X] (Ω : Set X) (x : X) (c : ℝ) : Set X :=
  {ξ ∈ frontier Ω | ∃ (ℓ : ℝ) (γ : ℝ → X),
    0 ≤ ℓ ∧ HasUnitSpeedOn γ (Set.Icc 0 ℓ) ∧
    γ 0 = x ∧ γ ℓ = ξ ∧
    (∀ t ∈ Set.Icc 0 ℓ, γ t ∈ insert ξ Ω) ∧
    ∀ t ∈ Set.Icc 0 ℓ, c⁻¹ * (ℓ - t) ≤ Metric.infDist (γ t) (frontier Ω)}

/-- Definitional unfolding of `Metric.johnVisualBoundary`. -/
theorem johnVisualBoundary_def {X : Type*} [PseudoMetricSpace X] (Ω : Set X) (x : X) (c : ℝ) :
    johnVisualBoundary Ω x c =
      {ξ ∈ frontier Ω | ∃ (ℓ : ℝ) (γ : ℝ → X),
        0 ≤ ℓ ∧ HasUnitSpeedOn γ (Set.Icc 0 ℓ) ∧
        γ 0 = x ∧ γ ℓ = ξ ∧
        (∀ t ∈ Set.Icc 0 ℓ, γ t ∈ insert ξ Ω) ∧
        ∀ t ∈ Set.Icc 0 ℓ, c⁻¹ * (ℓ - t) ≤ Metric.infDist (γ t) (frontier Ω)} := by
  unfold johnVisualBoundary
  rfl

/-- Membership characterization for `Metric.johnVisualBoundary`. -/
@[simp]
theorem mem_johnVisualBoundary_iff {X : Type*} [PseudoMetricSpace X]
    {Ω : Set X} {x ξ : X} {c : ℝ} :
    ξ ∈ johnVisualBoundary Ω x c ↔
      ξ ∈ frontier Ω ∧ ∃ (ℓ : ℝ) (γ : ℝ → X),
        0 ≤ ℓ ∧ HasUnitSpeedOn γ (Set.Icc 0 ℓ) ∧
        γ 0 = x ∧ γ ℓ = ξ ∧
        (∀ t ∈ Set.Icc 0 ℓ, γ t ∈ insert ξ Ω) ∧
        ∀ t ∈ Set.Icc 0 ℓ, c⁻¹ * (ℓ - t) ≤ Metric.infDist (γ t) (frontier Ω) := by
  unfold johnVisualBoundary
  rfl

/-- Every point of the John-curve visual boundary `johnVisualBoundary Ω x c` ($c \ge 1$) of a
proper open set $\Omega$ from $x \in \Omega$ belongs to the localized cigar visual boundary
`visualBoundary Ω x c ∩ B(x, 2 c d_Ω(x))`. -/
theorem johnVisualBoundary_subset_visualBoundary_inter_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {x : E} (hx : x ∈ Ω) {c : ℝ} (hc : 1 ≤ c) :
    johnVisualBoundary Ω x c ⊆
      visualBoundary Ω x c ∩
        Metric.ball x (2 * c * Metric.infDist x (frontier Ω)) := by
  intro ξ hξ
  rcases mem_johnVisualBoundary_iff.mp hξ with ⟨hξ_fr, ℓ, γ, hℓ, hunit, h0, hℓ_eq, himg, hjohn⟩
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hd_pos : 0 < Metric.infDist x (frontier Ω) :=
    infDist_frontier_pos hΩ_open hΩ_proper hx
  have h0_bound : c⁻¹ * ℓ ≤ Metric.infDist x (frontier Ω) := by
    have h := hjohn 0 ⟨le_rfl, hℓ⟩
    simpa [h0] using h
  have hℓ_le_cd : ℓ ≤ c * Metric.infDist x (frontier Ω) := by
    have h := mul_le_mul_of_nonneg_left h0_bound hc_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at h
  have hd_le_dist : Metric.infDist x (frontier Ω) ≤ dist x ξ :=
    Metric.infDist_le_dist_of_mem hξ_fr
  have hdist_le_ℓ : dist x ξ ≤ ℓ := by
    have hed : edist (γ 0) (γ ℓ) ≤ eVariationOn γ (Set.Icc 0 ℓ) :=
      eVariationOn.edist_le γ ⟨le_rfl, hℓ⟩ ⟨hℓ, le_rfl⟩
    have hvar : eVariationOn γ (Set.Icc 0 ℓ) = ENNReal.ofReal ℓ := by
      simpa [Set.uIcc_of_le hℓ, hℓ] using hunit ⟨le_rfl, hℓ⟩ ⟨hℓ, le_rfl⟩
    rw [h0, hℓ_eq, hvar, edist_dist] at hed
    exact ENNReal.ofReal_le_ofReal_iff hℓ |>.mp hed
  refine ⟨mem_visualBoundary_iff.mpr ⟨hξ_fr, ℓ, γ, hℓ, hunit, h0, hℓ_eq, himg,
    hℓ_le_cd.trans (mul_le_mul_of_nonneg_left hd_le_dist hc_pos.le), fun t ht ↦ ?_⟩, ?_⟩
  · have h1 : c⁻¹ * min t (ℓ - t) ≤ c⁻¹ * (ℓ - t) :=
      mul_le_mul_of_nonneg_left (min_le_right t (ℓ - t)) (inv_nonneg.mpr hc_pos.le)
    exact h1.trans (hjohn t ⟨ht.1.le, ht.2.le⟩)
  · rw [Metric.mem_ball, dist_comm]
    have hcd_pos : 0 < c * Metric.infDist x (frontier Ω) := mul_pos hc_pos hd_pos
    linarith

end VisualBoundary

end Metric

namespace MeasureTheory

/-- A subset $\Omega \subseteq \mathbb{R}^n$ admits the *$(p, \beta)$-Hardy inequality* if there
exists $C > 0$ such that
$$\int_\Omega |u(x)|^p \mathrm{dist}(x, \partial\Omega)^{\beta - p}\,\mathrm{d}x \le
  C \int_\Omega |\nabla u(x)|^p \mathrm{dist}(x, \partial\Omega)^\beta\,\mathrm{d}x$$
for every $u \in C_c^\infty(\mathbb{R}^n)$ with $\mathrm{tsupport}(u) \subseteq \Omega$. -/
def AdmitsWeightedHardy {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (p β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → HasCompactSupport u → tsupport u ⊆ Ω →
        ∫ x in Ω, |u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p) ≤
          C * ∫ x in Ω, ‖gradient u x‖ ^ p * Metric.infDist x (frontier Ω) ^ β

/-- Definitional unfolding of `MeasureTheory.AdmitsWeightedHardy`. -/
theorem admitsWeightedHardy_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (p β : ℝ) :
    AdmitsWeightedHardy Ω p β =
      (∃ C : ℝ, 0 < C ∧
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → HasCompactSupport u → tsupport u ⊆ Ω →
            ∫ x in Ω, |u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p) ≤
              C * ∫ x in Ω, ‖gradient u x‖ ^ p * Metric.infDist x (frontier Ω) ^ β) := by
  unfold AdmitsWeightedHardy
  rfl

/-- Membership-style characterization of `MeasureTheory.AdmitsWeightedHardy`. -/
@[simp]
theorem admitsWeightedHardy_iff {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (p β : ℝ) :
    AdmitsWeightedHardy Ω p β ↔
      ∃ C : ℝ, 0 < C ∧
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → HasCompactSupport u → tsupport u ⊆ Ω →
            ∫ x in Ω, |u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p) ≤
              C * ∫ x in Ω, ‖gradient u x‖ ^ p * Metric.infDist x (frontier Ω) ^ β := by
  unfold AdmitsWeightedHardy
  rfl

private theorem norm_gradient_eq_norm_fderiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (u : F → ℝ) (x : F) :
    ‖gradient u x‖ = ‖fderiv ℝ u x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-- Characterization of `AdmitsWeightedHardy` using the operator norm of `fderiv ℝ u`. -/
theorem admitsWeightedHardy_iff_fderiv {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (p β : ℝ) :
    AdmitsWeightedHardy Ω p β ↔
      ∃ C : ℝ, 0 < C ∧
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → HasCompactSupport u → tsupport u ⊆ Ω →
            ∫ x in Ω, |u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p) ≤
              C * ∫ x in Ω, ‖fderiv ℝ u x‖ ^ p * Metric.infDist x (frontier Ω) ^ β := by
  simp_rw [admitsWeightedHardy_iff, norm_gradient_eq_norm_fderiv]

private theorem integrableOn_rpow_mul_frontierDist {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {p : ℝ} (hp : 0 < p) (α : ℝ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cont : Continuous w)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_closed : IsClosed K)
    (hK_sub : K ⊆ Ω) (hw_zero : ∀ x, x ∉ K → w x = 0) :
    IntegrableOn (fun x ↦ |w x| ^ p * Metric.infDist x (frontier Ω) ^ α) Ω volume := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ |w x| ^ p * Metric.infDist x (frontier Ω) ^ α
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxΩ : x ∈ Ω
    · have hd_ne : Metric.infDist x (frontier Ω) ≠ 0 :=
        (Metric.infDist_frontier_pos hΩ_open hΩ_proper hxΩ).ne'
      have h1 : ContinuousAt (fun y ↦ |w y| ^ p) x :=
        (hw_cont.abs.continuousAt).rpow continuousAt_const (Or.inr hp)
      have h2 : ContinuousAt (fun y ↦ Metric.infDist y (frontier Ω) ^ α) x :=
        (Metric.continuous_infDist_pt (frontier Ω)).continuousAt.rpow continuousAt_const
          (Or.inl hd_ne)
      exact h1.mul h2
    · have hxK : x ∉ K := fun hxK ↦ hxΩ (hK_sub hxK)
      have hev : F =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hxK] with y hy
        simp [F, hw_zero y hy, Real.zero_rpow hp.ne']
      exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
  have hF_supp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx ↦ ?_
    by_contra hxK
    exact hx (by simp [F, hw_zero x hxK, Real.zero_rpow hp.ne'])
  exact (hF_cont.integrable_of_hasCompactSupport hF_supp).integrableOn

/-- On any proper open set $\Omega \subsetneq \mathbb{R}^n$ and $p > 0$, the left-hand weighted
integral in `AdmitsWeightedHardy` is `IntegrableOn` $\Omega$ for every smooth compactly supported
test function with `tsupport u ⊆ Ω`. -/
theorem integrableOn_weightedHardy_lhs {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {p : ℝ} (hp : 0 < p) (β : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hu_supp : HasCompactSupport u) (hu_sub : tsupport u ⊆ Ω) :
    IntegrableOn (fun x ↦ |u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p)) Ω volume :=
  integrableOn_rpow_mul_frontierDist hΩ_open hΩ_proper hp (β - p) hu_diff.continuous
    hu_supp (isClosed_tsupport u) hu_sub fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx

/-- On any proper open set $\Omega \subsetneq \mathbb{R}^n$ and $p > 0$, the right-hand weighted
gradient integral in `AdmitsWeightedHardy` is `IntegrableOn` $\Omega$ for every smooth compactly
supported test function with `tsupport u ⊆ Ω`. -/
theorem integrableOn_weightedHardy_rhs {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {p : ℝ} (hp : 0 < p) (β : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hu_supp : HasCompactSupport u) (hu_sub : tsupport u ⊆ Ω) :
    IntegrableOn (fun x ↦ ‖gradient u x‖ ^ p * Metric.infDist x (frontier Ω) ^ β) Ω volume := by
  have hgrad_cont : Continuous (fun x ↦ ‖gradient u x‖) := by
    simp_rw [norm_gradient_eq_norm_fderiv]
    exact (hu_diff.continuous_fderiv (by simp)).norm
  have hgrad_zero : ∀ x, x ∉ tsupport u → ‖gradient u x‖ = 0 := fun x hx ↦ by
    rw [norm_gradient_eq_norm_fderiv]
    have hev : u =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [hev.fderiv_eq]
    simp
  have hint := integrableOn_rpow_mul_frontierDist hΩ_open hΩ_proper hp β hgrad_cont
    hu_supp (isClosed_tsupport u) hu_sub hgrad_zero
  simpa only [abs_norm] using hint

end MeasureTheory
