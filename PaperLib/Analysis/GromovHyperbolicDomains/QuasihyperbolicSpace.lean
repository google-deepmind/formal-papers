module

public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicMetric
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Order.Interval.Finite

/-!
# The Quasihyperbolic Metric Space, Properness, Infinitesimal Density, and Inradius

This module develops the intrinsic quasihyperbolic metric $k_s$ on open proper connected subsets
$s \subsetneq E$ of a real normed space $E$, together with the domain inradius $r(s)$:

- **Piecewise-$C^1$ integrability and Gehring--Palka bounds
  (`Metric.intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On`,
  `Metric.distRatio_le_quasihyperbolicLength_of_isPiecewiseC1On`,
  `Metric.abs_log_boundaryDist_sub_le_quasihyperbolicLength_of_isPiecewiseC1On`)**: extends
  quasihyperbolic speed integrability, the Gehring--Palka distance-ratio lower bound, and
  logarithmic boundary-distance oscillation bounds from $C^1$ paths to piecewise-$C^1$ paths,
  alongside translation, dilation, linear isometry, and $C^1$ conformal density change laws for
  `Metric.quasihyperbolicLength`.
- **Quasihyperbolic extended and real distances (`Metric.quasihyperbolicEDist`,
  `Metric.quasihyperbolicDist`)**: defined by infimizing `Metric.quasihyperbolicLength` over
  piecewise-$C^1$ curves in $s$ parametrized on $[0, 1]$, satisfying symmetry, the triangle
  inequality, finiteness on open connected subsets, the Gehring--Palka lower bound
  $j_s(x, y) \le k_s(x, y)$, and Euclidean ball segment upper bounds.
- **Metric space structure, properness, and infinitesimal density
  (`Metric.quasihyperbolicMetricSpace`, `Metric.properSpace_quasihyperbolicMetricSpace`,
  `Metric.tendsto_quasihyperbolicDist_div_dist`)**: equips $(s, k_s)$ with a `MetricSpace`
  inducing the subspace topology, proves properness when $E$ is finite-dimensional, and
  establishes $\lim_{y \to x} k_s(x, y) / \|x - y\| = \delta_s(x)^{-1}$.
- **Similarity and $C^1$ conformal invariance (`Metric.quasihyperbolicDist_similarity`,
  `Metric.quasihyperbolicDist_eq_of_c1_diffeo`)**: invariance of $k_s$ under translations,
  nonzero dilations, linear isometric equivalences, similarities $x \mapsto b + c\,Q x$, and
  $C^1$ conformal diffeomorphisms.
- **Inradius (`Metric.inradius`)**: defines $r(s) = \sup_{x \in s} \delta_s(x) \in [0, \infty]$
  in pseudometric spaces, with finiteness on bounded proper subsets, similarity scaling, and
  concrete witnesses on balls and punctured spaces.

## Main declarations

- `Metric.intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On`,
  `Metric.distRatio_le_quasihyperbolicLength_of_isPiecewiseC1On`,
  `Metric.abs_log_boundaryDist_sub_le_quasihyperbolicLength_of_isPiecewiseC1On`: piecewise-$C^1$
  integrability and Gehring--Palka bounds.
- `Metric.quasihyperbolicLength_add_left`, `Metric.quasihyperbolicLength_smul₀`,
  `Metric.quasihyperbolicLength_linearIsometry`, `Metric.quasihyperbolicLength_eq_of_c1_density`:
  similarity and $C^1$ conformal transformation laws for quasihyperbolic path length.
- `Metric.quasihyperbolicEDist`, `Metric.quasihyperbolicDist`, `Metric.quasihyperbolicEDist_lt_top`,
  `Metric.quasihyperbolicDist_triangle`, `Metric.distRatio_le_quasihyperbolicDist`: extended and
  real-valued quasihyperbolic distances, finiteness, and Gehring--Palka lower bound.
- `Metric.quasihyperbolicDist_le_div_of_dist_lt_boundaryDist`,
  `Metric.quasihyperbolicDist_le_neg_log_of_dist_lt_boundaryDist`: Euclidean ball segment upper
  bounds.
- `Metric.quasihyperbolicMetricSpace`, `Metric.properSpace_quasihyperbolicMetricSpace`,
  `Metric.tendsto_quasihyperbolicDist_div_dist`: metric space structure, finite-dimensional
  properness, and infinitesimal quasihyperbolic density limit.
- `Metric.quasihyperbolicDist_add_left`, `Metric.quasihyperbolicDist_smul₀`,
  `Metric.quasihyperbolicDist_linearIsometry`, `Metric.quasihyperbolicDist_similarity`,
  `Metric.quasihyperbolicDist_eq_of_c1_diffeo`: similarity and conformal invariance of
  quasihyperbolic distance.
- `Metric.inradius`, `Metric.inradius_lt_top_of_isBounded`, `Metric.inradius_ball`: domain
  inradius, boundedness finiteness, similarity scaling, and open-ball evaluation.

## References

* Abhishek Pandey, *A complete classification of isometries of quasihyperbolic domains*,
  arXiv:2611.24282 (2026) (source licensed under CC BY 4.0).
-/

namespace Metric

@[expose] public section

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal Pointwise

/-! ### Piecewise-`C¹` Gehring--Palka bounds and length transformation laws -/

section PiecewiseC1Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiffOn_piece_hasDerivAt {γ : ℝ → E} {c d : ℝ} (hcd : c < d)
    (hc1 : ContDiffOn ℝ 1 γ (Icc c d)) :
    ContinuousOn (derivWithin γ (Icc c d)) (Icc c d) ∧
      ∀ t ∈ Ioo c d, HasDerivAt γ (derivWithin γ (Icc c d) t) t := by
  refine ⟨hc1.continuousOn_derivWithin (uniqueDiffOn_Icc hcd) le_rfl, fun t ht ↦ ?_⟩
  have hnhds : Icc c d ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hdiff : DifferentiableAt ℝ γ t := (hc1.differentiableOn one_ne_zero).differentiableAt hnhds
  simpa only [derivWithin_of_mem_nhds hnhds] using hdiff.hasDerivAt

/-- For a piecewise-$C^1$ curve $\gamma$ remaining in an open proper subset $s \subsetneq E$ on
$\mathrm{uIcc}(a, b)$, the quasihyperbolic speed $\delta_s(\gamma(t))^{-1} \|\gamma'(t)\|$ is
interval integrable on $a..b$. -/
theorem intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On {s : Set E} (hs : IsOpen s)
    (hne : sᶜ.Nonempty) {γ : ℝ → E} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hmem : ∀ t ∈ uIcc a b, γ t ∈ s) :
    IntervalIntegrable (fun t ↦ quasihyperbolicDensity s (γ t) * ‖deriv γ t‖) volume a b := by
  obtain ⟨p, _, hC1⟩ := hγ.exists_breakpoints
  have hmin : IntervalIntegrable (fun t ↦ quasihyperbolicDensity s (γ t) * ‖deriv γ t‖)
      volume (min a b) (max a b) := by
    refine TauCeti.Icc_induction_of_disjoint_Ioo (p := p)
      (Q := fun (c d : ℝ) ↦
        IntervalIntegrable (fun t ↦ quasihyperbolicDensity s (γ t) * ‖deriv γ t‖) volume c d)
      (fun c d hcd hsub hdisj ↦ ?_) (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
      min_le_max Icc_min_max.subset
    rcases hcd.eq_or_lt with rfl | hlt
    · exact IntervalIntegrable.refl
    have hsubu : Icc c d ⊆ uIcc a b := (Icc_min_max (a := a) (b := b)) ▸ hsub
    have hc1 : ContDiffOn ℝ 1 γ (Icc c d) := hC1 c d hsubu hdisj
    obtain ⟨hdcont, hderiv⟩ := contDiffOn_piece_hasDerivAt hlt hc1
    exact intervalIntegrable_quasihyperbolicSpeed hs hne (uIcc_of_le hlt.le ▸ hc1.continuousOn)
      (uIoo_of_le hlt.le ▸ hderiv) (uIcc_of_le hlt.le ▸ hdcont)
      fun t ht ↦ hmem t (hsubu (uIcc_of_le hlt.le ▸ ht))
  rcases le_total a b with hab | hba
  · simpa only [min_eq_left hab, max_eq_right hab] using hmin
  · simpa only [min_eq_right hba, max_eq_left hba] using hmin.symm

/-- **Piecewise-$C^1$ Gehring--Palka lower bound**: for any open proper subset $s \subsetneq E$
and any piecewise-$C^1$ curve $\gamma : \mathbb{R} \to E$ remaining in $s$ on
$\mathrm{uIcc}(a, b)$, $j_s(\gamma(a), \gamma(b)) \le k_s(\gamma; a, b)$. -/
theorem distRatio_le_quasihyperbolicLength_of_isPiecewiseC1On {s : Set E} (hs : IsOpen s)
    (hne : sᶜ.Nonempty) {γ : ℝ → E} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hmem : ∀ t ∈ uIcc a b, γ t ∈ s) :
    distRatio s (γ a) (γ b) ≤ quasihyperbolicLength s γ a b := by
  wlog hab : a ≤ b generalizing a b
  · rw [distRatio_comm, quasihyperbolicLength_symm]
    exact this hγ.symm (fun t ht ↦ hmem t (uIcc_comm b a ▸ ht)) (le_of_not_ge hab)
  have hint : IntervalIntegrable (fun t ↦ quasihyperbolicDensity s (γ t) * ‖deriv γ t‖)
      volume a b :=
    intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On hs hne hγ hmem
  obtain ⟨p, _, hC1⟩ := hγ.exists_breakpoints
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := p)
    (Q := fun c d ↦ distRatio s (γ c) (γ d) ≤ quasihyperbolicLength s γ c d)
    (fun c d hcd hsub hdisj ↦ ?_) (fun c m d hcm hmd hsub h₁ h₂ ↦ ?_) hab Subset.rfl
  · rcases hcd.eq_or_lt with rfl | hlt
    · simp
    have hsubu : Icc c d ⊆ uIcc a b := uIcc_of_le hab ▸ hsub
    have hc1 : ContDiffOn ℝ 1 γ (Icc c d) := hC1 c d hsubu hdisj
    obtain ⟨hdcont, hderiv⟩ := contDiffOn_piece_hasDerivAt hlt hc1
    exact distRatio_le_quasihyperbolicLength hs hne (uIcc_of_le hlt.le ▸ hc1.continuousOn)
      (uIoo_of_le hlt.le ▸ hderiv) (uIcc_of_le hlt.le ▸ hdcont)
      fun t ht ↦ hmem t (hsubu (uIcc_of_le hlt.le ▸ ht))
  · have hmem' : ∀ t ∈ Icc a b, γ t ∈ s := fun t ht ↦ hmem t (uIcc_of_le hab ▸ ht)
    have htri : distRatio s (γ c) (γ d) ≤ distRatio s (γ c) (γ m) + distRatio s (γ m) (γ d) :=
      distRatio_triangle hs hne (hmem' c (hsub ⟨le_rfl, hcm.trans hmd⟩))
        (hmem' m (hsub ⟨hcm, hmd⟩)) (hmem' d (hsub ⟨hcm.trans hmd, le_rfl⟩))
    have hadd : quasihyperbolicLength s γ c m + quasihyperbolicLength s γ m d =
        quasihyperbolicLength s γ c d :=
      quasihyperbolicLength_add (mem_uIcc_of_le hcm hmd)
        (hint.mono_set (uIcc_of_le (hcm.trans hmd) ▸ uIcc_of_le hab ▸ hsub))
    linarith

/-- **Piecewise-$C^1$ logarithmic boundary-distance oscillation bound**: for any piecewise-$C^1$
curve $\gamma$ in an open proper subset $s \subsetneq E$,
$|\log \delta_s(\gamma(b)) - \log \delta_s(\gamma(a))| \le k_s(\gamma; a, b)$. -/
theorem abs_log_boundaryDist_sub_le_quasihyperbolicLength_of_isPiecewiseC1On {s : Set E}
    (hs : IsOpen s) (hne : sᶜ.Nonempty) {γ : ℝ → E} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hmem : ∀ t ∈ uIcc a b, γ t ∈ s) :
    |Real.log (boundaryDist s (γ b)) - Real.log (boundaryDist s (γ a))| ≤
      quasihyperbolicLength s γ a b := by
  refine (abs_log_boundaryDist_sub_le_distRatio hs hne (hmem b right_mem_uIcc)
    (hmem a left_mem_uIcc)).trans ?_
  rw [distRatio_comm]
  exact distRatio_le_quasihyperbolicLength_of_isPiecewiseC1On hs hne hγ hmem

/-- Boundary distance is invariant under any linear isometric equivalence
$L : E \simeqₗᵢ[\mathbb{R}] F$. -/
theorem boundaryDist_linearIsometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (s : Set E) (x : E) :
    boundaryDist (L '' s) (L x) = boundaryDist s x := by
  rw [boundaryDist_def, boundaryDist_def, ← image_compl_eq L.bijective]
  exact infDist_image L.isometry

/-- Quasihyperbolic path length is invariant under left translation $z \mapsto v + z$. -/
theorem quasihyperbolicLength_add_left (v : E) (s : Set E) (γ : ℝ → E) (a b : ℝ) :
    quasihyperbolicLength ((v + ·) '' s) (fun t ↦ v + γ t) a b = quasihyperbolicLength s γ a b := by
  simp only [quasihyperbolicLength_def]
  refine TauCeti.densityLength_congr_of_eqOn fun t _ ↦ ?_
  dsimp only
  rw [quasihyperbolicDensity_def, quasihyperbolicDensity_def, boundaryDist_add_left,
    deriv_const_add]

/-- Quasihyperbolic path length is invariant under dilation $z \mapsto c \cdot z$ for any nonzero
real scalar $c \neq 0$. -/
theorem quasihyperbolicLength_smul₀ {c : ℝ} (hc : c ≠ 0) (s : Set E) (γ : ℝ → E) (a b : ℝ) :
    quasihyperbolicLength (c • s) (fun t ↦ c • γ t) a b = quasihyperbolicLength s γ a b := by
  simp only [quasihyperbolicLength_def]
  refine TauCeti.densityLength_congr_of_eqOn fun t _ ↦ ?_
  dsimp only
  have hderiv : deriv (fun u ↦ c • γ u) t = c • deriv γ t := by
    by_cases h : DifferentiableAt ℝ γ t
    · exact (h.hasDerivAt.const_smul c).deriv
    · have h' : ¬ DifferentiableAt ℝ (fun u ↦ c • γ u) t := fun hsm ↦ by
        have heq : γ = fun u ↦ c⁻¹ • (c • γ u) := by ext u; simp [hc]
        exact h (heq ▸ hsm.const_smul c⁻¹)
      rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h', smul_zero]
  have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
  rw [quasihyperbolicDensity_def, quasihyperbolicDensity_def, boundaryDist_smul₀ hc, mul_inv,
    hderiv, norm_smul, Real.norm_eq_abs]
  calc (|c|⁻¹ * (boundaryDist s (γ t))⁻¹) * (|c| * ‖deriv γ t‖)
      = (|c|⁻¹ * |c|) * ((boundaryDist s (γ t))⁻¹ * ‖deriv γ t‖) := by ring
    _ = (boundaryDist s (γ t))⁻¹ * ‖deriv γ t‖ := by rw [inv_mul_cancel₀ habs, one_mul]

/-- Quasihyperbolic path length is invariant under any linear isometric equivalence
$L : E \simeqₗᵢ[\mathbb{R}] F$. -/
theorem quasihyperbolicLength_linearIsometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (s : Set E) (γ : ℝ → E) (a b : ℝ) :
    quasihyperbolicLength (L '' s) (L ∘ γ) a b = quasihyperbolicLength s γ a b := by
  simp only [quasihyperbolicLength_def]
  refine TauCeti.densityLength_congr_of_eqOn fun t _ ↦ ?_
  dsimp only
  have hderiv : ‖deriv (L ∘ γ) t‖ = ‖deriv γ t‖ := by
    by_cases h : DifferentiableAt ℝ γ t
    · have hc : deriv (L ∘ γ) t = L (deriv γ t) :=
        (L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
          h.hasDerivAt).deriv
      rw [hc, L.norm_map]
    · have h' : ¬ DifferentiableAt ℝ (L ∘ γ) t := fun hL ↦ by
        have hcomp : γ = L.symm ∘ (L ∘ γ) := by ext u; simp
        exact h (hcomp ▸
          L.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp t hL)
      rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h',
        norm_zero, norm_zero]
  rw [quasihyperbolicDensity_def, quasihyperbolicDensity_def, Function.comp_apply,
    boundaryDist_linearIsometry, hderiv]

/-- **Conformal density change for quasihyperbolic path length**: if $f : E \to F$ is $C^1$ on an
open set $s$, $\lambda : E \to \mathbb{R}$ is strictly positive on $s$,
$\|Df(x)v\| = \lambda(x)\|v\|$, and $\delta_t(f(x)) = \lambda(x)\,\delta_s(x)$ for all $x \in s$,
then every piecewise-$C^1$ path $\gamma$ in $s$ satisfies
$k_t(f \circ \gamma; a, b) = k_s(\gamma; a, b)$. -/
theorem quasihyperbolicLength_eq_of_c1_density {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set E} {t : Set F} (hs : IsOpen s) {f : E → F} {lam : E → ℝ}
    (hf : ContDiffOn ℝ 1 f s) (hlam : ∀ x ∈ s, 0 < lam x)
    (hdf : ∀ x ∈ s, ∀ v : E, ‖fderiv ℝ f x v‖ = lam x * ‖v‖)
    (hbd : ∀ x ∈ s, boundaryDist t (f x) = lam x * boundaryDist s x)
    {γ : ℝ → E} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hmem : ∀ u ∈ uIcc a b, γ u ∈ s) :
    quasihyperbolicLength t (f ∘ γ) a b = quasihyperbolicLength s γ a b := by
  obtain ⟨p, hp⟩ := hγ.exists_finset_differentiableAt
  rw [quasihyperbolicLength_def, quasihyperbolicLength_def, TauCeti.densityLength_def,
    TauCeti.densityLength_def]
  simp_rw [← Icc_min_max, ← restrict_Ioo_eq_restrict_Icc, Ioo_min_max]
  refine integral_congr_ae ?_
  have hnot_p : ∀ᵐ u ∂volume.restrict (uIoo a b), u ∉ (↑p : Set ℝ) :=
    ae_restrict_of_ae (p.countable_toSet.ae_notMem volume)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hnot_p] with u hu hup
  have hu_mem : γ u ∈ s := hmem u (uIoo_subset_uIcc_self hu)
  have hγu : DifferentiableAt ℝ γ u := hp u ⟨(Ioo_min_max (a := a) (b := b)) ▸ hu, hup⟩
  have hfu : DifferentiableAt ℝ f (γ u) :=
    (hf.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hu_mem)
  have hderiv : deriv (f ∘ γ) u = fderiv ℝ f (γ u) (deriv γ u) :=
    (hfu.hasFDerivAt.comp_hasDerivAt u hγu.hasDerivAt).deriv
  have hlam_pos : 0 < lam (γ u) := hlam (γ u) hu_mem
  rw [quasihyperbolicDensity_def, quasihyperbolicDensity_def, Function.comp_apply,
    hbd (γ u) hu_mem, hderiv, hdf (γ u) hu_mem (deriv γ u), mul_inv]
  calc ((lam (γ u))⁻¹ * (boundaryDist s (γ u))⁻¹) * (lam (γ u) * ‖deriv γ u‖)
      = ((lam (γ u))⁻¹ * lam (γ u)) * ((boundaryDist s (γ u))⁻¹ * ‖deriv γ u‖) := by ring
    _ = (boundaryDist s (γ u))⁻¹ * ‖deriv γ u‖ := by
        rw [inv_mul_cancel₀ hlam_pos.ne', one_mul]

end PiecewiseC1Bridge

/-! ### Quasihyperbolic distance and Gehring--Palka / ball estimates -/

section QuasihyperbolicDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **extended quasihyperbolic distance** $k_s^{\infty}(x, y) \in [0, \infty]$ between
$x, y \in E$ relative to $s \subseteq E$, defined as the infimum of quasihyperbolic path lengths
over piecewise-$C^1$ curves $\gamma : \mathbb{R} \to E$ on $[0, 1]$ joining $x$ to $y$ within $s$.
When no such curve exists, the infimum takes the value $\infty$. -/
noncomputable def quasihyperbolicEDist (s : Set E) (x y : E) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → E) (_ : γ 0 = x) (_ : γ 1 = y) (_ : TauCeti.IsPiecewiseC1On γ 0 1)
    (_ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s), ENNReal.ofReal (quasihyperbolicLength s γ 0 1)

/-- Definitional unfolding of `Metric.quasihyperbolicEDist`. -/
lemma quasihyperbolicEDist_def (s : Set E) (x y : E) :
    quasihyperbolicEDist s x y =
      ⨅ (γ : ℝ → E) (_ : γ 0 = x) (_ : γ 1 = y) (_ : TauCeti.IsPiecewiseC1On γ 0 1)
        (_ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s), ENNReal.ofReal (quasihyperbolicLength s γ 0 1) := rfl

/-- The **quasihyperbolic distance** $k_s(x, y) \in \mathbb{R}$ between $x, y \in E$ relative to
$s \subseteq E$, defined as `(Metric.quasihyperbolicEDist s x y).toReal`. When no admissible
piecewise-$C^1$ curve in $s$ joins $x$ and $y$, this inherits `ENNReal.toReal ⊤ = 0`; metric
results assume $s$ is open, connected, and proper so that $k_s^{\infty}(x, y) < \infty$ for all
$x, y \in s$. -/
noncomputable def quasihyperbolicDist (s : Set E) (x y : E) : ℝ :=
  (quasihyperbolicEDist s x y).toReal

/-- Definitional unfolding of `Metric.quasihyperbolicDist`. -/
lemma quasihyperbolicDist_def (s : Set E) (x y : E) :
    quasihyperbolicDist s x y = (quasihyperbolicEDist s x y).toReal := rfl

/-- Any admissible piecewise-$C^1$ path $\gamma$ in $s$ from $x$ to $y$ on $[0, 1]$ bounds
`Metric.quasihyperbolicEDist s x y` from above. -/
lemma quasihyperbolicEDist_le_quasihyperbolicLength {s : Set E} {x y : E} {γ : ℝ → E}
    (h0 : γ 0 = x) (h1 : γ 1 = y) (hγ : TauCeti.IsPiecewiseC1On γ 0 1)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s) :
    quasihyperbolicEDist s x y ≤ ENNReal.ofReal (quasihyperbolicLength s γ 0 1) := by
  rw [quasihyperbolicEDist_def]
  exact iInf_le_of_le γ (iInf_le_of_le h0 (iInf_le_of_le h1 (iInf_le_of_le hγ
    (iInf_le _ hmem))))

/-- Any admissible piecewise-$C^1$ path $\gamma$ in $s$ from $x$ to $y$ on $[0, 1]$ bounds
`Metric.quasihyperbolicDist s x y` from above. -/
lemma quasihyperbolicDist_le_quasihyperbolicLength {s : Set E} {x y : E} {γ : ℝ → E}
    (h0 : γ 0 = x) (h1 : γ 1 = y) (hγ : TauCeti.IsPiecewiseC1On γ 0 1)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s) :
    quasihyperbolicDist s x y ≤ quasihyperbolicLength s γ 0 1 := by
  rw [quasihyperbolicDist_def]
  exact ENNReal.toReal_le_of_le_ofReal (quasihyperbolicLength_nonneg s γ 0 1)
    (quasihyperbolicEDist_le_quasihyperbolicLength h0 h1 hγ hmem)

/-- For any $x \in s$, the extended quasihyperbolic distance from $x$ to itself is $0$. -/
@[simp, grind =]
lemma quasihyperbolicEDist_self {s : Set E} {x : E} (hx : x ∈ s) :
    quasihyperbolicEDist s x x = 0 := by
  refine le_antisymm ?_ (zero_le (α := ℝ≥0∞))
  have hlen := quasihyperbolicEDist_le_quasihyperbolicLength (s := s) (γ := fun _ ↦ x)
    rfl rfl (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const) (fun _ _ ↦ hx)
  simpa using hlen

/-- For any $x \in E$, the quasihyperbolic distance from $x$ to itself vanishes. -/
@[simp, grind =]
lemma quasihyperbolicDist_self (s : Set E) (x : E) :
    quasihyperbolicDist s x x = 0 := by
  by_cases hx : x ∈ s
  · simp [quasihyperbolicDist_def, quasihyperbolicEDist_self hx]
  · rw [quasihyperbolicDist_def, quasihyperbolicEDist_def]
    have htop : (⨅ (γ : ℝ → E) (_ : γ 0 = x) (_ : γ 1 = x)
        (_ : TauCeti.IsPiecewiseC1On γ 0 1) (_ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s),
        ENNReal.ofReal (quasihyperbolicLength s γ 0 1)) = ⊤ := by
      simp only [iInf_eq_top]
      intro γ h0 _ _ hmem
      exact absurd (h0 ▸ hmem 0 (left_mem_Icc.mpr (zero_le_one' ℝ))) hx
    rw [htop, ENNReal.toReal_top]

/-- The extended quasihyperbolic distance is symmetric in $x$ and $y$. -/
lemma quasihyperbolicEDist_comm (s : Set E) (x y : E) :
    quasihyperbolicEDist s x y = quasihyperbolicEDist s y x := by
  suffices h : ∀ a b : E, quasihyperbolicEDist s a b ≤ quasihyperbolicEDist s b a from
    le_antisymm (h x y) (h y x)
  intro a b
  rw [quasihyperbolicEDist_def, quasihyperbolicEDist_def]
  refine le_iInf fun γ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ le_iInf fun hγ ↦ le_iInf fun hmem ↦ ?_
  let γr : ℝ → E := fun t ↦ γ (1 - t)
  have hγr : TauCeti.IsPiecewiseC1On γr 0 1 := by
    simpa [γr] using (hγ.comp_const_sub 1).symm
  have hmemr : ∀ t ∈ Icc (0 : ℝ) 1, γr t ∈ s := fun t ht ↦
    hmem (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hlen : quasihyperbolicLength s γr 0 1 = quasihyperbolicLength s γ 0 1 := by
    have hγr_eq : γr = fun t ↦ γ (-1 * t + 1) := by ext t; dsimp [γr]; ring_nf
    rw [hγr_eq, quasihyperbolicLength_comp_mul_add, show -1 * (0 : ℝ) + 1 = 1 by norm_num,
      show -1 * (1 : ℝ) + 1 = 0 by norm_num, quasihyperbolicLength_symm]
  rw [← hlen]
  exact quasihyperbolicEDist_le_quasihyperbolicLength
    (by simp [γr, h1]) (by simp [γr, h0]) hγr hmemr

/-- The quasihyperbolic distance is symmetric in $x$ and $y$. -/
lemma quasihyperbolicDist_comm (s : Set E) (x y : E) :
    quasihyperbolicDist s x y = quasihyperbolicDist s y x := by
  simp only [quasihyperbolicDist_def, quasihyperbolicEDist_comm]

/-- The quasihyperbolic distance is always nonnegative. -/
lemma quasihyperbolicDist_nonneg (s : Set E) (x y : E) :
    0 ≤ quasihyperbolicDist s x y :=
  ENNReal.toReal_nonneg

private lemma isPiecewiseC1On_comp_double_left {γ : ℝ → E}
    (hγ : TauCeti.IsPiecewiseC1On γ 0 1) :
    TauCeti.IsPiecewiseC1On (fun t ↦ γ (2 * t)) 0 (1 / 2) := by
  obtain ⟨p, hp, hC1⟩ := hγ.exists_breakpoints
  have hcont : ContinuousOn (fun t : ℝ ↦ γ (2 * t)) (uIcc 0 (1 / 2)) :=
    hγ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht ⊢
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine TauCeti.IsPiecewiseC1On.of_breakpoints hcont (p.image (· / 2)) ?_ fun c d hcd hdisj ↦ ?_
  · intro x hx
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' := hp hy
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hy' ⊢
    exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  · rw [uIcc_of_le (by norm_num)] at hcd
    have hsub : Icc (2 * c) (2 * d) ⊆ uIcc 0 1 := by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      have hc0 : 0 ≤ c := (hcd ⟨le_rfl, by linarith [ht.1, ht.2]⟩).1
      have hd1 : d ≤ 1 / 2 := (hcd ⟨by linarith [ht.1, ht.2], le_rfl⟩).2
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdisj' : Disjoint (↑p : Set ℝ) (Ioo (2 * c) (2 * d)) := by
      rw [Set.disjoint_left] at hdisj ⊢
      intro x hxp hx
      exact hdisj (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hxp))
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (hC1 (2 * c) (2 * d) hsub hdisj').comp
      (contDiff_const.mul contDiff_id).contDiffOn fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma isPiecewiseC1On_comp_double_right {γ : ℝ → E}
    (hγ : TauCeti.IsPiecewiseC1On γ 0 1) :
    TauCeti.IsPiecewiseC1On (fun t ↦ γ (2 * t - 1)) (1 / 2) 1 := by
  have hshift := (isPiecewiseC1On_comp_double_left hγ).comp_add_const (-1 / 2)
  have heq : (fun t : ℝ ↦ γ (2 * (t + -1 / 2))) = fun t ↦ γ (2 * t - 1) := by
    ext t; congr 1; ring
  have ha : (0 : ℝ) - -1 / 2 = 1 / 2 := by norm_num
  have hb : (1 / 2 : ℝ) - -1 / 2 = 1 := by norm_num
  rwa [heq, ha, hb] at hshift

/-- Triangle inequality for the extended quasihyperbolic distance on an arbitrary subset
$s \subseteq E$. -/
theorem quasihyperbolicEDist_triangle (s : Set E) (x y z : E) :
    quasihyperbolicEDist s x z ≤ quasihyperbolicEDist s x y + quasihyperbolicEDist s y z := by
  conv_rhs => rw [quasihyperbolicEDist_def, quasihyperbolicEDist_def]
  simp only [ENNReal.iInf_add]
  refine le_iInf fun γ₁ ↦ le_iInf fun h₁0 ↦ le_iInf fun h₁1 ↦ le_iInf fun hγ₁ ↦
    le_iInf fun hmem₁ ↦ ?_
  simp only [ENNReal.add_iInf]
  refine le_iInf fun γ₂ ↦ le_iInf fun h₂0 ↦ le_iInf fun h₂1 ↦
    le_iInf fun hγ₂ ↦ le_iInf fun hmem₂ ↦ ?_
  let γ : ℝ → E := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hγ : TauCeti.IsPiecewiseC1On γ 0 1 := by
    refine (isPiecewiseC1On_comp_double_left hγ₁).if_le (isPiecewiseC1On_comp_double_right hγ₂)
      (by norm_num) (by norm_num) ?_
    simp [h₁1, h₂0]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦ by
    by_cases h : t ≤ 1 / 2
    · rw [show γ t = γ₁ (2 * t) from by dsimp [γ]; split_ifs; rfl]
      exact hmem₁ (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · rw [show γ t = γ₂ (2 * t - 1) from by dsimp [γ]; split_ifs; rfl]
      exact hmem₂ (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
  have hlen_le : quasihyperbolicLength s γ 0 1 ≤
      quasihyperbolicLength s γ₁ 0 1 + quasihyperbolicLength s γ₂ 0 1 := by
    let g := fun t ↦ quasihyperbolicDensity s (γ t) * ‖deriv γ t‖
    by_cases hint : IntervalIntegrable g volume 0 1
    · have hadd : quasihyperbolicLength s γ 0 (1 / 2) + quasihyperbolicLength s γ (1 / 2) 1 =
          quasihyperbolicLength s γ 0 1 :=
        quasihyperbolicLength_add (by rw [uIcc_of_le zero_le_one]; constructor <;> norm_num) hint
      have hleft : quasihyperbolicLength s γ 0 (1 / 2) = quasihyperbolicLength s γ₁ 0 1 := by
        rw [quasihyperbolicLength_def,
          ← TauCeti.densityLength_congr (δ := fun t ↦ γ₁ (2 * t)) (γ := γ) fun t ht ↦ by
            rw [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
            dsimp [γ]; split_ifs with h
            · rfl
            · exact absurd ht.2.le h]
        have hcomp : (fun t ↦ γ₁ (2 * t)) = fun t ↦ γ₁ (2 * t + 0) := by simp
        rw [hcomp, ← quasihyperbolicLength_def, quasihyperbolicLength_comp_mul_add]
        norm_num
      have hright : quasihyperbolicLength s γ (1 / 2) 1 = quasihyperbolicLength s γ₂ 0 1 := by
        rw [quasihyperbolicLength_def,
          ← TauCeti.densityLength_congr (δ := fun t ↦ γ₂ (2 * t - 1)) (γ := γ) fun t ht ↦ by
            rw [uIoo_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
            dsimp [γ]; split_ifs with h
            · exact absurd ht.1 (not_lt.mpr h)
            · rfl]
        have hcomp : (fun t ↦ γ₂ (2 * t - 1)) = fun t ↦ γ₂ (2 * t + (-1)) := by
          ext t; ring_nf
        rw [hcomp, ← quasihyperbolicLength_def, quasihyperbolicLength_comp_mul_add]
        norm_num
      linarith
    · have hzero : quasihyperbolicLength s γ 0 1 = 0 := by
        rw [quasihyperbolicLength_def, TauCeti.densityLength_def, uIcc_of_le (zero_le_one' ℝ),
          integral_Icc_eq_integral_Ioc]
        have hnot : ¬ IntegrableOn g (Ioc 0 1) volume := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact hint
        exact integral_undef hnot
      rw [hzero]
      exact add_nonneg (quasihyperbolicLength_nonneg s γ₁ 0 1)
        (quasihyperbolicLength_nonneg s γ₂ 0 1)
  have hγ0 : γ 0 = x := by simp [γ, h₁0]
  have hγ1 : γ 1 = z := by
    dsimp [γ]
    split_ifs with h
    · norm_num at h
    · rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, h₂1]
  calc quasihyperbolicEDist s x z
      ≤ ENNReal.ofReal (quasihyperbolicLength s γ 0 1) :=
        quasihyperbolicEDist_le_quasihyperbolicLength hγ0 hγ1 hγ hmem
    _ ≤ ENNReal.ofReal (quasihyperbolicLength s γ₁ 0 1 + quasihyperbolicLength s γ₂ 0 1) :=
        ENNReal.ofReal_le_ofReal hlen_le
    _ = ENNReal.ofReal (quasihyperbolicLength s γ₁ 0 1) +
          ENNReal.ofReal (quasihyperbolicLength s γ₂ 0 1) :=
        ENNReal.ofReal_add (quasihyperbolicLength_nonneg s γ₁ 0 1)
          (quasihyperbolicLength_nonneg s γ₂ 0 1)

private lemma lineSegment_length_bounds {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty)
    {x y : E} (hx : x ∈ s) (hdist : dist x y < boundaryDist s x) :
    y ∈ s ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ s) ∧
      quasihyperbolicLength s (fun t : ℝ ↦ (1 - t) • x + t • y) 0 1 ≤
        dist x y / (boundaryDist s x - dist x y) ∧
      quasihyperbolicLength s (fun t : ℝ ↦ (1 - t) • x + t • y) 0 1 ≤
        -Real.log (1 - dist x y / boundaryDist s x) := by
  have hy : y ∈ s := by
    by_contra hy_not
    exact absurd (boundaryDist_le_dist_of_notMem hy_not) (not_le.mpr hdist)
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_eq : ∀ t : ℝ, γ t = x + t • (y - x) := fun t ↦ by
    dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel
  have hdist_γ : ∀ t ∈ Icc (0 : ℝ) 1, dist x (γ t) = t * dist x y := fun t ht ↦ by
    rw [hγ_eq t, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1, dist_comm, dist_eq_norm]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦ by
    by_contra hnot
    have hle : boundaryDist s x ≤ t * dist x y :=
      hdist_γ t ht ▸ boundaryDist_le_dist_of_notMem hnot
    have hmul : t * dist x y ≤ dist x y := mul_le_of_le_one_left dist_nonneg ht.2
    linarith
  have hderiv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    have heq : γ = fun u : ℝ ↦ x + u • (y - x) := funext hγ_eq
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hlen_eq : quasihyperbolicLength s γ 0 1 =
      ∫ t in (0 : ℝ)..1, dist x y / boundaryDist s (γ t) := by
    rw [quasihyperbolicLength_eq_integral zero_le_one fun t _ ↦ hderiv t]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [dist_comm, dist_eq_norm]
  have hδx : 0 < boundaryDist s x := boundaryDist_pos_of_isOpen hs hne hx
  have hden_pos : 0 < boundaryDist s x - dist x y := sub_pos.mpr hdist
  have hbd_lower : ∀ t ∈ Icc (0 : ℝ) 1,
      boundaryDist s x - t * dist x y ≤ boundaryDist s (γ t) := fun t ht ↦ by
    have hlip : boundaryDist s x - boundaryDist s (γ t) ≤ dist x (γ t) :=
      (le_abs_self _).trans (abs_boundaryDist_sub_le s x (γ t))
    linarith [hdist_γ t ht]
  have hc1 : ContDiffOn ℝ 1 γ (uIcc 0 1) :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const) |>.contDiffOn
  have hint_γ : IntervalIntegrable (fun t ↦ dist x y / boundaryDist s (γ t)) volume 0 1 := by
    have hsp := intervalIntegrable_quasihyperbolicSpeed hs hne hc1.continuousOn
      (fun t _ ↦ hderiv t) continuousOn_const (uIcc_of_le (zero_le_one' ℝ) ▸ hmem)
    simpa only [quasihyperbolicDensity_def, (hderiv _).deriv, div_eq_inv_mul, dist_comm,
      dist_eq_norm, norm_sub_rev] using hsp
  have hupper1 : quasihyperbolicLength s γ 0 1 ≤ dist x y / (boundaryDist s x - dist x y) := by
    rw [hlen_eq]
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_γ
      (intervalIntegrable_const (c := dist x y / (boundaryDist s x - dist x y))) fun t ht ↦ ?_
    · simpa using hmono
    · have hbd_t : boundaryDist s x - dist x y ≤ boundaryDist s (γ t) := by
        have hmul : t * dist x y ≤ dist x y := mul_le_of_le_one_left dist_nonneg ht.2
        linarith [hbd_lower t ht]
      exact div_le_div_of_nonneg_left dist_nonneg hden_pos hbd_t
  have hupper2 : quasihyperbolicLength s γ 0 1 ≤ -Real.log (1 - dist x y / boundaryDist s x) := by
    rcases eq_or_ne x y with rfl | hne_xy
    · have hγx : γ = fun _ ↦ x := by ext t; simp [γ, ← add_smul]
      simp [hγx, quasihyperbolicLength_const]
    have hd_pos : 0 < dist x y := dist_pos.mpr hne_xy
    let g : ℝ → ℝ := fun t ↦ dist x y / (boundaryDist s x - t * dist x y)
    have hg_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < boundaryDist s x - t * dist x y := fun t ht ↦ by
      have hmul : t * dist x y ≤ dist x y := mul_le_of_le_one_left dist_nonneg ht.2
      linarith
    have hint_g : IntervalIntegrable g volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      refine continuousOn_const.div
        (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
        fun t ht ↦ (hg_pos t ht).ne'
    have hle_g : quasihyperbolicLength s γ 0 1 ≤ ∫ t in (0 : ℝ)..1, g t := by
      rw [hlen_eq]
      exact intervalIntegral.integral_mono_on zero_le_one hint_γ hint_g fun t ht ↦
        div_le_div_of_nonneg_left dist_nonneg (hg_pos t ht) (hbd_lower t ht)
    let F : ℝ → ℝ := fun t ↦ -Real.log (boundaryDist s x - t * dist x y)
    have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (g t) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hlin : HasDerivAt (fun u : ℝ ↦ boundaryDist s x - u * dist x y) (-dist x y) t := by
        simpa using ((hasDerivAt_id t).mul_const (dist x y)).const_sub (boundaryDist s x)
      have hlog := (hlin.log (hg_pos t ht).ne').neg
      convert hlog using 1
      dsimp [g]
      ring
    have hF_eval : ∫ t in (0 : ℝ)..1, g t = -Real.log (1 - dist x y / boundaryDist s x) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_g]
      simp only [F, one_mul, zero_mul, sub_zero]
      have harg_eq : (boundaryDist s x - dist x y) / boundaryDist s x =
          1 - dist x y / boundaryDist s x := by
        have hδne : boundaryDist s x ≠ 0 := hδx.ne'
        field_simp
      rw [← harg_eq, Real.log_div hden_pos.ne' hδx.ne']
      ring
    exact hle_g.trans_eq hF_eval
  exact ⟨hy, hmem, hupper1, hupper2⟩

/-- **Euclidean ball segment upper bound (algebraic form)**: inside any ball
$B(x, \delta_s(x))$ of an open proper subset $s \subsetneq E$, $y \in s$ and
$k_s(x, y) \le \frac{\mathrm{dist}(x, y)}{\delta_s(x) - \mathrm{dist}(x, y)}$. -/
theorem quasihyperbolicDist_le_div_of_dist_lt_boundaryDist {s : Set E} (hs : IsOpen s)
    (hne : sᶜ.Nonempty) {x y : E} (hx : x ∈ s) (hdist : dist x y < boundaryDist s x) :
    quasihyperbolicDist s x y ≤ dist x y / (boundaryDist s x - dist x y) := by
  obtain ⟨_, hmem, hupper1, _⟩ := lineSegment_length_bounds hs hne hx hdist
  have hc1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ (1 - t) • x + t • y) (uIcc 0 1) :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const) |>.contDiffOn
  exact (quasihyperbolicDist_le_quasihyperbolicLength (by simp) (by simp)
    (TauCeti.IsPiecewiseC1On.of_contDiffOn hc1) hmem).trans hupper1

/-- **Euclidean ball segment upper bound (logarithmic form)**: inside any ball
$B(x, \delta_s(x))$ of an open proper subset $s \subsetneq E$,
$k_s(x, y) \le -\log\bigl(1 - \mathrm{dist}(x, y)/\delta_s(x)\bigr)$. -/
theorem quasihyperbolicDist_le_neg_log_of_dist_lt_boundaryDist {s : Set E} (hs : IsOpen s)
    (hne : sᶜ.Nonempty) {x y : E} (hx : x ∈ s) (hdist : dist x y < boundaryDist s x) :
    quasihyperbolicDist s x y ≤ -Real.log (1 - dist x y / boundaryDist s x) := by
  obtain ⟨_, hmem, _, hupper2⟩ := lineSegment_length_bounds hs hne hx hdist
  have hc1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ (1 - t) • x + t • y) (uIcc 0 1) :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const) |>.contDiffOn
  exact (quasihyperbolicDist_le_quasihyperbolicLength (by simp) (by simp)
    (TauCeti.IsPiecewiseC1On.of_contDiffOn hc1) hmem).trans hupper2

/-- Inside any ball $B(x, \delta_s(x))$ of an open proper subset $s \subsetneq E$, the extended
quasihyperbolic distance $k_s^{\infty}(x, y)$ is finite. -/
theorem quasihyperbolicEDist_lt_top_of_dist_lt_boundaryDist {s : Set E} (hs : IsOpen s)
    (hne : sᶜ.Nonempty) {x y : E} (hx : x ∈ s) (hdist : dist x y < boundaryDist s x) :
    quasihyperbolicEDist s x y < ⊤ := by
  obtain ⟨_, hmem, _, _⟩ := lineSegment_length_bounds hs hne hx hdist
  have hc1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ (1 - t) • x + t • y) (uIcc 0 1) :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const) |>.contDiffOn
  exact (quasihyperbolicEDist_le_quasihyperbolicLength
    (γ := fun t : ℝ ↦ (1 - t) • x + t • y) (by simp) (by simp)
    (TauCeti.IsPiecewiseC1On.of_contDiffOn hc1) hmem).trans_lt ENNReal.ofReal_lt_top

/-- On an open connected proper subset $s \subsetneq E$, the extended quasihyperbolic distance
$k_s^{\infty}(x, y)$ is finite for all $x, y \in s$. -/
theorem quasihyperbolicEDist_lt_top {s : Set E} (hs : IsOpen s) (hconn : IsConnected s)
    (hne : sᶜ.Nonempty) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    quasihyperbolicEDist s x y < ⊤ := by
  let U : Set E := {z ∈ s | quasihyperbolicEDist s x z < ⊤}
  let V : Set E := {z ∈ s | quasihyperbolicEDist s x z = ⊤}
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hz_mem, hz_fin⟩
    refine ⟨boundaryDist s z, boundaryDist_pos_of_isOpen hs hne hz_mem, fun w hw ↦ ?_⟩
    rw [mem_ball, dist_comm] at hw
    obtain ⟨hw_mem, _, _, _⟩ := lineSegment_length_bounds hs hne hz_mem hw
    refine ⟨hw_mem, ?_⟩
    have hzw := quasihyperbolicEDist_lt_top_of_dist_lt_boundaryDist hs hne hz_mem hw
    exact (quasihyperbolicEDist_triangle s x z w).trans_lt (ENNReal.add_lt_top.mpr ⟨hz_fin, hzw⟩)
  have hV_open : IsOpen V := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hz_mem, hz_top⟩
    refine ⟨boundaryDist s z, boundaryDist_pos_of_isOpen hs hne hz_mem, fun w hw ↦ ?_⟩
    rw [mem_ball, dist_comm] at hw
    obtain ⟨hw_mem, _, _, _⟩ := lineSegment_length_bounds hs hne hz_mem hw
    refine ⟨hw_mem, ?_⟩
    by_contra hw_ne
    have hw_fin : quasihyperbolicEDist s x w < ⊤ := lt_top_iff_ne_top.mpr hw_ne
    have hwz : quasihyperbolicEDist s w z < ⊤ := by
      rw [quasihyperbolicEDist_comm]
      exact quasihyperbolicEDist_lt_top_of_dist_lt_boundaryDist hs hne hz_mem hw
    have hxz : quasihyperbolicEDist s x z < ⊤ :=
      (quasihyperbolicEDist_triangle s x w z).trans_lt (ENNReal.add_lt_top.mpr ⟨hw_fin, hwz⟩)
    exact absurd hz_top hxz.ne
  have hsub : s ⊆ U ∪ V := fun z hz ↦ by
    rcases lt_or_eq_of_le (le_top : quasihyperbolicEDist s x z ≤ ⊤) with hlt | heq
    · exact Or.inl ⟨hz, hlt⟩
    · exact Or.inr ⟨hz, heq⟩
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro z ⟨_, hlt⟩ ⟨_, heq⟩
    exact hlt.ne heq
  have hneU : (s ∩ U).Nonempty :=
    ⟨x, hx, hx, by simp [quasihyperbolicEDist_self hx]⟩
  exact (hconn.isPreconnected.subset_left_of_subset_union hU_open hV_open hdisj hsub hneU hy).2

/-- Triangle inequality for the real-valued quasihyperbolic distance on an open connected proper
subset $s \subsetneq E$. -/
theorem quasihyperbolicDist_triangle {s : Set E} (hs : IsOpen s) (hconn : IsConnected s)
    (hne : sᶜ.Nonempty) {x y z : E} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    quasihyperbolicDist s x z ≤ quasihyperbolicDist s x y + quasihyperbolicDist s y z := by
  rw [quasihyperbolicDist_def, quasihyperbolicDist_def, quasihyperbolicDist_def,
    ← ENNReal.toReal_add (quasihyperbolicEDist_lt_top hs hconn hne hx hy).ne
      (quasihyperbolicEDist_lt_top hs hconn hne hy hz).ne]
  exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨quasihyperbolicEDist_lt_top hs hconn hne hx hy,
    quasihyperbolicEDist_lt_top hs hconn hne hy hz⟩).ne (quasihyperbolicEDist_triangle s x y z)

/-- **Gehring--Palka lower bound for `Metric.quasihyperbolicDist`** whenever the extended
quasihyperbolic distance is finite. -/
theorem distRatio_le_quasihyperbolicDist_of_ne_top {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty)
    {x y : E} (hfin : quasihyperbolicEDist s x y ≠ ⊤) :
    distRatio s x y ≤ quasihyperbolicDist s x y := by
  rw [quasihyperbolicDist_def]
  have hle : ENNReal.ofReal (distRatio s x y) ≤ quasihyperbolicEDist s x y := by
    rw [quasihyperbolicEDist_def]
    refine le_iInf fun γ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ le_iInf fun hγ ↦ le_iInf fun hmem ↦ ?_
    rw [← h0, ← h1]
    exact ENNReal.ofReal_le_ofReal
      (distRatio_le_quasihyperbolicLength_of_isPiecewiseC1On hs hne hγ
        (uIcc_of_le (zero_le_one' ℝ) ▸ hmem))
  exact ENNReal.ofReal_le_iff_le_toReal hfin |>.mp hle

/-- **Gehring--Palka lower bound for `Metric.quasihyperbolicDist`** on an open connected proper
subset $s \subsetneq E$: $j_s(x, y) \le k_s(x, y)$ for all $x, y \in s$. -/
theorem distRatio_le_quasihyperbolicDist {s : Set E} (hs : IsOpen s) (hconn : IsConnected s)
    (hne : sᶜ.Nonempty) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    distRatio s x y ≤ quasihyperbolicDist s x y :=
  distRatio_le_quasihyperbolicDist_of_ne_top hs hne
    (quasihyperbolicEDist_lt_top hs hconn hne hx hy).ne

/-- **Logarithmic boundary-distance oscillation bound for `Metric.quasihyperbolicDist`** whenever
the extended quasihyperbolic distance is finite. -/
theorem abs_log_boundaryDist_sub_le_quasihyperbolicDist_of_ne_top {s : Set E} (hs : IsOpen s)
    (hne : sᶜ.Nonempty) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (hfin : quasihyperbolicEDist s x y ≠ ⊤) :
    |Real.log (boundaryDist s x) - Real.log (boundaryDist s y)| ≤ quasihyperbolicDist s x y :=
  (abs_log_boundaryDist_sub_le_distRatio hs hne hx hy).trans
    (distRatio_le_quasihyperbolicDist_of_ne_top hs hne hfin)

/-- **Logarithmic boundary-distance oscillation bound for `Metric.quasihyperbolicDist`** on an
open connected proper subset $s \subsetneq E$:
$|\log \delta_s(x) - \log \delta_s(y)| \le k_s(x, y)$ for all $x, y \in s$. -/
theorem abs_log_boundaryDist_sub_le_quasihyperbolicDist {s : Set E} (hs : IsOpen s)
    (hconn : IsConnected s) (hne : sᶜ.Nonempty) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    |Real.log (boundaryDist s x) - Real.log (boundaryDist s y)| ≤ quasihyperbolicDist s x y :=
  abs_log_boundaryDist_sub_le_quasihyperbolicDist_of_ne_top hs hne hx hy
    (quasihyperbolicEDist_lt_top hs hconn hne hx hy).ne

end QuasihyperbolicDistance

/-! ### Metric space structure, finite-dimensional properness, and infinitesimal density -/

section QuasihyperbolicMetricSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Openness characterization of the quasihyperbolic distance on an open connected proper subset
$s \subsetneq E$: the open sets of the subspace topology on $s$ are precisely the sets open for
`Metric.quasihyperbolicDist s`. -/
theorem isOpen_iff_quasihyperbolicDist {s : Set E} (hs : IsOpen s) (hconn : IsConnected s)
    (hne : sᶜ.Nonempty) (u : Set s) :
    IsOpen u ↔ ∀ x ∈ u, ∃ ε > 0, ∀ y : s, quasihyperbolicDist s x.val y.val < ε → y ∈ u := by
  constructor
  · intro hu x hx
    obtain ⟨ε, hε, hball⟩ := (isOpen_iff_distRatio hs hne u).mp hu x hx
    exact ⟨ε, hε, fun y hy ↦
      hball y ((distRatio_le_quasihyperbolicDist hs hconn hne x.property y.property).trans_lt hy)⟩
  · intro hu
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := hu x hx
    have hδ : 0 < boundaryDist s x.val := boundaryDist_pos_of_isOpen hs hne x.property
    let r : ℝ := min (boundaryDist s x.val / 2) (boundaryDist s x.val / 2 * (ε / 2))
    have hr : 0 < r := lt_min (half_pos hδ) (mul_pos (half_pos hδ) (half_pos hε))
    refine ⟨r, hr, fun y hy ↦ hball y ?_⟩
    rw [mem_ball, Subtype.dist_eq, dist_comm] at hy
    have hy1 : dist x.val y.val < boundaryDist s x.val / 2 := hy.trans_le (min_le_left _ _)
    have hy2 : dist x.val y.val < boundaryDist s x.val / 2 * (ε / 2) :=
        hy.trans_le (min_le_right _ _)
    have hlt_bd : dist x.val y.val < boundaryDist s x.val := hy1.trans (half_lt_self hδ)
    have hden_gt : boundaryDist s x.val / 2 < boundaryDist s x.val - dist x.val y.val := by linarith
    have hdiv_lt : dist x.val y.val / (boundaryDist s x.val - dist x.val y.val) < ε / 2 := by
      have h1 : dist x.val y.val / (boundaryDist s x.val - dist x.val y.val) ≤
          dist x.val y.val / (boundaryDist s x.val / 2) :=
        div_le_div_of_nonneg_left dist_nonneg (half_pos hδ) hden_gt.le
      have h2 : dist x.val y.val / (boundaryDist s x.val / 2) < ε / 2 :=
        (div_lt_iff₀ (half_pos hδ)).mpr (mul_comm (boundaryDist s x.val / 2) (ε / 2) ▸ hy2)
      exact h1.trans_lt h2
    exact (quasihyperbolicDist_le_div_of_dist_lt_boundaryDist hs hne x.property hlt_bd).trans_lt
      (hdiv_lt.trans (half_lt_self hε))

/-- The **quasihyperbolic metric space** structure on an open connected proper subset
$s \subsetneq E$ of a real normed space $E$, constructed via `MetricSpace.ofDistTopology` so that
its underlying topology coincides definitionally with the subspace topology on $s$. -/
@[instance_reducible]
noncomputable def quasihyperbolicMetricSpace {s : Set E} (hs : IsOpen s) (hconn : IsConnected s)
    (hne : sᶜ.Nonempty) : MetricSpace s :=
  MetricSpace.ofDistTopology
    (fun x y ↦ quasihyperbolicDist s x.val y.val)
    (fun x ↦ quasihyperbolicDist_self s x.val)
    (fun x y ↦ quasihyperbolicDist_comm s x.val y.val)
    (fun x y z ↦ quasihyperbolicDist_triangle hs hconn hne x.property y.property z.property)
    (isOpen_iff_quasihyperbolicDist hs hconn hne)
    (fun x y h ↦ by
      have hj0 : distRatio s x.val y.val = 0 := le_antisymm
        ((distRatio_le_quasihyperbolicDist hs hconn hne x.property y.property).trans_eq h)
        (distRatio_nonneg hs hne x.property y.property)
      exact Subtype.ext ((distRatio_eq_zero_iff hs hne x.property y.property).mp hj0))

/-- Evaluation of the distance in `Metric.quasihyperbolicMetricSpace` as
`Metric.quasihyperbolicDist`. -/
@[simp, grind =]
theorem quasihyperbolicMetricSpace_dist {s : Set E} (hs : IsOpen s) (hconn : IsConnected s)
    (hne : sᶜ.Nonempty) (x y : s) :
    @Dist.dist s (quasihyperbolicMetricSpace hs hconn hne).toDist x y =
      quasihyperbolicDist s x.val y.val := rfl

/-- **Properness of the quasihyperbolic metric space**: when $E$ is finite-dimensional, every
open connected proper subset $s \subsetneq E$ equipped with `Metric.quasihyperbolicMetricSpace` is
a proper metric space (all closed quasihyperbolic balls are compact). -/
theorem properSpace_quasihyperbolicMetricSpace [FiniteDimensional ℝ E] {s : Set E} (hs : IsOpen s)
    (hconn : IsConnected s) (hne : sᶜ.Nonempty) :
    @ProperSpace s (quasihyperbolicMetricSpace hs hconn hne).toPseudoMetricSpace := by
  let inst := quasihyperbolicMetricSpace hs hconn hne
  refine @ProperSpace.of_isCompact_closedBall_of_le s inst.toPseudoMetricSpace 0 fun x₀ r hr ↦ ?_
  let B : Set s := @Metric.closedBall s inst.toPseudoMetricSpace x₀ r
  change IsCompact B
  have hB_closed_s : IsClosed B := @Metric.isClosed_closedBall s inst.toPseudoMetricSpace x₀ r
  obtain ⟨F, hF_closed, hF_eq⟩ := isClosed_induced_iff.mp hB_closed_s
  let ε₀ : ℝ := boundaryDist s x₀.val * Real.exp (-r)
  have hδ₀ : 0 < boundaryDist s x₀.val := boundaryDist_pos_of_isOpen hs hne x₀.property
  have hε₀ : 0 < ε₀ := mul_pos hδ₀ (Real.exp_pos _)
  let L : Set E := {z : E | ε₀ ≤ boundaryDist s z}
  have hL_closed : IsClosed L := isClosed_le continuous_const (continuous_boundaryDist s)
  have hL_sub : L ⊆ s := fun z hz ↦
    (boundaryDist_pos_iff_of_isOpen hs hne).mp (hε₀.trans_le hz)
  let R : ℝ := (Real.exp r - 1) * boundaryDist s x₀.val
  have hK_sub_L : Subtype.val '' B ⊆ L := by
    rintro z ⟨y, hy, rfl⟩
    have hdist_le : quasihyperbolicDist s x₀.val y.val ≤ r := by
      have hy' : @Dist.dist s inst.toDist y x₀ ≤ r :=
        (@mem_closedBall s inst.toPseudoMetricSpace x₀ y r).mp hy
      rw [quasihyperbolicMetricSpace_dist, quasihyperbolicDist_comm] at hy'
      exact hy'
    have hlog : Real.log (boundaryDist s x₀.val) - Real.log (boundaryDist s y.val) ≤ r :=
      (le_abs_self _).trans
        ((abs_log_boundaryDist_sub_le_quasihyperbolicDist hs hconn hne x₀.property
            y.property).trans hdist_le)
    have hδy : 0 < boundaryDist s y.val := boundaryDist_pos_of_isOpen hs hne y.property
    have hlog_ge : Real.log ε₀ ≤ Real.log (boundaryDist s y.val) := by
      dsimp [ε₀]
      rw [Real.log_mul hδ₀.ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith
    exact (Real.log_le_log_iff hε₀ hδy).mp hlog_ge
  have hK_sub_ball : Subtype.val '' B ⊆ Metric.closedBall x₀.val R := by
    rintro z ⟨y, hy, rfl⟩
    have hdist_le : quasihyperbolicDist s x₀.val y.val ≤ r := by
      have hy' : @Dist.dist s inst.toDist y x₀ ≤ r :=
        (@mem_closedBall s inst.toPseudoMetricSpace x₀ y r).mp hy
      rw [quasihyperbolicMetricSpace_dist, quasihyperbolicDist_comm] at hy'
      exact hy'
    have hj_le : distRatio s x₀.val y.val ≤ r :=
      (distRatio_le_quasihyperbolicDist hs hconn hne x₀.property y.property).trans hdist_le
    have hδy : 0 < boundaryDist s y.val := boundaryDist_pos_of_isOpen hs hne y.property
    have hmin_pos : 0 < min (boundaryDist s x₀.val) (boundaryDist s y.val) := lt_min hδ₀ hδy
    have harg_pos : 0 < 1 +
        dist x₀.val y.val / min (boundaryDist s x₀.val) (boundaryDist s y.val) :=
      add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg hmin_pos.le)
    have hexp :
        1 + dist x₀.val y.val / min (boundaryDist s x₀.val) (boundaryDist s y.val) ≤
            Real.exp r := by
      rw [distRatio_eq_log] at hj_le
      exact (Real.log_le_iff_le_exp harg_pos).mp hj_le
    have hmul : dist x₀.val y.val ≤
        (Real.exp r - 1) * min (boundaryDist s x₀.val) (boundaryDist s y.val) :=
      (div_le_iff₀ hmin_pos).mp (by linarith)
    have hle_R : dist x₀.val y.val ≤ R :=
      hmul.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr (Real.one_le_exp hr)))
    simpa only [mem_closedBall, dist_comm] using hle_R
  have hK_eq : Subtype.val '' B = L ∩ F := by
    refine Subset.antisymm (subset_inter hK_sub_L ?_) ?_
    · rintro z ⟨y, hy, rfl⟩
      rw [← hF_eq] at hy
      exact hy
    · rintro z ⟨hzL, hzF⟩
      refine ⟨⟨z, hL_sub hzL⟩, ?_, rfl⟩
      rw [← hF_eq]
      exact hzF
  have hK_compact : IsCompact (Subtype.val '' B) := by
    rw [hK_eq]
    refine (isCompact_closedBall x₀.val R).of_isClosed_subset (hL_closed.inter hF_closed) ?_
    rw [← hK_eq]
    exact hK_sub_ball
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hK_compact

/-- **Infinitesimal quasihyperbolic density limit**: at every point $x$ of an open connected
proper subset $s \subsetneq E$, the difference quotient $k_s(x, y) / \mathrm{dist}(x, y)$
converges to $\delta_s(x)^{-1}$ as $y \to x$ with $y \neq x$. -/
theorem tendsto_quasihyperbolicDist_div_dist {s : Set E} (hs : IsOpen s) (hconn : IsConnected s)
    (hne : sᶜ.Nonempty) {x : E} (hx : x ∈ s) :
    Tendsto (fun y : E ↦ quasihyperbolicDist s x y / dist x y) (𝓝[≠] x)
      (𝓝 (quasihyperbolicDensity s x)) := by
  have hδx : 0 < boundaryDist s x := boundaryDist_pos_of_isOpen hs hne hx
  let w : E → ℝ := fun y ↦ min (boundaryDist s x) (boundaryDist s y)
  let u : E → ℝ := fun y ↦ dist x y / w y
  have hw_lim : Tendsto w (𝓝[≠] x) (𝓝 (boundaryDist s x)) := by
    have hcont : Continuous w := continuous_const.min (continuous_boundaryDist s)
    simpa [w] using (hcont.tendsto x).mono_left nhdsWithin_le_nhds
  have hdist_lim : Tendsto (fun y : E ↦ dist x y) (𝓝[≠] x) (𝓝 0) := by
    simpa using ((continuous_const (y := x)).dist continuous_id).tendsto x |>.mono_left
      nhdsWithin_le_nhds
  have hu_lim : Tendsto (fun y ↦ 1 + u y) (𝓝[≠] x) (𝓝 1) := by
    have hdiv := hdist_lim.div hw_lim hδx.ne'
    simpa only [u, Pi.div_apply, zero_div, add_zero] using tendsto_const_nhds.add hdiv
  have hball_ev : ∀ᶠ y in 𝓝[≠] x, y ∈ ball x (boundaryDist s x) :=
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hδx))
  have hne_ev : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
  have hlog_slope : Tendsto (slope Real.log 1) (𝓝[≠] 1) (𝓝 1) := by
    simpa only [inv_one] using (Real.hasDerivAt_log one_ne_zero).tendsto_slope
  have hcomp_lim : Tendsto (fun y ↦ Real.log (1 + u y) / u y) (𝓝[≠] x) (𝓝 1) := by
    have ht_within : Tendsto (fun y ↦ 1 + u y) (𝓝[≠] x) (𝓝[≠] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hu_lim, ?_⟩
      filter_upwards [hball_ev, hne_ev] with y hy_ball hy_ne
      have hy_mem : y ∈ s :=
        (lineSegment_length_bounds hs hne hx (by simpa [dist_comm] using hy_ball)).1
      have hw_pos : 0 < w y := lt_min hδx (boundaryDist_pos_of_isOpen hs hne hy_mem)
      have hdist_pos : 0 < dist x y := dist_pos.mpr hy_ne.symm
      exact ne_of_gt (lt_add_of_pos_right 1 (div_pos hdist_pos hw_pos))
    simpa only [Function.comp_def, slope_def_field, Real.log_one, sub_zero,
      add_sub_cancel_left] using hlog_slope.comp ht_within
  have hlower_lim : Tendsto (fun y ↦ distRatio s x y / dist x y) (𝓝[≠] x)
      (𝓝 (quasihyperbolicDensity s x)) := by
    have hmul := hcomp_lim.mul (hw_lim.inv₀ hδx.ne')
    rw [one_mul, ← quasihyperbolicDensity_def] at hmul
    refine hmul.congr' ?_
    filter_upwards [hball_ev, hne_ev] with y hy_ball hy_ne
    have hy_mem : y ∈ s :=
      (lineSegment_length_bounds hs hne hx (by simpa [dist_comm] using hy_ball)).1
    have hw_pos : 0 < w y := lt_min hδx (boundaryDist_pos_of_isOpen hs hne hy_mem)
    rw [distRatio_eq_log]
    dsimp only [u, w]
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_assoc, mul_inv_cancel₀ hw_pos.ne', mul_one]
  have hupper_lim : Tendsto (fun y ↦ (boundaryDist s x - dist x y)⁻¹) (𝓝[≠] x)
      (𝓝 (quasihyperbolicDensity s x)) := by
    have hsub : Tendsto (fun y ↦ boundaryDist s x - dist x y) (𝓝[≠] x)
        (𝓝 (boundaryDist s x - 0)) := tendsto_const_nhds.sub hdist_lim
    rw [sub_zero] at hsub
    simpa only [quasihyperbolicDensity_def] using hsub.inv₀ hδx.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · filter_upwards [hball_ev, hne_ev] with y hy_ball hy_ne
    have hy_mem : y ∈ s :=
      (lineSegment_length_bounds hs hne hx (by simpa [dist_comm] using hy_ball)).1
    exact div_le_div_of_nonneg_right
      (distRatio_le_quasihyperbolicDist hs hconn hne hx hy_mem) dist_nonneg
  · filter_upwards [hball_ev, hne_ev] with y hy_ball hy_ne
    have hdist_lt : dist x y < boundaryDist s x := by simpa [dist_comm] using hy_ball
    have hdist_pos : 0 < dist x y := dist_pos.mpr hy_ne.symm
    have h1 := div_le_div_of_nonneg_right
      (quasihyperbolicDist_le_div_of_dist_lt_boundaryDist hs hne hx hdist_lt) hdist_pos.le
    refine h1.trans_eq ?_
    rw [div_div, mul_comm _ (dist x y), ← div_div, div_self hdist_pos.ne', one_div]

end QuasihyperbolicMetricSpace

/-! ### Similarity and $C^1$ conformal invariance -/

section QuasihyperbolicInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma quasihyperbolicEDist_add_left_le (v : E) (s : Set E) (x y : E) :
    quasihyperbolicEDist ((v + ·) '' s) (v + x) (v + y) ≤ quasihyperbolicEDist s x y := by
  rw [quasihyperbolicEDist_def]
  refine le_iInf fun γ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ le_iInf fun hγ ↦ le_iInf fun hmem ↦ ?_
  have hγ' : TauCeti.IsPiecewiseC1On (fun t ↦ v + γ t) 0 1 :=
    (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const).add hγ
  have hmem' : ∀ t ∈ Icc (0 : ℝ) 1, v + γ t ∈ (v + ·) '' s := fun t ht ↦
    ⟨γ t, hmem t ht, rfl⟩
  rw [← quasihyperbolicLength_add_left v s γ 0 1]
  exact quasihyperbolicEDist_le_quasihyperbolicLength
    (by simp [h0]) (by simp [h1]) hγ' hmem'

/-- Extended quasihyperbolic distance is invariant under left translation. -/
theorem quasihyperbolicEDist_add_left (v : E) (s : Set E) (x y : E) :
    quasihyperbolicEDist ((v + ·) '' s) (v + x) (v + y) = quasihyperbolicEDist s x y := by
  refine le_antisymm (quasihyperbolicEDist_add_left_le v s x y) ?_
  have h := quasihyperbolicEDist_add_left_le (-v) ((v + ·) '' s) (v + x) (v + y)
  have himg : (-v + ·) '' ((v + ·) '' s) = s := by ext z; simp
  rwa [himg, neg_add_cancel_left, neg_add_cancel_left] at h

/-- Quasihyperbolic distance is invariant under left translation. -/
theorem quasihyperbolicDist_add_left (v : E) (s : Set E) (x y : E) :
    quasihyperbolicDist ((v + ·) '' s) (v + x) (v + y) = quasihyperbolicDist s x y := by
  simp only [quasihyperbolicDist_def, quasihyperbolicEDist_add_left]

private lemma quasihyperbolicEDist_smul₀_le {c : ℝ} (hc : c ≠ 0) (s : Set E) (x y : E) :
    quasihyperbolicEDist (c • s) (c • x) (c • y) ≤ quasihyperbolicEDist s x y := by
  rw [quasihyperbolicEDist_def]
  refine le_iInf fun γ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ le_iInf fun hγ ↦ le_iInf fun hmem ↦ ?_
  rw [← quasihyperbolicLength_smul₀ hc s γ 0 1]
  exact quasihyperbolicEDist_le_quasihyperbolicLength (by simp [h0]) (by simp [h1])
    (hγ.const_smul c) fun t ht ↦ smul_mem_smul_set (hmem t ht)

/-- Extended quasihyperbolic distance is invariant under dilation by any nonzero real scalar
$c \neq 0$. -/
theorem quasihyperbolicEDist_smul₀ {c : ℝ} (hc : c ≠ 0) (s : Set E) (x y : E) :
    quasihyperbolicEDist (c • s) (c • x) (c • y) = quasihyperbolicEDist s x y := by
  refine le_antisymm (quasihyperbolicEDist_smul₀_le hc s x y) ?_
  have h := quasihyperbolicEDist_smul₀_le (inv_ne_zero hc) (c • s) (c • x) (c • y)
  simpa [smul_smul, inv_mul_cancel₀ hc, inv_smul_smul₀ hc] using h

/-- Quasihyperbolic distance is invariant under dilation by any nonzero real scalar $c \neq 0$. -/
theorem quasihyperbolicDist_smul₀ {c : ℝ} (hc : c ≠ 0) (s : Set E) (x y : E) :
    quasihyperbolicDist (c • s) (c • x) (c • y) = quasihyperbolicDist s x y := by
  simp only [quasihyperbolicDist_def, quasihyperbolicEDist_smul₀ hc]

private lemma quasihyperbolicEDist_linearIsometry_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E ≃ₗᵢ[ℝ] F) (s : Set E) (x y : E) :
    quasihyperbolicEDist (L '' s) (L x) (L y) ≤ quasihyperbolicEDist s x y := by
  rw [quasihyperbolicEDist_def]
  refine le_iInf fun γ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ le_iInf fun hγ ↦ le_iInf fun hmem ↦ ?_
  have hγ' : TauCeti.IsPiecewiseC1On (L ∘ γ) 0 1 :=
    (L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffOn
        (s := s)).comp_isPiecewiseC1On
      hγ (uIcc_of_le (zero_le_one' ℝ) ▸ hmem)
  rw [← quasihyperbolicLength_linearIsometry L s γ 0 1]
  exact quasihyperbolicEDist_le_quasihyperbolicLength (by simp [h0]) (by simp [h1])
    hγ' fun t ht ↦ mem_image_of_mem L (hmem t ht)

/-- Extended quasihyperbolic distance is invariant under any linear isometric equivalence
$L : E \simeqₗᵢ[\mathbb{R}] F$. -/
theorem quasihyperbolicEDist_linearIsometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (s : Set E) (x y : E) :
    quasihyperbolicEDist (L '' s) (L x) (L y) = quasihyperbolicEDist s x y := by
  refine le_antisymm (quasihyperbolicEDist_linearIsometry_le L s x y) ?_
  have h := quasihyperbolicEDist_linearIsometry_le L.symm (L '' s) (L x) (L y)
  simpa [image_image] using h

/-- Quasihyperbolic distance is invariant under any linear isometric equivalence
$L : E \simeqₗᵢ[\mathbb{R}] F$. -/
theorem quasihyperbolicDist_linearIsometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (s : Set E) (x y : E) :
    quasihyperbolicDist (L '' s) (L x) (L y) = quasihyperbolicDist s x y := by
  simp only [quasihyperbolicDist_def, quasihyperbolicEDist_linearIsometry L]

/-- Extended quasihyperbolic distance is invariant under similarities $z \mapsto b + c \cdot Q z$
with $c > 0$ and $Q : E \simeqₗᵢ[\mathbb{R}] E$. -/
theorem quasihyperbolicEDist_similarity (b : E) {c : ℝ} (hc : 0 < c) (Q : E ≃ₗᵢ[ℝ] E)
    (s : Set E) (x y : E) :
    quasihyperbolicEDist ((fun z ↦ b + c • Q z) '' s) (b + c • Q x) (b + c • Q y) =
      quasihyperbolicEDist s x y := by
  have himg : (fun z ↦ b + c • Q z) '' s = (b + ·) '' (c • (Q '' s)) := by
    ext z
    simp [Set.mem_smul_set, eq_neg_add_iff_add_eq]
  rw [himg, quasihyperbolicEDist_add_left, quasihyperbolicEDist_smul₀ hc.ne',
    quasihyperbolicEDist_linearIsometry]

/-- Quasihyperbolic distance is invariant under similarities $z \mapsto b + c \cdot Q z$ with
$c > 0$ and $Q : E \simeqₗᵢ[\mathbb{R}] E$. -/
theorem quasihyperbolicDist_similarity (b : E) {c : ℝ} (hc : 0 < c) (Q : E ≃ₗᵢ[ℝ] E)
    (s : Set E) (x y : E) :
    quasihyperbolicDist ((fun z ↦ b + c • Q z) '' s) (b + c • Q x) (b + c • Q y) =
      quasihyperbolicDist s x y := by
  simp only [quasihyperbolicDist_def, quasihyperbolicEDist_similarity b hc Q]

/-- **Conformal invariance of extended quasihyperbolic distance**: if $f : E \to F$ and
$g : F \to E$ are mutually inverse $C^1$ maps between open sets $s \subseteq E$ and
$t \subseteq F$ satisfying $\|Df(x)v\| = \lambda(x)\|v\|$ and $\delta_t(f(x)) =
\lambda(x)\,\delta_s(x)$ with $\lambda(x) > 0$ on $s$, then
$k_t^{\infty}(f(x), f(y)) = k_s^{\infty}(x, y)$ for all $x, y \in s$. -/
theorem quasihyperbolicEDist_eq_of_c1_diffeo {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set E} {t : Set F} (hs : IsOpen s) (ht : IsOpen t)
    {f : E → F} {g : F → E} {lam : E → ℝ} (hf : ContDiffOn ℝ 1 f s) (hg : ContDiffOn ℝ 1 g t)
    (hf_maps : MapsTo f s t) (hg_maps : MapsTo g t s) (hgf : LeftInvOn g f s)
    (hfg : RightInvOn g f t) (hlam : ∀ x ∈ s, 0 < lam x)
    (hdf : ∀ x ∈ s, ∀ v : E, ‖fderiv ℝ f x v‖ = lam x * ‖v‖)
    (hbd : ∀ x ∈ s, boundaryDist t (f x) = lam x * boundaryDist s x)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    quasihyperbolicEDist t (f x) (f y) = quasihyperbolicEDist s x y := by
  have hle1 : quasihyperbolicEDist t (f x) (f y) ≤ quasihyperbolicEDist s x y := by
    rw [quasihyperbolicEDist_def]
    refine le_iInf fun γ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ le_iInf fun hγ ↦ le_iInf fun hmem ↦ ?_
    have hlen := quasihyperbolicLength_eq_of_c1_density hs hf hlam hdf hbd hγ
      (uIcc_of_le (zero_le_one' ℝ) ▸ hmem)
    have hγ' : TauCeti.IsPiecewiseC1On (f ∘ γ) 0 1 :=
      hf.comp_isPiecewiseC1On hγ (uIcc_of_le (zero_le_one' ℝ) ▸ hmem)
    rw [← hlen]
    exact quasihyperbolicEDist_le_quasihyperbolicLength (by simp [h0]) (by simp [h1])
      hγ' fun u hu ↦ hf_maps (hmem u hu)
  have hlam_g : ∀ z ∈ t, 0 < (lam (g z))⁻¹ := fun z hz ↦ inv_pos.mpr (hlam (g z) (hg_maps hz))
  have hbd_g : ∀ z ∈ t, boundaryDist s (g z) = (lam (g z))⁻¹ * boundaryDist t z := by
    intro z hz
    have hgz : g z ∈ s := hg_maps hz
    have hpos : 0 < lam (g z) := hlam (g z) hgz
    have hfz : f (g z) = z := hfg hz
    rw [← hfz, hbd (g z) hgz, hfz, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hdf_g : ∀ z ∈ t, ∀ w : F, ‖fderiv ℝ g z w‖ = (lam (g z))⁻¹ * ‖w‖ := by
    intro z hz w
    have hgz : g z ∈ s := hg_maps hz
    have hpos : 0 < lam (g z) := hlam (g z) hgz
    have hfu : DifferentiableAt ℝ f (g z) :=
      (hf.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hgz)
    have hgz_diff : DifferentiableAt ℝ g z :=
      (hg.differentiableOn one_ne_zero).differentiableAt (ht.mem_nhds hz)
    have hev : f ∘ g =ᶠ[𝓝 z] id := Filter.eventuallyEq_of_mem (ht.mem_nhds hz) hfg
    have hcomp : HasFDerivAt (f ∘ g) ((fderiv ℝ f (g z)).comp (fderiv ℝ g z)) z :=
      hfu.hasFDerivAt.comp z hgz_diff.hasFDerivAt
    have hid : HasFDerivAt (f ∘ g) (ContinuousLinearMap.id ℝ F) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq hev
    have heq_w : fderiv ℝ f (g z) (fderiv ℝ g z w) = w := by
      have := DFunLike.congr_fun (hcomp.unique hid) w
      simpa using this
    have hnorm : ‖w‖ = lam (g z) * ‖fderiv ℝ g z w‖ := by
      nth_rw 1 [← heq_w]
      rw [hdf (g z) hgz]
    rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hle2 : quasihyperbolicEDist s x y ≤ quasihyperbolicEDist t (f x) (f y) := by
    rw [quasihyperbolicEDist_def]
    refine le_iInf fun η ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ le_iInf fun hη ↦ le_iInf fun hmem ↦ ?_
    have hlen := quasihyperbolicLength_eq_of_c1_density ht hg hlam_g hdf_g hbd_g hη
      (uIcc_of_le (zero_le_one' ℝ) ▸ hmem)
    have hη' : TauCeti.IsPiecewiseC1On (g ∘ η) 0 1 :=
      hg.comp_isPiecewiseC1On hη (uIcc_of_le (zero_le_one' ℝ) ▸ hmem)
    rw [← hlen]
    exact quasihyperbolicEDist_le_quasihyperbolicLength
      (by simp [h0, hgf hx]) (by simp [h1, hgf hy]) hη' fun u hu ↦ hg_maps (hmem u hu)
  exact le_antisymm hle1 hle2

/-- **Conformal invariance of quasihyperbolic distance**: under a $C^1$ conformal diffeomorphism
$f : s \to t$ between open subsets of real normed spaces, $k_t(f(x), f(y)) = k_s(x, y)$ for all
$x, y \in s$. -/
theorem quasihyperbolicDist_eq_of_c1_diffeo {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set E} {t : Set F} (hs : IsOpen s) (ht : IsOpen t)
    {f : E → F} {g : F → E} {lam : E → ℝ} (hf : ContDiffOn ℝ 1 f s) (hg : ContDiffOn ℝ 1 g t)
    (hf_maps : MapsTo f s t) (hg_maps : MapsTo g t s) (hgf : LeftInvOn g f s)
    (hfg : RightInvOn g f t) (hlam : ∀ x ∈ s, 0 < lam x)
    (hdf : ∀ x ∈ s, ∀ v : E, ‖fderiv ℝ f x v‖ = lam x * ‖v‖)
    (hbd : ∀ x ∈ s, boundaryDist t (f x) = lam x * boundaryDist s x)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    quasihyperbolicDist t (f x) (f y) = quasihyperbolicDist s x y := by
  simp only [quasihyperbolicDist_def,
    quasihyperbolicEDist_eq_of_c1_diffeo hs ht hf hg hf_maps hg_maps hgf hfg hlam hdf hbd hx hy]

end QuasihyperbolicInvariance

/-! ### Inradius and concrete witnesses -/

section Inradius

variable {X : Type*} [PseudoMetricSpace X]

/-- The **inradius** $r(s) = \sup_{x \in s} \delta_s(x) \in [0, \infty]$ of a subset
$s \subseteq X$ in a pseudometric space $X$. -/
noncomputable def inradius (s : Set X) : ℝ≥0∞ :=
  ⨆ x ∈ s, ENNReal.ofReal (boundaryDist s x)

/-- Definitional unfolding of `Metric.inradius`. -/
lemma inradius_def (s : Set X) :
    inradius s = ⨆ x ∈ s, ENNReal.ofReal (boundaryDist s x) := rfl

/-- The inradius of the empty set is $0$. -/
@[simp, grind =]
lemma inradius_empty : inradius (∅ : Set X) = 0 := by
  simp [inradius_def]

/-- The inradius of the whole space `Set.univ` is $0$ (by totalization of `Metric.boundaryDist`). -/
@[simp, grind =]
lemma inradius_univ : inradius (Set.univ : Set X) = 0 := by
  simp [inradius_def]

/-- For every $x \in s$, $\delta_s(x) \le r(s)$. -/
lemma boundaryDist_le_inradius {s : Set X} {x : X} (hx : x ∈ s) :
    ENNReal.ofReal (boundaryDist s x) ≤ inradius s := by
  rw [inradius_def]
  exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)

/-- Any bounded subset $s \subsetneq X$ with nonempty complement has finite inradius. -/
theorem inradius_lt_top_of_isBounded {s : Set X} (hne : sᶜ.Nonempty) (hb : Bornology.IsBounded s) :
    inradius s < ⊤ := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr⟩ := hb.subset_closedBall z
  have hle : inradius s ≤ ENNReal.ofReal r := by
    rw [inradius_def]
    refine iSup_le fun x ↦ iSup_le fun hx ↦ ENNReal.ofReal_le_ofReal ?_
    exact (boundaryDist_le_dist_of_notMem hz).trans (mem_closedBall.mp (hr hx))
  exact hle.trans_lt ENNReal.ofReal_lt_top

end Inradius

section InradiusInvariance

/-- Inradius is invariant under left translation in a seminormed additive group. -/
theorem inradius_add_left {E : Type*} [SeminormedAddCommGroup E] (v : E) (s : Set E) :
    inradius ((v + ·) '' s) = inradius s := by
  simp only [inradius_def, iSup_image, boundaryDist_add_left]

/-- Inradius scales by $|c|$ under dilation by a nonzero real scalar $c \neq 0$. -/
theorem inradius_smul₀ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : c ≠ 0) (s : Set E) :
    inradius (c • s) = ENNReal.ofReal |c| * inradius s := by
  have hbd : ∀ x : E, boundaryDist ((c • ·) '' s) (c • x) = |c| * boundaryDist s x := fun x ↦ by
    rw [image_smul, boundaryDist_smul₀ hc]
  rw [inradius_def, inradius_def, ← image_smul, iSup_image]
  simp only [hbd, ENNReal.ofReal_mul (abs_nonneg c), ENNReal.mul_iSup]

/-- Inradius is invariant under any linear isometric equivalence $L : E \simeqₗᵢ[\mathbb{R}] F$. -/
theorem inradius_linearIsometry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃ₗᵢ[ℝ] F) (s : Set E) :
    inradius (L '' s) = inradius s := by
  simp only [inradius_def, iSup_image, boundaryDist_linearIsometry]

end InradiusInvariance

section ConcreteWitnesses

/-- The inradius of any open ball $B(c, r)$ ($r > 0$) in a nontrivial real normed space is $r$. -/
theorem inradius_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (c : E) {r : ℝ} (hr : 0 < r) :
    inradius (ball c r) = ENNReal.ofReal r := by
  refine le_antisymm ?_ ?_
  · rw [inradius_def]
    refine iSup_le fun x ↦ iSup_le fun hx ↦ ENNReal.ofReal_le_ofReal ?_
    rw [boundaryDist_ball c hx]
    linarith [dist_nonneg (x := x) (y := c)]
  · have hc : c ∈ ball c r := mem_ball_self hr
    have hle := boundaryDist_le_inradius hc
    simpa [boundaryDist_ball c hc] using hle

/-- Concrete inradius witness on $\mathbb{R}$: the open unit interval $(-1, 1) = B(0, 1)$ has
inradius $1$. -/
theorem inradius_unitBall_real : inradius (ball (0 : ℝ) 1) = 1 := by
  simp [inradius_ball (0 : ℝ) zero_lt_one]

/-- Exact evaluation of `Metric.quasihyperbolicDist` along a radial ray in $E \setminus \{0\}$:
for $\|u\| = 1$ and $0 < a \le b$, $k_{E \setminus \{0\}}(a u, b u) = \log(b / a)$. -/
theorem quasihyperbolicDist_compl_zero_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    quasihyperbolicDist ({0}ᶜ : Set E) (a • u) (b • u) = Real.log (b / a) := by
  have hle : Real.log (b / a) ≤ quasihyperbolicDist ({0}ᶜ : Set E) (a • u) (b • u) := by
    rw [← distRatio_ray_compl_zero hu ha hab]
    have hne : ({0}ᶜ : Set E)ᶜ.Nonempty := ⟨0, by simp⟩
    have hgamma_ne : quasihyperbolicEDist ({0}ᶜ : Set E) (a • u) (b • u) ≠ ⊤ := by
      let γ : ℝ → E := fun t ↦ ((1 - t) * a + t * b) • u
      have hc1 : ContDiffOn ℝ 1 γ (uIcc 0 1) :=
        (((contDiff_const.sub contDiff_id).mul contDiff_const).add
          (contDiff_id.mul contDiff_const)).smul contDiff_const |>.contDiffOn
      have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ({0}ᶜ : Set E) := fun t ht ↦ by
        have hpos : 0 < (1 - t) * a + t * b := by nlinarith [ht.1, ht.2]
        simp only [γ, mem_compl_iff, mem_singleton_iff, smul_eq_zero]
        rintro (h0 | hu0)
        · linarith
        · simp [hu0] at hu
      exact ((quasihyperbolicEDist_le_quasihyperbolicLength
        (γ := γ) (by simp [γ]) (by simp [γ])
        (TauCeti.IsPiecewiseC1On.of_contDiffOn hc1) hmem).trans_lt ENNReal.ofReal_lt_top).ne
    exact distRatio_le_quasihyperbolicDist_of_ne_top isClosed_singleton.isOpen_compl hne hgamma_ne
  refine le_antisymm ?_ hle
  let γ : ℝ → E := fun t ↦ ((1 - t) * a + t * b) • u
  have hc1 : ContDiffOn ℝ 1 γ (uIcc 0 1) :=
    (((contDiff_const.sub contDiff_id).mul contDiff_const).add
      (contDiff_id.mul contDiff_const)).smul contDiff_const |>.contDiffOn
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ({0}ᶜ : Set E) := fun t ht ↦ by
    have hpos : 0 < (1 - t) * a + t * b := by nlinarith [ht.1, ht.2]
    simp only [γ, mem_compl_iff, mem_singleton_iff, smul_eq_zero]
    rintro (h0 | hu0)
    · linarith
    · simp [hu0] at hu
  have hlen : quasihyperbolicLength ({0}ᶜ : Set E) γ 0 1 = Real.log (b / a) := by
    have heq : γ = fun t : ℝ ↦ (fun τ : ℝ ↦ τ • u) ((b - a) * t + a) := by
      ext t; dsimp [γ]; congr 1; ring
    rw [heq, quasihyperbolicLength_comp_mul_add ({0}ᶜ : Set E) (fun τ : ℝ ↦ τ • u) (b - a) a 0 1,
      mul_zero, zero_add, mul_one, sub_add_cancel, quasihyperbolicLength_ray_compl_zero hu ha hab]
  exact (quasihyperbolicDist_le_quasihyperbolicLength (γ := γ) (by simp [γ]) (by simp [γ])
    (TauCeti.IsPiecewiseC1On.of_contDiffOn hc1) hmem).trans_eq hlen

/-- Concrete witness on $\mathbb{R} \setminus \{0\}$: $k_{\mathbb{R} \setminus \{0\}}(1, 2) =
\log 2$. -/
theorem quasihyperbolicDist_compl_zero_real :
    quasihyperbolicDist ({0}ᶜ : Set ℝ) 1 2 = Real.log 2 := by
  simpa using quasihyperbolicDist_compl_zero_ray (E := ℝ) norm_one zero_lt_one one_le_two

/-- Complementary witness on the disconnected punctured line $\mathbb{R} \setminus \{0\}$:
$-1$ and $1$ lie in distinct connected components, so
$k_{\mathbb{R} \setminus \{0\}}^{\infty}(-1, 1) = \infty$. -/
theorem quasihyperbolicEDist_compl_zero_neg_one_one_eq_top :
    quasihyperbolicEDist ({0}ᶜ : Set ℝ) (-1) 1 = ⊤ := by
  rw [quasihyperbolicEDist_def]
  simp only [iInf_eq_top]
  intro γ h0 h1 hγ hmem
  have h0_mem : (0 : ℝ) ∈ γ '' Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one (uIcc_of_le (zero_le_one' ℝ) ▸ hγ.continuousOn) ?_
    rw [h0, h1]
    constructor <;> norm_num
  obtain ⟨t, ht, hγt⟩ := h0_mem
  exact absurd (hγt ▸ hmem t ht) (by simp)

end ConcreteWitnesses

end

end Metric
