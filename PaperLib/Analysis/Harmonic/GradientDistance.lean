module

public import PaperLib.Analysis.Harmonic.SchwarzLemma

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball

/-!
# Interior Gradient-to-Boundary-Distance Estimates for Bounded Harmonic Functions

This module derives quantitative interior gradient and Fr\'echet-derivative estimates on open balls
and arbitrary open domains from the multidimensional harmonic Schwarz lemma
(`PaperLib.Analysis.Harmonic.SchwarzLemma`), following standard translation and rescaling
arguments (cf. Axler--Bourdon--Ramey, Theorem 6.26).

For any open set $D \subseteq E$ in a finite-dimensional real inner product space $E$ of dimension
$n = \mathrm{finrank}_{\mathbb{R}} E$, any point $x \in D$ satisfies
`Metric.ball x (Metric.infDist x (frontier D)) ⊆ D`, with positive boundary distance whenever
`frontier D` is nonempty. Translating and rescaling `u` from `Metric.ball x R` to the unit ball
`Metric.ball (0 : E) 1` gives the interior estimates
\[
  \|D u(x)\| \le \frac{K_n M}{R}, \qquad
  \|D u(x)\| \le \frac{K_n M}{\mathrm{dist}(x, \partial D)},
\]
and the same bounds for $\|\nabla u(x)\|$ and directional derivatives $|D u(x)(v)|$ when $u$ is
real-valued. In particular, bounded entire harmonic functions have vanishing gradient everywhere,
and bounded harmonic functions on domains with unbounded boundary distance satisfy
$\|\nabla u(x)\| \to 0$ as $\mathrm{dist}(x, \partial D) \to \infty$ inside $D$.

## Main declarations

* `Metric.infDist_frontier_pos_of_isOpen`: positivity of `Metric.infDist x (frontier D)` for
  $x \in D$ when $D$ is open and `frontier D` is nonempty.
* `Metric.ball_infDist_frontier_subset_of_isOpen`: containment
  `Metric.ball x (Metric.infDist x (frontier D)) ⊆ D` for any open set $D$ in a real normed space
  and any $x \in D$.
* `InnerProductSpace.HarmonicOnNhd.norm_fderiv_le_of_ball`,
  `InnerProductSpace.HarmonicOnNhd.abs_fderiv_le_of_ball`,
  `InnerProductSpace.HarmonicOnNhd.norm_gradient_le_of_ball`: interior derivative and gradient
  estimates on `Metric.ball x R`.
* `InnerProductSpace.HarmonicOnNhd.norm_fderiv_le_mul_div_infDist_frontier`,
  `InnerProductSpace.HarmonicOnNhd.abs_fderiv_le_mul_div_infDist_frontier`,
  `InnerProductSpace.HarmonicOnNhd.norm_gradient_le_mul_div_infDist_frontier`: gradient-to-boundary-
  distance estimates on arbitrary open domains $D$ with nonempty frontier.
* `InnerProductSpace.HarmonicOnNhd.fderiv_eq_zero_of_univ_bdd`,
  `InnerProductSpace.HarmonicOnNhd.norm_gradient_eq_zero_of_univ_bdd`: vanishing of the derivative
  and gradient for bounded entire harmonic functions ($D = \mathrm{univ}$).
* `InnerProductSpace.HarmonicOnNhd.tendsto_norm_fderiv_zero_atTop_infDist_frontier`,
  `InnerProductSpace.HarmonicOnNhd.tendsto_norm_gradient_zero_atTop_infDist_frontier`,
  `InnerProductSpace.HarmonicOnNhd.tendsto_norm_fderiv_infDist_frontier`,
  `InnerProductSpace.HarmonicOnNhd.tendsto_norm_gradient_infDist_frontier`: quantitative
  $\varepsilon$--$R$ and `Filter.Tendsto` asymptotic decay of derivatives and gradients as boundary
  distance tends to infinity.
* `InnerProductSpace.exists_mem_ball_infDist_frontier_pos`,
  `InnerProductSpace.exists_harmonicOnNhd_univ_gradient_ne_zero`: concrete planar boundary-distance
  and unboundedness-necessity witnesses.

## References

* Marijan Markovic, *A condition equivalent to the Hölder continuity of harmonic functions on
  unbounded Lipschitz domains*, arXiv:2507.14511 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

/-! ### 1. Boundary Distance and Open Ball Containment -/

namespace Metric

/-- For an open set $D$ with nonempty frontier in a pseudometric space, every point $x \in D$
has strictly positive distance to `frontier D`. -/
theorem infDist_frontier_pos_of_isOpen {E : Type*} [PseudoMetricSpace E]
    {D : Set E} (hD : IsOpen D) (hfront : (frontier D).Nonempty) {x : E} (hx : x ∈ D) :
    0 < infDist x (frontier D) := by
  refine (isClosed_frontier.notMem_iff_infDist_pos hfront).mp ?_
  intro hxf
  rw [frontier, hD.interior_eq] at hxf
  exact hxf.2 hx

/-- For any open set $D$ in a real normed space and any $x \in D$, the open ball centered at $x$
of radius `Metric.infDist x (frontier D)` is contained in $D$. -/
theorem ball_infDist_frontier_subset_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} (hD : IsOpen D) {x : E} (hx : x ∈ D) :
    ball x (infDist x (frontier D)) ⊆ D := by
  by_cases hne : (ball x (infDist x (frontier D))).Nonempty
  · have hpos : 0 < infDist x (frontier D) := by
      rcases hne with ⟨y, hy⟩
      exact (dist_nonneg).trans_lt (mem_ball.mp hy)
    have hsub : ball x (infDist x (frontier D)) ⊆ D ∪ (closure D)ᶜ := by
      intro z hz
      have hnot : z ∉ frontier D :=
        Set.disjoint_left.mp (disjoint_ball_infDist (x := x) (s := frontier D)) hz
      rw [frontier, hD.interior_eq] at hnot
      by_cases hzc : z ∈ closure D
      · left
        by_contra hzD
        exact hnot ⟨hzc, hzD⟩
      · exact Or.inr hzc
    have hdisj : Disjoint D (closure D)ᶜ :=
      disjoint_compl_right.mono_left subset_closure
    have hpre : IsPreconnected (ball x (infDist x (frontier D))) := isPreconnected_ball
    exact hpre.subset_left_of_subset_union hD isClosed_closure.isOpen_compl hdisj hsub
      ⟨x, mem_ball_self hpos, hx⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.empty_subset D

end Metric

namespace InnerProductSpace

open Filter MeasureTheory Metric Set
open scoped Gradient Topology

/-! ### 2. Interior Derivative and Gradient Estimates on Open Balls -/

section BallEstimates

/-- **Ball Fr\'echet-derivative estimate (normed-space-valued)**: if $u : E \to F$ is harmonic on
`Metric.ball x R` ($R > 0$) and satisfies $\|u(y)\| \le M$ there, then
$$\|D u(x)\| \le \frac{K_n M}{R}, \qquad n = \mathrm{finrank}_{\mathbb{R}} E.$$ -/
theorem HarmonicOnNhd.norm_fderiv_le_of_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} {x : E} {R M : ℝ} (hu : HarmonicOnNhd u (Metric.ball x R)) (hR : 0 < R)
    (hbound : ∀ y ∈ Metric.ball x R, ‖u y‖ ≤ M) :
    ‖fderiv ℝ u x‖ ≤ harmonicSchwarzConst (Module.finrank ℝ E) * M / R := by
  have hM0 : 0 ≤ M := (norm_nonneg (u x)).trans (hbound x (Metric.mem_ball_self hR))
  rcases hM0.eq_or_lt with rfl | hM_pos
  · have hzero : u =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.ball_mem_nhds x hR] with y hy
      exact norm_le_zero_iff.mp (hbound y hy)
    simp [hzero.fderiv_eq]
  · let vFun : E → F := fun z ↦ M⁻¹ • u (x + R • z)
    have hv_harm : HarmonicOnNhd vFun (Metric.ball (0 : E) 1) := by
      have hcomp := (TauCeti.harmonicOnNhd_comp_const_add_smul_ball_iff x hR (f := u)).mpr hu
      exact hcomp.const_smul
    have hv_bound : ∀ z ∈ Metric.ball (0 : E) 1, ‖vFun z‖ ≤ 1 := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hzx : x + R • z ∈ Metric.ball x R := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hR.le]
        simpa using mul_lt_mul_of_pos_left hz hR
      calc
        ‖vFun z‖ = ‖M⁻¹ • u (x + R • z)‖ := rfl
        _ = M⁻¹ * ‖u (x + R • z)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
        _ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hbound _ hzx) (inv_nonneg.mpr hM_pos.le)
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
    have hv_schwarz := hv_harm.norm_fderiv_zero_le_harmonicSchwarzConst hv_bound
    have hu_diff : DifferentiableAt ℝ u x :=
      (hu x (Metric.mem_ball_self hR)).1.differentiableAt two_ne_zero
    have haff : HasFDerivAt (fun z : E ↦ x + R • z) (R • ContinuousLinearMap.id ℝ E) 0 := by
      simpa using ((hasFDerivAt_id (0 : E)).const_smul R).const_add x
    have hcomp_deriv : HasFDerivAt (fun z : E ↦ u (x + R • z)) (R • fderiv ℝ u x) 0 := by
      have hc := (show HasFDerivAt u (fderiv ℝ u x) (x + R • (0 : E)) from by
        simpa using hu_diff.hasFDerivAt).comp 0 haff
      refine hc.congr_fderiv ?_
      ext w
      simp
    have hv_fderiv : fderiv ℝ vFun 0 = (M⁻¹ * R) • fderiv ℝ u x := by
      have hsm := hcomp_deriv.const_smul M⁻¹
      rw [show vFun = M⁻¹ • fun z ↦ u (x + R • z) from rfl, hsm.fderiv, smul_smul]
    rw [hv_fderiv, norm_smul, Real.norm_of_nonneg (by positivity)] at hv_schwarz
    have hpos_mr : 0 < M⁻¹ * R := mul_pos (inv_pos.mpr hM_pos) hR
    have hle_div : ‖fderiv ℝ u x‖ ≤ harmonicSchwarzConst (Module.finrank ℝ E) / (M⁻¹ * R) :=
      (le_div_iff₀' hpos_mr).mpr hv_schwarz
    refine hle_div.trans_eq ?_
    field_simp [hM_pos.ne', hR.ne']

/-- **Ball directional-derivative estimate**: if $u : E \to \mathbb{R}$ is harmonic on
`Metric.ball x R` ($R > 0$) and satisfies $|u(y)| \le M$ there, then for every $v \in E$,
$$|D u(x)(v)| \le \frac{K_n M}{R} \|v\|, \qquad n = \mathrm{finrank}_{\mathbb{R}} E.$$ -/
theorem HarmonicOnNhd.abs_fderiv_le_of_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {x : E} {R M : ℝ} (hu : HarmonicOnNhd u (Metric.ball x R)) (hR : 0 < R)
    (hbound : ∀ y ∈ Metric.ball x R, |u y| ≤ M) (v : E) :
    |fderiv ℝ u x v| ≤ harmonicSchwarzConst (Module.finrank ℝ E) * M / R * ‖v‖ := by
  have hnorm := hu.norm_fderiv_le_of_ball hR
    (fun y hy ↦ by simpa [Real.norm_eq_abs] using hbound y hy)
  calc
    |fderiv ℝ u x v| = ‖fderiv ℝ u x v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ u x‖ * ‖v‖ := (fderiv ℝ u x).le_opNorm v
    _ ≤ harmonicSchwarzConst (Module.finrank ℝ E) * M / R * ‖v‖ :=
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)

/-- **Ball gradient estimate**: if $u : E \to \mathbb{R}$ is harmonic on `Metric.ball x R`
($R > 0$) and satisfies $|u(y)| \le M$ there, then
$$\|\nabla u(x)\| \le \frac{K_n M}{R}, \qquad n = \mathrm{finrank}_{\mathbb{R}} E.$$ -/
theorem HarmonicOnNhd.norm_gradient_le_of_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {x : E} {R M : ℝ} (hu : HarmonicOnNhd u (Metric.ball x R)) (hR : 0 < R)
    (hbound : ∀ y ∈ Metric.ball x R, |u y| ≤ M) :
    ‖∇ u x‖ ≤ harmonicSchwarzConst (Module.finrank ℝ E) * M / R := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  exact hu.norm_fderiv_le_of_ball hR (fun y hy ↦ by simpa [Real.norm_eq_abs] using hbound y hy)

end BallEstimates

/-! ### 3. Interior Gradient-to-Boundary-Distance Estimates and Entire Rigidity -/

section BoundaryDistance

/-- **Interior Fr\'echet-derivative-to-boundary-distance estimate (normed-space-valued)**: if
$D \subseteq E$ is open with nonempty frontier, $u : E \to F$ is harmonic on $D$, and $\|u\| \le M$
on $D$, then at every $x \in D$,
$$\|D u(x)\| \le \frac{K_n M}{\mathrm{dist}(x, \partial D)}, \qquad
  n = \mathrm{finrank}_{\mathbb{R}} E.$$ -/
theorem HarmonicOnNhd.norm_fderiv_le_mul_div_infDist_frontier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} (hD : IsOpen D) (hfront : (frontier D).Nonempty)
    {u : E → F} (hu : HarmonicOnNhd u D) {M : ℝ} (hbound : ∀ y ∈ D, ‖u y‖ ≤ M)
    {x : E} (hx : x ∈ D) :
    ‖fderiv ℝ u x‖ ≤
      harmonicSchwarzConst (Module.finrank ℝ E) * M / Metric.infDist x (frontier D) := by
  have hpos := Metric.infDist_frontier_pos_of_isOpen hD hfront hx
  have hsub := Metric.ball_infDist_frontier_subset_of_isOpen hD hx
  exact (hu.mono hsub).norm_fderiv_le_of_ball hpos (fun y hy ↦ hbound y (hsub hy))

/-- **Interior directional-derivative-to-boundary-distance estimate**: if $D \subseteq E$ is open
with nonempty frontier, $u : E \to \mathbb{R}$ is harmonic on $D$, and $|u| \le M$ on $D$, then
at every $x \in D$ and in every direction $v \in E$,
$$|D u(x)(v)| \le \frac{K_n M}{\mathrm{dist}(x, \partial D)} \|v\|.$$ -/
theorem HarmonicOnNhd.abs_fderiv_le_mul_div_infDist_frontier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD : IsOpen D) (hfront : (frontier D).Nonempty)
    {u : E → ℝ} (hu : HarmonicOnNhd u D) {M : ℝ} (hbound : ∀ y ∈ D, |u y| ≤ M)
    {x : E} (hx : x ∈ D) (v : E) :
    |fderiv ℝ u x v| ≤
      harmonicSchwarzConst (Module.finrank ℝ E) * M / Metric.infDist x (frontier D) * ‖v‖ := by
  have hpos := Metric.infDist_frontier_pos_of_isOpen hD hfront hx
  have hsub := Metric.ball_infDist_frontier_subset_of_isOpen hD hx
  exact (hu.mono hsub).abs_fderiv_le_of_ball hpos (fun y hy ↦ hbound y (hsub hy)) v

/-- **Interior gradient-to-boundary-distance estimate**: if $D \subseteq E$ is open with nonempty
frontier, $u : E \to \mathbb{R}$ is harmonic on $D$, and $|u| \le M$ on $D$, then at every
$x \in D$,
$$\|\nabla u(x)\| \le \frac{K_n M}{\mathrm{dist}(x, \partial D)}, \qquad
  n = \mathrm{finrank}_{\mathbb{R}} E.$$ -/
theorem HarmonicOnNhd.norm_gradient_le_mul_div_infDist_frontier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD : IsOpen D) (hfront : (frontier D).Nonempty)
    {u : E → ℝ} (hu : HarmonicOnNhd u D) {M : ℝ} (hbound : ∀ y ∈ D, |u y| ≤ M)
    {x : E} (hx : x ∈ D) :
    ‖∇ u x‖ ≤
      harmonicSchwarzConst (Module.finrank ℝ E) * M / Metric.infDist x (frontier D) := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  exact hu.norm_fderiv_le_mul_div_infDist_frontier hD hfront
    (fun y hy ↦ by simpa [Real.norm_eq_abs] using hbound y hy) hx

/-- **Vanishing of the Fr\'echet derivative for bounded entire harmonic maps**: if
$u : E \to F$ is harmonic on `Set.univ` and uniformly bounded in norm by $M$, then $D u(x) = 0$
for every $x \in E$. -/
theorem HarmonicOnNhd.fderiv_eq_zero_of_univ_bdd
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} (hu : HarmonicOnNhd u Set.univ) {M : ℝ} (hbound : ∀ y : E, ‖u y‖ ≤ M)
    (x : E) :
    fderiv ℝ u x = 0 := by
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hM0 : 0 ≤ M := (norm_nonneg (u x)).trans (hbound x)
  let C := harmonicSchwarzConst (Module.finrank ℝ E)
  have hC0 : 0 ≤ C := harmonicSchwarzConst_nonneg _
  let R : ℝ := (C * M + 1) / ε
  have hR : 0 < R := by positivity
  have hball := (hu.mono (Set.subset_univ (Metric.ball x R))).norm_fderiv_le_of_ball hR
    (fun y _ ↦ hbound y)
  have hlt : C * M / R < ε := by
    have h1 : C * M < C * M + 1 := by linarith
    have h2 : C * M / R < (C * M + 1) / R := div_lt_div_of_pos_right h1 hR
    have h3 : (C * M + 1) / R = ε := by
      dsimp [R]
      field_simp [hε.ne']
    exact h3 ▸ h2
  exact hball.trans hlt.le

/-- **Vanishing of the gradient for bounded entire harmonic functions**: if $u : E \to \mathbb{R}$
is harmonic on `Set.univ` and uniformly bounded by $M$, then $\nabla u(x) = 0$ for every
$x \in E$. -/
theorem HarmonicOnNhd.norm_gradient_eq_zero_of_univ_bdd
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} (hu : HarmonicOnNhd u Set.univ) {M : ℝ} (hbound : ∀ y : E, |u y| ≤ M)
    (x : E) :
    ∇ u x = 0 := by
  rw [TauCeti.gradient_eq_zero_iff]
  exact hu.fderiv_eq_zero_of_univ_bdd (fun y ↦ by simpa [Real.norm_eq_abs] using hbound y) x

end BoundaryDistance

/-! ### 4. Asymptotic Decay as Boundary Distance Tends to Infinity -/

section AsymptoticDecay

/-- **Asymptotic Fr\'echet-derivative decay ($\varepsilon$--$R$ form)**: if $D \subseteq E$ is open
and $u : E \to F$ is harmonic and bounded by $M$ on $D$, then for every $\varepsilon > 0$ there
exists $R > 0$ such that $\|D u(x)\| < \varepsilon$ whenever $x \in D$ satisfies
$R \le \mathrm{dist}(x, \partial D)$. -/
theorem HarmonicOnNhd.tendsto_norm_fderiv_zero_atTop_infDist_frontier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} (hD : IsOpen D) {u : E → F} (hu : HarmonicOnNhd u D)
    {M : ℝ} (hbound : ∀ y ∈ D, ‖u y‖ ≤ M) :
    ∀ ε > 0, ∃ R > 0, ∀ x ∈ D, R ≤ Metric.infDist x (frontier D) → ‖fderiv ℝ u x‖ < ε := by
  intro ε hε
  let C := harmonicSchwarzConst (Module.finrank ℝ E)
  have hC0 : 0 ≤ C := harmonicSchwarzConst_nonneg _
  refine ⟨(C * max M 0 + 1) / ε, by positivity, fun x hx hdist ↦ ?_⟩
  have hR_pos : 0 < (C * max M 0 + 1) / ε := by positivity
  have hdist_pos : 0 < Metric.infDist x (frontier D) := hR_pos.trans_le hdist
  have hfront : (frontier D).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Metric.infDist_empty] at hdist_pos
    exact lt_irrefl 0 hdist_pos
  have hest := hu.norm_fderiv_le_mul_div_infDist_frontier hD hfront hbound hx
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hle_num : C * M ≤ C * max M 0 := mul_le_mul_of_nonneg_left (le_max_left M 0) hC0
  have hlt_num : C * M < C * max M 0 + 1 := by linarith
  calc
    ‖fderiv ℝ u x‖ ≤ C * M / Metric.infDist x (frontier D) := hest
    _ ≤ C * M / ((C * max M 0 + 1) / ε) := by
      have hCM0 : 0 ≤ C * M :=
        mul_nonneg hC0 ((norm_nonneg (u x)).trans (hbound x hx))
      exact div_le_div_of_nonneg_left hCM0 hR_pos hdist
    _ < (C * max M 0 + 1) / ((C * max M 0 + 1) / ε) :=
      div_lt_div_of_pos_right hlt_num hR_pos
    _ = ε := by field_simp [hε.ne']

/-- **Asymptotic gradient decay ($\varepsilon$--$R$ form)**: if $D \subseteq E$ is open and
$u : E \to \mathbb{R}$ is harmonic and bounded by $M$ on $D$, then for every $\varepsilon > 0$ there
exists $R > 0$ such that $\|\nabla u(x)\| < \varepsilon$ whenever $x \in D$ satisfies
$R \le \mathrm{dist}(x, \partial D)$. -/
theorem HarmonicOnNhd.tendsto_norm_gradient_zero_atTop_infDist_frontier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD : IsOpen D) {u : E → ℝ} (hu : HarmonicOnNhd u D)
    {M : ℝ} (hbound : ∀ y ∈ D, |u y| ≤ M) :
    ∀ ε > 0, ∃ R > 0, ∀ x ∈ D, R ≤ Metric.infDist x (frontier D) → ‖∇ u x‖ < ε := by
  simpa only [TauCeti.norm_gradient_eq_norm_fderiv] using
    hu.tendsto_norm_fderiv_zero_atTop_infDist_frontier hD
      (fun y hy ↦ by simpa [Real.norm_eq_abs] using hbound y hy)

/-- **Asymptotic Fr\'echet-derivative decay (`Filter.Tendsto` form)**: for a bounded harmonic map
$u : E \to F$ on an open set $D \subseteq E$, $\|D u(x)\| \to 0$ along the filter
`Filter.comap (fun x ↦ Metric.infDist x (frontier D)) Filter.atTop ⊓ Filter.principal D`. -/
theorem HarmonicOnNhd.tendsto_norm_fderiv_infDist_frontier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} (hD : IsOpen D) {u : E → F} (hu : HarmonicOnNhd u D)
    {M : ℝ} (hbound : ∀ y ∈ D, ‖u y‖ ≤ M) :
    Filter.Tendsto (fun x : E ↦ ‖fderiv ℝ u x‖)
      (Filter.comap (fun x : E ↦ Metric.infDist x (frontier D)) Filter.atTop ⊓ Filter.principal D)
      (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, _, hR⟩ := hu.tendsto_norm_fderiv_zero_atTop_infDist_frontier hD hbound ε hε
  filter_upwards [Filter.inter_mem_inf (Filter.preimage_mem_comap (Filter.Ici_mem_atTop R))
    (Filter.mem_principal_self D)] with x ⟨hxR, hx⟩
  have hlt := hR x hx hxR
  simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hlt

/-- **Asymptotic gradient decay (`Filter.Tendsto` form)**: for a bounded harmonic function
$u : E \to \mathbb{R}$ on an open set $D \subseteq E$, $\|\nabla u(x)\| \to 0$ along the filter
`Filter.comap (fun x ↦ Metric.infDist x (frontier D)) Filter.atTop ⊓ Filter.principal D`. -/
theorem HarmonicOnNhd.tendsto_norm_gradient_infDist_frontier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD : IsOpen D) {u : E → ℝ} (hu : HarmonicOnNhd u D)
    {M : ℝ} (hbound : ∀ y ∈ D, |u y| ≤ M) :
    Filter.Tendsto (fun x : E ↦ ‖∇ u x‖)
      (Filter.comap (fun x : E ↦ Metric.infDist x (frontier D)) Filter.atTop ⊓ Filter.principal D)
      (𝓝 0) := by
  simpa only [TauCeti.norm_gradient_eq_norm_fderiv] using
    hu.tendsto_norm_fderiv_infDist_frontier hD
      (fun y hy ↦ by simpa [Real.norm_eq_abs] using hbound y hy)

end AsymptoticDecay

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness for open domains with nonempty frontier**: on $\mathbb{R}^2$, the open
ball $D = B(0, 2)$ has nonempty frontier, positive boundary distance at the origin, and satisfies
the interior gradient-to-boundary-distance hypothesis non-vacuously. -/
theorem exists_mem_ball_infDist_frontier_pos :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)),
      IsOpen D ∧ (frontier D).Nonempty ∧ x ∈ D ∧ 0 < Metric.infDist x (frontier D) := by
  have hfront : (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)).Nonempty := by
    refine ⟨EuclideanSpace.single 0 2, ?_⟩
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) two_ne_zero]
    simp [PiLp.norm_single]
  refine ⟨Metric.ball 0 2, 0, Metric.isOpen_ball, hfront, Metric.mem_ball_self two_pos,
    Metric.infDist_frontier_pos_of_isOpen Metric.isOpen_ball hfront (Metric.mem_ball_self two_pos)⟩

/-- **Boundedness-sharpness witness for entire harmonic functions**: omitting the uniform
boundedness assumption in `HarmonicOnNhd.norm_gradient_eq_zero_of_univ_bdd` permits entire
harmonic functions with nonzero gradient, witnessed by $u(x) = x_0$ on $\mathbb{R}^2$. -/
theorem exists_harmonicOnNhd_univ_gradient_ne_zero :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      HarmonicOnNhd u Set.univ ∧ ∇ u 0 ≠ 0 := by
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine ⟨proj0, fun x _ ↦ ⟨(proj0.contDiff (n := 2)).contDiffAt, ?_⟩, ?_⟩
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp only [Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply]
    have hf : fderiv ℝ (proj0 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ proj0 :=
      funext fun z ↦ proj0.fderiv
    rw [hf]
    simp
  · rw [ne_eq, TauCeti.gradient_eq_zero_iff, proj0.fderiv]
    intro h0
    have hval := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
      T (EuclideanSpace.single 0 1)) h0
    simp [proj0] at hval

end Witnesses

end InnerProductSpace
