module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Adapted Chart-Ball Metrics on Topological Manifolds

Given a metric space $M$ charted on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) and $x_0 \in M$,
this module constructs a compatible metric on $M$ (matching its topology, and its uniformity when
$M$ is compact) whose open balls of radius $0 < r \le \nu_0$ around $x_0$ are isometric to
$B(0, r) \subseteq \mathbb{R}^n$ via centered chart coordinates, and deduces the metrizable case.

## Main declarations

- `ChartedSpace.adaptedChartRadius`, `ChartedSpace.adaptedChartPsi`, `ChartedSpace.adaptedChartChi`,
  `ChartedSpace.adaptedDist`, `ChartedSpace.adaptedBall`, `ChartedSpace.adaptedMetricSpace`,
  `ChartedSpace.adaptedBallHomeomorph`, `ChartedSpace.adaptedBallIsometryEquiv`,
  `ChartedSpace.metrizableAdaptedMetricSpace`, `ChartedSpace.metrizableAdaptedBallIsometryEquiv`.
- `ChartedSpace.WithChartBallMetric`, `ChartedSpace.WithChartBallMetric.ballIsometryEquiv`,
  `ChartedSpace.WithChartBallMetric.ballHomeomorph`,
  `ChartedSpace.WithChartBallMetric.ballEuclideanHomeomorph`,
  `ChartedSpace.WithChartBallMetric.closure_ball_basepoint`,
  `ChartedSpace.WithChartBallMetric.frontier_ball_basepoint`.
-/

private lemma continuous_of_continuousOn_open_cover {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : ∀ x, x ∈ U ∨ x ∈ V)
    {f : X → Y} (hfU : ContinuousOn f U) (hfV : ContinuousOn f V) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hcov x).elim (fun hx ↦ hfU.continuousAt (hU.mem_nhds hx))
      fun hx ↦ hfV.continuousAt (hV.mem_nhds hx)

private lemma coneTerm_triangle_of_le {a b c dxy dyz dxz : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hdyz : 0 ≤ dyz) (hdxz1 : dxz ≤ 1) (htri : dxz ≤ dxy + dyz) :
    |a - c| + min a c * dxz ≤ (|a - b| + min a b * dxy) + (|b - c| + min b c * dyz) := by
  rw [abs_of_nonpos (sub_nonpos.mpr hac), min_eq_left hac]
  rcases le_total b a with hba | hab
  · have hbc := hba.trans hac
    rw [abs_of_nonneg (sub_nonneg.mpr hba), min_eq_right hba,
      abs_of_nonpos (sub_nonpos.mpr hbc), min_eq_left hbc]; nlinarith
  · rcases le_total b c with hbc | hcb
    · rw [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_left hab,
        abs_of_nonpos (sub_nonpos.mpr hbc), min_eq_left hbc]; nlinarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_left hab,
        abs_of_nonneg (sub_nonneg.mpr hcb), min_eq_right hcb]; nlinarith

private lemma exists_dist_lt_of_toUniformSpace_eq {M : Type*} (m₁ m₂ : MetricSpace M)
    (hu : m₁.toUniformSpace = m₂.toUniformSpace) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : M, @Dist.dist M m₁.toDist x y < δ → @Dist.dist M m₂.toDist x y < ε := by
  obtain ⟨δ, hδ, hsub⟩ := (@Metric.uniformity_basis_dist M m₁.toPseudoMetricSpace).mem_iff.mp
    (hu ▸ (@Metric.uniformity_basis_dist M m₂.toPseudoMetricSpace).mem_of_mem hε)
  exact ⟨δ, hδ, fun x y hxy ↦ hsub (a := (x, y)) hxy⟩

private lemma radial_scalar_cancel {r b : ℝ} (hr : r ≠ 0) (hrb : r + b ≠ 0) :
    r / (r - r * b / (r + b)) * (r / (r + b)) = 1 := by
  have hden : r - r * b / (r + b) = r ^ 2 / (r + b) := by field_simp [hrb]; ring
  rw [hden]; field_simp [hr, hrb]

@[expose] public section

namespace ChartedSpace
section AdaptedChartCutoff
variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
local notation "Euc" => EuclideanSpace ℝ (Fin n)

/-- Positive chart-ball radius $\nu_0 = R_0 / 6 > 0$ around $x_0 \in M$ inside the chart target. -/
noncomputable def adaptedChartRadius (x₀ : M) : ℝ :=
  (Metric.isOpen_iff.mp (chartAt Euc x₀).open_target (chartAt Euc x₀ x₀)
    ((chartAt Euc x₀).map_source (mem_chart_source _ x₀))).choose / 6

/-- The adapted chart radius `adaptedChartRadius` around $x_0 \in M$ is strictly positive. -/
theorem adaptedChartRadius_pos (x₀ : M) : 0 < adaptedChartRadius n x₀ :=
  div_pos (Metric.isOpen_iff.mp (chartAt Euc x₀).open_target _
    ((chartAt Euc x₀).map_source (mem_chart_source _ x₀))).choose_spec.1 (by norm_num)

/-- Every closed ball of radius $s \le 4 \nu_0$ around $e(x_0)$ lies in `(chartAt _ x₀).target`. -/
lemma closedBall_subset_chart_target (x₀ : M) {s : ℝ} (hs : s ≤ 4 * adaptedChartRadius n x₀) :
    Metric.closedBall (chartAt Euc x₀ x₀) s ⊆ (chartAt Euc x₀).target := by
  have hspec := (Metric.isOpen_iff.mp (chartAt Euc x₀).open_target _
    ((chartAt Euc x₀).map_source (mem_chart_source _ x₀))).choose_spec
  have hν_pos := adaptedChartRadius_pos n x₀; dsimp [adaptedChartRadius] at hs hν_pos
  exact (Metric.closedBall_subset_ball (by linarith)).trans hspec.2

/-- Cutoff chart coordinate $\Psi_{x_0} : M \to \mathbb{R}^n$ tapering $e(x) - e(x_0)$. -/
noncomputable def adaptedChartPsi (x₀ x : M) : Euc := by
  classical
  let e := chartAt Euc x₀; let ν₀ := adaptedChartRadius n x₀
  exact if x ∈ e.source then max 0 (min 1 ((3 * ν₀ - ‖e x - e x₀‖) / ν₀)) • (e x - e x₀) else 0

/-- Formula for `adaptedChartPsi` on `(chartAt _ x₀).source`. -/
lemma adaptedChartPsi_of_mem_source (x₀ : M) {x : M} (hx : x ∈ (chartAt Euc x₀).source) :
    adaptedChartPsi n x₀ x = max 0 (min 1 ((3 * adaptedChartRadius n x₀ -
      ‖chartAt Euc x₀ x - chartAt Euc x₀ x₀‖) / adaptedChartRadius n x₀)) •
        (chartAt Euc x₀ x - chartAt Euc x₀ x₀) := by simp [adaptedChartPsi, hx]

@[simp, grind =] lemma adaptedChartPsi_of_notMem_source (x₀ : M) {x : M}
    (hx : x ∉ (chartAt Euc x₀).source) : adaptedChartPsi n x₀ x = 0 := by simp [adaptedChartPsi, hx]

/-- Scalar collar cutoff $\chi_{x_0} : M \to \mathbb{R}$ rising from $0$ to $2 \nu_0$. -/
noncomputable def adaptedChartChi (x₀ x : M) : ℝ := by
  classical
  let e := chartAt Euc x₀; let ν₀ := adaptedChartRadius n x₀
  exact if x ∈ e.source then min (2 * ν₀) (max 0 (2 * (‖e x - e x₀‖ - ν₀))) else 2 * ν₀

/-- Formula for `adaptedChartChi` on `(chartAt _ x₀).source`. -/
lemma adaptedChartChi_of_mem_source (x₀ : M) {x : M} (hx : x ∈ (chartAt Euc x₀).source) :
    adaptedChartChi n x₀ x = min (2 * adaptedChartRadius n x₀)
      (max 0 (2 * (‖chartAt Euc x₀ x - chartAt Euc x₀ x₀‖ - adaptedChartRadius n x₀))) := by
  simp [adaptedChartChi, hx]

@[simp, grind =] lemma adaptedChartChi_of_notMem_source (x₀ : M) {x : M}
    (hx : x ∉ (chartAt Euc x₀).source) :
    adaptedChartChi n x₀ x = 2 * adaptedChartRadius n x₀ := by simp [adaptedChartChi, hx]

/-- Within chart radius $2 \nu_0$ of $x_0$, `adaptedChartPsi` equals $e(x) - e(x_0)$. -/
lemma adaptedChartPsi_of_norm_le (x₀ : M) {x : M} (hx : x ∈ (chartAt Euc x₀).source)
    (hn : ‖chartAt Euc x₀ x - chartAt Euc x₀ x₀‖ ≤ 2 * adaptedChartRadius n x₀) :
    adaptedChartPsi n x₀ x = chartAt Euc x₀ x - chartAt Euc x₀ x₀ := by
  have hq : 1 ≤ (3 * adaptedChartRadius n x₀ - ‖chartAt Euc x₀ x - chartAt Euc x₀ x₀‖) /
      adaptedChartRadius n x₀ := (one_le_div (adaptedChartRadius_pos n x₀)).mpr (by linarith)
  rw [adaptedChartPsi_of_mem_source n x₀ hx, min_eq_left hq, max_eq_right zero_le_one, one_smul]

/-- The collar cutoff `adaptedChartChi` is everywhere nonnegative. -/
lemma adaptedChartChi_nonneg (x₀ x : M) : 0 ≤ adaptedChartChi n x₀ x := by
  have hν := adaptedChartRadius_pos n x₀; dsimp [adaptedChartChi]
  split_ifs <;> [exact le_min (by linarith) (le_max_left _ _); linarith]

/-- Within chart radius $\nu_0$ of $x_0$, `adaptedChartChi` vanishes identically. -/
lemma adaptedChartChi_eq_zero_of_norm_le (x₀ : M) {x : M} (hx : x ∈ (chartAt Euc x₀).source)
    (hn : ‖chartAt Euc x₀ x - chartAt Euc x₀ x₀‖ ≤ adaptedChartRadius n x₀) :
    adaptedChartChi n x₀ x = 0 := by
  rw [adaptedChartChi_of_mem_source n x₀ hx, max_eq_left (by linarith),
    min_eq_right (by linarith [adaptedChartRadius_pos n x₀])]

/-- Any $x \in M$ with $\chi_{x_0}(x) < 2 \nu_0$ lies in `(chartAt _ x₀).source`. -/
lemma mem_chart_source_of_adaptedChartChi_lt (x₀ : M) {x : M}
    (hχ : adaptedChartChi n x₀ x < 2 * adaptedChartRadius n x₀) : x ∈ (chartAt Euc x₀).source := by
  by_contra hx; simp [hx] at hχ

/-- Any $x \in M$ with $\chi_{x_0}(x) < 2 \nu_0$ has chart displacement norm at most $2 \nu_0$. -/
lemma norm_chart_sub_le_of_adaptedChartChi_lt (x₀ : M) {x : M}
    (hχ : adaptedChartChi n x₀ x < 2 * adaptedChartRadius n x₀) :
    ‖chartAt Euc x₀ x - chartAt Euc x₀ x₀‖ ≤ 2 * adaptedChartRadius n x₀ := by
  rw [adaptedChartChi_of_mem_source n x₀ (mem_chart_source_of_adaptedChartChi_lt n x₀ hχ),
    min_lt_iff, lt_self_iff_false, false_or, max_lt_iff] at hχ
  linarith [hχ.2]

end AdaptedChartCutoff
section AdaptedChartCutoffContinuity
variable (n : ℕ) {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
local notation "Euc" => EuclideanSpace ℝ (Fin n)

private lemma continuous_of_chart_source_and_compl_closedBall {Y : Type*} [TopologicalSpace Y]
    (x₀ : M) {s : ℝ} (hs : s ≤ 4 * adaptedChartRadius n x₀) {f : M → Y}
    (hf_src : ContinuousOn f (chartAt Euc x₀).source)
    (hf_compl : ContinuousOn f (((chartAt Euc x₀).symm ''
      Metric.closedBall (chartAt Euc x₀ x₀) s)ᶜ)) : Continuous f := by
  let e := chartAt Euc x₀
  have hopen : IsOpen ((e.symm '' Metric.closedBall (e x₀) s)ᶜ) :=
    ((isCompact_closedBall _ s).image_of_continuousOn
      (e.continuousOn_symm.mono (closedBall_subset_chart_target n x₀ hs))).isClosed.isOpen_compl
  exact continuous_of_continuousOn_open_cover e.open_source hopen
    (fun x ↦ (em (x ∈ e.source)).imp_right fun hx ⟨z, hz, hzx⟩ ↦
      hx (hzx ▸ e.map_target (closedBall_subset_chart_target n x₀ hs hz))) hf_src hf_compl

/-- The cutoff chart coordinate `adaptedChartPsi` is globally continuous on $M$. -/
lemma continuous_adaptedChartPsi (x₀ : M) : Continuous (adaptedChartPsi n x₀) := by
  let e := chartAt Euc x₀; let ν₀ := adaptedChartRadius n x₀
  have hν : 0 ≤ ν₀ := (adaptedChartRadius_pos n x₀).le
  refine continuous_of_chart_source_and_compl_closedBall n x₀ (s := 3 * ν₀) (by linarith) ?_ ?_
  · have hsub : ContinuousOn (fun x ↦ e x - e x₀) e.source := e.continuousOn.sub continuousOn_const
    exact ((continuous_max.comp_continuousOn ((continuousOn_const (c := (0 : ℝ))).prodMk
      (continuous_min.comp_continuousOn (continuousOn_const.prodMk
        ((continuousOn_const.sub hsub.norm).div_const ν₀))))).smul hsub).congr
      fun x hx ↦ adaptedChartPsi_of_mem_source n x₀ hx
  · refine (continuousOn_const (c := (0 : Euc))).congr fun x hx ↦ ?_
    by_cases hxs : x ∈ e.source
    · have hgt : 3 * ν₀ < ‖e x - e x₀‖ := not_le.mp fun hle ↦
        hx ⟨e x, mem_closedBall_iff_norm.mpr hle, e.left_inv hxs⟩
      rw [adaptedChartPsi_of_mem_source n x₀ hxs, max_eq_left
        (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hν)), zero_smul]
    · exact adaptedChartPsi_of_notMem_source n x₀ hxs

/-- The scalar collar cutoff `adaptedChartChi` is globally continuous on $M$. -/
lemma continuous_adaptedChartChi (x₀ : M) : Continuous (adaptedChartChi n x₀) := by
  let e := chartAt Euc x₀; let ν₀ := adaptedChartRadius n x₀
  have hν : 0 ≤ ν₀ := (adaptedChartRadius_pos n x₀).le
  refine continuous_of_chart_source_and_compl_closedBall n x₀ (s := 2 * ν₀) (by linarith) ?_ ?_
  · have hsub : ContinuousOn (fun x ↦ e x - e x₀) e.source := e.continuousOn.sub continuousOn_const
    exact (continuous_min.comp_continuousOn ((continuousOn_const (c := 2 * ν₀)).prodMk
      (continuous_max.comp_continuousOn (continuousOn_const.prodMk
        (continuousOn_const.mul (hsub.norm.sub continuousOn_const)))))).congr
      fun x hx ↦ adaptedChartChi_of_mem_source n x₀ hx
  · refine (continuousOn_const (c := 2 * ν₀)).congr fun x hx ↦ ?_
    by_cases hxs : x ∈ e.source
    · have hgt : 2 * ν₀ < ‖e x - e x₀‖ := not_le.mp fun hle ↦
        hx ⟨e x, mem_closedBall_iff_norm.mpr hle, e.left_inv hxs⟩
      rw [adaptedChartChi_of_mem_source n x₀ hxs]
      exact min_eq_left (le_trans (by linarith) (le_max_right 0 _))
    · exact adaptedChartChi_of_notMem_source n x₀ hxs

end AdaptedChartCutoffContinuity
section AdaptedChartMetric
variable (n : ℕ) {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
local notation "Euc" => EuclideanSpace ℝ (Fin n)

/-- Adapted chart distance from $\Psi_{x_0}$ and the $\chi_{x_0}$-cone pseudometric. -/
noncomputable def adaptedDist (x₀ x y : M) : ℝ :=
  max ‖adaptedChartPsi n x₀ x - adaptedChartPsi n x₀ y‖
    (|adaptedChartChi n x₀ x - adaptedChartChi n x₀ y| +
      min (adaptedChartChi n x₀ x) (adaptedChartChi n x₀ y) * min 1 (dist x y))

lemma adaptedDist_def (x₀ x y : M) : adaptedDist n x₀ x y =
    max ‖adaptedChartPsi n x₀ x - adaptedChartPsi n x₀ y‖
      (|adaptedChartChi n x₀ x - adaptedChartChi n x₀ y| +
        min (adaptedChartChi n x₀ x) (adaptedChartChi n x₀ y) * min 1 (dist x y)) := rfl

/-- Open ball of radius $r$ centered at $x_0$ with respect to `adaptedDist`. -/
def adaptedBall (x₀ : M) (r : ℝ) : Set M := {y : M | adaptedDist n x₀ y x₀ < r}

lemma adaptedBall_def (x₀ : M) (r : ℝ) : adaptedBall n x₀ r = {y | adaptedDist n x₀ y x₀ < r} :=
  rfl

@[simp, grind =] theorem mem_adaptedBall_iff (x₀ : M) (r : ℝ) (y : M) :
    y ∈ adaptedBall n x₀ r ↔ adaptedDist n x₀ y x₀ < r := Iff.rfl

@[simp, grind =] lemma adaptedDist_self (x₀ x : M) : adaptedDist n x₀ x x = 0 := by
  simp [adaptedDist]

/-- For $r > 0$, the center $x_0$ belongs to `adaptedBall` of radius $r$. -/
lemma mem_adaptedBall_self (x₀ : M) {r : ℝ} (hr : 0 < r) : x₀ ∈ adaptedBall n x₀ r := by simp [hr]

/-- `adaptedDist` is symmetric. -/
lemma adaptedDist_comm (x₀ x y : M) : adaptedDist n x₀ x y = adaptedDist n x₀ y x := by
  simp only [adaptedDist, norm_sub_rev, abs_sub_comm, min_comm (adaptedChartChi n x₀ x), dist_comm]

/-- `adaptedDist` is everywhere nonnegative. -/
theorem adaptedDist_nonneg (x₀ x y : M) : 0 ≤ adaptedDist n x₀ x y :=
  (norm_nonneg _).trans (le_max_left _ _)

/-- `adaptedDist` satisfies the triangle inequality. -/
lemma adaptedDist_triangle (x₀ x y z : M) :
    adaptedDist n x₀ x z ≤ adaptedDist n x₀ x y + adaptedDist n x₀ y z := by
  have hnorm : ‖adaptedChartPsi n x₀ x - adaptedChartPsi n x₀ z‖ ≤
      adaptedDist n x₀ x y + adaptedDist n x₀ y z := by
    rw [show adaptedChartPsi n x₀ x - adaptedChartPsi n x₀ z =
      (adaptedChartPsi n x₀ x - adaptedChartPsi n x₀ y) +
      (adaptedChartPsi n x₀ y - adaptedChartPsi n x₀ z) by abel]
    exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  have hd_tri : min 1 (dist x z) ≤ min 1 (dist x y) + min 1 (dist y z) := by
    rcases le_total 1 (dist x y) with h1 | h1
    · exact (min_le_left 1 _).trans
        (by rw [min_eq_left h1]; exact le_add_of_nonneg_right (le_min zero_le_one dist_nonneg))
    · rcases le_total 1 (dist y z) with h2 | h2
      · exact (min_le_left 1 _).trans
          (by rw [min_eq_left h2]; exact le_add_of_nonneg_left (le_min zero_le_one dist_nonneg))
      · rw [min_eq_right h1, min_eq_right h2]; exact (min_le_right 1 _).trans (dist_triangle x y z)
  have hcone : |adaptedChartChi n x₀ x - adaptedChartChi n x₀ z| +
      min (adaptedChartChi n x₀ x) (adaptedChartChi n x₀ z) * min 1 (dist x z) ≤
      (|adaptedChartChi n x₀ x - adaptedChartChi n x₀ y| +
        min (adaptedChartChi n x₀ x) (adaptedChartChi n x₀ y) * min 1 (dist x y)) +
      (|adaptedChartChi n x₀ y - adaptedChartChi n x₀ z| +
        min (adaptedChartChi n x₀ y) (adaptedChartChi n x₀ z) * min 1 (dist y z)) := by
    rcases le_total (adaptedChartChi n x₀ x) (adaptedChartChi n x₀ z) with hxz | hzx
    · exact coneTerm_triangle_of_le (adaptedChartChi_nonneg n x₀ x)
        (adaptedChartChi_nonneg n x₀ y) hxz (le_min zero_le_one dist_nonneg)
        (min_le_left 1 _) hd_tri
    · simpa only [abs_sub_comm, min_comm, dist_comm, add_comm] using
        coneTerm_triangle_of_le (adaptedChartChi_nonneg n x₀ z) (adaptedChartChi_nonneg n x₀ y) hzx
          (dxy := min 1 (dist z y)) (dyz := min 1 (dist y x)) (dxz := min 1 (dist z x))
          (le_min zero_le_one dist_nonneg) (min_le_left 1 _)
          (by simpa only [dist_comm, add_comm] using hd_tri)
  exact max_le hnorm (hcone.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Separation of points by `adaptedDist`: if $d_{x_0}(x, y) = 0$, then $x = y$. -/
lemma eq_of_adaptedDist_eq_zero (x₀ x y : M) (h0 : adaptedDist n x₀ x y = 0) : x = y := by
  have hχx := adaptedChartChi_nonneg n x₀ x; have hχy := adaptedChartChi_nonneg n x₀ y
  have hmin_nonneg : 0 ≤ min (adaptedChartChi n x₀ x) (adaptedChartChi n x₀ y) * min 1 (dist x y) :=
    mul_nonneg (le_min hχx hχy) (le_min zero_le_one dist_nonneg)
  have hΨ_eq : adaptedChartPsi n x₀ x = adaptedChartPsi n x₀ y :=
    sub_eq_zero.mp (norm_le_zero_iff.mp ((le_max_left _ _).trans h0.le))
  have hcone_le := (le_max_right _ _).trans h0.le
  have hχ_eq : adaptedChartChi n x₀ x = adaptedChartChi n x₀ y :=
    sub_eq_zero.mp (abs_eq_zero.mp
      (by linarith [abs_nonneg (adaptedChartChi n x₀ x - adaptedChartChi n x₀ y)]))
  rcases eq_or_lt_of_le hχx with hχ0 | hχ_pos
  · have hlt_x : adaptedChartChi n x₀ x < 2 * adaptedChartRadius n x₀ :=
      hχ0 ▸ mul_pos zero_lt_two (adaptedChartRadius_pos n x₀)
    have hlt_y : adaptedChartChi n x₀ y < 2 * adaptedChartRadius n x₀ := hχ_eq ▸ hlt_x
    have hx_src := mem_chart_source_of_adaptedChartChi_lt n x₀ hlt_x
    have hy_src := mem_chart_source_of_adaptedChartChi_lt n x₀ hlt_y
    rw [adaptedChartPsi_of_norm_le n x₀ hx_src (norm_chart_sub_le_of_adaptedChartChi_lt n x₀ hlt_x),
      adaptedChartPsi_of_norm_le n x₀ hy_src (norm_chart_sub_le_of_adaptedChartChi_lt n x₀ hlt_y),
      sub_left_inj] at hΨ_eq
    exact (chartAt Euc x₀).injOn hx_src hy_src hΨ_eq
  · have hprod_zero :
        min (adaptedChartChi n x₀ x) (adaptedChartChi n x₀ y) * min 1 (dist x y) = 0 := by
      linarith [abs_nonneg (adaptedChartChi n x₀ x - adaptedChartChi n x₀ y)]
    rw [← hχ_eq, min_self] at hprod_zero
    have hmin_d : min 1 (dist x y) = 0 := (mul_eq_zero.mp hprod_zero).resolve_left hχ_pos.ne'
    rcases min_cases 1 (dist x y) with ⟨h1, _⟩ | ⟨hd, _⟩ <;>
      [linarith; exact dist_eq_zero.mp (hd ▸ hmin_d)]

@[simp, grind =] theorem adaptedDist_eq_zero_iff (x₀ x y : M) :
    adaptedDist n x₀ x y = 0 ↔ x = y :=
  ⟨eq_of_adaptedDist_eq_zero n x₀ x y, fun h ↦ h ▸ adaptedDist_self n x₀ x⟩

/-- Openness in $M$ iff every point has a positive `adaptedDist`-ball inside $s$. -/
lemma isOpen_iff_adaptedDist (x₀ : M) (s : Set M) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, adaptedDist n x₀ x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hs x hx
    rcases eq_or_lt_of_le (adaptedChartChi_nonneg n x₀ x) with hχ0 | hχ_pos
    · let e := chartAt Euc x₀; let ν₀ := adaptedChartRadius n x₀
      have hν := adaptedChartRadius_pos n x₀
      have hlt_x : adaptedChartChi n x₀ x < 2 * ν₀ := by linarith
      have hx_src := mem_chart_source_of_adaptedChartChi_lt n x₀ hlt_x
      obtain ⟨η, hη_pos, hη_sub⟩ := Metric.continuousAt_iff.mp
        (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hx_src))) ε₀ hε₀
      refine ⟨min η ν₀, lt_min hη_pos hν, fun y hy ↦ ?_⟩
      have hχy_lt : adaptedChartChi n x₀ y < 2 * ν₀ := by
        have habs : |adaptedChartChi n x₀ x - adaptedChartChi n x₀ y| < min η ν₀ :=
          (le_add_of_nonneg_right (mul_nonneg
            (le_min (adaptedChartChi_nonneg n x₀ x) (adaptedChartChi_nonneg n x₀ y))
            (le_min zero_le_one dist_nonneg))).trans_lt ((le_max_right _ _).trans_lt hy)
        rw [← hχ0, zero_sub, abs_neg, abs_of_nonneg (adaptedChartChi_nonneg n x₀ y)] at habs
        exact habs.trans_le ((min_le_right η ν₀).trans (by linarith))
      have hy_src := mem_chart_source_of_adaptedChartChi_lt n x₀ hχy_lt
      have h1 : ‖adaptedChartPsi n x₀ x - adaptedChartPsi n x₀ y‖ < η :=
        ((le_max_left _ _).trans_lt hy).trans_le (min_le_left η ν₀)
      rw [adaptedChartPsi_of_norm_le n x₀ hx_src
          (norm_chart_sub_le_of_adaptedChartChi_lt n x₀ hlt_x),
        adaptedChartPsi_of_norm_le n x₀ hy_src
          (norm_chart_sub_le_of_adaptedChartChi_lt n x₀ hχy_lt),
        sub_sub_sub_cancel_right, norm_sub_rev, ← dist_eq_norm] at h1
      have hd_lt := hη_sub h1
      rw [e.left_inv hy_src, e.left_inv hx_src] at hd_lt; exact hball hd_lt
    · refine ⟨min (adaptedChartChi n x₀ x / 2) ((adaptedChartChi n x₀ x / 2) * min 1 ε₀),
        lt_min (half_pos hχ_pos) (mul_pos (half_pos hχ_pos) (lt_min zero_lt_one hε₀)),
        fun y hy ↦ ?_⟩
      have hcone := (le_max_right _ _).trans_lt hy
      have habs : |adaptedChartChi n x₀ x - adaptedChartChi n x₀ y| < adaptedChartChi n x₀ x / 2 :=
        (le_add_of_nonneg_right (mul_nonneg (le_min hχ_pos.le (adaptedChartChi_nonneg n x₀ y))
          (le_min zero_le_one dist_nonneg))).trans_lt (hcone.trans_le (min_le_left _ _))
      have hmin_ge : adaptedChartChi n x₀ x / 2 ≤
          min (adaptedChartChi n x₀ x) (adaptedChartChi n x₀ y) :=
        le_min (by linarith) (by linarith [(abs_lt.mp habs).2])
      have hmin_lt : min 1 (dist x y) < min 1 ε₀ :=
        lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_right hmin_ge
          (le_min zero_le_one dist_nonneg)).trans_lt
          ((le_add_of_nonneg_left (abs_nonneg _)).trans_lt (hcone.trans_le (min_le_right _ _))))
          (half_pos hχ_pos).le
      have hd_lt : dist y x < ε₀ := by
        rw [dist_comm]
        rcases le_or_gt 1 (dist x y) with h1 | hd
        · rw [min_eq_left h1] at hmin_lt; exact False.elim (not_lt.mpr (min_le_left 1 ε₀) hmin_lt)
        · rw [min_eq_right hd.le] at hmin_lt; exact hmin_lt.trans_le (min_le_right 1 ε₀)
      exact hball hd_lt
  · intro H; rw [Metric.isOpen_iff]; intro x hx
    obtain ⟨ε, hε, hball⟩ := H x hx
    obtain ⟨δ₁, hδ₁, hΨ⟩ := Metric.continuousAt_iff.mp
      (continuous_adaptedChartPsi n x₀).continuousAt (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hχ⟩ := Metric.continuousAt_iff.mp
      (continuous_adaptedChartChi n x₀).continuousAt (ε / 3) (by linarith)
    let C : ℝ := adaptedChartChi n x₀ x + 1
    have hC_pos : 0 < C := by linarith [adaptedChartChi_nonneg n x₀ x]
    refine ⟨min δ₁ (min δ₂ ((ε / 3) / C)),
      lt_min hδ₁ (lt_min hδ₂ (div_pos (by linarith) hC_pos)), fun y hy ↦ hball y ?_⟩
    have hy₃ : dist y x < (ε / 3) / C := hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hΨ_lt : ‖adaptedChartPsi n x₀ x - adaptedChartPsi n x₀ y‖ < ε := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact (hΨ (hy.trans_le (min_le_left _ _))).trans (half_lt_self hε)
    have hχ_lt : |adaptedChartChi n x₀ x - adaptedChartChi n x₀ y| < ε / 3 := by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact hχ (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hprod_lt :
        min (adaptedChartChi n x₀ x) (adaptedChartChi n x₀ y) * min 1 (dist x y) < ε / 3 := by
      have hmul : min (adaptedChartChi n x₀ x) (adaptedChartChi n x₀ y) * min 1 (dist x y) ≤
          C * dist y x :=
        mul_le_mul ((min_le_left _ _).trans (by dsimp [C]; linarith))
          (by rw [dist_comm]; exact min_le_right 1 _) (le_min zero_le_one dist_nonneg) hC_pos.le
      exact hmul.trans_lt (by rwa [lt_div_iff₀' hC_pos] at hy₃)
    exact max_lt hΨ_lt (by linarith)

/-- Compatible adapted chart `MetricSpace` on $M$ around $x_0$ matching the ambient topology. -/
@[instance_reducible] noncomputable def adaptedMetricSpace (x₀ : M) : MetricSpace M :=
  MetricSpace.ofDistTopology (adaptedDist n x₀) (adaptedDist_self n x₀) (adaptedDist_comm n x₀)
    (adaptedDist_triangle n x₀) (isOpen_iff_adaptedDist n x₀) (eq_of_adaptedDist_eq_zero n x₀)

/-- The distance function of `adaptedMetricSpace` is `adaptedDist`. -/
theorem dist_adaptedMetricSpace (x₀ : M) :
    @Dist.dist M (adaptedMetricSpace n x₀).toDist = adaptedDist n x₀ := rfl

/-- Open balls at $x_0$ in `adaptedMetricSpace` coincide definitionally with `adaptedBall`. -/
theorem ball_adaptedMetricSpace (x₀ : M) (r : ℝ) :
    @Metric.ball M (adaptedMetricSpace n x₀).toPseudoMetricSpace x₀ r = adaptedBall n x₀ r := rfl

/-- Every adapted open ball `adaptedBall` is open in the ambient topology of $M$. -/
theorem isOpen_adaptedBall (x₀ : M) (r : ℝ) : IsOpen (adaptedBall n x₀ r) :=
  @Metric.isOpen_ball M (adaptedMetricSpace n x₀).toPseudoMetricSpace x₀ r

/-- The topology of `adaptedMetricSpace` coincides definitionally with that of $M$. -/
theorem toTopologicalSpace_adaptedMetricSpace (x₀ : M) :
    (adaptedMetricSpace n x₀).toUniformSpace.toTopologicalSpace =
      ‹MetricSpace M›.toUniformSpace.toTopologicalSpace := rfl

/-- For $r \le \nu_0$, `adaptedBall n x₀ r` equals `e.symm '' Metric.ball (e x₀) r`. -/
theorem adaptedBall_eq_chart_symm_ball (x₀ : M) {r : ℝ} (hr : r ≤ adaptedChartRadius n x₀) :
    adaptedBall n x₀ r = (chartAt Euc x₀).symm '' Metric.ball (chartAt Euc x₀ x₀) r := by
  let e := chartAt Euc x₀; let ν₀ := adaptedChartRadius n x₀
  have hν := adaptedChartRadius_pos n x₀; have hx₀_src := mem_chart_source Euc x₀
  have hΨ₀ : adaptedChartPsi n x₀ x₀ = 0 := by
    simpa using adaptedChartPsi_of_norm_le n x₀ hx₀_src
      (by simpa using mul_nonneg zero_le_two hν.le)
  have hχ₀ : adaptedChartChi n x₀ x₀ = 0 :=
    adaptedChartChi_eq_zero_of_norm_le n x₀ hx₀_src (by simpa using hν.le)
  ext y; constructor
  · intro hy; dsimp [adaptedBall, adaptedDist] at hy
    rw [hΨ₀, sub_zero, hχ₀, sub_zero, min_eq_right (adaptedChartChi_nonneg n x₀ y), zero_mul,
      add_zero, abs_of_nonneg (adaptedChartChi_nonneg n x₀ y)] at hy
    have hχy_lt : adaptedChartChi n x₀ y < 2 * ν₀ :=
      ((le_max_right _ _).trans_lt hy).trans_le (by linarith)
    have hy_src := mem_chart_source_of_adaptedChartChi_lt n x₀ hχy_lt
    have h1 := (le_max_left _ _).trans_lt hy
    rw [adaptedChartPsi_of_norm_le n x₀ hy_src
      (norm_chart_sub_le_of_adaptedChartChi_lt n x₀ hχy_lt)] at h1
    exact ⟨e y, Metric.mem_ball.mpr (by rwa [dist_eq_norm]), e.left_inv hy_src⟩
  · rintro ⟨w, hw, rfl⟩
    have hw_tgt := closedBall_subset_chart_target n x₀ (s := ν₀) (by linarith)
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr hw))
    have hy_src := e.map_target hw_tgt
    have hnorm_lt : ‖e (e.symm w) - e x₀‖ < r := by
      rw [e.right_inv hw_tgt, ← dist_eq_norm]; exact Metric.mem_ball.mp hw
    dsimp [adaptedBall, adaptedDist]
    rw [hΨ₀, sub_zero, hχ₀, adaptedChartChi_eq_zero_of_norm_le n x₀ hy_src (hnorm_lt.le.trans hr),
      sub_self, abs_zero, min_self, zero_mul, add_zero,
      adaptedChartPsi_of_norm_le n x₀ hy_src (hnorm_lt.le.trans (hr.trans (by linarith)))]
    exact max_lt hnorm_lt ((norm_nonneg _).trans_lt hnorm_lt)

private lemma ball_subset_chart_target_of_le (x₀ : M) {r : ℝ} (hr : r ≤ adaptedChartRadius n x₀) :
    Metric.ball (chartAt Euc x₀ x₀) r ⊆ (chartAt Euc x₀).target :=
  Metric.ball_subset_closedBall.trans (closedBall_subset_chart_target n x₀
    (hr.trans (by linarith [adaptedChartRadius_pos n x₀])))

/-- Every point of `adaptedBall n x₀ r` ($r \le \nu_0$) lies in `(chartAt _ x₀).source`. -/
lemma mem_chart_source_of_mem_adaptedBall (x₀ : M) {r : ℝ} (hr : r ≤ adaptedChartRadius n x₀)
    {y : M} (hy : y ∈ adaptedBall n x₀ r) : y ∈ (chartAt Euc x₀).source := by
  rcases adaptedBall_eq_chart_symm_ball n x₀ hr ▸ hy with ⟨w, hw, rfl⟩
  exact (chartAt Euc x₀).map_target (ball_subset_chart_target_of_le n x₀ hr hw)

private lemma norm_chart_sub_lt_of_mem_adaptedBall (x₀ : M) {r : ℝ}
    (hr : r ≤ adaptedChartRadius n x₀) {y : M} (hy : y ∈ adaptedBall n x₀ r) :
    ‖chartAt Euc x₀ y - chartAt Euc x₀ x₀‖ < r := by
  rcases adaptedBall_eq_chart_symm_ball n x₀ hr ▸ hy with ⟨w, hw, rfl⟩
  rwa [(chartAt Euc x₀).right_inv (ball_subset_chart_target_of_le n x₀ hr hw), ← dist_eq_norm,
    ← Metric.mem_ball]

/-- On `adaptedBall n x₀ r` ($r \le \nu_0$), `adaptedDist` equals Euclidean chart distance. -/
theorem adaptedDist_eq_dist_chartAt_of_mem_adaptedBall (x₀ : M) {r : ℝ}
    (hr : r ≤ adaptedChartRadius n x₀) {x y : M}
    (hx : x ∈ adaptedBall n x₀ r) (hy : y ∈ adaptedBall n x₀ r) :
    adaptedDist n x₀ x y = dist (chartAt Euc x₀ x) (chartAt Euc x₀ y) := by
  have hν := adaptedChartRadius_pos n x₀
  have hnx := (norm_chart_sub_lt_of_mem_adaptedBall n x₀ hr hx).le.trans hr
  have hny := (norm_chart_sub_lt_of_mem_adaptedBall n x₀ hr hy).le.trans hr
  have hx_src := mem_chart_source_of_mem_adaptedBall n x₀ hr hx
  have hy_src := mem_chart_source_of_mem_adaptedBall n x₀ hr hy
  dsimp [adaptedDist]
  rw [adaptedChartPsi_of_norm_le n x₀ hx_src (hnx.trans (by linarith)),
    adaptedChartPsi_of_norm_le n x₀ hy_src (hny.trans (by linarith)),
    adaptedChartChi_eq_zero_of_norm_le n x₀ hx_src hnx,
    adaptedChartChi_eq_zero_of_norm_le n x₀ hy_src hny, sub_self, abs_zero, min_self, zero_mul,
    add_zero, sub_sub_sub_cancel_right, ← dist_eq_norm, max_eq_left dist_nonneg]

private lemma add_mem_chart_ball (x₀ : M) {r : ℝ} (z : Metric.ball (0 : Euc) r) :
    chartAt Euc x₀ x₀ + z.val ∈ Metric.ball (chartAt Euc x₀ x₀) r := by
  simpa [Metric.mem_ball, dist_self_add_left] using mem_ball_zero_iff.mp z.property

/-- Centered chart map from `adaptedBall n x₀ r` ($r \le \nu_0$) into $B(0, r)$. -/
noncomputable def adaptedBallToFun (x₀ : M) {r : ℝ} (hr : r ≤ adaptedChartRadius n x₀)
    (y : ↥(adaptedBall n x₀ r)) : Metric.ball (0 : Euc) r :=
  ⟨chartAt Euc x₀ y.val - chartAt Euc x₀ x₀,
    by exact mem_ball_zero_iff.mpr (norm_chart_sub_lt_of_mem_adaptedBall n x₀ hr y.property)⟩

/-- Centered inverse chart map from $B(0, r)$ into `adaptedBall n x₀ r` ($r \le \nu_0$). -/
noncomputable def adaptedBallInvFun (x₀ : M) {r : ℝ} (hr : r ≤ adaptedChartRadius n x₀)
    (z : Metric.ball (0 : Euc) r) : ↥(adaptedBall n x₀ r) := ⟨(chartAt Euc x₀).symm
  (chartAt Euc x₀ x₀ + z.val), by exact (adaptedBall_eq_chart_symm_ball n x₀ hr).symm ▸
    ⟨chartAt Euc x₀ x₀ + z.val, add_mem_chart_ball n x₀ z, rfl⟩⟩

/-- Centered homeomorphism from `adaptedBall n x₀ r` ($r \le \nu_0$) onto $B(0, r)$. -/
noncomputable def adaptedBallHomeomorph (x₀ : M) {r : ℝ} (hr : r ≤ adaptedChartRadius n x₀) :
    ↥(adaptedBall n x₀ r) ≃ₜ Metric.ball (0 : Euc) r where
  toFun := adaptedBallToFun n x₀ hr
  invFun := adaptedBallInvFun n x₀ hr
  left_inv y := Subtype.ext (by
    dsimp only [adaptedBallToFun, adaptedBallInvFun]; rw [add_sub_cancel]
    exact (chartAt Euc x₀).left_inv (mem_chart_source_of_mem_adaptedBall n x₀ hr y.property))
  right_inv z := Subtype.ext (by
    dsimp only [adaptedBallToFun, adaptedBallInvFun]
    rw [(chartAt Euc x₀).right_inv
      (ball_subset_chart_target_of_le n x₀ hr (add_mem_chart_ball n x₀ z)), add_sub_cancel_left])
  continuous_toFun := by
    exact (((chartAt Euc x₀).continuousOn.comp_continuous continuous_subtypeVal
      fun y ↦
        mem_chart_source_of_mem_adaptedBall n x₀ hr y.property).sub continuous_const).subtype_mk _
  continuous_invFun := by
    exact (((chartAt Euc x₀).continuousOn_symm.comp_continuous (continuous_const.add
      continuous_subtypeVal) fun z ↦ ball_subset_chart_target_of_le n x₀ hr
        (add_mem_chart_ball n x₀ z)).subtype_mk _)

@[simp, grind =] lemma coe_adaptedBallHomeomorph_apply (x₀ : M) {r : ℝ}
    (hr : r ≤ adaptedChartRadius n x₀) (y : ↥(adaptedBall n x₀ r)) :
    ((adaptedBallHomeomorph n x₀ hr y) : Euc) = chartAt Euc x₀ y.val - chartAt Euc x₀ x₀ := rfl

@[simp, grind =] theorem coe_adaptedBallHomeomorph_symm_apply (x₀ : M) {r : ℝ}
    (hr : r ≤ adaptedChartRadius n x₀) (z : Metric.ball (0 : Euc) r) :
    (((adaptedBallHomeomorph n x₀ hr).symm z) : M) =
      (chartAt Euc x₀).symm (chartAt Euc x₀ x₀ + z.val) := rfl

/-- For $0 < r \le \nu_0$, `adaptedBallHomeomorph` maps $x_0$ to $0 \in B(0, r)$. -/
@[simp, grind =] theorem adaptedBallHomeomorph_basepoint (x₀ : M) {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ adaptedChartRadius n x₀) : adaptedBallHomeomorph n x₀ hr
      ⟨x₀, mem_adaptedBall_self n x₀ hr₀⟩ = ⟨0, Metric.mem_ball_self hr₀⟩ :=
  Subtype.ext (by simp [coe_adaptedBallHomeomorph_apply])

/-- `adaptedBallHomeomorph` preserves distances between `adaptedDist` and Euclidean distance. -/
theorem dist_adaptedBallHomeomorph (x₀ : M) {r : ℝ} (hr : r ≤ adaptedChartRadius n x₀)
    (x y : ↥(adaptedBall n x₀ r)) : dist (adaptedBallHomeomorph n x₀ hr x)
      (adaptedBallHomeomorph n x₀ hr y) = adaptedDist n x₀ x.val y.val := by
  rw [Subtype.dist_eq, coe_adaptedBallHomeomorph_apply, coe_adaptedBallHomeomorph_apply,
    dist_sub_right, adaptedDist_eq_dist_chartAt_of_mem_adaptedBall n x₀ hr x.property y.property]

/-- Isometric equivalence from `adaptedBall n x₀ r` ($r \le \nu_0$) onto $B(0, r)$. -/
noncomputable def adaptedBallIsometryEquiv (x₀ : M) {r : ℝ} (hr : r ≤ adaptedChartRadius n x₀) :
    @IsometryEquiv ↥(adaptedBall n x₀ r) (Metric.ball (0 : Euc) r) (@instPseudoEMetricSpaceSubtype
      M _ (adaptedMetricSpace n x₀).toEMetricSpace.toPseudoEMetricSpace) inferInstance :=
  @IsometryEquiv.mk _ _ (@instPseudoEMetricSpaceSubtype M _
    (adaptedMetricSpace n x₀).toEMetricSpace.toPseudoEMetricSpace) inferInstance
    (adaptedBallHomeomorph n x₀ hr).toEquiv fun x y ↦ by
      rw [edist_dist, @edist_dist _ (@Subtype.pseudoMetricSpace M
        (adaptedMetricSpace n x₀).toPseudoMetricSpace _)]
      exact congrArg ENNReal.ofReal (dist_adaptedBallHomeomorph n x₀ hr x y)

@[simp, grind =] theorem coe_adaptedBallIsometryEquiv_apply (x₀ : M) {r : ℝ}
    (hr : r ≤ adaptedChartRadius n x₀) (y : ↥(adaptedBall n x₀ r)) :
    ((adaptedBallIsometryEquiv n x₀ hr y) : Euc) = chartAt Euc x₀ y.val - chartAt Euc x₀ x₀ := rfl

/-- Coercing `(adaptedBallIsometryEquiv n x₀ hr).symm` to $M$ evaluates $e^{-1}(e(x_0) + z)$. -/
theorem coe_adaptedBallIsometryEquiv_symm_apply (x₀ : M) {r : ℝ} (hr : r ≤ adaptedChartRadius n x₀)
    (z : Metric.ball (0 : Euc) r) : (@IsometryEquiv.symm _ _ (@instPseudoEMetricSpaceSubtype M _
      (adaptedMetricSpace n x₀).toEMetricSpace.toPseudoEMetricSpace) inferInstance
      (adaptedBallIsometryEquiv n x₀ hr) z : M) =
        (chartAt Euc x₀).symm (chartAt Euc x₀ x₀ + z.val) :=
  rfl

/-- For $0 < r \le \nu_0$, `adaptedBallIsometryEquiv` maps $x_0$ to $0 \in B(0, r)$. -/
@[simp, grind =] theorem adaptedBallIsometryEquiv_basepoint (x₀ : M) {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ adaptedChartRadius n x₀) : adaptedBallIsometryEquiv n x₀ hr
      ⟨x₀, mem_adaptedBall_self n x₀ hr₀⟩ = ⟨0, Metric.mem_ball_self hr₀⟩ :=
  Subtype.ext (by simp [coe_adaptedBallIsometryEquiv_apply])

end AdaptedChartMetric
section MetrizableAdaptedChartMetric
variable (n : ℕ) {M : Type*} [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
local notation "Euc" => EuclideanSpace ℝ (Fin n)

/-- Compatible Euclidean-ball `MetricSpace` on a metrizable $n$-manifold $M$ around $x_0 \in M$. -/
@[instance_reducible] noncomputable def metrizableAdaptedMetricSpace (x₀ : M) : MetricSpace M :=
  @adaptedMetricSpace n M (TopologicalSpace.metrizableSpaceMetric M) inferInstance x₀

/-- The topology of `metrizableAdaptedMetricSpace` coincides definitionally with that of $M$. -/
theorem toTopologicalSpace_metrizableAdaptedMetricSpace (x₀ : M) :
    (metrizableAdaptedMetricSpace n x₀).toUniformSpace.toTopologicalSpace = ‹TopologicalSpace M› :=
  rfl

/-- Open-ball isometry onto $B(0, r)$ ($r \le \nu_0$) for `metrizableAdaptedMetricSpace`. -/
noncomputable def metrizableAdaptedBallIsometryEquiv (x₀ : M) {r : ℝ}
    (hr : r ≤ adaptedChartRadius n x₀) :
    @IsometryEquiv ↥(@Metric.ball M (metrizableAdaptedMetricSpace n x₀).toPseudoMetricSpace x₀ r)
      (Metric.ball (0 : Euc) r) (@instPseudoEMetricSpaceSubtype M _
        (metrizableAdaptedMetricSpace n x₀).toEMetricSpace.toPseudoEMetricSpace) inferInstance :=
  @adaptedBallIsometryEquiv n M (TopologicalSpace.metrizableSpaceMetric M) inferInstance x₀ r hr

@[simp, grind =] theorem coe_metrizableAdaptedBallIsometryEquiv_apply (x₀ : M) {r : ℝ}
    (hr : r ≤ adaptedChartRadius n x₀)
    (y : ↥(@Metric.ball M (metrizableAdaptedMetricSpace n x₀).toPseudoMetricSpace x₀ r)) :
    (metrizableAdaptedBallIsometryEquiv n x₀ hr y : Euc) =
      chartAt Euc x₀ y.val - chartAt Euc x₀ x₀ := rfl

/-- Coercing `(metrizableAdaptedBallIsometryEquiv n x₀ hr).symm` gives $e^{-1}(e(x_0) + z)$. -/
theorem coe_metrizableAdaptedBallIsometryEquiv_symm_apply (x₀ : M) {r : ℝ}
    (hr : r ≤ adaptedChartRadius n x₀) (z : Metric.ball (0 : Euc) r) : (@IsometryEquiv.symm _ _
      (@instPseudoEMetricSpaceSubtype M _
        (metrizableAdaptedMetricSpace n x₀).toEMetricSpace.toPseudoEMetricSpace) inferInstance
      (metrizableAdaptedBallIsometryEquiv n x₀ hr) z : M) =
      (chartAt Euc x₀).symm (chartAt Euc x₀ x₀ + z.val) := rfl

/-- For $0 < r \le \nu_0$, `metrizableAdaptedBallIsometryEquiv` maps $x_0$ to $0 \in B(0, r)$. -/
@[simp, grind =] theorem metrizableAdaptedBallIsometryEquiv_basepoint (x₀ : M) {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ adaptedChartRadius n x₀) : metrizableAdaptedBallIsometryEquiv n x₀ hr
      ⟨x₀, @Metric.mem_ball_self M (metrizableAdaptedMetricSpace n x₀).toPseudoMetricSpace x₀ r
        hr₀⟩ = ⟨0, Metric.mem_ball_self hr₀⟩ :=
  Subtype.ext (by simp [coe_metrizableAdaptedBallIsometryEquiv_apply])

end MetrizableAdaptedChartMetric
section CompactAdaptedChartMetric
variable (n : ℕ) {M : Type*} [MetricSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- On compact $M$, `adaptedMetricSpace` induces the exact ambient `UniformSpace` structure. -/
theorem toUniformSpace_adaptedMetricSpace_of_compactSpace (x₀ : M) :
    (adaptedMetricSpace n x₀).toUniformSpace = ‹MetricSpace M›.toUniformSpace :=
  unique_uniformity_of_compact rfl rfl

/-- Uniform continuity of `adaptedDist` with respect to the ambient metric on compact $M$. -/
theorem exists_adaptedDist_lt_of_compactSpace (x₀ : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : M, dist x y < δ → adaptedDist n x₀ x y < ε :=
  exists_dist_lt_of_toUniformSpace_eq ‹MetricSpace M› (adaptedMetricSpace n x₀)
    (toUniformSpace_adaptedMetricSpace_of_compactSpace n x₀).symm hε

/-- Uniform continuity of the ambient metric with respect to `adaptedDist` on compact $M$. -/
theorem exists_dist_lt_of_adaptedDist_lt_of_compactSpace (x₀ : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : M, adaptedDist n x₀ x y < δ → dist x y < ε :=
  exists_dist_lt_of_toUniformSpace_eq (adaptedMetricSpace n x₀) ‹MetricSpace M›
    (toUniformSpace_adaptedMetricSpace_of_compactSpace n x₀) hε

end CompactAdaptedChartMetric

/-- One-field type wrapper equipping $M$ with `adaptedMetricSpace` centered at $x_0 \in M$. -/
@[ext] structure WithChartBallMetric (n : ℕ) {M : Type*} (x₀ : M) where
  /-- The underlying point of $M$. -/
  val : M

namespace WithChartBallMetric
section Basic
/-- The distinguished basepoint $x_0$ viewed in `WithChartBallMetric`. -/
def basepoint (n : ℕ) {M : Type*} (x₀ : M) : WithChartBallMetric n x₀ := ⟨x₀⟩

lemma basepoint_def (n : ℕ) {M : Type*} (x₀ : M) : basepoint n x₀ = ⟨x₀⟩ := rfl

@[simp, grind =] theorem val_basepoint (n : ℕ) {M : Type*} (x₀ : M) : (basepoint n x₀).val = x₀ :=
  rfl

/-- Canonical bijection between $M$ and `WithChartBallMetric`. -/
def equiv (n : ℕ) {M : Type*} (x₀ : M) : M ≃ WithChartBallMetric n x₀ :=
  ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem val_equiv_apply (n : ℕ) {M : Type*} (x₀ x : M) : (equiv n x₀ x).val = x :=
  rfl

@[simp, grind =] theorem equiv_symm_apply (n : ℕ) {M : Type*} (x₀ : M)
    (x : WithChartBallMetric n x₀) : (equiv n x₀).symm x = x.val := rfl

end Basic
section MetricAndBalls
variable (n : ℕ) {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
local notation "Euc" => EuclideanSpace ℝ (Fin n)

/-- Canonical `MetricSpace` on `WithChartBallMetric` induced from `adaptedMetricSpace`. -/
noncomputable instance instMetricSpace (x₀ : M) : MetricSpace (WithChartBallMetric n x₀) :=
  MetricSpace.induced val (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h) (adaptedMetricSpace n x₀)

@[simp, grind =] theorem dist_eq (x₀ : M) (x y : WithChartBallMetric n x₀) :
    dist x y = adaptedDist n x₀ x.val y.val := rfl

/-- Membership in `Metric.ball` around `basepoint` coincides with `adaptedBall`. -/
theorem mem_ball_basepoint_iff (x₀ : M) {r : ℝ} (y : WithChartBallMetric n x₀) :
    y ∈ Metric.ball (basepoint n x₀) r ↔ y.val ∈ adaptedBall n x₀ r := Iff.rfl

/-- Canonical homeomorphism $M \simeq_{\mathrm{top}} \mathrm{WithChartBallMetric}\;n\;x_0$. -/
def homeomorph (x₀ : M) : M ≃ₜ WithChartBallMetric n x₀ :=
  ⟨equiv n x₀, continuous_induced_rng.mpr continuous_id, continuous_induced_dom⟩

@[simp, grind =] theorem val_homeomorph_apply (x₀ x : M) : (homeomorph n x₀ x).val = x := rfl

@[simp, grind =] theorem homeomorph_symm_apply (x₀ : M) (x : WithChartBallMetric n x₀) :
    (homeomorph n x₀).symm x = x.val := rfl

@[simp, grind =] theorem homeomorph_basepoint (x₀ : M) : homeomorph n x₀ x₀ = basepoint n x₀ := rfl

/-- `WithChartBallMetric` inherits its topological $n$-manifold structure from $M$. -/
noncomputable instance instChartedSpace (x₀ : M) : ChartedSpace Euc (WithChartBallMetric n x₀) :=
  (homeomorph n x₀).chartedSpace

/-- `WithChartBallMetric` inherits nontriviality from $M$. -/
instance instNontrivial [Nontrivial M] (x₀ : M) : Nontrivial (WithChartBallMetric n x₀) :=
  (equiv n x₀).symm.nontrivial

/-- `WithChartBallMetric` inherits connectedness from $M$. -/
instance instConnectedSpace [ConnectedSpace M] (x₀ : M) :
    ConnectedSpace (WithChartBallMetric n x₀) :=
  (homeomorph n x₀).surjective.connectedSpace (homeomorph n x₀).continuous

/-- Open-ball isometry from `Metric.ball (basepoint n x₀) r` ($r \le \nu_0$) onto $B(0, r)$. -/
noncomputable def ballIsometryEquiv (x₀ : M) {r : ℝ} (hr : r ≤ adaptedChartRadius n x₀) :
    Metric.ball (basepoint n x₀) r ≃ᵢ Metric.ball (0 : Euc) r where
  toFun y := adaptedBallHomeomorph n x₀ hr ⟨y.val.val, y.property⟩
  invFun z := ⟨⟨((adaptedBallHomeomorph n x₀ hr).symm z).val⟩,
    ((adaptedBallHomeomorph n x₀ hr).symm z).property⟩
  left_inv y := Subtype.ext (by
    rcases y with ⟨⟨y⟩, hy⟩
    exact congrArg mk (congrArg Subtype.val ((adaptedBallHomeomorph n x₀ hr).left_inv ⟨y, hy⟩)))
  right_inv z := (adaptedBallHomeomorph n x₀ hr).right_inv z
  isometry_toFun x y := by
    rw [edist_dist, edist_dist]
    exact congrArg ENNReal.ofReal
      (dist_adaptedBallHomeomorph n x₀ hr ⟨x.val.val, x.property⟩ ⟨y.val.val, y.property⟩)

@[simp, grind =] lemma coe_ballIsometryEquiv_apply (x₀ : M) {r : ℝ}
    (hr : r ≤ adaptedChartRadius n x₀) (y : Metric.ball (basepoint n x₀) r) :
    ((ballIsometryEquiv n x₀ hr y) : Euc) = chartAt Euc x₀ y.val.val - chartAt Euc x₀ x₀ := rfl

@[simp, grind =] theorem val_coe_ballIsometryEquiv_symm_apply (x₀ : M) {r : ℝ}
    (hr : r ≤ adaptedChartRadius n x₀) (z : Metric.ball (0 : Euc) r) :
    (((ballIsometryEquiv n x₀ hr).symm z) : WithChartBallMetric n x₀).val =
      (chartAt Euc x₀).symm (chartAt Euc x₀ x₀ + z.val) := rfl

/-- For $0 < r \le \nu_0$, `ballIsometryEquiv` sends `basepoint` to $0 \in B(0, r)$. -/
@[simp, grind =] lemma ballIsometryEquiv_basepoint (x₀ : M) {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ adaptedChartRadius n x₀) : ballIsometryEquiv n x₀ hr
      ⟨basepoint n x₀, Metric.mem_ball_self hr₀⟩ = ⟨0, Metric.mem_ball_self hr₀⟩ :=
  Subtype.ext (by simp [coe_ballIsometryEquiv_apply])

/-- Canonical homeomorphism from `Metric.ball (basepoint n x₀) r` ($r \le \nu_0$) onto $B(0, r)$. -/
noncomputable def ballHomeomorph (x₀ : M) {r : ℝ} (hr : r ≤ adaptedChartRadius n x₀) :
    Metric.ball (basepoint n x₀) r ≃ₜ Metric.ball (0 : Euc) r :=
  (ballIsometryEquiv n x₀ hr).toHomeomorph

lemma ballHomeomorph_def (x₀ : M) {r : ℝ} (hr : r ≤ adaptedChartRadius n x₀) :
    ballHomeomorph n x₀ hr = (ballIsometryEquiv n x₀ hr).toHomeomorph := rfl

@[simp, grind =] theorem coe_ballHomeomorph_apply (x₀ : M) {r : ℝ}
    (hr : r ≤ adaptedChartRadius n x₀) (y : Metric.ball (basepoint n x₀) r) :
    ((ballHomeomorph n x₀ hr y) : Euc) = chartAt Euc x₀ y.val.val - chartAt Euc x₀ x₀ := rfl

@[simp, grind =] theorem val_coe_ballHomeomorph_symm_apply (x₀ : M) {r : ℝ}
    (hr : r ≤ adaptedChartRadius n x₀) (z : Metric.ball (0 : Euc) r) :
    (((ballHomeomorph n x₀ hr).symm z) : WithChartBallMetric n x₀).val =
      (chartAt Euc x₀).symm (chartAt Euc x₀ x₀ + z.val) := rfl

/-- For $0 < r \le \nu_0$, `ballHomeomorph` sends `basepoint` to $0 \in B(0, r)$. -/
@[simp, grind =] theorem ballHomeomorph_basepoint (x₀ : M) {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ adaptedChartRadius n x₀) : ballHomeomorph n x₀ hr
      ⟨basepoint n x₀, Metric.mem_ball_self hr₀⟩ = ⟨0, Metric.mem_ball_self hr₀⟩ :=
  ballIsometryEquiv_basepoint n x₀ hr₀ hr

/-- Centered radial homeomorphism `Metric.ball (basepoint n x₀) r ≃ₜ ℝ^n` ($0 < r \le \nu_0$). -/
noncomputable def ballEuclideanHomeomorph (x₀ : M) {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ adaptedChartRadius n x₀) : Metric.ball (basepoint n x₀) r ≃ₜ Euc where
  toFun y := (r / (r - ‖(ballHomeomorph n x₀ hr y).val‖)) • (ballHomeomorph n x₀ hr y).val
  invFun z := (ballHomeomorph n x₀ hr).symm ⟨(r / (r + ‖z‖)) • z, by
    have hden := add_pos_of_pos_of_nonneg hr₀ (norm_nonneg z)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (div_pos hr₀ hden).le,
      div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg z]⟩
  left_inv y := by
    apply (ballHomeomorph n x₀ hr).injective
    rw [Homeomorph.apply_symm_apply]; ext1; dsimp only
    set u : Euc := (ballHomeomorph n x₀ hr y).val
    have hsub : 0 < r - ‖u‖ :=
      sub_pos.mpr (mem_ball_zero_iff.mp (ballHomeomorph n x₀ hr y).property)
    rw [norm_smul, Real.norm_of_nonneg (div_pos hr₀ hsub).le, div_mul_eq_mul_div, smul_smul]
    have hsc := radial_scalar_cancel hr₀.ne' (b := -‖u‖) (by linarith)
    rw [← sub_eq_add_neg, mul_neg, neg_div, sub_neg_eq_add] at hsc
    rw [hsc, one_smul]
  right_inv z := by
    dsimp only; rw [Homeomorph.apply_symm_apply]
    have hden : 0 < r + ‖z‖ := by linarith [norm_nonneg z]
    rw [norm_smul, Real.norm_of_nonneg (div_pos hr₀ hden).le, div_mul_eq_mul_div, smul_smul,
      radial_scalar_cancel hr₀.ne' hden.ne', one_smul]
  continuous_toFun := by
    have hcont : Continuous fun y : Metric.ball (basepoint n x₀) r ↦
        (ballHomeomorph n x₀ hr y).val :=
      continuous_subtypeVal.comp (ballHomeomorph n x₀ hr).continuous
    refine (continuous_const.div (continuous_const.sub (continuous_norm.comp hcont))
      fun y ↦ sub_ne_zero.mpr (ne_of_gt ?_)).smul hcont
    simpa using (ballHomeomorph n x₀ hr y).property
  continuous_invFun := by
    exact (ballHomeomorph n x₀ hr).symm.continuous.comp (((continuous_const.div
      (continuous_const.add continuous_norm) fun z ↦
        (add_pos_of_pos_of_nonneg hr₀ (norm_nonneg z)).ne').smul continuous_id).subtype_mk _)

/-- Explicit function-level unfolding of `ballEuclideanHomeomorph`. -/
theorem ballEuclideanHomeomorph_def (x₀ : M) {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ adaptedChartRadius n x₀) : ⇑(ballEuclideanHomeomorph n x₀ hr₀ hr) =
      fun y ↦ (r / (r - ‖(ballHomeomorph n x₀ hr y).val‖)) • (ballHomeomorph n x₀ hr y).val := rfl

@[simp, grind =] theorem ballEuclideanHomeomorph_apply (x₀ : M) {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ adaptedChartRadius n x₀) (y : Metric.ball (basepoint n x₀) r) :
    ballEuclideanHomeomorph n x₀ hr₀ hr y =
      (r / (r - ‖chartAt Euc x₀ y.val.val - chartAt Euc x₀ x₀‖)) •
        (chartAt Euc x₀ y.val.val - chartAt Euc x₀ x₀) := rfl

@[simp, grind =] theorem val_coe_ballEuclideanHomeomorph_symm_apply (x₀ : M) {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ adaptedChartRadius n x₀) (z : Euc) :
    (((ballEuclideanHomeomorph n x₀ hr₀ hr).symm z) : WithChartBallMetric n x₀).val =
      (chartAt Euc x₀).symm (chartAt Euc x₀ x₀ + (r / (r + ‖z‖)) • z) := rfl

/-- `ballEuclideanHomeomorph` maps `basepoint` to $0 \in \mathbb{R}^n$. -/
@[grind =] theorem ballEuclideanHomeomorph_basepoint (x₀ : M) {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ adaptedChartRadius n x₀) :
    ballEuclideanHomeomorph n x₀ hr₀ hr ⟨basepoint n x₀, Metric.mem_ball_self hr₀⟩ = 0 := by
  simp only [ballEuclideanHomeomorph_apply, val_basepoint, sub_self, smul_zero]

/-- The inverse of `ballEuclideanHomeomorph` maps $0 \in \mathbb{R}^n$ to `basepoint`. -/
@[grind =] theorem ballEuclideanHomeomorph_symm_zero (x₀ : M) {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ adaptedChartRadius n x₀) :
    (ballEuclideanHomeomorph n x₀ hr₀ hr).symm 0 = ⟨basepoint n x₀, Metric.mem_ball_self hr₀⟩ :=
  (ballEuclideanHomeomorph n x₀ hr₀ hr).symm_apply_eq.mpr
    (ballEuclideanHomeomorph_basepoint n x₀ hr₀ hr).symm

/-- For $0 < r \le \nu_0$, `Metric.ball (basepoint n x₀) r` is path-connected. -/
theorem isPathConnected_ball_basepoint (x₀ : M) {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ adaptedChartRadius n x₀) : IsPathConnected (Metric.ball (basepoint n x₀) r) := by
  have : PathConnectedSpace (Metric.ball (0 : Euc) r) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_ball 0 r).isPathConnected (Metric.nonempty_ball.mpr hr₀))
  exact isPathConnected_iff_pathConnectedSpace.mpr
    ((ballHomeomorph n x₀ hr).symm.surjective.pathConnectedSpace
      (ballHomeomorph n x₀ hr).symm.continuous)

/-- For $0 < r \le \nu_0$, `Metric.ball (basepoint n x₀) r` is connected. -/
theorem isConnected_ball_basepoint (x₀ : M) {r : ℝ} (hr₀ : 0 < r)
    (hr : r ≤ adaptedChartRadius n x₀) : IsConnected (Metric.ball (basepoint n x₀) r) :=
  (isPathConnected_ball_basepoint n x₀ hr₀ hr).isConnected

private lemma norm_ballIsometryEquiv_eq_dist (x₀ : M)
    (y : Metric.ball (basepoint n x₀) (adaptedChartRadius n x₀)) :
    ‖(ballIsometryEquiv n x₀ (le_refl _) y).val‖ = dist y.val (basepoint n x₀) := by
  have hν := adaptedChartRadius_pos n x₀
  have h := (ballIsometryEquiv n x₀ (le_refl _)).isometry.dist_eq y
    ⟨basepoint n x₀, Metric.mem_ball_self hν⟩
  rwa [ballIsometryEquiv_basepoint n x₀ hν (le_refl _), Subtype.dist_eq, Subtype.dist_eq,
    dist_zero_right] at h

private lemma dist_ballIsometryEquiv_symm_basepoint (x₀ : M)
    (z : Metric.ball (0 : Euc) (adaptedChartRadius n x₀)) :
    dist ((ballIsometryEquiv n x₀ (le_refl _)).symm z).val (basepoint n x₀) = ‖z.val‖ := by
  simpa using (norm_ballIsometryEquiv_eq_dist n x₀
    ((ballIsometryEquiv n x₀ (le_refl _)).symm z)).symm

/-- For every $r < \nu_0$, `Metric.closedBall (basepoint n x₀) r` is compact. -/
theorem isCompact_closedBall_basepoint (x₀ : M) {r : ℝ} (hr : r < adaptedChartRadius n x₀) :
    IsCompact (Metric.closedBall (basepoint n x₀) r) := by
  let e := ballIsometryEquiv n x₀ (le_refl _)
  let φ : Metric.closedBall (0 : Euc) r → WithChartBallMetric n x₀ :=
    fun z ↦ (e.symm ⟨z.val, Metric.closedBall_subset_ball hr z.property⟩).val
  have hφ_cont : Continuous φ :=
    continuous_subtypeVal.comp (e.symm.continuous.comp (continuous_subtypeVal.subtype_mk _))
  have hrange : Set.range φ = Metric.closedBall (basepoint n x₀) r := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; rw [Metric.mem_closedBall, dist_ballIsometryEquiv_symm_basepoint n x₀]
      exact mem_closedBall_zero_iff.mp z.property
    · intro hy; have hy_lt := Metric.closedBall_subset_ball hr hy
      have hz : (e ⟨y, hy_lt⟩).val ∈ Metric.closedBall (0 : Euc) r := by
        rw [mem_closedBall_zero_iff, norm_ballIsometryEquiv_eq_dist n x₀ ⟨y, hy_lt⟩]
        exact Metric.mem_closedBall.mp hy
      exact ⟨⟨(e ⟨y, hy_lt⟩).val, hz⟩, congrArg Subtype.val (e.symm_apply_apply ⟨y, hy_lt⟩)⟩
  have : CompactSpace (Metric.closedBall (0 : Euc) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 r)
  exact hrange ▸ isCompact_range hφ_cont

/-- For every $r < \nu_0$, `Metric.sphere (basepoint n x₀) r` is compact. -/
theorem isCompact_sphere_basepoint (x₀ : M) {r : ℝ} (hr : r < adaptedChartRadius n x₀) :
    IsCompact (Metric.sphere (basepoint n x₀) r) :=
  (isCompact_closedBall_basepoint n x₀ hr).of_isClosed_subset Metric.isClosed_sphere
    Metric.sphere_subset_closedBall

/-- For $0 < r < \nu_0$, `closure (Metric.ball (basepoint n x₀) r)` equals `Metric.closedBall`. -/
theorem closure_ball_basepoint (x₀ : M) {r : ℝ} (hr₀ : 0 < r) (hr : r < adaptedChartRadius n x₀) :
    closure (Metric.ball (basepoint n x₀) r) = Metric.closedBall (basepoint n x₀) r := by
  refine Set.Subset.antisymm Metric.closure_ball_subset_closedBall fun y hy ↦
    Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  let e := ballIsometryEquiv n x₀ (le_refl _)
  have hy_lt := Metric.closedBall_subset_ball hr hy
  have hz_cl : (e ⟨y, hy_lt⟩).val ∈ closure (Metric.ball (0 : Euc) r) := by
    rw [closure_ball 0 hr₀.ne', mem_closedBall_zero_iff,
      norm_ballIsometryEquiv_eq_dist n x₀ ⟨y, hy_lt⟩]
    exact Metric.mem_closedBall.mp hy
  obtain ⟨w, hw, hdw⟩ := Metric.mem_closure_iff.mp hz_cl ε hε
  let z := e.symm ⟨w, Metric.ball_subset_ball hr.le hw⟩
  refine ⟨z.val, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_ballIsometryEquiv_symm_basepoint n x₀]; exact mem_ball_zero_iff.mp hw
  · rwa [← Subtype.dist_eq (x := ⟨y, hy_lt⟩) (y := z), ← e.isometry.dist_eq, e.apply_symm_apply,
      Subtype.dist_eq]

/-- For $0 < r < \nu_0$, `frontier (Metric.ball (basepoint n x₀) r)` equals `Metric.sphere`. -/
theorem frontier_ball_basepoint (x₀ : M) {r : ℝ} (hr₀ : 0 < r) (hr : r < adaptedChartRadius n x₀) :
    frontier (Metric.ball (basepoint n x₀) r) = Metric.sphere (basepoint n x₀) r := by
  rw [frontier, closure_ball_basepoint n x₀ hr₀ hr, Metric.isOpen_ball.interior_eq,
    Metric.closedBall_sdiff_ball]

/-- `WithChartBallMetric` inherits compactness from $M$. -/
instance instCompactSpace [CompactSpace M] (x₀ : M) : CompactSpace (WithChartBallMetric n x₀) :=
  (homeomorph n x₀).compactSpace

/-- On a compact metric $n$-manifold $M$, `WithChartBallMetric` is uniformly isomorphic to $M$. -/
def uniformEquiv [CompactSpace M] (x₀ : M) : M ≃ᵤ WithChartBallMetric n x₀ :=
  ⟨equiv n x₀, CompactSpace.uniformContinuous_of_continuous (homeomorph n x₀).continuous,
    CompactSpace.uniformContinuous_of_continuous (homeomorph n x₀).symm.continuous⟩

@[simp, grind =] theorem val_uniformEquiv_apply [CompactSpace M] (x₀ x : M) :
    (uniformEquiv n x₀ x).val = x := rfl

@[simp, grind =] theorem uniformEquiv_symm_apply [CompactSpace M] (x₀ : M)
    (x : WithChartBallMetric n x₀) : (uniformEquiv n x₀).symm x = x.val := rfl

end MetricAndBalls
end WithChartBallMetric
end ChartedSpace

section NontrivialWitnesses
local notation "Euc2" => EuclideanSpace ℝ (Fin 2)

/-- `Nontrivial` witness for `adaptedBall` of radius $\nu_0$ around $0 \in \mathbb{R}^2$. -/
theorem nontrivial_adaptedBall_euclideanTwo :
    Nontrivial ↥(ChartedSpace.adaptedBall 2 (0 : Euc2)
      (ChartedSpace.adaptedChartRadius 2 (0 : Euc2))) := by
  let ν₀ := ChartedSpace.adaptedChartRadius 2 (0 : Euc2)
  have hν : 0 < ν₀ := ChartedSpace.adaptedChartRadius_pos 2 0
  let e := ChartedSpace.adaptedBallHomeomorph 2 (0 : Euc2) (le_refl ν₀)
  refine ⟨e.symm ⟨0, Metric.mem_ball_self hν⟩, e.symm ⟨PiLp.single 2 (0 : Fin 2) (ν₀ / 2), by
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (half_pos hν).le]
    exact half_lt_self hν⟩, fun heq ↦ ?_⟩
  have hval := congrArg (fun z : Metric.ball (0 : Euc2) ν₀ ↦ z.val 0) (e.symm.injective heq)
  simp only [PiLp.zero_apply, PiLp.single_apply, ↓reduceIte] at hval; linarith

/-- Non-tautology witness on $\mathbb{R}^2$: $(2 \nu_0) e_0 \notin B_0(0, \nu_0)$. -/
theorem exists_notMem_adaptedBall_euclideanTwo :
    ∃ y : Euc2, y ∉ ChartedSpace.adaptedBall 2 (0 : Euc2)
      (ChartedSpace.adaptedChartRadius 2 (0 : Euc2)) := by
  let ν₀ := ChartedSpace.adaptedChartRadius 2 (0 : Euc2)
  have hν : 0 < ν₀ := ChartedSpace.adaptedChartRadius_pos 2 0
  refine ⟨PiLp.single 2 (0 : Fin 2) (2 * ν₀), ?_⟩
  rw [ChartedSpace.adaptedBall_eq_chart_symm_ball 2 0 (le_refl ν₀), chartAt_self_eq]
  rintro ⟨w, hw, hw_eq⟩
  simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq] at hw_eq hw
  rw [hw_eq, Metric.mem_ball, dist_zero_right, PiLp.norm_single,
    Real.norm_of_nonneg (by linarith)] at hw; linarith

/-- `Nontrivial` witness for `ChartedSpace.WithChartBallMetric` on $\mathbb{R}^2$ at $0$. -/
theorem nontrivial_withChartBallMetric_euclideanTwo :
    Nontrivial (ChartedSpace.WithChartBallMetric 2 (0 : Euc2)) := inferInstance

/-- Adapted distance from `basepoint` to $(\nu_0 / 2) e_0$ in $(\mathbb{R}^2)_0$ is $\nu_0 / 2$. -/
theorem dist_withChartBallMetric_single_half_radius :
    dist (ChartedSpace.WithChartBallMetric.basepoint 2 (0 : Euc2))
      ⟨PiLp.single 2 (0 : Fin 2) (ChartedSpace.adaptedChartRadius 2 (0 : Euc2) / 2)⟩ =
      ChartedSpace.adaptedChartRadius 2 (0 : Euc2) / 2 := by
  set ν₀ := ChartedSpace.adaptedChartRadius 2 (0 : Euc2)
  have hν : 0 < ν₀ := ChartedSpace.adaptedChartRadius_pos 2 0
  let z : Metric.ball (0 : Euc2) ν₀ := ⟨PiLp.single 2 (0 : Fin 2) (ν₀ / 2), by
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (half_pos hν).le]
    exact half_lt_self hν⟩
  let e := ChartedSpace.WithChartBallMetric.ballIsometryEquiv 2 (0 : Euc2) (le_refl ν₀)
  have hsymm : (e.symm z).val = ⟨PiLp.single 2 (0 : Fin 2) (ν₀ / 2)⟩ :=
    ChartedSpace.WithChartBallMetric.ext (by simp [e, z, chartAt_self_eq])
  have hb : (e.symm ⟨0, Metric.mem_ball_self hν⟩).val =
      ChartedSpace.WithChartBallMetric.basepoint 2 (0 : Euc2) :=
    ChartedSpace.WithChartBallMetric.ext (by simp [e, chartAt_self_eq])
  have hiso := e.symm.isometry.dist_eq ⟨0, Metric.mem_ball_self hν⟩ z
  rw [Subtype.dist_eq, Subtype.dist_eq, hb, hsymm] at hiso
  rw [hiso, dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg (half_pos hν).le]

end NontrivialWitnesses
