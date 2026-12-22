module

public import PaperLib.Analysis.MetricGraph.RealTree

/-!
# Real Trees Encoded by Continuous Functions

This module formalizes Aldous's and Le Gall's real-tree encoding by continuous functions
$f \in C([0, 1], \mathbb{R})$ in canonical namespace `Metric`, bridging directly into
`Metric.IsRealTree` (`PaperLib.Analysis.MetricGraph.RealTree`):

1. **Contour infimum and contour pseudodistance** (`Metric.contourInf`, `Metric.contourDist`):
   for any function $f : \mathbb{R} \to \mathbb{R}$ and $s, t \in \mathbb{R}$,
   `Metric.contourInf f s t := sInf (f '' Set.Icc (min s t) (max s t))` and
   `Metric.contourDist f s t := f s + f t - 2 * contourInf f s t`. When $f$ is continuous on
   $[0, 1]$, we prove attainment of `contourInf`, the three-point ultrametric inequality
   $\min(m_f(s, u), m_f(u, t)) \le m_f(s, t)$, nonnegativity, the triangle inequality, the
   four-point $0$-hyperbolic inequality, positive scaling homogeneity ($c \ge 0$), and additive
   shift invariance.
2. **Contour domain and quotient metric tree** (`Metric.ContourDomain`, `Metric.ContourTree`):
   equipping `[0, 1]` with the contour pseudometric gives `Metric.ContourDomain f hf`, and its
   metric quotient `Metric.ContourTree f hf := SeparationQuotient (ContourDomain f hf)` carries
   a canonical `MetricSpace` structure together with the projection `Metric.contourTreeMk` and
   a continuous $0$-hyperbolic geodesic structure.
3. **Geodesic segments, `IsRealTree` instance, topological corollaries, and witnesses**:
   using intermediate values and last/first level-hitting times on $[0, 1]$ through a minimizer
   attaining `contourInf f s t`, we construct explicit `TauCeti.IsGeodesicSegment` curves between
   any two points of `Metric.ContourTree f hf`, prove `TauCeti.IsGeodesicSpace`,
   `Metric.IsGromovHyperbolicWith 0`, and install `Metric.instIsRealTreeContourTree`. Immediate
   corollaries yield `ContractibleSpace`, `SimplyConnectedSpace`, `PathConnectedSpace`, and
   $0$-thin geodesic triangles; concrete witnesses show that the tent excursion
   $t \mapsto \min(t, 1 - t)$ produces a `[Nontrivial]` contour tree with two points at distance
   $1/2$ while any constant function produces a `Subsingleton` contour tree.

## Main declarations

- `Metric.contourInf`, `Metric.contourInf_def`, `Metric.contourInf_comm`, `Metric.contourInf_self`,
  `Metric.contourInf_le_of_mem_Icc`, `Metric.contourInf_le_left`, `Metric.contourInf_le_right`,
  `Metric.contourInf_le_contourInf`, `Metric.exists_mem_Icc_eq_contourInf`,
  `Metric.min_contourInf_le`: contour infimum and three-point ultrametric property.
- `Metric.contourDist`, `Metric.contourDist_def`, `Metric.contourDist_self`,
  `Metric.contourDist_comm`, `Metric.contourDist_nonneg`, `Metric.contourDist_triangle`,
  `Metric.contourDist_four_point`, `Metric.contourDist_const_mul`, `Metric.contourDist_add_const`:
  contour pseudodistance, triangle inequality, four-point $0$-hyperbolicity, scaling, and shift
  invariance.
- `Metric.ContourDomain`, `Metric.ContourDomain.toIcc`, `Metric.ContourDomain.ofIcc`,
  `Metric.instPseudoMetricSpaceContourDomain`, `Metric.ContourTree`, `Metric.contourTreeMk`,
  `Metric.instMetricSpaceContourTree`, `Metric.dist_contourTreeMk`: contour pseudometric domain
  and metric quotient tree.
- `Metric.instIsGeodesicSpaceContourTree`, `Metric.isGromovHyperbolicWith_zero_contourTree`,
  `Metric.instIsRealTreeContourTree`, `Metric.contractibleSpace_contourTree`,
  `Metric.simplyConnectedSpace_contourTree`, `Metric.pathConnectedSpace_contourTree`,
  `Metric.contourTree_metricSegment_subset_union`, `Metric.continuous_contourTreeMk`,
  `Metric.compactSpace_contourTree`: geodesic segments, real-tree instance, continuity,
  compactness, and global topological and geometric corollaries.
- `Metric.tentContour`, `Metric.continuousOn_tentContour`,
  `Metric.dist_contourTreeMk_tentContour_zero_half`, `Metric.nontrivial_contourTree_tentContour`,
  `Metric.subsingleton_contourTree_const`: nontrivial tent-excursion and constant-function
  witnesses.
-/

@[expose] public section

namespace Metric

/-! ### 1. Contour Infimum and Basic Order Properties -/

/-- The contour infimum $m_f(s, t) := \inf \{f(r) : r \in [\min(s, t), \max(s, t)]\}$ associated to
a real-valued function $f : \mathbb{R} \to \mathbb{R}$ and endpoints $s, t \in \mathbb{R}$. -/
noncomputable def contourInf (f : ℝ → ℝ) (s t : ℝ) : ℝ :=
  sInf (f '' Set.Icc (min s t) (max s t))

/-- Definitional unfolding of `Metric.contourInf`. -/
theorem contourInf_def (f : ℝ → ℝ) (s t : ℝ) :
    contourInf f s t = sInf (f '' Set.Icc (min s t) (max s t)) := rfl

/-- Symmetry $m_f(s, t) = m_f(t, s)$ of `Metric.contourInf`. -/
theorem contourInf_comm (f : ℝ → ℝ) (s t : ℝ) : contourInf f s t = contourInf f t s := by
  simp only [contourInf_def, min_comm, max_comm]

/-- Diagonal evaluation $m_f(s, s) = f(s)$ of `Metric.contourInf`. -/
@[simp, grind =]
theorem contourInf_self (f : ℝ → ℝ) (s : ℝ) : contourInf f s s = f s := by
  simp [contourInf_def]

/-- Scaling homogeneity $m_{c f}(s, t) = c \, m_f(s, t)$ for $c \ge 0$ when $f$ is bounded below on
$[\min(s, t), \max(s, t)]$. -/
theorem contourInf_const_mul {f : ℝ → ℝ} {s t c : ℝ} (hc : 0 ≤ c)
    (hbdd : BddBelow (f '' Set.Icc (min s t) (max s t))) :
    contourInf (fun r ↦ c * f r) s t = c * contourInf f s t := by
  have hne : (f '' Set.Icc (min s t) (max s t)).Nonempty :=
    ⟨f s, s, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
  have himg : (fun r ↦ c * f r) '' Set.Icc (min s t) (max s t) =
      (fun y ↦ c * y) '' (f '' Set.Icc (min s t) (max s t)) := by
    rw [Set.image_image]
  rw [contourInf_def, contourInf_def, himg]
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hc with rfl | hcpos
    · have h0 : ((fun y : ℝ ↦ (0 : ℝ) * y) '' (f '' Set.Icc (min s t) (max s t))) = {0} := by
        ext x
        simp only [Set.mem_image, Set.mem_singleton_iff, zero_mul]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ by
          obtain ⟨y, hy⟩ := hne
          exact ⟨y, hy, h.symm⟩⟩
      rw [h0, csInf_singleton, zero_mul]
    · have hbdd' : BddBelow ((fun y ↦ c * y) '' (f '' Set.Icc (min s t) (max s t))) := by
        obtain ⟨M, hM⟩ := hbdd
        exact ⟨c * M, fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ mul_le_mul_of_nonneg_left (hM hy) hc⟩
      have hle : sInf ((fun y ↦ c * y) '' (f '' Set.Icc (min s t) (max s t))) / c ≤
          sInf (f '' Set.Icc (min s t) (max s t)) := by
        refine le_csInf hne fun y hy ↦ (div_le_iff₀ hcpos).mpr ?_
        rw [mul_comm]
        exact csInf_le hbdd' ⟨y, hy, rfl⟩
      have hmul := (div_le_iff₀ hcpos).mp hle
      rwa [mul_comm] at hmul
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hbdd hy) hc

/-- Additive shift law $m_{f + c}(s, t) = m_f(s, t) + c$ when $f$ is bounded below on
$[\min(s, t), \max(s, t)]$. -/
theorem contourInf_add_const {f : ℝ → ℝ} {s t c : ℝ}
    (hbdd : BddBelow (f '' Set.Icc (min s t) (max s t))) :
    contourInf (fun r ↦ f r + c) s t = contourInf f s t + c := by
  have hne : (f '' Set.Icc (min s t) (max s t)).Nonempty :=
    ⟨f s, s, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
  have himg : (fun r ↦ f r + c) '' Set.Icc (min s t) (max s t) =
      (fun y ↦ y + c) '' (f '' Set.Icc (min s t) (max s t)) := by
    rw [Set.image_image]
  have hbdd' : BddBelow ((fun y ↦ y + c) '' (f '' Set.Icc (min s t) (max s t))) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M + c, fun _ ⟨y, hy, hyEq⟩ ↦ by linarith [hM hy]⟩
  rw [contourInf_def, contourInf_def, himg]
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf hne fun y hy ↦ ?_
    rw [sub_le_iff_le_add]
    exact csInf_le hbdd' ⟨y, hy, rfl⟩
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    linarith [csInf_le hbdd hy]

section ContourInfContinuous

variable {f : ℝ → ℝ}

private lemma bddBelow_image_Icc_of_continuousOn (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    BddBelow (f '' Set.Icc (min s t) (max s t)) := by
  have hsub : Set.Icc (min s t) (max s t) ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2)
  exact (isCompact_Icc.image_of_continuousOn (hf.mono hsub)).bddBelow

/-- If $f$ is continuous on $[0, 1]$ and $s, t \in [0, 1]$, then $m_f(s, t) \le f(r)$ for every
$r \in [\min(s, t), \max(s, t)]$. -/
theorem contourInf_le_of_mem_Icc (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {s t r : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (min s t) (max s t)) :
    contourInf f s t ≤ f r :=
  csInf_le (bddBelow_image_Icc_of_continuousOn hf hs ht) ⟨r, hr, rfl⟩

/-- If $f$ is continuous on $[0, 1]$ and $s, t \in [0, 1]$, then $m_f(s, t) \le f(s)$. -/
theorem contourInf_le_left (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    contourInf f s t ≤ f s :=
  contourInf_le_of_mem_Icc hf hs ht ⟨min_le_left _ _, le_max_left _ _⟩

/-- If $f$ is continuous on $[0, 1]$ and $s, t \in [0, 1]$, then $m_f(s, t) \le f(t)$. -/
theorem contourInf_le_right (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    contourInf f s t ≤ f t :=
  contourInf_le_of_mem_Icc hf hs ht ⟨min_le_right _ _, le_max_right _ _⟩

/-- Lower-bound characterization for `Metric.contourInf`: if $c \le f(r)$ for all
$r \in [\min(s, t), \max(s, t)]$, then $c \le m_f(s, t)$. -/
theorem le_contourInf {s t c : ℝ} (hc : ∀ r ∈ Set.Icc (min s t) (max s t), c ≤ f r) :
    c ≤ contourInf f s t := by
  refine le_csInf ⟨f s, s, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact hc r hr

/-- Antitonicity of `Metric.contourInf` under inclusion of closed intervals in $[0, 1]$. -/
theorem contourInf_le_contourInf (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {s₁ t₁ s₂ t₂ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1)
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (hsub : Set.Icc (min s₂ t₂) (max s₂ t₂) ⊆ Set.Icc (min s₁ t₁) (max s₁ t₁)) :
    contourInf f s₁ t₁ ≤ contourInf f s₂ t₂ :=
  le_contourInf fun _ hr ↦ contourInf_le_of_mem_Icc hf hs₁ ht₁ (hsub hr)

/-- If $f$ is continuous on $[0, 1]$ and $s, t \in [0, 1]$, then `Metric.contourInf f s t` is
attained at some $r \in [\min(s, t), \max(s, t)]$. -/
theorem exists_mem_Icc_eq_contourInf (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ r ∈ Set.Icc (min s t) (max s t), f r = contourInf f s t := by
  have hsub : Set.Icc (min s t) (max s t) ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2)
  have hcomp : IsCompact (f '' Set.Icc (min s t) (max s t)) :=
    isCompact_Icc.image_of_continuousOn (hf.mono hsub)
  have hne : (f '' Set.Icc (min s t) (max s t)).Nonempty :=
    ⟨f s, s, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
  obtain ⟨r, hr, hfr⟩ := hcomp.sInf_mem hne
  exact ⟨r, hr, hfr⟩

/-- Three-point ultrametric inequality for `Metric.contourInf`: for $f$ continuous on $[0, 1]$ and
$s, u, t \in [0, 1]$, $\min(m_f(s, u), m_f(u, t)) \le m_f(s, t)$. -/
theorem min_contourInf_le (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {s u t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    min (contourInf f s u) (contourInf f u t) ≤ contourInf f s t := by
  refine le_contourInf fun r hr ↦ ?_
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, max_eq_right hst] at hr
    rcases le_total r u with hru | hur
    · exact (min_le_left _ _).trans <|
        contourInf_le_of_mem_Icc hf hs hu ⟨(min_le_left _ _).trans hr.1, le_max_of_le_right hru⟩
    · exact (min_le_right _ _).trans <|
        contourInf_le_of_mem_Icc hf hu ht ⟨min_le_of_left_le hur, hr.2.trans (le_max_right _ _)⟩
  · rw [min_eq_right hts, max_eq_left hts] at hr
    rcases le_total r u with hru | hur
    · exact (min_le_right _ _).trans <|
        contourInf_le_of_mem_Icc hf hu ht ⟨(min_le_right _ _).trans hr.1, le_max_of_le_left hru⟩
    · exact (min_le_left _ _).trans <|
        contourInf_le_of_mem_Icc hf hs hu ⟨min_le_of_right_le hur, hr.2.trans (le_max_left _ _)⟩

end ContourInfContinuous

/-! ### 2. Contour Pseudodistance and Four-Point $0$-Hyperbolicity -/

/-- The contour pseudodistance $d_f(s, t) := f(s) + f(t) - 2 m_f(s, t)$ associated to a
real-valued function $f : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def contourDist (f : ℝ → ℝ) (s t : ℝ) : ℝ :=
  f s + f t - 2 * contourInf f s t

/-- Definitional unfolding of `Metric.contourDist`. -/
theorem contourDist_def (f : ℝ → ℝ) (s t : ℝ) :
    contourDist f s t = f s + f t - 2 * contourInf f s t := rfl

/-- Zero self-distance $d_f(s, s) = 0$ for `Metric.contourDist`. -/
@[simp, grind =]
theorem contourDist_self (f : ℝ → ℝ) (s : ℝ) : contourDist f s s = 0 := by
  simp [contourDist_def]; ring

/-- Symmetry $d_f(s, t) = d_f(t, s)$ of `Metric.contourDist`. -/
theorem contourDist_comm (f : ℝ → ℝ) (s t : ℝ) : contourDist f s t = contourDist f t s := by
  rw [contourDist_def, contourDist_def, contourInf_comm, add_comm (f s) (f t)]

section ContourDistContinuous

variable {f : ℝ → ℝ}

/-- Nonnegativity $0 \le d_f(s, t)$ for $f$ continuous on $[0, 1]$ and $s, t \in [0, 1]$. -/
theorem contourDist_nonneg (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ contourDist f s t := by
  rw [contourDist_def]
  linarith [contourInf_le_left hf hs ht, contourInf_le_right hf hs ht]

/-- Triangle inequality $d_f(s, t) \le d_f(s, u) + d_f(u, t)$ for $f$ continuous on $[0, 1]$ and
$s, u, t \in [0, 1]$. -/
theorem contourDist_triangle (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {s u t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    contourDist f s t ≤ contourDist f s u + contourDist f u t := by
  rw [contourDist_def, contourDist_def, contourDist_def]
  have hmin := min_contourInf_le hf hs hu ht
  have hsu := contourInf_le_right hf hs hu
  have hut := contourInf_le_left hf hu ht
  rcases le_total (contourInf f s u) (contourInf f u t) with h | h
  · rw [min_eq_left h] at hmin; linarith
  · rw [min_eq_right h] at hmin; linarith

/-- Four-point $0$-hyperbolic inequality for `Metric.contourDist`: for $f$ continuous on $[0, 1]$
and $s, t, u, v \in [0, 1]$,
$d_f(s, t) + d_f(u, v) \le \max(d_f(s, u) + d_f(t, v), d_f(s, v) + d_f(t, u))$. -/
theorem contourDist_four_point (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {s t u v : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    contourDist f s t + contourDist f u v ≤
      max (contourDist f s u + contourDist f t v) (contourDist f s v + contourDist f t u) := by
  rw [contourDist_def, contourDist_def, contourDist_def, contourDist_def, contourDist_def,
    contourDist_def, le_max_iff]
  suffices h :
      contourInf f s u + contourInf f t v ≤ contourInf f s t + contourInf f u v ∨
      contourInf f s v + contourInf f t u ≤ contourInf f s t + contourInf f u v by
    rcases h with h₁ | h₂
    · left; linarith
    · right; linarith
  have hmin4 : ∀ a b c d : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      c ∈ Set.Icc (0 : ℝ) 1 → d ∈ Set.Icc (0 : ℝ) 1 →
      contourInf f a c ≤ contourInf f a d → contourInf f b d ≤ contourInf f a d →
      contourInf f a c + contourInf f b d ≤ contourInf f a b + contourInf f c d := by
    intro a b c d ha hb hc hd hac hbd
    have h1 := min_contourInf_le hf ha hd hb
    rw [contourInf_comm f d b, min_eq_right hbd] at h1
    have h2 := min_contourInf_le hf hc ha hd
    rw [contourInf_comm f c a, min_eq_left hac] at h2
    linarith
  rcases le_total (max (contourInf f s u) (contourInf f t v))
      (max (contourInf f s v) (contourInf f t u)) with hmax | hmax
  · rcases le_total (contourInf f s v) (contourInf f t u) with h2 | h2
    · rw [max_eq_right h2] at hmax
      left
      have hsu : contourInf f s u ≤ contourInf f t u := le_of_max_le_left hmax
      have htv : contourInf f t v ≤ contourInf f t u := le_of_max_le_right hmax
      have hstep := hmin4 t s v u ht hs hv hu htv hsu
      linarith [contourInf_comm f t s, contourInf_comm f v u]
    · rw [max_eq_left h2] at hmax
      left
      exact hmin4 s t u v hs ht hu hv (le_of_max_le_left hmax) (le_of_max_le_right hmax)
  · rcases le_total (contourInf f s u) (contourInf f t v) with h1 | h1
    · rw [max_eq_right h1] at hmax
      right
      have hsv : contourInf f s v ≤ contourInf f t v := le_of_max_le_left hmax
      have htu : contourInf f t u ≤ contourInf f t v := le_of_max_le_right hmax
      have hstep := hmin4 t s u v ht hs hu hv htu hsv
      linarith [contourInf_comm f t s]
    · rw [max_eq_left h1] at hmax
      right
      have hsv : contourInf f s v ≤ contourInf f s u := le_of_max_le_left hmax
      have htu : contourInf f t u ≤ contourInf f s u := le_of_max_le_right hmax
      have hstep := hmin4 s t v u hs ht hv hu hsv htu
      linarith [contourInf_comm f v u]

/-- Scaling homogeneity $d_{c f}(s, t) = c \, d_f(s, t)$ for $c \ge 0$ when $f$ is continuous on
$[0, 1]$ and $s, t \in [0, 1]$. -/
theorem contourDist_const_mul (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {s t c : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
    contourDist (fun r ↦ c * f r) s t = c * contourDist f s t := by
  rw [contourDist_def, contourDist_def,
    contourInf_const_mul hc (bddBelow_image_Icc_of_continuousOn hf hs ht)]
  ring

/-- Additive shift invariance $d_{f + c}(s, t) = d_f(s, t)$ when $f$ is continuous on $[0, 1]$ and
$s, t \in [0, 1]$. -/
theorem contourDist_add_const (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    contourDist (fun r ↦ f r + c) s t = contourDist f s t := by
  rw [contourDist_def, contourDist_def,
    contourInf_add_const (bddBelow_image_Icc_of_continuousOn hf hs ht)]
  ring

end ContourDistContinuous

/-! ### 3. Contour Pseudometric Domain and Quotient Tree -/

/-- The unit interval $[0, 1]$ equipped with the contour pseudometric $d_f$ induced by a
continuous function $f \in C([0, 1], \mathbb{R})$. -/
structure ContourDomain (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) where
  /-- The underlying time coordinate in $[0, 1]$. -/
  toIcc : Set.Icc (0 : ℝ) 1

namespace ContourDomain

variable {f : ℝ → ℝ} {hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)}

/-- Extensionality for `Metric.ContourDomain`. -/
@[ext]
theorem ext {x y : ContourDomain f hf} (h : x.toIcc = y.toIcc) : x = y := by
  cases x; cases y; congr

/-- Construct an element of `Metric.ContourDomain f hf` from a point of `[0, 1]`. -/
def ofIcc (t : Set.Icc (0 : ℝ) 1) : ContourDomain f hf := ⟨t⟩

/-- Definitional unfolding of `Metric.ContourDomain.ofIcc`. -/
theorem ofIcc_def (t : Set.Icc (0 : ℝ) 1) : (ofIcc t : ContourDomain f hf) = ⟨t⟩ := rfl

/-- Extracting the $[0, 1]$ coordinate after `Metric.ContourDomain.ofIcc` recovers the input. -/
@[simp, grind =]
theorem toIcc_ofIcc (t : Set.Icc (0 : ℝ) 1) : (ofIcc (hf := hf) t).toIcc = t := rfl

/-- Rewrapping `x.toIcc` with `Metric.ContourDomain.ofIcc` recovers `x`. -/
@[simp, grind =]
theorem ofIcc_toIcc (x : ContourDomain f hf) : ofIcc x.toIcc = x := rfl

/-- The real value of a point in `Metric.ContourDomain f hf`. -/
def val (x : ContourDomain f hf) : ℝ := x.toIcc.val

/-- Definitional unfolding of `Metric.ContourDomain.val`. -/
theorem val_def (x : ContourDomain f hf) : x.val = x.toIcc.val := rfl

/-- The real value of `Metric.ContourDomain.ofIcc t` equals `t.1`. -/
@[simp, grind =]
theorem val_ofIcc (t : Set.Icc (0 : ℝ) 1) : (ofIcc (hf := hf) t).val = t.val := rfl

/-- Every point of `Metric.ContourDomain f hf` has real coordinate in $[0, 1]$. -/
theorem val_mem_Icc (x : ContourDomain f hf) : x.val ∈ Set.Icc (0 : ℝ) 1 := x.toIcc.property

end ContourDomain

/-- Every `Metric.ContourDomain f hf` is nonempty (inhabited by $0 \in [0, 1]$). -/
instance instNonemptyContourDomain (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    Nonempty (ContourDomain f hf) :=
  ⟨ContourDomain.ofIcc ⟨0, le_rfl, zero_le_one⟩⟩

/-- Canonical `PseudoMetricSpace` structure on `Metric.ContourDomain f hf` given by
`Metric.contourDist f`. -/
noncomputable instance instPseudoMetricSpaceContourDomain
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    PseudoMetricSpace (ContourDomain f hf) where
  dist x y := contourDist f x.val y.val
  dist_self x := contourDist_self f x.val
  dist_comm x y := contourDist_comm f x.val y.val
  dist_triangle x y z := contourDist_triangle hf x.val_mem_Icc y.val_mem_Icc z.val_mem_Icc

/-- Distance in `Metric.ContourDomain f hf` equals `Metric.contourDist f`. -/
@[simp, grind =]
theorem dist_contourDomain {f : ℝ → ℝ} {hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)}
    (x y : ContourDomain f hf) :
    dist x y = contourDist f x.val y.val := rfl

/-- The *contour real tree* $\mathcal{T}_f := ([0, 1], d_f) / \{d_f = 0\}$ encoded by a continuous
function $f : [0, 1] \to \mathbb{R}$, realized as the metric separation quotient of
`Metric.ContourDomain f hf`. -/
def ContourTree (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) : Type :=
  SeparationQuotient (ContourDomain f hf)

/-- Definitional unfolding of `Metric.ContourTree`. -/
theorem contourTree_def (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    ContourTree f hf = SeparationQuotient (ContourDomain f hf) := rfl

/-- Canonical `MetricSpace` structure on `Metric.ContourTree f hf`. -/
noncomputable instance instMetricSpaceContourTree
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    MetricSpace (ContourTree f hf) :=
  inferInstanceAs <| MetricSpace (SeparationQuotient (ContourDomain f hf))

/-- Every contour tree `Metric.ContourTree f hf` is nonempty. -/
instance instNonemptyContourTree (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    Nonempty (ContourTree f hf) :=
  ⟨SeparationQuotient.mk (ContourDomain.ofIcc ⟨0, le_rfl, zero_le_one⟩)⟩

/-- Canonical projection $p_f : [0, 1] \to \mathcal{T}_f$ from `[0, 1]` onto the contour tree
`Metric.ContourTree f hf`. -/
noncomputable def contourTreeMk {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (t : Set.Icc (0 : ℝ) 1) : ContourTree f hf :=
  SeparationQuotient.mk (ContourDomain.ofIcc t)

/-- Definitional unfolding of `Metric.contourTreeMk`. -/
theorem contourTreeMk_def {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (t : Set.Icc (0 : ℝ) 1) :
    contourTreeMk hf t = SeparationQuotient.mk (ContourDomain.ofIcc t) := rfl

/-- Surjectivity of the canonical projection `Metric.contourTreeMk`. -/
theorem surjective_contourTreeMk {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    Function.Surjective (contourTreeMk hf) := by
  intro x
  obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
  exact ⟨u.toIcc, rfl⟩

/-- Exact distance formula in `Metric.ContourTree f hf`:
$\mathrm{dist}(p_f(s), p_f(t)) = d_f(s, t)$. -/
@[simp, grind =]
theorem dist_contourTreeMk {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (s t : Set.Icc (0 : ℝ) 1) :
    dist (contourTreeMk hf s) (contourTreeMk hf t) = contourDist f s.val t.val := rfl

/-- Equality criterion in `Metric.ContourTree f hf`: $p_f(s) = p_f(t)$ if and only if
$d_f(s, t) = 0$. -/
@[simp, grind =]
theorem contourTreeMk_eq_iff {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {s t : Set.Icc (0 : ℝ) 1} :
    contourTreeMk hf s = contourTreeMk hf t ↔ contourDist f s.val t.val = 0 := by
  rw [← dist_eq_zero, dist_contourTreeMk]

/-! ### 4. Geodesic Segments, $0$-Hyperbolicity, and `Metric.IsRealTree` -/

section RealTreeInstance

variable {f : ℝ → ℝ}

private lemma exists_contour_descent_point (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {a b h : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (h_lo : contourInf f a b ≤ h) (h_hi : h ≤ f a) :
    ∃ r ∈ Set.Icc (min a b) (max a b),
      f r = h ∧ contourInf f a r = h ∧ contourInf f r b = contourInf f a b := by
  classical
  obtain ⟨m, hm, hfm⟩ := exists_mem_Icc_eq_contourInf hf ha hb
  have hm01 : m ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2) hm
  by_cases ham : a ≤ m
  · let S : Set ℝ := {u ∈ Set.Icc a m | f u ≤ h}
    have hS_ne : S.Nonempty := ⟨m, ⟨ham, le_rfl⟩, by linarith [hfm]⟩
    have hS_bdd : BddBelow S := ⟨a, fun u hu ↦ hu.1.1⟩
    have hsub_am : Set.Icc a m ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha.1 hm01.2
    have hS_closed : IsClosed S := by
      have hS_eq : S = Set.Icc a m ∩ (Set.Icc a m ∩ f ⁻¹' Set.Iic h) := by
        ext x; simp [S]
      rw [hS_eq]
      exact isClosed_Icc.inter
        ((hf.mono hsub_am).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    let r : ℝ := sInf S
    have hrS : r ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hr_am : r ∈ Set.Icc a m := hrS.1
    have hr_ab : r ∈ Set.Icc (min a b) (max a b) :=
      ⟨(min_le_left a b).trans hr_am.1, hr_am.2.trans hm.2⟩
    have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := hsub_am hr_am
    have hfr : f r = h := by
      refine le_antisymm hrS.2 ?_
      by_contra hlt
      push Not at hlt
      have hra : a < r := lt_of_le_of_ne hr_am.1 (fun heq ↦ by linarith [heq ▸ hlt])
      have hcont_ar : ContinuousOn f (Set.Icc a r) :=
        hf.mono (Set.Icc_subset_Icc ha.1 hr01.2)
      have hmid : (f r + h) / 2 ∈ Set.Icc (f r) (f a) := ⟨by linarith, by linarith⟩
      obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc' hra.le hcont_ar hmid
      have hwr_lt : w < r := lt_of_le_of_ne hw.2 (fun heq ↦ by linarith [heq ▸ hfw])
      have hwS : w ∈ S := ⟨⟨hw.1, hw.2.trans hr_am.2⟩, by linarith⟩
      exact (not_lt_of_ge (csInf_le hS_bdd hwS)) hwr_lt
    have h_ar : contourInf f a r = h := by
      refine le_antisymm (hfr ▸ contourInf_le_right hf ha hr01) ?_
      refine le_contourInf fun u hu ↦ ?_
      rw [min_eq_left hr_am.1, max_eq_right hr_am.1] at hu
      by_cases hur : u = r
      · rw [hur, hfr]
      · have hu_lt : u < r := lt_of_le_of_ne hu.2 hur
        by_contra hlt
        push Not at hlt
        have huS : u ∈ S := ⟨⟨hu.1, hu.2.trans hr_am.2⟩, hlt.le⟩
        exact (not_lt_of_ge (csInf_le hS_bdd huS)) hu_lt
    have h_rb : contourInf f r b = contourInf f a b := by
      refine le_antisymm ?_ ?_
      · have hm_rb : m ∈ Set.Icc (min r b) (max r b) := by
          refine ⟨(min_le_left r b).trans hr_am.2, ?_⟩
          rcases le_total a b with hab | hba
          · exact ((max_eq_right hab) ▸ hm.2).trans (le_max_right r b)
          · exact (((max_eq_left hba) ▸ hm.2).trans hr_am.1).trans (le_max_left r b)
        exact hfm ▸ contourInf_le_of_mem_Icc hf hr01 hb hm_rb
      · refine contourInf_le_contourInf hf ha hb ?_
        exact Set.Icc_subset_Icc (le_min hr_ab.1 (min_le_right a b))
          (max_le hr_ab.2 (le_max_right a b))
    exact ⟨r, hr_ab, hfr, h_ar, h_rb⟩
  · have hma : m ≤ a := le_of_not_ge ham
    let S : Set ℝ := {u ∈ Set.Icc m a | f u ≤ h}
    have hS_ne : S.Nonempty := ⟨m, ⟨le_rfl, hma⟩, by linarith [hfm]⟩
    have hS_bdd : BddAbove S := ⟨a, fun u hu ↦ hu.1.2⟩
    have hsub_ma : Set.Icc m a ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hm01.1 ha.2
    have hS_closed : IsClosed S := by
      have hS_eq : S = Set.Icc m a ∩ (Set.Icc m a ∩ f ⁻¹' Set.Iic h) := by
        ext x; simp [S]
      rw [hS_eq]
      exact isClosed_Icc.inter
        ((hf.mono hsub_ma).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    let r : ℝ := sSup S
    have hrS : r ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hr_ma : r ∈ Set.Icc m a := hrS.1
    have hr_ab : r ∈ Set.Icc (min a b) (max a b) :=
      ⟨hm.1.trans hr_ma.1, hr_ma.2.trans (le_max_left a b)⟩
    have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := hsub_ma hr_ma
    have hfr : f r = h := by
      refine le_antisymm hrS.2 ?_
      by_contra hlt
      push Not at hlt
      have hra : r < a := lt_of_le_of_ne hr_ma.2 (fun heq ↦ by linarith [heq ▸ hlt])
      have hcont_ra : ContinuousOn f (Set.Icc r a) :=
        hf.mono (Set.Icc_subset_Icc hr01.1 ha.2)
      have hmid : (f r + h) / 2 ∈ Set.Icc (f r) (f a) := ⟨by linarith, by linarith⟩
      obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hra.le hcont_ra hmid
      have hwr_gt : r < w := lt_of_le_of_ne hw.1 (fun heq ↦ by linarith [heq ▸ hfw])
      have hwS : w ∈ S := ⟨⟨hr_ma.1.trans hw.1, hw.2⟩, by linarith⟩
      exact (not_lt_of_ge (le_csSup hS_bdd hwS)) hwr_gt
    have h_ar : contourInf f a r = h := by
      refine le_antisymm (hfr ▸ contourInf_le_right hf ha hr01) ?_
      refine le_contourInf fun u hu ↦ ?_
      rw [min_eq_right hr_ma.2, max_eq_left hr_ma.2] at hu
      by_cases hur : u = r
      · rw [hur, hfr]
      · have hu_gt : r < u := lt_of_le_of_ne hu.1 (Ne.symm hur)
        by_contra hlt
        push Not at hlt
        have huS : u ∈ S := ⟨⟨hr_ma.1.trans hu.1, hu.2⟩, hlt.le⟩
        exact (not_lt_of_ge (le_csSup hS_bdd huS)) hu_gt
    have h_rb : contourInf f r b = contourInf f a b := by
      refine le_antisymm ?_ ?_
      · have hm_rb : m ∈ Set.Icc (min r b) (max r b) := by
          have hbm : b ≤ m := by
            rcases le_total a b with hab | hba
            · linarith [min_eq_left hab, hm.1]
            · exact (min_eq_right hba) ▸ hm.1
          exact ⟨(min_le_right r b).trans hbm, hr_ma.1.trans (le_max_left r b)⟩
        exact hfm ▸ contourInf_le_of_mem_Icc hf hr01 hb hm_rb
      · refine contourInf_le_contourInf hf ha hb ?_
        exact Set.Icc_subset_Icc (le_min hr_ab.1 (min_le_right a b))
          (max_le hr_ab.2 (le_max_right a b))
    exact ⟨r, hr_ab, hfr, h_ar, h_rb⟩

private lemma exists_contour_geodesic_point (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {a b : Set.Icc (0 : ℝ) 1} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ contourDist f a.val b.val) :
    ∃ r : Set.Icc (0 : ℝ) 1,
      contourDist f a.val r.val = d ∧
          contourDist f r.val b.val = contourDist f a.val b.val - d := by
  have hml : contourInf f a.val b.val ≤ f a.val := contourInf_le_left hf a.property b.property
  have hmr : contourInf f a.val b.val ≤ f b.val := contourInf_le_right hf a.property b.property
  have hdef : contourDist f a.val b.val = (f a.val - contourInf f a.val b.val) +
      (f b.val - contourInf f a.val b.val) := by rw [contourDist_def]; ring
  by_cases hbranch : d ≤ f a.val - contourInf f a.val b.val
  · obtain ⟨r, hr_ab, hfr, har, hrb⟩ := exists_contour_descent_point hf a.property b.property
      (h := f a.val - d) (by linarith) (by linarith)
    have hr01 : r ∈ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc (le_min a.property.1 b.property.1) (max_le a.property.2 b.property.2) hr_ab
    refine ⟨⟨r, hr01⟩, ?_, ?_⟩
    · rw [contourDist_def, hfr, har]; ring
    · rw [contourDist_def, contourDist_def, hfr, hrb]; ring
  · have hstep : contourDist f a.val b.val - d ≤ f b.val - contourInf f a.val b.val := by linarith
    obtain ⟨r, hr_ba, hfr, hbr, hra⟩ := exists_contour_descent_point hf b.property a.property
      (h := f b.val - (contourDist f a.val b.val - d))
      (by linarith [contourInf_comm f b.val a.val]) (by linarith)
    have hr01 : r ∈ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc (le_min b.property.1 a.property.1) (max_le b.property.2 a.property.2) hr_ba
    refine ⟨⟨r, hr01⟩, ?_, ?_⟩
    · rw [contourDist_def, contourInf_comm f a.val r, hra, contourInf_comm f b.val a.val, hfr,
        contourDist_def]
      ring
    · rw [contourDist_def, contourInf_comm f r b.val, hbr, hfr]; ring

variable (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))

/-- Every contour tree `Metric.ContourTree f hf` is Gromov $0$-hyperbolic. -/
theorem isGromovHyperbolicWith_zero_contourTree :
    IsGromovHyperbolicWith 0 (ContourTree f hf) := by
  rw [isGromovHyperbolicWith_iff_four_point]
  refine ⟨le_rfl, fun x y z w ↦ ?_⟩
  obtain ⟨s, rfl⟩ := surjective_contourTreeMk hf x
  obtain ⟨t, rfl⟩ := surjective_contourTreeMk hf y
  obtain ⟨u, rfl⟩ := surjective_contourTreeMk hf z
  obtain ⟨v, rfl⟩ := surjective_contourTreeMk hf w
  simpa only [dist_contourTreeMk, mul_zero, add_zero] using
    contourDist_four_point hf s.property t.property u.property v.property

/-- Every contour tree `Metric.ContourTree f hf` is a geodesic metric space
(`TauCeti.IsGeodesicSpace`), with explicit geodesic segments built via intermediate values and
last/first level-hitting times through a minimizer attaining `Metric.contourInf`. -/
instance instIsGeodesicSpaceContourTree : TauCeti.IsGeodesicSpace (ContourTree f hf) where
  exists_isGeodesicSegment x y := by
    classical
    obtain ⟨a, rfl⟩ := surjective_contourTreeMk hf x
    obtain ⟨b, rfl⟩ := surjective_contourTreeMk hf y
    let D : ℝ := contourDist f a.val b.val
    have hD_nonneg : 0 ≤ D := contourDist_nonneg hf a.property b.property
    let γ : ℝ → ContourTree f hf := fun t ↦
      if h : t ∈ Set.Icc (0 : ℝ) 1 then
        contourTreeMk hf (exists_contour_geodesic_point hf
          (mul_nonneg h.1 hD_nonneg) (mul_le_of_le_one_left hD_nonneg h.2)).choose
      else contourTreeMk hf a
    have hγ_spec : ∀ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1),
        dist (contourTreeMk hf a) (γ t) = t * D ∧
        dist (γ t) (contourTreeMk hf b) = (1 - t) * D := fun ht ↦ by
      simp only [γ, ht, ↓reduceDIte, dist_contourTreeMk]
      have hch := (exists_contour_geodesic_point hf
        (mul_nonneg ht.1 hD_nonneg) (mul_le_of_le_one_left hD_nonneg ht.2)).choose_spec
      exact ⟨hch.1, by linarith [hch.2]⟩
    have h0 : γ 0 = contourTreeMk hf a := by
      have h := (hγ_spec ⟨le_rfl, zero_le_one⟩).1
      rw [zero_mul] at h
      exact (dist_eq_zero.mp h).symm
    have h1 : γ 1 = contourTreeMk hf b := by
      have h := (hγ_spec ⟨zero_le_one, le_rfl⟩).2
      rw [sub_self, zero_mul] at h
      exact dist_eq_zero.mp h
    refine ⟨γ, h0, h1, fun s hs t ht ↦ ?_⟩
    have hfour := (isGromovHyperbolicWith_zero_contourTree hf).dist_add_dist_le
      (contourTreeMk hf a) (contourTreeMk hf b) (γ s) (γ t)
    simp only [mul_zero, add_zero] at hfour
    obtain ⟨has, hsb⟩ := hγ_spec hs
    obtain ⟨hat, htb⟩ := hγ_spec ht
    have hdist_ab : dist (contourTreeMk hf a) (contourTreeMk hf b) = D := rfl
    refine le_antisymm ?_ ?_
    · rw [le_max_iff] at hfour
      rw [hdist_ab]
      rcases hfour with hle | hle
      · rw [dist_comm (contourTreeMk hf b) (γ t)] at hle
        have : dist (γ s) (γ t) ≤ (s - t) * D := by linarith
        exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hD_nonneg)
      · rw [dist_comm (contourTreeMk hf b) (γ s)] at hle
        have : dist (γ s) (γ t) ≤ (t - s) * D := by linarith
        rw [show (t - s) * D = -(s - t) * D by ring] at this
        exact this.trans (mul_le_mul_of_nonneg_right (neg_le_abs _) hD_nonneg)
    · have hlo := abs_dist_sub_le (γ s) (γ t) (contourTreeMk hf a)
      rw [dist_comm (γ s) (contourTreeMk hf a), dist_comm (γ t) (contourTreeMk hf a), has, hat,
        show s * D - t * D = (s - t) * D by ring, abs_mul, abs_of_nonneg hD_nonneg] at hlo
      simpa [hdist_ab] using hlo

/-- Every contour tree `Metric.ContourTree f hf` encoded by a continuous function
$f \in C([0, 1], \mathbb{R})$ is a real tree (`Metric.IsRealTree`). -/
instance instIsRealTreeContourTree : IsRealTree (ContourTree f hf) where
  toIsGeodesicSpace := instIsGeodesicSpaceContourTree hf
  isGromovHyperbolicWith_zero := isGromovHyperbolicWith_zero_contourTree hf

/-- Every contour tree `Metric.ContourTree f hf` is contractible (`ContractibleSpace`). -/
theorem contractibleSpace_contourTree : ContractibleSpace (ContourTree f hf) :=
  IsRealTree.contractibleSpace

/-- Every contour tree `Metric.ContourTree f hf` is simply connected (`SimplyConnectedSpace`). -/
theorem simplyConnectedSpace_contourTree : SimplyConnectedSpace (ContourTree f hf) :=
  IsRealTree.simplyConnectedSpace

/-- Every contour tree `Metric.ContourTree f hf` is path-connected (`PathConnectedSpace`). -/
theorem pathConnectedSpace_contourTree : PathConnectedSpace (ContourTree f hf) :=
  IsRealTree.pathConnectedSpace

/-- Every geodesic triangle in `Metric.ContourTree f hf` is $0$-thin:
$[x, z] \subseteq [x, y] \cup [y, z]$. -/
theorem contourTree_metricSegment_subset_union (x y z : ContourTree f hf) :
    metricSegment (ContourTree f hf) x z ⊆
      metricSegment (ContourTree f hf) x y ∪ metricSegment (ContourTree f hf) y z :=
  IsRealTree.metricSegment_subset_union x y z

/-- The canonical projection `Metric.contourTreeMk hf : [0, 1] → ContourTree f hf` is continuous. -/
theorem continuous_contourTreeMk : Continuous (contourTreeMk hf) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (hf s.val s.property) (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun t hst ↦ ?_⟩
  rw [dist_contourTreeMk, contourDist_def, contourInf_comm f t.val s.val]
  have hst' : dist t.val s.val < δ := hst
  have hft : dist (f t.val) (f s.val) < ε / 3 := hball t.property hst'
  have hinf : f s.val - ε / 3 ≤ contourInf f s.val t.val := by
    refine le_contourInf fun r hr ↦ ?_
    have hrs : dist r s.val < δ := by
      rw [Real.dist_eq] at hst' ⊢
      refine (abs_le.mpr ⟨?_, ?_⟩).trans_lt hst'
      · rcases le_total s.val t.val with h | h
        · rw [min_eq_left h] at hr; linarith [abs_nonneg (t.val - s.val), hr.1]
        · rw [min_eq_right h] at hr; linarith [neg_le_abs (t.val - s.val), hr.1]
      · rcases le_total s.val t.val with h | h
        · rw [max_eq_right h] at hr; linarith [le_abs_self (t.val - s.val), hr.2]
        · rw [max_eq_left h] at hr; linarith [abs_nonneg (t.val - s.val), hr.2]
    have hfr := hball (Set.Icc_subset_Icc (le_min s.property.1 t.property.1)
        (max_le s.property.2 t.property.2) hr) hrs
    rw [Real.dist_eq] at hfr; linarith [neg_le_abs (f r - f s.val)]
  rw [Real.dist_eq] at hft; linarith [le_abs_self (f t.val - f s.val)]

/-- Every contour real tree `Metric.ContourTree f hf` is compact. -/
theorem compactSpace_contourTree : CompactSpace (ContourTree f hf) :=
  ⟨by rw [← Set.range_eq_univ.mpr (surjective_contourTreeMk hf)]
      exact isCompact_range (continuous_contourTreeMk hf)⟩

end RealTreeInstance

/-! ### 5. Concrete Nontrivial and Constant Witnesses -/

/-- The canonical tent excursion $t \mapsto \min(t, 1 - t)$ on $\mathbb{R}$, vanishing at $0$ and
$1$ with peak $1/2$ at $t = 1/2$. -/
def tentContour (t : ℝ) : ℝ := min t (1 - t)

/-- Definitional unfolding of `Metric.tentContour`. -/
theorem tentContour_def (t : ℝ) : tentContour t = min t (1 - t) := rfl

/-- The tent excursion `Metric.tentContour` vanishes at $0$. -/
@[simp, grind =]
theorem tentContour_zero : tentContour 0 = 0 := by
  simp [tentContour_def]

/-- The tent excursion `Metric.tentContour` vanishes at $1$. -/
@[simp, grind =]
theorem tentContour_one : tentContour 1 = 0 := by
  simp [tentContour_def]

/-- The tent excursion `Metric.tentContour` attains its peak value $1/2$ at $1/2$. -/
theorem tentContour_half : tentContour (1 / 2) = 1 / 2 := by
  norm_num [tentContour_def]

/-- `Metric.tentContour` is continuous on $[0, 1]$. -/
theorem continuousOn_tentContour : ContinuousOn tentContour (Set.Icc (0 : ℝ) 1) :=
  (continuous_id.min (continuous_const.sub continuous_id)).continuousOn

/-- For `Metric.tentContour`, the points $p_f(0)$ and $p_f(1/2)$ in `Metric.ContourTree` lie at
distance $1/2$. -/
theorem dist_contourTreeMk_tentContour_zero_half :
    dist (contourTreeMk continuousOn_tentContour ⟨0, le_rfl, zero_le_one⟩)
      (contourTreeMk continuousOn_tentContour ⟨1 / 2, by norm_num, by norm_num⟩) = 1 / 2 := by
  rw [dist_contourTreeMk, contourDist_def, tentContour_zero, tentContour_half]
  have hinf : contourInf tentContour 0 (1 / 2) = 0 := by
    refine le_antisymm ?_ ?_
    · simpa [tentContour_zero] using
        contourInf_le_left continuousOn_tentContour ⟨le_rfl, zero_le_one⟩
          ⟨by norm_num, by norm_num⟩
    · refine le_contourInf fun r hr ↦ ?_
      rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
        max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hr
      rw [tentContour_def]
      exact le_min hr.1 (by linarith [hr.2])
  rw [hinf]
  norm_num

/-- Positive nontrivial witness: the contour tree encoded by `Metric.tentContour` is nontrivial
(and satisfies `Metric.IsRealTree`). -/
theorem nontrivial_contourTree_tentContour :
    Nontrivial (ContourTree tentContour continuousOn_tentContour) := by
  refine ⟨⟨contourTreeMk continuousOn_tentContour ⟨0, le_rfl, zero_le_one⟩,
    contourTreeMk continuousOn_tentContour ⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩⟩
  intro h
  have hd : dist (contourTreeMk continuousOn_tentContour ⟨0, le_rfl, zero_le_one⟩)
      (contourTreeMk continuousOn_tentContour ⟨1 / 2, by norm_num, by norm_num⟩) = 0 :=
    dist_eq_zero.mpr h
  linarith [dist_contourTreeMk_tentContour_zero_half]

/-- Constant-function witness: the contour tree encoded by any constant function $t \mapsto c$ is
a `Subsingleton` (a single-point real tree). -/
theorem subsingleton_contourTree_const (c : ℝ) :
    Subsingleton (ContourTree (fun _ : ℝ ↦ c) continuousOn_const) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨s, rfl⟩ := surjective_contourTreeMk continuousOn_const x
  obtain ⟨t, rfl⟩ := surjective_contourTreeMk continuousOn_const y
  rw [contourTreeMk_eq_iff, contourDist_def]
  have hinf : contourInf (fun _ : ℝ ↦ c) s.val t.val = c :=
    le_antisymm (contourInf_le_left continuousOn_const s.property t.property)
        (le_contourInf fun _ _ ↦ le_rfl)
  rw [hinf]
  ring

end Metric
