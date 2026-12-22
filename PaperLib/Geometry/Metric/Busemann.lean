module

public import PaperLib.Geometry.Metric.Hadamard
public import TauCeti.Topology.MetricSpace.CBBZero

import TauCeti.Topology.EMetricSpace.Ascoli

/-!
# Busemann Functions, Horoballs, and the Alexandrov Splitting Theorem

This module develops isometric rays/lines, Busemann functions, horoballs, Abresch–Gromoll excess,
asymptote co-rays, and the Milka–Burago–Gromov–Perelman isometric splitting theorem:
- `Metric.IsIsometricRay`, `Metric.IsIsometricLine`, `Metric.busemannRay`, `Metric.closedHoroball`,
  `Metric.busemannPos`, `Metric.busemannNeg`, `Metric.busemannExcess`, $1$-Lipschitz bounds,
  calibration, and separation witnesses on $\mathbb{R}$ and `WithLp 1 (ℝ × ℝ)` (excess $2 > 0$).
- Convexity of Busemann functions and horoballs in $\mathrm{CAT}(0)$ spaces versus concavity,
  vanishing excess, and geodesic affinity along lines in $\mathrm{CBB}(0)$ spaces.
- Asymptote co-rays (`Metric.exists_isIsometricRay_busemannRay_eq`) and isometric splitting
  $Y \times_{\ell^2} \mathbb{R} \simeq_i X$ (`TauCeti.cbbZeroSplittingIsometryEquiv`).

## Main declarations

- `Metric.IsIsometricRay`, `Metric.IsIsometricLine`, `Metric.busemannRay`, `Metric.closedHoroball`,
  `Metric.busemannPos`, `Metric.busemannNeg`, `Metric.busemannExcess`,
  `Metric.tendsto_dist_sub_busemannRay`, `Metric.lipschitzWith_one_busemannRay`,
  `Metric.convexOn_busemannRay_comp`, `Metric.concaveOn_busemannRay_comp`,
  `Metric.busemannExcess_eq_zero`, `Metric.exists_isIsometricRay_busemannRay_eq`,
  `TauCeti.cbbZeroSplittingIsometryEquiv`, `TauCeti.exists_cbbZero_splitting`.

## References

* Ashok Kumar, Hemangi Madhusudan Shah, Bankteshwar Tiwari, *Isometric models of the Funk disc
  and the Busemann function*, arXiv:2306.06453 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

private lemma abs_projIcc_zero_one_sub_le (a b : ℝ) :
    |(projIcc (0 : ℝ) 1 zero_le_one a : ℝ) - (projIcc (0 : ℝ) 1 zero_le_one b : ℝ)| ≤ |a - b| := by
  simp only [coe_projIcc]
  rw [max_comm 0 (min 1 a), max_comm 0 (min 1 b), min_comm 1 a, min_comm 1 b]
  refine (abs_max_sub_max_le_abs (min a 1) (min b 1) 0).trans ?_
  cases le_total a 1 <;> cases le_total b 1 <;>
    simp only [min_eq_left, min_eq_right, *] <;>
    rw [abs_le] <;> constructor <;>
    linarith [abs_nonneg (a - b), le_abs_self (a - b), neg_le_abs (a - b)]

namespace Metric

/-! ### Isometric rays, isometric lines, Busemann functions, and excess -/

section Defs

variable {X : Type*} [PseudoMetricSpace X]

/-- $\gamma$ is an isometric ray if $d(\gamma(s), \gamma(t)) = |s - t|$ for $s, t \ge 0$. -/
def IsIsometricRay (γ : ℝ → X) : Prop :=
  ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → dist (γ s) (γ t) = |s - t|

/-- Definitional unfolding of `Metric.IsIsometricRay`. -/
theorem isIsometricRay_def (γ : ℝ → X) :
    IsIsometricRay γ = (∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → dist (γ s) (γ t) = |s - t|) := (rfl)

/-- Logical characterization of `Metric.IsIsometricRay`. -/
@[grind =] theorem isIsometricRay_iff {γ : ℝ → X} :
    IsIsometricRay γ ↔ ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → dist (γ s) (γ t) = |s - t| := Iff.rfl

/-- $\gamma$ is an isometric line if $d(\gamma(s), \gamma(t)) = |s - t|$ on $\mathbb{R}$. -/
def IsIsometricLine (γ : ℝ → X) : Prop := ∀ s t : ℝ, dist (γ s) (γ t) = |s - t|

/-- Definitional unfolding of `Metric.IsIsometricLine`. -/
theorem isIsometricLine_def (γ : ℝ → X) :
    IsIsometricLine γ = (∀ s t : ℝ, dist (γ s) (γ t) = |s - t|) := (rfl)

/-- Logical characterization of `Metric.IsIsometricLine`. -/
@[grind =] theorem isIsometricLine_iff {γ : ℝ → X} :
    IsIsometricLine γ ↔ ∀ s t : ℝ, dist (γ s) (γ t) = |s - t| := Iff.rfl

/-- A map $\gamma : \mathbb{R} \to X$ is an isometric line if and only if it is an isometry. -/
@[simp, grind =] theorem isIsometricLine_iff_isometry {γ : ℝ → X} :
    IsIsometricLine γ ↔ Isometry γ := by
  simp only [isometry_iff_dist_eq, IsIsometricLine, Real.dist_eq]

/-- Every isometric line restricts on $[0, \infty)$ to an isometric ray. -/
theorem IsIsometricLine.isIsometricRay {γ : ℝ → X} (hγ : IsIsometricLine γ) :
    IsIsometricRay γ := fun _ _ _ _ ↦ hγ _ _

/-- Reversing the orientation of an isometric line yields an isometric line. -/
theorem IsIsometricLine.neg {γ : ℝ → X} (hγ : IsIsometricLine γ) :
    IsIsometricLine (fun t ↦ γ (-t)) := fun s t ↦ by rw [hγ (-s) (-t), neg_sub_neg, abs_sub_comm]

/-- The reversed curve $t \mapsto \gamma(-t)$ of an isometric line is an isometric ray. -/
theorem IsIsometricLine.isIsometricRay_neg {γ : ℝ → X} (hγ : IsIsometricLine γ) :
    IsIsometricRay (fun t ↦ γ (-t)) := hγ.neg.isIsometricRay

/-- Affine reparametrization of an isometric line over $[a, b]$ yields a geodesic segment. -/
theorem IsIsometricLine.isGeodesicSegment_comp_lineMap {γ : ℝ → X} (hγ : IsIsometricLine γ)
    (a b : ℝ) :
    TauCeti.IsGeodesicSegment (fun u ↦ γ (AffineMap.lineMap a b u)) (γ a) (γ b) where
  source := by rw [AffineMap.lineMap_apply_zero]
  target := by rw [AffineMap.lineMap_apply_one]
  dist_eq u _ v _ := by
    rw [hγ, hγ a b, ← Real.dist_eq, dist_lineMap_lineMap, Real.dist_eq, Real.dist_eq]

/-- The Busemann function $b_\gamma(x) = \lim_{t \to \infty} (d(x, \gamma(t)) - t)$. -/
noncomputable def busemannRay (γ : ℝ → X) (x : X) : ℝ :=
  limUnder atTop (fun t : ℝ ↦ dist x (γ t) - t)

/-- Definitional unfolding of `Metric.busemannRay`. -/
theorem busemannRay_def (γ : ℝ → X) (x : X) :
    busemannRay γ x = limUnder atTop (fun t : ℝ ↦ dist x (γ t) - t) := (rfl)

/-- The closed horoball $H_{\gamma, c} = \{ x \in X \mid b_\gamma(x) \le c \}$. -/
def closedHoroball (γ : ℝ → X) (c : ℝ) : Set X := {x : X | busemannRay γ x ≤ c}

/-- Definitional unfolding of `Metric.closedHoroball`. -/
theorem closedHoroball_def (γ : ℝ → X) (c : ℝ) :
    closedHoroball γ c = {x : X | busemannRay γ x ≤ c} := (rfl)

/-- Membership in the closed horoball $H_{\gamma, c}$ is given by $b_\gamma(x) \le c$. -/
@[simp, grind =] theorem mem_closedHoroball_iff {γ : ℝ → X} {c : ℝ} {x : X} :
    x ∈ closedHoroball γ c ↔ busemannRay γ x ≤ c := Iff.rfl

/-- The forward Busemann function $b_\gamma^+(x) = b_\gamma(x)$. -/
noncomputable def busemannPos (γ : ℝ → X) (x : X) : ℝ := busemannRay γ x

/-- Definitional unfolding of `Metric.busemannPos`. -/
theorem busemannPos_def (γ : ℝ → X) (x : X) : busemannPos γ x = busemannRay γ x := (rfl)

/-- The backward Busemann function $b_\gamma^-(x) = \lim_{t \to \infty} (d(x, \gamma(-t)) - t)$. -/
noncomputable def busemannNeg (γ : ℝ → X) (x : X) : ℝ := busemannRay (fun t ↦ γ (-t)) x

/-- Definitional unfolding of `Metric.busemannNeg`. -/
theorem busemannNeg_def (γ : ℝ → X) (x : X) :
    busemannNeg γ x = busemannRay (fun t ↦ γ (-t)) x := (rfl)

/-- The Abresch–Gromoll excess $e_\gamma(x) = b_\gamma^+(x) + b_\gamma^-(x)$. -/
noncomputable def busemannExcess (γ : ℝ → X) (x : X) : ℝ := busemannPos γ x + busemannNeg γ x

/-- Definitional unfolding of `Metric.busemannExcess`. -/
theorem busemannExcess_def (γ : ℝ → X) (x : X) :
    busemannExcess γ x = busemannPos γ x + busemannNeg γ x := (rfl)

end Defs

/-! ### Existence, Lipschitz continuity, calibration, and excess positivity -/

section Basic

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}

/-- For an isometric ray $\gamma$, $t \mapsto d(x, \gamma(t)) - t$ is antitone on $[0, \infty)$. -/
theorem antitoneOn_dist_sub (hγ : IsIsometricRay γ) (x : X) :
    AntitoneOn (fun t : ℝ ↦ dist x (γ t) - t) (Ici 0) := by
  intro s hs t ht hst
  have htri := dist_triangle x (γ s) (γ t)
  rw [hγ hs ht, abs_of_nonpos (sub_nonpos.2 hst), neg_sub] at htri
  linarith

/-- Along an isometric ray $\gamma$, $-d(x, \gamma(0)) \le d(x, \gamma(t)) - t$ for $t \ge 0$. -/
theorem neg_dist_le_dist_sub (hγ : IsIsometricRay γ) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    -dist x (γ 0) ≤ dist x (γ t) - t := by
  have htri := dist_triangle_left (γ 0) (γ t) x
  have h0t : dist (γ 0) (γ t) = t := by rw [hγ le_rfl ht, zero_sub, abs_neg, abs_of_nonneg ht]
  linarith

private lemma bddBelow_image_dist_sub (hγ : IsIsometricRay γ) (x : X) :
    BddBelow ((fun t : ℝ ↦ dist x (γ t) - t) '' Ici 0) :=
  ⟨-dist x (γ 0), by rintro _ ⟨t, ht, rfl⟩; exact neg_dist_le_dist_sub hγ x ht⟩

private lemma tendsto_dist_sub_iInf (hγ : IsIsometricRay γ) (x : X) :
    Tendsto (fun t : ℝ ↦ dist x (γ t) - t) atTop
      (𝓝 (⨅ u : Ici (0 : ℝ), (dist x (γ u.val) - u.val))) := by
  have hsub : Tendsto (fun u : Ici (0 : ℝ) ↦ dist x (γ u.val) - u.val) atTop
      (𝓝 (⨅ u : Ici (0 : ℝ), (dist x (γ u.val) - u.val))) :=
    tendsto_atTop_ciInf (fun u v huv ↦ antitoneOn_dist_sub hγ x u.property v.property huv)
      ⟨-dist x (γ 0), by rintro _ ⟨u, rfl⟩; exact neg_dist_le_dist_sub hγ x u.property⟩
  rw [Metric.tendsto_atTop] at hsub ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsub ε hε
  exact ⟨N.val, fun t ht ↦ hN ⟨t, N.property.trans ht⟩ ht⟩

/-- Convergence of $d(x, \gamma(t)) - t$ to `busemannRay γ x` as $t \to \infty$. -/
theorem tendsto_dist_sub_busemannRay (hγ : IsIsometricRay γ) (x : X) :
    Tendsto (fun t : ℝ ↦ dist x (γ t) - t) atTop (𝓝 (busemannRay γ x)) := by
  have h := tendsto_dist_sub_iInf hγ x
  rwa [busemannRay_def, h.limUnder_eq]

/-- Representation of `busemannRay γ x` as an indexed infimum over $t \in [0, \infty)$. -/
theorem busemannRay_eq_iInf (hγ : IsIsometricRay γ) (x : X) :
    busemannRay γ x = ⨅ u : Ici (0 : ℝ), (dist x (γ u.val) - u.val) :=
  (tendsto_dist_sub_iInf hγ x).limUnder_eq

/-- Representation of `busemannRay γ x` as $\inf \{ d(x, \gamma(t)) - t \mid t \ge 0 \}$. -/
theorem busemannRay_eq_sInf (hγ : IsIsometricRay γ) (x : X) :
    busemannRay γ x = sInf ((fun t : ℝ ↦ dist x (γ t) - t) '' Ici 0) := by
  rw [busemannRay_eq_iInf hγ x, sInf_image']

/-- For every isometric ray $\gamma$ and $t \ge 0$, $b_\gamma(x) \le d(x, \gamma(t)) - t$. -/
theorem busemannRay_le_dist_sub (hγ : IsIsometricRay γ) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    busemannRay γ x ≤ dist x (γ t) - t := by
  rw [busemannRay_eq_sInf hγ x]
  exact csInf_le (bddBelow_image_dist_sub hγ x) ⟨t, ht, rfl⟩

/-- The Busemann function of an isometric ray is $1$-Lipschitz. -/
theorem lipschitzWith_one_busemannRay (hγ : IsIsometricRay γ) :
    LipschitzWith 1 (busemannRay γ) :=
  LipschitzWith.of_le_add fun x y ↦
    le_of_tendsto_of_tendsto (tendsto_dist_sub_busemannRay hγ x)
      ((tendsto_dist_sub_busemannRay hγ y).add tendsto_const_nhds)
      (Eventually.of_forall fun t ↦ by linarith [dist_triangle x y (γ t)])

/-- The Busemann function of an isometric ray is continuous. -/
theorem continuous_busemannRay (hγ : IsIsometricRay γ) : Continuous (busemannRay γ) :=
  (lipschitzWith_one_busemannRay hγ).continuous

/-- Distance bound $|b_\gamma(x) - b_\gamma(y)| \le d(x, y)$ for an isometric ray $\gamma$. -/
theorem abs_busemannRay_sub_le (hγ : IsIsometricRay γ) (x y : X) :
    |busemannRay γ x - busemannRay γ y| ≤ dist x y := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    (lipschitzWith_one_busemannRay hγ).dist_le_mul x y

/-- Calibration along an isometric ray: $b_\gamma(\gamma(s)) = -s$ for $s \ge 0$. -/
theorem busemannRay_apply_ray (hγ : IsIsometricRay γ) {s : ℝ} (hs : 0 ≤ s) :
    busemannRay γ (γ s) = -s := by
  have hev : (fun t : ℝ ↦ dist (γ s) (γ t) - t) =ᶠ[atTop] fun _ ↦ -s := by
    filter_upwards [eventually_ge_atTop s] with t hst
    rw [hγ hs (hs.trans hst), abs_of_nonpos (sub_nonpos.2 hst)]
    ring
  exact tendsto_nhds_unique (tendsto_dist_sub_busemannRay hγ (γ s))
    (tendsto_const_nhds.congr' hev.symm)

/-- At the origin $\gamma(0)$ of an isometric ray, $b_\gamma(\gamma(0)) = 0$. -/
@[simp] theorem busemannRay_apply_zero (hγ : IsIsometricRay γ) : busemannRay γ (γ 0) = 0 := by
  simpa using busemannRay_apply_ray hγ le_rfl

/-- Every closed horoball $H_{\gamma, c}$ of an isometric ray $\gamma$ is closed. -/
theorem isClosed_closedHoroball (hγ : IsIsometricRay γ) (c : ℝ) :
    IsClosed (closedHoroball γ c) :=
  isClosed_le (continuous_busemannRay hγ) continuous_const

/-- Forward Busemann function $b_\gamma^+$ of an isometric line is $1$-Lipschitz. -/
theorem lipschitzWith_one_busemannPos (hγ : IsIsometricLine γ) : LipschitzWith 1 (busemannPos γ) :=
  lipschitzWith_one_busemannRay hγ.isIsometricRay

/-- Backward Busemann function $b_\gamma^-$ of an isometric line is $1$-Lipschitz. -/
theorem lipschitzWith_one_busemannNeg (hγ : IsIsometricLine γ) : LipschitzWith 1 (busemannNeg γ) :=
  lipschitzWith_one_busemannRay hγ.isIsometricRay_neg

/-- Forward calibration along an isometric line: $b_\gamma^+(\gamma(s)) = -s$ on $\mathbb{R}$. -/
theorem busemannPos_apply_line (hγ : IsIsometricLine γ) (s : ℝ) : busemannPos γ (γ s) = -s := by
  have hev : (fun t : ℝ ↦ dist (γ s) (γ t) - t) =ᶠ[atTop] fun _ ↦ -s := by
    filter_upwards [eventually_ge_atTop |s|] with t ht
    rw [hγ s t, abs_of_nonpos (sub_nonpos.2 ((le_abs_self s).trans ht))]
    ring
  exact tendsto_nhds_unique (tendsto_dist_sub_busemannRay hγ.isIsometricRay (γ s))
    (tendsto_const_nhds.congr' hev.symm)

/-- Backward calibration along an isometric line: $b_\gamma^-(\gamma(s)) = s$ on $\mathbb{R}$. -/
theorem busemannNeg_apply_line (hγ : IsIsometricLine γ) (s : ℝ) : busemannNeg γ (γ s) = s := by
  simpa only [busemannNeg_def, busemannPos_def, neg_neg] using busemannPos_apply_line hγ.neg (-s)

/-- Nonnegativity of the Abresch–Gromoll excess $e_\gamma(x) \ge 0$ for an isometric line. -/
theorem busemannExcess_nonneg (hγ : IsIsometricLine γ) (x : X) : 0 ≤ busemannExcess γ x := by
  have hlim : Tendsto (fun t : ℝ ↦ (dist x (γ t) - t) + (dist x (γ (-t)) - t)) atTop
      (𝓝 (busemannExcess γ x)) :=
    (tendsto_dist_sub_busemannRay hγ.isIsometricRay x).add
      (tendsto_dist_sub_busemannRay hγ.isIsometricRay_neg x)
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have htri := dist_triangle_left (γ t) (γ (-t)) x
  have hline : dist (γ t) (γ (-t)) = 2 * t := by
    rw [hγ t (-t), sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
  linarith

/-- The Abresch–Gromoll excess vanishes along its defining isometric line. -/
theorem busemannExcess_apply_line (hγ : IsIsometricLine γ) (s : ℝ) :
    busemannExcess γ (γ s) = 0 := by
  rw [busemannExcess_def, busemannPos_apply_line hγ s, busemannNeg_apply_line hγ s, neg_add_cancel]

/-- The Abresch–Gromoll excess of an isometric line is $2$-Lipschitz. -/
theorem lipschitzWith_two_busemannExcess (hγ : IsIsometricLine γ) :
    LipschitzWith 2 (busemannExcess γ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hpos := (lipschitzWith_one_busemannPos hγ).dist_le_mul x y
  have hneg := (lipschitzWith_one_busemannNeg hγ).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, NNReal.coe_ofNat, Real.dist_eq] at hpos hneg ⊢
  rw [busemannExcess_def, busemannExcess_def]
  rw [abs_le] at hpos hneg ⊢
  exact ⟨by linarith, by linarith⟩

end Basic

/-! ### Non-vacuity and separation witnesses on $\mathbb{R}$ and $\ell^1(\mathbb{R}^2)$ -/

/-- The identity map on $\mathbb{R}$ is an isometric line. -/
theorem isIsometricLine_id : IsIsometricLine (id : ℝ → ℝ) := isIsometricLine_iff.2 Real.dist_eq

/-- The absolute-value map on $\mathbb{R}$ is an isometric ray on $[0, \infty)$. -/
theorem isIsometricRay_abs : IsIsometricRay (abs : ℝ → ℝ) := fun s hs t ht ↦ by
  rw [Real.dist_eq, abs_of_nonneg hs, abs_of_nonneg ht]

/-- The absolute-value map on $\mathbb{R}$ is not an isometric line on $\mathbb{R}$. -/
theorem not_isIsometricLine_abs : ¬ IsIsometricLine (abs : ℝ → ℝ) := fun h ↦ by
  have h1 := isIsometricLine_iff.1 h (-1) 1; norm_num [Real.dist_eq] at h1

/-- Constant curves in $\mathbb{R}$ are not isometric rays. -/
theorem not_isIsometricRay_const : ¬ IsIsometricRay (fun _ : ℝ ↦ (0 : ℝ)) := fun h ↦ by
  have h1 := h (le_rfl : (0 : ℝ) ≤ 0) zero_le_one; norm_num at h1

/-- The horizontal axis $t \mapsto (t, 0)$ in the $\ell^1$ plane `WithLp 1 (ℝ × ℝ)`. -/
def l1HorizLine (t : ℝ) : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (t, 0)

/-- The horizontal axis `l1HorizLine` in `WithLp 1 (ℝ × ℝ)` is an isometric line. -/
theorem isIsometricLine_l1HorizLine : IsIsometricLine l1HorizLine := by
  rw [isIsometricLine_iff]
  intro s t
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  norm_num [l1HorizLine, Real.dist_eq]

private lemma dist_l1HorizLine_zero_one (s : ℝ) :
    dist (WithLp.toLp 1 ((0 : ℝ), (1 : ℝ))) (l1HorizLine s) = |s| + 1 := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  norm_num [l1HorizLine, Real.dist_eq]

/-- At $(0, 1) \in \ell^1(\mathbb{R}^2)$, the Abresch–Gromoll excess of `l1HorizLine` equals
$2 > 0$, witnessing that vanishing excess in $\mathrm{CBB}(0)$ spaces is non-tautological. -/
theorem busemannExcess_l1HorizLine_zero_one :
    busemannExcess l1HorizLine (WithLp.toLp 1 (0, 1)) = 2 := by
  have hev_pos : (fun t : ℝ ↦ dist (WithLp.toLp 1 ((0 : ℝ), (1 : ℝ))) (l1HorizLine t) - t)
      =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [dist_l1HorizLine_zero_one, abs_of_nonneg ht, add_sub_cancel_left]
  have hev_neg : (fun t : ℝ ↦ dist (WithLp.toLp 1 ((0 : ℝ), (1 : ℝ))) (l1HorizLine (-t)) - t)
      =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [dist_l1HorizLine_zero_one, abs_neg, abs_of_nonneg ht, add_sub_cancel_left]
  have hpos : busemannPos l1HorizLine (WithLp.toLp 1 (0, 1)) = 1 := tendsto_nhds_unique
    (tendsto_dist_sub_busemannRay isIsometricLine_l1HorizLine.isIsometricRay _)
    (tendsto_const_nhds.congr' hev_pos.symm)
  have hneg : busemannNeg l1HorizLine (WithLp.toLp 1 (0, 1)) = 1 := tendsto_nhds_unique
    (tendsto_dist_sub_busemannRay isIsometricLine_l1HorizLine.isIsometricRay_neg _)
    (tendsto_const_nhds.congr' hev_neg.symm)
  rw [busemannExcess_def, hpos, hneg]; norm_num

/-! ### Curvature properties in $\mathrm{CAT}(0)$ and $\mathrm{CBB}(0)$ spaces -/

section CATZero

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- In a $\mathrm{CAT}(0)$ pseudometric space, the composition of `busemannRay γ` along an
isometric ray $\gamma$ with any constant-speed minimizing geodesic segment $\sigma$ is convex on
$[0, 1]$. -/
theorem convexOn_busemannRay_comp {γ σ : ℝ → X} {x₀ x₁ : X} (hγ : IsIsometricRay γ)
    (hσ : TauCeti.IsGeodesicSegment σ x₀ x₁) :
    ConvexOn ℝ (Icc 0 1) (fun s ↦ busemannRay γ (σ s)) := by
  refine ⟨convex_Icc 0 1, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hconv_t (t : ℝ) :
      dist (σ (a * u + b * v)) (γ t) - t ≤
        a * (dist (σ u) (γ t) - t) + b * (dist (σ v) (γ t) - t) := by
    have hc := ((TauCeti.isGeodesicSegment_const (γ t)).convexOn_dist hσ).2 hu hv ha hb hab
    simp only [smul_eq_mul, dist_comm (γ t)] at hc
    have hid : a * (dist (σ u) (γ t) - t) + b * (dist (σ v) (γ t) - t) =
        a * dist (σ u) (γ t) + b * dist (σ v) (γ t) - (a + b) * t := by ring
    rw [hid, hab, one_mul]
    linarith
  exact le_of_tendsto_of_tendsto
    (tendsto_dist_sub_busemannRay hγ (σ (a * u + b * v)))
    (((tendsto_dist_sub_busemannRay hγ (σ u)).const_mul a).add
      ((tendsto_dist_sub_busemannRay hγ (σ v)).const_mul b))
    (Eventually.of_forall hconv_t)

/-- In a $\mathrm{CAT}(0)$ pseudometric space, every closed horoball $H_{\gamma, c}$ of an isometric
ray $\gamma$ is geodesically convex. -/
theorem isGeodesicallyConvex_closedHoroball {γ : ℝ → X} (hγ : IsIsometricRay γ) (c : ℝ) :
    IsGeodesicallyConvex (closedHoroball γ c) := by
  rw [isGeodesicallyConvex_iff]
  intro σ x y hσ hx hy s hs
  rw [mem_closedHoroball_iff] at hx hy ⊢
  have hconv := (convexOn_busemannRay_comp hγ hσ).2 (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hσ.source, hσ.target] at hconv
  nlinarith [hs.1, hs.2]

end CATZero

section CBBZero

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsCBBZeroSpace X]

/-- In a $\mathrm{CBB}(0)$ pseudometric space, the composition of `busemannRay γ` along an
isometric ray $\gamma$ with any constant-speed minimizing geodesic segment $\sigma$ is concave on
$[0, 1]$. -/
theorem concaveOn_busemannRay_comp {γ σ : ℝ → X} {x₀ x₁ : X} (hγ : IsIsometricRay γ)
    (hσ : TauCeti.IsGeodesicSegment σ x₀ x₁) :
    ConcaveOn ℝ (Icc 0 1) (fun s ↦ busemannRay γ (σ s)) := by
  refine ⟨convex_Icc 0 1, fun s₀ hs₀ s₁ hs₁ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hb1 : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have ha_eq : a = 1 - b := by linarith
  let τ : ℝ → X := fun r ↦ σ (AffineMap.lineMap s₀ s₁ r)
  have hτ : TauCeti.IsGeodesicSegment τ (σ s₀) (σ s₁) := hσ.comp_lineMap hs₀ hs₁
  have hτb : τ b = σ (a * s₀ + b * s₁) := by
    dsimp only [τ]
    congr 1
    rw [AffineMap.lineMap_apply_ring', ha_eq]
    ring
  rw [← hτb]
  set L := dist (σ s₀) (σ s₁)
  let u : X → ℝ → ℝ := fun z t ↦ dist z (γ t) - t
  have hineq : ∀ᶠ t : ℝ in atTop,
      a * u (σ s₀) t + b * u (σ s₁) t - a * b * L ^ 2 * (2 * t)⁻¹ ≤
        u (τ b) t + u (τ b) t ^ 2 * (2 * t)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos : 0 < 2 * t := by positivity
    have hcmp := hτ.le_dist_sq (γ t) hb1
    rw [← ha_eq, dist_comm (γ t) (σ s₀), dist_comm (γ t) (σ s₁), dist_comm (γ t) (τ b)] at hcmp
    have hd (z : X) : dist z (γ t) = t + u z t := by ring
    rw [hd (σ s₀), hd (σ s₁), hd (τ b)] at hcmp
    have hsq_nonneg : 0 ≤ a * u (σ s₀) t ^ 2 + b * u (σ s₁) t ^ 2 := by positivity
    have hmul : 2 * t * (a * u (σ s₀) t + b * u (σ s₁) t) - a * b * L ^ 2 ≤
        2 * t * u (τ b) t + u (τ b) t ^ 2 := by
      have hid : a * (t + u (σ s₀) t) ^ 2 + b * (t + u (σ s₁) t) ^ 2 =
          (a + b) * t ^ 2 + 2 * t * (a * u (σ s₀) t + b * u (σ s₁) t) +
            (a * u (σ s₀) t ^ 2 + b * u (σ s₁) t ^ 2) := by ring
      rw [hab, one_mul] at hid
      linarith
    have hdiv := mul_le_mul_of_nonneg_right hmul (inv_nonneg.2 hpos.le)
    have hpos_ne : 2 * t ≠ 0 := hpos.ne'
    calc a * u (σ s₀) t + b * u (σ s₁) t - a * b * L ^ 2 * (2 * t)⁻¹
        = (2 * t * (a * u (σ s₀) t + b * u (σ s₁) t) - a * b * L ^ 2) * (2 * t)⁻¹ := by
          field_simp
      _ ≤ (2 * t * u (τ b) t + u (τ b) t ^ 2) * (2 * t)⁻¹ := hdiv
      _ = u (τ b) t + u (τ b) t ^ 2 * (2 * t)⁻¹ := by field_simp
  have hinv0 : Tendsto (fun t : ℝ ↦ (2 * t)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_inv, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ)⁻¹)).mul tendsto_inv_atTop_zero
  have hlhs : Tendsto (fun t : ℝ ↦
      a * u (σ s₀) t + b * u (σ s₁) t - a * b * L ^ 2 * (2 * t)⁻¹) atTop
      (𝓝 (a * busemannRay γ (σ s₀) + b * busemannRay γ (σ s₁))) := by
    simpa only [mul_zero, sub_zero] using
      (((tendsto_dist_sub_busemannRay hγ (σ s₀)).const_mul a).add
        ((tendsto_dist_sub_busemannRay hγ (σ s₁)).const_mul b)).sub
        (tendsto_const_nhds.mul hinv0)
  have hrhs : Tendsto (fun t : ℝ ↦ u (τ b) t + u (τ b) t ^ 2 * (2 * t)⁻¹) atTop
      (𝓝 (busemannRay γ (τ b))) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_dist_sub_busemannRay hγ (τ b)).add
        (((tendsto_dist_sub_busemannRay hγ (τ b)).pow 2).mul hinv0)
  exact le_of_tendsto_of_tendsto hlhs hrhs hineq

/-- In a $\mathrm{CBB}(0)$ pseudometric space, the Abresch–Gromoll excess of any isometric line
vanishes identically: $e_\gamma(x) = 0$ for all $x \in X$. -/
theorem busemannExcess_eq_zero {γ : ℝ → X} (hγ : IsIsometricLine γ) (x : X) :
    busemannExcess γ x = 0 := by
  refine le_antisymm ?_ (busemannExcess_nonneg hγ x)
  have hineq : ∀ᶠ t : ℝ in atTop,
      (dist x (γ t) - t) + (dist x (γ (-t)) - t) ≤ dist x (γ 0) ^ 2 * t⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hlen : dist (γ (-t)) (γ t) = 2 * t := by
      rw [hγ (-t) t, abs_sub_comm, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
    have hx_mid : dist (γ (-t)) (γ 0) = dist (γ (-t)) (γ t) / 2 := by
      rw [hlen, hγ (-t) 0, sub_zero, abs_neg, abs_of_nonneg ht.le]
      ring
    have hy_mid : dist (γ 0) (γ t) = dist (γ (-t)) (γ t) / 2 := by
      rw [hlen, hγ 0 t, zero_sub, abs_neg, abs_of_nonneg ht.le]
      ring
    have hcn := TauCeti.IsCBBZeroSpace.le_dist_sq_of_dist_eq_half hx_mid hy_mid x
    rw [hlen] at hcn
    set a_t := dist x (γ (-t)) - t
    set c_t := dist x (γ t) - t
    have hda : dist x (γ (-t)) = t + a_t := by ring
    have hdc : dist x (γ t) = t + c_t := by ring
    rw [hda, hdc] at hcn
    have hmul : t * (c_t + a_t) ≤ dist x (γ 0) ^ 2 := by nlinarith [sq_nonneg a_t, sq_nonneg c_t]
    have hdiv := mul_le_mul_of_nonneg_right hmul (inv_nonneg.2 ht.le)
    have ht_ne : t ≠ 0 := ht.ne'
    calc c_t + a_t = t * (c_t + a_t) * t⁻¹ := by field_simp
      _ ≤ dist x (γ 0) ^ 2 * t⁻¹ := hdiv
  have hlhs : Tendsto (fun t : ℝ ↦ (dist x (γ t) - t) + (dist x (γ (-t)) - t)) atTop
      (𝓝 (busemannExcess γ x)) :=
    (tendsto_dist_sub_busemannRay hγ.isIsometricRay x).add
      (tendsto_dist_sub_busemannRay hγ.isIsometricRay_neg x)
  have hrhs : Tendsto (fun t : ℝ ↦ dist x (γ 0) ^ 2 * t⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := dist x (γ 0) ^ 2)).mul tendsto_inv_atTop_zero
  exact le_of_tendsto_of_tendsto hlhs hrhs hineq

/-- In a $\mathrm{CBB}(0)$ pseudometric space, $b_\gamma^-(x) = -b_\gamma^+(x)$ for every isometric
line $\gamma$ and every $x \in X$. -/
theorem busemannNeg_eq_neg_busemannPos {γ : ℝ → X} (hγ : IsIsometricLine γ) (x : X) :
    busemannNeg γ x = -busemannPos γ x := by
  have h := busemannExcess_eq_zero hγ x
  rw [busemannExcess_def] at h
  linarith

/-- In a $\mathrm{CBB}(0)$ pseudometric space, the forward Busemann function $b_\gamma^+$ of any
isometric line $\gamma$ is affine along every constant-speed minimizing geodesic segment. -/
theorem busemannPos_geodesicSegment_eq {γ σ : ℝ → X} {x₀ x₁ : X} (hγ : IsIsometricLine γ)
    (hσ : TauCeti.IsGeodesicSegment σ x₀ x₁) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    busemannPos γ (σ s) = (1 - s) * busemannPos γ x₀ + s * busemannPos γ x₁ := by
  have hpos := (concaveOn_busemannRay_comp hγ.isIsometricRay hσ).2 (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have hneg := (concaveOn_busemannRay_comp hγ.isIsometricRay_neg hσ).2 (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hσ.source, hσ.target] at hpos hneg
  rw [← busemannPos_def, ← busemannPos_def, ← busemannPos_def] at hpos
  rw [← busemannNeg_def, ← busemannNeg_def, ← busemannNeg_def,
    busemannNeg_eq_neg_busemannPos hγ, busemannNeg_eq_neg_busemannPos hγ,
    busemannNeg_eq_neg_busemannPos hγ] at hneg
  linarith

end CBBZero

/-! ### Asymptote co-rays in proper geodesic spaces -/

/-- In a proper geodesic metric space, for every isometric ray $\gamma$ and every point $x \in X$,
there exists an isometric ray $\rho$ starting at $\rho(0) = x$ calibrated by
$b_\gamma(\rho(s)) = b_\gamma(x) - s$ for all $s \ge 0$. -/
theorem exists_isIsometricRay_busemannRay_eq {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {γ : ℝ → X} (hγ : IsIsometricRay γ) (x : X) :
    ∃ ρ : ℝ → X, IsIsometricRay ρ ∧ ρ 0 = x ∧
      ∀ s : ℝ, 0 ≤ s → busemannRay γ (ρ s) = busemannRay γ x - s := by
  let L : ℕ → ℝ := fun k ↦ dist x (γ ((k : ℝ) + 1))
  choose σ hσ using fun k : ℕ ↦
    TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x (γ ((k : ℝ) + 1))
  let v : ℕ → ℝ → X := fun k s ↦
    if L k = 0 then x else σ k (projIcc (0 : ℝ) 1 zero_le_one (s / L k))
  have hv0 (k : ℕ) : v k 0 = x := by
    dsimp only [v]
    split_ifs with hL
    · rfl
    · simp only [zero_div, projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one), (hσ k).source]
  have hv_lip (k : ℕ) (s t : ℝ) : dist (v k s) (v k t) ≤ |s - t| := by
    dsimp only [v]
    split_ifs with hL
    · simp only [dist_self, abs_nonneg]
    · have hL_pos : 0 < L k := lt_of_le_of_ne dist_nonneg (Ne.symm hL)
      rw [(hσ k).dist_eq _ (projIcc (0 : ℝ) 1 zero_le_one (s / L k)).property
        _ (projIcc (0 : ℝ) 1 zero_le_one (t / L k)).property]
      calc |(projIcc (0 : ℝ) 1 zero_le_one (s / L k) : ℝ) -
              (projIcc (0 : ℝ) 1 zero_le_one (t / L k) : ℝ)| * L k
          ≤ |s / L k - t / L k| * L k :=
            mul_le_mul_of_nonneg_right (abs_projIcc_zero_one_sub_le _ _) hL_pos.le
        _ = |s - t| := by
            rw [← sub_div, abs_div, abs_of_pos hL_pos, div_mul_cancel₀ _ hL_pos.ne']
  have hvK (k : ℕ) (t : ℝ) : v k t ∈ closedBall x |t| := by
    simpa only [mem_closedBall, hv0 k, sub_zero] using hv_lip k t 0
  have hK : ∀ t : ℝ, ∀ ⦃w : ℕ → X⦄, (∀ n, w n ∈ closedBall x |t|) →
      ∃ y, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (w ∘ ψ) atTop (𝓝 y) := fun t _ hw ↦ by
    obtain ⟨y, -, ψ, hψ, hy⟩ := (isCompact_closedBall x |t|).tendsto_subseq hw
    exact ⟨y, ψ, hψ, hy⟩
  have hd : ∀ ⦃w₁ w₂ : ℕ → X⦄ ⦃y z : X⦄, Tendsto w₁ atTop (𝓝 y) → Tendsto w₂ atTop (𝓝 z) →
      edist y z ≤ liminf (fun n ↦ edist (w₁ n) (w₂ n)) atTop := fun _ _ _ _ hy hz ↦
    le_of_eq (hy.edist hz).liminf_eq.symm
  have hvω (s t : ℝ) : limsup (fun k ↦ edist (v k s) (v k t)) atTop ≤ edist s t := by
    rw [← limsup_const (f := (atTop : Filter ℕ)) (edist s t)]
    refine limsup_le_limsup <| Eventually.of_forall fun k ↦ ?_
    rw [edist_dist, edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hv_lip k s t)
  have hω (t : ℝ) : Tendsto (edist t) (𝓝 t) (𝓝 0) := by
    simpa only [edist_self, id_eq] using ((continuous_const (y := t)).edist continuous_id).tendsto t
  obtain ⟨ψ, hψ, ρ, hconv, -⟩ :=
    TauCeti.tendsto_subseq_of_limsup_edist_le hd hvK hK hvω hω
  have hρ0 : ρ 0 = x := tendsto_nhds_unique (hconv 0)
    (by simpa only [hv0] using (tendsto_const_nhds (x := x)))
  have hL_ev (R : ℝ) : ∀ᶠ j : ℕ in atTop, R < L (ψ j) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (R + dist x (γ 0))
    filter_upwards [eventually_ge_atTop N] with j hj
    have hj_ψ : (N : ℝ) ≤ (ψ j : ℝ) := by exact_mod_cast hj.trans (hψ.id_le j)
    have hk0 : (0 : ℝ) ≤ (ψ j : ℝ) + 1 := by positivity
    have h := neg_dist_le_dist_sub hγ x hk0
    dsimp only [L]
    linarith
  have hρ_ray : IsIsometricRay ρ := by
    intro s hs t ht
    have hev : (fun j : ℕ ↦ dist (v (ψ j) s) (v (ψ j) t)) =ᶠ[atTop] fun _ ↦ |s - t| := by
      filter_upwards [hL_ev (max s t)] with j hj
      have hsL : s < L (ψ j) := (le_max_left s t).trans_lt hj
      have htL : t < L (ψ j) := (le_max_right s t).trans_lt hj
      have hL_pos : 0 < L (ψ j) := hs.trans_lt hsL
      have hL_ne : L (ψ j) ≠ 0 := hL_pos.ne'
      have hsI : s / L (ψ j) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs hL_pos.le, (div_le_one hL_pos).2 hsL.le⟩
      have htI : t / L (ψ j) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht hL_pos.le, (div_le_one hL_pos).2 htL.le⟩
      dsimp only [v]
      simp only [hL_ne, ite_false, projIcc_of_mem zero_le_one hsI, projIcc_of_mem zero_le_one htI]
      rw [(hσ (ψ j)).dist_eq _ hsI _ htI, ← sub_div, abs_div, abs_of_pos hL_pos,
        div_mul_cancel₀ _ hL_ne]
    exact tendsto_nhds_unique ((hconv s).dist (hconv t)) (tendsto_const_nhds.congr' hev.symm)
  refine ⟨ρ, hρ_ray, hρ0, fun s hs ↦ le_antisymm ?_ ?_⟩
  · have htime : Tendsto (fun j : ℕ ↦ (ψ j : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).atTop_add tendsto_const_nhds
    have hbus_lim : Tendsto
        (fun j : ℕ ↦ dist (ρ s) (v (ψ j) s) +
          (dist x (γ ((ψ j : ℝ) + 1)) - ((ψ j : ℝ) + 1)) - s)
        atTop (𝓝 (busemannRay γ x - s)) := by
      have hd0 : Tendsto (fun j : ℕ ↦ dist (ρ s) (v (ψ j) s)) atTop (𝓝 0) := by
        simpa only [dist_self] using (tendsto_const_nhds (x := ρ s)).dist (hconv s)
      simpa only [zero_add, Function.comp_def] using
        (hd0.add ((tendsto_dist_sub_busemannRay hγ x).comp htime)).sub tendsto_const_nhds
    refine ge_of_tendsto hbus_lim ?_
    filter_upwards [hL_ev s] with j hj
    have hL_pos : 0 < L (ψ j) := hs.trans_lt hj
    have hL_ne : L (ψ j) ≠ 0 := hL_pos.ne'
    have hsI : s / L (ψ j) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs hL_pos.le, (div_le_one hL_pos).2 hj.le⟩
    have hv_rem : dist (v (ψ j) s) (γ ((ψ j : ℝ) + 1)) = L (ψ j) - s := by
      dsimp only [v]
      simp only [hL_ne, ite_false, projIcc_of_mem zero_le_one hsI]
      rw [(hσ (ψ j)).dist_apply_target hsI]
      change (1 - s / L (ψ j)) * L (ψ j) = L (ψ j) - s
      field_simp
    have hk0 : (0 : ℝ) ≤ (ψ j : ℝ) + 1 := by positivity
    have hle := busemannRay_le_dist_sub hγ (ρ s) hk0
    have htri := dist_triangle (ρ s) (v (ψ j) s) (γ ((ψ j : ℝ) + 1))
    dsimp only [L] at hv_rem
    linarith
  · have hlip := abs_busemannRay_sub_le hγ x (ρ s)
    have hd_xs : dist x (ρ s) = s := by
      rw [← hρ0, hρ_ray le_rfl hs, zero_sub, abs_neg, abs_of_nonneg hs]
    rw [hd_xs, abs_le] at hlip
    linarith

end Metric

/-! ### Milka–Burago–Gromov–Perelman splitting theorem for proper $\mathrm{CBB}(0)$ spaces -/

namespace TauCeti

section Splitting

variable {X : Type*} [MetricSpace X] [IsCBBZeroSpace X] {γ : ℝ → X}

/-- For an isometric line $\gamma$ in a pseudometric space, the zero horosphere
$\{ y \in X \mid b_\gamma^+(y) = 0 \}$ is nonempty, containing $\gamma(0)$. -/
theorem nonempty_busemannPos_eq_zero {Y : Type*} [PseudoMetricSpace Y] {γ : ℝ → Y}
    (hγ : Metric.IsIsometricLine γ) : Nonempty {y : Y // Metric.busemannPos γ y = 0} :=
  ⟨⟨γ 0, by simpa using Metric.busemannPos_apply_line hγ 0⟩⟩

/-- For an isometric line $\gamma$ in a proper pseudometric space, the zero horosphere
$\{ y \in X \mid b_\gamma^+(y) = 0 \}$ is a proper space under the restricted metric. -/
theorem properSpace_busemannPos_eq_zero {Y : Type*} [PseudoMetricSpace Y] [ProperSpace Y]
    {γ : ℝ → Y} (hγ : Metric.IsIsometricLine γ) :
    ProperSpace {y : Y // Metric.busemannPos γ y = 0} :=
  ProperSpace.of_isClosed (s := {y : Y | Metric.busemannPos γ y = 0})
    (isClosed_eq (Metric.lipschitzWith_one_busemannPos hγ).continuous continuous_const)

/-- In a $\mathrm{CBB}(0)$ pseudometric space, the zero horosphere
$\{ y \in X \mid b_\gamma^+(y) = 0 \}$ of an isometric line is geodesically convex. -/
theorem isGeodesicallyConvex_busemannPos_eq_zero {Y : Type*} [PseudoMetricSpace Y]
    [IsCBBZeroSpace Y] {γ : ℝ → Y} (hγ : Metric.IsIsometricLine γ) :
    Metric.IsGeodesicallyConvex {y : Y | Metric.busemannPos γ y = 0} := by
  rw [Metric.isGeodesicallyConvex_iff]
  intro σ x y hσ hx hy s hs
  rw [mem_ofPred_eq] at hx hy ⊢
  rw [Metric.busemannPos_geodesicSegment_eq hγ hσ hs, hx, hy]
  ring

/-- In a $\mathrm{CBB}(0)$ pseudometric space, the zero horosphere
$\{ y \in X \mid b_\gamma^+(y) = 0 \}$ of an isometric line is a geodesic space. -/
theorem isGeodesicSpace_busemannPos_eq_zero {Y : Type*} [PseudoMetricSpace Y]
    [IsCBBZeroSpace Y] {γ : ℝ → Y} (hγ : Metric.IsIsometricLine γ) :
    IsGeodesicSpace {y : Y // Metric.busemannPos γ y = 0} where
  exists_isGeodesicSegment y₀ y₁ := by
    obtain ⟨σ, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment y₀.val y₁.val
    have hmem (t : ℝ) :
        σ (projIcc (0 : ℝ) 1 zero_le_one t) ∈ {y : Y | Metric.busemannPos γ y = 0} :=
      (Metric.isGeodesicallyConvex_iff.1 (isGeodesicallyConvex_busemannPos_eq_zero hγ))
        hσ y₀.property y₁.property _ (projIcc (0 : ℝ) 1 zero_le_one t).property
    refine ⟨fun t ↦ ⟨σ (projIcc (0 : ℝ) 1 zero_le_one t), hmem t⟩, ?_, ?_, fun s hs t ht ↦ ?_⟩
    · ext; simp only [projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one), hσ.source]
    · ext; simp only [projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one), hσ.target]
    · simp only [Subtype.dist_eq, projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht]
      exact hσ.dist_eq s hs t ht

/-- In a $\mathrm{CBB}(0)$ pseudometric space, the zero horosphere
$\{ y \in X \mid b_\gamma^+(y) = 0 \}$ of an isometric line is itself a $\mathrm{CBB}(0)$ space. -/
theorem isCBBZeroSpace_busemannPos_eq_zero {Y : Type*} [PseudoMetricSpace Y]
    [IsCBBZeroSpace Y] {γ : ℝ → Y} (hγ : Metric.IsIsometricLine γ) :
    IsCBBZeroSpace {y : Y // Metric.busemannPos γ y = 0} := by
  let _ : IsGeodesicSpace {y : Y // Metric.busemannPos γ y = 0} :=
    isGeodesicSpace_busemannPos_eq_zero hγ
  exact IsCBBZeroSpace.of_isometry
    (f := (Subtype.val : {y : Y // Metric.busemannPos γ y = 0} → Y)) (fun _ _ ↦ rfl)

private lemma calibrated_line_eq_of_pos (hγ : Metric.IsIsometricLine γ) {x : X} {ℓ₁ ℓ₂ : ℝ → X}
    (hℓ₁ : Metric.IsIsometricLine ℓ₁) (hℓ₂ : Metric.IsIsometricLine ℓ₂) (h0₁ : ℓ₁ 0 = x)
    (h0₂ : ℓ₂ 0 = x)
    (hb₁ : ∀ s : ℝ, Metric.busemannPos γ (ℓ₁ s) = Metric.busemannPos γ x - s)
    (hb₂ : ∀ s : ℝ, Metric.busemannPos γ (ℓ₂ s) = Metric.busemannPos γ x - s)
    {R : ℝ} (hR : 0 < R) : ℓ₁ R = ℓ₂ R := by
  let σ₁ : ℝ → X := fun u ↦ ℓ₁ (AffineMap.lineMap (-R) R u)
  have hσ₁ : IsGeodesicSegment σ₁ (ℓ₁ (-R)) (ℓ₁ R) := hℓ₁.isGeodesicSegment_comp_lineMap (-R) R
  let σ₂ : ℝ → X := fun u ↦ if u ≤ 1 / 2 then ℓ₁ ((2 * u - 1) * R) else ℓ₂ ((2 * u - 1) * R)
  have hdist_end : dist (ℓ₁ (-R)) (ℓ₂ R) = 2 * R := by
    refine le_antisymm ?_ ?_
    · have h1 : dist (ℓ₁ (-R)) x = R := by
        rw [← h0₁, Metric.isIsometricLine_iff.1 hℓ₁ (-R) 0, sub_zero, abs_neg, abs_of_pos hR]
      have h2 : dist x (ℓ₂ R) = R := by
        rw [← h0₂, Metric.isIsometricLine_iff.1 hℓ₂ 0 R, zero_sub, abs_neg, abs_of_pos hR]
      linarith [dist_triangle (ℓ₁ (-R)) x (ℓ₂ R)]
    · have hlip := Metric.abs_busemannRay_sub_le hγ.isIsometricRay (ℓ₁ (-R)) (ℓ₂ R)
      simp only [← Metric.busemannPos_def, hb₁ (-R), hb₂ R] at hlip
      have hdiff : Metric.busemannPos γ x - -R - (Metric.busemannPos γ x - R) = 2 * R := by ring
      rwa [hdiff, abs_of_pos (by positivity)] at hlip
  have hσ₂ : IsGeodesicSegment σ₂ (ℓ₁ (-R)) (ℓ₂ R) := by
    refine isGeodesicSegment_of_dist_le ?_ ?_ fun u hu v hv huv ↦ ?_
    · simp only [σ₂, show (0 : ℝ) ≤ 1 / 2 by norm_num, ite_true]
      congr 1; ring
    · simp only [σ₂, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ite_false]
      congr 1; ring
    · rw [hdist_end]
      by_cases hv_half : v ≤ 1 / 2
      · have hu_half : u ≤ 1 / 2 := huv.trans hv_half
        simp only [σ₂, hu_half, hv_half, ite_true]
        rw [Metric.isIsometricLine_iff.1 hℓ₁, abs_of_nonpos (by nlinarith [hR.le])]
        ring_nf; exact le_rfl
      · have hnv : ¬ (v ≤ 1 / 2) := hv_half
        push Not at hv_half
        by_cases hu_half : u ≤ 1 / 2
        · simp only [σ₂, hu_half, hnv, ite_true, ite_false]
          have h1 : dist (ℓ₁ ((2 * u - 1) * R)) x = (1 - 2 * u) * R := by
            rw [← h0₁, Metric.isIsometricLine_iff.1 hℓ₁, sub_zero,
              abs_of_nonpos (by nlinarith [hR.le])]
            ring
          have h2 : dist x (ℓ₂ ((2 * v - 1) * R)) = (2 * v - 1) * R := by
            rw [← h0₂, Metric.isIsometricLine_iff.1 hℓ₂, zero_sub, abs_neg,
              abs_of_nonneg (by nlinarith [hR.le])]
          calc dist (ℓ₁ ((2 * u - 1) * R)) (ℓ₂ ((2 * v - 1) * R))
              ≤ dist (ℓ₁ ((2 * u - 1) * R)) x + dist x (ℓ₂ ((2 * v - 1) * R)) := dist_triangle ..
            _ = (v - u) * (2 * R) := by rw [h1, h2]; ring
        · simp only [σ₂, hu_half, hnv, ite_false]
          rw [Metric.isIsometricLine_iff.1 hℓ₂, abs_of_nonpos (by nlinarith [hR.le])]
          ring_nf; exact le_rfl
  have hmid : σ₁ (1 / 2) = σ₂ (1 / 2) := by
    simp only [σ₁, σ₂, le_rfl, ite_true, AffineMap.lineMap_apply_ring']
    congr 1; ring
  have heq := hσ₁.eqOn_of_apply_eq hσ₂ (s := 1 / 2) ⟨by norm_num, by norm_num⟩ hmid
    ⟨by norm_num, le_rfl⟩
  simpa only [σ₁, σ₂, AffineMap.lineMap_apply_one, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ite_false,
    show (2 * (1 : ℝ) - 1) * R = R by ring] using heq

private lemma calibrated_line_unique (hγ : Metric.IsIsometricLine γ) {x : X} {ℓ₁ ℓ₂ : ℝ → X}
    (hℓ₁ : Metric.IsIsometricLine ℓ₁) (hℓ₂ : Metric.IsIsometricLine ℓ₂) (h0₁ : ℓ₁ 0 = x)
    (h0₂ : ℓ₂ 0 = x)
    (hb₁ : ∀ s : ℝ, Metric.busemannPos γ (ℓ₁ s) = Metric.busemannPos γ x - s)
    (hb₂ : ∀ s : ℝ, Metric.busemannPos γ (ℓ₂ s) = Metric.busemannPos γ x - s) (s : ℝ) :
    ℓ₁ s = ℓ₂ s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hb_rev {ℓ : ℝ → X}
        (hb : ∀ r : ℝ, Metric.busemannPos γ (ℓ r) = Metric.busemannPos γ x - r) (t : ℝ) :
        Metric.busemannPos (fun r ↦ γ (-r)) (ℓ (-t)) =
          Metric.busemannPos (fun r ↦ γ (-r)) x - t := by
      rw [Metric.busemannPos_def, Metric.busemannPos_def, ← Metric.busemannNeg_def,
        ← Metric.busemannNeg_def, Metric.busemannNeg_eq_neg_busemannPos hγ,
        Metric.busemannNeg_eq_neg_busemannPos hγ, hb (-t)]
      ring
    simpa only [neg_neg] using calibrated_line_eq_of_pos hγ.neg hℓ₁.neg hℓ₂.neg
      (by simpa using h0₁) (by simpa using h0₂) (hb_rev hb₁) (hb_rev hb₂) (neg_pos.2 hs)
  · exact h0₁.trans h0₂.symm
  · exact calibrated_line_eq_of_pos hγ hℓ₁ hℓ₂ h0₁ h0₂ hb₁ hb₂ hs

variable [ProperSpace X]

private lemma exists_calibrated_line (hγ : Metric.IsIsometricLine γ) (x : X) :
    ∃ ℓ : ℝ → X, Metric.IsIsometricLine ℓ ∧ ℓ 0 = x ∧
      ∀ s : ℝ, Metric.busemannPos γ (ℓ s) = Metric.busemannPos γ x - s := by
  obtain ⟨ρ₁, hρ₁_ray, hρ₁0, hρ₁_bus⟩ :=
    Metric.exists_isIsometricRay_busemannRay_eq hγ.isIsometricRay x
  obtain ⟨ρ₂, hρ₂_ray, hρ₂0, hρ₂_bus⟩ :=
    Metric.exists_isIsometricRay_busemannRay_eq hγ.isIsometricRay_neg x
  let ℓ : ℝ → X := fun s ↦ if 0 ≤ s then ρ₁ s else ρ₂ (-s)
  have hℓ0 : ℓ 0 = x := by simp only [ℓ, le_rfl, ite_true, hρ₁0]
  have hℓ_bus (s : ℝ) : Metric.busemannPos γ (ℓ s) = Metric.busemannPos γ x - s := by
    dsimp only [ℓ]
    split_ifs with hs
    · exact hρ₁_bus s hs
    · push Not at hs
      have hneg := hρ₂_bus (-s) (by linarith)
      rw [← Metric.busemannNeg_def, ← Metric.busemannNeg_def,
        Metric.busemannNeg_eq_neg_busemannPos hγ, Metric.busemannNeg_eq_neg_busemannPos hγ] at hneg
      linarith
  have hℓ_line : Metric.IsIsometricLine ℓ := by
    rw [Metric.isIsometricLine_iff]
    intro s u
    wlog hsu : s ≤ u generalizing s u
    · rw [dist_comm, abs_sub_comm]
      exact this u s (le_of_not_ge hsu)
    by_cases hs : 0 ≤ s
    · have hu : 0 ≤ u := hs.trans hsu
      simp only [ℓ, hs, hu, ite_true]
      exact hρ₁_ray hs hu
    · have hns : ¬ (0 ≤ s) := hs
      push Not at hs
      by_cases hu : 0 ≤ u
      · rw [abs_of_nonpos (sub_nonpos.2 hsu), neg_sub]
        refine le_antisymm ?_ ?_
        · simp only [ℓ, hns, hu, ite_false, ite_true]
          have h1 : dist (ρ₂ (-s)) x = -s := by
            rw [← hρ₂0, hρ₂_ray (by linarith) le_rfl, sub_zero, abs_of_nonneg (by linarith)]
          have h2 : dist x (ρ₁ u) = u := by
            rw [← hρ₁0, hρ₁_ray le_rfl hu, zero_sub, abs_neg, abs_of_nonneg hu]
          linarith [dist_triangle (ρ₂ (-s)) x (ρ₁ u)]
        · have hlip := Metric.abs_busemannRay_sub_le hγ.isIsometricRay (ℓ s) (ℓ u)
          simp only [← Metric.busemannPos_def, hℓ_bus s, hℓ_bus u] at hlip
          have hdiff : Metric.busemannPos γ x - s - (Metric.busemannPos γ x - u) = u - s := by ring
          rwa [hdiff, abs_of_nonneg (by linarith)] at hlip
      · simp only [ℓ, hns, hu, ite_false]
        push Not at hu
        rw [hρ₂_ray (by linarith) (by linarith), neg_sub_neg, abs_sub_comm]
  exact ⟨ℓ, hℓ_line, hℓ0, hℓ_bus⟩

private noncomputable def cbbLine (hγ : Metric.IsIsometricLine γ) (x : X) : ℝ → X :=
  (exists_calibrated_line hγ x).choose

private lemma isIsometricLine_cbbLine (hγ : Metric.IsIsometricLine γ) (x : X) :
    Metric.IsIsometricLine (cbbLine hγ x) := (exists_calibrated_line hγ x).choose_spec.1

private lemma cbbLine_zero (hγ : Metric.IsIsometricLine γ) (x : X) : cbbLine hγ x 0 = x :=
  (exists_calibrated_line hγ x).choose_spec.2.1

private lemma busemannPos_cbbLine (hγ : Metric.IsIsometricLine γ) (x : X) (s : ℝ) :
    Metric.busemannPos γ (cbbLine hγ x s) = Metric.busemannPos γ x - s :=
  (exists_calibrated_line hγ x).choose_spec.2.2 s

private lemma cbbLine_add (hγ : Metric.IsIsometricLine γ) (x : X) (t u : ℝ) :
    cbbLine hγ (cbbLine hγ x t) u = cbbLine hγ x (t + u) := by
  have hshift : Metric.IsIsometricLine (fun r ↦ cbbLine hγ x (t + r)) :=
    Metric.isIsometricLine_iff.2 fun r₁ r₂ ↦ by
      rw [Metric.isIsometricLine_iff.1 (isIsometricLine_cbbLine hγ x)]; congr 1; ring
  refine calibrated_line_unique hγ (isIsometricLine_cbbLine hγ _) hshift
    (cbbLine_zero hγ _) (by simp) (busemannPos_cbbLine hγ _) (fun r ↦ ?_) u
  rw [busemannPos_cbbLine hγ x (t + r), busemannPos_cbbLine hγ x t]; ring

private lemma dist_cbbLine_sq_of_busemannPos_eq (hγ : Metric.IsIsometricLine γ) {x z : X}
    (hxz : Metric.busemannPos γ x = Metric.busemannPos γ z) (s : ℝ) :
    dist z (cbbLine hγ x s) ^ 2 = dist z x ^ 2 + s ^ 2 := by
  let f : ℝ → ℝ := fun r ↦ dist z (cbbLine hγ x r) ^ 2 - r ^ 2
  have hf_nonneg (r : ℝ) : 0 ≤ f r := by
    have hlip := Metric.abs_busemannRay_sub_le hγ.isIsometricRay (cbbLine hγ x r) z
    simp only [← Metric.busemannPos_def, busemannPos_cbbLine hγ x r, hxz] at hlip
    have hdiff : Metric.busemannPos γ z - r - Metric.busemannPos γ z = -r := by ring
    rw [hdiff, abs_neg, dist_comm] at hlip
    dsimp only [f]
    nlinarith [abs_nonneg r, sq_abs r]
  have hf_conc (a b θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
      (1 - θ) * f a + θ * f b ≤ f ((1 - θ) * a + θ * b) := by
    have hσ := (isIsometricLine_cbbLine hγ x).isGeodesicSegment_comp_lineMap a b
    have hcmp := hσ.le_dist_sq z hθ
    have hlen : dist (cbbLine hγ x a) (cbbLine hγ x b) ^ 2 = (a - b) ^ 2 := by
      rw [Metric.isIsometricLine_iff.1 (isIsometricLine_cbbLine hγ x) a b, sq_abs]
    have hline : AffineMap.lineMap a b θ = (1 - θ) * a + θ * b := by
      rw [AffineMap.lineMap_apply_ring']; ring
    rw [hlen, hline] at hcmp
    dsimp only [f]
    linarith [show ((1 - θ) * a + θ * b) ^ 2 =
      (1 - θ) * a ^ 2 + θ * b ^ 2 - θ * (1 - θ) * (a - b) ^ 2 by ring]
  have hf_ge (r : ℝ) : f 0 ≤ f r := by
    have hbound (n : ℕ) : (1 - 1 / ((n : ℝ) + 1)) * f 0 ≤ f r := by
      set θ : ℝ := 1 / ((n : ℝ) + 1)
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hθ0 : 0 ≤ θ := by positivity
      have hstep := hf_conc 0 (((n : ℝ) + 1) * r) θ ⟨hθ0, div_le_one_of_le₀ (by linarith) hn_pos.le⟩
      have harg : (1 - θ) * 0 + θ * (((n : ℝ) + 1) * r) = r := by dsimp only [θ]; field_simp; ring
      rw [harg] at hstep
      linarith [mul_nonneg hθ0 (hf_nonneg (((n : ℝ) + 1) * r))]
    have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 1)) * f 0) atTop (𝓝 (f 0)) := by
      simpa only [sub_zero, one_mul] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub
          tendsto_one_div_add_atTop_nhds_zero_nat).mul tendsto_const_nhds
    exact le_of_tendsto hlim (Eventually.of_forall hbound)
  have hf_le : f s ≤ f 0 := by
    have hmid := hf_conc s (-s) (1 / 2) ⟨by norm_num, by norm_num⟩
    have harg : (1 - (1 / 2 : ℝ)) * s + (1 / 2 : ℝ) * (-s) = 0 := by ring
    rw [harg] at hmid
    linarith [hf_ge (-s)]
  have hfeq : f s = f 0 := le_antisymm hf_le (hf_ge s)
  dsimp only [f] at hfeq
  rw [cbbLine_zero hγ x] at hfeq
  linarith

private lemma dist_cbbLine_sq_eq (hγ : Metric.IsIsometricLine γ)
    (y y' : {y : X // Metric.busemannPos γ y = 0}) (s t : ℝ) :
    dist (cbbLine hγ y.val s) (cbbLine hγ y'.val t) ^ 2 = dist y y' ^ 2 + (s - t) ^ 2 := by
  have h1 : dist y'.val (cbbLine hγ y.val t) ^ 2 = dist y'.val y.val ^ 2 + t ^ 2 :=
    dist_cbbLine_sq_of_busemannPos_eq hγ (y.property.trans y'.property.symm) t
  have hlevel_t : Metric.busemannPos γ (cbbLine hγ y'.val t) =
      Metric.busemannPos γ (cbbLine hγ y.val t) := by
    rw [busemannPos_cbbLine hγ y'.val t, busemannPos_cbbLine hγ y.val t, y.property, y'.property]
  have h2 : dist (cbbLine hγ y.val t) y'.val ^ 2 =
      dist (cbbLine hγ y.val t) (cbbLine hγ y'.val t) ^ 2 + t ^ 2 := by
    have h := dist_cbbLine_sq_of_busemannPos_eq hγ hlevel_t (-t)
    rw [cbbLine_add hγ y'.val t (-t), add_neg_cancel, cbbLine_zero hγ y'.val] at h
    simpa only [even_two.neg_pow] using h
  have h3 : dist (cbbLine hγ y'.val t) (cbbLine hγ y.val s) ^ 2 =
      dist (cbbLine hγ y'.val t) (cbbLine hγ y.val t) ^ 2 + (s - t) ^ 2 := by
    have h := dist_cbbLine_sq_of_busemannPos_eq hγ hlevel_t.symm (s - t)
    rwa [cbbLine_add hγ y.val t (s - t), add_sub_cancel] at h
  rw [dist_comm y'.val (cbbLine hγ y.val t), dist_comm y'.val y.val] at h1
  rw [dist_comm (cbbLine hγ y'.val t) (cbbLine hγ y.val s),
    dist_comm (cbbLine hγ y'.val t) (cbbLine hγ y.val t)] at h3
  rw [Subtype.dist_eq]
  linarith

/-- The Milka–Burago–Gromov–Perelman isometric splitting equivalence
$Y \times_{\ell^2} \mathbb{R} \simeq_i X$ for a proper $\mathrm{CBB}(0)$ metric space $X$
containing an isometric line $\gamma$, where $Y = \{ y \in X \mid b_\gamma^+(y) = 0 \}$. -/
noncomputable def cbbZeroSplittingIsometryEquiv (hγ : Metric.IsIsometricLine γ) :
    WithLp 2 ({y : X // Metric.busemannPos γ y = 0} × ℝ) ≃ᵢ X where
  toFun p := cbbLine hγ p.fst.val p.snd
  invFun x := WithLp.toLp 2
    (⟨cbbLine hγ x (Metric.busemannPos γ x), by rw [busemannPos_cbbLine hγ x, sub_self]⟩,
      -Metric.busemannPos γ x)
  left_inv p := by
    apply (WithLp.equiv 2 _).injective
    ext
    · simp only [WithLp.equiv_apply, WithLp.ofLp_fst,
        busemannPos_cbbLine hγ p.fst.val p.snd, p.fst.property, zero_sub,
        cbbLine_add hγ p.fst.val p.snd (-p.snd), add_neg_cancel, cbbLine_zero hγ p.fst.val]
    · simp only [WithLp.equiv_apply, WithLp.ofLp_snd,
        busemannPos_cbbLine hγ p.fst.val p.snd, p.fst.property, zero_sub, neg_neg]
  right_inv x := by
    simp only [WithLp.toLp_fst, WithLp.toLp_snd,
      cbbLine_add hγ x (Metric.busemannPos γ x) (-Metric.busemannPos γ x),
      add_neg_cancel, cbbLine_zero hγ x]
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    have hprod : dist p q = Real.sqrt (dist p.fst q.fst ^ 2 + (p.snd - q.snd) ^ 2) := by
      rw [WithLp.prod_dist_eq_add (by norm_num), Real.sqrt_eq_rpow]
      norm_num [Real.dist_eq, Real.rpow_two, sq_abs]
    rw [hprod, ← Real.sqrt_sq dist_nonneg, dist_cbbLine_sq_eq hγ p.fst q.fst p.snd q.snd]

/-- On the zero section $(y, 0)$, `cbbZeroSplittingIsometryEquiv` embeds $Y$ identically. -/
@[simp, grind =] theorem cbbZeroSplittingIsometryEquiv_zero (hγ : Metric.IsIsometricLine γ)
    (y : {y : X // Metric.busemannPos γ y = 0}) :
    cbbZeroSplittingIsometryEquiv hγ (WithLp.toLp 2 (y, 0)) = y.val := cbbLine_zero hγ y.val

/-- Along vertical fibers, `busemannPos γ` evaluates to $-t$. -/
@[simp, grind =] theorem busemannPos_cbbZeroSplittingIsometryEquiv (hγ : Metric.IsIsometricLine γ)
    (y : {y : X // Metric.busemannPos γ y = 0}) (t : ℝ) :
    Metric.busemannPos γ (cbbZeroSplittingIsometryEquiv hγ (WithLp.toLp 2 (y, t))) = -t := by
  change Metric.busemannPos γ (cbbLine hγ y.val t) = -t
  rw [busemannPos_cbbLine hγ y.val t, y.property, zero_sub]

/-- Second coordinate of `(cbbZeroSplittingIsometryEquiv hγ).symm x` equals $-b_\gamma^+(x)$. -/
@[simp, grind =] theorem cbbZeroSplittingIsometryEquiv_symm_snd (hγ : Metric.IsIsometricLine γ)
    (x : X) : ((cbbZeroSplittingIsometryEquiv hγ).symm x).snd = -Metric.busemannPos γ x := (rfl)

/-- First coordinate of `(cbbZeroSplittingIsometryEquiv hγ).symm` fixes points of $Y$. -/
@[simp, grind =] theorem cbbZeroSplittingIsometryEquiv_symm_fst (hγ : Metric.IsIsometricLine γ)
    (y : {y : X // Metric.busemannPos γ y = 0}) :
    ((cbbZeroSplittingIsometryEquiv hγ).symm y.val).fst = y := by
  ext
  change cbbLine hγ y.val (Metric.busemannPos γ y.val) = y.val
  rw [y.property, cbbLine_zero hγ y.val]

/-- Metric Splitting Theorem for Nonnegatively Curved Alexandrov Spaces: for any proper
$\mathrm{CBB}(0)$ metric space $X$ containing an isometric line $\gamma$, the zero horosphere
$Y = \{ y \in X \mid b_\gamma^+(y) = 0 \}$ is a nonempty proper $\mathrm{CBB}(0)$ space and there
exists an isometric equivalence $\Phi : Y \times_{\ell^2} \mathbb{R} \simeq_i X$ satisfying
$\Phi(y, 0) = y$ and $b_\gamma^+(\Phi(y, t)) = -t$ for all $y \in Y$ and $t \in \mathbb{R}$. -/
theorem exists_cbbZero_splitting (hγ : Metric.IsIsometricLine γ) :
    Nonempty {y : X // Metric.busemannPos γ y = 0} ∧
      ProperSpace {y : X // Metric.busemannPos γ y = 0} ∧
      IsCBBZeroSpace {y : X // Metric.busemannPos γ y = 0} ∧
      ∃ Φ : WithLp 2 ({y : X // Metric.busemannPos γ y = 0} × ℝ) ≃ᵢ X,
        (∀ y, Φ (WithLp.toLp 2 (y, 0)) = y.val) ∧
        (∀ y t, Metric.busemannPos γ (Φ (WithLp.toLp 2 (y, t))) = -t) :=
  ⟨nonempty_busemannPos_eq_zero hγ, properSpace_busemannPos_eq_zero hγ,
    isCBBZeroSpace_busemannPos_eq_zero hγ, cbbZeroSplittingIsometryEquiv hγ,
    cbbZeroSplittingIsometryEquiv_zero hγ, busemannPos_cbbZeroSplittingIsometryEquiv hγ⟩

end Splitting

end TauCeti
