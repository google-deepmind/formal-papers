module

public import PaperLib.Analysis.ODE.TravelingWaveWedge.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Dynamical Barriers, Clamping, and Comparison Lemmas for Traveling-Wave Wedges

This module provides reusable dynamical barrier, clamping, and comparison lemmas for Huang's
four-dimensional traveling-wave vector field `ODE.travWave4DField`. All results are proved
under standard Lean axioms.

## Main definitions

* `PaperLib.ODE.clampRect2D`: 1-Lipschitz coordinatewise clamping onto a closed rectangle in
  `ℝ × ℝ`.
* `PaperLib.ODE.clampedTravWave4DField`: globally Lipschitz clamped modification of
  `ODE.travWave4DField` on a thickened rectangle.

## Main results

* `PaperLib.ODE.clampRect2D_mem`, `PaperLib.ODE.clampRect2D_eq_self`,
  `PaperLib.ODE.lipschitzWith_clampRect2D`: range, fixed-point, and `1`-Lipschitz properties of
  `PaperLib.ODE.clampRect2D`.
* `PaperLib.ODE.clampedTravWave4DField_eq_travWave4DField`,
  `PaperLib.ODE.exists_clampedTravWave4DField_lipschitz`: box agreement and global Lipschitz
  regularity of `PaperLib.ODE.clampedTravWave4DField`.
* `PaperLib.ODE.abs_Y_le_of_travWave4D_box`: uniform `Y`-coordinate bound from global box
  confinement of `(X, W)`.
* `PaperLib.ODE.huangWedge_W_pos_on_Icc`, `PaperLib.ODE.huangWedge_backward_WZ_invariant`:
  Grönwall non-vanishing of `(W, Z)` and backward invariance of Huang's `(W, Z)` wedge.
* `PaperLib.ODE.huangWedge_backward_X_le`, `PaperLib.ODE.huangWedge_hit_right_Y_lt`,
  `PaperLib.ODE.huangWedge_hit_left_Y_gt`, `PaperLib.ODE.huangWedge_right_face_Y_lt`:
  backward maximum principle for `X` and strict exit signs on the right and left faces.
* `PaperLib.ODE.huangWedge_W_lt_ceiling`: forward ceiling bound
  `W(T) < 2 * huangWedgeSlope c d * W₀`.
* `PaperLib.ODE.huangWedge_predatorFree_crosses_left`: finite-time left-wall crossing along the
  predator-free face `W = Z = 0`.

## References

* W. Huang, *A geometric approach in the study of traveling wave solutions for some classes of
  non-monotone reaction–diffusion systems*, J. Differential Equations **260**(3) (2016),
  2190–2224, doi:10.1016/j.jde.2015.09.060.
* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

open Filter Set Topology

noncomputable section

namespace PaperLib.ODE

open _root_.ODE

/-! ### 1. 2D Rectangle Clamping -/

section ClampRect2D

/-- Coordinatewise clamping of a planar point `(x, y)` onto the rectangle
`[x₀, x₁] × [y₀, y₁]`. -/
@[expose] def clampRect2D (x₀ x₁ y₀ y₁ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (max x₀ (min x₁ p.1), max y₀ (min y₁ p.2))

/-- Pointwise evaluation of `PaperLib.ODE.clampRect2D`. -/
theorem clampRect2D_apply (x₀ x₁ y₀ y₁ : ℝ) (p : ℝ × ℝ) :
    clampRect2D x₀ x₁ y₀ y₁ p = (max x₀ (min x₁ p.1), max y₀ (min y₁ p.2)) := rfl

/-- Clamping lands in `Icc x₀ x₁ ×ˢ Icc y₀ y₁` whenever `x₀ ≤ x₁` and `y₀ ≤ y₁`. -/
theorem clampRect2D_mem {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (p : ℝ × ℝ) :
    clampRect2D x₀ x₁ y₀ y₁ p ∈ Icc x₀ x₁ ×ˢ Icc y₀ y₁ :=
  ⟨⟨le_max_left _ _, max_le hx (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le hy (min_le_left _ _)⟩⟩

/-- Clamping fixes every point already in `Icc x₀ x₁ ×ˢ Icc y₀ y₁`. -/
theorem clampRect2D_eq_self {x₀ x₁ y₀ y₁ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Icc x₀ x₁ ×ˢ Icc y₀ y₁) :
    clampRect2D x₀ x₁ y₀ y₁ p = p :=
  Prod.ext (by simp only [clampRect2D_apply, min_eq_right hp.1.2, max_eq_right hp.1.1])
    (by simp only [clampRect2D_apply, min_eq_right hp.2.2, max_eq_right hp.2.1])

private lemma abs_clamp1D_sub_le (a b x y : ℝ) :
    |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  rw [max_comm a (min b x), max_comm a (min b y)]
  refine (abs_max_sub_max_le_abs (min b x) (min b y) a).trans ?_
  rw [abs_le]
  rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
  · simp [min_eq_left hbx, min_eq_left hby]
  · rw [min_eq_left hbx, min_eq_right hyb]; constructor <;> linarith [le_abs_self (x - y)]
  · rw [min_eq_right hxb, min_eq_left hby]; constructor <;> linarith [neg_le_abs (x - y)]
  · rw [min_eq_right hxb, min_eq_right hyb]; exact ⟨neg_abs_le _, le_abs_self _⟩

/-- `PaperLib.ODE.clampRect2D` is `1`-Lipschitz on `ℝ × ℝ`. -/
theorem lipschitzWith_clampRect2D (x₀ x₁ y₀ y₁ : ℝ) :
    LipschitzWith 1 (clampRect2D x₀ x₁ y₀ y₁) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  simp only [NNReal.coe_one, one_mul, Prod.dist_eq, Real.dist_eq, clampRect2D_apply]
  exact max_le ((abs_clamp1D_sub_le x₀ x₁ p.1 q.1).trans (le_max_left _ _))
    ((abs_clamp1D_sub_le y₀ y₁ p.2 q.2).trans (le_max_right _ _))

end ClampRect2D

/-! ### 2. Clamped Globally-Lipschitz 4D Vector Field -/

section ClampedField

/-- Globally Lipschitz clamped modification of `ODE.travWave4DField`, clamping `(X, W)` to
`[x₀, x₁] × [w₀, w₁]` in the nonlinear terms. -/
@[expose] def clampedTravWave4DField (F₁ g : ℝ × ℝ → ℝ) (c d x₀ x₁ w₀ w₁ : ℝ)
    (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let q := clampRect2D x₀ x₁ w₀ w₁ (p.1, p.2.2.1)
  (c ^ 2 * (p.1 - p.2.1), F₁ q, (c ^ 2 / d) * (p.2.2.1 - p.2.2.2), q.2 * g q)

/-- Pointwise evaluation of `PaperLib.ODE.clampedTravWave4DField`. -/
theorem clampedTravWave4DField_apply (F₁ g : ℝ × ℝ → ℝ) (c d x₀ x₁ w₀ w₁ : ℝ)
    (p : ℝ × ℝ × ℝ × ℝ) :
    clampedTravWave4DField F₁ g c d x₀ x₁ w₀ w₁ p =
      let q := clampRect2D x₀ x₁ w₀ w₁ (p.1, p.2.2.1)
      (c ^ 2 * (p.1 - p.2.1), F₁ q, (c ^ 2 / d) * (p.2.2.1 - p.2.2.2), q.2 * g q) := rfl

/-- Inside the rectangle `Icc x₀ x₁ ×ˢ Icc w₀ w₁`, `PaperLib.ODE.clampedTravWave4DField` coincides
with `ODE.travWave4DField`. -/
theorem clampedTravWave4DField_eq_travWave4DField {F₁ g : ℝ × ℝ → ℝ}
    {c d x₀ x₁ w₀ w₁ : ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (hp : (p.1, p.2.2.1) ∈ Icc x₀ x₁ ×ˢ Icc w₀ w₁) :
    clampedTravWave4DField F₁ g c d x₀ x₁ w₀ w₁ p =
      travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d p := by
  simp only [clampedTravWave4DField_apply, clampRect2D_eq_self hp, travWave4DField_apply]

private lemma abs_sub_clamp1D_le_of_mem {a b δ x : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hx : x ∈ Icc (a - δ) (b + δ)) : |x - max a (min b x)| ≤ δ := by
  rcases le_total x b with hle | hge
  · rw [min_eq_right hle]
    rcases le_total a x with hax | hxa
    · rw [max_eq_right hax, sub_self, abs_zero]; exact hδ
    · rw [max_eq_left hxa, abs_of_nonpos (by linarith)]; linarith [hx.1]
  · rw [min_eq_left hge, max_eq_right hab, abs_of_nonneg (by linarith)]; linarith [hx.2]

private lemma exists_lip_on_compact_convex {f : ℝ × ℝ → ℝ} {Ω R : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hR_sub : R ⊆ Ω) (hR_comp : IsCompact R) (hR_conv : Convex ℝ R)
    (hf : ContDiffOn ℝ 1 f Ω) :
    ∃ C ≥ 0, ∀ x ∈ R, ∀ y ∈ R, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨C₀, hC₀⟩ :=
    hR_comp.exists_bound_of_continuousOn ((hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hR_sub)
  refine ⟨max C₀ 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  exact hR_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ ((hf.differentiableOn one_ne_zero z (hR_sub hz)).differentiableAt
      (hΩ.mem_nhds (hR_sub hz))).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ (hC₀ z hz).trans (le_max_left _ _)) hy hx

private lemma norm_lin_diff_le {α L M x₁ x₂ y₁ y₂ : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (hL : 2 * α ≤ L) (hx : |x₁ - x₂| ≤ M) (hy : |y₁ - y₂| ≤ M) :
    ‖α * (x₁ - y₁) - α * (x₂ - y₂)‖ ≤ L * M := by
  rw [show α * (x₁ - y₁) - α * (x₂ - y₂) = α * ((x₁ - x₂) - (y₁ - y₂)) by ring,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hα]
  calc α * |(x₁ - x₂) - (y₁ - y₂)|
      ≤ α * (|x₁ - x₂| + |y₁ - y₂|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hα
    _ ≤ α * (M + M) := mul_le_mul_of_nonneg_left (add_le_add hx hy) hα
    _ = (2 * α) * M := by ring
    _ ≤ L * M := mul_le_mul_of_nonneg_right hL hM

/-- Existence of a thickened rectangle inside `Ω` on which `ODE.clampedTravWave4DField` is
globally Lipschitz and continuous. -/
theorem exists_clampedTravWave4DField_lipschitz {F₁ g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {d c a u₁ W_max : ℝ} (hd : 0 < d) (hc : 0 < c) (hau : a < u₁) (hW : 0 < W_max)
    (hΩ_open : IsOpen Ω) (hΩ_sub : Icc a u₁ ×ˢ Icc 0 W_max ⊆ Ω)
    (hF₁_cd : ContDiffOn ℝ 1 F₁ Ω) (hg_cd : ContDiffOn ℝ 1 g Ω) :
    ∃ δ > 0, ∃ L > 0,
      Icc (a - δ) (u₁ + δ) ×ˢ Icc (-δ) (W_max + δ) ⊆ Ω ∧
      (∀ p q : ℝ × ℝ × ℝ × ℝ,
        ‖clampedTravWave4DField F₁ g c d (a - δ) (u₁ + δ) (-δ) (W_max + δ) p -
         clampedTravWave4DField F₁ g c d (a - δ) (u₁ + δ) (-δ) (W_max + δ) q‖ ≤
          L * ‖p - q‖) ∧
      Continuous (clampedTravWave4DField F₁ g c d (a - δ) (u₁ + δ) (-δ) (W_max + δ)) := by
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_thickening_subset_open hΩ_open hΩ_sub
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  let R : Set (ℝ × ℝ) := Icc (a - δ) (u₁ + δ) ×ˢ Icc (-δ) (W_max + δ)
  have hR_sub : R ⊆ Ω := fun q hq ↦ hr_sub <| Metric.mem_thickening_iff.mpr
    ⟨clampRect2D a u₁ 0 W_max q, clampRect2D_mem hau.le hW.le q, by
      rw [Prod.dist_eq]; simp only [clampRect2D_apply, Real.dist_eq]
      exact (max_le (abs_sub_clamp1D_le_of_mem hau.le hδ_pos.le hq.1)
        (abs_sub_clamp1D_le_of_mem hW.le hδ_pos.le (by simpa using hq.2))).trans_lt
        (half_lt_self hr_pos)⟩
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hR_conv : Convex ℝ R := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_lip_on_compact_convex hΩ_open hR_sub hR_comp hR_conv hF₁_cd
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_lip_on_compact_convex hΩ_open hR_sub hR_comp hR_conv
    (contDiff_snd.contDiffOn.mul hg_cd)
  let L : ℝ := max (2 * c ^ 2) (max C₁ (max (2 * (c ^ 2 / d)) C₂)) + 1
  have hL_pos : 0 < L := by
    have : 0 ≤ 2 * c ^ 2 := by positivity
    linarith [le_max_left (2 * c ^ 2) (max C₁ (max (2 * (c ^ 2 / d)) C₂))]
  have hLip : ∀ p q : ℝ × ℝ × ℝ × ℝ,
      ‖clampedTravWave4DField F₁ g c d (a - δ) (u₁ + δ) (-δ) (W_max + δ) p -
       clampedTravWave4DField F₁ g c d (a - δ) (u₁ + δ) (-δ) (W_max + δ) q‖ ≤
        L * ‖p - q‖ := by
    intro p q
    set cp := clampRect2D (a - δ) (u₁ + δ) (-δ) (W_max + δ) (p.1, p.2.2.1)
    set cq := clampRect2D (a - δ) (u₁ + δ) (-δ) (W_max + δ) (q.1, q.2.2.1)
    have hcp : cp ∈ R := clampRect2D_mem (by linarith) (by linarith) _
    have hcq : cq ∈ R := clampRect2D_mem (by linarith) (by linarith) _
    have hX_le : |p.1 - q.1| ≤ ‖p - q‖ := norm_fst_le (p - q)
    have hY_le : |p.2.1 - q.2.1| ≤ ‖p - q‖ :=
      (norm_fst_le (p.2 - q.2)).trans (norm_snd_le (p - q))
    have hW_le : |p.2.2.1 - q.2.2.1| ≤ ‖p - q‖ :=
      (norm_fst_le (p.2.2 - q.2.2)).trans ((norm_snd_le (p.2 - q.2)).trans (norm_snd_le (p - q)))
    have hZ_le : |p.2.2.2 - q.2.2.2| ≤ ‖p - q‖ :=
      (norm_snd_le (p.2.2 - q.2.2)).trans ((norm_snd_le (p.2 - q.2)).trans (norm_snd_le (p - q)))
    have hcl_lip : ‖cp - cq‖ ≤ ‖p - q‖ := by
      have h1 := (lipschitzWith_clampRect2D (a - δ) (u₁ + δ) (-δ) (W_max + δ)).dist_le_mul
        (p.1, p.2.2.1) (q.1, q.2.2.1)
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
      exact h1.trans (by rw [Prod.norm_def]; exact max_le hX_le hW_le)
    rw [clampedTravWave4DField_apply, clampedTravWave4DField_apply, Prod.mk_sub_mk, Prod.norm_def,
      Prod.mk_sub_mk, Prod.norm_def, Prod.mk_sub_mk, Prod.norm_def]
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · exact norm_lin_diff_le (sq_nonneg c) (norm_nonneg _)
        (by linarith [le_max_left (2 * c ^ 2) (max C₁ (max (2 * (c ^ 2 / d)) C₂))]) hX_le hY_le
    · have hL2 : C₁ ≤ L := by
        have := (le_max_left C₁ (max (2 * (c ^ 2 / d)) C₂)).trans (le_max_right (2 * c ^ 2) _)
        linarith
      exact (hC₁ cp hcp cq hcq).trans <|
        (mul_le_mul_of_nonneg_left hcl_lip hC₁_nn).trans
          (mul_le_mul_of_nonneg_right hL2 (norm_nonneg _))
    · have hL3 : 2 * (c ^ 2 / d) ≤ L := by
        have := (le_max_left (2 * (c ^ 2 / d)) C₂).trans
          ((le_max_right C₁ _).trans (le_max_right (2 * c ^ 2) _))
        linarith
      exact norm_lin_diff_le (by positivity) (norm_nonneg _) hL3 hW_le hZ_le
    · have hL4 : C₂ ≤ L := by
        have := (le_max_right (2 * (c ^ 2 / d)) C₂).trans
          ((le_max_right C₁ _).trans (le_max_right (2 * c ^ 2) _))
        linarith
      exact (hC₂ cp hcp cq hcq).trans <|
        (mul_le_mul_of_nonneg_left hcl_lip hC₂_nn).trans
          (mul_le_mul_of_nonneg_right hL4 (norm_nonneg _))
  have hCont : Continuous (clampedTravWave4DField F₁ g c d (a - δ) (u₁ + δ) (-δ) (W_max + δ)) := by
    have hLipWith : LipschitzWith (Real.toNNReal L)
        (clampedTravWave4DField F₁ g c d (a - δ) (u₁ + δ) (-δ) (W_max + δ)) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro p q
      simpa only [dist_eq_norm, Real.coe_toNNReal L hL_pos.le] using hLip p q
    exact hLipWith.continuous
  exact ⟨δ, hδ_pos, L, hL_pos, hR_sub, hLip, hCont⟩

end ClampedField

/-! ### 3. Coordinate Derivative and Boundary-Time Helpers -/

section Helpers

private lemma hasDerivAt_X {F₁ g : ℝ × ℝ → ℝ} {c d t : ℝ} {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : HasDerivAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) t) :
    HasDerivAt (fun s ↦ (Φ s).1) (c ^ 2 * ((Φ t).1 - (Φ t).2.1)) t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hΦ

private lemma hasDerivAt_Y {F₁ g : ℝ × ℝ → ℝ} {c d t : ℝ} {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : HasDerivAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) t) :
    HasDerivAt (fun s ↦ (Φ s).2.1) (F₁ ((Φ t).1, (Φ t).2.2.1)) t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hΦ)

private lemma hasDerivWithinAt_X {F₁ g : ℝ × ℝ → ℝ} {c d t : ℝ} {S : Set ℝ}
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : HasDerivWithinAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) S t) :
    HasDerivWithinAt (fun s ↦ (Φ s).1) (c ^ 2 * ((Φ t).1 - (Φ t).2.1)) S t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hΦ

private lemma hasDerivWithinAt_Y {F₁ g : ℝ × ℝ → ℝ} {c d t : ℝ} {S : Set ℝ}
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : HasDerivWithinAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) S t) :
    HasDerivWithinAt (fun s ↦ (Φ s).2.1) (F₁ ((Φ t).1, (Φ t).2.2.1)) S t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hΦ)

private lemma hasDerivWithinAt_W {F₁ g : ℝ × ℝ → ℝ} {c d t : ℝ} {S : Set ℝ}
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : HasDerivWithinAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) S t) :
    HasDerivWithinAt (fun s ↦ (Φ s).2.2.1)
      ((c ^ 2 / d) * ((Φ t).2.2.1 - (Φ t).2.2.2)) S t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hΦ))

private lemma hasDerivWithinAt_Z {F₁ g : ℝ × ℝ → ℝ} {c d t : ℝ} {S : Set ℝ}
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : HasDerivWithinAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) S t) :
    HasDerivWithinAt (fun s ↦ (Φ s).2.2.2) ((Φ t).2.2.1 * g ((Φ t).1, (Φ t).2.2.1)) S t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hΦ))

private lemma nhdsWithin_Ioc_neBot_of_lt {a b : ℝ} (h : a < b) : (𝓝[Ioc a b] a).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc h.ne]; exact left_mem_Icc.mpr h.le

private lemma nhdsWithin_Ico_neBot_of_lt {a b : ℝ} (h : a < b) : (𝓝[Ico a b] b).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h.ne]; exact right_mem_Icc.mpr h.le

private lemma exists_last_le_on_Icc {f : ℝ → ℝ} {a b v : ℝ} (hf : ContinuousOn f (Icc a b))
    (hex : ∃ t₀ ∈ Icc a b, f t₀ ≤ v) (hb : v < f b) :
    ∃ ts ∈ Ico a b, f ts = v ∧ ∀ t ∈ Ioc ts b, v < f t := by
  obtain ⟨t₀, ht₀, hft₀⟩ := hex
  let S : Set ℝ := Icc a b ∩ f ⁻¹' Iic v
  have hS_closed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨b, fun s hs ↦ hs.1.2⟩
  let ts : ℝ := sSup S
  have hts_mem : ts ∈ S := hS_closed.csSup_mem ⟨t₀, ht₀, hft₀⟩ hS_bdd
  have hts_lt : ts < b := lt_of_le_of_ne hts_mem.1.2 fun heq ↦ by
    have hle : f ts ≤ v := hts_mem.2; rw [heq] at hle; linarith
  have hgt : ∀ t ∈ Ioc ts b, v < f t := fun t ht ↦ by
    by_contra hle; push Not at hle
    have : t ≤ ts := le_csSup hS_bdd ⟨⟨hts_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩
    linarith [ht.1]
  have hts_ge : v ≤ f ts := by
    have htend : Tendsto f (𝓝[Ioc ts b] ts) (𝓝 (f ts)) :=
      (hf ts hts_mem.1).mono_left (nhdsWithin_mono ts (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc hts_mem.1.1 le_rfl)))
    have hne : (𝓝[Ioc ts b] ts).NeBot := nhdsWithin_Ioc_neBot_of_lt hts_lt
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt s hs).le)
  exact ⟨ts, ⟨hts_mem.1.1, hts_lt⟩, le_antisymm hts_mem.2 hts_ge, hgt⟩

end Helpers

/-! ### 4. Uniform `Y`-Bound from Global Box Confinement -/

section BoxYBound

/-- Uniform bound on `|Y(t)|` for any global trajectory of `ODE.travWave4DField` whose
`(X, W)` coordinates remain in `[a, u₁] × [0, W_max]` where `|F₁| ≤ M₁`. -/
theorem abs_Y_le_of_travWave4D_box {F₁ g : ℝ × ℝ → ℝ} {d c a u₁ W_max M₁ : ℝ}
    (hc : 0 < c) (ha : 0 ≤ a) (hau : a ≤ u₁) (hM₁ : 0 ≤ M₁)
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t : ℝ, HasDerivAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) t)
    (hX : ∀ t : ℝ, (Φ t).1 ∈ Icc a u₁)
    (hW : ∀ t : ℝ, (Φ t).2.2.1 ∈ Icc 0 W_max)
    (hF₁_bdd : ∀ X ∈ Icc a u₁, ∀ W ∈ Icc 0 W_max, |F₁ (X, W)| ≤ M₁) :
    ∀ t : ℝ, |(Φ t).2.1| ≤ u₁ + (u₁ - a) / c ^ 2 + M₁ := by
  intro t
  have hX_cont : Continuous (fun s ↦ (Φ s).1) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_X (hΦ s)).continuousAt
  have hY_cont : Continuous (fun s ↦ (Φ s).2.1) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_Y (hΦ s)).continuousAt
  obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (Φ s).1)
    (fun s ↦ c ^ 2 * ((Φ s).1 - (Φ s).2.1)) (show t < t + 1 by linarith)
    hX_cont.continuousOn (fun s _ ↦ hasDerivAt_X (hΦ s))
  have hYξ_eq : (Φ ξ).2.1 = (Φ ξ).1 - ((Φ (t + 1)).1 - (Φ t).1) / c ^ 2 := by
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    have h1 : c ^ 2 * ((Φ ξ).1 - (Φ ξ).2.1) = (Φ (t + 1)).1 - (Φ t).1 := by
      simpa only [add_sub_cancel_left, div_one] using hξ_slope
    field_simp [hc2]; linarith
  have hXξ_abs : |(Φ ξ).1| ≤ u₁ :=
    abs_le.mpr ⟨by linarith [(hX ξ).1, ha, hau], (hX ξ).2⟩
  have hXdiff_abs : |(Φ (t + 1)).1 - (Φ t).1| ≤ u₁ - a :=
    abs_le.mpr ⟨by linarith [(hX (t + 1)).1, (hX t).2], by linarith [(hX (t + 1)).2, (hX t).1]⟩
  have hYξ_abs : |(Φ ξ).2.1| ≤ u₁ + (u₁ - a) / c ^ 2 := by
    rw [hYξ_eq]
    calc |(Φ ξ).1 - ((Φ (t + 1)).1 - (Φ t).1) / c ^ 2|
        ≤ |(Φ ξ).1| + |((Φ (t + 1)).1 - (Φ t).1) / c ^ 2| := abs_sub _ _
      _ = |(Φ ξ).1| + |(Φ (t + 1)).1 - (Φ t).1| / c ^ 2 := by
          rw [abs_div, abs_of_pos (sq_pos_of_pos hc)]
      _ ≤ u₁ + (u₁ - a) / c ^ 2 :=
          add_le_add hXξ_abs (div_le_div_of_nonneg_right hXdiff_abs (sq_nonneg c))
  obtain ⟨η, _hη_mem, hη_slope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (Φ s).2.1)
    (fun s ↦ F₁ ((Φ s).1, (Φ s).2.2.1)) hξ_mem.1
    hY_cont.continuousOn (fun s _ ↦ hasDerivAt_Y (hΦ s))
  have hYdiff_eq : (Φ ξ).2.1 - (Φ t).2.1 = (ξ - t) * F₁ ((Φ η).1, (Φ η).2.2.1) := by
    have hne : ξ - t ≠ 0 := sub_ne_zero.mpr hξ_mem.1.ne'
    field_simp [hne] at hη_slope; linarith
  have hYdiff_abs : |(Φ t).2.1 - (Φ ξ).2.1| ≤ M₁ := by
    rw [abs_sub_comm, hYdiff_eq, abs_mul, abs_of_pos (sub_pos.mpr hξ_mem.1)]
    calc (ξ - t) * |F₁ ((Φ η).1, (Φ η).2.2.1)|
        ≤ (ξ - t) * M₁ := mul_le_mul_of_nonneg_left (hF₁_bdd _ (hX η) _ (hW η))
          (sub_pos.mpr hξ_mem.1).le
      _ ≤ 1 * M₁ := mul_le_mul_of_nonneg_right (by linarith [hξ_mem.2]) hM₁
      _ = M₁ := one_mul M₁
  calc |(Φ t).2.1| = |(Φ ξ).2.1 + ((Φ t).2.1 - (Φ ξ).2.1)| := by ring_nf
    _ ≤ |(Φ ξ).2.1| + |(Φ t).2.1 - (Φ ξ).2.1| := abs_add_le _ _
    _ ≤ u₁ + (u₁ - a) / c ^ 2 + M₁ := add_le_add hYξ_abs hYdiff_abs

end BoxYBound

/-! ### 5. Non-Vanishing of `(W, Z)` and Backward Wedge Invariance -/

section WedgeInvariance

/-- **Grönwall non-vanishing of `(W, Z)` inside the wedge**. If a trajectory of
`ODE.travWave4DField` satisfies `0 ≤ W`, `W / 2 ≤ Z ≤ m W`, and bounded `|g|` on `[t₁, t₂]`
with `W(t₀) > 0` at some `t₀ ∈ [t₁, t₂]`, then `W(t) > 0` for all `t ∈ [t₁, t₂]`. -/
theorem huangWedge_W_pos_on_Icc {F₁ g : ℝ × ℝ → ℝ} {d c t₁ t₂ M_g : ℝ}
    (hd : 0 < d) (hc : 0 < c) (_ht₁₂ : t₁ ≤ t₂) (hM : 0 ≤ M_g)
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) (Icc t₁ t₂) t)
    (hg_bdd : ∀ t ∈ Icc t₁ t₂, |g ((Φ t).1, (Φ t).2.2.1)| ≤ M_g)
    (hW_nn : ∀ t ∈ Icc t₁ t₂, 0 ≤ (Φ t).2.2.1)
    (hZ_lo : ∀ t ∈ Icc t₁ t₂, (Φ t).2.2.1 / 2 ≤ (Φ t).2.2.2)
    (hZ_hi : ∀ t ∈ Icc t₁ t₂, (Φ t).2.2.2 ≤ huangWedgeSlope c d * (Φ t).2.2.1)
    (hpos : ∃ t₀ ∈ Icc t₁ t₂, 0 < (Φ t₀).2.2.1) :
    ∀ t ∈ Icc t₁ t₂, 0 < (Φ t).2.2.1 := by
  obtain ⟨t₀, ht₀, hWt₀⟩ := hpos
  intro ts hts
  by_contra hnot
  have hWts : (Φ ts).2.2.1 = 0 := le_antisymm (not_lt.mp hnot) (hW_nn ts hts)
  have hZts : (Φ ts).2.2.2 = 0 := by
    have h1 := hZ_lo ts hts; have h2 := hZ_hi ts hts; rw [hWts] at h1 h2; linarith
  let h : ℝ → ℝ := fun s ↦ (Φ s).2.2.1 ^ 2 + (Φ s).2.2.2 ^ 2
  let K : ℝ := 3 * (c ^ 2 / d) + M_g
  have hcd_nn : 0 ≤ c ^ 2 / d := by positivity
  have hh_deriv : ∀ s ∈ Icc t₁ t₂, HasDerivWithinAt h
      (2 * (Φ s).2.2.1 * ((c ^ 2 / d) * ((Φ s).2.2.1 - (Φ s).2.2.2)) +
        2 * (Φ s).2.2.2 * ((Φ s).2.2.1 * g ((Φ s).1, (Φ s).2.2.1))) (Icc t₁ t₂) s :=
    fun s hs ↦ (((hasDerivWithinAt_W (hΦ s hs)).pow 2).add
      ((hasDerivWithinAt_Z (hΦ s hs)).pow 2)).congr_deriv (by ring)
  have hh_abs_le : ∀ s ∈ Icc t₁ t₂,
      |2 * (Φ s).2.2.1 * ((c ^ 2 / d) * ((Φ s).2.2.1 - (Φ s).2.2.2)) +
        2 * (Φ s).2.2.2 * ((Φ s).2.2.1 * g ((Φ s).1, (Φ s).2.2.1))| ≤ K * h s := by
    intro s hs
    set W := (Φ s).2.2.1; set Z := (Φ s).2.2.2; set gv := g ((Φ s).1, W)
    have hWZ : 2 * |W * Z| ≤ W ^ 2 + Z ^ 2 := by
      have hsq : 0 ≤ (|W| - |Z|) ^ 2 := sq_nonneg _
      rw [abs_mul]; nlinarith [sq_abs W, sq_abs Z]
    rw [show 2 * W * ((c ^ 2 / d) * (W - Z)) + 2 * Z * (W * gv) =
      2 * (c ^ 2 / d) * W ^ 2 - (c ^ 2 / d) * (2 * (W * Z)) + gv * (2 * (W * Z)) by ring]
    have ht1 : |2 * (c ^ 2 / d) * W ^ 2| ≤ 2 * (c ^ 2 / d) * (W ^ 2 + Z ^ 2) := by
      rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg Z]
    have ht2 : |(c ^ 2 / d) * (2 * (W * Z))| ≤ (c ^ 2 / d) * (W ^ 2 + Z ^ 2) := by
      rw [abs_mul, abs_of_nonneg hcd_nn, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hWZ hcd_nn
    have ht3 : |gv * (2 * (W * Z))| ≤ M_g * (W ^ 2 + Z ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul (hg_bdd s hs) hWZ (by positivity) hM
    calc |2 * (c ^ 2 / d) * W ^ 2 - (c ^ 2 / d) * (2 * (W * Z)) + gv * (2 * (W * Z))|
        ≤ |2 * (c ^ 2 / d) * W ^ 2 - (c ^ 2 / d) * (2 * (W * Z))| + |gv * (2 * (W * Z))| :=
          abs_add_le _ _
      _ ≤ (|2 * (c ^ 2 / d) * W ^ 2| + |(c ^ 2 / d) * (2 * (W * Z))|) + |gv * (2 * (W * Z))| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ K * h s := by dsimp only [K, h]; linarith
  have hhts : h ts = 0 := by simp [h, hWts, hZts]
  have hht₀_pos : 0 < h t₀ := by
    have : 0 < (Φ t₀).2.2.1 ^ 2 := sq_pos_of_pos hWt₀; linarith [sq_nonneg (Φ t₀).2.2.2]
  have hh_cont : ContinuousOn h (Icc t₁ t₂) := fun s hs ↦ (hh_deriv s hs).continuousWithinAt
  have hexp_mul_deriv : ∀ (α : ℝ) {a b : ℝ} (hsub : Icc a b ⊆ Icc t₁ t₂),
      ∀ s ∈ interior (Icc a b), HasDerivAt (fun u ↦ Real.exp (α * u) * h u)
        ((α * Real.exp (α * s)) * h s + Real.exp (α * s) *
          (2 * (Φ s).2.2.1 * ((c ^ 2 / d) * ((Φ s).2.2.1 - (Φ s).2.2.2)) +
            2 * (Φ s).2.2.2 * ((Φ s).2.2.1 * g ((Φ s).1, (Φ s).2.2.1)))) s := by
    intro α a b hsub s hs
    have hexp : HasDerivAt (fun u ↦ Real.exp (α * u)) (α * Real.exp (α * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul α).exp
    exact hexp.mul (((hh_deriv s (hsub (interior_subset hs))).mono
      (interior_subset.trans hsub)).hasDerivAt (isOpen_interior.mem_nhds hs))
  rcases le_total ts t₀ with hle | hge
  · have hsub : Icc ts t₀ ⊆ Icc t₁ t₂ := Icc_subset_Icc hts.1 ht₀.2
    have hanti : AntitoneOn (fun s ↦ Real.exp (-K * s) * h s) (Icc ts t₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc ts t₀)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hh_cont.mono hsub))
        (fun s hs ↦ (hexp_mul_deriv (-K) hsub s hs).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      rw [(hexp_mul_deriv (-K) hsub s hs).deriv]
      have hbd := (abs_le.mp (hh_abs_le s (hsub (interior_subset hs)))).2
      have hexp_pos : 0 < Real.exp (-K * s) := Real.exp_pos _
      nlinarith
    have hle' : Real.exp (-K * t₀) * h t₀ ≤ Real.exp (-K * ts) * h ts :=
      hanti (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    have hpos' : 0 < Real.exp (-K * t₀) * h t₀ := mul_pos (Real.exp_pos _) hht₀_pos
    rw [hhts, mul_zero] at hle'; linarith
  · have hsub : Icc t₀ ts ⊆ Icc t₁ t₂ := Icc_subset_Icc ht₀.1 hts.2
    have hmono : MonotoneOn (fun s ↦ Real.exp (K * s) * h s) (Icc t₀ ts) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ ts)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hh_cont.mono hsub))
        (fun s hs ↦ (hexp_mul_deriv K hsub s hs).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      rw [(hexp_mul_deriv K hsub s hs).deriv]
      have hbd := (abs_le.mp (hh_abs_le s (hsub (interior_subset hs)))).1
      have hexp_pos : 0 < Real.exp (K * s) := Real.exp_pos _
      nlinarith
    have hle' : Real.exp (K * t₀) * h t₀ ≤ Real.exp (K * ts) * h ts :=
      hmono (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge
    have hpos' : 0 < Real.exp (K * t₀) * h t₀ := mul_pos (Real.exp_pos _) hht₀_pos
    rw [hhts, mul_zero] at hle'; linarith

private lemma huangWedge_WZ_bounds_of_W_nonneg {F₁ g : ℝ × ℝ → ℝ} {d c t₁ a t₂ : ℝ}
    (hd : 0 < d) (hc : 0 < c) (ha₁ : t₁ ≤ a) (ha₂ : a ≤ t₂)
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) (Icc t₁ t₂) t)
    (hg_lo : ∀ t ∈ Icc t₁ t₂, -1 < g ((Φ t).1, (Φ t).2.2.1))
    (hg_hi : ∀ t ∈ Icc t₁ t₂, g ((Φ t).1, (Φ t).2.2.1) ≤ c ^ 2 / (4 * d))
    (hW_nn : ∀ t ∈ Icc a t₂, 0 ≤ (Φ t).2.2.1)
    (hZ₂_lo : (Φ t₂).2.2.1 / 2 ≤ (Φ t₂).2.2.2)
    (hZ₂_hi : (Φ t₂).2.2.2 ≤ huangWedgeSlope c d * (Φ t₂).2.2.1) :
    ∀ t ∈ Icc a t₂,
      (Φ t).2.2.1 / 2 ≤ (Φ t).2.2.2 ∧ (Φ t).2.2.2 ≤ huangWedgeSlope c d * (Φ t).2.2.1 := by
  have hsub : Icc a t₂ ⊆ Icc t₁ t₂ := Icc_subset_Icc ha₁ le_rfl
  set m : ℝ := huangWedgeSlope c d
  have hm_eq : (c ^ 2 / d) * m * (m - 1) = 1 := huangWedgeSlope_eq hc hd
  have hW_cont : ContinuousOn (fun s ↦ (Φ s).2.2.1) (Icc a t₂) := fun s hs ↦
    (hasDerivWithinAt_W (hΦ s (hsub hs))).continuousWithinAt.mono hsub
  have hZ_cont : ContinuousOn (fun s ↦ (Φ s).2.2.2) (Icc a t₂) := fun s hs ↦
    (hasDerivWithinAt_Z (hΦ s (hsub hs))).continuousWithinAt.mono hsub
  have hd_int : ∀ s ∈ interior (Icc a t₂),
      HasDerivAt (fun u ↦ (Φ u).2.2.1) ((c ^ 2 / d) * ((Φ s).2.2.1 - (Φ s).2.2.2)) s ∧
      HasDerivAt (fun u ↦ (Φ u).2.2.2) ((Φ s).2.2.1 * g ((Φ s).1, (Φ s).2.2.1)) s := fun s hs ↦
    ⟨((hasDerivWithinAt_W (hΦ s (hsub (interior_subset hs)))).mono
      (interior_subset.trans hsub)).hasDerivAt (isOpen_interior.mem_nhds hs),
     ((hasDerivWithinAt_Z (hΦ s (hsub (interior_subset hs)))).mono
      (interior_subset.trans hsub)).hasDerivAt (isOpen_interior.mem_nhds hs)⟩
  let r₁ : ℝ := c ^ 2 * m / d
  let G₁ : ℝ → ℝ := fun s ↦ Real.exp (-r₁ * s) * ((Φ s).2.2.2 - m * (Φ s).2.2.1)
  have hG₁_deriv : ∀ s ∈ interior (Icc a t₂), HasDerivAt G₁
      (Real.exp (-r₁ * s) * (Φ s).2.2.1 * (g ((Φ s).1, (Φ s).2.2.1) + 1)) s := by
    intro s hs
    have hexp : HasDerivAt (fun u ↦ Real.exp (-r₁ * u)) (-r₁ * Real.exp (-r₁ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-r₁)).exp
    refine (hexp.mul ((hd_int s hs).2.sub ((hd_int s hs).1.const_mul m))).congr_deriv ?_
    have hd0 : d ≠ 0 := hd.ne'
    dsimp only [Pi.sub_apply]
    have hstep : (-r₁ * Real.exp (-r₁ * s)) * ((Φ s).2.2.2 - m * (Φ s).2.2.1) +
        Real.exp (-r₁ * s) * ((Φ s).2.2.1 * g ((Φ s).1, (Φ s).2.2.1) -
          m * ((c ^ 2 / d) * ((Φ s).2.2.1 - (Φ s).2.2.2))) =
        Real.exp (-r₁ * s) * (Φ s).2.2.1 *
          (g ((Φ s).1, (Φ s).2.2.1) + (c ^ 2 / d) * m * (m - 1)) := by
      dsimp only [r₁]; field_simp [hd0]; ring
    rw [hstep, hm_eq]
  have hG₁_mono : MonotoneOn G₁ (Icc a t₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a t₂)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hZ_cont.sub (continuousOn_const.mul hW_cont)))
      (fun s hs ↦ (hG₁_deriv s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hG₁_deriv s hs).deriv]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hW_nn s (interior_subset hs)))
      (by linarith [hg_lo s (hsub (interior_subset hs))])
  let r₂ : ℝ := c ^ 2 / (2 * d)
  let G₂ : ℝ → ℝ := fun s ↦ Real.exp (-r₂ * s) * ((Φ s).2.2.2 - (Φ s).2.2.1 / 2)
  have hG₂_deriv : ∀ s ∈ interior (Icc a t₂), HasDerivAt G₂
      (Real.exp (-r₂ * s) * (Φ s).2.2.1 * (g ((Φ s).1, (Φ s).2.2.1) - c ^ 2 / (4 * d))) s := by
    intro s hs
    have hexp : HasDerivAt (fun u ↦ Real.exp (-r₂ * u)) (-r₂ * Real.exp (-r₂ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-r₂)).exp
    refine (hexp.mul ((hd_int s hs).2.sub ((hd_int s hs).1.div_const 2))).congr_deriv ?_
    have hd0 : d ≠ 0 := hd.ne'
    dsimp only [Pi.sub_apply, r₂]; field_simp [hd0]; ring
  have hG₂_anti : AntitoneOn G₂ (Icc a t₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a t₂)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hZ_cont.sub (hW_cont.div_const 2)))
      (fun s hs ↦ (hG₂_deriv s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hG₂_deriv s hs).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.exp_pos _).le (hW_nn s (interior_subset hs)))
      (by linarith [hg_hi s (hsub (interior_subset hs))])
  intro t ht
  constructor
  · have hGt : 0 ≤ G₂ t :=
      (mul_nonneg (Real.exp_pos _).le (by linarith)).trans
        (hG₂_anti ht (right_mem_Icc.mpr ha₂) ht.2)
    linarith [nonneg_of_mul_nonneg_right hGt (Real.exp_pos _)]
  · have hGt : G₁ t ≤ 0 := (hG₁_mono ht (right_mem_Icc.mpr ha₂) ht.2).trans
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
    linarith [nonpos_of_mul_nonpos_right hGt (Real.exp_pos _)]

/-- **Backward invariance of Huang's `(W, Z)` wedge**. If `-1 < g ≤ c² / (4 d)` and `|g| ≤ M_g`
along a trajectory of `ODE.travWave4DField` on `[t₁, t₂]`, and the endpoint `t₂` lies inside
`0 < W`, `W / 2 ≤ Z ≤ m W`, then the entire trajectory on `[t₁, t₂]` remains in that wedge. -/
theorem huangWedge_backward_WZ_invariant {F₁ g : ℝ × ℝ → ℝ} {d c t₁ t₂ M_g : ℝ}
    (hd : 0 < d) (hc : 0 < c) (ht₁₂ : t₁ ≤ t₂) (hM : 0 ≤ M_g)
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) (Icc t₁ t₂) t)
    (hg_lo : ∀ t ∈ Icc t₁ t₂, -1 < g ((Φ t).1, (Φ t).2.2.1))
    (hg_hi : ∀ t ∈ Icc t₁ t₂, g ((Φ t).1, (Φ t).2.2.1) ≤ c ^ 2 / (4 * d))
    (hg_bdd : ∀ t ∈ Icc t₁ t₂, |g ((Φ t).1, (Φ t).2.2.1)| ≤ M_g)
    (hW₂ : 0 < (Φ t₂).2.2.1)
    (hZ₂_lo : (Φ t₂).2.2.1 / 2 ≤ (Φ t₂).2.2.2)
    (hZ₂_hi : (Φ t₂).2.2.2 ≤ huangWedgeSlope c d * (Φ t₂).2.2.1) :
    ∀ t ∈ Icc t₁ t₂,
      0 < (Φ t).2.2.1 ∧ (Φ t).2.2.1 / 2 ≤ (Φ t).2.2.2 ∧
      (Φ t).2.2.2 ≤ huangWedgeSlope c d * (Φ t).2.2.1 := by
  have hW_cont : ContinuousOn (fun s ↦ (Φ s).2.2.1) (Icc t₁ t₂) := fun s hs ↦
    (hasDerivWithinAt_W (hΦ s hs)).continuousWithinAt
  have hW_pos : ∀ t ∈ Icc t₁ t₂, 0 < (Φ t).2.2.1 := by
    by_contra hnot; push Not at hnot
    obtain ⟨ts, hts_Ico, hWts_eq, hW_gt⟩ := exists_last_le_on_Icc hW_cont hnot hW₂
    have hW_nn_sub : ∀ t ∈ Icc ts t₂, 0 ≤ (Φ t).2.2.1 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact hWts_eq.ge
      · exact (hW_gt t ⟨hgt, ht.2⟩).le
    have hWZ_sub := huangWedge_WZ_bounds_of_W_nonneg hd hc hts_Ico.1 hts_Ico.2.le
      hΦ hg_lo hg_hi hW_nn_sub hZ₂_lo hZ₂_hi
    have hsub : Icc ts t₂ ⊆ Icc t₁ t₂ := Icc_subset_Icc hts_Ico.1 le_rfl
    have hts_pos := huangWedge_W_pos_on_Icc hd hc hts_Ico.2.le hM
      (fun t ht ↦ (hΦ t (hsub ht)).mono hsub) (fun t ht ↦ hg_bdd t (hsub ht))
      hW_nn_sub (fun t ht ↦ (hWZ_sub t ht).1) (fun t ht ↦ (hWZ_sub t ht).2)
      ⟨t₂, right_mem_Icc.mpr hts_Ico.2.le, hW₂⟩ ts (left_mem_Icc.mpr hts_Ico.2.le)
    linarith
  have hWZ := huangWedge_WZ_bounds_of_W_nonneg hd hc le_rfl ht₁₂
    hΦ hg_lo hg_hi (fun t ht ↦ (hW_pos t ht).le) hZ₂_lo hZ₂_hi
  exact fun t ht ↦ ⟨hW_pos t ht, (hWZ t ht).1, (hWZ t ht).2⟩

end WedgeInvariance

/-! ### 6. Backward Maximum Principle for `X` and Face Exit Signs -/

section MaximumPrincipleAndExit

/-- **Backward maximum principle for `X`**. If a trajectory on `(-∞, 0]` satisfies `X(t) → u₁`
as `t → -∞`, `X(0) ≤ u₁`, and `F₁(X(t), W(t)) < 0` whenever `X(t) ≥ u₁`, then `X(t) < u₁` for
all `t < 0`. -/
theorem huangWedge_backward_X_le {F₁ g : ℝ × ℝ → ℝ} {d c u₁ : ℝ}
    (hc : 0 < c) {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t ≤ (0 : ℝ), HasDerivWithinAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) (Iic 0) t)
    (hX_lim : Tendsto (fun t ↦ (Φ t).1) atBot (𝓝 u₁))
    (hX₀ : (Φ 0).1 ≤ u₁)
    (hF₁_neg : ∀ t ≤ (0 : ℝ), u₁ ≤ (Φ t).1 → F₁ ((Φ t).1, (Φ t).2.2.1) < 0) :
    ∀ t < (0 : ℝ), (Φ t).1 < u₁ := by
  have hX_cont : ContinuousOn (fun s ↦ (Φ s).1) (Iic 0) := fun s hs ↦
    (hasDerivWithinAt_X (hΦ s hs)).continuousWithinAt
  have hno_locMax : ∀ ts < (0 : ℝ), IsLocalMax (fun s ↦ (Φ s).1) ts → u₁ ≤ (Φ ts).1 → False := by
    intro ts hts_neg hmax hXts
    have hmem : Iic (0 : ℝ) ∈ 𝓝 ts := Iic_mem_nhds hts_neg
    have hXd := (hasDerivWithinAt_X (hΦ ts hts_neg.le)).hasDerivAt hmem
    have hYd := (hasDerivWithinAt_Y (hΦ ts hts_neg.le)).hasDerivAt hmem
    have hderiv0 : c ^ 2 * ((Φ ts).1 - (Φ ts).2.1) = 0 := by
      rw [← hXd.deriv]; exact hmax.deriv_eq_zero
    have hXY : (Φ ts).1 = (Φ ts).2.1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hderiv0).resolve_left (pow_ne_zero 2 hc.ne'))
    let f : ℝ → ℝ := fun s ↦ c ^ 2 * ((Φ s).1 - (Φ s).2.1)
    have hfd : HasDerivAt f (-c ^ 2 * F₁ ((Φ ts).1, (Φ ts).2.2.1)) ts :=
      ((hXd.sub hYd).const_mul (c ^ 2)).congr_deriv (by rw [hXY]; ring)
    have hD_pos : 0 < -c ^ 2 * F₁ ((Φ ts).1, (Φ ts).2.2.1) := by
      have := hF₁_neg ts hts_neg.le hXts; have := sq_pos_of_pos hc; nlinarith
    have hev_slope : ∀ᶠ s in 𝓝[≠] ts, 0 < slope f ts s :=
      (hasDerivAt_iff_tendsto_slope.mp hfd).eventually (Ioi_mem_nhds hD_pos)
    rw [eventually_nhdsWithin_iff] at hev_slope
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp
      ((hev_slope.and hmax).and (Iio_mem_nhds hts_neg))
    have hdist_sub : ∀ s ∈ Icc ts (ts + ε / 2), dist s ts < ε := fun s hs ↦ by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
    have hsub_Iic : Icc ts (ts + ε / 2) ⊆ Iic 0 := fun s hs ↦ (hε (hdist_sub s hs)).2.le
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (Φ s).1) f
      (show ts < ts + ε / 2 by linarith) (hX_cont.mono hsub_Iic) fun s hs ↦
        (hasDerivWithinAt_X (hΦ s (hsub_Iic (Ioo_subset_Icc_self hs)))).hasDerivAt
          (Iic_mem_nhds (hε (hdist_sub s (Ioo_subset_Icc_self hs))).2)
    have hfξ_pos : 0 < f ξ := by
      have hsl := (hε (hdist_sub ξ (Ioo_subset_Icc_self hξ_mem))).1.1 hξ_mem.1.ne'
      rw [slope_def_field, show f ts = 0 from hderiv0, sub_zero,
        div_pos_iff_of_pos_right (sub_pos.mpr hξ_mem.1)] at hsl
      exact hsl
    have hX_gt : (Φ ts).1 < (Φ (ts + ε / 2)).1 := by
      rw [hξ_slope, div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < ts + ε / 2 - ts)] at hfξ_pos
      linarith
    have hX_le := (hε (hdist_sub (ts + ε / 2) (right_mem_Icc.mpr (by linarith)))).1.2
    linarith
  by_contra hnot; push Not at hnot
  obtain ⟨t₀, ht₀_neg, ht₀_ge⟩ := hnot
  by_cases hgt : ∃ t₁ < (0 : ℝ), u₁ < (Φ t₁).1
  · obtain ⟨t₁, ht₁_neg, ht₁_gt⟩ := hgt
    obtain ⟨R₀, hR₀⟩ := (hX_lim.eventually (Iio_mem_nhds ht₁_gt)).exists_forall_of_atBot
    let R : ℝ := min R₀ (t₁ - 1)
    have hR_lt_t₁ : R < t₁ := (min_le_right _ _).trans_lt (by linarith)
    have hXR : (Φ R).1 < (Φ t₁).1 := hR₀ R (min_le_left _ _)
    obtain ⟨ts, hts_mem, hts_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (hR_lt_t₁.le.trans ht₁_neg.le)) (hX_cont.mono Icc_subset_Iic_self)
    have hXts_ge : (Φ t₁).1 ≤ (Φ ts).1 := hts_max ⟨hR_lt_t₁.le, ht₁_neg.le⟩
    have hts_gt_R : R < ts := lt_of_le_of_ne hts_mem.1 fun h ↦ by rw [← h] at hXts_ge; linarith
    have hts_lt_0 : ts < 0 := lt_of_le_of_ne hts_mem.2 fun h ↦ by rw [h] at hXts_ge; linarith
    exact hno_locMax ts hts_lt_0
      (Filter.eventually_of_mem (Icc_mem_nhds hts_gt_R hts_lt_0) fun _ hs ↦ hts_max hs)
      (ht₁_gt.le.trans hXts_ge)
  · push Not at hgt
    have hX_all_le : ∀ s ≤ (0 : ℝ), (Φ s).1 ≤ u₁ := fun s hs ↦
      (eq_or_lt_of_le hs).elim (fun h ↦ h ▸ hX₀) (hgt s)
    have hXt₀_eq : (Φ t₀).1 = u₁ := le_antisymm (hX_all_le t₀ ht₀_neg.le) ht₀_ge
    exact hno_locMax t₀ ht₀_neg
      (Filter.eventually_of_mem (Iic_mem_nhds ht₀_neg) fun s hs ↦ by
        dsimp only; rw [hXt₀_eq]; exact hX_all_le s hs) ht₀_ge

/-- **Finite-time right-face strict exit sign**. If `X(t) ≤ u₁` on `[t₀, T]` with `t₀ < T`,
`X(T) = u₁`, and `F₁(u₁, W(T)) < 0`, then `Y(T) < u₁`. -/
theorem huangWedge_hit_right_Y_lt {F₁ g : ℝ × ℝ → ℝ} {d c u₁ t₀ T : ℝ}
    (hc : 0 < c) (ht₀T : t₀ < T) {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t ∈ Icc t₀ T, HasDerivWithinAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) (Icc t₀ T) t)
    (hX_le : ∀ t ∈ Icc t₀ T, (Φ t).1 ≤ u₁)
    (hX_T : (Φ T).1 = u₁)
    (hF₁_neg : F₁ (u₁, (Φ T).2.2.1) < 0) :
    (Φ T).2.1 < u₁ := by
  have hT_mem : T ∈ Icc t₀ T := right_mem_Icc.mpr ht₀T.le
  have hX_cont : ContinuousOn (fun s ↦ (Φ s).1) (Icc t₀ T) := fun s hs ↦
    (hasDerivWithinAt_X (hΦ s hs)).continuousWithinAt
  have hXd_T := hasDerivWithinAt_X (hΦ T hT_mem)
  have hYd_T := hasDerivWithinAt_Y (hΦ T hT_mem)
  have hsub : Ico t₀ T ⊆ Icc t₀ T \ {T} := fun s hs ↦ ⟨⟨hs.1, hs.2.le⟩, hs.2.ne⟩
  have hX'_nonneg : 0 ≤ c ^ 2 * ((Φ T).1 - (Φ T).2.1) := by
    have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hXd_T).mono_left (nhdsWithin_mono T hsub)
    have hne : (𝓝[Ico t₀ T] T).NeBot := nhdsWithin_Ico_neBot_of_lt ht₀T
    refine ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (by linarith [hX_le s ⟨hs.1, hs.2.le⟩, hX_T]) (by linarith [hs.2])
  have hY_le : (Φ T).2.1 ≤ u₁ := by
    linarith [nonneg_of_mul_nonneg_right hX'_nonneg (sq_pos_of_pos hc), hX_T]
  refine lt_of_le_of_ne hY_le fun hY_eq ↦ ?_
  let f : ℝ → ℝ := fun s ↦ c ^ 2 * ((Φ s).1 - (Φ s).2.1)
  have hf_T : f T = 0 := by dsimp only [f]; rw [hX_T, hY_eq]; ring
  have hfd_T : HasDerivWithinAt f (-c ^ 2 * F₁ (u₁, (Φ T).2.2.1)) (Icc t₀ T) T :=
    ((hXd_T.sub hYd_T).const_mul (c ^ 2)).congr_deriv (by rw [hX_T, hY_eq]; ring)
  have hD_pos : 0 < -c ^ 2 * F₁ (u₁, (Φ T).2.2.1) := by have := sq_pos_of_pos hc; nlinarith
  have hev : ∀ᶠ s in 𝓝[Ico t₀ T] T, 0 < slope f T s :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hfd_T).mono_left (nhdsWithin_mono T hsub)).eventually
      (Ioi_mem_nhds hD_pos)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hev
  let t₁ : ℝ := max t₀ (T - ε / 2)
  have ht₁_lt : t₁ < T := max_lt ht₀T (by linarith)
  have ht₀_le_t₁ : t₀ ≤ t₁ := le_max_left _ _
  have hIcc_sub : Icc t₁ T ⊆ Icc t₀ T := Icc_subset_Icc ht₀_le_t₁ le_rfl
  obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (Φ s).1) f ht₁_lt
    (hX_cont.mono hIcc_sub) fun s hs ↦
      (hasDerivWithinAt_X (hΦ s (hIcc_sub (Ioo_subset_Icc_self hs)))).hasDerivAt
        (Icc_mem_nhds (ht₀_le_t₁.trans_lt hs.1) hs.2)
  have hξ_dist : dist ξ T < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ_mem.2)]
    linarith [le_max_right t₀ (T - ε / 2), hξ_mem.1]
  have hfξ_neg : f ξ < 0 := by
    have hsl_pos := hε hξ_dist ⟨ht₀_le_t₁.trans hξ_mem.1.le, hξ_mem.2⟩
    rw [slope_def_field, hf_T, sub_zero, div_pos_iff] at hsl_pos
    rcases hsl_pos with ⟨_, hpos⟩ | ⟨hneg, _⟩ <;> linarith [hξ_mem.2]
  have hX_lt : (Φ T).1 < (Φ t₁).1 := by
    rw [hξ_slope, div_neg_iff] at hfξ_neg
    rcases hfξ_neg with ⟨_, hneg⟩ | ⟨hneg, _⟩ <;> linarith [ht₁_lt]
  linarith [hX_le t₁ ⟨ht₀_le_t₁, ht₁_lt.le⟩, hX_T]

/-- **Finite-time left-face strict exit sign**. If `a ≤ X(t)` on `[t₀, T]` with `t₀ < T`,
`X(T) = a`, and `0 < F₁(a, W(T))`, then `a < Y(T)`. -/
theorem huangWedge_hit_left_Y_gt {F₁ g : ℝ × ℝ → ℝ} {d c a t₀ T : ℝ}
    (hc : 0 < c) (ht₀T : t₀ < T) {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t ∈ Icc t₀ T, HasDerivWithinAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) (Icc t₀ T) t)
    (hX_ge : ∀ t ∈ Icc t₀ T, a ≤ (Φ t).1)
    (hX_T : (Φ T).1 = a)
    (hF₁_pos : 0 < F₁ (a, (Φ T).2.2.1)) :
    a < (Φ T).2.1 := by
  let Ψ : ℝ → ℝ × ℝ × ℝ × ℝ := fun s ↦ (-(Φ s).1, -(Φ s).2.1, (Φ s).2.2.1, (Φ s).2.2.2)
  have hΨ : ∀ t ∈ Icc t₀ T, HasDerivWithinAt Ψ
      (travWave4DField (fun u v ↦ -F₁ (-u, v)) (fun u v ↦ v * g (-u, v)) c d (Ψ t))
      (Icc t₀ T) t := fun t ht ↦ by
    have hX := (hasDerivWithinAt_X (hΦ t ht)).neg
    have hY := (hasDerivWithinAt_Y (hΦ t ht)).neg
    have hW := hasDerivWithinAt_W (hΦ t ht)
    have hZ := hasDerivWithinAt_Z (hΦ t ht)
    refine (hX.prodMk (hY.prodMk (hW.prodMk hZ))).congr_deriv ?_
    simp only [Ψ, travWave4DField_apply, neg_neg]
    exact Prod.ext (by ring) rfl
  have hres := huangWedge_hit_right_Y_lt (F₁ := fun q ↦ -F₁ (-q.1, q.2))
    (g := fun q ↦ g (-q.1, q.2)) (u₁ := -a) hc ht₀T hΨ
    (fun t ht ↦ neg_le_neg (hX_ge t ht)) (by simp [Ψ,
      hX_T]) (by simpa [Ψ] using neg_lt_zero.mpr hF₁_pos)
  simpa [Ψ] using hres

/-- **Right-face strict exit sign at `t = 0`**. If `X(t) ≤ u₁` for all `t ≤ 0`, `X(0) = u₁`,
and `F₁(u₁, W(0)) < 0`, then `Y(0) < u₁`. -/
theorem huangWedge_right_face_Y_lt {F₁ g : ℝ × ℝ → ℝ} {d c u₁ : ℝ}
    (hc : 0 < c) {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t ≤ (0 : ℝ), HasDerivWithinAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) (Iic 0) t)
    (hX_le : ∀ t ≤ (0 : ℝ), (Φ t).1 ≤ u₁)
    (hX₀ : (Φ 0).1 = u₁)
    (hF₁_zero_neg : F₁ (u₁, (Φ 0).2.2.1) < 0) :
    (Φ 0).2.1 < u₁ :=
  huangWedge_hit_right_Y_lt hc (by norm_num : (-1 : ℝ) < 0)
    (fun t ht ↦ (hΦ t ht.2).mono Icc_subset_Iic_self)
    (fun t ht ↦ hX_le t ht.2) hX₀ hF₁_zero_neg

end MaximumPrincipleAndExit

/-! ### 7. Forward Ceiling Bound `W < 2 m W₀` -/

section ForwardCeiling

/-- **Forward ceiling bound `W(T) < 2 m W₀`**. If a trajectory inside `a ≤ X ≤ u₁`,
`W / 2 ≤ Z`, `Z < m W` on `[0, T)`, starts with `W(0) < W₀`, stays in `(0, 2 m W₀]` on `[0, T]`,
and `g ≤ 0` on `[a, u₁] × [W₀, 2 m W₀]`, then `W(T) < 2 m W₀`. -/
theorem huangWedge_W_lt_ceiling {F₁ g : ℝ × ℝ → ℝ} {d c a u₁ W₀ T : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hW₀ : 0 < W₀) (hT : 0 ≤ T)
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Φ
      (travWave4DField (fun u v ↦ F₁ (u, v)) (fun u v ↦ v * g (u, v)) c d (Φ t)) (Icc 0 T) t)
    (hX : ∀ t ∈ Icc 0 T, (Φ t).1 ∈ Icc a u₁)
    (hW_init : (Φ 0).2.2.1 < W₀)
    (hW_box : ∀ t ∈ Icc 0 T, (Φ t).2.2.1 ∈ Ioc 0 (2 * huangWedgeSlope c d * W₀))
    (hZ_lo : ∀ t ∈ Icc 0 T, (Φ t).2.2.1 / 2 ≤ (Φ t).2.2.2)
    (hZ_hi_strict : ∀ t ∈ Ico 0 T, (Φ t).2.2.2 < huangWedgeSlope c d * (Φ t).2.2.1)
    (hg_nonpos : ∀ X ∈ Icc a u₁, ∀ W ∈ Icc W₀ (2 * huangWedgeSlope c d * W₀), g (X, W) ≤ 0) :
    (Φ T).2.2.1 < 2 * huangWedgeSlope c d * W₀ := by
  set m : ℝ := huangWedgeSlope c d
  have hm_gt : 1 < m := one_lt_huangWedgeSlope hc hd
  by_contra hnot
  have hWT_eq : (Φ T).2.2.1 = 2 * m * W₀ :=
    le_antisymm (hW_box T (right_mem_Icc.mpr hT)).2 (not_lt.mp hnot)
  have hW_cont : ContinuousOn (fun s ↦ (Φ s).2.2.1) (Icc 0 T) := fun s hs ↦
    (hasDerivWithinAt_W (hΦ s hs)).continuousWithinAt
  have hZ_cont : ContinuousOn (fun s ↦ (Φ s).2.2.2) (Icc 0 T) := fun s hs ↦
    (hasDerivWithinAt_Z (hΦ s hs)).continuousWithinAt
  obtain ⟨ts, hts_Ico, hWts_eq, hW_gt⟩ := exists_last_le_on_Icc hW_cont
    ⟨0, left_mem_Icc.mpr hT, hW_init.le⟩ (by rw [hWT_eq]; nlinarith)
  have hsub : Icc ts T ⊆ Icc 0 T := Icc_subset_Icc hts_Ico.1 le_rfl
  have hZ_deriv : ∀ s ∈ interior (Icc ts T), HasDerivAt (fun u ↦ (Φ u).2.2.2)
      ((Φ s).2.2.1 * g ((Φ s).1, (Φ s).2.2.1)) s := fun s hs ↦
    ((hasDerivWithinAt_Z (hΦ s (hsub (interior_subset hs)))).mono
      (interior_subset.trans hsub)).hasDerivAt (isOpen_interior.mem_nhds hs)
  have hZ_anti : AntitoneOn (fun s ↦ (Φ s).2.2.2) (Icc ts T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ts T) (hZ_cont.mono hsub)
      (fun s hs ↦ (hZ_deriv s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    have hs' := interior_subset hs
    rw [(hZ_deriv s hs).deriv]
    have hWs_lo : W₀ ≤ (Φ s).2.2.1 :=
      (eq_or_lt_of_le hs'.1).elim (fun h ↦ h ▸ hWts_eq.ge) (fun hgt ↦ (hW_gt s ⟨hgt, hs'.2⟩).le)
    exact mul_nonpos_of_nonneg_of_nonpos (hW_box s (hsub hs')).1.le
      (hg_nonpos _ (hX s (hsub hs')) _ ⟨hWs_lo, (hW_box s (hsub hs')).2⟩)
  have hZ_le := hZ_anti (left_mem_Icc.mpr hts_Ico.2.le)
    (right_mem_Icc.mpr hts_Ico.2.le) hts_Ico.2.le
  have hZT_lo : m * W₀ ≤ (Φ T).2.2.2 := by
    have := hZ_lo T (right_mem_Icc.mpr hT); rw [hWT_eq] at this; linarith
  have hZts_hi : (Φ ts).2.2.2 < m * W₀ := by
    have := hZ_hi_strict ts hts_Ico; rwa [hWts_eq] at this
  linarith

end ForwardCeiling

/-! ### 8. Predator-Free Left-Wall Crossing -/

section PredatorFreeCrossing

/-- **Predator-free left-wall crossing**. Along the invariant predator-free face `W = Z = 0`, if
`F₁(X, 0) > 0` on `[a, u₁)` and a trajectory of the clamped system starts with
`a < X(0) < u₁ < Y(0)`, then `X` crosses below `a` in finite positive time without ever reaching
`u₁`. -/
theorem huangWedge_predatorFree_crosses_left {F₁ g : ℝ × ℝ → ℝ} {d c a u₁ W_max δ : ℝ}
    (_hd : 0 < d) (hc : 0 < c) (hau : a < u₁) (hW : 0 < W_max) (hδ : 0 < δ)
    (hF₁_bot : ∀ X ∈ Ico a u₁, 0 < F₁ (X, 0))
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t : ℝ, HasDerivAt Φ
      (clampedTravWave4DField F₁ g c d (a - δ) (u₁ + δ) (-δ) (W_max + δ) (Φ t)) t)
    (hW_zero : ∀ t : ℝ, (Φ t).2.2.1 = 0 ∧ (Φ t).2.2.2 = 0)
    (hX₀_lo : a < (Φ 0).1) (hX₀_hi : (Φ 0).1 < u₁) (hY₀ : u₁ < (Φ 0).2.1) :
    ∃ T > 0, (Φ T).1 < a ∧ ∀ t ∈ Icc 0 T, (Φ t).1 < u₁ := by
  have hX_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (Φ s).1) (c ^ 2 * ((Φ t).1 - (Φ t).2.1)) t :=
    fun t ↦ (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hΦ t)
  have hY_deriv_clamped : ∀ t : ℝ, HasDerivAt (fun s ↦ (Φ s).2.1)
      (F₁ (clampRect2D (a - δ) (u₁ + δ) (-δ) (W_max + δ) ((Φ t).1, (Φ t).2.2.1))) t := fun t ↦
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hΦ t))
  have hY_deriv_in : ∀ t : ℝ, (Φ t).1 ∈ Ico a u₁ →
      HasDerivAt (fun s ↦ (Φ s).2.1) (F₁ ((Φ t).1, 0)) t := fun t ht ↦ by
    have hmem : ((Φ t).1, (Φ t).2.2.1) ∈ Icc (a - δ) (u₁ + δ) ×ˢ Icc (-δ) (W_max + δ) := by
      rw [(hW_zero t).1]
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith, by linarith⟩⟩
    have hY := hY_deriv_clamped t
    rwa [clampRect2D_eq_self hmem, (hW_zero t).1] at hY
  have hX_cont : Continuous (fun s ↦ (Φ s).1) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hX_deriv s).continuousAt
  have hY_cont : Continuous (fun s ↦ (Φ s).2.1) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hY_deriv_clamped s).continuousAt
  have hlt_u₁ : ∀ b > (0 : ℝ), (∀ t ∈ Ico 0 b, a ≤ (Φ t).1) →
      ∀ t ∈ Icc 0 b, (Φ t).1 < u₁ := by
    intro b _hb hge
    by_contra hnot; push Not at hnot
    obtain ⟨t₀, ht₀, hXt₀⟩ := hnot
    let S : Set ℝ := Icc 0 b ∩ (fun s ↦ (Φ s).1) ⁻¹' Ici u₁
    have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
    have hS_closed : IsClosed S :=
      hX_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem ⟨t₀, ht₀, hXt₀⟩ hS_bdd
    have ht₁_ge : u₁ ≤ (Φ t₁).1 := ht₁_mem.2
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦ by
      rw [← h] at ht₁_ge; linarith
    have hX_lt_Ico : ∀ s ∈ Ico 0 t₁, (Φ s).1 < u₁ := fun s hs ↦ by
      by_contra hge'; push Not at hge'
      have : t₁ ≤ s := csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hge'⟩
      linarith [hs.2]
    have hY_mono : MonotoneOn (fun s ↦ (Φ s).2.1) (Icc 0 t₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁) hY_cont.continuousOn
        (fun s _ ↦ (hY_deriv_clamped s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hXs : (Φ s).1 ∈ Ico a u₁ :=
        ⟨hge s ⟨hs.1.le, hs.2.trans_le ht₁_mem.1.2⟩, hX_lt_Ico s ⟨hs.1.le, hs.2⟩⟩
      rw [(hY_deriv_in s hXs).deriv]; exact (hF₁_bot _ hXs).le
    have hX_anti : AntitoneOn (fun s ↦ (Φ s).1) (Icc 0 t₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁) hX_cont.continuousOn
        (fun s _ ↦ (hX_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [interior_Icc] at hs; rw [(hX_deriv s).deriv]
      have hYs := hY_mono (left_mem_Icc.mpr ht₁_pos.le) (Ioo_subset_Icc_self hs) hs.1.le
      have hXs := hX_lt_Ico s ⟨hs.1.le, hs.2⟩
      have := sq_pos_of_pos hc; nlinarith
    have hle' : (Φ t₁).1 ≤ (Φ 0).1 :=
      hX_anti (left_mem_Icc.mpr ht₁_pos.le) (right_mem_Icc.mpr ht₁_pos.le) ht₁_pos.le
    linarith
  have hex_below : ∃ t > (0 : ℝ), (Φ t).1 < a := by
    by_contra hnot; push Not at hnot
    have hge_all : ∀ t ≥ (0 : ℝ), a ≤ (Φ t).1 := fun t ht ↦
      (eq_or_lt_of_le ht).elim (fun h ↦ h ▸ hX₀_lo.le) (hnot t)
    have hlt_all : ∀ t ≥ (0 : ℝ), (Φ t).1 < u₁ := fun t ht ↦
      hlt_u₁ (t + 1) (by linarith) (fun s hs ↦ hge_all s hs.1) t ⟨ht, by linarith⟩
    have hY_mono : MonotoneOn (fun s ↦ (Φ s).2.1) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hY_cont.continuousOn
        (fun s _ ↦ (hY_deriv_clamped s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [interior_Ici] at hs
      have hXs : (Φ s).1 ∈ Ico a u₁ := ⟨hge_all s hs.le, hlt_all s hs.le⟩
      rw [(hY_deriv_in s hXs).deriv]; exact (hF₁_bot _ hXs).le
    let κ : ℝ := c ^ 2 * ((Φ 0).2.1 - u₁)
    have hκ_pos : 0 < κ := mul_pos (sq_pos_of_pos hc) (sub_pos.mpr hY₀)
    have hshift_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ (Φ r).1 + κ * r)
        (c ^ 2 * ((Φ s).1 - (Φ s).2.1) + κ) s := fun s ↦
      (hX_deriv s).add (by simpa only [mul_one] using (hasDerivAt_id' s).const_mul κ)
    have hshift_anti : AntitoneOn (fun s ↦ (Φ s).1 + κ * s) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (hX_cont.add (continuous_const.mul continuous_id)).continuousOn
        (fun s _ ↦ (hshift_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [interior_Ici] at hs; rw [(hshift_deriv s).deriv]
      have hYs := hY_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hs.le hs.le
      have hXs := hlt_all s hs.le
      have := sq_pos_of_pos hc; dsimp only [κ]; nlinarith
    let t_big : ℝ := ((Φ 0).1 - a) / κ + 1
    have ht_big_pos : 0 < t_big := by
      have : 0 < ((Φ 0).1 - a) / κ := div_pos (sub_pos.mpr hX₀_lo) hκ_pos
      dsimp only [t_big]; linarith
    have hle_big := hshift_anti (le_rfl : (0 : ℝ) ∈ Ici 0) ht_big_pos.le ht_big_pos.le
    have hmul : κ * t_big = (Φ 0).1 - a + κ := by dsimp only [t_big]; field_simp [hκ_pos.ne']
    linarith [hge_all t_big ht_big_pos.le]
  let A : Set ℝ := Ici 0 ∩ (fun s ↦ (Φ s).1) ⁻¹' Iic a
  obtain ⟨t_hit, ht_hit_pos, hXt_hit⟩ := hex_below
  have hA_bdd : BddBelow A := ⟨0, fun s hs ↦ hs.1⟩
  have hA_closed : IsClosed A :=
    hX_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  let T₁ : ℝ := sInf A
  have hT₁_mem : T₁ ∈ A := hA_closed.csInf_mem ⟨t_hit, ht_hit_pos.le, hXt_hit.le⟩ hA_bdd
  have hT₁_le : (Φ T₁).1 ≤ a := hT₁_mem.2
  have hT₁_pos : 0 < T₁ := lt_of_le_of_ne hT₁_mem.1 fun h ↦ by
    rw [← h] at hT₁_le; linarith
  have hX_gt_Ico : ∀ s ∈ Ico 0 T₁, a < (Φ s).1 := fun s hs ↦ by
    by_contra hle; push Not at hle
    have : T₁ ≤ s := csInf_le hA_bdd ⟨hs.1, hle⟩; linarith [hs.2]
  have hXT₁_ge : a ≤ (Φ T₁).1 := by
    have htend : Tendsto (fun s ↦ (Φ s).1) (𝓝[Ico 0 T₁] T₁) (𝓝 (Φ T₁).1) :=
      hX_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hne : (𝓝[Ico 0 T₁] T₁).NeBot := nhdsWithin_Ico_neBot_of_lt hT₁_pos
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs ↦ (hX_gt_Ico s hs).le)
  have hXT₁_eq : (Φ T₁).1 = a := le_antisymm hT₁_mem.2 hXT₁_ge
  have hX_lt_T₁ : ∀ t ∈ Icc 0 T₁, (Φ t).1 < u₁ :=
    hlt_u₁ T₁ hT₁_pos fun s hs ↦ (hX_gt_Ico s hs).le
  have hY_mono_T₁ : MonotoneOn (fun s ↦ (Φ s).2.1) (Icc 0 T₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T₁) hY_cont.continuousOn
      (fun s _ ↦ (hY_deriv_clamped s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hXs : (Φ s).1 ∈ Ico a u₁ :=
      ⟨(hX_gt_Ico s ⟨hs.1.le, hs.2⟩).le, hX_lt_T₁ s (Ioo_subset_Icc_self hs)⟩
    rw [(hY_deriv_in s hXs).deriv]; exact (hF₁_bot _ hXs).le
  have hYT₁_ge := hY_mono_T₁ (left_mem_Icc.mpr hT₁_pos.le) (right_mem_Icc.mpr hT₁_pos.le) hT₁_pos.le
  have hX'T₁_neg : c ^ 2 * ((Φ T₁).1 - (Φ T₁).2.1) < 0 := by
    have := sq_pos_of_pos hc; nlinarith [hXT₁_eq, hYT₁_ge, hY₀, hau]
  have hev_slope : ∀ᶠ s in 𝓝[≠] T₁, slope (fun s ↦ (Φ s).1) T₁ s < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp (hX_deriv T₁)).eventually (Iio_mem_nhds hX'T₁_neg)
  rw [eventually_nhdsWithin_iff] at hev_slope
  have hev_lt : ∀ᶠ s in 𝓝 T₁, (Φ s).1 < u₁ :=
    hX_cont.continuousAt.eventually (Iio_mem_nhds (by linarith [hXT₁_eq, hau]))
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp (hev_slope.and hev_lt)
  refine ⟨T₁ + ε / 2, by linarith, ?_, ?_⟩
  · have hdist : dist (T₁ + ε / 2) T₁ < ε := by
      rw [Real.dist_eq, show T₁ + ε / 2 - T₁ = ε / 2 by ring, abs_of_pos (half_pos hε_pos)]
      exact half_lt_self hε_pos
    have hsl_neg := (hε hdist).1 (by linarith : T₁ + ε / 2 ≠ T₁)
    rw [slope_def_field, hXT₁_eq, show T₁ + ε / 2 - T₁ = ε / 2 by ring, div_neg_iff] at hsl_neg
    rcases hsl_neg with ⟨_, hneg⟩ | ⟨hneg, _⟩ <;> linarith
  · intro t ht
    rcases le_total t T₁ with hle | hge
    · exact hX_lt_T₁ t ⟨ht.1, hle⟩
    · exact (hε (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [ht.2])).2

end PredatorFreeCrossing

end PaperLib.ODE

end
