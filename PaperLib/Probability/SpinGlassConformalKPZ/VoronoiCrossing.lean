module

public import PaperLib.Probability.SpinGlassConformalKPZ.HexLattice
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

import PaperLib.Probability.Percolation.BernoulliProduct

/-!
# Voronoi Crossing Exclusivity and Discrete-to-Continuous Bridge

2D Poincaré–Miranda intersection on `equilateralTriangle`, continuous Voronoi interior push-in on
`triangularOpenRegion`, exact shrunk-arc continuous crossing exclusivity, and the discrete-walk to
continuous-crossing extraction lemma.

## Main declarations

* `poincare_miranda_unitSquare`, `continuous_square_crossing_inter`.
* `equilateralSquareMap`, `bijOn_equilateralSquareMap`, `equilateralTriangle_crossing_inter`.
* `voronoiPushWeight`, `voronoiPushTarget`, `voronoiPushIn_mem_compl_flip`.
* `shrunkBottomArc`, `shrunkUpperLeftArc`, `shrunkRightArc`, `shrunkLowerLeftArc`,
  `disjoint_shrunk_triangularCrossingEvent`, `shrunk_triangularCrossingProb_add_le_one`.
* `mem_triangularCrossingEvent_of_discrete_walk`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology

namespace ProbabilityTheory

private lemma sqrt3_pos'' : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt3_sq'' : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

/-! ### 1. 2D Poincaré–Miranda and Continuous Crossing Intersection on `equilateralTriangle` -/

section PlanarCrossingIntersection

/-- **2D Poincaré–Miranda Theorem** on $[0, 1]^2$, deduced from Brouwer's fixed-point theorem. -/
theorem poincare_miranda_unitSquare {f : ℝ × ℝ → ℝ × ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hx0 : ∀ t ∈ Icc (0 : ℝ) 1, (f (0, t)).1 ≤ 0)
    (hx1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (f (1, t)).1)
    (hy0 : ∀ s ∈ Icc (0 : ℝ) 1, (f (s, 0)).2 ≤ 0)
    (hy1 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (f (s, 1)).2) :
    ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f p = (0, 0) := by
  let Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let cl : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hcl_mem : ∀ x, cl x ∈ Icc (0 : ℝ) 1 := fun _ ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ (cl (p.1 - (f p).1), cl (p.2 - (f p).2))
  have hg_cont : ContinuousOn g Q :=
    (hcl_cont.comp_continuousOn (continuousOn_fst.sub (continuous_fst.comp_continuousOn hf))).prodMk
      (hcl_cont.comp_continuousOn (continuousOn_snd.sub (continuous_snd.comp_continuousOn hf)))
  have hg_maps : MapsTo g Q Q := fun p _ ↦ ⟨hcl_mem _, hcl_mem _⟩
  have hQne : Q.Nonempty := ⟨((0 : ℝ), (0 : ℝ)), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc 0 1).prod (convex_Icc 0 1))
    hQne hg_cont hg_maps
  have hfix1 : cl (s - (f (s, t)).1) = s := congrArg Prod.fst hfix
  have hfix2 : cl (t - (f (s, t)).2) = t := congrArg Prod.snd hfix
  refine ⟨(s, t), ⟨hs, ht⟩, Prod.ext ?_ ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmin : min 1 (s - (f (s, t)).1) = 1 := by
        by_contra hne1
        have hlt1 : s - (f (s, t)).1 < 1 := by
          by_contra hge1; push Not at hge1; exact hne1 (min_eq_left hge1)
        have hge0 : 0 ≤ s - (f (s, t)).1 := by linarith [hs.1, hlt]
        have hm : cl (s - (f (s, t)).1) = s - (f (s, t)).1 := by
          simp only [cl, min_eq_right hlt1.le, max_eq_right hge0]
        linarith
      have hs1 : s = 1 := by
        rw [← hfix1]; simp only [cl, hmin, max_eq_right zero_le_one]
      subst hs1; linarith [hx1 t ht]
    · have hlt1 : s - (f (s, t)).1 < 1 := by linarith [hs.2]
      have hmax : max 0 (s - (f (s, t)).1) = 0 := by
        by_contra hne0
        have hge0 : 0 ≤ s - (f (s, t)).1 := by
          by_contra hlt0; push Not at hlt0; exact hne0 (max_eq_left hlt0.le)
        have hm : cl (s - (f (s, t)).1) = s - (f (s, t)).1 := by
          simp only [cl, min_eq_right hlt1.le, max_eq_right hge0]
        linarith
      have hs0 : s = 0 := by
        rw [← hfix1]; simp only [cl, min_eq_right hlt1.le, hmax]
      subst hs0; linarith [hx0 t ht]
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmin : min 1 (t - (f (s, t)).2) = 1 := by
        by_contra hne1
        have hlt1 : t - (f (s, t)).2 < 1 := by
          by_contra hge1; push Not at hge1; exact hne1 (min_eq_left hge1)
        have hge0 : 0 ≤ t - (f (s, t)).2 := by linarith [ht.1, hlt]
        have hm : cl (t - (f (s, t)).2) = t - (f (s, t)).2 := by
          simp only [cl, min_eq_right hlt1.le, max_eq_right hge0]
        linarith
      have ht1 : t = 1 := by
        rw [← hfix2]; simp only [cl, hmin, max_eq_right zero_le_one]
      subst ht1; linarith [hy1 s hs]
    · have hlt1 : t - (f (s, t)).2 < 1 := by linarith [ht.2]
      have hmax : max 0 (t - (f (s, t)).2) = 0 := by
        by_contra hne0
        have hge0 : 0 ≤ t - (f (s, t)).2 := by
          by_contra hlt0; push Not at hlt0; exact hne0 (max_eq_left hlt0.le)
        have hm : cl (t - (f (s, t)).2) = t - (f (s, t)).2 := by
          simp only [cl, min_eq_right hlt1.le, max_eq_right hge0]
        linarith
      have ht0 : t = 0 := by
        rw [← hfix2]; simp only [cl, min_eq_right hlt1.le, hmax]
      subst ht0; linarith [hy0 s hs]

/-- **Continuous square crossing intersection**: any continuous left-to-right curve and
bottom-to-top curve in $[0, 1]^2$ must intersect. -/
theorem continuous_square_crossing_inter {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hγ₁ : ContinuousOn γ₁ (Icc 0 1)) (hγ₂ : ContinuousOn γ₂ (Icc 0 1))
    (h₁Q : MapsTo γ₁ (Icc 0 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h₂Q : MapsTo γ₂ (Icc 0 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h₁0 : (γ₁ 0).1 = 0) (h₁1 : (γ₁ 1).1 = 1)
    (h₂0 : (γ₂ 0).2 = 0) (h₂1 : (γ₂ 1).2 = 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ₁ s = γ₂ t := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ ((γ₁ p.1).1 - (γ₂ p.2).1, (γ₂ p.2).2 - (γ₁ p.1).2)
  have hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ γ₁ p.1) (Icc 0 1 ×ˢ Icc 0 1) :=
      hγ₁.comp continuousOn_fst (fun _ hp ↦ hp.1)
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ γ₂ p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
      hγ₂.comp continuousOn_snd (fun _ hp ↦ hp.2)
    exact ((continuous_fst.comp_continuousOn h1).sub (continuous_fst.comp_continuousOn h2)).prodMk
      ((continuous_snd.comp_continuousOn h2).sub (continuous_snd.comp_continuousOn h1))
  obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hzero⟩ := poincare_miranda_unitSquare hf
    (fun t ht ↦ by simp only [f, h₁0]; linarith [(h₂Q ht).1.1])
    (fun t ht ↦ by simp only [f, h₁1]; linarith [(h₂Q ht).1.2])
    (fun s hs ↦ by simp only [f, h₂0]; linarith [(h₁Q hs).2.1])
    (fun s hs ↦ by simp only [f, h₂1]; linarith [(h₁Q hs).2.2])
  have h1 : (γ₁ s).1 = (γ₂ t).1 := sub_eq_zero.mp (congrArg Prod.fst hzero)
  have h2 : (γ₂ t).2 = (γ₁ s).2 := sub_eq_zero.mp (congrArg Prod.snd hzero)
  exact ⟨s, hs, t, ht, Prod.ext h1 h2.symm⟩

/-- Explicit bilinear homeomorphism from $[0, 1]^2$ onto `closure equilateralTriangle` sending the
four sides to $[0, 1]$, $[1, \tau]$, $[(1 - x)\tau, \tau]$, and $[0, (1 - x)\tau]$. -/
def equilateralSquareMap (x : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((1 - p.2) * p.1 : ℝ) + ((p.2 * (1 - x + x * p.1) : ℝ) : ℂ) * equilateralTopVertex

/-- Definitional expansion of `equilateralSquareMap`. -/
theorem equilateralSquareMap_def (x : ℝ) (p : ℝ × ℝ) : equilateralSquareMap x p =
    ((1 - p.2) * p.1 : ℝ) + ((p.2 * (1 - x + x * p.1) : ℝ) : ℂ) * equilateralTopVertex := rfl

/-- Evaluation of `equilateralSquareMap` on the bottom side `v = 0`. -/
@[simp] theorem equilateralSquareMap_zero_snd (x u : ℝ) :
    equilateralSquareMap x (u, 0) = (u : ℂ) := by
  simp [equilateralSquareMap_def]

/-- `equilateralSquareMap x` is continuous. -/
theorem continuous_equilateralSquareMap (x : ℝ) : Continuous (equilateralSquareMap x) := by
  unfold equilateralSquareMap; fun_prop

/-- Barycentric coordinates of `equilateralSquareMap x (u, v)`. -/
private lemma equilateralSquareMap_bary (x : ℝ) (p : ℝ × ℝ) :
    (equilateralSquareMap x p).im = (Real.sqrt 3 / 2) * (p.2 * (1 - x + x * p.1)) ∧
    (equilateralSquareMap x p).re - (equilateralSquareMap x p).im / Real.sqrt 3 =
      (1 - p.2) * p.1 ∧
    (equilateralSquareMap x p).re + (equilateralSquareMap x p).im / Real.sqrt 3 =
      (1 - p.2) * p.1 + p.2 * (1 - x + x * p.1) := by
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos''.ne'
  have hre : (equilateralSquareMap x p).re =
      (1 - p.2) * p.1 + (p.2 * (1 - x + x * p.1)) / 2 := by
    simp [equilateralSquareMap_def, Complex.mul_re]; ring
  have him : (equilateralSquareMap x p).im =
      (Real.sqrt 3 / 2) * (p.2 * (1 - x + x * p.1)) := by
    simp [equilateralSquareMap_def, Complex.mul_im]; ring
  have hdiv : (equilateralSquareMap x p).im / Real.sqrt 3 =
      (p.2 * (1 - x + x * p.1)) / 2 := by rw [him]; field_simp
  exact ⟨him, by rw [hre, hdiv]; ring, by rw [hre, hdiv]; ring⟩

/-- For $x \in (0, 1)$, `equilateralSquareMap x` maps $[0, 1]^2$ bijectively onto
`closure equilateralTriangle`. -/
theorem bijOn_equilateralSquareMap {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    BijOn (equilateralSquareMap x) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (closure equilateralTriangle) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, v⟩ ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
    rw [closure_equilateralTriangle]
    obtain ⟨h1, h2, h3⟩ := equilateralSquareMap_bary x (u, v)
    have hpos : 0 < 1 - x + x * u := by nlinarith [hx.1, hx.2]
    have hle1 : 1 - x + x * u ≤ 1 := by nlinarith [hx.1, hu1]
    have hterm1 : (1 - v) * u ≤ 1 - v := by nlinarith [hv1, hu1]
    have hterm2 : v * (1 - x + x * u) ≤ v := by nlinarith [hv0, hle1]
    refine ⟨by rw [h1]; positivity, by rw [h2]; nlinarith, by rw [h3]; linarith⟩
  · rintro ⟨u₁, v₁⟩ ⟨⟨hu₁0, hu₁1⟩, ⟨hv₁0, hv₁1⟩⟩ ⟨u₂, v₂⟩ ⟨⟨hu₂0, hu₂1⟩, ⟨hv₂0, hv₂1⟩⟩ heq
    obtain ⟨ha1, ha2, -⟩ := equilateralSquareMap_bary x (u₁, v₁)
    obtain ⟨hb1, hb2, -⟩ := equilateralSquareMap_bary x (u₂, v₂)
    have h1 : (1 - v₁) * u₁ = (1 - v₂) * u₂ := by rw [← ha2, ← hb2, heq]
    have h2 : v₁ * (1 - x + x * u₁) = v₂ * (1 - x + x * u₂) := by
      have him := congrArg Complex.im heq
      rw [ha1, hb1] at him
      exact mul_left_cancel₀ (by positivity : Real.sqrt 3 / 2 ≠ 0) him
    have hu_eq : u₁ = u₂ := by
      by_contra hne
      have hcontra : ∀ {a₁ b₁ a₂ b₂ : ℝ},
          0 ≤ a₁ → a₁ < a₂ → 0 ≤ b₁ → b₁ ≤ 1 → 0 ≤ b₂ → b₂ ≤ 1 →
          (1 - b₁) * a₁ = (1 - b₂) * a₂ →
          b₁ * (1 - x + x * a₁) = b₂ * (1 - x + x * a₂) → False := by
        intro a₁ b₁ a₂ b₂ ha₁0 hlt hb₁0 hb₁1 hb₂0 hb₂1 he1 he2
        have hp1 : 0 < 1 - x + x * a₁ := by nlinarith [hx.1, hx.2]
        have hp2 : 1 - x + x * a₁ < 1 - x + x * a₂ := by nlinarith [hx.1]
        rcases eq_or_lt_of_le hb₁0 with rfl | hb₁pos
        · have hb₂0' : b₂ = 0 := by nlinarith
          subst hb₂0'; linarith
        · have hblt : b₂ < b₁ := by nlinarith
          nlinarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hcontra hu₁0 hlt hv₁0 hv₁1 hv₂0 hv₂1 h1 h2
      · exact hcontra hu₂0 hgt hv₂0 hv₂1 hv₁0 hv₁1 h1.symm h2.symm
    subst hu_eq
    have hp : 0 < 1 - x + x * u₁ := by nlinarith [hx.1, hx.2]
    exact Prod.ext rfl (mul_right_cancel₀ hp.ne' h2)
  · intro z hz
    rw [closure_equilateralTriangle] at hz
    set w₁ : ℝ := z.re - z.im / Real.sqrt 3
    set w₂ : ℝ := 2 * z.im / Real.sqrt 3
    have hw₁ : 0 ≤ w₁ := hz.2.1
    have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith [hz.1]) sqrt3_pos''.le
    have hw12 : w₁ + w₂ ≤ 1 := by
      have hsum : w₁ + w₂ = z.re + z.im / Real.sqrt 3 := by
        simp only [w₁, w₂]; ring
      linarith [hz.2.2]
    set b : ℝ := 1 - x - w₂ - x * w₁
    set D : ℝ := b ^ 2 + 4 * x * (1 - x) * w₁
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have h4 : 0 ≤ 4 * x * (1 - x) * w₁ := by
      have hx0 : 0 ≤ x := hx.1.le
      have h1x0 : 0 ≤ 1 - x := h1x.le
      positivity
    have hD0 : 0 ≤ D := by linarith [sq_nonneg b, h4]
    set u : ℝ := (-b + Real.sqrt D) / (2 * x)
    have hquad : x * u ^ 2 + b * u - (1 - x) * w₁ = 0 := by
      have hxne : x ≠ 0 := hx.1.ne'
      have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0
      have hnum : (-b + Real.sqrt D) ^ 2 + 2 * b * (-b + Real.sqrt D) =
          Real.sqrt D ^ 2 - b ^ 2 := by ring
      have hsub : Real.sqrt D ^ 2 - b ^ 2 = 4 * x * (1 - x) * w₁ := by
        rw [hsq]; simp only [D]; ring
      calc x * u ^ 2 + b * u - (1 - x) * w₁
          = ((-b + Real.sqrt D) ^ 2 + 2 * b * (-b + Real.sqrt D) -
              4 * x * (1 - x) * w₁) / (4 * x) := by
            simp only [u]; field_simp; ring
        _ = 0 := by rw [hnum, hsub, sub_self, zero_div]
    have hu0 : 0 ≤ u := by
      have habs : |b| ≤ Real.sqrt D := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [h4])
      have hnum : 0 ≤ -b + Real.sqrt D := by linarith [le_abs_self b, habs]
      exact div_nonneg hnum (by linarith [hx.1])
    have hu1 : u ≤ 1 := by
      have hrhs : 0 ≤ 2 * x + b := by
        simp only [b]
        have h1 : x * w₁ ≤ x := by nlinarith [hx.1, hw₁, hw₂, hw12]
        have h2 : w₂ ≤ 1 - w₁ := by linarith
        nlinarith [hx.1, hx.2, hw₁]
      have hsqD : D ≤ (2 * x + b) ^ 2 := by
        have hdiff : (2 * x + b) ^ 2 - D = 4 * x * (1 - w₁ - w₂) := by
          simp only [D, b]; ring
        have hpos : 0 ≤ 4 * x * (1 - w₁ - w₂) := by
          have hx0 : 0 ≤ x := hx.1.le
          have h12 : 0 ≤ 1 - w₁ - w₂ := by linarith
          positivity
        linarith
      have hrt : Real.sqrt D ≤ 2 * x + b := (Real.sqrt_le_iff).mpr ⟨hrhs, hsqD⟩
      rw [show u = (-b + Real.sqrt D) / (2 * x) from rfl, div_le_one (by linarith [hx.1])]
      linarith
    have hden : 0 < 1 - x + x * u := by nlinarith [hx.1, hx.2]
    set v : ℝ := w₂ / (1 - x + x * u)
    have hv0 : 0 ≤ v := div_nonneg hw₂ hden.le
    have hv1 : v ≤ 1 := by
      rw [div_le_one hden]
      by_cases hu_pos : 0 < u
      · have hprod : u * (1 - x + x * u - w₂) = w₁ * (1 - x + x * u) := by
          have hrel : u * (1 - x + x * u - w₂) - w₁ * (1 - x + x * u) =
              x * u ^ 2 + b * u - (1 - x) * w₁ := by simp only [b]; ring
          linarith [hquad]
        have hge : 0 ≤ u * (1 - x + x * u - w₂) := by rw [hprod]; nlinarith
        nlinarith
      · have hu_eq0 : u = 0 := le_antisymm (not_lt.mp hu_pos) hu0
        have hb_ge0 : 0 ≤ b := by
          have hnum : -b + Real.sqrt D = 0 := by
            have h := congrArg (· * (2 * x)) hu_eq0
            simp only [u, div_mul_cancel₀ _ (by linarith [hx.1] : (2 * x : ℝ) ≠ 0), zero_mul] at h
            exact h
          have h1 : Real.sqrt D = b := by linarith
          rw [← h1]; exact Real.sqrt_nonneg _
        simp only [b] at hb_ge0
        nlinarith [hx.1]
    refine ⟨(u, v), ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, ?_⟩
    obtain ⟨h1, h2, -⟩ := equilateralSquareMap_bary x (u, v)
    have hv_mul : v * (1 - x + x * u) = w₂ := div_mul_cancel₀ w₂ hden.ne'
    have hu_mul : (1 - v) * u = w₁ := by
      have hmul : (1 - v) * u * (1 - x + x * u) = w₁ * (1 - x + x * u) := by
        have h1' : (1 - v) * (1 - x + x * u) = 1 - x + x * u - w₂ := by
          linear_combination -hv_mul
        have h2' : u * (1 - x + x * u - w₂) - w₁ * (1 - x + x * u) =
            x * u ^ 2 + b * u - (1 - x) * w₁ := by simp only [b]; ring
        calc (1 - v) * u * (1 - x + x * u)
            = u * ((1 - v) * (1 - x + x * u)) := by ring
          _ = u * (1 - x + x * u - w₂) := by rw [h1']
          _ = w₁ * (1 - x + x * u) := by linarith [h2', hquad]
      exact mul_right_cancel₀ hden.ne' hmul
    apply Complex.ext
    · have him_eq : (equilateralSquareMap x (u, v)).im = z.im := by
        rw [h1, hv_mul]; simp only [w₂]; field_simp [sqrt3_pos''.ne']
      rw [him_eq, hu_mul] at h2
      simp only [w₁] at h2; linarith
    · rw [h1, hv_mul]; simp only [w₂]; field_simp [sqrt3_pos''.ne']

/-- **Continuous crossing intersection on `equilateralTriangle`**: a curve from $[0, 1]$ to
$[(1 - x)\tau, \tau]$ and a curve from $[0, (1 - x)\tau]$ to $[1, \tau]$ inside
`closure equilateralTriangle` must intersect. -/
theorem equilateralTriangle_crossing_inter {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    {γ₁ γ₂ : ℝ → ℂ} (hγ₁ : ContinuousOn γ₁ (Icc 0 1)) (hγ₂ : ContinuousOn γ₂ (Icc 0 1))
    (h₁cl : MapsTo γ₁ (Icc 0 1) (closure equilateralTriangle))
    (h₂cl : MapsTo γ₂ (Icc 0 1) (closure equilateralTriangle))
    (h₁0 : γ₁ 0 ∈ segment ℝ (0 : ℂ) 1)
    (h₁1 : γ₁ 1 ∈ segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex) equilateralTopVertex)
    (h₂0 : γ₂ 0 ∈ segment ℝ (0 : ℂ) (((1 - x : ℝ) : ℂ) * equilateralTopVertex))
    (h₂1 : γ₂ 1 ∈ segment ℝ (1 : ℂ) equilateralTopVertex) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ₁ s = γ₂ t := by
  let Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hbij := bijOn_equilateralSquareMap hx
  have : CompactSpace Q := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let e : Q ≃ₜ closure equilateralTriangle :=
    Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv (equilateralSquareMap x))
      ((continuous_equilateralSquareMap x).continuousOn.mapsToRestrict hbij.mapsTo)
  let cl : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hcl_mem : ∀ t, cl t ∈ Icc (0 : ℝ) 1 := fun _ ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl_eq : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → cl t = t := fun ht ↦ by
    simp [cl, min_eq_right ht.2, max_eq_right ht.1]
  have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  let η₁ : ℝ → ℝ × ℝ := fun t ↦ (e.symm ⟨γ₁ (cl t), h₁cl (hcl_mem t)⟩ : ℝ × ℝ)
  let η₂ : ℝ → ℝ × ℝ := fun t ↦ (e.symm ⟨γ₂ (cl t), h₂cl (hcl_mem t)⟩ : ℝ × ℝ)
  have he_apply : ∀ (z : closure equilateralTriangle),
      equilateralSquareMap x (e.symm z : ℝ × ℝ) = (z : ℂ) := fun z ↦
    congrArg Subtype.val (e.apply_symm_apply z)
  have hη₁_eq : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → equilateralSquareMap x (η₁ t) = γ₁ t := by
    intro t ht
    simpa [η₁, hcl_eq ht] using he_apply ⟨γ₁ (cl t), h₁cl (hcl_mem t)⟩
  have hη₂_eq : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → equilateralSquareMap x (η₂ t) = γ₂ t := by
    intro t ht
    simpa [η₂, hcl_eq ht] using he_apply ⟨γ₂ (cl t), h₂cl (hcl_mem t)⟩
  have hη₁_cont : ContinuousOn η₁ (Icc 0 1) :=
    (continuous_subtypeVal.comp (e.symm.continuous.comp (Continuous.subtype_mk
      (hγ₁.comp_continuous hcl_cont hcl_mem) _))).continuousOn
  have hη₂_cont : ContinuousOn η₂ (Icc 0 1) :=
    (continuous_subtypeVal.comp (e.symm.continuous.comp (Continuous.subtype_mk
      (hγ₂.comp_continuous hcl_cont hcl_mem) _))).continuousOn
  have hη₁_0_v : (η₁ 0).2 = 0 := by
    obtain ⟨a, b, ha, hb, hab, hseg⟩ := h₁0
    have h0 : equilateralSquareMap x (η₁ 0) = (b : ℂ) := by
      rw [hη₁_eq ⟨le_rfl, zero_le_one⟩, ← hseg]; simp [Complex.real_smul]
    have h0' : equilateralSquareMap x (b, 0) = (b : ℂ) := by simp
    have hb_mem : (b, (0 : ℝ)) ∈ Q := ⟨⟨hb, by linarith⟩, ⟨le_rfl, zero_le_one⟩⟩
    exact congrArg Prod.snd (hbij.injOn (e.symm _).property hb_mem (h0.trans h0'.symm))
  have hη₁_1_v : (η₁ 1).2 = 1 := by
    obtain ⟨a, b, ha, hb, hab, hseg⟩ := h₁1
    have h1 : equilateralSquareMap x (η₁ 1) =
        ((1 - x + x * b : ℝ) : ℂ) * equilateralTopVertex := by
      rw [hη₁_eq ⟨zero_le_one, le_rfl⟩, ← hseg]
      simp only [Complex.real_smul]; push_cast
      have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination ((1 : ℂ) - (x : ℂ)) * equilateralTopVertex * hab'
    have h1' : equilateralSquareMap x (b, 1) =
        ((1 - x + x * b : ℝ) : ℂ) * equilateralTopVertex := by
      simp [equilateralSquareMap_def]
    have hb_mem : (b, (1 : ℝ)) ∈ Q := ⟨⟨hb, by linarith⟩, ⟨zero_le_one, le_rfl⟩⟩
    exact congrArg Prod.snd (hbij.injOn (e.symm _).property hb_mem (h1.trans h1'.symm))
  have hη₂_0_u : (η₂ 0).1 = 0 := by
    obtain ⟨a, b, ha, hb, hab, hseg⟩ := h₂0
    have h0 : equilateralSquareMap x (η₂ 0) =
        ((b * (1 - x) : ℝ) : ℂ) * equilateralTopVertex := by
      rw [hη₂_eq ⟨le_rfl, zero_le_one⟩, ← hseg]
      simp only [Complex.real_smul, smul_zero, zero_add]; push_cast; ring
    have h0' : equilateralSquareMap x (0, b) =
        ((b * (1 - x) : ℝ) : ℂ) * equilateralTopVertex := by
      simp [equilateralSquareMap_def]
    have hb_mem : ((0 : ℝ), b) ∈ Q := ⟨⟨le_rfl, zero_le_one⟩, ⟨hb, by linarith⟩⟩
    exact congrArg Prod.fst (hbij.injOn (e.symm _).property hb_mem (h0.trans h0'.symm))
  have hη₂_1_u : (η₂ 1).1 = 1 := by
    obtain ⟨a, b, ha, hb, hab, hseg⟩ := h₂1
    have h1 : equilateralSquareMap x (η₂ 1) =
        ((1 - b : ℝ) : ℂ) + (b : ℂ) * equilateralTopVertex := by
      rw [hη₂_eq ⟨zero_le_one, le_rfl⟩, ← hseg]
      simp only [Complex.real_smul, mul_one]; push_cast
      have hab' : (a : ℂ) = 1 - (b : ℂ) := by exact_mod_cast eq_sub_of_add_eq hab
      rw [hab']
    have h1' : equilateralSquareMap x (1, b) =
        ((1 - b : ℝ) : ℂ) + (b : ℂ) * equilateralTopVertex := by
      simp [equilateralSquareMap_def]
    have hb_mem : ((1 : ℝ), b) ∈ Q := ⟨⟨zero_le_one, le_rfl⟩, ⟨hb, by linarith⟩⟩
    exact congrArg Prod.fst (hbij.injOn (e.symm _).property hb_mem (h1.trans h1'.symm))
  obtain ⟨t, ht, s, hs, heq⟩ := continuous_square_crossing_inter hη₂_cont hη₁_cont
    (fun r _ ↦ (e.symm _).property) (fun r _ ↦ (e.symm _).property) hη₂_0_u hη₂_1_u hη₁_0_v hη₁_1_v
  refine ⟨s, hs, t, ht, ?_⟩
  rw [← hη₁_eq hs, ← hη₂_eq ht, heq]

end PlanarCrossingIntersection

/-! ### 2. Voronoi Push-In, Exact Shrunk-Arc Exclusivity, and Discrete-to-Continuous Bridge -/

section PushInAndExclusivity

/-- Continuous barycentric push-in weight averaging nearby open Voronoi centers within `δ / 10`. -/
def voronoiPushWeight (δ : ℝ) (v : ℤ × ℤ) (z : ℂ) : ℝ :=
  max 0 (δ / 10 - infDist z (triangularVoronoiCell δ v))

/-- Definitional expansion of `voronoiPushWeight`. -/
theorem voronoiPushWeight_def (δ : ℝ) (v : ℤ × ℤ) (z : ℂ) :
    voronoiPushWeight δ v z = max 0 (δ / 10 - infDist z (triangularVoronoiCell δ v)) := rfl

/-- `voronoiPushWeight δ v` is continuous. -/
theorem continuous_voronoiPushWeight (δ : ℝ) (v : ℤ × ℤ) :
    Continuous (voronoiPushWeight δ v) :=
  continuous_const.max (continuous_const.sub (Metric.continuous_infDist_pt _))

/-- Weighted average of open Voronoi centers in `F` near `z`. -/
def voronoiPushTarget (F : Finset (ℤ × ℤ)) (δ : ℝ) (σ : (ℤ × ℤ) → Bool) (z : ℂ) : ℂ :=
  let W : ℝ := ∑ v ∈ F.filter (fun v ↦ σ v = true), voronoiPushWeight δ v z
  if W = 0 then z
  else ((W⁻¹ : ℝ) : ℂ) * ∑ v ∈ F.filter (fun v ↦ σ v = true),
    ((voronoiPushWeight δ v z : ℝ) : ℂ) * ((δ : ℂ) * triangularEmbed v)

/-- Definitional expansion of `voronoiPushTarget`. -/
theorem voronoiPushTarget_def (F : Finset (ℤ × ℤ)) (δ : ℝ) (σ : (ℤ × ℤ) → Bool) (z : ℂ) :
    voronoiPushTarget F δ σ z =
      let W : ℝ := ∑ v ∈ F.filter (fun v ↦ σ v = true), voronoiPushWeight δ v z
      if W = 0 then z
      else ((W⁻¹ : ℝ) : ℂ) * ∑ v ∈ F.filter (fun v ↦ σ v = true),
        ((voronoiPushWeight δ v z : ℝ) : ℂ) * ((δ : ℂ) * triangularEmbed v) := rfl

/-- For `z` in an open Voronoi cell belonging to `F`, the target lies within `2 * δ` of `z`, and
moving from `z` toward `voronoiPushTarget` by `ε ∈ (0, 1 / 100]` avoids every closed cell. -/
theorem voronoiPushIn_mem_compl_flip {F : Finset (ℤ × ℤ)} {δ : ℝ} (hδ : 0 < δ)
    {σ : (ℤ × ℤ) → Bool} {z : ℂ}
    (hF : ∀ v : ℤ × ℤ, infDist z (triangularVoronoiCell δ v) < δ / 10 → v ∈ F)
    (hz : z ∈ triangularOpenRegion δ σ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    ‖voronoiPushTarget F δ σ z - z‖ ≤ 2 * δ ∧
    ((1 - ε : ℝ) : ℂ) * z + (ε : ℂ) * voronoiPushTarget F δ σ z ∉
      triangularOpenRegion δ (flipConfig σ) := by
  obtain ⟨v₀, hv₀_open, hzv₀⟩ := mem_triangularOpenRegion.mp hz
  let S := F.filter (fun v ↦ σ v = true)
  let W : ℝ := ∑ v ∈ S, voronoiPushWeight δ v z
  have hv₀_inf : infDist z (triangularVoronoiCell δ v₀) = 0 :=
    Metric.infDist_zero_of_mem hzv₀
  have hv₀_S : v₀ ∈ S := Finset.mem_filter.mpr
    ⟨hF v₀ (by rw [hv₀_inf]; positivity), hv₀_open⟩
  have hw_nonneg : ∀ v, 0 ≤ voronoiPushWeight δ v z := fun _ ↦ le_max_left _ _
  have hv₀_w : voronoiPushWeight δ v₀ z = δ / 10 := by
    rw [voronoiPushWeight_def, hv₀_inf, sub_zero, max_eq_right (by positivity)]
  have hW_ge : δ / 10 ≤ W := by
    calc δ / 10 = voronoiPushWeight δ v₀ z := hv₀_w.symm
      _ ≤ ∑ v ∈ S, voronoiPushWeight δ v z := Finset.single_le_sum (fun v _ ↦ hw_nonneg v) hv₀_S
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_ge
  have ht_eq : voronoiPushTarget F δ σ z =
      ((W⁻¹ : ℝ) : ℂ) * ∑ v ∈ S, ((voronoiPushWeight δ v z : ℝ) : ℂ) *
        ((δ : ℂ) * triangularEmbed v) := by
    rw [voronoiPushTarget_def]; simp only [S, W, hW_pos.ne', ↓reduceIte]
  have hdist_active : ∀ v ∈ S, voronoiPushWeight δ v z ≠ 0 →
      dist z ((δ : ℂ) * triangularEmbed v) ≤ 2 * δ := by
    intro v _ hne
    have hlt : infDist z (triangularVoronoiCell δ v) < δ / 10 := by
      by_contra hge; push Not at hge
      exact hne (by rw [voronoiPushWeight_def, max_eq_left (by linarith)])
    have hne_cell : (triangularVoronoiCell δ v).Nonempty :=
      ⟨(δ : ℂ) * triangularEmbed v, by simp⟩
    obtain ⟨y, hy, hzy⟩ := (Metric.infDist_lt_iff hne_cell).mp hlt
    have hyd := dist_le_of_mem_triangularVoronoiCell hδ hy
    calc dist z ((δ : ℂ) * triangularEmbed v)
        ≤ dist z y + dist y ((δ : ℂ) * triangularEmbed v) := dist_triangle _ _ _
      _ ≤ δ / 10 + δ := add_le_add hzy.le hyd
      _ ≤ 2 * δ := by linarith
  have hnorm_bound : ‖voronoiPushTarget F δ σ z - z‖ ≤ 2 * δ := by
    have hdiff : voronoiPushTarget F δ σ z - z =
        ((W⁻¹ : ℝ) : ℂ) * ∑ v ∈ S, ((voronoiPushWeight δ v z : ℝ) : ℂ) *
          ((δ : ℂ) * triangularEmbed v - z) := by
      rw [ht_eq, Finset.sum_congr rfl (fun v _ ↦ mul_sub _ _ _), Finset.sum_sub_distrib,
        ← Finset.sum_mul, mul_sub]
      have hsumW : (∑ v ∈ S, ((voronoiPushWeight δ v z : ℝ) : ℂ)) = (W : ℂ) := by
        simp [W]
      rw [hsumW, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hW_pos.ne',
        Complex.ofReal_one, one_mul]
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hW_pos.le)]
    have hsum_le : ‖∑ v ∈ S, ((voronoiPushWeight δ v z : ℝ) : ℂ) *
        ((δ : ℂ) * triangularEmbed v - z)‖ ≤ W * (2 * δ) := by
      calc ‖∑ v ∈ S, ((voronoiPushWeight δ v z : ℝ) : ℂ) *
              ((δ : ℂ) * triangularEmbed v - z)‖
          ≤ ∑ v ∈ S, ‖((voronoiPushWeight δ v z : ℝ) : ℂ) *
              ((δ : ℂ) * triangularEmbed v - z)‖ := norm_sum_le _ _
        _ ≤ ∑ v ∈ S, voronoiPushWeight δ v z * (2 * δ) := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nonneg v),
              norm_sub_rev, ← Complex.dist_eq]
            by_cases h0 : voronoiPushWeight δ v z = 0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_left (hdist_active v hv h0) (hw_nonneg v)
        _ = W * (2 * δ) := by rw [← Finset.sum_mul]
    calc W⁻¹ * ‖∑ v ∈ S, ((voronoiPushWeight δ v z : ℝ) : ℂ) *
            ((δ : ℂ) * triangularEmbed v - z)‖
        ≤ W⁻¹ * (W * (2 * δ)) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hW_pos.le)
      _ = 2 * δ := by field_simp [hW_pos.ne']
  refine ⟨hnorm_bound, ?_⟩
  intro hflip
  obtain ⟨u, hu_flip, hzu_new⟩ := mem_triangularOpenRegion.mp hflip
  have hu_closed : σ u = false := by
    rw [flipConfig_apply] at hu_flip; cases h : σ u <;> simp [h] at hu_flip ⊢
  set z' : ℂ := ((1 - ε : ℝ) : ℂ) * z + (ε : ℂ) * voronoiPushTarget F δ σ z
  have hzz' : dist z z' ≤ 2 * ε * δ := by
    rw [Complex.dist_eq, show z - z' = -(ε : ℂ) * (voronoiPushTarget F δ σ z - z) by
      simp only [z']; push_cast; ring, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hε0.le]
    nlinarith
  have hu_ne_v₀ : v₀ ≠ u := fun h ↦ by subst h; simp [hv₀_open] at hu_closed
  have hsep_const : δ / 10 + 2 * ε * δ < δ / Real.sqrt 3 := by
    have hsq3 : Real.sqrt 3 < 2 := by nlinarith [sqrt3_sq'', sqrt3_pos'']
    have hgt : δ / 2 < δ / Real.sqrt 3 := div_lt_div_of_pos_left hδ sqrt3_pos'' hsq3
    nlinarith
  have hv₀_adj_u : SimpleGraph.triangularLatticeGraph.Adj v₀ u := by
    by_contra hnadj
    have hsep := dist_ge_div_sqrt_three_of_not_adj hδ hu_ne_v₀ hnadj hzv₀ hzu_new
    linarith [hsep, hzz', hsep_const]
  let c₀ : ℂ := (δ : ℂ) * triangularEmbed v₀
  let cu : ℂ := (δ : ℂ) * triangularEmbed u
  let mid : ℂ := ((1 / 2 : ℝ) : ℂ) * (c₀ + cu)
  let dir : ℂ := cu - c₀
  let proj : ℂ → ℝ := fun w ↦ (w.re - mid.re) * dir.re + (w.im - mid.im) * dir.im
  have hproj_dist : ∀ w : ℂ, proj w < 0 → dist w c₀ < dist w cu := by
    intro w hp
    have hsq : ‖w - c₀‖ ^ 2 < ‖w - cu‖ ^ 2 := by
      simp only [proj, mid, dir, Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, add_re,
        add_im, mul_re, mul_im, Complex.ofReal_re, Complex.ofReal_im] at hp ⊢
      nlinarith
    rw [Complex.dist_eq, Complex.dist_eq]
    nlinarith [norm_nonneg (w - c₀), norm_nonneg (w - cu)]
  have hproj_z : proj z ≤ 0 := by
    have hz_le := hzv₀ u
    rw [Complex.dist_eq, Complex.dist_eq] at hz_le
    have hsq : ‖z - c₀‖ ^ 2 ≤ ‖z - cu‖ ^ 2 := by
      nlinarith [norm_nonneg (z - c₀), norm_nonneg (z - cu)]
    simp only [proj, mid, dir, c₀, cu, Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im,
      add_re, add_im, mul_re, mul_im, Complex.ofReal_re, Complex.ofReal_im] at hsq ⊢
    nlinarith
  have hproj_c₀ : proj c₀ = -(δ ^ 2 / 2) := by
    have hcu_c₀ : ‖dir‖ = δ := by
      simp only [dir, cu, c₀, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      have hd := (triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one v₀ u).mp hv₀_adj_u
      rw [Complex.dist_eq, norm_sub_rev] at hd
      rw [hd, mul_one]
    have hsq : dir.re ^ 2 + dir.im ^ 2 = δ ^ 2 := by
      have h := congrArg (· ^ 2) hcu_c₀
      rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith
    simp only [proj, mid, dir, add_re, add_im, mul_re, mul_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_re, sub_im] at hsq ⊢
    nlinarith
  have hproj_other : ∀ v ∈ S, voronoiPushWeight δ v z ≠ 0 → v ≠ v₀ →
      proj ((δ : ℂ) * triangularEmbed v) = 0 := by
    intro v hv hne hvv₀
    have hv_open : σ v = true := (Finset.mem_filter.mp hv).2
    have hvu_ne : v ≠ u := fun h ↦ by subst h; simp [hv_open] at hu_closed
    have hlt : infDist z (triangularVoronoiCell δ v) < δ / 10 := by
      by_contra hge; push Not at hge
      exact hne (by rw [voronoiPushWeight_def, max_eq_left (by linarith)])
    obtain ⟨y, hy, hzy⟩ := (Metric.infDist_lt_iff ⟨(δ : ℂ) * triangularEmbed v, by simp⟩).mp hlt
    have h2εδ_nonneg : 0 ≤ 2 * ε * δ := by positivity
    have hv_adj_v₀ : SimpleGraph.triangularLatticeGraph.Adj v₀ v := by
      by_contra hnadj
      have hsep := dist_ge_div_sqrt_three_of_not_adj hδ hvv₀.symm hnadj hzv₀ hy
      linarith [hsep, hzy, hsep_const, h2εδ_nonneg]
    have hv_adj_u : SimpleGraph.triangularLatticeGraph.Adj u v := by
      by_contra hnadj
      have hsep := dist_ge_div_sqrt_three_of_not_adj hδ hvu_ne.symm hnadj hzu_new hy
      have htri : dist z' y ≤ dist z' z + dist z y := dist_triangle _ _ _
      rw [dist_comm z' z] at htri
      linarith [hsep, htri, hzz', hzy, hsep_const]
    have hbis := common_neighbor_bisector hv_adj_v₀ hv_adj_u
    simp only [proj, mid, dir, c₀, cu, mul_re, mul_im, Complex.ofReal_re, Complex.ofReal_im,
      add_re, add_im, sub_re, sub_im]
    linear_combination δ ^ 2 * hbis
  have hproj_target : proj (voronoiPushTarget F δ σ z) < 0 := by
    have hsum_proj : ∑ v ∈ S, voronoiPushWeight δ v z * proj ((δ : ℂ) * triangularEmbed v) =
        voronoiPushWeight δ v₀ z * proj c₀ := by
      rw [← Finset.add_sum_erase _ _ hv₀_S]
      have hrest : ∑ v ∈ S.erase v₀, voronoiPushWeight δ v z *
          proj ((δ : ℂ) * triangularEmbed v) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        by_cases hw0 : voronoiPushWeight δ v z = 0
        · simp [hw0]
        · rw [hproj_other v (Finset.mem_of_mem_erase hv) hw0 (Finset.ne_of_mem_erase hv), mul_zero]
      rw [hrest, add_zero]
    have hproj_eq : proj (voronoiPushTarget F δ σ z) =
        W⁻¹ * ∑ v ∈ S, voronoiPushWeight δ v z * proj ((δ : ℂ) * triangularEmbed v) := by
      have hre_t : (voronoiPushTarget F δ σ z).re =
          W⁻¹ * ∑ v ∈ S, voronoiPushWeight δ v z * ((δ : ℂ) * triangularEmbed v).re := by
        rw [ht_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum]
        congr 1; refine Finset.sum_congr rfl fun v _ ↦ by simp [Complex.mul_re]
      have him_t : (voronoiPushTarget F δ σ z).im =
          W⁻¹ * ∑ v ∈ S, voronoiPushWeight δ v z * ((δ : ℂ) * triangularEmbed v).im := by
        rw [ht_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.im_sum]
        congr 1; refine Finset.sum_congr rfl fun v _ ↦ by simp [Complex.mul_im]
      simp only [proj, hre_t, him_t]
      have hWsum : ∑ v ∈ S, voronoiPushWeight δ v z = W := rfl
      have hmid_re : mid.re = W⁻¹ * ∑ v ∈ S, voronoiPushWeight δ v z * mid.re := by
        rw [← Finset.sum_mul, hWsum]; field_simp [hW_pos.ne']
      have hmid_im : mid.im = W⁻¹ * ∑ v ∈ S, voronoiPushWeight δ v z * mid.im := by
        rw [← Finset.sum_mul, hWsum]; field_simp [hW_pos.ne']
      conv_lhs => rw [hmid_re, hmid_im]
      rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        mul_assoc, mul_assoc, ← mul_add, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hproj_eq, hsum_proj, hv₀_w, hproj_c₀]
    have hpos_prod : 0 < δ / 10 * (δ ^ 2 / 2) := by positivity
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hW_pos) (by linarith)
  have hproj_z' : proj z' < 0 := by
    have haff : proj z' = (1 - ε) * proj z + ε * proj (voronoiPushTarget F δ σ z) := by
      simp only [proj, z', add_re, add_im, mul_re, mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [haff]
    nlinarith [hproj_z, hproj_target]
  have hlt_dist := hproj_dist z' hproj_z'
  have hge_dist := hzu_new v₀
  linarith

/-- Shrunk bottom arc $[\varepsilon, 1 - \varepsilon] \subset [0, 1]$ of `equilateralTriangle`. -/
def shrunkBottomArc (ε : ℝ) : Set ℂ := segment ℝ (ε : ℂ) ((1 - ε : ℝ) : ℂ)

/-- Shrunk upper-left arc $[(1 - x + \varepsilon)\tau, (1 - \varepsilon)\tau]$ of
`equilateralTriangle`. -/
def shrunkUpperLeftArc (x ε : ℝ) : Set ℂ :=
  segment ℝ (((1 - x + ε : ℝ) : ℂ) * equilateralTopVertex)
    (((1 - ε : ℝ) : ℂ) * equilateralTopVertex)

/-- Shrunk right arc $[1 + \varepsilon(\tau - 1), 1 + (1 - \varepsilon)(\tau - 1)]$ of
`equilateralTriangle`. -/
def shrunkRightArc (ε : ℝ) : Set ℂ :=
  segment ℝ (1 + (ε : ℂ) * (equilateralTopVertex - 1))
    (1 + ((1 - ε : ℝ) : ℂ) * (equilateralTopVertex - 1))

/-- Shrunk lower-left arc $[\varepsilon\tau, (1 - x - \varepsilon)\tau]$ of
`equilateralTriangle`. -/
def shrunkLowerLeftArc (x ε : ℝ) : Set ℂ :=
  segment ℝ ((ε : ℂ) * equilateralTopVertex)
    (((1 - x - ε : ℝ) : ℂ) * equilateralTopVertex)

/-- Definitional expansion of `shrunkBottomArc`. -/
theorem shrunkBottomArc_def (ε : ℝ) :
    shrunkBottomArc ε = segment ℝ (ε : ℂ) ((1 - ε : ℝ) : ℂ) := rfl

/-- Definitional expansion of `shrunkUpperLeftArc`. -/
theorem shrunkUpperLeftArc_def (x ε : ℝ) :
    shrunkUpperLeftArc x ε = segment ℝ (((1 - x + ε : ℝ) : ℂ) * equilateralTopVertex)
      (((1 - ε : ℝ) : ℂ) * equilateralTopVertex) := rfl

/-- Definitional expansion of `shrunkRightArc`. -/
theorem shrunkRightArc_def (ε : ℝ) :
    shrunkRightArc ε = segment ℝ (1 + (ε : ℂ) * (equilateralTopVertex - 1))
      (1 + ((1 - ε : ℝ) : ℂ) * (equilateralTopVertex - 1)) := rfl

/-- Definitional expansion of `shrunkLowerLeftArc`. -/
theorem shrunkLowerLeftArc_def (x ε : ℝ) :
    shrunkLowerLeftArc x ε = segment ℝ ((ε : ℂ) * equilateralTopVertex)
      (((1 - x - ε : ℝ) : ℂ) * equilateralTopVertex) := rfl

/-- `equilateralReflection` maps `shrunkBottomArc ε` onto `shrunkRightArc ε`. -/
theorem image_equilateralReflection_shrunkBottomArc (ε : ℝ) :
    equilateralReflection '' shrunkBottomArc ε = shrunkRightArc ε := by
  rw [shrunkBottomArc_def, shrunkRightArc_def, image_equilateralReflection_segment]
  have h1 : equilateralReflection (ε : ℂ) = 1 + ((1 - ε : ℝ) : ℂ) * (equilateralTopVertex - 1) := by
    apply Complex.ext
    · simp [equilateralReflection_def, Complex.mul_re]; ring
    · simp [equilateralReflection_def, Complex.mul_im]; ring
  have h2 : equilateralReflection ((1 - ε : ℝ) : ℂ) =
      1 + (ε : ℂ) * (equilateralTopVertex - 1) := by
    apply Complex.ext
    · simp [equilateralReflection_def, Complex.mul_re]; ring
    · simp [equilateralReflection_def, Complex.mul_im]; ring
  rw [h1, h2, segment_symm]

/-- `equilateralReflection` maps `shrunkUpperLeftArc (1 - x) ε` onto `shrunkLowerLeftArc x ε`. -/
theorem image_equilateralReflection_shrunkUpperLeftArc (x ε : ℝ) :
    equilateralReflection '' shrunkUpperLeftArc (1 - x) ε = shrunkLowerLeftArc x ε := by
  rw [shrunkUpperLeftArc_def, shrunkLowerLeftArc_def, image_equilateralReflection_segment]
  have h1 : equilateralReflection (((1 - (1 - x) + ε : ℝ) : ℂ) * equilateralTopVertex) =
      (((1 - x - ε : ℝ) : ℂ) * equilateralTopVertex) := by
    have h := equilateralReflection_one_sub_mul_top (1 - x - ε)
    simpa [show (1 - (1 - x - ε) : ℝ) = 1 - (1 - x) + ε by ring] using h
  have h2 : equilateralReflection (((1 - ε : ℝ) : ℂ) * equilateralTopVertex) =
      ((ε : ℂ) * equilateralTopVertex) := equilateralReflection_one_sub_mul_top ε
  rw [h1, h2, segment_symm]

/-- Inclusion of shrunk arcs into the four sides of `equilateralTriangle`. -/
theorem shrunkArcs_subset_sides {x ε : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hε0 : 0 < ε) (hε1 : ε < min x (1 - x) / 4) :
    shrunkBottomArc ε ⊆ segment ℝ (0 : ℂ) 1 ∧
    shrunkUpperLeftArc x ε ⊆ segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex)
      equilateralTopVertex ∧
    shrunkRightArc ε ⊆ segment ℝ (1 : ℂ) equilateralTopVertex ∧
    shrunkLowerLeftArc x ε ⊆ segment ℝ (0 : ℂ) (((1 - x : ℝ) : ℂ) * equilateralTopVertex) := by
  have hεx : ε < x / 4 := lt_of_lt_of_le hε1 (by gcongr; exact min_le_left _ _)
  have hε1x : ε < (1 - x) / 4 := lt_of_lt_of_le hε1 (by gcongr; exact min_le_right _ _)
  have h1x_ne : (1 : ℂ) - (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (convex_segment (0 : ℂ) 1).segment_subset
      ⟨1 - ε, ε, by linarith [hx.2], hε0.le, by ring, by simp [Complex.real_smul]⟩
      ⟨ε, 1 - ε, hε0.le, by linarith [hx.2], by ring, by simp [Complex.real_smul]⟩
  · exact (convex_segment _ _).segment_subset
      ⟨1 - ε / x, ε / x, sub_nonneg.mpr ((div_le_one hx.1).mpr (by linarith)),
        div_nonneg hε0.le hx.1.le, sub_add_cancel _ _, by
          simp only [Complex.real_smul]; push_cast
          have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
          field_simp; ring⟩
      ⟨ε / x, 1 - ε / x, div_nonneg hε0.le hx.1.le,
        sub_nonneg.mpr ((div_le_one hx.1).mpr (by linarith)), add_sub_cancel _ _, by
          simp only [Complex.real_smul]; push_cast
          have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
          field_simp; ring⟩
  · exact (convex_segment (1 : ℂ) equilateralTopVertex).segment_subset
      ⟨1 - ε, ε, by linarith [hx.2], hε0.le, by ring, by
        simp only [Complex.real_smul]; push_cast; ring⟩
      ⟨ε, 1 - ε, hε0.le, by linarith [hx.2], by ring, by
        simp only [Complex.real_smul]; push_cast; ring⟩
  · exact (convex_segment (0 : ℂ) _).segment_subset
      ⟨1 - ε / (1 - x), ε / (1 - x),
        sub_nonneg.mpr ((div_le_one (sub_pos.mpr hx.2)).mpr (by linarith)),
        div_nonneg hε0.le (sub_pos.mpr hx.2).le, sub_add_cancel _ _, by
          simp only [Complex.real_smul, smul_zero, zero_add]; push_cast
          field_simp [h1x_ne]⟩
      ⟨ε / (1 - x), 1 - ε / (1 - x), div_nonneg hε0.le (sub_pos.mpr hx.2).le,
        sub_nonneg.mpr ((div_le_one (sub_pos.mpr hx.2)).mpr (by linarith)), add_sub_cancel _ _, by
          simp only [Complex.real_smul, smul_zero, zero_add]; push_cast
          field_simp [h1x_ne]⟩

/-- The shrunk primary arcs `shrunkBottomArc ε ∪ shrunkUpperLeftArc x ε` are disjoint from the
shrunk dual arcs `shrunkRightArc ε ∪ shrunkLowerLeftArc x ε`. -/
theorem disjoint_shrunkArcs {x ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min x (1 - x) / 4) :
    Disjoint (shrunkBottomArc ε ∪ shrunkUpperLeftArc x ε)
      (shrunkRightArc ε ∪ shrunkLowerLeftArc x ε) := by
  have hεx : ε < x / 4 := lt_of_lt_of_le hε1 (by gcongr; exact min_le_left _ _)
  have hε1x : ε < (1 - x) / 4 := lt_of_lt_of_le hε1 (by gcongr; exact min_le_right _ _)
  have hs3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  rw [Set.disjoint_left]
  rintro z (hB | hUL) (hR | hLL)
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hB
    obtain ⟨c, d, hc, hd, hcd, heq⟩ := hR
    have him := congrArg Complex.im heq
    simp only [Complex.real_smul, add_im, mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, sub_im, one_im, im_equilateralTopVertex] at him
    have hmul : (c * ε + d * (1 - ε)) * (Real.sqrt 3 / 2) = 0 := by linarith
    have hzero : c * ε + d * (1 - ε) = 0 := (mul_eq_zero.mp hmul).resolve_right hs3.ne'
    nlinarith
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hB
    obtain ⟨c, d, hc, hd, hcd, heq⟩ := hLL
    have him := congrArg Complex.im heq
    simp only [Complex.real_smul, add_im, mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, im_equilateralTopVertex] at him
    have hmul : (c * ε + d * (1 - x - ε)) * (Real.sqrt 3 / 2) = 0 := by linarith
    have hzero : c * ε + d * (1 - x - ε) = 0 := (mul_eq_zero.mp hmul).resolve_right hs3.ne'
    nlinarith
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hUL
    obtain ⟨c, d, hc, hd, hcd, heq⟩ := hR
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [Complex.real_smul, add_re, add_im, mul_re, mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, sub_re, sub_im, one_re, one_im,
      re_equilateralTopVertex, im_equilateralTopVertex] at hre him
    have h2 : a * (1 - x + ε) + b * (1 - ε) = c * ε + d * (1 - ε) :=
      mul_right_cancel₀ hs3.ne' (by linarith)
    nlinarith
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hUL
    obtain ⟨c, d, hc, hd, hcd, heq⟩ := hLL
    have him := congrArg Complex.im heq
    simp only [Complex.real_smul, add_im, mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, im_equilateralTopVertex] at him
    have h2 : a * (1 - x + ε) + b * (1 - ε) = c * ε + d * (1 - x - ε) :=
      mul_right_cancel₀ hs3.ne' (by linarith)
    nlinarith

/-- **Exact shrunk-arc continuous exclusivity**: for any conformal Jordan quadrilateral, an open
crossing between the shrunk primary arcs and a closed crossing between the shrunk complementary
arcs are mutually exclusive. -/
theorem disjoint_shrunk_triangularCrossingEvent
    {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    {φ : ℂ → ℂ} (hφ_cont : ContinuousOn φ (closure Ω))
    (hφ_bij : BijOn φ Ω equilateralTriangle)
    (hφ_cl : BijOn φ (closure Ω) (closure equilateralTriangle))
    {x ε : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hε0 : 0 < ε) (hε1 : ε < min x (1 - x) / 4)
    {δ : ℝ} (hδ : 0 < δ) :
    Disjoint
      (triangularCrossingEvent Ω (closure Ω ∩ φ ⁻¹' shrunkBottomArc ε)
        (closure Ω ∩ φ ⁻¹' shrunkUpperLeftArc x ε) δ)
      (flipConfig ⁻¹' triangularCrossingEvent Ω (closure Ω ∩ φ ⁻¹' shrunkRightArc ε)
        (closure Ω ∩ φ ⁻¹' shrunkLowerLeftArc x ε) δ) := by
  rw [Set.disjoint_left]
  intro σ hσ1 hσ2
  obtain ⟨γ₁, hγ₁c, hγ₁0, hγ₁1, hγ₁m⟩ := hσ1
  obtain ⟨γ₂, hγ₂c, hγ₂0, hγ₂1, hγ₂m⟩ := hσ2
  have hB : Bornology.IsBounded (thickening (δ / 10) (closure Ω)) := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp
      hΩ.isCompact_closure.isBounded
    refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨R + δ / 10 + 1, fun z hz ↦ ?_⟩
    obtain ⟨y, hy, hzy⟩ := Metric.mem_thickening_iff.mp hz
    have hyR : dist y 0 ≤ R := hR hy
    have htri : dist z 0 ≤ dist z y + dist y 0 := dist_triangle _ _ _
    simp only [Metric.mem_closedBall]; linarith
  have hFfin : {v : ℤ × ℤ | (triangularVoronoiCell δ v ∩
      thickening (δ / 10) (closure Ω)).Nonempty}.Finite :=
    finite_triangularVoronoiCell_inter_of_isBounded hδ hB
  let F : Finset (ℤ × ℤ) := hFfin.toFinset
  have hF_cov : ∀ z ∈ closure Ω, ∀ v : ℤ × ℤ,
      infDist z (triangularVoronoiCell δ v) < δ / 10 → v ∈ F := by
    intro z hz v hv
    obtain ⟨y, hy, hzy⟩ := (Metric.infDist_lt_iff ⟨(δ : ℂ) * triangularEmbed v, by simp⟩).mp hv
    exact hFfin.mem_toFinset.mpr ⟨y, hy, Metric.mem_thickening_iff.mpr ⟨z, hz, by rwa [dist_comm]⟩⟩
  let step : ℝ → ℝ := fun t ↦ min (1 / 100) (infDist (γ₁ t) Ωᶜ / (4 * δ))
  let γ₁' : ℝ → ℂ := fun t ↦
    if t ∈ Ioo (0 : ℝ) 1 then
      ((1 - step t : ℝ) : ℂ) * γ₁ t + (step t : ℂ) * voronoiPushTarget F δ σ (γ₁ t)
    else γ₁ t
  have hγ₁_cl : MapsTo γ₁ (Icc 0 1) (closure Ω) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hγ₁0.1
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact hγ₁1.1
    exact subset_closure (hγ₁m t ⟨ht0, ht1⟩).1
  have hγ₂_cl : MapsTo γ₂ (Icc 0 1) (closure Ω) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hγ₂0.1
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact hγ₂1.1
    exact subset_closure (hγ₂m t ⟨ht0, ht1⟩).1
  have hstep_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < step t ∧ step t ≤ 1 / 100 := by
    intro t ht
    have hΩne : Ωᶜ.Nonempty := Set.nonempty_compl.mpr hΩ.ne_univ
    have hinf_pos : 0 < infDist (γ₁ t) Ωᶜ :=
      (hΩ.isOpen.isClosed_compl.notMem_iff_infDist_pos hΩne).mp
        (not_not_intro (hγ₁m t ht).1)
    exact ⟨lt_min (by norm_num) (div_pos hinf_pos (by positivity)), min_le_left _ _⟩
  have hγ₁'_in : ∀ t ∈ Ioo (0 : ℝ) 1,
      γ₁' t ∈ Ω ∧ γ₁' t ∉ triangularOpenRegion δ (flipConfig σ) := by
    intro t ht
    obtain ⟨hs0, hs1⟩ := hstep_pos t ht
    have hpush := voronoiPushIn_mem_compl_flip hδ
      (hF_cov (γ₁ t) (subset_closure (hγ₁m t ht).1)) (hγ₁m t ht).2 hs0 hs1
    simp only [γ₁', ht, ↓reduceIte]
    refine ⟨?_, hpush.2⟩
    have hdist_le : dist (γ₁' t) (γ₁ t) < infDist (γ₁ t) Ωᶜ := by
      have hΩne : Ωᶜ.Nonempty := Set.nonempty_compl.mpr hΩ.ne_univ
      have hinf_pos : 0 < infDist (γ₁ t) Ωᶜ :=
        (hΩ.isOpen.isClosed_compl.notMem_iff_infDist_pos hΩne).mp
          (not_not_intro (hγ₁m t ht).1)
      have hd : dist (((1 - step t : ℝ) : ℂ) * γ₁ t +
          (step t : ℂ) * voronoiPushTarget F δ σ (γ₁ t)) (γ₁ t) ≤ 2 * step t * δ := by
        rw [Complex.dist_eq, show ((1 - step t : ℝ) : ℂ) * γ₁ t +
            (step t : ℂ) * voronoiPushTarget F δ σ (γ₁ t) - γ₁ t =
            (step t : ℂ) * (voronoiPushTarget F δ σ (γ₁ t) - γ₁ t) by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        nlinarith [hpush.1]
      have hsle : step t ≤ infDist (γ₁ t) Ωᶜ / (4 * δ) := min_le_right _ _
      simp only [γ₁', ht, ↓reduceIte]
      have hmul : 2 * step t * δ ≤ infDist (γ₁ t) Ωᶜ / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hsle (by positivity : (0 : ℝ) ≤ 2 * δ)
        have h2 : 2 * δ * (infDist (γ₁ t) Ωᶜ / (4 * δ)) = infDist (γ₁ t) Ωᶜ / 2 := by
          field_simp [hδ.ne']; ring
        linarith
      linarith
    by_contra hnot
    have hle := Metric.infDist_le_dist_of_mem (x := γ₁ t) (s := Ωᶜ) hnot
    simp only [γ₁', ht, ↓reduceIte] at hdist_le
    rw [dist_comm] at hdist_le
    linarith
  have hγ₁'_cont : ContinuousOn γ₁' (Icc 0 1) := by
    intro t ht
    by_cases ht_in : t ∈ Ioo (0 : ℝ) 1
    · have hW_cont : Continuous (fun z ↦ ∑ v ∈ F.filter (fun v ↦ σ v = true),
          voronoiPushWeight δ v z) := by
        refine Finset.induction_on (F.filter (fun v ↦ σ v = true))
          (by simpa using continuous_const) (fun a s ha ih ↦ ?_)
        simp_rw [Finset.sum_insert ha]
        exact (continuous_voronoiPushWeight δ a).add ih
      have hW_pos : 0 < ∑ v ∈ F.filter (fun v ↦ σ v = true),
          voronoiPushWeight δ v (γ₁ t) := by
        obtain ⟨v₀, hv₀, hzv₀⟩ := mem_triangularOpenRegion.mp (hγ₁m t ht_in).2
        have hv₀_S : v₀ ∈ F.filter (fun v ↦ σ v = true) :=
          Finset.mem_filter.mpr ⟨hF_cov _ (subset_closure (hγ₁m t ht_in).1) v₀
            (by rw [Metric.infDist_zero_of_mem hzv₀]; positivity), hv₀⟩
        have hge : δ / 10 ≤ ∑ v ∈ F.filter (fun v ↦ σ v = true),
            voronoiPushWeight δ v (γ₁ t) := by
          calc δ / 10 = voronoiPushWeight δ v₀ (γ₁ t) := by
                rw [voronoiPushWeight_def, Metric.infDist_zero_of_mem hzv₀, sub_zero,
                  max_eq_right (by positivity)]
            _ ≤ _ := Finset.single_le_sum (f := fun v ↦ voronoiPushWeight δ v (γ₁ t))
                  (fun v _ ↦ le_max_left 0 _) hv₀_S
        linarith
      let num : ℂ → ℂ := fun z ↦ ∑ v ∈ F.filter (fun v ↦ σ v = true),
        ((voronoiPushWeight δ v z : ℝ) : ℂ) * ((δ : ℂ) * triangularEmbed v)
      have hnum_cont : Continuous num := by
        change Continuous (fun z ↦ ∑ v ∈ F.filter (fun v ↦ σ v = true),
          ((voronoiPushWeight δ v z : ℝ) : ℂ) * ((δ : ℂ) * triangularEmbed v))
        refine Finset.induction_on (F.filter (fun v ↦ σ v = true))
          (by simpa using continuous_const) (fun a s ha ih ↦ ?_)
        simp_rw [Finset.sum_insert ha]
        exact ((Complex.continuous_ofReal.comp (continuous_voronoiPushWeight δ a)).mul
          continuous_const).add ih
      have hW_ev : ∀ᶠ s in 𝓝[Icc 0 1] t,
          s ∈ Ioo (0 : ℝ) 1 ∧
          0 < ∑ v ∈ F.filter (fun v ↦ σ v = true), voronoiPushWeight δ v (γ₁ s) := by
        have h1 : ∀ᶠ s in 𝓝[Icc 0 1] t, s ∈ Ioo (0 : ℝ) 1 :=
          nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht_in)
        have h2 : ∀ᶠ s in 𝓝[Icc 0 1] t,
            0 < ∑ v ∈ F.filter (fun v ↦ σ v = true), voronoiPushWeight δ v (γ₁ s) :=
          (hW_cont.continuousAt.comp_continuousWithinAt (hγ₁c t ht)).eventually
            (isOpen_lt continuous_const continuous_id |>.mem_nhds hW_pos)
        exact h1.and h2
      have hstep_c : ContinuousWithinAt step (Icc 0 1) t :=
        continuous_const.continuousWithinAt.min
          (((Metric.continuous_infDist_pt Ωᶜ).continuousAt.comp_continuousWithinAt
            (hγ₁c t ht)).div_const _)
      have htarget_c : ContinuousWithinAt (fun s ↦ voronoiPushTarget F δ σ (γ₁ s))
          (Icc 0 1) t := by
        have hform : ContinuousWithinAt (fun s ↦
            (((∑ v ∈ F.filter (fun v ↦ σ v = true), voronoiPushWeight δ v (γ₁ s))⁻¹ : ℝ) : ℂ) *
              num (γ₁ s)) (Icc 0 1) t :=
          (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
            ((hW_cont.continuousAt.comp_continuousWithinAt (hγ₁c t ht)).inv₀ hW_pos.ne')).mul
            (hnum_cont.continuousAt.comp_continuousWithinAt (hγ₁c t ht))
        refine hform.congr_of_eventuallyEq (hW_ev.mono fun s hs ↦ ?_) ?_
        · dsimp only; rw [voronoiPushTarget_def]; simp only [hs.2.ne', ↓reduceIte]; rfl
        · rw [voronoiPushTarget_def]; simp only [hW_pos.ne', ↓reduceIte]; rfl
      have hcomb : ContinuousWithinAt (fun s ↦
          ((1 - step s : ℝ) : ℂ) * γ₁ s + (step s : ℂ) * voronoiPushTarget F δ σ (γ₁ s))
          (Icc 0 1) t :=
        ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (continuousWithinAt_const.sub hstep_c)).mul (hγ₁c t ht)).add
          ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hstep_c).mul htarget_c)
      exact hcomb.congr_of_eventuallyEq
        (hW_ev.mono fun s hs ↦ by simp only [γ₁', hs.1, ↓reduceIte])
        (by simp only [γ₁', ht_in, ↓reduceIte])
    · have hnotΩ : γ₁ t ∉ Ω := by
        have hφ_not : φ (γ₁ t) ∉ equilateralTriangle := by
          have hsides := shrunkArcs_subset_sides hx hε0 hε1
          rcases (show t = 0 ∨ t = 1 by
            have h1 := ht.1; have h2 := ht.2
            simp only [mem_Ioo, not_and_or, not_lt] at ht_in
            rcases ht_in with h | h
            · exact Or.inl (le_antisymm h h1)
            · exact Or.inr (le_antisymm h2 h)) with rfl | rfl
          · have hseg := hsides.1 hγ₁0.2
            obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
            intro hm; have him := hm.1
            rw [← heq] at him; simp [Complex.real_smul] at him
          · have hseg := hsides.2.1 hγ₁1.2
            obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
            intro hm; have h2 := hm.2.1
            rw [← heq] at h2
            simp only [Complex.real_smul, add_re, add_im, mul_re, mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero, re_equilateralTopVertex,
              im_equilateralTopVertex] at h2
            have hdiv : (a * ((1 - x) * (Real.sqrt 3 / 2)) + b * (Real.sqrt 3 / 2)) /
                Real.sqrt 3 = (a * (1 - x) + b) / 2 := by
              field_simp [sqrt3_pos''.ne']
            linarith
        exact fun hmem ↦ hφ_not (hφ_bij.mapsTo hmem)
      have hstep_0 : step t = 0 := by
        have hinf0 : infDist (γ₁ t) Ωᶜ = 0 := Metric.infDist_zero_of_mem hnotΩ
        simp only [step, hinf0, zero_div, min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 100)]
      have hstep_tend : Tendsto step (𝓝[Icc 0 1] t) (𝓝 0) := by
        have hc : ContinuousWithinAt step (Icc 0 1) t :=
          continuous_const.continuousWithinAt.min
            (((Metric.continuous_infDist_pt Ωᶜ).continuousAt.comp_continuousWithinAt
              (hγ₁c t ht)).div_const _)
        simpa [ContinuousWithinAt, hstep_0] using hc
      have hdist_le : ∀ s ∈ Icc (0 : ℝ) 1, dist (γ₁' s) (γ₁ s) ≤ 2 * δ * step s := by
        intro s _
        by_cases hs : s ∈ Ioo (0 : ℝ) 1
        · obtain ⟨hs0, hs1⟩ := hstep_pos s hs
          have hpush := voronoiPushIn_mem_compl_flip hδ
            (hF_cov (γ₁ s) (subset_closure (hγ₁m s hs).1)) (hγ₁m s hs).2 hs0 hs1
          simp only [γ₁', hs, ↓reduceIte, Complex.dist_eq,
            show ((1 - step s : ℝ) : ℂ) * γ₁ s +
              (step s : ℂ) * voronoiPushTarget F δ σ (γ₁ s) - γ₁ s =
              (step s : ℂ) * (voronoiPushTarget F δ σ (γ₁ s) - γ₁ s) by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
          nlinarith [hpush.1]
        · simp only [γ₁', hs, ↓reduceIte, dist_self]
          have hnonneg : 0 ≤ step s := le_min (by norm_num)
            (div_nonneg Metric.infDist_nonneg (by positivity))
          positivity
      rw [ContinuousWithinAt, show γ₁' t = γ₁ t by simp only [γ₁', ht_in, ↓reduceIte]]
      rw [Metric.tendsto_nhds]
      intro r hr
      have h1 := (Metric.tendsto_nhds.mp (hγ₁c t ht)) (r / 2) (half_pos hr)
      have h2 := (Metric.tendsto_nhds.mp hstep_tend) (r / (4 * δ)) (div_pos hr (by positivity))
      filter_upwards [h1, h2, self_mem_nhdsWithin] with s hs1 hs2 hs_mem
      have h3 := hdist_le s hs_mem
      rw [Real.dist_eq, sub_zero] at hs2
      have hstep_s_le : step s < r / (4 * δ) := (le_abs_self _).trans_lt hs2
      have hmul : 2 * δ * step s < r / 2 := by
        have hlt := mul_lt_mul_of_pos_left hstep_s_le (by positivity : (0 : ℝ) < 2 * δ)
        have heq : 2 * δ * (r / (4 * δ)) = r / 2 := by field_simp [hδ.ne']; ring
        linarith
      calc dist (γ₁' s) (γ₁ t) ≤ dist (γ₁' s) (γ₁ s) + dist (γ₁ s) (γ₁ t) := dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add (lt_of_le_of_lt h3 hmul) hs1
        _ = r := add_halves r
  have hγ₁'_cl : MapsTo γ₁' (Icc 0 1) (closure Ω) := by
    intro t ht
    by_cases ht_in : t ∈ Ioo (0 : ℝ) 1
    · exact subset_closure (hγ₁'_in t ht_in).1
    · simp only [γ₁', ht_in, ↓reduceIte]; exact hγ₁_cl ht
  have hsides := shrunkArcs_subset_sides hx hε0 hε1
  have hγ₁'_0 : γ₁' 0 = γ₁ 0 := by simp [γ₁']
  have hγ₁'_1 : γ₁' 1 = γ₁ 1 := by simp [γ₁']
  let rev : ℝ → ℝ := fun r ↦ 1 - r
  have hrev_cont : ContinuousOn rev (Icc 0 1) := by unfold rev; fun_prop
  have hrev_maps : MapsTo rev (Icc 0 1) (Icc 0 1) := fun r hr ↦
    ⟨by simp only [rev]; linarith [hr.2], by simp only [rev]; linarith [hr.1]⟩
  obtain ⟨s, hs, t, ht, hφeq⟩ := equilateralTriangle_crossing_inter hx
    (hφ_cont.comp hγ₁'_cont hγ₁'_cl)
    (hφ_cont.comp (hγ₂c.comp hrev_cont hrev_maps) (fun r hr ↦ hγ₂_cl (hrev_maps hr)))
    (fun r hr ↦ hφ_cl.mapsTo (hγ₁'_cl hr))
    (fun r hr ↦ hφ_cl.mapsTo (hγ₂_cl (hrev_maps hr)))
    (by simp only [Function.comp_apply, hγ₁'_0]; exact hsides.1 hγ₁0.2)
    (by simp only [Function.comp_apply, hγ₁'_1]; exact hsides.2.1 hγ₁1.2)
    (by simp only [Function.comp_apply, rev, sub_zero]; exact hsides.2.2.2 hγ₂1.2)
    (by simp only [Function.comp_apply, rev, sub_self]; exact hsides.2.2.1 hγ₂0.2)
  simp only [Function.comp_apply, rev] at hφeq
  set t' : ℝ := 1 - t
  have ht' : t' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hEq : γ₁' s = γ₂ t' := hφ_cl.injOn (hγ₁'_cl hs) (hγ₂_cl ht') hφeq
  have hs_in : s ∈ Ioo (0 : ℝ) 1 := by
    by_contra hnot
    have hs_end : s = 0 ∨ s = 1 := by
      simp only [mem_Ioo, not_and_or, not_lt] at hnot
      rcases hnot with h | h
      · exact Or.inl (le_antisymm h hs.1)
      · exact Or.inr (le_antisymm hs.2 h)
    have hφ1 : φ (γ₁' s) ∈ shrunkBottomArc ε ∪ shrunkUpperLeftArc x ε := by
      rcases hs_end with rfl | rfl
      · rw [hγ₁'_0]; exact Or.inl hγ₁0.2
      · rw [hγ₁'_1]; exact Or.inr hγ₁1.2
    by_cases ht'_in : t' ∈ Ioo (0 : ℝ) 1
    · have hmemΔ : φ (γ₂ t') ∈ equilateralTriangle := hφ_bij.mapsTo (hγ₂m t' ht'_in).1
      rw [← hφeq] at hmemΔ
      rcases hφ1 with hB | hUL
      · obtain ⟨a, b, ha, hb, hab, heq⟩ := hsides.1 hB
        have him := hmemΔ.1; rw [← heq] at him; simp [Complex.real_smul] at him
      · obtain ⟨a, b, ha, hb, hab, heq⟩ := hsides.2.1 hUL
        have h2 := hmemΔ.2.1; rw [← heq] at h2
        simp only [Complex.real_smul, add_re, add_im, mul_re, mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero, re_equilateralTopVertex,
          im_equilateralTopVertex] at h2
        have hdiv : (a * ((1 - x) * (Real.sqrt 3 / 2)) + b * (Real.sqrt 3 / 2)) /
            Real.sqrt 3 = (a * (1 - x) + b) / 2 := by
          field_simp [sqrt3_pos''.ne']
        linarith
    · have ht'_end : t' = 0 ∨ t' = 1 := by
        simp only [mem_Ioo, not_and_or, not_lt] at ht'_in
        rcases ht'_in with h | h
        · exact Or.inl (le_antisymm h ht'.1)
        · exact Or.inr (le_antisymm ht'.2 h)
      have hφ2 : φ (γ₂ t') ∈ shrunkRightArc ε ∪ shrunkLowerLeftArc x ε := by
        rcases ht'_end with h0 | h1
        · rw [h0]; exact Or.inl hγ₂0.2
        · rw [h1]; exact Or.inr hγ₂1.2
      exact Set.disjoint_left.mp (disjoint_shrunkArcs hε0 hε1) hφ1 (hφeq ▸ hφ2)
  have ht'_in : t' ∈ Ioo (0 : ℝ) 1 := by
    by_contra hnot
    have ht'_end : t' = 0 ∨ t' = 1 := by
      simp only [mem_Ioo, not_and_or, not_lt] at hnot
      rcases hnot with h | h
      · exact Or.inl (le_antisymm h ht'.1)
      · exact Or.inr (le_antisymm ht'.2 h)
    have hmemΔ : φ (γ₁' s) ∈ equilateralTriangle := hφ_bij.mapsTo (hγ₁'_in s hs_in).1
    rw [hφeq] at hmemΔ
    rcases ht'_end with h0 | h1
    · rw [h0] at hmemΔ
      obtain ⟨a, b, ha, hb, hab, heq⟩ := hsides.2.2.1 hγ₂0.2
      have h3 := hmemΔ.2.2; rw [← heq] at h3
      simp only [Complex.real_smul, add_re, add_im, mul_re, mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add, mul_one,
        re_equilateralTopVertex, im_equilateralTopVertex] at h3
      have hdiv : (b * (Real.sqrt 3 / 2)) / Real.sqrt 3 = b / 2 := by
        field_simp [sqrt3_pos''.ne']
      linarith
    · rw [h1] at hmemΔ
      obtain ⟨a, b, ha, hb, hab, heq⟩ := hsides.2.2.2 hγ₂1.2
      have h2 := hmemΔ.2.1; rw [← heq] at h2
      simp only [Complex.real_smul, smul_zero, zero_add, mul_re, mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero, re_equilateralTopVertex,
        im_equilateralTopVertex] at h2
      have hdiv : (b * ((1 - x) * (Real.sqrt 3 / 2))) / Real.sqrt 3 = b * (1 - x) / 2 := by
        field_simp [sqrt3_pos''.ne']
      linarith
  exact (hγ₁'_in s hs_in).2 (hEq ▸ (hγ₂m t' ht'_in).2)

/-- **Shrunk-arc critical sum bound**: at $p_c = 1/2$, the sum of the shrunk primary and shrunk
complementary crossing probabilities is at most $1$ for every $\delta > 0$. -/
theorem shrunk_triangularCrossingProb_add_le_one
    {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    {φ : ℂ → ℂ} (hφ_cont : ContinuousOn φ (closure Ω))
    (hφ_bij : BijOn φ Ω equilateralTriangle)
    (hφ_cl : BijOn φ (closure Ω) (closure equilateralTriangle))
    {x ε : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hε0 : 0 < ε) (hε1 : ε < min x (1 - x) / 4)
    {δ : ℝ} (hδ : 0 < δ) :
    triangularCrossingProb Ω (closure Ω ∩ φ ⁻¹' shrunkBottomArc ε)
        (closure Ω ∩ φ ⁻¹' shrunkUpperLeftArc x ε) δ criticalTriangularSiteProb +
      triangularCrossingProb Ω (closure Ω ∩ φ ⁻¹' shrunkRightArc ε)
        (closure Ω ∩ φ ⁻¹' shrunkLowerLeftArc x ε) δ criticalTriangularSiteProb ≤ 1 := by
  let μ := SimpleGraph.triangularLatticeGraph.siteMeasure criticalTriangularSiteProb
  let E₁ := triangularCrossingEvent Ω (closure Ω ∩ φ ⁻¹' shrunkBottomArc ε)
    (closure Ω ∩ φ ⁻¹' shrunkUpperLeftArc x ε) δ
  let E₂ := triangularCrossingEvent Ω (closure Ω ∩ φ ⁻¹' shrunkRightArc ε)
    (closure Ω ∩ φ ⁻¹' shrunkLowerLeftArc x ε) δ
  have hE₁m : MeasurableSet E₁ := measurableSet_triangularCrossingEvent hΩ.isBounded _ _ hδ
  have hE₂m : MeasurableSet E₂ := measurableSet_triangularCrossingEvent hΩ.isBounded _ _ hδ
  have hflip_eq : μ.real (flipConfig ⁻¹' E₂) = μ.real E₂ := by
    rw [← map_measureReal_apply measurable_flipConfig hE₂m]
    have hmap : Measure.map flipConfig μ = μ := by
      simp only [μ, SimpleGraph.siteMeasure_def]
      rw [map_flipConfig_bernoulliHomMeasure]
      congr 1; apply Subtype.ext; simp [unitInterval.symm, criticalTriangularSiteProb_coe]; norm_num
    rw [hmap]
  have hdisj := disjoint_shrunk_triangularCrossingEvent hΩ hφ_cont hφ_bij hφ_cl hx hε0 hε1 hδ
  rw [triangularCrossingProb_def, triangularCrossingProb_def, ← hflip_eq,
    ← measureReal_union hdisj (measurable_flipConfig hE₂m)]
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- **Discrete-to-Continuous Crossing Bridge**: if a discrete open walk stays inside
`Ω ∪ closure U₁ ∪ closure U₂` (with disjoint closed collars `closure U₁, closure U₂` meeting
`frontier Ω` inside `A₁, A₂` respectively) and its endpoints touch `closure U₁ \ Ω` and
`closure U₂ \ Ω`, then `σ ∈ triangularCrossingEvent Ω A₁ A₂ δ`. -/
theorem mem_triangularCrossingEvent_of_discrete_walk
    {Ω U₁ U₂ A₁ A₂ : Set ℂ} (hΩ : IsOpen Ω)
    (hdisj : Disjoint (closure U₁) (closure U₂))
    (hA₁ : closure U₁ ∩ frontier Ω ⊆ A₁)
    (hA₂ : closure U₂ ∩ frontier Ω ⊆ A₂)
    {δ : ℝ} (hδ : 0 < δ) {σ : (ℤ × ℤ) → Bool}
    {u v : ℤ × ℤ} (w : SimpleGraph.triangularLatticeGraph.Walk u v)
    (hopen : ∀ q ∈ w.support, σ q = true)
    (hsub : ∀ q ∈ w.support, triangularVoronoiCell δ q ⊆ Ω ∪ closure U₁ ∪ closure U₂)
    {p₁ p₂ : ℂ} (hp₁_cell : p₁ ∈ triangularVoronoiCell δ u) (hp₁_out : p₁ ∈ closure U₁ \ Ω)
    (hp₂_cell : p₂ ∈ triangularVoronoiCell δ v) (hp₂_out : p₂ ∈ closure U₂ \ Ω) :
    σ ∈ triangularCrossingEvent Ω A₁ A₂ δ := by
  have hex_path : ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = p₁ ∧ γ 1 = p₂ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (Ω ∪ closure U₁ ∪ closure U₂) ∩ triangularOpenRegion δ σ := by
    let S : Set ℂ := (Ω ∪ closure U₁ ∪ closure U₂) ∩ triangularOpenRegion δ σ
    have hseg_walk : ∀ {a b : ℤ × ℤ} (p : SimpleGraph.triangularLatticeGraph.Walk a b),
        (∀ q ∈ p.support, σ q = true) →
        (∀ q ∈ p.support, triangularVoronoiCell δ q ⊆ Ω ∪ closure U₁ ∪ closure U₂) →
        ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧
          γ 0 = (δ : ℂ) * triangularEmbed a ∧ γ 1 = (δ : ℂ) * triangularEmbed b ∧
          ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := by
      intro a b p
      induction p with
      | @nil a =>
        intro ho hs
        refine ⟨fun _ ↦ (δ : ℂ) * triangularEmbed a, continuousOn_const, rfl, rfl, fun _ _ ↦ ?_⟩
        have hmem : (δ : ℂ) * triangularEmbed a ∈ triangularVoronoiCell δ a := by simp
        exact ⟨hs a (by simp) hmem, mem_triangularOpenRegion.mpr ⟨a, ho a (by simp), hmem⟩⟩
      | @cons a b c hab p ih =>
        intro ho hs
        obtain ⟨γ₂, hγ₂c, hγ₂0, hγ₂1, hγ₂m⟩ := ih (fun q hq ↦ ho q (List.mem_cons_of_mem _ hq))
          (fun q hq ↦ hs q (List.mem_cons_of_mem _ hq))
        let ca : ℂ := (δ : ℂ) * triangularEmbed a
        let cb : ℂ := (δ : ℂ) * triangularEmbed b
        let m : ℂ := ((1 / 2 : ℝ) : ℂ) * (ca + cb)
        have hm := midpoint_mem_triangularVoronoiCell_of_adj hδ hab
        let γ₁ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * ca + (t : ℂ) * cb
        have hγ₁m : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ S := by
          intro t ht
          by_cases ht_half : t ≤ 1 / 2
          · have hmem : γ₁ t ∈ triangularVoronoiCell δ a := by
              have hcvx := convex_triangularVoronoiCell δ a
                (show ca ∈ triangularVoronoiCell δ a by simp [ca]) hm.1
                (show 0 ≤ 1 - 2 * t by linarith) (show 0 ≤ 2 * t by linarith [ht.1]) (by ring)
              have heq : (1 - 2 * t) • ca + (2 * t) • m = γ₁ t := by
                simp only [Complex.real_smul, m, γ₁]; push_cast; ring
              rwa [heq] at hcvx
            exact ⟨hs a (by simp) hmem, mem_triangularOpenRegion.mpr ⟨a, ho a (by simp), hmem⟩⟩
          · have hmem : γ₁ t ∈ triangularVoronoiCell δ b := by
              have hcvx := convex_triangularVoronoiCell δ b hm.2
                (show cb ∈ triangularVoronoiCell δ b by simp [cb])
                (show 0 ≤ 2 - 2 * t by linarith [ht.2]) (show 0 ≤ 2 * t - 1 by linarith) (by ring)
              have heq : (2 - 2 * t) • m + (2 * t - 1) • cb = γ₁ t := by
                simp only [Complex.real_smul, m, γ₁]; push_cast; ring
              rwa [heq] at hcvx
            have hb_mem : b ∈ (SimpleGraph.Walk.cons hab p).support :=
              List.mem_cons_of_mem _ p.start_mem_support
            exact ⟨hs b hb_mem hmem, mem_triangularOpenRegion.mpr ⟨b, ho b hb_mem, hmem⟩⟩
        let γ : ℝ → ℂ := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
        have hγ_half : γ₁ (2 * (1 / 2)) = γ₂ (2 * (1 / 2) - 1) := by
          simp [γ₁, cb, hγ₂0]
        have hγ_c : ContinuousOn γ (Icc 0 1) := by
          have h1 : ContinuousOn (fun t ↦ γ₁ (2 * t)) (Icc 0 (1 / 2)) := by
            unfold γ₁; fun_prop
          have h2 : ContinuousOn (fun t ↦ γ₂ (2 * t - 1)) (Icc (1 / 2) 1) :=
            hγ₂c.comp (by fun_prop) (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
            (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
          rw [hunion]
          refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
          · exact h1.congr fun t ht ↦ by simp only [γ, ht.2, ↓reduceIte]
          · refine h2.congr fun t ht ↦ ?_
            by_cases hle : t ≤ 1 / 2
            · have ht_eq : t = 1 / 2 := le_antisymm hle ht.1
              subst ht_eq; simp only [γ, le_rfl, ↓reduceIte, hγ_half]
            · simp only [γ, hle, ↓reduceIte]
        have hγ_0 : γ 0 = ca := by
          simp only [γ, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, γ₁]
          norm_num
        have hγ_1 : γ 1 = (δ : ℂ) * triangularEmbed c := by
          simp only [γ, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte,
            show (2 : ℝ) * 1 - 1 = 1 by norm_num, hγ₂1]
        refine ⟨γ, hγ_c, hγ_0, hγ_1, fun t ht ↦ ?_⟩
        by_cases hle : t ≤ 1 / 2
        · simp only [γ, hle, ↓reduceIte]; exact hγ₁m (2 * t) ⟨by linarith [ht.1], by linarith⟩
        · simp only [γ, hle, ↓reduceIte]; exact hγ₂m (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
    obtain ⟨γw, hγwc, hγw0, hγw1, hγwm⟩ := hseg_walk w hopen hsub
    let cu : ℂ := (δ : ℂ) * triangularEmbed u
    let cv : ℂ := (δ : ℂ) * triangularEmbed v
    let γ : ℝ → ℂ := fun t ↦
      if t ≤ 1 / 3 then ((1 - 3 * t : ℝ) : ℂ) * p₁ + ((3 * t : ℝ) : ℂ) * cu
      else if t ≤ 2 / 3 then γw (3 * t - 1)
      else ((3 - 3 * t : ℝ) : ℂ) * cv + ((3 * t - 2 : ℝ) : ℂ) * p₂
    have hγc : ContinuousOn γ (Icc 0 1) := by
      have h1 : ContinuousOn (fun t : ℝ ↦ ((1 - 3 * t : ℝ) : ℂ) * p₁ + ((3 * t : ℝ) : ℂ) * cu)
          (Icc 0 (1 / 3)) := by fun_prop
      have h2 : ContinuousOn (fun t : ℝ ↦ γw (3 * t - 1)) (Icc (1 / 3) (2 / 3)) :=
        hγwc.comp (by fun_prop) (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have h3 : ContinuousOn (fun t : ℝ ↦ ((3 - 3 * t : ℝ) : ℂ) * cv +
          ((3 * t - 2 : ℝ) : ℂ) * p₂) (Icc (2 / 3) 1) := by fun_prop
      have hu1 : Icc (0 : ℝ) 1 = Icc 0 (1 / 3) ∪ (Icc (1 / 3) (2 / 3) ∪ Icc (2 / 3) 1) := by
        rw [Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
          Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
      rw [hu1]
      refine ContinuousOn.union_of_isClosed (h1.congr fun t ht ↦ by simp only [γ, ht.2, ↓reduceIte])
        (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc)
        isClosed_Icc (isClosed_Icc.union isClosed_Icc)
      · refine h2.congr fun t ht ↦ ?_
        by_cases h13 : t ≤ 1 / 3
        · have ht_eq : t = 1 / 3 := le_antisymm h13 ht.1
          subst ht_eq
          simp only [γ, le_rfl, ↓reduceIte, show (3 : ℝ) * (1 / 3) - 1 = 0 by norm_num, hγw0, cu]
          norm_num
        · simp only [γ, h13, ht.2, ↓reduceIte]
      · refine h3.congr fun t ht ↦ ?_
        have h13 : ¬ t ≤ 1 / 3 := by linarith [ht.1]
        by_cases h23 : t ≤ 2 / 3
        · have ht_eq : t = 2 / 3 := le_antisymm h23 ht.1
          subst ht_eq
          simp only [γ, h13, le_rfl, ↓reduceIte, show (3 : ℝ) * (2 / 3) - 1 = 1 by norm_num,
            hγw1, cv]
          norm_num
        · simp only [γ, h13, h23, ↓reduceIte]
    have hγ0_eq : γ 0 = p₁ := by
      simp only [γ, show (0 : ℝ) ≤ 1 / 3 by norm_num, ↓reduceIte]; norm_num
    have hγ1_eq : γ 1 = p₂ := by
      simp only [γ, show ¬ ((1 : ℝ) ≤ 1 / 3) by norm_num, show ¬ ((1 : ℝ) ≤ 2 / 3) by norm_num,
        ↓reduceIte]
      norm_num
    refine ⟨γ, hγc, hγ0_eq, hγ1_eq, fun t ht ↦ ?_⟩
    by_cases h13 : t ≤ 1 / 3
    · simp only [γ, h13, ↓reduceIte]
      have hmem : ((1 - 3 * t : ℝ) : ℂ) * p₁ + ((3 * t : ℝ) : ℂ) * cu ∈
          triangularVoronoiCell δ u := by
        simpa [Complex.real_smul] using convex_triangularVoronoiCell δ u hp₁_cell
          (show cu ∈ triangularVoronoiCell δ u by simp [cu])
          (show 0 ≤ 1 - 3 * t by linarith) (show 0 ≤ 3 * t by linarith [ht.1]) (by ring)
      exact ⟨hsub u w.start_mem_support hmem,
        mem_triangularOpenRegion.mpr ⟨u, hopen u w.start_mem_support, hmem⟩⟩
    · by_cases h23 : t ≤ 2 / 3
      · simp only [γ, h13, h23, ↓reduceIte]
        exact hγwm (3 * t - 1) ⟨by linarith, by linarith⟩
      · simp only [γ, h13, h23, ↓reduceIte]
        have hmem : ((3 - 3 * t : ℝ) : ℂ) * cv + ((3 * t - 2 : ℝ) : ℂ) * p₂ ∈
            triangularVoronoiCell δ v := by
          simpa [Complex.real_smul] using convex_triangularVoronoiCell δ v
            (show cv ∈ triangularVoronoiCell δ v by simp [cv]) hp₂_cell
            (show 0 ≤ 3 - 3 * t by linarith [ht.2]) (show 0 ≤ 3 * t - 2 by linarith) (by ring)
        exact ⟨hsub v w.end_mem_support hmem,
          mem_triangularOpenRegion.mpr ⟨v, hopen v w.end_mem_support, hmem⟩⟩
  obtain ⟨γ, hγc, hγ0, hγ1, hγm⟩ := hex_path
  let F₁ : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ closure U₁ \ Ω}
  let F₂ : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ closure U₂ \ Ω}
  have hF₁_cl : IsClosed F₁ :=
    hγc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_closure.inter hΩ.isClosed_compl)
  have hF₂_cl : IsClosed F₂ :=
    hγc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_closure.inter hΩ.isClosed_compl)
  have h0_F₁ : (0 : ℝ) ∈ F₁ := ⟨⟨le_rfl, zero_le_one⟩, hγ0 ▸ hp₁_out⟩
  have h1_F₂ : (1 : ℝ) ∈ F₂ := ⟨⟨zero_le_one, le_rfl⟩, hγ1 ▸ hp₂_out⟩
  have hF₂_bdd : BddBelow F₂ := ⟨0, fun _ ht ↦ ht.1.1⟩
  let s₂ : ℝ := sInf F₂
  have hs₂_mem : s₂ ∈ F₂ := hF₂_cl.csInf_mem ⟨1, h1_F₂⟩ hF₂_bdd
  have h0_le_s₂ : 0 ≤ s₂ := hs₂_mem.1.1
  let F₁' : Set ℝ := F₁ ∩ Icc 0 s₂
  have hF₁'_cl : IsClosed F₁' := hF₁_cl.inter isClosed_Icc
  have h0_F₁' : (0 : ℝ) ∈ F₁' := ⟨h0_F₁, ⟨le_rfl, h0_le_s₂⟩⟩
  have hF₁'_bdd : BddAbove F₁' := ⟨s₂, fun _ ht ↦ ht.2.2⟩
  let s₁ : ℝ := sSup F₁'
  have hs₁_mem : s₁ ∈ F₁' := hF₁'_cl.csSup_mem ⟨0, h0_F₁'⟩ hF₁'_bdd
  have hs₁_lt_s₂ : s₁ < s₂ := lt_of_le_of_ne hs₁_mem.2.2 fun heq ↦
    Set.disjoint_left.mp hdisj (heq ▸ hs₁_mem.1.2.1) hs₂_mem.2.1
  have hIoo_in : ∀ t ∈ Ioo s₁ s₂, γ t ∈ Ω ∩ triangularOpenRegion δ σ := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨hs₁_mem.1.1.1.trans ht.1.le, ht.2.le.trans hs₂_mem.1.2⟩
    have hm := hγm t ht_Icc
    refine ⟨?_, hm.2⟩
    rcases hm.1 with (hΩt | h1t) | h2t
    · exact hΩt
    · by_contra hnot
      have ht_F₁' : t ∈ F₁' := ⟨⟨ht_Icc, h1t, hnot⟩, ⟨ht_Icc.1, ht.2.le⟩⟩
      exact absurd (le_csSup hF₁'_bdd ht_F₁') (not_le.mpr ht.1)
    · by_contra hnot
      have ht_F₂ : t ∈ F₂ := ⟨ht_Icc, h2t, hnot⟩
      exact absurd (csInf_le hF₂_bdd ht_F₂) (not_le.mpr ht.2)
  let η : ℝ → ℂ := fun t ↦ γ (s₁ + t * (s₂ - s₁))
  have hη_maps : MapsTo (fun t : ℝ ↦ s₁ + t * (s₂ - s₁)) (Icc 0 1) (Icc 0 1) := fun t ht ↦
    ⟨by nlinarith [hs₁_mem.1.1.1, hs₁_lt_s₂, ht.1], by nlinarith [hs₂_mem.1.2, hs₁_lt_s₂, ht.2]⟩
  have hη_cont : ContinuousOn η (Icc 0 1) :=
    hγc.comp (by fun_prop) hη_maps
  have hη_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, η t ∈ Ω ∩ triangularOpenRegion δ σ := fun t ht ↦
    hIoo_in _ ⟨by nlinarith [hs₁_lt_s₂, ht.1], by nlinarith [hs₁_lt_s₂, ht.2]⟩
  have hη0_cl : η 0 ∈ closure Ω := by
    have hlim : Tendsto η (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (η 0)) :=
      (hη_cont 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self
    have hne : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
    exact mem_closure_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin
      fun t ht ↦ (hη_Ioo t ht).1)
  have hη1_cl : η 1 ∈ closure Ω := by
    have hlim : Tendsto η (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (η 1)) :=
      (hη_cont 1 ⟨zero_le_one, le_rfl⟩).mono Ioo_subset_Icc_self
    have hne : (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩)
    exact mem_closure_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin
      fun t ht ↦ (hη_Ioo t ht).1)
  refine ⟨η, hη_cont, ?_, ?_, hη_Ioo⟩
  · apply hA₁
    refine ⟨by simpa [η] using hs₁_mem.1.2.1, ?_⟩
    rw [hΩ.frontier_eq]
    exact ⟨hη0_cl, by simpa [η] using hs₁_mem.1.2.2⟩
  · apply hA₂
    refine ⟨by simpa [η] using hs₂_mem.2.1, ?_⟩
    rw [hΩ.frontier_eq]
    exact ⟨hη1_cl, by simpa [η] using hs₂_mem.2.2⟩

end PushInAndExclusivity

end ProbabilityTheory
