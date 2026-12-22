module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Tactic.Linarith

/-!
# Genuine Nonlinearity and Concave Quadratic Flux Extensions

Defines genuine nonlinearity (`ScalarConservation.GenuinelyNonlinear`,
`ScalarConservation.GenuinelyNonlinearOn`) for scalar conservation-law fluxes $f : \mathbb{R} \to
\mathbb{R}$ as absence of affine restrictions on non-degenerate intervals, proves that strict
concavity or strict convexity on a set implies genuine nonlinearity there, and constructs the
canonical locally Lipschitz genuinely nonlinear extension `ScalarConservation.quadConcaveExt`
outside a compact range $[a, b]$.

## Main declarations

* `ScalarConservation.GenuinelyNonlinear`, `ScalarConservation.GenuinelyNonlinearOn`: absence of
  affine restrictions on non-degenerate intervals (globally and on a set $s \subseteq \mathbb{R}$).
* `ScalarConservation.GenuinelyNonlinearOn.of_strictConcaveOn`,
  `ScalarConservation.GenuinelyNonlinearOn.of_strictConvexOn`: strict concavity and strict
  convexity imply genuine nonlinearity.
* `ScalarConservation.quadConcaveExt`, `ScalarConservation.quadConcaveExt_eqOn`,
  `ScalarConservation.quadConcaveExt_locallyLipschitz`,
  `ScalarConservation.quadConcaveExt_genuinelyNonlinear`: quadratic extension preserving local
  Lipschitz regularity and genuine nonlinearity outside $[a, b]$.
* `ScalarConservation.not_genuinelyNonlinear_affine`, `ScalarConservation.genuinelyNonlinear_sq`:
  affine non-example and quadratic witness.

## References

* Fabio Ancona, Mohamed Bentaibi, Francesco Rossi, *On the continuum limit of the
  Follow-the-Leader model and its stability*, arXiv:2403.11526 (2024) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace ScalarConservation

open Set
open scoped NNReal

/-! ### Section 1: Genuine Nonlinearity and Strict Convexity / Concavity -/

section GenuinelyNonlinear

/-- A scalar flux $f : \mathbb{R} \to \mathbb{R}$ is genuinely nonlinear if it is not affine on
any non-degenerate closed interval $[a, b]$ with $a < b$. -/
def GenuinelyNonlinear (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ¬ ∃ m c : ℝ, ∀ x ∈ Icc a b, f x = m * x + c

lemma genuinelyNonlinear_def (f : ℝ → ℝ) :
    GenuinelyNonlinear f =
      (∀ a b : ℝ, a < b → ¬ ∃ m c : ℝ, ∀ x ∈ Icc a b, f x = m * x + c) := by
  rfl

@[simp, grind =]
lemma genuinelyNonlinear_iff {f : ℝ → ℝ} :
    GenuinelyNonlinear f ↔
      ∀ a b : ℝ, a < b → ¬ ∃ m c : ℝ, ∀ x ∈ Icc a b, f x = m * x + c :=
  Iff.rfl

/-- A scalar flux $f : \mathbb{R} \to \mathbb{R}$ is genuinely nonlinear on $s \subseteq
\mathbb{R}$ if it is not affine on any non-degenerate closed interval $[a, b] \subseteq s$. -/
def GenuinelyNonlinearOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → Icc a b ⊆ s → ¬ ∃ m c : ℝ, ∀ x ∈ Icc a b, f x = m * x + c

lemma genuinelyNonlinearOn_def (s : Set ℝ) (f : ℝ → ℝ) :
    GenuinelyNonlinearOn s f =
      (∀ a b : ℝ, a < b → Icc a b ⊆ s → ¬ ∃ m c : ℝ, ∀ x ∈ Icc a b, f x = m * x + c) := by
  rfl

@[simp, grind =]
lemma genuinelyNonlinearOn_iff {s : Set ℝ} {f : ℝ → ℝ} :
    GenuinelyNonlinearOn s f ↔
      ∀ a b : ℝ, a < b → Icc a b ⊆ s → ¬ ∃ m c : ℝ, ∀ x ∈ Icc a b, f x = m * x + c :=
  Iff.rfl

/-- Global genuine nonlinearity is equivalent to genuine nonlinearity on `Set.univ`. -/
theorem genuinelyNonlinear_iff_genuinelyNonlinearOn_univ (f : ℝ → ℝ) :
    GenuinelyNonlinear f ↔ GenuinelyNonlinearOn univ f := by
  simp [GenuinelyNonlinear, GenuinelyNonlinearOn]

/-- Monotonicity of genuine nonlinearity under subset inclusion. -/
theorem GenuinelyNonlinearOn.mono {s t : Set ℝ} {f : ℝ → ℝ}
    (hf : GenuinelyNonlinearOn t f) (hst : s ⊆ t) : GenuinelyNonlinearOn s f :=
  fun a b hab hsub ↦ hf a b hab (hsub.trans hst)

/-- Global genuine nonlinearity restricts to genuine nonlinearity on any subset. -/
theorem GenuinelyNonlinear.genuinelyNonlinearOn {f : ℝ → ℝ} (hf : GenuinelyNonlinear f)
    (s : Set ℝ) : GenuinelyNonlinearOn s f :=
  fun a b hab _ ↦ hf a b hab

/-- Any strictly concave function on a set $s \subseteq \mathbb{R}$ is genuinely nonlinear on
$s$. -/
theorem GenuinelyNonlinearOn.of_strictConcaveOn {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ s f) : GenuinelyNonlinearOn s f := by
  rintro a b hab hsub ⟨m, c, haff⟩
  have ha_mem : a ∈ s := hsub ⟨le_rfl, hab.le⟩
  have hb_mem : b ∈ s := hsub ⟨hab.le, le_rfl⟩
  have hmid_mem : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b ∈ Icc a b :=
    ⟨by linarith, by linarith⟩
  have hstrict := hf.2 ha_mem hb_mem hab.ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hlt : (1 / 2 : ℝ) * f a + (1 / 2 : ℝ) * f b <
      f ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) := by
    simpa [smul_eq_mul] using hstrict
  have hfa : f a = m * a + c := haff a ⟨le_rfl, hab.le⟩
  have hfb : f b = m * b + c := haff b ⟨hab.le, le_rfl⟩
  have hfmid : f ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) =
      m * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) + c := haff _ hmid_mem
  linarith

/-- Any strictly convex function on a set $s \subseteq \mathbb{R}$ is genuinely nonlinear on
$s$. -/
theorem GenuinelyNonlinearOn.of_strictConvexOn {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) : GenuinelyNonlinearOn s f := by
  rintro a b hab hsub ⟨m, c, haff⟩
  have ha_mem : a ∈ s := hsub ⟨le_rfl, hab.le⟩
  have hb_mem : b ∈ s := hsub ⟨hab.le, le_rfl⟩
  have hmid_mem : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b ∈ Icc a b :=
    ⟨by linarith, by linarith⟩
  have hstrict := hf.2 ha_mem hb_mem hab.ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hlt : f ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) <
      (1 / 2 : ℝ) * f a + (1 / 2 : ℝ) * f b := by
    simpa [smul_eq_mul] using hstrict
  have hfa : f a = m * a + c := haff a ⟨le_rfl, hab.le⟩
  have hfb : f b = m * b + c := haff b ⟨hab.le, le_rfl⟩
  have hfmid : f ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) =
      m * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) + c := haff _ hmid_mem
  linarith

end GenuinelyNonlinear

/-! ### Section 2: Concave Quadratic Extension Outside an Interval -/

section QuadConcaveExt

/-- Canonical quadratic extension of $f$ outside $[a, b]$: $f(a) - (x - a)^2$ for $x < a$,
$f(b) - (x - b)^2$ for $x > b$, and $f(x)$ on $[a, b]$. -/
def quadConcaveExt (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  if x < a then f a - (x - a) ^ 2
  else if b < x then f b - (x - b) ^ 2
  else f x

lemma quadConcaveExt_def (f : ℝ → ℝ) (a b : ℝ) :
    quadConcaveExt f a b = fun x ↦
      if x < a then f a - (x - a) ^ 2
      else if b < x then f b - (x - b) ^ 2
      else f x := by
  rfl

@[simp, grind =]
lemma quadConcaveExt_apply (f : ℝ → ℝ) (a b x : ℝ) :
    quadConcaveExt f a b x =
      if x < a then f a - (x - a) ^ 2
      else if b < x then f b - (x - b) ^ 2
      else f x := by
  rfl

/-- Agreement of `quadConcaveExt f a b` with $f$ on $[a, b]$. -/
theorem quadConcaveExt_eqOn (f : ℝ → ℝ) (a b : ℝ) :
    EqOn (quadConcaveExt f a b) f (Icc a b) := fun _ hx ↦ by
  rw [quadConcaveExt_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.1),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.2)]

/-- Evaluation of `quadConcaveExt f a b` to the left of $a$. -/
lemma quadConcaveExt_eq_of_lt {f : ℝ → ℝ} {a b x : ℝ} (hx : x < a) :
    quadConcaveExt f a b x = f a - (x - a) ^ 2 := by
  rw [quadConcaveExt_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `quadConcaveExt f a b` on $(-\infty, a]$ when $a \le b$. -/
lemma quadConcaveExt_eq_of_le_left {f : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) :
    quadConcaveExt f a b x = f a - (x - a) ^ 2 := by
  rcases eq_or_lt_of_le hx with hxa | hlt
  · rw [hxa, quadConcaveExt_eqOn f a b ⟨le_rfl, hab⟩]; ring
  · exact quadConcaveExt_eq_of_lt hlt

/-- Evaluation of `quadConcaveExt f a b` to the right of $b$ when $a \le b$. -/
lemma quadConcaveExt_eq_of_gt {f : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b) (hx : b < x) :
    quadConcaveExt f a b x = f b - (x - b) ^ 2 := by
  rw [quadConcaveExt_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hab.trans hx.le)),
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `quadConcaveExt f a b` on $[b, \infty)$ when $a \le b$. -/
lemma quadConcaveExt_eq_of_le_right {f : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    quadConcaveExt f a b x = f b - (x - b) ^ 2 := by
  rcases eq_or_lt_of_le hx with hxb | hgt
  · rw [← hxb, quadConcaveExt_eqOn f a b ⟨hab, le_rfl⟩]; ring
  · exact quadConcaveExt_eq_of_gt hab hgt

private lemma quad_lip_bound {c R u v : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) :
    |(-((u - c) ^ 2)) - (-((v - c) ^ 2))| ≤ (2 * R + 2 * |c|) * |u - v| := by
  have hfac : -((u - c) ^ 2) - -((v - c) ^ 2) = -(u + v - 2 * c) * (u - v) := by ring
  rw [hfac, abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have htri : |u + v - 2 * c| ≤ |u| + |v| + 2 * |c| := by
    calc |u + v - 2 * c| = |(u + v) + (-(2 * c))| := by ring_nf
      _ ≤ |u + v| + |-(2 * c)| := abs_add_le _ _
      _ ≤ |u| + |v| + 2 * |c| := by
        rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact add_le_add (abs_add_le _ _) le_rfl
  linarith

private lemma quadConcaveExt_lip_of_le {f : ℝ → ℝ} {a b R : ℝ} (hab : a ≤ b) {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Icc a b)) {x y : ℝ}
    (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) (hxy : x ≤ y) :
    |quadConcaveExt f a b x - quadConcaveExt f a b y| ≤
      ((K : ℝ) + (2 * R + 2 * |a| + 2 * |b|)) * (y - x) := by
  let L : ℝ := (K : ℝ) + (2 * R + 2 * |a| + 2 * |b|)
  have hR_nn : 0 ≤ R := by linarith [hx.1, hx.2]
  have hL_nn : 0 ≤ L := by positivity
  have hL_ge_left : 2 * R + 2 * |a| ≤ L := by
    dsimp only [L]; linarith [K.coe_nonneg, abs_nonneg b]
  have hL_ge_right : 2 * R + 2 * |b| ≤ L := by
    dsimp only [L]; linarith [K.coe_nonneg, abs_nonneg a]
  have hL_ge_K : (K : ℝ) ≤ L := by
    dsimp only [L]; linarith [hR_nn, abs_nonneg a, abs_nonneg b]
  by_cases hya : y ≤ a
  · have hx_abs : |x| ≤ R := abs_le.mpr hx
    have hy_abs : |y| ≤ R := abs_le.mpr hy
    rw [quadConcaveExt_eq_of_le_left hab (hxy.trans hya), quadConcaveExt_eq_of_le_left hab hya]
    have heq : f a - (x - a) ^ 2 - (f a - (y - a) ^ 2) =
        -((x - a) ^ 2) - -((y - a) ^ 2) := by ring
    rw [heq]
    calc |(-((x - a) ^ 2)) - -((y - a) ^ 2)|
        ≤ (2 * R + 2 * |a|) * |x - y| := quad_lip_bound hx_abs hy_abs
      _ ≤ L * (y - x) := by
          rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
          exact mul_le_mul_of_nonneg_right hL_ge_left (sub_nonneg.mpr hxy)
  · by_cases hbx : b ≤ x
    · have hx_abs : |x| ≤ R := abs_le.mpr hx
      have hy_abs : |y| ≤ R := abs_le.mpr hy
      rw [quadConcaveExt_eq_of_le_right hab hbx, quadConcaveExt_eq_of_le_right hab (hbx.trans hxy)]
      have heq : f b - (x - b) ^ 2 - (f b - (y - b) ^ 2) =
          -((x - b) ^ 2) - -((y - b) ^ 2) := by ring
      rw [heq]
      calc |(-((x - b) ^ 2)) - -((y - b) ^ 2)|
          ≤ (2 * R + 2 * |b|) * |x - y| := quad_lip_bound hx_abs hy_abs
        _ ≤ L * (y - x) := by
            rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
            exact mul_le_mul_of_nonneg_right hL_ge_right (sub_nonneg.mpr hxy)
    · have hay : a < y := not_le.mp hya
      have hxb : x < b := not_le.mp hbx
      let u : ℝ := max x a
      let v : ℝ := min y b
      have hxu : x ≤ u := le_max_left x a
      have huv : u ≤ v := max_le (le_min hxy hxb.le) (le_min hay.le hab)
      have hvy : v ≤ y := min_le_left y b
      have hu_mem : u ∈ Icc a b := ⟨le_max_right x a, max_le hxb.le hab⟩
      have hv_mem : v ∈ Icc a b := ⟨le_min hay.le hab, min_le_right y b⟩
      have hu_abs : |u| ≤ R := abs_le.mpr
        ⟨hx.1.trans hxu, (huv.trans hvy).trans hy.2⟩
      have hv_abs : |v| ≤ R := abs_le.mpr
        ⟨(hx.1.trans hxu).trans huv, hvy.trans hy.2⟩
      have h1 : |quadConcaveExt f a b x - quadConcaveExt f a b u| ≤ L * (u - x) := by
        by_cases hxa : x ≤ a
        · have hu_eq : u = a := max_eq_right hxa
          rw [hu_eq, quadConcaveExt_eq_of_le_left hab hxa,
            quadConcaveExt_eq_of_le_left hab le_rfl]
          have ha_abs : |a| ≤ R := by rw [← hu_eq]; exact hu_abs
          have heq : f a - (x - a) ^ 2 - (f a - (a - a) ^ 2) =
              -((x - a) ^ 2) - -((a - a) ^ 2) := by ring
          rw [heq]
          calc |(-((x - a) ^ 2)) - -((a - a) ^ 2)|
              ≤ (2 * R + 2 * |a|) * |x - a| := quad_lip_bound (abs_le.mpr hx) ha_abs
            _ ≤ L * (a - x) := by
                rw [abs_of_nonpos (sub_nonpos.mpr hxa), neg_sub]
                exact mul_le_mul_of_nonneg_right hL_ge_left (sub_nonneg.mpr hxa)
        · have hu_eq : u = x := max_eq_left (not_le.mp hxa).le
          rw [hu_eq, sub_self, abs_zero, sub_self, mul_zero]
      have h2 : |quadConcaveExt f a b u - quadConcaveExt f a b v| ≤ L * (v - u) := by
        rw [quadConcaveExt_eqOn f a b hu_mem, quadConcaveExt_eqOn f a b hv_mem]
        have hlip := hf.dist_le_mul u hu_mem v hv_mem
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_right hL_ge_K (sub_nonneg.mpr huv))
      have h3 : |quadConcaveExt f a b v - quadConcaveExt f a b y| ≤ L * (y - v) := by
        by_cases hby : b ≤ y
        · have hv_eq : v = b := min_eq_right hby
          rw [hv_eq, quadConcaveExt_eq_of_le_right hab le_rfl,
            quadConcaveExt_eq_of_le_right hab hby]
          have hb_abs : |b| ≤ R := by rw [← hv_eq]; exact hv_abs
          have heq : f b - (b - b) ^ 2 - (f b - (y - b) ^ 2) =
              -((b - b) ^ 2) - -((y - b) ^ 2) := by ring
          rw [heq]
          calc |(-((b - b) ^ 2)) - -((y - b) ^ 2)|
              ≤ (2 * R + 2 * |b|) * |b - y| := quad_lip_bound hb_abs (abs_le.mpr hy)
            _ ≤ L * (y - b) := by
                rw [abs_of_nonpos (sub_nonpos.mpr hby), neg_sub]
                exact mul_le_mul_of_nonneg_right hL_ge_right (sub_nonneg.mpr hby)
        · have hv_eq : v = y := min_eq_left (not_le.mp hby).le
          rw [hv_eq, sub_self, abs_zero, sub_self, mul_zero]
      have htri : |quadConcaveExt f a b x - quadConcaveExt f a b y| ≤
          |quadConcaveExt f a b x - quadConcaveExt f a b u| +
          |quadConcaveExt f a b u - quadConcaveExt f a b v| +
          |quadConcaveExt f a b v - quadConcaveExt f a b y| := by
        calc |quadConcaveExt f a b x - quadConcaveExt f a b y|
            ≤ |quadConcaveExt f a b x - quadConcaveExt f a b u| +
                |quadConcaveExt f a b u - quadConcaveExt f a b y| := abs_sub_le _ _ _
          _ ≤ |quadConcaveExt f a b x - quadConcaveExt f a b u| +
                (|quadConcaveExt f a b u - quadConcaveExt f a b v| +
                  |quadConcaveExt f a b v - quadConcaveExt f a b y|) :=
              add_le_add le_rfl (abs_sub_le _ _ _)
          _ = _ := by ring
      linarith

/-- If $a \le b$ and $f$ is Lipschitz on $[a, b]$, then `quadConcaveExt f a b` is locally
Lipschitz on $\mathbb{R}$. -/
theorem quadConcaveExt_locallyLipschitz {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Icc a b)) :
    LocallyLipschitz (quadConcaveExt f a b) := by
  intro x₀
  let R : ℝ := |x₀| + 1
  let L₀ : ℝ := (K : ℝ) + (2 * R + 2 * |a| + 2 * |b|)
  have hL₀_nn : 0 ≤ L₀ := by positivity
  refine ⟨⟨L₀, hL₀_nn⟩, Icc (-R) R, ?_, ?_⟩
  · refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨?_, ?_⟩) Ioo_subset_Icc_self
    · dsimp only [R]; linarith [neg_abs_le x₀]
    · dsimp only [R]; linarith [le_abs_self x₀]
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      exact quadConcaveExt_lip_of_le hab hf hx hy hxy
    · rw [abs_sub_comm (quadConcaveExt f a b x), abs_sub_comm x y,
        abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
      exact quadConcaveExt_lip_of_le hab hf hy hx hyx

private lemma quad_not_affine_on_Icc {v₀ c₀ e₁ e₂ m k : ℝ} (he : e₁ < e₂)
    (h1 : v₀ - (e₁ - c₀) ^ 2 = m * e₁ + k)
    (hm : v₀ - ((e₁ + e₂) / 2 - c₀) ^ 2 = m * ((e₁ + e₂) / 2) + k)
    (h2 : v₀ - (e₂ - c₀) ^ 2 = m * e₂ + k) : False := by
  have hdiff : (v₀ - (e₁ - c₀) ^ 2) - 2 * (v₀ - ((e₁ + e₂) / 2 - c₀) ^ 2) +
      (v₀ - (e₂ - c₀) ^ 2) = -((e₂ - e₁) ^ 2 / 2) := by ring
  have hlin : (m * e₁ + k) - 2 * (m * ((e₁ + e₂) / 2) + k) + (m * e₂ + k) = 0 := by ring
  have hsq : 0 < (e₂ - e₁) ^ 2 / 2 := by positivity
  linarith

/-- If $a \le b$ and $f$ is genuinely nonlinear on $[a, b]$, then `quadConcaveExt f a b` is
globally genuinely nonlinear on $\mathbb{R}$. -/
theorem quadConcaveExt_genuinelyNonlinear {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : GenuinelyNonlinearOn (Icc a b) f) :
    GenuinelyNonlinear (quadConcaveExt f a b) := by
  rintro c d hcd ⟨m, k, haff⟩
  by_cases hca : c < a
  · let e₂ : ℝ := min d a
    have he : c < e₂ := lt_min hcd hca
    have he₂_le : e₂ ≤ a := min_le_right d a
    let mid : ℝ := (c + e₂) / 2
    have h1 : quadConcaveExt f a b c = f a - (c - a) ^ 2 :=
      quadConcaveExt_eq_of_lt hca
    have hm : quadConcaveExt f a b mid = f a - (mid - a) ^ 2 :=
      quadConcaveExt_eq_of_lt (by dsimp only [mid]; linarith)
    have h2 : quadConcaveExt f a b e₂ = f a - (e₂ - a) ^ 2 :=
      quadConcaveExt_eq_of_le_left hab he₂_le
    have hc_mem : c ∈ Icc c d := ⟨le_rfl, hcd.le⟩
    have hm_mem : mid ∈ Icc c d :=
      ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith [min_le_left d a]⟩
    have he₂_mem : e₂ ∈ Icc c d := ⟨he.le, min_le_left d a⟩
    exact quad_not_affine_on_Icc he
      (h1 ▸ haff c hc_mem) (hm ▸ haff mid hm_mem) (h2 ▸ haff e₂ he₂_mem)
  · by_cases hbd : b < d
    · let e₁ : ℝ := max c b
      have he : e₁ < d := max_lt hcd hbd
      have hbe₁ : b ≤ e₁ := le_max_right c b
      let mid : ℝ := (e₁ + d) / 2
      have h1 : quadConcaveExt f a b e₁ = f b - (e₁ - b) ^ 2 :=
        quadConcaveExt_eq_of_le_right hab hbe₁
      have hm : quadConcaveExt f a b mid = f b - (mid - b) ^ 2 :=
        quadConcaveExt_eq_of_gt hab (by dsimp only [mid]; linarith)
      have h2 : quadConcaveExt f a b d = f b - (d - b) ^ 2 :=
        quadConcaveExt_eq_of_gt hab hbd
      have he₁_mem : e₁ ∈ Icc c d := ⟨le_max_left c b, he.le⟩
      have hm_mem : mid ∈ Icc c d :=
        ⟨by dsimp only [mid]; linarith [le_max_left c b], by dsimp only [mid]; linarith⟩
      have hd_mem : d ∈ Icc c d := ⟨hcd.le, le_rfl⟩
      exact quad_not_affine_on_Icc he
        (h1 ▸ haff e₁ he₁_mem) (hm ▸ haff mid hm_mem) (h2 ▸ haff d hd_mem)
    · have hsub : Icc c d ⊆ Icc a b := fun x hx ↦
        ⟨(not_lt.mp hca).trans hx.1, hx.2.trans (not_lt.mp hbd)⟩
      refine hf c d hcd hsub ⟨m, k, fun x hx ↦ ?_⟩
      rw [← quadConcaveExt_eqOn f a b (hsub hx)]
      exact haff x hx

end QuadConcaveExt

/-! ### Section 3: Witness Lemmas -/

section Witnesses

/-- Every affine function $x \mapsto m x + c$ fails to be genuinely nonlinear. -/
theorem not_genuinelyNonlinear_affine (m c : ℝ) :
    ¬ GenuinelyNonlinear (fun x ↦ m * x + c) := by
  intro h
  exact h 0 1 zero_lt_one ⟨m, c, fun _ _ ↦ rfl⟩

/-- The quadratic Burgers flux $x \mapsto x^2$ is genuinely nonlinear on $\mathbb{R}$. -/
theorem genuinelyNonlinear_sq : GenuinelyNonlinear (fun x : ℝ ↦ x ^ 2) := by
  rintro a b hab ⟨m, c, haff⟩
  have h1 : a ^ 2 = m * a + c := haff a ⟨le_rfl, hab.le⟩
  have hm : ((a + b) / 2) ^ 2 = m * ((a + b) / 2) + c :=
    haff ((a + b) / 2) ⟨by linarith, by linarith⟩
  have h2 : b ^ 2 = m * b + c := haff b ⟨hab.le, le_rfl⟩
  have hdiff : a ^ 2 - 2 * ((a + b) / 2) ^ 2 + b ^ 2 = (b - a) ^ 2 / 2 := by ring
  have hlin : (m * a + c) - 2 * (m * ((a + b) / 2) + c) + (m * b + c) = 0 := by ring
  have hsq : 0 < (b - a) ^ 2 / 2 := by positivity
  linarith

end Witnesses

end ScalarConservation
