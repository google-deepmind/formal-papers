module

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.L2Bracketing
public import PaperLib.Probability.EmpiricalProcess.LocalizedRademacher
public import PaperLib.Probability.EmpiricalProcess.Symmetrization

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Star Hulls, Critical Radii, and Finite / Convex-Hull Complexity Bounds

Reusable star-shaped localization geometry and critical-radius bounds for empirical
processes over general probability spaces:
1. Symmetrized star hulls (`ProbabilityTheory.symmStarHull`, built atop
   `ProbabilityTheory.starHull` from `LocalizedRademacher`), countable pointwise-dense
   preservation, and radial projection onto $L^2(\mu)$ balls
   (`ProbabilityTheory.hasCountablePointwiseDense_l2Ball_of_starShaped`).
2. Star-shaped and symmetrized critical radii (`ProbabilityTheory.IsStarCriticalRadius`,
   `ProbabilityTheory.IsCriticalRadius`) and star-scaling monotonicity
   (`ProbabilityTheory.absPopulationRademacherComplexity_l2Ball_le_mul`).
3. Localized critical-radius bounds for finite function classes
   (`ProbabilityTheory.exists_isCriticalRadius_finset`) and finite convex hulls
   (`ProbabilityTheory.exists_isCriticalRadius_convexHull_finset`).

## Main declarations

- `ProbabilityTheory.symmStarHull`: symmetrized difference star hull of a function class
  $\mathcal{F} \subseteq (\alpha \to \mathbb{R})$ built via `ProbabilityTheory.starHull`.
- `ProbabilityTheory.hasCountablePointwiseDense_starHull`,
  `ProbabilityTheory.hasCountablePointwiseDense_symmStarHull`: preservation of countable
  pointwise-dense subclasses under star and symmetrized star hulls.
- `ProbabilityTheory.IsStarCriticalRadius`, `ProbabilityTheory.IsCriticalRadius`,
  `ProbabilityTheory.absPopulationRademacherComplexity_l2Ball_le_mul`: critical radius predicates
  and star-scaling monotonicity on $L^2(\mu)$ balls.
- `ProbabilityTheory.exists_isCriticalRadius_finset`,
  `ProbabilityTheory.exists_isCriticalRadius_convexHull_finset`: localized critical-radius bounds
  for finite classes and finite convex hulls.

## References

* Zihao Li, Hui Lan, Vasilis Syrgkanis, Mengdi Wang, Masatoshi Uehara, *Regularized DeepIV with
  Model Selection*, arXiv:2403.04236 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Star Hulls, Symmetrized Star Hulls, and Pointwise Separability -/

section StarHull

/-- The symmetrized star hull of $\mathcal{F} \subseteq (\alpha \to \mathbb{R})$:
$\mathrm{symmStar}(\mathcal{F}) := \mathrm{star}(\{ f - f' : f, f' \in \mathcal{F} \})$. -/
def symmStarHull {α : Type*} (ℱ : Set (α → ℝ)) : Set (α → ℝ) :=
  starHull { d | ∃ f ∈ ℱ, ∃ f' ∈ ℱ, d = fun x ↦ f x - f' x }

/-- Definitional expansion of `symmStarHull`. -/
lemma symmStarHull_def {α : Type*} (ℱ : Set (α → ℝ)) :
    symmStarHull ℱ = starHull { d | ∃ f ∈ ℱ, ∃ f' ∈ ℱ, d = fun x ↦ f x - f' x } := rfl

/-- Membership characterization for `symmStarHull`. -/
@[simp, grind =] theorem mem_symmStarHull_iff {α : Type*} {ℱ : Set (α → ℝ)} {g : α → ℝ} :
    g ∈ symmStarHull ℱ ↔
      ∃ γ ∈ Set.Icc (0 : ℝ) 1, ∃ f ∈ ℱ, ∃ f' ∈ ℱ, g = fun x ↦ γ * (f x - f' x) := by
  simp only [symmStarHull_def, mem_starHull_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨d, ⟨f, hf, f', hf', hd⟩, γ, hγ0, hγ1, rfl⟩
    refine ⟨γ, ⟨hγ0, hγ1⟩, f, hf, f', hf', ?_⟩
    subst hd; ext x; rfl
  · rintro ⟨γ, hγ, f, hf, f', hf', rfl⟩
    exact ⟨fun x ↦ f x - f' x, ⟨f, hf, f', hf', rfl⟩, γ, hγ.1, hγ.2, rfl⟩

/-- The zero function belongs to `symmStarHull ℱ` whenever `ℱ` is nonempty. -/
theorem zero_mem_symmStarHull {α : Type*} {ℱ : Set (α → ℝ)} (hℱ : ℱ.Nonempty) :
    (0 : α → ℝ) ∈ symmStarHull ℱ :=
  let ⟨f, hf⟩ := hℱ
  mem_symmStarHull_iff.mpr ⟨0, left_mem_Icc.mpr zero_le_one, f, hf, f, hf, by ext x; simp⟩

/-- Pairwise differences of functions in `ℱ` belong to `symmStarHull ℱ`. -/
theorem sub_mem_symmStarHull {α : Type*} {ℱ : Set (α → ℝ)} {f f' : α → ℝ}
    (hf : f ∈ ℱ) (hf' : f' ∈ ℱ) : (fun x ↦ f x - f' x) ∈ symmStarHull ℱ :=
  mem_symmStarHull_iff.mpr ⟨1, right_mem_Icc.mpr zero_le_one, f, hf, f', hf', by ext x; simp⟩

/-- `starHull ℱ` is closed under scaling by `γ ∈ [0, 1]`. -/
theorem smul_mem_starHull {α : Type*} {ℱ : Set (α → ℝ)} {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {g : α → ℝ} (hg : g ∈ starHull ℱ) : γ • g ∈ starHull ℱ := by
  obtain ⟨f, hf, t, ht0, ht1, rfl⟩ := mem_starHull_iff.mp hg
  exact mem_starHull_iff.mpr ⟨f, hf, γ * t, mul_nonneg hγ.1 ht0,
    ((mul_le_mul_of_nonneg_right hγ.2 ht0).trans_eq (one_mul t)).trans ht1,
    by rw [smul_smul]⟩

/-- `symmStarHull ℱ` is closed under scaling by `γ ∈ [0, 1]`. -/
theorem smul_mem_symmStarHull {α : Type*} {ℱ : Set (α → ℝ)} {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {g : α → ℝ} (hg : g ∈ symmStarHull ℱ) : γ • g ∈ symmStarHull ℱ :=
  smul_mem_starHull hγ hg

/-- `symmStarHull ℱ` is closed under negation. -/
theorem neg_mem_symmStarHull {α : Type*} {ℱ : Set (α → ℝ)} {g : α → ℝ}
    (hg : g ∈ symmStarHull ℱ) : -g ∈ symmStarHull ℱ := by
  obtain ⟨γ, hγ, f, hf, f', hf', rfl⟩ := mem_symmStarHull_iff.mp hg
  exact mem_symmStarHull_iff.mpr ⟨γ, hγ, f', hf', f, hf, by ext x; simp; ring⟩

/-- `symmStarHull ℱ` is symmetric under pointwise negation. -/
theorem neg_image_symmStarHull {α : Type*} (ℱ : Set (α → ℝ)) :
    (-·) '' symmStarHull ℱ = symmStarHull ℱ := by
  ext g; exact ⟨fun ⟨h, hh, hgh⟩ ↦ hgh ▸ neg_mem_symmStarHull hh,
    fun hg ↦ ⟨-g, neg_mem_symmStarHull hg, neg_neg g⟩⟩

/-- Measurability transfers from `ℱ` to `starHull ℱ`. -/
theorem measurable_of_mem_starHull {α : Type*} [MeasurableSpace α] {ℱ : Set (α → ℝ)}
    (hmeas : ∀ f ∈ ℱ, Measurable f) {g : α → ℝ} (hg : g ∈ starHull ℱ) : Measurable g := by
  obtain ⟨f, hf, t, _, _, rfl⟩ := mem_starHull_iff.mp hg
  exact (hmeas f hf).const_smul t

/-- Measurability transfers from `ℱ` to `symmStarHull ℱ`. -/
theorem measurable_of_mem_symmStarHull {α : Type*} [MeasurableSpace α] {ℱ : Set (α → ℝ)}
    (hmeas : ∀ f ∈ ℱ, Measurable f) {g : α → ℝ} (hg : g ∈ symmStarHull ℱ) : Measurable g := by
  obtain ⟨γ, _, f, hf, f', hf', rfl⟩ := mem_symmStarHull_iff.mp hg
  exact measurable_const.mul ((hmeas f hf).sub (hmeas f' hf'))

/-- Uniform envelope bound on `starHull ℱ`. -/
theorem abs_le_of_mem_starHull {α : Type*} {ℱ : Set (α → ℝ)} {B : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B) {g : α → ℝ} (hg : g ∈ starHull ℱ) (x : α) : |g x| ≤ B := by
  obtain ⟨f, hf, t, ht0, ht1, rfl⟩ := mem_starHull_iff.mp hg
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht0]
  exact (mul_le_mul ht1 (hbdd f hf x) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)

/-- Uniform `2 * B` envelope bound on `symmStarHull ℱ`. -/
theorem abs_le_of_mem_symmStarHull {α : Type*} {ℱ : Set (α → ℝ)} {B : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B) {g : α → ℝ} (hg : g ∈ symmStarHull ℱ) (x : α) :
    |g x| ≤ 2 * B := by
  obtain ⟨γ, hγ, f, hf, f', hf', rfl⟩ := mem_symmStarHull_iff.mp hg
  rw [abs_mul, abs_of_nonneg hγ.1]
  have hd : |f x - f' x| ≤ 2 * B := by linarith [abs_sub (f x) (f' x), hbdd f hf x, hbdd f' hf' x]
  exact (mul_le_mul hγ.2 hd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma exists_rat_clamp_tendsto {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q : ℕ → ℚ, Tendsto (fun k ↦ max (0 : ℝ) (min 1 (q k : ℝ))) atTop (𝓝 γ) := by
  have hmem : γ ∈ closure (Set.range (Rat.cast : ℚ → ℝ)) := by
    rw [Rat.denseRange_cast.closure_eq]; exact Set.mem_univ γ
  obtain ⟨r, hr_mem, hr_lim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose q hq using fun k ↦ hr_mem k
  have hcont : Continuous (fun t : ℝ ↦ max (0 : ℝ) (min 1 t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have heq : max (0 : ℝ) (min 1 γ) = γ := by rw [min_eq_right hγ.2, max_eq_right hγ.1]
  exact ⟨q, heq ▸ (hcont.continuousAt.tendsto.comp (hr_lim.congr fun k ↦ (hq k).symm))⟩

/-- `starHull` preserves `HasCountablePointwiseDense`. -/
theorem hasCountablePointwiseDense_starHull {α : Type*} {ℱ : Set (α → ℝ)}
    (hℱ : HasCountablePointwiseDense ℱ) : HasCountablePointwiseDense (starHull ℱ) := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hℱ
  let φ : ℚ → ℝ := fun q ↦ max (0 : ℝ) (min 1 (q : ℝ))
  have hφ_mem : ∀ q : ℚ, φ q ∈ Set.Icc (0 : ℝ) 1 := fun q ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  refine ⟨(fun p : ℝ × (α → ℝ) ↦ p.1 • p.2) '' (Set.range φ ×ˢ ℱ₀), ?_,
    ((Set.countable_range φ).prod hcnt).image _, ?_⟩
  · rintro _ ⟨⟨r, f⟩, ⟨⟨q, rfl⟩, hf⟩, rfl⟩
    exact mem_starHull_iff.mpr ⟨f, hsub hf, φ q, (hφ_mem q).1, (hφ_mem q).2, rfl⟩
  · intro g hg
    obtain ⟨f, hf, γ, hγ0, hγ1, rfl⟩ := mem_starHull_iff.mp hg
    obtain ⟨q, hq⟩ := exists_rat_clamp_tendsto ⟨hγ0, hγ1⟩
    obtain ⟨u, hu, hu_lim⟩ := hlim f hf
    exact ⟨fun k ↦ φ (q k) • u k, fun k ↦ ⟨(φ (q k), u k), ⟨⟨q k, rfl⟩, hu k⟩, rfl⟩,
      fun x ↦ hq.mul (hu_lim x)⟩

/-- `symmStarHull` preserves `HasCountablePointwiseDense`. -/
theorem hasCountablePointwiseDense_symmStarHull {α : Type*} {ℱ : Set (α → ℝ)}
    (hℱ : HasCountablePointwiseDense ℱ) : HasCountablePointwiseDense (symmStarHull ℱ) := by
  rw [symmStarHull_def]; apply hasCountablePointwiseDense_starHull
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hℱ
  refine ⟨(fun p : (α → ℝ) × (α → ℝ) ↦ fun x ↦ p.1 x - p.2 x) '' (ℱ₀ ×ˢ ℱ₀), ?_,
    (hcnt.prod hcnt).image _, ?_⟩
  · rintro _ ⟨⟨f, f'⟩, ⟨hf, hf'⟩, rfl⟩; exact ⟨f, hsub hf, f', hsub hf', rfl⟩
  · rintro _ ⟨f, hf, f', hf', rfl⟩
    obtain ⟨u, hu, hu_lim⟩ := hlim f hf; obtain ⟨u', hu', hu'_lim⟩ := hlim f' hf'
    exact ⟨fun k x ↦ u k x - u' k x, fun k ↦ ⟨(u k, u' k), ⟨hu k, hu' k⟩, rfl⟩,
      fun x ↦ (hu_lim x).sub (hu'_lim x)⟩

private def radialScale {α : Type*} [MeasurableSpace α] (μ : Measure α) (r : ℝ)
    (u : α → ℝ) : ℝ :=
  if l2Norm μ u ≤ r then 1 else r / l2Norm μ u

private lemma radialScale_mem_Icc {α : Type*} [MeasurableSpace α] (μ : Measure α) {r : ℝ}
    (hr : 0 < r) (u : α → ℝ) : radialScale μ r u ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [radialScale]; split_ifs with hle
  · exact right_mem_Icc.mpr zero_le_one
  · push Not at hle; have hpos : 0 < l2Norm μ u := hr.trans hle
    exact ⟨div_nonneg hr.le hpos.le, (div_le_one hpos).mpr hle.le⟩

private lemma l2Norm_radialScale_smul_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {r : ℝ}
    (hr : 0 < r) (u : α → ℝ) : l2Norm μ (radialScale μ r u • u) ≤ r := by
  rw [l2Norm_smul, abs_of_nonneg (radialScale_mem_Icc μ hr u).1]; dsimp only [radialScale]
  split_ifs with hle
  · simpa using hle
  · push Not at hle; rw [div_mul_cancel₀ _ (hr.trans hle).ne']

private lemma tendsto_l2Norm_of_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {B : ℝ} {u : ℕ → α → ℝ} {f : α → ℝ}
    (hm_u : ∀ k, Measurable (u k)) (hbdd_u : ∀ k x, |u k x| ≤ B)
    (hlim : ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (f x))) :
    Tendsto (fun k ↦ l2Norm μ (u k)) atTop (𝓝 (l2Norm μ f)) := by
  have hsq_bdd : ∀ k x, ‖(u k x) ^ 2‖ ≤ B ^ 2 := fun k x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbdd_u k x) 2
  exact Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_integral_of_dominated_convergence (fun _ ↦ B ^ 2)
      (fun k ↦ ((hm_u k).pow_const 2).aestronglyMeasurable) (integrable_const (B ^ 2))
      (fun k ↦ ae_of_all μ (hsq_bdd k)) (ae_of_all μ fun x ↦ (hlim x).pow 2))

private lemma tendsto_radialScale_one {α : Type*} [MeasurableSpace α] (μ : Measure α) {r : ℝ}
    (hr : 0 < r) {u : ℕ → α → ℝ} {f : α → ℝ} (hf : l2Norm μ f ≤ r)
    (hnorm : Tendsto (fun k ↦ l2Norm μ (u k)) atTop (𝓝 (l2Norm μ f))) :
    Tendsto (fun k ↦ radialScale μ r (u k)) atTop (𝓝 1) := by
  rcases (l2Norm_nonneg μ f).eq_or_lt with h0 | hpos
  · exact tendsto_const_nhds.congr'
      ((hnorm.eventually (Iic_mem_nhds (h0 ▸ hr))).mono fun k hk ↦ by simp [radialScale, hk])
  · have hcont : ContinuousAt (fun t : ℝ ↦ min (1 : ℝ) (r / t)) (l2Norm μ f) :=
      continuousAt_const.min (continuousAt_const.div continuousAt_id hpos.ne')
    refine ((min_eq_left ((one_le_div hpos).mpr hf)) ▸ hcont.tendsto.comp hnorm).congr'
      ((hnorm.eventually (Ioi_mem_nhds hpos)).mono fun k hk ↦ ?_)
    dsimp only [radialScale, Function.comp_apply]; split_ifs with hle
    · exact min_eq_left ((one_le_div hk).mpr hle)
    · push Not at hle; exact min_eq_right ((div_le_one hk).mpr hle.le)

/-- Radial projection preserves `HasCountablePointwiseDense` on $L^2(\mu)$ balls of
star-shaped bounded measurable classes. -/
theorem hasCountablePointwiseDense_l2Ball_of_starShaped {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {ℱ₀ : Set (α → ℝ)}
    (hstar : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ ℱ₀, γ • f ∈ ℱ₀)
    (hsep : HasCountablePointwiseDense ℱ₀) (hmeas : ∀ f ∈ ℱ₀, Measurable f)
    {B : ℝ} (hbdd : ∀ f ∈ ℱ₀, ∀ x, |f x| ≤ B) {r : ℝ} (hr : 0 < r) :
    HasCountablePointwiseDense { f ∈ ℱ₀ | l2Norm μ f ≤ r } := by
  obtain ⟨𝒟₀, hsub, hcnt, hlim⟩ := hsep
  let T : (α → ℝ) → (α → ℝ) := fun u ↦ radialScale μ r u • u
  refine ⟨T '' 𝒟₀, ?_, hcnt.image T, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨hstar (radialScale μ r u) (radialScale_mem_Icc μ hr u) u (hsub hu),
      l2Norm_radialScale_smul_le μ hr u⟩
  · rintro f ⟨hf, hfr⟩
    obtain ⟨u, hu, hu_lim⟩ := hlim f hf
    have hsc := tendsto_radialScale_one μ hr hfr (tendsto_l2Norm_of_bdd μ
      (fun k ↦ hmeas _ (hsub (hu k))) (fun k ↦ hbdd _ (hsub (hu k))) hu_lim)
    exact ⟨fun k ↦ T (u k), fun k ↦ mem_image_of_mem T (hu k), fun x ↦ by
      simpa [T] using hsc.mul (hu_lim x)⟩

end StarHull

/-! ### 2. Critical Radii and Star-Scaling Monotonicity -/

section CriticalRadius

/-- A positive radius $\delta > 0$ is a star critical radius for $(\mu, n, \mathcal{F}_0)$ if
$\mathfrak{R}_{[n], \mu}^{\mathrm{abs}}(\{ f \in \mathcal{F}_0 : \|f\|_{L^2(\mu)} \le \delta \})
\le \delta^2$. -/
def IsStarCriticalRadius {α : Type*} [MeasurableSpace α] (μ : Measure α) (n : ℕ)
    (ℱ₀ : Set (α → ℝ)) (δ : ℝ) : Prop :=
  0 < δ ∧ absPopulationRademacherComplexity (Fin n) μ { f ∈ ℱ₀ | l2Norm μ f ≤ δ } ≤ δ ^ 2

/-- A positive radius $\delta > 0$ is a critical radius for $(\mu, n, \mathcal{F})$ if it is a
star critical radius for the symmetrized star hull $\mathrm{symmStar}(\mathcal{F})$. -/
def IsCriticalRadius {α : Type*} [MeasurableSpace α] (μ : Measure α) (n : ℕ)
    (ℱ : Set (α → ℝ)) (δ : ℝ) : Prop :=
  IsStarCriticalRadius μ n (symmStarHull ℱ) δ

/-- Definitional expansion of `IsStarCriticalRadius`. -/
lemma isStarCriticalRadius_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (n : ℕ)
    (ℱ₀ : Set (α → ℝ)) (δ : ℝ) :
    IsStarCriticalRadius μ n ℱ₀ δ =
      (0 < δ ∧ absPopulationRademacherComplexity (Fin n) μ { f ∈ ℱ₀ | l2Norm μ f ≤ δ } ≤ δ ^ 2) :=
  rfl

/-- Characterization of `IsStarCriticalRadius`. -/
@[simp, grind =] theorem isStarCriticalRadius_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} {ℱ₀ : Set (α → ℝ)} {δ : ℝ} :
    IsStarCriticalRadius μ n ℱ₀ δ ↔
      0 < δ ∧ absPopulationRademacherComplexity (Fin n) μ { f ∈ ℱ₀ | l2Norm μ f ≤ δ } ≤ δ ^ 2 :=
  Iff.rfl

/-- Definitional expansion of `IsCriticalRadius`. -/
lemma isCriticalRadius_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (n : ℕ)
    (ℱ : Set (α → ℝ)) (δ : ℝ) :
    IsCriticalRadius μ n ℱ δ = IsStarCriticalRadius μ n (symmStarHull ℱ) δ := rfl

/-- Characterization of `IsCriticalRadius`. -/
@[simp, grind =] theorem isCriticalRadius_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} {ℱ : Set (α → ℝ)} {δ : ℝ} :
    IsCriticalRadius μ n ℱ δ ↔
      0 < δ ∧
        absPopulationRademacherComplexity (Fin n) μ
          { f ∈ symmStarHull ℱ | l2Norm μ f ≤ δ } ≤ δ ^ 2 :=
  Iff.rfl

/-- Pointwise empirical Rademacher star-scaling on $L^2(\mu)$ balls: for $0 < \delta \le r$ and
star-shaped bounded $\mathcal{F}_0$,
$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\{f \in \mathcal{F}_0 : \|f\|_{L^2(\mu)} \le r\}) \le
(r / \delta) \widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\{f \in \mathcal{F}_0 : \|f\|_{L^2(\mu)} \le
\delta\})$. -/
theorem absEmpiricalRademacherComplexity_l2Ball_le_mul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {n : ℕ} {ℱ₀ : Set (α → ℝ)}
    (hstar : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ ℱ₀, γ • f ∈ ℱ₀)
    {B : ℝ} (hbdd : ∀ f ∈ ℱ₀, ∀ x, |f x| ≤ B)
    {δ r : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (x : Fin n → α) :
    absEmpiricalRademacherComplexity { f ∈ ℱ₀ | l2Norm μ f ≤ r } x ≤
      (r / δ) * absEmpiricalRademacherComplexity { f ∈ ℱ₀ | l2Norm μ f ≤ δ } x := by
  have hr : 0 < r := hδ.trans_le hδr
  have hsub : { f ∈ ℱ₀ | l2Norm μ f ≤ r } ⊆
      ((r / δ) • ·) '' { f ∈ ℱ₀ | l2Norm μ f ≤ δ } := by
    intro f ⟨hf, hfr⟩
    refine ⟨(δ / r) • f, ⟨hstar (δ / r) ⟨div_nonneg hδ.le hr.le, (div_le_one hr).mpr hδr⟩ f hf,
      ?_⟩, by ext y; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hδ.ne', hr.ne']⟩
    rw [l2Norm_smul, abs_of_pos (div_pos hδ hr)]
    exact (mul_le_mul_of_nonneg_left hfr (div_nonneg hδ.le hr.le)).trans_eq
      (div_mul_cancel₀ δ hr.ne')
  have hbd : ∃ C, ∀ g ∈ ((r / δ) • ·) '' { f ∈ ℱ₀ | l2Norm μ f ≤ δ },
      ∀ i : Fin n, |g (x i)| ≤ C := by
    refine ⟨(r / δ) * max B 0, ?_⟩
    rintro _ ⟨f, ⟨hf, _⟩, rfl⟩ i
    dsimp only; rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (div_pos hr hδ)]
    exact mul_le_mul_of_nonneg_left ((hbdd f hf (x i)).trans (le_max_left B 0))
      (div_nonneg hr.le hδ.le)
  calc absEmpiricalRademacherComplexity { f ∈ ℱ₀ | l2Norm μ f ≤ r } x
      ≤ absEmpiricalRademacherComplexity (((r / δ) • ·) '' { f ∈ ℱ₀ | l2Norm μ f ≤ δ }) x :=
        absEmpiricalRademacherComplexity_mono hsub hbd
    _ = |r / δ| * absEmpiricalRademacherComplexity { f ∈ ℱ₀ | l2Norm μ f ≤ δ } x :=
        absEmpiricalRademacherComplexity_smul _ _ _
    _ = (r / δ) * absEmpiricalRademacherComplexity { f ∈ ℱ₀ | l2Norm μ f ≤ δ } x := by
        rw [abs_of_pos (div_pos hr hδ)]

private lemma integrable_absEmpiricalRademacherComplexity_of_pointwiseDense {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) {𝒢 : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ g ∈ 𝒢, ∀ x, |g x| ≤ M) :
    Integrable (absEmpiricalRademacherComplexity 𝒢 : (Fin n → α) → ℝ)
      (Measure.pi fun _ : Fin n ↦ μ) := by
  obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep
  exact (integrable_absEmpiricalRademacherComplexity_of_bdd μ hcnt
    (fun g hg ↦ hmeas g (hsub hg)) hM (fun g hg ↦ hbdd g (hsub hg))).congr
    (ae_of_all _ fun x ↦
      (absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x).symm)

/-- Population Rademacher star-scaling on $L^2(\mu)$ balls: for $0 < \delta \le r$ and
star-shaped bounded measurable pointwise-separable $\mathcal{F}_0$,
$\mathfrak{R}_{[n], \mu}^{\mathrm{abs}}(\{f \in \mathcal{F}_0 : \|f\|_{L^2(\mu)} \le r\}) \le
(r / \delta) \mathfrak{R}_{[n], \mu}^{\mathrm{abs}}(\{f \in \mathcal{F}_0 : \|f\|_{L^2(\mu)} \le
\delta\})$. -/
theorem absPopulationRademacherComplexity_l2Ball_le_mul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) {ℱ₀ : Set (α → ℝ)}
    (hstar : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ ℱ₀, γ • f ∈ ℱ₀)
    (hsep : HasCountablePointwiseDense ℱ₀) (hmeas : ∀ f ∈ ℱ₀, Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ₀, ∀ x, |f x| ≤ B)
    {δ r : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) :
    absPopulationRademacherComplexity (Fin n) μ { f ∈ ℱ₀ | l2Norm μ f ≤ r } ≤
      (r / δ) * absPopulationRademacherComplexity (Fin n) μ { f ∈ ℱ₀ | l2Norm μ f ≤ δ } := by
  have hint_δ := integrable_absEmpiricalRademacherComplexity_of_pointwiseDense μ n
    (hasCountablePointwiseDense_l2Ball_of_starShaped μ hstar hsep hmeas hbdd hδ)
    (fun f hf ↦ hmeas f hf.1) hB (fun f hf ↦ hbdd f hf.1)
  have hint_r := integrable_absEmpiricalRademacherComplexity_of_pointwiseDense μ n
    (hasCountablePointwiseDense_l2Ball_of_starShaped μ hstar hsep hmeas hbdd (hδ.trans_le hδr))
    (fun f hf ↦ hmeas f hf.1) hB (fun f hf ↦ hbdd f hf.1)
  rw [absPopulationRademacherComplexity_def, absPopulationRademacherComplexity_def,
    ← integral_const_mul]
  exact integral_mono hint_r (hint_δ.const_mul (r / δ)) fun x ↦
    absEmpiricalRademacherComplexity_l2Ball_le_mul μ hstar hbdd hδ hδr x

/-- Critical-radius specialization of `absPopulationRademacherComplexity_l2Ball_le_mul`:
when `IsStarCriticalRadius μ n ℱ₀ δ` and `δ ≤ r`, the ball complexity is at most `r * δ`. -/
theorem absPopulationRademacherComplexity_l2Ball_le_mul_of_isStarCriticalRadius {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) {ℱ₀ : Set (α → ℝ)}
    (hstar : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ ℱ₀, γ • f ∈ ℱ₀)
    (hsep : HasCountablePointwiseDense ℱ₀) (hmeas : ∀ f ∈ ℱ₀, Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ₀, ∀ x, |f x| ≤ B)
    {δ r : ℝ} (hcrit : IsStarCriticalRadius μ n ℱ₀ δ) (hδr : δ ≤ r) :
    absPopulationRademacherComplexity (Fin n) μ { f ∈ ℱ₀ | l2Norm μ f ≤ r } ≤ r * δ := by
  refine (absPopulationRademacherComplexity_l2Ball_le_mul μ n hstar hsep hmeas hB hbdd hcrit.1
    hδr).trans ?_
  calc (r / δ) * absPopulationRademacherComplexity (Fin n) μ { f ∈ ℱ₀ | l2Norm μ f ≤ δ }
      ≤ (r / δ) * δ ^ 2 := mul_le_mul_of_nonneg_left hcrit.2
          (div_nonneg (hcrit.1.le.trans hδr) hcrit.1.le)
    _ = r * δ := by field_simp [hcrit.1.ne']

/-- Monotonicity of `IsStarCriticalRadius` in `δ`: any `r ≥ δ` is also a star critical radius. -/
theorem IsStarCriticalRadius.of_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {n : ℕ} {ℱ₀ : Set (α → ℝ)}
    (hstar : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ ℱ₀, γ • f ∈ ℱ₀)
    (hsep : HasCountablePointwiseDense ℱ₀) (hmeas : ∀ f ∈ ℱ₀, Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ₀, ∀ x, |f x| ≤ B)
    {δ r : ℝ} (hcrit : IsStarCriticalRadius μ n ℱ₀ δ) (hδr : δ ≤ r) :
    IsStarCriticalRadius μ n ℱ₀ r :=
  ⟨hcrit.1.trans_le hδr, (absPopulationRademacherComplexity_l2Ball_le_mul_of_isStarCriticalRadius
    μ n hstar hsep hmeas hB hbdd hcrit hδr).trans (by nlinarith [hcrit.1])⟩

end CriticalRadius

/-! ### 3. Pointwise Lipschitz Contraction, Self-Bounding Quadratic Bound, and Finite Classes -/

section FiniteAndConvexCriticalRadius

private lemma exists_finset_image {α β : Type*} (s : Finset α) (f : α → β) :
    ∃ t : Finset β, (∀ a ∈ s, f a ∈ t) ∧ (∀ b ∈ t, ∃ a ∈ s, f a = b) := by
  classical
  exact ⟨s.image f, fun a ha ↦ Finset.mem_image_of_mem f ha,
    fun b hb ↦ by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb; exact ⟨a, ha, rfl⟩⟩

@[instance_reducible]
private def signFintype (n : ℕ) : Fintype (Fin n → ℤˣ) := inferInstance

private lemma card_signFintype : ∀ n : ℕ, Fintype.card (Fin n → ℤˣ) = 2 ^ n
  | 0 => Fintype.card_eq_one_iff.mpr
      ⟨fun i ↦ Fin.elim0 i, fun f ↦ funext fun i ↦ Fin.elim0 i⟩
  | n + 1 => by
      rw [← Fintype.card_congr (Fin.consEquiv (fun _ ↦ ℤˣ)), Fintype.card_prod,
        show Fintype.card ℤˣ = 2 by decide]
      exact (congrArg (2 * ·) (card_signFintype n)).trans (pow_succ' 2 n).symm

private lemma expect_sign_eq_sum {n : ℕ} {inst : Fintype (Fin n → ℤˣ)}
    (f : (Fin n → ℤˣ) → ℝ) :
    @Finset.expect (Fin n → ℤˣ) ℝ _ _ (@Finset.univ (Fin n → ℤˣ) inst) f =
      ((2 : ℝ) ^ n)⁻¹ * @Finset.sum (Fin n → ℤˣ) ℝ _
        (@Finset.univ (Fin n → ℤˣ) (signFintype n)) f := by
  have hcard : @Fintype.card (Fin n → ℤˣ) inst = 2 ^ n :=
    (@Fintype.card_congr _ _ inst (signFintype n) (Equiv.refl _)).trans (card_signFintype n)
  have hsum : @Finset.sum (Fin n → ℤˣ) ℝ _ (@Finset.univ (Fin n → ℤˣ) inst) f =
      @Finset.sum (Fin n → ℤˣ) ℝ _ (@Finset.univ (Fin n → ℤˣ) (signFintype n)) f :=
    @Fintype.sum_equiv (Fin n → ℤˣ) (Fin n → ℤˣ) ℝ inst (signFintype n) _
      (Equiv.refl _) f f (fun _ ↦ rfl)
  rw [Finset.expect, NNRat.smul_def, Finset.card_univ, NNRat.cast_inv, NNRat.cast_natCast,
    hcard, Nat.cast_pow, Nat.cast_ofNat, hsum]

/-- Pointwise Ledoux--Talagrand contraction for `absEmpiricalRademacherComplexity`: if
$\psi(y, \cdot)$ is $L$-Lipschitz ($L \ge 0$) with $\psi(y, 0) = 0$ for each $y$, then
$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\{ y \mapsto \psi(y, g(y)) : g \in \mathcal{F} \}) \le
2 L\,\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{F})$. -/
theorem absEmpiricalRademacherComplexity_comp_pointwise_lipschitz_le {α : Type*} {n : ℕ}
    {ℱ : Set (α → ℝ)} (x : Fin n → α) {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ i : Fin n, |f (x i)| ≤ C)
    {L : ℝ} (hL : 0 ≤ L) (ψ : α → ℝ → ℝ) (hψ : ∀ y u v, |ψ y u - ψ y v| ≤ L * |u - v|)
    (hψ0 : ∀ y, ψ y 0 = 0) :
    absEmpiricalRademacherComplexity ((fun g y ↦ ψ y (g y)) '' ℱ) x ≤
      2 * L * absEmpiricalRademacherComplexity ℱ x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨g₀, hg₀⟩ := hℱ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : Fin n → ℤˣ, ∃ g ∈ ℱ,
      sSup ((fun h : α → ℝ ↦ |(n : ℝ)⁻¹ *
        ∑ i, ((ε i : ℤ) : ℝ) * h (x i)|) '' ((fun g y ↦ ψ y (g y)) '' ℱ)) - η <
      |(n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * ψ (x i) (g (x i))| := by
    intro ε
    have hne_img : ((fun h : α → ℝ ↦ |(n : ℝ)⁻¹ *
        ∑ i, ((ε i : ℤ) : ℝ) * h (x i)|) '' ((fun g y ↦ ψ y (g y)) '' ℱ)).Nonempty :=
      ⟨_, mem_image_of_mem _ ⟨g₀, hg₀, rfl⟩⟩
    obtain ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne_img (sub_lt_self _ hη)
    exact ⟨g, hg, hlt⟩
  choose g hg_mem hg_lt using hex
  obtain ⟨T₀, hT₀_mem, hT₀_ex⟩ :=
    exists_finset_image (Finset.univ : Finset (Fin n → ℤˣ)) (fun ε i ↦ g ε (x i))
  have hT₀ : T₀.Nonempty := ⟨_, hT₀_mem _ (Finset.mem_univ (fun _ ↦ 1))⟩
  have hcontr : ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → ℤˣ, T₀.sup' hT₀
        (fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * ψ (x i) (t i)|) ≤
      2 * L * (((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → ℤˣ, T₀.sup' hT₀
        (fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * t i|)) := by
    have h0 := expect_sup'_abs_sum_rademacher_lipschitz_le hT₀ hL (fun i u ↦ ψ (x i) u)
      (fun i u v ↦ hψ (x i) u v) (fun i ↦ hψ0 (x i))
    rwa [expect_sign_eq_sum, expect_sign_eq_sum] at h0
  have hlhs : absEmpiricalRademacherComplexity ((fun g y ↦ ψ y (g y)) '' ℱ) x - η ≤
      (n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → ℤˣ, T₀.sup' hT₀
        (fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * ψ (x i) (t i)|)) := by
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [absEmpiricalRademacherComplexity_def, expect_sign_eq_sum, Fintype.card_fin]
    have hsub_eq : ((2 : ℝ) ^ n)⁻¹ * (∑ ε : Fin n → ℤˣ,
          sSup ((fun f : α → ℝ ↦ |(n : ℝ)⁻¹ *
            ∑ i, ((ε i : ℤ) : ℝ) * f (x i)|) '' ((fun g y ↦ ψ y (g y)) '' ℱ))) - η =
        ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → ℤˣ,
          (sSup ((fun f : α → ℝ ↦ |(n : ℝ)⁻¹ *
            ∑ i, ((ε i : ℤ) : ℝ) * f (x i)|) '' ((fun g y ↦ ψ y (g y)) '' ℱ)) - η) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_signFintype n,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_sub, inv_mul_cancel_left₀ h2n_pos.ne']
    rw [hsub_eq, mul_left_comm (n : ℝ)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h2n_pos.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ε _ ↦ (hg_lt ε).le.trans ?_
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left
      ((Finset.le_sup'_iff hT₀).mpr ⟨fun i ↦ g ε (x i), hT₀_mem ε (Finset.mem_univ ε), le_rfl⟩) hnn
  have hrhs : (n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → ℤˣ, T₀.sup' hT₀
        (fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * t i|)) ≤
      absEmpiricalRademacherComplexity ℱ x := by
    rw [absEmpiricalRademacherComplexity_def, expect_sign_eq_sum, Fintype.card_fin, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ε _ ↦ ?_
    rw [Finset.mul₀_sup' hnn _ T₀ hT₀]
    refine (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ ?_
    obtain ⟨δ, _, rfl⟩ := hT₀_ex t ht
    have hmul_abs : (n : ℝ)⁻¹ * |∑ i, ((ε i : ℤ) : ℝ) * g δ (x i)| =
        |(n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g δ (x i)| := by rw [abs_mul, abs_of_nonneg hnn]
    rw [hmul_abs]
    have hbd_ε : BddAbove ((fun f : α → ℝ ↦ |(n : ℝ)⁻¹ *
        ∑ i, ((ε i : ℤ) : ℝ) * f (x i)|) '' ℱ) := by
      refine ⟨max C 0, ?_⟩; rintro _ ⟨f, hf, rfl⟩
      dsimp only; rw [abs_mul, abs_of_nonneg hnn]
      have hsum : |∑ i, ((ε i : ℤ) : ℝ) * f (x i)| ≤ (n : ℝ) * max C 0 := by
        calc |∑ i, ((ε i : ℤ) : ℝ) * f (x i)|
            ≤ ∑ i, |((ε i : ℤ) : ℝ) * f (x i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin n, max C 0 := Finset.sum_le_sum fun i _ ↦ by
              have hi := (hbdd f hf i).trans (le_max_left C 0)
              rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hi]
          _ = (n : ℝ) * max C 0 := by simp
      exact (mul_le_mul_of_nonneg_left hsum hnn).trans_eq (inv_mul_cancel_left₀ hn_pos.ne' _)
    exact le_csSup hbd_ε (mem_image_of_mem _ (hg_mem δ))
  have hmid := (mul_le_mul_of_nonneg_left hcontr hnn).trans_eq (mul_left_comm _ (2 * L) _)
  linarith [hlhs.trans (hmid.trans (mul_le_mul_of_nonneg_left hrhs (by positivity)))]

/-- Pointwise Ledoux--Talagrand contraction for `absPopulationRademacherComplexity` over
pointwise-separable bounded measurable classes. -/
theorem absPopulationRademacherComplexity_comp_pointwise_lipschitz_le {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ f ∈ ℱ, ∀ y, |f y| ≤ C)
    {L : ℝ} (hL : 0 ≤ L) (ψ : α → ℝ → ℝ)
    (hψ_comp : ∀ f ∈ ℱ, Measurable (fun y ↦ ψ y (f y)))
    (hψ : ∀ y u v, |ψ y u - ψ y v| ≤ L * |u - v|) (hψ0 : ∀ y, ψ y 0 = 0) :
    absPopulationRademacherComplexity (Fin n) μ ((fun g y ↦ ψ y (g y)) '' ℱ) ≤
      2 * L * absPopulationRademacherComplexity (Fin n) μ ℱ := by
  obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep
  have hsep' : HasCountablePointwiseDense ((fun g y ↦ ψ y (g y)) '' ℱ) := by
    refine ⟨(fun g y ↦ ψ y (g y)) '' 𝒟, image_mono hsub, hcnt.image _, ?_⟩
    rintro h ⟨g, hg, hgh⟩
    obtain ⟨u, hu, hu_lim⟩ := hlim g hg
    refine ⟨fun k y ↦ ψ y (u k y), fun k ↦ mem_image_of_mem (fun g y ↦ ψ y (g y)) (hu k),
      fun y ↦ ?_⟩
    have hcont : Continuous (ψ y) :=
      continuous_iff_continuousAt.mpr fun z ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ by
        refine ⟨ε / (L + 1), div_pos hε (by positivity), fun w hw ↦ ?_⟩
        calc dist (ψ y w) (ψ y z) = |ψ y w - ψ y z| := Real.dist_eq _ _
          _ ≤ L * |w - z| := hψ y w z
          _ ≤ (L + 1) * |w - z| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (L + 1) * (ε / (L + 1)) :=
              mul_lt_mul_of_pos_left (by simpa [Real.dist_eq] using hw) (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
    rw [← hgh]; exact hcont.continuousAt.tendsto.comp (hu_lim y)
  have hint1 := integrable_absEmpiricalRademacherComplexity_of_pointwiseDense μ n hsep'
    (by rintro h ⟨g, hg, hgh⟩; rw [← hgh]; exact hψ_comp g hg) (mul_nonneg hL hC)
    (fun h ⟨g, hg, hgh⟩ y ↦ by
      rw [← hgh]
      have h0 : |g y - 0| ≤ C := by simpa using hbdd g hg y
      simpa [hψ0 y] using (hψ y (g y) 0).trans (mul_le_mul_of_nonneg_left h0 hL))
  have hint2 := integrable_absEmpiricalRademacherComplexity_of_pointwiseDense μ n
    ⟨𝒟, hsub, hcnt, hlim⟩ hmeas hC hbdd
  rw [absPopulationRademacherComplexity_def, absPopulationRademacherComplexity_def,
    ← integral_const_mul]
  exact integral_mono hint1 (hint2.const_mul (2 * L)) fun x ↦
    absEmpiricalRademacherComplexity_comp_pointwise_lipschitz_le x
      (fun f hf i ↦ hbdd f hf (x i)) hL ψ hψ hψ0

private def sqClip_aux (B u : ℝ) : ℝ := (max (-B) (min B u)) ^ 2

private lemma sqClip_aux_zero {B : ℝ} (hB : 0 ≤ B) : sqClip_aux B 0 = 0 := by
  simp [sqClip_aux, min_eq_right hB, max_eq_right (neg_nonpos.mpr hB)]

private lemma sqClip_aux_eq_sq {B u : ℝ} (hu : |u| ≤ B) : sqClip_aux B u = u ^ 2 := by
  have h := abs_le.mp hu; simp [sqClip_aux, min_eq_right h.2, max_eq_right h.1]

private lemma sqClip_aux_lipschitz {B : ℝ} (hB : 0 ≤ B) (u v : ℝ) :
    |sqClip_aux B u - sqClip_aux B v| ≤ 2 * B * |u - v| := by
  let c : ℝ → ℝ := fun t ↦ max (-B) (min B t)
  have hc_bdd : ∀ t, |c t| ≤ B := fun t ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hmin : ∀ a b : ℝ, |min B a - min B b| ≤ |a - b| := fun a b ↦ by
    have h1 : ∀ x y : ℝ, min B x ≤ min B y + |x - y| := fun x y ↦ by
      rw [← min_add_add_right]
      exact min_le_min (le_add_of_nonneg_right (abs_nonneg _)) (by linarith [le_abs_self (x - y)])
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (h1 a b),
      sub_le_iff_le_add'.mpr ((abs_sub_comm a b) ▸ h1 b a)⟩
  have hmax : ∀ a b : ℝ, |max (-B) a - max (-B) b| ≤ |a - b| := fun a b ↦ by
    have h1 : ∀ x y : ℝ, max (-B) x ≤ max (-B) y + |x - y| := fun x y ↦ by
      rw [← max_add_add_right]
      exact max_le_max (le_add_of_nonneg_right (abs_nonneg _)) (by linarith [le_abs_self (x - y)])
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (h1 a b),
      sub_le_iff_le_add'.mpr ((abs_sub_comm a b) ▸ h1 b a)⟩
  dsimp only [sqClip_aux]
  have hdiff : (c u) ^ 2 - (c v) ^ 2 = (c u + c v) * (c u - c v) := by ring
  rw [hdiff, abs_mul]
  exact mul_le_mul (by linarith [abs_add_le (c u) (c v), hc_bdd u, hc_bdd v])
    ((hmax _ _).trans (hmin u v)) (abs_nonneg _) (by positivity)

private lemma sup'_sqrt_eq_sqrt_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (g : ι → ℝ) : s.sup' hs (fun i ↦ √(g i)) = √(s.sup' hs g) := by
  refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ Real.sqrt_le_sqrt (Finset.le_sup' g hi)) ?_
  obtain ⟨i₀, hi₀, heq⟩ := s.exists_mem_eq_sup' hs g
  rw [heq]
  exact Finset.le_sup'_of_le (fun i ↦ √(g i)) hi₀ le_rfl

private lemma absPopulationRademacherComplexity_finset_le_of_empRad_le_sqrt_empL2 {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (S : Finset (α → ℝ)) (hS : S.Nonempty) (hmeas : ∀ g ∈ S, Measurable g)
    {M : ℝ} (hM : 0 < M) (hbdd : ∀ g ∈ S, ∀ x, |g x| ≤ M)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl2 : ∀ g ∈ S, l2Norm μ g ≤ δ)
    {R : ℝ} (hR : 0 ≤ R)
    (hemp : ∀ x : Fin n → α, absEmpiricalRademacherComplexity (S : Set (α → ℝ)) x ≤
      √R * S.sup' hS (fun g ↦ √((n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i)) ^ 2))) :
    absPopulationRademacherComplexity (Fin n) μ (S : Set (α → ℝ)) ≤ 8 * M * R + √R * δ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have ⟨g₀, hg₀⟩ := hS
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨Φ, hΦ_def⟩ : ∃ Φ : ℝ, Φ = absPopulationRademacherComplexity (Fin n) μ (S : Set (α → ℝ)) :=
    ⟨_, rfl⟩
  rw [← hΦ_def]
  have hΦ_nn : 0 ≤ Φ := hΦ_def ▸ integral_nonneg fun x ↦ absEmpiricalRademacherComplexity_nonneg _ x
  obtain ⟨Y, hY_def⟩ : ∃ Y : (Fin n → α) → ℝ,
      Y = fun x ↦ S.sup' hS (fun g ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i)) ^ 2) := ⟨_, rfl⟩
  have hY_nn : ∀ x, 0 ≤ Y x := fun x ↦ by
    rw [hY_def]
    exact (Finset.le_sup'_iff hS).mpr ⟨g₀, hg₀,
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
  have hY_meas : Measurable Y := by
    rw [hY_def]
    convert Finset.measurable_sup' (s := S) hS
      (f := fun g (x : Fin n → α) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i)) ^ 2)
      (fun g hg ↦ measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (hmeas g hg).comp (measurable_pi_apply i) |>.pow_const 2)) using 1
    ext x; simp [Finset.sup'_apply]
  have hY_bdd : ∀ x, Y x ≤ M ^ 2 := fun x ↦ by
    rw [hY_def]
    refine Finset.sup'_le hS _ fun g hg ↦ ?_
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i)) ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, M ^ 2 := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd g hg (x i)) 2)
            (by positivity)
      _ = M ^ 2 := by simp [hn_pos.ne']
  have hsqrtY_lp : MemLp (fun x ↦ √(Y x)) 2 Pn :=
    MemLp.of_bound hY_meas.sqrt.aestronglyMeasurable M (ae_of_all Pn fun x ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_sqrt (hY_bdd x)).trans_eq (Real.sqrt_sq hM.le))
  have hcs : ∫ x, √(Y x) ∂Pn ≤ √(∫ x, Y x ∂Pn) := by
    have h1 := integral_abs_le_l2Norm hsqrtY_lp
    have habs : (fun x ↦ |√(Y x)|) = fun x ↦ √(Y x) :=
      funext fun x ↦ abs_of_nonneg (Real.sqrt_nonneg _)
    have hsq : ∫ x, (√(Y x)) ^ 2 ∂Pn = ∫ x, Y x ∂Pn :=
      integral_congr_ae (ae_of_all Pn fun x ↦ Real.sq_sqrt (hY_nn x))
    rw [habs, l2Norm_def, hsq] at h1
    exact h1
  obtain ⟨S_sq, hS_sq_mem, hS_sq_ex⟩ := exists_finset_image S (fun g y ↦ (g y) ^ 2)
  have hS_sq_eq : (S_sq : Set (α → ℝ)) = (fun g y ↦ (g y) ^ 2) '' (S : Set (α → ℝ)) := by
    ext h; constructor
    · intro hh; obtain ⟨g, hg, rfl⟩ := hS_sq_ex h hh; exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact hS_sq_mem g hg
  have hY_le_disc : ∀ x, Y x ≤ δ ^ 2 + empiricalSupDiscrepancy μ (S_sq : Set (α → ℝ)) x :=
    fun x ↦ by
      rw [hY_def]
      refine Finset.sup'_le hS _ fun g hg ↦ ?_
      have hg_sq : (fun y ↦ (g y) ^ 2) ∈ (S_sq : Set (α → ℝ)) := hS_sq_mem g hg
      have hemp_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i)) ^ 2 =
          empiricalExpectation x (fun y ↦ (g y) ^ 2) := by
        simp [empiricalExpectation_def, Fintype.card_fin]
      have hint_le : ∫ y, (g y) ^ 2 ∂μ ≤ δ ^ 2 := by
        rw [← l2Norm_sq]
        exact (pow_le_pow_left₀ (l2Norm_nonneg μ g) (hl2 g hg) 2)
      have hdisc_le : |empiricalExpectation x (fun y ↦ (g y) ^ 2) - ∫ y, (g y) ^ 2 ∂μ| ≤
          empiricalSupDiscrepancy μ (S_sq : Set (α → ℝ)) x := by
        rw [empiricalSupDiscrepancy_def]
        refine le_csSup ⟨2 * M ^ 2, ?_⟩ (mem_image_of_mem _ hg_sq)
        rintro _ ⟨h, hh, rfl⟩
        obtain ⟨g', hg', rfl⟩ := hS_sq_ex h hh
        have h1 : |∫ y, (g' y) ^ 2 ∂μ| ≤ M ^ 2 := by
          calc |∫ y, (g' y) ^ 2 ∂μ| = ‖∫ y, (g' y) ^ 2 ∂μ‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ y, ‖(g' y) ^ 2‖ ∂μ := norm_integral_le_integral_norm _
            _ ≤ ∫ _ : α, M ^ 2 ∂μ := integral_mono
                (Integrable.of_bound ((hmeas g' hg').pow_const 2).aestronglyMeasurable (M ^ 2)
                  (ae_of_all μ fun y ↦ by
                    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
                    exact pow_le_pow_left₀ (abs_nonneg _) (hbdd g' hg' y) 2)).norm
                (integrable_const _) fun y ↦ by
                  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hbdd g' hg' y) 2
            _ = M ^ 2 := by simp
        have h2 : |empiricalExpectation x (fun y ↦ (g' y) ^ 2)| ≤ M ^ 2 := by
          rw [empiricalExpectation_def, Fintype.card_fin, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
          have hsum : |∑ i : Fin n, (g' (x i)) ^ 2| ≤ (n : ℝ) * M ^ 2 := by
            calc |∑ i : Fin n, (g' (x i)) ^ 2|
                ≤ ∑ i : Fin n, |(g' (x i)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _ : Fin n, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hbdd g' hg' (x i)) 2
              _ = (n : ℝ) * M ^ 2 := by simp
          exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq
            (inv_mul_cancel_left₀ hn_pos.ne' _)
        linarith [abs_sub (empiricalExpectation x (fun y ↦ (g' y) ^ 2)) (∫ y, (g' y) ^ 2 ∂μ)]
      linarith [hemp_eq, hint_le, hdisc_le,
        le_abs_self (empiricalExpectation x (fun y ↦ (g y) ^ 2) - ∫ y, (g y) ^ 2 ∂μ)]
  have himg_eq : (fun g y ↦ (g y) ^ 2) '' (S : Set (α → ℝ)) =
      (fun g y ↦ sqClip_aux M (g y)) '' (S : Set (α → ℝ)) := by
    ext h; constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨g, hg, funext fun y ↦ sqClip_aux_eq_sq (hbdd g hg y)⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨g, hg, funext fun y ↦ (sqClip_aux_eq_sq (hbdd g hg y)).symm⟩
  have hcontr : absPopulationRademacherComplexity (Fin n) μ (S_sq : Set (α → ℝ)) ≤ 4 * M * Φ := by
    rw [hS_sq_eq, himg_eq, hΦ_def]
    calc absPopulationRademacherComplexity (Fin n) μ
          ((fun g y ↦ sqClip_aux M (g y)) '' (S : Set (α → ℝ)))
        ≤ 2 * (2 * M) * absPopulationRademacherComplexity (Fin n) μ (S : Set (α → ℝ)) :=
          absPopulationRademacherComplexity_comp_pointwise_lipschitz_le μ n
            (HasCountablePointwiseDense.of_countable S.countable_toSet)
            (fun g hg ↦ hmeas g hg) hM.le (fun g hg ↦ hbdd g hg) (by positivity)
            (fun _ u ↦ sqClip_aux M u)
            (fun g hg ↦ (measurable_const.max (measurable_const.min (hmeas g hg))).pow_const 2)
            (fun _ u v ↦ sqClip_aux_lipschitz hM.le u v) (fun _ ↦ sqClip_aux_zero hM.le)
      _ = 4 * M * absPopulationRademacherComplexity (Fin n) μ (S : Set (α → ℝ)) := by ring
  have hEY_le : ∫ x, Y x ∂Pn ≤ δ ^ 2 + 8 * M * Φ := by
    have hY_int : Integrable Y Pn := Integrable.of_bound hY_meas.aestronglyMeasurable (M ^ 2)
      (ae_of_all Pn fun x ↦ by rw [Real.norm_of_nonneg (hY_nn x)]; exact hY_bdd x)
    have hmeas_sq : ∀ h ∈ (S_sq : Set (α → ℝ)), Measurable h := by
      intro h hh; obtain ⟨g, hg, rfl⟩ := hS_sq_ex h hh; exact (hmeas g hg).pow_const 2
    have hbdd_sq : ∀ h ∈ (S_sq : Set (α → ℝ)), ∀ y, |h y| ≤ M ^ 2 := by
      intro h hh y; obtain ⟨g, hg, rfl⟩ := hS_sq_ex h hh
      dsimp only; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbdd g hg y) 2
    have hdisc_int : Integrable (empiricalSupDiscrepancy μ (S_sq : Set (α → ℝ))) Pn :=
      integrable_empiricalSupDiscrepancy_of_bdd μ
        S_sq.countable_toSet hmeas_sq (sq_nonneg M) hbdd_sq
    calc ∫ x, Y x ∂Pn
        ≤ ∫ x, (δ ^ 2 + empiricalSupDiscrepancy μ (S_sq : Set (α → ℝ)) x) ∂Pn :=
          integral_mono hY_int ((integrable_const _).add hdisc_int) hY_le_disc
      _ = δ ^ 2 + ∫ x, empiricalSupDiscrepancy μ (S_sq : Set (α → ℝ)) x ∂Pn := by
          rw [integral_add (integrable_const _) hdisc_int, integral_const, probReal_univ,
            smul_eq_mul, one_mul]
      _ ≤ δ ^ 2 + 2 * absPopulationRademacherComplexity (Fin n) μ (S_sq : Set (α → ℝ)) := by
          linarith [integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) μ
            S_sq.countable_toSet hmeas_sq (sq_nonneg M) hbdd_sq]
      _ ≤ δ ^ 2 + 8 * M * Φ := by linarith
  have hΦ_le : Φ ≤ √R * √(δ ^ 2 + 8 * M * Φ) := by
    have hrad_int := integrable_absEmpiricalRademacherComplexity_of_bdd (κ := Fin n) μ
      S.countable_toSet hmeas hM.le hbdd
    have hsqrt_int : Integrable (fun x ↦ √R * √(Y x)) Pn :=
      (hsqrtY_lp.integrable one_le_two).const_mul (√R)
    conv_lhs => rw [hΦ_def]
    calc absPopulationRademacherComplexity (Fin n) μ (S : Set (α → ℝ))
        ≤ ∫ x, √R * √(Y x) ∂Pn := integral_mono hrad_int hsqrt_int fun x ↦ by
            refine (hemp x).trans_eq ?_
            rw [hY_def, sup'_sqrt_eq_sqrt_sup' S hS
              (fun g ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i)) ^ 2)]
      _ = √R * ∫ x, √(Y x) ∂Pn := integral_const_mul _ _
      _ ≤ √R * √(∫ x, Y x ∂Pn) := mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg R)
      _ ≤ √R * √(δ ^ 2 + 8 * M * Φ) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEY_le)
            (Real.sqrt_nonneg R)
  have hsq : Φ ^ 2 ≤ R * (δ ^ 2 + 8 * M * Φ) := by
    calc Φ ^ 2 ≤ (√R * √(δ ^ 2 + 8 * M * Φ)) ^ 2 := pow_le_pow_left₀ hΦ_nn hΦ_le 2
      _ = (√R) ^ 2 * (√(δ ^ 2 + 8 * M * Φ)) ^ 2 := mul_pow _ _ _
      _ = R * (δ ^ 2 + 8 * M * Φ) := by rw [Real.sq_sqrt hR, Real.sq_sqrt (by positivity)]
  have hquad : (Φ - 4 * M * R) ^ 2 ≤ (√R * δ + 4 * M * R) ^ 2 := by
    have hRδ : (√R * δ) ^ 2 = R * δ ^ 2 := by rw [mul_pow, Real.sq_sqrt hR]
    have hcross : 0 ≤ 8 * M * R * (√R * δ) := by positivity
    nlinarith
  have hrhs_nn : 0 ≤ √R * δ + 4 * M * R := by positivity
  nlinarith

private lemma exists_finset_symmStar_l2Ball_net {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {ℱ : Set (α → ℝ)} (hfin : ℱ.Finite)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ S_loc : Finset (α → ℝ),
      (0 : α → ℝ) ∈ S_loc ∧ (∀ g ∈ S_loc, Measurable g) ∧
      (∀ g ∈ S_loc, ∀ x, |g x| ≤ 2 * B) ∧ (∀ g ∈ S_loc, l2Norm μ g ≤ δ) ∧
      S_loc.card ≤ 1 + ℱ.ncard * ℱ.ncard ∧
      { g ∈ symmStarHull ℱ | l2Norm μ g ≤ δ } ⊆ convexHull ℝ (S_loc : Set (α → ℝ)) := by
  classical
  let F : Finset (α → ℝ) := hfin.toFinset
  let d : (α → ℝ) × (α → ℝ) → (α → ℝ) := fun p ↦
    radialScale μ δ (fun y ↦ p.1 y - p.2 y) • (fun y ↦ p.1 y - p.2 y)
  let S_loc : Finset (α → ℝ) := insert 0 ((F ×ˢ F).image d)
  have h0_in : (0 : α → ℝ) ∈ S_loc := Finset.mem_insert_self 0 _
  refine ⟨S_loc, h0_in, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg; rcases Finset.mem_insert.mp hg with rfl | hg'
    · exact measurable_const
    · obtain ⟨⟨f, f'⟩, hff', rfl⟩ := Finset.mem_image.mp hg'
      obtain ⟨hf, hf'⟩ := Finset.mem_product.mp hff'
      exact measurable_const.mul ((hmeas f (hfin.mem_toFinset.mp hf)).sub
        (hmeas f' (hfin.mem_toFinset.mp hf')))
  · intro g hg x; rcases Finset.mem_insert.mp hg with rfl | hg'
    · simp only [Pi.zero_apply, abs_zero]; positivity
    · obtain ⟨⟨f, f'⟩, hff', rfl⟩ := Finset.mem_image.mp hg'
      obtain ⟨hf, hf'⟩ := Finset.mem_product.mp hff'
      have hsc := radialScale_mem_Icc μ hδ (fun y ↦ f y - f' y)
      dsimp only [d]; rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hsc.1]
      have hd : |f x - f' x| ≤ 2 * B := by
        linarith [abs_sub (f x) (f' x), hbdd f (hfin.mem_toFinset.mp hf) x,
          hbdd f' (hfin.mem_toFinset.mp hf') x]
      exact (mul_le_mul hsc.2 hd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro g hg; rcases Finset.mem_insert.mp hg with rfl | hg'
    · simp [hδ.le]
    · obtain ⟨⟨f, f'⟩, _, rfl⟩ := Finset.mem_image.mp hg'; exact l2Norm_radialScale_smul_le μ hδ _
  · calc S_loc.card ≤ ((F ×ˢ F).image d).card + 1 := Finset.card_insert_le _ _
      _ ≤ (F ×ˢ F).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = F.card * F.card + 1 := by rw [Finset.card_product]
      _ = 1 + ℱ.ncard * ℱ.ncard := by rw [Set.ncard_eq_toFinset_card ℱ hfin]; ring
  · intro g ⟨hg_symm, hg_l2⟩
    obtain ⟨γ, hγ, f, hf, f', hf', rfl⟩ := mem_symmStarHull_iff.mp hg_symm
    let u : α → ℝ := fun y ↦ f y - f' y
    let γ₀ : ℝ := radialScale μ δ u
    have hγ₀_pos : 0 < γ₀ := by
      dsimp only [γ₀, radialScale]; split_ifs with hle
      · exact zero_lt_one
      · push Not at hle; exact div_pos hδ (hδ.trans hle)
    have hγ_le : γ ≤ γ₀ := by
      dsimp only [γ₀, radialScale]; split_ifs with hle
      · exact hγ.2
      · push Not at hle
        have hnorm_eq : l2Norm μ (fun y ↦ γ * u y) = γ * l2Norm μ u := by
          have heq : (fun y ↦ γ * u y) = γ • u := rfl
          rw [heq, l2Norm_smul, abs_of_nonneg hγ.1]
        exact (le_div_iff₀ (hδ.trans hle)).mpr (hnorm_eq ▸ hg_l2)
    let θ : ℝ := γ / γ₀
    have hd_mem : d (f, f') ∈ (S_loc : Set (α → ℝ)) := by
      simp only [Finset.mem_coe, S_loc, Finset.mem_insert]
      exact Or.inr (Finset.mem_image_of_mem d (Finset.mem_product.mpr
        ⟨hfin.mem_toFinset.mpr hf, hfin.mem_toFinset.mpr hf'⟩))
    have hcomb : (1 - θ) • (0 : α → ℝ) + θ • d (f, f') = fun y ↦ γ * (f y - f' y) := by
      ext y; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_zero, zero_add,
        smul_eq_mul, d]
      calc θ * (γ₀ * (f y - f' y)) = (θ * γ₀) * (f y - f' y) := by ring
        _ = γ * (f y - f' y) := by rw [div_mul_cancel₀ γ hγ₀_pos.ne']
    rw [← hcomb]
    exact (convex_convexHull ℝ (S_loc : Set (α → ℝ))) (subset_convexHull ℝ _ h0_in)
      (subset_convexHull ℝ _ hd_mem) (sub_nonneg.mpr ((div_le_one hγ₀_pos).mpr hγ_le))
      (div_nonneg hγ.1 hγ₀_pos.le) (sub_add_cancel 1 θ)

private lemma absEmpiricalRademacherComplexity_finset_le_sqrt_log {α : Type*} {n : ℕ}
    (hn : 0 < n) (S : Finset (α → ℝ)) (h0 : (0 : α → ℝ) ∈ S) (x : Fin n → α) :
    absEmpiricalRademacherComplexity (S : Set (α → ℝ)) x ≤
      √(2 * Real.log (2 * (S.card : ℝ)) / (n : ℝ)) *
        S.sup' ⟨0, h0⟩ (fun g ↦ √((n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i)) ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hS_ne : S.Nonempty := ⟨0, h0⟩
  obtain ⟨A_x, hA_mem, hA_ex⟩ := exists_finset_image S (fun h i ↦ h (x i))
  have hA_ne : A_x.Nonempty := ⟨_, hA_mem 0 h0⟩
  have hA_card : A_x.card ≤ S.card := by
    classical
    exact (Finset.card_le_card fun a ha ↦ by
      obtain ⟨h, hh, rfl⟩ := hA_ex a ha; exact Finset.mem_image_of_mem _ hh).trans
      Finset.card_image_le
  obtain ⟨R_x, hRx_def⟩ : ∃ R_x : ℝ, R_x = S.sup' hS_ne (fun h ↦ √(∑ i : Fin n, (h (x i)) ^ 2)) :=
    ⟨_, rfl⟩
  have hRx_nn : 0 ≤ R_x := hRx_def ▸ (Finset.le_sup'_iff hS_ne).mpr ⟨0, h0, Real.sqrt_nonneg _⟩
  have hA_le_Rx : ∀ a ∈ A_x, √(∑ i : Fin n, (a i) ^ 2) ≤ R_x := by
    rintro a ha; obtain ⟨h, hh, rfl⟩ := hA_ex a ha
    rw [hRx_def]; exact (Finset.le_sup'_iff hS_ne).mpr ⟨h, hh, le_rfl⟩
  have hrad_A := expect_sup'_abs_sum_rademacher_le hA_ne hRx_nn hA_le_Rx
  have hemp_eq : absEmpiricalRademacherComplexity (S : Set (α → ℝ)) x =
      (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ,
        A_x.sup' hA_ne (fun a ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|) := by
    rw [absEmpiricalRademacherComplexity_def, expect_sign_eq_sum, expect_sign_eq_sum,
      Fintype.card_fin, mul_left_comm]
    refine congrArg (((2 : ℝ) ^ n)⁻¹ * ·) ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
    have himg : ((fun f : α → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) ''
          (S : Set (α → ℝ))) =
        ((fun a : Fin n → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|) ''
          (A_x : Set (Fin n → ℝ))) := by
      ext r; simp only [mem_image, Finset.mem_coe]
      exact ⟨fun ⟨h, hh, hr⟩ ↦ ⟨fun i ↦ h (x i), hA_mem h hh, hr⟩,
        fun ⟨a, ha, hr⟩ ↦ by obtain ⟨h, hh, rfl⟩ := hA_ex a ha; exact ⟨h, hh, hr⟩⟩
    rw [himg, ← Finset.sup'_eq_csSup_image _ hA_ne]
    have hsup_abs : A_x.sup' hA_ne (fun a ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|) =
        A_x.sup' hA_ne (fun a ↦ (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i|) :=
      Finset.sup'_congr hA_ne rfl fun a _ ↦ by rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    rw [hsup_abs, ← Finset.mul₀_sup' (inv_nonneg.mpr hn_pos.le) _ A_x hA_ne]
  have hRx_eq : (n : ℝ)⁻¹ * R_x =
      √(n : ℝ)⁻¹ * S.sup' hS_ne (fun h ↦ √((n : ℝ)⁻¹ * ∑ i : Fin n, (h (x i)) ^ 2)) := by
    have hsup_eq : S.sup' hS_ne (fun h ↦ √((n : ℝ)⁻¹ * ∑ i : Fin n, (h (x i)) ^ 2)) =
        √(n : ℝ)⁻¹ * R_x := by
      rw [hRx_def,
        Finset.mul₀_sup' (Real.sqrt_nonneg _) (fun h ↦ √(∑ i : Fin n, (h (x i)) ^ 2)) S hS_ne]
      exact Finset.sup'_congr hS_ne rfl fun h _ ↦ Real.sqrt_mul (inv_nonneg.mpr hn_pos.le) _
    rw [hsup_eq, ← mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr hn_pos.le),
      Real.sqrt_mul_self (inv_nonneg.mpr hn_pos.le)]
  have hlog_le : √(n : ℝ)⁻¹ * √(2 * Real.log (2 * (A_x.card : ℝ))) ≤
      √(2 * Real.log (2 * (S.card : ℝ)) / (n : ℝ)) := by
    rw [← Real.sqrt_mul (inv_nonneg.mpr hn_pos.le), div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      (inv_nonneg.mpr hn_pos.le))
    have hA_pos : (0 : ℝ) < 2 * A_x.card := by have := Finset.Nonempty.card_pos hA_ne; positivity
    exact Real.log_le_log hA_pos (by exact_mod_cast Nat.mul_le_mul_left 2 hA_card)
  calc absEmpiricalRademacherComplexity (S : Set (α → ℝ)) x
      ≤ (n : ℝ)⁻¹ * (R_x * √(2 * Real.log (2 * (A_x.card : ℝ)))) := by
        rw [hemp_eq]; exact mul_le_mul_of_nonneg_left hrad_A (inv_nonneg.mpr hn_pos.le)
    _ = ((n : ℝ)⁻¹ * R_x) * √(2 * Real.log (2 * (A_x.card : ℝ))) := by ring
    _ = (√(n : ℝ)⁻¹ * √(2 * Real.log (2 * (A_x.card : ℝ)))) *
          S.sup' hS_ne (fun h ↦ √((n : ℝ)⁻¹ * ∑ i : Fin n, (h (x i)) ^ 2)) := by
        rw [hRx_eq]; ring
    _ ≤ √(2 * Real.log (2 * (S.card : ℝ)) / (n : ℝ)) *
          S.sup' hS_ne (fun h ↦ √((n : ℝ)⁻¹ * ∑ i : Fin n, (h (x i)) ^ 2)) :=
        mul_le_mul_of_nonneg_right hlog_le
          ((Finset.le_sup'_iff hS_ne).mpr ⟨0, h0, Real.sqrt_nonneg _⟩)

private lemma convex_abs_le {α : Type*} (M : ℝ) : Convex ℝ { f : α → ℝ | ∀ y, |f y| ≤ M } :=
  fun f₁ hf₁ f₂ hf₂ a b ha hb hab y ↦ by
    calc |a * f₁ y + b * f₂ y| ≤ a * |f₁ y| + b * |f₂ y| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left (hf₁ y) ha)
          (mul_le_mul_of_nonneg_left (hf₂ y) hb)
      _ = M := by linear_combination M * hab

/-- **Finite-class $L^2$-ball Rademacher bound** for arbitrary positive envelope $B > 0$:
for a nonempty finite class $\mathcal{F}$ of measurable functions bounded by $B > 0$ and
sample size $n \ge 1$, setting $\delta := 12 B \sqrt{\log(|\mathcal{F}| + 2) / n}$ yields
$\mathfrak{R}_{[n], \mu}^{\mathrm{abs}}(\{ g \in \mathrm{symmStar}(\mathcal{F}) :
\|g\|_{L^2(\mu)} \le \delta \}) \le \delta^2 / B$. -/
theorem absPopulationRademacherComplexity_l2Ball_finset_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} (hfin : ℱ.Finite) (hne : ℱ.Nonempty)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B) :
    let δ : ℝ := 12 * B * √(Real.log ((ℱ.ncard : ℝ) + 2) / (n : ℝ))
    absPopulationRademacherComplexity (Fin n) μ
        { g ∈ symmStarHull ℱ | l2Norm μ g ≤ δ } ≤ δ ^ 2 / B := by
  intro δ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log ((ℱ.ncard : ℝ) + 2) :=
    Real.log_pos (by have : (0 : ℝ) ≤ ℱ.ncard := Nat.cast_nonneg _; linarith)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨S_loc, h0_in, hS_meas, hS_bdd, hS_l2, hS_card, hsub_conv⟩ :=
    exists_finset_symmStar_l2Ball_net μ hfin hmeas hB hbdd hδ
  have hS_ne : S_loc.Nonempty := ⟨0, h0_in⟩
  have hpop_le : absPopulationRademacherComplexity (Fin n) μ
        { g ∈ symmStarHull ℱ | l2Norm μ g ≤ δ } ≤
      absPopulationRademacherComplexity (Fin n) μ (S_loc : Set (α → ℝ)) := by
    have hsep_ball := hasCountablePointwiseDense_l2Ball_of_starShaped μ
      (fun _ hγ _ hg ↦ smul_mem_symmStarHull hγ hg)
      (hasCountablePointwiseDense_symmStarHull
        (HasCountablePointwiseDense.of_countable hfin.countable))
      (fun _ hg ↦ measurable_of_mem_symmStarHull hmeas hg)
      (fun _ hg x ↦ abs_le_of_mem_symmStarHull hbdd hg x) hδ
    have hint1 := integrable_absEmpiricalRademacherComplexity_of_pointwiseDense μ n hsep_ball
      (fun g hg ↦ measurable_of_mem_symmStarHull hmeas hg.1) (by positivity)
      (fun g hg x ↦ abs_le_of_mem_symmStarHull hbdd hg.1 x)
    have hint2 := integrable_absEmpiricalRademacherComplexity_of_bdd (κ := Fin n) μ
      S_loc.countable_toSet hS_meas (by positivity) hS_bdd
    have hconv_bdd : ∀ g ∈ convexHull ℝ (S_loc : Set (α → ℝ)), ∀ y, |g y| ≤ 2 * B :=
      fun g hg y ↦ convexHull_min (s := (S_loc : Set (α → ℝ)))
        (t := { f : α → ℝ | ∀ y, |f y| ≤ 2 * B }) (fun g hg y ↦ hS_bdd g hg y)
        (convex_abs_le (2 * B)) hg y
    rw [absPopulationRademacherComplexity_def, absPopulationRademacherComplexity_def]
    refine integral_mono hint1 hint2 fun x ↦ ?_
    calc absEmpiricalRademacherComplexity { g ∈ symmStarHull ℱ | l2Norm μ g ≤ δ } x
        ≤ absEmpiricalRademacherComplexity (convexHull ℝ (S_loc : Set (α → ℝ))) x :=
          absEmpiricalRademacherComplexity_mono hsub_conv ⟨2 * B, fun g hg i ↦ hconv_bdd g hg (x i)⟩
      _ = absEmpiricalRademacherComplexity (S_loc : Set (α → ℝ)) x :=
          absEmpiricalRademacherComplexity_convexHull ⟨2 * B, fun g hg i ↦ hS_bdd g hg (x i)⟩
  let R : ℝ := 6 * Real.log ((ℱ.ncard : ℝ) + 2) / (n : ℝ)
  have hS_emp : ∀ x : Fin n → α, absEmpiricalRademacherComplexity (S_loc : Set (α → ℝ)) x ≤
      √R * S_loc.sup' hS_ne (fun g ↦ √((n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i)) ^ 2)) := by
    intro x
    refine (absEmpiricalRademacherComplexity_finset_le_sqrt_log hn S_loc h0_in x).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_)
        ((Finset.le_sup'_iff hS_ne).mpr ⟨0, h0_in, Real.sqrt_nonneg _⟩))
    have hm1 : 1 ≤ ℱ.ncard :=
      Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hne.some_mem hfin)
    have hnat : 2 * S_loc.card ≤ (ℱ.ncard + 2) ^ 3 := by nlinarith
    have hcard_le : (2 * (S_loc.card : ℝ)) ≤ ((ℱ.ncard : ℝ) + 2) ^ 3 := by exact_mod_cast hnat
    have hS_pos : (0 : ℝ) < 2 * S_loc.card := by have := Finset.Nonempty.card_pos hS_ne; positivity
    have hlog1 : Real.log (2 * (S_loc.card : ℝ)) ≤ 3 * Real.log ((ℱ.ncard : ℝ) + 2) :=
      (Real.log_le_log hS_pos hcard_le).trans_eq (Real.log_pow _ 3)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hn_pos.le)
  have hS_bound := absPopulationRademacherComplexity_finset_le_of_empRad_le_sqrt_empL2 μ hn S_loc
    hS_ne hS_meas (by positivity) hS_bdd hδ.le hS_l2 (by positivity) hS_emp
  have hR_eq : R = (1 / 24 : ℝ) * (δ ^ 2 / B ^ 2) := by
    have hsq_δ : δ ^ 2 = 144 * B ^ 2 * (Real.log ((ℱ.ncard : ℝ) + 2) / (n : ℝ)) := by
      dsimp only [δ]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hsq_δ]; dsimp only [R]; field_simp [hB.ne', hn_pos.ne']; ring
  have hsqrtR_le : √R ≤ (1 / 4 : ℝ) * (δ / B) := by
    have h16 : (1 / 24 : ℝ) ≤ (1 / 16 : ℝ) := by norm_num
    have hR_le : R ≤ ((1 / 4 : ℝ) * (δ / B)) ^ 2 := by
      rw [hR_eq]; exact (mul_le_mul_of_nonneg_right h16 (by positivity)).trans_eq (by ring)
    exact (Real.sqrt_le_sqrt hR_le).trans_eq (Real.sqrt_sq (by positivity))
  have hterm1 : 8 * (2 * B) * R = (2 / 3 : ℝ) * (δ ^ 2 / B) := by
    rw [hR_eq]; field_simp [hB.ne']; ring
  have hterm2 : √R * δ ≤ (1 / 4 : ℝ) * (δ ^ 2 / B) :=
    (mul_le_mul_of_nonneg_right hsqrtR_le hδ.le).trans_eq (by ring)
  refine hpop_le.trans (hS_bound.trans ?_)
  linarith [show (0 : ℝ) < δ ^ 2 / B by positivity]

/-- **Finite-class critical radius bound**: for a nonempty finite class $\mathcal{F}$ of
measurable functions uniformly bounded by $B \ge 1$ and sample size $n \ge 1$,
$\delta = 12 B \sqrt{\log(|\mathcal{F}| + 2) / n}$ is a critical radius of
$(\mu, n, \mathcal{F})$. -/
theorem exists_isCriticalRadius_finset {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} (hfin : ℱ.Finite) (hne : ℱ.Nonempty)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 1 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B) :
    IsCriticalRadius μ n ℱ
      (12 * B * √(Real.log ((ℱ.ncard : ℝ) + 2) / (n : ℝ))) := by
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  have hlog_pos : 0 < Real.log ((ℱ.ncard : ℝ) + 2) :=
    Real.log_pos (by have : (0 : ℝ) ≤ ℱ.ncard := Nat.cast_nonneg _; linarith)
  exact ⟨by positivity, (absPopulationRademacherComplexity_l2Ball_finset_le
    μ hn hfin hne hmeas hB_pos hbdd).trans (div_le_self (sq_nonneg _) hB)⟩

/-- **Finite-class critical radius bound** for arbitrary positive envelope $B > 0$ using
$\max(1, B)$. -/
theorem exists_isCriticalRadius_finset_of_pos {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} (hfin : ℱ.Finite) (hne : ℱ.Nonempty)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B) :
    IsCriticalRadius μ n ℱ
      (12 * max 1 B * √(Real.log ((ℱ.ncard : ℝ) + 2) / (n : ℝ))) :=
  ⟨mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le hB (le_max_right 1 B)))
    (Real.sqrt_pos.mpr (div_pos
      (Real.log_pos (by have : (0 : ℝ) ≤ ℱ.ncard := Nat.cast_nonneg _; linarith))
      (Nat.cast_pos.mpr hn))),
    (exists_isCriticalRadius_finset μ hn hfin hne hmeas (le_max_left 1 B)
      (fun f hf x ↦ (hbdd f hf x).trans (le_max_right 1 B))).2⟩

/-- The convex hull of a finite set of functions admits a countable pointwise-dense subclass. -/
theorem hasCountablePointwiseDense_convexHull_finset {α : Type*} (s : Finset (α → ℝ)) :
    HasCountablePointwiseDense (convexHull ℝ (s : Set (α → ℝ))) := by
  classical
  let W_rat : Set (↥s → ℚ) := { q | (∀ f, 0 ≤ q f) ∧ 0 < ∑ f, q f }
  let comb : (↥s → ℚ) → (α → ℝ) := fun q ↦ ∑ f : ↥s, ((q f / ∑ f', q f' : ℚ) : ℝ) • f.val
  refine ⟨comb '' W_rat, ?_, (Set.to_countable W_rat).image comb, ?_⟩
  · rintro _ ⟨q, ⟨hq0, hqsum⟩, rfl⟩
    let w : (α → ℝ) → ℝ := fun y ↦ if hy : y ∈ s then ((q ⟨y, hy⟩ / ∑ f', q f' : ℚ) : ℝ) else 0
    have hw_eq : comb q = ∑ y ∈ s, w y • y := by
      dsimp only [comb]; rw [← Finset.sum_coe_sort s (fun y ↦ w y • y)]
      exact Finset.sum_congr rfl fun f _ ↦ by simp [w, f.property]
    rw [hw_eq]
    refine Finset.mem_convexHull'.mpr ⟨w, fun y hy ↦ ?_, ?_, rfl⟩
    · simp only [w]; split_ifs; exact Rat.cast_nonneg.mpr (div_nonneg (hq0 ⟨y, hy⟩) hqsum.le)
    · rw [← Finset.sum_coe_sort s w]
      have hsum_w : ∑ f : ↥s, w f.val = ∑ f : ↥s, ((q f / ∑ f', q f' : ℚ) : ℝ) :=
        Finset.sum_congr rfl fun f _ ↦ by simp [w, f.property]
      rw [hsum_w]
      have hrat : (∑ f : ↥s, q f / ∑ f', q f') = 1 := by rw [← Finset.sum_div, div_self hqsum.ne']
      exact_mod_cast hrat
  · intro g hg
    obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hg
    have hex_q : ∀ f : ↥s, ∃ q : ℕ → ℚ, Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝 (w f.val)) := by
      intro f
      have hmem : w f.val ∈ closure (Set.range (Rat.cast : ℚ → ℝ)) := by
        rw [Rat.denseRange_cast.closure_eq]; exact Set.mem_univ _
      obtain ⟨r, hr_mem, hr_lim⟩ := mem_closure_iff_seq_limit.mp hmem
      choose q hq using fun k ↦ hr_mem k
      exact ⟨q, hr_lim.congr fun k ↦ (hq k).symm⟩
    choose q_raw hq_raw using hex_q
    let q : ℕ → ↥s → ℚ := fun k f ↦ max 0 (q_raw f k)
    have hq_lim : ∀ f : ↥s, Tendsto (fun k ↦ (q k f : ℝ)) atTop (𝓝 (w f.val)) := fun f ↦ by
      have heq : max (0 : ℝ) (w f.val) = w f.val := max_eq_right (hw0 f.val f.property)
      have hcont : Continuous (fun t : ℝ ↦ max 0 t) := continuous_const.max continuous_id
      exact (heq ▸ hcont.continuousAt.tendsto.comp (hq_raw f)).congr fun k ↦ by
        simp [q, Rat.cast_max]
    let S : ℕ → ℚ := fun k ↦ ∑ f : ↥s, q k f
    have hS_lim : Tendsto (fun k ↦ (S k : ℝ)) atTop (𝓝 1) := by
      rw [← (Finset.sum_coe_sort s w).trans hw1]
      have hsum_cast : (fun k ↦ (S k : ℝ)) = fun k ↦ ∑ f : ↥s, (q k f : ℝ) := by ext k; simp [S]
      rw [hsum_cast]
      exact tendsto_finsetSum Finset.univ fun f _ ↦ hq_lim f
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hS_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    refine ⟨fun k ↦ comb (q (k + N)), fun k ↦ mem_image_of_mem comb ?_, fun x ↦ ?_⟩
    · refine ⟨fun f ↦ le_max_left 0 _, ?_⟩
      exact Rat.cast_pos.mp
        ((by norm_num : (0 : ℝ) < 1 / 2).trans (hN (k + N) (Nat.le_add_left N k)))
    · have heval : ∀ k, (comb (q (k + N))) x =
          ∑ f : ↥s, ((q (k + N) f : ℝ) / (S (k + N) : ℝ)) * f.val x := fun k ↦ by
        simp only [comb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, S, Rat.cast_div]
      have hg_eval : (∑ y ∈ s, w y • y) x = ∑ f : ↥s, (w f.val / 1) * f.val x := by
        rw [← Finset.sum_coe_sort s (fun y ↦ w y • y)]; simp [div_one]
      simp_rw [heval]; rw [hg_eval]
      exact tendsto_finsetSum Finset.univ fun f _ ↦
        (((hq_lim f).comp (tendsto_add_atTop_nat N)).div
          (hS_lim.comp (tendsto_add_atTop_nat N)) one_ne_zero).mul tendsto_const_nhds

private lemma absPopulationRademacherComplexity_le_of_empRad_le_sqrt_empL2 {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {𝒢 : Set (α → ℝ)} (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    {M : ℝ} (hM : 0 < M) (hbdd : ∀ g ∈ 𝒢, ∀ x, |g x| ≤ M)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl2 : ∀ g ∈ 𝒢, l2Norm μ g ≤ δ)
    {R : ℝ} (hR : 0 ≤ R)
    (hemp : ∀ (T : Finset (α → ℝ)) (hT : T.Nonempty), (T : Set (α → ℝ)) ⊆ 𝒢 →
      ∀ x : Fin n → α, absEmpiricalRademacherComplexity (T : Set (α → ℝ)) x ≤
        √R * T.sup' hT (fun g ↦ √((n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i)) ^ 2))) :
    absPopulationRademacherComplexity (Fin n) μ 𝒢 ≤ 8 * M * R + √R * δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases 𝒢.eq_empty_or_nonempty with rfl | h𝒢
  · rw [absPopulationRademacherComplexity_empty]; positivity
  obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep
  have h𝒟_ne : 𝒟.Nonempty := by
    obtain ⟨g, hg⟩ := h𝒢; obtain ⟨u, hu, _⟩ := hlim g hg; exact ⟨u 0, hu 0⟩
  have hΦ_eq : absPopulationRademacherComplexity (Fin n) μ 𝒢 =
      absPopulationRademacherComplexity (Fin n) μ 𝒟 := by
    have hint1 := integrable_absEmpiricalRademacherComplexity_of_pointwiseDense μ n
      ⟨𝒟, hsub, hcnt, hlim⟩ hmeas hM.le hbdd
    have hint2 := integrable_absEmpiricalRademacherComplexity_of_bdd (κ := Fin n) μ hcnt
      (fun g hg ↦ hmeas g (hsub hg)) hM.le (fun g hg ↦ hbdd g (hsub hg))
    rw [absPopulationRademacherComplexity_def, absPopulationRademacherComplexity_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦
      absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x)
  obtain ⟨e, he⟩ := hcnt.exists_eq_range h𝒟_ne
  choose T hT_mem hT_back using fun m : ℕ ↦ exists_finset_image (Finset.range (m + 1)) e
  have hT_ne : ∀ m, (T m).Nonempty :=
    fun m ↦ ⟨e 0, hT_mem m 0 (Finset.mem_range.mpr (Nat.zero_lt_succ m))⟩
  have hT_sub : ∀ m, (T m : Set (α → ℝ)) ⊆ 𝒢 := fun m g hg ↦ by
    obtain ⟨k, _, rfl⟩ := hT_back m g hg
    exact hsub (he ▸ mem_range_self k)
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let Φ_m : ℕ → ℝ := fun m ↦ absPopulationRademacherComplexity (Fin n) μ (T m : Set (α → ℝ))
  have htend : Tendsto Φ_m atTop (𝓝 (absPopulationRademacherComplexity (Fin n) μ 𝒟)) := by
    have hpt : ∀ x : Fin n → α,
        Tendsto (fun m ↦ absEmpiricalRademacherComplexity (T m : Set (α → ℝ)) x) atTop
          (𝓝 (absEmpiricalRademacherComplexity 𝒟 x)) := fun x ↦ by
      have heq_m : ∀ m, absEmpiricalRademacherComplexity (T m : Set (α → ℝ)) x =
          ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → ℤˣ, sSup ((fun f : α → ℝ ↦
            |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) '' (T m : Set (α → ℝ))) :=
        fun m ↦ by rw [absEmpiricalRademacherComplexity_def, expect_sign_eq_sum, Fintype.card_fin]
      have heq_𝒟 : absEmpiricalRademacherComplexity 𝒟 x =
          ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → ℤˣ, sSup ((fun f : α → ℝ ↦
            |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) '' 𝒟) := by
        rw [absEmpiricalRademacherComplexity_def, expect_sign_eq_sum, Fintype.card_fin]
      simp_rw [heq_m, heq_𝒟]
      refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun ε _ ↦ ?_)
      let φ : ℕ → ℝ := fun k ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * e k (x i)|
      have hφ_bdd : BddAbove (Set.range φ) := by
        refine ⟨M, ?_⟩; rintro _ ⟨k, rfl⟩
        dsimp only [φ]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
        have hsum : |∑ i : Fin n, ((ε i : ℤ) : ℝ) * e k (x i)| ≤ (n : ℝ) * M := by
          calc |∑ i : Fin n, ((ε i : ℤ) : ℝ) * e k (x i)|
              ≤ ∑ i : Fin n, |((ε i : ℤ) : ℝ) * e k (x i)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ : Fin n, M := Finset.sum_le_sum fun i _ ↦ by
                have hi := hbdd (e k) (hsub (he ▸ mem_range_self k)) (x i)
                rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hi]
            _ = (n : ℝ) * M := by simp
        exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq
          (inv_mul_cancel_left₀ hn_pos.ne' M)
      have hsup_m : ∀ m, sSup ((fun f : α → ℝ ↦ |(n : ℝ)⁻¹ *
            ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) '' (T m : Set (α → ℝ))) =
          (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one φ := fun m ↦ by
        have himg : ((fun f : α → ℝ ↦ |(n : ℝ)⁻¹ *
              ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) '' (T m : Set (α → ℝ))) =
            φ '' (Finset.range (m + 1) : Set ℕ) := by
          ext r; simp only [mem_image, Finset.mem_coe]
          exact ⟨fun ⟨g, hg, hr⟩ ↦ by
              obtain ⟨k, hk, rfl⟩ := hT_back m g hg; exact ⟨k, hk, hr⟩,
            fun ⟨k, hk, hr⟩ ↦ ⟨e k, hT_mem m k hk, hr⟩⟩
        rw [himg, ← Finset.sup'_eq_csSup_image
          (Finset.range (m + 1)) Finset.nonempty_range_add_one φ]
      have hsup_𝒟 : sSup ((fun f : α → ℝ ↦ |(n : ℝ)⁻¹ *
            ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) '' 𝒟) = sSup (Set.range φ) := by
        congr 1; rw [he]; ext r; simp [φ]
      simp_rw [hsup_m, hsup_𝒟]
      refine tendsto_atTop_isLUB (fun a b hab ↦ Finset.sup'_mono _
        (Finset.range_mono (by omega)) _) ⟨?_, ?_⟩
      · rintro _ ⟨m, rfl⟩; exact Finset.sup'_le _ _ fun k _ ↦ le_ciSup hφ_bdd k
      · intro b hb
        exact ciSup_le fun k ↦ ((Finset.le_sup'_iff Finset.nonempty_range_add_one).mpr
          ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), le_rfl⟩).trans (hb ⟨k, rfl⟩)
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun m ↦ (measurable_absEmpiricalRademacherComplexity (T m).countable_toSet
        (fun g hg ↦ hmeas g (hT_sub m hg))).aestronglyMeasurable)
      (integrable_const M)
      (fun m ↦ ae_of_all Pn fun x ↦ by
        rw [Real.norm_of_nonneg (absEmpiricalRademacherComplexity_nonneg _ x)]
        exact absEmpiricalRademacherComplexity_le_of_bdd hM.le
          (fun g hg i ↦ hbdd g (hT_sub m hg) (x i)))
      (ae_of_all Pn hpt)
  have hle_const : ∀ m : ℕ, Φ_m m ≤ 8 * M * R + √R * δ := fun m ↦
    absPopulationRademacherComplexity_finset_le_of_empRad_le_sqrt_empL2 μ hn (T m) (hT_ne m)
      (fun g hg ↦ hmeas g (hT_sub m hg)) hM (fun g hg ↦ hbdd g (hT_sub m hg)) hδ
      (fun g hg ↦ hl2 g (hT_sub m hg)) hR (hemp (T m) (hT_ne m) (hT_sub m))
  rw [hΦ_eq]
  exact le_of_tendsto htend (Eventually.of_forall hle_const)

private lemma expect_units_sq_sum : ∀ {n : ℕ} (a : Fin n → ℝ),
    (𝔼 ε : Fin n → ℤˣ, (∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i) ^ 2) = ∑ i : Fin n, (a i) ^ 2
  | 0, _ => by simp
  | n + 1, a => by
    let e : ℤˣ × (Fin n → ℤˣ) ≃ (Fin (n + 1) → ℤˣ) := Fin.consEquiv (fun _ ↦ ℤˣ)
    have hsplit : ∀ F : (Fin (n + 1) → ℤˣ) → ℝ,
        (𝔼 ε : Fin (n + 1) → ℤˣ, F ε) =
          (2 : ℝ)⁻¹ * ((𝔼 δ : Fin n → ℤˣ, F (Fin.cons (α := fun _ ↦ ℤˣ) 1 δ)) +
            𝔼 δ : Fin n → ℤˣ, F (Fin.cons (α := fun _ ↦ ℤˣ) (-1) δ)) := by
      intro F
      rw [← Fintype.expect_equiv e _ _ (fun _ ↦ rfl), ← Finset.univ_product_univ,
        Finset.expect_product,
        Finset.expect_eq_sum_div_card (s := (Finset.univ : Finset ℤˣ)),
        show (Finset.univ : Finset ℤˣ) = {1, -1} from by
          ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact Int.units_eq_one_or u,
        Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1),
        show ({1, -1} : Finset ℤˣ).card = 2 by decide]
      simp [e, div_eq_inv_mul]
    rw [hsplit]
    have hterm : ∀ (s : ℤˣ) (δ : Fin n → ℤˣ),
        (∑ i : Fin (n + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) s δ i : ℤ) : ℝ) * a i) ^ 2 =
          (a 0) ^ 2 + 2 * ((s : ℤ) : ℝ) * a 0 * (∑ i : Fin n, ((δ i : ℤ) : ℝ) * a i.succ) +
          (∑ i : Fin n, ((δ i : ℤ) : ℝ) * a i.succ) ^ 2 := by
      intro s δ
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      have hs2 : ((s : ℤ) : ℝ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
      calc (((s : ℤ) : ℝ) * a 0 + ∑ i : Fin n, ((δ i : ℤ) : ℝ) * a i.succ) ^ 2
          = ((s : ℤ) : ℝ) ^ 2 * (a 0) ^ 2 +
              2 * ((s : ℤ) : ℝ) * a 0 * (∑ i : Fin n, ((δ i : ℤ) : ℝ) * a i.succ) +
              (∑ i : Fin n, ((δ i : ℤ) : ℝ) * a i.succ) ^ 2 := by ring
        _ = (a 0) ^ 2 + 2 * ((s : ℤ) : ℝ) * a 0 * (∑ i : Fin n, ((δ i : ℤ) : ℝ) * a i.succ) +
              (∑ i : Fin n, ((δ i : ℤ) : ℝ) * a i.succ) ^ 2 := by rw [hs2, one_mul]
    simp_rw [hterm, expect_sign_eq_sum, Finset.sum_add_distrib, mul_add]
    have hih : ((2 : ℝ) ^ n)⁻¹ *
        ∑ δ : Fin n → ℤˣ, (∑ i : Fin n, ((δ i : ℤ) : ℝ) * a i.succ) ^ 2 =
        ∑ i : Fin n, (a i.succ) ^ 2 := by
      rw [← expect_sign_eq_sum]; exact expect_units_sq_sum (fun i ↦ a i.succ)
    have hconst : ((2 : ℝ) ^ n)⁻¹ * ∑ _δ : Fin n → ℤˣ, (a 0) ^ 2 = (a 0) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, card_signFintype n, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]
    have hcancel : (∑ x : Fin n → ℤˣ, -2 * a 0 * ∑ i : Fin n, ((x i : ℤ) : ℝ) * a i.succ) =
        -(∑ x : Fin n → ℤˣ, 2 * a 0 * ∑ i : Fin n, ((x i : ℤ) : ℝ) * a i.succ) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hih, hconst, Fin.sum_univ_succ]
    simp only [Units.val_one, Int.cast_one, mul_one, Units.val_neg, Int.cast_neg, mul_neg]
    rw [hcancel]; ring

private lemma absEmpiricalRademacherComplexity_subspace_le_sqrt_dim {α : Type*} {n : ℕ}
    (hn : 0 < n) (s : Finset (α → ℝ)) (T : Finset (α → ℝ)) (hT : T.Nonempty)
    (hT_span : (T : Set (α → ℝ)) ⊆ Submodule.span ℝ (s : Set (α → ℝ))) (x : Fin n → α) :
    absEmpiricalRademacherComplexity (T : Set (α → ℝ)) x ≤
      √((s.card : ℝ) / (n : ℝ)) *
        T.sup' hT (fun g ↦ √((n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i)) ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ⟨g₀, hg₀⟩ := hT
  let ev : (α → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun f ↦ WithLp.toLp 2 (fun i ↦ f (x i))
      map_add' := fun f g ↦ by ext i; simp
      map_smul' := fun c f ↦ by ext i; simp }
  obtain ⟨W, hW_eq⟩ : ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      W = Submodule.span ℝ (ev '' (s : Set (α → ℝ))) := ⟨_, rfl⟩
  have hdim_W : Module.finrank ℝ W ≤ s.card := by
    rw [hW_eq]
    exact ((finrank_span_le_ncard (ev '' (s : Set (α → ℝ))) (s.finite_toSet.image ev)).trans
      (Set.ncard_image_le (s.finite_toSet))).trans_eq (Set.ncard_coe_finset s)
  have hev_mem : ∀ g ∈ T, ev g ∈ W := fun g hg ↦ by
    rw [hW_eq]
    have hmap : ev g ∈ Submodule.map ev (Submodule.span ℝ (s : Set (α → ℝ))) :=
      Submodule.mem_map_of_mem (hT_span hg)
    rwa [Submodule.map_span] at hmap
  let d : ℕ := Module.finrank ℝ W
  obtain ⟨b, hb_eq⟩ : ∃ b : OrthonormalBasis (Fin d) ℝ W, b = stdOrthonormalBasis ℝ W := ⟨_, rfl⟩
  have hb_norm : ∀ j : Fin d, ∑ i : Fin n, (WithLp.ofLp (b j).val i) ^ 2 = 1 := fun j ↦ by
    have h1 : ‖(b j).val‖ ^ 2 = 1 := by rw [Submodule.norm_coe, b.orthonormal.1 j]; norm_num
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  obtain ⟨S_emp, hS_emp_def⟩ : ∃ S_emp : ℝ,
      S_emp = T.sup' hT (fun g ↦ √((n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i)) ^ 2)) := ⟨_, rfl⟩
  have hS_emp_nn : 0 ≤ S_emp :=
    hS_emp_def ▸ (Finset.le_sup'_iff hT).mpr ⟨g₀, hg₀, Real.sqrt_nonneg _⟩
  have hpt_bound : ∀ (ε : Fin n → ℤˣ) (g : α → ℝ), g ∈ T →
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (x i)| ≤
        √(n : ℝ)⁻¹ * S_emp * √(∑ j : Fin d,
          (∑ i : Fin n, ((ε i : ℤ) : ℝ) * WithLp.ofLp (b j).val i) ^ 2) := by
    intro ε g hg
    let w : W := ⟨ev g, hev_mem g hg⟩
    let e_full : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ ((ε i : ℤ) : ℝ))
    have hsum_inner : ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (x i) = inner ℝ e_full w.val := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [e_full, w, ev, mul_comm]
    have hw_decomp : w.val = ∑ j : Fin d, b.repr w j • (b j).val :=
      (congrArg Subtype.val (b.sum_repr w)).symm.trans (by simp)
    have hinner_decomp : inner ℝ e_full w.val =
        ∑ j : Fin d, b.repr w j * (∑ i : Fin n, ((ε i : ℤ) : ℝ) * WithLp.ofLp (b j).val i) := by
      rw [hw_decomp, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, PiLp.inner_apply]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [e_full, mul_comm]
    have hparseval : ∑ j : Fin d, (b.repr w j) ^ 2 = ∑ i : Fin n, (g (x i)) ^ 2 := by
      have h1 : ‖b.repr w‖ ^ 2 = ‖w‖ ^ 2 := by rw [b.repr.norm_map w]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        show ‖w‖ = ‖ev g‖ from rfl, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
      simpa [ev, Real.norm_eq_abs, sq_abs] using h1
    have hcs_fin : |inner ℝ e_full w.val| ≤
        √(∑ i : Fin n, (g (x i)) ^ 2) *
          √(∑ j : Fin d, (∑ i : Fin n, ((ε i : ℤ) : ℝ) * WithLp.ofLp (b j).val i) ^ 2) := by
      rw [hinner_decomp, ← hparseval]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa only [abs_mul, sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun j : Fin d ↦ |b.repr w j|)
        (fun j : Fin d ↦ |∑ i : Fin n, ((ε i : ℤ) : ℝ) * WithLp.ofLp (b j).val i|)
    have hnorm_g_le : (n : ℝ)⁻¹ * √(∑ i : Fin n, (g (x i)) ^ 2) ≤ √(n : ℝ)⁻¹ * S_emp := by
      have h1 : √((n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i)) ^ 2) ≤ S_emp :=
        hS_emp_def ▸ (Finset.le_sup'_iff hT).mpr ⟨g, hg, le_rfl⟩
      rw [Real.sqrt_mul (inv_nonneg.mpr hn_pos.le)] at h1
      calc (n : ℝ)⁻¹ * √(∑ i : Fin n, (g (x i)) ^ 2)
          = √(n : ℝ)⁻¹ * (√(n : ℝ)⁻¹ * √(∑ i : Fin n, (g (x i)) ^ 2)) := by
            rw [← mul_assoc, Real.mul_self_sqrt (inv_nonneg.mpr hn_pos.le)]
        _ ≤ √(n : ℝ)⁻¹ * S_emp := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos), hsum_inner]
    calc (n : ℝ)⁻¹ * |inner ℝ e_full w.val|
        ≤ ((n : ℝ)⁻¹ * √(∑ i : Fin n, (g (x i)) ^ 2)) *
            √(∑ j : Fin d, (∑ i : Fin n, ((ε i : ℤ) : ℝ) * WithLp.ofLp (b j).val i) ^ 2) :=
          (mul_le_mul_of_nonneg_left hcs_fin (inv_nonneg.mpr hn_pos.le)).trans_eq (by ring)
      _ ≤ (√(n : ℝ)⁻¹ * S_emp) *
            √(∑ j : Fin d, (∑ i : Fin n, ((ε i : ℤ) : ℝ) * WithLp.ofLp (b j).val i) ^ 2) :=
          mul_le_mul_of_nonneg_right hnorm_g_le (Real.sqrt_nonneg _)
  have hexp_le : absEmpiricalRademacherComplexity (T : Set (α → ℝ)) x ≤
      √(n : ℝ)⁻¹ * S_emp *
        𝔼 ε : Fin n → ℤˣ, √(∑ j : Fin d,
          (∑ i : Fin n, ((ε i : ℤ) : ℝ) * WithLp.ofLp (b j).val i) ^ 2) := by
    rw [absEmpiricalRademacherComplexity_def, expect_sign_eq_sum, expect_sign_eq_sum,
      Fintype.card_fin, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ε _ ↦ ?_
    rw [← Finset.sup'_eq_csSup_image _ hT]
    exact (Finset.sup'_le_iff hT _).mpr fun g hg ↦ hpt_bound ε g hg
  let Q : (Fin n → ℤˣ) → ℝ := fun ε ↦
    ∑ j : Fin d, (∑ i : Fin n, ((ε i : ℤ) : ℝ) * WithLp.ofLp (b j).val i) ^ 2
  have hQ_nn : ∀ ε, 0 ≤ Q ε := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hjensen : 𝔼 ε : Fin n → ℤˣ, √(Q ε) ≤ √(𝔼 ε : Fin n → ℤˣ, Q ε) := by
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hcs_rad : ∑ ε : Fin n → ℤˣ, √(Q ε) ≤ √((2 : ℝ) ^ n) * √(∑ ε : Fin n → ℤˣ, Q ε) := by
      have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n → ℤˣ))
        (fun _ ↦ (1 : ℝ)) (fun ε ↦ √(Q ε))
      have h1_lhs : (∑ ε : Fin n → ℤˣ, (1 : ℝ) * √(Q ε)) = ∑ ε : Fin n → ℤˣ, √(Q ε) := by
        simp only [one_mul]
      have h1_rhs1 : (∑ _ε : Fin n → ℤˣ, (1 : ℝ) ^ 2) = (2 : ℝ) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, card_signFintype n, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat, one_pow, mul_one]
      have h1_rhs2 : (∑ ε : Fin n → ℤˣ, (√(Q ε)) ^ 2) = ∑ ε : Fin n → ℤˣ, Q ε :=
        Finset.sum_congr rfl fun ε _ ↦ Real.sq_sqrt (hQ_nn ε)
      rwa [h1_lhs, h1_rhs1, h1_rhs2] at h1
    rw [expect_sign_eq_sum, expect_sign_eq_sum, Real.sqrt_mul (inv_nonneg.mpr h2n_pos.le)]
    have hsq : √((2 : ℝ) ^ n) * √((2 : ℝ) ^ n) = (2 : ℝ) ^ n := Real.mul_self_sqrt h2n_pos.le
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → ℤˣ, √(Q ε)
        ≤ ((2 : ℝ) ^ n)⁻¹ * (√((2 : ℝ) ^ n) * √(∑ ε : Fin n → ℤˣ, Q ε)) :=
          mul_le_mul_of_nonneg_left hcs_rad (inv_nonneg.mpr h2n_pos.le)
      _ = (((2 : ℝ) ^ n)⁻¹ * √((2 : ℝ) ^ n)) * √(∑ ε : Fin n → ℤˣ, Q ε) := by ring
      _ = √((2 : ℝ) ^ n)⁻¹ * √(∑ ε : Fin n → ℤˣ, Q ε) := by
          congr 1
          calc ((2 : ℝ) ^ n)⁻¹ * √((2 : ℝ) ^ n)
              = (√((2 : ℝ) ^ n) * √((2 : ℝ) ^ n))⁻¹ * √((2 : ℝ) ^ n) := by rw [hsq]
            _ = (√((2 : ℝ) ^ n))⁻¹ := by
                rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr h2n_pos), mul_one]
            _ = √((2 : ℝ) ^ n)⁻¹ := (Real.sqrt_inv _).symm
  have hEQ_le : 𝔼 ε : Fin n → ℤˣ, Q ε ≤ (s.card : ℝ) := by
    have hexch : 𝔼 ε : Fin n → ℤˣ, Q ε =
        ∑ j : Fin d, 𝔼 ε : Fin n → ℤˣ,
          (∑ i : Fin n, ((ε i : ℤ) : ℝ) * WithLp.ofLp (b j).val i) ^ 2 := by
      simp only [Q, expect_sign_eq_sum, Finset.mul_sum]; exact Finset.sum_comm
    rw [hexch]
    have hterm_j : ∀ j : Fin d,
        𝔼 ε : Fin n → ℤˣ, (∑ i : Fin n, ((ε i : ℤ) : ℝ) * WithLp.ofLp (b j).val i) ^ 2 = 1 :=
      fun j ↦ (expect_units_sq_sum (fun i ↦ WithLp.ofLp (b j).val i)).trans (hb_norm j)
    simp_rw [hterm_j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hdim_W
  rw [← hS_emp_def]
  calc absEmpiricalRademacherComplexity (T : Set (α → ℝ)) x
      ≤ √(n : ℝ)⁻¹ * S_emp * 𝔼 ε : Fin n → ℤˣ, √(Q ε) := hexp_le
    _ ≤ √(n : ℝ)⁻¹ * S_emp * √(s.card : ℝ) :=
        mul_le_mul_of_nonneg_left (hjensen.trans (Real.sqrt_le_sqrt hEQ_le))
          (mul_nonneg (Real.sqrt_nonneg _) hS_emp_nn)
    _ = (√(s.card : ℝ) * √(n : ℝ)⁻¹) * S_emp := by ring
    _ = √((s.card : ℝ) / (n : ℝ)) * S_emp := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _), div_eq_mul_inv]

/-- **Convex-hull $L^2$-ball Rademacher bound** for arbitrary positive envelope $B > 0$:
for a finite set $s$ of measurable functions bounded by $B > 0$ and sample size
$n \ge 1$, setting $\delta := 12 B \sqrt{(|s| + 1) / n}$ yields
$\mathfrak{R}_{[n], \mu}^{\mathrm{abs}}(\{ g \in \mathrm{symmStar}(\mathrm{conv}(s)) :
\|g\|_{L^2(\mu)} \le \delta \}) \le \delta^2 / B$. -/
theorem absPopulationRademacherComplexity_l2Ball_convexHull_finset_le {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (s : Finset (α → ℝ)) (hmeas : ∀ f ∈ s, Measurable f)
    {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ s, ∀ x, |f x| ≤ B) :
    let δ : ℝ := 12 * B * √(((s.card : ℝ) + 1) / (n : ℝ))
    absPopulationRademacherComplexity (Fin n) μ
        { g ∈ symmStarHull (convexHull ℝ (s : Set (α → ℝ))) | l2Norm μ g ≤ δ } ≤ δ ^ 2 / B := by
  intro δ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let ℱ : Set (α → ℝ) := convexHull ℝ (s : Set (α → ℝ))
  have hℱ_meas : ∀ f ∈ ℱ, Measurable f := by
    intro f hf; obtain ⟨w, _, _, rfl⟩ := Finset.mem_convexHull'.mp hf
    have heq : (∑ y ∈ s, w y • y) = fun x ↦ ∑ y ∈ s, w y * y x := by ext x; simp
    rw [heq]; exact Finset.measurable_sum s fun y hy ↦ (hmeas y hy).const_mul (w y)
  have hℱ_bdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B :=
    fun f hf x ↦ convexHull_min (s := (s : Set (α → ℝ))) (t := { f : α → ℝ | ∀ y, |f y| ≤ B })
      (fun f hf y ↦ hbdd f hf y) (convex_abs_le B) hf x
  let 𝒢 : Set (α → ℝ) := { g ∈ symmStarHull ℱ | l2Norm μ g ≤ δ }
  have h𝒢_sep : HasCountablePointwiseDense 𝒢 :=
    hasCountablePointwiseDense_l2Ball_of_starShaped μ
      (fun _ hγ _ hg ↦ smul_mem_symmStarHull hγ hg)
      (hasCountablePointwiseDense_symmStarHull (hasCountablePointwiseDense_convexHull_finset s))
      (fun _ hg ↦ measurable_of_mem_symmStarHull hℱ_meas hg)
      (fun _ hg x ↦ abs_le_of_mem_symmStarHull hℱ_bdd hg x) hδ
  have hspan_sub : symmStarHull ℱ ⊆ Submodule.span ℝ (s : Set (α → ℝ)) := by
    rintro g hg; obtain ⟨γ, _, f, hf, f', hf', rfl⟩ := mem_symmStarHull_iff.mp hg
    have hconv_span : ℱ ⊆ Submodule.span ℝ (s : Set (α → ℝ)) :=
      convexHull_min (Submodule.subset_span) (Submodule.span ℝ (s : Set (α → ℝ))).convex
    exact Submodule.smul_mem _ γ (Submodule.sub_mem _ (hconv_span hf) (hconv_span hf'))
  let R : ℝ := (s.card : ℝ) / (n : ℝ)
  have hbound := absPopulationRademacherComplexity_le_of_empRad_le_sqrt_empL2 μ hn h𝒢_sep
    (fun _ hg ↦ measurable_of_mem_symmStarHull hℱ_meas hg.1) (by positivity)
    (fun _ hg x ↦ abs_le_of_mem_symmStarHull hℱ_bdd hg.1 x) hδ.le (fun _ hg ↦ hg.2) (by positivity)
    (fun T hT hT_sub x ↦ absEmpiricalRademacherComplexity_subspace_le_sqrt_dim hn s T hT
      (fun g hg ↦ hspan_sub (hT_sub hg).1) x)
  have hsq_δ : δ ^ 2 = 144 * B ^ 2 * (((s.card : ℝ) + 1) / (n : ℝ)) := by
    dsimp only [δ]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hR_le : R ≤ (1 / 144 : ℝ) * (δ ^ 2 / B ^ 2) := by
    rw [hsq_δ]; dsimp only [R]; field_simp [hB.ne', hn_pos.ne']
    have : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _; linarith
  have hsqrtR_le : √R ≤ (1 / 12 : ℝ) * (δ / B) :=
    (Real.sqrt_le_sqrt (hR_le.trans_eq (by ring))).trans_eq (Real.sqrt_sq (by positivity))
  have hterm1 : 8 * (2 * B) * R ≤ (1 / 9 : ℝ) * (δ ^ 2 / B) :=
    (mul_le_mul_of_nonneg_left hR_le (by positivity)).trans_eq (by field_simp [hB.ne']; ring)
  have hterm2 : √R * δ ≤ (1 / 12 : ℝ) * (δ ^ 2 / B) :=
    (mul_le_mul_of_nonneg_right hsqrtR_le hδ.le).trans_eq (by ring)
  refine hbound.trans ?_; change 8 * (2 * B) * R + √R * δ ≤ δ ^ 2 / B
  have : 0 < δ ^ 2 / B := by positivity
  linarith

/-- **Convex-hull critical radius bound**: for a finite set $s$ of measurable functions
uniformly bounded by $B \ge 1$ and sample size $n \ge 1$,
$\delta = 12 B \sqrt{(|s| + 1) / n}$ is a critical radius of $(\mu, n, \mathrm{conv}(s))$. -/
theorem exists_isCriticalRadius_convexHull_finset {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (s : Finset (α → ℝ)) (hmeas : ∀ f ∈ s, Measurable f)
    {B : ℝ} (hB : 1 ≤ B) (hbdd : ∀ f ∈ s, ∀ x, |f x| ≤ B) :
    IsCriticalRadius μ n (convexHull ℝ (s : Set (α → ℝ)))
      (12 * B * √(((s.card : ℝ) + 1) / (n : ℝ))) :=
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  ⟨by positivity, (absPopulationRademacherComplexity_l2Ball_convexHull_finset_le
    μ hn s hmeas hB_pos hbdd).trans (div_le_self (sq_nonneg _) hB)⟩

/-- **Convex-hull critical radius bound** for arbitrary positive envelope $B > 0$ using
$\max(1, B)$. -/
theorem exists_isCriticalRadius_convexHull_finset_of_pos {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (s : Finset (α → ℝ)) (hmeas : ∀ f ∈ s, Measurable f)
    {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ s, ∀ x, |f x| ≤ B) :
    IsCriticalRadius μ n (convexHull ℝ (s : Set (α → ℝ)))
      (12 * max 1 B * √(((s.card : ℝ) + 1) / (n : ℝ))) :=
  ⟨mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le hB (le_max_right 1 B)))
    (Real.sqrt_pos.mpr (div_pos (by have : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _; linarith)
      (Nat.cast_pos.mpr hn))),
    (exists_isCriticalRadius_convexHull_finset μ hn s hmeas (le_max_left 1 B)
      (fun f hf x ↦ (hbdd f hf x).trans (le_max_right 1 B))).2⟩

end FiniteAndConvexCriticalRadius

end ProbabilityTheory
