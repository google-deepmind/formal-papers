module

public import PaperLib.Probability.EmpiricalProcess.L2Bracketing
public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Star Hulls, Localized Rademacher Complexity, and Critical Radii

Star hulls of subsets of real modules, bridge lemmas for the canonical population $L^2(P)$
seminorm `ProbabilityTheory.l2Norm` (imported from `L2Bracketing`), $L^2(P)$-localized
function classes, localized population Rademacher complexities, critical radii defined by the
fixed-point inequality $\mathfrak{R}_{\kappa, P}(\mathcal{F}_\delta) \le \delta^2$, and a
non-degenerate Rademacher-law witness. All results are proved under standard Lean axioms.

## Main declarations
- `ProbabilityTheory.starHull`, `ProbabilityTheory.starConvex_starHull`,
  `ProbabilityTheory.starHull_eq_self_of_starConvex`,
  `ProbabilityTheory.starHull_eq_self_of_convex`, `ProbabilityTheory.starHull_idempotent`.
- `ProbabilityTheory.l2Norm_sub_comm`, `ProbabilityTheory.l2Norm_eq_eLpNorm_toReal`,
  `ProbabilityTheory.variance_le_l2Norm_sq`, `ProbabilityTheory.l2Norm_le_of_forall_abs_le`.
- `ProbabilityTheory.localizedClass`, `ProbabilityTheory.localizedClass_mono_radius`,
  `ProbabilityTheory.localizedClass_mono_set`, `ProbabilityTheory.starConvex_localizedClass`.
- `ProbabilityTheory.localizedRademacherComplexity`,
  `ProbabilityTheory.localizedRademacherComplexity_comp_equiv`,
  `ProbabilityTheory.localizedRademacherComplexity_mono_radius`,
  `ProbabilityTheory.localizedRademacherComplexity_mono_set`,
  `ProbabilityTheory.localizedRademacherComplexity_nonneg_of_bdd`.
- `ProbabilityTheory.criticalRadius`, `ProbabilityTheory.criticalRadius_nonneg`,
  `ProbabilityTheory.criticalRadius_le_of_le_sq`, `ProbabilityTheory.criticalRadius_empty`.
- `ProbabilityTheory.exists_nontrivial_localizedRademacher_witness`.

## References

* Zihao Li, Hui Lan, Vasilis Syrgkanis, Mengdi Wang, Masatoshi Uehara, *Regularized DeepIV with
  Model Selection*, arXiv:2403.04236 (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Star Hulls -/

section StarHull

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The star hull of a subset $\mathcal{F}$ of a real module around the origin,
$\mathrm{star}(\mathcal{F}) = \{t f \mid f \in \mathcal{F},\, t \in [0, 1]\}$. -/
def starHull (ℱ : Set E) : Set E :=
  {g | ∃ f ∈ ℱ, ∃ t ∈ Set.Icc (0 : ℝ) 1, g = t • f}

/-- Definitional expansion of `starHull`. -/
lemma starHull_def (ℱ : Set E) :
    starHull ℱ = {g | ∃ f ∈ ℱ, ∃ t ∈ Set.Icc (0 : ℝ) 1, g = t • f} := by rfl

/-- Membership characterization of `starHull`. -/
@[simp, grind =]
theorem mem_starHull_iff {ℱ : Set E} {g : E} :
    g ∈ starHull ℱ ↔ ∃ f ∈ ℱ, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ g = t • f := by
  simp only [starHull_def, mem_ofPred_eq, mem_Icc, and_assoc]

/-- Every set is contained in its star hull. -/
theorem subset_starHull (ℱ : Set E) : ℱ ⊆ starHull ℱ := by
  intro f hf
  exact mem_starHull_iff.mpr ⟨f, hf, 1, zero_le_one, le_rfl, (one_smul ℝ f).symm⟩

/-- The star hull of any nonempty set contains the origin. -/
theorem zero_mem_starHull {ℱ : Set E} (hℱ : ℱ.Nonempty) : (0 : E) ∈ starHull ℱ := by
  obtain ⟨f, hf⟩ := hℱ
  exact mem_starHull_iff.mpr ⟨f, hf, 0, le_rfl, zero_le_one, (zero_smul ℝ f).symm⟩

/-- The star hull of any subset is star-convex at the origin. -/
theorem starConvex_starHull (ℱ : Set E) : StarConvex ℝ (0 : E) (starHull ℱ) := by
  intro g hg a b ha hb hab
  obtain ⟨f, hf, t, ht0, ht1, rfl⟩ := mem_starHull_iff.mp hg
  refine mem_starHull_iff.mpr ⟨f, hf, b * t, mul_nonneg hb ht0, by nlinarith, ?_⟩
  rw [smul_zero, zero_add, mul_smul]

/-- A set that is already star-convex at the origin equals its own star hull. -/
theorem starHull_eq_self_of_starConvex {ℱ : Set E} (hℱ : StarConvex ℝ (0 : E) ℱ) :
    starHull ℱ = ℱ := by
  refine Subset.antisymm ?_ (subset_starHull ℱ)
  intro g hg
  obtain ⟨f, hf, t, ht0, ht1, rfl⟩ := mem_starHull_iff.mp hg
  have hmem := hℱ hf (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  simpa only [smul_zero, zero_add] using hmem

/-- A convex set containing the origin equals its own star hull. -/
theorem starHull_eq_self_of_convex {ℱ : Set E} (hℱ : Convex ℝ ℱ) (h0 : (0 : E) ∈ ℱ) :
    starHull ℱ = ℱ :=
  starHull_eq_self_of_starConvex (hℱ.starConvex h0)

/-- The star hull operator is monotone under set inclusion. -/
theorem starHull_mono {ℱ 𝒢 : Set E} (h : ℱ ⊆ 𝒢) : starHull ℱ ⊆ starHull 𝒢 := by
  intro g hg
  obtain ⟨f, hf, t, ht0, ht1, rfl⟩ := mem_starHull_iff.mp hg
  exact mem_starHull_iff.mpr ⟨f, h hf, t, ht0, ht1, rfl⟩

/-- The star hull of the empty set is empty. -/
@[simp]
theorem starHull_empty : starHull (∅ : Set E) = ∅ := by
  ext g
  simp

/-- The star hull is nonempty if and only if the underlying set is nonempty. -/
theorem starHull_nonempty_iff {ℱ : Set E} : (starHull ℱ).Nonempty ↔ ℱ.Nonempty := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨f, hf, _⟩ := mem_starHull_iff.mp hg
    exact ⟨f, hf⟩
  · exact fun hℱ ↦ hℱ.mono (subset_starHull ℱ)

/-- Taking the star hull is idempotent. -/
@[simp]
theorem starHull_idempotent (ℱ : Set E) : starHull (starHull ℱ) = starHull ℱ :=
  starHull_eq_self_of_starConvex (starConvex_starHull ℱ)

end StarHull

/-! ### Bridge Lemmas for `ProbabilityTheory.l2Norm` -/

section L2NormBridges

variable {α : Type*} [MeasurableSpace α]

/-- Symmetry of the population $L^2(P)$ distance. -/
theorem l2Norm_sub_comm (P : Measure α) (f g : α → ℝ) :
    l2Norm P (f - g) = l2Norm P (g - f) := by
  rw [← l2Norm_neg P (f - g), neg_sub]

/-- For $f \in L^2(P)$, `l2Norm P f` agrees with `(eLpNorm f 2 P).toReal`. -/
theorem l2Norm_eq_eLpNorm_toReal {P : Measure α} {f : α → ℝ} (hf : MemLp f 2 P) :
    l2Norm P f = (eLpNorm f 2 P).toReal := by
  have hsq_int : Integrable (fun a ↦ (f a) ^ 2) P := hf.integrable_sq
  have hlintegral :
      ∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ a, (f a) ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq_int
      (Filter.Eventually.of_forall fun a ↦ sq_nonneg (f a))]
    refine lintegral_congr fun a ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f a)) (by norm_num),
      Real.rpow_two, sq_abs]
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat, hlintegral,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun a ↦ sq_nonneg (f a)) (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun a ↦ sq_nonneg (f a)) _),
    l2Norm_def, Real.sqrt_eq_rpow]

/-- Under a probability measure, the variance is bounded by the squared population $L^2$ norm. -/
theorem variance_le_l2Norm_sq {P : Measure α} [IsProbabilityMeasure P] {f : α → ℝ}
    (hf : MemLp f 2 P) : variance f P ≤ (l2Norm P f) ^ 2 := by
  rw [variance_eq_sub hf, l2Norm_sq]
  have hsq : 0 ≤ (∫ a, f a ∂P) ^ 2 := sq_nonneg _
  have hpi : (fun a ↦ (f ^ 2) a) = fun a ↦ (f a) ^ 2 := rfl
  rw [hpi]
  linarith

/-- A measurable function uniformly bounded by $M \ge 0$ has population $L^2(P)$ norm at most
$M$ under a probability measure. -/
theorem l2Norm_le_of_forall_abs_le {P : Measure α} [IsProbabilityMeasure P]
    {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ a, |f a| ≤ M) :
    l2Norm P f ≤ M := by
  have hint : Integrable (fun a ↦ (f a) ^ 2) P := by
    refine Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Filter.Eventually.of_forall fun a ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f a)), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbdd a) 2
  have hle : ∫ a, (f a) ^ 2 ∂P ≤ M ^ 2 := by
    calc ∫ a, (f a) ^ 2 ∂P
        ≤ ∫ _, M ^ 2 ∂P := by
          refine integral_mono hint (integrable_const (M ^ 2)) fun a ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbdd a) 2
      _ = M ^ 2 := by simp
  rw [l2Norm_def]
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hM)

end L2NormBridges

/-! ### Localized Function Classes -/

section LocalizedClass

variable {α : Type*} [MeasurableSpace α]

/-- The $L^2(P)$-localized subclass of $\mathcal{F}$ at radius $\delta$,
$\mathcal{F}_\delta = \{f \in \mathcal{F} \cap L^2(P) \mid \|f\|_{L^2(P)} \le \delta\}$. -/
def localizedClass (P : Measure α) (ℱ : Set (α → ℝ)) (δ : ℝ) : Set (α → ℝ) :=
  {f ∈ ℱ | MemLp f 2 P ∧ l2Norm P f ≤ δ}

/-- Definitional expansion of `localizedClass`. -/
lemma localizedClass_def (P : Measure α) (ℱ : Set (α → ℝ)) (δ : ℝ) :
    localizedClass P ℱ δ = {f ∈ ℱ | MemLp f 2 P ∧ l2Norm P f ≤ δ} := by rfl

/-- Membership characterization of `localizedClass`. -/
@[simp, grind =]
theorem mem_localizedClass_iff {P : Measure α} {ℱ : Set (α → ℝ)} {δ : ℝ} {f : α → ℝ} :
    f ∈ localizedClass P ℱ δ ↔ f ∈ ℱ ∧ MemLp f 2 P ∧ l2Norm P f ≤ δ := by rfl

/-- Every localized class is a subset of the original function class. -/
theorem localizedClass_subset (P : Measure α) (ℱ : Set (α → ℝ)) (δ : ℝ) :
    localizedClass P ℱ δ ⊆ ℱ :=
  fun _ hf ↦ hf.1

/-- Enlarging the $L^2(P)$ radius enlarges the localized class. -/
theorem localizedClass_mono_radius (P : Measure α) (ℱ : Set (α → ℝ)) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) : localizedClass P ℱ δ₁ ⊆ localizedClass P ℱ δ₂ :=
  fun _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.trans hδ⟩

/-- Localization is monotone in the ambient function class. -/
theorem localizedClass_mono_set (P : Measure α) {ℱ 𝒢 : Set (α → ℝ)} (h : ℱ ⊆ 𝒢) (δ : ℝ) :
    localizedClass P ℱ δ ⊆ localizedClass P 𝒢 δ :=
  fun _ hf ↦ ⟨h hf.1, hf.2⟩

/-- Localizing the empty class yields the empty class. -/
@[simp]
theorem localizedClass_empty (P : Measure α) (δ : ℝ) :
    localizedClass P (∅ : Set (α → ℝ)) δ = ∅ := by
  ext f
  simp

/-- Localizing at a strictly negative radius yields the empty class. -/
theorem localizedClass_of_neg (P : Measure α) (ℱ : Set (α → ℝ)) {δ : ℝ} (hδ : δ < 0) :
    localizedClass P ℱ δ = ∅ := by
  ext f
  simp only [mem_localizedClass_iff, mem_empty_iff_false, iff_false, not_and, not_le]
  intro _ _
  exact hδ.trans_le (l2Norm_nonneg P f)

/-- If $0 \in \mathcal{F}$ and $\delta \ge 0$, then $0$ lies in the localized class. -/
theorem zero_mem_localizedClass {P : Measure α} {ℱ : Set (α → ℝ)} {δ : ℝ}
    (h0 : (0 : α → ℝ) ∈ ℱ) (hδ : 0 ≤ δ) :
    (0 : α → ℝ) ∈ localizedClass P ℱ δ :=
  ⟨h0, MemLp.zero, by simpa using hδ⟩

/-- Localization preserves star-convexity at the origin. -/
theorem starConvex_localizedClass {P : Measure α} {ℱ : Set (α → ℝ)} {δ : ℝ}
    (hℱ : StarConvex ℝ (0 : α → ℝ) ℱ) :
    StarConvex ℝ (0 : α → ℝ) (localizedClass P ℱ δ) := by
  intro f hf a b ha hb hab
  refine ⟨hℱ hf.1 ha hb hab, ?_, ?_⟩
  · rw [smul_zero, zero_add]
    exact hf.2.1.const_smul b
  · rw [smul_zero, zero_add, l2Norm_smul, abs_of_nonneg hb]
    calc b * l2Norm P f
        ≤ 1 * l2Norm P f :=
          mul_le_mul_of_nonneg_right (by linarith) (l2Norm_nonneg P f)
      _ = l2Norm P f := one_mul _
      _ ≤ δ := hf.2.2

end LocalizedClass

/-! ### Localized Rademacher Complexity -/

section LocalizedRademacherComplexity

variable {α : Type*} [MeasurableSpace α]

/-- The localized population Rademacher complexity of $\mathcal{F}$ at $L^2(P)$ radius $\delta$,
$\mathfrak{R}_{\kappa, P}(\mathcal{F}_\delta)$. -/
def localizedRademacherComplexity (κ : Type*) [Fintype κ] (P : Measure α)
    (ℱ : Set (α → ℝ)) (δ : ℝ) : ℝ :=
  populationRademacherComplexity κ P (localizedClass P ℱ δ)

/-- Definitional expansion of `localizedRademacherComplexity`. -/
lemma localizedRademacherComplexity_def (κ : Type*) [Fintype κ] (P : Measure α)
    (ℱ : Set (α → ℝ)) (δ : ℝ) :
    localizedRademacherComplexity κ P ℱ δ =
      populationRademacherComplexity κ P (localizedClass P ℱ δ) := by rfl

/-- The localized Rademacher complexity of the empty class vanishes. -/
@[simp]
theorem localizedRademacherComplexity_empty (κ : Type*) [Fintype κ] (P : Measure α) (δ : ℝ) :
    localizedRademacherComplexity κ P (∅ : Set (α → ℝ)) δ = 0 := by
  simp [localizedRademacherComplexity_def]

/-- On an empty sample index type, `localizedRademacherComplexity` vanishes. -/
@[simp]
theorem localizedRademacherComplexity_of_isEmpty (κ : Type*) [Fintype κ] [IsEmpty κ]
    (P : Measure α) (ℱ : Set (α → ℝ)) (δ : ℝ) :
    localizedRademacherComplexity κ P ℱ δ = 0 := by
  simp [localizedRademacherComplexity_def]

/-- At a strictly negative radius, `localizedRademacherComplexity` vanishes. -/
theorem localizedRademacherComplexity_of_neg (κ : Type*) [Fintype κ] (P : Measure α)
    (ℱ : Set (α → ℝ)) {δ : ℝ} (hδ : δ < 0) :
    localizedRademacherComplexity κ P ℱ δ = 0 := by
  rw [localizedRademacherComplexity_def, localizedClass_of_neg P ℱ hδ,
    populationRademacherComplexity_empty]

/-- Reindexing sample coordinates along `e : κ' ≃ κ` preserves
`localizedRademacherComplexity`. -/
theorem localizedRademacherComplexity_comp_equiv {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (e : κ' ≃ κ) (P : Measure α) [SigmaFinite P] (ℱ : Set (α → ℝ)) (δ : ℝ) :
    localizedRademacherComplexity κ' P ℱ δ = localizedRademacherComplexity κ P ℱ δ :=
  populationRademacherComplexity_comp_equiv e P (localizedClass P ℱ δ)

private lemma populationRademacherComplexity_mono_of_bdd {κ : Type*} [Fintype κ]
    {P : Measure α} [IsProbabilityMeasure P] {𝒮 𝒯 : Set (α → ℝ)} (hsub : 𝒮 ⊆ 𝒯)
    (hcount : 𝒯.Countable) (hm : ∀ g ∈ 𝒯, Measurable g) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ g ∈ 𝒯, ∀ a : α, |g a| ≤ M) :
    populationRademacherComplexity κ P 𝒮 ≤ populationRademacherComplexity κ P 𝒯 := by
  rw [populationRademacherComplexity_def, populationRademacherComplexity_def]
  refine integral_mono
    (integrable_empiricalRademacherComplexity_of_bdd P (hcount.mono hsub)
      (fun f hf ↦ hm f (hsub hf)) hM (fun f hf a ↦ hbdd f (hsub hf) a))
    (integrable_empiricalRademacherComplexity_of_bdd P hcount hm hM hbdd)
    fun x ↦ empiricalRademacherComplexity_mono hsub ⟨M, fun g hg i ↦ hbdd g hg (x i)⟩

/-- Monotonicity of `localizedRademacherComplexity` in the radius $\delta$ when the larger
localized ball is countable, measurable, and uniformly bounded. -/
theorem localizedRademacherComplexity_mono_radius {κ : Type*} [Fintype κ]
    {P : Measure α} [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (hcount : (localizedClass P ℱ δ₂).Countable)
    (hm : ∀ f ∈ localizedClass P ℱ δ₂, Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ f ∈ localizedClass P ℱ δ₂, ∀ a : α, |f a| ≤ M) :
    localizedRademacherComplexity κ P ℱ δ₁ ≤ localizedRademacherComplexity κ P ℱ δ₂ :=
  populationRademacherComplexity_mono_of_bdd (localizedClass_mono_radius P ℱ hδ)
    hcount hm hM hbdd

/-- Monotonicity of `localizedRademacherComplexity` in the function class $\mathcal{F}$ when
the larger localized ball is countable, measurable, and uniformly bounded. -/
theorem localizedRademacherComplexity_mono_set {κ : Type*} [Fintype κ]
    {P : Measure α} [IsProbabilityMeasure P] {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) {δ : ℝ}
    (hcount : (localizedClass P 𝒢 δ).Countable)
    (hm : ∀ g ∈ localizedClass P 𝒢 δ, Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ g ∈ localizedClass P 𝒢 δ, ∀ a : α, |g a| ≤ M) :
    localizedRademacherComplexity κ P ℱ δ ≤ localizedRademacherComplexity κ P 𝒢 δ :=
  populationRademacherComplexity_mono_of_bdd (localizedClass_mono_set P hsub δ)
    hcount hm hM hbdd

/-- Nonnegativity of `localizedRademacherComplexity` when the localized class is uniformly
bounded. -/
theorem localizedRademacherComplexity_nonneg_of_bdd {κ : Type*} [Fintype κ]
    {P : Measure α} {ℱ : Set (α → ℝ)} {δ : ℝ}
    (hbdd : ∃ C, ∀ f ∈ localizedClass P ℱ δ, ∀ a : α, |f a| ≤ C) :
    0 ≤ localizedRademacherComplexity κ P ℱ δ := by
  rw [localizedRademacherComplexity_def, populationRademacherComplexity_def]
  obtain ⟨C, hC⟩ := hbdd
  exact integral_nonneg fun x ↦
    empiricalRademacherComplexity_nonneg ⟨C, fun f hf i ↦ hC f hf (x i)⟩

end LocalizedRademacherComplexity

/-! ### Critical Radius -/

section CriticalRadius

variable {α : Type*} [MeasurableSpace α]

/-- The critical radius of $\mathcal{F}$ under $(\kappa, P)$, defined as the infimum of all
$\delta > 0$ satisfying the fixed-point inequality
$\mathfrak{R}_{\kappa, P}(\mathcal{F}_\delta) \le \delta^2$. -/
def criticalRadius (κ : Type*) [Fintype κ] (P : Measure α) (ℱ : Set (α → ℝ)) : ℝ :=
  sInf {δ : ℝ | 0 < δ ∧ localizedRademacherComplexity κ P ℱ δ ≤ δ ^ 2}

/-- Definitional expansion of `criticalRadius`. -/
lemma criticalRadius_def (κ : Type*) [Fintype κ] (P : Measure α) (ℱ : Set (α → ℝ)) :
    criticalRadius κ P ℱ =
      sInf {δ : ℝ | 0 < δ ∧ localizedRademacherComplexity κ P ℱ δ ≤ δ ^ 2} := by rfl

/-- The critical radius is always nonnegative. -/
theorem criticalRadius_nonneg (κ : Type*) [Fintype κ] (P : Measure α) (ℱ : Set (α → ℝ)) :
    0 ≤ criticalRadius κ P ℱ :=
  Real.sInf_nonneg fun _ hδ ↦ hδ.1.le

/-- Any $\delta > 0$ satisfying $\mathfrak{R}_{\kappa, P}(\mathcal{F}_\delta) \le \delta^2$
is an upper bound for the critical radius. -/
theorem criticalRadius_le_of_le_sq {κ : Type*} [Fintype κ] {P : Measure α} {ℱ : Set (α → ℝ)}
    {δ : ℝ} (hδ : 0 < δ) (hle : localizedRademacherComplexity κ P ℱ δ ≤ δ ^ 2) :
    criticalRadius κ P ℱ ≤ δ :=
  csInf_le ⟨0, fun _ hx ↦ hx.1.le⟩ ⟨hδ, hle⟩

/-- The critical radius of the empty class is `0`. -/
@[simp]
theorem criticalRadius_empty (κ : Type*) [Fintype κ] (P : Measure α) :
    criticalRadius κ P (∅ : Set (α → ℝ)) = 0 := by
  refine le_antisymm ?_ (criticalRadius_nonneg κ P ∅)
  by_contra hlt
  push Not at hlt
  have hhalf : 0 < criticalRadius κ P ∅ / 2 := half_pos hlt
  have hle : criticalRadius κ P ∅ ≤ criticalRadius κ P ∅ / 2 :=
    criticalRadius_le_of_le_sq hhalf (by rw [localizedRademacherComplexity_empty]; positivity)
  linarith

end CriticalRadius

/-! ### Non-Degenerate Rademacher-Law Witness -/

section Witness

private lemma l2Norm_id_rademacherMeasure :
    l2Norm TauCeti.Probability.rademacherMeasure id = 1 := by
  rw [l2Norm_def]
  have h2 : ∫ a : ℝ, (id a) ^ 2 ∂TauCeti.Probability.rademacherMeasure = 1 := by
    simp only [id_eq]
    exact TauCeti.Probability.integral_pow_rademacherMeasure 2
  rw [h2, Real.sqrt_one]

private lemma empiricalRademacherComplexity_pair_id_of_pm_one {x : Fin 2 → ℝ}
    (hx0 : x 0 = 1 ∨ x 0 = -1) (hx1 : x 1 = 1 ∨ x 1 = -1) :
    empiricalRademacherComplexity ({-id, id} : Set (ℝ → ℝ)) x = 1 / 2 := by
  rw [empiricalRademacherComplexity_def]
  have himg (ε : Fin 2 → ℤˣ) :
      sSup ((fun f : ℝ → ℝ ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ *
        ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (x i)) '' ({-id, id} : Set (ℝ → ℝ))) =
      |(2 : ℝ)⁻¹ * (((ε 0 : ℤ) : ℝ) * x 0 + ((ε 1 : ℤ) : ℝ) * x 1)| := by
    rw [image_pair, sSup_pair, Fintype.card_fin, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Nat.cast_ofNat, Pi.neg_apply, id_eq, mul_neg, ← neg_add]
    rw [max_comm, ← abs_eq_max_neg]
  simp_rw [himg]
  have hexp :
      (let _ := Classical.decEq (Fin 2);
        𝔼 ε : Fin 2 → ℤˣ, |(2 : ℝ)⁻¹ * (((ε 0 : ℤ) : ℝ) * x 0 + ((ε 1 : ℤ) : ℝ) * x 1)|) =
      (∑ a : ℤˣ, ∑ b : ℤˣ,
        |(2 : ℝ)⁻¹ * (((a : ℤ) : ℝ) * x 0 + ((b : ℤ) : ℝ) * x 1)|) / 4 := by
    let _ := Classical.decEq (Fin 2)
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (Fin 2 → ℤˣ) : ℝ) = 4 := by
      norm_num [Fintype.card_pi, Fintype.card_fin]
    rw [hcard]
    congr 1
    rw [← (finTwoArrowEquiv ℤˣ).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  rw [hexp]
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  simp_rw [huniv]
  rcases hx0 with hx0 | hx0 <;> rcases hx1 with hx1 | hx1 <;>
    simp [hx0, hx1] <;> norm_num

/-- Non-degenerate witness on `TauCeti.Probability.rademacherMeasure`: the two-point symmetric
class $\mathcal{F} = \{-\mathrm{id}, \mathrm{id}\}$ has star-convex star hull, strictly
positive population $L^2$ norm for $\mathrm{id}$, strictly positive localized Rademacher
complexity at sample size $2$ and radius $1$, and critical radius bounded above by $1$. -/
theorem exists_nontrivial_localizedRademacher_witness :
    ∃ ℱ : Set (ℝ → ℝ),
      (id : ℝ → ℝ) ∈ ℱ ∧
      StarConvex ℝ (0 : ℝ → ℝ) (starHull ℱ) ∧
      0 < l2Norm TauCeti.Probability.rademacherMeasure id ∧
      0 < localizedRademacherComplexity (Fin 2) TauCeti.Probability.rademacherMeasure ℱ 1 ∧
      criticalRadius (Fin 2) TauCeti.Probability.rademacherMeasure ℱ ≤ 1 := by
  let P := TauCeti.Probability.rademacherMeasure
  let ℱ : Set (ℝ → ℝ) := {-id, id}
  have hid_mem : MemLp (id : ℝ → ℝ) 2 P := by
    have hae : ∀ᵐ x ∂P, ‖(id : ℝ → ℝ) x‖ ≤ 1 := by
      have hpm : ∀ᵐ x ∂P, x = 1 ∨ x = -1 :=
        TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
      filter_upwards [hpm] with x hx
      rcases hx with rfl | rfl <;> simp
    exact MemLp.of_bound measurable_id.aestronglyMeasurable 1 hae
  have hloc : localizedClass P ℱ 1 = ℱ := by
    ext f
    simp only [mem_localizedClass_iff, ℱ, mem_insert_iff, mem_singleton_iff,
      and_iff_left_iff_imp]
    rintro (rfl | rfl)
    · exact ⟨hid_mem.neg, by rw [l2Norm_neg, l2Norm_id_rademacherMeasure]⟩
    · exact ⟨hid_mem, by rw [l2Norm_id_rademacherMeasure]⟩
  have hrad : localizedRademacherComplexity (Fin 2) P ℱ 1 = 1 / 2 := by
    rw [localizedRademacherComplexity_def, hloc, populationRademacherComplexity_def]
    have h0 : ∀ᵐ x ∂Measure.pi (fun _ : Fin 2 ↦ P), x 0 = 1 ∨ x 0 = -1 :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (measurePreserving_eval (fun _ : Fin 2 ↦ P) (0 : Fin 2)).map_eq
    have h1 : ∀ᵐ x ∂Measure.pi (fun _ : Fin 2 ↦ P), x 1 = 1 ∨ x 1 = -1 :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (measurePreserving_eval (fun _ : Fin 2 ↦ P) (1 : Fin 2)).map_eq
    have hae : (fun x : Fin 2 → ℝ ↦ empiricalRademacherComplexity ℱ x) =ᵐ[Measure.pi
        (fun _ : Fin 2 ↦ P)] fun _ ↦ (1 / 2 : ℝ) := by
      filter_upwards [h0, h1] with x hx0 hx1
      exact empiricalRademacherComplexity_pair_id_of_pm_one hx0 hx1
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  refine ⟨ℱ, Or.inr rfl, starConvex_starHull ℱ, ?_, ?_, ?_⟩
  · rw [l2Norm_id_rademacherMeasure]
    exact zero_lt_one
  · rw [hrad]
    norm_num
  · exact criticalRadius_le_of_le_sq zero_lt_one (by rw [hrad]; norm_num)

end Witness

end ProbabilityTheory
