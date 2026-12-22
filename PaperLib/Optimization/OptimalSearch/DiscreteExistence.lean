module

public import PaperLib.Optimization.OptimalSearch.Basic

import Mathlib.Analysis.Convex.Deriv

/-!
# Arkin--Stone Existence of Uniformly Optimal Discrete Search Plans

Existence of uniformly optimal dynamic search plans on countable discrete spaces under counting
measure `Measure.count` without differentiability of the detection function, when `d x` is
continuous, concave, and nondecreasing on `[0, ∞)` for every `x ∈ s` and `E` is nonnegative and
monotone on `[0, ∞)`. The proof uses Tychonoff product compactness of the budget simplex, uniform
series continuity, strictly concave exponential tie-breaking, budget exhaustion, and convex-swap
budget monotonicity.

## Main declarations

- `Optimization.OptimalSearch.exists_uniformlyOptimalPlan_count`
- `Optimization.OptimalSearch.exists_uniformlyOptimalPlan_count_of_isEffortSchedule`

## References

* Liang Hong, *The true detection probability versus the subjective detection probability of a
  uniformly optimal search plan*, arXiv:2601.00350 (2026) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Optimization.OptimalSearch

section DiscreteExistence

private def cubeSet (α : Type*) (K : ℝ) : Set (α → ℝ) :=
  Set.pi Set.univ (fun _ : α ↦ Icc (0 : ℝ) K)

private def budgetSimplex (α : Type*) (K : ℝ) : Set (α → ℝ) :=
  {f ∈ cubeSet α K | ∀ F : Finset α, ∑ x ∈ F, f x ≤ K}

private lemma isClosed_budgetSimplex (α : Type*) (K : ℝ) : IsClosed (budgetSimplex α K) := by
  have h1 : IsClosed (cubeSet α K) := isClosed_set_pi (fun _ _ ↦ isClosed_Icc)
  have h2 : IsClosed {f : α → ℝ | ∀ F : Finset α, ∑ x ∈ F, f x ≤ K} := by
    have heq : {f : α → ℝ | ∀ F : Finset α, ∑ x ∈ F, f x ≤ K} =
        ⋂ F : Finset α, {f : α → ℝ | ∑ x ∈ F, f x ≤ K} := by ext f; simp
    rw [heq]
    exact isClosed_iInter (fun _ ↦ isClosed_le (by fun_prop) continuous_const)
  exact h1.inter h2

private lemma isCompact_budgetSimplex (α : Type*) (K : ℝ) : IsCompact (budgetSimplex α K) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_budgetSimplex α K) (fun _ h ↦ h.1)

private lemma zero_mem_budgetSimplex (α : Type*) {K : ℝ} (hK : 0 ≤ K) :
    (0 : α → ℝ) ∈ budgetSimplex α K :=
  ⟨fun _ _ ↦ ⟨le_rfl, hK⟩, fun _ ↦ by simp [hK]⟩

private lemma convex_budgetSimplex (α : Type*) (K : ℝ) : Convex ℝ (budgetSimplex α K) := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun x _ ↦ ⟨add_nonneg (mul_nonneg ha (hf.1 x trivial).1)
        (mul_nonneg hb (hg.1 x trivial).1),
      calc a * f x + b * g x ≤ a * K + b * K :=
            add_le_add (mul_le_mul_of_nonneg_left (hf.1 x trivial).2 ha)
              (mul_le_mul_of_nonneg_left (hg.1 x trivial).2 hb)
        _ = K := by linear_combination K * hab⟩,
    fun F ↦ ?_⟩
  calc ∑ x ∈ F, (a * f x + b * g x)
      = a * (∑ x ∈ F, f x) + b * (∑ x ∈ F, g x) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * K + b * K :=
        add_le_add (mul_le_mul_of_nonneg_left (hf.2 F) ha) (mul_le_mul_of_nonneg_left (hg.2 F) hb)
    _ = K := by linear_combination K * hab

private lemma summable_of_mem_budgetSimplex {α : Type*} {K : ℝ} {f : α → ℝ}
    (hf : f ∈ budgetSimplex α K) : Summable f :=
  summable_of_sum_le (fun x ↦ (hf.1 x trivial).1) hf.2

private lemma tsum_le_of_mem_budgetSimplex {α : Type*} {K : ℝ} {f : α → ℝ}
    (hf : f ∈ budgetSimplex α K) : ∑' x, f x ≤ K :=
  Real.tsum_le_of_sum_le (fun x ↦ (hf.1 x trivial).1) hf.2

private lemma mem_budgetSimplex_of_summable {α : Type*} {K : ℝ} {f : α → ℝ}
    (h0 : ∀ x, 0 ≤ f x) (hsum : Summable f) (hle : ∑' x, f x ≤ K) :
    f ∈ budgetSimplex α K := by
  refine ⟨fun x _ ↦ ⟨h0 x, ?_⟩, fun F ↦ (hsum.sum_le_tsum F (fun x _ ↦ h0 x)).trans hle⟩
  calc f x = ∑ y ∈ ({x} : Finset α), f y := by simp
    _ ≤ ∑' y, f y := hsum.sum_le_tsum {x} (fun y _ ↦ h0 y)
    _ ≤ K := hle

private noncomputable def discreteProb {X : Type*} (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (f : s → ℝ) : ℝ :=
  ∑' x : s, d x (f x) * π x

private noncomputable def tieBreakVal {α : Type*} (w : α → ℝ) (f : α → ℝ) : ℝ :=
  ∑' x : α, w x * (1 - Real.exp (-f x))

private lemma summable_discreteProb_term {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}
    (hπ : IsTargetDensityOn Measure.count s π) (hd : IsDetectionFunctionOn s d)
    {f : s → ℝ} (hf : ∀ x : s, 0 ≤ f x) :
    Summable (fun x : s ↦ d x (f x) * π x) :=
  Summable.of_nonneg_of_le (fun x ↦
    mul_nonneg (hd.1 x x.property (f x) (hf x)).1 (hπ.1 x x.property))
    (fun x ↦ mul_le_of_le_one_left (hπ.1 x x.property) (hd.1 x x.property (f x) (hf x)).2)
    (integrableOn_count_iff.mp hπ.2.2.1)

private lemma continuousOn_discreteProb {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}
    (hπ : IsTargetDensityOn Measure.count s π) (hd : IsDetectionFunctionOn s d)
    (hd_cont : ∀ x ∈ s, ContinuousOn (d x) (Ici 0)) (K : ℝ) :
    ContinuousOn (discreteProb s π d) (cubeSet s K) := by
  refine continuousOn_tsum (fun x ↦ ?_) (integrableOn_count_iff.mp hπ.2.2.1) (fun x f hf ↦ ?_)
  · exact ((hd_cont x x.property).comp (continuous_apply x).continuousOn
      (fun f hf ↦ (hf x trivial).1)).mul continuousOn_const
  · obtain ⟨hd0, hd1⟩ := hd.1 x x.property (f x) (hf x trivial).1
    rw [Real.norm_of_nonneg (mul_nonneg hd0 (hπ.1 x x.property))]
    exact mul_le_of_le_one_left (hπ.1 x x.property) hd1

private lemma one_sub_exp_mem_Icc {y : ℝ} (hy : 0 ≤ y) :
    1 - Real.exp (-y) ∈ Icc (0 : ℝ) 1 := by
  simpa using (isRegularDetectionOn_one_sub_exp (Set.univ : Set Unit) zero_lt_one).1.1
    () trivial y hy

private lemma strictConcaveOn_one_sub_exp :
    StrictConcaveOn ℝ (Ici 0) (fun y : ℝ ↦ 1 - Real.exp (-y)) := by
  simpa using (isRegularDetectionOn_one_sub_exp (Set.univ : Set Unit) zero_lt_one).strictConcaveOn
    (x := ()) trivial

private lemma strictMonoOn_one_sub_exp :
    StrictMonoOn (fun y : ℝ ↦ 1 - Real.exp (-y)) (Ici 0) := by
  simpa using (isRegularDetectionOn_one_sub_exp (Set.univ : Set Unit) zero_lt_one).strictMonoOn
    (x := ()) trivial

private lemma summable_tieBreak_term {α : Type*} {w : α → ℝ} (hw_pos : ∀ x, 0 < w x)
    (hw_sum : Summable w) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    Summable (fun x ↦ w x * (1 - Real.exp (-f x))) :=
  Summable.of_nonneg_of_le
    (fun x ↦ mul_nonneg (hw_pos x).le (one_sub_exp_mem_Icc (hf x)).1)
    (fun x ↦ mul_le_of_le_one_right (hw_pos x).le (one_sub_exp_mem_Icc (hf x)).2) hw_sum

private lemma continuousOn_tieBreakVal {α : Type*} {w : α → ℝ} (hw_pos : ∀ x, 0 < w x)
    (hw_sum : Summable w) (K : ℝ) :
    ContinuousOn (tieBreakVal w) (cubeSet α K) := by
  refine continuousOn_tsum (fun x ↦ ?_) hw_sum (fun x f hf ↦ ?_)
  · exact (by fun_prop : Continuous fun f : α → ℝ ↦ w x * (1 - Real.exp (-f x))).continuousOn
  · obtain ⟨h0, h1⟩ := one_sub_exp_mem_Icc (hf x trivial).1
    rw [Real.norm_of_nonneg (mul_nonneg (hw_pos x).le h0)]
    exact mul_le_of_le_one_right (hw_pos x).le h1

private lemma concaveOn_discreteProb {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}
    (hπ : IsTargetDensityOn Measure.count s π) (hd : IsDetectionFunctionOn s d)
    (hd_conc : ∀ x ∈ s, ConcaveOn ℝ (Ici 0) (d x)) (K : ℝ) :
    ConcaveOn ℝ (budgetSimplex s K) (discreteProb s π d) := by
  refine ⟨convex_budgetSimplex s K, fun f hf g hg a b ha hb hab ↦ ?_⟩
  have hfg := convex_budgetSimplex s K hf hg ha hb hab
  have hsf := summable_discreteProb_term hπ hd (fun x ↦ (hf.1 x trivial).1)
  have hsg := summable_discreteProb_term hπ hd (fun x ↦ (hg.1 x trivial).1)
  have hsfg := summable_discreteProb_term hπ hd (fun x ↦ (hfg.1 x trivial).1)
  simp only [discreteProb, smul_eq_mul]
  rw [← hsf.tsum_mul_left a, ← hsg.tsum_mul_left b, ← (hsf.mul_left a).tsum_add (hsg.mul_left b)]
  refine ((hsf.mul_left a).add (hsg.mul_left b)).tsum_le_tsum (fun x ↦ ?_) hsfg
  have hconc := (hd_conc x x.property).2 (hf.1 x trivial).1 (hg.1 x trivial).1 ha hb hab
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right hconc (hπ.1 x x.property)

private lemma strictConcaveOn_tieBreakVal {α : Type*} {w : α → ℝ} (hw_pos : ∀ x, 0 < w x)
    (hw_sum : Summable w) (K : ℝ) :
    StrictConcaveOn ℝ (budgetSimplex α K) (tieBreakVal w) := by
  refine ⟨convex_budgetSimplex α K, fun f hf g hg hne a b ha hb hab ↦ ?_⟩
  have hfg := convex_budgetSimplex α K hf hg ha.le hb.le hab
  have hsf := summable_tieBreak_term hw_pos hw_sum (fun x ↦ (hf.1 x trivial).1)
  have hsg := summable_tieBreak_term hw_pos hw_sum (fun x ↦ (hg.1 x trivial).1)
  have hsfg := summable_tieBreak_term hw_pos hw_sum (fun x ↦ (hfg.1 x trivial).1)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f x₀ ≠ g x₀ := Function.ne_iff.mp hne
  simp only [tieBreakVal, smul_eq_mul]
  rw [← hsf.tsum_mul_left a, ← hsg.tsum_mul_left b, ← (hsf.mul_left a).tsum_add (hsg.mul_left b)]
  refine ((hsf.mul_left a).add (hsg.mul_left b)).tsum_lt_tsum (i := x₀) (fun x ↦ ?_) ?_ hsfg
  · have hconc := strictConcaveOn_one_sub_exp.concaveOn.2
      (hf.1 x trivial).1 (hg.1 x trivial).1 ha.le hb.le hab
    have hmul := mul_le_mul_of_nonneg_left hconc (hw_pos x).le
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at hmul ⊢
    linarith
  · have hsconc := strictConcaveOn_one_sub_exp.2
      (hf.1 x₀ trivial).1 (hg.1 x₀ trivial).1 hx₀ ha hb hab
    have hmul := mul_lt_mul_of_pos_left hsconc (hw_pos x₀)
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at hmul ⊢
    linarith

private def IsLexMaxDiscrete {X : Type*} (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (w : s → ℝ) (K : ℝ) (f : s → ℝ) : Prop :=
  f ∈ budgetSimplex s K ∧ IsMaxOn (discreteProb s π d) (budgetSimplex s K) f ∧
    ∀ g ∈ budgetSimplex s K,
      IsMaxOn (discreteProb s π d) (budgetSimplex s K) g → tieBreakVal w g ≤ tieBreakVal w f

private lemma exists_unique_lexMaxDiscrete {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}
    (hπ : IsTargetDensityOn Measure.count s π) (hd : IsDetectionFunctionOn s d)
    (hd_cont : ∀ x ∈ s, ContinuousOn (d x) (Ici 0))
    (hd_conc : ∀ x ∈ s, ConcaveOn ℝ (Ici 0) (d x))
    {w : s → ℝ} (hw_pos : ∀ x, 0 < w x) (hw_sum : Summable w) {K : ℝ} (hK : 0 ≤ K) :
    ∃! fStar : s → ℝ, IsLexMaxDiscrete s π d w K fStar := by
  have hcompA := isCompact_budgetSimplex s K
  have hsubA : budgetSimplex s K ⊆ cubeSet s K := fun _ hf ↦ hf.1
  have hcontP := (continuousOn_discreteProb hπ hd hd_cont K).mono hsubA
  obtain ⟨f₀, hf₀A, hf₀max⟩ := hcompA.exists_isMaxOn ⟨0, zero_mem_budgetSimplex s hK⟩ hcontP
  let V : ℝ := discreteProb s π d f₀
  let M : Set (s → ℝ) := {f ∈ budgetSimplex s K | V ≤ discreteProb s π d f}
  have hM_iff : ∀ f, f ∈ M ↔ f ∈ budgetSimplex s K ∧
      IsMaxOn (discreteProb s π d) (budgetSimplex s K) f := fun f ↦
    ⟨fun ⟨hfA, hVf⟩ ↦ ⟨hfA, fun g hgA ↦ (hf₀max hgA).trans hVf⟩,
      fun ⟨hfA, hfmax⟩ ↦ ⟨hfA, hfmax hf₀A⟩⟩
  have hM_closed : IsClosed M := by
    obtain ⟨u, hu_closed, hu_eq⟩ := continuousOn_iff_isClosed.mp hcontP (Ici V) isClosed_Ici
    have hM_eq : M = u ∩ budgetSimplex s K :=
      (by ext f; simp [M, and_comm] : M = discreteProb s π d ⁻¹' Ici V ∩ budgetSimplex s K).trans
        hu_eq
    exact hM_eq ▸ hu_closed.inter (isClosed_budgetSimplex s K)
  have hM_comp : IsCompact M := hcompA.of_isClosed_subset hM_closed (fun _ h ↦ h.1)
  have hM_conv : Convex ℝ M := by
    intro f hf g hg a b ha hb hab
    refine ⟨convex_budgetSimplex s K hf.1 hg.1 ha hb hab, ?_⟩
    calc V = a * V + b * V := by linear_combination V * hab.symm
      _ ≤ a * discreteProb s π d f + b * discreteProb s π d g :=
          add_le_add (mul_le_mul_of_nonneg_left hf.2 ha) (mul_le_mul_of_nonneg_left hg.2 hb)
      _ ≤ discreteProb s π d (a • f + b • g) :=
          (concaveOn_discreteProb hπ hd hd_conc K).2 hf.1 hg.1 ha hb hab
  obtain ⟨fStar, hfStarM, hfStarG⟩ := hM_comp.exists_isMaxOn ⟨f₀, hf₀A, le_rfl⟩
    ((continuousOn_tieBreakVal hw_pos hw_sum K).mono fun (f : s → ℝ) (hf : f ∈ M) ↦ hf.1.1)
  obtain ⟨hfA, hfmax⟩ := (hM_iff fStar).mp hfStarM
  refine ⟨fStar, ⟨hfA, hfmax, fun g hgA hgmax ↦ hfStarG ((hM_iff g).mpr ⟨hgA, hgmax⟩)⟩, ?_⟩
  intro g ⟨hgA, hgmax, hgG⟩
  by_contra hne
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by positivity
  have hhalf_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmidM := hM_conv ((hM_iff g).mpr ⟨hgA, hgmax⟩) hfStarM hhalf_pos.le hhalf_pos.le hhalf_sum
  have hstrict := (strictConcaveOn_tieBreakVal hw_pos hw_sum K).2 hgA hfA hne
    hhalf_pos hhalf_pos hhalf_sum
  have hle1 : tieBreakVal w ((1 / 2 : ℝ) • g + (1 / 2 : ℝ) • fStar) ≤ tieBreakVal w fStar :=
    hfStarG hmidM
  have hle2 := hgG fStar hfA hfmax
  simp only [smul_eq_mul] at hstrict
  linarith

private lemma tsum_eq_of_isLexMaxDiscrete {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}
    (hπ : IsTargetDensityOn Measure.count s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    {w : s → ℝ} (hw_pos : ∀ x, 0 < w x) (hw_sum : Summable w) {K : ℝ} {fStar : s → ℝ}
    (hfStar : IsLexMaxDiscrete s π d w K fStar) :
    ∑' x : s, fStar x = K := by
  classical
  have hle := tsum_le_of_mem_budgetSimplex hfStar.1
  by_contra hne
  set δ : ℝ := K - ∑' x : s, fStar x
  have hδ : 0 < δ := sub_pos.mpr (lt_of_le_of_ne hle hne)
  obtain ⟨x₀_val, hx₀_mem, _⟩ := hπ.exists_pos
  let x₀ : s := ⟨x₀_val, hx₀_mem⟩
  let g : s → ℝ := Function.update fStar x₀ (fStar x₀ + δ)
  have hf0 : ∀ x : s, 0 ≤ fStar x := fun x ↦ (hfStar.1.1 x trivial).1
  have hg0 : ∀ x : s, 0 ≤ g x := fun x ↦ by
    by_cases hx : x = x₀
    · subst hx; simp [g, add_nonneg (hf0 x₀) hδ.le]
    · simp [g, hx, hf0 x]
  have hf_sum := summable_of_mem_budgetSimplex hfStar.1
  have hite_has : HasSum (fun x : s ↦ if x = x₀ then δ else 0) δ := hasSum_ite_eq x₀ δ
  have hg_eq : g = fStar + fun x ↦ if x = x₀ then δ else 0 := by
    ext x; by_cases hx : x = x₀ <;> simp [g, hx]
  have hg_sum : Summable g := hg_eq ▸ hf_sum.add hite_has.summable
  have hg_tsum : ∑' x : s, g x = K := by
    simp only [hg_eq, Pi.add_apply]
    rw [hf_sum.tsum_add hite_has.summable, hite_has.tsum_eq]; linarith
  have hgA := mem_budgetSimplex_of_summable hg0 hg_sum hg_tsum.le
  have hy_mem : fStar x₀ + δ ∈ Ici (0 : ℝ) := add_nonneg (hf0 x₀) hδ.le
  have hP_le : discreteProb s π d fStar ≤ discreteProb s π d g := by
    refine (summable_discreteProb_term hπ hd hf0).tsum_le_tsum (fun x ↦ ?_)
      (summable_discreteProb_term hπ hd hg0)
    by_cases hx : x = x₀
    · subst hx; simp only [g, Function.update_self]
      exact mul_le_mul_of_nonneg_right
        (hd_mono x₀ x₀.property (hf0 x₀) hy_mem (le_add_of_nonneg_right hδ.le))
          (hπ.1 x₀ x₀.property)
    · simp [g, hx]
  have hgmax : IsMaxOn (discreteProb s π d) (budgetSimplex s K) g :=
    fun h hhA ↦ (hfStar.2.1 hhA).trans hP_le
  have hG_lt : tieBreakVal w fStar < tieBreakVal w g := by
    refine (summable_tieBreak_term hw_pos hw_sum hf0).tsum_lt_tsum (i := x₀) (fun x ↦ ?_) ?_
      (summable_tieBreak_term hw_pos hw_sum hg0)
    · by_cases hx : x = x₀
      · subst hx; simp only [g, Function.update_self]
        exact mul_le_mul_of_nonneg_left
          (strictMonoOn_one_sub_exp.monotoneOn (hf0 x₀) hy_mem (le_add_of_nonneg_right hδ.le))
          (hw_pos x₀).le
      · simp [g, hx]
    · simp only [g, Function.update_self]
      exact mul_lt_mul_of_pos_left
        (strictMonoOn_one_sub_exp (hf0 x₀) hy_mem (lt_add_of_pos_right _ hδ)) (hw_pos x₀)
  linarith [hfStar.2.2 g hgA hgmax]

private lemma lexMaxDiscrete_mono {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}
    (hπ : IsTargetDensityOn Measure.count s π) (hd : IsDetectionFunctionOn s d)
    (hd_conc : ∀ x ∈ s, ConcaveOn ℝ (Ici 0) (d x))
    {w : s → ℝ} (hw_pos : ∀ x, 0 < w x) (hw_sum : Summable w)
    {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) {u v : s → ℝ}
    (hu : IsLexMaxDiscrete s π d w K₁ u) (hv : IsLexMaxDiscrete s π d w K₂ v)
    (hu_uniq : ∀ g, IsLexMaxDiscrete s π d w K₁ g → g = u) :
    ∀ x : s, u x ≤ v x := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨x_bad, hx_bad⟩ := hnot
  let A : Set s := {x | v x < u x}
  have hA_mem : ∀ {x : s}, x ∈ A ↔ v x < u x := Iff.rfl
  have hAc_mem : ∀ {x : s}, x ∈ Aᶜ ↔ u x ≤ v x := by simp [A]
  have hu0 : ∀ x, 0 ≤ u x := fun x ↦ (hu.1.1 x trivial).1
  have hv0 : ∀ x, 0 ≤ v x := fun x ↦ (hv.1.1 x trivial).1
  have hu_sum := summable_of_mem_budgetSimplex hu.1
  have hv_sum := summable_of_mem_budgetSimplex hv.1
  have hdiffA_sum : Summable (A.indicator (fun x ↦ u x - v x)) := by
    refine Summable.of_nonneg_of_le (fun x ↦ ?_) (fun x ↦ ?_) hu_sum
    · by_cases hx : x ∈ A
      · simp [hx, sub_nonneg.mpr (hA_mem.mp hx).le]
      · simp [hx]
    · by_cases hx : x ∈ A <;> simp [hx, hv0 x, hu0 x]
  have hdiffB_sum : Summable (Aᶜ.indicator (fun x ↦ v x - u x)) := by
    refine Summable.of_nonneg_of_le (fun x ↦ ?_) (fun x ↦ ?_) hv_sum
    · by_cases hx : x ∈ Aᶜ
      · simp [hx, sub_nonneg.mpr (hAc_mem.mp hx)]
      · simp [hx]
    · by_cases hx : x ∈ Aᶜ <;> simp [hx, hu0 x, hv0 x]
  set α : ℝ := ∑' x : s, A.indicator (fun y ↦ u y - v y) x
  set β : ℝ := ∑' x : s, Aᶜ.indicator (fun y ↦ v y - u y) x
  have hα_pos : 0 < α := by
    refine hdiffA_sum.tsum_pos (fun x ↦ ?_) x_bad ?_
    · by_cases hx : x ∈ A
      · simp [hx, sub_nonneg.mpr (hA_mem.mp hx).le]
      · simp [hx]
    · have hmem : x_bad ∈ A := hx_bad; simp [hmem, sub_pos.mpr hx_bad]
  have hv_sub_u : (fun x ↦ v x - u x) =
      (fun x ↦ Aᶜ.indicator (fun y ↦ v y - u y) x - A.indicator (fun y ↦ u y - v y) x) := by
    ext x; by_cases hx : x ∈ A <;> simp [hx]
  have htsum_diff : ∑' x : s, v x - ∑' x : s, u x = β - α := by
    rw [← hv_sum.tsum_sub hu_sum, hv_sub_u, hdiffB_sum.tsum_sub hdiffA_sum]
  have huK₂ := mem_budgetSimplex_of_summable hu0 hu_sum
    ((tsum_le_of_mem_budgetSimplex hu.1).trans hK)
  by_cases hβα : β ≤ α
  · have hvK₁ := mem_budgetSimplex_of_summable hv0 hv_sum
      ((by linarith : ∑' x : s, v x ≤ ∑' x : s, u x).trans (tsum_le_of_mem_budgetSimplex hu.1))
    have hv_max₁ : IsMaxOn (discreteProb s π d) (budgetSimplex s K₁) v :=
      fun g hg ↦ (hu.2.1 hg).trans (hv.2.1 huK₂)
    have hu_max₂ : IsMaxOn (discreteProb s π d) (budgetSimplex s K₂) u :=
      fun g hg ↦ (hv.2.1 hg).trans (hu.2.1 hvK₁)
    have hv_lex₁ : IsLexMaxDiscrete s π d w K₁ v :=
      ⟨hvK₁, hv_max₁, fun g hgA hgmax ↦ (hu.2.2 g hgA hgmax).trans (hv.2.2 u huK₂ hu_max₂)⟩
    exact (lt_irrefl (u x_bad)) ((hu_uniq v hv_lex₁) ▸ hx_bad)
  · have hα_lt_β : α < β := not_le.mp hβα
    have hβ_pos : 0 < β := hα_pos.trans hα_lt_β
    set θ : ℝ := α / β
    have hθ_pos : 0 < θ := div_pos hα_pos hβ_pos
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hβ_pos).mpr hα_lt_β)
    let uTilde : s → ℝ := fun x ↦ if x ∈ A then v x else (1 - θ) * u x + θ * v x
    let vTilde : s → ℝ := fun x ↦ if x ∈ A then u x else θ * u x + (1 - θ) * v x
    have huT0 : ∀ x, 0 ≤ uTilde x := fun x ↦ by
      by_cases hx : x ∈ A
      · simp [uTilde, hx, hv0 x]
      · simp only [uTilde, hx, ↓reduceIte]
        exact add_nonneg (mul_nonneg h1θ_pos.le (hu0 x)) (mul_nonneg hθ_pos.le (hv0 x))
    have hvT0 : ∀ x, 0 ≤ vTilde x := fun x ↦ by
      by_cases hx : x ∈ A
      · simp [vTilde, hx, hu0 x]
      · simp only [vTilde, hx, ↓reduceIte]
        exact add_nonneg (mul_nonneg hθ_pos.le (hu0 x)) (mul_nonneg h1θ_pos.le (hv0 x))
    have huT_eq : uTilde = fun x ↦ u x - A.indicator (fun y ↦ u y - v y) x +
        θ * Aᶜ.indicator (fun y ↦ v y - u y) x := by
      ext x; by_cases hx : x ∈ A
      · simp [uTilde, hx]
      · simp [uTilde, hx]; ring
    have hvT_eq : vTilde = fun x ↦ v x + A.indicator (fun y ↦ u y - v y) x -
        θ * Aᶜ.indicator (fun y ↦ v y - u y) x := by
      ext x; by_cases hx : x ∈ A
      · simp [vTilde, hx]
      · simp [vTilde, hx]; ring
    have huT_sum : Summable uTilde :=
      huT_eq ▸ (hu_sum.sub hdiffA_sum).add (hdiffB_sum.mul_left θ)
    have hvT_sum : Summable vTilde :=
      hvT_eq ▸ (hv_sum.add hdiffA_sum).sub (hdiffB_sum.mul_left θ)
    have hθβ : θ * β = α := div_mul_cancel₀ α hβ_pos.ne'
    have huT_tsum : ∑' x : s, uTilde x = ∑' x : s, u x := by
      rw [huT_eq, (hu_sum.sub hdiffA_sum).tsum_add (hdiffB_sum.mul_left θ),
        hu_sum.tsum_sub hdiffA_sum, hdiffB_sum.tsum_mul_left θ]; linarith
    have hvT_tsum : ∑' x : s, vTilde x = ∑' x : s, v x := by
      rw [hvT_eq, (hv_sum.add hdiffA_sum).tsum_sub (hdiffB_sum.mul_left θ),
        hv_sum.tsum_add hdiffA_sum, hdiffB_sum.tsum_mul_left θ]; linarith
    have huTK₁ := mem_budgetSimplex_of_summable huT0 huT_sum
      (huT_tsum.le.trans (tsum_le_of_mem_budgetSimplex hu.1))
    have hvTK₂ := mem_budgetSimplex_of_summable hvT0 hvT_sum
      (hvT_tsum.le.trans (tsum_le_of_mem_budgetSimplex hv.1))
    have hP_sum_ge : discreteProb s π d u + discreteProb s π d v ≤
        discreteProb s π d uTilde + discreteProb s π d vTilde := by
      have hsu := summable_discreteProb_term hπ hd hu0
      have hsv := summable_discreteProb_term hπ hd hv0
      have hsuT := summable_discreteProb_term hπ hd huT0
      have hsvT := summable_discreteProb_term hπ hd hvT0
      rw [discreteProb, discreteProb, discreteProb, discreteProb,
        ← hsu.tsum_add hsv, ← hsuT.tsum_add hsvT]
      refine (hsu.add hsv).tsum_le_tsum (fun x ↦ ?_) (hsuT.add hsvT)
      by_cases hx : x ∈ A
      · simp only [uTilde, vTilde, hx, ↓reduceIte]; linarith
      · simp only [uTilde, vTilde, hx, ↓reduceIte]
        have hc1 := (hd_conc x x.property).2 (hu0 x) (hv0 x) h1θ_pos.le hθ_pos.le (by ring)
        have hc2 := (hd_conc x x.property).2 (hu0 x) (hv0 x) hθ_pos.le h1θ_pos.le (by ring)
        simp only [smul_eq_mul] at hc1 hc2
        have hmul := mul_le_mul_of_nonneg_right (by linarith : d x (u x) + d x (v x) ≤
            d x ((1 - θ) * u x + θ * v x) + d x (θ * u x + (1 - θ) * v x)) (hπ.1 x x.property)
        linarith
    have hPuT_le : discreteProb s π d uTilde ≤ discreteProb s π d u := hu.2.1 huTK₁
    have hPvT_le : discreteProb s π d vTilde ≤ discreteProb s π d v := hv.2.1 hvTK₂
    have hPuT_max : IsMaxOn (discreteProb s π d) (budgetSimplex s K₁) uTilde :=
      fun g hg ↦ (hu.2.1 hg).trans (by linarith)
    have hPvT_max : IsMaxOn (discreteProb s π d) (budgetSimplex s K₂) vTilde :=
      fun g hg ↦ (hv.2.1 hg).trans (by linarith)
    obtain ⟨x₁, hx₁_pos⟩ : ∃ x₁ : s, 0 < Aᶜ.indicator (fun y ↦ v y - u y) x₁ := by
      by_contra hall; push Not at hall
      have hzero : Aᶜ.indicator (fun y ↦ v y - u y) = 0 := by
        ext x; refine le_antisymm (hall x) ?_
        by_cases hx : x ∈ Aᶜ
        · simp [hx, sub_nonneg.mpr (hAc_mem.mp hx)]
        · simp [hx]
      have hβ0 : β = 0 := by simp [β, hzero]
      linarith
    have hx₁_notA : x₁ ∉ A := fun hmem ↦ by simp [hmem] at hx₁_pos
    have hx₁_lt : u x₁ < v x₁ := by simp [hx₁_notA] at hx₁_pos; linarith
    have hG_sum_lt : tieBreakVal w u + tieBreakVal w v <
        tieBreakVal w uTilde + tieBreakVal w vTilde := by
      have hsu := summable_tieBreak_term hw_pos hw_sum hu0
      have hsv := summable_tieBreak_term hw_pos hw_sum hv0
      have hsuT := summable_tieBreak_term hw_pos hw_sum huT0
      have hsvT := summable_tieBreak_term hw_pos hw_sum hvT0
      rw [tieBreakVal, tieBreakVal, tieBreakVal, tieBreakVal,
        ← hsu.tsum_add hsv, ← hsuT.tsum_add hsvT]
      refine (hsu.add hsv).tsum_lt_tsum (i := x₁) (fun x ↦ ?_) ?_ (hsuT.add hsvT)
      · by_cases hx : x ∈ A
        · simp only [uTilde, vTilde, hx, ↓reduceIte]; linarith
        · simp only [uTilde, vTilde, hx, ↓reduceIte]
          have hc1 := strictConcaveOn_one_sub_exp.concaveOn.2
            (hu0 x) (hv0 x) h1θ_pos.le hθ_pos.le (by ring)
          have hc2 := strictConcaveOn_one_sub_exp.concaveOn.2
            (hu0 x) (hv0 x) hθ_pos.le h1θ_pos.le (by ring)
          simp only [smul_eq_mul] at hc1 hc2
          have hmul := mul_le_mul_of_nonneg_left (by linarith :
              (1 - Real.exp (-u x)) + (1 - Real.exp (-v x)) ≤
                (1 - Real.exp (-((1 - θ) * u x + θ * v x))) +
                  (1 - Real.exp (-(θ * u x + (1 - θ) * v x)))) (hw_pos x).le
          linarith
      · simp only [uTilde, vTilde, hx₁_notA, ↓reduceIte]
        have hsc1 := strictConcaveOn_one_sub_exp.2
          (hu0 x₁) (hv0 x₁) hx₁_lt.ne h1θ_pos hθ_pos (by ring)
        have hsc2 := strictConcaveOn_one_sub_exp.2
          (hu0 x₁) (hv0 x₁) hx₁_lt.ne hθ_pos h1θ_pos (by ring)
        simp only [smul_eq_mul] at hsc1 hsc2
        have hmul := mul_lt_mul_of_pos_left (by linarith :
            (1 - Real.exp (-u x₁)) + (1 - Real.exp (-v x₁)) <
              (1 - Real.exp (-((1 - θ) * u x₁ + θ * v x₁))) +
                (1 - Real.exp (-(θ * u x₁ + (1 - θ) * v x₁)))) (hw_pos x₁)
        linarith
    linarith [hu.2.2 uTilde huTK₁ hPuT_max, hv.2.2 vTilde hvTK₂ hPvT_max]

/-- Existence of a uniformly optimal dynamic search plan on a countable discrete space equipped
with counting measure `Measure.count` whenever `d x` is continuous, concave, and monotone on
`[0, ∞)` for every `x ∈ s` and `E` is nonnegative and monotone on `[0, ∞)`. -/
public theorem exists_uniformlyOptimalPlan_count {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}
    {E : ℝ → ℝ} (hπ : IsTargetDensityOn Measure.count s π) (hd : IsDetectionFunctionOn s d)
    (hd_cont : ∀ x ∈ s, ContinuousOn (d x) (Ici 0))
    (hd_conc : ∀ x ∈ s, ConcaveOn ℝ (Ici 0) (d x))
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hE_nonneg : ∀ t ≥ 0, 0 ≤ E t) (hE_mono : MonotoneOn E (Ici 0)) :
    ∃ φStar, IsUniformlyOptimalPlan Measure.count s π d E φStar := by
  classical
  have : Countable s := s.to_countable
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat s
  let w : s → ℝ := fun x ↦ ((1 : ℝ) / 2) ^ (ι x + 1)
  have hw_pos : ∀ x : s, 0 < w x := fun _ ↦ by positivity
  have hw_sum : Summable w :=
    ((summable_nat_add_iff 1).mpr summable_geometric_two).comp_injective hι
  have hex : ∀ K : ℝ, 0 ≤ K → ∃! fStar : s → ℝ, IsLexMaxDiscrete s π d w K fStar :=
    fun K hK ↦ exists_unique_lexMaxDiscrete hπ hd hd_cont hd_conc hw_pos hw_sum hK
  let fStar : ℝ → s → ℝ := fun K ↦ if hK : 0 ≤ K then (hex K hK).choose else 0
  have hfStar_spec : ∀ {K : ℝ} (hK : 0 ≤ K), IsLexMaxDiscrete s π d w K (fStar K) := fun hK ↦ by
    simp only [fStar, hK, ↓reduceDIte]; exact (hex _ hK).choose_spec.1
  have hfStar_uniq : ∀ {K : ℝ} (hK : 0 ≤ K) (g : s → ℝ),
      IsLexMaxDiscrete s π d w K g → g = fStar K := fun hK g hg ↦ by
    simp only [fStar, hK, ↓reduceDIte]; exact (hex _ hK).choose_spec.2 g hg
  let φStar : X → ℝ → ℝ := fun x t ↦ if hx : x ∈ s then fStar (E t) ⟨x, hx⟩ else 0
  refine ⟨φStar, ⟨⟨fun t ht ↦ ?_, fun x hx t₁ ht₁ t₂ ht₂ hle ↦ ?_⟩, fun t ht ↦ ?_⟩,
    fun φ hφ t ht ↦ ?_⟩
  · have hlex := hfStar_spec (hE_nonneg t ht)
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ by simp [φStar, hx], ?_⟩
    · simp only [φStar, hx, ↓reduceDIte]; exact (hlex.1.1 ⟨x, hx⟩ trivial).1
    · rw [integrableOn_count_iff]
      have heq : (fun x : s ↦ φStar x.val t) = fStar (E t) := by ext x; simp [φStar, x.property]
      exact heq ▸ summable_of_mem_budgetSimplex hlex.1
  · simp only [φStar, hx, ↓reduceDIte]
    exact lexMaxDiscrete_mono hπ hd hd_conc hw_pos hw_sum (hE_mono ht₁ ht₂ hle)
      (hfStar_spec (hE_nonneg t₁ ht₁)) (hfStar_spec (hE_nonneg t₂ ht₂))
      (hfStar_uniq (hE_nonneg t₁ ht₁)) ⟨x, hx⟩
  · rw [effortCost_count]
    have heq : (fun x : s ↦ φStar x.val t) = fStar (E t) := by ext x; simp [φStar, x.property]
    exact heq ▸ tsum_eq_of_isLexMaxDiscrete hπ hd hd_mono hw_pos hw_sum
      (hfStar_spec (hE_nonneg t ht))
  · have hlex := hfStar_spec (hE_nonneg t ht)
    have hφ_alloc := hφ.1.1 t ht
    have hφ_cost : ∑' x : s, φ x.val t = E t := by
      rw [← effortCost_count s (fun x ↦ φ x t)]; exact hφ.2 t ht
    have hφ_mem := mem_budgetSimplex_of_summable (fun x : s ↦ hφ_alloc.1 x.val x.property)
      (integrableOn_count_iff.mp hφ_alloc.2.2) hφ_cost.le
    rw [subjectiveDetectionProb_count, subjectiveDetectionProb_count]
    have heq : (fun x : s ↦ d x.val (φStar x.val t) * π x.val) =
        fun x : s ↦ d x.val (fStar (E t) x) * π x.val := by ext x; simp [φStar, x.property]
    exact heq ▸ hlex.2.1 hφ_mem

/-- Existence of a uniformly optimal dynamic search plan on a countable discrete space equipped
with counting measure `Measure.count` for any effort schedule `hE : IsEffortSchedule E`. -/
public theorem exists_uniformlyOptimalPlan_count_of_isEffortSchedule {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} {E : ℝ → ℝ} (hπ : IsTargetDensityOn Measure.count s π)
    (hd : IsDetectionFunctionOn s d) (hd_cont : ∀ x ∈ s, ContinuousOn (d x) (Ici 0))
    (hd_conc : ∀ x ∈ s, ConcaveOn ℝ (Ici 0) (d x))
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0)) (hE : IsEffortSchedule E) :
    ∃ φStar, IsUniformlyOptimalPlan Measure.count s π d E φStar :=
  exists_uniformlyOptimalPlan_count hπ hd hd_cont hd_conc hd_mono hE.1 hE.2.1

end DiscreteExistence

end Optimization.OptimalSearch
