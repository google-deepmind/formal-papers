module

public import PaperLib.Statistics.Survival.KaplanMeier.Basic
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.Algebra.BigOperators.ProdSubProd
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Breslow Approximation Bounds, Discrete Duhamel Identity, and Non-Vacuity Witnesses

Fleming–Harrington exponential domination and quantitative quadratic Breslow–Kaplan–Meier
approximation bounds, general discrete product-limit functionals (`discreteProd`,
`discreteProdLeft`), division-free and normalized Gill–Duhamel error decompositions specialized to
`kaplanMeier`, and concrete `[Nontrivial]` finite-sample separation witnesses.

## Main declarations

- `ProbabilityTheory.kaplanMeier_le_exp_neg_nelsonAalen`,
  `ProbabilityTheory.exp_neg_nelsonAalen_sub_kaplanMeier_nonneg`,
  `ProbabilityTheory.exp_neg_nelsonAalen_sub_kaplanMeier_le`,
  `ProbabilityTheory.abs_exp_neg_nelsonAalen_sub_kaplanMeier_le`: Fleming–Harrington exponential
  bound and quantitative quadratic Breslow–Kaplan–Meier approximation bound.
- `ProbabilityTheory.discreteProd`, `ProbabilityTheory.discreteProdLeft`,
  `ProbabilityTheory.discreteProd_eq_discreteProdLeft_mul_of_mem`,
  `ProbabilityTheory.discreteProd_eq_mul_prod_Ioc`, `ProbabilityTheory.kaplanMeier_eq_discreteProd`,
  `ProbabilityTheory.leftLim_kaplanMeier_eq_discreteProdLeft`: general discrete product-limit
  functionals and identification with `kaplanMeier` and `leftLim (kaplanMeier t δ)`.
- `ProbabilityTheory.discreteProd_sub_discreteProd`,
  `ProbabilityTheory.discreteProd_sub_discreteProd'`,
  `ProbabilityTheory.discreteProd_sub_div_discreteProd`,
  `ProbabilityTheory.discreteProd_sub_div_discreteProd'`,
  `ProbabilityTheory.kaplanMeier_sub_discreteProd_div`: division-free and normalized Gill–Duhamel
  discrete product-limit error decompositions.
- `ProbabilityTheory.exists_fin_two_kaplanMeier_censored_pos_and_strict_breslow`: concrete
  `Fin 2` separation and strict-Breslow witness.

## References

* Jürgen Rodenkirchen, Annika Hoyer, *Quantifying the Uncertainty of Uncertainty - Extending
  Greenwood's Formula to Variances*, arXiv:2406.07994 (2024) (source licensed under CC BY 4.0).
-/

public section

open Function

namespace ProbabilityTheory

/-! ### Fleming–Harrington exponential bound and quantitative Breslow–Kaplan–Meier bound -/

section BreslowBound

private lemma exp_neg_sub_one_sub_le_half_sq {p : ℝ} (hp : 0 ≤ p) :
    Real.exp (-p) - (1 - p) ≤ (1 / 2 : ℝ) * p ^ 2 := by
  let φ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s ^ 2 - Real.exp (-s) - s + 1
  have hderiv : ∀ s : ℝ, HasDerivAt φ ((1 / 2 : ℝ) * (2 * s ^ (2 - 1)) -
      Real.exp (-s) * -1 - 1 + 0) s := fun s ↦
    ((((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).sub (hasDerivAt_id s).neg.exp).sub
      (hasDerivAt_id s)).add (hasDerivAt_const s 1)
  have hmono : Monotone φ := monotone_of_deriv_nonneg
    (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ by
      rw [(hderiv s).deriv]
      linarith [Real.add_one_le_exp (-s)])
  have h0 : φ 0 ≤ φ p := hmono hp
  dsimp only [φ] at h0
  norm_num at h0
  linarith

/-- Fleming–Harrington inequality: the Kaplan–Meier product-limit survival estimator never exceeds
the Breslow exponential cumulative-hazard estimator `Real.exp (-nelsonAalen t δ x)`. -/
theorem kaplanMeier_le_exp_neg_nelsonAalen {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    kaplanMeier t δ x ≤ Real.exp (-nelsonAalen t δ x) := by
  rw [kaplanMeier_def, nelsonAalen_def, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀
    (fun u _ ↦ sub_nonneg.mpr (eventCountAt_div_atRiskCount_le_one t δ u))
    (fun u _ ↦ ?_)
  linarith [Real.add_one_le_exp (-((eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)))]

/-- Nonnegativity of `Real.exp (-nelsonAalen t δ x) - kaplanMeier t δ x`. -/
theorem exp_neg_nelsonAalen_sub_kaplanMeier_nonneg {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    0 ≤ Real.exp (-nelsonAalen t δ x) - kaplanMeier t δ x :=
  sub_nonneg.mpr (kaplanMeier_le_exp_neg_nelsonAalen t δ x)

/-- Quantitative Breslow–Kaplan–Meier quadratic approximation bound: for every finite sample `t`,
censoring indicator `δ`, and horizon `x`, the gap `exp (-nelsonAalen t δ x) - kaplanMeier t δ x`
is at most `(1 / 2) * ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x), (d(u) / Y(u)) ^ 2`. -/
theorem exp_neg_nelsonAalen_sub_kaplanMeier_le {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    Real.exp (-nelsonAalen t δ x) - kaplanMeier t δ x ≤
      (1 / 2 : ℝ) *
        ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
          ((eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)) ^ 2 := by
  let F := (eventTimeFinset t δ).filter (· ≤ x)
  let p : ℝ → ℝ := fun u ↦ (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)
  have hf_le : ∀ u ∈ F, |Real.exp (-p u)| ≤ (1 : ℝ) := fun u _ ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact eventCountAt_div_atRiskCount_nonneg t δ u
  have hg_le : ∀ u ∈ F, |1 - p u| ≤ (1 : ℝ) := fun u _ ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (eventCountAt_div_atRiskCount_le_one t δ u))]
    exact sub_le_self 1 (eventCountAt_div_atRiskCount_nonneg t δ u)
  have hprod := Finset.abs_prod_sub_prod_le F (C := (1 : ℝ)) zero_le_one hf_le hg_le
  rw [one_pow, one_mul] at hprod
  rw [kaplanMeier_def, nelsonAalen_def, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine (le_abs_self _).trans (hprod.trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hge : 0 ≤ Real.exp (-p u) - (1 - p u) := by
    linarith [Real.add_one_le_exp (-p u)]
  rw [abs_of_nonneg hge]
  exact exp_neg_sub_one_sub_le_half_sq (eventCountAt_div_atRiskCount_nonneg t δ u)

/-- Uniform `|·|` form of the Breslow–Kaplan–Meier quadratic approximation bound. -/
theorem abs_exp_neg_nelsonAalen_sub_kaplanMeier_le {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    |Real.exp (-nelsonAalen t δ x) - kaplanMeier t δ x| ≤
      (1 / 2 : ℝ) *
        ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
          ((eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)) ^ 2 := by
  rw [abs_of_nonneg (exp_neg_nelsonAalen_sub_kaplanMeier_nonneg t δ x)]
  exact exp_neg_nelsonAalen_sub_kaplanMeier_le t δ x

end BreslowBound

/-! ### Discrete Duhamel error decomposition -/

section DiscreteDuhamel

private lemma filter_le_eq_union_filter_Ioc (F : Finset ℝ) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    F.filter (· ≤ x₂) = F.filter (· ≤ x₁) ∪ F.filter (fun u ↦ x₁ < u ∧ u ≤ x₂) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_union]
  refine ⟨fun ⟨hu, hu₂⟩ ↦ ?_, ?_⟩
  · rcases le_or_gt u x₁ with hu₁ | hgt
    · exact Or.inl ⟨hu, hu₁⟩
    · exact Or.inr ⟨hu, hgt, hu₂⟩
  · rintro (⟨hu, hu₁⟩ | ⟨hu, _, hu₂⟩)
    · exact ⟨hu, hu₁.trans h⟩
    · exact ⟨hu, hu₂⟩

private lemma disjoint_filter_le_filter_Ioc (F : Finset ℝ) (x₁ x₂ : ℝ) :
    Disjoint (F.filter (· ≤ x₁)) (F.filter fun u ↦ x₁ < u ∧ u ≤ x₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  exact (Finset.mem_filter.mp hu₂).2.1.not_ge (Finset.mem_filter.mp hu₁).2

private lemma filter_le_eq_of_mem (F : Finset ℝ) {x : ℝ} (hx : x ∈ F) :
    F.filter (· ≤ x) = insert x (F.filter (· < x)) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hu, hle⟩ ↦ hle.eq_or_lt.imp id fun hlt ↦ ⟨hu, hlt⟩,
    by rintro (rfl | ⟨hu, hlt⟩) <;> [exact ⟨hx, le_rfl⟩; exact ⟨hu, hlt.le⟩]⟩

private lemma filter_le_eq_of_notMem (F : Finset ℝ) {x : ℝ} (hx : x ∉ F) :
    F.filter (· ≤ x) = F.filter (· < x) := by
  ext u
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hu, hle⟩ ↦ ⟨hu, hle.lt_of_ne ?_⟩, fun ⟨hu, hlt⟩ ↦ ⟨hu, hlt.le⟩⟩
  rintro rfl
  exact hx hu

/-- Right-closed discrete product-limit functional
$P_\alpha(x) = \prod_{v \in G \cap (-\infty, x]} (1 - \alpha(v))$ over a finite jump grid `G`. -/
noncomputable def discreteProd (G : Finset ℝ) (α : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∏ v ∈ G.filter (· ≤ x), (1 - α v)

/-- Definitional expansion of `discreteProd`. -/
theorem discreteProd_def (G : Finset ℝ) (α : ℝ → ℝ) (x : ℝ) :
    discreteProd G α x = ∏ v ∈ G.filter (· ≤ x), (1 - α v) := by rfl

/-- Over an empty jump grid, `discreteProd` evaluates to `1`. -/
@[simp, grind =]
theorem discreteProd_empty (α : ℝ → ℝ) (x : ℝ) : discreteProd ∅ α x = 1 := by
  simp [discreteProd_def]

/-- For the zero hazard function, `discreteProd` evaluates to `1`. -/
@[simp, grind =]
theorem discreteProd_zero (G : Finset ℝ) (x : ℝ) : discreteProd G 0 x = 1 := by
  simp [discreteProd_def]

/-- Strictly predictable left-open discrete product-limit functional
$P_\alpha(x-) = \prod_{v \in G \cap (-\infty, x)} (1 - \alpha(v))$ over a finite jump grid `G`. -/
noncomputable def discreteProdLeft (G : Finset ℝ) (α : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∏ v ∈ G.filter (· < x), (1 - α v)

/-- Definitional expansion of `discreteProdLeft`. -/
theorem discreteProdLeft_def (G : Finset ℝ) (α : ℝ → ℝ) (x : ℝ) :
    discreteProdLeft G α x = ∏ v ∈ G.filter (· < x), (1 - α v) := by rfl

/-- Over an empty jump grid, `discreteProdLeft` evaluates to `1`. -/
@[simp, grind =]
theorem discreteProdLeft_empty (α : ℝ → ℝ) (x : ℝ) : discreteProdLeft ∅ α x = 1 := by
  simp [discreteProdLeft_def]

/-- For the zero hazard function, `discreteProdLeft` evaluates to `1`. -/
@[simp, grind =]
theorem discreteProdLeft_zero (G : Finset ℝ) (x : ℝ) : discreteProdLeft G 0 x = 1 := by
  simp [discreteProdLeft_def]

/-- At any grid point `u ∈ G`, `discreteProd G α u = discreteProdLeft G α u * (1 - α u)`. -/
theorem discreteProd_eq_discreteProdLeft_mul_of_mem {G : Finset ℝ} {α : ℝ → ℝ} {u : ℝ}
    (hu : u ∈ G) :
    discreteProd G α u = discreteProdLeft G α u * (1 - α u) := by
  have hnot : u ∉ G.filter (· < u) := by simp
  rw [discreteProd_def, discreteProdLeft_def, filter_le_eq_of_mem G hu,
    Finset.prod_insert hnot, mul_comm]

/-- Outside the grid `G`, `discreteProd G α u = discreteProdLeft G α u`. -/
theorem discreteProd_eq_discreteProdLeft_of_notMem {G : Finset ℝ} {α : ℝ → ℝ} {u : ℝ}
    (hu : u ∉ G) :
    discreteProd G α u = discreteProdLeft G α u := by
  rw [discreteProd_def, discreteProdLeft_def, filter_le_eq_of_notMem G hu]

/-- Multiplicative step factorization of `discreteProd` across `(u, x]` for `u ≤ x`. -/
theorem discreteProd_eq_mul_prod_Ioc (G : Finset ℝ) (α : ℝ → ℝ) {u x : ℝ} (hux : u ≤ x) :
    discreteProd G α x =
      discreteProd G α u * ∏ w ∈ G.filter (fun w ↦ u < w ∧ w ≤ x), (1 - α w) := by
  rw [discreteProd_def, discreteProd_def, filter_le_eq_union_filter_Ioc G hux,
    Finset.prod_union (disjoint_filter_le_filter_Ioc G u x)]

/-- Expresses `kaplanMeier t δ x` as `discreteProd G` with empirical hazard `d(u) / Y(u)` over any
finite grid `G` containing `(eventTimeFinset t δ).filter (· ≤ x)`. -/
theorem kaplanMeier_eq_discreteProd {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) {G : Finset ℝ} {x : ℝ}
    (hG : (eventTimeFinset t δ).filter (· ≤ x) ⊆ G.filter (· ≤ x)) :
    kaplanMeier t δ x =
      discreteProd G (fun u ↦ (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)) x := by
  rw [kaplanMeier_def, discreteProd_def]
  refine Finset.prod_subset hG fun u huG hunot ↦ ?_
  have hux : u ≤ x := (Finset.mem_filter.mp huG).2
  have huD : u ∉ eventTimeFinset t δ := fun h ↦ hunot (Finset.mem_filter.mpr ⟨h, hux⟩)
  simp [eventCountAt_eq_zero_of_notMem_eventTimeFinset huD]

/-- Expresses `leftLim (kaplanMeier t δ) u` as `discreteProdLeft G` over any grid `G` containing
`(eventTimeFinset t δ).filter (· < u)`. -/
theorem leftLim_kaplanMeier_eq_discreteProdLeft {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) {G : Finset ℝ} {u : ℝ}
    (hG : (eventTimeFinset t δ).filter (· < u) ⊆ G.filter (· < u)) :
    leftLim (kaplanMeier t δ) u =
      discreteProdLeft G (fun v ↦ (eventCountAt t δ v : ℝ) / (atRiskCount t v : ℝ)) u := by
  rw [leftLim_kaplanMeier, discreteProdLeft_def]
  refine Finset.prod_subset hG fun v hvG hvnot ↦ ?_
  have hvu : v < u := (Finset.mem_filter.mp hvG).2
  have hvD : v ∉ eventTimeFinset t δ := fun h ↦ hvnot (Finset.mem_filter.mpr ⟨h, hvu⟩)
  simp [eventCountAt_eq_zero_of_notMem_eventTimeFinset hvD]

/-- Division-free prefix–suffix discrete Duhamel identity (`P_α(u-)` prefix form). -/
theorem discreteProd_sub_discreteProd (G : Finset ℝ) (α β : ℝ → ℝ) (x : ℝ) :
    discreteProd G α x - discreteProd G β x =
      -∑ u ∈ G.filter (· ≤ x),
        discreteProdLeft G α u * (α u - β u) *
          ∏ w ∈ G.filter (fun w ↦ u < w ∧ w ≤ x), (1 - β w) := by
  rw [discreteProd_def, discreteProd_def,
    Finset.prod_sub_prod_of_linearOrder (G.filter (· ≤ x)) (fun v ↦ 1 - α v) (fun v ↦ 1 - β v),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hux : u ≤ x := (Finset.mem_filter.mp hu).2
  have hpre : (G.filter (· ≤ x)).filter (· < u) = G.filter (· < u) := by
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hv, _⟩, hvu⟩ ↦ ⟨hv, hvu⟩, fun ⟨hv, hvu⟩ ↦ ⟨⟨hv, hvu.le.trans hux⟩, hvu⟩⟩
  have hsuf : (G.filter (· ≤ x)).filter (u < ·) = G.filter (fun w ↦ u < w ∧ w ≤ x) := by
    ext w
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hw, hwx⟩, huw⟩ ↦ ⟨hw, huw, hwx⟩, fun ⟨hw, huw, hwx⟩ ↦ ⟨⟨hw, hwx⟩, huw⟩⟩
  rw [hpre, hsuf, ← discreteProdLeft_def]
  ring

/-- Symmetric division-free discrete Duhamel identity (`P_β(u-)` prefix form). -/
theorem discreteProd_sub_discreteProd' (G : Finset ℝ) (α β : ℝ → ℝ) (x : ℝ) :
    discreteProd G α x - discreteProd G β x =
      ∑ u ∈ G.filter (· ≤ x),
        discreteProdLeft G β u * (β u - α u) *
          ∏ w ∈ G.filter (fun w ↦ u < w ∧ w ≤ x), (1 - α w) := by
  have h := discreteProd_sub_discreteProd G β α x
  linarith

/-- Nonvanishing of `discreteProd G α u` at any `u ∈ G.filter (· ≤ x)` when all factors
`1 - α v` (`v ∈ G.filter (· ≤ x)`) are nonzero. -/
theorem discreteProd_ne_zero_of_mem {G : Finset ℝ} {α : ℝ → ℝ} {u x : ℝ}
    (hu : u ∈ G.filter (· ≤ x)) (hα : ∀ v ∈ G.filter (· ≤ x), 1 - α v ≠ 0) :
    discreteProd G α u ≠ 0 := by
  have hux : u ≤ x := (Finset.mem_filter.mp hu).2
  rw [discreteProd_def, Finset.prod_ne_zero_iff]
  intro v hv
  obtain ⟨hvG, hvu⟩ := Finset.mem_filter.mp hv
  exact hα v (Finset.mem_filter.mpr ⟨hvG, hvu.trans hux⟩)

/-- Nonvanishing of `discreteProd G α x` when `1 - α u ≠ 0` for all `u ∈ G.filter (· ≤ x)`. -/
theorem discreteProd_ne_zero {G : Finset ℝ} {α : ℝ → ℝ} {x : ℝ}
    (hα : ∀ u ∈ G.filter (· ≤ x), 1 - α u ≠ 0) :
    discreteProd G α x ≠ 0 := by
  rw [discreteProd_def, Finset.prod_ne_zero_iff]
  exact hα

/-- Normalized Gill–Duhamel ratio identity for `(discreteProd G β x - discreteProd G α x)`
divided by `discreteProd G α x` whenever `∀ u ∈ G.filter (· ≤ x), 1 - α u ≠ 0`. -/
theorem discreteProd_sub_div_discreteProd {G : Finset ℝ} {α β : ℝ → ℝ} {x : ℝ}
    (hα : ∀ u ∈ G.filter (· ≤ x), 1 - α u ≠ 0) :
    (discreteProd G β x - discreteProd G α x) / discreteProd G α x =
      -∑ u ∈ G.filter (· ≤ x),
        (discreteProdLeft G β u / discreteProd G α u) * (β u - α u) := by
  have hnum : discreteProd G β x - discreteProd G α x =
      -∑ u ∈ G.filter (· ≤ x),
        discreteProdLeft G β u * (β u - α u) *
          ∏ w ∈ G.filter (fun w ↦ u < w ∧ w ≤ x), (1 - α w) := by
    have h := discreteProd_sub_discreteProd' G α β x
    linarith
  rw [hnum, neg_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hux : u ≤ x := (Finset.mem_filter.mp hu).2
  have hsuf_ne : (∏ w ∈ G.filter (fun w ↦ u < w ∧ w ≤ x), (1 - α w)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro w hw
    obtain ⟨hwG, _, hwx⟩ := Finset.mem_filter.mp hw
    exact hα w (Finset.mem_filter.mpr ⟨hwG, hwx⟩)
  rw [discreteProd_eq_mul_prod_Ioc G α hux, mul_div_mul_right _ _ hsuf_ne, mul_div_right_comm]

/-- Sign-flipped normalized Gill–Duhamel ratio identity for
`(discreteProd G α x - discreteProd G β x) / discreteProd G α x`. -/
theorem discreteProd_sub_div_discreteProd' {G : Finset ℝ} {α β : ℝ → ℝ} {x : ℝ}
    (hα : ∀ u ∈ G.filter (· ≤ x), 1 - α u ≠ 0) :
    (discreteProd G α x - discreteProd G β x) / discreteProd G α x =
      -∑ u ∈ G.filter (· ≤ x),
        (discreteProdLeft G β u / discreteProd G α u) * (α u - β u) := by
  have h := discreteProd_sub_div_discreteProd (β := β) hα
  have hneg : -(discreteProd G β x - discreteProd G α x) / discreteProd G α x =
      (discreteProd G α x - discreteProd G β x) / discreteProd G α x := by ring
  rw [← hneg, neg_div, h, neg_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- Specialization of the normalized Gill–Duhamel ratio identity to `kaplanMeier t δ x` against
any target discrete hazard `α` on a finite jump grid `G` containing the observed event times up to
`x`, permitting terminal ties `d(u_max) = Y(u_max)` where `kaplanMeier t δ x = 0`. -/
theorem kaplanMeier_sub_discreteProd_div {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) {G : Finset ℝ} {α : ℝ → ℝ} {x : ℝ}
    (hG : (eventTimeFinset t δ).filter (· ≤ x) ⊆ G.filter (· ≤ x))
    (hα : ∀ u ∈ G.filter (· ≤ x), 1 - α u ≠ 0) :
    (kaplanMeier t δ x - discreteProd G α x) / discreteProd G α x =
      -∑ u ∈ G.filter (· ≤ x),
        (leftLim (kaplanMeier t δ) u / discreteProd G α u) *
          ((eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ) - α u) := by
  rw [kaplanMeier_eq_discreteProd t δ hG, discreteProd_sub_div_discreteProd hα]
  congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hux : u ≤ x := (Finset.mem_filter.mp hu).2
  have hGu : (eventTimeFinset t δ).filter (· < u) ⊆ G.filter (· < u) := by
    intro v hv
    obtain ⟨hvD, hvu⟩ := Finset.mem_filter.mp hv
    have hvG : v ∈ G.filter (· ≤ x) := hG (Finset.mem_filter.mpr ⟨hvD, hvu.le.trans hux⟩)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvG).1, hvu⟩
  rw [leftLim_kaplanMeier_eq_discreteProdLeft t δ hGu]

end DiscreteDuhamel

/-! ### Concrete `[Nontrivial]` separation and non-vacuity witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 2`: on `t = ![1, 2]`, right-censoring the terminal
observation (`δ = ![true, false]`) keeps `kaplanMeier t δ 2 = 1 / 2 > 0`, whereas complete
observation (`δ = fun _ ↦ true`) drives `kaplanMeier t (fun _ ↦ true) 2 = 0`, while the
Fleming–Harrington inequality is strict at `x = 1`. -/
theorem exists_fin_two_kaplanMeier_censored_pos_and_strict_breslow :
    ∃ (t : Fin 2 → ℝ) (δ : Fin 2 → Bool),
      t 0 < t 1 ∧
      0 < kaplanMeier t δ (t 1) ∧
      kaplanMeier t (fun _ ↦ true) (t 1) = 0 ∧
      kaplanMeier t δ (t 0) < Real.exp (-nelsonAalen t δ (t 0)) := by
  let t : Fin 2 → ℝ := ![1, 2]
  let δ : Fin 2 → Bool := ![true, false]
  have hd : eventCountAt t δ 1 = 1 := by
    rw [eventCountAt_def]
    have hset : (Finset.univ.filter fun i : Fin 2 ↦ t i = 1 ∧ δ i = true) = {0} := by
      ext j; fin_cases j <;> simp [t, δ]
    simp [hset]
  have hY : atRiskCount t 1 = 2 := by
    rw [atRiskCount_def]
    have hset : (Finset.univ.filter fun i : Fin 2 ↦ (1 : ℝ) ≤ t i) = Finset.univ := by
      ext j; fin_cases j <;> simp [t]
    simp [hset]
  refine ⟨t, δ, by norm_num [t], ?_, ?_, ?_⟩
  · rw [kaplanMeier_pos_iff]
    intro u hu _
    obtain ⟨i, hδ, rfl⟩ := mem_eventTimeFinset_iff.mp hu
    fin_cases i
    · simp [t, hd, hY]
    · simp [δ] at hδ
  · have hmem : (2 : ℝ) ∈ (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ t 1) :=
      Finset.mem_filter.mpr ⟨mem_eventTimeFinset_iff.mpr ⟨1, rfl, by simp [t]⟩, by simp [t]⟩
    have hd2 : eventCountAt t (fun _ ↦ true) 2 = 1 := by
      rw [eventCountAt_true]
      have hset : (Finset.univ.filter fun i : Fin 2 ↦ t i = 2) = {1} := by
        ext j; fin_cases j <;> simp [t]
      simp [hset]
    have hY2 : atRiskCount t 2 = 1 := by
      rw [atRiskCount_def]
      have hset : (Finset.univ.filter fun i : Fin 2 ↦ (2 : ℝ) ≤ t i) = {1} := by
        ext j; fin_cases j <;> simp [t]
      simp [hset]
    rw [kaplanMeier_def]
    exact Finset.prod_eq_zero hmem (by simp [hd2, hY2])
  · have hF : (eventTimeFinset t δ).filter (· ≤ 1) = {1} := by
      ext u
      simp only [Finset.mem_filter, mem_eventTimeFinset_iff, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨i, hδ, rfl⟩, _⟩
        fin_cases i <;> simp [t, δ] at hδ ⊢
      · rintro rfl
        exact ⟨⟨0, by simp [δ], by simp [t]⟩, le_rfl⟩
    change kaplanMeier t δ 1 < Real.exp (-nelsonAalen t δ 1)
    rw [kaplanMeier_def, nelsonAalen_def, hF, Finset.prod_singleton, Finset.sum_singleton, hd, hY]
    norm_num
    linarith [Real.add_one_lt_exp (x := (-1 / 2 : ℝ)) (by norm_num)]

end Witnesses

end ProbabilityTheory
