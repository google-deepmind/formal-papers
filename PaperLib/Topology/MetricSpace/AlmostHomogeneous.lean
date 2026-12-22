module

public import PaperLib.Topology.MetricSpace.BiLipschitz
public import PaperLib.Topology.MetricSpace.Doubling
public import PaperLib.Topology.MetricSpace.SeparatedSet
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Almost Homogeneous Metric Spaces, Logarithmic Gauges, and Almost Bi-Lipschitz Maps

This module develops the quantitative metric geometry of open-ball covering numbers
(`Metric.openCoveringNumber`), logarithmic gauges (`Metric.logGauge`, `Metric.symLog`),
almost homogeneous pseudometric spaces (`Metric.IsAlmostHomogeneousWith`,
`Metric.IsAlmostHomogeneous`), open-ball $K$-doubling spaces (`Metric.IsOpenDoublingWith`),
and $\gamma$-almost bi-Lipschitz maps (`Metric.IsAlmostBiLipschitzWith`,
`Metric.IsAlmostBiLipschitz`).

It establishes the equivalence between homogeneous spaces ($\alpha = \beta = 0$) and doubling
spaces (`Metric.IsDoubling`), separability of almost homogeneous spaces, finite maximal
$\rho$-separated nets under uniform cardinality bounds, covering-to-packing estimates in almost
homogeneous spaces, Euclidean $L^2$/$L^\infty$ norm comparison, volume-packing and
$5^N$-doubling bounds in `EuclideanSpace ℝ (Fin N)`, quasi-monotonicity of the logarithmic gauge
ratio $t \mapsto t / \Lambda(t)^\gamma$ and the topological embedding property of almost
bi-Lipschitz maps, the necessary condition for almost bi-Lipschitz embeddability into
$\mathbb{R}^N$, and concrete positive and negative witnesses on $\mathbb{R}$ and
$\mathbb{N} \to_b \mathbb{R}$.

## Main declarations

* `Metric.openCoveringNumber`, `Metric.openCoveringNumber_eq_iInf_encard`,
  `Metric.openCoveringNumber_le_encard`, `Metric.openCoveringNumber_le_card_of_cover`,
  `Metric.exists_finset_ball_cover_of_openCoveringNumber_le`,
  `Metric.exists_finset_ball_cover_of_openCoveringNumber_le_ofReal`,
  `Metric.exists_finset_ball_cover_of_openCoveringNumber_lt_top`,
  `Metric.exists_set_encard_eq_openCoveringNumber`, `Metric.openCoveringNumber_pos_iff`,
  `Metric.openCoveringNumber_eq_zero`, `Metric.openCoveringNumber_le_encard_self`,
  `Metric.openCoveringNumber_le_card_of_finite`, `Metric.openCoveringNumber_union_le`,
  `Metric.openCoveringNumber_biUnion_le`, `Metric.openCoveringNumber_mono_set`,
  `Metric.openCoveringNumber_anti_radius`,
  `Metric.finset_card_le_openCoveringNumber_of_isSeparatedBy`: open-ball covering number API.
* `Metric.logGauge`, `Metric.one_le_logGauge`, `Metric.logGauge_mul_le`,
  `Metric.logGauge_div_three_le`, `Metric.continuousOn_logGauge`, `Metric.symLog`,
  `Metric.symLog_comparable_logGauge`: logarithmic gauge $\Lambda(t) = 1 + |\log t|$ and
  symmetric logarithm $\mathrm{slog}(t) = \log(t + t^{-1})$.
* `Metric.IsAlmostHomogeneousWith`, `Metric.IsAlmostHomogeneous`, `Metric.IsOpenDoublingWith`,
  `Metric.IsOpenDoublingWith.isDoubling`, `Metric.isDoubling_iff_exists_isOpenDoublingWith`:
  almost homogeneous and open-ball $K$-doubling predicates and bridges to `Metric.IsDoubling`.
* `Metric.IsAlmostBiLipschitzWith`, `Metric.IsAlmostBiLipschitz`,
  `Metric.IsAlmostBiLipschitzWith.lipschitzWith`, `Metric.IsAlmostBiLipschitzWith.injective`,
  `Metric.IsAlmostBiLipschitzWith.continuous`,
  `Metric.isAlmostBiLipschitz_zero_iff_exists_biLipschitzWith`: $\gamma$-almost bi-Lipschitz maps.
* `Metric.IsOpenDoublingWith.isAlmostHomogeneousWith`,
  `Metric.IsAlmostHomogeneousWith.isOpenDoublingWith_of_zero`,
  `Metric.isAlmostHomogeneous_zero_iff_isDoubling`,
  `Metric.IsAlmostHomogeneous.separableSpace`: doubling equivalence and separability.
* `Metric.isNet_of_maximal_isSeparatedBy`, `Metric.exists_finset_maximal_isSeparatedBy`,
  `Metric.exists_finset_maximal_isSeparatedBy_of_finset`,
  `Metric.IsAlmostHomogeneousWith.finset_card_le_of_isSeparatedBy`,
  `Metric.IsAlmostHomogeneousWith.finite_and_ncard_le_of_isSeparatedBy`: finite maximal nets and
  covering-to-packing estimates.
* `Metric.euclidean_norm_inf_le_two`, `Metric.euclidean_norm_two_le_sqrt_mul_inf`,
  `Metric.euclidean_packing_bound`, `Metric.euclidean_subtype_isOpenDoublingWith`: Euclidean
  norm comparison, volume packing, and $5^N$-doubling of arbitrary Euclidean subsets.
* `Metric.exists_logGauge_ratio_lower_bound`, `Metric.IsAlmostBiLipschitzWith.isEmbedding`,
  `Metric.IsAlmostBiLipschitzWith.homeomorphRange`,
  `Metric.isAlmostHomogeneousWith_of_isAlmostBiLipschitzWith_euclidean`,
  `Metric.isAlmostHomogeneous_of_isAlmostBiLipschitz_euclidean`: gauge quasi-monotonicity,
  topological embeddings, and necessary Euclidean embeddability condition.
* `Metric.isOpenDoublingWith_real`, `Metric.isAlmostHomogeneous_real`,
  `Metric.isAlmostBiLipschitz_id_real`,
  `Metric.not_isAlmostHomogeneous_boundedContinuousFunction_nat_real`,
  `Metric.not_isAlmostBiLipschitz_const_real`: concrete positive and negative witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Metric

/-! ### Open-Ball Covering Numbers and Logarithmic Gauges -/

section CoveringNumber

variable {X : Type*} [PseudoMetricSpace X]

/-- The open-ball covering number of a subset `A` of a pseudometric space `X` at radius `ρ`:
the infimum in `ℕ∞` of the cardinalities of finite sets `s : Finset X` whose open `ρ`-balls cover
`A` (equal to `⊤` when no finite cover exists). -/
@[expose]
noncomputable def openCoveringNumber (A : Set X) (ρ : ℝ) : ℕ∞ :=
  ⨅ (s : Finset X) (_ : A ⊆ ⋃ x ∈ s, ball x ρ), (s.card : ℕ∞)

lemma openCoveringNumber_def (A : Set X) (ρ : ℝ) :
    openCoveringNumber A ρ =
      ⨅ (s : Finset X) (_ : A ⊆ ⋃ x ∈ s, ball x ρ), (s.card : ℕ∞) :=
  rfl

@[simp, grind =]
lemma openCoveringNumber_empty (ρ : ℝ) : openCoveringNumber (∅ : Set X) ρ = 0 :=
  le_antisymm (iInf₂_le (∅ : Finset X) (by simp)) zero_le

/-- If the open `ρ`-balls centered at a finite set `s` cover `A`, then
`openCoveringNumber A ρ ≤ s.card`. -/
lemma openCoveringNumber_le_card_of_cover {A : Set X} {ρ : ℝ} {s : Finset X}
    (hcov : A ⊆ ⋃ x ∈ s, ball x ρ) : openCoveringNumber A ρ ≤ s.card :=
  iInf₂_le s hcov

/-- Equivalent formulation of `Metric.openCoveringNumber` as an infimum of `D.encard` over all
sets `D : Set X` whose open `ρ`-balls cover `A`. -/
theorem openCoveringNumber_eq_iInf_encard (A : Set X) (ρ : ℝ) :
    openCoveringNumber A ρ = ⨅ (D : Set X) (_ : A ⊆ ⋃ x ∈ D, ball x ρ), D.encard := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun D hD ↦ ?_
    by_cases hfin : D.Finite
    · refine (openCoveringNumber_le_card_of_cover ?_).trans_eq
        hfin.encard_eq_coe_toFinset_card.symm
      simpa [hfin.coe_toFinset] using hD
    · rw [Set.Infinite.encard_eq hfin]
      exact le_top
  · refine le_iInf₂ fun s hs ↦ ?_
    exact (iInf₂_le (s : Set X) (by simpa using hs)).trans_eq (Set.encard_coe_eq_coe_finsetCard s)

/-- Any open-ball `ρ`-cover `D : Set X` of `A` bounds `Metric.openCoveringNumber A ρ` by
`D.encard`. -/
lemma openCoveringNumber_le_encard {A D : Set X} {ρ : ℝ} (hD : A ⊆ ⋃ x ∈ D, ball x ρ) :
    openCoveringNumber A ρ ≤ D.encard :=
  (openCoveringNumber_eq_iInf_encard A ρ).symm ▸ iInf₂_le D hD

/-- If `openCoveringNumber A ρ ≤ n` for `n : ℕ`, then `A` is covered by at most `n` open
`ρ`-balls with centers in `X`. -/
theorem exists_finset_ball_cover_of_openCoveringNumber_le {A : Set X} {ρ : ℝ} {n : ℕ}
    (h : openCoveringNumber A ρ ≤ n) :
    ∃ s : Finset X, s.card ≤ n ∧ A ⊆ ⋃ x ∈ s, ball x ρ := by
  have hlt : openCoveringNumber A ρ < (n : ℕ∞) + 1 :=
    lt_of_le_of_lt h ((ENat.lt_add_one_iff (ENat.natCast_ne_top n)).mpr le_rfl)
  rw [openCoveringNumber_def] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨s, hcov, hcard⟩ := hlt
  exact ⟨s, Nat.cast_le.mp (Order.le_of_lt_add_one hcard), hcov⟩

/-- If `(openCoveringNumber A ρ : ℝ≥0∞) ≤ ENNReal.ofReal B` for a nonnegative real `B`, then `A`
is covered by a finite family `s` of open `ρ`-balls with `(s.card : ℝ) ≤ B`. -/
theorem exists_finset_ball_cover_of_openCoveringNumber_le_ofReal {A : Set X} {ρ B : ℝ}
    (hB : 0 ≤ B) (h : (openCoveringNumber A ρ : ℝ≥0∞) ≤ ENNReal.ofReal B) :
    ∃ s : Finset X, (s.card : ℝ) ≤ B ∧ A ⊆ ⋃ x ∈ s, ball x ρ := by
  have hlt_top : openCoveringNumber A ρ < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENat.toENNReal_top, top_le_iff] at h
    exact ENNReal.ofReal_ne_top h
  lift openCoveringNumber A ρ to ℕ using hlt_top.ne with n hn
  obtain ⟨s, hs_card, hs_cov⟩ :=
    exists_finset_ball_cover_of_openCoveringNumber_le (le_of_eq hn.symm)
  have hn_real : (n : ℝ) ≤ B :=
    (ENNReal.ofReal_le_ofReal_iff hB).mp (by simpa [ENNReal.ofReal_natCast] using h)
  exact ⟨s, (Nat.cast_le.mpr hs_card).trans hn_real, hs_cov⟩

/-- If `openCoveringNumber A ρ < ⊤`, then `A` admits a finite cover by open `ρ`-balls attaining
the covering number. -/
theorem exists_finset_ball_cover_of_openCoveringNumber_lt_top {A : Set X} {ρ : ℝ}
    (h : openCoveringNumber A ρ < ⊤) :
    ∃ s : Finset X, (s.card : ℕ∞) = openCoveringNumber A ρ ∧ A ⊆ ⋃ x ∈ s, ball x ρ := by
  lift openCoveringNumber A ρ to ℕ using h.ne with n hn
  obtain ⟨s, hs_card, hs_cov⟩ :=
    exists_finset_ball_cover_of_openCoveringNumber_le (le_of_eq hn.symm)
  exact ⟨s, le_antisymm (Nat.cast_le.mpr hs_card) (hn ▸ openCoveringNumber_le_card_of_cover hs_cov),
    hs_cov⟩

/-- If `openCoveringNumber A ρ ≠ ⊤`, there exists a finite open-ball `ρ`-cover `D : Set X` of `A`
achieving the exact infimum. -/
theorem exists_set_encard_eq_openCoveringNumber {A : Set X} {ρ : ℝ}
    (h : openCoveringNumber A ρ ≠ ⊤) :
    ∃ D : Set X, D.Finite ∧ (A ⊆ ⋃ x ∈ D, ball x ρ) ∧ D.encard = openCoveringNumber A ρ := by
  obtain ⟨s, hcard, hcov⟩ :=
    exists_finset_ball_cover_of_openCoveringNumber_lt_top (lt_top_iff_ne_top.mpr h)
  exact ⟨(s : Set X), s.finite_toSet, by simpa using hcov,
    (Set.encard_coe_eq_coe_finsetCard s).trans hcard⟩

/-- The open-ball covering number of `A` is positive if and only if `A` is nonempty. -/
theorem openCoveringNumber_pos_iff {A : Set X} {ρ : ℝ} :
    0 < openCoveringNumber A ρ ↔ A.Nonempty := by
  constructor
  · intro h
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at h
  · rintro ⟨x, hx⟩
    suffices (1 : ℕ∞) ≤ openCoveringNumber A ρ from lt_of_lt_of_le zero_lt_one this
    refine le_iInf₂ fun s hs ↦ ?_
    rcases mem_iUnion₂.mp (hs hx) with ⟨y, hy, _⟩
    exact Nat.cast_le.mpr (Finset.card_pos.mpr ⟨y, hy⟩)

/-- `openCoveringNumber A ρ = 0` if and only if `A = ∅`. -/
theorem openCoveringNumber_eq_zero {A : Set X} {ρ : ℝ} :
    openCoveringNumber A ρ = 0 ↔ A = ∅ := by
  rw [← not_ne_iff, ← pos_iff_ne_zero, openCoveringNumber_pos_iff, not_nonempty_iff_eq_empty]

/-- For `0 < ρ`, covering `A` by open `ρ`-balls centered at its own points gives
`openCoveringNumber A ρ ≤ A.encard`. -/
theorem openCoveringNumber_le_encard_self {ρ : ℝ} (hρ : 0 < ρ) (A : Set X) :
    openCoveringNumber A ρ ≤ A.encard :=
  openCoveringNumber_le_encard fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, mem_ball_self hρ⟩

/-- For a finite set `A` and `0 < ρ`, `openCoveringNumber A ρ ≤ hA.toFinset.card`. -/
theorem openCoveringNumber_le_card_of_finite {ρ : ℝ} (hρ : 0 < ρ) {A : Set X} (hA : A.Finite) :
    openCoveringNumber A ρ ≤ hA.toFinset.card :=
  (openCoveringNumber_le_encard_self hρ A).trans_eq hA.encard_eq_coe_toFinset_card

/-- Finite subadditivity of `Metric.openCoveringNumber` under binary union. -/
theorem openCoveringNumber_union_le (A B : Set X) (ρ : ℝ) :
    openCoveringNumber (A ∪ B) ρ ≤ openCoveringNumber A ρ + openCoveringNumber B ρ := by
  classical
  by_cases hA : openCoveringNumber A ρ = ⊤
  · simp [hA]
  by_cases hB : openCoveringNumber B ρ = ⊤
  · simp [hB]
  obtain ⟨s₁, hc₁, hs₁⟩ :=
    exists_finset_ball_cover_of_openCoveringNumber_lt_top (lt_top_iff_ne_top.mpr hA)
  obtain ⟨s₂, hc₂, hs₂⟩ :=
    exists_finset_ball_cover_of_openCoveringNumber_lt_top (lt_top_iff_ne_top.mpr hB)
  have hcov : A ∪ B ⊆ ⋃ x ∈ s₁ ∪ s₂, ball x ρ := by
    rintro x (hx | hx)
    · rcases mem_iUnion₂.mp (hs₁ hx) with ⟨y, hy, hxy⟩
      exact mem_iUnion₂.mpr ⟨y, Finset.mem_union_left s₂ hy, hxy⟩
    · rcases mem_iUnion₂.mp (hs₂ hx) with ⟨y, hy, hxy⟩
      exact mem_iUnion₂.mpr ⟨y, Finset.mem_union_right s₁ hy, hxy⟩
  refine (openCoveringNumber_le_card_of_cover hcov).trans ?_
  calc ((s₁ ∪ s₂).card : ℕ∞)
    _ ≤ ((s₁.card + s₂.card : ℕ) : ℕ∞) := Nat.cast_le.mpr (Finset.card_union_le s₁ s₂)
    _ = openCoveringNumber A ρ + openCoveringNumber B ρ := by rw [Nat.cast_add, hc₁, hc₂]

/-- Finite subadditivity of `Metric.openCoveringNumber` over a `Finset`. -/
theorem openCoveringNumber_biUnion_le {ι : Type*} (F : Finset ι) (S : ι → Set X) (ρ : ℝ) :
    openCoveringNumber (⋃ i ∈ F, S i) ρ ≤ ∑ i ∈ F, openCoveringNumber (S i) ρ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (openCoveringNumber_union_le _ _ ρ).trans (add_le_add le_rfl ih)

/-- Set monotonicity of `Metric.openCoveringNumber`. -/
@[gcongr]
lemma openCoveringNumber_mono_set {A B : Set X} {ρ : ℝ} (hAB : A ⊆ B) :
    openCoveringNumber A ρ ≤ openCoveringNumber B ρ :=
  le_iInf₂ fun _ hs ↦ openCoveringNumber_le_card_of_cover (hAB.trans hs)

/-- Radius antitonicity of `Metric.openCoveringNumber`. -/
lemma openCoveringNumber_anti_radius {A : Set X} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    openCoveringNumber A ρ₂ ≤ openCoveringNumber A ρ₁ :=
  le_iInf₂ fun _ hs ↦ openCoveringNumber_le_card_of_cover <|
    hs.trans (iUnion₂_mono fun _ _ ↦ ball_subset_ball hρ)

/-- Pigeonhole bound comparing separation and open-ball covering numbers: if a finite
`ρ`-separated set `T` is contained in `A` and `2 * r ≤ ρ`, then `T.card ≤ openCoveringNumber A r`.
-/
theorem finset_card_le_openCoveringNumber_of_isSeparatedBy {A : Set X} {T : Finset X} {ρ r : ℝ}
    (hTA : (T : Set X) ⊆ A) (hsep : IsSeparatedBy ρ (T : Set X)) (hr : 2 * r ≤ ρ) :
    (T.card : ℕ∞) ≤ openCoveringNumber A r := by
  refine le_iInf₂ fun s hs ↦ ?_
  have hmem : ∀ u : T, ∃ c : s, (u : X) ∈ ball (c : X) r := fun u ↦ by
    rcases mem_iUnion₂.mp (hs (hTA u.property)) with ⟨c, hc, huc⟩
    exact ⟨⟨c, hc⟩, huc⟩
  choose f hf using hmem
  have hinj : Function.Injective f := fun u₁ u₂ hfeq ↦ Subtype.ext <|
    hsep.eq_of_mem_ball u₁.property u₂.property (mem_ball_comm.mp (hf u₁))
        (hfeq ▸ mem_ball_comm.mp (hf u₂)) hr
  exact Nat.cast_le.mpr (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj)

end CoveringNumber

section LogGauge

/-- The logarithmic gauge $\Lambda(t) = 1 + |\log t|$ on `ℝ`. -/
@[expose]
noncomputable def logGauge (t : ℝ) : ℝ :=
  1 + |Real.log t|

lemma logGauge_def (t : ℝ) : logGauge t = 1 + |Real.log t| := rfl

/-- The logarithmic gauge is everywhere at least `1`. -/
lemma one_le_logGauge (t : ℝ) : 1 ≤ logGauge t := by
  rw [logGauge_def]; linarith [abs_nonneg (Real.log t)]

/-- The logarithmic gauge is strictly positive everywhere. -/
lemma logGauge_pos (t : ℝ) : 0 < logGauge t :=
  zero_lt_one.trans_le (one_le_logGauge t)

@[simp, grind =]
lemma logGauge_one : logGauge 1 = 1 := by simp [logGauge_def]

@[simp, grind =]
lemma logGauge_inv (t : ℝ) : logGauge t⁻¹ = logGauge t := by simp [logGauge_def, Real.log_inv]

/-- Submultiplicative bound for `Metric.logGauge` on positive reals:
`logGauge (a * b) ≤ (1 + |Real.log b|) * logGauge a`. -/
lemma logGauge_mul_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logGauge (a * b) ≤ (1 + |Real.log b|) * logGauge a := by
  rw [logGauge_def, logGauge_def, Real.log_mul ha.ne' hb.ne']
  have habs : |Real.log a + Real.log b| ≤ |Real.log a| + |Real.log b| := abs_add_le _ _
  have hprod : 0 ≤ |Real.log a| * |Real.log b| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith

/-- Rescaling bound for `Metric.logGauge` at factor `1 / 3`:
`logGauge (r / 3) ≤ (1 + Real.log 3) * logGauge r` for `0 < r`. -/
lemma logGauge_div_three_le {r : ℝ} (hr : 0 < r) :
    logGauge (r / 3) ≤ (1 + Real.log 3) * logGauge r := by
  have hmul := logGauge_mul_le hr (by positivity : (0 : ℝ) < 3⁻¹)
  rw [Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by norm_num))] at hmul
  simpa [div_eq_mul_inv] using hmul

/-- Continuity of `Metric.logGauge` on the positive half-line `(0, ∞)`. -/
lemma continuousOn_logGauge : ContinuousOn logGauge (Ioi (0 : ℝ)) :=
  continuousOn_const.add (Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt ht).abs

/-- The symmetric logarithm $\mathrm{slog}(t) = \log(t + t^{-1})$ on `ℝ`. -/
@[expose]
noncomputable def symLog (t : ℝ) : ℝ :=
  Real.log (t + t⁻¹)

lemma symLog_def (t : ℝ) : symLog t = Real.log (t + t⁻¹) := rfl

/-- Two-sided comparability between `Metric.symLog` and `Metric.logGauge` on `(0, ∞)`:
`(Real.log 2 / (1 + Real.log 2)) * logGauge t ≤ symLog t` and `symLog t ≤ logGauge t`. -/
theorem symLog_comparable_logGauge {t : ℝ} (ht : 0 < t) :
    (Real.log 2 / (1 + Real.log 2)) * logGauge t ≤ symLog t ∧ symLog t ≤ logGauge t := by
  set a : ℝ := |Real.log t|
  have hsum_eq : t + t⁻¹ = Real.exp a + Real.exp (-a) := by
    rcases le_total 0 (Real.log t) with h | h
    · rw [show a = Real.log t from abs_of_nonneg h, Real.exp_log ht, Real.exp_neg, Real.exp_log ht]
    · rw [show a = -Real.log t from abs_of_nonpos h, neg_neg, Real.exp_neg, Real.exp_log ht,
        add_comm]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    calc Real.log 2 ≤ Real.log (Real.exp 1) :=
        Real.log_le_log zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
      _ = 1 := Real.log_exp 1
  have ha_le : a ≤ symLog t := by
    rw [symLog_def, hsum_eq]
    calc a = Real.log (Real.exp a) := (Real.log_exp a).symm
      _ ≤ Real.log (Real.exp a + Real.exp (-a)) :=
        Real.log_le_log (Real.exp_pos a) (by linarith [Real.exp_pos (-a)])
  have hlog2_le : Real.log 2 ≤ symLog t := by
    rw [symLog_def]
    refine Real.log_le_log zero_lt_two (le_of_mul_le_mul_left ?_ ht)
    have hmul : t * (t + t⁻¹) = t ^ 2 + 1 := by field_simp [ht.ne']
    nlinarith [sq_nonneg (t - 1)]
  constructor
  · rw [logGauge_def, div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + Real.log 2)]
    rcases le_total a (Real.log 2) with h | h <;> nlinarith
  · rw [symLog_def, hsum_eq, logGauge_def]
    have hle2 : Real.exp a + Real.exp (-a) ≤ 2 * Real.exp a := by
      have ha0 : 0 ≤ a := abs_nonneg _
      have : Real.exp (-a) ≤ Real.exp a := Real.exp_le_exp.mpr (by linarith)
      linarith
    calc Real.log (Real.exp a + Real.exp (-a))
      _ ≤ Real.log (2 * Real.exp a) := Real.log_le_log (by positivity) hle2
      _ = Real.log 2 + a := by rw [Real.log_mul two_ne_zero (Real.exp_pos a).ne', Real.log_exp]
      _ ≤ 1 + a := by linarith

end LogGauge

/-! ### Almost Homogeneous, Open-Ball Doubling, and Almost Bi-Lipschitz Predicates -/

section HomogeneityPredicates

/-- A pseudometric space `X` is *`(M, s, α, β)`-almost homogeneous* if `1 ≤ M`, `0 ≤ s, α, β`,
and for every center `x : X` and radii `0 < ρ < R`,
`openCoveringNumber (ball x R) ρ ≤ M * (R / ρ) ^ s * logGauge R ^ α * logGauge ρ ^ β`. -/
@[expose]
def IsAlmostHomogeneousWith (M s α β : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  1 ≤ M ∧ 0 ≤ s ∧ 0 ≤ α ∧ 0 ≤ β ∧
    ∀ (x : X) {ρ R : ℝ}, 0 < ρ → ρ < R →
      (openCoveringNumber (ball x R) ρ : ℝ≥0∞) ≤
        ENNReal.ofReal (M * (R / ρ) ^ s * logGauge R ^ α * logGauge ρ ^ β)

lemma isAlmostHomogeneousWith_def (M s α β : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsAlmostHomogeneousWith M s α β X =
      (1 ≤ M ∧ 0 ≤ s ∧ 0 ≤ α ∧ 0 ≤ β ∧
        ∀ (x : X) {ρ R : ℝ}, 0 < ρ → ρ < R →
          (openCoveringNumber (ball x R) ρ : ℝ≥0∞) ≤
            ENNReal.ofReal (M * (R / ρ) ^ s * logGauge R ^ α * logGauge ρ ^ β)) :=
  rfl

/-- A pseudometric space `X` is *almost homogeneous* if it is `(M, s, α, β)`-almost homogeneous
for some real parameters `M, s, α, β`. -/
@[expose]
def IsAlmostHomogeneous (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ M s α β : ℝ, IsAlmostHomogeneousWith M s α β X

lemma isAlmostHomogeneous_def (X : Type*) [PseudoMetricSpace X] :
    IsAlmostHomogeneous X = ∃ M s α β : ℝ, IsAlmostHomogeneousWith M s α β X :=
  rfl

/-- A pseudometric space `X` is *open-ball `K`-doubling* (`1 ≤ K`) if every open ball `ball x R`
of positive radius `R > 0` has open-ball covering number at radius `R / 2` bounded by `K`. -/
@[expose]
def IsOpenDoublingWith (K : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  1 ≤ K ∧ ∀ (x : X) {R : ℝ}, 0 < R →
    (openCoveringNumber (ball x R) (R / 2) : ℝ≥0∞) ≤ ENNReal.ofReal K

lemma isOpenDoublingWith_def (K : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsOpenDoublingWith K X =
      (1 ≤ K ∧ ∀ (x : X) {R : ℝ}, 0 < R →
        (openCoveringNumber (ball x R) (R / 2) : ℝ≥0∞) ≤ ENNReal.ofReal K) :=
  rfl

variable {X : Type*} [PseudoMetricSpace X]

@[simp, grind =]
lemma isAlmostHomogeneousWith_iff {M s α β : ℝ} :
    IsAlmostHomogeneousWith M s α β X ↔
      1 ≤ M ∧ 0 ≤ s ∧ 0 ≤ α ∧ 0 ≤ β ∧
        ∀ (x : X) {ρ R : ℝ}, 0 < ρ → ρ < R →
          (openCoveringNumber (ball x R) ρ : ℝ≥0∞) ≤
            ENNReal.ofReal (M * (R / ρ) ^ s * logGauge R ^ α * logGauge ρ ^ β) :=
  Iff.rfl

@[grind =]
lemma isAlmostHomogeneous_iff :
    IsAlmostHomogeneous X ↔ ∃ M s α β : ℝ, IsAlmostHomogeneousWith M s α β X :=
  Iff.rfl

@[simp, grind =]
lemma isOpenDoublingWith_iff {K : ℝ} :
    IsOpenDoublingWith K X ↔
      1 ≤ K ∧ ∀ (x : X) {R : ℝ}, 0 < R →
        (openCoveringNumber (ball x R) (R / 2) : ℝ≥0∞) ≤ ENNReal.ofReal K :=
  Iff.rfl

/-- Parameter monotonicity of `Metric.IsAlmostHomogeneousWith`. -/
theorem IsAlmostHomogeneousWith.mono {M M' s s' α α' β β' : ℝ}
    (h : IsAlmostHomogeneousWith M s α β X) (hM : M ≤ M') (hs : s ≤ s') (hα : α ≤ α')
    (hβ : β ≤ β') : IsAlmostHomogeneousWith M' s' α' β' X := by
  rcases h with ⟨hM1, hs0, hα0, hβ0, hcov⟩
  refine ⟨hM1.trans hM, hs0.trans hs, hα0.trans hα, hβ0.trans hβ, fun x {ρ R} hρ hρR ↦ ?_⟩
  refine (hcov x hρ hρR).trans (ENNReal.ofReal_le_ofReal ?_)
  have hM'0 : 0 ≤ M' := by linarith
  have hRρ : 0 ≤ R / ρ := div_nonneg (hρ.trans hρR).le hρ.le
  have h1 : M * (R / ρ) ^ s ≤ M' * (R / ρ) ^ s' := mul_le_mul hM
    (Real.rpow_le_rpow_of_exponent_le ((one_le_div hρ).mpr hρR.le) hs)
    (Real.rpow_nonneg hRρ s) hM'0
  have h2 : M * (R / ρ) ^ s * logGauge R ^ α ≤ M' * (R / ρ) ^ s' * logGauge R ^ α' :=
    mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le (one_le_logGauge R) hα)
      (Real.rpow_nonneg (logGauge_pos R).le α) (mul_nonneg hM'0 (Real.rpow_nonneg hRρ s'))
  exact mul_le_mul h2 (Real.rpow_le_rpow_of_exponent_le (one_le_logGauge ρ) hβ)
    (Real.rpow_nonneg (logGauge_pos ρ).le β)
    (mul_nonneg (mul_nonneg hM'0 (Real.rpow_nonneg hRρ s'))
      (Real.rpow_nonneg (logGauge_pos R).le α'))

/-- Extracts the open-ball covering number bound from `Metric.IsAlmostHomogeneousWith`. -/
lemma IsAlmostHomogeneousWith.openCoveringNumber_le {M s α β : ℝ}
    (h : IsAlmostHomogeneousWith M s α β X) (x : X) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    (openCoveringNumber (ball x R) ρ : ℝ≥0∞) ≤
      ENNReal.ofReal (M * (R / ρ) ^ s * logGauge R ^ α * logGauge ρ ^ β) :=
  h.2.2.2.2 x hρ hρR

/-- In an `(M, s, α, β)`-almost homogeneous space, every open ball `ball x R` has finite open-ball
covering number at every smaller positive scale `0 < ρ < R`. -/
lemma IsAlmostHomogeneousWith.openCoveringNumber_lt_top {M s α β : ℝ}
    (h : IsAlmostHomogeneousWith M s α β X) (x : X) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    openCoveringNumber (ball x R) ρ < ⊤ := by
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have hle := h.openCoveringNumber_le x hρ hρR
  rw [htop, ENat.toENNReal_top, top_le_iff] at hle
  exact ENNReal.ofReal_ne_top hle

/-- Monotonicity of `Metric.IsOpenDoublingWith` in the doubling constant `K`. -/
lemma IsOpenDoublingWith.mono {K K' : ℝ} (h : IsOpenDoublingWith K X) (hKK' : K ≤ K') :
    IsOpenDoublingWith K' X :=
  ⟨h.1.trans hKK', fun x {_} hR ↦ (h.2 x hR).trans (ENNReal.ofReal_le_ofReal hKK')⟩

/-- Every open-ball `K`-doubling pseudometric space is doubling in the sense of `Metric.IsDoubling`.
-/
theorem IsOpenDoublingWith.isDoubling {K : ℝ} (h : IsOpenDoublingWith K X) : IsDoubling X := by
  refine isDoubling_iff_exists_ball_cover.mpr ⟨⌊K⌋₊, fun x {r} hr ↦ ?_⟩
  obtain ⟨s, hs_card, hs_cov⟩ :=
    exists_finset_ball_cover_of_openCoveringNumber_le_ofReal (zero_le_one.trans h.1) (h.2 x hr)
  exact ⟨s, Nat.le_floor hs_card, hs_cov⟩

/-- A pseudometric space `X` satisfies `Metric.IsDoubling` if and only if it is open-ball
`K`-doubling for some real constant `K ≥ 1`. -/
theorem isDoubling_iff_exists_isOpenDoublingWith :
    IsDoubling X ↔ ∃ K : ℝ, IsOpenDoublingWith K X := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hK⟩ ↦ hK.isDoubling⟩
  obtain ⟨M, hM⟩ := isDoubling_iff_exists_ball_cover.mp h
  refine ⟨max (M : ℝ) 1, le_max_right _ _, fun x {R} hR ↦ ?_⟩
  obtain ⟨s, hs_card, hs_cov⟩ := hM x hR
  calc (openCoveringNumber (ball x R) (R / 2) : ℝ≥0∞)
    _ ≤ (s.card : ℝ≥0∞) := by exact_mod_cast openCoveringNumber_le_card_of_cover hs_cov
    _ = ENNReal.ofReal (s.card : ℝ) := by rw [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (max (M : ℝ) 1) :=
      ENNReal.ofReal_le_ofReal ((Nat.cast_le.mpr hs_card).trans (le_max_left _ _))

end HomogeneityPredicates

section AlmostBiLipschitz

variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]

/-- A map `F : X → Y` from a metric space `X` to a pseudometric space `Y` is
*`(γ, c, C)`-almost bi-Lipschitz* if `0 ≤ γ`, `0 < c`, `0 < C`, and for all `x ≠ y`,
`c * (dist x y / logGauge (dist x y) ^ γ) ≤ dist (F x) (F y) ≤ C * dist x y`. -/
@[expose]
def IsAlmostBiLipschitzWith (γ c C : ℝ) (F : X → Y) : Prop :=
  0 ≤ γ ∧ 0 < c ∧ 0 < C ∧
    ∀ x y : X, x ≠ y →
      c * (dist x y / logGauge (dist x y) ^ γ) ≤ dist (F x) (F y) ∧
        dist (F x) (F y) ≤ C * dist x y

lemma isAlmostBiLipschitzWith_def (γ c C : ℝ) (F : X → Y) :
    IsAlmostBiLipschitzWith γ c C F =
      (0 ≤ γ ∧ 0 < c ∧ 0 < C ∧
        ∀ x y : X, x ≠ y →
          c * (dist x y / logGauge (dist x y) ^ γ) ≤ dist (F x) (F y) ∧
            dist (F x) (F y) ≤ C * dist x y) :=
  rfl

@[simp, grind =]
lemma isAlmostBiLipschitzWith_iff {γ c C : ℝ} {F : X → Y} :
    IsAlmostBiLipschitzWith γ c C F ↔
      0 ≤ γ ∧ 0 < c ∧ 0 < C ∧
        ∀ x y : X, x ≠ y →
          c * (dist x y / logGauge (dist x y) ^ γ) ≤ dist (F x) (F y) ∧
            dist (F x) (F y) ≤ C * dist x y :=
  Iff.rfl

/-- A map `F : X → Y` is *`γ`-almost bi-Lipschitz* if it is `(γ, c, C)`-almost bi-Lipschitz for
some positive real constants `c, C > 0`. -/
@[expose]
def IsAlmostBiLipschitz (γ : ℝ) (F : X → Y) : Prop :=
  ∃ c C : ℝ, IsAlmostBiLipschitzWith γ c C F

lemma isAlmostBiLipschitz_def (γ : ℝ) (F : X → Y) :
    IsAlmostBiLipschitz γ F = ∃ c C : ℝ, IsAlmostBiLipschitzWith γ c C F :=
  rfl

@[grind =]
lemma isAlmostBiLipschitz_iff {γ : ℝ} {F : X → Y} :
    IsAlmostBiLipschitz γ F ↔ ∃ c C : ℝ, IsAlmostBiLipschitzWith γ c C F :=
  Iff.rfl

/-- Every `(γ, c, C)`-almost bi-Lipschitz map is `Real.toNNReal C`-Lipschitz. -/
theorem IsAlmostBiLipschitzWith.lipschitzWith {γ c C : ℝ} {F : X → Y}
    (hF : IsAlmostBiLipschitzWith γ c C F) : LipschitzWith (Real.toNNReal C) F := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  rw [Real.coe_toNNReal C hF.2.2.1.le]
  by_cases hxy : x = y
  · simp [hxy]
  · exact (hF.2.2.2 x y hxy).2

/-- Every `(γ, c, C)`-almost bi-Lipschitz map from a metric space is injective. -/
theorem IsAlmostBiLipschitzWith.injective {γ c C : ℝ} {F : X → Y}
    (hF : IsAlmostBiLipschitzWith γ c C F) : Function.Injective F := by
  intro x y hxy
  by_contra hne
  have hlo := (hF.2.2.2 x y hne).1
  rw [hxy, dist_self] at hlo
  have hpos : 0 < c * (dist x y / logGauge (dist x y) ^ γ) :=
    mul_pos hF.2.1 (div_pos (dist_pos.mpr hne) (Real.rpow_pos_of_pos (logGauge_pos _) γ))
  linarith

/-- Every `(γ, c, C)`-almost bi-Lipschitz map is continuous. -/
theorem IsAlmostBiLipschitzWith.continuous {γ c C : ℝ} {F : X → Y}
    (hF : IsAlmostBiLipschitzWith γ c C F) : Continuous F :=
  hF.lipschitzWith.continuous

/-- At exponent `γ = 0`, `Metric.IsAlmostBiLipschitz 0 F` is equivalent to the existence of
`K₁, K₂ : ℝ≥0` such that `BiLipschitzWith K₁ K₂ F`. -/
theorem isAlmostBiLipschitz_zero_iff_exists_biLipschitzWith {F : X → Y} :
    IsAlmostBiLipschitz 0 F ↔ ∃ K₁ K₂ : ℝ≥0, BiLipschitzWith K₁ K₂ F := by
  constructor
  · rintro ⟨c, C, -, hc, hC, hbound⟩
    refine ⟨Real.toNNReal c⁻¹, Real.toNNReal C, biLipschitzWith_iff_dist.mpr fun x y ↦ ?_⟩
    rw [Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc.le), Real.coe_toNNReal C hC.le]
    by_cases hxy : x = y
    · simp [hxy]
    · obtain ⟨hlo, hhi⟩ := hbound x y hxy
      rw [Real.rpow_zero, div_one] at hlo
      exact ⟨(le_inv_mul_iff₀ hc).mpr hlo, hhi⟩
  · rintro ⟨K₁, K₂, hBL⟩
    have hBL' := hBL.mono (le_max_left K₁ 1) (le_max_left K₂ 1)
    have hK₁ : (0 : ℝ) < (max K₁ 1 : ℝ≥0) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_right K₁ 1)
    have hK₂ : (0 : ℝ) < (max K₂ 1 : ℝ≥0) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_right K₂ 1)
    refine ⟨((max K₁ 1 : ℝ≥0) : ℝ)⁻¹, ((max K₂ 1 : ℝ≥0) : ℝ), le_rfl, inv_pos.mpr hK₁, hK₂,
      fun x y _ ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := biLipschitzWith_iff_dist.mp hBL' x y
    rw [Real.rpow_zero, div_one]
    exact ⟨(inv_mul_le_iff₀ hK₁).mpr hlo, hhi⟩

end AlmostBiLipschitz

/-! ### Basic Propositions on Almost Homogeneity, Doubling, and Separability -/

section BasicPropositions

variable {X : Type*} [PseudoMetricSpace X]

/-- Iterated open-ball doubling cover of cardinality at most `K ^ j` at scale `R / 2 ^ j`. -/
private lemma IsOpenDoublingWith.exists_finset_ball_cover_pow {K : ℝ} (h : IsOpenDoublingWith K X)
    (j : ℕ) (x : X) {R : ℝ} (hR : 0 < R) :
    ∃ s : Finset X, (s.card : ℝ) ≤ K ^ j ∧ ball x R ⊆ ⋃ y ∈ s, ball y (R / 2 ^ j) := by
  induction j with
  | zero => exact ⟨{x}, by simp, by simp⟩
  | succ j ih =>
    classical
    obtain ⟨s, hs_card, hs_cov⟩ := ih
    have hK0 : 0 ≤ K := zero_le_one.trans h.1
    choose t ht_card ht_cov using fun y : X ↦
      exists_finset_ball_cover_of_openCoveringNumber_le_ofReal hK0
        (h.2 y (by positivity : 0 < R / 2 ^ j))
    refine ⟨s.biUnion t, ?_, fun z hz ↦ ?_⟩
    · calc ((s.biUnion t).card : ℝ)
        _ ≤ (∑ y ∈ s, (t y).card : ℕ) := Nat.cast_le.mpr Finset.card_biUnion_le
        _ = ∑ y ∈ s, ((t y).card : ℝ) := by push_cast; rfl
        _ ≤ ∑ _y ∈ s, K := Finset.sum_le_sum fun y _ ↦ ht_card y
        _ = (s.card : ℝ) * K := by simp
        _ ≤ K ^ j * K := mul_le_mul_of_nonneg_right hs_card hK0
        _ = K ^ (j + 1) := (pow_succ K j).symm
    · rcases mem_iUnion₂.mp (hs_cov hz) with ⟨y, hy, hzy⟩
      rcases mem_iUnion₂.mp (ht_cov y hzy) with ⟨w, hw, hzw⟩
      rw [div_div, ← pow_succ] at hzw
      exact mem_iUnion₂.mpr ⟨w, Finset.mem_biUnion.mpr ⟨y, hy, hw⟩, hzw⟩

/-- Every open-ball `K`-doubling pseudometric space is `(K, logb 2 K, 0, 0)`-almost homogeneous. -/
theorem IsOpenDoublingWith.isAlmostHomogeneousWith {K : ℝ} (h : IsOpenDoublingWith K X) :
    IsAlmostHomogeneousWith K (Real.logb 2 K) 0 0 X := by
  have hKpos : 0 < K := zero_lt_one.trans_le h.1
  refine ⟨h.1, Real.logb_nonneg one_lt_two h.1, le_rfl, le_rfl, fun x {ρ R} hρ hρR ↦ ?_⟩
  have hratio_gt : 1 < R / ρ := (one_lt_div hρ).mpr hρR
  have hratio_pos : 0 < R / ρ := zero_lt_one.trans hratio_gt
  have hlog_nn : 0 ≤ Real.logb 2 (R / ρ) := Real.logb_nonneg one_lt_two hratio_gt.le
  let j : ℕ := ⌈Real.logb 2 (R / ρ)⌉₊
  have hrad : R / (2 : ℝ) ^ j ≤ ρ := by
    have h2j : R / ρ ≤ (2 : ℝ) ^ j := by
      calc R / ρ = (2 : ℝ) ^ Real.logb 2 (R / ρ) :=
          (Real.rpow_logb zero_lt_two (by norm_num) hratio_pos).symm
        _ ≤ (2 : ℝ) ^ (j : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = (2 : ℝ) ^ j := Real.rpow_natCast 2 j
    exact (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀ hρ).mp h2j |>.trans_eq (mul_comm _ _))
  obtain ⟨s, hs_card, hs_cov⟩ := h.exists_finset_ball_cover_pow j x (hρ.trans hρR)
  have hcov_ρ : ball x R ⊆ ⋃ y ∈ s, ball y ρ :=
    hs_cov.trans (iUnion₂_mono fun _ _ ↦ ball_subset_ball hrad)
  have hKpow : K ^ j ≤ K * (R / ρ) ^ Real.logb 2 K := by
    have hcomm : K ^ Real.logb 2 (R / ρ) = (R / ρ) ^ Real.logb 2 K := by
      rw [Real.rpow_def_of_pos hKpos, Real.rpow_def_of_pos hratio_pos, Real.logb, Real.logb]
      congr 1; ring
    calc K ^ j = K ^ (j : ℝ) := (Real.rpow_natCast K j).symm
      _ ≤ K ^ (Real.logb 2 (R / ρ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le h.1 (Nat.ceil_lt_add_one hlog_nn).le
      _ = K ^ Real.logb 2 (R / ρ) * K := by rw [Real.rpow_add hKpos, Real.rpow_one]
      _ = K * (R / ρ) ^ Real.logb 2 K := by rw [hcomm, mul_comm]
  calc (openCoveringNumber (ball x R) ρ : ℝ≥0∞)
    _ ≤ (s.card : ℝ≥0∞) := by exact_mod_cast openCoveringNumber_le_card_of_cover hcov_ρ
    _ = ENNReal.ofReal (s.card : ℝ) := by rw [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (K * (R / ρ) ^ Real.logb 2 K * logGauge R ^ (0 : ℝ) *
        logGauge ρ ^ (0 : ℝ)) := by
      rw [Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]
      exact ENNReal.ofReal_le_ofReal (hs_card.trans hKpow)

/-- Every `(M, s, 0, 0)`-almost homogeneous pseudometric space is open-ball `(M * 2 ^ s)`-doubling.
-/
theorem IsAlmostHomogeneousWith.isOpenDoublingWith_mul_two_rpow {M s : ℝ}
    (h : IsAlmostHomogeneousWith M s 0 0 X) : IsOpenDoublingWith (M * (2 : ℝ) ^ s) X := by
  refine ⟨one_le_mul_of_one_le_of_one_le h.1 (Real.one_le_rpow (by norm_num) h.2.1),
    fun x {R} hR ↦ ?_⟩
  have hcov := h.openCoveringNumber_le x (half_pos hR) (half_lt_self hR)
  have hdiv : R / (R / 2) = 2 := by field_simp [hR.ne']
  simpa [hdiv, Real.rpow_zero] using hcov

/-- Every `(M, s, 0, 0)`-almost homogeneous pseudometric space is open-ball
`⌈M * 2 ^ s⌉₊`-doubling. -/
theorem IsAlmostHomogeneousWith.isOpenDoublingWith_of_zero {M s : ℝ}
    (h : IsAlmostHomogeneousWith M s 0 0 X) : IsOpenDoublingWith (⌈M * (2 : ℝ) ^ s⌉₊ : ℝ) X :=
  h.isOpenDoublingWith_mul_two_rpow.mono (Nat.le_ceil _)

/-- Equivalence between homogeneity (`α = β = 0` almost homogeneity) and the doubling condition
`Metric.IsDoubling`. -/
theorem isAlmostHomogeneous_zero_iff_isDoubling :
    (∃ M s : ℝ, IsAlmostHomogeneousWith M s 0 0 X) ↔ IsDoubling X := by
  refine ⟨fun ⟨_, _, h⟩ ↦ h.isOpenDoublingWith_of_zero.isDoubling, fun h ↦ ?_⟩
  obtain ⟨K, hK⟩ := isDoubling_iff_exists_isOpenDoublingWith.mp h
  exact ⟨K, Real.logb 2 K, hK.isAlmostHomogeneousWith⟩

/-- Every almost homogeneous pseudometric space is separable. -/
theorem IsAlmostHomogeneous.separableSpace (h : IsAlmostHomogeneous X) :
    TopologicalSpace.SeparableSpace X := by
  by_cases hne : Nonempty X
  · obtain ⟨o⟩ := hne
    obtain ⟨M, s, α, β, hAH⟩ := h
    have hex : ∀ p : ℕ × ℕ, ∃ t : Finset X,
        ball o (p.1 + 1 : ℝ) ⊆
          ⋃ y ∈ t, ball y (min (1 / (p.2 + 1 : ℝ)) ((p.1 + 1 : ℝ) / 2)) := by
      rintro ⟨m, k⟩
      have hm : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hρ : 0 < min (1 / (k + 1 : ℝ)) ((m + 1 : ℝ) / 2) := lt_min (by positivity) (half_pos hm)
      have hρR : min (1 / (k + 1 : ℝ)) ((m + 1 : ℝ) / 2) < (m + 1 : ℝ) :=
        (min_le_right _ _).trans_lt (half_lt_self hm)
      obtain ⟨t, -, hcov⟩ := exists_finset_ball_cover_of_openCoveringNumber_lt_top
        (hAH.openCoveringNumber_lt_top o hρ hρR)
      exact ⟨t, hcov⟩
    choose t ht using hex
    refine ⟨⟨⋃ p : ℕ × ℕ, (t p : Set X), countable_iUnion fun p ↦ (t p).countable_toSet,
      Metric.dense_iff.mpr fun x ε hε ↦ ?_⟩⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (dist x o)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    rcases mem_iUnion₂.mp (ht (m, k) (mem_ball.mpr (by linarith))) with ⟨y, hy, hxy⟩
    refine ⟨y, ?_, mem_iUnion.mpr ⟨(m, k), hy⟩⟩
    rw [mem_ball, dist_comm] at hxy
    exact mem_ball.mpr (hxy.trans_le (min_le_left _ _) |>.trans hk)
  · have : IsEmpty X := not_nonempty_iff.mp hne
    infer_instance

end BasicPropositions

/-! ### Maximal Finite Separated Nets and Packing Bounds -/

section NetsAndPacking

variable {X : Type*} [PseudoMetricSpace X]

/-- Every maximal `ρ`-separated set `S` relative to `A` (`0 < ρ`) is a `ρ`-net in `A`:
its open `ρ`-balls cover `A`. -/
theorem isNet_of_maximal_isSeparatedBy {A S : Set X} {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : IsSeparatedBy ρ S) (hmax : ∀ x ∈ A, IsSeparatedBy ρ (insert x S) → x ∈ S) :
    A ⊆ ⋃ u ∈ S, ball u ρ := by
  intro x hx
  by_cases hxS : x ∈ S
  · exact mem_iUnion₂.mpr ⟨x, hxS, mem_ball_self hρ⟩
  · by_contra hnot
    have hfar : ∀ u ∈ S, ρ ≤ dist x u := fun u hu ↦ by
      by_contra hlt
      push Not at hlt
      exact hnot (mem_iUnion₂.mpr ⟨u, hu, mem_ball.mpr hlt⟩)
    exact hxS (hmax x hx ((isSeparatedBy_insert_of_notMem hxS).mpr ⟨hsep, hfar⟩))

/-- If the cardinalities of all finite `ρ`-separated subsets of `A` (`0 < ρ`) admit a common
finite upper bound, then `A` contains a finite maximal `ρ`-separated subset, which is
automatically a `ρ`-net in `A`. -/
theorem exists_finset_maximal_isSeparatedBy {A : Set X} {ρ : ℝ} (hρ : 0 < ρ)
    (hbdd : ∃ B : ℕ, ∀ T : Finset X, (T : Set X) ⊆ A → IsSeparatedBy ρ (T : Set X) →
      T.card ≤ B) :
    ∃ S : Finset X, (S : Set X) ⊆ A ∧ IsSeparatedBy ρ (S : Set X) ∧
      (∀ x ∈ A, IsSeparatedBy ρ (insert x (S : Set X)) → x ∈ S) ∧
      A ⊆ ⋃ u ∈ S, ball u ρ := by
  classical
  obtain ⟨B, hB⟩ := hbdd
  let P : ℕ → Prop := fun n ↦
    ∃ S : Finset X, (S : Set X) ⊆ A ∧ IsSeparatedBy ρ (S : Set X) ∧ S.card = n
  have hP0 : P 0 := ⟨∅, by simp, by simp [Finset.coe_empty], rfl⟩
  let n : ℕ := Nat.findGreatest P B
  obtain ⟨S, hSA, hSsep, hScard⟩ := Nat.findGreatest_spec (Nat.zero_le B) hP0
  have hmax : ∀ x ∈ A, IsSeparatedBy ρ (insert x (S : Set X)) → x ∈ S := by
    intro x hx hins
    by_contra hxS
    have hins_sub : ((insert x S : Finset X) : Set X) ⊆ A := by
      rw [Finset.coe_insert]; exact insert_subset hx hSA
    have hins_sep : IsSeparatedBy ρ ((insert x S : Finset X) : Set X) := by
      simpa only [Finset.coe_insert] using hins
    have hins_card : (insert x S).card = n + 1 := by
      rw [Finset.card_insert_of_notMem hxS, hScard]
    have hle : n + 1 ≤ n :=
      Nat.le_findGreatest (hins_card ▸ hB (insert x S) hins_sub hins_sep)
        ⟨insert x S, hins_sub, hins_sep, hins_card⟩
    omega
  exact ⟨S, hSA, hSsep, hmax, isNet_of_maximal_isSeparatedBy hρ hSsep hmax⟩

/-- Every finite subset `E : Finset X` of a pseudometric space contains a `ρ`-separated subset
`S ⊆ E` (for any `0 < ρ`) whose open `ρ`-balls cover `E`. -/
theorem exists_finset_maximal_isSeparatedBy_of_finset (E : Finset X) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ S : Finset X, S ⊆ E ∧ IsSeparatedBy ρ (S : Set X) ∧
      (E : Set X) ⊆ ⋃ u ∈ S, ball u ρ := by
  obtain ⟨S, hSE, hSsep, -, hScov⟩ := exists_finset_maximal_isSeparatedBy hρ
    ⟨E.card, fun _ hTE _ ↦ Finset.card_le_card (Finset.coe_subset.mp hTE)⟩
  exact ⟨S, Finset.coe_subset.mp hSE, hSsep, hScov⟩

/-- Helper turning a uniform real upper bound on all finite subsets of `S` into finiteness of `S`
and the same bound on `S.ncard`. -/
private lemma finite_and_ncard_le_of_finset_card_le {α : Type*} {S : Set α} {B : ℝ}
    (hB : ∀ T : Finset α, (T : Set α) ⊆ S → (T.card : ℝ) ≤ B) :
    S.Finite ∧ (S.ncard : ℝ) ≤ B := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hTS, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈max B 0⌉₊ + 1)
    have hle : (T.card : ℝ) ≤ B := hB T hTS
    rw [hTcard] at hle
    push_cast at hle
    linarith [Nat.le_ceil (max B 0), le_max_left B 0]
  exact ⟨hfin, by simpa [Set.ncard_eq_toFinset_card S hfin] using hB hfin.toFinset (by simp)⟩

/-- Covering-to-packing bound for finite separated sets in an `(M, s, α, β)`-almost homogeneous
space: every finite `ρ`-separated subset `T ⊆ ball x R` (`0 < ρ ≤ R`) satisfies
`T.card ≤ (M * 3 ^ s * (1 + log 3) ^ β) * (R / ρ) ^ s * logGauge R ^ α * logGauge ρ ^ β`. -/
theorem IsAlmostHomogeneousWith.finset_card_le_of_isSeparatedBy {M s α β : ℝ}
    (h : IsAlmostHomogeneousWith M s α β X) (x : X) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {T : Finset X} (hT : (T : Set X) ⊆ ball x R) (hsep : IsSeparatedBy ρ (T : Set X)) :
    (T.card : ℝ) ≤
      (M * (3 : ℝ) ^ s * (1 + Real.log 3) ^ β) *
        (R / ρ) ^ s * logGauge R ^ α * logGauge ρ ^ β := by
  have hM0 : 0 ≤ M := zero_le_one.trans h.1
  have hRpos : 0 < R := hρ.trans_le hρR
  have henn : ENNReal.ofReal (T.card : ℝ) ≤
      ENNReal.ofReal (M * (R / (ρ / 3)) ^ s * logGauge R ^ α * logGauge (ρ / 3) ^ β) := by
    calc ENNReal.ofReal (T.card : ℝ)
      _ = (T.card : ℝ≥0∞) := by rw [ENNReal.ofReal_natCast]
      _ ≤ (openCoveringNumber (ball x R) (ρ / 3) : ℝ≥0∞) := by
        exact_mod_cast finset_card_le_openCoveringNumber_of_isSeparatedBy hT hsep (by linarith)
      _ ≤ ENNReal.ofReal (M * (R / (ρ / 3)) ^ s * logGauge R ^ α * logGauge (ρ / 3) ^ β) :=
        h.openCoveringNumber_le x (by positivity) (by linarith)
  have hreal : (T.card : ℝ) ≤ M * (R / (ρ / 3)) ^ s * logGauge R ^ α * logGauge (ρ / 3) ^ β :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (mul_nonneg hM0
      (Real.rpow_nonneg (by positivity) s)) (Real.rpow_nonneg (logGauge_pos R).le α))
      (Real.rpow_nonneg (logGauge_pos _).le β))).mp henn
  have hRdiv : (R / (ρ / 3)) ^ s = (3 : ℝ) ^ s * (R / ρ) ^ s := by
    rw [show R / (ρ / 3) = 3 * (R / ρ) by ring, Real.mul_rpow (by norm_num) (by positivity)]
  have hlog3 : logGauge (ρ / 3) ^ β ≤ (1 + Real.log 3) ^ β * logGauge ρ ^ β := by
    have h13 : 0 ≤ 1 + Real.log 3 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
    exact (Real.rpow_le_rpow (logGauge_pos _).le (logGauge_div_three_le hρ) h.2.2.2.1).trans_eq
      (Real.mul_rpow h13 (logGauge_pos ρ).le)
  calc (T.card : ℝ)
    _ ≤ M * ((3 : ℝ) ^ s * (R / ρ) ^ s) * logGauge R ^ α * logGauge (ρ / 3) ^ β := by
      rwa [hRdiv] at hreal
    _ ≤ M * ((3 : ℝ) ^ s * (R / ρ) ^ s) * logGauge R ^ α *
        ((1 + Real.log 3) ^ β * logGauge ρ ^ β) :=
      mul_le_mul_of_nonneg_left hlog3 (mul_nonneg (mul_nonneg hM0
        (mul_nonneg (Real.rpow_nonneg (by norm_num) s) (Real.rpow_nonneg (by positivity) s)))
        (Real.rpow_nonneg (logGauge_pos R).le α))
    _ = (M * (3 : ℝ) ^ s * (1 + Real.log 3) ^ β) *
        (R / ρ) ^ s * logGauge R ^ α * logGauge ρ ^ β := by ring

/-- Covering-to-packing bound for arbitrary separated sets in an `(M, s, α, β)`-almost homogeneous
space: every `ρ`-separated subset `S ⊆ ball x R` (`0 < ρ ≤ R`) is finite and satisfies
`S.ncard ≤ (M * 3 ^ s * (1 + log 3) ^ β) * (R / ρ) ^ s * logGauge R ^ α * logGauge ρ ^ β`. -/
theorem IsAlmostHomogeneousWith.finite_and_ncard_le_of_isSeparatedBy {M s α β : ℝ}
    (h : IsAlmostHomogeneousWith M s α β X) (x : X) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {S : Set X} (hS : S ⊆ ball x R) (hsep : IsSeparatedBy ρ S) :
    S.Finite ∧
      (S.ncard : ℝ) ≤
        (M * (3 : ℝ) ^ s * (1 + Real.log 3) ^ β) *
          (R / ρ) ^ s * logGauge R ^ α * logGauge ρ ^ β :=
  finite_and_ncard_le_of_finset_card_le fun _ hTS ↦
    h.finset_card_le_of_isSeparatedBy x hρ hρR (hTS.trans hS) (hsep.subset hTS)

end NetsAndPacking

/-! ### Euclidean Norm Comparison, Volume Packing, and $5^N$-Doubling -/

section EuclideanEstimates

/-- In `EuclideanSpace ℝ (Fin N)`, the $\ell^\infty$ norm is bounded above by the Euclidean
$\ell^2$ norm. -/
theorem euclidean_norm_inf_le_two (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
    ‖WithLp.ofLp v‖ ≤ ‖v‖ := by
  simpa using (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin N ↦ ℝ)).dist_le_mul v 0

/-- In `EuclideanSpace ℝ (Fin N)`, the Euclidean $\ell^2$ norm is bounded above by
`Real.sqrt N` times the $\ell^\infty$ norm. -/
theorem euclidean_norm_two_le_sqrt_mul_inf (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
    ‖v‖ ≤ Real.sqrt N * ‖WithLp.ofLp v‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin N, ‖v i‖ ^ 2 ≤ (N : ℝ) * ‖WithLp.ofLp v‖ ^ 2 := by
    calc ∑ i : Fin N, ‖v i‖ ^ 2
      _ ≤ ∑ _i : Fin N, ‖WithLp.ofLp v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (WithLp.ofLp v) i) 2
      _ = (N : ℝ) * ‖WithLp.ofLp v‖ ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin N, ‖v i‖ ^ 2)
    _ ≤ Real.sqrt ((N : ℝ) * ‖WithLp.ofLp v‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt N * Real.sqrt (‖WithLp.ofLp v‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg N) _
    _ = Real.sqrt N * ‖WithLp.ofLp v‖ := by rw [Real.sqrt_sq (norm_nonneg _)]

/-- Euclidean volume-packing bound: every `ρ`-separated subset `S ⊆ ball u R` in
`EuclideanSpace ℝ (Fin N)` (`0 < R`, `0 < ρ`) is finite and satisfies
`S.ncard ≤ (1 + 2 * R / ρ) ^ N`. -/
theorem euclidean_packing_bound {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) {R ρ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : S ⊆ ball u R) (hsep : IsSeparatedBy ρ S) :
    S.Finite ∧ (S.ncard : ℝ) ≤ (1 + 2 * R / ρ) ^ N := by
  refine finite_and_ncard_le_of_finset_card_le fun T hTS ↦ ?_
  have hdisj : (T : Set (EuclideanSpace ℝ (Fin N))).PairwiseDisjoint (fun x ↦ ball x (ρ / 2)) :=
    fun x hx y hy hne ↦ (hsep.subset hTS).disjoint_ball hx hy hne (by linarith)
  have hunion_sub : (⋃ x ∈ T, ball x (ρ / 2)) ⊆ ball u (R + ρ / 2) := fun z hz ↦ by
    rcases mem_iUnion₂.mp hz with ⟨x, hx, hzx⟩
    exact mem_ball.mpr ((dist_triangle z x u).trans_lt
      (by linarith [mem_ball.mp (hS (hTS hx)), mem_ball.mp hzx]))
  let μ : Measure (EuclideanSpace ℝ (Fin N)) := volume
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  have hvol_le :
      (T.card : ℝ≥0∞) * ENNReal.ofReal ((ρ / 2) ^ N) * μ (ball 0 1) ≤
        ENNReal.ofReal ((R + ρ / 2) ^ N) * μ (ball 0 1) := by
    calc (T.card : ℝ≥0∞) * ENNReal.ofReal ((ρ / 2) ^ N) * μ (ball 0 1)
      _ = ∑ _x ∈ T, ENNReal.ofReal ((ρ / 2) ^ N) * μ (ball 0 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = ∑ x ∈ T, μ (ball x (ρ / 2)) := Finset.sum_congr rfl fun x _ ↦ by
        rw [Measure.addHaar_ball_of_pos μ x (half_pos hρ), hfinrank]
      _ = μ (⋃ x ∈ T, ball x (ρ / 2)) :=
        (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm
      _ ≤ μ (ball u (R + ρ / 2)) := measure_mono hunion_sub
      _ = ENNReal.ofReal ((R + ρ / 2) ^ N) * μ (ball 0 1) := by
        rw [Measure.addHaar_ball_of_pos μ u (by positivity), hfinrank]
  have hunit_ne_zero : μ (ball (0 : EuclideanSpace ℝ (Fin N)) 1) ≠ 0 :=
    (measure_ball_pos μ 0 zero_lt_one).ne'
  have hunit_ne_top : μ (ball (0 : EuclideanSpace ℝ (Fin N)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hmul_le :
      (T.card : ℝ≥0∞) * ENNReal.ofReal ((ρ / 2) ^ N) ≤ ENNReal.ofReal ((R + ρ / 2) ^ N) := by
    have h1 := mul_le_mul_left hvol_le (μ (ball 0 1))⁻¹
    rwa [mul_assoc, ENNReal.mul_inv_cancel hunit_ne_zero hunit_ne_top, mul_one,
      mul_assoc, ENNReal.mul_inv_cancel hunit_ne_zero hunit_ne_top, mul_one] at h1
  have hreal_mul : (T.card : ℝ) * (ρ / 2) ^ N ≤ (R + ρ / 2) ^ N := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T.card)] at hmul_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmul_le
  calc (T.card : ℝ)
    _ ≤ (R + ρ / 2) ^ N / (ρ / 2) ^ N := (le_div_iff₀ (by positivity)).mpr hreal_mul
    _ = ((R + ρ / 2) / (ρ / 2)) ^ N := (div_pow _ _ N).symm
    _ = (1 + 2 * R / ρ) ^ N := by congr 1; field_simp [hρ.ne']; ring

/-- Every subset `D` of `EuclideanSpace ℝ (Fin N)` is open-ball `5 ^ N`-doubling in the induced
Euclidean metric. -/
theorem euclidean_subtype_isOpenDoublingWith (N : ℕ) (D : Set (EuclideanSpace ℝ (Fin N))) :
    IsOpenDoublingWith ((5 : ℝ) ^ N) D := by
  classical
  refine ⟨one_le_pow₀ (by norm_num), fun a {R} hR ↦ ?_⟩
  have hbdd : ∀ T : Finset D, (T : Set D) ⊆ ball a R → IsSeparatedBy (R / 2) (T : Set D) →
      T.card ≤ 5 ^ N := fun T hT hsep ↦ by
    have hsub_eucl : (T.image Subtype.val : Set (EuclideanSpace ℝ (Fin N))) ⊆
        ball (a : EuclideanSpace ℝ (Fin N)) R := by
      rw [Finset.coe_image]; rintro _ ⟨x, hx, rfl⟩; exact hT hx
    have hsep_eucl :
        IsSeparatedBy (R / 2) (T.image Subtype.val : Set (EuclideanSpace ℝ (Fin N))) := by
      rw [Finset.coe_image]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact hsep hx hy (fun h ↦ hne (congrArg Subtype.val h))
    have hpack := (euclidean_packing_bound (a : EuclideanSpace ℝ (Fin N)) hR (half_pos hR)
      hsub_eucl hsep_eucl).2
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective T Subtype.val_injective] at hpack
    have hfive : (1 + 2 * R / (R / 2)) ^ N = ((5 ^ N : ℕ) : ℝ) := by
      rw [show 1 + 2 * R / (R / 2) = 5 by field_simp [hR.ne']; ring]; norm_cast
    exact Nat.cast_le.mp (hfive ▸ hpack)
  obtain ⟨S, hS_sub, hS_sep, -, hS_cov⟩ :=
    exists_finset_maximal_isSeparatedBy (half_pos hR) ⟨5 ^ N, hbdd⟩
  calc (openCoveringNumber (ball a R) (R / 2) : ℝ≥0∞)
    _ ≤ (S.card : ℝ≥0∞) := by exact_mod_cast openCoveringNumber_le_card_of_cover hS_cov
    _ = ENNReal.ofReal (S.card : ℝ) := by rw [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((5 : ℝ) ^ N) :=
      ENNReal.ofReal_le_ofReal (by exact_mod_cast hbdd S hS_sub hS_sep)

end EuclideanEstimates

/-! ### Logarithmic Gauge Quasi-Monotonicity, Embeddings, and Necessary Direction -/

section GaugeAndEmbeddings

/-- Quasi-monotonicity of $t \mapsto t / \Lambda(t)^\gamma$: for every `γ ≥ 0`, there exists
`κ > 0` such that `κ * (r / logGauge r ^ γ) ≤ t / logGauge t ^ γ` whenever `0 < r ≤ t`. -/
theorem exists_logGauge_ratio_lower_bound {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {r t : ℝ}, 0 < r → r ≤ t →
      κ * (r / logGauge r ^ γ) ≤ t / logGauge t ^ γ := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · exact ⟨1, one_pos, fun _ hrt ↦ by simpa [Real.rpow_zero] using hrt⟩
  · refine ⟨(γ ^ γ * Real.exp 1)⁻¹, by positivity, fun {r t} hr hrt ↦ ?_⟩
    let v : ℝ := t / r
    have hv1 : 1 ≤ v := (one_le_div hr).mpr hrt
    have hv_pos : 0 < v := zero_lt_one.trans_le hv1
    have hlogv_nn : 0 ≤ Real.log v := Real.log_nonneg hv1
    have h1logv_pos : 0 < 1 + Real.log v := by linarith
    have hgauge_rv : logGauge t ≤ (1 + Real.log v) * logGauge r := by
      have hmul := logGauge_mul_le hr hv_pos
      rwa [mul_div_cancel₀ t hr.ne', abs_of_nonneg hlogv_nn] at hmul
    have hexp_bound : (1 + Real.log v) ^ γ ≤ γ ^ γ * Real.exp 1 * v := by
      have hy : (1 + Real.log v) / γ ≤ Real.exp ((1 + Real.log v) / γ) := by
        linarith [Real.add_one_le_exp ((1 + Real.log v) / γ)]
      have hpow := Real.rpow_le_rpow (by positivity) hy hγ_pos.le
      rw [Real.div_rpow h1logv_pos.le hγ_pos.le, ← Real.exp_mul,
        div_mul_cancel₀ _ hγ_pos.ne', Real.exp_add, Real.exp_log hv_pos] at hpow
      linarith [(div_le_iff₀ (Real.rpow_pos_of_pos hγ_pos γ)).mp hpow]
    have hgauge_pow : logGauge t ^ γ ≤ (1 + Real.log v) ^ γ * logGauge r ^ γ :=
      (Real.rpow_le_rpow (logGauge_pos t).le hgauge_rv hγ_pos.le).trans_eq
        (Real.mul_rpow h1logv_pos.le (logGauge_pos r).le)
    have hlt_pow : 0 < logGauge t ^ γ := Real.rpow_pos_of_pos (logGauge_pos t) γ
    have hlr_pow : 0 < logGauge r ^ γ := Real.rpow_pos_of_pos (logGauge_pos r) γ
    have hκ_pos : 0 < γ ^ γ * Real.exp 1 := by positivity
    have hstep1 : r * logGauge t ^ γ ≤ t * (γ ^ γ * Real.exp 1) * logGauge r ^ γ := by
      calc r * logGauge t ^ γ
        _ ≤ r * ((1 + Real.log v) ^ γ * logGauge r ^ γ) :=
          mul_le_mul_of_nonneg_left hgauge_pow hr.le
        _ ≤ r * ((γ ^ γ * Real.exp 1 * v) * logGauge r ^ γ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_bound hlr_pow.le) hr.le
        _ = (r * v) * (γ ^ γ * Real.exp 1) * logGauge r ^ γ := by ring
        _ = t * (γ ^ γ * Real.exp 1) * logGauge r ^ γ := by rw [mul_div_cancel₀ t hr.ne']
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine (le_mul_inv_iff₀ hlt_pow).mpr ?_
    calc (γ ^ γ * Real.exp 1)⁻¹ * (r * (logGauge r ^ γ)⁻¹) * logGauge t ^ γ
      _ = (r * logGauge t ^ γ) * ((γ ^ γ * Real.exp 1) * logGauge r ^ γ)⁻¹ := by
        rw [mul_inv]; ring
      _ ≤ (t * (γ ^ γ * Real.exp 1) * logGauge r ^ γ) *
          ((γ ^ γ * Real.exp 1) * logGauge r ^ γ)⁻¹ :=
        mul_le_mul_of_nonneg_right hstep1 (by positivity)
      _ = t := by rw [mul_assoc t, mul_inv_cancel_right₀ (mul_pos hκ_pos hlr_pow).ne']

/-- Every `(γ, c, C)`-almost bi-Lipschitz map from a metric space into a pseudometric space is a
topological embedding. -/
theorem IsAlmostBiLipschitzWith.isEmbedding {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    {γ c C : ℝ} {F : X → Y} (hF : IsAlmostBiLipschitzWith γ c C F) :
    Topology.IsEmbedding F := by
  refine ⟨Topology.isInducing_iff_nhds.mpr fun x ↦ ?_, hF.injective⟩
  refine le_antisymm hF.continuous.continuousAt.tendsto.le_comap ?_
  obtain ⟨κ, hκ_pos, hκ⟩ := exists_logGauge_ratio_lower_bound hF.1
  refine Metric.nhds_basis_ball.ge_iff.mpr fun ε hε ↦ ?_
  let δ : ℝ := c * κ * (ε / logGauge ε ^ γ)
  have hδ : 0 < δ :=
    mul_pos (mul_pos hF.2.1 hκ_pos) (div_pos hε (Real.rpow_pos_of_pos (logGauge_pos ε) γ))
  refine Filter.mem_comap.mpr ⟨ball (F x) δ, Metric.ball_mem_nhds (F x) hδ, fun y hy ↦ ?_⟩
  rw [mem_preimage, mem_ball] at hy
  rw [mem_ball]
  by_contra hge
  push Not at hge
  have hne : y ≠ x := fun h ↦ by rw [h, dist_self] at hge; linarith
  have hδ_le : δ ≤ dist (F y) (F x) := by
    calc δ = c * (κ * (ε / logGauge ε ^ γ)) := by dsimp [δ]; ring
      _ ≤ c * (dist y x / logGauge (dist y x) ^ γ) :=
        mul_le_mul_of_nonneg_left (hκ hε hge) hF.2.1.le
      _ ≤ dist (F y) (F x) := (hF.2.2.2 y x hne).1
  linarith

/-- Every `(γ, c, C)`-almost bi-Lipschitz map `F : X → Y` induces a homeomorphism from `X` onto
`Set.range F`. -/
@[expose]
noncomputable def IsAlmostBiLipschitzWith.homeomorphRange {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {γ c C : ℝ} {F : X → Y} (hF : IsAlmostBiLipschitzWith γ c C F) :
    X ≃ₜ Set.range F :=
  hF.isEmbedding.toHomeomorph

@[simp]
lemma IsAlmostBiLipschitzWith.homeomorphRange_apply_coe {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {γ c C : ℝ} {F : X → Y} (hF : IsAlmostBiLipschitzWith γ c C F)
    (x : X) : (hF.homeomorphRange x : Y) = F x :=
  rfl

@[simp]
lemma IsAlmostBiLipschitzWith.homeomorphRange_symm_apply {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {γ c C : ℝ} {F : X → Y} (hF : IsAlmostBiLipschitzWith γ c C F)
    (x : X) : hF.homeomorphRange.symm ⟨F x, mem_range_self x⟩ = x :=
  hF.isEmbedding.toHomeomorph_symm_apply x

/-- Necessary condition for almost bi-Lipschitz Euclidean embeddability: if
`F : X → EuclideanSpace ℝ (Fin N)` is `(γ, c, C)`-almost bi-Lipschitz, then `X` is
`(M, N, 0, γ * N)`-almost homogeneous for an explicit constant `M ≥ 1`. -/
theorem isAlmostHomogeneousWith_of_isAlmostBiLipschitzWith_euclidean {X : Type*} [MetricSpace X]
    {N : ℕ} {γ c C : ℝ} {F : X → EuclideanSpace ℝ (Fin N)}
    (hF : IsAlmostBiLipschitzWith γ c C F) :
    ∃ M : ℝ, IsAlmostHomogeneousWith M (N : ℝ) 0 (γ * N) X := by
  classical
  obtain ⟨κ, hκ_pos, hκ⟩ := exists_logGauge_ratio_lower_bound hF.1
  let b : ℝ := 2 * C / (c * κ)
  have hb_pos : 0 < b := div_pos (mul_pos two_pos hF.2.2.1) (mul_pos hF.2.1 hκ_pos)
  let M : ℝ := (1 + b) ^ N
  refine ⟨M, one_le_pow₀ (by linarith), Nat.cast_nonneg N, le_rfl,
    mul_nonneg hF.1 (Nat.cast_nonneg N), fun x {ρ R} hρ hρR ↦ ?_⟩
  have hR : 0 < R := hρ.trans hρR
  let σ : ℝ := c * κ * (ρ / logGauge ρ ^ γ)
  have hσ_pos : 0 < σ :=
    mul_pos (mul_pos hF.2.1 hκ_pos) (div_pos hρ (Real.rpow_pos_of_pos (logGauge_pos ρ) γ))
  let B : ℝ := M * (R / ρ) ^ (N : ℝ) * logGauge ρ ^ (γ * N)
  have hpack_bound : ∀ T : Finset X, (T : Set X) ⊆ ball x R → IsSeparatedBy ρ (T : Set X) →
      (T.card : ℝ) ≤ B := fun T hT hTsep ↦ by
    have hFT_sub : (T.image F : Set (EuclideanSpace ℝ (Fin N))) ⊆ ball (F x) (C * R) := by
      rw [Finset.coe_image]
      rintro _ ⟨u, hu, rfl⟩
      by_cases hux : u = x
      · rw [mem_ball, hux, dist_self]; exact mul_pos hF.2.2.1 hR
      · exact mem_ball.mpr ((hF.2.2.2 u x hux).2.trans_lt
          (mul_lt_mul_of_pos_left (mem_ball.mp (hT hu)) hF.2.2.1))
    have hFT_sep : IsSeparatedBy σ (T.image F : Set (EuclideanSpace ℝ (Fin N))) := by
      rw [Finset.coe_image]
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
      have huv : u ≠ v := fun h ↦ hne (congrArg F h)
      calc σ = c * (κ * (ρ / logGauge ρ ^ γ)) := by dsimp [σ]; ring
        _ ≤ c * (dist u v / logGauge (dist u v) ^ γ) :=
          mul_le_mul_of_nonneg_left (hκ hρ (hTsep hu hv huv)) hF.2.1.le
        _ ≤ dist (F u) (F v) := (hF.2.2.2 u v huv).1
    have hpack := (euclidean_packing_bound (F x) (mul_pos hF.2.2.1 hR) hσ_pos
      hFT_sub hFT_sep).2
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective T hF.injective] at hpack
    let A : ℝ := (R / ρ) * logGauge ρ ^ γ
    have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le ((one_le_div hρ).mpr hρR.le)
      (Real.one_le_rpow (one_le_logGauge ρ) hF.1)
    have hterm : 1 + 2 * (C * R) / σ = 1 + b * A := by
      dsimp [b, A, σ]
      have hlg : logGauge ρ ^ γ ≠ 0 := (Real.rpow_pos_of_pos (logGauge_pos ρ) γ).ne'
      field_simp [hF.2.1.ne', hκ_pos.ne', hρ.ne', hlg]
    have hA_pow : A ^ N = (R / ρ) ^ (N : ℝ) * logGauge ρ ^ (γ * N) := by
      dsimp [A]
      rw [mul_pow, ← Real.rpow_natCast (R / ρ) N, ← Real.rpow_natCast (logGauge ρ ^ γ) N,
        ← Real.rpow_mul (logGauge_pos ρ).le]
    calc (T.card : ℝ)
      _ ≤ (1 + 2 * (C * R) / σ) ^ N := hpack
      _ = (1 + b * A) ^ N := by rw [hterm]
      _ ≤ ((1 + b) * A) ^ N := pow_le_pow_left₀ (by positivity) (by nlinarith) N
      _ = M * A ^ N := mul_pow (1 + b) A N
      _ = B := by rw [hA_pow]; dsimp [B]; ring
  obtain ⟨S, hS_sub, hS_sep, -, hS_cov⟩ := exists_finset_maximal_isSeparatedBy hρ
    ⟨⌊B⌋₊, fun T hT hTsep ↦ Nat.le_floor (hpack_bound T hT hTsep)⟩
  calc (openCoveringNumber (ball x R) ρ : ℝ≥0∞)
    _ ≤ (S.card : ℝ≥0∞) := by exact_mod_cast openCoveringNumber_le_card_of_cover hS_cov
    _ = ENNReal.ofReal (S.card : ℝ) := by rw [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (M * (R / ρ) ^ (N : ℝ) * logGauge R ^ (0 : ℝ) *
        logGauge ρ ^ (γ * N)) := by
      rw [Real.rpow_zero, mul_one]
      exact ENNReal.ofReal_le_ofReal (hpack_bound S hS_sub hS_sep)

/-- Every metric space admitting a `γ`-almost bi-Lipschitz map into `EuclideanSpace ℝ (Fin N)` is
almost homogeneous. -/
theorem isAlmostHomogeneous_of_isAlmostBiLipschitz_euclidean {X : Type*} [MetricSpace X]
    {N : ℕ} {γ : ℝ} {F : X → EuclideanSpace ℝ (Fin N)}
    (hF : IsAlmostBiLipschitz γ F) : IsAlmostHomogeneous X := by
  obtain ⟨_, _, hFcC⟩ := hF
  obtain ⟨M, hM⟩ := isAlmostHomogeneousWith_of_isAlmostBiLipschitzWith_euclidean hFcC
  exact ⟨M, N, 0, γ * N, hM⟩

end GaugeAndEmbeddings

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: the real line `ℝ` is open-ball `5`-doubling. -/
theorem isOpenDoublingWith_real : IsOpenDoublingWith 5 ℝ := by
  classical
  refine ⟨by norm_num, fun x {R} hR ↦ ?_⟩
  let s : Finset ℝ := {x - R / 2, x, x + R / 2}
  have hs_card : s.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
  have hs_cov : ball x R ⊆ ⋃ y ∈ s, ball y (R / 2) := fun z hz ↦ by
    rw [Real.ball_eq_Ioo] at hz
    rcases lt_or_ge z (x - R / 4) with h1 | h1
    · refine mem_iUnion₂.mpr ⟨x - R / 2, by simp [s], ?_⟩
      rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hz.1], by linarith⟩
    · rcases lt_or_ge z (x + R / 4) with h2 | h2
      · refine mem_iUnion₂.mpr ⟨x, by simp [s], ?_⟩
        rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩
      · refine mem_iUnion₂.mpr ⟨x + R / 2, by simp [s], ?_⟩
        rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith [hz.2]⟩
  calc (openCoveringNumber (ball x R) (R / 2) : ℝ≥0∞)
    _ ≤ (s.card : ℝ≥0∞) := by exact_mod_cast openCoveringNumber_le_card_of_cover hs_cov
    _ = ENNReal.ofReal (s.card : ℝ) := by rw [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal 5 :=
      ENNReal.ofReal_le_ofReal (by linarith [show (s.card : ℝ) ≤ 3 from Nat.cast_le.mpr hs_card])

/-- Positive witness: the real line `ℝ` is almost homogeneous. -/
theorem isAlmostHomogeneous_real : IsAlmostHomogeneous ℝ :=
  ⟨5, Real.logb 2 5, 0, 0, isOpenDoublingWith_real.isAlmostHomogeneousWith⟩

/-- Positive witness: the identity map on `ℝ` is `0`-almost bi-Lipschitz. -/
theorem isAlmostBiLipschitz_id_real : IsAlmostBiLipschitz 0 (id : ℝ → ℝ) :=
  ⟨1, 1, le_rfl, one_pos, one_pos, fun x y _ ↦ by simp⟩

/-- Negative witness: the Banach space `ℕ →ᵇ ℝ` of bounded real sequences is not almost
homogeneous, because its open ball `ball 0 2` contains the infinite `1`-separated sequence of
coordinate indicators. -/
theorem not_isAlmostHomogeneous_boundedContinuousFunction_nat_real :
    ¬ IsAlmostHomogeneous (ℕ →ᵇ ℝ) := by
  rintro ⟨_, _, _, _, hAH⟩
  let e : ℕ → (ℕ →ᵇ ℝ) := fun n ↦
    BoundedContinuousFunction.mkOfDiscrete (fun k ↦ if k = n then (1 : ℝ) else 0) 1 fun a b ↦ by
      by_cases ha : a = n <;> by_cases hb : b = n <;> simp [ha, hb]
  have he_apply : ∀ n k : ℕ, e n k = if k = n then (1 : ℝ) else 0 := fun _ _ ↦ rfl
  have he_dist : ∀ {m n : ℕ}, m ≠ n → (1 : ℝ) ≤ dist (e m) (e n) := fun {m n} hmn ↦ by
    simpa [he_apply, hmn] using BoundedContinuousFunction.dist_coe_le_dist (f := e m) (g := e n) m
  have he_inj : Function.Injective e := fun m n hmn ↦ by
    by_contra hne
    have h1 := he_dist hne
    rw [hmn, dist_self] at h1
    linarith
  have hsub : range e ⊆ ball (0 : ℕ →ᵇ ℝ) 2 := by
    rintro _ ⟨n, rfl⟩
    have hle : dist (e n) 0 ≤ 1 := (BoundedContinuousFunction.dist_le zero_le_one).mpr fun k ↦ by
      rw [he_apply]; change dist (if k = n then (1 : ℝ) else 0) 0 ≤ 1
      by_cases hk : k = n <;> simp [hk]
    exact mem_ball.mpr (by linarith)
  have hsep : IsSeparatedBy (1 : ℝ) (range e) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    exact he_dist (fun h ↦ hne (congrArg e h))
  exact (Set.infinite_range_of_injective he_inj)
    (hAH.finite_and_ncard_le_of_isSeparatedBy 0 one_pos (by norm_num : (1 : ℝ) ≤ 2) hsub hsep).1

/-- Negative witness: the constant zero map on `ℝ` is not `γ`-almost bi-Lipschitz for any `γ`. -/
theorem not_isAlmostBiLipschitz_const_real :
    ∀ γ : ℝ, ¬ IsAlmostBiLipschitz γ (fun _ : ℝ ↦ (0 : ℝ)) := by
  rintro γ ⟨_, _, h⟩
  have h01 : (0 : ℝ) = 1 := h.injective rfl
  norm_num at h01

end Witnesses

end Metric
