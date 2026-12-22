module

public import PaperLib.Optimization.SubmodularityRatio.Greedy

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak-Submodularity Constant and Greedy Approximation Guarantees

Foundational theory of weak submodularity and the weak-submodularity constant $c_U(f)$ of a
real-valued set function `f : Finset E → ℝ`, its equivalence with submodularity and bounded
marginal-return ratio bounds, its inverse relationship to the submodularity ratio
$\gamma_{V, k}(f)$, and the $(1 - e^{-1 / c_D(f)})$ greedy maximization guarantee:

1. **Weakly submodular set functions (`IsWeaklySubmodular`)**: monotone set functions whose
   marginal returns satisfy $\Delta_f(i \mid Y) \le c\,\Delta_f(i \mid X)$ for some $c > 0$ and
   all $X \subseteq Y$ with $i \notin Y$, including `IsWeaklySubmodular.of_isSubmodular`.
2. **Nested triples and weak-submodularity constant (`weakSubmodularTriples`,
   `weakSubmodularityConstant`)**: supremum of $\Delta_f(i \mid Y) / \Delta_f(i \mid X)$ over
   triples $(X, Y, i)$ with $X \subseteq Y \subset U$ and $i \in U \setminus Y$ (defaulting to
   `1` when empty), lower-bound `1 ≤ weakSubmodularityConstant f U`, positivity, submodularity
   equivalence `isSubmodular_iff_weakSubmodularityConstant_le_one`, two-sided marginal-return
   ratio bound `weakSubmodularityConstant_le_div_of_bounds`, and
   `isWeaklySubmodular_of_pos_marginalReturn`.
3. **Submodularity-ratio bridge and greedy approximation**: multiplicative contraction inequality
   `contractSetFn_le_weakSubmodularityConstant_mul_sum`, inverse bridge
   `inv_weakSubmodularityConstant_le_submodularityRatio`, exponential greedy approximation bound
   `greedy_approx_of_weakSubmodularityConstant`, and concrete `[Nontrivial]` witness
   `exists_nontrivial_weakSubmodularityConstant_eq_three` on `Fin 2`.

## Main declarations

* `Optimization.IsWeaklySubmodular`, `Optimization.isWeaklySubmodular_def`,
  `Optimization.isWeaklySubmodular_iff`, `Optimization.IsWeaklySubmodular.of_isSubmodular`.
* `Optimization.weakSubmodularTriples`, `Optimization.weakSubmodularTriples_def`,
  `Optimization.mem_weakSubmodularTriples_iff`,
  `Optimization.weakSubmodularTriples_nonempty_of_nonempty`.
* `Optimization.weakSubmodularityConstant`, `Optimization.weakSubmodularityConstant_def`,
  `Optimization.weakSubmodularityConstant_of_empty`,
  `Optimization.div_marginalReturn_le_weakSubmodularityConstant`,
  `Optimization.marginalReturn_le_weakSubmodularityConstant_mul`,
  `Optimization.one_le_weakSubmodularityConstant`, `Optimization.weakSubmodularityConstant_pos`,
  `Optimization.isSubmodular_iff_weakSubmodularityConstant_le_one`,
  `Optimization.weakSubmodularityConstant_le_div_of_bounds`,
  `Optimization.isWeaklySubmodular_of_pos_marginalReturn`.
* `Optimization.contractSetFn_le_weakSubmodularityConstant_mul_sum`,
  `Optimization.inv_weakSubmodularityConstant_le_submodularityRatio`,
  `Optimization.greedy_approx_of_weakSubmodularityConstant`.
* `Optimization.exists_nontrivial_weakSubmodularityConstant_eq_three`.
-/

@[expose] public section

namespace Optimization

/-! ### Weakly submodular set functions -/

/-- A set function `f : Finset E → ℝ` is *weakly submodular* if it is monotone and there exists
`c > 0` such that `marginalReturn f i Y ≤ c * marginalReturn f i X` for all `X ⊆ Y` and
`i ∉ Y`. -/
def IsWeaklySubmodular {E : Type*} [DecidableEq E] (f : Finset E → ℝ) : Prop :=
  Monotone f ∧ ∃ c : ℝ, 0 < c ∧
    ∀ X Y : Finset E, ∀ i : E, X ⊆ Y → i ∉ Y →
      marginalReturn f i Y ≤ c * marginalReturn f i X

/-- Definitional formula for `IsWeaklySubmodular`. -/
theorem isWeaklySubmodular_def {E : Type*} [DecidableEq E] (f : Finset E → ℝ) :
    IsWeaklySubmodular f =
      (Monotone f ∧ ∃ c : ℝ, 0 < c ∧
        ∀ X Y : Finset E, ∀ i : E, X ⊆ Y → i ∉ Y →
          marginalReturn f i Y ≤ c * marginalReturn f i X) := rfl

/-- Characterization of `IsWeaklySubmodular`. -/
@[simp, grind =]
theorem isWeaklySubmodular_iff {E : Type*} [DecidableEq E] {f : Finset E → ℝ} :
    IsWeaklySubmodular f ↔
      Monotone f ∧ ∃ c : ℝ, 0 < c ∧
        ∀ X Y : Finset E, ∀ i : E, X ⊆ Y → i ∉ Y →
          marginalReturn f i Y ≤ c * marginalReturn f i X := Iff.rfl

/-- Every monotone submodular set function is weakly submodular with constant `c = 1`. -/
theorem IsWeaklySubmodular.of_isSubmodular {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f) : IsWeaklySubmodular f := by
  refine ⟨hf_mono, 1, zero_lt_one, fun X Y i hXY hi ↦ ?_⟩
  rw [one_mul]
  exact hf_sub.marginalReturn_le_of_subset hXY hi

/-! ### Nested triples and the weak-submodularity constant -/

/-- Finite collection of nested triples `(X, Y, i)` in `U` satisfying `X ⊆ Y`, `Y ⊂ U`, and
`i ∈ U \ Y`. -/
def weakSubmodularTriples {E : Type*} [DecidableEq E] (U : Finset E) :
    Finset (Finset E × Finset E × E) :=
  (U.powerset ×ˢ (U.powerset ×ˢ U)).filter
    (fun t ↦ t.1 ⊆ t.2.1 ∧ t.2.1 ≠ U ∧ t.2.2 ∉ t.2.1)

/-- Definitional formula for `weakSubmodularTriples`. -/
theorem weakSubmodularTriples_def {E : Type*} [DecidableEq E] (U : Finset E) :
    weakSubmodularTriples U =
      (U.powerset ×ˢ (U.powerset ×ˢ U)).filter
        (fun t ↦ t.1 ⊆ t.2.1 ∧ t.2.1 ≠ U ∧ t.2.2 ∉ t.2.1) := rfl

/-- Membership characterization for `weakSubmodularTriples`. -/
@[simp, grind =]
theorem mem_weakSubmodularTriples_iff {E : Type*} [DecidableEq E] {U : Finset E}
    {t : Finset E × Finset E × E} :
    t ∈ weakSubmodularTriples U ↔ t.1 ⊆ t.2.1 ∧ t.2.1 ⊂ U ∧ t.2.2 ∈ U \ t.2.1 := by
  rw [weakSubmodularTriples_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
    Finset.mem_powerset, Finset.mem_powerset, Finset.ssubset_iff_subset_ne, Finset.mem_sdiff]
  refine ⟨fun ⟨⟨_, h2U, hiU⟩, h12, hne, hi2⟩ ↦ ⟨h12, ⟨h2U, hne⟩, hiU, hi2⟩,
    fun ⟨h12, ⟨h2U, hne⟩, hiU, hi2⟩ ↦ ⟨⟨h12.trans h2U, h2U, hiU⟩, h12, hne, hi2⟩⟩

/-- When `U` is nonempty, `(∅, ∅, hU.choose)` belongs to `weakSubmodularTriples U`. -/
theorem weakSubmodularTriples_nonempty_of_nonempty {E : Type*} [DecidableEq E] {U : Finset E}
    (hU : U.Nonempty) : (weakSubmodularTriples U).Nonempty := by
  refine ⟨(∅, ∅, hU.choose), mem_weakSubmodularTriples_iff.mpr ⟨Finset.empty_subset ∅, ?_, ?_⟩⟩
  · exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset U, hU.ne_empty.symm⟩
  · exact Finset.mem_sdiff.mpr ⟨hU.choose_spec, Finset.notMem_empty _⟩

/-- The weak-submodularity constant of `f : Finset E → ℝ` on `U : Finset E`: the supremum of
`marginalReturn f i Y / marginalReturn f i X` over all `(X, Y, i) ∈ weakSubmodularTriples U`,
defaulting to `1` when `weakSubmodularTriples U` is empty. -/
noncomputable def weakSubmodularityConstant {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (U : Finset E) : ℝ :=
  if h : (weakSubmodularTriples U).Nonempty then
    (weakSubmodularTriples U).sup' h
      (fun t ↦ marginalReturn f t.2.2 t.2.1 / marginalReturn f t.2.2 t.1)
  else
    1

/-- Definitional formula for `weakSubmodularityConstant`. -/
theorem weakSubmodularityConstant_def {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (U : Finset E) :
    weakSubmodularityConstant f U =
      if h : (weakSubmodularTriples U).Nonempty then
        (weakSubmodularTriples U).sup' h
          (fun t ↦ marginalReturn f t.2.2 t.2.1 / marginalReturn f t.2.2 t.1)
      else
        1 := rfl

/-- On the empty set, `weakSubmodularityConstant f ∅ = 1`. -/
@[simp, grind =]
theorem weakSubmodularityConstant_of_empty {E : Type*} [DecidableEq E] (f : Finset E → ℝ) :
    weakSubmodularityConstant f ∅ = 1 := by
  have hempty : ¬ (weakSubmodularTriples (∅ : Finset E)).Nonempty := by
    rintro ⟨t, ht⟩
    have hmem := (mem_weakSubmodularTriples_iff.mp ht).2.2
    simp at hmem
  simp [weakSubmodularityConstant_def, hempty]

/-- Every nested triple `(X, Y, i)` in `U` has marginal-return ratio at most
`weakSubmodularityConstant f U`. -/
theorem div_marginalReturn_le_weakSubmodularityConstant {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) {U X Y : Finset E} {i : E}
    (hXY : X ⊆ Y) (hYU : Y ⊂ U) (hi : i ∈ U \ Y) :
    marginalReturn f i Y / marginalReturn f i X ≤ weakSubmodularityConstant f U := by
  have hmem : (X, Y, i) ∈ weakSubmodularTriples U :=
    mem_weakSubmodularTriples_iff.mpr ⟨hXY, hYU, hi⟩
  have hne : (weakSubmodularTriples U).Nonempty := ⟨(X, Y, i), hmem⟩
  simp only [weakSubmodularityConstant_def, hne, ↓reduceDIte]
  exact Finset.le_sup'
    (fun t : Finset E × Finset E × E ↦ marginalReturn f t.2.2 t.2.1 / marginalReturn f t.2.2 t.1)
    hmem

/-- Multiplicative marginal-return bound `marginalReturn f i Y ≤ c * marginalReturn f i X` for
`c = weakSubmodularityConstant f U` when `0 < marginalReturn f i X`. -/
theorem marginalReturn_le_weakSubmodularityConstant_mul {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) {U X Y : Finset E} {i : E}
    (hXY : X ⊆ Y) (hYU : Y ⊂ U) (hi : i ∈ U \ Y) (hpos : 0 < marginalReturn f i X) :
    marginalReturn f i Y ≤ weakSubmodularityConstant f U * marginalReturn f i X :=
  (div_le_iff₀ hpos).mp (div_marginalReturn_le_weakSubmodularityConstant f hXY hYU hi)

/-- Whenever `f` has strictly positive marginal returns across proper subsets of `U`,
`1 ≤ weakSubmodularityConstant f U`. -/
theorem one_le_weakSubmodularityConstant {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) {U : Finset E}
    (hpos : ∀ X ⊂ U, ∀ i ∈ U \ X, 0 < marginalReturn f i X) :
    1 ≤ weakSubmodularityConstant f U := by
  by_cases hU : U.Nonempty
  · let i := hU.choose
    have hEU : (∅ : Finset E) ⊂ U :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset U, hU.ne_empty.symm⟩
    have hiU : i ∈ U \ ∅ := Finset.mem_sdiff.mpr ⟨hU.choose_spec, Finset.notMem_empty i⟩
    have hmr_pos : 0 < marginalReturn f i ∅ := hpos ∅ hEU i hiU
    have hle := div_marginalReturn_le_weakSubmodularityConstant f
      (Finset.empty_subset ∅) hEU hiU
    simpa [div_self hmr_pos.ne'] using hle
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    subst hU
    rw [weakSubmodularityConstant_of_empty]

/-- Whenever `f` has strictly positive marginal returns across proper subsets of `U`,
`0 < weakSubmodularityConstant f U`. -/
theorem weakSubmodularityConstant_pos {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) {U : Finset E}
    (hpos : ∀ X ⊂ U, ∀ i ∈ U \ X, 0 < marginalReturn f i X) :
    0 < weakSubmodularityConstant f U :=
  lt_of_lt_of_le zero_lt_one (one_le_weakSubmodularityConstant f hpos)

private lemma ssubset_univ_of_notMem {E : Type*} [Fintype E]
    {Y : Finset E} {i : E} (hi : i ∉ Y) : Y ⊂ (Finset.univ : Finset E) :=
  Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ Y, fun h ↦ hi (h ▸ Finset.mem_univ i)⟩

/-- On a finite ground set, a monotone set function with strictly positive marginal returns is
submodular if and only if `weakSubmodularityConstant f Finset.univ ≤ 1`. -/
theorem isSubmodular_iff_weakSubmodularityConstant_le_one {E : Type*} [Fintype E]
    [DecidableEq E] {f : Finset E → ℝ} (hf : Monotone f)
    (hpos : ∀ X ⊂ (Finset.univ : Finset E), ∀ i ∉ X, 0 < marginalReturn f i X) :
    TauCeti.IsSubmodular f ↔ weakSubmodularityConstant f Finset.univ ≤ 1 := by
  constructor
  · intro hsub
    by_cases hne : (weakSubmodularTriples (Finset.univ : Finset E)).Nonempty
    · simp only [weakSubmodularityConstant_def, hne, ↓reduceDIte, Finset.sup'_le_iff]
      intro t ht
      rcases mem_weakSubmodularTriples_iff.mp ht with ⟨h12, h2U, hiU⟩
      rw [Finset.mem_sdiff] at hiU
      have h1U : t.1 ⊂ Finset.univ := h12.trans_ssubset h2U
      have hi1 : t.2.2 ∉ t.1 := fun hmem ↦ hiU.2 (h12 hmem)
      have hmr_pos : 0 < marginalReturn f t.2.2 t.1 := hpos t.1 h1U t.2.2 hi1
      have hle : marginalReturn f t.2.2 t.2.1 ≤ marginalReturn f t.2.2 t.1 :=
        hsub.marginalReturn_le_of_subset h12 hiU.2
      exact (div_le_one hmr_pos).mpr hle
    · simp [weakSubmodularityConstant_def, hne]
  · intro hc
    rw [isSubmodular_iff_marginalReturn_antitone]
    intro X Y hXY i hiY
    have hYU : Y ⊂ Finset.univ := ssubset_univ_of_notMem hiY
    have hXU : X ⊂ Finset.univ := hXY.trans_ssubset hYU
    have hiX : i ∉ X := fun hmem ↦ hiY (hXY hmem)
    have hmr_pos : 0 < marginalReturn f i X := hpos X hXU i hiX
    have hmr_nonneg : 0 ≤ marginalReturn f i X := hf.marginalReturn_nonneg i X
    have hmul := marginalReturn_le_weakSubmodularityConstant_mul f hXY hYU
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiY⟩) hmr_pos
    calc
      marginalReturn f i Y ≤ weakSubmodularityConstant f Finset.univ * marginalReturn f i X :=
        hmul
      _ ≤ 1 * marginalReturn f i X := mul_le_mul_of_nonneg_right hc hmr_nonneg
      _ = marginalReturn f i X := one_mul _

/-- Two-sided marginal-return bounds `0 < a ≤ marginalReturn f i X ≤ b` across proper subsets of
`U` imply `weakSubmodularityConstant f U ≤ b / a`. -/
theorem weakSubmodularityConstant_le_div_of_bounds {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) {U : Finset E} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbounds : ∀ X ⊂ U, ∀ i ∈ U \ X, a ≤ marginalReturn f i X ∧ marginalReturn f i X ≤ b) :
    weakSubmodularityConstant f U ≤ b / a := by
  by_cases hne : (weakSubmodularTriples U).Nonempty
  · simp only [weakSubmodularityConstant_def, hne, ↓reduceDIte, Finset.sup'_le_iff]
    intro t ht
    rcases mem_weakSubmodularTriples_iff.mp ht with ⟨h12, h2U, hiU⟩
    have h1U : t.1 ⊂ U := h12.trans_ssubset h2U
    have hi1 : t.2.2 ∈ U \ t.1 := by
      rw [Finset.mem_sdiff] at hiU ⊢
      exact ⟨hiU.1, fun hmem ↦ hiU.2 (h12 hmem)⟩
    have ha_le : a ≤ marginalReturn f t.2.2 t.1 := (hbounds t.1 h1U t.2.2 hi1).1
    have hle_b : marginalReturn f t.2.2 t.2.1 ≤ b := (hbounds t.2.1 h2U t.2.2 hiU).2
    have hb_nonneg : 0 ≤ b := (lt_of_lt_of_le ha hab).le
    have hx_pos : 0 < marginalReturn f t.2.2 t.1 := lt_of_lt_of_le ha ha_le
    exact (div_le_div_of_nonneg_right hle_b hx_pos.le).trans
      (div_le_div_of_nonneg_left hb_nonneg ha ha_le)
  · simp only [weakSubmodularityConstant_def, hne, ↓reduceDIte]
    exact (one_le_div ha).mpr hab

/-- Every set function on a finite ground set with strictly positive marginal returns is weakly
submodular, witnessed by `c = weakSubmodularityConstant f Finset.univ`. -/
theorem isWeaklySubmodular_of_pos_marginalReturn {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ}
    (hpos : ∀ X ⊂ (Finset.univ : Finset E), ∀ i ∉ X, 0 < marginalReturn f i X) :
    IsWeaklySubmodular f := by
  have hposU : ∀ X ⊂ (Finset.univ : Finset E), ∀ i ∈ (Finset.univ : Finset E) \ X,
      0 < marginalReturn f i X := fun X hXU i hi ↦ hpos X hXU i (Finset.mem_sdiff.mp hi).2
  have hf_mono : Monotone f := monotone_iff_marginalReturn_nonneg.mpr
    fun S e he ↦ (hpos S (ssubset_univ_of_notMem he) e he).le
  refine ⟨hf_mono, weakSubmodularityConstant f Finset.univ,
    weakSubmodularityConstant_pos f hposU, fun X Y i hXY hiY ↦ ?_⟩
  have hYU : Y ⊂ Finset.univ := ssubset_univ_of_notMem hiY
  have hXU : X ⊂ Finset.univ := hXY.trans_ssubset hYU
  have hiX : i ∉ X := fun hmem ↦ hiY (hXY hmem)
  exact marginalReturn_le_weakSubmodularityConstant_mul f hXY hYU
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiY⟩) (hpos X hXU i hiX)

/-! ### Submodularity ratio bridge and greedy approximation guarantees -/

/-- Multiplicative contraction inequality: if `f` has strictly positive marginal returns on proper
subsets of `U`, then for all disjoint `L, S` with `L ∪ S ⊆ U`,
`contractSetFn f L S ≤ weakSubmodularityConstant f U * ∑ x ∈ S, marginalReturn f x L`. -/
theorem contractSetFn_le_weakSubmodularityConstant_mul_sum {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) {U L S : Finset E}
    (hpos : ∀ X ⊂ U, ∀ i ∈ U \ X, 0 < marginalReturn f i X)
    (hLS : Disjoint L S) (hLU : L ∪ S ⊆ U) :
    contractSetFn f L S ≤ weakSubmodularityConstant f U * ∑ x ∈ S, marginalReturn f x L := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S' hxS ih =>
    rw [Finset.disjoint_insert_right] at hLS
    have hLUS' : L ∪ S' ⊆ U :=
      (Finset.union_subset_union_right (Finset.subset_insert x S')).trans hLU
    have hxU : x ∈ U := hLU (Finset.mem_union_right L (Finset.mem_insert_self x S'))
    have hxY : x ∉ L ∪ S' := by simp [hLS.1, hxS]
    have hYU : L ∪ S' ⊂ U :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hLUS', fun h ↦ hxY (h ▸ hxU)⟩
    have hx_sdiff : x ∈ U \ (L ∪ S') := Finset.mem_sdiff.mpr ⟨hxU, hxY⟩
    have hLU_ssub : L ⊂ U := Finset.subset_union_left.trans_ssubset hYU
    have hx_pos : 0 < marginalReturn f x L :=
      hpos L hLU_ssub x (Finset.mem_sdiff.mpr ⟨hxU, hLS.1⟩)
    have hstep := marginalReturn_le_weakSubmodularityConstant_mul f
      Finset.subset_union_left hYU hx_sdiff hx_pos
    have hih := ih hLS.2 hLUS'
    have hcon : contractSetFn f L (insert x S') =
        marginalReturn f x (L ∪ S') + contractSetFn f L S' := by
      have hunion : insert x S' ∪ L = insert x (L ∪ S') := by
        rw [Finset.insert_union, Finset.union_comm S' L]
      rw [contractSetFn_def, contractSetFn_def, hunion, Finset.union_comm S' L, marginalReturn_def]
      ring
    rw [hcon, Finset.sum_insert hxS]
    linarith

/-- On a finite ground set, the reciprocal global weak-submodularity constant lower-bounds every
submodularity ratio `submodularityRatio f V k`. -/
theorem inv_weakSubmodularityConstant_le_submodularityRatio {E : Type*} [Fintype E]
    [DecidableEq E] (f : Finset E → ℝ) (hf : Monotone f) (V : Finset E)
    (hpos : ∀ X ⊂ (Finset.univ : Finset E), ∀ i ∉ X, 0 < marginalReturn f i X)
    (k : ℕ) :
    1 / weakSubmodularityConstant f Finset.univ ≤ submodularityRatio f V k := by
  have hposU : ∀ X ⊂ (Finset.univ : Finset E), ∀ i ∈ (Finset.univ : Finset E) \ X,
      0 < marginalReturn f i X := fun X hXU i hi ↦ hpos X hXU i (Finset.mem_sdiff.mp hi).2
  have hc_one : 1 ≤ weakSubmodularityConstant f Finset.univ :=
    one_le_weakSubmodularityConstant f hposU
  have hc_pos : 0 < weakSubmodularityConstant f Finset.univ :=
    weakSubmodularityConstant_pos f hposU
  have hinv_le : 1 / weakSubmodularityConstant f Finset.univ ≤ 1 :=
    div_le_one_of_le₀ hc_one hc_pos.le
  refine le_submodularityRatio_of_le_one hinv_le fun L S _ _ hLS hne0 ↦ ?_
  have hcon_pos : 0 < contractSetFn f L S := by
    refine lt_of_le_of_ne ?_ (Ne.symm hne0)
    rw [contractSetFn_def]
    exact sub_nonneg.mpr (hf Finset.subset_union_right)
  have hmul := contractSetFn_le_weakSubmodularityConstant_mul_sum f hposU hLS
    (Finset.subset_univ (L ∪ S))
  rw [div_le_div_iff₀ hc_pos hcon_pos, one_mul]
  linarith

/-- **Weak-Submodular Greedy Approximation Guarantee**: for any monotone set function
`f : Finset E → ℝ` with `f ∅ = 0` and strictly positive marginal returns across proper subsets of
`D`, `k ≥ 1` greedy iterations over `D` produce `S_G` satisfying
`(1 - exp (- (1 / weakSubmodularityConstant f D))) * f T ≤ f S_G` for every `T ⊆ D` with
`T.card ≤ k`. -/
theorem greedy_approx_of_weakSubmodularityConstant {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) (h0 : f ∅ = 0) (hf : Monotone f) (D : Finset E)
    (hpos : ∀ X ⊂ D, ∀ i ∈ D \ X, 0 < marginalReturn f i X)
    {k : ℕ} (hk : 1 ≤ k) {T : Finset E} (hTD : T ⊆ D) (hTk : T.card ≤ k) :
    (1 - Real.exp (- (1 / weakSubmodularityConstant f D))) * f T ≤
      f (greedyPoolSet (fun x S ↦ f (insert x S)) D k) := by
  let score : E → Finset E → ℝ := fun x S ↦ f (insert x S)
  let seq := greedyPoolSeq score D
  let A : ℕ → ℝ := fun i ↦ f (seq (i + 1)) - f (seq i)
  let c := weakSubmodularityConstant f D
  let α := 1 / c
  have hc_one : 1 ≤ c := one_le_weakSubmodularityConstant f hpos
  have hc_pos : 0 < c := weakSubmodularityConstant_pos f hpos
  have hα0 : 0 ≤ α := div_nonneg zero_le_one hc_pos.le
  have hαk : α ≤ k := (div_le_one_of_le₀ hc_one hc_pos.le).trans (by exact_mod_cast hk)
  have hP : 0 ≤ f T := h0 ▸ hf (Finset.empty_subset T)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hstep : ∀ i < k, α / k * (f T - ∑ j ∈ Finset.range i, A j) ≤ A i := by
    intro i _
    rw [sum_step_gains_greedyPoolSeq f h0 score D i, greedyPoolSet_def]
    have hAi_nonneg : 0 ≤ A i :=
      sub_nonneg.mpr (hf (subset_greedyPoolStep score D (seq i)))
    by_cases hrem : f T - f (seq i) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hα0 hk_pos.le) hrem).trans hAi_nonneg
    · push Not at hrem
      let Ri := T \ seq i
      have hRi_ne : Ri.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hRi0
        linarith [hf (Finset.sdiff_eq_empty_iff_subset.mp hRi0)]
      have hD_ne : D.Nonempty := hRi_ne.mono (Finset.sdiff_subset.trans hTD)
      obtain ⟨m, _, hm_eq, hm_max⟩ :=
        exists_mem_greedyPoolStep (score := score) (S := seq i) hD_ne
      have hseq_sub : seq i ⊆ D := greedyPoolSeq_subset score D i
      have hRi_sub : Ri ⊆ D := Finset.sdiff_subset.trans hTD
      have hRi_card : Ri.card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hTk
      have hmul := contractSetFn_le_weakSubmodularityConstant_mul_sum f hpos
        Finset.disjoint_sdiff (Finset.union_subset hseq_sub hRi_sub)
      have hT_le : f T - f (seq i) ≤ contractSetFn f (seq i) Ri := by
        rw [contractSetFn_def]
        have hsubT : T ⊆ Ri ∪ seq i := by
          intro x hx
          by_cases hx_seq : x ∈ seq i
          · exact Finset.mem_union_right _ hx_seq
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx_seq⟩)
        linarith [hf hsubT]
      have hsum_le : ∑ x ∈ Ri, marginalReturn f x (seq i) ≤ (Ri.card : ℝ) * A i := by
        have hterm : ∀ x ∈ Ri, marginalReturn f x (seq i) ≤ A i := by
          intro x hx
          have hsc := hm_max x (hRi_sub hx)
          dsimp [A, seq]
          rw [greedyPoolSeq_succ, hm_eq, marginalReturn_def]
          exact sub_le_sub_right hsc (f (seq i))
        calc
          ∑ x ∈ Ri, marginalReturn f x (seq i) ≤ ∑ _x ∈ Ri, A i := Finset.sum_le_sum hterm
          _ = (Ri.card : ℝ) * A i := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le_Ai : (Ri.card : ℝ) * A i ≤ (k : ℝ) * A i :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hRi_card) hAi_nonneg
      have hcon_le : contractSetFn f (seq i) Ri ≤ c * ((k : ℝ) * A i) := by
        calc
          contractSetFn f (seq i) Ri ≤ c * ∑ x ∈ Ri, marginalReturn f x (seq i) := hmul
          _ ≤ c * ((Ri.card : ℝ) * A i) := mul_le_mul_of_nonneg_left hsum_le hc_pos.le
          _ ≤ c * ((k : ℝ) * A i) := mul_le_mul_of_nonneg_left hcard_le_Ai hc_pos.le
      have hα_le : α * (f T - f (seq i)) ≤ (k : ℝ) * A i := by
        have h1 : f T - f (seq i) ≤ c * ((k : ℝ) * A i) := hT_le.trans hcon_le
        have h2 : α * (f T - f (seq i)) ≤ α * (c * ((k : ℝ) * A i)) :=
          mul_le_mul_of_nonneg_left h1 hα0
        have hcancel : α * (c * ((k : ℝ) * A i)) = (k : ℝ) * A i := by
          dsimp [α]
          field_simp
        linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
      linarith
  have htot := sum_step_gains_greedyPoolSeq f h0 score D k
  have hgain := (greedy_approx_of_step_gain hk hP hαk hstep).2
  rw [htot] at hgain
  exact hgain

/-! ### Concrete nontrivial witness -/

/-- Concrete `[Nontrivial]` witness on `Fin 2`: `f S = (S.card : ℝ) ^ 2` satisfies `f ∅ = 0`,
`Monotone f`, `¬ TauCeti.IsSubmodular f`, and `weakSubmodularityConstant f Finset.univ = 3`. -/
theorem exists_nontrivial_weakSubmodularityConstant_eq_three :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Nontrivial E) (f : Finset E → ℝ),
      f ∅ = 0 ∧ Monotone f ∧ ¬ TauCeti.IsSubmodular f ∧
        weakSubmodularityConstant f Finset.univ = 3 := by
  let sqFn : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ) ^ 2
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, sqFn, by simp [sqFn], ?_, ?_, ?_⟩
  · intro A B hAB
    have hle : (A.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
    dsimp [sqFn]
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  · intro hsub
    have h := hsub.apply ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    have hu : (({0} : Finset (Fin 2)) ⊔ ({1} : Finset (Fin 2))).card = 2 := by decide
    have hi : (({0} : Finset (Fin 2)) ⊓ ({1} : Finset (Fin 2))).card = 0 := by decide
    simp only [sqFn, hu, hi, Finset.card_singleton, Nat.cast_ofNat, Nat.cast_zero,
      Nat.cast_one] at h
    norm_num at h
  · apply le_antisymm
    · refine (weakSubmodularityConstant_le_div_of_bounds sqFn zero_lt_one
        (by norm_num) ?_).trans_eq (div_one 3)
      intro X hXU i hi
      have hiX : i ∉ X := (Finset.mem_sdiff.mp hi).2
      have hcard_lt : X.card < 2 := by simpa using Finset.card_lt_card hXU
      have hmr : marginalReturn sqFn i X = 2 * (X.card : ℝ) + 1 := by
        dsimp [sqFn]
        rw [marginalReturn_def, Finset.card_insert_of_notMem hiX, Nat.cast_add, Nat.cast_one]
        ring
      have h0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
      have h1 : (X.card : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hcard_lt
      rw [hmr]
      exact ⟨by linarith, by linarith⟩
    · have hXY : (∅ : Finset (Fin 2)) ⊆ {0} := Finset.empty_subset {0}
      have hYU : ({0} : Finset (Fin 2)) ⊂ Finset.univ := by decide
      have hiU : (1 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) \ {0} := by decide
      have hdiv := div_marginalReturn_le_weakSubmodularityConstant sqFn hXY hYU hiU
      have hnum : marginalReturn sqFn 1 ({0} : Finset (Fin 2)) = 3 := by
        dsimp [sqFn]
        rw [marginalReturn_def]
        norm_num
      have hden : marginalReturn sqFn 1 (∅ : Finset (Fin 2)) = 1 := by
        dsimp [sqFn]
        rw [marginalReturn_def]
        norm_num
      rw [hnum, hden] at hdiv
      linarith

end Optimization
