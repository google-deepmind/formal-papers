module

public import PaperLib.Logic.ManyValued.FuzzySet

/-!
# Fuzzy Threshold Orderings, Admissible Fuzzy Numbers, and Worst-Case Interval Arithmetic

This module develops lower, upper, and two-sided fuzzy threshold orderings for real-valued
membership functions, admissible convex fuzzy sets on topological real modules, asymmetric
triangular fuzzy numbers on `ℝ`, and worst-case interval arithmetic on $\alpha$-cuts:

1. **Fuzzy threshold orderings**: lower (`FuzzySet.IsFuzzyGe`), upper (`FuzzySet.IsFuzzyLe`), and
   two-sided (`FuzzySet.IsFuzzyBoundedBetween`) threshold bounds and their `alphaCut μ Z 0`
   characterizations over linearly ordered topological spaces with closed order intervals.
2. **Admissible fuzzy sets** (`FuzzySet.IsAdmissibleFuzzySet`): compactness, nonemptiness, and
   convexity of $\alpha$-cuts, attainment of `FuzzySet.lowerBound` and `FuzzySet.upperBound`, the
   interval function-set identity, and the Fullér–Zadeh interval extension theorem.
3. **Triangular fuzzy numbers** (`FuzzySet.triangularMembership`): continuity, admissibility,
   two-sided threshold bounds, and explicit closed-interval $\alpha$-cuts on `Set.Icc z_L z_R`.
4. **Worst-case interval arithmetic**: `FuzzySet.fuzzyAddAlphaCut`, `FuzzySet.fuzzySubAlphaCut`,
   `FuzzySet.fuzzyMulAlphaCut`, and `FuzzySet.fuzzyDivAlphaCut`, with pointwise soundness and
   non-cancellation / non-positivity witnesses under self-operations.

## Main declarations

- `FuzzySet.IsFuzzyGe`, `FuzzySet.IsFuzzyLe`, `FuzzySet.IsFuzzyBoundedBetween`,
  `FuzzySet.isFuzzyGe_iff_forall_mem_alphaCut_zero`,
  `FuzzySet.isFuzzyLe_iff_forall_mem_alphaCut_zero`,
  `FuzzySet.isFuzzyBoundedBetween_iff_alphaCut_zero_subset_Icc`.
- `FuzzySet.IsAdmissibleFuzzySet`, `FuzzySet.lowerBound`, `FuzzySet.upperBound`,
  `FuzzySet.fuzzyAlphaInterval`, `FuzzySet.exists_mem_alphaCut_eq_lowerBound`,
  `FuzzySet.exists_mem_alphaCut_eq_upperBound`, `FuzzySet.image_alphaCut_eq_fuzzyAlphaInterval`,
  `FuzzySet.IsAdmissibleFuzzySet.alphaCut_extensionMembership_eq_fuzzyAlphaInterval`.
- `FuzzySet.triangularMembership`, `FuzzySet.continuous_triangularMembership`,
  `FuzzySet.isAdmissibleFuzzySet_triangularMembership`,
  `FuzzySet.isFuzzyBoundedBetween_triangularMembership`,
  `FuzzySet.alphaCut_triangularMembership_eq_Icc`.
- `FuzzySet.fuzzyAddAlphaCut`, `FuzzySet.fuzzySubAlphaCut`, `FuzzySet.fuzzyMulAlphaCut`,
  `FuzzySet.fuzzyDivAlphaCut`, `FuzzySet.add_mem_fuzzyAddAlphaCut`,
  `FuzzySet.sub_mem_fuzzySubAlphaCut`, `FuzzySet.mul_mem_fuzzyMulAlphaCut`,
  `FuzzySet.div_mem_fuzzyDivAlphaCut`, `FuzzySet.fuzzySubAlphaCut_self_ne_singleton_zero`,
  `FuzzySet.exists_neg_mem_fuzzyMulAlphaCut_self`,
  `FuzzySet.fuzzyDivAlphaCut_self_ne_singleton_one`.

## References

* Zadeh, L. A. (1965), Fuzzy sets, Information and Control 8(3), 338-353 (foundational fuzzy set
  theory and extension principle)
* Nguyen, H. T. (1978), A note on the extension principle for fuzzy sets, J. Math. Anal. Appl.
  64(2), 369-380 (alpha-cut commutation theorem mentioned in annotations and docstring)
* Dubois, D. & Prade, H. (1980), Fuzzy Sets and Systems: Theory and Applications, Academic Press
  (triangular fuzzy numbers and fuzzy interval arithmetic)
* Klir, G. J. & Yuan, B. (1995), Fuzzy Sets and Fuzzy Logic: Theory and Applications, Prentice
  Hall (standard textbook reference for fuzzy numbers and alpha-cuts)
* Huidrom Malemnganbi, M. Kuber Singh, *Leakage Inventory Model without shortages under fuzzy
  parameters*, arXiv:2202.09286 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FuzzySet

section FuzzyThresholdOrderings

variable {α : Type*}

/-- A fuzzy variable `(μ, Z)` satisfies the lower threshold condition `z̃ ≥ a` if `μ z = 0` for all
`z ∈ Z` with `z < a`. -/
def IsFuzzyGe [LT α] (μ : α → ℝ) (Z : Set α) (a : α) : Prop := ∀ z ∈ Z, z < a → μ z = 0

/-- Definitional unfolding of `IsFuzzyGe`. -/
@[simp, grind =] lemma isFuzzyGe_iff [LT α] {μ : α → ℝ} {Z : Set α} {a : α} :
    IsFuzzyGe μ Z a ↔ ∀ z ∈ Z, z < a → μ z = 0 := Iff.rfl

/-- A fuzzy variable `(μ, Z)` satisfies the upper threshold condition `z̃ ≤ a` if `μ z = 0` for all
`z ∈ Z` with `a < z`. -/
def IsFuzzyLe [LT α] (μ : α → ℝ) (Z : Set α) (a : α) : Prop := ∀ z ∈ Z, a < z → μ z = 0

/-- Definitional unfolding of `IsFuzzyLe`. -/
@[simp, grind =] lemma isFuzzyLe_iff [LT α] {μ : α → ℝ} {Z : Set α} {a : α} :
    IsFuzzyLe μ Z a ↔ ∀ z ∈ Z, a < z → μ z = 0 := Iff.rfl

/-- A fuzzy variable `(μ, Z)` is bounded between `a_min` and `a_max` if both `IsFuzzyGe μ Z a_min`
and `IsFuzzyLe μ Z a_max` hold. -/
def IsFuzzyBoundedBetween [LT α] (μ : α → ℝ) (Z : Set α) (a_min a_max : α) : Prop :=
  IsFuzzyGe μ Z a_min ∧ IsFuzzyLe μ Z a_max

/-- Definitional unfolding of `IsFuzzyBoundedBetween`. -/
@[simp, grind =] lemma isFuzzyBoundedBetween_iff [LT α] {μ : α → ℝ} {Z : Set α}
    {a_min a_max : α} :
    IsFuzzyBoundedBetween μ Z a_min a_max ↔ IsFuzzyGe μ Z a_min ∧ IsFuzzyLe μ Z a_max := Iff.rfl

/-- In a linearly ordered topological space with closed order intervals, `IsFuzzyGe μ Z a` holds
for a unit-interval-valued membership function `μ` if and only if `a ≤ z` for all
`z ∈ alphaCut μ Z 0`. -/
theorem isFuzzyGe_iff_forall_mem_alphaCut_zero [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] {μ : α → ℝ} {Z : Set α} (hvalid : IsUnitIntervalValued μ Z) (a : α) :
    IsFuzzyGe μ Z a ↔ ∀ z ∈ alphaCut μ Z 0, a ≤ z := by
  rw [alphaCut_zero]
  refine ⟨fun hge ↦ isClosed_Ici.closure_subset_iff.mpr fun z hz ↦ ?_, fun hcut z hzZ hlt ↦ ?_⟩
  · rcases mem_fuzzySupport.mp hz with ⟨hzZ, hzpos⟩
    by_contra hlt; exact (ne_of_gt hzpos) (hge z hzZ (not_le.mp hlt))
  · by_contra hne
    exact (not_le.mpr hlt) (hcut z (subset_closure
      (mem_fuzzySupport.mpr ⟨hzZ, lt_of_le_of_ne (hvalid.nonneg hzZ) (Ne.symm hne)⟩)))

/-- In a linearly ordered topological space with closed order intervals, `IsFuzzyLe μ Z a` holds
for a unit-interval-valued membership function `μ` if and only if `z ≤ a` for all
`z ∈ alphaCut μ Z 0`. -/
theorem isFuzzyLe_iff_forall_mem_alphaCut_zero [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] {μ : α → ℝ} {Z : Set α} (hvalid : IsUnitIntervalValued μ Z) (a : α) :
    IsFuzzyLe μ Z a ↔ ∀ z ∈ alphaCut μ Z 0, z ≤ a := by
  rw [alphaCut_zero]
  refine ⟨fun hle ↦ isClosed_Iic.closure_subset_iff.mpr fun z hz ↦ ?_, fun hcut z hzZ hlt ↦ ?_⟩
  · rcases mem_fuzzySupport.mp hz with ⟨hzZ, hzpos⟩
    by_contra hlt; exact (ne_of_gt hzpos) (hle z hzZ (not_le.mp hlt))
  · by_contra hne
    exact (not_le.mpr hlt) (hcut z (subset_closure
      (mem_fuzzySupport.mpr ⟨hzZ, lt_of_le_of_ne (hvalid.nonneg hzZ) (Ne.symm hne)⟩)))

/-- In a linearly ordered topological space with closed order intervals,
`IsFuzzyBoundedBetween μ Z a_min a_max` holds for a unit-interval-valued membership function `μ` if
and only if `alphaCut μ Z 0 ⊆ Set.Icc a_min a_max`. -/
theorem isFuzzyBoundedBetween_iff_alphaCut_zero_subset_Icc [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] {μ : α → ℝ} {Z : Set α} (hvalid : IsUnitIntervalValued μ Z)
    (a_min a_max : α) :
    IsFuzzyBoundedBetween μ Z a_min a_max ↔ alphaCut μ Z 0 ⊆ Set.Icc a_min a_max := by
  rw [isFuzzyBoundedBetween_iff, isFuzzyGe_iff_forall_mem_alphaCut_zero hvalid,
    isFuzzyLe_iff_forall_mem_alphaCut_zero hvalid]
  exact ⟨fun ⟨h1, h2⟩ z hz ↦ ⟨h1 z hz, h2 z hz⟩,
    fun h ↦ ⟨fun z hz ↦ (h hz).1, fun z hz ↦ (h hz).2⟩⟩

/-- Non-vacuity witness for `IsFuzzyGe` on `ℝ`. -/
theorem exists_isFuzzyGe :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ) (a : ℝ), IsFuzzyGe μ Z a :=
  ⟨fun z ↦ max 0 z, Set.univ, 0, fun _ _ hz ↦ max_eq_left hz.le⟩

/-- Non-tautology witness for `IsFuzzyGe` on `ℝ`. -/
theorem exists_not_isFuzzyGe :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ) (a : ℝ), ¬ IsFuzzyGe μ Z a :=
  ⟨fun _ ↦ 1, Set.univ, 0, fun h ↦ one_ne_zero (h (-1) (Set.mem_univ _) (by norm_num))⟩

/-- Non-vacuity witness for `IsFuzzyLe` on `ℝ`. -/
theorem exists_isFuzzyLe :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ) (a : ℝ), IsFuzzyLe μ Z a :=
  ⟨fun z ↦ max 0 (-z), Set.univ, 0, fun _ _ hz ↦ max_eq_left (neg_nonpos.mpr hz.le)⟩

/-- Non-tautology witness for `IsFuzzyLe` on `ℝ`. -/
theorem exists_not_isFuzzyLe :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ) (a : ℝ), ¬ IsFuzzyLe μ Z a :=
  ⟨fun _ ↦ 1, Set.univ, 0, fun h ↦ one_ne_zero (h 1 (Set.mem_univ _) zero_lt_one)⟩

/-- Non-vacuity witness for `IsFuzzyBoundedBetween` on `ℝ`. -/
theorem exists_isFuzzyBoundedBetween :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ) (aMin aMax : ℝ), IsFuzzyBoundedBetween μ Z aMin aMax :=
  ⟨tentMembership, Set.univ, -1, 1,
    ⟨fun _ _ hz ↦ by
      rw [tentMembership_apply, abs_of_neg (by linarith)]; exact max_eq_left (by linarith),
     fun _ _ hz ↦ by
      rw [tentMembership_apply, abs_of_pos (by linarith)]; exact max_eq_left (by linarith)⟩⟩

/-- Non-tautology witness for `IsFuzzyBoundedBetween` on `ℝ`. -/
theorem exists_not_isFuzzyBoundedBetween :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ) (aMin aMax : ℝ), ¬ IsFuzzyBoundedBetween μ Z aMin aMax :=
  ⟨fun _ ↦ 1, Set.univ, -1, 1,
    fun h ↦ one_ne_zero (h.2 2 (Set.mem_univ _) (by norm_num))⟩

end FuzzyThresholdOrderings

section AdmissibleFuzzySets

variable {α E : Type*}

/-- A fuzzy set `(μ, Z)` on a topological real module `E` is admissible if `Z` is nonempty, closed,
compact, and convex, every positive superlevel set `{z : E | z ∈ Z ∧ a ≤ μ z}` (`a > 0`) is closed,
`μ` defines a convex and unit-interval-valued fuzzy set on `Z`, and `μ` attains grade `1` at some
point `z₀ ∈ Z`. -/
class IsAdmissibleFuzzySet [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (μ : E → ℝ) (Z : Set E) : Prop extends IsUnitIntervalValued μ Z where
  /-- The underlying domain `Z` is nonempty. -/
  domain_nonempty : Z.Nonempty
  /-- The underlying domain `Z` is closed. -/
  domain_isClosed : IsClosed Z
  /-- The underlying domain `Z` is compact. -/
  domain_isCompact : IsCompact Z
  /-- The underlying domain `Z` is convex. -/
  domain_convex : Convex ℝ Z
  /-- Every positive superlevel set `{z : E | z ∈ Z ∧ a ≤ μ z}` (`0 < a`) is closed. -/
  isClosed_superlevel : ∀ a : ℝ, 0 < a → IsClosed {z : E | z ∈ Z ∧ a ≤ μ z}
  /-- The membership function `μ` defines a convex fuzzy set on `Z`. -/
  convex_fuzzy : IsConvexFuzzySet μ Z
  /-- The membership function `μ` attains `1` at some point in `Z`. -/
  exists_eq_one : ∃ z₀ ∈ Z, μ z₀ = 1

/-- The worst-case lower bound `sInf (g '' S)` of `g : α → ℝ` over a subset `S : Set α`. -/
noncomputable def lowerBound (g : α → ℝ) (S : Set α) : ℝ := sInf (g '' S)

/-- Evaluation formula for `lowerBound`. -/
@[simp, grind =] lemma lowerBound_apply (g : α → ℝ) (S : Set α) :
    lowerBound g S = sInf (g '' S) := rfl

/-- The worst-case upper bound `sSup (g '' S)` of `g : α → ℝ` over a subset `S : Set α`. -/
noncomputable def upperBound (g : α → ℝ) (S : Set α) : ℝ := sSup (g '' S)

/-- Evaluation formula for `upperBound`. -/
@[simp, grind =] lemma upperBound_apply (g : α → ℝ) (S : Set α) :
    upperBound g S = sSup (g '' S) := rfl

/-- The worst-case interval `Set.Icc (lowerBound g S) (upperBound g S)` of `g` over `S`. -/
noncomputable def fuzzyAlphaInterval (g : α → ℝ) (S : Set α) : Set ℝ :=
  Set.Icc (lowerBound g S) (upperBound g S)

/-- Definitional unfolding of `fuzzyAlphaInterval`. -/
lemma fuzzyAlphaInterval_def (g : α → ℝ) (S : Set α) :
    fuzzyAlphaInterval g S = Set.Icc (lowerBound g S) (upperBound g S) := rfl

/-- Membership characterization for `fuzzyAlphaInterval g S`. -/
@[simp, grind =] lemma mem_fuzzyAlphaInterval_iff {g : α → ℝ} {S : Set α} {y : ℝ} :
    y ∈ fuzzyAlphaInterval g S ↔ lowerBound g S ≤ y ∧ y ≤ upperBound g S := Iff.rfl

variable [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- Every topological $\alpha$-cut of an admissible fuzzy set `(μ, Z)` is compact. -/
theorem IsAdmissibleFuzzySet.isCompact_alphaCut {μ : E → ℝ} {Z : Set E}
    (hadm : IsAdmissibleFuzzySet μ Z) (a : ℝ) : IsCompact (alphaCut μ Z a) :=
  hadm.domain_isCompact.of_isClosed_subset
    (isClosed_alphaCut_of_isClosed_superlevel hadm.isClosed_superlevel a)
    (alphaCut_subset_domain hadm.domain_isClosed a)

/-- Every topological $\alpha$-cut of an admissible fuzzy set `(μ, Z)` at level `a ≤ 1` is
nonempty. -/
theorem IsAdmissibleFuzzySet.nonempty_alphaCut {μ : E → ℝ} {Z : Set E}
    (hadm : IsAdmissibleFuzzySet μ Z) {a : ℝ} (ha1 : a ≤ 1) : (alphaCut μ Z a).Nonempty := by
  obtain ⟨z₀, hz₀Z, hμ₀⟩ := hadm.exists_eq_one
  exact ⟨z₀, alphaCut_antitone μ Z ha1 ((mem_alphaCut_of_pos one_pos).mpr ⟨hz₀Z, hμ₀.symm.le⟩)⟩

/-- In a topological real module with continuous addition and continuous constant scalar
multiplication, every topological $\alpha$-cut of an admissible fuzzy set `(μ, Z)` is convex. -/
theorem IsAdmissibleFuzzySet.convex_alphaCut [ContinuousAdd E] [ContinuousConstSMul ℝ E]
    {μ : E → ℝ} {Z : Set E} (hadm : IsAdmissibleFuzzySet μ Z) (a : ℝ) :
    Convex ℝ (alphaCut μ Z a) :=
  FuzzySet.convex_alphaCut hadm.domain_convex hadm.convex_fuzzy a

/-- On an admissible fuzzy set `(μ, Z)`, any real-valued function `u : E → ℝ` continuous on `Z`
attains its `lowerBound` on `alphaCut μ Z a` for every `a ≤ 1`. -/
theorem exists_mem_alphaCut_eq_lowerBound {μ : E → ℝ} {Z : Set E}
    (hadm : IsAdmissibleFuzzySet μ Z) {u : E → ℝ} (hu : ContinuousOn u Z) {a : ℝ} (ha1 : a ≤ 1) :
    ∃ z_min ∈ alphaCut μ Z a, u z_min = lowerBound u (alphaCut μ Z a) :=
  ((hadm.isCompact_alphaCut a).image_of_continuousOn
    (hu.mono (alphaCut_subset_domain hadm.domain_isClosed a))).sInf_mem
      ((hadm.nonempty_alphaCut ha1).image u)

/-- On an admissible fuzzy set `(μ, Z)`, any real-valued function `u : E → ℝ` continuous on `Z`
attains its `upperBound` on `alphaCut μ Z a` for every `a ≤ 1`. -/
theorem exists_mem_alphaCut_eq_upperBound {μ : E → ℝ} {Z : Set E}
    (hadm : IsAdmissibleFuzzySet μ Z) {u : E → ℝ} (hu : ContinuousOn u Z) {a : ℝ} (ha1 : a ≤ 1) :
    ∃ z_max ∈ alphaCut μ Z a, u z_max = upperBound u (alphaCut μ Z a) :=
  ((hadm.isCompact_alphaCut a).image_of_continuousOn
    (hu.mono (alphaCut_subset_domain hadm.domain_isClosed a))).sSup_mem
      ((hadm.nonempty_alphaCut ha1).image u)

private lemma isConnected_of_convex [ContinuousAdd E] [ContinuousSMul ℝ E] {s : Set E}
    (hs : Convex ℝ s) (hne : s.Nonempty) : IsConnected s := by
  refine ⟨hne, fun u v hu hv hsu ⟨x, hxs, hxu⟩ ⟨y, hys, hyv⟩ ↦ ?_⟩
  let g : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hg : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn
  have hgIcc : g '' Set.Icc (0 : ℝ) 1 ⊆ s := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact hs hxs hys (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  obtain ⟨z, hz, hzuv⟩ := (isPreconnected_Icc.image g hg) u v hu hv (hgIcc.trans hsu)
    ⟨x, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [g]⟩, hxu⟩
    ⟨y, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [g]⟩, hyv⟩
  exact ⟨z, hgIcc hz, hzuv⟩

/-- Interval function-set identity: for an admissible fuzzy set `(μ, Z)` on a topological real
module `E` with continuous addition and scalar multiplication and `u : E → ℝ` continuous on `Z`,
the image of `alphaCut μ Z a` (`a ≤ 1`) under `u` is `fuzzyAlphaInterval u (alphaCut μ Z a)`. -/
theorem image_alphaCut_eq_fuzzyAlphaInterval [ContinuousAdd E] [ContinuousSMul ℝ E]
    {μ : E → ℝ} {Z : Set E} (hadm : IsAdmissibleFuzzySet μ Z) {u : E → ℝ} (hu : ContinuousOn u Z)
    {a : ℝ} (ha1 : a ≤ 1) :
    u '' alphaCut μ Z a = fuzzyAlphaInterval u (alphaCut μ Z a) := by
  have hu_cut : ContinuousOn u (alphaCut μ Z a) :=
    hu.mono (alphaCut_subset_domain hadm.domain_isClosed a)
  have h_img_compact : IsCompact (u '' alphaCut μ Z a) :=
    (hadm.isCompact_alphaCut a).image_of_continuousOn hu_cut
  exact eq_Icc_csInf_csSup_of_connected_bdd_closed
    ((isConnected_of_convex (hadm.convex_alphaCut a) (hadm.nonempty_alphaCut ha1)).image u hu_cut)
    h_img_compact.bddBelow h_img_compact.bddAbove h_img_compact.isClosed

/-- Fullér–Zadeh interval extension theorem: for an admissible fuzzy set `(μ, Z)` on a topological
real module `E` with continuous addition and scalar multiplication, `u : E → ℝ` continuous on `Z`,
and `a ∈ [0, 1]`, the $\alpha$-cut of `extensionMembership μ Z u` equals
`fuzzyAlphaInterval u (alphaCut μ Z a)`. -/
theorem IsAdmissibleFuzzySet.alphaCut_extensionMembership_eq_fuzzyAlphaInterval
    [ContinuousAdd E] [ContinuousSMul ℝ E] {μ : E → ℝ} {Z : Set E}
    (hadm : IsAdmissibleFuzzySet μ Z) {u : E → ℝ} (hu : ContinuousOn u Z) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) :
    alphaCut (extensionMembership μ Z u) Set.univ a = fuzzyAlphaInterval u (alphaCut μ Z a) := by
  rw [alphaCut_extensionMembership_eq_image_of_isClosed_superlevel hadm.domain_isClosed
    (hadm.isCompact_alphaCut 0) hadm.toIsUnitIntervalValued hadm.isClosed_superlevel hu ha0,
    image_alphaCut_eq_fuzzyAlphaInterval hadm hu ha1]

end AdmissibleFuzzySets

section TriangularFuzzyNumbers

/-- The asymmetric triangular membership function on `ℝ` with left endpoint `z_L`, mode `z_M`, and
right endpoint `z_R`. -/
noncomputable def triangularMembership (z_L z_M z_R z : ℝ) : ℝ :=
  max 0 (min ((z - z_L) / (z_M - z_L)) ((z_R - z) / (z_R - z_M)))

/-- Evaluation formula for `triangularMembership`. -/
@[simp, grind =] lemma triangularMembership_apply (z_L z_M z_R z : ℝ) :
    triangularMembership z_L z_M z_R z =
      max 0 (min ((z - z_L) / (z_M - z_L)) ((z_R - z) / (z_R - z_M))) := rfl

/-- The asymmetric triangular membership function `triangularMembership z_L z_M z_R` is continuous
on `ℝ`. -/
theorem continuous_triangularMembership (z_L z_M z_R : ℝ) :
    Continuous (triangularMembership z_L z_M z_R) :=
  continuous_const.max
    (((continuous_id.sub continuous_const).div_const (z_M - z_L)).min
      ((continuous_const.sub continuous_id).div_const (z_R - z_M)))

private lemma triangularMembership_ge_iff {z_L z_M z_R a z : ℝ} (hLM : z_L < z_M) (hMR : z_M < z_R)
    (ha : 0 < a) :
    a ≤ triangularMembership z_L z_M z_R z ↔
      z ∈ Set.Icc (z_L + a * (z_M - z_L)) (z_R - a * (z_R - z_M)) := by
  rw [triangularMembership_apply, le_max_iff, Set.mem_Icc, or_iff_right (not_le.mpr ha),
    le_min_iff, le_div_iff₀ (sub_pos.mpr hLM), le_div_iff₀ (sub_pos.mpr hMR)]
  exact ⟨fun ⟨hL, hR⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hL, hR⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- For `z_L < z_M < z_R`, `triangularMembership z_L z_M z_R` defines an admissible fuzzy set on
`Set.Icc z_L z_R`. -/
theorem isAdmissibleFuzzySet_triangularMembership {z_L z_M z_R : ℝ} (hLM : z_L < z_M)
    (hMR : z_M < z_R) :
    IsAdmissibleFuzzySet (triangularMembership z_L z_M z_R) (Set.Icc z_L z_R) := by
  have h1 : 0 < z_M - z_L := sub_pos.mpr hLM
  have h2 : 0 < z_R - z_M := sub_pos.mpr hMR
  refine
    { mem_Icc := fun z _ ↦ ?_
      domain_nonempty := Set.nonempty_Icc.mpr (hLM.trans hMR).le
      domain_isClosed := isClosed_Icc
      domain_isCompact := isCompact_Icc
      domain_convex := convex_Icc z_L z_R
      isClosed_superlevel := fun _ _ ↦
        (continuous_triangularMembership z_L z_M z_R).continuousOn.preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      convex_fuzzy := ?_
      exists_eq_one := ⟨z_M, ⟨hLM.le, hMR.le⟩, ?_⟩ }
  · rw [triangularMembership_apply]
    refine ⟨le_max_left 0 _, max_le zero_le_one ?_⟩
    by_cases hzM : z ≤ z_M
    · exact (min_le_left _ _).trans ((div_le_one h1).mpr (by linarith))
    · exact (min_le_right _ _).trans ((div_le_one h2).mpr (by linarith))
  · rw [isConvexFuzzySet_iff_forall_convex_superlevel (convex_Icc z_L z_R)]; intro a
    by_cases ha : 0 < a
    · have h_eq : {z : ℝ | z ∈ Set.Icc z_L z_R ∧ a ≤ triangularMembership z_L z_M z_R z} =
          Set.Icc z_L z_R ∩ Set.Icc (z_L + a * (z_M - z_L)) (z_R - a * (z_R - z_M)) := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        rw [triangularMembership_ge_iff hLM hMR ha]
      rw [h_eq]; exact (convex_Icc _ _).inter (convex_Icc _ _)
    · have h_eq : {z : ℝ | z ∈ Set.Icc z_L z_R ∧ a ≤ triangularMembership z_L z_M z_R z} =
          Set.Icc z_L z_R := by
        ext z; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp, triangularMembership_apply]
        exact fun _ ↦ (not_lt.mp ha).trans (le_max_left 0 _)
      rw [h_eq]; exact convex_Icc z_L z_R
  · rw [triangularMembership_apply, div_self (ne_of_gt h1), div_self (ne_of_gt h2), min_self,
      max_eq_right zero_le_one]

/-- For `z_L < z_M < z_R` and `a ∈ [0, 1]`, the topological $\alpha$-cut of
`triangularMembership z_L z_M z_R` on `Set.Icc z_L z_R` is
`Set.Icc (z_L + a * (z_M - z_L)) (z_R - a * (z_R - z_M))`. -/
theorem alphaCut_triangularMembership_eq_Icc {z_L z_M z_R a : ℝ} (hLM : z_L < z_M)
    (hMR : z_M < z_R) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    alphaCut (triangularMembership z_L z_M z_R) (Set.Icc z_L z_R) a =
      Set.Icc (z_L + a * (z_M - z_L)) (z_R - a * (z_R - z_M)) := by
  have h1 : 0 < z_M - z_L := sub_pos.mpr hLM
  have h2 : 0 < z_R - z_M := sub_pos.mpr hMR
  by_cases ha : 0 < a
  · rw [alphaCut_of_pos ha]; ext z; rw [Set.mem_ofPred_eq, triangularMembership_ge_iff hLM hMR ha]
    simp only [Set.mem_Icc, and_iff_right_iff_imp]
    exact fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩
  · obtain rfl : a = 0 := le_antisymm (not_lt.mp ha) ha0
    rw [alphaCut_zero]
    have hsupp : fuzzySupport (triangularMembership z_L z_M z_R) (Set.Icc z_L z_R) =
        Set.Ioo z_L z_R := by
      ext z
      simp only [mem_fuzzySupport, triangularMembership_apply, lt_max_iff, lt_irrefl, false_or,
        lt_min_iff, div_pos_iff_of_pos_right h1, div_pos_iff_of_pos_right h2, sub_pos, Set.mem_Icc,
        Set.mem_Ioo]
      exact ⟨fun ⟨_, hL, hR⟩ ↦ ⟨hL, hR⟩, fun ⟨hL, hR⟩ ↦ ⟨⟨hL.le, hR.le⟩, hL, hR⟩⟩
    rw [hsupp, closure_Ioo (ne_of_lt (hLM.trans hMR))]; ring_nf

/-- For `z_L < z_M < z_R`, `triangularMembership z_L z_M z_R` on `Set.Icc z_L z_R` is bounded
between `z_L` and `z_R`. -/
theorem isFuzzyBoundedBetween_triangularMembership {z_L z_M z_R : ℝ} (hLM : z_L < z_M)
    (hMR : z_M < z_R) :
    IsFuzzyBoundedBetween (triangularMembership z_L z_M z_R) (Set.Icc z_L z_R) z_L z_R := by
  rw [isFuzzyBoundedBetween_iff_alphaCut_zero_subset_Icc
    (isAdmissibleFuzzySet_triangularMembership hLM hMR).toIsUnitIntervalValued,
    alphaCut_triangularMembership_eq_Icc hLM hMR le_rfl zero_le_one]
  simp

/-- Non-vacuity witness for `IsAdmissibleFuzzySet` on `ℝ`. -/
theorem exists_isAdmissibleFuzzySet :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ), IsAdmissibleFuzzySet μ Z :=
  ⟨triangularMembership (-1) 0 1, Set.Icc (-1) 1,
    isAdmissibleFuzzySet_triangularMembership (by norm_num) (by norm_num)⟩

/-- Non-tautology witness for `IsAdmissibleFuzzySet` on `ℝ`. -/
theorem exists_not_isAdmissibleFuzzySet :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ), ¬ IsAdmissibleFuzzySet μ Z :=
  ⟨fun _ ↦ 0, Set.Icc 0 1,
    fun h ↦ by rcases h.exists_eq_one with ⟨_, _, h1⟩; norm_num at h1⟩

end TriangularFuzzyNumbers

section WorstCaseIntervalArithmetic

variable {α : Type*}

/-- Worst-case addition interval of `g₁, g₂ : α → ℝ` on `S : Set α`. -/
noncomputable def fuzzyAddAlphaCut (g₁ g₂ : α → ℝ) (S : Set α) : Set ℝ :=
  Set.Icc (lowerBound g₁ S + lowerBound g₂ S) (upperBound g₁ S + upperBound g₂ S)

/-- Definitional unfolding of `fuzzyAddAlphaCut`. -/
lemma fuzzyAddAlphaCut_def (g₁ g₂ : α → ℝ) (S : Set α) :
    fuzzyAddAlphaCut g₁ g₂ S =
      Set.Icc (lowerBound g₁ S + lowerBound g₂ S) (upperBound g₁ S + upperBound g₂ S) := rfl

/-- Membership characterization for `fuzzyAddAlphaCut`. -/
@[simp, grind =] lemma mem_fuzzyAddAlphaCut_iff {g₁ g₂ : α → ℝ} {S : Set α} {y : ℝ} :
    y ∈ fuzzyAddAlphaCut g₁ g₂ S ↔
      lowerBound g₁ S + lowerBound g₂ S ≤ y ∧ y ≤ upperBound g₁ S + upperBound g₂ S := Iff.rfl

/-- Worst-case subtraction interval of `g₁, g₂ : α → ℝ` on `S : Set α`. -/
noncomputable def fuzzySubAlphaCut (g₁ g₂ : α → ℝ) (S : Set α) : Set ℝ :=
  Set.Icc (lowerBound g₁ S - upperBound g₂ S) (upperBound g₁ S - lowerBound g₂ S)

/-- Definitional unfolding of `fuzzySubAlphaCut`. -/
lemma fuzzySubAlphaCut_def (g₁ g₂ : α → ℝ) (S : Set α) :
    fuzzySubAlphaCut g₁ g₂ S =
      Set.Icc (lowerBound g₁ S - upperBound g₂ S) (upperBound g₁ S - lowerBound g₂ S) := rfl

/-- Membership characterization for `fuzzySubAlphaCut`. -/
@[simp, grind =] lemma mem_fuzzySubAlphaCut_iff {g₁ g₂ : α → ℝ} {S : Set α} {y : ℝ} :
    y ∈ fuzzySubAlphaCut g₁ g₂ S ↔
      lowerBound g₁ S - upperBound g₂ S ≤ y ∧ y ≤ upperBound g₁ S - lowerBound g₂ S := Iff.rfl

/-- Worst-case multiplication interval of `g₁, g₂ : α → ℝ` on `S : Set α` via the four corner
products. -/
noncomputable def fuzzyMulAlphaCut (g₁ g₂ : α → ℝ) (S : Set α) : Set ℝ :=
  let l₁ := lowerBound g₁ S; let u₁ := upperBound g₁ S
  let l₂ := lowerBound g₂ S; let u₂ := upperBound g₂ S
  Set.Icc (min (min (l₁ * l₂) (l₁ * u₂)) (min (u₁ * l₂) (u₁ * u₂)))
          (max (max (l₁ * l₂) (l₁ * u₂)) (max (u₁ * l₂) (u₁ * u₂)))

/-- Definitional unfolding of `fuzzyMulAlphaCut`. -/
lemma fuzzyMulAlphaCut_def (g₁ g₂ : α → ℝ) (S : Set α) :
    fuzzyMulAlphaCut g₁ g₂ S =
      Set.Icc
        (min (min (lowerBound g₁ S * lowerBound g₂ S) (lowerBound g₁ S * upperBound g₂ S))
          (min (upperBound g₁ S * lowerBound g₂ S) (upperBound g₁ S * upperBound g₂ S)))
        (max (max (lowerBound g₁ S * lowerBound g₂ S) (lowerBound g₁ S * upperBound g₂ S))
          (max (upperBound g₁ S * lowerBound g₂ S) (upperBound g₁ S * upperBound g₂ S))) := rfl

/-- Membership characterization for `fuzzyMulAlphaCut`. -/
@[simp, grind =] lemma mem_fuzzyMulAlphaCut_iff {g₁ g₂ : α → ℝ} {S : Set α} {y : ℝ} :
    y ∈ fuzzyMulAlphaCut g₁ g₂ S ↔
      min (min (lowerBound g₁ S * lowerBound g₂ S) (lowerBound g₁ S * upperBound g₂ S))
          (min (upperBound g₁ S * lowerBound g₂ S) (upperBound g₁ S * upperBound g₂ S)) ≤ y ∧
        y ≤ max (max (lowerBound g₁ S * lowerBound g₂ S) (lowerBound g₁ S * upperBound g₂ S))
          (max (upperBound g₁ S * lowerBound g₂ S) (upperBound g₁ S * upperBound g₂ S)) := Iff.rfl

/-- Worst-case division interval of `g₁, g₂ : α → ℝ` on `S : Set α` via the four corner
quotients. -/
noncomputable def fuzzyDivAlphaCut (g₁ g₂ : α → ℝ) (S : Set α) : Set ℝ :=
  let l₁ := lowerBound g₁ S; let u₁ := upperBound g₁ S
  let l₂ := lowerBound g₂ S; let u₂ := upperBound g₂ S
  Set.Icc (min (min (l₁ / l₂) (l₁ / u₂)) (min (u₁ / l₂) (u₁ / u₂)))
          (max (max (l₁ / l₂) (l₁ / u₂)) (max (u₁ / l₂) (u₁ / u₂)))

/-- Definitional unfolding of `fuzzyDivAlphaCut`. -/
lemma fuzzyDivAlphaCut_def (g₁ g₂ : α → ℝ) (S : Set α) :
    fuzzyDivAlphaCut g₁ g₂ S =
      Set.Icc
        (min (min (lowerBound g₁ S / lowerBound g₂ S) (lowerBound g₁ S / upperBound g₂ S))
          (min (upperBound g₁ S / lowerBound g₂ S) (upperBound g₁ S / upperBound g₂ S)))
        (max (max (lowerBound g₁ S / lowerBound g₂ S) (lowerBound g₁ S / upperBound g₂ S))
          (max (upperBound g₁ S / lowerBound g₂ S) (upperBound g₁ S / upperBound g₂ S))) := rfl

/-- Membership characterization for `fuzzyDivAlphaCut`. -/
@[simp, grind =] lemma mem_fuzzyDivAlphaCut_iff {g₁ g₂ : α → ℝ} {S : Set α} {y : ℝ} :
    y ∈ fuzzyDivAlphaCut g₁ g₂ S ↔
      min (min (lowerBound g₁ S / lowerBound g₂ S) (lowerBound g₁ S / upperBound g₂ S))
          (min (upperBound g₁ S / lowerBound g₂ S) (upperBound g₁ S / upperBound g₂ S)) ≤ y ∧
        y ≤ max (max (lowerBound g₁ S / lowerBound g₂ S) (lowerBound g₁ S / upperBound g₂ S))
          (max (upperBound g₁ S / lowerBound g₂ S) (upperBound g₁ S / upperBound g₂ S)) := Iff.rfl

/-- Soundness of worst-case addition: when `g₁ '' S` and `g₂ '' S` are bounded below and above,
`g₁ z + g₂ z ∈ fuzzyAddAlphaCut g₁ g₂ S` for all `z ∈ S`. -/
theorem add_mem_fuzzyAddAlphaCut {g₁ g₂ : α → ℝ} {S : Set α}
    (hb₁ : BddBelow (g₁ '' S)) (hu₁ : BddAbove (g₁ '' S))
    (hb₂ : BddBelow (g₂ '' S)) (hu₂ : BddAbove (g₂ '' S)) {z : α} (hz : z ∈ S) :
    g₁ z + g₂ z ∈ fuzzyAddAlphaCut g₁ g₂ S :=
  ⟨add_le_add (csInf_le hb₁ ⟨z, hz, rfl⟩) (csInf_le hb₂ ⟨z, hz, rfl⟩),
   add_le_add (le_csSup hu₁ ⟨z, hz, rfl⟩) (le_csSup hu₂ ⟨z, hz, rfl⟩)⟩

/-- Soundness of worst-case subtraction: when `g₁ '' S` and `g₂ '' S` are bounded below and above,
`g₁ z - g₂ z ∈ fuzzySubAlphaCut g₁ g₂ S` for all `z ∈ S`. -/
theorem sub_mem_fuzzySubAlphaCut {g₁ g₂ : α → ℝ} {S : Set α}
    (hb₁ : BddBelow (g₁ '' S)) (hu₁ : BddAbove (g₁ '' S))
    (hb₂ : BddBelow (g₂ '' S)) (hu₂ : BddAbove (g₂ '' S)) {z : α} (hz : z ∈ S) :
    g₁ z - g₂ z ∈ fuzzySubAlphaCut g₁ g₂ S :=
  ⟨sub_le_sub (csInf_le hb₁ ⟨z, hz, rfl⟩) (le_csSup hu₂ ⟨z, hz, rfl⟩),
   sub_le_sub (le_csSup hu₁ ⟨z, hz, rfl⟩) (csInf_le hb₂ ⟨z, hz, rfl⟩)⟩

private lemma mul_mem_Icc_min_max {l₁ u₁ l₂ u₂ x y : ℝ} (hx1 : l₁ ≤ x) (hx2 : x ≤ u₁)
    (hy1 : l₂ ≤ y) (hy2 : y ≤ u₂) :
    x * y ∈ Set.Icc
      (min (min (l₁ * l₂) (l₁ * u₂)) (min (u₁ * l₂) (u₁ * u₂)))
      (max (max (l₁ * l₂) (l₁ * u₂)) (max (u₁ * l₂) (u₁ * u₂))) := by
  have hxy : min (l₁ * y) (u₁ * y) ≤ x * y ∧ x * y ≤ max (l₁ * y) (u₁ * y) := by
    by_cases hy : 0 ≤ y
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hy),
        (mul_le_mul_of_nonneg_right hx2 hy).trans (le_max_right _ _)⟩
    · have hy' : y ≤ 0 := le_of_not_ge hy
      exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hy'),
        (mul_le_mul_of_nonpos_right hx1 hy').trans (le_max_left _ _)⟩
  have hleft (c : ℝ) : min (c * l₂) (c * u₂) ≤ c * y ∧ c * y ≤ max (c * l₂) (c * u₂) := by
    by_cases hc : 0 ≤ c
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 hc),
        (mul_le_mul_of_nonneg_left hy2 hc).trans (le_max_right _ _)⟩
    · have hc' : c ≤ 0 := le_of_not_ge hc
      exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 hc'),
        (mul_le_mul_of_nonpos_left hy1 hc').trans (le_max_left _ _)⟩
  exact ⟨(min_le_min (hleft l₁).1 (hleft u₁).1).trans hxy.1,
    hxy.2.trans (max_le_max (hleft l₁).2 (hleft u₁).2)⟩

/-- Soundness of worst-case multiplication: when `g₁ '' S` and `g₂ '' S` are bounded below and
above, `g₁ z * g₂ z ∈ fuzzyMulAlphaCut g₁ g₂ S` for all `z ∈ S`. -/
theorem mul_mem_fuzzyMulAlphaCut {g₁ g₂ : α → ℝ} {S : Set α}
    (hb₁ : BddBelow (g₁ '' S)) (hu₁ : BddAbove (g₁ '' S))
    (hb₂ : BddBelow (g₂ '' S)) (hu₂ : BddAbove (g₂ '' S)) {z : α} (hz : z ∈ S) :
    g₁ z * g₂ z ∈ fuzzyMulAlphaCut g₁ g₂ S :=
  mul_mem_Icc_min_max (csInf_le hb₁ ⟨z, hz, rfl⟩) (le_csSup hu₁ ⟨z, hz, rfl⟩)
    (csInf_le hb₂ ⟨z, hz, rfl⟩) (le_csSup hu₂ ⟨z, hz, rfl⟩)

/-- Soundness of worst-case division: when `g₁ '' S` and `g₂ '' S` are bounded below and above and
`0 ∉ fuzzyAlphaInterval g₂ S`, `g₁ z / g₂ z ∈ fuzzyDivAlphaCut g₁ g₂ S` for all `z ∈ S`. -/
theorem div_mem_fuzzyDivAlphaCut {g₁ g₂ : α → ℝ} {S : Set α}
    (hb₁ : BddBelow (g₁ '' S)) (hu₁ : BddAbove (g₁ '' S))
    (hb₂ : BddBelow (g₂ '' S)) (hu₂ : BddAbove (g₂ '' S))
    (h0 : (0 : ℝ) ∉ fuzzyAlphaInterval g₂ S) {z : α} (hz : z ∈ S) :
    g₁ z / g₂ z ∈ fuzzyDivAlphaCut g₁ g₂ S := by
  have hl₂ : lowerBound g₂ S ≤ g₂ z := csInf_le hb₂ ⟨z, hz, rfl⟩
  have hr₂ : g₂ z ≤ upperBound g₂ S := le_csSup hu₂ ⟨z, hz, rfl⟩
  have hinv : (upperBound g₂ S)⁻¹ ≤ (g₂ z)⁻¹ ∧ (g₂ z)⁻¹ ≤ (lowerBound g₂ S)⁻¹ := by
    rw [mem_fuzzyAlphaInterval_iff, not_and_or, not_le, not_le] at h0
    rcases h0 with hpos | hneg
    · exact ⟨inv_anti₀ (hpos.trans_le hl₂) hr₂, inv_anti₀ hpos hl₂⟩
    · exact ⟨(inv_le_inv_of_neg hneg (hr₂.trans_lt hneg)).mpr hr₂,
        (inv_le_inv_of_neg (hr₂.trans_lt hneg) ((hl₂.trans hr₂).trans_lt hneg)).mpr hl₂⟩
  have hmul := mul_mem_Icc_min_max (csInf_le hb₁ ⟨z, hz, rfl⟩) (le_csSup hu₁ ⟨z, hz, rfl⟩)
    hinv.1 hinv.2
  simp only [div_eq_mul_inv, fuzzyDivAlphaCut_def] at hmul ⊢
  rw [min_comm (lowerBound g₁ S * (lowerBound g₂ S)⁻¹),
    min_comm (upperBound g₁ S * (lowerBound g₂ S)⁻¹),
    max_comm (lowerBound g₁ S * (lowerBound g₂ S)⁻¹),
    max_comm (upperBound g₁ S * (lowerBound g₂ S)⁻¹)]
  exact hmul

/-- Non-cancellation of worst-case self-subtraction: if `lowerBound g S < upperBound g S`, then
`fuzzySubAlphaCut g g S ≠ {0}`. -/
theorem fuzzySubAlphaCut_self_ne_singleton_zero {g : α → ℝ} {S : Set α}
    (hlt : lowerBound g S < upperBound g S) :
    fuzzySubAlphaCut g g S ≠ {0} := by
  intro h_eq
  have hmem : upperBound g S - lowerBound g S ∈ fuzzySubAlphaCut g g S := ⟨by linarith, le_rfl⟩
  rw [h_eq, Set.mem_singleton_iff] at hmem; linarith

/-- Non-positivity of zero-straddling worst-case self-multiplication: if
`lowerBound g S < 0 < upperBound g S`, then `fuzzyMulAlphaCut g g S` contains a strictly negative
element. -/
theorem exists_neg_mem_fuzzyMulAlphaCut_self {g : α → ℝ} {S : Set α}
    (hl : lowerBound g S < 0) (hu : 0 < upperBound g S) :
    ∃ w ∈ fuzzyMulAlphaCut g g S, w < 0 :=
  ⟨lowerBound g S * upperBound g S,
    ⟨(min_le_left _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩,
    mul_neg_of_neg_of_pos hl hu⟩

/-- Non-cancellation of worst-case self-division: if `0 < lowerBound g S < upperBound g S`, then
`fuzzyDivAlphaCut g g S ≠ {1}`. -/
theorem fuzzyDivAlphaCut_self_ne_singleton_one {g : α → ℝ} {S : Set α}
    (hl : 0 < lowerBound g S) (hlt : lowerBound g S < upperBound g S) :
    fuzzyDivAlphaCut g g S ≠ {1} := by
  intro h_eq
  have hmem : upperBound g S / lowerBound g S ∈ fuzzyDivAlphaCut g g S :=
    ⟨(min_le_left _ _).trans ((min_le_left _ _).trans
      (div_le_div_of_nonneg_right hlt.le hl.le)),
     (le_max_left _ _).trans (le_max_right _ _)⟩
  rw [h_eq, Set.mem_singleton_iff] at hmem
  linarith [(one_lt_div hl).mpr hlt]

end WorstCaseIntervalArithmetic

end FuzzySet
