module

public import Mathlib.Topology.MetricSpace.Infsep
public import Mathlib.Topology.MetricSpace.MetricSeparated

/-!
# Separated Sets, Uniformly Separated Sets, and Maximal Nets

This module develops the theory of non-strict `s`-separated sets (`Metric.IsSeparatedBy`) and
uniformly separated sets (`Metric.IsUniformlySeparated`) in pseudometric spaces, bridges them to
Mathlib's strict separation (`Metric.IsSeparated`) and infimum separation (`Set.infsep`,
`Set.einfsep`), proves Zorn's maximal `s`-separated extension theorem yielding relatively dense
open-ball `s`-nets and monotone dense exhaustions of ascending covers, and provides nontrivial
positive and negative witnesses on `ℝ`.

## Main declarations

* `Metric.IsSeparatedBy`, `Metric.isSeparatedBy_def`, `Metric.isSeparatedBy_iff`: non-strict
  `s`-separation predicate `Γ.Pairwise fun x y ↦ s ≤ dist x y` on a pseudometric space.
* `Metric.IsUniformlySeparated`, `Metric.isUniformlySeparated_def`,
  `Metric.isUniformlySeparated_iff`: existence of a positive separation threshold `0 < s`.
* `Metric.IsSeparatedBy.disjoint_ball`, `Metric.IsSeparatedBy.eq_of_mem_ball`: disjointness of
  open balls of radius `r` with `2 * r ≤ s` around distinct points of an `s`-separated set.
* `Metric.IsSeparated.isSeparatedBy`, `Metric.IsSeparatedBy.isSeparated_of_lt`,
  `Metric.isUniformlySeparated_iff_exists_isSeparated`: bridges with Mathlib's strict
  `Metric.IsSeparated`.
* `Metric.isSeparatedBy_iff_le_sInf_dist`, `Metric.isUniformlySeparated_iff_sInf_dist_pos`,
  `Metric.isSeparatedBy_iff_le_infsep`, `Metric.isUniformlySeparated_iff_infsep_pos`,
  `Metric.isUniformlySeparated_iff_einfsep_pos`: exact infimum characterizations.
* `Metric.exists_superset_maximal_isSeparatedBy`, `Metric.exists_maximal_isSeparatedBy`:
  Zorn maximal `s`-separated extension and existence of relatively dense `s`-nets.
* `Metric.exists_monotone_isSeparatedBy_exhaustion`: nested `δ k`-separated net exhaustion of a
  monotone cover `C: ℕ → Set X` whose union is dense in `⋃ k, C k`.
* `Metric.isSeparatedBy_one_range_intCast`, `Metric.isUniformlySeparated_range_intCast`,
  `Metric.not_isUniformlySeparated_Ioo`, `Metric.not_isUniformlySeparated_Ioo_zero_one`:
  nontrivial positive and negative witnesses on `ℝ`.

## Source correspondence

* — `Metric.IsSeparatedBy`, `Metric.IsUniformlySeparated`,
  `Metric.exists_superset_maximal_isSeparatedBy`, `Metric.exists_monotone_isSeparatedBy_exhaustion`.
* — `Metric.IsSeparatedBy`, `Metric.isSeparatedBy_def`,
  `Metric.isSeparatedBy_iff`, `Metric.IsUniformlySeparated`, `Metric.isUniformlySeparated_def`,
  `Metric.isUniformlySeparated_iff`.
* — `Metric.IsSeparatedBy.empty`,
  `Metric.IsSeparatedBy.singleton`, `Metric.IsSeparatedBy.of_subsingleton`,
  `Metric.IsSeparatedBy.subset`, `Metric.IsSeparatedBy.anti`, `Metric.IsUniformlySeparated.empty`,
  `Metric.IsUniformlySeparated.singleton`, `Metric.IsUniformlySeparated.subset`,
  `Metric.IsSeparatedBy.isUniformlySeparated`, `Metric.IsSeparatedBy.disjoint_ball`,
  `Metric.IsSeparatedBy.eq_of_mem_ball`.
* — `Metric.IsSeparated.isSeparatedBy`,
  `Metric.IsSeparatedBy.isSeparated_of_lt`, `Metric.isUniformlySeparated_iff_exists_isSeparated`,
  `Metric.isSeparatedBy_iff_le_sInf_dist`, `Metric.isUniformlySeparated_iff_sInf_dist_pos`,
  `Metric.isSeparatedBy_iff_le_infsep`, `Metric.isUniformlySeparated_iff_infsep_pos`,
  `Metric.isUniformlySeparated_iff_einfsep_pos`.
* — `Metric.exists_superset_maximal_isSeparatedBy`,
  `Metric.exists_maximal_isSeparatedBy`.
* —
  `Metric.exists_monotone_isSeparatedBy_exhaustion`.
* — `Metric.isSeparatedBy_one_range_intCast`,
  `Metric.isUniformlySeparated_range_intCast`, `Metric.not_isUniformlySeparated_Ioo`,
  `Metric.not_isUniformlySeparated_Ioo_zero_one`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace Metric

section Definitions

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `Γ` of a pseudometric space is *`s`-separated* if any two distinct elements of `Γ`
have distance at least `s`. -/
def IsSeparatedBy (s : ℝ) (Γ : Set X) : Prop :=
  Γ.Pairwise fun x y ↦ s ≤ dist x y

/-- Explicit equational unfolding of `Metric.IsSeparatedBy`. -/
lemma isSeparatedBy_def (s : ℝ) (Γ : Set X) :
    IsSeparatedBy s Γ = Γ.Pairwise fun x y ↦ s ≤ dist x y :=
  rfl

/-- A subset `Γ` is `s`-separated if and only if every pair of distinct points `x, y ∈ Γ` satisfies
`s ≤ dist x y`. -/
@[simp, grind =]
lemma isSeparatedBy_iff {s : ℝ} {Γ : Set X} :
    IsSeparatedBy s Γ ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, x ≠ y → s ≤ dist x y :=
  Iff.rfl

/-- A subset `Γ` of a pseudometric space is *uniformly separated* if it is `s`-separated for some
strictly positive threshold `s > 0`. -/
def IsUniformlySeparated (Γ : Set X) : Prop :=
  ∃ s : ℝ, 0 < s ∧ IsSeparatedBy s Γ

/-- Explicit equational unfolding of `Metric.IsUniformlySeparated`. -/
lemma isUniformlySeparated_def (Γ : Set X) :
    IsUniformlySeparated Γ = ∃ s : ℝ, 0 < s ∧ IsSeparatedBy s Γ :=
  rfl

/-- A subset `Γ` is uniformly separated if and only if there exists `s > 0` such that `Γ` is
`s`-separated. -/
@[grind =]
lemma isUniformlySeparated_iff {Γ : Set X} :
    IsUniformlySeparated Γ ↔ ∃ s : ℝ, 0 < s ∧ IsSeparatedBy s Γ :=
  Iff.rfl

end Definitions

section BasicAPI

variable {X : Type*} [PseudoMetricSpace X] {s s₁ s₂ r : ℝ} {x y z : X} {Γ Γ₁ Γ₂ : Set X}

/-- The empty set is `s`-separated for every threshold `s`. -/
@[grind .]
protected lemma IsSeparatedBy.empty : IsSeparatedBy s (∅ : Set X) :=
  pairwise_empty _

/-- Every singleton set is `s`-separated for every threshold `s`. -/
@[grind .]
protected lemma IsSeparatedBy.singleton : IsSeparatedBy s ({x} : Set X) :=
  pairwise_singleton _ _

/-- Every subsingleton set is `s`-separated for every threshold `s`. -/
lemma IsSeparatedBy.of_subsingleton (hΓ : Γ.Subsingleton) : IsSeparatedBy s Γ :=
  hΓ.pairwise _

/-- Every subset of a pseudometric space is `s`-separated whenever `s ≤ 0`. -/
lemma IsSeparatedBy.of_nonpos (hs : s ≤ 0) : IsSeparatedBy s Γ :=
  fun _ _ _ _ _ ↦ hs.trans dist_nonneg

/-- Any subset of an `s`-separated set is `s`-separated. -/
lemma IsSeparatedBy.subset (hΓ : IsSeparatedBy s Γ₂) (h : Γ₁ ⊆ Γ₂) : IsSeparatedBy s Γ₁ :=
  hΓ.mono h

/-- If `Γ` is `s₂`-separated and `s₁ ≤ s₂`, then `Γ` is `s₁`-separated. -/
lemma IsSeparatedBy.anti (hΓ : IsSeparatedBy s₂ Γ) (hs : s₁ ≤ s₂) : IsSeparatedBy s₁ Γ :=
  fun _ hx _ hy hne ↦ hs.trans (hΓ hx hy hne)

/-- Characterization of `s`-separation for `insert x Γ`. -/
lemma isSeparatedBy_insert :
    IsSeparatedBy s (insert x Γ) ↔ IsSeparatedBy s Γ ∧ ∀ y ∈ Γ, x ≠ y → s ≤ dist x y :=
  have : Std.Symm (α := X) (fun a b ↦ s ≤ dist a b) := by simp [symm_def, dist_comm]
  pairwise_insert_of_symm

/-- Characterization of `s`-separation for `insert x Γ` when `x ∉ Γ`. -/
lemma isSeparatedBy_insert_of_notMem (hx : x ∉ Γ) :
    IsSeparatedBy s (insert x Γ) ↔ IsSeparatedBy s Γ ∧ ∀ y ∈ Γ, s ≤ dist x y :=
  have : Std.Symm (α := X) (fun a b ↦ s ≤ dist a b) := by simp [symm_def, dist_comm]
  pairwise_insert_of_symm_of_notMem hx

/-- An `s`-separated set with `0 < s` is uniformly separated. -/
lemma IsSeparatedBy.isUniformlySeparated (hΓ : IsSeparatedBy s Γ) (hs : 0 < s) :
    IsUniformlySeparated Γ :=
  ⟨s, hs, hΓ⟩

/-- The empty set is uniformly separated. -/
@[simp, grind .]
protected lemma IsUniformlySeparated.empty : IsUniformlySeparated (∅ : Set X) :=
  ⟨1, one_pos, .empty⟩

/-- Every singleton set is uniformly separated. -/
@[simp, grind .]
protected lemma IsUniformlySeparated.singleton : IsUniformlySeparated ({x} : Set X) :=
  ⟨1, one_pos, .singleton⟩

/-- Every subsingleton set is uniformly separated. -/
lemma IsUniformlySeparated.of_subsingleton (hΓ : Γ.Subsingleton) : IsUniformlySeparated Γ :=
  ⟨1, one_pos, .of_subsingleton hΓ⟩

/-- Any subset of a uniformly separated set is uniformly separated. -/
lemma IsUniformlySeparated.subset (hΓ : IsUniformlySeparated Γ₂) (h : Γ₁ ⊆ Γ₂) :
    IsUniformlySeparated Γ₁ :=
  let ⟨s, hs, hsep⟩ := hΓ
  ⟨s, hs, hsep.subset h⟩

/-- Distinct points of an `s`-separated set have disjoint open balls of radius `r` whenever
`2 * r ≤ s`. -/
lemma IsSeparatedBy.disjoint_ball (hΓ : IsSeparatedBy s Γ) (hx : x ∈ Γ) (hy : y ∈ Γ)
    (hne : x ≠ y) (hr : 2 * r ≤ s) : Disjoint (ball x r) (ball y r) := by
  refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
  have h1 : dist z x < r := mem_ball.mp hzx
  have h2 : dist z y < r := mem_ball.mp hzy
  have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  rw [dist_comm x z] at htri
  linarith [hΓ hx hy hne]

/-- If a point `z` lies in both `ball x r` and `ball y r` for `x, y ∈ Γ` with `Γ` `s`-separated
and `2 * r ≤ s`, then `x = y`. -/
lemma IsSeparatedBy.eq_of_mem_ball (hΓ : IsSeparatedBy s Γ) (hx : x ∈ Γ) (hy : y ∈ Γ)
    (hzx : z ∈ ball x r) (hzy : z ∈ ball y r) (hr : 2 * r ≤ s) : x = y := by
  by_contra hne
  exact Set.disjoint_left.mp (hΓ.disjoint_ball hx hy hne hr) hzx hzy

end BasicAPI

section Bridges

variable {X : Type*} [PseudoMetricSpace X] {s t : ℝ} {Γ : Set X}

/-- Strict separation `Metric.IsSeparated (ENNReal.ofReal s) Γ` implies non-strict separation
`Metric.IsSeparatedBy s Γ`. -/
lemma IsSeparated.isSeparatedBy (hΓ : IsSeparated (ENNReal.ofReal s) Γ) : IsSeparatedBy s Γ := by
  intro x hx y hy hne
  have hlt : ENNReal.ofReal s < ENNReal.ofReal (dist x y) := by
    simpa only [edist_dist] using hΓ hx hy hne
  by_cases hs : s ≤ 0
  · exact hs.trans dist_nonneg
  · push Not at hs
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le).mp hlt).le

/-- Non-strict separation `Metric.IsSeparatedBy s Γ` implies strict separation at every
nonnegative threshold `t < s`. -/
lemma IsSeparatedBy.isSeparated_of_lt (hΓ : IsSeparatedBy s Γ) (ht : 0 ≤ t) (hts : t < s) :
    IsSeparated (ENNReal.ofReal t) Γ := by
  intro x hx y hy hne
  have hdist : t < dist x y := hts.trans_le (hΓ hx hy hne)
  rw [edist_dist]
  exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt hdist)).mpr hdist

/-- A set is uniformly separated if and only if it is strictly `ε`-separated in the sense of
`Metric.IsSeparated` for some `ε > 0` in `ℝ≥0∞`. -/
theorem isUniformlySeparated_iff_exists_isSeparated :
    IsUniformlySeparated Γ ↔ ∃ ε : ℝ≥0∞, 0 < ε ∧ IsSeparated ε Γ := by
  constructor
  · rintro ⟨s, hs, hsep⟩
    refine ⟨ENNReal.ofReal (s / 2), ENNReal.ofReal_pos.mpr (half_pos hs), ?_⟩
    exact hsep.isSeparated_of_lt (half_pos hs).le (half_lt_self hs)
  · rintro ⟨ε, hε, hsep⟩
    have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
    have hmin_ne_top : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)
    refine ⟨(min ε 1).toReal, ENNReal.toReal_pos hmin_pos.ne' hmin_ne_top, ?_⟩
    have hle : ENNReal.ofReal (min ε 1).toReal ≤ ε := by
      rw [ENNReal.ofReal_toReal hmin_ne_top]
      exact min_le_left ε 1
    exact (hsep.anti hle).isSeparatedBy

/-- On a nontrivial set `Γ`, `s`-separation is equivalent to `s` being at most the infimum of all
pairwise distances between distinct points of `Γ`. -/
theorem isSeparatedBy_iff_le_sInf_dist (hΓ : Γ.Nontrivial) :
    IsSeparatedBy s Γ ↔ s ≤ sInf (Function.uncurry dist '' Γ.offDiag) := by
  have hne : (Function.uncurry dist '' Γ.offDiag).Nonempty :=
    (Set.offDiag_nonempty.mpr hΓ).image _
  have hbdd : BddBelow (Function.uncurry dist '' Γ.offDiag) :=
    ⟨0, by rintro _ ⟨p, -, rfl⟩; exact dist_nonneg⟩
  rw [le_csInf_iff hbdd hne, isSeparatedBy_iff]
  constructor
  · rintro hsep _ ⟨⟨x, y⟩, ⟨hx, hy, hne'⟩, rfl⟩
    exact hsep x hx y hy hne'
  · intro h x hx y hy hne'
    exact h (dist x y) ⟨(x, y), ⟨hx, hy, hne'⟩, rfl⟩

/-- A nontrivial set `Γ` is uniformly separated if and only if the infimum of all pairwise
distances between distinct points of `Γ` is strictly positive. -/
theorem isUniformlySeparated_iff_sInf_dist_pos (hΓ : Γ.Nontrivial) :
    IsUniformlySeparated Γ ↔ 0 < sInf (Function.uncurry dist '' Γ.offDiag) := by
  constructor
  · rintro ⟨s, hs, hsep⟩
    exact hs.trans_le ((isSeparatedBy_iff_le_sInf_dist hΓ).mp hsep)
  · intro hpos
    exact ⟨_, hpos, (isSeparatedBy_iff_le_sInf_dist hΓ).mpr le_rfl⟩

/-- On a nontrivial set `Γ`, `s`-separation is equivalent to `s ≤ Γ.infsep`. -/
theorem isSeparatedBy_iff_le_infsep (hΓ : Γ.Nontrivial) :
    IsSeparatedBy s Γ ↔ s ≤ Γ.infsep :=
  hΓ.le_infsep_iff.symm

/-- A nontrivial set `Γ` is uniformly separated if and only if `0 < Γ.infsep`. -/
theorem isUniformlySeparated_iff_infsep_pos (hΓ : Γ.Nontrivial) :
    IsUniformlySeparated Γ ↔ 0 < Γ.infsep := by
  constructor
  · rintro ⟨s, hs, hsep⟩
    exact hs.trans_le ((isSeparatedBy_iff_le_infsep hΓ).mp hsep)
  · intro hpos
    exact ⟨Γ.infsep, hpos, (isSeparatedBy_iff_le_infsep hΓ).mpr le_rfl⟩

/-- Every set `Γ` in a pseudometric space is uniformly separated if and only if its extended
infimum separation `Γ.einfsep` is strictly positive. -/
theorem isUniformlySeparated_iff_einfsep_pos :
    IsUniformlySeparated Γ ↔ 0 < Γ.einfsep := by
  by_cases hΓ : Γ.Nontrivial
  · rw [isUniformlySeparated_iff_infsep_pos hΓ, Set.infsep_pos]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_top_iff_ne_top.mpr hΓ.einfsep_ne_top⟩⟩
  · rw [Set.not_nontrivial_iff] at hΓ
    simp [IsUniformlySeparated.of_subsingleton hΓ, hΓ.einfsep]

end Bridges

section MaximalNets

variable {X : Type*} [PseudoMetricSpace X]

/-- **Zorn maximal `s`-separated extension**: every `s`-separated subset `A ⊆ C` (with `0 < s`)
extends to an `s`-separated subset `B` with `A ⊆ B ⊆ C` whose open `s`-balls cover `C`. -/
theorem exists_superset_maximal_isSeparatedBy {A C : Set X} {s : ℝ}
    (hs : 0 < s) (hAC : A ⊆ C) (hA : IsSeparatedBy s A) :
    ∃ B : Set X, A ⊆ B ∧ B ⊆ C ∧ IsSeparatedBy s B ∧ C ⊆ ⋃ b ∈ B, ball b s := by
  let S : Set (Set X) := {B : Set X | A ⊆ B ∧ B ⊆ C ∧ IsSeparatedBy s B}
  have hA_mem : A ∈ S := ⟨Subset.rfl, hAC, hA⟩
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ B ∈ c, B ⊆ ub := by
    intro c hcS hc hcne
    refine ⟨⋃₀ c, ⟨?_, sUnion_subset fun B hB ↦ (hcS hB).2.1, ?_⟩,
      fun B hB ↦ subset_sUnion_of_mem hB⟩
    · rcases hcne with ⟨B₀, hB₀⟩
      exact (hcS hB₀).1.trans (subset_sUnion_of_mem hB₀)
    · rintro x ⟨B₁, hB₁, hx⟩ y ⟨B₂, hB₂, hy⟩ hne
      rcases hc.total hB₁ hB₂ with h12 | h21
      · exact (hcS hB₂).2.2 (h12 hx) hy hne
      · exact (hcS hB₁).2.2 hx (h21 hy) hne
  obtain ⟨B, -, hmax⟩ := zorn_subset_nonempty S hchain A hA_mem
  rcases hmax.prop with ⟨hAB, hBC, hBsep⟩
  refine ⟨B, hAB, hBC, hBsep, fun c hc ↦ ?_⟩
  by_cases hcB : c ∈ B
  · exact mem_iUnion₂.mpr ⟨c, hcB, mem_ball_self hs⟩
  · by_contra hnot
    have hfar : ∀ b ∈ B, s ≤ dist c b := by
      intro b hb
      by_contra hlt
      push Not at hlt
      exact hnot (mem_iUnion₂.mpr ⟨b, hb, mem_ball.mpr hlt⟩)
    have hins_mem : insert c B ∈ S := by
      refine ⟨hAB.trans (subset_insert c B), insert_subset hc hBC, ?_⟩
      exact (isSeparatedBy_insert_of_notMem hcB).mpr ⟨hBsep, hfar⟩
    have hsub : insert c B ⊆ B := hmax.le_of_ge hins_mem (subset_insert c B)
    exact hcB (hsub (mem_insert c B))

/-- Every subset `C` of a pseudometric space contains an `s`-separated subset `B ⊆ C` (for any
`0 < s`) whose open `s`-balls cover `C`, and `B` is nonempty whenever `C` is nonempty. -/
theorem exists_maximal_isSeparatedBy {C : Set X} {s : ℝ} (hs : 0 < s) :
    ∃ B : Set X, B ⊆ C ∧ IsSeparatedBy s B ∧ C ⊆ ⋃ b ∈ B, ball b s ∧
      (C.Nonempty → B.Nonempty) := by
  obtain ⟨B, -, hBC, hsep, hcov⟩ :=
    exists_superset_maximal_isSeparatedBy hs (empty_subset C) .empty
  refine ⟨B, hBC, hsep, hcov, fun ⟨x, hx⟩ ↦ ?_⟩
  rcases mem_iUnion₂.mp (hcov hx) with ⟨b, hb, -⟩
  exact ⟨b, hb⟩

/-- **Nested dense exhaustion by separated nets**: given an ascending cover `C : ℕ → Set X` and
an antitone positive scale sequence `δ : ℕ → ℝ` tending to `0`, there exists a monotone sequence
`Γ : ℕ → Set X` such that each `Γ k ⊆ C k` is a `δ k`-separated open-ball `δ k`-net of `C k`
(nonempty whenever `C k` is nonempty) and `⋃ k, C k ⊆ closure (⋃ k, Γ k)`. -/
theorem exists_monotone_isSeparatedBy_exhaustion
    {C : ℕ → Set X} {δ : ℕ → ℝ}
    (hC : Monotone C) (hδ_anti : Antitone δ)
    (hδ_pos : ∀ k, 0 < δ k) (hδ_lim : Tendsto δ atTop (𝓝 0)) :
    ∃ Γ : ℕ → Set X,
      Monotone Γ ∧
      (∀ k, Γ k ⊆ C k) ∧
      (∀ k, IsSeparatedBy (δ k) (Γ k)) ∧
      (∀ k, C k ⊆ ⋃ x ∈ Γ k, ball x (δ k)) ∧
      (∀ k, (C k).Nonempty → (Γ k).Nonempty) ∧
      (⋃ k, C k) ⊆ closure (⋃ k, Γ k) := by
  let P (k : ℕ) := {B : Set X // B ⊆ C k ∧ IsSeparatedBy (δ k) B ∧ C k ⊆ ⋃ x ∈ B, ball x (δ k)}
  have h0 : ∃ B : Set X, B ⊆ C 0 ∧ IsSeparatedBy (δ 0) B ∧ C 0 ⊆ ⋃ x ∈ B, ball x (δ 0) := by
    obtain ⟨B, hBC, hsep, hcov, -⟩ := exists_maximal_isSeparatedBy (C := C 0) (hδ_pos 0)
    exact ⟨B, hBC, hsep, hcov⟩
  let step : ∀ k, P k → P (k + 1) := fun k Bk ↦
    let hex := exists_superset_maximal_isSeparatedBy (hδ_pos (k + 1))
      (Bk.property.1.trans (hC (Nat.le_succ k)))
      (Bk.property.2.1.anti (hδ_anti (Nat.le_succ k)))
    ⟨Classical.choose hex,
      (Classical.choose_spec hex).2.1,
      (Classical.choose_spec hex).2.2.1,
      (Classical.choose_spec hex).2.2.2⟩
  let seq : ∀ k, P k := Nat.rec ⟨Classical.choose h0, Classical.choose_spec h0⟩ step
  have hsucc : ∀ k, (seq k).val ⊆ (seq (k + 1)).val := fun k ↦ by
    dsimp only [seq, step]
    exact (Classical.choose_spec (exists_superset_maximal_isSeparatedBy (hδ_pos (k + 1))
      ((seq k).property.1.trans (hC (Nat.le_succ k)))
      ((seq k).property.2.1.anti (hδ_anti (Nat.le_succ k))))).1
  refine ⟨fun k ↦ (seq k).val, monotone_nat_of_le_succ hsucc,
    fun k ↦ (seq k).property.1, fun k ↦ (seq k).property.2.1, fun k ↦ (seq k).property.2.2, ?_, ?_⟩
  · intro k ⟨x, hx⟩
    rcases mem_iUnion₂.mp ((seq k).property.2.2 hx) with ⟨b, hb, -⟩
    exact ⟨b, hb⟩
  · intro x hx
    rcases mem_iUnion.mp hx with ⟨k₀, hxk₀⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hδ_lim) ε hε
    let k := max k₀ N
    have hxk : x ∈ C k := hC (le_max_left k₀ N) hxk₀
    rcases mem_iUnion₂.mp ((seq k).property.2.2 hxk) with ⟨y, hy, hxy⟩
    refine ⟨y, mem_iUnion.mpr ⟨k, hy⟩, ?_⟩
    have hδk : δ k < ε := by
      have h := hN k (le_max_right k₀ N)
      rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos k)] at h
      exact h
    exact (mem_ball.mp hxy).trans hδk

end MaximalNets

section Witnesses

/-- The integers `ℤ ⊆ ℝ` form a `1`-separated set. -/
theorem isSeparatedBy_one_range_intCast :
    IsSeparatedBy (1 : ℝ) (Set.range ((↑) : ℤ → ℝ)) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
  have hmn : m ≠ n := fun h ↦ hne (congrArg Int.cast h)
  have habs : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hmn)
  have habs' : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by exact_mod_cast habs
  rwa [Real.dist_eq]

/-- The integers `ℤ ⊆ ℝ` form a uniformly separated set. -/
theorem isUniformlySeparated_range_intCast :
    IsUniformlySeparated (Set.range ((↑) : ℤ → ℝ)) :=
  isSeparatedBy_one_range_intCast.isUniformlySeparated one_pos

/-- Every nonempty open interval `(a, b) ⊆ ℝ` fails to be uniformly separated. -/
theorem not_isUniformlySeparated_Ioo {a b : ℝ} (hab : a < b) :
    ¬ IsUniformlySeparated (Set.Ioo a b) := by
  rintro ⟨s, hs, hsep⟩
  let t : ℝ := min (s / 2) ((b - a) / 4)
  have ht_pos : 0 < t := lt_min (half_pos hs) (by linarith)
  have ht_s : t ≤ s / 2 := min_le_left _ _
  have ht_ba : t ≤ (b - a) / 4 := min_le_right _ _
  have hx : a + t ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hy : a + 2 * t ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hne : a + t ≠ a + 2 * t := by linarith
  have hdist : dist (a + t) (a + 2 * t) = t := by
    rw [Real.dist_eq]
    have : a + t - (a + 2 * t) = -t := by ring
    rw [this, abs_neg, abs_of_pos ht_pos]
  linarith [hsep hx hy hne]

/-- The open unit interval `(0, 1) ⊆ ℝ` is not uniformly separated. -/
theorem not_isUniformlySeparated_Ioo_zero_one :
    ¬ IsUniformlySeparated (Set.Ioo (0 : ℝ) 1) :=
  not_isUniformlySeparated_Ioo zero_lt_one

end Witnesses

end Metric
