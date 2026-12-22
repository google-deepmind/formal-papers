module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.Snowflaking

/-!
# Doubling Metric Spaces, Packing Duality, Properness, and Snowflaking

This module formalizes closed-ball doubling constants (`Metric.IsDoublingWith`) and doubling
pseudometric spaces (`Metric.IsDoubling`), their external-covering, open-ball, and packing-number
characterizations, multi-scale dyadic covering bounds, permanence under subspaces, finite products,
and snowflaking transforms $d \mapsto d^\alpha$ ($0 < \alpha \le 1$), total boundedness of bounded
subsets and properness of complete doubling spaces, and concrete positive and negative models
($\mathbb{R}$, Euclidean spaces $\mathbb{R}^d$, and bounded real sequences
$\ell^\infty(\mathbb{N}) = (\mathbb{N} \to_b \mathbb{R})$).

## Main declarations

* `Metric.IsDoublingWith`, `Metric.isDoublingWith_def`, `Metric.isDoublingWith_iff`: closed-ball
  doubling predicate with constant $N \in \mathbb{N}$ on a pseudometric space.
* `Metric.IsDoubling`, `Metric.isDoubling_iff`, `Metric.IsDoublingWith.isDoubling`: typeclass of
  doubling pseudometric spaces.
* `Metric.isDoublingWith_iff_externalCoveringNumber`, `Metric.IsDoublingWith.mono`,
  `Metric.IsDoublingWith.exists_finset_cover_pow`,
  `Metric.IsDoublingWith.externalCoveringNumber_closedBall_div_two_pow_le`: external covering
  characterization and $k$-fold dyadic covering bounds.
* `Metric.isDoubling_iff_exists_ball_cover`, `Metric.isDoubling_iff_packingNumber_le`: open-ball
  doubling and $(r/2)$-packing number characterizations of `Metric.IsDoubling`.
* `Metric.Subtype.instIsDoubling`, `Metric.Prod.instIsDoubling`, `Metric.Pi.instIsDoubling`,
  `Metric.Snowflaking.isDoubling_iff`, `Metric.Snowflaking.instIsDoubling`: subspace heredity,
  finite products, and snowflaking invariance of `Metric.IsDoubling`.
* `Metric.IsBounded.totallyBounded_of_isDoubling`,
  `Metric.properSpace_of_completeSpace_of_isDoubling`: total boundedness of bounded subsets in a
  doubling space and metric properness of complete doubling spaces.
* `Metric.isDoublingWith_two_real`, `Metric.Real.instIsDoubling`,
  `Metric.EuclideanSpace.instIsDoubling`,
  `Metric.not_isDoubling_boundedContinuousFunction_nat_real`: concrete nontrivial positive and
  negative witnesses on $\mathbb{R}$, $\mathbb{R}^d$, and $\mathbb{N} \to_b \mathbb{R}$.

## Source correspondence

* — `Metric.IsDoublingWith`, `Metric.IsDoubling`,
  `Metric.isDoubling_iff_exists_ball_cover`, `Metric.isDoubling_iff_packingNumber_le`,
  `Metric.properSpace_of_completeSpace_of_isDoubling`.
* — `Metric.IsDoublingWith`, `Metric.isDoublingWith_def`,
  `Metric.isDoublingWith_iff`, `Metric.IsDoubling`, `Metric.isDoubling_iff`,
  `Metric.IsDoublingWith.isDoubling`.
* —
  `Metric.isDoublingWith_iff_externalCoveringNumber`, `Metric.IsDoublingWith.mono`,
  `Metric.IsDoublingWith.exists_finset_cover_pow`,
  `Metric.IsDoublingWith.externalCoveringNumber_closedBall_div_two_pow_le`.
* — `Metric.isDoubling_iff_exists_ball_cover`,
  `Metric.isDoubling_iff_packingNumber_le`.
* — `Metric.Subtype.instIsDoubling`,
  `Metric.Prod.instIsDoubling`, `Metric.Pi.instIsDoubling`, `Metric.Snowflaking.isDoubling_iff`,
  `Metric.Snowflaking.instIsDoubling`, `Metric.IsBounded.totallyBounded_of_isDoubling`,
  `Metric.properSpace_of_completeSpace_of_isDoubling`, `Metric.isDoublingWith_two_real`,
  `Metric.Real.instIsDoubling`, `Metric.EuclideanSpace.instIsDoubling`,
  `Metric.not_isDoubling_boundedContinuousFunction_nat_real`.

## References

* Paz Hashash, Arkady Poliakovsky, *Fine properties of Besov functions $B^r_{q,\infty}$ in
  metric spaces*, arXiv:2603.12954 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Bornology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Metric

section Definitions

/-- A pseudometric space `X` is *metric doubling with constant `N`* if every closed ball
`closedBall x r` of positive radius `0 < r` can be covered by at most `N` closed balls of half
the radius `r / 2`. -/
def IsDoublingWith (N : ℕ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (x : X) {r : ℝ}, 0 < r →
    ∃ s : Finset X, s.card ≤ N ∧ closedBall x r ⊆ ⋃ y ∈ s, closedBall y (r / 2)

/-- Explicit equational unfolding of `Metric.IsDoublingWith`. -/
lemma isDoublingWith_def (N : ℕ) (X : Type*) [PseudoMetricSpace X] :
    IsDoublingWith N X =
      ∀ (x : X) {r : ℝ}, 0 < r →
        ∃ s : Finset X, s.card ≤ N ∧ closedBall x r ⊆ ⋃ y ∈ s, closedBall y (r / 2) :=
  rfl

/-- Characterization of `Metric.IsDoublingWith N X` by finite `(r / 2)`-closed-ball covers of
cardinality at most `N`. -/
@[simp, grind =]
lemma isDoublingWith_iff {N : ℕ} {X : Type*} [PseudoMetricSpace X] :
    IsDoublingWith N X ↔
      ∀ (x : X) {r : ℝ}, 0 < r →
        ∃ s : Finset X, s.card ≤ N ∧ closedBall x r ⊆ ⋃ y ∈ s, closedBall y (r / 2) :=
  Iff.rfl

/-- A pseudometric space `X` is *doubling* if there exists a natural number `N` such that `X` is
metric doubling with constant `N`. -/
class IsDoubling (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Existence of a closed-ball doubling constant `N : ℕ` for `X`. -/
  exists_isDoublingWith : ∃ N : ℕ, IsDoublingWith N X

/-- A pseudometric space `X` satisfies `Metric.IsDoubling` if and only if it satisfies
`Metric.IsDoublingWith N X` for some `N : ℕ`. -/
lemma isDoubling_iff {X : Type*} [PseudoMetricSpace X] :
    IsDoubling X ↔ ∃ N : ℕ, IsDoublingWith N X :=
  ⟨fun h ↦ h.exists_isDoublingWith, fun h ↦ ⟨h⟩⟩

/-- Every pseudometric space that is metric doubling with constant `N` is a doubling space. -/
lemma IsDoublingWith.isDoubling {N : ℕ} {X : Type*} [PseudoMetricSpace X]
    (h : IsDoublingWith N X) : IsDoubling X :=
  ⟨⟨N, h⟩⟩

end Definitions

section Multiscale

variable {X : Type*} [PseudoMetricSpace X] {N M : ℕ}

/-- A pseudometric space `X` is metric doubling with constant `N` if and only if for every center
`x : X` and every positive radius `r : ℝ≥0`, the external covering number of `closedBall x r` at
scale `r / 2` is at most `N`. -/
theorem isDoublingWith_iff_externalCoveringNumber :
    IsDoublingWith N X ↔
      ∀ (x : X) {r : ℝ≥0}, 0 < r → externalCoveringNumber (r / 2) (closedBall x r) ≤ N := by
  constructor
  · intro h x r hr
    have hr' : (0 : ℝ) < r := hr
    obtain ⟨s, hcard, hcov⟩ := h x hr'
    have hIsCov : IsCover (r / 2) (closedBall x r) (s : Set X) := by
      rw [isCover_iff_subset_iUnion_closedBall]
      simpa [NNReal.coe_div] using hcov
    calc externalCoveringNumber (r / 2) (closedBall x r)
      _ ≤ (s : Set X).encard := hIsCov.externalCoveringNumber_le_encard
      _ = s.card := Set.encard_coe_eq_coe_finsetCard s
      _ ≤ N := Nat.cast_le.mpr hcard
  · intro h x r hr
    lift r to ℝ≥0 using hr.le
    have hr₀ : 0 < r := hr
    have hext := h x hr₀
    unfold externalCoveringNumber at hext
    have hlt :
        (⨅ (C : Set X) (_ : IsCover (r / 2) (closedBall x r) C), C.encard) < (N : ℕ∞) + 1 :=
      lt_of_le_of_lt hext (ENat.lt_add_one_iff (ENat.natCast_ne_top N) |>.mpr le_rfl)
    simp only [iInf_lt_iff] at hlt
    obtain ⟨C, hC_cov, hC_card⟩ := hlt
    have hC_le : C.encard ≤ N := Order.le_of_lt_add_one hC_card
    have hC_fin : C.Finite :=
      Set.encard_lt_top_iff.mp (lt_of_le_of_lt hC_le (ENat.natCast_lt_top N))
    refine ⟨hC_fin.toFinset, ?_, ?_⟩
    · rw [hC_fin.encard_eq_coe_toFinset_card, Nat.cast_le] at hC_le
      exact hC_le
    · rw [isCover_iff_subset_iUnion_closedBall] at hC_cov
      simpa [NNReal.coe_div] using hC_cov

/-- Monotonicity of `Metric.IsDoublingWith` in the doubling constant: if `N ≤ M` and `X` is metric
doubling with constant `N`, then `X` is metric doubling with constant `M`. -/
theorem IsDoublingWith.mono (hNM : N ≤ M) (h : IsDoublingWith N X) : IsDoublingWith M X := by
  intro x r hr
  obtain ⟨s, hs_card, hs_cov⟩ := h x hr
  exact ⟨s, hs_card.trans hNM, hs_cov⟩

/-- Multi-scale dyadic closed-ball covering: if `X` is metric doubling with constant `N`, then for
every `k : ℕ`, `x : X`, and `0 < r`, `closedBall x r` can be covered by at most `N ^ k` closed
balls of radius `r / 2 ^ k`. -/
theorem IsDoublingWith.exists_finset_cover_pow (h : IsDoublingWith N X) (k : ℕ) (x : X) {r : ℝ}
    (hr : 0 < r) :
    ∃ s : Finset X, s.card ≤ N ^ k ∧ closedBall x r ⊆ ⋃ y ∈ s, closedBall y (r / 2 ^ k) := by
  induction k with
  | zero =>
    exact ⟨{x}, by simp, by simp⟩
  | succ k ih =>
    classical
    obtain ⟨s, hs_card, hs_cov⟩ := ih
    have hrk : 0 < r / 2 ^ k := by positivity
    choose t ht_card ht_cov using fun y : X ↦ h y hrk
    refine ⟨s.biUnion t, ?_, ?_⟩
    · calc (s.biUnion t).card
        _ ≤ ∑ y ∈ s, (t y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ s, N := Finset.sum_le_sum fun y _ ↦ ht_card y
        _ = s.card * N := by simp
        _ ≤ N ^ k * N := Nat.mul_le_mul_right N hs_card
        _ = N ^ (k + 1) := (pow_succ N k).symm
    · intro z hz
      rcases mem_iUnion₂.mp (hs_cov hz) with ⟨y, hy_mem, hz_ball⟩
      rcases mem_iUnion₂.mp (ht_cov y hz_ball) with ⟨w, hw_mem, hz_w⟩
      rw [div_div, ← pow_succ] at hz_w
      exact mem_iUnion₂.mpr ⟨w, Finset.mem_biUnion.mpr ⟨y, hy_mem, hw_mem⟩, hz_w⟩

/-- Multi-scale dyadic external covering bound: if `X` is metric doubling with constant `N`, then
for every `k : ℕ`, `x : X`, and positive `r : ℝ≥0`, the external covering number of
`closedBall x r` at scale `r / 2 ^ k` is at most `N ^ k`. -/
theorem IsDoublingWith.externalCoveringNumber_closedBall_div_two_pow_le (h : IsDoublingWith N X)
    (k : ℕ) (x : X) {r : ℝ≥0} (hr : 0 < r) :
    externalCoveringNumber (r / 2 ^ k) (closedBall x r) ≤ N ^ k := by
  have hr' : (0 : ℝ) < r := hr
  obtain ⟨s, hs_card, hs_cov⟩ := h.exists_finset_cover_pow k x hr'
  have hcov : IsCover (r / 2 ^ k) (closedBall x r) (s : Set X) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    simpa [NNReal.coe_div, NNReal.coe_pow] using hs_cov
  calc externalCoveringNumber (r / 2 ^ k) (closedBall x r)
    _ ≤ (s : Set X).encard := hcov.externalCoveringNumber_le_encard
    _ = s.card := Set.encard_coe_eq_coe_finsetCard s
    _ ≤ N ^ k := by exact_mod_cast hs_card

end Multiscale

section Characterizations

variable {X : Type*} [PseudoMetricSpace X]

/-- Open-ball characterization of doubling pseudometric spaces: `X` is doubling if and only if
there exists `M : ℕ` such that every open ball `ball x r` (`0 < r`) is covered by at most `M` open
balls of radius `r / 2`. -/
theorem isDoubling_iff_exists_ball_cover :
    IsDoubling X ↔
      ∃ M : ℕ, ∀ (x : X) {r : ℝ}, 0 < r →
        ∃ s : Finset X, s.card ≤ M ∧ ball x r ⊆ ⋃ y ∈ s, ball y (r / 2) := by
  rw [isDoubling_iff]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N ^ 2, fun x {r} hr ↦ ?_⟩
    obtain ⟨s, hs_card, hs_cov⟩ := hN.exists_finset_cover_pow 2 x hr
    refine ⟨s, hs_card, fun z hz ↦ ?_⟩
    rcases mem_iUnion₂.mp (hs_cov (ball_subset_closedBall hz)) with ⟨y, hy_mem, hz_y⟩
    refine mem_iUnion₂.mpr ⟨y, hy_mem, closedBall_subset_ball ?_ hz_y⟩
    linarith
  · rintro ⟨M, hM⟩
    refine ⟨M ^ 2, fun x {r} hr ↦ ?_⟩
    classical
    have hR : 0 < (3 / 2 : ℝ) * r := by positivity
    have hR2 : 0 < ((3 / 2 : ℝ) * r) / 2 := by positivity
    obtain ⟨s₁, hs₁_card, hs₁_cov⟩ := hM x hR
    choose s₂ hs₂_card hs₂_cov using fun y : X ↦ hM y hR2
    refine ⟨s₁.biUnion s₂, ?_, ?_⟩
    · calc (s₁.biUnion s₂).card
        _ ≤ ∑ y ∈ s₁, (s₂ y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ s₁, M := Finset.sum_le_sum fun y _ ↦ hs₂_card y
        _ = s₁.card * M := by simp
        _ ≤ M * M := Nat.mul_le_mul_right M hs₁_card
        _ = M ^ 2 := (sq M).symm
    · intro z hz
      have hz_open : z ∈ ball x ((3 / 2 : ℝ) * r) := closedBall_subset_ball (by linarith) hz
      rcases mem_iUnion₂.mp (hs₁_cov hz_open) with ⟨y, hy_mem, hz_y⟩
      rcases mem_iUnion₂.mp (hs₂_cov y hz_y) with ⟨w, hw_mem, hz_w⟩
      have hz_closed : z ∈ closedBall w (r / 2) :=
        closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz_w)
      exact mem_iUnion₂.mpr ⟨w, Finset.mem_biUnion.mpr ⟨y, hy_mem, hw_mem⟩, hz_closed⟩

/-- Packing-number characterization of doubling pseudometric spaces: `X` is doubling if and only if
there exists `M : ℕ` such that for every `x : X` and every positive `r : ℝ≥0`, the `(r / 2)`-packing
number of `closedBall x r` is at most `M`. -/
theorem isDoubling_iff_packingNumber_le :
    IsDoubling X ↔
      ∃ M : ℕ, ∀ (x : X) {r : ℝ≥0}, 0 < r →
        packingNumber (r / 2) (closedBall x r) ≤ M := by
  rw [isDoubling_iff]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N ^ 2, fun x {r} hr ↦ ?_⟩
    have h_eq : r / 2 = 2 * (r / 2 ^ 2) := by
      ext
      push_cast
      ring
    calc packingNumber (r / 2) (closedBall x r)
      _ = packingNumber (2 * (r / 2 ^ 2)) (closedBall x r) := by rw [h_eq]
      _ ≤ externalCoveringNumber (r / 2 ^ 2) (closedBall x r) :=
        packingNumber_two_mul_le_externalCoveringNumber (r / 2 ^ 2) (closedBall x r)
      _ ≤ (N : ℕ∞) ^ 2 := hN.externalCoveringNumber_closedBall_div_two_pow_le 2 x hr
      _ = ((N ^ 2 : ℕ) : ℕ∞) := by push_cast; rfl
  · rintro ⟨M, hM⟩
    refine ⟨M, isDoublingWith_iff_externalCoveringNumber.mpr fun x {r} hr ↦ ?_⟩
    calc externalCoveringNumber (r / 2) (closedBall x r)
      _ ≤ coveringNumber (r / 2) (closedBall x r) :=
        externalCoveringNumber_le_coveringNumber (r / 2) (closedBall x r)
      _ ≤ packingNumber (r / 2) (closedBall x r) :=
        coveringNumber_le_packingNumber (r / 2) (closedBall x r)
      _ ≤ M := hM x hr

end Characterizations

section PermanenceAndProperness

/-- Subspace heredity: every subtype of a doubling pseudometric space is doubling. -/
instance Subtype.instIsDoubling {X : Type*} [PseudoMetricSpace X] [IsDoubling X]
    (p : X → Prop) : IsDoubling (Subtype p) := by
  obtain ⟨M, hM⟩ := isDoubling_iff_packingNumber_le.mp ‹IsDoubling X›
  refine isDoubling_iff_packingNumber_le.mpr ⟨M, fun y {r} hr ↦ ?_⟩
  rw [packingNumber]
  refine iSup₂_le fun C hC_sub ↦ iSup_le fun hC_sep ↦ ?_
  have h_inj : InjOn (Subtype.val : Subtype p → X) C := Subtype.val_injective.injOn
  have h_sub_X : Subtype.val '' C ⊆ closedBall (y : X) r := by
    rintro _ ⟨z, hz, rfl⟩
    exact hC_sub hz
  have h_sep_X : IsSeparated ((r / 2 : ℝ≥0)) (Subtype.val '' C) := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hne
    have hne' : z₁ ≠ z₂ := fun h ↦ hne (congrArg Subtype.val h)
    exact hC_sep hz₁ hz₂ hne'
  calc C.encard
    _ = (Subtype.val '' C).encard := h_inj.encard_image.symm
    _ ≤ packingNumber (r / 2) (closedBall (y : X) r) := h_sep_X.encard_le_packingNumber h_sub_X
    _ ≤ M := hM y hr

/-- Binary product permanence: if `X` and `Y` are metric doubling with constants `N` and `M`, then
`X × Y` is metric doubling with constant `N * M`. -/
private lemma isDoublingWith_prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {N M : ℕ} (hX : IsDoublingWith N X) (hY : IsDoublingWith M Y) :
    IsDoublingWith (N * M) (X × Y) := by
  rintro ⟨x, y⟩ r hr
  obtain ⟨sX, hsX_card, hsX_cov⟩ := hX x hr
  obtain ⟨sY, hsY_card, hsY_cov⟩ := hY y hr
  refine ⟨sX ×ˢ sY, ?_, ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul hsX_card hsY_card
  · rintro ⟨u, v⟩ huv
    rw [← closedBall_prod_same, mem_prod] at huv
    rcases mem_iUnion₂.mp (hsX_cov huv.1) with ⟨a, ha, hua⟩
    rcases mem_iUnion₂.mp (hsY_cov huv.2) with ⟨b, hb, hvb⟩
    refine mem_iUnion₂.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
    rw [← closedBall_prod_same, mem_prod]
    exact ⟨hua, hvb⟩

/-- The product of two doubling pseudometric spaces is doubling. -/
instance Prod.instIsDoubling {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [IsDoubling X] [IsDoubling Y] : IsDoubling (X × Y) := by
  obtain ⟨N, hN⟩ := IsDoubling.exists_isDoublingWith (X := X)
  obtain ⟨M, hM⟩ := IsDoubling.exists_isDoublingWith (X := Y)
  exact (isDoublingWith_prod hN hM).isDoubling

/-- Every finite `Pi` product of doubling pseudometric spaces is doubling. -/
instance Pi.instIsDoubling {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, IsDoubling (X i)] : IsDoubling (∀ i, X i) := by
  classical
  choose N hN using fun i : ι ↦ IsDoubling.exists_isDoublingWith (X := X i)
  refine IsDoublingWith.isDoubling (N := ∏ i : ι, N i) fun x {r} hr ↦ ?_
  choose s hs_card hs_cov using fun i : ι ↦ hN i (x i) hr
  refine ⟨Fintype.piFinset s, ?_, ?_⟩
  · rw [Fintype.card_piFinset]
    exact Finset.prod_le_prod fun i _ ↦ hs_card i
  · intro z hz
    rw [closedBall_pi _ hr.le] at hz
    have hmem : ∀ i : ι, ∃ y, y ∈ s i ∧ z i ∈ closedBall y (r / 2) := fun i ↦ by
      rcases mem_iUnion₂.mp (hs_cov i (hz i (mem_univ i))) with ⟨y, hy_mem, hz_y⟩
      exact ⟨y, hy_mem, hz_y⟩
    choose y hy using hmem
    refine mem_iUnion₂.mpr ⟨y, Fintype.mem_piFinset.mpr (fun i ↦ (hy i).1), ?_⟩
    rw [closedBall_pi _ (by positivity)]
    intro i _
    exact (hy i).2

/-- Snowflaking invariance: for any pseudometric space `X` and exponent `0 < α ≤ 1`, the
`α`-snowflaked space `Snowflaking X α hα₀ hα₁` is doubling if and only if `X` is doubling. -/
theorem Snowflaking.isDoubling_iff {X : Type*} [PseudoMetricSpace X] {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) :
    IsDoubling (Snowflaking X α hα₀ hα₁) ↔ IsDoubling X := by
  rw [Metric.isDoubling_iff, Metric.isDoubling_iff]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x {r} hr ↦ ?_⟩
    have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
    obtain ⟨s, hs_card, hs_cov⟩ := hM (Snowflaking.toSnowflaking x) hrα
    refine ⟨s.map Snowflaking.ofSnowflaking.toEmbedding, by simpa using hs_card, ?_⟩
    intro z hz
    have hz' : Snowflaking.toSnowflaking (α := α) (hα₀ := hα₀) (hα₁ := hα₁) z ∈
        closedBall (Snowflaking.toSnowflaking x) (r ^ α) := by
      rw [← Snowflaking.preimage_ofSnowflaking_closedBall x hr.le]
      exact hz
    rcases mem_iUnion₂.mp (hs_cov hz') with ⟨y, hy_mem, hz_y⟩
    have hz_X : z ∈ closedBall y.ofSnowflaking ((r ^ α / 2) ^ α⁻¹) := by
      have hpre : z ∈ Snowflaking.toSnowflaking ⁻¹' closedBall y (r ^ α / 2) := hz_y
      rwa [Snowflaking.preimage_toSnowflaking_closedBall y (by positivity)] at hpre
    have hrad : (r ^ α / 2) ^ α⁻¹ ≤ r / 2 := by
      rw [Real.div_rpow hrα.le zero_le_two, Real.rpow_rpow_inv hr.le hα₀.ne']
      have h_inv_ge_one : (1 : ℝ) ≤ α⁻¹ := one_le_inv₀ hα₀ |>.mpr hα₁
      have h_two : (2 : ℝ) ≤ (2 : ℝ) ^ α⁻¹ := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h_inv_ge_one
      exact div_le_div_of_nonneg_left hr.le zero_lt_two h_two
    exact mem_iUnion₂.mpr ⟨y.ofSnowflaking, Finset.mem_map_of_mem _ hy_mem,
      closedBall_subset_closedBall hrad hz_X⟩
  · rintro ⟨N, hN⟩
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ α⁻¹) (by norm_num : (1 : ℝ) < 2)
    refine ⟨N ^ k, fun x {r} hr ↦ ?_⟩
    have hr_inv : 0 < r ^ α⁻¹ := Real.rpow_pos_of_pos hr α⁻¹
    obtain ⟨s, hs_card, hs_cov⟩ := hN.exists_finset_cover_pow k x.ofSnowflaking hr_inv
    refine ⟨s.map Snowflaking.toSnowflaking.toEmbedding, by simpa using hs_card, ?_⟩
    intro z hz
    have hz_X : z.ofSnowflaking ∈ closedBall x.ofSnowflaking (r ^ α⁻¹) := by
      rw [← Snowflaking.image_ofSnowflaking_closedBall x hr.le]
      exact mem_image_of_mem _ hz
    rcases mem_iUnion₂.mp (hs_cov hz_X) with ⟨y, hy_mem, hz_y⟩
    have hrad : r ^ α⁻¹ / 2 ^ k ≤ (r / 2) ^ α⁻¹ := by
      rw [Real.div_rpow hr.le zero_le_two]
      exact div_le_div_of_nonneg_left hr_inv.le (Real.rpow_pos_of_pos zero_lt_two α⁻¹) hk.le
    have hz_y' : z.ofSnowflaking ∈ closedBall y ((r / 2) ^ α⁻¹) :=
      closedBall_subset_closedBall hrad hz_y
    have hz_snow : z ∈ closedBall (Snowflaking.toSnowflaking y) (r / 2) := by
      have h1 : z ∈ Snowflaking.ofSnowflaking ⁻¹' closedBall y ((r / 2) ^ α⁻¹) := hz_y'
      rw [Snowflaking.preimage_ofSnowflaking_closedBall y (by positivity),
        Real.rpow_inv_rpow (by positivity) hα₀.ne'] at h1
      exact h1
    exact mem_iUnion₂.mpr ⟨Snowflaking.toSnowflaking y, Finset.mem_map_of_mem _ hy_mem, hz_snow⟩

/-- The `α`-snowflaking of a doubling pseudometric space is doubling. -/
instance Snowflaking.instIsDoubling {X : Type*} [PseudoMetricSpace X] [IsDoubling X] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) : IsDoubling (Snowflaking X α hα₀ hα₁) :=
  (Snowflaking.isDoubling_iff hα₀ hα₁).mpr ‹IsDoubling X›

/-- In a doubling pseudometric space, every bounded subset is totally bounded. -/
theorem IsBounded.totallyBounded_of_isDoubling {X : Type*} [PseudoMetricSpace X] [IsDoubling X]
    {s : Set X} (hs : Bornology.IsBounded s) : TotallyBounded s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · exact totallyBounded_empty
  · obtain ⟨N, hN⟩ := IsDoubling.exists_isDoublingWith (X := X)
    obtain ⟨R, hR₀, hsR⟩ := hs.subset_closedBall_lt 0 x₀
    refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / ε) (by norm_num : (1 : ℝ) < 2)
    have hrad : R / (2 : ℝ) ^ k < ε := by
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rwa [div_lt_iff₀ h2k, ← div_lt_iff₀' hε]
    obtain ⟨t, -, ht_cov⟩ := hN.exists_finset_cover_pow k x₀ hR₀
    refine ⟨(t : Set X), t.finite_toSet, fun z hz ↦ ?_⟩
    rcases mem_iUnion₂.mp (ht_cov (hsR hz)) with ⟨y, hy_mem, hz_y⟩
    exact mem_iUnion₂.mpr ⟨y, hy_mem, closedBall_subset_ball hrad hz_y⟩

/-- Every complete doubling pseudometric space is a proper metric space (all closed balls are
compact). Registered as a theorem rather than a global instance to avoid `ProperSpace` ↔
`CompleteSpace` typeclass search loops. -/
theorem properSpace_of_completeSpace_of_isDoubling {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] [IsDoubling X] : ProperSpace X where
  isCompact_closedBall x r :=
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨IsBounded.totallyBounded_of_isDoubling (isBounded_closedBall (x := x) (r := r)),
        isClosed_closedBall.isComplete⟩

end PermanenceAndProperness

section Models

/-- The real line `ℝ` is metric doubling with constant `2`. -/
theorem isDoublingWith_two_real : IsDoublingWith 2 ℝ := by
  intro x r hr
  classical
  refine ⟨{x - r / 2, x + r / 2}, Finset.card_insert_le _ _, fun z hz ↦ ?_⟩
  rw [Real.closedBall_eq_Icc] at hz
  rcases le_total z x with hzx | hxz
  · refine mem_iUnion₂.mpr ⟨x - r / 2, by simp, ?_⟩
    rw [Real.closedBall_eq_Icc]
    exact ⟨by linarith [hz.1], by linarith⟩
  · refine mem_iUnion₂.mpr ⟨x + r / 2, by simp, ?_⟩
    rw [Real.closedBall_eq_Icc]
    exact ⟨by linarith, by linarith [hz.2]⟩

/-- The real line `ℝ` is a doubling metric space. -/
instance Real.instIsDoubling : IsDoubling ℝ :=
  isDoublingWith_two_real.isDoubling

/-- Finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)` is a doubling metric space. -/
instance EuclideanSpace.instIsDoubling (d : ℕ) : IsDoubling (EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨N, hN⟩ := IsDoubling.exists_isDoublingWith (X := Fin d → ℝ)
  let L : ℝ≥0 := (Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * (L : ℝ)) (by norm_num : (1 : ℝ) < 2)
  refine IsDoublingWith.isDoubling (N := N ^ k) fun x {r} hr ↦ ?_
  obtain ⟨s, hs_card, hs_cov⟩ := hN.exists_finset_cover_pow k (WithLp.ofLp x) hr
  refine ⟨s.map (WithLp.equiv 2 (Fin d → ℝ)).symm.toEmbedding, by simpa using hs_card, ?_⟩
  intro z hz
  have hz_pi : WithLp.ofLp z ∈ closedBall (WithLp.ofLp x) r := by
    rw [mem_closedBall] at hz ⊢
    exact (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d ↦ ℝ) |>.dist_le_mul z x).trans (by simpa)
  rcases mem_iUnion₂.mp (hs_cov hz_pi) with ⟨y, hy_mem, hz_y⟩
  refine mem_iUnion₂.mpr
    ⟨WithLp.toLp 2 y, Finset.mem_map_of_mem _ hy_mem, ?_⟩
  rw [mem_closedBall] at hz_y ⊢
  have h_toLp : dist z (WithLp.toLp 2 y) ≤ (L : ℝ) * dist (WithLp.ofLp z) y := by
    have hlip := PiLp.lipschitzWith_toLp 2 (fun _ : Fin d ↦ ℝ) |>.dist_le_mul (WithLp.ofLp z) y
    simpa [L] using hlip
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
  calc dist z (WithLp.toLp 2 y)
    _ ≤ (L : ℝ) * dist (WithLp.ofLp z) y := h_toLp
    _ ≤ (L : ℝ) * (r / (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hz_y hL_nonneg
    _ = r * ((L : ℝ) / (2 : ℝ) ^ k) := by ring
    _ ≤ r * (1 / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hr.le
      rw [div_le_iff₀ h2k_pos]
      linarith
    _ = r / 2 := by ring

/-- The Banach space `ℕ →ᵇ ℝ` (`ℓ^∞(ℕ)`) of bounded real sequences is not metric doubling:
the indicator sequences in `closedBall 0 1` lie at pairwise distance `1 > 1 / 2`. -/
theorem not_isDoubling_boundedContinuousFunction_nat_real : ¬ IsDoubling (ℕ →ᵇ ℝ) := by
  intro hDoub
  obtain ⟨M, hM⟩ := isDoubling_iff_packingNumber_le.mp hDoub
  let e : ℕ → (ℕ →ᵇ ℝ) := fun n ↦
    BoundedContinuousFunction.mkOfDiscrete (fun k ↦ if k = n then (1 : ℝ) else 0) 1 fun a b ↦ by
      by_cases ha : a = n <;> by_cases hb : b = n <;> simp [ha, hb]
  have he_apply : ∀ n k : ℕ, e n k = if k = n then (1 : ℝ) else 0 := fun _ _ ↦ rfl
  have he_mem : ∀ n : ℕ, e n ∈ closedBall (0 : ℕ →ᵇ ℝ) ((1 : ℝ≥0) : ℝ) := by
    intro n
    rw [mem_closedBall, NNReal.coe_one, BoundedContinuousFunction.dist_le zero_le_one]
    intro k
    rw [he_apply]
    change dist (if k = n then (1 : ℝ) else 0) 0 ≤ 1
    by_cases hk : k = n <;> simp [hk]
  have he_dist : ∀ {m n : ℕ}, m ≠ n → (1 : ℝ) ≤ dist (e m) (e n) := by
    intro m n hmn
    have h_eval := BoundedContinuousFunction.dist_coe_le_dist (f := e m) (g := e n) m
    simpa [he_apply, hmn] using h_eval
  have he_inj : Function.Injective e := by
    intro m n hmn
    by_contra hne
    have h1 := he_dist hne
    rw [hmn, dist_self] at h1
    linarith
  let C : Set (ℕ →ᵇ ℝ) := e '' ((Finset.range (M + 1) : Finset ℕ) : Set ℕ)
  have hC_sub : C ⊆ closedBall (0 : ℕ →ᵇ ℝ) ((1 : ℝ≥0) : ℝ) := by
    rintro _ ⟨n, -, rfl⟩
    exact he_mem n
  have hC_sep : IsSeparated (((1 : ℝ≥0) / 2 : ℝ≥0)) C := by
    rintro _ ⟨m, -, rfl⟩ _ ⟨n, -, rfl⟩ hne
    have hmn : m ≠ n := fun h ↦ hne (congrArg e h)
    rw [edist_dist]
    have hgt : (((1 : ℝ≥0) / 2 : ℝ≥0) : ℝ) < dist (e m) (e n) := by
      push_cast
      linarith [he_dist hmn]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hgt |>.trans_eq' (by simp)
  have hpack_le := hM (0 : ℕ →ᵇ ℝ) (r := 1) zero_lt_one
  have hcard_le : C.encard ≤ M := (hC_sep.encard_le_packingNumber hC_sub).trans hpack_le
  have hcard_eq : C.encard = M + 1 := by
    dsimp [C]
    rw [he_inj.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
    push_cast
    rfl
  rw [hcard_eq] at hcard_le
  exact absurd hcard_le (by norm_cast; omega)

end Models

end Metric
