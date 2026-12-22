module

public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Reindex

/-!
# List-Recovery of Error-Correcting Codes and Subspace Intersection Bounds

This module develops the general theory of list-recovery and list-decoding for error-correcting
codes over finite coordinate sets and proves the Kopparty–Ron-Zewi–Saraf–Wootters / Tamo
dimension-inductive upper bound on the intersection of an affine coset of a
minimum-distance-bounded subspace with a list-recovery ball over an arbitrary field.

## Main declarations

* `InformationTheory.agreementFinset`: coordinate finset `{i : ι | x i ∈ S i}` on which a word
  `x : ι → α` agrees with a tuple of input lists `S : ι → Finset α`.
* `InformationTheory.listRecoveryBall`: the `ρ`-radius list-recovery ball
  `{x : ι → α | (1 - ρ) * Fintype.card ι ≤ (agreementFinset x S).card}`.
* `InformationTheory.IsListRecoverable`, `InformationTheory.IsListDecodable`: `(ρ, ℓ, L)`
  list-recoverability (via `Set.encard`) and `(ρ, L)` list-decodability of a code `C : Set (ι → α)`,
  with finite-cardinality equivalences `InformationTheory.isListRecoverable_iff_finite_ncard` and
  `InformationTheory.isListRecoverable_iff_ncard`, monotonicity lemmas, bounded-list-size
  equivalences `InformationTheory.isListRecoverable_iff_card_le_of_exists` and
  `InformationTheory.isListRecoverable_iff_card_le`, and coordinate-reindexing invariance
  `InformationTheory.isListRecoverable_reindex_iff`.
* `InformationTheory.finite_affineCoset_inter_listRecoveryBall`,
  `InformationTheory.ncard_affineCoset_inter_listRecoveryBall_le_pow_finrank`,
  `InformationTheory.ncard_affineCoset_inter_listRecoveryBall_le`,
  `InformationTheory.encard_affineCoset_inter_listRecoveryBall_le`,
  `InformationTheory.finite_subspace_inter_listRecoveryBall`,
  `InformationTheory.ncard_subspace_inter_listRecoveryBall_le`,
  `InformationTheory.encard_subspace_inter_listRecoveryBall_le`,
  `InformationTheory.isListRecoverable_of_subspace_dim_le`: any affine coset `x₀ + W` of an
  `F`-subspace `W ≤ (ι → F)` of dimension at most `r` whose nonzero vectors have relative Hamming
  weight at least `δ > ε / 2` over an arbitrary field `F` intersects any `(δ - ε / 2)`-radius
  `ℓ`-list-recovery ball in a finite set of at most `(2 ℓ / ε) ^ r` points.

## References

* Ray Li, Nikhil Shagrithaya, *Near-Optimal List-Recovery of Linear Code Families*,
  arXiv:2502.13877 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

namespace InformationTheory

/-! ### Agreement finsets, list-recovery balls, and list-recoverability -/

section AgreementAndBalls

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- The **agreement finset** `agreementFinset x S` of a word `x : ι → α` with a tuple of input
lists `S : ι → Finset α`, consisting of all coordinates `i : ι` such that `x i ∈ S i`. -/
def agreementFinset (x : ι → α) (S : ι → Finset α) : Finset ι :=
  Finset.univ.filter fun i ↦ x i ∈ S i

/-- Explicit filter definition of `agreementFinset`. -/
theorem agreementFinset_def (x : ι → α) (S : ι → Finset α) :
    agreementFinset x S = Finset.univ.filter fun i ↦ x i ∈ S i := (rfl)

/-- A coordinate `i` belongs to `agreementFinset x S` if and only if `x i ∈ S i`. -/
@[simp, grind =]
theorem mem_agreementFinset {x : ι → α} {S : ι → Finset α} {i : ι} :
    i ∈ agreementFinset x S ↔ x i ∈ S i := by
  simp [agreementFinset_def]

/-- `agreementFinset x S` is monotone in the coordinatewise input lists `S`. -/
theorem agreementFinset_mono {S₁ S₂ : ι → Finset α} (hS : ∀ i, S₁ i ⊆ S₂ i) (x : ι → α) :
    agreementFinset x S₁ ⊆ agreementFinset x S₂ := by
  intro i hi
  rw [mem_agreementFinset] at hi ⊢
  exact hS i hi

/-- The cardinality of `agreementFinset x S` is monotone in the coordinatewise input lists `S`. -/
theorem card_agreementFinset_mono {S₁ S₂ : ι → Finset α} (hS : ∀ i, S₁ i ⊆ S₂ i) (x : ι → α) :
    (agreementFinset x S₁).card ≤ (agreementFinset x S₂).card :=
  Finset.card_le_card (agreementFinset_mono hS x)

/-- The number of agreement coordinates never exceeds the block length `Fintype.card ι`. -/
theorem card_agreementFinset_le_card (x : ι → α) (S : ι → Finset α) :
    (agreementFinset x S).card ≤ Fintype.card ι :=
  Finset.card_filter_le _ _

/-- For singleton input lists `S i = {z i}`, the agreement count and the Hamming distance
`hammingDist x z` partition the coordinate set `ι`. -/
theorem card_agreementFinset_singleton (x z : ι → α) :
    (agreementFinset x (fun i ↦ {z i})).card + hammingDist x z = Fintype.card ι := by
  simp only [agreementFinset_def, Finset.mem_singleton, hammingDist]
  simpa using Finset.card_filter_add_card_filter_not (fun i : ι ↦ x i = z i)
    (s := (Finset.univ : Finset ι))

/-- Reindexing coordinates along an equivalence `e : κ ≃ ι` preserves the cardinality of the
agreement finset. -/
theorem card_agreementFinset_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (x : ι → α) (S : κ → Finset α) :
    (agreementFinset (x ∘ e) S).card = (agreementFinset x (S ∘ e.symm)).card := by
  have hmap :
      Finset.map e.toEmbedding (agreementFinset (x ∘ e) S) =
        agreementFinset x (S ∘ e.symm) := by
    ext i
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_agreementFinset, Function.comp_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩
      simpa using hj
    · intro hi
      exact ⟨e.symm i, by simpa using hi, e.apply_symm_apply i⟩
  rw [← hmap, Finset.card_map]

/-- The **`ρ`-radius list-recovery ball** around a tuple of input lists `S : ι → Finset α`,
consisting of all words `x : ι → α` agreeing with `S` on at least `(1 - ρ) * Fintype.card ι`
coordinates. -/
def listRecoveryBall (ρ : ℝ) (S : ι → Finset α) : Set (ι → α) :=
  {x : ι → α | (1 - ρ) * (Fintype.card ι : ℝ) ≤ ((agreementFinset x S).card : ℝ)}

/-- Explicit set comprehension formula for `listRecoveryBall`. -/
theorem listRecoveryBall_def (ρ : ℝ) (S : ι → Finset α) :
    listRecoveryBall ρ S =
      {x : ι → α | (1 - ρ) * (Fintype.card ι : ℝ) ≤ ((agreementFinset x S).card : ℝ)} := (rfl)

/-- A word `x` belongs to `listRecoveryBall ρ S` if and only if its agreement count with `S` is at
least `(1 - ρ) * Fintype.card ι`. -/
@[simp, grind =]
theorem mem_listRecoveryBall {ρ : ℝ} {S : ι → Finset α} {x : ι → α} :
    x ∈ listRecoveryBall ρ S ↔
      (1 - ρ) * (Fintype.card ι : ℝ) ≤ ((agreementFinset x S).card : ℝ) :=
  Iff.rfl

/-- List-recovery balls are monotone increasing in the error radius `ρ`. -/
theorem listRecoveryBall_mono_radius {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (S : ι → Finset α) :
    listRecoveryBall ρ₁ S ⊆ listRecoveryBall ρ₂ S := by
  intro x hx
  rw [mem_listRecoveryBall] at hx ⊢
  have hn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hle : (1 - ρ₂) * (Fintype.card ι : ℝ) ≤ (1 - ρ₁) * (Fintype.card ι : ℝ) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hρ 1) hn
  exact hle.trans hx

/-- List-recovery balls are monotone increasing in the coordinatewise input lists `S`. -/
theorem listRecoveryBall_mono_lists (ρ : ℝ) {S₁ S₂ : ι → Finset α} (hS : ∀ i, S₁ i ⊆ S₂ i) :
    listRecoveryBall ρ S₁ ⊆ listRecoveryBall ρ S₂ := by
  intro x hx
  rw [mem_listRecoveryBall] at hx ⊢
  exact hx.trans (Nat.cast_le.mpr (card_agreementFinset_mono hS x))

/-- Reindexing coordinates along `e : κ ≃ ι` transports membership in `listRecoveryBall`. -/
theorem mem_listRecoveryBall_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (ρ : ℝ) (S : κ → Finset α) (x : ι → α) :
    x ∘ e ∈ listRecoveryBall ρ S ↔ x ∈ listRecoveryBall ρ (S ∘ e.symm) := by
  rw [mem_listRecoveryBall, mem_listRecoveryBall, card_agreementFinset_comp_equiv,
    Fintype.card_congr e]

/-- A code `C : Set (ι → α)` is **`(ρ, ℓ, L)`-list-recoverable** if every `ρ`-radius list-recovery
ball defined by input lists `S : ι → Finset α` of exact size `ℓ` intersects `C` in a set of
extended cardinality (`Set.encard`) at most `L`. Using `Set.encard` ensures that infinite
intersections over infinite alphabets do not satisfy the bound vacuously. -/
def IsListRecoverable (C : Set (ι → α)) (ρ : ℝ) (ℓ L : ℕ) : Prop :=
  ∀ S : ι → Finset α, (∀ i, (S i).card = ℓ) → (C ∩ listRecoveryBall ρ S).encard ≤ L

/-- Explicit quantifier formula for `IsListRecoverable`. -/
theorem isListRecoverable_def (C : Set (ι → α)) (ρ : ℝ) (ℓ L : ℕ) :
    IsListRecoverable C ρ ℓ L =
      (∀ S : ι → Finset α, (∀ i, (S i).card = ℓ) → (C ∩ listRecoveryBall ρ S).encard ≤ L) :=
  (rfl)

/-- Unfolding equivalence for `IsListRecoverable`. -/
@[simp, grind =]
theorem isListRecoverable_iff {C : Set (ι → α)} {ρ : ℝ} {ℓ L : ℕ} :
    IsListRecoverable C ρ ℓ L ↔
      ∀ S : ι → Finset α, (∀ i, (S i).card = ℓ) → (C ∩ listRecoveryBall ρ S).encard ≤ L :=
  Iff.rfl

/-- Equivalence characterizing `(ρ, ℓ, L)`-list-recoverability over an arbitrary alphabet in terms
of finiteness and `Set.ncard ≤ L` of each ball intersection. -/
theorem isListRecoverable_iff_finite_ncard {C : Set (ι → α)} {ρ : ℝ} {ℓ L : ℕ} :
    IsListRecoverable C ρ ℓ L ↔
      ∀ S : ι → Finset α, (∀ i, (S i).card = ℓ) →
        (C ∩ listRecoveryBall ρ S).Finite ∧ (C ∩ listRecoveryBall ρ S).ncard ≤ L := by
  constructor
  · intro h S hS
    have henc := h S hS
    have hlt : (C ∩ listRecoveryBall ρ S).encard < ⊤ :=
      lt_of_le_of_lt henc (ENat.natCast_lt_top L)
    have hfin : (C ∩ listRecoveryBall ρ S).Finite := Set.encard_lt_top_iff.mp hlt
    refine ⟨hfin, ?_⟩
    rw [← hfin.cast_ncard_eq] at henc
    exact Nat.cast_le.mp henc
  · intro h S hS
    obtain ⟨hfin, hle⟩ := h S hS
    rw [← hfin.cast_ncard_eq]
    exact Nat.cast_le.mpr hle

/-- Over a finite alphabet, `(ρ, ℓ, L)`-list-recoverability is equivalent to the natural-number
cardinality bound `(C ∩ listRecoveryBall ρ S).ncard ≤ L`. -/
theorem isListRecoverable_iff_ncard [Finite α] {C : Set (ι → α)} {ρ : ℝ} {ℓ L : ℕ} :
    IsListRecoverable C ρ ℓ L ↔
      ∀ S : ι → Finset α, (∀ i, (S i).card = ℓ) → (C ∩ listRecoveryBall ρ S).ncard ≤ L := by
  rw [isListRecoverable_iff_finite_ncard]
  exact ⟨fun h S hS ↦ (h S hS).2, fun h S hS ↦ ⟨Set.toFinite _, h S hS⟩⟩

/-- Subcodes of a `(ρ, ℓ, L)`-list-recoverable code are `(ρ, ℓ, L)`-list-recoverable. -/
theorem IsListRecoverable.mono_code {C₁ C₂ : Set (ι → α)} {ρ : ℝ} {ℓ L : ℕ}
    (h : IsListRecoverable C₂ ρ ℓ L) (hC : C₁ ⊆ C₂) :
    IsListRecoverable C₁ ρ ℓ L :=
  fun S hS ↦ (Set.encard_le_encard (Set.inter_subset_inter_left _ hC)).trans (h S hS)

/-- If `C` is `(ρ₂, ℓ, L)`-list-recoverable and `ρ₁ ≤ ρ₂`, then `C` is
`(ρ₁, ℓ, L)`-list-recoverable. -/
theorem IsListRecoverable.mono_radius {C : Set (ι → α)} {ρ₁ ρ₂ : ℝ} {ℓ L : ℕ}
    (h : IsListRecoverable C ρ₂ ℓ L) (hρ : ρ₁ ≤ ρ₂) :
    IsListRecoverable C ρ₁ ℓ L := by
  intro S hS
  refine (Set.encard_le_encard ?_).trans (h S hS)
  exact Set.inter_subset_inter_right C (listRecoveryBall_mono_radius hρ S)

/-- If `C` is `(ρ, ℓ, L₁)`-list-recoverable and `L₁ ≤ L₂`, then `C` is
`(ρ, ℓ, L₂)`-list-recoverable. -/
theorem IsListRecoverable.mono_listSize {C : Set (ι → α)} {ρ : ℝ} {ℓ L₁ L₂ : ℕ}
    (h : IsListRecoverable C ρ ℓ L₁) (hL : L₁ ≤ L₂) :
    IsListRecoverable C ρ ℓ L₂ :=
  fun S hS ↦ (h S hS).trans (Nat.cast_le.mpr hL)

omit [DecidableEq α] in
private lemma exists_finset_superset_card_eq_of_exists
    {S₀ A : Finset α} {ℓ : ℕ} (hS₀ : S₀.card ≤ ℓ) (hA : A.card = ℓ) :
    ∃ T : Finset α, S₀ ⊆ T ∧ T.card = ℓ := by
  classical
  have hle : ℓ - S₀.card ≤ (A \ S₀).card := by
    have hsub : A ⊆ S₀ ∪ (A \ S₀) := fun a ha ↦ by
      by_cases ha0 : a ∈ S₀
      · exact Finset.mem_union_left _ ha0
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, ha0⟩)
    have hcard : ℓ ≤ (S₀ ∪ (A \ S₀)).card := hA ▸ Finset.card_le_card hsub
    have hdisj : Disjoint S₀ (A \ S₀) := disjoint_sdiff_self_right
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    omega
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hle
  have hdisj : Disjoint S₀ B := Disjoint.mono_right hBA disjoint_sdiff_self_right
  refine ⟨S₀ ∪ B, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hBcard]
  omega

/-- Whenever the alphabet `α` contains a subset of size `ℓ`, `(ρ, ℓ, L)`-list-recoverability
against input lists of exact size `ℓ` is equivalent to list-recoverability against input lists of
size at most `ℓ`. -/
theorem isListRecoverable_iff_card_le_of_exists {C : Set (ι → α)} {ρ : ℝ} {ℓ L : ℕ}
    (hℓ : ∃ A : Finset α, A.card = ℓ) :
    IsListRecoverable C ρ ℓ L ↔
      ∀ S : ι → Finset α, (∀ i, (S i).card ≤ ℓ) → (C ∩ listRecoveryBall ρ S).encard ≤ L := by
  obtain ⟨A, hA⟩ := hℓ
  constructor
  · intro h S hS
    have hex : ∀ i : ι, ∃ T : Finset α, S i ⊆ T ∧ T.card = ℓ := fun i ↦
      exists_finset_superset_card_eq_of_exists (hS i) hA
    choose T hST hTcard using hex
    refine (Set.encard_le_encard ?_).trans (h T hTcard)
    exact Set.inter_subset_inter_right C (listRecoveryBall_mono_lists ρ hST)
  · intro h S hS
    exact h S fun i ↦ (hS i).le

/-- When `ℓ ≤ Fintype.card α`, `(ρ, ℓ, L)`-list-recoverability against input lists of exact size
`ℓ` is equivalent to list-recoverability against input lists of size at most `ℓ`. -/
theorem isListRecoverable_iff_card_le [Fintype α] {C : Set (ι → α)} {ρ : ℝ} {ℓ L : ℕ}
    (hℓ : ℓ ≤ Fintype.card α) :
    IsListRecoverable C ρ ℓ L ↔
      ∀ S : ι → Finset α, (∀ i, (S i).card ≤ ℓ) → (C ∩ listRecoveryBall ρ S).encard ≤ L := by
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq hℓ
  exact isListRecoverable_iff_card_le_of_exists ⟨A, hA⟩

private lemma isListRecoverable_reindex {F κ : Type*} [Field F] [DecidableEq F] [Fintype κ]
    (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) {ρ : ℝ} {ℓ L : ℕ}
    (hC : IsListRecoverable (C : Set (ι → F)) ρ ℓ L) :
    IsListRecoverable (TauCeti.reindex C e : Set (κ → F)) ρ ℓ L := by
  intro S hS
  let g : (ι → F) ≃ (κ → F) := Equiv.piCongrLeft' (fun _ ↦ F) e.symm
  have hg_apply : ∀ x : ι → F, g x = x ∘ e := fun _ ↦ rfl
  have himg :
      (TauCeti.reindex C e : Set (κ → F)) ∩ listRecoveryBall ρ S =
        g '' ((C : Set (ι → F)) ∩ listRecoveryBall ρ (S ∘ e.symm)) := by
    ext y
    simp only [Set.mem_inter_iff, SetLike.mem_coe, TauCeti.mem_reindex, Set.mem_image]
    constructor
    · rintro ⟨⟨x, hxC, hxy⟩, hyB⟩
      have hyx : y = x ∘ e := funext fun j ↦ (hxy j).symm
      refine ⟨x, ⟨hxC, ?_⟩, hyx.symm⟩
      rw [← mem_listRecoveryBall_comp_equiv e, ← hyx]
      exact hyB
    · rintro ⟨x, ⟨hxC, hxB⟩, rfl⟩
      refine ⟨⟨x, hxC, fun _ ↦ rfl⟩, ?_⟩
      rw [hg_apply, mem_listRecoveryBall_comp_equiv e]
      exact hxB
  rw [himg, g.injective.encard_image]
  exact hC (S ∘ e.symm) fun i ↦ hS (e.symm i)

/-- Coordinate reindexing `TauCeti.reindex C e` along an equivalence `e : κ ≃ ι` preserves
`(ρ, ℓ, L)`-list-recoverability of a linear code. -/
theorem isListRecoverable_reindex_iff {F κ : Type*} [Field F] [DecidableEq F] [Fintype κ]
    (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) (ρ : ℝ) (ℓ L : ℕ) :
    IsListRecoverable (TauCeti.reindex C e : Set (κ → F)) ρ ℓ L ↔
      IsListRecoverable (C : Set (ι → F)) ρ ℓ L := by
  refine ⟨fun h ↦ ?_, isListRecoverable_reindex C e⟩
  have h' := isListRecoverable_reindex (TauCeti.reindex C e) e.symm h
  rwa [TauCeti.reindex_reindex, Equiv.symm_trans_self, TauCeti.reindex_refl] at h'

/-- A code `C : Set (ι → α)` is **`(ρ, L)`-list-decodable** if it is `(ρ, 1, L)`-list-recoverable,
i.e., every Hamming ball of relative radius `ρ` contains at most `L` codewords of `C`. -/
def IsListDecodable (C : Set (ι → α)) (ρ : ℝ) (L : ℕ) : Prop :=
  IsListRecoverable C ρ 1 L

/-- `IsListDecodable C ρ L` is `IsListRecoverable C ρ 1 L`. -/
theorem isListDecodable_def (C : Set (ι → α)) (ρ : ℝ) (L : ℕ) :
    IsListDecodable C ρ L = IsListRecoverable C ρ 1 L := (rfl)

/-- Unfolding equivalence for `IsListDecodable`. -/
@[simp, grind =]
theorem isListDecodable_iff {C : Set (ι → α)} {ρ : ℝ} {L : ℕ} :
    IsListDecodable C ρ L ↔ IsListRecoverable C ρ 1 L :=
  Iff.rfl

end AgreementAndBalls

/-! ### Subspace list-recovery intersection bound (Kopparty et al. / Tamo Lemma 3.1) -/

section SubspaceIntersectionBound

variable {F ι : Type*} [DecidableEq F] [Fintype ι]

/-- If `W ≤ (ι → F)` has a nonzero vector `w ≠ 0` and every nonzero vector in `W` has Hamming weight
at least `δ * Fintype.card ι` with `ε / 2 < δ` and `0 < ε`, then `0 < Fintype.card ι` and `δ ≤ 1`.
Moreover, if `(listRecoveryBall (δ - ε / 2) S).Nonempty` for `S` with `∀ i, (S i).card ≤ ℓ`, then
`1 ≤ ℓ` and `1 ≤ 2 * (ℓ : ℝ) / ε`. -/
private lemma one_le_two_mul_div_of_nonempty_ball {δ ε : ℝ} {ℓ : ℕ}
    (hε : 0 < ε) (hεδ : ε / 2 < δ) (hδ1 : δ ≤ 1) (hn : 0 < Fintype.card ι)
    {S : ι → Finset F} (hS : ∀ i, (S i).card ≤ ℓ)
    {x : ι → F} (hx : x ∈ listRecoveryBall (δ - ε / 2) S) :
    1 ≤ 2 * (ℓ : ℝ) / ε := by
  rw [mem_listRecoveryBall] at hx
  have hnR : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hn
  have hpos : (0 : ℝ) < ((agreementFinset x S).card : ℝ) := by
    have h1 : (ε / 2) * (Fintype.card ι : ℝ) ≤ (1 - (δ - ε / 2)) * (Fintype.card ι : ℝ) := by
      nlinarith
    exact lt_of_lt_of_le (mul_pos (half_pos hε) hnR) (h1.trans hx)
  have hcard_pos : 0 < (agreementFinset x S).card := Nat.cast_pos.mp hpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
  rw [mem_agreementFinset] at hi
  have hℓ1 : 1 ≤ ℓ := (Finset.card_pos.mpr ⟨x i, hi⟩).trans_le (hS i)
  have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ1
  rw [le_div_iff₀ hε]
  linarith

variable [Field F]

/-- Any nonzero vector `w ∈ W` under the minimum-distance lower bound
`δ * Fintype.card ι ≤ hammingNorm w` witnesses `0 < Fintype.card ι` and `δ ≤ 1`. -/
private lemma card_pos_and_delta_le_one_of_ne_zero {δ : ℝ} {W : Submodule F (ι → F)}
    (hW : ∀ w ∈ W, w ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm w : ℝ))
    {w : ι → F} (hwW : w ∈ W) (hw0 : w ≠ 0) :
    0 < Fintype.card ι ∧ δ ≤ 1 := by
  have hnorm_pos : 0 < hammingNorm w := hammingNorm_pos_iff.mpr hw0
  have hnorm_le : hammingNorm w ≤ Fintype.card ι := hammingNorm_le_card_fintype
  have hn : 0 < Fintype.card ι := lt_of_lt_of_le hnorm_pos hnorm_le
  have hnR : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hn
  have hle : δ * (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) :=
    (hW w hwW hw0).trans (Nat.cast_le.mpr hnorm_le)
  exact ⟨hn, le_of_mul_le_mul_right (by simpa using hle) hnR⟩

/-- Helper and main bound: any finite subset of an affine coset intersected with a list-recovery
ball has cardinality at most `(2 * ℓ / ε) ^ Module.finrank F W`. -/
private lemma card_finset_subset_affineCoset_inter_listRecoveryBall_le_pow_finrank
    {δ ε : ℝ} {ℓ : ℕ} (hε : 0 < ε) (hεδ : ε / 2 < δ)
    {S : ι → Finset F} (hS : ∀ i, (S i).card ≤ ℓ)
    (W : Submodule F (ι → F))
    (hW : ∀ w ∈ W, w ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm w : ℝ))
    (x₀ : ι → F)
    (Afin : Finset (ι → F))
    (hAfin : (Afin : Set (ι → F)) ⊆
      {x : ι → F | x - x₀ ∈ W} ∩ listRecoveryBall (δ - ε / 2) S) :
    (Afin.card : ℝ) ≤ (2 * (ℓ : ℝ) / ε) ^ Module.finrank F W := by
  classical
  have hbase_nonneg : (0 : ℝ) ≤ 2 * (ℓ : ℝ) / ε := by positivity
  generalize hd : Module.finrank F W = d
  induction d using Nat.strong_induction_on generalizing W x₀ Afin with
  | ind d ih =>
    by_cases hcard : Afin.card ≤ 1
    · interval_cases hAfin_card : Afin.card
      · simp [hbase_nonneg]
      · obtain ⟨x, hxA⟩ := Finset.card_eq_one.mp hAfin_card
        have hx_mem :
            x ∈ {x : ι → F | x - x₀ ∈ W} ∩ listRecoveryBall (δ - ε / 2) S :=
          hAfin (by simp [hxA])
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · simp
        · have hW_ne_bot : W ≠ ⊥ := by
            intro hbot
            rw [hbot, finrank_bot] at hd
            omega
          obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
          obtain ⟨hn, hδ1⟩ := card_pos_and_delta_le_one_of_ne_zero hW hwW hw0
          have hone : 1 ≤ 2 * (ℓ : ℝ) / ε :=
            one_le_two_mul_div_of_nonempty_ball hε hεδ hδ1 hn hS hx_mem.2
          simpa using one_le_pow₀ hone
    · push Not at hcard
      obtain ⟨x, y, hxAfin, hyAfin, hxy⟩ := Finset.one_lt_card_iff.mp hcard
      have hxA : x ∈ {x : ι → F | x - x₀ ∈ W} ∩ listRecoveryBall (δ - ε / 2) S := hAfin hxAfin
      have hyA : y ∈ {x : ι → F | x - x₀ ∈ W} ∩ listRecoveryBall (δ - ε / 2) S := hAfin hyAfin
      have hxyW : x - y ∈ W := by
        have h1 : (x - x₀) - (y - x₀) ∈ W := W.sub_mem hxA.1 hyA.1
        simpa [sub_sub_sub_cancel_right] using h1
      have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
      obtain ⟨hn, hδ1⟩ := card_pos_and_delta_le_one_of_ne_zero hW hxyW hxy0
      have hone : 1 ≤ 2 * (ℓ : ℝ) / ε :=
        one_le_two_mul_div_of_nonempty_ball hε hεδ hδ1 hn hS hxA.2
      let D : Finset ι := Finset.univ.filter fun i ↦ x i ≠ y i
      have hD_card : D.card = hammingNorm (x - y) := by
        simp [D, hammingNorm, sub_ne_zero]
      have hD_lower : δ * (Fintype.card ι : ℝ) ≤ (D.card : ℝ) := by
        rw [hD_card]
        exact hW (x - y) hxyW hxy0
      have hD_upper : (D.card : ℝ) ≤ (Fintype.card ι : ℝ) :=
        Nat.cast_le.mpr (Finset.card_filter_le _ _)
      have hD_pos : (0 : ℝ) < (D.card : ℝ) := by
        have hnR : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hn
        have : (0 : ℝ) < δ * (Fintype.card ι : ℝ) := mul_pos (by linarith) hnR
        exact lt_of_lt_of_le this hD_lower
      have hD_nonempty : D.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hD_pos)
      -- Each `z ∈ Afin` agrees with `S` on at least `(ε / 2) * D.card` coordinates inside `D`.
      have hz_inter : ∀ z ∈ Afin,
          (ε / 2) * (D.card : ℝ) ≤ ((agreementFinset z S ∩ D).card : ℝ) := by
        intro z hzAfin
        have hzB : z ∈ listRecoveryBall (δ - ε / 2) S := (hAfin hzAfin).2
        rw [mem_listRecoveryBall] at hzB
        let E := agreementFinset z S
        have hpart : (E ∩ D).card + (E \ D).card = E.card :=
          Finset.card_inter_add_card_sdiff E D
        have hsdiff_sub : E \ D ⊆ Finset.univ \ D :=
          Finset.sdiff_subset_sdiff (Finset.subset_univ E) Finset.Subset.rfl
        have hsdiff_le : (E \ D).card + D.card ≤ Fintype.card ι := by
          have h1 : (E \ D).card ≤ (Finset.univ \ D).card := Finset.card_le_card hsdiff_sub
          have h2 : (Finset.univ \ D).card + D.card = Fintype.card ι := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
            simpa using this
          omega
        have hpartR : ((E ∩ D).card : ℝ) + ((E \ D).card : ℝ) = (E.card : ℝ) := by
          exact_mod_cast hpart
        have hsdiffR : ((E \ D).card : ℝ) + (D.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
          exact_mod_cast hsdiff_le
        change (ε / 2) * (D.card : ℝ) ≤ ((E ∩ D).card : ℝ)
        nlinarith
      -- Double-count the agreements `(z, i) ∈ Afin × D` with `z i ∈ S i`.
      have hsum_lower :
          (D.card : ℝ) * ((ε / 2) * (Afin.card : ℝ)) ≤
            ∑ i ∈ D, ((Afin.filter fun z ↦ z i ∈ S i).card : ℝ) := by
        calc
          (D.card : ℝ) * ((ε / 2) * (Afin.card : ℝ))
              = ∑ _z ∈ Afin, (ε / 2) * (D.card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                ring
          _ ≤ ∑ z ∈ Afin, ((agreementFinset z S ∩ D).card : ℝ) :=
              Finset.sum_le_sum hz_inter
          _ = ∑ z ∈ Afin, ∑ i ∈ D, (if z i ∈ S i then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              have hfilter :
                  agreementFinset z S ∩ D = D.filter fun i ↦ z i ∈ S i := by
                ext i
                simp [Finset.mem_inter, mem_agreementFinset, and_comm]
              rw [hfilter, Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> simp
          _ = ∑ i ∈ D, ∑ z ∈ Afin, (if z i ∈ S i then (1 : ℝ) else 0) := Finset.sum_comm
          _ = ∑ i ∈ D, ((Afin.filter fun z ↦ z i ∈ S i).card : ℝ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              split_ifs <;> simp
      -- By averaging over `i ∈ D`, find `i₀ ∈ D` where at least `(ε / 2) * Afin.card` points agree.
      obtain ⟨i₀, hi₀D, hi₀_ge⟩ :
          ∃ i₀ ∈ D, (ε / 2) * (Afin.card : ℝ) ≤
            ((Afin.filter fun z ↦ z i₀ ∈ S i₀).card : ℝ) := by
        by_contra! hlt
        have hstrict :
            ∑ i ∈ D, ((Afin.filter fun z ↦ z i ∈ S i).card : ℝ) <
              ∑ _i ∈ D, (ε / 2) * (Afin.card : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hD_nonempty hlt
        rw [Finset.sum_const, nsmul_eq_mul] at hstrict
        linarith
      -- At `i₀ ∈ D`, the kernel hyperplane `W' = W ⊓ ker(proj i₀)` has strictly smaller dimension.
      let W' : Submodule F (ι → F) := W ⊓ LinearMap.ker (LinearMap.proj i₀)
      have hW'_le : W' ≤ W := inf_le_left
      have hW'_lt : W' < W := by
        refine lt_of_le_of_ne hW'_le fun hEq ↦ ?_
        have hmem : x - y ∈ W' := hEq ▸ hxyW
        have hzero : (x - y) i₀ = 0 := (Submodule.mem_inf.mp hmem).2
        have hne : x i₀ ≠ y i₀ := (Finset.mem_filter.mp hi₀D).2
        exact hne (sub_eq_zero.mp hzero)
      have hfin_lt : Module.finrank F W' < d := by
        rw [← hd]
        exact Submodule.finrank_lt_finrank_of_lt hW'_lt
      have hd_pos : 1 ≤ d := by omega
      have hW'_dist : ∀ w ∈ W', w ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm w : ℝ) :=
        fun w hw ↦ hW w (hW'_le hw)
      -- Each fiber `z i₀ = a` inside `Afin` has size at most `(2 * ℓ / ε) ^ (d - 1)`.
      have hfiber_le : ∀ a ∈ S i₀,
          ((Afin.filter fun z ↦ z i₀ = a).card : ℝ) ≤ (2 * (ℓ : ℝ) / ε) ^ (d - 1) := by
        intro a _
        let Afin_a : Finset (ι → F) := Afin.filter fun z ↦ z i₀ = a
        change (Afin_a.card : ℝ) ≤ (2 * (ℓ : ℝ) / ε) ^ (d - 1)
        by_cases hne : Afin_a.Nonempty
        · obtain ⟨x₁, hx₁⟩ := hne
          have hx₁A : x₁ ∈ {x : ι → F | x - x₀ ∈ W} ∩ listRecoveryBall (δ - ε / 2) S :=
            hAfin (Finset.mem_of_mem_filter x₁ hx₁)
          have hx₁a : x₁ i₀ = a := (Finset.mem_filter.mp hx₁).2
          have hsub : (Afin_a : Set (ι → F)) ⊆
              {z : ι → F | z - x₁ ∈ W'} ∩ listRecoveryBall (δ - ε / 2) S := by
            intro z hz
            rw [Finset.mem_coe, Finset.mem_filter] at hz
            have hzA := hAfin hz.1
            refine ⟨Submodule.mem_inf.mpr ⟨?_, ?_⟩, hzA.2⟩
            · have h1 : (z - x₀) - (x₁ - x₀) ∈ W := W.sub_mem hzA.1 hx₁A.1
              simpa [sub_sub_sub_cancel_right] using h1
            · change z i₀ - x₁ i₀ = 0
              rw [hz.2, hx₁a, sub_self]
          have hAfin_a_le :
              (Afin_a.card : ℝ) ≤ (2 * (ℓ : ℝ) / ε) ^ Module.finrank F W' :=
            ih (Module.finrank F W') hfin_lt W' hW'_dist x₁ Afin_a hsub rfl
          have hpow_mono :
              (2 * (ℓ : ℝ) / ε) ^ Module.finrank F W' ≤ (2 * (ℓ : ℝ) / ε) ^ (d - 1) :=
            pow_le_pow_right₀ hone (by omega)
          exact hAfin_a_le.trans hpow_mono
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty, Nat.cast_zero]
          positivity
      -- Sum the fiber bounds over `a ∈ S i₀`.
      have hfilter_eq_sum :
          ((Afin.filter fun z ↦ z i₀ ∈ S i₀).card : ℝ) =
            ∑ a ∈ S i₀, ((Afin.filter fun z ↦ z i₀ = a).card : ℝ) := by
        calc
          ((Afin.filter fun z ↦ z i₀ ∈ S i₀).card : ℝ)
              = ∑ z ∈ Afin, (if z i₀ ∈ S i₀ then (1 : ℝ) else 0) := by
                rw [Finset.card_filter, Nat.cast_sum]
                refine Finset.sum_congr rfl fun z _ ↦ ?_
                split_ifs <;> simp
          _ = ∑ z ∈ Afin, ∑ a ∈ S i₀, (if z i₀ = a then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              simp
          _ = ∑ a ∈ S i₀, ∑ z ∈ Afin, (if z i₀ = a then (1 : ℝ) else 0) := Finset.sum_comm
          _ = ∑ a ∈ S i₀, ((Afin.filter fun z ↦ z i₀ = a).card : ℝ) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              split_ifs <;> simp
      have hsum_fibers :
          ((Afin.filter fun z ↦ z i₀ ∈ S i₀).card : ℝ) ≤
            (ℓ : ℝ) * (2 * (ℓ : ℝ) / ε) ^ (d - 1) := by
        rw [hfilter_eq_sum]
        calc
          ∑ a ∈ S i₀, ((Afin.filter fun z ↦ z i₀ = a).card : ℝ)
              ≤ ∑ _a ∈ S i₀, (2 * (ℓ : ℝ) / ε) ^ (d - 1) :=
              Finset.sum_le_sum hfiber_le
          _ = ((S i₀).card : ℝ) * (2 * (ℓ : ℝ) / ε) ^ (d - 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (ℓ : ℝ) * (2 * (ℓ : ℝ) / ε) ^ (d - 1) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hS i₀)) (by positivity)
      have hcomb : (ε / 2) * (Afin.card : ℝ) ≤ (ℓ : ℝ) * (2 * (ℓ : ℝ) / ε) ^ (d - 1) :=
        hi₀_ge.trans hsum_fibers
      have hmul :
          (Afin.card : ℝ) ≤ (2 * (ℓ : ℝ) / ε) * (2 * (ℓ : ℝ) / ε) ^ (d - 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]
        linarith
      have hpow_succ :
          (2 * (ℓ : ℝ) / ε) * (2 * (ℓ : ℝ) / ε) ^ (d - 1) = (2 * (ℓ : ℝ) / ε) ^ d := by
        rw [← pow_succ', Nat.sub_add_cancel hd_pos]
      exact hmul.trans_eq hpow_succ

/-- Over an arbitrary field `F`, if `0 < ε`, `ε / 2 < δ`, `S : ι → Finset F` has
`∀ i, (S i).card ≤ ℓ`, and every nonzero codeword `w ∈ W` of a subspace `W : Submodule F (ι → F)`
has Hamming weight at least `δ * Fintype.card ι`, then for every shift `x₀ : ι → F`, the
intersection `{x : ι → F | x - x₀ ∈ W} ∩ listRecoveryBall (δ - ε / 2) S` is finite. -/
theorem finite_affineCoset_inter_listRecoveryBall
    {δ ε : ℝ} {ℓ : ℕ} (hε : 0 < ε) (hεδ : ε / 2 < δ)
    {S : ι → Finset F} (hS : ∀ i, (S i).card ≤ ℓ)
    (W : Submodule F (ι → F))
    (hW : ∀ w ∈ W, w ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm w : ℝ))
    (x₀ : ι → F) :
    ({x : ι → F | x - x₀ ∈ W} ∩ listRecoveryBall (δ - ε / 2) S).Finite := by
  by_contra hinf
  let N : ℕ := ⌊(2 * (ℓ : ℝ) / ε) ^ Module.finrank F W⌋₊ + 1
  obtain ⟨Afin, hAfin_sub, hAfin_card⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hle :=
    card_finset_subset_affineCoset_inter_listRecoveryBall_le_pow_finrank
      hε hεδ hS W hW x₀ Afin hAfin_sub
  have hN_le : N ≤ ⌊(2 * (ℓ : ℝ) / ε) ^ Module.finrank F W⌋₊ := by
    rw [← hAfin_card]
    exact Nat.le_floor hle
  omega

/-- **Subspace List-Recovery Intersection Bound** (Kopparty–Ron-Zewi–Saraf–Wootters 2018;
Tamo 2023, Lemma 3.1, exact-dimension form): over an arbitrary field `F`, if `0 < ε`, `ε / 2 < δ`,
`S : ι → Finset F` has `∀ i, (S i).card ≤ ℓ`, and every nonzero codeword `w ∈ W` of a subspace
`W : Submodule F (ι → F)` has Hamming weight at least `δ * Fintype.card ι`, then for every shift
`x₀ : ι → F`, `{x : ι → F | x - x₀ ∈ W} ∩ listRecoveryBall (δ - ε / 2) S` has cardinality at most
`(2 * ℓ / ε) ^ (Module.finrank F W)`. -/
theorem ncard_affineCoset_inter_listRecoveryBall_le_pow_finrank
    {δ ε : ℝ} {ℓ : ℕ} (hε : 0 < ε) (hεδ : ε / 2 < δ)
    {S : ι → Finset F} (hS : ∀ i, (S i).card ≤ ℓ)
    (W : Submodule F (ι → F))
    (hW : ∀ w ∈ W, w ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm w : ℝ))
    (x₀ : ι → F) :
    (({x : ι → F | x - x₀ ∈ W} ∩ listRecoveryBall (δ - ε / 2) S).ncard : ℝ) ≤
      (2 * (ℓ : ℝ) / ε) ^ Module.finrank F W := by
  have hfin := finite_affineCoset_inter_listRecoveryBall hε hεδ hS W hW x₀
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine card_finset_subset_affineCoset_inter_listRecoveryBall_le_pow_finrank
    hε hεδ hS W hW x₀ hfin.toFinset ?_
  intro x hx
  exact (Set.Finite.mem_toFinset hfin).mp (Finset.mem_coe.mp hx)

/-- **Subspace List-Recovery Intersection Bound** (with dimension upper bound
`Module.finrank F W ≤ r` and `ε ≤ 2 * ℓ`): an affine coset `{x : ι → F | x - x₀ ∈ W}` of a
subspace `W` of dimension at most `r` and relative distance at least `δ > ε / 2` over an arbitrary
field `F` intersects any `(δ - ε / 2)`-radius `ℓ`-list-recovery ball in at most
`(2 * ℓ / ε) ^ r` points. -/
theorem ncard_affineCoset_inter_listRecoveryBall_le_of_le
    {δ ε : ℝ} {ℓ r : ℕ} (hε : 0 < ε) (hεδ : ε / 2 < δ) (hεℓ : ε ≤ 2 * (ℓ : ℝ))
    {S : ι → Finset F} (hS : ∀ i, (S i).card ≤ ℓ)
    (W : Submodule F (ι → F)) (hr : Module.finrank F W ≤ r)
    (hW : ∀ w ∈ W, w ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm w : ℝ))
    (x₀ : ι → F) :
    (({x : ι → F | x - x₀ ∈ W} ∩ listRecoveryBall (δ - ε / 2) S).ncard : ℝ) ≤
      (2 * (ℓ : ℝ) / ε) ^ r := by
  refine (ncard_affineCoset_inter_listRecoveryBall_le_pow_finrank hε hεδ hS W hW x₀).trans ?_
  exact pow_le_pow_right₀ ((le_div_iff₀ hε).mpr (by linarith)) hr

/-- **Subspace List-Recovery Intersection Bound** (Kopparty–Ron-Zewi–Saraf–Wootters 2018;
Tamo 2023, Lemma 3.1): over an arbitrary field `F` and a nonempty coordinate set `ι` with `0 < ε`,
`ε / 2 < δ ≤ 1`, `∀ i, (S i).card ≤ ℓ`, and `Module.finrank F W ≤ r`, if every nonzero `w ∈ W` has
Hamming weight at least `δ * Fintype.card ι`, then
`{x : ι → F | x - x₀ ∈ W} ∩ listRecoveryBall (δ - ε / 2) S` has cardinality at most
`(2 * ℓ / ε) ^ r`. -/
theorem ncard_affineCoset_inter_listRecoveryBall_le [Nonempty ι]
    {δ ε : ℝ} {ℓ r : ℕ} (hε : 0 < ε) (hεδ : ε / 2 < δ) (hδ1 : δ ≤ 1)
    {S : ι → Finset F} (hS : ∀ i, (S i).card ≤ ℓ)
    (W : Submodule F (ι → F)) (hr : Module.finrank F W ≤ r)
    (hW : ∀ w ∈ W, w ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm w : ℝ))
    (x₀ : ι → F) :
    (({x : ι → F | x - x₀ ∈ W} ∩ listRecoveryBall (δ - ε / 2) S).ncard : ℝ) ≤
      (2 * (ℓ : ℝ) / ε) ^ r := by
  by_cases hne : ({x : ι → F | x - x₀ ∈ W} ∩ listRecoveryBall (δ - ε / 2) S).Nonempty
  · obtain ⟨x, -, hxB⟩ := hne
    have hone : 1 ≤ 2 * (ℓ : ℝ) / ε :=
      one_le_two_mul_div_of_nonempty_ball hε hεδ hδ1 Fintype.card_pos hS hxB
    refine (ncard_affineCoset_inter_listRecoveryBall_le_pow_finrank hε hεδ hS W hW x₀).trans ?_
    exact pow_le_pow_right₀ hone hr
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.ncard_empty, Nat.cast_zero]
    positivity

/-- Extended-cardinality (`Set.encard`) form of `ncard_affineCoset_inter_listRecoveryBall_le`. -/
theorem encard_affineCoset_inter_listRecoveryBall_le [Nonempty ι]
    {δ ε : ℝ} {ℓ r : ℕ} (hε : 0 < ε) (hεδ : ε / 2 < δ) (hδ1 : δ ≤ 1)
    {S : ι → Finset F} (hS : ∀ i, (S i).card ≤ ℓ)
    (W : Submodule F (ι → F)) (hr : Module.finrank F W ≤ r)
    (hW : ∀ w ∈ W, w ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm w : ℝ))
    (x₀ : ι → F) :
    ({x : ι → F | x - x₀ ∈ W} ∩ listRecoveryBall (δ - ε / 2) S).encard ≤
      ⌊(2 * (ℓ : ℝ) / ε) ^ r⌋₊ := by
  have hfin := finite_affineCoset_inter_listRecoveryBall hε hεδ hS W hW x₀
  rw [← hfin.cast_ncard_eq]
  exact Nat.cast_le.mpr
    (Nat.le_floor (ncard_affineCoset_inter_listRecoveryBall_le hε hεδ hδ1 hS W hr hW x₀))

/-- Linear-subspace specialization (`x₀ = 0`) of `finite_affineCoset_inter_listRecoveryBall`. -/
theorem finite_subspace_inter_listRecoveryBall
    {δ ε : ℝ} {ℓ : ℕ} (hε : 0 < ε) (hεδ : ε / 2 < δ)
    {S : ι → Finset F} (hS : ∀ i, (S i).card ≤ ℓ)
    (W : Submodule F (ι → F))
    (hW : ∀ w ∈ W, w ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm w : ℝ)) :
    ((W : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S).Finite := by
  simpa using finite_affineCoset_inter_listRecoveryBall hε hεδ hS W hW 0

/-- Linear-subspace specialization (`x₀ = 0`, exact-dimension form) of
`ncard_affineCoset_inter_listRecoveryBall_le_pow_finrank`. -/
theorem ncard_subspace_inter_listRecoveryBall_le_pow_finrank
    {δ ε : ℝ} {ℓ : ℕ} (hε : 0 < ε) (hεδ : ε / 2 < δ)
    {S : ι → Finset F} (hS : ∀ i, (S i).card ≤ ℓ)
    (W : Submodule F (ι → F))
    (hW : ∀ w ∈ W, w ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm w : ℝ)) :
    (((W : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S).ncard : ℝ) ≤
      (2 * (ℓ : ℝ) / ε) ^ Module.finrank F W := by
  simpa using ncard_affineCoset_inter_listRecoveryBall_le_pow_finrank hε hεδ hS W hW 0

/-- Linear-subspace specialization (`x₀ = 0`) of
`ncard_affineCoset_inter_listRecoveryBall_le`. -/
theorem ncard_subspace_inter_listRecoveryBall_le [Nonempty ι]
    {δ ε : ℝ} {ℓ r : ℕ} (hε : 0 < ε) (hεδ : ε / 2 < δ) (hδ1 : δ ≤ 1)
    {S : ι → Finset F} (hS : ∀ i, (S i).card ≤ ℓ)
    (W : Submodule F (ι → F)) (hr : Module.finrank F W ≤ r)
    (hW : ∀ w ∈ W, w ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm w : ℝ)) :
    (((W : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S).ncard : ℝ) ≤
      (2 * (ℓ : ℝ) / ε) ^ r := by
  simpa using ncard_affineCoset_inter_listRecoveryBall_le hε hεδ hδ1 hS W hr hW 0

/-- Linear-subspace specialization (`x₀ = 0`) of
`encard_affineCoset_inter_listRecoveryBall_le`. -/
theorem encard_subspace_inter_listRecoveryBall_le [Nonempty ι]
    {δ ε : ℝ} {ℓ r : ℕ} (hε : 0 < ε) (hεδ : ε / 2 < δ) (hδ1 : δ ≤ 1)
    {S : ι → Finset F} (hS : ∀ i, (S i).card ≤ ℓ)
    (W : Submodule F (ι → F)) (hr : Module.finrank F W ≤ r)
    (hW : ∀ w ∈ W, w ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm w : ℝ)) :
    ((W : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S).encard ≤
      ⌊(2 * (ℓ : ℝ) / ε) ^ r⌋₊ := by
  simpa using encard_affineCoset_inter_listRecoveryBall_le hε hεδ hδ1 hS W hr hW 0

/-- **List-Recoverability from Low-Dimensional Subspace Containment** (Tamo 2023, Lemma 3.1):
over an arbitrary field `F`, if a linear code `C : TauCeti.LinearCode F ι` on a nonempty coordinate
set has relative minimum distance at least `δ` with `0 < ε` and `ε / 2 < δ ≤ 1`, and for every
tuple of input lists `S : ι → Finset F` of size `ℓ` the output list
`(C : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S` is contained in a subspace `V ≤ C` of
dimension at most `r`, then `C` is `(δ - ε / 2, ℓ, ⌊(2 * ℓ / ε) ^ r⌋₊)`-list-recoverable. -/
theorem isListRecoverable_of_subspace_dim_le [Nonempty ι]
    {C : TauCeti.LinearCode F ι} {δ ε : ℝ} {ℓ r : ℕ}
    (hε : 0 < ε) (hεδ : ε / 2 < δ) (hδ1 : δ ≤ 1)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    (hsub : ∀ S : ι → Finset F, (∀ i, (S i).card = ℓ) →
      ∃ V : Submodule F (ι → F), V ≤ C ∧ Module.finrank F V ≤ r ∧
        (C : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S ⊆ (V : Set (ι → F))) :
    IsListRecoverable (C : Set (ι → F)) (δ - ε / 2) ℓ ⌊(2 * (ℓ : ℝ) / ε) ^ r⌋₊ := by
  intro S hS
  obtain ⟨V, hVC, hrV, hsubV⟩ := hsub S hS
  have hsub_inter :
      (C : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S ⊆
        (V : Set (ι → F)) ∩ listRecoveryBall (δ - ε / 2) S :=
    fun x hx ↦ ⟨hsubV hx, hx.2⟩
  have hV_dist : ∀ w ∈ V, w ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm w : ℝ) :=
    fun w hw ↦ hdist w (hVC hw)
  exact (Set.encard_le_encard hsub_inter).trans
    (encard_subspace_inter_listRecoveryBall_le hε hεδ hδ1 (fun i ↦ (hS i).le) V hrV hV_dist)

end SubspaceIntersectionBound

end InformationTheory
