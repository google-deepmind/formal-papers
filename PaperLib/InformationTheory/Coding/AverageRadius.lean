module

public import PaperLib.InformationTheory.Coding.ListRecovery
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Reindex

/-!
# Average-Radius List-Decodability of Error-Correcting Codes

This module defines `(ρ, L)`-average-radius list-decodability for error-correcting codes over
finite coordinate sets and develops its core API under standard Lean axioms.

A code `C : Set (ι → α)` is `(ρ, L)`-average-radius list-decodable if every `(L + 1)`-element
subset `T ⊆ C` and received word `y : ι → α` satisfy
`(L + 1) * ρ * Fintype.card ι < ∑ x ∈ T, hammingDist x y`.

## Main declarations

* `InformationTheory.IsAverageRadiusListDecodable`, `isAverageRadiusListDecodable_def`,
  `isAverageRadiusListDecodable_iff`: definition and unfolding API.
* `InformationTheory.mem_listRecoveryBall_singleton_iff`,
  `InformationTheory.isAverageRadiusListDecodable_iff_not_exists_avg_le`,
  `InformationTheory.isAverageRadiusListDecodable_iff_sum_agreement_lt`: characterizations via
  singleton list-recovery balls, average relative Hamming distance, and total agreement counts.
* `InformationTheory.IsAverageRadiusListDecodable.mono_code`,
  `InformationTheory.IsAverageRadiusListDecodable.mono_radius`,
  `InformationTheory.IsAverageRadiusListDecodable.mono_listSize`: monotonicity in the code,
  decoding radius, and list size.
* `InformationTheory.IsAverageRadiusListDecodable.finite_inter_listRecoveryBall_singleton`,
  `InformationTheory.IsAverageRadiusListDecodable.isListDecodable`: finiteness of Hamming-ball
  intersections and implication to ordinary `InformationTheory.IsListDecodable`.
* `InformationTheory.isAverageRadiusListDecodable_empty`,
  `InformationTheory.isAverageRadiusListDecodable_of_neg`,
  `InformationTheory.isAverageRadiusListDecodable_one_iff`,
  `InformationTheory.isAverageRadiusListDecodable_zero_one`: base cases and exact distance
  characterization at `L = 1`.
* `InformationTheory.hammingDist_comp_equiv`,
  `InformationTheory.isAverageRadiusListDecodable_image_comp_equiv_iff`,
  `InformationTheory.isAverageRadiusListDecodable_reindex_iff`: coordinate-reindexing invariance.
* `InformationTheory.isAverageRadiusListDecodable_binaryRepetitionThree`,
  `InformationTheory.exists_isListDecodable_not_isAverageRadiusListDecodable_one`,
  `InformationTheory.exists_isListDecodable_not_isAverageRadiusListDecodable_two`: binary length-3
  examples and strict separation from ordinary list-decodability.

## References

* Yeyuan Chen, Zihan Zhang, *Explicit Folded Reed-Solomon and Multiplicity Codes Achieve Relaxed
  Generalized Singleton Bounds*, arXiv:2408.15925 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace InformationTheory

/-! ### Definition and equivalent characterizations -/

section AverageRadius

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- A code `C : Set (ι → α)` is **`(ρ, L)`-average-radius list-decodable** if for every received
word `y : ι → α` and every `(L + 1)`-element subset `T ⊆ C`, the sum of Hamming distances from `T`
to `y` strictly exceeds `(L + 1) * ρ * Fintype.card ι`. -/
def IsAverageRadiusListDecodable (C : Set (ι → α)) (ρ : ℝ) (L : ℕ) : Prop :=
  ∀ (y : ι → α) (T : Finset (ι → α)),
    (T : Set (ι → α)) ⊆ C → T.card = L + 1 →
      (L + 1 : ℝ) * ρ * (Fintype.card ι : ℝ) < ∑ x ∈ T, (hammingDist x y : ℝ)

/-- Explicit quantifier formula for `IsAverageRadiusListDecodable`. -/
theorem isAverageRadiusListDecodable_def (C : Set (ι → α)) (ρ : ℝ) (L : ℕ) :
    IsAverageRadiusListDecodable C ρ L =
      (∀ (y : ι → α) (T : Finset (ι → α)),
        (T : Set (ι → α)) ⊆ C → T.card = L + 1 →
          (L + 1 : ℝ) * ρ * (Fintype.card ι : ℝ) < ∑ x ∈ T, (hammingDist x y : ℝ)) := (rfl)

/-- Unfolding equivalence for `IsAverageRadiusListDecodable`. -/
theorem isAverageRadiusListDecodable_iff {C : Set (ι → α)} {ρ : ℝ} {L : ℕ} :
    IsAverageRadiusListDecodable C ρ L ↔
      ∀ (y : ι → α) (T : Finset (ι → α)),
        (T : Set (ι → α)) ⊆ C → T.card = L + 1 →
          (L + 1 : ℝ) * ρ * (Fintype.card ι : ℝ) < ∑ x ∈ T, (hammingDist x y : ℝ) :=
  Iff.rfl

/-- A word `x : ι → α` belongs to the `ρ`-radius list-recovery ball around singleton lists
`fun i ↦ {y i}` if and only if `hammingDist x y ≤ ρ * Fintype.card ι`. -/
theorem mem_listRecoveryBall_singleton_iff {ρ : ℝ} {x y : ι → α} :
    x ∈ listRecoveryBall ρ (fun i ↦ {y i}) ↔
      (hammingDist x y : ℝ) ≤ ρ * (Fintype.card ι : ℝ) := by
  rw [mem_listRecoveryBall]
  have hcard :
      ((agreementFinset x (fun i ↦ {y i})).card : ℝ) + (hammingDist x y : ℝ) =
        (Fintype.card ι : ℝ) := by
    exact_mod_cast card_agreementFinset_singleton x y
  have hmul :
      (1 - ρ) * (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) - ρ * (Fintype.card ι : ℝ) := by
    ring
  constructor <;> intro h <;> linarith

/-- On a nonempty coordinate set `ι`, `(ρ, L)`-average-radius list-decodability is equivalent to
the nonexistence of a received word `y` and `L + 1` distinct codewords in `C` whose average
relative Hamming distance to `y` is at most `ρ`. -/
theorem isAverageRadiusListDecodable_iff_not_exists_avg_le [Nonempty ι]
    {C : Set (ι → α)} {ρ : ℝ} {L : ℕ} :
    IsAverageRadiusListDecodable C ρ L ↔
      ¬ ∃ (y : ι → α) (T : Finset (ι → α)),
        (T : Set (ι → α)) ⊆ C ∧ T.card = L + 1 ∧
          (∑ x ∈ T, (hammingDist x y : ℝ) / (Fintype.card ι : ℝ)) / (L + 1 : ℝ) ≤ ρ := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hL : (0 : ℝ) < (L + 1 : ℝ) := by positivity
  rw [isAverageRadiusListDecodable_iff]
  push Not
  refine forall₂_congr fun y T ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hsum :
      ∑ x ∈ T, (hammingDist x y : ℝ) / (Fintype.card ι : ℝ) =
        (∑ x ∈ T, (hammingDist x y : ℝ)) / (Fintype.card ι : ℝ) := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
  rw [hsum, lt_div_iff₀ hL, lt_div_iff₀ hn]
  have hcomm :
      (L + 1 : ℝ) * ρ * (Fintype.card ι : ℝ) = ρ * (L + 1 : ℝ) * (Fintype.card ι : ℝ) := by
    ring
  rw [hcomm]

/-- `(ρ, L)`-average-radius list-decodability expressed in terms of singleton-list agreement counts:
every received word `y` and `(L + 1)`-element subset `T ⊆ C` have total agreement strictly below
`(L + 1) * (1 - ρ) * Fintype.card ι`. -/
theorem isAverageRadiusListDecodable_iff_sum_agreement_lt {C : Set (ι → α)} {ρ : ℝ} {L : ℕ} :
    IsAverageRadiusListDecodable C ρ L ↔
      ∀ (y : ι → α) (T : Finset (ι → α)),
        (T : Set (ι → α)) ⊆ C → T.card = L + 1 →
          (∑ x ∈ T, ((agreementFinset x (fun i ↦ {y i})).card : ℝ)) <
            (L + 1 : ℝ) * (1 - ρ) * (Fintype.card ι : ℝ) := by
  rw [isAverageRadiusListDecodable_iff]
  refine forall₂_congr fun y T ↦ imp_congr_right fun _ ↦ imp_congr_right fun hcard ↦ ?_
  have hsum :
      (∑ x ∈ T, ((agreementFinset x (fun i ↦ {y i})).card : ℝ)) +
        ∑ x ∈ T, (hammingDist x y : ℝ) = (L + 1 : ℝ) * (Fintype.card ι : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ x ∈ T,
        ((agreementFinset x (fun i ↦ {y i})).card : ℝ) + (hammingDist x y : ℝ) =
          (Fintype.card ι : ℝ) := fun x _ ↦ by
      exact_mod_cast card_agreementFinset_singleton x y
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_add,
      Nat.cast_one]
  have hlin :
      (L + 1 : ℝ) * (1 - ρ) * (Fintype.card ι : ℝ) =
        (L + 1 : ℝ) * (Fintype.card ι : ℝ) - (L + 1 : ℝ) * ρ * (Fintype.card ι : ℝ) := by
    ring
  constructor <;> intro h <;> linarith

/-! ### Monotonicity, list-decodability, and base cases -/

/-- Subcodes of a `(ρ, L)`-average-radius list-decodable code are `(ρ, L)`-average-radius
list-decodable. -/
theorem IsAverageRadiusListDecodable.mono_code {C₁ C₂ : Set (ι → α)} {ρ : ℝ} {L : ℕ}
    (h : IsAverageRadiusListDecodable C₂ ρ L) (hC : C₁ ⊆ C₂) :
    IsAverageRadiusListDecodable C₁ ρ L :=
  fun y T hT hcard ↦ h y T (hT.trans hC) hcard

/-- Decreasing the decoding radius preserves average-radius list-decodability. -/
theorem IsAverageRadiusListDecodable.mono_radius {C : Set (ι → α)} {ρ₁ ρ₂ : ℝ} {L : ℕ}
    (h : IsAverageRadiusListDecodable C ρ₂ L) (hρ : ρ₁ ≤ ρ₂) :
    IsAverageRadiusListDecodable C ρ₁ L := by
  intro y T hT hcard
  have hle :
      (L + 1 : ℝ) * ρ₁ * (Fintype.card ι : ℝ) ≤ (L + 1 : ℝ) * ρ₂ * (Fintype.card ι : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ (by positivity)) (Nat.cast_nonneg _)
  exact hle.trans_lt (h y T hT hcard)

private lemma IsAverageRadiusListDecodable.mono_listSize_succ {C : Set (ι → α)} {ρ : ℝ} {L : ℕ}
    (h : IsAverageRadiusListDecodable C ρ L) :
    IsAverageRadiusListDecodable C ρ (L + 1) := by
  classical
  intro y T hT hcard
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have herase : ∀ z ∈ T,
      (L + 1 : ℝ) * ρ * (Fintype.card ι : ℝ) < ∑ x ∈ T.erase z, (hammingDist x y : ℝ) := by
    intro z hz
    refine h y (T.erase z) ((Finset.coe_subset.mpr (Finset.erase_subset z T)).trans hT) ?_
    rw [Finset.card_erase_of_mem hz, hcard]
    omega
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hTne herase
  have hlhs :
      ∑ _z ∈ T, (L + 1 : ℝ) * ρ * (Fintype.card ι : ℝ) =
        ((L + 1 : ℕ) + 1 : ℝ) * ((L + 1 : ℝ) * ρ * (Fintype.card ι : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]; push_cast; ring
  have hrhs :
      ∑ z ∈ T, ∑ x ∈ T.erase z, (hammingDist x y : ℝ) =
        (L + 1 : ℝ) * ∑ x ∈ T, (hammingDist x y : ℝ) := by
    have hpt : ∀ z ∈ T,
        ∑ x ∈ T.erase z, (hammingDist x y : ℝ) =
          (∑ x ∈ T, (hammingDist x y : ℝ)) - (hammingDist z y : ℝ) := fun z hz ↦ by
      linarith [Finset.sum_erase_add T (fun x ↦ (hammingDist x y : ℝ)) hz]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    push_cast; ring
  rw [hlhs, hrhs] at hsum_lt
  have hLpos : (0 : ℝ) < (L + 1 : ℝ) := by positivity
  nlinarith

/-- Increasing the list size preserves average-radius list-decodability. -/
theorem IsAverageRadiusListDecodable.mono_listSize {C : Set (ι → α)} {ρ : ℝ} {L₁ L₂ : ℕ}
    (h : IsAverageRadiusListDecodable C ρ L₁) (hL : L₁ ≤ L₂) :
    IsAverageRadiusListDecodable C ρ L₂ := by
  induction hL with
  | refl => exact h
  | step _ ih => exact ih.mono_listSize_succ

private lemma sum_hammingDist_le_of_subset_ball {ρ : ℝ} {L : ℕ} {y : ι → α} {T : Finset (ι → α)}
    (hT : (T : Set (ι → α)) ⊆ listRecoveryBall ρ (fun i ↦ {y i})) (hcard : T.card = L + 1) :
    ∑ x ∈ T, (hammingDist x y : ℝ) ≤ (L + 1 : ℝ) * ρ * (Fintype.card ι : ℝ) := by
  calc
    ∑ x ∈ T, (hammingDist x y : ℝ)
        ≤ ∑ _x ∈ T, ρ * (Fintype.card ι : ℝ) :=
          Finset.sum_le_sum fun x hx ↦ mem_listRecoveryBall_singleton_iff.mp (hT hx)
    _ = (L + 1 : ℝ) * ρ * (Fintype.card ι : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_add, Nat.cast_one, mul_assoc]

private lemma isListDecodable_of_forall_singleton {C : Set (ι → α)} {ρ : ℝ} {L : ℕ}
    (h : ∀ y : ι → α,
      (C ∩ listRecoveryBall ρ (fun i ↦ {y i})).Finite ∧
        (C ∩ listRecoveryBall ρ (fun i ↦ {y i})).ncard ≤ L) :
    IsListDecodable C ρ L := by
  rw [isListDecodable_iff, isListRecoverable_iff_finite_ncard]
  intro S hS
  choose y hy using fun i ↦ Finset.card_eq_one.mp (hS i)
  simpa [show S = fun i ↦ {y i} from funext hy] using h y

/-- If `C` is `(ρ, L)`-average-radius list-decodable, then its intersection with every `ρ`-radius
Hamming ball is finite, without requiring the alphabet `α` to be finite. -/
theorem IsAverageRadiusListDecodable.finite_inter_listRecoveryBall_singleton
    {C : Set (ι → α)} {ρ : ℝ} {L : ℕ}
    (h : IsAverageRadiusListDecodable C ρ L) (y : ι → α) :
    (C ∩ listRecoveryBall ρ (fun i ↦ {y i})).Finite := by
  by_contra hinf
  obtain ⟨T, hTsub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (L + 1)
  exact absurd (h y T (hTsub.trans Set.inter_subset_left) hTcard)
    (not_lt.mpr (sum_hammingDist_le_of_subset_ball (hTsub.trans Set.inter_subset_right) hTcard))

/-- Every `(ρ, L)`-average-radius list-decodable code is `(ρ, L)`-list-decodable. -/
theorem IsAverageRadiusListDecodable.isListDecodable {C : Set (ι → α)} {ρ : ℝ} {L : ℕ}
    (h : IsAverageRadiusListDecodable C ρ L) :
    IsListDecodable C ρ L := by
  refine isListDecodable_of_forall_singleton fun y ↦ ?_
  have hfin := h.finite_inter_listRecoveryBall_singleton y
  refine ⟨hfin, ?_⟩
  by_contra hgt
  push Not at hgt
  have hcard : L + 1 ≤ hfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hT_inter : (T : Set (ι → α)) ⊆ C ∩ listRecoveryBall ρ (fun i ↦ {y i}) :=
    fun _ hx ↦ hfin.mem_toFinset.mp (hTsub hx)
  exact absurd (h y T (hT_inter.trans Set.inter_subset_left) hTcard)
    (not_lt.mpr (sum_hammingDist_le_of_subset_ball (hT_inter.trans Set.inter_subset_right) hTcard))

/-- The empty code is `(ρ, L)`-average-radius list-decodable for every radius `ρ` and list size
`L`. -/
theorem isAverageRadiusListDecodable_empty (ρ : ℝ) (L : ℕ) :
    IsAverageRadiusListDecodable (∅ : Set (ι → α)) ρ L := by
  intro _ T hT hcard
  obtain ⟨_, hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  exact (hT hx).elim

/-- On a nonempty coordinate set `ι`, every code is `(ρ, L)`-average-radius list-decodable for any
negative radius `ρ < 0`. -/
theorem isAverageRadiusListDecodable_of_neg [Nonempty ι] {C : Set (ι → α)} {ρ : ℝ}
    (hρ : ρ < 0) (L : ℕ) :
    IsAverageRadiusListDecodable C ρ L := by
  intro y T _ _
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hL : (0 : ℝ) < (L + 1 : ℝ) := by positivity
  have hneg : (L + 1 : ℝ) * ρ * (Fintype.card ι : ℝ) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hL hρ) hn
  exact hneg.trans_le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- At list size `L = 1`, `(ρ, 1)`-average-radius list-decodability holds if and only if every two
distinct codewords of `C` have Hamming distance strictly greater than `2 * ρ * Fintype.card ι`. -/
theorem isAverageRadiusListDecodable_one_iff {C : Set (ι → α)} {ρ : ℝ} :
    IsAverageRadiusListDecodable C ρ 1 ↔
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₁ ≠ x₂ →
        2 * ρ * (Fintype.card ι : ℝ) < (hammingDist x₁ x₂ : ℝ) := by
  classical
  constructor
  · intro h x₁ hx₁ x₂ hx₂ hne
    have hTC : (({x₁, x₂} : Finset (ι → α)) : Set (ι → α)) ⊆ C := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    have hlt := h x₁ {x₁, x₂} hTC (Finset.card_pair hne)
    rw [Finset.sum_pair hne, hammingDist_self, Nat.cast_zero, zero_add, hammingDist_comm] at hlt
    push_cast at hlt
    linarith
  · intro h y T hTC hTcard
    obtain ⟨x₁, x₂, hne, rfl⟩ := Finset.card_eq_two.mp hTcard
    have hdist := h x₁ (hTC (Finset.mem_insert_self _ _))
      x₂ (hTC (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hne
    have htri : (hammingDist x₁ x₂ : ℝ) ≤ (hammingDist x₁ y : ℝ) + (hammingDist x₂ y : ℝ) := by
      exact_mod_cast hammingDist_triangle_right x₁ x₂ y
    rw [Finset.sum_pair hne]
    push_cast
    linarith

/-- Every code `C : Set (ι → α)` is `(0, 1)`-average-radius list-decodable. -/
theorem isAverageRadiusListDecodable_zero_one (C : Set (ι → α)) :
    IsAverageRadiusListDecodable C 0 1 := by
  rw [isAverageRadiusListDecodable_one_iff]
  intro x₁ _ x₂ _ hne
  simpa using (Nat.cast_pos.mpr (hammingDist_pos.mpr hne) : (0 : ℝ) < (hammingDist x₁ x₂ : ℝ))

/-! ### Coordinate reindexing invariance -/

/-- Reindexing coordinates along an equivalence `e : κ ≃ ι` preserves Hamming distance. -/
theorem hammingDist_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (x y : ι → α) :
    hammingDist (x ∘ e) (y ∘ e) = hammingDist x y := by
  have h1 := card_agreementFinset_singleton (x ∘ e) (y ∘ e)
  have h2 := card_agreementFinset_singleton x y
  have h3 := card_agreementFinset_comp_equiv e x (fun j ↦ ({(y ∘ e) j} : Finset α))
  have hcomp : (fun j ↦ ({(y ∘ e) j} : Finset α)) ∘ e.symm = fun i ↦ ({y i} : Finset α) := by
    ext i a; simp
  rw [hcomp] at h3
  have hcard : Fintype.card κ = Fintype.card ι := Fintype.card_congr e
  omega

private lemma isAverageRadiusListDecodable_image_comp_equiv {κ : Type*} [Fintype κ]
    (e : κ ≃ ι) {C : Set (ι → α)} {ρ : ℝ} {L : ℕ}
    (hC : IsAverageRadiusListDecodable C ρ L) :
    IsAverageRadiusListDecodable ((fun x : ι → α ↦ x ∘ e) '' C) ρ L := by
  intro y T hTC hTcard
  let g : (κ → α) ≃ (ι → α) :=
    { toFun := fun z ↦ z ∘ e.symm
      invFun := fun x ↦ x ∘ e
      left_inv := fun _ ↦ by ext j; simp
      right_inv := fun _ ↦ by ext i; simp }
  let T' : Finset (ι → α) := T.map g.toEmbedding
  have hT'C : (T' : Set (ι → α)) ⊆ C := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_map] at hx
    obtain ⟨z, hzT, rfl⟩ := hx
    obtain ⟨c, hcC, rfl⟩ := hTC hzT
    have hce : g (c ∘ e) = c := by ext i; simp [g]
    rwa [Equiv.toEmbedding_apply, hce]
  have hlt := hC (y ∘ e.symm) T' hT'C (by rw [Finset.card_map, hTcard])
  have hsum :
      ∑ x ∈ T', (hammingDist x (y ∘ e.symm) : ℝ) = ∑ z ∈ T, (hammingDist z y : ℝ) := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun z _ ↦ by exact_mod_cast hammingDist_comp_equiv e.symm z y
  rwa [hsum, ← Fintype.card_congr e] at hlt

/-- Coordinate reindexing along an equivalence `e : κ ≃ ι` preserves `(ρ, L)`-average-radius
list-decodability of any code `C : Set (ι → α)`. -/
theorem isAverageRadiusListDecodable_image_comp_equiv_iff {κ : Type*} [Fintype κ]
    (e : κ ≃ ι) (C : Set (ι → α)) (ρ : ℝ) (L : ℕ) :
    IsAverageRadiusListDecodable ((fun x : ι → α ↦ x ∘ e) '' C) ρ L ↔
      IsAverageRadiusListDecodable C ρ L := by
  refine ⟨fun h ↦ ?_, isAverageRadiusListDecodable_image_comp_equiv e⟩
  have h' := isAverageRadiusListDecodable_image_comp_equiv e.symm h
  have hEq :
      (fun z : κ → α ↦ z ∘ e.symm) '' ((fun x : ι → α ↦ x ∘ e) '' C) = C := by
    ext x
    simp only [Set.mem_image]
    refine ⟨?_, fun hx ↦ ⟨x ∘ e, ⟨x, hx, rfl⟩, by ext i; simp⟩⟩
    rintro ⟨_, ⟨c, hcC, rfl⟩, rfl⟩
    have : (c ∘ e) ∘ e.symm = c := by ext i; simp
    rwa [this]
  rwa [hEq] at h'

/-- Coordinate reindexing `TauCeti.reindex C e` along an equivalence `e : κ ≃ ι` preserves
`(ρ, L)`-average-radius list-decodability of a linear code. -/
theorem isAverageRadiusListDecodable_reindex_iff {F κ : Type*} [Field F] [DecidableEq F]
    [Fintype κ] (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) (ρ : ℝ) (L : ℕ) :
    IsAverageRadiusListDecodable (TauCeti.reindex C e : Set (κ → F)) ρ L ↔
      IsAverageRadiusListDecodable (C : Set (ι → F)) ρ L := by
  have hEq :
      (TauCeti.reindex C e : Set (κ → F)) =
        (fun x : ι → F ↦ x ∘ e) '' (C : Set (ι → F)) := by
    ext y
    simp only [SetLike.mem_coe, TauCeti.mem_reindex, Set.mem_image]
    exact ⟨fun ⟨x, hxC, hxy⟩ ↦ ⟨x, hxC, funext hxy⟩,
      fun ⟨x, hxC, hxy⟩ ↦ ⟨x, hxC, fun j ↦ congr_fun hxy j⟩⟩
  rw [hEq]
  exact isAverageRadiusListDecodable_image_comp_equiv_iff e (C : Set (ι → F)) ρ L

end AverageRadius

/-! ### Concrete binary examples and strict separation from list-decodability -/

section ConcreteExamples

private lemma not_both_in_ball_of_hammingDist_eq_three {c₁ c₂ y : Fin 3 → ZMod 2} {ρ : ℝ}
    (hρ : ρ * 3 < 2) (hdist : hammingDist c₁ c₂ = 3) :
    ¬ (c₁ ∈ listRecoveryBall ρ (fun i ↦ {y i}) ∧ c₂ ∈ listRecoveryBall ρ (fun i ↦ {y i})) := by
  rintro ⟨h1, h2⟩
  have hlt : ∀ c, c ∈ listRecoveryBall ρ (fun i ↦ {y i}) → hammingDist c y < 2 := fun c hc ↦ by
    have hcR := mem_listRecoveryBall_singleton_iff.mp hc
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hcR
    exact_mod_cast (show (hammingDist c y : ℝ) < 2 by linarith)
  have := hlt c₁ h1
  have := hlt c₂ h2
  have := hammingDist_triangle_right c₁ c₂ y
  omega

/-- The length-3 binary repetition code `{0, 1} ⊆ Fin 3 → ZMod 2` is `(1 / 3, 1)`-average-radius
list-decodable. -/
theorem isAverageRadiusListDecodable_binaryRepetitionThree :
    IsAverageRadiusListDecodable ({0, 1} : Set (Fin 3 → ZMod 2)) (1 / 3) 1 := by
  rw [isAverageRadiusListDecodable_one_iff]
  have hdist : hammingDist (0 : Fin 3 → ZMod 2) (1 : Fin 3 → ZMod 2) = 3 := by decide
  intro x₁ hx₁ x₂ hx₂ hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
  · exact (hne rfl).elim
  · rw [hdist]; norm_num
  · rw [hammingDist_comm, hdist]; norm_num
  · exact (hne rfl).elim

/-- Average-radius list-decodability is strictly stronger than ordinary list-decodability at
`L = 1`: the length-3 binary repetition code `{0, 1} ⊆ Fin 3 → ZMod 2` is
`(1 / 2, 1)`-list-decodable yet not `(1 / 2, 1)`-average-radius list-decodable. -/
theorem exists_isListDecodable_not_isAverageRadiusListDecodable_one :
    ∃ C : Set (Fin 3 → ZMod 2),
      IsListDecodable C (1 / 2) 1 ∧ ¬ IsAverageRadiusListDecodable C (1 / 2) 1 := by
  refine ⟨({0, 1} : Set (Fin 3 → ZMod 2)),
    isListDecodable_of_forall_singleton fun y ↦ ⟨Set.toFinite _, ?_⟩, ?_⟩
  · have hnb := not_both_in_ball_of_hammingDist_eq_three (c₁ := (0 : Fin 3 → ZMod 2)) (c₂ := 1)
      (y := y) (ρ := 1 / 2) (by norm_num) (by decide)
    by_cases h0 : (0 : Fin 3 → ZMod 2) ∈ listRecoveryBall (1 / 2) (fun i ↦ {y i})
    · refine (Set.ncard_le_ncard (t := ({0} : Set (Fin 3 → ZMod 2))) ?_ (Set.toFinite _)).trans
        (by simp)
      rintro x ⟨rfl | rfl, hxB⟩
      · rfl
      · exact (hnb ⟨h0, hxB⟩).elim
    · refine (Set.ncard_le_ncard (t := ({1} : Set (Fin 3 → ZMod 2))) ?_ (Set.toFinite _)).trans
        (by simp)
      rintro x ⟨rfl | rfl, hxB⟩
      · exact (h0 hxB).elim
      · rfl
  · rw [isAverageRadiusListDecodable_one_iff]
    intro h
    have h01ne : (0 : Fin 3 → ZMod 2) ≠ 1 := by decide
    have hdist : hammingDist (0 : Fin 3 → ZMod 2) (1 : Fin 3 → ZMod 2) = 3 := by decide
    have hlt := h 0 (Set.mem_insert _ _) 1 (Set.mem_insert_of_mem _ rfl) h01ne
    rw [hdist] at hlt
    norm_num at hlt

/-- Average-radius list-decodability remains strictly stronger than ordinary list-decodability even
at an exact integer Hamming radius `ρ * n = 1` (`ρ = 1 / 3`, `n = 3`, `L = 2`): the three-word
binary code `{000, 100, 011} ⊆ Fin 3 → ZMod 2` is `(1 / 3, 2)`-list-decodable yet not
`(1 / 3, 2)`-average-radius list-decodable. -/
theorem exists_isListDecodable_not_isAverageRadiusListDecodable_two :
    ∃ C : Set (Fin 3 → ZMod 2),
      IsListDecodable C (1 / 3) 2 ∧ ¬ IsAverageRadiusListDecodable C (1 / 3) 2 := by
  let c₀ : Fin 3 → ZMod 2 := fun _ ↦ 0
  let c₁ : Fin 3 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
  let c₂ : Fin 3 → ZMod 2 := fun i ↦ if i = 0 then 0 else 1
  refine ⟨({c₀, c₁, c₂} : Set (Fin 3 → ZMod 2)),
    isListDecodable_of_forall_singleton fun y ↦ ⟨Set.toFinite _, ?_⟩, ?_⟩
  · have hnb := not_both_in_ball_of_hammingDist_eq_three (c₁ := c₁) (c₂ := c₂) (y := y)
      (ρ := 1 / 3) (by norm_num) (by decide)
    by_cases h1 : c₁ ∈ listRecoveryBall (1 / 3) (fun i ↦ {y i})
    · refine (Set.ncard_le_ncard (t := ({c₀, c₁} : Set (Fin 3 → ZMod 2))) ?_
        (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))
      rintro x ⟨rfl | rfl | rfl, hxB⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
      · exact (hnb ⟨h1, hxB⟩).elim
    · refine (Set.ncard_le_ncard (t := ({c₀, c₂} : Set (Fin 3 → ZMod 2))) ?_
        (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))
      rintro x ⟨rfl | rfl | rfl, hxB⟩
      · exact Set.mem_insert _ _
      · exact (h1 hxB).elim
      · exact Set.mem_insert_of_mem _ rfl
  · rw [isAverageRadiusListDecodable_iff]
    intro h
    let T : Finset (Fin 3 → ZMod 2) := {c₀, c₁, c₂}
    have hTcard : T.card = 2 + 1 := by decide
    have hsum : ∑ x ∈ T, hammingDist x c₀ = 3 := by decide
    have hlt := h c₀ T (by simp [T]) hTcard
    have hsumR : ∑ x ∈ T, (hammingDist x c₀ : ℝ) = 3 := by exact_mod_cast hsum
    rw [hsumR] at hlt
    norm_num at hlt

end ConcreteExamples

end InformationTheory
