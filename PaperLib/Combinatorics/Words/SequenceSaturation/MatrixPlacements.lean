module

public import PaperLib.Combinatorics.Words.SequenceSaturation.MatrixPattern

/-!
# Index-Set Matrix Pattern Placements and Sequence Insertion Bridges

Finite index-set placements of $u$-, $u^+$-, and $u^-$-patterns inside an $n \times N$ coordinate
grid together with bidirectional bridges to single-letter sequence insertions:

1. **Matrix $1$-support (`matrixSupport`)**: coordinate set `{(i, j) | B i j = 1}`, cardinality-sum
   identity, coordinate-image characterization of `MatrixContainsZeroOne`, and uniform support
   size `u.length` for `u`-, `u⁺`-, and `u⁻`-patterns.
2. **Placement families (`uPatternPlacements`, `uPlusPatternPlacements`, `uMinusPatternPlacements`,
   `uAllPatternPlacements`, `uAllPatternPlacementsAt`)**: finite collections of pattern placements,
   uniform cardinality, local star nonemptiness, isomorphism invariance, and $\{0, 1\}$-sum
   criteria.
3. **Insertion bridges (`exists_uAllPatternPlacement_of_containsSeqCopy_insertAt`,
   `containsSeqCopy_insertAt_of_uAllPatternPlacement`)**: exact forward and converse translations
   between copies of `u` induced by single-letter insertions into `s` and `(u, u⁺, u⁻)`-placements
   containing the inserted coordinate `(i, j)`.

## Main declarations

* `Combinatorics.SequenceSaturation.matrixSupport`,
  `Combinatorics.SequenceSaturation.uPatternPlacements`,
  `Combinatorics.SequenceSaturation.uPlusPatternPlacements`,
  `Combinatorics.SequenceSaturation.uMinusPatternPlacements`,
  `Combinatorics.SequenceSaturation.uAllPatternPlacements`,
  `Combinatorics.SequenceSaturation.uAllPatternPlacementsAt`
* `Combinatorics.SequenceSaturation.card_mem_uAllPatternPlacements`,
  `Combinatorics.SequenceSaturation.uPatternPlacements_filter_mem_nonempty`,
  `Combinatorics.SequenceSaturation.uAllPatternPlacementsAt_nonempty`,
  `Combinatorics.SequenceSaturation.sum_matrix_eq_length_iff_subset_matrixSupport`,
  `Combinatorics.SequenceSaturation.sum_matrix_eq_length_sub_one_iff_erase_subset`
* `Combinatorics.SequenceSaturation.exists_uAllPatternPlacement_of_containsSeqCopy_insertAt`,
  `Combinatorics.SequenceSaturation.containsSeqCopy_insertAt_of_uPatternPlacement`,
  `Combinatorics.SequenceSaturation.containsSeqCopy_insertAt_of_uPlusPatternPlacement`,
  `Combinatorics.SequenceSaturation.containsSeqCopy_insertAt_of_uMinusPatternPlacement`,
  `Combinatorics.SequenceSaturation.containsSeqCopy_insertAt_of_uAllPatternPlacement`

## References

* Shihan Kanungo, *Upper Bounds for Sequence Saturation*, arXiv:2512.17683 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.SequenceSaturation

open scoped List

/-! ### 1. Matrix 1-Support -/

section MatrixSupport

/-- The `Finset` of coordinate pairs `(i, j)` where a `ℕ`-matrix `B` equals `1`. -/
def matrixSupport {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p ↦ B p.1 p.2 = 1

/-- Definitional unfolding of `matrixSupport`. -/
theorem matrixSupport_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℕ) :
    matrixSupport B = Finset.univ.filter fun p ↦ B p.1 p.2 = 1 := by rfl

@[simp, grind =]
theorem mem_matrixSupport_iff {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℕ} {p : Fin m × Fin n} :
    p ∈ matrixSupport B ↔ B p.1 p.2 = 1 := by simp [matrixSupport]

/-- For `{0, 1}`-valued matrices, `(matrixSupport B).card` equals the total entry sum of `B`. -/
theorem card_matrixSupport_eq_sum {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℕ}
    (hB : B.IsZeroOneValued) : (matrixSupport B).card = ∑ i : Fin m, ∑ j : Fin n, B i j := by
  rw [matrixSupport, Finset.card_filter]
  have hsum : (∑ p : Fin m × Fin n, if B p.1 p.2 = 1 then 1 else 0) =
      ∑ p : Fin m × Fin n, B p.1 p.2 :=
    Finset.sum_congr rfl fun p _ ↦ by rcases hB p.1 p.2 with h | h <;> simp [h]
  rw [hsum, Fintype.sum_prod_type]

/-- Coordinate-image characterization of `MatrixContainsZeroOne`. -/
theorem matrixContainsZeroOne_iff_exists_image_subset {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} {B : Matrix (Fin m') (Fin n') ℕ} :
    MatrixContainsZeroOne A B ↔ ∃ (ρ : Fin m' ↪o Fin m) (κ : Fin n' ↪o Fin n),
      (matrixSupport B).image (fun p ↦ (ρ p.1, κ p.2)) ⊆ matrixSupport A := by
  rw [matrixContainsZeroOne_iff]
  refine ⟨fun ⟨ρ, κ, h⟩ ↦ ⟨ρ, κ, fun q hq ↦ ?_⟩, fun ⟨ρ, κ, h⟩ ↦ ⟨ρ, κ, fun i j hij ↦ ?_⟩⟩
  · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hq
    exact mem_matrixSupport_iff.mpr (h i j (mem_matrixSupport_iff.mp hij))
  · exact mem_matrixSupport_iff.mp
      (h (Finset.mem_image_of_mem _ (mem_matrixSupport_iff (p := (i, j)).mpr hij)))

/-- Every `u`-pattern has support cardinality `u.length`. -/
theorem IsUPattern.card_matrixSupport {β : Type*} {u : List β}
    {P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ} (hP : IsUPattern u P) :
    (matrixSupport P).card = u.length := by
  rw [card_matrixSupport_eq_sum hP.isZeroOneValued, Finset.sum_comm (f := fun i j ↦ P i j)]
  simp [hP.colSum_eq_one]

private lemma sum_eq_two_of_eq_two_rows {r : ℕ} {g : Fin r → ℕ} (hg : ∀ i, g i = 0 ∨ g i = 1)
    {i₁ i₂ : Fin r} (hlt : i₁ < i₂) (hspec : ∀ i, g i = 1 ↔ i = i₁ ∨ i = i₂) : ∑ i, g i = 2 := by
  rw [Finset.sum_congr rfl fun i _ ↦ ?_]
  · have hfilt : (∑ i : Fin r, if g i = 1 then 1 else 0) =
        (Finset.univ.filter fun i ↦ g i = 1).card := by
      rw [Finset.card_filter]
    have hset : (Finset.univ.filter fun i ↦ g i = 1) = {i₁, i₂} := by ext i; simp [hspec i]
    rw [hfilt, hset, Finset.card_pair hlt.ne]
  · rcases hg i with h | h <;> simp [h]

private lemma card_matrixSupport_twoRow {r k : ℕ} {Q : Matrix (Fin r) (Fin k) ℕ}
    (h01 : Q.IsZeroOneValued) {c : Fin k} {i_lo i_hi : Fin r} (hlt : i_lo < i_hi)
    (hcol : ∀ i, Q i c = 1 ↔ i = i_lo ∨ i = i_hi) (hother : ∀ j, j ≠ c → ∑ i, Q i j = 1) :
    (matrixSupport Q).card = k + 1 := by
  rw [card_matrixSupport_eq_sum h01, Finset.sum_comm (f := fun i j ↦ Q i j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    sum_eq_two_of_eq_two_rows (fun i ↦ h01 i c) hlt hcol,
    Finset.sum_congr rfl fun j hj ↦ hother j (Finset.ne_of_mem_erase hj)]
  have := c.isLt; simp [Finset.card_erase_of_mem (Finset.mem_univ c)]; omega

/-- Every `u⁺`-pattern has support cardinality `u.length`. -/
theorem IsUPlusPattern.card_matrixSupport {β : Type*} {u : List β}
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ} (hQ : IsUPlusPattern u Q) :
    (matrixSupport Q).card = u.length := by
  have hu2 := hQ.two_le_length; obtain ⟨_, h01, _, _, _, hlt, hcol, hother, _⟩ :=
    isUPlusPattern_iff.mp hQ
  have := card_matrixSupport_twoRow h01 hlt hcol hother; omega

/-- Every `u⁻`-pattern has support cardinality `u.length`. -/
theorem IsUMinusPattern.card_matrixSupport {β : Type*} {u : List β}
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ} (hQ : IsUMinusPattern u Q) :
    (matrixSupport Q).card = u.length := by
  have hu2 := hQ.two_le_length; obtain ⟨_, h01, _, _, _, hlt, hcol, hother, _⟩ :=
    isUMinusPattern_iff.mp hQ
  have := card_matrixSupport_twoRow h01 hlt hcol hother; omega

/-- When `s.length ≤ N`, `seqToZeroOneMatrix n N s` has support cardinality `s.length`. -/
theorem card_matrixSupport_seqToZeroOneMatrix_of_le {n N : ℕ} {s : List (Fin n)}
    (hs : s.length ≤ N) : (matrixSupport (seqToZeroOneMatrix n N s)).card = s.length := by
  have hcol_sum : (∑ j : Fin N, ∑ i : Fin n, seqToZeroOneMatrix n N s i j) =
      ∑ j : Fin N, if j.val < s.length then 1 else 0 := Finset.sum_congr rfl fun j _ ↦ by
    split_ifs with hj
    · exact sum_col_seqToZeroOneMatrix_eq_one_of_lt s hj
    · exact sum_col_seqToZeroOneMatrix_eq_zero_of_ge s (Nat.le_of_not_lt hj)
  have hfilt : (Finset.univ.filter fun j : Fin N ↦ j.val < s.length) =
      Finset.univ.map (finCastLEOrderEmb hs).toEmbedding := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      RelEmbedding.coe_toEmbedding, finCastLEOrderEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
  rw [card_matrixSupport_eq_sum (isZeroOneValued_seqToZeroOneMatrix n N s),
    Finset.sum_comm (f := fun i j ↦ seqToZeroOneMatrix n N s i j), hcol_sum, ← Finset.card_filter,
    hfilt, Finset.card_map, Finset.card_fin]

end MatrixSupport

/-! ### 2. Pattern Placement Families and Sum Characterizations -/

section Placements

/-- Finite collection of all `u`-pattern placements inside `Fin n × Fin N`. -/
noncomputable def uPatternPlacements {β : Type*} (u : List β) (n N : ℕ) :
    Finset (Finset (Fin n × Fin N)) :=
  (Set.toFinite {P' : Finset (Fin n × Fin N) |
    ∃ (P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ)
      (ρ : Fin (distinctLetterCount u) ↪o Fin n) (κ : Fin u.length ↪o Fin N),
      IsUPattern u P ∧ P' = (matrixSupport P).image (fun p ↦ (ρ p.1, κ p.2))}).toFinset

/-- Definitional unfolding of `uPatternPlacements`. -/
theorem uPatternPlacements_def {β : Type*} (u : List β) (n N : ℕ) :
    uPatternPlacements u n N = (Set.toFinite {P' : Finset (Fin n × Fin N) |
      ∃ (P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ)
        (ρ : Fin (distinctLetterCount u) ↪o Fin n) (κ : Fin u.length ↪o Fin N),
        IsUPattern u P ∧ P' = (matrixSupport P).image (fun p ↦ (ρ p.1, κ p.2))}).toFinset := by rfl

/-- Membership characterization for `uPatternPlacements`. -/
@[simp, grind =]
theorem mem_uPatternPlacements_iff {β : Type*} {u : List β} {n N : ℕ}
    {P' : Finset (Fin n × Fin N)} : P' ∈ uPatternPlacements u n N ↔
      ∃ (P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ)
        (ρ : Fin (distinctLetterCount u) ↪o Fin n) (κ : Fin u.length ↪o Fin N),
        IsUPattern u P ∧ P' = (matrixSupport P).image (fun p ↦ (ρ p.1, κ p.2)) := by
  simp [uPatternPlacements]

/-- Finite collection of all `u⁺`-pattern placements inside `Fin n × Fin N`. -/
noncomputable def uPlusPatternPlacements {β : Type*} (u : List β) (n N : ℕ) :
    Finset (Finset (Fin n × Fin N)) :=
  (Set.toFinite {Q' : Finset (Fin n × Fin N) |
    ∃ (Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ)
      (ρ : Fin (distinctLetterCount u) ↪o Fin n) (κ : Fin (u.length - 1) ↪o Fin N),
      IsUPlusPattern u Q ∧ Q' = (matrixSupport Q).image (fun p ↦ (ρ p.1, κ p.2))}).toFinset

/-- Definitional unfolding of `uPlusPatternPlacements`. -/
theorem uPlusPatternPlacements_def {β : Type*} (u : List β) (n N : ℕ) :
    uPlusPatternPlacements u n N = (Set.toFinite {Q' : Finset (Fin n × Fin N) |
      ∃ (Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ)
        (ρ : Fin (distinctLetterCount u) ↪o Fin n) (κ : Fin (u.length - 1) ↪o Fin N),
        IsUPlusPattern u Q ∧
          Q' = (matrixSupport Q).image (fun p ↦ (ρ p.1, κ p.2))}).toFinset := by rfl

/-- Membership characterization for `uPlusPatternPlacements`. -/
@[simp, grind =]
theorem mem_uPlusPatternPlacements_iff {β : Type*} {u : List β} {n N : ℕ}
    {Q' : Finset (Fin n × Fin N)} : Q' ∈ uPlusPatternPlacements u n N ↔
      ∃ (Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ)
        (ρ : Fin (distinctLetterCount u) ↪o Fin n) (κ : Fin (u.length - 1) ↪o Fin N),
        IsUPlusPattern u Q ∧ Q' = (matrixSupport Q).image (fun p ↦ (ρ p.1, κ p.2)) := by
  simp [uPlusPatternPlacements]

/-- Finite collection of all `u⁻`-pattern placements inside `Fin n × Fin N`. -/
noncomputable def uMinusPatternPlacements {β : Type*} (u : List β) (n N : ℕ) :
    Finset (Finset (Fin n × Fin N)) :=
  (Set.toFinite {Q' : Finset (Fin n × Fin N) |
    ∃ (Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ)
      (ρ : Fin (distinctLetterCount u) ↪o Fin n) (κ : Fin (u.length - 1) ↪o Fin N),
      IsUMinusPattern u Q ∧ Q' = (matrixSupport Q).image (fun p ↦ (ρ p.1, κ p.2))}).toFinset

/-- Definitional unfolding of `uMinusPatternPlacements`. -/
theorem uMinusPatternPlacements_def {β : Type*} (u : List β) (n N : ℕ) :
    uMinusPatternPlacements u n N = (Set.toFinite {Q' : Finset (Fin n × Fin N) |
      ∃ (Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ)
        (ρ : Fin (distinctLetterCount u) ↪o Fin n) (κ : Fin (u.length - 1) ↪o Fin N),
        IsUMinusPattern u Q ∧
          Q' = (matrixSupport Q).image (fun p ↦ (ρ p.1, κ p.2))}).toFinset := by rfl

/-- Membership characterization for `uMinusPatternPlacements`. -/
@[simp, grind =]
theorem mem_uMinusPatternPlacements_iff {β : Type*} {u : List β} {n N : ℕ}
    {Q' : Finset (Fin n × Fin N)} : Q' ∈ uMinusPatternPlacements u n N ↔
      ∃ (Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ)
        (ρ : Fin (distinctLetterCount u) ↪o Fin n) (κ : Fin (u.length - 1) ↪o Fin N),
        IsUMinusPattern u Q ∧ Q' = (matrixSupport Q).image (fun p ↦ (ρ p.1, κ p.2)) := by
  simp [uMinusPatternPlacements]

/-- Combined family of all `u`-, `u⁺`-, and `u⁻`-pattern placements inside `Fin n × Fin N`. -/
noncomputable def uAllPatternPlacements {β : Type*} (u : List β) (n N : ℕ) :
    Finset (Finset (Fin n × Fin N)) :=
  uPatternPlacements u n N ∪ uPlusPatternPlacements u n N ∪ uMinusPatternPlacements u n N

/-- Definitional unfolding of `uAllPatternPlacements`. -/
theorem uAllPatternPlacements_def {β : Type*} (u : List β) (n N : ℕ) :
    uAllPatternPlacements u n N =
      uPatternPlacements u n N ∪ uPlusPatternPlacements u n N ∪ uMinusPatternPlacements u n N := by
  rfl

/-- Membership characterization for `uAllPatternPlacements`. -/
@[simp, grind =]
theorem mem_uAllPatternPlacements_iff {β : Type*} {u : List β} {n N : ℕ}
    {P' : Finset (Fin n × Fin N)} : P' ∈ uAllPatternPlacements u n N ↔
      P' ∈ uPatternPlacements u n N ∨ P' ∈ uPlusPatternPlacements u n N ∨
      P' ∈ uMinusPatternPlacements u n N := by
  simp only [uAllPatternPlacements, Finset.mem_union, or_assoc]

/-- Local star `A_{i, j}` of all `u`-, `u⁺`-, and `u⁻`-pattern placements containing cell `p`. -/
noncomputable def uAllPatternPlacementsAt {β : Type*} (u : List β) (n N : ℕ) (p : Fin n × Fin N) :
    Finset (Finset (Fin n × Fin N)) :=
  (uAllPatternPlacements u n N).filter fun P' ↦ p ∈ P'

/-- Definitional unfolding of `uAllPatternPlacementsAt`. -/
theorem uAllPatternPlacementsAt_def {β : Type*} (u : List β) (n N : ℕ) (p : Fin n × Fin N) :
    uAllPatternPlacementsAt u n N p = (uAllPatternPlacements u n N).filter fun P' ↦ p ∈ P' := by
  rfl

/-- Membership characterization for `uAllPatternPlacementsAt`. -/
@[simp, grind =]
theorem mem_uAllPatternPlacementsAt_iff {β : Type*} {u : List β} {n N : ℕ}
    {p : Fin n × Fin N} {P' : Finset (Fin n × Fin N)} :
    P' ∈ uAllPatternPlacementsAt u n N p ↔ P' ∈ uAllPatternPlacements u n N ∧ p ∈ P' := by
  simp [uAllPatternPlacementsAt]

end Placements

section PlacementProperties

private lemma image_pair_injective {m n m' n' : ℕ} (ρ : Fin m' ↪o Fin m) (κ : Fin n' ↪o Fin n) :
    Function.Injective (fun p : Fin m' × Fin n' ↦ (ρ p.1, κ p.2)) := fun _ _ h ↦
  Prod.ext (ρ.injective (congrArg Prod.fst h)) (κ.injective (congrArg Prod.snd h))

/-- Every `u`-pattern placement has cardinality `u.length`. -/
theorem card_mem_uPatternPlacements {β : Type*} {u : List β} {n N : ℕ}
    {P' : Finset (Fin n × Fin N)} (h : P' ∈ uPatternPlacements u n N) : P'.card = u.length := by
  obtain ⟨P, ρ, κ, hP, rfl⟩ := mem_uPatternPlacements_iff.mp h
  rw [Finset.card_image_of_injective _ (image_pair_injective ρ κ), hP.card_matrixSupport]

/-- Every `u⁺`-pattern placement has cardinality `u.length`. -/
theorem card_mem_uPlusPatternPlacements {β : Type*} {u : List β} {n N : ℕ}
    {Q' : Finset (Fin n × Fin N)} (h : Q' ∈ uPlusPatternPlacements u n N) : Q'.card = u.length := by
  obtain ⟨Q, ρ, κ, hQ, rfl⟩ := mem_uPlusPatternPlacements_iff.mp h
  rw [Finset.card_image_of_injective _ (image_pair_injective ρ κ), hQ.card_matrixSupport]

/-- Every `u⁻`-pattern placement has cardinality `u.length`. -/
theorem card_mem_uMinusPatternPlacements {β : Type*} {u : List β} {n N : ℕ}
    {Q' : Finset (Fin n × Fin N)} (h : Q' ∈ uMinusPatternPlacements u n N) :
    Q'.card = u.length := by
  obtain ⟨Q, ρ, κ, hQ, rfl⟩ := mem_uMinusPatternPlacements_iff.mp h
  rw [Finset.card_image_of_injective _ (image_pair_injective ρ κ), hQ.card_matrixSupport]

/-- Every placement in `uAllPatternPlacements u n N` has uniform cardinality `u.length`. -/
theorem card_mem_uAllPatternPlacements {β : Type*} {u : List β} {n N : ℕ}
    {P' : Finset (Fin n × Fin N)} (h : P' ∈ uAllPatternPlacements u n N) : P'.card = u.length := by
  rcases mem_uAllPatternPlacements_iff.mp h with h1 | h2 | h3
  exacts [card_mem_uPatternPlacements h1, card_mem_uPlusPatternPlacements h2,
    card_mem_uMinusPatternPlacements h3]

private lemma exists_orderEmb_with_mem {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (x : Fin n) :
    ∃ (ρ : Fin m ↪o Fin n) (idx : Fin m), ρ idx = x := by
  classical
  have hsub_le : m - 1 ≤ ({x}ᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    exact Nat.sub_le_sub_right hmn 1
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hsub_le
  have hS_card : (insert x S₀).card = m := by
    rw [Finset.card_insert_of_notMem fun hx ↦ by simpa using hS₀_sub hx, hS₀_card,
      Nat.sub_add_cancel hm]
  obtain ⟨idx, hidx⟩ : x ∈ Set.range ((insert x S₀).orderEmbOfFin hS_card) := by
    rw [Finset.range_orderEmbOfFin _ hS_card]; exact Finset.mem_insert_self x S₀
  exact ⟨(insert x S₀).orderEmbOfFin hS_card, idx, hidx⟩

/-- Whenever `distinctLetterCount u ≤ n`, `u.length ≤ N`, and `1 ≤ u.length`, every cell `(i, j)`
belongs to at least one `u`-pattern placement in `Fin n × Fin N`. -/
theorem uPatternPlacements_filter_mem_nonempty {β : Type*} {u : List β} {n N : ℕ}
    (hr : distinctLetterCount u ≤ n) (hk : u.length ≤ N) (hpos : 1 ≤ u.length) (p : Fin n × Fin N) :
    {P' ∈ uPatternPlacements u n N | p ∈ P'}.Nonempty := by
  classical
  rcases p with ⟨i, j⟩
  obtain ⟨ρ, row, hrow⟩ := exists_orderEmb_with_mem
    (distinctLetterCount_pos_iff.mpr (List.ne_nil_of_length_pos hpos)) hr i
  obtain ⟨κ, col, hcol⟩ := exists_orderEmb_with_mem hpos hk j
  let eD : ↥u.toFinset ≃ Fin (distinctLetterCount u) := u.toFinset.equivFin.trans
    (Fin.castOrderIso (distinctLetterCount_eq_toFinset_card u).symm).toEquiv
  let u_col : ↥u.toFinset := ⟨u[col], List.mem_toFinset.mpr (List.getElem_mem _)⟩
  let σ : ↥u.toFinset ≃ Fin (distinctLetterCount u) := eD.trans (Equiv.swap (eD u_col) row)
  let g : β → Fin (distinctLetterCount u) := fun x ↦ if hx : x ∈ u.toFinset then σ ⟨x, hx⟩ else row
  let f : Fin u.length → Fin (distinctLetterCount u) := fun t ↦ g u[t]
  have hiso : IsSeqIso u (List.ofFn f) := by
    rw [show List.ofFn f = u.map g from List.ext_getElem (by simp) fun t _ _ ↦ by simp [f]]
    exact isSeqIso_of_injOn fun x hx y hy hxy ↦ by
      have hx' := List.mem_toFinset.mpr hx; have hy' := List.mem_toFinset.mpr hy
      simp only [g, hx', hy', ↓reduceDIte] at hxy; exact congrArg Subtype.val (σ.injective hxy)
  let P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ :=
    Matrix.of fun a b ↦ if f b = a then 1 else 0
  have hP : IsUPattern u P := isUPattern_iff.mpr
    ⟨fun a b ↦ by simp only [P, Matrix.of_apply]; split_ifs <;> simp,
     fun b ↦ by simp [P], f, fun b ↦ by simp [P], hiso⟩
  refine ⟨(matrixSupport P).image (fun q ↦ (ρ q.1, κ q.2)),
    Finset.mem_filter.mpr ⟨mem_uPatternPlacements_iff.mpr ⟨P, ρ, κ, hP, rfl⟩,
      Finset.mem_image.mpr ⟨(row, col), mem_matrixSupport_iff.mpr (by
        have : u[col] ∈ u.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
        simp [P, f, g, σ, u_col]), Prod.ext hrow hcol⟩⟩⟩

/-- Every local star `uAllPatternPlacementsAt u n N p` is nonempty when `distinctLetterCount u ≤ n`,
`u.length ≤ N`, and `1 ≤ u.length`. -/
theorem uAllPatternPlacementsAt_nonempty {β : Type*} {u : List β} {n N : ℕ}
    (hr : distinctLetterCount u ≤ n) (hk : u.length ≤ N) (hpos : 1 ≤ u.length) (p : Fin n × Fin N) :
    (uAllPatternPlacementsAt u n N p).Nonempty := by
  obtain ⟨P', hP'⟩ := uPatternPlacements_filter_mem_nonempty hr hk hpos p
  obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hP'
  exact ⟨P', mem_uAllPatternPlacementsAt_iff.mpr ⟨mem_uAllPatternPlacements_iff.mpr (Or.inl hmem),
    hp⟩⟩

/-- Matrix containment of a `u`-pattern is equivalent to containing a `u`-pattern placement in
`matrixSupport A`. -/
theorem matrixContainsZeroOne_uPattern_iff_exists_subset {β : Type*} {n N : ℕ}
    {A : Matrix (Fin n) (Fin N) ℕ} (u : List β) :
    (∃ P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ,
        IsUPattern u P ∧ MatrixContainsZeroOne A P) ↔
      ∃ P' ∈ uPatternPlacements u n N, P' ⊆ matrixSupport A := by
  refine ⟨fun ⟨P, hP, hcont⟩ ↦ ?_, fun ⟨P', hmem, hsub⟩ ↦ ?_⟩
  · obtain ⟨ρ, κ, hsub⟩ := matrixContainsZeroOne_iff_exists_image_subset.mp hcont
    exact ⟨_, mem_uPatternPlacements_iff.mpr ⟨P, ρ, κ, hP, rfl⟩, hsub⟩
  · obtain ⟨P, ρ, κ, hP, rfl⟩ := mem_uPatternPlacements_iff.mp hmem
    exact ⟨P, hP, matrixContainsZeroOne_iff_exists_image_subset.mpr ⟨ρ, κ, hsub⟩⟩

/-- Sequence copy containment in `s` (`s.length ≤ N`) is equivalent to containing a `u`-pattern
placement inside `matrixSupport (seqToZeroOneMatrix n N s)`. -/
theorem containsSeqCopy_iff_exists_uPatternPlacement_subset {β : Type*} {n N : ℕ}
    {s : List (Fin n)} (hs : s.length ≤ N) (u : List β) :
    ContainsSeqCopy s u ↔
      ∃ P' ∈ uPatternPlacements u n N, P' ⊆ matrixSupport (seqToZeroOneMatrix n N s) :=
  (containsSeqCopy_iff_matrixContains_uPattern hs u).trans
    (matrixContainsZeroOne_uPattern_iff_exists_subset u)

/-- Matrix containment of a `u⁺`-pattern is equivalent to containing a `u⁺`-pattern placement in
`matrixSupport A`. -/
theorem matrixContainsZeroOne_uPlusPattern_iff_exists_subset {β : Type*} {n N : ℕ}
    {A : Matrix (Fin n) (Fin N) ℕ} (u : List β) :
    (∃ Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ,
        IsUPlusPattern u Q ∧ MatrixContainsZeroOne A Q) ↔
      ∃ Q' ∈ uPlusPatternPlacements u n N, Q' ⊆ matrixSupport A := by
  refine ⟨fun ⟨Q, hQ, hcont⟩ ↦ ?_, fun ⟨Q', hmem, hsub⟩ ↦ ?_⟩
  · obtain ⟨ρ, κ, hsub⟩ := matrixContainsZeroOne_iff_exists_image_subset.mp hcont
    exact ⟨_, mem_uPlusPatternPlacements_iff.mpr ⟨Q, ρ, κ, hQ, rfl⟩, hsub⟩
  · obtain ⟨Q, ρ, κ, hQ, rfl⟩ := mem_uPlusPatternPlacements_iff.mp hmem
    exact ⟨Q, hQ, matrixContainsZeroOne_iff_exists_image_subset.mpr ⟨ρ, κ, hsub⟩⟩

/-- Matrix containment of a `u⁻`-pattern is equivalent to containing a `u⁻`-pattern placement in
`matrixSupport A`. -/
theorem matrixContainsZeroOne_uMinusPattern_iff_exists_subset {β : Type*} {n N : ℕ}
    {A : Matrix (Fin n) (Fin N) ℕ} (u : List β) :
    (∃ Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ,
        IsUMinusPattern u Q ∧ MatrixContainsZeroOne A Q) ↔
      ∃ Q' ∈ uMinusPatternPlacements u n N, Q' ⊆ matrixSupport A := by
  refine ⟨fun ⟨Q, hQ, hcont⟩ ↦ ?_, fun ⟨Q', hmem, hsub⟩ ↦ ?_⟩
  · obtain ⟨ρ, κ, hsub⟩ := matrixContainsZeroOne_iff_exists_image_subset.mp hcont
    exact ⟨_, mem_uMinusPatternPlacements_iff.mpr ⟨Q, ρ, κ, hQ, rfl⟩, hsub⟩
  · obtain ⟨Q, ρ, κ, hQ, rfl⟩ := mem_uMinusPatternPlacements_iff.mp hmem
    exact ⟨Q, hQ, matrixContainsZeroOne_iff_exists_image_subset.mpr ⟨ρ, κ, hsub⟩⟩

private lemma uPatternPlacements_subset_of_isSeqIso {β γ : Type*} {u₁ : List β} {u₂ : List γ}
    (hiso : IsSeqIso u₁ u₂) (n N : ℕ) : uPatternPlacements u₁ n N ⊆ uPatternPlacements u₂ n N := by
  intro P' hmem; obtain ⟨P, ρ, κ, hP, rfl⟩ := mem_uPatternPlacements_iff.mp hmem
  let eR := Fin.castOrderIso hiso.distinctLetterCount_eq; let eC := Fin.castOrderIso hiso.length_eq
  let P₂ : Matrix (Fin (distinctLetterCount u₂)) (Fin u₂.length) ℕ := P.submatrix eR.symm eC.symm
  have hP₂ : IsUPattern u₂ P₂ := by
    obtain ⟨h01, hcol, f, hf, hfiso⟩ := isUPattern_iff.mp hP
    have hiso_f : IsSeqIso (List.ofFn f) (List.ofFn fun j ↦ eR (f (eC.symm j))) := by
      refine ⟨by simp [hiso.length_eq], fun a b ↦ ?_⟩
      simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_ofFn]
      have ha1 : a.val < u₁.length := by simpa using a.isLt
      have hb1 : b.val < u₁.length := by simpa using b.isLt
      have ha : eC.symm ⟨a.val, hiso.length_eq ▸ ha1⟩ = ⟨a.val, ha1⟩ := by ext; simp [eC]
      have hb : eC.symm ⟨b.val, hiso.length_eq ▸ hb1⟩ = ⟨b.val, hb1⟩ := by ext; simp [eC]
      rw [ha, hb, eR.injective.eq_iff]
    refine isUPattern_iff.mpr ⟨fun _ _ ↦ h01 _ _, fun j ↦ ?_, fun j ↦ eR (f (eC.symm j)),
      fun j ↦ by simpa [P₂] using hf (eC.symm j), hiso.symm.trans (hfiso.trans hiso_f)⟩
    simpa [P₂] using (Equiv.sum_comp eR.symm.toEquiv (fun i ↦ P i (eC.symm j))).trans
      (hcol (eC.symm j))
  refine mem_uPatternPlacements_iff.mpr
    ⟨P₂, eR.symm.toOrderEmbedding.trans ρ, eC.symm.toOrderEmbedding.trans κ, hP₂, ?_⟩
  ext ⟨x, y⟩; simp only [Finset.mem_image, mem_matrixSupport_iff, Prod.exists]
  exact ⟨fun ⟨a, b, hab, hxy⟩ ↦ ⟨eR a, eC b, by simpa [P₂] using hab, by simpa using hxy⟩,
    fun ⟨a, b, hab, hxy⟩ ↦ ⟨eR.symm a, eC.symm b, hab, by simpa using hxy⟩⟩

/-- Isomorphic pattern words induce identical `u`-pattern placement sets. -/
theorem uPatternPlacements_congr {β γ : Type*} {u₁ : List β} {u₂ : List γ}
    (hiso : IsSeqIso u₁ u₂) (n N : ℕ) : uPatternPlacements u₁ n N = uPatternPlacements u₂ n N :=
  Finset.Subset.antisymm (uPatternPlacements_subset_of_isSeqIso hiso n N)
    (uPatternPlacements_subset_of_isSeqIso hiso.symm n N)

/-- For `{0, 1}`-bounded weights `x`, achieving the cardinality sum `∑ p ∈ P', x p = P'.card`
is equivalent to every element of `P'` having weight `1`. -/
theorem sum_eq_card_iff_forall_eq_one {α : Type*} {P' : Finset α} {x : α → ℕ}
    (hx : ∀ p ∈ P', x p ≤ 1) : ∑ p ∈ P', x p = P'.card ↔ ∀ p ∈ P', x p = 1 := by
  classical
  refine ⟨fun h p hp ↦ ?_, fun h ↦ by rw [Finset.sum_congr rfl h]; simp⟩
  by_contra hne
  have hsum : ∑ q ∈ P', x q < ∑ _q ∈ P', 1 := by
    rw [← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hp]
    exact Nat.add_lt_add_of_lt_of_le (lt_of_le_of_ne (hx p hp) hne)
      (Finset.sum_le_sum fun q hq ↦ hx q (Finset.mem_of_mem_erase hq))
  simp at hsum; omega

/-- When `p₀ ∈ P'` has weight `0` and all weights are at most `1`, `∑ p ∈ P', x p = P'.card - 1`
is equivalent to every element of `P'.erase p₀` having weight `1`. -/
theorem sum_eq_card_sub_one_iff_erase_eq_one {α : Type*} [DecidableEq α] {P' : Finset α} {x : α → ℕ}
    (hx : ∀ p ∈ P', x p ≤ 1) {p₀ : α} (hp₀ : p₀ ∈ P') (hx₀ : x p₀ = 0) :
    ∑ p ∈ P', x p = P'.card - 1 ↔ ∀ p ∈ P'.erase p₀, x p = 1 := by
  rw [← Finset.add_sum_erase _ _ hp₀, hx₀, zero_add, ← Finset.card_erase_of_mem hp₀]
  exact sum_eq_card_iff_forall_eq_one fun p hp ↦ hx p (Finset.mem_of_mem_erase hp)

/-- For a `{0, 1}`-valued matrix `A` and a `k`-element subset `P'`, `P' ⊆ matrixSupport A` is
equivalent to `∑ p ∈ P', A p.1 p.2 = k`. -/
theorem sum_matrix_eq_length_iff_subset_matrixSupport {n N : ℕ} {A : Matrix (Fin n) (Fin N) ℕ}
    (hA : A.IsZeroOneValued) {P' : Finset (Fin n × Fin N)} {k : ℕ} (hk : P'.card = k) :
    P' ⊆ matrixSupport A ↔ ∑ p ∈ P', A p.1 p.2 = k := by
  rw [← hk, sum_eq_card_iff_forall_eq_one fun p _ ↦ by rcases hA p.1 p.2 with h0 | h1 <;> omega]
  exact ⟨fun h p hp ↦ mem_matrixSupport_iff.mp (h hp),
    fun h p hp ↦ mem_matrixSupport_iff.mpr (h p hp)⟩

/-- When `p₀ ∈ P'` has `A p₀.1 p₀.2 = 0` and `P'.card = k`, `P'.erase p₀ ⊆ matrixSupport A` is
equivalent to `∑ p ∈ P', A p.1 p.2 = k - 1`. -/
theorem sum_matrix_eq_length_sub_one_iff_erase_subset {n N : ℕ} {A : Matrix (Fin n) (Fin N) ℕ}
    (hA : A.IsZeroOneValued) {P' : Finset (Fin n × Fin N)} {k : ℕ} (hk : P'.card = k)
    {p₀ : Fin n × Fin N} (hp₀ : p₀ ∈ P') (hA₀ : A p₀.1 p₀.2 = 0) :
    P'.erase p₀ ⊆ matrixSupport A ↔ ∑ p ∈ P', A p.1 p.2 = k - 1 := by
  rw [← hk, sum_eq_card_sub_one_iff_erase_eq_one
    (fun p _ ↦ by rcases hA p.1 p.2 with h0 | h1 <;> omega) hp₀ hA₀]
  exact ⟨fun h p hp ↦ mem_matrixSupport_iff.mp (h hp),
    fun h p hp ↦ mem_matrixSupport_iff.mpr (h p hp)⟩

end PlacementProperties

/-! ### 3. Bidirectional Insertion Bridges -/

section InsertionBridges

private lemma insertAt_getElem_lt {α : Type*} (s : List α) (p : Fin (s.length + 1)) (a : α)
    {k : ℕ} (hk : k < p.val) :
    (insertAt s p a)[k]'(by rw [length_insertAt]; exact lt_trans hk p.isLt) =
      s[k]'(lt_of_lt_of_le hk (Nat.lt_succ_iff.mp p.isLt)) := by
  have hlen : (s.take p.val).length = p.val := by simp [List.length_take, Nat.lt_succ_iff.mp p.isLt]
  simp only [insertAt_def, List.getElem_append_left (by omega : k < (s.take p.val).length),
    List.getElem_take]

private lemma insertAt_getElem_eq {α : Type*} (s : List α) (p : Fin (s.length + 1)) (a : α) :
    (insertAt s p a)[p.val]'(by rw [length_insertAt]; exact p.isLt) = a := by
  have hlen : (s.take p.val).length = p.val := by simp [List.length_take, Nat.lt_succ_iff.mp p.isLt]
  simp only [insertAt_def, List.getElem_append_right (by omega : (s.take p.val).length ≤ p.val),
    hlen, Nat.sub_self, List.getElem_cons_zero]

private lemma insertAt_getElem_gt {α : Type*} (s : List α) (p : Fin (s.length + 1)) (a : α)
    {k : ℕ} (hk_gt : p.val < k) (hk_lt : k < s.length + 1) :
    (insertAt s p a)[k]'(by rw [length_insertAt]; exact hk_lt) = s[k - 1]'(by omega) := by
  have hlen : (s.take p.val).length = p.val := by simp [List.length_take, Nat.lt_succ_iff.mp p.isLt]
  obtain ⟨d, hd⟩ : ∃ d, k - p.val = d + 1 := ⟨k - p.val - 1, by omega⟩
  simp only [insertAt_def, List.getElem_append_right (by omega : (s.take p.val).length ≤ k), hlen,
    hd, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega

private lemma mk_twoRow_insertion_placement {β : Type*} {n N : ℕ}
    {s : List (Fin n)} {u : List β} (hu2 : 2 ≤ u.length) (hsN : s.length ≤ N)
    (a : Fin n) (j : Fin s.length) (ρ : Fin (distinctLetterCount u) ↪o Fin n)
    (f : Fin u.length → Fin (distinctLetterCount u)) (hf_iso : IsSeqIso u (List.ofFn f))
    (c : Fin (u.length - 1)) (κ₀ : Fin (u.length - 1) → Fin s.length)
    (hκ₀_mono : StrictMono κ₀) (hκ₀_c : κ₀ c = j) (t_new t_old : Fin u.length)
    (hpair : (t_new.val = c.val ∧ t_old.val = c.val + 1) ∨ (t_old.val = c.val ∧
        t_new.val = c.val + 1))
    (ha_eq : ρ (f t_new) = a) (hs_j : s[j] = ρ (f t_old)) (hi_ne : f t_new ≠ f t_old)
    (hκ₀_other : ∀ col : Fin (u.length - 1), col ≠ c →
      s[κ₀ col] = ρ (if col.val < c.val then f ⟨col.val, by omega⟩ else f ⟨col.val +
          1, by omega⟩)) :
    ∃ P' ∈ uAllPatternPlacements u n N, (a, Fin.castLE hsN j) ∈ P' ∧
      P'.erase (a, Fin.castLE hsN j) ⊆ matrixSupport (seqToZeroOneMatrix n N s) := by
  let rowOf : Fin (u.length - 1) → Fin (distinctLetterCount u) := fun col ↦
    if col.val < c.val then f ⟨col.val, by omega⟩ else f ⟨col.val + 1, by omega⟩
  let κ : Fin (u.length - 1) ↪o Fin N :=
    (OrderEmbedding.ofStrictMono κ₀ hκ₀_mono).trans (finCastLEOrderEmb hsN)
  let r_c : Fin (distinctLetterCount u) := f ⟨c.val, by omega⟩
  let r_s : Fin (distinctLetterCount u) := f ⟨c.val + 1, by omega⟩
  have hpair_rows : (r_c = f t_new ∧ r_s = f t_old) ∨ (r_c = f t_old ∧ r_s = f t_new) := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg f (Fin.ext h1.symm), congrArg f (Fin.ext h2.symm)⟩
    · exact Or.inr ⟨congrArg f (Fin.ext h1.symm), congrArg f (Fin.ext h2.symm)⟩
  have hne_rc_rs : r_c ≠ r_s := by
    rcases hpair_rows with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2]]
    exacts [hi_ne, hi_ne.symm]
  let i_lo : Fin (distinctLetterCount u) := min r_c r_s
  let i_hi : Fin (distinctLetterCount u) := max r_c r_s
  have h_ilo_hi : i_lo < i_hi := lt_of_le_of_ne min_le_max (by
    rcases lt_or_gt_of_ne hne_rc_rs with h | h <;> simp [i_lo, i_hi, h.le, h.ne])
  let Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ := Matrix.of fun r col ↦
    if col = c then if r = i_lo ∨ r = i_hi then 1 else 0 else if rowOf col = r then 1 else 0
  have hQ01 : Q.IsZeroOneValued := fun r col ↦ by simp only [Q, Matrix.of_apply]; split_ifs <;> simp
  have hQcol : ∀ r, Q r c = 1 ↔ r = i_lo ∨ r = i_hi := fun r ↦ by
    simp only [Q, Matrix.of_apply, ↓reduceIte]; split_ifs with h <;> simp [h]
  have hQother : ∀ col, col ≠ c → ∑ r, Q r col = 1 := fun col hc ↦ by simp [Q, hc]
  have hQrowOf : ∀ col, col ≠ c → Q (rowOf col) col = 1 := fun col hc ↦ by simp [Q, hc]
  have hexp : expandTwoRowColumn c r_c r_s rowOf = List.ofFn f := by
    refine List.ext_getElem (by simp; omega) fun k _ hk₂ ↦ ?_
    have hku : k < u.length := by simpa using hk₂
    simp only [List.getElem_ofFn]; rcases lt_trichotomy k c.val with hlt | rfl | hgt
    · rw [getElem_expandTwoRowColumn_lt c r_c r_s rowOf hlt]
      simp only [rowOf, hlt, ↓reduceIte]
    · rw [getElem_expandTwoRowColumn_eq]
    · rcases eq_or_ne k (c.val + 1) with rfl | hne
      · rw [getElem_expandTwoRowColumn_succ]
      · rw [getElem_expandTwoRowColumn_gt c r_c r_s rowOf (by omega) (by omega)]
        have hnot_lt : ¬ k - 1 < c.val := by omega
        simp only [rowOf, hnot_lt, ↓reduceIte]
        exact congrArg f (Fin.ext (by dsimp; omega))
  let Q' : Finset (Fin n × Fin N) := (matrixSupport Q).image (fun q ↦ (ρ q.1, κ q.2))
  have hft_mem : f t_new = i_lo ∨ f t_new = i_hi := by
    rcases le_total r_c r_s with hle | hle
    · rcases hpair_rows with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [i_lo, i_hi, h1, h2, min_eq_left hle, max_eq_right hle]
    · rcases hpair_rows with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [i_lo, i_hi, h1, h2, min_eq_right hle, max_eq_left hle]
  have hmem_pt : (a, Fin.castLE hsN j) ∈ Q' :=
    Finset.mem_image.mpr ⟨(f t_new, c), mem_matrixSupport_iff.mpr ((hQcol (f t_new)).mpr hft_mem),
      Prod.ext ha_eq (by simp [κ, hκ₀_c])⟩
  have hsub : Q'.erase (a, Fin.castLE hsN j) ⊆ matrixSupport (seqToZeroOneMatrix n N s) := by
    intro q hq; obtain ⟨hq_ne, hq_mem⟩ := Finset.mem_erase.mp hq
    obtain ⟨⟨r, col⟩, hrc, rfl⟩ := Finset.mem_image.mp hq_mem
    have hrc1 : Q r col = 1 := mem_matrixSupport_iff.mp hrc
    by_cases hcolc : col = c
    · subst hcolc
      have hr_ne : r ≠ f t_new := fun heq ↦
        hq_ne (by subst heq; exact Prod.ext ha_eq (by simp [κ, hκ₀_c]))
      have hr_old : r = f t_old := by
        rcases le_total r_c r_s with hle | hle
        · have hlo : i_lo = r_c := min_eq_left hle; have hhi : i_hi = r_s := max_eq_right hle
          rcases (hQcol r).mp hrc1 with h | h <;>
            rcases hpair_rows with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
        · have hlo : i_lo = r_s := min_eq_right hle; have hhi : i_hi = r_c := max_eq_left hle
          rcases (hQcol r).mp hrc1 with h | h <;>
            rcases hpair_rows with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
      subst hr_old; rw [mem_matrixSupport_iff, seqToZeroOneMatrix_eq_one_iff]
      exact ⟨by simp [κ, hκ₀_c], by simpa [κ, hκ₀_c] using hs_j⟩
    · have hrow_eq : rowOf col = r := by
        simp only [Q, Matrix.of_apply, hcolc, ↓reduceIte] at hrc1; by_contra hne; simp [hne] at hrc1
      subst hrow_eq; rw [mem_matrixSupport_iff, seqToZeroOneMatrix_eq_one_iff]
      exact ⟨by simp [κ], by simpa [κ, rowOf] using hκ₀_other col hcolc⟩
  have h_exp_iso : IsSeqIso u (expandTwoRowColumn c r_c r_s rowOf) := hexp ▸ hf_iso
  refine ⟨Q', mem_uAllPatternPlacements_iff.mpr ?_, hmem_pt, hsub⟩
  rcases lt_or_gt_of_ne hne_rc_rs with hlt | hgt
  · exact Or.inr (Or.inr (mem_uMinusPatternPlacements_iff.mpr ⟨Q, ρ, κ, isUMinusPattern_iff.mpr
      ⟨by omega, hQ01, c, i_lo, i_hi, h_ilo_hi, hQcol, hQother, rowOf, hQrowOf,
       by simpa [i_lo, i_hi, min_eq_left hlt.le, max_eq_right hlt.le] using h_exp_iso⟩, rfl⟩))
  · exact Or.inr (Or.inl (mem_uPlusPatternPlacements_iff.mpr ⟨Q, ρ, κ, isUPlusPattern_iff.mpr
      ⟨by omega, hQ01, c, i_lo, i_hi, h_ilo_hi, hQcol, hQother, rowOf, hQrowOf,
       by simpa [i_lo, i_hi, min_eq_right hgt.le, max_eq_left hgt.le] using h_exp_iso⟩, rfl⟩))

/-- Forward insertion bridge for patterns: if `s` avoids `u` (`2 ≤ u.length`), `insertAt s p a`
is `2`-sparse (`IsRSparse 2`), `s.length ≤ N`, and `insertAt s p a` contains a copy of `u`, then
there exist `j : Fin s.length` and `P' ∈ uAllPatternPlacements u n N` with `(a, Fin.castLE hsN j)`
in `P'` and `P'.erase (a, Fin.castLE hsN j) ⊆ matrixSupport (seqToZeroOneMatrix n N s)`. -/
theorem exists_uAllPatternPlacement_of_containsSeqCopy_insertAt {β : Type*} {n N : ℕ}
    {s : List (Fin n)} {u : List β} (hu2 : 2 ≤ u.length) (p : Fin (s.length + 1)) (a : Fin n)
    (hav : AvoidsSeq s u) (hsp2 : IsRSparse 2 (insertAt s p a)) (hsN : s.length ≤ N)
    (hcopy : ContainsSeqCopy (insertAt s p a) u) :
    ∃ (j : Fin s.length) (P' : Finset (Fin n × Fin N)), P' ∈ uAllPatternPlacements u n N ∧
      (a, Fin.castLE hsN j) ∈ P' ∧
      P'.erase (a, Fin.castLE hsN j) ⊆ matrixSupport (seqToZeroOneMatrix n N s) := by
  have hs'_len : (insertAt s p a).length = s.length + 1 := length_insertAt s p a
  obtain ⟨e, he⟩ := containsSeqCopy_iff_exists_orderEmbedding.mp hcopy
  have hs1 : 1 ≤ s.length := by
    by_contra hs0; push Not at hs0
    have : u.length ≤ (insertAt s p a).length := by
      simpa using Fintype.card_le_of_injective e e.injective
    rw [hs'_len, show s.length = 0 by omega] at this; omega
  have hex_t : ∃ t : Fin u.length, (e t).val = p.val := by
    by_contra hno; push Not at hno; apply hav; rw [containsSeqCopy_iff_exists_orderEmbedding]
    let e₀ : Fin u.length → Fin s.length := fun k ↦
      if hlt : (e k).val < p.val then ⟨(e k).val, by have := p.isLt; omega⟩
      else ⟨(e k).val - 1, by have hlt_len : (e k).val < s.length + 1 :=
          hs'_len ▸ (e k).isLt; omega⟩
    let e_emb : Fin u.length ↪o Fin s.length := OrderEmbedding.ofStrictMono e₀ (fun k₁ k₂ hk ↦ by
      have h12 : (e k₁).val < (e k₂).val := e.strictMono hk; have hne1 := hno k₁; have hne2 :=
          hno k₂
      dsimp only [e₀]; split_ifs <;> exact Fin.lt_def.mpr (by dsimp; omega))
    have he_val : ∀ k, (e_emb k).val = (e₀ k).val := fun _ ↦ rfl
    refine ⟨e_emb, fun i j ↦ ?_⟩
    have hget : ∀ k, s[e_emb k] = (insertAt s p a)[e k] := fun k ↦ by
      simp only [Fin.getElem_fin, he_val]; have hne := hno k; dsimp only [e₀]
      split_ifs with hlt
      · exact (insertAt_getElem_lt s p a hlt).symm
      · exact (insertAt_getElem_gt s p a (by omega) (hs'_len ▸ (e k).isLt)).symm
    rw [hget i, hget j]; exact he i j
  obtain ⟨t, ht⟩ := hex_t
  have hs'_at_p : (insertAt s p a)[e t] = a := by
    simp only [Fin.getElem_fin, ht]; exact insertAt_getElem_eq s p a
  let w : List (Fin n) := List.ofFn fun k : Fin u.length ↦ (insertAt s p a)[e k]
  obtain ⟨ρ, f, hρf, hf_iso⟩ := exists_orderEmb_seqIso_ofFn
    (⟨by simp [w], fun i j ↦ by
      simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_ofFn, w]; exact he _ _⟩ : IsSeqIso u w)
  have hρf' : ∀ k : Fin u.length, ρ (f k) = (insertAt s p a)[e k] := fun k ↦ by
    simpa [w] using hρf k
  have ha_eq : ρ (f t) = a := (hρf' t).trans hs'_at_p
  let pos : Fin u.length → ℕ := fun k ↦ if k < t then (e k).val else (e k).val - 1
  have hpos_lt : ∀ {k : Fin u.length}, k ≠ t → pos k < s.length := fun {k} hkt ↦ by
    dsimp only [pos]; split_ifs with hlt
    · have := Fin.lt_def.mp (e.strictMono hlt); have := p.isLt; omega
    · have := Fin.lt_def.mp (e.strictMono (lt_of_le_of_ne (le_of_not_gt hlt) hkt.symm))
      have hlt_len : (e k).val < s.length + 1 := hs'_len ▸ (e k).isLt; omega
  have hpos_get : ∀ {k : Fin u.length} (hk : k ≠ t), s[pos k]'(hpos_lt hk) = ρ (f k) :=
    fun {k} hk ↦ by
      rw [hρf' k]; dsimp only [pos]; split_ifs with hlt
      · exact (insertAt_getElem_lt s p a (ht ▸ e.strictMono hlt)).symm
      · exact (insertAt_getElem_gt s p a
          (ht ▸ e.strictMono (lt_of_le_of_ne (le_of_not_gt hlt) hk.symm))
          (hs'_len ▸ (e k).isLt)).symm
  have hpos_mono : ∀ {k₁ k₂ : Fin u.length}, k₁ ≠ t → k₂ ≠ t → k₁ < k₂ → pos k₁ < pos k₂ :=
    fun {k₁ k₂} hk₁ hk₂ hlt ↦ by
      have he12 := e.strictMono hlt; dsimp only [pos]
      by_cases h1 : k₁ < t <;> by_cases h2 : k₂ < t
      · simp [h1, h2, he12]
      · have := Fin.lt_def.mp (e.strictMono (lt_of_le_of_ne (le_of_not_gt h2) hk₂.symm))
        have := Fin.lt_def.mp (e.strictMono h1); simp only [h1, h2, ↓reduceIte]; omega
      · exfalso; have : t < k₁ := lt_of_le_of_ne (le_of_not_gt h1) hk₁.symm; omega
      · have := Fin.lt_def.mp (e.strictMono (lt_of_le_of_ne (le_of_not_gt h1) hk₁.symm))
        simp only [h1, h2, ↓reduceIte]; omega
  by_cases hgap : ∃ j : Fin s.length,
      (∀ k : Fin u.length, k < t → pos k < j.val) ∧ (∀ k : Fin u.length, t < k → j.val < pos k)
  · obtain ⟨j, hjl, hjr⟩ := hgap
    let κ₀ : Fin u.length → Fin s.length := fun k ↦ if hk : k = t then j else ⟨pos k, hpos_lt hk⟩
    have hκ₀_mono : StrictMono κ₀ := fun k₁ k₂ hk ↦ by
      by_cases h1 : k₁ = t <;> by_cases h2 : k₂ = t <;> simp only [κ₀, h1, h2, ↓reduceDIte]
      · exfalso; subst h1 h2; exact lt_irrefl _ hk
      · exact Fin.lt_def.mpr (hjr k₂ (h1 ▸ hk))
      · exact Fin.lt_def.mpr (hjl k₁ (h2 ▸ hk))
      · exact Fin.lt_def.mpr (hpos_mono h1 h2 hk)
    let κ := (OrderEmbedding.ofStrictMono κ₀ hκ₀_mono).trans (finCastLEOrderEmb hsN)
    let P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ :=
      Matrix.of fun x y ↦ if f y = x then 1 else 0
    have hP : IsUPattern u P := isUPattern_iff.mpr
      ⟨fun x y ↦ by simp only [P, Matrix.of_apply]; split_ifs <;> simp,
       fun y ↦ by simp [P], f, fun y ↦ by simp [P], hf_iso⟩
    refine ⟨j, (matrixSupport P).image (fun q ↦ (ρ q.1, κ q.2)), mem_uAllPatternPlacements_iff.mpr
      (Or.inl (mem_uPatternPlacements_iff.mpr ⟨P, ρ, κ, hP, rfl⟩)),
      Finset.mem_image.mpr ⟨(f t, t), mem_matrixSupport_iff.mpr (by simp [P]),
        Prod.ext ha_eq (by simp [κ, κ₀])⟩, fun q hq ↦ ?_⟩
    obtain ⟨hq_ne, hq_mem⟩ := Finset.mem_erase.mp hq
    obtain ⟨⟨x, k⟩, hxk, rfl⟩ := Finset.mem_image.mp hq_mem
    have hfx : f k = x := by
      have := mem_matrixSupport_iff.mp hxk; simp only [P, Matrix.of_apply] at this
      by_contra hne; simp [hne] at this
    subst hfx; have hkt : k ≠ t := fun heq ↦
      hq_ne (by subst heq; exact Prod.ext ha_eq (by simp [κ, κ₀]))
    rw [mem_matrixSupport_iff, seqToZeroOneMatrix_eq_one_iff]
    exact ⟨by simpa [κ, κ₀, hkt] using hpos_lt hkt, by simpa [κ, κ₀, hkt] using hpos_get hkt⟩
  · let lo : ℕ := if ht0 : 0 < t.val then pos ⟨t.val - 1, by omega⟩ + 1 else 0
    let hi : ℕ := if htu : t.val + 1 < u.length then pos ⟨t.val + 1, htu⟩ else s.length
    have hlo_le : lo ≤ p.val := by
      dsimp only [lo]; split_ifs with ht0
      · have hkt : (⟨t.val - 1, by omega⟩ : Fin u.length) < t := Fin.lt_def.mpr (by dsimp; omega)
        have := Fin.lt_def.mp (e.strictMono hkt); simp only [pos, hkt, ↓reduceIte]; omega
      · exact Nat.zero_le _
    have hle_hi : p.val ≤ hi := by
      dsimp only [hi]; split_ifs with htu
      · have htk : t < (⟨t.val + 1, htu⟩ : Fin u.length) := Fin.lt_def.mpr (by dsimp; omega)
        have hnot : ¬ (⟨t.val + 1, htu⟩ : Fin u.length) < t := not_lt_of_gt htk
        have := Fin.lt_def.mp (e.strictMono htk); simp only [pos, hnot, ↓reduceIte]; omega
      · exact Nat.lt_succ_iff.mp p.isLt
    have hhi_le : hi ≤ s.length := by
      dsimp only [hi]; split_ifs with htu
      · exact Nat.le_of_lt (hpos_lt (Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega))))
      · exact le_rfl
    have hlo_eq_hi : lo = hi := by
      by_contra hne; have hlt : lo < hi := lt_of_le_of_ne (hlo_le.trans hle_hi) hne
      apply hgap; refine ⟨⟨lo, lt_of_lt_of_le hlt hhi_le⟩, fun k hkt ↦ ?_, fun k htk ↦ ?_⟩
      · have ht0 : 0 < t.val := lt_of_le_of_lt (Nat.zero_le _) hkt
        have hpos_le : pos k ≤ pos ⟨t.val - 1, by omega⟩ := by
          rcases eq_or_lt_of_le (Fin.le_def.mpr (by dsimp; omega) : k ≤ ⟨t.val - 1, by omega⟩)
            with heq | hlt_k
          · rw [heq]
          · exact Nat.le_of_lt (hpos_mono (Fin.ne_of_lt hkt)
              (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega))) hlt_k)
        dsimp only [lo]; simp only [ht0, ↓reduceDIte]; omega
      · have htu : t.val + 1 < u.length := by have := k.isLt; omega
        have hpos_le : pos ⟨t.val + 1, htu⟩ ≤ pos k := by
          rcases eq_or_lt_of_le
            (Fin.le_def.mpr (by dsimp; omega) : (⟨t.val + 1, htu⟩ : Fin u.length) ≤ k)
            with heq | hlt_k
          · rw [heq]
          · exact Nat.le_of_lt (hpos_mono (Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega)))
              (Fin.ne_of_gt htk) hlt_k)
        simp only [hi, htu, ↓reduceDIte] at hlt; exact lt_of_lt_of_le hlt hpos_le
    have hp_eq_lo : lo = p.val := le_antisymm hlo_le (hlo_eq_hi ▸ hle_hi)
    have hp_eq_hi : p.val = hi := le_antisymm hle_hi (hlo_eq_hi ▸ hlo_le)
    have hu1 : (u.length - 1) + 1 = u.length := by omega
    let t_cast : Fin ((u.length - 1) + 1) := t.cast hu1.symm
    have hsucc_ne : ∀ col : Fin (u.length - 1), (t_cast.succAbove col).cast hu1 ≠ t :=
      fun col h ↦ Fin.succAbove_ne t_cast col (Fin.ext (by simpa [t_cast] using congrArg Fin.val h))
    let κ₀ : Fin (u.length - 1) → Fin s.length :=
      fun col ↦ ⟨pos ((t_cast.succAbove col).cast hu1), hpos_lt (hsucc_ne col)⟩
    have hκ₀_mono : StrictMono κ₀ := fun c₁ c₂ hc ↦
      Fin.lt_def.mpr (hpos_mono (hsucc_ne c₁) (hsucc_ne c₂) (Fin.strictMono_succAbove t_cast hc))
    by_cases htu : t.val + 1 < u.length
    · let t1 : Fin u.length := ⟨t.val + 1, htu⟩
      have htk1 : t < t1 := Fin.lt_def.mpr (by dsimp [t1]; omega)
      have hpos_t1 : pos t1 = p.val := by simpa [hi, htu, t1] using hp_eq_hi.symm
      let j : Fin s.length := ⟨p.val, hpos_t1 ▸ hpos_lt (Fin.ne_of_gt htk1)⟩
      have he_t1 : (e t1).val = p.val + 1 := by
        have hnot : ¬ t1 < t := not_lt_of_gt htk1; have := Fin.lt_def.mp (e.strictMono htk1)
        have : (e t1).val - 1 = p.val := by simpa [pos, hnot] using hpos_t1
        omega
      have hi_ne : f t ≠ f t1 := fun heq ↦ by
        have h_eq_s : (insertAt s p a)[e t] = (insertAt s p a)[e t1] := by
          rw [← hρf' t, heq, hρf' t1]
        exact (isRSparse_iff_forall_lt.mp hsp2) (e t) (e t1) (e.strictMono htk1)
          (by omega) h_eq_s
      let c : Fin (u.length - 1) := ⟨t.val, by omega⟩
      have hsucc_ge : ∀ col : Fin (u.length - 1), ¬ col.val < c.val →
          ((t_cast.succAbove col).cast hu1) = ⟨col.val + 1, by omega⟩ := fun col hge ↦ by
        have hle_c : t_cast ≤ col.castSucc := Fin.le_def.mpr (by dsimp [t_cast, c] at hge ⊢; omega)
        ext; simp [Fin.succAbove_of_le_castSucc t_cast col hle_c]
      have hsucc_lt : ∀ col : Fin (u.length - 1), col.val < c.val →
          ((t_cast.succAbove col).cast hu1) = ⟨col.val, by omega⟩ := fun col hlt ↦ by
        have hlt_c : col.castSucc < t_cast := Fin.lt_def.mpr (by dsimp [t_cast, c] at hlt ⊢; omega)
        ext; simp [Fin.succAbove_of_castSucc_lt t_cast col hlt_c]
      refine ⟨j, mk_twoRow_insertion_placement hu2 hsN a j ρ f hf_iso c κ₀ hκ₀_mono
        (by ext; dsimp [κ₀, j]; rw [hsucc_ge c (lt_irrefl _)]; exact hpos_t1)
        t t1 (Or.inl ⟨rfl, rfl⟩) ha_eq
        (by simpa [j, hpos_t1] using hpos_get (Fin.ne_of_gt htk1)) hi_ne fun col _ ↦ ?_⟩
      dsimp only [κ₀]; split_ifs with hlt
      · simp only [hsucc_lt col hlt]; exact hpos_get (hsucc_lt col hlt ▸ hsucc_ne col)
      · simp only [hsucc_ge col hlt]; exact hpos_get (hsucc_ge col hlt ▸ hsucc_ne col)
    · have ht_last : t.val + 1 = u.length := by have := t.isLt; omega
      have ht0 : 0 < t.val := by omega
      let t0 : Fin u.length := ⟨t.val - 1, by omega⟩
      have hkt0 : t0 < t := Fin.lt_def.mpr (by dsimp [t0]; omega)
      have hp_eq_s : p.val = s.length := by simpa [hi, htu] using hp_eq_hi
      have hpos_t0 : pos t0 = s.length - 1 := by
        have : pos t0 + 1 = p.val := by simpa [lo, ht0, t0] using hp_eq_lo
        omega
      let j : Fin s.length := ⟨s.length - 1, Nat.sub_lt hs1 Nat.zero_lt_one⟩
      have hi_ne : f t ≠ f t0 := fun heq ↦ by
        have he_t0 : (e t0).val = s.length - 1 := by
            simpa only [pos, hkt0, ↓reduceIte] using hpos_t0
        have h_eq_s : (insertAt s p a)[e t0] = (insertAt s p a)[e t] := by
          rw [← hρf' t0, ← heq, hρf' t]
        exact (isRSparse_iff_forall_lt.mp hsp2) (e t0) (e t) (e.strictMono hkt0)
          (by omega) h_eq_s
      let c : Fin (u.length - 1) := ⟨t.val - 1, by omega⟩
      have hsucc_all : ∀ col : Fin (u.length - 1),
          ((t_cast.succAbove col).cast hu1) = ⟨col.val, by omega⟩ := fun col ↦ by
        have := col.isLt
        have hlt_c : col.castSucc < t_cast := Fin.lt_def.mpr (by dsimp [t_cast]; omega)
        ext; simp [Fin.succAbove_of_castSucc_lt t_cast col hlt_c]
      refine ⟨j, mk_twoRow_insertion_placement hu2 hsN a j ρ f hf_iso c κ₀ hκ₀_mono
        (by ext; dsimp [κ₀, j]; rw [hsucc_all c, hpos_t0])
        t t0 (Or.inr ⟨by dsimp [t0, c], by dsimp [c]; omega⟩) ha_eq
        (by simpa [j, hpos_t0] using hpos_get (Fin.ne_of_lt hkt0)) hi_ne fun col hcol ↦ ?_⟩
      have hc_lt : col.val < c.val := by
        have := col.isLt; have := Fin.val_ne_of_ne hcol; dsimp [c] at this ⊢; omega
      dsimp only [κ₀]; simp only [hc_lt, ↓reduceIte, hsucc_all col]
      exact hpos_get (hsucc_all col ▸ hsucc_ne col)

/-- Converse insertion bridge for `u`-patterns: if `P' ∈ uPatternPlacements u n N` contains
`(i, j)` and `P'.erase (i, j) ⊆ matrixSupport (seqToZeroOneMatrix n N s)`, then inserting `i` at
`min j.1 s.length` into `s` creates a copy of `u`. -/
theorem containsSeqCopy_insertAt_of_uPatternPlacement {β : Type*} {n N : ℕ}
    {s : List (Fin n)} {u : List β} {P' : Finset (Fin n × Fin N)} {i : Fin n} {j : Fin N}
    (hP' : P' ∈ uPatternPlacements u n N) (hij : (i, j) ∈ P')
    (hsub : P'.erase (i, j) ⊆ matrixSupport (seqToZeroOneMatrix n N s)) :
    ContainsSeqCopy
      (insertAt s ⟨min j.val s.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ i) u := by
  obtain ⟨P, ρ, κ, hP, rfl⟩ := mem_uPatternPlacements_iff.mp hP'
  obtain ⟨⟨r₀, c₀⟩, hrc₀, hpair⟩ := Finset.mem_image.mp hij
  have hρr₀ : ρ r₀ = i := congrArg Prod.fst hpair; have hκc₀ : κ c₀ = j := congrArg Prod.snd hpair
  obtain ⟨_, _, f, hf, hiso⟩ := isUPattern_iff.mp hP
  have hr₀_eq : f c₀ = r₀ :=
    (hP.existsUnique_row c₀).unique (hf c₀) (mem_matrixSupport_iff.mp hrc₀)
  let p : Fin (s.length + 1) := ⟨min j.val s.length, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let s' := insertAt s p i; have hs'_len : s'.length = s.length + 1 := length_insertAt s p i
  have hother : ∀ c : Fin u.length, c ≠ c₀ →
      ∃ h : (κ c).val < s.length, s[(κ c).val]'h = ρ (f c) := fun c hc ↦
    (seqToZeroOneMatrix_eq_one_iff n N s (ρ (f c)) (κ c)).mp (mem_matrixSupport_iff.mp (hsub
      (Finset.mem_erase.mpr ⟨fun h ↦ hc (κ.injective (hκc₀.symm ▸ congrArg Prod.snd h)),
        Finset.mem_image.mpr ⟨(f c, c), mem_matrixSupport_iff.mpr (hf c), rfl⟩⟩)))
  let e₀ : Fin u.length → Fin s'.length := fun c ↦
    if hlt : c < c₀ then
      ⟨(κ c).val, by rw [hs'_len]; exact Nat.lt_succ_of_lt (hother c (Fin.ne_of_lt hlt)).1⟩
    else if heq : c = c₀ then ⟨p.val, by rw [hs'_len]; exact p.isLt⟩
    else ⟨(κ c).val + 1, by rw [hs'_len]; exact Nat.succ_lt_succ (hother c (fun h ↦ heq h)).1⟩
  have he₀_mono : StrictMono e₀ := fun c₁ c₂ hc ↦ by
    have hκ12 : (κ c₁).val < (κ c₂).val := κ.strictMono hc; dsimp only [e₀]
    by_cases h1 : c₁ < c₀
    · simp only [h1, ↓reduceDIte]; split_ifs with h2 h2e
      · exact Fin.lt_def.mpr hκ12
      · exact Fin.lt_def.mpr (lt_min (hκc₀ ▸ κ.strictMono h1) (hother c₁ (Fin.ne_of_lt h1)).1)
      · exact Fin.lt_def.mpr (Nat.lt_succ_of_lt hκ12)
    · have h2 : ¬ c₂ < c₀ := fun h2 ↦ h1 (lt_trans hc h2); simp only [h1, h2, ↓reduceDIte]
      by_cases h1e : c₁ = c₀
      · have h2e : c₂ ≠ c₀ := Fin.ne_of_gt (h1e ▸ hc); simp only [h1e, h2e, ↓reduceDIte]
        have := hκc₀ ▸ κ.strictMono (h1e ▸ hc); have := min_le_left j.val s.length
        exact Fin.lt_def.mpr (by dsimp [p]; omega)
      · have h2e : c₂ ≠ c₀ := fun h2e ↦ h1 (lt_of_lt_of_eq hc h2e)
        simp only [h1e, h2e, ↓reduceDIte]; exact Fin.lt_def.mpr (Nat.succ_lt_succ hκ12)
  have hs'_eq : ∀ c : Fin u.length, s'[e₀ c] = ρ (f c) := fun c ↦ by
    dsimp only [e₀, s']; split_ifs with hlt heq
    · exact (insertAt_getElem_lt s p i
        (lt_min (hκc₀ ▸ κ.strictMono hlt) (hother c (Fin.ne_of_lt hlt)).1)).trans
        (hother c (Fin.ne_of_lt hlt)).2
    · subst heq; exact (insertAt_getElem_eq s p i).trans (by rw [hr₀_eq, hρr₀])
    · have hc_gt : c₀ < c := lt_of_le_of_ne (le_of_not_gt hlt) (fun h ↦ heq h.symm)
      have := (min_le_left j.val s.length).trans (hκc₀ ▸ κ.strictMono hc_gt).le
      have := (hother c (Fin.ne_of_gt hc_gt)).1
      exact (insertAt_getElem_gt s p i (by dsimp [p]; omega) (by omega)).trans
        (by simpa using (hother c (Fin.ne_of_gt hc_gt)).2)
  rw [containsSeqCopy_iff_exists_orderEmbedding]
  let e_emb := OrderEmbedding.ofStrictMono e₀ he₀_mono
  have he_val : ∀ k, (e_emb k).val = (e₀ k).val := fun _ ↦ rfl
  refine ⟨e_emb, fun a b ↦ ?_⟩
  have heq : s'[e_emb a] = s'[e_emb b] ↔ (List.ofFn f)[a.val] = (List.ofFn f)[b.val] := by
    simp only [Fin.getElem_fin, he_val, List.getElem_ofFn]
    have ha := hs'_eq a; have hb := hs'_eq b
    simp only [Fin.getElem_fin] at ha hb; rw [ha, hb, ρ.injective.eq_iff]
  refine (hiso.2 a b).trans ?_
  simpa only [Fin.getElem_fin, Fin.val_cast] using heq.symm

private lemma containsSeqCopy_insertAt_of_twoRowPlacement {β : Type*} {n N : ℕ}
    {s : List (Fin n)} {u : List β}
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ}
    {ρ : Fin (distinctLetterCount u) ↪o Fin n} {κ : Fin (u.length - 1) ↪o Fin N}
    {c : Fin (u.length - 1)} {r₁ r₂ : Fin (distinctLetterCount u)}
    {rowOf : Fin (u.length - 1) → Fin (distinctLetterCount u)}
    (hne : r₁ ≠ r₂) (hcol : ∀ r, Q r c = 1 ↔ r = r₁ ∨ r = r₂)
    (hrowOf : ∀ col, col ≠ c → Q (rowOf col) col = 1)
    (hiso : IsSeqIso u (expandTwoRowColumn c r₁ r₂ rowOf)) {i : Fin n} {j : Fin N}
    (hij : (i, j) ∈ (matrixSupport Q).image (fun q ↦ (ρ q.1, κ q.2)))
    (hsub : ((matrixSupport Q).image (fun q ↦ (ρ q.1, κ q.2))).erase (i, j) ⊆
      matrixSupport (seqToZeroOneMatrix n N s)) :
    j.val < s.length ∧ ∃ p : Fin (s.length + 1),
      (p.val = j.val ∨ p.val = j.val + 1) ∧ ContainsSeqCopy (insertAt s p i) u := by
  obtain ⟨⟨r₀, c₀⟩, hrc₀, hpair⟩ := Finset.mem_image.mp hij
  have hρr₀ : ρ r₀ = i := congrArg Prod.fst hpair; have hκc₀ : κ c₀ = j := congrArg Prod.snd hpair
  have hc₀_eq : c₀ = c := by
    by_contra hne_c
    have hmem : ∀ r, r = r₁ ∨ r = r₂ → ∃ h : (κ c).val < s.length, s[(κ c).val]'h = ρ r :=
        fun r hr ↦
      (seqToZeroOneMatrix_eq_one_iff n N s (ρ r) (κ c)).mp (mem_matrixSupport_iff.mp (hsub
        (Finset.mem_erase.mpr ⟨fun h ↦ hne_c (κ.injective (hκc₀.symm ▸ congrArg Prod.snd h)).symm,
          Finset.mem_image.mpr ⟨(r, c), mem_matrixSupport_iff.mpr ((hcol r).mpr hr), rfl⟩⟩)))
    exact hne (ρ.injective ((hmem r₁ (Or.inl rfl)).2.symm.trans (hmem r₂ (Or.inr rfl)).2))
  subst c₀
  have hr₀_cases : r₀ = r₁ ∨ r₀ = r₂ := (hcol r₀).mp (mem_matrixSupport_iff.mp hrc₀)
  have hother_col : ∀ col : Fin (u.length - 1), col ≠ c →
      ∃ h : (κ col).val < s.length, s[(κ col).val]'h = ρ (rowOf col) := fun col hcol_ne ↦
    (seqToZeroOneMatrix_eq_one_iff n N s (ρ (rowOf col)) (κ col)).mp (mem_matrixSupport_iff.mp (hsub
      (Finset.mem_erase.mpr ⟨fun h ↦ hcol_ne (κ.injective (hκc₀.symm ▸ congrArg Prod.snd h)),
        Finset.mem_image.mpr
          ⟨(rowOf col, col), mem_matrixSupport_iff.mpr (hrowOf col hcol_ne), rfl⟩⟩)))
  have hsplit_info : ∀ r_other, (r_other = r₁ ∨ r_other = r₂) → r_other ≠ r₀ →
      ∃ h : j.val < s.length, s[j.val]'h = ρ r_other := fun r_other hrmem hrne ↦ by
    have h_img : (ρ r_other, j) ∈ (matrixSupport Q).image (fun q ↦ (ρ q.1, κ q.2)) :=
      Finset.mem_image.mpr
        ⟨(r_other, c), mem_matrixSupport_iff.mpr ((hcol r_other).mpr hrmem), Prod.ext rfl hκc₀⟩
    have h_er : (ρ r_other, j) ∈ ((matrixSupport Q).image (fun q ↦ (ρ q.1, κ q.2))).erase (i, j) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hrne (ρ.injective (hρr₀.symm ▸ congrArg Prod.fst h)), h_img⟩
    exact (seqToZeroOneMatrix_eq_one_iff n N s (ρ r_other) j).mp
      (mem_matrixSupport_iff.mp (hsub h_er))
  have hlen_u : (u.length - 1) + 1 = u.length := by
    have := hiso.length_eq; rw [length_expandTwoRowColumn] at this; exact this.symm
  let c_pred : Fin u.length → Fin (u.length - 1) := fun t ↦
    if hlt : t.val < c.val then ⟨t.val, hlt.trans c.isLt⟩ else ⟨t.val - 1, by omega⟩
  have hc_pred_mono : ∀ {t₁ t₂ : Fin u.length}, t₁.val ≠ c.val → t₂.val ≠ c.val → t₁ < t₂ →
      c_pred t₁ < c_pred t₂ := fun {t₁ t₂} h1 h2 hlt ↦ by
    have ht12 := hlt; have := c.isLt; dsimp only [c_pred]
    split_ifs <;> exact Fin.lt_def.mpr (by dsimp; omega)
  have hbuild : ∀ (p : Fin (s.length + 1)), (p.val = j.val ∨ p.val = j.val + 1) →
      (hj_lt : j.val < s.length) →
      ((insertAt s p i)[j.val]'(by rw [length_insertAt]; omega) = ρ r₁ ∧
       (insertAt s p i)[j.val + 1]'(by rw [length_insertAt]; omega) = ρ r₂) →
      j.val < s.length ∧ ∃ p' : Fin (s.length + 1),
        (p'.val = j.val ∨ p'.val = j.val + 1) ∧ ContainsSeqCopy (insertAt s p' i) u :=
    fun p hp hj_lt hpair_s ↦ by
      refine ⟨hj_lt, p, hp, ?_⟩
      let s' := insertAt s p i; have hs'_len : s'.length = s.length + 1 := length_insertAt s p i
      let pos' : Fin u.length → ℕ := fun t ↦
        if t.val < c.val then (κ (c_pred t)).val else if t.val = c.val then j.val
        else if t.val = c.val + 1 then j.val + 1 else (κ (c_pred t)).val + 1
      have hpos'_lt : ∀ t : Fin u.length, pos' t < s'.length := fun t ↦ by
        rw [hs'_len]; dsimp only [pos']; split_ifs with h1 h2 h3
        · exact Nat.lt_succ_of_lt (hother_col _ (fun h ↦ by
            have := congrArg Fin.val h; simp [c_pred, h1] at this; omega)).1
        · omega
        · omega
        · exact Nat.succ_lt_succ (hother_col _ (fun h ↦ by
            have := congrArg Fin.val h; simp [c_pred, h1] at this; omega)).1
      let fpos : Fin u.length → Fin s'.length := fun t ↦ ⟨pos' t, hpos'_lt t⟩
      have hpos'_mono : StrictMono fpos := fun t₁ t₂ ht ↦ Fin.lt_def.mpr (by
        have ht12 : t₁.val < t₂.val := ht; dsimp only [fpos, pos']
        by_cases h1 : t₁.val < c.val
        · simp only [h1, ↓reduceIte]; split_ifs with h2 h2e h2e1
          · exact κ.strictMono (hc_pred_mono (by omega) (by omega) ht)
          · simpa [hκc₀] using κ.strictMono (Fin.lt_def.mpr (by simp [c_pred, h1]) : c_pred t₁ < c)
          · have := (by simpa [hκc₀] using
              κ.strictMono (Fin.lt_def.mpr (by simp [c_pred, h1]) : c_pred t₁ < c) :
              (κ (c_pred t₁)).val < j.val); omega
          · exact Nat.lt_succ_of_lt (κ.strictMono (hc_pred_mono (by omega) (by omega) ht))
        · have h2 : ¬ t₂.val < c.val := by omega
          simp only [h1, h2, ↓reduceIte]; split_ifs with h1e h1e1 h2e h2e1 <;> try omega
          · have hc2 : c < c_pred t₂ := Fin.lt_def.mpr (by simp [c_pred, h2]; omega)
            have := (by simpa [hκc₀] using κ.strictMono hc2 : j.val < (κ (c_pred t₂)).val); omega
          · have hc2 : c < c_pred t₂ := Fin.lt_def.mpr (by simp [c_pred, h2]; omega)
            have := (by simpa [hκc₀] using κ.strictMono hc2 : j.val < (κ (c_pred t₂)).val); omega
          · exact Nat.succ_lt_succ (κ.strictMono (hc_pred_mono (by omega) (by omega) ht)))
      have hs'_eq : ∀ t : Fin u.length, s'[pos' t]'(hpos'_lt t) =
          ρ ((expandTwoRowColumn c r₁ r₂ rowOf)[t.val]'(by simp; omega)) := fun t ↦ by
        dsimp only [pos', s']; split_ifs with hlt heq heq1
        · rw [getElem_expandTwoRowColumn_lt c r₁ r₂ rowOf hlt]
          have hc_lt : c_pred t < c := Fin.lt_def.mpr (by simp [c_pred, hlt])
          have hκ_lt_j : (κ (c_pred t)).val < j.val := hκc₀ ▸ κ.strictMono hc_lt
          have hκ_lt_p : (κ (c_pred t)).val < p.val := by rcases hp with h | h <;> omega
          have hpred_eq : c_pred t = ⟨t.val, hlt.trans c.isLt⟩ := by ext; simp [c_pred, hlt]
          rw [insertAt_getElem_lt s p i hκ_lt_p, ← hpred_eq]
          exact (hother_col _ (Fin.ne_of_lt hc_lt)).2
        · simp only [heq, getElem_expandTwoRowColumn_eq]; exact hpair_s.1
        · simp only [heq1, getElem_expandTwoRowColumn_succ]; exact hpair_s.2
        · rw [getElem_expandTwoRowColumn_gt c r₁ r₂ rowOf (by omega) (by omega)]
          have hc_gt : c < c_pred t := Fin.lt_def.mpr (by simp [c_pred, hlt]; omega)
          have hκ_gt_j : j.val < (κ (c_pred t)).val := hκc₀ ▸ κ.strictMono hc_gt
          have hp_le : p.val ≤ (κ (c_pred t)).val := by rcases hp with h | h <;> omega
          have hc_ne : c_pred t ≠ c := Fin.ne_of_gt hc_gt
          have hpred_eq : c_pred t = ⟨t.val - 1, by omega⟩ := by ext; simp [c_pred, hlt]
          rw [insertAt_getElem_gt s p i (by omega) (by have := (hother_col _ hc_ne).1; omega)]
          simp only [Nat.add_sub_cancel, ← hpred_eq]; exact (hother_col _ hc_ne).2
      rw [containsSeqCopy_iff_exists_orderEmbedding]
      refine ⟨OrderEmbedding.ofStrictMono fpos hpos'_mono, fun a b ↦ ?_⟩
      have heq : s'[pos' a]'(hpos'_lt a) = s'[pos' b]'(hpos'_lt b) ↔
          (expandTwoRowColumn c r₁ r₂ rowOf)[a.val]'(by simp; omega) =
            (expandTwoRowColumn c r₁ r₂ rowOf)[b.val]'(by simp; omega) := by
        rw [hs'_eq a, hs'_eq b, ρ.injective.eq_iff]
      have h_eq' : (expandTwoRowColumn c r₁ r₂ rowOf)[Fin.cast hiso.length_eq a] =
          (expandTwoRowColumn c r₁ r₂ rowOf)[Fin.cast hiso.length_eq b] ↔
          s'[pos' a]'(hpos'_lt a) = s'[pos' b]'(hpos'_lt b) := by
        simpa only [Fin.getElem_fin, Fin.val_cast] using heq.symm
      exact (hiso.2 a b).trans h_eq'
  rcases hr₀_cases with rfl | rfl
  · obtain ⟨hj_lt, hsj⟩ := hsplit_info r₂ (Or.inr rfl) hne.symm
    let p : Fin (s.length + 1) := ⟨j.val, Nat.lt_succ_of_lt hj_lt⟩
    refine hbuild p (Or.inl rfl) hj_lt ⟨(insertAt_getElem_eq s p i).trans hρr₀.symm,
      (insertAt_getElem_gt s p i (by dsimp [p]; omega) (by omega)).trans (by simpa [p] using hsj)⟩
  · obtain ⟨hj_lt, hsj⟩ := hsplit_info r₁ (Or.inl rfl) hne
    let p : Fin (s.length + 1) := ⟨j.val + 1, Nat.succ_lt_succ hj_lt⟩
    refine hbuild p (Or.inr rfl) hj_lt
      ⟨(insertAt_getElem_lt s p i (by dsimp [p]; omega)).trans hsj,
       (insertAt_getElem_eq s p i).trans hρr₀.symm⟩

/-- Converse insertion bridge for `u⁺`-patterns. -/
theorem containsSeqCopy_insertAt_of_uPlusPatternPlacement {β : Type*} {n N : ℕ}
    {s : List (Fin n)} {u : List β} {Q' : Finset (Fin n × Fin N)} {i : Fin n} {j : Fin N}
    (hQ' : Q' ∈ uPlusPatternPlacements u n N) (hij : (i, j) ∈ Q')
    (hsub : Q'.erase (i, j) ⊆ matrixSupport (seqToZeroOneMatrix n N s)) :
    j.val < s.length ∧ ∃ p : Fin (s.length + 1),
      (p.val = j.val ∨ p.val = j.val + 1) ∧ ContainsSeqCopy (insertAt s p i) u := by
  obtain ⟨Q, ρ, κ, hQ, rfl⟩ := mem_uPlusPatternPlacements_iff.mp hQ'
  obtain ⟨_, _, c, i_lo, i_hi, hlt, hcol, _, rowOf, hrowOf, hiso⟩ := isUPlusPattern_iff.mp hQ
  exact containsSeqCopy_insertAt_of_twoRowPlacement hlt.ne'
    (fun r ↦ (hcol r).trans or_comm) hrowOf hiso hij hsub

/-- Converse insertion bridge for `u⁻`-patterns. -/
theorem containsSeqCopy_insertAt_of_uMinusPatternPlacement {β : Type*} {n N : ℕ}
    {s : List (Fin n)} {u : List β} {Q' : Finset (Fin n × Fin N)} {i : Fin n} {j : Fin N}
    (hQ' : Q' ∈ uMinusPatternPlacements u n N) (hij : (i, j) ∈ Q')
    (hsub : Q'.erase (i, j) ⊆ matrixSupport (seqToZeroOneMatrix n N s)) :
    j.val < s.length ∧ ∃ p : Fin (s.length + 1),
      (p.val = j.val ∨ p.val = j.val + 1) ∧ ContainsSeqCopy (insertAt s p i) u := by
  obtain ⟨Q, ρ, κ, hQ, rfl⟩ := mem_uMinusPatternPlacements_iff.mp hQ'
  obtain ⟨_, _, c, i_lo, i_hi, hlt, hcol, _, rowOf, hrowOf, hiso⟩ := isUMinusPattern_iff.mp hQ
  exact containsSeqCopy_insertAt_of_twoRowPlacement hlt.ne hcol hrowOf hiso hij hsub

/-- Unified converse insertion bridge: if `P' ∈ uAllPatternPlacements u n N` contains `(i, j)`
and `P'.erase (i, j) ⊆ matrixSupport (seqToZeroOneMatrix n N s)`, then inserting `i` at some
valid index `p` near `j` produces a copy of `u`. -/
theorem containsSeqCopy_insertAt_of_uAllPatternPlacement {β : Type*} {n N : ℕ}
    {s : List (Fin n)} {u : List β} {P' : Finset (Fin n × Fin N)} {i : Fin n} {j : Fin N}
    (hP' : P' ∈ uAllPatternPlacements u n N) (hij : (i, j) ∈ P')
    (hsub : P'.erase (i, j) ⊆ matrixSupport (seqToZeroOneMatrix n N s)) :
    ∃ p : Fin (s.length + 1), ContainsSeqCopy (insertAt s p i) u := by
  rcases mem_uAllPatternPlacements_iff.mp hP' with h1 | h2 | h3
  · exact ⟨_, containsSeqCopy_insertAt_of_uPatternPlacement h1 hij hsub⟩
  · obtain ⟨_, p, _, hc⟩ := containsSeqCopy_insertAt_of_uPlusPatternPlacement h2 hij hsub
    exact ⟨p, hc⟩
  · obtain ⟨_, p, _, hc⟩ := containsSeqCopy_insertAt_of_uMinusPatternPlacement h3 hij hsub
    exact ⟨p, hc⟩

end InsertionBridges

end Combinatorics.SequenceSaturation
