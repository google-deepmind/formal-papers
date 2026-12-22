module

public import PaperLib.Combinatorics.Enumerative.EulerMahonian.Denert
public import PaperLib.Combinatorics.Words.Standardization

import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Han's $a$-Denert Statistic, Subword Bridges, and Polynomial Equidistribution

This module develops subword-inversion bridges between `Finset.inversions` and `List.wordInvCount`,
excedance-letter sets and subwords for the two-parameter $(g, h)$-level Denert statistic
`Equiv.Perm.gGapLevelDenert`, Han's general $a$-Denert statistic `Equiv.Perm.aDenert` on
`Equiv.Perm (Fin n)` ($0$-indexed) together with its exact specialization to `gGapLevelDenert`, and
generating-polynomial characterizations of permutation statistic equidistribution,
$r$-Euler--Mahonian pairs, and Mahonian statistics under standard Lean axioms.

## Main declarations

* `Finset.card_inversions_eq_wordInvCount`, `Equiv.Perm.card_inversionsSet_eq_wordInvCount`:
  exact equality between `Finset.inversions` on subsets of `Fin n` and `List.wordInvCount` of
  ordered subwords, specializing to `List.ofFn σ`.
* `Equiv.Perm.gGapLevelExcl`, `Equiv.Perm.gGapLevelExcWord`, `Equiv.Perm.gGapLevelNexcWord`,
  `Equiv.Perm.gGapLevelExcedanceCount_eq_card_filter_excedanceLetterPos`,
  `Equiv.Perm.gGapLevelDenert_eq_sum_add_wordInvCount`,
  `Equiv.Perm.gGapLevelDenert_add_eq_card_inversionsSet_of_lt`: $(g, h)$-level excedance letter
  sets, excedance/non-excedance subwords, and word-inversion formulation of `gGapLevelDenert`.
* `Equiv.Perm.IsADenertExcpAt`, `Equiv.Perm.aDenertExcp`, `Equiv.Perm.aDenertExcWord`,
  `Equiv.Perm.aDenertNexcWord`, `Equiv.Perm.aDenertB`, `Equiv.Perm.aDenert`,
  `Equiv.Perm.aDenert_eq_gGapLevelDenert`: Han's general $a$-Denert statistic and its exact
  reduction at $a_i = \max(i + g, \ell - 1)$ for $g \ge 1$ to `gGapLevelDenert g l`.
* `Equiv.Perm.IsStatEquidistributedOn.sum_pow_pair_eq`,
  `Equiv.Perm.isStatEquidistributedOn_pair_iff_sum_pow`,
  `Equiv.Perm.isStatEquidistributedOn_nat_iff_sum_pow`,
  `Equiv.Perm.isREulerMahonian_iff_sum_pow`, `Equiv.Perm.isMahonian_iff_sum_pow`: univariate and
  bivariate generating-polynomial characterizations of equidistribution.
* `Equiv.Perm.aDenert_witness_fin4`: concrete non-vacuity witness on `Fin 4`.

## References

* Kaimei Huang, Sherry H. F. Yan, *Further results on $r$-Euler-Mahonian statistics*,
  arXiv:2501.12083 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### Subword inversion bridge -/

namespace Finset

private lemma pairwise_lt_filter_finRange {n : ℕ} (p : Fin n → Bool) :
    ((List.finRange n).filter p).Pairwise (· < ·) :=
  (List.sortedLT_finRange n).pairwise.filter p

private lemma nodup_filter_finRange {n : ℕ} (p : Fin n → Bool) :
    ((List.finRange n).filter p).Nodup :=
  (List.nodup_finRange n).filter p

/-- The cardinality of `S.inversions f` on `S : Finset (Fin n)` equals the `List.wordInvCount` of
the subword `((List.finRange n).filter (fun i ↦ decide (i ∈ S))).map f`. -/
theorem card_inversions_eq_wordInvCount {n : ℕ} {β : Type*} [LinearOrder β]
    (S : Finset (Fin n)) (f : Fin n → β) :
    (S.inversions f).card =
      (((List.finRange n).filter (fun i ↦ decide (i ∈ S))).map f).wordInvCount := by
  let L : List (Fin n) := (List.finRange n).filter (fun i ↦ decide (i ∈ S))
  have hLpair : L.Pairwise (· < ·) := pairwise_lt_filter_finRange _
  have hLnodup : L.Nodup := nodup_filter_finRange _
  have hLmem (i : Fin n) : i ∈ L ↔ i ∈ S := by
    simp [L, List.mem_filter, List.mem_finRange]
  have hLlt (a b : Fin L.length) : L.get a < L.get b ↔ a < b := by
    constructor
    · intro h
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact hab
      · exact absurd h (lt_irrefl _)
      · exact absurd (hLpair.rel_get_of_lt hba) (lt_asymm h)
    · exact hLpair.rel_get_of_lt
  symm
  rw [List.wordInvCount_def]
  refine Finset.card_bij
    (fun p _ ↦
      (L.get (p.1.cast (List.length_map f)), L.get (p.2.cast (List.length_map f))))
    ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [List.mem_wordInversions] at hp
    have hab : a.cast (List.length_map f) < b.cast (List.length_map f) := hp.1
    rw [mem_inversions]
    refine ⟨(hLmem _).mp (L.get_mem _), (hLmem _).mp (L.get_mem _), (hLlt _ _).mpr hab, ?_⟩
    simpa [List.get_eq_getElem] using hp.2
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    have ha := congrArg (Fin.val : Fin L.length → ℕ) ((List.Nodup.get_inj_iff hLnodup).mp heq.1)
    have hb := congrArg (Fin.val : Fin L.length → ℕ) ((List.Nodup.get_inj_iff hLnodup).mp heq.2)
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)
  · rintro ⟨i, j⟩ hij
    rw [mem_inversions] at hij
    obtain ⟨hi, hj, hlt, hf⟩ := hij
    obtain ⟨a, rfl⟩ := List.mem_iff_get.mp ((hLmem i).mpr hi)
    obtain ⟨b, rfl⟩ := List.mem_iff_get.mp ((hLmem j).mpr hj)
    refine ⟨(a.cast (List.length_map f).symm, b.cast (List.length_map f).symm), ?_, rfl⟩
    rw [List.mem_wordInversions]
    refine ⟨(hLlt a b).mp hlt, ?_⟩
    simpa [List.get_eq_getElem] using hf

end Finset

namespace Equiv.Perm

section WordInversionBridge

/-- The inversion count `σ.inversionsSet.card` of `σ : Perm (Fin n)` equals
`(List.ofFn σ).wordInvCount`. -/
theorem card_inversionsSet_eq_wordInvCount {n : ℕ} (σ : Perm (Fin n)) :
    σ.inversionsSet.card = (List.ofFn σ).wordInvCount := by
  rw [inversionsSet_def, Finset.card_inversions_eq_wordInvCount, List.ofFn_eq_map]
  congr 1
  simp

end WordInversionBridge

/-! ### $(g, h)$-level excedance letter sets, subwords, and `gGapLevelDenert` bridge -/

section GGapLevelWords

variable {n : ℕ}

/-- The $(g, h)$-level excedance letter set
$\sigma(g\mathrm{Exclp}_h(\sigma)) \subseteq \mathrm{Fin}\ n$: the image of the
$(g, h)$-level excedance-letter positions under $\sigma$. -/
def gGapLevelExcl (σ : Perm (Fin n)) (g h : ℕ) : Finset (Fin n) :=
  (σ.gGapLevelExcedanceLetterPos g h).image σ

/-- Definitional expansion of `gGapLevelExcl`. -/
lemma gGapLevelExcl_def (σ : Perm (Fin n)) (g h : ℕ) :
    σ.gGapLevelExcl g h = (σ.gGapLevelExcedanceLetterPos g h).image σ := by
  unfold gGapLevelExcl; rfl

/-- Membership characterization of `gGapLevelExcl`. -/
@[simp, grind =]
theorem mem_gGapLevelExcl_iff (σ : Perm (Fin n)) (g h : ℕ) (v : Fin n) :
    v ∈ σ.gGapLevelExcl g h ↔ ∃ i ∈ σ.gGapLevelExcedanceLetterPos g h, σ i = v := by
  simp [gGapLevelExcl_def]

/-- Inverse-letter characterization of `gGapLevelExcl`: `v ∈ σ.gGapLevelExcl g h` iff
`(σ.symm v : ℕ) + g ≤ (v : ℕ) ∧ h ≤ (v : ℕ) + 1`. -/
theorem mem_gGapLevelExcl_iff_symm (σ : Perm (Fin n)) (g h : ℕ) (v : Fin n) :
    v ∈ σ.gGapLevelExcl g h ↔ (σ.symm v : ℕ) + g ≤ (v : ℕ) ∧ h ≤ (v : ℕ) + 1 := by
  rw [mem_gGapLevelExcl_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [σ.symm_apply_apply]
    exact (mem_gGapLevelExcedanceLetterPos_iff σ g h i).mp hi
  · intro hv
    refine ⟨σ.symm v, ?_, σ.apply_symm_apply v⟩
    rw [mem_gGapLevelExcedanceLetterPos_iff, σ.apply_symm_apply]
    exact hv

/-- `gGapLevelExcl` has the same cardinality as `gGapLevelExcedanceLetterPos`. -/
theorem card_gGapLevelExcl (σ : Perm (Fin n)) (g h : ℕ) :
    (σ.gGapLevelExcl g h).card = (σ.gGapLevelExcedanceLetterPos g h).card :=
  Finset.card_image_of_injective _ σ.injective

/-- Shifting the level from `h` to `g + h` shrinks `gGapLevelExcedanceLetterPos`. -/
theorem gGapLevelExcedanceLetterPos_add_subset (σ : Perm (Fin n)) (g h : ℕ) :
    σ.gGapLevelExcedanceLetterPos g (g + h) ⊆ σ.gGapLevelExcedanceLetterPos g h := by
  intro i hi
  rw [mem_gGapLevelExcedanceLetterPos_iff] at hi ⊢
  exact ⟨hi.1, le_trans (Nat.le_add_left h g) hi.2⟩

/-- Shifting the level from `h` to `g + h` shrinks `gGapLevelExcl`. -/
theorem gGapLevelExcl_add_subset (σ : Perm (Fin n)) (g h : ℕ) :
    σ.gGapLevelExcl g (g + h) ⊆ σ.gGapLevelExcl g h :=
  Finset.image_subset_image (σ.gGapLevelExcedanceLetterPos_add_subset g h)

/-- When `n < h`, `σ.gGapLevelExcl g h` is empty. -/
@[simp, grind =]
theorem gGapLevelExcl_eq_empty_of_lt (σ : Perm (Fin n)) (g : ℕ) {h : ℕ} (hnh : n < h) :
    σ.gGapLevelExcl g h = ∅ := by
  rw [gGapLevelExcl_def, gGapLevelExcedanceLetterPos_eq_empty_of_lt σ g hnh, Finset.image_empty]

/-- When `n ≤ g`, `σ.gGapLevelExcl g h` is empty. -/
@[simp, grind =]
theorem gGapLevelExcl_eq_empty_of_le (σ : Perm (Fin n)) {g : ℕ} (hng : n ≤ g) (h : ℕ) :
    σ.gGapLevelExcl g h = ∅ := by
  rw [gGapLevelExcl_def, gGapLevelExcedanceLetterPos_eq_empty_of_le σ hng h, Finset.image_empty]

/-- Every permutation on `Fin 0` has empty `gGapLevelExcl`. -/
@[grind =]
theorem gGapLevelExcl_zero (σ : Perm (Fin 0)) (g h : ℕ) : σ.gGapLevelExcl g h = ∅ :=
  Finset.eq_empty_of_isEmpty _

variable (n) in
/-- For `1 ≤ g`, the identity permutation on `Fin n` has empty `gGapLevelExcl`. -/
@[simp, grind =]
theorem gGapLevelExcl_perm_one {g : ℕ} (hg : 1 ≤ g) (h : ℕ) :
    (1 : Perm (Fin n)).gGapLevelExcl g h = ∅ := by
  rw [gGapLevelExcl_def, gGapLevelExcedanceLetterPos_perm_one n hg h, Finset.image_empty]

/-- The $(g, h)$-level excedance subword $g\mathrm{EXCL}_h(\sigma)$ of $\sigma$, obtained by
restricting `List.ofFn σ` to positions in `σ.gGapLevelExcedanceLetterPos g h`. -/
def gGapLevelExcWord (σ : Perm (Fin n)) (g h : ℕ) : List (Fin n) :=
  ((List.finRange n).filter (fun i ↦ decide (i ∈ σ.gGapLevelExcedanceLetterPos g h))).map σ

/-- Definitional expansion of `gGapLevelExcWord`. -/
lemma gGapLevelExcWord_def (σ : Perm (Fin n)) (g h : ℕ) :
    σ.gGapLevelExcWord g h =
      ((List.finRange n).filter
        (fun i ↦ decide (i ∈ σ.gGapLevelExcedanceLetterPos g h))).map σ := by
  unfold gGapLevelExcWord; rfl

/-- The $(g, h)$-level non-excedance subword $g\mathrm{NEXCL}_h(\sigma)$ of $\sigma$, obtained by
restricting `List.ofFn σ` to positions outside `σ.gGapLevelExcedanceLetterPos g h`. -/
def gGapLevelNexcWord (σ : Perm (Fin n)) (g h : ℕ) : List (Fin n) :=
  ((List.finRange n).filter (fun i ↦ decide (i ∉ σ.gGapLevelExcedanceLetterPos g h))).map σ

/-- Definitional expansion of `gGapLevelNexcWord`. -/
lemma gGapLevelNexcWord_def (σ : Perm (Fin n)) (g h : ℕ) :
    σ.gGapLevelNexcWord g h =
      ((List.finRange n).filter
        (fun i ↦ decide (i ∉ σ.gGapLevelExcedanceLetterPos g h))).map σ := by
  unfold gGapLevelNexcWord; rfl

/-- `σ.gGapLevelExcWord g h` has no duplicate letters. -/
theorem nodup_gGapLevelExcWord (σ : Perm (Fin n)) (g h : ℕ) :
    (σ.gGapLevelExcWord g h).Nodup := by
  rw [gGapLevelExcWord_def]
  exact ((List.nodup_finRange n).filter _).map σ.injective

/-- `σ.gGapLevelNexcWord g h` has no duplicate letters. -/
theorem nodup_gGapLevelNexcWord (σ : Perm (Fin n)) (g h : ℕ) :
    (σ.gGapLevelNexcWord g h).Nodup := by
  rw [gGapLevelNexcWord_def]
  exact ((List.nodup_finRange n).filter _).map σ.injective

/-- The `toFinset` of `σ.gGapLevelExcWord g h` is `σ.gGapLevelExcl g h`. -/
@[simp, grind =]
theorem toFinset_gGapLevelExcWord (σ : Perm (Fin n)) (g h : ℕ) :
    (σ.gGapLevelExcWord g h).toFinset = σ.gGapLevelExcl g h := by
  ext v
  simp [gGapLevelExcWord_def, gGapLevelExcl_def, List.mem_filter, List.mem_finRange]

/-- The `toFinset` of `σ.gGapLevelNexcWord g h` is `(σ.gGapLevelExcl g h)ᶜ`. -/
@[simp, grind =]
theorem toFinset_gGapLevelNexcWord (σ : Perm (Fin n)) (g h : ℕ) :
    (σ.gGapLevelNexcWord g h).toFinset = (σ.gGapLevelExcl g h)ᶜ := by
  ext v
  simp only [gGapLevelNexcWord_def, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_finRange, decide_eq_true_eq, true_and, Finset.mem_compl, gGapLevelExcl_def,
    Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩ ⟨j, hj, hij⟩
    exact hi ((σ.injective hij) ▸ hj)
  · intro hv
    exact ⟨σ.symm v, fun hsymm ↦ hv ⟨σ.symm v, hsymm, σ.apply_symm_apply v⟩,
      σ.apply_symm_apply v⟩

/-- The length of `σ.gGapLevelExcWord g h` equals `(σ.gGapLevelExcedanceLetterPos g h).card`. -/
theorem length_gGapLevelExcWord (σ : Perm (Fin n)) (g h : ℕ) :
    (σ.gGapLevelExcWord g h).length = (σ.gGapLevelExcedanceLetterPos g h).card := by
  rw [← List.toFinset_card_of_nodup (σ.nodup_gGapLevelExcWord g h),
    toFinset_gGapLevelExcWord, card_gGapLevelExcl]

/-- The length of `σ.gGapLevelNexcWord g h` equals `(σ.gGapLevelExcedanceLetterPos g h)ᶜ.card`. -/
theorem length_gGapLevelNexcWord (σ : Perm (Fin n)) (g h : ℕ) :
    (σ.gGapLevelNexcWord g h).length = (σ.gGapLevelExcedanceLetterPos g h)ᶜ.card := by
  rw [← List.toFinset_card_of_nodup (σ.nodup_gGapLevelNexcWord g h),
    toFinset_gGapLevelNexcWord, Finset.card_compl, Finset.card_compl, card_gGapLevelExcl]

/-- The lengths of `gGapLevelExcWord` and `gGapLevelNexcWord` sum to `n`. -/
theorem length_gGapLevelExcWord_add_length_gGapLevelNexcWord (σ : Perm (Fin n)) (g h : ℕ) :
    (σ.gGapLevelExcWord g h).length + (σ.gGapLevelNexcWord g h).length = n := by
  rw [length_gGapLevelExcWord, length_gGapLevelNexcWord,
    Finset.card_add_card_compl, Fintype.card_fin]

/-- If `σ.gGapLevelExcedanceLetterPos g h = ∅`, then `σ.gGapLevelExcWord g h = []`. -/
theorem gGapLevelExcWord_eq_nil_of_excedanceLetterPos_empty (σ : Perm (Fin n)) {g h : ℕ}
    (hs : σ.gGapLevelExcedanceLetterPos g h = ∅) : σ.gGapLevelExcWord g h = [] := by
  simp [gGapLevelExcWord_def, hs]

/-- If `σ.gGapLevelExcedanceLetterPos g h = ∅`, then `σ.gGapLevelNexcWord g h = List.ofFn σ`. -/
theorem gGapLevelNexcWord_eq_ofFn_of_excedanceLetterPos_empty (σ : Perm (Fin n)) {g h : ℕ}
    (hs : σ.gGapLevelExcedanceLetterPos g h = ∅) : σ.gGapLevelNexcWord g h = List.ofFn σ := by
  rw [gGapLevelNexcWord_def, hs, List.ofFn_eq_map]
  congr 1
  simp

/-- Because `(i : ℕ) + g ≤ (σ i : ℕ)` and `l ≤ (i : ℕ) + 1` together force `l ≤ (σ i : ℕ) + 1`,
the $(g, l)$-level excedance count equals the number of positions in
`σ.gGapLevelExcedanceLetterPos g l` satisfying `l ≤ (i : ℕ) + 1`. -/
theorem gGapLevelExcedanceCount_eq_card_filter_excedanceLetterPos
    (σ : Perm (Fin n)) (g l : ℕ) :
    σ.gGapLevelExcedanceCount g l =
      ((σ.gGapLevelExcedanceLetterPos g l).filter fun i : Fin n ↦ l ≤ (i : ℕ) + 1).card := by
  rw [gGapLevelExcedanceCount_def]
  congr 1
  ext i
  simp only [mem_gGapLevelExcedanceSet_iff, Finset.mem_filter,
    mem_gGapLevelExcedanceLetterPos_iff]
  constructor
  · rintro ⟨hig, hl⟩
    exact ⟨⟨hig, le_trans hl (Nat.succ_le_succ (le_trans le_self_add hig))⟩, hl⟩
  · rintro ⟨⟨hig, _⟩, hl⟩
    exact ⟨hig, hl⟩

/-- Subword-inversion formulation of `gGapLevelDenert`:
`σ.gGapLevelDenert g h` equals the sum of `(i : ℕ) + g` over `gGapLevelExcedanceLetterPos g h`
plus `(σ.gGapLevelExcWord g h).wordInvCount + (σ.gGapLevelNexcWord g h).wordInvCount`. -/
theorem gGapLevelDenert_eq_sum_add_wordInvCount (σ : Perm (Fin n)) (g h : ℕ) :
    σ.gGapLevelDenert g h =
      (∑ i ∈ σ.gGapLevelExcedanceLetterPos g h, ((i : ℕ) + g)) +
        (σ.gGapLevelExcWord g h).wordInvCount +
        (σ.gGapLevelNexcWord g h).wordInvCount := by
  rw [gGapLevelDenert_def, Finset.card_inversions_eq_wordInvCount,
    Finset.card_inversions_eq_wordInvCount, gGapLevelExcWord_def, gGapLevelNexcWord_def]
  congr 1
  congr 2
  refine List.filter_congr fun i _ ↦ ?_
  simp

/-- When `n < g + l`, `σ.gGapLevelDenert g (g + l)` reduces to `σ.inversionsSet.card`. -/
theorem gGapLevelDenert_add_eq_card_inversionsSet_of_lt (σ : Perm (Fin n)) {g l : ℕ}
    (hlt : n < g + l) : σ.gGapLevelDenert g (g + l) = σ.inversionsSet.card :=
  gGapLevelDenert_eq_card_inversionsSet_of_lt σ g hlt

end GGapLevelWords

/-! ### Han's general $a$-Denert statistic -/

section ADenert

variable {n : ℕ}

/-- A permutation $\sigma \in \mathfrak{S}_n$ has an $a$-Denert excedance-letter at position
$i \in \mathrm{Fin}\ n$ with respect to threshold vector $a : \mathrm{Fin}\ n \to \mathbb{N}$
if $a(i) < \sigma(i) + 1$ (equivalently $a(i) \le \sigma(i)$). -/
@[expose]
def IsADenertExcpAt (σ : Perm (Fin n)) (a : Fin n → ℕ) (i : Fin n) : Prop :=
  a i < (σ i : ℕ) + 1

/-- Definitional characterization of `IsADenertExcpAt`. -/
@[simp, grind =]
theorem isADenertExcpAt_iff (σ : Perm (Fin n)) (a : Fin n → ℕ) (i : Fin n) :
    σ.IsADenertExcpAt a i ↔ a i < (σ i : ℕ) + 1 := Iff.rfl

/-- Decidability of `IsADenertExcpAt` on `Fin n`. -/
@[instance_reducible]
instance instDecidablePredIsADenertExcpAt (σ : Perm (Fin n)) (a : Fin n → ℕ) :
    DecidablePred (σ.IsADenertExcpAt a) :=
  fun i ↦ inferInstanceAs (Decidable (a i < (σ i : ℕ) + 1))

/-- The $a$-Denert excedance-letter position finset
$\{i \in \mathrm{Fin}\ n \mid a(i) < \sigma(i) + 1\}$. -/
def aDenertExcp (σ : Perm (Fin n)) (a : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter (σ.IsADenertExcpAt a)

/-- Filter characterization of `aDenertExcp`. -/
lemma aDenertExcp_def (σ : Perm (Fin n)) (a : Fin n → ℕ) :
    σ.aDenertExcp a = Finset.univ.filter (σ.IsADenertExcpAt a) := by
  unfold aDenertExcp; rfl

/-- Membership characterization of `aDenertExcp`. -/
@[simp, grind =]
theorem mem_aDenertExcp_iff (σ : Perm (Fin n)) (a : Fin n → ℕ) (i : Fin n) :
    i ∈ σ.aDenertExcp a ↔ a i < (σ i : ℕ) + 1 := by
  simp [aDenertExcp_def]

/-- The $a$-Denert excedance subword of $\sigma$: the letters $\sigma(i)$ in increasing order of
positions $i \in \sigma.\mathrm{aDenertExcp}\ a$. -/
def aDenertExcWord (σ : Perm (Fin n)) (a : Fin n → ℕ) : List (Fin n) :=
  ((List.finRange n).filter (fun i ↦ decide (i ∈ σ.aDenertExcp a))).map σ

/-- Definitional expansion of `aDenertExcWord`. -/
lemma aDenertExcWord_def (σ : Perm (Fin n)) (a : Fin n → ℕ) :
    σ.aDenertExcWord a =
      ((List.finRange n).filter (fun i ↦ decide (i ∈ σ.aDenertExcp a))).map σ := by
  unfold aDenertExcWord; rfl

/-- The $a$-Denert non-excedance subword of $\sigma$: the letters $\sigma(i)$ in increasing order
of positions $i \notin \sigma.\mathrm{aDenertExcp}\ a$. -/
def aDenertNexcWord (σ : Perm (Fin n)) (a : Fin n → ℕ) : List (Fin n) :=
  ((List.finRange n).filter (fun i ↦ decide (i ∉ σ.aDenertExcp a))).map σ

/-- Definitional expansion of `aDenertNexcWord`. -/
lemma aDenertNexcWord_def (σ : Perm (Fin n)) (a : Fin n → ℕ) :
    σ.aDenertNexcWord a =
      ((List.finRange n).filter (fun i ↦ decide (i ∉ σ.aDenertExcp a))).map σ := by
  unfold aDenertNexcWord; rfl

/-- Han's auxiliary $b$-weight at position $i \in \mathrm{Fin}\ n$: the number of positions
$j \in \mathrm{Fin}\ n$ with $j < \sigma(i)$ and $\sigma(i) + 1 \le a(j)$. -/
def aDenertB (σ : Perm (Fin n)) (a : Fin n → ℕ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ j < σ i ∧ (σ i : ℕ) + 1 ≤ a j).card

/-- Definitional expansion of `aDenertB`. -/
lemma aDenertB_def (σ : Perm (Fin n)) (a : Fin n → ℕ) (i : Fin n) :
    σ.aDenertB a i =
      (Finset.univ.filter fun j : Fin n ↦ j < σ i ∧ (σ i : ℕ) + 1 ≤ a j).card := by
  unfold aDenertB; rfl

/-- Han's general $a$-Denert statistic on `Perm (Fin n)`:
$\sum_{i \in \mathrm{Excp}_a(\sigma)} (i + 1 + b_a(\sigma, i)) +
\mathrm{inv}(\mathrm{ExcWord}_a(\sigma)) + \mathrm{inv}(\mathrm{NexcWord}_a(\sigma))$. -/
def aDenert (σ : Perm (Fin n)) (a : Fin n → ℕ) : ℕ :=
  (∑ i ∈ σ.aDenertExcp a, ((i : ℕ) + 1 + σ.aDenertB a i)) +
    (σ.aDenertExcWord a).wordInvCount +
    (σ.aDenertNexcWord a).wordInvCount

/-- Definitional expansion of `aDenert`. -/
lemma aDenert_def (σ : Perm (Fin n)) (a : Fin n → ℕ) :
    σ.aDenert a =
      (∑ i ∈ σ.aDenertExcp a, ((i : ℕ) + 1 + σ.aDenertB a i)) +
        (σ.aDenertExcWord a).wordInvCount +
        (σ.aDenertNexcWord a).wordInvCount := by
  unfold aDenert; rfl

/-- Under `a i = max ((i : ℕ) + g) (l - 1)`, `aDenertExcp` equals
`gGapLevelExcedanceLetterPos g l`. -/
theorem aDenertExcp_eq_gGapLevelExcedanceLetterPos (σ : Perm (Fin n)) (g l : ℕ) :
    σ.aDenertExcp (fun i ↦ max ((i : ℕ) + g) (l - 1)) = σ.gGapLevelExcedanceLetterPos g l := by
  ext i
  simp only [mem_aDenertExcp_iff, mem_gGapLevelExcedanceLetterPos_iff, max_lt_iff]
  omega

/-- Under `a i = max ((i : ℕ) + g) (l - 1)`, `aDenertExcWord` equals `gGapLevelExcWord g l`. -/
theorem aDenertExcWord_eq_gGapLevelExcWord (σ : Perm (Fin n)) (g l : ℕ) :
    σ.aDenertExcWord (fun i ↦ max ((i : ℕ) + g) (l - 1)) = σ.gGapLevelExcWord g l := by
  rw [aDenertExcWord_def, gGapLevelExcWord_def]
  congr 1
  refine List.filter_congr fun i _ ↦ ?_
  rw [aDenertExcp_eq_gGapLevelExcedanceLetterPos]

/-- Under `a i = max ((i : ℕ) + g) (l - 1)`, `aDenertNexcWord` equals `gGapLevelNexcWord g l`. -/
theorem aDenertNexcWord_eq_gGapLevelNexcWord (σ : Perm (Fin n)) (g l : ℕ) :
    σ.aDenertNexcWord (fun i ↦ max ((i : ℕ) + g) (l - 1)) = σ.gGapLevelNexcWord g l := by
  rw [aDenertNexcWord_def, gGapLevelNexcWord_def]
  congr 1
  refine List.filter_congr fun i _ ↦ ?_
  rw [aDenertExcp_eq_gGapLevelExcedanceLetterPos]

/-- For `1 ≤ g` and `i ∈ σ.gGapLevelExcedanceLetterPos g l`, Han's auxiliary count `aDenertB` at
`a j = max ((j : ℕ) + g) (l - 1)` equals `g - 1`. -/
theorem aDenertB_eq_sub_one (σ : Perm (Fin n)) {g l : ℕ} (hg : 1 ≤ g) {i : Fin n}
    (hi : i ∈ σ.gGapLevelExcedanceLetterPos g l) :
    σ.aDenertB (fun j ↦ max ((j : ℕ) + g) (l - 1)) i = g - 1 := by
  rw [mem_gGapLevelExcedanceLetterPos_iff] at hi
  obtain ⟨hig, hil⟩ := hi
  have hlt : (σ i : ℕ) < n := (σ i).isLt
  rw [aDenertB_def]
  symm
  rw [← Finset.card_range (g - 1)]
  refine Finset.card_bij
    (fun k hk ↦ ⟨(σ i : ℕ) + 1 - g + k, by
      rw [Finset.mem_range] at hk
      omega⟩)
    ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, Fin.lt_def, true_and]
    omega
  · intro k₁ _ k₂ _ heq
    simp only [Fin.mk.injEq] at heq
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, Fin.lt_def, true_and] at hj
    refine ⟨(j : ℕ) - ((σ i : ℕ) + 1 - g), Finset.mem_range.mpr (by omega), ?_⟩
    ext
    dsimp only
    omega

/-- Specialization theorem: for `1 ≤ g`, Han's `aDenert` at `a i = max ((i : ℕ) + g) (l - 1)`
equals `σ.gGapLevelDenert g l`. -/
theorem aDenert_eq_gGapLevelDenert (σ : Perm (Fin n)) {g l : ℕ} (hg : 1 ≤ g) :
    σ.aDenert (fun i ↦ max ((i : ℕ) + g) (l - 1)) = σ.gGapLevelDenert g l := by
  rw [aDenert_def, aDenertExcp_eq_gGapLevelExcedanceLetterPos,
    aDenertExcWord_eq_gGapLevelExcWord, aDenertNexcWord_eq_gGapLevelNexcWord,
    gGapLevelDenert_eq_sum_add_wordInvCount]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [aDenertB_eq_sub_one σ hg hi]
  omega

end ADenert

/-! ### Generating-polynomial equidistribution bridges -/

section GeneratingPolynomials

universe u

/-- Fixed-degree equidistribution of pairs implies equality of bivariate generating sums over any
commutative semiring `R`. -/
theorem IsStatEquidistributedOn.sum_pow_pair_eq {n : ℕ} {st₁ st₂ : Perm (Fin n) → ℕ × ℕ}
    (h : IsStatEquidistributedOn n st₁ st₂) {R : Type*} [CommSemiring R] (t q : R) :
    (∑ σ : Perm (Fin n), t ^ (st₁ σ).1 * q ^ (st₁ σ).2) =
      ∑ σ : Perm (Fin n), t ^ (st₂ σ).1 * q ^ (st₂ σ).2 :=
  (isStatEquidistributedOn_iff_sum_eq n st₁ st₂).mp h (fun p : ℕ × ℕ ↦ t ^ p.1 * q ^ p.2)

/-- Two pairs of `ℕ`-valued statistics on `Perm (Fin n)` are equidistributed iff their bivariate
generating sums agree over every commutative semiring `R`. -/
theorem isStatEquidistributedOn_pair_iff_sum_pow (n : ℕ) (st₁ st₂ : Perm (Fin n) → ℕ × ℕ) :
    IsStatEquidistributedOn n st₁ st₂ ↔
      ∀ {R : Type u} [CommSemiring R] (t q : R),
        (∑ σ : Perm (Fin n), t ^ (st₁ σ).1 * q ^ (st₁ σ).2) =
          ∑ σ : Perm (Fin n), t ^ (st₂ σ).1 * q ^ (st₂ σ).2 := by
  constructor
  · intro h R _ t q
    exact h.sum_pow_pair_eq t q
  · intro h
    rw [isStatEquidistributedOn_iff_card_filter]
    intro a
    have hpoly :
        (∑ σ : Perm (Fin n),
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{u} ℕ)) ^ (st₁ σ).1 *
            (MvPolynomial.X 1) ^ (st₁ σ).2) =
          ∑ σ : Perm (Fin n),
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{u} ℕ)) ^ (st₂ σ).1 *
              (MvPolynomial.X 1) ^ (st₂ σ).2 :=
      h (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2))
    let m : Fin 2 →₀ ℕ := Finsupp.single 0 a.1 + Finsupp.single 1 a.2
    have hcoeff := congrArg (MvPolynomial.coeffAddMonoidHom m) hpoly
    have hterm (p : ℕ × ℕ) :
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{u} ℕ)) ^ p.1 *
            (MvPolynomial.X 1) ^ p.2).coeff m =
          if p = a then (1 : ULift.{u} ℕ) else 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso
        apply h2
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h1
        have h1' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h1
        simp only [m, add_apply, Finsupp.single_apply] at h0 h1'
        exact Prod.ext (by simpa using h0.symm) (by simpa using h1'.symm)
      · exfalso
        apply h1
        subst h2
        rfl
      · rfl
    simp only [map_sum, MvPolynomial.coeffAddMonoidHom_apply, hterm] at hcoeff
    have hval := congrArg ULift.down hcoeff
    have hsum_eq (st : Perm (Fin n) → ℕ × ℕ) :
        ULift.down (∑ σ : Perm (Fin n), if st σ = a then (1 : ULift.{u} ℕ) else 0) =
          (Finset.univ.filter fun σ : Perm (Fin n) ↦ st σ = a).card := by
      change (ULift.ringEquiv (R := ℕ))
        (∑ σ : Perm (Fin n), if st σ = a then (1 : ULift.{u} ℕ) else 0) = _
      rw [map_sum]
      simp only [apply_ite, map_one, map_zero, Finset.sum_boole, Nat.cast_id]
    rw [hsum_eq st₁, hsum_eq st₂] at hval
    exact hval

/-- Two `ℕ`-valued statistics on `Perm (Fin n)` are equidistributed iff their univariate
generating sums agree over every commutative semiring `R`. -/
theorem isStatEquidistributedOn_nat_iff_sum_pow (n : ℕ) (st₁ st₂ : Perm (Fin n) → ℕ) :
    IsStatEquidistributedOn n st₁ st₂ ↔
      ∀ {R : Type u} [CommSemiring R] (q : R),
        (∑ σ : Perm (Fin n), q ^ st₁ σ) = ∑ σ : Perm (Fin n), q ^ st₂ σ := by
  constructor
  · intro h R _ q
    exact (isStatEquidistributedOn_iff_sum_eq n st₁ st₂).mp h (fun k ↦ q ^ k)
  · intro h
    rw [isStatEquidistributedOn_iff_card_filter]
    intro k
    have hpoly :
        (∑ σ : Perm (Fin n), (Polynomial.X : Polynomial (ULift.{u} ℕ)) ^ st₁ σ) =
          ∑ σ : Perm (Fin n), (Polynomial.X : Polynomial (ULift.{u} ℕ)) ^ st₂ σ :=
      h Polynomial.X
    have hcoeff := congrArg (Polynomial.lcoeff (ULift.{u} ℕ) k) hpoly
    simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow] at hcoeff
    have hval := congrArg ULift.down hcoeff
    have hsum_eq (st : Perm (Fin n) → ℕ) :
        ULift.down (∑ σ : Perm (Fin n), if k = st σ then (1 : ULift.{u} ℕ) else 0) =
          (Finset.univ.filter fun σ : Perm (Fin n) ↦ st σ = k).card := by
      change (ULift.ringEquiv (R := ℕ))
        (∑ σ : Perm (Fin n), if k = st σ then (1 : ULift.{u} ℕ) else 0) = _
      rw [map_sum]
      simp only [apply_ite, map_one, map_zero, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact eq_comm
    rw [hsum_eq st₁, hsum_eq st₂] at hval
    exact hval

/-- Generating-polynomial characterization of $r$-Euler--Mahonian pairs over arbitrary
commutative semirings `R`. -/
theorem isREulerMahonian_iff_sum_pow (r : ℕ) (st : ∀ n, Perm (Fin n) → ℕ × ℕ) :
    IsREulerMahonian r st ↔
      ∀ (n : ℕ) {R : Type u} [CommSemiring R] (t q : R),
        (∑ σ : Perm (Fin n), t ^ (st n σ).1 * q ^ (st n σ).2) =
          ∑ σ : Perm (Fin n), t ^ σ.rDescentCount r * q ^ σ.rMajorIndex r := by
  rw [isREulerMahonian_def, isStatEquidistributed_def]
  exact forall_congr' fun n ↦
    isStatEquidistributedOn_pair_iff_sum_pow.{u} n (st n)
      (fun σ ↦ (σ.rDescentCount r, σ.rMajorIndex r))

/-- Generating-polynomial characterization of Mahonian statistics over arbitrary commutative
semirings `R`. -/
theorem isMahonian_iff_sum_pow (st : ∀ n, Perm (Fin n) → ℕ) :
    IsMahonian st ↔
      ∀ (n : ℕ) {R : Type u} [CommSemiring R] (q : R),
        (∑ σ : Perm (Fin n), q ^ st n σ) = QAnalogue.qFactorial q n := by
  rw [isMahonian_def, isStatEquidistributed_def]
  refine forall_congr' fun n ↦ ?_
  refine (isStatEquidistributedOn_nat_iff_sum_pow.{u} n (st n) _).trans ?_
  simp_rw [sum_pow_card_inversionsSet_eq_qFactorial]

end GeneratingPolynomials

/-! ### Non-vacuity witness -/

section Witnesses

/-- Concrete non-vacuity witness on `Fin 4` using `σ₂₄₁₃ = [1, 3, 0, 2]` and
`σ₄₁₂₃ = [3, 0, 1, 2]`, verifying distinct values across `rDescentCount`, `rMajorIndex`,
`gGapLevelExcedanceCount`, `gGapLevelDenert`, and `aDenert`, plus `aDenert_eq_gGapLevelDenert`.
-/
theorem aDenert_witness_fin4 :
    let σ₂₄₁₃ : Perm (Fin 4) := ofWord [1, 3, 0, 2] (by decide)
    let σ₄₁₂₃ : Perm (Fin 4) := ofWord [3, 0, 1, 2] (by decide)
    σ₂₄₁₃.rDescentCount 2 = 1 ∧ σ₂₄₁₃.rMajorIndex 2 = 4 ∧
      σ₂₄₁₃.gGapLevelExcedanceCount 2 2 = 1 ∧ σ₂₄₁₃.gGapLevelDenert 2 4 = 4 ∧
      σ₂₄₁₃.denert = 3 ∧
      σ₄₁₂₃.rDescentCount 2 = 1 ∧ σ₄₁₂₃.rMajorIndex 2 = 2 ∧
      σ₄₁₂₃.gGapLevelExcedanceCount 2 2 = 0 ∧ σ₄₁₂₃.gGapLevelDenert 2 4 = 2 ∧
      σ₄₁₂₃.denert = 1 ∧
      σ₂₄₁₃.aDenert (fun i ↦ max ((i : ℕ) + 2) (4 - 1)) = σ₂₄₁₃.gGapLevelDenert 2 4 ∧
      σ₄₁₂₃.aDenert (fun i ↦ max ((i : ℕ) + 2) (4 - 1)) = σ₄₁₂₃.gGapLevelDenert 2 4 ∧
      σ₂₄₁₃.aDenert ![3, 2, 1, 2] = 9 := by
  intro σ₂₄₁₃ σ₄₁₂₃
  have h1 : σ₂₄₁₃.aDenert (fun i ↦ max ((i : ℕ) + 2) (4 - 1)) = σ₂₄₁₃.gGapLevelDenert 2 4 :=
    aDenert_eq_gGapLevelDenert σ₂₄₁₃ (by decide)
  have h2 : σ₄₁₂₃.aDenert (fun i ↦ max ((i : ℕ) + 2) (4 - 1)) = σ₄₁₂₃.gGapLevelDenert 2 4 :=
    aDenert_eq_gGapLevelDenert σ₄₁₂₃ (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h1, h2, ?_⟩ <;>
    · simp only [rDescentCount_def, rMajorIndex_def, rInversions_eq_filter,
        gGapLevelExcedanceCount_def, gGapLevelDenert_def, denert_def, aDenert_def, aDenertB_def,
        aDenertExcp_def, aDenertExcWord_def, aDenertNexcWord_def, Finset.inversions_eq_filter,
        List.wordInvCount_def, List.wordInversions_def]
      decide

end Witnesses

end Equiv.Perm
