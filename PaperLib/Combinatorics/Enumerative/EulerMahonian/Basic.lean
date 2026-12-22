module

public import PaperLib.Combinatorics.Derangements.MajorIndex
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import TauCeti.Data.Finset.Inversions

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Permutation Inversions, $r$-Gap Statistics, and Equidistribution Frameworks

This module develops foundational combinatorics for permutation statistics and Euler--Mahonian
theory on the finite symmetric group `Equiv.Perm (Fin n)` ($0$-indexed), complementing
`PaperLib.Combinatorics.Derangements.Excedance` and
`PaperLib.Combinatorics.Derangements.MajorIndex` under standard Lean axioms:

1. **Permutation inversions and MacMahon's $q$-factorial generating function**:
   `Equiv.Perm.inversionsSet` (`Finset.univ.inversions σ`) and its cardinality
   `σ.inversionsSet.card` package the inversion set and inversion count of
   $\sigma \in \mathfrak{S}_n$, together with boundary evaluations, reversal complementation
   `(σ * Fin.revPerm).inversionsSet.card + σ.inversionsSet.card = n.choose 2`, group-inversion
   invariance `σ⁻¹.inversionsSet.card = σ.inversionsSet.card`, and MacMahon's $q$-factorial
   generating identity $\sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{inv}(\sigma)} = [n]_q!$ over
   any commutative semiring `R`.
2. **Rawlings $r$-gap statistics (`r`-descents, `r`-excedances, `r`-inversions, `r`-major index)**:
   For `r : ℕ`, we define $0$-indexed analogues of Rawlings's $r$-gap permutation statistics:
   - `Equiv.Perm.IsRDescentAt`, `Equiv.Perm.rDescentSet`, `Equiv.Perm.rDescentCount`: positions
     `i` with `(i : ℕ) + 1 < n` and `(σ ⟨i + 1, _⟩ : ℕ) + r ≤ (σ i : ℕ)`;
   - `Equiv.Perm.IsRExcedanceAt`, `Equiv.Perm.rExcedanceSet`, `Equiv.Perm.rExcedanceCount`:
     positions `i` with `(i : ℕ) + r ≤ (σ i : ℕ)`;
   - `Equiv.Perm.rInversions`: inversion pairs `(i, j)` satisfying `(σ i : ℕ) < (σ j : ℕ) + r`;
   - `Equiv.Perm.rMajorIndex`:
     $\sum_{i \in r\mathrm{Des}(\sigma)} (i + 1) + |r\mathrm{Inv}(\sigma)|$.
   All four reduce strictly at `r = 1` to classical `descentSet`/`excedanceSet`/`∅`/`majorIndex`
   and collapse cleanly for `n ≤ r` to `∅`/`0`/`inversionsSet`/`inversionsSet.card`.
3. **Distribution equivalence and `(r-)Eulerian` / `(r-)Mahonian` / `(r-)Euler--Mahonian` pairs**:
   `Equiv.Perm.IsStatEquidistributedOn` and `Equiv.Perm.IsStatEquidistributed` compare fiber
   cardinalities without `[DecidableEq]` via `Nat.card`, with `Finset.filter`, generating-sum,
   and bijection characterizations, plus `IsEulerian`, `IsMahonian`, `IsEulerMahonian`,
   `IsREulerian`, and `IsREulerMahonian`.

## Main declarations

* `Equiv.Perm.inversionsSet`, `Equiv.Perm.card_inversionsSet_eq_card_filter`,
  `Equiv.Perm.card_inversionsSet_mul_revPerm_add`, `Equiv.Perm.card_inversionsSet_inv`,
  `Equiv.Perm.sum_pow_card_inversionsSet_eq_qFactorial`: inversion finset, cardinality filter
  characterization, reversal duality, inversion symmetry, and $[n]_q!$ generating identity.
* `Equiv.Perm.IsRDescentAt`, `Equiv.Perm.rDescentSet`, `Equiv.Perm.rDescentCount`,
  `Equiv.Perm.rDescentSet_one`, `Equiv.Perm.rDescentSet_eq_empty_of_le`: $r$-descent predicate,
  finset, count, `r = 1` reduction, and `n ≤ r` vanishing.
* `Equiv.Perm.IsRExcedanceAt`, `Equiv.Perm.rExcedanceSet`, `Equiv.Perm.rExcedanceCount`,
  `Equiv.Perm.rExcedanceSet_one`, `Equiv.Perm.rExcedanceSet_eq_empty_of_le`: $r$-excedance
  predicate, finset, count, `r = 1` reduction, and `n ≤ r` vanishing.
* `Equiv.Perm.rInversions`, `Equiv.Perm.rMajorIndex`, `Equiv.Perm.rMajorIndex_one`,
  `Equiv.Perm.rMajorIndex_eq_card_inversionsSet_of_le`: Rawlings $r$-inversion set and $r$-major
  index with both interpolation endpoints (`r = 1` and `n ≤ r`).
* `Equiv.Perm.IsStatEquidistributedOn`, `Equiv.Perm.IsStatEquidistributed`,
  `Equiv.Perm.IsEulerian`, `Equiv.Perm.IsMahonian`, `Equiv.Perm.IsEulerMahonian`,
  `Equiv.Perm.IsREulerian`, `Equiv.Perm.IsREulerMahonian`: permutation statistic equidistribution
  framework and classes.

## References

* Shao-Hua Liu, *New $r$-Euler--Mahonian statistics involving Denert's statistic*,
  arXiv:2508.12717 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

/-! ### Permutation inversions and $q$-factorial generating series -/

section Inversions

variable {n : ℕ}

/-- The inversion finset
$\mathrm{Inv}(\sigma) = \{(i, j) \in \mathrm{Fin}\ n \times \mathrm{Fin}\ n \mid i < j \text{ and }
\sigma(j) < \sigma(i)\}$ of a permutation $\sigma \in \mathfrak{S}_n$, reusing
`Finset.inversions`. -/
def inversionsSet (σ : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.inversions σ

/-- Definitional expansion of `inversionsSet`. -/
lemma inversionsSet_def (σ : Perm (Fin n)) :
    σ.inversionsSet = Finset.univ.inversions σ := rfl

/-- Membership characterization of `inversionsSet`. -/
@[simp, grind =]
theorem mem_inversionsSet_iff (σ : Perm (Fin n)) (p : Fin n × Fin n) :
    p ∈ σ.inversionsSet ↔ p.1 < p.2 ∧ σ p.2 < σ p.1 := by
  simp [inversionsSet_def]

/-- Every permutation on `Fin 0` has empty inversion finset. -/
@[simp, grind =]
theorem inversionsSet_zero (σ : Perm (Fin 0)) : σ.inversionsSet = ∅ :=
  Finset.eq_empty_of_isEmpty _

/-- Every permutation on `Fin 1` has empty inversion finset. -/
@[simp, grind =]
theorem inversionsSet_one (σ : Perm (Fin 1)) : σ.inversionsSet = ∅ := by
  ext ⟨i, j⟩
  simp [Subsingleton.elim i j]

variable (n) in
/-- The identity permutation on `Fin n` has empty inversion finset. -/
@[simp, grind =]
theorem inversionsSet_perm_one : (1 : Perm (Fin n)).inversionsSet = ∅ := by
  ext ⟨i, j⟩
  simp only [mem_inversionsSet_iff, Perm.one_apply, Finset.notMem_empty, iff_false, not_and]
  exact fun h ↦ not_lt_of_gt h

/-- Filter-cardinality characterization of `σ.inversionsSet.card`. -/
theorem card_inversionsSet_eq_card_filter (σ : Perm (Fin n)) :
    σ.inversionsSet.card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
  rw [inversionsSet_def, Finset.inversions_univ]

/-- Every permutation on `Fin 0` has inversion count `0`. -/
theorem card_inversionsSet_zero (σ : Perm (Fin 0)) : σ.inversionsSet.card = 0 := by simp

/-- Every permutation on `Fin 1` has inversion count `0`. -/
theorem card_inversionsSet_one (σ : Perm (Fin 1)) : σ.inversionsSet.card = 0 := by simp

variable (n) in
/-- The identity permutation on `Fin n` has inversion count `0`. -/
theorem card_inversionsSet_perm_one : (1 : Perm (Fin n)).inversionsSet.card = 0 := by simp

/-- Sharp upper bound on the inversion count: `σ.inversionsSet.card ≤ n.choose 2`. -/
theorem card_inversionsSet_le_choose_two (σ : Perm (Fin n)) :
    σ.inversionsSet.card ≤ n.choose 2 := by
  rw [card_inversionsSet_eq_card_filter]
  have hsub :
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) ⊆
        Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.1⟩
  have hlt : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = n.choose 2 := by
    simpa using Fintype.card_product_filter_lt (α := Fin n)
  exact (Finset.card_le_card hsub).trans_eq hlt

/-- Reversal duality for inversions:
`(σ * Fin.revPerm).inversionsSet.card + σ.inversionsSet.card = n.choose 2`. -/
theorem card_inversionsSet_mul_revPerm_add (σ : Perm (Fin n)) :
    (σ * Fin.revPerm).inversionsSet.card + σ.inversionsSet.card = n.choose 2 := by
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  let T : Finset (Fin n × Fin n) := S.filter fun p ↦ σ p.2 < σ p.1
  let U : Finset (Fin n × Fin n) :=
    S.filter fun p ↦
      (σ * (Fin.revPerm : Perm (Fin n))) p.2 < (σ * (Fin.revPerm : Perm (Fin n))) p.1
  have hrev : U = (S \ T).map ((Equiv.prodComm (Fin n) (Fin n)).trans
      (Equiv.prodCongr (Fin.revPerm : Perm (Fin n))
        (Fin.revPerm : Perm (Fin n)))).toEmbedding := by
    ext ⟨i, j⟩
    simp only [U, T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_sdiff, Equiv.toEmbedding_apply, Equiv.trans_apply, Equiv.prodComm_apply,
      Equiv.prodCongr_apply, Prod.swap_prod_mk, Prod.map_apply, Fin.revPerm_apply,
      Perm.mul_apply, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨hij, hlt⟩
      refine ⟨j.rev, i.rev, ⟨Fin.rev_lt_rev.mpr hij, ?_⟩, Fin.rev_rev i, Fin.rev_rev j⟩
      rintro ⟨_, hnot⟩
      exact lt_asymm hlt hnot
    · rintro ⟨a, b, ⟨hab, hnot⟩, rfl, rfl⟩
      refine ⟨Fin.rev_lt_rev.mpr hab, ?_⟩
      simp only [Fin.rev_rev]
      rcases lt_trichotomy (σ a) (σ b) with hlt | heq | hgt
      · exact hlt
      · exact absurd (σ.injective heq) hab.ne
      · exact absurd ⟨hab, hgt⟩ hnot
  have hcardS : S.card = n.choose 2 := by
    simpa [S] using Fintype.card_product_filter_lt (α := Fin n)
  have hcardT : T.card = σ.inversionsSet.card := by
    rw [card_inversionsSet_eq_card_filter]
    congr 1
    ext p
    simp [T, S]
  have hcardU : U.card = (σ * (Fin.revPerm : Perm (Fin n))).inversionsSet.card := by
    rw [card_inversionsSet_eq_card_filter]
    congr 1
    ext p
    simp [U, S]
  have hsub : T ⊆ S := Finset.filter_subset _ _
  have hUeq : U.card = S.card - T.card := by
    rw [hrev, Finset.card_map, Finset.card_sdiff_of_subset hsub]
  have hle : T.card ≤ S.card := Finset.card_le_card hsub
  omega

/-- Group inversion preserves the inversion count:
`σ⁻¹.inversionsSet.card = σ.inversionsSet.card`. -/
@[simp, grind =]
theorem card_inversionsSet_inv (σ : Perm (Fin n)) :
    σ⁻¹.inversionsSet.card = σ.inversionsSet.card := by
  rw [card_inversionsSet_eq_card_filter, card_inversionsSet_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ (σ⁻¹ p.2, σ⁻¹ p.1)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.2, by simpa using hp.1⟩
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    ext <;> simp [h.1, h.2]
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    refine ⟨(σ b, σ a), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hab.2, by simpa using hab.1⟩

/-- MacMahon's $q$-factorial generating identity for permutation inversions over any commutative
semiring `R`: $\sum_{\sigma \in \mathfrak{S}_n} q^{\lvert\mathrm{Inv}(\sigma)\rvert} = [n]_q!$. -/
theorem sum_pow_card_inversionsSet_eq_qFactorial {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), q ^ σ.inversionsSet.card) = QAnalogue.qFactorial q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hσ : ∀ σ : Perm (Fin 1), σ = 1 := fun σ ↦ Subsingleton.elim _ _
    simp [hσ]
  | more m _ ih =>
    rw [← (decomposeFin' (n := m)).symm.sum_comp (fun σ ↦ q ^ σ.inversionsSet.card),
      Fintype.sum_prod_type]
    have hpow (i : Fin (m + 2)) (σ : Perm (Fin (m + 1))) :
        ((decomposeFin' (n := m)).symm (i, σ)).inversionsSet.card =
          i.val + σ.inversionsSet.card := by
      rw [card_inversionsSet_eq_card_filter, card_inversionsSet_eq_card_filter, decomposeFin'_symm]
      exact card_inversion_decomposeFin'Symm σ i
    simp_rw [hpow, pow_add, ← Finset.mul_sum, ← Finset.sum_mul, ih,
      Fin.sum_univ_eq_sum_range, ← QAnalogue.qInt_def, QAnalogue.qFactorial_succ, mul_comm]

end Inversions

/-! ### Rawlings $r$-descents, $r$-excedances, $r$-inversions, and $r$-major index -/

section RGapDescentsAndExcedances

variable {n : ℕ}

/-- A permutation $\sigma \in \mathfrak{S}_n$ has an $r$-descent (or $r$-gap descent) at
position $i \in \mathrm{Fin}\ n$ if $i + 1 < n$ and $\sigma(i + 1) + r \le \sigma(i)$ in
`0`-indexed coordinates. At `r = 1`, this coincides with `σ.IsDescentAt i`. -/
def IsRDescentAt (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) : Prop :=
  ∃ h : (i : ℕ) + 1 < n, (σ ⟨(i : ℕ) + 1, h⟩ : ℕ) + r ≤ (σ i : ℕ)

/-- Definitional characterization of `IsRDescentAt`. -/
theorem isRDescentAt_iff (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    σ.IsRDescentAt r i ↔ ∃ h : (i : ℕ) + 1 < n, (σ ⟨(i : ℕ) + 1, h⟩ : ℕ) + r ≤ (σ i : ℕ) :=
  Iff.rfl

/-- At `r = 1`, `IsRDescentAt` reduces to `IsDescentAt`. -/
@[simp, grind =]
theorem isRDescentAt_one (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsRDescentAt 1 i ↔ σ.IsDescentAt i := by
  rw [isRDescentAt_iff, isDescentAt_iff]
  refine ⟨fun ⟨h, hle⟩ ↦ ⟨h, Fin.lt_def.mpr hle⟩, fun ⟨h, hlt⟩ ↦ ⟨h, Fin.lt_def.mp hlt⟩⟩

/-- Decidability of `IsRDescentAt` on `Fin n`. -/
@[instance_reducible]
def instDecidablePredIsRDescentAt (σ : Perm (Fin n)) (r : ℕ) :
    DecidablePred (σ.IsRDescentAt r) :=
  fun i ↦
    if h : (i : ℕ) + 1 < n then
      decidable_of_iff ((σ ⟨(i : ℕ) + 1, h⟩ : ℕ) + r ≤ (σ i : ℕ))
        ⟨fun hle ↦ ⟨h, hle⟩, fun ⟨_, hle⟩ ↦ hle⟩
    else isFalse fun ⟨h', _⟩ ↦ h h'

attribute [local instance] instDecidablePredIsRDescentAt

/-- The $r$-descent finset
$r\mathrm{Des}(\sigma) = \{i \in \mathrm{Fin}\ n \mid i + 1 < n \text{ and } \sigma(i + 1) + r \le
\sigma(i)\}$ of a permutation $\sigma \in \mathfrak{S}_n$. -/
def rDescentSet (σ : Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (σ.IsRDescentAt r)

/-- Filter characterization of `rDescentSet`. -/
lemma rDescentSet_def (σ : Perm (Fin n)) (r : ℕ) :
    σ.rDescentSet r = Finset.univ.filter (σ.IsRDescentAt r) := rfl

/-- Membership in `σ.rDescentSet r` holds iff `σ.IsRDescentAt r i`. -/
@[simp, grind =]
theorem mem_rDescentSet_iff (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    i ∈ σ.rDescentSet r ↔ σ.IsRDescentAt r i := by
  simp [rDescentSet_def]

/-- At `r = 1`, `σ.rDescentSet 1` reduces to `σ.descentSet`. -/
@[simp, grind =]
theorem rDescentSet_one (σ : Perm (Fin n)) : σ.rDescentSet 1 = σ.descentSet := by
  ext i
  simp

/-- Every permutation on `Fin 0` has empty $r$-descent finset. -/
@[simp, grind =]
theorem rDescentSet_zero (σ : Perm (Fin 0)) (r : ℕ) : σ.rDescentSet r = ∅ :=
  Finset.eq_empty_of_isEmpty _

/-- Every permutation on `Fin n` with `n ≤ r` has empty $r$-descent finset. -/
@[simp, grind =]
theorem rDescentSet_eq_empty_of_le (σ : Perm (Fin n)) {r : ℕ} (hnr : n ≤ r) :
    σ.rDescentSet r = ∅ := by
  ext i
  simp only [mem_rDescentSet_iff, isRDescentAt_iff, Finset.notMem_empty, iff_false, not_exists]
  intro _ hle
  have hi : (σ i : ℕ) < n := (σ i).isLt
  omega

/-- On `Fin (n + 1)`, `j.castSucc` belongs to `σ.rDescentSet r` iff
`(σ j.succ : ℕ) + r ≤ (σ j.castSucc : ℕ)`. -/
theorem castSucc_mem_rDescentSet_iff (σ : Perm (Fin (n + 1))) (r : ℕ) (j : Fin n) :
    j.castSucc ∈ σ.rDescentSet r ↔ (σ j.succ : ℕ) + r ≤ (σ j.castSucc : ℕ) := by
  simp only [mem_rDescentSet_iff, isRDescentAt_iff, Fin.val_castSucc]
  exact ⟨fun ⟨_, hle⟩ ↦ hle, fun hle ↦ ⟨Nat.succ_lt_succ j.isLt, hle⟩⟩

/-- The final position `Fin.last n` never belongs to `σ.rDescentSet r`. -/
theorem not_mem_rDescentSet_last (σ : Perm (Fin (n + 1))) (r : ℕ) :
    Fin.last n ∉ σ.rDescentSet r := by
  simp [isRDescentAt_iff, Fin.val_last]

/-- On `Fin (n + 1)`, `σ.rDescentSet r` is the `Fin.castSuccEmb` image of
`{j : Fin n | (σ j.succ : ℕ) + r ≤ (σ j.castSucc : ℕ)}`. -/
theorem rDescentSet_succ_eq_map (σ : Perm (Fin (n + 1))) (r : ℕ) :
    σ.rDescentSet r =
      (Finset.univ.filter fun j : Fin n ↦ (σ j.succ : ℕ) + r ≤ (σ j.castSucc : ℕ)).map
        Fin.castSuccEmb := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.coe_castSuccEmb, Fin.castSucc_ne_last, and_false, exists_false, iff_false]
    exact not_mem_rDescentSet_last σ r
  · rw [castSucc_mem_rDescentSet_iff]
    simp

/-- The $r$-descent count $r\mathrm{des}(\sigma) = \lvert r\mathrm{Des}(\sigma)\rvert$. -/
def rDescentCount (σ : Perm (Fin n)) (r : ℕ) : ℕ := (σ.rDescentSet r).card

/-- Definitional expansion of `rDescentCount`. -/
lemma rDescentCount_def (σ : Perm (Fin n)) (r : ℕ) :
    σ.rDescentCount r = (σ.rDescentSet r).card := rfl

/-- On `Fin (n + 1)`, `σ.rDescentCount r` equals the cardinality of
`{j : Fin n | (σ j.succ : ℕ) + r ≤ (σ j.castSucc : ℕ)}`. -/
theorem rDescentCount_succ_eq_card_filter (σ : Perm (Fin (n + 1))) (r : ℕ) :
    σ.rDescentCount r =
      (Finset.univ.filter fun j : Fin n ↦ (σ j.succ : ℕ) + r ≤ (σ j.castSucc : ℕ)).card := by
  rw [rDescentCount_def, rDescentSet_succ_eq_map, Finset.card_map]

/-- At `r = 1`, `σ.rDescentCount 1` reduces to `σ.descentCount`. -/
@[simp, grind =]
theorem rDescentCount_one (σ : Perm (Fin n)) : σ.rDescentCount 1 = σ.descentCount := by
  rw [rDescentCount_def, rDescentSet_one, descentCount_def]

/-- Every permutation on `Fin n` with `n ≤ r` has $r$-descent count `0`. -/
@[simp, grind =]
theorem rDescentCount_eq_zero_of_le (σ : Perm (Fin n)) {r : ℕ} (hnr : n ≤ r) :
    σ.rDescentCount r = 0 := by
  rw [rDescentCount_def, rDescentSet_eq_empty_of_le σ hnr, Finset.card_empty]

/-- Every permutation on `Fin n` has at most `n - 1` $r$-descents. -/
theorem rDescentCount_le_pred (σ : Perm (Fin n)) (r : ℕ) : σ.rDescentCount r ≤ n - 1 := by
  rcases n with _ | m
  · simp
  · rw [rDescentCount_succ_eq_card_filter, Nat.add_sub_cancel]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- A permutation $\sigma \in \mathfrak{S}_n$ has an $r$-excedance (or $r$-gap excedance) at
position $i \in \mathrm{Fin}\ n$ if $(i : \mathbb{N}) + r \le (\sigma(i) : \mathbb{N})$. At
`r = 1`, this coincides with `σ.IsExcedanceAt i`. -/
def IsRExcedanceAt (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) : Prop :=
  (i : ℕ) + r ≤ (σ i : ℕ)

/-- Definitional characterization of `IsRExcedanceAt`. -/
@[simp, grind =]
theorem isRExcedanceAt_iff (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    σ.IsRExcedanceAt r i ↔ (i : ℕ) + r ≤ (σ i : ℕ) := Iff.rfl

/-- At `r = 1`, `IsRExcedanceAt` reduces to `IsExcedanceAt`. -/
@[grind =]
theorem isRExcedanceAt_one (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsRExcedanceAt 1 i ↔ σ.IsExcedanceAt i := by
  rw [isRExcedanceAt_iff, isExcedanceAt_iff, ← Fin.val_fin_lt, Nat.succ_le_iff]

/-- Decidability of `IsRExcedanceAt` on `Fin n`. -/
@[instance_reducible]
def instDecidablePredIsRExcedanceAt (σ : Perm (Fin n)) (r : ℕ) :
    DecidablePred (σ.IsRExcedanceAt r) :=
  fun i ↦ inferInstanceAs (Decidable ((i : ℕ) + r ≤ (σ i : ℕ)))

attribute [local instance] instDecidablePredIsRExcedanceAt

/-- The $r$-excedance finset
$r\mathrm{Exc}(\sigma) = \{i \in \mathrm{Fin}\ n \mid i + r \le \sigma(i)\}$ of a permutation
$\sigma \in \mathfrak{S}_n$. -/
def rExcedanceSet (σ : Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (σ.IsRExcedanceAt r)

/-- Filter characterization of `rExcedanceSet`. -/
lemma rExcedanceSet_def (σ : Perm (Fin n)) (r : ℕ) :
    σ.rExcedanceSet r = Finset.univ.filter (σ.IsRExcedanceAt r) := rfl

/-- Membership in `σ.rExcedanceSet r` holds iff `(i : ℕ) + r ≤ (σ i : ℕ)`. -/
@[simp, grind =]
theorem mem_rExcedanceSet_iff (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    i ∈ σ.rExcedanceSet r ↔ (i : ℕ) + r ≤ (σ i : ℕ) := by
  simp [rExcedanceSet_def]

/-- At `r = 1`, `σ.rExcedanceSet 1` reduces to `σ.excedanceSet`. -/
@[simp, grind =]
theorem rExcedanceSet_one (σ : Perm (Fin n)) : σ.rExcedanceSet 1 = σ.excedanceSet := by
  ext i
  rw [mem_rExcedanceSet_iff, mem_excedanceSet_iff, ← isExcedanceAt_iff, ← isRExcedanceAt_one,
    isRExcedanceAt_iff]

/-- Every permutation on `Fin 0` has empty $r$-excedance finset. -/
@[simp, grind =]
theorem rExcedanceSet_zero (σ : Perm (Fin 0)) (r : ℕ) : σ.rExcedanceSet r = ∅ :=
  Finset.eq_empty_of_isEmpty _

/-- Every permutation on `Fin n` with `n ≤ r` has empty $r$-excedance finset. -/
@[simp, grind =]
theorem rExcedanceSet_eq_empty_of_le (σ : Perm (Fin n)) {r : ℕ} (hnr : n ≤ r) :
    σ.rExcedanceSet r = ∅ := by
  ext i
  simp only [mem_rExcedanceSet_iff, Finset.notMem_empty, iff_false, not_le]
  exact lt_of_lt_of_le (σ i).isLt (by omega)

/-- The $r$-excedance count $r\mathrm{exc}(\sigma) = \lvert r\mathrm{Exc}(\sigma)\rvert$. -/
def rExcedanceCount (σ : Perm (Fin n)) (r : ℕ) : ℕ := (σ.rExcedanceSet r).card

/-- Definitional expansion of `rExcedanceCount`. -/
lemma rExcedanceCount_def (σ : Perm (Fin n)) (r : ℕ) :
    σ.rExcedanceCount r = (σ.rExcedanceSet r).card := rfl

/-- At `r = 1`, `σ.rExcedanceCount 1` reduces to `σ.excedanceCount`. -/
@[simp, grind =]
theorem rExcedanceCount_one (σ : Perm (Fin n)) : σ.rExcedanceCount 1 = σ.excedanceCount := by
  rw [rExcedanceCount_def, rExcedanceSet_one, excedanceCount_def]

/-- Every permutation on `Fin n` with `n ≤ r` has $r$-excedance count `0`. -/
@[simp, grind =]
theorem rExcedanceCount_eq_zero_of_le (σ : Perm (Fin n)) {r : ℕ} (hnr : n ≤ r) :
    σ.rExcedanceCount r = 0 := by
  rw [rExcedanceCount_def, rExcedanceSet_eq_empty_of_le σ hnr, Finset.card_empty]

/-- For `1 ≤ r`, every permutation on `Fin n` has at most `n - 1` $r$-excedances. -/
theorem rExcedanceCount_le_pred (σ : Perm (Fin n)) {r : ℕ} (hr : 1 ≤ r) :
    σ.rExcedanceCount r ≤ n - 1 := by
  rcases n with _ | m
  · simp
  · have hsub : σ.rExcedanceSet r ⊆ (Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m) := by
      intro i hi
      refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ i⟩
      rw [h, mem_rExcedanceSet_iff, Fin.val_last] at hi
      have hlt : (σ (Fin.last m) : ℕ) < m + 1 := (σ (Fin.last m)).isLt
      omega
    exact (Finset.card_le_card hsub).trans_eq (by simp)

end RGapDescentsAndExcedances

/-! ### Rawlings $r$-inversions and $r$-major index -/

section RMajorIndex

variable {n : ℕ}

/-- The $r$-inversion finset
$r\mathrm{Inv}(\sigma) = \{(i, j) \in \mathrm{Inv}(\sigma) \mid \sigma(i) < \sigma(j) + r\}$ of a
permutation $\sigma \in \mathfrak{S}_n$. -/
def rInversions (σ : Perm (Fin n)) (r : ℕ) : Finset (Fin n × Fin n) :=
  σ.inversionsSet.filter fun p ↦ (σ p.1 : ℕ) < (σ p.2 : ℕ) + r

/-- Definitional expansion of `rInversions`. -/
lemma rInversions_def (σ : Perm (Fin n)) (r : ℕ) :
    σ.rInversions r = σ.inversionsSet.filter fun p ↦ (σ p.1 : ℕ) < (σ p.2 : ℕ) + r := rfl

/-- Filter characterization of `rInversions` independent of `Finset.inversions`. -/
theorem rInversions_eq_filter (σ : Perm (Fin n)) (r : ℕ) :
    σ.rInversions r =
      Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ σ p.2 < σ p.1 ∧ (σ p.1 : ℕ) < (σ p.2 : ℕ) + r := by
  ext p
  simp only [rInversions_def, inversionsSet_def, Finset.inversions_univ, Finset.mem_filter,
    Finset.mem_univ, true_and, and_assoc]

/-- Membership characterization of `rInversions`. -/
@[simp, grind =]
theorem mem_rInversions_iff (σ : Perm (Fin n)) (r : ℕ) (p : Fin n × Fin n) :
    p ∈ σ.rInversions r ↔ p.1 < p.2 ∧ σ p.2 < σ p.1 ∧ (σ p.1 : ℕ) < (σ p.2 : ℕ) + r := by
  simp [rInversions_def, and_assoc]

/-- At `r = 1`, `σ.rInversions 1` is empty. -/
@[simp, grind =]
theorem rInversions_one (σ : Perm (Fin n)) : σ.rInversions 1 = ∅ := by
  ext ⟨i, j⟩
  simp only [mem_rInversions_iff, Fin.lt_def, Finset.notMem_empty, iff_false, not_and]
  intro _ hji hlt
  omega

/-- When `n ≤ r`, every inversion satisfies `(σ i : ℕ) < (σ j : ℕ) + r`, so `σ.rInversions r`
coincides with `σ.inversionsSet`. -/
@[simp, grind =]
theorem rInversions_eq_inversionsSet_of_le (σ : Perm (Fin n)) {r : ℕ} (hnr : n ≤ r) :
    σ.rInversions r = σ.inversionsSet := by
  ext ⟨i, j⟩
  simp only [mem_rInversions_iff, mem_inversionsSet_iff]
  exact ⟨fun ⟨h₁, h₂, _⟩ ↦ ⟨h₁, h₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂, lt_of_lt_of_le (σ i).isLt (by omega)⟩⟩

/-- Rawlings's $r$-major index
$r\mathrm{maj}(\sigma) = \sum_{i \in r\mathrm{Des}(\sigma)} (i + 1) + \lvert r\mathrm{Inv}(\sigma)
\rvert$ on `Equiv.Perm (Fin n)`. -/
def rMajorIndex (σ : Perm (Fin n)) (r : ℕ) : ℕ :=
  (∑ i ∈ σ.rDescentSet r, ((i : ℕ) + 1)) + (σ.rInversions r).card

/-- Definitional expansion of `rMajorIndex`. -/
lemma rMajorIndex_def (σ : Perm (Fin n)) (r : ℕ) :
    σ.rMajorIndex r = (∑ i ∈ σ.rDescentSet r, ((i : ℕ) + 1)) + (σ.rInversions r).card := rfl

/-- At `r = 1`, Rawlings's $r$-major index reduces to the classical major index `σ.majorIndex`. -/
@[simp, grind =]
theorem rMajorIndex_one (σ : Perm (Fin n)) : σ.rMajorIndex 1 = σ.majorIndex := by
  rw [rMajorIndex_def, rDescentSet_one, rInversions_one, Finset.card_empty, add_zero,
    majorIndex_def]

/-- When `n ≤ r`, Rawlings's $r$-major index reduces to `σ.inversionsSet.card`. -/
@[simp, grind =]
theorem rMajorIndex_eq_card_inversionsSet_of_le (σ : Perm (Fin n)) {r : ℕ} (hnr : n ≤ r) :
    σ.rMajorIndex r = σ.inversionsSet.card := by
  rw [rMajorIndex_def, rDescentSet_eq_empty_of_le σ hnr, rInversions_eq_inversionsSet_of_le σ hnr,
    Finset.sum_empty, zero_add]

/-- Every permutation on `Fin 0` has $r$-major index `0`. -/
@[grind =]
theorem rMajorIndex_zero (σ : Perm (Fin 0)) (r : ℕ) : σ.rMajorIndex r = 0 := by
  simp

variable (n) in
/-- The identity permutation on `Fin n` has $r$-major index `0`. -/
@[simp, grind =]
theorem rMajorIndex_perm_one (r : ℕ) : (1 : Perm (Fin n)).rMajorIndex r = 0 := by
  have hdes : (1 : Perm (Fin n)).rDescentSet r = ∅ := by
    ext i
    simp only [mem_rDescentSet_iff, isRDescentAt_iff, Perm.one_apply, Finset.notMem_empty,
      iff_false, not_exists]
    intro _ hle
    omega
  have hinv : (1 : Perm (Fin n)).rInversions r = ∅ := by
    ext ⟨i, j⟩
    simp only [mem_rInversions_iff, Perm.one_apply, Finset.notMem_empty, iff_false, not_and]
    intro hij hji
    exact absurd hij (asymm hji)
  rw [rMajorIndex_def, hdes, hinv]
  simp

end RMajorIndex

/-! ### Equidistribution of permutation statistics and Euler--Mahonian classes -/

section Equidistribution

/-- Two statistics `st₁, st₂ : Perm (Fin n) → α` are equidistributed on `Perm (Fin n)` when all
fibers have identical `Nat.card`. -/
def IsStatEquidistributedOn (n : ℕ) {α : Type*} (st₁ st₂ : Perm (Fin n) → α) : Prop :=
  ∀ a : α, Nat.card {σ : Perm (Fin n) // st₁ σ = a} = Nat.card {σ : Perm (Fin n) // st₂ σ = a}

/-- Definitional expansion of `IsStatEquidistributedOn`. -/
lemma isStatEquidistributedOn_def (n : ℕ) {α : Type*} (st₁ st₂ : Perm (Fin n) → α) :
    IsStatEquidistributedOn n st₁ st₂ ↔
      ∀ a : α,
        Nat.card {σ : Perm (Fin n) // st₁ σ = a} = Nat.card {σ : Perm (Fin n) // st₂ σ = a} :=
  Iff.rfl

/-- Reflexivity of fixed-degree equidistribution `IsStatEquidistributedOn`. -/
@[refl]
theorem IsStatEquidistributedOn.refl (n : ℕ) {α : Type*} (st : Perm (Fin n) → α) :
    IsStatEquidistributedOn n st st := fun _ ↦ rfl

/-- Symmetry of fixed-degree equidistribution `IsStatEquidistributedOn`. -/
@[symm]
theorem IsStatEquidistributedOn.symm {n : ℕ} {α : Type*} {st₁ st₂ : Perm (Fin n) → α}
    (h : IsStatEquidistributedOn n st₁ st₂) : IsStatEquidistributedOn n st₂ st₁ :=
  fun a ↦ (h a).symm

/-- Transitivity of fixed-degree equidistribution `IsStatEquidistributedOn`. -/
@[trans]
theorem IsStatEquidistributedOn.trans {n : ℕ} {α : Type*} {st₁ st₂ st₃ : Perm (Fin n) → α}
    (h₁₂ : IsStatEquidistributedOn n st₁ st₂) (h₂₃ : IsStatEquidistributedOn n st₂ st₃) :
    IsStatEquidistributedOn n st₁ st₃ :=
  fun a ↦ (h₁₂ a).trans (h₂₃ a)

/-- When `α` has decidable equality, `IsStatEquidistributedOn n st₁ st₂` is equivalent to
equality of `Finset.filter` cardinalities on every fiber. -/
theorem isStatEquidistributedOn_iff_card_filter (n : ℕ) {α : Type*} [DecidableEq α]
    (st₁ st₂ : Perm (Fin n) → α) :
    IsStatEquidistributedOn n st₁ st₂ ↔
      ∀ a : α,
        (Finset.univ.filter fun σ : Perm (Fin n) ↦ st₁ σ = a).card =
          (Finset.univ.filter fun σ : Perm (Fin n) ↦ st₂ σ = a).card := by
  refine forall_congr' fun a ↦ ?_
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]

/-- A bijection `e : Perm (Fin n) ≃ Perm (Fin n)` intertwining `st₁` and `st₂` witnesses
`IsStatEquidistributedOn`. -/
theorem isStatEquidistributedOn_of_equiv {n : ℕ} {α : Type*} {st₁ st₂ : Perm (Fin n) → α}
    (e : Perm (Fin n) ≃ Perm (Fin n)) (he : ∀ σ : Perm (Fin n), st₂ (e σ) = st₁ σ) :
    IsStatEquidistributedOn n st₁ st₂ := fun a ↦
  Nat.card_congr
    { toFun := fun x ↦ ⟨e x.val, (he x.val).trans x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val, by
        have h1 := he (e.symm y.val)
        rw [e.apply_symm_apply] at h1
        exact h1.symm.trans y.property⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }

/-- Post-composition preserves fixed-degree equidistribution `IsStatEquidistributedOn`. -/
theorem IsStatEquidistributedOn.comp {n : ℕ} {α β : Type*} {st₁ st₂ : Perm (Fin n) → α}
    (f : α → β) (h : IsStatEquidistributedOn n st₁ st₂) :
    IsStatEquidistributedOn n (fun σ ↦ f (st₁ σ)) (fun σ ↦ f (st₂ σ)) := fun b ↦ by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  let F : (Perm (Fin n) → α) → Finset (Perm (Fin n)) := fun st ↦
    Finset.univ.filter fun σ : Perm (Fin n) ↦ f (st σ) = b
  let A : Finset α := ((F st₁).image st₁ ∪ (F st₂).image st₂).filter fun a ↦ f a = b
  have hS : (F st₁).card = ∑ a ∈ A, ((F st₁).filter fun σ ↦ st₁ σ = a).card := by
    refine Finset.card_eq_sum_card_fiberwise fun σ hσ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem st₁ hσ), (Finset.mem_filter.mp hσ).2⟩
  have hT : (F st₂).card = ∑ a ∈ A, ((F st₂).filter fun σ ↦ st₂ σ = a).card := by
    refine Finset.card_eq_sum_card_fiberwise fun σ hσ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem st₂ hσ), (Finset.mem_filter.mp hσ).2⟩
  have hfib (st : Perm (Fin n) → α) (a : α) (hfa : f a = b) :
      (F st).filter (fun σ ↦ st σ = a) =
        Finset.univ.filter (fun σ : Perm (Fin n) ↦ st σ = a) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, F]
    exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨ha.symm ▸ hfa, ha⟩⟩
  change (F st₁).card = (F st₂).card
  rw [hS, hT]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hfa : f a = b := (Finset.mem_filter.mp ha).2
  rw [hfib st₁ a hfa, hfib st₂ a hfa, ← Fintype.card_subtype, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact h a

/-- Equality of `ℕ`-valued generating sums over `Perm (Fin n)` suffices for
`IsStatEquidistributedOn`. -/
theorem isStatEquidistributedOn_of_sum_eq_nat {n : ℕ} {α : Type*}
    {st₁ st₂ : Perm (Fin n) → α}
    (hsum : ∀ f : α → ℕ, (∑ σ : Perm (Fin n), f (st₁ σ)) = ∑ σ : Perm (Fin n), f (st₂ σ)) :
    IsStatEquidistributedOn n st₁ st₂ := fun a ↦ by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  simpa only [Finset.sum_boole, Nat.cast_id] using hsum (fun x ↦ if x = a then 1 else 0)

/-- Equivalence between `IsStatEquidistributedOn` and generating-sum equality over all
`AddCommMonoid`s `M`. -/
theorem isStatEquidistributedOn_iff_sum_eq (n : ℕ) {α : Type*} (st₁ st₂ : Perm (Fin n) → α) :
    IsStatEquidistributedOn n st₁ st₂ ↔
      ∀ {M : Type*} [AddCommMonoid M] (f : α → M),
        (∑ σ : Perm (Fin n), f (st₁ σ)) = ∑ σ : Perm (Fin n), f (st₂ σ) := by
  classical
  constructor
  · intro h M _ f
    let S : Finset α := Finset.univ.image st₁ ∪ Finset.univ.image st₂
    have hsum (st : Perm (Fin n) → α) (hst : st = st₁ ∨ st = st₂) :
        (∑ σ : Perm (Fin n), f (st σ)) =
          ∑ a ∈ S, (Finset.univ.filter fun σ : Perm (Fin n) ↦ st σ = a).card • f a := by
      have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Perm (Fin n))))
        (t := S) (g := st) (f := fun σ ↦ f (st σ)) fun σ _ ↦ by
          rcases hst with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [← hpart]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      calc
        (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ st σ = a), f (st σ))
            = ∑ _σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ st σ = a), f a :=
          Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
        _ = (Finset.univ.filter fun σ : Perm (Fin n) ↦ st σ = a).card • f a :=
          Finset.sum_const _
    rw [hsum st₁ (Or.inl rfl), hsum st₂ (Or.inr rfl)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcard := (isStatEquidistributedOn_iff_card_filter n st₁ st₂).mp h a
    rw [hcard]
  · intro hsum
    refine isStatEquidistributedOn_of_sum_eq_nat fun f ↦ ?_
    let downHom : ULift ℕ →+ ℕ :=
      { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    simpa only [map_sum, downHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using
      congrArg downHom (hsum (M := ULift ℕ) fun x ↦ ULift.up (f x))

/-- Two families of statistics `st₁, st₂ : ∀ n, Perm (Fin n) → α n` are equidistributed when they
are equidistributed on `Perm (Fin n)` for every degree `n : ℕ`. -/
def IsStatEquidistributed {α : ℕ → Type*} (st₁ st₂ : ∀ n, Perm (Fin n) → α n) : Prop :=
  ∀ n : ℕ, IsStatEquidistributedOn n (st₁ n) (st₂ n)

/-- Definitional expansion of `IsStatEquidistributed`. -/
lemma isStatEquidistributed_def {α : ℕ → Type*} (st₁ st₂ : ∀ n, Perm (Fin n) → α n) :
    IsStatEquidistributed st₁ st₂ ↔ ∀ n : ℕ, IsStatEquidistributedOn n (st₁ n) (st₂ n) :=
  Iff.rfl

/-- Reflexivity of global equidistribution `IsStatEquidistributed`. -/
@[refl]
theorem IsStatEquidistributed.refl {α : ℕ → Type*} (st : ∀ n, Perm (Fin n) → α n) :
    IsStatEquidistributed st st :=
  fun n ↦ IsStatEquidistributedOn.refl n (st n)

/-- Symmetry of global equidistribution `IsStatEquidistributed`. -/
@[symm]
theorem IsStatEquidistributed.symm {α : ℕ → Type*} {st₁ st₂ : ∀ n, Perm (Fin n) → α n}
    (h : IsStatEquidistributed st₁ st₂) : IsStatEquidistributed st₂ st₁ :=
  fun n ↦ (h n).symm

/-- Transitivity of global equidistribution `IsStatEquidistributed`. -/
@[trans]
theorem IsStatEquidistributed.trans {α : ℕ → Type*} {st₁ st₂ st₃ : ∀ n, Perm (Fin n) → α n}
    (h₁₂ : IsStatEquidistributed st₁ st₂) (h₂₃ : IsStatEquidistributed st₂ st₃) :
    IsStatEquidistributed st₁ st₃ :=
  fun n ↦ (h₁₂ n).trans (h₂₃ n)

/-- When `α n` has decidable equality for every `n`, `IsStatEquidistributed` is equivalent to
fiberwise `Finset.filter` cardinality equality in every degree `n`. -/
theorem isStatEquidistributed_iff_card_filter {α : ℕ → Type*} [∀ n, DecidableEq (α n)]
    (st₁ st₂ : ∀ n, Perm (Fin n) → α n) :
    IsStatEquidistributed st₁ st₂ ↔
      ∀ (n : ℕ) (a : α n),
        (Finset.univ.filter fun σ : Perm (Fin n) ↦ st₁ n σ = a).card =
          (Finset.univ.filter fun σ : Perm (Fin n) ↦ st₂ n σ = a).card :=
  forall_congr' fun n ↦ isStatEquidistributedOn_iff_card_filter n (st₁ n) (st₂ n)

/-- A family of bijections `e n : Perm (Fin n) ≃ Perm (Fin n)` intertwining `st₁` and `st₂`
witnesses `IsStatEquidistributed`. -/
theorem isStatEquidistributed_of_equiv {α : ℕ → Type*} {st₁ st₂ : ∀ n, Perm (Fin n) → α n}
    (e : ∀ n : ℕ, Perm (Fin n) ≃ Perm (Fin n))
    (he : ∀ (n : ℕ) (σ : Perm (Fin n)), st₂ n (e n σ) = st₁ n σ) :
    IsStatEquidistributed st₁ st₂ :=
  fun n ↦ isStatEquidistributedOn_of_equiv (e n) (he n)

/-- Post-composition preserves global equidistribution `IsStatEquidistributed`. -/
theorem IsStatEquidistributed.comp {α β : ℕ → Type*} {st₁ st₂ : ∀ n, Perm (Fin n) → α n}
    (f : ∀ n, α n → β n) (h : IsStatEquidistributed st₁ st₂) :
    IsStatEquidistributed (fun n σ ↦ f n (st₁ n σ)) (fun n σ ↦ f n (st₂ n σ)) :=
  fun n ↦ (h n).comp (f n)

/-- Generating-sum equality over any `AddCommMonoid` from `IsStatEquidistributed`. -/
theorem IsStatEquidistributed.sum_eq {α : ℕ → Type*} {M : Type*} [AddCommMonoid M]
    {st₁ st₂ : ∀ n, Perm (Fin n) → α n} (h : IsStatEquidistributed st₁ st₂) (n : ℕ)
    (f : α n → M) :
    (∑ σ : Perm (Fin n), f (st₁ n σ)) = ∑ σ : Perm (Fin n), f (st₂ n σ) :=
  (isStatEquidistributedOn_iff_sum_eq n (st₁ n) (st₂ n)).mp (h n) f

/-- A natural-valued permutation statistic `st` is *Eulerian* if it is equidistributed with
`descentCount` over `Perm (Fin n)` for every `n : ℕ`. -/
def IsEulerian (st : ∀ n, Perm (Fin n) → ℕ) : Prop :=
  IsStatEquidistributed st (fun _ σ ↦ σ.descentCount)

/-- Definitional expansion of `IsEulerian`. -/
lemma isEulerian_def (st : ∀ n, Perm (Fin n) → ℕ) :
    IsEulerian st ↔ IsStatEquidistributed st (fun _ σ ↦ σ.descentCount) :=
  Iff.rfl

/-- `descentCount` is Eulerian. -/
theorem descentCount_isEulerian : IsEulerian (fun _ σ ↦ σ.descentCount) :=
  IsStatEquidistributed.refl _

/-- `excedanceCount` is Eulerian (by MacMahon's equidistribution theorem from `Excedance`). -/
theorem excedanceCount_isEulerian : IsEulerian (fun _ σ ↦ σ.excedanceCount) :=
  (isStatEquidistributed_iff_card_filter _ _).mpr fun n k ↦
    card_filter_excedanceCount_eq_card_filter_descentCount n k

/-- A natural-valued permutation statistic `st` is *Mahonian* if it is equidistributed with
`inversionsSet.card` over `Perm (Fin n)` for every `n : ℕ`. -/
def IsMahonian (st : ∀ n, Perm (Fin n) → ℕ) : Prop :=
  IsStatEquidistributed st (fun _ σ ↦ σ.inversionsSet.card)

/-- Definitional expansion of `IsMahonian`. -/
lemma isMahonian_def (st : ∀ n, Perm (Fin n) → ℕ) :
    IsMahonian st ↔ IsStatEquidistributed st (fun _ σ ↦ σ.inversionsSet.card) :=
  Iff.rfl

/-- `inversionsSet.card` is Mahonian. -/
theorem card_inversionsSet_isMahonian : IsMahonian (fun _ σ ↦ σ.inversionsSet.card) :=
  IsStatEquidistributed.refl _

/-- Polynomial-generating characterization of Mahonian statistics: `st` is Mahonian iff
$\sum_{\sigma \in \mathfrak{S}_n} X^{\mathrm{st}(\sigma)} = [n]_X!$ in `Polynomial ℤ` for every
`n : ℕ`. -/
theorem isMahonian_iff_sum_pow_eq_qFactorial (st : ∀ n, Perm (Fin n) → ℕ) :
    IsMahonian st ↔
      ∀ n : ℕ, (∑ σ : Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^ st n σ) =
        QAnalogue.qFactorial (Polynomial.X : Polynomial ℤ) n := by
  rw [isMahonian_def, isStatEquidistributed_iff_card_filter]
  constructor
  · intro h n
    have hsum :
        (∑ σ : Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^ st n σ) =
          ∑ σ : Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^ σ.inversionsSet.card :=
      ((isStatEquidistributed_iff_card_filter _ _).mpr h).sum_eq n
        (fun k ↦ (Polynomial.X : Polynomial ℤ) ^ k)
    exact hsum.trans (sum_pow_card_inversionsSet_eq_qFactorial (Polynomial.X : Polynomial ℤ) n)
  · intro h n k
    have hpoly :
        (∑ σ : Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^ st n σ) =
          ∑ σ : Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^ σ.inversionsSet.card :=
      (h n).trans (sum_pow_card_inversionsSet_eq_qFactorial (Polynomial.X : Polynomial ℤ) n).symm
    have hcoeff := congrArg (Polynomial.lcoeff ℤ k) hpoly
    simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, Finset.sum_boole,
      Nat.cast_inj] at hcoeff
    simpa only [eq_comm] using hcoeff

/-- A pair of natural-valued permutation statistics `st` is *Euler--Mahonian* if it is
equidistributed with `(descentCount, majorIndex)` over `Perm (Fin n)` for every `n : ℕ`. -/
def IsEulerMahonian (st : ∀ n, Perm (Fin n) → ℕ × ℕ) : Prop :=
  IsStatEquidistributed st (fun _ σ ↦ (σ.descentCount, σ.majorIndex))

/-- Definitional expansion of `IsEulerMahonian`. -/
lemma isEulerMahonian_def (st : ∀ n, Perm (Fin n) → ℕ × ℕ) :
    IsEulerMahonian st ↔ IsStatEquidistributed st (fun _ σ ↦ (σ.descentCount, σ.majorIndex)) :=
  Iff.rfl

/-- `(descentCount, majorIndex)` is Euler--Mahonian. -/
theorem descentCount_majorIndex_isEulerMahonian :
    IsEulerMahonian (fun _ σ ↦ (σ.descentCount, σ.majorIndex)) :=
  IsStatEquidistributed.refl _

/-- The first component of any Euler--Mahonian pair is Eulerian. -/
theorem IsEulerMahonian.fst_isEulerian {st : ∀ n, Perm (Fin n) → ℕ × ℕ}
    (h : IsEulerMahonian st) : IsEulerian (fun n σ ↦ (st n σ).1) := by
  rw [isEulerian_def]
  exact IsStatEquidistributed.comp (fun _ p ↦ p.1) h

/-- A natural-valued permutation statistic `st` is *$r$-Eulerian* if it is equidistributed with
`rDescentCount r` over `Perm (Fin n)` for every `n : ℕ`. -/
def IsREulerian (r : ℕ) (st : ∀ n, Perm (Fin n) → ℕ) : Prop :=
  IsStatEquidistributed st (fun _ σ ↦ σ.rDescentCount r)

/-- Definitional expansion of `IsREulerian`. -/
lemma isREulerian_def (r : ℕ) (st : ∀ n, Perm (Fin n) → ℕ) :
    IsREulerian r st ↔ IsStatEquidistributed st (fun _ σ ↦ σ.rDescentCount r) :=
  Iff.rfl

/-- `rDescentCount r` is $r$-Eulerian. -/
theorem rDescentCount_isREulerian (r : ℕ) : IsREulerian r (fun _ σ ↦ σ.rDescentCount r) :=
  IsStatEquidistributed.refl _

/-- At `r = 1`, `IsREulerian 1` reduces to `IsEulerian`. -/
@[simp]
theorem isREulerian_one_iff (st : ∀ n, Perm (Fin n) → ℕ) : IsREulerian 1 st ↔ IsEulerian st := by
  simp only [isREulerian_def, isEulerian_def, rDescentCount_one]

/-- A pair of natural-valued permutation statistics `st` is *$r$-Euler--Mahonian* if it is
equidistributed with `(rDescentCount r, rMajorIndex r)` over `Perm (Fin n)` for every `n : ℕ`. -/
def IsREulerMahonian (r : ℕ) (st : ∀ n, Perm (Fin n) → ℕ × ℕ) : Prop :=
  IsStatEquidistributed st (fun _ σ ↦ (σ.rDescentCount r, σ.rMajorIndex r))

/-- Definitional expansion of `IsREulerMahonian`. -/
lemma isREulerMahonian_def (r : ℕ) (st : ∀ n, Perm (Fin n) → ℕ × ℕ) :
    IsREulerMahonian r st ↔
      IsStatEquidistributed st (fun _ σ ↦ (σ.rDescentCount r, σ.rMajorIndex r)) :=
  Iff.rfl

/-- `(rDescentCount r, rMajorIndex r)` is $r$-Euler--Mahonian. -/
theorem rDescentCount_rMajorIndex_isREulerMahonian (r : ℕ) :
    IsREulerMahonian r (fun _ σ ↦ (σ.rDescentCount r, σ.rMajorIndex r)) :=
  IsStatEquidistributed.refl _

/-- At `r = 1`, `IsREulerMahonian 1` reduces to `IsEulerMahonian`. -/
@[simp]
theorem isREulerMahonian_one_iff (st : ∀ n, Perm (Fin n) → ℕ × ℕ) :
    IsREulerMahonian 1 st ↔ IsEulerMahonian st := by
  simp only [isREulerMahonian_def, isEulerMahonian_def, rDescentCount_one, rMajorIndex_one]

/-- The first component of any $r$-Euler--Mahonian pair is $r$-Eulerian. -/
theorem IsREulerMahonian.fst_isREulerian {r : ℕ} {st : ∀ n, Perm (Fin n) → ℕ × ℕ}
    (h : IsREulerMahonian r st) : IsREulerian r (fun n σ ↦ (st n σ).1) := by
  rw [isREulerian_def]
  exact IsStatEquidistributed.comp (fun _ p ↦ p.1) h

/-- The second component of any $r$-Euler--Mahonian pair is equidistributed with `rMajorIndex r`.
-/
theorem IsREulerMahonian.snd_equidistributed_rMajorIndex {r : ℕ}
    {st : ∀ n, Perm (Fin n) → ℕ × ℕ} (h : IsREulerMahonian r st) :
    IsStatEquidistributed (fun n σ ↦ (st n σ).2) (fun _ σ ↦ σ.rMajorIndex r) :=
  IsStatEquidistributed.comp (fun _ p ↦ p.2) h

end Equidistribution

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-vacuity and interpolation witnesses for `inversionsSet.card`, `rDescentCount`,
`rExcedanceCount`, and `rMajorIndex` on `Fin 3` and `Fin 4`. -/
theorem rGapStatistics_witness :
    (Fin.revPerm : Perm (Fin 3)).inversionsSet.card = 3 ∧
      (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2).rDescentCount 2 = 1 ∧
      (Equiv.swap (0 : Fin 3) 2).rExcedanceCount 2 = 1 ∧
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3).rMajorIndex 1 = 2 ∧
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3).rMajorIndex 2 = 3 ∧
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3).rMajorIndex 4 = 4 := by
  simp only [card_inversionsSet_eq_card_filter, rMajorIndex_def, rInversions_eq_filter]
  decide

/-- Non-tautology witness showing `inversionsSet.card` and `descentCount` are not equidistributed
on `Perm (Fin 3)`. -/
theorem not_isStatEquidistributedOn_card_inversionsSet_descentCount_three :
    ¬ IsStatEquidistributedOn 3 (fun σ : Perm (Fin 3) ↦ σ.inversionsSet.card)
      (fun σ : Perm (Fin 3) ↦ σ.descentCount) := by
  rw [isStatEquidistributedOn_iff_card_filter]
  intro h
  have h3 := h 3
  have hrev : (Fin.revPerm : Perm (Fin 3)).inversionsSet.card = 3 := by
    rw [card_inversionsSet_eq_card_filter]
    decide
  have hpos :
      0 < (Finset.univ.filter fun σ : Perm (Fin 3) ↦ σ.inversionsSet.card = 3).card :=
    Finset.card_pos.mpr ⟨Fin.revPerm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev⟩⟩
  have hzero : (Finset.univ.filter fun σ : Perm (Fin 3) ↦ σ.descentCount = 3).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ hdes
    have hle := σ.descentCount_le_pred
    omega
  omega

end Witnesses

end Equiv.Perm
