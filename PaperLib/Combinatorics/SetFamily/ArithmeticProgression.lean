module

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SetFamily.Intersecting

/-!
# Arithmetic Progressions in Set Families and the Simonovits–Sós Conjecture

Develops finite arithmetic progressions on `ℕ` and `Fin n`, the order-isomorphic bridge between
subsets of `Finset.Icc 1 n` and `Finset (Fin n)`, uniqueness and projection maps for progressions
of length `k ≥ 4` and `k = 4`, `k`-AP-intersecting and cross-`k`-AP-intersecting families under
the uniform cube measure, extremal densities, and the canonical open Simonovits–Sós Conjecture.

## Main declarations

- `Finset.arithProg`, `Finset.arithProg_def`, `Finset.mem_arithProg`, `Finset.card_arithProg`,
  `Finset.arithProg_subset_Icc`, `Finset.arithProg_mono_length`, `Finset.arithProgs`,
  `Finset.arithProgs_def`, `Finset.mem_arithProgs`, `Finset.card_mem_arithProgs`,
  `Finset.subset_Icc_of_mem_arithProgs`, `Finset.arithProgFin`, `Finset.arithProgFin_def`,
  `Finset.mem_arithProgFin`, `Finset.card_arithProgFin`, `Finset.arithProgsFin`,
  `Finset.arithProgsFin_def`, `Finset.mem_arithProgsFin`, `Finset.card_mem_arithProgsFin`.
- `Finset.finSubsetOfIccOne`, `Finset.iccOneOfFinSubset`, `Finset.powersetIccOneEquivFin`,
  `Finset.image_finSubsetOfIccOne_arithProgs`, `Finset.image_iccOneOfFinSubset_arithProgsFin`,
  `Finset.card_arithProgsFin_eq_card_arithProgs`.
- `Finset.arithProgFin_injOn`, `Finset.firstFourAP`, `Finset.firstFourAP_mem_arithProgsFin`,
  `Finset.firstFourAP_subset`, `Finset.firstFourAP_injOn`, `Finset.firstPairAP`,
  `Finset.lastPairAP`, `Finset.firstPairAP_lt`, `Finset.lastPairAP_lt`,
  `Finset.lastPairAP_snd_eq_max'`, `Finset.firstPairAP_snd_lt_lastPairAP_fst`,
  `Finset.firstPairAP_injOn`, `Finset.lastPairAP_injOn`, `Finset.eq_of_mem_arithProgsFin_four`.
- `Finset.uniformCubeMeasure`, `Finset.uniformCubeMeasure_eq_pBiasedMeasure_half`,
  `Set.IsAPIntersecting`, `Set.IsCrossAPIntersecting`, `Set.IsAPIntersectingIcc`,
  `Set.IsCrossAPIntersectingIcc`, `Set.IsCrossAPIntersecting.upperClosure`,
  `Finset.isLowerSet_image_compl_iff`, `Finset.uniformCubeMeasure_image_compl`,
  `Finset.exists_arithProgsFin_subset_inter_iff_sdiff_compl`.
- `Finset.apIntersectingMaxDensity`, `Finset.exists_eq_apIntersectingMaxDensity`,
  `Finset.apIntersectingMaxDensity_mono`, `Finset.apIntersectingLimitDensity`,
  `Finset.tendsto_apIntersectingMaxDensity`, `Finset.apIntersectingMaxDensity_le_half`,
  `Finset.crossAPIntersectingMaxDensity`, `Finset.exists_eq_crossAPIntersectingMaxDensity`,
  `Finset.crossAPIntersectingSupDensity`,
  `Finset.apIntersectingMaxDensity_sq_le_crossAPIntersectingMaxDensity`,
  `Finset.apIntersectingLimitDensity_le_sqrt_crossAPIntersectingSupDensity`,
  `Finset.pow_neg_le_apIntersectingLimitDensity`.
- `Finset.SimonovitsSosConjecture`, `Finset.simonovitsSosConjecture_def`,
  `Finset.simonovitsSosConjecture_iff`, `Finset.simonovitsSosConjecture_iff_icc`,
  `Finset.simonovitsSosConjecture_iff_apIntersectingLimitDensity_eq`,
  `Finset.simonovitsSos_three`, `Finset.isAPIntersecting_singleton_univ`,
  `Finset.exists_isAPIntersecting_three_card_eq_pow`,
  `Finset.exists_isAPIntersecting_two_fin_four_sharp`,
  `Finset.exists_not_isAPIntersecting_three_fin_three`.

## References

* Andrey Kupavskii, Fedor Noskov, Georgy Sokolov, Nikolai Terekhov, *Families that intersect in
  an arithmetic progression*, arXiv:2610.26243 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

/-! ### 1. Finite arithmetic progressions on `ℕ` and `Fin n` -/

section ArithProg

/-- The `k`-term arithmetic progression `{a, a + d, ..., a + (k - 1) * d}` in `ℕ`. -/
def arithProg (a d k : ℕ) : Finset ℕ := (Finset.range k).image (fun t ↦ a + t * d)

/-- Definitional unfolding of `Finset.arithProg`. -/
theorem arithProg_def (a d k : ℕ) :
    arithProg a d k = (Finset.range k).image (fun t ↦ a + t * d) := rfl

/-- Membership characterization for `Finset.arithProg`. -/
@[simp, grind =] theorem mem_arithProg {a d k x : ℕ} :
    x ∈ arithProg a d k ↔ ∃ t < k, x = a + t * d := by
  simp only [arithProg_def, mem_image, mem_range]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩⟩

/-- A zero-length arithmetic progression is empty. -/
@[simp] theorem arithProg_zero (a d : ℕ) : arithProg a d 0 = ∅ := by simp [arithProg_def]

/-- A length-one arithmetic progression is `{a}`. -/
@[simp] theorem arithProg_one (a d : ℕ) : arithProg a d 1 = {a} := by ext; simp

/-- A nonconstant `k`-term arithmetic progression (`0 < d`) has cardinality `k`. -/
theorem card_arithProg {a d k : ℕ} (hd : 0 < d) : #(arithProg a d k) = k := by
  rw [arithProg_def, card_image_of_injective _ fun _ _ h ↦
    Nat.mul_right_cancel hd (Nat.add_left_cancel h), card_range]

/-- Every `arithProg a d k` with `b ≤ a` and `a + (k - 1) * d ≤ c` lies in `Icc b c`. -/
theorem arithProg_subset_Icc {a d k b c : ℕ} (hb : b ≤ a) (hc : a + (k - 1) * d ≤ c) :
    arithProg a d k ⊆ Icc b c := fun _ hx ↦ by
  rcases mem_arithProg.mp hx with ⟨t, ht, rfl⟩
  have hle := Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : t ≤ k - 1)) a
  exact mem_Icc.mpr ⟨hb.trans (Nat.le_add_right a _), hle.trans hc⟩

/-- Arithmetic progressions are monotone in their length parameter `k`. -/
theorem arithProg_mono_length {a d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    arithProg a d k₁ ⊆ arithProg a d k₂ := image_subset_image (range_mono hk)

/-- The finite set of all nonconstant `k`-APs contained in `Icc 1 n` (`∅` when `k = 0`). -/
def arithProgs (n k : ℕ) : Finset (Finset ℕ) :=
  if k = 0 then ∅
  else ((Icc 1 n ×ˢ Icc 1 n).filter (fun p ↦ p.1 + (k - 1) * p.2 ≤ n)).image
    (fun p ↦ arithProg p.1 p.2 k)

/-- Definitional unfolding of `Finset.arithProgs`. -/
theorem arithProgs_def (n k : ℕ) : arithProgs n k = if k = 0 then ∅ else
    ((Icc 1 n ×ˢ Icc 1 n).filter (fun p ↦ p.1 + (k - 1) * p.2 ≤ n)).image
      (fun p ↦ arithProg p.1 p.2 k) := rfl

/-- There are no `0`-term progressions in `arithProgs n 0`. -/
@[simp] theorem arithProgs_zero (n : ℕ) : arithProgs n 0 = ∅ := by simp [arithProgs_def]

/-- Membership characterization for `Finset.arithProgs`. -/
@[simp, grind =] theorem mem_arithProgs {n k : ℕ} {Q : Finset ℕ} :
    Q ∈ arithProgs n k ↔
      1 ≤ k ∧ ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + (k - 1) * d ≤ n ∧ Q = arithProg a d k := by
  rw [arithProgs_def]; split_ifs with hk
  · subst hk; simp
  · simp only [mem_image, mem_filter, mem_product, mem_Icc, Prod.exists, and_assoc]
    refine ⟨fun ⟨a, d, ha, _, hd, _, hle, hQ⟩ ↦ ⟨by omega, a, d, ha, hd, hle, hQ.symm⟩, ?_⟩
    rintro ⟨_, a, d, ha, hd, hle, rfl⟩
    by_cases hk1 : k = 1
    · subst hk1; simp only [Nat.sub_self, zero_mul, add_zero] at hle ⊢
      exact ⟨a, 1, ha, hle, le_rfl, ha.trans hle, hle, by simp⟩
    · have h1 : 1 ≤ k - 1 := by omega
      exact ⟨a, d, ha, by omega, hd, (Nat.le_mul_of_pos_left d h1).trans (by omega), hle, rfl⟩

/-- Every progression in `arithProgs n k` has cardinality `k`. -/
theorem card_mem_arithProgs {n k : ℕ} {Q : Finset ℕ} (hQ : Q ∈ arithProgs n k) : #Q = k := by
  rcases mem_arithProgs.mp hQ with ⟨_, _, _, _, hd, _, rfl⟩; exact card_arithProg hd

/-- Every progression in `arithProgs n k` is a subset of `Icc 1 n`. -/
theorem subset_Icc_of_mem_arithProgs {n k : ℕ} {Q : Finset ℕ} (hQ : Q ∈ arithProgs n k) :
    Q ⊆ Icc 1 n := by
  rcases mem_arithProgs.mp hQ with ⟨_, _, _, ha, _, han, rfl⟩; exact arithProg_subset_Icc ha han

/-- The `k`-term arithmetic progression `{⟨a, _⟩, ..., ⟨a + (k - 1) * d, _⟩}` inside `Fin n`. -/
def arithProgFin (n a d k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ ∃ t < k, i.val = a + t * d)

/-- Definitional unfolding of `Finset.arithProgFin`. -/
theorem arithProgFin_def (n a d k : ℕ) :
    arithProgFin n a d k = Finset.univ.filter (fun i : Fin n ↦ ∃ t < k, i.val = a + t * d) := rfl

/-- Membership characterization for `Finset.arithProgFin`. -/
@[simp, grind =] theorem mem_arithProgFin {n a d k : ℕ} {i : Fin n} :
    i ∈ arithProgFin n a d k ↔ ∃ t < k, i.val = a + t * d := by simp [arithProgFin_def]

/-- A zero-length progression in `Fin n` is empty. -/
@[simp] theorem arithProgFin_zero (n a d : ℕ) : arithProgFin n a d 0 = ∅ := by ext; simp

/-- A length-one progression in `Fin n` is `{⟨a, ha⟩}` when `a < n`. -/
@[simp] theorem arithProgFin_one {n a : ℕ} (d : ℕ) (ha : a < n) :
    arithProgFin n a d 1 = {⟨a, ha⟩} := by ext; simp [Fin.ext_iff]

/-- Every nonconstant `k`-AP fitting inside `Fin n` has cardinality `k`. -/
theorem card_arithProgFin {n a d k : ℕ} (hd : 0 < d) (han : a + (k - 1) * d < n) :
    #(arithProgFin n a d k) = k := by
  cases k with
  | zero => simp
  | succ k' =>
    let f : Fin (k' + 1) → Fin n := fun t ↦ ⟨a + t.val * d, lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_of_lt_succ t.isLt)) a)
      (by simpa using han)⟩
    have heq : arithProgFin n a d (k' + 1) = Finset.univ.image f := by
      ext i; simp only [mem_arithProgFin, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨t, ht, hit⟩ ↦ ⟨⟨t, ht⟩, Fin.ext hit.symm⟩,
        fun ⟨t, hti⟩ ↦ ⟨t.val, t.isLt, congrArg Fin.val hti.symm⟩⟩
    rw [heq, card_image_of_injective _ fun t₁ t₂ h ↦ Fin.ext
      (Nat.mul_right_cancel hd (Nat.add_left_cancel (congrArg Fin.val h))),
      card_univ, Fintype.card_fin]

/-- Arithmetic progressions in `Fin n` are monotone in `k`. -/
theorem arithProgFin_mono_length {n a d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    arithProgFin n a d k₁ ⊆ arithProgFin n a d k₂ := fun _ hi ↦ by
  rcases mem_arithProgFin.mp hi with ⟨t, ht, hit⟩
  exact mem_arithProgFin.mpr ⟨t, lt_of_lt_of_le ht hk, hit⟩

/-- The finite set of all nonconstant `k`-APs inside `Fin n` (`∅` when `k = 0`). -/
def arithProgsFin (n k : ℕ) : Finset (Finset (Fin n)) :=
  if k = 0 then ∅
  else ((range n ×ˢ Icc 1 n).filter (fun p ↦ p.1 + (k - 1) * p.2 < n)).image
    (fun p ↦ arithProgFin n p.1 p.2 k)

/-- Definitional unfolding of `Finset.arithProgsFin`. -/
theorem arithProgsFin_def (n k : ℕ) : arithProgsFin n k = if k = 0 then ∅ else
    ((range n ×ˢ Icc 1 n).filter (fun p ↦ p.1 + (k - 1) * p.2 < n)).image
      (fun p ↦ arithProgFin n p.1 p.2 k) := rfl

/-- There are no `0`-term progressions in `arithProgsFin n 0`. -/
@[simp] theorem arithProgsFin_zero (n : ℕ) : arithProgsFin n 0 = ∅ := by simp [arithProgsFin_def]

/-- Membership characterization for `Finset.arithProgsFin`. -/
@[simp, grind =] theorem mem_arithProgsFin {n k : ℕ} {Q : Finset (Fin n)} :
    Q ∈ arithProgsFin n k ↔
      1 ≤ k ∧ ∃ a d : ℕ, 1 ≤ d ∧ a + (k - 1) * d < n ∧ Q = arithProgFin n a d k := by
  rw [arithProgsFin_def]; split_ifs with hk
  · subst hk; simp
  · simp only [mem_image, mem_filter, mem_product, mem_range, mem_Icc, Prod.exists, and_assoc]
    refine ⟨fun ⟨a, d, _, hd, _, hlt, hQ⟩ ↦ ⟨by omega, a, d, hd, hlt, hQ.symm⟩, ?_⟩
    rintro ⟨_, a, d, hd, hlt, rfl⟩
    by_cases hk1 : k = 1
    · subst hk1; simp only [Nat.sub_self, zero_mul, add_zero] at hlt ⊢
      exact ⟨a, 1, hlt, le_rfl, by omega, hlt,
        by rw [arithProgFin_one d hlt, arithProgFin_one 1 hlt]⟩
    · have h1 : 1 ≤ k - 1 := by omega
      exact ⟨a, d, by omega, hd, (Nat.le_mul_of_pos_left d h1).trans (by omega), hlt, rfl⟩

/-- Every progression in `arithProgsFin n k` has cardinality `k`. -/
theorem card_mem_arithProgsFin {n k : ℕ} {Q : Finset (Fin n)} (hQ : Q ∈ arithProgsFin n k) :
    #Q = k := by
  rcases mem_arithProgsFin.mp hQ with ⟨_, _, _, hd, hlt, rfl⟩; exact card_arithProgFin hd hlt

/-- Every progression in `arithProgsFin n k` is nonempty. -/
theorem nonempty_of_mem_arithProgsFin {n k : ℕ} {Q : Finset (Fin n)}
    (hQ : Q ∈ arithProgsFin n k) : Q.Nonempty :=
  card_pos.mp ((card_mem_arithProgsFin hQ).symm ▸ (mem_arithProgsFin.mp hQ).1)

end ArithProg

/-! ### 2. Order isomorphism between subsets of `Icc 1 n` and `Finset (Fin n)` -/

section IccFinBridge

/-- Maps `S : Finset ℕ` to `{i : Fin n | i.1 + 1 ∈ S}`. -/
def finSubsetOfIccOne (n : ℕ) (S : Finset ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.val + 1 ∈ S)

/-- Definitional unfolding of `Finset.finSubsetOfIccOne`. -/
theorem finSubsetOfIccOne_def (n : ℕ) (S : Finset ℕ) :
    finSubsetOfIccOne n S = Finset.univ.filter (fun i : Fin n ↦ i.val + 1 ∈ S) := rfl

/-- Membership characterization for `Finset.finSubsetOfIccOne`. -/
@[simp, grind =] theorem mem_finSubsetOfIccOne {n : ℕ} {S : Finset ℕ} {i : Fin n} :
    i ∈ finSubsetOfIccOne n S ↔ i.val + 1 ∈ S := by simp [finSubsetOfIccOne_def]

/-- Maps `S : Finset (Fin n)` to `{i.1 + 1 | i ∈ S} ⊆ Icc 1 n`. -/
def iccOneOfFinSubset (n : ℕ) (S : Finset (Fin n)) : Finset ℕ :=
  S.image (fun i : Fin n ↦ i.val + 1)

/-- Definitional unfolding of `Finset.iccOneOfFinSubset`. -/
theorem iccOneOfFinSubset_def (n : ℕ) (S : Finset (Fin n)) :
    iccOneOfFinSubset n S = S.image (fun i : Fin n ↦ i.val + 1) := rfl

/-- Membership characterization for `Finset.iccOneOfFinSubset`. -/
@[simp, grind =] theorem mem_iccOneOfFinSubset {n : ℕ} {S : Finset (Fin n)} {x : ℕ} :
    x ∈ iccOneOfFinSubset n S ↔ ∃ i : Fin n, i ∈ S ∧ i.val + 1 = x := by
  simp [iccOneOfFinSubset_def]

/-- Every image of `Finset.iccOneOfFinSubset n` lies in `Icc 1 n`. -/
theorem iccOneOfFinSubset_subset_Icc (n : ℕ) (S : Finset (Fin n)) :
    iccOneOfFinSubset n S ⊆ Icc 1 n := fun _ hx ↦ by
  rcases mem_iccOneOfFinSubset.mp hx with ⟨i, _, rfl⟩
  exact mem_Icc.mpr ⟨Nat.succ_pos i.val, i.isLt⟩

/-- Left inverse: `finSubsetOfIccOne n (iccOneOfFinSubset n S) = S`. -/
@[simp] theorem finSubsetOfIccOne_iccOneOfFinSubset (n : ℕ) (S : Finset (Fin n)) :
    finSubsetOfIccOne n (iccOneOfFinSubset n S) = S := by
  ext i; simp only [mem_finSubsetOfIccOne, mem_iccOneOfFinSubset]
  exact ⟨fun ⟨j, hj, hji⟩ ↦ (Fin.ext (by omega) : j = i) ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩

/-- Right inverse on subsets of `Icc 1 n`. -/
theorem iccOneOfFinSubset_finSubsetOfIccOne {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n) :
    iccOneOfFinSubset n (finSubsetOfIccOne n S) = S := by
  ext x; simp only [mem_iccOneOfFinSubset, mem_finSubsetOfIccOne]
  refine ⟨fun ⟨_, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ?_⟩
  have hxIcc := mem_Icc.mp (hS hx)
  exact ⟨⟨x - 1, by omega⟩, by rwa [Nat.sub_add_cancel hxIcc.1], Nat.sub_add_cancel hxIcc.1⟩

/-- Monotonicity of `Finset.finSubsetOfIccOne`. -/
theorem finSubsetOfIccOne_mono {n : ℕ} {S T : Finset ℕ} (h : S ⊆ T) :
    finSubsetOfIccOne n S ⊆ finSubsetOfIccOne n T :=
  fun _ hi ↦ mem_finSubsetOfIccOne.mpr (h (mem_finSubsetOfIccOne.mp hi))

/-- Subset reflection for `Finset.finSubsetOfIccOne` on subsets of `Icc 1 n`. -/
theorem finSubsetOfIccOne_subset_iff {n : ℕ} {S T : Finset ℕ} (hS : S ⊆ Icc 1 n) :
    finSubsetOfIccOne n S ⊆ finSubsetOfIccOne n T ↔ S ⊆ T := by
  refine ⟨fun h x hx ↦ ?_, finSubsetOfIccOne_mono⟩
  have hxIcc := mem_Icc.mp (hS hx)
  have hmem := mem_finSubsetOfIccOne.mp (h (mem_finSubsetOfIccOne.mpr (by
    rw [Nat.sub_add_cancel hxIcc.1]; exact hx : (⟨x - 1, by omega⟩ : Fin n).val + 1 ∈ S)))
  rwa [Nat.sub_add_cancel hxIcc.1] at hmem

/-- Subset characterization for `Finset.iccOneOfFinSubset`. -/
@[simp] theorem iccOneOfFinSubset_subset_iff {n : ℕ} {S T : Finset (Fin n)} :
    iccOneOfFinSubset n S ⊆ iccOneOfFinSubset n T ↔ S ⊆ T := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ image_subset_image h⟩
  rcases mem_iccOneOfFinSubset.mp (h (mem_iccOneOfFinSubset.mpr ⟨i, hi, rfl⟩)) with ⟨j, hj, hji⟩
  exact (Fin.ext (by omega) : j = i) ▸ hj

/-- `finSubsetOfIccOne` preserves `∩`. -/
theorem finSubsetOfIccOne_inter (n : ℕ) (S T : Finset ℕ) :
    finSubsetOfIccOne n (S ∩ T) = finSubsetOfIccOne n S ∩ finSubsetOfIccOne n T := by ext; simp

/-- `finSubsetOfIccOne` preserves `∪`. -/
theorem finSubsetOfIccOne_union (n : ℕ) (S T : Finset ℕ) :
    finSubsetOfIccOne n (S ∪ T) = finSubsetOfIccOne n S ∪ finSubsetOfIccOne n T := by ext; simp

/-- `finSubsetOfIccOne` preserves `\`. -/
theorem finSubsetOfIccOne_sdiff (n : ℕ) (S T : Finset ℕ) :
    finSubsetOfIccOne n (S \ T) = finSubsetOfIccOne n S \ finSubsetOfIccOne n T := by ext; simp

/-- `iccOneOfFinSubset` preserves `∩`. -/
theorem iccOneOfFinSubset_inter (n : ℕ) (S T : Finset (Fin n)) :
    iccOneOfFinSubset n (S ∩ T) = iccOneOfFinSubset n S ∩ iccOneOfFinSubset n T := by
  ext x; simp only [mem_iccOneOfFinSubset, mem_inter]
  refine ⟨?_, fun ⟨⟨i, hS, hi⟩, ⟨j, hT, hj⟩⟩ ↦ ⟨i, ⟨hS, (Fin.ext (by omega) : j = i) ▸ hT⟩, hi⟩⟩
  rintro ⟨i, ⟨hS, hT⟩, rfl⟩; exact ⟨⟨i, hS, rfl⟩, ⟨i, hT, rfl⟩⟩

/-- `iccOneOfFinSubset` preserves `∪`. -/
theorem iccOneOfFinSubset_union (n : ℕ) (S T : Finset (Fin n)) :
    iccOneOfFinSubset n (S ∪ T) = iccOneOfFinSubset n S ∪ iccOneOfFinSubset n T := by
  rw [iccOneOfFinSubset_def, image_union]; rfl

/-- `iccOneOfFinSubset` preserves `\`. -/
theorem iccOneOfFinSubset_sdiff (n : ℕ) (S T : Finset (Fin n)) :
    iccOneOfFinSubset n (S \ T) = iccOneOfFinSubset n S \ iccOneOfFinSubset n T := by
  ext x; simp only [mem_iccOneOfFinSubset, mem_sdiff]
  refine ⟨?_, fun ⟨⟨i, hS, hi⟩, hnot⟩ ↦ ⟨i, ⟨hS, fun hiT ↦ hnot ⟨i, hiT, hi⟩⟩, hi⟩⟩
  rintro ⟨i, ⟨hS, hT⟩, rfl⟩
  exact ⟨⟨i, hS, rfl⟩, fun ⟨j, hj, hij⟩ ↦ hT ((Fin.ext (by omega) : j = i) ▸ hj)⟩

/-- `iccOneOfFinSubset` preserves cardinality. -/
@[simp] theorem card_iccOneOfFinSubset (n : ℕ) (S : Finset (Fin n)) :
    #(iccOneOfFinSubset n S) = #S := card_image_of_injective S (fun _ _ h ↦ Fin.ext (by omega))

/-- `finSubsetOfIccOne` preserves cardinality on subsets of `Icc 1 n`. -/
theorem card_finSubsetOfIccOne {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n) :
    #(finSubsetOfIccOne n S) = #S := by
  rw [← card_iccOneOfFinSubset n (finSubsetOfIccOne n S), iccOneOfFinSubset_finSubsetOfIccOne hS]

/-- Canonical order isomorphism `{S : Finset ℕ // S ⊆ Icc 1 n} ≃o Finset (Fin n)`. -/
def powersetIccOneEquivFin (n : ℕ) :
    {S : Finset ℕ // S ⊆ Icc 1 n} ≃o Finset (Fin n) where
  toFun S := finSubsetOfIccOne n S.val
  invFun T := ⟨iccOneOfFinSubset n T, iccOneOfFinSubset_subset_Icc n T⟩
  left_inv S := Subtype.ext (iccOneOfFinSubset_finSubsetOfIccOne S.property)
  right_inv T := finSubsetOfIccOne_iccOneOfFinSubset n T
  map_rel_iff' {S _} := finSubsetOfIccOne_subset_iff S.property

/-- Forward evaluation of `Finset.powersetIccOneEquivFin`. -/
@[simp] theorem powersetIccOneEquivFin_apply (n : ℕ) (S : {S : Finset ℕ // S ⊆ Icc 1 n}) :
    powersetIccOneEquivFin n S = finSubsetOfIccOne n S.val := rfl

/-- Inverse evaluation of `Finset.powersetIccOneEquivFin`. -/
@[simp] theorem powersetIccOneEquivFin_symm_apply (n : ℕ) (T : Finset (Fin n)) :
    ((powersetIccOneEquivFin n).symm T : Finset ℕ) = iccOneOfFinSubset n T := rfl

/-- `Finset.powersetIccOneEquivFin` preserves cardinality. -/
theorem card_powersetIccOneEquivFin (n : ℕ) (S : {S : Finset ℕ // S ⊆ Icc 1 n}) :
    #(powersetIccOneEquivFin n S) = #S.val := card_finSubsetOfIccOne S.property

/-- `finSubsetOfIccOne` maps `arithProg a d k` (`1 ≤ a`) to `arithProgFin n (a - 1) d k`. -/
theorem finSubsetOfIccOne_arithProg {n a d k : ℕ} (ha : 1 ≤ a) :
    finSubsetOfIccOne n (arithProg a d k) = arithProgFin n (a - 1) d k := by
  ext i; simp only [mem_finSubsetOfIccOne, mem_arithProg, mem_arithProgFin]
  exact exists_congr fun t ↦ and_congr_right fun _ ↦ by omega

/-- `iccOneOfFinSubset` maps `arithProgFin n a d k` (`a + (k - 1) * d < n`) to
`arithProg (a + 1) d k`. -/
theorem iccOneOfFinSubset_arithProgFin {n a d k : ℕ} (han : a + (k - 1) * d < n) :
    iccOneOfFinSubset n (arithProgFin n a d k) = arithProg (a + 1) d k := by
  ext x; simp only [mem_iccOneOfFinSubset, mem_arithProgFin, mem_arithProg]
  constructor
  · rintro ⟨_, ⟨t, ht, hit⟩, rfl⟩; exact ⟨t, ht, by omega⟩
  · rintro ⟨t, ht, rfl⟩
    have hlt : a + t * d < n :=
      lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a) han
    exact ⟨⟨a + t * d, hlt⟩, ⟨t, ht, rfl⟩, by dsimp; omega⟩

/-- Bridge between `arithProgs n k` and `arithProgsFin n k` under `finSubsetOfIccOne`. -/
theorem mem_arithProgsFin_finSubsetOfIccOne_iff {n k : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n) :
    finSubsetOfIccOne n S ∈ arithProgsFin n k ↔ S ∈ arithProgs n k := by
  constructor
  · intro h; rcases mem_arithProgsFin.mp h with ⟨hk, a, d, hd, hlt, hEq⟩
    rw [← iccOneOfFinSubset_finSubsetOfIccOne hS, hEq, iccOneOfFinSubset_arithProgFin hlt]
    exact mem_arithProgs.mpr ⟨hk, a + 1, d, Nat.succ_pos a, hd, by omega, rfl⟩
  · intro h; rcases mem_arithProgs.mp h with ⟨hk, a, d, ha, hd, hle, rfl⟩
    rw [finSubsetOfIccOne_arithProg ha]
    exact mem_arithProgsFin.mpr ⟨hk, a - 1, d, hd, by omega, rfl⟩

/-- Bridge between `arithProgsFin n k` and `arithProgs n k` under `iccOneOfFinSubset`. -/
theorem mem_arithProgs_iccOneOfFinSubset_iff {n k : ℕ} {Q : Finset (Fin n)} :
    iccOneOfFinSubset n Q ∈ arithProgs n k ↔ Q ∈ arithProgsFin n k := by
  rw [← mem_arithProgsFin_finSubsetOfIccOne_iff (iccOneOfFinSubset_subset_Icc n Q),
    finSubsetOfIccOne_iccOneOfFinSubset]

/-- `Finset.finSubsetOfIccOne n` maps `arithProgs n k` bijectively onto `arithProgsFin n k`. -/
theorem image_finSubsetOfIccOne_arithProgs (n k : ℕ) :
    (arithProgs n k).image (finSubsetOfIccOne n) = arithProgsFin n k := by
  ext Q; simp only [mem_image]
  exact ⟨fun ⟨S, hS, hEq⟩ ↦ hEq ▸ (mem_arithProgsFin_finSubsetOfIccOne_iff
    (subset_Icc_of_mem_arithProgs hS)).mpr hS, fun hQ ↦ ⟨iccOneOfFinSubset n Q,
    mem_arithProgs_iccOneOfFinSubset_iff.mpr hQ, finSubsetOfIccOne_iccOneOfFinSubset n Q⟩⟩

/-- `Finset.iccOneOfFinSubset n` maps `arithProgsFin n k` bijectively onto `arithProgs n k`. -/
theorem image_iccOneOfFinSubset_arithProgsFin (n k : ℕ) :
    (arithProgsFin n k).image (iccOneOfFinSubset n) = arithProgs n k := by
  ext S; simp only [mem_image]
  refine ⟨fun ⟨Q, hQ, hEq⟩ ↦ hEq ▸ mem_arithProgs_iccOneOfFinSubset_iff.mpr hQ, fun hS ↦ ?_⟩
  have hsub := subset_Icc_of_mem_arithProgs hS
  exact ⟨finSubsetOfIccOne n S, (mem_arithProgsFin_finSubsetOfIccOne_iff hsub).mpr hS,
    iccOneOfFinSubset_finSubsetOfIccOne hsub⟩

/-- `arithProgsFin n k` and `arithProgs n k` have equal cardinality. -/
theorem card_arithProgsFin_eq_card_arithProgs (n k : ℕ) :
    #(arithProgsFin n k) = #(arithProgs n k) := by
  rw [← image_finSubsetOfIccOne_arithProgs n k]
  refine card_image_of_injOn fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_
  have h1 := congrArg (iccOneOfFinSubset n) hEq
  rwa [iccOneOfFinSubset_finSubsetOfIccOne (subset_Icc_of_mem_arithProgs hS₁),
    iccOneOfFinSubset_finSubsetOfIccOne (subset_Icc_of_mem_arithProgs hS₂)] at h1

end IccFinBridge

/-! ### 3. Uniqueness and projection maps for `k ≥ 4` and `k = 4` -/

section Projections

private lemma min'_arithProgFin {n a d k : ℕ} (hk : 1 ≤ k) (han : a + (k - 1) * d < n)
    (h : (arithProgFin n a d k).Nonempty) :
    (arithProgFin n a d k).min' h = ⟨a, lt_of_le_of_lt (Nat.le_add_right _ _) han⟩ := by
  refine le_antisymm (min'_le _ _ (mem_arithProgFin.mpr ⟨0, hk, by simp⟩))
    (le_min' _ _ _ fun i hi ↦ ?_)
  rcases mem_arithProgFin.mp hi with ⟨t, _, hit⟩; change a ≤ i.val; omega

private lemma second_min'_arithProgFin {n a d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k)
    (han : a + (k - 1) * d < n) (h₁ : (arithProgFin n a d k).Nonempty)
    (h₂ : ((arithProgFin n a d k).erase ((arithProgFin n a d k).min' h₁)).Nonempty) :
    ((arithProgFin n a d k).erase ((arithProgFin n a d k).min' h₁)).min' h₂ =
      ⟨a + d, lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_mul_of_pos_left d (by omega)) a)
        han⟩ := by
  have hx1 := min'_arithProgFin (by omega : 1 ≤ k) han h₁
  refine le_antisymm (min'_le _ _ (mem_erase.mpr ⟨by simp [hx1, Fin.ext_iff]; omega,
    mem_arithProgFin.mpr ⟨1, hk, by simp⟩⟩)) (le_min' _ _ _ fun i hi ↦ ?_)
  rw [mem_erase, mem_arithProgFin] at hi; rcases hi with ⟨hne, t, _, hit⟩
  have ht0 : t ≠ 0 := fun h ↦ hne (Fin.ext (by simp [hx1, hit, h]))
  change a + d ≤ i.val
  exact ((Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : 1 ≤ t)) a).trans_eq'
    (by simp)).trans_eq hit.symm

private lemma max'_arithProgFin {n a d k : ℕ} (hk : 1 ≤ k) (han : a + (k - 1) * d < n)
    (h : (arithProgFin n a d k).Nonempty) :
    (arithProgFin n a d k).max' h = ⟨a + (k - 1) * d, han⟩ := by
  refine le_antisymm (max'_le _ _ _ fun i hi ↦ ?_)
    (le_max' _ _ (mem_arithProgFin.mpr ⟨k - 1, by omega, rfl⟩))
  rcases mem_arithProgFin.mp hi with ⟨t, ht, hit⟩; change i.val ≤ a + (k - 1) * d
  have hle := Nat.mul_le_mul_right d (by omega : t ≤ k - 1); omega

/-- Parameter uniqueness for `arithProgFin`: for `2 ≤ k`, a nonconstant `k`-AP uniquely
determines `(a, d)`. -/
theorem arithProgFin_injOn {n a₁ d₁ a₂ d₂ k : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hk : 2 ≤ k) (han₁ : a₁ + (k - 1) * d₁ < n) (han₂ : a₂ + (k - 1) * d₂ < n)
    (hEq : arithProgFin n a₁ d₁ k = arithProgFin n a₂ d₂ k) :
    a₁ = a₂ ∧ d₁ = d₂ := by
  have hk1 : 1 ≤ k := by omega
  have h1 : (arithProgFin n a₁ d₁ k).Nonempty :=
    ⟨⟨a₁, by omega⟩, mem_arithProgFin.mpr ⟨0, hk1, by simp⟩⟩
  have h2 : (arithProgFin n a₂ d₂ k).Nonempty := hEq ▸ h1
  have hs1 : ((arithProgFin n a₁ d₁ k).erase ((arithProgFin n a₁ d₁ k).min' h1)).Nonempty :=
    ⟨⟨a₁ + d₁, lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_mul_of_pos_left d₁ (by omega)) a₁)
      han₁⟩, mem_erase.mpr ⟨by simp [min'_arithProgFin hk1 han₁ h1, Fin.ext_iff]; omega,
      mem_arithProgFin.mpr ⟨1, hk, by simp⟩⟩⟩
  have hs2 : ((arithProgFin n a₂ d₂ k).erase ((arithProgFin n a₂ d₂ k).min' h2)).Nonempty := by
    simp_rw [← hEq]; exact hs1
  have ha_eq : a₁ = a₂ := by
    have h := congrArg Fin.val ((min'_arithProgFin hk1 han₁ h1).symm.trans (by
      simp_rw [hEq]; exact min'_arithProgFin hk1 han₂ h2))
    simpa using h
  have hsum_eq : a₁ + d₁ = a₂ + d₂ := by
    have h := congrArg Fin.val ((second_min'_arithProgFin hd₁ hk han₁ h1 hs1).symm.trans (by
      simp_rw [hEq]; exact second_min'_arithProgFin hd₂ hk han₂ h2 hs2))
    simpa using h
  exact ⟨ha_eq, by omega⟩

/-- Extracts the smallest four elements of `Q : Finset (Fin n)`. -/
def firstFourAP (n : ℕ) (Q : Finset (Fin n)) : Finset (Fin n) :=
  ((Q.sort (· ≤ ·)).take 4).toFinset

/-- Definitional unfolding of `Finset.firstFourAP`. -/
theorem firstFourAP_def (n : ℕ) (Q : Finset (Fin n)) :
    firstFourAP n Q = ((Q.sort (· ≤ ·)).take 4).toFinset := rfl

/-- `Finset.firstFourAP n Q` is always a subset of `Q`. -/
theorem firstFourAP_subset (n : ℕ) (Q : Finset (Fin n)) : firstFourAP n Q ⊆ Q := fun _ hx ↦
  (mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp (firstFourAP_def n Q ▸ hx)))

/-- On `arithProgFin n a d k` (`4 ≤ k`, `1 ≤ d`, `a + (k - 1) * d < n`), `firstFourAP` returns
`arithProgFin n a d 4`. -/
theorem firstFourAP_arithProgFin {n a d k : ℕ} (hk : 4 ≤ k) (hd : 1 ≤ d)
    (han : a + (k - 1) * d < n) :
    firstFourAP n (arithProgFin n a d k) = arithProgFin n a d 4 := by
  have hcard : #(arithProgFin n a d k) = k := card_arithProgFin hd han
  let f : Fin k → Fin n := fun t ↦ ⟨a + t.val * d, lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_pred_of_lt t.isLt)) a) han⟩
  have hEmb : f = (arithProgFin n a d k).orderEmbOfFin hcard :=
    orderEmbOfFin_unique hcard (fun t ↦ mem_arithProgFin.mpr ⟨t.val, t.isLt, rfl⟩)
      fun t₁ t₂ ht ↦ Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right ht hd) a
  have hsort : (arithProgFin n a d k).sort (· ≤ ·) = (List.finRange k).map f := by
    rw [← listMap_orderEmbOfFin_finRange (arithProgFin n a d k) hcard, ← hEmb]
  rw [firstFourAP_def, hsort]; ext x
  rw [List.mem_toFinset, mem_arithProgFin, List.mem_iff_getElem]
  have hlen : ((List.finRange k).map f).length = k := by simp
  refine ⟨?_, fun ⟨t, ht4, hxt⟩ ↦ ⟨t, by rw [List.length_take, hlen]; omega, by
    have htk : t < k := lt_of_lt_of_le ht4 hk
    rw [List.getElem_take, List.getElem_map, List.getElem_finRange]
    exact Fin.ext (by simp [f, hxt])⟩⟩
  rintro ⟨i, hi, hget⟩
  have hi4 : i < 4 := by rw [List.length_take, hlen] at hi; omega
  have hik : i < k := lt_of_lt_of_le hi4 hk
  rw [List.getElem_take, List.getElem_map, List.getElem_finRange] at hget
  exact ⟨i, hi4, by simpa [f] using (congrArg Fin.val hget).symm⟩

/-- For `4 ≤ k`, `firstFourAP n` maps `arithProgsFin n k` into `arithProgsFin n 4`. -/
theorem firstFourAP_mem_arithProgsFin {n k : ℕ} (hk : 4 ≤ k) {Q : Finset (Fin n)}
    (hQ : Q ∈ arithProgsFin n k) : firstFourAP n Q ∈ arithProgsFin n 4 := by
  rcases mem_arithProgsFin.mp hQ with ⟨_, a, d, hd, han, rfl⟩
  rw [firstFourAP_arithProgFin hk hd han]
  exact mem_arithProgsFin.mpr ⟨by omega, a, d, hd, lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a) han, rfl⟩

/-- `firstFourAP n` is injective on `arithProgsFin n k` for `4 ≤ k`. -/
theorem firstFourAP_injOn {n k : ℕ} (hk : 4 ≤ k) :
    (arithProgsFin n k : Set (Finset (Fin n))).InjOn (firstFourAP n) := by
  intro Q₁ hQ₁ Q₂ hQ₂ hEq
  rcases mem_arithProgsFin.mp (mem_coe.mp hQ₁) with ⟨_, a₁, d₁, hd₁, han₁, rfl⟩
  rcases mem_arithProgsFin.mp (mem_coe.mp hQ₂) with ⟨_, a₂, d₂, hd₂, han₂, rfl⟩
  rw [firstFourAP_arithProgFin hk hd₁ han₁, firstFourAP_arithProgFin hk hd₂ han₂] at hEq
  obtain ⟨rfl, rfl⟩ := arithProgFin_injOn hd₁ hd₂ (by omega)
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d₁ (by omega)) a₁) han₁)
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d₂ (by omega)) a₂) han₂) hEq
  rfl

/-- Ordered pair of the two smallest elements of `R`. -/
def firstPairAP (n : ℕ) [NeZero n] (R : Finset (Fin n)) : Fin n × Fin n :=
  if h₁ : R.Nonempty then
    let x₁ := R.min' h₁
    if h₂ : (R.erase x₁).Nonempty then (x₁, (R.erase x₁).min' h₂) else (0, 0)
  else (0, 0)

/-- Definitional unfolding of `Finset.firstPairAP`. -/
theorem firstPairAP_def (n : ℕ) [NeZero n] (R : Finset (Fin n)) :
    firstPairAP n R = if h₁ : R.Nonempty then
      let x₁ := R.min' h₁
      if h₂ : (R.erase x₁).Nonempty then (x₁, (R.erase x₁).min' h₂) else (0, 0)
    else (0, 0) := rfl

/-- Ordered pair of the second-largest and largest elements of `R`. -/
def lastPairAP (n : ℕ) [NeZero n] (R : Finset (Fin n)) : Fin n × Fin n :=
  if h₁ : R.Nonempty then
    let x₄ := R.max' h₁
    if h₂ : (R.erase x₄).Nonempty then ((R.erase x₄).max' h₂, x₄) else (0, 0)
  else (0, 0)

/-- Definitional unfolding of `Finset.lastPairAP`. -/
theorem lastPairAP_def (n : ℕ) [NeZero n] (R : Finset (Fin n)) :
    lastPairAP n R = if h₁ : R.Nonempty then
      let x₄ := R.max' h₁
      if h₂ : (R.erase x₄).Nonempty then ((R.erase x₄).max' h₂, x₄) else (0, 0)
    else (0, 0) := rfl

private lemma second_max'_arithProgFin {n a d : ℕ} (hd : 1 ≤ d) (han : a + 3 * d < n)
    (h₁ : (arithProgFin n a d 4).Nonempty)
    (h₂ : ((arithProgFin n a d 4).erase ((arithProgFin n a d 4).max' h₁)).Nonempty) :
    ((arithProgFin n a d 4).erase ((arithProgFin n a d 4).max' h₁)).max' h₂ =
      ⟨a + 2 * d, by omega⟩ := by
  have hx4 := max'_arithProgFin (by omega : 1 ≤ 4) han h₁
  have hne : (⟨a + 2 * d, by omega⟩ : Fin n) ≠ (arithProgFin n a d 4).max' h₁ := by
    rw [hx4]; intro h; have := congrArg Fin.val h; dsimp at this; omega
  refine le_antisymm (max'_le _ _ _ fun i hi ↦ ?_)
    (le_max' _ _ (mem_erase.mpr ⟨hne, mem_arithProgFin.mpr ⟨2, by omega, rfl⟩⟩))
  rw [mem_erase, mem_arithProgFin] at hi; rcases hi with ⟨hne', t, _, hit⟩
  have ht3 : t ≠ 3 := fun h ↦ by
    subst h; rw [hx4] at hne'; exact hne' (Fin.ext (by simpa using hit))
  change i.val ≤ a + 2 * d
  exact hit ▸ Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : t ≤ 2)) a

private lemma firstPairAP_arithProgFin {n a d : ℕ} [NeZero n] (hd : 1 ≤ d)
    (han : a + 3 * d < n) :
    firstPairAP n (arithProgFin n a d 4) = (⟨a, by omega⟩, ⟨a + d, by omega⟩) := by
  have h1 : (arithProgFin n a d 4).Nonempty :=
    ⟨⟨a, by omega⟩, mem_arithProgFin.mpr ⟨0, by omega, by simp⟩⟩
  have hne : (⟨a + d, by omega⟩ : Fin n) ≠ (arithProgFin n a d 4).min' h1 := by
    rw [min'_arithProgFin (by omega : 1 ≤ 4) han h1]
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h2 : ((arithProgFin n a d 4).erase ((arithProgFin n a d 4).min' h1)).Nonempty :=
    ⟨⟨a + d, by omega⟩, mem_erase.mpr ⟨hne, mem_arithProgFin.mpr ⟨1, by omega, by simp⟩⟩⟩
  rw [firstPairAP_def, dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
  exact Prod.ext (min'_arithProgFin (by omega) han h1)
    (second_min'_arithProgFin hd (by omega) han h1 h2)

private lemma lastPairAP_arithProgFin {n a d : ℕ} [NeZero n] (hd : 1 ≤ d)
    (han : a + 3 * d < n) :
    lastPairAP n (arithProgFin n a d 4) = (⟨a + 2 * d, by omega⟩, ⟨a + 3 * d, han⟩) := by
  have h1 : (arithProgFin n a d 4).Nonempty :=
    ⟨⟨a + 3 * d, han⟩, mem_arithProgFin.mpr ⟨3, by omega, rfl⟩⟩
  have hne : (⟨a + 2 * d, by omega⟩ : Fin n) ≠ (arithProgFin n a d 4).max' h1 := by
    rw [max'_arithProgFin (by omega : 1 ≤ 4) han h1]
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h2 : ((arithProgFin n a d 4).erase ((arithProgFin n a d 4).max' h1)).Nonempty :=
    ⟨⟨a + 2 * d, by omega⟩, mem_erase.mpr ⟨hne, mem_arithProgFin.mpr ⟨2, by omega, rfl⟩⟩⟩
  rw [lastPairAP_def, dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
  exact Prod.ext (second_max'_arithProgFin hd han h1 h2) (max'_arithProgFin (by omega) han h1)

/-- For `R ∈ arithProgsFin n 4`, `(firstPairAP n R).1 < (firstPairAP n R).2`. -/
theorem firstPairAP_lt {n : ℕ} [NeZero n] {R : Finset (Fin n)} (hR : R ∈ arithProgsFin n 4) :
    (firstPairAP n R).1 < (firstPairAP n R).2 := by
  rcases mem_arithProgsFin.mp hR with ⟨_, a, d, hd, han, rfl⟩
  rw [firstPairAP_arithProgFin hd han]; change a < a + d; omega

/-- For `R ∈ arithProgsFin n 4`, `(lastPairAP n R).1 < (lastPairAP n R).2`. -/
theorem lastPairAP_lt {n : ℕ} [NeZero n] {R : Finset (Fin n)} (hR : R ∈ arithProgsFin n 4) :
    (lastPairAP n R).1 < (lastPairAP n R).2 := by
  rcases mem_arithProgsFin.mp hR with ⟨_, a, d, hd, han, rfl⟩
  rw [lastPairAP_arithProgFin hd han]; change a + 2 * d < a + 3 * d; omega

/-- For `R ∈ arithProgsFin n 4`, `(lastPairAP n R).2 = R.max' ...`. -/
theorem lastPairAP_snd_eq_max' {n : ℕ} [NeZero n] {R : Finset (Fin n)}
    (hR : R ∈ arithProgsFin n 4) :
    (lastPairAP n R).2 = R.max' (nonempty_of_mem_arithProgsFin hR) := by
  rcases mem_arithProgsFin.mp hR with ⟨_, a, d, hd, han, rfl⟩
  rw [lastPairAP_arithProgFin hd han]; exact (max'_arithProgFin (by omega) han _).symm

/-- For `R ∈ arithProgsFin n 4`, `(firstPairAP n R).2 < (lastPairAP n R).1`. -/
theorem firstPairAP_snd_lt_lastPairAP_fst {n : ℕ} [NeZero n] {R : Finset (Fin n)}
    (hR : R ∈ arithProgsFin n 4) :
    (firstPairAP n R).2 < (lastPairAP n R).1 := by
  rcases mem_arithProgsFin.mp hR with ⟨_, a, d, hd, han, rfl⟩
  rw [firstPairAP_arithProgFin hd han, lastPairAP_arithProgFin hd han]
  change a + d < a + 2 * d; omega

/-- `firstPairAP n` is injective on `arithProgsFin n 4`. -/
theorem firstPairAP_injOn (n : ℕ) [NeZero n] :
    (arithProgsFin n 4 : Set (Finset (Fin n))).InjOn (firstPairAP n) := by
  intro R₁ hR₁ R₂ hR₂ hEq
  rcases mem_arithProgsFin.mp (mem_coe.mp hR₁) with ⟨_, a₁, d₁, hd₁, han₁, rfl⟩
  rcases mem_arithProgsFin.mp (mem_coe.mp hR₂) with ⟨_, a₂, d₂, hd₂, han₂, rfl⟩
  rw [firstPairAP_arithProgFin hd₁ han₁, firstPairAP_arithProgFin hd₂ han₂] at hEq
  have ha : a₁ = a₂ := congrArg (fun p ↦ p.1.val) hEq
  have hsum : a₁ + d₁ = a₂ + d₂ := congrArg (fun p ↦ p.2.val) hEq
  have hd : d₁ = d₂ := by omega
  subst ha hd; rfl

/-- `lastPairAP n` is injective on `arithProgsFin n 4`. -/
theorem lastPairAP_injOn (n : ℕ) [NeZero n] :
    (arithProgsFin n 4 : Set (Finset (Fin n))).InjOn (lastPairAP n) := by
  intro R₁ hR₁ R₂ hR₂ hEq
  rcases mem_arithProgsFin.mp (mem_coe.mp hR₁) with ⟨_, a₁, d₁, hd₁, han₁, rfl⟩
  rcases mem_arithProgsFin.mp (mem_coe.mp hR₂) with ⟨_, a₂, d₂, hd₂, han₂, rfl⟩
  rw [lastPairAP_arithProgFin hd₁ han₁, lastPairAP_arithProgFin hd₂ han₂] at hEq
  have h2 : a₁ + 2 * d₁ = a₂ + 2 * d₂ := congrArg (fun p ↦ p.1.val) hEq
  have h3 : a₁ + 3 * d₁ = a₂ + 3 * d₂ := congrArg (fun p ↦ p.2.val) hEq
  have hd : d₁ = d₂ := by omega
  have ha : a₁ = a₂ := by omega
  subst ha hd; rfl

/-- Every `4`-AP `R ∈ arithProgsFin n 4` equals
`{(firstPairAP n R).1, (firstPairAP n R).2, (lastPairAP n R).1, (lastPairAP n R).2}`. -/
theorem eq_of_mem_arithProgsFin_four {n : ℕ} [NeZero n] {R : Finset (Fin n)}
    (hR : R ∈ arithProgsFin n 4) :
    R = {(firstPairAP n R).1, (firstPairAP n R).2,
      (lastPairAP n R).1, (lastPairAP n R).2} := by
  rcases mem_arithProgsFin.mp hR with ⟨_, a, d, hd, han, rfl⟩
  rw [firstPairAP_arithProgFin hd han, lastPairAP_arithProgFin hd han]
  ext i; simp only [mem_arithProgFin, mem_insert, mem_singleton, Fin.ext_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, _, hit⟩
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl <;> simp [hit]
  · rintro (h | h | h | h)
    · exact ⟨0, by omega, by simpa using h⟩
    · exact ⟨1, by omega, by simpa using h⟩
    · exact ⟨2, by omega, by simpa using h⟩
    · exact ⟨3, by omega, by simpa using h⟩

end Projections

/-! ### 4. Uniform cube measure and AP-intersecting families -/

section UniformMeasure

/-- The uniform cube measure `μ(ℱ) = #ℱ / 2 ^ n` on `Finset (Finset (Fin n))`. -/
noncomputable def uniformCubeMeasure (n : ℕ) (ℱ : Finset (Finset (Fin n))) : ℝ := (#ℱ : ℝ) / 2 ^ n

/-- Definitional unfolding of `Finset.uniformCubeMeasure`. -/
theorem uniformCubeMeasure_def (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    uniformCubeMeasure n ℱ = (#ℱ : ℝ) / 2 ^ n := rfl

/-- The uniform cube measure coincides with the `(1 / 2)`-biased product measure. -/
theorem uniformCubeMeasure_eq_pBiasedMeasure_half (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    uniformCubeMeasure n ℱ =
      BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) (ℱ : Set (Finset (Fin n))) := by
  classical
  rw [BooleanFunction.pBiasedMeasure_half, Fintype.card_fin, uniformCubeMeasure_def,
    show Finset.univ.filter (· ∈ (ℱ : Set (Finset (Fin n)))) = ℱ by ext; simp]

/-- Uniform cube measure of `∅` is `0`. -/
@[simp] theorem uniformCubeMeasure_empty (n : ℕ) :
    uniformCubeMeasure n (∅ : Finset (Finset (Fin n))) = 0 := by simp [uniformCubeMeasure_def]

/-- Uniform cube measure of `Finset.univ` is `1`. -/
@[simp] theorem uniformCubeMeasure_univ (n : ℕ) :
    uniformCubeMeasure n (Finset.univ : Finset (Finset (Fin n))) = 1 := by
  simp [uniformCubeMeasure_def]

/-- Uniform cube measure is nonnegative. -/
theorem uniformCubeMeasure_nonneg (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    0 ≤ uniformCubeMeasure n ℱ := by rw [uniformCubeMeasure_def]; positivity

/-- Uniform cube measure is at most `1`. -/
theorem uniformCubeMeasure_le_one (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    uniformCubeMeasure n ℱ ≤ 1 := by
  rw [uniformCubeMeasure_def, div_le_one (by positivity)]
  exact_mod_cast (card_le_univ ℱ).trans_eq (by simp)

/-- Monotonicity of `Finset.uniformCubeMeasure`. -/
theorem uniformCubeMeasure_mono {n : ℕ} {ℱ 𝒢 : Finset (Finset (Fin n))} (h : ℱ ⊆ 𝒢) :
    uniformCubeMeasure n ℱ ≤ uniformCubeMeasure n 𝒢 := by
  rw [uniformCubeMeasure_def, uniformCubeMeasure_def]; gcongr

/-- Complement rule for `Finset.uniformCubeMeasure`. -/
theorem uniformCubeMeasure_compl (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    uniformCubeMeasure n ℱᶜ = 1 - uniformCubeMeasure n ℱ := by
  rw [uniformCubeMeasure_eq_pBiasedMeasure_half, uniformCubeMeasure_eq_pBiasedMeasure_half,
    coe_compl, BooleanFunction.pBiasedMeasure_compl]

/-- Elementwise complementation preserves `Finset.uniformCubeMeasure`. -/
theorem uniformCubeMeasure_image_compl (n : ℕ) (ℬ : Finset (Finset (Fin n))) :
    uniformCubeMeasure n (ℬ.image compl) = uniformCubeMeasure n ℬ := by
  rw [uniformCubeMeasure_def, uniformCubeMeasure_def, card_image_of_injective _ compl_injective]

end UniformMeasure
end Finset

namespace Set
section APIntersecting

/-- A family `ℱ : Set (Finset (Fin n))` is `k`-AP-intersecting if every `A, B ∈ ℱ` have
`Q ∈ arithProgsFin n k` with `Q ⊆ A ∩ B`. -/
def IsAPIntersecting (k n : ℕ) (ℱ : Set (Finset (Fin n))) : Prop :=
  ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ A ∩ B

/-- Definitional unfolding of `Set.IsAPIntersecting`. -/
theorem isAPIntersecting_def (k n : ℕ) (ℱ : Set (Finset (Fin n))) : ℱ.IsAPIntersecting k n =
    (∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ A ∩ B) := rfl

/-- Logical characterization of `Set.IsAPIntersecting`. -/
@[grind =] theorem isAPIntersecting_iff {k n : ℕ} {ℱ : Set (Finset (Fin n))} :
    ℱ.IsAPIntersecting k n ↔
      ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ A ∩ B := Iff.rfl

/-- The empty family is vacuously `k`-AP-intersecting. -/
@[simp] theorem isAPIntersecting_empty (k n : ℕ) :
    (∅ : Set (Finset (Fin n))).IsAPIntersecting k n := fun _ hA ↦ (notMem_empty _ hA).elim

/-- Passing to a subfamily preserves `Set.IsAPIntersecting`. -/
theorem IsAPIntersecting.anti {k n : ℕ} {ℱ 𝒢 : Set (Finset (Fin n))} (h𝒢ℱ : 𝒢 ⊆ ℱ)
    (hℱ : ℱ.IsAPIntersecting k n) : 𝒢.IsAPIntersecting k n :=
  fun _ hA _ hB ↦ hℱ (h𝒢ℱ hA) (h𝒢ℱ hB)

/-- For `1 ≤ k`, every `k`-AP-intersecting family is `Set.Intersecting`. -/
theorem IsAPIntersecting.intersecting {k n : ℕ} {ℱ : Set (Finset (Fin n))} (hk : 1 ≤ k)
    (hℱ : ℱ.IsAPIntersecting k n) : ℱ.Intersecting := fun _ hA _ hB hdisj ↦ by
  rcases hℱ hA hB with ⟨Q, hQ, hQsub⟩
  obtain ⟨x, hxQ⟩ := Finset.card_pos.mp ((Finset.card_mem_arithProgsFin hQ).symm ▸ hk)
  have hxAB := hQsub hxQ
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj] at hxAB
  exact Finset.notMem_empty x hxAB

/-- A pair `(𝒜, ℬ)` is cross-`k`-AP-intersecting if every `A ∈ 𝒜, B ∈ ℬ` share some
`Q ∈ arithProgsFin n k`. -/
def IsCrossAPIntersecting (k n : ℕ) (𝒜 ℬ : Set (Finset (Fin n))) : Prop :=
  ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ ℬ → ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ A ∩ B

/-- Definitional unfolding of `Set.IsCrossAPIntersecting`. -/
theorem isCrossAPIntersecting_def (k n : ℕ) (𝒜 ℬ : Set (Finset (Fin n))) :
    𝒜.IsCrossAPIntersecting k n ℬ =
      (∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ ℬ → ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ A ∩ B) := rfl

/-- Logical characterization of `Set.IsCrossAPIntersecting`. -/
@[grind =] theorem isCrossAPIntersecting_iff {k n : ℕ} {𝒜 ℬ : Set (Finset (Fin n))} :
    𝒜.IsCrossAPIntersecting k n ℬ ↔
      ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ ℬ → ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ A ∩ B := Iff.rfl

/-- Self-cross-`k`-AP-intersection coincides with `Set.IsAPIntersecting`. -/
theorem isCrossAPIntersecting_self_iff {k n : ℕ} {ℱ : Set (Finset (Fin n))} :
    ℱ.IsCrossAPIntersecting k n ℱ ↔ ℱ.IsAPIntersecting k n := Iff.rfl

/-- Empty-left cross-`k`-AP-intersection. -/
@[simp] theorem isCrossAPIntersecting_empty_left (k n : ℕ) (ℬ : Set (Finset (Fin n))) :
    (∅ : Set (Finset (Fin n))).IsCrossAPIntersecting k n ℬ := fun _ hA ↦ (notMem_empty _ hA).elim

/-- Empty-right cross-`k`-AP-intersection. -/
@[simp] theorem isCrossAPIntersecting_empty_right (k n : ℕ) (𝒜 : Set (Finset (Fin n))) :
    𝒜.IsCrossAPIntersecting k n (∅ : Set (Finset (Fin n))) :=
  fun _ _ _ hB ↦ (notMem_empty _ hB).elim

/-- Symmetry of `Set.IsCrossAPIntersecting`. -/
theorem IsCrossAPIntersecting.symm {k n : ℕ} {𝒜 ℬ : Set (Finset (Fin n))}
    (h : 𝒜.IsCrossAPIntersecting k n ℬ) : ℬ.IsCrossAPIntersecting k n 𝒜 := fun _ hB _ hA ↦ by
  rcases h hA hB with ⟨Q, hQ, hQsub⟩; exact ⟨Q, hQ, by rwa [Finset.inter_comm]⟩

/-- Passing to subfamilies preserves `Set.IsCrossAPIntersecting`. -/
theorem IsCrossAPIntersecting.anti {k n : ℕ} {𝒜 𝒜' ℬ ℬ' : Set (Finset (Fin n))}
    (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ' ⊆ ℬ) (h : 𝒜.IsCrossAPIntersecting k n ℬ) :
    𝒜'.IsCrossAPIntersecting k n ℬ' := fun _ hA _ hB ↦ h (h𝒜 hA) (hℬ hB)

/-- Up-closure invariance of `Set.IsCrossAPIntersecting`. -/
theorem IsCrossAPIntersecting.upperClosure {k n : ℕ} {𝒜 ℬ : Set (Finset (Fin n))}
    (h : 𝒜.IsCrossAPIntersecting k n ℬ) :
    IsCrossAPIntersecting k n
      {A : Finset (Fin n) | ∃ A₀ ∈ 𝒜, A₀ ⊆ A}
      {B : Finset (Fin n) | ∃ B₀ ∈ ℬ, B₀ ⊆ B} := by
  rintro A ⟨A₀, hA₀, hA₀A⟩ B ⟨B₀, hB₀, hB₀B⟩
  rcases h hA₀ hB₀ with ⟨Q, hQ, hQsub⟩
  exact ⟨Q, hQ, hQsub.trans (Finset.inter_subset_inter hA₀A hB₀B)⟩

/-- Up-closure invariance of `Set.IsAPIntersecting`. -/
theorem IsAPIntersecting.upperClosure {k n : ℕ} {ℱ : Set (Finset (Fin n))}
    (h : ℱ.IsAPIntersecting k n) :
    IsAPIntersecting k n {A : Finset (Fin n) | ∃ A₀ ∈ ℱ, A₀ ⊆ A} :=
  IsCrossAPIntersecting.upperClosure h

/-- A family `ℱ : Set (Finset ℕ)` is `k`-AP-intersecting on `[1, n]`. -/
def IsAPIntersectingIcc (k n : ℕ) (ℱ : Set (Finset ℕ)) : Prop :=
  (∀ A ∈ ℱ, A ⊆ Finset.Icc 1 n) ∧
    ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → ∃ Q ∈ Finset.arithProgs n k, Q ⊆ A ∩ B

/-- Definitional unfolding of `Set.IsAPIntersectingIcc`. -/
theorem isAPIntersectingIcc_def (k n : ℕ) (ℱ : Set (Finset ℕ)) :
    ℱ.IsAPIntersectingIcc k n = ((∀ A ∈ ℱ, A ⊆ Finset.Icc 1 n) ∧
      ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → ∃ Q ∈ Finset.arithProgs n k, Q ⊆ A ∩ B) := rfl

/-- Logical characterization of `Set.IsAPIntersectingIcc`. -/
@[grind =] theorem isAPIntersectingIcc_iff {k n : ℕ} {ℱ : Set (Finset ℕ)} :
    ℱ.IsAPIntersectingIcc k n ↔ (∀ A ∈ ℱ, A ⊆ Finset.Icc 1 n) ∧
      ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → ∃ Q ∈ Finset.arithProgs n k, Q ⊆ A ∩ B := Iff.rfl

/-- A pair `(𝒜, ℬ)` is cross-`k`-AP-intersecting on `[1, n]`. -/
def IsCrossAPIntersectingIcc (k n : ℕ) (𝒜 ℬ : Set (Finset ℕ)) : Prop :=
  (∀ A ∈ 𝒜, A ⊆ Finset.Icc 1 n) ∧ (∀ B ∈ ℬ, B ⊆ Finset.Icc 1 n) ∧
    ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ ℬ → ∃ Q ∈ Finset.arithProgs n k, Q ⊆ A ∩ B

/-- Definitional unfolding of `Set.IsCrossAPIntersectingIcc`. -/
theorem isCrossAPIntersectingIcc_def (k n : ℕ) (𝒜 ℬ : Set (Finset ℕ)) :
    𝒜.IsCrossAPIntersectingIcc k n ℬ = ((∀ A ∈ 𝒜, A ⊆ Finset.Icc 1 n) ∧
      (∀ B ∈ ℬ, B ⊆ Finset.Icc 1 n) ∧
      ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ ℬ → ∃ Q ∈ Finset.arithProgs n k, Q ⊆ A ∩ B) := rfl

/-- Logical characterization of `Set.IsCrossAPIntersectingIcc`. -/
@[grind =] theorem isCrossAPIntersectingIcc_iff {k n : ℕ} {𝒜 ℬ : Set (Finset ℕ)} :
    𝒜.IsCrossAPIntersectingIcc k n ℬ ↔ (∀ A ∈ 𝒜, A ⊆ Finset.Icc 1 n) ∧
      (∀ B ∈ ℬ, B ⊆ Finset.Icc 1 n) ∧
      ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ ℬ → ∃ Q ∈ Finset.arithProgs n k, Q ⊆ A ∩ B := Iff.rfl

/-- Bridge from `Set.IsCrossAPIntersectingIcc` to `Set.IsCrossAPIntersecting`. -/
theorem isCrossAPIntersectingIcc_iff_image_finSubsetOfIccOne {k n : ℕ} {𝒜 ℬ : Set (Finset ℕ)} :
    𝒜.IsCrossAPIntersectingIcc k n ℬ ↔
      (∀ A ∈ 𝒜, A ⊆ Finset.Icc 1 n) ∧ (∀ B ∈ ℬ, B ⊆ Finset.Icc 1 n) ∧
        (Finset.finSubsetOfIccOne n '' 𝒜).IsCrossAPIntersecting k n
          (Finset.finSubsetOfIccOne n '' ℬ) := by
  rw [isCrossAPIntersectingIcc_iff, isCrossAPIntersecting_iff]
  refine and_congr_right fun h𝒜 ↦ and_congr_right fun hℬ ↦ ⟨?_, ?_⟩
  · rintro h _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    rcases h hA hB with ⟨Q, hQ, hQsub⟩
    refine ⟨Finset.finSubsetOfIccOne n Q, (Finset.mem_arithProgsFin_finSubsetOfIccOne_iff
      (Finset.subset_Icc_of_mem_arithProgs hQ)).mpr hQ, ?_⟩
    rw [← Finset.finSubsetOfIccOne_inter]; exact Finset.finSubsetOfIccOne_mono hQsub
  · intro h A hA B hB
    rcases h (mem_image_of_mem _ hA) (mem_image_of_mem _ hB) with ⟨Q, hQ, hQsub⟩
    refine ⟨Finset.iccOneOfFinSubset n Q, Finset.mem_arithProgs_iccOneOfFinSubset_iff.mpr hQ, ?_⟩
    have himg := Finset.image_subset_image (f := fun i : Fin n ↦ i.val + 1) hQsub
    change Finset.iccOneOfFinSubset n Q ⊆ Finset.iccOneOfFinSubset n _ at himg
    rwa [Finset.iccOneOfFinSubset_inter, Finset.iccOneOfFinSubset_finSubsetOfIccOne (h𝒜 A hA),
      Finset.iccOneOfFinSubset_finSubsetOfIccOne (hℬ B hB)] at himg

/-- Bridge from `Set.IsAPIntersectingIcc` to `Set.IsAPIntersecting`. -/
theorem isAPIntersectingIcc_iff_image_finSubsetOfIccOne {k n : ℕ} {ℱ : Set (Finset ℕ)} :
    ℱ.IsAPIntersectingIcc k n ↔ (∀ A ∈ ℱ, A ⊆ Finset.Icc 1 n) ∧
      (Finset.finSubsetOfIccOne n '' ℱ).IsAPIntersecting k n := by
  have h := isCrossAPIntersectingIcc_iff_image_finSubsetOfIccOne
    (k := k) (n := n) (𝒜 := ℱ) (ℬ := ℱ)
  rw [isCrossAPIntersectingIcc_def, isCrossAPIntersecting_def] at h
  rw [isAPIntersectingIcc_def, isAPIntersecting_def]
  exact ⟨fun h1 ↦ ⟨h1.1, (h.mp ⟨h1.1, h1.1, h1.2⟩).2.2⟩,
    fun h1 ↦ ⟨h1.1, (h.mpr ⟨h1.1, h1.1, h1.2⟩).2.2⟩⟩

/-- `Set.IsCrossAPIntersectingIcc` equivalence for `Finset.iccOneOfFinSubset`. -/
theorem isCrossAPIntersectingIcc_image_iccOneOfFinSubset_iff {k n : ℕ}
    {𝒜 ℬ : Set (Finset (Fin n))} :
    (Finset.iccOneOfFinSubset n '' 𝒜).IsCrossAPIntersectingIcc k n
        (Finset.iccOneOfFinSubset n '' ℬ) ↔ 𝒜.IsCrossAPIntersecting k n ℬ := by
  rw [isCrossAPIntersectingIcc_iff_image_finSubsetOfIccOne]
  have hsub : ∀ 𝒞 : Set (Finset (Fin n)), ∀ C ∈ Finset.iccOneOfFinSubset n '' 𝒞,
      C ⊆ Finset.Icc 1 n := by rintro 𝒞 _ ⟨C, _, rfl⟩; exact Finset.iccOneOfFinSubset_subset_Icc n C
  have himg : ∀ 𝒞 : Set (Finset (Fin n)),
      Finset.finSubsetOfIccOne n '' (Finset.iccOneOfFinSubset n '' 𝒞) = 𝒞 := fun 𝒞 ↦ by ext; simp
  rw [himg 𝒜, himg ℬ]; exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hsub 𝒜, hsub ℬ, h⟩⟩

/-- `Set.IsAPIntersectingIcc` equivalence for `Finset.iccOneOfFinSubset`. -/
theorem isAPIntersectingIcc_image_iccOneOfFinSubset_iff {k n : ℕ} {ℱ : Set (Finset (Fin n))} :
    (Finset.iccOneOfFinSubset n '' ℱ).IsAPIntersectingIcc k n ↔ ℱ.IsAPIntersecting k n := by
  have h := isCrossAPIntersectingIcc_image_iccOneOfFinSubset_iff
    (k := k) (n := n) (𝒜 := ℱ) (ℬ := ℱ)
  rw [isCrossAPIntersectingIcc_def, isCrossAPIntersecting_def] at h
  rw [isAPIntersectingIcc_def, isAPIntersecting_def]
  exact ⟨fun h1 ↦ h.mp ⟨h1.1, h1.1, h1.2⟩,
    fun h1 ↦ ⟨(h.mpr h1).1, (h.mpr h1).2.2⟩⟩

end APIntersecting
end Set

namespace Finset

section ComplementDuality

/-- `ℬ.image compl` is downward closed (`IsLowerSet`) iff `ℬ` is upward closed (`IsUpperSet`). -/
theorem isLowerSet_image_compl_iff {α : Type*} [Fintype α] [DecidableEq α]
    (ℬ : Finset (Finset α)) :
    IsLowerSet ((ℬ.image compl : Finset (Finset α)) : Set (Finset α)) ↔
      IsUpperSet (ℬ : Set (Finset α)) := by
  constructor
  · intro hlow B C hBC hB
    have hBc : Bᶜ ∈ (ℬ.image compl : Finset (Finset α)) := mem_image_of_mem compl hB
    obtain ⟨D, hD, hDc⟩ := mem_image.mp (mem_coe.mp (hlow (compl_subset_compl.mpr hBC) hBc))
    exact (compl_injective hDc.symm) ▸ hD
  · intro hup X Y hYX hX
    rcases mem_image.mp (mem_coe.mp hX) with ⟨B, hB, rfl⟩
    exact mem_coe.mpr (mem_image.mpr ⟨Yᶜ, mem_coe.mp (hup (subset_compl_comm.mp hYX) hB),
      compl_compl Y⟩)

/-- A set `A ∩ B` contains a `k`-AP iff `A \ Bᶜ` contains a `k`-AP. -/
theorem exists_arithProgsFin_subset_inter_iff_sdiff_compl {k n : ℕ} (A B : Finset (Fin n)) :
    (∃ Q ∈ arithProgsFin n k, Q ⊆ A ∩ B) ↔ (∃ Q ∈ arithProgsFin n k, Q ⊆ A \ Bᶜ) := by
  rw [sdiff_compl]

/-- Cross-`k`-AP intersection against `ℬ.image compl` reduces to progressions in `A \ B`. -/
theorem isCrossAPIntersecting_image_compl_iff {k n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))} :
    (𝒜 : Set (Finset (Fin n))).IsCrossAPIntersecting k n
        ((ℬ.image compl : Finset (Finset (Fin n))) : Set (Finset (Fin n))) ↔
      ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ∃ Q ∈ arithProgsFin n k, Q ⊆ A \ B := by
  rw [Set.isCrossAPIntersecting_iff]
  refine ⟨fun h A hA B hB ↦ ?_, fun h A hA C hC ↦ ?_⟩
  · rcases h (mem_coe.mpr hA) (mem_coe.mpr (mem_image_of_mem compl hB)) with ⟨Q, hQ, hQsub⟩
    exact ⟨Q, hQ, by rwa [sdiff_eq_inter_compl]⟩
  · rcases mem_image.mp (mem_coe.mp hC) with ⟨B, hB, rfl⟩
    rcases h A (mem_coe.mp hA) B hB with ⟨Q, hQ, hQsub⟩
    exact ⟨Q, hQ, by rwa [sdiff_eq_inter_compl] at hQsub⟩

end ComplementDuality

/-! ### 5. Extremal densities and asymptotic inequalities -/

section ExtremalDensities

/-- The maximum uniform cube measure `m_{k, n}` of a `k`-AP-intersecting family in `Fin n`. -/
noncomputable def apIntersectingMaxDensity (k n : ℕ) : ℝ :=
  sSup (uniformCubeMeasure n ''
    {ℱ : Finset (Finset (Fin n)) | (ℱ : Set (Finset (Fin n))).IsAPIntersecting k n})

/-- Definitional unfolding of `Finset.apIntersectingMaxDensity`. -/
theorem apIntersectingMaxDensity_def (k n : ℕ) : apIntersectingMaxDensity k n = sSup
    (uniformCubeMeasure n ''
      {ℱ : Finset (Finset (Fin n)) | (ℱ : Set (Finset (Fin n))).IsAPIntersecting k n}) := rfl

private lemma apIntersecting_bddAbove (k n : ℕ) : BddAbove (uniformCubeMeasure n ''
    {ℱ : Finset (Finset (Fin n)) | (ℱ : Set (Finset (Fin n))).IsAPIntersecting k n}) :=
  ⟨1, by rintro _ ⟨ℱ, _, rfl⟩; exact uniformCubeMeasure_le_one n ℱ⟩

/-- Every `k`-AP-intersecting family on `Fin n` has uniform measure `≤ m_{k, n}`. -/
theorem uniformCubeMeasure_le_apIntersectingMaxDensity {k n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).IsAPIntersecting k n) :
    uniformCubeMeasure n ℱ ≤ apIntersectingMaxDensity k n :=
  le_csSup (apIntersecting_bddAbove k n) ⟨ℱ, hℱ, rfl⟩

/-- Attainment of `Finset.apIntersectingMaxDensity k n`. -/
theorem exists_eq_apIntersectingMaxDensity (k n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), (ℱ : Set (Finset (Fin n))).IsAPIntersecting k n ∧
      uniformCubeMeasure n ℱ = apIntersectingMaxDensity k n := by
  classical
  let S := Finset.univ.filter fun ℱ : Finset (Finset (Fin n)) ↦
    (ℱ : Set (Finset (Fin n))).IsAPIntersecting k n
  obtain ⟨ℱ, hℱS, hmax⟩ := Finset.exists_max_image S (uniformCubeMeasure n)
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
  have hℱ := (mem_filter.mp hℱS).2
  refine ⟨ℱ, hℱ, le_antisymm (uniformCubeMeasure_le_apIntersectingMaxDensity hℱ)
    (csSup_le ⟨0, ∅, by simp, uniformCubeMeasure_empty n⟩ ?_)⟩
  rintro _ ⟨𝒢, h𝒢, rfl⟩; exact hmax 𝒢 (mem_filter.mpr ⟨mem_univ _, h𝒢⟩)

/-- `Finset.apIntersectingMaxDensity` is nonnegative. -/
theorem apIntersectingMaxDensity_nonneg (k n : ℕ) : 0 ≤ apIntersectingMaxDensity k n := by
  obtain ⟨ℱ, _, hEq⟩ := exists_eq_apIntersectingMaxDensity k n
  exact hEq ▸ uniformCubeMeasure_nonneg n ℱ

/-- `Finset.apIntersectingMaxDensity` is at most `1`. -/
theorem apIntersectingMaxDensity_le_one (k n : ℕ) : apIntersectingMaxDensity k n ≤ 1 := by
  obtain ⟨ℱ, _, hEq⟩ := exists_eq_apIntersectingMaxDensity k n
  exact hEq ▸ uniformCubeMeasure_le_one n ℱ

/-- For `1 ≤ k`, `apIntersectingMaxDensity k n ≤ 1 / 2`. -/
theorem apIntersectingMaxDensity_le_half {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    apIntersectingMaxDensity k n ≤ 1 / 2 := by
  obtain ⟨ℱ, hℱ, hEq⟩ := exists_eq_apIntersectingMaxDensity k n
  rw [← hEq, uniformCubeMeasure_def, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hint : (ℱ : Set (Finset (Fin n))).Intersecting := hℱ.intersecting hk
  have hdisj : Disjoint ℱ (ℱ.image compl) := disjoint_left.mpr fun A hA himg ↦ by
    rcases mem_image.mp himg with ⟨B, hB, rfl⟩; exact hint hB hA disjoint_compl_right
  have hle : 2 * #ℱ ≤ 2 ^ n := calc
    2 * #ℱ = #ℱ + #(ℱ.image compl) := by
      rw [card_image_of_injective _ compl_injective, two_mul]
    _ = #(ℱ ∪ ℱ.image compl) := (card_union_of_disjoint hdisj).symm
    _ ≤ #(Finset.univ : Finset (Finset (Fin n))) := card_le_univ _
    _ = 2 ^ n := by simp
  have hle_real : (2 : ℝ) * (#ℱ : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hle
  linarith

/-- Monotonicity of `m_{k, n}` in `n`: `m ≤ n → m_{k, m} ≤ m_{k, n}`. -/
theorem apIntersectingMaxDensity_mono (k : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    apIntersectingMaxDensity k m ≤ apIntersectingMaxDensity k n := by
  classical
  obtain ⟨ℱ, hℱ, hEq⟩ := exists_eq_apIntersectingMaxDensity k m
  let restrict : Finset (Fin n) → Finset (Fin m) :=
    fun A ↦ Finset.univ.filter (fun i : Fin m ↦ Fin.castLE hmn i ∈ A)
  let ℱ' : Finset (Finset (Fin n)) := Finset.univ.filter (fun A ↦ restrict A ∈ ℱ)
  have hℱ' : (ℱ' : Set (Finset (Fin n))).IsAPIntersecting k n := by
    intro A hA B hB
    rcases hℱ (mem_filter.mp (mem_coe.mp hA)).2 (mem_filter.mp (mem_coe.mp hB)).2 with
      ⟨Q, hQ, hQsub⟩
    rcases mem_arithProgsFin.mp hQ with ⟨hk, a, d, hd, ham, rfl⟩
    refine ⟨arithProgFin n a d k,
      mem_arithProgsFin.mpr ⟨hk, a, d, hd, lt_of_lt_of_le ham hmn, rfl⟩, fun j hj ↦ ?_⟩
    rcases mem_arithProgFin.mp hj with ⟨t, ht, hjt⟩
    have hjm : j.val < m := lt_of_le_of_lt (hjt ▸ Nat.add_le_add_left
      (Nat.mul_le_mul_right d (by omega)) a) ham
    have hiAB := mem_inter.mp (hQsub (mem_arithProgFin.mpr ⟨t, ht, hjt⟩ :
      (⟨j.val, hjm⟩ : Fin m) ∈ arithProgFin m a d k))
    exact mem_inter.mpr ⟨(mem_filter.mp hiAB.1).2, (mem_filter.mp hiAB.2).2⟩
  let T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ m ≤ j.val)
  have hT_compl : T = ((Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hmn))ᶜ := by
    ext j; simp only [T, mem_filter, mem_univ, true_and, mem_compl, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hjm ⟨i, hij⟩ ↦ absurd (hij ▸ i.isLt : j.val < m) (by omega), fun hnot ↦ by
      by_contra hlt; push Not at hlt; exact hnot ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩⟩
  have hTcard : #T = n - m := by
    rw [hT_compl, card_compl, card_map, card_univ, Fintype.card_fin, Fintype.card_fin]
  have hres : ∀ (B : Finset (Fin m)) (C : Finset (Fin n)), C ⊆ T →
      restrict (B.map (Fin.castLEEmb hmn) ∪ C) = B := fun B C hC ↦ by
    ext i; simp only [restrict, mem_filter, mem_univ, true_and, mem_union, mem_map,
      Fin.castLEEmb_apply]
    refine ⟨?_, fun hi ↦ Or.inl ⟨i, hi, rfl⟩⟩
    rintro (⟨j, hj, hij⟩ | hiT)
    · exact (Fin.ext (by simpa [Fin.ext_iff] using hij) : j = i) ▸ hj
    · exact absurd i.isLt (by have hm := (mem_filter.mp (hC hiT)).2; simp at hm; omega)
  have hbij : #ℱ' = #(ℱ ×ˢ T.powerset) := by
    refine card_nbij' (fun A ↦ (restrict A, A ∩ T))
      (fun p ↦ p.1.map (Fin.castLEEmb hmn) ∪ p.2)
      (fun A hA ↦ mem_coe.mpr (mem_product.mpr ⟨(mem_filter.mp (mem_coe.mp hA)).2,
        mem_powerset.mpr inter_subset_right⟩))
      (fun p hp ↦ by
        rcases mem_product.mp (mem_coe.mp hp) with ⟨hp1, hp2⟩
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
          by rwa [hres p.1 p.2 (mem_powerset.mp hp2)]⟩))
      (fun A _ ↦ by
        ext j; simp only [restrict, mem_union, mem_map, Fin.castLEEmb_apply, mem_filter,
          mem_univ, true_and, mem_inter, T]
        by_cases hjm : j.val < m
        · exact ⟨fun h ↦ h.elim (fun ⟨_, hi, hij⟩ ↦ hij ▸ hi) (fun h ↦ absurd hjm (by omega)),
            fun hjA ↦ Or.inl ⟨⟨j.val, hjm⟩, hjA, rfl⟩⟩
        · exact ⟨fun h ↦ h.elim (fun ⟨i, _, hij⟩ ↦ absurd (by rw [← hij]; exact i.isLt) hjm)
            (fun h ↦ h.1), fun hjA ↦ Or.inr ⟨hjA, by omega⟩⟩)
      (fun p hp ↦ by
        rcases mem_product.mp (mem_coe.mp hp) with ⟨_, hp2⟩
        have hC := mem_powerset.mp hp2
        refine Prod.ext (hres p.1 p.2 hC) ?_
        ext j; simp only [mem_inter, mem_union, mem_map, Fin.castLEEmb_apply]
        exact ⟨fun ⟨h, hjT⟩ ↦ h.elim (fun ⟨i, _, hij⟩ ↦ by
          have := (mem_filter.mp hjT).2; have hlt : j.val < m := by rw [← hij]; exact i.isLt
          omega) id, fun hj ↦ ⟨Or.inr hj, hC hj⟩⟩)
  have hcard : #ℱ' = #ℱ * 2 ^ (n - m) := by rw [hbij, card_product, card_powerset, hTcard]
  have hmeas : uniformCubeMeasure n ℱ' = uniformCubeMeasure m ℱ := by
    rw [uniformCubeMeasure_def, uniformCubeMeasure_def, hcard, Nat.cast_mul, Nat.cast_pow,
      show (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) by rw [← pow_add, Nat.add_sub_of_le hmn]]
    have hpow : (2 : ℝ) ^ (n - m) ≠ 0 := by positivity
    push_cast; field_simp
  exact hEq.symm.trans_le (hmeas.symm.trans_le (uniformCubeMeasure_le_apIntersectingMaxDensity hℱ'))

/-- The asymptotic extremal density `m_k = ⨆ n, m_{k, n}`. -/
noncomputable def apIntersectingLimitDensity (k : ℕ) : ℝ :=
  ⨆ n : ℕ, apIntersectingMaxDensity k n

/-- Definitional unfolding of `Finset.apIntersectingLimitDensity`. -/
theorem apIntersectingLimitDensity_def (k : ℕ) :
    apIntersectingLimitDensity k = ⨆ n : ℕ, apIntersectingMaxDensity k n := rfl

private lemma bddAbove_range_apIntersectingMaxDensity (k : ℕ) :
    BddAbove (Set.range (apIntersectingMaxDensity k)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact apIntersectingMaxDensity_le_one k n⟩

/-- Convergence `m_{k, n} → m_k` as `n → ∞`. -/
theorem tendsto_apIntersectingMaxDensity (k : ℕ) :
    Filter.Tendsto (apIntersectingMaxDensity k) Filter.atTop
      (nhds (apIntersectingLimitDensity k)) :=
  tendsto_atTop_ciSup (fun _ _ h ↦ apIntersectingMaxDensity_mono k h)
    (bddAbove_range_apIntersectingMaxDensity k)

/-- `apIntersectingMaxDensity k n ≤ apIntersectingLimitDensity k`. -/
theorem apIntersectingMaxDensity_le_apIntersectingLimitDensity (k n : ℕ) :
    apIntersectingMaxDensity k n ≤ apIntersectingLimitDensity k :=
  le_ciSup (bddAbove_range_apIntersectingMaxDensity k) n

/-- `Finset.apIntersectingLimitDensity` is nonnegative. -/
theorem apIntersectingLimitDensity_nonneg (k : ℕ) : 0 ≤ apIntersectingLimitDensity k :=
  (apIntersectingMaxDensity_nonneg k 0).trans
    (apIntersectingMaxDensity_le_apIntersectingLimitDensity k 0)

/-- For `1 ≤ k`, `apIntersectingLimitDensity k ≤ 1 / 2`. -/
theorem apIntersectingLimitDensity_le_half {k : ℕ} (hk : 1 ≤ k) :
    apIntersectingLimitDensity k ≤ 1 / 2 :=
  ciSup_le fun n ↦ apIntersectingMaxDensity_le_half hk n

/-- The maximum product density `\widetilde{m}_{k, n}` of a cross-`k`-AP-intersecting pair
`(𝒜, ℬ)` on `Fin n`. -/
noncomputable def crossAPIntersectingMaxDensity (k n : ℕ) : ℝ :=
  sSup ((fun p : Finset (Finset (Fin n)) × Finset (Finset (Fin n)) ↦
    uniformCubeMeasure n p.1 * uniformCubeMeasure n p.2) ''
      {p | (p.1 : Set (Finset (Fin n))).IsCrossAPIntersecting k n
        (p.2 : Set (Finset (Fin n)))})

/-- Definitional unfolding of `Finset.crossAPIntersectingMaxDensity`. -/
theorem crossAPIntersectingMaxDensity_def (k n : ℕ) : crossAPIntersectingMaxDensity k n =
    sSup ((fun p : Finset (Finset (Fin n)) × Finset (Finset (Fin n)) ↦
      uniformCubeMeasure n p.1 * uniformCubeMeasure n p.2) ''
        {p | (p.1 : Set (Finset (Fin n))).IsCrossAPIntersecting k n
          (p.2 : Set (Finset (Fin n)))}) := rfl

private lemma crossAPIntersecting_bddAbove (k n : ℕ) :
    BddAbove ((fun p : Finset (Finset (Fin n)) × Finset (Finset (Fin n)) ↦
      uniformCubeMeasure n p.1 * uniformCubeMeasure n p.2) ''
        {p | (p.1 : Set (Finset (Fin n))).IsCrossAPIntersecting k n
          (p.2 : Set (Finset (Fin n)))}) :=
  ⟨1, by rintro _ ⟨p, _, rfl⟩; exact (mul_le_mul_of_nonneg_right (uniformCubeMeasure_le_one n p.1)
    (uniformCubeMeasure_nonneg n p.2)).trans (by simpa using uniformCubeMeasure_le_one n p.2)⟩

/-- Every cross-`k`-AP-intersecting pair `(𝒜, ℬ)` satisfies `μ(𝒜) * μ(ℬ) ≤ \widetilde{m}_{k, n}`.
-/
theorem mul_uniformCubeMeasure_le_crossAPIntersectingMaxDensity {k n : ℕ}
    {𝒜 ℬ : Finset (Finset (Fin n))}
    (h : (𝒜 : Set (Finset (Fin n))).IsCrossAPIntersecting k n (ℬ : Set (Finset (Fin n)))) :
    uniformCubeMeasure n 𝒜 * uniformCubeMeasure n ℬ ≤ crossAPIntersectingMaxDensity k n :=
  le_csSup (crossAPIntersecting_bddAbove k n) ⟨(𝒜, ℬ), h, rfl⟩

/-- Attainment of `Finset.crossAPIntersectingMaxDensity k n`. -/
theorem exists_eq_crossAPIntersectingMaxDensity (k n : ℕ) :
    ∃ 𝒜 ℬ : Finset (Finset (Fin n)),
      (𝒜 : Set (Finset (Fin n))).IsCrossAPIntersecting k n (ℬ : Set (Finset (Fin n))) ∧
        uniformCubeMeasure n 𝒜 * uniformCubeMeasure n ℬ = crossAPIntersectingMaxDensity k n := by
  classical
  let S := Finset.univ.filter fun p : Finset (Finset (Fin n)) × Finset (Finset (Fin n)) ↦
    (p.1 : Set (Finset (Fin n))).IsCrossAPIntersecting k n (p.2 : Set (Finset (Fin n)))
  obtain ⟨p, hpS, hmax⟩ := Finset.exists_max_image S
    (fun q ↦ uniformCubeMeasure n q.1 * uniformCubeMeasure n q.2)
    ⟨(∅, ∅), mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
  have hp := (mem_filter.mp hpS).2
  refine ⟨p.1, p.2, hp, le_antisymm (mul_uniformCubeMeasure_le_crossAPIntersectingMaxDensity hp)
    (csSup_le ⟨0, (∅, ∅), by simp, by simp⟩ ?_)⟩
  rintro _ ⟨q, hq, rfl⟩; exact hmax q (mem_filter.mpr ⟨mem_univ _, hq⟩)

/-- `Finset.crossAPIntersectingMaxDensity` is nonnegative. -/
theorem crossAPIntersectingMaxDensity_nonneg (k n : ℕ) :
    0 ≤ crossAPIntersectingMaxDensity k n := by
  obtain ⟨𝒜, ℬ, _, hEq⟩ := exists_eq_crossAPIntersectingMaxDensity k n
  exact hEq ▸ mul_nonneg (uniformCubeMeasure_nonneg n 𝒜) (uniformCubeMeasure_nonneg n ℬ)

/-- `Finset.crossAPIntersectingMaxDensity` is at most `1`. -/
theorem crossAPIntersectingMaxDensity_le_one (k n : ℕ) :
    crossAPIntersectingMaxDensity k n ≤ 1 := by
  obtain ⟨𝒜, ℬ, _, hEq⟩ := exists_eq_crossAPIntersectingMaxDensity k n; rw [← hEq]
  exact (mul_le_mul_of_nonneg_right (uniformCubeMeasure_le_one n 𝒜)
    (uniformCubeMeasure_nonneg n ℬ)).trans (by simpa using uniformCubeMeasure_le_one n ℬ)

/-- The supremum `\widetilde{m}_k := ⨆ n ≥ 1, \widetilde{m}_{k, n}`. -/
noncomputable def crossAPIntersectingSupDensity (k : ℕ) : ℝ :=
  ⨆ n : {n : ℕ // 1 ≤ n}, crossAPIntersectingMaxDensity k n.val

/-- Definitional unfolding of `Finset.crossAPIntersectingSupDensity`. -/
theorem crossAPIntersectingSupDensity_def (k : ℕ) : crossAPIntersectingSupDensity k =
    ⨆ n : {n : ℕ // 1 ≤ n}, crossAPIntersectingMaxDensity k n.val := rfl

private lemma bddAbove_range_crossAPIntersectingMaxDensity (k : ℕ) :
    BddAbove (Set.range fun n : {n : ℕ // 1 ≤ n} ↦ crossAPIntersectingMaxDensity k n.val) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact crossAPIntersectingMaxDensity_le_one k n.val⟩

/-- Every `\widetilde{m}_{k, n}` (`1 ≤ n`) is at most `\widetilde{m}_k`. -/
theorem crossAPIntersectingMaxDensity_le_crossAPIntersectingSupDensity (k : ℕ) {n : ℕ}
    (hn : 1 ≤ n) : crossAPIntersectingMaxDensity k n ≤ crossAPIntersectingSupDensity k :=
  le_ciSup (bddAbove_range_crossAPIntersectingMaxDensity k) ⟨n, hn⟩

/-- `Finset.crossAPIntersectingSupDensity` is nonnegative. -/
theorem crossAPIntersectingSupDensity_nonneg (k : ℕ) : 0 ≤ crossAPIntersectingSupDensity k :=
  (crossAPIntersectingMaxDensity_nonneg k 1).trans
    (crossAPIntersectingMaxDensity_le_crossAPIntersectingSupDensity k le_rfl)

/-- `Finset.crossAPIntersectingSupDensity` is at most `1`. -/
theorem crossAPIntersectingSupDensity_le_one (k : ℕ) : crossAPIntersectingSupDensity k ≤ 1 :=
  have : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩
  ciSup_le fun n ↦ crossAPIntersectingMaxDensity_le_one k n.val

/-- `apIntersectingMaxDensity k n ^ 2 ≤ crossAPIntersectingMaxDensity k n`. -/
theorem apIntersectingMaxDensity_sq_le_crossAPIntersectingMaxDensity (k n : ℕ) :
    apIntersectingMaxDensity k n ^ 2 ≤ crossAPIntersectingMaxDensity k n := by
  obtain ⟨ℱ, hℱ, hEq⟩ := exists_eq_apIntersectingMaxDensity k n; rw [← hEq, sq]
  exact mul_uniformCubeMeasure_le_crossAPIntersectingMaxDensity hℱ

/-- Asymptotic cross-AP bound `m_k ≤ √(\widetilde{m}_k)`. -/
theorem apIntersectingLimitDensity_le_sqrt_crossAPIntersectingSupDensity (k : ℕ) :
    apIntersectingLimitDensity k ≤ Real.sqrt (crossAPIntersectingSupDensity k) := by
  refine Real.le_sqrt_of_sq_le (le_of_tendsto ((tendsto_apIntersectingMaxDensity k).pow 2) ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (apIntersectingMaxDensity_sq_le_crossAPIntersectingMaxDensity k n).trans
    (crossAPIntersectingMaxDensity_le_crossAPIntersectingSupDensity k hn)

/-- Star lower bound: for `1 ≤ k ≤ n`, `(2 : ℝ)⁻¹ ^ k ≤ m_{k, n}`. -/
theorem pow_neg_le_apIntersectingMaxDensity {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (2 : ℝ)⁻¹ ^ k ≤ apIntersectingMaxDensity k n := by
  let ℱ : Finset (Finset (Fin k)) := {Finset.univ}
  have hℱ : (ℱ : Set (Finset (Fin k))).IsAPIntersecting k k := fun A hA B hB ↦ by
    rw [Finset.mem_coe, Finset.mem_singleton] at hA hB; subst hA hB
    exact ⟨arithProgFin k 0 1 k, mem_arithProgsFin.mpr ⟨hk, 0, 1, le_rfl, by omega, rfl⟩,
      by simp⟩
  have hval : uniformCubeMeasure k ℱ = (2 : ℝ)⁻¹ ^ k := by
    simp [ℱ, uniformCubeMeasure_def, inv_pow]
  exact hval.symm.le.trans ((uniformCubeMeasure_le_apIntersectingMaxDensity hℱ).trans
    (apIntersectingMaxDensity_mono k hkn))

/-- Star lower bound: for `1 ≤ k`, `(2 : ℝ)⁻¹ ^ k ≤ m_k`. -/
theorem pow_neg_le_apIntersectingLimitDensity {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ)⁻¹ ^ k ≤ apIntersectingLimitDensity k :=
  (pow_neg_le_apIntersectingMaxDensity hk le_rfl).trans
    (apIntersectingMaxDensity_le_apIntersectingLimitDensity k k)

end ExtremalDensities

/-! ### 6. Canonical Simonovits–Sós Conjecture, base case, and witnesses -/

section SimonovitsSos

/-- The canonical open **Simonovits–Sós Conjecture** (1976): for every `n ≥ 3`, every
`3`-AP-intersecting family `ℱ` of subsets of `Fin n` satisfies `#ℱ ≤ 2 ^ (n - 3)`. -/
def SimonovitsSosConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ℱ : Finset (Finset (Fin n)),
    (ℱ : Set (Finset (Fin n))).IsAPIntersecting 3 n → #ℱ ≤ 2 ^ (n - 3)

/-- Definitional unfolding of `Finset.SimonovitsSosConjecture`. -/
theorem simonovitsSosConjecture_def : SimonovitsSosConjecture =
    (∀ n : ℕ, 3 ≤ n → ∀ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).IsAPIntersecting 3 n → #ℱ ≤ 2 ^ (n - 3)) := rfl

/-- Logical characterization of `Finset.SimonovitsSosConjecture`. -/
@[grind =] theorem simonovitsSosConjecture_iff : SimonovitsSosConjecture ↔
    ∀ n : ℕ, 3 ≤ n → ∀ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).IsAPIntersecting 3 n → #ℱ ≤ 2 ^ (n - 3) := Iff.rfl

/-- Equivalence between `Finset.SimonovitsSosConjecture` and its `[1, n]` formulation. -/
theorem simonovitsSosConjecture_iff_icc : SimonovitsSosConjecture ↔
    ∀ n : ℕ, 3 ≤ n → ∀ ℱ : Finset (Finset ℕ),
      (ℱ : Set (Finset ℕ)).IsAPIntersectingIcc 3 n → #ℱ ≤ 2 ^ (n - 3) := by
  rw [simonovitsSosConjecture_iff]; constructor
  · intro h n hn ℱ hℱ
    have hbridge := Set.isAPIntersectingIcc_iff_image_finSubsetOfIccOne.mp hℱ
    have himg : ((ℱ.image (finSubsetOfIccOne n) : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))) = finSubsetOfIccOne n '' (ℱ : Set (Finset ℕ)) := by simp
    have hcard : #(ℱ.image (finSubsetOfIccOne n)) = #ℱ := card_image_of_injOn fun A hA B hB hEq ↦ by
      have h1 := congrArg (iccOneOfFinSubset n) hEq
      rwa [iccOneOfFinSubset_finSubsetOfIccOne (hbridge.1 A (mem_coe.mp hA)),
        iccOneOfFinSubset_finSubsetOfIccOne (hbridge.1 B (mem_coe.mp hB))] at h1
    rw [← hcard]; exact h n hn _ (himg ▸ hbridge.2)
  · intro h n hn ℱ hℱ
    have himg : ((ℱ.image (iccOneOfFinSubset n) : Finset (Finset ℕ)) :
        Set (Finset ℕ)) = iccOneOfFinSubset n '' (ℱ : Set (Finset (Fin n))) := by simp
    have hℱ' := Set.isAPIntersectingIcc_image_iccOneOfFinSubset_iff.mpr hℱ
    have hcard : #(ℱ.image (iccOneOfFinSubset n)) = #ℱ :=
      card_image_of_injective ℱ fun A B hEq ↦ by simpa using congrArg (finSubsetOfIccOne n) hEq
    rw [← hcard]; exact h n hn _ (himg ▸ hℱ')

/-- Equivalence `SimonovitsSosConjecture ↔ apIntersectingLimitDensity 3 = 1 / 8`. -/
theorem simonovitsSosConjecture_iff_apIntersectingLimitDensity_eq :
    SimonovitsSosConjecture ↔ apIntersectingLimitDensity 3 = 1 / 8 := by
  constructor
  · intro h
    refine le_antisymm (ciSup_le fun n ↦ (apIntersectingMaxDensity_mono 3
      (le_max_left n 3)).trans ?_) ?_
    · obtain ⟨ℱ, hℱ, hEq⟩ := exists_eq_apIntersectingMaxDensity 3 (max n 3)
      rw [← hEq, uniformCubeMeasure_def, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hmul : 8 * #ℱ ≤ 2 ^ max n 3 := calc
        8 * #ℱ ≤ 2 ^ 3 * 2 ^ (max n 3 - 3) :=
          Nat.mul_le_mul_left 8 (h (max n 3) (le_max_right n 3) ℱ hℱ)
        _ = 2 ^ (3 + (max n 3 - 3)) := (pow_add 2 3 _).symm
        _ = 2 ^ max n 3 := by rw [Nat.add_sub_cancel' (le_max_right n 3)]
      have hmul_real : (8 : ℝ) * (#ℱ : ℝ) ≤ (2 : ℝ) ^ max n 3 := by exact_mod_cast hmul
      linarith
    · have hpow := pow_neg_le_apIntersectingLimitDensity (k := 3) (by omega)
      norm_num at hpow; exact hpow
  · intro hlim n hn ℱ hℱ
    have hmeas : uniformCubeMeasure n ℱ ≤ 1 / 8 :=
      (uniformCubeMeasure_le_apIntersectingMaxDensity hℱ).trans
        ((apIntersectingMaxDensity_le_apIntersectingLimitDensity 3 n).trans_eq hlim)
    rw [uniformCubeMeasure_def, div_le_div_iff₀ (by positivity) (by norm_num)] at hmeas
    have hpow : (2 : ℝ) ^ n = 8 * (2 : ℝ) ^ (n - 3) := by
      calc (2 : ℝ) ^ n = (2 : ℝ) ^ (3 + (n - 3)) := by rw [Nat.add_sub_cancel' hn]
        _ = 8 * (2 : ℝ) ^ (n - 3) := by rw [pow_add]; norm_num
    rw [hpow] at hmeas
    exact_mod_cast (by push_cast; linarith : (#ℱ : ℝ) ≤ ((2 ^ (n - 3) : ℕ) : ℝ))

/-- Base case `n = 3`: every `3`-AP-intersecting family on `Fin 3` has cardinality `≤ 1`. -/
theorem simonovitsSos_three {ℱ : Finset (Finset (Fin 3))}
    (hℱ : (ℱ : Set (Finset (Fin 3))).IsAPIntersecting 3 3) : #ℱ ≤ 1 := by
  have hsub : ℱ ⊆ {Finset.univ} := fun A hA ↦ by
    rcases hℱ (mem_coe.mpr hA) (mem_coe.mpr hA) with ⟨Q, hQ, hQsub⟩
    rcases mem_arithProgsFin.mp hQ with ⟨_, a, d, hd, han, rfl⟩
    have ha0 : a = 0 := by omega
    have hd1 : d = 1 := by omega
    subst ha0 hd1
    have huniv : Finset.univ ⊆ arithProgFin 3 0 1 3 := fun i _ ↦
      mem_arithProgFin.mpr ⟨i.val, i.isLt, by simp⟩
    exact mem_singleton.mpr (Subset.antisymm (subset_univ A)
      (huniv.trans (hQsub.trans inter_subset_left)))
  exact (card_le_card hsub).trans_eq (card_singleton _)

/-- Equality witness for `n = 3`: `{Finset.univ}` is `3`-AP-intersecting with size `1`. -/
theorem isAPIntersecting_singleton_univ :
    (({Finset.univ} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))).IsAPIntersecting 3 3 ∧
      #({Finset.univ} : Finset (Finset (Fin 3))) = 2 ^ (3 - 3) := by
  refine ⟨fun A hA B hB ↦ ?_, by simp⟩
  rw [mem_coe, mem_singleton] at hA hB; subst hA hB
  exact ⟨arithProgFin 3 0 1 3, mem_arithProgsFin.mpr ⟨by omega, 0, 1, le_rfl, by omega, rfl⟩,
    subset_univ _⟩

/-- General attainment witness for `n ≥ 3`: `{F | {0, 1, 2} ⊆ F}` is `3`-AP-intersecting with
cardinality `2 ^ (n - 3)`. -/
theorem exists_isAPIntersecting_three_card_eq_pow {n : ℕ} (hn : 3 ≤ n) :
    ∃ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).IsAPIntersecting 3 n ∧ #ℱ = 2 ^ (n - 3) := by
  let Q₀ : Finset (Fin n) := arithProgFin n 0 1 3
  have hQ₀_mem : Q₀ ∈ arithProgsFin n 3 :=
    mem_arithProgsFin.mpr ⟨by omega, 0, 1, le_rfl, by omega, rfl⟩
  let ℱ : Finset (Finset (Fin n)) := Finset.univ.filter (fun F ↦ Q₀ ⊆ F)
  refine ⟨ℱ, fun A hA B hB ↦ ⟨Q₀, hQ₀_mem, subset_inter
    (mem_filter.mp (mem_coe.mp hA)).2 (mem_filter.mp (mem_coe.mp hB)).2⟩, ?_⟩
  have hbij : #ℱ = #(Q₀ᶜ.powerset) := by
    refine card_nbij' (fun F ↦ F \ Q₀) (fun G ↦ Q₀ ∪ G)
      (fun F _ ↦ mem_coe.mpr (mem_powerset.mpr fun _ hx ↦
        mem_compl.mpr (mem_sdiff.mp hx).2))
      (fun G _ ↦ mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, subset_union_left⟩))
      (fun F hF ↦ union_sdiff_of_subset (mem_filter.mp (mem_coe.mp hF)).2)
      (fun G hG ↦ union_sdiff_cancel_left (disjoint_compl_right.mono_right
        (mem_powerset.mp (mem_coe.mp hG))))
  rw [hbij, card_powerset, card_compl, Fintype.card_fin, card_mem_arithProgsFin hQ₀_mem]

/-- Sharpness witness (`n = 4, k = 2`): `{F | 0 ∈ F ∧ 1 ∈ F}` is `2`-AP-intersecting with
cardinality `4 > 2 ^ (4 - 3)`. -/
theorem exists_isAPIntersecting_two_fin_four_sharp :
    ∃ ℱ : Finset (Finset (Fin 4)),
      (ℱ : Set (Finset (Fin 4))).IsAPIntersecting 2 4 ∧ #ℱ = 4 ∧ 2 ^ (4 - 3) < #ℱ := by
  let ℱ : Finset (Finset (Fin 4)) := Finset.univ.filter (fun F ↦ (0 : Fin 4) ∈ F ∧ (1 : Fin 4) ∈ F)
  refine ⟨ℱ, fun A hA B hB ↦ ?_, by decide, by decide⟩
  have hA' := (mem_filter.mp (mem_coe.mp hA)).2
  have hB' := (mem_filter.mp (mem_coe.mp hB)).2
  refine ⟨arithProgFin 4 0 1 2, mem_arithProgsFin.mpr ⟨by omega, 0, 1, le_rfl, by omega, rfl⟩,
    fun i hi ↦ ?_⟩
  rcases mem_arithProgFin.mp hi with ⟨t, ht, hit⟩
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · exact mem_inter.mpr ⟨(Fin.ext (by simpa using hit) : i = 0) ▸ hA'.1,
      (Fin.ext (by simpa using hit) : i = 0) ▸ hB'.1⟩
  · exact mem_inter.mpr ⟨(Fin.ext (by simpa using hit) : i = 1) ▸ hA'.2,
      (Fin.ext (by simpa using hit) : i = 1) ▸ hB'.2⟩

/-- Negative witness on `Fin 3`: `{Finset.univ, Finset.univ \ {0}}` is not `3`-AP-intersecting.
-/
theorem exists_not_isAPIntersecting_three_fin_three :
    ∃ ℱ : Finset (Finset (Fin 3)), ¬ (ℱ : Set (Finset (Fin 3))).IsAPIntersecting 3 3 := by
  refine ⟨{Finset.univ, Finset.univ \ {0}}, fun h ↦ ?_⟩
  have h1 := simonovitsSos_three h
  have h2 : #({Finset.univ, Finset.univ \ {0}} : Finset (Finset (Fin 3))) = 2 := by decide
  omega

end SimonovitsSos

end Finset
