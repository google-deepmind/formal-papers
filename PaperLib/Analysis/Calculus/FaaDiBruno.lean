/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finset.Interval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

/-!
# Univariate Faà di Bruno Formula and Principal-Part Derivative Bounds

Combinatorial partition-multiplicity formulation of Faà di Bruno's formula (Faà di Bruno, 1855,
*Sullo sviluppo delle funzioni*) for higher-order univariate derivatives
`iteratedDeriv n (h ∘ g) x`:

1. **Partition multiplicities and Faà di Bruno coefficients**:
   `Analysis.faaDiBrunoPartitions n` collects all multiplicity tuples `ℓ : Fin (n + 1) → ℕ` with
   `ℓ 0 = 0` and `∑ i ∈ [1, n], i * ℓ i = n`. For each such tuple, `Analysis.faaDiBrunoOrder n ℓ`
   is the total part count `∑ i ∈ [1, n], ℓ i`, `Analysis.faaDiBrunoDenom n ℓ` is the stabilizer
   cardinality `∏ i ∈ [1, n], (ℓ i)! * (i!)^(ℓ i)`, and `Analysis.faaDiBrunoCoeff n ℓ` is the
   quotient `n! / faaDiBrunoDenom n ℓ`, proved exact via `Analysis.faaDiBrunoDenom_dvd_factorial`.
2. **Univariate Faà di Bruno identity**:
   `Analysis.iteratedDeriv_comp_eq_faaDiBruno` expresses `iteratedDeriv n (h ∘ g) x` over any
   nontrivially normed field `𝕜` as the weighted sum over `Analysis.faaDiBrunoPartitions n`.
3. **Principal-part decompositions and derivative norm bounds**:
   `Analysis.iteratedDeriv_comp_eq_deriv_mul_add` isolates the top-order inner-derivative term
   `iteratedDeriv 1 h (g x) * iteratedDeriv n g x` for `1 ≤ n`;
   `Analysis.iteratedDeriv_comp_eq_principal_add` isolates both principal terms
   `iteratedDeriv 1 h (g x) * iteratedDeriv n g x +`
   `iteratedDeriv n h (g x) * (iteratedDeriv 1 g x) ^ n`
   for `2 ≤ n` with remainder orders in `[1, n - 1]`; and `Analysis.norm_iteratedDeriv_comp_le`
   bounds `‖iteratedDeriv n (h ∘ g) x‖` by the Faà di Bruno polynomial in derivative bounds.
4. **Low-order specializations**:
   `Analysis.iteratedDeriv_comp_zero`, `Analysis.iteratedDeriv_comp_one`, and
   `Analysis.iteratedDeriv_comp_two`.

## Main declarations

* `Analysis.faaDiBrunoPartitions`, `Analysis.mem_faaDiBrunoPartitions_iff`,
  `Analysis.faaDiBrunoOrder`, `Analysis.faaDiBrunoDenom`, `Analysis.faaDiBrunoCoeff`,
  `Analysis.faaDiBrunoDenom_dvd_factorial`.
* `Analysis.iteratedDeriv_comp_eq_faaDiBruno`.
* `Analysis.iteratedDeriv_comp_eq_deriv_mul_add`,
  `Analysis.iteratedDeriv_comp_eq_principal_add`,
  `Analysis.norm_iteratedDeriv_comp_le`.
* `Analysis.iteratedDeriv_comp_zero`, `Analysis.iteratedDeriv_comp_one`,
  `Analysis.iteratedDeriv_comp_two`.

## References

* Liang Feng, Xiao Tang, *Higher regularity of solutions of an iterative functional equation*,
  arXiv:2604.14244 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ContDiff Nat

namespace Analysis

/-! ### 1. Partition Multiplicities and Faà di Bruno Coefficients -/

/-- The finite set of integer-partition multiplicity tuples `ℓ : Fin (n + 1) → ℕ` satisfying
`ℓ 0 = 0` and `∑ i ∈ [1, n], i * ℓ i = n`. -/
def faaDiBrunoPartitions (n : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (n + 1) ↦ Finset.Iic n).filter fun ℓ ↦
    ℓ 0 = 0 ∧
      ∑ x ∈ (Finset.Icc 1 n).attach,
        x.val * ℓ ⟨x.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.property).2⟩ = n

private lemma apply_le_of_faaDiBruno_cond {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (h0 : ℓ 0 = 0)
    (hsum : ∑ x ∈ (Finset.Icc 1 n).attach,
      x.val * ℓ ⟨x.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.property).2⟩ = n)
    (j : Fin (n + 1)) : ℓ j ≤ n := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [h0]
  · have hj1 : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
    have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
    have hmem : (j : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hj1, hjn⟩
    have hle : (j : ℕ) * ℓ j ≤ ∑ x ∈ (Finset.Icc 1 n).attach,
        x.val * ℓ ⟨x.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.property).2⟩ := by
      simpa using Finset.single_le_sum
        (f := fun x : {x // x ∈ Finset.Icc 1 n} ↦
          x.val * ℓ ⟨x.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.property).2⟩)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_attach _ ⟨(j : ℕ), hmem⟩)
    calc ℓ j = 1 * ℓ j := (one_mul _).symm
      _ ≤ (j : ℕ) * ℓ j := Nat.mul_le_mul_right _ hj1
      _ ≤ n := hle.trans (le_of_eq hsum)

/-- Characterization of membership in `Analysis.faaDiBrunoPartitions n`. -/
@[simp]
theorem mem_faaDiBrunoPartitions_iff {n : ℕ} {ℓ : Fin (n + 1) → ℕ} :
    ℓ ∈ faaDiBrunoPartitions n ↔
      ℓ 0 = 0 ∧
        ∑ x ∈ (Finset.Icc 1 n).attach,
          x.val * ℓ ⟨x.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.property).2⟩ = n := by
  simp only [faaDiBrunoPartitions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
    and_iff_right_iff_imp]
  rintro ⟨h0, hsum⟩ j
  exact apply_le_of_faaDiBruno_cond h0 hsum j

/-- The total number of parts `∑ i ∈ [1, n], ℓ i` of a partition multiplicity tuple `ℓ`. -/
def faaDiBrunoOrder (n : ℕ) (ℓ : Fin (n + 1) → ℕ) : ℕ :=
  ∑ x ∈ (Finset.Icc 1 n).attach, ℓ ⟨x.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.property).2⟩

/-- Unfolding lemma for `Analysis.faaDiBrunoOrder`. -/
theorem faaDiBrunoOrder_def (n : ℕ) (ℓ : Fin (n + 1) → ℕ) :
    faaDiBrunoOrder n ℓ =
      ∑ x ∈ (Finset.Icc 1 n).attach, ℓ ⟨x.val,
        Nat.lt_succ_of_le (Finset.mem_Icc.mp x.property).2⟩ :=
  rfl

/-- The stabilizer product `∏ i ∈ [1, n], (ℓ i)! * (i!)^(ℓ i)` in the denominator of the
Faà di Bruno coefficient. -/
def faaDiBrunoDenom (n : ℕ) (ℓ : Fin (n + 1) → ℕ) : ℕ :=
  ∏ x ∈ (Finset.Icc 1 n).attach,
    (ℓ ⟨x.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.property).2⟩).factorial *
      (x.val.factorial) ^ (ℓ ⟨x.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.property).2⟩)

/-- Unfolding lemma for `Analysis.faaDiBrunoDenom`. -/
theorem faaDiBrunoDenom_def (n : ℕ) (ℓ : Fin (n + 1) → ℕ) :
    faaDiBrunoDenom n ℓ =
      ∏ x ∈ (Finset.Icc 1 n).attach,
        (ℓ ⟨x.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.property).2⟩).factorial *
          (x.val.factorial) ^ (ℓ ⟨x.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.property).2⟩) :=
  rfl

/-- The Faà di Bruno multinomial-type coefficient `n! / ∏ i ∈ [1, n], (ℓ i)! * (i!)^(ℓ i)`. -/
def faaDiBrunoCoeff (n : ℕ) (ℓ : Fin (n + 1) → ℕ) : ℕ :=
  n.factorial / faaDiBrunoDenom n ℓ

/-- Unfolding lemma for `Analysis.faaDiBrunoCoeff`. -/
theorem faaDiBrunoCoeff_def (n : ℕ) (ℓ : Fin (n + 1) → ℕ) :
    faaDiBrunoCoeff n ℓ = n.factorial / faaDiBrunoDenom n ℓ :=
  rfl

private lemma faaDiBrunoDenom_pos (n : ℕ) (ℓ : Fin (n + 1) → ℕ) :
    0 < faaDiBrunoDenom n ℓ := by
  unfold faaDiBrunoDenom
  exact Finset.prod_pos fun x _ ↦
    Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.factorial_pos _))

/-! #### Combinatorial bijection between ordered finpartitions and permutations -/

section Combinatorics

private abbrev PartIdx (n : ℕ) := {x : ℕ // x ∈ Finset.Icc 1 n}

private def partMult (n : ℕ) (c : OrderedFinpartition n) : Fin (n + 1) → ℕ :=
  fun k ↦ (Finset.univ.filter fun m : Fin c.length ↦ c.partSize m = (k : ℕ)).card

private lemma partMult_zero (n : ℕ) (c : OrderedFinpartition n) : partMult n c 0 = 0 := by
  rw [partMult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _
  exact (c.partSize_pos m).ne'

private def partSizeToIdx {n : ℕ} (c : OrderedFinpartition n) (m : Fin c.length) : PartIdx n :=
  ⟨c.partSize m, Finset.mem_Icc.mpr ⟨c.partSize_pos m, c.partSize_le m⟩⟩

private lemma card_filter_partSize_eq {n : ℕ} (c : OrderedFinpartition n) (i : PartIdx n) :
    (Finset.univ.filter fun m : Fin c.length ↦ c.partSize m = i.val).card =
      partMult n c ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp i.property).2⟩ := rfl

private lemma sum_partSize_eq {n : ℕ} (c : OrderedFinpartition n) :
    ∑ m : Fin c.length, c.partSize m = n := by
  have hcard := Fintype.card_congr c.equivSigma
  simpa only [Fintype.card_sigma, Fintype.card_fin] using hcard

private lemma partMult_mem_faaDiBrunoPartitions {n : ℕ} (c : OrderedFinpartition n) :
    partMult n c ∈ faaDiBrunoPartitions n := by
  rw [mem_faaDiBrunoPartitions_iff]
  refine ⟨partMult_zero n c, ?_⟩
  have hfib : ∑ i : PartIdx n,
      ∑ m ∈ Finset.univ.filter (fun m : Fin c.length ↦ partSizeToIdx c m = i), c.partSize m = n :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).trans (sum_partSize_eq c)
  refine Eq.trans ?_ hfib
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt : (Finset.univ.filter fun m : Fin c.length ↦ partSizeToIdx c m = i) =
      (Finset.univ.filter fun m : Fin c.length ↦ c.partSize m = i.val) := by
    ext m
    simp [partSizeToIdx, Subtype.ext_iff]
  rw [hfilt, Finset.sum_congr rfl (fun m hm ↦ (Finset.mem_filter.mp hm).2), Finset.sum_const,
    smul_eq_mul, mul_comm, card_filter_partSize_eq]

private lemma faaDiBrunoOrder_partMult {n : ℕ} (c : OrderedFinpartition n) :
    faaDiBrunoOrder n (partMult n c) = c.length := by
  unfold faaDiBrunoOrder
  have hfib : ∑ i : PartIdx n,
      (Finset.univ.filter fun m : Fin c.length ↦ partSizeToIdx c m = i).card =
      (Finset.univ : Finset (Fin c.length)).card := by
    simpa only [Finset.card_eq_sum_ones] using
      (Finset.sum_fiberwise_of_maps_to (g := partSizeToIdx c) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ 1))
  rw [Finset.card_univ, Fintype.card_fin] at hfib
  rw [← hfib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt : (Finset.univ.filter fun m : Fin c.length ↦ partSizeToIdx c m = i) =
      (Finset.univ.filter fun m : Fin c.length ↦ c.partSize m = i.val) := by
    ext m
    simp [partSizeToIdx, Subtype.ext_iff]
  rw [hfilt, card_filter_partSize_eq]

private lemma prod_iteratedDeriv_partSize {𝕜 : Type*} [CommMonoid 𝕜] {n : ℕ}
    (c : OrderedFinpartition n) (f : ℕ → 𝕜) :
    ∏ m : Fin c.length, f (c.partSize m) =
      ∏ x ∈ (Finset.Icc 1 n).attach,
        (f x.val) ^ (partMult n c ⟨x.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.property).2⟩) := by
  have hfib : ∏ i : PartIdx n,
      ∏ m ∈ Finset.univ.filter (fun m : Fin c.length ↦ partSizeToIdx c m = i), f (c.partSize m) =
      ∏ m : Fin c.length, f (c.partSize m) :=
    Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [← hfib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hfilt : (Finset.univ.filter fun m : Fin c.length ↦ partSizeToIdx c m = i) =
      (Finset.univ.filter fun m : Fin c.length ↦ c.partSize m = i.val) := by
    ext m
    simp [partSizeToIdx, Subtype.ext_iff]
  rw [hfilt, Finset.prod_congr rfl (fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]),
    Finset.prod_const, card_filter_partSize_eq]

private abbrev BlockIdx (n : ℕ) (ℓ : Fin (n + 1) → ℕ) :=
  (i : PartIdx n) × Fin (ℓ ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp i.property).2⟩)

private def blockSize {n : ℕ} {ℓ : Fin (n + 1) → ℕ} (b : BlockIdx n ℓ) : ℕ := b.1.val

private lemma blockSize_pos {n : ℕ} {ℓ : Fin (n + 1) → ℕ} (b : BlockIdx n ℓ) :
    0 < blockSize b := by
  have h1 := (Finset.mem_Icc.mp b.1.property).1
  dsimp [blockSize]
  omega

private lemma card_blockIdx_eq_order (n : ℕ) (ℓ : Fin (n + 1) → ℕ) :
    Fintype.card (BlockIdx n ℓ) = faaDiBrunoOrder n ℓ := by
  rw [Fintype.card_sigma]
  unfold faaDiBrunoOrder
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private noncomputable def finOrderBlockEquiv (n : ℕ) (ℓ : Fin (n + 1) → ℕ) :
    Fin (faaDiBrunoOrder n ℓ) ≃ BlockIdx n ℓ :=
  (finCongr (card_blockIdx_eq_order n ℓ).symm).trans (Fintype.equivFin (BlockIdx n ℓ)).symm

private lemma sum_blockSize_eq {n : ℕ} {ℓ : Fin (n + 1) → ℕ} (hℓ : ℓ ∈ faaDiBrunoPartitions n) :
    ∑ b : BlockIdx n ℓ, blockSize b = n := by
  rw [Fintype.sum_sigma]
  have hsum := (mem_faaDiBrunoPartitions_iff.mp hℓ).2
  convert hsum using 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [blockSize, mul_comm]

private noncomputable def blockSlotEquiv {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) :
    ((b : BlockIdx n ℓ) × Fin (blockSize b)) ≃ Fin n :=
  let eB := finOrderBlockEquiv n ℓ
  have hsum : ∑ k : Fin (faaDiBrunoOrder n ℓ), blockSize (eB k) = n := by
    rw [Equiv.sum_comp eB blockSize, sum_blockSize_eq hℓ]
  (Equiv.sigmaCongrLeft eB).symm.trans (finSigmaFinEquiv.trans (finCongr hsum))

private def IsSetPartition (n : ℕ) (P : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ P, S.Nonempty) ∧
    (∀ S₁ ∈ P, ∀ S₂ ∈ P, S₁ ≠ S₂ → Disjoint S₁ S₂) ∧
    P.biUnion id = Finset.univ

private def setPartMult (n : ℕ) (P : Finset (Finset (Fin n))) : Fin (n + 1) → ℕ :=
  fun k ↦ (P.filter fun S ↦ S.card = (k : ℕ)).card

private def orderedToSetPart {n : ℕ} (c : OrderedFinpartition n) : Finset (Finset (Fin n)) :=
  Finset.univ.image fun m : Fin c.length ↦ Finset.univ.image (c.emb m)

private lemma orderedToSetPart_block_injective {n : ℕ} (c : OrderedFinpartition n) :
    Function.Injective (fun m : Fin c.length ↦ Finset.univ.image (c.emb m)) := by
  intro m₁ m₂ h
  dsimp only at h
  by_contra hne
  have hdisj := c.disjoint (Set.mem_univ m₁) (Set.mem_univ m₂) hne
  have hmem₁ : c.emb m₁ ⟨0, c.partSize_pos m₁⟩ ∈ Set.range (c.emb m₁) := Set.mem_range_self _
  have hmem₂ : c.emb m₁ ⟨0, c.partSize_pos m₁⟩ ∈ Finset.univ.image (c.emb m₂) := by
    rw [← h]
    exact Finset.mem_image.mpr ⟨⟨0, c.partSize_pos m₁⟩, Finset.mem_univ _, rfl⟩
  obtain ⟨t₂, _, ht₂⟩ := Finset.mem_image.mp hmem₂
  exact Set.disjoint_left.mp hdisj hmem₁ ⟨t₂, ht₂⟩

private lemma orderedToSetPart_isSetPartition {n : ℕ} (c : OrderedFinpartition n) :
    IsSetPartition n (orderedToSetPart c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨c.emb m ⟨0, c.partSize_pos m⟩,
      Finset.mem_image.mpr ⟨⟨0, c.partSize_pos m⟩, Finset.mem_univ _, rfl⟩⟩
  · intro S₁ hS₁ S₂ hS₂ hne
    obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hS₁
    obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp hS₂
    have hm : m₁ ≠ m₂ := fun h ↦
      hne (congrArg (fun m : Fin c.length ↦ Finset.univ.image (c.emb m)) h)
    simp only [← Finset.disjoint_coe, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact c.disjoint (Set.mem_univ m₁) (Set.mem_univ m₂) hm
  · ext x
    simp only [orderedToSetPart, Finset.mem_biUnion, id_eq]
    refine ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ?_⟩
    obtain ⟨m, t, rfl⟩ := c.cover x
    exact ⟨Finset.univ.image (c.emb m),
      Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩,
      Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩

private lemma orderedToSetPart_partMult {n : ℕ} (c : OrderedFinpartition n) :
    setPartMult n (orderedToSetPart c) = partMult n c := by
  ext k
  unfold setPartMult partMult orderedToSetPart
  have hinj := orderedToSetPart_block_injective c
  have hcard_block : ∀ m : Fin c.length,
      (Finset.univ.image (c.emb m)).card = c.partSize m := fun m ↦ by
    rw [Finset.card_image_of_injective _ (c.emb_strictMono m).injective, Finset.card_univ,
      Fintype.card_fin]
  have hfilt : (Finset.univ.image fun m : Fin c.length ↦ Finset.univ.image (c.emb m)).filter
      (fun S ↦ S.card = (k : ℕ)) =
      (Finset.univ.filter fun m : Fin c.length ↦ c.partSize m = (k : ℕ)).image
        (fun m : Fin c.length ↦ Finset.univ.image (c.emb m)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨m, rfl⟩, hcard⟩
      exact ⟨m, by rwa [hcard_block] at hcard, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨m, rfl⟩, by rwa [hcard_block]⟩
  rw [hfilt, Finset.card_image_of_injective _ hinj]

private noncomputable def setPartMax {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsSetPartition n P) (S : P) : Fin n :=
  S.val.max' (hP.1 S.val S.property)

private lemma setPartMax_mem {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsSetPartition n P) (S : P) : setPartMax hP S ∈ S.val :=
  Finset.max'_mem S.val (hP.1 S.val S.property)

private lemma setPartMax_injective {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsSetPartition n P) : Function.Injective (setPartMax hP) := by
  intro S₁ S₂ h
  by_contra hne
  have hne' : S₁.val ≠ S₂.val := fun hval ↦ hne (Subtype.ext hval)
  exact Finset.disjoint_left.mp (hP.2.1 S₁.val S₁.property S₂.val S₂.property hne')
    (setPartMax_mem hP S₁) (h ▸ setPartMax_mem hP S₂)

private noncomputable def sortSetPartEquiv {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsSetPartition n P) : Fin P.card ≃ P :=
  let eImg : P ≃ (Finset.univ.image (setPartMax hP)) :=
    (Equiv.ofInjective (setPartMax hP) (setPartMax_injective hP)).trans
      (Equiv.subtypeEquivRight fun x ↦ by simp)
  have hcard : (Finset.univ.image (setPartMax hP)).card = P.card := by
    rw [Finset.card_image_of_injective _ (setPartMax_injective hP), Finset.card_univ,
      Fintype.card_coe]
  ((Finset.univ.image (setPartMax hP)).orderIsoOfFin hcard).toEquiv.trans eImg.symm

private lemma setPartMax_sortSetPartEquiv {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsSetPartition n P) (m : Fin P.card) :
    setPartMax hP (sortSetPartEquiv hP m) =
      ((Finset.univ.image (setPartMax hP)).orderIsoOfFin
        (by rw [Finset.card_image_of_injective _ (setPartMax_injective hP), Finset.card_univ,
          Fintype.card_coe]) m).val := by
  let eImg : P ≃ (Finset.univ.image (setPartMax hP)) :=
    (Equiv.ofInjective (setPartMax hP) (setPartMax_injective hP)).trans
      (Equiv.subtypeEquivRight fun x ↦ by simp)
  let y := (Finset.univ.image (setPartMax hP)).orderIsoOfFin
    (by rw [Finset.card_image_of_injective _ (setPartMax_injective hP), Finset.card_univ,
      Fintype.card_coe]) m
  exact congrArg Subtype.val (eImg.apply_symm_apply y)

private noncomputable def setPartToOrdered {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsSetPartition n P) : OrderedFinpartition n where
  length := P.card
  partSize m := (sortSetPartEquiv hP m).val.card
  partSize_pos m := (hP.1 _ (sortSetPartEquiv hP m).property).card_pos
  emb m t := ((sortSetPartEquiv hP m).val.orderIsoOfFin rfl t).val
  emb_strictMono m _ _ h := ((sortSetPartEquiv hP m).val.orderIsoOfFin rfl).strictMono h
  parts_strictMono m₁ m₂ hm := by
    have hmax_eq : ∀ m : Fin P.card,
        ((sortSetPartEquiv hP m).val.orderIsoOfFin rfl
          ⟨(sortSetPartEquiv hP m).val.card - 1,
            Nat.sub_one_lt_of_lt (hP.1 _ (sortSetPartEquiv hP m).property).card_pos⟩).val =
          setPartMax hP (sortSetPartEquiv hP m) := fun m ↦ by
      apply le_antisymm
      · exact Finset.le_max' _ _
          (((sortSetPartEquiv hP m).val.orderIsoOfFin rfl _).property)
      · obtain ⟨k, hk⟩ := ((sortSetPartEquiv hP m).val.orderIsoOfFin rfl).surjective
          ⟨setPartMax hP (sortSetPartEquiv hP m), setPartMax_mem hP _⟩
        have hval : ((sortSetPartEquiv hP m).val.orderIsoOfFin rfl k).val =
            setPartMax hP (sortSetPartEquiv hP m) := congrArg Subtype.val hk
        rw [← hval]
        exact ((sortSetPartEquiv hP m).val.orderIsoOfFin rfl).monotone
          (Nat.le_sub_one_of_lt k.isLt)
    change ((sortSetPartEquiv hP m₁).val.orderIsoOfFin rfl _).val <
      ((sortSetPartEquiv hP m₂).val.orderIsoOfFin rfl _).val
    rw [hmax_eq m₁, hmax_eq m₂, setPartMax_sortSetPartEquiv, setPartMax_sortSetPartEquiv]
    exact ((Finset.univ.image (setPartMax hP)).orderIsoOfFin _).strictMono hm
  disjoint m₁ _ m₂ _ hm := by
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨t₁, rfl⟩ ⟨t₂, ht₂⟩
    have hne : (sortSetPartEquiv hP m₁).val ≠ (sortSetPartEquiv hP m₂).val :=
      fun h ↦ hm ((sortSetPartEquiv hP).injective (Subtype.ext h))
    have hx₁ := ((sortSetPartEquiv hP m₁).val.orderIsoOfFin rfl t₁).property
    have hx₂ := ((sortSetPartEquiv hP m₂).val.orderIsoOfFin rfl t₂).property
    dsimp only at ht₂
    rw [ht₂] at hx₂
    exact Finset.disjoint_left.mp
      (hP.2.1 _ (sortSetPartEquiv hP m₁).property _ (sortSetPartEquiv hP m₂).property hne) hx₁ hx₂
  cover x := by
    have hx : x ∈ P.biUnion id := by rw [hP.2.2]; exact Finset.mem_univ x
    obtain ⟨S, hSP, hxS⟩ := Finset.mem_biUnion.mp hx
    let m := (sortSetPartEquiv hP).symm ⟨S, hSP⟩
    have hm : sortSetPartEquiv hP m = ⟨S, hSP⟩ := (sortSetPartEquiv hP).apply_symm_apply _
    let t := ((sortSetPartEquiv hP m).val.orderIsoOfFin rfl).symm ⟨x, by rw [hm]; exact hxS⟩
    refine ⟨m, t, ?_⟩
    exact congrArg Subtype.val (((sortSetPartEquiv hP m).val.orderIsoOfFin rfl).apply_symm_apply _)

private lemma orderedToSetPart_setPartToOrdered {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsSetPartition n P) : orderedToSetPart (setPartToOrdered hP) = P := by
  ext S
  simp only [orderedToSetPart, setPartToOrdered, Finset.mem_image]
  constructor
  · rintro ⟨m, _, hm⟩
    have himg : Finset.univ.image
        (fun t : Fin (sortSetPartEquiv hP m).val.card ↦
          ((sortSetPartEquiv hP m).val.orderIsoOfFin rfl t).val) = (sortSetPartEquiv hP m).val := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ ((sortSetPartEquiv hP m).val.orderIsoOfFin rfl t).property,
        fun hy ↦ ⟨((sortSetPartEquiv hP m).val.orderIsoOfFin rfl).symm ⟨y, hy⟩,
          congrArg Subtype.val
            (((sortSetPartEquiv hP m).val.orderIsoOfFin rfl).apply_symm_apply _)⟩⟩
    have hEq : S = (sortSetPartEquiv hP m).val := hm.symm.trans himg
    rw [hEq]
    exact (sortSetPartEquiv hP m).property
  · intro hSP
    refine ⟨(sortSetPartEquiv hP).symm ⟨S, hSP⟩, Finset.mem_univ _, ?_⟩
    have hm : sortSetPartEquiv hP ((sortSetPartEquiv hP).symm ⟨S, hSP⟩) = ⟨S, hSP⟩ :=
      (sortSetPartEquiv hP).apply_symm_apply _
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨t, _, rfl⟩
      have hy : ((sortSetPartEquiv hP ((sortSetPartEquiv hP).symm ⟨S, hSP⟩)).val.orderIsoOfFin
          rfl t).val ∈ (sortSetPartEquiv hP ((sortSetPartEquiv hP).symm ⟨S, hSP⟩)).val :=
        ((sortSetPartEquiv hP ((sortSetPartEquiv hP).symm ⟨S,
          hSP⟩)).val.orderIsoOfFin rfl t).property
      exact (Finset.ext_iff.mp (congrArg Subtype.val hm) _).mp hy
    · intro hy
      refine ⟨((sortSetPartEquiv hP ((sortSetPartEquiv hP).symm ⟨S, hSP⟩)).val.orderIsoOfFin
          rfl).symm ⟨y, by rw [hm]; exact hy⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val (((sortSetPartEquiv hP
        ((sortSetPartEquiv hP).symm ⟨S, hSP⟩)).val.orderIsoOfFin rfl).apply_symm_apply _)

private lemma strictMono_fin_range_eq_imp {n k : ℕ} {f g : Fin k → Fin n}
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) : f = g := by
  ext ⟨i, hi⟩
  refine congrArg Fin.val ?_
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hmem : f ⟨i, hi⟩ ∈ Set.range g := hr ▸ Set.mem_range_self (⟨i, hi⟩ : Fin k)
    obtain ⟨⟨j, hj⟩, hfg⟩ := hmem
    rcases lt_trichotomy j i with hji | rfl | hij
    · have hij_eq : f ⟨j, hj⟩ = g ⟨j, hj⟩ := ih j hji hj
      have hlt : f ⟨j, hj⟩ < f ⟨i, hi⟩ := hf (Fin.mk_lt_mk.mpr hji)
      rw [hij_eq, hfg] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact hfg.symm
    · have hmem' : g ⟨i, hi⟩ ∈ Set.range f := hr.symm ▸ Set.mem_range_self (⟨i, hi⟩ : Fin k)
      obtain ⟨⟨i', hi'⟩, hgf⟩ := hmem'
      have hlt_g : g ⟨i, hi⟩ < g ⟨j, hj⟩ := hg (Fin.mk_lt_mk.mpr hij)
      rw [← hgf, hfg] at hlt_g
      have hi'_lt : i' < i := Fin.mk_lt_mk.mp (hf.lt_iff_lt.mp hlt_g)
      have heq' : f ⟨i', hi'⟩ = g ⟨i', hi'⟩ := ih i' hi'_lt hi'
      have hlt_g' : g ⟨i', hi'⟩ < g ⟨i, hi⟩ := hg (Fin.mk_lt_mk.mpr hi'_lt)
      rw [← heq', hgf] at hlt_g'
      exact absurd hlt_g' (lt_irrefl _)

private lemma orderedFinpartition_eq_of_cast {n : ℕ} {c₁ c₂ : OrderedFinpartition n}
    (hlen : c₁.length = c₂.length)
    (hps : ∀ m : Fin c₁.length, c₁.partSize m = c₂.partSize (Fin.cast hlen m))
    (hemb : ∀ (m : Fin c₁.length) (t : Fin (c₁.partSize m)),
      c₁.emb m t = c₂.emb (Fin.cast hlen m) (Fin.cast (hps m) t)) :
    c₁ = c₂ := by
  rcases c₁ with ⟨l₁, ps₁, pos₁, emb₁, mono₁, parts₁, disj₁, cov₁⟩
  rcases c₂ with ⟨l₂, ps₂, pos₂, emb₂, mono₂, parts₂, disj₂, cov₂⟩
  dsimp only at hlen hps hemb
  subst hlen
  have hps' : ps₁ = ps₂ := funext fun m ↦ by simpa using hps m
  subst hps'
  have hemb' : emb₁ = emb₂ := funext fun m ↦ funext fun t ↦ by simpa using hemb m t
  subst hemb'
  rfl

private lemma setPartToOrdered_orderedToSetPart {n : ℕ} (c : OrderedFinpartition n) :
    setPartToOrdered (orderedToSetPart_isSetPartition c) = c := by
  have hlen : (orderedToSetPart c).card = c.length := by
    unfold orderedToSetPart
    rw [Finset.card_image_of_injective _ (orderedToSetPart_block_injective c), Finset.card_univ,
      Fintype.card_fin]
  have hblock_max : ∀ m : Fin c.length,
      setPartMax (orderedToSetPart_isSetPartition c)
        ⟨Finset.univ.image (c.emb m),
          Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩⟩ =
        c.emb m ⟨c.partSize m - 1, Nat.sub_one_lt_of_lt (c.partSize_pos m)⟩ := fun m ↦ by
    apply le_antisymm
    · rw [setPartMax, Finset.max'_le_iff]
      intro y hy
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
      exact (c.emb_strictMono m).monotone (Nat.le_sub_one_of_lt t.isLt)
    · exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
  have hsort : ∀ m : Fin (orderedToSetPart c).card,
      sortSetPartEquiv (orderedToSetPart_isSetPartition c) m =
        ⟨Finset.univ.image (c.emb (Fin.cast hlen m)),
          Finset.mem_image.mpr ⟨Fin.cast hlen m, Finset.mem_univ _, rfl⟩⟩ := by
    let f₁ : Fin (orderedToSetPart c).card → Fin n :=
      fun m ↦ setPartMax (orderedToSetPart_isSetPartition c)
        (sortSetPartEquiv (orderedToSetPart_isSetPartition c) m)
    let f₂ : Fin (orderedToSetPart c).card → Fin n :=
      fun m ↦ setPartMax (orderedToSetPart_isSetPartition c)
        ⟨Finset.univ.image (c.emb (Fin.cast hlen m)),
          Finset.mem_image.mpr ⟨Fin.cast hlen m, Finset.mem_univ _, rfl⟩⟩
    have hf₁ : StrictMono f₁ := fun m₁ m₂ hm ↦ by
      dsimp only [f₁]
      rw [setPartMax_sortSetPartEquiv, setPartMax_sortSetPartEquiv]
      exact ((Finset.univ.image
        (setPartMax (orderedToSetPart_isSetPartition c))).orderIsoOfFin _).strictMono hm
    have hf₂ : StrictMono f₂ := fun m₁ m₂ hm ↦ by
      dsimp only [f₂]
      rw [hblock_max, hblock_max]
      exact c.parts_strictMono (Fin.cast_strictMono hlen hm)
    have hr : Set.range f₁ = Set.range f₂ := by
      ext x
      simp only [f₁, f₂, Set.mem_range]
      constructor
      · rintro ⟨m, rfl⟩
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp
          (sortSetPartEquiv (orderedToSetPart_isSetPartition c) m).property
        refine ⟨Fin.cast hlen.symm k, ?_⟩
        have hsub : (⟨Finset.univ.image (c.emb (Fin.cast hlen (Fin.cast hlen.symm k))),
            Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩ :
            {S // S ∈ orderedToSetPart c}) =
            sortSetPartEquiv (orderedToSetPart_isSetPartition c) m :=
          Subtype.ext (by simpa using hk)
        rw [hsub]
      · rintro ⟨m, rfl⟩
        refine ⟨(sortSetPartEquiv (orderedToSetPart_isSetPartition c)).symm
          ⟨Finset.univ.image (c.emb (Fin.cast hlen m)),
            Finset.mem_image.mpr ⟨Fin.cast hlen m, Finset.mem_univ _, rfl⟩⟩, ?_⟩
        rw [(sortSetPartEquiv (orderedToSetPart_isSetPartition c)).apply_symm_apply]
    have hfun := strictMono_fin_range_eq_imp hf₁ hf₂ hr
    intro m
    exact setPartMax_injective (orderedToSetPart_isSetPartition c) (congrFun hfun m)
  have hps : ∀ m : Fin (orderedToSetPart c).card,
      (setPartToOrdered (orderedToSetPart_isSetPartition c)).partSize m =
        c.partSize (Fin.cast hlen m) := by
    intro m
    change (sortSetPartEquiv _ m).val.card = c.partSize (Fin.cast hlen m)
    rw [hsort m]
    dsimp only
    rw [Finset.card_image_of_injective _ (c.emb_strictMono _).injective, Finset.card_univ,
      Fintype.card_fin]
  refine orderedFinpartition_eq_of_cast hlen hps fun m ↦ ?_
  let m' : Fin (orderedToSetPart c).card := m
  refine congrFun (strictMono_fin_range_eq_imp
    ((setPartToOrdered (orderedToSetPart_isSetPartition c)).emb_strictMono m')
    ((c.emb_strictMono (Fin.cast hlen m')).comp (Fin.cast_strictMono (hps m'))) ?_)
  ext x
  simp only [setPartToOrdered, Set.mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    have hx := (((sortSetPartEquiv (orderedToSetPart_isSetPartition c) m').val).orderIsoOfFin
      rfl t).property
    have hx' := (Finset.ext_iff.mp (congrArg Subtype.val (hsort m')) _).mp hx
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hx'
    refine ⟨Fin.cast (hps m').symm s, ?_⟩
    change c.emb (Fin.cast hlen m') (Fin.cast (hps m') (Fin.cast (hps m').symm s)) = _
    rw [show Fin.cast (hps m') (Fin.cast (hps m').symm s) = s from Fin.ext (by simp)]
    exact hs
  · rintro ⟨t, rfl⟩
    have hx : c.emb (Fin.cast hlen m') (Fin.cast (hps m') t) ∈
        (sortSetPartEquiv (orderedToSetPart_isSetPartition c) m').val := by
      rw [hsort m']
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    refine ⟨((sortSetPartEquiv (orderedToSetPart_isSetPartition c) m').val.orderIsoOfFin
      rfl).symm ⟨_, hx⟩, ?_⟩
    exact congrArg Subtype.val
      (((sortSetPartEquiv (orderedToSetPart_isSetPartition c) m').val.orderIsoOfFin
        rfl).apply_symm_apply _)

private abbrev PartitionFiber (n : ℕ) (ℓ : Fin (n + 1) → ℕ) :=
  {c : OrderedFinpartition n // partMult n c = ℓ}

private abbrev SetPartitionFiber (n : ℕ) (ℓ : Fin (n + 1) → ℕ) :=
  {P : Finset (Finset (Fin n)) // IsSetPartition n P ∧ setPartMult n P = ℓ}

private noncomputable def partitionFiberEquivSetPartitionFiber (n : ℕ) (ℓ : Fin (n + 1) → ℕ) :
    PartitionFiber n ℓ ≃ SetPartitionFiber n ℓ where
  toFun c := ⟨orderedToSetPart c.val, orderedToSetPart_isSetPartition c.val,
    (orderedToSetPart_partMult c.val).trans c.property⟩
  invFun P := ⟨setPartToOrdered P.property.1, by
    rw [← orderedToSetPart_partMult, orderedToSetPart_setPartToOrdered]
    exact P.property.2⟩
  left_inv c := Subtype.ext (setPartToOrdered_orderedToSetPart c.val)
  right_inv P := Subtype.ext (orderedToSetPart_setPartToOrdered P.property.1)

private abbrev SetFiberLabeling (n : ℕ) (ℓ : Fin (n + 1) → ℕ) (P : Finset (Finset (Fin n))) :=
  (∀ i : PartIdx n,
    Fin (ℓ ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp i.property).2⟩) ≃
      {S : P // S.val.card = i.val}) ×
  (∀ S : P, Fin S.val.card ≃ S.val)

private abbrev SetPermDecomp (n : ℕ) (ℓ : Fin (n + 1) → ℕ) :=
  (P : SetPartitionFiber n ℓ) × SetFiberLabeling n ℓ P.val

private lemma card_block_eq_blockSize {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (d : SetPermDecomp n ℓ) (b : BlockIdx n ℓ) :
    (d.2.1 b.1 b.2).val.val.card = blockSize b :=
  (d.2.1 b.1 b.2).property

private lemma setPermDecomp_ext {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    {d₁ d₂ : SetPermDecomp n ℓ}
    (hP : d₁.1.val = d₂.1.val)
    (hφ : ∀ i r, (d₁.2.1 i r).val.val = (d₂.2.1 i r).val.val)
    (hψ : ∀ (S₁ : d₁.1.val) (S₂ : d₂.1.val) (t₁ : Fin S₁.val.card) (t₂ : Fin S₂.val.card),
      S₁.val = S₂.val → t₁.val = t₂.val → (d₁.2.2 S₁ t₁).val = (d₂.2.2 S₂ t₂).val) :
    d₁ = d₂ := by
  rcases d₁ with ⟨⟨P₁, hP₁, hM₁⟩, ⟨φ₁, ψ₁⟩⟩
  rcases d₂ with ⟨⟨P₂, hP₂, hM₂⟩, ⟨φ₂, ψ₂⟩⟩
  dsimp only at hP
  subst hP
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
  · ext i r : 2
    exact Subtype.ext (Subtype.ext (hφ i r))
  · ext S t : 2
    exact Subtype.ext (hψ S S t t rfl rfl)

private noncomputable def setDecompFunAux {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (d : SetPermDecomp n ℓ) (p : (b : BlockIdx n ℓ) × Fin (blockSize b)) : Fin n :=
  let S := (d.2.1 p.1.1 p.1.2).val
  let t : Fin S.val.card := Fin.cast (card_block_eq_blockSize d p.1).symm p.2
  (d.2.2 S t).val

private noncomputable def setDecompFun {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (d : SetPermDecomp n ℓ) (x : Fin n) : Fin n :=
  setDecompFunAux d ((blockSlotEquiv hℓ).symm x)

private lemma setDecompFun_blockSlot {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (d : SetPermDecomp n ℓ)
    (b : BlockIdx n ℓ) (t : Fin (blockSize b)) :
    setDecompFun hℓ d (blockSlotEquiv hℓ ⟨b, t⟩) =
      (d.2.2 (d.2.1 b.1 b.2).val (Fin.cast (card_block_eq_blockSize d b).symm t)).val := by
  unfold setDecompFun
  rw [Equiv.symm_apply_apply]
  rfl

private lemma setDecompFun_injective {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (d : SetPermDecomp n ℓ) :
    Function.Injective (setDecompFun hℓ d) := by
  intro x₁ x₂ h
  obtain ⟨⟨⟨i₁, r₁⟩, t₁⟩, rfl⟩ := (blockSlotEquiv hℓ).surjective x₁
  obtain ⟨⟨⟨i₂, r₂⟩, t₂⟩, rfl⟩ := (blockSlotEquiv hℓ).surjective x₂
  rw [setDecompFun_blockSlot, setDecompFun_blockSlot] at h
  let S₁ := (d.2.1 i₁ r₁).val
  let S₂ := (d.2.1 i₂ r₂).val
  have hmem₁ : (d.2.2 S₁ (Fin.cast (card_block_eq_blockSize d ⟨i₁, r₁⟩).symm t₁)).val ∈ S₁.val :=
    (d.2.2 S₁ _).property
  have hmem₂ : (d.2.2 S₂ (Fin.cast (card_block_eq_blockSize d ⟨i₂, r₂⟩).symm t₂)).val ∈ S₂.val :=
    (d.2.2 S₂ _).property
  have hSeq : S₁ = S₂ := by
    by_contra hne
    have hne' : S₁.val ≠ S₂.val := fun hv ↦ hne (Subtype.ext hv)
    have hmem₁_in_S₂ :
        (d.2.2 S₁ (Fin.cast (card_block_eq_blockSize d ⟨i₁, r₁⟩).symm t₁)).val ∈ S₂.val := by
      change (d.2.2 S₂ (Fin.cast (card_block_eq_blockSize d ⟨i₂,
        r₂⟩).symm t₂)).val ∈ S₂.val at hmem₂
      rw [← h] at hmem₂
      exact hmem₂
    exact Finset.disjoint_left.mp
      (d.1.property.1.2.1 S₁.val S₁.property S₂.val S₂.property hne') hmem₁ hmem₁_in_S₂
  have hi : i₁ = i₂ := Subtype.ext
    ((d.2.1 i₁ r₁).property.symm.trans ((congrArg (fun S : d.1.val ↦ S.val.card) hSeq).trans
      (d.2.1 i₂ r₂).property))
  subst hi
  have hr : r₁ = r₂ := (d.2.1 i₁).injective (Subtype.ext hSeq)
  subst hr
  have ht_cast :
      Fin.cast (card_block_eq_blockSize d ⟨i₁, r₁⟩).symm t₁ =
        Fin.cast (card_block_eq_blockSize d ⟨i₁, r₁⟩).symm t₂ :=
    (d.2.2 (d.2.1 i₁ r₁).val).injective (Subtype.ext h)
  have ht : t₁ = t₂ := (Fin.cast_inj _).mp ht_cast
  subst ht
  rfl

private noncomputable def setDecompToPerm {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (d : SetPermDecomp n ℓ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (setDecompFun hℓ d)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨setDecompFun_injective hℓ d, rfl⟩)

private noncomputable def rawBlockEmb {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (π : Equiv.Perm (Fin n))
    (b : BlockIdx n ℓ) (t : Fin (blockSize b)) : Fin n :=
  π (blockSlotEquiv hℓ ⟨b, t⟩)

private lemma rawBlockEmb_injective {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (π : Equiv.Perm (Fin n))
    (b : BlockIdx n ℓ) : Function.Injective (rawBlockEmb hℓ π b) := by
  intro t₁ t₂ h
  have hs := (blockSlotEquiv hℓ).injective (π.injective h)
  exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2

private noncomputable def rawBlockSet {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (π : Equiv.Perm (Fin n))
    (b : BlockIdx n ℓ) : Finset (Fin n) :=
  Finset.univ.image (rawBlockEmb hℓ π b)

private lemma card_rawBlockSet {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (π : Equiv.Perm (Fin n))
    (b : BlockIdx n ℓ) : (rawBlockSet hℓ π b).card = blockSize b := by
  unfold rawBlockSet
  rw [Finset.card_image_of_injective _ (rawBlockEmb_injective hℓ π b), Finset.card_univ,
    Fintype.card_fin]

private lemma rawBlockSet_disjoint {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (π : Equiv.Perm (Fin n))
    {b₁ b₂ : BlockIdx n ℓ} (hne : b₁ ≠ b₂) :
    Disjoint (rawBlockSet hℓ π b₁) (rawBlockSet hℓ π b₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨t₂, _, h2⟩ := Finset.mem_image.mp hx₂
  have hs := (blockSlotEquiv hℓ).injective (π.injective h2)
  exact hne (Sigma.mk.inj_iff.mp hs).1.symm

private noncomputable def permToSetPartition {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (π : Equiv.Perm (Fin n)) :
    Finset (Finset (Fin n)) :=
  Finset.univ.image (rawBlockSet hℓ π)

private lemma rawBlockSet_injective {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (π : Equiv.Perm (Fin n)) :
    Function.Injective (rawBlockSet hℓ π) := by
  intro b₁ b₂ h
  by_contra hne
  exact Finset.disjoint_left.mp (rawBlockSet_disjoint hℓ π hne)
    (Finset.mem_image.mpr ⟨⟨0, blockSize_pos b₁⟩, Finset.mem_univ _, rfl⟩)
    (h ▸ Finset.mem_image.mpr ⟨⟨0, blockSize_pos b₁⟩, Finset.mem_univ _, rfl⟩)

private lemma permToSetPartition_isSetPartition {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (π : Equiv.Perm (Fin n)) :
    IsSetPartition n (permToSetPartition hℓ π) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨rawBlockEmb hℓ π b ⟨0, blockSize_pos b⟩,
      Finset.mem_image.mpr ⟨⟨0, blockSize_pos b⟩, Finset.mem_univ _, rfl⟩⟩
  · intro S₁ hS₁ S₂ hS₂ hne
    obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp hS₁
    obtain ⟨b₂, _, rfl⟩ := Finset.mem_image.mp hS₂
    exact rawBlockSet_disjoint hℓ π fun h ↦ hne (congrArg _ h)
  · ext x
    simp only [permToSetPartition, Finset.mem_biUnion, id_eq]
    refine ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ?_⟩
    obtain ⟨⟨b, t⟩, hx⟩ := (blockSlotEquiv hℓ).surjective (π.symm x)
    refine ⟨rawBlockSet hℓ π b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, by simp [rawBlockEmb, hx]⟩

private lemma permToSetPartition_partMult {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (π : Equiv.Perm (Fin n)) :
    setPartMult n (permToSetPartition hℓ π) = ℓ := by
  ext k
  by_cases hk0 : k = 0
  · subst hk0
    rw [setPartMult, (mem_faaDiBrunoPartitions_iff.mp hℓ).1, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro S hS
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hS
    rw [card_rawBlockSet]
    exact (blockSize_pos b).ne'
  · have hk1 : 1 ≤ (k : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)
    have hkn : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
    let i : PartIdx n := ⟨(k : ℕ), Finset.mem_Icc.mpr ⟨hk1, hkn⟩⟩
    have hfilt : (permToSetPartition hℓ π).filter (fun S ↦ S.card = (k : ℕ)) =
        (Finset.univ : Finset (Fin (ℓ ⟨i.val,
          Nat.lt_succ_of_le (Finset.mem_Icc.mp i.property).2⟩))).image
          fun r ↦ rawBlockSet hℓ π ⟨i, r⟩ := by
      ext S
      simp only [permToSetPartition, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨j, r⟩, rfl⟩, hcard⟩
        rw [card_rawBlockSet] at hcard
        have hj : j = i := Subtype.ext hcard
        subst hj
        exact ⟨r, rfl⟩
      · rintro ⟨r, rfl⟩
        exact ⟨⟨⟨i, r⟩, rfl⟩, card_rawBlockSet hℓ π ⟨i, r⟩⟩
    rw [setPartMult, hfilt, Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ by
      have hb := rawBlockSet_injective hℓ π h
      exact eq_of_heq (Sigma.mk.inj_iff.mp hb).2), Finset.card_univ, Fintype.card_fin]

private noncomputable def permToSetBlockEquiv {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (π : Equiv.Perm (Fin n)) :
    BlockIdx n ℓ ≃ permToSetPartition hℓ π :=
  (Equiv.ofInjective (rawBlockSet hℓ π) (rawBlockSet_injective hℓ π)).trans
    (Equiv.subtypeEquivRight fun S ↦ by simp [permToSetPartition])

private lemma permToSetBlockEquiv_symm_val {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (π : Equiv.Perm (Fin n))
    (S : permToSetPartition hℓ π) :
    rawBlockSet hℓ π ((permToSetBlockEquiv hℓ π).symm S) = S.val :=
  congrArg Subtype.val ((permToSetBlockEquiv hℓ π).apply_symm_apply S)

private lemma permToSetBlockEquiv_symm_apply_self {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (π : Equiv.Perm (Fin n))
    (b : BlockIdx n ℓ) :
    (permToSetBlockEquiv hℓ π).symm (permToSetBlockEquiv hℓ π b) = b :=
  (permToSetBlockEquiv hℓ π).symm_apply_apply b

private lemma blockIdx_eq_of_fst_eq {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (b : BlockIdx n ℓ) (i : PartIdx n) (hi : b.1 = i) :
    (⟨i, Fin.cast (by rw [hi]) b.2⟩ : BlockIdx n ℓ) = b := by
  rcases b with ⟨j, s⟩
  dsimp only at hi
  subst hi
  rfl

private noncomputable def permToSetFiberLabeling {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (π : Equiv.Perm (Fin n)) :
    SetFiberLabeling n ℓ (permToSetPartition hℓ π) :=
  let φ : ∀ i : PartIdx n,
      Fin (ℓ ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp i.property).2⟩) ≃
        {S : permToSetPartition hℓ π // S.val.card = i.val} := fun i ↦
    { toFun := fun r ↦ ⟨permToSetBlockEquiv hℓ π ⟨i, r⟩, card_rawBlockSet hℓ π ⟨i, r⟩⟩
      invFun := fun S ↦ by
        have hi : ((permToSetBlockEquiv hℓ π).symm S.val).1 = i := by
          have h2 : blockSize ((permToSetBlockEquiv hℓ π).symm S.val) = i.val := by
            rw [← card_rawBlockSet hℓ π, permToSetBlockEquiv_symm_val, S.property]
          exact Subtype.ext h2
        exact Fin.cast (by rw [hi]) ((permToSetBlockEquiv hℓ π).symm S.val).2
      left_inv := fun r ↦ by
        dsimp only
        have hb0 : (permToSetBlockEquiv hℓ π).symm (permToSetBlockEquiv hℓ π ⟨i, r⟩) = ⟨i, r⟩ :=
          permToSetBlockEquiv_symm_apply_self hℓ π ⟨i, r⟩
        have h1 : (⟨((permToSetBlockEquiv hℓ π).symm (permToSetBlockEquiv hℓ π ⟨i, r⟩)).1,
            ((permToSetBlockEquiv hℓ π).symm (permToSetBlockEquiv hℓ π ⟨i, r⟩)).2⟩ :
            BlockIdx n ℓ) = ⟨i, r⟩ := hb0
        have hi : ((permToSetBlockEquiv hℓ π).symm (permToSetBlockEquiv hℓ π ⟨i, r⟩)).1 = i :=
          congrArg Sigma.fst hb0
        exact eq_of_heq
          (((Fin.heq_ext_iff (by rw [hi])).mpr (Fin.val_cast _ _)).trans (Sigma.mk.inj_iff.mp h1).2)
      right_inv := fun S ↦ by
        apply Subtype.ext
        dsimp only
        have hi : ((permToSetBlockEquiv hℓ π).symm S.val).1 = i := by
          have h2 : blockSize ((permToSetBlockEquiv hℓ π).symm S.val) = i.val := by
            rw [← card_rawBlockSet hℓ π, permToSetBlockEquiv_symm_val, S.property]
          exact Subtype.ext h2
        rw [blockIdx_eq_of_fst_eq ((permToSetBlockEquiv hℓ π).symm S.val) i hi]
        exact (permToSetBlockEquiv hℓ π).apply_symm_apply S.val }
  let ψ : ∀ S : permToSetPartition hℓ π, Fin S.val.card ≃ S.val := fun S ↦
    let b := (permToSetBlockEquiv hℓ π).symm S
    have hb : rawBlockSet hℓ π b = S.val := permToSetBlockEquiv_symm_val hℓ π S
    have hcard : blockSize b = S.val.card := by rw [← card_rawBlockSet hℓ π b, hb]
    have hmem_iff : ∀ x : Fin n, x ∈ Set.range (rawBlockEmb hℓ π b) ↔ x ∈ S.val := fun x ↦ by
      rw [← hb, rawBlockSet]
      simp
    (finCongr hcard.symm).trans
      ((Equiv.ofInjective (rawBlockEmb hℓ π b) (rawBlockEmb_injective hℓ π b)).trans
        (Equiv.subtypeEquivRight hmem_iff))
  ⟨φ, ψ⟩

private noncomputable def permToSetDecomp {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (π : Equiv.Perm (Fin n)) : SetPermDecomp n ℓ :=
  ⟨⟨permToSetPartition hℓ π, permToSetPartition_isSetPartition hℓ π,
      permToSetPartition_partMult hℓ π⟩,
    permToSetFiberLabeling hℓ π⟩

private lemma permToSetDecomp_snd_apply {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (π : Equiv.Perm (Fin n))
    (S : (permToSetDecomp hℓ π).1.val) (s : Fin S.val.card) :
    ((permToSetDecomp hℓ π).2.2 S s).val =
      rawBlockEmb hℓ π ((permToSetBlockEquiv hℓ π).symm S)
        (Fin.cast (by
          have hS : rawBlockSet hℓ π ((permToSetBlockEquiv hℓ π).symm S) = S.val :=
            permToSetBlockEquiv_symm_val hℓ π (S : permToSetPartition hℓ π)
          rw [← card_rawBlockSet hℓ π ((permToSetBlockEquiv hℓ π).symm S), hS]) s) :=
  rfl

private lemma setDecompToPerm_permToSetDecomp {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (π : Equiv.Perm (Fin n)) :
    setDecompToPerm hℓ (permToSetDecomp hℓ π) = π := by
  ext x
  obtain ⟨⟨b, t⟩, rfl⟩ := (blockSlotEquiv hℓ).surjective x
  rw [setDecompToPerm, Equiv.ofBijective_apply, setDecompFun_blockSlot, permToSetDecomp_snd_apply]
  have hcast_eq : ∀ (b₁ : BlockIdx n ℓ) (s₁ : Fin (blockSize b₁)),
      b₁ = b → s₁.val = t.val → rawBlockEmb hℓ π b₁ s₁ = rawBlockEmb hℓ π b t := by
    rintro b₁ s₁ hb hs
    subst hb
    exact congrArg (rawBlockEmb hℓ π b₁) (Fin.ext hs)
  apply congrArg Fin.val
  apply hcast_eq
  · exact permToSetBlockEquiv_symm_apply_self hℓ π ⟨b.1, b.2⟩
  · rfl

private lemma permToSetDecomp_setDecompToPerm {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) (d : SetPermDecomp n ℓ) :
    permToSetDecomp hℓ (setDecompToPerm hℓ d) = d := by
  let π := setDecompToPerm hℓ d
  have hraw : ∀ b : BlockIdx n ℓ, rawBlockSet hℓ π b = (d.2.1 b.1 b.2).val.val := by
    intro b
    ext x
    simp only [rawBlockSet, Finset.mem_image, Finset.mem_univ, true_and, rawBlockEmb, π,
      setDecompToPerm, Equiv.ofBijective_apply, setDecompFun_blockSlot]
    constructor
    · rintro ⟨t, rfl⟩
      exact (d.2.2 (d.2.1 b.1 b.2).val _).property
    · intro hx
      let t := (d.2.2 (d.2.1 b.1 b.2).val).symm ⟨x, hx⟩
      refine ⟨Fin.cast (card_block_eq_blockSize d b) t, ?_⟩
      have hcast : ∀ (k₁ k₂ : ℕ) (h1 : k₁ = k₂) (h2 : k₂ = k₁) (s : Fin k₁),
          Fin.cast h2 (Fin.cast h1 s) = s := by
        rintro k₁ _ rfl _ s
        rfl
      rw [hcast]
      exact congrArg Subtype.val ((d.2.2 (d.2.1 b.1 b.2).val).apply_symm_apply ⟨x, hx⟩)
  have hPeq : permToSetPartition hℓ π = d.1.val := by
    ext S
    simp only [permToSetPartition, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, rfl⟩
      rw [hraw]
      exact (d.2.1 b.1 b.2).val.property
    · intro hSP
      obtain ⟨x, hxS⟩ := d.1.property.1.1 S hSP
      obtain ⟨⟨b, t⟩, hxt⟩ := (blockSlotEquiv hℓ).surjective (π.symm x)
      have hx_in : x ∈ rawBlockSet hℓ π b :=
        Finset.mem_image.mpr ⟨t, Finset.mem_univ _, by simp [rawBlockEmb, hxt]⟩
      rw [hraw] at hx_in
      refine ⟨b, ?_⟩
      rw [hraw]
      by_contra hne
      exact Finset.disjoint_left.mp (d.1.property.1.2.1 _
        (d.2.1 b.1 b.2).val.property S hSP hne) hx_in hxS
  refine setPermDecomp_ext hPeq (fun i r ↦ hraw ⟨i, r⟩) ?_
  intro S₁ S₂ t₁ t₂ hS ht
  set b := (permToSetBlockEquiv hℓ π).symm S₁
  have hbS : (d.2.1 b.1 b.2).val = S₂ := by
    apply Subtype.ext
    rw [← hraw b]
    exact (permToSetBlockEquiv_symm_val hℓ π S₁).trans hS
  have hcard_b : blockSize b = S₁.val.card := by
    rw [← card_rawBlockSet hℓ π b, hraw b, hbS, ← hS]
  have hlhs : ((permToSetDecomp hℓ π).2.2 S₁ t₁).val =
      (d.2.2 (d.2.1 b.1 b.2).val
        (Fin.cast (card_block_eq_blockSize d b).symm (Fin.cast hcard_b.symm t₁))).val := by
    change rawBlockEmb hℓ π b (Fin.cast hcard_b.symm t₁) = _
    simp only [rawBlockEmb, π, setDecompToPerm, Equiv.ofBijective_apply, setDecompFun_blockSlot]
  rw [hlhs]
  have hpsi_cast : ∀ (U₁ U₂ : d.1.val) (s₁ : Fin U₁.val.card) (s₂ : Fin U₂.val.card),
      U₁ = U₂ → s₁.val = s₂.val → (d.2.2 U₁ s₁).val = (d.2.2 U₂ s₂).val := by
    rintro U₁ _ s₁ s₂ rfl hs
    exact congrArg Subtype.val (congrArg (d.2.2 U₁) (Fin.ext hs))
  exact hpsi_cast _ _ _ _ hbS (by simp [Fin.val_cast, ht])

private noncomputable def setPermDecompEquiv {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) : SetPermDecomp n ℓ ≃ Equiv.Perm (Fin n) where
  toFun := setDecompToPerm hℓ
  invFun := permToSetDecomp hℓ
  left_inv := permToSetDecomp_setDecompToPerm hℓ
  right_inv := setDecompToPerm_permToSetDecomp hℓ

private lemma card_setFiberLabeling {n : ℕ} {ℓ : Fin (n + 1) → ℕ} (P : SetPartitionFiber n ℓ) :
    Fintype.card (SetFiberLabeling n ℓ P.val) = faaDiBrunoDenom n ℓ := by
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  have h1 : ∏ i : PartIdx n,
      Fintype.card (Fin (ℓ ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp i.property).2⟩) ≃
        {S : P.val // S.val.card = i.val}) =
      ∏ i : PartIdx n, (ℓ ⟨i.val,
        Nat.lt_succ_of_le (Finset.mem_Icc.mp i.property).2⟩).factorial := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcard : Fintype.card {S : P.val // S.val.card = i.val} =
        ℓ ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp i.property).2⟩ := by
      rw [Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun S : P.val ↦ S.val.card = i.val).card =
          (P.val.filter fun S ↦ S.card = i.val).card := by
        rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
        congr 1
        ext S
        simp [and_comm]
      rw [hfilt]
      exact congrFun P.property.2 ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp i.property).2⟩
    let e : {S : P.val // S.val.card = i.val} ≃
        Fin (ℓ ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp i.property).2⟩) :=
      Fintype.equivFinOfCardEq hcard
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e), Fintype.card_perm,
      Fintype.card_fin]
  have h2 : ∏ S : P.val, Fintype.card (Fin S.val.card ≃ S.val) =
      ∏ i : PartIdx n,
        (i.val.factorial) ^ (ℓ ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp i.property).2⟩) := by
    have hcardS : ∀ S : P.val, Fintype.card (Fin S.val.card ≃ S.val) = S.val.card.factorial :=
      fun S ↦ by
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _)
          (Fintype.equivFinOfCardEq (Fintype.card_coe S.val))),
        Fintype.card_perm, Fintype.card_fin]
    simp only [hcardS]
    let toIdx : P.val → PartIdx n := fun S ↦ ⟨S.val.card, Finset.mem_Icc.mpr
      ⟨(P.property.1.1 S.val S.property).card_pos,
        (Finset.card_le_univ S.val).trans (by simp)⟩⟩
    have hfib : ∏ i : PartIdx n,
        ∏ S ∈ Finset.univ.filter (fun S : P.val ↦ toIdx S = i), S.val.card.factorial =
        ∏ S : P.val, S.val.card.factorial :=
      Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    rw [← hfib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hfilt : (Finset.univ.filter fun S : P.val ↦ toIdx S = i) =
        (Finset.univ.filter fun S : P.val ↦ S.val.card = i.val) := by
      ext S
      simp [toIdx, Subtype.ext_iff]
    rw [hfilt, Finset.prod_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]),
      Finset.prod_const]
    congr 1
    have hcard : (Finset.univ.filter fun S : P.val ↦ S.val.card = i.val).card =
        (P.val.filter fun S ↦ S.card = i.val).card := by
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      congr 1
      ext S
      simp [and_comm]
    rw [hcard]
    exact congrFun P.property.2 ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp i.property).2⟩
  rw [h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only

private lemma card_partitionFiber_mul_denom {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) :
    Fintype.card (PartitionFiber n ℓ) * faaDiBrunoDenom n ℓ = n.factorial := by
  classical
  rw [Fintype.card_congr (partitionFiberEquivSetPartitionFiber n ℓ)]
  have h := Fintype.card_congr (setPermDecompEquiv hℓ)
  rw [Fintype.card_sigma, Fintype.card_perm, Fintype.card_fin] at h
  simp only [card_setFiberLabeling, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  exact h

private lemma card_partitionFiber_eq_coeff {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) :
    Fintype.card (PartitionFiber n ℓ) = faaDiBrunoCoeff n ℓ := by
  unfold faaDiBrunoCoeff
  exact Nat.eq_div_of_mul_eq_left (faaDiBrunoDenom_pos n ℓ).ne'
    (card_partitionFiber_mul_denom hℓ)

end Combinatorics

/-- Exact divisibility of `n!` by `Analysis.faaDiBrunoDenom n ℓ` for every partition multiplicity
tuple `ℓ ∈ Analysis.faaDiBrunoPartitions n`. -/
theorem faaDiBrunoDenom_dvd_factorial {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) :
    faaDiBrunoDenom n ℓ ∣ n.factorial :=
  ⟨Fintype.card (PartitionFiber n ℓ),
    by rw [mul_comm, card_partitionFiber_mul_denom hℓ]⟩

/-! ### 2. Univariate Faà di Bruno's Formula -/

/-- Univariate Faà di Bruno formula: for `n`-times continuously differentiable functions
`h g : 𝕜 → 𝕜` over a nontrivially normed field `𝕜`, the `n`-th derivative of `h ∘ g` at `x` is the
sum over partition multiplicity tuples `ℓ ∈ Analysis.faaDiBrunoPartitions n` of
`faaDiBrunoCoeff n ℓ * iteratedDeriv (faaDiBrunoOrder n ℓ) h (g x) *
  ∏ i ∈ [1, n], (g^(i)(x))^(ℓ i)`. -/
theorem iteratedDeriv_comp_eq_faaDiBruno {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {n : ℕ} {h g : 𝕜 → 𝕜} (hh : ContDiff 𝕜 n h) (hg : ContDiff 𝕜 n g) (x : 𝕜) :
    iteratedDeriv n (h ∘ g) x =
      ∑ ℓ ∈ faaDiBrunoPartitions n,
        (faaDiBrunoCoeff n ℓ : 𝕜) * iteratedDeriv (faaDiBrunoOrder n ℓ) h (g x) *
          ∏ y ∈ (Finset.Icc 1 n).attach,
            (iteratedDeriv y.val g x) ^
              (ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩) := by
  classical
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hh.contDiffAt hg.contDiffAt le_rfl]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := partMult n) (t := faaDiBrunoPartitions n)
    (fun c _ ↦ partMult_mem_faaDiBrunoPartitions c)]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hterm : ∀ c ∈ Finset.univ.filter (fun c : OrderedFinpartition n ↦ partMult n c = ℓ),
      iteratedDeriv c.length h (g x) * ∏ j, iteratedDeriv (c.partSize j) g x =
        iteratedDeriv (faaDiBrunoOrder n ℓ) h (g x) *
          ∏ y ∈ (Finset.Icc 1 n).attach,
            (iteratedDeriv y.val g x) ^ (ℓ ⟨y.val,
              Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩) := by
    intro c hc
    have hmc : partMult n c = ℓ := (Finset.mem_filter.mp hc).2
    have hord : c.length = faaDiBrunoOrder n ℓ :=
      (faaDiBrunoOrder_partMult c).symm.trans (congrArg (faaDiBrunoOrder n) hmc)
    rw [prod_iteratedDeriv_partSize c (fun k ↦ iteratedDeriv k g x), hmc]
    congr 1
    rw [hord]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  congr 1
  have hcard : (Finset.univ.filter (fun c : OrderedFinpartition n ↦ partMult n c = ℓ)).card =
      Fintype.card (PartitionFiber n ℓ) := by
    rw [← Fintype.card_subtype]
  rw [hcard, card_partitionFiber_eq_coeff hℓ]

/-! ### 3. Principal-Part Decompositions and Derivative Norm Bounds -/

private lemma faaDiBrunoOrder_le {n : ℕ} {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) :
    faaDiBrunoOrder n ℓ ≤ n := by
  have hsum := (mem_faaDiBrunoPartitions_iff.mp hℓ).2
  unfold faaDiBrunoOrder
  calc ∑ x ∈ (Finset.Icc 1 n).attach, ℓ ⟨x.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.property).2⟩
      ≤ ∑ x ∈ (Finset.Icc 1 n).attach,
          x.val * ℓ ⟨x.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.property).2⟩ := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        have hy1 : 1 ≤ y.val := (Finset.mem_Icc.mp y.property).1
        calc ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩
            = 1 * ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩ := (one_mul _).symm
          _ ≤ y.val * ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩ :=
              Nat.mul_le_mul_right _ hy1
    _ = n := hsum

private lemma one_le_faaDiBrunoOrder {n : ℕ} (hn : 1 ≤ n) {ℓ : Fin (n + 1) → ℕ}
    (hℓ : ℓ ∈ faaDiBrunoPartitions n) :
    1 ≤ faaDiBrunoOrder n ℓ := by
  by_contra h0
  push Not at h0
  have hord0 : faaDiBrunoOrder n ℓ = 0 := Nat.lt_one_iff.mp h0
  have hall0 : ∀ y ∈ (Finset.Icc 1 n).attach,
      ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩ = 0 :=
    Finset.sum_eq_zero_iff.mp hord0
  have hsum := (mem_faaDiBrunoPartitions_iff.mp hℓ).2
  have hzero : ∑ y ∈ (Finset.Icc 1 n).attach,
      y.val * ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩ = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by rw [hall0 y hy, mul_zero]
  omega

private def topPartition (n : ℕ) : Fin (n + 1) → ℕ :=
  Pi.single ⟨n, Nat.lt_succ_self n⟩ 1

private lemma topPartition_mem {n : ℕ} (hn : 1 ≤ n) :
    topPartition n ∈ faaDiBrunoPartitions n := by
  rw [mem_faaDiBrunoPartitions_iff]
  refine ⟨?_, ?_⟩
  · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ 0 := by
      simp [Fin.ext_iff]; omega
    simp [topPartition, hne]
  · have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
    rw [Finset.sum_eq_single ⟨n, hmem⟩]
    · simp [topPartition]
    · intro y _ hy
      have hne : (⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩ : Fin (n + 1)) ≠
          ⟨n, Nat.lt_succ_self n⟩ := fun h ↦ hy (Subtype.ext (Fin.mk.inj_iff.mp h))
      simp [topPartition, hne]
    · intro hnot
      exact absurd (Finset.mem_attach _ ⟨n, hmem⟩) hnot

private lemma eq_topPartition_of_apply_last_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {ℓ : Fin (n + 1) → ℕ} (hℓ : ℓ ∈ faaDiBrunoPartitions n)
    (hne : ℓ ⟨n, Nat.lt_succ_self n⟩ ≠ 0) :
    ℓ = topPartition n := by
  obtain ⟨h0, hsum⟩ := mem_faaDiBrunoPartitions_iff.mp hℓ
  have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  have hle : n * ℓ ⟨n, Nat.lt_succ_self n⟩ ≤ n := by
    calc n * ℓ ⟨n, Nat.lt_succ_self n⟩
        ≤ ∑ y ∈ (Finset.Icc 1 n).attach,
            y.val * ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩ := by
          simpa using Finset.single_le_sum
            (f := fun y : {y // y ∈ Finset.Icc 1 n} ↦
              y.val * ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_attach _ ⟨n, hmem⟩)
      _ = n := hsum
  have h1 : ℓ ⟨n, Nat.lt_succ_self n⟩ = 1 := by
    have : ℓ ⟨n, Nat.lt_succ_self n⟩ ≤ 1 :=
      Nat.le_of_mul_le_mul_left (by simpa using hle : n * ℓ ⟨n, Nat.lt_succ_self n⟩ ≤ n * 1) hn
    omega
  have hrest : ∑ y ∈ (Finset.Icc 1 n).attach.erase ⟨n, hmem⟩,
      y.val * ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩ = 0 := by
    have hsplit := Finset.add_sum_erase (Finset.Icc 1 n).attach
      (fun y : {y // y ∈ Finset.Icc 1 n} ↦
        y.val * ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩)
      (Finset.mem_attach _ ⟨n, hmem⟩)
    simp only [h1, mul_one] at hsplit
    omega
  ext j
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [topPartition, h0, show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ 0 by
      simp [Fin.ext_iff]; omega]
  · rcases eq_or_ne j ⟨n, Nat.lt_succ_self n⟩ with rfl | hjn
    · simp [topPartition, h1]
    · have hj1 : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0)
      have hjle : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
      have hjmem : (j : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hj1, hjle⟩
      have hjerase : (⟨(j : ℕ), hjmem⟩ : {y // y ∈ Finset.Icc 1 n}) ∈
          (Finset.Icc 1 n).attach.erase ⟨n, hmem⟩ := by
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_attach _ _⟩
        intro h
        exact hjn (Fin.ext (congrArg Subtype.val h))
      have hzero := Finset.sum_eq_zero_iff.mp hrest _ hjerase
      simp only [mul_eq_zero] at hzero
      have hjval : ℓ j = 0 := hzero.resolve_left (by omega)
      simp [topPartition, hjn, hjval]

private lemma faaDiBrunoOrder_topPartition {n : ℕ} (hn : 1 ≤ n) :
    faaDiBrunoOrder n (topPartition n) = 1 := by
  unfold faaDiBrunoOrder topPartition
  have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  rw [Finset.sum_eq_single ⟨n, hmem⟩]
  · simp
  · intro y _ hy
    have hne : (⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩ : Fin (n + 1)) ≠
        ⟨n, Nat.lt_succ_self n⟩ := fun h ↦ hy (Subtype.ext (Fin.mk.inj_iff.mp h))
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_attach _ ⟨n, hmem⟩) hnot

private lemma faaDiBrunoCoeff_topPartition {n : ℕ} (hn : 1 ≤ n) :
    faaDiBrunoCoeff n (topPartition n) = 1 := by
  unfold faaDiBrunoCoeff faaDiBrunoDenom topPartition
  have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  rw [Finset.prod_eq_single ⟨n, hmem⟩]
  · simp [Nat.div_self (Nat.factorial_pos n)]
  · intro y _ hy
    have hne : (⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩ : Fin (n + 1)) ≠
        ⟨n, Nat.lt_succ_self n⟩ := fun h ↦ hy (Subtype.ext (Fin.mk.inj_iff.mp h))
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_attach _ ⟨n, hmem⟩) hnot

private lemma prod_topPartition {𝕜 : Type*} [CommMonoid 𝕜] {n : ℕ} (hn : 1 ≤ n) (f : ℕ → 𝕜) :
    ∏ y ∈ (Finset.Icc 1 n).attach,
      (f y.val) ^ (topPartition n ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩) =
        f n := by
  unfold topPartition
  have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  rw [Finset.prod_eq_single ⟨n, hmem⟩]
  · simp
  · intro y _ hy
    have hne : (⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩ : Fin (n + 1)) ≠
        ⟨n, Nat.lt_succ_self n⟩ := fun h ↦ hy (Subtype.ext (Fin.mk.inj_iff.mp h))
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_attach _ ⟨n, hmem⟩) hnot

/-- First-level principal-part decomposition of Faà di Bruno's formula for `1 ≤ n`: separates the
unique `ℓ n = 1` term `iteratedDeriv 1 h (g x) * iteratedDeriv n g x` from the sum over partitions
with `ℓ n = 0` (whose nonzero parts all have order `i ≤ n - 1`). -/
theorem iteratedDeriv_comp_eq_deriv_mul_add {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {n : ℕ} (hn : 1 ≤ n) {h g : 𝕜 → 𝕜} (hh : ContDiff 𝕜 n h) (hg : ContDiff 𝕜 n g) (x : 𝕜) :
    iteratedDeriv n (h ∘ g) x =
      iteratedDeriv 1 h (g x) * iteratedDeriv n g x +
        ∑ ℓ ∈ (faaDiBrunoPartitions n).filter (fun ℓ ↦ ℓ ⟨n, Nat.lt_succ_self n⟩ = 0),
          (faaDiBrunoCoeff n ℓ : 𝕜) * iteratedDeriv (faaDiBrunoOrder n ℓ) h (g x) *
            ∏ y ∈ (Finset.Icc 1 n).attach,
              (iteratedDeriv y.val g x) ^
                (ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩) := by
  classical
  rw [iteratedDeriv_comp_eq_faaDiBruno hh hg x]
  have hsplit := Finset.sum_filter_add_sum_filter_not (faaDiBrunoPartitions n)
    (fun ℓ ↦ ℓ ⟨n, Nat.lt_succ_self n⟩ = 0)
    (fun ℓ ↦ (faaDiBrunoCoeff n ℓ : 𝕜) * iteratedDeriv (faaDiBrunoOrder n ℓ) h (g x) *
      ∏ y ∈ (Finset.Icc 1 n).attach,
        (iteratedDeriv y.val g x) ^ (ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩))
  rw [← hsplit, add_comm]
  congr 1
  have hfilt : (faaDiBrunoPartitions n).filter (fun ℓ ↦ ¬ℓ ⟨n, Nat.lt_succ_self n⟩ = 0) =
      {topPartition n} := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hℓ, hne⟩ ↦ eq_topPartition_of_apply_last_ne_zero hn hℓ hne,
      fun h ↦ h ▸ ⟨topPartition_mem hn, by simp [topPartition]⟩⟩
  rw [hfilt, Finset.sum_singleton, faaDiBrunoCoeff_topPartition hn,
    faaDiBrunoOrder_topPartition hn, prod_topPartition hn (fun k ↦ iteratedDeriv k g x)]
  simp

private def botPartition {n : ℕ} (hn : 2 ≤ n) : Fin (n + 1) → ℕ :=
  Pi.single ⟨1, by omega⟩ n

private lemma botPartition_mem {n : ℕ} (hn : 2 ≤ n) :
    botPartition hn ∈ faaDiBrunoPartitions n := by
  rw [mem_faaDiBrunoPartitions_iff]
  refine ⟨?_, ?_⟩
  · simp [botPartition]
  · have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [Finset.sum_eq_single ⟨1, hmem⟩]
    · simp [botPartition]
    · intro y _ hy
      have hne : (⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩ : Fin (n + 1)) ≠
          ⟨1, by omega⟩ := fun h ↦ hy (Subtype.ext (Fin.mk.inj_iff.mp h))
      simp [botPartition, hne]
    · intro hnot; exact absurd (Finset.mem_attach _ ⟨1, hmem⟩) hnot

private lemma eq_botPartition_of_apply_one_eq {n : ℕ} (hn : 2 ≤ n)
    {ℓ : Fin (n + 1) → ℕ} (hℓ : ℓ ∈ faaDiBrunoPartitions n)
    (heq : ℓ ⟨1, by omega⟩ = n) :
    ℓ = botPartition hn := by
  obtain ⟨h0, hsum⟩ := mem_faaDiBrunoPartitions_iff.mp hℓ
  have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hrest : ∑ y ∈ (Finset.Icc 1 n).attach.erase ⟨1, hmem⟩,
      y.val * ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩ = 0 := by
    have hsplit := Finset.add_sum_erase (Finset.Icc 1 n).attach
      (fun y : {y // y ∈ Finset.Icc 1 n} ↦
        y.val * ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩)
      (Finset.mem_attach _ ⟨1, hmem⟩)
    simp only [heq, one_mul] at hsplit
    omega
  ext j
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [botPartition, h0]
  · rcases eq_or_ne j ⟨1, by omega⟩ with rfl | hj1'
    · simp [botPartition, heq]
    · have hj1 : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0)
      have hjle : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
      have hjmem : (j : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hj1, hjle⟩
      have hjerase : (⟨(j : ℕ), hjmem⟩ : {y // y ∈ Finset.Icc 1 n}) ∈
          (Finset.Icc 1 n).attach.erase ⟨1, hmem⟩ := by
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_attach _ _⟩
        intro h
        exact hj1' (Fin.ext (congrArg Subtype.val h))
      have hzero := Finset.sum_eq_zero_iff.mp hrest _ hjerase
      simp only [mul_eq_zero] at hzero
      have hjval : ℓ j = 0 := hzero.resolve_left (by omega)
      simp [botPartition, hj1', hjval]

private lemma faaDiBrunoOrder_botPartition {n : ℕ} (hn : 2 ≤ n) :
    faaDiBrunoOrder n (botPartition hn) = n := by
  unfold faaDiBrunoOrder botPartition
  have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [Finset.sum_eq_single ⟨1, hmem⟩]
  · simp
  · intro y _ hy
    have hne : (⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩ : Fin (n + 1)) ≠
        ⟨1, by omega⟩ := fun h ↦ hy (Subtype.ext (Fin.mk.inj_iff.mp h))
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_attach _ ⟨1, hmem⟩) hnot

private lemma faaDiBrunoCoeff_botPartition {n : ℕ} (hn : 2 ≤ n) :
    faaDiBrunoCoeff n (botPartition hn) = 1 := by
  unfold faaDiBrunoCoeff faaDiBrunoDenom botPartition
  have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [Finset.prod_eq_single ⟨1, hmem⟩]
  · simp [Nat.div_self (Nat.factorial_pos n)]
  · intro y _ hy
    have hne : (⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩ : Fin (n + 1)) ≠
        ⟨1, by omega⟩ := fun h ↦ hy (Subtype.ext (Fin.mk.inj_iff.mp h))
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_attach _ ⟨1, hmem⟩) hnot

private lemma prod_botPartition {𝕜 : Type*} [CommMonoid 𝕜] {n : ℕ} (hn : 2 ≤ n) (f : ℕ → 𝕜) :
    ∏ y ∈ (Finset.Icc 1 n).attach,
      (f y.val) ^ (botPartition hn ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩) =
      (f 1) ^ n := by
  unfold botPartition
  have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [Finset.prod_eq_single ⟨1, hmem⟩]
  · simp
  · intro y _ hy
    have hne : (⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩ : Fin (n + 1)) ≠
        ⟨1, by omega⟩ := fun h ↦ hy (Subtype.ext (Fin.mk.inj_iff.mp h))
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_attach _ ⟨1, hmem⟩) hnot

/-- Two-term principal-part decomposition of Faà di Bruno's formula for `2 ≤ n`: separates both
the `ℓ n = 1` term `iteratedDeriv 1 h (g x) * iteratedDeriv n g x` and the `ℓ 1 = n` term
`iteratedDeriv n h (g x) * (iteratedDeriv 1 g x) ^ n` from the lower-order remainder over
partitions with `ℓ n = 0` and `ℓ 1 ≠ n`. -/
theorem iteratedDeriv_comp_eq_principal_add {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {n : ℕ} (hn : 2 ≤ n) {h g : 𝕜 → 𝕜} (hh : ContDiff 𝕜 n h) (hg : ContDiff 𝕜 n g) (x : 𝕜) :
    iteratedDeriv n (h ∘ g) x =
      iteratedDeriv 1 h (g x) * iteratedDeriv n g x +
        iteratedDeriv n h (g x) * (iteratedDeriv 1 g x) ^ n +
        ∑ ℓ ∈ (faaDiBrunoPartitions n).filter
            (fun ℓ ↦ ℓ ⟨n, Nat.lt_succ_self n⟩ = 0 ∧ ℓ ⟨1, by omega⟩ ≠ n),
          (faaDiBrunoCoeff n ℓ : 𝕜) * iteratedDeriv (faaDiBrunoOrder n ℓ) h (g x) *
            ∏ y ∈ (Finset.Icc 1 n).attach,
              (iteratedDeriv y.val g x) ^
                (ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩) := by
  classical
  rw [iteratedDeriv_comp_eq_deriv_mul_add (by omega) hh hg x, add_assoc]
  congr 1
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((faaDiBrunoPartitions n).filter (fun ℓ ↦ ℓ ⟨n, Nat.lt_succ_self n⟩ = 0))
    (fun ℓ ↦ ℓ ⟨1, by omega⟩ = n)
    (fun ℓ ↦ (faaDiBrunoCoeff n ℓ : 𝕜) * iteratedDeriv (faaDiBrunoOrder n ℓ) h (g x) *
      ∏ y ∈ (Finset.Icc 1 n).attach,
        (iteratedDeriv y.val g x) ^ (ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩))
  simp only [← hsplit, Finset.filter_filter, ne_eq]
  congr 1
  have hfilt : (faaDiBrunoPartitions n).filter
      (fun ℓ ↦ ℓ ⟨n, Nat.lt_succ_self n⟩ = 0 ∧ ℓ ⟨1, by omega⟩ = n) = {botPartition hn} := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hℓ, _, heq⟩ ↦ eq_botPartition_of_apply_one_eq hn hℓ heq, fun h ↦ ?_⟩
    subst h
    have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    exact ⟨botPartition_mem hn, by simp [botPartition, hne], by simp [botPartition]⟩
  rw [hfilt, Finset.sum_singleton, faaDiBrunoCoeff_botPartition hn,
    faaDiBrunoOrder_botPartition hn, prod_botPartition hn (fun k ↦ iteratedDeriv k g x)]
  simp

/-- Derivative norm bound via Faà di Bruno's formula: for `1 ≤ n`, if `‖h^(j)(g x)‖ ≤ M_h` and
`‖g^(i)(x)‖ ≤ M_g` for all `1 ≤ i, j ≤ n`, then `‖(h ∘ g)^(n)(x)‖` is bounded by the explicit
Faà di Bruno polynomial `∑ ℓ ∈ faaDiBrunoPartitions n, faaDiBrunoCoeff n ℓ * M_h * M_g ^ (order ℓ)`.
-/
theorem norm_iteratedDeriv_comp_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {n : ℕ} (hn : 1 ≤ n) {h g : 𝕜 → 𝕜} (hh : ContDiff 𝕜 n h) (hg : ContDiff 𝕜 n g) (x : 𝕜)
    {M_h M_g : ℝ}
    (hM_h : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedDeriv j h (g x)‖ ≤ M_h)
    (hM_g : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedDeriv i g x‖ ≤ M_g) :
    ‖iteratedDeriv n (h ∘ g) x‖ ≤
      ∑ ℓ ∈ faaDiBrunoPartitions n,
        (faaDiBrunoCoeff n ℓ : ℝ) * M_h * M_g ^ (faaDiBrunoOrder n ℓ) := by
  rw [iteratedDeriv_comp_eq_faaDiBruno hh hg x]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
  have hord1 : 1 ≤ faaDiBrunoOrder n ℓ := one_le_faaDiBrunoOrder hn hℓ
  have hordn : faaDiBrunoOrder n ℓ ≤ n := faaDiBrunoOrder_le hℓ
  have hMh_nonneg : 0 ≤ M_h := (norm_nonneg _).trans (hM_h 1 le_rfl hn)
  have hMg_nonneg : 0 ≤ M_g := (norm_nonneg _).trans (hM_g 1 le_rfl hn)
  have hcoeff : ‖(faaDiBrunoCoeff n ℓ : 𝕜)‖ ≤ (faaDiBrunoCoeff n ℓ : ℝ) := by
    calc ‖(faaDiBrunoCoeff n ℓ : 𝕜)‖
        = ‖(faaDiBrunoCoeff n ℓ) • (1 : 𝕜)‖ := by rw [nsmul_eq_mul, mul_one]
      _ ≤ (faaDiBrunoCoeff n ℓ : ℝ) * ‖(1 : 𝕜)‖ := norm_nsmul_le
      _ = (faaDiBrunoCoeff n ℓ : ℝ) := by simp
  have hh_bound : ‖iteratedDeriv (faaDiBrunoOrder n ℓ) h (g x)‖ ≤ M_h :=
    hM_h _ hord1 hordn
  have hprod_bound :
      ‖∏ y ∈ (Finset.Icc 1 n).attach,
        (iteratedDeriv y.val g x) ^ (ℓ ⟨y.val,
          Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩)‖ ≤
        M_g ^ (faaDiBrunoOrder n ℓ) := by
    rw [norm_prod]
    calc ∏ y ∈ (Finset.Icc 1 n).attach,
          ‖(iteratedDeriv y.val g x) ^ (ℓ ⟨y.val,
            Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩)‖
        = ∏ y ∈ (Finset.Icc 1 n).attach,
            ‖iteratedDeriv y.val g x‖ ^ (ℓ ⟨y.val,
              Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩) := by
          simp [norm_pow]
      _ ≤ ∏ y ∈ (Finset.Icc 1 n).attach,
            M_g ^ (ℓ ⟨y.val, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.property).2⟩) := by
          gcongr with y
          have hy := Finset.mem_Icc.mp y.property
          exact hM_g y.val hy.1 hy.2
      _ = M_g ^ (faaDiBrunoOrder n ℓ) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
  rw [norm_mul, norm_mul]
  exact mul_le_mul
    (mul_le_mul hcoeff hh_bound (norm_nonneg _) (Nat.cast_nonneg (α := ℝ) _))
    hprod_bound (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg (α := ℝ) _) hMh_nonneg)

/-! ### 4. Low-Order Specializations (`n = 0, 1, 2`) -/

/-- Zeroth-order specialization of univariate composition differentiation. -/
theorem iteratedDeriv_comp_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (h g : 𝕜 → 𝕜) (x : 𝕜) : iteratedDeriv 0 (h ∘ g) x = h (g x) := by simp

/-- First-order specialization of Faà di Bruno's formula (chain rule). -/
theorem iteratedDeriv_comp_one {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {h g : 𝕜 → 𝕜} (hh : ContDiff 𝕜 1 h) (hg : ContDiff 𝕜 1 g) (x : 𝕜) :
    iteratedDeriv 1 (h ∘ g) x = iteratedDeriv 1 h (g x) * iteratedDeriv 1 g x := by
  rw [iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_one]
  exact ((hh.differentiable one_ne_zero (g x)).hasDerivAt.comp x
    (hg.differentiable one_ne_zero x).hasDerivAt).deriv

/-- Second-order specialization of Faà di Bruno's formula. -/
theorem iteratedDeriv_comp_two {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {h g : 𝕜 → 𝕜} (hh : ContDiff 𝕜 2 h) (hg : ContDiff 𝕜 2 g) (x : 𝕜) :
    iteratedDeriv 2 (h ∘ g) x =
      iteratedDeriv 1 h (g x) * iteratedDeriv 2 g x +
        iteratedDeriv 2 h (g x) * (iteratedDeriv 1 g x) ^ 2 := by
  rw [iteratedDeriv_comp_eq_principal_add (le_refl 2) hh hg x]
  have hemp : (faaDiBrunoPartitions 2).filter
      (fun ℓ ↦ ℓ ⟨2, Nat.lt_succ_self 2⟩ = 0 ∧ ℓ ⟨1, by omega⟩ ≠ 2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro ℓ hℓ ⟨h2, h1⟩
    have hsum := (mem_faaDiBrunoPartitions_iff.mp hℓ).2
    have hIcc : (Finset.Icc 1 2).attach =
        {⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩,
         ⟨2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩} := by
      ext ⟨y, hy⟩
      simp only [Finset.mem_Icc] at hy
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      omega
    have hne12 : (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ : {y // y ∈ Finset.Icc 1 2}) ≠
        ⟨2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ :=
      Subtype.ext_iff.not.mpr (by simp)
    rw [hIcc, Finset.sum_pair hne12] at hsum
    simp only [one_mul, h2, mul_zero, add_zero] at hsum
    exact h1 hsum
  rw [hemp, Finset.sum_empty, add_zero]

end Analysis
