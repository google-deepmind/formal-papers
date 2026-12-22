module

public import PaperLib.Probability.ConditionallyFreeProbability.Series.Basic

import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.NoncrossingPartition.Catalan
import TauCeti.Combinatorics.NoncrossingPartition.Comap

/-!
# Multivariate BLS and Voiculescu Functional Equations

This module establishes the prime non-crossing partition expansion of Boolean cumulants in terms
of conditionally free and free cumulants, the left/right multiplicative shift commutation law
`s * substRight f s = substLeft f s * s`, the multivariate Bożejko–Leinert–Speicher (BLS)
functional equations relating `jointBooleanCumulantSeries`, `jointCFreeCumulantSeries`, and
`TauCeti.jointMomentSeries`, their formal compositional inversions, and Voiculescu's multivariate
free functional equations.

## Main declarations

- `ProbabilityTheory.booleanCumulant_eq_sum_isNCPrime_cFreeCumulant`: prime non-crossing partition
  expansion expressing Boolean cumulants via conditionally free and free cumulants.
- `ProbabilityTheory.mul_substRight_eq_substLeft_mul`: commutation law between left and right
  multiplicative shift substitutions on `TauCeti.WordSeries ι R`.
- `ProbabilityTheory.jointBooleanCumulantSeries_mul_jointMomentSeries_eq_substRight`,
  `ProbabilityTheory.jointMomentSeries_mul_jointBooleanCumulantSeries_eq_substLeft`,
  `ProbabilityTheory.jointBooleanCumulantSeries_eq_invUnit_mul_substLeft`,
  `ProbabilityTheory.jointBooleanCumulantSeries_eq_substRight_mul_invUnit`,
  `ProbabilityTheory.jointCFreeCumulantSeries_eq_substLeft_invLeft`,
  `ProbabilityTheory.jointCFreeCumulantSeries_eq_substRight_invRight`: multivariate BLS functional
  equations and formal inversions.
- `ProbabilityTheory.jointMomentSeries_eq_one_add_substRight_jointRSeries`,
  `ProbabilityTheory.jointMomentSeries_eq_one_add_substLeft_jointRSeries`,
  `ProbabilityTheory.jointRSeries_eq_substLeft_invLeft_sub_one`,
  `ProbabilityTheory.jointRSeries_eq_substRight_invRight_sub_one`: Voiculescu's multivariate free
  functional equations and inversions in both shift conventions.
-/

public section

noncomputable section

namespace ProbabilityTheory

open Finset Function TauCeti

section MultivariateBLS

variable {R A ι : Type*} [CommRing R] [Monoid A]

private lemma sort_filter_gt_fin' {n : ℕ} (j : Fin n) :
    ((univ : Finset (Fin n)).filter (j < ·)).sort =
      List.ofFn fun t : Fin (n - (j.val + 1)) ↦ (⟨j.val + 1 + t.val, by omega⟩ : Fin n) := by
  refine List.SortedLT.eq_of_mem_iff (sortedLT_sort _) ?_ fun x ↦ ?_
  · rw [List.sortedLT_iff_pairwise, List.pairwise_ofFn]
    intro a b hab; change j.val + 1 + a.val < j.val + 1 + b.val; omega
  · simp only [mem_sort, mem_filter, mem_univ, true_and, List.mem_ofFn]
    refine ⟨fun hx ↦ ⟨⟨x.val - (j.val + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩, ?_⟩
    rintro ⟨t, rfl⟩; change j.val < j.val + 1 + t.val; omega

private lemma map_sort_filter_gt_eq_drop' (l : List ι) (j : Fin l.length) :
    ((univ : Finset (Fin l.length)).filter (j < ·)).sort.map l.get = l.drop (j.val + 1) := by
  rw [sort_filter_gt_fin', List.map_ofFn]
  exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma sum_nc_of_eq_empty {α M : Type*} [LinearOrder α] [CommSemiring M]
    {s : Finset α} (hs : s = ∅) (f : NoncrossingPartition s → M) :
    ∑ P : NoncrossingPartition s, f P = f ⟨⊥, Finpartition.isNoncrossing_bot⟩ := by
  subst hs; exact Fintype.sum_unique f

/-- *Prime non-crossing partition expansion of Boolean cumulants*: for any nonempty finite subset
`s` of a linear order, `booleanCumulant φ a s` is the sum over prime non-crossing partitions
`τ ∈ NC'(s)` of `cFreeCumulant φ ψ a (τ.outerBlockPrime hs)` times the product of inner
`ψ`-free cumulants. -/
theorem booleanCumulant_eq_sum_isNCPrime_cFreeCumulant {α : Type*} [LinearOrder α]
    (φ ψ : A → R) (a : α → A) {s : Finset α} (hs : s.Nonempty) :
    booleanCumulant φ a s =
      ∑ τ : {τ : Finpartition s // τ.IsNCPrime},
        cFreeCumulant φ ψ a (τ.val.outerBlockPrime hs) *
          ∏ C ∈ τ.val.innerBlocks, freeCumulant ψ a C := by
  let f : Finset α → R := fun X ↦
    if hX : X.Nonempty then
      ∑ τ : {τ : Finpartition X // τ.IsNCPrime},
        cFreeCumulant φ ψ a (τ.val.outerBlockPrime hX) *
          ∏ C ∈ τ.val.innerBlocks, freeCumulant ψ a C
    else 1
  have hf : booleanCumulant φ a s = f s := by
    refine booleanCumulant_eq_of_forall_apply_prod_eq_sum_prod φ a f (fun X _ hX ↦ ?_) hs
    rw [apply_prod_eq_sum_partitionCFreeCumulant φ ψ a hX]
    have hfac := Finpartition.sum_isNoncrossing_prod_outer_inner X
      (cFreeCumulant φ ψ a) (freeCumulant ψ a)
    have hunf : (∑ π : NoncrossingPartition X, partitionCFreeCumulant φ ψ a π.val) =
        ∑ π : {π : Finpartition X // π.IsNoncrossing},
          (∏ B ∈ π.val.outerBlocks, cFreeCumulant φ ψ a B) *
            (∏ C ∈ π.val.innerBlocks, freeCumulant ψ a C) :=
      sum_congr rfl fun π _ ↦ partitionCFreeCumulant_def φ ψ a π.val
    rw [hunf, hfac,
      sum_subtype _ (p := fun σ : Finpartition X ↦ σ.IsIntervalPartition)
        (fun σ ↦ by rw [mem_filter, and_iff_right (mem_univ σ)])]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [← prod_coe_sort σ.val.parts f]
    exact prod_congr rfl fun I _ ↦ by simp [f, σ.val.nonempty_of_mem_parts I.property]
  simpa [f, hs] using hf

private lemma sum_isNCPrime_eq_sum_erase_max {α M : Type*} [LinearOrder α] [CommSemiring M]
    {V : Finset α} (hV : V.Nonempty) (G F : Finset α → M) :
    ∑ τ : {τ : Finpartition V // τ.IsNCPrime},
        G (τ.val.outerBlockPrime hV) * ∏ C ∈ τ.val.innerBlocks, F C =
      ∑ L : NoncrossingPartition (V.erase (V.max' hV)),
        G (insert (V.max' hV) (L.val.part (V.min' hV))) *
          ∏ B ∈ L.val.parts with V.min' hV ∉ B, F B := by
  set m := V.min' hV
  set maxV := V.max' hV
  let res : {τ : Finpartition V // τ.IsNCPrime} → NoncrossingPartition (V.erase maxV) :=
    fun τ ↦ ⟨τ.val.restrict (V.erase_subset maxV), τ.property.isNoncrossing.restrict _⟩
  have houter_res : ∀ τ : {τ : Finpartition V // τ.IsNCPrime},
      τ.val.outerBlockPrime hV = insert maxV ((res τ).val.part m) := fun τ ↦ by
    set B₀ := τ.val.outerBlockPrime hV
    have hB₀_eq : B₀ = τ.val.part m := Finpartition.outerBlockPrime_def τ.val hV
    have hB₀_mem : B₀ ∈ τ.val.parts := τ.val.outerBlockPrime_mem_parts hV
    have hmaxB₀ : maxV ∈ B₀ := τ.property.max'_mem_outerBlockPrime hV
    have hLpart : (res τ).val.part m = B₀.erase maxV := by
      by_cases hmM : m = maxV
      · have hVeq : V = {maxV} := eq_singleton_iff_unique_mem.2 ⟨V.max'_mem hV, fun x hx ↦
          le_antisymm (V.le_max' x hx) (hmM ▸ V.min'_le x hx)⟩
        have hB₀eq : B₀ = {maxV} := eq_singleton_iff_unique_mem.2 ⟨hmaxB₀, fun x hx ↦
          mem_singleton.1 (hVeq ▸ τ.val.le hB₀_mem hx)⟩
        rw [(res τ).val.part_eq_empty.2 (by simp [hmM]), hB₀eq, erase_singleton]
      · rw [show (res τ).val.part m = (τ.val.restrict (V.erase_subset maxV)).part m from rfl,
          Finpartition.part_restrict _ _ (mem_erase.2 ⟨hmM, V.min'_mem hV⟩), hB₀_eq]
        ext x; simp only [mem_inter, mem_erase]
        exact ⟨fun ⟨hx, hne, _⟩ ↦ ⟨hne, hx⟩, fun ⟨hne, hx⟩ ↦ ⟨hx, hne, τ.val.part_subset m hx⟩⟩
    rw [hLpart, insert_erase hmaxB₀]
  have hinner_res : ∀ τ : {τ : Finpartition V // τ.IsNCPrime},
      τ.val.innerBlocks = ((res τ).val.parts).filter (m ∉ ·) := fun τ ↦ by
    set B₀ := τ.val.outerBlockPrime hV
    have hB₀_mem : B₀ ∈ τ.val.parts := τ.val.outerBlockPrime_mem_parts hV
    have hmB₀ : m ∈ B₀ := τ.val.min'_mem_outerBlockPrime hV
    have hmaxB₀ : maxV ∈ B₀ := τ.property.max'_mem_outerBlockPrime hV
    rw [Finpartition.innerBlocks_eq_erase_outerBlockPrime τ.property hV]
    ext C
    rw [mem_erase, mem_filter,
      show (res τ).val.parts = (τ.val.restrict (V.erase_subset maxV)).parts from rfl,
      Finpartition.parts_restrict, mem_erase, mem_image]
    constructor
    · rintro ⟨hCne, hCparts⟩
      have hmC : m ∉ C := fun hm' ↦ hCne (τ.val.eq_of_mem_parts hCparts hB₀_mem hm' hmB₀)
      have hmaxC : maxV ∉ C := fun hM' ↦ hCne (τ.val.eq_of_mem_parts hCparts hB₀_mem hM' hmaxB₀)
      have hCint : C ∩ V.erase maxV = C :=
        inter_eq_left.2 fun x hx ↦ mem_erase.2 ⟨fun hEq ↦ hmaxC (hEq ▸ hx), τ.val.le hCparts hx⟩
      exact ⟨⟨(τ.val.nonempty_of_mem_parts hCparts).ne_empty, C, hCparts, hCint⟩, hmC⟩
    · rintro ⟨⟨hCne, B, hBparts, rfl⟩, hmC⟩
      have hBne : B ≠ B₀ := by
        intro hEq; subst hEq
        by_cases hmM : m = maxV
        · apply hCne
          have hVeq : V = {maxV} := eq_singleton_iff_unique_mem.2 ⟨V.max'_mem hV, fun x hx ↦
            le_antisymm (V.le_max' x hx) (hmM ▸ V.min'_le x hx)⟩
          rw [hVeq, erase_singleton, inter_empty]; rfl
        · exact hmC (mem_inter.2 ⟨hmB₀, mem_erase.2 ⟨hmM, V.min'_mem hV⟩⟩)
      have hmaxB : maxV ∉ B := fun hM' ↦ hBne (τ.val.eq_of_mem_parts hBparts hB₀_mem hM' hmaxB₀)
      have hBint : B ∩ V.erase maxV = B :=
        inter_eq_left.2 fun x hx ↦ mem_erase.2 ⟨fun hEq ↦ hmaxB (hEq ▸ hx), τ.val.le hBparts hx⟩
      rw [hBint]; exact ⟨hBne, hBparts⟩
  have hres_inj : Function.Injective res := by
    intro τ₁ τ₂ hEq; apply Subtype.ext; ext C
    have ho : τ₁.val.outerBlockPrime hV = τ₂.val.outerBlockPrime hV := by
      rw [houter_res τ₁, houter_res τ₂, hEq]
    have hi : τ₁.val.innerBlocks = τ₂.val.innerBlocks := by
      rw [hinner_res τ₁, hinner_res τ₂, hEq]
    have hparts : ∀ τ : {τ : Finpartition V // τ.IsNCPrime},
        τ.val.parts = insert (τ.val.outerBlockPrime hV) τ.val.innerBlocks := fun τ ↦ by
      rw [Finpartition.innerBlocks_eq_erase_outerBlockPrime τ.property hV,
        insert_erase (τ.val.outerBlockPrime_mem_parts hV)]
    rw [hparts τ₁, hparts τ₂, ho, hi]
  have hcard : Fintype.card {τ : Finpartition V // τ.IsNCPrime} =
      Fintype.card (NoncrossingPartition (V.erase maxV)) := by
    rw [Finpartition.card_isNCPrime_eq_catalan V hV, NoncrossingPartition.card_eq_catalan,
      card_erase_of_mem (V.max'_mem hV)]
  refine Fintype.sum_bijective res
    ((Fintype.bijective_iff_injective_and_card res).2 ⟨hres_inj, hcard⟩) _ _ fun τ ↦ ?_
  rw [← houter_res τ, hinner_res τ]

private def shiftRightLetter (i : ι) (f : WordSeries ι R) : WordSeries ι R :=
  WordSeries.mk fun v ↦ WordSeries.coeff (v * FreeMonoid.of i) f

private lemma lift_mul_eq_mul_lift {S : Type*} [Semiring S] (s : WordSeries ι S)
    (u : FreeMonoid ι) :
    s * FreeMonoid.lift (fun i ↦ WordSeries.X i * s) u =
      FreeMonoid.lift (fun i ↦ s * WordSeries.X i) u * s := by
  induction u using FreeMonoid.recOn with
  | ofList l =>
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of]
      calc s * (WordSeries.X x * s * (FreeMonoid.lift fun i ↦ WordSeries.X i * s)
              (FreeMonoid.ofList xs))
          = (s * WordSeries.X x) *
              (s * (FreeMonoid.lift fun i ↦ WordSeries.X i * s) (FreeMonoid.ofList xs)) := by
            simp only [mul_assoc]
        _ = (s * WordSeries.X x) *
              ((FreeMonoid.lift fun i ↦ s * WordSeries.X i) (FreeMonoid.ofList xs) * s) := by
            rw [ih]
        _ = s * WordSeries.X x *
              (FreeMonoid.lift fun i ↦ s * WordSeries.X i) (FreeMonoid.ofList xs) * s := by
            simp only [mul_assoc]

/-- Left- and right-shift substitutions satisfy the commutation law
`s * substRight f s = substLeft f s * s`. -/
theorem mul_substRight_eq_substLeft_mul [Fintype ι] (f s : WordSeries ι R) :
    s * WordSeries.substRight f s = WordSeries.substLeft f s * s := by
  have hX_mul : ∀ i : ι, WordSeries.constantCoeff (WordSeries.X i * s) = 0 := fun i ↦ by simp
  have hmul_X : ∀ i : ι, WordSeries.constantCoeff (s * WordSeries.X i) = 0 := fun i ↦ by simp
  ext w
  rw [WordSeries.coeff_mul, WordSeries.coeff_mul]
  have hlen_le : ∀ p ∈ Finset.mulAntidiagonal w,
      p.1.toList.length ≤ w.toList.length ∧ p.2.toList.length ≤ w.toList.length := fun p hp ↦ by
    have h := congrArg (fun v : FreeMonoid ι ↦ v.toList.length) (Finset.mem_mulAntidiagonal.1 hp)
    simp only [FreeMonoid.toList_mul, List.length_append] at h; omega
  trans ∑ p ∈ Finset.mulAntidiagonal w,
      WordSeries.coeff p.1 s * ∑ u ∈ WordSeries.wordsOfLengthLe w.toList.length,
        WordSeries.coeff u f * WordSeries.coeff p.2 (FreeMonoid.lift (fun i ↦ WordSeries.X i * s) u)
  · refine sum_congr rfl fun p hp ↦ congrArg _ ?_
    rw [WordSeries.substRight_def,
      WordSeries.coeff_subst_eq_sum_of_le f hX_mul (hlen_le p hp).2]
  · trans ∑ u ∈ WordSeries.wordsOfLengthLe w.toList.length,
        WordSeries.coeff u f *
          WordSeries.coeff w (s * FreeMonoid.lift (fun i ↦ WordSeries.X i * s) u)
    · simp_rw [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [WordSeries.coeff_mul, mul_sum]
      exact sum_congr rfl fun p _ ↦ by ring
    · simp_rw [lift_mul_eq_mul_lift s, WordSeries.coeff_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [WordSeries.substLeft_def,
        WordSeries.coeff_subst_eq_sum_of_le f hmul_X (hlen_le p hp).1, sum_mul]
      exact sum_congr rfl fun u _ ↦ by ring

private lemma substRight_eq_C_add_sum [Fintype ι] (f s : WordSeries ι R) :
    WordSeries.substRight f s =
      WordSeries.C (WordSeries.constantCoeff f) +
        ∑ i : ι, WordSeries.substRight (shiftRightLetter i f) s * (WordSeries.X i * s) := by
  classical
  have hX_mul : ∀ i : ι, WordSeries.constantCoeff (WordSeries.X i * s) = 0 := fun i ↦ by simp
  ext w
  rw [WordSeries.coeff_add, WordSeries.coeff_substRight]
  have hsum_coeff : WordSeries.coeff w
      (∑ i : ι, WordSeries.substRight (shiftRightLetter i f) s * (WordSeries.X i * s)) =
      ∑ i : ι, WordSeries.coeff w
        (WordSeries.substRight (shiftRightLetter i f) s * (WordSeries.X i * s)) := by
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [sum_insert ha, sum_insert ha, WordSeries.coeff_add, ih]
  rw [hsum_coeff]
  have hterm : ∀ i : ι,
      WordSeries.coeff w (WordSeries.substRight (shiftRightLetter i f) s * (WordSeries.X i * s)) =
        ∑ v ∈ WordSeries.wordsOfLengthLe w.toList.length,
          WordSeries.coeff (v * FreeMonoid.of i) f *
            WordSeries.coeff w (FreeMonoid.lift (fun j ↦ WordSeries.X j * s)
              (v * FreeMonoid.of i)) := fun i ↦ by
    rw [WordSeries.coeff_mul]
    trans ∑ p ∈ Finset.mulAntidiagonal w,
        (∑ v ∈ WordSeries.wordsOfLengthLe w.toList.length,
          WordSeries.coeff (v * FreeMonoid.of i) f *
            WordSeries.coeff p.1 (FreeMonoid.lift (fun j ↦ WordSeries.X j * s) v)) *
          WordSeries.coeff p.2 (WordSeries.X i * s)
    · refine sum_congr rfl fun p hp ↦ congrArg (· * _) ?_
      have hlen : p.1.toList.length ≤ w.toList.length := by
        have h := congrArg (fun v : FreeMonoid ι ↦ v.toList.length)
          (Finset.mem_mulAntidiagonal.1 hp)
        simp only [FreeMonoid.toList_mul, List.length_append] at h; omega
      rw [WordSeries.substRight_def,
        WordSeries.coeff_subst_eq_sum_of_le (shiftRightLetter i f) hX_mul hlen]
      exact sum_congr rfl fun v _ ↦ by rw [shiftRightLetter, WordSeries.coeff_mk]
    · simp_rw [sum_mul]; rw [sum_comm]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [map_mul, FreeMonoid.lift_eval_of, WordSeries.coeff_mul, mul_sum]
      exact sum_congr rfl fun p _ ↦ by ring
  simp_rw [hterm]
  rw [← sum_product']
  have h1mem : (1 : FreeMonoid ι) ∈ WordSeries.wordsOfLengthLe w.toList.length :=
    WordSeries.mem_wordsOfLengthLe.2
      (by rw [FreeMonoid.toList_one, List.length_nil]; exact Nat.zero_le _)
  have hsplit : (∑ u ∈ WordSeries.wordsOfLengthLe w.toList.length,
      WordSeries.coeff u f * WordSeries.coeff w (FreeMonoid.lift (fun j ↦ WordSeries.X j * s) u)) =
      WordSeries.coeff w (WordSeries.C (WordSeries.constantCoeff f)) +
        ∑ u ∈ (WordSeries.wordsOfLengthLe w.toList.length).erase 1,
          WordSeries.coeff u f *
            WordSeries.coeff w (FreeMonoid.lift (fun j ↦ WordSeries.X j * s) u) := by
    rw [← add_sum_erase _ _ h1mem, map_one, WordSeries.coeff_one, WordSeries.coeff_C,
      WordSeries.constantCoeff_apply]
    split_ifs <;> simp
  rw [hsplit]; congr 1; symm
  have hsub :
      ∑ p ∈ ((univ : Finset ι) ×ˢ WordSeries.wordsOfLengthLe w.toList.length).filter
          (fun p ↦ (p.2 * FreeMonoid.of p.1).toList.length ≤ w.toList.length),
        WordSeries.coeff (p.2 * FreeMonoid.of p.1) f *
          WordSeries.coeff w (FreeMonoid.lift (fun j ↦ WordSeries.X j * s)
            (p.2 * FreeMonoid.of p.1)) =
      ∑ p ∈ (univ : Finset ι) ×ˢ WordSeries.wordsOfLengthLe w.toList.length,
        WordSeries.coeff (p.2 * FreeMonoid.of p.1) f *
          WordSeries.coeff w (FreeMonoid.lift (fun j ↦ WordSeries.X j * s)
            (p.2 * FreeMonoid.of p.1)) := by
    refine sum_subset (filter_subset _ _) fun p hp hnot ↦ ?_
    simp only [mem_filter, not_and] at hnot
    have hlt : w.toList.length < (p.2 * FreeMonoid.of p.1).toList.length := by
      have := hnot hp; omega
    rw [WordSeries.coeff_lift_eq_zero_of_length_lt hX_mul hlt, mul_zero]
  rw [← hsub]
  refine sum_nbij (fun p : ι × FreeMonoid ι ↦ p.2 * FreeMonoid.of p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp; rw [mem_filter] at hp
    refine mem_erase.2 ⟨fun h1 ↦ ?_, WordSeries.mem_wordsOfLengthLe.2 hp.2⟩
    have hl := congrArg (fun v : FreeMonoid ι ↦ v.toList.length) h1; simp at hl
  · intro p₁ _ p₂ _ heq
    have hl := congrArg FreeMonoid.toList heq
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of] at hl
    have hlen : p₁.2.toList.length = p₂.2.toList.length := by
      simpa only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] using
        congrArg List.length hl
    obtain ⟨hv, hi⟩ := List.append_inj hl hlen
    exact Prod.ext (List.cons.inj hi).1 (FreeMonoid.ext hv)
  · intro u hu
    rw [mem_coe, mem_erase, WordSeries.mem_wordsOfLengthLe] at hu
    have hne : u.toList ≠ [] := fun h ↦ hu.1 (FreeMonoid.ext h)
    refine ⟨(u.toList.getLast hne, FreeMonoid.ofList u.toList.dropLast), ?_, ?_⟩
    · rw [mem_coe, mem_filter, mem_product, WordSeries.mem_wordsOfLengthLe]
      have hrec : FreeMonoid.ofList u.toList.dropLast * FreeMonoid.of (u.toList.getLast hne) = u :=
        FreeMonoid.ext (by simp [List.dropLast_append_getLast hne])
      exact ⟨⟨mem_univ _, by simp; omega⟩, by simpa [hrec] using hu.2⟩
    · exact FreeMonoid.ext (by simp [List.dropLast_append_getLast hne])

private lemma coeff_substRight_eq_sum_fin [Fintype ι] (f s : WordSeries ι R) {w : FreeMonoid ι}
    (hw : w.toList.length ≠ 0) :
    WordSeries.coeff w (WordSeries.substRight f s) =
      ∑ x : Fin w.toList.length,
        WordSeries.coeff (FreeMonoid.ofList (w.toList.take x.val))
          (WordSeries.substRight (shiftRightLetter (w.toList.get x) f) s) *
        WordSeries.coeff (FreeMonoid.ofList (w.toList.drop (x.val + 1))) s := by
  classical
  have hw1 : w ≠ 1 := fun h ↦ hw (by simp [h])
  rw [substRight_eq_C_add_sum, WordSeries.coeff_add, WordSeries.coeff_C, ite_eq_right hw1, zero_add]
  have hsum_coeff : WordSeries.coeff w
      (∑ i : ι, WordSeries.substRight (shiftRightLetter i f) s * (WordSeries.X i * s)) =
      ∑ i : ι, WordSeries.coeff w
        (WordSeries.substRight (shiftRightLetter i f) s * (WordSeries.X i * s)) := by
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [sum_insert ha, sum_insert ha, WordSeries.coeff_add, ih]
  rw [hsum_coeff]
  have hterm : ∀ i : ι,
      WordSeries.coeff w (WordSeries.substRight (shiftRightLetter i f) s * (WordSeries.X i * s)) =
        ∑ x : Fin w.toList.length,
          if w.toList.get x = i then
            WordSeries.coeff (FreeMonoid.ofList (w.toList.take x.val))
              (WordSeries.substRight (shiftRightLetter i f) s) *
            WordSeries.coeff (FreeMonoid.ofList (w.toList.drop (x.val + 1))) s
          else 0 := fun i ↦ by
    rw [WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal, Finset.sum_range_succ,
      List.drop_length, FreeMonoid.ofList_nil, ← WordSeries.constantCoeff_apply,
      show WordSeries.constantCoeff (WordSeries.X i * s) = 0 by simp, mul_zero, add_zero,
      ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun x _ ↦ ?_
    have hdrop : FreeMonoid.ofList (w.toList.drop x.val) =
        FreeMonoid.of (w.toList.get x) * FreeMonoid.ofList (w.toList.drop (x.val + 1)) := by
      apply FreeMonoid.ext
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.get_eq_getElem]
      exact List.drop_eq_getElem_cons x.isLt
    rw [hdrop]
    have hXi : WordSeries.coeff (FreeMonoid.of (w.toList.get x) *
        FreeMonoid.ofList (w.toList.drop (x.val + 1))) (WordSeries.X i * s) =
        if w.toList.get x = i then
          WordSeries.coeff (FreeMonoid.ofList (w.toList.drop (x.val + 1))) s
        else 0 := by
      rw [show (WordSeries.X i : WordSeries ι R) = WordSeries.monomial (FreeMonoid.of i) 1 by
          ext v; simp]
      by_cases hxi : w.toList.get x = i
      · subst hxi; simp
      · rw [ite_eq_right hxi, WordSeries.coeff_mul]
        refine sum_eq_zero fun p hp ↦ ?_
        have hne : p.1 ≠ FreeMonoid.of i := by
          intro hp1
          have hl := congrArg FreeMonoid.toList (Finset.mem_mulAntidiagonal.1 hp)
          rw [hp1] at hl; simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of,
            List.singleton_append] at hl
          exact hxi (List.cons.inj hl).1.symm
        simp [hne]
    rw [hXi]; split_ifs <;> simp
  simp_rw [hterm]
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ by simp

private def firstPartWordSum (ψ : A → R) (a : ι → A) (f : WordSeries ι R) (w : FreeMonoid ι) : R :=
  if hw : w.toList.length = 0 then WordSeries.coeff 1 f else
    ∑ P : NoncrossingPartition (univ : Finset (Fin w.toList.length)),
      WordSeries.coeff
        (FreeMonoid.ofList ((P.val.part ⟨0, Nat.pos_of_ne_zero hw⟩).sort.map w.toList.get)) f *
        ∏ B ∈ P.val.parts with ⟨0, Nat.pos_of_ne_zero hw⟩ ∉ B, freeCumulant ψ (a ∘ w.toList.get) B

private lemma sum_nc_filter_gt_eq_coeff (ψ : A → R) (hψ : ψ 1 = 1) (a : ι → A)
    (w : FreeMonoid ι) (x : Fin w.toList.length) :
    ∑ R_1 : NoncrossingPartition ((univ : Finset (Fin w.toList.length)).filter (x < ·)),
        ∏ B ∈ R_1.val.parts, freeCumulant ψ (a ∘ w.toList.get) B =
      WordSeries.coeff (FreeMonoid.ofList (w.toList.drop (x.val + 1))) (jointMomentSeries ψ a) := by
  have hdrop : ((univ : Finset (Fin w.toList.length)).filter (x < ·)).sort.map (a ∘ w.toList.get) =
      (FreeMonoid.ofList (w.toList.drop (x.val + 1))).toList.map a := by
    rw [← List.map_map, map_sort_filter_gt_eq_drop']
  rw [coeff_jointMomentSeries, ← hdrop]
  rcases ((univ : Finset (Fin w.toList.length)).filter (x < ·)).eq_empty_or_nonempty
    with hU | hU
  · rw [sum_nc_of_eq_empty hU, hU, sort_empty, List.map_nil, List.prod_nil, hψ]
    simp
  · exact (apply_prod_eq_sum_prod_freeCumulant ψ (a ∘ w.toList.get) hU).symm

private lemma firstPartWordSum_eq_coeff_substRight [Fintype ι] (ψ : A → R) (hψ : ψ 1 = 1)
    (a : ι → A) (f : WordSeries ι R) (w : FreeMonoid ι) :
    firstPartWordSum ψ a f w =
      WordSeries.coeff w (WordSeries.substRight f (jointMomentSeries ψ a)) := by
  induction hn : w.toList.length using Nat.strong_induction_on generalizing w f with
  | _ n ih =>
  by_cases hw : w.toList.length = 0
  · have hw1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.1 hw)
    subst hw1
    simp [firstPartWordSum, ← WordSeries.constantCoeff_apply]
  · rw [firstPartWordSum, dite_eq_right hw,
      coeff_substRight_eq_sum_fin f (jointMomentSeries ψ a) hw]
    have hne : (univ : Finset (Fin w.toList.length)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hw⟩, mem_univ _⟩
    have hmin : (univ : Finset (Fin w.toList.length)).min' hne = ⟨0, Nat.pos_of_ne_zero hw⟩ :=
      le_antisymm (min'_le _ _ (mem_univ _)) (le_min' _ _ _ fun x _ ↦ Nat.zero_le x.val)
    have hrec := NoncrossingPartition.sum_mul_prod_eq_sum_mul_sum hne
      (fun B ↦ WordSeries.coeff (FreeMonoid.ofList (B.sort.map w.toList.get)) f)
      (fun B ↦ freeCumulant ψ (a ∘ w.toList.get) B)
    simp_rw [hmin] at hrec
    rw [hrec]
    refine sum_congr rfl fun x _ ↦ congrArg₂ (· * ·) ?_ (sum_nc_filter_gt_eq_coeff ψ hψ a w x)
    set w' := FreeMonoid.ofList (w.toList.take x.val)
    have htake_len : w'.toList.length = x.val := by simp [w']
    rw [← ih x.val (by omega) (shiftRightLetter (w.toList.get x) f) w' htake_len]
    by_cases hx0 : x.val = 0
    · have hfilt : ((univ : Finset (Fin w.toList.length)).filter (· < x)) = ∅ := by
        ext y; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun h ↦ by have : y.val < x.val := h; omega
      rw [firstPartWordSum, dite_eq_left (by omega), sum_nc_of_eq_empty hfilt]
      have hpart0 : (⊥ : Finpartition ((univ : Finset (Fin w.toList.length)).filter (· < x))).part
          ⟨0, Nat.pos_of_ne_zero hw⟩ = ∅ :=
        (⊥ : Finpartition _).part_eq_empty.2 (by rw [hfilt]; exact notMem_empty _)
      have hparts0 :
          (⊥ : Finpartition ((univ : Finset (Fin w.toList.length)).filter (· < x))).parts = ∅ := by
        rw [Finpartition.parts_eq_empty_iff]; exact hfilt
      rw [hpart0, hparts0, filter_empty, prod_empty, mul_one, insert_empty_eq, sort_singleton,
        List.map_singleton, shiftRightLetter, WordSeries.coeff_mk, one_mul]
      rfl
    · have hw'ne : w'.toList.length ≠ 0 := by omega
      rw [firstPartWordSum, dite_eq_right hw'ne]
      let e : Fin w'.toList.length → Fin w.toList.length := fun t ↦ ⟨t.val, by omega⟩
      have he_strict : StrictMonoOn e (univ : Finset (Fin w'.toList.length)) := fun _ _ _ _ h ↦ h
      have himg : univ.image e = (univ : Finset (Fin w.toList.length)).filter (· < x) := by
        ext y; simp only [mem_image, mem_univ, true_and, mem_filter]
        exact ⟨by rintro ⟨t, rfl⟩; change t.val < x.val; omega,
          fun hy ↦ ⟨⟨y.val, by omega⟩, Fin.ext rfl⟩⟩
      let comapF : NoncrossingPartition ((univ : Finset (Fin w.toList.length)).filter (· < x)) →
          NoncrossingPartition (univ : Finset (Fin w'.toList.length)) :=
        fun L ↦ NoncrossingPartition.comap he_strict.monotoneOn
          (Equiv.cast (congrArg NoncrossingPartition himg.symm) L)
      have hcomap_bij : Function.Bijective comapF := by
        have hinj : Function.Injective comapF :=
          (NoncrossingPartition.comap he_strict.monotoneOn).injective.comp (Equiv.cast _).injective
        have hcard : Fintype.card
            (NoncrossingPartition ((univ : Finset (Fin w.toList.length)).filter (· < x))) =
            Fintype.card (NoncrossingPartition (univ : Finset (Fin w'.toList.length))) := by
          rw [NoncrossingPartition.card_eq_catalan, NoncrossingPartition.card_eq_catalan, ← himg,
            card_image_of_injOn he_strict.injOn]
        exact (Fintype.bijective_iff_injective_and_card comapF).2 ⟨hinj, hcard⟩
      refine Fintype.sum_bijective comapF hcomap_bij _ _ fun L ↦ ?_
      set L' := Equiv.cast (congrArg NoncrossingPartition himg.symm) L
      have hL'_parts : L'.val.parts = L.val.parts := by
        have hc : ∀ {s₁ s₂ : Finset (Fin w.toList.length)} (h : s₁ = s₂)
            (Q : NoncrossingPartition s₁),
            (Equiv.cast (congrArg NoncrossingPartition h) Q).val.parts = Q.val.parts := by
          rintro s₁ _ rfl Q; rfl
        exact hc himg.symm L
      have hL'_part0 : L'.val.part ⟨0, Nat.pos_of_ne_zero hw⟩ =
          L.val.part ⟨0, Nat.pos_of_ne_zero hw⟩ := by
        have hc : ∀ {s₁ s₂ : Finset (Fin w.toList.length)} (h : s₁ = s₂)
            (Q : NoncrossingPartition s₁),
            (Equiv.cast (congrArg NoncrossingPartition h) Q).val.part ⟨0, Nat.pos_of_ne_zero hw⟩ =
              Q.val.part ⟨0, Nat.pos_of_ne_zero hw⟩ := by
          rintro s₁ _ rfl Q; rfl
        exact hc himg.symm L
      have hcomp_a : a ∘ w'.toList.get = (a ∘ w.toList.get) ∘ e := by
        funext t; simp [w', e, List.get_eq_getElem]
      have hpre_img : ∀ C ∈ L'.val.parts,
          ({t ∈ (univ : Finset (Fin w'.toList.length)) | e t ∈ C}).image e = C :=
        fun C hC ↦ Finpartition.image_filter_mem_of_mem_parts hC
      have hpart0_img : ((comapF L).val.part ⟨0, Nat.pos_of_ne_zero hw'ne⟩).image e =
          L.val.part ⟨0, Nat.pos_of_ne_zero hw⟩ := by
        have hz_mem : (⟨0, Nat.pos_of_ne_zero hw⟩ : Fin w.toList.length) ∈ univ.image e :=
          mem_image.2 ⟨⟨0, Nat.pos_of_ne_zero hw'ne⟩, mem_univ _, Fin.ext rfl⟩
        have hpart_comap : (comapF L).val.part ⟨0, Nat.pos_of_ne_zero hw'ne⟩ =
            {t ∈ (univ : Finset (Fin w'.toList.length)) |
              e t ∈ L'.val.part ⟨0, Nat.pos_of_ne_zero hw⟩} := by
          rw [show (comapF L).val = L'.val.comap e from NoncrossingPartition.coe_comap _ _]
          refine Finpartition.part_eq_of_mem _ ?_
              (mem_filter.2 ⟨mem_univ _, L'.val.mem_part hz_mem⟩)
          rw [Finpartition.parts_comap]
          exact mem_image_of_mem _ (L'.val.part_mem.2 hz_mem)
        rw [hpart_comap, hpre_img _ (L'.val.part_mem.2 hz_mem), hL'_part0]
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [shiftRightLetter, WordSeries.coeff_mk]
        congr 1; apply FreeMonoid.ext
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of]
        have hsort_img : (L.val.part ⟨0, Nat.pos_of_ne_zero hw⟩).sort =
            ((comapF L).val.part ⟨0, Nat.pos_of_ne_zero hw'ne⟩).sort.map e := by
          rw [← hpart0_img]
          refine List.SortedLT.eq_of_mem_iff (sortedLT_sort _) ?_ fun y ↦ ?_
          · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
            exact (sortedLT_sort _).pairwise.imp_of_mem fun _ _ h ↦
              he_strict (mem_univ _) (mem_univ _) h
          · simp
        have hsort_ins : (insert x (L.val.part ⟨0, Nat.pos_of_ne_zero hw⟩)).sort =
            (L.val.part ⟨0, Nat.pos_of_ne_zero hw⟩).sort ++ [x] := by
          refine List.SortedLT.eq_of_mem_iff (sortedLT_sort _) ?_ fun y ↦ ?_
          · rw [List.sortedLT_iff_pairwise, List.pairwise_append]
            refine ⟨(sortedLT_sort _).pairwise, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
            rw [List.mem_singleton.1 hb]
            exact (mem_filter.1 (L.val.part_subset _ ((mem_sort _).1 ha))).2
          · simp [or_comm]
        rw [hsort_ins, List.map_append, List.map_singleton, hsort_img, List.map_map]
        congr 1
        refine List.map_congr_left fun t _ ↦ ?_
        simp [w', e, List.get_eq_getElem]
      · rw [show (comapF L).val.parts = (L'.val.comap e).parts from
            congrArg Finpartition.parts (NoncrossingPartition.coe_comap _ _),
          Finpartition.parts_comap, filter_image, prod_image]
        · rw [← hL'_parts]
          have hfilt_eq : L'.val.parts.filter (fun C ↦ ⟨0, Nat.pos_of_ne_zero hw'ne⟩ ∉
              {t ∈ (univ : Finset (Fin w'.toList.length)) | e t ∈ C}) =
              L'.val.parts.filter (fun C ↦ ⟨0, Nat.pos_of_ne_zero hw⟩ ∉ C) := by
            ext C; simp [e]
          rw [hfilt_eq]
          refine prod_congr rfl fun C hC ↦ ?_
          rw [hcomp_a, freeCumulant_comp_of_strictMonoOn ψ (he_strict.mono fun _ _ ↦ mem_univ _),
            hpre_img C (mem_filter.1 hC).1]
        · intro C₁ hC₁ C₂ hC₂ hEq
          dsimp only at hEq
          rw [← hpre_img C₁ (mem_filter.1 hC₁).1, ← hpre_img C₂ (mem_filter.1 hC₂).1, hEq]

/-- *Multivariate Bożejko–Leinert–Speicher functional equation (right-shift form)*:
for normalized `ψ`, `η^φ * M^ψ = substRight R^{φ,ψ} M^ψ`. -/
theorem jointBooleanCumulantSeries_mul_jointMomentSeries_eq_substRight [Fintype ι]
    (φ ψ : A → R) (hψ : ψ 1 = 1) (a : ι → A) :
    jointBooleanCumulantSeries φ a * jointMomentSeries ψ a =
      WordSeries.substRight (jointCFreeCumulantSeries φ ψ a) (jointMomentSeries ψ a) := by
  ext w
  rw [← firstPartWordSum_eq_coeff_substRight ψ hψ a (jointCFreeCumulantSeries φ ψ a) w]
  by_cases hw : w.toList.length = 0
  · have hw1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.1 hw)
    subst hw1
    simp [firstPartWordSum, ← WordSeries.constantCoeff_apply]
  · rw [firstPartWordSum, dite_eq_right hw, WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal,
      Finset.sum_range_succ', List.take_zero, FreeMonoid.ofList_nil,
      ← WordSeries.constantCoeff_apply, constantCoeff_jointBooleanCumulantSeries, zero_mul,
      add_zero, ← Fin.sum_univ_eq_sum_range]
    have hne : (univ : Finset (Fin w.toList.length)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hw⟩, mem_univ _⟩
    have hmin : (univ : Finset (Fin w.toList.length)).min' hne = ⟨0, Nat.pos_of_ne_zero hw⟩ :=
      le_antisymm (min'_le _ _ (mem_univ _)) (le_min' _ _ _ fun x _ ↦ Nat.zero_le x.val)
    have hrec := NoncrossingPartition.sum_mul_prod_eq_sum_mul_sum hne
      (fun B ↦ WordSeries.coeff (FreeMonoid.ofList (B.sort.map w.toList.get))
        (jointCFreeCumulantSeries φ ψ a))
      (fun B ↦ freeCumulant ψ (a ∘ w.toList.get) B)
    simp_rw [hmin] at hrec
    rw [hrec]
    refine sum_congr rfl fun x _ ↦ congrArg₂ (· * ·) ?_ (sum_nc_filter_gt_eq_coeff ψ hψ a w x).symm
    set V := (univ : Finset (Fin w.toList.length)).filter (· ≤ x)
    have hV : V.Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hw⟩, mem_filter.2 ⟨mem_univ _, Nat.zero_le x.val⟩⟩
    have hVmin : V.min' hV = ⟨0, Nat.pos_of_ne_zero hw⟩ :=
      le_antisymm (Finset.min'_le V ⟨0, Nat.pos_of_ne_zero hw⟩
        (mem_filter.2 ⟨mem_univ _, Nat.zero_le x.val⟩))
        (Finset.le_min' V hV _ fun y _ ↦ Nat.zero_le y.val)
    have hVmax : V.max' hV = x :=
      le_antisymm (Finset.max'_le V hV x fun y hy ↦ (mem_filter.1 hy).2)
        (Finset.le_max' V x (mem_filter.2 ⟨mem_univ x, le_rfl⟩))
    have hVerase : V.erase (V.max' hV) = (univ : Finset (Fin w.toList.length)).filter (· < x) := by
      rw [hVmax]; ext y; simp only [V, mem_erase, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨hlt.ne, hlt.le⟩⟩
    have htake : (FreeMonoid.ofList (w.toList.take (x.val + 1))).toList.length = x.val + 1 := by
      simp
    have htake' : (w.toList.take (x.val + 1)).length = x.val + 1 := by simp
    rw [coeff_jointBooleanCumulantSeries _ _ _ (by rw [htake]; omega)]
    let e : Fin (FreeMonoid.ofList (w.toList.take (x.val + 1))).toList.length →
        Fin w.toList.length := fun t ↦ ⟨t.val, by have := t.isLt; omega⟩
    have he : StrictMono e := fun _ _ h ↦ h
    have himg : univ.image e = V := by
      ext y; simp only [V, mem_image, mem_univ, true_and, mem_filter]
      exact ⟨by rintro ⟨t, rfl⟩; change t.val ≤ x.val; have := t.isLt; omega,
        fun hy ↦ ⟨⟨y.val, by change y.val ≤ x.val at hy; omega⟩, Fin.ext rfl⟩⟩
    have hcomp : (a ∘ w.toList.get) ∘ e =
        a ∘ (FreeMonoid.ofList (w.toList.take (x.val + 1))).toList.get := by
      funext t; simp [e, List.get_eq_getElem]
    rw [← hcomp, booleanCumulant_comp_of_strictMonoOn φ (he.strictMonoOn _), himg,
      booleanCumulant_eq_sum_isNCPrime_cFreeCumulant φ ψ (a ∘ w.toList.get) hV]
    have hcoeff : ∀ B : Finset (Fin w.toList.length), B.Nonempty →
        WordSeries.coeff (FreeMonoid.ofList (B.sort.map w.toList.get))
          (jointCFreeCumulantSeries φ ψ a) = cFreeCumulant φ ψ (a ∘ w.toList.get) B := by
      intro B hB
      have hBlen : (FreeMonoid.ofList (B.sort.map w.toList.get)).toList.length ≠ 0 := by
        simpa using hB.card_pos.ne'
      rw [coeff_jointCFreeCumulantSeries _ _ _ _ hBlen,
        cFreeCumulant_eq_cFreeCumulant_comp_orderEmbOfFin φ ψ (a ∘ w.toList.get) B]
      have heq_len : (FreeMonoid.ofList (B.sort.map w.toList.get)).toList.length = #B := by simp
      have htr := cFreeCumulant_comp_of_strictMonoOn (s := univ) φ ψ
        ((Fin.castOrderIso heq_len).strictMono.strictMonoOn _)
        ((a ∘ w.toList.get) ∘ B.orderEmbOfFin rfl)
      rw [image_univ_of_surjective (Fin.castOrderIso heq_len).surjective] at htr
      rw [← htr]
      refine cFreeCumulant_congr φ ψ fun t _ ↦ ?_
      simp only [Function.comp_apply, FreeMonoid.toList_ofList, List.get_eq_getElem,
        List.getElem_map, Fin.castOrderIso_apply]
      exact congrArg (a ∘ w.toList.get)
        (Finset.orderEmbOfFin_apply B rfl (Fin.cast heq_len t)).symm
    have hsum1 :
        ∑ τ : {τ : Finpartition V // τ.IsNCPrime},
            cFreeCumulant φ ψ (a ∘ w.toList.get) (τ.val.outerBlockPrime hV) *
              ∏ C ∈ τ.val.innerBlocks, freeCumulant ψ (a ∘ w.toList.get) C =
        ∑ τ : {τ : Finpartition V // τ.IsNCPrime},
            WordSeries.coeff (FreeMonoid.ofList ((τ.val.outerBlockPrime hV).sort.map w.toList.get))
              (jointCFreeCumulantSeries φ ψ a) *
              ∏ C ∈ τ.val.innerBlocks, freeCumulant ψ (a ∘ w.toList.get) C :=
      sum_congr rfl fun τ _ ↦ congrArg (· * _)
        (hcoeff _ (τ.val.nonempty_of_mem_parts (τ.val.outerBlockPrime_mem_parts hV))).symm
    have hsum2 := sum_isNCPrime_eq_sum_erase_max hV
      (fun B : Finset (Fin w.toList.length) ↦
        WordSeries.coeff (FreeMonoid.ofList ((B.sort (· ≤ ·)).map w.toList.get))
          (jointCFreeCumulantSeries φ ψ a))
      (fun B ↦ freeCumulant ψ (a ∘ w.toList.get) B)
    rw [hsum1, hsum2]
    simp_rw [hVmax, hVmin]
    refine Fintype.sum_equiv (Equiv.cast (congrArg NoncrossingPartition hVerase)) _ _ fun L ↦ ?_
    have hcast_eq : ∀ {s₁ s₂ : Finset (Fin w.toList.length)} (h : s₁ = s₂)
        (Q : NoncrossingPartition s₁),
        (Equiv.cast (congrArg NoncrossingPartition h) Q).val.parts = Q.val.parts ∧
        (Equiv.cast (congrArg NoncrossingPartition h) Q).val.part ⟨0, Nat.pos_of_ne_zero hw⟩ =
          Q.val.part ⟨0, Nat.pos_of_ne_zero hw⟩ := by
      rintro s₁ _ rfl Q; exact ⟨rfl, rfl⟩
    rw [(hcast_eq hVerase L).1, (hcast_eq hVerase L).2]

/-- *Multivariate Bożejko–Leinert–Speicher functional equation (left-shift form)*:
for normalized `ψ`, `M^ψ * η^φ = substLeft R^{φ,ψ} M^ψ`. -/
theorem jointMomentSeries_mul_jointBooleanCumulantSeries_eq_substLeft [Fintype ι]
    (φ ψ : A → R) (hψ : ψ 1 = 1) (a : ι → A) :
    jointMomentSeries ψ a * jointBooleanCumulantSeries φ a =
      WordSeries.substLeft (jointCFreeCumulantSeries φ ψ a) (jointMomentSeries ψ a) := by
  have hS : WordSeries.constantCoeff (jointMomentSeries ψ a) = 1 := by simp [hψ]
  have h := congrArg (jointMomentSeries ψ a * ·)
    (jointBooleanCumulantSeries_mul_jointMomentSeries_eq_substRight φ ψ hψ a)
  rw [mul_substRight_eq_substLeft_mul] at h
  have h' := congrArg (· * WordSeries.invUnit (jointMomentSeries ψ a)) h
  simpa only [mul_assoc, WordSeries.mul_invUnit hS, mul_one] using h'

/-- *Explicit left-shift BLS formula*:
`η^φ = (M^ψ)⁻¹ * substLeft R^{φ,ψ} M^ψ` for normalized `ψ`. -/
theorem jointBooleanCumulantSeries_eq_invUnit_mul_substLeft [Fintype ι]
    (φ ψ : A → R) (hψ : ψ 1 = 1) (a : ι → A) :
    jointBooleanCumulantSeries φ a =
      WordSeries.invUnit (jointMomentSeries ψ a) *
        WordSeries.substLeft (jointCFreeCumulantSeries φ ψ a) (jointMomentSeries ψ a) := by
  have hS : WordSeries.constantCoeff (jointMomentSeries ψ a) = 1 := by simp [hψ]
  rw [← jointMomentSeries_mul_jointBooleanCumulantSeries_eq_substLeft φ ψ hψ a,
    ← mul_assoc, WordSeries.invUnit_mul hS, one_mul]

/-- *Explicit right-shift BLS formula*:
`η^φ = substRight R^{φ,ψ} M^ψ * (M^ψ)⁻¹` for normalized `ψ`. -/
theorem jointBooleanCumulantSeries_eq_substRight_mul_invUnit [Fintype ι]
    (φ ψ : A → R) (hψ : ψ 1 = 1) (a : ι → A) :
    jointBooleanCumulantSeries φ a =
      WordSeries.substRight (jointCFreeCumulantSeries φ ψ a) (jointMomentSeries ψ a) *
        WordSeries.invUnit (jointMomentSeries ψ a) := by
  have hS : WordSeries.constantCoeff (jointMomentSeries ψ a) = 1 := by simp [hψ]
  rw [← jointBooleanCumulantSeries_mul_jointMomentSeries_eq_substRight φ ψ hψ a,
    mul_assoc, WordSeries.mul_invUnit hS, mul_one]

/-- *Left-shift inversion formula* recovering `R^{φ,ψ}` from `M^ψ` and `η^φ`. -/
theorem jointCFreeCumulantSeries_eq_substLeft_invLeft [Fintype ι]
    (φ ψ : A → R) (hψ : ψ 1 = 1) (a : ι → A) :
    jointCFreeCumulantSeries φ ψ a =
      WordSeries.substLeft (jointMomentSeries ψ a * jointBooleanCumulantSeries φ a)
        (WordSeries.invLeft (jointMomentSeries ψ a)) := by
  have hS : WordSeries.constantCoeff (jointMomentSeries ψ a) = 1 := by simp [hψ]
  rw [jointMomentSeries_mul_jointBooleanCumulantSeries_eq_substLeft φ ψ hψ a,
    WordSeries.substLeft_substLeft_invLeft _ hS]

/-- *Right-shift inversion formula* recovering `R^{φ,ψ}` from `η^φ` and `M^ψ`. -/
theorem jointCFreeCumulantSeries_eq_substRight_invRight [Fintype ι]
    (φ ψ : A → R) (hψ : ψ 1 = 1) (a : ι → A) :
    jointCFreeCumulantSeries φ ψ a =
      WordSeries.substRight (jointBooleanCumulantSeries φ a * jointMomentSeries ψ a)
        (WordSeries.invRight (jointMomentSeries ψ a)) := by
  have hS : WordSeries.constantCoeff (jointMomentSeries ψ a) = 1 := by simp [hψ]
  rw [jointBooleanCumulantSeries_mul_jointMomentSeries_eq_substRight φ ψ hψ a,
    WordSeries.substRight_substRight_invRight _ hS]

/-- *Voiculescu multivariate free functional equation (right-shift form)*:
`M^ψ = 1 + substRight R^ψ M^ψ` for normalized `ψ`. -/
theorem jointMomentSeries_eq_one_add_substRight_jointRSeries [Fintype ι]
    (ψ : A → R) (hψ : ψ 1 = 1) (a : ι → A) :
    jointMomentSeries ψ a =
      1 + WordSeries.substRight (jointRSeries ψ a) (jointMomentSeries ψ a) := by
  rw [← jointCFreeCumulantSeries_self ψ a,
    ← jointBooleanCumulantSeries_mul_jointMomentSeries_eq_substRight ψ ψ hψ a]
  exact jointMomentSeries_eq_one_add_jointBooleanCumulantSeries_mul ψ hψ a

/-- *Voiculescu multivariate free functional equation (left-shift form)*:
`M^ψ = 1 + substLeft R^ψ M^ψ` for normalized `ψ`. -/
theorem jointMomentSeries_eq_one_add_substLeft_jointRSeries [Fintype ι]
    (ψ : A → R) (hψ : ψ 1 = 1) (a : ι → A) :
    jointMomentSeries ψ a =
      1 + WordSeries.substLeft (jointRSeries ψ a) (jointMomentSeries ψ a) := by
  have hmul : jointMomentSeries ψ a * jointBooleanCumulantSeries ψ a =
      jointMomentSeries ψ a - 1 := by
    have h := jointMomentSeries_mul_one_sub_jointBooleanCumulantSeries ψ hψ a
    rw [mul_sub, mul_one] at h
    exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.1 h).symm
  rw [← jointCFreeCumulantSeries_self ψ a,
    ← jointMomentSeries_mul_jointBooleanCumulantSeries_eq_substLeft ψ ψ hψ a, hmul,
    add_sub_cancel]

/-- *Left-shift inversion formula for Voiculescu's multivariate R-series*:
`R^ψ = substLeft M^ψ (invLeft M^ψ) - 1` for normalized `ψ`. -/
theorem jointRSeries_eq_substLeft_invLeft_sub_one [Fintype ι]
    (ψ : A → R) (hψ : ψ 1 = 1) (a : ι → A) :
    jointRSeries ψ a =
      WordSeries.substLeft (jointMomentSeries ψ a)
        (WordSeries.invLeft (jointMomentSeries ψ a)) - 1 := by
  have hS : WordSeries.constantCoeff (jointMomentSeries ψ a) = 1 := by simp [hψ]
  have h := congrArg (fun f ↦ WordSeries.substLeft f (WordSeries.invLeft (jointMomentSeries ψ a)))
    (jointMomentSeries_eq_one_add_substLeft_jointRSeries ψ hψ a)
  rw [WordSeries.substLeft_add, WordSeries.substLeft_one,
    WordSeries.substLeft_substLeft_invLeft _ hS] at h
  exact eq_sub_of_add_eq' h.symm

/-- *Right-shift inversion formula for Voiculescu's multivariate R-series*:
`R^ψ = substRight M^ψ (invRight M^ψ) - 1` for normalized `ψ`. -/
theorem jointRSeries_eq_substRight_invRight_sub_one [Fintype ι]
    (ψ : A → R) (hψ : ψ 1 = 1) (a : ι → A) :
    jointRSeries ψ a =
      WordSeries.substRight (jointMomentSeries ψ a)
        (WordSeries.invRight (jointMomentSeries ψ a)) - 1 := by
  have hS : WordSeries.constantCoeff (jointMomentSeries ψ a) = 1 := by simp [hψ]
  have h := congrArg (fun f ↦ WordSeries.substRight f (WordSeries.invRight (jointMomentSeries ψ a)))
    (jointMomentSeries_eq_one_add_substRight_jointRSeries ψ hψ a)
  rw [WordSeries.substRight_add, WordSeries.substRight_one,
    WordSeries.substRight_substRight_invRight _ hS] at h
  exact eq_sub_of_add_eq' h.symm

end MultivariateBLS

end ProbabilityTheory
