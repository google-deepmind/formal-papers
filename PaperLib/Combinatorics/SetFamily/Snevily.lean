module

public import PaperLib.Combinatorics.SetFamily.KleitmanDiameter
public import PaperLib.Combinatorics.SetFamily.LinearAlgebra
public import PaperLib.Combinatorics.SetFamily.Trace

import PaperLib.Combinatorics.SetFamily.Sperner
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Triangular Point-Evaluation Independence, Kleitman Odd-Diameter Balls, and Snevily's Conjecture

This module develops three foundational components of linear-algebraic and Sperner extremal set
theory:

1. **Triangular point-evaluation linear independence and multilinear dimension bounds**: over any
   additively and multiplicatively cancellative semiring `K`, upper-triangular (`f i (z j) = 0` for
   `i < j`) and lower-triangular (`f i (z j) = 0` for `j < i`) function families with nonzero
   diagonal evaluations `f i (z i) ≠ 0` along a linearly ordered index type are `K`-linearly
   independent (`Function.linearIndependent_of_triangular_lt`,
   `Function.linearIndependent_of_triangular_gt`). Combined with degree-`1` membership of single-
   and two-set affine intersection forms in `Finset.multilinearSubmodule K α 1`, this yields direct
   and coproduct dimension bounds in `Finset.multilinearSubmodule K α s`.
2. **Kleitman's odd-diameter balls and symmetric-difference translations**: for `y : α` and `k : ℕ`,
   `Finset.kleitmanOddBallFamily y k = {F ∈ univ.powerset | #(F.erase y) ≤ k}` is bridged directly
   to the Boolean-cube cylinder `Finset.kleitmanOddBall`, giving exact cardinality
   `2 * ∑ i ∈ range (k + 1), (Fintype.card α - 1).choose i` and symmetric-difference diameter at
   most `2 * k + 1` (attained whenever `2 * k + 1 ≤ Fintype.card α`), while `Finset.symmDiffFamily`
   preserves pairwise symmetric-difference bounds and composes via symmetric difference of centers.
3. **Snevily's 1995 Conjecture and its Sperner `L`-intersecting strengthening**: canonical
   formulations `Finset.SnevilyConjectureAt` / `Finset.SnevilyConjecture` and
   `Finset.SpernerLIntersectingConjectureAt` / `Finset.SpernerLIntersectingConjecture` under
   standard Lean axioms, paired with arbitrary `[Fintype α]` carrier equivalences, automatic
   Sperner (antichain) structure of separated-layer `L`-intersecting families, the unconditional
   Lubell–Yamamoto–Meshalkin proof of `SnevilyConjectureAt` for `n ≤ 2 * #L + 1`, the pointwise
   conditional implication `SpernerLIntersectingConjectureAt n L → SnevilyConjectureAt n L K`,
   unconditional proofs of the Ray-Chaudhuri–Wilson (`#K ≤ 1`) and `L = ∅` cases, and Snevily's
   unconditional consecutive initial-interval theorem (`L = range s`) with slice equality
   rigidity.

## Main declarations

* `Function.linearIndependent_of_triangular_lt`, `Function.linearIndependent_of_triangular_gt`:
  upper- and lower-triangular point-evaluation criteria for linear independence.
* `Finset.affineInterForm_mem_multilinearSubmodule`,
  `Finset.affineInterDiffForm_mem_multilinearSubmodule`,
  `Finset.card_le_sum_choose_of_linearIndependent_mem`,
  `Finset.card_add_card_le_sum_choose_of_linearIndependent_mem`: degree-`1` affine intersection
  forms and dimension bounds in `Finset.multilinearSubmodule`.
* `Finset.kleitmanOddBallFamily`, `Finset.kleitmanOddBallFamily_eq_image_kleitmanOddBall`,
  `Finset.image_kleitmanOddBall_eq_symmDiffFamily`, `Finset.card_kleitmanOddBallFamily`,
  `Finset.card_symmDiff_le_of_mem_kleitmanOddBallFamily`,
  `Finset.exists_mem_kleitmanOddBallFamily_card_symmDiff_eq`: Kleitman's odd-diameter ball, bridge
  to `Finset.kleitmanOddBall`, exact enumeration, diameter `2 * k + 1` bound, and attainment.
* `Finset.symmDiffFamily_comp`, `Finset.subset_symmDiffFamily_iff`,
  `Finset.forall_card_symmDiff_le_symmDiffFamily_iff`: composition, inclusion transport, and
  diameter invariance for symmetric-difference translations.
* `Finset.SnevilyConjectureAt`, `Finset.SnevilyConjecture`,
  `Finset.SpernerLIntersectingConjectureAt`, `Finset.SpernerLIntersectingConjecture`: canonical
  statements of Snevily's conjecture and its Sperner strengthening under standard Lean axioms.
* `Finset.isAntichain_of_forall_card_mem_isIntersectingOf`,
  `Finset.card_le_of_isAntichain_forall_choose_le`,
  `Finset.card_le_choose_of_isAntichain_forall_card_le`,
  `Finset.card_eq_choose_iff_of_isAntichain_forall_card_le`,
  `Finset.snevilyConjectureAt_of_le_two_mul_add_one`,
  `Finset.snevilyConjectureAt_of_spernerLIntersectingConjectureAt`,
  `Finset.snevilyConjectureAt_of_card_le_one`,
  `Finset.card_le_choose_of_isAntichain_isIntersectingOf_range`,
  `Finset.card_eq_choose_iff_of_isAntichain_isIntersectingOf_range`,
  `Finset.spernerLIntersectingConjectureAt_range`, `Finset.snevilyConjectureAt_range`: structural
  reductions, conditional implication, and unconditionally proved cases of Snevily's conjecture.

## References

* Jun Gao, Hong Liu, Zixiang Xu, *Stability Through Non-Shadows*, arXiv:2212.07821 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped FinsetFamily symmDiff

/-! ### Triangular point-evaluation criteria for linear independence -/

namespace Function

/-- **Upper-Triangular Point-Evaluation Criterion**: over any additively and multiplicatively
cancellative semiring `K`, if `(f i)_{i : ι}` is a family of functions `α → K` indexed by a
linearly ordered type `ι` and `(z i)_{i : ι}` are points in `α` satisfying `f i (z j) = 0` whenever
`i < j` and `f i (z i) ≠ 0` for every `i`, then `f` is linearly independent over `K`. -/
theorem linearIndependent_of_triangular_lt {ι α K : Type*} [LinearOrder ι]
    [Semiring K] [IsCancelAdd K] [IsCancelMulZero K] {f : ι → α → K} {z : ι → α}
    (h₀ : ∀ i j, i < j → f i (z j) = 0) (hp : ∀ i, f i (z i) ≠ 0) :
    LinearIndependent K f := by
  classical
  rw [linearIndependent_iff'ₛ]
  intro s g₁ g₂ heq i hi
  by_contra hne
  let D : Finset ι := s.filter fun k ↦ g₁ k ≠ g₂ k
  have hD : D.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  let j : ι := D.max' hD
  have hjD : j ∈ D := Finset.max'_mem D hD
  have hjs : j ∈ s := (Finset.mem_filter.mp hjD).1
  have hj_ne : g₁ j ≠ g₂ j := (Finset.mem_filter.mp hjD).2
  have heval : ∑ k ∈ s, g₁ k * f k (z j) = ∑ k ∈ s, g₂ k * f k (z j) := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun heq (z j)
  rw [← Finset.add_sum_erase _ _ hjs, ← Finset.add_sum_erase _ _ hjs] at heval
  have hrest : ∑ k ∈ s.erase j, g₁ k * f k (z j) = ∑ k ∈ s.erase j, g₂ k * f k (z j) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hlt | hgt
    · rw [h₀ k j hlt, mul_zero, mul_zero]
    · have hgk : g₁ k = g₂ k := by
        by_contra hgk
        exact not_le_of_gt hgt
          (Finset.le_max' D k (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hk, hgk⟩))
      rw [hgk]
  rw [hrest] at heval
  exact hj_ne (mul_right_cancel₀ (hp j) (add_right_cancel heval))

/-- **Lower-Triangular Point-Evaluation Criterion**: over any additively and multiplicatively
cancellative semiring `K`, if `(f i)_{i : ι}` is a family of functions `α → K` indexed by a
linearly ordered type `ι` and `(z i)_{i : ι}` are points in `α` satisfying `f i (z j) = 0` whenever
`j < i` and `f i (z i) ≠ 0` for every `i`, then `f` is linearly independent over `K`. -/
theorem linearIndependent_of_triangular_gt {ι α K : Type*} [LinearOrder ι]
    [Semiring K] [IsCancelAdd K] [IsCancelMulZero K] {f : ι → α → K} {z : ι → α}
    (h₀ : ∀ i j, j < i → f i (z j) = 0) (hp : ∀ i, f i (z i) ≠ 0) :
    LinearIndependent K f :=
  (linearIndependent_of_triangular_lt (ι := ιᵒᵈ) (f := f ∘ OrderDual.ofDual)
    (z := z ∘ OrderDual.ofDual) (fun _ _ hij ↦ h₀ _ _ hij) (fun _ ↦ hp _)).comp
    OrderDual.toDual OrderDual.toDual.injective

end Function

namespace Finset

/-! ### Multilinear affine intersection forms and dimension bounds -/

section MultilinearAffine

variable {K α : Type*} [Field K] [DecidableEq α] [Fintype α]

/-- For every subset `A : Finset α` and scalar `c : K`, the affine intersection form
`fun S ↦ (#(A ∩ S) : K) - c` belongs to the degree-`1` multilinear space
`multilinearSubmodule K α 1`. -/
theorem affineInterForm_mem_multilinearSubmodule (A : Finset α) (c : K) :
    (fun S : Finset α ↦ (#(A ∩ S) : K) - c) ∈ multilinearSubmodule K α 1 := by
  have heq : (fun S : Finset α ↦ (#(A ∩ S) : K) - c) =
      (∑ a ∈ A, subsetMonomial K {a}) - c • subsetMonomial K (∅ : Finset α) := by
    ext S
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_apply, sum_subsetMonomial_singleton]
    simp
  rw [heq]
  exact sub_mem (sum_mem fun a _ ↦ subsetMonomial_mem_multilinearSubmodule (by simp))
    (Submodule.smul_mem _ c (subsetMonomial_mem_multilinearSubmodule (by simp)))

/-- For any subsets `A B : Finset α` and scalars `a b c : K`, the two-set affine intersection form
`fun S ↦ a * (#(A ∩ S) : K) + b * (#(B ∩ S) : K) - c` belongs to `multilinearSubmodule K α 1`. -/
theorem affineInterDiffForm_mem_multilinearSubmodule (A B : Finset α) (a b c : K) :
    (fun S : Finset α ↦ a * (#(A ∩ S) : K) + b * (#(B ∩ S) : K) - c) ∈
      multilinearSubmodule K α 1 := by
  have heq : (fun S : Finset α ↦ a * (#(A ∩ S) : K) + b * (#(B ∩ S) : K) - c) =
      a • (fun S : Finset α ↦ (#(A ∩ S) : K) - 0) +
        b • (fun S : Finset α ↦ (#(B ∩ S) : K) - 0) -
        c • (1 : Finset α → K) := by
    ext S
    simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact sub_mem
    (add_mem (Submodule.smul_mem _ a (affineInterForm_mem_multilinearSubmodule A 0))
      (Submodule.smul_mem _ b (affineInterForm_mem_multilinearSubmodule B 0)))
    (Submodule.smul_mem _ c (one_mem_multilinearSubmodule 1))

/-- Any finite `K`-linearly independent family `(f i)_{i : ι}` contained in
`multilinearSubmodule K α s` has index cardinality at most
`∑ i ∈ range (s + 1), (Fintype.card α).choose i`. -/
theorem card_le_sum_choose_of_linearIndependent_mem {ι : Type*} [Fintype ι] {s : ℕ}
    {f : ι → Finset α → K} (hf_mem : ∀ i, f i ∈ multilinearSubmodule K α s)
    (hf_li : LinearIndependent K f) :
    Fintype.card ι ≤ ∑ i ∈ range (s + 1), (Fintype.card α).choose i := by
  let g : ι → multilinearSubmodule K α s := fun i ↦ ⟨f i, hf_mem i⟩
  have hg : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff] at hf_li ⊢
    exact fun c hc i ↦ hf_li c (by simpa [g] using congr_arg Subtype.val hc) i
  simpa [finrank_multilinearSubmodule] using hg.fintype_card_le_finrank

/-- Coproduct dimension bound in `multilinearSubmodule K α s`: if `f₁ : ι₁ → Finset α → K` and
`f₂ : ι₂ → Finset α → K` lie in `multilinearSubmodule K α s` and `Sum.elim f₁ f₂` is `K`-linearly
independent, then `Fintype.card ι₁ + Fintype.card ι₂ ≤ ∑ i ∈ range (s + 1), (card α).choose i`. -/
theorem card_add_card_le_sum_choose_of_linearIndependent_mem {ι₁ ι₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] {s : ℕ} {f₁ : ι₁ → Finset α → K} {f₂ : ι₂ → Finset α → K}
    (hf₁ : ∀ i, f₁ i ∈ multilinearSubmodule K α s)
    (hf₂ : ∀ j, f₂ j ∈ multilinearSubmodule K α s)
    (hli : LinearIndependent K (Sum.elim f₁ f₂)) :
    Fintype.card ι₁ + Fintype.card ι₂ ≤ ∑ i ∈ range (s + 1), (Fintype.card α).choose i := by
  simpa only [Fintype.card_sum] using
    card_le_sum_choose_of_linearIndependent_mem (Sum.rec hf₁ hf₂) hli

end MultilinearAffine

/-! ### Kleitman odd-diameter balls and symmetric-difference translations -/

section KleitmanOddBallFamily

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Kleitman's odd-diameter ball `{F ∈ univ.powerset | #(F.erase y) ≤ k}` on a finite ground type
`α` centered at `y : α` with radius `k`, realizing the extremal family of odd symmetric-difference
diameter `2 * k + 1`. -/
def kleitmanOddBallFamily (y : α) (k : ℕ) : Finset (Finset α) :=
  {F ∈ univ.powerset | #(F.erase y) ≤ k}

/-- Definitional unfolding of `Finset.kleitmanOddBallFamily`. -/
theorem kleitmanOddBallFamily_def (y : α) (k : ℕ) :
    kleitmanOddBallFamily y k = {F ∈ (univ : Finset α).powerset | #(F.erase y) ≤ k} := by
  rfl

/-- Membership characterization for `Finset.kleitmanOddBallFamily`. -/
@[simp, grind =]
theorem mem_kleitmanOddBallFamily {y : α} {k : ℕ} {F : Finset α} :
    F ∈ kleitmanOddBallFamily y k ↔ #(F.erase y) ≤ k := by
  simp [kleitmanOddBallFamily]

/-- The empty set belongs to every Kleitman odd-diameter ball. -/
theorem empty_mem_kleitmanOddBallFamily (y : α) (k : ℕ) : ∅ ∈ kleitmanOddBallFamily y k := by
  simp

/-- The center singleton `{y}` belongs to every `kleitmanOddBallFamily y k`. -/
theorem singleton_mem_kleitmanOddBallFamily (y : α) (k : ℕ) : {y} ∈ kleitmanOddBallFamily y k := by
  simp

/-- Every Kleitman odd-diameter ball is nonempty. -/
theorem kleitmanOddBallFamily_nonempty (y : α) (k : ℕ) : (kleitmanOddBallFamily y k).Nonempty :=
  ⟨∅, empty_mem_kleitmanOddBallFamily y k⟩

/-- At radius `0`, `kleitmanOddBallFamily y 0` consists precisely of `∅` and `{y}`. -/
@[simp]
theorem kleitmanOddBallFamily_zero (y : α) : kleitmanOddBallFamily y 0 = {∅, {y}} := by
  ext F
  simp only [mem_kleitmanOddBallFamily, Nat.le_zero, card_eq_zero, erase_eq_empty_iff, mem_insert,
    mem_singleton]

/-- Monotonicity of `kleitmanOddBallFamily y k` in the radius `k`. -/
@[gcongr]
theorem kleitmanOddBallFamily_mono {y : α} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    kleitmanOddBallFamily y k₁ ⊆ kleitmanOddBallFamily y k₂ := fun _F hF ↦ by
  rw [mem_kleitmanOddBallFamily] at hF ⊢
  exact hF.trans hk

/-- Every Kleitman odd-diameter ball is downward closed under set inclusion. -/
theorem isLowerSet_kleitmanOddBallFamily (y : α) (k : ℕ) :
    IsLowerSet (kleitmanOddBallFamily y k : Set (Finset α)) := fun _F _G hGF hF ↦ by
  rw [mem_coe, mem_kleitmanOddBallFamily] at hF ⊢
  exact (card_le_card (erase_subset_erase y hGF)).trans hF

/-- The radius-`k` Hamming ball `powersetCardLe k univ` is contained in
`kleitmanOddBallFamily y k`. -/
theorem powersetCardLe_subset_kleitmanOddBallFamily (y : α) (k : ℕ) :
    powersetCardLe k univ ⊆ kleitmanOddBallFamily y k := fun F hF ↦ by
  rw [mem_powersetCardLe] at hF
  exact mem_kleitmanOddBallFamily.mpr ((card_erase_le).trans hF.2)

/-- Every Kleitman odd-diameter ball `kleitmanOddBallFamily y k` is contained in the
radius-`(k + 1)` Hamming ball `powersetCardLe (k + 1) univ`. -/
theorem kleitmanOddBallFamily_subset_powersetCardLe_succ (y : α) (k : ℕ) :
    kleitmanOddBallFamily y k ⊆ powersetCardLe (k + 1) univ := fun F hF ↦ by
  rw [mem_kleitmanOddBallFamily] at hF
  rw [mem_powersetCardLe]
  refine ⟨subset_univ F, ?_⟩
  have hsub : F ⊆ insert y (F.erase y) := fun x hx ↦ by
    by_cases hxy : x = y
    · subst hxy
      exact mem_insert_self x _
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hxy, hx⟩)
  exact (card_le_card hsub).trans ((card_insert_le y _).trans (Nat.add_le_add_right hF 1))

/-- Boolean-cube indicator bridge for `Finset.kleitmanOddBallFamily`: an indicator vector
`fun i ↦ decide (i ∈ F)` belongs to `kleitmanOddBall (fun _ ↦ false) y k` if and only if
`F ∈ kleitmanOddBallFamily y k`. -/
theorem boolIndicator_mem_kleitmanOddBall_false_iff {y : α} {k : ℕ} {F : Finset α} :
    (fun i ↦ decide (i ∈ F)) ∈ kleitmanOddBall (fun _ : α ↦ false) y k ↔
      F ∈ kleitmanOddBallFamily y k := by
  rw [mem_kleitmanOddBall, mem_kleitmanOddBallFamily]
  have hfil : ((univ : Finset α).erase y).filter (fun i ↦ false ≠ decide (i ∈ F)) =
      F.erase y := by
    ext i
    simp [and_comm]
  rw [hfil]

/-- Image realization of `Finset.kleitmanOddBallFamily` from `Finset.kleitmanOddBall`:
`kleitmanOddBallFamily y k` is the support image of `kleitmanOddBall (fun _ ↦ false) y k`. -/
theorem kleitmanOddBallFamily_eq_image_kleitmanOddBall (y : α) (k : ℕ) :
    kleitmanOddBallFamily y k =
      (kleitmanOddBall (fun _ : α ↦ false) y k).image
        (fun v ↦ univ.filter fun i ↦ v i = true) := by
  ext F
  simp only [mem_image, mem_kleitmanOddBall, mem_kleitmanOddBallFamily]
  constructor
  · intro hF
    refine ⟨fun i ↦ decide (i ∈ F), ?_, ?_⟩
    · have hfil : ((univ : Finset α).erase y).filter (fun i ↦ false ≠ decide (i ∈ F)) =
          F.erase y := by
        ext i; simp [and_comm]
      rwa [hfil]
    · ext i; simp
  · rintro ⟨v, hv, rfl⟩
    have hfil : (univ.filter fun i : α ↦ v i = true).erase y =
        (univ.erase y).filter (fun i ↦ false ≠ v i) := by
      ext i
      cases hv_i : v i <;> simp [hv_i, and_comm]
    rwa [hfil]

/-- Exact cardinality of Kleitman's odd-diameter ball, factored onto `Finset.card_kleitmanOddBall`:
`#(kleitmanOddBallFamily y k) = 2 * ∑ i ∈ range (k + 1), (Fintype.card α - 1).choose i`. -/
@[simp]
theorem card_kleitmanOddBallFamily (y : α) (k : ℕ) :
    #(kleitmanOddBallFamily y k) = 2 * ∑ i ∈ range (k + 1), (Fintype.card α - 1).choose i := by
  rw [kleitmanOddBallFamily_eq_image_kleitmanOddBall,
    card_image_of_injective _ (fun u v huv ↦ funext fun i ↦ by
      have hu := Finset.ext_iff.mp huv i
      simp only [mem_filter, mem_univ, true_and] at hu
      cases hui : u i <;> cases hvi : v i <;> simp_all),
    card_kleitmanOddBall]

/-- Exact cardinality of `kleitmanOddBallFamily y k` indexed over `Iic k`. -/
theorem card_kleitmanOddBallFamily_eq_two_mul_sum_Iic (y : α) (k : ℕ) :
    #(kleitmanOddBallFamily y k) = 2 * ∑ i ∈ Iic k, (Fintype.card α - 1).choose i := by
  rw [card_kleitmanOddBallFamily, Nat.range_succ_eq_Iic]

/-- Every pair of members `A, B ∈ kleitmanOddBallFamily y k` has symmetric-difference cardinality at
most `2 * k + 1`, deduced from `Finset.hammingDist_le_of_mem_kleitmanOddBall`. -/
theorem card_symmDiff_le_of_mem_kleitmanOddBallFamily {y : α} {k : ℕ} {A B : Finset α}
    (hA : A ∈ kleitmanOddBallFamily y k) (hB : B ∈ kleitmanOddBallFamily y k) :
    #(A ∆ B) ≤ 2 * k + 1 := by
  have hu : (fun i ↦ decide (i ∈ A)) ∈ kleitmanOddBall (fun _ : α ↦ false) y k :=
    boolIndicator_mem_kleitmanOddBall_false_iff.mpr hA
  have hv : (fun i ↦ decide (i ∈ B)) ∈ kleitmanOddBall (fun _ : α ↦ false) y k :=
    boolIndicator_mem_kleitmanOddBall_false_iff.mpr hB
  have hhd := hammingDist_le_of_mem_kleitmanOddBall hu hv
  have hcard : #(A ∆ B) = hammingDist (fun i ↦ decide (i ∈ A)) (fun i ↦ decide (i ∈ B)) := by
    rw [hammingDist]
    refine congrArg card ?_
    ext i
    simp only [mem_symmDiff, mem_filter, mem_univ, true_and, ne_eq, decide_eq_decide]
    tauto
  exact hcard ▸ hhd

/-- Attainment of the odd diameter `2 * k + 1` on `kleitmanOddBallFamily y k`: whenever
`2 * k + 1 ≤ Fintype.card α`, there exist `A, B ∈ kleitmanOddBallFamily y k` with
`#(A ∆ B) = 2 * k + 1`. -/
theorem exists_mem_kleitmanOddBallFamily_card_symmDiff_eq {y : α} {k : ℕ}
    (hk : 2 * k + 1 ≤ Fintype.card α) :
    ∃ A ∈ kleitmanOddBallFamily y k, ∃ B ∈ kleitmanOddBallFamily y k, #(A ∆ B) = 2 * k + 1 := by
  have hcard_erase : k ≤ #(univ.erase y) := by
    rw [card_erase_of_mem (mem_univ y), card_univ]
    omega
  obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq hcard_erase
  have hcard_sdiff : k ≤ #((univ.erase y) \ A) := by
    rw [card_sdiff_of_subset hAsub, card_erase_of_mem (mem_univ y), card_univ, hAcard]
    omega
  obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq hcard_sdiff
  have hyA : y ∉ A := (subset_erase.mp hAsub).2
  have hyB' : y ∉ B' := (subset_erase.mp (hB'sub.trans sdiff_subset)).2
  have hdisjAB' : Disjoint A B' := by
    rw [disjoint_right]
    exact fun x hxB' ↦ (mem_sdiff.mp (hB'sub hxB')).2
  have hdisjAB : Disjoint A (insert y B') :=
    disjoint_insert_right.mpr ⟨hyA, hdisjAB'⟩
  have hsymm_eq : A ∆ insert y B' = A ∪ insert y B' := by
    ext x
    simp only [mem_symmDiff, mem_union]
    exact ⟨fun h ↦ h.imp And.left And.left, fun h ↦ h.imp
      (fun hxA ↦ ⟨hxA, disjoint_left.mp hdisjAB hxA⟩)
      (fun hxB ↦ ⟨hxB, disjoint_right.mp hdisjAB hxB⟩)⟩
  refine ⟨A, ?_, insert y B', ?_, ?_⟩
  · rw [mem_kleitmanOddBallFamily, erase_eq_of_notMem hyA, hAcard]
  · rw [mem_kleitmanOddBallFamily, erase_insert hyB', hB'card]
  · rw [hsymm_eq, card_union_of_disjoint hdisjAB, card_insert_of_notMem hyB', hAcard, hB'card]
    omega

end KleitmanOddBallFamily

section SymmDiffFamilyCalculus

variable {α : Type*} [DecidableEq α]

/-- Direct symmetric-difference membership criterion for `Finset.symmDiffFamily`:
`A ∈ symmDiffFamily S ℱ ↔ A ∆ S ∈ ℱ`. -/
theorem mem_symmDiffFamily_iff_symmDiff_mem {S A : Finset α} {ℱ : Finset (Finset α)} :
    A ∈ symmDiffFamily S ℱ ↔ A ∆ S ∈ ℱ := by
  rw [mem_symmDiffFamily]
  refine ⟨fun ⟨B, hB, hSB⟩ ↦ ?_, fun hAS ↦ ⟨A ∆ S, hAS, ?_⟩⟩
  · rwa [← hSB, symmDiff_comm S B, symmDiff_symmDiff_cancel_right]
  · rw [symmDiff_comm A S, symmDiff_symmDiff_cancel_left]

/-- If `A ∈ ℱ`, then `S ∆ A ∈ symmDiffFamily S ℱ`. -/
theorem symmDiff_mem_symmDiffFamily {S A : Finset α} {ℱ : Finset (Finset α)} (hA : A ∈ ℱ) :
    S ∆ A ∈ symmDiffFamily S ℱ :=
  mem_symmDiffFamily.mpr ⟨A, hA, rfl⟩

/-- Translating a family `ℱ` by any member `U ∈ ℱ` places `∅` into `symmDiffFamily U ℱ`. -/
theorem empty_mem_symmDiffFamily_self {U : Finset α} {ℱ : Finset (Finset α)} (hU : U ∈ ℱ) :
    ∅ ∈ symmDiffFamily U ℱ :=
  mem_symmDiffFamily.mpr ⟨U, hU, symmDiff_self U⟩

/-- Composition law for symmetric-difference translations:
`symmDiffFamily S₁ (symmDiffFamily S₂ 𝒢) = symmDiffFamily (S₁ ∆ S₂) 𝒢`. -/
theorem symmDiffFamily_comp (S₁ S₂ : Finset α) (𝒢 : Finset (Finset α)) :
    symmDiffFamily S₁ (symmDiffFamily S₂ 𝒢) = symmDiffFamily (S₁ ∆ S₂) 𝒢 := by
  rw [symmDiffFamily_def, symmDiffFamily_def, symmDiffFamily_def, image_image]
  exact congrArg (fun f ↦ 𝒢.image f) (funext fun A ↦ (symmDiff_assoc S₁ S₂ A).symm)

/-- Family inclusion commutes across `symmDiffFamily` via involution:
`ℱ ⊆ symmDiffFamily S 𝒢 ↔ symmDiffFamily S ℱ ⊆ 𝒢`. -/
theorem subset_symmDiffFamily_iff {S : Finset α} {ℱ 𝒢 : Finset (Finset α)} :
    ℱ ⊆ symmDiffFamily S 𝒢 ↔ symmDiffFamily S ℱ ⊆ 𝒢 := by
  refine ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · obtain ⟨B, hB, rfl⟩ := mem_symmDiffFamily.mp hA
    obtain ⟨C, hC, hSC⟩ := mem_symmDiffFamily.mp (h hB)
    rwa [← hSC, symmDiff_symmDiff_cancel_left]
  · rw [← symmDiffFamily_symmDiffFamily S ℱ] at hA
    obtain ⟨B, hB, rfl⟩ := mem_symmDiffFamily.mp hA
    exact symmDiff_mem_symmDiffFamily (h hB)

/-- Pairwise symmetric-difference diameter bounds are invariant under `symmDiffFamily`. -/
theorem forall_card_symmDiff_le_symmDiffFamily_iff {S : Finset α} {ℱ : Finset (Finset α)} {d : ℕ} :
    (∀ A ∈ symmDiffFamily S ℱ, ∀ B ∈ symmDiffFamily S ℱ, #(A ∆ B) ≤ d) ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ d := by
  have imp : ∀ {𝒢 : Finset (Finset α)},
      (∀ A ∈ 𝒢, ∀ B ∈ 𝒢, #(A ∆ B) ≤ d) →
        ∀ A ∈ symmDiffFamily S 𝒢, ∀ B ∈ symmDiffFamily S 𝒢, #(A ∆ B) ≤ d := by
    intro 𝒢 h𝒢 A hA B hB
    obtain ⟨A₀, hA₀, rfl⟩ := mem_symmDiffFamily.mp hA
    obtain ⟨B₀, hB₀, rfl⟩ := mem_symmDiffFamily.mp hB
    have hcancel : (S ∆ A₀) ∆ (S ∆ B₀) = A₀ ∆ B₀ := by
      ext x
      simp only [mem_symmDiff]
      tauto
    rw [hcancel]
    exact h𝒢 A₀ hA₀ B₀ hB₀
  exact ⟨fun h ↦ symmDiffFamily_symmDiffFamily S ℱ ▸ imp h, imp⟩

/-- If `U ∈ ℱ` and every pair `A, B ∈ ℱ` satisfies `#(A ∆ B) ≤ d`, then every member of the
self-translate `symmDiffFamily U ℱ` has cardinality at most `d`. -/
theorem card_le_of_mem_symmDiffFamily_self {U F : Finset α} {ℱ : Finset (Finset α)} {d : ℕ}
    (hU : U ∈ ℱ) (hd : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≤ d) (hF : F ∈ symmDiffFamily U ℱ) :
    #F ≤ d := by
  obtain ⟨A, hA, rfl⟩ := mem_symmDiffFamily.mp hF
  exact hd U hU A hA

/-- Symmetric-difference translation bridge between `Finset.kleitmanOddBall` and
`Finset.kleitmanOddBallFamily`:
`(fun i ↦ decide (i ∈ F)) ∈ kleitmanOddBall (fun i ↦ decide (i ∈ S)) y k` if and only if
`F ∈ symmDiffFamily S (kleitmanOddBallFamily y k)`. -/
theorem boolIndicator_mem_kleitmanOddBall_iff {α : Type*} [Fintype α] [DecidableEq α]
    {S F : Finset α} {y : α} {k : ℕ} :
    (fun i ↦ decide (i ∈ F)) ∈ kleitmanOddBall (fun i ↦ decide (i ∈ S)) y k ↔
      F ∈ symmDiffFamily S (kleitmanOddBallFamily y k) := by
  rw [mem_kleitmanOddBall, mem_symmDiffFamily_iff_symmDiff_mem, mem_kleitmanOddBallFamily]
  have hfil : ((univ : Finset α).erase y).filter
        (fun i ↦ decide (i ∈ S) ≠ decide (i ∈ F)) = (F ∆ S).erase y := by
    ext i
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_symmDiff, ne_eq, decide_eq_decide]
    tauto
  rw [hfil]

/-- General support-image bridge from `Finset.kleitmanOddBall c i₀ r` to a symmetric-difference
translate of `Finset.kleitmanOddBallFamily i₀ r`. -/
theorem image_kleitmanOddBall_eq_symmDiffFamily {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → Bool) (i₀ : α) (r : ℕ) :
    (kleitmanOddBall c i₀ r).image (fun v ↦ univ.filter fun i ↦ v i = true) =
      symmDiffFamily (univ.filter fun i ↦ c i = true) (kleitmanOddBallFamily i₀ r) := by
  ext F
  simp only [mem_image, mem_kleitmanOddBall, mem_symmDiffFamily, mem_kleitmanOddBallFamily]
  constructor
  · rintro ⟨v, hv, rfl⟩
    let S := univ.filter fun i : α ↦ c i = true
    let A := univ.filter fun i : α ↦ v i = true
    refine ⟨S ∆ A, ?_, symmDiff_symmDiff_cancel_left S A⟩
    have hfil : (S ∆ A).erase i₀ = (univ.erase i₀).filter (fun i ↦ c i ≠ v i) := by
      ext i
      simp only [S, A, mem_erase, mem_symmDiff, mem_filter, mem_univ, true_and, ne_eq]
      cases c i <;> cases v i <;> simp
    rwa [hfil]
  · rintro ⟨B, hB, rfl⟩
    let S := univ.filter fun i : α ↦ c i = true
    refine ⟨fun i ↦ decide (i ∈ S ∆ B), ?_, ?_⟩
    · have hfil : (univ.erase i₀).filter (fun i ↦ c i ≠ decide (i ∈ S ∆ B)) = B.erase i₀ := by
        ext i
        simp only [S, mem_filter, mem_erase, mem_univ, and_true, mem_symmDiff, ne_eq]
        cases c i <;> simp
      rwa [hfil]
    · ext i; simp [S]

end SymmDiffFamilyCalculus

/-! ### Snevily's conjecture and its Sperner `L`-intersecting strengthening -/

section SnevilyConjecture

/-- **Snevily's Conjecture** at parameters `(n, L, K)` (Snevily, 1995): if `K` consists of positive
integers, `∀ l ∈ L, ∀ k ∈ K, l < k`, and `ℱ` is an `L`-intersecting family of subsets of `Fin n`
whose member cardinalities all belong to `K`, then `#ℱ ≤ n.choose #L`. -/
def SnevilyConjectureAt (n : ℕ) (L K : Finset ℕ) : Prop :=
  (∀ k ∈ K, 0 < k) → (∀ l ∈ L, ∀ k ∈ K, l < k) →
    ∀ ℱ : Finset (Finset (Fin n)),
      (∀ F ∈ ℱ, #F ∈ K) →
      Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset (Fin n))) →
      #ℱ ≤ n.choose #L

/-- Definitional unfolding of `Finset.SnevilyConjectureAt`. -/
theorem snevilyConjectureAt_def (n : ℕ) (L K : Finset ℕ) :
    SnevilyConjectureAt n L K =
      ((∀ k ∈ K, 0 < k) → (∀ l ∈ L, ∀ k ∈ K, l < k) →
        ∀ ℱ : Finset (Finset (Fin n)),
          (∀ F ∈ ℱ, #F ∈ K) →
          Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset (Fin n))) →
          #ℱ ≤ n.choose #L) := by
  rfl

/-- Explicit quantifier characterization of `Finset.SnevilyConjectureAt`. -/
@[grind =]
theorem snevilyConjectureAt_iff {n : ℕ} {L K : Finset ℕ} :
    SnevilyConjectureAt n L K ↔
      (∀ k ∈ K, 0 < k) → (∀ l ∈ L, ∀ k ∈ K, l < k) →
        ∀ ℱ : Finset (Finset (Fin n)),
          (∀ F ∈ ℱ, #F ∈ K) →
          Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset (Fin n))) →
          #ℱ ≤ n.choose #L := by
  rfl

/-- Global **Snevily Conjecture**: `SnevilyConjectureAt n L K` holds for all `n : ℕ` and all finite
sets `L K : Finset ℕ`. -/
def SnevilyConjecture : Prop :=
  ∀ n : ℕ, ∀ L K : Finset ℕ, SnevilyConjectureAt n L K

/-- Definitional unfolding of `Finset.SnevilyConjecture`. -/
theorem snevilyConjecture_def :
    SnevilyConjecture = ∀ n : ℕ, ∀ L K : Finset ℕ, SnevilyConjectureAt n L K := by
  rfl

/-- Explicit quantifier characterization of `Finset.SnevilyConjecture`. -/
@[grind =]
theorem snevilyConjecture_iff :
    SnevilyConjecture ↔ ∀ n : ℕ, ∀ L K : Finset ℕ, SnevilyConjectureAt n L K := by
  rfl

/-- **Sperner `L`-Intersecting Conjecture** at parameters `(n, L)`: whenever `2 * #L ≤ n + 1`,
every `L`-intersecting antichain `ℱ` of subsets of `Fin n` satisfies `#ℱ ≤ n.choose #L`. -/
def SpernerLIntersectingConjectureAt (n : ℕ) (L : Finset ℕ) : Prop :=
  2 * #L ≤ n + 1 →
    ∀ ℱ : Finset (Finset (Fin n)),
      IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n))) →
      Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset (Fin n))) →
      #ℱ ≤ n.choose #L

/-- Definitional unfolding of `Finset.SpernerLIntersectingConjectureAt`. -/
theorem spernerLIntersectingConjectureAt_def (n : ℕ) (L : Finset ℕ) :
    SpernerLIntersectingConjectureAt n L =
      (2 * #L ≤ n + 1 →
        ∀ ℱ : Finset (Finset (Fin n)),
          IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n))) →
          Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset (Fin n))) →
          #ℱ ≤ n.choose #L) := by
  rfl

/-- Explicit quantifier characterization of `Finset.SpernerLIntersectingConjectureAt`. -/
@[grind =]
theorem spernerLIntersectingConjectureAt_iff {n : ℕ} {L : Finset ℕ} :
    SpernerLIntersectingConjectureAt n L ↔
      2 * #L ≤ n + 1 →
        ∀ ℱ : Finset (Finset (Fin n)),
          IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n))) →
          Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset (Fin n))) →
          #ℱ ≤ n.choose #L := by
  rfl

/-- Global **Sperner `L`-Intersecting Conjecture**: `SpernerLIntersectingConjectureAt n L` holds
for all `n : ℕ` and `L : Finset ℕ`. -/
def SpernerLIntersectingConjecture : Prop :=
  ∀ n : ℕ, ∀ L : Finset ℕ, SpernerLIntersectingConjectureAt n L

/-- Definitional unfolding of `Finset.SpernerLIntersectingConjecture`. -/
theorem spernerLIntersectingConjecture_def :
    SpernerLIntersectingConjecture =
      ∀ n : ℕ, ∀ L : Finset ℕ, SpernerLIntersectingConjectureAt n L := by
  rfl

/-- Explicit quantifier characterization of `Finset.SpernerLIntersectingConjecture`. -/
@[grind =]
theorem spernerLIntersectingConjecture_iff :
    SpernerLIntersectingConjecture ↔
      ∀ n : ℕ, ∀ L : Finset ℕ, SpernerLIntersectingConjectureAt n L := by
  rfl

private lemma isIntersectingOf_map_finsetCongr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {L : Finset ℕ} {ℱ : Finset (Finset α)}
    (hL : Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α))) :
    Set.IsIntersectingOf (L : Set ℕ)
      ((ℱ.map e.finsetCongr.toEmbedding : Finset (Finset β)) : Set (Finset β)) := by
  intro A hA B hB hAB
  rw [mem_coe, mem_map] at hA hB
  obtain ⟨A₀, hA₀, rfl⟩ := hA
  obtain ⟨B₀, hB₀, rfl⟩ := hB
  have hne : A₀ ≠ B₀ := fun hEq ↦ hAB (congrArg e.finsetCongr.toEmbedding hEq)
  have hinter :
      #(e.finsetCongr.toEmbedding A₀ ∩ e.finsetCongr.toEmbedding B₀) = #(A₀ ∩ B₀) := by
    change #(A₀.map e.toEmbedding ∩ B₀.map e.toEmbedding) = #(A₀ ∩ B₀)
    rw [← map_inter, card_map]
  rw [hinter]
  exact hL hA₀ hB₀ hne

private lemma isAntichain_map_finsetCongr {α β : Type*} (e : α ≃ β) {ℱ : Finset (Finset α)}
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α))) :
    IsAntichain (· ⊆ ·)
      ((ℱ.map e.finsetCongr.toEmbedding : Finset (Finset β)) : Set (Finset β)) := by
  intro A hA B hB hAB hsub
  rw [mem_coe, mem_map] at hA hB
  obtain ⟨A₀, hA₀, rfl⟩ := hA
  obtain ⟨B₀, hB₀, rfl⟩ := hB
  have hne : A₀ ≠ B₀ := fun hEq ↦ hAB (congrArg e.finsetCongr.toEmbedding hEq)
  have hsub₀ : A₀ ⊆ B₀ := fun x hx ↦
    (mem_map' e.toEmbedding).mp (hsub (mem_map_of_mem e.toEmbedding hx))
  exact hanti hA₀ hB₀ hne hsub₀

/-- Universe-polymorphic transfer of `SnevilyConjectureAt n L K` to any finite ground type `α` of
cardinality `n`. -/
theorem SnevilyConjectureAt.card_le {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    {L K : Finset ℕ} (hconj : SnevilyConjectureAt n L K) (hn : Fintype.card α = n)
    (hKpos : ∀ k ∈ K, 0 < k) (hLK : ∀ l ∈ L, ∀ k ∈ K, l < k)
    {ℱ : Finset (Finset α)} (hK : ∀ F ∈ ℱ, #F ∈ K)
    (hL : Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α))) :
    #ℱ ≤ n.choose #L := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  let ℱ' : Finset (Finset (Fin n)) := ℱ.map e.finsetCongr.toEmbedding
  have hK' : ∀ G ∈ ℱ', #G ∈ K := by
    intro G hG
    obtain ⟨F, hF, rfl⟩ := mem_map.mp hG
    simpa [Equiv.finsetCongr_apply] using hK F hF
  simpa [ℱ'] using hconj hKpos hLK ℱ' hK' (isIntersectingOf_map_finsetCongr e hL)

/-- Equivalence under standard Lean axioms between `SnevilyConjectureAt n L K` on `Fin n` and on
arbitrary finite types of cardinality `n` in any universe `u`. -/
theorem snevilyConjectureAt_iff_fintype.{u} {n : ℕ} {L K : Finset ℕ} :
    SnevilyConjectureAt n L K ↔
      ∀ (α : Type u) [Fintype α] [DecidableEq α],
        Fintype.card α = n →
        (∀ k ∈ K, 0 < k) → (∀ l ∈ L, ∀ k ∈ K, l < k) →
        ∀ ℱ : Finset (Finset α),
          (∀ F ∈ ℱ, #F ∈ K) →
          Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α)) →
          #ℱ ≤ n.choose #L := by
  refine ⟨fun h _ _ _ hn hKpos hLK _ hK hL ↦ h.card_le hn hKpos hLK hK hL,
    fun h hKpos hLK ℱ hK hL ↦ ?_⟩
  let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
  let ℱ' : Finset (Finset (ULift.{u} (Fin n))) := ℱ.map e.finsetCongr.toEmbedding
  have hK' : ∀ G ∈ ℱ', #G ∈ K := by
    intro G hG
    obtain ⟨F, hF, rfl⟩ := mem_map.mp hG
    simpa [Equiv.finsetCongr_apply] using hK F hF
  simpa [ℱ'] using h (ULift.{u} (Fin n)) (by simp) hKpos hLK ℱ' hK'
    (isIntersectingOf_map_finsetCongr e hL)

/-- Universe-polymorphic transfer of `SpernerLIntersectingConjectureAt n L` to any finite ground
type `α` of cardinality `n`. -/
theorem SpernerLIntersectingConjectureAt.card_le {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    {L : Finset ℕ} (hconj : SpernerLIntersectingConjectureAt n L) (hn : Fintype.card α = n)
    (h2s : 2 * #L ≤ n + 1) {ℱ : Finset (Finset α)}
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)))
    (hL : Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α))) :
    #ℱ ≤ n.choose #L := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  let ℱ' : Finset (Finset (Fin n)) := ℱ.map e.finsetCongr.toEmbedding
  simpa [ℱ'] using hconj h2s ℱ' (isAntichain_map_finsetCongr e hanti)
    (isIntersectingOf_map_finsetCongr e hL)

/-- Equivalence under standard Lean axioms between `SpernerLIntersectingConjectureAt n L` on
`Fin n` and on arbitrary finite types of cardinality `n` in any universe `u`. -/
theorem spernerLIntersectingConjectureAt_iff_fintype.{u} {n : ℕ} {L : Finset ℕ} :
    SpernerLIntersectingConjectureAt n L ↔
      ∀ (α : Type u) [Fintype α] [DecidableEq α],
        Fintype.card α = n → 2 * #L ≤ n + 1 →
        ∀ ℱ : Finset (Finset α),
          IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)) →
          Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α)) →
          #ℱ ≤ n.choose #L := by
  refine ⟨fun h _ _ _ hn h2s _ hanti hL ↦ h.card_le hn h2s hanti hL,
    fun h h2s ℱ hanti hL ↦ ?_⟩
  let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
  let ℱ' : Finset (Finset (ULift.{u} (Fin n))) := ℱ.map e.finsetCongr.toEmbedding
  simpa [ℱ'] using h (ULift.{u} (Fin n)) (by simp) h2s ℱ'
    (isAntichain_map_finsetCongr e hanti) (isIntersectingOf_map_finsetCongr e hL)

/-- **Automatic Sperner Property**: over any ground type `α`, if `∀ l ∈ L, ∀ k ∈ K, l < k`, then
every `L`-intersecting family `ℱ` whose members satisfy `#F ∈ K` is an antichain under set
inclusion. -/
theorem isAntichain_of_forall_card_mem_isIntersectingOf {α : Type*} [DecidableEq α]
    {L K : Finset ℕ} {ℱ : Finset (Finset α)} (hLK : ∀ l ∈ L, ∀ k ∈ K, l < k)
    (hK : ∀ F ∈ ℱ, #F ∈ K) (hL : Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α))) :
    IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)) := by
  intro A hA B hB hAB hsub
  have hinter : #(A ∩ B) = #A := congrArg card (inter_eq_left.mpr hsub)
  have hmemL : #A ∈ L := mem_coe.mp (hinter ▸ hL hA hB hAB)
  exact lt_irrefl #A (hLK #A hmemL #A (hK A hA))

private lemma choose_lt_choose_of_lt_half {n a b : ℕ} (hab : a < b) (hb : b ≤ n / 2) :
    n.choose a < n.choose b := by
  induction hab with
  | refl =>
    have hlt_mul : n.choose a * (a + 1) < n.choose (a + 1) * (a + 1) := by
      rw [Nat.choose_succ_right_eq n a]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  | @step m _ ih =>
    have hlt_mul : n.choose m * (m + 1) < n.choose (m + 1) * (m + 1) := by
      rw [Nat.choose_succ_right_eq n m]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
    exact (ih (le_trans (Nat.le_succ m) hb)).trans (Nat.lt_of_mul_lt_mul_right hlt_mul)

private lemma choose_le_choose_of_le_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (choose_lt_choose_of_lt_half hlt hb).le

private lemma choose_le_choose_of_ge_of_le_two_mul_add_one {n s m : ℕ} (hsm : s ≤ m)
    (hmn : m ≤ n) (hn : n ≤ 2 * s + 1) :
    n.choose m ≤ n.choose s := by
  rcases eq_or_lt_of_le hsm with rfl | hlt
  · exact le_rfl
  · rcases le_or_gt n (2 * s) with hn2s | hn_odd
    · have h1 : n - m ≤ n - s := by omega
      have h2 : n - s ≤ n / 2 := by omega
      rw [← Nat.choose_symm hmn, ← Nat.choose_symm (hsm.trans hmn)]
      exact choose_le_choose_of_le_half h1 h2
    · have hn_eq : n = 2 * s + 1 := by omega
      subst hn_eq
      have h1 : 2 * s + 1 - m ≤ s := by omega
      have h2 : s ≤ (2 * s + 1) / 2 := by omega
      rw [← Nat.choose_symm hmn]
      exact choose_le_choose_of_le_half h1 h2

private lemma choose_le_choose_of_le_of_two_mul_le_add_one {n s m : ℕ} (hms : m ≤ s)
    (h2s : 2 * s ≤ n + 1) :
    n.choose m ≤ n.choose s := by
  rcases eq_or_lt_of_le hms with rfl | hlt
  · exact le_rfl
  · rcases le_or_gt s (n / 2) with hs_half | hs_gt
    · exact choose_le_choose_of_le_half hms hs_half
    · have hn_eq : n = 2 * s - 1 := by omega
      have hs_pos : 1 ≤ s := by omega
      have hm_le : m ≤ s - 1 := by omega
      have hs_half' : s - 1 ≤ n / 2 := by omega
      have hsymm : n.choose (s - 1) = n.choose s := by
        have hsub : n - s = s - 1 := by omega
        rw [← hsub, Nat.choose_symm (by omega)]
      exact (choose_le_choose_of_le_half hm_le hs_half').trans_eq hsymm

/-- **LYM Uniform Layer-Bound for Antichains**: on any finite ground type `α`, if an antichain
`ℱ : Finset (Finset α)` satisfies `(Fintype.card α).choose #F ≤ B` for every `F ∈ ℱ`, then
`#ℱ ≤ B`. -/
theorem card_le_of_isAntichain_forall_choose_le {α : Type*} [Fintype α]
    {ℱ : Finset (Finset α)} {B : ℕ}
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)))
    (hle : ∀ F ∈ ℱ, (Fintype.card α).choose #F ≤ B) :
    #ℱ ≤ B := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨F₀, hF₀⟩
  · simp
  have hB : 0 < B := (Nat.choose_pos (card_le_univ F₀)).trans_le (hle F₀ hF₀)
  have hB_pos : (0 : ℚ) < B := Nat.cast_pos.mpr hB
  have hlym : ∑ F ∈ ℱ, (((Fintype.card α).choose #F : ℚ))⁻¹ ≤ 1 :=
    lubell_yamamoto_meshalkin_inequality_sum_inv_choose hanti
  have hinv_le : (#ℱ : ℚ) * (B : ℚ)⁻¹ ≤ ∑ F ∈ ℱ, (((Fintype.card α).choose #F : ℚ))⁻¹ := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun F hF ↦ ?_
    exact inv_anti₀ (Nat.cast_pos.mpr (Nat.choose_pos (card_le_univ F)))
      (Nat.cast_le.mpr (hle F hF))
  have hmul : (#ℱ : ℚ) ≤ B :=
    calc
      (#ℱ : ℚ) = (#ℱ : ℚ) * (B : ℚ)⁻¹ * B := by rw [inv_mul_cancel_right₀ hB_pos.ne']
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right (hinv_le.trans hlym) hB_pos.le
      _ = B := one_mul _
  exact_mod_cast hmul

/-- **Bounded-Rank Antichain Upper Bound**: on any finite ground type `α`, if
`s ≤ Fintype.card α / 2` and `ℱ : Finset (Finset α)` is an antichain with `#F ≤ s` for all `F ∈ ℱ`,
then `#ℱ ≤ (Fintype.card α).choose s`. -/
theorem card_le_choose_of_isAntichain_forall_card_le {α : Type*} [Fintype α]
    {s : ℕ} {ℱ : Finset (Finset α)} (hs : s ≤ Fintype.card α / 2)
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)))
    (hcard : ∀ F ∈ ℱ, #F ≤ s) :
    #ℱ ≤ (Fintype.card α).choose s :=
  card_le_of_isAntichain_forall_choose_le hanti fun F hF ↦
    choose_le_choose_of_le_half (hcard F hF) hs

/-- **Bounded-Rank Antichain Slice Rigidity**: on any finite ground type `α`, if
`s ≤ Fintype.card α / 2` and `ℱ : Finset (Finset α)` is an antichain with `#F ≤ s` for all `F ∈ ℱ`,
then `#ℱ = (Fintype.card α).choose s` if and only if `ℱ = powersetCard s univ`. -/
theorem card_eq_choose_iff_of_isAntichain_forall_card_le {α : Type*} [Fintype α]
    {s : ℕ} {ℱ : Finset (Finset α)} (hs : s ≤ Fintype.card α / 2)
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)))
    (hcard : ∀ F ∈ ℱ, #F ≤ s) :
    #ℱ = (Fintype.card α).choose s ↔ ℱ = powersetCard s univ := by
  classical
  let n := Fintype.card α
  have hs_le_n : s ≤ n := by omega
  refine ⟨fun heq ↦ ?_, fun hEq ↦ by rw [hEq, card_powersetCard, card_univ]⟩
  have hchoose_pos : (0 : ℚ) < n.choose s := Nat.cast_pos.mpr (Nat.choose_pos hs_le_n)
  have hle₁ : (1 : ℚ) ≤ ∑ F ∈ ℱ, (n.choose #F : ℚ)⁻¹ := by
    calc
      (1 : ℚ) = (#ℱ : ℚ) * (n.choose s : ℚ)⁻¹ := by
        rw [heq, mul_inv_cancel₀ hchoose_pos.ne']
      _ = ∑ _F ∈ ℱ, (n.choose s : ℚ)⁻¹ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ F ∈ ℱ, (n.choose #F : ℚ)⁻¹ := sum_le_sum fun F hF ↦
        inv_anti₀ (Nat.cast_pos.mpr (Nat.choose_pos (card_le_univ F)))
          (Nat.cast_le.mpr (choose_le_choose_of_le_half (hcard F hF) hs))
  have hlym_eq : (∑ F ∈ ℱ, (n.choose #F : ℚ)⁻¹) = 1 :=
    le_antisymm (lubell_yamamoto_meshalkin_inequality_sum_inv_choose hanti) hle₁
  obtain ⟨r, _, hℱ_eq⟩ := (sum_inv_choose_eq_one_iff hanti).mp hlym_eq
  obtain ⟨F₀, hF₀⟩ := card_pos.mp (heq ▸ Nat.choose_pos hs_le_n)
  have hr_le_s : r ≤ s := (mem_powersetCard_univ.mp (hℱ_eq ▸ hF₀)) ▸ hcard F₀ hF₀
  have hch_eq : n.choose r = n.choose s := by
    simpa [hℱ_eq, card_powersetCard, card_univ, n] using heq
  rcases eq_or_lt_of_le hr_le_s with rfl | hlt
  · exact hℱ_eq
  · exact absurd hch_eq (choose_lt_choose_of_lt_half hlt hs).ne

/-- **Unconditional Small-`n` Bound for Separated-Layer `L`-Intersecting Families**: on any finite
ground type `α` with `Fintype.card α ≤ 2 * #L + 1`, if `∀ l ∈ L, ∀ k ∈ K, l < k`, then every
`L`-intersecting family `ℱ` whose members satisfy `#F ∈ K` obeys
`#ℱ ≤ (Fintype.card α).choose #L`. -/
theorem card_le_choose_of_forall_card_mem_isIntersectingOf_of_le_two_mul_add_one {α : Type*}
    [Fintype α] [DecidableEq α] {L K : Finset ℕ} {ℱ : Finset (Finset α)}
    (hn : Fintype.card α ≤ 2 * #L + 1) (hLK : ∀ l ∈ L, ∀ k ∈ K, l < k)
    (hK : ∀ F ∈ ℱ, #F ∈ K) (hL : Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α))) :
    #ℱ ≤ (Fintype.card α).choose #L := by
  have hs_le_card : ∀ F ∈ ℱ, #L ≤ #F := fun F hF ↦ by
    have hsub : L ⊆ range #F := fun l hl ↦ mem_range.mpr (hLK l hl #F (hK F hF))
    exact (card_le_card hsub).trans_eq (card_range #F)
  exact card_le_of_isAntichain_forall_choose_le
    (isAntichain_of_forall_card_mem_isIntersectingOf hLK hK hL) fun F hF ↦
      choose_le_choose_of_ge_of_le_two_mul_add_one (hs_le_card F hF) (card_le_univ F) hn

/-- **Unconditional Small-`n` Case of Snevily's Conjecture**: whenever `n ≤ 2 * #L + 1`,
`SnevilyConjectureAt n L K` holds unconditionally under standard Lean axioms via the
Lubell–Yamamoto–Meshalkin inequality. -/
theorem snevilyConjectureAt_of_le_two_mul_add_one {n : ℕ} {L K : Finset ℕ}
    (hn : n ≤ 2 * #L + 1) :
    SnevilyConjectureAt n L K := by
  intro _ hLK ℱ hK hL
  simpa [Fintype.card_fin] using
    card_le_choose_of_forall_card_mem_isIntersectingOf_of_le_two_mul_add_one
      (by simpa [Fintype.card_fin] using hn) hLK hK hL

/-- Unconditional proof of `SnevilyConjectureAt n L K` whenever `n ≤ 2 * #L`. -/
theorem snevilyConjectureAt_of_le_two_mul {n : ℕ} {L K : Finset ℕ} (hn : n ≤ 2 * #L) :
    SnevilyConjectureAt n L K :=
  snevilyConjectureAt_of_le_two_mul_add_one (hn.trans (Nat.le_succ _))

/-- **Pointwise Conditional Reduction**: for every `(n, L)` and every `K`,
`SpernerLIntersectingConjectureAt n L` implies `SnevilyConjectureAt n L K`. -/
theorem snevilyConjectureAt_of_spernerLIntersectingConjectureAt {n : ℕ} {L K : Finset ℕ}
    (h : SpernerLIntersectingConjectureAt n L) :
    SnevilyConjectureAt n L K := by
  by_cases h2s : 2 * #L ≤ n + 1
  · intro _ hLK ℱ hK hL
    exact h h2s ℱ (isAntichain_of_forall_card_mem_isIntersectingOf hLK hK hL) hL
  · exact snevilyConjectureAt_of_le_two_mul_add_one (by omega)

/-- **Global Conditional Reduction**: `SpernerLIntersectingConjecture` implies
`SnevilyConjecture`. -/
theorem snevilyConjecture_of_spernerLIntersectingConjecture
    (h : SpernerLIntersectingConjecture) :
    SnevilyConjecture :=
  fun n L _ ↦ snevilyConjectureAt_of_spernerLIntersectingConjectureAt (h n L)

/-- **Ray-Chaudhuri–Wilson Base Case**: whenever `#K ≤ 1` (single-layer uniform or empty layer set),
`SnevilyConjectureAt n L K` holds unconditionally for all `n` and `L`. -/
theorem snevilyConjectureAt_of_card_le_one {n : ℕ} {L K : Finset ℕ} (hKcard : #K ≤ 1) :
    SnevilyConjectureAt n L K := by
  intro _ hLK ℱ hK hL
  rcases card_le_one_iff_subset_singleton.mp hKcard with ⟨r, hrK⟩
  by_cases hℱ : ℱ = ∅
  · simp [hℱ]
  obtain ⟨F₀, hF₀⟩ := ne_empty_iff_nonempty.mp hℱ
  have hr_mem : r ∈ K := by
    have hF₀r : #F₀ = r := mem_singleton.mp (hrK (hK F₀ hF₀))
    exact hF₀r ▸ hK F₀ hF₀
  have hsized : (ℱ : Set (Finset (Fin n))).Sized r := fun F hF ↦
    mem_singleton.mp (hrK (hK F hF))
  simpa [Fintype.card_fin] using
    card_le_choose_of_sized_isIntersectingOf (fun l hl ↦ hLK l hl r hr_mem) hsized hL

/-- Unconditional empty-layer base case `SnevilyConjectureAt n L ∅`. -/
theorem snevilyConjectureAt_empty_right (n : ℕ) (L : Finset ℕ) : SnevilyConjectureAt n L ∅ :=
  snevilyConjectureAt_of_card_le_one (by simp)

/-- Unconditional empty-intersection-set base case `SnevilyConjectureAt n ∅ K`. -/
theorem snevilyConjectureAt_empty_left (n : ℕ) (K : Finset ℕ) : SnevilyConjectureAt n ∅ K := by
  intro _ _ ℱ _ hL
  rw [card_empty, Nat.choose_zero_right, card_le_one]
  intro A hA B hB
  by_contra hAB
  exact notMem_empty _ (hL hA hB hAB)

/-- Unconditional empty-intersection-set base case `SpernerLIntersectingConjectureAt n ∅`. -/
theorem spernerLIntersectingConjectureAt_empty (n : ℕ) : SpernerLIntersectingConjectureAt n ∅ := by
  intro _ ℱ _ hL
  rw [card_empty, Nat.choose_zero_right, card_le_one]
  intro A hA B hB
  by_contra hAB
  exact notMem_empty _ (hL hA hB hAB)

/-- Unconditional boundary case of `SpernerLIntersectingConjectureAt n L` when `n ≤ 2 * #L` (i.e.,
`n = 2 * #L - 1` or `n = 2 * #L` under `2 * #L ≤ n + 1`), proved via Sperner's theorem. -/
theorem spernerLIntersectingConjectureAt_of_le_two_mul {n : ℕ} {L : Finset ℕ}
    (hn : n ≤ 2 * #L) :
    SpernerLIntersectingConjectureAt n L := by
  intro h2s ℱ hanti _
  have hsperner : #ℱ ≤ n.choose (n / 2) := by
    simpa [Fintype.card_fin] using hanti.sperner
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simpa using hsperner
  · have hn_eq : n = 2 * #L - 1 := by omega
    have hdiv : n / 2 = #L - 1 := by omega
    have hsymm : n.choose (#L - 1) = n.choose #L := by
      have hsub : n - #L = #L - 1 := by omega
      rw [← hsub, Nat.choose_symm (by omega)]
    exact hsperner.trans_eq (by rw [hdiv, hsymm])

private lemma exists_truncation_of_isAntichain_isIntersectingOf_range {α : Type*} [DecidableEq α]
    {s : ℕ} {ℱ : Finset (Finset α)} (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)))
    (hL : Set.IsIntersectingOf (range s : Set ℕ) (ℱ : Set (Finset α))) :
    ∃ φ : ↥ℱ → Finset α,
      (∀ F : ↥ℱ, φ F ⊆ F.val) ∧
      (∀ F : ↥ℱ, #(φ F) = min #F.val s) ∧
      Function.Injective φ ∧
      IsAntichain (· ⊆ ·) ((univ.image φ) : Set (Finset α)) := by
  have hex : ∀ F : ↥ℱ, ∃ G : Finset α, G ⊆ F.val ∧ #G = min #F.val s := fun F ↦ by
    by_cases hFs : #F.val ≤ s
    · exact ⟨F.val, Subset.rfl, by omega⟩
    · obtain ⟨G, hGF, hGcard⟩ := exists_subset_card_eq (show s ≤ #F.val by omega)
      exact ⟨G, hGF, by omega⟩
  let φ : ↥ℱ → Finset α := fun F ↦ (hex F).choose
  have hφ_sub : ∀ F : ↥ℱ, φ F ⊆ F.val := fun F ↦ (hex F).choose_spec.1
  have hφ_card : ∀ F : ↥ℱ, #(φ F) = min #F.val s := fun F ↦ (hex F).choose_spec.2
  have hφ_notsub : ∀ A B : ↥ℱ, A ≠ B → ¬ (φ A ⊆ φ B) := by
    intro A B hAB hsub
    have hAB_val : A.val ≠ B.val := fun hEq ↦ hAB (Subtype.ext hEq)
    by_cases hAs : #A.val ≤ s
    · have hφA_eq : φ A = A.val :=
        eq_of_subset_of_card_le (hφ_sub A) (by rw [hφ_card A, Nat.min_eq_left hAs])
      exact hanti A.property B.property hAB_val ((hφA_eq ▸ hsub).trans (hφ_sub B))
    · have hφA_card : #(φ A) = s := by rw [hφ_card A, Nat.min_eq_right (by omega)]
      have hinter_ge : s ≤ #(A.val ∩ B.val) :=
        hφA_card ▸ card_le_card (subset_inter (hφ_sub A) (hsub.trans (hφ_sub B)))
      have hinter_lt : #(A.val ∩ B.val) < s :=
        mem_range.mp (mem_coe.mp (hL A.property B.property hAB_val))
      omega
  refine ⟨φ, hφ_sub, hφ_card, fun A B hEq ↦ ?_, fun G₁ hG₁ G₂ hG₂ hne hsub ↦ ?_⟩
  · by_contra hAB
    exact hφ_notsub A B hAB hEq.subset
  · rw [mem_coe, mem_image] at hG₁ hG₂
    obtain ⟨A, _, rfl⟩ := hG₁
    obtain ⟨B, _, rfl⟩ := hG₂
    exact hφ_notsub A B (fun h ↦ hne (congrArg φ h)) hsub

/-- **Snevily's Consecutive-Interval Theorem (Sperner Form)**: on any finite ground type `α` with
`2 * s ≤ Fintype.card α + 1`, every `(range s)`-intersecting antichain `ℱ` of subsets of `α`
satisfies `#ℱ ≤ (Fintype.card α).choose s`. -/
theorem card_le_choose_of_isAntichain_isIntersectingOf_range {α : Type*} [Fintype α]
    [DecidableEq α] {s : ℕ} {ℱ : Finset (Finset α)} (h2s : 2 * s ≤ Fintype.card α + 1)
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)))
    (hL : Set.IsIntersectingOf (range s : Set ℕ) (ℱ : Set (Finset α))) :
    #ℱ ≤ (Fintype.card α).choose s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · rw [Nat.choose_zero_right, card_le_one]
    intro A hA B hB
    by_contra hAB
    simpa using hL hA hB hAB
  obtain ⟨φ, _, hφ_card, hφ_inj, hanti'⟩ :=
    exists_truncation_of_isAntichain_isIntersectingOf_range hanti hL
  have hcard_eq : #(univ.image φ) = #ℱ := by
    rw [card_image_of_injective _ hφ_inj, card_univ, Fintype.card_coe]
  rw [← hcard_eq]
  refine card_le_of_isAntichain_forall_choose_le hanti' fun G hG ↦ ?_
  obtain ⟨A, _, rfl⟩ := mem_image.mp hG
  exact choose_le_choose_of_le_of_two_mul_le_add_one (by rw [hφ_card A]; exact min_le_right _ _) h2s

/-- **Equality Rigidity for `(range s)`-Intersecting Antichains**: when `1 ≤ s` and
`2 * s ≤ Fintype.card α`, a `(range s)`-intersecting antichain `ℱ` on `α` attains
`#ℱ = (Fintype.card α).choose s` if and only if `ℱ = powersetCard s univ`. -/
theorem card_eq_choose_iff_of_isAntichain_isIntersectingOf_range {α : Type*} [Fintype α]
    [DecidableEq α] {s : ℕ} {ℱ : Finset (Finset α)} (hs : 1 ≤ s)
    (h2s : 2 * s ≤ Fintype.card α)
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)))
    (hL : Set.IsIntersectingOf (range s : Set ℕ) (ℱ : Set (Finset α))) :
    #ℱ = (Fintype.card α).choose s ↔ ℱ = powersetCard s univ := by
  let n := Fintype.card α
  refine ⟨fun hcard_ℱ ↦ ?_, ?_⟩
  · have hs_half : s ≤ n / 2 := by omega
    obtain ⟨φ, hφ_sub, hφ_card, hφ_inj, hanti'⟩ :=
      exists_truncation_of_isAntichain_isIntersectingOf_range hanti hL
    let ℱ' : Finset (Finset α) := univ.image φ
    change IsAntichain (· ⊆ ·) (ℱ' : Set (Finset α)) at hanti'
    have hcard_ℱ' : #ℱ' = n.choose s := by
      rw [card_image_of_injective _ hφ_inj, card_univ, Fintype.card_coe, hcard_ℱ]
    have hG_le_s : ∀ G ∈ ℱ', #G ≤ s := by
      intro G hG
      obtain ⟨A, _, rfl⟩ := mem_image.mp hG
      rw [hφ_card A]
      exact min_le_right _ _
    have hℱ'_eq : ℱ' = powersetCard s univ :=
      (card_eq_choose_iff_of_isAntichain_forall_card_le hs_half hanti' hG_le_s).mp hcard_ℱ'
    have hφ_id : ∀ F : ↥ℱ, φ F = F.val := by
      intro F₀
      by_contra hne
      have hssub : φ F₀ ⊂ F₀.val := ssubset_iff_subset_ne.mpr ⟨hφ_sub F₀, hne⟩
      have hgt : s < #F₀.val := by
        by_contra hle
        push Not at hle
        have heq_card : #(φ F₀) = #F₀.val := by rw [hφ_card F₀, Nat.min_eq_left hle]
        exact hssub.ne (eq_of_subset_of_card_le (hφ_sub F₀) heq_card.ge)
      have hφ_s : #(φ F₀) = s := by rw [hφ_card F₀, Nat.min_eq_right hgt.le]
      obtain ⟨x, hx⟩ := sdiff_nonempty.mpr fun hF₀φ ↦ hne (Subset.antisymm (hφ_sub F₀) hF₀φ)
      obtain ⟨y, hy⟩ := card_pos.mp (hφ_s ▸ hs)
      let S₁ : Finset α := insert x ((φ F₀).erase y)
      have hx_not : x ∉ (φ F₀).erase y := fun hx' ↦ (mem_sdiff.mp hx).2 (mem_of_mem_erase hx')
      have hS₁_card : #S₁ = s := by
        rw [card_insert_of_notMem hx_not, card_erase_of_mem hy, hφ_s, Nat.sub_add_cancel hs]
      have hS₁_sub_F₀ : S₁ ⊆ F₀.val :=
        insert_subset (mem_sdiff.mp hx).1 ((erase_subset y (φ F₀)).trans (hφ_sub F₀))
      have hS₁_mem : S₁ ∈ ℱ' := by
        rw [hℱ'_eq, mem_powersetCard_univ]
        exact hS₁_card
      obtain ⟨F₁, _, hφF₁⟩ := mem_image.mp hS₁_mem
      have hF₁_ne : F₁ ≠ F₀ := fun hEq ↦ by
        subst hEq
        exact (mem_sdiff.mp hx).2 (hφF₁ ▸ mem_insert_self x _)
      have hinter_ge : s ≤ #(F₀.val ∩ F₁.val) :=
        hS₁_card ▸ card_le_card (subset_inter hS₁_sub_F₀ (hφF₁ ▸ hφ_sub F₁))
      have hinter_lt : #(F₀.val ∩ F₁.val) < s :=
        mem_range.mp (mem_coe.mp (hL F₀.property F₁.property fun h ↦ hF₁_ne.symm (Subtype.ext h)))
      omega
    have hℱ'_eq_ℱ : ℱ' = ℱ := by
      ext G
      simp only [ℱ', mem_image, mem_univ, true_and]
      exact ⟨fun ⟨F, hFG⟩ ↦ hFG ▸ hφ_id F ▸ F.property, fun hG ↦ ⟨⟨G, hG⟩, hφ_id ⟨G, hG⟩⟩⟩
    exact hℱ'_eq_ℱ ▸ hℱ'_eq
  · rintro rfl
    rw [card_powersetCard, card_univ]

/-- **Unconditional Consecutive-Interval Case of `SpernerLIntersectingConjectureAt`**: for all
`n s : ℕ`, `SpernerLIntersectingConjectureAt n (range s)` holds unconditionally under standard Lean
axioms. -/
theorem spernerLIntersectingConjectureAt_range (n s : ℕ) :
    SpernerLIntersectingConjectureAt n (range s) := by
  intro h2s ℱ hanti hL
  rw [card_range] at h2s ⊢
  simpa [Fintype.card_fin] using
    card_le_choose_of_isAntichain_isIntersectingOf_range
      (by simpa [Fintype.card_fin] using h2s) hanti hL

/-- **Snevily's Unconditional Consecutive-Interval Theorem (1995)**: for all `n s : ℕ` and every
`K : Finset ℕ`, `SnevilyConjectureAt n (range s) K` holds unconditionally under standard Lean
axioms. -/
theorem snevilyConjectureAt_range (n s : ℕ) (K : Finset ℕ) :
    SnevilyConjectureAt n (range s) K :=
  snevilyConjectureAt_of_spernerLIntersectingConjectureAt
    (spernerLIntersectingConjectureAt_range n s)

end SnevilyConjecture

/-! ### Concrete `[Nontrivial]` witnesses and sharpness separation -/

section Witnesses

/-- Concrete `[Nontrivial]` positive and attainment witnesses for Snevily's conjecture:
1. On `Fin 4`, `powersetCard 2 univ` with `L = {0, 1}` and `K = {2}` attains `#ℱ = 6 = 4.choose 2`.
2. On `Fin 5`, the genuinely non-uniform family `{{0, 1, 2, 3}, {0, 1, 4}, {0, 2, 4}, {1, 2, 4}}`
   inhabits both layers of `K = {3, 4}`, is `{1, 2}`-intersecting with `max L = 2 < 3 = min K`, is
   an antichain, and satisfies `#𝒢 = 4 ≤ 10 = 5.choose 2`. -/
private theorem exists_nontrivial_snevily_witnesses_fin_four_five :
    let ℱ : Finset (Finset (Fin 4)) := powersetCard 2 univ
    let 𝒢 : Finset (Finset (Fin 5)) := {{0, 1, 2, 3}, {0, 1, 4}, {0, 2, 4}, {1, 2, 4}}
    Nontrivial (Fin 4) ∧
      Nontrivial (Fin 5) ∧
      IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin 4))) ∧
      Set.IsIntersectingOf (({0, 1} : Finset ℕ) : Set ℕ) (ℱ : Set (Finset (Fin 4))) ∧
      #ℱ = (4 : ℕ).choose #({0, 1} : Finset ℕ) ∧
      (∀ G ∈ 𝒢, #G ∈ ({3, 4} : Finset ℕ)) ∧
      (∃ G ∈ 𝒢, #G = 3) ∧
      (∃ G ∈ 𝒢, #G = 4) ∧
      IsAntichain (· ⊆ ·) (𝒢 : Set (Finset (Fin 5))) ∧
      Set.IsIntersectingOf (({1, 2} : Finset ℕ) : Set ℕ) (𝒢 : Set (Finset (Fin 5))) ∧
      #𝒢 ≤ (5 : ℕ).choose #({1, 2} : Finset ℕ) := by
  dsimp only
  refine ⟨inferInstance, inferInstance, ?_, ?_, by decide, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro A hA B hB hAB hsub
    rw [mem_coe, mem_powersetCard_univ] at hA hB
    exact hAB (eq_of_subset_of_card_le hsub (hA.trans hB.symm).ge)
  · change ∀ A ∈ powersetCard 2 (univ : Finset (Fin 4)),
      ∀ B ∈ powersetCard 2 (univ : Finset (Fin 4)),
      A ≠ B → #(A ∩ B) ∈ ({0, 1} : Finset ℕ)
    decide
  · decide
  · exact ⟨{0, 1, 4}, by decide, by decide⟩
  · exact ⟨{0, 1, 2, 3}, by decide, by decide⟩
  · change ∀ A ∈ ({{0, 1, 2, 3}, {0, 1, 4}, {0, 2, 4}, {1, 2, 4}} : Finset (Finset (Fin 5))),
      ∀ B ∈ ({{0, 1, 2, 3}, {0, 1, 4}, {0, 2, 4}, {1, 2, 4}} : Finset (Finset (Fin 5))),
      A ≠ B → ¬ (A ⊆ B)
    decide
  · change ∀ A ∈ ({{0, 1, 2, 3}, {0, 1, 4}, {0, 2, 4}, {1, 2, 4}} : Finset (Finset (Fin 5))),
      ∀ B ∈ ({{0, 1, 2, 3}, {0, 1, 4}, {0, 2, 4}, {1, 2, 4}} : Finset (Finset (Fin 5))),
      A ≠ B → #(A ∩ B) ∈ ({1, 2} : Finset ℕ)
    decide

/-- Sharpness of the layer-separation hypothesis `∀ l ∈ L, ∀ k ∈ K, l < k` in
`SnevilyConjectureAt`: on the nontrivial ground type `Fin 4` with `L = {0, 1}` (`#L = 2`) and
positive layer set `K = {1, 2}`, the family `powersetCard 1 univ ∪ powersetCard 2 univ` has all
member sizes in `K` and is `L`-intersecting, yet has cardinality `10 > 6 = 4.choose #L`. -/
theorem exists_nontrivial_snevily_separation_counterexample_fin_four :
    let L : Finset ℕ := {0, 1}
    let K : Finset ℕ := {1, 2}
    let ℋ : Finset (Finset (Fin 4)) := powersetCard 1 univ ∪ powersetCard 2 univ
    Nontrivial (Fin 4) ∧
      (∀ k ∈ K, 0 < k) ∧
      (∀ F ∈ ℋ, #F ∈ K) ∧
      Set.IsIntersectingOf (L : Set ℕ) (ℋ : Set (Finset (Fin 4))) ∧
      (4 : ℕ).choose #L < #ℋ := by
  dsimp only
  refine ⟨inferInstance, by decide, by decide, ?_, by decide⟩
  change ∀ A ∈ powersetCard 1 (univ : Finset (Fin 4)) ∪ powersetCard 2 univ,
    ∀ B ∈ powersetCard 1 (univ : Finset (Fin 4)) ∪ powersetCard 2 univ,
    A ≠ B → #(A ∩ B) ∈ ({0, 1} : Finset ℕ)
  decide

/-- Sharpness of the `2 * #L ≤ n + 1` threshold in `SpernerLIntersectingConjectureAt`: on `Fin 4`
(`n = 4`) with `L = {0, 1, 2}` (`#L = 3`, so `2 * #L = 6 > 5 = n + 1`), the `2`-uniform slice
`powersetCard 2 univ` is an `L`-intersecting antichain of cardinality `6 > 4 = 4.choose #L`. -/
theorem exists_nontrivial_spernerLIntersecting_threshold_counterexample_fin_four :
    let L : Finset ℕ := {0, 1, 2}
    let ℱ : Finset (Finset (Fin 4)) := powersetCard 2 univ
    Nontrivial (Fin 4) ∧
      IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin 4))) ∧
      Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset (Fin 4))) ∧
      (4 : ℕ).choose #L < #ℱ := by
  dsimp only
  refine ⟨inferInstance, ?_, ?_, by decide⟩
  · intro A hA B hB hAB hsub
    rw [mem_coe, mem_powersetCard_univ] at hA hB
    exact hAB (eq_of_subset_of_card_le hsub (hA.trans hB.symm).ge)
  · change ∀ A ∈ powersetCard 2 (univ : Finset (Fin 4)),
      ∀ B ∈ powersetCard 2 (univ : Finset (Fin 4)),
      A ≠ B → #(A ∩ B) ∈ ({0, 1, 2} : Finset ℕ)
    decide

/-- Concrete `[Nontrivial]` positive, diameter-attainment, and negative membership witnesses for
`kleitmanOddBallFamily` on `Fin 4`: `kleitmanOddBallFamily 0 1` has cardinality `8`, achieves
symmetric difference `3 = 2 * 1 + 1` on `{1}, {0, 2} ∈ kleitmanOddBallFamily 0 1`, and excludes
`{1, 2, 3}`. -/
private theorem exists_nontrivial_kleitmanOddBallFamily_witness_fin_four :
    let 𝒦 : Finset (Finset (Fin 4)) := kleitmanOddBallFamily 0 1
    Nontrivial (Fin 4) ∧
      #𝒦 = 8 ∧
      ({1} : Finset (Fin 4)) ∈ 𝒦 ∧
      ({0, 2} : Finset (Fin 4)) ∈ 𝒦 ∧
      #(({1} : Finset (Fin 4)) ∆ {0, 2}) = 3 ∧
      ({1, 2, 3} : Finset (Fin 4)) ∉ 𝒦 := by
  dsimp only
  refine ⟨inferInstance, ?_, ?_, ?_, by decide, ?_⟩
  · rw [card_kleitmanOddBallFamily]
    decide
  · rw [mem_kleitmanOddBallFamily]
    decide
  · rw [mem_kleitmanOddBallFamily]
    decide
  · rw [mem_kleitmanOddBallFamily]
    decide

end Witnesses

end Finset
