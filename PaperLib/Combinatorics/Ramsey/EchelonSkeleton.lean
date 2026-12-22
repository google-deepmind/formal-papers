module

public import PaperLib.Combinatorics.Ramsey.PartitionRegular
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Ring

/-!
# Strong Columns Condition, Modular Lifts, and Echelon-Tuple Skeletons

This module extends Rado's columns condition (`Matrix.SatisfiesColumnsCondition`) with:
1. the strong columns condition (`Matrix.SatisfiesStrongColumnsCondition`), its invariance laws,
   and functoriality along ring morphisms and modular reductions `ZMod n → ZMod d` (`d ∣ n`);
2. lifting of the columns and strong columns conditions along surjective morphisms, in particular
   lifting a `ZMod n`-columns-condition matrix to a congruent integer matrix over `ℤ`;
3. block-count bounds on finite column index types
   (`Matrix.SatisfiesColumnsCondition.exists_card_blocks_le`);
4. echelon-tuple skeletons (`Combinatorics.echelonSkeleton`), additive-order preservation in
   `ZMod n`-modules, leading entries/coefficients (`Combinatorics.leadingEntry`,
   `Combinatorics.leadingCoeff`), and the exact characterization of Rado's columns condition over
   any commutative ring via echelon-skeleton and unit-leading-coefficient solutions.

## Main declarations

- `Matrix.SatisfiesStrongColumnsCondition`, `Matrix.satisfiesStrongColumnsCondition_iff_mulVec_one`,
  `Matrix.SatisfiesStrongColumnsCondition.satisfiesColumnsCondition`,
  `Matrix.SatisfiesStrongColumnsCondition.map`: strong columns condition and invariance laws.
- `Matrix.SatisfiesColumnsCondition.map`, `Matrix.SatisfiesColumnsCondition.zmod_of_dvd`,
  `Matrix.exists_lift_satisfiesColumnsCondition_of_surjective`,
  `Matrix.exists_int_lift_satisfiesColumnsCondition_of_zmod`,
  `Matrix.exists_int_lift_satisfiesStrongColumnsCondition_of_zmod`,
  `Matrix.SatisfiesColumnsCondition.exists_card_blocks_le`: functoriality, lifts, and block bound.
- `Combinatorics.echelonSkeleton`, `Combinatorics.echelonSkeleton_mono_castLE`,
  `Combinatorics.image_echelonSkeleton_linearMap`,
  `Combinatorics.echelonSkeleton_ne_zero_of_linearIndependent`,
  `Combinatorics.addOrderOf_eq_of_mem_echelonSkeleton_zmod`: echelon skeletons and `ZMod n` order.
- `Combinatorics.leadingEntry`, `Combinatorics.leadingCoeff`,
  `Combinatorics.leadingCoeff_of_mem_echelonSkeleton_stdBasis`: leading entries and coefficients.
- `Matrix.exists_sol_in_echelonSkeleton_of_partition`, `Matrix.exists_sol_in_echelonSkeleton`,
  `Matrix.satisfiesColumnsCondition_of_exists_unit_leadingCoeff_mono_sol`,
  `Matrix.satisfiesColumnsCondition_iff_exists_sol_in_echelonSkeleton_stdBasis`,
  `Matrix.satisfiesColumnsCondition_of_exists_leadingCoeff_mono_nonzero_sol`: sufficiency and
  necessity connecting Rado's columns condition with echelon skeletons and leading-entry colorings.
-/

public section

namespace Matrix

/-! ### 1. Strong Columns Condition and Functoriality -/

section StrongColumns

section AddCommMonoid
variable {k m R : Type*} [AddCommMonoid R] [Fintype m]

/-- A matrix `A : Matrix k m R` satisfies the strong columns condition if every row sums to `0`. -/
def SatisfiesStrongColumnsCondition (A : Matrix k m R) : Prop := ∀ i : k, ∑ j : m, A i j = 0

/-- Definitional equality for `Matrix.SatisfiesStrongColumnsCondition`. -/
lemma satisfiesStrongColumnsCondition_def (A : Matrix k m R) :
    A.SatisfiesStrongColumnsCondition = (∀ i : k, ∑ j : m, A i j = 0) := by rfl

/-- Unfolding equivalence for `Matrix.SatisfiesStrongColumnsCondition`. -/
@[simp, grind =]
lemma satisfiesStrongColumnsCondition_iff {A : Matrix k m R} :
    A.SatisfiesStrongColumnsCondition ↔ ∀ i : k, ∑ j : m, A i j = 0 := by rfl

/-- If `A` satisfies the strong columns condition, the sum of all columns of `A` is `0`. -/
theorem SatisfiesStrongColumnsCondition.sum_col {A : Matrix k m R}
    (hA : A.SatisfiesStrongColumnsCondition) : ∑ j : m, A.col j = 0 := by
  ext i; rw [Finset.sum_apply, Pi.zero_apply]; exact hA i

/-- The strong columns condition holds iff the sum of all columns of `A` vanishes. -/
theorem satisfiesStrongColumnsCondition_iff_sum_col_eq_zero {A : Matrix k m R} :
    A.SatisfiesStrongColumnsCondition ↔ ∑ j : m, A.col j = 0 :=
  ⟨SatisfiesStrongColumnsCondition.sum_col, fun h i ↦ by
    have hi := congrFun h i; rwa [Finset.sum_apply, Pi.zero_apply] at hi⟩

/-- An additive monoid homomorphism preserves `Matrix.SatisfiesStrongColumnsCondition`. -/
theorem SatisfiesStrongColumnsCondition.map {S : Type*} [AddCommMonoid S] (f : R →+ S)
    {A : Matrix k m R} (hA : A.SatisfiesStrongColumnsCondition) :
    (A.map f).SatisfiesStrongColumnsCondition := fun i ↦ by
  simp only [map_apply, ← map_sum, hA i, map_zero]

/-- Column-permutation invariance of `Matrix.SatisfiesStrongColumnsCondition` along `e : m' ≃ m`. -/
theorem satisfiesStrongColumnsCondition_submatrix_equiv_iff {m' : Type*} [Fintype m']
    (A : Matrix k m R) (e : m' ≃ m) :
    (A.submatrix id e).SatisfiesStrongColumnsCondition ↔ A.SatisfiesStrongColumnsCondition := by
  simp only [satisfiesStrongColumnsCondition_iff, submatrix_apply, id_eq]
  exact forall_congr' fun i ↦ by rw [Equiv.sum_comp e (fun j ↦ A i j)]

end AddCommMonoid

/-- The strong columns condition holds iff `A.mulVec (fun _ ↦ 1) = 0`. -/
theorem satisfiesStrongColumnsCondition_iff_mulVec_one {k m R : Type*} [NonAssocSemiring R]
    [Fintype m] {A : Matrix k m R} :
    A.SatisfiesStrongColumnsCondition ↔ A.mulVec (fun _ : m ↦ (1 : R)) = 0 := by
  simp [funext_iff, mulVec, dotProduct]

/-- Under the strong columns condition, every constant vector lies in the kernel of `A.mulVec`. -/
theorem SatisfiesStrongColumnsCondition.mulVec_const_eq_zero {k m R : Type*}
    [NonUnitalNonAssocSemiring R] [Fintype m] {A : Matrix k m R}
    (hA : A.SatisfiesStrongColumnsCondition) (c : R) : A.mulVec (fun _ : m ↦ c) = 0 := by
  ext i; simp [mulVec, dotProduct, ← Finset.sum_mul, hA i]

section Semiring
variable {k m R : Type*} [Semiring R] [Fintype m]

/-- The strong columns condition implies Rado's columns condition. -/
theorem SatisfiesStrongColumnsCondition.satisfiesColumnsCondition {A : Matrix k m R}
    (hA : A.SatisfiesStrongColumnsCondition) : A.SatisfiesColumnsCondition := by
  by_cases hm : Nonempty m
  · rw [satisfiesColumnsCondition_iff_head_zero_and_tail_span]
    exact ⟨0, fun _ ↦ Finset.univ, fun _ ↦ Finset.univ_nonempty,
      fun s₁ s₂ hs ↦ absurd (Fin.ext (by omega)) hs,
      fun j ↦ ⟨0, Finset.mem_univ j⟩, hA.sum_col, fun s ↦ Fin.elim0 s⟩
  · rw [satisfiesColumnsCondition_iff]
    exact ⟨0, Fin.elim0, fun s ↦ Fin.elim0 s, fun s₁ ↦ Fin.elim0 s₁,
      fun j ↦ False.elim (hm ⟨j⟩), fun s ↦ Fin.elim0 s⟩

/-- A ring homomorphism preserves `Matrix.SatisfiesStrongColumnsCondition`. -/
theorem SatisfiesStrongColumnsCondition.map_ringHom {S : Type*} [Semiring S] (f : R →+* S)
    {A : Matrix k m R} (hA : A.SatisfiesStrongColumnsCondition) :
    (A.map f).SatisfiesStrongColumnsCondition := hA.map f.toAddMonoidHom

/-- Row-operation invariance of `Matrix.SatisfiesStrongColumnsCondition` under invertible
left-multiplication by `P : (Matrix k k R)ˣ`. -/
theorem satisfiesStrongColumnsCondition_mul_unit_iff [Fintype k] [DecidableEq k]
    (P : (Matrix k k R)ˣ) (A : Matrix k m R) :
    ((P : Matrix k k R) * A).SatisfiesStrongColumnsCondition ↔
      A.SatisfiesStrongColumnsCondition := by
  simp only [satisfiesStrongColumnsCondition_iff_mulVec_one]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← mulVec_mulVec, h, mulVec_zero]⟩
  have h' := congrArg (mulVec (↑P⁻¹ : Matrix k k R)) h
  rwa [mulVec_mulVec, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, mulVec_zero] at h'

/-- Nonzero scalar-multiple invariance of `Matrix.SatisfiesStrongColumnsCondition` when
`[NoZeroDivisors R]`. -/
theorem satisfiesStrongColumnsCondition_smul_iff [NoZeroDivisors R] {a : R} (ha : a ≠ 0)
    (A : Matrix k m R) :
    (a • A).SatisfiesStrongColumnsCondition ↔ A.SatisfiesStrongColumnsCondition := by
  simp only [satisfiesStrongColumnsCondition_iff]
  refine forall_congr' fun i ↦ ?_
  rw [show (∑ j : m, (a • A) i j) = a * ∑ j : m, A i j by rw [Finset.mul_sum]; rfl,
    mul_eq_zero, or_iff_right ha]

end Semiring

end StrongColumns

section FunctorialityAndLifting

/-- Functoriality of Rado's columns condition along any ring homomorphism `f : R →+* S`. -/
theorem SatisfiesColumnsCondition.map {k m R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) {A : Matrix k m R} (hA : A.SatisfiesColumnsCondition) :
    (A.map f).SatisfiesColumnsCondition := by
  obtain ⟨t, B, hne, hdisj, hcov, hspan⟩ := satisfiesColumnsCondition_iff.mp hA
  rw [satisfiesColumnsCondition_iff]
  refine ⟨t, B, hne, hdisj, hcov, fun s ↦ ?_⟩
  rw [show ∑ j ∈ B s, (A.map f).col j = fun i ↦ f ((∑ j ∈ B s, A.col j) i) by
    ext i; rw [Finset.sum_apply, Finset.sum_apply, map_sum]; rfl]
  refine Submodule.span_induction (p := fun v _ ↦ (fun i ↦ f (v i)) ∈ Submodule.span S
      {w : k → S | ∃ u : Fin t, u < s ∧ ∃ j ∈ B u, (A.map f).col j = w}) ?_ ?_ ?_ ?_ (hspan s)
  · rintro v ⟨u, hu, j, hj, rfl⟩; exact Submodule.subset_span ⟨u, hu, j, hj, rfl⟩
  · simpa only [Pi.zero_apply, show (fun _ : k ↦ f (0 : R)) = (0 : k → S) by ext; simp] using
      Submodule.zero_mem _
  · intro v₁ v₂ _ _ hv₁ hv₂
    rw [show (fun i ↦ f ((v₁ + v₂) i)) = (fun i ↦ f (v₁ i)) + (fun i ↦ f (v₂ i)) by
      ext i; simp [map_add]]
    exact Submodule.add_mem _ hv₁ hv₂
  · intro r v _ hv
    rw [show (fun i ↦ f ((r • v) i)) = f r • (fun i ↦ f (v i)) by ext i; simp [map_mul]]
    exact Submodule.smul_mem _ (f r) hv

/-- Divisor transfer for Rado's columns condition modulo integers (`d ∣ n`). -/
theorem SatisfiesColumnsCondition.zmod_of_dvd {k m : Type*} {d n : ℕ} (hd : d ∣ n)
    {A : Matrix k m ℤ} (hA : (A.map (Int.castRingHom (ZMod n))).SatisfiesColumnsCondition) :
    (A.map (Int.castRingHom (ZMod d))).SatisfiesColumnsCondition := by
  have h := hA.map (ZMod.castHom hd (ZMod d))
  rwa [show (A.map (Int.castRingHom (ZMod n))).map (ZMod.castHom hd (ZMod d)) =
    A.map (Int.castRingHom (ZMod d)) by ext i j; simp] at h

private lemma exists_coeffs_of_mem_span_blocks {k m R : Type*} {t : ℕ} [Semiring R]
    (A : Matrix k m R) (B : Fin t → Finset m)
    (hdisj : ∀ s₁ s₂ : Fin t, s₁ ≠ s₂ → ∀ j : m, j ∈ B s₁ → j ∉ B s₂)
    {s : Fin t} {w : k → R}
    (hw : w ∈ Submodule.span R {v : k → R | ∃ u : Fin t, u < s ∧ ∃ j ∈ B u, A.col j = v}) :
    ∃ c : m → R, w = ∑ u : Fin t, if u < s then ∑ j ∈ B u, c j • A.col j else 0 := by
  classical
  refine Submodule.span_induction (p := fun v _ ↦
      ∃ c : m → R, v = ∑ u : Fin t, if u < s then ∑ j ∈ B u, c j • A.col j else 0)
    ?_ ⟨0, by simp⟩ ?_ ?_ hw
  · rintro v ⟨u₀, hu₀, j₀, hj₀, rfl⟩
    refine ⟨fun j ↦ if j = j₀ then (1 : R) else 0, ?_⟩
    symm; rw [Finset.sum_eq_single u₀]
    · simp only [hu₀, ↓reduceIte]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd hj₀ h)]; simp
    · intro u _ hu; split_ifs
      · exact Finset.sum_eq_zero fun j hj ↦ by
          simp [show j ≠ j₀ from fun heq ↦ hdisj u₀ u hu.symm j₀ hj₀ (heq ▸ hj)]
      · rfl
    · exact fun h ↦ absurd (Finset.mem_univ u₀) h
  · rintro v₁ v₂ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨c₁ + c₂, ?_⟩; rw [h₁, h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.add_apply, add_smul]
    · rw [add_zero]
  · rintro r v _ ⟨c, h⟩
    refine ⟨fun j ↦ r * c j, ?_⟩; rw [h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs
    · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul]
    · rw [smul_zero]

/-- Surjective ring homomorphisms lift Rado's columns condition: if `f : R →+* S` is surjective
and `A.map f` satisfies the columns condition over `S`, then there exists `A' : Matrix k m R`
with `A'.map f = A.map f` satisfying the columns condition over `R`. -/
theorem exists_lift_satisfiesColumnsCondition_of_surjective {k m R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) {A : Matrix k m R}
    (hA : (A.map f).SatisfiesColumnsCondition) :
    ∃ A' : Matrix k m R, A'.map f = A.map f ∧ A'.SatisfiesColumnsCondition := by
  classical
  obtain ⟨t, B, hne, hdisj, hcov, hspan⟩ := satisfiesColumnsCondition_iff.mp hA
  choose c hc using fun s : Fin t ↦ exists_coeffs_of_mem_span_blocks (A.map f) B hdisj (hspan s)
  choose cLift hcLift using fun (s : Fin t) (l : m) ↦ hf (c s l)
  choose p hp using hne
  let F : (n : ℕ) → (∀ r, r < n → (k → R)) → (k → R) := fun n rec ↦
    if hn : n < t then
      let s : Fin t := ⟨n, hn⟩
      (∑ u : Fin t, if hu : u.val < n then
          ∑ l ∈ B u, cLift s l • (if l = p u then rec u.val hu else A.col l)
        else 0) - ∑ j ∈ (B s).erase (p s), A.col j
    else 0
  let pivotCol : ℕ → (k → R) := WellFounded.fix Nat.lt_wfRel.wf F
  have hpivot_eq : ∀ n : ℕ, pivotCol n = F n (fun r _ ↦ pivotCol r) :=
    WellFounded.fix_eq Nat.lt_wfRel.wf F
  have hpivot_map : ∀ (n : ℕ) (hn : n < t) (i : k),
      f (pivotCol n i) = (A.map f) i (p ⟨n, hn⟩) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn i; let s : Fin t := ⟨n, hn⟩; rw [hpivot_eq n]
      simp only [F, hn, ↓reduceDIte, Pi.sub_apply, Finset.sum_apply, map_sub, map_sum]
      have hfirst : (∑ u : Fin t, f ((if hu : u.val < n then
            ∑ l ∈ B u, cLift s l • (if l = p u then pivotCol u.val else A.col l) else 0) i)) =
          ∑ j ∈ B s, (A.map f) i j := by
        have hcs := congrFun (hc s) i; rw [Finset.sum_apply, Finset.sum_apply] at hcs
        rw [show (∑ j ∈ B s, (A.map f) i j) = ∑ j ∈ B s, (A.map f).col j i from rfl, hcs]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : u.val < n
        · have hus : u < s := hu
          simp only [hu, hus, ↓reduceDIte, ↓reduceIte, Finset.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, hcLift s l]; congr 1
          split_ifs with hlp
          · rw [ih u.val hu u.isLt i, hlp]; rfl
          · rfl
        · have hnus : ¬ u < s := hu; simp [hu, hnus]
      rw [hfirst, (Finset.add_sum_erase (B s) (fun j ↦ (A.map f) i j) (hp s)).symm]
      exact add_sub_cancel_right _ _
  choose blockOf hblockOf using hcov
  have hblockOf_eq : ∀ {s : Fin t} {j : m}, j ∈ B s → blockOf j = s := fun {s j} hj ↦ by
    by_contra hne'; exact hdisj (blockOf j) s hne' j (hblockOf j) hj
  let A' : Matrix k m R := of fun i j ↦
    if j = p (blockOf j) then pivotCol (blockOf j).val i else A i j
  have hA'_col : ∀ (s : Fin t) (j : m), j ∈ B s →
      A'.col j = if j = p s then pivotCol s.val else A.col j := fun s j hj ↦ by
    ext i; simp only [col_apply, A', of_apply, hblockOf_eq hj]; split_ifs <;> rfl
  refine ⟨A', ?_, satisfiesColumnsCondition_iff.mpr
    ⟨t, B, fun s ↦ ⟨p s, hp s⟩, hdisj, fun j ↦ ⟨blockOf j, hblockOf j⟩, fun s ↦ ?_⟩⟩
  · ext i j; simp only [map_apply, A', of_apply]
    split_ifs with hjp
    · rw [hpivot_map (blockOf j).val (blockOf j).isLt i, ← hjp]; rfl
    · rfl
  · have hsum_B : ∑ j ∈ B s, A'.col j =
        ∑ u : Fin t, if u < s then ∑ l ∈ B u, cLift s l • A'.col l else 0 := by
      rw [← Finset.add_sum_erase (B s) (fun j ↦ A'.col j) (hp s),
        show A'.col (p s) = pivotCol s.val by simp [hA'_col s (p s) (hp s)],
        show ∑ j ∈ (B s).erase (p s), A'.col j = ∑ j ∈ (B s).erase (p s), A.col j from
          Finset.sum_congr rfl fun j hj ↦ by
            obtain ⟨hne_p, hmem⟩ := Finset.mem_erase.mp hj; simp [hA'_col s j hmem, hne_p],
        hpivot_eq s.val]
      simp only [F, s.isLt, ↓reduceDIte, sub_add_cancel]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u < s
      · have hu' : u.val < s.val := hu; simp only [hu, hu', ↓reduceDIte, ↓reduceIte]
        exact Finset.sum_congr rfl fun l hl ↦ by rw [hA'_col u l hl]
      · have hu' : ¬ u.val < s.val := hu; simp [hu, hu']
    rw [hsum_B]; refine Submodule.sum_mem _ fun u _ ↦ ?_
    split_ifs with hu
    · exact Submodule.sum_mem _ fun l hl ↦
        Submodule.smul_mem _ (cLift s l) (Submodule.subset_span ⟨u, hu, l, hl, rfl⟩)
    · exact Submodule.zero_mem _

private lemma intCastRingHom_zmod_surjective (n : ℕ) :
    Function.Surjective (Int.castRingHom (ZMod n)) := fun x ↦ by
  cases n with | zero => exact ⟨x, rfl⟩ | succ m => exact ⟨(x.val : ℤ), by simp⟩

/-- Modular lifting of Rado's columns condition over `ℤ`: if `A : Matrix k m ℤ` satisfies the
columns condition modulo `n`, then there exists a congruent `A' : Matrix k m ℤ` satisfying it
over `ℤ`. -/
theorem exists_int_lift_satisfiesColumnsCondition_of_zmod {k m : Type*} (n : ℕ) {A : Matrix k m ℤ}
    (hA : (A.map (Int.castRingHom (ZMod n))).SatisfiesColumnsCondition) :
    ∃ A' : Matrix k m ℤ,
      A'.map (Int.castRingHom (ZMod n)) = A.map (Int.castRingHom (ZMod n)) ∧
      A'.SatisfiesColumnsCondition :=
  exists_lift_satisfiesColumnsCondition_of_surjective (Int.castRingHom (ZMod n))
    (intCastRingHom_zmod_surjective n) hA

/-- Lifting the strong columns condition along `f : R →+ S` when `m` is finite and nonempty. -/
theorem exists_lift_satisfiesStrongColumnsCondition_of_surjective {k m R S : Type*}
    [AddCommGroup R] [AddCommGroup S] [Fintype m] [Nonempty m]
    (f : R →+ S) {A : Matrix k m R} (hA : (A.map f).SatisfiesStrongColumnsCondition) :
    ∃ A' : Matrix k m R, A'.map f = A.map f ∧ A'.SatisfiesStrongColumnsCondition := by
  classical
  let p : m := Classical.arbitrary m
  let A' : Matrix k m R := of fun i j ↦
    if j = p then - ∑ l ∈ Finset.univ.erase p, A i l else A i j
  refine ⟨A', ?_, fun i ↦ ?_⟩
  · ext i j; simp only [map_apply, A', of_apply]
    split_ifs with hjp
    · subst hjp; rw [map_neg, map_sum, neg_eq_iff_add_eq_zero, add_comm]
      simpa [Finset.add_sum_erase _ _ (Finset.mem_univ p)] using hA i
    · rfl
  · rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A' i j) (Finset.mem_univ p),
      show A' i p = - ∑ l ∈ Finset.univ.erase p, A i l by simp [A'],
      show ∑ j ∈ Finset.univ.erase p, A' i j = ∑ l ∈ Finset.univ.erase p, A i l from
        Finset.sum_congr rfl fun j hj ↦ by simp [A', (Finset.mem_erase.mp hj).1],
      neg_add_cancel]

/-- Modular lifting of the strong columns condition over `ℤ` for finite nonempty `m`. -/
theorem exists_int_lift_satisfiesStrongColumnsCondition_of_zmod {k m : Type*}
    [Fintype m] [Nonempty m] (n : ℕ) {A : Matrix k m ℤ}
    (hA : (A.map (Int.castRingHom (ZMod n))).SatisfiesStrongColumnsCondition) :
    ∃ A' : Matrix k m ℤ,
      A'.map (Int.castRingHom (ZMod n)) = A.map (Int.castRingHom (ZMod n)) ∧
      A'.SatisfiesStrongColumnsCondition :=
  exists_lift_satisfiesStrongColumnsCondition_of_surjective
    (Int.castRingHom (ZMod n)).toAddMonoidHom hA

/-- Any columns-condition partition of a finite column index type `m` has at most `Fintype.card m`
blocks. -/
theorem SatisfiesColumnsCondition.exists_card_blocks_le {k m R : Type*} [Semiring R] [Fintype m]
    {A : Matrix k m R} (hA : A.SatisfiesColumnsCondition) :
    ∃ (t : ℕ) (_ : t ≤ Fintype.card m) (B : Fin t → Finset m),
      (∀ s : Fin t, (B s).Nonempty) ∧
      (∀ s₁ s₂ : Fin t, s₁ ≠ s₂ → ∀ j : m, j ∈ B s₁ → j ∉ B s₂) ∧
      (∀ j : m, ∃ s : Fin t, j ∈ B s) ∧
      ∀ s : Fin t, (∑ j ∈ B s, A.col j) ∈
        Submodule.span R {v : k → R | ∃ u : Fin t, u < s ∧ ∃ j ∈ B u, A.col j = v} := by
  obtain ⟨t, B, hne, hdisj, hcov, hspan⟩ := satisfiesColumnsCondition_iff.mp hA
  choose rep hrep using hne
  have hinj : Function.Injective rep := fun s₁ s₂ h ↦ by
    by_contra hne'; exact hdisj s₁ s₂ hne' (rep s₁) (hrep s₁) (h ▸ hrep s₂)
  exact ⟨t, by simpa [Fintype.card_fin] using Fintype.card_le_of_injective rep hinj,
    B, fun s ↦ ⟨rep s, hrep s⟩, hdisj, hcov, hspan⟩

end FunctorialityAndLifting

end Matrix

/-! ### 2. Echelon-Tuple Skeletons and Leading-Entry Colorings -/

namespace Combinatorics

section EchelonSkeleton
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The echelon skeleton generated by `x : Fin t → M` over `R`: all elements of the form
`x i + ∑ j > i, c j • x j`. -/
def echelonSkeleton {t : ℕ} (x : Fin t → M) : Set M :=
  {y | ∃ (i : Fin t) (c : Fin t → R), y = x i + ∑ j : Fin t, if i < j then c j • x j else 0}

/-- Definitional equality for `Combinatorics.echelonSkeleton`. -/
lemma echelonSkeleton_def {t : ℕ} (x : Fin t → M) :
    echelonSkeleton (R := R) x =
      {y | ∃ (i : Fin t) (c : Fin t → R),
        y = x i + ∑ j : Fin t, if i < j then c j • x j else 0} := by rfl

/-- Membership characterization for `Combinatorics.echelonSkeleton`. -/
@[simp, grind =]
lemma mem_echelonSkeleton_iff {t : ℕ} {x : Fin t → M} {y : M} :
    y ∈ echelonSkeleton (R := R) x ↔
      ∃ (i : Fin t) (c : Fin t → R),
        y = x i + ∑ j : Fin t, if i < j then c j • x j else 0 := by rfl

/-- Every generator `x i` belongs to `Combinatorics.echelonSkeleton x`. -/
theorem mem_echelonSkeleton_self {t : ℕ} (x : Fin t → M) (i : Fin t) :
    x i ∈ echelonSkeleton (R := R) x := ⟨i, 0, by simp⟩

/-- The echelon skeleton of an empty tuple `Fin 0 → M` is empty. -/
@[simp, grind =]
theorem echelonSkeleton_empty (x : Fin 0 → M) : echelonSkeleton (R := R) x = ∅ := by
  ext y; simp only [mem_echelonSkeleton_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  exact fun i ↦ Fin.elim0 i

/-- Truncating a tuple along `Fin.castLE h` produces a subset of the original echelon skeleton. -/
theorem echelonSkeleton_mono_castLE {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (x : Fin t₂ → M) :
    echelonSkeleton (R := R) (x ∘ Fin.castLE h) ⊆ echelonSkeleton (R := R) x := by
  rintro y ⟨i, c, rfl⟩
  let c' : Fin t₂ → R := fun j ↦ if hj : j.val < t₁ then c ⟨j.val, hj⟩ else 0
  refine ⟨Fin.castLE h i, c', ?_⟩; congr 1
  let e : Fin t₁ ↪ Fin t₂ := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  have hmap : ∑ j : Fin t₂, (if Fin.castLE h i < j then c' j • x j else 0) =
      ∑ j ∈ Finset.univ.map e, if Fin.castLE h i < j then c' j • x j else 0 := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp [c', show ¬ j.val < t₁ from
      fun hlt ↦ hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)]
  rw [hmap, Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ by simp [c', e]

/-- Linear maps commute with `Combinatorics.echelonSkeleton`. -/
theorem image_echelonSkeleton_linearMap {t : ℕ} {N : Type*} [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (x : Fin t → M) :
    f '' echelonSkeleton (R := R) x = echelonSkeleton (R := R) (f ∘ x) := by
  have hmap : ∀ (i : Fin t) (c : Fin t → R),
      f (x i + ∑ j : Fin t, if i < j then c j • x j else 0) =
        f (x i) + ∑ j : Fin t, if i < j then c j • f (x j) else 0 := fun i c ↦ by
    simp only [map_add, map_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  ext z; exact ⟨fun ⟨_, ⟨i, c, rfl⟩, h⟩ ↦ ⟨i, c, h ▸ hmap i c⟩,
    fun ⟨i, c, h⟩ ↦ ⟨_, ⟨i, c, rfl⟩, (hmap i c).trans h.symm⟩⟩

private lemma echelon_eq_sum {t : ℕ} (x : Fin t → M) (i : Fin t) (c : Fin t → R) :
    x i + (∑ j : Fin t, if i < j then c j • x j else 0) =
      ∑ j : Fin t, (if j = i then (1 : R) else if i < j then c j else 0) • x j := by
  symm; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, one_smul]; congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [lt_irrefl, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]; split_ifs <;> simp

/-- Over a nontrivial semiring `R`, every element of the echelon skeleton of an `R`-linearly
independent tuple `x : Fin t → M` is nonzero. -/
theorem echelonSkeleton_ne_zero_of_linearIndependent {t : ℕ} [Nontrivial R] {x : Fin t → M}
    (hx : LinearIndependent R x) {y : M} (hy : y ∈ echelonSkeleton (R := R) x) : y ≠ 0 := by
  obtain ⟨i, c, rfl⟩ := hy; intro h0
  let g : Fin t →₀ R := Finsupp.equivFunOnFinite.symm fun j ↦
    if j = i then (1 : R) else if i < j then c j else 0
  have hg : Finsupp.linearCombination R x g = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    exact (echelon_eq_sum x i c).symm.trans h0
  have hi : g i = 0 := congrArg (fun f : Fin t →₀ R ↦ f i) (hx (hg.trans (map_zero _).symm))
  simp [g] at hi

end EchelonSkeleton

/-- Order preservation in `ZMod n`-modules: for any `n : ℕ` and a `(ZMod n)`-linearly independent
tuple `x : Fin t → M`, every `y ∈ Combinatorics.echelonSkeleton (R := ZMod n) x` satisfies
`addOrderOf y = n` (exact finite order `n` when `0 < n`, and infinite order `0` when `n = 0`). -/
theorem addOrderOf_eq_of_mem_echelonSkeleton_zmod {t n : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod n) M] {x : Fin t → M}
    (hx : LinearIndependent (ZMod n) x) {y : M}
    (hy : y ∈ echelonSkeleton (R := ZMod n) x) : addOrderOf y = n := by
  have hdvd₁ : addOrderOf y ∣ n := addOrderOf_dvd_of_nsmul_eq_zero (by
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul])
  have hord : (addOrderOf y) • y = 0 := addOrderOf_nsmul_eq_zero y
  obtain ⟨i, c, rfl⟩ := hy
  set d := addOrderOf (x i + ∑ j : Fin t, if i < j then c j • x j else 0)
  rw [← Nat.cast_smul_eq_nsmul (ZMod n), echelon_eq_sum, Finset.smul_sum] at hord
  have hsum0 : ∑ j : Fin t,
      ((d : ZMod n) * (if j = i then (1 : ZMod n) else if i < j then c j else 0)) • x j = 0 := by
    simpa only [smul_smul] using hord
  have hi := Fintype.linearIndependent_iff.mp hx _ hsum0 i
  simp only [↓reduceIte, mul_one] at hi
  exact Nat.dvd_antisymm hdvd₁ ((ZMod.natCast_eq_zero_iff d n).mp hi)

section LeadingEntry
variable {N : ℕ} {R : Type*} [Zero R] [DecidableEq R]

/-- The least coordinate `p : Fin N` at which `v : Fin N → R` is nonzero, or `none` if `v = 0`. -/
def leadingEntry (v : Fin N → R) : Option (Fin N) :=
  let s := Finset.univ.filter (fun p : Fin N ↦ v p ≠ 0)
  if h : s.Nonempty then some (s.min' h) else none

/-- Definitional equality for `Combinatorics.leadingEntry`. -/
lemma leadingEntry_def (v : Fin N → R) :
    leadingEntry v =
      (let s := Finset.univ.filter (fun p : Fin N ↦ v p ≠ 0)
       if h : s.Nonempty then some (s.min' h) else none) := by rfl

/-- The entry of `v : Fin N → R` at its `Combinatorics.leadingEntry`, or `0` if `v = 0`. -/
def leadingCoeff (v : Fin N → R) : R :=
  match leadingEntry v with | none => 0 | some p => v p

/-- Definitional equality for `Combinatorics.leadingCoeff`. -/
lemma leadingCoeff_def (v : Fin N → R) :
    leadingCoeff v = (match leadingEntry v with | none => 0 | some p => v p) := by rfl

/-- The leading entry of the zero tuple is `none`. -/
@[simp, grind =]
lemma leadingEntry_zero : leadingEntry (0 : Fin N → R) = none := by simp [leadingEntry]

/-- The leading coefficient of the zero tuple is `0`. -/
@[simp, grind =]
lemma leadingCoeff_zero : leadingCoeff (0 : Fin N → R) = 0 := by simp [leadingCoeff]

/-- `leadingEntry v = none` iff `v = 0`. -/
@[simp, grind =]
lemma leadingEntry_eq_none_iff {v : Fin N → R} : leadingEntry v = none ↔ v = 0 := by
  simp only [leadingEntry]; split_ifs with h
  · simp only [false_iff]; obtain ⟨p, hp⟩ := h
    exact fun hv ↦ (Finset.mem_filter.mp hp).2 (congrFun hv p)
  · simp only [true_iff]; ext p; by_contra hp
    exact h ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩

/-- `leadingEntry v = some p` iff `v p ≠ 0` and `v q = 0` for all `q < p`. -/
@[simp, grind =]
lemma leadingEntry_eq_some_iff {v : Fin N → R} {p : Fin N} :
    leadingEntry v = some p ↔ v p ≠ 0 ∧ ∀ q : Fin N, q < p → v q = 0 := by
  let s := Finset.univ.filter (fun q : Fin N ↦ v q ≠ 0)
  change (if h : s.Nonempty then some (s.min' h) else none) = some p ↔ _
  split_ifs with h
  · constructor
    · intro heq; have hp : s.min' h = p := Option.some.inj heq
      have hmem := Finset.min'_mem s h; rw [hp] at hmem
      refine ⟨(Finset.mem_filter.mp hmem).2, fun q hq ↦ ?_⟩
      by_contra hq0
      have hle := Finset.min'_le s q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq0⟩)
      rw [hp] at hle; exact not_lt_of_ge hle hq
    · rintro ⟨hp, hlt⟩; congr 1
      have hle := Finset.min'_le s p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)
      exact le_antisymm hle (not_lt.mp fun hlt' ↦
        (Finset.mem_filter.mp (Finset.min'_mem s h)).2 (hlt _ hlt'))
  · simp only [false_iff, not_and]
    exact fun hp ↦ False.elim (h ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩)

/-- Every coordinate strictly preceding `leadingEntry v = some p` vanishes. -/
theorem apply_eq_zero_of_lt_leadingEntry {v : Fin N → R} {p : Fin N}
    (hp : leadingEntry v = some p) {q : Fin N} (hq : q < p) : v q = 0 :=
  (leadingEntry_eq_some_iff.mp hp).2 q hq

/-- If `leadingEntry v = some p`, then `leadingCoeff v = v p`. -/
theorem leadingCoeff_eq_apply_of_leadingEntry_eq_some {v : Fin N → R} {p : Fin N}
    (hp : leadingEntry v = some p) : leadingCoeff v = v p := by simp [leadingCoeff, hp]

/-- `leadingCoeff v = 0` iff `v = 0`. -/
@[simp, grind =]
lemma leadingCoeff_eq_zero_iff {v : Fin N → R} : leadingCoeff v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  cases hle : leadingEntry v with
  | none => exact leadingEntry_eq_none_iff.mp hle
  | some p =>
    rw [leadingCoeff_eq_apply_of_leadingEntry_eq_some hle] at h
    exact absurd h (leadingEntry_eq_some_iff.mp hle).1

end LeadingEntry

/-- Every element of the echelon skeleton of the standard basis `fun a ↦ Pi.single a (1 : R)` has
leading entry at its pivot coordinate (when `[Nontrivial R]`) with entry `1`. -/
theorem exists_leadingEntry_of_mem_echelonSkeleton_stdBasis {t : ℕ} {R : Type*} [Semiring R]
    [Nontrivial R] [DecidableEq R] {y : Fin t → R}
    (hy : y ∈ echelonSkeleton (R := R) (fun a : Fin t ↦ Pi.single a (1 : R))) :
    ∃ i : Fin t, leadingEntry y = some i ∧ y i = 1 := by
  obtain ⟨i, c, rfl⟩ := hy
  let v : Fin t → R := (Pi.single i (1 : R) : Fin t → R) +
    ∑ j : Fin t, if i < j then c j • (Pi.single j (1 : R) : Fin t → R) else 0
  change ∃ a, leadingEntry v = some a ∧ v a = 1
  have hv_i : v i = 1 := by
    simp only [v, Pi.add_apply, Pi.single_eq_same, Finset.sum_apply]
    rw [Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with hlt
      · simp [Pi.single_eq_of_ne (ne_of_lt hlt)]
      · rfl, add_zero]
  have hv_lt : ∀ q : Fin t, q < i → v q = 0 := fun q hq ↦ by
    simp only [v, Pi.add_apply, Pi.single_eq_of_ne (ne_of_lt hq), zero_add, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with hlt
      · simp [Pi.single_eq_of_ne (ne_of_lt (hq.trans hlt))]
      · rfl
  exact ⟨i, leadingEntry_eq_some_iff.mpr ⟨by rw [hv_i]; exact one_ne_zero, hv_lt⟩, hv_i⟩

/-- Every element of the echelon skeleton of the standard basis `fun a ↦ Pi.single a (1 : R)` has
leading coefficient `1`. -/
theorem leadingCoeff_of_mem_echelonSkeleton_stdBasis {t : ℕ} {R : Type*} [Semiring R]
    [DecidableEq R] {y : Fin t → R}
    (hy : y ∈ echelonSkeleton (R := R) (fun a : Fin t ↦ Pi.single a (1 : R))) :
    leadingCoeff y = 1 := by
  by_cases hnt : Nontrivial R
  · obtain ⟨i, hle, hyi⟩ := exists_leadingEntry_of_mem_echelonSkeleton_stdBasis hy
    rw [leadingCoeff_eq_apply_of_leadingEntry_eq_some hle, hyi]
  · rw [not_nontrivial_iff_subsingleton] at hnt; exact Subsingleton.elim _ _

/-- Separation witness for `Combinatorics.echelonSkeleton` on `Fin 2 → ℤ`. -/
theorem exists_nontrivial_echelonSkeleton_separation :
    Nontrivial (Fin 2 → ℤ) ∧
      (∃ y : Fin 2 → ℤ, y ∈ echelonSkeleton (R := ℤ) (fun a : Fin 2 ↦ Pi.single a (1 : ℤ))) ∧
      (∃ z : Fin 2 → ℤ, z ∉ echelonSkeleton (R := ℤ) (fun a : Fin 2 ↦ Pi.single a (1 : ℤ))) := by
  refine ⟨inferInstance, ⟨Pi.single 0 (1 : ℤ), mem_echelonSkeleton_self _ 0⟩, ⟨0, fun hmem ↦ ?_⟩⟩
  have h1 := leadingCoeff_of_mem_echelonSkeleton_stdBasis hmem; simp at h1

end Combinatorics

/-! ### 3. Columns Condition via Echelon Skeletons and Leading-Entry Colorings -/

namespace Matrix

section EchelonColumnsCharacterization

/-- Given a columns-condition block partition `B : Fin t → Finset m` of `A : Matrix k m R` over a
commutative ring `R` and any tuple `x : Fin t → M` in an `R`-module `M`, there exists a solution
`y : m → M` to `∀ i, ∑ j, A i j • y j = 0` with every entry in `Combinatorics.echelonSkeleton x`. -/
theorem exists_sol_in_echelonSkeleton_of_partition {k m R M : Type*} {t : ℕ}
    [CommRing R] [AddCommGroup M] [Module R M] [Fintype m]
    {A : Matrix k m R} {B : Fin t → Finset m}
    (hdisj : ∀ s₁ s₂ : Fin t, s₁ ≠ s₂ → ∀ j : m, j ∈ B s₁ → j ∉ B s₂)
    (hcov : ∀ j : m, ∃ s : Fin t, j ∈ B s)
    (hspan : ∀ s : Fin t, (∑ j ∈ B s, A.col j) ∈
      Submodule.span R {v : k → R | ∃ u : Fin t, u < s ∧ ∃ j ∈ B u, A.col j = v})
    (x : Fin t → M) :
    ∃ y : m → M, (∀ j : m, y j ∈ Combinatorics.echelonSkeleton (R := R) x) ∧
      ∀ i : k, ∑ j : m, A i j • y j = 0 := by
  classical
  choose c hc using fun s : Fin t ↦ exists_coeffs_of_mem_span_blocks A B hdisj (hspan s)
  choose blockOf hblockOf using hcov
  have hblockOf_eq : ∀ {s : Fin t} {j : m}, j ∈ B s → blockOf j = s := fun {s j} hj ↦ by
    by_contra hne'; exact hdisj (blockOf j) s hne' j (hblockOf j) hj
  let y : m → M := fun j ↦
    x (blockOf j) + ∑ s : Fin t, if blockOf j < s then (-c s j) • x s else 0
  refine ⟨y, fun j ↦ ⟨blockOf j, fun s ↦ -c s j, rfl⟩, fun i ↦ ?_⟩
  have huniv : Finset.univ.biUnion B = (Finset.univ : Finset m) := by
    ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨blockOf j, hblockOf j⟩
  have hpw : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint B :=
    fun s₁ _ s₂ _ hne' ↦ Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hdisj s₁ s₂ hne' j hj₁ hj₂
  rw [← huniv, Finset.sum_biUnion hpw]
  have hblock : ∀ u : Fin t, ∑ j ∈ B u, A i j • y j =
      (∑ j ∈ B u, A i j) • x u +
        ∑ s : Fin t, if u < s then (∑ j ∈ B u, -(c s j * A i j)) • x s else 0 := fun u ↦ by
    have hsplit : ∑ j ∈ B u, A i j • y j = (∑ j ∈ B u, A i j • x u) +
        ∑ j ∈ B u, ∑ s : Fin t, if u < s then (A i j * (-c s j)) • x s else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [y, hblockOf_eq hj, smul_add, Finset.smul_sum]; congr 1
      exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp [smul_smul]
    rw [hsplit, ← Finset.sum_smul, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs
    · rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ ↦ by ring_nf
    · simp
  simp_rw [hblock, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hcs := congrFun (hc s) i; rw [Finset.sum_apply, Finset.sum_apply] at hcs
  have hsecond : (∑ u : Fin t, if u < s then (∑ j ∈ B u, -(c s j * A i j)) • x s else 0) =
      (-(∑ u : Fin t, if u < s then ∑ j ∈ B u, c s j * A i j else 0)) • x s := by
    rw [neg_smul, Finset.sum_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs
    · rw [← neg_smul, Finset.sum_neg_distrib]
    · simp
  have hrow_eq : ∑ j ∈ B s, A i j =
      ∑ u : Fin t, if u < s then ∑ j ∈ B u, c s j * A i j else 0 :=
    hcs.trans (Finset.sum_congr rfl fun u _ ↦ by
      split_ifs
      · rw [Finset.sum_apply]; rfl
      · exact Pi.zero_apply i)
  rw [hsecond, ← add_smul, hrow_eq, add_neg_cancel, zero_smul]

/-- Sufficiency of Rado's columns condition for echelon-skeleton solutions over any commutative
ring `R` and `R`-module `M`. -/
theorem exists_sol_in_echelonSkeleton {k : Type*} {m : ℕ} {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M]
    {A : Matrix k (Fin m) R} (hA : A.SatisfiesColumnsCondition) (x : Fin m → M) :
    ∃ y : Fin m → M, (∀ j : Fin m, y j ∈ Combinatorics.echelonSkeleton (R := R) x) ∧
      ∀ i : k, ∑ j : Fin m, A i j • y j = 0 := by
  obtain ⟨t, ht, B, _, hdisj, hcov, hspan⟩ := hA.exists_card_blocks_le
  have ht' : t ≤ m := by simpa [Fintype.card_fin] using ht
  obtain ⟨y, hy_mem, hy_sol⟩ :=
    exists_sol_in_echelonSkeleton_of_partition hdisj hcov hspan (x ∘ Fin.castLE ht')
  exact ⟨y, fun j ↦ Combinatorics.echelonSkeleton_mono_castLE ht' x (hy_mem j), hy_sol⟩

/-- Necessity of Rado's columns condition via leading-entry colorings: if `A : Matrix k m R`
over a commutative ring `R` admits a solution `y : m → Fin N → R` such that every `y j ≠ 0` and
all `y j` share the same unit leading coefficient `u : Rˣ`, then `A.SatisfiesColumnsCondition`. -/
theorem satisfiesColumnsCondition_of_exists_unit_leadingCoeff_mono_sol {k m R : Type*} {N : ℕ}
    [CommRing R] [DecidableEq R] [Fintype m] {A : Matrix k m R} {u : Rˣ}
    (y : m → Fin N → R) (hy_ne : ∀ j : m, y j ≠ 0)
    (hy_lc : ∀ j : m, Combinatorics.leadingCoeff (y j) = (u : R))
    (hsol : ∀ i : k, ∑ j : m, A i j • y j = 0) : A.SatisfiesColumnsCondition := by
  classical
  have hlead_some : ∀ j : m, ∃ p : Fin N, Combinatorics.leadingEntry (y j) = some p := fun j ↦ by
    cases h : Combinatorics.leadingEntry (y j) with
    | none => exact absurd (Combinatorics.leadingEntry_eq_none_iff.mp h) (hy_ne j)
    | some p => exact ⟨p, rfl⟩
  choose p hp using hlead_some
  let S : Finset (Fin N) := Finset.univ.image p
  let q : Fin S.card ↪o Fin N := S.orderEmbOfFin rfl
  let B : Fin S.card → Finset m := fun s ↦ Finset.univ.filter (fun j : m ↦ p j = q s)
  have hmem_range : ∀ j : m, ∃ s : Fin S.card, q s = p j := fun j ↦
    Set.mem_range.mp (by
      rw [Finset.range_orderEmbOfFin S rfl]
      exact Finset.mem_image_of_mem p (Finset.mem_univ j))
  rw [satisfiesColumnsCondition_iff]
  refine ⟨S.card, B, fun s ↦ ?_, fun s₁ s₂ hne j hj₁ hj₂ ↦ ?_, fun j ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S rfl s)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  · exact hne (q.injective ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2))
  · obtain ⟨s, hs⟩ := hmem_range j; exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hs.symm⟩⟩
  · have hcol_eq : ∑ j ∈ B s, A.col j =
        ∑ j ∈ Finset.univ.filter (fun j : m ↦ p j < q s),
          (-((u⁻¹ : Rˣ) : R) * y j (q s)) • A.col j := by
      ext i
      have hi := congrFun (hsol i) (q s); rw [Finset.sum_apply, Pi.zero_apply] at hi
      have hsplit : ∑ j : m, A i j * y j (q s) = (∑ j ∈ B s, A i j * y j (q s)) +
          ∑ j ∈ Finset.univ.filter (fun j : m ↦ p j < q s), A i j * y j (q s) := by
        have hdisj_lt : Disjoint (B s) (Finset.univ.filter (fun j : m ↦ p j < q s)) :=
          Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
            lt_irrefl (q s) ((Finset.mem_filter.mp hj₁).2 ▸ (Finset.mem_filter.mp hj₂).2)
        rw [← Finset.sum_union hdisj_lt]; symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hgt : q s < p j := lt_of_le_of_ne
          (not_lt.mp fun hlt ↦
            hj (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)))
          (fun heq ↦
            hj (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm⟩)))
        rw [Combinatorics.apply_eq_zero_of_lt_leadingEntry (hp j) hgt, mul_zero]
      have hBs : ∑ j ∈ B s, A i j * y j (q s) = (u : R) * ∑ j ∈ B s, A i j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [show y j (q s) = (u : R) by
          rw [← (Finset.mem_filter.mp hj).2,
            ← Combinatorics.leadingCoeff_eq_apply_of_leadingEntry_eq_some (hp j), hy_lc j],
          mul_comm]
      have hneg : (u : R) * ∑ j ∈ B s, A i j =
          -(∑ j ∈ Finset.univ.filter (fun j : m ↦ p j < q s), A i j * y j (q s)) :=
        eq_neg_of_add_eq_zero_left (by simpa [Pi.smul_apply, smul_eq_mul, hsplit, hBs] using hi)
      have hmul := congrArg (fun z : R ↦ ((u⁻¹ : Rˣ) : R) * z) hneg
      simp only [← mul_assoc, Units.inv_mul, one_mul] at hmul
      rw [Finset.sum_apply, Finset.sum_apply]
      change ∑ j ∈ B s, A i j =
        ∑ j ∈ Finset.univ.filter (fun j : m ↦ p j < q s), (-((u⁻¹ : Rˣ) : R) * y j (q s)) * A i j
      rw [hmul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcol_eq]; refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨r, hr⟩ := hmem_range j
    exact Submodule.subset_span ⟨r, q.lt_iff_lt.mp (hr.symm ▸ (Finset.mem_filter.mp hj).2), j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hr.symm⟩, rfl⟩

/-- Exact characterization of Rado's columns condition over any commutative ring `R`:
`A : Matrix k (Fin m) R` satisfies `A.SatisfiesColumnsCondition` iff there exists a solution
`y : Fin m → (Fin m → R)` to `∀ i, ∑ j, A i j • y j = 0` inside the echelon skeleton of the
standard basis `fun a ↦ Pi.single a (1 : R)`. -/
theorem satisfiesColumnsCondition_iff_exists_sol_in_echelonSkeleton_stdBasis
    {k : Type*} {m : ℕ} {R : Type*} [CommRing R] {A : Matrix k (Fin m) R} :
    A.SatisfiesColumnsCondition ↔
      ∃ y : Fin m → (Fin m → R),
        (∀ j : Fin m,
          y j ∈ Combinatorics.echelonSkeleton (R := R) (fun a : Fin m ↦ Pi.single a (1 : R))) ∧
        ∀ i : k, ∑ j : Fin m, A i j • y j = 0 := by
  refine ⟨fun hA ↦ exists_sol_in_echelonSkeleton hA _, fun ⟨y, hy_mem, hsol⟩ ↦ ?_⟩
  by_cases hnt : Nontrivial R
  · classical
    refine satisfiesColumnsCondition_of_exists_unit_leadingCoeff_mono_sol (u := (1 : Rˣ)) y
      (fun j hj ↦ ?_)
      (fun j ↦ by simpa using Combinatorics.leadingCoeff_of_mem_echelonSkeleton_stdBasis (hy_mem j))
      hsol
    have h1 := Combinatorics.leadingCoeff_of_mem_echelonSkeleton_stdBasis (hy_mem j)
    rw [hj, Combinatorics.leadingCoeff_zero] at h1; exact zero_ne_one h1
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact (show A.SatisfiesStrongColumnsCondition from fun _ ↦ Subsingleton.elim _ _)
      |>.satisfiesColumnsCondition

/-- Over any field `F`, if `A : Matrix k m F` admits a solution `y : m → Fin N → F` consisting of
nonzero vectors with a common leading coefficient, then `A.SatisfiesColumnsCondition`. -/
theorem satisfiesColumnsCondition_of_exists_leadingCoeff_mono_nonzero_sol
    {k m F : Type*} {N : ℕ} [Field F] [DecidableEq F] [Fintype m] {A : Matrix k m F}
    (y : m → Fin N → F) (hy_ne : ∀ j : m, y j ≠ 0)
    (hy_mono : ∀ j₁ j₂ : m, Combinatorics.leadingCoeff (y j₁) = Combinatorics.leadingCoeff (y j₂))
    (hsol : ∀ i : k, ∑ j : m, A i j • y j = 0) : A.SatisfiesColumnsCondition := by
  by_cases hm : Nonempty m
  · obtain ⟨j₀⟩ := hm
    have hlc_ne : Combinatorics.leadingCoeff (y j₀) ≠ 0 :=
      mt Combinatorics.leadingCoeff_eq_zero_iff.mp (hy_ne j₀)
    exact satisfiesColumnsCondition_of_exists_unit_leadingCoeff_mono_sol
      (u := Units.mk0 (Combinatorics.leadingCoeff (y j₀)) hlc_ne) y hy_ne
      (fun j ↦ hy_mono j j₀) hsol
  · rw [satisfiesColumnsCondition_iff]
    exact ⟨0, Fin.elim0, fun s ↦ Fin.elim0 s, fun s₁ ↦ Fin.elim0 s₁,
      fun j ↦ False.elim (hm ⟨j⟩), fun s ↦ Fin.elim0 s⟩

end EchelonColumnsCharacterization

/-! ### 4. Nontrivial Separation and Modular-Lift Witnesses -/

section Witnesses

private lemma not_satisfiesColumnsCondition_singleEq_fin2 {R : Type*} [Semiring R]
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    ¬ (singleEqMatrix (![a, b] : Fin 2 → R)).SatisfiesColumnsCondition := by
  rw [satisfiesColumnsCondition_iff_head_zero_and_tail_span]
  rintro ⟨_, B, hne, _, _, hzero, _⟩
  have hval : (∑ j ∈ B 0, (singleEqMatrix (![a, b] : Fin 2 → R)).col j) () = 0 := congrFun hzero ()
  rw [Finset.sum_apply] at hval
  by_cases h0 : (0 : Fin 2) ∈ B 0 <;> by_cases h1 : (1 : Fin 2) ∈ B 0
  · rw [show B 0 = {0, 1} by ext j; fin_cases j <;> simp [h0, h1],
      Finset.sum_pair (by decide)] at hval; exact hab (by simpa [col] using hval)
  · rw [show B 0 = {0} by ext j; fin_cases j <;> simp [h0, h1],
      Finset.sum_singleton] at hval; exact ha (by simpa [col] using hval)
  · rw [show B 0 = {1} by ext j; fin_cases j <;> simp [h0, h1],
      Finset.sum_singleton] at hval; exact hb (by simpa [col] using hval)
  · obtain ⟨j, hj⟩ := hne 0; fin_cases j; exacts [h0 hj, h1 hj]

/-- Separation witness for `Matrix.SatisfiesStrongColumnsCondition` on `Fin 3` over `ℚ`. -/
theorem exists_nontrivial_satisfiesStrongColumnsCondition_separation :
    Nontrivial (Fin 3) ∧ Nontrivial ℚ ∧
      (∃ A : Matrix Unit (Fin 3) ℚ, A.SatisfiesStrongColumnsCondition) ∧
      (∃ B : Matrix Unit (Fin 3) ℚ,
        B.SatisfiesColumnsCondition ∧ ¬ B.SatisfiesStrongColumnsCondition) := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  refine ⟨inferInstance, inferInstance, ⟨arithProgMatrix ℚ, fun ⟨⟩ ↦ ?_⟩,
    ⟨schurMatrix ℚ, satisfiesColumnsCondition_schurMatrix, fun h ↦ ?_⟩⟩
  · rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [arithProgMatrix_apply]
  · have h0 := h (); rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h0
    norm_num [schurMatrix_apply] at h0

/-- Separation witness for `Matrix.SatisfiesColumnsCondition` over `ZMod 4`. -/
theorem exists_nontrivial_zmod_columnsCondition_separation :
    Nontrivial (Fin 2) ∧ Nontrivial (ZMod 4) ∧
      (∃ A : Matrix Unit (Fin 2) (ZMod 4), A.SatisfiesColumnsCondition) ∧
      (∃ B : Matrix Unit (Fin 2) (ZMod 4), ¬ B.SatisfiesColumnsCondition) := by
  refine ⟨inferInstance, ⟨⟨0, 1, by decide⟩⟩, ⟨singleEqMatrix (![2, 2] : Fin 2 → ZMod 4), ?_⟩,
    ⟨singleEqMatrix (![1, 2] : Fin 2 → ZMod 4),
      not_satisfiesColumnsCondition_singleEq_fin2 (by decide) (by decide) (by decide)⟩⟩
  refine SatisfiesStrongColumnsCondition.satisfiesColumnsCondition (fun ⟨⟩ ↦ ?_)
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  simp only [singleEqMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; decide

/-- Nontrivial `ZMod 4` modular-lift witness: `[2, 2]` fails Rado's columns condition over `ℤ`,
satisfies it modulo `4`, and lifts to a congruent integer matrix satisfying it over `ℤ`. -/
theorem exists_nontrivial_zmod4_modular_lift_witness :
    Nontrivial (Fin 2) ∧ Nontrivial (ZMod 4) ∧
      ∃ A : Matrix Unit (Fin 2) ℤ,
        ¬ A.SatisfiesColumnsCondition ∧
        (A.map (Int.castRingHom (ZMod 4))).SatisfiesColumnsCondition ∧
        ∃ A' : Matrix Unit (Fin 2) ℤ,
          A'.map (Int.castRingHom (ZMod 4)) = A.map (Int.castRingHom (ZMod 4)) ∧
          A'.SatisfiesColumnsCondition := by
  have hmod : ((singleEqMatrix (![2, 2] : Fin 2 → ℤ)).map
      (Int.castRingHom (ZMod 4))).SatisfiesColumnsCondition :=
    SatisfiesStrongColumnsCondition.satisfiesColumnsCondition (fun ⟨⟩ ↦ by
      rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
      simp only [map_apply, singleEqMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_ofNat]; decide)
  exact ⟨inferInstance, ⟨⟨0, 1, by decide⟩⟩, singleEqMatrix (![2, 2] : Fin 2 → ℤ),
    not_satisfiesColumnsCondition_singleEq_fin2 (by omega) (by omega) (by omega), hmod,
    exists_int_lift_satisfiesColumnsCondition_of_zmod 4 hmod⟩

end Witnesses

end Matrix
