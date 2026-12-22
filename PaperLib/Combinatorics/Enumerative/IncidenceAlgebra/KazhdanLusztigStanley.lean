module

public import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra.PKernel
public import Mathlib.Data.ZMod.Defs

/-!
# Stanley's Existence and Uniqueness Theorem and Palindromicity of $Z$-Functions

Building on `PaperLib.Combinatorics.Enumerative.IncidenceAlgebra.PKernel`, this module establishes
Stanley's existence and uniqueness theorem for Kazhdan–Lusztig–Stanley (KLS) functions, the
characteristic-$2$ counterexample on `Fin 3` over `ZMod 2`, and the unconditional
grade-palindromicity of Proudfoot–Wakefield–Young $Z$-functions:

- Unconditional uniqueness of right and left KLS functions over any ring and any kernel
  (`PaperLib.IncidenceAlgebra.IsRightKLS.unique`, `PaperLib.IncidenceAlgebra.IsLeftKLS.unique`),
  explicit recursive constructors (`PaperLib.IncidenceAlgebra.rightKLS`,
  `PaperLib.IncidenceAlgebra.leftKLS`), and Stanley's existence and uniqueness theorem over
  $2$-torsion-free rings (`PaperLib.IncidenceAlgebra.IsPKernel.isRightKLS_rightKLS`,
  `PaperLib.IncidenceAlgebra.IsPKernel.isLeftKLS_leftKLS`).
- Characteristic-$2$ counterexample on `Fin 3` over `ZMod 2`
  (`PaperLib.IncidenceAlgebra.charTwoCounterexampleKernel`,
  `PaperLib.IncidenceAlgebra.isPKernel_charTwoCounterexampleKernel`,
  `PaperLib.IncidenceAlgebra.not_exists_isRightKLS_charTwoCounterexampleKernel`,
  `PaperLib.IncidenceAlgebra.not_exists_isLeftKLS_charTwoCounterexampleKernel`).
- Three-term factorization and grade-palindromicity of `PaperLib.IncidenceAlgebra.zFunction`
  (`PaperLib.IncidenceAlgebra.zFunction_eq_mul_mul`,
  `PaperLib.IncidenceAlgebra.zFunction_eq_mul_gradeReflect`,
  `PaperLib.IncidenceAlgebra.isGradePalindromic_zFunction`,
  `PaperLib.IncidenceAlgebra.zFunction_zeta_eq_rankZeta_mul`), plus nontrivial separation
  witnesses on `ℕ`.

## Main declarations

- `PaperLib.IncidenceAlgebra.rightKLS`, `PaperLib.IncidenceAlgebra.leftKLS`,
  `PaperLib.IncidenceAlgebra.IsRightKLS.unique`, `PaperLib.IncidenceAlgebra.IsLeftKLS.unique`,
  `PaperLib.IncidenceAlgebra.IsPKernel.isRightKLS_rightKLS`,
  `PaperLib.IncidenceAlgebra.IsPKernel.isLeftKLS_leftKLS`: recursive KLS constructors and Stanley's
  theorem.
- `PaperLib.IncidenceAlgebra.charTwoCounterexampleKernel`,
  `PaperLib.IncidenceAlgebra.isPKernel_charTwoCounterexampleKernel`,
  `PaperLib.IncidenceAlgebra.not_exists_isRightKLS_charTwoCounterexampleKernel`,
  `PaperLib.IncidenceAlgebra.not_exists_isLeftKLS_charTwoCounterexampleKernel`: characteristic-$2$
  sharpness.
- `PaperLib.IncidenceAlgebra.isGradePalindromic_zFunction`: grade-palindromicity of the
  $Z$-function.

## References

* Piotr Krylov, Askar Tuganbaev, *Incidence Coalgebras: Automorphisms and Derivations*,
  arXiv:2312.05504 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Polynomial PaperLib.Fin

namespace PaperLib.IncidenceAlgebra

open _root_.IncidenceAlgebra (zeta zeta_of_le coe_mk)

/-! ### Part 3: Stanley's Existence and Uniqueness Theorem and Characteristic-$2$ Sharpness -/

section KernelUnitriangular
variable {R α : Type*} [Semiring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]

/-- Any kernel $\kappa$ admitting a right KLS function is automatically unitriangular. -/
theorem IsRightKLS.isUnitriangular_kernel {κ f : IncidenceAlgebra R[X] α}
    (hf : IsRightKLS κ f) : IsUnitriangular κ := by
  refine isUnitriangular_iff.2 fun a ↦ ?_
  have ha := congrFun (DFunLike.congr_fun hf.gradeReflect_eq a) a
  rw [hf.isUnitriangular.gradeReflect.apply_self a, _root_.IncidenceAlgebra.mul_apply, Icc_self,
    sum_singleton, hf.isUnitriangular.apply_self a, one_mul] at ha
  exact ha.symm

/-- Any kernel $\kappa$ admitting a left KLS function is automatically unitriangular. -/
theorem IsLeftKLS.isUnitriangular_kernel {κ f : IncidenceAlgebra R[X] α}
    (hf : IsLeftKLS κ f) : IsUnitriangular κ := by
  refine isUnitriangular_iff.2 fun a ↦ ?_
  have ha := congrFun (DFunLike.congr_fun hf.gradeReflect_eq a) a
  rw [hf.isUnitriangular.gradeReflect.apply_self a, _root_.IncidenceAlgebra.mul_apply, Icc_self,
    sum_singleton, hf.isUnitriangular.apply_self a, mul_one] at ha
  exact ha.symm

end KernelUnitriangular

section NegLowerHalf
variable {R α : Type*} [Ring R] [PartialOrder α] [GradeOrder ℤ α]

private noncomputable def negLowerHalf (N : ℕ) (p : R[X]) : R[X] :=
  -∑ k ∈ (range N).filter (fun k ↦ 2 * k < N), Polynomial.C (p.coeff k) * Polynomial.X ^ k

private lemma negLowerHalf_zero (N : ℕ) : negLowerHalf N (0 : R[X]) = 0 := by simp [negLowerHalf]

private lemma coeff_negLowerHalf (N : ℕ) (p : R[X]) (m : ℕ) :
    (negLowerHalf N p).coeff m = if 2 * m < N then -p.coeff m else 0 := by
  rw [negLowerHalf, Polynomial.coeff_neg, Polynomial.finsetSum_coeff]
  by_cases hm : 2 * m < N
  · have hmem : m ∈ (range N).filter (fun k ↦ 2 * k < N) :=
      mem_filter.2 ⟨mem_range.2 (by omega), hm⟩
    rw [ite_eq_left hm, ← sum_erase_add _ _ hmem]
    have hzero : ∑ x ∈ ((range N).filter (fun k ↦ 2 * k < N)).erase m,
        (Polynomial.C (p.coeff x) * Polynomial.X ^ x).coeff m = 0 := by
      refine sum_eq_zero fun x hx ↦ ?_
      have hne : m ≠ x := (mem_erase.1 hx).1.symm
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hne]
    rw [hzero, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · rw [ite_eq_right hm]
    suffices ∑ x ∈ (range N).filter (fun k ↦ 2 * k < N),
        (Polynomial.C (p.coeff x) * Polynomial.X ^ x).coeff m = 0 by rw [this, neg_zero]
    refine sum_eq_zero fun x hx ↦ ?_
    have hlt : 2 * x < N := (mem_filter.1 hx).2
    have hne : m ≠ x := by omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hne]

private lemma natDegree_negLowerHalf_le (N : ℕ) (p : R[X]) :
    (negLowerHalf N p).natDegree ≤ N := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun m hm ↦ by rw [coeff_negLowerHalf, ite_eq_right (by omega)]

private lemma natDegree_and_reflect_sum_Icc_sub [LocallyFiniteOrder α] {a b : α}
    (s : Finset α) (hs : s ⊆ Icc a b)
    {f g : IncidenceAlgebra R[X] α} (hf : IsGradeBounded f) (hg : IsGradeBounded g) :
    (∑ z ∈ s, f a z * g z b).natDegree ≤ relRank a b ∧
      (∑ z ∈ s, f a z * g z b).reflect (relRank a b) =
        ∑ z ∈ s, gradeReflect f a z * gradeReflect g z b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons z t _ ih =>
    obtain ⟨haz, hzb⟩ := mem_Icc.1 (hs (mem_cons_self z t))
    obtain ⟨ih_deg, ih_ref⟩ := ih fun x hx ↦ hs (mem_cons.2 (.inr hx))
    refine ⟨?_, ?_⟩
    · rw [sum_cons]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ih_deg)
      exact Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add (hf.natDegree_le haz) (hg.natDegree_le hzb)).trans_eq
          (relRank_add_relRank haz hzb))
    · rw [sum_cons, Polynomial.reflect_add, ih_ref, sum_cons, ← relRank_add_relRank haz hzb,
        Polynomial.reflect_mul _ _ (hf.natDegree_le haz) (hg.natDegree_le hzb),
        gradeReflect_apply, gradeReflect_apply]

private lemma reflect_negLowerHalf_sub_self {N : ℕ} {p : R[X]}
    (hdeg : p.natDegree ≤ N) (hanti : p.reflect N = -p) (h2 : ∀ r : R, r + r = 0 → r = 0) :
    (negLowerHalf N p).reflect N - negLowerHalf N p = p := by
  ext k
  rw [Polynomial.coeff_sub, Polynomial.coeff_reflect]
  by_cases hkN : k ≤ N
  · rw [Polynomial.revAt_le hkN, coeff_negLowerHalf, coeff_negLowerHalf]
    have hanti_k : p.coeff (N - k) = -p.coeff k := by
      simpa [Polynomial.coeff_reflect, Polynomial.revAt_le hkN] using
        congrArg (fun q : R[X] ↦ q.coeff k) hanti
    rcases lt_trichotomy (2 * k) N with hlt | heq | hgt
    · rw [ite_eq_right (by omega), ite_eq_left hlt, zero_sub, neg_neg]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
      have hsub : N - k = k := by omega
      rw [hsub] at hanti_k
      exact (h2 (p.coeff k) (eq_neg_iff_add_eq_zero.1 hanti_k)).symm
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), sub_zero, hanti_k, neg_neg]
  · have hgt : N < k := Nat.lt_of_not_ge hkN
    rw [Polynomial.revAt_eq_self_of_lt hgt, sub_self,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt)]

private lemma eq_negLowerHalf_of_strictHalf {f : IncidenceAlgebra R[X] α}
    (hf : HasStrictHalfRankDegree f) {a b : α} (hab : a < b) {q : R[X]}
    (hq : q = gradeReflect f a b - f a b) : f a b = negLowerHalf (relRank a b) q := by
  ext k
  rw [coeff_negLowerHalf, hq]
  by_cases hk : 2 * k < relRank a b
  · have hrev : (gradeReflect f a b).coeff k = 0 := by
      rw [gradeReflect_apply, Polynomial.coeff_reflect, Polynomial.revAt_le (by omega)]
      exact hf.coeff_eq_zero hab (by omega)
    rw [ite_eq_left hk, Polynomial.coeff_sub, hrev, zero_sub, neg_neg]
  · rw [ite_eq_right hk]; exact hf.coeff_eq_zero hab (by omega)

end NegLowerHalf

section RecursiveKLS
variable {R α : Type*} [Ring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]
  [DecidableEq α]

private noncomputable def rightKLSFun (κ : IncidenceAlgebra R[X] α) (a : α) : α → R[X]
  | b =>
    if a = b then 1
    else negLowerHalf (relRank a b)
      (∑ z ∈ (Ico a b).attach,
        let h := mem_Ico.1 z.property
        have : #(Icc a z.val) < #(Icc a b) :=
          card_lt_card (Icc_ssubset_Icc_right (h.1.trans h.2.le) le_rfl h.2)
        rightKLSFun κ a z.val * κ z.val b)
termination_by b => #(Icc a b)

private lemma rightKLSFun_apply (κ : IncidenceAlgebra R[X] α) (a b : α) :
    rightKLSFun κ a b = if a = b then 1
      else negLowerHalf (relRank a b) (∑ z ∈
          (Ico a b).attach, rightKLSFun κ a z.val * κ z.val b) := by
  rw [rightKLSFun]

/-- Explicit recursive candidate for the right KLS function of $\kappa \in I(\alpha, R[X])$,
defined by $f_R(a, a) = 1$ and strict lower half-rank truncation of
$-\sum_{a \le z < b} f_R(a, z) \kappa(z, b)$ for $a \ne b$. -/
noncomputable def rightKLS (κ : IncidenceAlgebra R[X] α) : IncidenceAlgebra R[X] α where
  toFun := rightKLSFun κ
  eq_zero_of_not_le' a b hab := by
    rw [rightKLSFun_apply, ite_eq_right (by rintro rfl; exact hab le_rfl),
      Ico_eq_empty fun hlt ↦ hab hlt.le, attach_empty, sum_empty, negLowerHalf_zero]

private lemma rightKLS_eq_negLowerHalf (κ : IncidenceAlgebra R[X] α) (a b : α) :
    rightKLS κ a b =
      if a = b then 1 else negLowerHalf (relRank a b) (∑ z ∈ Ico a b, rightKLS κ a z * κ z b) := by
  change rightKLSFun κ a b =
    if a = b then 1 else negLowerHalf (relRank a b) (∑ z ∈ Ico a b, rightKLSFun κ a z * κ z b)
  rw [rightKLSFun_apply, sum_attach _ (fun z ↦ rightKLSFun κ a z * κ z b)]

/-- Entrywise recursive formula for `PaperLib.IncidenceAlgebra.rightKLS`. -/
lemma rightKLS_apply (κ : IncidenceAlgebra R[X] α) (a b : α) :
    rightKLS κ a b = if a = b then 1 else
      -∑ k ∈ (range (relRank a b)).filter (fun k ↦ 2 * k < relRank a b),
        Polynomial.C ((∑ z ∈ Ico a b, rightKLS κ a z * κ z b).coeff k) * Polynomial.X ^ k := by
  rw [rightKLS_eq_negLowerHalf, negLowerHalf]

/-- Function-level definitional formula for `PaperLib.IncidenceAlgebra.rightKLS`. -/
lemma rightKLS_def (κ : IncidenceAlgebra R[X] α) :
    ⇑(rightKLS κ) = fun a b ↦ if a = b then 1 else
      -∑ k ∈ (range (relRank a b)).filter (fun k ↦ 2 * k < relRank a b),
        Polynomial.C ((∑ z ∈ Ico a b, rightKLS κ a z * κ z b).coeff k) * Polynomial.X ^ k :=
  funext₂ (rightKLS_apply κ)

/-- Every diagonal entry of `PaperLib.IncidenceAlgebra.rightKLS` equals $1$. -/
@[simp, grind =]
lemma rightKLS_self (κ : IncidenceAlgebra R[X] α) (a : α) : rightKLS κ a a = 1 := by
  simp [rightKLS_apply]

/-- Off-diagonal recursive formula for `PaperLib.IncidenceAlgebra.rightKLS` when $a \ne b$. -/
lemma rightKLS_eq_of_ne (κ : IncidenceAlgebra R[X] α) {a b : α} (hab : a ≠ b) :
    rightKLS κ a b = -∑ k ∈ (range (relRank a b)).filter (fun k ↦ 2 * k < relRank a b),
      Polynomial.C ((∑ z ∈ Ico a b, rightKLS κ a z * κ z b).coeff k) * Polynomial.X ^ k := by
  rw [rightKLS_apply, ite_eq_right hab]

/-- Strict-order recursive formula for `PaperLib.IncidenceAlgebra.rightKLS` when $a < b$. -/
lemma rightKLS_eq_of_lt (κ : IncidenceAlgebra R[X] α) {a b : α} (hab : a < b) :
    rightKLS κ a b = -∑ k ∈ (range (relRank a b)).filter (fun k ↦ 2 * k < relRank a b),
      Polynomial.C ((∑ z ∈ Ico a b, rightKLS κ a z * κ z b).coeff k) * Polynomial.X ^ k :=
  rightKLS_eq_of_ne κ hab.ne

/-- Coefficient recursion for `PaperLib.IncidenceAlgebra.rightKLS` when $a \ne b$. -/
lemma coeff_rightKLS_of_ne (κ : IncidenceAlgebra R[X] α) {a b : α} (hab : a ≠ b) (k : ℕ) :
    (rightKLS κ a b).coeff k =
      if 2 * k < relRank a b then -(∑ z ∈ Ico a b, rightKLS κ a z * κ z b).coeff k else 0 := by
  rw [rightKLS_eq_negLowerHalf, ite_eq_right hab, coeff_negLowerHalf]

/-- Coefficient recursion for `PaperLib.IncidenceAlgebra.rightKLS` when $a < b$. -/
lemma coeff_rightKLS_of_lt (κ : IncidenceAlgebra R[X] α) {a b : α} (hab : a < b) (k : ℕ) :
    (rightKLS κ a b).coeff k =
      if 2 * k < relRank a b then -(∑ z ∈ Ico a b, rightKLS κ a z * κ z b).coeff k else 0 :=
  coeff_rightKLS_of_ne κ hab.ne k

/-- For any $\kappa \in I(\alpha, R[X])$, `rightKLS κ` is unitriangular. -/
lemma IsUnitriangular.rightKLS (κ : IncidenceAlgebra R[X] α) :
    IsUnitriangular (IncidenceAlgebra.rightKLS κ) :=
  isUnitriangular_iff.2 (rightKLS_self κ)

/-- For any $\kappa \in I(\alpha, R[X])$, `rightKLS κ` has strict half-rank degree. -/
lemma HasStrictHalfRankDegree.rightKLS (κ : IncidenceAlgebra R[X] α) :
    HasStrictHalfRankDegree (IncidenceAlgebra.rightKLS κ) :=
  hasStrictHalfRankDegree_iff.2 fun _ _ hab k hk ↦ by
    rw [coeff_rightKLS_of_lt κ hab k, ite_eq_right (by omega)]

/-- For any $\kappa \in I(\alpha, R[X])$, `rightKLS κ` is grade-bounded. -/
lemma IsGradeBounded.rightKLS (κ : IncidenceAlgebra R[X] α) :
    IsGradeBounded (IncidenceAlgebra.rightKLS κ) := by
  refine isGradeBounded_iff.2 fun a b hab ↦ ?_
  obtain rfl | hlt := hab.eq_or_lt
  · simp
  · rw [rightKLS_eq_negLowerHalf, ite_eq_right hlt.ne]; exact natDegree_negLowerHalf_le _ _

private noncomputable def leftKLSFun (κ : IncidenceAlgebra R[X] α) (b : α) : α → R[X]
  | a =>
    if a = b then 1
    else negLowerHalf (relRank a b)
      (∑ z ∈ (Ioc a b).attach,
        let h := mem_Ioc.1 z.property
        have : #(Icc z.val b) < #(Icc a b) :=
          card_lt_card (Icc_ssubset_Icc_left (h.1.le.trans h.2) h.1 le_rfl)
        κ a z.val * leftKLSFun κ b z.val)
termination_by a => #(Icc a b)

private lemma leftKLSFun_apply (κ : IncidenceAlgebra R[X] α) (a b : α) :
    leftKLSFun κ b a = if a = b then 1
      else negLowerHalf (relRank a b) (∑ z ∈
          (Ioc a b).attach, κ a z.val * leftKLSFun κ b z.val) := by
  rw [leftKLSFun]

/-- Explicit recursive candidate for the left KLS function of $\kappa \in I(\alpha, R[X])$,
defined by $f_L(a, a) = 1$ and strict lower half-rank truncation of
$-\sum_{a < z \le b} \kappa(a, z) f_L(z, b)$ for $a \ne b$. -/
noncomputable def leftKLS (κ : IncidenceAlgebra R[X] α) : IncidenceAlgebra R[X] α where
  toFun a b := leftKLSFun κ b a
  eq_zero_of_not_le' a b hab := by
    rw [leftKLSFun_apply, ite_eq_right (by rintro rfl; exact hab le_rfl),
      Ioc_eq_empty fun hlt ↦ hab hlt.le, attach_empty, sum_empty, negLowerHalf_zero]

private lemma leftKLS_eq_negLowerHalf (κ : IncidenceAlgebra R[X] α) (a b : α) :
    leftKLS κ a b =
      if a = b then 1 else negLowerHalf (relRank a b) (∑ z ∈ Ioc a b, κ a z * leftKLS κ z b) := by
  change leftKLSFun κ b a =
    if a = b then 1 else negLowerHalf (relRank a b) (∑ z ∈ Ioc a b, κ a z * leftKLSFun κ b z)
  rw [leftKLSFun_apply, sum_attach _ (fun z ↦ κ a z * leftKLSFun κ b z)]

/-- Entrywise recursive formula for `PaperLib.IncidenceAlgebra.leftKLS`. -/
lemma leftKLS_apply (κ : IncidenceAlgebra R[X] α) (a b : α) :
    leftKLS κ a b = if a = b then 1 else
      -∑ k ∈ (range (relRank a b)).filter (fun k ↦ 2 * k < relRank a b),
        Polynomial.C ((∑ z ∈ Ioc a b, κ a z * leftKLS κ z b).coeff k) * Polynomial.X ^ k := by
  rw [leftKLS_eq_negLowerHalf, negLowerHalf]

/-- Function-level definitional formula for `PaperLib.IncidenceAlgebra.leftKLS`. -/
lemma leftKLS_def (κ : IncidenceAlgebra R[X] α) :
    ⇑(leftKLS κ) = fun a b ↦ if a = b then 1 else
      -∑ k ∈ (range (relRank a b)).filter (fun k ↦ 2 * k < relRank a b),
        Polynomial.C ((∑ z ∈ Ioc a b, κ a z * leftKLS κ z b).coeff k) * Polynomial.X ^ k :=
  funext₂ (leftKLS_apply κ)

/-- Every diagonal entry of `PaperLib.IncidenceAlgebra.leftKLS` equals $1$. -/
@[simp, grind =]
lemma leftKLS_self (κ : IncidenceAlgebra R[X] α) (a : α) : leftKLS κ a a = 1 := by
  simp [leftKLS_apply]

/-- Off-diagonal recursive formula for `PaperLib.IncidenceAlgebra.leftKLS` when $a \ne b$. -/
lemma leftKLS_eq_of_ne (κ : IncidenceAlgebra R[X] α) {a b : α} (hab : a ≠ b) :
    leftKLS κ a b = -∑ k ∈ (range (relRank a b)).filter (fun k ↦ 2 * k < relRank a b),
      Polynomial.C ((∑ z ∈ Ioc a b, κ a z * leftKLS κ z b).coeff k) * Polynomial.X ^ k := by
  rw [leftKLS_apply, ite_eq_right hab]

/-- Strict-order recursive formula for `PaperLib.IncidenceAlgebra.leftKLS` when $a < b$. -/
lemma leftKLS_eq_of_lt (κ : IncidenceAlgebra R[X] α) {a b : α} (hab : a < b) :
    leftKLS κ a b = -∑ k ∈ (range (relRank a b)).filter (fun k ↦ 2 * k < relRank a b),
      Polynomial.C ((∑ z ∈ Ioc a b, κ a z * leftKLS κ z b).coeff k) * Polynomial.X ^ k :=
  leftKLS_eq_of_ne κ hab.ne

/-- Coefficient recursion for `PaperLib.IncidenceAlgebra.leftKLS` when $a \ne b$. -/
lemma coeff_leftKLS_of_ne (κ : IncidenceAlgebra R[X] α) {a b : α} (hab : a ≠ b) (k : ℕ) :
    (leftKLS κ a b).coeff k =
      if 2 * k < relRank a b then -(∑ z ∈ Ioc a b, κ a z * leftKLS κ z b).coeff k else 0 := by
  rw [leftKLS_eq_negLowerHalf, ite_eq_right hab, coeff_negLowerHalf]

/-- Coefficient recursion for `PaperLib.IncidenceAlgebra.leftKLS` when $a < b$. -/
lemma coeff_leftKLS_of_lt (κ : IncidenceAlgebra R[X] α) {a b : α} (hab : a < b) (k : ℕ) :
    (leftKLS κ a b).coeff k =
      if 2 * k < relRank a b then -(∑ z ∈ Ioc a b, κ a z * leftKLS κ z b).coeff k else 0 :=
  coeff_leftKLS_of_ne κ hab.ne k

/-- For any $\kappa \in I(\alpha, R[X])$, `leftKLS κ` is unitriangular. -/
lemma IsUnitriangular.leftKLS (κ : IncidenceAlgebra R[X] α) :
    IsUnitriangular (IncidenceAlgebra.leftKLS κ) :=
  isUnitriangular_iff.2 (leftKLS_self κ)

/-- For any $\kappa \in I(\alpha, R[X])$, `leftKLS κ` has strict half-rank degree. -/
lemma HasStrictHalfRankDegree.leftKLS (κ : IncidenceAlgebra R[X] α) :
    HasStrictHalfRankDegree (IncidenceAlgebra.leftKLS κ) :=
  hasStrictHalfRankDegree_iff.2 fun _ _ hab k hk ↦ by
    rw [coeff_leftKLS_of_lt κ hab k, ite_eq_right (by omega)]

/-- For any $\kappa \in I(\alpha, R[X])$, `leftKLS κ` is grade-bounded. -/
lemma IsGradeBounded.leftKLS (κ : IncidenceAlgebra R[X] α) :
    IsGradeBounded (IncidenceAlgebra.leftKLS κ) := by
  refine isGradeBounded_iff.2 fun a b hab ↦ ?_
  obtain rfl | hlt := hab.eq_or_lt
  · simp
  · rw [leftKLS_eq_negLowerHalf, ite_eq_right hlt.ne]; exact natDegree_negLowerHalf_le _ _

/-- Every right KLS function $f$ of $\kappa$ over any ring $R$ coincides with `rightKLS κ`. -/
theorem IsRightKLS.eq_rightKLS {κ f : IncidenceAlgebra R[X] α} (hf : IsRightKLS κ f) :
    f = rightKLS κ := by
  have hκ_uni : IsUnitriangular κ := hf.isUnitriangular_kernel
  refine _root_.IncidenceAlgebra.ext fun a b hab ↦ ?_
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    obtain rfl | hne := eq_or_ne a b
    · rw [hf.isUnitriangular.apply_self a, rightKLS_self]
    · rw [rightKLS_eq_negLowerHalf, ite_eq_right hne]
      refine eq_negLowerHalf_of_strictHalf hf.hasStrictHalfRankDegree (hab.lt_of_ne hne) ?_
      have href := congrFun (DFunLike.congr_fun hf.gradeReflect_eq a) b
      rw [_root_.IncidenceAlgebra.mul_apply, Icc_eq_cons_Ico hab, sum_cons, hκ_uni.apply_self b,
        mul_one] at href
      have hcongr : ∑ z ∈ Ico a b, f a z * κ z b = ∑ z ∈ Ico a b, rightKLS κ a z * κ z b :=
        sum_congr rfl fun z hz ↦ by
          obtain ⟨haz, hzb⟩ := mem_Ico.1 hz
          rw [ih #(Icc a z) (hn ▸ card_lt_card (Icc_ssubset_Icc_right hab le_rfl hzb)) z haz rfl]
      rw [← hcongr, href, add_sub_cancel_left]

/-- Every left KLS function $f$ of $\kappa$ over any ring $R$ coincides with `leftKLS κ`. -/
theorem IsLeftKLS.eq_leftKLS {κ f : IncidenceAlgebra R[X] α} (hf : IsLeftKLS κ f) :
    f = leftKLS κ := by
  have hκ_uni : IsUnitriangular κ := hf.isUnitriangular_kernel
  refine _root_.IncidenceAlgebra.ext fun a b hab ↦ ?_
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    obtain rfl | hne := eq_or_ne a b
    · rw [hf.isUnitriangular.apply_self a, leftKLS_self]
    · rw [leftKLS_eq_negLowerHalf, ite_eq_right hne]
      refine eq_negLowerHalf_of_strictHalf hf.hasStrictHalfRankDegree (hab.lt_of_ne hne) ?_
      have href := congrFun (DFunLike.congr_fun hf.gradeReflect_eq a) b
      rw [_root_.IncidenceAlgebra.mul_apply, Icc_eq_cons_Ioc hab, sum_cons, hκ_uni.apply_self a,
        one_mul] at href
      have hcongr : ∑ z ∈ Ioc a b, κ a z * f z b = ∑ z ∈ Ioc a b, κ a z * leftKLS κ z b :=
        sum_congr rfl fun z hz ↦ by
          obtain ⟨haz, hzb⟩ := mem_Ioc.1 hz
          rw [ih #(Icc z b) (hn ▸ card_lt_card (Icc_ssubset_Icc_left hab haz le_rfl)) z hzb rfl]
      rw [← hcongr, href, add_sub_cancel_left]

/-- Applying `rightKLS` to $\chi_{\mathrm{char}}$ recovers $\zeta$ over any ring $R$. -/
@[simp]
theorem rightKLS_charKernel_eq_zeta [DecidableLE α] :
    rightKLS (charKernel R α) = zeta R[X] := isRightKLS_zeta_charKernel.eq_rightKLS.symm

end RecursiveKLS

section KLSUniqueness
variable {R α : Type*} [Ring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]

/-- *Stanley's Uniqueness Theorem (right KLS)*: over any associative unital ring $R$ and for any
kernel $\kappa \in I(\alpha, R[X])$, there is at most one right KLS function of $\kappa$. -/
theorem IsRightKLS.unique {κ f g : IncidenceAlgebra R[X] α}
    (hf : IsRightKLS κ f) (hg : IsRightKLS κ g) : f = g := by
  classical exact hf.eq_rightKLS.trans hg.eq_rightKLS.symm

/-- *Stanley's Uniqueness Theorem (left KLS)*: over any associative unital ring $R$ and for any
kernel $\kappa \in I(\alpha, R[X])$, there is at most one left KLS function of $\kappa$. -/
theorem IsLeftKLS.unique {κ f g : IncidenceAlgebra R[X] α}
    (hf : IsLeftKLS κ f) (hg : IsLeftKLS κ g) : f = g := by
  classical exact hf.eq_leftKLS.trans hg.eq_leftKLS.symm

end KLSUniqueness

section KLSExistence
variable {R α : Type*} [Ring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]
  [DecidableEq α]

/-- *Stanley's Existence Theorem (right KLS)*: if $R$ has no $2$-torsion
($\forall r \in R,\; r + r = 0 \implies r = 0$), then for every $P$-kernel
$\kappa \in I(\alpha, R[X])$, `rightKLS κ` is a right KLS function of $\kappa$. -/
theorem IsPKernel.isRightKLS_rightKLS {κ : IncidenceAlgebra R[X] α}
    (hκ : IsPKernel κ) (h2 : ∀ r : R, r + r = 0 → r = 0) : IsRightKLS κ (rightKLS κ) := by
  refine isRightKLS_iff.2 ⟨IsGradeBounded.rightKLS κ, IsUnitriangular.rightKLS κ,
    HasStrictHalfRankDegree.rightKLS κ, _root_.IncidenceAlgebra.ext fun a b hab ↦ ?_⟩
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    obtain rfl | hne := eq_or_ne a b
    · rw [(IsUnitriangular.rightKLS κ).gradeReflect.apply_self a,
        ((IsUnitriangular.rightKLS κ).mul hκ.isUnitriangular).apply_self a]
    · set S : R[X] := ∑ z ∈ Ico a b, rightKLS κ a z * κ z b
      obtain ⟨hS_deg, hS_ref⟩ := natDegree_and_reflect_sum_Icc_sub (Ico a b) Ico_subset_Icc_self
        (IsGradeBounded.rightKLS κ) hκ.isGradeBounded
      have hS_anti : S.reflect (relRank a b) = -S := by
        calc
          S.reflect (relRank a b)
            = ∑ z ∈ Ico a b,
                IncidenceAlgebra.gradeReflect (rightKLS κ) a z *
                  IncidenceAlgebra.gradeReflect κ z b := hS_ref
          _ = ∑ z ∈ Ico a b,
                ∑ u ∈ Icc a z, rightKLS κ a u * (κ u z * IncidenceAlgebra.gradeReflect κ z b) :=
              sum_congr rfl fun z hz ↦ by
                obtain ⟨haz, hzb⟩ := mem_Ico.1 hz
                rw [ih #(Icc a z) (hn ▸ card_lt_card (Icc_ssubset_Icc_right hab le_rfl hzb))
                  z haz rfl, _root_.IncidenceAlgebra.mul_apply, sum_mul]
                exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
          _ = ∑ u ∈ Ico a b,
                ∑ z ∈ Ico u b, rightKLS κ a u * (κ u z * IncidenceAlgebra.gradeReflect κ z b) := by
              rw [sum_sigma' (Ico a b) fun z ↦ Icc a z, sum_sigma' (Ico a b) fun u ↦ Ico u b]
              apply sum_nbij' (fun ⟨z, u⟩ ↦ ⟨u, z⟩) (fun ⟨u, z⟩ ↦ ⟨z, u⟩)
              · rintro ⟨z, u⟩ hzu
                obtain ⟨⟨_, hzb⟩, hau, huz⟩ := (mem_sigma.1 hzu).imp mem_Ico.1 mem_Icc.1
                exact mem_sigma.2 ⟨mem_Ico.2 ⟨hau, huz.trans_lt hzb⟩, mem_Ico.2 ⟨huz, hzb⟩⟩
              · rintro ⟨u, z⟩ huz
                obtain ⟨⟨hau, _⟩, huz', hzb⟩ := (mem_sigma.1 huz).imp mem_Ico.1 mem_Ico.1
                exact mem_sigma.2 ⟨mem_Ico.2 ⟨hau.trans huz', hzb⟩, mem_Icc.2 ⟨hau, huz'⟩⟩
              · rintro ⟨_, _⟩ _; rfl
              · rintro ⟨_, _⟩ _; rfl
              · rintro ⟨_, _⟩ _; rfl
          _ = ∑ u ∈ Ico a b, rightKLS κ a u * (-κ u b) :=
              sum_congr rfl fun u hu ↦ by
                rw [← mul_sum]
                obtain ⟨_, hub⟩ := mem_Ico.1 hu
                have hprod := congrFun (DFunLike.congr_fun hκ.mul_gradeReflect_self u) b
                rw [_root_.IncidenceAlgebra.mul_apply, Icc_eq_cons_Ico hub.le, sum_cons,
                  hκ.isUnitriangular.gradeReflect.apply_self b, mul_one,
                  _root_.IncidenceAlgebra.one_apply, ite_eq_right hub.ne, add_comm] at hprod
                rw [add_eq_zero_iff_eq_neg.1 hprod]
          _ = -S := by simp [S, mul_neg, sum_neg_distrib]
      have htrunc : (rightKLS κ a b).reflect (relRank a b) - rightKLS κ a b = S := by
        rw [rightKLS_eq_negLowerHalf, ite_eq_right hne]
        exact reflect_negLowerHalf_sub_self hS_deg hS_anti h2
      rw [gradeReflect_apply, sub_eq_iff_eq_add.1 htrunc, _root_.IncidenceAlgebra.mul_apply,
        Icc_eq_cons_Ico hab, sum_cons, hκ.isUnitriangular.apply_self b, mul_one, add_comm]

/-- *Stanley's Existence Theorem (left KLS)*: if $R$ has no $2$-torsion
($\forall r \in R,\; r + r = 0 \implies r = 0$), then for every $P$-kernel
$\kappa \in I(\alpha, R[X])$, `leftKLS κ` is a left KLS function of $\kappa$. -/
theorem IsPKernel.isLeftKLS_leftKLS {κ : IncidenceAlgebra R[X] α}
    (hκ : IsPKernel κ) (h2 : ∀ r : R, r + r = 0 → r = 0) : IsLeftKLS κ (leftKLS κ) := by
  refine isLeftKLS_iff.2 ⟨IsGradeBounded.leftKLS κ, IsUnitriangular.leftKLS κ,
    HasStrictHalfRankDegree.leftKLS κ, _root_.IncidenceAlgebra.ext fun a b hab ↦ ?_⟩
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    obtain rfl | hne := eq_or_ne a b
    · rw [(IsUnitriangular.leftKLS κ).gradeReflect.apply_self a,
        (hκ.isUnitriangular.mul (IsUnitriangular.leftKLS κ)).apply_self a]
    · set T : R[X] := ∑ z ∈ Ioc a b, κ a z * leftKLS κ z b
      obtain ⟨hT_deg, hT_ref⟩ := natDegree_and_reflect_sum_Icc_sub (Ioc a b) Ioc_subset_Icc_self
        hκ.isGradeBounded (IsGradeBounded.leftKLS κ)
      have hT_anti : T.reflect (relRank a b) = -T := by
        calc
          T.reflect (relRank a b)
            = ∑ z ∈ Ioc a b,
                IncidenceAlgebra.gradeReflect κ a z *
                  IncidenceAlgebra.gradeReflect (leftKLS κ) z b := hT_ref
          _ = ∑ z ∈ Ioc a b,
                ∑ v ∈ Icc z b, (IncidenceAlgebra.gradeReflect κ a z * κ z v) * leftKLS κ v b :=
              sum_congr rfl fun z hz ↦ by
                obtain ⟨haz, hzb⟩ := mem_Ioc.1 hz
                rw [ih #(Icc z b) (hn ▸ card_lt_card (Icc_ssubset_Icc_left hab haz le_rfl))
                  z hzb rfl, _root_.IncidenceAlgebra.mul_apply, mul_sum]
                exact sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
          _ = ∑ v ∈ Ioc a b,
                ∑ z ∈ Ioc a v, (IncidenceAlgebra.gradeReflect κ a z * κ z v) * leftKLS κ v b := by
              rw [sum_sigma' (Ioc a b) fun z ↦ Icc z b, sum_sigma' (Ioc a b) fun v ↦ Ioc a v]
              apply sum_nbij' (fun ⟨z, v⟩ ↦ ⟨v, z⟩) (fun ⟨v, z⟩ ↦ ⟨z, v⟩)
              · rintro ⟨z, v⟩ hzv
                obtain ⟨⟨haz, _⟩, hzv', hvb⟩ := (mem_sigma.1 hzv).imp mem_Ioc.1 mem_Icc.1
                exact mem_sigma.2 ⟨mem_Ioc.2 ⟨haz.trans_le hzv', hvb⟩, mem_Ioc.2 ⟨haz, hzv'⟩⟩
              · rintro ⟨v, z⟩ hvz
                obtain ⟨⟨_, hvb⟩, haz, hzv⟩ := (mem_sigma.1 hvz).imp mem_Ioc.1 mem_Ioc.1
                exact mem_sigma.2 ⟨mem_Ioc.2 ⟨haz, hzv.trans hvb⟩, mem_Icc.2 ⟨hzv, hvb⟩⟩
              · rintro ⟨_, _⟩ _; rfl
              · rintro ⟨_, _⟩ _; rfl
              · rintro ⟨_, _⟩ _; rfl
          _ = ∑ v ∈ Ioc a b, (-κ a v) * leftKLS κ v b :=
              sum_congr rfl fun v hv ↦ by
                rw [← sum_mul]
                obtain ⟨hav, _⟩ := mem_Ioc.1 hv
                have hprod := congrFun (DFunLike.congr_fun hκ.gradeReflect_mul_self a) v
                rw [_root_.IncidenceAlgebra.mul_apply, Icc_eq_cons_Ioc hav.le, sum_cons,
                  hκ.isUnitriangular.gradeReflect.apply_self a, one_mul,
                  _root_.IncidenceAlgebra.one_apply, ite_eq_right hav.ne, add_comm] at hprod
                rw [add_eq_zero_iff_eq_neg.1 hprod]
          _ = -T := by simp [T, neg_mul, sum_neg_distrib]
      have htrunc : (leftKLS κ a b).reflect (relRank a b) - leftKLS κ a b = T := by
        rw [leftKLS_eq_negLowerHalf, ite_eq_right hne]
        exact reflect_negLowerHalf_sub_self hT_deg hT_anti h2
      rw [gradeReflect_apply, sub_eq_iff_eq_add.1 htrunc, _root_.IncidenceAlgebra.mul_apply,
        Icc_eq_cons_Ioc hab, sum_cons, hκ.isUnitriangular.apply_self a, one_mul, add_comm]

/-- Over a $2$-torsion-free ring $R$, every $P$-kernel $\kappa \in I(\alpha, R[X])$ admits a unique
right KLS function. -/
theorem IsPKernel.existsUnique_isRightKLS {κ : IncidenceAlgebra R[X] α}
    (hκ : IsPKernel κ) (h2 : ∀ r : R, r + r = 0 → r = 0) : ∃! f, IsRightKLS κ f :=
  ⟨rightKLS κ, hκ.isRightKLS_rightKLS h2, fun _ hf ↦ hf.eq_rightKLS⟩

/-- Over a $2$-torsion-free ring $R$, every $P$-kernel $\kappa \in I(\alpha, R[X])$ admits a unique
left KLS function. -/
theorem IsPKernel.existsUnique_isLeftKLS {κ : IncidenceAlgebra R[X] α}
    (hκ : IsPKernel κ) (h2 : ∀ r : R, r + r = 0 → r = 0) : ∃! f, IsLeftKLS κ f :=
  ⟨leftKLS κ, hκ.isLeftKLS_leftKLS h2, fun _ hf ↦ hf.eq_leftKLS⟩

private lemma eq_zero_of_add_self_eq_zero [IsAddTorsionFree R] (r : R) (hr : r + r = 0) : r = 0 :=
  eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0) (AddCommute.zero_right r)
    (by rw [two_nsmul, hr, smul_zero])

/-- Specialization of `IsPKernel.isRightKLS_rightKLS` to `[IsAddTorsionFree R]`. -/
theorem IsPKernel.isRightKLS_rightKLS_of_torsionFree [IsAddTorsionFree R]
    {κ : IncidenceAlgebra R[X] α} (hκ : IsPKernel κ) : IsRightKLS κ (rightKLS κ) :=
  hκ.isRightKLS_rightKLS eq_zero_of_add_self_eq_zero

/-- Specialization of `IsPKernel.isLeftKLS_leftKLS` to `[IsAddTorsionFree R]`. -/
theorem IsPKernel.isLeftKLS_leftKLS_of_torsionFree [IsAddTorsionFree R]
    {κ : IncidenceAlgebra R[X] α} (hκ : IsPKernel κ) : IsLeftKLS κ (leftKLS κ) :=
  hκ.isLeftKLS_leftKLS eq_zero_of_add_self_eq_zero

/-- Specialization of `IsPKernel.existsUnique_isRightKLS` to `[IsAddTorsionFree R]`. -/
theorem IsPKernel.existsUnique_isRightKLS_of_torsionFree [IsAddTorsionFree R]
    {κ : IncidenceAlgebra R[X] α} (hκ : IsPKernel κ) : ∃! f, IsRightKLS κ f :=
  hκ.existsUnique_isRightKLS eq_zero_of_add_self_eq_zero

/-- Specialization of `IsPKernel.existsUnique_isLeftKLS` to `[IsAddTorsionFree R]`. -/
theorem IsPKernel.existsUnique_isLeftKLS_of_torsionFree [IsAddTorsionFree R]
    {κ : IncidenceAlgebra R[X] α} (hκ : IsPKernel κ) : ∃! f, IsLeftKLS κ f :=
  hκ.existsUnique_isLeftKLS eq_zero_of_add_self_eq_zero

end KLSExistence

section CharTwoCounterexample

/-- Characteristic-$2$ counterexample $P$-kernel on the $3$-element chain $\mathrm{Fin}\, 3$ over
$\mathbb{F}_2[X]$, with diagonal entries $1$, entry $X$ at $(0, 2)$, and $0$ elsewhere. -/
noncomputable def charTwoCounterexampleKernel : IncidenceAlgebra (ZMod 2)[X] (Fin 3) where
  toFun i j := if i = j then 1 else if i = 0 ∧ j = 2 then Polynomial.X else 0
  eq_zero_of_not_le' i j hij := by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => simp at hij ⊢

/-- Function-level definitional formula for
`PaperLib.IncidenceAlgebra.charTwoCounterexampleKernel`. -/
lemma charTwoCounterexampleKernel_def :
    ⇑charTwoCounterexampleKernel = fun i j : Fin 3 ↦
      if i = j then (1 : (ZMod 2)[X]) else if i = 0 ∧ j = 2 then Polynomial.X else 0 := by
  ext i j; rw [charTwoCounterexampleKernel, coe_mk]

/-- Entrywise evaluation formula for `PaperLib.IncidenceAlgebra.charTwoCounterexampleKernel`. -/
@[simp, grind =]
lemma charTwoCounterexampleKernel_apply (i j : Fin 3) :
    charTwoCounterexampleKernel i j =
      if i = j then 1 else if i = 0 ∧ j = 2 then Polynomial.X else 0 := by
  rw [charTwoCounterexampleKernel, coe_mk]

private lemma add_self_X_charTwo : ((Polynomial.X : (ZMod 2)[X]) + Polynomial.X) = 0 := by
  ext k; rw [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_X]; split_ifs <;> decide

private lemma icc_zero_two_fin3 : Icc (0 : Fin 3) 2 = {0, 1, 2} := by decide

private lemma icc_zero_one_fin3 : Icc (0 : Fin 3) 1 = {0, 1} := by decide

private lemma icc_one_two_fin3 : Icc (1 : Fin 3) 2 = {1, 2} := by decide

/-- `PaperLib.IncidenceAlgebra.charTwoCounterexampleKernel` is a $P$-kernel on $\mathrm{Fin}\, 3$
over $\mathbb{F}_2[X]$. -/
theorem isPKernel_charTwoCounterexampleKernel : IsPKernel charTwoCounterexampleKernel := by
  refine isPKernel_iff.2
    ⟨isGradeBounded_iff.2 fun i j hij ↦ ?_, isUnitriangular_iff.2 fun i ↦ by simp, ?_⟩
  · match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => simp at hij ⊢
    | ⟨0, _⟩, ⟨2, _⟩ =>
      simpa [charTwoCounterexampleKernel_apply] using
        (Polynomial.natDegree_X_le (R := ZMod 2)).trans (by decide : 1 ≤ 2)
  · have href : gradeReflect charTwoCounterexampleKernel = charTwoCounterexampleKernel := by
      refine _root_.IncidenceAlgebra.ext fun i j hij ↦ ?_
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩
      | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => simp
      | ⟨0, _⟩, ⟨2, _⟩ =>
        change gradeReflect charTwoCounterexampleKernel 0 2 = charTwoCounterexampleKernel 0 2
        have hrk : relRank (0 : Fin 3) 2 = 2 := by simp
        rw [gradeReflect_apply, hrk, charTwoCounterexampleKernel_apply]
        simpa using (Polynomial.reflect_monomial 2 1 (R := ZMod 2))
      | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => simp at hij
    rw [href]
    refine _root_.IncidenceAlgebra.ext fun i j hij ↦ ?_
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      change (charTwoCounterexampleKernel * charTwoCounterexampleKernel) 0 0 =
        (1 : IncidenceAlgebra (ZMod 2)[X] (Fin 3)) 0 0
      simp [_root_.IncidenceAlgebra.mul_apply]
    | ⟨1, _⟩, ⟨1, _⟩ =>
      change (charTwoCounterexampleKernel * charTwoCounterexampleKernel) 1 1 =
        (1 : IncidenceAlgebra (ZMod 2)[X] (Fin 3)) 1 1
      simp [_root_.IncidenceAlgebra.mul_apply]
    | ⟨2, _⟩, ⟨2, _⟩ =>
      change (charTwoCounterexampleKernel * charTwoCounterexampleKernel) 2 2 =
        (1 : IncidenceAlgebra (ZMod 2)[X] (Fin 3)) 2 2
      simp [_root_.IncidenceAlgebra.mul_apply]
    | ⟨0, _⟩, ⟨1, _⟩ =>
      change (charTwoCounterexampleKernel * charTwoCounterexampleKernel) 0 1 =
        (1 : IncidenceAlgebra (ZMod 2)[X] (Fin 3)) 0 1
      rw [_root_.IncidenceAlgebra.mul_apply, icc_zero_one_fin3]; simp
    | ⟨1, _⟩, ⟨2, _⟩ =>
      change (charTwoCounterexampleKernel * charTwoCounterexampleKernel) 1 2 =
        (1 : IncidenceAlgebra (ZMod 2)[X] (Fin 3)) 1 2
      rw [_root_.IncidenceAlgebra.mul_apply, icc_one_two_fin3]; simp
    | ⟨0, _⟩, ⟨2, _⟩ =>
      change (charTwoCounterexampleKernel * charTwoCounterexampleKernel) 0 2 =
        (1 : IncidenceAlgebra (ZMod 2)[X] (Fin 3)) 0 2
      rw [_root_.IncidenceAlgebra.mul_apply, icc_zero_two_fin3]; simp [add_self_X_charTwo]
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => simp at hij

/-- `PaperLib.IncidenceAlgebra.charTwoCounterexampleKernel` admits no right KLS function over
$\mathbb{F}_2[X]$. -/
theorem not_exists_isRightKLS_charTwoCounterexampleKernel :
    ¬ ∃ f, IsRightKLS charTwoCounterexampleKernel f := by
  rintro ⟨f, hf⟩
  have h02 := congrFun (DFunLike.congr_fun hf.gradeReflect_eq 0) 2
  have hc1 : (f 0 2).coeff 1 = 0 :=
    hf.hasStrictHalfRankDegree.coeff_eq_zero (by decide : (0 : Fin 3) < 2) (by simp)
  have hlhs : (gradeReflect f 0 2).coeff 1 = 0 := by
    have hrk : relRank (0 : Fin 3) 2 = 2 := by simp
    rw [gradeReflect_apply, Polynomial.coeff_reflect, hrk,
      Polynomial.revAt_le (by decide : 1 ≤ 2), hc1]
  have hrhs : ((f * charTwoCounterexampleKernel) 0 2).coeff 1 = 1 := by
    rw [_root_.IncidenceAlgebra.mul_apply, icc_zero_two_fin3]
    have hsum : ∑ x ∈ ({0, 1, 2} : Finset (Fin 3)), f 0 x * charTwoCounterexampleKernel x 2 =
        Polynomial.X + f 0 2 := by simp [hf.isUnitriangular.apply_self 0]
    rw [hsum, Polynomial.coeff_add, Polynomial.coeff_X_one, hc1, add_zero]
  rw [h02, hrhs] at hlhs
  exact (by decide : (1 : ZMod 2) ≠ 0) hlhs

/-- `PaperLib.IncidenceAlgebra.charTwoCounterexampleKernel` admits no left KLS function over
$\mathbb{F}_2[X]$. -/
theorem not_exists_isLeftKLS_charTwoCounterexampleKernel :
    ¬ ∃ f, IsLeftKLS charTwoCounterexampleKernel f := by
  rintro ⟨f, hf⟩
  have h02 := congrFun (DFunLike.congr_fun hf.gradeReflect_eq 0) 2
  have hc1 : (f 0 2).coeff 1 = 0 :=
    hf.hasStrictHalfRankDegree.coeff_eq_zero (by decide : (0 : Fin 3) < 2) (by simp)
  have hlhs : (gradeReflect f 0 2).coeff 1 = 0 := by
    have hrk : relRank (0 : Fin 3) 2 = 2 := by simp
    rw [gradeReflect_apply, Polynomial.coeff_reflect, hrk,
      Polynomial.revAt_le (by decide : 1 ≤ 2), hc1]
  have hrhs : ((charTwoCounterexampleKernel * f) 0 2).coeff 1 = 1 := by
    rw [_root_.IncidenceAlgebra.mul_apply, icc_zero_two_fin3]
    have hsum : ∑ x ∈ ({0, 1, 2} : Finset (Fin 3)), charTwoCounterexampleKernel 0 x * f x 2 =
        f 0 2 + Polynomial.X := by simp [hf.isUnitriangular.apply_self 2]
    rw [hsum, Polynomial.coeff_add, hc1, zero_add, Polynomial.coeff_X_one]
  rw [h02, hrhs] at hlhs
  exact (by decide : (1 : ZMod 2) ≠ 0) hlhs

end CharTwoCounterexample

/-! ### Part 4: Palindromicity of the $Z$-Function and Separation Witnesses -/

section ZFunctionPalindromicity
variable {R α : Type*} [Semiring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]

/-- If $f_R$ and $f_L$ are grade-bounded, then $Z(f_R, f_L)$ is grade-bounded. -/
lemma IsGradeBounded.zFunction {fR fL : IncidenceAlgebra R[X] α}
    (hfR : IsGradeBounded fR) (hfL : IsGradeBounded fL) :
    IsGradeBounded (IncidenceAlgebra.zFunction fR fL) := by
  rw [zFunction_def]; exact hfR.gradeReflect.mul hfL

/-- If $f_R$ and $f_L$ are unitriangular, then $Z(f_R, f_L)$ is unitriangular. -/
lemma IsUnitriangular.zFunction {fR fL : IncidenceAlgebra R[X] α}
    (hfR : IsUnitriangular fR) (hfL : IsUnitriangular fL) :
    IsUnitriangular (IncidenceAlgebra.zFunction fR fL) := by
  rw [zFunction_def]; exact hfR.gradeReflect.mul hfL

/-- For any right KLS function $f_R$ of $\kappa$ and any $f_L \in I(\alpha, R[X])$,
$Z(f_R, f_L) = f_R * \kappa * f_L$. -/
theorem zFunction_eq_mul_mul {κ fR : IncidenceAlgebra R[X] α}
    (hfR : IsRightKLS κ fR) (fL : IncidenceAlgebra R[X] α) : zFunction fR fL = fR * κ * fL := by
  rw [zFunction_def, hfR.gradeReflect_eq]

/-- Three-term factorization $Z(f_R, f_L) = f_R * f_L^{\mathrm{ref}}$ when $f_R$ is a right KLS
function of $\kappa$ and $f_L$ is a left KLS function of $\kappa$. -/
theorem zFunction_eq_mul_gradeReflect {κ fR fL : IncidenceAlgebra R[X] α}
    (hfR : IsRightKLS κ fR) (hfL : IsLeftKLS κ fL) :
    zFunction fR fL = fR * gradeReflect fL := by
  classical rw [zFunction_eq_mul_mul hfR, mul_assoc, ← hfL.gradeReflect_eq]

/-- *Palindromicity of the $Z$-Function*: if $f_R$ is a right KLS function of $\kappa$ and $f_L$ is
a left KLS function of $\kappa$, then $Z(f_R, f_L)$ is grade-palindromic. -/
theorem isGradePalindromic_zFunction {κ fR fL : IncidenceAlgebra R[X] α}
    (hfR : IsRightKLS κ fR) (hfL : IsLeftKLS κ fL) : IsGradePalindromic (zFunction fR fL) :=
  isGradePalindromic_iff.2 ⟨hfR.isGradeBounded.zFunction hfL.isGradeBounded, by
    calc
      gradeReflect (zFunction fR fL)
        = gradeReflect (fR * gradeReflect fL) := by rw [zFunction_eq_mul_gradeReflect hfR hfL]
      _ = gradeReflect fR * gradeReflect (gradeReflect fL) :=
        hfR.isGradeBounded.gradeReflect_mul hfL.isGradeBounded.gradeReflect
      _ = zFunction fR fL := by rw [gradeReflect_gradeReflect, zFunction_def]⟩

/-- Specialization of the $Z$-pairing to $f_R = \zeta$: $Z(\zeta, f_L) = \zeta_X * f_L$. -/
theorem zFunction_zeta_eq_rankZeta_mul [DecidableLE α] (fL : IncidenceAlgebra R[X] α) :
    zFunction (zeta R[X]) fL = rankZeta R α * fL := by
  rw [zFunction_def, gradeReflect_zeta]

end ZFunctionPalindromicity

section KLSSeparationWitnesses
variable {R : Type*} [Semiring R] [Nontrivial R]

/-- Over a nontrivial semiring $R$, $\zeta_X \in I(\mathbb{N}, R[X])$ does not have strict
half-rank degree. -/
theorem not_hasStrictHalfRankDegree_rankZeta_nat :
    ¬ HasStrictHalfRankDegree (rankZeta R ℕ) := by
  intro h
  have hrk : relRank (0 : ℕ) 1 = 1 := relRank_eq_one_of_covBy (Order.covBy_iff_add_one_eq.2 rfl)
  have h01 := h.coeff_eq_zero Nat.zero_lt_one (k := 1) (by omega)
  rw [rankZeta_of_le (Nat.zero_le 1), hrk, pow_one, Polynomial.coeff_X_one] at h01
  exact one_ne_zero h01

/-- Over a nontrivial semiring $R$, $I(\mathbb{N}, R[X])$ contains elements both with and without
strict half-rank degree. -/
theorem exists_hasStrictHalfRankDegree_and_not_nat :
    ∃ f g : IncidenceAlgebra R[X] ℕ, HasStrictHalfRankDegree f ∧ ¬ HasStrictHalfRankDegree g :=
  ⟨zeta R[X], rankZeta R ℕ, HasStrictHalfRankDegree.zeta, not_hasStrictHalfRankDegree_rankZeta_nat⟩

/-- Over a nontrivial semiring $R$, $\zeta \in I(\mathbb{N}, R[X])$ is not a $P$-kernel. -/
theorem not_isPKernel_zeta_nat : ¬ IsPKernel (zeta R[X] : IncidenceAlgebra R[X] ℕ) := by
  intro h
  have h01 := congrFun (DFunLike.congr_fun h.gradeReflect_mul_self 0) 1
  have hrk : relRank (0 : ℕ) 1 = 1 := relRank_eq_one_of_covBy (Order.covBy_iff_add_one_eq.2 rfl)
  have hsum : (rankZeta R ℕ * (zeta R[X] : IncidenceAlgebra R[X] ℕ)) 0 1 = 1 + Polynomial.X := by
    have hicc : Icc (0 : ℕ) 1 = {0, 1} := by decide
    rw [_root_.IncidenceAlgebra.mul_apply, hicc]; simp [hrk]
  rw [gradeReflect_zeta, hsum, _root_.IncidenceAlgebra.one_apply,
    ite_eq_right (by decide : (0 : ℕ) ≠ 1)] at h01
  have hc0 := congrArg (fun p : R[X] ↦ p.coeff 0) h01
  rw [Polynomial.coeff_add, (AddMonoidAlgebra.coeff_one_zero (M :=
    ℕ)), Polynomial.coeff_X_zero, add_zero,
    Polynomial.coeff_zero] at hc0
  exact one_ne_zero hc0

/-- Over a nontrivial semiring $R$, $I(\mathbb{N}, R[X])$ contains both $P$-kernels and
non-$P$-kernel unitriangular grade-bounded elements. -/
theorem exists_isPKernel_and_not_isPKernel_nat :
    ∃ κ τ : IncidenceAlgebra R[X] ℕ, IsPKernel κ ∧ ¬ IsPKernel τ :=
  ⟨1, zeta R[X], IsPKernel.one, not_isPKernel_zeta_nat⟩

/-- Over a nontrivial semiring $R$, $\zeta \in I(\mathbb{N}, R[X])$ is not a right KLS function of
the identity $P$-kernel $1$. -/
theorem not_isRightKLS_one_zeta_nat :
    ¬ IsRightKLS (1 : IncidenceAlgebra R[X] ℕ) (zeta R[X]) := by
  intro h
  have h01 := congrFun (DFunLike.congr_fun h.gradeReflect_eq 0) 1
  have hrk : relRank (0 : ℕ) 1 = 1 := relRank_eq_one_of_covBy (Order.covBy_iff_add_one_eq.2 rfl)
  rw [gradeReflect_zeta, mul_one, rankZeta_of_le (Nat.zero_le 1), hrk, pow_one,
    zeta_of_le (Nat.zero_le 1)] at h01
  have hc0 := congrArg (fun p : R[X] ↦ p.coeff 0) h01
  rw [Polynomial.coeff_X_zero, (AddMonoidAlgebra.coeff_one_zero (M := ℕ))] at hc0
  exact zero_ne_one hc0

/-- Over a nontrivial semiring $R$, $\zeta \in I(\mathbb{N}, R[X])$ is not a left KLS function of
the identity $P$-kernel $1$. -/
theorem not_isLeftKLS_one_zeta_nat :
    ¬ IsLeftKLS (1 : IncidenceAlgebra R[X] ℕ) (zeta R[X]) := by
  intro h
  have h01 := congrFun (DFunLike.congr_fun h.gradeReflect_eq 0) 1
  have hrk : relRank (0 : ℕ) 1 = 1 := relRank_eq_one_of_covBy (Order.covBy_iff_add_one_eq.2 rfl)
  rw [gradeReflect_zeta, one_mul, rankZeta_of_le (Nat.zero_le 1), hrk, pow_one,
    zeta_of_le (Nat.zero_le 1)] at h01
  have hc0 := congrArg (fun p : R[X] ↦ p.coeff 0) h01
  rw [Polynomial.coeff_X_zero, (AddMonoidAlgebra.coeff_one_zero (M := ℕ))] at hc0
  exact zero_ne_one hc0

/-- Over a nontrivial semiring $R$, the identity $P$-kernel $1 \in I(\mathbb{N}, R[X])$ separates
positive and negative instances of `IsRightKLS`. -/
theorem exists_isRightKLS_and_not_isRightKLS_nat :
    ∃ f g : IncidenceAlgebra R[X] ℕ, IsRightKLS 1 f ∧ ¬ IsRightKLS 1 g :=
  ⟨1, zeta R[X], isRightKLS_one_one, not_isRightKLS_one_zeta_nat⟩

/-- Over a nontrivial semiring $R$, the identity $P$-kernel $1 \in I(\mathbb{N}, R[X])$ separates
positive and negative instances of `IsLeftKLS`. -/
theorem exists_isLeftKLS_and_not_isLeftKLS_nat :
    ∃ f g : IncidenceAlgebra R[X] ℕ, IsLeftKLS 1 f ∧ ¬ IsLeftKLS 1 g :=
  ⟨1, zeta R[X], isLeftKLS_one_one, not_isLeftKLS_one_zeta_nat⟩

end KLSSeparationWitnesses

end PaperLib.IncidenceAlgebra
end
