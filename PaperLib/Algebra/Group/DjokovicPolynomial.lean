/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Group.SymmetricMultilinear

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Generalized Group Polynomials and the Djoković–Mazur–Orlicz Theorem

This module develops homogeneous monomials and generalized polynomial functions between abelian
groups, uniqueness of homogeneous components over `ℚ`-modules, the Djoković–Mazur–Orlicz
equivalence theorem, and rational-scaling eigenfunction collapse to single monomials. All results
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.GroupPolynomial.IsHomogeneousMonomial`,
  `PaperLib.GroupPolynomial.IsMonomialOfDegree`,
  `PaperLib.GroupPolynomial.IsGeneralizedPolynomialOfDegLe`,
  `PaperLib.GroupPolynomial.IsGeneralizedPolynomialOfDeg`: monomial and generalized polynomial
  predicates between abelian groups.
* `PaperLib.GroupPolynomial.const_eq_of_sum_evalDiag_eq`,
  `PaperLib.GroupPolynomial.evalDiag_eq_of_sum_evalDiag_eq`,
  `PaperLib.GroupPolynomial.multilinear_eq_of_sum_evalDiag_eq`,
  `PaperLib.GroupPolynomial.IsGeneralizedPolynomialOfDeg.exists_top_evalDiag_ne_zero`,
  `PaperLib.GroupPolynomial.isGeneralizedPolynomialOfDeg_iff_exists_top_evalDiag_ne_zero`,
  `PaperLib.GroupPolynomial.IsGeneralizedPolynomialOfDeg.groupPolynomialDegree_eq`: uniqueness of
  constant, diagonal, and symmetric multilinear components, top-coefficient exact-degree
  characterization, and agreement with `GroupPolynomial.groupPolynomialDegree`.
* `PaperLib.GroupPolynomial.djokovic_succ_tfae`, `PaperLib.GroupPolynomial.djokovic_tfae`:
  Djoković–Mazur–Orlicz equivalences in degree `≤ d` and difference order `n ≥ 1`.
* `PaperLib.GroupPolynomial.IsGeneralizedPolynomialOfDegLe.exists_eq_pow_of_rat_smul_eq`,
  `PaperLib.GroupPolynomial.IsGeneralizedPolynomialOfDegLe.isMonomialOfDegree_of_rat_smul_eq`:
  rational eigenvalue quantization and monomial collapse.

## References

* N. Bourbaki, *Algebra II, Chapters 4–7*, Springer-Verlag, Berlin (1990), ISBN 3-540-19375-8.
* D. Ž. Djoković, *A representation theorem for $(X_1 - 1)(X_2 - 1)\dots(X_n - 1)$ and its
  applications*, Ann. Polon. Math. **22** (1969), 189–198, DOI: 10.4064/ap-22-2-189-198.
* M. Kuczma, *An Introduction to the Theory of Functional Equations and Inequalities*, 2nd ed.,
  Birkhäuser, Basel (2009), DOI: 10.1007/978-3-7643-8749-5.
* S. Mazur and W. Orlicz, *Grundlegende Eigenschaften der polynomischen Operationen. Erste
  Mitteilung*, Studia Math. **5** (1934), 50–68, DOI: 10.4064/sm-5-1-50-68.
-/

public section

namespace PaperLib

section GeneralizedPolynomials

open Finset Function _root_.GroupPolynomial
open scoped fwdDiff

namespace GroupPolynomial

variable {V B : Type*} [AddCommGroup V] [AddCommGroup B]

/-- A map `f : V → B` between additive commutative groups is a homogeneous monomial of degree `k`
(allowing the zero map) if `f = a*` is the diagonal of some symmetric `ℤ`-multilinear map
`a : V^k → B`. -/
@[expose]
def IsHomogeneousMonomial (k : ℕ) (f : V → B) : Prop :=
  ∃ a : MultilinearMap (RingHom.id ℤ) (fun _ : Fin k ↦ V) B, a.IsSymmetric ∧ f = a.evalDiag

/-- Characterization of `PaperLib.GroupPolynomial.IsHomogeneousMonomial`. -/
@[grind =]
theorem isHomogeneousMonomial_iff {k : ℕ} {f : V → B} :
    IsHomogeneousMonomial k f ↔
      ∃ a : MultilinearMap (RingHom.id ℤ) (fun _ : Fin k ↦ V) B,
        a.IsSymmetric ∧ f = a.evalDiag := Iff.rfl

/-- A map `f : V → B` between additive commutative groups is a monomial function of degree
`k ≥ 1` if `f ≠ 0` and `f = a*` is the diagonal of a symmetric `ℤ`-multilinear map
`a : V^k → B`. -/
@[expose]
def IsMonomialOfDegree (k : ℕ) (f : V → B) : Prop := 1 ≤ k ∧ f ≠ 0 ∧ IsHomogeneousMonomial k f

/-- Characterization of `PaperLib.GroupPolynomial.IsMonomialOfDegree`. -/
@[grind =]
theorem isMonomialOfDegree_iff {k : ℕ} {f : V → B} :
    IsMonomialOfDegree k f ↔ 1 ≤ k ∧ f ≠ 0 ∧ IsHomogeneousMonomial k f := Iff.rfl

/-- A map `f : V → B` between additive commutative groups is a generalized polynomial function of
degree at most `d` if `f(x) = a₀ + ∑_{k=1}^d a_k*(x)` for some constant `a₀ : B` and symmetric
`ℤ`-multilinear maps `a_k : V^k → B`. -/
@[expose]
def IsGeneralizedPolynomialOfDegLe (d : ℕ) (f : V → B) : Prop :=
  ∃ (a₀ : B) (a : ∀ j : Fin d, MultilinearMap (RingHom.id ℤ) (fun _ : Fin (j.val + 1) ↦ V) B),
    (∀ j, (a j).IsSymmetric) ∧ ∀ x, f x = a₀ + ∑ j : Fin d, (a j).evalDiag x

/-- Characterization of `PaperLib.GroupPolynomial.IsGeneralizedPolynomialOfDegLe`. -/
@[grind =]
theorem isGeneralizedPolynomialOfDegLe_iff {d : ℕ} {f : V → B} :
    IsGeneralizedPolynomialOfDegLe d f ↔
      ∃ (a₀ : B)
        (a : ∀ j : Fin d, MultilinearMap (RingHom.id ℤ) (fun _ : Fin (j.val + 1) ↦ V) B),
        (∀ j, (a j).IsSymmetric) ∧ ∀ x, f x = a₀ + ∑ j : Fin d, (a j).evalDiag x := Iff.rfl

/-- A map `f : V → B` between additive commutative groups is a generalized polynomial function of
exact degree `m ≥ 1` if `f` has generalized polynomial degree at most `m` and does not have
generalized polynomial degree at most `m - 1`. -/
@[expose]
def IsGeneralizedPolynomialOfDeg (m : ℕ) (f : V → B) : Prop :=
  1 ≤ m ∧ IsGeneralizedPolynomialOfDegLe m f ∧ ¬ IsGeneralizedPolynomialOfDegLe (m - 1) f

/-- Characterization of `PaperLib.GroupPolynomial.IsGeneralizedPolynomialOfDeg`. -/
@[grind =]
theorem isGeneralizedPolynomialOfDeg_iff {m : ℕ} {f : V → B} :
    IsGeneralizedPolynomialOfDeg m f ↔
      1 ≤ m ∧ IsGeneralizedPolynomialOfDegLe m f ∧ ¬ IsGeneralizedPolynomialOfDegLe (m - 1) f :=
  Iff.rfl

/-- Every generalized polynomial of exact degree `m` satisfies `1 ≤ m`. -/
theorem IsGeneralizedPolynomialOfDeg.one_le {m : ℕ} {f : V → B}
    (h : IsGeneralizedPolynomialOfDeg m f) : 1 ≤ m := h.1

/-- Every monomial function of degree `k` satisfies `1 ≤ k`. -/
theorem IsMonomialOfDegree.one_le {k : ℕ} {f : V → B} (h : IsMonomialOfDegree k f) : 1 ≤ k := h.1

/-- Every monomial function of degree `k` is nonzero. -/
theorem IsMonomialOfDegree.ne_zero {k : ℕ} {f : V → B} (h : IsMonomialOfDegree k f) : f ≠ 0 := h.2.1

/-- Every monomial function of degree `k` is a homogeneous monomial of degree `k`. -/
theorem IsMonomialOfDegree.isHomogeneousMonomial {k : ℕ} {f : V → B}
    (h : IsMonomialOfDegree k f) : IsHomogeneousMonomial k f := h.2.2

/-- Every homogeneous monomial of positive degree vanishes at `0`. -/
theorem IsHomogeneousMonomial.apply_zero_of_pos {k : ℕ} {f : V → B} (hk : 1 ≤ k)
    (hf : IsHomogeneousMonomial k f) : f 0 = 0 := by
  obtain ⟨a, _, rfl⟩ := hf; exact a.evalDiag_zero_of_pos hk

/-- Every monomial function of degree `k` vanishes at `0`. -/
theorem IsMonomialOfDegree.apply_zero {k : ℕ} {f : V → B} (hf : IsMonomialOfDegree k f) :
    f 0 = 0 := hf.isHomogeneousMonomial.apply_zero_of_pos hf.one_le

/-- Every homogeneous monomial of degree `k` is a group polynomial of degree at most `k`. -/
theorem IsHomogeneousMonomial.isGroupPolynomialOfDegLe {k : ℕ} {f : V → B}
    (hf : IsHomogeneousMonomial k f) : IsGroupPolynomialOfDegLe k f := by
  obtain ⟨a, _, rfl⟩ := hf; exact a.isGroupPolynomialOfDegLe_evalDiag

/-- Every homogeneous monomial of degree `k` with `1 ≤ k ≤ d` is a generalized polynomial of degree
at most `d`. -/
theorem IsHomogeneousMonomial.isGeneralizedPolynomialOfDegLe {k d : ℕ} {f : V → B}
    (hk1 : 1 ≤ k) (hkd : k ≤ d) (hf : IsHomogeneousMonomial k f) :
    IsGeneralizedPolynomialOfDegLe d f := by
  obtain ⟨a, ha, rfl⟩ := hf; let j₀ : Fin d := ⟨k - 1, by omega⟩
  have hj₀ : j₀.val + 1 = k := by dsimp [j₀]; omega
  refine ⟨0, fun j ↦ if h : j = j₀ then a.domDomCongr (finCongr (h ▸ hj₀.symm)) else 0,
    fun j ↦ ?_, fun x ↦ ?_⟩
  · by_cases h : j = j₀
    · subst h; simp only [↓reduceDIte]; exact ha.domDomCongr _
    · simp only [h, ↓reduceDIte]; exact MultilinearMap.IsSymmetric.zero
  · rw [zero_add, sum_eq_single j₀] <;> simp +contextual

/-- A map `f : V → B` is a generalized polynomial of degree at most `0` iff it is constant. -/
theorem isGeneralizedPolynomialOfDegLe_zero_iff {f : V → B} :
    IsGeneralizedPolynomialOfDegLe 0 f ↔ ∃ a₀ : B, ∀ x, f x = a₀ := by
  refine ⟨fun ⟨a₀, _, _, hf⟩ ↦ ⟨a₀, fun x ↦ by simpa using hf x⟩, ?_⟩
  exact fun ⟨a₀, hf⟩ ↦ ⟨a₀, fun j ↦ j.elim0, fun j ↦ j.elim0, fun x ↦ by simp [hf x]⟩

private def extendMultilinearFin {m n : ℕ}
    (a : ∀ j : Fin m, MultilinearMap (RingHom.id ℤ) (fun _ : Fin (j.val + 1) ↦ V) B) (j : Fin n) :
    MultilinearMap (RingHom.id ℤ) (fun _ : Fin (j.val + 1) ↦ V) B :=
  if h : j.val < m then a ⟨j.val, h⟩ else 0

private lemma sum_extendMultilinearFin_evalDiag {m n : ℕ} (hmn : m ≤ n)
    (a : ∀ j : Fin m, MultilinearMap (RingHom.id ℤ) (fun _ : Fin (j.val + 1) ↦ V) B) (x : V) :
    ∑ j : Fin n, (extendMultilinearFin a j).evalDiag x = ∑ i : Fin m, (a i).evalDiag x := by
  have hsum : ∑ j : Fin n, (extendMultilinearFin a j).evalDiag x =
      ∑ j ∈ univ.filter (fun j : Fin n ↦ j.val < m), (extendMultilinearFin a j).evalDiag x := by
    rw [sum_filter]; refine sum_congr rfl fun j _ ↦ ?_
    by_cases h : j.val < m <;> simp [extendMultilinearFin, h]
  rw [hsum]; refine (sum_bij (fun (i : Fin m) _ ↦ (⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ : Fin n))
    (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, i.isLt⟩) (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj ↦ ⟨⟨j.val, (mem_filter.mp hj).2⟩, mem_univ _, rfl⟩) fun i _ ↦ ?_).symm
  simp [extendMultilinearFin, i.isLt]

/-- Generalized polynomials of bounded degree are monotone in the degree bound. -/
theorem IsGeneralizedPolynomialOfDegLe.mono {m n : ℕ} {f : V → B} (hmn : m ≤ n)
    (hf : IsGeneralizedPolynomialOfDegLe m f) : IsGeneralizedPolynomialOfDegLe n f := by
  obtain ⟨a₀, a, ha, hf⟩ := hf; refine ⟨a₀, extendMultilinearFin a, fun j ↦ ?_, fun x ↦ ?_⟩
  · by_cases h : j.val < m
    · simp only [extendMultilinearFin, h, ↓reduceDIte]; exact ha ⟨j.val, h⟩
    · simp only [extendMultilinearFin, h, ↓reduceDIte]; exact MultilinearMap.IsSymmetric.zero
  · rw [hf x, sum_extendMultilinearFin_evalDiag hmn]

/-- Generalized polynomials of degree at most `d` are closed under addition. -/
theorem IsGeneralizedPolynomialOfDegLe.add {d : ℕ} {f g : V → B}
    (hf : IsGeneralizedPolynomialOfDegLe d f) (hg : IsGeneralizedPolynomialOfDegLe d g) :
    IsGeneralizedPolynomialOfDegLe d (f + g) := by
  obtain ⟨a₀, a, ha, hf⟩ := hf; obtain ⟨b₀, b, hb, hg⟩ := hg
  refine ⟨a₀ + b₀, fun j ↦ a j + b j, fun j ↦ (ha j).add (hb j), fun x ↦ ?_⟩
  simp only [Pi.add_apply, hf x, hg x, MultilinearMap.evalDiag_add, sum_add_distrib]; abel

/-- Generalized polynomials of degree at most `d` are closed under negation. -/
theorem IsGeneralizedPolynomialOfDegLe.neg {d : ℕ} {f : V → B}
    (hf : IsGeneralizedPolynomialOfDegLe d f) : IsGeneralizedPolynomialOfDegLe d (-f) := by
  obtain ⟨a₀, a, ha, hf⟩ := hf; refine ⟨-a₀, fun j ↦ -a j, fun j ↦ (ha j).neg, fun x ↦ ?_⟩
  simp only [Pi.neg_apply, hf x, MultilinearMap.evalDiag_neg, sum_neg_distrib]; abel

/-- Generalized polynomials of degree at most `d` are closed under subtraction. -/
theorem IsGeneralizedPolynomialOfDegLe.sub {d : ℕ} {f g : V → B}
    (hf : IsGeneralizedPolynomialOfDegLe d f) (hg : IsGeneralizedPolynomialOfDegLe d g) :
    IsGeneralizedPolynomialOfDegLe d (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Generalized polynomials of degree at most `d` are closed under distributive scalar actions. -/
theorem IsGeneralizedPolynomialOfDegLe.smul {S : Type*} [Monoid S] [DistribMulAction S B]
    {d : ℕ} {f : V → B} (c : S) (hf : IsGeneralizedPolynomialOfDegLe d f) :
    IsGeneralizedPolynomialOfDegLe d (c • f) := by
  obtain ⟨a₀, a, ha, hf⟩ := hf
  have : SMulCommClass ℤ S B := ⟨fun n s b ↦ (map_zsmul (DistribSMul.toAddMonoidHom B s) n b).symm⟩
  refine ⟨c • a₀, fun j ↦ c • a j, fun j ↦ (ha j).smul c, fun x ↦ ?_⟩
  simp [Pi.smul_apply, hf x, smul_add, smul_sum]

/-- Every generalized polynomial of degree `≤ d` is a group polynomial of degree `≤ d`. -/
theorem IsGeneralizedPolynomialOfDegLe.isGroupPolynomialOfDegLe {d : ℕ} {f : V → B}
    (hf : IsGeneralizedPolynomialOfDegLe d f) : IsGroupPolynomialOfDegLe d f := by
  obtain ⟨a₀, a, _, hf⟩ := hf
  have hfeq : f = (fun _ ↦ a₀) + ∑ j : Fin d, (a j).evalDiag := by ext x; simp [hf x]
  rw [hfeq]; refine (isGroupPolynomialOfDegLe_const d a₀).add ?_; classical
  induction (univ : Finset (Fin d)) using Finset.induction with
  | empty => exact isGroupPolynomialOfDegLe_zero d
  | insert j s hj ih =>
    rw [sum_insert hj]; exact ((a j).isGroupPolynomialOfDegLe_evalDiag.mono (by omega)).add ih

/-- Rational-argument scaling formula for a generalized polynomial expansion on `ℚ`-vector spaces:
`f (r • x) = a₀ + ∑ j : Fin d, r ^ (j.1 + 1) • (a j).evalDiag x`. -/
theorem eval_rat_smul_eq_sum [Module ℚ V] [Module ℚ B] {d : ℕ} {f : V → B} {a₀ : B}
    {a : ∀ j : Fin d, MultilinearMap (RingHom.id ℤ) (fun _ : Fin (j.val + 1) ↦ V) B}
    (hf : ∀ x, f x = a₀ + ∑ j : Fin d, (a j).evalDiag x) (r : ℚ) (x : V) :
    f (r • x) = a₀ + ∑ j : Fin d, r ^ (j.val + 1) • (a j).evalDiag x := by
  rw [hf (r • x)]; exact congr_arg (a₀ + ·) (sum_congr rfl fun j _ ↦ (a j).evalDiag_rat_smul r x)

private lemma fwdDiff_iter_smul_const_fun {R Y G : Type*} [Ring R] [AddCommMonoid Y]
    [AddCommGroup G] [Module R G] (h : Y) (φ : Y → R) (b : G) (n : ℕ) :
    Δ_[h]^[n] (fun y ↦ φ y • b) = fun y ↦ (Δ_[h]^[n] φ y) • b := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih =>
    have hstep : Δ_[h] (fun y ↦ φ y • b) = fun y ↦ (Δ_[h] φ y) • b := by
      ext y; simp [fwdDiff, sub_smul]
    rw [iterate_succ_apply, hstep, ih, iterate_succ_apply]

private lemma fwdDiff_iter_sum_apply {α Y G : Type*} [AddCommMonoid Y] [AddCommGroup G]
    (h : Y) (n : ℕ) (s : Finset α) (f : α → Y → G) (y : Y) :
    Δ_[h]^[n] (fun r ↦ ∑ a ∈ s, f a r) y = ∑ a ∈ s, Δ_[h]^[n] (f a) y := by
  have heq : (fun r ↦ ∑ a ∈ s, f a r) = ∑ a ∈ s, f a := by ext r; simp
  rw [heq, fwdDiff_iter_finsetSum, Finset.sum_apply]

/-- If `∑ j : Fin d, (n ^ (j.1 + 1)) • c j = 0` in a `ℚ`-module `B` for every integer `n : ℤ`, then
every coefficient `c j` vanishes. -/
theorem eq_zero_of_sum_zpow_smul_eq_zero [Module ℚ B] {d : ℕ} {c : Fin d → B}
    (hsum : ∀ n : ℤ, ∑ j : Fin d, (n ^ (j.val + 1)) • c j = 0) : ∀ j : Fin d, c j = 0 := by
  suffices htail : ∀ m ≤ d, ∀ j : Fin d, d - m ≤ j.val → c j = 0 from
    fun j ↦ htail d le_rfl j (by omega)
  intro m hm; induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj; by_cases hgt : d - m ≤ j.val
    · exact ih (Nat.le_of_succ_le hm) j hgt
    · have htrunc : ∀ n : ℤ,
          ∑ i ∈ univ.filter (fun i : Fin d ↦ i.val ≤ j.val), (n ^ (i.val + 1)) • c i = 0 := by
        intro n; rw [← hsum n, ← sum_filter_add_sum_filter_not univ (fun i : Fin d ↦ i.val ≤ j.val)]
        have hvan : ∑ i ∈ univ.filter (fun i : Fin d ↦ ¬ i.val ≤ j.val),
            (n ^ (i.val + 1)) • c i = 0 := sum_eq_zero fun i hi ↦ by
            have hilt : j.val < i.val := not_le.mp (mem_filter.mp hi).2
            rw [ih (Nat.le_of_succ_le hm) i (by omega), smul_zero]
        rw [hvan, add_zero]
      have hdiff := congr_fun (congr_arg (Δ_[(1 : ℤ)]^[j.val + 1])
        (funext htrunc : _ = (0 : ℤ → B))) 0
      rw [fwdDiff_iter_zero_right, Pi.zero_apply, fwdDiff_iter_sum_apply,
        sum_eq_single j] at hdiff
      · rw [fwdDiff_iter_smul_const_fun, fwdDiff_iter_eq_factorial] at hdiff
        have hfac : ((j.val + 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hrat : ((j.val + 1).factorial : ℚ) • c j = 0 := by
          simpa [← Nat.cast_smul_eq_nsmul ℚ] using hdiff
        simpa [inv_smul_smul₀ hfac] using congr_arg (((j.val + 1).factorial : ℚ)⁻¹ • ·) hrat
      · intro i hi hij
        have hile : i.val ≤ j.val := (mem_filter.mp hi).2
        have hilt : i.val + 1 < j.val + 1 := by
          have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); omega
        rw [fwdDiff_iter_smul_const_fun, fwdDiff_iter_pow_eq_zero_of_lt hilt]; simp
      · intro hjmem; exact absurd (mem_filter.mpr ⟨mem_univ j, Nat.le_refl j.val⟩) hjmem

/-- **Uniqueness of the constant component** of a generalized polynomial representation. -/
theorem const_eq_of_sum_evalDiag_eq {d : ℕ} {a₀ b₀ : B}
    {a b : ∀ j : Fin d, MultilinearMap (RingHom.id ℤ) (fun _ : Fin (j.val + 1) ↦ V) B}
    (heq : ∀ x : V, a₀ + ∑ j : Fin d, (a j).evalDiag x = b₀ + ∑ j : Fin d, (b j).evalDiag x) :
    a₀ = b₀ := by
  have h0 := heq 0
  simp only [MultilinearMap.evalDiag_zero_of_pos (Nat.succ_pos _), sum_const_zero, add_zero] at h0
  exact h0

/-- **Uniqueness of homogeneous monomial components** of a generalized polynomial representation
with values in a `ℚ`-module. -/
theorem evalDiag_eq_of_sum_evalDiag_eq [Module ℚ B] {d : ℕ} {a₀ b₀ : B}
    {a b : ∀ j : Fin d, MultilinearMap (RingHom.id ℤ) (fun _ : Fin (j.val + 1) ↦ V) B}
    (heq : ∀ x : V, a₀ + ∑ j : Fin d, (a j).evalDiag x = b₀ + ∑ j : Fin d, (b j).evalDiag x)
    (j : Fin d) : (a j).evalDiag = (b j).evalDiag := by
  have ha₀ : a₀ = b₀ := const_eq_of_sum_evalDiag_eq heq; subst ha₀
  ext x; have hhom : ∀ n : ℤ, ∑ i : Fin d,
      (n ^ (i.val + 1)) • ((a i).evalDiag x - (b i).evalDiag x) = 0 := by
    intro n; have hsub := sub_eq_zero.mpr (add_left_cancel (heq (n • x)))
    rw [← sum_sub_distrib] at hsub
    simp only [MultilinearMap.evalDiag_zsmul_fin, ← smul_sub] at hsub; exact hsub
  exact sub_eq_zero.mp (eq_zero_of_sum_zpow_smul_eq_zero hhom j)

/-- **Uniqueness of symmetric multiadditive kernels** in a generalized polynomial representation
with values in a `ℚ`-module. -/
theorem multilinear_eq_of_sum_evalDiag_eq [Module ℚ B] {d : ℕ} {a₀ b₀ : B}
    {a b : ∀ j : Fin d, MultilinearMap (RingHom.id ℤ) (fun _ : Fin (j.val + 1) ↦ V) B}
    (ha : ∀ j, (a j).IsSymmetric) (hb : ∀ j, (b j).IsSymmetric)
    (heq : ∀ x : V, a₀ + ∑ j : Fin d, (a j).evalDiag x = b₀ + ∑ j : Fin d, (b j).evalDiag x)
    (j : Fin d) : a j = b j :=
  (ha j).eq_of_evalDiag_eq (hb j) (evalDiag_eq_of_sum_evalDiag_eq heq j)

/-- Every generalized polynomial of exact degree `m` has generalized polynomial degree `≤ m`. -/
theorem IsGeneralizedPolynomialOfDeg.isGeneralizedPolynomialOfDegLe {m : ℕ} {f : V → B}
    (hf : IsGeneralizedPolynomialOfDeg m f) : IsGeneralizedPolynomialOfDegLe m f := hf.2.1

/-- Every generalized polynomial of exact degree `m` does not have degree `≤ m - 1`. -/
theorem IsGeneralizedPolynomialOfDeg.not_isGeneralizedPolynomialOfDegLe_pred {m : ℕ} {f : V → B}
    (hf : IsGeneralizedPolynomialOfDeg m f) : ¬ IsGeneralizedPolynomialOfDegLe (m - 1) f := hf.2.2

/-- Every generalized polynomial of exact degree `m` admits a symmetric multilinear expansion
of degree `m` whose top-degree diagonal component is nonzero. -/
theorem IsGeneralizedPolynomialOfDeg.exists_top_evalDiag_ne_zero {m : ℕ} {f : V → B}
    (hf : IsGeneralizedPolynomialOfDeg m f) :
    ∃ (a₀ : B)
      (a : ∀ j : Fin m, MultilinearMap (RingHom.id ℤ) (fun _ : Fin (j.val + 1) ↦ V) B),
      (∀ j, (a j).IsSymmetric) ∧ (∀ j : Fin m, j.val + 1 = m → (a j).evalDiag ≠ 0) ∧
        ∀ x, f x = a₀ + ∑ j : Fin m, (a j).evalDiag x := by
  obtain ⟨_, ⟨a₀, a, ha, hfeq⟩, hnot⟩ := hf
  refine ⟨a₀, a, ha, fun j hj hj0 ↦ hnot ?_, hfeq⟩
  refine ⟨a₀, fun i ↦ a ⟨i.val, by omega⟩, fun i ↦ ha ⟨i.val, by omega⟩, fun x ↦ ?_⟩
  rw [hfeq x]; refine congrArg (a₀ + ·) ?_
  rw [← add_sum_erase univ _ (mem_univ j), hj0, Pi.zero_apply, zero_add]
  refine (sum_bij (fun i _ ↦ (⟨i.val, by omega⟩ : Fin m))
    (fun i _ ↦ mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), mem_univ _⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ ?_)
    fun _ _ ↦ rfl).symm
  have hne := Fin.val_ne_of_ne (mem_erase.mp hi).1
  exact ⟨⟨i.val, by omega⟩, mem_univ _, rfl⟩

/-- Over a `ℚ`-module `B`, a map `f : V → B` is a generalized polynomial of exact degree `m` iff
`1 ≤ m` and `f` admits a degree-`m` symmetric multilinear expansion with nonzero top diagonal. -/
theorem isGeneralizedPolynomialOfDeg_iff_exists_top_evalDiag_ne_zero [Module ℚ B] {m : ℕ}
    {f : V → B} :
    IsGeneralizedPolynomialOfDeg m f ↔
      1 ≤ m ∧
        ∃ (a₀ : B)
          (a : ∀ j : Fin m, MultilinearMap (RingHom.id ℤ) (fun _ : Fin (j.val + 1) ↦ V) B),
          (∀ j, (a j).IsSymmetric) ∧ (∀ j : Fin m, j.val + 1 = m → (a j).evalDiag ≠ 0) ∧
            ∀ x, f x = a₀ + ∑ j : Fin m, (a j).evalDiag x := by
  refine ⟨fun hf ↦ ⟨hf.one_le, hf.exists_top_evalDiag_ne_zero⟩, ?_⟩
  rintro ⟨hm1, a₀, a, ha, htop, hfeq⟩
  refine ⟨hm1, ⟨a₀, a, ha, hfeq⟩, ?_⟩
  rintro ⟨b₀, b, _, hbeq⟩
  have hb' : ∀ x : V, a₀ + ∑ j : Fin m, (a j).evalDiag x =
      b₀ + ∑ j : Fin m, (extendMultilinearFin b j).evalDiag x := by
    intro x; rw [← hfeq x, hbeq x, sum_extendMultilinearFin_evalDiag (Nat.sub_le m 1)]
  let j_top : Fin m := ⟨m - 1, by omega⟩
  have heval := evalDiag_eq_of_sum_evalDiag_eq hb' j_top
  have hb_top : (extendMultilinearFin b j_top).evalDiag = 0 := by
    simp [extendMultilinearFin, j_top]
  exact htop j_top (by dsimp [j_top]; omega) (heval.trans hb_top)

/-- Over a `ℚ`-module `B`, every monomial function of degree `k` is a generalized polynomial of
exact degree `k`. -/
theorem IsMonomialOfDegree.isGeneralizedPolynomialOfDeg [Module ℚ B] {k : ℕ} {f : V → B}
    (hf : IsMonomialOfDegree k f) : IsGeneralizedPolynomialOfDeg k f := by
  obtain ⟨hk1, hne, a, ha, rfl⟩ := hf
  let j₀ : Fin k := ⟨k - 1, by omega⟩
  have hj₀ : j₀.val + 1 = k := by dsimp [j₀]; omega
  refine isGeneralizedPolynomialOfDeg_iff_exists_top_evalDiag_ne_zero.mpr
    ⟨hk1, 0, fun j ↦ if h : j = j₀ then a.domDomCongr (finCongr (h ▸ hj₀.symm)) else 0,
      fun j ↦ ?_, fun j hj ↦ ?_, fun x ↦ ?_⟩
  · by_cases h : j = j₀
    · subst h; simp only [↓reduceDIte]; exact ha.domDomCongr _
    · simp only [h, ↓reduceDIte]; exact MultilinearMap.IsSymmetric.zero
  · have hjeq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
    subst hjeq; simp only [↓reduceDIte, MultilinearMap.evalDiag_domDomCongr]; exact hne
  · rw [zero_add, sum_eq_single j₀] <;> simp +contextual

-- Concrete sanity checks on `ℤ` and torsion-sharpness witnesses on `ZMod 2`.
example : IsHomogeneousMonomial 2 (fun n : ℤ ↦ n ^ 2) := by
  refine ⟨MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ, MultilinearMap.isSymmetric_mkPiAlgebra, ?_⟩
  ext n; simp [sq]

example : ¬ IsHomogeneousMonomial 2 (fun _ : ℤ ↦ (1 : ℤ)) := by
  intro h; have h0 := h.apply_zero_of_pos (by decide); norm_num at h0

example : IsMonomialOfDegree 2 (fun n : ℤ ↦ n ^ 2) := by
  refine ⟨by decide, fun h ↦ by have h1 := congr_fun h 1; norm_num at h1,
    MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ, MultilinearMap.isSymmetric_mkPiAlgebra, ?_⟩
  ext n; simp [sq]

example : ¬ IsMonomialOfDegree 2 (fun n : ℤ ↦ n ^ 2 + 1) := by
  intro h; have h0 := h.apply_zero; norm_num at h0

example : IsGeneralizedPolynomialOfDegLe 2 (fun n : ℤ ↦ n ^ 2 + 1) := by
  have hsq : IsHomogeneousMonomial 2 (fun n : ℤ ↦ n ^ 2) :=
    ⟨MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ, MultilinearMap.isSymmetric_mkPiAlgebra,
      by ext n; simp [sq]⟩
  exact (hsq.isGeneralizedPolynomialOfDegLe (by decide) le_rfl).add
    ((isGeneralizedPolynomialOfDegLe_zero_iff.mpr ⟨1, fun _ ↦ rfl⟩).mono (by decide))

example : ¬ IsGeneralizedPolynomialOfDegLe 1 (fun n : ℤ ↦ n ^ 2) :=
  fun h ↦ not_isGroupPolynomialOfDegLe_one_sq_int h.isGroupPolynomialOfDegLe

example : IsGeneralizedPolynomialOfDeg 2 (fun n : ℤ ↦ n ^ 2 + 1) := by
  have hsq : IsHomogeneousMonomial 2 (fun n : ℤ ↦ n ^ 2) :=
    ⟨MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ, MultilinearMap.isSymmetric_mkPiAlgebra,
      by ext n; simp [sq]⟩
  have hle : IsGeneralizedPolynomialOfDegLe 2 (fun n : ℤ ↦ n ^ 2 + 1) :=
    (hsq.isGeneralizedPolynomialOfDegLe (by decide) le_rfl).add
      ((isGeneralizedPolynomialOfDegLe_zero_iff.mpr ⟨1, fun _ ↦ rfl⟩).mono (by decide))
  refine ⟨by decide, hle, fun h1 ↦ ?_⟩
  have hsub := h1.sub ((isGeneralizedPolynomialOfDegLe_zero_iff.mpr ⟨1, fun _ ↦ rfl⟩).mono
    (by decide))
  have hfun : (fun n : ℤ ↦ n ^ 2 + 1) - (fun _ : ℤ ↦ (1 : ℤ)) = fun n : ℤ ↦ n ^ 2 := by
    ext n; simp
  rw [hfun] at hsub
  exact not_isGroupPolynomialOfDegLe_one_sq_int hsub.isGroupPolynomialOfDegLe

example : ¬ IsGeneralizedPolynomialOfDeg 2 (fun n : ℤ ↦ n) := by
  rintro ⟨_, _, hnot⟩
  have hid : IsHomogeneousMonomial 1 (fun n : ℤ ↦ n) :=
    ⟨MultilinearMap.mkPiAlgebra ℤ (Fin 1) ℤ, MultilinearMap.isSymmetric_mkPiAlgebra,
      by ext n; simp⟩
  exact hnot (hid.isGeneralizedPolynomialOfDegLe le_rfl le_rfl)

example :
    (∃ (a₀ : ZMod 2)
      (a : ∀ j : Fin 2, MultilinearMap (RingHom.id ℤ) (fun _ : Fin (j.val + 1) ↦ ZMod 2) (ZMod 2)),
      (∀ j, (a j).IsSymmetric) ∧ (∀ j : Fin 2, j.val + 1 = 2 → (a j).evalDiag ≠ 0) ∧
        ∀ x : ZMod 2, (0 : ZMod 2 → ZMod 2) x = a₀ + ∑ j : Fin 2, (a j).evalDiag x) ∧
    ¬ IsGeneralizedPolynomialOfDeg 2 (0 : ZMod 2 → ZMod 2) := by
  refine ⟨⟨0, fun j ↦ MultilinearMap.mkPiAlgebra ℤ (Fin (j.val + 1)) (ZMod 2),
    fun _ ↦ MultilinearMap.isSymmetric_iff.mpr fun σ v ↦ by simp [Equiv.prod_comp],
    fun j hj h0 ↦ ?_, fun x ↦ ?_⟩, ?_⟩
  · have h1 := congr_fun h0 1
    simp at h1
  · have hz : ∀ y : ZMod 2, (0 : ZMod 2) = 0 + (y + y ^ 2) := by decide
    simpa [Fin.sum_univ_two] using hz x
  · rintro ⟨_, _, hnot⟩
    exact hnot ⟨0, fun _ ↦ 0, fun _ ↦ MultilinearMap.IsSymmetric.zero, fun _ ↦ by simp⟩

example :
    IsMonomialOfDegree 2 (fun x : ZMod 2 ↦ x ^ 2) ∧
      ¬ IsGeneralizedPolynomialOfDeg 2 (fun x : ZMod 2 ↦ x ^ 2) := by
  refine ⟨⟨by decide, fun h ↦ by have h1 := congr_fun h 1; simp at h1,
    MultilinearMap.mkPiAlgebra ℤ (Fin 2) (ZMod 2),
    MultilinearMap.isSymmetric_iff.mpr fun σ v ↦ by simp [Equiv.prod_comp],
    by ext x; simp [sq]⟩, ?_⟩
  rintro ⟨_, _, hnot⟩
  have hsq : (fun x : ZMod 2 ↦ x ^ 2) = fun x : ZMod 2 ↦ x := by
    ext x; exact (by decide : ∀ y : ZMod 2, y ^ 2 = y) x
  have hid : IsHomogeneousMonomial 1 (fun x : ZMod 2 ↦ x) :=
    ⟨MultilinearMap.mkPiAlgebra ℤ (Fin 1) (ZMod 2),
      MultilinearMap.isSymmetric_iff.mpr fun σ v ↦ by rw [Subsingleton.elim σ 1]; rfl,
      by ext x; simp⟩
  rw [hsq] at hnot
  exact hnot (hid.isGeneralizedPolynomialOfDegLe le_rfl le_rfl)

end GroupPolynomial
end GeneralizedPolynomials

section DjokovicTheorem
open Finset Function Polynomial _root_.GroupPolynomial
open scoped fwdDiff
namespace GroupPolynomial
private lemma fwdDiff_iter_one_mul_apply (k : ℕ) (f : ℤ → ℤ) (y : ℤ) :
    (Δ_[(1 : ℤ)]^[k] (fun z : ℤ ↦ z * f z)) y =
      y * Δ_[(1 : ℤ)]^[k] f y + (k : ℤ) * Δ_[(1 : ℤ)]^[k - 1] f (y + 1) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hstep : Δ_[(1 : ℤ)] (fun z : ℤ ↦ z * f z) =
        (fun z : ℤ ↦ z * Δ_[(1 : ℤ)] f z) + (fun z : ℤ ↦ f (z + 1)) := by
      ext z; simp only [Pi.add_apply, fwdDiff_apply]; ring
    rw [iterate_succ_apply, hstep, fwdDiff_iter_add, Pi.add_apply, ih (Δ_[(1 : ℤ)] f),
      fwdDiff_iter_shift]
    cases k with
    | zero => simp
    | succ k =>
      have h1 : Δ_[(1 : ℤ)]^[k + 1] (Δ_[(1 : ℤ)] f) y = Δ_[(1 : ℤ)]^[k + 2] f y :=
        congr_fun (iterate_succ_apply (Δ_[(1 : ℤ)]) (k + 1) f).symm y
      have h2 : Δ_[(1 : ℤ)]^[k] (Δ_[(1 : ℤ)] f) (y + 1) = Δ_[(1 : ℤ)]^[k + 1] f (y + 1) :=
        congr_fun (iterate_succ_apply (Δ_[(1 : ℤ)]) k f).symm (y + 1)
      simp only [Nat.add_sub_cancel] at h1 h2 ⊢
      rw [h1, h2]; push_cast; ring

private lemma fwdDiff_iter_pow_zero_nonneg (k d : ℕ) :
    0 ≤ (Δ_[(1 : ℤ)]^[k] (fun z : ℤ ↦ z ^ d)) 0 := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [fwdDiff_iter_const_succ]
  | succ d ih =>
    have hpow : (fun z : ℤ ↦ z ^ (d + 1)) = fun z : ℤ ↦ z * z ^ d := by ext z; ring
    rw [hpow, fwdDiff_iter_one_mul_apply, zero_mul, zero_add]
    cases k with
    | zero => simp
    | succ k =>
      have hshift : Δ_[(1 : ℤ)]^[k] (fun z : ℤ ↦ z ^ d) 1 =
          Δ_[(1 : ℤ)]^[k] (fun z : ℤ ↦ z ^ d) 0 + Δ_[(1 : ℤ)]^[k + 1] (fun z : ℤ ↦ z ^ d) 0 := by
        have h := congr_fun (iterate_succ_apply' (Δ_[(1 : ℤ)]) k (fun z : ℤ ↦ z ^ d)) 0
        rw [fwdDiff_apply, zero_add] at h
        exact (sub_eq_iff_eq_add.mp h.symm).trans (add_comm _ _)
      rw [Nat.add_sub_cancel, zero_add, hshift]
      exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (ih k) (ih (k + 1)))

private lemma fwdDiff_iter_pow_zero_pos {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    0 < (Δ_[(1 : ℤ)]^[k] (fun z : ℤ ↦ z ^ d)) 0 := by
  induction d generalizing k with
  | zero => omega
  | succ d ih =>
    have hpow : (fun z : ℤ ↦ z ^ (d + 1)) = fun z : ℤ ↦ z * z ^ d := by ext z; ring
    rw [hpow, fwdDiff_iter_one_mul_apply, zero_mul, zero_add]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hshift : Δ_[(1 : ℤ)]^[k'] (fun z : ℤ ↦ z ^ d) 1 =
        Δ_[(1 : ℤ)]^[k'] (fun z : ℤ ↦ z ^ d) 0 + Δ_[(1 : ℤ)]^[k' + 1] (fun z : ℤ ↦ z ^ d) 0 := by
      have h := congr_fun (iterate_succ_apply' (Δ_[(1 : ℤ)]) k' (fun z : ℤ ↦ z ^ d)) 0
      rw [fwdDiff_apply, zero_add] at h
      exact (sub_eq_iff_eq_add.mp h.symm).trans (add_comm _ _)
    rw [Nat.add_sub_cancel, zero_add, hshift]
    refine mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k')) ?_
    cases k' with
    | zero =>
      cases d with
      | zero => simp
      | succ d =>
        exact add_pos_of_nonneg_of_pos (fwdDiff_iter_pow_zero_nonneg 0 (d + 1))
          (ih le_rfl (Nat.succ_pos d))
    | succ k'' =>
      exact add_pos_of_pos_of_nonneg (ih (Nat.succ_pos k'') (by omega))
        (fwdDiff_iter_pow_zero_nonneg (k'' + 2) d)

private lemma fwdDiff_iter_const_smul_fun {S Y G : Type*} [Monoid S] [AddCommMonoid Y]
    [AddCommGroup G] [DistribMulAction S G] (c : S) (h : Y) (f : Y → G) (n : ℕ) (y : Y) :
    Δ_[h]^[n] (fun x ↦ c • f x) y = c • Δ_[h]^[n] f y :=
  congr_fun (fwdDiff_iter_const_smul h c f n) y

private lemma fwdDiff_iter_choose_mul_rat (j i m : ℕ) (hm : i ≤ m) :
    (Δ_[(1 : ℕ)]^[m] (fun r : ℕ ↦ ((j * r).choose i : ℚ))) 0 =
      if i = m then (j : ℚ) ^ m else 0 := by
  by_cases hi0 : i = 0
  · subst hi0; cases m with
    | zero => simp
    | succ m => simp [fwdDiff_iter_const_succ]
  · by_cases hj0 : j = 0
    · subst hj0
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hch : (fun r : ℕ ↦ ((0 * r).choose (i' + 1) : ℚ)) = 0 := by ext r; simp
      rw [hch, fwdDiff_iter_zero_right, Pi.zero_apply]
      split_ifs with him
      · subst him; symm; exact zero_pow hi0
      · rfl
    · have hfac : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hjq : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
      let Q : ℚ[X] := (descPochhammer ℚ i).comp (C (j : ℚ) * X)
      let P : ℚ[X] := C (i.factorial : ℚ)⁻¹ * Q
      have hfun : (fun r : ℕ ↦ ((j * r).choose i : ℚ)) = P.eval ∘ ⇑(Nat.castAddMonoidHom ℚ) := by
        ext r; simp only [P, Q, Function.comp_apply, Nat.castAddMonoidHom, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk, eval_mul, eval_C, eval_comp, eval_X]
        rw [← Nat.cast_mul, descPochhammer_eval_eq_descFactorial,
          Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, inv_mul_cancel_left₀ hfac]
      have hQdeg : Q.natDegree = i := by
        rw [natDegree_comp, descPochhammer_natDegree ℚ i, natDegree_C_mul_X _ hjq, mul_one]
      have hPdeg : P.natDegree = i := by rw [natDegree_C_mul (inv_ne_zero hfac), hQdeg]
      rw [hfun, fwdDiff_iter_comp_addMonoidHom 1 m _ (Nat.castAddMonoidHom ℚ)]
      simp only [Nat.castAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Nat.cast_one,
        Function.comp_apply, Nat.cast_zero]
      rcases lt_or_eq_of_le hm with hlt | rfl
      · simp [ne_of_lt hlt, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (hPdeg.trans_lt hlt)]
      · have hlead : P.leadingCoeff = (i.factorial : ℚ)⁻¹ * (j : ℚ) ^ i := by
          rw [leadingCoeff_mul, leadingCoeff_C,
            leadingCoeff_comp (by rw [natDegree_C_mul_X _ hjq]; exact one_ne_zero),
            (monic_descPochhammer ℚ i).leadingCoeff, descPochhammer_natDegree ℚ i,
            leadingCoeff_C_mul_X, one_mul]
        have hdeg_eval := congr_fun P.fwdDiff_iter_degree_eq_factorial 0
        rw [hPdeg, hlead, Pi.smul_apply, Pi.natCast_apply, smul_eq_mul,
          mul_comm _ (i.factorial : ℚ), ← mul_assoc, mul_inv_cancel₀ hfac, one_mul] at hdeg_eval
        simp [hdeg_eval]

private lemma fwdDiff_iter_choose_mul_smul {B : Type*} [AddCommGroup B] [Module ℚ B]
    (j i m : ℕ) (hm : i ≤ m) (b : B) :
    (Δ_[(1 : ℕ)]^[m] (fun r : ℕ ↦ (j * r).choose i • b)) 0 =
      if i = m then (j ^ m) • b else 0 := by
  have hcast : (fun r : ℕ ↦ (j * r).choose i • b) =
      fun r : ℕ ↦ ((j * r).choose i : ℚ) • b := by ext r; rw [Nat.cast_smul_eq_nsmul]
  rw [hcast, fwdDiff_iter_smul_const_fun]; dsimp only
  rw [fwdDiff_iter_choose_mul_rat j i m hm]
  split_ifs
  · rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow]
  · exact zero_smul ℚ b

private lemma shift_nsmul_eq_sum_range_of_fwdDiff_iter_eq_zero {Y B : Type*} [AddCommMonoid Y]
    [AddCommGroup B] {k : ℕ} {g : Y → B} (hg : ∀ x u : Y, Δ_[u]^[k] g x = 0)
    (h : Y) (m : ℕ) (y : Y) : g (y + m • h) = ∑ i ∈ range k, m.choose i • Δ_[h]^[i] g y := by
  rw [shift_eq_sum_fwdDiff_iter h g m y]
  by_cases hmk : m < k
  · refine sum_subset (range_mono (by omega)) fun i _ him ↦ ?_
    have hlt : m < i := not_lt.mp fun hle ↦ him (mem_range.mpr (by omega))
    rw [Nat.choose_eq_zero_of_lt hlt, zero_smul]
  · refine (sum_subset (range_mono (by omega)) fun i _ hik ↦ ?_).symm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (mt mem_range.mpr hik))
    have hzero : Δ_[h]^[k + d] g = 0 := by
      rw [Nat.add_comm, iterate_add_apply, (funext fun z ↦ hg z h : Δ_[h]^[k] g = 0),
        fwdDiff_iter_zero_right]
    rw [hzero, Pi.zero_apply, smul_zero]

private lemma fwdDiff_fwdDiff_iter_eq_zero_of_fwdDiff_iter_eq_zero {Y B : Type*} [AddCommMonoid Y]
    [AddCommGroup B] [Module ℚ B] {k : ℕ} (hk : 1 ≤ k) {g : Y → B}
    (hg : ∀ x u : Y, Δ_[u]^[k] g x = 0) (v h x : Y) : Δ_[v] (Δ_[h]^[k - 1] g) x = 0 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simpa using hg x v
  · let c : ℕ → ℕ → B := fun i l ↦ Δ_[h]^[i] (Δ_[v]^[l] g) x
    have hc_iter : ∀ (l : ℕ) (y u : Y), Δ_[u]^[k] (Δ_[v]^[l] g) y = 0 := fun l y u ↦ by
      rw [fwdDiff_iter_comm, (funext fun z ↦ hg z u : Δ_[u]^[k] g = 0),
        fwdDiff_iter_zero_right, Pi.zero_apply]
    have hP : ∀ a b : ℕ, g (x + a • h + b • v) =
        ∑ i ∈ range k, ∑ l ∈ range k, a.choose i • b.choose l • c i l := by
      intro a b; rw [shift_nsmul_eq_sum_range_of_fwdDiff_iter_eq_zero hg v b (x + a • h)]
      trans ∑ l ∈ range k, b.choose l • ∑ i ∈ range k, a.choose i • c i l
      · exact sum_congr rfl fun l _ ↦ by
          rw [shift_nsmul_eq_sum_range_of_fwdDiff_iter_eq_zero (hc_iter l) h a x]
      · simp_rw [smul_sum]; rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ smul_comm _ _ _
    have hrel : ∀ r s : ℕ, ∑ i ∈ range k, ∑ l ∈ range k,
        (∑ j ∈ range (k + 1), ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) •
          ((j * r).choose i • (j * s).choose l • c i l)) = 0 := by
      intro r s; have hu := hg x (r • h + s • v); rw [fwdDiff_iter_eq_sum_shift] at hu
      have hterm : ∀ j : ℕ, x + j • (r • h + s • v) = x + (j * r) • h + (j * s) • v :=
        fun j ↦ by rw [smul_add, mul_smul, mul_smul, add_assoc]
      simp_rw [hterm, hP, smul_sum] at hu; rw [sum_comm] at hu
      exact (sum_congr rfl fun _ _ ↦ sum_comm).trans hu
    have hfull : ∀ s : ℕ, ∑ l' ∈ range k,
        (∑ j ∈ range (k + 1), ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) •
          (j ^ (k - 1) • (j * s).choose l' • c (k - 1) l')) = 0 := by
      intro s; have hdr := congr_fun (congr_arg (Δ_[(1 : ℕ)]^[k - 1])
        (funext (fun r ↦ hrel r s) : _ = (0 : ℕ → B))) 0
      rw [fwdDiff_iter_zero_right, Pi.zero_apply, fwdDiff_iter_sum_apply,
        sum_eq_single (k - 1)] at hdr
      · rw [fwdDiff_iter_sum_apply] at hdr
        refine (sum_congr rfl fun l' _ ↦ ?_).symm.trans hdr
        rw [fwdDiff_iter_sum_apply]; refine sum_congr rfl fun j _ ↦ ?_
        rw [fwdDiff_iter_const_smul_fun, fwdDiff_iter_choose_mul_smul _ _ _ le_rfl]
        simp only [↓reduceIte]
      · intro i hi hne
        have hilt : i < k - 1 := by have := mem_range.mp hi; omega
        rw [fwdDiff_iter_sum_apply]; refine sum_eq_zero fun l' _ ↦ ?_
        rw [fwdDiff_iter_sum_apply]; refine sum_eq_zero fun j _ ↦ ?_
        rw [fwdDiff_iter_const_smul_fun, fwdDiff_iter_choose_mul_smul _ _ _ hilt.le]
        simp only [ne_of_lt hilt, ↓reduceIte, smul_zero]
      · exact fun hmem ↦ absurd (mem_range.mpr (by omega)) hmem
    have hvan : ∀ m < k, ∀ l : ℕ, 1 ≤ l → l < k → k - m ≤ l → c (k - 1) l = 0 := by
      intro m hm; induction m with
      | zero => intro l _ hlk hlge; omega
      | succ m ih =>
        intro l hl1 hlk hlge; by_cases hgt : k - m ≤ l
        · exact ih (Nat.lt_of_succ_lt hm) l hl1 hlk hgt
        · have hstep1 : ∀ s : ℕ, ∑ l' ∈ range (l + 1),
              (∑ j ∈ range (k + 1), ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) •
                (j ^ (k - 1) • (j * s).choose l' • c (k - 1) l')) = 0 := by
            intro s; rw [← hfull s]
            refine sum_subset (range_mono (by omega)) fun l' hl' hnot ↦ ?_
            have hl'gt : l < l' := not_lt.mp fun hle ↦ hnot (mem_range.mpr hle)
            simp [ih (Nat.lt_of_succ_lt hm) l' (by omega) (mem_range.mp hl') (by omega)]
          have hs_zero := congr_fun (congr_arg (Δ_[(1 : ℕ)]^[l])
            (funext hstep1 : _ = (0 : ℕ → B))) 0
          rw [fwdDiff_iter_zero_right, Pi.zero_apply, fwdDiff_iter_sum_apply,
            sum_eq_single l] at hs_zero
          · rw [fwdDiff_iter_sum_apply] at hs_zero
            have hsimp : ∑ j ∈ range (k + 1), (Δ_[(1 : ℕ)]^[l] (fun s : ℕ ↦
                ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) •
                  (j ^ (k - 1) • (j * s).choose l • c (k - 1) l))) 0 =
                ((Δ_[(1 : ℤ)]^[k] (fun z : ℤ ↦ z ^ (k - 1 + l))) 0) • c (k - 1) l := by
              rw [fwdDiff_iter_eq_sum_shift, sum_smul]; refine sum_congr rfl fun j _ ↦ ?_
              rw [fwdDiff_iter_const_smul_fun, fwdDiff_iter_const_smul_fun,
                fwdDiff_iter_choose_mul_smul _ _ _ le_rfl]
              simp only [↓reduceIte, zero_add, nsmul_one]
              rw [smul_smul, ← pow_add, ← natCast_zsmul, Nat.cast_pow, smul_smul, smul_eq_mul]
            rw [hsimp] at hs_zero
            have hpos := fwdDiff_iter_pow_zero_pos hk (d := k - 1 + l) (by omega)
            have hqne : (((Δ_[(1 : ℤ)]^[k] (fun z : ℤ ↦ z ^ (k - 1 + l))) 0 : ℤ) : ℚ) ≠ 0 :=
              Int.cast_ne_zero.mpr (ne_of_gt hpos)
            have hrat : (((Δ_[(1 : ℤ)]^[k] (fun z : ℤ ↦ z ^ (k - 1 + l))) 0 : ℤ) : ℚ) •
                c (k - 1) l = 0 := by simpa [Int.cast_smul_eq_zsmul] using hs_zero
            simpa [inv_smul_smul₀ hqne] using
              congr_arg ((((Δ_[(1 : ℤ)]^[k] (fun z : ℤ ↦ z ^ (k - 1 + l))) 0 : ℤ) : ℚ)⁻¹ • ·) hrat
          · intro l' hl' hne
            have hllt : l' < l := by have := mem_range.mp hl'; omega
            rw [fwdDiff_iter_sum_apply]; refine sum_eq_zero fun j _ ↦ ?_
            rw [fwdDiff_iter_const_smul_fun, fwdDiff_iter_const_smul_fun,
              fwdDiff_iter_choose_mul_smul _ _ _ hllt.le]
            simp only [ne_of_lt hllt, ↓reduceIte, smul_zero]
          · exact fun hmem ↦ absurd (mem_range.mpr (Nat.lt_succ_self l)) hmem
    have hc1 : c (k - 1) 1 = 0 := hvan (k - 1) (by omega) 1 le_rfl hk2 (by omega)
    have hcomm : Δ_[v] (Δ_[h]^[k - 1] g) x = c (k - 1) 1 := by
      simpa [c] using congr_fun (fwdDiff_iter_comm v h 1 (k - 1) g) x
    rw [hcomm, hc1]

/-- **Djoković–Mazur–Orlicz polarization**: if `Δ_[h]^[d + 1] f = 0` into a `ℚ`-module `B`, then
`f` is a group polynomial of degree `≤ d`. -/
theorem isGroupPolynomialOfDegLe_of_forall_fwdDiff_iter_eq_zero {Y B : Type*} [AddCommMonoid Y]
    [AddCommGroup B] [Module ℚ B] {d : ℕ} {f : Y → B}
    (hf : ∀ x h : Y, Δ_[h]^[d + 1] f x = 0) : IsGroupPolynomialOfDegLe d f := by
  suffices hstep : ∀ m ≤ d + 1, ∀ hs : List Y, hs.length = m →
      ∀ x u : Y, Δ_[u]^[d + 1 - m] (TauCeti.fwdDiffList hs f) x = 0 by
    rw [isGroupPolynomialOfDegLe_iff]; intro hs hlen; ext x
    simpa using hstep (d + 1) le_rfl hs hlen x 0
  intro m hm; induction m with
  | zero =>
    intro hs hlen x u; obtain rfl := List.eq_nil_of_length_eq_zero hlen
    rw [TauCeti.fwdDiffList_nil]; exact hf x u
  | succ m ih =>
    intro hs hlen x u; cases hs with
    | nil => cases hlen
    | cons v tl =>
      have hg := ih (Nat.le_of_succ_le hm) tl (Nat.succ.inj hlen)
      have hsub : d + 1 - (m + 1) = (d + 1 - m) - 1 := by omega
      rw [TauCeti.fwdDiffList_cons, hsub]
      have hcomm := congr_fun (fwdDiff_iter_comm u v ((d + 1 - m) - 1) 1
        (TauCeti.fwdDiffList tl f)) x
      simpa using hcomm.trans
        (fwdDiff_fwdDiff_iter_eq_zero_of_fwdDiff_iter_eq_zero (by omega) hg v u x)

private lemma list_perm_ofFn_comp {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n → α) :
    (List.ofFn (h ∘ σ)).Perm (List.ofFn h) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
  refine List.Perm.map h ((List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective)
    (List.nodup_finRange n)).mpr fun i ↦ ?_)
  simp only [List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨σ.symm i, σ.apply_symm_apply i⟩⟩

private lemma list_eq_ofFn_get_finCongr {α : Type*} {n : ℕ} (l : List α) (hl : l.length = n) :
    l = List.ofFn (l.get ∘ finCongr hl.symm) := by cases hl; exact (List.ofFn_get l).symm

/-- **Djoković–Mazur–Orlicz representation**: every group polynomial `f : V → B` of degree `≤ d`
from an abelian group `V` into a `ℚ`-module `B` is a generalized polynomial of degree `≤ d`. -/
theorem IsGroupPolynomialOfDegLe.isGeneralizedPolynomialOfDegLe {V B : Type*} [AddCommGroup V]
    [AddCommGroup B] [Module ℚ B] {d : ℕ} {f : V → B}
    (hf : IsGroupPolynomialOfDegLe d f) : IsGeneralizedPolynomialOfDegLe d f := by
  induction d generalizing f with
  | zero =>
    refine isGeneralizedPolynomialOfDegLe_zero_iff.mpr ⟨f 0, fun x ↦ ?_⟩
    have h0 := congr_fun (isGroupPolynomialOfDegLe_zero_iff.mp hf x) 0
    simp only [fwdDiff_apply, zero_add, Pi.zero_apply] at h0; exact sub_eq_zero.mp h0
  | succ d ih =>
    let A : (Fin (d + 1) → V) → B := fun h ↦ TauCeti.fwdDiffList (List.ofFn h) f 0
    have hconst : ∀ (h : Fin (d + 1) → V) (x : V),
        TauCeti.fwdDiffList (List.ofFn h) f x = A h := by
      intro h x
      have h0 := congr_fun (isGroupPolynomialOfDegLe_iff.mp hf (x :: List.ofFn h) (by simp)) 0
      rw [TauCeti.fwdDiffList_cons, fwdDiff_apply, zero_add, Pi.zero_apply, sub_eq_zero] at h0
      exact h0
    have hperm : ∀ (σ : Equiv.Perm (Fin (d + 1))) (h : Fin (d + 1) → V), A (h ∘ σ) = A h :=
      fun σ h ↦ congr_fun (TauCeti.fwdDiffList_eq_of_perm (list_perm_ofFn_comp σ h) f) 0
    have hmulti : IsMultiadditive A := by
      intro v i x y; let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 i
      have hrew : ∀ u : V, A (Function.update v i u) =
          Δ_[u] (TauCeti.fwdDiffList (List.ofFn fun j : Fin d ↦ (v ∘ σ) j.succ) f) 0 := by
        intro u
        have hcomp : Function.update v i u ∘ σ = Fin.cons u (fun j : Fin d ↦ (v ∘ σ) j.succ) := by
          ext k; refine Fin.cases (by simp [σ]) (fun j ↦ ?_) k
          have hne : σ j.succ ≠ i := fun heq ↦ Fin.succ_ne_zero j
            (σ.injective (heq.trans (Equiv.swap_apply_left 0 i).symm))
          simp [Function.update_of_ne hne]
        rw [← hperm σ (Function.update v i u), hcomp]
        dsimp only [A]; rw [List.ofFn_succ, TauCeti.fwdDiffList_cons]; rfl
      have hadd : ∀ g : V → B, Δ_[x + y] g 0 = Δ_[x] g y + Δ_[y] g 0 := fun g ↦ by
        simp only [fwdDiff_apply, zero_add, add_comm x y]; abel
      rw [hrew (x + y), hrew x, hrew y, hadd]
      have htop : Δ_[y] (Δ_[x] (TauCeti.fwdDiffList
          (List.ofFn fun j : Fin d ↦ (v ∘ σ) j.succ) f)) 0 = 0 := by
        have hlen := isGroupPolynomialOfDegLe_iff.mp hf
          (y :: x :: List.ofFn fun j : Fin d ↦ (v ∘ σ) j.succ) (by simp)
        simpa [TauCeti.fwdDiffList_cons] using congr_fun hlen 0
      rw [fwdDiff_apply, zero_add, sub_eq_zero] at htop; rw [htop]
    let a_top : MultilinearMap (RingHom.id ℤ) (fun _ : Fin (d + 1) ↦ V) B :=
      ((d + 1).factorial : ℚ)⁻¹ • hmulti.toMultilinearMap
    have ha_top_symm : a_top.IsSymmetric :=
      (hmulti.isSymmetric_toMultilinearMap_iff.mpr hperm).smul _
    have hdiff_eq : ∀ h : Fin (d + 1) → V,
        TauCeti.fwdDiffList (List.ofFn h) a_top.evalDiag = TauCeti.fwdDiffList (List.ofFn h) f := by
      intro h; ext x; have hfac : ((d + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [ha_top_symm.fwdDiffList_ofFn_evalDiag h x, hconst h x]
      simp [a_top, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ hfac]
    have hf'_deg : IsGroupPolynomialOfDegLe d (f - a_top.evalDiag) :=
      isGroupPolynomialOfDegLe_iff.mpr fun hs hlen ↦ by
        rw [TauCeti.fwdDiffList_sub, list_eq_ofFn_get_finCongr hs hlen, hdiff_eq, sub_self]
    obtain ⟨a₀, a, ha, hf'⟩ := ih hf'_deg
    refine ⟨a₀, Fin.snoc a (a_top.domDomCongr (finCongr (by simp))), fun j ↦ ?_, fun x ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.snoc_last]; exact ha_top_symm.domDomCongr _
      · simpa [Fin.snoc_castSucc] using ha i
    · have hfx : f x = (f - a_top.evalDiag) x + a_top.evalDiag x := by simp
      rw [hfx, hf' x, Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, add_assoc]

/-- For a generalized polynomial `f : V → B` of exact degree `m ≥ 1` with values in a `ℚ`-module,
`GroupPolynomial.groupPolynomialDegree` equals `m`. -/
theorem IsGeneralizedPolynomialOfDeg.groupPolynomialDegree_eq {V B : Type*} [AddCommGroup V]
    [AddCommGroup B] [Module ℚ B] {m : ℕ} {f : V → B}
    (hf : IsGeneralizedPolynomialOfDeg m f) : groupPolynomialDegree f = m := by
  have hgp_le := hf.isGeneralizedPolynomialOfDegLe.isGroupPolynomialOfDegLe
  apply le_antisymm hgp_le.groupPolynomialDegree_le; by_contra hlt
  have hm1 : 1 ≤ m := hf.1; have hdeg_le : groupPolynomialDegree f ≤ m - 1 := by omega
  exact hf.not_isGeneralizedPolynomialOfDegLe_pred
    (IsGroupPolynomialOfDegLe.isGeneralizedPolynomialOfDegLe
      (hgp_le.isGroupPolynomial.groupPolynomialDegree_le_iff.mp hdeg_le))

/-- Pointwise tuple characterization of `GroupPolynomial.IsGroupPolynomialOfDegLe`. -/
theorem isGroupPolynomialOfDegLe_iff_forall_fwdDiffList_ofFn_eq_zero {Y G : Type*}
    [AddCommMonoid Y] [AddCommGroup G] {d : ℕ} {f : Y → G} : IsGroupPolynomialOfDegLe d f ↔
      ∀ (h : Fin (d + 1) → Y) (x : Y), TauCeti.fwdDiffList (List.ofFn h) f x = 0 := by
  rw [isGroupPolynomialOfDegLe_iff]
  refine ⟨fun hf h x ↦ congr_fun (hf (List.ofFn h) (by simp)) x, fun hf hs hlen ↦ ?_⟩
  ext x; rw [list_eq_ofFn_get_finCongr hs hlen]; exact hf _ x

/-- **Djoković–Mazur–Orlicz Theorem** (degree-`d` form): for `f : V → B` into a `ℚ`-module `B`,
vanishing `(d + 1)`-st constant-step differences, vanishing `(d + 1)`-tuple mixed differences,
`IsGroupPolynomialOfDegLe d f`, and `IsGeneralizedPolynomialOfDegLe d f` are equivalent. -/
theorem djokovic_succ_tfae {V B : Type*} [AddCommGroup V] [AddCommGroup B] [Module ℚ B]
    (d : ℕ) (f : V → B) : List.TFAE [∀ x h : V, Δ_[h]^[d + 1] f x = 0,
      ∀ (h : Fin (d + 1) → V) (x : V), TauCeti.fwdDiffList (List.ofFn h) f x = 0,
      IsGroupPolynomialOfDegLe d f, IsGeneralizedPolynomialOfDegLe d f] := by
  tfae_have 1 → 3 := isGroupPolynomialOfDegLe_of_forall_fwdDiff_iter_eq_zero
  tfae_have 3 → 2 := isGroupPolynomialOfDegLe_iff_forall_fwdDiffList_ofFn_eq_zero.mp
  tfae_have 2 → 3 := isGroupPolynomialOfDegLe_iff_forall_fwdDiffList_ofFn_eq_zero.mpr
  tfae_have 3 → 4 := IsGroupPolynomialOfDegLe.isGeneralizedPolynomialOfDegLe
  tfae_have 4 → 3 := IsGeneralizedPolynomialOfDegLe.isGroupPolynomialOfDegLe
  tfae_have 3 → 1 := fun hf x h ↦ hf.fwdDiff_iter_apply_eq_zero x h
  tfae_finish

/-- Into a `ℚ`-module `B`, `f : Y → B` has group polynomial degree `≤ d` iff all `(d + 1)`-st
constant-step forward differences vanish. -/
theorem isGroupPolynomialOfDegLe_iff_forall_fwdDiff_iter_eq_zero {Y B : Type*}
    [AddCommMonoid Y] [AddCommGroup B] [Module ℚ B] {d : ℕ} {f : Y → B} :
    IsGroupPolynomialOfDegLe d f ↔ ∀ x h : Y, Δ_[h]^[d + 1] f x = 0 :=
  ⟨fun hf x h ↦ hf.fwdDiff_iter_apply_eq_zero x h,
    isGroupPolynomialOfDegLe_of_forall_fwdDiff_iter_eq_zero⟩

/-- Between an abelian group `V` and a `ℚ`-module `B`, generalized polynomials of degree at most
`d` coincide with group polynomials of degree at most `d`. -/
theorem isGeneralizedPolynomialOfDegLe_iff_isGroupPolynomialOfDegLe {V B : Type*}
    [AddCommGroup V] [AddCommGroup B] [Module ℚ B] {d : ℕ} {f : V → B} :
    IsGeneralizedPolynomialOfDegLe d f ↔ IsGroupPolynomialOfDegLe d f :=
  ⟨IsGeneralizedPolynomialOfDegLe.isGroupPolynomialOfDegLe,
    IsGroupPolynomialOfDegLe.isGeneralizedPolynomialOfDegLe⟩

/-- Between an abelian group `V` and a `ℚ`-module `B`, `f` is a generalized polynomial of degree
`≤ d` iff all `(d + 1)`-st constant-step forward differences vanish. -/
theorem isGeneralizedPolynomialOfDegLe_iff_forall_fwdDiff_iter_eq_zero {V B : Type*}
    [AddCommGroup V] [AddCommGroup B] [Module ℚ B] {d : ℕ} {f : V → B} :
    IsGeneralizedPolynomialOfDegLe d f ↔ ∀ x h : V, Δ_[h]^[d + 1] f x = 0 :=
  isGeneralizedPolynomialOfDegLe_iff_isGroupPolynomialOfDegLe.trans
    isGroupPolynomialOfDegLe_iff_forall_fwdDiff_iter_eq_zero

/-- **Djoković–Mazur–Orlicz Theorem** (order-`n` form, `n ≥ 1`): for `f : V → B` into a `ℚ`-module,
vanishing `n`-th constant-step or mixed differences, `IsGroupPolynomialOfDegLe (n - 1) f`, and
`IsGeneralizedPolynomialOfDegLe (n - 1) f` are equivalent. -/
theorem djokovic_tfae {V B : Type*} [AddCommGroup V] [AddCommGroup B] [Module ℚ B]
    {n : ℕ} (hn : 1 ≤ n) (f : V → B) : List.TFAE [∀ x h : V, Δ_[h]^[n] f x = 0,
      ∀ (h : Fin n → V) (x : V), TauCeti.fwdDiffList (List.ofFn h) f x = 0,
      ∀ l : List V, l.length = n → TauCeti.fwdDiffList l f = 0,
      IsGroupPolynomialOfDegLe (n - 1) f,
      IsGeneralizedPolynomialOfDegLe (n - 1) f] := by
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  tfae_have 1 → 4 := fun h ↦ isGroupPolynomialOfDegLe_of_forall_fwdDiff_iter_eq_zero (hn_eq ▸ h)
  tfae_have 4 → 3 := fun h l hl ↦ isGroupPolynomialOfDegLe_iff.mp h l (hn_eq.symm ▸ hl)
  tfae_have 3 → 2 := fun h u x ↦ congr_fun (h (List.ofFn u) List.length_ofFn) x
  tfae_have 2 → 4 := fun h ↦ isGroupPolynomialOfDegLe_iff.mpr fun l hl ↦ by
    ext x; rw [list_eq_ofFn_get_finCongr l (hn_eq ▸ hl)]; exact h _ x
  tfae_have 4 ↔ 5 := isGeneralizedPolynomialOfDegLe_iff_isGroupPolynomialOfDegLe.symm
  tfae_have 4 → 1 := fun h x u ↦ hn_eq ▸ h.fwdDiff_iter_apply_eq_zero x u
  tfae_finish

/-- If `f x = a₀ + ∑ j : Fin d, (a j).evalDiag x` and `f 0 = 0`, then `a₀ = 0` and
`f x = ∑ j : Fin d, (a j).evalDiag x`. -/
theorem eq_sum_evalDiag_of_apply_zero {V B : Type*} [AddCommGroup V] [AddCommGroup B] {d : ℕ}
    {f : V → B} {a₀ : B}
    {a : ∀ j : Fin d, MultilinearMap (RingHom.id ℤ) (fun _ : Fin (j.val + 1) ↦ V) B}
    (hfeq : ∀ x : V, f x = a₀ + ∑ j : Fin d, (a j).evalDiag x) (hf0 : f 0 = 0) (x : V) :
    f x = ∑ j : Fin d, (a j).evalDiag x := by
  have ha₀ : a₀ = 0 := by
    have h0 := hfeq 0
    simp only [hf0, MultilinearMap.evalDiag_zero_of_pos (Nat.succ_pos _), sum_const_zero,
      add_zero] at h0; exact h0.symm
  simpa [ha₀] using hfeq x

private lemma rat_smul_sub_evalDiag_eq_zero {V B F : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup B] [Field F] [CharZero F] [Module F B]
    {d : ℕ} {f : V → B} {q : ℚ} {c : F}
    {a : ∀ j : Fin d, MultilinearMap (RingHom.id ℤ) (fun _ : Fin (j.val + 1) ↦ V) B}
    (hfeq : ∀ x : V, f x = ∑ j : Fin d, (a j).evalDiag x)
    (heig : ∀ x : V, f (q • x) = c • f x) (j : Fin d) (x : V) :
    ((q : F) ^ (j.val + 1) - c) • (a j).evalDiag x = 0 := by
  let : Module ℚ B := Module.compHom B (Rat.castHom F)
  have hqsmul : ∀ (r : ℚ) (b : B), r • b = (r : F) • b := fun _ _ ↦ rfl
  have hzsmul : ∀ (m : ℤ) (b : B), (m : ℚ) • b = m • b := fun m b ↦ by
    rw [hqsmul, Rat.cast_intCast, Int.cast_smul_eq_zsmul]
  have hfeq0 : ∀ y : V, f y = (0 : B) + ∑ i : Fin d, (a i).evalDiag y :=
    fun y ↦ by rw [zero_add, hfeq y]
  have hpoly : ∀ n : ℤ,
      ∑ i : Fin d, (n ^ (i.val + 1)) • (((q : F) ^ (i.val + 1) - c) • (a i).evalDiag x) = 0 := by
    intro n; have hnx := heig ((n : ℚ) • x)
    rw [smul_comm q (n : ℚ) x, eval_rat_smul_eq_sum hfeq0 (n : ℚ) (q • x),
      eval_rat_smul_eq_sum hfeq0 (n : ℚ) x, zero_add, zero_add, smul_sum] at hnx
    have hdiff := sub_eq_zero.mpr hnx; rw [← sum_sub_distrib] at hdiff; rw [← hdiff]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [(a i).evalDiag_rat_smul q x, ← Int.cast_pow n (i.val + 1), hzsmul, hzsmul,
      hqsmul (q ^ (i.val + 1)), Rat.cast_pow, smul_comm c, sub_smul, smul_sub]
  exact eq_zero_of_sum_zpow_smul_eq_zero hpoly j

/-- For a nonzero generalized polynomial `f : V → B` of degree `≤ d` into an `F`-vector space
(`CharZero F`) with `f 0 = 0` and `f (q • x) = c • f x`, `c = (q : F) ^ k` for some `1 ≤ k ≤ d`. -/
theorem IsGeneralizedPolynomialOfDegLe.exists_eq_pow_of_rat_smul_eq {V B F : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup B] [Field F] [CharZero F] [Module F B]
    {d : ℕ} {f : V → B} {q : ℚ} {c : F}
    (hf : IsGeneralizedPolynomialOfDegLe d f) (hf0 : f 0 = 0) (hf_ne : f ≠ 0)
    (heig : ∀ x : V, f (q • x) = c • f x) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ d ∧ c = (q : F) ^ k := by
  obtain ⟨a₀, a, _, hfeq⟩ := hf; have hfeq' := eq_sum_evalDiag_of_apply_zero hfeq hf0
  have hex : ∃ j : Fin d, ∃ x : V, (a j).evalDiag x ≠ 0 := by
    by_contra! hall; apply hf_ne; ext x; rw [hfeq' x]; exact sum_eq_zero fun j _ ↦ hall j x
  obtain ⟨j, x, hjx⟩ := hex; have hsc : (q : F) ^ (j.val + 1) - c = 0 := by
    by_contra hne; have h0 := rat_smul_sub_evalDiag_eq_zero hfeq' heig j x
    exact hjx (by simpa [inv_smul_smul₀ hne] using congr_arg (((q : F) ^ (j.val + 1) - c)⁻¹ • ·) h0)
  exact ⟨j.val + 1, Nat.succ_pos j.val, j.isLt, (sub_eq_zero.mp hsc).symm⟩

/-- **Rational-eigenfunction monomial collapse**: if `f : V → B` is a nonzero generalized
polynomial of degree at most `d` with `f 0 = 0` and `f (q • x) = c • f x`, and `(q : F) ^ j ≠ c`
for every `j ∈ {1, …, d} \ {k}` (`1 ≤ k ≤ d`), then `f` is a monomial function of degree `k`. -/
theorem IsGeneralizedPolynomialOfDegLe.isMonomialOfDegree_of_rat_smul_eq {V B F : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup B] [Field F] [CharZero F] [Module F B]
    {d k : ℕ} {f : V → B} {q : ℚ} {c : F}
    (hf : IsGeneralizedPolynomialOfDegLe d f) (hf0 : f 0 = 0) (hf_ne : f ≠ 0)
    (heig : ∀ x : V, f (q • x) = c • f x) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (hsep : ∀ j : ℕ, 1 ≤ j → j ≤ d → j ≠ k → (q : F) ^ j ≠ c) : IsMonomialOfDegree k f := by
  obtain ⟨a₀, a, ha, hfeq⟩ := hf; have hfeq' := eq_sum_evalDiag_of_apply_zero hfeq hf0
  let j₀ : Fin d := ⟨k - 1, by omega⟩; have hj₀ : j₀.val + 1 = k := by dsimp [j₀]; omega
  let a_k : MultilinearMap (RingHom.id ℤ) (fun _ : Fin k ↦ V) B :=
    (a j₀).domDomCongr (finCongr hj₀)
  refine ⟨hk1, hf_ne, a_k, (ha j₀).domDomCongr _, ?_⟩; ext x; rw [hfeq' x, sum_eq_single j₀]
  · simp [a_k]
  · intro j _ hjne
    have hj_ne_k : j.val + 1 ≠ k := fun heq ↦ hjne (Fin.ext (by dsimp [j₀]; omega))
    have hpow_ne : (q : F) ^ (j.val + 1) - c ≠ 0 :=
      sub_ne_zero.mpr (hsep (j.val + 1) (Nat.succ_pos j.val) j.isLt hj_ne_k)
    have h0 := rat_smul_sub_evalDiag_eq_zero hfeq' heig j x
    simpa [inv_smul_smul₀ hpow_ne] using congr_arg (((q : F) ^ (j.val + 1) - c)⁻¹ • ·) h0
  · intro hmem; exact absurd (mem_univ j₀) hmem

end GroupPolynomial
end DjokovicTheorem

end PaperLib
