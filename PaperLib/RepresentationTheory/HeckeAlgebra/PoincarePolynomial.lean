/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import TauCeti.GroupTheory.Coxeter.Geometric.Basic
public import TauCeti.GroupTheory.Perm.Poincare
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Explicit Coxeter Poincaré Polynomials and Root Characterizations

This module establishes positivity and evaluation properties, explicit quantum-factorial and
dihedral product formulas, and root-of-unity characterizations for the Poincaré polynomials of
finite Coxeter systems, built on top of `TauCeti.poincarePolynomial`,
`TauCeti.permCoxeterSystem`, `QAnalogue.polyQInt`, `QAnalogue.polyQFactorial`, and
`DihedralGroup`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `CoxeterSystem.mulEquivDihedralGroupOfRankTwo`: the canonical isomorphism
  `DihedralGroup (M 0 1) ≃* W` for any rank-two Coxeter system `cs : CoxeterSystem M W`.
* `CoxeterSystem.dihedralCoxeterSystem`: the canonical dihedral Coxeter system
  `CoxeterSystem (CoxeterMatrix.I k) (DihedralGroup (k + 2))`.

## Main results

* `QAnalogue.aeval_polyQInt_eq_zero_iff_pow_eq_one` and
  `QAnalogue.pow_eq_one_of_aeval_polyQInt_eq_zero`: root-of-unity characterizations for
  `QAnalogue.polyQInt ℤ k`.
* `CoxeterSystem.one_le_aeval_poincarePolynomial`, `CoxeterSystem.aeval_poincarePolynomial_pos`,
  `CoxeterSystem.aeval_poincarePolynomial_pos_of_nonneg`: positivity of `W(q)` at nonnegative
  parameters in any strictly ordered commutative ring.
* `CoxeterSystem.poincarePolynomial_permCoxeterSystem` and
  `CoxeterSystem.isRootOfUnity_of_aeval_poincarePolynomial_perm_eq_zero`: explicit quantum
  factorial formula `P_{S_n}(q) = [n]_q! = ∏_{k < n} [k + 1]_q` and root-of-unity
  characterization for type `A_{n - 1}`.
* `CoxeterSystem.poincarePolynomial_of_rankTwo` and `CoxeterSystem.poincarePolynomial_dihedral`:
  uniform rank-two formula `W(q) = (1 + q) [m]_q` for every finite rank-two Coxeter system with
  off-diagonal entry `m = M 0 1`.
* `CoxeterSystem.poincarePolynomial_B2`, `CoxeterSystem.poincarePolynomial_G2`, and their root
  characterizations `CoxeterSystem.aeval_poincarePolynomial_B2_eq_zero_iff` and
  `CoxeterSystem.aeval_poincarePolynomial_G2_eq_zero_iff`.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press, 1990,
  doi:10.1017/cbo9780511623646.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics
  231, Springer, 2005, ISBN 978-3540-442387.
* M. Geck and G. Pfeiffer, *Characters of Finite Coxeter Groups and Iwahori-Hecke Algebras*,
  Oxford University Press, 2000, doi:10.1093/oso/9780198502500.001.0001.
* N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 4–6*, Springer, 2002, ISBN 3-540-42650-7.
* Gennadiy Ilyuta, *The generalized Gassert-Shor formula as combinatorial Stokes theorem*,
  arXiv:2012.11505 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace QAnalogue

/-! ### Roots of quantum integer polynomials -/

section QuantumIntegerRoots

/-- Over an integral domain, for `q ≠ 1`, `q` is a root of `QAnalogue.polyQInt ℤ k` iff
`q^k = 1`. -/
theorem aeval_polyQInt_eq_zero_iff_pow_eq_one {K : Type*} [CommRing K] [IsDomain K]
    {q : K} (hq : q ≠ 1) (k : ℕ) :
    Polynomial.aeval q (polyQInt ℤ k) = 0 ↔ q ^ k = 1 := by
  rw [aeval_polyQInt]
  have hq' : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have hmul : qInt q k * (q - 1) = q ^ k - 1 := qInt_mul_sub_one q k
  constructor
  · intro h
    rw [h, zero_mul] at hmul
    exact sub_eq_zero.mp hmul.symm
  · intro h
    rw [h, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hq'

/-- Over a characteristic-zero integral domain, every root of `QAnalogue.polyQInt ℤ k` with
`k > 0` is a non-trivial `k`-th root of unity. -/
theorem pow_eq_one_of_aeval_polyQInt_eq_zero {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {q : K} {k : ℕ} (hk : 0 < k) (h : Polynomial.aeval q (polyQInt ℤ k) = 0) :
    q ^ k = 1 ∧ q ≠ 1 := by
  have hq1 : q ≠ 1 := by
    intro h1
    rw [h1, aeval_polyQInt, qInt_one_left] at h
    exact (Nat.cast_ne_zero.mpr hk.ne') h
  exact ⟨(aeval_polyQInt_eq_zero_iff_pow_eq_one hq1 k).mp h, hq1⟩

end QuantumIntegerRoots

end QAnalogue

namespace CoxeterSystem

private lemma coeff_polyQInt (k d : ℕ) :
    (QAnalogue.polyQInt ℤ k).coeff d = if d < k then 1 else 0 := by
  rw [QAnalogue.polyQInt_def, QAnalogue.qInt_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]

private lemma coeff_one_add_X_mul_polyQInt {m : ℕ} (hm : 0 < m) (d : ℕ) :
    ((1 + Polynomial.X) * QAnalogue.polyQInt ℤ m).coeff d =
      if d = 0 then 1 else if d < m then 2 else if d = m then 1 else 0 := by
  rw [add_mul, one_mul, Polynomial.coeff_add, coeff_polyQInt]
  cases d with
  | zero =>
    simp [hm]
  | succ d =>
    rw [Polynomial.coeff_X_mul, coeff_polyQInt]
    by_cases hlt : d + 1 < m
    · have hdm : d < m := by omega
      simp [hlt, hdm]
    · by_cases heq : d + 1 = m
      · have hdm : d < m := by omega
        simp [heq, hdm]
      · have hdm : ¬ d < m := by omega
        simp [hlt, heq, hdm]

/-! ### General evaluation and positivity of the Poincaré polynomial -/

section Positivity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Evaluating `TauCeti.poincarePolynomial cs` in any commutative ring `R` yields the length
generating sum `∑ w : W, q ^ cs.length w`. -/
theorem aeval_poincarePolynomial_eq_sum {R : Type*} [CommRing R] [Fintype W] (q : R) :
    Polynomial.aeval q (TauCeti.poincarePolynomial cs) = ∑ w : W, q ^ cs.length w := by
  rw [TauCeti.poincarePolynomial_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp

/-- In any strictly ordered commutative ring, `W(q) ≥ 1` for every `q ≥ 0`. -/
theorem one_le_aeval_poincarePolynomial {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite W] {q : R} (hq : 0 ≤ q) :
    1 ≤ Polynomial.aeval q (TauCeti.poincarePolynomial cs) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  rw [aeval_poincarePolynomial_eq_sum]
  have h1 : (1 : R) = q ^ cs.length (1 : W) := by simp
  rw [h1]
  exact Finset.single_le_sum (fun w _ ↦ pow_nonneg hq (cs.length w)) (Finset.mem_univ (1 : W))

/-- In any strictly ordered commutative ring, `W(q) > 0` for every `q ≥ 0`. -/
theorem aeval_poincarePolynomial_pos_of_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite W] {q : R} (hq : 0 ≤ q) :
    0 < Polynomial.aeval q (TauCeti.poincarePolynomial cs) :=
  lt_of_lt_of_le zero_lt_one (one_le_aeval_poincarePolynomial cs hq)

/-- In any strictly ordered commutative ring, `W(q) > 0` for every `q > 0`. -/
theorem aeval_poincarePolynomial_pos {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite W] {q : R} (hq : 0 < q) :
    0 < Polynomial.aeval q (TauCeti.poincarePolynomial cs) :=
  aeval_poincarePolynomial_pos_of_nonneg cs hq.le

/-- In any strictly ordered commutative ring, `W(q) ≥ 0` for every `q ≥ 0`. -/
theorem aeval_poincarePolynomial_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite W] {q : R} (hq : 0 ≤ q) :
    0 ≤ Polynomial.aeval q (TauCeti.poincarePolynomial cs) :=
  (aeval_poincarePolynomial_pos_of_nonneg cs hq).le

/-- In any strictly ordered commutative ring, `W(q) ≠ 0` for every `q ≥ 0`. -/
theorem aeval_poincarePolynomial_ne_zero_of_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite W] {q : R} (hq : 0 ≤ q) :
    Polynomial.aeval q (TauCeti.poincarePolynomial cs) ≠ 0 :=
  (aeval_poincarePolynomial_pos_of_nonneg cs hq).ne'

end Positivity

/-! ### Type `A_{n - 1}`: Poincaré polynomial of the symmetric group -/

section TypeA

private lemma polyQFactorial_eq_prod_range (n : ℕ) :
    QAnalogue.polyQFactorial ℤ n = ∏ k ∈ Finset.range n, QAnalogue.polyQInt ℤ (k + 1) := by
  rw [QAnalogue.polyQFactorial_def, QAnalogue.qFactorial_def]
  rfl

/-- The Poincaré polynomial of the symmetric group `S_n` (Coxeter type `A_{n - 1}`) is the
canonical quantum factorial `QAnalogue.polyQFactorial ℤ n = ∏_{k < n} [k + 1]_q`. -/
theorem poincarePolynomial_permCoxeterSystem (n : ℕ) :
    TauCeti.poincarePolynomial (TauCeti.permCoxeterSystem n) = QAnalogue.polyQFactorial ℤ n := by
  rw [TauCeti.poincarePolynomial_permCoxeterSystem, polyQFactorial_eq_prod_range]
  refine Finset.prod_nbij (· - 1) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_Icc, Finset.mem_range] at hd ⊢
    omega
  · intro d₁ hd₁ d₂ hd₂ h
    simp only [Finset.mem_coe, Finset.mem_Icc] at hd₁ hd₂
    dsimp only at h
    omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_range, Set.mem_image, Finset.mem_Icc] at hk ⊢
    exact ⟨k + 1, ⟨by omega, by omega⟩, by omega⟩
  · intro d hd
    simp only [Finset.mem_Icc] at hd
    have hEq : d - 1 + 1 = d := by omega
    rw [hEq, QAnalogue.polyQInt_def, QAnalogue.qInt_def]

/-- Over a characteristic-zero integral domain, every root of the Poincaré polynomial of `S_n` is
a non-trivial `k`-th root of unity for some `1 ≤ k ≤ n`. -/
theorem exists_pow_eq_one_of_aeval_poincarePolynomial_perm_eq_zero (n : ℕ)
    {K : Type*} [CommRing K] [IsDomain K] [CharZero K] {z : K}
    (hz : Polynomial.aeval z (TauCeti.poincarePolynomial (TauCeti.permCoxeterSystem n)) = 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ z ^ k = 1 ∧ z ≠ 1 := by
  rw [poincarePolynomial_permCoxeterSystem, polyQFactorial_eq_prod_range, map_prod,
    Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, hj, hjz⟩ := hz
  rw [Finset.mem_range] at hj
  obtain ⟨hpow, hne⟩ := QAnalogue.pow_eq_one_of_aeval_polyQInt_eq_zero (Nat.succ_pos j) hjz
  exact ⟨j + 1, Nat.succ_pos j, by omega, hpow, hne⟩

/-- Every complex root of the Poincaré polynomial of `S_n` is a non-trivial `k`-th root of unity
for some `1 ≤ k ≤ n`. -/
theorem isRootOfUnity_of_aeval_poincarePolynomial_perm_eq_zero (n : ℕ) {z : ℂ}
    (hz : Polynomial.aeval z (TauCeti.poincarePolynomial (TauCeti.permCoxeterSystem n)) = 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ z ^ k = 1 ∧ z ≠ 1 :=
  exists_pow_eq_one_of_aeval_poincarePolynomial_perm_eq_zero n hz

end TypeA

/-! ### Rank-two and dihedral Coxeter systems: types `I_2(m)`, `B_2`, and `G_2` -/

section RankTwoDihedral

/-- Type `A_2` coincides with the dihedral Coxeter matrix `I_2(3) = CoxeterMatrix.I 1`. -/
theorem coxeterMatrix_A_two_eq_I : CoxeterMatrix.A 2 = CoxeterMatrix.I 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Type `B_2` coincides with the dihedral Coxeter matrix `I_2(4) = CoxeterMatrix.I 2`. -/
theorem coxeterMatrix_B_two_eq_I : CoxeterMatrix.B 2 = CoxeterMatrix.I 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Type `G_2` coincides with the dihedral Coxeter matrix `I_2(6) = CoxeterMatrix.I 4`. -/
theorem coxeterMatrix_G2_eq_I : CoxeterMatrix.G₂ = CoxeterMatrix.I 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

variable {W : Type*} [Group W]

private theorem closure_pair_simple_eq_top {M : CoxeterMatrix (Fin 2)}
    (cs : CoxeterSystem M W) :
    Subgroup.closure ({cs.simple 0, cs.simple 1} : Set W) = ⊤ := by
  have hrange : ({cs.simple 0, cs.simple 1} : Set W) = Set.range cs.simple := by
    ext w
    simp [Fin.exists_fin_two, eq_comm]
  rw [hrange]
  exact cs.subgroupClosure_range_simple

/-- Every rank-two Coxeter group `cs : CoxeterSystem M W` (with `M : CoxeterMatrix (Fin 2)`) is
canonically isomorphic to `DihedralGroup (M 0 1)`, sending `sr 0 ↦ cs.simple 0` and
`sr 1 ↦ cs.simple 1`. -/
noncomputable def mulEquivDihedralGroupOfRankTwo {M : CoxeterMatrix (Fin 2)}
    (cs : CoxeterSystem M W) : DihedralGroup (M 0 1) ≃* W :=
  TauCeti.dihedralGroupMulEquiv
    (cs.simple_mul_simple_self 0)
    (cs.simple_mul_simple_self 1)
    (cs.simple_ne_one 0)
    (cs.simple_ne_one 1)
    (cs.orderOf_simple_mul_simple 0 1)
    (closure_pair_simple_eq_top cs)

/-- Unfolding equation for `mulEquivDihedralGroupOfRankTwo`. -/
theorem mulEquivDihedralGroupOfRankTwo_def {M : CoxeterMatrix (Fin 2)}
    (cs : CoxeterSystem M W) :
    mulEquivDihedralGroupOfRankTwo cs =
      TauCeti.dihedralGroupMulEquiv
        (cs.simple_mul_simple_self 0)
        (cs.simple_mul_simple_self 1)
        (cs.simple_ne_one 0)
        (cs.simple_ne_one 1)
        (cs.orderOf_simple_mul_simple 0 1)
        (by
          have hrange : ({cs.simple 0, cs.simple 1} : Set W) = Set.range cs.simple := by
            ext w; simp [Fin.exists_fin_two, eq_comm]
          rw [hrange]; exact cs.subgroupClosure_range_simple) := (rfl)

/-- `mulEquivDihedralGroupOfRankTwo cs` sends `DihedralGroup.sr 0` to `cs.simple 0`. -/
@[simp]
theorem mulEquivDihedralGroupOfRankTwo_sr_zero {M : CoxeterMatrix (Fin 2)}
    (cs : CoxeterSystem M W) :
    mulEquivDihedralGroupOfRankTwo cs (DihedralGroup.sr 0) = cs.simple 0 := by
  rw [mulEquivDihedralGroupOfRankTwo, TauCeti.dihedralGroupMulEquiv_apply,
    TauCeti.dihedralHom_sr]
  simp

private lemma simple_zero_mul_one_zpow_zmodCast_one {M : CoxeterMatrix (Fin 2)}
    (cs : CoxeterSystem M W) {m : ℕ} (hm : orderOf (cs.simple 0 * cs.simple 1) = m) :
    (cs.simple 0 * cs.simple 1) ^ (ZMod.cast (1 : ZMod m) : ℤ) =
      cs.simple 0 * cs.simple 1 := by
  conv_rhs => rw [← zpow_one (cs.simple 0 * cs.simple 1)]
  rw [zpow_eq_zpow_iff_modEq, hm, ← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_cast,
    Int.cast_one]

/-- `mulEquivDihedralGroupOfRankTwo cs` sends `DihedralGroup.sr 1` to `cs.simple 1`. -/
@[simp]
theorem mulEquivDihedralGroupOfRankTwo_sr_one {M : CoxeterMatrix (Fin 2)}
    (cs : CoxeterSystem M W) :
    mulEquivDihedralGroupOfRankTwo cs (DihedralGroup.sr 1) = cs.simple 1 := by
  rw [mulEquivDihedralGroupOfRankTwo, TauCeti.dihedralGroupMulEquiv_apply,
    TauCeti.dihedralHom_sr, simple_zero_mul_one_zpow_zmodCast_one cs
      (cs.orderOf_simple_mul_simple 0 1), ← mul_assoc, cs.simple_mul_simple_self, one_mul]

/-- A rank-two Coxeter group with nonzero off-diagonal entry `M 0 1 ≠ 0` is finite. -/
theorem finite_of_rankTwo {M : CoxeterMatrix (Fin 2)} (cs : CoxeterSystem M W)
    (hM : M 0 1 ≠ 0) : Finite W := by
  have : NeZero (M 0 1) := ⟨hM⟩
  exact Finite.of_equiv (DihedralGroup (M 0 1)) (mulEquivDihedralGroupOfRankTwo cs).toEquiv

/-- The canonical dihedral Coxeter system on `DihedralGroup (k + 2)` for `CoxeterMatrix.I k`,
with simple reflections `DihedralGroup.sr 0` and `DihedralGroup.sr 1`. -/
noncomputable def dihedralCoxeterSystem (k : ℕ) :
    CoxeterSystem (CoxeterMatrix.I k) (DihedralGroup (k + 2)) :=
  let cs := (CoxeterMatrix.I k).toCoxeterSystem
  cs.map
    (TauCeti.dihedralGroupMulEquiv
      (cs.simple_mul_simple_self 0)
      (cs.simple_mul_simple_self 1)
      (cs.simple_ne_one 0)
      (cs.simple_ne_one 1)
      (by simpa [CoxeterMatrix.I] using cs.orderOf_simple_mul_simple 0 1)
      (closure_pair_simple_eq_top cs)).symm

/-- Unfolding equation for `dihedralCoxeterSystem`. -/
theorem dihedralCoxeterSystem_def (k : ℕ) :
    dihedralCoxeterSystem k =
      let cs := (CoxeterMatrix.I k).toCoxeterSystem
      cs.map
        (TauCeti.dihedralGroupMulEquiv
          (cs.simple_mul_simple_self 0)
          (cs.simple_mul_simple_self 1)
          (cs.simple_ne_one 0)
          (cs.simple_ne_one 1)
          (by simpa [CoxeterMatrix.I] using cs.orderOf_simple_mul_simple 0 1)
          (by
            have hrange : ({cs.simple 0, cs.simple 1} : Set (CoxeterMatrix.I k).Group) =
                Set.range cs.simple := by
              ext w; simp [Fin.exists_fin_two, eq_comm]
            rw [hrange]; exact cs.subgroupClosure_range_simple)).symm := (rfl)

/-- The first simple reflection of `dihedralCoxeterSystem k` is `DihedralGroup.sr 0`. -/
@[simp]
theorem dihedralCoxeterSystem_simple_zero (k : ℕ) :
    (dihedralCoxeterSystem k).simple 0 = DihedralGroup.sr 0 := by
  rw [dihedralCoxeterSystem, map_simple, MulEquiv.symm_apply_eq,
    TauCeti.dihedralGroupMulEquiv_apply, TauCeti.dihedralHom_sr]
  simp

/-- The second simple reflection of `dihedralCoxeterSystem k` is `DihedralGroup.sr 1`. -/
@[simp]
theorem dihedralCoxeterSystem_simple_one (k : ℕ) :
    (dihedralCoxeterSystem k).simple 1 = DihedralGroup.sr 1 := by
  rw [dihedralCoxeterSystem, map_simple, MulEquiv.symm_apply_eq,
    TauCeti.dihedralGroupMulEquiv_apply, TauCeti.dihedralHom_sr]
  set cs := (CoxeterMatrix.I k).toCoxeterSystem
  have hord : orderOf (cs.simple 0 * cs.simple 1) = k + 2 := by
    simpa [CoxeterMatrix.I] using cs.orderOf_simple_mul_simple 0 1
  rw [simple_zero_mul_one_zpow_zmodCast_one cs hord, ← mul_assoc, cs.simple_mul_simple_self,
    one_mul]

private theorem isReduced_prefix_of_isReduced {B : Type*} {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {ω₁ ω₂ : List B} (hred : cs.IsReduced (ω₁ ++ ω₂)) :
    cs.IsReduced ω₁ := by
  rw [IsReduced] at hred ⊢
  have h1 := cs.length_wordProd_le ω₁
  have h2 := cs.length_wordProd_le ω₂
  have hmul := cs.length_mul_le (cs.wordProd ω₁) (cs.wordProd ω₂)
  rw [← cs.wordProd_append, hred, List.length_append] at hmul
  omega

private theorem not_isReduced_append_same {B : Type*} {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : List B) (a : B)
    (hred : cs.IsReduced (w ++ [a] ++ [a])) : False := by
  rw [IsReduced, cs.wordProd_append, cs.wordProd_append, cs.wordProd_singleton,
    mul_assoc, cs.simple_mul_simple_self, mul_one] at hred
  have hle := cs.length_wordProd_le w
  simp only [List.length_append, List.length_singleton] at hred
  omega

private theorem eq_alternatingWord_of_isReduced {M : CoxeterMatrix (Fin 2)}
    (cs : CoxeterSystem M W) (ω : List (Fin 2)) (hred : cs.IsReduced ω) :
    ω = alternatingWord 0 1 ω.length ∨ ω = alternatingWord 1 0 ω.length := by
  induction ω using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton l a ih =>
    have hlred : cs.IsReduced l := isReduced_prefix_of_isReduced cs hred
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    rcases ih hlred with hl | hl
    · cases hlen : l.length with
      | zero =>
        obtain rfl : l = [] := List.eq_nil_of_length_eq_zero hlen
        rcases ha with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl rfl]
      | succ k =>
        rw [hlen, alternatingWord_succ, List.concat_eq_append] at hl
        rcases ha with rfl | rfl
        · right
          simp [hl, alternatingWord_succ, List.concat_eq_append]
        · exact absurd (hl ▸ hred) (not_isReduced_append_same cs (alternatingWord 1 0 k) 1)
    · cases hlen : l.length with
      | zero =>
        obtain rfl : l = [] := List.eq_nil_of_length_eq_zero hlen
        rcases ha with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl rfl]
      | succ k =>
        rw [hlen, alternatingWord_succ, List.concat_eq_append] at hl
        rcases ha with rfl | rfl
        · exact absurd (hl ▸ hred) (not_isReduced_append_same cs (alternatingWord 0 1 k) 0)
        · left
          simp [hl, alternatingWord_succ, List.concat_eq_append]

private theorem two_le_entry_of_rankTwo_finite {M : CoxeterMatrix (Fin 2)}
    (cs : CoxeterSystem M W) [Finite W] : 2 ≤ M 0 1 := by
  have hpos : 0 < M 0 1 := by
    rw [← cs.orderOf_simple_mul_simple 0 1]
    exact (isOfFinOrder_of_finite (cs.simple 0 * cs.simple 1)).orderOf_pos
  have hne1 : M 0 1 ≠ 1 := M.off_diagonal 0 1 (by decide)
  omega

private theorem not_isReduced_alternatingWord_succ {M : CoxeterMatrix (Fin 2)}
    (cs : CoxeterSystem M W) [Finite W] {a b : Fin 2} (hM : M a b = M 0 1)
    (hred : cs.IsReduced (alternatingWord a b (M 0 1 + 1))) : False := by
  have hm2 : 2 ≤ M 0 1 := two_le_entry_of_rankTwo_finite cs
  have hsub := cs.prod_alternatingWord_eq_prod_alternatingWord_sub a b (M 0 1 + 1) (by omega)
  have hle := cs.length_wordProd_le (alternatingWord b a (M a b * 2 - (M 0 1 + 1)))
  rw [length_alternatingWord] at hle
  rw [IsReduced, hsub, length_alternatingWord] at hred
  omega

private theorem length_le_of_rankTwo {M : CoxeterMatrix (Fin 2)}
    (cs : CoxeterSystem M W) [Finite W] (w : W) : cs.length w ≤ M 0 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨ω, hred, hω⟩ := cs.exists_isReduced w
  have hlen : M 0 1 + 1 ≤ ω.length := by
    have h1 : cs.length w = ω.length := by rw [hω, hred.eq]
    omega
  let τ := ω.take (M 0 1 + 1)
  have hτ_len : τ.length = M 0 1 + 1 := by simp [τ, hlen]
  have hτ_red : cs.IsReduced τ := by
    have hsplit : τ ++ ω.drop (M 0 1 + 1) = ω := List.take_append_drop _ _
    exact isReduced_prefix_of_isReduced cs (hsplit.symm ▸ hred)
  rcases eq_alternatingWord_of_isReduced cs τ hτ_red with hτ | hτ
  · rw [hτ_len] at hτ
    exact not_isReduced_alternatingWord_succ cs rfl (hτ ▸ hτ_red)
  · rw [hτ_len] at hτ
    exact not_isReduced_alternatingWord_succ cs (M.symmetric 1 0) (hτ ▸ hτ_red)

private def rankTwoBound (m d : ℕ) : ℕ :=
  if d = 0 then 1 else if d < m then 2 else if d = m then 1 else 0

private theorem sum_rankTwoBound {m : ℕ} (hm : 2 ≤ m) :
    ∑ d ∈ Finset.range (m + 1), rankTwoBound m d = 2 * m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have h0 : rankTwoBound (k + 1) 0 = 1 := by simp [rankTwoBound]
  have hm_eq : rankTwoBound (k + 1) (k + 1) = 1 := by simp [rankTwoBound]
  have hmid : ∑ j ∈ Finset.range k, rankTwoBound (k + 1) (j + 1) = 2 * k := by
    have hconst : ∀ j ∈ Finset.range k, rankTwoBound (k + 1) (j + 1) = 2 := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hlt : j + 1 < k + 1 := by omega
      simp [rankTwoBound, hlt]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  rw [hmid, h0, hm_eq]
  omega

private theorem card_length_eq_le_rankTwoBound {M : CoxeterMatrix (Fin 2)}
    (cs : CoxeterSystem M W) [Fintype W] (d : ℕ) :
    (Finset.univ.filter fun w : W ↦ cs.length w = d).card ≤ rankTwoBound (M 0 1) d := by
  classical
  set m := M 0 1
  by_cases hd0 : d = 0
  · subst hd0
    have hsub : (Finset.univ.filter fun w : W ↦ cs.length w = 0) ⊆ {1} := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hw ⊢
      exact cs.length_eq_zero_iff.mp hw
    simpa [rankTwoBound] using Finset.card_le_card hsub
  · by_cases hdm : d < m
    · have hsub : (Finset.univ.filter fun w : W ↦ cs.length w = d) ⊆
          {cs.wordProd (alternatingWord 0 1 d), cs.wordProd (alternatingWord 1 0 d)} := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨ω, hred, hω⟩ := cs.exists_isReduced w
        have hωlen : ω.length = d := by rw [← hred.eq, ← hω, hw]
        rcases eq_alternatingWord_of_isReduced cs ω hred with h | h <;>
          · rw [hωlen] at h
            simp [hω, h]
      have h2 : ({cs.wordProd (alternatingWord 0 1 d),
          cs.wordProd (alternatingWord 1 0 d)} : Finset W).card ≤ 2 :=
        Finset.card_le_two
      simpa [rankTwoBound, hd0, hdm] using (Finset.card_le_card hsub).trans h2
    · by_cases hdeq : d = m
      · subst hdeq
        have hbraid : cs.wordProd (alternatingWord 1 0 m) =
            cs.wordProd (alternatingWord 0 1 m) := by
          have h := cs.wordProd_braidWord_eq 0 1
          have hsym : M 1 0 = m := M.symmetric 1 0
          simpa [braidWord, m, hsym] using h.symm
        have hsub : (Finset.univ.filter fun w : W ↦ cs.length w = m) ⊆
            {cs.wordProd (alternatingWord 0 1 m)} := by
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hw ⊢
          obtain ⟨ω, hred, hω⟩ := cs.exists_isReduced w
          have hωlen : ω.length = m := by rw [← hred.eq, ← hω, hw]
          rcases eq_alternatingWord_of_isReduced cs ω hred with h | h
          · rw [hωlen] at h; rw [hω, h]
          · rw [hωlen] at h; rw [hω, h, hbraid]
        simpa [rankTwoBound, hd0, hdm] using Finset.card_le_card hsub
      · have hemp : (Finset.univ.filter fun w : W ↦ cs.length w = d) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w _ hw
          have := length_le_of_rankTwo cs w
          omega
        simp [rankTwoBound, hd0, hdm, hdeq, hemp]

/-- **Poincaré polynomial of any finite rank-two Coxeter system**: if `M : CoxeterMatrix (Fin 2)`
and `cs : CoxeterSystem M W` with `W` finite, then
`W(q) = (1 + q) · [M 0 1]_q = 1 + 2q + ⋯ + 2q^{m-1} + q^m`. -/
theorem poincarePolynomial_of_rankTwo {M : CoxeterMatrix (Fin 2)}
    (cs : CoxeterSystem M W) [Finite W] :
    TauCeti.poincarePolynomial cs = (1 + Polynomial.X) * QAnalogue.polyQInt ℤ (M 0 1) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  set m := M 0 1
  have hm2 : 2 ≤ m := two_le_entry_of_rankTwo_finite cs
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨hm0.ne'⟩
  -- Step 1: Compare the length fiber counts `c d` against `rankTwoBound m d`.
  let c : ℕ → ℕ := fun d ↦ (Finset.univ.filter fun w : W ↦ cs.length w = d).card
  have hle : ∀ d, c d ≤ rankTwoBound m d := card_length_eq_le_rankTwoBound cs
  -- Step 2: Match total cardinality `2 * m` over `Finset.range (m + 1)` to force equality.
  have hcardW : Fintype.card W = 2 * m := by
    rw [← Fintype.card_congr (mulEquivDihedralGroupOfRankTwo cs).toEquiv, DihedralGroup.card]
  have hsum_c : ∑ d ∈ Finset.range (m + 1), c d = 2 * m := by
    have hfib : (Finset.univ : Finset W).card = ∑ d ∈ Finset.range (m + 1), c d :=
      Finset.card_eq_sum_card_fiberwise (f := cs.length) fun w _ ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (length_le_of_rankTwo cs w))
    rw [← hfib, Finset.card_univ, hcardW]
  have heq_range : ∀ d ∈ Finset.range (m + 1), c d = rankTwoBound m d :=
    (Finset.sum_eq_sum_iff_of_le fun d _ ↦ hle d).mp (hsum_c.trans (sum_rankTwoBound hm2).symm)
  -- Step 3: Compare polynomial coefficients at every degree `d`.
  ext d
  rw [TauCeti.coeff_poincarePolynomial, coeff_one_add_X_mul_polyQInt hm0, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have hcd : c d = rankTwoBound m d := by
    by_cases hdm : d < m + 1
    · exact heq_range d (Finset.mem_range.mpr hdm)
    · have h0 : rankTwoBound m d = 0 := by
        have h1 : d ≠ 0 := by omega
        have h2 : ¬ d < m := by omega
        have h3 : d ≠ m := by omega
        simp [rankTwoBound, h1, h2, h3]
      exact Nat.eq_zero_of_le_zero (h0 ▸ hle d) |>.trans h0.symm
  change (c d : ℤ) = _
  rw [hcd]
  unfold rankTwoBound
  split_ifs <;> rfl

/-- The Poincaré polynomial of the dihedral Coxeter system `I_2(k + 2)` on `DihedralGroup (k + 2)`
is `(1 + X) · [k + 2]_q`. -/
theorem poincarePolynomial_dihedral (k : ℕ) :
    TauCeti.poincarePolynomial (dihedralCoxeterSystem k) =
      (1 + Polynomial.X) * QAnalogue.polyQInt ℤ (k + 2) := by
  have h := poincarePolynomial_of_rankTwo (dihedralCoxeterSystem k)
  simpa [CoxeterMatrix.I] using h

/-- Over a characteristic-zero integral domain, every root of the Poincaré polynomial of a finite
rank-two Coxeter group with off-diagonal entry `m = M 0 1` satisfies
`(z = -1 ∨ z^m = 1) ∧ z ≠ 1`. -/
theorem pow_eq_one_of_aeval_poincarePolynomial_rankTwo_eq_zero {M : CoxeterMatrix (Fin 2)}
    (cs : CoxeterSystem M W) [Finite W] {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {z : K} (hz : Polynomial.aeval z (TauCeti.poincarePolynomial cs) = 0) :
    (z = -1 ∨ z ^ M 0 1 = 1) ∧ z ≠ 1 := by
  have hm : 0 < M 0 1 := by
    have := two_le_entry_of_rankTwo_finite cs
    omega
  rw [poincarePolynomial_of_rankTwo cs, map_mul, map_add, map_one, Polynomial.aeval_X,
    mul_eq_zero] at hz
  rcases hz with h1 | h2
  · have hneg : z = -1 := eq_neg_of_add_eq_zero_right h1
    refine ⟨Or.inl hneg, ?_⟩
    rw [hneg]
    norm_num
  · obtain ⟨hpow, hne⟩ := QAnalogue.pow_eq_one_of_aeval_polyQInt_eq_zero hm h2
    exact ⟨Or.inr hpow, hne⟩

/-- The Poincaré polynomial of any Coxeter system of type `B_2` (`= C_2 = I_2(4)`) is
`(1 + X) · [4]_q`. -/
theorem poincarePolynomial_B2 [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B 2) W) :
    TauCeti.poincarePolynomial cs = (1 + Polynomial.X) * QAnalogue.polyQInt ℤ 4 := by
  have h := poincarePolynomial_of_rankTwo cs
  have h4 : CoxeterMatrix.B 2 0 1 = 4 := by decide
  rwa [h4] at h

/-- Factored form of the Poincaré polynomial of type `B_2`: `(1 + X)^2 · (1 + X^2)`. -/
theorem poincarePolynomial_B2_factored [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B 2) W) :
    TauCeti.poincarePolynomial cs = (1 + Polynomial.X) ^ 2 * (1 + Polynomial.X ^ 2) := by
  rw [poincarePolynomial_B2 cs, QAnalogue.polyQInt_def, QAnalogue.qInt_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring

/-- The Poincaré polynomial of any Coxeter system of type `G_2` (`= I_2(6)`) is
`(1 + X) · [6]_q`. -/
theorem poincarePolynomial_G2 [Finite W] (cs : CoxeterSystem CoxeterMatrix.G₂ W) :
    TauCeti.poincarePolynomial cs = (1 + Polynomial.X) * QAnalogue.polyQInt ℤ 6 := by
  have h := poincarePolynomial_of_rankTwo cs
  have h6 : CoxeterMatrix.G₂ 0 1 = 6 := by decide
  rwa [h6] at h

/-- Factored form of the Poincaré polynomial of type `G_2`:
`(1 + X)^2 · (1 + X + X^2) · (1 - X + X^2)`. -/
theorem poincarePolynomial_G2_factored [Finite W] (cs : CoxeterSystem CoxeterMatrix.G₂ W) :
    TauCeti.poincarePolynomial cs =
      (1 + Polynomial.X) ^ 2 * (1 + Polynomial.X + Polynomial.X ^ 2) *
        (1 - Polynomial.X + Polynomial.X ^ 2) := by
  rw [poincarePolynomial_G2 cs, QAnalogue.polyQInt_def, QAnalogue.qInt_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring

private theorem aeval_poincarePolynomial_rankTwo_eq_zero_iff_of_even
    {M : CoxeterMatrix (Fin 2)} (cs : CoxeterSystem M W) [Finite W] {m : ℕ}
    (hm : M 0 1 = m) (heven : Even m) {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {z : K} :
    Polynomial.aeval z (TauCeti.poincarePolynomial cs) = 0 ↔ z ^ m = 1 ∧ z ≠ 1 := by
  constructor
  · intro hz
    obtain ⟨h | h, hne⟩ := pow_eq_one_of_aeval_poincarePolynomial_rankTwo_eq_zero cs hz
    · exact ⟨h ▸ heven.neg_one_pow, hne⟩
    · exact ⟨hm ▸ h, hne⟩
  · rintro ⟨hpow, hne⟩
    rw [poincarePolynomial_of_rankTwo cs, hm, map_mul,
      (QAnalogue.aeval_polyQInt_eq_zero_iff_pow_eq_one hne m).mpr hpow, mul_zero]

/-- Exact root characterization for type `B_2` over a characteristic-zero integral domain:
`P_{B_2}(z) = 0 ↔ z^4 = 1 ∧ z ≠ 1`. -/
theorem aeval_poincarePolynomial_B2_eq_zero_iff [Finite W]
    (cs : CoxeterSystem (CoxeterMatrix.B 2) W) {K : Type*} [CommRing K] [IsDomain K]
    [CharZero K] {z : K} :
    Polynomial.aeval z (TauCeti.poincarePolynomial cs) = 0 ↔ z ^ 4 = 1 ∧ z ≠ 1 :=
  aeval_poincarePolynomial_rankTwo_eq_zero_iff_of_even cs (by decide) ⟨2, rfl⟩

/-- Exact root characterization for type `G_2` over a characteristic-zero integral domain:
`P_{G_2}(z) = 0 ↔ z^6 = 1 ∧ z ≠ 1`. -/
theorem aeval_poincarePolynomial_G2_eq_zero_iff [Finite W]
    (cs : CoxeterSystem CoxeterMatrix.G₂ W) {K : Type*} [CommRing K] [IsDomain K]
    [CharZero K] {z : K} :
    Polynomial.aeval z (TauCeti.poincarePolynomial cs) = 0 ↔ z ^ 6 = 1 ∧ z ≠ 1 :=
  aeval_poincarePolynomial_rankTwo_eq_zero_iff_of_even cs (by decide) ⟨3, rfl⟩

/-- Every complex root of the Poincaré polynomial of type `B_2` is a non-trivial 4th root of
unity. -/
theorem isRootOfUnity_of_aeval_poincarePolynomial_B2_eq_zero [Finite W]
    (cs : CoxeterSystem (CoxeterMatrix.B 2) W) {z : ℂ}
    (hz : Polynomial.aeval z (TauCeti.poincarePolynomial cs) = 0) :
    z ^ 4 = 1 ∧ z ≠ 1 :=
  (aeval_poincarePolynomial_B2_eq_zero_iff cs).mp hz

/-- Every complex root of the Poincaré polynomial of type `G_2` is a non-trivial 6th root of
unity. -/
theorem isRootOfUnity_of_aeval_poincarePolynomial_G2_eq_zero [Finite W]
    (cs : CoxeterSystem CoxeterMatrix.G₂ W) {z : ℂ}
    (hz : Polynomial.aeval z (TauCeti.poincarePolynomial cs) = 0) :
    z ^ 6 = 1 ∧ z ≠ 1 :=
  (aeval_poincarePolynomial_G2_eq_zero_iff cs).mp hz

end RankTwoDihedral

end CoxeterSystem
