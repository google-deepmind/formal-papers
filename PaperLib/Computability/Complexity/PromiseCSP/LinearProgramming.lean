module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic
public import PaperLib.Computability.Complexity.PromiseCSP.RoundedEllipsoid

import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.LinearProgramming.BasicSolutions

/-!
# Khachiyan's Theorem: Rational Linear-Programming Feasibility is in `P`

This module proves **Khachiyan's theorem** (1979) under standard Lean axioms: deciding feasibility
of finite systems of integer-coefficient linear inequalities over $\mathbb{Q}$ (`LPFeasibility`)
belongs to deterministic polynomial time `InP` (`lpFeasibility_mem_P`).

Given a constraint system $C = \{a_i^\top x \le b_i\}_{i < m}$ of encoded bit-length $s \ge 1$,
every row has length at most $s$ and all entries satisfy $|a_{i,j}|, |b_i| \le 2^s$. Using Cramer
basic-solution and integer Farkas certificate bounds $N_1, N_2 \le 2^E$ with
$E = (3 s + 3) \cdot 6 s$, we perturb and bound the system with multiplier $Q = 2^{E + s + 1}$:
$$Q\, a_i^\top x \le Q\, b_i + 1 \quad (i < m), \qquad -2^E - 1 \le x_j \le 2^E + 1 \quad (j < s).$$
This polyhedron lies inside the Euclidean ball $B(0, 2^L)$ for $L = E + 3 s + 5$, contains a
closed Euclidean ball $B(z, 2^{-L})$ around a basic rational solution $z = p / d$ whenever $C$ is
feasible, and is empty whenever $C$ is infeasible because an integer Farkas multiplier $y \ge 0$
with $y^\top A = 0$, $y^\top b \le -1$, and $y_i \le 2^E$ yields
$0 \le Q (y^\top b) + \sum_i y_i \le -Q + m 2^E < 0$. Applying the polynomial-time fixed-precision
dyadic rounded ellipsoid procedure `decideRoundedEllipsoid` decides `LPFeasibility` in `InP`.

## Main definitions

* `PaperLib.Computability.PCSP.LinearInequality`,
  `PaperLib.Computability.PCSP.encLinearInequality`,
  `PaperLib.Computability.PCSP.LPFeasibility`: integer linear inequality systems and their binary
  encoding.
* `PaperLib.Computability.PCSP.decideLP`: executable polynomial-time decision procedure for
  rational linear-programming feasibility `LPFeasibility`.
* `PaperLib.Computability.PCSP.decideNonnegEqLP` and `decideCoordPosLP`: executable polynomial-time
  decision procedures for nonnegative rational linear equations and Charnes–Cooper homogenized
  coordinate positivity.

## Main results

* `PaperLib.Computability.PCSP.decideLP_eq_true_iff`: `decideLP C = true ↔ C ∈ LPFeasibility`.
* `PaperLib.Computability.PCSP.computableInPolyTime_decideLP`: `decideLP` is computable in
  deterministic polynomial time.
* `PaperLib.Computability.PCSP.lpFeasibility_mem_P`: **Khachiyan's theorem**,
  `InP LPFeasibility.encSystem LPFeasibility`.

## References

* L. G. Khachiyan, *A polynomial algorithm in linear programming*, Dokl. Akad. Nauk SSSR
  **244** (1979), 1093–1096 (Soviet Math. Dokl. **20**, 191–194).
* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986,
  ISBN 978-0-471-90854-8, Chapter 13.
* M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Algorithms and Combinatorics **2**, Springer, 1988, ISBN 978-3-540-13624-8.
-/

public section

open scoped Nat Matrix

namespace PaperLib.Computability.PCSP

open Matrix _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators
open PaperLib.Computability.Complexity LinearProgramming

/-! ### Integer linear inequality systems and encodings -/

/-- An integer-coefficient linear inequality `∑ j < coeffs.length, coeffs[j] * x j ≤ bound`. -/
@[ext]
structure LinearInequality where
  /-- Integer coefficient vector of the linear form. -/
  coeffs : List ℤ
  /-- Integer right-hand side bound. -/
  bound : ℤ
  deriving DecidableEq, Inhabited

/-- Prefix-free binary encoding of a `LinearInequality` via signed binary integers. -/
@[expose] def encLinearInequality : LinearInequality ↪ List Bool :=
  (⟨fun c => (c.coeffs, c.bound), fun a b h => by cases a; cases b; simp_all⟩ :
    LinearInequality ↪ List ℤ × ℤ).trans (encPair (encList encSignedInt) encSignedInt)

theorem encLinearInequality_apply (c : LinearInequality) :
    encLinearInequality c = encPair (encList encSignedInt) encSignedInt (c.coeffs, c.bound) := rfl

/-- Rational linear-programming feasibility: finite systems of integer-coefficient linear
inequalities admitting a rational solution `x : ℕ → ℚ`. -/
@[expose] def LPFeasibility : Set (List LinearInequality) :=
  {C | ∃ x : ℕ → ℚ, ∀ c ∈ C,
    ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j ≤ (c.bound : ℚ)}

namespace LPFeasibility

/-- Prefix-free binary encoding of a list of linear inequalities. -/
abbrev encSystem : List LinearInequality ↪ List Bool := encList encLinearInequality

/-- Constraint matrix `A ∈ ℤ^{|C| × n}` extracted from `C`. -/
@[expose] def matrix (C : List LinearInequality) (n : ℕ) : Matrix (Fin C.length) (Fin n) ℤ :=
  Matrix.of fun i j => C[i.val].coeffs.getD j.val 0

/-- Right-hand side vector `b ∈ ℤ^{|C|}` extracted from `C`. -/
@[expose] def rhs (C : List LinearInequality) : Fin C.length → ℤ :=
  fun i => C[i.val].bound

/-- Matrix characterization of `C ∈ LPFeasibility` once all row lengths are bounded by `n`. -/
theorem mem_iff_exists_mulVec_le {C : List LinearInequality} {n : ℕ}
    (hrow : ∀ c ∈ C, c.coeffs.length ≤ n) :
    C ∈ LPFeasibility ↔
      ∃ x : Fin n → ℚ, (matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i => (rhs C i : ℚ) := by
  have hsum_eq : ∀ (i : Fin C.length) (x : ℕ → ℚ),
      ∑ j ∈ Finset.range C[i.val].coeffs.length, (C[i.val].coeffs.getD j 0 : ℚ) * x j =
        ∑ j : Fin n, (C[i.val].coeffs.getD j.val 0 : ℚ) * x j.val := by
    intro i x
    rw [Fin.sum_univ_eq_sum_range (fun j => (C[i.val].coeffs.getD j 0 : ℚ) * x j)]
    have hle := hrow C[i.val] (List.getElem_mem i.isLt)
    refine Finset.sum_subset (Finset.range_mono hle) fun j hj hnot => ?_
    have hge : C[i.val].coeffs.length ≤ j := by simp at hnot; omega
    rw [List.getD_eq_default _ _ hge]; simp
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => x j.val, fun i => ?_⟩
    simpa only [mulVec, dotProduct, matrix, Matrix.map_apply, of_apply, rhs, ← hsum_eq i x] using
      hx C[i.val] (List.getElem_mem i.isLt)
  · rintro ⟨x, hx⟩
    let x' : ℕ → ℚ := fun k => if hk : k < n then x ⟨k, hk⟩ else 0
    refine ⟨x', fun c hc => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
    rw [hsum_eq ⟨idx, hidx⟩ x']
    have h1 := hx ⟨idx, hidx⟩
    simpa only [mulVec, dotProduct, matrix, Matrix.map_apply, of_apply, rhs, x', Fin.is_lt,
      ↓reduceDIte] using h1

end LPFeasibility

/-! ### Self-contained Cramer basic-solution and integer Farkas certificate bounds -/

private theorem abs_det_le_factorial_mul_pow {k : ℕ} {B : ℕ} (T : Matrix (Fin k) (Fin k) ℤ)
    (hT : ∀ i j, |T i j| ≤ (B : ℤ)) :
    |T.det| ≤ ((k ! * B ^ k : ℕ) : ℤ) := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      |(Equiv.Perm.sign σ : ℤ) * ∏ i : Fin k, T (σ i) i| ≤ ((B ^ k : ℕ) : ℤ) := fun σ => by
    rw [abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.abs_prod]
    have hprod_le : ∀ s : Finset (Fin k), ∏ i ∈ s, |T (σ i) i| ≤ ((B ^ s.card : ℕ) : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, pow_succ', Nat.cast_mul]
        exact mul_le_mul (hT (σ a) a) ih
          (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg B)
    simpa [Fintype.card_fin] using hprod_le Finset.univ
  calc |∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, T (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin k), |(Equiv.Perm.sign σ : ℤ) * ∏ i : Fin k, T (σ i) i| := by
        simpa [Units.smul_def, zsmul_eq_mul] using
          Finset.abs_sum_le_sum_abs (fun σ : Equiv.Perm (Fin k) =>
            (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin k, T (σ i) i) Finset.univ
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), ((B ^ k : ℕ) : ℤ) := Finset.sum_le_sum fun σ _ => hterm σ
    _ = ((k ! * B ^ k : ℕ) : ℤ) := by
        simp [Fintype.card_perm, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]

private theorem exists_cramer_int_of_isMixedBasicFeasible {ι : Type*} [DecidableEq ι]
    {k B : ℕ} {M : Matrix ι (Fin k) ℤ} {r : ι → ℤ} {E I : Finset ι} {x : Fin k → ℚ}
    (hM : ∀ i j, |M i j| ≤ (B : ℤ)) (hr : ∀ i, |r i| ≤ (B : ℤ))
    (hx : IsMixedBasicFeasible (M.map (Int.cast : ℤ → ℚ)) (fun i => (r i : ℚ)) E I x) :
    ∃ (d : ℕ) (p : Fin k → ℤ), 1 ≤ d ∧ (∀ j, x j = (p j : ℚ) / (d : ℚ)) ∧
      d ≤ k ! * B ^ k ∧ ∀ j, |p j| ≤ ((k ! * B ^ k : ℕ) : ℤ) := by
  classical
  obtain ⟨B₀, _, hB₀, hact⟩ := hx.exists_rowBasis
  let e : Fin k ≃ B₀ :=
    (Fintype.equivFinOfCardEq
      ((Fintype.card_coe B₀).trans (hB₀.card_eq.trans (Fintype.card_fin k)))).symm
  let S : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun a b => M (e a).val b
  let v : Fin k → ℤ := fun a => r (e a).val
  have hS_inj : Function.Injective ((S.map (Int.cast : ℤ → ℚ)).mulVec) := by
    intro u₁ u₂ hu
    have heq : ∀ i : B₀, (M.map (Int.cast : ℤ → ℚ)) i.val ⬝ᵥ u₁ =
        (M.map (Int.cast : ℤ → ℚ)) i.val ⬝ᵥ u₂ := fun i => by
      have h := congrFun hu (e.symm i)
      simpa only [mulVec, dotProduct, S, Matrix.map_apply, of_apply, Equiv.apply_symm_apply] using h
    exact hB₀.bijective_mulVec.1 (funext heq)
  have hS_det_ne_Q : (S.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    have hli : LinearIndependent ℚ (fun a : Fin k => (S.map (Int.cast : ℤ → ℚ)) a) := by
      have hcomp := hB₀.linearIndependent.comp e e.injective
      convert hcomp using 1
      ext a b; rfl
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hli)).ne_zero
  have hS_det_cast : ((S.det : ℤ) : ℚ) = (S.map (Int.cast : ℤ → ℚ)).det := by
    simpa using (Int.castRingHom ℚ).map_det S
  have hS_det_ne : S.det ≠ 0 := fun h0 => hS_det_ne_Q (by rw [← hS_det_cast, h0, Int.cast_zero])
  have hSx : (S.map (Int.cast : ℤ → ℚ)) *ᵥ x = fun a => (v a : ℚ) := by
    ext a
    simpa only [mulVec, dotProduct, S, v, Matrix.map_apply, of_apply] using
      hact (e a).val (e a).property
  let p₀ : Fin k → ℤ := S.adjugate *ᵥ v
  have hmul_eq : (S.map (Int.cast : ℤ → ℚ)) *ᵥ ((S.det : ℚ) • x) =
      (S.map (Int.cast : ℤ → ℚ)) *ᵥ (fun j => (p₀ j : ℚ)) := by
    rw [Matrix.mulVec_smul, hSx]
    have hc : S *ᵥ p₀ = S.det • v := by
      dsimp only [p₀]; rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    ext a
    have ha := congrArg (Int.cast : ℤ → ℚ) (congrFun hc a)
    simpa only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul] using ha.symm
  have hx_eq₀ : (S.det : ℚ) • x = fun j => (p₀ j : ℚ) := hS_inj hmul_eq
  have hd_bd : |S.det| ≤ ((k ! * B ^ k : ℕ) : ℤ) :=
    abs_det_le_factorial_mul_pow S fun a b => hM (e a).val b
  have hp₀_bd : ∀ j, |p₀ j| ≤ ((k ! * B ^ k : ℕ) : ℤ) := fun j => by
    have hcr : p₀ j = (S.updateCol j v).det := by
      dsimp only [p₀]; rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
    rw [hcr]
    refine abs_det_le_factorial_mul_pow (S.updateCol j v) fun a b => ?_
    by_cases hbj : b = j
    · subst hbj; simp only [Matrix.updateCol_self]; exact hr (e a).val
    · simp only [Matrix.updateCol_ne hbj]; exact hM (e a).val b
  let d : ℕ := S.det.natAbs
  let p : Fin k → ℤ := if 0 < S.det then p₀ else -p₀
  have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hS_det_ne)
  have hd_cast : (d : ℚ) = if 0 < S.det then (S.det : ℚ) else -(S.det : ℚ) := by
    have hdZ : (d : ℤ) = if 0 < S.det then S.det else -S.det := by
      dsimp only [d]; split_ifs with hpos
      · exact Int.natAbs_of_nonneg hpos.le
      · exact Int.ofNat_natAbs_of_nonpos (by omega)
    have hq := congrArg (Int.cast : ℤ → ℚ) hdZ
    split_ifs at hq ⊢ <;> simpa using hq
  refine ⟨d, p, hd_pos, fun j => ?_, ?_, fun j => ?_⟩
  · have hxj := congrFun hx_eq₀ j
    simp only [Pi.smul_apply, smul_eq_mul] at hxj
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [eq_div_iff hdQ, mul_comm, hd_cast]
    dsimp only [p]; split_ifs
    · exact hxj
    · simp only [Pi.neg_apply, Int.cast_neg, neg_mul, hxj]
  · exact_mod_cast (show (d : ℤ) ≤ ((k ! * B ^ k : ℕ) : ℤ) by
      simpa only [d, Int.natCast_natAbs] using hd_bd)
  · dsimp only [p]; split_ifs
    · exact hp₀_bd j
    · simpa only [Pi.neg_apply, abs_neg] using hp₀_bd j

private theorem exists_int_mulVec_le {m n B : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hA : ∀ i j, |A i j| ≤ (B : ℤ)) (hb : ∀ i, |b i| ≤ (B : ℤ))
    (hx : ∃ x : Fin n → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i => (b i : ℚ)) :
    ∃ (d : ℕ) (p : Fin n → ℤ), 1 ≤ d ∧ A *ᵥ p ≤ d • b ∧
      d ≤ (2 * n)! * (B + 1) ^ (2 * n) ∧
      ∀ j, |p j| ≤ ((2 * ((2 * n)! * (B + 1) ^ (2 * n)) : ℕ) : ℤ) := by
  classical
  obtain ⟨x, hx_le⟩ := hx
  let M : Matrix (Fin m ⊕ Fin (2 * n)) (Fin (2 * n)) ℤ := Matrix.of fun row j =>
    match row with
    | Sum.inl i =>
      if h : j.val < n then -A i ⟨j.val, h⟩ else A i ⟨j.val - n, by omega⟩
    | Sum.inr k => if j = k then 1 else 0
  let r : Fin m ⊕ Fin (2 * n) → ℤ := Sum.elim (fun i => -b i) (fun _ => 0)
  have hM_bd : ∀ row j, |M row j| ≤ ((B + 1 : ℕ) : ℤ) := fun row j => by
    cases row with
    | inl i =>
      simp only [M, of_apply]; split_ifs
      · rw [abs_neg]; exact (hA i _).trans (by omega)
      · exact (hA i _).trans (by omega)
    | inr k =>
      simp only [M, of_apply]; split_ifs
      · simp
      · exact abs_zero.trans_le (Nat.cast_nonneg _)
  have hr_bd : ∀ row, |r row| ≤ ((B + 1 : ℕ) : ℤ) := fun row => by
    cases row with
    | inl i => simp only [r, Sum.elim_inl, abs_neg]; exact (hb i).trans (by omega)
    | inr k => exact abs_zero.trans_le (Nat.cast_nonneg _)
  have hsplit_2n : ∀ f : Fin (2 * n) → ℚ, ∑ j : Fin (2 * n), f j =
      (∑ j : Fin n, f ⟨j.val, by omega⟩) + ∑ j : Fin n, f ⟨n + j.val, by omega⟩ := fun f => by
    rw [← Equiv.sum_comp (finCongr (two_mul n)).symm, Fin.sum_univ_add]
    rfl
  let z0 : Fin (2 * n) → ℚ := fun j =>
    if h : j.val < n then max (x ⟨j.val, h⟩) 0 else max (-x ⟨j.val - n, by omega⟩) 0
  have hz0_feas :
      IsMixedFeasible (M.map (Int.cast : ℤ → ℚ)) (fun i => (r i : ℚ)) ∅ Finset.univ z0 := by
    refine ⟨fun _ h => (Finset.notMem_empty _ h).elim, fun row _ => ?_⟩
    cases row with
    | inl i =>
      have hdot : (M.map (Int.cast : ℤ → ℚ)) (Sum.inl i) ⬝ᵥ z0 =
          -((A.map (Int.cast : ℤ → ℚ)) i ⬝ᵥ x) := by
        simp only [dotProduct, M, Matrix.map_apply, of_apply]
        rw [hsplit_2n, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : j.val < n := j.isLt
        have h2 : ¬ n + j.val < n := by omega
        have hsub : (⟨n + j.val - n, by omega⟩ : Fin n) = j :=
          Fin.ext (Nat.add_sub_cancel_left n j.val)
        have hfin : (⟨j.val, h1⟩ : Fin n) = j := Fin.ext rfl
        simp only [h1, ↓reduceDIte, h2, z0, Int.cast_neg, hsub, hfin]
        have hpm : max (x j) 0 - max (-x j) 0 = x j := by
          rcases le_total 0 (x j) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        have hrew : -(A i j : ℚ) * max (x j) 0 + (A i j : ℚ) * max (-x j) 0 =
            -((A i j : ℚ) * (max (x j) 0 - max (-x j) 0)) := by ring
        rw [hrew, hpm]
      rw [hdot]; simp only [r, Sum.elim_inl, Int.cast_neg, neg_le_neg_iff]; exact hx_le i
    | inr k =>
      have hdot : (M.map (Int.cast : ℤ → ℚ)) (Sum.inr k) ⬝ᵥ z0 = z0 k := by
        simp only [dotProduct, M, Matrix.map_apply, of_apply]
        rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj])
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp
      rw [hdot]; simp only [r, Sum.elim_inr, Int.cast_zero]
      dsimp only [z0]; split_ifs <;> exact le_max_right _ _
  have hspan : ∀ w : Fin (2 * n) → ℚ,
      (∀ row ∈ (∅ : Finset _) ∪ Finset.univ, (M.map (Int.cast : ℤ → ℚ)) row ⬝ᵥ w = 0) → w = 0 := by
    intro w hw; ext k
    have hk := hw (Sum.inr k) (by simp)
    simp only [dotProduct, M, Matrix.map_apply, of_apply] at hk
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj])
      (fun h => (h (Finset.mem_univ _)).elim)] at hk
    simpa using hk
  obtain ⟨z, hz⟩ := exists_isMixedBasicFeasible_of_isMixedFeasible hspan ⟨z0, hz0_feas⟩
  obtain ⟨d, q, hd1, hzq, hd_le, hq_le⟩ := exists_cramer_int_of_isMixedBasicFeasible hM_bd hr_bd hz
  let p : Fin n → ℤ := fun j => q ⟨j.val, by omega⟩ - q ⟨n + j.val, by omega⟩
  have hd_posQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  refine ⟨d, p, hd1, fun i => ?_, hd_le, fun j => ?_⟩
  · have hrow := hz.isMixedFeasible.2 (Sum.inl i) (Finset.mem_univ _)
    have hdot : (M.map (Int.cast : ℤ → ℚ)) (Sum.inl i) ⬝ᵥ z =
        -(((A *ᵥ p) i : ℚ) / (d : ℚ)) := by
      simp only [dotProduct, M, Matrix.map_apply, of_apply, hzq]
      rw [hsplit_2n, ← Finset.sum_add_distrib, mulVec, dotProduct, Int.cast_sum, Finset.sum_div,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : j.val < n := j.isLt
      have h2 : ¬ n + j.val < n := by omega
      have hsub : (⟨n + j.val - n, by omega⟩ : Fin n) = j :=
        Fin.ext (Nat.add_sub_cancel_left n j.val)
      have hfin : (⟨j.val, h1⟩ : Fin n) = j := Fin.ext rfl
      simp only [h1, ↓reduceDIte, h2, hsub, hfin, p, Int.cast_mul, Int.cast_sub, Int.cast_neg]
      ring
    rw [hdot] at hrow
    simp only [r, Sum.elim_inl, Int.cast_neg, neg_le_neg_iff] at hrow
    rw [div_le_iff₀ hd_posQ] at hrow
    have hcast : ((A *ᵥ p) i : ℚ) ≤ ((d • b) i : ℚ) := by
      simpa only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_comm] using hrow
    exact_mod_cast hcast
  · have h1 := hq_le ⟨j.val, by omega⟩
    have h2 := hq_le ⟨n + j.val, by omega⟩
    have htri := abs_sub (q ⟨j.val, by omega⟩) (q ⟨n + j.val, by omega⟩)
    push_cast at h1 h2 ⊢; linarith

private theorem exists_int_farkas_certificate {m n B : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} (hA : ∀ i j, |A i j| ≤ (B : ℤ)) (hb : ∀ i, |b i| ≤ (B : ℤ))
    (hno : ¬ ∃ x : Fin n → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i => (b i : ℚ)) :
    ∃ y : Fin m → ℤ, (∀ i, 0 ≤ y i) ∧ Aᵀ *ᵥ y = 0 ∧ y ⬝ᵥ b < 0 ∧
      ∀ i, y i ≤ ((m ! * (B + 1) ^ m : ℕ) : ℤ) := by
  classical
  have hdual := (Matrix.exists_mulVec_le_iff_not_exists_dual
    (A.map (Int.cast : ℤ → ℚ)) (fun i => (b i : ℚ))).not.mp hno
  push Not at hdual
  obtain ⟨w₀, hw₀_nn, hw₀A, hw₀b⟩ := hdual
  have hneg_pos : 0 < -(w₀ ⬝ᵥ fun i => (b i : ℚ)) := neg_pos.mpr hw₀b
  let w₁ : Fin m → ℚ := (-(w₀ ⬝ᵥ fun i => (b i : ℚ)))⁻¹ • w₀
  have hw₁_nn : ∀ i, 0 ≤ w₁ i := fun i => mul_nonneg (inv_nonneg.mpr hneg_pos.le) (hw₀_nn i)
  have hw₁A : (A.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ w₁ = 0 := by
    dsimp only [w₁]; rw [Matrix.mulVec_smul, hw₀A, smul_zero]
  have hw₁b : (fun i => (b i : ℚ)) ⬝ᵥ w₁ = -1 := by
    have hbw : ((fun i => (b i : ℚ)) ⬝ᵥ w₀) ≠ 0 := by
      rw [dotProduct_comm]; exact hw₀b.ne
    dsimp only [w₁]
    rw [dotProduct_smul, smul_eq_mul, inv_neg, neg_mul, dotProduct_comm w₀, inv_mul_cancel₀ hbw]
  let M : Matrix ((Fin n ⊕ Unit) ⊕ Fin m) (Fin m) ℤ := Matrix.of fun row i =>
    match row with
    | Sum.inl (Sum.inl j) => A i j
    | Sum.inl (Sum.inr ()) => b i
    | Sum.inr k => if i = k then 1 else 0
  let r : (Fin n ⊕ Unit) ⊕ Fin m → ℤ := Sum.elim (Sum.elim (fun _ => 0) (fun _ => -1)) (fun _ => 0)
  have hM_bd : ∀ row i, |M row i| ≤ ((B + 1 : ℕ) : ℤ) := fun row i => by
    rcases row with (j | ⟨⟩) | k
    · exact (hA i j).trans (by omega)
    · exact (hb i).trans (by omega)
    · simp only [M, of_apply]; split_ifs
      · simp
      · exact abs_zero.trans_le (Nat.cast_nonneg _)
  have hr_bd : ∀ row, |r row| ≤ ((B + 1 : ℕ) : ℤ) := fun row => by
    rcases row with (j | ⟨⟩) | k
    · exact abs_zero.trans_le (Nat.cast_nonneg _)
    · simp [r]
    · exact abs_zero.trans_le (Nat.cast_nonneg _)
  let E : Finset ((Fin n ⊕ Unit) ⊕ Fin m) := Finset.univ.filter fun row => row.isLeft
  let I : Finset ((Fin n ⊕ Unit) ⊕ Fin m) := Finset.univ.filter fun row => row.isRight
  have hw₁_feas : IsMixedFeasible (M.map (Int.cast : ℤ → ℚ)) (fun row => (r row : ℚ)) E I w₁ := by
    refine ⟨fun row hrow => ?_, fun row hrow => ?_⟩
    · rcases row with (j | ⟨⟩) | k
      · have hj := congrFun hw₁A j
        simpa only [mulVec, dotProduct, Matrix.transpose_apply, M, r, Matrix.map_apply, of_apply,
          Sum.elim_inl, Int.cast_zero, Pi.zero_apply] using hj
      · simpa only [dotProduct, M, r, Matrix.map_apply, of_apply, Sum.elim_inl, Sum.elim_inr,
          Int.cast_neg, Int.cast_one] using hw₁b
      · simp [E] at hrow
    · rcases row with _ | k
      · simp [I] at hrow
      · have hdot : (M.map (Int.cast : ℤ → ℚ)) (Sum.inr k) ⬝ᵥ w₁ = w₁ k := by
          simp only [dotProduct, M, Matrix.map_apply, of_apply]
          rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi])
            (fun h => (h (Finset.mem_univ _)).elim)]
          simp
        rw [hdot]; simp only [r, Sum.elim_inr, Int.cast_zero]; exact hw₁_nn k
  have hspan : ∀ u : Fin m → ℚ,
      (∀ row ∈ E ∪ I, (M.map (Int.cast : ℤ → ℚ)) row ⬝ᵥ u = 0) → u = 0 := by
    intro u hu; ext k
    have hk := hu (Sum.inr k) (by simp [I])
    simp only [dotProduct, M, Matrix.map_apply, of_apply] at hk
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi])
      (fun h => (h (Finset.mem_univ _)).elim)] at hk
    simpa using hk
  obtain ⟨w, hw⟩ := exists_isMixedBasicFeasible_of_isMixedFeasible hspan ⟨w₁, hw₁_feas⟩
  obtain ⟨d, y, hd1, hwy, _, hy_le⟩ := exists_cramer_int_of_isMixedBasicFeasible hM_bd hr_bd hw
  have hd_posQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  refine ⟨y, fun i => ?_, ?_, ?_, fun i => (le_abs_self (y i)).trans (hy_le i)⟩
  · have hi := hw.isMixedFeasible.2 (Sum.inr i) (by simp [I])
    have hdot : (M.map (Int.cast : ℤ → ℚ)) (Sum.inr i) ⬝ᵥ w = (y i : ℚ) / (d : ℚ) := by
      simp only [dotProduct, M, Matrix.map_apply, of_apply, hwy]
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk])
        (fun h => (h (Finset.mem_univ _)).elim)]
      simp
    rw [hdot] at hi
    simp only [r, Sum.elim_inr, Int.cast_zero, div_nonneg_iff] at hi
    have hyQ : (0 : ℚ) ≤ (y i : ℚ) := by
      rcases hi with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · linarith
    exact_mod_cast hyQ
  · ext j
    have hj := hw.isMixedFeasible.1 (Sum.inl (Sum.inl j)) (by simp [E])
    have hdot : ((Aᵀ *ᵥ y) j : ℚ) / (d : ℚ) = 0 := by
      rw [mulVec, dotProduct, Int.cast_sum, Finset.sum_div]
      simpa only [dotProduct, M, r, Matrix.map_apply, of_apply, Sum.elim_inl, Int.cast_zero,
        Matrix.transpose_apply, hwy, Int.cast_mul, mul_div_assoc] using hj
    have h0 : ((Aᵀ *ᵥ y) j : ℚ) = 0 := (div_eq_zero_iff.mp hdot).resolve_right hd_posQ.ne'
    exact_mod_cast h0
  · have hb_eq := hw.isMixedFeasible.1 (Sum.inl (Sum.inr ())) (by simp [E])
    have hdot : ((y ⬝ᵥ b : ℤ) : ℚ) / (d : ℚ) = -1 := by
      rw [dotProduct, Int.cast_sum, Finset.sum_div]
      have hsum : (∑ i : Fin m, ((y i * b i : ℤ) : ℚ) / (d : ℚ)) =
          (M.map (Int.cast : ℤ → ℚ)) (Sum.inl (Sum.inr ())) ⬝ᵥ w := by
        simp only [dotProduct, M, Matrix.map_apply, of_apply, hwy]
        exact Finset.sum_congr rfl fun i _ => by push_cast; ring
      rw [hsum]; simpa only [r, Sum.elim_inl, Sum.elim_inr, Int.cast_neg, Int.cast_one] using hb_eq
    have hneg : ((y ⬝ᵥ b : ℤ) : ℚ) < 0 := by
      have : ((y ⬝ᵥ b : ℤ) : ℚ) = -(d : ℚ) := by
        have := (div_eq_iff hd_posQ.ne').mp hdot; linarith
      linarith
    exact_mod_cast hneg

/-! ### Perturbed full-dimensional reduction and executable LP decision procedure -/

private def lpBasicExp (s : ℕ) : ℕ := (3 * s + 3) * (6 * s)
private def lpScaleExp (s : ℕ) : ℕ := lpBasicExp s + s + 1
private def lpRadiusExp (s : ℕ) : ℕ := lpScaleExp s + 2 * s + 4

private def lpAugRows (C : List LinearInequality) (s : ℕ) : List (List ℤ) :=
  let Q : ℤ := (2 : ℤ) ^ lpScaleExp s
  let orig := C.map fun c => (List.range s).map fun j => Q * c.coeffs.getD j 0
  let posBox := (List.range s).map fun k =>
    (List.range s).map fun j => if j = k then (1 : ℤ) else 0
  let negBox := (List.range s).map fun k =>
    (List.range s).map fun j => if j = k then (-1 : ℤ) else 0
  orig ++ (posBox ++ negBox)

private def lpAugRhs (C : List LinearInequality) (s : ℕ) : List ℤ :=
  let Q : ℤ := (2 : ℤ) ^ lpScaleExp s
  let B : ℤ := (2 : ℤ) ^ lpBasicExp s + 1
  (C.map fun c => Q * c.bound + 1) ++ ((List.range (2 * s)).map fun _ => B)

/-- Executable polynomial-time decision procedure for rational linear-programming feasibility
`LPFeasibility` via Khachiyan's rounded ellipsoid method. -/
def decideLP (C : List LinearInequality) : Bool :=
  let s := (LPFeasibility.encSystem C).length
  if s = 0 then true
  else decideRoundedEllipsoid s (lpRadiusExp s) (lpAugRows C s) (lpAugRhs C s)

/-! ### Encoding size bounds and characterization of the perturbed polyhedron -/

private theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

private theorem length_frameBits_lp (w : List Bool) : (frameBits w).length = 2 * w.length + 1 := by
  simp [frameBits, Nat.mul_comm]

private theorem length_le_length_encList_lp {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    xs.length ≤ (encList enc xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frameBits_lp, List.length_cons]; omega

private theorem length_le_encList_of_mem_lp {α : Type} (enc : α ↪ List Bool) {xs : List α} {x : α}
    (hx : x ∈ xs) : (enc x).length ≤ (encList enc xs).length := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [encList_cons, List.length_append, length_frameBits_lp]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem lp_entry_abs_le {C : List LinearInequality} {c : LinearInequality} (hc : c ∈ C)
    {z : ℤ} (hz : z ∈ c.coeffs ∨ z = c.bound) :
    |z| ≤ ((2 ^ (LPFeasibility.encSystem C).length : ℕ) : ℤ) := by
  have hlen : (encSignedInt z).length ≤ (LPFeasibility.encSystem C).length := by
    refine le_trans ?_ (length_le_encList_of_mem_lp encLinearInequality hc)
    rw [encLinearInequality_apply, encPair_apply, List.length_append, length_frameBits_lp]
    dsimp only
    rcases hz with hz | rfl
    · have h1 := length_le_encList_of_mem_lp encSignedInt hz; omega
    · omega
  have habs : z.natAbs < 2 ^ (encSignedInt z).length := by
    by_cases hz0 : z = 0
    · subst hz0; simp
    · have hdef : (encSignedInt z).length = (encodeBinaryNat z.natAbs).length + 1 := by
        change (encodeSignedBinaryInt z).length = _
        rw [encodeSignedBinaryInt_def]; simp [hz0]
      rw [hdef]
      exact (lt_two_pow_length_encodeBinaryNat z.natAbs).trans
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have h2 : 2 ^ (encSignedInt z).length ≤ 2 ^ (LPFeasibility.encSystem C).length :=
    Nat.pow_le_pow_right (by omega) hlen
  rw [← Int.natCast_natAbs]
  exact_mod_cast (habs.trans_le h2).le

private theorem lp_coeffs_len_le {C : List LinearInequality} {c : LinearInequality} (hc : c ∈ C) :
    c.coeffs.length ≤ (LPFeasibility.encSystem C).length := by
  have h1 := length_le_length_encList_lp encSignedInt c.coeffs
  have h2 := length_le_encList_of_mem_lp encLinearInequality hc
  rw [encLinearInequality_apply, encPair_apply, List.length_append, length_frameBits_lp] at h2
  dsimp only [LPFeasibility.encSystem] at h2 ⊢
  omega

private theorem lp_abs_matrix_le (C : List LinearInequality) (n : ℕ)
    (i : Fin C.length) (j : Fin n) :
    |LPFeasibility.matrix C n i j| ≤ ((2 ^ (LPFeasibility.encSystem C).length : ℕ) : ℤ) := by
  simp only [LPFeasibility.matrix, of_apply]
  by_cases hj : j.val < C[i.val].coeffs.length
  · exact lp_entry_abs_le (List.getElem_mem i.isLt)
      (Or.inl (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj))
  · rw [List.getD_eq_default _ _ (not_lt.mp hj), abs_zero]; positivity

private theorem lp_abs_rhs_le (C : List LinearInequality) (i : Fin C.length) :
    |LPFeasibility.rhs C i| ≤ ((2 ^ (LPFeasibility.encSystem C).length : ℕ) : ℤ) :=
  lp_entry_abs_le (List.getElem_mem i.isLt) (Or.inr rfl)

private theorem two_mul_factorial_pow_le {k s : ℕ} (hs : 1 ≤ s) (hk : k ≤ 2 * s) :
    2 * (k ! * (2 ^ s + 1) ^ k) ≤ 2 ^ lpBasicExp s := by
  set M := 2 ^ (3 * s + 3)
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  have hkM : k ≤ M := (by omega : k ≤ 3 * s + 3).trans Nat.lt_two_pow_self.le
  have hbase : 2 ^ s + 1 ≤ M := by
    have h1 : 2 ^ s + 1 ≤ 2 ^ (s + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := s); omega
    exact h1.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have h2M : 2 ≤ M := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 3 * s + 3)
  calc 2 * (k ! * (2 ^ s + 1) ^ k)
      ≤ M * (M ^ k * M ^ k) :=
        Nat.mul_le_mul h2M (Nat.mul_le_mul
          ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hkM k))
          (Nat.pow_le_pow_left hbase k))
    _ = M ^ (2 * k + 1) := by rw [← pow_add, ← pow_succ']; ring_nf
    _ ≤ M ^ (6 * s) := Nat.pow_le_pow_right hM1 (by omega)
    _ = 2 ^ lpBasicExp s := by dsimp only [M, lpBasicExp]; rw [← pow_mul]

private theorem mem_lpAugPolyhedron_iff (C : List LinearInequality) (s : ℕ) (x : Fin s → ℝ) :
    x ∈ intPolyhedron s (lpAugRows C s) (lpAugRhs C s) ↔
      (∀ i : Fin C.length,
        (2 : ℝ) ^ lpScaleExp s *
            (∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * x j) ≤
          (2 : ℝ) ^ lpScaleExp s * (C[i.val].bound : ℝ) + 1) ∧
      (∀ k : Fin s, |x k| ≤ (2 : ℝ) ^ lpBasicExp s + 1) := by
  have hlen : (lpAugRows C s).length = C.length + (s + s) := by simp [lpAugRows]
  have hrow_orig : ∀ i : Fin C.length,
      (∑ j : Fin s, (((lpAugRows C s).getD i.val []).getD j.val 0 : ℝ) * x j ≤
        ((lpAugRhs C s).getD i.val 0 : ℝ)) ↔
      (2 : ℝ) ^ lpScaleExp s * (∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * x j) ≤
        (2 : ℝ) ^ lpScaleExp s * (C[i.val].bound : ℝ) + 1 := fun i => by
    have hr : (lpAugRows C s).getD i.val [] =
        (List.range s).map fun j => (2 : ℤ) ^ lpScaleExp s * C[i.val].coeffs.getD j 0 := by
      dsimp only [lpAugRows]
      rw [List.getD_append _ _ _ _ (by simp [i.isLt]),
        List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map]
    have hb : (lpAugRhs C s).getD i.val 0 = (2 : ℤ) ^ lpScaleExp s * C[i.val].bound + 1 := by
      dsimp only [lpAugRhs]
      rw [List.getD_append _ _ _ _ (by simp [i.isLt]),
        List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map]
    rw [hr, hb, Finset.mul_sum]
    have hsum : (∑ j : Fin s,
        ((((List.range s).map fun j => (2 : ℤ) ^ lpScaleExp s * C[i.val].coeffs.getD j 0).getD
          j.val 0 : ℤ) : ℝ) * x j) =
        ∑ j : Fin s, (2 : ℝ) ^ lpScaleExp s * ((C[i.val].coeffs.getD j.val 0 : ℝ) * x j) :=
      Finset.sum_congr rfl fun j _ => by rw [getD_map_range _ 0 j.isLt]; push_cast; ring
    rw [hsum]; push_cast; rfl
  have hrow_pos : ∀ k : Fin s,
      (∑ j : Fin s, (((lpAugRows C s).getD (C.length + k.val) []).getD j.val 0 : ℝ) * x j ≤
        ((lpAugRhs C s).getD (C.length + k.val) 0 : ℝ)) ↔
      x k ≤ (2 : ℝ) ^ lpBasicExp s + 1 := fun k => by
    have hr : (lpAugRows C s).getD (C.length + k.val) [] =
        (List.range s).map fun j => if j = k.val then (1 : ℤ) else 0 := by
      dsimp only [lpAugRows]
      rw [List.getD_append_right _ _ _ _ (by simp),
        show C.length + k.val - (C.map _).length = k.val by simp,
        List.getD_append _ _ _ _ (by simp [k.isLt]), getD_map_range _ [] k.isLt]
    have hb : (lpAugRhs C s).getD (C.length + k.val) 0 = (2 : ℤ) ^ lpBasicExp s + 1 := by
      dsimp only [lpAugRhs]
      rw [List.getD_append_right _ _ _ _ (by simp),
        show C.length + k.val - (C.map _).length = k.val by simp, getD_map_range _ 0 (by omega)]
    rw [hr, hb]
    have hsum : (∑ j : Fin s,
        ((((List.range s).map fun j => if j = k.val then (1 : ℤ) else 0).getD
          j.val 0 : ℤ) : ℝ) * x j) = x k := by
      rw [Fintype.sum_eq_single k fun j hj => by
        rw [getD_map_range _ 0 j.isLt]; simp [show j.val ≠ k.val from fun h => hj (Fin.ext h)]]
      rw [getD_map_range _ 0 k.isLt]; simp
    rw [hsum]; push_cast; rfl
  have hrow_neg : ∀ k : Fin s,
      (∑ j : Fin s, (((lpAugRows C s).getD (C.length + s + k.val) []).getD j.val 0 : ℝ) * x j ≤
        ((lpAugRhs C s).getD (C.length + s + k.val) 0 : ℝ)) ↔
      -x k ≤ (2 : ℝ) ^ lpBasicExp s + 1 := fun k => by
    have hr : (lpAugRows C s).getD (C.length + s + k.val) [] =
        (List.range s).map fun j => if j = k.val then (-1 : ℤ) else 0 := by
      dsimp only [lpAugRows]
      rw [List.getD_append_right _ _ _ _ (by simp; omega),
        show C.length + s + k.val - (C.map _).length = s + k.val by simp; omega,
        List.getD_append_right _ _ _ _ (by simp),
        show s + k.val - ((List.range s).map _).length = k.val by simp, getD_map_range _ [] k.isLt]
    have hb : (lpAugRhs C s).getD (C.length + s + k.val) 0 = (2 : ℤ) ^ lpBasicExp s + 1 := by
      dsimp only [lpAugRhs]
      rw [List.getD_append_right _ _ _ _ (by simp; omega),
        show C.length + s + k.val - (C.map _).length = s + k.val by simp; omega,
        getD_map_range _ 0 (by omega)]
    rw [hr, hb]
    have hsum : (∑ j : Fin s,
        ((((List.range s).map fun j => if j = k.val then (-1 : ℤ) else 0).getD
          j.val 0 : ℤ) : ℝ) * x j) = -x k := by
      rw [Fintype.sum_eq_single k fun j hj => by
        rw [getD_map_range _ 0 j.isLt]; simp [show j.val ≠ k.val from fun h => hj (Fin.ext h)]]
      rw [getD_map_range _ 0 k.isLt]; simp
    rw [hsum]; push_cast; rfl
  constructor
  · intro hx
    refine ⟨fun i => (hrow_orig i).mp (hx i.val (by rw [hlen]; omega)), fun k => ?_⟩
    have hp := (hrow_pos k).mp (hx (C.length + k.val) (by rw [hlen]; omega))
    have hn := (hrow_neg k).mp (hx (C.length + s + k.val) (by rw [hlen]; omega))
    exact abs_le.mpr ⟨by linarith, hp⟩
  · rintro ⟨horig, hbox⟩ idx hidx
    rw [hlen] at hidx
    by_cases h1 : idx < C.length
    · exact (hrow_orig ⟨idx, h1⟩).mpr (horig ⟨idx, h1⟩)
    · by_cases h2 : idx < C.length + s
      · let k : Fin s := ⟨idx - C.length, by omega⟩
        rw [show idx = C.length + k.val by dsimp only [k]; omega]
        exact (hrow_pos k).mpr (abs_le.mp (hbox k)).2
      · let k : Fin s := ⟨idx - C.length - s, by omega⟩
        rw [show idx = C.length + s + k.val by dsimp only [k]; omega]
        exact (hrow_neg k).mpr (by linarith [(abs_le.mp (hbox k)).1])

/-! ### Correctness and polynomial-time complexity of `decideLP` -/

/-- `decideLP C = true` if and only if the integer-coefficient linear inequality system `C` admits
a rational solution (`C ∈ LPFeasibility`). -/
theorem decideLP_eq_true_iff (C : List LinearInequality) :
    decideLP C = true ↔ C ∈ LPFeasibility := by
  dsimp only [decideLP]
  set s := (LPFeasibility.encSystem C).length with hs_def
  by_cases hs0 : s = 0
  · simp only [hs0, ↓reduceIte, true_iff]
    have hCnil : C = [] := List.eq_nil_of_length_eq_zero (by
      have h1 : C.length ≤ s := length_le_length_encList_lp encLinearInequality C
      omega)
    rw [hCnil]; exact ⟨0, by simp⟩
  simp only [hs0, ↓reduceIte]
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
  set E := lpBasicExp s; set qExp := lpScaleExp s; set L := lpRadiusExp s
  have hL1 : 1 ≤ L := by dsimp only [L, lpRadiusExp]; omega
  have hrow : ∀ c ∈ C, c.coeffs.length ≤ s := fun _ hc => lp_coeffs_len_le hc
  have hm_le : C.length ≤ s := length_le_length_encList_lp encLinearInequality C
  have h2s_gt : s < 2 ^ s := Nat.lt_two_pow_self
  constructor
  · intro hdec
    obtain ⟨x, hx⟩ := decideRoundedEllipsoid_sound s L (lpAugRows C s) (lpAugRhs C s) hdec
    obtain ⟨horig, _⟩ := (mem_lpAugPolyhedron_iff C s x).mp hx
    by_contra hnot
    have hnoQ : ¬ ∃ xQ : Fin s → ℚ,
        (LPFeasibility.matrix C s).map (Int.cast : ℤ → ℚ) *ᵥ xQ ≤
          fun i => (LPFeasibility.rhs C i : ℚ) :=
      fun h => hnot ((LPFeasibility.mem_iff_exists_mulVec_le hrow).mpr h)
    obtain ⟨y, hy0, hyA, hyb, hyN⟩ :=
      exists_int_farkas_certificate (lp_abs_matrix_le C s) (lp_abs_rhs_le C) hnoQ
    have hN2 : C.length ! * (2 ^ s + 1) ^ C.length ≤ 2 ^ E :=
      (Nat.le_mul_of_pos_left _ (by decide)).trans (two_mul_factorial_pow_le hs1 (by omega))
    have hy_le : ∀ i : Fin C.length, (y i : ℝ) ≤ (2 : ℝ) ^ E := fun i => by
      have hz : y i ≤ ((2 ^ E : ℕ) : ℤ) := (hyN i).trans (by exact_mod_cast hN2)
      exact_mod_cast hz
    have hy_nn : ∀ i : Fin C.length, (0 : ℝ) ≤ (y i : ℝ) := fun i => by exact_mod_cast hy0 i
    set Q : ℝ := (2 : ℝ) ^ qExp
    have hsum_ineq :
        ∑ i : Fin C.length, (y i : ℝ) *
            (Q * ∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * x j) ≤
          ∑ i : Fin C.length, (y i : ℝ) * (Q * (C[i.val].bound : ℝ) + 1) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (horig i) (hy_nn i)
    have hlhs0 : ∑ i : Fin C.length, (y i : ℝ) *
        (Q * ∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * x j) = 0 := by
      calc ∑ i : Fin C.length, (y i : ℝ) *
              (Q * ∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * x j)
          = ∑ i : Fin C.length, ∑ j : Fin s,
              Q * ((y i : ℝ) * (C[i.val].coeffs.getD j.val 0 : ℝ)) * x j :=
            Finset.sum_congr rfl fun i _ => by
              simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin s, Q *
              (∑ i : Fin C.length, (y i : ℝ) * (C[i.val].coeffs.getD j.val 0 : ℝ)) * x j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => by simp only [Finset.mul_sum, Finset.sum_mul]
        _ = 0 := Finset.sum_eq_zero fun j _ => by
            have hj0 : ∑ i : Fin C.length, C[i.val].coeffs.getD j.val 0 * y i = 0 := by
              simpa only [mulVec, dotProduct, Matrix.transpose_apply, LPFeasibility.matrix,
                of_apply, Pi.zero_apply] using congrFun hyA j
            have hjR : ∑ i : Fin C.length, (y i : ℝ) * (C[i.val].coeffs.getD j.val 0 : ℝ) = 0 := by
              have hcomm : ∑ i : Fin C.length, y i * C[i.val].coeffs.getD j.val 0 = 0 := by
                simpa only [mul_comm] using hj0
              exact_mod_cast hcomm
            rw [hjR, mul_zero, zero_mul]
    have hyb_le : ((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) ≤ -1 := by
      have hz : y ⬝ᵥ LPFeasibility.rhs C ≤ -1 := by omega
      exact_mod_cast hz
    have hrhs_eq : ∑ i : Fin C.length, (y i : ℝ) * (Q * (C[i.val].bound : ℝ) + 1) =
        Q * ((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) + ∑ i : Fin C.length, (y i : ℝ) := by
      simp only [dotProduct, LPFeasibility.rhs, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hysum_lt : ∑ i : Fin C.length, (y i : ℝ) < Q := by
      have h1 : ∑ i : Fin C.length, (y i : ℝ) ≤ (C.length : ℝ) * (2 : ℝ) ^ E := by
        calc ∑ i : Fin C.length, (y i : ℝ) ≤ ∑ _i : Fin C.length, (2 : ℝ) ^ E :=
              Finset.sum_le_sum fun i _ => hy_le i
          _ = (C.length : ℝ) * (2 : ℝ) ^ E := by simp
      have hcl_lt : (C.length : ℝ) < (2 : ℝ) ^ (s + 1) := by
        have hn : C.length < 2 ^ (s + 1) := by
          have : 2 ^ s < 2 ^ (s + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        exact_mod_cast hn
      calc ∑ i : Fin C.length, (y i : ℝ) ≤ (C.length : ℝ) * (2 : ℝ) ^ E := h1
        _ < (2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ E := mul_lt_mul_of_pos_right hcl_lt (by positivity)
        _ = Q := by dsimp only [Q, qExp, lpScaleExp]; rw [← pow_add]; congr 1; ring
    have hQnn : 0 ≤ Q := by positivity
    have hQyb : Q * ((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) ≤ -Q := by
      linarith [mul_le_mul_of_nonneg_left hyb_le hQnn]
    linarith
  · intro hfeas
    have houter : intPolyhedron s (lpAugRows C s) (lpAugRhs C s) ⊆
        {x | x ⬝ᵥ x ≤ ((2 : ℝ) ^ L) ^ 2} := by
      intro x hx
      obtain ⟨_, hbox⟩ := (mem_lpAugPolyhedron_iff C s x).mp hx
      have hcoord : ∀ k : Fin s, x k ^ 2 ≤ ((2 : ℝ) ^ (E + 1)) ^ 2 := fun k => by
        have h1 : |x k| ≤ (2 : ℝ) ^ (E + 1) := by
          have h2E : (1 : ℝ) ≤ (2 : ℝ) ^ E := one_le_pow₀ (by norm_num)
          rw [pow_succ]; linarith [hbox k]
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hsR : (s : ℝ) ≤ ((2 : ℝ) ^ s) ^ 2 := by
        have h1 : (s : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast h2s_gt.le
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
        nlinarith
      calc x ⬝ᵥ x = ∑ k : Fin s, x k ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ _k : Fin s, ((2 : ℝ) ^ (E + 1)) ^ 2 := Finset.sum_le_sum fun k _ => hcoord k
        _ = (s : ℝ) * ((2 : ℝ) ^ (E + 1)) ^ 2 := by simp
        _ ≤ ((2 : ℝ) ^ s) ^ 2 * ((2 : ℝ) ^ (E + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_right hsR (by positivity)
        _ = ((2 : ℝ) ^ (E + s + 1)) ^ 2 := by rw [← mul_pow, ← pow_add]; congr 2; ring
        _ ≤ ((2 : ℝ) ^ L) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (pow_le_pow_right₀ (by norm_num)
                (by dsimp only [L, lpRadiusExp, lpScaleExp]; omega)) 2
    obtain ⟨xQ, hxQ⟩ := (LPFeasibility.mem_iff_exists_mulVec_le hrow).mp hfeas
    obtain ⟨d, p, hd, hAp, _, hpN⟩ :=
      exists_int_mulVec_le (lp_abs_matrix_le C s) (lp_abs_rhs_le C) ⟨xQ, hxQ⟩
    have hN1 : 2 * ((2 * s)! * (2 ^ s + 1) ^ (2 * s)) ≤ 2 ^ E :=
      two_mul_factorial_pow_le hs1 le_rfl
    let z : Fin s → ℝ := fun j => (p j : ℝ) / (d : ℝ)
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le one_pos hdR
    have hz_abs : ∀ j : Fin s, |z j| ≤ (2 : ℝ) ^ E := fun j => by
      have hpj : |p j| ≤ ((2 ^ E : ℕ) : ℤ) := (hpN j).trans (by exact_mod_cast hN1)
      have hpR : |(p j : ℝ)| ≤ (2 : ℝ) ^ E := by exact_mod_cast hpj
      dsimp only [z]; rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      exact hpR.trans (le_mul_of_one_le_right (by positivity) hdR)
    have hz_feas : ∀ i : Fin C.length,
        ∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * z j ≤ (C[i.val].bound : ℝ) := fun i => by
      have hi : ((∑ j : Fin s, C[i.val].coeffs.getD j.val 0 * p j : ℤ) : ℝ) ≤
          (d : ℝ) * (C[i.val].bound : ℝ) := by
        simpa only [mulVec, dotProduct, LPFeasibility.matrix, of_apply, LPFeasibility.rhs,
          Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast] using
          (Int.cast_le (R := ℝ)).mpr (hAp i)
      have hmul : (∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * z j) * (d : ℝ) =
          ((∑ j : Fin s, C[i.val].coeffs.getD j.val 0 * p j : ℤ) : ℝ) := by
        rw [Finset.sum_mul, Int.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [z]; rw [Int.cast_mul, mul_assoc, div_mul_cancel₀ _ hd_pos.ne']
      exact le_of_mul_le_mul_right (by linarith) hd_pos
    refine decideRoundedEllipsoid_complete hs1 hL1 (lpAugRows C s) (lpAugRhs C s) houter
      (z := z) fun x hx => ?_
    rw [Set.mem_ofPred_eq] at hx
    have hdiff : ∀ j : Fin s, |x j - z j| ≤ ((2 : ℝ) ^ L)⁻¹ := fun j => by
      have hj2 : (x j - z j) ^ 2 ≤ (((2 : ℝ) ^ L)⁻¹) ^ 2 :=
        (Finset.single_le_sum (f := fun k : Fin s => (x k - z k) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
          (by simpa [dotProduct, sq] using hx)
      exact abs_le_of_sq_le_sq hj2 (by positivity)
    rw [mem_lpAugPolyhedron_iff]
    refine ⟨fun i => ?_, fun k => ?_⟩
    · have hsplit : ∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * x j =
          (∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * z j) +
            ∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * (x j - z j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have herr : (2 : ℝ) ^ qExp *
          (∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * (x j - z j)) ≤ 1 := by
        have hterm : ∀ j : Fin s,
            |(C[i.val].coeffs.getD j.val 0 : ℝ) * (x j - z j)| ≤
              (2 : ℝ) ^ s * ((2 : ℝ) ^ L)⁻¹ := fun j => by
          have ha : |(C[i.val].coeffs.getD j.val 0 : ℝ)| ≤ (2 : ℝ) ^ s := by
            have haz : |C[i.val].coeffs.getD j.val 0| ≤ ((2 ^ s : ℕ) : ℤ) :=
              lp_abs_matrix_le C s i j
            exact_mod_cast haz
          rw [abs_mul]; exact mul_le_mul ha (hdiff j) (abs_nonneg _) (by positivity)
        have hsum_le : ∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * (x j - z j) ≤
            (s : ℝ) * ((2 : ℝ) ^ s * ((2 : ℝ) ^ L)⁻¹) := by
          calc ∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * (x j - z j)
              ≤ ∑ j : Fin s, |(C[i.val].coeffs.getD j.val 0 : ℝ) * (x j - z j)| :=
                Finset.sum_le_sum fun j _ => le_abs_self _
            _ ≤ ∑ _j : Fin s, (2 : ℝ) ^ s * ((2 : ℝ) ^ L)⁻¹ :=
                Finset.sum_le_sum fun j _ => hterm j
            _ = (s : ℝ) * ((2 : ℝ) ^ s * ((2 : ℝ) ^ L)⁻¹) := by simp
        have hsR : (s : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast h2s_gt.le
        calc (2 : ℝ) ^ qExp * (∑ j : Fin s, (C[i.val].coeffs.getD j.val 0 : ℝ) * (x j - z j))
            ≤ (2 : ℝ) ^ qExp * ((s : ℝ) * ((2 : ℝ) ^ s * ((2 : ℝ) ^ L)⁻¹)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ ≤ (2 : ℝ) ^ qExp * ((2 : ℝ) ^ s * ((2 : ℝ) ^ s * ((2 : ℝ) ^ L)⁻¹)) := by gcongr
          _ = (2 : ℝ) ^ (qExp + 2 * s) / (2 : ℝ) ^ L := by
              rw [div_eq_mul_inv, pow_add, two_mul, pow_add]; ring
          _ ≤ 1 := (div_le_one (by positivity)).mpr
              (pow_le_pow_right₀ (by norm_num) (by dsimp only [L, lpRadiusExp]; omega))
      rw [hsplit, mul_add]
      linarith [mul_le_mul_of_nonneg_left (hz_feas i) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ qExp)]
    · have h1 : ((2 : ℝ) ^ L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have htri : |x k| ≤ |z k| + |x k - z k| := by
        simpa only [add_sub_cancel] using abs_add_le (z k) (x k - z k)
      linarith [hz_abs k, hdiff k]

section PolyTime

private theorem encList_bridge_lp {α : Type} (enc : α ↪ List Bool) :
    HasCslibEncoding (fun xs : List α => encodeFramedBoolLists (xs.map enc)) (encList enc) :=
  HasCslibEncoding.of_framedList fun xs => by simp [encodeFramedBoolLists_def, List.flatMap_map]

private theorem encList_length_lp {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (encList enc) unaryUnit List.length :=
  (encList_bridge_lp enc).of_cslib.comp
    (computableInPolyTime_reencode_along computableInPolyTime_framedBoolLists_length
      (List.map enc) (fun _ => rfl) (fun xs => by simp))

private theorem encList_getD_lp {α : Type} (enc : α ↪ List Bool) (d : α) :
    ComputableInPolyTime (encodeProdList (encList enc) unaryUnit) enc
      (fun p : List α × ℕ => p.1.getD p.2 d) := by
  have hraw : ComputableInPolyTime (encodeProdList (encList enc) unaryUnit)
      (id : List Bool → List Bool) (fun p : List α × ℕ => (p.1.map enc).getD p.2 []) :=
    ((pfst.comp (encList_bridge_lp enc).of_cslib).prodMk psnd).comp
      (computableInPolyTime_reencode_along computableInPolyTime_framedBoolLists_getD
        (fun p : List α × ℕ => (p.1.map enc, p.2))
        (fun ⟨_, _⟩ => by simp [encodeProdList_apply]) (fun _ => rfl))
  exact computableInPolyTime_of_encode_eq
    (ComputableInPolyTime.ite (plt psnd (pfst.comp (encList_length_lp enc))) hraw
      (pconst (enc d))) fun p => by
      dsimp only [Function.comp_apply, id_eq]; by_cases h : p.2 < p.1.length <;> simp [h]

private theorem encList_build_lp {α β αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (enc : β ↪ List Bool) {bound : α → ℕ} {f : α × ℕ → β}
    (hb : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) enc f) :
    ComputableInPolyTime ea (encList enc)
      (fun x => (List.range (bound x)).map fun i => f (x, i)) :=
  (computableInPolyTime_of_encode_eq
    (eb := (id : List Bool → List Bool))
    (ec := fun xs : List β => encodeFramedBoolLists (xs.map enc))
    (computableInPolyTime_framedBoolLists_build hb
      (computableInPolyTime_of_encode_eq hf fun _ => rfl))
    fun x => by simp [List.map_map, Function.comp_def]).comp (encList_bridge_lp enc).to_cslib

private theorem encList_append_lp_eq {α : Type} (enc : α ↪ List Bool) (xs ys : List α) :
    encList enc (xs ++ ys) = encList enc xs ++ encList enc ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [encList_cons, ih, List.append_assoc]

private theorem encList_append_lp {α β αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (enc : β ↪ List Bool) {f g : α → List β}
    (hf : ComputableInPolyTime ea (encList enc) f) (hg : ComputableInPolyTime ea (encList enc) g) :
    ComputableInPolyTime ea (encList enc) (fun x => f x ++ g x) :=
  computableInPolyTime_of_encode_eq
    (papp (computableInPolyTime_of_encode_eq (ec := id) (g := fun x => encList enc (f x)) hf
        fun _ => rfl)
      (computableInPolyTime_of_encode_eq (ec := id) (g := fun x => encList enc (g x)) hg
        fun _ => rfl))
    fun x => encList_append_lp_eq enc (f x) (g x)

private theorem encList_singleton_lp {α β αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (enc : β ↪ List Bool) {f : α → β} (hf : ComputableInPolyTime ea enc f) :
    ComputableInPolyTime ea (encList enc) (fun x => [f x]) :=
  (encList_build_lp enc (pconst 1) (pfst.comp hf)).of_eq fun _ => by simp

private theorem pTwoPowZ {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea encSignedInt (fun x => (2 : ℤ) ^ f x) :=
  ((hf.comp computableInPolyTime_two_pow_unary_to_binary).comp
    computableInPolyTime_natCast_int).of_eq fun _ => by simp

private theorem pIneqCoeffs :
    ComputableInPolyTime encLinearInequality (encList encSignedInt) LinearInequality.coeffs :=
  (computableInPolyTime_reencode_along
    ((instHasCslibEncodingProd (ea := encList encSignedInt) (eb := encSignedInt)
      (encA := encList encSignedInt) (encB := encSignedInt)).of_cslib.comp pfst)
    (fun c : LinearInequality => (c.coeffs, c.bound))
    (fun _ => rfl) (fun _ => rfl))

private theorem pIneqBound :
    ComputableInPolyTime encLinearInequality encSignedInt LinearInequality.bound :=
  (computableInPolyTime_reencode_along
    ((instHasCslibEncodingProd (ea := encList encSignedInt) (eb := encSignedInt)
      (encA := encList encSignedInt) (encB := encSignedInt)).of_cslib.comp psnd)
    (fun c : LinearInequality => (c.coeffs, c.bound))
    (fun _ => rfl) (fun _ => rfl))

private theorem pIneqMk {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {cs : α → List ℤ} {b : α → ℤ}
    (hcs : ComputableInPolyTime ea (encList encSignedInt) cs)
    (hb : ComputableInPolyTime ea encSignedInt b) :
    ComputableInPolyTime ea encLinearInequality (fun x => LinearInequality.mk (cs x) (b x)) :=
  computableInPolyTime_of_encode_eq
    ((hcs.prodMk hb).comp (instHasCslibEncodingProd (ea := encList encSignedInt)
      (eb := encSignedInt) (encA := encList encSignedInt) (encB := encSignedInt)).to_cslib)
    fun _ => rfl

/-- `decideLP` is computable in deterministic polynomial time with respect to
`LPFeasibility.encSystem`. -/
theorem computableInPolyTime_decideLP :
    MultiTapePolyTime decideLP LPFeasibility.encSystem encBool := by
  let ES := LPFeasibility.encSystem
  have hs : ComputableInPolyTime ES unaryUnit (fun C => (ES C).length) :=
    computableInPolyTime_length ES
  have hE : ComputableInPolyTime ES unaryUnit (fun C => lpBasicExp (ES C).length) :=
    pmul (padd (pmul (pconst 3) hs) (pconst 3)) (pmul (pconst 6) hs)
  have hqExp : ComputableInPolyTime ES unaryUnit (fun C => lpScaleExp (ES C).length) :=
    padd (padd hE hs) (pconst 1)
  have hL : ComputableInPolyTime ES unaryUnit (fun C => lpRadiusExp (ES C).length) :=
    padd (padd hqExp (pmul (pconst 2) hs)) (pconst 4)
  have hQ : ComputableInPolyTime ES encSignedInt (fun C => (2 : ℤ) ^ lpScaleExp (ES C).length) :=
    pTwoPowZ hqExp
  have hB : ComputableInPolyTime ES encSignedInt
      (fun C => (2 : ℤ) ^ lpBasicExp (ES C).length + 1) :=
    ((pTwoPowZ hE).prodMk (pconst (1 : ℤ))).comp computableInPolyTime_add_int
  have hlenC : ComputableInPolyTime ES unaryUnit List.length :=
    encList_length_lp encLinearInequality
  let origRow (p : List LinearInequality × ℕ) : List ℤ :=
    (List.range (ES p.1).length).map fun j =>
      (2 : ℤ) ^ lpScaleExp (ES p.1).length * (p.1.getD p.2 default).coeffs.getD j 0
  have horigRow : ComputableInPolyTime (encodeProdList ES unaryUnit) (encList encSignedInt)
      origRow := by
    have hc : ComputableInPolyTime
        (encodeProdList (encodeProdList ES unaryUnit) unaryUnit) (encList encSignedInt)
        (fun q => (q.1.1.getD q.1.2 default).coeffs) :=
      ((pfst (ea := encodeProdList ES unaryUnit) (eb := unaryUnit)).comp
        (encList_getD_lp encLinearInequality default)).comp pIneqCoeffs
    have hent := (hc.prodMk psnd).comp (encList_getD_lp encSignedInt 0)
    have hQ' : ComputableInPolyTime
        (encodeProdList (encodeProdList ES unaryUnit) unaryUnit) encSignedInt
        (fun q => (2 : ℤ) ^ lpScaleExp (ES q.1.1).length) :=
      (pfst (ea := encodeProdList ES unaryUnit) (eb := unaryUnit)).comp
        ((pfst (ea := ES) (eb := unaryUnit)).comp hQ)
    exact (encList_build_lp (ea := encodeProdList ES unaryUnit) encSignedInt
      ((pfst (ea := ES) (eb := unaryUnit)).comp hs)
      ((hQ'.prodMk hent).comp computableInPolyTime_mul_int)).of_eq fun _ => rfl
  have horigRows : ComputableInPolyTime ES (encList (encList encSignedInt))
      (fun C => C.map fun c => (List.range (ES C).length).map fun j =>
        (2 : ℤ) ^ lpScaleExp (ES C).length * c.coeffs.getD j 0) :=
    (encList_build_lp (encList encSignedInt) hlenC horigRow).of_eq fun C => by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range, origRow,
        List.getD_eq_getElem _ _ (by simpa using hi)]
  have hposBox : ComputableInPolyTime ES (encList (encList encSignedInt))
      (fun C => (List.range (ES C).length).map fun k =>
        (List.range (ES C).length).map fun j => if j = k then (1 : ℤ) else 0) :=
    encList_build_lp (encList encSignedInt) hs (encList_build_lp encSignedInt (pfst.comp hs)
      (ComputableInPolyTime.of_eq
        (g := fun q : (List LinearInequality × ℕ) × ℕ => if q.2 = q.1.2 then (1 : ℤ) else 0)
        (ComputableInPolyTime.ite (peq psnd (pfst.comp psnd)) (pconst (1 : ℤ)) (pconst (0 : ℤ)))
        fun _ => by simp only [Function.comp_apply, decide_eq_true_eq]))
  have hnegBox : ComputableInPolyTime ES (encList (encList encSignedInt))
      (fun C => (List.range (ES C).length).map fun k =>
        (List.range (ES C).length).map fun j => if j = k then (-1 : ℤ) else 0) :=
    encList_build_lp (encList encSignedInt) hs (encList_build_lp encSignedInt (pfst.comp hs)
      (ComputableInPolyTime.of_eq
        (g := fun q : (List LinearInequality × ℕ) × ℕ => if q.2 = q.1.2 then (-1 : ℤ) else 0)
        (ComputableInPolyTime.ite (peq psnd (pfst.comp psnd)) (pconst (-1 : ℤ)) (pconst (0 : ℤ)))
        fun _ => by simp only [Function.comp_apply, decide_eq_true_eq]))
  have hrows : ComputableInPolyTime ES (encList (encList encSignedInt))
      (fun C => lpAugRows C (ES C).length) :=
    encList_append_lp (encList encSignedInt) horigRows
      (encList_append_lp (encList encSignedInt) hposBox hnegBox)
  have horigRhs : ComputableInPolyTime ES (encList encSignedInt)
      (fun C => C.map fun c => (2 : ℤ) ^ lpScaleExp (ES C).length * c.bound + 1) := by
    have hstep : ComputableInPolyTime (encodeProdList ES unaryUnit) encSignedInt
        (fun p : List LinearInequality × ℕ =>
          (2 : ℤ) ^ lpScaleExp (ES p.1).length * (p.1.getD p.2 default).bound + 1) :=
      ((((pfst.comp hQ).prodMk ((encList_getD_lp encLinearInequality default).comp pIneqBound)).comp
        computableInPolyTime_mul_int).prodMk (pconst (1 : ℤ))).comp computableInPolyTime_add_int
    exact (encList_build_lp encSignedInt hlenC hstep).of_eq fun C => by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by simpa using hi)]
  have hboxRhs : ComputableInPolyTime ES (encList encSignedInt)
      (fun C => (List.range (2 * (ES C).length)).map fun _ =>
        (2 : ℤ) ^ lpBasicExp (ES C).length + 1) :=
    encList_build_lp encSignedInt (pmul (pconst 2) hs) (pfst.comp hB)
  have hrhs : ComputableInPolyTime ES (encList encSignedInt)
      (fun C => lpAugRhs C (ES C).length) :=
    encList_append_lp encSignedInt horigRhs hboxRhs
  have hBr : HasCslibEncoding
      (encodeProdList (encodeProdList unaryUnit unaryUnit)
        (encodeProdList (encList (encList encSignedInt)) (encList encSignedInt)))
      encEllipsoidInput :=
    @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _
      (@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ instHasCslibEncodingUnary
        instHasCslibEncodingUnary)
      (@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _
        (instHasCslibEncodingEmb _) (instHasCslibEncodingEmb _))
  have hell : ComputableInPolyTime ES encodeBool
      (fun C => decideRoundedEllipsoid (ES C).length (lpRadiusExp (ES C).length)
        (lpAugRows C (ES C).length) (lpAugRhs C (ES C).length)) :=
    (((hs.prodMk hL).prodMk (hrows.prodMk hrhs)).comp hBr.to_cslib).comp
      (computableInPolyTime_decideRoundedEllipsoid.comp instHasCslibEncodingBool.of_cslib)
  have hdec : ComputableInPolyTime ES encodeBool decideLP :=
    (ComputableInPolyTime.ite (peq hs (pconst 0)) (pconst true) hell).of_eq fun _ => by
      simp only [decideLP, decide_eq_true_eq]; rfl
  exact hdec.comp instHasCslibEncodingBool.to_cslib

end PolyTime

/-- **Khachiyan's theorem** (1979): rational linear-programming feasibility `LPFeasibility` belongs
to deterministic polynomial time `InP`. -/
theorem lpFeasibility_mem_P : InP LPFeasibility.encSystem LPFeasibility := by
  have h : InP LPFeasibility.encSystem {C | decideLP C = true} :=
    InP.of_bool_computableInPolyTime decideLP
      (computableInPolyTime_decideLP.comp instHasCslibEncodingBool.of_cslib)
  have heq : {C | decideLP C = true} = LPFeasibility :=
    Set.ext fun C => decideLP_eq_true_iff C
  exact heq ▸ h

/-! ### Nonnegative rational equation systems and Charnes–Cooper coordinate positivity -/

private def unitIneq (len idx : ℕ) (sgn bnd : ℤ) : LinearInequality :=
  { coeffs := (List.range len).map fun j => if j = idx then sgn else 0, bound := bnd }

private def ineqHolds (c : LinearInequality) (x : ℕ → ℚ) : Prop :=
  ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j ≤ (c.bound : ℚ)

private theorem ineqHolds_unitIneq {len idx : ℕ} (hidx : idx < len) (sgn bnd : ℤ) (x : ℕ → ℚ) :
    ineqHolds (unitIneq len idx sgn bnd) x ↔ (sgn : ℚ) * x idx ≤ (bnd : ℚ) := by
  unfold ineqHolds unitIneq
  simp only [List.length_map, List.length_range, ← Fin.sum_univ_eq_sum_range]
  have hsum : (∑ j : Fin len,
      ((((List.range len).map fun k => if k = idx then sgn else 0).getD j.val 0 : ℤ) : ℚ) *
        x j.val) = (sgn : ℚ) * x idx := by
    rw [Fintype.sum_eq_single ⟨idx, hidx⟩ fun j hj => by
      rw [getD_map_range _ 0 j.isLt]; simp [show j.val ≠ idx from fun h => hj (Fin.ext h)]]
    rw [getD_map_range _ 0 hidx]; simp
  rw [hsum]

private def nonnegEqToLP (nCols : ℕ) (eqs : List (List ℤ × ℤ)) : List LinearInequality :=
  (eqs.map fun e => { coeffs := (List.range nCols).map fun j => e.1.getD j 0, bound := e.2 }) ++
  ((eqs.map fun e => { coeffs := (List.range nCols).map fun j => -e.1.getD j 0, bound := -e.2 }) ++
   ((List.range nCols).map fun k => unitIneq nCols k (-1) 0))

/-- Polynomial-time decision procedure for nonnegative rational feasibility
$\exists r \in \mathbb{Q}_{\ge 0}^n,\; A r = b$ of a list of integer equations `eqs` in `nCols`
variables. -/
def decideNonnegEqLP (nCols : ℕ) (eqs : List (List ℤ × ℤ)) : Bool :=
  decideLP (nonnegEqToLP nCols eqs)

/-- `decideNonnegEqLP nCols eqs = true` if and only if the equation system `eqs` admits an entrywise
nonnegative rational solution `r : Fin nCols → ℚ`. -/
theorem decideNonnegEqLP_eq_true_iff (nCols : ℕ) (eqs : List (List ℤ × ℤ)) :
    decideNonnegEqLP nCols eqs = true ↔
      ∃ r : Fin nCols → ℚ, (∀ j, 0 ≤ r j) ∧
        ∀ e ∈ eqs, ∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * r j = (e.2 : ℚ) := by
  unfold decideNonnegEqLP; rw [decideLP_eq_true_iff]
  change (∃ x : ℕ → ℚ, ∀ c ∈ nonnegEqToLP nCols eqs, ineqHolds c x) ↔ _
  have hpos : ∀ (e : List ℤ × ℤ) (x : ℕ → ℚ),
      ineqHolds { coeffs := (List.range nCols).map fun j => e.1.getD j 0, bound := e.2 } x ↔
        ∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * x j.val ≤ (e.2 : ℚ) := fun e x => by
    unfold ineqHolds
    simp only [List.length_map, List.length_range, ← Fin.sum_univ_eq_sum_range]
    have h : ∀ j : Fin nCols,
        (((List.range nCols).map fun k => e.1.getD k 0).getD j.val 0 : ℚ) =
          (e.1.getD j.val 0 : ℚ) := fun j => by rw [getD_map_range _ 0 j.isLt]
    simp only [h]
  have hneg : ∀ (e : List ℤ × ℤ) (x : ℕ → ℚ),
      ineqHolds { coeffs := (List.range nCols).map fun j => -e.1.getD j 0, bound := -e.2 } x ↔
        -(∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * x j.val) ≤ -(e.2 : ℚ) := fun e x => by
    unfold ineqHolds
    simp only [List.length_map, List.length_range, ← Fin.sum_univ_eq_sum_range, Int.cast_neg]
    have h : (∑ j : Fin nCols,
        ((((List.range nCols).map fun k => -e.1.getD k 0).getD j.val 0 : ℤ) : ℚ) * x j.val) =
        -(∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * x j.val) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [getD_map_range _ 0 j.isLt]; push_cast; ring
    rw [h]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => x j.val, fun j => ?_, fun e he => ?_⟩
    · have hc : unitIneq nCols j.val (-1) 0 ∈ nonnegEqToLP nCols eqs :=
        List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩))
      have h := (ineqHolds_unitIneq j.isLt (-1) 0 x).mp (hx _ hc); push_cast at h; linarith
    · have h1 := (hpos e x).mp (hx _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)))
      have h2 := (hneg e x).mp (hx _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))))
      linarith
  · rintro ⟨r, hr_nn, hr_eq⟩
    let x : ℕ → ℚ := fun k => if hk : k < nCols then r ⟨k, hk⟩ else 0
    have hxj : ∀ j : Fin nCols, x j.val = r j := fun j => by simp [x]
    refine ⟨x, fun c hc => ?_⟩
    simp only [nonnegEqToLP, List.mem_append, List.mem_map, List.mem_range] at hc
    rcases hc with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨k, hk, rfl⟩
    · rw [hpos]; simp only [hxj]; exact (hr_eq e he).le
    · rw [hneg]; simp only [hxj]; linarith [hr_eq e he]
    · rw [ineqHolds_unitIneq hk]; simp only [x, hk, ↓reduceDIte]; push_cast
      linarith [hr_nn ⟨k, hk⟩]

private def homogCoeffs (nCols : ℕ) (e : List ℤ × ℤ) (sgn : ℤ) : List ℤ :=
  ((List.range nCols).map fun j => sgn * e.1.getD j 0) ++ [sgn * (-e.2)]

private def coordPosLP (nCols : ℕ) (eqs : List (List ℤ × ℤ)) (j₀ : ℕ) : List LinearInequality :=
  (eqs.map fun e => { coeffs := homogCoeffs nCols e 1, bound := 0 }) ++
  ((eqs.map fun e => { coeffs := homogCoeffs nCols e (-1), bound := 0 }) ++
   (((List.range nCols).map fun k => unitIneq (nCols + 1) k (-1) 0) ++
    [unitIneq (nCols + 1) nCols (-1) (-1),
     unitIneq (nCols + 1) j₀ 1 1,
     unitIneq (nCols + 1) j₀ (-1) (-1)]))

/-- Charnes–Cooper homogenized polynomial-time decision procedure testing whether a bounded
nonnegative rational equation system `eqs` in `nCols` variables admits a solution with strictly
positive `j₀`-th coordinate. -/
def decideCoordPosLP (nCols : ℕ) (eqs : List (List ℤ × ℤ)) (j₀ : ℕ) : Bool :=
  decideLP (coordPosLP nCols eqs j₀)

private theorem ineqHolds_homog (nCols : ℕ) (e : List ℤ × ℤ) (sgn : ℤ) (x : ℕ → ℚ) :
    ineqHolds { coeffs := homogCoeffs nCols e sgn, bound := 0 } x ↔
      (sgn : ℚ) * ((∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * x j.val) -
        (e.2 : ℚ) * x nCols) ≤ 0 := by
  unfold ineqHolds homogCoeffs
  have hlen : (((List.range nCols).map fun j => sgn * e.1.getD j 0) ++ [sgn * (-e.2)]).length =
      nCols + 1 := by simp
  rw [hlen, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, Int.cast_zero]
  have hfirst : (∑ j : Fin nCols,
      (((((List.range nCols).map fun k => sgn * e.1.getD k 0) ++ [sgn * (-e.2)]).getD
        j.val 0 : ℤ) : ℚ) * x j.val) =
      (sgn : ℚ) * ∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * x j.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.getD_append _ _ _ _ (by simp [j.isLt]), getD_map_range _ 0 j.isLt]; push_cast; ring
  have hlast : (((((List.range nCols).map fun k => sgn * e.1.getD k 0) ++ [sgn * (-e.2)]).getD
      nCols 0 : ℤ) : ℚ) * x nCols = -((sgn : ℚ) * ((e.2 : ℚ) * x nCols)) := by
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_map, List.length_range, Nat.sub_self, List.getD_cons_zero]
    push_cast; ring
  rw [hfirst, hlast, mul_sub, ← sub_eq_add_neg]

/-- When every nonnegative solution `r` of `eqs` satisfies `r j₀ ≤ 1`,
`decideCoordPosLP nCols eqs j₀.val = true` if and only if `eqs` admits a nonnegative rational
solution `r` with `0 < r j₀`. -/
theorem decideCoordPosLP_eq_true_iff {nCols : ℕ} (eqs : List (List ℤ × ℤ)) (j₀ : Fin nCols)
    (hub : ∀ r : Fin nCols → ℚ, (∀ j, 0 ≤ r j) →
      (∀ e ∈ eqs, ∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * r j = (e.2 : ℚ)) → r j₀ ≤ 1) :
    decideCoordPosLP nCols eqs j₀.val = true ↔
      ∃ r : Fin nCols → ℚ, (∀ j, 0 ≤ r j) ∧
        (∀ e ∈ eqs, ∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * r j = (e.2 : ℚ)) ∧ 0 < r j₀ := by
  unfold decideCoordPosLP; rw [decideLP_eq_true_iff]
  change (∃ x : ℕ → ℚ, ∀ c ∈ coordPosLP nCols eqs j₀.val, ineqHolds c x) ↔ _
  have hj₀ : j₀.val < nCols + 1 := Nat.lt_succ_of_lt j₀.isLt
  have hnC : nCols < nCols + 1 := Nat.lt_succ_self nCols
  constructor
  · rintro ⟨x, hx⟩
    have ht1 : 1 ≤ x nCols := by
      have h := (ineqHolds_unitIneq hnC (-1) (-1) x).mp (hx _ (by simp [coordPosLP]))
      push_cast at h; linarith
    have ht_pos : 0 < x nCols := lt_of_lt_of_le one_pos ht1
    have hxj0 : x j₀.val = 1 := by
      have h1 := (ineqHolds_unitIneq hj₀ 1 1 x).mp (hx _ (by simp [coordPosLP]))
      have h2 := (ineqHolds_unitIneq hj₀ (-1) (-1) x).mp (hx _ (by simp [coordPosLP]))
      push_cast at h1 h2; linarith
    refine ⟨fun j => x j.val / x nCols, fun j => ?_, fun e he => ?_, ?_⟩
    · have hc : unitIneq (nCols + 1) j.val (-1) 0 ∈ coordPosLP nCols eqs j₀.val :=
        List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)))
      have h := (ineqHolds_unitIneq (Nat.lt_succ_of_lt j.isLt) (-1) 0 x).mp (hx _ hc)
      push_cast at h; exact div_nonneg (by linarith) ht_pos.le
    · have h1 := (ineqHolds_homog nCols e 1 x).mp
        (hx _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)))
      have h2 := (ineqHolds_homog nCols e (-1) x).mp
        (hx _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))))
      push_cast at h1 h2
      calc ∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * (x j.val / x nCols)
          = (∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * x j.val) / x nCols := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
        _ = (e.2 : ℚ) * x nCols / x nCols := by congr 1; linarith
        _ = (e.2 : ℚ) := mul_div_cancel_right₀ _ ht_pos.ne'
    · dsimp only; rw [hxj0]; exact div_pos one_pos ht_pos
  · rintro ⟨r, hr_nn, hr_eq, hr_pos⟩
    let t : ℚ := (r j₀)⁻¹
    have ht1 : 1 ≤ t := by
      dsimp only [t]; rw [le_inv_comm₀ one_pos hr_pos, inv_one]; exact hub r hr_nn hr_eq
    have ht_nn : 0 ≤ t := le_trans zero_le_one ht1
    let x : ℕ → ℚ := fun k =>
      if hk : k < nCols then t * r ⟨k, hk⟩ else if k = nCols then t else 0
    have hxj : ∀ j : Fin nCols, x j.val = t * r j := fun j => by simp [x]
    have hxn : x nCols = t := by simp [x]
    have hxj0 : x j₀.val = 1 := by rw [hxj j₀]; exact inv_mul_cancel₀ hr_pos.ne'
    have hhom : ∀ e ∈ eqs,
        (∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * x j.val) - (e.2 : ℚ) * x nCols = 0 :=
      fun e he => by
        simp only [hxj, hxn]
        have hs : (∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * (t * r j)) =
            t * ∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * r j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [hs, hr_eq e he]; ring
    refine ⟨x, fun c hc => ?_⟩
    simp only [coordPosLP, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · rw [ineqHolds_homog, hhom e he, mul_zero]
    · rw [ineqHolds_homog, hhom e he, mul_zero]
    · rw [ineqHolds_unitIneq (Nat.lt_succ_of_lt hk), hxj ⟨k, hk⟩]
      have hm := mul_nonneg ht_nn (hr_nn ⟨k, hk⟩); push_cast; linarith
    · rw [ineqHolds_unitIneq hnC, hxn]; push_cast; linarith
    · rw [ineqHolds_unitIneq hj₀, hxj0]; norm_num
    · rw [ineqHolds_unitIneq hj₀, hxj0]; norm_num

section EqLPPolyTime

private theorem unitIneq_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {len idx : α → ℕ} (sgn bnd : ℤ)
    (hlen : ComputableInPolyTime ea unaryUnit len)
    (hidx : ComputableInPolyTime ea unaryUnit idx) :
    ComputableInPolyTime ea encLinearInequality (fun x => unitIneq (len x) (idx x) sgn bnd) := by
  have hcs : ComputableInPolyTime ea (encList encSignedInt)
      (fun x => (List.range (len x)).map fun j => if j = idx x then sgn else 0) :=
    encList_build_lp encSignedInt hlen (ComputableInPolyTime.of_eq
      (g := fun p : α × ℕ => if p.2 = idx p.1 then sgn else 0)
      (ComputableInPolyTime.ite (peq psnd (pfst.comp hidx)) (pconst sgn) (pconst (0 : ℤ)))
      fun _ => by simp only [Function.comp_apply, decide_eq_true_eq])
  exact pIneqMk hcs (pconst bnd)

/-- `decideNonnegEqLP` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_decideNonnegEqLP :
    MultiTapePolyTime (fun p : ℕ × List (List ℤ × ℤ) => decideNonnegEqLP p.1 p.2)
      (encPair encUnary (encList (encPair (encList encSignedInt) encSignedInt))) encBool := by
  let ER := encPair (encList encSignedInt) encSignedInt
  let EI := encodeProdList unaryUnit (encList ER)
  have hBrI : HasCslibEncoding EI (encPair encUnary (encList ER)) :=
    @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ instHasCslibEncodingUnary
      (instHasCslibEncodingEmb _)
  have hBrR : HasCslibEncoding (encodeProdList (encList encSignedInt) encSignedInt) ER :=
    @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ (instHasCslibEncodingEmb _)
      (instHasCslibEncodingEmb _)
  have hnC : ComputableInPolyTime EI unaryUnit Prod.fst := pfst
  have heqs : ComputableInPolyTime EI (encList ER) Prod.snd := psnd
  have heqLen : ComputableInPolyTime EI unaryUnit (fun p => p.2.length) :=
    heqs.comp (encList_length_lp ER)
  have hgetEq : ComputableInPolyTime (encodeProdList EI unaryUnit) ER
      (fun q => q.1.2.getD q.2 ([], 0)) :=
    ((pfst.comp heqs).prodMk psnd).comp (encList_getD_lp ER ([], 0))
  have he1 : ComputableInPolyTime (encodeProdList EI unaryUnit) (encList encSignedInt)
      (fun q => (q.1.2.getD q.2 ([], 0)).1) := (hgetEq.comp hBrR.of_cslib).comp pfst
  have he2 : ComputableInPolyTime (encodeProdList EI unaryUnit) encSignedInt
      (fun q => (q.1.2.getD q.2 ([], 0)).2) := (hgetEq.comp hBrR.of_cslib).comp psnd
  have hposCs : ComputableInPolyTime (encodeProdList EI unaryUnit) (encList encSignedInt)
      (fun q => (List.range q.1.1).map fun j => (q.1.2.getD q.2 ([], 0)).1.getD j 0) :=
    encList_build_lp encSignedInt (pfst.comp hnC)
      (((pfst.comp he1).prodMk psnd).comp (encList_getD_lp encSignedInt 0))
  have hpos : ComputableInPolyTime EI LPFeasibility.encSystem
      (fun x => x.2.map fun e =>
        LinearInequality.mk ((List.range x.1).map fun j => e.1.getD j 0) e.2) :=
    (encList_build_lp encLinearInequality heqLen (pIneqMk hposCs he2)).of_eq fun x => by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by simpa using hi)]
  have hnegCs : ComputableInPolyTime (encodeProdList EI unaryUnit) (encList encSignedInt)
      (fun q => (List.range q.1.1).map fun j => -(q.1.2.getD q.2 ([], 0)).1.getD j 0) :=
    encList_build_lp encSignedInt (pfst.comp hnC)
      ((((pfst.comp he1).prodMk psnd).comp (encList_getD_lp encSignedInt 0)).comp
        computableInPolyTime_neg_int)
  have hneg : ComputableInPolyTime EI LPFeasibility.encSystem
      (fun x => x.2.map fun e =>
        LinearInequality.mk ((List.range x.1).map fun j => -e.1.getD j 0) (-e.2)) :=
    (encList_build_lp encLinearInequality heqLen
      (pIneqMk hnegCs (he2.comp computableInPolyTime_neg_int))).of_eq fun x => by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply,
        List.getD_eq_getElem _ _ (by simpa using hi)]
  have hnn : ComputableInPolyTime EI LPFeasibility.encSystem
      (fun x => (List.range x.1).map fun k => unitIneq x.1 k (-1) 0) :=
    encList_build_lp encLinearInequality hnC (unitIneq_poly (-1) 0 (pfst.comp hnC) psnd)
  exact hBrI.of_cslib.comp
    ((encList_append_lp encLinearInequality hpos
      (encList_append_lp encLinearInequality hneg hnn)).comp computableInPolyTime_decideLP)

/-- `decideCoordPosLP` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_decideCoordPosLP :
    MultiTapePolyTime (fun p : (ℕ × List (List ℤ × ℤ)) × ℕ => decideCoordPosLP p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair (encList encSignedInt) encSignedInt))) encUnary)
      encBool := by
  let ER := encPair (encList encSignedInt) encSignedInt
  let EP := encodeProdList unaryUnit (encList ER)
  let EI := encodeProdList EP unaryUnit
  have hBrP : HasCslibEncoding EP (encPair encUnary (encList ER)) :=
    @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ instHasCslibEncodingUnary
      (instHasCslibEncodingEmb _)
  have hBrI : HasCslibEncoding EI (encPair (encPair encUnary (encList ER)) encUnary) :=
    @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ hBrP instHasCslibEncodingUnary
  have hBrR : HasCslibEncoding (encodeProdList (encList encSignedInt) encSignedInt) ER :=
    @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ (instHasCslibEncodingEmb _)
      (instHasCslibEncodingEmb _)
  have hnC : ComputableInPolyTime EI unaryUnit (fun x => x.1.1) := pfst.comp pfst
  have heqs : ComputableInPolyTime EI (encList ER) (fun x => x.1.2) := pfst.comp psnd
  have hj₀ : ComputableInPolyTime EI unaryUnit Prod.snd := psnd
  have heqLen : ComputableInPolyTime EI unaryUnit (fun x => x.1.2.length) :=
    heqs.comp (encList_length_lp ER)
  have hgetEq : ComputableInPolyTime (encodeProdList EI unaryUnit) ER
      (fun q => q.1.1.2.getD q.2 ([], 0)) :=
    ((pfst.comp heqs).prodMk psnd).comp (encList_getD_lp ER ([], 0))
  have he1 : ComputableInPolyTime (encodeProdList EI unaryUnit) (encList encSignedInt)
      (fun q => (q.1.1.2.getD q.2 ([], 0)).1) := (hgetEq.comp hBrR.of_cslib).comp pfst
  have he2 : ComputableInPolyTime (encodeProdList EI unaryUnit) encSignedInt
      (fun q => (q.1.1.2.getD q.2 ([], 0)).2) := (hgetEq.comp hBrR.of_cslib).comp psnd
  have homog (sgn : ℤ) : ComputableInPolyTime EI LPFeasibility.encSystem
      (fun x => x.1.2.map fun e => LinearInequality.mk (homogCoeffs x.1.1 e sgn) 0) := by
    have hfront : ComputableInPolyTime (encodeProdList EI unaryUnit) (encList encSignedInt)
        (fun q => (List.range q.1.1.1).map fun j => sgn * (q.1.1.2.getD q.2 ([], 0)).1.getD j 0) :=
      encList_build_lp encSignedInt (pfst.comp hnC)
        (((pconst sgn).prodMk (((pfst.comp he1).prodMk psnd).comp
          (encList_getD_lp encSignedInt 0))).comp computableInPolyTime_mul_int)
    have htail : ComputableInPolyTime (encodeProdList EI unaryUnit) (encList encSignedInt)
        (fun q => [sgn * -(q.1.1.2.getD q.2 ([], 0)).2]) :=
      encList_singleton_lp encSignedInt
        (((pconst sgn).prodMk (he2.comp computableInPolyTime_neg_int)).comp
          computableInPolyTime_mul_int)
    have hcs := encList_append_lp encSignedInt hfront htail
    exact (encList_build_lp encLinearInequality heqLen
        (pIneqMk hcs (pconst (0 : ℤ)))).of_eq fun x => by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range, homogCoeffs,
        List.getD_eq_getElem _ _ (by simpa using hi)]
  have hnC1 : ComputableInPolyTime EI unaryUnit (fun x => x.1.1 + 1) := padd hnC (pconst 1)
  have hnn : ComputableInPolyTime EI LPFeasibility.encSystem
      (fun x => (List.range x.1.1).map fun k => unitIneq (x.1.1 + 1) k (-1) 0) :=
    encList_build_lp encLinearInequality hnC (unitIneq_poly (-1) 0 (pfst.comp hnC1) psnd)
  have hextra : ComputableInPolyTime EI LPFeasibility.encSystem
      (fun x => [unitIneq (x.1.1 + 1) x.1.1 (-1) (-1),
        unitIneq (x.1.1 + 1) x.2 1 1,
        unitIneq (x.1.1 + 1) x.2 (-1) (-1)]) :=
    (encList_append_lp encLinearInequality
      (encList_singleton_lp encLinearInequality (unitIneq_poly (-1) (-1) hnC1 hnC))
      (encList_append_lp encLinearInequality
        (encList_singleton_lp encLinearInequality (unitIneq_poly 1 1 hnC1 hj₀))
        (encList_singleton_lp encLinearInequality (unitIneq_poly (-1) (-1) hnC1 hj₀)))).of_eq
      fun _ => rfl
  exact hBrI.of_cslib.comp
    ((encList_append_lp encLinearInequality (homog 1)
      (encList_append_lp encLinearInequality (homog (-1))
        (encList_append_lp encLinearInequality hnn hextra))).comp computableInPolyTime_decideLP)

end EqLPPolyTime

end PaperLib.Computability.PCSP
