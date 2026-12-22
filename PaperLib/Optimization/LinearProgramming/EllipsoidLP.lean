module

public import PaperLib.Computability.Complexity.MaxLin.LinearAlgebra
public import PaperLib.Computability.Complexity.PromiseCSP.LinearProgramming
public import PaperLib.Optimization.LinearProgramming.RationalEllipsoidRun

import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.Matrix.Bareiss
import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.LinearProgramming.BasicSolutions

/-!
# Exact Rational Linear Programming via the Finite-Precision Ellipsoid Method

Exact rational LP feasibility (`lpFeasible`), feasible-point extraction (`lpSolveFeasible`), and
optimization (`lpMinimize`) built on `RationalEllipsoidRun`, `BasicSolutions`, `IntegerProgramming`,
and `MaxLin.LinearAlgebra` (`kernelBasis`).

## Main definitions & results

* `PaperLib.Optimization.EllipsoidLP.lpFeasible`, `lpFeasible_eq_true_iff`,
  `lpFeasible_eq_true_iff_rat`: Khachiyan's ellipsoid feasibility test over `ℝ` and `ℚ`.
* `PaperLib.Optimization.EllipsoidLP.lpSolveFeasible`, `lpSolveFeasible_spec`: exact rational
  feasible-point solver via iterative tightening and `ratSolve`.
* `PaperLib.Optimization.EllipsoidLP.lpMinimize`, `lpMinimize_spec`: exact rational LP minimizer
  via strong duality.

## References

* L. G. Khachiyan (1979), Dokl. Akad. Nauk SSSR 244, 1093–1096.
* M. Grötschel, L. Lovász, A. Schrijver (1988), Springer, Ch. 3 & §6.5; A. Schrijver (1986),
  §§10.1, 13.4.
-/

public section

namespace PaperLib

namespace Optimization

namespace EllipsoidLP
open Finset _root_.Matrix LinearProgramming
open PaperLib.Computability.PCSP
open PaperLib.Computability (kernelBasis kernelBasis_spec listToMatrix listToMatrix_apply MatDims)
open PaperLib.Optimization.RationalEllipsoid
/-! ### 0. Self-contained rational linear solver, Cramer bounds, and strong LP duality -/
/-- Row-major rational matrix table with explicit dimensions. -/
@[ext] structure RatTable where
  /-- Number of rows. -/ rows : ℕ
  /-- Number of columns. -/ cols : ℕ
  /-- Row-major rational entries. -/ data : List (List ℚ)
  deriving DecidableEq
/-- Interpret a `RatTable` as a `Matrix (Fin T.rows) (Fin T.cols) ℚ`. -/
@[expose] def RatTable.toMatrix (T : RatTable) : Matrix (Fin T.rows) (Fin T.cols) ℚ :=
  Matrix.of fun i j => (T.data.getD i.val []).getD j.val 0
/-- Input `(matrix, rhs)` to the exact rational linear system solver `ratSolve`. -/
@[ext] structure LinearSystemInput where
  /-- Coefficient matrix `A`. -/ matrix : RatTable
  /-- Right-hand side vector `b`. -/ rhs : List ℚ
  deriving DecidableEq
/-- Output of `ratSolve`. -/
@[ext] structure LinearSolveResult where
  /-- Rational solution vector `x` of length `cols`, or `none` if infeasible. -/
  solution : Option (List ℚ)
  deriving DecidableEq
/-- Exact rational linear system solver via Gauss–Jordan homogenization (`kernelBasis`). -/
@[expose] def ratSolve (sys : LinearSystemInput) : LinearSolveResult :=
  let m := sys.matrix.rows
  let n := sys.matrix.cols
  let aug : List (List ℚ) := (List.range m).map fun i =>
    ((List.range n).map fun j => (sys.matrix.data.getD i []).getD j 0) ++ [-(sys.rhs.getD i 0)]
  match (kernelBasis (n + 1) aug).find? fun w => decide (w.getD n 0 ≠ 0) with
  | some w =>
      let t := w.getD n 0
      ⟨some ((List.range n).map fun j => w.getD j 0 / t)⟩
  | none => ⟨none⟩
private theorem list_getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n j : ℕ} (hj : j < n) :
    ((List.range n).map f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
/-- Soundness and completeness of `ratSolve` over `ℚ`. -/
theorem ratSolve_spec (sys : LinearSystemInput) :
    (∀ x : List ℚ, (ratSolve sys).solution = some x →
      x.length = sys.matrix.cols ∧
      sys.matrix.toMatrix *ᵥ (fun j : Fin sys.matrix.cols => x.getD j.val 0) =
        fun i : Fin sys.matrix.rows => sys.rhs.getD i.val 0) ∧
    ((ratSolve sys).solution = none →
      ¬ ∃ x : Fin sys.matrix.cols → ℚ,
        sys.matrix.toMatrix *ᵥ x = fun i : Fin sys.matrix.rows => sys.rhs.getD i.val 0) := by
  set m := sys.matrix.rows; set n := sys.matrix.cols
  let aug : List (List ℚ) := (List.range m).map fun i =>
    ((List.range n).map fun j => (sys.matrix.data.getD i []).getD j 0) ++ [-(sys.rhs.getD i 0)]
  have hdim : MatDims m (n + 1) aug :=
    ⟨by simp [aug], fun r hr => by
      simp only [aug, List.mem_map, List.mem_range] at hr; obtain ⟨i, _, rfl⟩ := hr; simp⟩
  obtain ⟨hKlen, hKker, -, hKspan⟩ := kernelBasis_spec hdim
  have hM_mul (u : Fin (n + 1) → ℚ) (i : Fin m) :
      (listToMatrix m (n + 1) aug *ᵥ u) i =
        (sys.matrix.toMatrix *ᵥ fun j : Fin n => u j.castSucc) i -
          sys.rhs.getD i.val 0 * u (Fin.last n) := by
    simp only [mulVec, dotProduct, listToMatrix_apply, RatTable.toMatrix, Matrix.of_apply,
      Fin.sum_univ_castSucc]
    have hrow : aug.getD i.val [] =
        ((List.range n).map fun j => (sys.matrix.data.getD i.val []).getD j 0) ++
          [-(sys.rhs.getD i.val 0)] := list_getD_map_range _ [] i.isLt
    have hlast : (aug.getD i.val []).getD n 0 = -(sys.rhs.getD i.val 0) := by
      rw [hrow, List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range,
        Nat.sub_self]; rfl
    have hpref : ∀ j : Fin n, (aug.getD i.val []).getD j.val 0 =
        (sys.matrix.data.getD i.val []).getD j.val 0 := fun j => by
      rw [hrow, List.getD_append _ _ _ _ (by simp [j.isLt]), list_getD_map_range _ 0 j.isLt]
    simp only [PaperLib.Computability.matGet, Fin.val_castSucc, Fin.val_last, hlast, hpref,
      neg_mul, sub_eq_add_neg]
    rfl
  unfold ratSolve
  dsimp only
  change (∀ x : List ℚ,
      (match (kernelBasis (n + 1) aug).find? fun (w : List ℚ) => decide (w.getD n 0 ≠ 0) with
        | some w =>
            LinearSolveResult.mk (some ((List.range n).map fun j => w.getD j 0 / w.getD n 0))
        | none => ⟨none⟩).solution = some x → _) ∧ _
  cases hfind : (kernelBasis (n + 1) aug).find? fun w => decide (w.getD n 0 ≠ 0) with
  | some w =>
    have hw_mem : w ∈ kernelBasis (n + 1) aug := List.mem_of_find?_eq_some hfind
    have ht_ne : w.getD n 0 ≠ 0 := by simpa using List.find?_some hfind
    refine ⟨fun x hx => ?_, fun hnone => by cases hnone⟩
    obtain rfl := Option.some.inj hx
    refine ⟨by simp [n], funext fun i => ?_⟩
    have h0 := congrFun (hKker w hw_mem) i
    rw [hM_mul] at h0
    have hget :
        (fun j : Fin n => ((List.range n).map fun k => w.getD k 0 / w.getD n 0).getD j.val 0) =
        (w.getD n 0)⁻¹ • fun j : Fin n => w.getD j.val 0 := by
      ext j
      rw [list_getD_map_range _ 0 j.isLt, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hget, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hmul : (sys.matrix.toMatrix *ᵥ fun j : Fin n => w.getD j.val 0) i =
        sys.rhs.getD i.val 0 * w.getD n 0 := sub_eq_zero.mp h0
    rw [hmul, mul_comm (sys.rhs.getD i.val 0), inv_mul_cancel_left₀ ht_ne]
  | none =>
    refine ⟨(fun _ hx => by cases hx), fun _ ⟨x, hx⟩ => ?_⟩
    let u : Fin (n + 1) → ℚ := Fin.snoc x 1
    have hu_ker : listToMatrix m (n + 1) aug *ᵥ u = 0 := by
      ext i; rw [hM_mul]
      have hcast : (fun j : Fin n => u j.castSucc) = x := funext fun j => by simp [u]
      rw [hcast, congrFun hx i]; simp [u]
    obtain ⟨c, hc⟩ := hKspan u hu_ker
    have h1 : (1 : ℚ) = ∑ idx : Fin (kernelBasis (n + 1) aug).length,
        c idx * ((kernelBasis (n + 1) aug).get idx).getD n 0 := by
      simpa only [u, Fin.snoc_last, Fin.val_last] using hc (Fin.last n)
    have hzero : ∀ idx : Fin (kernelBasis (n + 1) aug).length,
        ((kernelBasis (n + 1) aug).get idx).getD n 0 = 0 := fun idx => by
      have hnot := List.find?_eq_none.mp hfind _ (List.get_mem _ idx); simpa using hnot
    simp only [hzero, mul_zero, Finset.sum_const_zero] at h1; norm_num at h1
private theorem abs_det_le_fac_pow {k B : ℕ} (T : Matrix (Fin k) (Fin k) ℤ)
    (hT : ∀ i j, |T i j| ≤ (B : ℤ)) : |T.det| ≤ ((k.factorial * B ^ k : ℕ) : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast PaperLib.Matrix.natAbs_det_le_factorial_mul_pow T B fun i j => by
    have := hT i j; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
private theorem exists_cramer_int {ι K : Type*} [DecidableEq ι] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {k B : ℕ} {M : Matrix ι (Fin k) ℤ} {r : ι → ℤ}
    {E I : Finset ι} {x : Fin k → K} (hM : ∀ i j, |M i j| ≤ (B : ℤ)) (hr : ∀ i, |r i| ≤ (B : ℤ))
    (hx : IsMixedBasicFeasible (M.map (Int.cast : ℤ → K)) (fun i => (r i : K)) E I x) :
    ∃ (d : ℕ) (p : Fin k → ℤ), 1 ≤ d ∧ (∀ j, x j = (p j : K) / (d : K)) ∧
      d ≤ k.factorial * B ^ k ∧ ∀ j, |p j| ≤ ((k.factorial * B ^ k : ℕ) : ℤ) := by
  classical
  obtain ⟨B₀, -, hB₀, hact⟩ := hx.exists_rowBasis
  let e : Fin k ≃ B₀ := (Fintype.equivFinOfCardEq
    ((Fintype.card_coe B₀).trans (hB₀.card_eq.trans (Fintype.card_fin k)))).symm
  let S : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun a b => M (e a).val b
  let v : Fin k → ℤ := fun a => r (e a).val
  let SK : Matrix (Fin k) (Fin k) K := S.map (Int.cast : ℤ → K)
  have hS_inj : Function.Injective SK.mulVec := fun u₁ u₂ hu =>
    hB₀.bijective_mulVec.1 (funext fun i => by
      simpa only [mulVec, dotProduct, SK, S, Matrix.map_apply, of_apply,
        Equiv.apply_symm_apply] using congrFun hu (e.symm i))
  have hdetK : ((S.det : ℤ) : K) = SK.det := by simpa using (Int.castRingHom K).map_det S
  have hdet_ne : S.det ≠ 0 := fun h0 => by
    have hli : LinearIndependent K (fun a : Fin k => SK a) := by
      have hc := hB₀.linearIndependent.comp e e.injective; convert hc using 1; ext a b; rfl
    have hne : SK.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hli)).ne_zero
    exact hne (by rw [← hdetK, h0, Int.cast_zero])
  have hSx : SK *ᵥ x = fun a => (v a : K) := funext fun a => by
    simpa only [mulVec, dotProduct, SK, S, v, Matrix.map_apply, of_apply] using
      hact (e a).val (e a).property
  have hCramer : ∀ j : Fin k, (S.det : K) * x j = ((S.cramer v j : ℤ) : K) := fun j => by
    have hmul : SK *ᵥ ((S.det : K) • x) = SK *ᵥ (fun b => ((S.adjugate *ᵥ v) b : K)) := by
      rw [mulVec_smul, hSx]
      have hadj : SK *ᵥ (fun b => ((S.adjugate *ᵥ v) b : K)) =
          fun a => (((S * S.adjugate) *ᵥ v) a : K) := by
        ext a; simp only [mulVec, dotProduct, SK, Matrix.map_apply, Matrix.mul_apply,
          Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      rw [hadj, Matrix.mul_adjugate]; ext a
      simp [mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simpa [Pi.smul_apply, smul_eq_mul, Matrix.cramer_eq_adjugate_mulVec] using
      congrFun (hS_inj hmul) j
  let sgn : ℤ := if 0 < S.det then 1 else -1
  have hsgn_det : sgn * S.det = (S.det.natAbs : ℤ) := by dsimp [sgn]; split_ifs <;> omega
  refine ⟨S.det.natAbs, fun j => sgn * S.cramer v j, by omega, fun j => ?_, ?_, fun j => ?_⟩
  · have hpos : (S.det.natAbs : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [eq_div_iff hpos, mul_comm, ← Int.cast_natCast, ← hsgn_det, Int.cast_mul, mul_assoc,
      hCramer j, Int.cast_mul]
  · have hd : (S.det.natAbs : ℤ) ≤ ((k.factorial * B ^ k : ℕ) : ℤ) := by
      rw [← Int.abs_eq_natAbs]; exact abs_det_le_fac_pow S fun a b => hM (e a).val b
    exact_mod_cast hd
  · rw [abs_mul, show |sgn| = 1 by dsimp [sgn]; split_ifs <;> norm_num, one_mul,
      Matrix.cramer_apply]
    exact abs_det_le_fac_pow (S.updateCol j v) fun a b => by
      by_cases h : b = j
      · subst h; simpa [Matrix.updateCol] using hr (e a).val
      · simpa [Matrix.updateCol, h, S] using hM (e a).val b
private theorem exists_int_mulVec_le {ι K : Type*} [Finite ι] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {n B : ℕ} {A : Matrix ι (Fin n) ℤ} {b : ι → ℤ}
    (hA : ∀ i j, |A i j| ≤ (B : ℤ)) (hb : ∀ i, |b i| ≤ (B : ℤ))
    (hfeas : ∃ x : Fin n → K, A.map (Int.cast : ℤ → K) *ᵥ x ≤ fun i => (b i : K)) :
    ∃ (d : ℕ) (p : Fin n → ℤ), 1 ≤ d ∧ A *ᵥ p ≤ d • b ∧
      ∀ j, |p j| ≤ ((2 * ((2 * n).factorial * (B + 1) ^ (2 * n)) : ℕ) : ℤ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨x, hx⟩ := hfeas
  let eCol : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
    (finCongr (by omega : 2 * n = n + n)).trans finSumFinEquiv.symm
  let M : Matrix (ι ⊕ Fin (2 * n)) (Fin (2 * n)) ℤ := Matrix.of fun row c =>
    match row with
    | Sum.inl i => match eCol c with | Sum.inl j => -A i j | Sum.inr j => A i j
    | Sum.inr k => if c = k then 1 else 0
  let r : ι ⊕ Fin (2 * n) → ℤ := Sum.elim (fun i => -b i) (fun _ => 0)
  have hM_bd : ∀ row c, |M row c| ≤ ((B + 1 : ℕ) : ℤ) := fun row c => by
    cases row with
    | inl i => dsimp [M]; cases eCol c with
      | inl j => rw [abs_neg]; exact (hA i j).trans (by omega)
      | inr j => exact (hA i j).trans (by omega)
    | inr k => dsimp [M]; split_ifs <;> [simp; exact abs_zero.trans_le (Nat.cast_nonneg _)]
  have hr_bd : ∀ row, |r row| ≤ ((B + 1 : ℕ) : ℤ) := fun row => by
    cases row with
    | inl i => dsimp [r]; rw [abs_neg]; exact (hb i).trans (by omega)
    | inr _ => exact abs_zero.trans_le (Nat.cast_nonneg _)
  let z0 : Fin (2 * n) → K := fun c =>
    match eCol c with | Sum.inl j => max (x j) 0 | Sum.inr j => max (-x j) 0
  have hsum_split : ∀ (i : ι) (u : Fin (2 * n) → K), (M.map (Int.cast : ℤ → K)) (Sum.inl i) ⬝ᵥ u =
      ∑ j : Fin n, -(A i j : K) * (u (eCol.symm (Sum.inl j)) - u (eCol.symm (Sum.inr j))) := by
    intro i u; simp only [dotProduct, Matrix.map_apply]
    rw [Fintype.sum_equiv eCol _ (fun s => match s with
      | Sum.inl j => -(A i j : K) * u (eCol.symm (Sum.inl j))
      | Sum.inr j => (A i j : K) * u (eCol.symm (Sum.inr j))) fun c => by
        simp only [M, of_apply]; cases hc : eCol c <;> simp [← hc],
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hunitDot : ∀ (k : Fin (2 * n)) (u : Fin (2 * n) → K),
      (M.map (Int.cast : ℤ → K)) (Sum.inr k) ⬝ᵥ u = u k := fun k u => by
    simp only [dotProduct, M, Matrix.map_apply, of_apply]
    rw [Finset.sum_eq_single k (fun c _ hc => by simp [hc]) (fun h => (h (Finset.mem_univ _)).elim)]
    simp
  have hz0_feas : IsMixedFeasible (M.map (Int.cast : ℤ → K)) (fun row => (r row : K))
      ∅ Finset.univ z0 := by
    refine ⟨fun _ h => absurd h (Finset.notMem_empty _), fun row _ => ?_⟩
    cases row with
    | inl i =>
      rw [hsum_split i z0]; simp only [r, Sum.elim_inl, Int.cast_neg]
      have hdiff : ∀ j : Fin n, z0 (eCol.symm (Sum.inl j)) - z0 (eCol.symm (Sum.inr j)) = x j :=
        fun j => by
          simp only [z0, Equiv.apply_symm_apply]; rcases le_total 0 (x j) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
          · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
      have hhi := hx i; simp only [mulVec, dotProduct, Matrix.map_apply] at hhi
      simp_rw [hdiff]
      rw [show (∑ j : Fin n, -(A i j : K) * x j) = -(∑ j : Fin n, (A i j : K) * x j) by
        simp [neg_mul, Finset.sum_neg_distrib]]; linarith
    | inr k =>
      rw [hunitDot]; simp only [r, Sum.elim_inr, Int.cast_zero]
      dsimp [z0]; cases eCol k <;> exact le_max_right _ _
  have hspan : ∀ u : Fin (2 * n) → K,
      (∀ row ∈ (∅ : Finset _) ∪ Finset.univ, (M.map (Int.cast : ℤ → K)) row ⬝ᵥ u = 0) → u = 0 :=
    fun u hu => funext fun k => by have hk := hu (Sum.inr k) (by simp); rwa [hunitDot] at hk
  obtain ⟨z, hz⟩ := exists_isMixedBasicFeasible_of_isMixedFeasible hspan ⟨z0, hz0_feas⟩
  obtain ⟨d, q, hd1, hzq, -, hq_le⟩ := exists_cramer_int hM_bd hr_bd hz
  have hd_pos : (0 : K) < (d : K) := Nat.cast_pos.mpr (by omega)
  let p : Fin n → ℤ := fun j => q (eCol.symm (Sum.inl j)) - q (eCol.symm (Sum.inr j))
  refine ⟨d, p, hd1, fun i => ?_, fun j => ?_⟩
  · have hi := hz.isMixedFeasible.2 (Sum.inl i) (Finset.mem_univ _)
    rw [hsum_split i z] at hi; simp only [r, Sum.elim_inl, Int.cast_neg] at hi
    have hsum : (∑ j : Fin n, -(A i j : K) * (z (eCol.symm (Sum.inl j)) -
        z (eCol.symm (Sum.inr j)))) = -(((A *ᵥ p) i : ℤ) : K) / (d : K) := by
      simp only [mulVec, dotProduct, p, Int.cast_sum, Int.cast_mul, Int.cast_sub, neg_div,
        Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hzq, hzq]; ring
    rw [hsum] at hi
    have hmul := mul_le_mul_of_nonneg_right hi hd_pos.le; rw [div_mul_cancel₀ _ hd_pos.ne'] at hmul
    have hK : (((A *ᵥ p) i : ℤ) : K) ≤ (((d • b) i : ℤ) : K) := by
      simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]; linarith
    exact_mod_cast hK
  · have h1 := hq_le (eCol.symm (Sum.inl j)); have h2 := hq_le (eCol.symm (Sum.inr j))
    have htri := abs_sub (q (eCol.symm (Sum.inl j))) (q (eCol.symm (Sum.inr j)))
    dsimp only [p]; push_cast at h1 h2 ⊢; linarith
private theorem exists_int_farkas_certificate {m n B : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} (hA : ∀ i j, |A i j| ≤ (B : ℤ)) (hb : ∀ i, |b i| ≤ (B : ℤ))
    (hno : ¬ ∃ x : Fin n → ℝ, A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ fun i => (b i : ℝ)) :
    ∃ y : Fin m → ℤ, (∀ i, 0 ≤ y i) ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b < 0 ∧
      ∀ i, y i ≤ ((m.factorial * (B + 1) ^ m : ℕ) : ℤ) := by
  classical
  obtain ⟨w₀, hw₀_nn, hw₀A, hw₀b⟩ : ∃ w : Fin m → ℝ, 0 ≤ w ∧
      (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ w = 0 ∧ w ⬝ᵥ (fun i => (b i : ℝ)) < 0 := by
    by_contra hnd
    exact hno ((Matrix.exists_mulVec_le_iff_not_exists_dual
      (A.map (Int.cast : ℤ → ℝ)) (fun i => (b i : ℝ))).mpr hnd)
  set sneg : ℝ := -(w₀ ⬝ᵥ fun i => (b i : ℝ))
  have hneg_pos : (0 : ℝ) < sneg := by dsimp [sneg]; linarith
  let w₁ : Fin m → ℝ := sneg⁻¹ • w₀
  let M : Matrix ((Fin n ⊕ Unit) ⊕ Fin m) (Fin m) ℤ := Matrix.of fun row i =>
    match row with
    | Sum.inl (Sum.inl j) => A i j
    | Sum.inl (Sum.inr ()) => b i
    | Sum.inr k => if i = k then 1 else 0
  let r : (Fin n ⊕ Unit) ⊕ Fin m → ℤ := fun row =>
    match row with
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr ()) => -1
    | Sum.inr _ => 0
  have hM_bd : ∀ row i, |M row i| ≤ ((B + 1 : ℕ) : ℤ) := fun row i => by
    cases row with
    | inl s => cases s with
      | inl j => exact (hA i j).trans (by omega)
      | inr _ => exact (hb i).trans (by omega)
    | inr k => dsimp [M]; split_ifs <;> [simp; exact abs_zero.trans_le (Nat.cast_nonneg _)]
  have hr_bd : ∀ row, |r row| ≤ ((B + 1 : ℕ) : ℤ) := fun row => by
    rcases row with (_ | _) | _
    · exact abs_zero.trans_le (Nat.cast_nonneg _)
    · dsimp [r]; norm_num
    · exact abs_zero.trans_le (Nat.cast_nonneg _)
  have hunitDot : ∀ (k : Fin m) (u : Fin m → ℝ),
      (M.map (Int.cast : ℤ → ℝ)) (Sum.inr k) ⬝ᵥ u = u k := fun k u => by
    simp only [dotProduct, M, Matrix.map_apply, of_apply]
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (fun h => (h (Finset.mem_univ _)).elim)]
    simp
  let E : Finset ((Fin n ⊕ Unit) ⊕ Fin m) := Finset.univ.image Sum.inl
  let I : Finset ((Fin n ⊕ Unit) ⊕ Fin m) := Finset.univ.image Sum.inr
  have hw₁_feas : IsMixedFeasible (M.map (Int.cast : ℤ → ℝ)) (fun row => (r row : ℝ)) E I w₁ := by
    refine ⟨fun row hrow => ?_, fun row hrow => ?_⟩
    · simp only [E, Finset.mem_image, Finset.mem_univ, true_and] at hrow
      obtain ⟨s, rfl⟩ := hrow
      cases s with
      | inl j =>
        have hj := congrFun hw₀A j
        simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, Pi.zero_apply] at hj
        simp only [dotProduct, M, r, Matrix.map_apply, of_apply, w₁, Pi.smul_apply, smul_eq_mul,
          Int.cast_zero]
        rw [show (∑ i : Fin m, (A i j : ℝ) * (sneg⁻¹ * w₀ i)) =
          sneg⁻¹ * ∑ i : Fin m, (A i j : ℝ) * w₀ i by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring, hj, mul_zero]
      | inr _ =>
        simp only [dotProduct, M, r, Matrix.map_apply, of_apply, w₁, Pi.smul_apply, smul_eq_mul,
          Int.cast_neg, Int.cast_one]
        have hs : (∑ i : Fin m, (b i : ℝ) * (sneg⁻¹ * w₀ i)) = sneg⁻¹ * (-sneg) := by
          rw [show -sneg = ∑ i : Fin m, w₀ i * (b i : ℝ) by dsimp [sneg, dotProduct]; ring,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hs, mul_neg, inv_mul_cancel₀ hneg_pos.ne']
    · simp only [I, Finset.mem_image, Finset.mem_univ, true_and] at hrow
      obtain ⟨k, rfl⟩ := hrow
      rw [hunitDot]; simp only [r, Int.cast_zero, w₁, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hneg_pos.le) (hw₀_nn k)
  have hspan : ∀ u : Fin m → ℝ,
      (∀ row ∈ E ∪ I, (M.map (Int.cast : ℤ → ℝ)) row ⬝ᵥ u = 0) → u = 0 := fun u hu =>
    funext fun k => by
      have hk := hu (Sum.inr k) (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))
      rwa [hunitDot] at hk
  obtain ⟨w, hw⟩ := exists_isMixedBasicFeasible_of_isMixedFeasible hspan ⟨w₁, hw₁_feas⟩
  obtain ⟨d, p, hd1, hwp, -, hp_le⟩ := exists_cramer_int hM_bd hr_bd hw
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨p, fun i => ?_, funext fun j => ?_, ?_, fun i => (le_abs_self (p i)).trans (hp_le i)⟩
  · have hi := hw.isMixedFeasible.2 (Sum.inr i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [hunitDot, hwp i] at hi; simp only [r, Int.cast_zero] at hi
    have hmul := mul_nonneg hi hd_pos.le; rw [div_mul_cancel₀ _ hd_pos.ne'] at hmul
    exact_mod_cast hmul
  · have hj := hw.isMixedFeasible.1 (Sum.inl (Sum.inl j))
      (Finset.mem_image.mpr ⟨Sum.inl j, Finset.mem_univ _, rfl⟩)
    simp only [M, r, dotProduct, Matrix.map_apply, of_apply, hwp, Int.cast_zero] at hj
    have hmul : (∑ i : Fin m, (p i : ℝ) * (A i j : ℝ)) = 0 := by
      have h1 := congrArg (· * (d : ℝ)) hj
      rw [zero_mul, Finset.sum_mul] at h1
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
      rw [mul_comm (p i : ℝ), mul_assoc, div_mul_cancel₀ _ hd_pos.ne']
    have hZ : (((p ᵥ* A) j : ℤ) : ℝ) = 0 := by simpa [vecMul, dotProduct] using hmul
    exact_mod_cast hZ
  · have hb_eq := hw.isMixedFeasible.1 (Sum.inl (Sum.inr ()))
      (Finset.mem_image.mpr ⟨Sum.inr (), Finset.mem_univ _, rfl⟩)
    simp only [M, r, dotProduct, Matrix.map_apply, of_apply, hwp, Int.cast_neg,
      Int.cast_one] at hb_eq
    have h1 := congrArg (· * (d : ℝ)) hb_eq; rw [Finset.sum_mul] at h1
    have hlhs : (∑ i : Fin m, (b i : ℝ) * ((p i : ℝ) / (d : ℝ)) * (d : ℝ)) =
        (((p ⬝ᵥ b : ℤ) : ℝ)) := by
      simp only [dotProduct, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => by
        rw [mul_assoc, div_mul_cancel₀ _ hd_pos.ne', mul_comm]
    rw [hlhs] at h1
    have hlt : ((p ⬝ᵥ b : ℤ) : ℝ) < 0 := by linarith
    exact_mod_cast hlt
private theorem dotProduct_le_dotProduct_of_mulVec_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : A *ᵥ x ≤ b) (hy : 0 ≤ y) (hyA : y ᵥ* A = c) :
    c ⬝ᵥ x ≤ y ⬝ᵥ b := by
  rw [← hyA, ← dotProduct_mulVec]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hy i)
private theorem exists_dual_eq_of_bddAbove {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (hfeas : ∃ x : Fin n → ℝ, A *ᵥ x ≤ b)
    (hbdd : BddAbove ((c ⬝ᵥ ·) '' {x : Fin n → ℝ | A *ᵥ x ≤ b})) :
    ∃ (x : Fin n → ℝ) (y : Fin m → ℝ), A *ᵥ x ≤ b ∧ 0 ≤ y ∧ y ᵥ* A = c ∧ c ⬝ᵥ x = y ⬝ᵥ b := by
  set S : Set ℝ := (c ⬝ᵥ ·) '' {x : Fin n → ℝ | A *ᵥ x ≤ b}
  set s : ℝ := sSup S
  have hS_ne : S.Nonempty := by obtain ⟨x0, hx0⟩ := hfeas; exact ⟨c ⬝ᵥ x0, x0, hx0, rfl⟩
  have hall_le : ∀ x : Fin n → ℝ, A *ᵥ x ≤ b → c ⬝ᵥ x ≤ s := fun x hx =>
    le_csSup hbdd ⟨x, hx, rfl⟩
  obtain ⟨y, hy0, hyAT, hyb_le⟩ := (Matrix.farkas_affine hfeas c s).mp hall_le
  have hyA : y ᵥ* A = c := by rwa [← mulVec_transpose]
  let D : Matrix (Fin m ⊕ Unit) (Fin n) ℝ := Matrix.of fun row j =>
    match row with | Sum.inl i => A i j | Sum.inr () => -c j
  let d : Fin m ⊕ Unit → ℝ := Sum.elim b (fun _ => -(y ⬝ᵥ b))
  have hprimal : ∃ x : Fin n → ℝ, D *ᵥ x ≤ d := by
    rw [Matrix.exists_mulVec_le_iff_not_exists_dual]
    rintro ⟨w, hw0, hwD, hwd⟩
    let u : Fin m → ℝ := fun i => w (Sum.inl i); let t : ℝ := w (Sum.inr ())
    have hu0 : 0 ≤ u := fun i => hw0 (Sum.inl i); have ht0 : 0 ≤ t := hw0 (Sum.inr ())
    have huA : u ᵥ* A = t • c := by
      ext j; have hj := congrFun hwD j
      simp only [D, mulVec, dotProduct, transpose_apply, of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, neg_mul, Pi.zero_apply] at hj
      simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, u, t]
      have hcomm : (∑ i : Fin m, w (Sum.inl i) * A i j) = ∑ i : Fin m, A i j * w (Sum.inl i) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    have hwd' : u ⬝ᵥ b < t * (y ⬝ᵥ b) := by
      simp only [d, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
        Sum.elim_inr, mul_neg] at hwd
      change u ⬝ᵥ b + -(t * (y ⬝ᵥ b)) < 0 at hwd; linarith
    rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
    · obtain ⟨x0, hx0⟩ := hfeas
      have h0 : 0 ≤ u ⬝ᵥ b := by
        have hle := dotProduct_le_dotProduct_of_mulVec_le hx0 hu0 (by rw [huA, ← ht_eq, zero_smul])
        rwa [zero_dotProduct] at hle
      rw [← ht_eq, zero_mul] at hwd'; linarith
    · let u' : Fin m → ℝ := t⁻¹ • u
      have hu'0 : 0 ≤ u' := fun i => mul_nonneg (inv_nonneg.mpr ht_pos.le) (hu0 i)
      have hu'A : u' ᵥ* A = c := by
        rw [show u' ᵥ* A = t⁻¹ • (u ᵥ* A) by ext j; simp [u', vecMul, dotProduct, Finset.mul_sum,
          mul_assoc], huA, inv_smul_smul₀ ht_pos.ne']
      have hu'b : u' ⬝ᵥ b < s := by
        rw [show u' ⬝ᵥ b = t⁻¹ * (u ⬝ᵥ b) by simp [u', dotProduct, Finset.mul_sum, mul_assoc]]
        have h2 := mul_lt_mul_of_pos_left hwd' (inv_pos.mpr ht_pos)
        rw [inv_mul_cancel_left₀ ht_pos.ne'] at h2; linarith
      have hs_le : s ≤ u' ⬝ᵥ b := csSup_le hS_ne (by
        rintro _ ⟨x, hx, rfl⟩; exact dotProduct_le_dotProduct_of_mulVec_le hx hu'0 hu'A)
      linarith
  obtain ⟨x, hxD⟩ := hprimal
  have hx : A *ᵥ x ≤ b := fun i => by simpa [D, d, mulVec, dotProduct] using hxD (Sum.inl i)
  have hcx_ge : y ⬝ᵥ b ≤ c ⬝ᵥ x := by
    have h1 := hxD (Sum.inr ())
    simp only [D, d, mulVec, dotProduct, of_apply, Sum.elim_inr, neg_mul,
      Finset.sum_neg_distrib] at h1
    change -(c ⬝ᵥ x) ≤ -(y ⬝ᵥ b) at h1; linarith
  exact ⟨x, y, hx, hy0, hyA, le_antisymm (dotProduct_le_dotProduct_of_mulVec_le hx hy0 hyA) hcx_ge⟩
/-! ### 1. Bit-length parameters and Khachiyan perturbation bounds -/
/-- Maximum bit-size among all entries of `C` in columns `< n` and all right-hand sides (at least
`1`), so every coefficient and bound has absolute value at most `2 ^ maxCoeffBits n C`. -/
@[expose] def maxCoeffBits (n : ℕ) (C : List LinearInequality) : ℕ :=
  C.foldl (fun acc c =>
    let b1 := max acc c.bound.natAbs.size
    (List.range n).foldl (fun a j => max a (c.coeffs.getD j 0).natAbs.size) b1) 1
/-- Unary-bounded exponent `s₀` such that `2 ^ s₀` dominates the basic-solution bound. -/
@[expose] def solExp (n m b : ℕ) : ℕ :=
  (2 * n + m) * ((2 * n + m).size + m.size + 2 * b + 3) + 1
/-- Unary-bounded exponent `s₁` such that `2 ^ s₁` dominates the Farkas-certificate bound. -/
@[expose] def farkasExp (n m b : ℕ) : ℕ :=
  m * (m.size + (n + 1).size + 2 * b + 3) + 1
/-- Separation oracle for the Khachiyan-perturbed polytope
`P_ε = { x ∈ ℝ^n | (∀ j, |x j| ≤ K0 + 1) ∧ A x ≤ b + ε · 1 }`. -/
@[expose] def lpPerturbedSep (n K0 : ℕ) (eps : ℚ) (C : List LinearInequality) (z : List ℚ) :
    Option (List ℚ) :=
  let bound : ℚ := (K0 + 1 : ℕ)
  match (List.range n).find? fun j => decide (bound < z.getD j 0) with
  | some j => some ((List.range n).map fun k => if k = j then (1 : ℚ) else 0)
  | none =>
      match (List.range n).find? fun j => decide (z.getD j 0 < -bound) with
      | some j => some ((List.range n).map fun k => if k = j then (-1 : ℚ) else 0)
      | none =>
          match C.find? fun c =>
              decide ((c.bound : ℚ) + eps <
                qDot n ((List.range n).map fun j => (c.coeffs.getD j 0 : ℚ)) z) with
          | some c => some ((List.range n).map fun j => (c.coeffs.getD j 0 : ℚ))
          | none => none
theorem lpPerturbedSep_eq_elim (n K0 : ℕ) (eps : ℚ) (C : List LinearInequality) (z : List ℚ) :
    lpPerturbedSep n K0 eps C z =
      ((List.range n).find? fun j => decide ((K0 : ℚ) + 1 < z.getD j 0)).elim
        (((List.range n).find? fun j => decide (z.getD j 0 + (K0 : ℚ) < -1)).elim
          ((C.find? fun c =>
            decide ((c.bound : ℚ) + eps <
              qDot n ((List.range n).map fun j => (c.coeffs.getD j 0 : ℚ)) z)).elim
            none (fun c => some ((List.range n).map fun j => (c.coeffs.getD j 0 : ℚ))))
          (fun j => some ((List.range n).map fun k => if k = j then (-1 : ℚ) else 0)))
        (fun j => some ((List.range n).map fun k => if k = j then (1 : ℚ) else 0)) := by
  unfold lpPerturbedSep
  have hfn1 : (fun x : ℕ => decide (((K0 + 1 : ℕ) : ℚ) < z.getD x 0)) =
      (fun x : ℕ => decide ((K0 : ℚ) + 1 < z.getD x 0)) := by funext x; push_cast; rfl
  have hfn2 : (fun x : ℕ => decide (z.getD x 0 < -((K0 + 1 : ℕ) : ℚ))) =
      (fun x : ℕ => decide (z.getD x 0 + (K0 : ℚ) < -1)) := by
    funext x
    exact Bool.eq_iff_iff.2 (by
      simp only [decide_eq_true_eq]; push_cast; constructor <;> intro h <;> linarith)
  simp only [hfn1, hfn2]
  cases (List.range n).find? fun j => decide ((K0 : ℚ) + 1 < z.getD j 0) with
  | some _ => rfl
  | none =>
    cases (List.range n).find? fun j => decide (z.getD j 0 + (K0 : ℚ) < -1) with
    | some _ => rfl
    | none => cases C.find? fun c => decide ((c.bound : ℚ) + eps <
        qDot n ((List.range n).map fun j => (c.coeffs.getD j 0 : ℚ)) z) <;> rfl
/-- Exact ellipsoid-based feasibility decision procedure for an integer system `C` in `n`
variables (`matrix C n *ᵥ x ≤ rhs C`). -/
@[expose] def lpFeasible (n : ℕ) (C : List LinearInequality) : Bool :=
  if n = 0 then C.all fun c => decide (0 ≤ c.bound)
  else
    let b := maxCoeffBits n C; let m := C.length; let K0 := 2 ^ solExp n m b
    let epsExp := farkasExp n m b + m.size + 2; let eps : ℚ := 1 / (2 ^ epsExp : ℕ)
    let r : ℚ := 1 / (2 ^ (epsExp + n.size + b + 2) : ℕ); let R : ℚ := (n * (K0 + 1) : ℕ)
    (run (mkParams n r R []) (lpPerturbedSep n K0 eps C) (initState n R [])).isSome
@[simp] theorem lpFeasible_zero (C : List LinearInequality) :
    lpFeasible 0 C = C.all fun c => decide (0 ≤ c.bound) := by simp [lpFeasible]
theorem lpFeasible_of_ne_zero {n : ℕ} (hn : n ≠ 0) (C : List LinearInequality) :
    lpFeasible n C =
      let b := maxCoeffBits n C; let m := C.length; let K0 := 2 ^ solExp n m b
      let epsExp := farkasExp n m b + m.size + 2; let eps : ℚ := 1 / (2 ^ epsExp : ℕ)
      let r : ℚ := 1 / (2 ^ (epsExp + n.size + b + 2) : ℕ); let R : ℚ := (n * (K0 + 1) : ℕ)
      (run (mkParams n r R []) (lpPerturbedSep n K0 eps C) (initState n R [])).isSome := by
  simp [lpFeasible, hn]
private theorem foldl_max_ge_init {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    init ≤ l.foldl (fun a x => max a (f x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih => rw [List.foldl_cons]; exact (le_max_left init (f x)).trans (ih _)
private theorem foldl_max_ge_mem {α : Type*} (f : α → ℕ) {l : List α} {x : α} (hx : x ∈ l)
    (init : ℕ) : f x ≤ l.foldl (fun a y => max a (f y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    · exact (le_max_right init (f x)).trans (foldl_max_ge_init f ys _)
    · exact ih hys _
private theorem maxCoeffBits_bound_le {n : ℕ} {C : List LinearInequality} {c : LinearInequality}
    (hc : c ∈ C) :
    c.bound.natAbs.size ≤ maxCoeffBits n C ∧
      ∀ j < n, (c.coeffs.getD j 0).natAbs.size ≤ maxCoeffBits n C := by
  let step : ℕ → LinearInequality → ℕ := fun acc c =>
    (List.range n).foldl (fun a j => max a (c.coeffs.getD j 0).natAbs.size)
      (max acc c.bound.natAbs.size)
  have hmono : ∀ (l : List LinearInequality) (init : ℕ), init ≤ l.foldl step init := by
    intro l; induction l with
    | nil => intro _; exact le_rfl
    | cons x xs ih =>
      intro init; rw [List.foldl_cons]
      exact (le_max_left init x.bound.natAbs.size).trans ((foldl_max_ge_init _ _ _).trans (ih _))
  have hmem : ∀ (l : List LinearInequality) (init : ℕ), c ∈ l →
      c.bound.natAbs.size ≤ l.foldl step init ∧
      ∀ j < n, (c.coeffs.getD j 0).natAbs.size ≤ l.foldl step init := by
    intro l; induction l with
    | nil => intro _ h; cases h
    | cons x xs ih =>
      intro init hxc; rw [List.foldl_cons]
      rcases List.mem_cons.mp hxc with rfl | hxs
      · exact ⟨(le_max_right init c.bound.natAbs.size).trans
            ((foldl_max_ge_init _ _ _).trans (hmono xs _)),
          fun j hj => (foldl_max_ge_mem (fun k => (c.coeffs.getD k 0).natAbs.size)
            (List.mem_range.mpr hj) _).trans (hmono xs _)⟩
      · exact ih _ hxs
  exact hmem C 1 hc
private theorem abs_matrix_le_two_pow (n : ℕ) (C : List LinearInequality)
    (i : Fin C.length) (j : Fin n) :
    |LPFeasibility.matrix C n i j| ≤ ((2 ^ maxCoeffBits n C : ℕ) : ℤ) := by
  have hsz := (maxCoeffBits_bound_le (n := n) (List.getElem_mem i.isLt)).2 j.val j.isLt
  have hlt : (C[i.val].coeffs.getD j.val 0).natAbs < 2 ^ maxCoeffBits n C :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) hsz)
  simp only [LPFeasibility.matrix, Matrix.of_apply, Int.abs_eq_natAbs]
  exact_mod_cast hlt.le
private theorem abs_rhs_le_two_pow (n : ℕ) (C : List LinearInequality) (i : Fin C.length) :
    |LPFeasibility.rhs C i| ≤ ((2 ^ maxCoeffBits n C : ℕ) : ℤ) := by
  have hsz := (maxCoeffBits_bound_le (n := n) (List.getElem_mem i.isLt)).1
  have hlt : C[i.val].bound.natAbs < 2 ^ maxCoeffBits n C :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) hsz)
  simp only [LPFeasibility.rhs, Int.abs_eq_natAbs]
  exact_mod_cast hlt.le
private theorem fac_mul_two_pow_add_one_le {k s b : ℕ} (hks : k ≤ 2 ^ s) :
    k.factorial * (2 ^ b + 1) ^ k ≤ 2 ^ (k * (s + b + 1)) := by
  have hfac : k.factorial ≤ 2 ^ (k * s) :=
    ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hks k)).trans_eq
      (by rw [← pow_mul, Nat.mul_comm])
  have h2b1 : 2 ^ b + 1 ≤ 2 ^ (b + 1) := by
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow; rw [pow_succ]; omega
  have hpow : (2 ^ b + 1) ^ k ≤ 2 ^ (k * (b + 1)) :=
    (Nat.pow_le_pow_left h2b1 k).trans_eq (by rw [← pow_mul, Nat.mul_comm])
  exact (Nat.mul_le_mul hfac hpow).trans_eq (by rw [← pow_add]; congr 1; ring)
private theorem two_mul_fac_pow_le_solExp (n m b : ℕ) :
    2 * ((2 * n).factorial * (2 ^ b + 1) ^ (2 * n)) ≤ 2 ^ solExp n m b := by
  have h1 := fac_mul_two_pow_add_one_le (k := 2 * n) (s := (2 * n + m).size) (b := b)
    ((Nat.le_add_right _ _).trans_lt (Nat.lt_size_self _)).le
  calc 2 * ((2 * n).factorial * (2 ^ b + 1) ^ (2 * n))
      ≤ 2 ^ 1 * 2 ^ (2 * n * ((2 * n + m).size + b + 1)) := by simpa using Nat.mul_le_mul_left 2 h1
    _ = 2 ^ (2 * n * ((2 * n + m).size + b + 1) + 1) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ solExp n m b := Nat.pow_le_pow_right (by omega) (by
        dsimp only [solExp]
        have := Nat.mul_le_mul (show 2 * n ≤ 2 * n + m by omega)
          (show (2 * n + m).size + b + 1 ≤ (2 * n + m).size + m.size + 2 * b + 3 by omega)
        omega)
private theorem fac_pow_le_farkasExp (n m b : ℕ) :
    m.factorial * (2 ^ b + 1) ^ m ≤ 2 ^ farkasExp n m b :=
  (fac_mul_two_pow_add_one_le (k := m) (s := m.size) (b := b) (Nat.lt_size_self m).le).trans <|
    Nat.pow_le_pow_right (by omega) (by
      dsimp only [farkasExp]
      have := Nat.mul_le_mul_left m
        (show m.size + b + 1 ≤ m.size + (n + 1).size + 2 * b + 3 by omega)
      omega)
/-- Every feasible system `C` in `n` variables admits a rational solution in
`[-2 ^ solExp n C.length (maxCoeffBits n C), 2 ^ solExp n C.length (maxCoeffBits n C)]^n`. -/
theorem exists_bounded_rat_solution (n : ℕ) (C : List LinearInequality)
    (hfeas : ∃ x : Fin n → ℝ,
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x ≤
        fun i => (LPFeasibility.rhs C i : ℝ)) :
    ∃ x : Fin n → ℚ,
      ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        fun i => (LPFeasibility.rhs C i : ℚ)) ∧
      ∀ j : Fin n, |x j| ≤ ((2 ^ solExp n C.length (maxCoeffBits n C) : ℕ) : ℚ) := by
  obtain ⟨d, p, hd, hAp, hpN⟩ :=
    exists_int_mulVec_le (abs_matrix_le_two_pow n C) (abs_rhs_le_two_pow n C) hfeas
  have hK0 := two_mul_fac_pow_le_solExp n C.length (maxCoeffBits n C)
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  refine ⟨fun j => (p j : ℚ) / (d : ℚ), fun i => ?_, fun j => ?_⟩
  · have hi := hAp i
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply] at hi ⊢
    have hlhs :
        (∑ j : Fin n, (LPFeasibility.matrix C n i j : ℚ) * ((p j : ℚ) / (d : ℚ))) * (d : ℚ) =
        ((∑ j : Fin n, LPFeasibility.matrix C n i j * p j : ℤ) : ℚ) := by
      rw [Finset.sum_mul]; push_cast
      exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, div_mul_cancel₀ _ hdQ.ne']
    have hrhs : ((∑ j : Fin n, LPFeasibility.matrix C n i j * p j : ℤ) : ℚ) ≤
        (LPFeasibility.rhs C i : ℚ) * (d : ℚ) := by rw [mul_comm]; exact_mod_cast hi
    exact le_of_mul_le_mul_right (hlhs.trans_le hrhs) hdQ
  · rw [abs_div, abs_of_pos hdQ]
    have hpj : |(p j : ℚ)| ≤ ((2 ^ solExp n C.length (maxCoeffBits n C) : ℕ) : ℚ) := by
      have h1 : |p j| ≤ ((2 ^ solExp n C.length (maxCoeffBits n C) : ℕ) : ℤ) :=
        (hpN j).trans (by exact_mod_cast hK0)
      exact_mod_cast h1
    exact (div_le_self (abs_nonneg _) hd1).trans hpj
private theorem qDot_intRow_cast (n : ℕ) (coeffs : List ℤ) (z : List ℚ) :
    (qDot n ((List.range n).map fun j => (coeffs.getD j 0 : ℚ)) z : ℝ) =
      toVec n ((List.range n).map fun j => (coeffs.getD j 0 : ℚ)) ⬝ᵥ toVec n z :=
  toVec_qDot n _ z
private theorem toVec_intRow_apply (n : ℕ) (coeffs : List ℤ) (j : Fin n) :
    toVec n ((List.range n).map fun k => (coeffs.getD k 0 : ℚ)) j = (coeffs.getD j.val 0 : ℝ) := by
  rw [toVec_apply, list_getD_map_range _ 0 j.isLt]; simp
private theorem lpPerturbedSep_spec (n K0 : ℕ) (eps : ℚ) (C : List LinearInequality) :
    let P : Set (Fin n → ℝ) :=
      {x | (∀ j : Fin n, -(K0 + 1 : ℝ) ≤ x j ∧ x j ≤ (K0 + 1 : ℝ)) ∧
        ∀ i : Fin C.length,
          ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
            (LPFeasibility.rhs C i : ℝ) + (eps : ℝ)}
    IsGeneralizedSepOracle n P (lpPerturbedSep n K0 eps C) ∧
      ∀ z : List ℚ, lpPerturbedSep n K0 eps C z = none → toVec n z ∈ P := by
  intro P
  have hunit : ∀ (j : Fin n) (s : ℚ) (x : Fin n → ℝ),
      toVec n ((List.range n).map fun k => if k = j.val then s else 0) ⬝ᵥ x = (s : ℝ) * x j := by
    intro j s x; simp only [dotProduct]
    rw [Finset.sum_eq_single j]
    · rw [toVec_apply, list_getD_map_range _ 0 j.isLt]; simp
    · intro k _ hkj; rw [toVec_apply, list_getD_map_range _ 0 k.isLt]
      have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h); simp [hne]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  have hunit_ne : ∀ (j : Fin n) (s : ℚ), s ≠ 0 →
      toVec n ((List.range n).map fun k => if k = j.val then s else 0) ≠ 0 := by
    intro j s hs h0; have := congrFun h0 j; rw [toVec_apply, list_getD_map_range _ 0 j.isLt] at this
    simp [hs] at this
  constructor
  · rw [isGeneralizedSepOracle_iff]; intro z a hsep; dsimp only [lpPerturbedSep] at hsep
    split at hsep
    · rename_i j hj
      have hj_lt : j < n := List.mem_range.mp (List.mem_of_find?_eq_some hj)
      have hj_gt : ((K0 + 1 : ℕ) : ℚ) < z.getD j 0 := by simpa using List.find?_some hj
      obtain rfl := Option.some.inj hsep
      refine ⟨fun h0 => (hunit_ne ⟨j, hj_lt⟩ 1 one_ne_zero h0).elim, fun _ x hx => ?_⟩
      rw [hunit ⟨j, hj_lt⟩ 1 x, hunit ⟨j, hj_lt⟩ 1 (toVec n z)]
      simp only [Rat.cast_one, one_mul, toVec_apply]
      have hle := (hx.1 ⟨j, hj_lt⟩).2
      have hgt : (K0 + 1 : ℝ) < (z.getD j 0 : ℝ) := by exact_mod_cast hj_gt
      linarith
    · split at hsep
      · rename_i j hj
        have hj_lt : j < n := List.mem_range.mp (List.mem_of_find?_eq_some hj)
        have hj_lt' : z.getD j 0 < -((K0 + 1 : ℕ) : ℚ) := by simpa using List.find?_some hj
        obtain rfl := Option.some.inj hsep
        refine ⟨fun h0 => (hunit_ne ⟨j, hj_lt⟩ (-1) (by norm_num) h0).elim, fun _ x hx => ?_⟩
        rw [hunit ⟨j, hj_lt⟩ (-1) x, hunit ⟨j, hj_lt⟩ (-1) (toVec n z)]
        simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, toVec_apply]
        have hge := (hx.1 ⟨j, hj_lt⟩).1
        have hlt' : (z.getD j 0 : ℝ) < -(K0 + 1 : ℝ) := by exact_mod_cast hj_lt'
        linarith
      · split at hsep
        · rename_i c hc
          have hc_gt : (c.bound : ℚ) + eps <
              qDot n ((List.range n).map fun j => (c.coeffs.getD j 0 : ℚ)) z := by
            simpa using List.find?_some hc
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hc)
          obtain rfl := Option.some.inj hsep
          have hc_gtR : (C[idx].bound : ℝ) + (eps : ℝ) <
              toVec n ((List.range n).map fun j => (C[idx].coeffs.getD j 0 : ℚ)) ⬝ᵥ toVec n z := by
            rw [← qDot_intRow_cast]; exact_mod_cast hc_gt
          have hrow_eq : ∀ x : Fin n → ℝ,
              toVec n ((List.range n).map fun j => (C[idx].coeffs.getD j 0 : ℚ)) ⬝ᵥ x =
              ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) ⟨idx, hidx⟩ := fun x => by
            simp only [mulVec, dotProduct, Matrix.map_apply, LPFeasibility.matrix, Matrix.of_apply]
            exact Finset.sum_congr rfl fun j _ => by rw [toVec_intRow_apply]
          refine ⟨fun h0 => ?_, fun _ x hx => ?_⟩
          · rw [Set.eq_empty_iff_forall_notMem]; intro x hx
            have hle := hx.2 ⟨idx, hidx⟩; rw [← hrow_eq x, h0, zero_dotProduct] at hle
            rw [h0, zero_dotProduct] at hc_gtR; simp only [LPFeasibility.rhs] at hle; linarith
          · rw [hrow_eq x]; exact (hx.2 ⟨idx, hidx⟩).trans_lt hc_gtR
        · cases hsep
  · intro z hnone; dsimp only [lpPerturbedSep] at hnone
    split at hnone; · cases hnone
    · rename_i hno1; split at hnone; · cases hnone
      · rename_i hno2; split at hnone; · cases hnone
        · rename_i hno3
          refine ⟨fun j => ⟨?_, ?_⟩, fun i => ?_⟩
          · have h2 := List.find?_eq_none.mp hno2 j.val (List.mem_range.mpr j.isLt)
            simp only [decide_eq_true_eq, not_lt] at h2; rw [toVec_apply]; exact_mod_cast h2
          · have h1 := List.find?_eq_none.mp hno1 j.val (List.mem_range.mpr j.isLt)
            simp only [decide_eq_true_eq, not_lt] at h1; rw [toVec_apply]; exact_mod_cast h1
          · have h3 := List.find?_eq_none.mp hno3 C[i.val] (List.getElem_mem i.isLt)
            simp only [decide_eq_true_eq, not_lt] at h3
            have h3R : toVec n ((List.range n).map fun j => (C[i.val].coeffs.getD j 0 : ℚ)) ⬝ᵥ
                toVec n z ≤ (C[i.val].bound : ℝ) + (eps : ℝ) := by
              rw [← qDot_intRow_cast]; exact_mod_cast h3
            refine le_trans ?_ h3R
            simp only [mulVec, dotProduct, Matrix.map_apply, LPFeasibility.matrix, Matrix.of_apply]
            exact le_of_eq (Finset.sum_congr rfl fun j _ => by rw [toVec_intRow_apply])
/-- **Soundness and completeness of Khachiyan's ellipsoid feasibility test over `ℝ`**:
`lpFeasible n C = true` iff `matrix C n *ᵥ x ≤ rhs C` has a real solution. -/
theorem lpFeasible_eq_true_iff (n : ℕ) (C : List LinearInequality) :
    lpFeasible n C = true ↔
      ∃ x : Fin n → ℝ,
        (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x ≤
          fun i => (LPFeasibility.rhs C i : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [lpFeasible, ↓reduceIte, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h; refine ⟨Fin.elim0, fun i => ?_⟩
      simp only [mulVec, dotProduct, Fin.sum_univ_zero, LPFeasibility.rhs]
      exact_mod_cast h C[i.val] (List.getElem_mem i.isLt)
    · rintro ⟨_, hx⟩ c hc; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have h := hx ⟨i, hi⟩
      simp only [mulVec, dotProduct, Fin.sum_univ_zero, LPFeasibility.rhs] at h
      exact_mod_cast h
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    simp only [lpFeasible, hn0, ↓reduceIte]
    set b := maxCoeffBits n C; set m := C.length; set K0 := 2 ^ solExp n m b
    set epsExp := farkasExp n m b + m.size + 2; set eps : ℚ := 1 / (2 ^ epsExp : ℕ)
    set rExp := epsExp + n.size + b + 2; set r : ℚ := 1 / (2 ^ rExp : ℕ)
    set R : ℚ := ((n * (K0 + 1) : ℕ) : ℚ)
    obtain ⟨hsep, hnone⟩ := lpPerturbedSep_spec n K0 eps C
    constructor
    · intro hisSome
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hisSome
      have hzP := hnone z (run_eq_some_spec _ _ _ rfl hz)
      by_contra hinfeas
      obtain ⟨y, hy0, hyA, hyb, hyK⟩ :=
        exists_int_farkas_certificate (abs_matrix_le_two_pow n C) (abs_rhs_le_two_pow n C) hinfeas
      have hK1 := fac_pow_le_farkasExp n m b
      have hy_le : ∀ i : Fin m, (y i : ℝ) ≤ ((2 ^ farkasExp n m b : ℕ) : ℝ) := fun i => by
        exact_mod_cast (hyK i).trans (by exact_mod_cast hK1)
      have hsum_y : (∑ i : Fin m, (y i : ℝ)) * (eps : ℝ) < 1 := by
        have hsum_le : ∑ i : Fin m, (y i : ℝ) ≤ (m : ℝ) * ((2 ^ farkasExp n m b : ℕ) : ℝ) :=
          (Finset.sum_le_sum fun i _ => hy_le i).trans_eq (by simp)
        have hm_lt : (m : ℝ) < ((2 ^ m.size : ℕ) : ℝ) := by exact_mod_cast Nat.lt_size_self m
        rw [show (eps : ℝ) = 1 / ((2 ^ epsExp : ℕ) : ℝ) by simp [eps], mul_one_div,
          div_lt_one (by positivity)]
        have hpow_eq : ((2 ^ epsExp : ℕ) : ℝ) =
            ((2 ^ m.size : ℕ) : ℝ) * ((2 ^ farkasExp n m b : ℕ) : ℝ) * 4 := by
          dsimp [epsExp]; rw [pow_add, pow_add]; push_cast; ring
        rw [hpow_eq]
        have h1 : (m : ℝ) * ((2 ^ farkasExp n m b : ℕ) : ℝ) <
            ((2 ^ m.size : ℕ) : ℝ) * ((2 ^ farkasExp n m b : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_right hm_lt (by positivity)
        nlinarith [show (0 : ℝ) < ((2 ^ m.size : ℕ) : ℝ) * ((2 ^ farkasExp n m b : ℕ) : ℝ) by
          positivity]
      have hyb_le : ((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) ≤ -1 := by
        have : y ⬝ᵥ LPFeasibility.rhs C ≤ -1 := by omega
        exact_mod_cast this
      have h0 : (0 : ℝ) ≤
          ((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) + (∑ i : Fin m, (y i : ℝ)) * (eps : ℝ) := by
        have hzero : (fun i => (y i : ℝ)) ⬝ᵥ
            ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ toVec n z) = 0 := by
          rw [dotProduct_mulVec]
          have hv : (fun i => (y i : ℝ)) ᵥ*
              (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) = 0 := by
            ext j; have hj := congrFun hyA j
            simp only [vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at hj ⊢
            exact_mod_cast hj
          rw [hv, zero_dotProduct]
        have hle : (fun i => (y i : ℝ)) ⬝ᵥ
            ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ toVec n z) ≤
            (fun i => (y i : ℝ)) ⬝ᵥ (fun i => (LPFeasibility.rhs C i : ℝ) + (eps : ℝ)) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hzP.2 i) (by dsimp only; exact_mod_cast hy0 i)
        rw [hzero] at hle
        refine hle.trans_eq ?_
        simp only [dotProduct, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1; push_cast; rfl
      linarith
    · intro hfeas
      obtain ⟨xQ, hxQ, hxb⟩ := exists_bounded_rat_solution n C hfeas
      let xR : Fin n → ℝ := fun j => (xQ j : ℝ)
      have hxR_feas : (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ xR ≤
          fun i => (LPFeasibility.rhs C i : ℝ) := fun i => by
        have hi := hxQ i; simp only [mulVec, dotProduct, Matrix.map_apply, xR] at hi ⊢
        exact_mod_cast hi
      have hxR_bd : ∀ j : Fin n, |xR j| ≤ (K0 : ℝ) := fun j => by
        simpa [xR, K0] using (show |(xQ j : ℝ)| ≤ ((2 ^ solExp n m b : ℕ) : ℝ) by
          exact_mod_cast hxb j)
      have hr_pos : (0 : ℚ) < r := by dsimp [r]; positivity
      have hr_le_one : (r : ℝ) ≤ 1 := by
        exact_mod_cast div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
      have hr_le_R : r ≤ R := (by exact_mod_cast hr_le_one : r ≤ 1).trans (by
        have : 1 ≤ n * (K0 + 1) := Nat.mul_pos hn1 (Nat.succ_pos _)
        dsimp only [R]; exact_mod_cast this)
      have hball : {x : Fin n → ℝ | (x - xR) ⬝ᵥ (x - xR) ≤ (r : ℝ) ^ 2} ⊆
          {x | (∀ j : Fin n, -(K0 + 1 : ℝ) ≤ x j ∧ x j ≤ (K0 + 1 : ℝ)) ∧
            ∀ i : Fin m,
              ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
                (LPFeasibility.rhs C i : ℝ) + (eps : ℝ)} := by
        intro x hx
        have hcomp : ∀ j : Fin n, |x j - xR j| ≤ (r : ℝ) := fun j => by
          have h1 : (x j - xR j) ^ 2 ≤ (x - xR) ⬝ᵥ (x - xR) := by
            simpa [dotProduct, sq] using Finset.single_le_sum
              (fun k _ => mul_self_nonneg (x k - xR k)) (Finset.mem_univ j)
          have hsq : (x j - xR j) ^ 2 ≤ (r : ℝ) ^ 2 := h1.trans hx
          rw [← sq_abs] at hsq
          nlinarith [abs_nonneg (x j - xR j), show (0 : ℝ) < (r : ℝ) by exact_mod_cast hr_pos]
        refine ⟨fun j => by
          have h1 := abs_le.mp (hcomp j); have h2 := abs_le.mp (hxR_bd j)
          constructor <;> linarith, fun i => ?_⟩
        have hdiff : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i -
            ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ xR) i ≤ (eps : ℝ) := by
          have hlin : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i -
              ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ xR) i =
              ∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * (x j - xR j) := by
            simp only [mulVec, dotProduct, Matrix.map_apply, ← Finset.sum_sub_distrib, mul_sub]
          rw [hlin]
          calc ∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * (x j - xR j)
              ≤ ∑ j : Fin n, |(LPFeasibility.matrix C n i j : ℝ) * (x j - xR j)| :=
                Finset.sum_le_sum fun _ _ => le_abs_self _
            _ ≤ ∑ _j : Fin n, ((2 ^ b : ℕ) : ℝ) * (r : ℝ) := Finset.sum_le_sum fun j _ => by
                rw [abs_mul]
                exact mul_le_mul (by exact_mod_cast abs_matrix_le_two_pow n C i j) (hcomp j)
                  (abs_nonneg _) (by positivity)
            _ = (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * (r : ℝ) := by simp [mul_assoc]
            _ ≤ (eps : ℝ) := by
                have hn_lt : (n : ℝ) ≤ ((2 ^ n.size : ℕ) : ℝ) := by
                  exact_mod_cast (Nat.lt_size_self n).le
                rw [show (eps : ℝ) = 1 / ((2 ^ epsExp : ℕ) : ℝ) by simp [eps],
                  show (r : ℝ) = 1 / ((2 ^ rExp : ℕ) : ℝ) by simp [r]]
                have hpow : ((2 ^ rExp : ℕ) : ℝ) =
                    ((2 ^ epsExp : ℕ) : ℝ) * ((2 ^ n.size : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) * 4 := by
                  dsimp [rExp]; rw [pow_add, pow_add, pow_add]; push_cast; ring
                rw [hpow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
                have h1 := mul_le_mul_of_nonneg_right hn_lt
                  (show (0 : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) by positivity)
                nlinarith [show (0 : ℝ) < ((2 ^ epsExp : ℕ) : ℝ) by positivity,
                  show (0 : ℝ) < ((2 ^ n.size : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) by positivity]
        linarith [hxR_feas i]
      have hcont :
          {x : Fin n → ℝ | (∀ j : Fin n, -(K0 + 1 : ℝ) ≤ x j ∧ x j ≤ (K0 + 1 : ℝ)) ∧
            ∀ i : Fin m,
              ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
                (LPFeasibility.rhs C i : ℝ) + (eps : ℝ)} ⊆
          {x | (x - toVec n []) ⬝ᵥ (x - toVec n []) ≤ (R : ℝ) ^ 2} := by
        intro x hx; rw [Set.mem_ofPred_eq, toVec_nil, sub_zero]
        rw [show (R : ℝ) = (n : ℝ) * ((K0 : ℝ) + 1) by dsimp [R]; push_cast; ring]
        calc x ⬝ᵥ x = ∑ j : Fin n, (x j) ^ 2 := by simp [dotProduct, sq]
          _ ≤ ∑ _j : Fin n, ((K0 : ℝ) + 1) ^ 2 := Finset.sum_le_sum fun j _ => by
                have h1 := hx.1 j; nlinarith [show (0 : ℝ) ≤ (K0 : ℝ) + 1 by positivity]
          _ = (n : ℝ) * ((K0 : ℝ) + 1) ^ 2 := by simp
          _ ≤ ((n : ℝ) * ((K0 : ℝ) + 1)) ^ 2 := by
                have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
                nlinarith [sq_nonneg ((K0 : ℝ) + 1)]
      obtain ⟨z, hz, _⟩ := finds_point_of_ball_subset hn1 hr_pos hr_le_R hsep hball hcont
      exact Option.isSome_iff_exists.mpr ⟨z, hz⟩
/-- Soundness and completeness of `lpFeasible` over `ℚ`. -/
theorem lpFeasible_eq_true_iff_rat (n : ℕ) (C : List LinearInequality) :
    lpFeasible n C = true ↔
      ∃ x : Fin n → ℚ,
        (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
          fun i => (LPFeasibility.rhs C i : ℚ) := by
  rw [lpFeasible_eq_true_iff]
  constructor
  · intro h; obtain ⟨x, hx, _⟩ := exists_bounded_rat_solution n C h; exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩; refine ⟨fun j => (x j : ℝ), fun i => ?_⟩
    have hi := hx i; simp only [mulVec, dotProduct, Matrix.map_apply] at hi ⊢; exact_mod_cast hi
/-! ### 2. Exact feasible point extraction via iterative tightening and linear solving -/
/-- Unit row of length `n` with `v` at index `j` and `0` elsewhere. -/
@[expose] def unitRow (n j : ℕ) (v : ℤ) : List ℤ :=
  (List.range n).map fun k => if k = j then v else 0
@[simp]
theorem unitRow_length (n j : ℕ) (v : ℤ) : (unitRow n j v).length = n := by simp [unitRow]
theorem unitRow_getD_of_lt (n j : ℕ) (v : ℤ) {k : ℕ} (hk : k < n) :
    (unitRow n j v).getD k 0 = if k = j then v else 0 := by
  rw [unitRow, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
/-- Box constraints `-K0 ≤ x j ≤ K0` for all `j < n`. -/
@[expose] def boxConstraints (n K0 : ℕ) : List LinearInequality :=
  (List.range n).flatMap fun j =>
    [⟨unitRow n j 1, (K0 : ℤ)⟩, ⟨unitRow n j (-1), (K0 : ℤ)⟩]
/-- Negated inequality `-aᵀ x ≤ -b` forcing `aᵀ x = b` alongside `aᵀ x ≤ b`. -/
@[expose] def negIneq (c : LinearInequality) : LinearInequality :=
  ⟨c.coeffs.map (-·), -c.bound⟩
@[simp]
theorem negIneq_coeffs (c : LinearInequality) : (negIneq c).coeffs = c.coeffs.map (-·) := by
  simp [negIneq]
@[simp]
theorem negIneq_bound (c : LinearInequality) : (negIneq c).bound = -c.bound := by simp [negIneq]
/-- Iteratively tighten every inequality in `boxC` to equality whenever feasibility is preserved,
returning `(finalInequalities, tightenedEqualities)`. -/
@[expose] def tightenLoop (n : ℕ) (boxC : List LinearInequality) :
    List LinearInequality × List LinearInequality :=
  boxC.foldl
    (fun st c =>
      let trial := negIneq c :: st.1
      if lpFeasible n trial then (trial, c :: st.2) else st)
    (boxC, [])
/-- Convert a list of tightened inequalities into a `LinearSystemInput` for `ratSolve`. -/
@[expose] def eqsToLinearSystem (n : ℕ) (eqs : List LinearInequality) : LinearSystemInput :=
  ⟨⟨eqs.length, n, eqs.map fun c => (List.range n).map fun j => (c.coeffs.getD j 0 : ℚ)⟩,
   eqs.map fun c => (c.bound : ℚ)⟩
/-- Exact rational feasible-point solver for an integer inequality system `C` in `n` variables. -/
@[expose] def lpSolveFeasible (n : ℕ) (C : List LinearInequality) : Option (List ℚ) :=
  if n = 0 then
    if lpFeasible 0 C then some [] else none
  else if !lpFeasible n C then
    none
  else
    let K0 := 2 ^ solExp n C.length (maxCoeffBits n C)
    let boxC := C ++ boxConstraints n K0
    let eqs := (tightenLoop n boxC).2
    (ratSolve (eqsToLinearSystem n eqs)).solution
@[simp]
theorem lpSolveFeasible_zero (C : List LinearInequality) :
    lpSolveFeasible 0 C = if lpFeasible 0 C then some [] else none := by simp [lpSolveFeasible]
theorem lpSolveFeasible_of_ne_zero {n : ℕ} (hn : n ≠ 0) (C : List LinearInequality) :
    lpSolveFeasible n C =
      if !lpFeasible n C then none
      else
        let K0 := 2 ^ solExp n C.length (maxCoeffBits n C)
        (ratSolve (eqsToLinearSystem n (tightenLoop n (C ++ boxConstraints n K0)).2)).solution := by
  simp [lpSolveFeasible, hn]
private def evalIneq (n : ℕ) (c : LinearInequality) (x : Fin n → ℚ) : ℚ :=
  ∑ j : Fin n, (c.coeffs.getD j.val 0 : ℚ) * x j
private theorem evalIneq_negIneq (n : ℕ) (c : LinearInequality) (x : Fin n → ℚ) :
    evalIneq n (negIneq c) x = -evalIneq n c x := by
  simp only [evalIneq, negIneq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val < c.coeffs.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getD_eq_getElem _ _ hj]
    push_cast; ring
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]; simp
private theorem evalIneq_add (n : ℕ) (c : LinearInequality) (x y : Fin n → ℚ) :
    evalIneq n c (x + y) = evalIneq n c x + evalIneq n c y := by
  simp only [evalIneq, Pi.add_apply, mul_add, Finset.sum_add_distrib]
private theorem evalIneq_smul (n : ℕ) (c : LinearInequality) (t : ℚ) (x : Fin n → ℚ) :
    evalIneq n c (t • x) = t * evalIneq n c x := by
  simp only [evalIneq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
private theorem evalIneq_unitRow (n : ℕ) (j : Fin n) (v : ℤ) (b : ℤ) (x : Fin n → ℚ) :
    evalIneq n ⟨unitRow n j.val v, b⟩ x = (v : ℚ) * x j := by
  simp only [evalIneq, unitRow]
  rw [Finset.sum_eq_single j]
  · rw [list_getD_map_range _ 0 j.isLt]; simp
  · intro k _ hkj; rw [list_getD_map_range _ 0 k.isLt]
    have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h); simp [hne]
  · intro hm; exact (hm (Finset.mem_univ j)).elim
private theorem satSys_iff_matrix (n : ℕ) (C : List LinearInequality) (x : Fin n → ℚ) :
    (∀ c ∈ C, evalIneq n c x ≤ (c.bound : ℚ)) ↔
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        fun i => (LPFeasibility.rhs C i : ℚ) :=
  ⟨fun h i => h C[i.val] (List.getElem_mem i.isLt),
   fun h c hc => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc; exact h ⟨i, hi⟩⟩
private theorem eqsToLinearSystem_mulVec (n : ℕ) (eqs : List LinearInequality) (x : Fin n → ℚ)
    (i : Fin eqs.length) :
    ((eqsToLinearSystem n eqs).matrix.toMatrix *ᵥ x) i = evalIneq n eqs[i.val] x := by
  change (∑ j : Fin n, ((eqs.map fun c => (List.range n).map fun k =>
    (c.coeffs.getD k 0 : ℚ)).getD i.val []).getD j.val 0 * x j) = evalIneq n eqs[i.val] x
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [List.getD_eq_getElem?_getD, i.isLt, j.isLt]
private theorem eqsToLinearSystem_rhs (n : ℕ) (eqs : List LinearInequality) (i : Fin eqs.length) :
    (eqsToLinearSystem n eqs).rhs.getD i.val 0 = (eqs[i.val].bound : ℚ) := by
  simp only [eqsToLinearSystem]; rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map]
private theorem tightenLoop_step_mono (n : ℕ) (l : List LinearInequality)
    (s : List LinearInequality × List LinearInequality) (c : LinearInequality) (hc : c ∈ s.2) :
    c ∈ (l.foldl
      (fun st d =>
        let trial := negIneq d :: st.1
        if lpFeasible n trial then (trial, d :: st.2) else st) s).2 := by
  induction l generalizing s with
  | nil => exact hc
  | cons y ys ihy =>
      rw [List.foldl_cons]; refine ihy _ ?_; dsimp only
      split_ifs
      · exact List.mem_cons_of_mem _ hc
      · exact hc
private theorem tightenLoop_inv (n : ℕ) (boxC pref : List LinearInequality)
    (init : List LinearInequality × List LinearInequality)
    (hf : ∃ x : Fin n → ℚ, ∀ c ∈ init.1, evalIneq n c x ≤ (c.bound : ℚ))
    (hbox_init : ∀ c ∈ boxC, c ∈ init.1)
    (hsub : ∀ c ∈ init.1, c ∈ boxC ∨ ∃ c' ∈ init.2, c = negIneq c')
    (heq : ∀ c ∈ init.2, c ∈ boxC ∧ negIneq c ∈ init.1)
    (hpref : ∀ c ∈ pref, c ∈ boxC) :
    let res := pref.foldl
      (fun st c =>
        let trial := negIneq c :: st.1
        if lpFeasible n trial then (trial, c :: st.2) else st) init
    (∃ x : Fin n → ℚ, ∀ c ∈ res.1, evalIneq n c x ≤ (c.bound : ℚ)) ∧
    (∀ c ∈ init.1, c ∈ res.1) ∧
    (∀ c ∈ res.1, c ∈ boxC ∨ ∃ c' ∈ res.2, c = negIneq c') ∧
    (∀ c ∈ res.2, c ∈ boxC ∧ negIneq c ∈ res.1) ∧
    (∀ c ∈ pref, c ∉ res.2 →
      ∀ x : Fin n → ℚ, (∀ d ∈ res.1, evalIneq n d x ≤ (d.bound : ℚ)) →
        evalIneq n c x < (c.bound : ℚ)) := by
  induction pref generalizing init with
  | nil => exact ⟨hf, fun _ h => h, hsub, heq, fun _ h => by cases h⟩
  | cons c cs ih =>
      dsimp only; rw [List.foldl_cons]
      set stepInit : List LinearInequality × List LinearInequality :=
        if lpFeasible n (negIneq c :: init.1) then (negIneq c :: init.1, c :: init.2) else init
      have hcBox : c ∈ boxC := hpref c List.mem_cons_self
      have hcsBox : ∀ d ∈ cs, d ∈ boxC := fun d hd => hpref d (List.mem_cons_of_mem _ hd)
      have hstep_sub : ∀ d ∈ init.1, d ∈ stepInit.1 := fun d hd => by
        dsimp only [stepInit]; split_ifs <;> [exact List.mem_cons_of_mem _ hd; exact hd]
      have hstep_feas : ∃ x : Fin n → ℚ, ∀ d ∈ stepInit.1, evalIneq n d x ≤ (d.bound : ℚ) := by
        dsimp only [stepInit]; split_ifs with ht
        · obtain ⟨x, hx⟩ := (lpFeasible_eq_true_iff_rat n (negIneq c :: init.1)).mp ht
          exact ⟨x, (satSys_iff_matrix n _ x).mpr hx⟩
        · exact hf
      have hstep_in : ∀ d ∈ stepInit.1, d ∈ boxC ∨ ∃ c' ∈ stepInit.2, d = negIneq c' :=
        fun d hd => by
        dsimp only [stepInit] at hd ⊢; split_ifs at hd ⊢
        · rcases List.mem_cons.mp hd with rfl | hd'
          · exact Or.inr ⟨c, List.mem_cons_self, rfl⟩
          · rcases hsub d hd' with hb | ⟨c', hc', rfl⟩
            · exact Or.inl hb
            · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', rfl⟩
        · exact hsub d hd
      have hstep_eqs : ∀ d ∈ stepInit.2, d ∈ boxC ∧ negIneq d ∈ stepInit.1 := fun d hd => by
        dsimp only [stepInit] at hd ⊢; split_ifs at hd ⊢
        · rcases List.mem_cons.mp hd with rfl | hd'
          · exact ⟨hcBox, List.mem_cons_self⟩
          · exact ⟨(heq d hd').1, List.mem_cons_of_mem _ (heq d hd').2⟩
        · exact heq d hd
      obtain ⟨hf', hmono', hsub', heq', hstrict'⟩ :=
        ih stepInit hstep_feas (fun d hd => hstep_sub d (hbox_init d hd)) hstep_in hstep_eqs hcsBox
      refine ⟨hf', fun d hd => hmono' d (hstep_sub d hd), hsub', heq', fun d hd hdnot x hx => ?_⟩
      rcases List.mem_cons.mp hd with hdc | hds
      · rw [hdc] at hdnot ⊢
        have hnot_added : lpFeasible n (negIneq c :: init.1) = false := by
          cases ht : lpFeasible n (negIneq c :: init.1) with
          | false => rfl
          | true =>
              exfalso; have hmem_step : c ∈ stepInit.2 := by simp [stepInit, ht]
              exact hdnot (tightenLoop_step_mono n cs stepInit c hmem_step)
        refine lt_of_le_of_ne (hx c (hmono' c (hstep_sub c (hbox_init c hcBox)))) fun heq_c => ?_
        have hsat_trial : ∀ e ∈ negIneq c :: init.1, evalIneq n e x ≤ (e.bound : ℚ) := by
          intro e he; rcases List.mem_cons.mp he with rfl | he'
          · rw [evalIneq_negIneq, heq_c]; simp [negIneq]
          · exact hx e (hmono' e (hstep_sub e he'))
        have ht := (lpFeasible_eq_true_iff_rat n (negIneq c :: init.1)).mpr
          ⟨x, (satSys_iff_matrix n _ x).mp hsat_trial⟩
        rw [hnot_added] at ht; cases ht
      · exact hstrict' d hds hdnot x hx
/-- **Soundness and completeness of `lpSolveFeasible`**: `lpSolveFeasible n C` returns `some x`
iff `matrix C n *ᵥ x ≤ rhs C` is feasible, in which case `x` has length `n` and satisfies every
inequality of `C` exactly over `ℚ` (and `ℝ`). -/
theorem lpSolveFeasible_spec (n : ℕ) (C : List LinearInequality) :
    (∀ x : List ℚ, lpSolveFeasible n C = some x →
      x.length = n ∧
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ (fun j : Fin n => x.getD j.val 0) ≤
        fun i => (LPFeasibility.rhs C i : ℚ)) ∧
    ((lpSolveFeasible n C).isSome ↔
      ∃ x : Fin n → ℚ,
        (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
          fun i => (LPFeasibility.rhs C i : ℚ)) := by
  by_cases hn0 : n = 0
  · subst hn0; simp only [lpSolveFeasible, ↓reduceIte]
    cases h : lpFeasible 0 C with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff, not_exists]
        refine ⟨fun _ hx => (by cases hx), fun x hx => ?_⟩
        have ht := (lpFeasible_eq_true_iff_rat 0 C).mpr ⟨x, hx⟩; rw [h] at ht; cases ht
    | true =>
        simp only [↓reduceIte, Option.isSome_some, true_iff]
        obtain ⟨x0, hx0⟩ := (lpFeasible_eq_true_iff_rat 0 C).mp h
        refine ⟨fun x hx => ?_, ⟨x0, hx0⟩⟩
        obtain rfl := Option.some.inj hx
        exact ⟨rfl, fun i => by
          simpa [Subsingleton.elim (fun j : Fin 0 => ([] : List ℚ).getD j.val 0) x0] using hx0 i⟩
  · cases hfeas : lpFeasible n C with
    | false =>
        have hnone : lpSolveFeasible n C = none := by simp [lpSolveFeasible, hn0, hfeas]
        rw [hnone]; refine ⟨fun _ hx => (by cases hx), ?_⟩
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hex; have ht := (lpFeasible_eq_true_iff_rat n C).mpr hex; rw [hfeas] at ht; cases ht
    | true =>
        have hdef : lpSolveFeasible n C =
            (ratSolve (eqsToLinearSystem n
              (tightenLoop n (C ++ boxConstraints n
                (2 ^ solExp n C.length (maxCoeffBits n C)))).2)).solution := by
          simp [lpSolveFeasible, hn0, hfeas]
        set K0 := 2 ^ solExp n C.length (maxCoeffBits n C)
        set boxC := C ++ boxConstraints n K0
        have hbox_feas : ∃ x : Fin n → ℚ, ∀ c ∈ boxC, evalIneq n c x ≤ (c.bound : ℚ) := by
          obtain ⟨x, hx, hbd⟩ :=
            exists_bounded_rat_solution n C ((lpFeasible_eq_true_iff n C).mp hfeas)
          refine ⟨x, fun c hc => ?_⟩
          rcases List.mem_append.mp hc with hcC | hcB
          · exact (satSys_iff_matrix n C x).mpr hx c hcC
          · simp only [boxConstraints, List.mem_flatMap, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false] at hcB
            obtain ⟨j, hj, rfl | rfl⟩ := hcB
            · rw [evalIneq_unitRow n ⟨j, hj⟩ 1]; simpa [K0] using (abs_le.mp (hbd ⟨j, hj⟩)).2
            · rw [evalIneq_unitRow n ⟨j, hj⟩ (-1)]; have := (abs_le.mp (hbd ⟨j, hj⟩)).1
              simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Int.cast_natCast]
              dsimp [K0] at *; linarith
        obtain ⟨⟨zStar, hzStar⟩, hbox_cur, hcur_in, heqs_spec, hstrict⟩ :=
          tightenLoop_inv n boxC boxC (boxC, []) hbox_feas (fun _ h => h) (fun _ h => Or.inl h)
            (fun _ h => by cases h) (fun _ h => h)
        set res := tightenLoop n boxC
        have hzStar_eqs : (eqsToLinearSystem n res.2).matrix.toMatrix *ᵥ zStar =
            fun i => (eqsToLinearSystem n res.2).rhs.getD i.val 0 := by
          ext i
          have hc_mem : res.2[i.val] ∈ res.2 := List.getElem_mem i.isLt
          have h1 := hzStar _ (hbox_cur _ (heqs_spec _ hc_mem).1)
          have h2 := hzStar _ (heqs_spec _ hc_mem).2
          rw [evalIneq_negIneq] at h2; simp only [negIneq, Int.cast_neg] at h2
          exact (eqsToLinearSystem_mulVec n res.2 zStar i).trans
            ((show evalIneq n res.2[i.val] zStar = (res.2[i.val].bound : ℚ) by linarith).trans
              (eqsToLinearSystem_rhs n res.2 i).symm)
        obtain ⟨hsol_sound, hsol_none⟩ := ratSolve_spec (eqsToLinearSystem n res.2)
        have hsome : ∃ x : List ℚ, (ratSolve (eqsToLinearSystem n res.2)).solution = some x := by
          cases hs : (ratSolve (eqsToLinearSystem n res.2)).solution with
          | some x => exact ⟨x, rfl⟩
          | none => exact (hsol_none hs ⟨zStar, hzStar_eqs⟩).elim
        obtain ⟨xSol, hxSol⟩ := hsome
        obtain ⟨hxLen, hxEq⟩ := hsol_sound xSol hxSol
        let xVec : Fin n → ℚ := fun j => xSol.getD j.val 0
        have hxVec_eq : xVec = zStar := by
          by_contra hne
          let w : Fin n → ℚ := xVec - zStar
          obtain ⟨j0, hj0⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne)
          let v : Fin n → ℚ := if 0 < w j0 then w else -w
          have hv_pos : 0 < v j0 := by
            dsimp only [v]; split_ifs with hpos
            · exact hpos
            · have : w j0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hj0
              simp only [Pi.neg_apply]; linarith
          have hv_eqs : ∀ c ∈ res.2, evalIneq n c v = 0 := by
            intro c hc; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
            have h1 : evalIneq n res.2[i] xVec = (res.2[i].bound : ℚ) :=
              (eqsToLinearSystem_mulVec n res.2 xVec ⟨i, hi⟩).symm.trans
                ((congrFun hxEq ⟨i, hi⟩).trans (eqsToLinearSystem_rhs n res.2 ⟨i, hi⟩))
            have h2 : evalIneq n res.2[i] zStar = (res.2[i].bound : ℚ) :=
              (eqsToLinearSystem_mulVec n res.2 zStar ⟨i, hi⟩).symm.trans
                ((congrFun hzStar_eqs ⟨i, hi⟩).trans (eqsToLinearSystem_rhs n res.2 ⟨i, hi⟩))
            have hw0 : evalIneq n res.2[i] w = 0 := by
              have : evalIneq n res.2[i] (xVec - zStar) =
                  evalIneq n res.2[i] xVec - evalIneq n res.2[i] zStar := by
                simp only [evalIneq, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
              rw [show w = xVec - zStar from rfl, this, h1, h2, sub_self]
            dsimp only [v]; split_ifs
            · exact hw0
            · have : evalIneq n res.2[i] (-w) = -evalIneq n res.2[i] w := by
                simp only [evalIneq, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
              rw [this, hw0, neg_zero]
          let c0 : LinearInequality := ⟨unitRow n j0.val 1, (K0 : ℤ)⟩
          have hc0_box : c0 ∈ boxC := List.mem_append_right C (by
            simp only [boxConstraints, List.mem_flatMap, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false]; exact ⟨j0.val, j0.isLt, Or.inl rfl⟩)
          have hc0_val : evalIneq n c0 v = v j0 := by rw [evalIneq_unitRow n j0 1]; simp
          have hc0_not : c0 ∉ res.2 := fun hmem => by have := hv_eqs c0 hmem; linarith
          let S : Finset LinearInequality :=
            boxC.toFinset.filter fun c => c ∉ res.2 ∧ 0 < evalIneq n c v
          have hSne : S.Nonempty := ⟨c0, by
            simp only [S, Finset.mem_filter, List.mem_toFinset]
            exact ⟨hc0_box, hc0_not, by linarith⟩⟩
          obtain ⟨cStar, hcStarS, hcStarMin⟩ := Finset.exists_min_image S
            (fun c => ((c.bound : ℚ) - evalIneq n c zStar) / evalIneq n c v) hSne
          simp only [S, Finset.mem_filter, List.mem_toFinset] at hcStarS
          obtain ⟨hcStar_box, hcStar_not, hcStar_pos⟩ := hcStarS
          set t : ℚ := ((cStar.bound : ℚ) - evalIneq n cStar zStar) / evalIneq n cStar v
          have ht_pos : 0 < t :=
            div_pos (sub_pos.mpr (hstrict cStar hcStar_box hcStar_not zStar hzStar)) hcStar_pos
          let z' : Fin n → ℚ := zStar + t • v
          have hz'_sat : ∀ d ∈ res.1, evalIneq n d z' ≤ (d.bound : ℚ) := by
            intro d hd
            rcases hcur_in d hd with hd_box | ⟨c', hc', rfl⟩
            · rw [evalIneq_add, evalIneq_smul]
              by_cases hdeq : d ∈ res.2
              · rw [hv_eqs d hdeq, mul_zero, add_zero]; exact hzStar d hd
              · by_cases hdv : 0 < evalIneq n d v
                · have htle := hcStarMin d (by
                    simp only [S, Finset.mem_filter, List.mem_toFinset]; exact ⟨hd_box, hdeq, hdv⟩)
                  have hmul := (le_div_iff₀ hdv).mp htle; linarith
                · have hmul := mul_nonpos_of_nonneg_of_nonpos ht_pos.le (not_lt.mp hdv)
                  linarith [hzStar d hd]
            · rw [evalIneq_negIneq, evalIneq_add, evalIneq_smul, hv_eqs c' hc', mul_zero, add_zero]
              have h1 := hzStar _ (heqs_spec c' hc').2; rw [evalIneq_negIneq] at h1; exact h1
          have hz'_tight : evalIneq n cStar z' = (cStar.bound : ℚ) := by
            rw [evalIneq_add, evalIneq_smul, div_mul_cancel₀ _ hcStar_pos.ne']; ring
          exact (ne_of_lt (hstrict cStar hcStar_box hcStar_not z' hz'_sat)) hz'_tight
        have hxSol_sat : (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ xVec ≤
            fun i => (LPFeasibility.rhs C i : ℚ) := by
          rw [hxVec_eq, ← satSys_iff_matrix]
          exact fun c hc => hzStar c (hbox_cur c (List.mem_append_left _ hc))
        rw [hdef, hxSol]
        exact ⟨fun x hx => by obtain rfl := Option.some.inj hx; exact ⟨hxLen, hxSol_sat⟩,
          by simp only [Option.isSome_some, true_iff]; exact ⟨xVec, hxSol_sat⟩⟩
/-! ### 3. Exact rational LP minimization via strong duality -/
/-- Build the combined primal–dual integer inequality system in `n + C.length` variables
`(x, y)` certifying global optimality of `x` for `min { objᵀ x | matrix C n *ᵥ x ≤ rhs C }`. -/
@[expose] def primalDualSystem (n : ℕ) (C : List LinearInequality) (obj : List ℤ) :
    List LinearInequality :=
  let m := C.length
  let primalRows : List LinearInequality :=
    C.map fun c => ⟨(List.range n).map fun j => c.coeffs.getD j 0, c.bound⟩
  let dualNonneg : List LinearInequality :=
    (List.range m).map fun i => ⟨unitRow (n + m) (n + i) (-1), 0⟩
  let dualEq : List LinearInequality :=
    (List.range n).flatMap fun j =>
      [⟨List.replicate n 0 ++ C.map fun c => c.coeffs.getD j 0, -(obj.getD j 0)⟩,
       ⟨List.replicate n 0 ++ C.map fun c => -(c.coeffs.getD j 0), obj.getD j 0⟩]
  let gapRow : LinearInequality :=
    ⟨((List.range n).map fun j => obj.getD j 0) ++ C.map fun c => c.bound, 0⟩
  primalRows ++ dualNonneg ++ dualEq ++ [gapRow]
/-- Exact rational linear program minimizer: returns `some x` (`x.length = n`) achieving the
global minimum of `∑ j < n, obj[j] * x[j]` subject to `matrix C n *ᵥ x ≤ rhs C` whenever the LP
is feasible and bounded below. -/
@[expose] def lpMinimize (n : ℕ) (C : List LinearInequality) (obj : List ℤ) : Option (List ℚ) :=
  (lpSolveFeasible (n + C.length) (primalDualSystem n C obj)).map (List.take n)
theorem lpMinimize_eq_map (n : ℕ) (C : List LinearInequality) (obj : List ℤ) :
    lpMinimize n C obj =
      (lpSolveFeasible (n + C.length) (primalDualSystem n C obj)).map (List.take n) := rfl
private def splitVec {K : Type*} {n m : ℕ} (z : Fin (n + m) → K) :
    (Fin n → K) × (Fin m → K) :=
  (fun j => z ⟨j.val, by omega⟩, fun i => z ⟨n + i.val, by omega⟩)
private theorem sum_fin_add_split {K : Type*} [AddCommMonoid K] {n m : ℕ}
    (f : Fin (n + m) → K) :
    (∑ k : Fin (n + m), f k) =
      (∑ j : Fin n, f ⟨j.val, by omega⟩) + (∑ i : Fin m, f ⟨n + i.val, by omega⟩) := by
  simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using Fin.sum_univ_add f
private theorem primalDualSystem_sat_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (n : ℕ) (C : List LinearInequality) (obj : List ℤ)
    (z : Fin (n + C.length) → K) :
    ((LPFeasibility.matrix (primalDualSystem n C obj) (n + C.length)).map
        (Int.cast : ℤ → K) *ᵥ z ≤
      fun r => (LPFeasibility.rhs (primalDualSystem n C obj) r : K)) ↔
      let x := (splitVec z).1
      let y := (splitVec z).2
      let A := (LPFeasibility.matrix C n).map (Int.cast : ℤ → K)
      let b : Fin C.length → K := fun i => (LPFeasibility.rhs C i : K)
      let c : Fin n → K := fun j => (obj.getD j.val 0 : K)
      A *ᵥ x ≤ b ∧ 0 ≤ y ∧ y ᵥ* A = -c ∧ c ⬝ᵥ x + y ⬝ᵥ b ≤ 0 := by
  let x := (splitVec z).1; let y := (splitVec z).2
  let A := (LPFeasibility.matrix C n).map (Int.cast : ℤ → K)
  let b : Fin C.length → K := fun i => (LPFeasibility.rhs C i : K)
  let cVec : Fin n → K := fun j => (obj.getD j.val 0 : K)
  have hmat_iff :
      ((LPFeasibility.matrix (primalDualSystem n C obj) (n + C.length)).map
          (Int.cast : ℤ → K) *ᵥ z ≤
        fun r => (LPFeasibility.rhs (primalDualSystem n C obj) r : K)) ↔
      ∀ ineq ∈ primalDualSystem n C obj,
        (∑ k : Fin (n + C.length), (ineq.coeffs.getD k.val 0 : K) * z k) ≤ (ineq.bound : K) :=
    ⟨fun h ineq hineq => by obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hineq; exact h ⟨r, hr⟩,
     fun h r => h _ (List.getElem_mem r.isLt)⟩
  rw [hmat_iff]
  simp only [primalDualSystem, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false]
  have hprimal_row : ∀ i : Fin C.length,
      (∑ k : Fin (n + C.length),
        ((((List.range n).map fun j => C[i.val].coeffs.getD j 0).getD k.val 0 : ℤ) : K) * z k) =
      (A *ᵥ x) i := fun i => by
    rw [sum_fin_add_split]
    have htail : (∑ r : Fin C.length,
        ((((List.range n).map fun j => C[i.val].coeffs.getD j 0).getD (n + r.val) 0 : ℤ) : K) *
          z ⟨n + r.val, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        rw [List.getD_eq_default _ _ (by simp), Int.cast_zero, zero_mul]
    rw [htail, add_zero]
    simp only [mulVec, dotProduct, A, Matrix.map_apply, LPFeasibility.matrix, Matrix.of_apply, x,
      splitVec]
    exact Finset.sum_congr rfl fun j _ => by rw [list_getD_map_range _ 0 j.isLt]
  have hprimal :
      (∀ ineq : LinearInequality, (∃ ci ∈ C,
        (⟨(List.range n).map fun j => ci.coeffs.getD j 0, ci.bound⟩ : LinearInequality) = ineq) →
        (∑ k : Fin (n + C.length), (ineq.coeffs.getD k.val 0 : K) * z k) ≤ (ineq.bound : K)) ↔
      A *ᵥ x ≤ b := by
    constructor
    · intro h i
      simpa only [hprimal_row i, b, LPFeasibility.rhs] using
        h _ ⟨C[i.val], List.getElem_mem i.isLt, rfl⟩
    · rintro h _ ⟨ci, hci, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hci
      simpa only [hprimal_row ⟨i, hi⟩, b, LPFeasibility.rhs] using h ⟨i, hi⟩
  have hnonneg_row : ∀ i : Fin C.length,
      (∑ k : Fin (n + C.length),
        ((unitRow (n + C.length) (n + i.val) (-1)).getD k.val 0 : K) * z k) = -y i := fun i => by
    rw [Finset.sum_eq_single ⟨n + i.val, by omega⟩]
    · rw [unitRow, list_getD_map_range _ 0 (by omega)]; simp [y, splitVec]
    · intro k _ hk; rw [unitRow, list_getD_map_range _ 0 k.isLt]
      have hne : k.val ≠ n + i.val := fun heq => hk (Fin.ext heq); simp [hne]
    · intro hm'; exact (hm' (Finset.mem_univ _)).elim
  have hnonneg :
      (∀ ineq : LinearInequality,
        (∃ i < C.length, (⟨unitRow (n + C.length) (n + i) (-1), 0⟩ : LinearInequality) = ineq) →
        (∑ k : Fin (n + C.length), (ineq.coeffs.getD k.val 0 : K) * z k) ≤ (ineq.bound : K)) ↔
      0 ≤ y := by
    constructor
    · intro h i
      exact neg_nonpos.mp (by
        simpa only [hnonneg_row i, Int.cast_zero] using h _ ⟨i.val, i.isLt, rfl⟩)
    · rintro h _ ⟨i, hi, rfl⟩
      rw [hnonneg_row ⟨i, hi⟩, Int.cast_zero]; exact neg_nonpos.mpr (h ⟨i, hi⟩)
  have hsumDual (f : ℤ → ℤ) (hf : ∀ a : ℤ, ((f a : ℤ) : K) = (f 1 : K) * (a : K)) (j : Fin n) :
      (∑ k : Fin (n + C.length),
        (((List.replicate n (0 : ℤ) ++ C.map fun c => f (c.coeffs.getD j.val 0)).getD k.val 0 :
          ℤ) : K) * z k) = (f 1 : K) * (y ᵥ* A) j := by
    rw [sum_fin_add_split]
    have hhead : (∑ t : Fin n,
        (((List.replicate n (0 : ℤ) ++ C.map fun c => f (c.coeffs.getD j.val 0)).getD t.val 0 :
          ℤ) : K) * z ⟨t.val, by omega⟩) = 0 := Finset.sum_eq_zero fun t _ => by
      rw [List.getD_append _ _ _ _ (by simp [t.isLt]), List.getD_replicate _ t.isLt,
        Int.cast_zero, zero_mul]
    rw [hhead, zero_add]
    simp only [vecMul, dotProduct, A, Matrix.map_apply, LPFeasibility.matrix, Matrix.of_apply, y,
      splitVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, hf]
      ring
  have hsumPos (j : Fin n) :
      (∑ k : Fin (n + C.length),
        (((List.replicate n (0 : ℤ) ++ C.map fun c => c.coeffs.getD j.val 0).getD k.val 0 :
          ℤ) : K) * z k) = (y ᵥ* A) j := by
    simpa only [id_eq, Int.cast_one, one_mul] using hsumDual id (fun a => by simp) j
  have hsumNeg (j : Fin n) :
      (∑ k : Fin (n + C.length),
        (((List.replicate n (0 : ℤ) ++ C.map fun c => -(c.coeffs.getD j.val 0)).getD k.val 0 :
          ℤ) : K) * z k) = -(y ᵥ* A) j := by
    simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] using
      hsumDual (-·) (fun a => by simp) j
  have hdualEq :
      (∀ ineq : LinearInequality, (∃ j < n,
        ineq = ⟨List.replicate n (0 : ℤ) ++ C.map fun c => c.coeffs.getD j 0, -(obj.getD j 0)⟩ ∨
        ineq = ⟨List.replicate n (0 : ℤ) ++ C.map fun c => -(c.coeffs.getD j 0), obj.getD j 0⟩) →
        (∑ k : Fin (n + C.length), (ineq.coeffs.getD k.val 0 : K) * z k) ≤ (ineq.bound : K)) ↔
      y ᵥ* A = -cVec := by
    constructor
    · intro h; ext j
      have h1 := h _ ⟨j.val, j.isLt, Or.inl rfl⟩; have h2 := h _ ⟨j.val, j.isLt, Or.inr rfl⟩
      rw [hsumPos j, Int.cast_neg] at h1; rw [hsumNeg j] at h2
      simp only [Pi.neg_apply, cVec]; exact le_antisymm h1 (neg_le.mp h2)
    · rintro h _ ⟨j, hj, rfl | rfl⟩
      · rw [hsumPos ⟨j, hj⟩, h, Pi.neg_apply, Int.cast_neg]
      · rw [hsumNeg ⟨j, hj⟩, h, Pi.neg_apply, neg_neg]
  have hgap :
      ((∑ k : Fin (n + C.length),
        ((((((List.range n).map fun j => obj.getD j 0) ++ C.map fun c => c.bound).getD k.val 0 :
          ℤ) : K) * z k)) ≤ ((0 : ℤ) : K)) ↔
      cVec ⬝ᵥ x + y ⬝ᵥ b ≤ 0 := by
    have hsum :
        (∑ k : Fin (n + C.length),
          (((((List.range n).map fun j => obj.getD j 0) ++ C.map fun c => c.bound).getD k.val 0 :
            ℤ) : K) * z k) = cVec ⬝ᵥ x + y ⬝ᵥ b := by
      rw [sum_fin_add_split]; refine congrArg₂ (· + ·) ?_ ?_
      · simp only [dotProduct, cVec, x, splitVec]
        exact Finset.sum_congr rfl fun j _ => by
          rw [List.getD_append _ _ _ _ (by simp [j.isLt]), list_getD_map_range _ 0 j.isLt]
      · simp only [dotProduct, b, LPFeasibility.rhs, y, splitVec]
        exact Finset.sum_congr rfl fun i _ => by
          rw [List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range,
            Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map,
            mul_comm]
    rw [hsum, Int.cast_zero]
  exact ⟨fun h => ⟨hprimal.mp fun ineq hi => h ineq (Or.inl (Or.inl (Or.inl hi))),
      hnonneg.mp fun ineq hi => h ineq (Or.inl (Or.inl (Or.inr hi))),
      hdualEq.mp fun ineq hi => h ineq (Or.inl (Or.inr hi)), hgap.mp (h _ (Or.inr rfl))⟩,
    fun ⟨hp, hnn, hde, hg⟩ ineq h => by
      rcases h with ((hp' | hnn') | hde') | rfl
      · exact hprimal.mpr hp ineq hp'
      · exact hnonneg.mpr hnn ineq hnn'
      · exact hdualEq.mpr hde ineq hde'
      · exact hgap.mpr hg⟩
/-- **Soundness and optimality of `lpMinimize`**: whenever `matrix C n *ᵥ x ≤ rhs C` is feasible
over `ℝ` and `objᵀ x` is bounded below on its feasible set, `lpMinimize n C obj` returns `some x`
of length `n` that is feasible and globally minimizes `∑ j, obj[j] * x[j]` over all real feasible
vectors. -/
theorem lpMinimize_spec (n : ℕ) (C : List LinearInequality) (obj : List ℤ)
    (hfeas : ∃ x : Fin n → ℝ,
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x ≤
        fun i => (LPFeasibility.rhs C i : ℝ))
    (hbdd : BddBelow ((fun x : Fin n → ℝ => ∑ j : Fin n, (obj.getD j.val 0 : ℝ) * x j) ''
      {x : Fin n → ℝ | (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x ≤
        fun i => (LPFeasibility.rhs C i : ℝ)})) :
    ∃ x : List ℚ,
      lpMinimize n C obj = some x ∧
      x.length = n ∧
      ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ (fun j : Fin n => x.getD j.val 0) ≤
        fun i => (LPFeasibility.rhs C i : ℚ)) ∧
      ∀ x' : Fin n → ℝ,
        ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x' ≤
          fun i => (LPFeasibility.rhs C i : ℝ)) →
        (∑ j : Fin n, (obj.getD j.val 0 : ℝ) * (x.getD j.val 0 : ℝ)) ≤
          ∑ j : Fin n, (obj.getD j.val 0 : ℝ) * x' j := by
  let A := (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ)
  let b : Fin C.length → ℝ := fun i => (LPFeasibility.rhs C i : ℝ)
  let cVec : Fin n → ℝ := fun j => (obj.getD j.val 0 : ℝ)
  have hbddAbove : BddAbove (((-cVec) ⬝ᵥ ·) '' {x : Fin n → ℝ | A *ᵥ x ≤ b}) := by
    obtain ⟨L, hL⟩ := hbdd; refine ⟨-L, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    have h1 := hL ⟨x, hx, rfl⟩; have h2 : (-cVec) ⬝ᵥ x = -(∑ j : Fin n, cVec j * x j) := by
      simp [dotProduct]
    linarith
  obtain ⟨xR, yR, hxR, hyR, hyA, hxy⟩ := exists_dual_eq_of_bddAbove A b (-cVec) hfeas hbddAbove
  let zR : Fin (n + C.length) → ℝ := fun k =>
    if h : k.val < n then xR ⟨k.val, h⟩ else yR ⟨k.val - n, by omega⟩
  have hpd_feas_R : ∃ z : Fin (n + C.length) → ℝ,
      (LPFeasibility.matrix (primalDualSystem n C obj) (n + C.length)).map
        (Int.cast : ℤ → ℝ) *ᵥ z ≤
      fun r => (LPFeasibility.rhs (primalDualSystem n C obj) r : ℝ) := by
    refine ⟨zR, (primalDualSystem_sat_iff n C obj zR).mpr ?_⟩
    rw [show (splitVec zR).1 = xR by ext j; simp [splitVec, zR],
      show (splitVec zR).2 = yR by ext i; simp [splitVec, zR]]
    exact ⟨hxR, hyR, hyA, by
      have hneg : (-cVec) ⬝ᵥ xR = -(cVec ⬝ᵥ xR) := by simp [dotProduct]
      change cVec ⬝ᵥ xR + yR ⬝ᵥ b ≤ 0; linarith⟩
  obtain ⟨zQ_ex, hzQ_ex, _⟩ :=
    exists_bounded_rat_solution (n + C.length) (primalDualSystem n C obj) hpd_feas_R
  obtain ⟨hsolve_sound, hsolve_some⟩ :=
    lpSolveFeasible_spec (n + C.length) (primalDualSystem n C obj)
  obtain ⟨zSol, hzSol⟩ := Option.isSome_iff_exists.mp (hsolve_some.mpr ⟨zQ_ex, hzQ_ex⟩)
  obtain ⟨hzLen, hzSat⟩ := hsolve_sound zSol hzSol
  refine ⟨zSol.take n, by simp [lpMinimize, hzSol], by simp [hzLen], ?_, ?_⟩
  · have hsatQ := (primalDualSystem_sat_iff n C obj (fun k => zSol.getD k.val 0)).mp hzSat
    rw [show (fun j : Fin n => (zSol.take n).getD j.val 0) =
        (splitVec (fun k : Fin (n + C.length) => zSol.getD k.val 0)).1 by
      ext j; simp only [splitVec]
      rw [List.getD_eq_getElem _ _ (by simp [hzLen, j.isLt]), List.getElem_take,
        List.getD_eq_getElem _ _ (by omega)]]
    exact hsatQ.1
  · intro x' hx'
    have hzSatR : (LPFeasibility.matrix (primalDualSystem n C obj) (n + C.length)).map
        (Int.cast : ℤ → ℝ) *ᵥ (fun k : Fin (n + C.length) => (zSol.getD k.val 0 : ℝ)) ≤
        fun r => (LPFeasibility.rhs (primalDualSystem n C obj) r : ℝ) := fun r => by
      have hr := hzSat r
      simp only [mulVec, dotProduct, Matrix.map_apply] at hr ⊢; exact_mod_cast hr
    obtain ⟨_, hyQ0, hyQA, hgapQ⟩ :=
      (primalDualSystem_sat_iff n C obj (fun k => (zSol.getD k.val 0 : ℝ))).mp hzSatR
    have hweak := dotProduct_le_dotProduct_of_mulVec_le hx' hyQ0 hyQA
    have hneg : (-cVec) ⬝ᵥ x' = -(cVec ⬝ᵥ x') := by simp [dotProduct]
    have htakeR : (∑ j : Fin n, (obj.getD j.val 0 : ℝ) * ((zSol.take n).getD j.val 0 : ℝ)) =
        cVec ⬝ᵥ (splitVec (fun k : Fin (n + C.length) => (zSol.getD k.val 0 : ℝ))).1 := by
      simp only [dotProduct, cVec, splitVec]
      exact Finset.sum_congr rfl fun j _ => by
        rw [List.getD_eq_getElem (zSol.take n) 0 (by simp [hzLen, j.isLt]), List.getElem_take,
          List.getD_eq_getElem zSol 0 (by omega)]
    rw [htakeR]; change cVec ⬝ᵥ _ ≤ cVec ⬝ᵥ x'; linarith
/-! ### 4. Private non-vacuity witnesses -/
private example : lpFeasible 1 [⟨[1], 1⟩, ⟨[-1], -1⟩] = true := by
  rw [lpFeasible_eq_true_iff]; refine ⟨fun _ => 1, fun i => ?_⟩
  fin_cases i <;> simp [LPFeasibility.matrix, LPFeasibility.rhs, mulVec, dotProduct]
private example : lpFeasible 1 [⟨[1], 0⟩, ⟨[-1], -1⟩] = false := by
  rw [Bool.eq_false_iff]; intro h; obtain ⟨x, hx⟩ := (lpFeasible_eq_true_iff 1 _).mp h
  have h0 := hx 0; have h1 := hx 1
  simp [LPFeasibility.matrix, LPFeasibility.rhs, mulVec, dotProduct] at h0 h1; linarith
end EllipsoidLP
end Optimization
end PaperLib
