module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic
import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PromiseCSP.EllipsoidStep
import PaperLib.Optimization.LinearProgramming.RoundedEllipsoidStep
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Fixed-Precision Rounded Ellipsoid Method

This module formalizes the fixed-precision dyadic rounded central-cut ellipsoid algorithm
(Khachiyan 1979; Grötschel, Lovász, and Schrijver 1988, Section 3.2) under standard Lean axioms.
Given a dimension $n \ge 1$, a unary precision parameter $L \ge 1$, and an integer linear
inequality system $A x \le b$ defining a polyhedron $P \subseteq \mathbb{R}^n$ contained in the
Euclidean ball $B(0, 2^L)$, the algorithm maintains a dyadic center $c_t \in 2^{-p} \mathbb{Z}^n$
and a symmetric positive definite dyadic shape matrix $E_t \in 2^{-p} \mathbb{Z}^{n \times n}$,
inflating each exact central-cut shape matrix by $(1 + \xi)$ with $\xi = (16 (n + 1)^2)^{-1}$ and
a small diagonal shift $n 2^{-p} I$ so that Loewner containment $P \subseteq \mathcal{E}(E_t, c_t)$
and exponential determinant contraction $\det E_t \le e^{-t / (2(n+1))} 2^{2 n L}$ persist across
all $T = 8 n (n + 1) L$ iterations. It executes in deterministic polynomial time on a multi-tape
Turing machine when $n$ and $L$ are given in unary and $A, b$ in signed binary:

* if it returns `true`, then $P$ is nonempty (soundness is unconditional);
* if $P$ contains a closed Euclidean ball of radius $2^{-L}$ and lies inside $B(0, 2^L)$, then it
  returns `true` (completeness by Lebesgue volume comparison).

## Main definitions

* `PaperLib.Computability.Complexity.intPolyhedron`: the real polyhedron
  $\{x \in \mathbb{R}^n \mid \forall i < m,\; \sum_{j < n} A_{i,j} x_j \le b_i\}$.
* `PaperLib.Computability.Complexity.decideRoundedEllipsoid`: executable fixed-precision dyadic
  ellipsoid decision procedure.
* `PaperLib.Computability.Complexity.encEllipsoidInput`: multi-tape Turing machine input encoding
  (unary $n, L$, signed-binary $A, b$).

## Main results

* `PaperLib.Computability.Complexity.decideRoundedEllipsoid_sound`: if
  `decideRoundedEllipsoid n L rows rhs = true`, then `(intPolyhedron n rows rhs).Nonempty`.
* `PaperLib.Computability.Complexity.decideRoundedEllipsoid_complete`: if $n, L \ge 1$ and
  `intPolyhedron n rows rhs` lies in $B(0, 2^L)$ and contains a ball $B(z, 2^{-L})$, then
  `decideRoundedEllipsoid n L rows rhs = true`.
* `PaperLib.Computability.Complexity.computableInPolyTime_decideRoundedEllipsoid`:
  `decideRoundedEllipsoid` is computable in deterministic polynomial time.

## References

* L. G. Khachiyan, *A polynomial algorithm in linear programming*, Dokl. Akad. Nauk SSSR
  **244** (1979), 1093–1096 (Soviet Math. Dokl. **20**, 191–194).
* M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Algorithms and Combinatorics **2**, Springer, 1988, ISBN 978-3-540-13624-8.
-/
public section
namespace PaperLib.Computability.Complexity
open Matrix MeasureTheory _root_.Computability PaperLib.Computability
open PaperLib.Computability.PolyCombinators PaperLib.Computability.Complexity.PromiseCSP
/-! ### Real polyhedron and executable fixed-precision dyadic ellipsoid algorithm -/
/-- The real polyhedron in $\mathbb{R}^n$ defined by integer row lists `rows` and right-hand side
`rhs`: $\{x : \mathrm{Fin}\,n \to \mathbb{R} \mid \forall i < m,\; \sum_j A_{i,j} x_j \le b_i\}$. -/
@[expose] def intPolyhedron (n : ℕ) (rows : List (List ℤ)) (rhs : List ℤ) : Set (Fin n → ℝ) :=
  {x | ∀ i < rows.length,
    ∑ j : Fin n, (((rows.getD i []).getD j.val 0 : ℤ) : ℝ) * x j ≤ ((rhs.getD i 0 : ℤ) : ℝ)}
private def ellSteps (n L : ℕ) : ℕ := 8 * n * (n + 1) * L
private def ellScale (n : ℕ) : ℕ := 16 * (n + 1) ^ 2
private def ellPrec (n L : ℕ) : ℕ := 8 * ellSteps n L
private def ellCenterCap (n L : ℕ) : ℕ := ellPrec n L + L + 2 * ellSteps n L + 4
private def ellShapeCap (n L : ℕ) : ℕ := ellPrec n L + 2 * L + 2 * ellSteps n L + 2
private def clampInt (cap z : ℤ) : ℤ :=
  if cap < z then cap else if z < -cap then -cap else z
private def intDot (n : ℕ) (u v : List ℤ) : ℤ :=
  ((List.range n).map fun j => u.getD j 0 * v.getD j 0).sum
private def violatedRows (n p : ℕ) (rows : List (List ℤ)) (rhs cInt : List ℤ) : List ℕ :=
  (List.range rows.length).filter fun i =>
    decide (rhs.getD i 0 * (2 : ℤ) ^ p < intDot n (rows.getD i []) cInt)
private def shapeRawEntry (n K : ℕ) (qInt : ℤ) (eInt : List (List ℤ)) (uInt : List ℤ)
    (i j : ℕ) : ℤ :=
  let eij := (eInt.getD i []).getD j 0
  if n ≤ 1 then
    (((K + 1 : ℕ) : ℤ) * eij) / (4 * (K : ℤ))
  else
    let num := ((K + 1 : ℕ) : ℤ) * ((n ^ 2 : ℕ) : ℤ) *
      (((n + 1 : ℕ) : ℤ) * qInt * eij - 2 * uInt.getD i 0 * uInt.getD j 0)
    let den := (K : ℤ) * ((n ^ 2 - 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) * qInt
    num / den
private abbrev EllState := Bool × (List ℤ × List (List ℤ))
private def ellInit (n L : ℕ) : EllState :=
  let p := ellPrec n L
  let diagVal : ℤ := (2 : ℤ) ^ (p + 2 * L)
  (false,
    (List.replicate n (0 : ℤ),
      (List.range n).map fun i => (List.range n).map fun j => if i = j then diagVal else 0))
private def ellStep (n L : ℕ) (rows : List (List ℤ)) (rhs : List ℤ) (st : EllState) : EllState :=
  if st.1 then st
  else
    let p := ellPrec n L
    let K := ellScale n
    let cInt := st.2.1
    let eInt := st.2.2
    let viol := violatedRows n p rows rhs cInt
    if viol.length = 0 then (true, (cInt, eInt))
    else
      let aInt := rows.getD (viol.getD 0 0) []
      let uInt := (List.range n).map fun i => intDot n (eInt.getD i []) aInt
      let qInt := intDot n aInt uInt
      if qInt ≤ 0 then st
      else
        let sNat : ℕ := (qInt.toNat * ((2 : ℤ) ^ p).toNat).sqrt
        if sNat = 0 then st
        else
          let capC : ℤ := (2 : ℤ) ^ ellCenterCap n L
          let capE : ℤ := (2 : ℤ) ^ ellShapeCap n L
          let cDen : ℤ := ((n + 1 : ℕ) : ℤ) * (sNat : ℤ)
          let cNew := (List.range n).map fun i =>
            clampInt capC (cInt.getD i 0 - (uInt.getD i 0 * (2 : ℤ) ^ p) / cDen)
          let eNew := (List.range n).map fun i =>
            (List.range n).map fun j =>
              clampInt capE
                (shapeRawEntry n K qInt eInt uInt i j + if i = j then (n : ℤ) else 0)
          (false, (cNew, eNew))
/-- Executable fixed-precision dyadic rounded ellipsoid decision procedure for
`intPolyhedron n rows rhs`, parameterized by dimension `n` and precision `L` (corresponding to
outer radius $R = 2^L$ and inner radius $r = 2^{-L}$). -/
def decideRoundedEllipsoid (n L : ℕ) (rows : List (List ℤ)) (rhs : List ℤ) : Bool :=
  if n = 0 then
    (List.range rows.length).all fun i => decide (0 ≤ rhs.getD i 0)
  else
    ((List.range (ellSteps n L)).foldl
      (fun st _ => ellStep n L rows rhs st) (ellInit n L)).1
/-- Signed binary integer embedding agreeing with `Computability.encodeSignedBinaryInt`. -/
@[expose] def encSignedInt : ℤ ↪ List Bool :=
  ⟨_root_.Computability.encodeSignedBinaryInt,
    _root_.Computability.encodeSignedBinaryInt_injective⟩
/-- Binary input encoding of `(n, L, rows, rhs)`: dimensions `n` and precision `L` in unary,
constraint matrix `rows` and right-hand side `rhs` in signed binary. -/
abbrev encEllipsoidInput : ((ℕ × ℕ) × (List (List ℤ) × List ℤ)) ↪ List Bool :=
  encPair (encPair encUnary encUnary)
    (encPair (encList (encList encSignedInt)) (encList encSignedInt))
/-! ### Elementary list, division, and Loewner order lemmas -/
private theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
private theorem clampInt_abs_le {cap : ℤ} (hcap : 0 ≤ cap) (z : ℤ) :
    |clampInt cap z| ≤ cap := by
  dsimp only [clampInt]
  split_ifs with h1 h2
  · rw [abs_of_nonneg hcap]
  · rw [abs_neg, abs_of_nonneg hcap]
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
private theorem clampInt_eq_self {cap z : ℤ} (hz : |z| ≤ cap) : clampInt cap z = z := by
  have ⟨h1, h2⟩ := abs_le.mp hz
  dsimp only [clampInt]; split_ifs <;> linarith
private theorem intDot_cast {n : ℕ} (u v : List ℤ) :
    (intDot n u v : ℝ) = ∑ j : Fin n, (u.getD j.val 0 : ℝ) * (v.getD j.val 0 : ℝ) := by
  dsimp only [intDot]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Int.cast_add, Int.cast_mul, ih, Fin.sum_univ_castSucc]; rfl
private theorem abs_ediv_sub_div_le_one (num : ℤ) {den : ℤ} (hden : 0 < den) :
    |((num / den : ℤ) : ℝ) - (num : ℝ) / (den : ℝ)| ≤ 1 := by
  have hdenR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
  have hdecomp : (num : ℝ) = (den : ℝ) * ((num / den : ℤ) : ℝ) + ((num % den : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod num den).symm
  have hr0 : (0 : ℝ) ≤ ((num % den : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg num hden.ne'
  have hr1 : ((num % den : ℤ) : ℝ) ≤ (den : ℝ) := by
    exact_mod_cast (Int.emod_lt_of_pos num hden).le
  have hdiff : (num : ℝ) / (den : ℝ) - ((num / den : ℤ) : ℝ) =
      ((num % den : ℤ) : ℝ) / (den : ℝ) := by
    field_simp [hdenR.ne']; linarith
  rw [abs_sub_comm, hdiff, abs_of_nonneg (div_nonneg hr0 hdenR.le)]
  exact (div_le_one hdenR).mpr hr1
private noncomputable def decodeVec (n p : ℕ) (cInt : List ℤ) : Fin n → ℝ :=
  fun j => (cInt.getD j.val 0 : ℝ) / (2 : ℝ) ^ p
private noncomputable def decodeMat (n p : ℕ) (eInt : List (List ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ((eInt.getD i.val []).getD j.val 0 : ℝ) / (2 : ℝ) ^ p
private theorem rowSatisfied_iff {n p : ℕ} (rows : List (List ℤ)) (rhs cInt : List ℤ) (i : ℕ) :
    rhs.getD i 0 * (2 : ℤ) ^ p < intDot n (rows.getD i []) cInt ↔
      (rhs.getD i 0 : ℝ) <
        ∑ j : Fin n, ((rows.getD i []).getD j.val 0 : ℝ) * decodeVec n p cInt j := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hcast : (rhs.getD i 0 * (2 : ℤ) ^ p < intDot n (rows.getD i []) cInt) ↔
      (rhs.getD i 0 : ℝ) * (2 : ℝ) ^ p < (intDot n (rows.getD i []) cInt : ℝ) := by
    exact_mod_cast Iff.rfl
  rw [hcast, intDot_cast]
  have hsum : (∑ j : Fin n, ((rows.getD i []).getD j.val 0 : ℝ) * decodeVec n p cInt j) *
      (2 : ℝ) ^ p =
      ∑ j : Fin n, ((rows.getD i []).getD j.val 0 : ℝ) * (cInt.getD j.val 0 : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [decodeVec]; field_simp [hp.ne']
  rw [← hsum]
  exact ⟨fun h => lt_of_mul_lt_mul_right h hp.le, fun h => mul_lt_mul_of_pos_right h hp⟩
/-! ### Exponential dominance helper bounds for rounding constants -/
private theorem rounding_center_budget {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    let K := ellScale n; let T := ellSteps n L
    ((2 * (K : ℝ) * (1 + 2 * (K : ℝ)) * (8 * ((n : ℝ) + 1))) : ℝ) ≤ (2 : ℝ) ^ (14 * T) := by
  intro K T
  suffices hnat : 16 * K * (1 + 2 * K) * (n + 1) ≤ 2 ^ (14 * T) by
    have hcast : ((16 * K * (1 + 2 * K) * (n + 1) : ℕ) : ℝ) ≤ ((2 ^ (14 * T) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hcast; linarith
  set m := n + 1; have hm2 : 2 ≤ m := by omega
  have h2m : m ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le; have hK : K = 16 * m ^ 2 := rfl
  have h1 : 16 * K ≤ 2 ^ (8 + 2 * m) := by
    calc 16 * K = 2 ^ 8 * m ^ 2 := by rw [hK]; ring
      _ ≤ 2 ^ 8 * (2 ^ m) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2m 2)
      _ = 2 ^ (8 + 2 * m) := by rw [← pow_mul, ← pow_add]; ring_nf
  have h2 : 1 + 2 * K ≤ 2 ^ (6 + 2 * m) := by
    calc 1 + 2 * K ≤ 64 * m ^ 2 := by rw [hK]; nlinarith
      _ = 2 ^ 6 * m ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ m) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2m 2)
      _ = 2 ^ (6 + 2 * m) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hT : 8 * m ≤ T := by
    dsimp only [T, ellSteps]
    calc 8 * m = 8 * 1 * m * 1 := by ring
      _ ≤ 8 * n * m * L := Nat.mul_le_mul (Nat.mul_le_mul_right m (by omega)) hL
  calc 16 * K * (1 + 2 * K) * m
      ≤ 2 ^ (8 + 2 * m) * 2 ^ (6 + 2 * m) * 2 ^ m := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2m
    _ = 2 ^ (14 + 5 * m) := by rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (14 * T) := Nat.pow_le_pow_right (by omega) (by omega)
private theorem rounding_shape_budget {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    2 * (n : ℝ) * (ellScale n : ℝ) ≤ (2 : ℝ) ^ (6 * ellSteps n L) := by
  suffices hnat : 2 * n * ellScale n ≤ 2 ^ (6 * ellSteps n L) by exact_mod_cast hnat
  set m := n + 1; have h2m : m ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
  have hT : 8 * m ≤ ellSteps n L := by
    dsimp only [ellSteps]
    calc 8 * m = 8 * 1 * m * 1 := by ring
      _ ≤ 8 * n * m * L := Nat.mul_le_mul (Nat.mul_le_mul_right m (by omega)) hL
  calc 2 * n * ellScale n = 32 * n * m ^ 2 := by dsimp only [ellScale]; ring
    _ ≤ 2 ^ 5 * m * m ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.le_succ n))
    _ ≤ 2 ^ 5 * 2 ^ m * (2 ^ m) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h2m) (Nat.pow_le_pow_left h2m 2)
    _ = 2 ^ (5 + 3 * m) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (6 * ellSteps n L) := Nat.pow_le_pow_right (by omega) (by omega)
/-! ### Step invariant, soundness, and completeness -/
private def EllValid (n L : ℕ) (rows : List (List ℤ)) (rhs : List ℤ) (t : ℕ)
    (st : EllState) : Prop :=
  if st.1 then
    (intPolyhedron n rows rhs).Nonempty
  else
    let p := ellPrec n L; let R : ℝ := (2 : ℝ) ^ L
    let c := decodeVec n p st.2.1; let E := decodeMat n p st.2.2
    (∀ i j, i < n → j < n → (st.2.2.getD i []).getD j 0 = (st.2.2.getD j []).getD i 0) ∧
      E.PosDef ∧
      intPolyhedron n rows rhs ⊆ ellipsoid E c ∧
      (∀ v : Fin n → ℝ, R ^ 2 * (4 : ℝ)⁻¹ ^ t * (v ⬝ᵥ v) ≤ v ⬝ᵥ (E *ᵥ v)) ∧
      (∀ v : Fin n → ℝ, v ⬝ᵥ (E *ᵥ v) ≤ R ^ 2 * (4 : ℝ) ^ t * (v ⬝ᵥ v)) ∧
      E.det ≤ Real.exp (-(t : ℝ) / (2 * ((n : ℝ) + 1))) * R ^ (2 * n)
private theorem ellStep_sound {n L : ℕ} (rows : List (List ℤ)) (rhs : List ℤ) (st : EllState)
    (h : st.1 = true → (intPolyhedron n rows rhs).Nonempty)
    (h' : (ellStep n L rows rhs st).1 = true) :
    (intPolyhedron n rows rhs).Nonempty := by
  dsimp only [ellStep] at h'
  by_cases h1 : st.1 = true
  · exact h h1
  · have h1f : st.1 = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte] at h'
    set viol := violatedRows n (ellPrec n L) rows rhs st.2.1
    by_cases hv : viol.length = 0
    · refine ⟨decodeVec n (ellPrec n L) st.2.1, fun i hi => ?_⟩
      by_contra hlt
      push Not at hlt
      have hmem : i ∈ viol := by
        simp only [viol, violatedRows, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hi, (rowSatisfied_iff rows rhs st.2.1 i).mpr hlt⟩
      have hpos : 0 < viol.length := List.length_pos_of_mem hmem; omega
    · simp only [hv, ↓reduceIte] at h'
      split_ifs at h' <;> simp [h1f] at h'
/-- **Soundness of the rounded ellipsoid decision procedure**: whenever
`decideRoundedEllipsoid n L rows rhs = true`, the real polyhedron `intPolyhedron n rows rhs` is
nonempty. -/
theorem decideRoundedEllipsoid_sound (n L : ℕ) (rows : List (List ℤ)) (rhs : List ℤ)
    (h : decideRoundedEllipsoid n L rows rhs = true) :
    (intPolyhedron n rows rhs).Nonempty := by
  dsimp only [decideRoundedEllipsoid] at h
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    refine ⟨0, fun i hi => ?_⟩
    have hr : (0 : ℝ) ≤ (rhs.getD i 0 : ℝ) := by exact_mod_cast h i hi
    simpa using hr
  · simp only [hn, ↓reduceIte] at h
    have hfold : ∀ (l : List ℕ) (st : EllState),
        (st.1 = true → (intPolyhedron n rows rhs).Nonempty) →
        (l.foldl (fun s _ => ellStep n L rows rhs s) st).1 = true →
        (intPolyhedron n rows rhs).Nonempty := by
      intro l
      induction l with
      | nil => intro st hs h1; exact hs h1
      | cons _ tl ih =>
        intro st hs h1; exact ih _ (ellStep_sound rows rhs st hs) h1
    exact hfold _ (ellInit n L) (by simp [ellInit]) h
private theorem ellValid_init {n L : ℕ} (rows : List (List ℤ)) (rhs : List ℤ)
    (hball : intPolyhedron n rows rhs ⊆ {x | x ⬝ᵥ x ≤ ((2 : ℝ) ^ L) ^ 2}) :
    EllValid n L rows rhs 0 (ellInit n L) := by
  dsimp only [EllValid, ellInit]; simp only [Bool.false_eq_true, ↓reduceIte]; set p := ellPrec n L
  set R : ℝ := (2 : ℝ) ^ L; have hp : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hR : R ≠ 0 := by positivity
  have hc0 : decodeVec n p (List.replicate n (0 : ℤ)) = 0 := by
    ext j; simp [decodeVec]
  have hE0 : decodeMat n p
      ((List.range n).map fun i =>
        (List.range n).map fun j => if i = j then (2 : ℤ) ^ (p + 2 * L) else 0) =
      (R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    change (((_ : List (List ℤ)).getD i.val []).getD j.val 0 : ℝ) / (2 : ℝ) ^ p =
      R ^ 2 * (if i = j then (1 : ℝ) else 0)
    rw [getD_map_range _ [] i.isLt, getD_map_range _ 0 j.isLt]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, R]
      have hcast : (((2 : ℤ) ^ (p + 2 * L) : ℤ) : ℝ) = (2 : ℝ) ^ p * ((2 : ℝ) ^ L) ^ 2 := by
        push_cast; rw [pow_add, mul_comm 2 L, pow_mul]
      rw [hcast, mul_div_cancel_left₀ _ hp.ne']
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hne]
  refine ⟨fun i j hi hj => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [getD_map_range _ [] hi, getD_map_range _ 0 hj,
      getD_map_range _ [] hj, getD_map_range _ 0 hi]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
  · rw [hE0]; exact PosDef.sq_smul_one hR
  · rw [hE0, hc0, ellipsoid_sq_smul_one hR 0]
    intro x hx; simpa using hball hx
  · intro v; rw [hE0, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, pow_zero, mul_one]
  · intro v; rw [hE0, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, pow_zero, mul_one]
  · rw [hE0, det_smul, det_one, Fintype.card_fin, mul_one, ← pow_mul]
    simp
private theorem shapeRaw_entry_approx {n p K : ℕ} (hn : 1 ≤ n) (hK : 0 < K)
    {eInt : List (List ℤ)} {uInt : List ℤ} {qInt : ℤ} (hqInt : 0 < qInt)
    {a : Fin n → ℝ} (ha : a ≠ 0) (hE : (decodeMat n p eInt).PosDef)
    (hu : ∀ i : Fin n, (decodeMat n p eInt *ᵥ a) i = (uInt.getD i.val 0 : ℝ) / (2 : ℝ) ^ p)
    (hq : a ⬝ᵥ (decodeMat n p eInt *ᵥ a) = (qInt : ℝ) / (2 : ℝ) ^ p) (i j : Fin n) :
    |(shapeRawEntry n K qInt eInt uInt i.val j.val : ℝ) / (2 : ℝ) ^ p -
        (((1 + (K : ℝ)⁻¹) • centralCutShape (decodeMat n p eInt) a) i j)| ≤
      ((2 : ℝ) ^ p)⁻¹ := by
  set E := decodeMat n p eInt; set Es := centralCutShape E a
  set ξ : ℝ := (K : ℝ)⁻¹; set q : ℝ := a ⬝ᵥ (E *ᵥ a)
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hq_pos : 0 < q := by rw [hq]; exact div_pos (Int.cast_pos.mpr hqInt) hp_pos
  have h1x : 1 + ξ = ((K + 1 : ℕ) : ℝ) / (K : ℝ) := by
    dsimp only [ξ]; push_cast; field_simp [hK_pos.ne']
  change |(shapeRawEntry n K qInt eInt uInt i.val j.val : ℝ) / (2 : ℝ) ^ p -
    (1 + ξ) * Es i j| ≤ _
  dsimp only [shapeRawEntry]
  rcases (show n = 1 ∨ 2 ≤ n by omega) with hn1 | hn2
  · have hle1 : n ≤ 1 := by omega
    simp only [hle1, ↓reduceIte]
    have hEs1 : Es i j = (1 / 4 : ℝ) * E i j := by
      rw [show Es = (1 / 4 : ℝ) • E from centralCutShape_of_card_eq_one hE ha (by simp [hn1])]
      rfl
    have hden : (0 : ℤ) < 4 * (K : ℤ) := by omega
    have hEij : E i j = ((eInt.getD i.val []).getD j.val 0 : ℝ) / (2 : ℝ) ^ p := rfl
    have htarget : (1 + ξ) * Es i j =
        ((((K + 1 : ℕ) : ℤ) * (eInt.getD i.val []).getD j.val 0 : ℤ) : ℝ) /
          ((4 * (K : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ p := by
      rw [hEs1, hEij, h1x]; simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      field_simp [hK_pos.ne', hp_pos.ne']
    rw [htarget, ← sub_div, abs_div, abs_of_pos hp_pos, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (abs_ediv_sub_div_le_one _ hden) hp_pos.le
  · have hnot1 : ¬ n ≤ 1 := by omega
    simp only [hnot1, ↓reduceIte]
    have hEs2 : Es i j = ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) *
        (E i j - (2 / ((n : ℝ) + 1)) * ((√q)⁻¹ * (E *ᵥ a) i * ((√q)⁻¹ * (E *ᵥ a) j))) := by
      have h0 : Es = ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) •
          (E - (2 / ((n : ℝ) + 1)) • vecMulVec (centralCutDir E a) (centralCutDir E a)) := by
        simpa only [Fintype.card_fin] using
          centralCutShape_of_two_le_card E a (by simpa using hn2)
      rw [h0]; rfl
    have hn2_ge4 : 4 ≤ n ^ 2 := by nlinarith
    have hden_pos : (0 : ℤ) <
        (K : ℤ) * ((n ^ 2 - 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) * qInt :=
      mul_pos (mul_pos (mul_pos (Int.natCast_pos.mpr hK)
        (Int.natCast_pos.mpr (by omega : 0 < n ^ 2 - 1)))
        (Int.natCast_pos.mpr (Nat.succ_pos n))) hqInt
    have hdir : (√q)⁻¹ * (E *ᵥ a) i * ((√q)⁻¹ * (E *ᵥ a) j) = (E *ᵥ a) i * (E *ᵥ a) j / q := by
      have hsq : √q ^ 2 = q := Real.sq_sqrt hq_pos.le
      have hne : √q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
      field_simp [hne, hq_pos.ne']; rw [hsq]; ring
    have hEij : E i j = ((eInt.getD i.val []).getD j.val 0 : ℝ) / (2 : ℝ) ^ p := rfl
    have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    have hqIp : (qInt : ℝ) ≠ 0 := (Int.cast_pos.mpr hqInt).ne'
    have hn1ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have htarget : (1 + ξ) * Es i j =
        (((((K + 1 : ℕ) : ℤ) * ((n ^ 2 : ℕ) : ℤ) *
          (((n + 1 : ℕ) : ℤ) * qInt * (eInt.getD i.val []).getD j.val 0 -
            2 * uInt.getD i.val 0 * uInt.getD j.val 0)) : ℤ) : ℝ) /
          ((((K : ℤ) * ((n ^ 2 - 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) * qInt) : ℤ) : ℝ) /
          (2 : ℝ) ^ p := by
      rw [hEs2, h1x, hdir, hu i, hu j, show q = (qInt : ℝ) / (2 : ℝ) ^ p from hq, hEij]
      push_cast [Nat.cast_sub (by omega : 1 ≤ n ^ 2)]
      field_simp [hK_pos.ne', hn2pos.ne', hp_pos.ne', hqIp, hn1ne]
    rw [htarget, ← sub_div, abs_div, abs_of_pos hp_pos, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (abs_ediv_sub_div_le_one _ hden_pos) hp_pos.le
private theorem rounded_center_containment {n L t : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (ht : t < ellSteps n L) {E E' : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosDef) (hE' : E'.PosDef)
    {a c c' : Fin n → ℝ} (ha : a ≠ 0) {s : ℝ} (hs : 0 < s)
    (hrel_s : 0 ≤ √(a ⬝ᵥ (E *ᵥ a)) / s - 1 ∧
      √(a ⬝ᵥ (E *ᵥ a)) / s - 1 ≤ 2 * ((2 : ℝ) ^ (7 * ellSteps n L))⁻¹)
    (hc'_mid : ∀ i : Fin n,
      |c' i - (c i - (((n : ℝ) + 1) * s)⁻¹ * (E *ᵥ a) i)| ≤ ((2 : ℝ) ^ ellPrec n L)⁻¹)
    (hlo : ∀ v, ((2 : ℝ) ^ L) ^ 2 * (4 : ℝ)⁻¹ ^ t * (v ⬝ᵥ v) ≤ v ⬝ᵥ (E *ᵥ v))
    (hlo_psd : (E' - (1 + (ellScale n : ℝ)⁻¹) • centralCutShape E a).PosSemidef)
    {x : Fin n → ℝ} (hxE : x ∈ ellipsoid E c) (hxH : a ⬝ᵥ x ≤ a ⬝ᵥ c) :
    x ∈ ellipsoid E' c' := by
  set T := ellSteps n L; set p := ellPrec n L
  set K := ellScale n; set ξ : ℝ := (K : ℝ)⁻¹
  set R : ℝ := (2 : ℝ) ^ L; set Es := centralCutShape E a
  set cs := centralCutCenter E c a; set q : ℝ := a ⬝ᵥ (E *ᵥ a)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by dsimp only [K, ellScale]; positivity)
  have hξ_pos : 0 < ξ := inv_pos.mpr hK_pos
  have hq_pos : 0 < q := by simpa [q] using hE.dotProduct_mulVec_pos ha
  have hEs : Es.PosDef := hE.centralCutShape ha
  have h1Es_pd : ((1 + ξ) • Es).PosDef := hEs.smul (by linarith)
  have hR_ge : (2 : ℝ) ≤ R :=
    (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hL)
  let cMid : Fin n → ℝ := fun i => c i - (((n : ℝ) + 1) * s)⁻¹ * (E *ᵥ a) i
  let δ₁ : Fin n → ℝ := cMid - cs; let δ₂ : Fin n → ℝ := c' - cMid
  have hδ₁_eq : δ₁ = (-(((n : ℝ) + 1)⁻¹ * (√q / s - 1))) • centralCutDir E a := by
    ext i
    have hsq : √q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hn1p : (n : ℝ) + 1 ≠ 0 := by positivity
    change c i - (((n : ℝ) + 1) * s)⁻¹ * (E *ᵥ a) i -
        (c i - ((Fintype.card (Fin n) : ℝ) + 1)⁻¹ * ((√q)⁻¹ * (E *ᵥ a) i)) =
      -(((n : ℝ) + 1)⁻¹ * (√q / s - 1)) * ((√q)⁻¹ * (E *ᵥ a) i)
    rw [Fintype.card_fin]; field_simp [hsq, hs.ne', hn1p]; ring
  have hb_norm : centralCutDir E a ⬝ᵥ (Es⁻¹ *ᵥ centralCutDir E a) ≤ 4 := by
    have h1 := centralCutShape_inv_quad_le hE ha (centralCutDir E a)
    have h2 : centralCutDir E a ⬝ᵥ (E⁻¹ *ᵥ centralCutDir E a) = 1 := by
      simp only [centralCutDir, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det E).mp hE.isUnit),
        one_mulVec, dotProduct_comm (E *ᵥ a) a]
      change (√q)⁻¹ * ((√q)⁻¹ * q) = 1
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hq_pos.le, inv_mul_cancel₀ hq_pos.ne']
    linarith
  have hδ₁_quad : δ₁ ⬝ᵥ (Es⁻¹ *ᵥ δ₁) ≤ 4 * ((2 : ℝ) ^ (14 * T))⁻¹ := by
    rw [hδ₁_eq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have habs : |((n : ℝ) + 1)⁻¹ * (√q / s - 1)| ≤ ((2 : ℝ) ^ (7 * T))⁻¹ := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) hrel_s.1)]
      exact (mul_le_mul (inv_anti₀ (by norm_num) hn2) hrel_s.2 hrel_s.1
        (by norm_num)).trans_eq (by ring)
    have hcoef : (-(((n : ℝ) + 1)⁻¹ * (√q / s - 1))) ^ 2 ≤ ((2 : ℝ) ^ (14 * T))⁻¹ := by
      rw [neg_sq, ← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq
        (by rw [inv_pow, ← pow_mul]; congr 2; ring)
    have hbnn : 0 ≤ centralCutDir E a ⬝ᵥ (Es⁻¹ *ᵥ centralCutDir E a) := by
      simpa using hEs.inv.posSemidef.dotProduct_mulVec_nonneg _
    have hm := mul_le_mul hcoef hb_norm hbnn (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (14 * T))⁻¹)
    linarith
  have hδ₂_quad : δ₂ ⬝ᵥ (Es⁻¹ *ᵥ δ₂) ≤ 4 * (n : ℝ) * ((2 : ℝ) ^ (14 * T))⁻¹ := by
    have hnorm : δ₂ ⬝ᵥ δ₂ ≤ (n : ℝ) * ((2 : ℝ) ^ (2 * p))⁻¹ := by
      calc δ₂ ⬝ᵥ δ₂ = ∑ i : Fin n, |δ₂ i| ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ _i : Fin n, (((2 : ℝ) ^ p)⁻¹) ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hc'_mid i) 2
        _ = (n : ℝ) * ((2 : ℝ) ^ (2 * p))⁻¹ := by simp [inv_pow, ← pow_mul, mul_comm p 2]
    have hEinv_ub := inv_quad_le_of_quad_ge hE (by positivity) hlo δ₂
    have hinv_coef : (R ^ 2 * (4 : ℝ)⁻¹ ^ t)⁻¹ ≤ (2 : ℝ) ^ (2 * T) := by
      rw [mul_inv, inv_pow, inv_inv]
      have hR1 : (R ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have h4T : (4 : ℝ) ^ t ≤ (2 : ℝ) ^ (2 * T) :=
        (pow_le_pow_right₀ (by norm_num) ht.le).trans_eq (by rw [pow_mul]; norm_num)
      exact (mul_le_mul hR1 h4T (by positivity) zero_le_one).trans_eq (one_mul _)
    have hnn : 0 ≤ δ₂ ⬝ᵥ δ₂ := by
      simpa [dotProduct, ← sq] using
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (δ₂ j)
    calc δ₂ ⬝ᵥ (Es⁻¹ *ᵥ δ₂) ≤ 4 * (δ₂ ⬝ᵥ (E⁻¹ *ᵥ δ₂)) := centralCutShape_inv_quad_le hE ha δ₂
      _ ≤ 4 * ((2 : ℝ) ^ (2 * T) * (δ₂ ⬝ᵥ δ₂)) := by
          linarith [hEinv_ub, mul_le_mul_of_nonneg_right hinv_coef hnn]
      _ ≤ 4 * ((2 : ℝ) ^ (2 * T) * ((n : ℝ) * ((2 : ℝ) ^ (2 * p))⁻¹)) := by gcongr
      _ = 4 * (n : ℝ) * ((2 : ℝ) ^ (14 * T))⁻¹ := by
          have h2p : (2 : ℝ) ^ (2 * p) = (2 : ℝ) ^ (2 * T) * (2 : ℝ) ^ (14 * T) := by
            rw [← pow_add]; congr 1; dsimp only [p, ellPrec]; ring
          rw [h2p]; field_simp
  have hδ_quad : (cs - c') ⬝ᵥ (Es⁻¹ *ᵥ (cs - c')) ≤
      8 * ((n : ℝ) + 1) * ((2 : ℝ) ^ (14 * T))⁻¹ := by
    have heq : cs - c' = -(δ₁ + δ₂) := by
      ext i; simp only [δ₁, δ₂, Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; ring
    rw [heq, mulVec_neg, neg_dotProduct_neg]
    have hy := psd_quad_add_young hEs.inv.posSemidef δ₁ δ₂ one_pos; rw [inv_one] at hy; linarith
  have hx_cs : x ∈ ellipsoid Es cs := ellipsoid_inter_halfspace_subset hE ha c ⟨hxE, hxH⟩
  rw [mem_ellipsoid] at hx_cs ⊢
  have hEs_val : (x - c') ⬝ᵥ (Es⁻¹ *ᵥ (x - c')) ≤ 1 + ξ := by
    rw [show x - c' = (x - cs) + (cs - c') by abel]
    have hy := psd_quad_add_young hEs.inv.posSemidef (x - cs) (cs - c')
      (by positivity : 0 < ξ / 2)
    rw [show 1 + (ξ / 2)⁻¹ = 1 + 2 * (K : ℝ) by dsimp only [ξ]; field_simp] at hy
    have herr : (1 + 2 * (K : ℝ)) * (8 * ((n : ℝ) + 1) * ((2 : ℝ) ^ (14 * T))⁻¹) ≤ ξ / 2 := by
      have hbud := rounding_center_budget hn hL; dsimp only [ξ]
      rw [← mul_assoc, ← div_eq_mul_inv, show (K : ℝ)⁻¹ / 2 = 1 / (2 * (K : ℝ)) by field_simp,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h1 := mul_le_mul_of_nonneg_left hx_cs (by positivity : 0 ≤ 1 + ξ / 2)
    have h2 := mul_le_mul_of_nonneg_left hδ_quad (by positivity : 0 ≤ 1 + 2 * (K : ℝ)); linarith
  calc (x - c') ⬝ᵥ (E'⁻¹ *ᵥ (x - c'))
      ≤ (x - c') ⬝ᵥ (((1 + ξ) • Es)⁻¹ *ᵥ (x - c')) :=
        posDef_inv_quad_mono h1Es_pd hE' hlo_psd (x - c')
    _ = (1 + ξ)⁻¹ * ((x - c') ⬝ᵥ (Es⁻¹ *ᵥ (x - c'))) := by
        have := invertibleOfNonzero (by linarith : (1 + ξ) ≠ 0)
        rw [Matrix.inv_smul _ _ ((isUnit_iff_isUnit_det _).mp hEs.isUnit), invOf_eq_inv,
          smul_mulVec, dotProduct_smul, smul_eq_mul]
    _ ≤ (1 + ξ)⁻¹ * (1 + ξ) := mul_le_mul_of_nonneg_left hEs_val (by positivity)
    _ = 1 := inv_mul_cancel₀ (by linarith)
private theorem ellValid_step {n L t : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (rows : List (List ℤ)) (rhs : List ℤ) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ intPolyhedron n rows rhs)
    (hball : intPolyhedron n rows rhs ⊆ {x | x ⬝ᵥ x ≤ ((2 : ℝ) ^ L) ^ 2})
    (ht : t < ellSteps n L) {st : EllState} (hinv : EllValid n L rows rhs t st) :
    EllValid n L rows rhs (t + 1) (ellStep n L rows rhs st) := by
  by_cases hst1 : st.1 = true
  · have hne : (intPolyhedron n rows rhs).Nonempty := ⟨x₀, hx₀⟩
    dsimp only [EllValid, ellStep]; simp [hst1, hne]
  have hst1f : st.1 = false := Bool.eq_false_iff.mpr hst1
  dsimp only [EllValid] at hinv; simp only [hst1f, Bool.false_eq_true, ↓reduceIte] at hinv
  obtain ⟨hsym, hE, hsub, hlo, hhi, hdet⟩ := hinv
  set T := ellSteps n L; set p := ellPrec n L
  set K := ellScale n; set R : ℝ := (2 : ℝ) ^ L
  set cInt := st.2.1; set eInt := st.2.2
  set c := decodeVec n p cInt; set E := decodeMat n p eInt
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hK_nat : 0 < K := by dsimp only [K, ellScale]; positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_nat; set ξ : ℝ := (K : ℝ)⁻¹
  have hξ_pos : 0 < ξ := inv_pos.mpr hK_pos; set viol := violatedRows n p rows rhs cInt
  by_cases hviol : viol.length = 0
  · have hstep0 : ellStep n L rows rhs st = (true, (cInt, eInt)) := by
      simp only [ellStep, hst1f, Bool.false_eq_true, ↓reduceIte,
        show violatedRows n (ellPrec n L) rows rhs st.2.1 = viol from rfl, hviol]
      rfl
    rw [hstep0]; unfold EllValid; simp only [↓reduceIte]; exact ⟨x₀, hx₀⟩
  have hviol_pos : 0 < viol.length := Nat.pos_of_ne_zero hviol; set i₀ := viol.getD 0 0
  have hi₀_mem : i₀ ∈ viol := by
    dsimp only [i₀]; rw [List.getD_eq_getElem _ _ hviol_pos]; exact List.getElem_mem hviol_pos
  simp only [viol, violatedRows, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi₀_mem
  obtain ⟨hi₀_lt, hi₀_viol⟩ := hi₀_mem
  set aInt := rows.getD i₀ []; let a : Fin n → ℝ := fun j => (aInt.getD j.val 0 : ℝ)
  have hac_gt : (rhs.getD i₀ 0 : ℝ) < a ⬝ᵥ c := (rowSatisfied_iff rows rhs cInt i₀).mp hi₀_viol
  have hax_le : ∀ x ∈ intPolyhedron n rows rhs, a ⬝ᵥ x ≤ a ⬝ᵥ c := fun x hx =>
    (hx i₀ hi₀_lt).trans hac_gt.le
  have ha_ne : a ≠ 0 := fun ha0 => by
    have h2 : a ⬝ᵥ x₀ ≤ (rhs.getD i₀ 0 : ℝ) := hx₀ i₀ hi₀_lt
    have hz1 : a ⬝ᵥ x₀ = 0 := by rw [ha0, zero_dotProduct]
    have hz2 : a ⬝ᵥ c = 0 := by rw [ha0, zero_dotProduct]
    linarith
  have ha_norm : (1 : ℝ) ≤ a ⬝ᵥ a := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, aInt.getD j₀.val 0 ≠ 0 := by
      by_contra hall; push Not at hall
      exact ha_ne (funext fun j => by dsimp only [a]; rw [hall j, Int.cast_zero]; rfl)
    have hr : (1 : ℝ) ≤ |a j₀| := by
      simpa only [a, ← Int.cast_abs, Int.cast_one] using
        (Int.cast_le (R := ℝ)).mpr (Int.one_le_abs hj₀)
    calc (1 : ℝ) ≤ a j₀ ^ 2 := by nlinarith [sq_abs (a j₀)]
      _ ≤ ∑ j : Fin n, a j ^ 2 := Finset.single_le_sum (f := fun j : Fin n => a j ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀)
      _ = a ⬝ᵥ a := by simp [dotProduct, sq]
  set uInt := (List.range n).map fun i => intDot n (eInt.getD i []) aInt
  set qInt := intDot n aInt uInt
  have hu_eq : ∀ i : Fin n, (E *ᵥ a) i = (uInt.getD i.val 0 : ℝ) / (2 : ℝ) ^ p := fun i => by
    dsimp only [uInt]; rw [getD_map_range _ 0 i.isLt, intDot_cast, Finset.sum_div]
    simp only [mulVec, dotProduct, E, decodeMat, of_apply, a]
    exact Finset.sum_congr rfl fun j _ => by ring
  set q : ℝ := a ⬝ᵥ (E *ᵥ a)
  have hq_eq : q = (qInt : ℝ) / (2 : ℝ) ^ p := by
    dsimp only [qInt]; rw [intDot_cast, Finset.sum_div]; simp only [q, dotProduct, a, hu_eq]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hR_ge : (2 : ℝ) ≤ R :=
    (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hL)
  have hq_ge : ((2 : ℝ) ^ (2 * T))⁻¹ ≤ q := by
    have h4t : ((2 : ℝ) ^ (2 * T))⁻¹ ≤ R ^ 2 * (4 : ℝ)⁻¹ ^ t := by
      have h1 : ((2 : ℝ) ^ (2 * T))⁻¹ = (4 : ℝ)⁻¹ ^ T := by rw [pow_mul, inv_pow]; norm_num
      have h2 : (4 : ℝ)⁻¹ ^ T ≤ (4 : ℝ)⁻¹ ^ t :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) ht.le
      rw [h1]; exact h2.trans (le_mul_of_one_le_left (by positivity) (by nlinarith))
    exact h4t.trans ((le_mul_of_one_le_right (by positivity) ha_norm).trans (hlo a))
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_ge
  have hqInt_pos : 0 < qInt := by
    have h1 : (0 : ℝ) < (qInt : ℝ) := by
      rw [show (qInt : ℝ) = q * (2 : ℝ) ^ p by rw [hq_eq]; field_simp [hp_pos.ne']]; positivity
    exact_mod_cast h1
  set sNat : ℕ := (qInt.toNat * ((2 : ℤ) ^ p).toNat).sqrt
  have hrad_cast : ((qInt.toNat * ((2 : ℤ) ^ p).toNat : ℕ) : ℝ) = q * ((2 : ℝ) ^ p) ^ 2 := by
    have hz : ((qInt.toNat * ((2 : ℤ) ^ p).toNat : ℕ) : ℤ) = qInt * (2 : ℤ) ^ p := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg hqInt_pos.le, Int.toNat_of_nonneg (by positivity)]
    have h3 : ((qInt.toNat * ((2 : ℤ) ^ p).toNat : ℕ) : ℝ) = (qInt : ℝ) * (2 : ℝ) ^ p := by
      exact_mod_cast hz
    rw [h3, hq_eq]; field_simp [hp_pos.ne']
  set s : ℝ := (sNat : ℝ) / (2 : ℝ) ^ p
  have hs_le : s ≤ √q := by
    have hle : ((sNat * sNat : ℕ) : ℝ) ≤ q * ((2 : ℝ) ^ p) ^ 2 :=
      hrad_cast ▸ Nat.cast_le.mpr (Nat.sqrt_le _)
    rw [Nat.cast_mul] at hle; exact Real.le_sqrt_of_sq_le
      (by dsimp only [s]; rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith)
  have hsqrt_lt : √q < s + ((2 : ℝ) ^ p)⁻¹ := by
    have hlt : q * ((2 : ℝ) ^ p) ^ 2 < (((sNat + 1) * (sNat + 1) : ℕ) : ℝ) :=
      hrad_cast ▸ Nat.cast_lt.mpr (Nat.lt_succ_sqrt _)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hlt
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    rw [show s + ((2 : ℝ) ^ p)⁻¹ = ((sNat : ℝ) + 1) / (2 : ℝ) ^ p by
      dsimp only [s, inv_eq_one_div]; ring, div_pow, lt_div_iff₀ (by positivity)]
    nlinarith
  have hsqrt_q_ge : ((2 : ℝ) ^ T)⁻¹ ≤ √q :=
    Real.le_sqrt_of_sq_le (by rwa [inv_pow, ← pow_mul, mul_comm T 2])
  have hs_ge_half : √q / 2 ≤ s := by
    have hT1 : 1 ≤ T := Nat.pos_of_ne_zero (by omega)
    have hple : T + 1 ≤ p := by dsimp only [p, ellPrec]; omega
    have h1 : ((2 : ℝ) ^ p)⁻¹ ≤ ((2 : ℝ) ^ (T + 1))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hple)
    have h2 : ((2 : ℝ) ^ (T + 1))⁻¹ = ((2 : ℝ) ^ T)⁻¹ / 2 := by rw [pow_succ]; field_simp
    linarith
  have hs_pos : 0 < s := by linarith [Real.sqrt_pos.mpr hq_pos]
  have hsNat_ne : sNat ≠ 0 := fun h0 => by simp [s, h0] at hs_pos
  have hrel_s : 0 ≤ √q / s - 1 ∧ √q / s - 1 ≤ 2 * ((2 : ℝ) ^ (7 * T))⁻¹ := by
    refine ⟨by rw [sub_nonneg, one_le_div hs_pos]; exact hs_le, ?_⟩
    calc √q / s - 1 = (√q - s) / s := by field_simp [hs_pos.ne']
      _ ≤ ((2 : ℝ) ^ p)⁻¹ / s := div_le_div_of_nonneg_right (by linarith) hs_pos.le
      _ ≤ ((2 : ℝ) ^ p)⁻¹ / (((2 : ℝ) ^ T)⁻¹ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 2 * ((2 : ℝ) ^ (7 * T))⁻¹ := by
          have hp8 : (2 : ℝ) ^ p = (2 : ℝ) ^ T * (2 : ℝ) ^ (7 * T) := by
            rw [← pow_add]; congr 1; dsimp only [p, ellPrec]; ring
          rw [hp8]; field_simp
  let cDen : ℤ := ((n + 1 : ℕ) : ℤ) * (sNat : ℤ)
  have hcDen_pos : 0 < cDen := mul_pos (Int.natCast_pos.mpr (Nat.succ_pos n))
    (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hsNat_ne))
  let cRawInt : List ℤ := (List.range n).map fun i =>
    cInt.getD i 0 - (uInt.getD i 0 * (2 : ℤ) ^ p) / cDen
  let eRawInt : List (List ℤ) := (List.range n).map fun i =>
    (List.range n).map fun j =>
      shapeRawEntry n K qInt eInt uInt i j + if i = j then (n : ℤ) else 0
  set c' := decodeVec n p cRawInt; set E' := decodeMat n p eRawInt
  set Es := centralCutShape E a; have hEs : Es.PosDef := hE.centralCutShape ha_ne
  have heRaw_sym : ∀ i j, i < n → j < n →
      (eRawInt.getD i []).getD j 0 = (eRawInt.getD j []).getD i 0 := fun i j hi hj => by
    dsimp only [eRawInt]
    rw [getD_map_range _ [] hi, getD_map_range _ 0 hj,
      getD_map_range _ [] hj, getD_map_range _ 0 hi]
    have hsr : shapeRawEntry n K qInt eInt uInt i j = shapeRawEntry n K qInt eInt uInt j i := by
      dsimp only [shapeRawEntry]
      have hmul : 2 * uInt.getD i 0 * uInt.getD j 0 = 2 * uInt.getD j 0 * uInt.getD i 0 := by ring
      rw [hsym i j hi hj, hmul]
    rw [hsr]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
  have hE'_sym : E'.IsSymm := by
    ext i j
    simp only [transpose_apply, E', decodeMat, of_apply, heRaw_sym j.val i.val j.isLt i.isLt]
  let Δ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    (shapeRawEntry n K qInt eInt uInt i.val j.val : ℝ) / (2 : ℝ) ^ p - ((1 + ξ) • Es) i j
  have hΔ_bound : ∀ i j : Fin n, |Δ i j| ≤ ((2 : ℝ) ^ p)⁻¹ :=
    shapeRaw_entry_approx hn hK_nat hqInt_pos ha_ne hE hu_eq hq_eq
  have hE'_sub_eq : E' - (1 + ξ) • Es = Δ + ((n : ℝ) * ((2 : ℝ) ^ p)⁻¹) • 1 := by
    ext i j
    change ((eRawInt.getD i.val []).getD j.val 0 : ℝ) / (2 : ℝ) ^ p - ((1 + ξ) • Es) i j =
      ((shapeRawEntry n K qInt eInt uInt i.val j.val : ℝ) / (2 : ℝ) ^ p - ((1 + ξ) • Es) i j) +
        ((n : ℝ) * ((2 : ℝ) ^ p)⁻¹) * (if i = j then 1 else 0)
    dsimp only [eRawInt]; rw [getD_map_range _ [] i.isLt, getD_map_range _ 0 j.isLt]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Int.cast_add, Int.cast_natCast, mul_one, div_eq_mul_inv]; ring
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [hij, hne, ↓reduceIte, add_zero, mul_zero]
  have hEs_lo : ∀ v : Fin n → ℝ, R ^ 2 * (4 : ℝ)⁻¹ ^ (t + 1) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Es *ᵥ v) :=
    fun v => (by rw [pow_succ]; ring :
      R ^ 2 * (4 : ℝ)⁻¹ ^ (t + 1) * (v ⬝ᵥ v) =
        (4 : ℝ)⁻¹ * (R ^ 2 * (4 : ℝ)⁻¹ ^ t * (v ⬝ᵥ v))).trans_le
      ((mul_le_mul_of_nonneg_left (hlo v) (by norm_num)).trans
        (centralCutShape_quad_bounds hE ha_ne v).1)
  have h2n_le : 2 * (n : ℝ) * ((2 : ℝ) ^ p)⁻¹ ≤ ξ * (R ^ 2 * (4 : ℝ)⁻¹ ^ (t + 1)) := by
    have h1 : ((2 : ℝ) ^ (2 * T))⁻¹ ≤ R ^ 2 * (4 : ℝ)⁻¹ ^ (t + 1) := by
      have ha1 : ((2 : ℝ) ^ (2 * T))⁻¹ = (4 : ℝ)⁻¹ ^ T := by rw [pow_mul, inv_pow]; norm_num
      have ha2 : (4 : ℝ)⁻¹ ^ T ≤ (4 : ℝ)⁻¹ ^ (t + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) ht
      rw [ha1]; exact ha2.trans (le_mul_of_one_le_left (by positivity) (by nlinarith))
    have h2 : 2 * (n : ℝ) * ((2 : ℝ) ^ p)⁻¹ ≤ ξ * ((2 : ℝ) ^ (2 * T))⁻¹ := by
      have hbud := rounding_shape_budget hn hL
      have hp8 : (2 : ℝ) ^ p = (2 : ℝ) ^ (6 * T) * (2 : ℝ) ^ (2 * T) := by
        rw [← pow_add]; congr 1; dsimp only [p, ellPrec]; ring
      have h2nK : 2 * (n : ℝ) * ((2 : ℝ) ^ (6 * T))⁻¹ ≤ ξ := by
        dsimp only [ξ]; rw [← div_eq_mul_inv, inv_eq_one_div,
          div_le_div_iff₀ (by positivity) hK_pos]; linarith
      rw [hp8, mul_inv, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h2nK (by positivity)
    exact h2.trans (mul_le_mul_of_nonneg_left h1 hξ_pos.le)
  have hshift_quad : ∀ v : Fin n → ℝ,
      0 ≤ v ⬝ᵥ ((E' - (1 + ξ) • Es) *ᵥ v) ∧
        v ⬝ᵥ ((E' - (1 + ξ) • Es) *ᵥ v) ≤ ξ * (v ⬝ᵥ (Es *ᵥ v)) := fun v => by
    have hqΔ := abs_le.mp (entry_perturbation_quad Δ hΔ_bound v)
    have hqeq : v ⬝ᵥ ((E' - (1 + ξ) • Es) *ᵥ v) =
        v ⬝ᵥ (Δ *ᵥ v) + (n : ℝ) * ((2 : ℝ) ^ p)⁻¹ * (v ⬝ᵥ v) := by
      rw [hE'_sub_eq, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    have hvnn : 0 ≤ v ⬝ᵥ v := by
      simpa [dotProduct, ← sq] using
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (v j)
    refine ⟨by linarith [hqΔ.1], ?_⟩
    have hm := mul_le_mul_of_nonneg_right h2n_le hvnn
    have hm2 := mul_le_mul_of_nonneg_left (hEs_lo v) hξ_pos.le; linarith [hqΔ.2]
  have h1Es_pd : ((1 + ξ) • Es).PosDef := hEs.smul (by linarith)
  have h2Es_pd : ((1 + 2 * ξ) • Es).PosDef := hEs.smul (by linarith)
  have hlo_psd : (E' - (1 + ξ) • Es).PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hE'_sym.sub h1Es_pd.isHermitian.isSymm, fun v => by simpa using (hshift_quad v).1⟩
  have hE'_pd : E'.PosDef := posDef_iff_dotProduct_mulVec.mpr ⟨hE'_sym, fun v hv => by
    have h1 := h1Es_pd.dotProduct_mulVec_pos hv; have h2 := (hshift_quad v).1
    simp only [star_trivial, sub_mulVec, dotProduct_sub] at h1 h2 ⊢; linarith⟩
  have hhi_psd : ((1 + 2 * ξ) • Es - E').PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨h2Es_pd.isHermitian.isSymm.sub hE'_sym, fun v => by
      have h2 := (hshift_quad v).2; simp only [star_trivial, sub_mulVec, smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at h2 ⊢; linarith⟩
  have hE'_lo : ∀ v, R ^ 2 * (4 : ℝ)⁻¹ ^ (t + 1) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (E' *ᵥ v) := fun v => by
    have h1 := (hshift_quad v).1
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1
    have hEs_nn : 0 ≤ v ⬝ᵥ (Es *ᵥ v) := by simpa using hEs.posSemidef.dotProduct_mulVec_nonneg v
    linarith [hEs_lo v, mul_nonneg hξ_pos.le hEs_nn]
  have hE'_hi : ∀ v, v ⬝ᵥ (E' *ᵥ v) ≤ R ^ 2 * (4 : ℝ) ^ (t + 1) * (v ⬝ᵥ v) := fun v => by
    have h1 := (hshift_quad v).2
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1
    have hEs_ub := (centralCutShape_quad_bounds hE ha_ne v).2
    have hξ_small : ξ ≤ 1 / 64 := by
      dsimp only [ξ]; rw [inv_le_iff_one_le_mul₀ hK_pos]
      have hr : (64 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (by dsimp only [K, ellScale]; nlinarith)
      linarith
    have hEs_nn : 0 ≤ v ⬝ᵥ (Es *ᵥ v) := by simpa using hEs.posSemidef.dotProduct_mulVec_nonneg v
    have hEnn : 0 ≤ v ⬝ᵥ (E *ᵥ v) := by simpa using hE.posSemidef.dotProduct_mulVec_nonneg v
    have hstep_ub : v ⬝ᵥ (E' *ᵥ v) ≤ 4 * (v ⬝ᵥ (E *ᵥ v)) := by
      have hm := mul_le_mul (by linarith : 1 + 2 * ξ ≤ 33 / 32) hEs_ub hEs_nn (by norm_num)
      linarith
    linarith [hhi v, show 4 * (R ^ 2 * (4 : ℝ) ^ t * (v ⬝ᵥ v)) =
      R ^ 2 * (4 : ℝ) ^ (t + 1) * (v ⬝ᵥ v) by rw [pow_succ]; ring]
  have hE'_det : E'.det ≤ Real.exp (-((t + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1))) * R ^ (2 * n) := by
    have hd1 : E'.det ≤ (1 + 2 * ξ) ^ n * Es.det := by
      simpa [det_smul, Fintype.card_fin] using posDef_det_le hE'_pd h2Es_pd hhi_psd
    have h12_exp : (1 + 2 * ξ) ^ n ≤ Real.exp (1 / (2 * ((n : ℝ) + 1))) := by
      have hpow : (1 + 2 * ξ) ^ n ≤ Real.exp ((n : ℝ) * (2 * ξ)) := by
        rw [Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * ξ)]) n
      refine hpow.trans (Real.exp_le_exp.mpr ?_)
      have hKeq : (K : ℝ) = 16 * ((n : ℝ) + 1) ^ 2 := by dsimp only [K, ellScale]; push_cast; ring
      dsimp only [ξ]; rw [hKeq,
        show (n : ℝ) * (2 * (16 * ((n : ℝ) + 1) ^ 2)⁻¹) =
          (2 * (n : ℝ)) / (16 * ((n : ℝ) + 1) ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hd2 := det_centralCutShape_le hE ha_ne
    calc E'.det ≤ (1 + 2 * ξ) ^ n * Es.det := hd1
      _ ≤ Real.exp (1 / (2 * ((n : ℝ) + 1))) * (Real.exp (-1 / ((n : ℝ) + 1)) * E.det) :=
          mul_le_mul h12_exp hd2 hEs.det_pos.le (Real.exp_pos _).le
      _ ≤ Real.exp (1 / (2 * ((n : ℝ) + 1))) *
            (Real.exp (-1 / ((n : ℝ) + 1)) *
              (Real.exp (-(t : ℝ) / (2 * ((n : ℝ) + 1))) * R ^ (2 * n))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdet (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (-((t + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1))) * R ^ (2 * n) := by
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2; push_cast
          have hn1ne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn1ne]; ring
  have hc'_mid : ∀ i : Fin n,
      |c' i - (c i - (((n : ℝ) + 1) * s)⁻¹ * (E *ᵥ a) i)| ≤ ((2 : ℝ) ^ p)⁻¹ := fun i => by
    dsimp only [c', c, decodeVec, cRawInt]; rw [getD_map_range _ 0 i.isLt, hu_eq i]
    have hmid_eq : (((n : ℝ) + 1) * s)⁻¹ * ((uInt.getD i.val 0 : ℝ) / (2 : ℝ) ^ p) =
        (((uInt.getD i.val 0 * (2 : ℤ) ^ p : ℤ) : ℝ) / (cDen : ℝ)) / (2 : ℝ) ^ p := by
      have hcDp : (cDen : ℝ) ≠ 0 := (Int.cast_pos.mpr hcDen_pos).ne'
      have hcDeq : (cDen : ℝ) = ((n : ℝ) + 1) * (sNat : ℝ) := by dsimp only [cDen]; push_cast; rfl
      have hns : ((n : ℝ) + 1) * (sNat : ℝ) ≠ 0 := hcDeq ▸ hcDp
      dsimp only [s]; rw [hcDeq]; push_cast; field_simp [hp_pos.ne', hns]
    rw [hmid_eq, Int.cast_sub, sub_div, sub_sub_sub_cancel_left, ← sub_div, abs_div,
      abs_of_pos hp_pos, abs_sub_comm, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (abs_ediv_sub_div_le_one _ hcDen_pos) hp_pos.le
  have hE'_sub : intPolyhedron n rows rhs ⊆ ellipsoid E' c' := fun x hx =>
    rounded_center_containment hn hL ht hE hE'_pd ha_ne hs_pos hrel_s hc'_mid hlo hlo_psd
      (hsub hx) (hax_le x hx)
  obtain ⟨hc_bd, hE_bd⟩ :=
    mat_center_entry_bounds hE'_pd (by positivity : 0 ≤ R) (hball hx₀) (hE'_sub hx₀) hE'_hi
  have hM_sq : R ^ 2 * (4 : ℝ) ^ (t + 1) = ((2 : ℝ) ^ (L + (t + 1))) ^ 2 := by
    simp only [R, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
  have hc_ub : R + √(R ^ 2 * (4 : ℝ) ^ (t + 1)) ≤ (2 : ℝ) ^ (L + (t + 1) + 1) := by
    have h1 := (congrArg Real.sqrt hM_sq).trans (Real.sqrt_sq (by positivity))
    have h2 : R ≤ (2 : ℝ) ^ (L + (t + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [h1, pow_succ (2 : ℝ)]; linarith
  let capC : ℤ := (2 : ℤ) ^ ellCenterCap n L; let capE : ℤ := (2 : ℤ) ^ ellShapeCap n L
  have hcClamp : ((List.range n).map fun i =>
      clampInt capC (cInt.getD i 0 - (uInt.getD i 0 * (2 : ℤ) ^ p) / cDen)) = cRawInt := by
    refine List.map_congr_left fun i hi => clampInt_eq_self ?_
    have hilt : i < n := List.mem_range.mp hi; have hci := (hc_bd ⟨i, hilt⟩).trans hc_ub
    dsimp only [c', decodeVec, cRawInt] at hci
    rw [getD_map_range _ 0 hilt, abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos, ← pow_add] at hci
    exact_mod_cast hci.trans (pow_le_pow_right₀ (n := ellCenterCap n L)
      (by norm_num) (by dsimp only [ellCenterCap]; omega))
  have heClamp : ((List.range n).map fun i => (List.range n).map fun j =>
      clampInt capE (shapeRawEntry n K qInt eInt uInt i j + if i = j then (n : ℤ) else 0)) =
      eRawInt := by
    refine List.map_congr_left fun i hi => List.map_congr_left fun j hj => clampInt_eq_self ?_
    have hilt : i < n := List.mem_range.mp hi; have hjlt : j < n := List.mem_range.mp hj
    have heij := (hE_bd ⟨i, hilt⟩ ⟨j, hjlt⟩).trans_eq (show _ = (2 : ℝ) ^ (2 * L + 2 * (t + 1))
      by rw [hM_sq, ← pow_mul]; congr 1; ring)
    dsimp only [E', decodeMat, eRawInt, of_apply] at heij
    rw [getD_map_range _ [] hilt, getD_map_range _ 0 hjlt, abs_div, abs_of_pos hp_pos,
      div_le_iff₀ hp_pos, ← pow_add] at heij
    exact_mod_cast heij.trans (pow_le_pow_right₀ (n := ellShapeCap n L)
      (by norm_num) (by dsimp only [ellShapeCap]; omega))
  have hstep_eq : ellStep n L rows rhs st = (false, (cRawInt, eRawInt)) := by
    have hq_not_le : ¬ qInt ≤ 0 := not_le.mpr hqInt_pos
    simp only [ellStep, hst1f, Bool.false_eq_true, ↓reduceIte,
      show violatedRows n (ellPrec n L) rows rhs st.2.1 = viol from rfl, hviol,
      show intDot n (rows.getD (viol.getD 0 0) [])
        ((List.range n).map fun i => intDot n (st.2.2.getD i []) (rows.getD (viol.getD 0 0) [])) =
        qInt from rfl, hq_not_le,
      show (qInt.toNat * ((2 : ℤ) ^ ellPrec n L).toNat).sqrt = sNat from rfl, hsNat_ne]
    exact Prod.ext rfl (Prod.ext hcClamp heClamp)
  rw [hstep_eq]; dsimp only [EllValid]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨heRaw_sym, hE'_pd, hE'_sub, hE'_lo, hE'_hi, hE'_det⟩
/-- **Completeness of the rounded ellipsoid decision procedure**: if $n \ge 1$, $L \ge 1$, and
`intPolyhedron n rows rhs` is contained in $B(0, 2^L)$ and contains a closed Euclidean ball
$B(z, 2^{-L})$, then `decideRoundedEllipsoid n L rows rhs = true`. -/
theorem decideRoundedEllipsoid_complete {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (rows : List (List ℤ)) (rhs : List ℤ)
    (houter : intPolyhedron n rows rhs ⊆ {x | x ⬝ᵥ x ≤ ((2 : ℝ) ^ L) ^ 2})
    {z : Fin n → ℝ}
    (hinner : {x : Fin n → ℝ | (x - z) ⬝ᵥ (x - z) ≤ (((2 : ℝ) ^ L)⁻¹) ^ 2} ⊆
      intPolyhedron n rows rhs) :
    decideRoundedEllipsoid n L rows rhs = true := by
  have hz : z ∈ intPolyhedron n rows rhs := hinner (by simp); have hne0 : n ≠ 0 := by omega
  dsimp only [decideRoundedEllipsoid]; simp only [hne0, ↓reduceIte]; set T := ellSteps n L
  have hfold : ∀ k ≤ T,
      EllValid n L rows rhs k
        ((List.range k).foldl (fun st _ => ellStep n L rows rhs st) (ellInit n L)) := by
    intro k hk
    induction k with
    | zero => exact ellValid_init rows rhs houter
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ellValid_step hn hL rows rhs hz houter (by omega) (ih (by omega))
  set stT := (List.range T).foldl (fun st _ => ellStep n L rows rhs st) (ellInit n L)
  have hT := hfold T le_rfl
  by_cases h1 : stT.1 = true
  · exact h1
  exfalso
  have h1f : stT.1 = false := Bool.eq_false_iff.mpr h1
  unfold EllValid at hT
  have hT' : stT.1 = false := h1f; rw [hT'] at hT; simp only [Bool.false_eq_true, ↓reduceIte] at hT
  obtain ⟨_, hE, hsub, _, _, hdet⟩ := hT
  set R : ℝ := (2 : ℝ) ^ L; set r : ℝ := R⁻¹
  have hr_pos : 0 < r := by positivity
  have hball_sub : ellipsoid ((r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) z ⊆
      ellipsoid (decodeMat n (ellPrec n L) stT.2.2) (decodeVec n (ellPrec n L) stT.2.1) := by
    rw [ellipsoid_sq_smul_one hr_pos.ne' z]; exact hinner.trans hsub
  have hvol : volume (ellipsoid ((r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) z) ≤
      volume (ellipsoid (decodeMat n (ellPrec n L) stT.2.2)
        (decodeVec n (ellPrec n L) stT.2.1)) := measure_mono hball_sub
  rw [volume_ellipsoid_sq_smul_one hr_pos z, volume_ellipsoid hE, Fintype.card_fin] at hvol
  have hofR := (ENNReal.mul_le_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
    volume_ellipsoid_one_zero_lt_top.ne).mp hvol
  have hr_le : r ^ n ≤ √(decodeMat n (ellPrec n L) stT.2.2).det :=
    (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hofR
  have hr2_le : r ^ (2 * n) ≤ (decodeMat n (ellPrec n L) stT.2.2).det := by
    have hsq := mul_le_mul hr_le hr_le (by positivity) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt hE.det_pos.le, ← pow_add, ← two_mul] at hsq
  have hexp_eq : -(T : ℝ) / (2 * ((n : ℝ) + 1)) = -((4 * n * L : ℕ) : ℝ) := by
    dsimp only [T, ellSteps]; push_cast; have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  rw [hexp_eq] at hdet
  have hlt : Real.exp (-((4 * n * L : ℕ) : ℝ)) * R ^ (2 * n) < r ^ (2 * n) := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
    have hpow : (2 : ℝ) ^ (4 * n * L) < Real.exp ((4 * n * L : ℕ) : ℝ) := by
      have hexp1 : Real.exp ((4 * n * L : ℕ) : ℝ) = Real.exp 1 ^ (4 * n * L) := by
        rw [← Real.exp_natCast_mul, mul_one]
      rw [hexp1]; have hne : 4 * n * L ≠ 0 := Nat.pos_iff_ne_zero.mp (by positivity)
      exact pow_lt_pow_left₀ h2e (by norm_num) hne
    have hRpow : R ^ (2 * n) * R ^ (2 * n) = (2 : ℝ) ^ (4 * n * L) := by
      dsimp only [R]; rw [← pow_add, ← pow_mul]; congr 1; ring
    have hrpow : r ^ (2 * n) = 1 / R ^ (2 * n) := by dsimp only [r]; rw [inv_pow, inv_eq_one_div]
    rw [hrpow, Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (by positivity), mul_assoc, hRpow,
      one_div_mul_eq_div, div_lt_iff₀ (Real.exp_pos _), one_mul]
    exact hpow
  linarith
/-! ### Polynomial-time computability -/
private def EllStateBounded (n L : ℕ) (st : EllState) : Prop :=
  st.2.1.length = n ∧ (∀ z ∈ st.2.1, |z| ≤ (2 : ℤ) ^ ellCenterCap n L) ∧
  st.2.2.length = n ∧ ∀ row ∈ st.2.2, row.length = n ∧ ∀ z ∈ row, |z| ≤ (2 : ℤ) ^ ellShapeCap n L
private theorem ellStateBounded_init (n L : ℕ) : EllStateBounded n L (ellInit n L) := by
  dsimp only [EllStateBounded, ellInit]
  refine ⟨by simp, fun z hz => by rw [List.eq_of_mem_replicate hz, abs_zero]; positivity,
    by simp, fun row hrow => ?_⟩
  rcases List.mem_map.mp hrow with ⟨i, _, rfl⟩
  refine ⟨by simp, fun z hz => ?_⟩
  rcases List.mem_map.mp hz with ⟨j, _, rfl⟩
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp only [ellShapeCap]; omega)
  · rw [abs_zero]; positivity
private theorem ellStateBounded_step (n L : ℕ) (rows : List (List ℤ)) (rhs : List ℤ)
    {st : EllState} (h : EllStateBounded n L st) :
    EllStateBounded n L (ellStep n L rows rhs st) := by
  dsimp only [ellStep]; split_ifs <;> try exact h
  refine ⟨by simp, fun z hz => by
    rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact clampInt_abs_le (by positivity) _,
    by simp, fun row hrow => ?_⟩
  rcases List.mem_map.mp hrow with ⟨_, _, rfl⟩
  exact ⟨by simp, fun z hz => by
    rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact clampInt_abs_le (by positivity) _⟩
private def packState (n : ℕ) (st : EllState) : List Bool :=
  encodeFramedBoolLists <| ((if st.1 then (1 : ℤ) else 0) ::
    ((List.range n).map fun i => st.2.1.getD i 0) ++
    ((List.range (n * n)).map fun k => (st.2.2.getD (k / n) []).getD (k % n) 0)).map
      encodeSignedBinaryInt
private def rawToSignedInt (w : List Bool) : ℤ :=
  if w.length = 0 then 0 else if w.headD false then -(ofBinaryBits w.tail : ℤ)
  else (ofBinaryBits w.tail : ℤ)
private theorem rawToSignedInt_encodeSignedBinaryInt (z : ℤ) :
    rawToSignedInt (encodeSignedBinaryInt z) = z := by
  by_cases hz : z = 0
  · subst hz; simp [rawToSignedInt]
  · simp only [encodeSignedBinaryInt_def, hz, ↓reduceIte, rawToSignedInt, List.length_cons,
      Nat.add_one_ne_zero, List.headD_cons, List.tail_cons, ofBinaryBits_encodeBinaryNat]
    by_cases hlt : z < 0
    · simp only [hlt, decide_true, ↓reduceIte]
      have : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (le_of_lt hlt); omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (not_lt.mp hlt); omega
private theorem rawExtractBits_encodeFramedBoolLists (ls : List (List Bool)) (k : ℕ) :
    rawExtractBits (encodeFramedBoolLists ls) k = ls.getD k [] := by
  have hr : ∀ L j, rawDelimCount L j = framedDelimCount L j := fun L j => by
    rw [rawDelimCount_def, framedDelimCount_def]
  rw [rawExtractBits_def]; simpa only [hr] using framedGetD_encodeFramedBoolLists ls k
private def unpackState (n : ℕ) (raw : List Bool) : EllState :=
  (!decide (rawToSignedInt (rawExtractBits raw 0) = 0),
    ((List.range n).map fun i => rawToSignedInt (rawExtractBits raw (1 + i)),
     (List.range n).map fun i => (List.range n).map fun j =>
       rawToSignedInt (rawExtractBits raw (1 + n + (i * n + j)))))
private theorem unpackState_packState {n L : ℕ} {st : EllState} (h : EllStateBounded n L st) :
    unpackState n (packState n st) = st := by
  obtain ⟨hcl, _, hel, heb⟩ := h; rcases st with ⟨b, c, e⟩
  dsimp only [EllStateBounded] at hcl hel heb
  set xs : List ℤ := (if b then (1 : ℤ) else 0) :: ((List.range n).map fun i => c.getD i 0) ++
    ((List.range (n * n)).map fun k => (e.getD (k / n) []).getD (k % n) 0)
  have hlen_xs : xs.length = 1 + n + n * n := by simp [xs]; omega
  have hget : ∀ k (hk : k < xs.length),
      rawToSignedInt (rawExtractBits (packState n (b, c, e)) k) = xs[k]'hk := fun k hk => by
    unfold packState
    have hmk : k < (xs.map encodeSignedBinaryInt).length := by rw [List.length_map]; exact hk
    rw [rawExtractBits_encodeFramedBoolLists, List.getD_eq_getElem _ _ hmk, List.getElem_map,
      rawToSignedInt_encodeSignedBinaryInt]
  ext1
  · dsimp only [unpackState]; rw [hget 0 (by omega)]; cases b <;> simp [xs]
  · ext1
    · refine List.ext_getElem (by simp [unpackState, hcl]) fun i hi₁ _ => ?_
      have hi : i < n := by simpa [unpackState] using hi₁
      simp only [unpackState, List.getElem_map, List.getElem_range]
      rw [hget (1 + i) (by omega)]
      simp only [xs, List.cons_append, show 1 + i = i + 1 by omega, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp [hi]), List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ (by omega)]
    · refine List.ext_getElem (by simp [unpackState, hel]) fun i hi₁ _ => ?_
      have hi : i < n := by simpa [unpackState] using hi₁
      have hrow : (e[i]'(by omega)).length = n := (heb _ (List.getElem_mem (by omega))).1
      simp only [unpackState, List.getElem_map, List.getElem_range]
      refine List.ext_getElem (by simp [hrow]) fun j hj₁ _ => ?_
      have hj : j < n := by simpa using hj₁
      have hkn : i * n + j < n * n := by nlinarith
      simp only [List.getElem_map, List.getElem_range]; rw [hget (1 + n + (i * n + j)) (by omega)]
      simp only [xs, List.cons_append, show 1 + n + (i * n + j) = (n + (i * n + j)) + 1 by omega,
        List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left,
        List.getElem_map, List.getElem_range]
      rw [show (i * n + j) / n = i by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt hj, Nat.zero_add],
        show (i * n + j) % n = j by rw [Nat.add_comm, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hj],
        List.getD_eq_getElem e [] (by omega), List.getD_eq_getElem (e[i]'(by omega)) 0 (by omega)]
private theorem length_packState_le {n L : ℕ} {st : EllState} (h : EllStateBounded n L st) :
    (packState n st).length ≤
      (1 + n + n * n) * (2 * (ellCenterCap n L + ellShapeCap n L + 2) + 2) := by
  obtain ⟨hcl, hcb, hel, heb⟩ := h; unfold packState; rw [length_encodeFramedBoolLists]
  set E := ellCenterCap n L + ellShapeCap n L
  have hsum : ∀ ls : List ℤ, (∀ z ∈ ls, |z| ≤ (2 : ℤ) ^ E) →
      2 * ((ls.map encodeSignedBinaryInt).map List.length).sum +
        2 * (ls.map encodeSignedBinaryInt).length ≤ ls.length * (2 * (E + 2) + 2) :=
      fun ls hls => by
    induction ls with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := length_encodeSignedBinaryInt_le a
      have ha : a.natAbs ≤ 2 ^ E := Int.ofNat_le.mp (by
        have := hls a List.mem_cons_self; rwa [Int.natCast_natAbs])
      have hlog : Nat.log 2 a.natAbs ≤ E :=
        (Nat.log_mono_right ha).trans (by rw [Nat.log_pow (by decide)])
      have ht := ih fun x hx => hls x (List.mem_cons_of_mem _ hx); omega
  have hlen_l : ((if st.1 then (1 : ℤ) else 0) :: ((List.range n).map fun i => st.2.1.getD i 0) ++
      ((List.range (n * n)).map fun k => (st.2.2.getD (k / n) []).getD (k % n) 0)).length =
      1 + n + n * n := by simp; omega
  refine (hsum _ fun z hz => ?_).trans (by rw [hlen_l])
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hz
  rcases hz with (rfl | ⟨i, hi, rfl⟩) | ⟨k, hk, rfl⟩
  · cases st.1 <;> simp only [↓reduceIte, Bool.false_eq_true, abs_zero, abs_one]
    · positivity
    · exact one_le_pow₀ (by norm_num)
  · rw [List.getD_eq_getElem _ _ (by omega)]
    exact (hcb _ (List.getElem_mem (by omega))).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  · have hn_pos : 0 < n := by by_contra h0; simp [show n = 0 by omega] at hk
    have hdiv : k / n < n := Nat.div_lt_of_lt_mul hk
    have hmod : k % n < n := Nat.mod_lt k hn_pos
    have hdiv' : k / n < st.2.2.length := by omega
    rw [List.getD_eq_getElem st.2.2 [] hdiv']
    have hrow := heb (st.2.2[k / n]'hdiv') (List.getElem_mem hdiv')
    have hmod' : k % n < (st.2.2[k / n]'hdiv').length := by omega
    rw [List.getD_eq_getElem (st.2.2[k / n]'hdiv') 0 hmod']
    exact (hrow.2 _ (List.getElem_mem hmod')).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
section PolyTime
private theorem encList_bridge {α : Type} (enc : α ↪ List Bool) :
    HasCslibEncoding (fun xs : List α => encodeFramedBoolLists (xs.map enc)) (encList enc) :=
  HasCslibEncoding.of_framedList fun xs => by simp [encodeFramedBoolLists_def, List.flatMap_map]
private theorem encList_length_poly {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (encList enc) unaryUnit List.length :=
  (encList_bridge enc).of_cslib.comp
    (computableInPolyTime_reencode_along computableInPolyTime_framedBoolLists_length
      (List.map enc) (fun _ => rfl) (fun xs => by simp))
private theorem encList_getD_poly {α : Type} (enc : α ↪ List Bool) (d : α) :
    ComputableInPolyTime (encodeProdList (encList enc) unaryUnit) enc
      (fun p : List α × ℕ => p.1.getD p.2 d) := by
  have hraw : ComputableInPolyTime (encodeProdList (encList enc) unaryUnit)
      (id : List Bool → List Bool) (fun p : List α × ℕ => (p.1.map enc).getD p.2 []) :=
    ((pfst.comp (encList_bridge enc).of_cslib).prodMk psnd).comp
      (computableInPolyTime_reencode_along computableInPolyTime_framedBoolLists_getD
        (fun p : List α × ℕ => (p.1.map enc, p.2))
        (fun ⟨_, _⟩ => by simp [encodeProdList_apply]) (fun _ => rfl))
  exact computableInPolyTime_of_encode_eq
    (ComputableInPolyTime.ite (plt psnd (pfst.comp (encList_length_poly enc))) hraw
      (pconst (enc d))) fun p => by
      dsimp only [Function.comp_apply, id_eq]; by_cases h : p.2 < p.1.length <;> simp [h]
private theorem encList_build {α β αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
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
    fun x => by simp [List.map_map, Function.comp_def]).comp (encList_bridge enc).to_cslib
private theorem signed_to_binInt :
    ComputableInPolyTime encodeSignedBinaryInt encodeBinaryInt id :=
  computableInPolyTime_reencode_along
    (ComputableInPolyTime.ite (peq (plen (computableInPolyTime_id _)) (pconst 0))
      (pconst [false]) (computableInPolyTime_id _))
    encodeSignedBinaryInt (fun _ => rfl) fun z => by
      by_cases hz : z = 0
      · subst hz; simp
      · simp [encodeSignedBinaryInt_def, encodeBinaryInt_def, hz]
private theorem binInt_to_signed :
    ComputableInPolyTime encodeBinaryInt encodeSignedBinaryInt id := by
  have hid := computableInPolyTime_id (id : List Bool → List Bool)
  exact computableInPolyTime_reencode_along
    (ComputableInPolyTime.ite ((peq (plen hid) (pconst 1)).and (pget_d hid (pconst 0)).not)
      (pconst []) hid)
    encodeBinaryInt (fun _ => rfl) fun z => by
      by_cases hz : z = 0
      · subst hz; simp
      · have hpos : 0 < (encodeBinaryNat z.natAbs).length := by
          by_contra hc
          exact hz (Int.natAbs_eq_zero.mp ((length_encodeBinaryNat_eq_zero_iff _).mp (by omega)))
        simp [encodeSignedBinaryInt_def, encodeBinaryInt_def, hz]
private theorem rawToSignedInt_poly :
    ComputableInPolyTime (id : List Bool → List Bool) encodeSignedBinaryInt rawToSignedInt := by
  have hid := computableInPolyTime_id (id : List Bool → List Bool)
  have hmag := (computableInPolyTime_list_tail.comp computableInPolyTime_ofBinaryBits).comp
    computableInPolyTime_natCast_int
  exact (ComputableInPolyTime.ite (peq (plen hid) (pconst 0)) (pconst (0 : ℤ))
    (ComputableInPolyTime.ite computableInPolyTime_list_headD
      (hmag.comp computableInPolyTime_neg_int) hmag)).of_eq fun _ => by
        simp only [rawToSignedInt, Function.comp_apply, id_eq, decide_eq_true_eq]
private theorem binary_sqrt_poly :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNat Nat.sqrt :=
  (PaperLib.Optimization.computableInPolyTime_isqrtBounded
    computableInPolyTime_binary_bitLength (computableInPolyTime_id encodeBinaryNat)).of_eq fun n =>
      PaperLib.Optimization.isqrtBounded_eq_sqrt
        ((lt_two_pow_length_encodeBinaryNat n).trans_le (Nat.pow_le_pow_left (by decide) _))
private theorem pIntDot {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n : α → ℕ} {u v : α → List ℤ} (hn : ComputableInPolyTime ea unaryUnit n)
    (hu : ComputableInPolyTime ea (encList encSignedInt) u)
    (hv : ComputableInPolyTime ea (encList encSignedInt) v) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x => intDot (n x) (u x) (v x)) := by
  have hterm := ((((pfst.comp hu).prodMk psnd).comp (encList_getD_poly encSignedInt 0)).prodMk
    (((pfst.comp hv).prodMk psnd).comp (encList_getD_poly encSignedInt 0))).comp
      computableInPolyTime_mul_int
  have hlist : ComputableInPolyTime ea encodeBinaryIntList
      (fun x => (List.range (n x)).map fun j => (u x).getD j 0 * (v x).getD j 0) :=
    computableInPolyTime_of_encode_eq (computableInPolyTime_framedBoolLists_build hn
      (computableInPolyTime_of_encode_eq (hterm.comp signed_to_binInt) fun _ => rfl))
      fun x => by rw [encodeBinaryIntList_def, List.map_map]; rfl
  exact (hlist.comp computableInPolyTime_binaryIntList_sum).comp binInt_to_signed
private theorem pTwoPowS {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x => (2 : ℤ) ^ f x) :=
  ((hf.comp computableInPolyTime_two_pow_unary_to_binary).comp
    computableInPolyTime_natCast_int).of_eq fun _ => by simp
private theorem pClamp {α αΓ : Type} {ea : α → List αΓ} {cap z : α → ℤ}
    (hcap : ComputableInPolyTime ea encodeSignedBinaryInt cap)
    (hz : ComputableInPolyTime ea encodeSignedBinaryInt z) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x => clampInt (cap x) (z x)) :=
  (ComputableInPolyTime.ite ((hcap.prodMk hz).comp computableInPolyTime_lt_int) hcap
    (ComputableInPolyTime.ite ((hz.prodMk (hcap.comp computableInPolyTime_neg_int)).comp
      computableInPolyTime_lt_int) (hcap.comp computableInPolyTime_neg_int) hz)).of_eq fun _ => by
        simp only [clampInt, Function.comp_apply, decide_eq_true_eq]
private theorem firstFilter_eq_count (P : ℕ → Bool) : ∀ m : ℕ,
    ((List.range m).filter P).getD 0 0 = if !(List.range m).any P then 0
      else ((List.range m).filter fun i => (List.range (i + 1)).all fun j => !P j).length
  | 0 => by simp
  | m + 1 => by
    have ih := firstFilter_eq_count P m
    rw [List.range_succ, List.filter_append, List.any_append]
    by_cases hany : (List.range m).any P
    · have hne : (List.range m).filter P ≠ [] := fun hnil => by
        rcases List.any_eq_true.mp hany with ⟨j, hj, hpj⟩
        exact absurd (List.filter_eq_nil_iff.mp hnil j hj) (by simp [hpj])
      have hget : (((List.range m).filter P) ++ ([m].filter P)).getD 0 0 =
          ((List.range m).filter P).getD 0 0 := by cases h : (List.range m).filter P <;> simp_all
      have hallm : ((List.range (m + 1)).all fun j => !P j) = false := by
        rcases List.any_eq_true.mp hany with ⟨j, hj, hpj⟩; rw [List.all_eq_false]
        exact ⟨j, List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hj)), by simp [hpj]⟩
      rw [hget, ih]
      simp only [hany, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.filter_append, List.filter_cons, hallm, List.filter_nil, List.append_nil]
    · have hfl : (List.range m).any P = false := Bool.eq_false_iff.mpr hany
      have hnil : (List.range m).filter P = [] := List.filter_eq_nil_iff.mpr fun j hj => by
        simp [List.any_eq_false.mp hfl j hj]
      rw [hnil, List.nil_append, hfl, Bool.false_or]
      cases hpm : P m
      · simp [hpm]
      · have h1 : (List.range m).filter (fun i => (List.range (i + 1)).all fun j => !P j) =
            List.range m := List.filter_eq_self.mpr fun i hi => List.all_eq_true.mpr fun j hj => by
          have hj' : j < m := lt_of_lt_of_le (List.mem_range.mp hj) (List.mem_range.mp hi)
          simp [List.any_eq_false.mp hfl j (List.mem_range.mpr hj')]
        have h2 : ((List.range (m + 1)).all fun j => !P j) = false := by
          rw [List.all_eq_false]; exact ⟨m, List.mem_range.mpr (Nat.lt_succ_self m), by simp [hpm]⟩
        simp only [List.filter_cons, hpm, ↓reduceIte, List.filter_nil, List.getD_cons_zero,
          List.any_cons, Bool.true_or, Bool.not_true, Bool.false_eq_true, List.filter_append,
          h1, h2, List.append_nil, List.length_range]
private theorem pPackState {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n : α → ℕ} {f : α → Bool} {c : α → List ℤ} {e : α → List (List ℤ)}
    (hn : ComputableInPolyTime ea unaryUnit n) (hf : ComputableInPolyTime ea encodeBool f)
    (hc : ComputableInPolyTime ea (encList encSignedInt) c)
    (he : ComputableInPolyTime ea (encList (encList encSignedInt)) e) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x => packState (n x) (f x, (c x, e x))) := by
  have hk := psub psnd (padd (pconst 1) (pfst.comp hn))
  have hent := ((((pfst.comp he).prodMk (pdiv hk (pfst.comp hn))).comp
    (encList_getD_poly (encList encSignedInt) [])).prodMk (pmod hk (pfst.comp hn))).comp
      (encList_getD_poly encSignedInt 0)
  have hitem : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeSignedBinaryInt
      (fun q : α × ℕ => if q.2 = 0 then (if f q.1 then (1 : ℤ) else 0)
        else if q.2 < 1 + n q.1 then (c q.1).getD (q.2 - 1) 0
        else ((e q.1).getD ((q.2 - (1 + n q.1)) / n q.1) []).getD
          ((q.2 - (1 + n q.1)) % n q.1) 0) :=
    (ComputableInPolyTime.ite (peq psnd (pconst 0))
      (ComputableInPolyTime.ite (pfst.comp hf) (pconst (1 : ℤ)) (pconst (0 : ℤ)))
      (ComputableInPolyTime.ite (plt psnd (padd (pconst 1) (pfst.comp hn)))
        (((pfst.comp hc).prodMk (psub psnd (pconst 1))).comp (encList_getD_poly encSignedInt 0))
        hent)).of_eq fun _ => by simp only [Function.comp_apply, decide_eq_true_eq]
  have hraw : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun q : α × ℕ => encodeSignedBinaryInt (if q.2 = 0 then (if f q.1 then (1 : ℤ) else 0)
        else if q.2 < 1 + n q.1 then (c q.1).getD (q.2 - 1) 0
        else ((e q.1).getD ((q.2 - (1 + n q.1)) / n q.1) []).getD
          ((q.2 - (1 + n q.1)) % n q.1) 0)) :=
    computableInPolyTime_of_encode_eq hitem fun _ => rfl
  refine (computableInPolyTime_framedBoolLists_build (padd (padd (pconst 1) hn) (pmul hn hn))
    hraw).of_eq fun x => ?_
  unfold packState; congr 1
  rw [show (List.range (1 + n x + n x * n x)).map (fun i => encodeSignedBinaryInt _) =
      ((List.range (1 + n x + n x * n x)).map fun i =>
        if i = 0 then if f x then (1 : ℤ) else 0 else if i < 1 + n x then (c x).getD (i - 1) 0
        else ((e x).getD ((i - (1 + n x)) / n x) []).getD ((i - (1 + n x)) % n x) 0).map
      encodeSignedBinaryInt by rw [List.map_map]; rfl]
  congr 1
  refine List.ext_getElem (by simp; omega) fun idx h1 _ => ?_
  have hidx : idx < 1 + n x + n x * n x := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, List.cons_append]
  cases idx with
  | zero => simp
  | succ idx' =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, List.getElem_cons_succ]
    by_cases hlt : idx' < n x
    · simp only [show idx' + 1 < 1 + n x by omega, ↓reduceIte, show idx' + 1 - 1 = idx' by omega]
      rw [List.getElem_append_left (by simp [hlt])]
      simp only [List.getElem_map, List.getElem_range]
    · simp only [show ¬ (idx' + 1 < 1 + n x) by omega, ↓reduceIte,
        show idx' + 1 - (1 + n x) = idx' - n x by omega]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
private def ellStepArgs (q : (((ℕ × ℕ) × (List (List ℤ) × List ℤ)) × ℕ) × List Bool) :=
  let n := q.1.1.1.1; let L := q.1.1.1.2; let rows := q.1.1.2.1; let rhs := q.1.1.2.2
  let st := unpackState n q.2; let viol := violatedRows n (ellPrec n L) rows rhs st.2.1
  let aInt := rows.getD (viol.getD 0 0) []
  let uInt := (List.range n).map fun i => intDot n (st.2.2.getD i []) aInt
  let qInt := intDot n aInt uInt
  (aInt, uInt, qInt, (qInt.toNat * ((2 : ℤ) ^ ellPrec n L).toNat).sqrt)
private theorem ellStep_raw_poly :
    let eInp := encodeProdList (encodeProdList unaryUnit unaryUnit)
      (encodeProdList (encList (encList encSignedInt)) (encList encSignedInt))
    ComputableInPolyTime
      (encodeProdList (encodeProdList eInp unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun q : (((ℕ × ℕ) × (List (List ℤ) × List ℤ)) × ℕ) × List Bool =>
        packState q.1.1.1.1 (ellStep q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2
          (unpackState q.1.1.1.1 q.2))) := by
  let eInp := encodeProdList (encodeProdList unaryUnit unaryUnit)
    (encodeProdList (encList (encList encSignedInt)) (encList encSignedInt))
  let eQ := encodeProdList (encodeProdList eInp unaryUnit) (id : List Bool → List Bool)
  have hn : ComputableInPolyTime eQ unaryUnit (fun q => q.1.1.1.1) :=
    pfst.comp (pfst.comp (pfst.comp pfst))
  have hL : ComputableInPolyTime eQ unaryUnit (fun q => q.1.1.1.2) :=
    pfst.comp (pfst.comp (pfst.comp psnd))
  have hrows : ComputableInPolyTime eQ (encList (encList encSignedInt)) (fun q => q.1.1.2.1) :=
    pfst.comp (pfst.comp (psnd.comp pfst))
  have hrhs : ComputableInPolyTime eQ (encList encSignedInt) (fun q => q.1.1.2.2) :=
    pfst.comp (pfst.comp (psnd.comp psnd))
  have hraw : ComputableInPolyTime eQ (id : List Bool → List Bool) (fun q => q.2) := psnd
  have hfound : ComputableInPolyTime eQ encodeBool (fun q => (unpackState q.1.1.1.1 q.2).1) :=
    ((((hraw.prodMk (pconst 0)).comp computableInPolyTime_rawExtractBits).comp
      rawToSignedInt_poly |>.comp signed_to_binInt).prodMk (pconst (0 : ℤ))).comp
      computableInPolyTime_binaryInt_eq |>.not
  have hcInt : ComputableInPolyTime eQ (encList encSignedInt)
      (fun q => (unpackState q.1.1.1.1 q.2).2.1) :=
    encList_build encSignedInt hn
      ((((pfst.comp hraw).prodMk (padd (pconst 1) psnd)).comp
        computableInPolyTime_rawExtractBits).comp rawToSignedInt_poly)
  have heInt : ComputableInPolyTime eQ (encList (encList encSignedInt))
      (fun q => (unpackState q.1.1.1.1 q.2).2.2) :=
    encList_build (encList encSignedInt) hn (encList_build encSignedInt (pfst.comp hn)
      ((((pfst.comp (pfst.comp hraw)).prodMk
        (padd (padd (pconst 1) (pfst.comp (pfst.comp hn)))
          (padd (pmul (pfst.comp psnd) (pfst.comp (pfst.comp hn))) psnd))).comp
        computableInPolyTime_rawExtractBits).comp rawToSignedInt_poly))
  have hT : ComputableInPolyTime eQ unaryUnit (fun q => ellSteps q.1.1.1.1 q.1.1.1.2) :=
    pmul (pmul (pmul (pconst 8) hn) (padd hn (pconst 1))) hL
  have hp : ComputableInPolyTime eQ unaryUnit (fun q => ellPrec q.1.1.1.1 q.1.1.1.2) :=
    pmul (pconst 8) hT
  have h2p : ComputableInPolyTime eQ encodeSignedBinaryInt
      (fun q => (2 : ℤ) ^ ellPrec q.1.1.1.1 q.1.1.1.2) := pTwoPowS hp
  have hrowsLen := hrows.comp (encList_length_poly (encList encSignedInt))
  have hvisPred : ComputableInPolyTime (encodeProdList eQ unaryUnit) encodeBool
      (fun r => decide (r.1.1.1.2.2.getD r.2 0 * (2 : ℤ) ^ ellPrec r.1.1.1.1.1 r.1.1.1.1.2 <
        intDot r.1.1.1.1.1 (r.1.1.1.2.1.getD r.2 []) (unpackState r.1.1.1.1.1 r.1.2).2.1)) :=
    (((((pfst.comp hrhs).prodMk psnd).comp (encList_getD_poly encSignedInt 0)).prodMk
      (pfst.comp h2p)).comp computableInPolyTime_mul_int |>.prodMk
      (pIntDot (pfst.comp hn)
        (((pfst.comp hrows).prodMk psnd).comp (encList_getD_poly (encList encSignedInt) []))
        (pfst.comp hcInt))).comp computableInPolyTime_lt_int
  have hnoViol := (hrowsLen.exists_lt hvisPred).not
  have hfirstViol : ComputableInPolyTime eQ unaryUnit
      (fun q => (violatedRows q.1.1.1.1 (ellPrec q.1.1.1.1 q.1.1.1.2)
        q.1.1.2.1 q.1.1.2.2 (unpackState q.1.1.1.1 q.2).2.1).getD 0 0) :=
    (ComputableInPolyTime.ite hnoViol (pconst 0)
      (hrowsLen.count_lt ((padd psnd (pconst 1)).forall_lt
        ((((pfst.comp pfst).prodMk psnd).comp hvisPred).not)))).of_eq fun q =>
      (firstFilter_eq_count _ q.1.1.2.1.length).symm
  have haInt : ComputableInPolyTime eQ (encList encSignedInt) (fun q => (ellStepArgs q).1) :=
    (hrows.prodMk hfirstViol).comp (encList_getD_poly (encList encSignedInt) [])
  have huInt : ComputableInPolyTime eQ (encList encSignedInt) (fun q => (ellStepArgs q).2.1) :=
    encList_build encSignedInt hn (pIntDot (pfst.comp hn)
      (((pfst.comp heInt).prodMk psnd).comp (encList_getD_poly (encList encSignedInt) []))
      (pfst.comp haInt))
  have hqInt : ComputableInPolyTime eQ encodeSignedBinaryInt (fun q => (ellStepArgs q).2.2.1) :=
    pIntDot hn haInt huInt
  have hsNat : ComputableInPolyTime eQ encodeBinaryNat (fun q => (ellStepArgs q).2.2.2) :=
    (((hqInt.comp computableInPolyTime_toNat_int).prodMk
      (h2p.comp computableInPolyTime_toNat_int)).comp computableInPolyTime_mul_nat_binary).comp
        binary_sqrt_poly
  have hcapC : ComputableInPolyTime eQ encodeSignedBinaryInt
      (fun q => (2 : ℤ) ^ ellCenterCap q.1.1.1.1 q.1.1.1.2) :=
    pTwoPowS (padd (padd (padd hp hL) (pmul (pconst 2) hT)) (pconst 4))
  have hcapE : ComputableInPolyTime eQ encodeSignedBinaryInt
      (fun q => (2 : ℤ) ^ ellShapeCap q.1.1.1.1 q.1.1.1.2) :=
    pTwoPowS (padd (padd (padd hp (pmul (pconst 2) hL)) (pmul (pconst 2) hT)) (pconst 2))
  have hcDen : ComputableInPolyTime eQ encodeSignedBinaryInt
      (fun q => ((q.1.1.1.1 + 1 : ℕ) : ℤ) * ((ellStepArgs q).2.2.2 : ℤ)) :=
    ((((padd hn (pconst 1)).comp computableInPolyTime_unary_to_binary).comp
      computableInPolyTime_natCast_int).prodMk (hsNat.comp computableInPolyTime_natCast_int)).comp
        computableInPolyTime_mul_int
  have hcNew : ComputableInPolyTime eQ (encList encSignedInt)
      (fun q => (List.range q.1.1.1.1).map fun i =>
        clampInt ((2 : ℤ) ^ ellCenterCap q.1.1.1.1 q.1.1.1.2)
          ((unpackState q.1.1.1.1 q.2).2.1.getD i 0 -
            ((ellStepArgs q).2.1.getD i 0 * (2 : ℤ) ^ ellPrec q.1.1.1.1 q.1.1.1.2) /
              (((q.1.1.1.1 + 1 : ℕ) : ℤ) * ((ellStepArgs q).2.2.2 : ℤ)))) :=
    encList_build encSignedInt hn (pClamp (pfst.comp hcapC)
      ((((pfst.comp hcInt).prodMk psnd).comp (encList_getD_poly encSignedInt 0) |>.prodMk
        ((((((pfst.comp huInt).prodMk psnd).comp (encList_getD_poly encSignedInt 0)).prodMk
          (pfst.comp h2p)).comp computableInPolyTime_mul_int |>.prodMk (pfst.comp hcDen)).comp
            computableInPolyTime_ediv_int)).comp computableInPolyTime_sub_int))
  have heEntry : ComputableInPolyTime (encodeProdList (encodeProdList eQ unaryUnit) unaryUnit)
      encodeSignedBinaryInt
      (fun r => clampInt ((2 : ℤ) ^ ellShapeCap r.1.1.1.1.1.1 r.1.1.1.1.1.2)
        (shapeRawEntry r.1.1.1.1.1.1 (ellScale r.1.1.1.1.1.1) (ellStepArgs r.1.1).2.2.1
          (unpackState r.1.1.1.1.1.1 r.1.1.2).2.2 (ellStepArgs r.1.1).2.1 r.1.2 r.2 +
            if r.1.2 = r.2 then (r.1.1.1.1.1.1 : ℤ) else 0)) := by
    let eRR := encodeProdList (encodeProdList eQ unaryUnit) unaryUnit
    have hb : ComputableInPolyTime eRR eQ (fun r => r.1.1) := pfst.comp pfst
    have hi : ComputableInPolyTime eRR unaryUnit (fun r => r.1.2) := pfst.comp psnd
    have hj : ComputableInPolyTime eRR unaryUnit (fun r => r.2) := psnd
    have hnb := hb.comp hn
    have hK := pmul (pconst 16) (pmul (padd hnb (pconst 1)) (padd hnb (pconst 1)))
    have toS : ∀ {f : _ → ℕ}, ComputableInPolyTime eRR unaryUnit f →
        ComputableInPolyTime eRR encodeSignedBinaryInt (fun x => (f x : ℤ)) := fun hf =>
      (hf.comp computableInPolyTime_unary_to_binary).comp computableInPolyTime_natCast_int
    have hKZ := toS hK; have hK1Z := toS (padd hK (pconst 1))
    have hn1Z := toS (padd hnb (pconst 1)); have hn2 := pmul hnb hnb
    have hn2Z := toS hn2; have hn2m1Z := toS (psub hn2 (pconst 1))
    have heij := ((((hb.comp heInt).prodMk hi).comp
      (encList_getD_poly (encList encSignedInt) [])).prodMk hj).comp
        (encList_getD_poly encSignedInt 0)
    have hui := ((hb.comp huInt).prodMk hi).comp (encList_getD_poly encSignedInt 0)
    have huj := ((hb.comp huInt).prodMk hj).comp (encList_getD_poly encSignedInt 0)
    have hqb := hb.comp hqInt
    have hbr1 := (((hK1Z.prodMk heij).comp computableInPolyTime_mul_int).prodMk
      (((pconst (4 : ℤ)).prodMk hKZ).comp computableInPolyTime_mul_int)).comp
        computableInPolyTime_ediv_int
    have hnum := (((hK1Z.prodMk hn2Z).comp computableInPolyTime_mul_int).prodMk
      ((((((hn1Z.prodMk hqb).comp computableInPolyTime_mul_int).prodMk heij).comp
        computableInPolyTime_mul_int).prodMk
        ((((pconst (2 : ℤ)).prodMk hui).comp computableInPolyTime_mul_int |>.prodMk huj).comp
          computableInPolyTime_mul_int)).comp computableInPolyTime_sub_int)).comp
            computableInPolyTime_mul_int
    have hden := (((((hKZ.prodMk hn2m1Z).comp computableInPolyTime_mul_int).prodMk hn1Z).comp
      computableInPolyTime_mul_int).prodMk hqb).comp computableInPolyTime_mul_int
    have hshape := ComputableInPolyTime.ite (ple hnb (pconst 1)) hbr1
      ((hnum.prodMk hden).comp computableInPolyTime_ediv_int)
    have hdiag := ComputableInPolyTime.ite (peq hi hj) (toS hnb) (pconst (0 : ℤ))
    exact (pClamp (hb.comp hcapE) ((hshape.prodMk hdiag).comp computableInPolyTime_add_int)).of_eq
      fun _ => by
        simp only [shapeRawEntry, ellScale, Function.comp_apply, decide_eq_true_eq, pow_two]
  have hpSame := pPackState hn hfound hcInt heInt
  have hpAcc := pPackState hn (pconst true) hcInt heInt
  have hpUpd := pPackState hn (pconst false) hcNew
    (encList_build (encList encSignedInt) hn (encList_build encSignedInt (pfst.comp hn) heEntry))
  refine (ComputableInPolyTime.ite hfound hpSame (ComputableInPolyTime.ite hnoViol hpAcc
    (ComputableInPolyTime.ite ((hqInt.prodMk (pconst (0 : ℤ))).comp computableInPolyTime_le_int)
      hpSame (ComputableInPolyTime.ite
        ((hsNat.prodMk (pconst 0)).comp computableInPolyTime_le_nat_binary)
        hpSame hpUpd)))).of_eq fun q => ?_
  dsimp only [ellStep, ellStepArgs, Function.comp_apply]
  by_cases h1 : (unpackState q.1.1.1.1 q.2).1 = true
  · simp only [h1, ↓reduceIte]
    exact congrArg (packState q.1.1.1.1) (Prod.ext h1.symm rfl)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hv0 : ((violatedRows q.1.1.1.1 (ellPrec q.1.1.1.1 q.1.1.1.2) q.1.1.2.1 q.1.1.2.2
        (unpackState q.1.1.1.1 q.2).2.1).length = 0) ↔ (!(List.range q.1.1.2.1.length).any fun i =>
          decide (q.1.1.2.2.getD i 0 * (2 : ℤ) ^ ellPrec q.1.1.1.1 q.1.1.1.2 <
            intDot q.1.1.1.1 (q.1.1.2.1.getD i []) (unpackState q.1.1.1.1 q.2).2.1)) = true := by
      simp [violatedRows, List.filter_eq_nil_iff, List.any_eq_false]
    by_cases h2 : (violatedRows q.1.1.1.1 (ellPrec q.1.1.1.1 q.1.1.1.2)
        q.1.1.2.1 q.1.1.2.2 (unpackState q.1.1.1.1 q.2).2.1).length = 0
    · simp only [h2, hv0.mp h2, ↓reduceIte]
    · have h2f : (!(List.range q.1.1.2.1.length).any fun i => decide (q.1.1.2.2.getD i 0 *
          (2 : ℤ) ^ ellPrec q.1.1.1.1 q.1.1.1.2 < intDot q.1.1.1.1 (q.1.1.2.1.getD i [])
            (unpackState q.1.1.1.1 q.2).2.1)) = false :=
        Bool.eq_false_iff.mpr fun ht => h2 (hv0.mpr ht)
      simp only [h2, h2f, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Nat.le_zero]
      split_ifs
      · exact congrArg (packState q.1.1.1.1) (Prod.ext (Bool.eq_false_iff.mpr h1).symm rfl)
      · exact congrArg (packState q.1.1.1.1) (Prod.ext (Bool.eq_false_iff.mpr h1).symm rfl)
      · rfl
/-- The fixed-precision dyadic rounded ellipsoid procedure `decideRoundedEllipsoid` is computable
in deterministic polynomial time. -/
theorem computableInPolyTime_decideRoundedEllipsoid :
    MultiTapePolyTime (fun inp : (ℕ × ℕ) × (List (List ℤ) × List ℤ) =>
      decideRoundedEllipsoid inp.1.1 inp.1.2 inp.2.1 inp.2.2) encEllipsoidInput encBool := by
  let e1 := encodeProdList unaryUnit unaryUnit
  let e2 := encodeProdList (encList (encList encSignedInt)) (encList encSignedInt)
  let eInp := encodeProdList e1 e2
  have hBr : HasCslibEncoding eInp encEllipsoidInput :=
    @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _
      (@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ instHasCslibEncodingUnary
        instHasCslibEncodingUnary)
      (@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _
        (instHasCslibEncodingEmb _) (instHasCslibEncodingEmb _))
  have hn : ComputableInPolyTime eInp unaryUnit (fun inp => inp.1.1) := pfst.comp pfst
  have hL : ComputableInPolyTime eInp unaryUnit (fun inp => inp.1.2) := pfst.comp psnd
  have hrows : ComputableInPolyTime eInp (encList (encList encSignedInt)) (fun inp => inp.2.1) :=
    psnd.comp pfst
  have hrhs : ComputableInPolyTime eInp (encList encSignedInt) (fun inp => inp.2.2) :=
    psnd.comp psnd
  have hzero := (hrows.comp (encList_length_poly (encList encSignedInt))).forall_lt
    (((pconst (0 : ℤ)).prodMk (((pfst.comp hrhs).prodMk psnd).comp
      (encList_getD_poly encSignedInt 0))).comp computableInPolyTime_le_int)
  have hT : ComputableInPolyTime eInp unaryUnit (fun inp => ellSteps inp.1.1 inp.1.2) :=
    pmul (pmul (pmul (pconst 8) hn) (padd hn (pconst 1))) hL
  have hinitC : ComputableInPolyTime eInp (encList encSignedInt)
      (fun inp => List.replicate inp.1.1 (0 : ℤ)) :=
    (encList_build encSignedInt hn (pconst (0 : ℤ))).of_eq fun _ => by simp [List.map_const']
  have hinitE : ComputableInPolyTime eInp (encList (encList encSignedInt))
      (fun inp => (List.range inp.1.1).map fun i => (List.range inp.1.1).map fun j =>
        if i = j then (2 : ℤ) ^ (ellPrec inp.1.1 inp.1.2 + 2 * inp.1.2) else 0) :=
    encList_build (encList encSignedInt) hn (encList_build encSignedInt (pfst.comp hn)
      (ComputableInPolyTime.of_eq
        (g := fun r => if r.1.2 = r.2 then
          (2 : ℤ) ^ (ellPrec r.1.1.1.1 r.1.1.1.2 + 2 * r.1.1.1.2) else 0)
        (ComputableInPolyTime.ite (peq (pfst.comp psnd) psnd)
          (pTwoPowS (padd (pmul (pconst 8) (pfst.comp (pfst.comp hT)))
            (pmul (pconst 2) (pfst.comp (pfst.comp hL))))) (pconst (0 : ℤ)))
        fun _ => by simp only [ellPrec, ellSteps, Function.comp_apply, decide_eq_true_eq]))
  have hinit : ComputableInPolyTime eInp (id : List Bool → List Bool)
      (fun x => packState x.1.1 (ellInit x.1.1 x.1.2)) :=
    pPackState hn (pconst false) hinitC hinitE
  let stepFn : (((ℕ × ℕ) × (List (List ℤ) × List ℤ)) × ℕ) × List Bool → List Bool :=
    fun q => packState q.1.1.1.1
      (ellStep q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 (unpackState q.1.1.1.1 q.2))
  have hinv : ∀ inp k,
      iterUnary stepFn (fun x => packState x.1.1 (ellInit x.1.1 x.1.2)) inp k =
        packState inp.1.1 ((List.range k).foldl
          (fun st _ => ellStep inp.1.1 inp.1.2 inp.2.1 inp.2.2 st) (ellInit inp.1.1 inp.1.2)) ∧
      EllStateBounded inp.1.1 inp.1.2 ((List.range k).foldl
        (fun st _ => ellStep inp.1.1 inp.1.2 inp.2.1 inp.2.2 st) (ellInit inp.1.1 inp.1.2)) := by
    intro inp k; induction k with
    | zero => exact ⟨by simp [iterUnary_zero], ellStateBounded_init inp.1.1 inp.1.2⟩
    | succ k ih =>
      rcases ih with ⟨hpk, hbd⟩
      rw [iterUnary_succ, hpk, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [stepFn]; rw [unpackState_packState hbd]
      exact ⟨rfl, ellStateBounded_step _ _ _ _ hbd⟩
  let S : Polynomial ℕ := (Polynomial.C 1 + Polynomial.X + Polynomial.X * Polynomial.X) *
    (Polynomial.C 400 * Polynomial.X ^ 3 + Polynomial.C 400 * Polynomial.X ^ 2 +
      Polynomial.C 20 * Polynomial.X + Polynomial.C 40)
  have hiter := hT.iterate_unary hinit ellStep_raw_poly S fun inp j _ => by
    rcases hinv inp j with ⟨hpk, hbd⟩; rw [hpk]; have hlen := length_packState_le hbd
    set s := (eInp inp).length
    have hns : inp.1.1 ≤ s := by simp [s, eInp, e1, length_encodeProdList, length_unaryUnit]; omega
    have hLs : inp.1.2 ≤ s := by simp [s, eInp, e1, length_encodeProdList, length_unaryUnit]; omega
    have hTb : ellSteps inp.1.1 inp.1.2 ≤ 8 * s ^ 3 + 8 * s ^ 2 := by
      dsimp only [ellSteps]
      have h1 : 8 * inp.1.1 * (inp.1.1 + 1) * inp.1.2 ≤ 8 * s * (s + 1) * s :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hns) (by omega)) hLs
      have h2 : 8 * s * (s + 1) * s = 8 * s ^ 3 + 8 * s ^ 2 := by ring
      omega
    have hcap : 2 * (ellCenterCap inp.1.1 inp.1.2 + ellShapeCap inp.1.1 inp.1.2 + 2) + 2 ≤
        400 * s ^ 3 + 400 * s ^ 2 + 20 * s + 40 := by
      dsimp only [ellCenterCap, ellShapeCap, ellPrec]; omega
    have h1 : 1 + inp.1.1 + inp.1.1 * inp.1.1 ≤ 1 + s + s * s := by
      have := Nat.mul_le_mul hns hns; omega
    have hS : S.eval s = (1 + s + s * s) * (400 * s ^ 3 + 400 * s ^ 2 + 20 * s + 40) := by
      simp [S, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hS]; exact hlen.trans (Nat.mul_le_mul h1 hcap)
  have hfold : ComputableInPolyTime eInp encodeBool (fun inp =>
      ((List.range (ellSteps inp.1.1 inp.1.2)).foldl
        (fun st _ => ellStep inp.1.1 inp.1.2 inp.2.1 inp.2.2 st)
        (ellInit inp.1.1 inp.1.2)).1) :=
    ((((hiter.prodMk (pconst 0)).comp computableInPolyTime_rawExtractBits).comp
      rawToSignedInt_poly |>.comp signed_to_binInt |>.prodMk (pconst (0 : ℤ))).comp
      computableInPolyTime_binaryInt_eq |>.not).of_eq fun inp => by
      rcases hinv inp (ellSteps inp.1.1 inp.1.2) with ⟨hpk, _⟩
      dsimp only [Function.comp_apply, id_eq]
      rw [hpk, packState, rawExtractBits_encodeFramedBoolLists]
      simp only [List.cons_append, List.map_cons, List.getD_cons_zero,
        rawToSignedInt_encodeSignedBinaryInt]
      cases ((List.range (ellSteps inp.1.1 inp.1.2)).foldl
        (fun st _ => ellStep inp.1.1 inp.1.2 inp.2.1 inp.2.2 st) (ellInit inp.1.1 inp.1.2)).1 <;>
        simp only [↓reduceIte, Bool.false_eq_true, one_ne_zero, decide_false, decide_true,
          Bool.not_false, Bool.not_true]
  have hdec : ComputableInPolyTime eInp encodeBool (fun inp =>
      decideRoundedEllipsoid inp.1.1 inp.1.2 inp.2.1 inp.2.2) :=
    (ComputableInPolyTime.ite (peq hn (pconst 0)) hzero hfold).of_eq fun _ => by
      simp only [decideRoundedEllipsoid, Function.comp_apply, decide_eq_true_eq]
  exact hBr.of_cslib.comp (hdec.comp instHasCslibEncodingBool.to_cslib)
end PolyTime
end PaperLib.Computability.Complexity
