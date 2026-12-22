module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Multivariate Bernstein Basis, Convex Hull Bounds, and Division-Free Box Positivity Checkers

Tensor-product multivariate Bernstein basis on $[0, 1]^s$ (nonnegativity, partition of unity,
convex-hull enclosure, monomial-to-Bernstein conversion) together with division-free computable
1D, 2D, and 3D scaled Bernstein sign checkers over $\mathbb{Z}$ (and 1D over $\mathbb{Q}$) for
kernel `decide` certification on closed rational boxes.

## Main declarations

- Multivariate basis: `Polynomial.mvBernsteinBasis`, `Polynomial.mvBernsteinBasis_nonneg`,
  `Polynomial.mvBernsteinBasis_pos`, `Polynomial.sum_mvBernsteinBasis`,
  `Polynomial.le_mvBernstein_of_forall_le`, `Polynomial.mvBernstein_le_of_forall_le`,
  `Polynomial.mvBernstein_nonneg_of_forall_nonneg`, `Polynomial.mvBernstein_pos_of_forall_pos`,
  `Polynomial.sum_monomial_eq_sum_mvBernsteinBasis`.
- 1D integer & rational box checkers: `Polynomial.evalPoly1Int`, `Polynomial.boxShift1Int`,
  `Polynomial.bernsteinScaled1Int`, `Polynomial.checkBoxPos1Int`, `Polynomial.checkBoxNonneg1Int`,
  `Polynomial.evalPoly1Int_pos_of_checkBoxPos1Int`,
  `Polynomial.evalPoly1Int_nonneg_of_checkBoxNonneg1Int`, and rational analogues `*1Rat`.
- 2D & 3D integer box checkers: `Polynomial.evalPoly2Int`, `Polynomial.boxShift2Int`,
  `Polynomial.bernsteinScaled2Int`, `Polynomial.checkBoxPos2Int`, `Polynomial.checkBoxNonneg2Int`,
  `Polynomial.evalPoly2Int_pos_of_checkBoxPos2Int`,
  `Polynomial.evalPoly2Int_nonneg_of_checkBoxNonneg2Int`, and 3D analogues `*3Int`.

## References

* Juncheng Wei, Zetian Yan, Zikai Ye, *Sharp improved Sobolev inequalities on $\mathbb{S}^n$*,
  arXiv:2610.23069 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section MultivariateBasis

/-- Tensor-product multivariate Bernstein basis polynomial of multi-degree `d : Fin s → ℕ` and
multi-index `i : (j : Fin s) → Fin (d j + 1)` evaluated at `ζ : Fin s → ℝ`. -/
def mvBernsteinBasis {s : ℕ} (d : Fin s → ℕ) (i : (j : Fin s) → Fin (d j + 1))
    (ζ : Fin s → ℝ) : ℝ :=
  ∏ j : Fin s, ((d j).choose (i j) : ℝ) * (ζ j) ^ (i j : ℕ) * (1 - ζ j) ^ (d j - (i j : ℕ))

/-- Definitional unfolding of `Polynomial.mvBernsteinBasis`. -/
lemma mvBernsteinBasis_def {s : ℕ} (d : Fin s → ℕ) (i : (j : Fin s) → Fin (d j + 1))
    (ζ : Fin s → ℝ) :
    mvBernsteinBasis d i ζ = ∏ j : Fin s,
      ((d j).choose (i j) : ℝ) * (ζ j) ^ (i j : ℕ) * (1 - ζ j) ^ (d j - (i j : ℕ)) := rfl

/-- Nonnegativity of `mvBernsteinBasis d i ζ` on the unit hypercube `[0, 1]^s`. -/
theorem mvBernsteinBasis_nonneg {s : ℕ} {d : Fin s → ℕ} (i : (j : Fin s) → Fin (d j + 1))
    {ζ : Fin s → ℝ} (hζ : ∀ j, 0 ≤ ζ j ∧ ζ j ≤ 1) : 0 ≤ mvBernsteinBasis d i ζ :=
  Finset.prod_nonneg fun j _ ↦ by
    have := (hζ j).1; have := sub_nonneg.mpr (hζ j).2; positivity

/-- Strict positivity of `mvBernsteinBasis d i ζ` on the open unit hypercube `(0, 1)^s`. -/
theorem mvBernsteinBasis_pos {s : ℕ} {d : Fin s → ℕ} (i : (j : Fin s) → Fin (d j + 1))
    {ζ : Fin s → ℝ} (hζ : ∀ j, 0 < ζ j ∧ ζ j < 1) : 0 < mvBernsteinBasis d i ζ :=
  Finset.prod_pos fun j _ ↦ by
    have : (0 : ℝ) < (d j).choose (i j) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (i j).isLt))
    have := (hζ j).1; have := sub_pos.mpr (hζ j).2; positivity

private lemma sum_univariate_bernstein (n : ℕ) (x : ℝ) :
    ∑ k : Fin (n + 1), (n.choose k : ℝ) * x ^ (k : ℕ) * (1 - x) ^ (n - (k : ℕ)) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))]
  have h := (add_pow x (1 - x) n).symm; rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans h

/-- Partition-of-unity identity `∑ i, mvBernsteinBasis d i ζ = 1` for every `ζ : Fin s → ℝ`. -/
theorem sum_mvBernsteinBasis {s : ℕ} (d : Fin s → ℕ) (ζ : Fin s → ℝ) :
    ∑ i : (j : Fin s) → Fin (d j + 1), mvBernsteinBasis d i ζ = 1 := by
  simp_rw [mvBernsteinBasis_def]
  rw [← Fintype.prod_sum (fun j (k : Fin (d j + 1)) ↦
    ((d j).choose k : ℝ) * (ζ j) ^ (k : ℕ) * (1 - ζ j) ^ (d j - (k : ℕ)))]
  exact Finset.prod_eq_one fun j _ ↦ sum_univariate_bernstein (d j) (ζ j)

/-- Lower convex-hull bound for a multivariate Bernstein expansion on `[0, 1]^s`. -/
theorem le_mvBernstein_of_forall_le {s : ℕ} {d : Fin s → ℕ}
    {b : ((j : Fin s) → Fin (d j + 1)) → ℝ} {ζ : Fin s → ℝ}
    (hζ : ∀ j, 0 ≤ ζ j ∧ ζ j ≤ 1) {m : ℝ} (hm : ∀ i, m ≤ b i) :
    m ≤ ∑ i, b i * mvBernsteinBasis d i ζ :=
  calc m = m * ∑ i, mvBernsteinBasis d i ζ := by rw [sum_mvBernsteinBasis, mul_one]
    _ = ∑ i, m * mvBernsteinBasis d i ζ := Finset.mul_sum ..
    _ ≤ ∑ i, b i * mvBernsteinBasis d i ζ :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hm i) (mvBernsteinBasis_nonneg i hζ)

/-- Upper convex-hull bound for a multivariate Bernstein expansion on `[0, 1]^s`. -/
theorem mvBernstein_le_of_forall_le {s : ℕ} {d : Fin s → ℕ}
    {b : ((j : Fin s) → Fin (d j + 1)) → ℝ} {ζ : Fin s → ℝ}
    (hζ : ∀ j, 0 ≤ ζ j ∧ ζ j ≤ 1) {M : ℝ} (hM : ∀ i, b i ≤ M) :
    ∑ i, b i * mvBernsteinBasis d i ζ ≤ M :=
  calc ∑ i, b i * mvBernsteinBasis d i ζ ≤ ∑ i, M * mvBernsteinBasis d i ζ :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hM i) (mvBernsteinBasis_nonneg i hζ)
    _ = M * ∑ i, mvBernsteinBasis d i ζ := (Finset.mul_sum ..).symm
    _ = M := by rw [sum_mvBernsteinBasis, mul_one]

/-- Nonnegativity of a multivariate Bernstein expansion on `[0, 1]^s` with nonnegative entries. -/
theorem mvBernstein_nonneg_of_forall_nonneg {s : ℕ} {d : Fin s → ℕ}
    {b : ((j : Fin s) → Fin (d j + 1)) → ℝ} {ζ : Fin s → ℝ}
    (hζ : ∀ j, 0 ≤ ζ j ∧ ζ j ≤ 1) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ ∑ i, b i * mvBernsteinBasis d i ζ := le_mvBernstein_of_forall_le hζ hb

/-- Strict positivity of a multivariate Bernstein expansion on `[0, 1]^s` with positive entries. -/
theorem mvBernstein_pos_of_forall_pos {s : ℕ} {d : Fin s → ℕ}
    {b : ((j : Fin s) → Fin (d j + 1)) → ℝ} {ζ : Fin s → ℝ}
    (hζ : ∀ j, 0 ≤ ζ j ∧ ζ j ≤ 1) (hb : ∀ i, 0 < b i) :
    0 < ∑ i, b i * mvBernsteinBasis d i ζ := by
  have hsum : ∑ i : (j : Fin s) → Fin (d j + 1), mvBernsteinBasis d i ζ ≠ 0 := by
    rw [sum_mvBernsteinBasis]; exact one_ne_zero
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hb i).le (mvBernsteinBasis_nonneg i hζ))
    ⟨i₀, Finset.mem_univ i₀,
      mul_pos (hb i₀) (lt_of_le_of_ne (mvBernsteinBasis_nonneg i₀ hζ) hi₀.symm)⟩

private lemma pow_eq_sum_univariate_bernstein (n : ℕ) (ν : Fin (n + 1)) (x : ℝ) :
    x ^ (ν : ℕ) = ∑ i : Fin (n + 1),
      (((i : ℕ).choose (ν : ℕ) : ℝ) / (n.choose (ν : ℕ) : ℝ)) *
        ((n.choose (i : ℕ) : ℝ) * x ^ (i : ℕ) * (1 - x) ^ (n - (i : ℕ))) := by
  have hch : (n.choose (ν : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp ν.isLt)).ne'
  have hpow : x ^ (ν : ℕ) = ∑ k ∈ Finset.range (n - (ν : ℕ) + 1),
      ((n - (ν : ℕ)).choose k : ℝ) * x ^ ((ν : ℕ) + k) * (1 - x) ^ (n - (ν : ℕ) - k) := by
    rw [show x ^ (ν : ℕ) = x ^ (ν : ℕ) * (x + (1 - x)) ^ (n - (ν : ℕ)) by
        rw [add_sub_cancel, one_pow, mul_one], add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
  rw [hpow, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    ((i.choose (ν : ℕ) : ℝ) / (n.choose (ν : ℕ) : ℝ)) *
      ((n.choose i : ℝ) * x ^ i * (1 - x) ^ (n - i)))]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.Icc (ν : ℕ) n)
    (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2))
    fun i hi hnot ↦ by
      have : i < (ν : ℕ) := by
        simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hi hnot; omega
      simp [Nat.choose_eq_zero_of_lt this]]
  refine Finset.sum_bij (fun i _ ↦ i - (ν : ℕ))
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by
      have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
    (fun k hk ↦ ⟨(ν : ℕ) + k, Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _,
      by have := Finset.mem_range.mp hk; omega⟩, Nat.add_sub_cancel_left _ _⟩) fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hνi, hin⟩
  have hcomb : (n.choose i : ℝ) * (i.choose (ν : ℕ) : ℝ) =
      (n.choose (ν : ℕ) : ℝ) * ((n - (ν : ℕ)).choose (i - (ν : ℕ)) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := n) hνi
  rw [Nat.add_sub_cancel' hνi, show n - (ν : ℕ) - (i - (ν : ℕ)) = n - i by omega]
  field_simp [hch]
  rw [show (i.choose (ν : ℕ) : ℝ) * (n.choose i : ℝ) * x ^ i * (1 - x) ^ (n - i) =
      ((n.choose i : ℝ) * (i.choose (ν : ℕ) : ℝ)) * (x ^ i * (1 - x) ^ (n - i)) by ring, hcomb]
  ring

/-- Monomial-to-Bernstein conversion identity on `Fin s → ℝ`. -/
theorem sum_monomial_eq_sum_mvBernsteinBasis {s : ℕ} (d : Fin s → ℕ)
    (a : ((j : Fin s) → Fin (d j + 1)) → ℝ) (ζ : Fin s → ℝ) :
    ∑ ν : (j : Fin s) → Fin (d j + 1), a ν * ∏ j : Fin s, (ζ j) ^ (ν j : ℕ) =
      ∑ i : (j : Fin s) → Fin (d j + 1),
        (∑ ν ∈ Finset.univ.filter (· ≤ i),
          a ν * ∏ j : Fin s,
            (((i j : ℕ).choose (ν j : ℕ) : ℝ) / ((d j).choose (ν j : ℕ) : ℝ))) *
          mvBernsteinBasis d i ζ := by
  have hterm : ∀ ν : (j : Fin s) → Fin (d j + 1),
      a ν * ∏ j : Fin s, (ζ j) ^ (ν j : ℕ) = ∑ i : (j : Fin s) → Fin (d j + 1),
        (a ν * ∏ j : Fin s,
          (((i j : ℕ).choose (ν j : ℕ) : ℝ) / ((d j).choose (ν j : ℕ) : ℝ))) *
          mvBernsteinBasis d i ζ := fun ν ↦ by
    rw [Finset.prod_congr rfl fun j _ ↦ pow_eq_sum_univariate_bernstein (d j) (ν j) (ζ j),
      Fintype.prod_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mvBernsteinBasis_def, Finset.prod_mul_distrib]; ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun ν _ hnot ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.le_def, not_forall, not_le] at hnot
  obtain ⟨j₀, hj₀⟩ := hnot
  have hzero : ∏ j : Fin s,
      (((i j : ℕ).choose (ν j : ℕ) : ℝ) / ((d j).choose (ν j : ℕ) : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [Nat.choose_eq_zero_of_lt hj₀])
  simp [hzero]

end MultivariateBasis

section ComputableCore

/-- Generic Horner evaluation `∑_k f(L[k]) x^k` of a coefficient list `L`. -/
def evalHorner {α : Type*} (f : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a :: rest => f a + x * evalHorner f x rest

/-- Generic weighted evaluation `∑_k f(L[k]) x^k w^{len - 1 - k}` unifying Horner (`w = 1`) and
scaled Bernstein (`w = 1 - t`, `x = t`). -/
def evalWeighted {α : Type*} (w x : ℝ) (f : α → ℝ) : List α → ℝ
  | [] => 0
  | a :: rest => f a * w ^ rest.length + x * evalWeighted w x f rest

/-- Multiply a polynomial coefficient list `qs` by `l + w * ζ` and add constant `c`. -/
def mulLinearAdd {R : Type*} [Add R] [Mul R] (c l w : R) : List R → List R
  | [] => [c]
  | q :: rest => (c + l * q) :: mulLinearAdd (w * q) l w rest

/-- Auxiliary pass for degree-elevating a scaled Bernstein list by 1 and adding `c` at top. -/
def elevate1AddLastAux {R : Type*} [Add R] (prev c : R) : List R → List R
  | [] => [prev + c]
  | b :: rest => (prev + b) :: elevate1AddLastAux b c rest

/-- Degree-elevate a scaled Bernstein list by 1 and add `c` to its leading coefficient. -/
def elevate1AddLast {R : Type*} [Add R] (c : R) : List R → List R
  | [] => [c]
  | b :: rest => b :: elevate1AddLastAux b c rest

/-- Auxiliary Horner pass for `boxShift1Int`, returning `(shifted, Dz ^ cs.length)`. -/
def boxShift1IntAux (Dz L W : ℤ) : List ℤ → List ℤ × ℤ
  | [] => ([], 1)
  | [a] => ([a], Dz)
  | a :: rest =>
    let res := boxShift1IntAux Dz L W rest
    (mulLinearAdd (a * res.2) L W res.1, res.2 * Dz)

/-- Transpose a list of lists into `k` columns, padding short rows on the right with `d`. -/
def transposeRect {α : Type*} (d : α) : ℕ → List (List α) → List (List α)
  | 0, _ => []
  | k + 1, mat => mat.map (fun r ↦ r.headD d) :: transposeRect d k (mat.map List.tail)

/-- Pad a 1D integer list on the right with zeros to length at least `n`. -/
def padRightInt (n : ℕ) (row : List ℤ) : List ℤ := row ++ List.replicate (n - row.length) 0

/-- Maximum inner list length of a 2D integer list. -/
def maxLen1 (cs : List (List ℤ)) : ℕ := cs.foldl (fun m r ↦ max m r.length) 0

/-- Maximum middle list length of a 3D integer list. -/
def maxLen2Y (cs : List (List (List ℤ))) : ℕ := cs.foldl (fun m s ↦ max m s.length) 0

/-- Maximum innermost list length of a 3D integer list. -/
def maxLen2Z (cs : List (List (List ℤ))) : ℕ := cs.foldl (fun m s ↦ max m (maxLen1 s)) 0

/-- Separable 2D operator applying `opX` along axis 0 and `opY` along axis 1 on shape `nx × ny`. -/
def map2DIntFixed (nx ny : ℕ) (opX opY : List ℤ → List ℤ) (cs : List (List ℤ)) : List (List ℤ) :=
  (transposeRect 0 nx ((transposeRect 0 ny cs).map (fun col ↦ opX (padRightInt nx col)))).map opY

/-- Apply a 1D operator `op` along axis 0 of an `nx × nz` integer matrix. -/
def mapAxis0Int (nx nz : ℕ) (op : List ℤ → List ℤ) (mat : List (List ℤ)) : List (List ℤ) :=
  transposeRect 0 nx ((transposeRect 0 nz mat).map op)

/-- Separable 3D operator applying `opX`, `opY`, `opZ` along axes 0, 1, 2. -/
def map3DInt (opX opY opZ : List ℤ → List ℤ) (cs : List (List (List ℤ))) :
    List (List (List ℤ)) :=
  let nx := cs.length; let ny := maxLen2Y cs; let nz := maxLen2Z cs
  transposeRect [] nx
    ((transposeRect [] ny (cs.map (map2DIntFixed ny nz opY opZ))).map (mapAxis0Int nx nz opX))

private lemma evalWeighted_one {α : Type*} (f : α → ℝ) (x : ℝ) (L : List α) :
    evalWeighted 1 x f L = evalHorner f x L := by
  induction L with | nil => rfl | cons _ _ ih => simp [evalWeighted, evalHorner, ih]

private lemma evalWeighted_one_fun {α : Type*} (f : α → ℝ) (x : ℝ) :
    evalWeighted 1 x f = evalHorner f x := funext (evalWeighted_one f x)

private lemma length_mulLinearAdd {R : Type*} [Add R] [Mul R] (c l w : R) (qs : List R) :
    (mulLinearAdd c l w qs).length = qs.length + 1 := by
  induction qs generalizing c with | nil => rfl | cons _ _ ih => simp [mulLinearAdd, ih]

private lemma evalHorner_mulLinearAdd {R : Type*} [Add R] [Mul R] {f : R → ℝ}
    (hadd : ∀ a b, f (a + b) = f a + f b) (hmul : ∀ a b, f (a * b) = f a * f b)
    (c l w : R) (qs : List R) (ζ : ℝ) :
    evalHorner f ζ (mulLinearAdd c l w qs) = f c + (f l + f w * ζ) * evalHorner f ζ qs := by
  induction qs generalizing c with
  | nil => simp [mulLinearAdd, evalHorner]
  | cons _ _ ih => simp only [mulLinearAdd, evalHorner, ih, hadd, hmul]; ring

private lemma bernsteinScaled_foldl_spec {R : Type*} [Add R] {f : R → ℝ}
    (hadd : ∀ a b, f (a + b) = f a + f b) (cs acc : List R) (ζ : ℝ) :
    (cs.foldl (fun a c ↦ elevate1AddLast c a) acc).length = acc.length + cs.length ∧
      evalWeighted (1 - ζ) ζ f (cs.foldl (fun a c ↦ elevate1AddLast c a) acc) =
        evalWeighted (1 - ζ) ζ f acc + ζ ^ acc.length * evalHorner f ζ cs := by
  have hlenAux : ∀ (p c : R) (bs : List R), (elevate1AddLastAux p c bs).length = bs.length + 1 :=
    fun p c bs ↦ by
      induction bs generalizing p with
      | nil => rfl | cons _ _ ih => simp [elevate1AddLastAux, ih]
  have hlen : ∀ (c : R) (bs : List R), (elevate1AddLast c bs).length = bs.length + 1 := fun c bs ↦
    by cases bs with | nil => rfl | cons _ _ => simp [elevate1AddLast, hlenAux]
  have helev : ∀ (c : R) (bs : List R), evalWeighted (1 - ζ) ζ f (elevate1AddLast c bs) =
      evalWeighted (1 - ζ) ζ f bs + f c * ζ ^ bs.length := fun c bs ↦ by
    have haux : ∀ (p : R) (L : List R), evalWeighted (1 - ζ) ζ f (elevate1AddLastAux p c L) =
        f p * (1 - ζ) ^ L.length + evalWeighted (1 - ζ) ζ f L + f c * ζ ^ L.length := by
      intro p L; induction L generalizing p with
      | nil => simp [elevate1AddLastAux, evalWeighted, hadd]
      | cons _ _ ih =>
        simp only [elevate1AddLastAux, evalWeighted, hlenAux, ih, List.length_cons, hadd, pow_succ']
        ring
    cases bs with
    | nil => simp [elevate1AddLast, evalWeighted]
    | cons _ _ =>
      simp only [elevate1AddLast, evalWeighted, hlenAux, haux, List.length_cons, pow_succ']; ring
  induction cs generalizing acc with
  | nil => simp [evalHorner]
  | cons c _ ih =>
    simp only [List.foldl_cons, evalHorner]
    obtain ⟨hl, he⟩ := ih (elevate1AddLast c acc); rw [hlen] at hl he
    exact ⟨by simp [hl]; omega, by rw [he, helev, pow_succ']; ring⟩

private lemma length_transposeRect {α : Type*} (d : α) (k : ℕ) (mat : List (List α)) :
    (transposeRect d k mat).length = k := by
  induction k generalizing mat with | zero => rfl | succ _ ih => simp [transposeRect, ih]

private lemma length_mem_transposeRect {α : Type*} (d : α) (k : ℕ) (mat : List (List α))
    {col : List α} (hcol : col ∈ transposeRect d k mat) : col.length = mat.length := by
  induction k generalizing mat with
  | zero => simp [transposeRect] at hcol
  | succ _ ih =>
    exact (List.mem_cons.mp hcol).elim (by rintro rfl; simp) (by intro h; simpa using ih _ h)

private lemma transposeRect_inner_length {α : Type*} (nz k : ℕ) (S : List (List (List α)))
    (hS : ∀ s ∈ S, k ≤ s.length ∧ ∀ r ∈ s, r.length = nz)
    {M : List (List α)} (hM : M ∈ transposeRect [] k S) {r : List α} (hr : r ∈ M) :
    r.length = nz := by
  induction k generalizing S M with
  | zero => simp [transposeRect] at hM
  | succ _ ih =>
    rcases List.mem_cons.mp hM with rfl | hmem
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr; obtain ⟨hl, hrow⟩ := hS s hs
      cases s with | nil => simp at hl | cons a _ => exact hrow a (List.mem_cons_self ..)
    · refine ih (S.map List.tail) (fun t ht ↦ ?_) hmem hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht; obtain ⟨hl, hrow⟩ := hS s hs
      cases s with
      | nil => simp at hl
      | cons a _ => exact ⟨by simpa using hl, fun u hu ↦ hrow u (List.mem_cons_of_mem a hu)⟩

private lemma evalWeighted_map_congr {α β : Type*} (w x : ℝ) (g : α → β) (f₁ : β → ℝ)
    (f₂ : α → ℝ) (L : List α) (h : ∀ a ∈ L, f₁ (g a) = f₂ a) :
    evalWeighted w x f₁ (L.map g) = evalWeighted w x f₂ L := by
  induction L with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.map_cons, evalWeighted, List.length_map, h a (List.mem_cons_self ..)]
    rw [ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb))]

private lemma evalWeighted_scale {α : Type*} (w x c : ℝ) (f : α → ℝ) (L : List α) :
    evalWeighted w x (fun a ↦ c * f a) L = c * evalWeighted w x f L := by
  induction L with | nil => simp [evalWeighted] | cons _ _ ih => simp [evalWeighted, ih]; ring

private lemma evalWeighted_transposeRect {α : Type*} {d : α} {f : α → ℝ}
    (w₁ x₁ w₂ x₂ : ℝ) (k : ℕ) (mat : List (List α)) (hk : ∀ r ∈ mat, r.length = k) :
    evalWeighted w₂ x₂ (evalWeighted w₁ x₁ f) (transposeRect d k mat) =
      evalWeighted w₁ x₁ (evalWeighted w₂ x₂ f) mat := by
  induction k generalizing mat with
  | zero =>
    simp only [transposeRect, evalWeighted]
    induction mat with
    | nil => rfl
    | cons r _ ih =>
      simp only [evalWeighted, List.eq_nil_of_length_eq_zero (hk r (List.mem_cons_self ..)),
        zero_mul, zero_add]
      rw [← ih (fun u hu ↦ hk u (List.mem_cons_of_mem r hu)), mul_zero]
  | succ k ih =>
    simp only [transposeRect, evalWeighted, length_transposeRect]
    rw [ih (mat.map List.tail) (fun r hr ↦ by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
      cases u with | nil => exact absurd (hk [] hu) (by simp) | cons _ _ => simpa using hk _ hu)]
    induction mat with
    | nil => simp [evalWeighted]
    | cons row _ ihr =>
      cases row with
      | nil => exact absurd (hk [] (List.mem_cons_self ..)) (by simp)
      | cons a rs =>
        have hrs : rs.length = k := by simpa using hk (a :: rs) (List.mem_cons_self ..)
        simp only [List.map_cons, List.headD_cons, List.tail_cons, evalWeighted,
          List.length_map, hrs]
        rw [← ihr (fun r hr ↦ hk r (List.mem_cons_of_mem _ hr))]; ring

private lemma transposeRect_map_padRightInt (k : ℕ) (mat : List (List ℤ)) :
    transposeRect 0 k (mat.map (padRightInt k)) = transposeRect 0 k mat := by
  induction k generalizing mat with
  | zero => rfl
  | succ k ih =>
    have hhead : ∀ r : List ℤ, (padRightInt (k + 1) r).headD 0 = r.headD 0 := fun r ↦ by
      cases r with | nil => simp [padRightInt, List.replicate_succ] | cons _ _ => rfl
    have htail : ∀ r : List ℤ, (padRightInt (k + 1) r).tail = padRightInt k r.tail := fun r ↦ by
      cases r with | nil => simp [padRightInt, List.replicate_succ] | cons _ _ => simp [padRightInt]
    simp only [transposeRect, List.map_map, Function.comp_def, hhead, htail]
    exact congrArg _ (by simpa [List.map_map, Function.comp_def] using ih (mat.map List.tail))

private lemma evalWeighted_nonneg {α : Type*} {f : α → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {L : List α} (hL : ∀ a ∈ L, 0 ≤ f a) :
    0 ≤ evalWeighted (1 - t) t f L := by
  induction L with
  | nil => simp [evalWeighted]
  | cons a _ ih =>
    have := hL a (List.mem_cons_self ..); have := ih (fun b hb ↦ hL b (List.mem_cons_of_mem a hb))
    have := sub_nonneg.mpr ht1; simp only [evalWeighted]; positivity

private lemma evalWeighted_pos {α : Type*} {f : α → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {L : List α} (hne : L ≠ []) (hL : ∀ a ∈ L, 0 < f a) :
    0 < evalWeighted (1 - t) t f L := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simpa [evalWeighted] using hL a (List.mem_cons_self ..)
    | cons b rs =>
      have ha := hL a (List.mem_cons_self ..)
      have hrest := ih (List.cons_ne_nil b rs) (fun c hc ↦ hL c (List.mem_cons_of_mem a hc))
      by_cases ht : t = 0
      · subst ht; simpa [evalWeighted] using ha
      · have htpos := lt_of_le_of_ne ht0 (Ne.symm ht); have := sub_nonneg.mpr ht1
        exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos htpos hrest)

private lemma mem_le_foldl_max {α : Type*} (g : α → ℕ) (L : List α) (m : ℕ)
    {a : α} (ha : a ∈ L) : g a ≤ L.foldl (fun acc x ↦ max acc (g x)) m := by
  have hge : ∀ (K : List α) (n : ℕ), n ≤ K.foldl (fun acc x ↦ max acc (g x)) n := fun K ↦ by
    induction K with
    | nil => exact fun _ ↦ le_rfl
    | cons c _ ih => exact fun n ↦ (le_max_left n (g c)).trans (ih (max n (g c)))
  induction L generalizing m with
  | nil => cases ha
  | cons b _ ih =>
    exact (List.mem_cons.mp ha).elim (by rintro rfl; exact (le_max_right m (g a)).trans (hge ..))
      (ih (max m (g b)))

private lemma exists_unit_param_int {D : ℕ} (hD : 0 < D) {L H : ℤ} (hLH : L ≤ H) {x : ℝ}
    (hLx : (L : ℝ) / (D : ℝ) ≤ x) (hxH : x ≤ (H : ℝ) / (D : ℝ)) :
    ∃ ζ : ℝ, 0 ≤ ζ ∧ ζ ≤ 1 ∧ ((L : ℝ) + ((H : ℝ) - (L : ℝ)) * ζ) / (D : ℝ) = x := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  by_cases heq : L = H
  · subst heq; exact ⟨0, le_rfl, zero_le_one, by simp [le_antisymm hxH hLx]⟩
  · have hW : (0 : ℝ) < (H : ℝ) - (L : ℝ) :=
      sub_pos.mpr (Int.cast_lt.mpr (lt_of_le_of_ne hLH heq))
    refine ⟨(x * (D : ℝ) - (L : ℝ)) / ((H : ℝ) - (L : ℝ)),
      div_nonneg (sub_nonneg.mpr ((div_le_iff₀ hDpos).mp hLx)) hW.le,
      (div_le_one hW).mpr (sub_le_sub_right ((le_div_iff₀ hDpos).mp hxH) _), ?_⟩
    field_simp [hDpos.ne', hW.ne']; ring

private lemma exists_unit_param_rat {l h : ℚ} (hlh : l ≤ h) {x : ℝ}
    (hlx : (l : ℝ) ≤ x) (hxh : x ≤ (h : ℝ)) :
    ∃ ζ : ℝ, 0 ≤ ζ ∧ ζ ≤ 1 ∧ (l : ℝ) + ((h : ℝ) - (l : ℝ)) * ζ = x := by
  by_cases heq : l = h
  · subst heq; exact ⟨0, le_rfl, zero_le_one, by simp [le_antisymm hxh hlx]⟩
  · have hW : (0 : ℝ) < (h : ℝ) - (l : ℝ) :=
      sub_pos.mpr (Rat.cast_lt.mpr (lt_of_le_of_ne hlh heq))
    refine ⟨(x - (l : ℝ)) / ((h : ℝ) - (l : ℝ)), div_nonneg (sub_nonneg.mpr hlx) hW.le,
      (div_le_one hW).mpr (sub_le_sub_right hxh _), ?_⟩
    field_simp [hW.ne']; ring

private lemma evalHorner_padRightInt (n : ℕ) (row : List ℤ) (x : ℝ) :
    evalHorner (Int.cast : ℤ → ℝ) x (padRightInt n row) =
      evalHorner (Int.cast : ℤ → ℝ) x row := by
  have hrep : ∀ k, evalHorner (Int.cast : ℤ → ℝ) x (List.replicate k (0 : ℤ)) = 0 := fun k ↦ by
    induction k with | zero => rfl | succ _ ih => simp [List.replicate_succ, evalHorner, ih]
  have happ : ∀ a b : List ℤ, evalHorner (Int.cast : ℤ → ℝ) x (a ++ b) =
      evalHorner (Int.cast : ℤ → ℝ) x a + x ^ a.length * evalHorner (Int.cast : ℤ → ℝ) x b := by
    intro a b; induction a with
    | nil => simp [evalHorner] | cons _ _ ih => simp [evalHorner, ih, pow_succ']; ring
  rw [padRightInt, happ, hrep, mul_zero, add_zero]

private lemma length_padRightInt {n : ℕ} {row : List ℤ} (h : row.length ≤ n) :
    (padRightInt n row).length = n := by simp [padRightInt]; omega

private lemma shape_map2DIntFixed {nx ny : ℕ} {opX opY : List ℤ → List ℤ}
    (hopY_len : ∀ L, (opY L).length = L.length) (cs : List (List ℤ)) :
    (map2DIntFixed nx ny opX opY cs).length = nx ∧
      ∀ r ∈ map2DIntFixed nx ny opX opY cs, r.length = ny := by
  simp only [map2DIntFixed, List.length_map, length_transposeRect, true_and]
  intro r hr; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  rw [hopY_len, length_mem_transposeRect 0 nx _ hs, List.length_map, length_transposeRect]

private lemma evalWeighted_map2DIntFixed {nx ny : ℕ} {opX opY : List ℤ → List ℤ}
    {wx tx wy ty cx cy x' y' : ℝ} (hopX_len : ∀ L, (opX L).length = L.length)
    (hopX : ∀ L, L.length = nx →
      evalWeighted wx tx Int.cast (opX L) = cx * evalHorner Int.cast x' L)
    (hopY : ∀ L, L.length = ny →
      evalWeighted wy ty Int.cast (opY L) = cy * evalHorner Int.cast y' L)
    {cs : List (List ℤ)} (hx_len : cs.length ≤ nx) (hy_len : ∀ r ∈ cs, r.length ≤ ny) :
    evalWeighted wx tx (evalWeighted wy ty Int.cast) (map2DIntFixed nx ny opX opY cs) =
      cy * (cx * evalHorner (evalHorner Int.cast y') x' cs) := by
  let step1 := (transposeRect 0 ny cs).map (fun col ↦ opX (padRightInt nx col))
  have hstep1 : ∀ r ∈ step1, r.length = nx := fun r hr ↦ by
    obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp hr
    rw [hopX_len, length_padRightInt ((length_mem_transposeRect 0 ny cs hcol).le.trans hx_len)]
  rw [map2DIntFixed, evalWeighted_map_congr wx tx opY (evalWeighted wy ty Int.cast)
      (fun r ↦ cy * evalHorner Int.cast y' r) (transposeRect 0 nx step1) fun r hr ↦
        hopY r ((length_mem_transposeRect 0 nx step1 hr).trans
          (by simp [step1, length_transposeRect])), evalWeighted_scale]
  congr 1
  rw [← evalWeighted_one_fun (Int.cast : ℤ → ℝ) y',
    evalWeighted_transposeRect 1 y' wx tx nx step1 hstep1,
    evalWeighted_map_congr 1 y' (fun col ↦ opX (padRightInt nx col)) (evalWeighted wx tx Int.cast)
      (fun col ↦ cx * evalHorner Int.cast x' col) (transposeRect 0 ny cs) fun col hcol ↦ by
        rw [hopX _ (length_padRightInt ((length_mem_transposeRect 0 ny cs hcol).le.trans hx_len)),
          evalHorner_padRightInt], evalWeighted_scale]
  congr 1
  rw [← transposeRect_map_padRightInt ny cs, ← evalWeighted_one_fun (Int.cast : ℤ → ℝ) x',
    evalWeighted_transposeRect 1 x' 1 y' ny (cs.map (padRightInt ny)) fun r hr ↦ by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr; exact length_padRightInt (hy_len s hs),
    evalWeighted_map_congr 1 x' (padRightInt ny) (evalWeighted 1 y' Int.cast)
      (evalHorner Int.cast y') cs fun s _ ↦ by rw [evalWeighted_one, evalHorner_padRightInt],
    evalWeighted_one, evalWeighted_one_fun]

private lemma evalWeighted_map3DInt {opX opY opZ : List ℤ → List ℤ}
    {wx tx wy ty wz tz cx cy cz x' y' z' : ℝ} {cs : List (List (List ℤ))}
    (hopX_len : ∀ L, (opX L).length = L.length) (hopY_len : ∀ L, (opY L).length = L.length)
    (hopZ_len : ∀ L, (opZ L).length = L.length)
    (hopX : ∀ L, L.length = cs.length →
      evalWeighted wx tx Int.cast (opX L) = cx * evalHorner Int.cast x' L)
    (hopY : ∀ L, L.length = maxLen2Y cs →
      evalWeighted wy ty Int.cast (opY L) = cy * evalHorner Int.cast y' L)
    (hopZ : ∀ L, L.length = maxLen2Z cs →
      evalWeighted wz tz Int.cast (opZ L) = cz * evalHorner Int.cast z' L) :
    evalWeighted wx tx (evalWeighted wy ty (evalWeighted wz tz Int.cast))
        (map3DInt opX opY opZ cs) =
      cx * (cz * (cy * evalHorner (evalHorner (evalHorner Int.cast z') y') x' cs)) := by
  let nx := cs.length; let ny := maxLen2Y cs; let nz := maxLen2Z cs
  let stepYZ := cs.map (map2DIntFixed ny nz opY opZ)
  let stepX := (transposeRect [] ny stepYZ).map (mapAxis0Int nx nz opX)
  have hYZ : ∀ s ∈ stepYZ, s.length = ny ∧ ∀ r ∈ s, r.length = nz := fun s hs ↦ by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hs; exact shape_map2DIntFixed hopZ_len t
  have hX : ∀ M ∈ stepX, M.length = nx := fun M hM ↦ by
    obtain ⟨N, -, rfl⟩ := List.mem_map.mp hM; simp [mapAxis0Int, length_transposeRect]
  have haxis : ∀ M ∈ transposeRect [] ny stepYZ,
      evalWeighted wx tx (evalWeighted wz tz Int.cast) (mapAxis0Int nx nz opX M) =
        cx * evalWeighted 1 x' (evalWeighted wz tz Int.cast) M := fun M hM ↦ by
    have hMlen : M.length = nx :=
      (length_mem_transposeRect [] ny stepYZ hM).trans (by simp [stepYZ, nx])
    have hMrow : ∀ r ∈ M, r.length = nz := fun r hr ↦ transposeRect_inner_length nz ny stepYZ
      (fun s hs ↦ ⟨(hYZ s hs).1.ge, (hYZ s hs).2⟩) hM hr
    let cols := (transposeRect 0 nz M).map opX
    have hcols : ∀ r ∈ cols, r.length = nx := fun r hr ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
      rw [hopX_len, length_mem_transposeRect 0 nz M hc, hMlen]
    rw [mapAxis0Int, evalWeighted_transposeRect wz tz wx tx nx cols hcols,
      evalWeighted_map_congr wz tz opX (evalWeighted wx tx Int.cast)
        (fun c ↦ cx * evalWeighted 1 x' Int.cast c) (transposeRect 0 nz M) fun c hc ↦ by
          rw [evalWeighted_one]; exact hopX c ((length_mem_transposeRect 0 nz M hc).trans hMlen),
      evalWeighted_scale]
    congr 1; exact evalWeighted_transposeRect 1 x' wz tz nz M hMrow
  rw [map3DInt, evalWeighted_transposeRect wy ty wx tx nx stepX hX,
    evalWeighted_map_congr wy ty (mapAxis0Int nx nz opX)
      (evalWeighted wx tx (evalWeighted wz tz Int.cast))
      (fun M ↦ cx * evalWeighted 1 x' (evalWeighted wz tz Int.cast) M)
      (transposeRect [] ny stepYZ) haxis, evalWeighted_scale]
  congr 1
  rw [evalWeighted_transposeRect 1 x' wy ty ny stepYZ (fun s hs ↦ (hYZ s hs).1),
    evalWeighted_map_congr 1 x' (map2DIntFixed ny nz opY opZ)
      (evalWeighted wy ty (evalWeighted wz tz Int.cast))
      (fun s ↦ cz * (cy * evalHorner (evalHorner Int.cast z') y' s)) cs fun s hs ↦
        evalWeighted_map2DIntFixed hopY_len hopY hopZ (mem_le_foldl_max List.length cs 0 hs)
          (fun r hr ↦ (mem_le_foldl_max List.length s 0 hr).trans
            (mem_le_foldl_max maxLen1 cs 0 hs)),
    evalWeighted_scale, evalWeighted_scale, evalWeighted_one]

private lemma pos_of_mul_natPow_pos {D n : ℕ} {y : ℝ} (hD : 0 < D) (h : 0 < (D : ℝ) ^ n * y) :
    0 < y := pos_of_mul_pos_right h (pow_pos (Nat.cast_pos.mpr hD) n).le

private lemma nonneg_of_mul_natPow_nonneg {D n : ℕ} {y : ℝ} (hD : 0 < D)
    (h : 0 ≤ (D : ℝ) ^ n * y) : 0 ≤ y :=
  nonneg_of_mul_nonneg_right h (pow_pos (Nat.cast_pos.mpr hD) n)

end ComputableCore

section OneDimInt

/-- Horner evaluation of a 1D integer polynomial `[a_0, a_1, ..., a_d]` at `x : ℝ`. -/
def evalPoly1Int (cs : List ℤ) (x : ℝ) : ℝ := evalHorner (Int.cast : ℤ → ℝ) x cs

@[simp, grind =] lemma evalPoly1Int_nil (x : ℝ) : evalPoly1Int [] x = 0 := rfl

@[simp, grind =] lemma evalPoly1Int_cons (c : ℤ) (rest : List ℤ) (x : ℝ) :
    evalPoly1Int (c :: rest) x = (c : ℝ) + x * evalPoly1Int rest x := rfl

/-- Evaluate a 1D scaled Bernstein integer list `[c_0, ..., c_d]` at `ζ : ℝ`. -/
def evalBernstein1Int (bs : List ℤ) (ζ : ℝ) : ℝ := evalWeighted (1 - ζ) ζ (Int.cast : ℤ → ℝ) bs

@[simp, grind =] lemma evalBernstein1Int_nil (ζ : ℝ) : evalBernstein1Int [] ζ = 0 := rfl

@[simp, grind =] lemma evalBernstein1Int_cons (c : ℤ) (rest : List ℤ) (ζ : ℝ) :
    evalBernstein1Int (c :: rest) ζ =
      (c : ℝ) * (1 - ζ) ^ rest.length + ζ * evalBernstein1Int rest ζ := rfl

/-- Division-free box substitution `x = (L + (H - L) ζ) / D` on a 1D integer polynomial `cs`,
returning integer coefficients of `D^(cs.length - 1) * P((L + (H - L) ζ) / D)`. -/
def boxShift1Int (D : ℕ) (L H : ℤ) (cs : List ℤ) : List ℤ :=
  (boxShift1IntAux (D : ℤ) L (H - L) cs).1

private lemma boxShift1IntAux_spec (Dz L W : ℤ) (cs : List ℤ) :
    (boxShift1IntAux Dz L W cs).1.length = cs.length ∧
      (boxShift1IntAux Dz L W cs).2 = Dz ^ cs.length := by
  induction cs with
  | nil => simp [boxShift1IntAux]
  | cons a rest ih =>
    cases rest with
    | nil => simp [boxShift1IntAux]
    | cons _ _ => simp [boxShift1IntAux, length_mulLinearAdd, ih.1, ih.2, pow_succ]

/-- `boxShift1Int` preserves the coefficient list length. -/
theorem length_boxShift1Int (D : ℕ) (L H : ℤ) (cs : List ℤ) :
    (boxShift1Int D L H cs).length = cs.length := (boxShift1IntAux_spec (D : ℤ) L (H - L) cs).1

/-- Exact evaluation identity for `boxShift1Int` when `0 < D`. -/
theorem evalPoly1Int_boxShift1Int {D : ℕ} (hD : 0 < D) (L H : ℤ) (cs : List ℤ) (ζ : ℝ) :
    evalPoly1Int (boxShift1Int D L H cs) ζ =
      (D : ℝ) ^ (cs.length - 1) *
        evalPoly1Int cs (((L : ℝ) + ((H : ℝ) - (L : ℝ)) * ζ) / (D : ℝ)) := by
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [boxShift1Int]
  induction cs with
  | nil => simp [boxShift1IntAux]
  | cons a rest ih =>
    cases rest with
    | nil => simp [boxShift1IntAux]
    | cons b rs =>
      have hdpow := (boxShift1IntAux_spec (D : ℤ) L (H - L) (b :: rs)).2
      simp only [boxShift1IntAux, hdpow]
      change evalHorner Int.cast ζ (mulLinearAdd _ L (H - L) _) = _
      rw [evalHorner_mulLinearAdd Int.cast_add Int.cast_mul]
      change ((a * (D : ℤ) ^ (b :: rs).length : ℤ) : ℝ) +
          ((L : ℝ) + ((H - L : ℤ) : ℝ) * ζ) * evalPoly1Int _ ζ = _
      rw [ih]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sub, List.length_cons,
        Nat.add_sub_cancel, evalPoly1Int_cons]
      have hpow : (D : ℝ) ^ (rs.length + 1) = (D : ℝ) * (D : ℝ) ^ rs.length := pow_succ' _ _
      field_simp [hDne]; rw [hpow]; ring

/-- Division-free monomial-to-scaled-Bernstein conversion on 1D integer polynomials. -/
def bernsteinScaled1Int (cs : List ℤ) : List ℤ := cs.foldl (fun acc c ↦ elevate1AddLast c acc) []

/-- `bernsteinScaled1Int` preserves the coefficient list length. -/
theorem length_bernsteinScaled1Int (cs : List ℤ) : (bernsteinScaled1Int cs).length = cs.length := by
  simpa [bernsteinScaled1Int] using (bernsteinScaled_foldl_spec Int.cast_add cs [] 0).1

/-- Exact identity `evalBernstein1Int (bernsteinScaled1Int cs) ζ = evalPoly1Int cs ζ`. -/
theorem evalBernstein1Int_bernsteinScaled1Int (cs : List ℤ) (ζ : ℝ) :
    evalBernstein1Int (bernsteinScaled1Int cs) ζ = evalPoly1Int cs ζ := by
  simpa [bernsteinScaled1Int, evalBernstein1Int, evalPoly1Int, evalWeighted] using
    (bernsteinScaled_foldl_spec Int.cast_add cs [] ζ).2

/-- Nonnegativity of `evalBernstein1Int bs ζ` on `[0, 1]` with nonnegative entries. -/
theorem evalBernstein1Int_nonneg {bs : List ℤ} {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hbs : ∀ c ∈ bs, (0 : ℤ) ≤ c) : 0 ≤ evalBernstein1Int bs ζ :=
  evalWeighted_nonneg hζ0 hζ1 (fun c hc ↦ by exact_mod_cast hbs c hc)

/-- Strict positivity of `evalBernstein1Int bs ζ` on `[0, 1]` with nonempty positive entries. -/
theorem evalBernstein1Int_pos {bs : List ℤ} {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hne : bs ≠ []) (hbs : ∀ c ∈ bs, (0 : ℤ) < c) : 0 < evalBernstein1Int bs ζ :=
  evalWeighted_pos hζ0 hζ1 hne (fun c hc ↦ by exact_mod_cast hbs c hc)

/-- Computable boolean certificate that `evalPoly1Int cs x > 0` for all `x ∈ [L / D, H / D]`. -/
def checkBoxPos1Int (D : ℕ) (L H : ℤ) (cs : List ℤ) : Bool :=
  let bs := bernsteinScaled1Int (boxShift1Int D L H cs)
  !bs.isEmpty && bs.all (fun c ↦ decide (0 < c))

/-- Computable boolean certificate that `evalPoly1Int cs x ≥ 0` for all `x ∈ [L / D, H / D]`. -/
def checkBoxNonneg1Int (D : ℕ) (L H : ℤ) (cs : List ℤ) : Bool :=
  (bernsteinScaled1Int (boxShift1Int D L H cs)).all (fun c ↦ decide (0 ≤ c))

/-- Soundness of `checkBoxPos1Int`: `evalPoly1Int cs x > 0` on `[L / D, H / D]`. -/
theorem evalPoly1Int_pos_of_checkBoxPos1Int {D : ℕ} (hD : 0 < D) {L H : ℤ} (hLH : L ≤ H)
    {cs : List ℤ} (hcert : checkBoxPos1Int D L H cs = true)
    {x : ℝ} (hLx : (L : ℝ) / (D : ℝ) ≤ x) (hxH : x ≤ (H : ℝ) / (D : ℝ)) :
    0 < evalPoly1Int cs x := by
  simp only [checkBoxPos1Int, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨ζ, hζ0, hζ1, hxζ⟩ := exists_unit_param_int hD hLH hLx hxH
  have hB := evalBernstein1Int_pos hζ0 hζ1 hcert.1 hcert.2
  rw [evalBernstein1Int_bernsteinScaled1Int, evalPoly1Int_boxShift1Int hD, hxζ] at hB
  exact pos_of_mul_natPow_pos hD hB

/-- Soundness of `checkBoxNonneg1Int`: `evalPoly1Int cs x ≥ 0` on `[L / D, H / D]`. -/
theorem evalPoly1Int_nonneg_of_checkBoxNonneg1Int {D : ℕ} (hD : 0 < D) {L H : ℤ} (hLH : L ≤ H)
    {cs : List ℤ} (hcert : checkBoxNonneg1Int D L H cs = true)
    {x : ℝ} (hLx : (L : ℝ) / (D : ℝ) ≤ x) (hxH : x ≤ (H : ℝ) / (D : ℝ)) :
    0 ≤ evalPoly1Int cs x := by
  simp only [checkBoxNonneg1Int, List.all_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨ζ, hζ0, hζ1, hxζ⟩ := exists_unit_param_int hD hLH hLx hxH
  have hB := evalBernstein1Int_nonneg hζ0 hζ1 hcert
  rw [evalBernstein1Int_bernsteinScaled1Int, evalPoly1Int_boxShift1Int hD, hxζ] at hB
  exact nonneg_of_mul_natPow_nonneg hD hB

end OneDimInt

section OneDimRat

/-- Horner evaluation of a 1D rational polynomial `[a_0, a_1, ..., a_d]` at `x : ℝ`. -/
def evalPoly1Rat (cs : List ℚ) (x : ℝ) : ℝ := evalHorner (Rat.cast : ℚ → ℝ) x cs

@[simp, grind =] lemma evalPoly1Rat_nil (x : ℝ) : evalPoly1Rat [] x = 0 := rfl

@[simp, grind =] lemma evalPoly1Rat_cons (c : ℚ) (rest : List ℚ) (x : ℝ) :
    evalPoly1Rat (c :: rest) x = (c : ℝ) + x * evalPoly1Rat rest x := rfl

/-- Evaluate a 1D scaled Bernstein rational list `[c_0, ..., c_d]` at `ζ : ℝ`. -/
def evalBernstein1Rat (bs : List ℚ) (ζ : ℝ) : ℝ := evalWeighted (1 - ζ) ζ (Rat.cast : ℚ → ℝ) bs

@[simp, grind =] lemma evalBernstein1Rat_nil (ζ : ℝ) : evalBernstein1Rat [] ζ = 0 := rfl

@[simp, grind =] lemma evalBernstein1Rat_cons (c : ℚ) (rest : List ℚ) (ζ : ℝ) :
    evalBernstein1Rat (c :: rest) ζ =
      (c : ℝ) * (1 - ζ) ^ rest.length + ζ * evalBernstein1Rat rest ζ := rfl

/-- Affine box substitution `x = l + (h - l) ζ` on a 1D rational polynomial `cs`. -/
def affineShift1Rat (l h : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: rest => mulLinearAdd a l (h - l) (affineShift1Rat l h rest)

/-- Exact evaluation identity for `affineShift1Rat`. -/
theorem evalPoly1Rat_affineShift1Rat (l h : ℚ) (cs : List ℚ) (ζ : ℝ) :
    evalPoly1Rat (affineShift1Rat l h cs) ζ =
      evalPoly1Rat cs ((l : ℝ) + ((h : ℝ) - (l : ℝ)) * ζ) := by
  induction cs with
  | nil => simp [affineShift1Rat]
  | cons a _ ih =>
    simp only [affineShift1Rat, evalPoly1Rat, evalHorner_mulLinearAdd Rat.cast_add Rat.cast_mul,
      Rat.cast_sub]
    exact congrArg (fun u ↦ (a : ℝ) + ((l : ℝ) + ((h : ℝ) - (l : ℝ)) * ζ) * u) ih

/-- Division-free monomial-to-scaled-Bernstein conversion on 1D rational polynomials. -/
def bernsteinScaled1Rat (cs : List ℚ) : List ℚ := cs.foldl (fun acc c ↦ elevate1AddLast c acc) []

/-- Exact identity `evalBernstein1Rat (bernsteinScaled1Rat cs) ζ = evalPoly1Rat cs ζ`. -/
theorem evalBernstein1Rat_bernsteinScaled1Rat (cs : List ℚ) (ζ : ℝ) :
    evalBernstein1Rat (bernsteinScaled1Rat cs) ζ = evalPoly1Rat cs ζ := by
  simpa [bernsteinScaled1Rat, evalBernstein1Rat, evalPoly1Rat, evalWeighted] using
    (bernsteinScaled_foldl_spec Rat.cast_add cs [] ζ).2

/-- Nonnegativity of `evalBernstein1Rat bs ζ` on `[0, 1]` with nonnegative entries. -/
theorem evalBernstein1Rat_nonneg {bs : List ℚ} {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hbs : ∀ c ∈ bs, (0 : ℚ) ≤ c) : 0 ≤ evalBernstein1Rat bs ζ :=
  evalWeighted_nonneg hζ0 hζ1 (fun c hc ↦ by exact_mod_cast hbs c hc)

/-- Strict positivity of `evalBernstein1Rat bs ζ` on `[0, 1]` with nonempty positive entries. -/
theorem evalBernstein1Rat_pos {bs : List ℚ} {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hne : bs ≠ []) (hbs : ∀ c ∈ bs, (0 : ℚ) < c) : 0 < evalBernstein1Rat bs ζ :=
  evalWeighted_pos hζ0 hζ1 hne (fun c hc ↦ by exact_mod_cast hbs c hc)

/-- Computable boolean certificate that `evalPoly1Rat cs x > 0` for all `x ∈ [l, h]`. -/
def checkBoxPos1Rat (l h : ℚ) (cs : List ℚ) : Bool :=
  let bs := bernsteinScaled1Rat (affineShift1Rat l h cs)
  !bs.isEmpty && bs.all (fun c ↦ decide (0 < c))

/-- Computable boolean certificate that `evalPoly1Rat cs x ≥ 0` for all `x ∈ [l, h]`. -/
def checkBoxNonneg1Rat (l h : ℚ) (cs : List ℚ) : Bool :=
  (bernsteinScaled1Rat (affineShift1Rat l h cs)).all (fun c ↦ decide (0 ≤ c))

/-- Soundness of `checkBoxPos1Rat`: `evalPoly1Rat cs x > 0` on `[l, h]`. -/
theorem evalPoly1Rat_pos_of_checkBoxPos1Rat {l h : ℚ} (hlh : l ≤ h)
    {cs : List ℚ} (hcert : checkBoxPos1Rat l h cs = true)
    {x : ℝ} (hlx : (l : ℝ) ≤ x) (hxh : x ≤ (h : ℝ)) : 0 < evalPoly1Rat cs x := by
  simp only [checkBoxPos1Rat, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨ζ, hζ0, hζ1, hxζ⟩ := exists_unit_param_rat hlh hlx hxh
  have hB := evalBernstein1Rat_pos hζ0 hζ1 hcert.1 hcert.2
  rwa [evalBernstein1Rat_bernsteinScaled1Rat, evalPoly1Rat_affineShift1Rat, hxζ] at hB

/-- Soundness of `checkBoxNonneg1Rat`: `evalPoly1Rat cs x ≥ 0` on `[l, h]`. -/
theorem evalPoly1Rat_nonneg_of_checkBoxNonneg1Rat {l h : ℚ} (hlh : l ≤ h)
    {cs : List ℚ} (hcert : checkBoxNonneg1Rat l h cs = true)
    {x : ℝ} (hlx : (l : ℝ) ≤ x) (hxh : x ≤ (h : ℝ)) : 0 ≤ evalPoly1Rat cs x := by
  simp only [checkBoxNonneg1Rat, List.all_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨ζ, hζ0, hζ1, hxζ⟩ := exists_unit_param_rat hlh hlx hxh
  have hB := evalBernstein1Rat_nonneg hζ0 hζ1 hcert
  rwa [evalBernstein1Rat_bernsteinScaled1Rat, evalPoly1Rat_affineShift1Rat, hxζ] at hB

end OneDimRat

section TwoDimInt

/-- Horner evaluation of a 2D integer polynomial `cs` in `(x, y)` (outer in `x`, inner in `y`). -/
def evalPoly2Int (cs : List (List ℤ)) (x y : ℝ) : ℝ := evalHorner (fun r ↦ evalPoly1Int r y) x cs

@[simp, grind =] lemma evalPoly2Int_nil (x y : ℝ) : evalPoly2Int [] x y = 0 := rfl

@[simp, grind =] lemma evalPoly2Int_cons (row : List ℤ) (rest : List (List ℤ)) (x y : ℝ) :
    evalPoly2Int (row :: rest) x y = evalPoly1Int row y + x * evalPoly2Int rest x y := rfl

/-- Evaluate a 2D scaled Bernstein integer matrix `bs` at `(ξ, η) ∈ ℝ²`. -/
def evalBernstein2Int (bs : List (List ℤ)) (ξ η : ℝ) : ℝ :=
  evalWeighted (1 - ξ) ξ (fun r ↦ evalBernstein1Int r η) bs

@[simp, grind =] lemma evalBernstein2Int_nil (ξ η : ℝ) : evalBernstein2Int [] ξ η = 0 := rfl

@[simp, grind =] lemma evalBernstein2Int_cons (row : List ℤ) (rest : List (List ℤ)) (ξ η : ℝ) :
    evalBernstein2Int (row :: rest) ξ η =
      evalBernstein1Int row η * (1 - ξ) ^ rest.length + ξ * evalBernstein2Int rest ξ η := rfl

/-- Division-free 2D box substitution mapping `[Lx/Dx, Hx/Dx] × [Ly/Dy, Hy/Dy]` to `[0, 1]²`. -/
def boxShift2Int (Dx : ℕ) (Lx Hx : ℤ) (Dy : ℕ) (Ly Hy : ℤ) (cs : List (List ℤ)) : List (List ℤ) :=
  map2DIntFixed cs.length (maxLen1 cs) (boxShift1Int Dx Lx Hx) (boxShift1Int Dy Ly Hy) cs

/-- Division-free 2D monomial-to-scaled-Bernstein conversion on `cs`. -/
def bernsteinScaled2Int (cs : List (List ℤ)) : List (List ℤ) :=
  map2DIntFixed cs.length (maxLen1 cs) bernsteinScaled1Int bernsteinScaled1Int cs

/-- Exact evaluation identity for `boxShift2Int` when `0 < Dx` and `0 < Dy`. -/
theorem evalPoly2Int_boxShift2Int {Dx Dy : ℕ} (hDx : 0 < Dx) (hDy : 0 < Dy)
    (Lx Hx Ly Hy : ℤ) (cs : List (List ℤ)) (ξ η : ℝ) :
    evalPoly2Int (boxShift2Int Dx Lx Hx Dy Ly Hy cs) ξ η =
      (Dy : ℝ) ^ (maxLen1 cs - 1) * ((Dx : ℝ) ^ (cs.length - 1) * evalPoly2Int cs
        (((Lx : ℝ) + ((Hx : ℝ) - (Lx : ℝ)) * ξ) / (Dx : ℝ))
        (((Ly : ℝ) + ((Hy : ℝ) - (Ly : ℝ)) * η) / (Dy : ℝ))) := by
  simpa only [boxShift2Int, evalPoly2Int, evalPoly1Int, evalWeighted_one, evalWeighted_one_fun]
    using evalWeighted_map2DIntFixed (nx := cs.length) (ny := maxLen1 cs)
      (wx := 1) (tx := ξ) (wy := 1) (ty := η) (length_boxShift1Int Dx Lx Hx)
      (fun L hL ↦ by rw [evalWeighted_one, ← hL]; exact evalPoly1Int_boxShift1Int hDx Lx Hx L ξ)
      (fun L hL ↦ by rw [evalWeighted_one, ← hL]; exact evalPoly1Int_boxShift1Int hDy Ly Hy L η)
      le_rfl (fun _ hr ↦ mem_le_foldl_max List.length cs 0 hr)

/-- Exact identity `evalBernstein2Int (bernsteinScaled2Int cs) ξ η = evalPoly2Int cs ξ η`. -/
theorem evalBernstein2Int_bernsteinScaled2Int (cs : List (List ℤ)) (ξ η : ℝ) :
    evalBernstein2Int (bernsteinScaled2Int cs) ξ η = evalPoly2Int cs ξ η := by
  simpa only [bernsteinScaled2Int, evalBernstein2Int, evalBernstein1Int, evalPoly2Int,
    evalPoly1Int, one_mul] using evalWeighted_map2DIntFixed (nx := cs.length) (ny := maxLen1 cs)
      (wx := 1 - ξ) (tx := ξ) (wy := 1 - η) (ty := η) (cx := 1) (cy := 1) (x' := ξ) (y' := η)
      length_bernsteinScaled1Int
      (fun L _ ↦ by simpa only [evalBernstein1Int, evalPoly1Int, one_mul] using
        evalBernstein1Int_bernsteinScaled1Int L ξ)
      (fun L _ ↦ by simpa only [evalBernstein1Int, evalPoly1Int, one_mul] using
        evalBernstein1Int_bernsteinScaled1Int L η)
      le_rfl (fun _ hr ↦ mem_le_foldl_max List.length cs 0 hr)

/-- Nonnegativity of `evalBernstein2Int bs ξ η` on `[0, 1]²` with nonnegative entries. -/
theorem evalBernstein2Int_nonneg {bs : List (List ℤ)} {ξ η : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hbs : ∀ row ∈ bs, ∀ c ∈ row, (0 : ℤ) ≤ c) : 0 ≤ evalBernstein2Int bs ξ η :=
  evalWeighted_nonneg hξ0 hξ1 fun row hrow ↦ evalBernstein1Int_nonneg hη0 hη1 (hbs row hrow)

/-- Strict positivity of `evalBernstein2Int bs ξ η` on `[0, 1]²` with nonempty positive entries. -/
theorem evalBernstein2Int_pos {bs : List (List ℤ)} {ξ η : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hne : bs ≠ []) (hbs : ∀ row ∈ bs, row ≠ [] ∧ ∀ c ∈ row, (0 : ℤ) < c) :
    0 < evalBernstein2Int bs ξ η :=
  evalWeighted_pos hξ0 hξ1 hne fun row hrow ↦
    evalBernstein1Int_pos hη0 hη1 (hbs row hrow).1 (hbs row hrow).2

/-- Computable boolean certificate that `evalPoly2Int cs x y > 0` on the 2D rational box. -/
def checkBoxPos2Int (Dx : ℕ) (Lx Hx : ℤ) (Dy : ℕ) (Ly Hy : ℤ) (cs : List (List ℤ)) : Bool :=
  let bs := bernsteinScaled2Int (boxShift2Int Dx Lx Hx Dy Ly Hy cs)
  !bs.isEmpty && bs.all (fun row ↦ !row.isEmpty && row.all (fun c ↦ decide (0 < c)))

/-- Computable boolean certificate that `evalPoly2Int cs x y ≥ 0` on the 2D rational box. -/
def checkBoxNonneg2Int (Dx : ℕ) (Lx Hx : ℤ) (Dy : ℕ) (Ly Hy : ℤ) (cs : List (List ℤ)) : Bool :=
  (bernsteinScaled2Int (boxShift2Int Dx Lx Hx Dy Ly Hy cs)).all
    (fun row ↦ row.all (fun c ↦ decide (0 ≤ c)))

/-- Soundness of `checkBoxPos2Int`: `evalPoly2Int cs x y > 0` on the 2D rational box. -/
theorem evalPoly2Int_pos_of_checkBoxPos2Int {Dx Dy : ℕ} (hDx : 0 < Dx) (hDy : 0 < Dy)
    {Lx Hx Ly Hy : ℤ} (hLxHx : Lx ≤ Hx) (hLyHy : Ly ≤ Hy)
    {cs : List (List ℤ)} (hcert : checkBoxPos2Int Dx Lx Hx Dy Ly Hy cs = true)
    {x y : ℝ} (hxL : (Lx : ℝ) / (Dx : ℝ) ≤ x) (hxH : x ≤ (Hx : ℝ) / (Dx : ℝ))
    (hyL : (Ly : ℝ) / (Dy : ℝ) ≤ y) (hyH : y ≤ (Hy : ℝ) / (Dy : ℝ)) :
    0 < evalPoly2Int cs x y := by
  simp only [checkBoxPos2Int, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨ξ, hξ0, hξ1, hxξ⟩ := exists_unit_param_int hDx hLxHx hxL hxH
  obtain ⟨η, hη0, hη1, hyη⟩ := exists_unit_param_int hDy hLyHy hyL hyH
  have hB := evalBernstein2Int_pos hξ0 hξ1 hη0 hη1 hcert.1 hcert.2
  rw [evalBernstein2Int_bernsteinScaled2Int, evalPoly2Int_boxShift2Int hDx hDy, hxξ, hyη] at hB
  exact pos_of_mul_natPow_pos hDx (pos_of_mul_natPow_pos hDy hB)

/-- Soundness of `checkBoxNonneg2Int`: `evalPoly2Int cs x y ≥ 0` on the 2D rational box. -/
theorem evalPoly2Int_nonneg_of_checkBoxNonneg2Int {Dx Dy : ℕ} (hDx : 0 < Dx) (hDy : 0 < Dy)
    {Lx Hx Ly Hy : ℤ} (hLxHx : Lx ≤ Hx) (hLyHy : Ly ≤ Hy)
    {cs : List (List ℤ)} (hcert : checkBoxNonneg2Int Dx Lx Hx Dy Ly Hy cs = true)
    {x y : ℝ} (hxL : (Lx : ℝ) / (Dx : ℝ) ≤ x) (hxH : x ≤ (Hx : ℝ) / (Dx : ℝ))
    (hyL : (Ly : ℝ) / (Dy : ℝ) ≤ y) (hyH : y ≤ (Hy : ℝ) / (Dy : ℝ)) :
    0 ≤ evalPoly2Int cs x y := by
  simp only [checkBoxNonneg2Int, List.all_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨ξ, hξ0, hξ1, hxξ⟩ := exists_unit_param_int hDx hLxHx hxL hxH
  obtain ⟨η, hη0, hη1, hyη⟩ := exists_unit_param_int hDy hLyHy hyL hyH
  have hB := evalBernstein2Int_nonneg hξ0 hξ1 hη0 hη1 hcert
  rw [evalBernstein2Int_bernsteinScaled2Int, evalPoly2Int_boxShift2Int hDx hDy, hxξ, hyη] at hB
  exact nonneg_of_mul_natPow_nonneg hDx (nonneg_of_mul_natPow_nonneg hDy hB)

end TwoDimInt

section ThreeDimInt

/-- Horner evaluation of a 3D integer polynomial `cs` in `(x, y, z)`. -/
def evalPoly3Int (cs : List (List (List ℤ))) (x y z : ℝ) : ℝ :=
  evalHorner (fun s ↦ evalPoly2Int s y z) x cs

@[simp, grind =] lemma evalPoly3Int_nil (x y z : ℝ) : evalPoly3Int [] x y z = 0 := rfl

@[simp, grind =] lemma evalPoly3Int_cons (s : List (List ℤ)) (r : List (List (List ℤ)))
    (x y z : ℝ) : evalPoly3Int (s :: r) x y z = evalPoly2Int s y z + x * evalPoly3Int r x y z := rfl

/-- Evaluate a 3D scaled Bernstein integer tensor `bs` at `(ξ, η, ζ) ∈ ℝ³`. -/
def evalBernstein3Int (bs : List (List (List ℤ))) (ξ η ζ : ℝ) : ℝ :=
  evalWeighted (1 - ξ) ξ (fun s ↦ evalBernstein2Int s η ζ) bs

@[simp, grind =] lemma evalBernstein3Int_nil (ξ η ζ : ℝ) : evalBernstein3Int [] ξ η ζ = 0 := rfl

@[simp, grind =] lemma evalBernstein3Int_cons (s : List (List ℤ)) (r : List (List (List ℤ)))
    (ξ η ζ : ℝ) : evalBernstein3Int (s :: r) ξ η ζ =
      evalBernstein2Int s η ζ * (1 - ξ) ^ r.length + ξ * evalBernstein3Int r ξ η ζ := rfl

/-- Division-free 3D box substitution mapping a 3D rational box to `[0, 1]³`. -/
def boxShift3Int (Dx : ℕ) (Lx Hx : ℤ) (Dy : ℕ) (Ly Hy : ℤ) (Dz : ℕ) (Lz Hz : ℤ)
    (cs : List (List (List ℤ))) : List (List (List ℤ)) :=
  map3DInt (boxShift1Int Dx Lx Hx) (boxShift1Int Dy Ly Hy) (boxShift1Int Dz Lz Hz) cs

/-- Division-free 3D monomial-to-scaled-Bernstein conversion on `cs`. -/
def bernsteinScaled3Int (cs : List (List (List ℤ))) : List (List (List ℤ)) :=
  map3DInt bernsteinScaled1Int bernsteinScaled1Int bernsteinScaled1Int cs

/-- Exact evaluation identity for `boxShift3Int` when `0 < Dx`, `0 < Dy`, and `0 < Dz`. -/
theorem evalPoly3Int_boxShift3Int {Dx Dy Dz : ℕ} (hDx : 0 < Dx) (hDy : 0 < Dy) (hDz : 0 < Dz)
    (Lx Hx Ly Hy Lz Hz : ℤ) (cs : List (List (List ℤ))) (ξ η ζ : ℝ) :
    evalPoly3Int (boxShift3Int Dx Lx Hx Dy Ly Hy Dz Lz Hz cs) ξ η ζ =
      (Dx : ℝ) ^ (cs.length - 1) * ((Dz : ℝ) ^ (maxLen2Z cs - 1) * ((Dy : ℝ) ^ (maxLen2Y cs - 1) *
        evalPoly3Int cs (((Lx : ℝ) + ((Hx : ℝ) - (Lx : ℝ)) * ξ) / (Dx : ℝ))
          (((Ly : ℝ) + ((Hy : ℝ) - (Ly : ℝ)) * η) / (Dy : ℝ))
          (((Lz : ℝ) + ((Hz : ℝ) - (Lz : ℝ)) * ζ) / (Dz : ℝ)))) := by
  simpa only [boxShift3Int, evalPoly3Int, evalPoly2Int, evalPoly1Int, evalWeighted_one,
    evalWeighted_one_fun] using evalWeighted_map3DInt (cs := cs)
      (wx := 1) (tx := ξ) (wy := 1) (ty := η) (wz := 1) (tz := ζ)
      (length_boxShift1Int Dx Lx Hx) (length_boxShift1Int Dy Ly Hy) (length_boxShift1Int Dz Lz Hz)
      (fun L hL ↦ by rw [evalWeighted_one, ← hL]; exact evalPoly1Int_boxShift1Int hDx Lx Hx L ξ)
      (fun L hL ↦ by rw [evalWeighted_one, ← hL]; exact evalPoly1Int_boxShift1Int hDy Ly Hy L η)
      (fun L hL ↦ by rw [evalWeighted_one, ← hL]; exact evalPoly1Int_boxShift1Int hDz Lz Hz L ζ)

/-- Exact identity `evalBernstein3Int (bernsteinScaled3Int cs) ξ η ζ = evalPoly3Int cs ξ η ζ`. -/
theorem evalBernstein3Int_bernsteinScaled3Int (cs : List (List (List ℤ))) (ξ η ζ : ℝ) :
    evalBernstein3Int (bernsteinScaled3Int cs) ξ η ζ = evalPoly3Int cs ξ η ζ := by
  simpa only [bernsteinScaled3Int, evalBernstein3Int, evalBernstein2Int, evalBernstein1Int,
    evalPoly3Int, evalPoly2Int, evalPoly1Int, one_mul] using evalWeighted_map3DInt (cs := cs)
      (wx := 1 - ξ) (tx := ξ) (wy := 1 - η) (ty := η) (wz := 1 - ζ) (tz := ζ)
      (cx := 1) (cy := 1) (cz := 1) (x' := ξ) (y' := η) (z' := ζ)
      length_bernsteinScaled1Int length_bernsteinScaled1Int length_bernsteinScaled1Int
      (fun L _ ↦ by simpa only [evalBernstein1Int, evalPoly1Int, one_mul] using
        evalBernstein1Int_bernsteinScaled1Int L ξ)
      (fun L _ ↦ by simpa only [evalBernstein1Int, evalPoly1Int, one_mul] using
        evalBernstein1Int_bernsteinScaled1Int L η)
      (fun L _ ↦ by simpa only [evalBernstein1Int, evalPoly1Int, one_mul] using
        evalBernstein1Int_bernsteinScaled1Int L ζ)

/-- Nonnegativity of `evalBernstein3Int bs ξ η ζ` on `[0, 1]³` with nonnegative entries. -/
theorem evalBernstein3Int_nonneg {bs : List (List (List ℤ))} {ξ η ζ : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hbs : ∀ slice ∈ bs, ∀ row ∈ slice, ∀ c ∈ row, (0 : ℤ) ≤ c) :
    0 ≤ evalBernstein3Int bs ξ η ζ :=
  evalWeighted_nonneg hξ0 hξ1 fun slice hslice ↦
    evalBernstein2Int_nonneg hη0 hη1 hζ0 hζ1 (hbs slice hslice)

/-- Strict positivity of `evalBernstein3Int bs ξ η ζ` on `[0, 1]³` with nonempty positive entries.
-/
theorem evalBernstein3Int_pos {bs : List (List (List ℤ))} {ξ η ζ : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hne : bs ≠ [])
    (hbs : ∀ slice ∈ bs, slice ≠ [] ∧ ∀ row ∈ slice, row ≠ [] ∧ ∀ c ∈ row, (0 : ℤ) < c) :
    0 < evalBernstein3Int bs ξ η ζ :=
  evalWeighted_pos hξ0 hξ1 hne fun slice hslice ↦
    evalBernstein2Int_pos hη0 hη1 hζ0 hζ1 (hbs slice hslice).1 (hbs slice hslice).2

/-- Computable boolean certificate that `evalPoly3Int cs x y z > 0` on the 3D rational box. -/
def checkBoxPos3Int (Dx : ℕ) (Lx Hx : ℤ) (Dy : ℕ) (Ly Hy : ℤ) (Dz : ℕ) (Lz Hz : ℤ)
    (cs : List (List (List ℤ))) : Bool :=
  let bs := bernsteinScaled3Int (boxShift3Int Dx Lx Hx Dy Ly Hy Dz Lz Hz cs)
  !bs.isEmpty && bs.all (fun slice ↦ !slice.isEmpty &&
    slice.all (fun row ↦ !row.isEmpty && row.all (fun c ↦ decide (0 < c))))

/-- Computable boolean certificate that `evalPoly3Int cs x y z ≥ 0` on the 3D rational box. -/
def checkBoxNonneg3Int (Dx : ℕ) (Lx Hx : ℤ) (Dy : ℕ) (Ly Hy : ℤ) (Dz : ℕ) (Lz Hz : ℤ)
    (cs : List (List (List ℤ))) : Bool :=
  (bernsteinScaled3Int (boxShift3Int Dx Lx Hx Dy Ly Hy Dz Lz Hz cs)).all
    (fun slice ↦ slice.all (fun row ↦ row.all (fun c ↦ decide (0 ≤ c))))

/-- Soundness of `checkBoxPos3Int`: `evalPoly3Int cs x y z > 0` on the 3D rational box. -/
theorem evalPoly3Int_pos_of_checkBoxPos3Int {Dx Dy Dz : ℕ}
    (hDx : 0 < Dx) (hDy : 0 < Dy) (hDz : 0 < Dz)
    {Lx Hx Ly Hy Lz Hz : ℤ} (hLxHx : Lx ≤ Hx) (hLyHy : Ly ≤ Hy) (hLzHz : Lz ≤ Hz)
    {cs : List (List (List ℤ))} (hcert : checkBoxPos3Int Dx Lx Hx Dy Ly Hy Dz Lz Hz cs = true)
    {x y z : ℝ} (hxL : (Lx : ℝ) / (Dx : ℝ) ≤ x) (hxH : x ≤ (Hx : ℝ) / (Dx : ℝ))
    (hyL : (Ly : ℝ) / (Dy : ℝ) ≤ y) (hyH : y ≤ (Hy : ℝ) / (Dy : ℝ))
    (hzL : (Lz : ℝ) / (Dz : ℝ) ≤ z) (hzH : z ≤ (Hz : ℝ) / (Dz : ℝ)) :
    0 < evalPoly3Int cs x y z := by
  simp only [checkBoxPos3Int, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨ξ, hξ0, hξ1, hxξ⟩ := exists_unit_param_int hDx hLxHx hxL hxH
  obtain ⟨η, hη0, hη1, hyη⟩ := exists_unit_param_int hDy hLyHy hyL hyH
  obtain ⟨ζ, hζ0, hζ1, hzζ⟩ := exists_unit_param_int hDz hLzHz hzL hzH
  have hB := evalBernstein3Int_pos hξ0 hξ1 hη0 hη1 hζ0 hζ1 hcert.1 hcert.2
  rw [evalBernstein3Int_bernsteinScaled3Int, evalPoly3Int_boxShift3Int hDx hDy hDz,
    hxξ, hyη, hzζ] at hB
  exact pos_of_mul_natPow_pos hDy (pos_of_mul_natPow_pos hDz (pos_of_mul_natPow_pos hDx hB))

/-- Soundness of `checkBoxNonneg3Int`: `evalPoly3Int cs x y z ≥ 0` on the 3D rational box. -/
theorem evalPoly3Int_nonneg_of_checkBoxNonneg3Int {Dx Dy Dz : ℕ}
    (hDx : 0 < Dx) (hDy : 0 < Dy) (hDz : 0 < Dz)
    {Lx Hx Ly Hy Lz Hz : ℤ} (hLxHx : Lx ≤ Hx) (hLyHy : Ly ≤ Hy) (hLzHz : Lz ≤ Hz)
    {cs : List (List (List ℤ))} (hcert : checkBoxNonneg3Int Dx Lx Hx Dy Ly Hy Dz Lz Hz cs = true)
    {x y z : ℝ} (hxL : (Lx : ℝ) / (Dx : ℝ) ≤ x) (hxH : x ≤ (Hx : ℝ) / (Dx : ℝ))
    (hyL : (Ly : ℝ) / (Dy : ℝ) ≤ y) (hyH : y ≤ (Hy : ℝ) / (Dy : ℝ))
    (hzL : (Lz : ℝ) / (Dz : ℝ) ≤ z) (hzH : z ≤ (Hz : ℝ) / (Dz : ℝ)) :
    0 ≤ evalPoly3Int cs x y z := by
  simp only [checkBoxNonneg3Int, List.all_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨ξ, hξ0, hξ1, hxξ⟩ := exists_unit_param_int hDx hLxHx hxL hxH
  obtain ⟨η, hη0, hη1, hyη⟩ := exists_unit_param_int hDy hLyHy hyL hyH
  obtain ⟨ζ, hζ0, hζ1, hzζ⟩ := exists_unit_param_int hDz hLzHz hzL hzH
  have hB := evalBernstein3Int_nonneg hξ0 hξ1 hη0 hη1 hζ0 hζ1 hcert
  rw [evalBernstein3Int_bernsteinScaled3Int, evalPoly3Int_boxShift3Int hDx hDy hDz,
    hxξ, hyη, hzζ] at hB
  exact nonneg_of_mul_natPow_nonneg hDy
    (nonneg_of_mul_natPow_nonneg hDz (nonneg_of_mul_natPow_nonneg hDx hB))

end ThreeDimInt

section Witnesses
-- 1D integer positive & negative, 1D rational, 2D integer, and 3D integer kernel witnesses.
private example : checkBoxPos1Int 4 1 3 [2, -2, 1] = true := by decide

private example : checkBoxPos1Int 1 0 1 [-1, 2] = false := by decide

private example : checkBoxPos1Rat (1 / 4) (3 / 4) [1 / 2, -1, 1] = true := by decide +kernel

private example : checkBoxPos2Int 2 (-1) 1 2 (-1) 1 [[1, 0, 1], [0, -1], [1]] = true := by decide

private example :
    checkBoxPos3Int 2 (-1) 1 2 (-1) 1 2 (-1) 1
      [[[2, 0, 1], [0, -1], [1]], [[0], [-1]], [[1]]] = true := by decide
end Witnesses

end Polynomial
