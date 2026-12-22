module

public import PaperLib.Computability.RegularSequence.BasicExt
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Computability.AutomaticSequence

import PaperLib.Computability.RegularSequence.Closure
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Linear Representations, Kronecker Multiplication, and Subword-Sum Counting

This module develops the matrix-linear-representation theory of `k`-regular sequences over
Noetherian rings on top of `PaperLib.Computability.IsKRegular`
(`PaperLib.Computability.RegularSequence.Basic` and
`PaperLib.Computability.RegularSequence.BasicExt`).

We establish:
- **Linear representations (`Computability.RegularLinearRep`)**: matrix representations
  `(leftVec, mat, rightVec)` of dimension `d` in base `k` over a semiring `R`, together with word
  matrix evaluation `evalMat` and sequence evaluation `eval` on base-`k` digits
  (`Nat.digits k n`).
- **Equivalence with `k`-regularity**
  (`PaperLib.Computability.isKRegular_iff_exists_regularLinearRep`,
  `Computability.isRegularSequence_iff_exists_regularLinearRep`):
  for `2 ≤ k` and a Noetherian ring `R` (`[Ring R] [IsNoetherianRing R]`), a sequence
  `a : ℕ → R` is `(R, k)`-regular if and only if it is computed by a `k`-regular linear
  representation (and indeed by one satisfying the trailing-zero fixed-vector condition
  `rep.mat 0 *ᵥ rep.rightVec = rep.rightVec`).
- **Kronecker product and pointwise multiplication**: over a commutative semiring `R`, the
  Kronecker product `RegularLinearRep.kronecker` computes the pointwise product of two linear
  representations; the `Computability.IsRegularSequence` multiplicative closure lemmas and
  `Computability.regularSubring` delegate directly to the canonical
  `PaperLib.Computability.IsKRegular` multiplicative API in `Basic.lean`.
- **Automatic subword-sum counting (`Computability.orderedSumCount`)**: for any `k`-automatic
  sequence `x : ℕ → A` (`[NeZero k]`) and any word `w : List A`, the sequence counting strictly
  increasing subword occurrences `(e₀ < ... < e_{ℓ-1})` of `w` in `x` whose indices sum to `n` is
  `(ℤ, k)`-regular (`PaperLib.Computability.isKRegular_orderedSumCount`,
  `Computability.isRegularSequence_orderedSumCount`).

## Main declarations

- `Computability.RegularLinearRep`, `Computability.RegularLinearRep.evalMat`,
  `Computability.RegularLinearRep.eval`, `Computability.RegularLinearRep.const`.
- `Computability.RegularLinearRep.isKRegular`,
  `PaperLib.Computability.IsKRegular.exists_regularLinearRep`,
  `PaperLib.Computability.isKRegular_iff_exists_regularLinearRep`,
  `Computability.RegularLinearRep.isRegularSequence`,
  `Computability.IsRegularSequence.exists_regularLinearRep`,
  `Computability.isRegularSequence_iff_exists_regularLinearRep`.
- `Computability.RegularLinearRep.kronecker`, `Computability.RegularLinearRep.evalMat_kronecker`,
  `Computability.RegularLinearRep.eval_kronecker`, `Computability.IsRegularSequence.mul`,
  `Computability.IsRegularSequence.pow`, `Computability.IsRegularSequence.finset_prod`,
  `Computability.regularSubring`, `Computability.regularSubring_eq_isKRegularSubring`.
- `Computability.orderedSumCount`, `Computability.orderedSumCount_nil`,
  `PaperLib.Computability.isKRegular_orderedSumCount`,
  `Computability.isRegularSequence_orderedSumCount`.
- `Computability.exists_regularLinearRep_natCast_dim_two`,
  `Computability.isRegularSequence_sq_intSeq`,
  `Computability.not_isAutomatic_sq_intSeq`,
  `Computability.isRegularSequence_orderedSumCount_parity`,
  `Computability.orderedSumCount_parity_one`.

## References

* Antoine Renard, Michel Rigo, Markus A. Whiteland, *q-Parikh matrices and q-deformed binomial
  coefficients of words*, arXiv:2402.05657 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Computability

open TauCeti

/-! ### Linear representations and word evaluation -/

/-- A `d`-dimensional `k`-regular linear representation over a semiring `R`, consisting of a row
vector `leftVec`, transition matrices `mat : Fin k → Matrix (Fin d) (Fin d) R` indexed by base-`k`
digits, and a column vector `rightVec`. -/
@[ext]
structure RegularLinearRep (k : ℕ) (R : Type*) (d : ℕ) [Semiring R] where
  /-- The initial left vector `u : Fin d → R`. -/
  leftVec : Fin d → R
  /-- The digit transition matrices `μ(r) : Matrix (Fin d) (Fin d) R` for `r : Fin k`. -/
  mat : Fin k → Matrix (Fin d) (Fin d) R
  /-- The terminal right vector `v : Fin d → R`. -/
  rightVec : Fin d → R

namespace RegularLinearRep

section Semiring

variable {k d : ℕ} {R : Type*} [Semiring R] (rep : RegularLinearRep k R d)

/-- The matrix product `(w.map rep.mat).prod` obtained by multiplying transition matrices along a
digit word `w : List (Fin k)` from head to tail. -/
def evalMat (w : List (Fin k)) : Matrix (Fin d) (Fin d) R :=
  (w.map rep.mat).prod

/-- Definitional unfolding of `RegularLinearRep.evalMat`. -/
theorem evalMat_def (w : List (Fin k)) : rep.evalMat w = (w.map rep.mat).prod :=
  (rfl)

/-- Evaluating `RegularLinearRep.evalMat` on the empty word returns the identity matrix `1`. -/
@[simp, grind =]
theorem evalMat_nil : rep.evalMat [] = 1 := by
  simp [evalMat_def]

/-- Evaluating `RegularLinearRep.evalMat` on `r :: w` multiplies `rep.mat r` on the left. -/
@[simp, grind =]
theorem evalMat_cons (r : Fin k) (w : List (Fin k)) :
    rep.evalMat (r :: w) = rep.mat r * rep.evalMat w := by
  simp [evalMat_def]

/-- Evaluating `RegularLinearRep.evalMat` on an appended word `w₁ ++ w₂` multiplies the matrix
evaluations. -/
@[simp, grind =]
theorem evalMat_append (w₁ w₂ : List (Fin k)) :
    rep.evalMat (w₁ ++ w₂) = rep.evalMat w₁ * rep.evalMat w₂ := by
  simp [evalMat_def]

/-- The sequence value computed by `rep` at `n : ℕ`, obtained by feeding the least-significant-first
base-`k` digit list `(Nat.digits k n).map (Fin.ofNat k)` to `rep.evalMat` between `rep.leftVec`
and `rep.rightVec`. -/
def eval [NeZero k] (n : ℕ) : R :=
  rep.leftVec ⬝ᵥ rep.evalMat ((Nat.digits k n).map (Fin.ofNat k)) *ᵥ rep.rightVec

/-- Definitional unfolding of `RegularLinearRep.eval`. -/
theorem eval_def [NeZero k] (n : ℕ) :
    rep.eval n =
      rep.leftVec ⬝ᵥ rep.evalMat ((Nat.digits k n).map (Fin.ofNat k)) *ᵥ rep.rightVec :=
  (rfl)

/-- Evaluating a linear representation at `0` gives the dot product `rep.leftVec ⬝ᵥ rep.rightVec`.
-/
@[simp, grind =]
theorem eval_zero [NeZero k] : rep.eval 0 = rep.leftVec ⬝ᵥ rep.rightVec := by
  simp [eval_def]

private lemma finOfNat_val_eq_self {k : ℕ} [NeZero k] (r : Fin k) :
    Fin.ofNat k r.val = r :=
  Fin.ext (Nat.mod_eq_of_lt r.isLt)

private lemma evalMat_digits_mul_add_of_ne_zero [NeZero k] (hk : 2 ≤ k) (n : ℕ) (r : Fin k)
    (hnr : n ≠ 0 ∨ r.val ≠ 0) :
    rep.evalMat ((Nat.digits k (k * n + r.val)).map (Fin.ofNat k)) =
      rep.mat r * rep.evalMat ((Nat.digits k n).map (Fin.ofNat k)) := by
  rw [add_comm, Nat.digits_add k (by omega) r.val n r.isLt hnr.symm, List.map_cons,
    finOfNat_val_eq_self, evalMat_cons]

/-- For `2 ≤ k`, whenever `n ≠ 0 ∨ r.1 ≠ 0`, `rep.eval (k * n + r.1)` factors through `rep.mat r`.
-/
theorem eval_mul_add_of_ne_zero [NeZero k] (hk : 2 ≤ k) {n : ℕ} {r : Fin k}
    (hnr : n ≠ 0 ∨ r.val ≠ 0) :
    rep.eval (k * n + r.val) =
      rep.leftVec ⬝ᵥ
        (rep.mat r * rep.evalMat ((Nat.digits k n).map (Fin.ofNat k))) *ᵥ rep.rightVec := by
  rw [eval_def, evalMat_digits_mul_add_of_ne_zero rep hk n r hnr]

/-- For `2 ≤ k`, if `rep.mat 0 *ᵥ rep.rightVec = rep.rightVec`, then the recurrence
`rep.eval (k * n + r.1) = rep.leftVec ⬝ᵥ (rep.mat r * rep.evalMat ...) *ᵥ rep.rightVec` holds
without exception at `(n, r) = (0, 0)`. -/
theorem eval_mul_add_of_fixed [NeZero k] (hk : 2 ≤ k)
    (hfixed : rep.mat 0 *ᵥ rep.rightVec = rep.rightVec) (n : ℕ) (r : Fin k) :
    rep.eval (k * n + r.val) =
      rep.leftVec ⬝ᵥ
        (rep.mat r * rep.evalMat ((Nat.digits k n).map (Fin.ofNat k))) *ᵥ rep.rightVec := by
  rcases eq_or_ne n 0 with rfl | hn
  · rcases eq_or_ne r.val 0 with hr0 | hr0
    · have hr : r = 0 := Fin.ext hr0
      subst hr
      simp [hfixed]
    · exact rep.eval_mul_add_of_ne_zero hk (Or.inr hr0)
  · exact rep.eval_mul_add_of_ne_zero hk (Or.inl hn)

/-- If every transition matrix of `rep` fixes `rep.rightVec`, then `rep.eval` is constant. -/
theorem eval_of_forall_mat_mulVec [NeZero k]
    (hfix : ∀ r : Fin k, rep.mat r *ᵥ rep.rightVec = rep.rightVec) (n : ℕ) :
    rep.eval n = rep.leftVec ⬝ᵥ rep.rightVec := by
  have hword : ∀ w : List (Fin k), rep.evalMat w *ᵥ rep.rightVec = rep.rightVec := by
    intro w
    induction w with
    | nil => simp
    | cons r w ih => rw [evalMat_cons, ← Matrix.mulVec_mulVec, ih, hfix r]
  rw [eval_def, hword]

end Semiring

section Const

/-- The `1`-dimensional `k`-regular linear representation evaluating identically to `c`. -/
def const (k : ℕ) {R : Type*} [Semiring R] (c : R) : RegularLinearRep k R 1 where
  leftVec := fun _ ↦ c
  mat := fun _ ↦ 1
  rightVec := fun _ ↦ 1

/-- Definitional unfolding of `RegularLinearRep.const`. -/
theorem const_def (k : ℕ) {R : Type*} [Semiring R] (c : R) :
    const k c = { leftVec := fun _ ↦ c, mat := fun _ ↦ 1, rightVec := fun _ ↦ 1 } :=
  (rfl)

@[simp, grind =]
theorem const_leftVec (k : ℕ) {R : Type*} [Semiring R] (c : R) :
    (const k c).leftVec = fun _ ↦ c :=
  (rfl)

@[simp, grind =]
theorem const_mat (k : ℕ) {R : Type*} [Semiring R] (c : R) :
    (const k c).mat = fun _ ↦ 1 :=
  (rfl)

@[simp, grind =]
theorem const_rightVec (k : ℕ) {R : Type*} [Semiring R] (c : R) :
    (const k c).rightVec = fun _ ↦ 1 :=
  (rfl)

/-- The constant linear representation `RegularLinearRep.const k c` evaluates to `c` at every
`n : ℕ`. -/
@[simp, grind =]
theorem eval_const {k : ℕ} [NeZero k] {R : Type*} [Semiring R] (c : R) (n : ℕ) :
    (const k c).eval n = c := by
  rw [eval_of_forall_mat_mulVec _ (fun _ ↦ by simp), const_leftVec, const_rightVec]
  simp [dotProduct]

end Const

/-! ### Equivalence with `k`-regularity over Noetherian rings -/

section NoetherianEquiv

/-- Every sequence computed by a `k`-regular linear representation (`[NeZero k]`) over a Noetherian
ring `R` is `(R, k)`-regular. -/
theorem isKRegular {k d : ℕ} [NeZero k] {R : Type*} [Ring R] [IsNoetherianRing R]
    (rep : RegularLinearRep k R d) : PaperLib.Computability.IsKRegular R k rep.eval := by
  obtain rfl | hk : k = 1 ∨ 2 ≤ k := by
    have := NeZero.ne k
    omega
  · exact PaperLib.Computability.isKRegular_of_le_one le_rfl rep.eval
  let δ₀ : ℕ → R := fun n ↦ if n = 0 then 1 else 0
  let φ : Fin d → ℕ → R := fun i n ↦
    (rep.evalMat ((Nat.digits k n).map (Fin.ofNat k)) *ᵥ rep.rightVec) i
  let S : Set (ℕ → R) := {δ₀} ∪ Set.range φ
  let N : Submodule R (ℕ → R) := Submodule.span R S
  have hSfin : S.Finite := (Set.finite_singleton δ₀).union (Set.finite_range φ)
  have hN : N.FG := Submodule.fg_span hSfin
  have hδ₀ : δ₀ ∈ N := Submodule.subset_span (Set.mem_union_left _ (Set.mem_singleton _))
  have hφ : ∀ i : Fin d, φ i ∈ N := fun i ↦
    Submodule.subset_span (Set.mem_union_right _ (Set.mem_range_self i))
  have hevalN : rep.eval ∈ N := by
    have hsum : rep.eval = ∑ i : Fin d, rep.leftVec i • φ i := by
      ext n
      simp only [eval_def, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, φ]
    rw [hsum]
    exact N.sum_mem fun i _ ↦ N.smul_mem _ (hφ i)
  refine PaperLib.Computability.isKRegular_iff_exists_submodule_fg.mpr ⟨N, hN, hevalN, ?_⟩
  intro b hb r hr
  have hcomap : N ≤ N.comap (LinearMap.funLeft R R (fun n ↦ k * n + r)) := by
    refine Submodule.span_le.mpr ?_
    intro g hg
    rcases hg with rfl | ⟨i, rfl⟩
    · change (fun n ↦ δ₀ (k * n + r)) ∈ N
      rcases eq_or_ne r 0 with rfl | hr0
      · have hδeq : (fun n ↦ δ₀ (k * n + 0)) = δ₀ := by
          ext n
          have hk0 : k ≠ 0 := by omega
          simp [δ₀, hk0]
        rw [hδeq]
        exact hδ₀
      · have hδzero : (fun n ↦ δ₀ (k * n + r)) = 0 := by
          ext n
          have hne : k * n + r ≠ 0 := by omega
          simp [δ₀]
          omega
        rw [hδzero]
        exact N.zero_mem
    · change (fun n ↦ φ i (k * n + r)) ∈ N
      let rf : Fin k := ⟨r, hr⟩
      rcases eq_or_ne r 0 with rfl | hr0
      · have hlin : (fun n ↦ φ i (k * n + 0)) =
            (∑ j : Fin d, rep.mat 0 i j • φ j) +
              (rep.rightVec i - (rep.mat 0 *ᵥ rep.rightVec) i) • δ₀ := by
          ext n
          rcases eq_or_ne n 0 with rfl | hn0
          · dsimp only [φ, δ₀]
            simp only [Nat.mul_zero, Nat.add_zero, Nat.digits_zero, List.map_nil, evalMat_nil,
              Matrix.one_mulVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              ↓reduceIte, mul_one]
            rw [Matrix.mulVec_apply_eq_sum, add_sub_cancel]
          · have hmat : φ i (k * n + 0) = (rep.mat 0 *ᵥ
                (rep.evalMat ((Nat.digits k n).map (Fin.ofNat k)) *ᵥ rep.rightVec)) i := by
              dsimp only [φ]
              change (rep.evalMat ((Nat.digits k (k * n + (0 : Fin k).val)).map (Fin.ofNat k)) *ᵥ
                rep.rightVec) i = _
              rw [evalMat_digits_mul_add_of_ne_zero rep hk n 0 (Or.inl hn0),
                ← Matrix.mulVec_mulVec]
            rw [hmat]
            simp only [Matrix.mulVec_apply_eq_sum, Pi.add_apply, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, δ₀, hn0, ↓reduceIte, mul_zero, add_zero, φ]
        rw [hlin]
        exact N.add_mem (N.sum_mem fun j _ ↦ N.smul_mem _ (hφ j)) (N.smul_mem _ hδ₀)
      · have hlin : (fun n ↦ φ i (k * n + r)) = ∑ j : Fin d, rep.mat rf i j • φ j := by
          ext n
          have hmat : φ i (k * n + r) = (rep.mat rf *ᵥ
              (rep.evalMat ((Nat.digits k n).map (Fin.ofNat k)) *ᵥ rep.rightVec)) i := by
            dsimp only [φ]
            change (rep.evalMat ((Nat.digits k (k * n + rf.val)).map (Fin.ofNat k)) *ᵥ
              rep.rightVec) i = _
            rw [evalMat_digits_mul_add_of_ne_zero rep hk n rf (Or.inr hr0),
              ← Matrix.mulVec_mulVec]
          rw [hmat, Matrix.mulVec_apply_eq_sum]
          simp [Finset.sum_apply, φ]
        rw [hlin]
        exact N.sum_mem fun j _ ↦ N.smul_mem _ (hφ j)
  exact hcomap hb

/-- Every sequence computed by a `k`-regular linear representation (`[NeZero k]`) over a Noetherian
ring `R` is `k`-regular over `R`. -/
theorem isRegularSequence {k d : ℕ} [NeZero k] {R : Type*} [Ring R] [IsNoetherianRing R]
    (rep : RegularLinearRep k R d) : IsRegularSequence k R rep.eval :=
  rep.isKRegular

end NoetherianEquiv

end RegularLinearRep

end Computability

section CanonicalLinearRepEquiv

open Computability (RegularLinearRep)

namespace PaperLib.Computability

variable {k : ℕ} [NeZero k] {R : Type*} [Ring R] [IsNoetherianRing R] {a : ℕ → R}

/-- Over a Noetherian ring `R` and in base `2 ≤ k`, every `(R, k)`-regular sequence `a : ℕ → R` is
computed by a `k`-regular linear representation with
`rep.mat 0 *ᵥ rep.rightVec = rep.rightVec`. -/
theorem IsKRegular.exists_regularLinearRep (hk : 2 ≤ k) (ha : IsKRegular R k a) :
    ∃ (d : ℕ) (rep : RegularLinearRep k R d),
      rep.eval = a ∧ rep.mat 0 *ᵥ rep.rightVec = rep.rightVec := by
  classical
  obtain ⟨N, hN, haN, hclosed⟩ := isKRegular_iff_exists_submodule_fg.mp ha
  obtain ⟨s, hs⟩ := hN
  let d : ℕ := Fintype.card (s : Set (ℕ → R))
  let e : (s : Set (ℕ → R)) ≃ Fin d := Fintype.equivFin s
  let g : Fin d → ℕ → R := fun i ↦ (e.symm i).val
  have hspan : Submodule.span R (Set.range g) = N := by
    have hrange : Set.range g = (s : Set (ℕ → R)) := by
      ext b
      constructor
      · rintro ⟨i, rfl⟩
        exact (e.symm i).property
      · intro hb
        exact ⟨e ⟨b, hb⟩, by simp [g]⟩
    rw [hrange, hs]
  have ha_span : a ∈ Submodule.span R (Set.range g) := hspan ▸ haN
  obtain ⟨u, hu⟩ := Submodule.mem_span_range_iff_exists_fun R |>.mp ha_span
  have hdecim : ∀ (r : Fin k) (i : Fin d),
      ∃ row : Fin d → R, ∑ j : Fin d, row j • g j = fun n ↦ g i (k * n + r.val) := by
    intro r i
    have hmem : (fun n ↦ g i (k * n + r.val)) ∈ Submodule.span R (Set.range g) := by
      rw [hspan]
      refine hclosed (g i) ?_ r.val r.isLt
      rw [← hspan]
      exact Submodule.subset_span (Set.mem_range_self i)
    exact Submodule.mem_span_range_iff_exists_fun R |>.mp hmem
  choose M hM using hdecim
  let rep : RegularLinearRep k R d :=
    { leftVec := u
      mat := fun r ↦ Matrix.of fun i j ↦ M r i j
      rightVec := fun i ↦ g i 0 }
  have hvec : ∀ n : ℕ,
      rep.evalMat ((Nat.digits k n).map (Fin.ofNat k)) *ᵥ rep.rightVec = fun i ↦ g i n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · ext i
        simp [rep]
      · have hlt : n / k < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
        let r : Fin k := ⟨n % k, Nat.mod_lt n (by omega)⟩
        have hdig : Nat.digits k n = r.val :: Nat.digits k (n / k) :=
          Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hn)
        have hr_ofNat : Fin.ofNat k r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
        rw [hdig, List.map_cons, hr_ofNat, RegularLinearRep.evalMat_cons, ← Matrix.mulVec_mulVec,
          ih (n / k) hlt]
        ext i
        rw [Matrix.mulVec_apply_eq_sum]
        have hrow := congrFun (hM r i) (n / k)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrow
        calc ∑ j : Fin d, rep.mat r i j * g j (n / k)
            = ∑ j : Fin d, M r i j * g j (n / k) := rfl
          _ = g i (k * (n / k) + r.val) := hrow
          _ = g i n := congrArg (g i) (Nat.div_add_mod n k)
  have heval : rep.eval = a := by
    ext n
    rw [RegularLinearRep.eval_def, hvec n]
    have hu_n := congrFun hu n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hu_n
    simpa [dotProduct, rep] using hu_n
  have hfixed : rep.mat 0 *ᵥ rep.rightVec = rep.rightVec := by
    ext i
    rw [Matrix.mulVec_apply_eq_sum]
    have hrow := congrFun (hM 0 i) 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.val_zero, mul_zero, add_zero]
      at hrow
    exact hrow
  exact ⟨d, rep, heval, hfixed⟩

/-- Over a Noetherian ring `R` and in base `2 ≤ k`, a sequence `a : ℕ → R` is `(R, k)`-regular if
and only if it is computed by a `k`-regular linear representation. -/
theorem isKRegular_iff_exists_regularLinearRep (hk : 2 ≤ k) :
    IsKRegular R k a ↔ ∃ (d : ℕ) (rep : RegularLinearRep k R d), rep.eval = a := by
  constructor
  · intro ha
    obtain ⟨d, rep, heval, -⟩ := ha.exists_regularLinearRep hk
    exact ⟨d, rep, heval⟩
  · rintro ⟨d, rep, rfl⟩
    exact rep.isKRegular

end PaperLib.Computability

end CanonicalLinearRepEquiv

namespace Computability

open TauCeti

section LinearRepEquiv

variable {k : ℕ} [NeZero k] {R : Type*} [Ring R] [IsNoetherianRing R] {a : ℕ → R}

/-- Over a Noetherian ring `R` and in base `2 ≤ k`, every `k`-regular sequence `a : ℕ → R` is
computed by a `k`-regular linear representation with
`rep.mat 0 *ᵥ rep.rightVec = rep.rightVec`. -/
theorem IsRegularSequence.exists_regularLinearRep (hk : 2 ≤ k) (ha : IsRegularSequence k R a) :
    ∃ (d : ℕ) (rep : RegularLinearRep k R d),
      rep.eval = a ∧ rep.mat 0 *ᵥ rep.rightVec = rep.rightVec :=
  PaperLib.Computability.IsKRegular.exists_regularLinearRep hk ha

/-- Over a Noetherian ring `R` and in base `2 ≤ k`, a sequence `a : ℕ → R` is `k`-regular if and
only if it is computed by a `k`-regular linear representation. -/
theorem isRegularSequence_iff_exists_regularLinearRep (hk : 2 ≤ k) :
    IsRegularSequence k R a ↔ ∃ (d : ℕ) (rep : RegularLinearRep k R d), rep.eval = a :=
  PaperLib.Computability.isKRegular_iff_exists_regularLinearRep hk

end LinearRepEquiv

/-! ### Kronecker product, pointwise multiplication, and the regular subring -/

namespace RegularLinearRep

private lemma sum_prod_mul {d₁ d₂ : ℕ} {R : Type*} [CommSemiring R]
    (f₁ g₁ : Fin d₁ → R) (f₂ g₂ : Fin d₂ → R) :
    ∑ p : Fin d₁ × Fin d₂, (f₁ p.1 * f₂ p.2) * (g₁ p.1 * g₂ p.2) =
      (∑ p₁ : Fin d₁, f₁ p₁ * g₁ p₁) * (∑ p₂ : Fin d₂, f₂ p₂ * g₂ p₂) := by
  calc ∑ p : Fin d₁ × Fin d₂, (f₁ p.1 * f₂ p.2) * (g₁ p.1 * g₂ p.2)
      = ∑ p₁ : Fin d₁, ∑ p₂ : Fin d₂, (f₁ p₁ * f₂ p₂) * (g₁ p₁ * g₂ p₂) :=
        Fintype.sum_prod_type _
    _ = ∑ p₁ : Fin d₁, ∑ p₂ : Fin d₂, (f₁ p₁ * g₁ p₁) * (f₂ p₂ * g₂ p₂) := by
        refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
        exact mul_mul_mul_comm _ _ _ _
    _ = (∑ p₁ : Fin d₁, f₁ p₁ * g₁ p₁) * (∑ p₂ : Fin d₂, f₂ p₂ * g₂ p₂) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

section Kronecker

variable {k d₁ d₂ : ℕ} {R : Type*} [CommSemiring R]
  (rep₁ : RegularLinearRep k R d₁) (rep₂ : RegularLinearRep k R d₂)

/-- The Kronecker product of two `k`-regular linear representations over a commutative semiring `R`,
having dimension `d₁ * d₂` and computing the pointwise product of their evaluations. -/
def kronecker : RegularLinearRep k R (d₁ * d₂) where
  leftVec i := rep₁.leftVec (finProdFinEquiv.symm i).1 * rep₂.leftVec (finProdFinEquiv.symm i).2
  mat r :=
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.kroneckerMap (· * ·) (rep₁.mat r) (rep₂.mat r))
  rightVec i := rep₁.rightVec (finProdFinEquiv.symm i).1 * rep₂.rightVec (finProdFinEquiv.symm i).2

/-- Definitional unfolding of `RegularLinearRep.kronecker`. -/
theorem kronecker_def :
    rep₁.kronecker rep₂ =
      { leftVec := fun i ↦
          rep₁.leftVec (finProdFinEquiv.symm i).1 * rep₂.leftVec (finProdFinEquiv.symm i).2
        mat := fun r ↦
          Matrix.reindex finProdFinEquiv finProdFinEquiv
            (Matrix.kroneckerMap (· * ·) (rep₁.mat r) (rep₂.mat r))
        rightVec := fun i ↦
          rep₁.rightVec (finProdFinEquiv.symm i).1 * rep₂.rightVec (finProdFinEquiv.symm i).2 } :=
  (rfl)

@[simp, grind =]
theorem kronecker_leftVec (i : Fin (d₁ * d₂)) :
    (rep₁.kronecker rep₂).leftVec i =
      rep₁.leftVec (finProdFinEquiv.symm i).1 * rep₂.leftVec (finProdFinEquiv.symm i).2 :=
  (rfl)

@[simp, grind =]
theorem kronecker_mat (r : Fin k) :
    (rep₁.kronecker rep₂).mat r =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kroneckerMap (· * ·) (rep₁.mat r) (rep₂.mat r)) :=
  (rfl)

@[simp, grind =]
theorem kronecker_rightVec (i : Fin (d₁ * d₂)) :
    (rep₁.kronecker rep₂).rightVec i =
      rep₁.rightVec (finProdFinEquiv.symm i).1 * rep₂.rightVec (finProdFinEquiv.symm i).2 :=
  (rfl)

/-- On any digit word `w : List (Fin k)`, the matrix evaluation of `rep₁.kronecker rep₂` is the
reindexed Kronecker product of the matrix evaluations of `rep₁` and `rep₂`. -/
@[simp, grind =]
theorem evalMat_kronecker (w : List (Fin k)) :
    (rep₁.kronecker rep₂).evalMat w =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kroneckerMap (· * ·) (rep₁.evalMat w) (rep₂.evalMat w)) := by
  induction w with
  | nil =>
    simp only [evalMat_nil]
    rw [show Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin d₁) (Fin d₁) R)
        (1 : Matrix (Fin d₂) (Fin d₂) R) = 1 from Matrix.one_kronecker_one]
    rw [Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  | cons r w ih =>
    rw [evalMat_cons, evalMat_cons, evalMat_cons, ih]
    change Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kroneckerMap (· * ·) (rep₁.mat r) (rep₂.mat r)) *
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kroneckerMap (· * ·) (rep₁.evalMat w) (rep₂.evalMat w)) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kroneckerMap (· * ·) (rep₁.mat r * rep₁.evalMat w)
          (rep₂.mat r * rep₂.evalMat w))
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

/-- The Kronecker product `rep₁.kronecker rep₂` computes the pointwise product of `rep₁.eval` and
`rep₂.eval`. -/
@[simp, grind =]
theorem eval_kronecker [NeZero k] (n : ℕ) :
    (rep₁.kronecker rep₂).eval n = rep₁.eval n * rep₂.eval n := by
  rw [eval_def, eval_def, eval_def, evalMat_kronecker]
  let A₁ := rep₁.evalMat ((Nat.digits k n).map (Fin.ofNat k))
  let A₂ := rep₂.evalMat ((Nat.digits k n).map (Fin.ofNat k))
  have hmulVec :
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A₁ A₂)) *ᵥ
          (fun i ↦ rep₁.rightVec (finProdFinEquiv.symm i).1 *
            rep₂.rightVec (finProdFinEquiv.symm i).2) =
        (fun p : Fin d₁ × Fin d₂ ↦
          (A₁ *ᵥ rep₁.rightVec) p.1 * (A₂ *ᵥ rep₂.rightVec) p.2) ∘ finProdFinEquiv.symm := by
    rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    have hcomp : ((fun i ↦ rep₁.rightVec (finProdFinEquiv.symm i).1 *
          rep₂.rightVec (finProdFinEquiv.symm i).2) ∘ finProdFinEquiv.symm.symm) =
        fun p : Fin d₁ × Fin d₂ ↦ rep₁.rightVec p.1 * rep₂.rightVec p.2 := by
      ext p
      simp only [Function.comp_def, Equiv.symm_symm, Equiv.symm_apply_apply]
    rw [hcomp]
    congr 1
    ext ⟨i₁, i₂⟩
    rw [Matrix.mulVec_apply_eq_sum]
    exact sum_prod_mul (A₁ i₁) rep₁.rightVec (A₂ i₂) rep₂.rightVec
  change ((fun p : Fin d₁ × Fin d₂ ↦ rep₁.leftVec p.1 * rep₂.leftVec p.2) ∘
      finProdFinEquiv.symm) ⬝ᵥ
      ((Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A₁ A₂)) *ᵥ
        (fun i ↦ rep₁.rightVec (finProdFinEquiv.symm i).1 *
          rep₂.rightVec (finProdFinEquiv.symm i).2)) =
    (rep₁.leftVec ⬝ᵥ A₁ *ᵥ rep₁.rightVec) * (rep₂.leftVec ⬝ᵥ A₂ *ᵥ rep₂.rightVec)
  rw [hmulVec, comp_equiv_dotProduct_comp_equiv]
  exact sum_prod_mul rep₁.leftVec (A₁ *ᵥ rep₁.rightVec) rep₂.leftVec (A₂ *ᵥ rep₂.rightVec)

end Kronecker

end RegularLinearRep

section MultiplicativeClosure

/-- Over a Noetherian commutative ring `R`, the pointwise product of two `k`-regular sequences
(`[NeZero k]`) is `k`-regular. -/
theorem IsRegularSequence.mul {k : ℕ} [NeZero k] {R : Type*} [CommRing R] [IsNoetherianRing R]
    {a b : ℕ → R} (ha : IsRegularSequence k R a) (hb : IsRegularSequence k R b) :
    IsRegularSequence k R (a * b) := by
  have _ := NeZero.ne k
  have _ := ‹IsNoetherianRing R›
  exact PaperLib.Computability.IsKRegular.mul ha hb

/-- The subring of `k`-regular sequences valued in a Noetherian commutative ring `R`. -/
def regularSubring (k : ℕ) [NeZero k] (R : Type*) [CommRing R] [IsNoetherianRing R] :
    Subring (ℕ → R) where
  carrier := {a | IsRegularSequence k R a}
  zero_mem' := isRegularSequence_zero k
  one_mem' := isRegularSequence_const k 1
  add_mem' ha hb := ha.add hb
  mul_mem' ha hb := ha.mul hb
  neg_mem' ha := ha.neg

/-- `Computability.regularSubring k R` agrees with
`PaperLib.Computability.isKRegularSubring R k`. -/
theorem regularSubring_eq_isKRegularSubring (k : ℕ) [NeZero k] (R : Type*) [CommRing R]
    [IsNoetherianRing R] :
    regularSubring k R = PaperLib.Computability.isKRegularSubring R k :=
  Subring.ext fun _ ↦ Iff.rfl

/-- Definitional unfolding of `regularSubring`. -/
theorem regularSubring_def (k : ℕ) [NeZero k] (R : Type*) [CommRing R] [IsNoetherianRing R] :
    regularSubring k R =
      { carrier := {a | IsRegularSequence k R a}
        zero_mem' := isRegularSequence_zero k
        one_mem' := isRegularSequence_const k 1
        add_mem' := fun ha hb ↦ ha.add hb
        mul_mem' := fun ha hb ↦ ha.mul hb
        neg_mem' := fun ha ↦ ha.neg } :=
  (rfl)

/-- Membership characterization of `regularSubring`. -/
@[simp, grind =]
theorem mem_regularSubring_iff {k : ℕ} [NeZero k] {R : Type*} [CommRing R] [IsNoetherianRing R]
    {a : ℕ → R} :
    a ∈ regularSubring k R ↔ IsRegularSequence k R a :=
  Iff.rfl

/-- Over a Noetherian commutative ring `R`, any natural-number power of a `k`-regular sequence
(`[NeZero k]`) is `k`-regular. -/
theorem IsRegularSequence.pow {k : ℕ} [NeZero k] {R : Type*} [CommRing R] [IsNoetherianRing R]
    {a : ℕ → R} (ha : IsRegularSequence k R a) (m : ℕ) :
    IsRegularSequence k R (a ^ m) :=
  (regularSubring k R).pow_mem ha m

/-- Over a Noetherian commutative ring `R`, any finite pointwise product of `k`-regular sequences
(`[NeZero k]`) is `k`-regular. -/
theorem IsRegularSequence.finset_prod {k : ℕ} [NeZero k] {R ι : Type*} [CommRing R]
    [IsNoetherianRing R] (s : Finset ι) (f : ι → ℕ → R)
    (hf : ∀ i ∈ s, IsRegularSequence k R (f i)) :
    IsRegularSequence k R (∏ i ∈ s, f i) :=
  (regularSubring k R).prod_mem hf

end MultiplicativeClosure

/-! ### Automatic subword-sum counting regularity -/

section SubwordSumCounting

/-- Given a sequence `x : ℕ → A` and a target word `w : List A`, `orderedSumCount x w n` counts
the strictly increasing embeddings `e : Fin w.length ↪o Fin (n + 1)` such that
`x (e j) = w[j]` for every `j : Fin w.length` and `∑ j, (e j : ℕ) = n`. -/
noncomputable def orderedSumCount {A : Type*} [DecidableEq A] (x : ℕ → A) (w : List A)
    (n : ℕ) : ℕ :=
  Fintype.card { e : Fin w.length ↪o Fin (n + 1) //
    (∀ j, x (e j) = w[j]) ∧ (∑ j, (e j : ℕ)) = n }

/-- Definitional unfolding of `orderedSumCount`. -/
theorem orderedSumCount_def {A : Type*} [DecidableEq A] (x : ℕ → A) (w : List A) (n : ℕ) :
    orderedSumCount x w n =
      Fintype.card { e : Fin w.length ↪o Fin (n + 1) //
        (∀ j, x (e j) = w[j]) ∧ (∑ j, (e j : ℕ)) = n } :=
  (rfl)

/-- For the empty word `[]`, `orderedSumCount x [] n` equals `1` at `n = 0` and `0` otherwise. -/
@[simp, grind =]
theorem orderedSumCount_nil {A : Type*} [DecidableEq A] (x : ℕ → A) (n : ℕ) :
    orderedSumCount x [] n = if n = 0 then 1 else 0 := by
  classical
  rw [orderedSumCount_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte]
    refine Fintype.card_eq_one_iff.mpr ?_
    refine ⟨⟨⟨⟨Fin.elim0, fun a ↦ a.elim0⟩, fun {a} ↦ a.elim0⟩, fun j ↦ j.elim0, by simp⟩, ?_⟩
    rintro ⟨e, _⟩
    ext1
    exact RelEmbedding.ext fun j ↦ j.elim0
  · simp only [hn, ↓reduceIte]
    refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, _, hsum⟩ ↦ ?_⟩
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact hn hsum.symm

private def validTuplePred {k m : ℕ} {A : Type*} {x : ℕ → A}
    (u : Fin (m + 1) → A) (f : Fin (m + 1) → kernel k x) (σ : Fin m → Bool)
    (c : Fin (m + 1)) (n : ℕ) (t : Fin (m + 1) → Fin (n + 1)) : Prop :=
  (∀ i : Fin m, if σ i then t i.castSucc < t i.succ else t i.castSucc ≤ t i.succ) ∧
    (∀ j : Fin (m + 1), (f j).val (t j) = u j) ∧
    (∑ j : Fin (m + 1), (t j : ℕ)) + c.val = n

private noncomputable def stateCount {k m : ℕ} {A : Type*} {x : ℕ → A}
    (u : Fin (m + 1) → A) (f : Fin (m + 1) → kernel k x) (σ : Fin m → Bool)
    (c : Fin (m + 1)) (n : ℕ) : ℕ := by
  classical
  exact Fintype.card { t : Fin (m + 1) → Fin (n + 1) // validTuplePred u f σ c n t }

private def nextF {k m : ℕ} {A : Type*} {x : ℕ → A} (f : Fin (m + 1) → kernel k x)
    (r : Fin (m + 1) → Fin k) : Fin (m + 1) → kernel k x :=
  fun j ↦
    ⟨fun n ↦ (f j).val (k * n +
        (r j).val), kernel_subset (f j).property (apply_mul_add_mem_kernel (r j).isLt)⟩

private def nextSigma {k m : ℕ} (σ : Fin m → Bool) (r : Fin (m + 1) → Fin k) : Fin m → Bool :=
  fun i ↦
    if σ i then decide ((r i.succ : ℕ) ≤ (r i.castSucc : ℕ))
    else decide ((r i.succ : ℕ) < (r i.castSucc : ℕ))

private lemma nextCarry_lt {k m : ℕ} (hk : 0 < k) (c : Fin (m + 1)) (r : Fin (m + 1) → Fin k) :
    ((∑ j : Fin (m + 1), (r j).val) + c.val) / k < m + 1 := by
  rw [Nat.div_lt_iff_lt_mul hk]
  have hsum : ∑ j : Fin (m + 1), (r j).val ≤ (m + 1) * (k - 1) := by
    calc ∑ j : Fin (m + 1), (r j).val
        ≤ ∑ _j : Fin (m + 1), (k - 1) := Finset.sum_le_sum fun j _ ↦ Nat.le_pred_of_lt (r j).isLt
      _ = (m + 1) * (k - 1) := by simp
  have hc : c.val ≤ m := Nat.le_pred_of_lt c.isLt
  have hmul : (m + 1) * (k - 1) + m < (m + 1) * k := by
    zify [hk]
    ring_nf
    omega
  omega

private def nextCarry {k m : ℕ} (hk : 0 < k) (c : Fin (m + 1)) (r : Fin (m + 1) → Fin k) :
    Fin (m + 1) :=
  ⟨((∑ j : Fin (m + 1), (r j).val) + c.val) / k, nextCarry_lt hk c r⟩

private lemma mul_add_ineq_iff {k a b r₁ r₂ : ℕ} (hr₁ : r₁ < k) (hr₂ : r₂ < k)
    (bStrict : Bool) :
    (if bStrict then k * a + r₁ < k * b + r₂ else k * a + r₁ ≤ k * b + r₂) ↔
      (if (if bStrict then decide (r₂ ≤ r₁) else decide (r₂ < r₁)) then a < b else a ≤ b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hmul : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k hab
    rw [Nat.mul_add_one] at hmul
    cases bStrict <;> simp only [↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] <;>
      split_ifs <;> omega
  · cases bStrict <;> simp only [↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] <;>
      split_ifs <;> omega
  · have hmul : k * (b + 1) ≤ k * a := Nat.mul_le_mul_left k hba
    rw [Nat.mul_add_one] at hmul
    cases bStrict <;> simp only [↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] <;>
      split_ifs <;> omega

private lemma stateCount_mul_add {k m : ℕ} {A : Type*} {x : ℕ → A}
    (hk : 0 < k) (u : Fin (m + 1) → A) (f : Fin (m + 1) → kernel k x)
    (σ : Fin m → Bool) (c : Fin (m + 1)) (n : ℕ) (d : Fin k) :
    stateCount u f σ c (k * n + d.val) =
      ∑ r ∈ (Finset.univ : Finset (Fin (m + 1) → Fin k)).filter
        (fun r ↦ ((∑ j : Fin (m + 1), (r j).val) + c.val) % k = d.val),
        stateCount u (nextF f r) (nextSigma σ r) (nextCarry hk c r) n := by
  classical
  let e : { t : Fin (m + 1) → Fin (k * n + d.val + 1) //
      validTuplePred u f σ c (k * n + d.val) t } ≃
      Σ r : { r : Fin (m + 1) → Fin k // ((∑ j : Fin (m + 1), (r j).val) + c.val) % k = d.val },
        { q : Fin (m + 1) → Fin (n + 1) //
          validTuplePred u (nextF f r.val) (nextSigma σ r.val) (nextCarry hk c r.val) n q } :=
    { toFun := fun ⟨t, hAdj, hMatch, hSum⟩ ↦
        let r : Fin (m + 1) → Fin k := fun j ↦ ⟨(t j : ℕ) % k, Nat.mod_lt _ hk⟩
        have hsplit : ∑ j : Fin (m + 1), (t j : ℕ) =
            k * (∑ j : Fin (m + 1), (t j : ℕ) / k) + ∑ j : Fin (m + 1), (r j).val := by
          calc ∑ j, (t j : ℕ)
              = ∑ j, (k * ((t j : ℕ) / k) + (r j).val) :=
                Finset.sum_congr rfl fun j _ ↦ (Nat.div_add_mod (t j : ℕ) k).symm
            _ = k * (∑ j, (t j : ℕ) / k) + ∑ j, (r j).val := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hmain : k * (∑ j : Fin (m + 1), (t j : ℕ) / k) +
            ((∑ j : Fin (m + 1), (r j).val) + c.val) = k * n + d.val := by omega
        have hr_mod : ((∑ j : Fin (m + 1), (r j).val) + c.val) % k = d.val := by
          simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt] using congrArg (· % k) hmain
        have hq_sum : (∑ j : Fin (m + 1), (t j : ℕ) / k) + (nextCarry hk c r).val = n := by
          have hdiv : (∑ j, (r j).val) + c.val = k * (nextCarry hk c r).val + d.val := by
            conv_lhs => rw [← Nat.div_add_mod ((∑ j, (r j).val) + c.val) k, hr_mod]
            rfl
          have hmul : k * ((∑ j, (t j : ℕ) / k) + (nextCarry hk c r).val) = k * n := by
            rw [Nat.mul_add]; omega
          exact Nat.eq_of_mul_eq_mul_left hk hmul
        have hq_lt : ∀ j : Fin (m + 1), (t j : ℕ) / k < n + 1 := fun j ↦ by
          have hj_le : (t j : ℕ) / k ≤ ∑ i, (t i : ℕ) / k :=
            Finset.single_le_sum (f := fun i ↦ (t i : ℕ) / k)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          omega
        let q : Fin (m + 1) → Fin (n + 1) := fun j ↦ ⟨(t j : ℕ) / k, hq_lt j⟩
        have hq_adj : ∀ i : Fin m, if nextSigma σ r i then
            q i.castSucc < q i.succ else q i.castSucc ≤ q i.succ := fun i ↦ by
          have hi := hAdj i
          have h1 : k * (q i.castSucc : ℕ) + (r i.castSucc).val = (t i.castSucc : ℕ) :=
            Nat.div_add_mod _ k
          have h2 : k * (q i.succ : ℕ) + (r i.succ).val = (t i.succ : ℕ) := Nat.div_add_mod _ k
          have hiff := mul_add_ineq_iff (a := (q i.castSucc : ℕ)) (b := (q i.succ : ℕ))
            (r i.castSucc).isLt (r i.succ).isLt (σ i)
          dsimp only [nextSigma]
          by_cases hσ : σ i = true
          · simp only [hσ, ↓reduceIte, Fin.lt_def] at hi hiff ⊢
            rw [h1, h2] at hiff; exact hiff.mp hi
          · simp only [hσ, Bool.false_eq_true, ↓reduceIte, Fin.le_def] at hi hiff ⊢
            rw [h1, h2] at hiff; exact hiff.mp hi
        have hq_match : ∀ j : Fin (m + 1), (nextF f r j).val (q j) = u j := fun j ↦ by
          dsimp only [nextF]; rw [Nat.div_add_mod (t j : ℕ) k]; exact hMatch j
        ⟨⟨r, hr_mod⟩, ⟨q, hq_adj, hq_match, hq_sum⟩⟩
      invFun := fun ⟨⟨r, hr_mod⟩, ⟨q, hAdj, hMatch, hSum⟩⟩ ↦
        have hdiv : (∑ j : Fin (m + 1), (r j).val) + c.val =
            k * (nextCarry hk c r).val + d.val := by
          conv_lhs => rw [← Nat.div_add_mod ((∑ j, (r j).val) + c.val) k, hr_mod]
          rfl
        have ht_sum : (∑ j : Fin (m + 1), (k * (q j : ℕ) + (r j).val)) + c.val = k * n + d.val := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc, hdiv,
            show k * (∑ j, (q j : ℕ)) + (k * (nextCarry hk c r).val + d.val) =
              k * ((∑ j, (q j : ℕ)) + (nextCarry hk c r).val) + d.val by ring, hSum]
        have ht_lt : ∀ j : Fin (m + 1), k * (q j : ℕ) + (r j).val < k * n + d.val + 1 := fun j ↦ by
          have hj_le : k * (q j : ℕ) + (r j).val ≤ ∑ i, (k * (q i : ℕ) + (r i).val) :=
            Finset.single_le_sum (f := fun i ↦ k * (q i : ℕ) + (r i).val)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          omega
        let t : Fin (m + 1) → Fin (k * n + d.val + 1) :=
          fun j ↦ ⟨k * (q j : ℕ) + (r j).val, ht_lt j⟩
        have ht_adj : ∀ i : Fin m, if σ i then
            t i.castSucc < t i.succ else t i.castSucc ≤ t i.succ := fun i ↦ by
          have hi := hAdj i
          have hiff := mul_add_ineq_iff (a := (q i.castSucc : ℕ)) (b := (q i.succ : ℕ))
            (r i.castSucc).isLt (r i.succ).isLt (σ i)
          dsimp only [nextSigma] at hi
          by_cases hσ : σ i = true
          · simp only [hσ, ↓reduceIte, Fin.lt_def] at hi hiff ⊢; exact hiff.mpr hi
          · simp only [hσ, Bool.false_eq_true, ↓reduceIte, Fin.le_def] at hi hiff ⊢
            exact hiff.mpr hi
        ⟨t, ht_adj, fun j ↦ hMatch j, ht_sum⟩
      left_inv := fun ⟨t, _⟩ ↦ by ext j; exact Nat.div_add_mod (t j : ℕ) k
      right_inv := fun ⟨⟨r, hr⟩, ⟨q, _⟩⟩ ↦ by
        ext j
        · exact (Nat.mul_add_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (r j).isLt)
        · change (k * (q j : ℕ) + (r j).val) / k = (q j : ℕ)
          rw [Nat.mul_add_div hk, Nat.div_eq_of_lt (r j).isLt, add_zero] }
  rw [stateCount, Fintype.card_congr e, Fintype.card_sigma]
  let p : (Fin (m + 1) → Fin k) → Prop := fun r ↦ ((∑ j, (r j).val) + c.val) % k = d.val
  calc ∑ r : { r : Fin (m + 1) → Fin k // p r },
        Fintype.card { q : Fin (m + 1) → Fin (n + 1) //
          validTuplePred u (nextF f r.val) (nextSigma σ r.val) (nextCarry hk c r.val) n q }
      = ∑ r : { r : Fin (m + 1) → Fin k // p r },
          stateCount u (nextF f r.val) (nextSigma σ r.val) (nextCarry hk c r.val) n :=
        Finset.sum_congr rfl fun r _ ↦ Fintype.card_congr (Equiv.refl _)
    _ = ∑ r ∈ (Finset.univ : Finset (Fin (m + 1) → Fin k)).filter p,
          stateCount u (nextF f r) (nextSigma σ r) (nextCarry hk c r) n :=
        (Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp)
          (fun r ↦ stateCount u (nextF f r) (nextSigma σ r) (nextCarry hk c r) n)).symm

private lemma stateCount_eq_orderedSumCount {k : ℕ} {A : Type*} [DecidableEq A]
    (x : ℕ → A) (a₀ : A) (w' : List A) (n : ℕ) :
    stateCount (k := k) (x := x) (fun j : Fin (w'.length + 1) ↦ (a₀ :: w')[j])
      (fun _ ↦ ⟨x, self_mem_kernel k x⟩) (fun _ ↦ true) 0 n =
      orderedSumCount x (a₀ :: w') n := by
  classical
  rw [stateCount, orderedSumCount_def]
  let e : { t : Fin ((a₀ :: w').length) → Fin (n + 1) //
      validTuplePred (k := k) (x := x) (fun j : Fin (w'.length + 1) ↦ (a₀ :: w')[j])
        (fun _ ↦ ⟨x, self_mem_kernel k x⟩) (fun _ ↦ true) 0 n t } ≃
      { emb : Fin (a₀ :: w').length ↪o Fin (n + 1) //
        (∀ j, x (emb j) = (a₀ :: w')[j]) ∧ (∑ j, (emb j : ℕ)) = n } :=
    { toFun := fun ⟨t, hAdj, hMatch, hSum⟩ ↦
        have hstrict : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
          have hi := hAdj i
          simp only [↓reduceIte] at hi
          exact hi
        ⟨OrderEmbedding.ofStrictMono t hstrict, fun j ↦ hMatch j, by simpa using hSum⟩
      invFun := fun ⟨emb, hMatch, hSum⟩ ↦
        have hAdj : ∀ i : Fin w'.length, emb i.castSucc < emb i.succ := fun i ↦
          Fin.strictMono_iff_lt_succ.mp emb.strictMono i
        ⟨emb, fun i ↦ by simp [hAdj i], fun j ↦ hMatch j, by simpa using hSum⟩
      left_inv := fun ⟨t, _⟩ ↦ by ext; rfl
      right_inv := fun ⟨emb, _⟩ ↦ by ext; rfl }
  exact Fintype.card_congr e

private theorem isKRegular_orderedSumCount_aux {k : ℕ} [NeZero k]
    {A : Type*} [DecidableEq A] {x : ℕ → A} (hx : IsAutomatic k x) (w : List A) :
    PaperLib.Computability.IsKRegular ℤ k fun n ↦ (orderedSumCount x w n : ℤ) := by
  classical
  obtain rfl | hk : k = 1 ∨ 2 ≤ k := by
    have := NeZero.ne k
    omega
  · exact PaperLib.Computability.isKRegular_of_le_one le_rfl _
  cases w with
  | nil =>
    refine PaperLib.Computability.isKRegular_of_finite_ne (0 : ℤ)
      ((Set.finite_singleton 0).subset ?_)
    intro n hn
    by_contra hne
    simp only [Set.mem_singleton_iff] at hne
    simp only [Set.mem_ofPred_eq, orderedSumCount_nil, hne, ↓reduceIte, Nat.cast_zero, ne_eq,
      not_true_eq_false] at hn
  | cons a₀ w' =>
    have hk_pos : 0 < k := by omega
    have := hx.finite_kernel.to_subtype
    let m : ℕ := w'.length
    let u : Fin (m + 1) → A := fun j ↦ (a₀ :: w')[j]
    let Q := (Fin (m + 1) → kernel k x) × (Fin m → Bool) × Fin (m + 1)
    let seqOf : Q → ℕ → ℤ := fun q n ↦ (stateCount u q.1 q.2.1 q.2.2 n : ℤ)
    let N : Submodule ℤ (ℕ → ℤ) := Submodule.span ℤ (Set.range seqOf)
    have hN : N.FG := Submodule.fg_span (Set.finite_range seqOf)
    let q₀ : Q := (fun _ ↦ ⟨x, self_mem_kernel k x⟩, fun _ ↦ true, 0)
    have hmem : (fun n ↦ (orderedSumCount x (a₀ :: w') n : ℤ)) ∈ N := by
      have hseq : (fun n ↦ (orderedSumCount x (a₀ :: w') n : ℤ)) = seqOf q₀ := by
        ext n
        exact congrArg Nat.cast (stateCount_eq_orderedSumCount x a₀ w' n).symm
      rw [hseq]
      exact Submodule.subset_span (Set.mem_range_self q₀)
    refine PaperLib.Computability.isKRegular_iff_exists_submodule_fg.mpr ⟨N, hN, hmem, ?_⟩
    intro b hb d hd
    have hcomap : N ≤ N.comap (LinearMap.funLeft ℤ ℤ (fun n ↦ k * n + d)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨f, σ, c⟩, rfl⟩
      change (fun n ↦ seqOf (f, σ, c) (k * n + d)) ∈ N
      let df : Fin k := ⟨d, hd⟩
      let S : Finset (Fin (m + 1) → Fin k) :=
        Finset.univ.filter fun r ↦ ((∑ j : Fin (m + 1), (r j).val) + c.val) % k = df.val
      have hdecomp : (fun n ↦ seqOf (f, σ, c) (k * n + d)) =
          ∑ r ∈ S, seqOf (nextF f r, nextSigma σ r, nextCarry hk_pos c r) := by
        ext n
        simp only [seqOf, Finset.sum_apply]
        have hnat := stateCount_mul_add hk_pos u f σ c n df
        exact_mod_cast hnat
      rw [hdecomp]
      exact N.sum_mem fun r _ ↦ Submodule.subset_span (Set.mem_range_self _)
    exact hcomap hb

/-- For any `k`-automatic sequence `x : ℕ → A` (`[NeZero k]`) and any word `w : List A`, the
sequence `n ↦ (orderedSumCount x w n : ℤ)` counting strictly increasing subword occurrences of `w`
in `x` whose indices sum to `n` is `k`-regular over `ℤ`. -/
theorem isRegularSequence_orderedSumCount {k : ℕ} [NeZero k]
    {A : Type*} [DecidableEq A] {x : ℕ → A} (hx : IsAutomatic k x) (w : List A) :
    IsRegularSequence k ℤ fun n ↦ (orderedSumCount x w n : ℤ) :=
  isKRegular_orderedSumCount_aux hx w

end SubwordSumCounting

end Computability

section CanonicalSubwordSumCounting

open Computability (orderedSumCount isRegularSequence_orderedSumCount)
open TauCeti

namespace PaperLib.Computability

/-- For any `k`-automatic sequence `x : ℕ → A` (`[NeZero k]`) and any word `w : List A`, the
sequence `n ↦ (orderedSumCount x w n : ℤ)` counting strictly increasing subword occurrences of `w`
in `x` whose indices sum to `n` is `(ℤ, k)`-regular. -/
theorem isKRegular_orderedSumCount {k : ℕ} [NeZero k]
    {A : Type*} [DecidableEq A] {x : ℕ → A} (hx : IsAutomatic k x) (w : List A) :
    IsKRegular ℤ k fun n ↦ (orderedSumCount x w n : ℤ) :=
  isRegularSequence_orderedSumCount hx w

end PaperLib.Computability

end CanonicalSubwordSumCounting

namespace Computability

open TauCeti

/-! ### Witness theorems under standard Lean axioms -/

section Witnesses

/-- Over any semiring `R` and in any base `k ≥ 2`, the sequence `n ↦ (n : R)` admits an explicit
`2`-dimensional `k`-regular linear representation satisfying
`rep.mat 0 *ᵥ rep.rightVec = rep.rightVec`. -/
theorem exists_regularLinearRep_natCast_dim_two {k : ℕ} [NeZero k] (hk : 2 ≤ k) (R : Type*)
    [Semiring R] :
    ∃ rep : RegularLinearRep k R 2,
      (∀ n : ℕ, rep.eval n = (n : R)) ∧ rep.mat 0 *ᵥ rep.rightVec = rep.rightVec := by
  let rep : RegularLinearRep k R 2 :=
    { leftVec := fun i ↦ if i = 0 then 1 else 0
      mat := fun r ↦ Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (k : R) else (r.val : R))
        else if j = 1 then 1 else 0
      rightVec := fun i ↦ if i = 1 then 1 else 0 }
  have hfixed : rep.mat 0 *ᵥ rep.rightVec = rep.rightVec := by
    ext i
    fin_cases i <;> simp [rep, Matrix.mulVec_apply_eq_sum]
  have hvec : ∀ n : ℕ,
      rep.evalMat ((Nat.digits k n).map (Fin.ofNat k)) *ᵥ rep.rightVec =
        fun i : Fin 2 ↦ if i = 0 then (n : R) else 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · ext i
        fin_cases i <;> simp [rep]
      · have hlt : n / k < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
        let r : Fin k := ⟨n % k, Nat.mod_lt n (by omega)⟩
        have hdig : Nat.digits k n = r.val :: Nat.digits k (n / k) :=
          Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hn)
        have hr_ofNat : Fin.ofNat k r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
        rw [hdig, List.map_cons, hr_ofNat, RegularLinearRep.evalMat_cons, ← Matrix.mulVec_mulVec,
          ih (n / k) hlt]
        ext i
        fin_cases i
        · simp only [rep, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, Matrix.of_apply,
            ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_one]
          have hdivmod : k * (n / k) + r.val = n := Nat.div_add_mod n k
          calc (k : R) * ((n / k : ℕ) : R) + (r.val : R)
              = ((k * (n / k) + r.val : ℕ) : R) := by push_cast; rfl
            _ = (n : R) := by rw [hdivmod]
        · simp [rep, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  refine ⟨rep, fun n ↦ ?_, hfixed⟩
  rw [RegularLinearRep.eval_def, hvec n]
  simp [rep, dotProduct, Fin.sum_univ_two]

/-- The square sequence `n ↦ (n : ℤ) ^ 2` is `k`-regular over `ℤ` for every nonzero base `k`. -/
theorem isRegularSequence_sq_intSeq (k : ℕ) [NeZero k] :
    IsRegularSequence k ℤ fun n : ℕ ↦ (n : ℤ) ^ 2 := by
  have hsq : (fun n : ℕ ↦ (n : ℤ) ^ 2) =
      (fun n : ℕ ↦ (n : ℤ)) * (fun n : ℕ ↦ (n : ℤ)) := by
    ext n
    exact sq (n : ℤ)
  rw [hsq]
  exact (isRegularSequence_natCastIntSeq k).mul (isRegularSequence_natCastIntSeq k)

/-- The square sequence `n ↦ (n : ℤ) ^ 2` is not `k`-automatic in any nonzero base `k`, as its
range is infinite. -/
theorem not_isAutomatic_sq_intSeq (k : ℕ) [NeZero k] :
    ¬ IsAutomatic k fun n : ℕ ↦ (n : ℤ) ^ 2 := by
  intro h
  have hinj : Function.Injective fun n : ℕ ↦ (n : ℤ) ^ 2 := fun m n hmn ↦ by
    have : (m : ℤ) = (n : ℤ) := by nlinarith
    exact Int.ofNat.inj this
  exact Set.infinite_range_of_injective hinj h.finite_range

/-- Counting strictly increasing subword occurrences of `[0, 1]` in the parity sequence
`m ↦ m % 2` whose indices sum to `n` yields a `2`-regular sequence over `ℤ`. -/
theorem isRegularSequence_orderedSumCount_parity :
    IsRegularSequence 2 ℤ fun n ↦ (orderedSumCount (fun m : ℕ ↦ m % 2) [0, 1] n : ℤ) := by
  have hpar : IsAutomatic 2 fun m : ℕ ↦ m % 2 :=
    isAutomatic_of_eventually_periodic (N := 0) (p := 2) two_pos fun m _ ↦ Nat.add_mod_right m 2
  exact isRegularSequence_orderedSumCount hpar [0, 1]

/-- At `n = 1`, there is a unique strictly increasing occurrence `(0, 1)` of `[0, 1]` in the parity
sequence `m ↦ m % 2` with index sum `1`. -/
theorem orderedSumCount_parity_one :
    orderedSumCount (fun m : ℕ ↦ m % 2) [0, 1] 1 = 1 := by
  rw [orderedSumCount_def]
  refine Fintype.card_eq_one_iff.mpr ?_
  refine ⟨⟨OrderEmbedding.id (Fin 2), ?_, ?_⟩, ?_⟩
  · intro j
    fin_cases j <;> simp
  · decide
  · rintro ⟨e, -, hsum⟩
    ext1
    refine RelEmbedding.ext fun j ↦ ?_
    have hlt : (e 0 : ℕ) < (e 1 : ℕ) := e.strictMono (by decide)
    have hsum' : (e 0 : ℕ) + (e 1 : ℕ) = 1 := by simpa [Fin.sum_univ_two] using hsum
    have h0 : (e 0 : ℕ) = 0 := by omega
    have h1 : (e 1 : ℕ) = 1 := by omega
    fin_cases j
    · exact Fin.ext h0
    · exact Fin.ext h1

end Witnesses

end Computability
