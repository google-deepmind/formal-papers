module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Basic.Complex.Basic
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic
public import TauCeti.LinearAlgebra.RootSystem.DynkinType

/-!
# ADE Du Val Surface Equations, Coxeter Numbers, and Quasi-Homogeneity

Algebraic and combinatorial foundations of ADE Du Val surface singularities directly on
`TauCeti.AffineDynkinType` and `TauCeti.DynkinType`:

1. **Finite Dynkin embedding and Coxeter numbers (`TauCeti.AffineDynkinType`)**: the canonical
   embedding `toDynkinType : AffineDynkinType → DynkinType`, the Coxeter number `coxeterNumber`,
   and `sum_marks_eq_coxeterNumber` ($\sum_v \delta_v = h(\Gamma)$).
2. **Canonical Du Val hypersurface polynomials (`AlgebraicGeometry`)**: `duValPoly R t`, exact
   evaluations and partial derivatives, and `eval_duValPoly_and_pderiv_eq_zero_iff` showing the
   origin is the unique singular point over any characteristic-zero integral domain.
3. **Weighted homogeneity and Coxeter ratios**: `duValWeights`, `duValWeightedDeg`,
   `isWeightedHomogeneous_duValPoly`, `duValWeights_surfaceRatio_eq` ($1 + 1/h$), and
   `duValWeights_planeCurveLct_eq` ($1/2 + 1/h$).
4. **Real vs complex zero-locus dichotomy**: `eval_duValPoly_A_eq_zero_iff_zero_of_odd`,
   `exists_ne_zero_eval_duValPoly_A_of_even`, and `exists_ne_zero_eval_duValPoly_complex`.

## Main declarations

* `TauCeti.AffineDynkinType.toDynkinType`, `TauCeti.AffineDynkinType.toDynkinType_injective`,
  `TauCeti.AffineDynkinType.valid_toDynkinType_iff`,
  `TauCeti.AffineDynkinType.isSimplyLaced_toDynkinType`,
  `TauCeti.AffineDynkinType.rank_toDynkinType_add_one`,
  `TauCeti.AffineDynkinType.exists_toDynkinType_eq_iff_isSimplyLaced`,
  `TauCeti.AffineDynkinType.coxeterNumber`, `TauCeti.AffineDynkinType.coxeterNumber_pos`,
  `TauCeti.AffineDynkinType.two_le_coxeterNumber`,
  `TauCeti.AffineDynkinType.sum_marks_eq_coxeterNumber`.
* `AlgebraicGeometry.duValPoly`, `AlgebraicGeometry.eval_zero_duValPoly`,
  `AlgebraicGeometry.eval_zero_pderiv_duValPoly`,
  `AlgebraicGeometry.eval_duValPoly_and_pderiv_eq_zero_iff`.
* `AlgebraicGeometry.duValWeights`, `AlgebraicGeometry.duValWeightedDeg`,
  `AlgebraicGeometry.duValWeightedDeg_pos`, `AlgebraicGeometry.duValWeights_pos`,
  `AlgebraicGeometry.isWeightedHomogeneous_duValPoly`,
  `AlgebraicGeometry.duValWeights_surfaceRatio_eq`,
  `AlgebraicGeometry.duValWeights_planeCurveLct_eq`,
  `AlgebraicGeometry.one_lt_duValWeights_surfaceRatio`,
  `AlgebraicGeometry.duValWeights_planeCurveLct_le_one`,
  `AlgebraicGeometry.duValWeights_planeCurveLct_lt_one`.
* `AlgebraicGeometry.eval_duValPoly_A_eq_zero_iff_zero_of_odd`,
  `AlgebraicGeometry.exists_ne_zero_eval_duValPoly_A_of_even`,
  `AlgebraicGeometry.exists_ne_zero_eval_duValPoly_complex`,
  `AlgebraicGeometry.exists_nontrivial_duVal_witnesses`.

## References

* Yoshinori Watanabe, *Log canonical threshold of du Val singularities*, arXiv:2312.16187 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti.AffineDynkinType

/-! ### Finite Dynkin embedding and Coxeter numbers -/

/-- The underlying finite simply-laced Dynkin type associated to an affine simply-laced Dynkin
type. -/
def toDynkinType : AffineDynkinType → DynkinType
  | .A n => .A n
  | .D n => .D n
  | .E6 => .E6
  | .E7 => .E7
  | .E8 => .E8

/-- Definitional unfolding of `TauCeti.AffineDynkinType.toDynkinType`. -/
theorem toDynkinType_def (t : AffineDynkinType) :
    t.toDynkinType =
      match t with
      | .A n => .A n | .D n => .D n | .E6 => .E6 | .E7 => .E7 | .E8 => .E8 := (rfl)

/-- The finite Dynkin type of affine `A n` is `DynkinType.A n`. -/
@[simp] theorem toDynkinType_A (n : ℕ) : (A n).toDynkinType = .A n := (rfl)

/-- The finite Dynkin type of affine `D n` is `DynkinType.D n`. -/
@[simp] theorem toDynkinType_D (n : ℕ) : (D n).toDynkinType = .D n := (rfl)

/-- The finite Dynkin type of affine `E6` is `DynkinType.E6`. -/
@[simp] theorem toDynkinType_E6 : E6.toDynkinType = .E6 := (rfl)

/-- The finite Dynkin type of affine `E7` is `DynkinType.E7`. -/
@[simp] theorem toDynkinType_E7 : E7.toDynkinType = .E7 := (rfl)

/-- The finite Dynkin type of affine `E8` is `DynkinType.E8`. -/
@[simp] theorem toDynkinType_E8 : E8.toDynkinType = .E8 := (rfl)

/-- The embedding `TauCeti.AffineDynkinType.toDynkinType` is injective. -/
theorem toDynkinType_injective : Function.Injective toDynkinType := by
  intro t₁ t₂ h; cases t₁ <;> cases t₂ <;> simp_all

/-- Validity of `t.toDynkinType` is equivalent to validity of `t`. -/
@[simp] theorem valid_toDynkinType_iff (t : AffineDynkinType) :
    t.toDynkinType.Valid ↔ t.Valid := by cases t <;> simp

/-- Every image of `TauCeti.AffineDynkinType.toDynkinType` is simply laced. -/
@[simp] theorem isSimplyLaced_toDynkinType (t : AffineDynkinType) :
    t.toDynkinType.IsSimplyLaced := by cases t <;> simp

/-- An affine simply-laced diagram has one node more than the rank of its finite Dynkin type. -/
@[simp] theorem rank_toDynkinType_add_one (t : AffineDynkinType) :
    t.toDynkinType.rank + 1 = t.nodes := by cases t <;> simp

/-- The range of `TauCeti.AffineDynkinType.toDynkinType` consists precisely of the simply-laced
finite Dynkin types. -/
theorem exists_toDynkinType_eq_iff_isSimplyLaced (d : DynkinType) :
    (∃ t : AffineDynkinType, t.toDynkinType = d) ↔ d.IsSimplyLaced := by
  refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ isSimplyLaced_toDynkinType t, ?_⟩
  cases d with
  | A n => exact fun _ ↦ ⟨.A n, rfl⟩
  | D n => exact fun _ ↦ ⟨.D n, rfl⟩
  | E6 => exact fun _ ↦ ⟨.E6, rfl⟩
  | E7 => exact fun _ ↦ ⟨.E7, rfl⟩
  | E8 => exact fun _ ↦ ⟨.E8, rfl⟩
  | B _ | C _ | F4 | G2 => simp

/-- The Coxeter number $h(\Gamma)$ of an affine simply-laced Dynkin type: $n + 1$ for $A_n$,
$2n - 2$ for $D_n$, $12$ for $E_6$, $18$ for $E_7$, and $30$ for $E_8$. -/
def coxeterNumber : AffineDynkinType → ℕ
  | .A n => n + 1
  | .D n => 2 * n - 2
  | .E6 => 12
  | .E7 => 18
  | .E8 => 30

/-- Definitional unfolding of `TauCeti.AffineDynkinType.coxeterNumber`. -/
theorem coxeterNumber_def (t : AffineDynkinType) :
    t.coxeterNumber =
      match t with
      | .A n => n + 1 | .D n => 2 * n - 2 | .E6 => 12 | .E7 => 18 | .E8 => 30 := (rfl)

/-- The Coxeter number of `A n` is `n + 1`. -/
@[simp] theorem coxeterNumber_A (n : ℕ) : (A n).coxeterNumber = n + 1 := (rfl)

/-- The Coxeter number of `D n` is `2 * n - 2`. -/
@[simp] theorem coxeterNumber_D (n : ℕ) : (D n).coxeterNumber = 2 * n - 2 := (rfl)

/-- The Coxeter number of `E6` is `12`. -/
@[simp] theorem coxeterNumber_E6 : E6.coxeterNumber = 12 := (rfl)

/-- The Coxeter number of `E7` is `18`. -/
@[simp] theorem coxeterNumber_E7 : E7.coxeterNumber = 18 := (rfl)

/-- The Coxeter number of `E8` is `30`. -/
@[simp] theorem coxeterNumber_E8 : E8.coxeterNumber = 30 := (rfl)

/-- Every valid affine simply-laced Dynkin type has Coxeter number at least `2`. -/
theorem two_le_coxeterNumber {t : AffineDynkinType} (ht : t.Valid) :
    2 ≤ t.coxeterNumber := by cases t <;> simp at ht ⊢ <;> omega

/-- Every valid affine simply-laced Dynkin type has strictly positive Coxeter number. -/
theorem coxeterNumber_pos {t : AffineDynkinType} (ht : t.Valid) :
    0 < t.coxeterNumber := by have h := two_le_coxeterNumber ht; omega

/-- For every valid affine simply-laced Dynkin diagram, the sum of its normalized null-vector
marks equals its Coxeter number. -/
theorem sum_marks_eq_coxeterNumber {t : AffineDynkinType} (ht : t.Valid) :
    (∑ i : Fin t.nodes, t.marks i) = (t.coxeterNumber : ℤ) := by
  cases t with
  | A n =>
    have hconst : ∀ i : Fin (A n).nodes, (A n).marks i = 1 := marks_A_apply n
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      nodes_A, coxeterNumber_A]
  | D n =>
    simp only [valid_D] at ht
    have hsplit : ∀ i : Fin (D n).nodes,
        (D n).marks i = 1 + if 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ n - 3 then (1 : ℤ) else 0 := fun i ↦ by
      rw [marks_D_apply]; split_ifs <;> norm_num
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Fin.sum_univ_eq_sum_range (fun k ↦
        if 1 ≤ k ∧ k ≤ n - 3 then (1 : ℤ) else 0), Finset.sum_boole, nodes_D, coxeterNumber_D]
    have hfilt : (Finset.range (n + 1)).filter (fun k ↦ 1 ≤ k ∧ k ≤ n - 3) =
        Finset.Icc 1 (n - 3) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hfilt, Nat.card_Icc]; omega
  | E6 => rw [marks_E6, coxeterNumber_E6]; decide
  | E7 => rw [marks_E7, coxeterNumber_E7]; decide
  | E8 => rw [marks_E8, coxeterNumber_E8]; decide

end TauCeti.AffineDynkinType

namespace AlgebraicGeometry

open MvPolynomial

/-! ### Canonical Du Val surface polynomials and isolated singularity at the origin -/

section DuValPoly

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- The canonical Du Val hypersurface polynomial $f_\Gamma \in R[X_0, X_1, X_2]$ associated with
an affine simply-laced Dynkin type $\Gamma$:
$X_0^2 + X_1^2 + X_2^{n+1}$ ($A_n$), $X_0^2 + X_1^2 X_2 + X_2^{n-1}$ ($D_n$),
$X_0^2 + X_1^3 + X_2^4$ ($E_6$), $X_0^2 + X_1^3 + X_1 X_2^3$ ($E_7$), and
$X_0^2 + X_1^3 + X_2^5$ ($E_8$). -/
noncomputable def duValPoly : TauCeti.AffineDynkinType → MvPolynomial (Fin 3) R
  | .A n => X 0 ^ 2 + X 1 ^ 2 + X 2 ^ (n + 1)
  | .D n => X 0 ^ 2 + X 1 ^ 2 * X 2 + X 2 ^ (n - 1)
  | .E6 => X 0 ^ 2 + X 1 ^ 3 + X 2 ^ 4
  | .E7 => X 0 ^ 2 + X 1 ^ 3 + X 1 * X 2 ^ 3
  | .E8 => X 0 ^ 2 + X 1 ^ 3 + X 2 ^ 5

/-- Definitional unfolding of `AlgebraicGeometry.duValPoly`. -/
theorem duValPoly_def (t : TauCeti.AffineDynkinType) :
    duValPoly R t =
      match t with
      | .A n => X 0 ^ 2 + X 1 ^ 2 + X 2 ^ (n + 1)
      | .D n => X 0 ^ 2 + X 1 ^ 2 * X 2 + X 2 ^ (n - 1)
      | .E6 => X 0 ^ 2 + X 1 ^ 3 + X 2 ^ 4
      | .E7 => X 0 ^ 2 + X 1 ^ 3 + X 1 * X 2 ^ 3
      | .E8 => X 0 ^ 2 + X 1 ^ 3 + X 2 ^ 5 := (rfl)

/-- Formula for `duValPoly R (.A n)`. -/
theorem duValPoly_A (n : ℕ) : duValPoly R (.A n) = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ (n + 1) := (rfl)

/-- Formula for `duValPoly R (.D n)`. -/
theorem duValPoly_D (n : ℕ) : duValPoly R (.D n) = X 0 ^ 2 + X 1 ^ 2 * X 2 + X 2 ^ (n - 1) := (rfl)

/-- Formula for `duValPoly R .E6`. -/
theorem duValPoly_E6 : duValPoly R .E6 = X 0 ^ 2 + X 1 ^ 3 + X 2 ^ 4 := (rfl)

/-- Formula for `duValPoly R .E7`. -/
theorem duValPoly_E7 : duValPoly R .E7 = X 0 ^ 2 + X 1 ^ 3 + X 1 * X 2 ^ 3 := (rfl)

/-- Formula for `duValPoly R .E8`. -/
theorem duValPoly_E8 : duValPoly R .E8 = X 0 ^ 2 + X 1 ^ 3 + X 2 ^ 5 := (rfl)

/-- Base change of `duValPoly` along a ring homomorphism. -/
@[simp] theorem map_duValPoly {S : Type*} [CommSemiring S] (f : R →+* S)
    (t : TauCeti.AffineDynkinType) : MvPolynomial.map f (duValPoly R t) = duValPoly S t := by
  cases t <;> simp [duValPoly_A, duValPoly_D, duValPoly_E6, duValPoly_E7, duValPoly_E8]

/-- Evaluation of the `A n` Du Val polynomial at `v : Fin 3 → R`. -/
@[simp] theorem eval_duValPoly_A (n : ℕ) (v : Fin 3 → R) :
    MvPolynomial.eval v (duValPoly R (.A n)) = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ (n + 1) := by
  simp [duValPoly_A]

/-- Evaluation of the `D n` Du Val polynomial at `v : Fin 3 → R`. -/
@[simp] theorem eval_duValPoly_D (n : ℕ) (v : Fin 3 → R) :
    MvPolynomial.eval v (duValPoly R (.D n)) = v 0 ^ 2 + v 1 ^ 2 * v 2 + v 2 ^ (n - 1) := by
  simp [duValPoly_D]

/-- Evaluation of the `E6` Du Val polynomial at `v : Fin 3 → R`. -/
@[simp] theorem eval_duValPoly_E6 (v : Fin 3 → R) :
    MvPolynomial.eval v (duValPoly R .E6) = v 0 ^ 2 + v 1 ^ 3 + v 2 ^ 4 := by simp [duValPoly_E6]

/-- Evaluation of the `E7` Du Val polynomial at `v : Fin 3 → R`. -/
@[simp] theorem eval_duValPoly_E7 (v : Fin 3 → R) :
    MvPolynomial.eval v (duValPoly R .E7) = v 0 ^ 2 + v 1 ^ 3 + v 1 * v 2 ^ 3 := by
  simp [duValPoly_E7]

/-- Evaluation of the `E8` Du Val polynomial at `v : Fin 3 → R`. -/
@[simp] theorem eval_duValPoly_E8 (v : Fin 3 → R) :
    MvPolynomial.eval v (duValPoly R .E8) = v 0 ^ 2 + v 1 ^ 3 + v 2 ^ 5 := by simp [duValPoly_E8]

/-- Every valid Du Val polynomial vanishes at the origin. -/
theorem eval_zero_duValPoly {t : TauCeti.AffineDynkinType} (ht : t.Valid) :
    MvPolynomial.eval (0 : Fin 3 → R) (duValPoly R t) = 0 := by
  cases t with
  | A n => rw [eval_duValPoly_A]; simp
  | D n =>
    simp only [TauCeti.AffineDynkinType.valid_D] at ht
    have hne : n - 1 ≠ 0 := by omega
    rw [eval_duValPoly_D]; simp [zero_pow hne]
  | E6 => rw [eval_duValPoly_E6]; simp
  | E7 => rw [eval_duValPoly_E7]; simp
  | E8 => rw [eval_duValPoly_E8]; simp

/-- The partial derivative of any Du Val polynomial with respect to `X 0` is `2 * X 0`. -/
@[simp] theorem pderiv_zero_duValPoly (t : TauCeti.AffineDynkinType) :
    MvPolynomial.pderiv (0 : Fin 3) (duValPoly R t) = 2 * X 0 := by
  cases t <;> simp [duValPoly_A, duValPoly_D, duValPoly_E6, duValPoly_E7, duValPoly_E8]

/-- The partial derivative of `duValPoly R (.A n)` with respect to `X 1` is `2 * X 1`. -/
@[simp] theorem pderiv_one_duValPoly_A (n : ℕ) :
    MvPolynomial.pderiv (1 : Fin 3) (duValPoly R (.A n)) = 2 * X 1 := by simp [duValPoly_A]

/-- The partial derivative of `duValPoly R (.D n)` with respect to `X 1` is `2 * X 1 * X 2`. -/
@[simp] theorem pderiv_one_duValPoly_D (n : ℕ) :
    MvPolynomial.pderiv (1 : Fin 3) (duValPoly R (.D n)) = 2 * X 1 * X 2 := by
  simp [duValPoly_D, mul_comm]

/-- The partial derivative of `duValPoly R .E6` with respect to `X 1` is `3 * X 1 ^ 2`. -/
@[simp] theorem pderiv_one_duValPoly_E6 :
    MvPolynomial.pderiv (1 : Fin 3) (duValPoly R .E6) = 3 * X 1 ^ 2 := by simp [duValPoly_E6]

/-- The partial derivative of `duValPoly R .E7` with respect to `X 1` is
`3 * X 1 ^ 2 + X 2 ^ 3`. -/
@[simp] theorem pderiv_one_duValPoly_E7 :
    MvPolynomial.pderiv (1 : Fin 3) (duValPoly R .E7) = 3 * X 1 ^ 2 + X 2 ^ 3 := by
  simp [duValPoly_E7]

/-- The partial derivative of `duValPoly R .E8` with respect to `X 1` is `3 * X 1 ^ 2`. -/
@[simp] theorem pderiv_one_duValPoly_E8 :
    MvPolynomial.pderiv (1 : Fin 3) (duValPoly R .E8) = 3 * X 1 ^ 2 := by simp [duValPoly_E8]

/-- The partial derivative of `duValPoly R (.A n)` with respect to `X 2` is `(n + 1) * X 2 ^ n`. -/
@[simp] theorem pderiv_two_duValPoly_A (n : ℕ) :
    MvPolynomial.pderiv (2 : Fin 3) (duValPoly R (.A n)) =
      ((n + 1 : ℕ) : MvPolynomial (Fin 3) R) * X 2 ^ n := by simp [duValPoly_A]

/-- The partial derivative of `duValPoly R (.D n)` with respect to `X 2` is
`X 1 ^ 2 + (n - 1) * X 2 ^ (n - 2)`. -/
@[simp] theorem pderiv_two_duValPoly_D (n : ℕ) :
    MvPolynomial.pderiv (2 : Fin 3) (duValPoly R (.D n)) =
      X 1 ^ 2 + ((n - 1 : ℕ) : MvPolynomial (Fin 3) R) * X 2 ^ (n - 2) := by
  simp [duValPoly_D, Nat.sub_sub]

/-- The partial derivative of `duValPoly R .E6` with respect to `X 2` is `4 * X 2 ^ 3`. -/
@[simp] theorem pderiv_two_duValPoly_E6 :
    MvPolynomial.pderiv (2 : Fin 3) (duValPoly R .E6) = 4 * X 2 ^ 3 := by simp [duValPoly_E6]

/-- The partial derivative of `duValPoly R .E7` with respect to `X 2` is `3 * X 1 * X 2 ^ 2`. -/
@[simp] theorem pderiv_two_duValPoly_E7 :
    MvPolynomial.pderiv (2 : Fin 3) (duValPoly R .E7) = 3 * X 1 * X 2 ^ 2 := by
  simp only [duValPoly_E7, map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self,
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  ring

/-- The partial derivative of `duValPoly R .E8` with respect to `X 2` is `5 * X 2 ^ 4`. -/
@[simp] theorem pderiv_two_duValPoly_E8 :
    MvPolynomial.pderiv (2 : Fin 3) (duValPoly R .E8) = 5 * X 2 ^ 4 := by simp [duValPoly_E8]

/-- Every first formal partial derivative of a valid Du Val polynomial vanishes at the origin. -/
theorem eval_zero_pderiv_duValPoly {t : TauCeti.AffineDynkinType} (ht : t.Valid) (i : Fin 3) :
    MvPolynomial.eval (0 : Fin 3 → R) (MvPolynomial.pderiv i (duValPoly R t)) = 0 := by
  fin_cases i
  · simp
  · cases t <;> simp
  · cases t with
    | A n =>
      simp only [TauCeti.AffineDynkinType.valid_A] at ht
      have hne : n ≠ 0 := by omega
      simp [zero_pow hne]
    | D n =>
      simp only [TauCeti.AffineDynkinType.valid_D] at ht
      have hne : n - 2 ≠ 0 := by omega
      simp [zero_pow hne]
    | E6 => simp
    | E7 => simp
    | E8 => simp

end DuValPoly

section IsolatedSingularity

/-- Over any integral domain of characteristic zero, the origin is the unique point at which a
valid Du Val polynomial and all of its first partial derivatives vanish. -/
theorem eval_duValPoly_and_pderiv_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {t : TauCeti.AffineDynkinType} (ht : t.Valid) (v : Fin 3 → R) :
    (MvPolynomial.eval v (duValPoly R t) = 0 ∧
      ∀ i : Fin 3, MvPolynomial.eval v (MvPolynomial.pderiv i (duValPoly R t)) = 0) ↔
      v = 0 := by
  refine ⟨fun ⟨_, hp⟩ ↦ ?_, fun h ↦ h ▸ ⟨eval_zero_duValPoly ht, eval_zero_pderiv_duValPoly ht⟩⟩
  have hv0 : v 0 = 0 := by
    have h0 := hp 0
    simp only [pderiv_zero_duValPoly, map_mul, map_ofNat, eval_X, mul_eq_zero] at h0
    exact h0.resolve_left (by norm_num)
  have h12 : v 1 = 0 ∧ v 2 = 0 := by
    cases t with
    | A n =>
      simp only [TauCeti.AffineDynkinType.valid_A] at ht
      have h1 := hp 1; have h2 := hp 2
      simp only [pderiv_one_duValPoly_A, map_mul, map_ofNat, eval_X, mul_eq_zero] at h1
      simp only [pderiv_two_duValPoly_A, map_mul, map_natCast, map_pow, eval_X, mul_eq_zero] at h2
      have hcast : ((n + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact ⟨h1.resolve_left (by norm_num), eq_zero_of_pow_eq_zero (h2.resolve_left hcast)⟩
    | D n =>
      simp only [TauCeti.AffineDynkinType.valid_D] at ht
      have h1 := hp 1; have h2 := hp 2
      simp only [pderiv_one_duValPoly_D, map_mul, map_ofNat, eval_X, mul_eq_zero] at h1
      simp only [pderiv_two_duValPoly_D, map_add, map_mul, map_natCast, map_pow, eval_X] at h2
      have hne2 : n - 2 ≠ 0 := by omega
      rcases h1 with h1' | hv2
      · have hv1 : v 1 = 0 := h1'.resolve_left (by norm_num)
        rw [hv1, zero_pow (by norm_num), zero_add, mul_eq_zero] at h2
        have hcast : ((n - 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact ⟨hv1, eq_zero_of_pow_eq_zero (h2.resolve_left hcast)⟩
      · rw [hv2, zero_pow hne2, mul_zero, add_zero] at h2
        exact ⟨eq_zero_of_pow_eq_zero h2, hv2⟩
    | E6 =>
      have h1 := hp 1; have h2 := hp 2
      simp only [pderiv_one_duValPoly_E6, map_mul, map_ofNat, map_pow, eval_X, mul_eq_zero] at h1
      simp only [pderiv_two_duValPoly_E6, map_mul, map_ofNat, map_pow, eval_X, mul_eq_zero] at h2
      exact ⟨eq_zero_of_pow_eq_zero (h1.resolve_left (by norm_num)),
        eq_zero_of_pow_eq_zero (h2.resolve_left (by norm_num))⟩
    | E7 =>
      have h1 := hp 1; have h2 := hp 2
      simp only [pderiv_one_duValPoly_E7, map_add, map_mul, map_ofNat, map_pow, eval_X] at h1
      simp only [pderiv_two_duValPoly_E7, map_mul, map_ofNat, map_pow, eval_X, mul_eq_zero] at h2
      rcases h2 with h2' | hv2pow
      · have hv1 : v 1 = 0 := h2'.resolve_left (by norm_num)
        rw [hv1, zero_pow (by norm_num), mul_zero, zero_add] at h1
        exact ⟨hv1, eq_zero_of_pow_eq_zero h1⟩
      · have hv2 : v 2 = 0 := eq_zero_of_pow_eq_zero hv2pow
        rw [hv2, zero_pow (by norm_num), add_zero, mul_eq_zero] at h1
        exact ⟨eq_zero_of_pow_eq_zero (h1.resolve_left (by norm_num)), hv2⟩
    | E8 =>
      have h1 := hp 1; have h2 := hp 2
      simp only [pderiv_one_duValPoly_E8, map_mul, map_ofNat, map_pow, eval_X, mul_eq_zero] at h1
      simp only [pderiv_two_duValPoly_E8, map_mul, map_ofNat, map_pow, eval_X, mul_eq_zero] at h2
      exact ⟨eq_zero_of_pow_eq_zero (h1.resolve_left (by norm_num)),
        eq_zero_of_pow_eq_zero (h2.resolve_left (by norm_num))⟩
  funext i; fin_cases i
  · exact hv0
  · exact h12.1
  · exact h12.2

end IsolatedSingularity

/-! ### Quasi-homogeneity and exact Coxeter weight ratios -/

section WeightedHomogeneity

/-- The canonical quasi-homogeneous weight vector `(w₀, w₁, w₂) : Fin 3 → ℕ` for each Du Val
type. -/
def duValWeights : TauCeti.AffineDynkinType → Fin 3 → ℕ
  | .A n => ![n + 1, n + 1, 2]
  | .D n => ![n - 1, n - 2, 2]
  | .E6 => ![6, 4, 3]
  | .E7 => ![9, 6, 4]
  | .E8 => ![15, 10, 6]

/-- Definitional unfolding of `AlgebraicGeometry.duValWeights`. -/
theorem duValWeights_def (t : TauCeti.AffineDynkinType) :
    duValWeights t =
      match t with
      | .A n => ![n + 1, n + 1, 2]
      | .D n => ![n - 1, n - 2, 2]
      | .E6 => ![6, 4, 3]
      | .E7 => ![9, 6, 4]
      | .E8 => ![15, 10, 6] := (rfl)

/-- Weight vector of `A n`. -/
@[simp] theorem duValWeights_A (n : ℕ) : duValWeights (.A n) = ![n + 1, n + 1, 2] := (rfl)

/-- Weight vector of `D n`. -/
@[simp] theorem duValWeights_D (n : ℕ) : duValWeights (.D n) = ![n - 1, n - 2, 2] := (rfl)

/-- Weight vector of `E6`. -/
@[simp] theorem duValWeights_E6 : duValWeights .E6 = ![6, 4, 3] := (rfl)

/-- Weight vector of `E7`. -/
@[simp] theorem duValWeights_E7 : duValWeights .E7 = ![9, 6, 4] := (rfl)

/-- Weight vector of `E8`. -/
@[simp] theorem duValWeights_E8 : duValWeights .E8 = ![15, 10, 6] := (rfl)

/-- The weighted degree $d(\Gamma)$ of the canonical Du Val polynomial of type $\Gamma$. -/
def duValWeightedDeg : TauCeti.AffineDynkinType → ℕ
  | .A n => 2 * (n + 1)
  | .D n => 2 * (n - 1)
  | .E6 => 12
  | .E7 => 18
  | .E8 => 30

/-- Definitional unfolding of `AlgebraicGeometry.duValWeightedDeg`. -/
theorem duValWeightedDeg_def (t : TauCeti.AffineDynkinType) :
    duValWeightedDeg t =
      match t with
      | .A n => 2 * (n + 1) | .D n => 2 * (n - 1) | .E6 => 12 | .E7 => 18 | .E8 => 30 := (rfl)

/-- Weighted degree of `A n`. -/
@[simp] theorem duValWeightedDeg_A (n : ℕ) : duValWeightedDeg (.A n) = 2 * (n + 1) := (rfl)

/-- Weighted degree of `D n`. -/
@[simp] theorem duValWeightedDeg_D (n : ℕ) : duValWeightedDeg (.D n) = 2 * (n - 1) := (rfl)

/-- Weighted degree of `E6`. -/
@[simp] theorem duValWeightedDeg_E6 : duValWeightedDeg .E6 = 12 := (rfl)

/-- Weighted degree of `E7`. -/
@[simp] theorem duValWeightedDeg_E7 : duValWeightedDeg .E7 = 18 := (rfl)

/-- Weighted degree of `E8`. -/
@[simp] theorem duValWeightedDeg_E8 : duValWeightedDeg .E8 = 30 := (rfl)

/-- Every valid Du Val type has strictly positive weighted degree. -/
theorem duValWeightedDeg_pos {t : TauCeti.AffineDynkinType} (ht : t.Valid) :
    0 < duValWeightedDeg t := by cases t <;> simp at ht ⊢; omega

/-- Every coordinate weight of a valid Du Val type is strictly positive. -/
theorem duValWeights_pos {t : TauCeti.AffineDynkinType} (ht : t.Valid) (i : Fin 3) :
    0 < duValWeights t i := by
  cases t <;> fin_cases i <;> simp at ht ⊢
  all_goals omega

private lemma isWeightedHomogeneous_X_pow_eq {R : Type*} [CommSemiring R]
    {w : Fin 3 → ℕ} {i : Fin 3} {k d : ℕ} (h : k * w i = d) :
    (X i ^ k : MvPolynomial (Fin 3) R).IsWeightedHomogeneous w d := by
  rw [← h]; simpa only [smul_eq_mul] using (isWeightedHomogeneous_X (R := R) w i).pow k

/-- Every valid Du Val polynomial is weighted homogeneous of weighted degree `duValWeightedDeg t`
with respect to the weight vector `duValWeights t`. -/
theorem isWeightedHomogeneous_duValPoly {R : Type*} [CommSemiring R]
    {t : TauCeti.AffineDynkinType} (ht : t.Valid) :
    (duValPoly R t).IsWeightedHomogeneous (duValWeights t) (duValWeightedDeg t) := by
  cases t with
  | A n =>
    rw [duValPoly_A]
    exact ((isWeightedHomogeneous_X_pow_eq (by simp)).add
      (isWeightedHomogeneous_X_pow_eq (by simp))).add
      (isWeightedHomogeneous_X_pow_eq (by simp; ring))
  | D n =>
    simp only [TauCeti.AffineDynkinType.valid_D] at ht; rw [duValPoly_D]
    have h1 : (X 1 ^ 2 : MvPolynomial (Fin 3) R).IsWeightedHomogeneous
        (duValWeights (.D n)) (2 * (n - 2)) := isWeightedHomogeneous_X_pow_eq (by simp)
    have h2 : (X 2 : MvPolynomial (Fin 3) R).IsWeightedHomogeneous (duValWeights (.D n)) 2 := by
      simpa using isWeightedHomogeneous_X (R := R) (duValWeights (.D n)) 2
    have hdeg : 2 * (n - 2) + 2 = duValWeightedDeg (.D n) := by simp; omega
    exact ((isWeightedHomogeneous_X_pow_eq (by simp)).add (hdeg ▸ h1.mul h2)).add
      (isWeightedHomogeneous_X_pow_eq (by simp; omega))
  | E6 =>
    rw [duValPoly_E6]
    exact ((isWeightedHomogeneous_X_pow_eq (by simp)).add
      (isWeightedHomogeneous_X_pow_eq (by simp))).add (isWeightedHomogeneous_X_pow_eq (by simp))
  | E7 =>
    rw [duValPoly_E7]
    have h1 : (X 1 : MvPolynomial (Fin 3) R).IsWeightedHomogeneous (duValWeights .E7) 6 := by
      simpa using isWeightedHomogeneous_X (R := R) (duValWeights .E7) 1
    have h2 : (X 2 ^ 3 : MvPolynomial (Fin 3) R).IsWeightedHomogeneous (duValWeights .E7) 12 :=
      isWeightedHomogeneous_X_pow_eq (by simp)
    exact ((isWeightedHomogeneous_X_pow_eq (by simp)).add
      (isWeightedHomogeneous_X_pow_eq (by simp))).add (by simpa using h1.mul h2)
  | E8 =>
    rw [duValPoly_E8]
    exact ((isWeightedHomogeneous_X_pow_eq (by simp)).add
      (isWeightedHomogeneous_X_pow_eq (by simp))).add (isWeightedHomogeneous_X_pow_eq (by simp))

/-- The weighted surface pole ratio $(w_0 + w_1 + w_2) / d(\Gamma)$ equals $1 + 1 / h(\Gamma)$
for every valid Du Val type. -/
theorem duValWeights_surfaceRatio_eq {t : TauCeti.AffineDynkinType} (ht : t.Valid) :
    (∑ i : Fin 3, (duValWeights t i : ℚ)) / (duValWeightedDeg t : ℚ) =
      1 + 1 / (t.coxeterNumber : ℚ) := by
  rw [Fin.sum_univ_three]
  cases t with
  | A n =>
    simp only [duValWeights_A, duValWeightedDeg_A, TauCeti.AffineDynkinType.coxeterNumber_A,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp; ring
  | D n =>
    simp only [TauCeti.AffineDynkinType.valid_D] at ht
    simp only [duValWeights_D, duValWeightedDeg_D, TauCeti.AffineDynkinType.coxeterNumber_D,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have h1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have h2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have h3 : ((2 * n - 2 : ℕ) : ℚ) = 2 * (n : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [Nat.cast_mul, h1, h2, h3]
    have hn : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast ht
    have hne : (2 : ℚ) * (n : ℚ) - 2 ≠ 0 := by linarith
    have hne' : (n : ℚ) - 1 ≠ 0 := by linarith
    field_simp; ring
  | E6 | E7 | E8 => simp; norm_num

/-- The weighted plane-curve log canonical threshold $(w_1 + w_2) / d(\Gamma)$ equals
$1 / 2 + 1 / h(\Gamma)$ for every valid Du Val type. -/
theorem duValWeights_planeCurveLct_eq {t : TauCeti.AffineDynkinType} (ht : t.Valid) :
    ((duValWeights t 1 : ℚ) + (duValWeights t 2 : ℚ)) / (duValWeightedDeg t : ℚ) =
      1 / 2 + 1 / (t.coxeterNumber : ℚ) := by
  have hsurf := duValWeights_surfaceRatio_eq ht
  rw [Fin.sum_univ_three] at hsurf
  have hw0 : (duValWeights t 0 : ℚ) / (duValWeightedDeg t : ℚ) = 1 / 2 := by
    cases t with
    | A n =>
      simp only [duValWeights_A, duValWeightedDeg_A, Matrix.cons_val_zero, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
      field_simp
    | D n =>
      simp only [TauCeti.AffineDynkinType.valid_D] at ht
      simp only [duValWeights_D, duValWeightedDeg_D, Matrix.cons_val_zero, Nat.cast_mul,
        Nat.cast_ofNat]
      have hne : ((n - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    | E6 | E7 | E8 => simp; norm_num
  linarith [show ((duValWeights t 0 : ℚ) + (duValWeights t 1 : ℚ) + (duValWeights t 2 : ℚ)) /
      (duValWeightedDeg t : ℚ) = (duValWeights t 0 : ℚ) / (duValWeightedDeg t : ℚ) +
      ((duValWeights t 1 : ℚ) + (duValWeights t 2 : ℚ)) / (duValWeightedDeg t : ℚ) by ring]

/-- For every valid Du Val type, the weighted surface pole ratio strictly exceeds `1`. -/
theorem one_lt_duValWeights_surfaceRatio {t : TauCeti.AffineDynkinType} (ht : t.Valid) :
    1 < (∑ i : Fin 3, (duValWeights t i : ℚ)) / (duValWeightedDeg t : ℚ) := by
  rw [duValWeights_surfaceRatio_eq ht]
  have hpos : (0 : ℚ) < (t.coxeterNumber : ℚ) := by
    exact_mod_cast TauCeti.AffineDynkinType.coxeterNumber_pos ht
  linarith [one_div_pos.mpr hpos]

/-- For every valid Du Val type, the weighted plane-curve log canonical threshold is at most `1`. -/
theorem duValWeights_planeCurveLct_le_one {t : TauCeti.AffineDynkinType} (ht : t.Valid) :
    ((duValWeights t 1 : ℚ) + (duValWeights t 2 : ℚ)) / (duValWeightedDeg t : ℚ) ≤ 1 := by
  rw [duValWeights_planeCurveLct_eq ht]
  have htwo : (2 : ℚ) ≤ (t.coxeterNumber : ℚ) := by
    exact_mod_cast TauCeti.AffineDynkinType.two_le_coxeterNumber ht
  linarith [one_div_le_one_div_of_le (by norm_num) htwo]

/-- For every valid Du Val type other than `A 1`, the weighted plane-curve log canonical threshold
is strictly less than `1`. -/
theorem duValWeights_planeCurveLct_lt_one {t : TauCeti.AffineDynkinType} (ht : t.Valid)
    (hA1 : t ≠ .A 1) :
    ((duValWeights t 1 : ℚ) + (duValWeights t 2 : ℚ)) / (duValWeightedDeg t : ℚ) < 1 := by
  rw [duValWeights_planeCurveLct_eq ht]
  have hnat : 3 ≤ t.coxeterNumber := by
    cases t with
    | A n =>
      simp only [TauCeti.AffineDynkinType.valid_A] at ht
      have hn1 : n ≠ 1 := fun h ↦ hA1 (by rw [h])
      simp only [TauCeti.AffineDynkinType.coxeterNumber_A]; omega
    | D n =>
      simp only [TauCeti.AffineDynkinType.valid_D] at ht
      simp only [TauCeti.AffineDynkinType.coxeterNumber_D]; omega
    | E6 | E7 | E8 => simp
  have hthree : (3 : ℚ) ≤ (t.coxeterNumber : ℚ) := by exact_mod_cast hnat
  linarith [one_div_lt_one_div_of_lt (by norm_num : (0 : ℚ) < 2) (by linarith : (2 : ℚ) < _)]

end WeightedHomogeneity

/-! ### Real versus complex zero-locus dichotomy -/

section ZeroLocusDichotomy

/-- Over any strictly linearly ordered commutative ring, the `A n` Du Val polynomial for odd `n`
vanishes only at the origin. -/
theorem eval_duValPoly_A_eq_zero_iff_zero_of_odd {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (hn : Odd n) (v : Fin 3 → R) :
    MvPolynomial.eval v (duValPoly R (.A n)) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, eval_duValPoly_A]; simp⟩
  obtain ⟨m, rfl⟩ := hn
  rw [eval_duValPoly_A] at h
  have hpow : v 2 ^ (2 * m + 1 + 1) = (v 2 ^ (m + 1)) ^ 2 := by rw [← pow_mul]; congr 1; omega
  rw [hpow] at h
  have h0 : 0 ≤ v 0 ^ 2 := sq_nonneg (v 0)
  have h1 : 0 ≤ v 1 ^ 2 := sq_nonneg (v 1)
  have h2 : 0 ≤ (v 2 ^ (m + 1)) ^ 2 := sq_nonneg (v 2 ^ (m + 1))
  have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hv2sq : (v 2 ^ (m + 1)) ^ 2 = 0 := by linarith
  have hv2 : v 2 = 0 := eq_zero_of_pow_eq_zero (sq_eq_zero_iff.mp hv2sq)
  funext i; fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

/-- Over any nontrivial commutative ring, the `A n` Du Val polynomial for even `n` admits a
nonzero root. -/
theorem exists_ne_zero_eval_duValPoly_A_of_even {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : Even n) :
    ∃ v : Fin 3 → R, v ≠ 0 ∧ MvPolynomial.eval v (duValPoly R (.A n)) = 0 := by
  refine ⟨![1, 0, -1], fun h ↦ by simpa using congrFun h 0, ?_⟩
  simp only [eval_duValPoly_A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  rw [(hn.add_odd odd_one).neg_one_pow]; ring

/-- Over `ℂ`, every valid Du Val polynomial admits a nonzero root. -/
theorem exists_ne_zero_eval_duValPoly_complex {t : TauCeti.AffineDynkinType} (ht : t.Valid) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ MvPolynomial.eval v (duValPoly ℂ t) = 0 := by
  cases t with
  | A n => exact ⟨![1, Complex.I, 0], fun h ↦ by simpa using congrFun h 0, by simp [Complex.I_sq]⟩
  | D n =>
    simp only [TauCeti.AffineDynkinType.valid_D] at ht
    have hne : n - 1 ≠ 0 := by omega
    exact ⟨![0, 1, 0], fun h ↦ by simpa using congrFun h 1, by simp [zero_pow hne]⟩
  | E6 => exact ⟨![Complex.I, 1, 0], fun h ↦ by simpa using congrFun h 1, by simp [Complex.I_sq]⟩
  | E7 => exact ⟨![0, 0, 1], fun h ↦ by simpa using congrFun h 2, by simp⟩
  | E8 => exact ⟨![Complex.I, 1, 0], fun h ↦ by simpa using congrFun h 1, by simp [Complex.I_sq]⟩

end ZeroLocusDichotomy

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witnesses for Du Val singularities: the minimal valid types `A 1`, `D 4`, `E6`,
`E7`, and `E8` realize Coxeter numbers `2, 6, 12, 18, 30` and weighted surface pole ratios
`3/2, 7/6, 13/12, 19/18, 31/30`, while `A 0` and `D 3` fail validity. -/
theorem exists_nontrivial_duVal_witnesses :
    ((TauCeti.AffineDynkinType.A 1).Valid ∧ (TauCeti.AffineDynkinType.A 1).coxeterNumber = 2 ∧
      (∑ i : Fin 3, (duValWeights (.A 1) i : ℚ)) / (duValWeightedDeg (.A 1) : ℚ) = 3 / 2) ∧
    ((TauCeti.AffineDynkinType.D 4).Valid ∧ (TauCeti.AffineDynkinType.D 4).coxeterNumber = 6 ∧
      (∑ i : Fin 3, (duValWeights (.D 4) i : ℚ)) / (duValWeightedDeg (.D 4) : ℚ) = 7 / 6) ∧
    (TauCeti.AffineDynkinType.E6.Valid ∧ TauCeti.AffineDynkinType.E6.coxeterNumber = 12 ∧
      (∑ i : Fin 3, (duValWeights .E6 i : ℚ)) / (duValWeightedDeg .E6 : ℚ) = 13 / 12) ∧
    (TauCeti.AffineDynkinType.E7.Valid ∧ TauCeti.AffineDynkinType.E7.coxeterNumber = 18 ∧
      (∑ i : Fin 3, (duValWeights .E7 i : ℚ)) / (duValWeightedDeg .E7 : ℚ) = 19 / 18) ∧
    (TauCeti.AffineDynkinType.E8.Valid ∧ TauCeti.AffineDynkinType.E8.coxeterNumber = 30 ∧
      (∑ i : Fin 3, (duValWeights .E8 i : ℚ)) / (duValWeightedDeg .E8 : ℚ) = 31 / 30) ∧
    (¬ (TauCeti.AffineDynkinType.A 0).Valid ∧ ¬ (TauCeti.AffineDynkinType.D 3).Valid) := by
  refine ⟨⟨by simp, rfl, ?_⟩, ⟨by simp, rfl, ?_⟩, ⟨by simp, rfl, ?_⟩, ⟨by simp, rfl, ?_⟩,
    ⟨by simp, rfl, ?_⟩, ⟨by simp, by simp⟩⟩
  all_goals rw [duValWeights_surfaceRatio_eq (by simp)]; norm_num

end Witnesses

end AlgebraicGeometry
