module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases

/-!
# Universal Three-Element Generation of Finite Products of Matrix Rings over `𝔽₂`

This module formalizes the universal bounded ring-generation mechanism for finite direct products
of matrix rings over `ZMod 2` (`M. Kassabov`, *Universal lattices and unbounded rank expanders* and
*Symmetric groups and expander graphs*, Inventiones Mathematicae 170 (2007), 297–354). Given any
matrix size `r : ℕ`, any finite index type `ι`, and any injective family
`C : ι → Matrix (Fin r) (Fin r) (ZMod 2)` (supporting up to `2 ^ (r ^ 2)` factors), the product
ring `ι → Matrix (Fin r) (Fin r) (ZMod 2)` is generated as a unital ring by three explicit elements:
the constant cyclic shift matrix `Matrix.shiftMat`, the constant `(0, 0)` matrix unit
`Matrix.unitZeroMat`, and the coordinate-separating tuple `Matrix.sepMat C`.

## Main declarations

* `Matrix.shiftMat`: constant tuple of the cyclic shift permutation matrix on `Fin r`.
* `Matrix.unitZeroMat`: constant tuple of the `(0, 0)` elementary matrix unit on `Fin r`.
* `Matrix.sepMat`: coordinate-separating tuple `C : ι → Matrix (Fin r) (Fin r) (ZMod 2)`.
* `Matrix.shiftMat_pow_mul_unitZeroMat_mul_shiftMat_pow`: explicit monomial formula producing every
  constant matrix unit `fun _ ↦ Matrix.single u v 1`.
* `Matrix.subring_closure_shiftMat_unitZeroMat_sepMat`: universal ring generation
  `Subring.closure {1, shiftMat ι r, unitZeroMat ι r, sepMat C} = ⊤` for injective `C`.
* `Matrix.subring_closure_three_generators_eq_top`: three-generator version
  `Subring.closure {shiftMat ι r, unitZeroMat ι r, sepMat C} = ⊤`.
* `Matrix.subring_closure_shiftMat_unitZeroMat_sepMat_eq_top_iff`: exact equivalence between
  `Subring.closure {1, shiftMat ι r, unitZeroMat ι r, sepMat C} = ⊤` and `Function.Injective C`
  whenever `1 ≤ r`.
* `Matrix.exists_sepMat_subring_closure_eq_top_iff`: cardinality criterion characterizing when
  `ι → Matrix (Fin r) (Fin r) (ZMod 2)` admits a separating generator `sepMat C` (`1 ≤ r` and
  `Fintype.card ι ≤ 2 ^ (r ^ 2)`).
* `Matrix.exists_mul_eq_and_mul_eq_zero_of_mul_self_eq_zero`: orthogonal rank-split factorization
  `M = A * B` with `B * A = 0` for any square-zero matrix `M * M = 0` over `ZMod 2`.
* `Matrix.exists_three_involutions_mul_eq`: factorization `Z = J₁ * J₂ * J₃` of every invertible
  matrix `Z : Matrix (Fin r) (Fin r) (ZMod 2)` into three involutions (`J_k * J_k = 1`).

## References

* Sean Eberhard, Luca Sabatini, *Expanding groups with large diameter*, arXiv:2602.13582 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Explicit ring generators on products of matrix rings over `ZMod 2` -/

/-- Constant tuple in `ι → Matrix (Fin r) (Fin r) (ZMod 2)` whose value at every coordinate is the
cyclic shift permutation matrix `(a, b) ↦ if a = finRotate r b then 1 else 0`. -/
def shiftMat (ι : Type*) (r : ℕ) : ι → Matrix (Fin r) (Fin r) (ZMod 2) :=
  fun _ ↦ Matrix.of fun (a b : Fin r) ↦ if a = finRotate r b then 1 else 0

/-- Definitional unfolding of `Matrix.shiftMat`. -/
theorem shiftMat_def (ι : Type*) (r : ℕ) :
    shiftMat ι r = fun _ ↦ Matrix.of fun (a b : Fin r) ↦ if a = finRotate r b then 1 else 0 :=
  rfl

@[simp]
theorem shiftMat_apply (ι : Type*) (r : ℕ) (i : ι) (a b : Fin r) :
    shiftMat ι r i a b = if a = finRotate r b then 1 else 0 :=
  rfl

/-- Constant tuple in `ι → Matrix (Fin r) (Fin r) (ZMod 2)` whose value at every coordinate is the
`(0, 0)` elementary matrix unit. -/
def unitZeroMat (ι : Type*) (r : ℕ) : ι → Matrix (Fin r) (Fin r) (ZMod 2) :=
  fun _ ↦ Matrix.of fun (a b : Fin r) ↦ if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then 1 else 0

/-- Definitional unfolding of `Matrix.unitZeroMat`. -/
theorem unitZeroMat_def (ι : Type*) (r : ℕ) :
    unitZeroMat ι r =
      fun _ ↦ Matrix.of fun (a b : Fin r) ↦ if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then 1 else 0 :=
  rfl

@[simp]
theorem unitZeroMat_apply (ι : Type*) (r : ℕ) (i : ι) (a b : Fin r) :
    unitZeroMat ι r i a b = if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then 1 else 0 :=
  rfl

/-- When `r` is nonzero, every coordinate of `Matrix.unitZeroMat` coincides with
`Matrix.single 0 0 1`. -/
theorem unitZeroMat_coord_eq_single (ι : Type*) (r : ℕ) [NeZero r] (i : ι) :
    unitZeroMat ι r i = Matrix.single 0 0 1 := by
  ext a b
  rw [unitZeroMat_apply, Matrix.single_apply]
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      simp only [Fin.val_zero, and_self, ↓reduceIte]
    · have h0b : (0 : Fin r) ≠ b := Ne.symm hb
      have hnb : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext (h.trans (Fin.val_zero r).symm))
      simp only [Fin.val_zero, hnb, h0b, and_false, ↓reduceIte]
  · have h0a : (0 : Fin r) ≠ a := Ne.symm ha
    have hna : (a : ℕ) ≠ 0 := fun h ↦ ha (Fin.ext (h.trans (Fin.val_zero r).symm))
    simp only [hna, h0a, false_and, ↓reduceIte]

/-- Coordinate-separating element of `ι → Matrix (Fin r) (Fin r) (ZMod 2)` associated to a family
`C : ι → Matrix (Fin r) (Fin r) (ZMod 2)`. -/
def sepMat {ι : Type*} {r : ℕ} (C : ι → Matrix (Fin r) (Fin r) (ZMod 2)) :
    ι → Matrix (Fin r) (Fin r) (ZMod 2) :=
  C

/-- Definitional unfolding of `Matrix.sepMat`. -/
theorem sepMat_def {ι : Type*} {r : ℕ} (C : ι → Matrix (Fin r) (Fin r) (ZMod 2)) :
    sepMat C = C :=
  rfl

@[simp]
theorem sepMat_apply {ι : Type*} {r : ℕ} (C : ι → Matrix (Fin r) (Fin r) (ZMod 2)) (i : ι) :
    sepMat C i = C i :=
  rfl

/-! ### 2. Permutation powers and constant elementary matrix units -/

private def permMat {r : ℕ} (σ : Equiv.Perm (Fin r)) : Matrix (Fin r) (Fin r) (ZMod 2) :=
  Matrix.of fun (a b : Fin r) ↦ if a = σ b then 1 else 0

private lemma permMat_one (r : ℕ) : permMat (1 : Equiv.Perm (Fin r)) = 1 := by
  ext a b
  rw [Matrix.one_apply]
  simp only [permMat, of_apply, Equiv.Perm.coe_one, id_eq]
  rfl

private lemma permMat_mul {r : ℕ} (σ τ : Equiv.Perm (Fin r)) :
    permMat σ * permMat τ = permMat (σ * τ) := by
  ext a c
  rw [Matrix.mul_apply]
  simp only [permMat, of_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (τ c)]
  · simp only [↓reduceIte, mul_one]
    rfl
  · intro b _ hb
    have hne : b ≠ τ c := hb
    simp only [hne, ↓reduceIte, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (τ c)))

private lemma permMat_pow {r : ℕ} (σ : Equiv.Perm (Fin r)) (k : ℕ) :
    permMat σ ^ k = permMat (σ ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, permMat_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, permMat_mul]

private lemma perm_apply_inv_self {α : Type*} (τ : Equiv.Perm α) (x : α) :
    τ (τ⁻¹ x) = x :=
  congrFun (congrArg DFunLike.coe (mul_inv_cancel τ)) x

private lemma permMat_mul_single_mul_permMat {r : ℕ} (σ τ : Equiv.Perm (Fin r))
    (u v : Fin r) (c : ZMod 2) :
    permMat σ * Matrix.single u v c * permMat τ = Matrix.single (σ u) (τ⁻¹ v) c := by
  ext a b
  rw [Matrix.mul_apply]
  have hleft :
      ∀ k : Fin r,
        (permMat σ * Matrix.single u v c) a k =
        if a = σ u ∧ k = v then c else 0 := by
    intro k
    rw [Matrix.mul_apply]
    simp only [permMat, of_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single u]
    · by_cases ha : a = σ u
      · subst ha
        by_cases hk : k = v
        · subst hk
          simp only [and_self, ↓reduceIte, one_mul]
        · have hvk : v ≠ k := Ne.symm hk
          simp only [hk, hvk, and_false, ↓reduceIte, mul_zero]
      · simp only [ha, false_and, ↓reduceIte, zero_mul]
    · intro x _ hx
      have hux : u ≠ x := hx.symm
      simp only [hux, false_and, ↓reduceIte, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ u))
  simp_rw [hleft]
  simp only [permMat, of_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single v]
  · by_cases ha : a = σ u
    · subst ha
      by_cases hb : b = τ⁻¹ v
      · subst hb
        have hvb : v = τ (τ⁻¹ v) := (perm_apply_inv_self τ v).symm
        rw [← hvb]
        simp only [and_self, ↓reduceIte, mul_one]
      · have h2b : τ⁻¹ v ≠ b := Ne.symm hb
        have hvb : v ≠ τ b := by
          intro h
          apply hb
          have h2 := congrArg (fun x ↦ τ⁻¹ x) h
          have h3 : τ⁻¹ (τ b) = b :=
            congrFun (congrArg DFunLike.coe (inv_mul_cancel τ)) b
          rw [h3] at h2
          exact h2.symm
        simp only [h2b, hvb, and_false, ↓reduceIte, mul_zero]
    · have ha' : σ u ≠ a := Ne.symm ha
      simp only [ha, ha', false_and, ↓reduceIte, zero_mul]
  · intro k _ hk
    simp only [hk, and_false, ↓reduceIte, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ v))

private lemma coe_finRotate_succ_mod (n : ℕ) (x : Fin (n + 1)) :
    ((finRotate (n + 1) x : Fin (n + 1)) : ℕ) = ((x : ℕ) + 1) % (n + 1) := by
  rw [coe_finRotate]
  by_cases hx : x = Fin.last n
  · subst hx
    simp only [↓reduceIte, Fin.val_last]
    exact (Nat.mod_self (n + 1)).symm
  · simp only [hx, ↓reduceIte]
    have hlt : (x : ℕ) < n := by
      have hle : (x : ℕ) < n + 1 := x.isLt
      have hne : (x : ℕ) ≠ n := fun h ↦ hx (Fin.ext h)
      omega
    exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma coe_finRotate_succ_pow_mod (n : ℕ) (k : ℕ) (x : Fin (n + 1)) :
    ((((finRotate (n + 1)) ^ k) x : Fin (n + 1)) : ℕ) = ((x : ℕ) + k) % (n + 1) := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq, add_zero]
    exact (Nat.mod_eq_of_lt x.isLt).symm
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, coe_finRotate_succ_mod, ih]
    rw [Nat.mod_add_mod, ← add_assoc]

/-- Explicit monomial formula expressing every constant elementary matrix unit
`fun _ ↦ Matrix.single u v 1` as a product of powers of `Matrix.shiftMat` around
`Matrix.unitZeroMat`. -/
theorem shiftMat_pow_mul_unitZeroMat_mul_shiftMat_pow (ι : Type*) (r : ℕ) (u v : Fin r) :
    shiftMat ι r ^ (u : ℕ) * unitZeroMat ι r * shiftMat ι r ^ (r - (v : ℕ)) =
      fun _ ↦ Matrix.single u v 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Fin.elim0 u
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    ext i a b
    have hshift : ∀ k : ℕ, (shiftMat ι (n + 1) ^ k) i = permMat (finRotate (n + 1)) ^ k := by
      intro k
      simp only [Pi.pow_apply]
      rfl
    change ((shiftMat ι (n + 1) ^ (u : ℕ)) i * unitZeroMat ι (n + 1) i *
      (shiftMat ι (n + 1) ^ ((n + 1) - (v : ℕ))) i) a b = Matrix.single u v 1 a b
    rw [hshift (u : ℕ), hshift ((n + 1) - (v : ℕ)), unitZeroMat_coord_eq_single,
      permMat_pow, permMat_pow, permMat_mul_single_mul_permMat]
    have hu : ((finRotate (n + 1)) ^ (u : ℕ)) 0 = u := by
      apply Fin.ext
      rw [coe_finRotate_succ_pow_mod, Fin.val_zero, zero_add]
      exact Nat.mod_eq_of_lt u.isLt
    have hv : ((finRotate (n + 1)) ^ ((n + 1) - (v : ℕ)))⁻¹ 0 = v := by
      apply ((finRotate (n + 1)) ^ ((n + 1) - (v : ℕ))).injective
      rw [perm_apply_inv_self]
      apply Fin.ext
      rw [coe_finRotate_succ_pow_mod, Fin.val_zero]
      have hsum : (v : ℕ) + (n + 1 - (v : ℕ)) = n + 1 := by
        have hlt := v.isLt
        omega
      rw [hsum, Nat.mod_self]
    rw [hu, hv]

/-! ### 3. Coordinate isolation and universal three-element ring generation -/

private lemma single_zero_mul_mul_single_zero {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (a b : Fin (n + 1)) :
    Matrix.single (0 : Fin (n + 1)) a (1 : ZMod 2) * M *
        Matrix.single b (0 : Fin (n + 1)) (1 : ZMod 2) =
      Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (M a b) := by
  ext p q
  rw [Matrix.mul_apply]
  have hleft :
      ∀ k : Fin (n + 1),
        (Matrix.single (0 : Fin (n + 1)) a (1 : ZMod 2) * M) p k =
          if p = 0 then M a k else 0 := by
    intro k
    rw [Matrix.mul_apply]
    simp only [Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hp : p = 0
      · subst hp
        simp only [and_self, ↓reduceIte, one_mul]
      · have h0p : (0 : Fin (n + 1)) ≠ p := Ne.symm hp
        simp only [hp, h0p, false_and, ↓reduceIte, zero_mul]
    · intro x _ hx
      have hax : a ≠ x := hx.symm
      simp only [hax, and_false, ↓reduceIte, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ a))
  simp_rw [hleft]
  simp only [Matrix.single_apply]
  rw [Finset.sum_eq_single b]
  · by_cases hp : p = 0
    · subst hp
      by_cases hq : q = 0
      · subst hq
        simp only [and_self, ↓reduceIte, mul_one]
      · have h0q : (0 : Fin (n + 1)) ≠ q := Ne.symm hq
        simp only [h0q, and_false, ↓reduceIte, mul_zero]
    · have h0p : (0 : Fin (n + 1)) ≠ p := Ne.symm hp
      simp only [hp, h0p, false_and, ↓reduceIte, zero_mul]
  · intro k _ hk
    have hbk : b ≠ k := hk.symm
    simp only [hbk, false_and, ↓reduceIte, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ b))

private lemma zmod2_eq_indicator (x y : ZMod 2) :
    (if y = 1 then x else 1 + x) = if x = y then 1 else 0 := by
  fin_cases x
  · fin_cases y
    · decide
    · decide
  · fin_cases y
    · decide
    · decide

private lemma zmod2_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma constSingle_mem_closure {ι : Type*} {n : ℕ}
    {S : Set (ι → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))}
    (hshift : shiftMat ι (n + 1) ∈ Subring.closure S)
    (hunit : unitZeroMat ι (n + 1) ∈ Subring.closure S)
    (u v : Fin (n + 1)) :
    (fun _ : ι ↦ Matrix.single u v (1 : ZMod 2)) ∈ Subring.closure S := by
  rw [← shiftMat_pow_mul_unitZeroMat_mul_shiftMat_pow ι (n + 1) u v]
  exact mul_mem (mul_mem (pow_mem hshift _) hunit) (pow_mem hshift _)

private lemma foldl_bit_isolation {ι : Type*} {n : ℕ}
    {S : Set (ι → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))}
    {C : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hshift : shiftMat ι (n + 1) ∈ Subring.closure S)
    (hunit : unitZeroMat ι (n + 1) ∈ Subring.closure S)
    (hsep : sepMat C ∈ Subring.closure S)
    (i₀ : ι) :
    ∀ (L : List (Fin (n + 1) × Fin (n + 1)))
      (acc : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
      (P : ι → Prop) [DecidablePred P],
      acc ∈ Subring.closure S →
      (∀ i : ι, acc i = Matrix.single 0 0 (if P i then 1 else 0)) →
      let step := fun (m : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
        (p : Fin (n + 1) × Fin (n + 1)) ↦
        m * (if C i₀ p.1 p.2 = 1 then
              (fun _ ↦ Matrix.single 0 p.1 1) * sepMat C * (fun _ ↦ Matrix.single p.2 0 1)
            else
              (fun _ ↦ Matrix.single 0 0 1) +
                (fun _ ↦ Matrix.single 0 p.1 1) * sepMat C * (fun _ ↦ Matrix.single p.2 0 1))
      L.foldl step acc ∈ Subring.closure S ∧
        ∀ i : ι, (L.foldl step acc) i =
          Matrix.single 0 0 (if P i ∧ ∀ p ∈ L, C i p.1 p.2 = C i₀ p.1 p.2 then 1 else 0) := by
  intro L
  induction L with
  | nil =>
    intro acc P _ hacc hval
    refine ⟨hacc, fun i ↦ ?_⟩
    rw [List.foldl_nil, hval i]
    congr 2
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  | cons p L ih =>
    intro acc P _ hacc hval
    classical
    let e0a : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := fun _ ↦ Matrix.single 0 p.1 1
    let eb0 : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := fun _ ↦ Matrix.single p.2 0 1
    let e00 : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := fun _ ↦ Matrix.single 0 0 1
    have he0a : e0a ∈ Subring.closure S := constSingle_mem_closure hshift hunit 0 p.1
    have heb0 : eb0 ∈ Subring.closure S := constSingle_mem_closure hshift hunit p.2 0
    have he00 : e00 ∈ Subring.closure S := constSingle_mem_closure hshift hunit 0 0
    have hprod_mem : e0a * sepMat C * eb0 ∈ Subring.closure S :=
      mul_mem (mul_mem he0a hsep) heb0
    let fac : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
      if C i₀ p.1 p.2 = 1 then e0a * sepMat C * eb0 else e00 + e0a * sepMat C * eb0
    have hfac_mem : fac ∈ Subring.closure S := by
      dsimp only [fac]
      split_ifs
      · exact hprod_mem
      · exact add_mem he00 hprod_mem
    have hfac_val : ∀ i : ι,
        fac i = Matrix.single 0 0 (if C i p.1 p.2 = C i₀ p.1 p.2 then 1 else 0) := by
      intro i
      have hextract : (e0a * sepMat C * eb0) i = Matrix.single 0 0 (C i p.1 p.2) := by
        change Matrix.single (0 : Fin (n + 1)) p.1 (1 : ZMod 2) * C i *
          Matrix.single p.2 (0 : Fin (n + 1)) (1 : ZMod 2) =
          Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (C i p.1 p.2)
        exact single_zero_mul_mul_single_zero (C i) p.1 p.2
      have hind := zmod2_eq_indicator (C i p.1 p.2) (C i₀ p.1 p.2)
      dsimp only [fac]
      by_cases hbit : C i₀ p.1 p.2 = 1
      · simp only [hbit, ↓reduceIte] at hind ⊢
        rw [hextract]
        exact congrArg (Matrix.single 0 0) hind
      · simp only [hbit, ↓reduceIte] at hind ⊢
        change e00 i + (e0a * sepMat C * eb0) i = _
        rw [hextract]
        ext a b
        rw [Matrix.add_apply]
        simp only [e00, Matrix.single_apply]
        by_cases ha : a = 0
        · subst ha
          by_cases hb : b = 0
          · subst hb
            simp only [and_self, ↓reduceIte]
            exact hind
          · have h0b : (0 : Fin (n + 1)) ≠ b := Ne.symm hb
            simp only [h0b, and_false, ↓reduceIte, add_zero]
        · have h0a : (0 : Fin (n + 1)) ≠ a := Ne.symm ha
          simp only [h0a, false_and, ↓reduceIte, add_zero]
    let Q : ι → Prop := fun i ↦ P i ∧ C i p.1 p.2 = C i₀ p.1 p.2
    have hnext_mem : acc * fac ∈ Subring.closure S := mul_mem hacc hfac_mem
    have hnext_val : ∀ i : ι, (acc * fac) i = Matrix.single 0 0 (if Q i then 1 else 0) := by
      intro i
      change acc i * fac i = _
      rw [hval i, hfac_val i, Matrix.single_mul_single_same]
      congr 1
      dsimp only [Q]
      by_cases hP : P i
      · by_cases hCeq : C i p.1 p.2 = C i₀ p.1 p.2
        · simp only [hP, hCeq, and_self, ↓reduceIte, mul_one]
        · simp only [hP, hCeq, and_false, ↓reduceIte, mul_zero]
      · simp only [hP, false_and, ↓reduceIte, zero_mul]
    obtain ⟨hmem_end, hval_end⟩ := ih (acc * fac) Q hnext_mem hnext_val
    refine ⟨hmem_end, fun i ↦ ?_⟩
    rw [List.foldl_cons]
    convert hval_end i using 2
    dsimp only [Q]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

/-- **Universal three-element ring generation.** For any finite index type `ι`, any matrix size
`r : ℕ`, and any injective family `C : ι → Matrix (Fin r) (Fin r) (ZMod 2)`, the subring generated
by `{shiftMat ι r, unitZeroMat ι r, sepMat C}` is the entire product ring
`ι → Matrix (Fin r) (Fin r) (ZMod 2)`. -/
theorem subring_closure_three_generators_eq_top {ι : Type*} [Finite ι] {r : ℕ}
    {C : ι → Matrix (Fin r) (Fin r) (ZMod 2)} (hC : Function.Injective C) :
    Subring.closure {shiftMat ι r, unitZeroMat ι r, sepMat C} = ⊤ := by
  classical
  let _ := Fintype.ofFinite ι
  let S : Set (ι → Matrix (Fin r) (Fin r) (ZMod 2)) :=
    {shiftMat ι r, unitZeroMat ι r, sepMat C}
  rw [eq_top_iff]
  intro M _
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hzero : M = 0 := by
      ext i a
      exact Fin.elim0 a
    rw [hzero]
    exact zero_mem (Subring.closure S)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    have hshift : shiftMat ι (n + 1) ∈ Subring.closure S :=
      Subring.subset_closure (by simp only [S, Set.mem_insert_iff, true_or])
    have hunit : unitZeroMat ι (n + 1) ∈ Subring.closure S :=
      Subring.subset_closure (by simp only [S, Set.mem_insert_iff, true_or, or_true])
    have hsep : sepMat C ∈ Subring.closure S :=
      Subring.subset_closure (by simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, or_true])
    let pairs : List (Fin (n + 1) × Fin (n + 1)) :=
      (List.finRange (n + 1)).flatMap fun a ↦ (List.finRange (n + 1)).map fun b ↦ (a, b)
    have hpairs_mem : ∀ p : Fin (n + 1) × Fin (n + 1), p ∈ pairs := by
      intro p
      simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨p.1, p.2, Prod.ext rfl rfl⟩
    have hcoord_unit : ∀ (i₀ : ι) (u v : Fin (n + 1)),
        (fun i ↦ if i = i₀ then Matrix.single u v (1 : ZMod 2) else 0) ∈ Subring.closure S := by
      intro i₀ u v
      let e00 : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := fun _ ↦ Matrix.single 0 0 1
      have he00 : e00 ∈ Subring.closure S := constSingle_mem_closure hshift hunit 0 0
      obtain ⟨hiso_mem, hiso_val⟩ :=
        foldl_bit_isolation hshift hunit hsep i₀ pairs e00 (fun _ ↦ True) he00
          (fun _ ↦ rfl)
      let stepFn := fun (m : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
        (p : Fin (n + 1) × Fin (n + 1)) ↦
        m * (if C i₀ p.1 p.2 = 1 then
              (fun _ ↦ Matrix.single 0 p.1 1) * sepMat C * (fun _ ↦ Matrix.single p.2 0 1)
            else
              (fun _ ↦ Matrix.single 0 0 1) +
                (fun _ ↦ Matrix.single 0 p.1 1) * sepMat C * (fun _ ↦ Matrix.single p.2 0 1))
      let iso := pairs.foldl stepFn e00
      have hiso_eq : ∀ i : ι,
          iso i = if i = i₀ then Matrix.single 0 0 (1 : ZMod 2) else 0 := by
        intro i
        have hall_iff : (∀ p ∈ pairs, C i p.1 p.2 = C i₀ p.1 p.2) ↔ i = i₀ := by
          constructor
          · intro hall
            apply hC
            ext a b
            exact hall (a, b) (hpairs_mem (a, b))
          · rintro rfl _ _
            rfl
        have hvi : iso i =
            Matrix.single 0 0 (if True ∧ ∀ p ∈ pairs, C i p.1 p.2 = C i₀ p.1 p.2 then 1 else 0) :=
          hiso_val i
        rw [hvi]
        simp only [true_and, hall_iff]
        split_ifs
        · rfl
        · ext a b
          rw [Matrix.single_apply, Matrix.zero_apply, ite_self]
      let eu0 : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := fun _ ↦ Matrix.single u 0 1
      let e0v : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := fun _ ↦ Matrix.single 0 v 1
      have heu0 : eu0 ∈ Subring.closure S := constSingle_mem_closure hshift hunit u 0
      have he0v : e0v ∈ Subring.closure S := constSingle_mem_closure hshift hunit 0 v
      have hprod_mem : eu0 * iso * e0v ∈ Subring.closure S :=
        mul_mem (mul_mem heu0 hiso_mem) he0v
      have hprod_eq :
          (fun i ↦ if i = i₀ then Matrix.single u v (1 : ZMod 2) else 0) = eu0 * iso * e0v := by
        ext i a b
        change (if i = i₀ then Matrix.single u v (1 : ZMod 2) else 0) a b =
          (eu0 i * iso i * e0v i) a b
        rw [hiso_eq i]
        split_ifs with hi
        · simp only [eu0, e0v, Matrix.single_mul_single_same, mul_one]
        · simp only [mul_zero, zero_mul]
      rw [hprod_eq]
      exact hprod_mem
    have hM_eq :
        M = ∑ i₀ : ι, ∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
          if M i₀ u v = 1 then
            (fun i ↦ if i = i₀ then Matrix.single u v (1 : ZMod 2) else 0)
          else 0 := by
      ext i a b
      simp only [Finset.sum_apply, Matrix.sum_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · rcases zmod2_zero_or_one (M i a b) with h0 | h1
            · rw [h0]
              simp only [zero_ne_one, ↓reduceIte, Pi.zero_apply]
              rw [Matrix.zero_apply]
            · rw [h1]
              simp only [↓reduceIte, Matrix.single_apply, and_self]
          · intro v _ hv
            split_ifs
            · simp only [↓reduceIte, Matrix.single_apply, hv, and_false]
            · rw [Pi.zero_apply, Matrix.zero_apply]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ b))
        · intro u _ hu
          rw [Finset.sum_eq_zero]
          intro v _
          split_ifs
          · simp only [↓reduceIte, Matrix.single_apply, hu, false_and]
          · rw [Pi.zero_apply, Matrix.zero_apply]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ a))
      · intro i₀ _ hi₀
        rw [Finset.sum_eq_zero]
        intro u _
        rw [Finset.sum_eq_zero]
        intro v _
        split_ifs
        · have hii₀ : i ≠ i₀ := hi₀.symm
          simp only [hii₀, ↓reduceIte]
          rw [Matrix.zero_apply]
        · rw [Pi.zero_apply, Matrix.zero_apply]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ i))
    rw [hM_eq]
    refine Subring.sum_mem _ fun i₀ _ ↦ Subring.sum_mem _ fun u _ ↦ Subring.sum_mem _ fun v _ ↦ ?_
    split_ifs
    · exact hcoord_unit i₀ u v
    · exact zero_mem _

/-- **Universal generating-set closure with `1` adjoined.** Adjoining `1` to
`{shiftMat ι r, unitZeroMat ι r, sepMat C}` generates the full product ring
`ι → Matrix (Fin r) (Fin r) (ZMod 2)` whenever `C` is injective. -/
theorem subring_closure_shiftMat_unitZeroMat_sepMat {ι : Type*} [Finite ι] {r : ℕ}
    {C : ι → Matrix (Fin r) (Fin r) (ZMod 2)} (hC : Function.Injective C) :
    Subring.closure {1, shiftMat ι r, unitZeroMat ι r, sepMat C} = ⊤ := by
  rw [eq_top_iff, ← subring_closure_three_generators_eq_top hC]
  apply Subring.closure_mono
  intro x hx
  exact Set.mem_insert_of_mem 1 hx

/-! ### 4. Sharpness of injectivity and factor-count capacity `2 ^ (r ^ 2)` -/

/-- **Injectivity characterization (`1 ≤ r`).** When `1 ≤ r`, the elements
`{1, shiftMat ι r, unitZeroMat ι r, sepMat C}` generate `ι → Matrix (Fin r) (Fin r) (ZMod 2)` as a
subring if and only if `C` is injective. -/
theorem subring_closure_shiftMat_unitZeroMat_sepMat_eq_top_iff {ι : Type*} [Finite ι] {r : ℕ}
    (hr : 1 ≤ r) {C : ι → Matrix (Fin r) (Fin r) (ZMod 2)} :
    Subring.closure {1, shiftMat ι r, unitZeroMat ι r, sepMat C} = ⊤ ↔
      Function.Injective C := by
  constructor
  · intro htop i₁ i₂ hCeq
    by_contra hne
    classical
    let K : Subring (ι → Matrix (Fin r) (Fin r) (ZMod 2)) :=
      { carrier := {f | f i₁ = f i₂}
        mul_mem' := fun {a b} ha hb ↦ by
          change a i₁ * b i₁ = a i₂ * b i₂
          rw [ha, hb]
        one_mem' := rfl
        add_mem' := fun {a b} ha hb ↦ by
          change a i₁ + b i₁ = a i₂ + b i₂
          rw [ha, hb]
        zero_mem' := rfl
        neg_mem' := fun {a} ha ↦ by
          change -a i₁ = -a i₂
          rw [ha] }
    have hle : Subring.closure {1, shiftMat ι r, unitZeroMat ι r, sepMat C} ≤ K := by
      rw [Subring.closure_le]
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · exact hCeq
    let f : ι → Matrix (Fin r) (Fin r) (ZMod 2) := fun i ↦ if i = i₁ then 1 else 0
    have hf_top : f ∈ Subring.closure {1, shiftMat ι r, unitZeroMat ι r, sepMat C} := by
      rw [htop]
      trivial
    have hf_mem : f ∈ K := hle hf_top
    have h21 : i₂ ≠ i₁ := Ne.symm hne
    have h10 : (1 : Matrix (Fin r) (Fin r) (ZMod 2)) = 0 := by
      have hfeq : f i₁ = f i₂ := hf_mem
      simp only [f, ↓reduceIte, h21] at hfeq
      exact hfeq
    let z : Fin r := ⟨0, hr⟩
    have hval : (1 : Matrix (Fin r) (Fin r) (ZMod 2)) z z =
        (0 : Matrix (Fin r) (Fin r) (ZMod 2)) z z :=
      congrArg (fun M : Matrix (Fin r) (Fin r) (ZMod 2) ↦ M z z) h10
    rw [Matrix.one_apply_eq, Matrix.zero_apply] at hval
    exact one_ne_zero hval
  · exact subring_closure_shiftMat_unitZeroMat_sepMat

/-- **Factor-capacity criterion (`Fintype.card ι ≤ 2 ^ (r ^ 2)`).** For `1 ≤ r` and any finite
index type `ι`, there exists a family `C : ι → Matrix (Fin r) (Fin r) (ZMod 2)` such that
`{1, shiftMat ι r, unitZeroMat ι r, sepMat C}` generates `ι → Matrix (Fin r) (Fin r) (ZMod 2)` if
and only if `Fintype.card ι ≤ 2 ^ (r ^ 2)`. -/
theorem exists_sepMat_subring_closure_eq_top_iff {ι : Type*} [Fintype ι] {r : ℕ} (hr : 1 ≤ r) :
    (∃ C : ι → Matrix (Fin r) (Fin r) (ZMod 2),
      Subring.closure {1, shiftMat ι r, unitZeroMat ι r, sepMat C} = ⊤) ↔
      Fintype.card ι ≤ 2 ^ (r ^ 2) := by
  have hcard_mat : Fintype.card (Matrix (Fin r) (Fin r) (ZMod 2)) = 2 ^ (r ^ 2) := by
    rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, ← pow_mul, ← sq]
  constructor
  · rintro ⟨C, htop⟩
    have hinj := (subring_closure_shiftMat_unitZeroMat_sepMat_eq_top_iff hr).mp htop
    rw [← hcard_mat]
    exact Fintype.card_le_of_injective C hinj
  · intro hle
    rw [← hcard_mat] at hle
    obtain ⟨e⟩ := Function.Embedding.nonempty_iff_card_le.mpr hle
    exact ⟨e, subring_closure_shiftMat_unitZeroMat_sepMat e.injective⟩

/-! ### 5. Square-zero rank splitting and three-involution factorization in `GL(r, 𝔽₂)` -/

private lemma zmod2_add_self_mod {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] (x : A) :
    x + x = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  calc
    x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [h11, zero_smul]

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

/-- **Orthogonal rank-split factorization of square-zero matrices over `ZMod 2`.** Every matrix
`M : Matrix (Fin r) (Fin r) (ZMod 2)` satisfying `M * M = 0` factors as `M = A * B` for matrices
`A, B` satisfying `B * A = 0`. -/
theorem exists_mul_eq_and_mul_eq_zero_of_mul_self_eq_zero {r : ℕ}
    {M : Matrix (Fin r) (Fin r) (ZMod 2)} (hM : M * M = 0) :
    ∃ A B : Matrix (Fin r) (Fin r) (ZMod 2), A * B = M ∧ B * A = 0 := by
  let W := LinearMap.range M.mulVecLin
  let s := Module.finrank (ZMod 2) W
  have hs : s ≤ r := by
    have h1 : s ≤ Module.finrank (ZMod 2) (Fin r → ZMod 2) := Submodule.finrank_le W
    simpa only [Module.finrank_fin_fun] using h1
  let b : Module.Basis (Fin s) (ZMod 2) W := Module.finBasis (ZMod 2) W
  let A : Matrix (Fin r) (Fin r) (ZMod 2) :=
    Matrix.of fun u v ↦ if hv : (v : ℕ) < s then (b ⟨v, hv⟩ : Fin r → ZMod 2) u else 0
  let φ : Fin s → (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    fun k ↦ (FunLike.evalLinearMap (ZMod 2) _ k).comp
      (b.repr.toLinearMap.comp M.mulVecLin.rangeRestrict)
  let B : Matrix (Fin r) (Fin r) (ZMod 2) :=
    Matrix.of fun v w ↦ if hv : (v : ℕ) < s then φ ⟨v, hv⟩ (Pi.single w 1) else 0
  refine ⟨A, B, ?_, ?_⟩
  · ext u w
    rw [Matrix.mul_apply]
    have hsplit :
        (∑ v : Fin r, A u v * B v w) =
          ∑ k : Fin s, (b k : Fin r → ZMod 2) u * φ k (Pi.single w 1) := by
      let emb : Fin s ↪ Fin r := ⟨Fin.castLE hs, Fin.castLE_injective hs⟩
      have hsub :
          (∑ v ∈ Finset.univ.map emb, A u v * B v w) = ∑ v : Fin r, A u v * B v w := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ hv_not
        have hge : ¬ ((v : ℕ) < s) := by
          intro hlt
          apply hv_not
          rw [Finset.mem_map]
          exact ⟨⟨v, hlt⟩, Finset.mem_univ _, rfl⟩
        simp only [A, of_apply, hge, ↓reduceDIte, zero_mul]
      rw [← hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hklt : ((emb k : Fin r) : ℕ) < s := k.isLt
      simp only [A, B, of_apply, hklt, ↓reduceDIte]
      rfl
    rw [hsplit]
    have hsum_repr :
        (∑ k : Fin s, b.repr (M.mulVecLin.rangeRestrict (Pi.single w 1)) k • b k : W) =
          M.mulVecLin.rangeRestrict (Pi.single w 1) :=
      b.sum_repr _
    have hval := congrFun (congrArg Subtype.val hsum_repr) u
    rw [Submodule.coe_sum, Finset.sum_apply] at hval
    have hcol : M.mulVec (Pi.single w 1) u = M u w := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single w]
      · simp only [Pi.single_eq_same, mul_one]
      · intro x _ hx
        simp only [Pi.single_eq_of_ne hx, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ w))
    have hval_rhs :
        ((M.mulVecLin.rangeRestrict (Pi.single w 1) : W) : Fin r → ZMod 2) u =
          M.mulVec (Pi.single w 1) u :=
      rfl
    rw [hval_rhs] at hval
    rw [← hcol, ← hval]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (b k : Fin r → ZMod 2) u * φ k (Pi.single w 1) =
      b.repr (M.mulVecLin.rangeRestrict (Pi.single w 1)) k * (b k : Fin r → ZMod 2) u
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
      mul_comm]
  · have hMA : ∀ q : Fin r, M.mulVec (fun w ↦ A w q) = 0 := by
      intro q
      by_cases hq : (q : ℕ) < s
      · have hcol : (fun w ↦ A w q) = (b ⟨q, hq⟩ : Fin r → ZMod 2) := by
          ext w
          simp only [A, of_apply, hq, ↓reduceDIte]
        rw [hcol]
        obtain ⟨x, hx⟩ := (b ⟨q, hq⟩).property
        change M.mulVec (b ⟨q, hq⟩ : Fin r → ZMod 2) = 0
        rw [← hx, mulVecLin_apply, Matrix.mulVec_mulVec, hM, Matrix.zero_mulVec]
      · have hcol : (fun w ↦ A w q) = 0 := by
          ext w
          simp only [A, of_apply, hq, ↓reduceDIte, Pi.zero_apply]
        rw [hcol, Matrix.mulVec_zero]
    ext v q
    rw [Matrix.mul_apply, Matrix.zero_apply]
    by_cases hv : (v : ℕ) < s
    · have hlin :
          (∑ w : Fin r, B v w * A w q) = φ ⟨v, hv⟩ (fun w ↦ A w q) := by
        have hvec : (fun w ↦ A w q) = ∑ w : Fin r, A w q • Pi.single w (1 : ZMod 2) := by
          ext x
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single x]
          · simp only [Pi.single_eq_same, mul_one]
          · intro w _ hwx
            have hxw : x ≠ w := Ne.symm hwx
            simp only [Pi.single_eq_of_ne hxw, mul_zero]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ x))
        conv_rhs => rw [hvec]
        rw [map_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
        simp only [B, of_apply, hv, ↓reduceDIte]
      rw [hlin]
      have hrr0 : M.mulVecLin.rangeRestrict (fun w ↦ A w q) = 0 := by
        apply Subtype.ext
        exact hMA q
      simp only [φ, LinearMap.comp_apply, hrr0, map_zero]
    · apply Finset.sum_eq_zero
      intro w _
      simp only [B, of_apply, hv, ↓reduceDIte, zero_mul]

private lemma adjoinRoot_three_involutions (q : Polynomial (ZMod 2)) (hq : q ≠ 0)
    (hinj : Function.Injective (fun x : AdjoinRoot q ↦ AdjoinRoot.root q * x)) :
    ∃ R₁ R₂ T : AdjoinRoot q →ₗ[ZMod 2] AdjoinRoot q,
      R₁ ∘ₗ R₁ = LinearMap.id ∧
      R₂ ∘ₗ R₂ = LinearMap.id ∧
      T ∘ₗ T = LinearMap.id ∧
      ∀ x : AdjoinRoot q, R₁ (R₂ (T x)) = AdjoinRoot.root q * x := by
  let pb := AdjoinRoot.powerBasis hq
  let b := pb.basis
  rcases Nat.eq_zero_or_pos pb.dim with hd0 | hdpos
  · have hsub : Subsingleton (AdjoinRoot q) :=
      ⟨fun x y ↦ b.ext_elem fun i ↦ Fin.elim0 (hd0 ▸ i)⟩
    exact ⟨LinearMap.id, LinearMap.id, LinearMap.id, rfl, rfl, rfl,
      fun _ ↦ Subsingleton.elim _ _⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdpos)
    have hq_deg : q.natDegree = m + 1 := by
      rw [← AdjoinRoot.powerBasis_dim hq]
      exact hm
    have hq_monic : q.Monic :=
      zmod2_eq_one_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq)
    have hq0 : q.coeff 0 = 1 := by
      by_cases h0 : q.coeff 0 = 0
      · obtain ⟨g, hg⟩ := Polynomial.X_dvd_iff.mpr h0
        have hg_ne : g ≠ 0 := fun hg0 ↦ hq (by rw [hg, hg0, mul_zero])
        have hmul0 : AdjoinRoot.root q * AdjoinRoot.mk q g = AdjoinRoot.root q * 0 := by
          rw [mul_zero, ← AdjoinRoot.mk_X, ← map_mul, ← hg, AdjoinRoot.mk_self]
        have hmk0 : AdjoinRoot.mk q g = 0 := hinj hmul0
        have hdvd : q ∣ g := AdjoinRoot.mk_eq_zero.mp hmk0
        have hle := Polynomial.natDegree_le_of_dvd hdvd hg_ne
        have hdeg_mul : q.natDegree = 1 + g.natDegree := by
          rw [hg, Polynomial.natDegree_mul Polynomial.X_ne_zero hg_ne, Polynomial.natDegree_X]
        omega
      · exact zmod2_eq_one_of_ne_zero h0
    let e : Fin (m + 1) ≃ Fin pb.dim := finCongr hm.symm
    let bm : Module.Basis (Fin (m + 1)) (ZMod 2) (AdjoinRoot q) := b.reindex e.symm
    have hbm_pow : ∀ k : Fin (m + 1), bm k = AdjoinRoot.root q ^ (k : ℕ) := by
      intro k
      simp only [bm, Module.Basis.reindex_apply, Equiv.symm_symm]
      rw [pb.basis_eq_pow (e k), AdjoinRoot.powerBasis_gen]
      rfl
    let ρ₁ : Fin (m + 1) → Fin (m + 1) := fun k ↦ ⟨m - (k : ℕ), by omega⟩
    let ρ₂ : Fin (m + 1) → Fin (m + 1) :=
      fun k ↦ if hk : (k : ℕ) = m then k else ⟨m - 1 - (k : ℕ), by omega⟩
    have hρ₁ : ∀ k, ρ₁ (ρ₁ k) = k := by
      intro k
      ext
      dsimp only [ρ₁]
      omega
    have hρ₂ : ∀ k, ρ₂ (ρ₂ k) = k := by
      intro k
      by_cases hk : (k : ℕ) = m
      · have h1 : ρ₂ k = k := by simp only [ρ₂, hk, ↓reduceDIte]
        rw [h1, h1]
      · have h1 : ρ₂ k = ⟨m - 1 - (k : ℕ), by omega⟩ := by simp only [ρ₂, hk, ↓reduceDIte]
        rw [h1]
        have hne : ¬ (((⟨m - 1 - (k : ℕ), by omega⟩ : Fin (m + 1)) : ℕ) = m) := by
          dsimp only
          omega
        have h2 : ρ₂ ⟨m - 1 - (k : ℕ), by omega⟩ =
            ⟨m - 1 - (m - 1 - (k : ℕ)), by omega⟩ := by simp only [ρ₂, hne, ↓reduceDIte]
        rw [h2]
        ext
        dsimp only
        have hlt := k.isLt
        omega
    let R₁ : AdjoinRoot q →ₗ[ZMod 2] AdjoinRoot q := bm.constr (ZMod 2) fun k ↦ bm (ρ₁ k)
    let R₂ : AdjoinRoot q →ₗ[ZMod 2] AdjoinRoot q := bm.constr (ZMod 2) fun k ↦ bm (ρ₂ k)
    let u : AdjoinRoot q := ∑ j : Fin m, q.coeff ((j : ℕ) + 1) • bm ⟨(j : ℕ), by omega⟩
    let T : AdjoinRoot q →ₗ[ZMod 2] AdjoinRoot q :=
      bm.constr (ZMod 2) fun k ↦ if k = Fin.last m then bm k + u else bm k
    have hR₁_sq : R₁ ∘ₗ R₁ = LinearMap.id :=
      bm.ext fun k ↦ by
        simp only [LinearMap.comp_apply, R₁, Module.Basis.constr_basis, hρ₁, LinearMap.id_apply]
    have hR₂_sq : R₂ ∘ₗ R₂ = LinearMap.id :=
      bm.ext fun k ↦ by
        simp only [LinearMap.comp_apply, R₂, Module.Basis.constr_basis, hρ₂, LinearMap.id_apply]
    have hTu : T u = u := by
      simp only [u, map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (q.coeff ((j : ℕ) + 1) • ·) ?_
      have hj : (⟨(j : ℕ), by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only [Fin.val_last] at hv
        omega
      simp only [T, Module.Basis.constr_basis, hj, ↓reduceIte]
    have hT_sq : T ∘ₗ T = LinearMap.id := by
      refine bm.ext fun k ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      have hTk : T (bm k) = if k = Fin.last m then bm k + u else bm k :=
        bm.constr_basis (ZMod 2) _ k
      rw [hTk]
      by_cases hk : k = Fin.last m
      · subst hk
        simp only [↓reduceIte, map_add]
        have hTlast : T (bm (Fin.last m)) = bm (Fin.last m) + u := by
          simpa only [↓reduceIte] using bm.constr_basis (ZMod 2)
            (fun x ↦ if x = Fin.last m then bm x + u else bm x) (Fin.last m)
        rw [hTlast, hTu, add_assoc, zmod2_add_self_mod, add_zero]
      · simp only [hk, ↓reduceIte]
        simpa only [hk, ↓reduceIte] using hTk
    refine ⟨R₁, R₂, T, hR₁_sq, hR₂_sq, hT_sq, ?_⟩
    let lmulRoot : AdjoinRoot q →ₗ[ZMod 2] AdjoinRoot q :=
      { toFun := fun x ↦ AdjoinRoot.root q * x
        map_add' := fun x y ↦ mul_add _ x y
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, Algebra.smul_def]
          ring }
    have hmul_eq : R₁ ∘ₗ (R₂ ∘ₗ T) = lmulRoot := by
      refine bm.ext fun k ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      change R₁ (R₂ (T (bm k))) = AdjoinRoot.root q * bm k
      by_cases hk : k = Fin.last m
      · subst hk
        have hTlast : T (bm (Fin.last m)) = bm (Fin.last m) + u := by
          simpa only [↓reduceIte] using bm.constr_basis (ZMod 2)
            (fun x ↦ if x = Fin.last m then bm x + u else bm x) (Fin.last m)
        rw [hTlast, map_add, map_add]
        simp only [u, map_sum, map_smul]
        have hm0 : R₁ (R₂ (bm (Fin.last m))) = q.coeff 0 • bm 0 := by
          simp only [R₂, R₁, Module.Basis.constr_basis, ρ₂, Fin.val_last, ↓reduceDIte, ρ₁,
            Nat.sub_self, hq0, one_smul]
          rfl
        have hshift_j : ∀ j : Fin m,
            R₁ (R₂ (bm ⟨(j : ℕ), by omega⟩)) = bm ⟨(j : ℕ) + 1, by omega⟩ := by
          intro j
          have hj : ¬ (((⟨(j : ℕ), by omega⟩ : Fin (m + 1)) : ℕ) = m) := by
            dsimp only
            omega
          simp only [R₂, R₁, Module.Basis.constr_basis, ρ₂, hj, ↓reduceDIte, ρ₁]
          congr 1
          ext
          dsimp only
          omega
        rw [hm0]
        simp_rw [hshift_j]
        have hsum_succ :
            q.coeff 0 • bm 0 +
                ∑ j : Fin m, q.coeff ((j : ℕ) + 1) • bm ⟨(j : ℕ) + 1, by omega⟩ =
              ∑ t : Fin (m + 1), q.coeff (t : ℕ) • bm t := by
          rw [Fin.sum_univ_succ]
          rfl
        rw [hsum_succ]
        have haeval :
            Polynomial.aeval (AdjoinRoot.root q)
              (∑ x ∈ Finset.range (m + 2), Polynomial.monomial x (q.coeff x)) = 0 := by
          rw [← Polynomial.as_sum_range' q (m + 2) (by omega)]
          exact (AdjoinRoot.aeval_eq q).trans AdjoinRoot.mk_self
        simp only [map_sum, Polynomial.aeval_monomial, Algebra.smul_def] at haeval ⊢
        rw [Finset.sum_range] at haeval
        have hsplit :
            (∑ i : Fin (m + 2),
                (algebraMap (ZMod 2) (AdjoinRoot q)) (q.coeff ↑i) *
                  AdjoinRoot.root q ^ (i : ℕ)) =
              (∑ t : Fin (m + 1),
                  (algebraMap (ZMod 2) (AdjoinRoot q)) (q.coeff ↑t) *
                    AdjoinRoot.root q ^ (t : ℕ)) +
                (algebraMap (ZMod 2) (AdjoinRoot q)) (q.coeff (m + 1)) *
                  AdjoinRoot.root q ^ (m + 1) :=
          Fin.sum_univ_castSucc _
        rw [hsplit] at haeval
        have hcoeff_top : q.coeff (m + 1) = 1 := by
          rw [← hq_deg]
          exact hq_monic
        rw [hcoeff_top, map_one, one_mul] at haeval
        have hroot_pow :
            AdjoinRoot.root q ^ (m + 1) =
              ∑ t : Fin (m + 1),
                (algebraMap (ZMod 2) (AdjoinRoot q)) (q.coeff ↑t) *
                  AdjoinRoot.root q ^ (t : ℕ) := by
          have hadd :
              (∑ t : Fin (m + 1),
                  (algebraMap (ZMod 2) (AdjoinRoot q)) (q.coeff ↑t) *
                    AdjoinRoot.root q ^ (t : ℕ)) +
                AdjoinRoot.root q ^ (m + 1) + AdjoinRoot.root q ^ (m + 1) =
              0 + AdjoinRoot.root q ^ (m + 1) :=
            congrArg (· + AdjoinRoot.root q ^ (m + 1)) haeval
          rw [add_assoc, zmod2_add_self_mod, add_zero, zero_add] at hadd
          exact hadd.symm
        rw [hbm_pow (Fin.last m), Fin.val_last, ← pow_succ', hroot_pow]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hbm_pow t]
      · have hne_m : (k : ℕ) ≠ m := fun h ↦ hk (Fin.ext h)
        have hlt : (k : ℕ) < m := by
          have := k.isLt
          omega
        have hTk : T (bm k) = bm k := by
          simpa only [hk, ↓reduceIte] using bm.constr_basis (ZMod 2)
            (fun x ↦ if x = Fin.last m then bm x + u else bm x) k
        rw [hTk]
        simp only [R₂, R₁, Module.Basis.constr_basis, ρ₂, hne_m, ↓reduceDIte, ρ₁]
        have hidx :
            (⟨m - (m - 1 - (k : ℕ)), by omega⟩ : Fin (m + 1)) = ⟨(k : ℕ) + 1, by omega⟩ := by
          ext
          dsimp only
          omega
        rw [hidx, hbm_pow, hbm_pow]
        dsimp only
        rw [pow_succ']
    intro x
    exact congrFun (congrArg DFunLike.coe hmul_eq) x

private lemma directSum_lmap_sq_id {ι_p : Type*}
    {M : ι_p → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module (ZMod 2) (M i)]
    (F : ∀ i, M i →ₗ[ZMod 2] M i) (hF : ∀ i, F i ∘ₗ F i = LinearMap.id) :
    DirectSum.lmap F ∘ₗ DirectSum.lmap F = LinearMap.id := by
  classical
  apply LinearMap.ext
  intro y
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  refine DirectSum.induction_on y ?_ ?_ ?_
  · rw [map_zero, map_zero]
  · intro i x
    rw [← DirectSum.lof_eq_of (ZMod 2), DirectSum.lmap_lof, DirectSum.lmap_lof]
    have hi := congrFun (congrArg DFunLike.coe (hF i)) x
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hi
    rw [hi]
  · intro y₁ y₂ hy₁ hy₂
    rw [map_add, map_add, hy₁, hy₂]

/-- **Three-involution factorization in `GL(Fin r, ZMod 2)`.** Every invertible `r × r` matrix `Z`
over `ZMod 2` is a product `J₁ * J₂ * J₃` of three involutions (`J_k * J_k = 1`). -/
theorem exists_three_involutions_mul_eq {r : ℕ} {Z : Matrix (Fin r) (Fin r) (ZMod 2)}
    (hZ : IsUnit Z) :
    ∃ J₁ J₂ J₃ : Matrix (Fin r) (Fin r) (ZMod 2),
      J₁ * J₁ = 1 ∧ J₂ * J₂ = 1 ∧ J₃ * J₃ = 1 ∧ Z = J₁ * J₂ * J₃ := by
  let φ := Z.mulVecLin
  have hφ_inj : Function.Injective φ := by
    obtain ⟨u, hu⟩ := hZ
    intro x y hxy
    have hmul : (↑u⁻¹ : Matrix (Fin r) (Fin r) (ZMod 2)).mulVec (Z.mulVec x) =
        (↑u⁻¹ : Matrix (Fin r) (Fin r) (ZMod 2)).mulVec (Z.mulVec y) :=
      congrArg (fun v ↦ (↑u⁻¹ : Matrix (Fin r) (Fin r) (ZMod 2)).mulVec v) hxy
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hu, Units.inv_mul,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
    exact hmul
  let N := Module.AEval' φ
  have hfin_N : Finite N := Finite.of_equiv (Fin r → ZMod 2) (Module.AEval'.of φ).toEquiv
  let ftypeN : Fintype N := Fintype.ofFinite N
  have hspan_top : Submodule.span (Polynomial (ZMod 2)) (ftypeN.elems : Set N) = ⊤ := by
    ext x
    simp only [Submodule.mem_top, iff_true]
    exact Submodule.subset_span (ftypeN.complete x)
  have hmod_fin : Module.Finite (Polynomial (ZMod 2)) N := ⟨⟨ftypeN.elems, hspan_top⟩⟩
  have htors : Module.IsTorsion (Polynomial (ZMod 2)) N := by
    intro x
    obtain ⟨i, j, hij, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite
        (fun k : ℕ ↦ (Polynomial.X ^ k : Polynomial (ZMod 2)) • x)
    have hsub : (Polynomial.X ^ i - Polynomial.X ^ j : Polynomial (ZMod 2)) • x = 0 := by
      rw [sub_smul, heq, sub_self]
    have hne : (Polynomial.X ^ i - Polynomial.X ^ j : Polynomial (ZMod 2)) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff i) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, hij,
        Polynomial.coeff_zero, sub_zero] at hc
      exact one_ne_zero hc
    exact ⟨⟨Polynomial.X ^ i - Polynomial.X ^ j, mem_nonZeroDivisors_of_ne_zero hne⟩, hsub⟩
  obtain ⟨ι_p, _, p, hp_irr, e_p, ⟨ψ⟩⟩ := Module.equiv_directSum_of_isTorsion htors
  classical
  let q : ι_p → Polynomial (ZMod 2) := fun i ↦ p i ^ e_p i
  let Q : ι_p → Type := fun i ↦ Polynomial (ZMod 2) ⧸ (Polynomial (ZMod 2) ∙ q i)
  let qEquiv : ∀ i : ι_p, Q i ≃ₗ[ZMod 2] AdjoinRoot (q i) := fun i ↦
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hq_ne : ∀ i : ι_p, q i ≠ 0 := fun i ↦ pow_ne_zero (e_p i) (hp_irr i).ne_zero
  have hX_smul_qEquiv : ∀ (i : ι_p) (x : Q i),
      qEquiv i ((Polynomial.X : Polynomial (ZMod 2)) • x) =
        AdjoinRoot.root (q i) * qEquiv i x := by
    intro i x
    induction x using Submodule.Quotient.induction_on with
    | H f =>
      change AdjoinRoot.mk (q i) (Polynomial.X * f) =
        AdjoinRoot.root (q i) * AdjoinRoot.mk (q i) f
      rw [map_mul, AdjoinRoot.mk_X]
  have hmulX_inj : ∀ i : ι_p,
      Function.Injective (fun x : AdjoinRoot (q i) ↦ AdjoinRoot.root (q i) * x) := by
    intro i x y hxy
    let lof_i := DirectSum.lof (Polynomial (ZMod 2)) ι_p Q i
    have hsmul_eq : (Polynomial.X : Polynomial (ZMod 2)) • lof_i ((qEquiv i).symm x) =
        (Polynomial.X : Polynomial (ZMod 2)) • lof_i ((qEquiv i).symm y) := by
      rw [← lof_i.map_smul, ← lof_i.map_smul]
      refine congrArg lof_i ?_
      apply (qEquiv i).injective
      rw [hX_smul_qEquiv, hX_smul_qEquiv, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
      exact hxy
    have hψ_eq : (Polynomial.X : Polynomial (ZMod 2)) • ψ.symm (lof_i ((qEquiv i).symm x)) =
        (Polynomial.X : Polynomial (ZMod 2)) • ψ.symm (lof_i ((qEquiv i).symm y)) := by
      rw [← ψ.symm.map_smul, ← ψ.symm.map_smul, hsmul_eq]
    have hφ_eq : φ ((Module.AEval'.of φ).symm (ψ.symm (lof_i ((qEquiv i).symm x)))) =
        φ ((Module.AEval'.of φ).symm (ψ.symm (lof_i ((qEquiv i).symm y)))) := by
      apply (Module.AEval'.of φ).injective
      rw [← Module.AEval'.X_smul_of, ← Module.AEval'.X_smul_of,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hψ_eq]
    have hin_eq := hφ_inj hφ_eq
    have hlof_eq : lof_i ((qEquiv i).symm x) = lof_i ((qEquiv i).symm y) :=
      ψ.symm.injective ((Module.AEval'.of φ).symm.injective hin_eq)
    have hcomp := congrArg (DirectSum.component (Polynomial (ZMod 2)) ι_p Q i) hlof_eq
    simp only [lof_i, DirectSum.component.lof_self] at hcomp
    exact (qEquiv i).symm.injective hcomp
  choose R₁ R₂ T hR₁ hR₂ hT hmul using fun i ↦
    adjoinRoot_three_involutions (q i) (hq_ne i) (hmulX_inj i)
  let ψQ : (Fin r → ZMod 2) ≃ₗ[ZMod 2] DirectSum ι_p Q :=
    (Module.AEval'.of φ).trans (ψ.restrictScalars (ZMod 2))
  let R₁' : ∀ i, Q i →ₗ[ZMod 2] Q i := fun i ↦
    (qEquiv i).symm.toLinearMap ∘ₗ R₁ i ∘ₗ (qEquiv i).toLinearMap
  let R₂' : ∀ i, Q i →ₗ[ZMod 2] Q i := fun i ↦
    (qEquiv i).symm.toLinearMap ∘ₗ R₂ i ∘ₗ (qEquiv i).toLinearMap
  let T' : ∀ i, Q i →ₗ[ZMod 2] Q i := fun i ↦
    (qEquiv i).symm.toLinearMap ∘ₗ T i ∘ₗ (qEquiv i).toLinearMap
  let D₁ : DirectSum ι_p Q →ₗ[ZMod 2] DirectSum ι_p Q := DirectSum.lmap R₁'
  let D₂ : DirectSum ι_p Q →ₗ[ZMod 2] DirectSum ι_p Q := DirectSum.lmap R₂'
  let D₃ : DirectSum ι_p Q →ₗ[ZMod 2] DirectSum ι_p Q := DirectSum.lmap T'
  have hR₁'_sq : ∀ i, R₁' i ∘ₗ R₁' i = LinearMap.id := fun i ↦ by
    apply LinearMap.ext
    intro x
    simp only [R₁', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearMap.id_apply]
    have hi := congrFun (congrArg DFunLike.coe (hR₁ i)) ((qEquiv i) x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hi
    rw [hi, LinearEquiv.symm_apply_apply]
  have hR₂'_sq : ∀ i, R₂' i ∘ₗ R₂' i = LinearMap.id := fun i ↦ by
    apply LinearMap.ext
    intro x
    simp only [R₂', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearMap.id_apply]
    have hi := congrFun (congrArg DFunLike.coe (hR₂ i)) ((qEquiv i) x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hi
    rw [hi, LinearEquiv.symm_apply_apply]
  have hT'_sq : ∀ i, T' i ∘ₗ T' i = LinearMap.id := fun i ↦ by
    apply LinearMap.ext
    intro x
    simp only [T', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearMap.id_apply]
    have hi := congrFun (congrArg DFunLike.coe (hT i)) ((qEquiv i) x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hi
    rw [hi, LinearEquiv.symm_apply_apply]
  have hD₁_sq : D₁ ∘ₗ D₁ = LinearMap.id := directSum_lmap_sq_id R₁' hR₁'_sq
  have hD₂_sq : D₂ ∘ₗ D₂ = LinearMap.id := directSum_lmap_sq_id R₂' hR₂'_sq
  have hD₃_sq : D₃ ∘ₗ D₃ = LinearMap.id := directSum_lmap_sq_id T' hT'_sq
  let L₁ := ψQ.symm.toLinearMap ∘ₗ D₁ ∘ₗ ψQ.toLinearMap
  let L₂ := ψQ.symm.toLinearMap ∘ₗ D₂ ∘ₗ ψQ.toLinearMap
  let L₃ := ψQ.symm.toLinearMap ∘ₗ D₃ ∘ₗ ψQ.toLinearMap
  have hL_sq : ∀ {D : DirectSum ι_p Q →ₗ[ZMod 2] DirectSum ι_p Q} (hD : D ∘ₗ D = LinearMap.id),
      LinearMap.toMatrix' (ψQ.symm.toLinearMap ∘ₗ D ∘ₗ ψQ.toLinearMap) *
        LinearMap.toMatrix' (ψQ.symm.toLinearMap ∘ₗ D ∘ₗ ψQ.toLinearMap) = 1 := by
    intro D hD
    rw [← LinearMap.toMatrix'_mul]
    have hcomp :
        (ψQ.symm.toLinearMap ∘ₗ D ∘ₗ ψQ.toLinearMap) *
          (ψQ.symm.toLinearMap ∘ₗ D ∘ₗ ψQ.toLinearMap) = LinearMap.id := by
      apply LinearMap.ext
      intro v
      change ψQ.symm (D (ψQ (ψQ.symm (D (ψQ v))))) = v
      rw [LinearEquiv.apply_symm_apply]
      have hDv := congrFun (congrArg DFunLike.coe hD) (ψQ v)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hDv
      rw [hDv, LinearEquiv.symm_apply_apply]
    rw [hcomp, LinearMap.toMatrix'_id]
  refine ⟨LinearMap.toMatrix' L₁, LinearMap.toMatrix' L₂, LinearMap.toMatrix' L₃,
    hL_sq hD₁_sq, hL_sq hD₂_sq, hL_sq hD₃_sq, ?_⟩
  rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_mul]
  have hprod_eq : (L₁ * L₂) * L₃ = φ := by
    apply LinearMap.ext
    intro v
    change L₁ (L₂ (L₃ v)) = φ v
    simp only [L₁, L₂, L₃, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    apply ψQ.injective
    rw [LinearEquiv.apply_symm_apply]
    have hD123 : ∀ y : DirectSum ι_p Q,
        D₁ (D₂ (D₃ y)) = (Polynomial.X : Polynomial (ZMod 2)) • y := by
      intro y
      refine DirectSum.induction_on y ?_ ?_ ?_
      · simp only [map_zero, smul_zero]
      · intro i x
        rw [← DirectSum.lof_eq_of (ZMod 2)]
        simp only [D₁, D₂, D₃, R₁', R₂', T', DirectSum.lmap_lof, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hmul]
        have hx_smul :
            (qEquiv i).symm (AdjoinRoot.root (q i) * (qEquiv i) x) =
              (Polynomial.X : Polynomial (ZMod 2)) • x := by
          apply (qEquiv i).injective
          rw [LinearEquiv.apply_symm_apply, hX_smul_qEquiv]
        rw [hx_smul, DirectSum.lof_eq_of (ZMod 2),
          ← DirectSum.lof_eq_of (Polynomial (ZMod 2))]
        exact (DirectSum.lof (Polynomial (ZMod 2)) ι_p Q i).map_smul Polynomial.X x
      · intro y₁ y₂ hy₁ hy₂
        rw [map_add, map_add, map_add, hy₁, hy₂, smul_add]
    rw [hD123 (ψQ v)]
    simp only [ψQ, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    rw [← ψ.map_smul, Module.AEval'.X_smul_of]
  rw [hprod_eq]
  change Z = LinearMap.toMatrix' Z.mulVecLin
  exact (Matrix.toMatrix'_mulVecLin Z).symm

end Matrix

end
