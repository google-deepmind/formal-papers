module

public import PaperLib.Algebra.PolynomialIdentity.UpperTriangular.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Open Conjectures on Images of Polynomials on Matrix Algebras

This module defines canonical `Prop` formulations of three conjectures on the evaluation images of
noncommutative polynomials on matrix and upper triangular matrix algebras:

1. **L'vov–Kaplansky Conjecture (`Algebra.LvovKaplanskyConjecture`)**: for every field `k`,
   `m ≥ 1`, `n : ℕ`, and multilinear noncommutative polynomial `p` in `m` variables, the image of
   `p` on `Matrix (Fin n) (Fin n) k` is `{0}`, the scalar matrices `{a • 1}`, the traceless
   matrices `{M | M.trace = 0}`, or all of `Matrix (Fin n) (Fin n) k`.
2. **Fagundes–de Mello Conjecture (`Algebra.FagundesDeMelloConjecture`)**: for every field `K`,
   `m : ℕ`, `d ≥ 1`, and multilinear noncommutative polynomial `p` in `d` variables, the image of
   `p` on the upper-triangular matrix algebra `T_m(K)` is a `K`-linear subspace of `T_m(K)`.
3. **Upper-Triangular Waring-Two Conjecture (`Algebra.UpperTriangularWaringTwoConjecture`)**: for
   every algebraically closed field `K`, `1 < t` and `t + 1 < m`, and every polynomial `p` of
   upper-triangular order `t`, every matrix in `T_m(K)^{(t-1)}` is the sum of two elements in
   `p(T_m(K))`.

We also prove the unconditional `1 × 1` case `Algebra.lvovKaplanskyConjecture_fin_one` under
standard Lean axioms.

## Main declarations

- `Algebra.LvovKaplanskyConjecture`
- `Algebra.lvovKaplanskyConjecture_def`
- `Algebra.lvovKaplanskyConjecture_iff`
- `Algebra.lvovKaplanskyConjecture_fin_one`
- `Algebra.FagundesDeMelloConjecture`
- `Algebra.fagundesDeMelloConjecture_def`
- `Algebra.fagundesDeMelloConjecture_iff`
- `Algebra.UpperTriangularWaringTwoConjecture`
- `Algebra.upperTriangularWaringTwoConjecture_def`
- `Algebra.upperTriangularWaringTwoConjecture_iff`

## References

* Saikat Panja, Sachchidanand Prasad, *The image of polynomials and Waring type problems on
  upper triangular matrix algebras*, arXiv:2206.08827 (2022) (source licensed under CC BY 4.0).
-/

namespace Algebra

section MultilinearImageConjectures

universe u

/-- **L'vov–Kaplansky Conjecture** (Dnestrovskaya Notebook; Kanel-Belov, Malev, Rowen, Yavich,
SIGMA 2020): for every field `k`, every `m ≥ 1`, every `n : ℕ`, and every multilinear
noncommutative polynomial `p = FreeAlgebra.multilinearPoly k c` in `m` variables, the image of `p`
evaluated on `Matrix (Fin n) (Fin n) k` is `{0}`, the scalar matrices `{a • 1}`, the traceless
matrices `{M | M.trace = 0}`, or all of `Matrix (Fin n) (Fin n) k`. -/
@[expose] public def LvovKaplanskyConjecture : Prop :=
  ∀ (k : Type u) [Field k] (m n : ℕ), 1 ≤ m → ∀ (c : Equiv.Perm (Fin m) → k),
    let img : Set (Matrix (Fin n) (Fin n) k) :=
      Set.range fun v : Fin m → Matrix (Fin n) (Fin n) k ↦
        FreeAlgebra.lift k v (FreeAlgebra.multilinearPoly k c)
    img = {0} ∨
      img = {a • (1 : Matrix (Fin n) (Fin n) k) | a : k} ∨
      img = {M : Matrix (Fin n) (Fin n) k | M.trace = 0} ∨
      img = Set.univ

/-- Definitional unfolding of `Algebra.LvovKaplanskyConjecture`. -/
public theorem lvovKaplanskyConjecture_def :
    LvovKaplanskyConjecture.{u} =
      ∀ (k : Type u) [Field k] (m n : ℕ), 1 ≤ m → ∀ (c : Equiv.Perm (Fin m) → k),
        let img : Set (Matrix (Fin n) (Fin n) k) :=
          Set.range fun v : Fin m → Matrix (Fin n) (Fin n) k ↦
            FreeAlgebra.lift k v (FreeAlgebra.multilinearPoly k c)
        img = {0} ∨
          img = {a • (1 : Matrix (Fin n) (Fin n) k) | a : k} ∨
          img = {M : Matrix (Fin n) (Fin n) k | M.trace = 0} ∨
          img = Set.univ :=
  rfl

/-- Characterization of `Algebra.LvovKaplanskyConjecture`. -/
public theorem lvovKaplanskyConjecture_iff :
    LvovKaplanskyConjecture.{u} ↔
      ∀ (k : Type u) [Field k] (m n : ℕ), 1 ≤ m → ∀ (c : Equiv.Perm (Fin m) → k),
        let img : Set (Matrix (Fin n) (Fin n) k) :=
          Set.range fun v : Fin m → Matrix (Fin n) (Fin n) k ↦
            FreeAlgebra.lift k v (FreeAlgebra.multilinearPoly k c)
        img = {0} ∨
          img = {a • (1 : Matrix (Fin n) (Fin n) k) | a : k} ∨
          img = {M : Matrix (Fin n) (Fin n) k | M.trace = 0} ∨
          img = Set.univ :=
  Iff.rfl

private lemma list_prod_smul_one_fin_one {k : Type*} [CommRing k] {m : ℕ}
    (v : Fin m → Matrix (Fin 1) (Fin 1) k) (l : List (Fin m)) :
    (l.map v).prod = (l.map fun i ↦ v i 0 0).prod • (1 : Matrix (Fin 1) (Fin 1) k) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha : v a = (v a 0 0) • (1 : Matrix (Fin 1) (Fin 1) k) := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
    conv_lhs => rw [ha]
    rw [smul_mul_smul_comm, one_mul]

/-- Unconditional verification of the L'vov–Kaplansky conjecture for `1 × 1` matrices over any
field `k` and any number of variables `m ≥ 1`. -/
public theorem lvovKaplanskyConjecture_fin_one {k : Type*} [Field k] {m : ℕ} (hm : 1 ≤ m)
    (c : Equiv.Perm (Fin m) → k) :
    let img : Set (Matrix (Fin 1) (Fin 1) k) :=
      Set.range fun v : Fin m → Matrix (Fin 1) (Fin 1) k ↦
        FreeAlgebra.lift k v (FreeAlgebra.multilinearPoly k c)
    img = {0} ∨
      img = {a • (1 : Matrix (Fin 1) (Fin 1) k) | a : k} ∨
      img = {M : Matrix (Fin 1) (Fin 1) k | M.trace = 0} ∨
      img = Set.univ := by
  dsimp only
  have heval (v : Fin m → Matrix (Fin 1) (Fin 1) k) :
      FreeAlgebra.lift k v (FreeAlgebra.multilinearPoly k c) =
        ((∑ σ : Equiv.Perm (Fin m), c σ) * ∏ i : Fin m, v i 0 0) •
          (1 : Matrix (Fin 1) (Fin 1) k) := by
    rw [FreeAlgebra.lift_multilinearPoly]
    have hterm (σ : Equiv.Perm (Fin m)) :
        c σ • (List.ofFn fun i : Fin m ↦ v (σ i)).prod =
          (c σ * ∏ i : Fin m, v i 0 0) • (1 : Matrix (Fin 1) (Fin 1) k) := by
      have hof : (List.ofFn fun i : Fin m ↦ v (σ i)) = (List.ofFn σ).map v := by
        rw [List.map_ofFn]
        rfl
      rw [hof, list_prod_smul_one_fin_one, smul_smul]
      have hprod : ((List.ofFn σ).map fun i ↦ v i 0 0).prod = ∏ i : Fin m, v i 0 0 := by
        have hmap : ((List.ofFn σ).map fun i ↦ v i 0 0) =
            List.ofFn fun i : Fin m ↦ v (σ i) 0 0 := by
          rw [List.map_ofFn]
          rfl
        rw [hmap, List.prod_ofFn]
        exact Equiv.prod_comp σ fun i ↦ v i 0 0
      rw [hprod]
    simp_rw [hterm, ← Finset.sum_smul, ← Finset.sum_mul]
  by_cases hs : (∑ σ : Equiv.Perm (Fin m), c σ) = 0
  · left
    ext M
    simp only [Set.mem_range, heval, hs, zero_mul, zero_smul, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  · right
    right
    right
    ext M
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    let i₀ : Fin m := ⟨0, hm⟩
    let v : Fin m → Matrix (Fin 1) (Fin 1) k := fun i ↦
      if i = i₀ then (M 0 0 * (∑ σ : Equiv.Perm (Fin m), c σ)⁻¹) • 1 else 1
    refine ⟨v, ?_⟩
    rw [heval v]
    have hprod : ∏ i : Fin m, v i 0 0 = M 0 0 * (∑ σ : Equiv.Perm (Fin m), c σ)⁻¹ := by
      rw [Finset.prod_eq_single i₀]
      · simp [v]
      · intro i _ hi
        simp [v, hi]
      · intro hi
        exact absurd (Finset.mem_univ i₀) hi
    rw [hprod, mul_left_comm, mul_inv_cancel₀ hs, mul_one]
    ext a b
    fin_cases a
    fin_cases b
    simp

/-- **Fagundes–de Mello Conjecture** (P. S. Fagundes and T. C. de Mello, *Oper. Matrices* 13
(2019), 283–292; later resolved over infinite fields by Luo–Wang, *J. Algebra* 592 (2022), and
Gargate–de Mello, *Israel J. Math.* 252 (2022)): for every field `K`, every `m : ℕ`, every `d ≥ 1`,
and every multilinear noncommutative polynomial `p = FreeAlgebra.multilinearPoly K c` in `d`
variables, the evaluation image of `p` on the upper-triangular matrix algebra `T_m(K)` is a
`K`-linear subspace of `T_m(K)`. -/
@[expose] public def FagundesDeMelloConjecture : Prop :=
  ∀ (K : Type u) [Field K] (m d : ℕ), 1 ≤ d → ∀ (c : Equiv.Perm (Fin d) → K),
    ∃ W : Submodule K (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m)),
      (W : Set (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m))) =
        Set.range fun v : Fin d →
            Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m) ↦
          FreeAlgebra.lift K v (FreeAlgebra.multilinearPoly K c)

/-- Definitional unfolding of `Algebra.FagundesDeMelloConjecture`. -/
public theorem fagundesDeMelloConjecture_def :
    FagundesDeMelloConjecture.{u} =
      ∀ (K : Type u) [Field K] (m d : ℕ), 1 ≤ d → ∀ (c : Equiv.Perm (Fin d) → K),
        ∃ W : Submodule K (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m)),
          (W : Set (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m))) =
            Set.range fun v : Fin d →
                Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m) ↦
              FreeAlgebra.lift K v (FreeAlgebra.multilinearPoly K c) := by
  unfold FagundesDeMelloConjecture
  rfl

/-- Characterization of `Algebra.FagundesDeMelloConjecture`. -/
public theorem fagundesDeMelloConjecture_iff :
    FagundesDeMelloConjecture.{u} ↔
      ∀ (K : Type u) [Field K] (m d : ℕ), 1 ≤ d → ∀ (c : Equiv.Perm (Fin d) → K),
        ∃ W : Submodule K (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m)),
          (W : Set (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m))) =
            Set.range fun v : Fin d →
                Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m) ↦
              FreeAlgebra.lift K v (FreeAlgebra.multilinearPoly K c) :=
  Iff.rfl

/-- **Upper-Triangular Waring-Two Conjecture** (Panja and Prasad, *J. Algebra* 628 (2023)): for
every algebraically closed field `K`, integers `m, t : ℕ` with `1 < t` and `t + 1 < m`, and every
noncommutative polynomial `p : FreeAlgebra K (Fin n)` of upper-triangular order `t` (that is a
polynomial identity of `T_t(K)` and is not a polynomial identity of `T_{t+1}(K)`), every matrix in
the strictly upper-triangular filtration ideal `T_m(K)^{(t - 1)}` is the sum of two elements in the
evaluation image `p(T_m(K))`. -/
@[expose] public def UpperTriangularWaringTwoConjecture : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (m n t : ℕ), 1 < t → t + 1 < m →
    ∀ (p : FreeAlgebra K (Fin n)),
      SatisfiesPoly K (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin t → Fin t)) p →
      ¬ SatisfiesPoly K
          (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin (t + 1) → Fin (t + 1))) p →
      let img : Set (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m)) :=
        Set.range fun v : Fin n →
            Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m) ↦
          FreeAlgebra.lift K v p
      Set.image2 (· + ·) img img =
        (Matrix.upperTriangularFilter K m (t - 1) :
          Set (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m)))

/-- Definitional unfolding of `Algebra.UpperTriangularWaringTwoConjecture`. -/
public theorem upperTriangularWaringTwoConjecture_def :
    UpperTriangularWaringTwoConjecture.{u} =
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (m n t : ℕ), 1 < t → t + 1 < m →
        ∀ (p : FreeAlgebra K (Fin n)),
          SatisfiesPoly K (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin t → Fin t)) p →
          ¬ SatisfiesPoly K
              (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin (t + 1) → Fin (t + 1))) p →
          let img : Set (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m)) :=
            Set.range fun v : Fin n →
                Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m) ↦
              FreeAlgebra.lift K v p
          Set.image2 (· + ·) img img =
            (Matrix.upperTriangularFilter K m (t - 1) :
              Set (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m))) := by
  unfold UpperTriangularWaringTwoConjecture
  rfl

/-- Characterization of `Algebra.UpperTriangularWaringTwoConjecture`. -/
public theorem upperTriangularWaringTwoConjecture_iff :
    UpperTriangularWaringTwoConjecture.{u} ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (m n t : ℕ), 1 < t → t + 1 < m →
        ∀ (p : FreeAlgebra K (Fin n)),
          SatisfiesPoly K (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin t → Fin t)) p →
          ¬ SatisfiesPoly K
              (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin (t + 1) → Fin (t + 1))) p →
          let img : Set (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m)) :=
            Set.range fun v : Fin n →
                Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m) ↦
              FreeAlgebra.lift K v p
          Set.image2 (· + ·) img img =
            (Matrix.upperTriangularFilter K m (t - 1) :
              Set (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m))) :=
  Iff.rfl

end MultilinearImageConjectures

end Algebra
