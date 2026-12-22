module

public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import PaperLib.Algebra.NonAssociative.Leibniz.Bimodule
public import PaperLib.Algebra.NonAssociative.Leibniz.CentralSeries
public import PaperLib.Algebra.NonAssociative.Leibniz.Cohomology
public import PaperLib.Algebra.NonAssociative.Leibniz.Derivation
public import PaperLib.Algebra.NonAssociative.Leibniz.Ideal
public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Mathlib.LinearAlgebra.Multilinear.Curry

import TauCeti.Data.Fin.Tuple.Basic

/-!
# Loday–Pirashvili Cochains, Coboundary, Insertion, and Cartan Calculus

This module constructs the multilinear cochain operators and Cartan calculus for Loday and
Pirashvili's full-degree Leibniz cochain complex of a left Leibniz `R`-algebra `L` with
coefficients in a Leibniz bimodule `M` over an arbitrary commutative ring `R`:

1. **Multilinear Leibniz cochains, coboundary, left insertion, and coadjoint Lie derivative**:
   on `MultilinearMap R (fun _ : Fin n ↦ L) M`, we construct the Loday–Pirashvili coboundary
   `LeibnizBimodule.coboundary`, the symmetric-bimodule expansion
   `LeibnizBimodule.coboundary_apply_of_isSymmetric`, low-degree explicit formulas in degrees
   `0`, `1`, `2`, `3`, left insertion `LeibnizBimodule.leibnizInterior`, and the coadjoint Lie
   derivative `LeibnizBimodule.coadjointLieDeriv`.
2. **Cartan calculus**: we establish the Lie–insertion commutator
   `LeibnizBimodule.coadjointLieDeriv_leibnizInterior`, the coadjoint representation commutator
   `LeibnizBimodule.coadjointLieDeriv_commutator`, Cartan's magic homotopy formula
   `LeibnizBimodule.leibnizInterior_coboundary_add_coboundary_leibnizInterior`, degree-zero
   identities, coboundary equivariance `LeibnizBimodule.coadjointLieDeriv_coboundary`, and the
   double-insertion expansion `LeibnizBimodule.leibnizInterior_leibnizInterior_coboundary`.

## Main declarations

- `LeibnizBimodule.coboundary`, `LeibnizBimodule.coboundary_apply`,
  `LeibnizBimodule.coboundary_apply_of_isSymmetric`: full-degree Loday–Pirashvili coboundary.
- `LeibnizBimodule.leibnizInterior`, `LeibnizBimodule.coadjointLieDeriv`: left insertion
  (interior product) and coadjoint Lie derivative on multilinear cochains.
- `LeibnizBimodule.coadjointLieDeriv_leibnizInterior`,
  `LeibnizBimodule.coadjointLieDeriv_commutator`,
  `LeibnizBimodule.leibnizInterior_coboundary_add_coboundary_leibnizInterior`,
  `LeibnizBimodule.coadjointLieDeriv_coboundary`,
  `LeibnizBimodule.leibnizInterior_leibnizInterior_coboundary`: Cartan calculus identities.

## Source correspondence

- `def:lc_cochain_and_coboundary`: `LeibnizBimodule.coboundary`,
  `LeibnizBimodule.coboundary_apply`, `LeibnizBimodule.coboundary_apply_of_isSymmetric`,
  `LeibnizBimodule.leibnizInterior`, `LeibnizBimodule.coadjointLieDeriv`.
- `lem:lc_multilinear_well_defined`: `LeibnizBimodule.coboundary`,
  `LeibnizBimodule.coadjointLieDeriv`, `LeibnizBimodule.leibnizInterior_add`,
  `LeibnizBimodule.leibnizInterior_smul`, `LeibnizBimodule.coadjointLieDeriv_add`,
  `LeibnizBimodule.coadjointLieDeriv_smul`.
- `thm:lc_cartan_calculus`: `LeibnizBimodule.coadjointLieDeriv_leibnizInterior`,
  `LeibnizBimodule.coadjointLieDeriv_commutator`,
  `LeibnizBimodule.leibnizInterior_coboundary_add_coboundary_leibnizInterior`,
  `LeibnizBimodule.leibnizInterior_coboundary_zero_apply`,
  `LeibnizBimodule.coadjointLieDeriv_one_coboundary_zero_eq_coboundary_zero_leibnizInterior`,
  `LeibnizBimodule.coadjointLieDeriv_one_coboundary_zero_eq_coboundary_zero_coadjointLieDeriv`,
  `LeibnizBimodule.coadjointLieDeriv_coboundary`,
  `LeibnizBimodule.leibnizInterior_leibnizInterior_coboundary`.
-/

@[expose] public section

namespace LeibnizBimodule

universe u v w

/-! ### Section 1: Cochains, Coboundary, Insertion, and Coadjoint Lie Derivative -/

section CochainsAndOperators

variable {R : Type u} {L : Type v} {M : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup M] [Module R M]

/-- The degree-`n` Loday–Pirashvili coboundary homomorphism
`δ^n : CL^n(L; M) →ₗ[R] CL^{n+1}(L; M)` on multilinear Leibniz cochains with coefficients in a
Leibniz bimodule `B`. -/
def coboundary (B : LeibnizBimodule R L M) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M :=
  (∑ i : Fin n, (-1 : ℤ) ^ i.val •
    { toFun := fun f ↦
        LinearMap.uncurryMid i.castSucc
          { toFun := fun a ↦ (B.lact a).compMultilinearMap f
            map_add' := fun _ _ ↦ by ext v; simp
            map_smul' := fun _ _ ↦ by ext v; simp }
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp }) +
  (-1 : ℤ) ^ (n + 1) •
    { toFun := fun f ↦ MultilinearMap.uncurryRight (B.ract.compMultilinearMap f)
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp } +
  ∑ i : Fin n, ∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + 1) •
    { toFun := fun f ↦
        LinearMap.uncurryMid i.castSucc
          { toFun := fun a ↦
              f.compLinearMap (Function.update (fun _ : Fin n ↦ LinearMap.id) j
                (LeftLeibnizAlgebra.bracketBil R L a))
            map_add' := fun a b ↦ by
              ext v
              have hup (u : L) :
                  (fun l : Fin n ↦ Function.update (fun _ : Fin n ↦ LinearMap.id) j
                    (LeftLeibnizAlgebra.bracketBil R L u) l (v l)) =
                    Function.update v j ⁅u, v j⁆ := by
                ext l; rcases eq_or_ne l j with rfl | hne <;> simp [*]
              rw [MultilinearMap.compLinearMap_apply, hup (a + b), LeftLeibnizRing.add_lie,
                f.map_update_add]
              simp [hup a, hup b]
            map_smul' := fun r a ↦ by
              ext v
              have hup (u : L) :
                  (fun l : Fin n ↦ Function.update (fun _ : Fin n ↦ LinearMap.id) j
                    (LeftLeibnizAlgebra.bracketBil R L u) l (v l)) =
                    Function.update v j ⁅u, v j⁆ := by
                ext l; rcases eq_or_ne l j with rfl | hne <;> simp [*]
              rw [MultilinearMap.compLinearMap_apply, hup (r • a), LeftLeibnizAlgebra.smul_lie,
                f.map_update_smul]
              simp [hup a] }
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp }

/-- Pointwise evaluation formula for the degree-`n` Loday–Pirashvili coboundary `B.coboundary n`. -/
@[simp, grind =]
theorem coboundary_apply (B : LeibnizBimodule R L M) (n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M) (x : Fin (n + 1) → L) :
    B.coboundary n f x =
      (∑ i : Fin n, (-1 : ℤ) ^ i.val • B.lact (x i.castSucc) (f (i.castSucc.removeNth x))) +
      (-1 : ℤ) ^ (n + 1) • B.ract (f (Fin.init x)) (x (Fin.last n)) +
      ∑ i : Fin n, ∑ j ∈ Finset.Ici i,
        (-1 : ℤ) ^ (i.val + 1) •
          f (Function.update (i.castSucc.removeNth x) j ⁅x i.castSucc, x j.succ⁆) := by
  simp only [coboundary, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.coe_mk, AddHom.coe_mk, add_apply, sum_apply, smul_apply,
    LinearMap.uncurryMid_apply, LinearMap.compMultilinearMap_apply,
    MultilinearMap.uncurryRight_apply, MultilinearMap.compLinearMap_apply]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  congr 1
  congr 1
  ext l
  have hij : i ≤ j := Finset.mem_Ici.mp hj
  have hsucc : i.castSucc.succAbove j = j.succ :=
    Fin.succAbove_of_le_castSucc i.castSucc j (Fin.castSucc_le_castSucc_iff.mpr hij)
  rcases eq_or_ne l j with rfl | hne
  · simp [Fin.removeNth_apply, hsucc]
  · simp [Fin.removeNth_apply, hne]

/-- On a symmetric Leibniz bimodule (`ract m x = -lact x m`), the right-action term merges into the
alternating left-action sum over all `i : Fin (n + 1)`. -/
theorem coboundary_apply_of_isSymmetric {B : LeibnizBimodule R L M} (hB : B.IsSymmetric)
    (n : ℕ) (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M) (x : Fin (n + 1) → L) :
    B.coboundary n f x =
      (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • B.lact (x i) (f (i.removeNth x))) +
      ∑ i : Fin n, ∑ j ∈ Finset.Ici i,
        (-1 : ℤ) ^ (i.val + 1) •
          f (Function.update (i.castSucc.removeNth x) j ⁅x i.castSucc, x j.succ⁆) := by
  rw [coboundary_apply, Fin.sum_univ_castSucc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.val_castSucc]
  · rw [B.ract_eq_neg_lact_of_isSymmetric hB, smul_neg, pow_succ, mul_neg_one, neg_smul, neg_neg,
      Fin.val_last, Fin.removeNth_last]

/-- Explicit degree-`0` evaluation formula `(δ^0 f)(x_0) = -B.ract (f 0) x_0`. -/
theorem coboundary_zero_apply (B : LeibnizBimodule R L M)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) M) (x : Fin 1 → L) :
    B.coboundary 0 f x = -B.ract (f 0) (x 0) := by
  rw [coboundary_apply]
  have hinit : Fin.init x = (0 : Fin 0 → L) := Subsingleton.elim _ _
  simp [hinit]

/-- Explicit degree-`1` evaluation formula
`(δ^1 f)(x_0, x_1) = B.lact x_0 (f ![x_1]) + B.ract (f ![x_0]) x_1 - f ![⁅x_0, x_1⁆]`. -/
theorem coboundary_one_apply (B : LeibnizBimodule R L M)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ L) M) (x : Fin 2 → L) :
    B.coboundary 1 f x =
      B.lact (x 0) (f ![x 1]) + B.ract (f ![x 0]) (x 1) - f ![⁅x 0, x 1⁆] := by
  rw [coboundary_apply]
  have h1 : (0 : Fin 2).removeNth x = ![x 1] := by ext i; fin_cases i; rfl
  have h2 : Fin.init x = ![x 0] := by ext i; fin_cases i; rfl
  have h3 : Finset.Ici (0 : Fin 1) = {0} := by ext i; fin_cases i; simp
  have h4 : Function.update ![x 1] (0 : Fin 1) ⁅x 0, x 1⁆ = ![⁅x 0, x 1⁆] := by
    ext i; fin_cases i; rfl
  simp [h1, h2, h3, h4]
  abel

/-- Explicit degree-`2` evaluation formula for `B.coboundary 2`. -/
theorem coboundary_two_apply (B : LeibnizBimodule R L M)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ L) M) (x : Fin 3 → L) :
    B.coboundary 2 f x =
      B.lact (x 0) (f ![x 1, x 2]) - B.lact (x 1) (f ![x 0, x 2]) -
      B.ract (f ![x 0, x 1]) (x 2) - f ![⁅x 0, x 1⁆, x 2] +
      f ![x 0, ⁅x 1, x 2⁆] - f ![x 1, ⁅x 0, x 2⁆] := by
  rw [coboundary_apply]
  have hr0 : (0 : Fin 3).removeNth x = ![x 1, x 2] := by ext k; fin_cases k <;> rfl
  have hr1 : (1 : Fin 3).removeNth x = ![x 0, x 2] := by ext k; fin_cases k <;> rfl
  have hinit : Fin.init x = ![x 0, x 1] := by ext k; fin_cases k <;> rfl
  have hI0 : Finset.Ici (0 : Fin 2) = {0, 1} := by ext k; fin_cases k <;> simp
  have hI1 : Finset.Ici (1 : Fin 2) = {1} := by ext k; fin_cases k <;> simp
  have hu00 : Function.update ![x 1, x 2] (0 : Fin 2) ⁅x 0, x 1⁆ = ![⁅x 0, x 1⁆, x 2] := by
    ext k; fin_cases k <;> rfl
  have hu01 : Function.update ![x 1, x 2] (1 : Fin 2) ⁅x 0, x 2⁆ = ![x 1, ⁅x 0, x 2⁆] := by
    ext k; fin_cases k <;> rfl
  have hu11 : Function.update ![x 0, x 2] (1 : Fin 2) ⁅x 1, x 2⁆ = ![x 0, ⁅x 1, x 2⁆] := by
    ext k; fin_cases k <;> rfl
  simp only [Fin.sum_univ_two, Fin.castSucc_zero, Fin.val_zero, Fin.castSucc_one, Fin.val_one,
    Fin.last, hr0, hr1, hinit, hI0, hI1]
  rw [Finset.sum_pair (by decide), Finset.sum_singleton]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hu00, hu01, hu11]
  norm_num
  abel

/-- Explicit degree-`3` evaluation formula for `B.coboundary 3`. -/
theorem coboundary_three_apply (B : LeibnizBimodule R L M)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ L) M) (x : Fin 4 → L) :
    B.coboundary 3 f x =
      B.lact (x 0) (f ![x 1, x 2, x 3]) - B.lact (x 1) (f ![x 0, x 2, x 3]) +
      B.lact (x 2) (f ![x 0, x 1, x 3]) + B.ract (f ![x 0, x 1, x 2]) (x 3) -
      f ![⁅x 0, x 1⁆, x 2, x 3] - f ![x 1, ⁅x 0, x 2⁆, x 3] -
      f ![x 1, x 2, ⁅x 0, x 3⁆] + f ![x 0, ⁅x 1, x 2⁆, x 3] +
      f ![x 0, x 2, ⁅x 1, x 3⁆] - f ![x 0, x 1, ⁅x 2, x 3⁆] := by
  rw [coboundary_apply]
  have hr0 : (0 : Fin 4).removeNth x = ![x 1, x 2, x 3] := by ext k; fin_cases k <;> rfl
  have hr1 : (1 : Fin 4).removeNth x = ![x 0, x 2, x 3] := by ext k; fin_cases k <;> rfl
  have hr2 : (2 : Fin 4).removeNth x = ![x 0, x 1, x 3] := by ext k; fin_cases k <;> rfl
  have hinit : Fin.init x = ![x 0, x 1, x 2] := by ext k; fin_cases k <;> rfl
  have hI0 : Finset.Ici (0 : Fin 3) = Finset.univ := by ext k; simp
  have hI1 : Finset.Ici (1 : Fin 3) = {1, 2} := by ext k; fin_cases k <;> simp
  have hI2 : Finset.Ici (2 : Fin 3) = {2} := by ext k; fin_cases k <;> simp
  have hu00 : Function.update ![x 1, x 2, x 3] (0 : Fin 3) ⁅x 0, x 1⁆ =
      ![⁅x 0, x 1⁆, x 2, x 3] := by ext k; fin_cases k <;> rfl
  have hu01 : Function.update ![x 1, x 2, x 3] (1 : Fin 3) ⁅x 0, x 2⁆ =
      ![x 1, ⁅x 0, x 2⁆, x 3] := by ext k; fin_cases k <;> rfl
  have hu02 : Function.update ![x 1, x 2, x 3] (2 : Fin 3) ⁅x 0, x 3⁆ =
      ![x 1, x 2, ⁅x 0, x 3⁆] := by ext k; fin_cases k <;> rfl
  have hu11 : Function.update ![x 0, x 2, x 3] (1 : Fin 3) ⁅x 1, x 2⁆ =
      ![x 0, ⁅x 1, x 2⁆, x 3] := by ext k; fin_cases k <;> rfl
  have hu12 : Function.update ![x 0, x 2, x 3] (2 : Fin 3) ⁅x 1, x 3⁆ =
      ![x 0, x 2, ⁅x 1, x 3⁆] := by ext k; fin_cases k <;> rfl
  have hu22 : Function.update ![x 0, x 1, x 3] (2 : Fin 3) ⁅x 2, x 3⁆ =
      ![x 0, x 1, ⁅x 2, x 3⁆] := by ext k; fin_cases k <;> rfl
  simp only [Fin.sum_univ_three, Fin.castSucc_zero, Fin.val_zero, Fin.castSucc_one, Fin.val_one]
  have hc2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  have hv2 : (2 : Fin 3).val = 2 := rfl
  have hl3 : Fin.last 3 = (3 : Fin 4) := rfl
  rw [hc2, hv2, hl3, hr0, hr1, hr2, hinit, hI0, hI1, hI2]
  rw [Fin.sum_univ_three, Finset.sum_pair (by decide), Finset.sum_singleton]
  have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [hs0, hs1, hs2, hu00, hu01, hu02, hu11, hu12, hu22]
  norm_num
  abel

variable (R) in
/-- Left insertion (interior product) `ι_x : CL^{n+1}(L; M) →ₗ[R] CL^n(L; M)` substituting
`x : L` into the initial coordinate via `MultilinearMap.curryLeft`. -/
def leibnizInterior {n : ℕ} (x : L) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M where
  toFun f := f.curryLeft x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional characterization of `leibnizInterior` on a multilinear cochain `f`. -/
theorem leibnizInterior_def {n : ℕ} (x : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M) :
    leibnizInterior R x f = f.curryLeft x := rfl

@[simp, grind =]
theorem leibnizInterior_apply {n : ℕ} (x : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M) (v : Fin n → L) :
    leibnizInterior R x f v = f (Fin.cons x v) := rfl

/-- Left insertion `leibnizInterior` is additive in the inserted algebra element. -/
@[simp]
theorem leibnizInterior_add {n : ℕ} (x y : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M) :
    leibnizInterior R (x + y) f = leibnizInterior R x f + leibnizInterior R y f :=
  f.curryLeft.map_add x y

/-- Left insertion `leibnizInterior` is `R`-linear in the inserted algebra element. -/
@[simp]
theorem leibnizInterior_smul {n : ℕ} (r : R) (x : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M) :
    leibnizInterior R (r • x) f = r • leibnizInterior R x f :=
  f.curryLeft.map_smul r x

@[simp]
theorem leibnizInterior_zero {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M) :
    leibnizInterior R (0 : L) f = 0 :=
  f.curryLeft.map_zero

@[simp]
theorem leibnizInterior_neg {n : ℕ} (x : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M) :
    leibnizInterior R (-x) f = -leibnizInterior R x f :=
  f.curryLeft.map_neg x

@[simp]
theorem leibnizInterior_sub {n : ℕ} (x y : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M) :
    leibnizInterior R (x - y) f = leibnizInterior R x f - leibnizInterior R y f :=
  f.curryLeft.map_sub x y

/-- Two `(n + 1)`-cochains are equal whenever their left insertions `leibnizInterior R x` agree for
every `x : L`. -/
theorem ext_of_leibnizInterior {n : ℕ}
    {f g : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M}
    (h : ∀ x : L, leibnizInterior R x f = leibnizInterior R x g) : f = g := by
  ext v
  rw [← Fin.cons_self_tail v]
  exact MultilinearMap.congr_fun (h (v 0)) (Fin.tail v)

/-- The coadjoint Lie derivative `θ_x : CL^n(L; M) →ₗ[R] CL^n(L; M)` acting on degree-`n`
multilinear Leibniz cochains by
`(θ_x f)(v) = B.lact x (f v) - ∑_k f (Function.update v k ⁅x, v k⁆)`. -/
def coadjointLieDeriv (B : LeibnizBimodule R L M) (n : ℕ) (x : L) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M :=
  { toFun := fun f ↦ (B.lact x).compMultilinearMap f
    map_add' := fun _ _ ↦ by ext v; simp
    map_smul' := fun _ _ ↦ by ext v; simp } -
    ∑ k : Fin n,
      { toFun := fun f ↦
          f.compLinearMap (Function.update (fun _ : Fin n ↦ LinearMap.id) k
            (LeftLeibnizAlgebra.bracketBil R L x))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }

/-- Pointwise characterization of `B.coadjointLieDeriv n x f`. -/
@[simp, grind =]
theorem coadjointLieDeriv_apply (B : LeibnizBimodule R L M) (n : ℕ) (x : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M) (v : Fin n → L) :
    B.coadjointLieDeriv n x f v =
      B.lact x (f v) - ∑ k : Fin n, f (Function.update v k ⁅x, v k⁆) := by
  simp only [coadjointLieDeriv, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.coe_mk,
    AddHom.coe_mk, sub_apply, sum_apply, LinearMap.compMultilinearMap_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ congrArg f (funext fun l ↦ ?_)
  rcases eq_or_ne l k with rfl | hne <;> simp [*]

/-- In degree `0`, the coadjoint Lie derivative acts purely via the left action `B.lact x`. -/
theorem coadjointLieDeriv_zero_apply (B : LeibnizBimodule R L M) (x : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) M) (v : Fin 0 → L) :
    B.coadjointLieDeriv 0 x f v = B.lact x (f v) := by
  simp [coadjointLieDeriv_apply]

/-- The coadjoint Lie derivative `B.coadjointLieDeriv` is additive in the acting element `x`. -/
@[simp]
theorem coadjointLieDeriv_add (B : LeibnizBimodule R L M) (n : ℕ) (x y : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M) :
    B.coadjointLieDeriv n (x + y) f =
      B.coadjointLieDeriv n x f + B.coadjointLieDeriv n y f := by
  ext v
  simp only [coadjointLieDeriv_apply, add_apply, map_add, LinearMap.add_apply,
    LeftLeibnizRing.add_lie, MultilinearMap.map_update_add, Finset.sum_add_distrib]
  abel

/-- The coadjoint Lie derivative `B.coadjointLieDeriv` is `R`-linear in the acting element `x`. -/
@[simp]
theorem coadjointLieDeriv_smul (B : LeibnizBimodule R L M) (n : ℕ) (r : R) (x : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M) :
    B.coadjointLieDeriv n (r • x) f = r • B.coadjointLieDeriv n x f := by
  ext v
  simp [coadjointLieDeriv_apply, Finset.smul_sum, smul_sub]

@[simp]
theorem coadjointLieDeriv_zero_left (B : LeibnizBimodule R L M) (n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M) :
    B.coadjointLieDeriv n (0 : L) f = 0 := by
  ext v; simp [coadjointLieDeriv_apply]

@[simp]
theorem coadjointLieDeriv_neg (B : LeibnizBimodule R L M) (n : ℕ) (x : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M) :
    B.coadjointLieDeriv n (-x) f = -B.coadjointLieDeriv n x f := by
  ext v
  simp only [coadjointLieDeriv_apply, neg_apply, map_neg, LinearMap.neg_apply,
    LeftLeibnizRing.neg_lie, MultilinearMap.map_update_neg, Finset.sum_neg_distrib]
  abel

@[simp]
theorem coadjointLieDeriv_sub (B : LeibnizBimodule R L M) (n : ℕ) (x y : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M) :
    B.coadjointLieDeriv n (x - y) f =
      B.coadjointLieDeriv n x f - B.coadjointLieDeriv n y f := by
  rw [sub_eq_add_neg, coadjointLieDeriv_add, coadjointLieDeriv_neg, ← sub_eq_add_neg]

end CochainsAndOperators

/-! ### Section 2: Cartan Calculus on the Loday–Pirashvili Cochain Complex -/

section CartanCalculus

variable {R : Type u} {L : Type v} {M : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup M] [Module R M]

/-- Lie–insertion commutator identity `θ_x (ι_y f) - ι_y (θ_x f) = ι_{⁅x, y⁆} f`. -/
theorem coadjointLieDeriv_leibnizInterior (B : LeibnizBimodule R L M) (n : ℕ) (x y : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M) :
    B.coadjointLieDeriv n x (leibnizInterior R y f) -
      leibnizInterior R y (B.coadjointLieDeriv (n + 1) x f) =
      leibnizInterior R ⁅x, y⁆ f := by
  ext v
  simp only [sub_apply, coadjointLieDeriv_apply, leibnizInterior_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.update_cons_zero, Fin.cons_succ, Fin.cons_update]
  abel

/-- Rearranged Lie–insertion identity `ι_y (θ_x f) = θ_x (ι_y f) - ι_{⁅x, y⁆} f`. -/
theorem leibnizInterior_coadjointLieDeriv (B : LeibnizBimodule R L M) (n : ℕ) (x y : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M) :
    leibnizInterior R y (B.coadjointLieDeriv (n + 1) x f) =
      B.coadjointLieDeriv n x (leibnizInterior R y f) - leibnizInterior R ⁅x, y⁆ f := by
  rw [← B.coadjointLieDeriv_leibnizInterior n x y f, sub_sub_cancel]

/-- Coadjoint representation commutator identity
`θ_x (θ_y f) - θ_y (θ_x f) = θ_{⁅x, y⁆} f` in every degree `n ≥ 0`. -/
theorem coadjointLieDeriv_commutator (B : LeibnizBimodule R L M) (n : ℕ) :
    ∀ (x y : L) (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M),
      B.coadjointLieDeriv n x (B.coadjointLieDeriv n y f) -
        B.coadjointLieDeriv n y (B.coadjointLieDeriv n x f) =
        B.coadjointLieDeriv n ⁅x, y⁆ f := by
  induction n with
  | zero =>
    intro x y f; ext v
    simp only [sub_apply, coadjointLieDeriv_zero_apply, B.lact_lact x y (f v)]
    abel
  | succ n ih =>
    intro x y f
    refine ext_of_leibnizInterior fun z ↦ ?_
    simp only [map_sub, leibnizInterior_coadjointLieDeriv, ← ih x y (leibnizInterior R z f)]
    have hleib : leibnizInterior R ⁅⁅x, y⁆, z⁆ f =
        leibnizInterior R ⁅x, ⁅y, z⁆⁆ f - leibnizInterior R ⁅y, ⁅x, z⁆⁆ f := by
      rw [← leibnizInterior_sub]
      exact congrArg (fun u ↦ leibnizInterior R u f) (eq_sub_of_add_eq (leibniz_lie x y z).symm)
    rw [hleib]
    abel

/-- Cartan's magic homotopy formula `ι_x (δ^{n+1} f) + δ^n (ι_x f) = θ_x f` on multilinear
Leibniz `(n + 1)`-cochains (`n ≥ 0`). -/
theorem leibnizInterior_coboundary_add_coboundary_leibnizInterior
    (B : LeibnizBimodule R L M) (n : ℕ) (x : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M) :
    leibnizInterior R x (B.coboundary (n + 1) f) +
      B.coboundary n (leibnizInterior R x f) =
      B.coadjointLieDeriv (n + 1) x f := by
  ext v
  simp only [add_apply, leibnizInterior_apply, coboundary_apply, coadjointLieDeriv_apply]
  set w : Fin (n + 2) → L := Fin.cons x v
  have hL : (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • B.lact (w i.castSucc)
      (f (i.castSucc.removeNth w))) =
      B.lact x (f v) - ∑ i : Fin n, (-1 : ℤ) ^ i.val •
        B.lact (v i.castSucc) (f (Fin.cons x (i.castSucc.removeNth v))) := by
    rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp [w]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpow : (-1 : ℤ) ^ (i.val + 1) = -((-1 : ℤ) ^ i.val) := by
        rw [pow_succ, mul_neg_one]
      simp only [w, Fin.val_succ, Fin.castSucc_succ, Fin.cons_succ, Fin.removeNth_succ_cons, hpow,
        neg_smul]
  have hR : (-1 : ℤ) ^ (n + 2) • B.ract (f (Fin.init w)) (w (Fin.last (n + 1))) =
      -((-1 : ℤ) ^ (n + 1) • B.ract (f (Fin.cons x (Fin.init v))) (v (Fin.last n))) := by
    have hpow : (-1 : ℤ) ^ (n + 2) = -((-1 : ℤ) ^ (n + 1)) := by
      rw [pow_succ, mul_neg_one]
    have hinit : Fin.init w = Fin.cons x (Fin.init v) := by
      simp [w]
    simp [w, hinit, hpow]
  have hB : (∑ i : Fin (n + 1), ∑ j ∈ Finset.Ici i,
      (-1 : ℤ) ^ (i.val + 1) •
        f (Function.update (i.castSucc.removeNth w) j ⁅w i.castSucc, w j.succ⁆)) =
      (-∑ j : Fin (n + 1), f (Function.update v j ⁅x, v j⁆)) -
      ∑ i : Fin n, ∑ j ∈ Finset.Ici i,
        (-1 : ℤ) ^ (i.val + 1) •
          f (Fin.cons x (Function.update (i.castSucc.removeNth v) j
            ⁅v i.castSucc, v j.succ⁆)) := by
    rw [Fin.sum_univ_succ, sub_eq_add_neg]
    congr 1
    · have hIci : Finset.Ici (0 : Fin (n + 1)) = Finset.univ := by ext j; simp
      rw [hIci, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [w]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_Ici_succ, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : (-1 : ℤ) ^ (i.val + 1 + 1) = -((-1 : ℤ) ^ (i.val + 1)) := by
        rw [pow_succ, mul_neg_one]
      simp only [w, Fin.val_succ, Fin.castSucc_succ, Fin.cons_succ, Fin.removeNth_succ_cons,
        Fin.cons_update, hpow, neg_smul]
  rw [hL, hR, hB]
  abel

/-- Rearranged Cartan homotopy formula `ι_x (δ^{n+1} f) = θ_x f - δ^n (ι_x f)`. -/
theorem leibnizInterior_coboundary_succ (B : LeibnizBimodule R L M) (n : ℕ) (x : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M) :
    leibnizInterior R x (B.coboundary (n + 1) f) =
      B.coadjointLieDeriv (n + 1) x f - B.coboundary n (leibnizInterior R x f) :=
  eq_sub_of_add_eq (B.leibnizInterior_coboundary_add_coboundary_leibnizInterior n x f)

/-- Degree-`0` insertion formula `(ι_x (δ^0 f_0))(v) = -B.ract (f_0 0) x`. -/
theorem leibnizInterior_coboundary_zero_apply (B : LeibnizBimodule R L M) (x : L)
    (f₀ : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) M) (v : Fin 0 → L) :
    leibnizInterior R x (B.coboundary 0 f₀) v = -B.ract (f₀ 0) x := by
  rw [leibnizInterior_apply, coboundary_zero_apply, Fin.cons_zero]

/-- Degree-`0` Cartan identity `θ_x (δ^0 f_0) = δ^0 (ι_x (δ^0 f_0))`. -/
theorem coadjointLieDeriv_one_coboundary_zero_eq_coboundary_zero_leibnizInterior
    (B : LeibnizBimodule R L M) (x : L) (f₀ : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) M) :
    B.coadjointLieDeriv 1 x (B.coboundary 0 f₀) =
      B.coboundary 0 (leibnizInterior R x (B.coboundary 0 f₀)) := by
  ext v
  rw [coadjointLieDeriv_apply, coboundary_zero_apply, coboundary_zero_apply,
    leibnizInterior_coboundary_zero_apply, Fin.sum_univ_one]
  have h0 : Function.update v (0 : Fin 1) ⁅x, v 0⁆ 0 = ⁅x, v 0⁆ := rfl
  simp only [coboundary_zero_apply, h0, map_neg, LinearMap.neg_apply, neg_neg,
    B.ract_lie x (v 0) (f₀ 0)]
  abel

/-- Degree-`0` coboundary equivariance `θ_x (δ^0 f_0) = δ^0 (θ_x f_0)`. -/
theorem coadjointLieDeriv_one_coboundary_zero_eq_coboundary_zero_coadjointLieDeriv
    (B : LeibnizBimodule R L M) (x : L) (f₀ : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) M) :
    B.coadjointLieDeriv 1 x (B.coboundary 0 f₀) =
      B.coboundary 0 (B.coadjointLieDeriv 0 x f₀) := by
  ext v
  rw [coadjointLieDeriv_apply, coboundary_zero_apply, coboundary_zero_apply,
    coadjointLieDeriv_zero_apply, Fin.sum_univ_one]
  have h0 : Function.update v (0 : Fin 1) ⁅x, v 0⁆ 0 = ⁅x, v 0⁆ := rfl
  simp only [coboundary_zero_apply, h0, map_neg, B.lact_ract x (v 0) (f₀ 0)]
  abel

/-- Equivariance of the Loday–Pirashvili coboundary under the coadjoint Lie derivative:
`θ_x (δ^n f) = δ^n (θ_x f)` in every degree `n ≥ 0`. -/
theorem coadjointLieDeriv_coboundary (B : LeibnizBimodule R L M) (n : ℕ) :
    ∀ (x : L) (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M),
      B.coadjointLieDeriv (n + 1) x (B.coboundary n f) =
        B.coboundary n (B.coadjointLieDeriv n x f) := by
  induction n with
  | zero =>
    intro x f
    exact B.coadjointLieDeriv_one_coboundary_zero_eq_coboundary_zero_coadjointLieDeriv x f
  | succ n ih =>
    intro x f
    refine ext_of_leibnizInterior fun y ↦ ?_
    rw [leibnizInterior_coadjointLieDeriv, leibnizInterior_coboundary_succ,
      leibnizInterior_coboundary_succ, leibnizInterior_coboundary_succ, map_sub, ih x,
      ← B.coadjointLieDeriv_commutator (n + 1) x y f,
      ← B.coadjointLieDeriv_leibnizInterior n x y f, map_sub]
    abel

/-- Double-insertion expansion of `δ^{n+2} f` in terms of `θ` and `δ^n`. -/
theorem leibnizInterior_leibnizInterior_coboundary (B : LeibnizBimodule R L M) (n : ℕ)
    (x y : L) (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ L) M) :
    leibnizInterior R y (leibnizInterior R x (B.coboundary (n + 2) f)) =
      B.coadjointLieDeriv (n + 1) x (leibnizInterior R y f) - leibnizInterior R ⁅x, y⁆ f -
        B.coadjointLieDeriv (n + 1) y (leibnizInterior R x f) +
        B.coboundary n (leibnizInterior R y (leibnizInterior R x f)) := by
  rw [B.leibnizInterior_coboundary_succ (n + 1) x f, map_sub,
    B.leibnizInterior_coadjointLieDeriv (n + 1) x y f,
    B.leibnizInterior_coboundary_succ n y (leibnizInterior R x f)]
  abel

end CartanCalculus

end LeibnizBimodule
