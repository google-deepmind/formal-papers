module

public import PaperLib.RingTheory.HochschildCohomology.Defs
public import PaperLib.RingTheory.Homological.HochschildCohomology.BimoduleCohomology
public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.RingTheory.HochschildCohomology.Coboundary

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Hochschild Differential and Graded Cohomology Algebra

This file equips `RingTheory.HochschildComplex R Λ` with the Koszul-signed Hochschild
differential `RingTheory.hochschildDifferential R Λ`, proves that it defines a differential graded
`R`-algebra (`RingTheory.isDGAlgebra_hochschildComplex`), constructs the graded Hochschild
cohomology algebra `RingTheory.HochschildCohomology R Λ` along with its degreewise API
`RingTheory.HochschildCohomologyDeg R Λ n`, and bridges both to the canonical bimodule cohomology
`PaperLib.HochschildCohomology.BimoduleCohomology R Λ Λ n`.

## Sign convention

The degree-`n` differential `hochschildCoboundaryDeg R Λ n` is `(-1) ^ (n + 1)` times
`TauCeti.hochschildBimoduleCoboundary R Λ Λ n`, yielding the sign-free graded Leibniz rule
`d (x * y) = d x * y + (-1) ^ |x| • (x * d y)`.

## Main definitions

* `RingTheory.hochschildCoboundaryDeg`, `RingTheory.hochschildDifferential`: the Hochschild
  differential in degree `n` and on the full complex.
* `RingTheory.hochschildCoboundariesDeg`: submodule of degree-`n` coboundaries, factored onto
  `PaperLib.HochschildCohomology.BimoduleCoboundaries R Λ Λ n`.
* `RingTheory.HochschildCohomology`, `RingTheory.hochschildCohomologyGrading`,
  `RingTheory.HochschildCohomologyDeg`: the graded cohomology algebra and its degree-`n` modules.
* `RingTheory.HochschildCohomology.mkDeg`, `RingTheory.HochschildCohomology.gradingEquivDeg`,
  `RingTheory.HochschildCohomology.degEquivBimoduleCohomology`,
  `RingTheory.HochschildCohomology.gradingEquivBimoduleCohomology`:
  homogeneous cohomology classes and identifications with `HochschildCohomologyDeg` and
  `PaperLib.HochschildCohomology.BimoduleCohomology`.

## Main results

* `RingTheory.hochschildCoboundaryDeg_apply`, `RingTheory.hochschildCoboundaryDeg_comp`,
  `RingTheory.hochschildCoboundaryDeg_cupProduct`: explicit formula, square-zero, and graded
  Leibniz rule for the degreewise coboundary.
* `RingTheory.hochschildDifferential_of_mul_of`, `RingTheory.isDGAlgebra_hochschildComplex`: the
  Hochschild cochain complex is a differential graded `R`-algebra.
* `RingTheory.HochschildCohomology.mkDeg_mem_grading`,
  `RingTheory.HochschildCohomology.mkDeg_eq_zero_iff`,
  `RingTheory.HochschildCohomology.mkDeg_one`, `RingTheory.HochschildCohomology.mkDeg_cupProduct`,
  `RingTheory.HochschildCohomology.exists_mkDeg_of_mem_grading`,
  `RingTheory.HochschildCohomology.eq_zero_of_mem_grading_negSucc`: homogeneous class API.

## References

* Kai Wang, Guodong Zhou, *A Symmetric Counterexample to the Snashall--Solberg Conjecture*,
  arXiv:2608.17706 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace RingTheory

section Differential

section TupleHelpers

variable {Λ : Type*}

private theorem tail_comp_natAdd {m n : ℕ} (a : Fin (m + n + 1) → Λ) :
    Fin.tail a ∘ Fin.natAdd m =
      (a ∘ Fin.cast (Nat.add_right_comm m 1 n)) ∘ Fin.natAdd (m + 1) := by
  funext k; exact congrArg a (Fin.ext (by simp; omega))

private theorem contractNth_castAdd_comp_castAdd [Mul Λ] {m n : ℕ} (j : Fin m)
    (a : Fin (m + n + 1) → Λ) :
    Fin.contractNth (Fin.castAdd n j).castSucc (· * ·) a ∘ Fin.castAdd n =
      Fin.contractNth j.castSucc (· * ·)
        (a ∘ Fin.cast (Nat.add_right_comm m 1 n) ∘ Fin.castAdd n) := by
  funext k
  rcases lt_trichotomy (k : ℕ) j with h | h | h
  · rw [Function.comp_apply, Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h),
      Fin.contractNth_apply_of_lt _ _ _ _ h]; rfl
  · rw [Function.comp_apply, Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h),
      Fin.contractNth_apply_of_eq _ _ _ _ h]; rfl
  · rw [Function.comp_apply, Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h),
      Fin.contractNth_apply_of_gt _ _ _ _ h]; rfl

private theorem contractNth_castAdd_comp_natAdd [Mul Λ] {m n : ℕ} (j : Fin m)
    (a : Fin (m + n + 1) → Λ) :
    Fin.contractNth (Fin.castAdd n j).castSucc (· * ·) a ∘ Fin.natAdd m =
      (a ∘ Fin.cast (Nat.add_right_comm m 1 n)) ∘ Fin.natAdd (m + 1) := by
  funext k
  have hgt : ((Fin.castAdd n j).castSucc : ℕ) < (Fin.natAdd m k : ℕ) := by simp; omega
  rw [Function.comp_apply, Fin.contractNth_apply_of_gt _ _ _ _ hgt]
  exact congrArg a (Fin.ext (by simp; omega))

private theorem contractNth_natAdd_comp_castAdd [Mul Λ] {m n : ℕ} (j : Fin n)
    (a : Fin (m + n + 1) → Λ) :
    Fin.contractNth (Fin.natAdd m j).castSucc (· * ·) a ∘ Fin.castAdd n =
      a ∘ Fin.castAdd (n + 1) := by
  funext k
  have hlt : (Fin.castAdd n k : ℕ) < ((Fin.natAdd m j).castSucc : ℕ) := by simp; omega
  rw [Function.comp_apply, Fin.contractNth_apply_of_lt _ _ _ _ hlt]; rfl

private theorem contractNth_natAdd_comp_natAdd [Mul Λ] {m n : ℕ} (j : Fin n)
    (a : Fin (m + n + 1) → Λ) :
    Fin.contractNth (Fin.natAdd m j).castSucc (· * ·) a ∘ Fin.natAdd m =
      Fin.contractNth j.castSucc (· * ·) (a ∘ Fin.natAdd m) := by
  funext k
  rcases lt_trichotomy (k : ℕ) j with h | h | h
  · rw [Function.comp_apply, Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h),
      Fin.contractNth_apply_of_lt _ _ _ _ h]; rfl
  · rw [Function.comp_apply, Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h),
      Fin.contractNth_apply_of_eq _ _ _ _ h]; rfl
  · rw [Function.comp_apply, Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h),
      Fin.contractNth_apply_of_gt _ _ _ _ h]; rfl

private theorem negOnePow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  obtain ⟨k, hk⟩ := h
  have ha : (-1 : ℤ) ^ (a + b) = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℤ) ^ a = (-1 : ℤ) ^ a * ((-1 : ℤ) ^ b * (-1 : ℤ) ^ b) := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
    _ = (-1 : ℤ) ^ (a + b) * (-1 : ℤ) ^ b := by rw [← mul_assoc, ← pow_add]
    _ = (-1 : ℤ) ^ b := by rw [ha, one_mul]

end TupleHelpers

variable (R Λ : Type*) [CommRing R] [Ring Λ] [Algebra R Λ]

/-- The Hochschild coboundary in degree `n`, scaled by `(-1) ^ (n + 1)` so that the total
differential on `HochschildComplex R Λ` satisfies `d (a * b) = d a * b + (-1)^|a| (a * d b)`. -/
def hochschildCoboundaryDeg (n : ℕ) :
    HochschildCochain R Λ n →ₗ[R] HochschildCochain R Λ (n + 1) :=
  ((-1 : ℤ) ^ (n + 1)) •
    ((HochschildCochain.linearEquivMultilinear R Λ (n + 1)).symm.toLinearMap ∘ₗ
      TauCeti.hochschildBimoduleCoboundary R Λ Λ n ∘ₗ
      (HochschildCochain.linearEquivMultilinear R Λ n).toLinearMap)

variable {R Λ}

/-- Explicit formula for `hochschildCoboundaryDeg R Λ n f` on an `(n + 1)`-tuple `a`. -/
theorem hochschildCoboundaryDeg_apply {n : ℕ} (f : HochschildCochain R Λ n)
    (a : Fin (n + 1) → Λ) :
    hochschildCoboundaryDeg R Λ n f a =
      (-1 : ℤ) ^ (n + 1) • (a 0 * f (Fin.tail a)) +
        (∑ j : Fin n, (-1 : ℤ) ^ (n - (j : ℕ)) • f (Fin.contractNth j.castSucc (· * ·) a)) +
        f (Fin.init a) * a (Fin.last n) := by
  rw [hochschildCoboundaryDeg, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        HochschildCochain.linearEquivMultilinear_apply,
    HochschildCochain.linearEquivMultilinear_symm_apply, HochschildCochain.zsmul_apply,
    HochschildCochain.ofMultilinearMap_apply,
    TauCeti.hochschildBimoduleCoboundary_apply_eq_add_sum_add]
  simp only [smul_add, smul_eq_mul, op_smul_eq_mul, Finset.smul_sum,
    HochschildCochain.coe_toMultilinearMap]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← pow_add]; congr 1
    exact negOnePow_eq_of_even_add ⟨n + 1, by have := j.isLt; omega⟩
  · rw [smul_smul, ← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by omega, pow_mul]; norm_num

/-- The degreewise Hochschild coboundary squares to zero. -/
@[simp]
theorem hochschildCoboundaryDeg_hochschildCoboundaryDeg {n : ℕ}
    (f : HochschildCochain R Λ n) :
    hochschildCoboundaryDeg R Λ (n + 1) (hochschildCoboundaryDeg R Λ n f) = 0 := by
  apply HochschildCochain.ext_apply; intro a
  simp only [hochschildCoboundaryDeg, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, HochschildCochain.linearEquivMultilinear_apply,
    HochschildCochain.linearEquivMultilinear_symm_apply, HochschildCochain.zsmul_apply,
    HochschildCochain.ofMultilinearMap_apply, HochschildCochain.zero_apply]
  have hsmul :
      ((-1 : ℤ) ^ (n + 1) •
        HochschildCochain.ofMultilinearMap
          (TauCeti.hochschildBimoduleCoboundary R Λ Λ n f.toMultilinearMap)).toMultilinearMap =
        (-1 : ℤ) ^ (n + 1) •
          TauCeti.hochschildBimoduleCoboundary R Λ Λ n f.toMultilinearMap := by
    ext b
    simp [HochschildCochain.coe_toMultilinearMap]
  rw [hsmul, map_zsmul, _root_.smul_apply,
    TauCeti.hochschildBimoduleCoboundary_hochschildBimoduleCoboundary, _root_.zero_apply,
    smul_zero, smul_zero]

/-- The degreewise Hochschild coboundary squares to zero as a composite of linear maps. -/
theorem hochschildCoboundaryDeg_comp (n : ℕ) :
    hochschildCoboundaryDeg R Λ (n + 1) ∘ₗ hochschildCoboundaryDeg R Λ n = 0 :=
  LinearMap.ext hochschildCoboundaryDeg_hochschildCoboundaryDeg

private theorem toMultilinearMap_hochschildCoboundaryDeg {n : ℕ}
    (f : HochschildCochain R Λ n) :
    (hochschildCoboundaryDeg R Λ n f).toMultilinearMap =
      (-1 : ℤ) ^ (n + 1) •
        TauCeti.hochschildBimoduleCoboundary R Λ Λ n f.toMultilinearMap := by
  ext a
  simp [hochschildCoboundaryDeg]

private theorem hochschildCoboundaryDeg_eq_zero_iff_bimodule {n : ℕ}
    (f : HochschildCochain R Λ n) :
    hochschildCoboundaryDeg R Λ n f = 0 ↔
      TauCeti.hochschildBimoduleCoboundary R Λ Λ n f.toMultilinearMap = 0 := by
  constructor
  · intro h
    have h0 := congrArg (((-1 : ℤ) ^ (n + 1)) • ·)
      (congrArg HochschildCochain.toMultilinearMap h)
    have hzero : (0 : HochschildCochain R Λ (n + 1)).toMultilinearMap = 0 := rfl
    rw [toMultilinearMap_hochschildCoboundaryDeg, hzero, smul_zero, smul_smul, ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h0
    exact h0
  · intro h
    apply HochschildCochain.toMultilinearMap_injective
    have hzero : (0 : HochschildCochain R Λ (n + 1)).toMultilinearMap = 0 := rfl
    rw [toMultilinearMap_hochschildCoboundaryDeg, h, smul_zero, hzero]

/-- Coboundary of a degree-zero cochain `x`. -/
theorem hochschildCoboundaryDeg_constOfIsEmpty (x : Λ) (a : Fin 1 → Λ) :
    hochschildCoboundaryDeg R Λ 0 (HochschildCochain.constOfIsEmpty R Λ x) a =
      x * a 0 - a 0 * x := by
  rw [hochschildCoboundaryDeg_apply, Fin.sum_univ_zero, add_zero]
  simp [sub_eq_add_neg, add_comm]

/-- A degree-zero cochain is a cocycle iff its value lies in the center of `Λ`. -/
theorem hochschildCoboundaryDeg_constOfIsEmpty_eq_zero_iff (x : Λ) :
    hochschildCoboundaryDeg R Λ 0 (HochschildCochain.constOfIsEmpty R Λ x) = 0 ↔
      x ∈ Subalgebra.center R Λ := by
  rw [hochschildCoboundaryDeg_eq_zero_iff_bimodule]
  have hconst : (HochschildCochain.constOfIsEmpty R Λ x).toMultilinearMap =
      MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ Λ) x := by
    ext a; simp
  rw [hconst, TauCeti.hochschildBimoduleCoboundary_constOfIsEmpty_eq_zero_iff,
    Subalgebra.mem_center_iff]
  simp only [smul_eq_mul, op_smul_eq_mul, eq_comm]

/-- Coboundary of a degree-one cochain `φ : Λ →ₗ[R] Λ`. -/
theorem hochschildCoboundaryDeg_ofSubsingleton (φ : Λ →ₗ[R] Λ) (a : Fin 2 → Λ) :
    hochschildCoboundaryDeg R Λ 1 (HochschildCochain.ofSubsingleton R Λ φ) a =
      a 0 * φ (a 1) - φ (a 0 * a 1) + φ (a 0) * a 1 := by
  rw [hochschildCoboundaryDeg_apply, Fin.sum_univ_one]
  simp [Fin.tail, Fin.init, Fin.contractNth_apply_of_eq (0 : Fin 2) (· * ·) a 0 rfl,
    sub_eq_add_neg]

/-- A degree-one cochain is a cocycle iff it satisfies the associative Leibniz rule. -/
theorem hochschildCoboundaryDeg_ofSubsingleton_eq_zero_iff (φ : Λ →ₗ[R] Λ) :
    hochschildCoboundaryDeg R Λ 1 (HochschildCochain.ofSubsingleton R Λ φ) = 0 ↔
      ∀ x y : Λ, φ (x * y) = x * φ y + φ x * y := by
  rw [hochschildCoboundaryDeg_eq_zero_iff_bimodule]
  have hsub : (HochschildCochain.ofSubsingleton R Λ φ).toMultilinearMap =
      MultilinearMap.ofSubsingleton (RingHom.id R) Λ Λ (0 : Fin 1) φ := by
    ext a; simp
  rw [hsub, TauCeti.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff]
  simp only [smul_eq_mul, op_smul_eq_mul]

/-- The degreewise Hochschild coboundary satisfies the graded Leibniz rule with respect to the cup
product. -/
theorem hochschildCoboundaryDeg_cupProduct {m n : ℕ} (f : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) (a : Fin (m + n + 1) → Λ) :
    hochschildCoboundaryDeg R Λ (m + n) (f.cupProduct g) a =
      (hochschildCoboundaryDeg R Λ m f).cupProduct g (a ∘ Fin.cast (Nat.add_right_comm m 1 n)) +
        (m : ℤ).negOnePow • (f.cupProduct (hochschildCoboundaryDeg R Λ n g)) a := by
  have hb0 : ((a ∘ Fin.cast (Nat.add_right_comm m 1 n)) ∘ Fin.castAdd n) 0 = a 0 :=
    congrArg a (Fin.ext (by simp))
  have hblast : ((a ∘ Fin.cast (Nat.add_right_comm m 1 n)) ∘ Fin.castAdd n) (Fin.last m) =
      a (Fin.natAdd m (0 : Fin (n + 1))) := congrArg a (Fin.ext (by simp))
  have hb_nat : (a ∘ Fin.cast (Nat.add_right_comm m 1 n)) ∘ Fin.natAdd (m + 1) =
      Fin.tail a ∘ Fin.natAdd m := (tail_comp_natAdd a).symm
  have htail_cast : Fin.tail ((a ∘ Fin.cast (Nat.add_right_comm m 1 n)) ∘ Fin.castAdd n) =
      Fin.tail a ∘ Fin.castAdd n := rfl
  have hinit_a : Fin.init a ∘ Fin.castAdd n = a ∘ Fin.castAdd (n + 1) := rfl
  have hinit_na : Fin.init a ∘ Fin.natAdd m = Fin.init (a ∘ Fin.natAdd m) := rfl
  have hinit_b : Fin.init ((a ∘ Fin.cast (Nat.add_right_comm m 1 n)) ∘ Fin.castAdd n) =
      a ∘ Fin.castAdd (n + 1) := rfl
  have htail_a : Fin.tail (a ∘ Fin.natAdd m) = Fin.tail a ∘ Fin.natAdd m := by
    funext k; exact congrArg a (Fin.ext (by simp; omega))
  rw [hochschildCoboundaryDeg_apply]
  simp only [HochschildCochain.cupProduct_apply, mul_smul_comm, smul_mul_assoc, smul_smul,
    ← pow_add, Fin.sum_univ_add, hinit_a, hinit_na, Fin.val_castAdd, Fin.val_natAdd]
  conv_rhs =>
    rw [hochschildCoboundaryDeg_apply, hochschildCoboundaryDeg_apply,
      Units.smul_def, Int.coe_negOnePow_natCast]
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_add, Finset.smul_sum,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, hb0, htail_cast, hb_nat,
      hblast, hinit_b, htail_a, Function.comp_apply, Fin.natAdd_last]
  have hmid :
      (-1 : ℤ) ^ (m + n + 1 + m * n) •
          (a 0 * (f (Fin.tail a ∘ Fin.castAdd n) * g (Fin.tail a ∘ Fin.natAdd m))) =
        (-1 : ℤ) ^ (m * n + 1 * n + (m + 1)) •
          (a 0 * f (Fin.tail a ∘ Fin.castAdd n) * g (Fin.tail a ∘ Fin.natAdd m)) := by
    rw [mul_assoc]; congr 1; exact negOnePow_eq_of_even_add ⟨m * n + m + n + 1, by ring⟩
  have hlast_eq :
      (-1 : ℤ) ^ (m * n) •
          (f (a ∘ Fin.castAdd (n + 1)) * g (Fin.init (a ∘ Fin.natAdd m)) * a (Fin.last (m + n))) =
        (-1 : ℤ) ^ (m + (m * n + m * 1)) •
          (f (a ∘ Fin.castAdd (n + 1)) *
            (g (Fin.init (a ∘ Fin.natAdd m)) * a (Fin.last (m + n)))) := by
    rw [mul_assoc]; congr 1; exact negOnePow_eq_of_even_add ⟨m * n + m, by ring⟩
  have hsum1 :
      (∑ x : Fin m, (-1 : ℤ) ^ (m + n - (x : ℕ) + m * n) •
        (f (Fin.contractNth (Fin.castAdd n x).castSucc (· * ·) a ∘ Fin.castAdd n) *
          g (Fin.contractNth (Fin.castAdd n x).castSucc (· * ·) a ∘ Fin.natAdd m))) =
        ∑ x : Fin m, (-1 : ℤ) ^ (m * n + 1 * n + (m - (x : ℕ))) •
          (f (Fin.contractNth x.castSucc (· * ·)
            ((a ∘ Fin.cast (Nat.add_right_comm m 1 n)) ∘ Fin.castAdd n)) *
              g (Fin.tail a ∘ Fin.natAdd m)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [contractNth_castAdd_comp_castAdd, contractNth_castAdd_comp_natAdd, hb_nat]
      congr 1
      rw [show m + n - (j : ℕ) = (m - (j : ℕ)) + n by have := j.isLt; omega]
      exact negOnePow_eq_of_even_add ⟨m * n + (m - (j : ℕ)) + n, by ring⟩
  have hsum2 :
      (∑ x : Fin n, (-1 : ℤ) ^ (m + n - (m + (x : ℕ)) + m * n) •
        (f (Fin.contractNth (Fin.natAdd m x).castSucc (· * ·) a ∘ Fin.castAdd n) *
          g (Fin.contractNth (Fin.natAdd m x).castSucc (· * ·) a ∘ Fin.natAdd m))) =
        ∑ x : Fin n, (-1 : ℤ) ^ (m + (m * n + m * 1 + (n - (x : ℕ)))) •
          (f (a ∘ Fin.castAdd (n + 1)) *
            g (Fin.contractNth x.castSucc (· * ·) (a ∘ Fin.natAdd m))) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [contractNth_natAdd_comp_castAdd, contractNth_natAdd_comp_natAdd]
      congr 1
      rw [show m + n - (m + (j : ℕ)) = n - (j : ℕ) by omega]
      exact negOnePow_eq_of_even_add ⟨m * n + m + (n - (j : ℕ)), by ring⟩
  have hcancel :
      (-1 : ℤ) ^ (m * n + 1 * n) •
          (f (a ∘ Fin.castAdd (n + 1)) * a (Fin.natAdd m (0 : Fin (n + 1))) *
            g (Fin.tail a ∘ Fin.natAdd m)) +
        (-1 : ℤ) ^ (m + (m * n + m * 1 + (n + 1))) •
          (f (a ∘ Fin.castAdd (n + 1)) *
            (a (Fin.natAdd m (0 : Fin (n + 1))) * g (Fin.tail a ∘ Fin.natAdd m))) = 0 := by
    rw [mul_assoc (f _)]
    have hexp : (-1 : ℤ) ^ (m + (m * n + m * 1 + (n + 1))) = -((-1 : ℤ) ^ (m * n + 1 * n)) := by
      rw [show m + (m * n + m * 1 + (n + 1)) = (m * n + 1 * n) + 2 * m + 1 by ring,
        pow_succ, pow_add, show (-1 : ℤ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num,
        mul_one, mul_neg_one]
    rw [hexp, neg_smul, add_neg_cancel]
  rw [hmid, hlast_eq, hsum1, hsum2]
  refine (add_zero _).symm.trans ?_
  rw [← hcancel]
  abel

private theorem complex_of_eq_of_eq_comp_cast {m k : ℕ} (h : m = k)
    (x : HochschildCochain R Λ m) (y : HochschildCochain R Λ k)
    (hxy : ∀ a : Fin k → Λ, x (a ∘ Fin.cast h) = y a) :
    HochschildComplex.of R Λ m x = HochschildComplex.of R Λ k y := by
  subst h; congr 1; exact HochschildCochain.ext_apply hxy

variable (R Λ)

/-- The Hochschild differential `d : HochschildComplex R Λ →ₗ[R] HochschildComplex R Λ`,
acting on degree-`n` cochains via `hochschildCoboundaryDeg R Λ n`. -/
noncomputable def hochschildDifferential : HochschildComplex R Λ →ₗ[R] HochschildComplex R Λ :=
  DirectSum.toModule R ℕ (HochschildComplex R Λ) fun n ↦
    (HochschildComplex.of R Λ (n + 1)).comp (hochschildCoboundaryDeg R Λ n)

variable {R Λ}

@[simp] theorem hochschildDifferential_of (n : ℕ) (f : HochschildCochain R Λ n) :
    hochschildDifferential R Λ (HochschildComplex.of R Λ n f) =
      HochschildComplex.of R Λ (n + 1) (hochschildCoboundaryDeg R Λ n f) := by
  rw [hochschildDifferential, HochschildComplex.of_def]
  exact DirectSum.toModule_lof R n f

/-- The Hochschild differential satisfies the graded Leibniz rule on products of homogeneous
elements. -/
theorem hochschildDifferential_of_mul_of {m n : ℕ} (f : HochschildCochain R Λ m)
    (g : HochschildCochain R Λ n) :
    hochschildDifferential R Λ (HochschildComplex.of R Λ m f * HochschildComplex.of R Λ n g) =
      hochschildDifferential R Λ (HochschildComplex.of R Λ m f) * HochschildComplex.of R Λ n g +
        (m : ℤ).negOnePow •
          (HochschildComplex.of R Λ m f *
            hochschildDifferential R Λ (HochschildComplex.of R Λ n g)) := by
  simp only [HochschildComplex.of_mul_of, hochschildDifferential_of]
  have h1 :
      HochschildComplex.of R Λ ((m + 1) + n) ((hochschildCoboundaryDeg R Λ m f).cupProduct g) =
        HochschildComplex.of R Λ (m + n + 1)
          ⟨MultilinearMap.domDomCongr (finCongr (Nat.add_right_comm m 1 n))
            ((hochschildCoboundaryDeg R Λ m f).cupProduct g).toMultilinearMap⟩ := by
    refine complex_of_eq_of_eq_comp_cast (Nat.add_right_comm m 1 n) _ _ fun a ↦ ?_
    change ((hochschildCoboundaryDeg R Λ m f).cupProduct g)
        (a ∘ Fin.cast (Nat.add_right_comm m 1 n)) =
      ((hochschildCoboundaryDeg R Λ m f).cupProduct g)
        (a ∘ finCongr (Nat.add_right_comm m 1 n))
    congr 1
  let rhs2 : HochschildCochain R Λ (m + n + 1) :=
    f.cupProduct (hochschildCoboundaryDeg R Λ n g)
  change _ = HochschildComplex.of R Λ ((m + 1) + n) _ +
    (m : ℤ).negOnePow • HochschildComplex.of R Λ (m + n + 1) rhs2
  rw [h1, Units.smul_def, ← map_zsmul, ← map_add]
  congr 1
  apply HochschildCochain.ext_apply; intro a
  simpa [rhs2, MultilinearMap.domDomCongr, Units.smul_def, Function.comp_def] using
    hochschildCoboundaryDeg_cupProduct f g a

/-- The Hochschild differential squares to zero. -/
@[simp] theorem hochschildDifferential_hochschildDifferential (x : HochschildComplex R Λ) :
    hochschildDifferential R Λ (hochschildDifferential R Λ x) = 0 := by
  induction x using HochschildComplex.induction_on with
  | zero => simp
  | of n f => simp
  | add x y hx hy => simp [hx, hy]

variable (R Λ)

/-- **The Hochschild cochain complex is a differential graded `R`-algebra.** -/
theorem isDGAlgebra_hochschildComplex :
    TauCeti.IsDGAlgebra (hochschildGrading R Λ) (hochschildDifferential R Λ) where
  map_mem := by
    intro p a ha
    cases p with
    | ofNat n =>
      obtain ⟨f, rfl⟩ := (mem_hochschildGrading_ofNat n).mp ha
      rw [hochschildDifferential_of]
      exact of_mem_hochschildGrading (n + 1) (hochschildCoboundaryDeg R Λ n f)
    | negSucc k => rw [hochschildGrading_negSucc, Submodule.mem_bot] at ha; simp [ha]
  sq_zero := hochschildDifferential_hochschildDifferential
  leibniz := by
    intro p a ha b
    cases p with
    | ofNat m =>
      obtain ⟨f, rfl⟩ := (mem_hochschildGrading_ofNat m).mp ha
      induction b using HochschildComplex.induction_on with
      | zero => simp
      | of n g => exact hochschildDifferential_of_mul_of f g
      | add x y hx hy => simp only [mul_add, map_add, smul_add, hx, hy]; abel
    | negSucc k => rw [hochschildGrading_negSucc, Submodule.mem_bot] at ha; simp [ha]

end Differential

section Cohomology

variable (R Λ : Type*) [CommRing R] [Ring Λ] [Algebra R Λ]

variable {R Λ}

/-- A cochain `f` is a `hochschildCoboundaryDeg` cocycle iff `f.toMultilinearMap` lies in
`PaperLib.HochschildCohomology.BimoduleCocycles R Λ Λ n`. -/
theorem mem_ker_hochschildCoboundaryDeg_iff {n : ℕ} {f : HochschildCochain R Λ n} :
    f ∈ LinearMap.ker (hochschildCoboundaryDeg R Λ n) ↔
      f.toMultilinearMap ∈ PaperLib.HochschildCohomology.BimoduleCocycles R Λ Λ n := by
  rw [LinearMap.mem_ker, hochschildCoboundaryDeg_eq_zero_iff_bimodule,
    PaperLib.HochschildCohomology.mem_bimoduleCocycles_iff]

variable (R Λ)

/-- The degree-`n` Hochschild coboundaries, factored onto the canonical bimodule coboundaries
`PaperLib.HochschildCohomology.BimoduleCoboundaries R Λ Λ n`. -/
def hochschildCoboundariesDeg (n : ℕ) : Submodule R (HochschildCochain R Λ n) :=
  (PaperLib.HochschildCohomology.BimoduleCoboundaries R Λ Λ n).comap
    (HochschildCochain.linearEquivMultilinear R Λ n).toLinearMap

variable {R Λ}

/-- A cochain lies in `hochschildCoboundariesDeg` iff its multilinear map lies in
`PaperLib.HochschildCohomology.BimoduleCoboundaries`. -/
theorem mem_hochschildCoboundariesDeg_iff {n : ℕ} {f : HochschildCochain R Λ n} :
    f ∈ hochschildCoboundariesDeg R Λ n ↔
      f.toMultilinearMap ∈ PaperLib.HochschildCohomology.BimoduleCoboundaries R Λ Λ n := by
  rw [hochschildCoboundariesDeg, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    HochschildCochain.linearEquivMultilinear_apply]

@[simp] theorem hochschildCoboundariesDeg_zero : hochschildCoboundariesDeg R Λ 0 = ⊥ := by
  simp [hochschildCoboundariesDeg]

/-- A degree-`(n + 1)` cochain is a coboundary iff it lies in the range of `δ^n`. -/
theorem mem_hochschildCoboundariesDeg_succ {n : ℕ} {f : HochschildCochain R Λ (n + 1)} :
    f ∈ hochschildCoboundariesDeg R Λ (n + 1) ↔
      ∃ g : HochschildCochain R Λ n, hochschildCoboundaryDeg R Λ n g = f := by
  rw [mem_hochschildCoboundariesDeg_iff,
    PaperLib.HochschildCohomology.mem_bimoduleCoboundaries_succ_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨(-1 : ℤ) ^ (n + 1) • HochschildCochain.ofMultilinearMap ψ, ?_⟩
    apply HochschildCochain.toMultilinearMap_injective
    have hz : ((-1 : ℤ) ^ (n + 1) • HochschildCochain.ofMultilinearMap ψ).toMultilinearMap =
        (-1 : ℤ) ^ (n + 1) • ψ := by
      ext a; simp
    rw [toMultilinearMap_hochschildCoboundaryDeg, hz, map_zsmul, smul_smul, ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, hψ]
  · rintro ⟨g, rfl⟩
    refine ⟨(-1 : ℤ) ^ (n + 1) • g.toMultilinearMap, ?_⟩
    rw [toMultilinearMap_hochschildCoboundaryDeg, map_zsmul]

/-- Every degree-`n` coboundary is a degree-`n` cocycle, factored onto
`PaperLib.HochschildCohomology.bimoduleCoboundaries_le_cocycles`. -/
theorem hochschildCoboundariesDeg_le_ker (n : ℕ) :
    hochschildCoboundariesDeg R Λ n ≤ LinearMap.ker (hochschildCoboundaryDeg R Λ n) :=
  fun _ hf ↦ mem_ker_hochschildCoboundaryDeg_iff.2
    (PaperLib.HochschildCohomology.bimoduleCoboundaries_le_cocycles R Λ Λ n
      (mem_hochschildCoboundariesDeg_iff.1 hf))

variable (R Λ)

/-- The **Hochschild cohomology algebra** `HH^*(Λ)` of an `R`-algebra `Λ`, realized as the
cohomology algebra of the differential graded algebra `HochschildComplex R Λ`. -/
abbrev HochschildCohomology := (isDGAlgebra_hochschildComplex R Λ).Cohomology

/-- The induced `ℤ`-grading on `HochschildCohomology R Λ`. -/
noncomputable abbrev hochschildCohomologyGrading :=
  (isDGAlgebra_hochschildComplex R Λ).cohomologyGrading

/-- The degree-`n` Hochschild cohomology `R`-module `HH^n(Λ)` as the quotient of `n`-cocycles by
`n`-coboundaries. -/
abbrev HochschildCohomologyDeg (n : ℕ) :=
  LinearMap.ker (hochschildCoboundaryDeg R Λ n) ⧸
    (hochschildCoboundariesDeg R Λ n).comap
      (LinearMap.ker (hochschildCoboundaryDeg R Λ n)).subtype

namespace HochschildCohomology

variable {R Λ}

private theorem coeff_zero_hochschildDifferential (x : HochschildComplex R Λ) :
    HochschildComplex.coeff R Λ 0 (hochschildDifferential R Λ x) = 0 := by
  induction x using HochschildComplex.induction_on with
  | zero => simp
  | of n f => rw [hochschildDifferential_of, HochschildComplex.coeff_of_ne (Nat.succ_ne_zero n)]
  | add x y hx hy => simp [hx, hy]

private theorem coeff_succ_hochschildDifferential (x : HochschildComplex R Λ) (n : ℕ) :
    HochschildComplex.coeff R Λ (n + 1) (hochschildDifferential R Λ x) =
      hochschildCoboundaryDeg R Λ n (HochschildComplex.coeff R Λ n x) := by
  induction x using HochschildComplex.induction_on with
  | zero => simp
  | of m f =>
    rw [hochschildDifferential_of]
    by_cases h : m = n
    · subst h; simp
    · rw [HochschildComplex.coeff_of_ne (fun hm ↦ h (Nat.succ.inj hm)),
        HochschildComplex.coeff_of_ne h, map_zero]
  | add x y hx hy => simp [hx, hy]

/-- The cohomology class in `HochschildCohomology R Λ` represented by a degree-`n` cocycle `f`. -/
@[expose]
noncomputable def mkDeg (n : ℕ) (f : HochschildCochain R Λ n)
    (hf : hochschildCoboundaryDeg R Λ n f = 0) : HochschildCohomology R Λ :=
  Ideal.Quotient.mk (isDGAlgebra_hochschildComplex R Λ).boundaries.asIdeal
    ⟨HochschildComplex.of R Λ n f, by
      rw [(isDGAlgebra_hochschildComplex R Λ).mem_cycles, hochschildDifferential_of, hf, map_zero]⟩

/-- Definitional unfolding of `HochschildCohomology.mkDeg`. -/
theorem mkDeg_def (n : ℕ) (f : HochschildCochain R Λ n)
    (hf : hochschildCoboundaryDeg R Λ n f = 0) :
    mkDeg n f hf =
      Ideal.Quotient.mk (isDGAlgebra_hochschildComplex R Λ).boundaries.asIdeal
        ⟨HochschildComplex.of R Λ n f, by
          rw [(isDGAlgebra_hochschildComplex R Λ).mem_cycles, hochschildDifferential_of, hf,
            map_zero]⟩ :=
  rfl

/-- The cohomology class `mkDeg n f hf` lies in degree `n` of `hochschildCohomologyGrading`. -/
theorem mkDeg_mem_grading (n : ℕ) (f : HochschildCochain R Λ n)
    (hf : hochschildCoboundaryDeg R Λ n f = 0) :
    mkDeg n f hf ∈ hochschildCohomologyGrading R Λ (n : ℤ) :=
  (isDGAlgebra_hochschildComplex R Λ).mem_cohomologyGrading.mpr
    ⟨_, of_mem_hochschildGrading n f, rfl⟩

/-- `mkDeg n f hf` vanishes iff `f` is a degree-`n` coboundary. -/
theorem mkDeg_eq_zero_iff (n : ℕ) (f : HochschildCochain R Λ n)
    (hf : hochschildCoboundaryDeg R Λ n f = 0) :
    mkDeg n f hf = 0 ↔ f ∈ hochschildCoboundariesDeg R Λ n := by
  rw [mkDeg, (isDGAlgebra_hochschildComplex R Λ).quotientMk_eq_zero_iff,
    (isDGAlgebra_hochschildComplex R Λ).mem_boundaries]
  cases n with
  | zero =>
    simp only [hochschildCoboundariesDeg_zero, Submodule.mem_bot, LinearMap.mem_range]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ⟨0, by simp [h]⟩⟩
    have hx0 := congrArg (HochschildComplex.coeff R Λ 0) hx
    simpa [coeff_zero_hochschildDifferential] using hx0.symm
  | succ m =>
    simp only [mem_hochschildCoboundariesDeg_succ, LinearMap.mem_range]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨HochschildComplex.coeff R Λ m x, ?_⟩, fun ⟨g, hg⟩ ↦
      ⟨HochschildComplex.of R Λ m g, by rw [hochschildDifferential_of, hg]⟩⟩
    have hxm := congrArg (HochschildComplex.coeff R Λ (m + 1)) hx
    simpa [coeff_succ_hochschildDifferential] using hxm

@[simp] theorem mkDeg_zero_eq_zero_iff (f : HochschildCochain R Λ 0)
    (hf : hochschildCoboundaryDeg R Λ 0 f = 0) : mkDeg 0 f hf = 0 ↔ f = 0 := by
  rw [mkDeg_eq_zero_iff, hochschildCoboundariesDeg_zero, Submodule.mem_bot]

/-- A degree-`n + 1` cocycle vanishes in cohomology iff it lies in the image of `δ^n`. -/
theorem mkDeg_succ_eq_zero_iff (n : ℕ) (f : HochschildCochain R Λ (n + 1))
    (hf : hochschildCoboundaryDeg R Λ (n + 1) f = 0) :
    mkDeg (n + 1) f hf = 0 ↔
      ∃ g : HochschildCochain R Λ n, hochschildCoboundaryDeg R Λ n g = f := by
  rw [mkDeg_eq_zero_iff, mem_hochschildCoboundariesDeg_succ]

/-- `mkDeg n` preserves addition of cocycles. -/
theorem mkDeg_add (n : ℕ) {f g : HochschildCochain R Λ n}
    (hf : hochschildCoboundaryDeg R Λ n f = 0) (hg : hochschildCoboundaryDeg R Λ n g = 0) :
    mkDeg n (f + g) (by rw [map_add, hf, hg, add_zero]) = mkDeg n f hf + mkDeg n g hg := by
  simp only [mkDeg, ← map_add]; congr 1; ext; simp

/-- `mkDeg n` preserves scalar multiplication of cocycles. -/
theorem mkDeg_smul (n : ℕ) (r : R) {f : HochschildCochain R Λ n}
    (hf : hochschildCoboundaryDeg R Λ n f = 0) :
    mkDeg n (r • f) (by rw [map_smul, hf, smul_zero]) = r • mkDeg n f hf := by
  simp only [mkDeg]
  rw [← Ideal.Quotient.mkₐ_eq_mk R, ← map_smul, Ideal.Quotient.mkₐ_eq_mk]
  congr 1; ext; simp

/-- The unit `0`-cochain is a cocycle. -/
theorem hochschildCoboundaryDeg_one_eq_zero :
    hochschildCoboundaryDeg R Λ 0 (HochschildCochain.one : HochschildCochain R Λ 0) = 0 := by
  rw [HochschildCochain.one_def, hochschildCoboundaryDeg_constOfIsEmpty_eq_zero_iff]
  exact Subalgebra.one_mem _

@[simp] theorem mkDeg_one :
    mkDeg 0 (HochschildCochain.one : HochschildCochain R Λ 0)
      hochschildCoboundaryDeg_one_eq_zero = 1 := by
  simp only [mkDeg]
  rw [← map_one (Ideal.Quotient.mk _)]
  exact congrArg _ (Subtype.ext HochschildComplex.of_zero_one)

/-- The cup product of two cocycles is a cocycle. -/
theorem hochschildCoboundaryDeg_cupProduct_eq_zero {m n : ℕ} {f : HochschildCochain R Λ m}
    {g : HochschildCochain R Λ n} (hf : hochschildCoboundaryDeg R Λ m f = 0)
    (hg : hochschildCoboundaryDeg R Λ n g = 0) :
    hochschildCoboundaryDeg R Λ (m + n) (f.cupProduct g) = 0 := by
  apply HochschildComplex.of_injective (m + n + 1)
  rw [← hochschildDifferential_of, ← HochschildComplex.of_mul_of,
    hochschildDifferential_of_mul_of, hochschildDifferential_of, hochschildDifferential_of,
    hf, hg, map_zero, map_zero, zero_mul, mul_zero, smul_zero, add_zero, map_zero]

/-- `mkDeg` carries the cup product of cocycles to the product in `HochschildCohomology R Λ`. -/
theorem mkDeg_cupProduct {m n : ℕ} {f : HochschildCochain R Λ m}
    {g : HochschildCochain R Λ n} (hf : hochschildCoboundaryDeg R Λ m f = 0)
    (hg : hochschildCoboundaryDeg R Λ n g = 0) :
    mkDeg (m + n) (f.cupProduct g) (hochschildCoboundaryDeg_cupProduct_eq_zero hf hg) =
      mkDeg m f hf * mkDeg n g hg := by
  simp only [mkDeg, ← map_mul]; congr 1
  exact Subtype.ext (HochschildComplex.of_mul_of f g).symm

/-- Every cohomology class of non-negative degree `n` is represented via `mkDeg n`. -/
theorem exists_mkDeg_of_mem_grading (n : ℕ) {x : HochschildCohomology R Λ}
    (hx : x ∈ hochschildCohomologyGrading R Λ (n : ℤ)) :
    ∃ (f : HochschildCochain R Λ n) (hf : hochschildCoboundaryDeg R Λ n f = 0),
      mkDeg n f hf = x := by
  obtain ⟨z, hz, rfl⟩ := (isDGAlgebra_hochschildComplex R Λ).mem_cohomologyGrading.mp hx
  obtain ⟨f, hfz⟩ := (mem_hochschildGrading_ofNat n).mp hz
  have hf : hochschildCoboundaryDeg R Λ n f = 0 := by
    apply HochschildComplex.of_injective (n + 1)
    rw [← hochschildDifferential_of, hfz,
        (isDGAlgebra_hochschildComplex R Λ).mem_cycles.mp z.property,
      map_zero]
  refine ⟨f, hf, ?_⟩
  simp only [mkDeg]; congr 1; exact Subtype.ext hfz

/-- All negative-degree cohomology classes vanish. -/
theorem eq_zero_of_mem_grading_negSucc (k : ℕ) {x : HochschildCohomology R Λ}
    (hx : x ∈ hochschildCohomologyGrading R Λ (Int.negSucc k)) : x = 0 := by
  obtain ⟨z, hz, rfl⟩ := (isDGAlgebra_hochschildComplex R Λ).mem_cohomologyGrading.mp hx
  rw [hochschildGrading_negSucc, Submodule.mem_bot] at hz
  have hz0 : z = 0 := Subtype.ext hz
  rw [hz0, map_zero]

variable (R Λ)

private noncomputable def degToGradingHom (n : ℕ) :
    HochschildCohomologyDeg R Λ n →ₗ[R] hochschildCohomologyGrading R Λ (n : ℤ) :=
  Submodule.liftQ _
    { toFun := fun f ↦ ⟨mkDeg n f.val f.property, mkDeg_mem_grading n f.val f.property⟩
      map_add' := fun f g ↦ Subtype.ext (mkDeg_add n f.property g.property)
      map_smul' := fun r f ↦ Subtype.ext (mkDeg_smul n r f.property) }
    fun f hf ↦ by
      rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero]
      exact (mkDeg_eq_zero_iff n f.val f.property).mpr hf

private theorem bijective_degToGradingHom (n : ℕ) :
    Function.Bijective (degToGradingHom R Λ n) := by
  refine ⟨(LinearMap.ker_eq_bot).mp (le_bot_iff.mp fun q hq ↦ ?_), fun ⟨x, hx⟩ ↦ ?_⟩
  · induction q using Submodule.Quotient.induction_on with
    | H f =>
      simp only [LinearMap.mem_ker, degToGradingHom, Submodule.liftQ_apply, LinearMap.coe_mk,
        AddHom.coe_mk, Subtype.ext_iff, ZeroMemClass.coe_zero] at hq
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      exact (mkDeg_eq_zero_iff n f.val f.property).mp hq
  · obtain ⟨f, hf, hfx⟩ := exists_mkDeg_of_mem_grading n hx
    exact ⟨Submodule.Quotient.mk ⟨f, hf⟩, Subtype.ext hfx⟩

/-- Identification between the degree-`n` graded piece of `HochschildCohomology R Λ` and the
direct quotient `HochschildCohomologyDeg R Λ n`. -/
noncomputable def gradingEquivDeg (n : ℕ) :
    hochschildCohomologyGrading R Λ (n : ℤ) ≃ₗ[R] HochschildCohomologyDeg R Λ n :=
  (LinearEquiv.ofBijective (degToGradingHom R Λ n) (bijective_degToGradingHom R Λ n)).symm

variable {R Λ}

@[simp] theorem gradingEquivDeg_symm_mk (n : ℕ) (f : HochschildCochain R Λ n)
    (hf : hochschildCoboundaryDeg R Λ n f = 0) :
    (gradingEquivDeg R Λ n).symm (Submodule.Quotient.mk ⟨f, hf⟩) =
      ⟨mkDeg n f hf, mkDeg_mem_grading n f hf⟩ := (rfl)

@[simp] theorem gradingEquivDeg_mkDeg (n : ℕ) (f : HochschildCochain R Λ n)
    (hf : hochschildCoboundaryDeg R Λ n f = 0) :
    gradingEquivDeg R Λ n ⟨mkDeg n f hf, mkDeg_mem_grading n f hf⟩ =
      Submodule.Quotient.mk ⟨f, hf⟩ := by
  change (gradingEquivDeg R Λ n)
    ((gradingEquivDeg R Λ n).symm (Submodule.Quotient.mk ⟨f, hf⟩)) = _
  exact (gradingEquivDeg R Λ n).apply_symm_apply _

variable (R Λ)

/-- Canonical `R`-linear equivalence between degree-`n` cocycles of `hochschildCoboundaryDeg`
and `PaperLib.HochschildCohomology.BimoduleCocycles R Λ Λ n`. -/
def cocyclesEquivBimoduleCocycles (n : ℕ) :
    LinearMap.ker (hochschildCoboundaryDeg R Λ n) ≃ₗ[R]
      PaperLib.HochschildCohomology.BimoduleCocycles R Λ Λ n :=
  (HochschildCochain.linearEquivMultilinear R Λ n).ofSubmodules
    (LinearMap.ker (hochschildCoboundaryDeg R Λ n))
    (PaperLib.HochschildCohomology.BimoduleCocycles R Λ Λ n) (by
      rw [Submodule.map_equiv_eq_comap_symm]
      ext φ
      simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        HochschildCochain.linearEquivMultilinear_symm_apply, LinearMap.mem_ker,
        hochschildCoboundaryDeg_eq_zero_iff_bimodule,
        HochschildCochain.toMultilinearMap_ofMultilinearMap,
        PaperLib.HochschildCohomology.mem_bimoduleCocycles_iff])

@[simp] theorem coe_cocyclesEquivBimoduleCocycles {n : ℕ}
    (f : LinearMap.ker (hochschildCoboundaryDeg R Λ n)) :
    ((cocyclesEquivBimoduleCocycles R Λ n f :
      PaperLib.HochschildCohomology.BimoduleCocycles R Λ Λ n) :
        (Fin n → Λ) →ₘₗ[R] Λ) = f.val.toMultilinearMap := by
  simp [cocyclesEquivBimoduleCocycles]

@[simp] theorem coe_cocyclesEquivBimoduleCocycles_symm {n : ℕ}
    (φ : PaperLib.HochschildCohomology.BimoduleCocycles R Λ Λ n) :
    (((cocyclesEquivBimoduleCocycles R Λ n).symm φ :
      LinearMap.ker (hochschildCoboundaryDeg R Λ n)) : HochschildCochain R Λ n) =
      HochschildCochain.ofMultilinearMap φ.val := by
  simp [cocyclesEquivBimoduleCocycles]

/-- Canonical `R`-linear equivalence between `HochschildCohomologyDeg R Λ n` and
`PaperLib.HochschildCohomology.BimoduleCohomology R Λ Λ n`. -/
noncomputable def degEquivBimoduleCohomology (n : ℕ) :
    HochschildCohomologyDeg R Λ n ≃ₗ[R]
      PaperLib.HochschildCohomology.BimoduleCohomology R Λ Λ n :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _
      ((PaperLib.HochschildCohomology.BimoduleCohomology.mk R Λ Λ n).comp
        (cocyclesEquivBimoduleCocycles R Λ n).toLinearMap)
      fun f hf ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          PaperLib.HochschildCohomology.BimoduleCohomology.mk_eq_zero_iff,
          coe_cocyclesEquivBimoduleCocycles]
        exact mem_hochschildCoboundariesDeg_iff.1 hf)
    (PaperLib.HochschildCohomology.BimoduleCohomology.desc n
      ((Submodule.mkQ _).comp
        (cocyclesEquivBimoduleCocycles R Λ n).symm.toLinearMap)
      fun φ hφ ↦ by
        rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_comap, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
          mem_hochschildCoboundariesDeg_iff, coe_cocyclesEquivBimoduleCocycles_symm,
          HochschildCochain.toMultilinearMap_ofMultilinearMap]
        exact hφ)
    (PaperLib.HochschildCohomology.BimoduleCohomology.linearMap_ext (LinearMap.ext fun φ ↦ by
      simp [PaperLib.HochschildCohomology.BimoduleCohomology.desc_mk]))
    (LinearMap.ext fun q ↦ by
      induction q using Submodule.Quotient.induction_on with
      | H f =>
        simp [PaperLib.HochschildCohomology.BimoduleCohomology.desc_mk])

variable {R Λ}

/-- `degEquivBimoduleCohomology` sends the quotient class of a cocycle `f` to its class in
`PaperLib.HochschildCohomology.BimoduleCohomology`. -/
@[simp] theorem degEquivBimoduleCohomology_mk (n : ℕ) (f : HochschildCochain R Λ n)
    (hf : hochschildCoboundaryDeg R Λ n f = 0) :
    degEquivBimoduleCohomology R Λ n (Submodule.Quotient.mk ⟨f, hf⟩) =
      PaperLib.HochschildCohomology.BimoduleCohomology.mk R Λ Λ n
        (cocyclesEquivBimoduleCocycles R Λ n ⟨f, hf⟩) := by
  simp [degEquivBimoduleCohomology]

/-- `(degEquivBimoduleCohomology).symm` sends a canonical class in `BimoduleCohomology` to its
quotient class in `HochschildCohomologyDeg`. -/
@[simp] theorem degEquivBimoduleCohomology_symm_mk (n : ℕ)
    (φ : PaperLib.HochschildCohomology.BimoduleCocycles R Λ Λ n) :
    (degEquivBimoduleCohomology R Λ n).symm
        (PaperLib.HochschildCohomology.BimoduleCohomology.mk R Λ Λ n φ) =
      Submodule.Quotient.mk ((cocyclesEquivBimoduleCocycles R Λ n).symm φ) := by
  refine (degEquivBimoduleCohomology R Λ n).symm_apply_eq.2 ?_
  have h := degEquivBimoduleCohomology_mk n
    ((cocyclesEquivBimoduleCocycles R Λ n).symm φ).val
    ((cocyclesEquivBimoduleCocycles R Λ n).symm φ).property
  rw [Subtype.coe_eta, LinearEquiv.apply_symm_apply] at h
  exact h.symm

variable (R Λ)

/-- Canonical `R`-linear equivalence between the degree-`n` graded piece of
`HochschildCohomology R Λ` and `PaperLib.HochschildCohomology.BimoduleCohomology R Λ Λ n`. -/
noncomputable def gradingEquivBimoduleCohomology (n : ℕ) :
    hochschildCohomologyGrading R Λ (n : ℤ) ≃ₗ[R]
      PaperLib.HochschildCohomology.BimoduleCohomology R Λ Λ n :=
  (gradingEquivDeg R Λ n).trans (degEquivBimoduleCohomology R Λ n)

variable {R Λ}

/-- `gradingEquivBimoduleCohomology` sends `mkDeg n f hf` to the canonical class in
`PaperLib.HochschildCohomology.BimoduleCohomology`. -/
@[simp] theorem gradingEquivBimoduleCohomology_mkDeg (n : ℕ) (f : HochschildCochain R Λ n)
    (hf : hochschildCoboundaryDeg R Λ n f = 0) :
    gradingEquivBimoduleCohomology R Λ n ⟨mkDeg n f hf, mkDeg_mem_grading n f hf⟩ =
      PaperLib.HochschildCohomology.BimoduleCohomology.mk R Λ Λ n
        (cocyclesEquivBimoduleCocycles R Λ n ⟨f, hf⟩) := by
  rw [gradingEquivBimoduleCohomology, LinearEquiv.trans_apply, gradingEquivDeg_mkDeg,
    degEquivBimoduleCohomology_mk]

end HochschildCohomology

end Cohomology

end RingTheory
