module

public import PaperLib.AlgebraicGeometry.K3Surface.Severi
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.PosDef

import PaperLib.LinearAlgebra.Charpoly.Algebraic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.BilinearForm.Complexification
import TauCeti.LinearAlgebra.BilinearForm.Isometry

/-!
# Spectral Properties of Real and Integral Lorentzian Isometries

A real symmetric bilinear form $B$ on a finite-dimensional real vector space $V$ satisfying the
Hodge index condition `LinearMap.BilinForm.HasHodgeIndexAt` at a timelike vector $h$ (signature
$(1, \dim V - 1)$) strongly constrains the complex spectrum of every isometry $f$ of $B$. Built on
`HasHodgeIndexAt` (`PaperLib.AlgebraicGeometry.K3Surface.Severi`), sesquilinear complexification
(`TauCeti.LinearAlgebra.BilinearForm.Complexification`), and Kronecker's theorem / Salem numbers
(`PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem`), this module develops:

1. Standard Lorentzian form `lorentzForm` on $R \times (\mathrm{Fin}\,n \to R)$ and base-change
   isometry `lorentzFormBaseChangeEquiv`.
2. Hodge-index geometry: nondegeneracy, timelike rebasing `HasHodgeIndexAt.of_self_pos`, absence of
   2D isotropic subspaces, future-cone pairing positivity, and positive-definite
   `timelikeCompanionForm`.
3. Self-reciprocal characteristic polynomials for isometries of left-separating forms on finite
   free modules over integral domains.
4. Real Lorentzian spectrum: off-unit-circle roots are real with isotropic eigenvectors, at most
   one root lies outside (and one inside) the unit circle (simple, $> 1$ when orthochronous), and
   fixing a nonzero isotropic or timelike vector puts all roots on the unit circle (with complex
   diagonalizability in the timelike case).
5. Integral Lorentzian isometries: Galois conjugacy of $a$ and $a^{-1}$, the
   Salem-or-root-of-unity dichotomy, Salem criterion, and finite order when fixing a timelike
   vector (general and specialized to `lorentzForm ℤ n`).
6. Non-vacuity and sharpness witnesses on `lorentzForm ℤ 2` and signature-$(2, 2)$ space.

## Main declarations

* `lorentzForm`, `isSymm_lorentzForm`, `nondegenerate_lorentzForm`, `hasHodgeIndexAt_lorentzForm`,
  `lorentzFormBaseChangeEquiv`, `HasHodgeIndexAt.of_self_pos`,
  `HasHodgeIndexAt.exists_smul_eq_of_isotropic`, `HasHodgeIndexAt.pairing_pos_of_pos_of_nonneg`,
  `timelikeCompanionForm`, `HasHodgeIndexAt.posDef_timelikeCompanionForm`.
* `det_eq_one_or_neg_one_of_isIsometry`, `charpoly_eq_reverse_of_isIsometry`,
  `aeval_inv_charpoly_eq_zero`.
* `HasHodgeIndexAt.exists_isotropic_eigenvector_of_norm_ne_one`,
  `HasHodgeIndexAt.eq_of_aeval_charpoly_of_one_lt_norm`,
  `HasHodgeIndexAt.rootMultiplicity_charpoly_eq_one_of_norm_ne_one`,
  `HasHodgeIndexAt.one_lt_re_of_orthochronous`, `HasHodgeIndexAt.norm_eq_one_of_fixed_isotropic`,
  `HasHodgeIndexAt.norm_eq_one_of_fixed_timelike`,
  `HasHodgeIndexAt.iSup_eigenspace_baseChange_eq_top_of_fixed_timelike`.
* `inv_mem_rootSet_minpoly_rat_of_lorentzian_int`, `minpoly_int_inv_eq_of_lorentzian_int`,
  `isOfFinOrder_or_exists_real_gt_one_conjugate_of_lorentzian_int`,
  `isSalem_re_of_lorentzian_int_of_orthochronous`, `isOfFinOrder_of_fixed_timelike_int`,
  `isOfFinOrder_of_fixed_timelike_lorentzForm_int`.
* `lorentzHyperbolicWitness`, `lorentzRotationWitness`, `signatureTwoTwoForm`,
  `signatureTwoTwoIso`.
-/

public section

open scoped TensorProduct Matrix ComplexOrder
open Polynomial
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

/-! ### Standard Lorentzian bilinear form -/

section LorentzForm

/-- The standard Lorentzian bilinear form of signature `(1, n)` on `R × (Fin n → R)`, given by
`lorentzForm R n u v = u.1 * v.1 - ∑ i : Fin n, u.2 i * v.2 i`. -/
def lorentzForm (R : Type*) [CommRing R] (n : ℕ) : BilinForm R (R × (Fin n → R)) :=
  LinearMap.mk₂ R (fun u v ↦ u.1 * v.1 - ∑ i : Fin n, u.2 i * v.2 i)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      mul_assoc, ← Finset.mul_sum]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]; ring)
    (fun c u v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [show ∑ i : Fin n, u.2 i * (c * v.2 i) = c * ∑ i : Fin n, u.2 i * v.2 i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      ring)

/-- Definitional unfolding of `LinearMap.BilinForm.lorentzForm`. -/
theorem lorentzForm_def (R : Type*) [CommRing R] (n : ℕ) (u v : R × (Fin n → R)) :
    lorentzForm R n u v = u.1 * v.1 - ∑ i : Fin n, u.2 i * v.2 i := by rfl

@[simp, grind =]
theorem lorentzForm_apply (R : Type*) [CommRing R] (n : ℕ) (u v : R × (Fin n → R)) :
    lorentzForm R n u v = u.1 * v.1 - ∑ i : Fin n, u.2 i * v.2 i := by rfl

/-- The standard Lorentzian bilinear form is symmetric over any commutative ring `R`. -/
theorem isSymm_lorentzForm (R : Type*) [CommRing R] (n : ℕ) : (lorentzForm R n).IsSymm :=
  ⟨fun u v ↦ by simp only [lorentzForm_apply, mul_comm]⟩

/-- The standard Lorentzian bilinear form is left-separating over any commutative ring `R`. -/
theorem separatingLeft_lorentzForm (R : Type*) [CommRing R] (n : ℕ) :
    (lorentzForm R n).SeparatingLeft := fun u hu ↦ by
  ext
  · simpa using hu (1, 0)
  · rename_i i; simpa [lorentzForm_apply, Pi.single_apply] using hu (0, Pi.single i (1 : R))

/-- The standard Lorentzian bilinear form is nondegenerate over any commutative ring `R`. -/
theorem nondegenerate_lorentzForm (R : Type*) [CommRing R] (n : ℕ) :
    (lorentzForm R n).Nondegenerate :=
  ⟨separatingLeft_lorentzForm R n, fun u hu ↦
    separatingLeft_lorentzForm R n u fun v ↦ (isSymm_lorentzForm R n).eq v u ▸ hu v⟩

/-- Over any strictly ordered commutative ring `R`, `lorentzForm R n` satisfies the Hodge index
condition at `(1, 0)`. -/
theorem hasHodgeIndexAt_lorentzForm (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ) : (lorentzForm R n).HasHodgeIndexAt (1, 0) := by
  rw [hasHodgeIndexAt_iff]
  refine ⟨by simp, fun v hv ↦ ?_⟩
  have hv1 : v.1 = 0 := by simpa [mem_primitiveSubmodule_iff] using hv
  have hnn : 0 ≤ ∑ i : Fin n, v.2 i * v.2 i :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v.2 i)
  refine ⟨by simp [hv1, hnn], fun hv0 ↦ ?_⟩
  have hsum0 : ∑ i : Fin n, v.2 i * v.2 i = 0 := by simpa [hv1] using hv0
  ext
  · exact hv1
  · rename_i i
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_self_nonneg (v.2 j))).mp hsum0 i (Finset.mem_univ i))

private noncomputable def lorentzBaseChangeLinearEquiv (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) : (S ⊗[R] (R × (Fin n → R))) ≃ₗ[S] (S × (Fin n → S)) :=
  (TensorProduct.prodRight R S S R (Fin n → R)).trans
    ((Algebra.TensorProduct.rid R S S).toLinearEquiv.prodCongr
      (TensorProduct.piScalarRight R S S (Fin n)))

private lemma lorentzBaseChangeLinearEquiv_tmul (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) (s : S) (u : R × (Fin n → R)) :
    lorentzBaseChangeLinearEquiv R S n (s ⊗ₜ[R] u) =
      (s * algebraMap R S u.1, fun i ↦ s * algebraMap R S (u.2 i)) := by
  ext <;> simp [lorentzBaseChangeLinearEquiv, Algebra.smul_def, mul_comm]

/-- Base change of `lorentzForm R n` along `R → S` is canonically isometric to `lorentzForm S n`. -/
noncomputable def lorentzFormBaseChangeEquiv (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) : ((lorentzForm R n).baseChange S).IsometryEquiv (lorentzForm S n) where
  toLinearEquiv := lorentzBaseChangeLinearEquiv R S n
  map_app' x y := by
    change lorentzForm S n (lorentzBaseChangeLinearEquiv R S n x)
        (lorentzBaseChangeLinearEquiv R S n y) = (lorentzForm R n).baseChange S x y
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hx₁, hx₂]
    | tmul s u =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, map_add, hy₁, hy₂]
      | tmul t v =>
        rw [lorentzBaseChangeLinearEquiv_tmul, lorentzBaseChangeLinearEquiv_tmul, lorentzForm_apply,
          baseChange_tmul, lorentzForm_apply, Algebra.smul_def, map_sub, map_mul, map_sum]
        simp only [map_mul]
        rw [show ∑ i : Fin n, s * algebraMap R S (u.2 i) * (t * algebraMap R S (v.2 i)) =
            s * t * ∑ i : Fin n, algebraMap R S (u.2 i) * algebraMap R S (v.2 i) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        ring

@[simp]
theorem lorentzFormBaseChangeEquiv_tmul (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (s : S) (u : R × (Fin n → R)) :
    lorentzFormBaseChangeEquiv R S n (s ⊗ₜ[R] u) =
      (s * algebraMap R S u.1, fun i ↦ s * algebraMap R S (u.2 i)) :=
  lorentzBaseChangeLinearEquiv_tmul R S n s u

/-- The base change of `lorentzForm R n` to any strictly ordered `R`-algebra `S` satisfies the
Hodge index condition at `1 ⊗ₜ (1, 0)`. -/
theorem hasHodgeIndexAt_baseChange_lorentzForm (R S : Type*) [CommRing R] [CommRing S]
    [LinearOrder S] [IsStrictOrderedRing S] [Algebra R S] (n : ℕ) :
    ((lorentzForm R n).baseChange S).HasHodgeIndexAt (1 ⊗ₜ[R] (1, 0)) := by
  let e := lorentzFormBaseChangeEquiv R S n
  have hcongr : ((lorentzForm R n).baseChange S).congr e.toLinearEquiv = lorentzForm S n :=
    LinearMap.BilinForm.ext fun x y ↦ by
      rw [LinearMap.BilinForm.congr_apply]; exact e.symm.map_app y x
  have he1 : e.toLinearEquiv (1 ⊗ₜ[R] (1, 0)) = (1, 0) := by ext <;> simp [e]
  rw [← hasHodgeIndexAt_congr e.toLinearEquiv, hcongr, he1]
  exact hasHodgeIndexAt_lorentzForm S n

end LorentzForm

/-! ### Hodge-index geometry and timelike companion forms -/

section TimelikeCompanion

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

/-- The **timelike companion form** `timelikeCompanionForm B k x y = 2 * B k x * B k y -
B k k * B x y`. When symmetric `B` satisfies `HasHodgeIndexAt` and `0 < B k k`, it is strictly
positive definite on `N` and preserved by every `B`-isometry fixing `k`. -/
def timelikeCompanionForm (B : BilinForm R N) (k : N) : BilinForm R N :=
  LinearMap.mk₂ R (fun x y ↦ 2 * B k x * B k y - B k k * B x y)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)

/-- Definitional unfolding of `LinearMap.BilinForm.timelikeCompanionForm`. -/
theorem timelikeCompanionForm_def (B : BilinForm R N) (k x y : N) :
    B.timelikeCompanionForm k x y = 2 * B k x * B k y - B k k * B x y := by rfl

@[simp, grind =]
theorem timelikeCompanionForm_apply (B : BilinForm R N) (k x y : N) :
    B.timelikeCompanionForm k x y = 2 * B k x * B k y - B k k * B x y := by rfl

/-- The timelike companion form of a symmetric bilinear form is symmetric. -/
theorem IsSymm.timelikeCompanionForm {B : BilinForm R N} (hB : B.IsSymm) (k : N) :
    (B.timelikeCompanionForm k).IsSymm :=
  ⟨fun x y ↦ by simp only [timelikeCompanionForm_apply, hB.eq x y]; ring⟩

/-- Every `B`-isometry fixing `k` preserves `B.timelikeCompanionForm k`. -/
theorem timelikeCompanionForm_isometry {B : BilinForm R N} {k : N} {f : N →ₗ[R] N}
    (hf : ∀ x y, B (f x) (f y) = B x y) (hk : f k = k) (x y : N) :
    B.timelikeCompanionForm k (f x) (f y) = B.timelikeCompanionForm k x y := by
  have h1 : B k (f x) = B k x := by simpa [hk] using hf k x
  have h2 : B k (f y) = B k y := by simpa [hk] using hf k y
  simp only [timelikeCompanionForm_apply, hf x y, h1, h2]

end TimelikeCompanion

section HodgeIndexPartialOrder

variable {R N : Type*} [CommRing R] [PartialOrder R] [AddCommGroup N] [Module R N]

/-- Any symmetric bilinear form satisfying `HasHodgeIndexAt h` is left-separating. -/
theorem HasHodgeIndexAt.separatingLeft {B : BilinForm R N} {h : N}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) : B.SeparatingLeft := fun x hx ↦
  hH.eq_zero_of_mem_of_norm_eq_zero
    (mem_primitiveSubmodule_iff.mpr (by rw [hB.eq]; exact hx h)) (hx x)

/-- Any symmetric bilinear form satisfying `HasHodgeIndexAt h` is nondegenerate. -/
theorem HasHodgeIndexAt.nondegenerate {B : BilinForm R N} {h : N}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) : B.Nondegenerate :=
  ⟨hH.separatingLeft hB, fun x hx ↦ hH.separatingLeft hB x fun y ↦ hB.eq y x ▸ hx y⟩

/-- Any nonzero isotropic vector pairs nontrivially with the timelike basepoint `h`. -/
theorem HasHodgeIndexAt.ne_zero_of_isotropic_ne_zero {B : BilinForm R N} {h v : N}
    (hH : B.HasHodgeIndexAt h) (hvv : B v v = 0) (hv : v ≠ 0) : B h v ≠ 0 :=
  fun hhv ↦ hv (hH.eq_zero_of_mem_of_norm_eq_zero (mem_primitiveSubmodule_iff.mpr hhv) hvv)

/-- **No two-dimensional isotropic subspace (ring form)**: under `B.HasHodgeIndexAt h` and symmetry
of `B`, any two mutually orthogonal isotropic vectors `u, v` satisfy `B h u • v = B h v • u`. -/
theorem HasHodgeIndexAt.smul_eq_smul_of_isotropic {B : BilinForm R N} {h u v : N}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm)
    (huu : B u u = 0) (hvv : B v v = 0) (huv : B u v = 0) : B h u • v = B h v • u := by
  let w : N := B h u • v - B h v • u
  have hw_mem : w ∈ B.primitiveSubmodule h := by
    simp only [w, mem_primitiveSubmodule_iff, map_sub, map_smul, smul_eq_mul]; ring
  have hw_norm : B w w = 0 := by
    simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hB.eq v u, huu, hvv, huv]; ring
  exact sub_eq_zero.mp (hH.eq_zero_of_mem_of_norm_eq_zero hw_mem hw_norm)

end HodgeIndexPartialOrder

section HodgeIndexGeometry

variable {R N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup N] [Module R N]

/-- **Rebasing the Hodge index condition**: if symmetric `B` satisfies `B.HasHodgeIndexAt h`, then
`B` satisfies `B.HasHodgeIndexAt k` at every timelike vector `k` (`0 < B k k`). In particular, `B`
is negative definite on `k^\perp`. -/
theorem HasHodgeIndexAt.of_self_pos {B : BilinForm R N} {h k : N}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) (hk : 0 < B k k) : B.HasHodgeIndexAt k := by
  rw [hasHodgeIndexAt_iff]
  refine ⟨hk, fun v hv ↦ ?_⟩
  have hkv : B k v = 0 := mem_primitiveSubmodule_iff.mp hv
  have hvk : B v k = 0 := hB.eq k v ▸ hkv
  let w : N := B h k • v - B h v • k
  have hw_le : B w w ≤ 0 := hH.nonpos_of_mem (by
    simp only [w, mem_primitiveSubmodule_iff, map_sub, map_smul, smul_eq_mul]; ring)
  have hw_eq : B w w = B h k ^ 2 * B v v + B h v ^ 2 * B k k := by
    simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hkv, hvk]; ring
  rw [hw_eq] at hw_le
  have hhk_sq : 0 < B h k ^ 2 := sq_pos_of_ne_zero (hH.ne_zero_of_pos_norm hB hk)
  refine ⟨nonpos_of_mul_nonpos_right (by linarith [mul_nonneg (sq_nonneg (B h v)) hk.le]) hhk_sq,
    fun hv0 ↦ ?_⟩
  have hhv_le : B h v ^ 2 * B k k ≤ 0 := by rwa [hv0, mul_zero, zero_add] at hw_le
  have hhv : B h v = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_left hhv_le hk) (sq_nonneg _))
  exact hH.eq_zero_of_mem_of_norm_eq_zero (mem_primitiveSubmodule_iff.mpr hhv) hv0

/-- **Future-cone pairing with nonnegative-norm vectors**: under `B.HasHodgeIndexAt h` and symmetry
of `B`, if `0 < B u u`, `0 < B h u`, `0 ≤ B v v`, and `0 < B h v`, then `0 < B u v`. -/
theorem HasHodgeIndexAt.pairing_pos_of_pos_of_nonneg {B : BilinForm R N} {h u v : N}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm)
    (huu : 0 < B u u) (hhu : 0 < B h u) (hvv : 0 ≤ B v v) (hhv : 0 < B h v) : 0 < B u v := by
  let w : N := B h v • u - B h u • v
  have hw_le : B w w ≤ 0 := hH.nonpos_of_mem (by
    simp only [w, mem_primitiveSubmodule_iff, map_sub, map_smul, smul_eq_mul]; ring)
  have hw_expand :
      B w w = B h v ^ 2 * B u u + B h u ^ 2 * B v v - 2 * B h u * B h v * B u v := by
    simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hB.eq v u]; ring
  rw [hw_expand] at hw_le
  have hprod : 0 < (2 * B h u * B h v) * B u v := by
    linarith [mul_pos (pow_pos hhv 2) huu, mul_nonneg (sq_nonneg (B h u)) hvv]
  exact pos_of_mul_pos_right hprod (mul_pos (mul_pos two_pos hhu) hhv).le

/-- **Future-cone pairing with isotropic vectors**: if `0 < B u u`, `0 < B h u`, `B v v = 0`, and
`0 < B h v`, then `0 < B u v`. -/
theorem HasHodgeIndexAt.pairing_pos_of_pos_of_isotropic {B : BilinForm R N} {h u v : N}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm)
    (huu : 0 < B u u) (hhu : 0 < B h u) (hvv : B v v = 0) (hhv : 0 < B h v) : 0 < B u v :=
  hH.pairing_pos_of_pos_of_nonneg hB huu hhu hvv.ge hhv

/-- Under `B.HasHodgeIndexAt h` and symmetry of `B`, for any timelike `k` (`0 < B k k`),
`B.timelikeCompanionForm k` is strictly positive definite on the entire module `N`. -/
theorem HasHodgeIndexAt.posDef_timelikeCompanionForm {B : BilinForm R N} {h k : N}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) (hk : 0 < B k k) :
    (B.timelikeCompanionForm k).toQuadraticMap.PosDef := by
  have hHk : B.HasHodgeIndexAt k := hH.of_self_pos hB hk
  intro x hx
  change 0 < 2 * B k x * B k x - B k k * B x x
  have hsq : B k k * B x x ≤ B k x ^ 2 := hHk.mul_le_sq hB x
  by_contra! hle
  have hkx : B k x = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (B k x)] : B k x ^ 2 = 0)
  have hxx : B x x = 0 := (mul_eq_zero.mp (by nlinarith [sq_nonneg (B k x)])).resolve_left hk.ne'
  exact hx (hHk.eq_zero_of_mem_of_norm_eq_zero (mem_primitiveSubmodule_iff.mpr hkx) hxx)

end HodgeIndexGeometry

section HodgeIndexField

variable {K V : Type*} [Field K] [PartialOrder K] [AddCommGroup V] [Module K V]

/-- **No two-dimensional isotropic subspace (field form)**: over a partially ordered field `K`,
if symmetric `B` satisfies `B.HasHodgeIndexAt h` and `u, v : V` are mutually orthogonal isotropic
vectors with `u ≠ 0`, then `v` is a scalar multiple of `u`. -/
theorem HasHodgeIndexAt.exists_smul_eq_of_isotropic {B : BilinForm K V} {h u v : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm)
    (huu : B u u = 0) (hvv : B v v = 0) (huv : B u v = 0) (hu : u ≠ 0) :
    ∃ c : K, v = c • u := by
  have hhu : B h u ≠ 0 := hH.ne_zero_of_isotropic_ne_zero huu hu
  refine ⟨B h v / B h u, ?_⟩
  rw [div_eq_inv_mul, mul_smul, ← hH.smul_eq_smul_of_isotropic hB huu hvv huv, inv_smul_smul₀ hhu]

end HodgeIndexField

/-! ### Determinant and self-reciprocal characteristic polynomial of isometries -/

section IsometryCharpoly

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- Over an integral domain `R`, every isometry of a left-separating bilinear form on a finite free
`R`-module is bijective. -/
theorem bijective_of_isIsometry {B : BilinForm R M} (hB : B.SeparatingLeft) {f : M →ₗ[R] M}
    (hf : ∀ x y, B (f x) (f y) = B x y) : Function.Bijective f :=
  (TauCeti.BilinForm.isIsometry_iff.mpr hf).bijective hB

/-- Over an integral domain `R`, every isometry of a left-separating bilinear form on a finite free
`R`-module has determinant `1` or `-1`. -/
theorem det_eq_one_or_neg_one_of_isIsometry {B : BilinForm R M} (hB : B.SeparatingLeft)
    {f : M →ₗ[R] M} (hf : ∀ x y, B (f x) (f y) = B x y) :
    LinearMap.det f = 1 ∨ LinearMap.det f = -1 := by
  let b := Module.Free.chooseBasis R M
  exact sq_eq_one_iff.mp ((TauCeti.BilinForm.isIsometry_iff.mpr hf).det_sq_eq_one b
    (mem_nonZeroDivisors_of_ne_zero ((LinearMap.separatingLeft_iff_det_ne_zero b).mp hB)))

/-- Over an integral domain `R`, the constant coefficient of the characteristic polynomial of an
isometry of a left-separating bilinear form on a finite free `R`-module is a unit. -/
theorem isUnit_charpoly_coeff_zero_of_isIsometry {B : BilinForm R M} (hB : B.SeparatingLeft)
    {f : M →ₗ[R] M} (hf : ∀ x y, B (f x) (f y) = B x y) : IsUnit (f.charpoly.coeff 0) := by
  have hunit : IsUnit (LinearMap.det f) :=
    (TauCeti.BilinForm.isIsometry_iff.mpr hf).isUnit_det_of_separatingLeft hB
  rw [LinearMap.det_eq_sign_charpoly_coeff] at hunit
  exact isUnit_of_mul_isUnit_right hunit

/-- **Self-reciprocal characteristic polynomial of an isometry**: over an integral domain `R`, for
any isometry `f` of a left-separating bilinear form on a finite free `R`-module `M`,
`f.charpoly = (-1) ^ finrank R M * C (det f) * f.charpoly.reverse`. -/
theorem charpoly_eq_reverse_of_isIsometry {B : BilinForm R M} (hB : B.SeparatingLeft)
    {f : M →ₗ[R] M} (hf : ∀ x y, B (f x) (f y) = B x y) :
    f.charpoly = (-1) ^ Module.finrank R M * C (LinearMap.det f) * f.charpoly.reverse := by
  let e : M ≃ₗ[R] M := ((TauCeti.BilinForm.isIsometry_iff.mpr hf).toIsometryGroup hB : M ≃ₗ[R] M)
  have he : (e : Module.End R M) = f :=
    (TauCeti.BilinForm.isIsometry_iff.mpr hf).coe_toIsometryGroup hB
  have hdet_sq : LinearMap.det f ^ 2 = 1 := by
    rcases det_eq_one_or_neg_one_of_isIsometry hB hf with h | h <;> simp [h]
  have hdet_inv : (↑e.det⁻¹ : R) = LinearMap.det f := by
    have hmul : LinearMap.det f * (↑e.det⁻¹ : R) = 1 := by
      rw [← he, ← LinearEquiv.coe_det, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc (↑e.det⁻¹ : R) = LinearMap.det f ^ 2 * (↑e.det⁻¹ : R) := by rw [hdet_sq, one_mul]
      _ = LinearMap.det f * (LinearMap.det f * (↑e.det⁻¹ : R)) := by ring
      _ = LinearMap.det f := by rw [hmul, mul_one]
  have hsymm_char : (e.symm : Module.End R M).charpoly = f.charpoly := by
    let b := Module.Free.chooseBasis R M
    let A := LinearMap.toMatrix b b f
    let Ainv := LinearMap.toMatrix b b (e.symm : Module.End R M)
    let G := LinearMap.BilinForm.toMatrix b B
    have hmul : A * Ainv = 1 := by
      dsimp only [A, Ainv]
      rw [← he, ← LinearMap.toMatrix_comp b b b, e.comp_symm, LinearMap.toMatrix_id]
    have hiso : Aᵀ * G * A = G :=
      (TauCeti.BilinForm.isIsometry_iff_toMatrix b).mp (TauCeti.BilinForm.isIsometry_iff.mpr hf)
    have hcomm : Aᵀ * G = G * Ainv := by
      calc Aᵀ * G = (Aᵀ * G * A) * Ainv := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
        _ = G * Ainv := by rw [hiso]
    let K := FractionRing R
    let ι : R →+* K := algebraMap R K
    have hι : Function.Injective ι := IsFractionRing.injective R K
    have hGK_det : (G.map ι).det ≠ 0 := by
      rw [show G.map ι = ι.mapMatrix G from rfl, ← RingHom.map_det ι G]
      exact (map_ne_zero_iff ι hι).mpr ((LinearMap.separatingLeft_iff_det_ne_zero b).mp hB)
    have hcommK : (A.map ι)ᵀ * (G.map ι) = (G.map ι) * (Ainv.map ι) := by
      simpa [Matrix.map_mul, Matrix.transpose_map] using congr_arg (Matrix.map · ι) hcomm
    have hAinvK : Ainv.map ι = (G.map ι)⁻¹ * (A.map ι)ᵀ * (G.map ι) := by
      have h1 := congr_arg (fun X ↦ (G.map ι)⁻¹ * X) hcommK
      simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hGK_det.isUnit, Matrix.one_mul] at h1
      exact h1.symm
    have hcharK : (Ainv.map ι).charpoly = (A.map ι).charpoly := by
      rw [hAinvK, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hGK_det.isUnit, Matrix.one_mul, Matrix.charpoly_transpose]
    refine Polynomial.map_injective ι hι ?_
    rw [← LinearMap.charpoly_toMatrix (e.symm : Module.End R M) b,
      ← LinearMap.charpoly_toMatrix f b, ← Matrix.charpoly_map, ← Matrix.charpoly_map]
    exact hcharK
  calc f.charpoly = (e.symm : Module.End R M).charpoly := hsymm_char.symm
    _ = (-1) ^ Module.finrank R M * C (LinearMap.det f) * f.charpoly.reverse := by
      rw [e.charpoly_symm, he, hdet_inv]

/-- Equivalent form expressing `f.charpoly.reverse` as a sign multiple of `f.charpoly`. -/
theorem charpoly_reverse_eq_of_isIsometry {B : BilinForm R M} (hB : B.SeparatingLeft)
    {f : M →ₗ[R] M} (hf : ∀ x y, B (f x) (f y) = B x y) :
    f.charpoly.reverse = (-1) ^ Module.finrank R M * C (LinearMap.det f) * f.charpoly := by
  have hdet_sq : LinearMap.det f * LinearMap.det f = 1 := by
    rcases det_eq_one_or_neg_one_of_isIsometry hB hf with h | h <;> simp [h]
  have hmul : ((-1 : R[X]) ^ Module.finrank R M * C (LinearMap.det f)) *
      ((-1 : R[X]) ^ Module.finrank R M * C (LinearMap.det f)) = 1 := by
    have hsign : ((-1 : R[X]) ^ Module.finrank R M) * ((-1 : R[X]) ^ Module.finrank R M) = 1 := by
      rw [← mul_pow]; simp
    calc _ = (((-1 : R[X]) ^ Module.finrank R M) * ((-1 : R[X]) ^ Module.finrank R M)) *
          (C (LinearMap.det f) * C (LinearMap.det f)) := by ring
      _ = 1 := by rw [hsign, ← C_mul, hdet_sq, C_1, mul_one]
  conv_rhs => rw [charpoly_eq_reverse_of_isIsometry hB hf, ← mul_assoc, hmul, one_mul]

/-- Every root (in any `R`-algebra field `L`) of the characteristic polynomial of an isometry of a
left-separating form is nonzero. -/
theorem ne_zero_of_aeval_charpoly_eq_zero {L : Type*} [Field L] [Algebra R L]
    {B : BilinForm R M} (hB : B.SeparatingLeft) {f : M →ₗ[R] M}
    (hf : ∀ x y, B (f x) (f y) = B x y) {z : L} (hz : Polynomial.aeval z f.charpoly = 0) :
    z ≠ 0 := by
  rintro rfl
  have hmap : algebraMap R L (f.charpoly.coeff 0) = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using hz
  exact ((isUnit_charpoly_coeff_zero_of_isIsometry hB hf).map (algebraMap R L)).ne_zero hmap

/-- Every root `z` (in any `R`-algebra field `L`) of the characteristic polynomial of an isometry
of a left-separating form has its inverse `z⁻¹` also a root of `f.charpoly`. -/
theorem aeval_inv_charpoly_eq_zero {L : Type*} [Field L] [Algebra R L]
    {B : BilinForm R M} (hB : B.SeparatingLeft) {f : M →ₗ[R] M}
    (hf : ∀ x y, B (f x) (f y) = B x y) {z : L} (hz : Polynomial.aeval z f.charpoly = 0) :
    Polynomial.aeval z⁻¹ f.charpoly = 0 := by
  have hz_ne : z ≠ 0 := ne_zero_of_aeval_charpoly_eq_zero hB hf hz
  have hrev : Polynomial.aeval z f.charpoly.reverse = 0 := by
    rw [charpoly_reverse_eq_of_isIsometry hB hf, map_mul, hz, mul_zero]
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz_ne)
  rw [Polynomial.aeval_def, ← Polynomial.eval₂_reverse_eq_zero_iff (algebraMap R L) z⁻¹,
    invOf_eq_inv, inv_inv]
  simpa [Polynomial.aeval_def] using hrev

end IsometryCharpoly

/-! ### Spectral theory of real Lorentzian isometries -/

section RealHelpers

private lemma complex_ofReal_re {z : ℂ} (h : z.im = 0) : (z.re : ℂ) = z :=
  Complex.ext (by simp) (by simp [h])

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma bilin_eq_zero_of_eigenvectors {B : BilinForm ℝ V} {f : V →ₗ[ℝ] V}
    (hf : ∀ x y, B (f x) (f y) = B x y) {a b : ℝ} (hab : a * b ≠ 1) {x y : V}
    (hx : f x = a • x) (hy : f y = b • y) : B x y = 0 := by
  have h1 : B x y = a * b * B x y := by
    calc B x y = B (f x) (f y) := (hf x y).symm
      _ = B (a • x) (b • y) := by rw [hx, hy]
      _ = a * b * B x y := by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  exact (mul_eq_zero.mp (by linarith : (a * b - 1) * B x y = 0)).resolve_left (sub_ne_zero.mpr hab)

private lemma baseChange_eq_zero_of_mem_eigenspace {B : BilinForm ℝ V} {f : V →ₗ[ℝ] V}
    (hf : ∀ x y, B (f x) (f y) = B x y) {z : ℂ} (hz : z * z ≠ 1) {u : ℂ ⊗[ℝ] V}
    (hu : u ∈ Module.End.eigenspace (f.baseChange ℂ) z) : B.baseChange ℂ u u = 0 := by
  have h := LinearMap.BilinForm.baseChange_baseChange_baseChange hf u u
  rw [Module.End.mem_eigenspace_iff.mp hu] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  have h0 : (z * z - 1) * B.baseChange ℂ u u = 0 := by linear_combination h
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hz)

private lemma real_eigenvector_of_tmul_eigenvector {f : V →ₗ[ℝ] V} {z c : ℂ} (hc : c ≠ 0)
    {v : V} (hv : v ≠ 0) (heig : f.baseChange ℂ (c ⊗ₜ[ℝ] v) = z • (c ⊗ₜ[ℝ] v)) :
    z.im = 0 ∧ f v = z.re • v := by
  have h1 : (1 : ℂ) ⊗ₜ[ℝ] f v = z ⊗ₜ[ℝ] v := by
    have hmul := congr_arg (fun w : ℂ ⊗[ℝ] V ↦ c⁻¹ • w) heig
    simp only [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul] at hmul
    rw [inv_mul_cancel₀ hc, show c⁻¹ * (z * c) = z by field_simp [hc]] at hmul
    exact hmul
  have hre := congr_arg (TauCeti.realPart V) h1
  have him := congr_arg (TauCeti.imaginaryPart V) h1
  simp only [TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re, Complex.one_im,
    one_smul, zero_smul] at hre him
  exact ⟨(smul_eq_zero.mp him.symm).resolve_right hv, hre⟩

private lemma ker_pow_le_ker_of_ker_sq_le {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {T : Module.End K W} (hsq : LinearMap.ker (T ^ 2) ≤ LinearMap.ker T) (k : ℕ) :
    LinearMap.ker (T ^ k) ≤ LinearMap.ker T := by
  induction k with
  | zero => intro x hx; simp [Module.End.one_eq_id] at hx; simp [hx]
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      intro x hx
      have h1 : (T ^ 2) ((T ^ m) x) = 0 := by
        rw [← mul_apply_eq_comp, ← pow_add, show 2 + m = m + 1 + 1 by omega]
        exact LinearMap.mem_ker.mp hx
      have h2 : T ((T ^ m) x) = 0 := LinearMap.mem_ker.mp (hsq (LinearMap.mem_ker.mpr h1))
      exact ih (LinearMap.mem_ker.mpr (by rw [pow_succ', mul_apply_eq_comp]; exact h2))

private lemma maxGenEigenspace_eq_eigenspace_of_genTwo_le {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] {T : Module.End K W} {μ : K}
    (h2 : T.genEigenspace μ ((2 : ℕ) : ℕ∞) ≤ T.eigenspace μ) :
    T.maxGenEigenspace μ = T.eigenspace μ := by
  refine le_antisymm ?_ T.eigenspace_le_maxGenEigenspace
  intro x hx
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace T μ x).mp hx
  have hsq : LinearMap.ker ((T - algebraMap K (Module.End K W) μ) ^ 2) ≤
      LinearMap.ker (T - algebraMap K (Module.End K W) μ) := fun y hy ↦ by
    have hye := Module.End.mem_eigenspace_iff.mp (h2 (Module.End.mem_genEigenspace_nat.mpr
      (LinearMap.mem_ker.mp hy)))
    simp [LinearMap.mem_ker, Module.algebraMap_end_apply, hye]
  have hmem := ker_pow_le_ker_of_ker_sq_le hsq k (LinearMap.mem_ker.mpr hk)
  rw [Module.End.mem_eigenspace_iff]
  simpa [LinearMap.mem_ker, Module.algebraMap_end_apply, sub_eq_zero] using hmem

end RealHelpers

section RealLorentzianSpectrum

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **No non-real root off the unit circle, with real isotropic eigenvector**: for symmetric `B`
satisfying `B.HasHodgeIndexAt h` and an isometry `f` of `B`, every complex root `z` of `f.charpoly`
with `‖z‖ ≠ 1` is real (`z.im = 0`) and admits a nonzero real isotropic eigenvector `v : V` with
`B v v = 0` and `f v = z.re • v`. -/
theorem HasHodgeIndexAt.exists_isotropic_eigenvector_of_norm_ne_one {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hf : ∀ x y, B (f x) (f y) = B x y) {z : ℂ}
    (hz : Polynomial.aeval z f.charpoly = 0) (hnorm : ‖z‖ ≠ 1) :
    z.im = 0 ∧ ∃ v : V, v ≠ 0 ∧ B v v = 0 ∧ f v = z.re • v := by
  have hroot : (f.baseChange ℂ).charpoly.IsRoot z := by
    rw [Polynomial.IsRoot.def, LinearMap.charpoly_baseChange, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact hz
  have heig : Module.End.HasEigenvalue (f.baseChange ℂ) z :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly (f.baseChange ℂ) z).mpr hroot
  obtain ⟨u, hu_mem, hu_ne⟩ := heig.exists_hasEigenvector
  obtain ⟨x, y, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
  have hsq_ne : ‖z‖ ^ 2 ≠ 1 := fun hsq ↦
    hnorm ((sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg z]))
  have hstar_mul : starRingEnd ℂ z * z ≠ 1 := fun h1 ↦ hsq_ne <| by
    have hn : ‖starRingEnd ℂ z * z‖ = 1 := by rw [h1, norm_one]
    simpa [norm_mul, Complex.norm_conj, sq] using hn
  have hmul_ne : z * z ≠ 1 := fun h1 ↦ hsq_ne <| by
    have hn : ‖z * z‖ = 1 := by rw [h1, norm_one]
    simpa [norm_mul, sq] using hn
  have hsesq := B.sesqComplexification_eq_zero_of_mem_eigenspace hf hstar_mul hu_mem hu_mem
  rw [B.sesqComplexification_one_tmul_add_I_tmul_self hB x y, Complex.ofReal_eq_zero] at hsesq
  have hbc := baseChange_eq_zero_of_mem_eigenspace hf hmul_ne hu_mem
  rw [baseChange_one_tmul_add_I_tmul_self hB x y] at hbc
  have hre0 : B x x - B y y = 0 := by simpa using congr_arg Complex.re hbc
  have him0 : 2 * B x y = 0 := by simpa using congr_arg Complex.im hbc
  have hxx : B x x = 0 := by linarith
  have hyy : B y y = 0 := by linarith
  have hxy : B x y = 0 := by linarith
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth; push Not at hboth; exact hu_ne (by simp [hboth.1, hboth.2])
  have heig_eq := Module.End.mem_eigenspace_iff.mp hu_mem
  rcases hxy_ne with hx | hy
  · obtain ⟨c, rfl⟩ := hH.exists_smul_eq_of_isotropic hB hxx hyy hxy hx
    rw [show (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] (c • x) =
        ((1 : ℂ) + (c : ℂ) * Complex.I) ⊗ₜ[ℝ] x by
      rw [← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
      simp [Complex.real_smul]] at heig_eq
    have hc_ne : (1 : ℂ) + (c : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
      have := congr_arg Complex.re h0; simp at this
    obtain ⟨hzim, hfx⟩ := real_eigenvector_of_tmul_eigenvector hc_ne hx heig_eq
    exact ⟨hzim, x, hx, hxx, hfx⟩
  · obtain ⟨c, rfl⟩ := hH.exists_smul_eq_of_isotropic hB hyy hxx (hB.eq x y ▸ hxy) hy
    rw [show (1 : ℂ) ⊗ₜ[ℝ] (c • y) + Complex.I ⊗ₜ[ℝ] y = ((c : ℂ) + Complex.I) ⊗ₜ[ℝ] y by
      rw [← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
      simp [Complex.real_smul]] at heig_eq
    have hc_ne : (c : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
      have := congr_arg Complex.im h0; simp at this
    obtain ⟨hzim, hfy⟩ := real_eigenvector_of_tmul_eigenvector hc_ne hy heig_eq
    exact ⟨hzim, y, hy, hyy, hfy⟩

/-- Every complex root `z` of the characteristic polynomial of a real Lorentzian isometry with
`‖z‖ ≠ 1` is real (`z.im = 0`). -/
theorem HasHodgeIndexAt.im_eq_zero_of_aeval_charpoly_of_norm_ne_one {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hf : ∀ x y, B (f x) (f y) = B x y) {z : ℂ}
    (hz : Polynomial.aeval z f.charpoly = 0) (hnorm : ‖z‖ ≠ 1) : z.im = 0 :=
  (hH.exists_isotropic_eigenvector_of_norm_ne_one hB hf hz hnorm).1

/-- **Uniqueness of the root outside the unit circle**: a real Lorentzian isometry has at most one
complex characteristic root `z` with `1 < ‖z‖`. -/
theorem HasHodgeIndexAt.eq_of_aeval_charpoly_of_one_lt_norm {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hf : ∀ x y, B (f x) (f y) = B x y) {z w : ℂ}
    (hz : Polynomial.aeval z f.charpoly = 0) (hzn : 1 < ‖z‖)
    (hw : Polynomial.aeval w f.charpoly = 0) (hwn : 1 < ‖w‖) : z = w := by
  obtain ⟨hzim, x, hx_ne, hxx, hfx⟩ :=
    hH.exists_isotropic_eigenvector_of_norm_ne_one hB hf hz hzn.ne'
  obtain ⟨hwim, y, hy_ne, hyy, hfy⟩ :=
    hH.exists_isotropic_eigenvector_of_norm_ne_one hB hf hw hwn.ne'
  have hz_abs : 1 < |z.re| := by
    rwa [← complex_ofReal_re hzim, Complex.norm_real, Real.norm_eq_abs] at hzn
  have hw_abs : 1 < |w.re| := by
    rwa [← complex_ofReal_re hwim, Complex.norm_real, Real.norm_eq_abs] at hwn
  have hprod_ne : z.re * w.re ≠ 1 := fun h1 ↦ by
    have : |z.re| * |w.re| = 1 := by rw [← abs_mul, h1, abs_one]
    nlinarith
  have hxy : B x y = 0 := bilin_eq_zero_of_eigenvectors hf hprod_ne hfx hfy
  obtain ⟨c, rfl⟩ := hH.exists_smul_eq_of_isotropic hB hxx hyy hxy hx_ne
  have hre_eq : z.re = w.re := by
    have h1 : w.re • (c • x) = z.re • (c • x) := by rw [← hfy, map_smul, hfx, smul_comm]
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_right hy_ne)
  exact Complex.ext hre_eq (hzim.trans hwim.symm)

/-- **Uniqueness of the root inside the open unit disk**: a real Lorentzian isometry has at most
one complex characteristic root `z` with `‖z‖ < 1`. -/
theorem HasHodgeIndexAt.eq_of_aeval_charpoly_of_norm_lt_one {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hf : ∀ x y, B (f x) (f y) = B x y) {z w : ℂ}
    (hz : Polynomial.aeval z f.charpoly = 0) (hzn : ‖z‖ < 1)
    (hw : Polynomial.aeval w f.charpoly = 0) (hwn : ‖w‖ < 1) : z = w := by
  have hsep := hH.separatingLeft hB
  have hzi : 1 < ‖z⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr (ne_zero_of_aeval_charpoly_eq_zero hsep hf hz))).mpr hzn
  have hwi : 1 < ‖w⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr (ne_zero_of_aeval_charpoly_eq_zero hsep hf hw))).mpr hwn
  exact inv_injective (hH.eq_of_aeval_charpoly_of_one_lt_norm hB hf
    (aeval_inv_charpoly_eq_zero hsep hf hz) hzi (aeval_inv_charpoly_eq_zero hsep hf hw) hwi)

/-- **Simplicity of roots off the unit circle**: for a real Lorentzian isometry `f`, every complex
characteristic root `z` with `‖z‖ ≠ 1` is a simple root of `f.charpoly` over `ℂ`. -/
theorem HasHodgeIndexAt.rootMultiplicity_charpoly_eq_one_of_norm_ne_one {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hf : ∀ x y, B (f x) (f y) = B x y) {z : ℂ}
    (hz : Polynomial.aeval z f.charpoly = 0) (hnorm : ‖z‖ ≠ 1) :
    (f.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity z = 1 := by
  obtain ⟨hzim, v, hv_ne, hvv, hfv⟩ :=
    hH.exists_isotropic_eigenvector_of_norm_ne_one hB hf hz hnorm
  set r : ℝ := z.re
  have hzr : (r : ℂ) = z := complex_ofReal_re hzim
  have hr_mul_ne : r * r ≠ 1 := fun h1 ↦ hnorm <| by
    have hn : ‖z‖ = |r| := by rw [← hzr, Complex.norm_real, Real.norm_eq_abs]
    have hsq : |r| ^ 2 = 1 := by rw [sq_abs, sq]; exact h1
    have habs : |r| = 1 := (sq_eq_one_iff.mp hsq).resolve_right (by linarith [abs_nonneg r])
    exact hn.trans habs
  have h2_le : Module.End.genEigenspace f r ((2 : ℕ) : ℕ∞) ≤ Module.End.eigenspace f r := by
    intro w hw
    rw [Module.End.mem_genEigenspace_nat] at hw
    let u : V := f w - r • w
    have hfu : f u = r • u := by
      have h1 : ((f - algebraMap ℝ (Module.End ℝ V) r) ^ 2) w = 0 := hw
      rw [sq, mul_apply_eq_comp] at h1
      have h2 : (f - algebraMap ℝ (Module.End ℝ V) r) w = u := by
        simp [u, Module.algebraMap_end_apply]
      rw [h2] at h1
      simpa [Module.algebraMap_end_apply, sub_eq_zero] using h1
    have hfw : f w = r • w + u := by simp [u]
    have huu : B u u = 0 := bilin_eq_zero_of_eigenvectors hf hr_mul_ne hfu hfu
    have huw : B u w = 0 := by
      have h1 : B u w = r * r * B u w := by
        calc B u w = B (f u) (f w) := (hf u w).symm
          _ = B (r • u) (r • w + u) := by rw [hfu, hfw]
          _ = r * r * B u w + r * B u u := by
            simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
          _ = r * r * B u w := by rw [huu, mul_zero, add_zero]
      exact (mul_eq_zero.mp (by linarith : (r * r - 1) * B u w = 0)).resolve_left
        (sub_ne_zero.mpr hr_mul_ne)
    have hww : B w w = 0 := by
      have h1 : B w w = r * r * B w w := by
        calc B w w = B (f w) (f w) := (hf w w).symm
          _ = B (r • w + u) (r • w + u) := by rw [hfw]
          _ = r * r * B w w + 2 * r * B u w + B u u := by
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hB.eq w u]; ring
          _ = r * r * B w w := by rw [huw, huu]; ring
      exact (mul_eq_zero.mp (by linarith : (r * r - 1) * B w w = 0)).resolve_left
        (sub_ne_zero.mpr hr_mul_ne)
    have hu0 : u = 0 := by
      by_contra hu_ne
      obtain ⟨c, hc⟩ := hH.exists_smul_eq_of_isotropic hB huu hww huw hu_ne
      exact hu_ne (by simp [u, show f w = r • w by rw [hc, map_smul, hfu, smul_comm]])
    exact Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hu0)
  have heig_span : Module.End.eigenspace f r = Submodule.span ℝ {v} := by
    refine le_antisymm (fun u hu ↦ ?_) ?_
    · have hfu := Module.End.mem_eigenspace_iff.mp hu
      obtain ⟨c, rfl⟩ := hH.exists_smul_eq_of_isotropic hB hvv
        (bilin_eq_zero_of_eigenvectors hf hr_mul_ne hfu hfu)
        (bilin_eq_zero_of_eigenvectors hf hr_mul_ne hfv hfu) hv_ne
      exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff]
      exact hfv
  have hrm : f.charpoly.rootMultiplicity r = 1 := by
    rw [← LinearMap.finrank_maxGenEigenspace_eq f r,
      maxGenEigenspace_eq_eigenspace_of_genTwo_le h2_le, heig_span, finrank_span_singleton hv_ne]
  rw [← hzr, show (r : ℂ) = algebraMap ℝ ℂ r from rfl,
    ← Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective r]
  exact hrm

/-- **Orthochronous positivity**: if a real Lorentzian isometry `f` preserves the future cone
(`0 < B h (f h)`), then any complex characteristic root `z` with `1 < ‖z‖` satisfies `1 < z.re`. -/
theorem HasHodgeIndexAt.one_lt_re_of_orthochronous {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hf : ∀ x y, B (f x) (f y) = B x y) (horth : 0 < B h (f h)) {z : ℂ}
    (hz : Polynomial.aeval z f.charpoly = 0) (hnorm : 1 < ‖z‖) : 1 < z.re := by
  obtain ⟨hzim, v, hv_ne, hvv, hfv⟩ :=
    hH.exists_isotropic_eigenvector_of_norm_ne_one hB hf hz hnorm.ne'
  obtain ⟨w, hww, hfw, hhw_pos⟩ : ∃ w : V, B w w = 0 ∧ f w = z.re • w ∧ 0 < B h w := by
    rcases lt_or_gt_of_ne (hH.ne_zero_of_isotropic_ne_zero hvv hv_ne) with hlt | hgt
    · exact ⟨-v, by simpa using hvv, by simp [hfv], by simpa using hlt⟩
    · exact ⟨v, hvv, hfv, hgt⟩
  have hfh_w : 0 < B (f h) w :=
    hH.pairing_pos_of_pos_of_isotropic hB (by rw [hf h h]; exact hH.self_pos) horth hww hhw_pos
  have hprod : 0 < z.re * B (f h) w := by
    have heq : z.re * B (f h) w = B h w := by
      calc z.re * B (f h) w = B (f h) (f w) := by rw [hfw]; simp
        _ = B h w := hf h w
    linarith
  have hre_pos : 0 < z.re := pos_of_mul_pos_left hprod hfh_w.le
  have habs : ‖z‖ = z.re := by
    conv_lhs => rw [← complex_ofReal_re hzim]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre_pos]
  linarith

/-- **Fixed isotropic vector kills roots off the unit circle**: if a real Lorentzian isometry `f`
fixes a nonzero isotropic vector `k`, every complex root `z` of `f.charpoly` has `‖z‖ = 1`. -/
theorem HasHodgeIndexAt.norm_eq_one_of_fixed_isotropic {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hf : ∀ x y, B (f x) (f y) = B x y) (hfix : ∃ k : V, k ≠ 0 ∧ B k k = 0 ∧ f k = k)
    {z : ℂ} (hz : Polynomial.aeval z f.charpoly = 0) : ‖z‖ = 1 := by
  by_contra hnorm
  obtain ⟨k, hk_ne, hkk, hfk⟩ := hfix
  obtain ⟨hzim, v, hv_ne, hvv, hfv⟩ :=
    hH.exists_isotropic_eigenvector_of_norm_ne_one hB hf hz hnorm
  have hre_ne : z.re ≠ 1 := fun h1 ↦ hnorm <| by
    rw [← complex_ofReal_re hzim, h1, Complex.ofReal_one, norm_one]
  have hkv : B k v = 0 :=
    bilin_eq_zero_of_eigenvectors hf (a := 1) (b := z.re) (by simpa using hre_ne)
      (by simpa using hfk) hfv
  obtain ⟨c, rfl⟩ := hH.exists_smul_eq_of_isotropic hB hkk hvv hkv hk_ne
  have h1 : (z.re - 1) • (c • k) = 0 := by rw [sub_smul, ← hfv, map_smul, hfk, one_smul, sub_self]
  exact hre_ne (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hv_ne))

/-- **Fixed timelike vector kills roots off the unit circle**: if a real Lorentzian isometry `f`
fixes a timelike vector `k` (`0 < B k k`), every complex root `z` of `f.charpoly` has `‖z‖ = 1`. -/
theorem HasHodgeIndexAt.norm_eq_one_of_fixed_timelike {B : BilinForm ℝ V} {h : V}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) {f : V →ₗ[ℝ] V}
    (hf : ∀ x y, B (f x) (f y) = B x y) (hfix : ∃ k : V, 0 < B k k ∧ f k = k)
    {z : ℂ} (hz : Polynomial.aeval z f.charpoly = 0) : ‖z‖ = 1 := by
  by_contra hnorm
  obtain ⟨k, hk_pos, hfk⟩ := hfix
  obtain ⟨hzim, v, hv_ne, hvv, hfv⟩ :=
    hH.exists_isotropic_eigenvector_of_norm_ne_one hB hf hz hnorm
  have hre_ne : z.re ≠ 1 := fun h1 ↦ hnorm <| by
    rw [← complex_ofReal_re hzim, h1, Complex.ofReal_one, norm_one]
  have hkv : B k v = 0 :=
    bilin_eq_zero_of_eigenvectors hf (a := 1) (b := z.re) (by simpa using hre_ne)
      (by simpa using hfk) hfv
  exact hv_ne ((hH.of_self_pos hB hk_pos).eq_zero_of_mem_of_norm_eq_zero
    (mem_primitiveSubmodule_iff.mpr hkv) hvv)

/-- **Complex diagonalizability of positive-definite orthogonal operators**: if `f` preserves a
symmetric positive-definite real bilinear form `P`, then `f.baseChange ℂ` is diagonalizable over
`ℂ` (`⨆ z, eigenspace (f.baseChange ℂ) z = ⊤`). -/
theorem posDef_iSup_eigenspace_baseChange_eq_top {P : BilinForm ℝ V}
    (hP : P.IsSymm) (hpos : P.toQuadraticMap.PosDef) {f : V →ₗ[ℝ] V}
    (hf : ∀ x y, P (f x) (f y) = P x y) :
    (⨆ z : ℂ, Module.End.eigenspace (f.baseChange ℂ) z) = ⊤ := by
  let T : Module.End ℂ (ℂ ⊗[ℝ] V) := f.baseChange ℂ
  have hgen : ∀ z : ℂ, T.maxGenEigenspace z = T.eigenspace z := fun z ↦
    maxGenEigenspace_eq_eigenspace_of_genTwo_le fun w hw ↦ by
      rw [Module.End.mem_genEigenspace_nat] at hw
      let u : ℂ ⊗[ℝ] V := T w - z • w
      have hTu : T u = z • u := by
        have h1 : ((T - algebraMap ℂ (Module.End ℂ (ℂ ⊗[ℝ] V)) z) ^ 2) w = 0 := hw
        rw [sq, mul_apply_eq_comp] at h1
        have h2 : (T - algebraMap ℂ (Module.End ℂ (ℂ ⊗[ℝ] V)) z) w = u := by
          simp [u, Module.algebraMap_end_apply]
        rw [h2] at h1
        simpa [Module.algebraMap_end_apply, sub_eq_zero] using h1
      have hTw : T w = z • w + u := by simp [u]
      have hu0 : u = 0 := by
        by_contra hu_ne
        have hHne : P.sesqComplexification u u ≠ 0 :=
          (P.sesqComplexification_self_pos hP hpos hu_ne).ne'
        have hnorm : starRingEnd ℂ z * z = 1 := by
          have h1 := P.sesqComplexification_baseChange_baseChange hf u u
          change P.sesqComplexification (T u) (T u) = P.sesqComplexification u u at h1
          simp only [hTu, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] at h1
          have hzero : (starRingEnd ℂ z * z - 1) * P.sesqComplexification u u = 0 := by
            linear_combination h1
          exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hHne)
        have hstar_ne : starRingEnd ℂ z ≠ 0 :=
          left_ne_zero_of_mul (by rw [hnorm]; exact one_ne_zero)
        have h2 := P.sesqComplexification_baseChange_baseChange hf u w
        change P.sesqComplexification (T u) (T w) = P.sesqComplexification u w at h2
        simp only [hTu, hTw, map_smulₛₗ, LinearMap.smul_apply, map_add, smul_eq_mul] at h2
        have h3 : starRingEnd ℂ z * P.sesqComplexification u u = 0 := by
          linear_combination h2 - P.sesqComplexification u w * hnorm
        exact hHne ((mul_eq_zero.mp h3).resolve_left hstar_ne)
      exact Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hu0)
  simpa [T, hgen] using Module.End.iSup_maxGenEigenspace_eq_top T

/-- If a real Lorentzian isometry `f` fixes a timelike vector `k`, then `f.baseChange ℂ` is
diagonalizable over `ℂ`. -/
theorem HasHodgeIndexAt.iSup_eigenspace_baseChange_eq_top_of_fixed_timelike
    {B : BilinForm ℝ V} {h : V} (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm)
    {f : V →ₗ[ℝ] V} (hf : ∀ x y, B (f x) (f y) = B x y)
    (hfix : ∃ k : V, 0 < B k k ∧ f k = k) :
    (⨆ z : ℂ, Module.End.eigenspace (f.baseChange ℂ) z) = ⊤ := by
  obtain ⟨k, hk_pos, hfk⟩ := hfix
  exact posDef_iSup_eigenspace_baseChange_eq_top (hB.timelikeCompanionForm k)
    (hH.posDef_timelikeCompanionForm hB hk_pos) (timelikeCompanionForm_isometry hf hfk)

end RealLorentzianSpectrum

/-! ### Integral Lorentzian isometries, Galois conjugacy, and finite order -/

section IntegralLorentzian

private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (fun z : ℂ ↦ ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma prod_norm_aroots_minpoly_eq_one {p : ℤ[X]} (hmon : p.Monic)
    (hunit : IsUnit (p.coeff 0)) : ((p.aroots ℂ).map (fun z : ℂ ↦ ‖z‖)).prod = 1 := by
  have hsplit : (p.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  have hcoeff := hsplit.coeff_zero_eq_prod_roots_of_monic (hmon.map (algebraMap ℤ ℂ))
  have hc0 : ((p.coeff 0 : ℤ) : ℂ) = (p.map (algebraMap ℤ ℂ)).coeff 0 := by simp
  rw [← hc0] at hcoeff
  have hnorm_c0 : ‖((p.coeff 0 : ℤ) : ℂ)‖ = 1 := by
    rcases Int.isUnit_iff.mp hunit with h | h <;> simp [h]
  rw [hcoeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_multiset_prod_complex] at hnorm_c0
  simpa [Polynomial.aroots_def] using hnorm_c0

private lemma multiset_prod_gt_one_of_ge_one {s : Multiset ℝ} {a : ℝ} (ha : a ∈ s)
    (ha_gt : 1 < a) (hge : ∀ x ∈ s, 1 ≤ x) : 1 < s.prod := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.prod_cons]
  have ht : 1 ≤ t.prod := Multiset.one_le_prod fun x hx ↦ hge x (Multiset.mem_cons_of_mem hx)
  nlinarith

private lemma multiset_prod_le_one_of_le_one {s : Multiset ℝ}
    (hnn : ∀ x ∈ s, 0 ≤ x) (hle : ∀ x ∈ s, x ≤ 1) : s.prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons]
    have ha_nn : 0 ≤ a := hnn a (Multiset.mem_cons_self a t)
    have ha_le : a ≤ 1 := hle a (Multiset.mem_cons_self a t)
    have ht_le : t.prod ≤ 1 := ih (fun x hx ↦ hnn x (Multiset.mem_cons_of_mem hx))
      (fun x hx ↦ hle x (Multiset.mem_cons_of_mem hx))
    have ht_nn : 0 ≤ t.prod := Multiset.prod_nonneg fun x hx ↦ hnn x (Multiset.mem_cons_of_mem hx)
    nlinarith

private lemma multiset_prod_lt_one_of_le_one {s : Multiset ℝ} {a : ℝ} (ha : a ∈ s)
    (ha_lt : a < 1) (hnn : ∀ x ∈ s, 0 ≤ x) (hle : ∀ x ∈ s, x ≤ 1) : s.prod < 1 := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.prod_cons]
  have ht_nn : 0 ≤ t.prod := Multiset.prod_nonneg fun x hx ↦ hnn x (Multiset.mem_cons_of_mem hx)
  have ht_le : t.prod ≤ 1 := multiset_prod_le_one_of_le_one
    (fun x hx ↦ hnn x (Multiset.mem_cons_of_mem hx))
    (fun x hx ↦ hle x (Multiset.mem_cons_of_mem hx))
  have ha_nn : 0 ≤ a := hnn a (Multiset.mem_cons_self a t)
  nlinarith

variable {M : Type*} [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]

private lemma separatingLeft_of_baseChange_hasHodgeIndexAt {B : BilinForm ℤ M} (hB : B.IsSymm)
    {h : ℝ ⊗[ℤ] M} (hH : (B.baseChange ℝ).HasHodgeIndexAt h) : B.SeparatingLeft :=
  (LinearMap.BilinForm.nondegenerate_of_nondegenerate_baseChange ℝ B (Module.Free.chooseBasis ℤ M)
    (hH.nondegenerate (isSymm_iff.mpr (IsSymm.baseChange ℝ (isSymm_iff.mp hB))))).1

private lemma aeval_real_charpoly_eq_zero_of_int {f : M →ₗ[ℤ] M} {z : ℂ}
    (hz : Polynomial.aeval z f.charpoly = 0) :
    Polynomial.aeval z (f.baseChange ℝ).charpoly = 0 := by
  rw [LinearMap.charpoly_baseChange, Polynomial.aeval_def, Polynomial.eval₂_map,
    show (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ from RingHom.ext_int _ _]
  exact hz

private lemma aeval_charpoly_of_mem_rootSet_minpoly {f : M →ₗ[ℤ] M} {a γ : ℂ}
    (ha : Polynomial.aeval a f.charpoly = 0) (hγ : γ ∈ (minpoly ℚ a).rootSet ℂ) :
    Polynomial.aeval γ f.charpoly = 0 := by
  have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
  have hqa : Polynomial.aeval a (f.charpoly.map (algebraMap ℤ ℚ)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]; exact ha
  have hγq := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ a hqa)
    (Polynomial.aeval_eq_zero_of_mem_rootSet hγ)
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] at hγq
  exact hγq

/-- For an integral Lorentzian isometry `f`, `f.charpoly` is monic in `ℤ[X]` with invertible
constant coefficient `±1`. -/
theorem charpoly_monic_and_isUnit_coeff_zero_of_lorentzian_int {B : BilinForm ℤ M}
    (hB : B.IsSymm) {h : ℝ ⊗[ℤ] M} (hH : (B.baseChange ℝ).HasHodgeIndexAt h)
    {f : M →ₗ[ℤ] M} (hf : ∀ x y, B (f x) (f y) = B x y) :
    f.charpoly.Monic ∧ IsUnit (f.charpoly.coeff 0) :=
  ⟨f.charpoly_monic,
    isUnit_charpoly_coeff_zero_of_isIsometry
      (separatingLeft_of_baseChange_hasHodgeIndexAt hB hH) hf⟩

/-- Every complex root `a` of the characteristic polynomial of an integral Lorentzian isometry is
nonzero and integral over `ℤ`. -/
theorem isIntegral_and_ne_zero_of_aeval_charpoly_int {B : BilinForm ℤ M}
    (hB : B.IsSymm) {h : ℝ ⊗[ℤ] M} (hH : (B.baseChange ℝ).HasHodgeIndexAt h)
    {f : M →ₗ[ℤ] M} (hf : ∀ x y, B (f x) (f y) = B x y) {a : ℂ}
    (ha : Polynomial.aeval a f.charpoly = 0) : a ≠ 0 ∧ IsIntegral ℤ a :=
  ⟨ne_zero_of_aeval_charpoly_eq_zero (separatingLeft_of_baseChange_hasHodgeIndexAt hB hH) hf ha,
    ⟨f.charpoly, f.charpoly_monic, ha⟩⟩

/-- **Galois conjugacy of `a` and `a⁻¹`**: for any integral Lorentzian isometry `f` and any complex
root `a` of `f.charpoly`, `a⁻¹` belongs to `(minpoly ℚ a).rootSet ℂ`. -/
theorem inv_mem_rootSet_minpoly_rat_of_lorentzian_int {B : BilinForm ℤ M}
    (hB : B.IsSymm) {h : ℝ ⊗[ℤ] M} (hH : (B.baseChange ℝ).HasHodgeIndexAt h)
    {f : M →ₗ[ℤ] M} (hf : ∀ x y, B (f x) (f y) = B x y) {a : ℂ}
    (ha : Polynomial.aeval a f.charpoly = 0) : a⁻¹ ∈ (minpoly ℚ a).rootSet ℂ := by
  have hsep := separatingLeft_of_baseChange_hasHodgeIndexAt hB hH
  obtain ⟨ha_ne, hint⟩ := isIntegral_and_ne_zero_of_aeval_charpoly_int hB hH hf ha
  have hBR := isSymm_iff.mpr (IsSymm.baseChange ℝ (isSymm_iff.mp hB))
  have hfR : ∀ x y, B.baseChange ℝ (f.baseChange ℝ x) (f.baseChange ℝ y) = B.baseChange ℝ x y :=
    LinearMap.BilinForm.baseChange_baseChange_baseChange hf
  have hc0_dvd : (minpoly ℤ a).coeff 0 ∣ f.charpoly.coeff 0 := by
    obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hint ha
    exact ⟨q.coeff 0, by rw [hq, Polynomial.mul_coeff_zero]⟩
  have hunit_p : IsUnit ((minpoly ℤ a).coeff 0) :=
    isUnit_of_dvd_unit hc0_dvd (isUnit_charpoly_coeff_zero_of_isIsometry hsep hf)
  have hprod := prod_norm_aroots_minpoly_eq_one (minpoly.monic hint) hunit_p
  have hroot_a : a ∈ (minpoly ℤ a).aroots ℂ := by
    rw [Polynomial.mem_roots ((minpoly.monic hint).map (algebraMap ℤ ℂ)).ne_zero,
      Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval ℤ a
  have hainv_char : Polynomial.aeval a⁻¹ (f.baseChange ℝ).charpoly = 0 :=
    aeval_real_charpoly_eq_zero_of_int (aeval_inv_charpoly_eq_zero hsep hf ha)
  have mem_rat : ∀ γ ∈ (minpoly ℤ a).aroots ℂ, γ ∈ (minpoly ℚ a).rootSet ℂ := fun γ hγ ↦ by
    rw [hint.rootSet_minpoly_rat_eq, Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset]
    exact hγ
  rcases lt_trichotomy ‖a‖ 1 with hlt | heq | hgt
  · have hex : ∃ γ ∈ (minpoly ℤ a).aroots ℂ, 1 < ‖γ‖ := by
      by_contra hno; push Not at hno
      have := multiset_prod_lt_one_of_le_one (Multiset.mem_map_of_mem _ hroot_a) hlt
        (fun x hx ↦ by obtain ⟨γ, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg γ)
        (fun x hx ↦ by obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hx; exact hno γ hγ)
      linarith
    obtain ⟨γ, hγ_aroot, hγ_gt⟩ := hex
    have hγ_rs := mem_rat γ hγ_aroot
    have hγ_eq := hH.eq_of_aeval_charpoly_of_one_lt_norm hBR hfR
      (aeval_real_charpoly_eq_zero_of_int (aeval_charpoly_of_mem_rootSet_minpoly ha hγ_rs)) hγ_gt
      hainv_char (by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr ha_ne)).mpr hlt)
    rwa [← hγ_eq]
  · have hinv_eq : a⁻¹ = starRingEnd ℂ a := inv_eq_of_mul_eq_one_right <| by
      simp [Complex.mul_conj', heq]
    rw [hinv_eq]
    exact starRingEnd_mem_rootSet_minpoly (self_mem_rootSet_minpoly hint.tower_top.isAlgebraic)
  · have hex : ∃ γ ∈ (minpoly ℤ a).aroots ℂ, ‖γ‖ < 1 := by
      by_contra hno; push Not at hno
      have := multiset_prod_gt_one_of_ge_one (Multiset.mem_map_of_mem _ hroot_a) hgt
        (fun x hx ↦ by obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hx; exact hno γ hγ)
      linarith
    obtain ⟨γ, hγ_aroot, hγ_lt⟩ := hex
    have hγ_rs := mem_rat γ hγ_aroot
    have hγ_eq := hH.eq_of_aeval_charpoly_of_norm_lt_one hBR hfR
      (aeval_real_charpoly_eq_zero_of_int (aeval_charpoly_of_mem_rootSet_minpoly ha hγ_rs)) hγ_lt
      hainv_char (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt)
    rwa [← hγ_eq]

/-- For every complex root `a` of the characteristic polynomial of an integral Lorentzian isometry,
`a` and `a⁻¹` have the same minimal polynomial over `ℚ`. -/
theorem minpoly_rat_inv_eq_of_lorentzian_int {B : BilinForm ℤ M}
    (hB : B.IsSymm) {h : ℝ ⊗[ℤ] M} (hH : (B.baseChange ℝ).HasHodgeIndexAt h)
    {f : M →ₗ[ℤ] M} (hf : ∀ x y, B (f x) (f y) = B x y) {a : ℂ}
    (ha : Polynomial.aeval a f.charpoly = 0) : minpoly ℚ a⁻¹ = minpoly ℚ a := by
  have hint := (isIntegral_and_ne_zero_of_aeval_charpoly_int hB hH hf ha).2
  have hmem := inv_mem_rootSet_minpoly_rat_of_lorentzian_int hB hH hf ha
  exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint.tower_top)
    (Polynomial.aeval_eq_zero_of_mem_rootSet hmem) (minpoly.monic hint.tower_top)).symm

/-- For every complex root `a` of the characteristic polynomial of an integral Lorentzian isometry,
`a` and `a⁻¹` have the same minimal polynomial over `ℤ`. -/
theorem minpoly_int_inv_eq_of_lorentzian_int {B : BilinForm ℤ M}
    (hB : B.IsSymm) {h : ℝ ⊗[ℤ] M} (hH : (B.baseChange ℝ).HasHodgeIndexAt h)
    {f : M →ₗ[ℤ] M} (hf : ∀ x y, B (f x) (f y) = B x y) {a : ℂ}
    (ha : Polynomial.aeval a f.charpoly = 0) : minpoly ℤ a⁻¹ = minpoly ℤ a := by
  have hsep := separatingLeft_of_baseChange_hasHodgeIndexAt hB hH
  have hint := (isIntegral_and_ne_zero_of_aeval_charpoly_int hB hH hf ha).2
  have hint_inv := (isIntegral_and_ne_zero_of_aeval_charpoly_int hB hH hf
    (aeval_inv_charpoly_eq_zero hsep hf ha)).2
  have hrat := minpoly_rat_inv_eq_of_lorentzian_int hB hH hf ha
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint_inv,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint] at hrat
  exact Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective hrat

/-- **Salem-or-root-of-unity dichotomy**: every complex root `a` of the characteristic polynomial
of an integral Lorentzian isometry `f` is either a root of unity (`IsOfFinOrder a`) or Galois
conjugate over `ℚ` to the unique real characteristic root `z` with `1 < ‖z‖`. -/
theorem isOfFinOrder_or_exists_real_gt_one_conjugate_of_lorentzian_int {B : BilinForm ℤ M}
    (hB : B.IsSymm) {h : ℝ ⊗[ℤ] M} (hH : (B.baseChange ℝ).HasHodgeIndexAt h)
    {f : M →ₗ[ℤ] M} (hf : ∀ x y, B (f x) (f y) = B x y) {a : ℂ}
    (ha : Polynomial.aeval a f.charpoly = 0) :
    IsOfFinOrder a ∨ ∃ z : ℂ, Polynomial.aeval z f.charpoly = 0 ∧ 1 < ‖z‖ ∧ z.im = 0 ∧
      minpoly ℚ a = minpoly ℚ z := by
  obtain ⟨ha_ne, hint⟩ := isIntegral_and_ne_zero_of_aeval_charpoly_int hB hH hf ha
  by_cases hle : ∀ γ ∈ (minpoly ℚ a).rootSet ℂ, ‖γ‖ ≤ 1
  · exact Or.inl ((hint.eq_zero_or_isOfFinOrder_of_norm_rootSet_le_one hle).resolve_left ha_ne)
  · push Not at hle
    obtain ⟨z, hz_mem, hz_gt⟩ := hle
    have hz_char := aeval_charpoly_of_mem_rootSet_minpoly ha hz_mem
    have hzim := hH.im_eq_zero_of_aeval_charpoly_of_norm_ne_one
      (isSymm_iff.mpr (IsSymm.baseChange ℝ (isSymm_iff.mp hB)))
      (LinearMap.BilinForm.baseChange_baseChange_baseChange hf)
      (aeval_real_charpoly_eq_zero_of_int hz_char) hz_gt.ne'
    have hmin_eq := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint.tower_top)
      (Polynomial.aeval_eq_zero_of_mem_rootSet hz_mem) (minpoly.monic hint.tower_top)
    exact Or.inr ⟨z, hz_char, hz_gt, hzim, hmin_eq⟩

/-- **Salem number criterion**: if `f` is an orthochronous integral Lorentzian isometry and `z : ℂ`
is a characteristic root with `1 < ‖z‖` having a Galois conjugate on the unit circle, then `z.re`
is a Salem number (`Real.IsSalem z.re`). -/
theorem isSalem_re_of_lorentzian_int_of_orthochronous {B : BilinForm ℤ M}
    (hB : B.IsSymm) {h : ℝ ⊗[ℤ] M} (hH : (B.baseChange ℝ).HasHodgeIndexAt h)
    {f : M →ₗ[ℤ] M} (hf : ∀ x y, B (f x) (f y) = B x y)
    (horth : 0 < B.baseChange ℝ h (f.baseChange ℝ h)) {z : ℂ}
    (hz : Polynomial.aeval z f.charpoly = 0) (hnorm : 1 < ‖z‖)
    (hcirc : ∃ w ∈ (minpoly ℚ z).rootSet ℂ, ‖w‖ = 1) : Real.IsSalem z.re := by
  have hBR := isSymm_iff.mpr (IsSymm.baseChange ℝ (isSymm_iff.mp hB))
  have hfR : ∀ x y, B.baseChange ℝ (f.baseChange ℝ x) (f.baseChange ℝ y) = B.baseChange ℝ x y :=
    LinearMap.BilinForm.baseChange_baseChange_baseChange hf
  have hzim := hH.im_eq_zero_of_aeval_charpoly_of_norm_ne_one hBR hfR
    (aeval_real_charpoly_eq_zero_of_int hz) hnorm.ne'
  have hzr : (z.re : ℂ) = z := complex_ofReal_re hzim
  have hgt := hH.one_lt_re_of_orthochronous hBR hfR horth
    (aeval_real_charpoly_eq_zero_of_int hz) hnorm
  have hint_re : IsIntegral ℤ z.re := ⟨f.charpoly, f.charpoly_monic, Complex.ofReal_injective <| by
    rw [Complex.ofReal_zero, ← Complex.coe_algebraMap, Polynomial.hom_eval₂,
      show (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ from RingHom.ext_int _ _]
    simpa [hzr, Polynomial.aeval_def] using hz⟩
  rw [Real.isSalem_iff]
  refine ⟨hgt, ⟨hint_re, fun γ hγ hne ↦ ?_⟩, ?_⟩
  · rw [← minpoly_rat_ofReal, hzr] at hγ
    by_contra! hγ_gt
    exact hne ((hH.eq_of_aeval_charpoly_of_one_lt_norm hBR hfR
      (aeval_real_charpoly_eq_zero_of_int (aeval_charpoly_of_mem_rootSet_minpoly hz hγ)) hγ_gt
      (aeval_real_charpoly_eq_zero_of_int hz) hnorm).trans hzr.symm)
  · obtain ⟨w, hw_mem, hw_norm⟩ := hcirc
    exact ⟨w, by rwa [← minpoly_rat_ofReal, hzr], hw_norm⟩

/-- **Finite order of an integral Lorentzian isometry fixing a timelike vector**: if `f` is an
integral Lorentzian isometry whose real extension fixes a timelike vector `k`, then `f` has finite
order in `Module.End ℤ M` (`IsOfFinOrder f`). -/
theorem isOfFinOrder_of_fixed_timelike_int {B : BilinForm ℤ M} (hB : B.IsSymm)
    {h : ℝ ⊗[ℤ] M} (hH : (B.baseChange ℝ).HasHodgeIndexAt h)
    {f : M →ₗ[ℤ] M} (hf : ∀ x y, B (f x) (f y) = B x y)
    (hfix : ∃ k : ℝ ⊗[ℤ] M, 0 < B.baseChange ℝ k k ∧ f.baseChange ℝ k = k) : IsOfFinOrder f := by
  classical
  have hBR := isSymm_iff.mpr (IsSymm.baseChange ℝ (isSymm_iff.mp hB))
  have hfR : ∀ x y, B.baseChange ℝ (f.baseChange ℝ x) (f.baseChange ℝ y) = B.baseChange ℝ x y :=
    LinearMap.BilinForm.baseChange_baseChange_baseChange hf
  let fR : Module.End ℝ (ℝ ⊗[ℤ] M) := f.baseChange ℝ
  let fC : Module.End ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℤ] M)) := fR.baseChange ℂ
  have hroot_fin : ∀ z : ℂ, Polynomial.aeval z f.charpoly = 0 → IsOfFinOrder z := fun z hz ↦
    (isIntegral_and_ne_zero_of_aeval_charpoly_int hB hH hf hz).2
      |>.forall_mem_rootSet_minpoly_norm_eq_one_iff.mp fun γ hγ ↦
        hH.norm_eq_one_of_fixed_timelike hBR hfR hfix
          (aeval_real_charpoly_eq_zero_of_int (aeval_charpoly_of_mem_rootSet_minpoly hz hγ))
  let S : Finset ℂ := fC.charpoly.roots.toFinset
  let m : ℕ := ∏ z ∈ S, orderOf z
  have hm_pos : 0 < m := Finset.prod_pos fun z hz ↦ by
    rw [orderOf_pos_iff]
    have hr := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz)
    have hfC_cp : fC.charpoly = f.charpoly.map (algebraMap ℤ ℂ) := by
      simp only [fC, fR, LinearMap.charpoly_baseChange, Polynomial.map_map]; congr 1
    rw [Polynomial.IsRoot.def, hfC_cp, Polynomial.eval_map, ← Polynomial.aeval_def] at hr
    exact hroot_fin z hr
  have hfC_pow : fC ^ m = 1 := by
    have hle : (⨆ z : ℂ, fC.eigenspace z) ≤ LinearMap.ker (fC ^ m - 1) :=
      iSup_le fun z x hx ↦ by
        by_cases hx0 : x = 0
        · simp [hx0]
        have hz_mem : z ∈ S := Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots fC.charpoly_monic.ne_zero).mpr
            ((Module.End.hasEigenvalue_iff_isRoot_charpoly fC z).mp
              (Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩)))
        have hz_pow : z ^ m = 1 := by
          obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun w ↦ orderOf w) hz_mem
          change z ^ (∏ w ∈ S, orderOf w) = 1
          rw [hq, pow_mul, pow_orderOf_eq_one, one_pow]
        have hstep : ∀ k : ℕ, (fC ^ k) x = z ^ k • x := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
              Module.End.mem_eigenspace_iff.mp hx, smul_smul, ← pow_succ]
        rw [LinearMap.mem_ker, LinearMap.sub_apply, hstep m, hz_pow, one_smul,
          one_apply_eq_self, sub_self]
    rw [hH.iSup_eigenspace_baseChange_eq_top_of_fixed_timelike hBR hfR hfix, top_le_iff] at hle
    exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp hle)
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨m, hm_pos, ?_⟩
  ext x
  have h1 : (fC ^ m) ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℤ] x)) = (1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℤ] x) := by
    rw [hfC_pow]; rfl
  change ((f.baseChange ℝ).baseChange ℂ ^ m) _ = _ at h1
  rw [← LinearMap.baseChange_pow, ← LinearMap.baseChange_pow,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul] at h1
  have h2 : (1 : ℝ) ⊗ₜ[ℤ] ((f ^ m) x) = (1 : ℝ) ⊗ₜ[ℤ] x := by
    simpa [TauCeti.realPart_one_tmul] using congr_arg (TauCeti.realPart (ℝ ⊗[ℤ] M)) h1
  let b := Module.Free.chooseBasis ℤ M
  apply b.repr.injective
  ext i
  have h3 := congr_arg (fun w : ℝ ⊗[ℤ] M ↦ (b.baseChange ℝ).repr w i) h2
  simp only [Module.Basis.baseChange_repr_tmul, zsmul_eq_mul, mul_one] at h3
  exact Int.cast_injective h3

/-- Explicit positive-power formulation of `isOfFinOrder_of_fixed_timelike_int`. -/
theorem exists_pow_eq_one_of_fixed_timelike_int {B : BilinForm ℤ M} (hB : B.IsSymm)
    {h : ℝ ⊗[ℤ] M} (hH : (B.baseChange ℝ).HasHodgeIndexAt h)
    {f : M →ₗ[ℤ] M} (hf : ∀ x y, B (f x) (f y) = B x y)
    (hfix : ∃ k : ℝ ⊗[ℤ] M, 0 < B.baseChange ℝ k k ∧ f.baseChange ℝ k = k) :
    ∃ m : ℕ, 0 < m ∧ f ^ m = 1 :=
  isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_fixed_timelike_int hB hH hf hfix)

end IntegralLorentzian

section StandardIntegralLorentzian

/-- Specialization of `minpoly_int_inv_eq_of_lorentzian_int` to `lorentzForm ℤ n`. -/
theorem minpoly_int_inv_eq_of_lorentzForm_int {n : ℕ}
    {f : (ℤ × (Fin n → ℤ)) →ₗ[ℤ] (ℤ × (Fin n → ℤ))}
    (hf : ∀ x y, lorentzForm ℤ n (f x) (f y) = lorentzForm ℤ n x y)
    {a : ℂ} (ha : Polynomial.aeval a f.charpoly = 0) : minpoly ℤ a⁻¹ = minpoly ℤ a :=
  minpoly_int_inv_eq_of_lorentzian_int (isSymm_lorentzForm ℤ n)
    (hasHodgeIndexAt_baseChange_lorentzForm ℤ ℝ n) hf ha

/-- Specialization of the Salem-or-root-of-unity dichotomy to `lorentzForm ℤ n`. -/
theorem isOfFinOrder_or_exists_real_gt_one_conjugate_of_lorentzForm_int {n : ℕ}
    {f : (ℤ × (Fin n → ℤ)) →ₗ[ℤ] (ℤ × (Fin n → ℤ))}
    (hf : ∀ x y, lorentzForm ℤ n (f x) (f y) = lorentzForm ℤ n x y)
    {a : ℂ} (ha : Polynomial.aeval a f.charpoly = 0) :
    IsOfFinOrder a ∨ ∃ z : ℂ, Polynomial.aeval z f.charpoly = 0 ∧ 1 < ‖z‖ ∧ z.im = 0 ∧
      minpoly ℚ a = minpoly ℚ z :=
  isOfFinOrder_or_exists_real_gt_one_conjugate_of_lorentzian_int (isSymm_lorentzForm ℤ n)
    (hasHodgeIndexAt_baseChange_lorentzForm ℤ ℝ n) hf ha

/-- Every isometry of `lorentzForm ℤ n` fixing a nonzero isotropic lattice vector has all complex
characteristic roots on the unit circle. -/
theorem norm_eq_one_of_fixed_isotropic_lorentzForm_int {n : ℕ}
    {f : (ℤ × (Fin n → ℤ)) →ₗ[ℤ] (ℤ × (Fin n → ℤ))}
    (hf : ∀ x y, lorentzForm ℤ n (f x) (f y) = lorentzForm ℤ n x y)
    (hfix : ∃ k : ℤ × (Fin n → ℤ), k ≠ 0 ∧ lorentzForm ℤ n k k = 0 ∧ f k = k)
    {z : ℂ} (hz : Polynomial.aeval z f.charpoly = 0) : ‖z‖ = 1 := by
  obtain ⟨k, hk_ne, hkk, hfk⟩ := hfix
  have hkR_ne : (1 : ℝ) ⊗ₜ[ℤ] k ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg (lorentzFormBaseChangeEquiv ℤ ℝ n) h0
    simp only [lorentzFormBaseChangeEquiv_tmul, one_mul, map_zero, eq_intCast] at h1
    have h1a : (k.1 : ℝ) = (0 : ℤ) := by simpa using congr_arg Prod.fst h1
    have h1b : ∀ i : Fin n, (k.2 i : ℝ) = (0 : ℤ) := fun i ↦ by
      simpa using congr_arg (fun p : ℝ × (Fin n → ℝ) ↦ p.2 i) h1
    exact hk_ne (Prod.ext (Int.cast_injective h1a) (funext fun i ↦ Int.cast_injective (h1b i)))
  exact (hasHodgeIndexAt_baseChange_lorentzForm ℤ ℝ n).norm_eq_one_of_fixed_isotropic
    (isSymm_iff.mpr (IsSymm.baseChange ℝ (isSymm_iff.mp (isSymm_lorentzForm ℤ n))))
    (LinearMap.BilinForm.baseChange_baseChange_baseChange hf)
    ⟨1 ⊗ₜ[ℤ] k, hkR_ne, by simp [hkk], by rw [LinearMap.baseChange_tmul, hfk]⟩
    (aeval_real_charpoly_eq_zero_of_int hz)

/-- Every isometry of `lorentzForm ℤ n` fixing a timelike lattice vector has finite order. -/
theorem isOfFinOrder_of_fixed_timelike_lorentzForm_int {n : ℕ}
    {f : (ℤ × (Fin n → ℤ)) →ₗ[ℤ] (ℤ × (Fin n → ℤ))}
    (hf : ∀ x y, lorentzForm ℤ n (f x) (f y) = lorentzForm ℤ n x y)
    (hfix : ∃ k : ℤ × (Fin n → ℤ), 0 < lorentzForm ℤ n k k ∧ f k = k) : IsOfFinOrder f := by
  obtain ⟨k, hk_pos, hfk⟩ := hfix
  exact isOfFinOrder_of_fixed_timelike_int (isSymm_lorentzForm ℤ n)
    (hasHodgeIndexAt_baseChange_lorentzForm ℤ ℝ n) hf
    ⟨1 ⊗ₜ[ℤ] k, by simpa using (Int.cast_pos (R := ℝ)).mpr hk_pos,
      by rw [LinearMap.baseChange_tmul, hfk]⟩

end StandardIntegralLorentzian

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete orthochronous hyperbolic isometry on `ℤ × (Fin 2 → ℤ)` for `lorentzForm ℤ 2`, with
matrix `[[3, 2, 2], [2, 2, 1], [2, 1, 2]]` and dominant eigenvalue `3 + 2√2 > 1`. -/
def lorentzHyperbolicWitness : (ℤ × (Fin 2 → ℤ)) →ₗ[ℤ] (ℤ × (Fin 2 → ℤ)) where
  toFun u :=
    (3 * u.1 + 2 * u.2 0 + 2 * u.2 1,
      ![2 * u.1 + 2 * u.2 0 + u.2 1, 2 * u.1 + u.2 0 + 2 * u.2 1])
  map_add' u v := by
    ext <;> [ (simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)
            ; (rename_i i; fin_cases i <;> dsimp <;> ring) ]
  map_smul' c u := by
    ext <;> [ (simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply]; ring)
            ; (rename_i i; fin_cases i <;> dsimp <;> ring) ]

/-- Definitional unfolding of `lorentzHyperbolicWitness`. -/
theorem lorentzHyperbolicWitness_def (u : ℤ × (Fin 2 → ℤ)) :
    lorentzHyperbolicWitness u =
      (3 * u.1 + 2 * u.2 0 + 2 * u.2 1,
        ![2 * u.1 + 2 * u.2 0 + u.2 1, 2 * u.1 + u.2 0 + 2 * u.2 1]) := by rfl

@[simp, grind =]
theorem lorentzHyperbolicWitness_apply (u : ℤ × (Fin 2 → ℤ)) :
    lorentzHyperbolicWitness u =
      (3 * u.1 + 2 * u.2 0 + 2 * u.2 1,
        ![2 * u.1 + 2 * u.2 0 + u.2 1, 2 * u.1 + u.2 0 + 2 * u.2 1]) := by rfl

/-- `lorentzHyperbolicWitness` is an isometry of `lorentzForm ℤ 2`. -/
theorem isIsometry_lorentzHyperbolicWitness (u v : ℤ × (Fin 2 → ℤ)) :
    lorentzForm ℤ 2 (lorentzHyperbolicWitness u) (lorentzHyperbolicWitness v) =
      lorentzForm ℤ 2 u v := by
  simp only [lorentzForm_apply, lorentzHyperbolicWitness_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `lorentzHyperbolicWitness` is orthochronous at `(1, 0)`. -/
theorem orthochronous_lorentzHyperbolicWitness :
    0 < lorentzForm ℤ 2 (1, 0) (lorentzHyperbolicWitness (1, 0)) := by simp [lorentzForm_apply]

private def finThreeEquivLorentzTwo : (Fin 3 → ℤ) ≃ₗ[ℤ] (ℤ × (Fin 2 → ℤ)) where
  toFun v := (v 0, ![v 1, v 2])
  invFun u := ![u.1, u.2 0, u.2 1]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv _ := by ext <;> [rfl; (rename_i i; fin_cases i <;> rfl)]
  map_add' _ _ := by ext <;> [rfl; (rename_i i; fin_cases i <;> rfl)]
  map_smul' _ _ := by ext <;> [rfl; (rename_i i; fin_cases i <;> rfl)]

/-- The characteristic polynomial of `lorentzHyperbolicWitness` is
`X ^ 3 - 7 * X ^ 2 + 7 * X - 1`. -/
theorem charpoly_lorentzHyperbolicWitness :
    lorentzHyperbolicWitness.charpoly = X ^ 3 - 7 * X ^ 2 + 7 * X - 1 := by
  let b : Module.Basis (Fin 3) ℤ (ℤ × (Fin 2 → ℤ)) :=
    (Pi.basisFun ℤ (Fin 3)).map finThreeEquivLorentzTwo
  rw [← LinearMap.charpoly_toMatrix lorentzHyperbolicWitness b]
  have hM : LinearMap.toMatrix b b lorentzHyperbolicWitness =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 2
        | 1, 0 => 2 | 1, 1 => 2 | 1, 2 => 1
        | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [b, finThreeEquivLorentzTwo, LinearMap.toMatrix_apply]
  rw [hM, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_sub,
    map_ofNat, map_one]
  ring

/-- `3 + 2 * √2` is a real characteristic root strictly greater than `1` of
`lorentzHyperbolicWitness`. -/
theorem aeval_charpoly_lorentzHyperbolicWitness :
    Polynomial.aeval ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ) lorentzHyperbolicWitness.charpoly = 0 ∧
      1 < ‖((3 + 2 * Real.sqrt 2 : ℝ) : ℂ)‖ := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [charpoly_lorentzHyperbolicWitness]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X]
    norm_cast; nlinarith [hsq]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith

/-- Concrete order-`4` spatial rotation on `ℤ × (Fin 2 → ℤ)` fixing `(1, 0)`. -/
def lorentzRotationWitness : (ℤ × (Fin 2 → ℤ)) →ₗ[ℤ] (ℤ × (Fin 2 → ℤ)) where
  toFun u := (u.1, ![-u.2 1, u.2 0])
  map_add' _ _ := by ext <;> [rfl; (rename_i i; fin_cases i <;> simp [neg_add_rev, add_comm])]
  map_smul' _ _ := by ext <;> [rfl; (rename_i i; fin_cases i <;> simp)]

/-- Definitional unfolding of `lorentzRotationWitness`. -/
theorem lorentzRotationWitness_def (u : ℤ × (Fin 2 → ℤ)) :
    lorentzRotationWitness u = (u.1, ![-u.2 1, u.2 0]) := by rfl

@[simp, grind =]
theorem lorentzRotationWitness_apply (u : ℤ × (Fin 2 → ℤ)) :
    lorentzRotationWitness u = (u.1, ![-u.2 1, u.2 0]) := by rfl

/-- `lorentzRotationWitness` is an isometry of `lorentzForm ℤ 2`. -/
theorem isIsometry_lorentzRotationWitness (u v : ℤ × (Fin 2 → ℤ)) :
    lorentzForm ℤ 2 (lorentzRotationWitness u) (lorentzRotationWitness v) =
      lorentzForm ℤ 2 u v := by
  simp only [lorentzForm_apply, lorentzRotationWitness_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `lorentzRotationWitness` fixes the timelike vector `(1, 0)`. -/
theorem lorentzRotationWitness_apply_timelike : lorentzRotationWitness (1, 0) = (1, 0) := by
  ext <;> [rfl; (rename_i i; fin_cases i <;> simp)]

/-- `lorentzRotationWitness` is nontrivial (`≠ id`). -/
theorem lorentzRotationWitness_ne_id : lorentzRotationWitness ≠ LinearMap.id := fun h ↦ by
  have h1 := congr_arg (fun g : (ℤ × (Fin 2 → ℤ)) →ₗ[ℤ] (ℤ × (Fin 2 → ℤ)) ↦ (g (0, ![1, 0])).2 1) h
  norm_num at h1

/-- `lorentzRotationWitness` has finite order. -/
theorem isOfFinOrder_lorentzRotationWitness : IsOfFinOrder lorentzRotationWitness :=
  isOfFinOrder_of_fixed_timelike_lorentzForm_int isIsometry_lorentzRotationWitness
    ⟨(1, 0), by simp, lorentzRotationWitness_apply_timelike⟩

/-- Every complex characteristic root of `lorentzRotationWitness` lies on the unit circle. -/
theorem norm_eq_one_of_aeval_charpoly_lorentzRotationWitness {z : ℂ}
    (hz : Polynomial.aeval z lorentzRotationWitness.charpoly = 0) : ‖z‖ = 1 :=
  (hasHodgeIndexAt_baseChange_lorentzForm ℤ ℝ 2).norm_eq_one_of_fixed_timelike
    (isSymm_iff.mpr (IsSymm.baseChange ℝ (isSymm_iff.mp (isSymm_lorentzForm ℤ 2))))
    (LinearMap.BilinForm.baseChange_baseChange_baseChange isIsometry_lorentzRotationWitness)
    ⟨1 ⊗ₜ[ℤ] (1, 0), by simp,
      by rw [LinearMap.baseChange_tmul, lorentzRotationWitness_apply_timelike]⟩
    (aeval_real_charpoly_eq_zero_of_int hz)

/-- Standard split signature-`(2, 2)` symmetric bilinear form on `Fin 4 → ℝ`, serving as a
sharpness witness that uniqueness of the eigenvalue `> 1` fails without `HasHodgeIndexAt`. -/
def signatureTwoTwoForm : BilinForm ℝ (Fin 4 → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v ↦ u 0 * v 1 + u 1 * v 0 + u 2 * v 3 + u 3 * v 2)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `signatureTwoTwoForm`. -/
theorem signatureTwoTwoForm_def (u v : Fin 4 → ℝ) :
    signatureTwoTwoForm u v = u 0 * v 1 + u 1 * v 0 + u 2 * v 3 + u 3 * v 2 := by rfl

@[simp, grind =]
theorem signatureTwoTwoForm_apply (u v : Fin 4 → ℝ) :
    signatureTwoTwoForm u v = u 0 * v 1 + u 1 * v 0 + u 2 * v 3 + u 3 * v 2 := by rfl

/-- `signatureTwoTwoForm` is symmetric. -/
theorem isSymm_signatureTwoTwoForm : signatureTwoTwoForm.IsSymm :=
  ⟨fun u v ↦ by simp only [signatureTwoTwoForm_apply]; ring⟩

/-- `signatureTwoTwoForm` does not satisfy `HasHodgeIndexAt` at any vector `h`, because `e₀` and
`e₂` span a two-dimensional isotropic subspace. -/
theorem not_hasHodgeIndexAt_signatureTwoTwoForm (h : Fin 4 → ℝ) :
    ¬ signatureTwoTwoForm.HasHodgeIndexAt h := fun hH ↦ by
  let u : Fin 4 → ℝ := ![1, 0, 0, 0]
  let v : Fin 4 → ℝ := ![0, 0, 1, 0]
  have hu_ne : u ≠ 0 := fun h0 ↦ by have := _root_.congr_fun h0 0; norm_num [u] at this
  obtain ⟨c, hc⟩ := hH.exists_smul_eq_of_isotropic isSymm_signatureTwoTwoForm (u := u) (v := v)
    (by norm_num [u]) (by norm_num [v]) (by norm_num [u, v]) hu_ne
  have h2 := _root_.congr_fun hc 2
  norm_num [u, v] at h2

/-- Diagonal isometry `diag(2, 1/2, 3, 1/3)` of `signatureTwoTwoForm`, admitting two distinct real
eigenvalues strictly greater than `1`. -/
noncomputable def signatureTwoTwoIso : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun u := ![2 * u 0, 2⁻¹ * u 1, 3 * u 2, 3⁻¹ * u 3]
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `signatureTwoTwoIso`. -/
theorem signatureTwoTwoIso_def (u : Fin 4 → ℝ) :
    signatureTwoTwoIso u = ![2 * u 0, 2⁻¹ * u 1, 3 * u 2, 3⁻¹ * u 3] := by rfl

@[simp, grind =]
theorem signatureTwoTwoIso_apply (u : Fin 4 → ℝ) :
    signatureTwoTwoIso u = ![2 * u 0, 2⁻¹ * u 1, 3 * u 2, 3⁻¹ * u 3] := by rfl

/-- `signatureTwoTwoIso` is an isometry of `signatureTwoTwoForm`. -/
theorem isIsometry_signatureTwoTwoIso (u v : Fin 4 → ℝ) :
    signatureTwoTwoForm (signatureTwoTwoIso u) (signatureTwoTwoIso v) =
      signatureTwoTwoForm u v := by
  simp only [signatureTwoTwoForm_apply, signatureTwoTwoIso_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Sharpness witness: `signatureTwoTwoIso` has two distinct complex characteristic roots `2` and
`3` strictly outside the unit circle. -/
theorem exists_two_roots_gt_one_signatureTwoTwoIso :
    Polynomial.aeval (2 : ℂ) signatureTwoTwoIso.charpoly = 0 ∧
      Polynomial.aeval (3 : ℂ) signatureTwoTwoIso.charpoly = 0 ∧
      1 < ‖(2 : ℂ)‖ ∧ 1 < ‖(3 : ℂ)‖ ∧ (2 : ℂ) ≠ 3 := by
  let T : Module.End ℝ (Fin 4 → ℝ) := signatureTwoTwoIso
  have heig2 : T.HasEigenvalue 2 :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := (![1, 0, 0, 0] : Fin 4 → ℝ))
      ⟨Module.End.mem_eigenspace_iff.mpr (by ext i; fin_cases i <;> norm_num [T]),
        fun h0 ↦ by have := _root_.congr_fun h0 0; norm_num at this⟩
  have heig3 : T.HasEigenvalue 3 :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := (![0, 0, 1, 0] : Fin 4 → ℝ))
      ⟨Module.End.mem_eigenspace_iff.mpr (by ext i; fin_cases i <;> norm_num [T]),
        fun h0 ↦ by have := _root_.congr_fun h0 2; norm_num at this⟩
  have hr2 := ((Module.End.hasEigenvalue_iff_isRoot_charpoly T 2).mp heig2).map (algebraMap ℝ ℂ)
  have hr3 := ((Module.End.hasEigenvalue_iff_isRoot_charpoly T 3).mp heig3).map (algebraMap ℝ ℂ)
  rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hr2 hr3
  exact ⟨by simpa [T] using hr2, by simpa [T] using hr3, by norm_num, by norm_num, by norm_num⟩

end Witnesses

end LinearMap.BilinForm
