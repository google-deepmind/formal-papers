module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.Ideal

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Symmetric Intertwiners and Factorization into Two Symmetric Matrices

Over an arbitrary field `K` and a finite index type `l`, every square matrix `A : Matrix l l K`
admits an invertible symmetric intertwiner `G : Matrix l l K` satisfying `Aᵀ * G = G * A`
(equivalently `Aᵀ = G * A * G⁻¹`), and therefore factors as a product `A = S₁ * S₂` of two
symmetric matrices in which either the left or the right factor may be chosen invertible (and both
factors are invertible whenever `A` is invertible).

Rather than relying on Jordan canonical form (which requires splitting of the characteristic
polynomial), this module establishes the Frobenius–Taussky–Zassenhaus theorem over arbitrary fields
via the primary cyclic decomposition of `l → K` as a finitely generated torsion `K[X]`-module under
`X ↦ A.mulVecLin`, the orthogonal direct sum `LinearMap.BilinForm.directSum` of self-adjoint
bilinear forms across finite direct sums, and the top-coefficient symmetric bilinear form on
monogenic polynomial quotients `R[X] ⧸ Ideal.span {f}`. Finally, over any nontrivial commutative
ring `R`, every matrix in `Matrix l l R` is symmetric if and only if `Fintype.card l ≤ 1`,
witnessed for `2 ≤ Fintype.card l` by off-diagonal elementary transvections `1 + single i j 1`.

## Main declarations

- `Polynomial.monicQuotTopCoeffForm`, `Polynomial.monicQuotTopCoeffForm_def`,
  `Polynomial.monicQuotTopCoeffForm_mk`, `Polynomial.isSymm_monicQuotTopCoeffForm`,
  `Polynomial.monicQuotTopCoeffForm_comm`, `Polynomial.monicQuotTopCoeffForm_mul_left`,
  `Polynomial.monicQuotTopCoeffForm_smul_left`, `Polynomial.monicQuotTopCoeffForm_mk_X_mul_left`,
  `Polynomial.monicQuotTopCoeffForm_mk_leadingCoeff_inv_mul_X_pow`,
  `Polynomial.nondegenerate_monicQuotTopCoeffForm`,
  `Polynomial.monicQuotTopCoeffForm_ne_zero_of_pos_natDegree`,
  `Polynomial.monicQuotTopCoeffForm_eq_zero_of_natDegree_eq_zero`: top-coefficient symmetric
  bilinear form on `R[X] ⧸ Ideal.span {f}` for monic `f`, shift self-adjointness, nondegeneracy over
  fields, and nontriviality/triviality witnesses.
- `LinearMap.BilinForm.directSum`, `LinearMap.BilinForm.directSum_def`,
  `LinearMap.BilinForm.directSum_apply`, `LinearMap.BilinForm.isSymm_directSum`,
  `LinearMap.BilinForm.directSum_lmap_left`, `LinearMap.BilinForm.directSum_map_left`,
  `LinearMap.BilinForm.nondegenerate_directSum`: orthogonal direct sum of bilinear forms on
  `DirectSum ι M`, preserving symmetry, componentwise self-adjointness, and nondegeneracy.
- `Matrix.exists_isSymm_isUnit_transpose_mul_eq`, `Matrix.exists_isSymm_isUnit_mul_transpose_eq`,
  `Matrix.exists_transpose_eq_conj_isSymm`, `Matrix.exists_eq_conj_transpose_isSymm`: existence of
  invertible symmetric intertwiners realizing similarity between `A` and `Aᵀ`.
- `Matrix.exists_isSymm_mul_isSymm_left_isUnit`, `Matrix.exists_isSymm_mul_isSymm_right_isUnit`,
  `Matrix.exists_isSymm_mul_isSymm`, `Matrix.IsUnit.exists_isSymm_mul_isSymm_isUnit`: two-factor
  symmetric decompositions of arbitrary and invertible matrices over fields.
- `Matrix.isSymm_of_subsingleton`, `Matrix.isUnit_one_add_single_of_ne`,
  `Matrix.not_isSymm_one_add_single_of_ne`, `Matrix.exists_isUnit_not_isSymm_of_two_le_card`,
  `Matrix.forall_isSymm_iff_card_le_one`: sharp dimension threshold `Fintype.card l ≤ 1` and
  optimality of two symmetric factors.

## References

* Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong, *Reduced-order modeling of Hamiltonian
  dynamics based on symplectic neural networks*, arXiv:2508.11911 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- For a monic polynomial `f : R[X]` over a commutative ring `R`, `monicQuotTopCoeffForm hf` is the
`R`-bilinear form on `R[X] ⧸ Ideal.span {f}` sending residue classes `(ū, w̄)` to the
`(f.natDegree - 1)`-st coefficient of `(u * w) %ₘ f`. -/
noncomputable def monicQuotTopCoeffForm {f : R[X]} (hf : f.Monic) :
    LinearMap.BilinForm R (R[X] ⧸ Ideal.span {f}) :=
  (LinearMap.mul R (R[X] ⧸ Ideal.span {f})).compr₂
    (Submodule.liftQ ((Ideal.span {f}).restrictScalars R)
      ((lcoeff R (f.natDegree - 1)).comp (modByMonicHom f))
      ((ker_modByMonicHom hf).symm.trans_le (LinearMap.ker_le_ker_comp _ _)))

/-- Explicit unfolding of `Polynomial.monicQuotTopCoeffForm` as quotient multiplication composed
with the descended `(f.natDegree - 1)`-st remainder-coefficient functional. -/
theorem monicQuotTopCoeffForm_def {f : R[X]} (hf : f.Monic) :
    monicQuotTopCoeffForm hf =
      (LinearMap.mul R (R[X] ⧸ Ideal.span {f})).compr₂
        (Submodule.liftQ ((Ideal.span {f}).restrictScalars R)
          ((lcoeff R (f.natDegree - 1)).comp (modByMonicHom f))
          ((ker_modByMonicHom hf).symm.trans_le (LinearMap.ker_le_ker_comp _ _))) := by
  rfl

private lemma monicQuotTopCoeffForm_apply_eq {f : R[X]} (hf : f.Monic)
    (x y : R[X] ⧸ Ideal.span {f}) :
    monicQuotTopCoeffForm hf x y =
      Submodule.liftQ ((Ideal.span {f}).restrictScalars R)
        ((lcoeff R (f.natDegree - 1)).comp (modByMonicHom f))
        ((ker_modByMonicHom hf).symm.trans_le (LinearMap.ker_le_ker_comp _ _)) (x * y) := by
  rfl

/-- Evaluating `Polynomial.monicQuotTopCoeffForm` on residue classes extracts the
`(f.natDegree - 1)`-st coefficient of the monic Euclidean remainder `(u * w) %ₘ f`. -/
@[simp, grind =]
theorem monicQuotTopCoeffForm_mk {f : R[X]} (hf : f.Monic) (u w : R[X]) :
    monicQuotTopCoeffForm hf (Ideal.Quotient.mk (Ideal.span {f}) u)
      (Ideal.Quotient.mk (Ideal.span {f}) w) = ((u * w) %ₘ f).coeff (f.natDegree - 1) := by
  rw [monicQuotTopCoeffForm_apply_eq, ← map_mul]
  rfl

/-- The top-coefficient bilinear form on `R[X] ⧸ Ideal.span {f}` is symmetric. -/
theorem isSymm_monicQuotTopCoeffForm {f : R[X]} (hf : f.Monic) :
    (monicQuotTopCoeffForm hf).IsSymm :=
  ⟨fun x y ↦ by rw [monicQuotTopCoeffForm_apply_eq, monicQuotTopCoeffForm_apply_eq, mul_comm]⟩

/-- Symmetry of `Polynomial.monicQuotTopCoeffForm` expressed pointwise. -/
theorem monicQuotTopCoeffForm_comm {f : R[X]} (hf : f.Monic)
    (x y : R[X] ⧸ Ideal.span {f}) :
    monicQuotTopCoeffForm hf x y = monicQuotTopCoeffForm hf y x :=
  (isSymm_monicQuotTopCoeffForm hf).eq x y

/-- Multiplication by any element of `R[X] ⧸ Ideal.span {f}` is self-adjoint with respect to
`Polynomial.monicQuotTopCoeffForm`. -/
theorem monicQuotTopCoeffForm_mul_left {f : R[X]} (hf : f.Monic)
    (z x y : R[X] ⧸ Ideal.span {f}) :
    monicQuotTopCoeffForm hf (z * x) y = monicQuotTopCoeffForm hf x (z * y) := by
  rw [monicQuotTopCoeffForm_apply_eq, monicQuotTopCoeffForm_apply_eq, mul_assoc, mul_left_comm]

/-- Scalar multiplication by any polynomial `p : R[X]` on `R[X] ⧸ Ideal.span {f}` is self-adjoint
with respect to `Polynomial.monicQuotTopCoeffForm`. -/
theorem monicQuotTopCoeffForm_smul_left {f : R[X]} (hf : f.Monic)
    (p : R[X]) (x y : R[X] ⧸ Ideal.span {f}) :
    monicQuotTopCoeffForm hf (p • x) y = monicQuotTopCoeffForm hf x (p • y) := by
  rw [monicQuotTopCoeffForm_apply_eq, monicQuotTopCoeffForm_apply_eq, smul_mul_assoc,
    mul_smul_comm]

/-- Multiplication by the residue class of `X` on `R[X] ⧸ Ideal.span {f}` is self-adjoint with
respect to `Polynomial.monicQuotTopCoeffForm`. -/
theorem monicQuotTopCoeffForm_mk_X_mul_left {f : R[X]} (hf : f.Monic)
    (x y : R[X] ⧸ Ideal.span {f}) :
    monicQuotTopCoeffForm hf (Ideal.Quotient.mk (Ideal.span {f}) X * x) y =
      monicQuotTopCoeffForm hf x (Ideal.Quotient.mk (Ideal.span {f}) X * y) :=
  monicQuotTopCoeffForm_mul_left hf (Ideal.Quotient.mk (Ideal.span {f}) X) x y

/-- Over a nontrivial commutative ring `R`, `Polynomial.monicQuotTopCoeffForm hf` is nonzero
whenever `f` is monic of positive degree. -/
theorem monicQuotTopCoeffForm_ne_zero_of_pos_natDegree [Nontrivial R] {f : R[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) :
    monicQuotTopCoeffForm hf ≠ 0 := by
  intro h0
  have heval := LinearMap.congr_fun
    (LinearMap.congr_fun h0 (Ideal.Quotient.mk (Ideal.span {f}) 1))
    (Ideal.Quotient.mk (Ideal.span {f}) (X ^ (f.natDegree - 1)))
  rw [monicQuotTopCoeffForm_mk, one_mul, LinearMap.zero_apply, LinearMap.zero_apply] at heval
  have hmod : X ^ (f.natDegree - 1) %ₘ f = X ^ (f.natDegree - 1) := by
    rw [modByMonic_eq_self_iff hf, degree_X_pow, degree_eq_natDegree hf.ne_zero]
    exact Nat.cast_lt.mpr (Nat.sub_lt hd Nat.one_pos)
  rw [hmod, coeff_X_pow_self] at heval
  exact one_ne_zero heval

/-- When `f : R[X]` is monic of degree `0`, `Polynomial.monicQuotTopCoeffForm hf = 0`. -/
theorem monicQuotTopCoeffForm_eq_zero_of_natDegree_eq_zero {f : R[X]} (hf : f.Monic)
    (hd : f.natDegree = 0) :
    monicQuotTopCoeffForm hf = 0 :=
  LinearMap.BilinForm.ext fun x y ↦ by
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hf1 : f = 1 := by
      rw [eq_C_of_natDegree_eq_zero hd]
      simpa [leadingCoeff, hd] using congrArg C hf
    simp [hf1]

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Over a field `K`, for any monic polynomial `f : K[X]` and any polynomial `u : K[X]` whose
residue class modulo `Ideal.span {f}` is nonzero, pairing `ū` with the normalized complementary
monomial `C (u %ₘ f).leadingCoeff⁻¹ * X ^ (f.natDegree - 1 - (u %ₘ f).natDegree)` under
`Polynomial.monicQuotTopCoeffForm hf` evaluates to `1`. -/
theorem monicQuotTopCoeffForm_mk_leadingCoeff_inv_mul_X_pow {f : K[X]} (hf : f.Monic) {u : K[X]}
    (hu : Ideal.Quotient.mk (Ideal.span {f}) u ≠ 0) :
    monicQuotTopCoeffForm hf (Ideal.Quotient.mk (Ideal.span {f}) u)
      (Ideal.Quotient.mk (Ideal.span {f})
        (C (u %ₘ f).leadingCoeff⁻¹ * X ^ (f.natDegree - 1 - (u %ₘ f).natDegree))) = 1 := by
  set r := u %ₘ f
  have hr0 : r ≠ 0 := by
    intro h0
    apply hu
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (modByMonic_eq_zero_iff_dvd hf).mp h0
  have hrdeg : r.natDegree < f.natDegree := by
    have hlt := degree_modByMonic_lt u hf
    rw [degree_eq_natDegree hr0, degree_eq_natDegree hf.ne_zero] at hlt
    exact Nat.cast_lt.mp hlt
  set w := C r.leadingCoeff⁻¹ * X ^ (f.natDegree - 1 - r.natDegree)
  have hmk : Ideal.Quotient.mk (Ideal.span {f}) u = Ideal.Quotient.mk (Ideal.span {f}) r := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨u /ₘ f, sub_eq_of_eq_add' (modByMonic_add_div u f).symm⟩
  rw [hmk, monicQuotTopCoeffForm_mk]
  have hw0 : w ≠ 0 := by simp [w, hr0]
  have hrw_monic : (r * w).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C_mul_X_pow]
    exact mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hr0)
  have hrw_deg : (r * w).natDegree = f.natDegree - 1 := by
    rw [natDegree_mul hr0 hw0,
      natDegree_C_mul_X_pow _ _ (inv_ne_zero (leadingCoeff_ne_zero.mpr hr0))]
    omega
  have hrw_mod : (r * w) %ₘ f = r * w := by
    rw [modByMonic_eq_self_iff hf, degree_eq_natDegree hrw_monic.ne_zero,
      degree_eq_natDegree hf.ne_zero, hrw_deg]
    exact Nat.cast_lt.mpr (Nat.sub_lt (Nat.zero_lt_of_lt hrdeg) Nat.one_pos)
  rw [hrw_mod, ← hrw_deg]
  exact hrw_monic.leadingCoeff

/-- Over a field `K`, `Polynomial.monicQuotTopCoeffForm hf` is nondegenerate on
`K[X] ⧸ Ideal.span {f}` for every monic polynomial `f : K[X]`. -/
theorem nondegenerate_monicQuotTopCoeffForm {f : K[X]} (hf : f.Monic) :
    (monicQuotTopCoeffForm hf).Nondegenerate := by
  have hleft : (monicQuotTopCoeffForm hf).SeparatingLeft := by
    intro x hx
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    by_contra hu
    have h1 := monicQuotTopCoeffForm_mk_leadingCoeff_inv_mul_X_pow hf hu
    rw [hx] at h1
    exact zero_ne_one h1
  exact ⟨hleft, fun x hx ↦ hleft x fun y ↦ (monicQuotTopCoeffForm_comm hf x y).trans (hx y)⟩

end Field

end Polynomial

namespace LinearMap.BilinForm

section CommSemiring

variable {R ι : Type*} [CommSemiring R] [Fintype ι] {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Orthogonal direct sum of a finite family of `R`-bilinear forms `B i` on `M i`, sending
`(m, n)` in `DirectSum ι M` to `∑ i, B i (m i) (n i)`. -/
def directSum (B : ∀ i, LinearMap.BilinForm R (M i)) :
    LinearMap.BilinForm R (DirectSum ι M) :=
  ∑ i : ι, (B i).comp (DirectSum.component R ι M i) (DirectSum.component R ι M i)

/-- Explicit unfolding of `LinearMap.BilinForm.directSum` as the finite sum of coordinate pullbacks
along `DirectSum.component`. -/
theorem directSum_def (B : ∀ i, LinearMap.BilinForm R (M i)) :
    directSum B =
      ∑ i : ι, (B i).comp (DirectSum.component R ι M i) (DirectSum.component R ι M i) := by
  rfl

/-- Evaluating `LinearMap.BilinForm.directSum B` sums the componentwise pairings `B i (m i) (n i)`
over `i : ι`. -/
@[simp, grind =]
theorem directSum_apply (B : ∀ i, LinearMap.BilinForm R (M i)) (m n : DirectSum ι M) :
    directSum B m n = ∑ i : ι, B i (m i) (n i) := by
  simp [directSum, ← DirectSum.apply_eq_component]

/-- If every `B i` is symmetric, then `LinearMap.BilinForm.directSum B` is symmetric. -/
theorem isSymm_directSum {B : ∀ i, LinearMap.BilinForm R (M i)} (hB : ∀ i, (B i).IsSymm) :
    (directSum B).IsSymm :=
  ⟨fun m n ↦ by
    simp only [directSum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (hB i).eq (m i) (n i)⟩

/-- If each `R`-linear endomorphism `T i : M i →ₗ[R] M i` is self-adjoint with respect to `B i`,
then `DirectSum.lmap T` is self-adjoint with respect to `LinearMap.BilinForm.directSum B`. -/
theorem directSum_lmap_left {B : ∀ i, LinearMap.BilinForm R (M i)} {T : ∀ i, M i →ₗ[R] M i}
    (hT : ∀ i x y, B i (T i x) y = B i x (T i y)) (m n : DirectSum ι M) :
    directSum B (DirectSum.lmap T m) n = directSum B m (DirectSum.lmap T n) := by
  simp only [directSum_apply, DirectSum.lmap_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hT i (m i) (n i)

/-- If each additive endomorphism `T i : M i →+ M i` is self-adjoint with respect to `B i`, then
`DirectSum.map T` is self-adjoint with respect to `LinearMap.BilinForm.directSum B`. -/
theorem directSum_map_left {B : ∀ i, LinearMap.BilinForm R (M i)} {T : ∀ i, M i →+ M i}
    (hT : ∀ i x y, B i (T i x) y = B i x (T i y)) (m n : DirectSum ι M) :
    directSum B (DirectSum.map T m) n = directSum B m (DirectSum.map T n) := by
  simp only [directSum_apply, DirectSum.map_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hT i (m i) (n i)

/-- If every `B i` is nondegenerate, then `LinearMap.BilinForm.directSum B` is nondegenerate. -/
theorem nondegenerate_directSum {B : ∀ i, LinearMap.BilinForm R (M i)}
    (hB : ∀ i, (B i).Nondegenerate) :
    (directSum B).Nondegenerate := by
  classical
  refine ⟨fun m hm ↦ ?_, fun n hn ↦ ?_⟩
  · ext i
    rw [DirectSum.zero_apply]
    refine (hB i).1 (m i) fun y ↦ ?_
    have hmi := hm (DirectSum.lof R ι M i y)
    rw [directSum_apply, Finset.sum_eq_single i] at hmi
    · simpa using hmi
    · intro j _ hji
      simp [DirectSum.apply_eq_component R, DirectSum.component.of, hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · ext i
    rw [DirectSum.zero_apply]
    refine (hB i).2 (n i) fun x ↦ ?_
    have hni := hn (DirectSum.lof R ι M i x)
    rw [directSum_apply, Finset.sum_eq_single i] at hni
    · simpa using hni
    · intro j _ hji
      simp [DirectSum.apply_eq_component R, DirectSum.component.of, hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

end CommSemiring

end LinearMap.BilinForm

namespace Matrix

open Polynomial

private lemma exists_bilinForm_quotient_span {K : Type*} [Field K] {q : K[X]} (hq : q ≠ 0) :
    ∃ B : LinearMap.BilinForm K (K[X] ⧸ (K[X] ∙ q)),
      B.IsSymm ∧ B.Nondegenerate ∧ ∀ x y, B ((X : K[X]) • x) y = B x ((X : K[X]) • y) := by
  have hc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  set f : K[X] := C q.leadingCoeff⁻¹ * q
  have hf : f.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc]
  let u0 : K[X]ˣ :=
    ⟨C q.leadingCoeff⁻¹, C q.leadingCoeff,
      by rw [← C_mul, inv_mul_cancel₀ hc, C_1],
      by rw [← C_mul, mul_inv_cancel₀ hc, C_1]⟩
  have hspan : (K[X] ∙ q) = Ideal.span {f} := by
    change Ideal.span {q} = Ideal.span {f}
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨u0, by simp [u0, f, mul_comm]⟩
  let eqv := Submodule.quotEquivOfEq (K[X] ∙ q) (Ideal.span {f}) hspan
  let eqvK : (K[X] ⧸ (K[X] ∙ q)) ≃ₗ[K] (K[X] ⧸ Ideal.span {f}) := eqv.restrictScalars K
  refine ⟨(monicQuotTopCoeffForm hf).congr eqvK.symm, ?_, ?_, ?_⟩
  · exact ⟨fun x y ↦ by
      simp only [LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm]
      exact monicQuotTopCoeffForm_comm hf (eqvK x) (eqvK y)⟩
  · exact (nondegenerate_monicQuotTopCoeffForm hf).congr eqvK.symm
  · intro x y
    simp only [LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm]
    have hX (z : K[X] ⧸ (K[X] ∙ q)) : eqvK ((X : K[X]) • z) = (X : K[X]) • eqvK z :=
      eqv.map_smul X z
    rw [hX x, hX y, monicQuotTopCoeffForm_smul_left]

/-- **Frobenius–Taussky–Zassenhaus symmetric intertwiner theorem**: over any field `K` and finite
index type `l`, every square matrix `A : Matrix l l K` admits an invertible symmetric matrix `G`
satisfying `Aᵀ * G = G * A`. -/
theorem exists_isSymm_isUnit_transpose_mul_eq {l K : Type*} [Fintype l] [DecidableEq l] [Field K]
    (A : Matrix l l K) :
    ∃ G : Matrix l l K, G.IsSymm ∧ IsUnit G ∧ Aᵀ * G = G * A := by
  classical
  have htor : Module.IsTorsion K[X] (Module.AEval K (l → K) A.mulVecLin) :=
    Module.AEval.isTorsion_of_finiteDimensional K (l → K) A.mulVecLin
  obtain ⟨ι, _, p, hp, e, ⟨Φ⟩⟩ := Module.equiv_directSum_of_isTorsion htor
  have hB : ∀ i : ι, ∃ B : LinearMap.BilinForm K (K[X] ⧸ (K[X] ∙ p i ^ e i)),
      B.IsSymm ∧ B.Nondegenerate ∧ ∀ x y, B ((X : K[X]) • x) y = B x ((X : K[X]) • y) :=
    fun i ↦ exists_bilinForm_quotient_span (pow_ne_zero (e i) (hp i).ne_zero)
  choose B hB_symm hB_nondeg hB_X using hB
  let Bsum : LinearMap.BilinForm K (DirectSum ι (fun i ↦ K[X] ⧸ (K[X] ∙ p i ^ e i))) :=
    LinearMap.BilinForm.directSum B
  have hBsum_symm : Bsum.IsSymm := LinearMap.BilinForm.isSymm_directSum hB_symm
  have hBsum_nondeg : Bsum.Nondegenerate := LinearMap.BilinForm.nondegenerate_directSum hB_nondeg
  let T (i : ι) : (K[X] ⧸ (K[X] ∙ p i ^ e i)) →ₗ[K] (K[X] ⧸ (K[X] ∙ p i ^ e i)) :=
    (DistribSMul.toLinearMap K (K[X] ⧸ (K[X] ∙ p i ^ e i)) (X : K[X]))
  have hBsum_X (m n : DirectSum ι (fun i ↦ K[X] ⧸ (K[X] ∙ p i ^ e i))) :
      Bsum ((X : K[X]) • m) n = Bsum m ((X : K[X]) • n) :=
    LinearMap.BilinForm.directSum_lmap_left (T := T) hB_X m n
  let ψ : (l → K) ≃ₗ[K] DirectSum ι (fun i ↦ K[X] ⧸ (K[X] ∙ p i ^ e i)) :=
    (Module.AEval.of K (l → K) A.mulVecLin).trans (Φ.restrictScalars K)
  let BV : LinearMap.BilinForm K (l → K) := Bsum.congr ψ.symm
  have hBV_symm : BV.IsSymm := ⟨fun v w ↦ by
    simp only [BV, LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm]
    exact hBsum_symm.eq (ψ v) (ψ w)⟩
  have hBV_nondeg : BV.Nondegenerate := hBsum_nondeg.congr ψ.symm
  have hBV_A (v w : l → K) : BV (A.mulVecLin v) w = BV v (A.mulVecLin w) := by
    simp only [BV, LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm]
    have hψ (z : l → K) : ψ (A.mulVecLin z) = (X : K[X]) • ψ z := by
      simp only [ψ, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
      change Φ (Module.AEval.of K (l → K) A.mulVecLin (A.mulVecLin • z)) = _
      rw [← Module.AEval.X_smul_of, Φ.map_smul]
    rw [hψ v, hψ w, hBsum_X]
  let G : Matrix l l K := LinearMap.BilinForm.toMatrix' BV
  refine ⟨G, LinearMap.BilinForm.isSymm_toMatrix'_iff_isSymm.mpr hBV_symm, ?_, ?_⟩
  · rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← nondegenerate_iff_det_ne_zero]
    exact LinearMap.BilinForm.nondegenerate_toMatrix'_iff.mpr hBV_nondeg
  · have hcomp : BV.compLeft A.mulVecLin = BV.compRight A.mulVecLin :=
      LinearMap.BilinForm.ext fun v w ↦ hBV_A v w
    simpa [G, LinearMap.BilinForm.toMatrix'_compLeft, LinearMap.BilinForm.toMatrix'_compRight,
      Matrix.toMatrix'_mulVecLin] using congrArg LinearMap.BilinForm.toMatrix' hcomp

/-- Dual form of `Matrix.exists_isSymm_isUnit_transpose_mul_eq`: over any field `K` and finite
index type `l`, every matrix `A : Matrix l l K` admits an invertible symmetric matrix `H`
satisfying `A * H = H * Aᵀ`. -/
theorem exists_isSymm_isUnit_mul_transpose_eq {l K : Type*} [Fintype l] [DecidableEq l] [Field K]
    (A : Matrix l l K) :
    ∃ H : Matrix l l K, H.IsSymm ∧ IsUnit H ∧ A * H = H * Aᵀ := by
  simpa only [transpose_transpose] using exists_isSymm_isUnit_transpose_mul_eq Aᵀ

/-- Over any field `K` and finite index type `l`, every matrix `A : Matrix l l K` is conjugate to
its transpose `Aᵀ` by an invertible symmetric matrix `G`, i.e., `Aᵀ = G * A * G⁻¹`. -/
theorem exists_transpose_eq_conj_isSymm {l K : Type*} [Fintype l] [DecidableEq l] [Field K]
    (A : Matrix l l K) :
    ∃ G : Matrix l l K, G.IsSymm ∧ IsUnit G ∧ Aᵀ = G * A * G⁻¹ := by
  obtain ⟨G, hGs, hGu, hGA⟩ := exists_isSymm_isUnit_transpose_mul_eq A
  refine ⟨G, hGs, hGu, ?_⟩
  rw [← hGA, Matrix.mul_assoc, mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hGu), Matrix.mul_one]

/-- Dual conjugation form of `Matrix.exists_transpose_eq_conj_isSymm`: every matrix
`A : Matrix l l K` over a field `K` satisfies `A = H * Aᵀ * H⁻¹` for some invertible symmetric
matrix `H`. -/
theorem exists_eq_conj_transpose_isSymm {l K : Type*} [Fintype l] [DecidableEq l] [Field K]
    (A : Matrix l l K) :
    ∃ H : Matrix l l K, H.IsSymm ∧ IsUnit H ∧ A = H * Aᵀ * H⁻¹ := by
  simpa only [transpose_transpose] using exists_transpose_eq_conj_isSymm Aᵀ

/-- Every square matrix `A : Matrix l l K` over a field `K` factors as `A = S₁ * S₂` with `S₁, S₂`
symmetric and `S₁` invertible. -/
theorem exists_isSymm_mul_isSymm_left_isUnit {l K : Type*} [Fintype l] [DecidableEq l] [Field K]
    (A : Matrix l l K) :
    ∃ S₁ S₂ : Matrix l l K, S₁.IsSymm ∧ S₂.IsSymm ∧ IsUnit S₁ ∧ A = S₁ * S₂ := by
  obtain ⟨G, hGs, hGu, hGA⟩ := exists_isSymm_isUnit_transpose_mul_eq A
  have hdet : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hGu
  refine ⟨G⁻¹, G * A, ?_, ?_, isUnit_nonsing_inv_iff.mpr hGu, ?_⟩
  · rw [IsSymm, transpose_nonsing_inv, hGs.eq]
  · rw [IsSymm, transpose_mul, hGs.eq, hGA]
  · rw [← Matrix.mul_assoc, nonsing_inv_mul G hdet, Matrix.one_mul]

/-- Every square matrix `A : Matrix l l K` over a field `K` factors as `A = S₁ * S₂` with `S₁, S₂`
symmetric and `S₂` invertible. -/
theorem exists_isSymm_mul_isSymm_right_isUnit {l K : Type*} [Fintype l] [DecidableEq l] [Field K]
    (A : Matrix l l K) :
    ∃ S₁ S₂ : Matrix l l K, S₁.IsSymm ∧ S₂.IsSymm ∧ IsUnit S₂ ∧ A = S₁ * S₂ := by
  obtain ⟨T₁, T₂, hT1, hT2, hu1, hAT⟩ := exists_isSymm_mul_isSymm_left_isUnit Aᵀ
  refine ⟨T₂, T₁, hT2, hT1, hu1, ?_⟩
  have h := congrArg transpose hAT
  rwa [transpose_transpose, transpose_mul, hT1.eq, hT2.eq] at h

/-- **Frobenius–Taussky–Zassenhaus two-factor theorem**: over any field `K` and finite index type
`l`, every matrix `A : Matrix l l K` is a product of two symmetric matrices. -/
theorem exists_isSymm_mul_isSymm {l K : Type*} [Fintype l] [Field K]
    (A : Matrix l l K) :
    ∃ S₁ S₂ : Matrix l l K, S₁.IsSymm ∧ S₂.IsSymm ∧ A = S₁ * S₂ := by
  classical
  obtain ⟨S₁, S₂, h1, h2, _, hA⟩ := exists_isSymm_mul_isSymm_left_isUnit A
  exact ⟨S₁, S₂, h1, h2, hA⟩

/-- Every invertible matrix `A : Matrix l l K` over a field `K` factors as a product `A = S₁ * S₂`
of two invertible symmetric matrices. -/
theorem IsUnit.exists_isSymm_mul_isSymm_isUnit {l K : Type*} [Fintype l] [DecidableEq l] [Field K]
    {A : Matrix l l K} (hA : IsUnit A) :
    ∃ S₁ S₂ : Matrix l l K, S₁.IsSymm ∧ S₂.IsSymm ∧ IsUnit S₁ ∧ IsUnit S₂ ∧ A = S₁ * S₂ := by
  obtain ⟨S₁, S₂, h1, h2, hu1, hmul⟩ := exists_isSymm_mul_isSymm_left_isUnit A
  have hu2 : IsUnit S₂ := by
    rw [isUnit_iff_isUnit_det]
    have hdetA : IsUnit (S₁ * S₂).det := hmul ▸ (isUnit_iff_isUnit_det A).mp hA
    rw [det_mul] at hdetA
    exact (IsUnit.mul_iff.mp hdetA).2
  exact ⟨S₁, S₂, h1, h2, hu1, hu2, hmul⟩

/-- Over any subsingleton index type `l`, every matrix `A : Matrix l l R` is symmetric. -/
theorem isSymm_of_subsingleton {l R : Type*} [Subsingleton l] (A : Matrix l l R) : A.IsSymm :=
  IsSymm.ext fun i j ↦ by rw [Subsingleton.elim j i]

/-- For distinct indices `i ≠ j` in a finite index type `l` over a commutative ring `R`, the
elementary transvection `1 + single i j c` is a unit in `Matrix l l R` (with inverse
`1 - single i j c`). -/
theorem isUnit_one_add_single_of_ne {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    {i j : l} (hij : i ≠ j) (c : R) :
    IsUnit (1 + single i j c) := by
  let E : Matrix l l R := single i j c
  have hE2 : E * E = 0 := by simp [E, hij.symm]
  exact ⟨⟨1 + E, 1 - E,
    by rw [add_mul, one_mul, mul_sub, mul_one, hE2, sub_zero, sub_add_cancel],
    by rw [sub_mul, one_mul, mul_add, mul_one, hE2, add_zero, add_sub_cancel_right]⟩, rfl⟩

/-- Over a nontrivial commutative ring `R`, for distinct indices `i ≠ j`, the elementary
transvection `1 + single i j (1 : R)` is not symmetric. -/
theorem not_isSymm_one_add_single_of_ne {l R : Type*} [DecidableEq l] [CommRing R] [Nontrivial R]
    {i j : l} (hij : i ≠ j) :
    ¬ (1 + single i j (1 : R)).IsSymm := by
  intro hsymm
  have heq := hsymm.apply j i
  simp [hij, hij.symm] at heq

/-- Over any nontrivial commutative ring `R`, whenever `2 ≤ Fintype.card l`, there exists an
invertible matrix in `Matrix l l R` that is not symmetric. -/
theorem exists_isUnit_not_isSymm_of_two_le_card {l R : Type*} [Fintype l] [DecidableEq l]
    [CommRing R] [Nontrivial R] (hl : 2 ≤ Fintype.card l) :
    ∃ A : Matrix l l R, IsUnit A ∧ ¬ A.IsSymm := by
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hl)
  exact ⟨1 + single i j 1, isUnit_one_add_single_of_ne hij 1, not_isSymm_one_add_single_of_ne hij⟩

/-- Over any nontrivial commutative ring `R`, every square matrix in `Matrix l l R` is symmetric if
and only if `Fintype.card l ≤ 1`. -/
theorem forall_isSymm_iff_card_le_one {l R : Type*} [Fintype l] [CommRing R] [Nontrivial R] :
    (∀ A : Matrix l l R, A.IsSymm) ↔ Fintype.card l ≤ 1 := by
  refine ⟨fun hall ↦ ?_, fun hle A ↦ ?_⟩
  · classical
    by_contra! hlt
    obtain ⟨A, _, hnot⟩ := exists_isUnit_not_isSymm_of_two_le_card (R := R) hlt
    exact hnot (hall A)
  · have _ : Subsingleton l := Fintype.card_le_one_iff_subsingleton.mp hle
    exact isSymm_of_subsingleton A

end Matrix
