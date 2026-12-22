module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.Analysis.Matrix.DegeneratePerturbation

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Matrix.EuclideanLin
import PaperLib.Analysis.Spectral.AnalyticPerturbation.Resolvent
import PaperLib.Analysis.Spectral.HolomorphicProjection

/-!
# Kato Simple Eigenprojectors, Real-Analytic Continuation, and Projector Derivatives

This module develops Kato's perturbation theory for algebraically and geometrically simple
eigenvalues of finite-dimensional complex Hermitian matrices depending real-analytically on
parameters:

1. **Simple eigenvalues, orthogonal eigenprojectors, and reduced resolvents**:
   `Matrix.IsGeomSimpleEigenvalue` and its characterization via `Module.finrank` of the eigenspace
   kernel (`Matrix.isSimpleEigenvalue_iff_finrank_ker_eq_one`) and characteristic polynomial root
   multiplicity (`Matrix.isSimpleEigenvalue_iff_rootMultiplicity_eq_one` for Hermitian matrices),
   reality of simple Hermitian eigenvalues (`Matrix.im_eq_zero_of_isSimpleEigenvalue`), existence
   and uniqueness of the rank-one orthogonal eigenprojector `Matrix.eigenprojector`
   (`Matrix.exists_unique_orthogonalProjector_of_isSimpleEigenvalue`,
   `Matrix.eq_vecMulVec_of_isSimpleEigenvalue`), and existence, uniqueness, and spectral-sum
   expansion of the Hermitian reduced resolvent
   (`Matrix.exists_unique_hermitian_reducedResolvent_of_isSimpleEigenvalue`,
   `Matrix.reducedResolvent_mulVec_eq_sum`).
2. **Kato real-analytic continuation and global branch regularity**:
   For a real-analytic Hermitian matrix family `M` on an open subset `U ⊆ Fin d → ℝ`, local
   real-analytic continuation of a simple eigenpair `(λ, P)` near `(x₀, λ₀)`
   (`Matrix.exists_analyticOnNhd_hermitianSimpleEigenpair`) and global real-analyticity of any
   continuous simple eigenvalue branch and its eigenprojector family
   (`Matrix.analyticOnNhd_hermitianSimpleEigenpair_of_continuousOn` and the 1D version
   `Matrix.analyticOnNhd_hermitianSimpleEigenpair_real_of_continuousOn`), proved via local
   complexification (`AnalyticAt.exists_complexification_pi`), Riesz contour integration
   (`TauCeti.analyticOnNhd_circleIntegral`), and rank-one idempotent trace extraction.
3. **Projector derivative identities**:
   `Matrix.hasDerivAt_idem_mul_add_mul_deriv`, `Matrix.idem_mul_deriv_mul_idem_eq_zero`, and
   `Matrix.dotProduct_star_mulVec_deriv_eq_zero`.

## Main declarations

* `Matrix.IsGeomSimpleEigenvalue`, `Matrix.isGeomSimpleEigenvalue_def`,
  `Matrix.isGeomSimpleEigenvalue_iff`,
  `Matrix.isSimpleEigenvalue_iff_finrank_ker_eq_one`,
  `Matrix.isSimpleEigenvalue_iff_rootMultiplicity_eq_one`,
  `Matrix.im_eq_zero_of_isSimpleEigenvalue`,
  `Matrix.exists_unique_orthogonalProjector_of_isSimpleEigenvalue`,
  `Matrix.eq_vecMulVec_of_isSimpleEigenvalue`, `Matrix.eigenprojector`,
  `Matrix.exists_unique_hermitian_reducedResolvent_of_isSimpleEigenvalue`,
  `Matrix.reducedResolvent_mulVec_eq_sum`.
* `Matrix.exists_analyticOnNhd_hermitianSimpleEigenpair`,
  `Matrix.analyticOnNhd_hermitianSimpleEigenpair_of_continuousOn`,
  `Matrix.analyticOnNhd_hermitianSimpleEigenpair_real_of_continuousOn`.
* `Matrix.hasDerivAt_idem_mul_add_mul_deriv`, `Matrix.idem_mul_deriv_mul_idem_eq_zero`,
  `Matrix.dotProduct_star_mulVec_deriv_eq_zero`.

## References

* Hanwen Zhang, *Constructing optimal Wannier functions via potential theory: isolated single
  band for matrix models*, arXiv:2502.08641 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Polynomial Set Topology
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise

namespace Matrix

/-! ### 1. Simple Eigenvalues, Eigenprojectors, and Reduced Resolvents -/

section SimpleEigenvalue

variable {n : Type*} [Fintype n]

/-- A scalar `μ : ℂ` is a **simple eigenvalue** of `A : Matrix n n ℂ` if `μ` admits a nonzero
eigenvector and any two eigenvectors for `μ` are scalar multiples of one another (geometrically
`dim ker(A - μ I) = 1`). -/
def IsGeomSimpleEigenvalue (A : Matrix n n ℂ) (μ : ℂ) : Prop :=
  (∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v) ∧
    ∀ v w : n → ℂ, A *ᵥ v = μ • v → A *ᵥ w = μ • w → v ≠ 0 → ∃ c : ℂ, w = c • v

/-- Definitional unfolding of `Matrix.IsGeomSimpleEigenvalue`. -/
theorem isGeomSimpleEigenvalue_def (A : Matrix n n ℂ) (μ : ℂ) :
    A.IsGeomSimpleEigenvalue μ =
      ((∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v) ∧
        ∀ v w : n → ℂ, A *ᵥ v = μ • v → A *ᵥ w = μ • w → v ≠ 0 → ∃ c : ℂ, w = c • v) := by
  rfl

/-- Logical equivalence unfolding `Matrix.IsGeomSimpleEigenvalue`. -/
@[simp]
theorem isGeomSimpleEigenvalue_iff (A : Matrix n n ℂ) (μ : ℂ) :
    A.IsGeomSimpleEigenvalue μ ↔
      (∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v) ∧
        ∀ v w : n → ℂ, A *ᵥ v = μ • v → A *ᵥ w = μ • w → v ≠ 0 → ∃ c : ℂ, w = c • v :=
  Iff.rfl

private lemma mem_ker_sub_smul_mulVecLin_iff [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ)
    (v : n → ℂ) :
    v ∈ LinearMap.ker (A - μ • (1 : Matrix n n ℂ)).mulVecLin ↔ A *ᵥ v = μ • v := by
  rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

/-- `A.IsGeomSimpleEigenvalue μ` holds if and only if the `μ`-eigenspace
`LinearMap.ker (A - μ • 1).mulVecLin` has complex dimension `1`. -/
theorem isSimpleEigenvalue_iff_finrank_ker_eq_one [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ) :
    A.IsGeomSimpleEigenvalue μ ↔
      Module.finrank ℂ (LinearMap.ker (A - μ • (1 : Matrix n n ℂ)).mulVecLin) = 1 := by
  rw [finrank_eq_one_iff' (K := ℂ)]
  constructor
  · rintro ⟨⟨v, hv_ne, hv_eig⟩, huniq⟩
    refine ⟨⟨v, (mem_ker_sub_smul_mulVecLin_iff A μ v).mpr hv_eig⟩, ?_, fun w ↦ ?_⟩
    · intro h0
      exact hv_ne (congrArg Subtype.val h0)
    · obtain ⟨c, hc⟩ :=
        huniq v w.val hv_eig ((mem_ker_sub_smul_mulVecLin_iff A μ w.val).mp w.property) hv_ne
      exact ⟨c, Subtype.ext hc.symm⟩
  · rintro ⟨v, hv_ne, hspan⟩
    have hv_val : v.val ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
    have hv_eig : A *ᵥ v.val = μ • v.val := (mem_ker_sub_smul_mulVecLin_iff A μ v.val).mp v.property
    refine ⟨⟨v.val, hv_val, hv_eig⟩, fun u w hu hw hu_ne ↦ ?_⟩
    obtain ⟨c₁, hc₁⟩ := hspan ⟨u, (mem_ker_sub_smul_mulVecLin_iff A μ u).mpr hu⟩
    obtain ⟨c₂, hc₂⟩ := hspan ⟨w, (mem_ker_sub_smul_mulVecLin_iff A μ w).mpr hw⟩
    have hc₁_val : c₁ • v.val = u := congrArg Subtype.val hc₁
    have hc₂_val : c₂ • v.val = w := congrArg Subtype.val hc₂
    have hc₁_ne : c₁ ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc₁_val
      exact hu_ne hc₁_val.symm
    refine ⟨c₂ * c₁⁻¹, ?_⟩
    rw [← hc₂_val, ← hc₁_val, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁_ne, mul_one]

private lemma star_dotProduct_self_ne_zero {v : n → ℂ} (hv : v ≠ 0) :
    star v ⬝ᵥ v ≠ 0 := by
  intro h0
  have hre : (star v ⬝ᵥ v).re = 0 := by rw [h0, Complex.zero_re]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, mul_comm (starRingEnd ℂ _),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re] at hre
  have hzero : ∀ i ∈ Finset.univ, ‖v i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖v i‖).mp hre
  exact hv (funext fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i))))

private lemma im_eq_zero_of_isHermitian_mulVec {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {μ : ℂ} {v : n → ℂ} (hv_ne : v ≠ 0) (hv_eig : A *ᵥ v = μ • v) : μ.im = 0 := by
  have him : (star v ⬝ᵥ (A *ᵥ v)).im = 0 := hA.im_star_dotProduct_mulVec_self v
  rw [hv_eig, dotProduct_smul, smul_eq_mul] at him
  have hnorm_im : (star v ⬝ᵥ v).im = 0 := by
    simp [dotProduct, mul_comm (starRingEnd ℂ _), Complex.mul_conj]
  rw [Complex.mul_im, hnorm_im, mul_zero, zero_add] at him
  exact (mul_eq_zero.mp him).resolve_right (fun hre ↦
    star_dotProduct_self_ne_zero hv_ne (Complex.ext hre hnorm_im))

/-- Every simple eigenvalue of a Hermitian matrix is real (`μ.im = 0`). -/
theorem im_eq_zero_of_isSimpleEigenvalue {A : Matrix n n ℂ} (hA : A.IsHermitian) {μ : ℂ}
    (hμ : A.IsGeomSimpleEigenvalue μ) : μ.im = 0 := by
  obtain ⟨v, hv_ne, hv_eig⟩ := hμ.1
  exact im_eq_zero_of_isHermitian_mulVec hA hv_ne hv_eig

private lemma rootMultiplicity_finset_prod_X_sub_C {ι : Type*} (s : Finset ι)
    (d : ι → ℂ) (μ : ℂ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (d i))).rootMultiplicity μ =
      (s.filter (fun i ↦ d i = μ)).card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hprod_ne : (∏ i ∈ s, (Polynomial.X - Polynomial.C (d i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [Finset.prod_insert ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hprod_ne),
      ih, Polynomial.rootMultiplicity_X_sub_C, Finset.filter_insert]
    by_cases hda : d a = μ
    · simp [hda, Finset.card_insert_of_notMem (fun hmem ↦ ha (Finset.mem_filter.mp hmem).1),
        add_comm]
    · simp [hda, Ne.symm hda]

/-- For a Hermitian matrix `A`, `A.IsGeomSimpleEigenvalue μ` is equivalent to `μ` being a root of
multiplicity `1` of `A.charpoly`. -/
theorem isSimpleEigenvalue_iff_rootMultiplicity_eq_one [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (μ : ℂ) :
    A.IsGeomSimpleEigenvalue μ ↔ A.charpoly.rootMultiplicity μ = 1 := by
  rw [isSimpleEigenvalue_iff_finrank_ker_eq_one]
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let d : n → ℂ := RCLike.ofReal ∘ hA.eigenvalues
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.property
  have hUstarU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.property
  have hspec : A = U * diagonal d * star U := by
    simpa [U, d, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hsub : A - μ • (1 : Matrix n n ℂ) = U * diagonal (fun i ↦ d i - μ) * star U := by
    rw [hspec, show diagonal (fun i ↦ d i - μ) = diagonal d - μ • (1 : Matrix n n ℂ) from by
      ext i j; by_cases hij : i = j <;> simp [hij]]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  have hker_iff : ∀ v : n → ℂ,
      v ∈ LinearMap.ker (A - μ • (1 : Matrix n n ℂ)).mulVecLin ↔
        ∀ i : n, d i ≠ μ → (star U *ᵥ v) i = 0 := fun v ↦ by
    rw [LinearMap.mem_ker, mulVecLin_apply, hsub, ← mulVec_mulVec, ← mulVec_mulVec]
    constructor
    · intro hv i hne
      have hv' := congrArg (star U *ᵥ ·) hv
      rw [mulVec_mulVec, hUstarU, one_mulVec, mulVec_zero] at hv'
      have hi := congrFun hv' i
      rw [mulVec_diagonal, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr hne)
    · intro hv
      have hdiag : diagonal (fun i ↦ d i - μ) *ᵥ (star U *ᵥ v) = 0 := by
        ext i
        rw [mulVec_diagonal, Pi.zero_apply]
        by_cases hi : d i = μ
        · simp [hi]
        · simp [hv i hi]
      rw [hdiag, mulVec_zero]
  let e : LinearMap.ker (A - μ • (1 : Matrix n n ℂ)).mulVecLin ≃ₗ[ℂ]
      ({i : n // d i = μ} → ℂ) :=
    { toFun := fun v i ↦ (star U *ᵥ v.val) i.val
      invFun := fun c ↦ ⟨U *ᵥ (fun i ↦ if h : d i = μ then c ⟨i, h⟩ else 0), by
        rw [hker_iff]
        intro i hne
        rw [mulVec_mulVec, hUstarU, one_mulVec]
        simp [hne]⟩
      map_add' := fun v w ↦ by ext i; simp [mulVec_add]
      map_smul' := fun a v ↦ by ext i; simp [mulVec_smul]
      left_inv := fun v ↦ Subtype.ext <| by
        have hfix : (fun i ↦ if h : d i = μ then (star U *ᵥ v.val) i else 0) = star U *ᵥ v.val := by
          ext i
          split_ifs with hi
          · rfl
          · exact ((hker_iff v.val).mp v.property i hi).symm
        change U *ᵥ (fun i ↦ if h : d i = μ then (star U *ᵥ v.val) i else 0) = v.val
        rw [hfix, mulVec_mulVec, hUU, one_mulVec]
      right_inv := fun c ↦ by
        ext i
        change (star U *ᵥ (U *ᵥ fun j ↦ if h : d j = μ then c ⟨j, h⟩ else 0)) i.val = c i
        rw [mulVec_mulVec, hUstarU, one_mulVec]
        simp [i.property] }
  have hfin : Module.finrank ℂ (LinearMap.ker (A - μ • (1 : Matrix n n ℂ)).mulVecLin) =
      (Finset.univ.filter (fun i : n ↦ d i = μ)).card := by
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_subtype]
  have hchar : A.charpoly.rootMultiplicity μ =
      (Finset.univ.filter (fun i : n ↦ d i = μ)).card := by
    rw [hA.charpoly_eq]
    exact rootMultiplicity_finset_prod_X_sub_C Finset.univ d μ
  rw [hfin, hchar]

private lemma star_mulVec_eq_vecMul_star {A : Matrix n n ℂ} (hA : A.IsHermitian) (u : n → ℂ) :
    star (A *ᵥ u) = star u ᵥ* A := by
  ext j
  simp only [Pi.star_apply, mulVec, vecMul, dotProduct, star_sum, star_mul']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← conjTranspose_apply A j i, hA.eq, mul_comm]

private lemma mulVec_eq_smul_and_fix_of_simpleEigenvalue {A P : Matrix n n ℂ} {μ : ℂ}
    (hμ : A.IsGeomSimpleEigenvalue μ) (hP_idem : P * P = P) (hP_mul : A * P = μ • P)
    (hP_tr : P.trace = 1) {u : n → ℂ} (hu_norm : star u ⬝ᵥ u = 1) (hu_eig : A *ᵥ u = μ • u) :
    ∃ f : (n → ℂ) → ℂ, (∀ x : n → ℂ, P *ᵥ x = f x • u) ∧ P *ᵥ u = u := by
  classical
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  have hP_eig : ∀ x : n → ℂ, A *ᵥ (P *ᵥ x) = μ • (P *ᵥ x) := fun x ↦ by
    rw [mulVec_mulVec, hP_mul, smul_mulVec]
  choose f hf using fun x : n → ℂ ↦ hμ.2 u (P *ᵥ x) hu_eig (hP_eig x) hu_ne
  have hPu_ne : P *ᵥ u ≠ 0 := by
    intro hPu0
    have hP_zero : P = 0 := by
      ext i j
      have hcol : P *ᵥ Pi.single j 1 = 0 := by
        calc
          P *ᵥ Pi.single j 1 = (P * P) *ᵥ Pi.single j 1 := by rw [hP_idem]
          _ = P *ᵥ (P *ᵥ Pi.single j 1) := (mulVec_mulVec _ P P).symm
          _ = P *ᵥ (f (Pi.single j 1) • u) := by rw [hf (Pi.single j 1)]
          _ = f (Pi.single j 1) • (P *ᵥ u) := mulVec_smul P _ u
          _ = 0 := by rw [hPu0, smul_zero]
      simpa [mulVec_single_one] using congrFun hcol i
    rw [hP_zero, trace_zero] at hP_tr
    exact zero_ne_one hP_tr
  have hfu_ne : f u ≠ 0 := by
    intro hfu0
    apply hPu_ne
    rw [hf u, hfu0, zero_smul]
  have hfu_sq : f u * f u = f u := by
    have h1 : f u • u = (f u * f u) • u := by
      calc
        f u • u = P *ᵥ u := (hf u).symm
        _ = (P * P) *ᵥ u := by rw [hP_idem]
        _ = P *ᵥ (P *ᵥ u) := (mulVec_mulVec u P P).symm
        _ = P *ᵥ (f u • u) := by rw [hf u]
        _ = f u • (P *ᵥ u) := mulVec_smul P (f u) u
        _ = f u • (f u • u) := by rw [hf u]
        _ = (f u * f u) • u := smul_smul (f u) (f u) u
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu_ne
    exact mul_right_cancel₀ hi₀ (by simpa using (congrFun h1 i₀).symm)
  have hfu_one : f u = 1 := (mul_eq_right₀ hfu_ne).mp hfu_sq
  exact ⟨f, hf, by rw [hf u, hfu_one, one_smul]⟩

/-- Any rank-one Hermitian idempotent projector onto the `μ`-eigenspace of a matrix with simple
eigenvalue `μ` equals the outer product `Matrix.vecMulVec u (star u)` of any normalized
eigenvector `u`. -/
theorem eq_vecMulVec_of_isSimpleEigenvalue {A P : Matrix n n ℂ} {μ : ℂ}
    (hμ : A.IsGeomSimpleEigenvalue μ) (hP_herm : P.IsHermitian) (hP_idem : P * P = P)
    (hP_mul : A * P = μ • P) (hP_tr : P.trace = 1)
    {u : n → ℂ} (hu_norm : star u ⬝ᵥ u = 1) (hu_eig : A *ᵥ u = μ • u) :
    P = Matrix.vecMulVec u (star u) := by
  classical
  obtain ⟨f, hf, hPu⟩ :=
    mulVec_eq_smul_and_fix_of_simpleEigenvalue hμ hP_idem hP_mul hP_tr hu_norm hu_eig
  have hstar_uP : star u ᵥ* P = star u := by
    calc
      star u ᵥ* P = star (P *ᵥ u) := (star_mulVec_eq_vecMul_star hP_herm u).symm
      _ = star u := by rw [hPu]
  ext i j
  have hxj := hf (Pi.single j 1)
  have hfx : f (Pi.single j 1) = star u j := by
    calc
      f (Pi.single j 1) = f (Pi.single j 1) • (star u ⬝ᵥ u) := by
        rw [hu_norm, smul_eq_mul, mul_one]
      _ = star u ⬝ᵥ (f (Pi.single j 1) • u) := (dotProduct_smul _ (star u) u).symm
      _ = star u ⬝ᵥ (P *ᵥ Pi.single j 1) := by rw [← hxj]
      _ = (star u ᵥ* P) ⬝ᵥ Pi.single j 1 := by rw [dotProduct_mulVec]
      _ = star u ⬝ᵥ Pi.single j 1 := by rw [hstar_uP]
      _ = star u j := by simp
  simpa [mulVec_single_one, hfx, vecMulVec_apply, mul_comm] using congrFun hxj i

private lemma exists_unit_eigenvector_of_isSimpleEigenvalue {A : Matrix n n ℂ} {μ : ℂ}
    (hμ : A.IsGeomSimpleEigenvalue μ) :
    ∃ u : n → ℂ, star u ⬝ᵥ u = 1 ∧ A *ᵥ u = μ • u := by
  obtain ⟨v, hv_ne, hv_eig⟩ := hμ.1
  have hnorm_pos : 0 < (star v ⬝ᵥ v).re := by
    have hre : (star v ⬝ᵥ v).re = ∑ i : n, ‖v i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, mul_comm (starRingEnd ℂ _),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    rw [hre]
    exact lt_of_lt_of_le (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hi₀))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ i₀))
  let r : ℝ := Real.sqrt (star v ⬝ᵥ v).re
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
  let u : n → ℂ := ((r⁻¹ : ℝ) : ℂ) • v
  refine ⟨u, ?_, ?_⟩
  · have him : (star v ⬝ᵥ v).im = 0 := by
      simp [dotProduct, mul_comm (starRingEnd ℂ _), Complex.mul_conj]
    have hvv : star v ⬝ᵥ v = ((r ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [r, Real.sq_sqrt hnorm_pos.le]
      · norm_cast
    simp only [u, star_smul, smul_dotProduct, dotProduct_smul, hvv, RCLike.star_def,
      Complex.conj_ofReal, smul_eq_mul]
    norm_cast
    field_simp [hr_pos.ne']
  · rw [mulVec_smul, hv_eig, smul_comm]

/-- **Existence and uniqueness of the orthogonal eigenprojector** onto the eigenspace of a simple
eigenvalue `μ` of a Hermitian matrix `A`. -/
theorem exists_unique_orthogonalProjector_of_isSimpleEigenvalue
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {μ : ℂ} (hμ : A.IsGeomSimpleEigenvalue μ) :
    ∃! P : Matrix n n ℂ,
      P.IsHermitian ∧ P * P = P ∧ A * P = μ • P ∧ P.trace = 1 ∧
        ∀ v : n → ℂ, A *ᵥ v = μ • v ↔ P *ᵥ v = v := by
  let _ := Classical.decEq n
  have hmult : A.charpoly.rootMultiplicity μ = 1 :=
    (isSimpleEigenvalue_iff_rootMultiplicity_eq_one hA μ).mp hμ
  have hroot : μ ∈ A.charpoly.roots :=
    (Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr
      ((Polynomial.rootMultiplicity_pos A.charpoly_monic.ne_zero).mp (hmult ▸ zero_lt_one))
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at hroot
  obtain ⟨j₀, -, hj₀⟩ := hroot
  let u : n → ℂ := ⇑(hA.eigenvectorBasis j₀)
  have hu_eig : A *ᵥ u = μ • u := by
    rw [← hj₀]
    simpa [u, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis j₀
  have hu_norm : star u ⬝ᵥ u = 1 := by
    have hin : inner ℂ (hA.eigenvectorBasis j₀) (hA.eigenvectorBasis j₀) = 1 :=
      hA.eigenvectorBasis.inner_eq_one j₀
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hin
    exact hin
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  let P : Matrix n n ℂ := Matrix.vecMulVec u (star u)
  refine ⟨P, ⟨?_, ?_, ?_, ?_, fun v ↦ ?_⟩, fun Q hQ ↦ ?_⟩
  · ext i j
    simp [P, vecMulVec_apply, mul_comm]
  · rw [vecMulVec_mul_vecMulVec, hu_norm, one_smul]
  · rw [mul_vecMulVec, hu_eig, smul_vecMulVec]
  · simp only [P, trace, diag, vecMulVec_apply]
    simpa [dotProduct, mul_comm] using hu_norm
  · constructor
    · intro hv
      obtain ⟨c, rfl⟩ := hμ.2 u v hu_eig hv hu_ne
      rw [mulVec_smul, vecMulVec_mulVec, hu_norm, MulOpposite.op_one, one_smul]
    · intro hv
      calc
        A *ᵥ v = A *ᵥ (P *ᵥ v) := by rw [hv]
        _ = (A * P) *ᵥ v := mulVec_mulVec v A P
        _ = (μ • P) *ᵥ v := by rw [mul_vecMulVec, hu_eig, smul_vecMulVec]
        _ = μ • (P *ᵥ v) := smul_mulVec μ P v
        _ = μ • v := by rw [hv]
  · exact eq_vecMulVec_of_isSimpleEigenvalue hμ hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2.1 hu_norm hu_eig

/-- The canonical orthogonal eigenprojector of `A` onto its `μ`-eigenspace when `A` is Hermitian
and `μ` is a simple eigenvalue, and `0` otherwise. -/
def eigenprojector (A : Matrix n n ℂ) (μ : ℂ) : Matrix n n ℂ :=
  @dite _ (A.IsHermitian ∧ A.IsGeomSimpleEigenvalue μ) (Classical.propDecidable _)
    (fun h ↦ (exists_unique_orthogonalProjector_of_isSimpleEigenvalue h.1 h.2).choose)
    (fun _ ↦ 0)

/-- Definitional unfolding of `Matrix.eigenprojector`. -/
theorem eigenprojector_def (A : Matrix n n ℂ) (μ : ℂ) :
    A.eigenprojector μ =
      @dite _ (A.IsHermitian ∧ A.IsGeomSimpleEigenvalue μ) (Classical.propDecidable _)
        (fun h ↦ (exists_unique_orthogonalProjector_of_isSimpleEigenvalue h.1 h.2).choose)
        (fun _ ↦ 0) := by
  rfl

private lemma eigenprojector_spec {A : Matrix n n ℂ} (hA : A.IsHermitian) {μ : ℂ}
    (hμ : A.IsGeomSimpleEigenvalue μ) :
    (A.eigenprojector μ).IsHermitian ∧
      A.eigenprojector μ * A.eigenprojector μ = A.eigenprojector μ ∧
      A * A.eigenprojector μ = μ • A.eigenprojector μ ∧
      (A.eigenprojector μ).trace = 1 ∧
      ∀ v : n → ℂ, A *ᵥ v = μ • v ↔ A.eigenprojector μ *ᵥ v = v := by
  rw [eigenprojector_def, dite_eq_left ⟨hA, hμ⟩]
  exact (exists_unique_orthogonalProjector_of_isSimpleEigenvalue hA hμ).choose_spec.1

/-- The canonical eigenprojector `A.eigenprojector μ` is Hermitian. -/
theorem eigenprojector_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) {μ : ℂ}
    (hμ : A.IsGeomSimpleEigenvalue μ) : (A.eigenprojector μ).IsHermitian :=
  (eigenprojector_spec hA hμ).1

/-- The canonical eigenprojector `A.eigenprojector μ` is idempotent. -/
theorem eigenprojector_mul_self {A : Matrix n n ℂ} (hA : A.IsHermitian) {μ : ℂ}
    (hμ : A.IsGeomSimpleEigenvalue μ) :
    A.eigenprojector μ * A.eigenprojector μ = A.eigenprojector μ :=
  (eigenprojector_spec hA hμ).2.1

/-- Left multiplication of `A.eigenprojector μ` by `A` acts as scalar multiplication by `μ`. -/
theorem mul_eigenprojector {A : Matrix n n ℂ} (hA : A.IsHermitian) {μ : ℂ}
    (hμ : A.IsGeomSimpleEigenvalue μ) :
    A * A.eigenprojector μ = μ • A.eigenprojector μ :=
  (eigenprojector_spec hA hμ).2.2.1

/-- Right multiplication of `A.eigenprojector μ` by `A` acts as scalar multiplication by `μ`. -/
theorem eigenprojector_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) {μ : ℂ}
    (hμ : A.IsGeomSimpleEigenvalue μ) :
    A.eigenprojector μ * A = μ • A.eigenprojector μ := by
  have him : star μ = μ := Complex.conj_eq_iff_im.mpr (im_eq_zero_of_isSimpleEigenvalue hA hμ)
  calc
    A.eigenprojector μ * A = (A.eigenprojector μ)ᴴ * Aᴴ := by
      rw [(eigenprojector_isHermitian hA hμ).eq, hA.eq]
    _ = (A * A.eigenprojector μ)ᴴ := (conjTranspose_mul A (A.eigenprojector μ)).symm
    _ = (μ • A.eigenprojector μ)ᴴ := by rw [mul_eigenprojector hA hμ]
    _ = star μ • (A.eigenprojector μ)ᴴ := conjTranspose_smul μ (A.eigenprojector μ)
    _ = μ • A.eigenprojector μ := by rw [him, (eigenprojector_isHermitian hA hμ).eq]

/-- The trace of `A.eigenprojector μ` equals `1`. -/
theorem eigenprojector_trace {A : Matrix n n ℂ} (hA : A.IsHermitian) {μ : ℂ}
    (hμ : A.IsGeomSimpleEigenvalue μ) :
    (A.eigenprojector μ).trace = 1 :=
  (eigenprojector_spec hA hμ).2.2.2.1

/-- Eigenspace characterization for `A.eigenprojector μ`:
`A *ᵥ v = μ • v ↔ A.eigenprojector μ *ᵥ v = v`. -/
theorem mulVec_eq_smul_iff_eigenprojector_mulVec_eq {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {μ : ℂ} (hμ : A.IsGeomSimpleEigenvalue μ) (v : n → ℂ) :
    A *ᵥ v = μ • v ↔ A.eigenprojector μ *ᵥ v = v :=
  (eigenprojector_spec hA hμ).2.2.2.2 v

/-- Uniqueness characterization of `A.eigenprojector μ`. -/
theorem eq_eigenprojector_of_isSimpleEigenvalue {A P : Matrix n n ℂ}
    (hA : A.IsHermitian) {μ : ℂ} (hμ : A.IsGeomSimpleEigenvalue μ) (hP_herm : P.IsHermitian)
    (hP_idem : P * P = P) (hP_mul : A * P = μ • P) (hP_tr : P.trace = 1) :
    P = A.eigenprojector μ := by
  obtain ⟨u, hu_norm, hu_eig⟩ := exists_unit_eigenvector_of_isSimpleEigenvalue hμ
  rw [eq_vecMulVec_of_isSimpleEigenvalue hμ hP_herm hP_idem hP_mul hP_tr hu_norm hu_eig,
    eq_vecMulVec_of_isSimpleEigenvalue hμ (eigenprojector_isHermitian hA hμ)
      (eigenprojector_mul_self hA hμ) (mul_eigenprojector hA hμ) (eigenprojector_trace hA hμ)
      hu_norm hu_eig]

/-- **Existence and uniqueness of the Hermitian reduced resolvent** of a Hermitian matrix `A` at
a simple eigenvalue `μ` relative to `A.eigenprojector μ`. -/
theorem exists_unique_hermitian_reducedResolvent_of_isSimpleEigenvalue [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {μ : ℂ} (hμ : A.IsGeomSimpleEigenvalue μ) :
    ∃! G : Matrix n n ℂ, G.IsHermitian ∧ IsReducedResolvent (A.eigenprojector μ) A μ G := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let d : n → ℂ := RCLike.ofReal ∘ hA.eigenvalues
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.property
  have hUstarU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.property
  have hspec : A = U * diagonal d * star U := by
    simpa [U, d, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  let P₀ : Matrix n n ℂ := degDiagProj d μ
  let G₀ : Matrix n n ℂ := reducedResolventDiag d μ
  have hred₀ : IsReducedResolvent P₀ (diagonal d) μ G₀ :=
    isReducedResolvent_reducedResolventDiag d μ
  have hred : IsReducedResolvent (U * P₀ * star U) A μ (U * G₀ * star U) := by
    rw [hspec]
    exact hred₀.conj hUU hUstarU
  have him : star μ = μ := Complex.conj_eq_iff_im.mpr (im_eq_zero_of_isSimpleEigenvalue hA hμ)
  have hP₀_herm : P₀.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : d i = μ <;> simp [P₀, hi]
    · simp [P₀, hij, Ne.symm hij]
  have hG₀_herm : G₀.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : d i = μ
      · simp [G₀, hi]
      · have hdi : star (d i) = d i := by simp [d]
        simp [G₀, hi, him, hdi]
    · simp [G₀, hij, Ne.symm hij]
  have hP_herm : (U * P₀ * star U).IsHermitian := by
    change (U * P₀ * star U)ᴴ = U * P₀ * star U
    rw [conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
      hP₀_herm.eq, Matrix.mul_assoc]
  have hG_herm : (U * G₀ * star U).IsHermitian := by
    change (U * G₀ * star U)ᴴ = U * G₀ * star U
    rw [conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
      hG₀_herm.eq, Matrix.mul_assoc]
  have hP_mul : A * (U * P₀ * star U) = μ • (U * P₀ * star U) := by
    calc
      A * (U * P₀ * star U) =
          (U * diagonal d * star U) * (U * P₀ * star U) := by rw [hspec]
      _ = U * (diagonal d * (star U * U) * P₀) * star U := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal d * P₀) * star U := by rw [hUstarU, Matrix.mul_one]
      _ = U * (μ • P₀) * star U := by rw [diagonal_mul_degDiagProj]
      _ = μ • (U * P₀ * star U) := by rw [Matrix.mul_smul, Matrix.smul_mul]
  have hP_idem : (U * P₀ * star U) * (U * P₀ * star U) = U * P₀ * star U :=
    hred.proj_idempotent
  have hP_tr : (U * P₀ * star U).trace = 1 := by
    have htr₀ : P₀.trace = (Finset.univ.filter (fun j : n ↦ d j = μ)).card := by
      simp only [P₀, degDiagProj_def, trace_diagonal, Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun j : n ↦ d j = μ)).card = 1 := by
      have hchar := (isSimpleEigenvalue_iff_rootMultiplicity_eq_one hA μ).mp hμ
      rw [hA.charpoly_eq] at hchar
      exact (rootMultiplicity_finset_prod_X_sub_C Finset.univ d μ).symm.trans hchar
    calc
      (U * P₀ * star U).trace = (star U * U * P₀).trace := trace_mul_cycle U P₀ (star U)
      _ = P₀.trace := by rw [hUstarU, Matrix.one_mul]
      _ = 1 := by rw [htr₀, hcard, Nat.cast_one]
  have hP_eq : U * P₀ * star U = A.eigenprojector μ :=
    eq_eigenprojector_of_isSimpleEigenvalue hA hμ hP_herm hP_idem hP_mul hP_tr
  rw [hP_eq] at hred
  exact ⟨U * G₀ * star U, ⟨hG_herm, hred⟩, fun G₁ hG₁ ↦ hG₁.2.unique hred⟩

/-- **Spectral sum expansion of the reduced resolvent** on any orthonormal eigenbasis `{u_j}` of
`A` with real eigenvalues `{ev_j}`:
`G *ᵥ w = ∑ j, if (ev j : ℂ) ≠ μ then ((μ - ev j)⁻¹ * (star (u j) ⬝ᵥ w)) • u j else 0`. -/
theorem reducedResolvent_mulVec_eq_sum_of_orthonormal [DecidableEq n]
    {A P G : Matrix n n ℂ} {μ : ℂ} (hPA : A * P = μ • P) (hG : IsReducedResolvent P A μ G)
    {u : n → (n → ℂ)} {ev : n → ℝ}
    (hu_ortho : ∀ i j : n, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (hu_eig : ∀ j : n, A *ᵥ u j = (ev j : ℂ) • u j) (w : n → ℂ) :
    G *ᵥ w = ∑ j : n,
      if (ev j : ℂ) ≠ μ then
        ((μ - (ev j : ℂ))⁻¹ * (star (u j) ⬝ᵥ w)) • u j
      else 0 := by
  have hP_comm : P * A = μ • P := hG.commute_proj.trans hPA
  have hGu : ∀ j : n, G *ᵥ u j =
      if (ev j : ℂ) ≠ μ then (μ - (ev j : ℂ))⁻¹ • u j else 0 := fun j ↦ by
    split_ifs with hj
    · have hPu : P *ᵥ u j = 0 := by
        have hzero : (μ - (ev j : ℂ)) • (P *ᵥ u j) = 0 := by
          calc
            (μ - (ev j : ℂ)) • (P *ᵥ u j)
                = μ • (P *ᵥ u j) - (ev j : ℂ) • (P *ᵥ u j) := sub_smul _ _ _
            _ = (μ • P) *ᵥ u j - P *ᵥ ((ev j : ℂ) • u j) := by
                rw [smul_mulVec, mulVec_smul]
            _ = (P * A) *ᵥ u j - P *ᵥ (A *ᵥ u j) := by rw [hP_comm, hu_eig]
            _ = 0 := by rw [mulVec_mulVec, sub_self]
        exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hj.symm)
      have hsub : (μ • (1 : Matrix n n ℂ) - A) *ᵥ u j = (μ - (ev j : ℂ)) • u j := by
        rw [sub_mulVec, smul_mulVec, one_mulVec, hu_eig, sub_smul]
      have h1 : (μ - (ev j : ℂ)) • (G *ᵥ u j) = u j := by
        calc
          (μ - (ev j : ℂ)) • (G *ᵥ u j)
              = G *ᵥ ((μ - (ev j : ℂ)) • u j) := (mulVec_smul G _ (u j)).symm
          _ = G *ᵥ ((μ • (1 : Matrix n n ℂ) - A) *ᵥ u j) := by rw [hsub]
          _ = (G * (μ • (1 : Matrix n n ℂ) - A)) *ᵥ u j := mulVec_mulVec (u j) G _
          _ = (1 - P) *ᵥ u j := by rw [hG.mul_sub_eq_degProjCompl, degProjCompl_def]
          _ = u j - P *ᵥ u j := by rw [sub_mulVec, one_mulVec]
          _ = u j := by rw [hPu, sub_zero]
      calc
        G *ᵥ u j = ((μ - (ev j : ℂ))⁻¹ * (μ - (ev j : ℂ))) • (G *ᵥ u j) := by
          rw [inv_mul_cancel₀ (sub_ne_zero.mpr hj.symm), one_smul]
        _ = (μ - (ev j : ℂ))⁻¹ • ((μ - (ev j : ℂ)) • (G *ᵥ u j)) :=
          (smul_smul _ _ (G *ᵥ u j)).symm
        _ = (μ - (ev j : ℂ))⁻¹ • u j := by rw [h1]
    · push Not at hj
      have hPu : P *ᵥ u j = u j :=
        (hG.mulVec_eq_smul_iff_proj_mulVec_eq hP_comm (u j)).mp (hj ▸ hu_eig j)
      calc
        G *ᵥ u j = G *ᵥ (P *ᵥ u j) := by rw [hPu]
        _ = (G * P) *ᵥ u j := mulVec_mulVec (u j) G P
        _ = 0 := by rw [hG.mul_proj, zero_mulVec]
  let U : Matrix n n ℂ := Matrix.of fun i j ↦ u j i
  have hUstarU : star U * U = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [U, Matrix.mul_apply, dotProduct] using hu_ortho i i
    · simpa [U, Matrix.mul_apply, dotProduct, hij] using hu_ortho i j
  have hUUstar : U * star U = 1 := mul_eq_one_comm.mp hUstarU
  have hw_exp : w = ∑ j : n, (star (u j) ⬝ᵥ w) • u j := by
    have h1 : w = U *ᵥ (star U *ᵥ w) := by rw [mulVec_mulVec, hUUstar, one_mulVec]
    ext i
    conv_lhs => rw [h1]
    simp only [mulVec, dotProduct, star_apply, RCLike.star_def,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U, of_apply, mul_comm]
    rfl
  conv_lhs => rw [hw_exp]
  rw [mulVec_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mulVec_smul, hGu j]
  split_ifs with hj
  · rw [smul_smul, mul_comm]
  · rw [smul_zero]

/-- **Spectral sum expansion of the reduced resolvent** in `hA.eigenvectorBasis`. -/
theorem reducedResolvent_mulVec_eq_sum [DecidableEq n] {A P G : Matrix n n ℂ} {μ : ℂ}
    (hA : A.IsHermitian) (hPA : A * P = μ • P) (hG : IsReducedResolvent P A μ G) (w : n → ℂ) :
    G *ᵥ w = ∑ j : n,
      if (hA.eigenvalues j : ℂ) ≠ μ then
        ((μ - (hA.eigenvalues j : ℂ))⁻¹ *
          (star ⇑(hA.eigenvectorBasis j) ⬝ᵥ w)) • ⇑(hA.eigenvectorBasis j)
      else 0 :=
  reducedResolvent_mulVec_eq_sum_of_orthonormal hPA hG
    (fun i j ↦ by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i j))
    (fun j ↦ by simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis j) w

private lemma star_mulVec_conjTranspose {A : Matrix n n ℂ} (u : n → ℂ) :
    star (A *ᵥ u) = star u ᵥ* Aᴴ := by
  ext j
  simp only [Pi.star_apply, mulVec, vecMul, dotProduct, star_sum, star_mul',
    conjTranspose_apply, mul_comm]

private lemma eq_eigenprojector_of_commute {A P : Matrix n n ℂ} (hA : A.IsHermitian) {μ : ℂ}
    (hμ : A.IsGeomSimpleEigenvalue μ) (hP_idem : P * P = P)
    (hP_mul : A * P = μ • P) (hP_comm : P * A = μ • P) (hP_tr : P.trace = 1) :
    P = A.eigenprojector μ := by
  classical
  obtain ⟨u, hu_norm, hu_eig⟩ := exists_unit_eigenvector_of_isSimpleEigenvalue hμ
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  obtain ⟨f, hf, hPu⟩ :=
    mulVec_eq_smul_and_fix_of_simpleEigenvalue hμ hP_idem hP_mul hP_tr hu_norm hu_eig
  have him : star μ = μ := Complex.conj_eq_iff_im.mpr (im_eq_zero_of_isSimpleEigenvalue hA hμ)
  have hPherm_mul : A * Pᴴ = μ • Pᴴ := by
    calc
      A * Pᴴ = Aᴴ * Pᴴ := by rw [hA.eq]
      _ = (P * A)ᴴ := (conjTranspose_mul P A).symm
      _ = (μ • P)ᴴ := by rw [hP_comm]
      _ = star μ • Pᴴ := conjTranspose_smul μ P
      _ = μ • Pᴴ := by rw [him]
  have hPherm_eig : A *ᵥ (Pᴴ *ᵥ u) = μ • (Pᴴ *ᵥ u) := by
    rw [mulVec_mulVec, hPherm_mul, smul_mulVec]
  obtain ⟨c, hc⟩ := hμ.2 u (Pᴴ *ᵥ u) hu_eig hPherm_eig hu_ne
  have hc_one : c = 1 := by
    calc
      c = c • (star u ⬝ᵥ u) := by rw [hu_norm, smul_eq_mul, mul_one]
      _ = star u ⬝ᵥ (c • u) := (dotProduct_smul c (star u) u).symm
      _ = star u ⬝ᵥ (Pᴴ *ᵥ u) := by rw [hc]
      _ = (star u ᵥ* Pᴴ) ⬝ᵥ u := by rw [dotProduct_mulVec]
      _ = star (P *ᵥ u) ⬝ᵥ u := by rw [star_mulVec_conjTranspose]
      _ = star u ⬝ᵥ u := by rw [hPu]
      _ = 1 := hu_norm
  have hPherm_u : Pᴴ *ᵥ u = u := by rw [hc, hc_one, one_smul]
  have hstar_uP : star u ᵥ* P = star u := by
    calc
      star u ᵥ* P = star u ᵥ* (Pᴴ)ᴴ := by rw [conjTranspose_conjTranspose]
      _ = star (Pᴴ *ᵥ u) := (star_mulVec_conjTranspose u).symm
      _ = star u := by rw [hPherm_u]
  have hP_vec : P = Matrix.vecMulVec u (star u) := by
    ext i j
    have hxj := hf (Pi.single j 1)
    have hfx : f (Pi.single j 1) = star u j := by
      calc
        f (Pi.single j 1) = f (Pi.single j 1) • (star u ⬝ᵥ u) := by
          rw [hu_norm, smul_eq_mul, mul_one]
        _ = star u ⬝ᵥ (f (Pi.single j 1) • u) := (dotProduct_smul _ (star u) u).symm
        _ = star u ⬝ᵥ (P *ᵥ Pi.single j 1) := by rw [← hxj]
        _ = (star u ᵥ* P) ⬝ᵥ Pi.single j 1 := by rw [dotProduct_mulVec]
        _ = star u ⬝ᵥ Pi.single j 1 := by rw [hstar_uP]
        _ = star u j := by simp
    simpa [mulVec_single_one, hfx, vecMulVec_apply, mul_comm] using congrFun hxj i
  rw [hP_vec, eq_vecMulVec_of_isSimpleEigenvalue hμ (eigenprojector_isHermitian hA hμ)
    (eigenprojector_mul_self hA hμ) (mul_eigenprojector hA hμ) (eigenprojector_trace hA hμ)
    hu_norm hu_eig]

end SimpleEigenvalue

/-! ### 2. Kato Real-Analytic Continuation and Global Branch Regularity -/

section AnalyticContinuation

private def matrixToEuclideanCLM (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →L[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
  ⟨{ toFun := toEuclideanCLM (n := n) (𝕜 := ℂ)
     map_add' := fun A B ↦ map_add (toEuclideanCLM (n := n) (𝕜 := ℂ)) A B
     map_smul' := fun c A ↦ map_smul (toEuclideanCLM (n := n) (𝕜 := ℂ)) c A },
   Matrix.continuous_toEuclideanCLM⟩

private def euclideanCLMToMatrix (n : Type*) [Fintype n] [DecidableEq n] :
    (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →L[ℂ] Matrix n n ℂ :=
  ⟨{ toFun := (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
     map_add' := fun A B ↦ map_add (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm A B
     map_smul' := fun c A ↦ map_smul (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm c A },
   Matrix.continuous_toEuclideanCLM_symm⟩

private lemma circleRieszProjection_matrix_rank_one_props {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hres : Metric.sphere c ρ ⊆ _root_.resolventSet ℂ (toEuclideanCLM (𝕜 := ℂ) B))
    (hdim : Module.finrank ℂ (LinearMap.range
      (ContinuousLinearMap.circleRieszProjection
        (toEuclideanCLM (𝕜 := ℂ) B) c ρ).toLinearMap) = 1) :
    let P : Matrix n n ℂ := (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
      (ContinuousLinearMap.circleRieszProjection (toEuclideanCLM (𝕜 := ℂ) B) c ρ)
    let μ : ℂ := (B * P).trace
    P * P = P ∧ B * P = μ • P ∧ P * B = μ • P ∧ P.trace = 1 ∧
      ∃ w : n → ℂ, w ≠ 0 ∧ B *ᵥ w = μ • w := by
  classical
  let T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := toEuclideanCLM (𝕜 := ℂ) B
  let P_clm : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
    ContinuousLinearMap.circleRieszProjection T c ρ
  let P : Matrix n n ℂ := (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm P_clm
  have hP_eq : toEuclideanCLM (n := n) (𝕜 := ℂ) P = P_clm :=
    (toEuclideanCLM (n := n) (𝕜 := ℂ)).apply_symm_apply P_clm
  have hP_idem_clm : P_clm * P_clm = P_clm :=
    ContinuousLinearMap.circleRieszProjection_mul_self hρ hres
  have hP_comm_clm : P_clm * T = T * P_clm :=
    ContinuousLinearMap.circleRieszProjection_mul_comm hρ hres
  have hP_idem : P * P = P := (toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv.injective (by
    change toEuclideanCLM (n := n) (𝕜 := ℂ) (P * P) = toEuclideanCLM (n := n) (𝕜 := ℂ) P
    rw [map_mul, hP_eq, hP_idem_clm])
  have : Nontrivial (LinearMap.range P_clm.toLinearMap) :=
    Module.nontrivial_of_finrank_pos (hdim ▸ zero_lt_one)
  obtain ⟨w₀, hw₀_ne⟩ := exists_ne (0 : LinearMap.range P_clm.toLinearMap)
  have hw₀_val : (w₀ : EuclideanSpace ℂ n) ≠ 0 := Submodule.coe_eq_zero.not.mpr hw₀_ne
  have hspan : Submodule.span ℂ {(w₀ : EuclideanSpace ℂ n)} = LinearMap.range P_clm.toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr w₀.property))
      (by rw [finrank_span_singleton hw₀_val, hdim])
  obtain ⟨u₀, hu₀⟩ := w₀.property
  have hPw₀ : P_clm (w₀ : EuclideanSpace ℂ n) = (w₀ : EuclideanSpace ℂ n) := by
    rw [← hu₀]
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hP_idem_clm u₀
  have hTw₀_mem : T (w₀ : EuclideanSpace ℂ n) ∈ Submodule.span ℂ {(w₀ : EuclideanSpace ℂ n)} := by
    rw [hspan]
    have h := DFunLike.congr_fun hP_comm_clm (w₀ : EuclideanSpace ℂ n)
    change P_clm (T (w₀ : EuclideanSpace ℂ n)) = T (P_clm (w₀ : EuclideanSpace ℂ n)) at h
    rw [hPw₀] at h
    exact ⟨T (w₀ : EuclideanSpace ℂ n), h⟩
  obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hTw₀_mem
  have hTP_clm : T * P_clm = c₀ • P_clm := by
    apply ContinuousLinearMap.ext
    intro x
    have hx_mem : P_clm x ∈ Submodule.span ℂ {(w₀ : EuclideanSpace ℂ n)} := by
      rw [hspan]; exact ⟨x, rfl⟩
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hx_mem
    calc
      (T * P_clm) x = T (P_clm x) := rfl
      _ = T (α • (w₀ : EuclideanSpace ℂ n)) := by rw [← hα]
      _ = α • T (w₀ : EuclideanSpace ℂ n) := map_smul T α _
      _ = α • (c₀ • (w₀ : EuclideanSpace ℂ n)) := by rw [hc₀]
      _ = c₀ • (α • (w₀ : EuclideanSpace ℂ n)) := smul_comm α c₀ _
      _ = (c₀ • P_clm) x := by rw [hα]; rfl
  have hBP : B * P = c₀ • P := (toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv.injective (by
    change toEuclideanCLM (n := n) (𝕜 := ℂ) (B * P) = toEuclideanCLM (n := n) (𝕜 := ℂ) (c₀ • P)
    rw [map_mul, map_smul, hP_eq, hTP_clm])
  have hPB : P * B = c₀ • P := (toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv.injective (by
    change toEuclideanCLM (n := n) (𝕜 := ℂ) (P * B) = toEuclideanCLM (n := n) (𝕜 := ℂ) (c₀ • P)
    rw [map_mul, map_smul, hP_eq, hP_comm_clm, hTP_clm])
  let e := EuclideanSpace.basisFun n ℂ
  have hy_ex : ∀ j : n, ∃ y : ℂ, y • (w₀ : EuclideanSpace ℂ n) = P_clm (e j) := fun j ↦
    Submodule.mem_span_singleton.mp (by rw [hspan]; exact ⟨e j, rfl⟩)
  choose y hy using hy_ex
  have hP_vec : P = Matrix.vecMulVec (w₀ : EuclideanSpace ℂ n).ofLp y := by
    apply (toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv.injective
    change toEuclideanCLM (n := n) (𝕜 := ℂ) P = _
    rw [hP_eq]
    apply ContinuousLinearMap.coe_injective
    apply e.toBasis.ext
    intro j
    ext i
    change (P_clm (e j)).ofLp i =
      (toEuclideanCLM (𝕜 := ℂ) (vecMulVec (w₀ : EuclideanSpace ℂ n).ofLp y) (e j)).ofLp i
    rw [← hy j]
    simp [e, toEuclideanCLM_apply, mulVec, dotProduct, vecMulVec_apply, mul_comm]
  have hP_ne : P ≠ 0 := by
    intro hP0
    apply hw₀_val
    have h0 : P_clm = 0 := by rw [← hP_eq, hP0, map_zero]
    have h0w : P_clm (w₀ : EuclideanSpace ℂ n) = 0 := by simp [h0]
    exact hPw₀.symm.trans h0w
  have hyw : y ⬝ᵥ (w₀ : EuclideanSpace ℂ n).ofLp = 1 := by
    have h1 : (y ⬝ᵥ (w₀ : EuclideanSpace ℂ n).ofLp) • P = (1 : ℂ) • P := by
      calc
        (y ⬝ᵥ (w₀ : EuclideanSpace ℂ n).ofLp) • P
            = (y ⬝ᵥ (w₀ : EuclideanSpace ℂ n).ofLp) •
                Matrix.vecMulVec (w₀ : EuclideanSpace ℂ n).ofLp y := by rw [hP_vec]
        _ = Matrix.vecMulVec (w₀ : EuclideanSpace ℂ n).ofLp
              ((y ⬝ᵥ (w₀ : EuclideanSpace ℂ n).ofLp) • y) := by
            ext i j; simp [vecMulVec_apply, mul_left_comm]
        _ = Matrix.vecMulVec (w₀ : EuclideanSpace ℂ n).ofLp y *
              Matrix.vecMulVec (w₀ : EuclideanSpace ℂ n).ofLp y :=
            (vecMulVec_mul_vecMulVec _ _ _ _).symm
        _ = P * P := by rw [← hP_vec]
        _ = P := hP_idem
        _ = (1 : ℂ) • P := (one_smul ℂ P).symm
    exact smul_left_injective ℂ hP_ne h1
  have hP_tr : P.trace = 1 := by
    rw [hP_vec]
    simpa [trace, diag, vecMulVec_apply, dotProduct, mul_comm] using hyw
  have hμ_eq : (B * P).trace = c₀ := by
    rw [hBP, trace_smul, hP_tr, smul_eq_mul, mul_one]
  dsimp only
  change P * P = P ∧ B * P = (B * P).trace • P ∧ P * B = (B * P).trace • P ∧
    P.trace = 1 ∧ ∃ w : n → ℂ, w ≠ 0 ∧ B *ᵥ w = (B * P).trace • w
  rw [hμ_eq]
  refine ⟨hP_idem, hBP, hPB, hP_tr, (w₀ : EuclideanSpace ℂ n).ofLp, ?_, ?_⟩
  · intro h0
    exact hw₀_val (WithLp.ofLp_injective 2 h0)
  · have hBw : toEuclideanCLM (𝕜 := ℂ) B (w₀ : EuclideanSpace ℂ n) =
        c₀ • (w₀ : EuclideanSpace ℂ n) := hc₀.symm
    simpa [toEuclideanCLM_apply] using congrArg WithLp.ofLp hBw

private lemma exists_complexification_matrix_analyticAt {n : Type*} [Fintype n] {d : ℕ}
    {M : (Fin d → ℝ) → Matrix n n ℂ} {x₀ : Fin d → ℝ} (hM_ana : AnalyticAt ℝ M x₀) :
    ∃ r₁ > 0, ∃ M_C : (Fin d → ℂ) → Matrix n n ℂ,
      AnalyticOnNhd ℂ M_C (Metric.ball (fun k ↦ (x₀ k : ℂ)) r₁) ∧
      ∀ x ∈ Metric.ball x₀ r₁, M_C (fun k ↦ (x k : ℂ)) = M x := by
  let g : (Fin d → ℝ) → (n × n × Bool → ℝ) := fun x p ↦
    if p.2.2 then (M x p.1 p.2.1).re else (M x p.1 p.2.1).im
  have hg_ana : AnalyticAt ℝ g x₀ := by
    rw [analyticAt_pi_iff]
    rintro ⟨i, j, b⟩
    let ev : Matrix n n ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ A i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hij_ana : AnalyticAt ℝ (fun x ↦ M x i j) x₀ :=
      (ev.analyticAt (M x₀)).comp hM_ana
    cases b
    · exact (Complex.imCLM.analyticAt _).comp hij_ana
    · exact (Complex.reCLM.analyticAt _).comp hij_ana
  obtain ⟨r₁, hr₁, G, hG_ana, hG_real, _⟩ := hg_ana.exists_complexification_pi
  let pack : (n × n × Bool → ℂ) →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun f i j ↦ f (i, j, true) + Complex.I * f (i, j, false)
      map_add' := fun f₁ f₂ ↦ by
        ext i j
        change (f₁ (i, j, true) + f₂ (i, j, true)) +
            Complex.I * (f₁ (i, j, false) + f₂ (i, j, false)) =
          (f₁ (i, j, true) + Complex.I * f₁ (i, j, false)) +
            (f₂ (i, j, true) + Complex.I * f₂ (i, j, false))
        ring
      map_smul' := fun c f ↦ by
        ext i j
        change c * f (i, j, true) + Complex.I * (c * f (i, j, false)) =
          c * (f (i, j, true) + Complex.I * f (i, j, false))
        ring }
  let packCLM : (n × n × Bool → ℂ) →L[ℂ] Matrix n n ℂ := pack.toContinuousLinearMap
  refine ⟨r₁, hr₁, fun z ↦ packCLM (G z),
    fun z hz ↦ (packCLM.analyticAt (G z)).comp (hG_ana z hz), fun x hx ↦ ?_⟩
  ext i j
  change G (fun k ↦ (x k : ℂ)) (i, j, true) + Complex.I * G (fun k ↦ (x k : ℂ)) (i, j, false) =
    M x i j
  rw [hG_real x hx]
  change (M x i j).re + Complex.I * (M x i j).im = M x i j
  rw [mul_comm Complex.I, Complex.re_add_im]

private lemma continuousOn_resolvent_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {S : E →L[ℂ] E} {μ₀ : ℂ} {ρ : ℝ}
    (hres : Metric.sphere μ₀ ρ ⊆ _root_.resolventSet ℂ S) :
    ContinuousOn (fun ζ : ℂ ↦ _root_.resolvent S ζ) (Metric.sphere μ₀ ρ) := fun ζ hζ ↦ by
  have hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) ζ - S) := hres hζ
  have hca : ContinuousAt Ring.inverse (algebraMap ℂ (E →L[ℂ] E) ζ - S) := by
    simpa only [IsUnit.unit_spec] using NormedRing.inverse_continuousAt hu.unit
  have hc : Continuous (fun z : ℂ ↦ algebraMap ℂ (E →L[ℂ] E) z - S) :=
    (algebraMapCLM ℂ (E →L[ℂ] E)).continuous.sub continuous_const
  exact (ContinuousAt.comp (f := fun z : ℂ ↦ algebraMap ℂ (E →L[ℂ] E) z - S)
    hca hc.continuousAt).continuousWithinAt

private lemma exists_ball_circleRieszProjection_analyticOnNhd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {d : ℕ}
    {T_C : (Fin d → ℂ) → E →L[ℂ] E} {z₀ : Fin d → ℂ} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hT_C_ana : AnalyticOnNhd ℂ T_C (Metric.ball z₀ r₁))
    {μ₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hres₀ : Metric.sphere μ₀ ρ ⊆ _root_.resolventSet ℂ (T_C z₀)) :
    ∃ r₂ > 0, Metric.ball z₀ r₂ ⊆ Metric.ball z₀ r₁ ∧
      (∀ z ∈ Metric.ball z₀ r₂, Metric.sphere μ₀ ρ ⊆ _root_.resolventSet ℂ (T_C z)) ∧
      AnalyticOnNhd ℂ (fun z ↦ ContinuousLinearMap.circleRieszProjection (T_C z) μ₀ ρ)
        (Metric.ball z₀ r₂) := by
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_sphere μ₀ ρ).exists_bound_of_continuousOn (continuousOn_resolvent_sphere hres₀)
  have hζ₀ : μ₀ + ρ ∈ Metric.sphere μ₀ ρ := by simp [abs_of_pos hρ]
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ (μ₀ + ρ) hζ₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (hT_C_ana z₀ (Metric.mem_ball_self hr₁)).continuousAt (1 / (M₀ + 1)) (by positivity)
  let r₂ : ℝ := min r₁ δ
  have hr₂ : 0 < r₂ := lt_min hr₁ hδ
  have hr₂_le₁ : Metric.ball z₀ r₂ ⊆ Metric.ball z₀ r₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hres_ball : ∀ z ∈ Metric.ball z₀ r₂,
      Metric.sphere μ₀ ρ ⊆ _root_.resolventSet ℂ (T_C z) := fun z hz ζ hζ ↦ by
    have hdist : ‖T_C z - T_C z₀‖ < 1 / (M₀ + 1) :=
      dist_eq_norm (T_C z) (T_C z₀) ▸ hball (Metric.ball_subset_ball (min_le_right _ _) hz)
    have hlt : ‖T_C z - T_C z₀‖ * ‖_root_.resolvent (T_C z₀) ζ‖ < 1 := by
      calc ‖T_C z - T_C z₀‖ * ‖_root_.resolvent (T_C z₀) ζ‖
          ≤ ‖T_C z - T_C z₀‖ * M₀ := mul_le_mul_of_nonneg_left (hM₀ ζ hζ) (norm_nonneg _)
        _ ≤ ‖T_C z - T_C z₀‖ * (M₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (1 / (M₀ + 1)) * (M₀ + 1) := mul_lt_mul_of_pos_right hdist (by positivity)
        _ = 1 := one_div_mul_cancel (by positivity)
    exact ContinuousLinearMap.mem_resolventSet_of_norm_sub_mul_norm_resolvent_lt_one (hres₀ hζ) hlt
  have hres_ana : AnalyticOnNhd ℂ
      (fun p : (Fin d → ℂ) × ℂ ↦ _root_.resolvent (T_C p.1) p.2)
      (Metric.ball z₀ r₂ ×ˢ Metric.sphere μ₀ |ρ|) := by
    rw [abs_of_pos hρ]
    rintro ⟨z, ζ⟩ ⟨hz, hζ⟩
    let Φ : (Fin d → ℂ) × ℂ → (E →L[ℂ] E) := fun q ↦ algebraMap ℂ (E →L[ℂ] E) q.2 - T_C q.1
    have hu : IsUnit (Φ (z, ζ)) := hres_ball z hz hζ
    have hΦ_ana : AnalyticAt ℂ Φ (z, ζ) :=
      ((algebraMapCLM ℂ (E →L[ℂ] E)).analyticAt _ |>.comp
        (analyticAt_snd : AnalyticAt ℂ Prod.snd (z, ζ))).sub
        ((hT_C_ana z (hr₂_le₁ hz)).comp (analyticAt_fst : AnalyticAt ℂ Prod.fst (z, ζ)))
    have hunit_nhds : ∀ᶠ q in 𝓝 (z, ζ), IsUnit (Φ q) :=
      hΦ_ana.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hu)
    refine ((analyticAt_inverse hu.unit).comp_of_eq hΦ_ana hu.unit_spec.symm).congr ?_
    filter_upwards [hunit_nhds] with q _hq
    rfl
  have hint := TauCeti.analyticOnNhd_circleIntegral hres_ana
  refine ⟨r₂, hr₂, hr₂_le₁, hres_ball, fun z hz ↦ ?_⟩
  have hfun : (fun w ↦ ContinuousLinearMap.circleRieszProjection (T_C w) μ₀ ρ) =
      fun w ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ ζ in C(μ₀, ρ), _root_.resolvent (T_C w) ζ :=
    funext fun w ↦ ContinuousLinearMap.circleRieszProjection_def (T_C w) μ₀ ρ
  rw [hfun]
  exact (hint z hz).const_smul (c := (2 * (Real.pi : ℂ) * Complex.I)⁻¹)

/-- **Local real-analytic continuation of simple Hermitian eigenpairs**:
given a real-analytic family `M : (Fin d → ℝ) → Matrix n n ℂ` of Hermitian matrices on an open
set `U ⊆ Fin d → ℝ` and a simple eigenvalue `μ₀ : ℝ` of `M x₀` (`x₀ ∈ U`), there exist an open
neighborhood `V ⊆ U` of `x₀` and real-analytic maps `lam : (Fin d → ℝ) → ℝ` and
`P : (Fin d → ℝ) → Matrix n n ℂ` on `V` with `lam x₀ = μ₀` such that for every `x ∈ V`,
`lam x` is a simple eigenvalue of `M x` with orthogonal eigenprojector
`P x = (M x).eigenprojector (lam x)`. -/
theorem exists_analyticOnNhd_hermitianSimpleEigenpair
    {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {M : (Fin d → ℝ) → Matrix n n ℂ}
    (hM_ana : AnalyticOnNhd ℝ M U) (hM_herm : ∀ x ∈ U, (M x).IsHermitian)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ U) {μ₀ : ℝ}
    (hμ₀ : (M x₀).IsGeomSimpleEigenvalue (μ₀ : ℂ)) :
    ∃ V : Set (Fin d → ℝ), IsOpen V ∧ V ⊆ U ∧ x₀ ∈ V ∧
      ∃ (lam : (Fin d → ℝ) → ℝ) (P : (Fin d → ℝ) → Matrix n n ℂ),
        AnalyticOnNhd ℝ lam V ∧ AnalyticOnNhd ℝ P V ∧
        lam x₀ = μ₀ ∧
        (∃ ρ > 0, ∀ x ∈ V, ∀ μ ∈ _root_.spectrum ℂ (M x),
          μ ∈ Metric.ball (μ₀ : ℂ) ρ → μ = (lam x : ℂ)) ∧
        ∀ x ∈ V, (M x).IsGeomSimpleEigenvalue (lam x : ℂ) ∧
          P x = (M x).eigenprojector (lam x : ℂ) ∧
          (P x).IsHermitian ∧ P x * P x = P x ∧
          M x * P x = (lam x : ℂ) • P x ∧ (P x).trace = 1 ∧
          ∀ v : n → ℂ, M x *ᵥ v = (lam x : ℂ) • v ↔ P x *ᵥ v = v := by
  classical
  obtain ⟨r₁, hr₁, M_C, hM_C_ana, hM_C_real⟩ :=
    exists_complexification_matrix_analyticAt (hM_ana x₀ hx₀)
  let z₀ : Fin d → ℂ := fun k ↦ (x₀ k : ℂ)
  let toCLM := matrixToEuclideanCLM n
  let ofCLM := euclideanCLMToMatrix n
  let T_C : (Fin d → ℂ) → (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    fun z ↦ toCLM (M_C z)
  have hT_C_ana : AnalyticOnNhd ℂ T_C (Metric.ball z₀ r₁) := fun z hz ↦
    (toCLM.analyticAt (M_C z)).comp (hM_C_ana z hz)
  have hsimple₀ : (M x₀).charpoly.rootMultiplicity (μ₀ : ℂ) = 1 :=
    (isSimpleEigenvalue_iff_rootMultiplicity_eq_one (hM_herm x₀ hx₀) (μ₀ : ℂ)).mp hμ₀
  let S : Finset ℂ := (M x₀).charpoly.roots.toFinset.erase (μ₀ : ℂ)
  obtain ⟨R, hR, hR_disj⟩ := Metric.isOpen_iff.mp S.finite_toSet.isClosed.isOpen_compl
    (μ₀ : ℂ) (Finset.notMem_erase _ _)
  let ρ : ℝ := R / 2
  have hρ : 0 < ρ := half_pos hR
  have huniq_R : ∀ μ ∈ _root_.spectrum ℂ (M x₀), μ ∈ Metric.ball (μ₀ : ℂ) R → μ = (μ₀ : ℂ) := by
    intro μ hsp hmb
    by_contra hne
    have hroot : μ ∈ (M x₀).charpoly.roots :=
      (Polynomial.mem_roots (M x₀).charpoly_monic.ne_zero).mpr
        (mem_spectrum_iff_isRoot_charpoly.mp hsp)
    have hmemS : μ ∈ (S : Set ℂ) :=
      Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, Multiset.mem_toFinset.mpr hroot⟩)
    exact hR_disj hmb hmemS
  have huniq₀ : ∀ μ ∈ _root_.spectrum ℂ (M x₀), μ ∈ Metric.ball (μ₀ : ℂ) ρ → μ = (μ₀ : ℂ) :=
    fun μ hsp hmb ↦ huniq_R μ hsp (Metric.ball_subset_ball (half_lt_self hR).le hmb)
  have hMz₀ : M_C z₀ = M x₀ := hM_C_real x₀ (Metric.mem_ball_self hr₁)
  have hTz₀ : T_C z₀ = toEuclideanCLM (𝕜 := ℂ) (M x₀) := by
    simp [T_C, toCLM, matrixToEuclideanCLM, hMz₀]
  have hres₀ : Metric.sphere (μ₀ : ℂ) ρ ⊆ _root_.resolventSet ℂ (T_C z₀) := by
    intro ζ hζ
    by_contra hnot
    have hsp_T : ζ ∈ _root_.spectrum ℂ (T_C z₀) := _root_.spectrum.mem_iff.mpr hnot
    have hsp_eq : _root_.spectrum ℂ (toEuclideanCLM (𝕜 := ℂ) (M x₀)) =
        _root_.spectrum ℂ (M x₀) :=
      AlgEquiv.spectrum_eq (toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv (M x₀)
    have hsp_M : ζ ∈ _root_.spectrum ℂ (M x₀) := hsp_eq ▸ (hTz₀ ▸ hsp_T)
    have heq := huniq_R ζ hsp_M (Metric.mem_ball.mpr (by
      rw [Metric.mem_sphere.mp hζ]
      exact half_lt_self hR))
    subst heq
    rw [Metric.mem_sphere, dist_self] at hζ
    linarith
  obtain ⟨r₂, hr₂, hr₂_le₁, hres_ball, hP_C_ana⟩ :=
    exists_ball_circleRieszProjection_analyticOnNhd hr₁ hT_C_ana hρ hres₀
  let P_C : (Fin d → ℂ) → (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    fun z ↦ ContinuousLinearMap.circleRieszProjection (T_C z) (μ₀ : ℂ) ρ
  let P_mat : (Fin d → ℂ) → Matrix n n ℂ := fun z ↦ ofCLM (P_C z)
  have hP_mat_ana : AnalyticOnNhd ℂ P_mat (Metric.ball z₀ r₂) := fun z hz ↦
    (ofCLM.analyticAt (P_C z)).comp (hP_C_ana z hz)
  let Λ_C : (Fin d → ℂ) → ℂ := fun z ↦ (M_C z * P_mat z).trace
  have hΛ_C_ana : AnalyticOnNhd ℂ Λ_C (Metric.ball z₀ r₂) := by
    intro z hz
    have hsum_eq : Λ_C = ∑ i : n, ∑ k : n, fun w : Fin d → ℂ ↦ M_C w i k * P_mat w k i := by
      ext w
      simp [Λ_C, trace, diag, Matrix.mul_apply]
    rw [hsum_eq]
    refine Finset.analyticAt_sum Finset.univ fun i _ ↦
      Finset.analyticAt_sum Finset.univ fun k _ ↦ ?_
    let ev₁ : Matrix n n ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ A i k
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    let ev₂ : Matrix n n ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ A k i
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    exact ((ev₁.analyticAt _).comp (hM_C_ana z (hr₂_le₁ hz))).mul
      ((ev₂.analyticAt _).comp (hP_mat_ana z hz))
  have h1₀ := Matrix.circleRieszProjection_simple_eigenvalue (M x₀) hρ
    (hTz₀ ▸ hres₀) (Metric.mem_ball_self hρ) huniq₀ hsimple₀
  have hPC₀ : P_C z₀ =
      ContinuousLinearMap.circleRieszProjection
        (toEuclideanCLM (𝕜 := ℂ) (M x₀)) (μ₀ : ℂ) ρ := by
    dsimp [P_C]
    rw [hTz₀]
  have hdim₀ : Module.finrank ℂ (LinearMap.range (P_C z₀).toLinearMap) = 1 := by
    rw [hPC₀]
    exact h1₀.1
  have hΛ₀ : Λ_C z₀ = (μ₀ : ℂ) := by
    obtain ⟨_, _, _, htr₀, _⟩ :=
      circleRieszProjection_matrix_rank_one_props hρ (hTz₀ ▸ hres₀) h1₀.1
    have hMP₀' : M x₀ * P_mat z₀ = (μ₀ : ℂ) • P_mat z₀ := by
      apply (toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv.injective
      have hP_eq : toEuclideanCLM (n := n) (𝕜 := ℂ) (P_mat z₀) = P_C z₀ :=
        (toEuclideanCLM (n := n) (𝕜 := ℂ)).apply_symm_apply (P_C z₀)
      change toEuclideanCLM (n := n) (𝕜 := ℂ) (M x₀ * P_mat z₀) =
        toEuclideanCLM (n := n) (𝕜 := ℂ) ((μ₀ : ℂ) • P_mat z₀)
      rw [map_mul, map_smul, hP_eq]
      apply ContinuousLinearMap.ext
      intro x
      ext i
      have hmem : P_C z₀ x ∈ LinearMap.range
          (ContinuousLinearMap.circleRieszProjection
            (toEuclideanCLM (𝕜 := ℂ) (M x₀)) (μ₀ : ℂ) ρ).toLinearMap := by
        rw [hPC₀]
        exact ⟨x, rfl⟩
      simpa [toEuclideanCLM_apply] using congrFun (h1₀.2 (P_C z₀ x) hmem) i
    have htr₀' : (P_mat z₀).trace = 1 := by
      simpa [P_mat, ofCLM, euclideanCLMToMatrix, P_C, hTz₀] using htr₀
    calc
      Λ_C z₀ = (M x₀ * P_mat z₀).trace := by simp [Λ_C, hMz₀]
      _ = ((μ₀ : ℂ) • P_mat z₀).trace := by rw [hMP₀']
      _ = (μ₀ : ℂ) * (P_mat z₀).trace := by rw [trace_smul, smul_eq_mul]
      _ = (μ₀ : ℂ) := by rw [htr₀', mul_one]
  have hev_norm : ∀ᶠ z in 𝓝 z₀, ‖P_C z - P_C z₀‖ * ‖(2 : ℂ) • P_C z₀ - 1‖ < 1 :=
    ((((hP_C_ana z₀ (Metric.mem_ball_self hr₂)).continuousAt.sub continuousAt_const).norm).mul
      continuousAt_const).eventually_lt (g := fun _ ↦ (1 : ℝ)) continuousAt_const (by
        change ‖P_C z₀ - P_C z₀‖ * ‖(2 : ℂ) • P_C z₀ - 1‖ < 1
        simp)
  have hev_ball : ∀ᶠ z in 𝓝 z₀, Λ_C z ∈ Metric.ball (μ₀ : ℂ) ρ :=
    (hΛ_C_ana z₀ (Metric.mem_ball_self hr₂)).continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds (hΛ₀ ▸ Metric.mem_ball_self hρ))
  have hev_z : ∀ᶠ z in 𝓝 z₀, z ∈ Metric.ball z₀ r₂ ∧
      ‖P_C z - P_C z₀‖ * ‖(2 : ℂ) • P_C z₀ - 1‖ < 1 ∧ Λ_C z ∈ Metric.ball (μ₀ : ℂ) ρ :=
    Filter.Eventually.and (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂))
      (Filter.Eventually.and hev_norm hev_ball)
  obtain ⟨r₃, hr₃, hr₃_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev_z
  let V : Set (Fin d → ℝ) := U ∩ Metric.ball x₀ r₃
  have hV_open : IsOpen V := hU.inter Metric.isOpen_ball
  have hx₀V : x₀ ∈ V := ⟨hx₀, Metric.mem_ball_self hr₃⟩
  let ι_C : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun k ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)
  have hι_mem : ∀ x ∈ V, ι_C x ∈ Metric.ball z₀ r₃ := fun x hx ↦ by
    rw [Metric.mem_ball, dist_pi_lt_iff hr₃]
    intro k
    simpa [ι_C, z₀, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.dist_eq] using
      (dist_pi_lt_iff hr₃).mp (Metric.mem_ball.mp hx.2) k
  let lam : (Fin d → ℝ) → ℝ := fun x ↦ (Λ_C (ι_C x)).re
  let P : (Fin d → ℝ) → Matrix n n ℂ := fun x ↦ P_mat (ι_C x)
  have hlam_ana : AnalyticOnNhd ℝ lam V := fun x hx ↦ by
    have hz := (hr₃_ball (ι_C x) (hι_mem x hx)).1
    exact (Complex.reCLM.analyticAt _).comp
      (((hΛ_C_ana (ι_C x) hz).restrictScalars (𝕜 := ℝ)).comp (ι_C.analyticAt x))
  have hP_ana : AnalyticOnNhd ℝ P V := fun x hx ↦ by
    have hz := (hr₃_ball (ι_C x) (hι_mem x hx)).1
    exact ((hP_mat_ana (ι_C x) hz).restrictScalars (𝕜 := ℝ)).comp (ι_C.analyticAt x)
  have hlam_x₀ : lam x₀ = μ₀ := by
    change (Λ_C (ι_C x₀)).re = μ₀
    have hιx₀ : ι_C x₀ = z₀ := rfl
    rw [hιx₀, hΛ₀, Complex.ofReal_re]
  have hprop : ∀ x ∈ V, (M x).IsGeomSimpleEigenvalue (lam x : ℂ) ∧
      P x = (M x).eigenprojector (lam x : ℂ) ∧
      (P x).IsHermitian ∧ P x * P x = P x ∧
      M x * P x = (lam x : ℂ) • P x ∧ (P x).trace = 1 ∧
      (∀ v : n → ℂ, M x *ᵥ v = (lam x : ℂ) • v ↔ P x *ᵥ v = v) ∧
      ∀ μ ∈ _root_.spectrum ℂ (M x), μ ∈ Metric.ball (μ₀ : ℂ) ρ → μ = (lam x : ℂ) := by
    intro x hx
    obtain ⟨hz_r₂, hz_norm, hz_ball⟩ := hr₃_ball (ι_C x) (hι_mem x hx)
    have hx_r₁ : x ∈ Metric.ball x₀ r₁ := by
      have h1 := hr₂_le₁ hz_r₂
      rw [Metric.mem_ball, dist_pi_lt_iff hr₁] at h1 ⊢
      intro k
      simpa [ι_C, z₀, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.dist_eq] using
        h1 k
    have hMx_eq : M_C (ι_C x) = M x := hM_C_real x hx_r₁
    have hTx_eq : T_C (ι_C x) = toEuclideanCLM (𝕜 := ℂ) (M x) := by
      simp [T_C, toCLM, matrixToEuclideanCLM, hMx_eq]
    have hres_x : Metric.sphere (μ₀ : ℂ) ρ ⊆
        _root_.resolventSet ℂ (toEuclideanCLM (𝕜 := ℂ) (M x)) := by
      simpa [hTx_eq] using hres_ball (ι_C x) hz_r₂
    have hP_idem_x : P_C (ι_C x) * P_C (ι_C x) = P_C (ι_C x) :=
      ContinuousLinearMap.circleRieszProjection_mul_self hρ (hres_ball (ι_C x) hz_r₂)
    have hP_idem_₀ : P_C z₀ * P_C z₀ = P_C z₀ :=
      ContinuousLinearMap.circleRieszProjection_mul_self hρ hres₀
    have hPCx : P_C (ι_C x) =
        ContinuousLinearMap.circleRieszProjection
          (toEuclideanCLM (𝕜 := ℂ) (M x)) (μ₀ : ℂ) ρ := by
      dsimp [P_C]
      rw [hTx_eq]
    have hdim_x : Module.finrank ℂ (LinearMap.range
        (ContinuousLinearMap.circleRieszProjection
          (toEuclideanCLM (𝕜 := ℂ) (M x)) (μ₀ : ℂ) ρ).toLinearMap) = 1 := by
      have hdim_eq := ContinuousLinearMap.finrank_range_eq_of_isIdempotent_norm_sub_lt
        hP_idem_x hP_idem_₀ hz_norm
      rw [hPCx] at hdim_eq
      exact hdim_eq.trans hdim₀
    obtain ⟨hP_idem, hMP, hPM, hPtr, w, hw_ne, hw_eig⟩ :=
      circleRieszProjection_matrix_rank_one_props hρ hres_x hdim_x
    have hPx_eq : P x = (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
        (ContinuousLinearMap.circleRieszProjection
          (toEuclideanCLM (𝕜 := ℂ) (M x)) (μ₀ : ℂ) ρ) := by
      simp [P, P_mat, ofCLM, euclideanCLMToMatrix, P_C, hTx_eq]
    have hΛx_eq : Λ_C (ι_C x) = (M x * P x).trace := by
      simp [Λ_C, hMx_eq, P, P_mat]
    rw [← hPx_eq] at hP_idem hMP hPM hPtr hw_eig
    rw [← hΛx_eq] at hMP hPM hw_eig
    have him : (Λ_C (ι_C x)).im = 0 :=
      im_eq_zero_of_isHermitian_mulVec (hM_herm x hx.1) hw_ne hw_eig
    have hlam_coe : (lam x : ℂ) = Λ_C (ι_C x) := Complex.ext rfl him.symm
    rw [← hlam_coe] at hMP hPM hw_eig hz_ball
    have hcards : ((M x).charpoly.roots.filter (· ∈ Metric.ball (μ₀ : ℂ) ρ)).card = 1 :=
      (Matrix.finrank_range_circleRieszProjection_eq_card_roots (M x) hρ hres_x).symm.trans hdim_x
    have hlam_sp : (lam x : ℂ) ∈ _root_.spectrum ℂ (M x) := by
      intro hnot
      obtain ⟨u, hu⟩ := hnot
      have h0 : (algebraMap ℂ (Matrix n n ℂ) (lam x : ℂ) - M x) *ᵥ w = 0 := by
        simp [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, hw_eig]
      have hw0 : w = 0 := by
        have h1 := congrArg (((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *ᵥ ·) h0
        rw [mulVec_mulVec, ← hu, Units.inv_mul, one_mulVec, mulVec_zero] at h1
        exact h1
      exact hw_ne hw0
    have hlam_root : (lam x : ℂ) ∈ (M x).charpoly.roots :=
      (Polynomial.mem_roots (M x).charpoly_monic.ne_zero).mpr
        (mem_spectrum_iff_isRoot_charpoly.mp hlam_sp)
    have hlam_filt : (lam x : ℂ) ∈
        (M x).charpoly.roots.filter (· ∈ Metric.ball (μ₀ : ℂ) ρ) :=
      Multiset.mem_filter.mpr ⟨hlam_root, hz_ball⟩
    have hmult : (M x).charpoly.rootMultiplicity (lam x : ℂ) = 1 := by
      have hle :
          ((M x).charpoly.roots.filter (· ∈ Metric.ball (μ₀ : ℂ) ρ)).count (lam x : ℂ) ≤ 1 :=
        (Multiset.count_le_card _ _).trans_eq hcards
      have hpos : 0 < ((M x).charpoly.roots.filter (· ∈ Metric.ball (μ₀ : ℂ) ρ)).count
          (lam x : ℂ) := Multiset.count_pos.mpr hlam_filt
      simp only [Multiset.count_filter, hz_ball, ↓reduceIte, Polynomial.count_roots] at hle hpos
      omega
    have hsimple_x : (M x).IsGeomSimpleEigenvalue (lam x : ℂ) :=
      (isSimpleEigenvalue_iff_rootMultiplicity_eq_one (hM_herm x hx.1) (lam x : ℂ)).mpr hmult
    have hP_proj : P x = (M x).eigenprojector (lam x : ℂ) :=
      eq_eigenprojector_of_commute (hM_herm x hx.1) hsimple_x hP_idem hMP hPM hPtr
    refine ⟨hsimple_x, hP_proj, hP_proj ▸ eigenprojector_isHermitian (hM_herm x hx.1) hsimple_x,
      hP_idem, hMP, hPtr,
      fun v ↦ hP_proj ▸
        mulVec_eq_smul_iff_eigenprojector_mulVec_eq (hM_herm x hx.1) hsimple_x v,
      fun μ hsp hmb ↦ ?_⟩
    have hμ_root : μ ∈ (M x).charpoly.roots :=
      (Polynomial.mem_roots (M x).charpoly_monic.ne_zero).mpr
        (mem_spectrum_iff_isRoot_charpoly.mp hsp)
    have hμ_filt : μ ∈ (M x).charpoly.roots.filter (· ∈ Metric.ball (μ₀ : ℂ) ρ) :=
      Multiset.mem_filter.mpr ⟨hμ_root, hmb⟩
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcards
    rw [ha, Multiset.mem_singleton] at hlam_filt hμ_filt
    exact hμ_filt.trans hlam_filt.symm
  exact ⟨V, hV_open, Set.inter_subset_left, hx₀V, lam, P, hlam_ana, hP_ana, hlam_x₀,
    ⟨ρ, hρ, fun x hx ↦ (hprop x hx).2.2.2.2.2.2.2⟩,
    fun x hx ↦ ⟨(hprop x hx).1, (hprop x hx).2.1, (hprop x hx).2.2.1, (hprop x hx).2.2.2.1,
      (hprop x hx).2.2.2.2.1, (hprop x hx).2.2.2.2.2.1, (hprop x hx).2.2.2.2.2.2.1⟩⟩

/-- **Global real-analyticity of continuous simple eigenvalue branches**:
on an open set `U ⊆ Fin d → ℝ`, if `M` is real-analytic and Hermitian on `U` and
`lam : (Fin d → ℝ) → ℝ` is continuous on `U` with `(M x).IsGeomSimpleEigenvalue (lam x)` for all
`x ∈ U`, then `lam` and the orthogonal eigenprojector family `x ↦ (M x).eigenprojector (lam x)`
are real-analytic on `U`. -/
theorem analyticOnNhd_hermitianSimpleEigenpair_of_continuousOn
    {n : Type*} [Fintype n] {d : ℕ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {M : (Fin d → ℝ) → Matrix n n ℂ}
    (hM_ana : AnalyticOnNhd ℝ M U) (hM_herm : ∀ x ∈ U, (M x).IsHermitian)
    {lam : (Fin d → ℝ) → ℝ} (hlam_cont : ContinuousOn lam U)
    (hlam_simple : ∀ x ∈ U, (M x).IsGeomSimpleEigenvalue (lam x : ℂ)) :
    AnalyticOnNhd ℝ lam U ∧
      AnalyticOnNhd ℝ (fun x ↦ (M x).eigenprojector (lam x : ℂ)) U := by
  classical
  have hpt : ∀ x₀ ∈ U, AnalyticAt ℝ lam x₀ ∧
      AnalyticAt ℝ (fun x ↦ (M x).eigenprojector (lam x : ℂ)) x₀ := by
    intro x₀ hx₀
    obtain ⟨V, hV_open, hVU, hx₀V, lam_loc, P_loc, hlam_loc_ana, hP_loc_ana, hlam_x₀,
      ⟨ρ, hρ, huniq⟩, hloc_prop⟩ :=
      exists_analyticOnNhd_hermitianSimpleEigenpair hU hM_ana hM_herm hx₀ (hlam_simple x₀ hx₀)
    have hcont_at : ContinuousAt lam x₀ := (hlam_cont x₀ hx₀).continuousAt (hU.mem_nhds hx₀)
    have hpre : lam ⁻¹' Metric.ball (lam x₀) ρ ∈ 𝓝 x₀ :=
      hcont_at.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
    have hev : ∀ᶠ x in 𝓝 x₀, x ∈ V ∧ lam x ∈ Metric.ball (lam x₀) ρ :=
      Filter.Eventually.and (hV_open.mem_nhds hx₀V) hpre
    have heq_lam : lam =ᶠ[𝓝 x₀] lam_loc := by
      filter_upwards [hev] with x ⟨hxV, hxball⟩
      have hsp : (lam x : ℂ) ∈ _root_.spectrum ℂ (M x) := by
        obtain ⟨v, hv_ne, hv_eig⟩ := (hlam_simple x (hVU hxV)).1
        intro hnot
        obtain ⟨u, hu⟩ := hnot
        have h0 : (algebraMap ℂ (Matrix n n ℂ) (lam x : ℂ) - M x) *ᵥ v = 0 := by
          simp [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, hv_eig]
        have hv0 : v = 0 := by
          have h1 := congrArg (((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *ᵥ ·) h0
          rw [mulVec_mulVec, ← hu, Units.inv_mul, one_mulVec, mulVec_zero] at h1
          exact h1
        exact hv_ne hv0
      have hmb : (lam x : ℂ) ∈ Metric.ball (lam x₀ : ℂ) ρ := by
        simpa [Complex.dist_eq, Real.dist_eq, ← Complex.ofReal_sub, Complex.norm_real] using
          Metric.mem_ball.mp hxball
      exact Complex.ofReal_injective (huniq x hxV (lam x : ℂ) hsp hmb)
    have heq_P : (fun x ↦ (M x).eigenprojector (lam x : ℂ)) =ᶠ[𝓝 x₀] P_loc := by
      filter_upwards [hev, heq_lam] with x ⟨hxV, _⟩ hlam_eq
      rw [hlam_eq, (hloc_prop x hxV).2.1]
    exact ⟨(hlam_loc_ana x₀ hx₀V).congr heq_lam.symm, (hP_loc_ana x₀ hx₀V).congr heq_P.symm⟩
  exact ⟨fun x hx ↦ (hpt x hx).1, fun x hx ↦ (hpt x hx).2⟩

/-- **One-dimensional global real-analyticity of continuous simple eigenvalue branches** along an
open set `I ⊆ ℝ`. -/
theorem analyticOnNhd_hermitianSimpleEigenpair_real_of_continuousOn
    {n : Type*} [Fintype n]
    {I : Set ℝ} (hI : IsOpen I) {M : ℝ → Matrix n n ℂ}
    (hM_ana : AnalyticOnNhd ℝ M I) (hM_herm : ∀ s ∈ I, (M s).IsHermitian)
    {lam : ℝ → ℝ} (hlam_cont : ContinuousOn lam I)
    (hlam_simple : ∀ s ∈ I, (M s).IsGeomSimpleEigenvalue (lam s : ℂ)) :
    AnalyticOnNhd ℝ lam I ∧
      AnalyticOnNhd ℝ (fun s ↦ (M s).eigenprojector (lam s : ℂ)) I := by
  classical
  let e : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  let U : Set (Fin 1 → ℝ) := e ⁻¹' I
  have hU : IsOpen U := hI.preimage e.continuous
  have hM_U : AnalyticOnNhd ℝ (fun x ↦ M (e x)) U := fun x hx ↦
    (hM_ana (e x) hx).comp (e.analyticAt x)
  have hlam_U_cont : ContinuousOn (fun x ↦ lam (e x)) U :=
    hlam_cont.comp e.continuous.continuousOn (Set.mapsTo_preimage e I)
  obtain ⟨hlam_U_ana, hP_U_ana⟩ := analyticOnNhd_hermitianSimpleEigenpair_of_continuousOn hU hM_U
    (fun x hx ↦ hM_herm (e x) hx) hlam_U_cont (fun x hx ↦ hlam_simple (e x) hx)
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have h1 := (hlam_U_ana (e.symm s) (by simpa [U] using hs)).comp (e.symm.analyticAt s)
    simpa [Function.comp_def] using h1
  · have h1 := (hP_U_ana (e.symm s) (by simpa [U] using hs)).comp (e.symm.analyticAt s)
    simpa [Function.comp_def] using h1

end AnalyticContinuation

/-! ### 3. Projector Derivative Identities -/

section ProjectorDeriv

private lemma hasDerivAt_matrix_mul {n : Type*} [Fintype n] {A B : ℝ → Matrix n n ℂ}
    {A' B' : Matrix n n ℂ} {s : ℝ} (hA : HasDerivAt A A' s) (hB : HasDerivAt B B' s) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B s + A s * B') s := by
  let mulLin : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := fun X ↦
        { toFun := fun Y ↦ X * Y
          map_add' := fun Y₁ Y₂ ↦ Matrix.mul_add X Y₁ Y₂
          map_smul' := fun r Y ↦ by
            ext i j
            simp only [RingHom.id_apply, Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring }
      map_add' := fun X₁ X₂ ↦ LinearMap.ext fun Y ↦ Matrix.add_mul X₁ X₂ Y
      map_smul' := fun r X ↦ LinearMap.ext fun Y ↦ by
        ext i j
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring }
  have hbound : ∀ X Y : Matrix n n ℂ, ‖mulLin X Y‖ ≤ (Fintype.card n : ℝ) * ‖X‖ * ‖Y‖ := by
    intro X Y
    rw [Matrix.norm_le_iff (by positivity)]
    intro i j
    change ‖(X * Y) i j‖ ≤ (Fintype.card n : ℝ) * ‖X‖ * ‖Y‖
    rw [Matrix.mul_apply]
    calc ‖∑ k : n, X i k * Y k j‖
        ≤ ∑ k : n, ‖X i k * Y k j‖ := norm_sum_le Finset.univ _
      _ = ∑ k : n, ‖X i k‖ * ‖Y k j‖ := by simp only [norm_mul]
      _ ≤ ∑ _k : n, ‖X‖ * ‖Y‖ := Finset.sum_le_sum fun k _ ↦
          mul_le_mul ((Matrix.norm_le_iff (norm_nonneg X)).mp le_rfl i k)
            ((Matrix.norm_le_iff (norm_nonneg Y)).mp le_rfl k j)
            (norm_nonneg _) (norm_nonneg _)
      _ = (Fintype.card n : ℝ) * (‖X‖ * ‖Y‖) := by simp [nsmul_eq_mul]
      _ = (Fintype.card n : ℝ) * ‖X‖ * ‖Y‖ := (mul_assoc _ _ _).symm
  let mulCLM : Matrix n n ℂ →L[ℝ] Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    mulLin.mkContinuous₂ (Fintype.card n : ℝ) hbound
  rw [add_comm]
  exact mulCLM.hasDerivAt_of_bilinear (fun _ ↦ hA) (fun _ ↦ hB)

/-- Differentiating `P(t) * P(t) = P(t)` at `s` gives `P'(s) * P(s) + P(s) * P'(s) = P'(s)`. -/
theorem hasDerivAt_idem_mul_add_mul_deriv {n : Type*} [Fintype n]
    {P : ℝ → Matrix n n ℂ} {P' : Matrix n n ℂ} {s : ℝ}
    (hP_deriv : HasDerivAt P P' s) (hP_idem : ∀ᶠ t in 𝓝 s, P t * P t = P t) :
    P' * P s + P s * P' = P' :=
  ((hasDerivAt_matrix_mul hP_deriv hP_deriv).congr_of_eventuallyEq
    (Filter.EventuallyEq.symm hP_idem)).unique hP_deriv

/-- For any idempotent `P` and `P'` satisfying `P' * P + P * P' = P'`, the diagonal block
`P * P' * P` vanishes. -/
theorem idem_mul_deriv_mul_idem_eq_zero {n : Type*} [Fintype n]
    {P P' : Matrix n n ℂ} (hP_idem : P * P = P) (hP_eq : P' * P + P * P' = P') :
    P * P' * P = 0 := by
  have h1 : P * (P' * P + P * P') * P = P * P' * P := by rw [hP_eq]
  rw [Matrix.mul_add, Matrix.add_mul] at h1
  have ha : P * (P' * P) * P = P * P' * P := by
    rw [Matrix.mul_assoc P (P' * P) P, Matrix.mul_assoc P' P P, hP_idem, ← Matrix.mul_assoc P P' P]
  have hb : P * (P * P') * P = P * P' * P := by
    rw [← Matrix.mul_assoc P P P', hP_idem]
  rw [ha, hb] at h1
  simpa using congrArg (· - P * P' * P) h1

/-- Horizontal gauge orthogonality: if `P` is Hermitian, `P * P' * P = 0`, and `P *ᵥ v = v`,
then `star v ⬝ᵥ (P' *ᵥ v) = 0`. -/
theorem dotProduct_star_mulVec_deriv_eq_zero {n : Type*} [Fintype n]
    {P P' : Matrix n n ℂ} (hP_herm : P.IsHermitian) (hP_triple : P * P' * P = 0)
    {v : n → ℂ} (hv : P *ᵥ v = v) :
    star v ⬝ᵥ (P' *ᵥ v) = 0 := by
  calc
    star v ⬝ᵥ (P' *ᵥ v) = star (P *ᵥ v) ⬝ᵥ (P' *ᵥ (P *ᵥ v)) := by rw [hv]
    _ = (star v ᵥ* P) ⬝ᵥ ((P' * P) *ᵥ v) := by
        rw [star_mulVec_eq_vecMul_star hP_herm v, mulVec_mulVec]
    _ = star v ⬝ᵥ (P *ᵥ ((P' * P) *ᵥ v)) := (dotProduct_mulVec (star v) P _).symm
    _ = star v ⬝ᵥ ((P * P' * P) *ᵥ v) := by
        rw [mulVec_mulVec, Matrix.mul_assoc P P' P]
    _ = 0 := by rw [hP_triple, zero_mulVec, dotProduct_zero]

end ProjectorDeriv

end Matrix
