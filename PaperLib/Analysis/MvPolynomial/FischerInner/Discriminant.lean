module

public import PaperLib.Analysis.MvPolynomial.FischerInner.Orthogonal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.RingTheory.MvPolynomial.OrderAt
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fischer Adjoint of Discriminant Multiplication and Directional Antiderivatives

Directional derivatives, truncated exponential reproducing kernels, finite orthogonal group
projections, discriminant divisibility, and directional antiderivatives for the Fischer–Bombieri
inner product on `MvPolynomial`:

1. **General `diffOp` adjointness, linear forms, and directional derivatives**:
   `fischerBilin_mul_left`, `fischerInner_mul_left_real`, `dotLinearForm`, `dirDeriv`,
   and orthogonal intertwining `linearSubst_diffOp_of_transpose_mul_eq_one`.
2. **Degree truncation, truncated exponential kernel, and translation adjointness**:
   `truncTotalDegree`, `expTrunc`, reproducing identity `fischerInner_expTrunc_left`,
   polynomial Taylor expansion `diffOp_expTrunc_eq_taylor`, and translation adjointness
   `fischerInner_truncTotalDegree_expTrunc_mul`.
3. **Finite orthogonal group actions and isotypic projections**:
   `isotypicSubmodule`, self-adjoint projections `isotypicProj`,
   `fischerInner_isotypicProj_eq_of_mem`, and `fischerInner_isotypicProj_expTrunc_left`.
4. **Hyperplane reflections, root discriminant, divisibility, and adjoint characterization**:
   `reflectMatrix`, `prime_dotLinearForm`, `rootDiscriminant`,
   `rootDiscriminant_dvd_of_forall_reflect`, `existsUnique_rootDiscriminant_mul`,
   `fischerInner_rootDiscriminant_mul_inv_self`, `diffOp_rootDiscriminant_comp_eq_id`, and
   `comp_diffOp_rootDiscriminant_eq_id`.
5. **Directional antiderivatives, discriminant adjoint factorization, and exponentials**:
   `dualVec`, `dirAntideriv`, `dirDeriv_dirAntideriv`, `totalDegree_dirAntideriv_of_ne_zero`,
   `dirAntideriv_neg`, `eval_dirAntideriv`, `compDirAntideriv`, `discAdjoint`,
   `diffOp_rootDiscriminant_discAdjoint`, `fischerInner_rootDiscriminant_mul_discAdjoint`,
   `discAdjoint_diffOp_rootDiscriminant`, `discAdjoint_eq_of_toFinset_eq`, `discAdjoint_one`,
   `discAdjoint_sign_singleton`, `discAdjoint_isotypicProj_expTrunc`, and `Fin 2` witnesses.

## Main declarations

- `MvPolynomial.fischerBilin_mul_left`, `MvPolynomial.fischerInner_mul_left`,
  `MvPolynomial.fischerInner_mul_left_real`, `MvPolynomial.dotLinearForm`, `MvPolynomial.dirDeriv`,
  `MvPolynomial.dirDeriv_mul`, `MvPolynomial.dirDeriv_comm`,
  `MvPolynomial.linearSubst_diffOp_of_transpose_mul_eq_one`
- `MvPolynomial.truncTotalDegree`, `MvPolynomial.expTrunc`,
  `MvPolynomial.fischerInner_expTrunc_left`, `MvPolynomial.diffOp_expTrunc_eq_taylor`,
  `MvPolynomial.fischerInner_truncTotalDegree_expTrunc_mul`
- `MvPolynomial.isotypicSubmodule`, `MvPolynomial.isotypicProj`,
  `MvPolynomial.fischerInner_isotypicProj_left`, `MvPolynomial.fischerInner_isotypicProj_eq_of_mem`,
  `MvPolynomial.fischerInner_isotypicProj_expTrunc_left`
- `MvPolynomial.reflectMatrix`, `MvPolynomial.prime_dotLinearForm`,
  `MvPolynomial.rootDiscriminant`, `MvPolynomial.rootDiscriminant_dvd_of_forall_reflect`,
  `MvPolynomial.existsUnique_rootDiscriminant_mul`,
  `MvPolynomial.fischerInner_rootDiscriminant_mul_inv_self`,
  `MvPolynomial.linearSubst_diffOp_rootDiscriminant`,
  `MvPolynomial.diffOp_rootDiscriminant_comp_eq_id`,
  `MvPolynomial.comp_diffOp_rootDiscriminant_eq_id`
- `MvPolynomial.dualVec`, `MvPolynomial.dirAntideriv`, `MvPolynomial.dirDeriv_dirAntideriv`,
  `MvPolynomial.totalDegree_dirAntideriv_of_ne_zero`, `MvPolynomial.dirAntideriv_neg`,
  `MvPolynomial.eval_dirAntideriv`, `MvPolynomial.compDirAntideriv`, `MvPolynomial.discAdjoint`,
  `MvPolynomial.diffOp_rootDiscriminant_discAdjoint`,
  `MvPolynomial.fischerInner_rootDiscriminant_mul_discAdjoint`,
  `MvPolynomial.discAdjoint_diffOp_rootDiscriminant`, `MvPolynomial.discAdjoint_eq_of_toFinset_eq`,
  `MvPolynomial.discAdjoint_one`, `MvPolynomial.discAdjoint_sign_singleton`,
  `MvPolynomial.discAdjoint_isotypicProj_expTrunc`,
  `MvPolynomial.exists_fischerDiscriminant_witness_finTwo`

## References

* Martin Miglioli, *On measures derived from orbital integrals*, arXiv:2511.07615 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix

namespace MvPolynomial

/-! ### 1. General `diffOp` Adjointness, Linear Forms, and Directional Derivatives -/

section DiffOpAdjoint
variable {σ R : Type*} [CommSemiring R]

/-- General polynomial-multiplication adjointness for `fischerBilin`. -/
theorem fischerBilin_mul_left (p f g : MvPolynomial σ R) :
    fischerBilin σ R (p * f) g = fischerBilin σ R f (diffOp p g) := by
  rw [← constantCoeff_diffOp_eq_fischerBilin, ← constantCoeff_diffOp_eq_fischerBilin,
    mul_comm p f, diffOp_mul, mul_apply_eq_comp]

theorem fischerBilin_diffOp_left (p f g : MvPolynomial σ R) :
    fischerBilin σ R (diffOp p f) g = fischerBilin σ R f (p * g) := by
  rw [fischerBilin_comm, ← fischerBilin_mul_left, fischerBilin_comm]

/-- `diffOp p` commutes with Taylor translation `taylor a`. -/
theorem diffOp_taylor (a : σ → R) (p f : MvPolynomial σ R) :
    diffOp p (taylor a f) = taylor a (diffOp p f) := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C r => simp
  | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
  | mul_X p₁ i hp₁ =>
    rw [diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe, pderiv_taylor, hp₁,
      mul_apply_eq_comp]; rfl

end DiffOpAdjoint

section DiffOpAdjointRCLike
variable {σ 𝕜 : Type*} [RCLike 𝕜]

private lemma fischerInner_sum_left {ι : Type*} (s : Finset ι) (u : ι → MvPolynomial σ 𝕜)
    (r : MvPolynomial σ 𝕜) : fischerInner (∑ i ∈ s, u i) r = ∑ i ∈ s, fischerInner (u i) r := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, fischerInner_add_left, ih, Finset.sum_insert hi]

private lemma fischerInner_sum_right {ι : Type*} (s : Finset ι) (r : MvPolynomial σ 𝕜)
    (v : ι → MvPolynomial σ 𝕜) : fischerInner r (∑ i ∈ s, v i) = ∑ i ∈ s, fischerInner r (v i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, fischerInner_add_right, ih, Finset.sum_insert hi]

/-- General polynomial-multiplication adjointness for `fischerInner`. -/
theorem fischerInner_mul_left (p f g : MvPolynomial σ 𝕜) :
    fischerInner (p * f) g = fischerInner f (diffOp (map (starRingEnd 𝕜) p) g) := by
  rw [fischerInner_eq_fischerBilin_map_conj, map_mul, fischerBilin_mul_left,
    ← fischerInner_eq_fischerBilin_map_conj]

theorem fischerInner_eq_fischerBilin_real (f g : MvPolynomial σ ℝ) :
    fischerInner f g = fischerBilin σ ℝ f g := by
  rw [fischerInner_eq_fischerBilin_map_conj,
    show starRingEnd ℝ = RingHom.id ℝ from RingHom.ext fun _ ↦ rfl, map_id]

theorem fischerInner_comm_real (f g : MvPolynomial σ ℝ) : fischerInner f g = fischerInner g f := by
  rw [← fischerInner_conj_symm, star_trivial]

/-- Over `ℝ`, multiplication by `p` is adjoint to `diffOp p`. -/
theorem fischerInner_mul_left_real (p f g : MvPolynomial σ ℝ) :
    fischerInner (p * f) g = fischerInner f (diffOp p g) := by
  rw [fischerInner_mul_left,
    show starRingEnd ℝ = RingHom.id ℝ from RingHom.ext fun _ ↦ rfl, map_id]

theorem fischerInner_diffOp_left_real (p f g : MvPolynomial σ ℝ) :
    fischerInner (diffOp p f) g = fischerInner f (p * g) := by
  rw [fischerInner_comm_real, ← fischerInner_mul_left_real, fischerInner_comm_real]

end DiffOpAdjointRCLike

section LinearFormAndDirDeriv
variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- The Euclidean linear form `∑ i, C (a i) * X i` associated to `a : σ → R`. -/
noncomputable def dotLinearForm (a : σ → R) : MvPolynomial σ R := ∑ i : σ, C (a i) * X i

theorem dotLinearForm_def (a : σ → R) : dotLinearForm a = ∑ i : σ, C (a i) * X i := rfl

@[simp, grind =] theorem dotLinearForm_zero : dotLinearForm (0 : σ → R) = 0 := by
  simp [dotLinearForm_def]

@[simp, grind =] theorem dotLinearForm_add (a b : σ → R) :
    dotLinearForm (a + b) = dotLinearForm a + dotLinearForm b := by
  simp [dotLinearForm_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem dotLinearForm_smul (c : R) (a : σ → R) :
    dotLinearForm (c • a) = c • dotLinearForm a := by
  simp only [dotLinearForm_def, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, map_mul, mul_assoc,
    Finset.mul_sum]

@[simp, grind =] theorem eval_dotLinearForm (a x : σ → R) :
    eval x (dotLinearForm a) = ∑ i : σ, a i * x i := by simp [dotLinearForm_def]

theorem isHomogeneous_dotLinearForm (a : σ → R) : (dotLinearForm a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X (a i) i

@[simp, grind =] theorem dotLinearForm_eq_zero_iff {a : σ → R} : dotLinearForm a = 0 ↔ a = 0 := by
  classical
  constructor
  · intro h; ext i
    have hc := congrArg (fun p : MvPolynomial σ R ↦ p.coeff (Finsupp.single i 1)) h
    simp only [dotLinearForm_def, coeff_sum, coeff_C_mul, coeff_X, AddMonoidAlgebra.coeff_zero,
      zero_apply] at hc
    rw [Finset.sum_eq_single i] at hc
    · simpa using hc
    · intro j _ hji; simp [Finsupp.single_left_inj one_ne_zero, hji.symm]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  · rintro rfl; exact dotLinearForm_zero

theorem totalDegree_dotLinearForm {a : σ → R} (ha : a ≠ 0) : (dotLinearForm a).totalDegree = 1 :=
  (isHomogeneous_dotLinearForm a).totalDegree (mt dotLinearForm_eq_zero_iff.mp ha)

theorem linearSubst_dotLinearForm (M : Matrix σ σ R) (a : σ → R) :
    linearSubst M (dotLinearForm a) = dotLinearForm (Mᵀ *ᵥ a) := by
  simp only [dotLinearForm_def, map_sum, map_mul, algHom_C, algebraMap_eq, linearSubst_X,
    Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mulVec, dotProduct, transpose_apply, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Directional derivative along `a : σ → R`, defined as `diffOp (dotLinearForm a)`. -/
noncomputable def dirDeriv (a : σ → R) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  diffOp (dotLinearForm a)

theorem dirDeriv_def (a : σ → R) : dirDeriv a = diffOp (dotLinearForm a) := rfl

theorem dirDeriv_apply (a : σ → R) (f : MvPolynomial σ R) :
    dirDeriv a f = ∑ i : σ, a i • pderiv i f := by
  simp only [dirDeriv_def, dotLinearForm_def, map_sum, LinearMap.sum_apply, map_mul,
    mul_apply_eq_comp, diffOp_C, diffOp_X, LinearMap.smul_apply, one_apply_eq_self]; rfl

@[simp, grind =] theorem dirDeriv_zero : dirDeriv (0 : σ → R) = 0 := by
  rw [dirDeriv_def, dotLinearForm_zero, map_zero]

@[simp, grind =] theorem dirDeriv_C (a : σ → R) (r : R) : dirDeriv a (C r) = 0 := by
  simp [dirDeriv_apply]

@[simp, grind =] theorem dirDeriv_X (a : σ → R) (i : σ) : dirDeriv a (X i) = C (a i) := by
  classical
  rw [dirDeriv_apply, Finset.sum_eq_single i]
  · simp [smul_eq_C_mul]
  · intro j _ hji; simp [pderiv_X_of_ne (Ne.symm hji)]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

@[simp, grind =] theorem dirDeriv_dotLinearForm (a b : σ → R) :
    dirDeriv a (dotLinearForm b) = C (∑ i : σ, a i * b i) := by
  rw [dotLinearForm_def, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← smul_eq_C_mul, map_smul, dirDeriv_X, smul_eq_C_mul, ← map_mul, mul_comm]

theorem dirDeriv_smul (c : R) (a : σ → R) : dirDeriv (c • a) = c • dirDeriv a := by
  rw [dirDeriv_def, dotLinearForm_smul, map_smul, dirDeriv_def]

/-- Product (Leibniz) rule for directional derivatives. -/
theorem dirDeriv_mul (a : σ → R) (f g : MvPolynomial σ R) :
    dirDeriv a (f * g) = dirDeriv a f * g + f * dirDeriv a g := by
  simp only [dirDeriv_apply, Derivation.leibniz, smul_add, Finset.sum_add_distrib,
    smul_eq_C_mul, Finset.sum_mul, Finset.mul_sum]
  rw [add_comm]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem dirDeriv_pow (a : σ → R) (f : MvPolynomial σ R) (n : ℕ) :
    dirDeriv a (f ^ (n + 1)) = ((n + 1 : ℕ) : R) • (f ^ n * dirDeriv a f) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, dirDeriv_mul, ih, smul_eq_C_mul, smul_eq_C_mul]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

/-- Directional derivatives commute: `∂_a (∂_b f) = ∂_b (∂_a f)`. -/
theorem dirDeriv_comm (a b : σ → R) (f : MvPolynomial σ R) :
    dirDeriv a (dirDeriv b f) = dirDeriv b (dirDeriv a f) := by
  have h : diffOp (dotLinearForm a * dotLinearForm b) f =
      diffOp (dotLinearForm b * dotLinearForm a) f := by rw [mul_comm]
  simpa [dirDeriv_def, diffOp_mul, mul_apply_eq_comp] using h

theorem totalDegree_dirDeriv_le (a : σ → R) (f : MvPolynomial σ R) :
    (dirDeriv a f).totalDegree ≤ f.totalDegree - 1 := by
  rw [dirDeriv_apply]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦
    (totalDegree_smul_le _ _).trans (totalDegree_pderiv_le i f))

theorem totalDegree_iterate_dirDeriv_le (a : σ → R) (m : ℕ) (f : MvPolynomial σ R) :
    ((dirDeriv a)^[m] f).totalDegree ≤ f.totalDegree - m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := totalDegree_dirDeriv_le a ((dirDeriv a)^[k] f); omega

theorem iterate_dirDeriv_eq_zero_of_totalDegree_lt (a : σ → R) {m : ℕ} {f : MvPolynomial σ R}
    (hm : f.totalDegree < m) : (dirDeriv a)^[m] f = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Function.iterate_succ_apply']; have := totalDegree_iterate_dirDeriv_le a k f
  rw [totalDegree_eq_zero_iff_eq_C.mp (by omega : ((dirDeriv a)^[k] f).totalDegree = 0), dirDeriv_C]

private lemma iterate_dirDeriv_add (a : σ → R) (m : ℕ) (f g : MvPolynomial σ R) :
    (dirDeriv a)^[m] (f + g) = (dirDeriv a)^[m] f + (dirDeriv a)^[m] g := by
  induction m with
  | zero => rfl
  | succ _ ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma iterate_dirDeriv_smul (a : σ → R) (m : ℕ) (c : R) (f : MvPolynomial σ R) :
    (dirDeriv a)^[m] (c • f) = c • (dirDeriv a)^[m] f := by
  induction m with
  | zero => rfl
  | succ _ ih => simp only [Function.iterate_succ_apply', ih, map_smul]

private lemma iterate_dirDeriv_smul_vec (c : R) (a : σ → R) (m : ℕ) (f : MvPolynomial σ R) :
    (dirDeriv (c • a))^[m] f = c ^ m • (dirDeriv a)^[m] f := by
  induction m with
  | zero => simp
  | succ _ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul, dirDeriv_smul,
      LinearMap.smul_apply, smul_smul, pow_succ]

theorem dirDeriv_linearSubst (M : Matrix σ σ R) (a : σ → R) (f : MvPolynomial σ R) :
    dirDeriv a (linearSubst M f) = linearSubst M (dirDeriv (M *ᵥ a) f) := by
  simp only [dirDeriv_apply, pderiv_linearSubst, map_sum, smul_eq_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, algHom_C, algebraMap_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem linearSubst_dirDeriv_of_transpose_mul_eq_one [DecidableEq σ] {M : Matrix σ σ R}
    (hM : Mᵀ * M = 1) (b : σ → R) (f : MvPolynomial σ R) :
    linearSubst M (dirDeriv b f) = dirDeriv (Mᵀ *ᵥ b) (linearSubst M f) := by
  rw [dirDeriv_linearSubst, mulVec_mulVec, mul_eq_one_comm.mpr hM, one_mulVec]

/-- Under an orthogonal matrix `M` (`Mᵀ * M = 1`), `linearSubst M` intertwines every `diffOp p`. -/
theorem linearSubst_diffOp_of_transpose_mul_eq_one [DecidableEq σ] {M : Matrix σ σ R}
    (hM : Mᵀ * M = 1) (p f : MvPolynomial σ R) :
    linearSubst M (diffOp p f) = diffOp (linearSubst M p) (linearSubst M f) := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C r => simp
  | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
  | mul_X p₁ i hp₁ =>
    rw [diffOp_mul, mul_apply_eq_comp, hp₁, map_mul, diffOp_mul, mul_apply_eq_comp]; congr 1
    have hXi : (X i : MvPolynomial σ R) = dotLinearForm (Pi.single i 1) := by
      simp [dotLinearForm_def, Pi.single_apply]
    have h1 := linearSubst_dirDeriv_of_transpose_mul_eq_one hM (Pi.single i 1) f
    rwa [dirDeriv_def, dirDeriv_def, ← linearSubst_dotLinearForm, ← hXi] at h1

end LinearFormAndDirDeriv

section LinearFormNeg
variable {σ R : Type*} [Fintype σ] [CommRing R]

@[simp, grind =] theorem dotLinearForm_neg (a : σ → R) : dotLinearForm (-a) = -dotLinearForm a := by
  simp [dotLinearForm_def]

theorem dirDeriv_neg (a : σ → R) : dirDeriv (-a) = -dirDeriv a := by
  rw [dirDeriv_def, dotLinearForm_neg, map_neg, dirDeriv_def]

end LinearFormNeg

/-! ### 2. Degree Truncation, Truncated Exponential Kernel, and Translation Adjointness -/

section TruncTotalDegree
variable {σ R : Type*} [CommSemiring R]

/-- Truncation linear operator keeping homogeneous components of total degree at most `k`. -/
noncomputable def truncTotalDegree (k : ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ∑ j ∈ Finset.range (k + 1), homogeneousComponent j

theorem truncTotalDegree_def (k : ℕ) :
    truncTotalDegree (σ := σ) (R := R) k = ∑ j ∈ Finset.range (k + 1), homogeneousComponent j := rfl

theorem truncTotalDegree_apply (k : ℕ) (p : MvPolynomial σ R) :
    truncTotalDegree k p = ∑ j ∈ Finset.range (k + 1), homogeneousComponent j p := by
  simp [truncTotalDegree_def]

theorem totalDegree_truncTotalDegree_le (k : ℕ) (p : MvPolynomial σ R) :
    (truncTotalDegree k p).totalDegree ≤ k := by
  rw [truncTotalDegree_apply]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj ↦
    (homogeneousComponent_isHomogeneous j p).totalDegree_le.trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

theorem truncTotalDegree_of_totalDegree_le {k : ℕ} {p : MvPolynomial σ R}
    (hp : p.totalDegree ≤ k) : truncTotalDegree k p = p := by
  rw [truncTotalDegree_apply]; conv_rhs => rw [← sum_homogeneousComponent p]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) fun j _ hj ↦ ?_).symm
  exact homogeneousComponent_eq_zero j p
    (Nat.lt_of_not_ge fun hle ↦ hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))

@[simp, grind =] theorem truncTotalDegree_idem (k : ℕ) (p : MvPolynomial σ R) :
    truncTotalDegree k (truncTotalDegree k p) = truncTotalDegree k p :=
  truncTotalDegree_of_totalDegree_le (totalDegree_truncTotalDegree_le k p)

theorem fischerInner_truncTotalDegree_left {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (p : MvPolynomial σ 𝕜) {q : MvPolynomial σ 𝕜} (hq : q.totalDegree ≤ k) :
    fischerInner (truncTotalDegree k p) q = fischerInner p q := by
  have hp : p = ∑ j ∈ Finset.range (max k p.totalDegree + 1), homogeneousComponent j p := by
    rw [← truncTotalDegree_apply, truncTotalDegree_of_totalDegree_le (le_max_right k p.totalDegree)]
  have hq' : q = ∑ m ∈ Finset.range (k + 1), homogeneousComponent m q := by
    rw [← truncTotalDegree_apply, truncTotalDegree_of_totalDegree_le hq]
  rw [truncTotalDegree_apply]; conv_rhs => rw [hp]
  rw [fischerInner_sum_left, fischerInner_sum_left]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left k p.totalDegree))) ?_
  intro j _ hj; rw [hq', fischerInner_sum_right]
  exact Finset.sum_eq_zero fun m hm ↦
    (homogeneousComponent_isHomogeneous j p).fischerInner_eq_zero_of_ne
      (homogeneousComponent_isHomogeneous m q) (fun h ↦ hj (h ▸ hm))

end TruncTotalDegree

section ExpTrunc
variable {σ : Type*} [Fintype σ]

/-- Degree-`k` truncated exponential `q_a^k(X) = ∑_{j=0}^k (j!)⁻¹ (∑_i a_i X_i)^j`. -/
noncomputable def expTrunc (a : σ → ℝ) (k : ℕ) : MvPolynomial σ ℝ :=
  ∑ j ∈ Finset.range (k + 1), ((j.factorial : ℝ)⁻¹) • (dotLinearForm a) ^ j

theorem expTrunc_def (a : σ → ℝ) (k : ℕ) :
    expTrunc a k = ∑ j ∈ Finset.range (k + 1), ((j.factorial : ℝ)⁻¹) • (dotLinearForm a) ^ j := rfl

theorem expTrunc_eq_sum_fischerKernel (a : σ → ℝ) (k : ℕ) :
    expTrunc a k = ∑ j ∈ Finset.range (k + 1), fischerKernel a j :=
  Finset.sum_congr rfl fun _ _ ↦ by simp [fischerKernel_def, dotLinearForm_def]

@[simp, grind =] theorem eval_expTrunc (a x : σ → ℝ) (k : ℕ) :
    eval x (expTrunc a k) =
      ∑ j ∈ Finset.range (k + 1), (∑ i : σ, a i * x i) ^ j / j.factorial := by
  rw [expTrunc_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [smul_eq_C_mul, map_mul, eval_C, map_pow, eval_dotLinearForm]; ring

theorem totalDegree_expTrunc_le (a : σ → ℝ) (k : ℕ) : (expTrunc a k).totalDegree ≤ k := by
  rw [expTrunc_eq_sum_fischerKernel]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj ↦
    (isHomogeneous_fischerKernel a j).totalDegree_le.trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

theorem linearSubst_expTrunc (M : Matrix σ σ ℝ) (a : σ → ℝ) (k : ℕ) :
    linearSubst M (expTrunc a k) = expTrunc (Mᵀ *ᵥ a) k := by
  simp only [expTrunc_def, map_sum, map_smul, map_pow, linearSubst_dotLinearForm]

theorem dirDeriv_expTrunc_succ (b a : σ → ℝ) (k : ℕ) :
    dirDeriv b (expTrunc a (k + 1)) = (∑ i : σ, b i * a i) • expTrunc a k := by
  rw [expTrunc_def, map_sum, Finset.sum_range_succ', pow_zero, map_smul,
    show (1 : MvPolynomial σ ℝ) = C 1 from rfl, dirDeriv_C, smul_zero, add_zero, expTrunc_def,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, dirDeriv_pow, dirDeriv_dotLinearForm, smul_eq_C_mul, smul_eq_C_mul,
    smul_eq_C_mul, smul_eq_C_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  calc
    C (((j + 1 : ℕ) : ℝ)⁻¹ * (j.factorial : ℝ)⁻¹) *
        (C ((j + 1 : ℕ) : ℝ) * (dotLinearForm a ^ j * C (∑ i, b i * a i)))
      = C ((((j + 1 : ℕ) : ℝ)⁻¹ * ((j + 1 : ℕ) : ℝ)) * (j.factorial : ℝ)⁻¹) *
          (C (∑ i, b i * a i) * dotLinearForm a ^ j) := by simp only [map_mul]; ring
    _ = C (∑ i, b i * a i) * (C (j.factorial : ℝ)⁻¹ * dotLinearForm a ^ j) := by
          rw [inv_mul_cancel₀ hj, one_mul]; ring

/-- **Reproducing property of `expTrunc a k`**: for `f.totalDegree ≤ k`,
`⟨expTrunc a k, f⟩_F = eval a f`. -/
theorem fischerInner_expTrunc_left (a : σ → ℝ) {k : ℕ} {f : MvPolynomial σ ℝ}
    (hf : f.totalDegree ≤ k) : fischerInner (expTrunc a k) f = eval a f := by
  have hdecomp : f = ∑ j ∈ Finset.range (k + 1), homogeneousComponent j f := by
    rw [← truncTotalDegree_apply, truncTotalDegree_of_totalDegree_le hf]
  rw [expTrunc_eq_sum_fischerKernel, fischerInner_sum_left]
  conv_lhs => arg 2; ext j; rw [hdecomp, fischerInner_sum_right]
  have hdiag : ∀ j ∈ Finset.range (k + 1),
      (∑ m ∈ Finset.range (k + 1), fischerInner (fischerKernel a j) (homogeneousComponent m f)) =
        eval a (homogeneousComponent j f) := fun j hj ↦ by
    rw [Finset.sum_eq_single j]
    · exact fischerInner_fischerKernel_left a (homogeneousComponent_isHomogeneous j f)
    · intro m _ hmj; exact (isHomogeneous_fischerKernel a j).fischerInner_eq_zero_of_ne
        (homogeneousComponent_isHomogeneous m f) hmj.symm
    · exact fun h ↦ (h hj).elim
  rw [Finset.sum_congr rfl hdiag, ← map_sum, ← hdecomp]

/-- **Polynomial Taylor theorem via `diffOp`**: for `f.totalDegree ≤ k`,
`diffOp (expTrunc a k) f = taylor a f`. -/
theorem diffOp_expTrunc_eq_taylor (a : σ → ℝ) {k : ℕ} {f : MvPolynomial σ ℝ}
    (hf : f.totalDegree ≤ k) : diffOp (expTrunc a k) f = taylor a f := by
  refine MvPolynomial.funext fun x ↦ ?_
  calc eval x (diffOp (expTrunc a k) f)
      = constantCoeff (taylor x (diffOp (expTrunc a k) f)) := (constantCoeff_taylor x _).symm
    _ = constantCoeff (diffOp (expTrunc a k) (taylor x f)) := by rw [diffOp_taylor]
    _ = fischerInner (expTrunc a k) (taylor x f) := by
          rw [constantCoeff_diffOp_eq_fischerBilin, fischerInner_eq_fischerBilin_real]
    _ = eval a (taylor x f) := fischerInner_expTrunc_left a ((totalDegree_taylor_le x f).trans hf)
    _ = eval x (taylor a f) := by rw [eval_taylor, eval_taylor, add_comm]

/-- Expansion of `taylor a f` in iterated directional derivatives when `f.totalDegree ≤ k`. -/
theorem taylor_eq_sum_iterate_dirDeriv (a : σ → ℝ) {k : ℕ} {f : MvPolynomial σ ℝ}
    (hf : f.totalDegree ≤ k) :
    taylor a f = ∑ j ∈ Finset.range (k + 1), ((j.factorial : ℝ)⁻¹) • (dirDeriv a)^[j] f := by
  have hpow : ∀ j : ℕ, diffOp (dotLinearForm a ^ j) f = (dirDeriv a)^[j] f := fun j ↦ by
    induction j with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', diffOp_mul, mul_apply_eq_comp, ← dirDeriv_def, ih,
        Function.iterate_succ_apply']
  rw [← diffOp_expTrunc_eq_taylor a hf, expTrunc_def, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, LinearMap.smul_apply, hpow j]

/-- **Translation adjointness** on `restrictTotalDegree σ ℝ k`: for `q.totalDegree ≤ k`,
`⟨truncTotalDegree k (expTrunc a k * p), q⟩_F = ⟨p, taylor a q⟩_F`. -/
theorem fischerInner_truncTotalDegree_expTrunc_mul (a : σ → ℝ) {k : ℕ} (p : MvPolynomial σ ℝ)
    {q : MvPolynomial σ ℝ} (hq : q.totalDegree ≤ k) :
    fischerInner (truncTotalDegree k (expTrunc a k * p)) q = fischerInner p (taylor a q) := by
  rw [fischerInner_truncTotalDegree_left k _ hq, fischerInner_mul_left_real,
    diffOp_expTrunc_eq_taylor a hq]

end ExpTrunc

/-! ### 3. Finite Orthogonal Group Actions and Isotypic Projections -/

section GroupProjections
variable {σ W : Type*} [Fintype σ] [DecidableEq σ] [Group W]

/-- Submodule of `ε`-equivariant polynomials under `w ↦ linearSubst (ρ w⁻¹)`. -/
noncomputable def isotypicSubmodule (ρ : W →* Matrix σ σ ℝ) (ε : W →* ℤˣ) :
    Submodule ℝ (MvPolynomial σ ℝ) where
  carrier := {f | ∀ w : W, linearSubst (ρ w⁻¹) f = ((ε w : ℤ) : ℝ) • f}
  add_mem' {f g} hf hg w := by rw [map_add, hf w, hg w, smul_add]
  zero_mem' w := by rw [map_zero, smul_zero]
  smul_mem' c {f} hf w := by rw [map_smul, hf w, smul_comm]

@[simp, grind =] theorem mem_isotypicSubmodule_iff {ρ : W →* Matrix σ σ ℝ} {ε : W →* ℤˣ}
    {f : MvPolynomial σ ℝ} :
    f ∈ isotypicSubmodule ρ ε ↔ ∀ w : W, linearSubst (ρ w⁻¹) f = ((ε w : ℤ) : ℝ) • f := Iff.rfl

private lemma intUnit_cast_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma intUnit_inv_cast (u : ℤˣ) : (((u⁻¹ : ℤˣ) : ℤ) : ℝ) = ((u : ℤ) : ℝ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

/-- Isotypic averaging projection `P_ε f = |W|⁻¹ ∑_{w ∈ W} ε(w) • linearSubst (ρ w⁻¹) f`. -/
noncomputable def isotypicProj [Fintype W] (ρ : W →* Matrix σ σ ℝ) (ε : W →* ℤˣ) :
    MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ :=
  ((Fintype.card W : ℝ)⁻¹) • ∑ w : W, ((ε w : ℤ) : ℝ) • (linearSubst (ρ w⁻¹)).toLinearMap

theorem isotypicProj_apply [Fintype W] (ρ : W →* Matrix σ σ ℝ) (ε : W →* ℤˣ)
    (f : MvPolynomial σ ℝ) :
    isotypicProj ρ ε f =
      ((Fintype.card W : ℝ)⁻¹) • ∑ w : W, ((ε w : ℤ) : ℝ) • linearSubst (ρ w⁻¹) f := by
  simp [isotypicProj]

theorem isotypicProj_mem [Fintype W] (ρ : W →* Matrix σ σ ℝ) (ε : W →* ℤˣ)
    (f : MvPolynomial σ ℝ) : isotypicProj ρ ε f ∈ isotypicSubmodule ρ ε := fun g ↦ by
  rw [isotypicProj_apply, map_smul, map_sum, smul_comm]; congr 1
  simp_rw [map_smul, ← linearSubst_mul_apply, ← map_mul, ← _root_.mul_inv_rev]
  rw [Finset.smul_sum]; refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun w ↦ ?_
  simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul, Int.cast_mul, smul_smul]
  rw [← mul_assoc, intUnit_cast_mul_self (ε g), one_mul]

theorem isotypicProj_eq_self_of_mem [Fintype W] (ρ : W →* Matrix σ σ ℝ) (ε : W →* ℤˣ)
    {f : MvPolynomial σ ℝ} (hf : f ∈ isotypicSubmodule ρ ε) : isotypicProj ρ ε f = f := by
  rw [isotypicProj_apply]
  have hterm : ∀ w : W, ((ε w : ℤ) : ℝ) • linearSubst (ρ w⁻¹) f = f := fun w ↦ by
    rw [hf w, smul_smul, intUnit_cast_mul_self, one_smul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

@[simp, grind =] theorem isotypicProj_idem [Fintype W] (ρ : W →* Matrix σ σ ℝ) (ε : W →* ℤˣ)
    (f : MvPolynomial σ ℝ) : isotypicProj ρ ε (isotypicProj ρ ε f) = isotypicProj ρ ε f :=
  isotypicProj_eq_self_of_mem ρ ε (isotypicProj_mem ρ ε f)

theorem totalDegree_isotypicProj_le [Fintype W] (ρ : W →* Matrix σ σ ℝ) (ε : W →* ℤˣ)
    (f : MvPolynomial σ ℝ) : (isotypicProj ρ ε f).totalDegree ≤ f.totalDegree := by
  rw [isotypicProj_apply]
  exact (totalDegree_smul_le _ _).trans ((totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun w _ ↦ (totalDegree_smul_le _ _).trans (totalDegree_linearSubst_le _ f)))

/-- **Self-adjointness of `isotypicProj`** for an orthogonal representation `ρ`. -/
theorem fischerInner_isotypicProj_left [Fintype W] {ρ : W →* Matrix σ σ ℝ}
    (hρ : ∀ w : W, (ρ w)ᵀ * ρ w = 1) (ε : W →* ℤˣ) (f g : MvPolynomial σ ℝ) :
    fischerInner (isotypicProj ρ ε f) g = fischerInner f (isotypicProj ρ ε g) := by
  rw [isotypicProj_apply, isotypicProj_apply, fischerInner_smul_left, fischerInner_smul_right,
    star_trivial, fischerInner_sum_left, fischerInner_sum_right]
  congr 1; refine Fintype.sum_equiv (Equiv.inv W) _ _ fun w ↦ ?_
  simp only [Equiv.inv_apply, fischerInner_smul_left, fischerInner_smul_right, star_trivial,
    map_inv, intUnit_inv_cast, inv_inv]
  congr 1
  have hinv := fischerInner_linearSubst_of_transpose_mul_eq_one (𝕜 := ℝ) (hρ w)
    (linearSubst (ρ w⁻¹) f) g
  rw [show (ρ w).map (algebraMap ℝ ℝ) = ρ w from by ext; rfl] at hinv
  rw [← linearSubst_mul_apply, ← map_mul, inv_mul_cancel, map_one, linearSubst_one,
    AlgHom.id_apply] at hinv
  exact hinv.symm

/-- **Projection inner-product identity**: `⟨P_ε f, g⟩_F = ⟨f, g⟩_F` for
`g ∈ isotypicSubmodule ρ ε`. -/
theorem fischerInner_isotypicProj_eq_of_mem [Fintype W] {ρ : W →* Matrix σ σ ℝ}
    (hρ : ∀ w : W, (ρ w)ᵀ * ρ w = 1) (ε : W →* ℤˣ) (f : MvPolynomial σ ℝ)
    {g : MvPolynomial σ ℝ} (hg : g ∈ isotypicSubmodule ρ ε) :
    fischerInner (isotypicProj ρ ε f) g = fischerInner f g := by
  rw [fischerInner_isotypicProj_left hρ, isotypicProj_eq_self_of_mem ρ ε hg]

/-- **Equivariant reproducing property**: `⟨P_ε (expTrunc a k), g⟩_F = eval a g` for
`g ∈ isotypicSubmodule ρ ε` with `g.totalDegree ≤ k`. -/
theorem fischerInner_isotypicProj_expTrunc_left [Fintype W] {ρ : W →* Matrix σ σ ℝ}
    (hρ : ∀ w : W, (ρ w)ᵀ * ρ w = 1) (ε : W →* ℤˣ) (a : σ → ℝ) {k : ℕ}
    {g : MvPolynomial σ ℝ} (hg : g ∈ isotypicSubmodule ρ ε) (hdeg : g.totalDegree ≤ k) :
    fischerInner (isotypicProj ρ ε (expTrunc a k)) g = eval a g := by
  rw [fischerInner_isotypicProj_eq_of_mem hρ ε _ hg, fischerInner_expTrunc_left a hdeg]

end GroupProjections

/-! ### 4. Hyperplane Reflections, Root Discriminant, Divisibility, and Adjoint Characterization -/

section ReflectionsAndDiscriminant
variable {σ : Type*}

private lemma X_dvd_of_eval_zero_coord (i₀ : σ) {f : MvPolynomial σ ℝ}
    (hf : ∀ y : σ → ℝ, y i₀ = 0 → eval y f = 0) : X i₀ ∣ f := by
  classical
  rw [X_dvd_iff_modMonomial_eq_zero]; refine MvPolynomial.funext fun y ↦ ?_; rw [map_zero]
  have hrem : eval y (f.modMonomial (Finsupp.single i₀ 1)) =
      eval (Function.update y i₀ 0) (f.modMonomial (Finsupp.single i₀ 1)) := by
    rw [eval_eq, eval_eq]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m i₀ = 0 := by
      have hnot : ¬ Finsupp.single i₀ 1 ≤ m := fun hle ↦
        (mem_support_iff.mp hm) (coeff_modMonomial_of_le f hle)
      rw [Finsupp.single_le_iff] at hnot; omega
    congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i₀ := fun h ↦ Finsupp.mem_support_iff.mp hj (h ▸ hm0)
    rw [Function.update_of_ne hji]
  have hdiv := congrArg (eval (Function.update y i₀ 0)) (divMonomial_add_modMonomial_single f i₀)
  simp only [map_add, map_mul, eval_X, Function.update_self, zero_mul, zero_add] at hdiv
  rw [hrem, hdiv, hf _ (Function.update_self i₀ 0 y)]

private lemma prime_dvd_finset_prod {p : MvPolynomial σ ℝ} (hp : Prime p)
    {s : Finset (σ → ℝ)} {g : (σ → ℝ) → MvPolynomial σ ℝ} (hd : p ∣ ∏ α ∈ s, g α) :
    ∃ α ∈ s, p ∣ g α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hd; exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | insert α s hα ih =>
    rw [Finset.prod_insert hα] at hd
    rcases hp.dvd_or_dvd hd with h1 | h2
    · exact ⟨α, Finset.mem_insert_self α s, h1⟩
    · obtain ⟨β, hβ, hdβ⟩ := ih h2; exact ⟨β, Finset.mem_insert_of_mem hβ, hdβ⟩

variable [Fintype σ]

private lemma sum_mul_self_ne_zero {α : σ → ℝ} (hα : α ≠ 0) : (∑ i : σ, α i * α i) ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : σ, α i ≠ 0 := by
    by_contra h; push Not at h; exact hα (by ext i; exact h i)
  exact (Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (α i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩).ne'

/-- Euclidean reflection matrix across `⟨α, x⟩ = 0`: `s_α = I - (2 / ‖α‖²) α αᵀ`. -/
noncomputable def reflectMatrix [DecidableEq σ] (α : σ → ℝ) : Matrix σ σ ℝ :=
  1 - (2 / ∑ k : σ, α k * α k) • Matrix.of fun i j ↦ α i * α j

theorem reflectMatrix_def [DecidableEq σ] (α : σ → ℝ) :
    reflectMatrix α = 1 - (2 / ∑ k : σ, α k * α k) • Matrix.of fun i j ↦ α i * α j := rfl

@[simp, grind =] theorem reflectMatrix_transpose [DecidableEq σ] (α : σ → ℝ) :
    (reflectMatrix α)ᵀ = reflectMatrix α := by
  ext i j; simp [reflectMatrix_def, Matrix.one_apply, eq_comm, mul_comm]

/-- Action of `reflectMatrix α` on vectors: `s_α x = x - (2 ⟨α, x⟩ / ‖α‖²) α`. -/
theorem reflectMatrix_mulVec [DecidableEq σ] (α x : σ → ℝ) :
    reflectMatrix α *ᵥ x = x - (2 * (∑ j : σ, α j * x j) / ∑ k : σ, α k * α k) • α := by
  rw [reflectMatrix_def, sub_mulVec, one_mulVec, smul_mulVec]; ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.of_apply]
  have h : ∑ j : σ, α i * α j * x j = α i * ∑ j : σ, α j * x j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h]; ring

theorem reflectMatrix_mulVec_self [DecidableEq σ] {α : σ → ℝ} (hα : α ≠ 0) :
    reflectMatrix α *ᵥ α = -α := by
  rw [reflectMatrix_mulVec, mul_div_cancel_right₀ _ (sum_mul_self_ne_zero hα), two_smul,
    sub_add_cancel_left]

theorem reflectMatrix_mulVec_of_dotProduct_eq_zero [DecidableEq σ] (α x : σ → ℝ)
    (hx : ∑ i : σ, α i * x i = 0) : reflectMatrix α *ᵥ x = x := by
  rw [reflectMatrix_mulVec, hx]; simp

theorem reflectMatrix_mul_self [DecidableEq σ] {α : σ → ℝ} (hα : α ≠ 0) :
    reflectMatrix α * reflectMatrix α = 1 := by
  have hinv : ∀ x : σ → ℝ, (reflectMatrix α * reflectMatrix α) *ᵥ x = (1 : Matrix σ σ ℝ) *ᵥ x :=
    fun x ↦ by
      rw [← mulVec_mulVec]
      conv_lhs => arg 2; rw [reflectMatrix_mulVec]
      rw [mulVec_sub, mulVec_smul, reflectMatrix_mulVec, reflectMatrix_mulVec_self hα,
        smul_neg, sub_neg_eq_add, sub_add_cancel, one_mulVec]
  ext i j; simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (hinv (Pi.single j 1)) i

theorem reflectMatrix_transpose_mul_self [DecidableEq σ] {α : σ → ℝ} (hα : α ≠ 0) :
    (reflectMatrix α)ᵀ * reflectMatrix α = 1 := by
  rw [reflectMatrix_transpose, reflectMatrix_mul_self hα]

private noncomputable def linearFormEquiv [DecidableEq σ] {α : σ → ℝ} {i₀ : σ} (hi₀ : α i₀ ≠ 0) :
    MvPolynomial σ ℝ ≃ₐ[ℝ] MvPolynomial σ ℝ :=
  let φ : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
    aeval (Function.update (X : σ → MvPolynomial σ ℝ) i₀ (dotLinearForm α))
  let ψ : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
    aeval (Function.update (X : σ → MvPolynomial σ ℝ) i₀
      (C (α i₀)⁻¹ * (X i₀ - ∑ j ∈ Finset.univ.erase i₀, C (α j) * X j)))
  have hdot : dotLinearForm α = C (α i₀) * X i₀ + ∑ j ∈ Finset.univ.erase i₀, C (α j) * X j := by
    rw [dotLinearForm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hφψ : φ.comp ψ = AlgHom.id ℝ _ := algHom_ext fun i ↦ by
    by_cases hi : i = i₀
    · subst hi
      have hsum : ∑ j ∈ Finset.univ.erase i, C (α j) * φ (X j) =
          ∑ j ∈ Finset.univ.erase i, C (α j) * X j :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [φ, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ψ, aeval_X, Function.update_self, map_mul,
        algHom_C, algebraMap_eq, map_sub, map_sum, hsum]
      simp only [φ, aeval_X, Function.update_self, hdot, add_sub_cancel_right, ← mul_assoc,
        ← map_mul, inv_mul_cancel₀ hi₀, map_one, one_mul]
    · simp [φ, ψ, Function.update_of_ne hi]
  have hψφ : ψ.comp φ = AlgHom.id ℝ _ := algHom_ext fun i ↦ by
    by_cases hi : i = i₀
    · subst hi
      have hsum : ∑ j ∈ Finset.univ.erase i, C (α j) * ψ (X j) =
          ∑ j ∈ Finset.univ.erase i, C (α j) * X j :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [ψ, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, aeval_X, Function.update_self, hdot,
        map_add, map_mul, algHom_C, algebraMap_eq, map_sum, hsum]
      simp only [ψ, aeval_X, Function.update_self, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hi₀,
        map_one, one_mul, sub_add_cancel]
    · simp [φ, ψ, Function.update_of_ne hi]
  AlgEquiv.ofAlgHom φ ψ hφψ hψφ

/-- If `α ≠ 0` and `f` vanishes on `⟨α, x⟩ = 0`, then `dotLinearForm α ∣ f`. -/
theorem dotLinearForm_dvd_of_eval_eq_zero {α : σ → ℝ} (hα : α ≠ 0) {f : MvPolynomial σ ℝ}
    (hf : ∀ x : σ → ℝ, ∑ i : σ, α i * x i = 0 → eval x f = 0) : dotLinearForm α ∣ f := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : σ, α i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hα (by ext i; exact h i)
  let e := linearFormEquiv hi₀
  obtain ⟨q, hq⟩ : X i₀ ∣ e.symm f := X_dvd_of_eval_zero_coord i₀ fun y hy ↦ by
    let z : σ → ℝ := Function.update y i₀
      ((α i₀)⁻¹ * (y i₀ - ∑ j ∈ Finset.univ.erase i₀, α j * y j))
    have hev : ∀ p : MvPolynomial σ ℝ, eval y (e.symm p) = eval z p := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C r => rw [← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq, eval_C, eval_C]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a j ha =>
        rw [map_mul, map_mul, map_mul, ha]; congr 1
        by_cases hj : j = i₀
        · subst hj; simp [e, linearFormEquiv, z]
        · simp [e, linearFormEquiv, z, Function.update_of_ne hj]
    rw [hev]; refine hf z ?_; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hsum : ∑ j ∈ Finset.univ.erase i₀, α j * z j =
        ∑ j ∈ Finset.univ.erase i₀, α j * y j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [z, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsum]; simp only [z, Function.update_self, hy, zero_sub]; field_simp [hi₀]; ring
  refine ⟨e q, ?_⟩
  have h1 := congrArg e hq; simp only [AlgEquiv.apply_symm_apply, map_mul] at h1
  rwa [show e (X i₀) = dotLinearForm α by simp [e, linearFormEquiv]] at h1

/-- Every nonzero linear form `dotLinearForm α` is prime in `MvPolynomial σ ℝ`. -/
theorem prime_dotLinearForm {α : σ → ℝ} (hα : α ≠ 0) : Prime (dotLinearForm α) := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : σ, α i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hα (by ext i; exact h i)
  let e := linearFormEquiv hi₀; have hprimeX : Prime (X i₀ : MvPolynomial σ ℝ) := prime_X
  rw [← show e (X i₀) = dotLinearForm α by simp [e, linearFormEquiv]]
  refine ⟨fun hz ↦ hprimeX.ne_zero (by simp at hz),
    fun ⟨u, hu⟩ ↦ hprimeX.not_isUnit (isUnit_iff_exists_inv.mpr ⟨e.symm ↑u⁻¹, by
      have h1 := congrArg e.symm (show e (X i₀) * ↑u⁻¹ = 1 by rw [← hu]; simp)
      simpa [map_mul] using h1⟩),
    fun a b ⟨c, hc⟩ ↦ ?_⟩
  have h1 : X i₀ ∣ e.symm a * e.symm b :=
    ⟨e.symm c, by rw [← map_mul, hc, map_mul, e.symm_apply_apply]⟩
  rcases hprimeX.dvd_or_dvd h1 with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact Or.inl ⟨e d, by rw [← map_mul, ← hd, e.apply_symm_apply]⟩
  · exact Or.inr ⟨e d, by rw [← map_mul, ← hd, e.apply_symm_apply]⟩

theorem not_dotLinearForm_dvd_of_not_proportional {α β : σ → ℝ}
    (hα : α ≠ 0) (hnp : ∀ c : ℝ, β ≠ c • α) : ¬ dotLinearForm α ∣ dotLinearForm β := by
  rintro ⟨q, hq⟩
  have hβ_ne : β ≠ 0 := fun h ↦ hnp 0 (by simp [h])
  have hq_ne : q ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hq; exact hβ_ne (dotLinearForm_eq_zero_iff.mp hq)
  have hdeg : q.totalDegree = 0 := by
    have hmul := totalDegree_mul_of_isDomain (mt dotLinearForm_eq_zero_iff.mp hα) hq_ne
    rw [← hq, totalDegree_dotLinearForm hβ_ne, totalDegree_dotLinearForm hα] at hmul; omega
  rw [totalDegree_eq_zero_iff_eq_C.mp hdeg, mul_comm, ← smul_eq_C_mul, ← dotLinearForm_smul] at hq
  exact hnp (q.coeff 0) (sub_eq_zero.mp (dotLinearForm_eq_zero_iff.mp (by
    rw [sub_eq_add_neg, dotLinearForm_add, dotLinearForm_neg, hq, add_neg_cancel])))

/-- The root discriminant polynomial `Δ(X) = ∏_{α ∈ Φpos} dotLinearForm α`. -/
noncomputable def rootDiscriminant (Φpos : Finset (σ → ℝ)) : MvPolynomial σ ℝ :=
  ∏ α ∈ Φpos, dotLinearForm α

theorem rootDiscriminant_def (Φpos : Finset (σ → ℝ)) :
    rootDiscriminant Φpos = ∏ α ∈ Φpos, dotLinearForm α := rfl

@[simp, grind =] theorem rootDiscriminant_empty : rootDiscriminant (∅ : Finset (σ → ℝ)) = 1 := by
  simp [rootDiscriminant_def]

@[simp, grind =] theorem rootDiscriminant_singleton (α : σ → ℝ) :
    rootDiscriminant ({α} : Finset (σ → ℝ)) = dotLinearForm α := by simp [rootDiscriminant_def]

@[simp, grind =] theorem eval_rootDiscriminant (Φpos : Finset (σ → ℝ)) (x : σ → ℝ) :
    eval x (rootDiscriminant Φpos) = ∏ α ∈ Φpos, ∑ i : σ, α i * x i := by
  simp [rootDiscriminant_def]

theorem isHomogeneous_rootDiscriminant (Φpos : Finset (σ → ℝ)) :
    (rootDiscriminant Φpos).IsHomogeneous Φpos.card := by
  classical induction Φpos using Finset.induction_on with
  | empty => simpa using isHomogeneous_one σ ℝ
  | insert α s hα ih =>
    rw [rootDiscriminant_def, Finset.prod_insert hα, Finset.card_insert_of_notMem hα, add_comm]
    exact (isHomogeneous_dotLinearForm α).mul ih

theorem rootDiscriminant_ne_zero {Φpos : Finset (σ → ℝ)} (hΦ : ∀ α ∈ Φpos, α ≠ 0) :
    rootDiscriminant Φpos ≠ 0 := by
  rw [rootDiscriminant_def, Finset.prod_ne_zero_iff]
  exact fun α hα ↦ mt dotLinearForm_eq_zero_iff.mp (hΦ α hα)

theorem totalDegree_rootDiscriminant {Φpos : Finset (σ → ℝ)} (hΦ : ∀ α ∈ Φpos, α ≠ 0) :
    (rootDiscriminant Φpos).totalDegree = Φpos.card :=
  (isHomogeneous_rootDiscriminant Φpos).totalDegree (rootDiscriminant_ne_zero hΦ)

theorem totalDegree_le_of_eq_rootDiscriminant_mul {Φpos : Finset (σ → ℝ)}
    (hΦ₀ : ∀ α ∈ Φpos, α ≠ 0) {k : ℕ} {f g : MvPolynomial σ ℝ}
    (hf : f.totalDegree ≤ k + Φpos.card) (hfg : f = rootDiscriminant Φpos * g) :
    g.totalDegree ≤ k := by
  by_cases hg0 : g = 0
  · simp [hg0]
  · have hdeg := totalDegree_mul_of_isDomain (rootDiscriminant_ne_zero hΦ₀) hg0
    rw [← hfg, totalDegree_rootDiscriminant hΦ₀] at hdeg; omega

/-- **Adjoint of division by `Δ` on `1`**: `⟨Δ * q, ⟨Δ, Δ⟩_F⁻¹ • Δ⟩_F = ⟨q, 1⟩_F`. -/
theorem fischerInner_rootDiscriminant_mul_inv_self {Φpos : Finset (σ → ℝ)}
    (hΦ₀ : ∀ α ∈ Φpos, α ≠ 0) (q : MvPolynomial σ ℝ) :
    fischerInner (rootDiscriminant Φpos * q)
      ((fischerInner (rootDiscriminant Φpos) (rootDiscriminant Φpos))⁻¹ • rootDiscriminant Φpos) =
      fischerInner q 1 := by
  have hnorm_ne := mt fischerInner_self_eq_zero_iff.mp (rootDiscriminant_ne_zero hΦ₀)
  rw [fischerInner_smul_right]
  have hdecomp : rootDiscriminant Φpos * q =
      ∑ j ∈ Finset.range (q.totalDegree + 1), rootDiscriminant Φpos * homogeneousComponent j q := by
    conv_lhs => rw [← sum_homogeneousComponent q]
    rw [Finset.mul_sum]
  rw [hdecomp, fischerInner_sum_left, Finset.sum_eq_single 0]
  · rw [homogeneousComponent_zero, mul_comm (rootDiscriminant Φpos), ← smul_eq_C_mul,
      fischerInner_smul_left, star_trivial, ← mul_assoc, mul_comm _ (q.coeff 0), mul_assoc,
      inv_mul_cancel₀ hnorm_ne, mul_one, show (1 : MvPolynomial σ ℝ) = C 1 from rfl,
      fischerInner_C_right, mul_one, star_trivial, constantCoeff_eq]
  · intro j _ hj0
    exact ((isHomogeneous_rootDiscriminant Φpos).mul
      (homogeneousComponent_isHomogeneous j q)).fischerInner_eq_zero_of_ne
      (isHomogeneous_rootDiscriminant Φpos) (by omega)
  · exact fun h ↦ (h (Finset.mem_range.mpr (Nat.succ_pos _))).elim

/-- **Discriminant divisibility**: if `Φpos` consists of nonzero pairwise non-proportional vectors
and `f` is skew-symmetric under reflection across every `α ∈ Φpos`, then
`rootDiscriminant Φpos ∣ f`. -/
theorem rootDiscriminant_dvd_of_forall_reflect [DecidableEq σ] {Φpos : Finset (σ → ℝ)}
    (hΦ₀ : ∀ α ∈ Φpos, α ≠ 0)
    (hΦ_indep : ∀ α ∈ Φpos, ∀ β ∈ Φpos, α ≠ β → ∀ c : ℝ, β ≠ c • α)
    {f : MvPolynomial σ ℝ} (hf : ∀ α ∈ Φpos, linearSubst (reflectMatrix α) f = -f) :
    rootDiscriminant Φpos ∣ f := by
  have hdvd : ∀ α ∈ Φpos, dotLinearForm α ∣ f := fun α hα ↦
    dotLinearForm_dvd_of_eval_eq_zero (hΦ₀ α hα) fun x hx ↦ by
      have h1 : eval x (linearSubst (reflectMatrix α) f) = eval x f := by
        rw [eval_linearSubst, reflectMatrix_mulVec_of_dotProduct_eq_zero α x hx]
      rw [hf α hα, map_neg] at h1; linarith
  clear hf
  induction Φpos using Finset.induction_on with
  | empty => simp
  | insert α s hα ih =>
    obtain ⟨q, hq⟩ := ih (fun β hβ ↦ hΦ₀ β (Finset.mem_insert_of_mem hβ))
      (fun β hβ γ hγ hne c ↦ hΦ_indep β (Finset.mem_insert_of_mem hβ)
        γ (Finset.mem_insert_of_mem hγ) hne c)
      (fun β hβ ↦ hdvd β (Finset.mem_insert_of_mem hβ))
    have hprime := prime_dotLinearForm (hΦ₀ α (Finset.mem_insert_self α s))
    rcases hprime.dvd_or_dvd (hq ▸ hdvd α (Finset.mem_insert_self α s)) with hdiv | ⟨r, hr⟩
    · obtain ⟨β, hβ, hαβ⟩ := prime_dvd_finset_prod hprime hdiv
      exact (not_dotLinearForm_dvd_of_not_proportional (hΦ₀ α (Finset.mem_insert_self α s))
        (hΦ_indep α (Finset.mem_insert_self α s) β (Finset.mem_insert_of_mem hβ)
          (fun h ↦ hα (h ▸ hβ))) hαβ).elim
    · refine ⟨r, ?_⟩
      rw [rootDiscriminant_def, Finset.prod_insert hα, ← rootDiscriminant_def, hq, hr]; ring

section GroupDiscriminant
variable {W : Type*} [Group W] [DecidableEq σ]
variable {ρ : W →* Matrix σ σ ℝ} {ε : W →* ℤˣ} {Φpos : Finset (σ → ℝ)}

/-- **Unique quotient factorization of alternating polynomials**: every `f ∈ isotypicSubmodule ρ ε`
factors uniquely as `f = rootDiscriminant Φpos * g` with `g ∈ isotypicSubmodule ρ 1`. -/
theorem existsUnique_rootDiscriminant_mul (hΦ₀ : ∀ α ∈ Φpos, α ≠ 0)
    (hΦ_indep : ∀ α ∈ Φpos, ∀ β ∈ Φpos, α ≠ β → ∀ c : ℝ, β ≠ c • α)
    (hΔ : rootDiscriminant Φpos ∈ isotypicSubmodule ρ ε)
    (hrefl : ∀ α ∈ Φpos, ∃ w : W, ρ w = reflectMatrix α ∧ ε w = -1)
    {f : MvPolynomial σ ℝ} (hf : f ∈ isotypicSubmodule ρ ε) :
    ∃! g : MvPolynomial σ ℝ, g ∈ isotypicSubmodule ρ 1 ∧ f = rootDiscriminant Φpos * g := by
  have hf_refl : ∀ α ∈ Φpos, linearSubst (reflectMatrix α) f = -f := fun α hα ↦ by
    obtain ⟨w, hw, hε⟩ := hrefl α hα
    have hinv : ρ w⁻¹ = reflectMatrix α := by
      have h2 := congrArg (reflectMatrix α * ·)
        (show ρ w * ρ w⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
      rwa [hw, ← Matrix.mul_assoc, reflectMatrix_mul_self (hΦ₀ α hα), Matrix.one_mul,
        Matrix.mul_one] at h2
    have hfw := hf w; rw [hinv, hε] at hfw; simpa using hfw
  obtain ⟨g, hg⟩ := rootDiscriminant_dvd_of_forall_reflect hΦ₀ hΦ_indep hf_refl
  have hΔne := rootDiscriminant_ne_zero hΦ₀
  have hg_sym : g ∈ isotypicSubmodule ρ 1 := fun w ↦ by
    have h1 := hf w; rw [hg, map_mul, hΔ w, smul_mul_assoc] at h1
    have hmul := congrArg (((ε w : ℤ) : ℝ) • ·) h1
    simp only [smul_smul, intUnit_cast_mul_self, one_smul] at hmul
    simpa using mul_left_cancel₀ hΔne hmul
  exact ⟨g, ⟨hg_sym, hg⟩, fun g' ⟨_, hg'⟩ ↦ mul_left_cancel₀ hΔne (hg'.symm.trans hg)⟩

/-- **Weyl equivariance of the differential discriminant**. -/
theorem linearSubst_diffOp_rootDiscriminant (hρ : ∀ w : W, (ρ w)ᵀ * ρ w = 1)
    (hΔ : rootDiscriminant Φpos ∈ isotypicSubmodule ρ ε) (w : W) (f : MvPolynomial σ ℝ) :
    linearSubst (ρ w⁻¹) (diffOp (rootDiscriminant Φpos) f) =
      ((ε w : ℤ) : ℝ) • diffOp (rootDiscriminant Φpos) (linearSubst (ρ w⁻¹) f) := by
  rw [linearSubst_diffOp_of_transpose_mul_eq_one (hρ w⁻¹), hΔ w, map_smul, LinearMap.smul_apply]

theorem diffOp_rootDiscriminant_mem_sym (hρ : ∀ w : W, (ρ w)ᵀ * ρ w = 1)
    (hΔ : rootDiscriminant Φpos ∈ isotypicSubmodule ρ ε) {f : MvPolynomial σ ℝ}
    (hf : f ∈ isotypicSubmodule ρ ε) : diffOp (rootDiscriminant Φpos) f ∈ isotypicSubmodule ρ 1 :=
  fun w ↦ by
    rw [linearSubst_diffOp_rootDiscriminant hρ hΔ, hf w, map_smul, smul_smul,
      intUnit_cast_mul_self, one_smul]; simp

/-- **Left-inverse characterization of the adjoint of division by `Δ`**. -/
theorem diffOp_rootDiscriminant_comp_eq_id (hρ : ∀ w : W, (ρ w)ᵀ * ρ w = 1)
    (hΔ : rootDiscriminant Φpos ∈ isotypicSubmodule ρ ε)
    {I : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ}
    (hI_mem : ∀ q ∈ isotypicSubmodule ρ 1, I q ∈ isotypicSubmodule ρ ε)
    (hI_adj : ∀ p ∈ isotypicSubmodule ρ 1, ∀ q ∈ isotypicSubmodule ρ 1,
      fischerInner (rootDiscriminant Φpos * p) (I q) = fischerInner p q)
    {q : MvPolynomial σ ℝ} (hq : q ∈ isotypicSubmodule ρ 1) :
    diffOp (rootDiscriminant Φpos) (I q) = q := by
  have hdiff : diffOp (rootDiscriminant Φpos) (I q) - q ∈ isotypicSubmodule ρ 1 :=
    Submodule.sub_mem _ (diffOp_rootDiscriminant_mem_sym hρ hΔ (hI_mem q hq)) hq
  exact sub_eq_zero.mp (fischerInner_self_eq_zero_iff.mp (by
    rw [fischerInner_sub_right, ← fischerInner_mul_left_real, hI_adj _ hdiff q hq, sub_self]))

/-- **Right-inverse characterization of the adjoint of division by `Δ`**. -/
theorem comp_diffOp_rootDiscriminant_eq_id (hρ : ∀ w : W, (ρ w)ᵀ * ρ w = 1)
    (hΦ₀ : ∀ α ∈ Φpos, α ≠ 0) (hΦ_indep : ∀ α ∈ Φpos, ∀ β ∈ Φpos, α ≠ β → ∀ c : ℝ, β ≠ c • α)
    (hΔ : rootDiscriminant Φpos ∈ isotypicSubmodule ρ ε)
    (hrefl : ∀ α ∈ Φpos, ∃ w : W, ρ w = reflectMatrix α ∧ ε w = -1)
    {I : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ}
    (hI_mem : ∀ q ∈ isotypicSubmodule ρ 1, I q ∈ isotypicSubmodule ρ ε)
    (hI_adj : ∀ p ∈ isotypicSubmodule ρ 1, ∀ q ∈ isotypicSubmodule ρ 1,
      fischerInner (rootDiscriminant Φpos * p) (I q) = fischerInner p q)
    {r : MvPolynomial σ ℝ} (hr : r ∈ isotypicSubmodule ρ ε) :
    I (diffOp (rootDiscriminant Φpos) r) = r := by
  have hsym := diffOp_rootDiscriminant_mem_sym hρ hΔ hr
  obtain ⟨u, ⟨hu_sym, hu_eq⟩, _⟩ := existsUnique_rootDiscriminant_mul hΦ₀ hΦ_indep hΔ hrefl
    (Submodule.sub_mem _ (hI_mem _ hsym) hr)
  exact sub_eq_zero.mp (fischerInner_self_eq_zero_iff.mp (by
    conv_lhs => arg 1; rw [hu_eq]
    rw [fischerInner_sub_right, hI_adj u hu_sym _ hsym, ← fischerInner_mul_left_real, sub_self]))

end GroupDiscriminant
end ReflectionsAndDiscriminant

/-! ### 5. Directional Antiderivatives, Discriminant Adjoint Factorization, and Exponentials -/

section DirectionalAntiderivative
variable {σ : Type*} [Fintype σ]

/-- Normalized dual vector `α° = (∑ i, α i * α i)⁻¹ • α` satisfying `⟨α, α°⟩ = 1` for `α ≠ 0`. -/
noncomputable def dualVec (α : σ → ℝ) : σ → ℝ := (∑ i : σ, α i * α i)⁻¹ • α

theorem dualVec_def (α : σ → ℝ) : dualVec α = (∑ i : σ, α i * α i)⁻¹ • α := rfl

@[simp, grind =] theorem dualVec_zero : dualVec (0 : σ → ℝ) = 0 := by simp [dualVec_def]

@[simp, grind =] theorem dualVec_neg (α : σ → ℝ) : dualVec (-α) = -dualVec α := by
  simp [dualVec_def]

theorem sum_mul_dualVec {α : σ → ℝ} (hα : α ≠ 0) : ∑ i : σ, α i * dualVec α i = 1 := by
  simp only [dualVec_def, Pi.smul_apply, smul_eq_mul]
  rw [show (∑ i : σ, α i * ((∑ j, α j * α j)⁻¹ * α i)) =
    (∑ j, α j * α j)⁻¹ * ∑ i : σ, α i * α i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact inv_mul_cancel₀ (sum_mul_self_ne_zero hα)

theorem dualVec_transpose_mulVec [DecidableEq σ] {M : Matrix σ σ ℝ} (hM : Mᵀ * M = 1)
    (α : σ → ℝ) : dualVec (Mᵀ *ᵥ α) = Mᵀ *ᵥ dualVec α := by
  have hnorm : ∑ i : σ, (Mᵀ *ᵥ α) i * (Mᵀ *ᵥ α) i = ∑ i : σ, α i * α i := by
    have h1 : (Mᵀ *ᵥ α) ⬝ᵥ (Mᵀ *ᵥ α) = α ⬝ᵥ α := by
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mul_eq_one_comm.mpr hM, one_mulVec]
    simpa [dotProduct] using h1
  simp only [dualVec_def, hnorm, mulVec_smul]

private lemma dirAntideriv_sum_eq_of_le (α : σ → ℝ) {N₁ N₂ : ℕ} {f : MvPolynomial σ ℝ}
    (h1 : f.totalDegree ≤ N₁) (h12 : N₁ ≤ N₂) :
    (∑ m ∈ Finset.range (N₁ + 1), ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) •
        (dotLinearForm (dualVec α) ^ (m + 1) * (dirDeriv α)^[m] f)) =
      ∑ m ∈ Finset.range (N₂ + 1), ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) •
        (dotLinearForm (dualVec α) ^ (m + 1) * (dirDeriv α)^[m] f) := by
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h12)) fun m _ hm ↦ ?_
  have hge : N₁ + 1 ≤ m := Nat.not_lt.mp (by simpa [Finset.mem_range] using hm)
  rw [iterate_dirDeriv_eq_zero_of_totalDegree_lt α (by omega), mul_zero, smul_zero]

/-- Algebraic directional antiderivative
`I_α f = ∑_{m=0}^{\deg f} ((-1)^m / (m+1)!) * ℓ_{α°}^{m+1} * ∂_α^m f`. -/
noncomputable def dirAntideriv (α : σ → ℝ) : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ where
  toFun f := ∑ m ∈ Finset.range (f.totalDegree + 1),
    ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) •
      (dotLinearForm (dualVec α) ^ (m + 1) * (dirDeriv α)^[m] f)
  map_add' f g := by
    rw [dirAntideriv_sum_eq_of_le α le_rfl ((totalDegree_add f g).trans
        (max_le (le_max_left _ _) (le_max_right _ _))),
      dirAntideriv_sum_eq_of_le α le_rfl (le_max_left f.totalDegree g.totalDegree),
      dirAntideriv_sum_eq_of_le α le_rfl (le_max_right f.totalDegree g.totalDegree),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [iterate_dirDeriv_add, mul_add, smul_add]
  map_smul' c f := by
    rw [dirAntideriv_sum_eq_of_le α le_rfl (totalDegree_smul_le c f), RingHom.id_apply,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [iterate_dirDeriv_smul, mul_smul_comm, smul_comm]

theorem dirAntideriv_def (α : σ → ℝ) (f : MvPolynomial σ ℝ) :
    dirAntideriv α f = ∑ m ∈ Finset.range (f.totalDegree + 1),
      ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) •
        (dotLinearForm (dualVec α) ^ (m + 1) * (dirDeriv α)^[m] f) := rfl

theorem dirAntideriv_eq_sum_of_le (α : σ → ℝ) {N : ℕ} {f : MvPolynomial σ ℝ}
    (hN : f.totalDegree ≤ N) :
    dirAntideriv α f = ∑ m ∈ Finset.range (N + 1),
      ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) •
        (dotLinearForm (dualVec α) ^ (m + 1) * (dirDeriv α)^[m] f) :=
  dirAntideriv_sum_eq_of_le α le_rfl hN

@[simp, grind =] theorem dirAntideriv_zero_vec (f : MvPolynomial σ ℝ) :
    dirAntideriv (0 : σ → ℝ) f = 0 := by
  rw [dirAntideriv_def]
  exact Finset.sum_eq_zero fun m _ ↦ by
    rw [dualVec_zero, dotLinearForm_zero, zero_pow (Nat.succ_ne_zero m), zero_mul, smul_zero]

/-- **Right inverse property**: for `α ≠ 0`, `dirDeriv α (dirAntideriv α f) = f`. -/
theorem dirDeriv_dirAntideriv {α : σ → ℝ} (hα : α ≠ 0) (f : MvPolynomial σ ℝ) :
    dirDeriv α (dirAntideriv α f) = f := by
  let A : ℕ → MvPolynomial σ ℝ := fun m ↦
    ((-1 : ℝ) ^ m / (m.factorial : ℝ)) • (dotLinearForm (dualVec α) ^ m * (dirDeriv α)^[m] f)
  have hterm : ∀ m : ℕ,
      dirDeriv α (((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) •
        (dotLinearForm (dualVec α) ^ (m + 1) * (dirDeriv α)^[m] f)) = A m - A (m + 1) := fun m ↦ by
    rw [map_smul, dirDeriv_mul, dirDeriv_pow, dirDeriv_dotLinearForm, sum_mul_dualVec hα,
      map_one, mul_one, ← Function.iterate_succ_apply' (dirDeriv α) m f, smul_add, sub_eq_add_neg]
    congr 1
    · simp only [A, smul_mul_assoc, smul_smul, Nat.factorial_succ, Nat.cast_mul]
      congr 1; field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)]
    · rw [← neg_smul]; congr 1; simp only [pow_succ]; ring
  rw [dirAntideriv_def, map_sum]; simp_rw [hterm]
  rw [Finset.sum_range_sub' A (f.totalDegree + 1)]
  have hAtop : A (f.totalDegree + 1) = 0 := by
    simp only [A, iterate_dirDeriv_eq_zero_of_totalDegree_lt α (Nat.lt_succ_self _),
      mul_zero, smul_zero]
  rw [hAtop, sub_zero]; simp [A]

/-- **Oddness in direction**: `dirAntideriv (-α) f = -dirAntideriv α f`. -/
theorem dirAntideriv_neg (α : σ → ℝ) (f : MvPolynomial σ ℝ) :
    dirAntideriv (-α) f = -dirAntideriv α f := by
  rw [dirAntideriv_def, dirAntideriv_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hiter : (dirDeriv (-α))^[m] f = (-1 : ℝ) ^ m • (dirDeriv α)^[m] f := by
    rw [← neg_one_smul ℝ α, iterate_dirDeriv_smul_vec]
  rw [dualVec_neg, dotLinearForm_neg, ← neg_one_smul ℝ (dotLinearForm (dualVec α)), smul_pow,
    hiter, smul_mul_smul_comm, smul_smul, ← neg_smul]
  congr 1
  have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m = -1 := by
    rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
  rw [hsign]; ring

theorem totalDegree_dirAntideriv_le (α : σ → ℝ) (f : MvPolynomial σ ℝ) :
    (dirAntideriv α f).totalDegree ≤ f.totalDegree + 1 := by
  rw [dirAntideriv_def]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  have hmlt : m ≤ f.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  refine (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans ?_)
  have h1 : (dotLinearForm (dualVec α) ^ (m + 1)).totalDegree ≤ m + 1 :=
    (totalDegree_pow _ _).trans (by
      simpa using Nat.mul_le_mul_left (m + 1)
        (isHomogeneous_dotLinearForm (dualVec α)).totalDegree_le)
  have h2 := totalDegree_iterate_dirDeriv_le α m f; omega

/-- **Exact degree shift**: for `α ≠ 0` and `f ≠ 0`,
`(dirAntideriv α f).totalDegree = f.totalDegree + 1`. -/
theorem totalDegree_dirAntideriv_of_ne_zero {α : σ → ℝ} (hα : α ≠ 0) {f : MvPolynomial σ ℝ}
    (hf : f ≠ 0) : (dirAntideriv α f).totalDegree = f.totalDegree + 1 := by
  refine le_antisymm (totalDegree_dirAntideriv_le α f) ?_
  by_cases hdeg0 : f.totalDegree = 0
  · have hfC : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc : f.coeff 0 ≠ 0 := fun h ↦ hf (by rw [hfC, h, map_zero])
    have hdual : dualVec α ≠ 0 := fun hz ↦ by have := sum_mul_dualVec hα; simp [hz] at this
    rw [dirAntideriv_eq_sum_of_le α (show f.totalDegree ≤ 0 by omega), Finset.range_one,
      Finset.sum_singleton]
    have hsimp : ((-1 : ℝ) ^ 0 / ((0 + 1).factorial : ℝ)) •
        (dotLinearForm (dualVec α) ^ (0 + 1) * (dirDeriv α)^[0] f) =
        dotLinearForm (f.coeff 0 • dualVec α) := by
      simp only [pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_smul, pow_one,
        Function.iterate_zero, id_eq, dotLinearForm_smul, smul_eq_C_mul]
      conv_lhs => rw [hfC]
      rw [mul_comm]
    rw [hsimp, totalDegree_dotLinearForm (smul_ne_zero hc hdual), hdeg0]
  · have hstep : f.totalDegree ≤ (dirAntideriv α f).totalDegree - 1 := by
      calc f.totalDegree = (dirDeriv α (dirAntideriv α f)).totalDegree := by
            rw [dirDeriv_dirAntideriv hα f]
        _ ≤ (dirAntideriv α f).totalDegree - 1 := totalDegree_dirDeriv_le α _
    omega

theorem dotLinearForm_dvd_dirAntideriv (α : σ → ℝ) (f : MvPolynomial σ ℝ) :
    dotLinearForm α ∣ dirAntideriv α f := by
  rw [dirAntideriv_def]; refine Finset.dvd_sum fun m _ ↦ ?_
  rw [pow_succ', dualVec_def, dotLinearForm_smul, smul_eq_C_mul, smul_eq_C_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right dvd_rfl _) _) _) _

/-- **Integral representation of `dirAntideriv`**:
`eval x (dirAntideriv α f) = ∫ t in 0..⟨α°, x⟩, eval (x - t • α) f`. -/
theorem eval_dirAntideriv (α : σ → ℝ) (f : MvPolynomial σ ℝ) (x : σ → ℝ) :
    eval x (dirAntideriv α f) =
      ∫ t in (0 : ℝ)..(∑ i : σ, dualVec α i * x i), eval (x - t • α) f := by
  have hexpand : ∀ t : ℝ, eval (x - t • α) f = ∑ m ∈ Finset.range (f.totalDegree + 1),
      (((-1 : ℝ) ^ m / (m.factorial : ℝ)) * eval x ((dirDeriv α)^[m] f)) * t ^ m := fun t ↦ by
    have hsub : x - t • α = x + (-t) • α := by rw [neg_smul, sub_eq_add_neg]
    rw [hsub, ← eval_taylor, taylor_eq_sum_iterate_dirDeriv ((-t) • α) le_rfl, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [iterate_dirDeriv_smul_vec, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_mul, eval_C,
        eval_C, neg_pow]; ring
  simp_rw [hexpand]
  have hcont : ∀ (n : ℕ) (c : ℕ → ℝ), Continuous fun t : ℝ ↦ ∑ m ∈ Finset.range n, c m * t ^ m := by
    intro n c; induction n with
    | zero => simpa using continuous_const
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]; exact ih.add (continuous_const.mul (continuous_pow k))
  have hint_sum : ∀ (n : ℕ) (c : ℕ → ℝ) (u : ℝ),
      (∫ t in (0 : ℝ)..u, ∑ m ∈ Finset.range n, c m * t ^ m) =
        ∑ m ∈ Finset.range n, c m * ∫ t in (0 : ℝ)..u, t ^ m := fun n c u ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      have h2 : IntervalIntegrable (fun t : ℝ ↦ c k * t ^ k) MeasureTheory.volume 0 u :=
        (continuous_const.mul (continuous_pow k)).intervalIntegrable 0 u
      rw [intervalIntegral.integral_add ((hcont k c).intervalIntegrable 0 u) h2, ih,
        intervalIntegral.integral_const_mul]
  rw [hint_sum, dirAntideriv_def, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, smul_eq_C_mul, map_mul, eval_C,
    map_mul, map_pow, eval_dotLinearForm, Nat.factorial_succ, Nat.cast_mul]
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm, hf_ne]; push_cast; ring

private lemma iterate_dirDeriv_linearSubst [DecidableEq σ] {M : Matrix σ σ ℝ} (hM : Mᵀ * M = 1)
    (α : σ → ℝ) (m : ℕ) (f : MvPolynomial σ ℝ) :
    linearSubst M ((dirDeriv α)^[m] f) = (dirDeriv (Mᵀ *ᵥ α))^[m] (linearSubst M f) := by
  induction m with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      linearSubst_dirDeriv_of_transpose_mul_eq_one hM, ih]

theorem linearSubst_dirAntideriv_of_transpose_mul_eq_one [DecidableEq σ] {M : Matrix σ σ ℝ}
    (hM : Mᵀ * M = 1) (α : σ → ℝ) (f : MvPolynomial σ ℝ) :
    linearSubst M (dirAntideriv α f) = dirAntideriv (Mᵀ *ᵥ α) (linearSubst M f) := by
  rw [dirAntideriv_def, dirAntideriv_eq_sum_of_le (Mᵀ *ᵥ α) (totalDegree_linearSubst_le M f),
    map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, map_mul, map_pow, linearSubst_dotLinearForm, ← dualVec_transpose_mulVec hM,
    iterate_dirDeriv_linearSubst hM]

/-- Iterated composition of directional antiderivatives `I_{α₁} ∘ ⋯ ∘ I_{α_l}` along `L`. -/
noncomputable def compDirAntideriv : List (σ → ℝ) → (MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ)
  | [] => LinearMap.id
  | α :: L => (dirAntideriv α).comp (compDirAntideriv L)

@[simp, grind =] theorem compDirAntideriv_nil :
    compDirAntideriv ([] : List (σ → ℝ)) = LinearMap.id := rfl

@[simp, grind =] theorem compDirAntideriv_cons (α : σ → ℝ) (L : List (σ → ℝ))
    (f : MvPolynomial σ ℝ) : compDirAntideriv (α :: L) f = dirAntideriv α (compDirAntideriv L f) :=
  rfl

theorem totalDegree_compDirAntideriv_le (L : List (σ → ℝ)) (f : MvPolynomial σ ℝ) :
    (compDirAntideriv L f).totalDegree ≤ f.totalDegree + L.length := by
  induction L with
  | nil => simp
  | cons α L ih =>
    rw [compDirAntideriv_cons, List.length_cons]
    have := totalDegree_dirAntideriv_le α (compDirAntideriv L f); omega

theorem diffOp_prod_compDirAntideriv {L : List (σ → ℝ)} (hL : ∀ α ∈ L, α ≠ 0)
    (f : MvPolynomial σ ℝ) : diffOp (L.map dotLinearForm).prod (compDirAntideriv L f) = f := by
  induction L with
  | nil => simp
  | cons α L ih =>
    rw [List.map_cons, List.prod_cons, mul_comm, diffOp_mul, mul_apply_eq_comp, ← dirDeriv_def,
      compDirAntideriv_cons, dirDeriv_dirAntideriv (hL α List.mem_cons_self)]
    exact ih (fun β hβ ↦ hL β (List.mem_cons_of_mem α hβ))

/-- Projected discriminant adjoint operator `P_ε ∘ I_{α₁} ∘ ⋯ ∘ I_{α_l}`. -/
noncomputable def discAdjoint {W : Type*} [Group W] [Fintype W] [DecidableEq σ]
    (ρ : W →* Matrix σ σ ℝ) (ε : W →* ℤˣ) (L : List (σ → ℝ)) :
    MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ :=
  (isotypicProj ρ ε).comp (compDirAntideriv L)

theorem discAdjoint_apply {W : Type*} [Group W] [Fintype W] [DecidableEq σ]
    (ρ : W →* Matrix σ σ ℝ) (ε : W →* ℤˣ) (L : List (σ → ℝ)) (f : MvPolynomial σ ℝ) :
    discAdjoint ρ ε L f = isotypicProj ρ ε (compDirAntideriv L f) := rfl

theorem discAdjoint_mem {W : Type*} [Group W] [Fintype W] [DecidableEq σ]
    (ρ : W →* Matrix σ σ ℝ) (ε : W →* ℤˣ) (L : List (σ → ℝ)) (f : MvPolynomial σ ℝ) :
    discAdjoint ρ ε L f ∈ isotypicSubmodule ρ ε := isotypicProj_mem ρ ε _

theorem totalDegree_discAdjoint_le {W : Type*} [Group W] [Fintype W] [DecidableEq σ]
    (ρ : W →* Matrix σ σ ℝ) (ε : W →* ℤˣ) (L : List (σ → ℝ)) (f : MvPolynomial σ ℝ) :
    (discAdjoint ρ ε L f).totalDegree ≤ f.totalDegree + L.length :=
  (totalDegree_isotypicProj_le ρ ε _).trans (totalDegree_compDirAntideriv_le L f)

theorem diffOp_rootDiscriminant_expTrunc (Φpos : Finset (σ → ℝ)) (a : σ → ℝ) (k : ℕ) :
    diffOp (rootDiscriminant Φpos) (expTrunc a (k + Φpos.card)) =
      eval a (rootDiscriminant Φpos) • expTrunc a k := by
  classical induction Φpos using Finset.induction_on with
  | empty => simp
  | insert α s hα ih =>
    rw [rootDiscriminant_def, Finset.prod_insert hα, ← rootDiscriminant_def,
      Finset.card_insert_of_notMem hα, ← add_assoc, mul_comm (dotLinearForm α), diffOp_mul,
      mul_apply_eq_comp, ← dirDeriv_def, dirDeriv_expTrunc_succ, map_smul, ih, smul_smul,
      map_mul, eval_dotLinearForm, mul_comm]

private lemma list_prod_dotLinearForm_eq_rootDiscriminant {L : List (σ → ℝ)}
    {Φpos : Finset (σ → ℝ)} (hNodup : L.Nodup) (hSet : L.toFinset = Φpos) :
    (L.map dotLinearForm).prod = rootDiscriminant Φpos := by
  classical rw [rootDiscriminant_def, ← hSet, ← List.prod_toFinset _ hNodup]

section DiscAdjointTheorems
variable {W : Type*} [Group W] [Fintype W] [DecidableEq σ]
variable {ρ : W →* Matrix σ σ ℝ} {ε : W →* ℤˣ} {Φpos : Finset (σ → ℝ)} {L L₁ L₂ : List (σ → ℝ)}

/-- **Main factorization theorem (right inverse)**: `diffOp Δ (discAdjoint ρ ε L f) = f` on
`isotypicSubmodule ρ 1`. -/
theorem diffOp_rootDiscriminant_discAdjoint (hρ : ∀ w : W, (ρ w)ᵀ * ρ w = 1)
    (hΦ₀ : ∀ α ∈ Φpos, α ≠ 0) (hNodup : L.Nodup) (hSet : L.toFinset = Φpos)
    (hΔ : rootDiscriminant Φpos ∈ isotypicSubmodule ρ ε)
    {f : MvPolynomial σ ℝ} (hf : f ∈ isotypicSubmodule ρ 1) :
    diffOp (rootDiscriminant Φpos) (discAdjoint ρ ε L f) = f := by
  have hL₀ : ∀ α ∈ L, α ≠ 0 := fun α hα ↦ hΦ₀ α (hSet ▸ List.mem_toFinset.mpr hα)
  have hprod := list_prod_dotLinearForm_eq_rootDiscriminant hNodup hSet
  rw [discAdjoint_apply, isotypicProj_apply, map_smul, map_sum]
  have hterm : ∀ w : W, diffOp (rootDiscriminant Φpos)
      (((ε w : ℤ) : ℝ) • linearSubst (ρ w⁻¹) (compDirAntideriv L f)) = f := fun w ↦ by
    have hconj := congrArg (((ε w : ℤ) : ℝ) • ·)
      (linearSubst_diffOp_rootDiscriminant hρ hΔ w (compDirAntideriv L f))
    simp only [smul_smul, intUnit_cast_mul_self, one_smul] at hconj
    rw [map_smul, ← hconj, ← hprod, diffOp_prod_compDirAntideriv hL₀ f, smul_smul,
      intUnit_cast_mul_self, one_smul]; simpa using hf w
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

/-- **Main factorization theorem (Fischer adjoint identity)**:
`⟨Δ * p, discAdjoint ρ ε L q⟩_F = ⟨p, q⟩_F` for `q ∈ isotypicSubmodule ρ 1`. -/
theorem fischerInner_rootDiscriminant_mul_discAdjoint (hρ : ∀ w : W, (ρ w)ᵀ * ρ w = 1)
    (hΦ₀ : ∀ α ∈ Φpos, α ≠ 0) (hNodup : L.Nodup) (hSet : L.toFinset = Φpos)
    (hΔ : rootDiscriminant Φpos ∈ isotypicSubmodule ρ ε) (p : MvPolynomial σ ℝ)
    {q : MvPolynomial σ ℝ} (hq : q ∈ isotypicSubmodule ρ 1) :
    fischerInner (rootDiscriminant Φpos * p) (discAdjoint ρ ε L q) = fischerInner p q := by
  rw [fischerInner_mul_left_real, diffOp_rootDiscriminant_discAdjoint hρ hΦ₀ hNodup hSet hΔ hq]

/-- **Main factorization theorem (left inverse)**:
`discAdjoint ρ ε L (diffOp Δ r) = r` for `r ∈ isotypicSubmodule ρ ε`. -/
theorem discAdjoint_diffOp_rootDiscriminant (hρ : ∀ w : W, (ρ w)ᵀ * ρ w = 1)
    (hΦ₀ : ∀ α ∈ Φpos, α ≠ 0) (hΦ_indep : ∀ α ∈ Φpos, ∀ β ∈ Φpos, α ≠ β → ∀ c : ℝ, β ≠ c • α)
    (hNodup : L.Nodup) (hSet : L.toFinset = Φpos)
    (hΔ : rootDiscriminant Φpos ∈ isotypicSubmodule ρ ε)
    (hrefl : ∀ α ∈ Φpos, ∃ w : W, ρ w = reflectMatrix α ∧ ε w = -1)
    {r : MvPolynomial σ ℝ} (hr : r ∈ isotypicSubmodule ρ ε) :
    discAdjoint ρ ε L (diffOp (rootDiscriminant Φpos) r) = r :=
  comp_diffOp_rootDiscriminant_eq_id hρ hΦ₀ hΦ_indep hΔ hrefl (fun _ _ ↦ discAdjoint_mem ρ ε L _)
    (fun p _ _ hq ↦ fischerInner_rootDiscriminant_mul_discAdjoint hρ hΦ₀ hNodup hSet hΔ p hq) hr

/-- **Ordering independence of `discAdjoint`** on `isotypicSubmodule ρ 1`. -/
theorem discAdjoint_eq_of_toFinset_eq (hρ : ∀ w : W, (ρ w)ᵀ * ρ w = 1)
    (hΦ₀ : ∀ α ∈ Φpos, α ≠ 0) (hΦ_indep : ∀ α ∈ Φpos, ∀ β ∈ Φpos, α ≠ β → ∀ c : ℝ, β ≠ c • α)
    (hNodup₁ : L₁.Nodup) (hSet₁ : L₁.toFinset = Φpos)
    (hNodup₂ : L₂.Nodup) (hSet₂ : L₂.toFinset = Φpos)
    (hΔ : rootDiscriminant Φpos ∈ isotypicSubmodule ρ ε)
    (hrefl : ∀ α ∈ Φpos, ∃ w : W, ρ w = reflectMatrix α ∧ ε w = -1)
    {f : MvPolynomial σ ℝ} (hf : f ∈ isotypicSubmodule ρ 1) :
    discAdjoint ρ ε L₁ f = discAdjoint ρ ε L₂ f := by
  have h1 := discAdjoint_diffOp_rootDiscriminant hρ hΦ₀ hΦ_indep hNodup₁ hSet₁ hΔ hrefl
    (discAdjoint_mem ρ ε L₂ f)
  rwa [diffOp_rootDiscriminant_discAdjoint hρ hΦ₀ hNodup₂ hSet₂ hΔ hf] at h1

/-- **Evaluation of `discAdjoint` on `1`**: `discAdjoint ρ ε L 1 = ⟨Δ, Δ⟩_F⁻¹ • Δ`. -/
theorem discAdjoint_one (hρ : ∀ w : W, (ρ w)ᵀ * ρ w = 1)
    (hΦ₀ : ∀ α ∈ Φpos, α ≠ 0) (hΦ_indep : ∀ α ∈ Φpos, ∀ β ∈ Φpos, α ≠ β → ∀ c : ℝ, β ≠ c • α)
    (hNodup : L.Nodup) (hSet : L.toFinset = Φpos)
    (hΔ : rootDiscriminant Φpos ∈ isotypicSubmodule ρ ε)
    (hrefl : ∀ α ∈ Φpos, ∃ w : W, ρ w = reflectMatrix α ∧ ε w = -1) :
    discAdjoint ρ ε L 1 =
      (fischerInner (rootDiscriminant Φpos) (rootDiscriminant Φpos))⁻¹ • rootDiscriminant Φpos := by
  have h1_sym : (1 : MvPolynomial σ ℝ) ∈ isotypicSubmodule ρ 1 := fun _ ↦ by simp
  set g₀ := (fischerInner (rootDiscriminant Φpos) (rootDiscriminant Φpos))⁻¹ • rootDiscriminant Φpos
  obtain ⟨u, ⟨_, hu_eq⟩, _⟩ := existsUnique_rootDiscriminant_mul hΦ₀ hΦ_indep hΔ hrefl
    (Submodule.sub_mem _ (discAdjoint_mem ρ ε L 1) (Submodule.smul_mem _ _ hΔ))
  exact sub_eq_zero.mp (fischerInner_self_eq_zero_iff.mp (by
    conv_lhs => arg 1; rw [hu_eq]
    rw [fischerInner_sub_right,
      fischerInner_rootDiscriminant_mul_discAdjoint hρ hΦ₀ hNodup hSet hΔ u h1_sym,
      fischerInner_rootDiscriminant_mul_inv_self hΦ₀ u, sub_self]))

theorem diffOp_rootDiscriminant_isotypicProj_expTrunc (hρ : ∀ w : W, (ρ w)ᵀ * ρ w = 1)
    (hΔ : rootDiscriminant Φpos ∈ isotypicSubmodule ρ ε) (a : σ → ℝ) (k : ℕ) :
    diffOp (rootDiscriminant Φpos) (isotypicProj ρ ε (expTrunc a (k + Φpos.card))) =
      eval a (rootDiscriminant Φpos) • isotypicProj ρ 1 (expTrunc a k) := by
  rw [isotypicProj_apply, isotypicProj_apply, map_smul, map_sum, smul_comm]; congr 1
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hconj := congrArg (((ε w : ℤ) : ℝ) • ·)
    (linearSubst_diffOp_rootDiscriminant hρ hΔ w (expTrunc a (k + Φpos.card)))
  simp only [smul_smul, intUnit_cast_mul_self, one_smul] at hconj
  rw [map_smul, ← hconj, diffOp_rootDiscriminant_expTrunc, map_smul, smul_smul,
    intUnit_cast_mul_self, one_smul]; simp

/-- **Characterization of `discAdjoint` on projected truncated exponentials**. -/
theorem discAdjoint_isotypicProj_expTrunc (hρ : ∀ w : W, (ρ w)ᵀ * ρ w = 1)
    (hΦ₀ : ∀ α ∈ Φpos, α ≠ 0) (hΦ_indep : ∀ α ∈ Φpos, ∀ β ∈ Φpos, α ≠ β → ∀ c : ℝ, β ≠ c • α)
    (hNodup : L.Nodup) (hSet : L.toFinset = Φpos)
    (hΔ : rootDiscriminant Φpos ∈ isotypicSubmodule ρ ε)
    (hrefl : ∀ α ∈ Φpos, ∃ w : W, ρ w = reflectMatrix α ∧ ε w = -1)
    {a : σ → ℝ} (ha : eval a (rootDiscriminant Φpos) ≠ 0) (k : ℕ) :
    discAdjoint ρ ε L (isotypicProj ρ 1 (expTrunc a k)) =
      (eval a (rootDiscriminant Φpos))⁻¹ • isotypicProj ρ ε (expTrunc a (k + Φpos.card)) := by
  have h1 := congrArg (discAdjoint ρ ε L)
    (diffOp_rootDiscriminant_isotypicProj_expTrunc hρ hΔ a k)
  rw [discAdjoint_diffOp_rootDiscriminant hρ hΦ₀ hΦ_indep hNodup hSet hΔ hrefl
    (isotypicProj_mem ρ ε _), map_smul] at h1
  have h2 := congrArg ((eval a (rootDiscriminant Φpos))⁻¹ • ·) h1.symm
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2

end DiscAdjointTheorems

/-- **Rank-one specialization**: for the sign action `ρ u = (u : ℝ) • 1` of `ℤˣ`, a single direction
`α`, and any even polynomial `f`, `discAdjoint ρ id [α] f = dirAntideriv α f`. -/
theorem discAdjoint_sign_singleton [DecidableEq σ] (α : σ → ℝ) {f : MvPolynomial σ ℝ}
    (hf : linearSubst (-1 : Matrix σ σ ℝ) f = f) :
    discAdjoint
        ({ toFun := fun u : ℤˣ ↦ ((u : ℤ) : ℝ) • (1 : Matrix σ σ ℝ)
           map_one' := by simp
           map_mul' := fun u v ↦ by simp [smul_smul, mul_comm] } : ℤˣ →* Matrix σ σ ℝ)
        (MonoidHom.id ℤˣ) [α] f = dirAntideriv α f := by
  rw [discAdjoint_apply, compDirAntideriv_cons, compDirAntideriv_nil, LinearMap.id_apply,
    isotypicProj_apply]
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by ext u; simp [Int.units_eq_one_or]
  rw [huniv, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1), show Fintype.card ℤˣ = 2 by decide]
  have hneg_eq : linearSubst (-1 : Matrix σ σ ℝ) (dirAntideriv α f) = -dirAntideriv α f := by
    rw [linearSubst_dirAntideriv_of_transpose_mul_eq_one (by simp), hf,
      show ((-1 : Matrix σ σ ℝ))ᵀ *ᵥ α = -α by simp [neg_mulVec], dirAntideriv_neg]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.id_apply, inv_one, Units.val_one,
    Int.cast_one, one_smul, linearSubst_one, AlgHom.id_apply, inv_neg, Units.val_neg,
    Int.cast_neg, neg_smul, hneg_eq, neg_neg]
  rw [← two_smul ℝ (dirAntideriv α f), smul_smul]; norm_num

end DirectionalAntiderivative

/-! ### 6. Non-Vacuity and Hypothesis-Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Positive and negative non-vacuity and sharpness witnesses on `Fin 2 → ℝ` with root
`α = ![1, -1]`. -/
theorem exists_fischerDiscriminant_witness_finTwo :
    let α : Fin 2 → ℝ := ![1, -1]
    dirAntideriv α (1 : MvPolynomial (Fin 2) ℝ) = ((2 : ℝ)⁻¹) • (X 0 - X 1) ∧
    dirDeriv α (dirAntideriv α (X 0 : MvPolynomial (Fin 2) ℝ)) = X 0 ∧
    rootDiscriminant ({α} : Finset (Fin 2 → ℝ)) ∣ (X 0 ^ 2 - X 1 ^ 2) ∧
    ¬ rootDiscriminant ({α} : Finset (Fin 2 → ℝ)) ∣ (1 : MvPolynomial (Fin 2) ℝ) ∧
    (dirAntideriv (0 : Fin 2 → ℝ) (X 0 : MvPolynomial (Fin 2) ℝ)).totalDegree ≠
      (X 0 : MvPolynomial (Fin 2) ℝ).totalDegree + 1 ∧
    (dirAntideriv α (0 : MvPolynomial (Fin 2) ℝ)).totalDegree ≠
      (0 : MvPolynomial (Fin 2) ℝ).totalDegree + 1 := by
  intro α
  have hα : α ≠ 0 := fun h ↦ by have := congrFun h 0; simp [α] at this
  have hdot : dotLinearForm α = X 0 - X 1 := by
    simp [dotLinearForm_def, Fin.sum_univ_two, α, sub_eq_add_neg]
  have hnorm : ∑ i : Fin 2, α i * α i = 2 := by simp [Fin.sum_univ_two, α]; norm_num
  have hI1 : dirAntideriv α (1 : MvPolynomial (Fin 2) ℝ) = ((2 : ℝ)⁻¹) • (X 0 - X 1) := by
    rw [dirAntideriv_eq_sum_of_le α (show (1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 0 by simp),
      Finset.range_one, Finset.sum_singleton]
    simp [dualVec_def, hnorm, dotLinearForm_smul, hdot]
  have hdvd : rootDiscriminant ({α} : Finset (Fin 2 → ℝ)) ∣ (X 0 ^ 2 - X 1 ^ 2) := by
    rw [rootDiscriminant_singleton, hdot]; exact ⟨X 0 + X 1, by ring⟩
  have hndvd : ¬ rootDiscriminant ({α} : Finset (Fin 2 → ℝ)) ∣ (1 : MvPolynomial (Fin 2) ℝ) := by
    rw [rootDiscriminant_singleton, hdot]
    rintro ⟨q, hq⟩; have h0 := congrArg (eval (fun _ : Fin 2 ↦ (0 : ℝ))) hq; simp at h0
  refine ⟨hI1, dirDeriv_dirAntideriv hα (X 0), hdvd, hndvd, ?_, ?_⟩
  · rw [dirAntideriv_zero_vec, totalDegree_zero, totalDegree_X]; decide
  · rw [map_zero, totalDegree_zero]; decide

end Witnesses

end MvPolynomial
