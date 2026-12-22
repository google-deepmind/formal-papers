/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.Matrix.Hermitian.Signature.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Dispersion Theory and 1-Shock Lopatinski Determinants for Symmetric Hyperbolic Systems

Dispersion theory, Hersh's root-counting lemma, exponential decay of bounded half-space modes,
and 1-shock Lopatinski determinants for $A_0 \partial_t U + A_1 \partial_{x_1} U + B U = 0$.

## References

* Yuri Trakhinin, *On weak stability of shock waves in 2D compressible elastodynamics*,
  arXiv:2102.08916 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
namespace SymmetricHyperbolic

open Complex Filter Matrix Polynomial Topology
open scoped ComplexOrder Matrix

section DispersionPoly
variable {m : ℕ} (A₀ A₁ B : Matrix (Fin m) (Fin m) ℂ)
/-- Dispersion matrix $\eta A_0 + \lambda A_1 + i B$. -/
def dispersionMatrix (η : ℝ) (lam : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  (η : ℂ) • A₀ + lam • A₁ + Complex.I • B

theorem dispersionMatrix_def (η : ℝ) (lam : ℂ) : dispersionMatrix A₀ A₁ B η lam =
    (η : ℂ) • A₀ + lam • A₁ + Complex.I • B := by simp only [dispersionMatrix]

@[simp, grind =] theorem dispersionMatrix_apply (η : ℝ) (lam : ℂ) (i j : Fin m) :
    dispersionMatrix A₀ A₁ B η lam i j = (η : ℂ) * A₀ i j + lam * A₁ i j + Complex.I * B i j := by
  simp [dispersionMatrix]

/-- Transpose symmetry of `dispersionMatrix` when $A_0, A_1, B$ are symmetric. -/
theorem dispersionMatrix_isSymm {m : ℕ} {A₀ A₁ B : Matrix (Fin m) (Fin m) ℂ} (hA₀ : A₀.IsSymm)
    (hA₁ : A₁.IsSymm) (hB : B.IsSymm) (η : ℝ) (lam : ℂ) :
    (dispersionMatrix A₀ A₁ B η lam).IsSymm := by
  rw [dispersionMatrix_def, Matrix.IsSymm]; simp [hA₀.eq, hA₁.eq, hB.eq]

/-- Half-space ODE system matrix $\mathfrak{A}(\eta) = -A_1^{-1}(\eta A_0 + i B)$. -/
def halfSpaceSystemMatrix (η : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  -A₁⁻¹ * ((η : ℂ) • A₀ + Complex.I • B)

theorem halfSpaceSystemMatrix_def (η : ℝ) : halfSpaceSystemMatrix A₀ A₁ B η =
    -A₁⁻¹ * ((η : ℂ) • A₀ + Complex.I • B) := by simp only [halfSpaceSystemMatrix]

/-- Dispersion polynomial $P_\eta(\lambda) = \det(\lambda I - \mathfrak{A}(\eta))$. -/
def dispersionPoly (η : ℝ) : Polynomial ℂ := (halfSpaceSystemMatrix A₀ A₁ B η).charpoly

theorem dispersionPoly_def (η : ℝ) :
    dispersionPoly A₀ A₁ B η = (halfSpaceSystemMatrix A₀ A₁ B η).charpoly := by
  simp only [dispersionPoly]

/-- `dispersionPoly A₀ A₁ B η` is monic. -/
theorem dispersionPoly_monic (η : ℝ) : (dispersionPoly A₀ A₁ B η).Monic :=
  dispersionPoly_def A₀ A₁ B η ▸ charpoly_monic _

/-- `dispersionPoly A₀ A₁ B η` has degree $m$. -/
theorem dispersionPoly_natDegree (η : ℝ) : (dispersionPoly A₀ A₁ B η).natDegree = m := by
  rw [dispersionPoly_def, charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- Over $\mathbb{C}$, `dispersionPoly A₀ A₁ B η` has $m$ roots counted with multiplicity. -/
theorem dispersionPoly_roots_card (η : ℝ) : (dispersionPoly A₀ A₁ B η).roots.card = m := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, dispersionPoly_natDegree]

/-- Factorization $M(\eta, \lambda) = A_1(\lambda I - \mathfrak{A}(\eta))$. -/
theorem dispersionMatrix_eq_mul_sub (hA₁ : IsUnit A₁.det) (η : ℝ) (lam : ℂ) :
    dispersionMatrix A₀ A₁ B η lam =
      A₁ * (scalar (Fin m) lam - halfSpaceSystemMatrix A₀ A₁ B η) := by
  rw [dispersionMatrix_def, halfSpaceSystemMatrix_def, Matrix.neg_mul, Matrix.mul_sub,
    Matrix.mul_neg, sub_neg_eq_add, ← mul_assoc, mul_nonsing_inv _ hA₁, one_mul,
    show A₁ * scalar (Fin m) lam = lam • A₁ by ext i j; simp [scalar_apply, mul_comm]]; abel

/-- Determinant identity $\det M(\eta, \lambda) = \det(A_1)\, P_\eta(\lambda)$. -/
theorem dispersionMatrix_det_eq_mul_eval (hA₁ : IsUnit A₁.det) (η : ℝ) (lam : ℂ) :
    (dispersionMatrix A₀ A₁ B η lam).det = A₁.det * (dispersionPoly A₀ A₁ B η).eval lam := by
  rw [dispersionMatrix_eq_mul_sub A₀ A₁ B hA₁ η lam, det_mul, dispersionPoly_def, eval_charpoly]

/-- Characterization of $\det M(\eta, \lambda) = 0$ as a root of `dispersionPoly`. -/
theorem dispersionMatrix_det_eq_zero_iff (hA₁ : IsUnit A₁.det) (η : ℝ) (lam : ℂ) :
    (dispersionMatrix A₀ A₁ B η lam).det = 0 ↔ (dispersionPoly A₀ A₁ B η).IsRoot lam := by
  rw [dispersionMatrix_det_eq_mul_eval A₀ A₁ B hA₁ η lam, mul_eq_zero,
    or_iff_right hA₁.ne_zero, IsRoot]

/-- Characterization of $\det M(\eta, \lambda) = 0$ via `(dispersionPoly ...).roots`. -/
theorem dispersionMatrix_det_eq_zero_iff_mem_roots (hA₁ : IsUnit A₁.det) (η : ℝ) (lam : ℂ) :
    (dispersionMatrix A₀ A₁ B η lam).det = 0 ↔ lam ∈ (dispersionPoly A₀ A₁ B η).roots := by
  rw [dispersionMatrix_det_eq_zero_iff A₀ A₁ B hA₁ η lam,
    mem_roots (dispersionPoly_monic A₀ A₁ B η).ne_zero]
end DispersionPoly

section OneShockSignature
variable {m : ℕ}
/-- **1-shock signature condition**: $A_1$ is invertible Hermitian with signature $m - 2$. -/
def IsOneShockSignature (A₁ : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ hA₁ : A₁.IsHermitian, IsUnit A₁.det ∧ hA₁.signature = (m : ℤ) - 2

theorem isOneShockSignature_iff (A₁ : Matrix (Fin m) (Fin m) ℂ) : IsOneShockSignature A₁ ↔
    ∃ hA₁ : A₁.IsHermitian, IsUnit A₁.det ∧ hA₁.signature = (m : ℤ) - 2 := by
  simp only [IsOneShockSignature]

theorem isOneShockSignature_iff_of_isHermitian {A₁ : Matrix (Fin m) (Fin m) ℂ}
    (hA₁ : A₁.IsHermitian) :
    IsOneShockSignature A₁ ↔ IsUnit A₁.det ∧ hA₁.signature = (m : ℤ) - 2 := by
  rw [isOneShockSignature_iff]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hA₁, h⟩⟩

theorem IsOneShockSignature.isHermitian {A₁ : Matrix (Fin m) (Fin m) ℂ}
    (h : IsOneShockSignature A₁) : A₁.IsHermitian := (isOneShockSignature_iff A₁).mp h |>.1

theorem IsOneShockSignature.isUnit_det {A₁ : Matrix (Fin m) (Fin m) ℂ}
    (h : IsOneShockSignature A₁) : IsUnit A₁.det := (isOneShockSignature_iff A₁).mp h |>.2.1

theorem IsOneShockSignature.signature_eq {A₁ : Matrix (Fin m) (Fin m) ℂ}
    (h : IsOneShockSignature A₁) : h.isHermitian.signature = (m : ℤ) - 2 :=
  (isOneShockSignature_iff A₁).mp h |>.2.2

/-- Congruence invariance of `IsOneShockSignature` under $A_1 \mapsto P A_1 P^{\mathrm{H}}$. -/
theorem IsOneShockSignature.congr {A₁ P : Matrix (Fin m) (Fin m) ℂ} (hP : IsUnit P.det)
    (h : IsOneShockSignature A₁) : IsOneShockSignature (P * A₁ * Pᴴ) :=
  (isOneShockSignature_iff_of_isHermitian (isHermitian_mul_mul_conjTranspose P h.isHermitian)).mpr
    ⟨by simpa [det_mul, det_conjTranspose] using (hP.mul h.isUnit_det).mul hP.star,
     by rw [IsHermitian.signature_congr hP h.isHermitian, h.signature_eq]⟩

/-- `IsOneShockSignature A₁` yields a unique negative eigenvalue index, all others positive. -/
theorem IsOneShockSignature.exists_unique_neg_eigenvalue {A₁ : Matrix (Fin m) (Fin m) ℂ}
    (h : IsOneShockSignature A₁) : ∃! i₀ : Fin m, h.isHermitian.eigenvalues i₀ < 0 ∧
      ∀ i : Fin m, i ≠ i₀ → 0 < h.isHermitian.eigenvalues i := by
  have hA₁ := h.isHermitian; let N := Finset.univ.filter fun i : Fin m ↦ hA₁.eigenvalues i < 0
  have hne (i : Fin m) : hA₁.eigenvalues i ≠ 0 := fun hi ↦ h.isUnit_det.ne_zero <| by
    rw [hA₁.det_eq_prod_eigenvalues, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
  have hsig : hA₁.signature = (m : ℤ) - 2 * (N.card : ℤ) := by
    rw [hA₁.signature_def]; simp_rw [fun i ↦ show (if 0 < hA₁.eigenvalues i then (1 : ℤ) else
        if hA₁.eigenvalues i < 0 then -1 else 0) = 1 - (if hA₁.eigenvalues i < 0 then (2 : ℤ)
          else 0) from by rcases lt_or_gt_of_ne (hne i) with hi | hi <;> simp [hi, not_lt_of_gt]]
    simp [N, Finset.sum_sub_distrib, Finset.sum_ite]; ring
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (by have hs := h.signature_eq; omega : N.card = 1)
  have hmem (i : Fin m) : hA₁.eigenvalues i < 0 ↔ i = i₀ := by
    rw [← Finset.mem_singleton, ← hi₀, Finset.mem_filter]; simp
  exact ⟨i₀, ⟨(hmem i₀).mpr rfl, fun i hi ↦ lt_of_le_of_ne (not_lt.mp ((hmem i).not.mpr hi))
    (hne i).symm⟩, fun j ⟨hj, _⟩ ↦ (hmem j).mp hj⟩
end OneShockSignature

section Hersh
variable {m : ℕ}
private lemma im_star_dotProduct_mulVec_eq_zero {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (v : Fin m → ℂ) : (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
  have hs : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
    conv_lhs => rw [star_dotProduct, star_star, star_mulVec, ← dotProduct_mulVec, hM.eq]
  have him := congrArg Complex.im hs; simp only [Complex.star_def, conj_im] at him; linarith

/-- **Hersh's Lemma (imaginary axis nonvanishing):** `dispersionMatrix` is nonsingular on
$\mathrm{Re}\,\lambda = 0$. -/
theorem dispersionMatrix_det_ne_zero_of_re_eq_zero {A₀ A₁ B : Matrix (Fin m) (Fin m) ℂ}
    (hA₀ : A₀.PosDef) (hA₁ : A₁.IsHermitian) (hB : B.IsHermitian) {η : ℝ} (hη : 0 < η)
    {lam : ℂ} (hre : lam.re = 0) : (dispersionMatrix A₀ A₁ B η lam).det ≠ 0 := by
  intro hdet; obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have h1 : (star v ⬝ᵥ (dispersionMatrix A₀ A₁ B η lam *ᵥ v)).re = 0 := by simp [hv0]
  simp only [dispersionMatrix_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, hre, zero_mul, sub_zero,
    im_star_dotProduct_mulVec_eq_zero hA₀.1 v, im_star_dotProduct_mulVec_eq_zero hA₁ v,
    im_star_dotProduct_mulVec_eq_zero hB v] at h1
  nlinarith [show 0 < (star v ⬝ᵥ (A₀ *ᵥ v)).re from by simpa using hA₀.re_dotProduct_pos hv]

/-- Every root of `dispersionPoly A₀ A₁ B η` has nonzero real part under Hersh's hypotheses. -/
theorem hersh_root_re_ne_zero {A₀ A₁ B : Matrix (Fin m) (Fin m) ℂ} (hA₀ : A₀.PosDef)
    (hA₁ : IsOneShockSignature A₁) (hB : B.IsHermitian) {η : ℝ} (hη : 0 < η) {z : ℂ}
    (hz : z ∈ (dispersionPoly A₀ A₁ B η).roots) : z.re ≠ 0 :=
  fun hre ↦ dispersionMatrix_det_ne_zero_of_re_eq_zero hA₀ hA₁.isHermitian hB hη hre
    ((dispersionMatrix_det_eq_zero_iff_mem_roots A₀ A₁ B hA₁.isUnit_det η z).mpr hz)

private lemma exists_posDef_factor {A₀ : Matrix (Fin m) (Fin m) ℂ} (hA₀ : A₀.PosDef) :
    ∃ S : Matrix (Fin m) (Fin m) ℂ, IsUnit S.det ∧ S * Sᴴ = A₀ := by
  let U := (hA₀.1.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  let D := diagonal fun i ↦ (Real.sqrt (hA₀.1.eigenvalues i) : ℂ)
  refine ⟨U * D, by rw [det_mul, det_diagonal]; exact ((isUnit_iff_isUnit_det U).mp
    (Unitary.isUnit_coe (U := hA₀.1.eigenvectorUnitary))).mul (IsUnit.mk0 _
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hA₀.eigenvalues_pos i)).ne')), ?_⟩
  have hDD : D * Dᴴ = diagonal (RCLike.ofReal ∘ hA₀.1.eigenvalues) := by
    ext i j; by_cases h : i = j <;>
      simp [D, h, ← ofReal_mul, Real.mul_self_sqrt (hA₀.eigenvalues_pos _).le]
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc D Dᴴ Uᴴ, hDD, ← mul_assoc]
  simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hA₀.1.spectral_theorem.symm

private lemma hersh_unstable_root_count_zero {A₀ A₁ : Matrix (Fin m) (Fin m) ℂ}
    (hA₀ : A₀.PosDef) (hA₁ : IsOneShockSignature A₁) {η : ℝ} (hη : 0 < η) :
    (dispersionPoly A₀ A₁ 0 η).roots.countP (fun z : ℂ ↦ 0 < z.re) = 1 := by
  obtain ⟨S, hSdet, hSS⟩ := exists_posDef_factor hA₀
  let H := S⁻¹ * A₁ * (S⁻¹)ᴴ; have hH := hA₁.congr (IsUnit.of_mul_eq_one S.det <| by
    rw [← det_mul, nonsing_inv_mul _ hSdet, det_one]); have hHh := hH.isHermitian
  have hH_inv : H⁻¹ = Sᴴ * A₁⁻¹ * S := inv_eq_right_inv <| by
    simp only [H, mul_assoc]
    rw [← mul_assoc (S⁻¹)ᴴ, ← conjTranspose_mul, mul_nonsing_inv _ hSdet, conjTranspose_one,
      one_mul, ← mul_assoc A₁, mul_nonsing_inv _ hA₁.isUnit_det, one_mul, nonsing_inv_mul _ hSdet]
  let V := (hHh.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ); let ev := hHh.eigenvalues
  have hev (i : Fin m) : ev i ≠ 0 := fun hi ↦ hH.isUnit_det.ne_zero <| by
    rw [hHh.det_eq_prod_eigenvalues, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ev, hi])]
  have hVV : Vᴴ * V = 1 := by change (star _) * V = 1; simp [V]
  have hVV' : V * Vᴴ = 1 := by change V * star _ = 1; simp [V]
  have hspec : H = V * (diagonal fun i ↦ (ev i : ℂ)) * Vᴴ := by
    simpa [V, ev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hHh.spectral_theorem
  have hinv : H⁻¹ = V * (diagonal fun i ↦ (ev i : ℂ)⁻¹) * Vᴴ := inv_eq_right_inv <| by
    rw [hspec]; simp only [mul_assoc]
    rw [← mul_assoc Vᴴ V, hVV, one_mul, ← mul_assoc (diagonal _),
      show (diagonal fun i ↦ (ev i : ℂ)) * (diagonal fun i ↦ (ev i : ℂ)⁻¹) = 1 by
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, hev], one_mul, hVV']
  have hpoly : dispersionPoly A₀ A₁ 0 η = ∏ i : Fin m, (X - C (-(η : ℂ) / (ev i : ℂ))) := by
    rw [dispersionPoly_def, show halfSpaceSystemMatrix A₀ A₁ 0 η = (-((η : ℂ) • A₁⁻¹) * S) * Sᴴ by
          rw [halfSpaceSystemMatrix_def, smul_zero, add_zero, ← hSS]; simp [mul_assoc],
      charpoly_mul_comm, show Sᴴ * (-((η : ℂ) • A₁⁻¹) * S) = -((η : ℂ) • H⁻¹) by
        rw [hH_inv]; simp [mul_assoc], hinv, ← neg_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
      neg_smul, show -((η : ℂ) • diagonal fun i ↦ (ev i : ℂ)⁻¹) =
        diagonal fun i ↦ -(η : ℂ) / (ev i : ℂ) by
          ext i j; by_cases h : i = j <;> simp [h, div_eq_mul_inv],
      charpoly_mul_comm, ← mul_assoc, hVV, one_mul, charpoly_diagonal]
  obtain ⟨i₀, hi₀, _⟩ := hH.exists_unique_neg_eigenvalue
  rw [hpoly, roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero _)]
  simp only [roots_X_sub_C, Multiset.bind_singleton, Multiset.countP_map, div_ofReal_re,
    Complex.neg_re, ofReal_re]
  change (Finset.univ.filter fun i ↦ 0 < -η / ev i).card = 1
  rw [Finset.card_eq_one]; exact ⟨i₀, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨by simpa using div_pos_of_neg_of_neg (neg_lt_zero.mpr hη) hi₀.1, fun i hi ↦ by_contra
      fun hn ↦ (div_neg_of_neg_of_pos (neg_lt_zero.mpr hη) (hi₀.2 i hn)).not_gt
        (by simpa using hi)⟩⟩

private lemma countP_eq_of_rel {α : Type*} {R : α → α → Prop} {s t : Multiset α}
    (hrel : s.Rel R t) {p : α → Prop} [DecidablePred p]
    (himp : ∀ a ∈ s, ∀ b ∈ t, R a b → (p a ↔ p b)) : s.countP p = t.countP p := by
  induction hrel with
  | zero => rfl
  | @cons a b _ _ hab _ ih => simp only [Multiset.countP_cons, ih fun x hx y hy ↦
      himp x (Multiset.mem_cons_of_mem hx) y (Multiset.mem_cons_of_mem hy),
      himp a (by simp) b (by simp) hab]

/-- **Hersh's Lemma (unstable root count):** `dispersionPoly` has $1$ root with
$\mathrm{Re}\,z > 0$. -/
theorem hersh_unstable_root_count {A₀ A₁ B : Matrix (Fin m) (Fin m) ℂ}
    (hA₀ : A₀.PosDef) (hA₁ : IsOneShockSignature A₁) (hB : B.IsHermitian) {η : ℝ} (hη : 0 < η) :
    (dispersionPoly A₀ A₁ B η).roots.countP (fun z : ℂ ↦ 0 < z.re) = 1 := by
  let F : ℝ → Polynomial ℂ := fun t ↦ dispersionPoly A₀ A₁ ((t : ℂ) • B) η
  let countPos : ℝ → ℕ := fun t ↦ (F t).roots.countP (fun z : ℂ ↦ 0 < z.re)
  have hMcont : Continuous (fun t : ℝ ↦ halfSpaceSystemMatrix A₀ A₁ ((t : ℂ) • B) η) :=
    continuous_matrix fun _ _ ↦ by
      simp only [halfSpaceSystemMatrix_def, Matrix.mul_apply, Matrix.neg_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      exact continuous_finsetSum _ fun _ _ ↦ continuous_const.mul <|
        continuous_const.add <| continuous_const.mul <| continuous_ofReal.mul continuous_const
  have hloc : IsLocallyConstant countPos := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro t₀
    have hnz : ∀ z ∈ (F t₀).roots, z.re ≠ 0 := fun z hz ↦ hersh_root_re_ne_zero hA₀ hA₁
      (by rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, conj_ofReal, hB.eq]) hη hz
    obtain ⟨ε, hε, hε_le⟩ : ∃ ε > 0, ∀ z ∈ (F t₀).roots, ε ≤ |z.re| := by
      rcases (F t₀).roots.toFinset.eq_empty_or_nonempty with he | hS
      · exact ⟨1, zero_lt_one, fun z hz ↦ absurd (Multiset.mem_toFinset.mpr hz) (he ▸ by simp)⟩
      · exact ⟨_, (Finset.lt_inf'_iff hS).mpr fun z hz ↦ abs_pos.mpr (hnz z (by simpa using hz)),
          fun z hz ↦ Finset.inf'_le _ (Multiset.mem_toFinset.mpr hz)⟩
    filter_upwards [eventually_rel_roots_norm_sub_lt (fun i _ ↦
      ((Matrix.continuous_charpoly_coeff (n := Fin m) (R := ℂ) i).comp hMcont :
        Continuous (fun t : ℝ ↦ (F t).coeff i)).continuousAt)
      (Filter.Eventually.of_forall fun t ↦ by
        rw [degree_eq_natDegree (charpoly_monic _).ne_zero, charpoly_natDegree_eq_dim,
          Fintype.card_fin]) hε] with t ht
    symm; refine countP_eq_of_rel ht fun z hz w _ hzw ↦ ?_
    have hle := hε_le z hz; have hd := abs_lt.mp (by
      simpa only [sub_re] using (abs_re_le_norm (z - w)).trans_lt hzw : |z.re - w.re| < ε)
    rcases lt_or_gt_of_ne (hnz z hz) with h | h
    · exact iff_of_false (not_lt.mpr h.le) (by linarith [abs_of_neg h])
    · exact iff_of_true h (by linarith [abs_of_pos h])
  rw [← show countPos 1 = (dispersionPoly A₀ A₁ B η).roots.countP (fun z : ℂ ↦ 0 < z.re) by
      simp [countPos, F],
    hloc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ 0)]
  simpa [countPos, F] using hersh_unstable_root_count_zero hA₀ hA₁ hη

/-- **Hersh's Lemma (stable root count):** `dispersionPoly` has $m - 1$ roots with
$\mathrm{Re}\,z < 0$. -/
theorem hersh_stable_root_count {A₀ A₁ B : Matrix (Fin m) (Fin m) ℂ}
    (hA₀ : A₀.PosDef) (hA₁ : IsOneShockSignature A₁) (hB : B.IsHermitian) {η : ℝ} (hη : 0 < η) :
    (dispersionPoly A₀ A₁ B η).roots.countP (fun z : ℂ ↦ z.re < 0) = m - 1 := by
  have hsplit := congrArg Multiset.card
    (Multiset.filter_add_not (fun z : ℂ ↦ 0 < z.re) (dispersionPoly A₀ A₁ B η).roots)
  have hcongr : (dispersionPoly A₀ A₁ B η).roots.countP (fun z : ℂ ↦ ¬ 0 < z.re) =
      (dispersionPoly A₀ A₁ B η).roots.countP (fun z : ℂ ↦ z.re < 0) :=
    Multiset.countP_congr rfl fun z hz ↦ propext ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h)
      (hersh_root_re_ne_zero hA₀ hA₁ hB hη hz), fun h ↦ not_lt.mpr h.le⟩
  simp only [Multiset.card_add, ← Multiset.countP_eq_card_filter,
    hersh_unstable_root_count hA₀ hA₁ hB hη, hcongr, dispersionPoly_roots_card] at hsplit; omega

/-- **Hersh's Lemma (unique unstable mode):** unique $\lambda \in \mathbb{C}$ with
$\mathrm{Re}\,\lambda > 0$ and $\det M(\eta, \lambda) = 0$. -/
theorem existsUnique_hersh_unstable_root {A₀ A₁ B : Matrix (Fin m) (Fin m) ℂ}
    (hA₀ : A₀.PosDef) (hA₁ : IsOneShockSignature A₁) (hB : B.IsHermitian) {η : ℝ} (hη : 0 < η) :
    ∃! lam : ℂ, 0 < lam.re ∧ (dispersionMatrix A₀ A₁ B η lam).det = 0 := by
  obtain ⟨lam, hlam⟩ := Multiset.card_eq_one.mp (by
    simpa [Multiset.countP_eq_card_filter] using hersh_unstable_root_count hA₀ hA₁ hB hη)
  have hmem (z : ℂ) : z ∈ (dispersionPoly A₀ A₁ B η).roots ↔
      (dispersionMatrix A₀ A₁ B η z).det = 0 :=
    (dispersionMatrix_det_eq_zero_iff_mem_roots A₀ A₁ B hA₁.isUnit_det η z).symm
  obtain ⟨hm, hr⟩ := Multiset.mem_filter.mp (hlam ▸ Multiset.mem_singleton_self lam)
  exact ⟨lam, ⟨hr, (hmem lam).mp hm⟩, fun z ⟨hz1, hz2⟩ ↦
    Multiset.mem_singleton.mp (hlam ▸ Multiset.mem_filter.mpr ⟨(hmem z).mpr hz2, hz1⟩)⟩
end Hersh

section Lopatinski
variable {m : ℕ}
/-- $U_0 \in \mathbb{C}^m$ is a **bounded half-space mode** for $\mathfrak{A}$ if
$U'(x_1) = \mathfrak{A} U(x_1)$ on $[0, \infty)$ with $U(0) = U_0$ admits a bounded solution. -/
def IsBoundedHalfSpaceMode (𝔄 : Matrix (Fin m) (Fin m) ℂ) (U₀ : Fin m → ℂ) : Prop :=
  ∃ U : ℝ → (Fin m → ℂ), (∀ x₁ : ℝ, 0 ≤ x₁ → HasDerivAt U (𝔄 *ᵥ U x₁) x₁) ∧
    U 0 = U₀ ∧ Bornology.IsBounded (Set.range (fun x₁ : ℝ ↦ U (max 0 x₁)))

theorem isBoundedHalfSpaceMode_iff (𝔄 : Matrix (Fin m) (Fin m) ℂ) (U₀ : Fin m → ℂ) :
    IsBoundedHalfSpaceMode 𝔄 U₀ ↔
      ∃ U : ℝ → (Fin m → ℂ), (∀ x₁ : ℝ, 0 ≤ x₁ → HasDerivAt U (𝔄 *ᵥ U x₁) x₁) ∧
        U 0 = U₀ ∧ Bornology.IsBounded (Set.range (fun x₁ : ℝ ↦ U (max 0 x₁))) := by
  simp only [IsBoundedHalfSpaceMode]

private lemma scalar_mulVec (c : ℂ) (v : Fin m → ℂ) : scalar (Fin m) c *ᵥ v = c • v := by
  ext i; simp [scalar_apply]

private lemma hasDerivAt_exp_smul_clm (T : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ))
    (v : Fin m → ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • T) v) (T (NormedSpace.exp (s • T) v)) s := by
  convert ((ContinuousLinearMap.apply ℂ (Fin m → ℂ) v).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' T s) <;> simp

private lemma hasDerivAt_complex_exp_real_mul (z : ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (z * (r : ℂ))) (z * Complex.exp (z * (s : ℂ))) s := by
  simpa only [exp_eq_exp_ℂ, real_smul, mul_comm] using hasDerivAt_exp_smul_const' z s

private lemma exp_decay_of_root_list (T : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) :
    ∀ L : List ℂ, (∀ μ ∈ L, μ.re < 0) → ∃ α > (0 : ℝ), ∀ v : Fin m → ℂ,
      (aeval T (L.map (fun μ ↦ X - C μ)).prod) v = 0 →
      ∃ C ≥ (0 : ℝ), ∀ x : ℝ, 0 ≤ x → ‖NormedSpace.exp (x • T) v‖ ≤ C * Real.exp (-α * x)
  | [], _ => ⟨1, zero_lt_one, fun v hv ↦ ⟨0, le_rfl, fun x _ ↦ by
      simp only [List.map_nil, List.prod_nil, map_one, one_apply_eq_self] at hv; simp [hv]⟩⟩
  | μ :: L', hL => by
    obtain ⟨α', hα'0, ih⟩ := exp_decay_of_root_list T L' fun z hz ↦ hL z (by simp [hz])
    let β := min (-μ.re) (α' / 2); let α := β / 2
    have hα0 : 0 < α := half_pos (lt_min (neg_pos.mpr (hL μ (by simp))) (half_pos hα'0))
    have hβ_le : β ≤ -μ.re ∧ β ≤ α' :=
      ⟨min_le_left _ _, (min_le_right _ _).trans (half_le_self hα'0.le)⟩
    refine ⟨α, hα0, fun v hv ↦ ?_⟩
    let w := (T - μ • 1) v; let u (s : ℝ) := NormedSpace.exp (s • T) v
    let y (s : ℝ) := Complex.exp (-μ * (s : ℂ)) • u s
    obtain ⟨C', hC'0, hCw⟩ := ih w <| by
      rwa [List.map_cons, List.prod_cons, mul_comm (X - C μ), aeval_mul,
        show aeval T (X - C μ) = T - μ • 1 by simp [Algebra.smul_def]] at hv
    refine ⟨‖v‖ + C' / α, by positivity, fun x hx ↦ ?_⟩
    have hy_deriv (s : ℝ) :
        HasDerivAt y (Complex.exp (-μ * (s : ℂ)) • NormedSpace.exp (s • T) w) s := by
      have hcomm : T (u s) - μ • u s = NormedSpace.exp (s • T) w := by
        simpa [u, w, mul_apply_eq_comp] using congrArg (· v)
          (((Commute.refl T).smul_right s).exp_right.sub_left
            (Commute.smul_left (Commute.one_left _) μ)).eq
      convert (hasDerivAt_complex_exp_real_mul (-μ) s).smul
        (hasDerivAt_exp_smul_clm T v s) using 1
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hcomm, Pi.sub_apply]; ring
    let M := C' * Real.exp ((-μ.re - β) * x)
    have hbound : ∀ s ∈ Set.Ico (0 : ℝ) x,
        ‖Complex.exp (-μ * (s : ℂ)) • NormedSpace.exp (s • T) w‖ ≤ M := fun s hs ↦ by
      rw [norm_smul, Complex.norm_exp, show (-μ * (s : ℂ)).re = -μ.re * s by simp]
      refine (mul_le_mul_of_nonneg_left (hCw s hs.1) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [hs.1, hs.2.le, hβ_le.1, hβ_le.2])) hC'0
    have hyx : ‖y x‖ ≤ ‖v‖ + M * x := by
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (C := M)
        (fun s _ ↦ (hy_deriv s).hasDerivWithinAt) hbound x (Set.right_mem_Icc.mpr hx)
      have h1 := norm_add_le (y x - y 0) (y 0)
      simp only [y, ofReal_zero, mul_zero, Complex.exp_zero, u, zero_smul, NormedSpace.exp_zero,
        one_apply_eq_self, one_smul, sub_add_cancel] at hmvt h1; linarith
    have hexp_mu : Real.exp (μ.re * x) ≤ Real.exp (-α * x) :=
      Real.exp_le_exp.mpr (by dsimp [α] at hα0 ⊢; nlinarith [hβ_le.1, hα0, hx])
    have hx_exp : x * Real.exp (-α * x) ≤ 1 / α := by
      have h1 : α * x ≤ Real.exp (α * x) := by linarith [Real.add_one_le_exp (α * x)]
      rw [show -α * x = -(α * x) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) hα0]; nlinarith
    have hprod : Real.exp (μ.re * x) * Real.exp ((-μ.re - β) * x) =
        Real.exp (-α * x) * Real.exp (-α * x) := by
      rw [← Real.exp_add, ← Real.exp_add,
        show μ.re * x + (-μ.re - β) * x = -α * x + -α * x by dsimp [α]; ring]
    change ‖u x‖ ≤ _; rw [show u x = Complex.exp (μ * (x : ℂ)) • y x by
      simp [y, smul_smul, ← Complex.exp_add], norm_smul, Complex.norm_exp,
      show (μ * (x : ℂ)).re = μ.re * x by simp]
    calc Real.exp (μ.re * x) * ‖y x‖ ≤ Real.exp (μ.re * x) * (‖v‖ + M * x) := by gcongr
      _ = Real.exp (μ.re * x) * ‖v‖ + C' * (x * Real.exp (-α * x)) * Real.exp (-α * x) := by
          dsimp [M]; linear_combination x * C' * hprod
      _ ≤ (‖v‖ + C' / α) * Real.exp (-α * x) := by
          have : C' * (x * Real.exp (-α * x)) ≤ C' / α :=
            (mul_le_mul_of_nonneg_left hx_exp hC'0).trans_eq (by ring)
          nlinarith [Real.exp_pos (-α * x), norm_nonneg v, hexp_mu]

private lemma vecMul_halfSpaceSystemMatrix_eq {A₀ A₁ B : Matrix (Fin m) (Fin m) ℂ}
    (hA₁ : IsUnit A₁.det) {η : ℝ} {lamPlus : ℂ} {X : Fin m → ℂ}
    (hXmul : vecMul X (dispersionMatrix A₀ A₁ B η lamPlus) = 0) :
    vecMul (vecMul X A₁) (halfSpaceSystemMatrix A₀ A₁ B η) = lamPlus • vecMul X A₁ := by
  have h1 : vecMul (vecMul X A₁) (scalar (Fin m) lamPlus - halfSpaceSystemMatrix A₀ A₁ B η) =
      0 := by rw [vecMul_vecMul, ← dispersionMatrix_eq_mul_sub A₀ A₁ B hA₁ η lamPlus, hXmul]
  rwa [vecMul_sub, show vecMul (vecMul X A₁) (scalar (Fin m) lamPlus) = lamPlus • vecMul X A₁ by
    ext j; simp [vecMul, scalar_apply, mul_comm], sub_eq_zero, eq_comm] at h1

private lemma dispersionMatrix_det_sub_eq_zero {A₀ A₁ B : Matrix (Fin m) (Fin m) ℂ}
    (hA₁ : IsUnit A₁.det) {η : ℝ} {lamPlus : ℂ}
    (hdet : (dispersionMatrix A₀ A₁ B η lamPlus).det = 0) :
    (scalar (Fin m) lamPlus - halfSpaceSystemMatrix A₀ A₁ B η).det = 0 := by
  rw [dispersionMatrix_det_eq_mul_eval A₀ A₁ B hA₁ η lamPlus, dispersionPoly_def,
    eval_charpoly] at hdet; exact (mul_eq_zero.mp hdet).resolve_left hA₁.ne_zero

private lemma simple_root_ker_range_info (𝔄 : Matrix (Fin m) (Fin m) ℂ) {lamPlus : ℂ}
    (hdet : (scalar (Fin m) lamPlus - 𝔄).det = 0)
    (hsimple : (derivative 𝔄.charpoly).eval lamPlus ≠ 0) :
    ∃ q : Polynomial ℂ, 𝔄.charpoly = (X - C lamPlus) * q ∧ q.eval lamPlus ≠ 0 ∧
      Module.finrank ℂ (LinearMap.ker (𝔄.mulVecLin - lamPlus • LinearMap.id)) = 1 ∧
      Disjoint (LinearMap.ker (𝔄.mulVecLin - lamPlus • LinearMap.id))
        (LinearMap.range (𝔄.mulVecLin - lamPlus • LinearMap.id)) ∧
      ∀ u, aeval 𝔄.mulVecLin q u ∈ LinearMap.ker (𝔄.mulVecLin - lamPlus • LinearMap.id) := by
  obtain ⟨q, hPq⟩ := dvd_iff_isRoot.mpr (by rw [IsRoot, eval_charpoly, hdet] :
    𝔄.charpoly.IsRoot lamPlus)
  have hq_eval : q.eval lamPlus ≠ 0 := by
    rwa [← (by conv_lhs => rw [hPq, derivative_mul]; simp :
      𝔄.charpoly.derivative.eval lamPlus = q.eval lamPlus)]
  let T : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) := 𝔄.mulVecLin - lamPlus • LinearMap.id
  have hT : T = aeval 𝔄.mulVecLin (X - C lamPlus) := by ext u; simp [T, Algebra.smul_def]
  have hann (u : Fin m → ℂ) : aeval 𝔄.mulVecLin q u ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker, hT, ← mul_apply_eq_comp, ← aeval_mul, ← hPq, ← charpoly_mulVecLin,
      LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
  have hmult1 : 𝔄.charpoly.rootMultiplicity lamPlus = 1 := by
    rw [hPq, rootMultiplicity_mul (hPq ▸ (charpoly_monic 𝔄).ne_zero),
      rootMultiplicity_eq_zero hq_eval, add_zero, rootMultiplicity_X_sub_C]; simp
  have hker_le : Module.finrank ℂ (LinearMap.ker T) ≤ 1 := by
    have h1 := LinearMap.finrank_eigenspace_le 𝔄.mulVecLin lamPlus
    rwa [Module.End.eigenspace_def, charpoly_mulVecLin, hmult1] at h1
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker T) := by
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    exact Module.finrank_pos_iff.mpr ⟨⟨⟨v, by
      simpa [T, sub_mulVec, scalar_mulVec, sub_eq_zero, eq_comm] using hv0⟩,
      0, fun he ↦ hv (congrArg Subtype.val he)⟩⟩
  have hdisj : Disjoint (LinearMap.ker T) (LinearMap.range T) := by
    rw [Submodule.disjoint_def]; rintro _ hwker ⟨z, rfl⟩; rw [LinearMap.mem_ker] at hwker
    obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr (by simp : (q - C (q.eval lamPlus)).IsRoot lamPlus)
    have h1 : (aeval 𝔄.mulVecLin q) (T z) = q.eval lamPlus • T z := by
      conv_lhs => rw [show q = C (q.eval lamPlus) + s * (X - C lamPlus) by linear_combination hs]
      rw [map_add, LinearMap.add_apply, aeval_mul, mul_apply_eq_comp, ← hT, hwker, map_zero,
        add_zero, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
    have h2 : (aeval 𝔄.mulVecLin q) (T z) = 0 := by
      rw [hT, ← mul_apply_eq_comp, ← aeval_mul, mul_comm q (X - C lamPlus), ← hPq,
        ← charpoly_mulVecLin, LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
    exact (smul_eq_zero.mp (h1.symm.trans h2)).resolve_left hq_eval
  exact ⟨q, hPq, hq_eval, le_antisymm hker_le hker_pos, hdisj, hann⟩

private lemma dotProduct_aeval_eq (𝔄 : Matrix (Fin m) (Fin m) ℂ) (Y : Fin m → ℂ)
    {lam : ℂ} (hY : vecMul Y 𝔄 = lam • Y) (r : Polynomial ℂ) (u : Fin m → ℂ) :
    Y ⬝ᵥ (aeval 𝔄.mulVecLin r u) = r.eval lam * (Y ⬝ᵥ u) := by
  revert u; induction r using Polynomial.induction_on with
  | C a => intro u; simp [Algebra.algebraMap_eq_smul_one, dotProduct_smul, smul_eq_mul]
  | add _ _ ih₁ ih₂ => intro u; simp [ih₁ u, ih₂ u, add_mul]
  | monomial _ _ ih =>
    intro u; rw [pow_succ, ← mul_assoc, aeval_mul, mul_apply_eq_comp, aeval_X, ih, mulVecLin_apply,
      dotProduct_mulVec, hY, smul_dotProduct, smul_eq_mul]; simp [mul_assoc]

/-- **1-Shock Bounded Half-Space Mode Characterization:** at a simple unstable root $\lambda^+$
with left nullvector $X \neq 0$, $U_0$ gives a bounded mode iff $(A_1 U_0) \cdot X = 0$. -/
theorem oneShock_isBoundedHalfSpaceMode_iff {A₀ A₁ B : Matrix (Fin m) (Fin m) ℂ}
    (hA₀ : A₀.PosDef) (hA₁ : IsOneShockSignature A₁) (hB : B.IsHermitian) {η : ℝ} (hη : 0 < η)
    {lamPlus : ℂ} (hre : 0 < lamPlus.re)
    (hdet : (dispersionMatrix A₀ A₁ B η lamPlus).det = 0)
    (hsimple : (derivative (dispersionPoly A₀ A₁ B η)).eval lamPlus ≠ 0)
    {X : Fin m → ℂ} (hX : X ≠ 0)
    (hXmul : vecMul X (dispersionMatrix A₀ A₁ B η lamPlus) = 0) (U₀ : Fin m → ℂ) :
    IsBoundedHalfSpaceMode (halfSpaceSystemMatrix A₀ A₁ B η) U₀ ↔
      dotProduct (A₁ *ᵥ U₀) X = 0 := by
  let 𝔄 := halfSpaceSystemMatrix A₀ A₁ B η; let Y := vecMul X A₁
  have hY : Y ≠ 0 := fun hY0 ↦ hX <| by
    simpa [Y, vecMul_vecMul, mul_nonsing_inv _ hA₁.isUnit_det] using congrArg (vecMul · A₁⁻¹) hY0
  have hY𝔄 : vecMul Y 𝔄 = lamPlus • Y := vecMul_halfSpaceSystemMatrix_eq hA₁.isUnit_det hXmul
  have hdot_eq (v : Fin m → ℂ) : dotProduct (A₁ *ᵥ v) X = Y ⬝ᵥ v :=
    (dotProduct_comm _ _).trans (dotProduct_mulVec X A₁ v)
  let Ylin : (Fin m → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := (Y ⬝ᵥ ·), map_add' := dotProduct_add Y,
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  let Yclm := (Ylin.restrictScalars ℝ).toContinuousLinearMap
  constructor
  · rintro ⟨U, hUderiv, hU0, hUbdd⟩; let φ : ℝ → ℂ := fun x₁ ↦ dotProduct (A₁ *ᵥ U x₁) X
    have hφ_eq (x₁ : ℝ) (hx₁ : 0 ≤ x₁) : φ x₁ = Complex.exp (lamPlus * (x₁ : ℂ)) * φ 0 := by
      let ψ : ℝ → ℂ := fun x ↦ Complex.exp (-lamPlus * (x : ℂ)) * φ x
      have hψd : ∀ t ∈ Set.Icc (0 : ℝ) x₁, HasDerivWithinAt ψ 0 (Set.Icc 0 x₁) t := fun t ht ↦ by
        have hφd : HasDerivAt φ (lamPlus * φ t) t := by
          convert Yclm.hasFDerivAt.comp_hasDerivAt t (hUderiv t ht.1) using 1
          · ext x; simp [φ, hdot_eq, Yclm, Ylin]
          · change lamPlus * φ t = Y ⬝ᵥ (𝔄 *ᵥ U t)
            rw [dotProduct_mulVec, hY𝔄, smul_dotProduct, smul_eq_mul, ← hdot_eq]
        exact ((by ring : (-lamPlus * Complex.exp (-lamPlus * (t : ℂ))) * φ t +
          Complex.exp (-lamPlus * (t : ℂ)) * (lamPlus * φ t) = 0) ▸
            (hasDerivAt_complex_exp_real_mul (-lamPlus) t).mul hφd).hasDerivWithinAt
      have hψ0 : ψ x₁ = ψ 0 := sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
        simpa using norm_image_sub_le_of_norm_deriv_le_segment' (C := 0) hψd
          (fun _ _ ↦ by simp) x₁ (Set.right_mem_Icc.mpr hx₁)
      simpa [ψ, ← mul_assoc, ← Complex.exp_add] using
        congrArg (Complex.exp (lamPlus * (x₁ : ℂ)) * ·) hψ0
    obtain ⟨R, hR⟩ := hUbdd.exists_norm_le; let M := ‖Yclm‖ * max R 0
    by_contra hnz; have hn0 : 0 < ‖φ 0‖ := norm_pos_iff.mpr (by simpa [φ, hU0] using hnz)
    let x₁ := (M + 1) / (lamPlus.re * ‖φ 0‖)
    have hx₁0 : 0 ≤ x₁ := div_nonneg (by positivity) (mul_pos hre hn0).le
    have hUx : ‖U x₁‖ ≤ max R 0 := by
      simpa [max_eq_right hx₁0] using (hR (U (max 0 x₁)) ⟨x₁, rfl⟩).trans (le_max_left R 0)
    have hM : Real.exp (lamPlus.re * x₁) * ‖φ 0‖ ≤ M := by
      have h1 : ‖φ x₁‖ ≤ M := (show φ x₁ = Yclm (U x₁) by simp [φ, hdot_eq, Yclm, Ylin]) ▸
        (Yclm.le_opNorm (U x₁)).trans (mul_le_mul_of_nonneg_left hUx (norm_nonneg _))
      simpa [hφ_eq x₁ hx₁0, norm_mul, Complex.norm_exp] using h1
    have h1 : lamPlus.re * x₁ * ‖φ 0‖ = M + 1 := by dsimp [x₁]; field_simp [hre.ne', hn0.ne']
    nlinarith [Real.add_one_le_exp (lamPlus.re * x₁)]
  · intro hdot
    obtain ⟨q, hPq, _, hker_eq, hdisj, hann⟩ := simple_root_ker_range_info 𝔄
      (dispersionMatrix_det_sub_eq_zero hA₁.isUnit_det hdet) hsimple
    let T : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) := 𝔄.mulVecLin - lamPlus • LinearMap.id
    have hran_le : LinearMap.range T ≤ LinearMap.ker Ylin := by
      rintro _ ⟨z, rfl⟩; simp [LinearMap.mem_ker, Ylin, T, dotProduct_sub, dotProduct_smul,
        dotProduct_mulVec, hY𝔄, smul_dotProduct]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, Y j₀ ≠ 0 := by_contra fun h ↦ hY (funext (by simpa using h))
    have hkerY := LinearMap.finrank_range_add_finrank_ker Ylin
    rw [LinearMap.range_eq_top.mpr fun c ↦ ⟨(c / Y j₀) • Pi.single j₀ 1,
      by simp [Ylin, dotProduct_single, hj₀]⟩, finrank_top, Module.finrank_fin_fun,
      Module.finrank_self] at hkerY
    have hran := LinearMap.finrank_range_add_finrank_ker T
    rw [hker_eq, Module.finrank_fin_fun] at hran; have hm1 : 1 ≤ m := Fin.pos j₀
    have hq_ann : (aeval 𝔄.mulVecLin q) U₀ = 0 := Submodule.disjoint_def.mp hdisj _ (hann U₀) (by
      rw [Submodule.eq_of_le_of_finrank_eq hran_le (by omega), LinearMap.mem_ker]
      change Y ⬝ᵥ (aeval 𝔄.mulVecLin q U₀) = 0
      rw [dotProduct_aeval_eq 𝔄 Y hY𝔄 q U₀, ← hdot_eq U₀, hdot, mul_zero])
    have hq_roots : ∀ μ ∈ q.roots, μ.re < 0 := fun μ hμ ↦ by
      have hP : (dispersionPoly A₀ A₁ B η).roots = lamPlus ::ₘ q.roots := by
        rw [dispersionPoly_def, hPq, roots_mul (hPq ▸ (charpoly_monic 𝔄).ne_zero),
          roots_X_sub_C]; simp
      have hc := congrArg (Multiset.countP (fun z : ℂ ↦ 0 < z.re)) hP
      rw [hersh_unstable_root_count hA₀ hA₁ hB hη, Multiset.countP_cons,
        ite_eq_left_iff.mpr fun h ↦ absurd hre h] at hc
      have hc0 : q.roots.countP (fun z : ℂ ↦ 0 < z.re) = 0 := by omega
      exact lt_of_le_of_ne (not_lt.mp (Multiset.countP_eq_zero.mp hc0 μ hμ))
        (hersh_root_re_ne_zero hA₀ hA₁ hB hη (hP ▸ Multiset.mem_cons_of_mem hμ))
    obtain ⟨L, hL⟩ := Quotient.exists_rep q.roots
    have hq_prod : q = (L.map (fun μ ↦ Polynomial.X - C μ)).prod := by
      rw [(IsAlgClosed.splits q).eq_prod_roots_of_monic
        ((monic_X_sub_C lamPlus).of_mul_monic_left (hPq ▸ charpoly_monic 𝔄)), ← hL]
      simp [Multiset.map_coe, Multiset.prod_coe]
    let Tclm := Module.End.toContinuousLinearMap (Fin m → ℂ) 𝔄.mulVecLin
    obtain ⟨α, hα, hdec⟩ :=
      exp_decay_of_root_list Tclm L fun μ hμ ↦ hq_roots μ (hL ▸ Multiset.mem_coe.mpr hμ)
    obtain ⟨C, hC0, hCbdd⟩ := hdec U₀ (by rw [← hq_prod, aeval_algHom_apply]; exact hq_ann)
    refine ⟨fun x₁ ↦ NormedSpace.exp (x₁ • Tclm) U₀,
      fun x₁ _ ↦ hasDerivAt_exp_smul_clm Tclm U₀ x₁, by simp,
      isBounded_iff_forall_norm_le.mpr ⟨C, fun _ ⟨x, hx⟩ ↦ by
        subst hx
        exact (hCbdd (max 0 x) (le_max_left 0 x)).trans <| mul_le_of_le_one_right hC0
          (Real.exp_le_one_iff.mpr (by nlinarith [hα.le, le_max_left 0 x]))⟩⟩

section LopatinskiDefs
variable (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (row₀ : Fin (m + 1) → ℂ)
/-- The **Lopatinski matrix** obtained by replacing row `0` of $M$ with `row₀`. -/
def lopatinskiMatrix : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j ↦ if i = 0 then row₀ j else M i j

theorem lopatinskiMatrix_def : lopatinskiMatrix M row₀ =
    Matrix.of fun i j ↦ if i = 0 then row₀ j else M i j := by simp only [lopatinskiMatrix]

@[simp] theorem lopatinskiMatrix_apply_zero (j : Fin (m + 1)) :
    lopatinskiMatrix M row₀ 0 j = row₀ j := by simp [lopatinskiMatrix]

@[simp] theorem lopatinskiMatrix_apply_succ (i : Fin m) (j : Fin (m + 1)) :
    lopatinskiMatrix M row₀ i.succ j = M i.succ j := by simp [lopatinskiMatrix, Fin.succ_ne_zero]
end LopatinskiDefs

/-- General rank-1 kernel characterization of `(lopatinskiMatrix M row₀).det ≠ 0`. -/
theorem lopatinskiMatrix_det_ne_zero_iff (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hker : Module.finrank ℂ (LinearMap.ker M.mulVecLin) = 1)
    {L R : Fin (m + 1) → ℂ} (hLmul : vecMul L M = 0) (hL0 : L 0 ≠ 0)
    (hR : R ≠ 0) (hRmul : M *ᵥ R = 0) (row₀ : Fin (m + 1) → ℂ) :
    (lopatinskiMatrix M row₀).det ≠ 0 ↔ dotProduct row₀ R ≠ 0 := by
  have hspan : Submodule.span ℂ {R} = LinearMap.ker M.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hRmul)
      (by rw [finrank_span_singleton hR, hker])
  have hmv (v : Fin (m + 1) → ℂ) :
      (lopatinskiMatrix M row₀) *ᵥ v = 0 ↔ dotProduct row₀ v = 0 ∧ M *ᵥ v = 0 := by
    refine ⟨fun hv ↦ ⟨by simpa [mulVec, dotProduct] using congrFun hv 0, funext <| Fin.cases
      (?_) fun j ↦ by simpa [mulVec, dotProduct] using congrFun hv j.succ⟩,
      fun ⟨h0, hM⟩ ↦ funext <| Fin.cases (by simpa [mulVec, dotProduct] using h0)
        fun j ↦ by simpa [mulVec, dotProduct] using congrFun hM j.succ⟩
    have hdot : (vecMul L M) ⬝ᵥ v = 0 := by rw [hLmul, zero_dotProduct]
    rw [← dotProduct_mulVec, dotProduct, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ ↦ by
      rw [show (M *ᵥ v) j.succ = 0 by simpa [mulVec, dotProduct] using congrFun hv j.succ,
        mul_zero], add_zero] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left hL0
  rw [not_iff_not, ← exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨v, hv, hvm⟩ ↦ ?_, fun hd ↦ ⟨R, hR, (hmv R).mpr ⟨hd, hRmul⟩⟩⟩
  obtain ⟨h0, hM⟩ := (hmv v).mp hvm
  have hvker : v ∈ LinearMap.ker M.mulVecLin := hM
  rw [← hspan, Submodule.mem_span_singleton] at hvker
  obtain ⟨c, rfl⟩ := hvker
  rw [dotProduct_smul, smul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left fun hc0 ↦ hv (by simp [hc0])

private lemma dispersionMatrix_finrank_ker_eq_one {A₀ A₁ B : Matrix (Fin m) (Fin m) ℂ}
    (hA₁ : IsUnit A₁.det) {η : ℝ} {lamPlus : ℂ}
    (hdet : (dispersionMatrix A₀ A₁ B η lamPlus).det = 0)
    (hsimple : (derivative (dispersionPoly A₀ A₁ B η)).eval lamPlus ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (dispersionMatrix A₀ A₁ B η lamPlus).mulVecLin) = 1 := by
  let 𝔄 := halfSpaceSystemMatrix A₀ A₁ B η
  obtain ⟨_, _, _, hker, _⟩ := simple_root_ker_range_info 𝔄
    (dispersionMatrix_det_sub_eq_zero hA₁ hdet) hsimple
  have hmul (u : Fin m → ℂ) : A₁ *ᵥ u = 0 ↔ u = 0 :=
    ⟨fun hu ↦ by simpa [mulVec_mulVec, nonsing_inv_mul _ hA₁] using congrArg (A₁⁻¹ *ᵥ ·) hu,
     fun hu ↦ by rw [hu, mulVec_zero]⟩
  rwa [show LinearMap.ker (dispersionMatrix A₀ A₁ B η lamPlus).mulVecLin =
      LinearMap.ker (𝔄.mulVecLin - lamPlus • LinearMap.id) by
    ext v; simp only [LinearMap.mem_ker, mulVecLin_apply,
      dispersionMatrix_eq_mul_sub A₀ A₁ B hA₁ η lamPlus, ← mulVec_mulVec, hmul, sub_mulVec,
      scalar_mulVec, LinearMap.sub_apply, mulVecLin_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero, eq_comm]; rfl]

private lemma dotProduct_mulVec_ne_zero_iff (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    {B_bdy : Matrix (Fin m) (Fin (m + 1)) ℂ} {U₀ X : Fin (m + 1) → ℂ} (hU₀ : U₀ ≠ 0)
    (hBbdy : ∀ v : Fin (m + 1) → ℂ, B_bdy *ᵥ v = 0 ↔ ∃ c : ℂ, v = c • U₀) :
    dotProduct (A₁ *ᵥ U₀) X ≠ 0 ↔
      ∀ v : Fin (m + 1) → ℂ, B_bdy *ᵥ v = 0 → dotProduct (A₁ *ᵥ v) X = 0 → v = 0 := by
  refine ⟨fun hne v hvB hvdot ↦ ?_, fun hfor hz ↦ hU₀ (hfor U₀ ((hBbdy U₀).mpr ⟨1, by simp⟩) hz)⟩
  obtain ⟨c, rfl⟩ := (hBbdy v).mp hvB; rw [mulVec_smul, smul_dotProduct, smul_eq_mul] at hvdot
  simp [(mul_eq_zero.mp hvdot).resolve_right hne]

/-- **1-Shock Lopatinski Determinant (symmetric case):** $\det \mathfrak{L}(M, A_1 U_0) \neq 0$
iff no nonzero $v \in \ker B_{\mathrm{bdy}}$ satisfies $(A_1 v) \cdot X = 0$. -/
theorem oneShock_lopatinskiDet_ne_zero_iff {A₀ A₁ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hA₁ : IsUnit A₁.det) {η : ℝ} {lamPlus : ℂ}
    (hdet : (dispersionMatrix A₀ A₁ B η lamPlus).det = 0)
    (hsimple : (derivative (dispersionPoly A₀ A₁ B η)).eval lamPlus ≠ 0)
    (hMsymm : (dispersionMatrix A₀ A₁ B η lamPlus).IsSymm) {X : Fin (m + 1) → ℂ} (hX : X ≠ 0)
    (hXmul : vecMul X (dispersionMatrix A₀ A₁ B η lamPlus) = 0) (hX0 : X 0 ≠ 0)
    {B_bdy : Matrix (Fin m) (Fin (m + 1)) ℂ} {U₀ : Fin (m + 1) → ℂ} (hU₀ : U₀ ≠ 0)
    (hBbdy : ∀ v : Fin (m + 1) → ℂ, B_bdy *ᵥ v = 0 ↔ ∃ c : ℂ, v = c • U₀) :
    (lopatinskiMatrix (dispersionMatrix A₀ A₁ B η lamPlus) (A₁ *ᵥ U₀)).det ≠ 0 ↔
      ∀ v : Fin (m + 1) → ℂ, B_bdy *ᵥ v = 0 → dotProduct (A₁ *ᵥ v) X = 0 → v = 0 := by
  let M := dispersionMatrix A₀ A₁ B η lamPlus
  rw [lopatinskiMatrix_det_ne_zero_iff M (dispersionMatrix_finrank_ker_eq_one hA₁ hdet hsimple)
    hXmul hX0 hX (by rw [← vecMul_transpose, hMsymm.eq, hXmul]) (A₁ *ᵥ U₀),
    dotProduct_mulVec_ne_zero_iff A₁ hU₀ hBbdy]

/-- **1-Shock Lopatinski Determinant vs. Bounded Modes (symmetric case):**
$\det \mathfrak{L}(M, A_1 U_0) \neq 0$ iff $\ker B_{\mathrm{bdy}}$ has no nonzero bounded mode. -/
theorem oneShock_lopatinskiDet_ne_zero_iff_noBoundedMode {A₀ A₁ B :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hA₀ : A₀.PosDef) (hA₁ : IsOneShockSignature A₁)
    (hB : B.IsHermitian) {η : ℝ} (hη : 0 < η) {lamPlus : ℂ} (hre : 0 < lamPlus.re)
    (hdet : (dispersionMatrix A₀ A₁ B η lamPlus).det = 0)
    (hsimple : (derivative (dispersionPoly A₀ A₁ B η)).eval lamPlus ≠ 0)
    (hMsymm : (dispersionMatrix A₀ A₁ B η lamPlus).IsSymm) {X : Fin (m + 1) → ℂ} (hX : X ≠ 0)
    (hXmul : vecMul X (dispersionMatrix A₀ A₁ B η lamPlus) = 0) (hX0 : X 0 ≠ 0)
    {B_bdy : Matrix (Fin m) (Fin (m + 1)) ℂ} {U₀ : Fin (m + 1) → ℂ} (hU₀ : U₀ ≠ 0)
    (hBbdy : ∀ v : Fin (m + 1) → ℂ, B_bdy *ᵥ v = 0 ↔ ∃ c : ℂ, v = c • U₀) :
    (lopatinskiMatrix (dispersionMatrix A₀ A₁ B η lamPlus) (A₁ *ᵥ U₀)).det ≠ 0 ↔
      ∀ v : Fin (m + 1) → ℂ, B_bdy *ᵥ v = 0 →
        IsBoundedHalfSpaceMode (halfSpaceSystemMatrix A₀ A₁ B η) v → v = 0 := by
  rw [oneShock_lopatinskiDet_ne_zero_iff hA₁.isUnit_det hdet hsimple hMsymm hX hXmul hX0 hU₀ hBbdy]
  exact forall₂_congr fun v _ ↦ by
    rw [oneShock_isBoundedHalfSpaceMode_iff hA₀ hA₁ hB hη hre hdet hsimple hX hXmul v]

/-- **1-Shock Lopatinski Determinant (general non-symmetric Hermitian case):**
$\det \mathfrak{L}(M^{\top}, A_1 U_0) \neq 0$ iff $\ker B_{\mathrm{bdy}}$ has no nonzero
bounded mode. -/
theorem oneShock_lopatinskiDet_transpose_ne_zero_iff {A₀ A₁ B :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hA₀ : A₀.PosDef) (hA₁ : IsOneShockSignature A₁)
    (hB : B.IsHermitian) {η : ℝ} (hη : 0 < η) {lamPlus : ℂ} (hre : 0 < lamPlus.re)
    (hdet : (dispersionMatrix A₀ A₁ B η lamPlus).det = 0)
    (hsimple : (derivative (dispersionPoly A₀ A₁ B η)).eval lamPlus ≠ 0)
    {X R : Fin (m + 1) → ℂ} (hX : X ≠ 0)
    (hXmul : vecMul X (dispersionMatrix A₀ A₁ B η lamPlus) = 0)
    (hRmul : (dispersionMatrix A₀ A₁ B η lamPlus) *ᵥ R = 0) (hR0 : R 0 ≠ 0)
    {B_bdy : Matrix (Fin m) (Fin (m + 1)) ℂ} {U₀ : Fin (m + 1) → ℂ} (hU₀ : U₀ ≠ 0)
    (hBbdy : ∀ v : Fin (m + 1) → ℂ, B_bdy *ᵥ v = 0 ↔ ∃ c : ℂ, v = c • U₀) :
    (lopatinskiMatrix (dispersionMatrix A₀ A₁ B η lamPlus)ᵀ (A₁ *ᵥ U₀)).det ≠ 0 ↔
      ∀ v : Fin (m + 1) → ℂ, B_bdy *ᵥ v = 0 →
        IsBoundedHalfSpaceMode (halfSpaceSystemMatrix A₀ A₁ B η) v → v = 0 := by
  let M := dispersionMatrix A₀ A₁ B η lamPlus
  have hkerM := dispersionMatrix_finrank_ker_eq_one hA₁.isUnit_det hdet hsimple
  have hkerMT : Module.finrank ℂ (LinearMap.ker Mᵀ.mulVecLin) = 1 := by
    have hrm (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
        A.rank = Module.finrank ℂ (LinearMap.range A.mulVecLin) :=
      rank_eq_finrank_range_toLin A (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)
    have hM := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hMT := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [← hrm M, ← M.rank_transpose, hrm Mᵀ, Module.finrank_fin_fun] at hM
    rw [Module.finrank_fin_fun] at hMT
    change Module.finrank ℂ (LinearMap.ker M.mulVecLin) = 1 at hkerM; omega
  rw [lopatinskiMatrix_det_ne_zero_iff Mᵀ hkerMT (by rwa [vecMul_transpose]) hR0 hX
      (by rwa [mulVec_transpose]) (A₁ *ᵥ U₀), dotProduct_mulVec_ne_zero_iff A₁ hU₀ hBbdy]
  exact forall₂_congr fun v _ ↦ by
    rw [oneShock_isBoundedHalfSpaceMode_iff hA₀ hA₁ hB hη hre hdet hsimple hX hXmul v]
end Lopatinski

section Witnesses
private lemma signature_eq_of_map_diagonal {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (d : Fin m → ℝ) (hdiag : M = (diagonal d).map ((↑) : ℝ → ℂ)) :
    hM.signature = ∑ i : Fin m, if 0 < d i then (1 : ℤ) else if d i < 0 then -1 else 0 := by
  subst hdiag; rw [IsHermitian.signature_map_ofReal, signature_diagonal]

/-- Base case (`1 × 1` scalar transport): $A_1 = -1$ satisfies `IsOneShockSignature`. -/
theorem scalarTransport_isOneShockSignature :
    IsOneShockSignature (-1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have hA₁ : (-1 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_neg, conjTranspose_one]
  refine (isOneShockSignature_iff_of_isHermitian hA₁).mpr ⟨by simp, ?_⟩
  rw [signature_eq_of_map_diagonal hA₁ (fun _ ↦ (-1 : ℝ))
    (by ext i j; fin_cases i; fin_cases j; simp)]; norm_num

/-- Base case (`1 × 1` scalar transport): $\lambda^+ = \eta$ is the unique unstable root. -/
theorem scalarTransport_existsUnique_unstable_root {η : ℝ} (hη : 0 < η) :
    (∃! lam : ℂ, 0 < lam.re ∧
      (dispersionMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) (-1) 0 η lam).det = 0) ∧
      (0 < (η : ℂ).re ∧
        (dispersionMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) (-1) 0 η (η : ℂ)).det = 0) :=
  ⟨existsUnique_hersh_unstable_root (PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef)
    scalarTransport_isOneShockSignature isHermitian_zero hη,
    by simpa using hη, by simp [dispersionMatrix_def]⟩

/-- Base case (`2 × 2` symmetric system): $A_1 = \mathrm{diag}(1, -1)$ has 1-shock signature. -/
theorem twoByTwoSymmetric_isOneShockSignature :
    IsOneShockSignature (diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else -1)) := by
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hA₁ : (diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else -1).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by ext i; fin_cases i <;> simp)
  refine (isOneShockSignature_iff_of_isHermitian hA₁).mpr ⟨by simp [Fin.prod_univ_two], ?_⟩
  rw [signature_eq_of_map_diagonal hA₁ d (by ext i j; fin_cases i <;> fin_cases j <;> simp [d])]
  simp [d, Fin.sum_univ_two]; norm_num

/-- Base case (`2 × 2` symmetric system): $\lambda^+ = \eta$ is the unique unstable root. -/
theorem twoByTwoSymmetric_existsUnique_unstable_root {η : ℝ} (hη : 0 < η) :
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else -1)
    (∃! lam : ℂ, 0 < lam.re ∧
      (dispersionMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) A₁ 0 η lam).det = 0) ∧
      (0 < (η : ℂ).re ∧
        (dispersionMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) A₁ 0 η (η : ℂ)).det = 0) :=
  ⟨existsUnique_hersh_unstable_root (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef)
    twoByTwoSymmetric_isOneShockSignature isHermitian_zero hη,
    by simpa using hη, by simp [dispersionMatrix_def, det_fin_two]⟩

/-- Sharpness: $A_1 = I_2$ fails `IsOneShockSignature` and gives $0$ unstable roots. -/
theorem twoByTwoIdentity_sharpness {η : ℝ} (hη : 0 < η) :
    ¬ IsOneShockSignature (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (dispersionPoly (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 η).roots.countP
        (fun z : ℂ ↦ 0 < z.re) = 0 := by
  refine ⟨fun ⟨hA₁, _, hsig⟩ ↦ ?_, ?_⟩
  · rw [signature_eq_of_map_diagonal hA₁ (fun _ ↦ (1 : ℝ))
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)] at hsig
    simp only [Fin.sum_univ_two] at hsig; norm_num at hsig
  · have hmat : halfSpaceSystemMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 η =
        diagonal (fun _ : Fin 2 ↦ -(η : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [halfSpaceSystemMatrix_def]
    rw [dispersionPoly_def, hmat, charpoly_diagonal, Fin.prod_univ_two, ← pow_two, roots_pow,
      roots_X_sub_C, Multiset.countP_nsmul,
      Multiset.countP_eq_zero.mpr (by simpa using hη.le), mul_zero]
end Witnesses

end SymmetricHyperbolic
