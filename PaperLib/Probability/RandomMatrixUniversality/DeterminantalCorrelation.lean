module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Determinantal Correlation Identities and Affine Rescaling

Under standard Lean axioms, finite-dimensional determinantal point process correlation engine for
`L²(ℝ)`-orthonormal
projection ensembles `ρ_N(x) = (N!)⁻¹ det(φ_j(x_i))²`.

## Main declarations

* `gramKernel`, `gramKernelMatrix`, `detDensity`, `detDensity_def`, `rescaleOrtho`,
  `rescaleOrtho_def`, `detDensity_rescaleOrtho`.
* Hadamard PSD determinant bound: `det_le_prod_diag_of_posSemidef`, `posSemidef_gramKernelMatrix`,
  `det_gramKernelMatrix_nonneg`, `det_gramKernelMatrix_le_prod_diag`,
  `det_gramKernelMatrix_eq_zero_of_lt`.
* Gaudin--Mehta / Andréief `r`-point correlation identity: `detDensity_comp_perm`,
  `integrable_detDensity`, `integral_detDensity_eq_one`, `integral_sum_emb_mul_detDensity`.
* Affine rescaling of orthonormal ensembles: `memLp_rescaleOrtho`, `integral_rescaleOrtho_mul`,
  `lintegral_comp_affine_mul_detDensity`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace ProbabilityTheory

/-! ### Core definitions -/

/-- Projection / Gram kernel `K(x, y) = ∑ j, φ_j(x) φ_j(y)` associated to `φ : Fin N → ℝ → ℝ`. -/
def gramKernel {N : ℕ} (φ : Fin N → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∑ j : Fin N, φ j x * φ j y

/-- The `r × r` kernel matrix `(K(y_a, y_b))_{a,b < r}`. -/
def gramKernelMatrix {r : ℕ} (K : ℝ → ℝ → ℝ) (y : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun a b ↦ K (y a) (y b)

/-- Symmetrized determinantal probability density `(N!)⁻¹ (det [φ_j(x_i)])²` on `ℝ^N`. -/
def detDensity {N : ℕ} (φ : Fin N → ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  ((N.factorial : ℕ) : ℝ)⁻¹ * (Matrix.det (Matrix.of fun i j : Fin N ↦ φ j (x i))) ^ 2

/-- Affinely rescaled orthonormal basis `u ↦ (√α)⁻¹ φ_j(β + α⁻¹ u)`. -/
def rescaleOrtho {N : ℕ} (φ : Fin N → ℝ → ℝ) (α β : ℝ) (j : Fin N) (u : ℝ) : ℝ :=
  (Real.sqrt α)⁻¹ * φ j (β + α⁻¹ * u)

/-- Definitional expansion of `detDensity`. -/
theorem detDensity_def {N : ℕ} (φ : Fin N → ℝ → ℝ) (x : Fin N → ℝ) :
    detDensity φ x =
      ((N.factorial : ℕ) : ℝ)⁻¹ * (Matrix.det (Matrix.of fun i j : Fin N ↦ φ j (x i))) ^ 2 := by
  rfl

/-- Definitional expansion of `rescaleOrtho`. -/
theorem rescaleOrtho_def {N : ℕ} (φ : Fin N → ℝ → ℝ) (α β : ℝ) (j : Fin N) (u : ℝ) :
    rescaleOrtho φ α β j u = (Real.sqrt α)⁻¹ * φ j (β + α⁻¹ * u) := by
  rfl

theorem gramKernel_apply {N : ℕ} (φ : Fin N → ℝ → ℝ) (x y : ℝ) :
    gramKernel φ x y = ∑ j : Fin N, φ j x * φ j y := by rfl

theorem gramKernel_comm {N : ℕ} (φ : Fin N → ℝ → ℝ) (x y : ℝ) :
    gramKernel φ x y = gramKernel φ y x := by
  simp only [gramKernel, mul_comm]

@[simp]
theorem gramKernel_diag_nonneg {N : ℕ} (φ : Fin N → ℝ → ℝ) (x : ℝ) :
    0 ≤ gramKernel φ x x :=
  Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (φ j x)

@[simp]
theorem gramKernelMatrix_apply {r : ℕ} (K : ℝ → ℝ → ℝ) (y : Fin r → ℝ) (a b : Fin r) :
    gramKernelMatrix K y a b = K (y a) (y b) := by rfl

@[simp]
theorem detDensity_nonneg {N : ℕ} (φ : Fin N → ℝ → ℝ) (x : Fin N → ℝ) :
    0 ≤ detDensity φ x := by
  unfold detDensity; positivity

/-- Affine rescaling law for `detDensity` under `rescaleOrtho` for `0 < α`:
`detDensity (rescaleOrtho φ α β) x = (α⁻¹) ^ N * detDensity φ (fun i ↦ β + α⁻¹ * x i)`. -/
theorem detDensity_rescaleOrtho {N : ℕ} (φ : Fin N → ℝ → ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ)
    (x : Fin N → ℝ) :
    detDensity (rescaleOrtho φ α β) x = (α⁻¹) ^ N * detDensity φ (fun i ↦ β + α⁻¹ * x i) := by
  rw [detDensity_def, detDensity_def]
  have hmat : (Matrix.of fun i j : Fin N ↦ rescaleOrtho φ α β j (x i)) =
      (Real.sqrt α)⁻¹ • Matrix.of fun i j : Fin N ↦ φ j (β + α⁻¹ * x i) := by
    ext i j; simp [rescaleOrtho_def]
  rw [hmat, Matrix.det_smul, Fintype.card_fin, mul_pow, ← pow_mul, mul_comm N 2, pow_mul,
    show ((Real.sqrt α)⁻¹) ^ 2 = α⁻¹ by rw [sq, ← mul_inv, Real.mul_self_sqrt hα.le]]
  ring

@[simp]
theorem gramKernel_rescaleOrtho {N : ℕ} (φ : Fin N → ℝ → ℝ) {α : ℝ} (hα : 0 < α) (β u v : ℝ) :
    gramKernel (rescaleOrtho φ α β) u v = α⁻¹ * gramKernel φ (β + α⁻¹ * u) (β + α⁻¹ * v) := by
  simp only [gramKernel, rescaleOrtho, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : (Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ = α⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hα.le]
  calc (Real.sqrt α)⁻¹ * φ j (β + α⁻¹ * u) * ((Real.sqrt α)⁻¹ * φ j (β + α⁻¹ * v))
      = ((Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹) * (φ j (β + α⁻¹ * u) * φ j (β + α⁻¹ * v)) := by ring
    _ = α⁻¹ * (φ j (β + α⁻¹ * u) * φ j (β + α⁻¹ * v)) := by rw [hsq]

/-! ### Hadamard's inequality for real positive semidefinite matrices -/

private lemma posSemidef_diag_nonneg {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosSemidef)
    (a : Fin r) : 0 ≤ M a a := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (Pi.single a 1)
  simpa [dotProduct, mulVec, Pi.single_apply] using h

private lemma posSemidef_mulVec_single_eq_zero {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : M.PosSemidef) {a : Fin r} (ha : M a a = 0) : M *ᵥ Pi.single a (1 : ℝ) = 0 := by
  ext b
  let v : Fin r → ℝ := Pi.single a 1
  let w : Fin r → ℝ := Pi.single b 1
  have hvMv : v ⬝ᵥ M *ᵥ v = 0 := by simpa [v, dotProduct, mulVec, Pi.single_apply] using ha
  have hsym : Mᵀ = M := hM.1
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (w ⬝ᵥ M *ᵥ v) + t ^ 2 * (w ⬝ᵥ M *ᵥ w) := by
    intro t
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (v + t • w)
    have hvw : v ⬝ᵥ M *ᵥ w = w ⬝ᵥ M *ᵥ v := by
      calc v ⬝ᵥ M *ᵥ w = (Mᵀ *ᵥ v) ⬝ᵥ w := by
            rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = w ⬝ᵥ M *ᵥ v := by rw [hsym, dotProduct_comm]
    have hexp : star (v + t • w) ⬝ᵥ M *ᵥ (v + t • w) =
        (v ⬝ᵥ M *ᵥ v) + 2 * t * (w ⬝ᵥ M *ᵥ v) + t ^ 2 * (w ⬝ᵥ M *ᵥ w) := by
      simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hvw]
      ring
    rw [hexp, hvMv, zero_add] at h0
    exact h0
  have hzero : w ⬝ᵥ M *ᵥ v = 0 := by
    by_contra hne
    set c := w ⬝ᵥ M *ᵥ v
    set q := w ⬝ᵥ M *ᵥ w
    have hq : 0 ≤ q := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 w
    by_cases hq0 : q = 0
    · have h1 := hquad (-c)
      rw [hq0, mul_zero, add_zero] at h1
      have : 0 < c * c := mul_self_pos.mpr hne
      linarith
    · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      have h1 := hquad (-c / q)
      have hcalc : 2 * (-c / q) * c + (-c / q) ^ 2 * q = -(c ^ 2 / q) := by
        field_simp [hq0]; ring
      rw [hcalc] at h1
      have : 0 < c ^ 2 / q := div_pos (sq_pos_of_ne_zero hne) hqpos
      linarith
  simpa [w, v, dotProduct, Pi.single_apply] using hzero

/-- **Hadamard's inequality** for real positive semidefinite matrices:
`det M ≤ ∏ a, M a a`. -/
theorem det_le_prod_diag_of_posSemidef {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosSemidef) :
    M.det ≤ ∏ a : Fin r, M a a := by
  by_cases hall : ∀ a : Fin r, 0 < M a a
  · let d : Fin r → ℝ := fun a ↦ (Real.sqrt (M a a))⁻¹
    let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal d
    let A : Matrix (Fin r) (Fin r) ℝ := D * M * D
    have hD_sym : Dᴴ = D := by
      ext i j
      simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    have hA_psd : A.PosSemidef := by
      have h := hM.conjTranspose_mul_mul_same D
      rwa [hD_sym] at h
    have hA_diag : ∀ a : Fin r, A a a = 1 := fun a ↦ by
      have ha : 0 < M a a := hall a
      simp only [A, D, Matrix.mul_diagonal, Matrix.diagonal_mul, d]
      rw [mul_comm, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt ha.le, inv_mul_cancel₀ ha.ne']
    have hA_trace : A.trace = (r : ℝ) := by simp [Matrix.trace, hA_diag]
    have hsum_ev : ∑ i : Fin r, hA_psd.1.eigenvalues i = (r : ℝ) := by
      have ht := hA_psd.1.trace_eq_sum_eigenvalues
      simpa [hA_trace] using ht.symm
    have hA_det_le : A.det ≤ 1 := by
      rw [hA_psd.1.det_eq_prod_eigenvalues]
      calc ∏ i : Fin r, hA_psd.1.eigenvalues i
          ≤ ∏ i : Fin r, Real.exp (hA_psd.1.eigenvalues i - 1) := by
            refine Finset.prod_le_prod₀ (fun i _ ↦ hA_psd.eigenvalues_nonneg i) fun i _ ↦ ?_
            linarith [Real.add_one_le_exp (hA_psd.1.eigenvalues i - 1)]
        _ = Real.exp (∑ i : Fin r, (hA_psd.1.eigenvalues i - 1)) := by rw [Real.exp_sum]
        _ = Real.exp 0 := by
            rw [Finset.sum_sub_distrib, hsum_ev, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one, sub_self]
        _ = 1 := Real.exp_zero
    have hA_det : A.det = (∏ a : Fin r, M a a)⁻¹ * M.det := by
      simp only [A, D, Matrix.det_mul, Matrix.det_diagonal]
      have hsq : (∏ a : Fin r, d a) * (∏ a : Fin r, d a) = (∏ a : Fin r, M a a)⁻¹ := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        dsimp only [d]
        rw [← mul_inv, Real.mul_self_sqrt (hall a).le]
      calc (∏ a, d a) * M.det * (∏ a, d a) = ((∏ a, d a) * (∏ a, d a)) * M.det := by ring
        _ = (∏ a, M a a)⁻¹ * M.det := by rw [hsq]
    have hprod_pos : 0 < ∏ a : Fin r, M a a := Finset.prod_pos fun a _ ↦ hall a
    rw [hA_det] at hA_det_le
    calc M.det = (∏ a, M a a) * ((∏ a, M a a)⁻¹ * M.det) := by
          rw [← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul]
      _ ≤ (∏ a, M a a) * 1 := mul_le_mul_of_nonneg_left hA_det_le hprod_pos.le
      _ = ∏ a, M a a := mul_one _
  · push Not at hall
    obtain ⟨a, ha⟩ := hall
    have ha0 : M a a = 0 := le_antisymm ha (posSemidef_diag_nonneg hM a)
    have hdet0 : M.det = 0 := by
      by_contra hne
      have hinj := Matrix.mulVec_injective_of_det_ne_zero hne
      have h0 : Pi.single a (1 : ℝ) = 0 := hinj (by
        rw [posSemidef_mulVec_single_eq_zero hM ha0, mulVec_zero])
      have : (1 : ℝ) = 0 := by simpa using congr_fun h0 a
      exact one_ne_zero this
    rw [hdet0]
    exact Finset.prod_nonneg fun i _ ↦ posSemidef_diag_nonneg hM i

/-- The Gram kernel matrix `(K(y_a, y_b))` is positive semidefinite. -/
theorem posSemidef_gramKernelMatrix {N r : ℕ} (φ : Fin N → ℝ → ℝ) (y : Fin r → ℝ) :
    (gramKernelMatrix (gramKernel φ) y).PosSemidef := by
  let B : Matrix (Fin r) (Fin N) ℝ := Matrix.of fun a j ↦ φ j (y a)
  have hEq : gramKernelMatrix (gramKernel φ) y = B * Bᴴ := by
    ext a b; simp [gramKernelMatrix, gramKernel, B, Matrix.mul_apply]
  rw [hEq]
  exact Matrix.posSemidef_self_mul_conjTranspose B

/-- Nonnegativity of the Gram kernel determinant. -/
theorem det_gramKernelMatrix_nonneg {N r : ℕ} (φ : Fin N → ℝ → ℝ) (y : Fin r → ℝ) :
    0 ≤ (gramKernelMatrix (gramKernel φ) y).det :=
  (posSemidef_gramKernelMatrix φ y).det_nonneg

/-- Hadamard upper bound for the Gram kernel determinant. -/
theorem det_gramKernelMatrix_le_prod_diag {N r : ℕ} (φ : Fin N → ℝ → ℝ) (y : Fin r → ℝ) :
    (gramKernelMatrix (gramKernel φ) y).det ≤ ∏ a : Fin r, gramKernel φ (y a) (y a) :=
  det_le_prod_diag_of_posSemidef (posSemidef_gramKernelMatrix φ y)

/-- Rank bound: if `N < r`, the `r × r` Gram kernel determinant of `N` functions vanishes. -/
theorem det_gramKernelMatrix_eq_zero_of_lt {N r : ℕ} (hNr : N < r) (φ : Fin N → ℝ → ℝ)
    (y : Fin r → ℝ) : (gramKernelMatrix (gramKernel φ) y).det = 0 := by
  let B : Matrix (Fin r) (Fin N) ℝ := Matrix.of fun a j ↦ φ j (y a)
  have hEq : gramKernelMatrix (gramKernel φ) y = B * Bᵀ := by
    ext a b; simp [gramKernelMatrix, gramKernel, B, Matrix.mul_apply]
  rw [hEq]
  by_contra hne
  have hlt : Module.finrank ℝ (Fin N → ℝ) < Module.finrank ℝ (Fin r → ℝ) := by
    simpa [Module.finrank_fin_fun] using hNr
  have hnotinj : ¬ Function.Injective (Matrix.toLin' Bᵀ) := fun hinj ↦
    not_le_of_gt hlt (LinearMap.finrank_le_finrank_of_injective hinj)
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨v, hv0, hvne⟩ := hnotinj
  have hmul : (B * Bᵀ) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec]
    have : Bᵀ *ᵥ v = 0 := hv0
    rw [this, Matrix.mulVec_zero]
  exact hvne (Matrix.mulVec_injective_of_det_ne_zero hne (by rw [hmul, Matrix.mulVec_zero]))

/-! ### Gaudin--Mehta / Andréief `r`-point correlation identity -/

/-- `detDensity φ` is symmetric under coordinate permutations. -/
theorem detDensity_comp_perm {N : ℕ} (φ : Fin N → ℝ → ℝ) (σ : Equiv.Perm (Fin N))
    (x : Fin N → ℝ) : detDensity φ (x ∘ σ) = detDensity φ x := by
  unfold detDensity
  congr 1
  have hsub : Matrix.of (fun i j : Fin N ↦ φ j (x (σ i))) =
      (Matrix.of fun i j : Fin N ↦ φ j (x i)).submatrix σ id := rfl
  simp only [Function.comp_apply]
  rw [hsub, Matrix.det_permute, mul_pow, show ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 = 1 by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_mul]

private lemma integrable_mul_of_memLp_two {f g : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x ↦ f x * g x) volume :=
  hf.integrable_mul hg

private lemma integrable_bounded_mul_of_memLp_two {f g h : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hhm : Measurable h) (hhb : ∃ C, ∀ x, |h x| ≤ C) :
    Integrable (fun x ↦ h x * (f x * g x)) volume := by
  obtain ⟨C, hC⟩ := hhb
  exact Integrable.bdd_mul (integrable_mul_of_memLp_two hf hg) hhm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private lemma detDensity_eq_perm_sum {N : ℕ} (φ : Fin N → ℝ → ℝ) (x : Fin N → ℝ) :
    detDensity φ x = ((N.factorial : ℕ) : ℝ)⁻¹ *
      ∑ p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N),
        (((Equiv.Perm.sign p.1 : ℤ) : ℝ) * ((Equiv.Perm.sign p.2 : ℤ) : ℝ)) *
          ∏ i : Fin N, (φ (p.1 i) (x i) * φ (p.2 i) (x i)) := by
  unfold detDensity; congr 1
  rw [← Matrix.det_transpose]
  simp only [sq, Matrix.det_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul, Finset.prod_mul_distrib]
  ring

/-- `detDensity φ` is integrable on `ℝ^N` whenever each `φ_j ∈ L²(ℝ)`. -/
theorem integrable_detDensity {N : ℕ} {φ : Fin N → ℝ → ℝ} (hL2 : ∀ j, MemLp (φ j) 2 volume) :
    Integrable (detDensity φ) volume := by
  have hexp : detDensity φ = fun x ↦ ((N.factorial : ℕ) : ℝ)⁻¹ *
      ∑ p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N),
        (((Equiv.Perm.sign p.1 : ℤ) : ℝ) * ((Equiv.Perm.sign p.2 : ℤ) : ℝ)) *
          ∏ i : Fin N, (φ (p.1 i) (x i) * φ (p.2 i) (x i)) :=
    funext (detDensity_eq_perm_sum φ)
  rw [hexp]
  refine Integrable.const_mul
    (integrable_finsetSum Finset.univ fun p _ ↦ Integrable.const_mul ?_ _) _
  exact Integrable.fintype_prod_dep (μ := fun _ : Fin N ↦ (volume : Measure ℝ)) fun i ↦
    integrable_mul_of_memLp_two (hL2 (p.1 i)) (hL2 (p.2 i))

/-- Normalization: for `L²(ℝ)`-orthonormal `φ`, `∫ detDensity φ = 1`. -/
theorem integral_detDensity_eq_one {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume)
    (hortho : ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0) :
    ∫ x : Fin N → ℝ, detDensity φ x = 1 := by
  have hterm : ∀ p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N),
      Integrable (fun x : Fin N → ℝ ↦
        (((Equiv.Perm.sign p.1 : ℤ) : ℝ) * ((Equiv.Perm.sign p.2 : ℤ) : ℝ)) *
          ∏ i : Fin N, (φ (p.1 i) (x i) * φ (p.2 i) (x i))) volume := fun p ↦
    Integrable.const_mul
      (Integrable.fintype_prod_dep (μ := fun _ : Fin N ↦ (volume : Measure ℝ)) fun i ↦
        integrable_mul_of_memLp_two (hL2 (p.1 i)) (hL2 (p.2 i))) _
  have hexp : detDensity φ = fun x ↦ ((N.factorial : ℕ) : ℝ)⁻¹ *
      ∑ p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N),
        (((Equiv.Perm.sign p.1 : ℤ) : ℝ) * ((Equiv.Perm.sign p.2 : ℤ) : ℝ)) *
          ∏ i : Fin N, (φ (p.1 i) (x i) * φ (p.2 i) (x i)) :=
    funext (detDensity_eq_perm_sum φ)
  rw [hexp, integral_const_mul, integral_finsetSum Finset.univ fun p _ ↦ hterm p]
  have hsum : ∑ p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N),
      ∫ x : Fin N → ℝ, (((Equiv.Perm.sign p.1 : ℤ) : ℝ) * ((Equiv.Perm.sign p.2 : ℤ) : ℝ)) *
        ∏ i : Fin N, (φ (p.1 i) (x i) * φ (p.2 i) (x i)) = (N.factorial : ℝ) := by
    have h1 : ∀ p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N),
        ∫ x : Fin N → ℝ, (((Equiv.Perm.sign p.1 : ℤ) : ℝ) * ((Equiv.Perm.sign p.2 : ℤ) : ℝ)) *
          ∏ i : Fin N, (φ (p.1 i) (x i) * φ (p.2 i) (x i)) =
        (((Equiv.Perm.sign p.1 : ℤ) : ℝ) * ((Equiv.Perm.sign p.2 : ℤ) : ℝ)) *
          ∏ i : Fin N, (if p.1 i = p.2 i then (1 : ℝ) else 0) := fun p ↦ by
      rw [integral_const_mul,
        MeasureTheory.integral_fintype_prod_volume_eq_prod
          (f := fun i u ↦ φ (p.1 i) u * φ (p.2 i) u)]
      simp_rw [hortho]
    simp_rw [h1]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ σ : Equiv.Perm (Fin N),
        ∑ τ : Equiv.Perm (Fin N),
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
            ∏ i : Fin N, (if σ i = τ i then (1 : ℝ) else 0) = 1 := fun σ ↦ by
      rw [Finset.sum_eq_single σ]
      · simp only [↓reduceIte, Finset.prod_const_one, mul_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      · intro τ _ hne
        have hne' : ∃ i, σ i ≠ τ i := by
          by_contra hall; push Not at hall; exact hne (Equiv.ext hall).symm
        obtain ⟨i, hi⟩ := hne'
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ σ) h
    simp [hinner, Fintype.card_perm, Fintype.card_fin]
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))]

private lemma exists_perm_comp_castLE {N r : ℕ} (hr : r ≤ N) (ι : Fin r ↪ Fin N) :
    ∃ σ : Equiv.Perm (Fin N), ∀ a : Fin r, σ (Fin.castLE hr a) = ι a := by
  let S : Finset (Fin N) := Finset.univ.map (Fin.castLEEmb hr)
  let T : Finset (Fin N) := Finset.univ.map ι
  have hcard : Sᶜ.card = Tᶜ.card := by simp [S, T, Finset.card_compl]
  let eCompl : {x : Fin N // x ∈ Sᶜ} ≃ {x : Fin N // x ∈ Tᶜ} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard)
  have hS_iff : ∀ x : Fin N, x ∈ S ↔ x.val < r := fun x ↦ by
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.isLt, fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩⟩
  let toFun : Fin N → Fin N := fun x ↦
    if hx : x.val < r then ι ⟨x.val, hx⟩
    else (eCompl ⟨x, by rw [Finset.mem_compl, hS_iff]; exact hx⟩).val
  have hinj : Function.Injective toFun := by
    intro x y hxy
    dsimp only [toFun] at hxy
    split_ifs at hxy with hx hy hy
    · have h := ι.injective hxy
      exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
    · exfalso
      have hmem : ι ⟨x.val, hx⟩ ∈ T := Finset.mem_map.mpr ⟨⟨x.val, hx⟩, Finset.mem_univ _, rfl⟩
      have hnot : (eCompl ⟨y, by rw [Finset.mem_compl, hS_iff]; exact hy⟩).val ∈ Tᶜ :=
        (eCompl ⟨y, by rw [Finset.mem_compl, hS_iff]; exact hy⟩).property
      exact (Finset.mem_compl.mp hnot) (hxy ▸ hmem)
    · exfalso
      have hmem : ι ⟨y.val, hy⟩ ∈ T := Finset.mem_map.mpr ⟨⟨y.val, hy⟩, Finset.mem_univ _, rfl⟩
      have hnot : (eCompl ⟨x, by rw [Finset.mem_compl, hS_iff]; exact hx⟩).val ∈ Tᶜ :=
        (eCompl ⟨x, by rw [Finset.mem_compl, hS_iff]; exact hx⟩).property
      exact (Finset.mem_compl.mp hnot) (hxy.symm ▸ hmem)
    · exact congrArg Subtype.val (eCompl.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj), fun a ↦ ?_⟩
  simp [toFun, a.isLt]

private lemma card_perm_restrict_eq {N r : ℕ} (hr : r ≤ N) (j : Fin r ↪ Fin N) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦
      ∀ a : Fin r, σ (Fin.castLE hr a) = j a).card = (N - r).factorial := by
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_comp_castLE hr j
  let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ r ≤ i.val
  have hS_card : S.card = N - r := by
    have hbij : S.card = (Finset.Ico r N).card :=
      Finset.card_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]
  let F := Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦
    ∀ a : Fin r, σ (Fin.castLE hr a) = j a
  have hF_eq : F.card = Fintype.card (Equiv.Perm {i : Fin N // i ∈ S}) := by
    refine Finset.card_bij
      (fun σ hσ ↦ {
        toFun := fun x ↦ ⟨(σ₀.symm * σ) x.val, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hlt; push Not at hlt
          have hmem : ∀ a : Fin r, σ (Fin.castLE hr a) = j a := (Finset.mem_filter.mp hσ).2
          set y : Fin N := (σ₀.symm * σ) x.val
          have hy : σ₀ y = σ x.val := by simp [y]
          have hy' : σ₀ (Fin.castLE hr ⟨y.val, hlt⟩) = σ (Fin.castLE hr ⟨y.val, hlt⟩) := by
            rw [hσ₀, hmem]
          have hx_eq : x.val = Fin.castLE hr ⟨y.val, hlt⟩ := σ.injective (hy.symm.trans hy')
          have hxS : r ≤ x.val.val := (Finset.mem_filter.mp x.property).2
          rw [hx_eq] at hxS; exact not_le_of_gt hlt hxS⟩
        invFun := fun x ↦ ⟨(σ.symm * σ₀) x.val, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hlt; push Not at hlt
          have hmem : ∀ a : Fin r, σ (Fin.castLE hr a) = j a := (Finset.mem_filter.mp hσ).2
          set y : Fin N := (σ.symm * σ₀) x.val
          have hy : σ y = σ₀ x.val := by simp [y]
          have hy' : σ (Fin.castLE hr ⟨y.val, hlt⟩) = σ₀ (Fin.castLE hr ⟨y.val, hlt⟩) := by
            rw [hmem, hσ₀]
          have hx_eq : x.val = Fin.castLE hr ⟨y.val, hlt⟩ := σ₀.injective (hy.symm.trans hy')
          have hxS : r ≤ x.val.val := (Finset.mem_filter.mp x.property).2
          rw [hx_eq] at hxS; exact not_le_of_gt hlt hxS⟩
        left_inv := fun x ↦ Subtype.ext (by simp)
        right_inv := fun x ↦ Subtype.ext (by simp) })
      (fun _ _ ↦ Finset.mem_univ _)
      (fun σ₁ hσ₁ σ₂ hσ₂ hEq ↦ Equiv.ext fun i ↦ by
        by_cases hi : i.val < r
        · have h1 : σ₁ (Fin.castLE hr ⟨i.val, hi⟩) = j ⟨i.val, hi⟩ :=
            (Finset.mem_filter.mp hσ₁).2 ⟨i.val, hi⟩
          have h2 : σ₂ (Fin.castLE hr ⟨i.val, hi⟩) = j ⟨i.val, hi⟩ :=
            (Finset.mem_filter.mp hσ₂).2 ⟨i.val, hi⟩
          have hcast : Fin.castLE hr ⟨i.val, hi⟩ = i := Fin.ext rfl
          rw [hcast] at h1 h2; exact h1.trans h2.symm
        · have hiS : i ∈ S := by simp [S, not_lt.mp hi]
          exact σ₀.symm.injective
            (congrArg (fun e : Equiv.Perm {i : Fin N // i ∈ S} ↦ (e ⟨i, hiS⟩).val) hEq))
      (fun τ _ ↦ by
        let μ : Equiv.Perm (Fin N) :=
          { toFun := fun i ↦ if hi : i ∈ S then (τ ⟨i, hi⟩).val else i
            invFun := fun i ↦ if hi : i ∈ S then (τ.symm ⟨i, hi⟩).val else i
            left_inv := fun i ↦ by
              by_cases hi : i ∈ S
              · simp [hi, (τ ⟨i, hi⟩).property]
              · simp [hi]
            right_inv := fun i ↦ by
              by_cases hi : i ∈ S
              · simp [hi, (τ.symm ⟨i, hi⟩).property]
              · simp [hi] }
        refine ⟨σ₀ * μ, ?_, ?_⟩
        · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          intro a
          have haS : Fin.castLE hr a ∉ S := by simp [S, a.isLt]
          simp [μ, haS, hσ₀]
        · ext ⟨i, hi⟩; simp [μ])
  rw [hF_eq, Fintype.card_perm, Fintype.card_coe, hS_card]

private lemma extend_perm_castLE {N r : ℕ} (hr : r ≤ N) (π : Equiv.Perm (Fin r)) :
    ∃ πN : Equiv.Perm (Fin N),
      (∀ a : Fin r, πN (Fin.castLE hr a) = Fin.castLE hr (π a)) ∧
      (∀ i : Fin N, r ≤ i.val → πN i = i) ∧
      Equiv.Perm.sign πN = Equiv.Perm.sign π := by
  classical
  let S : Set (Fin N) := {i | i.val < r}
  let e : Fin r ≃ {i : Fin N // i ∈ S} :=
    { toFun := fun a ↦ ⟨Fin.castLE hr a, a.isLt⟩
      invFun := fun x ↦ ⟨x.val.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let πN : Equiv.Perm (Fin N) := Equiv.Perm.ofSubtype (e.permCongr π)
  refine ⟨πN, fun a ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · change Equiv.Perm.ofSubtype (e.permCongr π) (e a).val = (e (π a)).val
    rw [Equiv.Perm.ofSubtype_apply_coe]; simp [e]
  · exact Equiv.Perm.ofSubtype_apply_of_not_mem _ (not_lt.mpr hi)
  · rw [Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]

/-- **Gaudin--Mehta / Andréief `r`-point correlation identity**: for any `L²(ℝ)`-orthonormal family
`φ : Fin N → ℝ → ℝ` and bounded measurable test functions `g : Fin r → ℝ → ℝ`,
`∫ (∑_{ι : Fin r ↪ Fin N} ∏_a g_a(x_{ι a})) ρ_N(x) dx = ∫ (∏_a g_a(y_a)) det[K(y_a, y_b)] dy`. -/
theorem integral_sum_emb_mul_detDensity {N r : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume)
    (hortho : ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0)
    {g : Fin r → ℝ → ℝ} (hgm : ∀ a, Measurable (g a)) (hgb : ∀ a, ∃ C, ∀ x, |g a x| ≤ C) :
    ∫ x : Fin N → ℝ, (∑ ι : Fin r ↪ Fin N, ∏ a : Fin r, g a (x (ι a))) * detDensity φ x =
      ∫ y : Fin r → ℝ, (∏ a : Fin r, g a (y a)) *
        (gramKernelMatrix (gramKernel φ) y).det := by
  let M : (Fin r → Fin N) → Matrix (Fin r) (Fin r) ℝ :=
    fun j ↦ Matrix.of fun a b ↦ ∫ u : ℝ, g a u * (φ (j a) u * φ (j b) u)
  -- Step 1: Expand RHS as `∑ j : Fin r ↪ Fin N, (M j).det`.
  have hRHS : ∫ y : Fin r → ℝ, (∏ a : Fin r, g a (y a)) *
      (gramKernelMatrix (gramKernel φ) y).det =
      ∑ j : Fin r ↪ Fin N, (M j).det := by
    have hexpR : (fun y : Fin r → ℝ ↦ (∏ a : Fin r, g a (y a)) *
        (gramKernelMatrix (gramKernel φ) y).det) =
        fun y ↦ ∑ p : Equiv.Perm (Fin r) × (Fin r → Fin N),
          ((Equiv.Perm.sign p.1 : ℤ) : ℝ) *
            ∏ a : Fin r, (g a (y a) * (φ (p.2 a) (y a) * φ (p.2 (p.1 a)) (y a))) := by
      funext y
      simp only [Matrix.det_apply, gramKernelMatrix_apply, gramKernel, Units.smul_def,
        zsmul_eq_mul, Finset.mul_sum, Fintype.sum_prod_type]
      rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin r)))]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm]
      congr 1
      have hperm : ∏ a : Fin r, φ (j a) (y (π⁻¹ a)) = ∏ a : Fin r, φ (j (π a)) (y a) :=
        Fintype.prod_equiv π⁻¹ _ _ fun a ↦ by simp
      have hsplit : ∏ a : Fin r, (φ (j a) (y (π⁻¹ a)) * φ (j a) (y a)) =
          (∏ a : Fin r, φ (j (π a)) (y a)) * (∏ a : Fin r, φ (j a) (y a)) := by
        rw [Finset.prod_mul_distrib, hperm]
      rw [hsplit, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ ↦ by ring
    have hintR : ∀ p : Equiv.Perm (Fin r) × (Fin r → Fin N),
        Integrable (fun y : Fin r → ℝ ↦ ((Equiv.Perm.sign p.1 : ℤ) : ℝ) *
          ∏ a : Fin r, (g a (y a) * (φ (p.2 a) (y a) * φ (p.2 (p.1 a)) (y a)))) volume :=
      fun p ↦ Integrable.const_mul (Integrable.fintype_prod_dep
        (μ := fun _ : Fin r ↦ (volume : Measure ℝ)) fun a ↦
          integrable_bounded_mul_of_memLp_two (hL2 (p.2 a)) (hL2 (p.2 (p.1 a))) (hgm a) (hgb a)) _
    rw [hexpR, integral_finsetSum Finset.univ fun p _ ↦ hintR p]
    have hfacR : ∀ p : Equiv.Perm (Fin r) × (Fin r → Fin N),
        ∫ y : Fin r → ℝ, ((Equiv.Perm.sign p.1 : ℤ) : ℝ) *
          ∏ a : Fin r, (g a (y a) * (φ (p.2 a) (y a) * φ (p.2 (p.1 a)) (y a))) =
        ((Equiv.Perm.sign p.1 : ℤ) : ℝ) *
          ∏ a : Fin r, ∫ u : ℝ, g a u * (φ (p.2 a) u * φ (p.2 (p.1 a)) u) := fun p ↦ by
      rw [integral_const_mul,
        MeasureTheory.integral_fintype_prod_volume_eq_prod
          (f := fun a u ↦ g a u * (φ (p.2 a) u * φ (p.2 (p.1 a)) u))]
    simp_rw [hfacR]
    rw [Fintype.sum_prod_type_right]
    have hdet : ∀ j : Fin r → Fin N,
        ∑ π : Equiv.Perm (Fin r), ((Equiv.Perm.sign π : ℤ) : ℝ) *
          ∏ a : Fin r, ∫ u : ℝ, g a u * (φ (j a) u * φ (j (π a)) u) = (M j).det := fun j ↦ by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, M, Matrix.of_apply]
    simp_rw [hdet]
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r → Fin N ↦
      Function.Injective j)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin r → Fin N ↦ ¬ Function.Injective j),
        (M j).det = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hni : ¬ Function.Injective j := (Finset.mem_filter.mp hj).2
      unfold Function.Injective at hni; push Not at hni
      obtain ⟨a₁, a₂, heq, hne⟩ := hni
      exact Matrix.det_zero_of_column_eq hne fun a ↦ by simp [M, heq]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg DFunLike.coe h)
      (fun j _ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.injective⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hRHS]
  -- Step 2: Handle `r ≤ N` vs `N < r` on the LHS.
  by_cases hr : r ≤ N
  · have hint_emb : ∀ ι : Fin r ↪ Fin N,
        Integrable (fun x : Fin N → ℝ ↦ (∏ a : Fin r, g a (x (ι a))) * detDensity φ x) volume := by
      intro ι
      choose C hC using hgb
      have hmeas : Measurable (fun x : Fin N → ℝ ↦ ∏ a : Fin r, g a (x (ι a))) :=
        Finset.measurable_prod _ fun a _ ↦ (hgm a).comp (measurable_pi_apply (ι a))
      exact Integrable.bdd_mul (integrable_detDensity hL2) hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, Finset.abs_prod]
          exact Finset.prod_le_prod₀ (fun a _ ↦ abs_nonneg _) fun a _ ↦ hC a (x (ι a)))
    have hsumL : (fun x : Fin N → ℝ ↦
        (∑ ι : Fin r ↪ Fin N, ∏ a : Fin r, g a (x (ι a))) * detDensity φ x) =
        fun x ↦ ∑ ι : Fin r ↪ Fin N, (∏ a : Fin r, g a (x (ι a))) * detDensity φ x :=
      funext fun x ↦ Finset.sum_mul Finset.univ _ _
    rw [hsumL, integral_finsetSum Finset.univ fun ι _ ↦ hint_emb ι]
    have heq_emb : ∀ ι : Fin r ↪ Fin N,
        ∫ x : Fin N → ℝ, (∏ a : Fin r, g a (x (ι a))) * detDensity φ x =
          ∫ x : Fin N → ℝ, (∏ a : Fin r, g a (x (Fin.castLE hr a))) * detDensity φ x := by
      intro ι
      obtain ⟨σ, hσ⟩ := exists_perm_comp_castLE hr ι
      have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ) σ
      rw [← hmp.integral_comp']
      congr 1; funext x
      have hcoe : (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ x) = x ∘ σ.symm := by
        funext i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
      rw [hcoe, detDensity_comp_perm]
      congr 1; refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [Function.comp_apply, ← hσ a, Equiv.symm_apply_apply]
    simp_rw [heq_emb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
      Fintype.card_fin]
    have hexpL : (fun x : Fin N → ℝ ↦
        (∏ a : Fin r, g a (x (Fin.castLE hr a))) * detDensity φ x) =
        fun x ↦ ((N.factorial : ℕ) : ℝ)⁻¹ *
          ∑ p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N),
            (((Equiv.Perm.sign p.1 : ℤ) : ℝ) * ((Equiv.Perm.sign p.2 : ℤ) : ℝ)) *
              ∏ i : Fin N, (if hi : i.val < r then g ⟨i.val, hi⟩ (x i) else 1) *
                (φ (p.1 i) (x i) * φ (p.2 i) (x i)) := by
      funext x
      have hprod_g : ∏ a : Fin r, g a (x (Fin.castLE hr a)) =
          ∏ i : Fin N, if hi : i.val < r then g ⟨i.val, hi⟩ (x i) else 1 := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N ↦ i.val < r)]
        have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ i.val < r),
            (if hi : i.val < r then g ⟨i.val, hi⟩ (x i) else 1) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        rw [h1, mul_one]
        refine Finset.prod_bij (fun a _ ↦ Fin.castLE hr a)
          (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
          (fun a₁ _ a₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
          (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun a _ ↦ by simp [a.isLt])
      rw [hprod_g, detDensity_eq_perm_sum, mul_left_comm, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Finset.prod_mul_distrib]; ring
    have hintL : ∀ p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N),
        Integrable (fun x : Fin N → ℝ ↦
          (((Equiv.Perm.sign p.1 : ℤ) : ℝ) * ((Equiv.Perm.sign p.2 : ℤ) : ℝ)) *
            ∏ i : Fin N, (if hi : i.val < r then g ⟨i.val, hi⟩ (x i) else 1) *
              (φ (p.1 i) (x i) * φ (p.2 i) (x i))) volume := fun p ↦ by
      have hvol : (volume : Measure (Fin N → ℝ)) =
          Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ) := rfl
      rw [hvol]
      refine Integrable.const_mul (Integrable.fintype_prod_dep
        (μ := fun _ : Fin N ↦ (volume : Measure ℝ))
        (f := fun i u ↦ (if hi : i.val < r then g ⟨i.val, hi⟩ u else 1) *
          (φ (p.1 i) u * φ (p.2 i) u)) fun i ↦ ?_) _
      by_cases hi : i.val < r
      · simp only [hi, ↓reduceDIte]
        exact integrable_bounded_mul_of_memLp_two (hL2 (p.1 i)) (hL2 (p.2 i))
          (hgm ⟨i.val, hi⟩) (hgb ⟨i.val, hi⟩)
      · simp only [hi, ↓reduceDIte, one_mul]
        exact integrable_mul_of_memLp_two (hL2 (p.1 i)) (hL2 (p.2 i))
    rw [hexpL, integral_const_mul, integral_finsetSum Finset.univ fun p _ ↦ hintL p]
    have hfacL : ∀ p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N),
        ∫ x : Fin N → ℝ, (((Equiv.Perm.sign p.1 : ℤ) : ℝ) * ((Equiv.Perm.sign p.2 : ℤ) : ℝ)) *
          ∏ i : Fin N, (if hi : i.val < r then g ⟨i.val, hi⟩ (x i) else 1) *
            (φ (p.1 i) (x i) * φ (p.2 i) (x i)) =
        (((Equiv.Perm.sign p.1 : ℤ) : ℝ) * ((Equiv.Perm.sign p.2 : ℤ) : ℝ)) *
          ∏ i : Fin N, ∫ u : ℝ, (if hi : i.val < r then g ⟨i.val, hi⟩ u else 1) *
            (φ (p.1 i) u * φ (p.2 i) u) := fun p ↦ by
      rw [integral_const_mul,
        MeasureTheory.integral_fintype_prod_volume_eq_prod
          (f := fun i u ↦ (if hi : i.val < r then g ⟨i.val, hi⟩ u else 1) *
            (φ (p.1 i) u * φ (p.2 i) u))]
    simp_rw [hfacL]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ σ : Equiv.Perm (Fin N),
        ∑ τ : Equiv.Perm (Fin N),
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
            ∏ i : Fin N, ∫ u : ℝ, (if hi : i.val < r then g ⟨i.val, hi⟩ u else 1) *
              (φ (σ i) u * φ (τ i) u) =
          (M ((Fin.castLEEmb hr).trans σ.toEmbedding)).det := by
      intro σ
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun τ : Equiv.Perm (Fin N) ↦ ∀ i : Fin N, r ≤ i.val → σ i = τ i)]
      have hvanish : ∑ τ ∈ Finset.univ.filter
          (fun τ : Equiv.Perm (Fin N) ↦ ¬ ∀ i : Fin N, r ≤ i.val → σ i = τ i),
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
            ∏ i : Fin N, ∫ u : ℝ, (if hi : i.val < r then g ⟨i.val, hi⟩ u else 1) *
              (φ (σ i) u * φ (τ i) u) = 0 := by
        refine Finset.sum_eq_zero fun τ hτ ↦ ?_
        have hne := (Finset.mem_filter.mp hτ).2; push Not at hne
        obtain ⟨i, hi, hneq⟩ := hne
        have h0 : ∫ u : ℝ, (if h : i.val < r then g ⟨i.val, h⟩ u else 1) *
            (φ (σ i) u * φ (τ i) u) = 0 := by
          simp only [not_lt.mpr hi, ↓reduceDIte, one_mul, hortho, hneq, ↓reduceIte]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]
      rw [hvanish, add_zero, ← Matrix.det_transpose, Matrix.det_apply]
      choose extPerm hext_lt hext_ge hext_sign using fun π : Equiv.Perm (Fin r) ↦
        extend_perm_castLE hr π
      refine Finset.sum_bij (fun τ hτ ↦
        let hfix : ∀ i : Fin N, r ≤ i.val → σ i = τ i := (Finset.mem_filter.mp hτ).2
        { toFun := fun a ↦ ⟨(σ.symm (τ (Fin.castLE hr a))).val, by
            by_contra hge; push Not at hge
            have h1 := hfix (σ.symm (τ (Fin.castLE hr a))) hge
            rw [Equiv.apply_symm_apply] at h1
            exact not_lt.mpr hge ((congrArg Fin.val (τ.injective h1)) ▸ a.isLt)⟩
          invFun := fun a ↦ ⟨(τ.symm (σ (Fin.castLE hr a))).val, by
            by_contra hge; push Not at hge
            have h1 := hfix (τ.symm (σ (Fin.castLE hr a))) hge
            rw [Equiv.apply_symm_apply] at h1
            exact not_lt.mpr hge ((congrArg Fin.val (σ.injective h1)) ▸ a.isLt)⟩
          left_inv := fun a ↦ Fin.ext (by
            dsimp only
            have h : ∀ (x : Fin N) (hx : x.val < r), Fin.castLE hr ⟨x.val, hx⟩ = x :=
              fun _ _ ↦ Fin.ext rfl
            rw [h, Equiv.apply_symm_apply, Equiv.symm_apply_apply]; rfl)
          right_inv := fun a ↦ Fin.ext (by
            dsimp only
            have h : ∀ (x : Fin N) (hx : x.val < r), Fin.castLE hr ⟨x.val, hx⟩ = x :=
              fun _ _ ↦ Fin.ext rfl
            rw [h, Equiv.apply_symm_apply, Equiv.symm_apply_apply]; rfl) })
        (fun _ _ ↦ Finset.mem_univ _)
        (fun τ₁ hτ₁ τ₂ hτ₂ hEq ↦ Equiv.ext fun i ↦ by
          by_cases hi : i.val < r
          · have h := congrArg (fun π : Equiv.Perm (Fin r) ↦ (π ⟨i.val, hi⟩).val) hEq
            have hcast : Fin.castLE hr ⟨i.val, hi⟩ = i := Fin.ext rfl
            simp only [Equiv.coe_fn_mk] at h; rw [hcast] at h
            exact σ.symm.injective (Fin.ext h)
          · exact ((Finset.mem_filter.mp hτ₁).2 i (not_lt.mp hi)).symm.trans
              ((Finset.mem_filter.mp hτ₂).2 i (not_lt.mp hi)))
        (fun π _ ↦ ⟨σ * extPerm π, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi; simp [hext_ge π i hi], by ext a; simp [hext_lt π a]⟩)
        (fun τ hτ ↦ by
          set π : Equiv.Perm (Fin r) :=
            { toFun := fun a ↦ ⟨(σ.symm (τ (Fin.castLE hr a))).val, _⟩
              invFun := fun a ↦ ⟨(τ.symm (σ (Fin.castLE hr a))).val, _⟩
              left_inv := _
              right_inv := _ }
          have hτ_eq : τ = σ * extPerm π := Equiv.ext fun i ↦ by
            by_cases hi : i.val < r
            · have ha := hext_lt π ⟨i.val, hi⟩
              have hcast : Fin.castLE hr ⟨i.val, hi⟩ = i := Fin.ext rfl
              rw [hcast] at ha
              simp only [Equiv.Perm.mul_apply, ha]
              have hπ : Fin.castLE hr (π ⟨i.val, hi⟩) = σ.symm (τ i) := Fin.ext (by simp [π, hcast])
              rw [hπ, Equiv.apply_symm_apply]
            · simp [hext_ge π i (not_lt.mp hi), (Finset.mem_filter.mp hτ).2 i (not_lt.mp hi)]
          have hsign : (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) =
              ((Equiv.Perm.sign π : ℤ) : ℝ) := by
            rw [hτ_eq, map_mul, hext_sign π]
            simp only [Units.val_mul, Int.cast_mul, ← mul_assoc]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, Units.smul_def, zsmul_eq_mul]
          congr 1
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N ↦ i.val < r)]
          have hge1 : ∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ i.val < r),
              ∫ u : ℝ, (if h : i.val < r then g ⟨i.val, h⟩ u else 1) *
                (φ (σ i) u * φ (τ i) u) = 1 :=
            Finset.prod_eq_one fun i hi ↦ by
              have hni : ¬ i.val < r := (Finset.mem_filter.mp hi).2
              simp [hni, hortho, (Finset.mem_filter.mp hτ).2 i (not_lt.mp hni)]
          rw [hge1, mul_one]
          refine Finset.prod_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
            (fun a _ ↦ ⟨Fin.castLE hr a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩,
              Fin.ext rfl⟩)
            (fun i hi ↦ by
              have hlt : i.val < r := (Finset.mem_filter.mp hi).2
              simp only [hlt, ↓reduceDIte, Matrix.transpose_apply, M, Matrix.of_apply,
                Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.castLEEmb_apply]
              have h1 : Fin.castLE hr ⟨i.val, hlt⟩ = i := Fin.ext rfl
              have h2 : σ (Fin.castLE hr (π ⟨i.val, hlt⟩)) = τ i := by
                have := congrArg (fun x ↦ x i) hτ_eq
                simp only [Equiv.Perm.mul_apply] at this
                have ha := hext_lt π ⟨i.val, hlt⟩
                rw [h1] at ha
                rw [this, ha]
              rw [h1, h2]))
    simp_rw [hinner]
    have hgroup : ∑ σ : Equiv.Perm (Fin N),
        (M ((Fin.castLEEmb hr).trans σ.toEmbedding)).det =
        ((N - r).factorial : ℝ) * ∑ j : Fin r ↪ Fin N, (M j).det := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun σ : Equiv.Perm (Fin N) ↦ (Fin.castLEEmb hr).trans σ.toEmbedding)
        (f := fun σ : Equiv.Perm (Fin N) ↦ (M ((Fin.castLEEmb hr).trans σ.toEmbedding)).det)
        (fun _ _ ↦ Finset.mem_univ _)
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfilt : Finset.univ.filter
          (fun σ : Equiv.Perm (Fin N) ↦ (Fin.castLEEmb hr).trans σ.toEmbedding = j) =
          Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦
            ∀ a : Fin r, σ (Fin.castLE hr a) = j a) := by
        ext σ; simp [Function.Embedding.ext_iff]
      rw [hfilt, Finset.sum_congr rfl (fun σ hσ ↦ by
        have : (Fin.castLEEmb hr).trans σ.toEmbedding = j :=
          Function.Embedding.ext fun a ↦ (Finset.mem_filter.mp hσ).2 a
        rw [this]), Finset.sum_const, nsmul_eq_mul, card_perm_restrict_eq hr j]
    rw [hgroup]
    have hcoeff : ((N.descFactorial r : ℕ) : ℝ) * (((N.factorial : ℕ) : ℝ)⁻¹ *
        ((N - r).factorial : ℝ)) = 1 := by
      have hnat : N.descFactorial r * (N - r).factorial = N.factorial := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm r.factorial,
          Nat.choose_mul_factorial_mul_factorial hr]
      have hne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have hcast : ((N.descFactorial r : ℕ) : ℝ) * ((N - r).factorial : ℝ) = (N.factorial : ℝ) := by
        exact_mod_cast hnat
      calc ((N.descFactorial r : ℕ) : ℝ) * (((N.factorial : ℕ) : ℝ)⁻¹ * ((N - r).factorial : ℝ))
          = (((N.descFactorial r : ℕ) : ℝ) * ((N - r).factorial : ℝ)) * ((N.factorial : ℕ) : ℝ)⁻¹ :=
            by ring
        _ = (N.factorial : ℝ) * ((N.factorial : ℕ) : ℝ)⁻¹ := by rw [hcast]
        _ = 1 := mul_inv_cancel₀ hne
    calc ((N.descFactorial r : ℕ) : ℝ) *
          (((N.factorial : ℕ) : ℝ)⁻¹ * (((N - r).factorial : ℝ) * ∑ j : Fin r ↪ Fin N, (M j).det))
        = (((N.descFactorial r : ℕ) : ℝ) * (((N.factorial : ℕ) : ℝ)⁻¹ * ((N - r).factorial : ℝ))) *
            ∑ j : Fin r ↪ Fin N, (M j).det := by ring
      _ = ∑ j : Fin r ↪ Fin N, (M j).det := by rw [hcoeff, one_mul]
  · have : IsEmpty (Fin r ↪ Fin N) := ⟨fun f ↦ by
      have := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at this; omega⟩
    simp

/-! ### Affine rescaling of orthonormal ensembles -/

/-- `rescaleOrtho φ α β` preserves `L²(ℝ)` membership. -/
theorem memLp_rescaleOrtho {N : ℕ} {φ : Fin N → ℝ → ℝ} (hL2 : ∀ j, MemLp (φ j) 2 volume)
    {α : ℝ} (hα : 0 < α) (β : ℝ) (j : Fin N) :
    MemLp (rescaleOrtho φ α β j) 2 volume := by
  have h1 := (hL2 j).comp_measurePreserving (MeasureTheory.measurePreserving_add_left volume β)
  have hne : α⁻¹ ≠ 0 := inv_ne_zero hα.ne'
  have hmap : Measure.map (fun u : ℝ ↦ α⁻¹ * u) volume = ENNReal.ofReal α • volume := by
    simpa [inv_inv, abs_of_pos hα] using Real.map_volume_mul_left hne
  have hcomp : MemLp (fun u : ℝ ↦ φ j (β + α⁻¹ * u)) 2 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    have haesm : AEStronglyMeasurable (fun t : ℝ ↦ φ j (β + t))
        (Measure.map (fun u : ℝ ↦ α⁻¹ * u) volume) := by
      rw [hmap]
      exact h1.aestronglyMeasurable.mono_ac
        (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _)
    have h3 : eLpNorm (fun t : ℝ ↦ φ j (β + t)) 2 (Measure.map (fun u : ℝ ↦ α⁻¹ * u) volume) =
        eLpNorm (fun u : ℝ ↦ φ j (β + α⁻¹ * u)) 2 volume :=
      eLpNorm_map_measure haesm (measurable_const_mul _).aemeasurable
    have hpos : ENNReal.ofReal α ≠ 0 := by simp [hα]
    rw [hmap, eLpNorm_smul_measure_of_ne_zero hpos] at h3
    rw [← h3]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      h1.eLpNorm_lt_top
  exact hcomp.const_mul (Real.sqrt α)⁻¹

/-- `rescaleOrtho φ α β` preserves `L²(ℝ)` orthonormality. -/
theorem integral_rescaleOrtho_mul {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hortho : ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0)
    {α : ℝ} (hα : 0 < α) (β : ℝ) (j k : Fin N) :
    ∫ u : ℝ, rescaleOrtho φ α β j u * rescaleOrtho φ α β k u = if j = k then 1 else 0 := by
  have hsq : (Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ = α⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hα.le]
  have hrew : (fun u : ℝ ↦ rescaleOrtho φ α β j u * rescaleOrtho φ α β k u) =
      fun u ↦ α⁻¹ * (φ j (β + α⁻¹ * u) * φ k (β + α⁻¹ * u)) := by
    funext u; simp only [rescaleOrtho]
    calc (Real.sqrt α)⁻¹ * φ j (β + α⁻¹ * u) * ((Real.sqrt α)⁻¹ * φ k (β + α⁻¹ * u))
        = ((Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹) * (φ j (β + α⁻¹ * u) * φ k (β + α⁻¹ * u)) := by ring
      _ = α⁻¹ * (φ j (β + α⁻¹ * u) * φ k (β + α⁻¹ * u)) := by rw [hsq]
  have hadd : ∫ t : ℝ, φ j (β + t) * φ k (β + t) = ∫ t : ℝ, φ j t * φ k t :=
    (MeasureTheory.measurePreserving_add_left volume β).integral_comp
      (MeasurableEquiv.addLeft β).measurableEmbedding (fun t ↦ φ j t * φ k t)
  rw [hrew, integral_const_mul,
    Measure.integral_comp_mul_left (fun t ↦ φ j (β + t) * φ k (β + t)) α⁻¹,
    inv_inv, abs_of_pos hα, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul,
    hadd, hortho j k]

/-- Affine change of variables for `lintegral` against `detDensity`:
`∫⁻ x, f (fun i ↦ α * (x i - β)) * ofReal (detDensity φ x)` equals
`∫⁻ u, f u * ofReal (detDensity (rescaleOrtho φ α β) u)`. -/
theorem lintegral_comp_affine_mul_detDensity {N : ℕ} (φ : Fin N → ℝ → ℝ)
    {α : ℝ} (hα : 0 < α) (β : ℝ) (f : (Fin N → ℝ) → ℝ≥0∞) :
    ∫⁻ x : Fin N → ℝ, f (fun i ↦ α * (x i - β)) * ENNReal.ofReal (detDensity φ x) =
      ∫⁻ u : Fin N → ℝ, f u * ENNReal.ofReal (detDensity (rescaleOrtho φ α β) u) := by
  let e1 : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ α⁻¹ (inv_ne_zero hα.ne')).trans
    (MeasurableEquiv.addLeft β)
  let eN : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) := MeasurableEquiv.piCongrRight fun _ : Fin N ↦ e1
  have heN_apply : ∀ u i, eN u i = β + α⁻¹ * u i := fun _ _ ↦ rfl
  have hmap1 : Measure.map e1 volume = ENNReal.ofReal α • volume := by
    have hcoe : (e1 : ℝ → ℝ) = (fun t ↦ β + t) ∘ (fun u ↦ α⁻¹ * u) := rfl
    rw [hcoe, ← Measure.map_map (measurable_const_add β) (measurable_const_mul α⁻¹),
      Real.map_volume_mul_left (inv_ne_zero hα.ne'), Measure.map_smul,
      (MeasureTheory.measurePreserving_add_left volume β).map_eq, inv_inv, abs_of_pos hα]
    exact (measurable_const_add β).aemeasurable
  have hmapN : Measure.map eN volume = (ENNReal.ofReal α) ^ N • volume := by
    have hpi : (volume : Measure (Fin N → ℝ)) = Measure.pi (fun _ : Fin N ↦ (volume : Measure ℝ)) :=
      rfl
    have hinv_eq : (ENNReal.ofReal α⁻¹) ^ N • Measure.map eN volume = volume := by
      rw [hpi]
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [smul_apply, smul_eq_mul,
        Measure.map_apply eN.measurable (MeasurableSet.univ_pi hs)]
      have hpre : eN ⁻¹' Set.univ.pi s = Set.univ.pi fun i ↦ e1 ⁻¹' s i := rfl
      rw [hpre, Measure.pi_pi]
      have hprod : ∏ i : Fin N, volume (e1 ⁻¹' s i) =
          (ENNReal.ofReal α) ^ N * ∏ i : Fin N, volume (s i) := by
        have h1 : ∀ i : Fin N, volume (e1 ⁻¹' s i) = ENNReal.ofReal α * volume (s i) := fun i ↦ by
          rw [← Measure.map_apply e1.measurable (hs i), hmap1, smul_apply, smul_eq_mul]
        simp only [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [hprod, ← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul (inv_nonneg.mpr hα.le),
        inv_mul_cancel₀ hα.ne', ENNReal.ofReal_one, one_pow, one_mul]
    calc Measure.map eN volume
        = (1 : ℝ≥0∞) • Measure.map eN volume := (one_smul _ _).symm
      _ = ((ENNReal.ofReal α) ^ N * (ENNReal.ofReal α⁻¹) ^ N) • Measure.map eN volume := by
          rw [← mul_pow, ← ENNReal.ofReal_mul hα.le, mul_inv_cancel₀ hα.ne', ENNReal.ofReal_one,
            one_pow]
      _ = (ENNReal.ofReal α) ^ N • ((ENNReal.ofReal α⁻¹) ^ N • Measure.map eN volume) :=
          mul_smul _ _ _
      _ = (ENNReal.ofReal α) ^ N • volume := by rw [hinv_eq]
  have heN := eN.measurableEmbedding.lintegral_map
    (f := fun x : Fin N → ℝ ↦ f (fun i ↦ α * (x i - β)) * ENNReal.ofReal (detDensity φ x))
    (μ := volume)
  rw [hmapN, lintegral_smul_measure, smul_eq_mul] at heN
  have hdet_scale : ∀ u : Fin N → ℝ,
      detDensity (rescaleOrtho φ α β) u = (α⁻¹) ^ N * detDensity φ (eN u) :=
    fun u ↦ detDensity_rescaleOrtho φ hα β u
  have hinv_eN : ∀ u : Fin N → ℝ, (fun i ↦ α * (eN u i - β)) = u := fun u ↦ by
    funext i; rw [heN_apply, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
  have hRHS : ∫⁻ u : Fin N → ℝ, f u * ENNReal.ofReal (detDensity (rescaleOrtho φ α β) u) =
      ENNReal.ofReal ((α⁻¹) ^ N) *
        ∫⁻ u : Fin N → ℝ, f (fun i ↦ α * (eN u i - β)) * ENNReal.ofReal (detDensity φ (eN u)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u ↦ ?_
    rw [hinv_eN u, hdet_scale u, ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hα.le) N)]
    ring
  rw [hRHS, ← heN, ← mul_assoc, ← ENNReal.ofReal_pow hα.le,
    ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hα.le) N), ← mul_pow, inv_mul_cancel₀ hα.ne',
    one_pow, ENNReal.ofReal_one, one_mul]

end ProbabilityTheory
