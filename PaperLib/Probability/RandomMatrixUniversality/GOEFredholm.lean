module

public import PaperLib.Probability.RandomMatrixUniversality.AiryGoeDet
public import PaperLib.Probability.RandomMatrixUniversality.GOEDensity
public import PaperLib.Probability.RandomMatrixUniversality.HermiteKernel

import PaperLib.Probability.RandomMatrixUniversality.FredholmDyadic
import PaperLib.Probability.RandomMatrixUniversality.GOEPfaffian
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# Even-`N` GOE Gap Probability as a `2 × 2` Matrix Fredholm Determinant

This module bridges the Pfaffian integration theory of `GOEPfaffian` and the GOE Hermite kernel
of `HermiteKernel` to prove the exact finite-`N = 2m` GOE Fredholm determinant identity:
1. `measureFredholmDet_finRank`: exact Weinstein--Aronszajn identity
   `measureFredholmDet μ (fun x y ↦ ∑ a : Fin r, f a x * g a y) = det (1 - G)`.
2. `goeSkewBasis` and `goeSymplecticMatrix`: skew-orthonormal Hermite basis spanning the same
   degree-`< 2m` weighted polynomial space as the Vandermonde basis, giving
   `P(λ_0 ≤ t)^2 = det (J_{2m}ᵀ * A_{Iic t})` via `GOEPfaffian.integral_det_strictAnti_eq_pfaffian`
   and `GOEPfaffian.twPfaff_sq_eq_det`.
3. Exponentially gauged `2 × 2` block factorization `K = L + R - L ∘ R` on `twBlockMeas₁ 0`,
   using `FredholmDyadic.measureFredholmDet_kernelCompSub_block`,
   `FredholmDyadic.measureFredholmDet_strictLower_block`, and `measureFredholmDet_finRank`.
4. `goe_even_cdf_sq_eq_fredholmDet`: for every `m ≥ 1` and `t : ℝ`, the squared CDF of
   `goeOrderedEigenvalues (2 * m) g ⟨0, _⟩` equals
   `measureFredholmDet (twBlockMeas₁ t) (blockKernel2 (goeHermiteS m) (goeHermiteD m) ...)`.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped ENNReal Matrix

namespace ProbabilityTheory

/-! ### Part 1: General finite-rank Fredholm determinant (Weinstein--Aronszajn identity) -/

private lemma measureFredholmTerm_finRank {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {r : ℕ} (f g : Fin r → α → ℝ)
    (hint : ∀ a b : Fin r, Integrable (fun x ↦ g a x * f b x) μ) (k : ℕ) :
    let G : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b ↦ ∫ x, g a x * f b x ∂μ
    measureFredholmTerm μ (fun x y ↦ ∑ a : Fin r, f a x * g a y) k =
      (k.factorial : ℝ) * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.card = k),
        (G.submatrix (Subtype.val : S → Fin r) (Subtype.val : S → Fin r)).det := by
  intro G
  rw [measureFredholmTerm_def]
  have hdet : ∀ x : Fin k → α,
      (Matrix.of fun i j : Fin k ↦ ∑ a : Fin r, f a (x i) * g a (x j)).det =
        ∑ φ : Fin k → Fin r, ∑ τ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ j : Fin k, g (φ j) (x j) * f (φ (τ j)) (x j) := by
    intro x
    rw [Matrix.det_apply]
    have hprod : ∀ σ : Equiv.Perm (Fin k),
        ∏ i : Fin k, (Matrix.of fun p q : Fin k ↦ ∑ a : Fin r, f a (x p) * g a (x q)) (σ i) i =
          ∑ φ : Fin k → Fin r, ∏ j : Fin k, g (φ j) (x j) * f (φ (σ⁻¹ j)) (x j) := by
      intro σ
      simp only [Matrix.of_apply]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_comm]
      congr 1
      refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
      simp
    simp_rw [hprod, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun σ ↦ ?_
    simp [Equiv.Perm.sign_inv]
  simp_rw [hdet]
  have hint_term : ∀ φ : Fin k → Fin r, ∀ τ : Equiv.Perm (Fin k),
      Integrable (fun x : Fin k → α ↦
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ j : Fin k, g (φ j) (x j) * f (φ (τ j)) (x j))
        (Measure.pi fun _ : Fin k ↦ μ) := fun φ τ ↦
    (Integrable.fintype_prod
      (f := fun (j : Fin k) y ↦ g (φ j) y * f (φ (τ j)) y) (fun j ↦ hint _ _)).const_mul _
  rw [integral_finsetSum Finset.univ fun φ _ ↦
    integrable_finsetSum Finset.univ fun τ _ ↦ hint_term φ τ]
  have hphi : ∀ φ : Fin k → Fin r,
      ∫ x : Fin k → α, (∑ τ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ j : Fin k, g (φ j) (x j) * f (φ (τ j)) (x j))
          ∂Measure.pi (fun _ : Fin k ↦ μ) =
        (G.submatrix φ φ).det := fun φ ↦ by
    rw [integral_finsetSum Finset.univ fun τ _ ↦ hint_term φ τ]
    have htr : (G.submatrix φ φ).det = (G.submatrix φ φ)ᵀ.det := (Matrix.det_transpose _).symm
    rw [htr, Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [integral_const_mul, integral_fintype_prod_eq_prod
      (f := fun (j : Fin k) y ↦ g (φ j) y * f (φ (τ j)) y)]
    simp [G, Units.smul_def, zsmul_eq_mul]
  simp_rw [hphi]
  let injSet : Finset (Fin k → Fin r) := Finset.univ.filter Function.Injective
  have hinj_eq : ∑ φ : Fin k → Fin r, (G.submatrix φ φ).det =
      ∑ φ ∈ injSet, (G.submatrix φ φ).det := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun φ _ hnot ↦ ?_).symm
    have hni : ¬ Function.Injective φ := fun hi ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    rw [Function.Injective] at hni; push Not at hni
    rcases hni with ⟨i, j, hφij, hij⟩
    exact Matrix.det_zero_of_row_eq hij (funext fun l ↦ by simp [hφij])
  rw [hinj_eq]
  have hmaps : ∀ φ ∈ injSet, Finset.univ.image φ ∈
      Finset.univ.filter (fun S : Finset (Fin r) ↦ S.card = k) := fun φ hφ ↦ by
    have hi : Function.Injective φ := (Finset.mem_filter.mp hφ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card = k := (Finset.mem_filter.mp hS).2
  have hfib_val : ∀ φ ∈ injSet.filter (fun φ ↦ Finset.univ.image φ = S),
      (G.submatrix φ φ).det =
        (G.submatrix (Subtype.val : S → Fin r) (Subtype.val : S → Fin r)).det := fun φ hφ ↦ by
    have hi : Function.Injective φ := (Finset.mem_filter.mp (Finset.mem_filter.mp hφ).1).2
    have him : Finset.univ.image φ = S := (Finset.mem_filter.mp hφ).2
    have hmem : ∀ i : Fin k, φ i ∈ S := fun i ↦ him ▸ Finset.mem_image_of_mem φ (Finset.mem_univ i)
    let fS : Fin k → S := fun i ↦ ⟨φ i, hmem i⟩
    have hfS_inj : Function.Injective fS := fun i j h ↦ hi (congrArg Subtype.val h)
    have hfS_bij : Function.Bijective fS :=
      (Fintype.bijective_iff_injective_and_card fS).mpr
        ⟨hfS_inj, by rw [Fintype.card_fin, Fintype.card_coe, hcard]⟩
    let e : Fin k ≃ S := Equiv.ofBijective fS hfS_bij
    have hsub : G.submatrix φ φ =
        (G.submatrix (Subtype.val : S → Fin r) (Subtype.val : S → Fin r)).submatrix e e := by
      ext i j; rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  rw [Finset.sum_congr rfl hfib_val, Finset.sum_const, nsmul_eq_mul]
  congr 1; norm_cast
  let toEquiv : ∀ φ ∈ injSet.filter (fun φ ↦ Finset.univ.image φ = S), Fin k ≃ S := fun φ hφ ↦
    Equiv.ofBijective
      (fun i ↦ ⟨φ i, (Finset.mem_filter.mp hφ).2 ▸ Finset.mem_image_of_mem φ (Finset.mem_univ i)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hφ).1).2 (congrArg Subtype.val h),
          by rw [Fintype.card_fin, Fintype.card_coe, hcard]⟩)
  have hcard_eq : (injSet.filter (fun φ ↦ Finset.univ.image φ = S)).card =
      Fintype.card (Fin k ≃ S) := by
    refine Finset.card_bij (fun φ hφ ↦ toEquiv φ hφ) (fun _ _ ↦ Finset.mem_univ _)
      (fun φ₁ h₁ φ₂ h₂ heq ↦ funext fun i ↦ congrArg Subtype.val (Equiv.congr_fun heq i)) ?_
    intro e _
    refine ⟨fun i ↦ (e i).val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i j h ↦ e.injective (Subtype.ext h)⟩, ?_⟩, ?_⟩
    · ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun ha ↦ ⟨e.symm ⟨a, ha⟩, by simp⟩⟩
    · ext i; rfl
  rw [hcard_eq, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hcard])), Fintype.card_fin]

/-- **Weinstein--Aronszajn identity** for finite-rank integral kernels on a σ-finite measure space:
`measureFredholmDet μ (∑ a, f a ⊗ g a) = det (1 - [∫ g a * f b ∂μ])`. -/
theorem measureFredholmDet_finRank {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {r : ℕ} (f g : Fin r → α → ℝ)
    (hint : ∀ a b : Fin r, Integrable (fun x ↦ g a x * f b x) μ) :
    measureFredholmDet μ (fun x y ↦ ∑ a : Fin r, f a x * g a y) =
      (1 - Matrix.of fun a b : Fin r ↦ ∫ x, g a x * f b x ∂μ).det := by
  let G : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b ↦ ∫ x, g a x * f b x ∂μ
  rw [measureFredholmDet_def]
  have hvan : ∀ k : ℕ, k ∉ Finset.range (r + 1) →
      (-1 : ℝ) ^ k / (k.factorial : ℝ) *
        measureFredholmTerm μ (fun x y ↦ ∑ a : Fin r, f a x * g a y) k = 0 := fun k hk ↦ by
    rw [measureFredholmTerm_finRank f g hint k]
    have hgt : r < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    have hemp : Finset.univ.filter (fun S : Finset (Fin r) ↦ S.card = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro S _
      have hle : S.card ≤ r := by simpa using S.card_le_univ
      omega
    rw [hemp, Finset.sum_empty, mul_zero, mul_zero]
  rw [tsum_eq_sum hvan]
  have hterm : ∀ k ∈ Finset.range (r + 1),
      (-1 : ℝ) ^ k / (k.factorial : ℝ) *
        measureFredholmTerm μ (fun x y ↦ ∑ a : Fin r, f a x * g a y) k =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.card = k),
        (-1 : ℝ) ^ S.card *
          (G.submatrix (Subtype.val : S → Fin r) (Subtype.val : S → Fin r)).det := fun k _ ↦ by
    rw [measureFredholmTerm_finRank f g hint k]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← mul_assoc, div_mul_cancel₀ _ hfac, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.range (r + 1)) (g := fun S : Finset (Fin r) ↦ S.card)
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
  exact (tw_det_1sub_eq_sum_minors G).symm

/-! ### Part 2: GOE skew-orthonormal basis, symplectic matrix, and density determinant -/

/-- The `2m` GOE skew-orthonormal basis functions: `φ_{2j} = goeSkewEven j = ψ_{2j}` and
`φ_{2j+1} = goeSkewOdd j = ψ_{2j}'`. -/
def goeSkewBasis (m : ℕ) (a : Fin (2 * m)) (x : ℝ) : ℝ :=
  if a.val % 2 = 0 then goeSkewEven (a.val / 2) x else goeSkewOdd (a.val / 2) x

/-- Definitional expansion of `ProbabilityTheory.goeSkewBasis`. -/
theorem goeSkewBasis_def (m : ℕ) (a : Fin (2 * m)) (x : ℝ) :
    goeSkewBasis m a x =
      if a.val % 2 = 0 then goeSkewEven (a.val / 2) x else goeSkewOdd (a.val / 2) x := (rfl)

/-- Evaluation of `goeSkewBasis m` at an even index `2 * j`. -/
@[simp]
theorem goeSkewBasis_even {m : ℕ} (j : Fin m) (x : ℝ) :
    goeSkewBasis m ⟨2 * j.val, by omega⟩ x = goeSkewEven j.val x := by
  rw [goeSkewBasis_def]; simp

/-- Evaluation of `goeSkewBasis m` at an odd index `2 * j + 1`. -/
@[simp]
theorem goeSkewBasis_odd {m : ℕ} (j : Fin m) (x : ℝ) :
    goeSkewBasis m ⟨2 * j.val + 1, by omega⟩ x = goeSkewOdd j.val x := by
  rw [goeSkewBasis_def]; simp [show (2 * j.val + 1) / 2 = j.val by omega]

/-- The `2m × 2m` block-diagonal symplectic matrix `J_{2m} = diag(J_2, ..., J_2)` with
`J_2 = [[0, 1], [-1, 0]]`. -/
def goeSymplecticMatrix (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun a b ↦
    if a.val / 2 = b.val / 2 then
      if a.val % 2 = 0 ∧ b.val % 2 = 1 then 1
      else if a.val % 2 = 1 ∧ b.val % 2 = 0 then -1
      else 0
    else 0

/-- Definitional expansion of `ProbabilityTheory.goeSymplecticMatrix`. -/
theorem goeSymplecticMatrix_def (m : ℕ) (a b : Fin (2 * m)) :
    goeSymplecticMatrix m a b =
      if a.val / 2 = b.val / 2 then
        if a.val % 2 = 0 ∧ b.val % 2 = 1 then 1
        else if a.val % 2 = 1 ∧ b.val % 2 = 0 then -1
        else 0
      else 0 := (rfl)

/-- Every `goeSkewBasis m a` is integrable on `ℝ`. -/
theorem integrable_goeSkewBasis (m : ℕ) (a : Fin (2 * m)) :
    Integrable (goeSkewBasis m a) volume := by
  by_cases ha : a.val % 2 = 0
  · have hfun : goeSkewBasis m a = TauCeti.hermiteFunction (2 * (a.val / 2)) :=
      funext fun x ↦ by rw [goeSkewBasis_def, ite_eq_left ha, goeSkewEven_def]
    rw [hfun]; exact TauCeti.integrable_hermiteFunction _
  · have hfun : goeSkewBasis m a = deriv (TauCeti.hermiteFunction (2 * (a.val / 2))) :=
      funext fun x ↦ by rw [goeSkewBasis_def, ite_eq_right ha, goeSkewOdd_def]
    rw [hfun]; exact integrable_deriv_hermiteFunction _

private lemma continuous_goeSkewBasis (m : ℕ) (a : Fin (2 * m)) :
    Continuous (goeSkewBasis m a) := by
  by_cases ha : a.val % 2 = 0
  · have hfun : goeSkewBasis m a = TauCeti.hermiteFunction (2 * (a.val / 2)) :=
      funext fun x ↦ by rw [goeSkewBasis_def, ite_eq_left ha, goeSkewEven_def]
    rw [hfun]; exact TauCeti.continuous_hermiteFunction _
  · have hd : goeSkewBasis m a = fun x ↦
        Real.sqrt (((2 * (a.val / 2) : ℕ) : ℝ) / 2) *
          TauCeti.hermiteFunction (2 * (a.val / 2) - 1) x -
        Real.sqrt ((((2 * (a.val / 2) : ℕ) : ℝ) + 1) / 2) *
          TauCeti.hermiteFunction (2 * (a.val / 2) + 1) x :=
      funext fun x ↦ by
        rw [goeSkewBasis_def, ite_eq_right ha, goeSkewOdd_def, TauCeti.deriv_hermiteFunction]
    rw [hd]
    exact (continuous_const.mul (TauCeti.continuous_hermiteFunction _)).sub
      (continuous_const.mul (TauCeti.continuous_hermiteFunction _))

private def pairSwapEquiv (m : ℕ) : Equiv.Perm (Fin (2 * m)) where
  toFun a := ⟨if a.val % 2 = 0 then a.val + 1 else a.val - 1, by split_ifs <;> omega⟩
  invFun a := ⟨if a.val % 2 = 0 then a.val + 1 else a.val - 1, by split_ifs <;> omega⟩
  left_inv a := Fin.ext (by dsimp; split_ifs <;> omega)
  right_inv a := Fin.ext (by dsimp; split_ifs <;> omega)

private lemma pairSwapEquiv_val {m : ℕ} (a : Fin (2 * m)) :
    (pairSwapEquiv m a).val = if a.val % 2 = 0 then a.val + 1 else a.val - 1 := rfl

private lemma goeSymplecticMatrix_apply_eq_pairSwap {m : ℕ} (a : Fin (2 * m)) :
    goeSymplecticMatrix m a (pairSwapEquiv m a) = if a.val % 2 = 0 then 1 else -1 := by
  rw [goeSymplecticMatrix_def, pairSwapEquiv_val]
  by_cases ha : a.val % 2 = 0
  · simp only [ha, ↓reduceIte, show (a.val + 1) / 2 = a.val / 2 by omega,
      show (a.val + 1) % 2 = 1 by omega, and_self]
  · rw [ite_eq_right ha]
    simp [show (a.val - 1) / 2 = a.val / 2 by omega,
      show a.val % 2 = 1 by omega, show (a.val - 1) % 2 = 0 by omega]

private lemma goeSymplecticMatrix_apply_ne_pairSwap {m : ℕ} {a b : Fin (2 * m)}
    (h : b ≠ pairSwapEquiv m a) : goeSymplecticMatrix m a b = 0 := by
  have hne : b.val ≠ (if a.val % 2 = 0 then a.val + 1 else a.val - 1) := fun hv ↦
    h (Fin.ext hv)
  rw [goeSymplecticMatrix_def]
  by_cases hq : a.val / 2 = b.val / 2
  · simp only [hq, ↓reduceIte]
    by_cases ha : a.val % 2 = 0
    · simp only [ha, ↓reduceIte] at hne
      have hb : b.val % 2 ≠ 1 := by omega
      simp [ha, hb]
    · simp only [ha, ↓reduceIte] at hne
      have hb : b.val % 2 ≠ 0 := by omega
      simp [ha, hb]
  · simp [hq]

private lemma sign_pairSwapEquiv (m : ℕ) :
    ((Equiv.Perm.sign (pairSwapEquiv m) : ℤ) : ℝ) = (-1 : ℝ) ^ m := by
  induction m with
  | zero =>
    have h1 : pairSwapEquiv 0 = 1 := by ext a; exact a.elim0
    simp [h1]
  | succ m ih =>
    let last0 : Fin (2 * (m + 1)) := ⟨2 * m, by omega⟩
    let last1 : Fin (2 * (m + 1)) := ⟨2 * m + 1, by omega⟩
    have hne : last0 ≠ last1 := by simp [last0, last1, Fin.ext_iff]
    let pPred : Fin (2 * (m + 1)) → Prop := fun a ↦ a.val < 2 * m
    let eSub : Fin (2 * m) ≃ {a : Fin (2 * (m + 1)) // pPred a} :=
      { toFun := fun a ↦ ⟨⟨a.val, by omega⟩, a.isLt⟩
        invFun := fun a ↦ ⟨a.val.val, a.property⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    let prevSub : Equiv.Perm {a : Fin (2 * (m + 1)) // pPred a} :=
      eSub.symm.trans ((pairSwapEquiv m).trans eSub)
    let prev : Equiv.Perm (Fin (2 * (m + 1))) := Equiv.Perm.ofSubtype prevSub
    have hfac : pairSwapEquiv (m + 1) = prev * Equiv.swap last0 last1 := by
      ext a
      by_cases hlt : a.val < 2 * m
      · have hne0 : a ≠ last0 := fun h ↦ by have := congrArg Fin.val h; dsimp [last0] at this; omega
        have hne1 : a ≠ last1 := fun h ↦ by have := congrArg Fin.val h; dsimp [last1] at this; omega
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        change (pairSwapEquiv (m + 1) a).val = (Equiv.Perm.ofSubtype prevSub a).val
        rw [Equiv.Perm.ofSubtype_apply_of_mem prevSub hlt]
        rfl
      · by_cases h0 : a = last0
        · subst h0
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          have hnot : ¬ pPred last1 := by dsimp [pPred, last1]; omega
          rw [Equiv.Perm.ofSubtype_apply_of_not_mem prevSub hnot]
          dsimp [pairSwapEquiv, last0, last1]; split_ifs <;> omega
        · have h1 : a = last1 := Fin.ext (by
            have h0v : a.val ≠ 2 * m := fun hv ↦ h0 (Fin.ext hv)
            dsimp [last1]; omega)
          subst h1
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
          have hnot : ¬ pPred last0 := by dsimp [pPred, last0]; omega
          rw [Equiv.Perm.ofSubtype_apply_of_not_mem prevSub hnot]
          dsimp [pairSwapEquiv, last0, last1]; split_ifs <;> omega
    have hsign_prev : Equiv.Perm.sign prev = Equiv.Perm.sign (pairSwapEquiv m) := by
      rw [show prev = Equiv.Perm.ofSubtype prevSub from rfl, Equiv.Perm.sign_ofSubtype]
      exact Equiv.Perm.sign_permCongr eSub (pairSwapEquiv m)
    rw [hfac, map_mul, Equiv.Perm.sign_swap hne, hsign_prev]
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg,
      Int.cast_one]
    rw [ih, pow_succ]

/-- Orthogonality of `goeSymplecticMatrix m`: `J_{2m}ᵀ * J_{2m} = 1`. -/
theorem goeSymplecticMatrix_transpose_mul (m : ℕ) :
    (goeSymplecticMatrix m)ᵀ * goeSymplecticMatrix m = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  let c : Fin (2 * m) := pairSwapEquiv m a
  have hc_inv : pairSwapEquiv m c = a := Equiv.symm_apply_apply (pairSwapEquiv m) a
  rw [Finset.sum_eq_single c]
  · simp only [Matrix.transpose_apply]
    by_cases hab : a = b
    · subst hab
      rw [show goeSymplecticMatrix m c a = goeSymplecticMatrix m c (pairSwapEquiv m c) by
          rw [hc_inv], goeSymplecticMatrix_apply_eq_pairSwap, ite_eq_left rfl]
      split_ifs <;> norm_num
    · have hne : b ≠ pairSwapEquiv m c := fun h ↦ hab (hc_inv.symm.trans h.symm)
      rw [goeSymplecticMatrix_apply_ne_pairSwap hne, mul_zero, ite_eq_right hab]
  · intro d _ hdc
    have hne : a ≠ pairSwapEquiv m d := fun h ↦ hdc ((Equiv.eq_symm_apply _).mpr h.symm)
    simp only [Matrix.transpose_apply, goeSymplecticMatrix_apply_ne_pairSwap hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- The symplectic matrix `J_{2m}` has determinant `1`. -/
theorem goeSymplecticMatrix_det (m : ℕ) : (goeSymplecticMatrix m).det = 1 := by
  let D : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    Matrix.diagonal fun a ↦ if a.val % 2 = 0 then (1 : ℝ) else -1
  let P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ).submatrix id (pairSwapEquiv m)
  have hfac : goeSymplecticMatrix m = D * P := by
    ext a b
    rw [Matrix.diagonal_mul]
    simp only [P, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    by_cases h : a = pairSwapEquiv m b
    · have hb : b = pairSwapEquiv m a := by
        rw [h]; exact (Equiv.symm_apply_apply (pairSwapEquiv m) b).symm
      rw [ite_eq_left h, mul_one, hb, goeSymplecticMatrix_apply_eq_pairSwap]
    · have hb : b ≠ pairSwapEquiv m a := fun h' ↦ h (by
        rw [h']; exact (Equiv.symm_apply_apply (pairSwapEquiv m) a).symm)
      rw [ite_eq_right h, mul_zero, goeSymplecticMatrix_apply_ne_pairSwap hb]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
  have hdetP : P.det = (-1 : ℝ) ^ m := by
    change ((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ).submatrix id (pairSwapEquiv m)).det = _
    rw [Matrix.det_permute', Matrix.det_one, mul_one]
    exact sign_pairSwapEquiv m
  have hdetD : (∏ a : Fin (2 * m), if a.val % 2 = 0 then (1 : ℝ) else -1) = (-1 : ℝ) ^ m := by
    let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
      { toFun := Sum.elim (fun k ↦ ⟨2 * k.val, by omega⟩) (fun k ↦ ⟨2 * k.val + 1, by omega⟩)
        invFun := fun a ↦ if h : a.val % 2 = 0 then Sum.inl ⟨a.val / 2, by omega⟩
          else Sum.inr ⟨a.val / 2, by omega⟩
        left_inv := fun s ↦ by cases s with
          | inl k => simp
          | inr k => simp [show (2 * k.val + 1) / 2 = k.val by omega]
        right_inv := fun a ↦ by dsimp; split_ifs <;> exact Fin.ext (by dsimp; omega) }
    rw [← Fintype.prod_equiv e (fun s ↦ if (e s).val % 2 = 0 then (1 : ℝ) else -1) _ (fun _ ↦ rfl),
      Fintype.prod_sum_type]
    have hL : ∏ k : Fin m, (if (e (Sum.inl k)).val % 2 = 0 then (1 : ℝ) else -1) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by simp [e]
    have hR : ∏ k : Fin m, (if (e (Sum.inr k)).val % 2 = 0 then (1 : ℝ) else -1) =
        (-1 : ℝ) ^ m := by
      calc ∏ k : Fin m, (if (e (Sum.inr k)).val % 2 = 0 then (1 : ℝ) else -1)
          = ∏ _k : Fin m, (-1 : ℝ) := Finset.prod_congr rfl fun k _ ↦ by simp [e]
        _ = (-1 : ℝ) ^ m := by simp
    rw [hL, hR, one_mul]
  rw [hdetD, hdetP, ← mul_pow]; norm_num

/-- Global skew-orthonormality of `goeSkewBasis m`: the de Bruijn Gram matrix on `ℝ` equals
`goeSymplecticMatrix m`. -/
theorem integral_skewSign_goeSkewBasis_univ (m : ℕ) (a b : Fin (2 * m)) :
    ∫ x : ℝ, ∫ y : ℝ, goeSkewBasis m a x * goeSkewBasis m b y * skewSign (x - y) =
      goeSymplecticMatrix m a b := by
  have hinner : ∀ x : ℝ,
      ∫ y : ℝ, goeSkewBasis m a x * goeSkewBasis m b y * skewSign (x - y) =
        goeSkewBasis m a x * skewEps (goeSkewBasis m b) x := fun x ↦ by
    rw [skewEps_eq_integral_skewSign (integrable_goeSkewBasis m b), ← integral_const_mul]
    congr 1; funext y; ring
  simp_rw [hinner]
  rw [← skewInner_def]
  have hfun_a : goeSkewBasis m a =
      if a.val % 2 = 0 then goeSkewEven (a.val / 2) else goeSkewOdd (a.val / 2) :=
    funext fun x ↦ by rw [goeSkewBasis_def]; split_ifs <;> rfl
  have hfun_b : goeSkewBasis m b =
      if b.val % 2 = 0 then goeSkewEven (b.val / 2) else goeSkewOdd (b.val / 2) :=
    funext fun x ↦ by rw [goeSkewBasis_def]; split_ifs <;> rfl
  rw [hfun_a, hfun_b, goeSymplecticMatrix_def]
  by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
  · simp [ha, hb, skewInner_goeSkewEven_even]
  · have hb1 : b.val % 2 = 1 := by omega
    simp [ha, hb1, skewInner_goeSkewEven_odd]
  · have ha1 : a.val % 2 = 1 := by omega
    simp [ha1, hb, skewInner_goeSkewOdd_even]
  · have ha1 : a.val % 2 = 1 := by omega
    have hb1 : b.val % 2 = 1 := by omega
    simp [ha1, hb1, skewInner_goeSkewOdd_odd]

private lemma exists_const_goeOrderedPDFReal_eq_det (m : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x : Fin (2 * m) → ℝ, StrictAnti x →
      goeOrderedPDFReal (2 * m) x =
        c * (Matrix.of fun a b : Fin (2 * m) ↦ goeSkewBasis m a (x b)).det := by
  let L₁ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := fun k l ↦
    ((Polynomial.hermite k.val).coeff l.val : ℝ) * (Real.sqrt 2) ^ l.val /
      Real.sqrt ((k.val.factorial : ℝ) * Real.sqrt Real.pi)
  have hL₁_tri : L₁.IsLowerTriangular := fun k l hkl ↦ by
    dsimp only [L₁]
    have hdeg : (Polynomial.hermite k.val).natDegree < l.val := by
      rw [Polynomial.natDegree_hermite]; exact hkl
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]; simp
  have hL₁_det : L₁.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ hL₁_tri]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    simp only [L₁, Polynomial.coeff_hermite_self, Int.cast_one, one_mul]
    exact div_ne_zero (pow_ne_zero _ (Real.sqrt_pos.mpr two_pos).ne')
      (TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero k.val)
  have hL₁_eval : ∀ (k : Fin (2 * m)) (u : ℝ),
      TauCeti.hermiteFunction k.val u =
        (∑ l : Fin (2 * m), L₁ k l * u ^ l.val) * Real.exp (-(u ^ 2 / 2)) := fun k u ↦ by
    rw [TauCeti.hermiteFunction_def]
    have hpoly : (aeval (u * Real.sqrt 2) (Polynomial.hermite k.val) : ℝ) =
        ∑ l : Fin (2 * m),
          ((Polynomial.hermite k.val).coeff l.val : ℝ) * (Real.sqrt 2) ^ l.val * u ^ l.val := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (f := algebraMap ℤ ℝ)
        (p := Polynomial.hermite k.val) (n := 2 * m)
        (by rw [Polynomial.natDegree_hermite]; exact k.isLt), ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [eq_intCast, mul_pow]; ring
    rw [hpoly, mul_div_right_comm, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [L₁]; ring
  let L₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := fun a k ↦
    if a.val % 2 = 0 then
      if k = a then 1 else 0
    else
      if k = a then -Real.sqrt (((a.val - 1 : ℕ) + 1 : ℝ) / 2)
      else if 2 ≤ a.val ∧ k.val = a.val - 2 then Real.sqrt (((a.val - 1 : ℕ) : ℝ) / 2)
      else 0
  have hL₂_tri : L₂.IsLowerTriangular := fun a k hak ↦ by
    dsimp only [L₂]
    have hne : k ≠ a := fun h ↦ by subst h; exact lt_irrefl _ hak
    have hne2 : ¬ (2 ≤ a.val ∧ k.val = a.val - 2) := fun h ↦ by
      have : a.val < k.val := hak; omega
    split_ifs <;> simp_all
  have hL₂_det : L₂.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ hL₂_tri]
    refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
    by_cases ha : a.val % 2 = 0
    · simp [L₂, ha]
    · simp only [L₂, ha, ↓reduceIte]
      exact neg_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hL₂_eval : ∀ (a : Fin (2 * m)) (u : ℝ),
      goeSkewBasis m a u = ∑ k : Fin (2 * m), L₂ a k * TauCeti.hermiteFunction k.val u := by
    intro a u
    rw [goeSkewBasis_def]
    by_cases ha : a.val % 2 = 0
    · simp only [ha, ↓reduceIte, goeSkewEven_def]
      rw [Finset.sum_eq_single a]
      · simp [L₂, ha, show 2 * (a.val / 2) = a.val by omega]
      · intro k _ hka; simp [L₂, ha, hka]
      · intro h; exact absurd (Finset.mem_univ a) h
    · simp only [ha, ↓reduceIte, goeSkewOdd_def, TauCeti.deriv_hermiteFunction]
      have ha1 : 2 * (a.val / 2) = a.val - 1 := by omega
      have ha2 : a.val - 1 + 1 = a.val := by omega
      rw [ha1, ha2]
      by_cases h2 : 2 ≤ a.val
      · let prev : Fin (2 * m) := ⟨a.val - 2, by omega⟩
        have hne : prev ≠ a := fun h ↦ by have := congrArg Fin.val h; dsimp [prev] at this; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase a).erase prev,
            L₂ a k * TauCeti.hermiteFunction k.val u = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hk1 : k ≠ prev := (Finset.mem_erase.mp hk).1
            have hk2 : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hkv : k.val ≠ a.val - 2 := fun hv ↦ hk1 (Fin.ext hv)
            simp [L₂, ha, hk2, hkv]
        rw [hrest, add_zero]
        simp only [L₂, ha, ↓reduceIte, hne, h2, prev, and_self,
          show a.val - 1 - 1 = a.val - 2 by omega]
        ring
      · have ha_eq : a.val = 1 := by omega
        rw [Finset.sum_eq_single a]
        · simp [L₂, ha_eq]
        · intro k _ hka; simp [L₂, ha, hka, h2]
        · intro h; exact absurd (Finset.mem_univ a) h
  let sgn : ℝ := ∏ i : Fin (2 * m), ∏ _j ∈ Finset.Ioi i, (-1 : ℝ)
  have hsgn_ne : sgn ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by norm_num
  refine ⟨((goeOrderedNormalizingConst (2 * m))⁻¹ * sgn⁻¹) * (L₂.det * L₁.det)⁻¹,
    mul_ne_zero (mul_ne_zero (inv_ne_zero (goeOrderedNormalizingConst_pos _).ne')
      (inv_ne_zero hsgn_ne)) (inv_ne_zero (mul_ne_zero hL₂_det hL₁_det)), fun x hx ↦ ?_⟩
  have hmat : (Matrix.of fun a b : Fin (2 * m) ↦ goeSkewBasis m a (x b)) =
      L₂ * L₁ * (Matrix.vandermonde x)ᵀ * Matrix.diagonal (fun b ↦ Real.exp (-(x b ^ 2 / 2))) := by
    ext a b
    rw [Matrix.mul_diagonal]
    simp only [Matrix.of_apply, hL₂_eval a (x b), hL₁_eval, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.vandermonde_apply]
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hdet_eq : (Matrix.of fun a b : Fin (2 * m) ↦ goeSkewBasis m a (x b)).det =
      L₂.det * L₁.det * (sgn * twVdmProd₁ x) *
        Real.exp (-(∑ b : Fin (2 * m), x b ^ 2) / 2) := by
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_vandermonde, Matrix.det_diagonal, ← Real.exp_sum]
    have hexp : ∑ b : Fin (2 * m), -(x b ^ 2 / 2) = -(∑ b : Fin (2 * m), x b ^ 2) / 2 := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_div]; ring
    have hvand : ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, (x j - x i) = sgn * twVdmProd₁ x := by
      rw [twVdmProd_def, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hlt : x j < x i := hx (Finset.mem_Ioi.mp hj)
      rw [abs_of_pos (sub_pos.mpr hlt)]; ring
    rw [hexp, hvand]
  have hx_mem : x ∈ goeOrderedChamber (2 * m) := by rw [goeOrderedChamber_def]; exact hx
  rw [goeOrderedPDFReal_of_mem (2 * m) hx_mem, hdet_eq]
  field_simp [hsgn_ne, hL₂_det, hL₁_det]

/-- Reduction of the even-`N = 2m` GOE maximum eigenvalue CDF squared to the determinant of
`J_{2m}ᵀ * A_{Iic t}`. -/
theorem goe_even_cdf_sq_eq_det_symplectic (m : ℕ) (t : ℝ) :
    ((gaussianMatrixMeasure (2 * m)).real
        {g | ∀ i : Fin (2 * m), goeOrderedEigenvalues (2 * m) g i ≤ t}) ^ 2 =
      ((goeSymplecticMatrix m)ᵀ * Matrix.of fun a b : Fin (2 * m) ↦
        ∫ x in Iic t, ∫ y in Iic t,
          goeSkewBasis m a x * goeSkewBasis m b y * skewSign (x - y)).det := by
  obtain ⟨c, _, hc⟩ := exists_const_goeOrderedPDFReal_eq_det m
  let B : Set (Fin (2 * m) → ℝ) := {x | ∀ i : Fin (2 * m), x i ≤ t}
  have hBm : MeasurableSet B := by
    have : B = Set.univ.pi (fun _ : Fin (2 * m) ↦ Iic t) := by ext x; simp [B, Pi.le_def]
    rw [this]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have hint_univ : ∫ x : Fin (2 * m) → ℝ, goeOrderedPDFReal (2 * m) x ∂volume = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (goeOrderedPDFReal_nonneg (2 * m)))
      (measurable_goeOrderedPDFReal (2 * m)).aestronglyMeasurable]
    simp_rw [← goeOrderedPDF_def]
    rw [lintegral_goeOrderedPDF_eq_one (2 * m), ENNReal.toReal_one]
  have hprob : (gaussianMatrixMeasure (2 * m)).real
      {g | ∀ i : Fin (2 * m), goeOrderedEigenvalues (2 * m) g i ≤ t} =
      ∫ x in {x : Fin (2 * m) → ℝ | StrictAnti x ∧ ∀ i, x i ∈ Iic t},
        goeOrderedPDFReal (2 * m) x ∂volume := by
    have hmeas_eq : (gaussianMatrixMeasure (2 * m))
        {g | ∀ i : Fin (2 * m), goeOrderedEigenvalues (2 * m) g i ≤ t} =
        ((gaussianMatrixMeasure (2 * m)).map (goeOrderedEigenvalues (2 * m))) B := by
      rw [Measure.map_apply (measurable_goeOrderedEigenvalues (2 * m)) hBm]; rfl
    rw [Measure.real, hmeas_eq, law_goeOrderedEigenvalues_eq_withDensity (2 * m),
      withDensity_apply _ hBm]
    have htoReal : (∫⁻ x in B, goeOrderedPDF (2 * m) x ∂volume).toReal =
        ∫ x in B, goeOrderedPDFReal (2 * m) x ∂volume := by
      simp_rw [goeOrderedPDF_def]
      exact (integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall (goeOrderedPDFReal_nonneg (2 * m)))
        (measurable_goeOrderedPDFReal (2 * m)).aestronglyMeasurable).symm
    rw [htoReal]
    have hset : {x : Fin (2 * m) → ℝ | StrictAnti x ∧ ∀ i, x i ∈ Iic t} =
        goeOrderedChamber (2 * m) ∩ B := by ext x; simp [goeOrderedChamber_def, B]
    rw [hset, ← integral_indicator hBm,
      ← integral_indicator ((measurableSet_goeOrderedChamber (2 * m)).inter hBm)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ goeOrderedChamber (2 * m)
    · by_cases hxb : x ∈ B <;> simp [hx, hxb]
    · by_cases hxb : x ∈ B <;> simp [hx, hxb]
  have heval_set : ∀ (S : Set ℝ) (hS : MeasurableSet S),
      ∫ x in {x : Fin (2 * m) → ℝ | StrictAnti x ∧ ∀ i, x i ∈ S},
          goeOrderedPDFReal (2 * m) x ∂volume =
        c * (2 : ℝ) ^ m * twPfaff (Matrix.of fun a b : Fin (2 * m) ↦
          ∫ x in S, ∫ y in S, goeSkewBasis m a x * goeSkewBasis m b y * skewSign (x - y)) := by
    intro S hS
    have hD : MeasurableSet {x : Fin (2 * m) → ℝ | StrictAnti x ∧ ∀ i, x i ∈ S} := by
      rw [show {x : Fin (2 * m) → ℝ | StrictAnti x ∧ ∀ i, x i ∈ S} =
        goeOrderedChamber (2 * m) ∩ Set.univ.pi (fun _ : Fin (2 * m) ↦ S) by
        ext x; simp [goeOrderedChamber_def]]
      exact (measurableSet_goeOrderedChamber (2 * m)).inter (MeasurableSet.univ_pi fun _ ↦ hS)
    have hcongr : ∫ x in {x : Fin (2 * m) → ℝ | StrictAnti x ∧ ∀ i, x i ∈ S},
          goeOrderedPDFReal (2 * m) x ∂volume =
        ∫ x in {x : Fin (2 * m) → ℝ | StrictAnti x ∧ ∀ i, x i ∈ S},
          c * (Matrix.of fun a b : Fin (2 * m) ↦ goeSkewBasis m a (x b)).det ∂volume :=
      setIntegral_congr_fun hD fun x hx ↦ hc x hx.1
    rw [hcongr, integral_const_mul,
      integral_det_strictAnti_eq_pfaffian hS (integrable_goeSkewBasis m), mul_assoc]
  have hnorm_eq : (c * (2 : ℝ) ^ m) ^ 2 = 1 := by
    have hu := heval_set Set.univ MeasurableSet.univ
    have hsub_u : {x : Fin (2 * m) → ℝ | StrictAnti x ∧ ∀ i, x i ∈ (Set.univ : Set ℝ)} =
        goeOrderedChamber (2 * m) := by ext x; simp [goeOrderedChamber_def]
    have hlhs : ∫ x in goeOrderedChamber (2 * m), goeOrderedPDFReal (2 * m) x ∂volume = 1 := by
      rw [← integral_indicator (measurableSet_goeOrderedChamber (2 * m))]
      have hpt : (goeOrderedChamber (2 * m)).indicator (goeOrderedPDFReal (2 * m)) =
          goeOrderedPDFReal (2 * m) := funext fun x ↦ by
        by_cases hx : x ∈ goeOrderedChamber (2 * m) <;> simp [hx]
      rw [hpt, hint_univ]
    rw [hsub_u, hlhs] at hu
    have hmat_u : (Matrix.of fun a b : Fin (2 * m) ↦
        ∫ x in (Set.univ : Set ℝ), ∫ y in (Set.univ : Set ℝ),
          goeSkewBasis m a x * goeSkewBasis m b y * skewSign (x - y)) =
        goeSymplecticMatrix m := by
      ext a b; simp only [Matrix.of_apply, Measure.restrict_univ]
      exact integral_skewSign_goeSkewBasis_univ m a b
    rw [hmat_u] at hu
    have hskewJ : ∀ i j : Fin (2 * m), goeSymplecticMatrix m j i = -goeSymplecticMatrix m i j := by
      intro i j
      by_cases h : j = pairSwapEquiv m i
      · subst h
        have hi : i = pairSwapEquiv m (pairSwapEquiv m i) :=
          (Equiv.symm_apply_apply (pairSwapEquiv m) i).symm
        rw [show goeSymplecticMatrix m (pairSwapEquiv m i) i =
            goeSymplecticMatrix m (pairSwapEquiv m i) (pairSwapEquiv m (pairSwapEquiv m i)) by
          rw [← hi], goeSymplecticMatrix_apply_eq_pairSwap, goeSymplecticMatrix_apply_eq_pairSwap]
        dsimp only [pairSwapEquiv]; by_cases h0 : i.val % 2 = 0
        · simp [h0, show ¬((i.val + 1) % 2 = 0) by omega]
        · simp [h0, show (i.val - 1) % 2 = 0 by omega]
      · have h' : i ≠ pairSwapEquiv m j := fun hi ↦ h (by
          rw [hi]; exact (Equiv.symm_apply_apply (pairSwapEquiv m) j).symm)
        rw [goeSymplecticMatrix_apply_ne_pairSwap h, goeSymplecticMatrix_apply_ne_pairSwap h',
          neg_zero]
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hu
    rw [one_pow, mul_pow, twPfaff_sq_eq_det _ hskewJ, goeSymplecticMatrix_det, mul_one] at hsq
    exact hsq.symm
  let At : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun a b ↦
    ∫ x in Iic t, ∫ y in Iic t, goeSkewBasis m a x * goeSkewBasis m b y * skewSign (x - y)
  have hskewAt : ∀ i j : Fin (2 * m), At j i = -At i j := fun i j ↦
    integral_skewSign_swap measurableSet_Iic
      (integrable_goeSkewBasis m i) (integrable_goeSkewBasis m j)
  rw [hprob, heval_set (Iic t) measurableSet_Iic, mul_pow, hnorm_eq, one_mul,
    twPfaff_sq_eq_det At hskewAt, Matrix.det_mul, Matrix.det_transpose,
    goeSymplecticMatrix_det, one_mul]

/-! ### Part 3: Exponentially gauged `2 × 2` block factorization on `twBlockMeas₁ 0` -/

private lemma measurable_skewSign_fn : Measurable skewSign := by
  have h : skewSign = fun x : ℝ ↦
      if 0 < x then (1 / 2 : ℝ) else if x < 0 then -(1 / 2 : ℝ) else 0 :=
    funext skewSign_def
  rw [h]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma abs_pow_mul_exp_neg_quarter_sq_le (k : ℕ) (u : ℝ) :
    |u| ^ k * Real.exp (-(u ^ 2 / 4)) ≤ 1 + (4 : ℝ) ^ k * (k.factorial : ℝ) := by
  by_cases h1 : |u| ≤ 1
  · have hpow : |u| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg u) h1
    have hexp : Real.exp (-(u ^ 2 / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
    have hmul : |u| ^ k * Real.exp (-(u ^ 2 / 4)) ≤ 1 := by nlinarith [Real.exp_pos (-(u ^ 2 / 4))]
    have hpos : (0 : ℝ) ≤ (4 : ℝ) ^ k * (k.factorial : ℝ) := by positivity
    linarith
  · push Not at h1
    have hle : |u| ^ k ≤ (u ^ 2) ^ k := by
      have hsq : |u| ≤ u ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
      exact pow_le_pow_left₀ (abs_nonneg u) hsq k
    have hexp_ge : (u ^ 2 / 4) ^ k / (k.factorial : ℝ) ≤ Real.exp (u ^ 2 / 4) :=
      Real.pow_div_factorial_le_exp (u ^ 2 / 4) (by positivity) k
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hu2k : (u ^ 2) ^ k ≤ (4 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (u ^ 2 / 4) := by
      have hdiv : (u ^ 2 / 4) ^ k = (u ^ 2) ^ k / (4 : ℝ) ^ k := div_pow _ _ _
      rw [hdiv] at hexp_ge
      have h1' : (u ^ 2) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ)) ≤ Real.exp (u ^ 2 / 4) := by
        rw [← div_div]; exact hexp_ge
      have h2' := (div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ k * (k.factorial : ℝ))).mp h1'
      linarith
    have hprod : |u| ^ k * Real.exp (-(u ^ 2 / 4)) ≤ (4 : ℝ) ^ k * (k.factorial : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right (hle.trans hu2k) (Real.exp_pos (-(u ^ 2 / 4))).le
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    linarith

private lemma exists_bound_exp_two_mul_hermiteFunction (n : ℕ) (t : ℝ) :
    ∃ C > 0, ∀ x : ℝ, Real.exp (2 * x) * |TauCeti.hermiteFunction n (x + t)| ≤ C := by
  let P : ℝ[X] := (Polynomial.hermite n).map (Int.castRingHom ℝ)
  let M : ℝ := ∑ k ∈ Finset.range (n + 1),
    |P.coeff k| * (Real.sqrt 2) ^ k * (1 + (4 : ℝ) ^ k * (k.factorial : ℝ))
  let C : ℝ := Real.exp (-2 * t + 4) * (M + 1) /
    Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)
  refine ⟨C, div_pos (mul_pos (Real.exp_pos _) (by
    have hM : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ by positivity
    linarith)) (TauCeti.sqrt_factorial_mul_sqrt_pi_pos n), fun x ↦ ?_⟩
  set u := x + t
  have hu : 2 * x - u ^ 2 / 2 ≤ -2 * t + 4 - u ^ 2 / 4 := by
    have : 2 * x - u ^ 2 / 2 - (-2 * t + 4 - u ^ 2 / 4) = -((u / 2 - 2) ^ 2) := by
      dsimp only [u]; ring
    linarith [sq_nonneg (u / 2 - 2)]
  have hexp_le : Real.exp (2 * x) * Real.exp (-(u ^ 2 / 2)) ≤
      Real.exp (-2 * t + 4) * Real.exp (-(u ^ 2 / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpoly : |(aeval (u * Real.sqrt 2) (Polynomial.hermite n) : ℝ)| *
      Real.exp (-(u ^ 2 / 4)) ≤ M := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (f := algebraMap ℤ ℝ)
      (p := Polynomial.hermite n) (n := n + 1) (by rw [Polynomial.natDegree_hermite]; omega)]
    calc |∑ k ∈ Finset.range (n + 1),
            ((Polynomial.hermite n).coeff k : ℝ) * (u * Real.sqrt 2) ^ k| *
          Real.exp (-(u ^ 2 / 4))
        ≤ (∑ k ∈ Finset.range (n + 1),
            |((Polynomial.hermite n).coeff k : ℝ) * (u * Real.sqrt 2) ^ k|) *
          Real.exp (-(u ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
      _ = ∑ k ∈ Finset.range (n + 1),
            |P.coeff k| * (Real.sqrt 2) ^ k * (|u| ^ k * Real.exp (-(u ^ 2 / 4))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_pow, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), mul_pow]
          simp only [P, Polynomial.coeff_map, eq_intCast]; ring
      _ ≤ M := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (abs_pow_mul_exp_neg_quarter_sq_le k u) (by positivity)
  rw [TauCeti.hermiteFunction_def, abs_div, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (TauCeti.sqrt_factorial_mul_sqrt_pi_pos n),
    mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (TauCeti.sqrt_factorial_mul_sqrt_pi_pos n).le
  calc Real.exp (2 * x) * (|(aeval (u * Real.sqrt 2) (Polynomial.hermite n) : ℝ)| *
          Real.exp (-(u ^ 2 / 2)))
      = |(aeval (u * Real.sqrt 2) (Polynomial.hermite n) : ℝ)| *
          (Real.exp (2 * x) * Real.exp (-(u ^ 2 / 2))) := by ring
    _ ≤ |(aeval (u * Real.sqrt 2) (Polynomial.hermite n) : ℝ)| *
          (Real.exp (-2 * t + 4) * Real.exp (-(u ^ 2 / 4))) :=
        mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
    _ = Real.exp (-2 * t + 4) *
          (|(aeval (u * Real.sqrt 2) (Polynomial.hermite n) : ℝ)| * Real.exp (-(u ^ 2 / 4))) := by
        ring
    _ ≤ Real.exp (-2 * t + 4) * (M + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

private lemma exists_bound_exp_two_mul_goeSkewBasis (m : ℕ) (a : Fin (2 * m)) (t : ℝ) :
    ∃ C > 0, ∀ x : ℝ, Real.exp (2 * x) * |goeSkewBasis m a (x + t)| ≤ C := by
  by_cases ha : a.val % 2 = 0
  · obtain ⟨C, hC, hbd⟩ := exists_bound_exp_two_mul_hermiteFunction (2 * (a.val / 2)) t
    exact ⟨C, hC, fun x ↦ by simpa [goeSkewBasis_def, ha, goeSkewEven_def] using hbd x⟩
  · obtain ⟨C₁, hC₁, hbd₁⟩ := exists_bound_exp_two_mul_hermiteFunction (2 * (a.val / 2) - 1) t
    obtain ⟨C₂, hC₂, hbd₂⟩ := exists_bound_exp_two_mul_hermiteFunction (2 * (a.val / 2) + 1) t
    let c₁ := Real.sqrt (((2 * (a.val / 2) : ℕ) : ℝ) / 2)
    let c₂ := Real.sqrt ((((2 * (a.val / 2) : ℕ) : ℝ) + 1) / 2)
    refine ⟨c₁ * C₁ + c₂ * C₂ + 1, by positivity, fun x ↦ ?_⟩
    rw [goeSkewBasis_def, ite_eq_right ha, goeSkewOdd_def, TauCeti.deriv_hermiteFunction]
    have htri : |c₁ * TauCeti.hermiteFunction (2 * (a.val / 2) - 1) (x + t) -
          c₂ * TauCeti.hermiteFunction (2 * (a.val / 2) + 1) (x + t)| ≤
        c₁ * |TauCeti.hermiteFunction (2 * (a.val / 2) - 1) (x + t)| +
          c₂ * |TauCeti.hermiteFunction (2 * (a.val / 2) + 1) (x + t)| := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := mul_le_mul_of_nonneg_left htri (Real.exp_pos (2 * x)).le
    have h2 : Real.exp (2 * x) *
        (c₁ * |TauCeti.hermiteFunction (2 * (a.val / 2) - 1) (x + t)| +
          c₂ * |TauCeti.hermiteFunction (2 * (a.val / 2) + 1) (x + t)|) ≤ c₁ * C₁ + c₂ * C₂ := by
      have hb1 := mul_le_mul_of_nonneg_left (hbd₁ x)
        (Real.sqrt_nonneg (((2 * (a.val / 2) : ℕ) : ℝ) / 2))
      have hb2 := mul_le_mul_of_nonneg_left (hbd₂ x)
        (Real.sqrt_nonneg ((((2 * (a.val / 2) : ℕ) : ℝ) + 1) / 2))
      linarith
    linarith

private lemma abs_skewEps_le_half_integral {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    |skewEps f x| ≤ (1 / 2 : ℝ) * ∫ y : ℝ, |f y| := by
  rw [skewEps_eq_integral_skewSign hf]
  calc |∫ y : ℝ, skewSign (x - y) * f y|
      ≤ ∫ y : ℝ, |skewSign (x - y) * f y| := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y : ℝ ↦ skewSign (x - y) * f y)
    _ ≤ ∫ y : ℝ, (1 / 2 : ℝ) * |f y| := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hf.abs.const_mul _) (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [skewSign_def]; split_ifs <;> norm_num
    _ = (1 / 2 : ℝ) * ∫ y : ℝ, |f y| := integral_const_mul _ _

private lemma skewEps_sub_Ioi_eq_half_Iic {f : ℝ → ℝ} (hf : Integrable f volume) {t x : ℝ}
    (hx : 0 < x) :
    skewEps f (x + t) - ∫ z in Ioi (0 : ℝ), skewSign (x - z) * f (z + t) =
      (1 / 2 : ℝ) * ∫ y in Iic t, f y := by
  have hint_prod : Integrable (fun y : ℝ ↦ skewSign (x + t - y) * f y) volume := by
    refine (hf.abs.const_mul (1 / 2 : ℝ)).mono'
      (((measurable_skewSign_fn.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
        hf.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [skewSign_def]; split_ifs <;> norm_num
  rw [skewEps_eq_integral_skewSign hf,
    ← integral_add_compl (measurableSet_Iic (a := t)) hint_prod, Set.compl_Iic]
  have hIic : ∫ y in Iic t, skewSign (x + t - y) * f y = (1 / 2 : ℝ) * ∫ y in Iic t, f y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun y hy ↦ ?_
    have hpos : 0 < x + t - y := by linarith [Set.mem_Iic.mp hy]
    rw [skewSign_def, ite_eq_left hpos]
  have hIoi : ∫ y in Ioi t, skewSign (x + t - y) * f y =
      ∫ z in Ioi (0 : ℝ), skewSign (x - z) * f (z + t) := by
    rw [← (measurePreserving_add_right_Ioi t).integral_comp
      (MeasurableEquiv.addRight t).measurableEmbedding (fun y ↦ skewSign (x + t - y) * f y)]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    congr 2; ring
  rw [hIic, hIoi]; ring

private lemma skewSign_Iic_decomp {f g : ℝ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) (t : ℝ) :
    (∫ x : ℝ, ∫ y : ℝ, f x * g y * skewSign (x - y)) -
        (∫ x in Iic t, ∫ y in Iic t, f x * g y * skewSign (x - y)) =
      ∫ x in Ioi (0 : ℝ),
        (f (x + t) * ((1 / 2 : ℝ) * ∫ y in Iic t, g y) - skewEps f (x + t) * g (x + t)) := by
  let H : ℝ × ℝ → ℝ := fun p ↦ f p.1 * g p.2 * skewSign (p.1 - p.2)
  have hH_int : Integrable H (volume.prod volume) := by
    refine ((hf.abs.mul_prod hg.abs).const_mul (1 / 2 : ℝ)).mono'
      (((hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd).mul
        (measurable_skewSign_fn.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable))
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hs : |skewSign (p.1 - p.2)| ≤ 1 / 2 := by rw [skewSign_def]; split_ifs <;> norm_num
    calc |f p.1| * |g p.2| * |skewSign (p.1 - p.2)|
        ≤ |f p.1| * |g p.2| * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (1 / 2 : ℝ) * (|f p.1| * |g p.2|) := by ring
  have hH_on : ∀ (A B : Set ℝ), Integrable H ((volume.restrict A).prod (volume.restrict B)) :=
    fun A B ↦ by rw [Measure.prod_restrict]; exact hH_int.integrableOn
  have hsplit_y : ∫ p : ℝ × ℝ, H p ∂(volume.prod volume) =
      (∫ p in (Set.univ : Set ℝ) ×ˢ Iic t, H p ∂(volume.prod volume)) +
        ∫ p in (Set.univ : Set ℝ) ×ˢ Ioi t, H p ∂(volume.prod volume) := by
    have hdisj : Disjoint ((Set.univ : Set ℝ) ×ˢ Iic t) ((Set.univ : Set ℝ) ×ˢ Ioi t) :=
      Set.disjoint_prod.mpr (Or.inr (Set.Iic_disjoint_Ioi le_rfl))
    have hunion : ((Set.univ : Set ℝ) ×ˢ Iic t) ∪ ((Set.univ : Set ℝ) ×ˢ Ioi t) = Set.univ := by
      ext ⟨x, y⟩; simp [le_or_gt]
    rw [← setIntegral_union hdisj (MeasurableSet.univ.prod measurableSet_Ioi)
      hH_int.integrableOn hH_int.integrableOn, hunion, setIntegral_univ]
  have hsplit_x : ∫ p in (Set.univ : Set ℝ) ×ˢ Iic t, H p ∂(volume.prod volume) =
      (∫ p in Iic t ×ˢ Iic t, H p ∂(volume.prod volume)) +
        ∫ p in Ioi t ×ˢ Iic t, H p ∂(volume.prod volume) := by
    have hdisj : Disjoint (Iic t ×ˢ Iic t) (Ioi t ×ˢ Iic t) :=
      Set.disjoint_prod.mpr (Or.inl (Set.Iic_disjoint_Ioi le_rfl))
    have hunion : (Iic t ×ˢ Iic t) ∪ (Ioi t ×ˢ Iic t) = (Set.univ : Set ℝ) ×ˢ Iic t := by
      ext ⟨x, y⟩; simp only [Set.mem_union, Set.mem_prod, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ,
        true_and]; exact ⟨fun h ↦ h.elim And.right And.right, fun hy ↦ by
        rcases le_or_gt x t with hx | hx
        · exact Or.inl ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hy⟩⟩
    rw [← setIntegral_union hdisj (measurableSet_Ioi.prod measurableSet_Iic)
      hH_int.integrableOn hH_int.integrableOn, hunion]
  have hIic_Iic : ∫ p in Iic t ×ˢ Iic t, H p ∂(volume.prod volume) =
      ∫ x in Iic t, ∫ y in Iic t, f x * g y * skewSign (x - y) := by
    rw [← Measure.prod_restrict, integral_prod _ (hH_on _ _)]
  have hIoi_Iic : ∫ p in Ioi t ×ˢ Iic t, H p ∂(volume.prod volume) =
      ∫ x in Ioi t, f x * ((1 / 2 : ℝ) * ∫ y in Iic t, g y) := by
    rw [← Measure.prod_restrict, integral_prod _ (hH_on _ _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hpt : ∫ y in Iic t, f x * g y * skewSign (x - y) =
        ∫ y in Iic t, (f x * (1 / 2 : ℝ)) * g y :=
      setIntegral_congr_fun measurableSet_Iic fun y hy ↦ by
        have hpos : 0 < x - y :=
          sub_pos.mpr (lt_of_le_of_lt (Set.mem_Iic.mp hy) (Set.mem_Ioi.mp hx))
        rw [skewSign_def, ite_eq_left hpos]; ring
    rw [hpt, integral_const_mul]; ring
  have huniv_Ioi : ∫ p in (Set.univ : Set ℝ) ×ˢ Ioi t, H p ∂(volume.prod volume) =
      ∫ y in Ioi t, -(skewEps f y * g y) := by
    rw [← Measure.prod_restrict, integral_prod_symm _ (hH_on _ _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [Measure.restrict_univ, skewEps_eq_integral_skewSign hf, ← integral_mul_const,
      ← integral_neg]
    congr 1; funext x
    dsimp only [H]
    rw [show x - y = -(y - x) by ring, skewSign_neg]; ring
  have h1_int : Integrable (fun x : ℝ ↦ f x * ((1 / 2 : ℝ) * ∫ y in Iic t, g y))
      (volume.restrict (Ioi t)) := hf.integrableOn.mul_const _
  have h2_int : Integrable (fun y : ℝ ↦ -(skewEps f y * g y)) (volume.restrict (Ioi t)) := by
    have hraw := (hH_on Set.univ (Ioi t)).integral_prod_right
    refine hraw.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only [H]
    rw [Measure.restrict_univ, skewEps_eq_integral_skewSign hf, ← integral_mul_const,
      ← integral_neg]
    congr 1; funext x
    rw [show x - y = -(y - x) by ring, skewSign_neg]; ring
  rw [← integral_prod _ hH_int, hsplit_y, hsplit_x, hIic_Iic, hIoi_Iic, huniv_Ioi]
  have hsum : (∫ x in Ioi t, f x * ((1 / 2 : ℝ) * ∫ y in Iic t, g y)) +
      (∫ y in Ioi t, -(skewEps f y * g y)) =
      ∫ x in Ioi t, (f x * ((1 / 2 : ℝ) * ∫ y in Iic t, g y) - skewEps f x * g x) := by
    rw [← integral_add h1_int h2_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  have hshift : ∫ x in Ioi t, (f x * ((1 / 2 : ℝ) * ∫ y in Iic t, g y) - skewEps f x * g x) =
      ∫ x in Ioi (0 : ℝ),
        (f (x + t) * ((1 / 2 : ℝ) * ∫ y in Iic t, g y) - skewEps f (x + t) * g (x + t)) :=
    ((measurePreserving_add_right_Ioi t).integral_comp
      (MeasurableEquiv.addRight t).measurableEmbedding
      (fun x ↦ f x * ((1 / 2 : ℝ) * ∫ y in Iic t, g y) - skewEps f x * g x)).symm
  linarith

private lemma sum_goeSymplecticMatrix_transpose_mul {m : ℕ} (a : Fin (2 * m))
    (F : Fin (2 * m) → ℝ) :
    ∑ d : Fin (2 * m), (goeSymplecticMatrix m)ᵀ a d * F d =
      (if a.val % 2 = 0 then (-1 : ℝ) else 1) * F (pairSwapEquiv m a) := by
  let c := pairSwapEquiv m a
  have hc_inv : pairSwapEquiv m c = a := Equiv.symm_apply_apply (pairSwapEquiv m) a
  rw [Finset.sum_eq_single c]
  · simp only [Matrix.transpose_apply]
    rw [show goeSymplecticMatrix m c a = goeSymplecticMatrix m c (pairSwapEquiv m c) by
        rw [hc_inv], goeSymplecticMatrix_apply_eq_pairSwap, pairSwapEquiv_val]
    by_cases ha : a.val % 2 = 0
    · simp [ha, show ¬((a.val + 1) % 2 = 0) by omega]; rfl
    · simp [ha, show (a.val - 1) % 2 = 0 by omega]; rfl
  · intro d _ hne
    have hne' : a ≠ pairSwapEquiv m d := fun h ↦ hne ((Equiv.eq_symm_apply _).mpr h.symm)
    simp only [Matrix.transpose_apply, goeSymplecticMatrix_apply_ne_pairSwap hne', zero_mul]
  · intro h; exact absurd (Finset.mem_univ c) h

private def goeSkewDual (m : ℕ) (a : Fin (2 * m)) (x : ℝ) : ℝ :=
  (if a.val % 2 = 0 then (-1 : ℝ) else 1) * goeSkewBasis m (pairSwapEquiv m a) x

private lemma integrable_goeSkewDual (m : ℕ) (a : Fin (2 * m)) :
    Integrable (goeSkewDual m a) volume :=
  (integrable_goeSkewBasis m (pairSwapEquiv m a)).const_mul _

private lemma continuous_goeSkewDual (m : ℕ) (a : Fin (2 * m)) :
    Continuous (goeSkewDual m a) :=
  continuous_const.mul (continuous_goeSkewBasis m (pairSwapEquiv m a))

private lemma pairSwapEquiv_even {m : ℕ} (j : Fin m) :
    pairSwapEquiv m ⟨2 * j.val, by omega⟩ = ⟨2 * j.val + 1, by omega⟩ :=
  Fin.ext (by rw [pairSwapEquiv_val]; simp)

private lemma pairSwapEquiv_odd {m : ℕ} (j : Fin m) :
    pairSwapEquiv m ⟨2 * j.val + 1, by omega⟩ = ⟨2 * j.val, by omega⟩ :=
  Fin.ext (by rw [pairSwapEquiv_val]; simp)

private lemma goeSkewDual_even {m : ℕ} (j : Fin m) (x : ℝ) :
    goeSkewDual m ⟨2 * j.val, by omega⟩ x = -deriv (TauCeti.hermiteFunction (2 * j.val)) x := by
  rw [goeSkewDual, pairSwapEquiv_even, goeSkewBasis_odd, goeSkewOdd_def]; simp

private lemma goeSkewDual_odd {m : ℕ} (j : Fin m) (x : ℝ) :
    goeSkewDual m ⟨2 * j.val + 1, by omega⟩ x = TauCeti.hermiteFunction (2 * j.val) x := by
  rw [goeSkewDual, pairSwapEquiv_odd, goeSkewBasis_even, goeSkewEven_def]; simp

private lemma skewEps_goeSkewDual_even {m : ℕ} (j : Fin m) (x : ℝ) :
    skewEps (goeSkewDual m ⟨2 * j.val, by omega⟩) x = -TauCeti.hermiteFunction (2 * j.val) x := by
  have hfun : goeSkewDual m ⟨2 * j.val, by omega⟩ =
      fun y ↦ -deriv (TauCeti.hermiteFunction (2 * j.val)) y := funext (goeSkewDual_even j)
  rw [hfun, skewEps_def, integral_neg, integral_neg]
  have h := skewEps_deriv_hermiteFunction (2 * j.val) x
  rw [skewEps_def] at h; linarith

private lemma skewEps_goeSkewDual_odd {m : ℕ} (j : Fin m) (x : ℝ) :
    skewEps (goeSkewDual m ⟨2 * j.val + 1, by omega⟩) x = hermiteEps (2 * j.val) x := by
  have hfun : goeSkewDual m ⟨2 * j.val + 1, by omega⟩ = TauCeti.hermiteFunction (2 * j.val) :=
    funext (goeSkewDual_odd j)
  rw [hfun, hermiteEps_def]

private lemma sum_fin_two_mul {m : ℕ} (F : Fin (2 * m) → ℝ) :
    ∑ a : Fin (2 * m), F a =
      ∑ j : Fin m, (F ⟨2 * j.val, by omega⟩ + F ⟨2 * j.val + 1, by omega⟩) := by
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    { toFun := Sum.elim (fun k ↦ ⟨2 * k.val, by omega⟩) (fun k ↦ ⟨2 * k.val + 1, by omega⟩)
      invFun := fun a ↦ if h : a.val % 2 = 0 then Sum.inl ⟨a.val / 2, by omega⟩
        else Sum.inr ⟨a.val / 2, by omega⟩
      left_inv := fun s ↦ by cases s with
        | inl k => simp
        | inr k => simp [show (2 * k.val + 1) / 2 = k.val by omega]
      right_inv := fun a ↦ by dsimp; split_ifs <;> exact Fin.ext (by dsimp; omega) }
  rw [← Fintype.sum_equiv e (fun s ↦ F (e s)) F (fun _ ↦ rfl), Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  rfl

private lemma fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by omega

private lemma integral_blockMeasure_eq_add {s : ℝ} {h : ℝ × Fin 2 → ℝ}
    (h0 : Integrable (fun x ↦ h (x, 0)) (volume.restrict (Ioi s)))
    (h1 : Integrable (fun x ↦ h (x, 1)) (volume.restrict (Ioi s))) :
    ∫ p, h p ∂twBlockMeas₁ s =
      (∫ x in Ioi s, h (x, 0)) + ∫ x in Ioi s, h (x, 1) := by
  have hint : Integrable h ((volume.restrict (Ioi s)).prod Measure.count) := by
    refine ⟨?_, ?_⟩
    · have hfin : ∀ c : Fin 2, AEStronglyMeasurable (fun x ↦ h (x, c))
          (volume.restrict (Ioi s)) := fun c ↦ by
        rcases fin2_cases c with rfl | rfl
        · exact h0.1
        · exact h1.1
      have hmeas : ∀ c : Fin 2, AEStronglyMeasurable
          (fun p : ℝ × Fin 2 ↦ if p.2 = c then h (p.1, c) else 0)
          ((volume.restrict (Ioi s)).prod Measure.count) := fun c ↦ by
        refine ((hfin c).comp_fst.indicator
          (measurable_snd (measurableSet_singleton c))).congr
          (Eventually.of_forall fun p ↦ by simp [Set.indicator])
      refine ((hmeas 0).add (hmeas 1)).congr (Eventually.of_forall fun ⟨x, c⟩ ↦ ?_)
      rcases fin2_cases c with rfl | rfl <;> simp
    · rw [HasFiniteIntegral, lintegral_prod]
      · simp_rw [lintegral_fintype, Fin.sum_univ_two, Measure.count_singleton, mul_one]
        rw [lintegral_add_left' h0.aestronglyMeasurable.eNorm]
        exact ENNReal.add_lt_top.mpr ⟨h0.2, h1.2⟩
      · have hfin : ∀ c : Fin 2, AEMeasurable (fun x ↦ ‖h (x, c)‖ₑ)
            (volume.restrict (Ioi s)) := fun c ↦ by
          rcases fin2_cases c with rfl | rfl
          · exact h0.1.eNorm
          · exact h1.1.eNorm
        have hmeas : ∀ c : Fin 2, AEMeasurable
            (fun p : ℝ × Fin 2 ↦ if p.2 = c then ‖h (p.1, c)‖ₑ else 0)
            ((volume.restrict (Ioi s)).prod Measure.count) := fun c ↦ by
          refine ((hfin c).comp_fst.indicator
            (measurable_snd (measurableSet_singleton c))).congr
            (Eventually.of_forall fun p ↦ by simp [Set.indicator])
        refine ((hmeas 0).add (hmeas 1)).congr (Eventually.of_forall fun ⟨x, c⟩ ↦ ?_)
        rcases fin2_cases c with rfl | rfl <;> simp
  rw [twBlockMeas_def₁, integral_prod _ hint]
  have hsum : ∀ x : ℝ, ∫ c : Fin 2, h (x, c) ∂Measure.count = h (x, 0) + h (x, 1) := fun x ↦ by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]; simp
  simp_rw [hsum]
  exact integral_add h0 h1

private lemma measureFredholmDet_blockMeasure_shift (t : ℝ)
    (K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ) :
    measureFredholmDet (twBlockMeas₁ t) K =
      measureFredholmDet (twBlockMeas₁ 0)
        (fun p q ↦ K (p.1 + t, p.2) (q.1 + t, q.2)) := by
  rw [measureFredholmDet_def, measureFredholmDet_def]
  congr 1; funext k; congr 1
  rw [measureFredholmTerm_def, measureFredholmTerm_def]
  let e1 : (ℝ × Fin 2) ≃ᵐ (ℝ × Fin 2) :=
    (MeasurableEquiv.addRight t).prodCongr (MeasurableEquiv.refl _)
  let e : (Fin k → ℝ × Fin 2) ≃ᵐ (Fin k → ℝ × Fin 2) := MeasurableEquiv.piCongrRight fun _ ↦ e1
  have hmp : MeasurePreserving e
      (Measure.pi (fun _ : Fin k ↦ twBlockMeas₁ 0))
      (Measure.pi (fun _ : Fin k ↦ twBlockMeas₁ t)) := by
    refine ⟨e.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' Set.univ.pi s = Set.univ.pi (fun i ↦ e1 ⁻¹' (s i)) := by
      ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]; rfl
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.map_apply e1.measurable (hs i)]
    exact congrArg (fun μ ↦ μ (s i)) (measurePreserving_shift_blockMeasure t).map_eq
  exact (hmp.integral_comp' (fun x ↦ (Matrix.of fun i j ↦ K (x i) (x j)).det)).symm

private lemma det_symplectic_eq_fredholmDet_block (m : ℕ) (t : ℝ) :
    ((goeSymplecticMatrix m)ᵀ * Matrix.of fun a b : Fin (2 * m) ↦
        ∫ x in Iic t, ∫ y in Iic t,
          goeSkewBasis m a x * goeSkewBasis m b y * skewSign (x - y)).det =
      measureFredholmDet (twBlockMeas₁ t)
        (blockKernel2 (goeHermiteS m) (goeHermiteD m) (goeHermiteI m)) := by
  let γ : ℝ × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then Real.exp p.1 else Real.exp (-p.1)
  have hγ_pos : ∀ p : ℝ × Fin 2, 0 < γ p := fun p ↦ by
    dsimp only [γ]; split_ifs <;> exact Real.exp_pos _
  have hγ_ne : ∀ p : ℝ × Fin 2, γ p ≠ 0 := fun p ↦ (hγ_pos p).ne'
  let fRaw : Fin (2 * m) → (ℝ × Fin 2) → ℝ := fun a p ↦
    if p.2 = 0 then goeSkewBasis m a (p.1 + t) else (1 / 2 : ℝ) * ∫ y in Iic t, goeSkewBasis m a y
  let gRaw : Fin (2 * m) → (ℝ × Fin 2) → ℝ := fun a q ↦
    if q.2 = 0 then -(skewEps (goeSkewDual m a) (q.1 + t)) else goeSkewDual m a (q.1 + t)
  let fG : Fin (2 * m) → (ℝ × Fin 2) → ℝ := fun a p ↦ γ p * fRaw a p
  let gG : Fin (2 * m) → (ℝ × Fin 2) → ℝ := fun a q ↦ (γ q)⁻¹ * gRaw a q
  let Rraw : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun p q ↦ ∑ a : Fin (2 * m), fRaw a p * gRaw a q
  let Rg : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun p q ↦ ∑ a : Fin (2 * m), fG a p * gG a q
  let Lraw : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun p q ↦
    if p.2 = 1 ∧ q.2 = 0 then -skewSign (p.1 - q.1) else 0
  let Lg : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun p q ↦ γ p * Lraw p q * (γ q)⁻¹
  let K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ :=
    blockKernel2 (goeHermiteS m) (goeHermiteD m) (goeHermiteI m)
  let Kshift : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun p q ↦ K (p.1 + t, p.2) (q.1 + t, q.2)
  let Kg : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun p q ↦ γ p * Kshift p q * (γ q)⁻¹
  have hRg_eq : ∀ p q, Rg p q = γ p * Rraw p q * (γ q)⁻¹ := fun p q ↦ by
    simp only [Rg, Rraw, fG, gG, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hfG_bd : ∀ a : Fin (2 * m), ∃ C > 0, ∀ p : ℝ × Fin 2, |fG a p| ≤ C * Real.exp (-p.1) := by
    intro a
    obtain ⟨C₁, hC₁, hbd₁⟩ := exists_bound_exp_two_mul_goeSkewBasis m a t
    let C₂ : ℝ := |(1 / 2 : ℝ) * ∫ y in Iic t, goeSkewBasis m a y|
    refine ⟨C₁ + C₂ + 1, by positivity, fun ⟨x, c⟩ ↦ ?_⟩
    rcases fin2_cases c with rfl | rfl
    · simp only [fG, fRaw, γ, ↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 := mul_le_mul_of_nonneg_right (hbd₁ x) (Real.exp_pos (-x)).le
      have hexp : Real.exp (2 * x) * |goeSkewBasis m a (x + t)| * Real.exp (-x) =
          Real.exp x * |goeSkewBasis m a (x + t)| := by
        rw [mul_right_comm, ← Real.exp_add, show 2 * x + -x = x by ring]
      rw [hexp] at h1
      have hle : C₁ * Real.exp (-x) ≤ (C₁ + C₂ + 1) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith [abs_nonneg ((1 / 2 : ℝ) *
          ∫ y in Iic t, goeSkewBasis m a y)]) (Real.exp_pos _).le
      exact h1.trans hle
    · simp only [fG, fRaw, γ, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      rw [mul_comm, ← abs_mul]
      exact mul_le_mul_of_nonneg_right (by change C₂ ≤ C₁ + C₂ + 1; linarith) (Real.exp_pos _).le
  have hgG_bd : ∀ a : Fin (2 * m), ∃ C > 0, ∀ q : ℝ × Fin 2, |gG a q| ≤ C * Real.exp (-q.1) := by
    intro a
    obtain ⟨C₁, hC₁, hbd₁⟩ := exists_bound_exp_two_mul_goeSkewBasis m (pairSwapEquiv m a) t
    let C₂ : ℝ := (1 / 2 : ℝ) * ∫ y : ℝ, |goeSkewDual m a y|
    have hC₂ : 0 ≤ C₂ := mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _)
    refine ⟨C₁ + C₂ + 1, by positivity, fun ⟨x, c⟩ ↦ ?_⟩
    rcases fin2_cases c with rfl | rfl
    · simp only [gG, gRaw, γ, ↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
        ← Real.exp_neg]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((abs_skewEps_le_half_integral (integrable_goeSkewDual m a) (x + t)).trans
          (by change C₂ ≤ C₁ + C₂ + 1; linarith))
        (Real.exp_pos _).le
    · simp only [gG, gRaw, γ, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, abs_mul,
        abs_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg]
      have hdual : |goeSkewDual m a (x + t)| = |goeSkewBasis m (pairSwapEquiv m a) (x + t)| := by
        simp only [goeSkewDual, abs_mul]; split_ifs <;> simp
      rw [hdual]
      have h1 := mul_le_mul_of_nonneg_right (hbd₁ x) (Real.exp_pos (-x)).le
      have hexp : Real.exp (2 * x) * |goeSkewBasis m (pairSwapEquiv m a) (x + t)| * Real.exp (-x) =
          Real.exp x * |goeSkewBasis m (pairSwapEquiv m a) (x + t)| := by
        rw [mul_right_comm, ← Real.exp_add, show 2 * x + -x = x by ring]
      rw [hexp] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have hfG_cont : ∀ (a : Fin (2 * m)) (c : Fin 2), Continuous (fun x : ℝ ↦ fG a (x, c)) := by
    intro a c; rcases fin2_cases c with rfl | rfl
    · simp only [fG, fRaw, γ, ↓reduceIte]
      exact Real.continuous_exp.mul
        ((continuous_goeSkewBasis m a).comp (continuous_id.add continuous_const))
    · simp only [fG, fRaw, γ, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      exact (Real.continuous_exp.comp continuous_neg).mul continuous_const
  have hgG_cont : ∀ (a : Fin (2 * m)) (c : Fin 2), Continuous (fun x : ℝ ↦ gG a (x, c)) := by
    intro a c; rcases fin2_cases c with rfl | rfl
    · simp only [gG, gRaw, γ, ↓reduceIte]
      have hceps : Continuous (skewEps (goeSkewDual m a)) :=
        continuous_iff_continuousAt.mpr fun x ↦
          (hasDerivAt_skewEps (continuous_goeSkewDual m a) (integrable_goeSkewDual m a)
            x).continuousAt
      exact (Real.continuous_exp.inv₀ fun _ ↦ (Real.exp_pos _).ne').mul
        (hceps.comp (continuous_id.add continuous_const)).neg
    · simp only [gG, gRaw, γ, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      exact ((Real.continuous_exp.comp continuous_neg).inv₀ fun _ ↦ (Real.exp_pos _).ne').mul
        ((continuous_goeSkewDual m a).comp (continuous_id.add continuous_const))
  have hgf_slice : ∀ (a b : Fin (2 * m)) (c : Fin 2),
      Integrable (fun x : ℝ ↦ gG a (x, c) * fG b (x, c)) (volume.restrict (Ioi (0 : ℝ))) := by
    intro a b c
    obtain ⟨Ca, _, hba⟩ := hgG_bd a; obtain ⟨Cb, _, hbb⟩ := hfG_bd b
    refine ((integrableOn_exp_mul_Ioi (a := -(2 : ℝ)) (by norm_num) 0).const_mul (Ca * Cb)).mono'
      ((hgG_cont a c).mul (hfG_cont b c)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |gG a (x, c)| * |fG b (x, c)|
        ≤ (Ca * Real.exp (-x)) * (Cb * Real.exp (-x)) :=
          mul_le_mul (hba (x, c)) (hbb (x, c)) (abs_nonneg _) (by positivity)
      _ = (Ca * Cb) * Real.exp (-(2 : ℝ) * x) := by
          rw [show (Ca * Real.exp (-x)) * (Cb * Real.exp (-x)) =
            (Ca * Cb) * (Real.exp (-x) * Real.exp (-x)) by ring, ← Real.exp_add]; congr 2; ring
  have hgf_int : ∀ a b : Fin (2 * m), Integrable (fun p ↦ gG a p * fG b p) (twBlockMeas₁ 0) := by
    intro a b
    obtain ⟨Ca, _, hba⟩ := hgG_bd a; obtain ⟨Cb, _, hbb⟩ := hfG_bd b
    have hdom : Integrable (fun p : ℝ × Fin 2 ↦ (Ca * Cb) * Real.exp (-(2 : ℝ) * p.1))
        (twBlockMeas₁ 0) := by
      rw [twBlockMeas_def₁]
      simpa using ((integrableOn_exp_mul_Ioi (a := -(2 : ℝ)) (by norm_num) 0).const_mul
        (Ca * Cb)).mul_prod (integrable_const (1 : ℝ))
    have haesm : AEStronglyMeasurable (fun p : ℝ × Fin 2 ↦ gG a p * fG b p) (twBlockMeas₁ 0) := by
      have hmeas : ∀ c : Fin 2, AEStronglyMeasurable
          (fun p : ℝ × Fin 2 ↦ if p.2 = c then gG a (p.1, c) * fG b (p.1, c) else 0)
          (twBlockMeas₁ 0) := fun c ↦ by
        rw [twBlockMeas_def₁]
        refine ((((hgG_cont a c).mul (hfG_cont b c)).aestronglyMeasurable.comp_fst).indicator
          (measurable_snd (measurableSet_singleton c))).congr
          (Eventually.of_forall fun p ↦ by simp [Set.indicator])
      refine ((hmeas 0).add (hmeas 1)).congr (Eventually.of_forall fun ⟨x, c⟩ ↦ ?_)
      rcases fin2_cases c with rfl | rfl <;> simp
    refine hdom.mono' haesm (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |gG a p| * |fG b p|
        ≤ (Ca * Real.exp (-p.1)) * (Cb * Real.exp (-p.1)) :=
          mul_le_mul (hba p) (hbb p) (abs_nonneg _) (by positivity)
      _ = (Ca * Cb) * Real.exp (-(2 : ℝ) * p.1) := by
          rw [show (Ca * Real.exp (-p.1)) * (Cb * Real.exp (-p.1)) =
            (Ca * Cb) * (Real.exp (-p.1) * Real.exp (-p.1)) by ring, ← Real.exp_add]; congr 2; ring
  have hgram : ∀ a b : Fin (2 * m),
      ((goeSymplecticMatrix m)ᵀ * Matrix.of fun i j : Fin (2 * m) ↦
          ∫ x in Iic t, ∫ y in Iic t,
            goeSkewBasis m i x * goeSkewBasis m j y * skewSign (x - y)) a b =
        (1 - Matrix.of fun i j : Fin (2 * m) ↦ ∫ p, gG i p * fG j p ∂twBlockMeas₁ 0) a b := by
    intro a b
    have hInt : ∫ p, gG a p * fG b p ∂twBlockMeas₁ 0 =
        ∫ x in Ioi (0 : ℝ),
          (goeSkewDual m a (x + t) * ((1 / 2 : ℝ) * ∫ y in Iic t, goeSkewBasis m b y) -
            skewEps (goeSkewDual m a) (x + t) * goeSkewBasis m b (x + t)) := by
      rw [integral_blockMeasure_eq_add (hgf_slice a b 0) (hgf_slice a b 1),
        ← integral_add (hgf_slice a b 0) (hgf_slice a b 1)]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      have hc0 : gG a (x, 0) * fG b (x, 0) =
          -(skewEps (goeSkewDual m a) (x + t) * goeSkewBasis m b (x + t)) := by
        simp only [gG, fG, gRaw, fRaw, γ, ↓reduceIte]
        field_simp [(Real.exp_pos x).ne']
      have hc1 : gG a (x, 1) * fG b (x, 1) =
          goeSkewDual m a (x + t) * ((1 / 2 : ℝ) * ∫ y in Iic t, goeSkewBasis m b y) := by
        simp only [gG, fG, gRaw, fRaw, γ, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
        field_simp [(Real.exp_pos (-x)).ne']
      rw [hc0, hc1]; ring
    have hdec := skewSign_Iic_decomp (integrable_goeSkewDual m a) (integrable_goeSkewBasis m b) t
    have hJ : (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) a b =
        ∫ x : ℝ, ∫ y : ℝ, goeSkewDual m a x * goeSkewBasis m b y * skewSign (x - y) := by
      rw [← goeSymplecticMatrix_transpose_mul m, Matrix.mul_apply,
        sum_goeSymplecticMatrix_transpose_mul]
      simp_rw [← integral_skewSign_goeSkewBasis_univ m]
      simp only [goeSkewDual, mul_assoc, integral_const_mul]
    have hA : ((goeSymplecticMatrix m)ᵀ * Matrix.of fun i j : Fin (2 * m) ↦
          ∫ x in Iic t, ∫ y in Iic t,
            goeSkewBasis m i x * goeSkewBasis m j y * skewSign (x - y)) a b =
        ∫ x in Iic t, ∫ y in Iic t,
          goeSkewDual m a x * goeSkewBasis m b y * skewSign (x - y) := by
      rw [Matrix.mul_apply, sum_goeSymplecticMatrix_transpose_mul]
      simp only [Matrix.of_apply, goeSkewDual, mul_assoc, integral_const_mul]
    simp only [Matrix.sub_apply, Matrix.of_apply]
    rw [hInt, ← hdec, ← hJ, ← hA]; ring
  have hdet_eq : ((goeSymplecticMatrix m)ᵀ * Matrix.of fun a b : Fin (2 * m) ↦
        ∫ x in Iic t, ∫ y in Iic t,
          goeSkewBasis m a x * goeSkewBasis m b y * skewSign (x - y)).det =
      measureFredholmDet (twBlockMeas₁ 0) Rg := by
    rw [measureFredholmDet_finRank fG gG hgf_int]
    congr 1; ext a b; exact hgram a b
  have hRraw_00 : ∀ x y : ℝ, Rraw (x, 0) (y, 0) = goeHermiteS m (x + t) (y + t) := fun x y ↦ by
    dsimp only [Rraw, fRaw, gRaw]
    rw [sum_fin_two_mul, goeHermiteS_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [↓reduceIte, goeSkewBasis_even, goeSkewBasis_odd, goeSkewEven_def, goeSkewOdd_def,
      skewEps_goeSkewDual_even, skewEps_goeSkewDual_odd]
    ring
  have hRraw_01 : ∀ x y : ℝ, Rraw (x, 0) (y, 1) = goeHermiteD m (x + t) (y + t) := fun x y ↦ by
    dsimp only [Rraw, fRaw, gRaw]
    rw [sum_fin_two_mul, goeHermiteD_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, goeSkewBasis_even,
      goeSkewBasis_odd, goeSkewEven_def, goeSkewOdd_def, goeSkewDual_even, goeSkewDual_odd]
    ring
  have hterm_int_aux : ∀ (x : ℝ) (q : ℝ × Fin 2) (a : Fin (2 * m)),
      Integrable (fun z : ℝ ↦ skewSign (x - z) * (goeSkewBasis m a (z + t) * gRaw a q))
        (volume.restrict (Ioi (0 : ℝ))) := fun x q a ↦ by
    have hba : Integrable (fun z : ℝ ↦ goeSkewBasis m a (z + t))
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((integrable_goeSkewBasis m a).comp_add_right t).integrableOn
    refine (hba.abs.const_mul ((1 / 2 : ℝ) * |gRaw a q|)).mono'
      (((measurable_skewSign_fn.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
        (((continuous_goeSkewBasis m a).comp (continuous_id.add continuous_const)).mul
          continuous_const).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hs : |skewSign (x - z)| ≤ 1 / 2 := by rw [skewSign_def]; split_ifs <;> norm_num
    calc |skewSign (x - z)| * (|goeSkewBasis m a (z + t)| * |gRaw a q|)
        ≤ (1 / 2 : ℝ) * (|goeSkewBasis m a (z + t)| * |gRaw a q|) :=
          mul_le_mul_of_nonneg_right hs (by positivity)
      _ = (1 / 2 : ℝ) * |gRaw a q| * |goeSkewBasis m a (z + t)| := by ring
  have hRraw_1 : ∀ (x : ℝ), 0 < x → ∀ q : ℝ × Fin 2,
      Rraw (x, 1) q =
        (∑ a : Fin (2 * m), skewEps (goeSkewBasis m a) (x + t) * gRaw a q) -
          ∫ z in Ioi (0 : ℝ), skewSign (x - z) * Rraw (z, 0) q := fun x hx q ↦ by
    have hsum_int : ∫ z in Ioi (0 : ℝ), skewSign (x - z) * Rraw (z, 0) q =
        ∑ a : Fin (2 * m),
          (∫ z in Ioi (0 : ℝ), skewSign (x - z) * goeSkewBasis m a (z + t)) * gRaw a q := by
      have hpt : ∀ z : ℝ, skewSign (x - z) * Rraw (z, 0) q =
          ∑ a : Fin (2 * m), skewSign (x - z) * (goeSkewBasis m a (z + t) * gRaw a q) := fun z ↦ by
        simp only [Rraw, fRaw, ↓reduceIte, Finset.mul_sum]
      simp_rw [hpt]
      rw [integral_finsetSum Finset.univ fun a _ ↦ hterm_int_aux x q a]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
    rw [hsum_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [fRaw, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    rw [← skewEps_sub_Ioi_eq_half_Iic (integrable_goeSkewBasis m a) hx]; ring
  have hskewBasis_even : ∀ (j : Fin m) (u : ℝ),
      skewEps (goeSkewBasis m ⟨2 * j.val, by omega⟩) u = hermiteEps (2 * j.val) u := fun j u ↦ by
    have hfun : goeSkewBasis m ⟨2 * j.val, by omega⟩ = TauCeti.hermiteFunction (2 * j.val) :=
      funext fun y ↦ by rw [goeSkewBasis_even, goeSkewEven_def]
    rw [hfun, hermiteEps_def]
  have hskewBasis_odd : ∀ (j : Fin m) (u : ℝ),
      skewEps (goeSkewBasis m ⟨2 * j.val + 1, by omega⟩) u =
        TauCeti.hermiteFunction (2 * j.val) u := fun j u ↦ by
    have hfun : goeSkewBasis m ⟨2 * j.val + 1, by omega⟩ =
        deriv (TauCeti.hermiteFunction (2 * j.val)) :=
      funext fun y ↦ by rw [goeSkewBasis_odd, goeSkewOdd_def]
    rw [hfun, skewEps_deriv_hermiteFunction]
  have hcomp_eq : ∀ p q : ℝ × Fin 2, 0 < p.1 → 0 < q.1 →
      kernelCompSub (twBlockMeas₁ 0) Lg Rg p q = Kg p q := fun ⟨x, c⟩ ⟨y, d⟩ hx _ ↦ by
    rw [kernelCompSub_def, kernelMul_def]
    have hmul : ∫ r, Lg (x, c) r * Rg r (y, d) ∂twBlockMeas₁ 0 =
        γ (x, c) * (∫ r, Lraw (x, c) r * Rraw r (y, d) ∂twBlockMeas₁ 0) * (γ (y, d))⁻¹ := by
      have hpt : ∀ r : ℝ × Fin 2, Lg (x, c) r * Rg r (y, d) =
          γ (x, c) * (Lraw (x, c) r * Rraw r (y, d)) * (γ (y, d))⁻¹ := fun r ↦ by
        dsimp only [Lg]; rw [hRg_eq r (y, d)]
        have hcan : (γ r)⁻¹ * γ r = 1 := inv_mul_cancel₀ (hγ_ne r)
        calc γ (x, c) * Lraw (x, c) r * (γ r)⁻¹ * (γ r * Rraw r (y, d) * (γ (y, d))⁻¹)
            = γ (x, c) * Lraw (x, c) r * ((γ r)⁻¹ * γ r) * Rraw r (y, d) * (γ (y, d))⁻¹ := by ring
          _ = γ (x, c) * (Lraw (x, c) r * Rraw r (y, d)) * (γ (y, d))⁻¹ := by rw [hcan]; ring
      simp_rw [hpt, integral_mul_const, integral_const_mul]
    rw [hmul, hRg_eq]
    dsimp only [Lg, Kg]
    have hfac : γ (x, c) * Lraw (x, c) (y, d) * (γ (y, d))⁻¹ +
        γ (x, c) * Rraw (x, c) (y, d) * (γ (y, d))⁻¹ -
        γ (x, c) * (∫ r, Lraw (x, c) r * Rraw r (y, d) ∂twBlockMeas₁ 0) * (γ (y, d))⁻¹ =
        γ (x, c) * (Lraw (x, c) (y, d) + Rraw (x, c) (y, d) -
          ∫ r, Lraw (x, c) r * Rraw r (y, d) ∂twBlockMeas₁ 0) * (γ (y, d))⁻¹ := by ring
    rw [hfac]; congr 2
    rcases fin2_cases c with rfl | rfl
    · have hL0 : ∀ r, Lraw (x, 0) r = 0 := fun _ ↦ by simp [Lraw]
      simp_rw [hL0, zero_mul, integral_zero, zero_add, sub_zero]
      rcases fin2_cases d with rfl | rfl
      · simp only [Kshift, K, blockKernel2_zero_zero]; exact hRraw_00 x y
      · simp only [Kshift, K, blockKernel2_zero_one]; exact hRraw_01 x y
    · have h0_int : Integrable (fun z : ℝ ↦ Lraw (x, 1) (z, 0) * Rraw (z, 0) (y, d))
          (volume.restrict (Ioi (0 : ℝ))) := by
        have hR0 : ∀ z : ℝ, Lraw (x, 1) (z, 0) * Rraw (z, 0) (y, d) =
            ∑ a : Fin (2 * m), -(skewSign (x - z) * (goeSkewBasis m a (z + t) * gRaw a (y, d))) :=
          fun z ↦ by
            simp only [Lraw, Rraw, fRaw, ↓reduceIte, and_self, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
        simp_rw [hR0]
        exact integrable_finsetSum Finset.univ fun a _ ↦ (hterm_int_aux x (y, d) a).neg
      have h1_zero : (fun z : ℝ ↦ Lraw (x, 1) (z, 1) * Rraw (z, 1) (y, d)) = fun _ ↦ 0 :=
        funext fun _ ↦ by simp [Lraw]
      have h1_int : Integrable (fun z : ℝ ↦ Lraw (x, 1) (z, 1) * Rraw (z, 1) (y, d))
          (volume.restrict (Ioi (0 : ℝ))) := by rw [h1_zero]; exact integrable_zero _ _ _
      rw [integral_blockMeasure_eq_add h0_int h1_int, h1_zero, integral_zero, add_zero]
      have hL1 : ∀ z : ℝ, Lraw (x, 1) (z, 0) * Rraw (z, 0) (y, d) =
          -(skewSign (x - z) * Rraw (z, 0) (y, d)) := fun z ↦ by simp [Lraw]
      simp_rw [hL1, integral_neg]
      rw [hRraw_1 x hx (y, d)]
      rcases fin2_cases d with rfl | rfl
      · have hsm : ∑ a : Fin (2 * m), skewEps (goeSkewBasis m a) (x + t) * gRaw a (y, 0) =
            goeHermiteISmooth m (x + t) (y + t) := by
          rw [sum_fin_two_mul, goeHermiteISmooth_def, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [gRaw, ↓reduceIte, hskewBasis_even, hskewBasis_odd, skewEps_goeSkewDual_even,
            skewEps_goeSkewDual_odd]; ring
        simp only [Lraw, Kshift, K, blockKernel2_one_zero, goeHermiteI_def, ↓reduceIte, and_self]
        rw [hsm, show (x + t) - (y + t) = x - y by ring]; ring
      · have hst : ∑ a : Fin (2 * m), skewEps (goeSkewBasis m a) (x + t) * gRaw a (y, 1) =
            goeHermiteS m (y + t) (x + t) := by
          rw [sum_fin_two_mul, goeHermiteS_def, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [gRaw, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, hskewBasis_even,
            hskewBasis_odd, goeSkewDual_even, goeSkewDual_odd]; ring
        simp only [Lraw, Kshift, K, blockKernel2_one_one, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
          and_false, ↓reduceIte]
        rw [hst]; ring
  have hCR : ∃ C > 0, ∀ p q : ℝ × Fin 2, |Rg p q| ≤ C * Real.exp (-p.1) * Real.exp (-q.1) := by
    choose Cf hCf hbf using hfG_bd
    choose Cg hCg hbg using hgG_bd
    refine ⟨(∑ a : Fin (2 * m), Cf a * Cg a) + 1,
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hCf a).le (hCg a).le)
        one_pos, fun p q ↦ ?_⟩
    calc |Rg p q|
        ≤ ∑ a : Fin (2 * m), |fG a p * gG a q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin (2 * m), (Cf a * Real.exp (-p.1)) * (Cg a * Real.exp (-q.1)) :=
          Finset.sum_le_sum fun a _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (hbf a p) (hbg a q) (abs_nonneg _)
              (mul_nonneg (hCf a).le (Real.exp_pos _).le)
      _ = (∑ a : Fin (2 * m), Cf a * Cg a) * Real.exp (-p.1) * Real.exp (-q.1) := by
          rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ ≤ ((∑ a : Fin (2 * m), Cf a * Cg a) + 1) * Real.exp (-p.1) * Real.exp (-q.1) := by
          gcongr; linarith
  obtain ⟨CR, _, hCR_bd⟩ := hCR
  let Ctot : ℝ := max CR (1 / 2)
  have hCtot_nn : 0 ≤ Ctot := le_trans (by norm_num) (le_max_right CR _)
  have hLg_bd : ∀ p q : ℝ × Fin 2, 0 < p.1 → 0 < q.1 →
      |Lg p q| ≤ Ctot * Real.exp (-1 * p.1) * Real.exp (-1 * q.1) := fun ⟨x, c⟩ ⟨y, d⟩ _ _ ↦ by
    dsimp only [Lg, Lraw, γ]
    by_cases hcd : c = 1 ∧ d = 0
    · rcases hcd with ⟨rfl, rfl⟩
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, and_self, abs_mul, abs_neg,
        abs_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_one_mul]
      have hs : |skewSign (x - y)| ≤ 1 / 2 := by rw [skewSign_def]; split_ifs <;> norm_num
      have h1 : Real.exp (-x) * |skewSign (x - y)| * Real.exp (-y) ≤
          (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-y) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (Real.exp_pos (-x)).le)
          (Real.exp_pos (-y)).le
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right CR (1 / 2)) (Real.exp_pos _).le) (Real.exp_pos _).le)
    · simp only [hcd, ↓reduceIte, mul_zero, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg hCtot_nn (Real.exp_pos _).le) (Real.exp_pos _).le
  have hRg_bd : ∀ p q : ℝ × Fin 2, 0 < p.1 → 0 < q.1 →
      |Rg p q| ≤ Ctot * Real.exp (-1 * p.1) * Real.exp (-1 * q.1) := fun p q _ _ ↦ by
    simp only [neg_one_mul]
    exact (hCR_bd p q).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left CR (1 / 2)) (Real.exp_pos _).le) (Real.exp_pos _).le)
  have hLg_lim : ∀ c d : Fin 2, ∀ x > 0, ∀ y > 0,
      Tendsto (fun n ↦ Lg (twDyadicR n x, c) (twDyadicR n y, d)) atTop
        (𝓝 (Lg (x, c) (y, d))) := fun c d x hx y hy ↦ by
    dsimp only [Lg, Lraw, γ]
    by_cases hcd : c = 1 ∧ d = 0
    · rcases hcd with ⟨rfl, rfl⟩
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, and_self]
      have h1 : Tendsto (fun n ↦ Real.exp (-(twDyadicR n x))) atTop (𝓝 (Real.exp (-x))) :=
        (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp (tendsto_dyadicRight hx)
      have h2 : Tendsto (fun n ↦ -skewSign (twDyadicR n x - twDyadicR n y)) atTop
          (𝓝 (-skewSign (x - y))) := (tendsto_skewSign_dyadicRight hx hy).neg
      have h3 : Tendsto (fun n ↦ (Real.exp (twDyadicR n y))⁻¹) atTop (𝓝 ((Real.exp y)⁻¹)) :=
        (Real.continuous_exp.inv₀ fun _ ↦ (Real.exp_pos _).ne').continuousAt.tendsto.comp
          (tendsto_dyadicRight hy)
      exact (h1.mul h2).mul h3
    · simp only [hcd, ↓reduceIte, mul_zero, zero_mul]; exact tendsto_const_nhds
  have hRg_lim : ∀ c d : Fin 2, ∀ x > 0, ∀ y > 0,
      Tendsto (fun n ↦ Rg (twDyadicR n x, c) (twDyadicR n y, d)) atTop
        (𝓝 (Rg (x, c) (y, d))) := fun c d x hx y hy ↦ by
    have hcont : Continuous fun p : ℝ × ℝ ↦ Rg (p.1, c) (p.2, d) :=
      continuous_finsetSum Finset.univ fun a _ ↦
        ((hfG_cont a c).comp continuous_fst).mul ((hgG_cont a d).comp continuous_snd)
    exact (hcont.continuousAt.tendsto).comp ((tendsto_dyadicRight hx).prodMk_nhds
      (tendsto_dyadicRight hy))
  have hmult :=
    measureFredholmDet_kernelCompSub_block hCtot_nn one_pos hLg_bd hRg_bd hLg_lim hRg_lim
  have hLdet : measureFredholmDet (twBlockMeas₁ 0) Lg = 1 :=
    measureFredholmDet_strictLower_block fun ⟨_, c⟩ ⟨_, d⟩ hcd ↦ by
      dsimp only [Lg, Lraw]
      rcases hcd with rfl | rfl <;> simp
  rw [hdet_eq, measureFredholmDet_blockMeasure_shift t K,
    ← measureFredholmDet_conj (twBlockMeas₁ 0)
    hγ_ne Kshift, ← measureFredholmDet_congr_ae_block hcomp_eq, hmult, hLdet, one_mul]

/-! ### Part 4: Main even-`N` GOE Fredholm determinant theorem -/

/-- **Exact finite-`N = 2m` GOE Fredholm determinant identity**: for every `m ≥ 1` and `t : ℝ`,
the squared CDF of the largest eigenvalue of `goeRealMatrix (2 * m)` equals the `2 × 2` matrix
Fredholm determinant of `blockKernel2 (goeHermiteS m) (goeHermiteD m) (goeHermiteI m)` on
`(t, ∞) × Fin 2`. -/
theorem goe_even_cdf_sq_eq_fredholmDet {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ((gaussianMatrixMeasure (2 * m)).real
        {g | goeOrderedEigenvalues (2 * m) g ⟨0, by omega⟩ ≤ t}) ^ 2 =
      measureFredholmDet (twBlockMeas₁ t)
        (blockKernel2 (goeHermiteS m) (goeHermiteD m) (goeHermiteI m)) := by
  have hset : {g : Fin (2 * m) × Fin (2 * m) → ℝ |
        goeOrderedEigenvalues (2 * m) g ⟨0, by omega⟩ ≤ t} =
      {g | ∀ i : Fin (2 * m), goeOrderedEigenvalues (2 * m) g i ≤ t} := by
    ext g
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h i ↦ (goeOrderedEigenvalues_antitone (2 * m) g
        (show (⟨0, by omega⟩ : Fin (2 * m)) ≤ i from Nat.zero_le i.val)).trans h,
      fun h ↦ h ⟨0, by omega⟩⟩
  rw [hset, goe_even_cdf_sq_eq_det_symplectic m t, det_symplectic_eq_fredholmDet_block m t]

end ProbabilityTheory
end

