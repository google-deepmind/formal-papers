module

public import PaperLib.Probability.RandomMatrixUniversality.DeterminantalCorrelation
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.Pi

import all PaperLib.Probability.RandomMatrixUniversality.DeterminantalCorrelation
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Projection Determinantal Point Processes and Average Characteristic Polynomials

Under standard Lean axioms, determinantal point process theory on arbitrary `SigmaFinite` base
measures `μ`:
general-measure Andréief identity, projection DPP probability measure `dppPiMeasure`,
Dyson--Gaudin--Mehta / Johansson `r`-point correlation identity (requiring only `L¹(μ)` pairing
against `φ_i φ_j`, covering unbounded polynomial test functions), compression matrix
`dppCompressionMatrix`, and average characteristic polynomial identities (Andréief determinant
and Fredholm expansion forms).

## Main declarations

* Andréief: `integrable_det_mul_det_measure`, `integral_det_mul_det_measure`,
  `andreief_integral_eq_det_measure`.
* Projection DPP measure: `dppPiMeasure` (`_def`, `_apply`, `_absolutelyContinuous`),
  `integrable_detDensity{_of_integrable_mul,_measure}`,
  `integral_detDensity{_eq_one_of_integrable_mul,_measure_eq_one}`,
  `isProbabilityMeasure_dppPiMeasure{_of_integrable_mul,}`, `integral_dppPiMeasure_eq`.
* `r`-point correlations & generating series: `integrable_mul_ortho_of_{bdd,abs_sq}`,
  `integrable_emb_prod_mul_detDensity_measure`, `integral_sum_emb_prod_mul_detDensity_measure`,
  `integral_sum_emb_mul_detDensity_measure`, `integral_sum_emb_dppPiMeasure`,
  `integral_sum_dppPiMeasure`, `integral_avg_sum_dppPiMeasure`,
  `summable_dpp_generating_series`, `tsum_dpp_generating_series`.
* Compression matrix & average charpoly: `dppCompressionMatrix` (`_def`, `_apply`, `_zero`, `_one`),
  `isSymm_dppCompressionMatrix`, `isHermitian_dppCompressionMatrix`, `trace_dppCompressionMatrix`,
  `integral_prod_sub_{mul_detDensity,dppPiMeasure}_eq_eval_charpoly`,
  `eval_charpoly_dppCompressionMatrix_eq_fredholm`, `summable_fredholm_dppCompressionMatrix`.
* Two-point witnesses (`δ_0 + δ_1`): `isProbabilityMeasure_dppPiMeasure_twoPoint_witness`,
  `eval_charpoly_dppCompressionMatrix_twoPoint_witness`,
  `integral_detDensity_scaled_twoPoint_ne_one`.
-/

public section

noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### Private algebraic helpers -/

private lemma detDensity_eq_mul_sq {N : ℕ} (φ : Fin N → ℝ → ℝ) (x : Fin N → ℝ) :
    detDensity φ x = (N.factorial : ℝ)⁻¹ * (Matrix.of fun i j : Fin N ↦ φ j (x i)).det ^ 2 := rfl

private lemma detDensity_eq_fun_mul {N : ℕ} (φ : Fin N → ℝ → ℝ) :
    detDensity φ = fun x : Fin N → ℝ ↦ (N.factorial : ℝ)⁻¹ *
      ((Matrix.of fun i j ↦ φ j (x i)).det * (Matrix.of fun i j ↦ φ j (x i)).det) :=
  funext fun _ ↦ by rw [detDensity_eq_mul_sq, sq]

private lemma det_mul_det_eq_perm_sum {α : Type*} {N : ℕ} (f g : Fin N → α → ℝ) (x : Fin N → α) :
    (Matrix.of fun i j : Fin N ↦ f j (x i)).det * (Matrix.of fun i j : Fin N ↦ g j (x i)).det =
      ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
          ∏ i : Fin N, (f (σ i) (x i) * g (τ i) (x i)) := by
  rw [← Matrix.det_transpose (Matrix.of fun i j : Fin N ↦ f j (x i)),
    ← Matrix.det_transpose (Matrix.of fun i j : Fin N ↦ g j (x i)),
    Matrix.det_apply, Matrix.det_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul,
        Finset.prod_mul_distrib]; ring

private lemma sign_mul_sign_self {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma sign_mul_eq_sign_mul_inv {N : ℕ} (σ τ : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) =
      ((Equiv.Perm.sign (τ * σ⁻¹) : ℤ) : ℝ) := by
  rw [map_mul, map_inv, Units.val_mul, Int.cast_mul, mul_comm,
    show (((Equiv.Perm.sign σ)⁻¹ : ℤˣ) : ℤ) = (Equiv.Perm.sign σ : ℤ) by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]]

private lemma comp_piCongrLeft_emb_prod {N r : ℕ} (hr : r ≤ N) (φ : Fin N → ℝ → ℝ)
    (g : Fin r → ℝ → ℝ) {ι : Fin r ↪ Fin N} {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ a : Fin r, σ (Fin.castLE hr a) = ι a) (x : Fin N → ℝ) :
    (∏ a : Fin r, g a ((MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ x) (ι a))) *
        detDensity φ (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ x) =
      (∏ a : Fin r, g a (x (Fin.castLE hr a))) * detDensity φ x := by
  rw [show MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ x = x ∘ σ.symm from funext fun _ ↦ by
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast], detDensity_comp_perm]
  exact congrArg (· * _) (Finset.prod_congr rfl fun a _ ↦ by
    rw [Function.comp_apply, ← hσ a, Equiv.symm_apply_apply])

private lemma prod_filter_lt_eq_prod_fin {N r : ℕ} (hr : r ≤ N) (h : Fin N → ℝ) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < r), h i =
      ∏ a : Fin r, h (Fin.castLE hr a) :=
  (Finset.prod_bij (fun a _ ↦ Fin.castLE hr a)
    (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
    (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) heq))
    (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma prod_castLE_mul_detDensity_eq {N r : ℕ} (hr : r ≤ N) (φ : Fin N → ℝ → ℝ)
    (g : Fin r → ℝ → ℝ) (x : Fin N → ℝ) :
    (∏ a : Fin r, g a (x (Fin.castLE hr a))) * detDensity φ x =
      (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
          ∏ i : Fin N, (if hi : i.val < r then g ⟨i.val, hi⟩ (x i) else 1) *
            (φ (σ i) (x i) * φ (τ i) (x i)) := by
  have hprod_g : ∏ a : Fin r, g a (x (Fin.castLE hr a)) =
      ∏ i : Fin N, if hi : i.val < r then g ⟨i.val, hi⟩ (x i) else 1 := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N ↦ i.val < r),
      Finset.prod_eq_one (s := Finset.univ.filter (fun i : Fin N ↦ ¬ i.val < r)) fun _ hi ↦ by
        simp [(Finset.mem_filter.mp hi).2],
      mul_one, prod_filter_lt_eq_prod_fin hr]
    exact Finset.prod_congr rfl fun a _ ↦ by simp [a.isLt]
  rw [hprod_g, detDensity_eq_mul_sq, sq, det_mul_det_eq_perm_sum, mul_left_comm, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.prod_mul_distrib]; ring

/-! ### General-measure Andréief integral identity -/

private lemma integral_const_mul_fintype_prod {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {N : ℕ} (c : ℝ) (f : Fin N → α → ℝ) :
    ∫ x : Fin N → α, c * ∏ i : Fin N, f i (x i) ∂(Measure.pi fun _ : Fin N ↦ μ) =
      c * ∏ i : Fin N, ∫ t, f i t ∂μ := by
  rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod]

section Andreief

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-- Integrability of the product of two Slater determinants under `Measure.pi (fun _ ↦ μ)`. -/
theorem integrable_det_mul_det_measure {N : ℕ} {f g : Fin N → α → ℝ}
    (hfg : ∀ i j, Integrable (fun t ↦ f i t * g j t) μ) :
    Integrable (fun x : Fin N → α ↦ (Matrix.of fun i j : Fin N ↦ f j (x i)).det *
      (Matrix.of fun i j : Fin N ↦ g j (x i)).det) (Measure.pi fun _ : Fin N ↦ μ) := by
  rw [show (fun x : Fin N → α ↦ (Matrix.of fun i j : Fin N ↦ f j (x i)).det *
      (Matrix.of fun i j : Fin N ↦ g j (x i)).det) = _ from funext (det_mul_det_eq_perm_sum f g)]
  exact integrable_finsetSum Finset.univ fun σ _ ↦ integrable_finsetSum Finset.univ fun τ _ ↦
    (Integrable.fintype_prod fun i ↦ hfg (σ i) (τ i)).const_mul _

/-- Unnormalized **Andréief identity**: `∫ det[f_j(x_i)] det[g_j(x_i)] = N! · det[∫ f_i g_j]`. -/
theorem integral_det_mul_det_measure {N : ℕ} {f g : Fin N → α → ℝ}
    (hfg : ∀ i j, Integrable (fun t ↦ f i t * g j t) μ) :
    ∫ x : Fin N → α, (Matrix.of fun i j : Fin N ↦ f j (x i)).det *
        (Matrix.of fun i j : Fin N ↦ g j (x i)).det ∂(Measure.pi fun _ : Fin N ↦ μ) =
      (N.factorial : ℝ) * (Matrix.of fun i j : Fin N ↦ ∫ t, f i t * g j t ∂μ).det := by
  have hint (σ τ : Equiv.Perm (Fin N)) := (Integrable.fintype_prod (μ := fun _ : Fin N ↦ μ)
    fun i ↦ hfg (σ i) (τ i)).const_mul
    (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ))
  rw [show (fun x : Fin N → α ↦ (Matrix.of fun i j : Fin N ↦ f j (x i)).det *
      (Matrix.of fun i j : Fin N ↦ g j (x i)).det) = _ from funext (det_mul_det_eq_perm_sum f g),
    integral_finsetSum Finset.univ fun σ _ ↦ integrable_finsetSum Finset.univ fun τ _ ↦ hint σ τ]
  have hterm (σ : Equiv.Perm (Fin N)) :
      ∫ x : Fin N → α, (∑ τ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
          ∏ i : Fin N, (f (σ i) (x i) * g (τ i) (x i))) ∂(Measure.pi fun _ : Fin N ↦ μ) =
      (Matrix.of fun i j : Fin N ↦ ∫ t, f i t * g j t ∂μ).det := by
    rw [integral_finsetSum Finset.univ fun τ _ ↦ hint σ τ,
      Finset.sum_congr rfl fun τ _ ↦ integral_const_mul_fintype_prod (μ := μ)
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ))
        (fun i t ↦ f (σ i) t * g (τ i) t), ← Matrix.det_transpose, Matrix.det_apply]
    refine Fintype.sum_equiv (Equiv.mulRight σ).symm _ _ fun τ ↦ ?_
    simp only [Equiv.mulRight_symm_apply, Matrix.transpose_apply, Matrix.of_apply,
      Units.smul_def, zsmul_eq_mul, sign_mul_eq_sign_mul_inv σ τ]
    exact congrArg _ (Fintype.prod_equiv σ _ _ fun _ ↦ by simp)
  simp [hterm, Fintype.card_perm, Fintype.card_fin]

/-- **Andréief's integral identity** on `SigmaFinite` `μ`: `(N!)⁻¹ ∫ det · det = det[∫ f_i g_j]`. -/
theorem andreief_integral_eq_det_measure {N : ℕ} {f g : Fin N → α → ℝ}
    (hfg : ∀ i j, Integrable (fun t ↦ f i t * g j t) μ) :
    (N.factorial : ℝ)⁻¹ * ∫ x : Fin N → α, (Matrix.of fun i j : Fin N ↦ f j (x i)).det *
        (Matrix.of fun i j : Fin N ↦ g j (x i)).det ∂(Measure.pi fun _ : Fin N ↦ μ) =
      (Matrix.of fun i j : Fin N ↦ ∫ t, f i t * g j t ∂μ).det := by
  rw [integral_det_mul_det_measure hfg, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_mul]

end Andreief

/-! ### Projection determinantal probability measure `dppPiMeasure` -/

/-- Projection DPP measure on `ℝ^N` with density `detDensity φ` against `Measure.pi (fun _ ↦ μ)`. -/
def dppPiMeasure (μ : Measure ℝ) {N : ℕ} (φ : Fin N → ℝ → ℝ) : Measure (Fin N → ℝ) :=
  (Measure.pi fun _ : Fin N ↦ μ).withDensity (fun x ↦ ENNReal.ofReal (detDensity φ x))

theorem dppPiMeasure_def (μ : Measure ℝ) {N : ℕ} (φ : Fin N → ℝ → ℝ) :
    dppPiMeasure μ φ = (Measure.pi fun _ : Fin N ↦ μ).withDensity
      (fun x ↦ ENNReal.ofReal (detDensity φ x)) := by rfl

@[simp]
theorem dppPiMeasure_apply (μ : Measure ℝ) {N : ℕ} (φ : Fin N → ℝ → ℝ)
    {s : Set (Fin N → ℝ)} (hs : MeasurableSet s) :
    dppPiMeasure μ φ s =
      ∫⁻ x in s, ENNReal.ofReal (detDensity φ x) ∂(Measure.pi fun _ : Fin N ↦ μ) :=
  withDensity_apply _ hs

/-- `dppPiMeasure μ φ` is absolutely continuous with respect to `Measure.pi (fun _ ↦ μ)`. -/
theorem dppPiMeasure_absolutelyContinuous (μ : Measure ℝ) {N : ℕ} (φ : Fin N → ℝ → ℝ) :
    dppPiMeasure μ φ ≪ Measure.pi fun _ : Fin N ↦ μ := withDensity_absolutelyContinuous _ _

/-- Integration against `dppPiMeasure μ φ` reduces to `detDensity φ`-weighted integration. -/
theorem integral_dppPiMeasure_eq {μ : Measure ℝ} {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hmeas : AEStronglyMeasurable (detDensity φ) (Measure.pi fun _ : Fin N ↦ μ))
    (F : (Fin N → ℝ) → ℝ) :
    ∫ x : Fin N → ℝ, F x ∂(dppPiMeasure μ φ) =
      ∫ x : Fin N → ℝ, F x * detDensity φ x ∂(Measure.pi fun _ : Fin N ↦ μ) := by
  rw [dppPiMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    hmeas.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (detDensity_nonneg φ x), smul_eq_mul, mul_comm]

/-- Bounded `AEStronglyMeasurable` test functions are integrable against `φ i * φ j` (`L²(μ)`). -/
theorem integrable_mul_ortho_of_bdd {μ : Measure ℝ} {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 μ) {f : ℝ → ℝ} (hfm : AEStronglyMeasurable f μ)
    (hfb : ∃ C, ∀ t, |f t| ≤ C) (i j : Fin N) :
    Integrable (fun t ↦ f t * φ i t * φ j t) μ := by
  obtain ⟨C, hC⟩ := hfb
  exact (((hL2 i).integrable_mul (hL2 j)).bdd_mul hfm
    (Filter.Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hC t)).congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)

/-- If `|f| * φ j ^ 2 ∈ L¹(μ)` for every `j`, then every `f * φ i * φ j ∈ L¹(μ)` by AM--GM. -/
theorem integrable_mul_ortho_of_abs_sq {μ : Measure ℝ} {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφm : ∀ j, AEStronglyMeasurable (φ j) μ) {f : ℝ → ℝ} (hfm : AEStronglyMeasurable f μ)
    (hsq : ∀ j, Integrable (fun t ↦ |f t| * φ j t ^ 2) μ) (i j : Fin N) :
    Integrable (fun t ↦ f t * φ i t * φ j t) μ := by
  refine Integrable.mono' (((hsq i).add (hsq j)).div_const 2)
    ((hfm.mul (hφm i)).mul (hφm j)) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
  have h1 : |φ i t| * |φ j t| ≤ (φ i t ^ 2 + φ j t ^ 2) / 2 := by
    have : 0 ≤ (|φ i t| - |φ j t|) ^ 2 := sq_nonneg _
    rw [← sq_abs (φ i t), ← sq_abs (φ j t)]; nlinarith
  dsimp only [Pi.add_apply]
  exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by ring)

private lemma sum_perm_fix_tail_eq_det {μ : Measure ℝ} {N r : ℕ} (hr : r ≤ N)
    {φ : Fin N → ℝ → ℝ} (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0)
    {g : Fin r → ℝ → ℝ} (σ : Equiv.Perm (Fin N)) :
    ∑ τ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
        ∏ i : Fin N, ∫ u : ℝ,
          (if hi : i.val < r then g ⟨i.val, hi⟩ u else 1) * (φ (σ i) u * φ (τ i) u) ∂μ =
      (Matrix.of fun a b : Fin r ↦
        ∫ u : ℝ, g a u * φ (σ (Fin.castLE hr a)) u * φ (σ (Fin.castLE hr b)) u ∂μ).det := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun τ : Equiv.Perm (Fin N) ↦ ∀ i : Fin N, r ≤ i.val → σ i = τ i),
    Finset.sum_eq_zero (s := Finset.univ.filter
      (fun τ : Equiv.Perm (Fin N) ↦ ¬ ∀ i : Fin N, r ≤ i.val → σ i = τ i)) fun _ hτ ↦ by
        have hne := (Finset.mem_filter.mp hτ).2; push Not at hne; obtain ⟨i, hi, hneq⟩ := hne
        rw [Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp only [not_lt.mpr hi, ↓reduceDIte, one_mul, hortho, hneq, ↓reduceIte]), mul_zero],
    add_zero, ← Matrix.det_transpose, Matrix.det_apply]
  choose extPerm hext_lt hext_ge hext_sign using fun π : Equiv.Perm (Fin r) ↦
    extend_perm_castLE hr π
  refine (Finset.sum_bij (fun (π : Equiv.Perm (Fin r)) _ ↦ σ * extPerm π)
    (fun π _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simp [hext_ge π i hi]⟩)
    (fun _ _ _ _ hEq ↦ Equiv.ext fun a ↦ Fin.ext <| by
      simpa [hext_lt] using congrArg (fun e : Equiv.Perm (Fin N) ↦ (e (Fin.castLE hr a)).val)
        (mul_left_cancel hEq))
    (fun τ hτ ↦ by
      have hfix : ∀ i : Fin N, r ≤ i.val → σ i = τ i := (Finset.mem_filter.mp hτ).2
      have hlt : ∀ a : Fin r, ((σ.symm * τ) (Fin.castLE hr a)).val < r := fun a ↦ by
        by_contra hge; push Not at hge
        have h1 := hfix ((σ.symm * τ) (Fin.castLE hr a)) hge
        simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at h1
        exact not_le_of_gt a.isLt (congrArg Fin.val (τ.injective h1) ▸ hge)
      let f : Fin r → Fin r := fun a ↦ ⟨((σ.symm * τ) (Fin.castLE hr a)).val, hlt a⟩
      let π : Equiv.Perm (Fin r) := Equiv.ofBijective f <|
        Finite.injective_iff_bijective.mp fun a b h ↦ Fin.ext <|
          congrArg (Fin.val : Fin N → ℕ)
            ((σ.symm * τ).injective (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)))
      refine ⟨π, Finset.mem_univ _, Equiv.ext fun i ↦ ?_⟩
      by_cases hi : i.val < r
      · have hcast : Fin.castLE hr ⟨i.val, hi⟩ = i := Fin.ext rfl
        have ha := hext_lt π ⟨i.val, hi⟩; rw [hcast] at ha
        rw [Equiv.Perm.mul_apply, ha,
          show Fin.castLE hr (π ⟨i.val, hi⟩) = (σ.symm * τ) i from Fin.ext (by simp [π, f, hcast])]
        simp
      · simp [hext_ge π i (not_lt.mp hi), hfix i (not_lt.mp hi)])
    (fun π _ ↦ by
      rw [show (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign (σ * extPerm π) : ℤ) : ℝ)) =
          ((Equiv.Perm.sign π : ℤ) : ℝ) by
            rw [map_mul, hext_sign π, Units.val_mul, Int.cast_mul, ← mul_assoc,
              sign_mul_sign_self σ, one_mul],
        Units.smul_def, zsmul_eq_mul]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N ↦ i.val < r),
        Finset.prod_eq_one (s := Finset.univ.filter (fun i : Fin N ↦ ¬ i.val < r)) fun i hi ↦ by
          have hni := (Finset.mem_filter.mp hi).2; simp [hni, hext_ge π i (not_lt.mp hni), hortho],
        mul_one, prod_filter_lt_eq_prod_fin hr]
      exact Finset.prod_congr rfl fun a _ ↦ by
        simp only [Fin.val_castLE, a.isLt, ↓reduceDIte, Equiv.Perm.mul_apply, hext_lt,
          Matrix.transpose_apply, Matrix.of_apply]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring))).symm

section SigmaFiniteBase

variable {μ : Measure ℝ} [SigmaFinite μ]

/-- `detDensity φ` is integrable under `Measure.pi (fun _ ↦ μ)` if each `φ i * φ j ∈ L¹(μ)`. -/
theorem integrable_detDensity_of_integrable_mul {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ) :
    Integrable (detDensity φ) (Measure.pi fun _ : Fin N ↦ μ) := by
  rw [detDensity_eq_fun_mul]; exact (integrable_det_mul_det_measure hφ).const_mul _

/-- `detDensity φ` is integrable under `Measure.pi (fun _ ↦ μ)` whenever each `φ j ∈ L²(μ)`. -/
theorem integrable_detDensity_measure {N : ℕ} {φ : Fin N → ℝ → ℝ} (hL2 : ∀ j, MemLp (φ j) 2 μ) :
    Integrable (detDensity φ) (Measure.pi fun _ : Fin N ↦ μ) :=
  integrable_detDensity_of_integrable_mul fun i j ↦ (hL2 i).integrable_mul (hL2 j)

/-- Normalization of `detDensity φ` under `μ` assuming pairwise integrability and orthonormality. -/
theorem integral_detDensity_eq_one_of_integrable_mul {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0) :
    ∫ x : Fin N → ℝ, detDensity φ x ∂(Measure.pi fun _ : Fin N ↦ μ) = 1 := by
  rw [detDensity_eq_fun_mul, integral_const_mul, andreief_integral_eq_det_measure hφ,
    show (Matrix.of fun i j : Fin N ↦ ∫ t, φ i t * φ j t ∂μ) = 1 by
      ext i j; simp [hortho, Matrix.one_apply], Matrix.det_one]

/-- Normalization of `detDensity φ` under `μ` for an `L²(μ)`-orthonormal family `φ`. -/
theorem integral_detDensity_measure_eq_one {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0) :
    ∫ x : Fin N → ℝ, detDensity φ x ∂(Measure.pi fun _ : Fin N ↦ μ) = 1 :=
  integral_detDensity_eq_one_of_integrable_mul (fun i j ↦ (hL2 i).integrable_mul (hL2 j)) hortho

/-- `dppPiMeasure μ φ` is a probability measure if `φ i * φ j ∈ L¹(μ)` and `φ` is orthonormal. -/
theorem isProbabilityMeasure_dppPiMeasure_of_integrable_mul {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0) :
    IsProbabilityMeasure (dppPiMeasure μ φ) := ⟨by
  rw [dppPiMeasure_apply μ φ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_detDensity_of_integrable_mul hφ)
      (Filter.Eventually.of_forall (detDensity_nonneg φ)),
    integral_detDensity_eq_one_of_integrable_mul hφ hortho, ENNReal.ofReal_one]⟩

/-- `dppPiMeasure μ φ` is a probability measure whenever `φ` is `L²(μ)`-orthonormal. -/
theorem isProbabilityMeasure_dppPiMeasure {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0) :
    IsProbabilityMeasure (dppPiMeasure μ φ) :=
  isProbabilityMeasure_dppPiMeasure_of_integrable_mul
    (fun i j ↦ (hL2 i).integrable_mul (hL2 j)) hortho

/-! ### Dyson--Gaudin--Mehta / Johansson `r`-point correlation expectation -/

private lemma integrable_perm_castLE_term {N r : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ) {g : Fin r → ℝ → ℝ}
    (hg : ∀ a i j, Integrable (fun t ↦ g a t * φ i t * φ j t) μ) (σ τ : Equiv.Perm (Fin N)) :
    Integrable (fun x : Fin N → ℝ ↦
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
        ∏ i : Fin N, (if hi : i.val < r then g ⟨i.val, hi⟩ (x i) else 1) *
          (φ (σ i) (x i) * φ (τ i) (x i))) (Measure.pi fun _ : Fin N ↦ μ) := by
  refine Integrable.const_mul (Integrable.fintype_prod (f := fun (i : Fin N) (u : ℝ) ↦
    (if hi : i.val < r then g ⟨i.val, hi⟩ u else 1) * (φ (σ i) u * φ (τ i) u)) fun i ↦ ?_) _
  by_cases hi : i.val < r
  · simp only [hi, ↓reduceDIte]
    exact (hg ⟨i.val, hi⟩ (σ i) (τ i)).congr (Filter.Eventually.of_forall fun u ↦ by ring)
  · simp only [hi, ↓reduceDIte, one_mul]; exact hφ (σ i) (τ i)

/-- Integrability of `(∏ a, g a (x (ι a))) * detDensity φ x` under `Measure.pi (fun _ ↦ μ)`
for any embedding `ι : Fin r ↪ Fin N`, without requiring `g a` to be bounded. -/
theorem integrable_emb_prod_mul_detDensity_measure {N r : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ) {g : Fin r → ℝ → ℝ}
    (hg : ∀ a i j, Integrable (fun t ↦ g a t * φ i t * φ j t) μ) (ι : Fin r ↪ Fin N) :
    Integrable (fun x : Fin N → ℝ ↦ (∏ a : Fin r, g a (x (ι a))) * detDensity φ x)
      (Measure.pi fun _ : Fin N ↦ μ) := by
  have hr : r ≤ N := by simpa [Fintype.card_fin] using Fintype.card_le_of_injective ι ι.injective
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_comp_castLE hr ι
  rw [← (measurePreserving_piCongrLeft (fun _ : Fin N ↦ μ) σ₀).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _),
    show ((fun x : Fin N → ℝ ↦ (∏ a : Fin r, g a (x (ι a))) * detDensity φ x) ∘
        MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ₀) =
      fun x ↦ (∏ a : Fin r, g a (x (Fin.castLE hr a))) * detDensity φ x from
      funext (comp_piCongrLeft_emb_prod hr φ g hσ₀),
    show (fun x : Fin N → ℝ ↦ (∏ a : Fin r, g a (x (Fin.castLE hr a))) * detDensity φ x) =
      _ from funext (prod_castLE_mul_detDensity_eq hr φ g)]
  exact Integrable.const_mul (integrable_finsetSum Finset.univ fun σ _ ↦
    integrable_finsetSum Finset.univ fun τ _ ↦ integrable_perm_castLE_term hφ hg σ τ) _

private lemma integral_prod_det_gramKernelMatrix_eq_sum_emb {N r : ℕ} {φ : Fin N → ℝ → ℝ}
    {g : Fin r → ℝ → ℝ} (hg : ∀ a i j, Integrable (fun t ↦ g a t * φ i t * φ j t) μ) :
    ∫ y : Fin r → ℝ, (∏ a : Fin r, g a (y a)) * (gramKernelMatrix (gramKernel φ) y).det
        ∂(Measure.pi fun _ : Fin r ↦ μ) =
      ∑ j : Fin r ↪ Fin N,
        (Matrix.of fun a b : Fin r ↦ ∫ u : ℝ, g a u * φ (j a) u * φ (j b) u ∂μ).det := by
  let M : (Fin r → Fin N) → Matrix (Fin r) (Fin r) ℝ :=
    fun j ↦ Matrix.of fun a b ↦ ∫ u : ℝ, g a u * φ (j a) u * φ (j b) u ∂μ
  have hexpR : (fun y : Fin r → ℝ ↦ (∏ a : Fin r, g a (y a)) *
      (gramKernelMatrix (gramKernel φ) y).det) =
      fun y ↦ ∑ p : Equiv.Perm (Fin r) × (Fin r → Fin N), ((Equiv.Perm.sign p.1 : ℤ) : ℝ) *
        ∏ a : Fin r, (g a (y a) * φ (p.2 a) (y a) * φ (p.2 (p.1 a)) (y a)) := funext fun y ↦ by
    simp only [Matrix.det_apply, gramKernelMatrix_apply, gramKernel_apply, Units.smul_def,
      zsmul_eq_mul, Finset.mul_sum, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin r)))]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm]; congr 1
    have hperm : ∏ a : Fin r, φ (j a) (y (π⁻¹ a)) = ∏ a : Fin r, φ (j (π a)) (y a) :=
      Fintype.prod_equiv π⁻¹ _ _ fun a ↦ by simp
    rw [show ∏ a : Fin r, (φ (j a) (y (π⁻¹ a)) * φ (j a) (y a)) =
      (∏ a : Fin r, φ (j (π a)) (y a)) * (∏ a : Fin r, φ (j a) (y a)) by
        rw [Finset.prod_mul_distrib, hperm],
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ by ring
  rw [hexpR, integral_finsetSum Finset.univ fun p _ ↦
      (Integrable.fintype_prod fun a ↦ hg a (p.2 a) (p.2 (p.1 a))).const_mul _,
    Finset.sum_congr rfl fun p _ ↦ integral_const_mul_fintype_prod (μ := μ)
      ((Equiv.Perm.sign p.1 : ℤ) : ℝ) (fun a u ↦ g a u * φ (p.2 a) u * φ (p.2 (p.1 a)) u),
    Fintype.sum_prod_type_right]
  rw [Finset.sum_congr rfl fun j _ ↦ show ∑ π : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ a : Fin r,
          ∫ u : ℝ, g a u * φ (j a) u * φ (j (π a)) u ∂μ = (M j).det by
        rw [← Matrix.det_transpose, Matrix.det_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, M, Matrix.of_apply]]
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin r → Fin N ↦ Function.Injective j),
    Finset.sum_eq_zero (s := Finset.univ.filter (fun j : Fin r → Fin N ↦ ¬ Function.Injective j))
      fun j hj ↦ by
        have hni := (Finset.mem_filter.mp hj).2; unfold Function.Injective at hni; push Not at hni
        obtain ⟨_, _, heq, hne⟩ := hni
        exact Matrix.det_zero_of_column_eq hne fun a ↦ by simp [M, heq], add_zero]
  exact Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg DFunLike.coe h)
    (fun j _ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.injective⟩, rfl⟩) (fun _ _ ↦ rfl)

/-- **Gaudin--Mehta / Johansson `r`-point correlation identity** for `g : Fin r → ℝ → ℝ` on an
arbitrary `SigmaFinite` measure `μ` under only `L¹(μ)` pairing integrability. -/
theorem integral_sum_emb_prod_mul_detDensity_measure {N r : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0)
    {g : Fin r → ℝ → ℝ} (hg : ∀ a i j, Integrable (fun t ↦ g a t * φ i t * φ j t) μ) :
    ∫ x : Fin N → ℝ, (∑ e : Fin r ↪ Fin N, ∏ a : Fin r, g a (x (e a))) * detDensity φ x
        ∂(Measure.pi fun _ : Fin N ↦ μ) =
      ∫ y : Fin r → ℝ, (∏ a : Fin r, g a (y a)) * (gramKernelMatrix (gramKernel φ) y).det
        ∂(Measure.pi fun _ : Fin r ↦ μ) := by
  rw [integral_prod_det_gramKernelMatrix_eq_sum_emb hg]
  let M : (Fin r → Fin N) → Matrix (Fin r) (Fin r) ℝ :=
    fun j ↦ Matrix.of fun a b ↦ ∫ u : ℝ, g a u * φ (j a) u * φ (j b) u ∂μ
  by_cases hr : r ≤ N
  · rw [show (fun x : Fin N → ℝ ↦ (∑ ι : Fin r ↪ Fin N, ∏ a : Fin r, g a (x (ι a))) *
        detDensity φ x) = fun x ↦ ∑ ι : Fin r ↪ Fin N, (∏ a : Fin r, g a (x (ι a))) *
          detDensity φ x from funext fun _ ↦ Finset.sum_mul Finset.univ _ _,
      integral_finsetSum Finset.univ fun ι _ ↦ integrable_emb_prod_mul_detDensity_measure hφ hg ι]
    have heq_emb (ι : Fin r ↪ Fin N) :
        ∫ x : Fin N → ℝ, (∏ a : Fin r, g a (x (ι a))) * detDensity φ x
            ∂(Measure.pi fun _ : Fin N ↦ μ) =
          ∫ x : Fin N → ℝ, (∏ a : Fin r, g a (x (Fin.castLE hr a))) * detDensity φ x
            ∂(Measure.pi fun _ : Fin N ↦ μ) := by
      obtain ⟨σ, hσ⟩ := exists_perm_comp_castLE hr ι
      rw [← (measurePreserving_piCongrLeft (fun _ : Fin N ↦ μ) σ).integral_comp']
      exact congrArg _ (funext (comp_piCongrLeft_emb_prod hr φ g hσ))
    simp_rw [heq_emb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
      Fintype.card_fin]
    rw [show (fun x : Fin N → ℝ ↦ (∏ a : Fin r, g a (x (Fin.castLE hr a))) * detDensity φ x) =
        _ from funext (prod_castLE_mul_detDensity_eq hr φ g),
      integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦
        integrable_finsetSum Finset.univ fun τ _ ↦ integrable_perm_castLE_term hφ hg σ τ,
      Finset.sum_congr rfl fun σ _ ↦ show ∫ x : Fin N → ℝ, (∑ τ : Equiv.Perm (Fin N),
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
            ∏ i : Fin N, (if hi : i.val < r then g ⟨i.val, hi⟩ (x i) else 1) *
              (φ (σ i) (x i) * φ (τ i) (x i))) ∂(Measure.pi fun _ : Fin N ↦ μ) =
          (M ((Fin.castLEEmb hr).trans σ.toEmbedding)).det by
        rw [integral_finsetSum Finset.univ fun τ _ ↦ integrable_perm_castLE_term hφ hg σ τ,
          Finset.sum_congr rfl fun τ _ ↦ integral_const_mul_fintype_prod (μ := μ)
            (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ))
            (fun i u ↦ (if hi : i.val < r then g ⟨i.val, hi⟩ u else 1) *
              (φ (σ i) u * φ (τ i) u))]
        exact sum_perm_fix_tail_eq_det hr hortho σ]
    have hgroup : ∑ σ : Equiv.Perm (Fin N), (M ((Fin.castLEEmb hr).trans σ.toEmbedding)).det =
        ((N - r).factorial : ℝ) * ∑ j : Fin r ↪ Fin N, (M j).det := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun σ : Equiv.Perm (Fin N) ↦ (Fin.castLEEmb hr).trans σ.toEmbedding)
        (f := fun σ : Equiv.Perm (Fin N) ↦ (M ((Fin.castLEEmb hr).trans σ.toEmbedding)).det)
        (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦
          (Fin.castLEEmb hr).trans σ.toEmbedding = j) = Finset.univ.filter
            (fun σ : Equiv.Perm (Fin N) ↦ ∀ a : Fin r, σ (Fin.castLE hr a) = j a)
        by ext σ; simp [Function.Embedding.ext_iff],
        Finset.sum_congr rfl fun σ hσ ↦ by
          have h : (Fin.castLEEmb hr).trans σ.toEmbedding = j :=
            Function.Embedding.ext fun a ↦ (Finset.mem_filter.mp hσ).2 a
          rw [h], Finset.sum_const, nsmul_eq_mul, card_perm_restrict_eq hr j]
    have hcast : ((N.descFactorial r : ℕ) : ℝ) * ((N - r).factorial : ℝ) = (N.factorial : ℝ) := by
      exact_mod_cast (by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm r.factorial,
        Nat.choose_mul_factorial_mul_factorial hr] :
        N.descFactorial r * (N - r).factorial = N.factorial)
    rw [hgroup, show ((N.descFactorial r : ℕ) : ℝ) * (((N.factorial : ℕ) : ℝ)⁻¹ *
          (((N - r).factorial : ℝ) * ∑ j : Fin r ↪ Fin N, (M j).det)) =
        (((N.descFactorial r : ℕ) : ℝ) * ((N - r).factorial : ℝ)) * ((N.factorial : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin r ↪ Fin N, (M j).det by ring,
      hcast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_mul]
  · have : IsEmpty (Fin r ↪ Fin N) :=
      ⟨fun f ↦ hr (by simpa using Fintype.card_le_of_injective f f.injective)⟩
    simp

/-- **Dyson--Gaudin--Mehta / Johansson `r`-point correlation identity** for a single test function
`f : ℝ → ℝ` on an arbitrary `SigmaFinite` measure `μ`. -/
theorem integral_sum_emb_mul_detDensity_measure {N r : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0)
    {f : ℝ → ℝ} (hf : ∀ i j, Integrable (fun t ↦ f t * φ i t * φ j t) μ) :
    ∫ x : Fin N → ℝ, (∑ e : Fin r ↪ Fin N, ∏ a : Fin r, f (x (e a))) * detDensity φ x
        ∂(Measure.pi fun _ : Fin N ↦ μ) =
      ∫ y : Fin r → ℝ, (∏ a : Fin r, f (y a)) * (gramKernelMatrix (gramKernel φ) y).det
        ∂(Measure.pi fun _ : Fin r ↦ μ) :=
  integral_sum_emb_prod_mul_detDensity_measure hφ hortho (g := fun _ ↦ f) (fun _ ↦ hf)

/-- `dppPiMeasure` form of the Dyson--Gaudin--Mehta / Johansson `r`-point correlation identity. -/
theorem integral_sum_emb_dppPiMeasure {N r : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0)
    {f : ℝ → ℝ} (hf : ∀ i j, Integrable (fun t ↦ f t * φ i t * φ j t) μ) :
    ∫ x : Fin N → ℝ, (∑ e : Fin r ↪ Fin N, ∏ a : Fin r, f (x (e a))) ∂(dppPiMeasure μ φ) =
      ∫ y : Fin r → ℝ, (∏ a : Fin r, f (y a)) * (gramKernelMatrix (gramKernel φ) y).det
        ∂(Measure.pi fun _ : Fin r ↦ μ) := by
  rw [integral_dppPiMeasure_eq (integrable_detDensity_of_integrable_mul hφ).aestronglyMeasurable,
    integral_sum_emb_mul_detDensity_measure hφ hortho hf]

/-- One-point linear statistic (`r = 1`): `𝔼[∑ i, f(x_i)] = ∫ f(t) K(t, t) dμ(t)`. -/
theorem integral_sum_dppPiMeasure {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0)
    {f : ℝ → ℝ} (hf : ∀ i j, Integrable (fun t ↦ f t * φ i t * φ j t) μ) :
    ∫ x : Fin N → ℝ, (∑ i : Fin N, f (x i)) ∂(dppPiMeasure μ φ) =
      ∫ t : ℝ, f t * gramKernel φ t t ∂μ := by
  have h1 := integral_sum_emb_dppPiMeasure (r := 1) hφ hortho hf
  rw [show (fun x : Fin N → ℝ ↦ ∑ e : Fin 1 ↪ Fin N, ∏ a : Fin 1, f (x (e a))) =
        fun x ↦ ∑ i : Fin N, f (x i) from funext fun x ↦
          Finset.sum_bij (fun e _ ↦ e 0) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Function.Embedding.ext fun a ↦ by rw [Fin.eq_zero a]; exact h)
            (fun i _ ↦ ⟨⟨fun _ ↦ i, fun a b _ ↦ by rw [Fin.eq_zero a, Fin.eq_zero b]⟩,
              Finset.mem_univ _, rfl⟩) (fun _ _ ↦ by simp),
      show (fun y : Fin 1 → ℝ ↦ (∏ a : Fin 1, f (y a)) * (gramKernelMatrix (gramKernel φ) y).det) =
        fun y ↦ ∏ a : Fin 1, (f (y a) * gramKernel φ (y a) (y a)) from funext fun _ ↦ by simp,
      MeasureTheory.integral_fintype_prod_eq_prod (f := fun (_ : Fin 1) t ↦ f t * gramKernel φ t t)]
    at h1
  simpa using h1

/-- Normalized empirical average (`r = 1`): `𝔼[N⁻¹ ∑ i, f(x_i)] = N⁻¹ ∫ f(t) K(t, t) dμ(t)`. -/
theorem integral_avg_sum_dppPiMeasure {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0)
    {f : ℝ → ℝ} (hf : ∀ i j, Integrable (fun t ↦ f t * φ i t * φ j t) μ) :
    ∫ x : Fin N → ℝ, ((N : ℝ)⁻¹ * ∑ i : Fin N, f (x i)) ∂(dppPiMeasure μ φ) =
      (N : ℝ)⁻¹ * ∫ t : ℝ, f t * gramKernel φ t t ∂μ := by
  rw [integral_const_mul, integral_sum_dppPiMeasure hφ hortho hf]

/-- Summability of the exponential generating series of projection DPP partition functions. -/
theorem summable_dpp_generating_series (φ : ∀ n : ℕ, Fin n → ℝ → ℝ)
    (hφ : ∀ n i j, Integrable (fun t ↦ φ n i t * φ n j t) μ)
    (hortho : ∀ n i j, ∫ t, φ n i t * φ n j t ∂μ = if i = j then 1 else 0) (c : ℝ) :
    Summable fun n : ℕ ↦ c ^ n / (n.factorial : ℝ) *
      ∫ x : Fin n → ℝ, detDensity (φ n) x ∂(Measure.pi fun _ : Fin n ↦ μ) :=
  (Real.summable_pow_div_factorial c).congr fun n ↦ by
    rw [integral_detDensity_eq_one_of_integrable_mul (hφ n) (hortho n), mul_one]

/-- Exponential generating series evaluation: `∑' n, c^n / n! * ∫ ρ_n = exp c`. -/
theorem tsum_dpp_generating_series (φ : ∀ n : ℕ, Fin n → ℝ → ℝ)
    (hφ : ∀ n i j, Integrable (fun t ↦ φ n i t * φ n j t) μ)
    (hortho : ∀ n i j, ∫ t, φ n i t * φ n j t ∂μ = if i = j then 1 else 0) (c : ℝ) :
    ∑' n : ℕ, c ^ n / (n.factorial : ℝ) *
        ∫ x : Fin n → ℝ, detDensity (φ n) x ∂(Measure.pi fun _ : Fin n ↦ μ) =
      Real.exp c := by
  rw [tsum_congr fun n ↦ by
      rw [integral_detDensity_eq_one_of_integrable_mul (hφ n) (hortho n), mul_one],
    Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp c).tsum_eq

end SigmaFiniteBase

/-! ### Compression matrix and average characteristic polynomial identity -/

/-- The `N × N` compression matrix of multiplication by `g` in the basis `φ : Fin N → ℝ → ℝ`
with respect to `μ`: `(M_N)_{i, j} = ∫ g(t) φ_i(t) φ_j(t) dμ(t)`. -/
def dppCompressionMatrix (μ : Measure ℝ) {N : ℕ} (φ : Fin N → ℝ → ℝ) (g : ℝ → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ ∫ t, g t * φ i t * φ j t ∂μ

theorem dppCompressionMatrix_def (μ : Measure ℝ) {N : ℕ} (φ : Fin N → ℝ → ℝ) (g : ℝ → ℝ) :
    dppCompressionMatrix μ φ g = Matrix.of fun i j ↦ ∫ t, g t * φ i t * φ j t ∂μ := by rfl

@[simp, grind =]
theorem dppCompressionMatrix_apply (μ : Measure ℝ) {N : ℕ} (φ : Fin N → ℝ → ℝ) (g : ℝ → ℝ)
    (i j : Fin N) : dppCompressionMatrix μ φ g i j = ∫ t, g t * φ i t * φ j t ∂μ := by rfl

@[simp]
theorem dppCompressionMatrix_zero (μ : Measure ℝ) {N : ℕ} (φ : Fin N → ℝ → ℝ) :
    dppCompressionMatrix μ φ (0 : ℝ → ℝ) = 0 := by ext i j; simp

/-- For an orthonormal family `φ`, the compression matrix of `1` is the identity matrix. -/
theorem dppCompressionMatrix_one (μ : Measure ℝ) {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0) :
    dppCompressionMatrix μ φ (fun _ ↦ 1) = 1 := by ext i j; simp [Matrix.one_apply, hortho]

/-- `dppCompressionMatrix μ φ g` is symmetric for any `μ`, `φ`, and `g`. -/
theorem isSymm_dppCompressionMatrix (μ : Measure ℝ) {N : ℕ} (φ : Fin N → ℝ → ℝ) (g : ℝ → ℝ) :
    (dppCompressionMatrix μ φ g).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, dppCompressionMatrix_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)

/-- `dppCompressionMatrix μ φ g` is Hermitian (real symmetric) for any `μ`, `φ`, and `g`. -/
theorem isHermitian_dppCompressionMatrix (μ : Measure ℝ) {N : ℕ} (φ : Fin N → ℝ → ℝ) (g : ℝ → ℝ) :
    (dppCompressionMatrix μ φ g).IsHermitian := isSymm_dppCompressionMatrix μ φ g

/-- Trace of the compression matrix equals `∫ g(t) K(t, t) dμ(t)`. -/
theorem trace_dppCompressionMatrix {μ : Measure ℝ} {N : ℕ} {φ : Fin N → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : ∀ i, Integrable (fun t ↦ g t * φ i t * φ i t) μ) :
    (dppCompressionMatrix μ φ g).trace = ∫ t : ℝ, g t * gramKernel φ t t ∂μ := by
  simp only [Matrix.trace, Matrix.diag_apply, dppCompressionMatrix_apply]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hg i]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    simp only [gramKernel_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- The Fredholm series of the finite-rank kernel `gramKernel φ` has finite support (`k ≤ N`),
hence is unconditionally `Summable` for every `t : ℝ`. -/
theorem summable_fredholm_dppCompressionMatrix (μ : Measure ℝ) {N : ℕ}
    (φ : Fin N → ℝ → ℝ) (g : ℝ → ℝ) (t : ℝ) :
    Summable fun k : ℕ ↦ t ^ k / (k.factorial : ℝ) * ∫ y : Fin k → ℝ,
      (∏ a : Fin k, g (y a)) * (gramKernelMatrix (gramKernel φ) y).det
        ∂(Measure.pi fun _ : Fin k ↦ μ) :=
  summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun k hk ↦ by
    have hNk : N < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    simp [show (fun y : Fin k → ℝ ↦ (∏ a : Fin k, g (y a)) *
      (gramKernelMatrix (gramKernel φ) y).det) = 0 from
      funext fun y ↦ by simp [det_gramKernelMatrix_eq_zero_of_lt hNk]]

private lemma sum_emb_prod_eq_factorial_mul_sum_powersetCard {N k : ℕ} (a : Fin N → ℝ) :
    ∑ e : Fin k ↪ Fin N, ∏ i : Fin k, a (e i) =
      (k.factorial : ℝ) * ∑ s ∈ Finset.univ.powersetCard k, ∏ i ∈ s, a i := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin N)).powersetCard k) (g := fun e : Fin k ↪ Fin N ↦
      Finset.univ.map e) (f := fun e : Fin k ↪ Fin N ↦ ∏ i : Fin k, a (e i))
    (fun _ _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  rw [Finset.sum_congr rfl fun e he ↦ (show ∏ i : Fin k, a (e i) = ∏ i ∈ s, a i by
        rw [← (Finset.mem_filter.mp he).2, Finset.prod_map]),
    Finset.sum_const, nsmul_eq_mul]; congr 1
  have hbij : (Finset.univ.filter (fun e : Fin k ↪ Fin N ↦ Finset.univ.map e = s)).card =
      Fintype.card (Fin k ↪ {i : Fin N // i ∈ s}) := Finset.card_bij
    (fun e he ↦ ⟨fun i ↦ ⟨e i, (Finset.mem_filter.mp he).2 ▸ Finset.mem_map.mpr
      ⟨i, Finset.mem_univ _, rfl⟩⟩, fun _ _ h ↦ e.injective (congrArg Subtype.val h)⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Function.Embedding.ext fun i ↦
      congrArg (fun q : Fin k ↪ {x : Fin N // x ∈ s} ↦ (q i).val) h)
    (fun q _ ↦ ⟨q.trans (Function.Embedding.subtype _), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.eq_of_subset_of_card_le (fun _ hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx; exact (q i).property) (by simp [hcard])⟩,
      by ext i; rfl⟩)
  exact_mod_cast (by
    rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, hcard,
      Nat.descFactorial_self] :
    (Finset.univ.filter (fun e : Fin k ↪ Fin N ↦ Finset.univ.map e = s)).card = k.factorial)

private lemma prod_sub_eq_sum_Icc {N : ℕ} (z : ℝ) (a : Fin N → ℝ) :
    ∏ i : Fin N, (z - a i) = z ^ N + ∑ k ∈ Finset.Icc 1 N,
      (-1 : ℝ) ^ k * z ^ (N - k) / (k.factorial : ℝ) *
        ∑ e : Fin k ↪ Fin N, ∏ j : Fin k, a (e j) := by
  classical
  have h1 : ∏ i : Fin N, (z - a i) =
      ∑ s : Finset (Fin N), (-1 : ℝ) ^ s.card * z ^ (N - s.card) * ∏ i ∈ s, a i := by
    rw [show (fun i : Fin N ↦ z - a i) = fun i ↦ (-a i) + z from funext fun _ ↦ by ring,
      Fintype.prod_add]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [Finset.prod_neg, Finset.prod_const, Finset.card_compl, Fintype.card_fin]; ring
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (N + 1))
      (g := fun s : Finset (Fin N) ↦ s.card) (fun s _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using Finset.card_le_univ s))),
    Finset.sum_range_succ', show (Finset.univ : Finset (Finset (Fin N))).filter
      (fun s ↦ s.card = 0) = {∅} by ext s; simp [Finset.card_eq_zero], Finset.sum_singleton]
  simp only [Finset.card_empty, pow_zero, Nat.sub_zero, one_mul, Finset.prod_empty, mul_one]
  have hrange : (Finset.range N).map ⟨Nat.succ, Nat.succ_injective⟩ = Finset.Icc 1 N := by
    ext k; simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk, Finset.mem_Icc]
    exact ⟨fun ⟨_, _, h⟩ ↦ by omega, fun _ ↦ ⟨k - 1, by omega, by omega⟩⟩
  rw [add_comm, ← hrange, Finset.sum_map]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]; simp only [Nat.succ_eq_add_one]; set k := m + 1
  have hfilt : (Finset.univ : Finset (Finset (Fin N))).filter (fun s ↦ s.card = k) =
      (Finset.univ : Finset (Fin N)).powersetCard k := by ext s; simp [Finset.mem_powersetCard]
  have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  change ∑ s ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun s ↦ s.card = k), _ =
    (-1 : ℝ) ^ k * z ^ (N - k) / (k.factorial : ℝ) * ∑ e : Fin k ↪ Fin N, ∏ j : Fin k, a (e j)
  rw [hfilt, sum_emb_prod_eq_factorial_mul_sum_powersetCard a,
    show ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k, (-1 : ℝ) ^ s.card * z ^ (N - s.card) *
        ∏ i ∈ s, a i = (-1 : ℝ) ^ k * z ^ (N - k) *
          ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ i ∈ s, a i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s hs ↦ by
        rw [(Finset.mem_powersetCard.mp hs).2]]
  field_simp [hne]

section Charpoly

variable {μ : Measure ℝ} [SigmaFinite μ]

/-- **Average characteristic polynomial identity (Andréief determinant form)**: for any
`SigmaFinite` measure `μ`, orthonormal `φ`, and possibly unbounded `g` with `g * φ_i * φ_j ∈ L¹(μ)`,
`∫ (∏ i, (z - g (x i))) * detDensity φ x d(μ^⊗N) = (dppCompressionMatrix μ φ g).charpoly.eval z`. -/
theorem integral_prod_sub_mul_detDensity_eq_eval_charpoly {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0)
    {g : ℝ → ℝ} (hg : ∀ i j, Integrable (fun t ↦ g t * φ i t * φ j t) μ) (z : ℝ) :
    ∫ x : Fin N → ℝ, (∏ i : Fin N, (z - g (x i))) * detDensity φ x
        ∂(Measure.pi fun _ : Fin N ↦ μ) = ((dppCompressionMatrix μ φ g).charpoly).eval z := by
  let ψ : Fin N → ℝ → ℝ := fun j t ↦ (z - g t) * φ j t
  have hpw (x : Fin N → ℝ) : (∏ i : Fin N, (z - g (x i))) * detDensity φ x =
      (N.factorial : ℝ)⁻¹ * ((Matrix.of fun i j : Fin N ↦ φ j (x i)).det *
        (Matrix.of fun i j : Fin N ↦ ψ j (x i)).det) := by
    rw [show (Matrix.of fun i j : Fin N ↦ ψ j (x i)) = Matrix.diagonal (fun i ↦ z - g (x i)) *
        (Matrix.of fun i j ↦ φ j (x i)) from Matrix.ext fun _ _ ↦ by simp [ψ, Matrix.diagonal_mul],
      Matrix.det_mul, Matrix.det_diagonal, detDensity_eq_mul_sq, sq]; ring
  have hpeq (i j : Fin N) : (fun t ↦ φ i t * ψ j t) = fun t ↦ z * (φ i t * φ j t) -
      g t * φ i t * φ j t := funext fun _ ↦ by dsimp only [ψ]; ring
  have hpair (i j : Fin N) : Integrable (fun t ↦ φ i t * ψ j t) μ :=
    hpeq i j ▸ ((hφ i j).const_mul z).sub (hg i j)
  rw [show (fun x : Fin N → ℝ ↦ (∏ i : Fin N, (z - g (x i))) * detDensity φ x) = _ from
      funext hpw, integral_const_mul, andreief_integral_eq_det_measure hpair, Matrix.eval_charpoly]
  congr 1; ext i j
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.scalar_apply, dppCompressionMatrix_apply]
  rw [hpeq, integral_sub ((hφ i j).const_mul z) (hg i j), integral_const_mul, hortho i j]
  by_cases hij : i = j <;> simp [hij]

/-- `dppPiMeasure` form of the average characteristic polynomial identity. -/
theorem integral_prod_sub_dppPiMeasure_eq_eval_charpoly {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0)
    {g : ℝ → ℝ} (hg : ∀ i j, Integrable (fun t ↦ g t * φ i t * φ j t) μ) (z : ℝ) :
    ∫ x : Fin N → ℝ, (∏ i : Fin N, (z - g (x i))) ∂(dppPiMeasure μ φ) =
      ((dppCompressionMatrix μ φ g).charpoly).eval z := by
  rw [integral_dppPiMeasure_eq (integrable_detDensity_of_integrable_mul hφ).aestronglyMeasurable,
    integral_prod_sub_mul_detDensity_eq_eval_charpoly hφ hortho hg z]

/-- **Fredholm expansion identity** for `charpoly(dppCompressionMatrix μ φ g).eval z` without
requiring boundedness of `g`. -/
theorem eval_charpoly_dppCompressionMatrix_eq_fredholm {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) μ)
    (hortho : ∀ i j, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0)
    {g : ℝ → ℝ} (hg : ∀ i j, Integrable (fun t ↦ g t * φ i t * φ j t) μ) (z : ℝ) :
    ((dppCompressionMatrix μ φ g).charpoly).eval z = z ^ N + ∑ k ∈ Finset.Icc 1 N,
      (-1 : ℝ) ^ k * z ^ (N - k) / (k.factorial : ℝ) *
        ∫ y : Fin k → ℝ, (∏ a : Fin k, g (y a)) * (gramKernelMatrix (gramKernel φ) y).det
          ∂(Measure.pi fun _ : Fin k ↦ μ) := by
  rw [← integral_prod_sub_mul_detDensity_eq_eval_charpoly hφ hortho hg z]
  have hintk (k : ℕ) : Integrable (fun x : Fin N → ℝ ↦
      ((-1 : ℝ) ^ k * z ^ (N - k) / (k.factorial : ℝ)) *
        ((∑ e : Fin k ↪ Fin N, ∏ a : Fin k, g (x (e a))) * detDensity φ x))
      (Measure.pi fun _ : Fin N ↦ μ) := by
    refine Integrable.const_mul ?_ _
    rw [show (fun x : Fin N → ℝ ↦ (∑ e : Fin k ↪ Fin N, ∏ a : Fin k, g (x (e a))) *
        detDensity φ x) = fun x ↦ ∑ e : Fin k ↪ Fin N, (∏ a : Fin k, g (x (e a))) *
          detDensity φ x from funext fun _ ↦ Finset.sum_mul Finset.univ _ _]
    exact integrable_finsetSum Finset.univ fun e _ ↦
      integrable_emb_prod_mul_detDensity_measure hφ (fun _ ↦ hg) e
  rw [show (fun x : Fin N → ℝ ↦ (∏ i : Fin N, (z - g (x i))) * detDensity φ x) = fun x ↦
        z ^ N * detDensity φ x + ∑ k ∈ Finset.Icc 1 N,
          ((-1 : ℝ) ^ k * z ^ (N - k) / (k.factorial : ℝ)) *
            ((∑ e : Fin k ↪ Fin N, ∏ a : Fin k, g (x (e a))) * detDensity φ x) from
      funext fun x ↦ by
        rw [prod_sub_eq_sum_Icc z (fun i ↦ g (x i)), add_mul, Finset.sum_mul]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring),
    integral_add ((integrable_detDensity_of_integrable_mul hφ).const_mul (z ^ N))
      (integrable_finsetSum (Finset.Icc 1 N) fun k _ ↦ hintk k),
    integral_const_mul, integral_detDensity_eq_one_of_integrable_mul hφ hortho, mul_one,
    integral_finsetSum (Finset.Icc 1 N) fun k _ ↦ hintk k]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [integral_const_mul, integral_sum_emb_mul_detDensity_measure hφ hortho hg])

end Charpoly

/-! ### Concrete `[Nontrivial]` two-point witnesses -/

private lemma integral_twoPoint (f : ℝ → ℝ) :
    ∫ t, f t ∂(Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)) = f 0 + f 1 := by
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]

private lemma integrable_twoPoint (f : ℝ → ℝ) :
    Integrable f (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)) :=
  Integrable.add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))

private lemma twoPoint_ortho :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
    let φ : Fin 2 → ℝ → ℝ := ![({0} : Set ℝ).indicator 1, ({1} : Set ℝ).indicator 1]
    ∀ i j : Fin 2, ∫ t, φ i t * φ j t ∂μ = if i = j then 1 else 0 := by
  intro μ φ i j; rw [integral_twoPoint]; fin_cases i <;> fin_cases j <;> simp [φ]

/-- Non-vacuity witness on `N = 2`, `μ = δ_0 + δ_1`, `φ = ![1_{0}, 1_{1}]`: `dppPiMeasure μ φ`
is a probability measure, `detDensity φ ![0, 1] = 1 / 2`, and `detDensity φ ![0, 0] = 0`. -/
theorem isProbabilityMeasure_dppPiMeasure_twoPoint_witness :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
    let φ : Fin 2 → ℝ → ℝ := ![({0} : Set ℝ).indicator 1, ({1} : Set ℝ).indicator 1]
    IsProbabilityMeasure (dppPiMeasure μ φ) ∧
      detDensity φ ![0, 1] = 1 / 2 ∧ detDensity φ ![0, 0] = 0 := by
  intro μ φ
  refine ⟨isProbabilityMeasure_dppPiMeasure_of_integrable_mul
    (fun _ _ ↦ integrable_twoPoint _) twoPoint_ortho, ?_, ?_⟩
  · rw [detDensity_eq_mul_sq, Matrix.det_fin_two]; simp [φ, Nat.factorial]
  · rw [detDensity_eq_mul_sq, Matrix.det_fin_two]; simp [φ]

/-- Concrete witness for the average characteristic polynomial identity on `N = 2`,
`μ = δ_0 + δ_1`, and `g(t) = 2 t + 1`: `charpoly(M_2).eval z = (z - 1) * (z - 3)`. -/
theorem eval_charpoly_dppCompressionMatrix_twoPoint_witness (z : ℝ) :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
    let φ : Fin 2 → ℝ → ℝ := ![({0} : Set ℝ).indicator 1, ({1} : Set ℝ).indicator 1]
    let g : ℝ → ℝ := fun t ↦ 2 * t + 1
    ∫ x : Fin 2 → ℝ, (∏ i : Fin 2, (z - g (x i))) ∂(dppPiMeasure μ φ) = (z - 1) * (z - 3) ∧
      ((dppCompressionMatrix μ φ g).charpoly).eval z = (z - 1) * (z - 3) := by
  intro μ φ g
  have hchar : ((dppCompressionMatrix μ φ g).charpoly).eval z = (z - 1) * (z - 3) := by
    rw [Matrix.eval_charpoly, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, dppCompressionMatrix_apply, μ,
      integral_twoPoint, φ, g]; norm_num
  exact ⟨by rw [integral_prod_sub_dppPiMeasure_eq_eval_charpoly (fun _ _ ↦ integrable_twoPoint _)
      twoPoint_ortho (fun _ _ ↦ integrable_twoPoint _) z, hchar], hchar⟩

/-- Sharpness witness: scaling `φ` by `2` on `N = 2`, `μ = δ_0 + δ_1` gives total mass `16 ≠ 1`. -/
theorem integral_detDensity_scaled_twoPoint_ne_one :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
    let φ : Fin 2 → ℝ → ℝ :=
      ![fun t ↦ 2 * ({0} : Set ℝ).indicator 1 t, fun t ↦ 2 * ({1} : Set ℝ).indicator 1 t]
    ∫ x : Fin 2 → ℝ, detDensity φ x ∂(Measure.pi fun _ : Fin 2 ↦ μ) = 16 := by
  intro μ φ
  rw [detDensity_eq_fun_mul, integral_const_mul,
    andreief_integral_eq_det_measure (fun _ _ ↦ integrable_twoPoint _), Matrix.det_fin_two]
  simp only [Matrix.of_apply, integral_twoPoint, φ]; norm_num

end ProbabilityTheory
