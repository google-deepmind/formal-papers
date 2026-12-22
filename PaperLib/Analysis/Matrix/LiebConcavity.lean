module

public import Mathlib.Analysis.Convex.Integral
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.Analysis.Matrix.Exponential.Log

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Trace Exponential Convexity, Joint Convexity of Relative Entropy, and Lieb's Concavity Theorem

For Hermitian and positive definite matrices over an `RCLike` field `𝕜` ($\mathbb{R}$ or
$\mathbb{C}$), with explicit real specializations to `Matrix n n ℝ`, this module proves:
convexity and Loewner monotonicity of the trace exponential via Klein's inequality; operator
monotonicity of `cfc Real.log` via `PosDef.inv_le_inv`; the Matrix Bernstein MGF quadratic bound;
joint convexity of relative entropy via `quadOverLin` on `ρ ⊗ₖ 1` and `s • (ρ ⊗ₖ 1) + 1 ⊗ₖ σᵀ`;
Lieb's concavity theorem; finite-sum and Bochner-integral Jensen corollaries; and `2 × 2` witnesses.

## Main declarations

- `convexOn_re_trace_exp`, `convexOn_trace_exp_real`, `convexOn_trace_exp_isSymm_real`,
  `convexOn_trace_exp_sub_one_real`, `re_trace_exp_le_of_le`, `trace_exp_le_of_le_real`.
- `one_add_le_exp_of_isHermitian`, `monotoneOn_cfc_log`, `cfc_log_le_cfc_log_of_le`,
  `exp_smul_le_one_add_add_sq_of_isHermitian`, `exp_smul_le_one_add_add_sq`.
- `convexOn_re_relativeEntropy_posDef`, `jointConvex_re_relativeEntropy_posDef`,
  `jointConvex_relativeEntropy_posDef`.
- `concaveOn_re_trace_exp_add_cfc_log`, `concaveOn_trace_exp_add_cfc_log_real`,
  `finset_sum_weight_re_trace_exp_add_cfc_log_le`, `finset_sum_weight_re_trace_exp_add_le`,
  `finset_sum_weight_trace_exp_add_le`, `integral_exp_mem_Icc_real`, `posDef_integral_exp_real`,
  `integral_trace_exp_add_le_real`.
- `lieb_concavity_witness_fin_two`, `exp_smul_le_witness_fin_two`,
  `not_exp_smul_le_of_mul_ge_three_fin_two`, `not_exp_le_exp_of_le_fin_two`.

## Source correspondence

- `convexOn_re_trace_exp`, `convexOn_trace_exp_real`,
  `convexOn_trace_exp_isSymm_real`, `convexOn_trace_exp_sub_one_real`, `re_trace_exp_le_of_le`,
  `trace_exp_le_of_le_real`.
- `one_add_le_exp_of_isHermitian`, `monotoneOn_cfc_log`,
  `cfc_log_le_cfc_log_of_le`, `exp_smul_le_one_add_add_sq_of_isHermitian`,
  `exp_smul_le_one_add_add_sq`.
- `convexOn_re_relativeEntropy_posDef`,
  `jointConvex_re_relativeEntropy_posDef`, `jointConvex_relativeEntropy_posDef`.
- `concaveOn_re_trace_exp_add_cfc_log`,
  `concaveOn_trace_exp_add_cfc_log_real`, `finset_sum_weight_re_trace_exp_add_cfc_log_le`,
  `finset_sum_weight_re_trace_exp_add_le`, `finset_sum_weight_trace_exp_add_le`,
  `integral_exp_mem_Icc_real`, `posDef_integral_exp_real`, `integral_trace_exp_add_le_real`.
- `lieb_concavity_witness_fin_two`,
  `exp_smul_le_witness_fin_two`, `not_exp_smul_le_of_mul_ge_three_fin_two`,
  `not_exp_le_exp_of_le_fin_two`.
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace Set Topology
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder

namespace Matrix

/-! ### Internal Helpers -/

private def vecOne (n 𝕜 : Type*) [DecidableEq n] [Zero 𝕜] [One 𝕜] : n × n → 𝕜 :=
  fun p ↦ if p.1 = p.2 then 1 else 0

private lemma isHermitian_smul_real {𝕜 n : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]

private lemma continuousOn_relEntTerm {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M) :
    ContinuousOn (fun s : ℝ ↦ a ^ 2 / (s * a + b) - a / (s + 1)) (uIcc 0 M) := by
  rw [uIcc_of_le hM]
  exact (continuousOn_const.div (by fun_prop) fun s hs ↦
    ne_of_gt (by have := hs.1; positivity)).sub
    (continuousOn_const.div (by fun_prop) fun s hs ↦ ne_of_gt (by linarith [hs.1]))

private lemma scalar_relEnt_integral {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M) :
    ∫ s in (0 : ℝ)..M, (a ^ 2 / (s * a + b) - a / (s + 1)) =
      a * Real.log ((M * a + b) / (M + 1)) - a * Real.log b := by
  let F : ℝ → ℝ := (fun s ↦ a * Real.log (s * a + b)) - (fun s ↦ a * Real.log (s + 1))
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) M,
      HasDerivAt F (a ^ 2 / (s * a + b) - a / (s + 1)) s := fun s hs ↦ by
    rw [uIcc_of_le hM] at hs; have := hs.1
    have hd1 : HasDerivAt (fun x : ℝ ↦ x * a + b) a s := by
      simpa only [one_mul] using ((hasDerivAt_id' s).mul_const a).add_const b
    convert ((hd1.log (ne_of_gt (by positivity))).const_mul a).sub
      ((((hasDerivAt_id' s).add_const (1 : ℝ)).log (ne_of_gt (by linarith))).const_mul a) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuousOn_relEntTerm ha hb hM).intervalIntegrable]
  simp only [F, Pi.sub_apply, zero_mul, zero_add, Real.log_one, mul_zero, sub_zero]
  rw [Real.log_div (ne_of_gt (by positivity)) (ne_of_gt (by linarith))]; ring

private lemma tendsto_scalar_relEnt_integral {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun M : ℝ ↦ a * Real.log ((M * a + b) / (M + 1)) - a * Real.log b)
      atTop (𝓝 (a * Real.log a - a * Real.log b)) := by
  have hrat : Tendsto (fun M : ℝ ↦ (M * a + b) / (M + 1)) atTop (𝓝 a) := by
    have h1 : Tendsto (fun M : ℝ ↦ (a + b * M⁻¹) / (1 + M⁻¹)) atTop
        (𝓝 ((a + b * 0) / (1 + 0))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).div
        (tendsto_const_nhds.add tendsto_inv_atTop_zero) (by norm_num)
    simp only [mul_zero, add_zero, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    have hM1 : M + 1 ≠ 0 := by linarith
    field_simp [hM.ne', hM1]
  exact (((Real.continuousAt_log ha.ne').tendsto.comp hrat).const_mul a).sub_const _

private lemma intervalIntegrable_sum_relEntTerm {ι : Type*} [Fintype ι] {a b w : ι → ℝ}
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) {f : ℝ → ℝ}
    (hf : ∀ s, 0 ≤ s → f s = ∑ k, (a k ^ 2 / (s * a k + b k) - a k / (s + 1)) * w k)
    {M : ℝ} (hM : 0 ≤ M) : IntervalIntegrable f volume 0 M :=
  (continuousOn_finsetSum Finset.univ fun k _ ↦
    (continuousOn_relEntTerm (ha k) (hb k) hM).mul continuousOn_const).intervalIntegrable.congr
    fun s hs ↦ by rw [uIoc_of_le hM] at hs; exact (hf s hs.1.le).symm

private lemma tendsto_integral_sum_relEntTerm {ι : Type*} [Fintype ι] {a b w : ι → ℝ}
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) {f : ℝ → ℝ}
    (hf : ∀ s, 0 ≤ s → f s = ∑ k, (a k ^ 2 / (s * a k + b k) - a k / (s + 1)) * w k) :
    Tendsto (fun M : ℝ ↦ ∫ s in (0 : ℝ)..M, f s) atTop
      (𝓝 (∑ k, (a k * Real.log (a k) - a k * Real.log (b k)) * w k)) := by
  refine (tendsto_finsetSum Finset.univ fun k _ ↦
    (tendsto_scalar_relEnt_integral (ha k) (b k)).mul_const (w k)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  have hint (k : ι) : IntervalIntegrable
      (fun s : ℝ ↦ (a k ^ 2 / (s * a k + b k) - a k / (s + 1)) * w k) volume 0 M :=
    ((continuousOn_relEntTerm (ha k) (hb k) hM).mul continuousOn_const).intervalIntegrable
  symm; rw [intervalIntegral.integral_congr (g := fun s ↦ ∑ k,
        (a k ^ 2 / (s * a k + b k) - a k / (s + 1)) * w k)
      (fun s hs ↦ by rw [uIcc_of_le hM] at hs; exact hf s hs.1),
    intervalIntegral.integral_finsetSum (s := Finset.univ) fun k _ ↦ hint k]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [intervalIntegral.integral_mul_const, scalar_relEnt_integral (ha k) (hb k) hM]

private lemma re_star_dotProduct_conj_diagonal {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (W : Matrix m m 𝕜) (d : m → ℝ) (v : m → 𝕜) :
    RCLike.re (star v ⬝ᵥ (W * diagonal (fun p ↦ (d p : 𝕜)) * Wᴴ) *ᵥ v) =
      ∑ p, d p * ‖(Wᴴ *ᵥ v) p‖ ^ 2 := by
  have hvec : star v ᵥ* W = star (Wᴴ *ᵥ v) := by
    ext p; simp only [vecMul, dotProduct, Pi.star_apply, mulVec, conjTranspose_apply, star_sum,
      star_mul, star_star]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvec]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
      RCLike.ofReal_re]

private lemma convex_Icc_real {n : Type*} (A B : Matrix n n ℝ) : Convex ℝ (Set.Icc A B) := by
  intro X hX Y hY a c ha hc hac
  have h1 : a • (X - A) + c • (Y - A) = a • X + c • Y - A := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hac, one_smul]
  have h2 : a • (B - X) + c • (B - Y) = B - (a • X + c • Y) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hac, one_smul]
  exact ⟨Matrix.le_iff.mpr (h1 ▸ ((Matrix.le_iff.mp hX.1).smul ha).add
    ((Matrix.le_iff.mp hY.1).smul hc)), Matrix.le_iff.mpr (h2 ▸
    ((Matrix.le_iff.mp hX.2).smul ha).add ((Matrix.le_iff.mp hY.2).smul hc))⟩

section Main

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-! ### Convexity and Monotonicity of the Trace Exponential -/

private lemma klein_posDef {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    RCLike.re ρ.trace - RCLike.re σ.trace ≤
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
  have h := hρ.posSemidef.re_trace_sub_trace_le_relativeEntropy hσ.posSemidef
  rw [relativeEntropy_of_posDef hσ, EReal.coe_le_coe_iff, map_sub] at h; exact h

/-- Convexity of `H ↦ RCLike.re (NormedSpace.exp H).trace` on Hermitian matrices via Klein. -/
theorem convexOn_re_trace_exp :
    ConvexOn ℝ {H : Matrix n n 𝕜 | H.IsHermitian} (fun H ↦ RCLike.re (exp H).trace) := by
  refine ⟨fun A hA B hB a b _ _ _ ↦ (isHermitian_smul_real hA a).add (isHermitian_smul_real hB b),
    fun A hA B hB a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hA hB
  set H := a • A + b • B; set ρ := exp H
  have hH : H.IsHermitian := (isHermitian_smul_real hA a).add (isHermitian_smul_real hB b)
  have hkA := klein_posDef hH.posDef_exp hA.posDef_exp; rw [hH.cfc_log_exp, hA.cfc_log_exp] at hkA
  have hkB := klein_posDef hH.posDef_exp hB.posDef_exp; rw [hH.cfc_log_exp, hB.cfc_log_exp] at hkB
  have hlin : a * RCLike.re (ρ * (H - A)).trace + b * RCLike.re (ρ * (H - B)).trace = 0 := by
    have hcomb : a • (H - A) + b • (H - B) = 0 := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
    simpa only [trace_add, trace_smul, trace_zero, map_add, map_zero, RCLike.smul_re] using
      congrArg (fun M : Matrix n n 𝕜 ↦ RCLike.re M.trace) (show a • (ρ * (H - A)) +
        b • (ρ * (H - B)) = 0 by rw [← mul_smul_comm, ← mul_smul_comm, ← mul_add, hcomb, mul_zero])
  have hsum := (add_le_add (mul_le_mul_of_nonneg_left hkA ha)
    (mul_le_mul_of_nonneg_left hkB hb)).trans_eq hlin
  have h1 : a * RCLike.re ρ.trace + b * RCLike.re ρ.trace = RCLike.re ρ.trace := by
    rw [← add_mul, hab, one_mul]
  change RCLike.re ρ.trace ≤ a * RCLike.re (exp A).trace + b * RCLike.re (exp B).trace; linarith

/-- Real specialization of `convexOn_re_trace_exp` on `{H : Matrix n n ℝ | H.IsHermitian}`. -/
theorem convexOn_trace_exp_real :
    ConvexOn ℝ {H : Matrix n n ℝ | H.IsHermitian} (fun H ↦ (exp H).trace) := by
  simpa only [RCLike.re_to_real] using (convexOn_re_trace_exp (𝕜 := ℝ) (n := n))

/-- Real specialization of `convexOn_re_trace_exp` on symmetric matrices `{H | H.IsSymm}`. -/
theorem convexOn_trace_exp_isSymm_real :
    ConvexOn ℝ {H : Matrix n n ℝ | H.IsSymm} (fun H ↦ (exp H).trace) :=
  (show {H : Matrix n n ℝ | H.IsSymm} = {H : Matrix n n ℝ | H.IsHermitian} by
    ext H; exact isHermitian_iff_isSymm.symm) ▸ convexOn_trace_exp_real

/-- Real convexity of `H ↦ (NormedSpace.exp H - 1).trace` on symmetric matrices. -/
theorem convexOn_trace_exp_sub_one_real :
    ConvexOn ℝ {H : Matrix n n ℝ | H.IsSymm} (fun H ↦ (exp H - 1).trace) := by
  have h := convexOn_trace_exp_isSymm_real (n := n)
  exact (show (fun H : Matrix n n ℝ ↦ (exp H - 1).trace) =
    fun H ↦ (exp H).trace - (1 : Matrix n n ℝ).trace by ext H; exact trace_sub _ _) ▸
    h.add (concaveOn_const _ h.1).neg

/-- **Loewner monotonicity of the trace exponential** on Hermitian matrices. -/
theorem re_trace_exp_le_of_le {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hab : A ≤ B) :
    RCLike.re (exp A).trace ≤ RCLike.re (exp B).trace := by
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hab
  have hB : B.IsHermitian := by simpa only [add_sub_cancel] using hA.add hBA.isHermitian
  have hk := klein_posDef hA.posDef_exp hB.posDef_exp; rw [hA.cfc_log_exp, hB.cfc_log_exp] at hk
  have hneg : RCLike.re (exp A * (A - B)).trace = -RCLike.re (exp A * (B - A)).trace := by
    rw [show A - B = -(B - A) by abel, mul_neg, trace_neg, map_neg]
  have hnn : 0 ≤ RCLike.re (exp A * (B - A)).trace := by
    rw [show exp A * (B - A) = cfc (fun x : ℝ ↦ x) (exp A) * cfc (fun x : ℝ ↦ x) (B - A) by
      rw [cfc_id' ℝ (exp A) hA.posDef_exp.isHermitian.isSelfAdjoint,
        cfc_id' ℝ (B - A) hBA.isHermitian.isSelfAdjoint],
      IsHermitian.re_trace_cfc_mul_cfc hA.posDef_exp.isHermitian hBA.isHermitian]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hA.posDef_exp.posSemidef.eigenvalues_nonneg i)
        (hBA.eigenvalues_nonneg j)) (sq_nonneg _)
  linarith

/-- Real specialization of Loewner monotonicity of the trace exponential for symmetric matrices. -/
theorem trace_exp_le_of_le_real {A B : Matrix n n ℝ} (hA : A.IsSymm) (hab : A ≤ B) :
    (exp A).trace ≤ (exp B).trace := by
  simpa only [RCLike.re_to_real] using
    re_trace_exp_le_of_le (𝕜 := ℝ) (isHermitian_iff_isSymm.mpr hA) hab

/-! ### Operator Monotonicity of Logarithm and Exponential Comparison Bounds -/

private lemma cfc_real_exp_eq_exp {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    cfc Real.exp A = exp A := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma smul_one_eq_cfc_const {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    c • (1 : Matrix n n 𝕜) = cfc (fun _ : ℝ ↦ c) A := by
  rw [cfc_const c A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

/-- Operator exponential lower bound: `1 + A ≤ NormedSpace.exp A` for every Hermitian matrix `A`. -/
theorem one_add_le_exp_of_isHermitian {A : Matrix n n 𝕜} (hA : A.IsHermitian) : 1 + A ≤ exp A := by
  have hfin := A.finite_real_spectrum
  rw [← cfc_real_exp_eq_exp hA, show (1 : Matrix n n 𝕜) + A = cfc (fun x : ℝ ↦ 1 + x) A by
    rw [cfc_add A (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ x) (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_const (1 : ℝ) A, map_one, cfc_id' ℝ A hA.isSelfAdjoint]]
  exact cfc_mono (fun x _ ↦ by linarith [Real.add_one_le_exp x])
    (hfin.continuousOn _) (hfin.continuousOn _)

private lemma re_quad_cfc_eq_sum {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) (v : n → 𝕜) :
    RCLike.re (star v ⬝ᵥ cfc f A *ᵥ v) =
      ∑ i, f (hA.eigenvalues i) * ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ v) i‖ ^ 2 := by
  rw [hA.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  exact re_star_dotProduct_conj_diagonal _ (fun i ↦ f (hA.eigenvalues i)) v

private lemma cfc_inv_add_eq {A : Matrix n n 𝕜} (hA : A.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    cfc (fun x : ℝ ↦ (t + x)⁻¹) A = (t • (1 : Matrix n n 𝕜) + A)⁻¹ := by
  have hfin := A.finite_real_spectrum
  rw [show t • (1 : Matrix n n 𝕜) + A = cfc (fun x : ℝ ↦ t + x) A by
    rw [cfc_add A (fun _ : ℝ ↦ t) (fun x : ℝ ↦ x) (hfin.continuousOn _) (hfin.continuousOn _),
      ← smul_one_eq_cfc_const hA.isHermitian, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]]
  symm; apply Matrix.inv_eq_right_inv
  rw [← cfc_mul _ _ A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_congr (g := fun _ : ℝ ↦ (1 : ℝ)) fun x hx ↦ ?_, cfc_const (1 : ℝ) A, map_one]
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  exact mul_inv_cancel₀ (ne_of_gt (add_pos_of_nonneg_of_pos ht (hA.eigenvalues_pos i)))

/-- Operator monotonicity of `cfc Real.log` on `{A | A.PosDef}` (over `ℝ` and `ℂ`). -/
theorem monotoneOn_cfc_log :
    MonotoneOn (cfc Real.log : Matrix n n 𝕜 → Matrix n n 𝕜) {A | A.PosDef} := by
  intro A hA B hB hab; rw [Matrix.le_iff]
  have hH : (cfc Real.log B - cfc Real.log A).IsHermitian :=
    (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)).sub
      (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self v⟩
  simp only [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg]
  let g (P : Matrix n n 𝕜) (t : ℝ) : ℝ :=
    RCLike.re (star v ⬝ᵥ ((t • 1 + P)⁻¹ - (t + 1)⁻¹ • (1 : Matrix n n 𝕜)) *ᵥ v)
  have hg_eq {P : Matrix n n 𝕜} (hP : P.PosDef) (t : ℝ) (ht : 0 ≤ t) :
      g P t = ∑ i, ((1 : ℝ) ^ 2 / (t * 1 + hP.isHermitian.eigenvalues i) - 1 / (t + 1)) *
        ‖((hP.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ v) i‖ ^ 2 := by
    simp only [g]
    rw [show (t • (1 : Matrix n n 𝕜) + P)⁻¹ - (t + 1)⁻¹ • (1 : Matrix n n 𝕜) =
        cfc (fun x : ℝ ↦ (1 : ℝ) ^ 2 / (t * 1 + x) - 1 / (t + 1)) P by
      rw [← cfc_inv_add_eq hP ht, smul_one_eq_cfc_const hP.isHermitian (t + 1)⁻¹,
        ← cfc_sub _ _ P (P.finite_real_spectrum.continuousOn _)
          (P.finite_real_spectrum.continuousOn _)]
      exact cfc_congr fun x _ ↦ by simp [one_div]]
    exact re_quad_cfc_eq_sum hP.isHermitian _ v
  have hg_lim {P : Matrix n n 𝕜} (hP : P.PosDef) :
      Tendsto (fun M : ℝ ↦ ∫ t in (0 : ℝ)..M, g P t) atTop
        (𝓝 (-RCLike.re (star v ⬝ᵥ cfc Real.log P *ᵥ v))) := by
    simpa only [Real.log_one, mul_zero, one_mul, zero_sub, neg_mul, Finset.sum_neg_distrib,
      ← re_quad_cfc_eq_sum hP.isHermitian] using tendsto_integral_sum_relEntTerm
        (a := fun _ : n ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) hP.eigenvalues_pos (hg_eq hP)
  have hneg_le : -RCLike.re (star v ⬝ᵥ cfc Real.log B *ᵥ v) ≤
      -RCLike.re (star v ⬝ᵥ cfc Real.log A *ᵥ v) := by
    refine le_of_tendsto_of_tendsto (hg_lim hB) (hg_lim hA) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    refine intervalIntegral.integral_mono_on hM
      (intervalIntegrable_sum_relEntTerm (a := fun _ : n ↦ 1) (fun _ ↦ zero_lt_one)
        hB.eigenvalues_pos (hg_eq hB) hM)
      (intervalIntegrable_sum_relEntTerm (a := fun _ : n ↦ 1) (fun _ ↦ zero_lt_one)
        hA.eigenvalues_pos (hg_eq hA) hM) fun t ht ↦ ?_
    have hAt : (t • (1 : Matrix n n 𝕜) + A).PosDef := by
      simpa only [add_comm] using hA.add_posSemidef (PosDef.one.posSemidef.smul ht.1)
    have hnn := (Matrix.le_iff.mp (hAt.inv_le_inv (add_le_add_right hab _))).re_dotProduct_nonneg v
    simp only [g, sub_mulVec, dotProduct_sub, map_sub] at hnn ⊢; linarith
  linarith

/-- Operator monotonicity of `cfc Real.log`: if `A.PosDef` and `A ≤ B`, then `log A ≤ log B`. -/
theorem cfc_log_le_cfc_log_of_le {A B : Matrix n n 𝕜} (hA : A.PosDef) (hab : A ≤ B) :
    cfc Real.log A ≤ cfc Real.log B :=
  monotoneOn_cfc_log hA (show B.PosDef by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hab)) hab

private lemma two_mul_three_pow_le_factorial (k : ℕ) : 2 * 3 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.factorial_succ, pow_succ]
    calc 2 * (3 ^ k * 3) = 3 * (2 * 3 ^ k) := by ring
      _ ≤ (k + 3) * (k + 2).factorial := Nat.mul_le_mul (by omega) ih

private lemma real_exp_le_one_add_add_bernstein {x b θ : ℝ} (hxb : |x| ≤ b)
    (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    Real.exp (θ * x) ≤ 1 + θ * x + (θ ^ 2 / (2 * (1 - θ * b / 3))) * x ^ 2 := by
  set t : ℝ := θ * x; have hb0 : 0 ≤ b := (abs_nonneg x).trans hxb
  have htabs : |t| ≤ θ * b := by
    rw [abs_mul, abs_of_nonneg hθ]; exact mul_le_mul_of_nonneg_left hxb hθ
  have hshift := (hasSum_nat_add_iff' 2).mpr
    (show HasSum (fun k : ℕ ↦ t ^ k / (k.factorial : ℝ)) (Real.exp t) by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp t)
  rw [show ∑ i ∈ Finset.range 2, t ^ i / (i.factorial : ℝ) = 1 + t by
    simp [Finset.sum_range_succ]] at hshift
  have hle := hasSum_le (fun k : ℕ ↦ by
    have hfac : (2 * 3 ^ k : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast two_mul_three_pow_le_factorial k
    have hnum : t ^ (k + 2) ≤ t ^ 2 * (θ * b) ^ k := (le_abs_self _).trans (by
      rw [abs_pow, pow_add, mul_comm, sq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) htabs k) (sq_nonneg t))
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) hfac).trans_eq
        (by rw [div_pow]; ring))) hshift
    ((hasSum_geometric_of_lt_one (by positivity) (by linarith : θ * b / 3 < 1)).mul_left
      (t ^ 2 / 2))
  have hne : 1 - θ * b / 3 ≠ 0 := by linarith
  have hsimp : (t ^ 2 / 2) * (1 - θ * b / 3)⁻¹ = (θ ^ 2 / (2 * (1 - θ * b / 3))) * x ^ 2 := by
    simp only [t]; field_simp [hne]
  linarith

open scoped Matrix.Norms.L2Operator in
private lemma abs_mem_spectrum_le_norm {X : Matrix n n 𝕜} (hX : X.IsHermitian) {x : ℝ}
    (hx : x ∈ spectrum ℝ X) : |x| ≤ ‖X‖ := by
  rw [hX.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  rw [hX.l2_opNorm_eq_norm_eigenvalues]; exact norm_le_pi_norm hX.eigenvalues i

open scoped Matrix.Norms.L2Operator in
/-- **Matrix Bernstein MGF inequality** for Hermitian matrices (`‖X‖ ≤ b`, `0 ≤ θ`, `θ * b < 3`). -/
theorem exp_smul_le_one_add_add_sq_of_isHermitian {X : Matrix n n 𝕜} (hX : X.IsHermitian)
    {b θ : ℝ} (hXb : ‖X‖ ≤ b) (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    exp (θ • X) ≤ 1 + θ • X + (θ ^ 2 / (2 * (1 - θ * b / 3))) • X ^ 2 := by
  set c : ℝ := θ ^ 2 / (2 * (1 - θ * b / 3)); have hfin := X.finite_real_spectrum
  rw [← cfc_real_exp_eq_exp (isHermitian_smul_real hX θ),
    ← cfc_comp_smul θ Real.exp X Real.continuous_exp.continuousOn hX.isSelfAdjoint,
    show 1 + θ • X + c • X ^ 2 = cfc (fun x : ℝ ↦ 1 + θ * x + c * x ^ 2) X by
      rw [cfc_add X (fun x : ℝ ↦ 1 + θ * x) (fun x : ℝ ↦ c * x ^ 2)
        (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_add X (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ θ * x)
        (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_const (1 : ℝ) X, map_one, cfc_const_mul θ _ X (hfin.continuousOn _),
        cfc_id' ℝ X hX.isSelfAdjoint, cfc_const_mul c _ X (hfin.continuousOn _),
        cfc_pow_id X 2 hX.isSelfAdjoint]]
  exact cfc_mono (fun x hx ↦ real_exp_le_one_add_add_bernstein
    ((abs_mem_spectrum_le_norm hX hx).trans hXb) hθ hθb) (hfin.continuousOn _) (hfin.continuousOn _)

open scoped Matrix.Norms.L2Operator in
/-- **Matrix Bernstein MGF inequality** for real symmetric matrices. -/
theorem exp_smul_le_one_add_add_sq {X : Matrix n n ℝ} (hX : X.IsSymm)
    {b θ : ℝ} (hXb : ‖X‖ ≤ b) (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    exp (θ • X) ≤ 1 + θ • X + (θ ^ 2 / (2 * (1 - θ * b / 3))) • X ^ 2 :=
  exp_smul_le_one_add_add_sq_of_isHermitian (isHermitian_iff_isSymm.mpr hX) hXb hθ hθb

/-! ### Joint Convexity of Quantum Relative Entropy -/

private lemma map_star_mul_eq_one {A B : Matrix n n 𝕜} (h : A * B = 1) :
    A.map star * B.map star = 1 := by
  ext i j
  have hij := congrArg star (congr_fun₂ h i j)
  rw [show star ((1 : Matrix n n 𝕜) i j) = (1 : Matrix n n 𝕜) i j by
    rw [Matrix.one_apply]; split_ifs <;> simp] at hij
  simp only [Matrix.mul_apply, map_apply, star_sum, star_mul] at hij ⊢
  rw [← hij]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma transpose_spectral {σ : Matrix n n 𝕜} (hσ : σ.IsHermitian) :
    let V : Matrix n n 𝕜 := ↑hσ.eigenvectorUnitary
    σᵀ = V.map star * diagonal (RCLike.ofReal ∘ hσ.eigenvalues) * (V.map star)ᴴ := by
  intro V; ext i j
  rw [transpose_apply, hσ.apply_eq_sum_eigenvalues j i, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_diagonal, map_apply, conjTranspose_apply, star_star, Function.comp_apply]; ring

private lemma quadOverLin_kronecker_eq_sum {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    {s : ℝ} (hs : 0 ≤ s) :
    RCLike.re (star (vecOne n 𝕜) ⬝ᵥ quadOverLin (ρ ⊗ₖ (1 : Matrix n n 𝕜))
        (s • (ρ ⊗ₖ (1 : Matrix n n 𝕜)) + (1 : Matrix n n 𝕜) ⊗ₖ σᵀ) *ᵥ vecOne n 𝕜) =
      ∑ p : n × n, (hρ.isHermitian.eigenvalues p.1 ^ 2 /
        (s * hρ.isHermitian.eigenvalues p.1 + hσ.isHermitian.eigenvalues p.2)) *
        ‖⟪hρ.isHermitian.eigenvectorBasis p.1, hσ.isHermitian.eigenvectorBasis p.2⟫_𝕜‖ ^ 2 := by
  set a := hρ.isHermitian.eigenvalues; set b := hσ.isHermitian.eigenvalues
  set U : Matrix n n 𝕜 := ↑hρ.isHermitian.eigenvectorUnitary
  set V : Matrix n n 𝕜 := ↑hσ.isHermitian.eigenvectorUnitary
  set Vbar := V.map star; set W : Matrix (n × n) (n × n) 𝕜 := U ⊗ₖ Vbar
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hVbH : Vbarᴴ = Vᴴ.map star := by ext i j; simp [Vbar]
  have hVb1 : Vbar * Vbarᴴ = 1 := hVbH ▸ map_star_mul_eq_one (Unitary.coe_mul_star_self _)
  have hVb2 : Vbarᴴ * Vbar = 1 := hVbH ▸ map_star_mul_eq_one (Unitary.coe_star_mul_self _)
  have hWH : Wᴴ = Uᴴ ⊗ₖ Vbarᴴ := conjTranspose_kronecker U Vbar
  have hW1 : W * Wᴴ = 1 := by rw [hWH, ← mul_kronecker_mul, hU1, hVb1, one_kronecker_one]
  have hW2 : Wᴴ * W = 1 := by rw [hWH, ← mul_kronecker_mul, hU2, hVb2, one_kronecker_one]
  set da : n × n → 𝕜 := fun p ↦ (a p.1 : 𝕜); set db : n × n → 𝕜 := fun p ↦ (b p.2 : 𝕜)
  set dy : n × n → 𝕜 := fun p ↦ ((s * a p.1 + b p.2 : ℝ) : 𝕜)
  set dq : n × n → ℝ := fun p ↦ a p.1 ^ 2 / (s * a p.1 + b p.2)
  have hX : ρ ⊗ₖ (1 : Matrix n n 𝕜) = W * diagonal da * Wᴴ := by
    symm; rw [← show diagonal (RCLike.ofReal ∘ a) ⊗ₖ (1 : Matrix n n 𝕜) = diagonal da by
        ext ⟨i, j⟩ ⟨k, l⟩; by_cases hik : i = k <;> by_cases hjl : j = l <;>
          simp [da, kroneckerMap_apply, hik, hjl],
      hWH, show W = U ⊗ₖ Vbar from rfl, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← show ρ = U * diagonal (RCLike.ofReal ∘ a) * Uᴴ by
        simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
          hρ.isHermitian.spectral_theorem, mul_one, hVb1]
  have hY2 : (1 : Matrix n n 𝕜) ⊗ₖ σᵀ = W * diagonal db * Wᴴ := by
    symm; rw [← show (1 : Matrix n n 𝕜) ⊗ₖ diagonal (RCLike.ofReal ∘ b) = diagonal db by
        ext ⟨i, j⟩ ⟨k, l⟩; by_cases hik : i = k <;> by_cases hjl : j = l <;>
          simp [db, kroneckerMap_apply, hik, hjl],
      hWH, show W = U ⊗ₖ Vbar from rfl, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← transpose_spectral hσ.isHermitian, mul_one, hU1]
  have hYinv : (s • (ρ ⊗ₖ (1 : Matrix n n 𝕜)) + (1 : Matrix n n 𝕜) ⊗ₖ σᵀ)⁻¹ =
      W * diagonal (fun p ↦ (dy p)⁻¹) * Wᴴ := by
    rw [show s • (ρ ⊗ₖ (1 : Matrix n n 𝕜)) + (1 : Matrix n n 𝕜) ⊗ₖ σᵀ = W * diagonal dy * Wᴴ by
      rw [hX, hY2, RCLike.real_smul_eq_coe_smul (K := 𝕜),
        ← show (s : 𝕜) • diagonal da + diagonal db = diagonal dy by
          ext ⟨i, j⟩ ⟨k, l⟩; by_cases h : (i, j) = (k, l) <;> simp [da, db, dy, h],
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]]
    apply Matrix.inv_eq_right_inv
    have hdd : diagonal dy * diagonal (fun p ↦ (dy p)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal]; ext p q; by_cases h : p = q
      · subst h; have := hρ.eigenvalues_pos p.1; have := hσ.eigenvalues_pos p.2
        simp only [diagonal_apply_eq, one_apply_eq]
        exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (by positivity))
      · simp [h]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hW2, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal dy), hdd, Matrix.one_mul, hW1]
  rw [show quadOverLin (ρ ⊗ₖ (1 : Matrix n n 𝕜))
      (s • (ρ ⊗ₖ (1 : Matrix n n 𝕜)) + (1 : Matrix n n 𝕜) ⊗ₖ σᵀ) =
      W * diagonal (fun p ↦ (dq p : 𝕜)) * Wᴴ by
    rw [quadOverLin_def, conjTranspose_kronecker, hρ.isHermitian.eq, conjTranspose_one, hYinv, hX]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hW2, Matrix.one_mul,
      ← Matrix.mul_assoc Wᴴ W, hW2, Matrix.one_mul, ← Matrix.mul_assoc (diagonal da),
      ← Matrix.mul_assoc (diagonal da * _), show diagonal da * diagonal (fun p ↦ (dy p)⁻¹) *
        diagonal da = diagonal (fun p ↦ (dq p : 𝕜)) by
      simp only [diagonal_mul_diagonal]; ext p q; by_cases h : p = q
      · subst h; simp only [diagonal_apply_eq, da, dy, dq]; push_cast; ring
      · simp [diagonal_apply_ne _ h]], re_star_dotProduct_conj_diagonal]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  rw [show (Wᴴ *ᵥ vecOne n 𝕜) (i, j) =
      ⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_𝕜 by
    rw [← hρ.isHermitian.star_eigenvectorUnitary_mul_eigenvectorUnitary_apply hσ.isHermitian i j,
      hWH]
    simp only [mulVec, dotProduct, kroneckerMap_apply, vecOne, Fintype.sum_prod_type, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.mul_apply,
      star_eq_conjTranspose, conjTranspose_apply, Vbar, map_apply, star_star, U, V]]

private def relEntIntegrand (ρ σ : Matrix n n 𝕜) (s : ℝ) : ℝ :=
  RCLike.re (star (vecOne n 𝕜) ⬝ᵥ quadOverLin (ρ ⊗ₖ (1 : Matrix n n 𝕜))
      (s • (ρ ⊗ₖ (1 : Matrix n n 𝕜)) + (1 : Matrix n n 𝕜) ⊗ₖ σᵀ) *ᵥ vecOne n 𝕜) -
    RCLike.re ρ.trace / (s + 1)

private lemma relEntIntegrand_eq_sum {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (s : ℝ) (hs : 0 ≤ s) :
    relEntIntegrand ρ σ s =
      ∑ p : n × n, (hρ.isHermitian.eigenvalues p.1 ^ 2 /
          (s * hρ.isHermitian.eigenvalues p.1 + hσ.isHermitian.eigenvalues p.2) -
        hρ.isHermitian.eigenvalues p.1 / (s + 1)) *
        ‖⟪hρ.isHermitian.eigenvectorBasis p.1, hσ.isHermitian.eigenvectorBasis p.2⟫_𝕜‖ ^ 2 := by
  have htr : RCLike.re ρ.trace / (s + 1) =
      ∑ p : n × n, (hρ.isHermitian.eigenvalues p.1 / (s + 1)) *
        ‖⟪hρ.isHermitian.eigenvectorBasis p.1, hσ.isHermitian.eigenvectorBasis p.2⟫_𝕜‖ ^ 2 := by
    rw [Fintype.sum_prod_type, hρ.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    simp only [RCLike.ofReal_re]; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, OrthonormalBasis.sum_sq_norm_inner_left,
      hρ.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one]
  rw [relEntIntegrand, quadOverLin_kronecker_eq_sum hρ hσ hs, htr, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tendsto_integral_relEntIntegrand {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Tendsto (fun M : ℝ ↦ ∫ s in (0 : ℝ)..M, relEntIntegrand ρ σ s) atTop
      (𝓝 (RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace)) := by
  rw [show RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace =
      ∑ p : n × n, (hρ.isHermitian.eigenvalues p.1 * Real.log (hρ.isHermitian.eigenvalues p.1) -
        hρ.isHermitian.eigenvalues p.1 * Real.log (hσ.isHermitian.eigenvalues p.2)) *
        ‖⟪hρ.isHermitian.eigenvectorBasis p.1, hσ.isHermitian.eigenvectorBasis p.2⟫_𝕜‖ ^ 2 by
    rw [Fintype.sum_prod_type, show ρ * (cfc Real.log ρ - cfc Real.log σ) =
        cfc (fun x ↦ x * Real.log x) ρ * cfc (fun _ : ℝ ↦ (1 : ℝ)) σ -
          cfc (fun x : ℝ ↦ x) ρ * cfc Real.log σ by
        rw [mul_sub, hρ.isHermitian.mul_cfc, cfc_const_one ℝ σ hσ.isHermitian.isSelfAdjoint,
          mul_one, cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint],
      trace_sub, map_sub, IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian,
      IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact tendsto_integral_sum_relEntTerm (fun p : n × n ↦ hρ.eigenvalues_pos p.1)
    (fun p : n × n ↦ hσ.eigenvalues_pos p.2) (relEntIntegrand_eq_sum hρ hσ)

private lemma relEntIntegrand_convex_step {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hs : 0 ≤ s) :
    relEntIntegrand (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂) s ≤
      a * relEntIntegrand ρ₁ σ₁ s + b * relEntIntegrand ρ₂ σ₂ s := by
  set X₁ := ρ₁ ⊗ₖ (1 : Matrix n n 𝕜); set X₂ := ρ₂ ⊗ₖ (1 : Matrix n n 𝕜)
  set Y₁ := s • X₁ + (1 : Matrix n n 𝕜) ⊗ₖ σ₁ᵀ; set Y₂ := s • X₂ + (1 : Matrix n n 𝕜) ⊗ₖ σ₂ᵀ
  have hYpd {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
      (s • (ρ ⊗ₖ (1 : Matrix n n 𝕜)) + (1 : Matrix n n 𝕜) ⊗ₖ σᵀ).PosDef := by
    simpa only [add_comm] using (PosDef.one.kronecker hσ.transpose).add_posSemidef
      ((hρ.kronecker PosDef.one).posSemidef.smul hs)
  have hXcomb : (a • ρ₁ + b • ρ₂) ⊗ₖ (1 : Matrix n n 𝕜) = a • X₁ + b • X₂ := by
    rw [add_kronecker, smul_kronecker, smul_kronecker]
  have hYcomb : s • ((a • ρ₁ + b • ρ₂) ⊗ₖ (1 : Matrix n n 𝕜)) +
      (1 : Matrix n n 𝕜) ⊗ₖ (a • σ₁ + b • σ₂)ᵀ = a • Y₁ + b • Y₂ := by
    rw [hXcomb, transpose_add, transpose_smul, transpose_smul, kronecker_add, kronecker_smul,
      kronecker_smul]
    simp only [Y₁, Y₂, smul_add, smul_smul, mul_comm s a, mul_comm s b]; abel
  obtain rfl : a = 1 - b := by linarith
  set e := vecOne n 𝕜
  have hq := (Matrix.le_iff.mp (quadOverLin_one_sub_smul_add_smul_le X₁ X₂
    (hYpd hρ₁ hσ₁) (hYpd hρ₂ hσ₂) ⟨hb, by linarith⟩).2).re_dotProduct_nonneg e
  simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul, map_sub, map_add, RCLike.smul_re] at hq
  have htr : RCLike.re ((1 - b) • ρ₁ + b • ρ₂).trace / (s + 1) =
      (1 - b) * (RCLike.re ρ₁.trace / (s + 1)) + b * (RCLike.re ρ₂.trace / (s + 1)) := by
    simp only [trace_add, trace_smul, map_add, RCLike.smul_re]; ring
  simp only [relEntIntegrand]; rw [hYcomb, hXcomb]
  set q : Matrix (n × n) (n × n) 𝕜 → Matrix (n × n) (n × n) 𝕜 → ℝ :=
    fun X Y ↦ RCLike.re (star e ⬝ᵥ quadOverLin X Y *ᵥ e)
  have hq' : q ((1 - b) • X₁ + b • X₂) ((1 - b) • Y₁ + b • Y₂) ≤
      (1 - b) * q X₁ Y₁ + b * q X₂ Y₂ := by dsimp only [q]; linarith
  linarith

/-- **Joint convexity of quantum relative entropy** on positive definite pairs (real-valued). -/
theorem jointConvex_re_relativeEntropy_posDef {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RCLike.re ((a • ρ₁ + b • ρ₂) *
      (cfc Real.log (a • ρ₁ + b • ρ₂) - cfc Real.log (a • σ₁ + b • σ₂))).trace ≤
      a * RCLike.re (ρ₁ * (cfc Real.log ρ₁ - cfc Real.log σ₁)).trace +
      b * RCLike.re (ρ₂ * (cfc Real.log ρ₂ - cfc Real.log σ₂)).trace := by
  have hρ := TauCeti.convex_setOfPred_posDef hρ₁ hρ₂ ha hb hab
  have hσ := TauCeti.convex_setOfPred_posDef hσ₁ hσ₂ ha hb hab
  refine le_of_tendsto_of_tendsto (tendsto_integral_relEntIntegrand hρ hσ)
    (((tendsto_integral_relEntIntegrand hρ₁ hσ₁).const_mul a).add
      ((tendsto_integral_relEntIntegrand hρ₂ hσ₂).const_mul b)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  have hint {ρ σ : Matrix n n 𝕜} (hρ' : ρ.PosDef) (hσ' : σ.PosDef) :
      IntervalIntegrable (relEntIntegrand ρ σ) volume 0 M :=
    intervalIntegrable_sum_relEntTerm (fun p : n × n ↦ hρ'.eigenvalues_pos p.1)
      (fun p : n × n ↦ hσ'.eigenvalues_pos p.2) (relEntIntegrand_eq_sum hρ' hσ') hM
  exact (intervalIntegral.integral_mono_on hM (hint hρ hσ)
    (((hint hρ₁ hσ₁).const_mul a).add ((hint hρ₂ hσ₂).const_mul b)) fun s hs ↦
      relEntIntegrand_convex_step hρ₁ hρ₂ hσ₁ hσ₂ ha hb hab hs.1).trans_eq (by
    rw [intervalIntegral.integral_add ((hint hρ₁ hσ₁).const_mul a) ((hint hρ₂ hσ₂).const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul])

/-- `ConvexOn` form of joint convexity of quantum relative entropy on positive definite pairs. -/
theorem convexOn_re_relativeEntropy_posDef :
    ConvexOn ℝ ({ρ : Matrix n n 𝕜 | ρ.PosDef} ×ˢ {σ : Matrix n n 𝕜 | σ.PosDef})
      (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦
        RCLike.re (p.1 * (cfc Real.log p.1 - cfc Real.log p.2)).trace) :=
  ⟨TauCeti.convex_setOfPred_posDef.prod TauCeti.convex_setOfPred_posDef,
    fun ⟨_, _⟩ ⟨hρ₁, hσ₁⟩ ⟨_, _⟩ ⟨hρ₂, hσ₂⟩ _ _ ha hb hab ↦
      jointConvex_re_relativeEntropy_posDef hρ₁ hρ₂ hσ₁ hσ₂ ha hb hab⟩

/-- **Joint convexity of `Matrix.relativeEntropy` (`EReal`-valued)** on positive definite pairs. -/
theorem jointConvex_relativeEntropy_posDef {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    relativeEntropy (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂) ≤
      (a : EReal) * relativeEntropy ρ₁ σ₁ + (b : EReal) * relativeEntropy ρ₂ σ₂ := by
  rw [relativeEntropy_of_posDef (TauCeti.convex_setOfPred_posDef hσ₁ hσ₂ ha hb hab),
    relativeEntropy_of_posDef hσ₁, relativeEntropy_of_posDef hσ₂]
  exact_mod_cast jointConvex_re_relativeEntropy_posDef hρ₁ hρ₂ hσ₁ hσ₂ ha hb hab

/-! ### Lieb's Concavity Theorem -/

/-- **Lieb's concavity theorem:** `X ↦ RCLike.re (exp (H + cfc Real.log X)).trace` is concave. -/
theorem concaveOn_re_trace_exp_add_cfc_log {H : Matrix n n 𝕜} (hH : H.IsHermitian) :
    ConcaveOn ℝ {X : Matrix n n 𝕜 | X.PosDef}
      (fun X ↦ RCLike.re (exp (H + cfc Real.log X)).trace) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun X₁ hX₁ X₂ hX₂ a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hX₁ hX₂
  set X := a • X₁ + b • X₂
  have hH_add (P : Matrix n n 𝕜) : (H + cfc Real.log P).IsHermitian :=
    hH.add (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log P))
  set ρ₁ := exp (H + cfc Real.log X₁); set ρ₂ := exp (H + cfc Real.log X₂)
  set ρ := a • ρ₁ + b • ρ₂; set σ := exp (H + cfc Real.log X)
  have hk := klein_posDef (TauCeti.convex_setOfPred_posDef
    (hH_add X₁).posDef_exp (hH_add X₂).posDef_exp ha hb hab) (hH_add X).posDef_exp
  rw [(hH_add X).cfc_log_exp] at hk
  have hsplit : RCLike.re (ρ * (cfc Real.log ρ - (H + cfc Real.log X))).trace =
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log X)).trace - RCLike.re (ρ * H).trace := by
    rw [show ρ * (cfc Real.log ρ - (H + cfc Real.log X)) =
      ρ * (cfc Real.log ρ - cfc Real.log X) - ρ * H by rw [← mul_sub]; congr 1; abel,
      trace_sub, map_sub]
  have hsub (P : Matrix n n 𝕜) : cfc Real.log (exp (H + cfc Real.log P)) - cfc Real.log P = H := by
    rw [(hH_add P).cfc_log_exp, add_sub_cancel_right]
  have hjc := jointConvex_re_relativeEntropy_posDef
    (hH_add X₁).posDef_exp (hH_add X₂).posDef_exp hX₁ hX₂ ha hb hab
  rw [hsub X₁, hsub X₂] at hjc
  have hρH : RCLike.re (ρ * H).trace =
      a * RCLike.re (ρ₁ * H).trace + b * RCLike.re (ρ₂ * H).trace := by
    simp only [ρ, add_mul, smul_mul_assoc, trace_add, trace_smul, map_add, RCLike.smul_re]
  have htr : RCLike.re ρ.trace = a * RCLike.re ρ₁.trace + b * RCLike.re ρ₂.trace := by
    simp only [ρ, trace_add, trace_smul, map_add, RCLike.smul_re]
  change a * RCLike.re ρ₁.trace + b * RCLike.re ρ₂.trace ≤ RCLike.re σ.trace; linarith

/-- Real specialization of Lieb's concavity theorem for symmetric `H : Matrix n n ℝ`. -/
theorem concaveOn_trace_exp_add_cfc_log_real {H : Matrix n n ℝ} (hH : H.IsSymm) :
    ConcaveOn ℝ {X : Matrix n n ℝ | X.PosDef} (fun X ↦ (exp (H + cfc Real.log X)).trace) := by
  simpa only [RCLike.re_to_real] using
    concaveOn_re_trace_exp_add_cfc_log (𝕜 := ℝ) (isHermitian_iff_isSymm.mpr hH)

/-! ### Finite-Sum and Probabilistic Jensen Corollaries -/

/-- Finite weighted sum form of Lieb's concavity theorem over positive definite matrices. -/
theorem finset_sum_weight_re_trace_exp_add_cfc_log_le {ι : Type*} (s : Finset ι)
    {H : Matrix n n 𝕜} (hH : H.IsHermitian) {w : ι → ℝ} {X : ι → Matrix n n 𝕜}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hX : ∀ i ∈ s, (X i).PosDef) :
    ∑ i ∈ s, w i * RCLike.re (exp (H + cfc Real.log (X i))).trace ≤
      RCLike.re (exp (H + cfc Real.log (∑ i ∈ s, w i • X i))).trace :=
  (concaveOn_re_trace_exp_add_cfc_log hH).le_map_sum hw hw1 hX

/-- Finite weighted sum form of Lieb's concavity theorem for Hermitian matrices `Z i`. -/
theorem finset_sum_weight_re_trace_exp_add_le {ι : Type*} (s : Finset ι)
    {H : Matrix n n 𝕜} (hH : H.IsHermitian) {w : ι → ℝ} {Z : ι → Matrix n n 𝕜}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hZ : ∀ i ∈ s, (Z i).IsHermitian) :
    ∑ i ∈ s, w i * RCLike.re (exp (H + Z i)).trace ≤
      RCLike.re (exp (H + cfc Real.log (∑ i ∈ s, w i • exp (Z i)))).trace :=
  (le_of_eq (Finset.sum_congr rfl fun i hi ↦ by rw [(hZ i hi).cfc_log_exp])).trans
    (finset_sum_weight_re_trace_exp_add_cfc_log_le s hH hw hw1 (X := fun i ↦ exp (Z i))
      fun i hi ↦ (hZ i hi).posDef_exp)

/-- Real finite weighted sum form of Lieb's concavity theorem for symmetric `H` and `Z i`. -/
theorem finset_sum_weight_trace_exp_add_le {ι : Type*} (s : Finset ι)
    {H : Matrix n n ℝ} (hH : H.IsSymm) {w : ι → ℝ} {Z : ι → Matrix n n ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hZ : ∀ i ∈ s, (Z i).IsSymm) :
    ∑ i ∈ s, w i * (exp (H + Z i)).trace ≤
      (exp (H + cfc Real.log (∑ i ∈ s, w i • exp (Z i)))).trace := by
  simpa only [RCLike.re_to_real] using
    finset_sum_weight_re_trace_exp_add_le (𝕜 := ℝ) s (isHermitian_iff_isSymm.mpr hH) hw hw1
      (fun i hi ↦ isHermitian_iff_isSymm.mpr (hZ i hi))

section IntegralLieb

open scoped Matrix.Norms.L2Operator

private lemma continuous_exp_real : Continuous (exp : Matrix n n ℝ → Matrix n n ℝ) := by
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ (Matrix n n ℝ)
  exact NormedSpace.exp_continuous

private lemma exp_mem_Icc_of_norm_le {A : Matrix n n ℝ} (hA : A.IsHermitian) {b : ℝ}
    (hAb : ‖A‖ ≤ b) :
    exp A ∈ Set.Icc (Real.exp (-b) • (1 : Matrix n n ℝ)) (Real.exp b • (1 : Matrix n n ℝ)) := by
  have hfin := A.finite_real_spectrum; rw [← cfc_real_exp_eq_exp hA]
  exact ⟨smul_one_eq_cfc_const hA (Real.exp (-b)) ▸ cfc_mono (fun x hx ↦ Real.exp_le_exp.mpr
      (abs_le.mp ((abs_mem_spectrum_le_norm hA hx).trans hAb)).1)
      (hfin.continuousOn _) (hfin.continuousOn _),
    smul_one_eq_cfc_const hA (Real.exp b) ▸ cfc_mono (fun x hx ↦ Real.exp_le_exp.mpr
      (abs_le.mp ((abs_mem_spectrum_le_norm hA hx).trans hAb)).2)
      (hfin.continuousOn _) (hfin.continuousOn _)⟩

private lemma norm_exp_le_of_isHermitian {A : Matrix n n ℝ} (hA : A.IsHermitian) {r : ℝ}
    (hAr : ‖A‖ ≤ r) : ‖exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  rw [← cfc_real_exp_eq_exp hA]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  exact Real.exp_le_exp.mpr (le_trans (le_abs_self x) ((abs_mem_spectrum_le_norm hA hx).trans hAr))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma integrable_exp_real {Z : Ω → Matrix n n ℝ} (hZm : AEMeasurable Z μ)
    (hZs : ∀ᵐ ω ∂μ, (Z ω).IsSymm) {b : ℝ} (hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ b) :
    Integrable (fun ω ↦ exp (Z ω)) μ :=
  Integrable.of_bound
    ((continuous_exp_real (n := n)).measurable.comp_aemeasurable hZm).aestronglyMeasurable
    (Real.exp b) (by filter_upwards [hZs, hZb] with ω hs hb; exact
      norm_exp_le_of_isHermitian (isHermitian_iff_isSymm.mpr hs) hb)

/-- The Bochner integral `∫ ω, NormedSpace.exp (Z ω) ∂μ` lies in `[exp (-b) • 1, exp b • 1]`. -/
theorem integral_exp_mem_Icc_real {Z : Ω → Matrix n n ℝ} (hZm : AEMeasurable Z μ)
    (hZs : ∀ᵐ ω ∂μ, (Z ω).IsSymm) {b : ℝ} (hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ b) :
    (∫ ω, exp (Z ω) ∂μ) ∈ Set.Icc (Real.exp (-b) • (1 : Matrix n n ℝ)) (Real.exp b • 1) :=
  (convex_Icc_real _ _).integral_mem isClosed_Icc
    (by filter_upwards [hZs, hZb] with ω hs hb; exact
      exp_mem_Icc_of_norm_le (isHermitian_iff_isSymm.mpr hs) hb)
    (integrable_exp_real hZm hZs hZb)

/-- The Bochner integral `∫ ω, NormedSpace.exp (Z ω) ∂μ` is positive definite. -/
theorem posDef_integral_exp_real {Z : Ω → Matrix n n ℝ} (hZm : AEMeasurable Z μ)
    (hZs : ∀ᵐ ω ∂μ, (Z ω).IsSymm) {b : ℝ} (hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ b) :
    (∫ ω, exp (Z ω) ∂μ).PosDef := by
  simpa only [add_sub_cancel] using (PosDef.one.smul (Real.exp_pos (-b))).add_posSemidef
    (Matrix.le_iff.mp (integral_exp_mem_Icc_real hZm hZs hZb).1)

/-- **Probabilistic Lieb concavity inequality (Jensen form)** for bounded symmetric matrices. -/
theorem integral_trace_exp_add_le_real {H : Matrix n n ℝ} (hH : H.IsSymm)
    {Z : Ω → Matrix n n ℝ} (hZm : AEMeasurable Z μ)
    (hZs : ∀ᵐ ω ∂μ, (Z ω).IsSymm) {b : ℝ} (hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ b) :
    ∫ ω, (exp (H + Z ω)).trace ∂μ ≤
      (exp (H + cfc Real.log (∫ ω, exp (Z ω) ∂μ))).trace := by
  set S : Set (Matrix n n ℝ) := Set.Icc (Real.exp (-b) • 1) (Real.exp b • 1)
  have hS_sub : S ⊆ {X : Matrix n n ℝ | X.PosDef} := fun X hX ↦ by
    change X.PosDef; simpa only [add_sub_cancel] using
      (PosDef.one.smul (Real.exp_pos (-b))).add_posSemidef (Matrix.le_iff.mp hX.1)
  set g : Matrix n n ℝ → ℝ := fun X ↦ (exp (H + cfc Real.log X)).trace
  have htr : Continuous (Matrix.trace : Matrix n n ℝ → ℝ) := by
    change Continuous fun M : Matrix n n ℝ ↦ ∑ i : n, M i i; fun_prop
  have hgf : (fun ω ↦ (exp (H + Z ω)).trace) =ᵐ[μ] (g ∘ fun ω ↦ exp (Z ω)) := by
    filter_upwards [hZs] with ω hs
    simp only [g, Function.comp_apply, (isHermitian_iff_isSymm.mpr hs).cfc_log_exp]
  have hHz : Integrable (fun ω ↦ (exp (H + Z ω)).trace) μ :=
    Integrable.of_bound ((htr.comp ((continuous_exp_real (n := n)).comp
      (continuous_const.add continuous_id))).measurable.comp_aemeasurable hZm).aestronglyMeasurable
      ((Fintype.card n : ℝ) * Real.exp (‖H‖ + b)) (by
        filter_upwards [hZs, hZb] with ω hs hb
        exact (norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left
          (norm_exp_le_of_isHermitian ((isHermitian_iff_isSymm.mpr hH).add
            (isHermitian_iff_isSymm.mpr hs)) (by linarith [norm_add_le H (Z ω), hb]))
          (Nat.cast_nonneg _)))
  rw [integral_congr_ae hgf]
  exact ((concaveOn_trace_exp_add_cfc_log_real hH).subset hS_sub
    (convex_Icc_real _ _)).le_map_integral
    (htr.comp_continuousOn ((continuous_exp_real (n := n)).comp_continuousOn (continuousOn_const.add
      ((contDiffOn_cfc_log (n := n) (𝕜 := ℝ) (k := 0)).continuousOn.mono hS_sub))))
    isClosed_Icc
    (by filter_upwards [hZs, hZb] with ω hs hb; exact
      exp_mem_Icc_of_norm_le (isHermitian_iff_isSymm.mpr hs) hb)
    (integrable_exp_real hZm hZs hZb) (hHz.congr hgf)

end IntegralLieb

end Main

/-! ### Concrete `2 × 2` Positive and Negative Witnesses -/

section Witnesses

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma mat2_isSymm {a b d : ℝ} : (mat2 a b b d).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_posDef {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (mat2 a b b d).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr mat2_isSymm) fun x hx ↦ ?_
  rw [show star x ⬝ᵥ mat2 a b b d *ᵥ x =
      a * (x 0 + (b / a) * x 1) ^ 2 + ((a * d - b ^ 2) / a) * (x 1) ^ 2 by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, mat2, Matrix.of_apply]
    field_simp [ha.ne']; ring]
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
    rw [h1]; simp only [mul_zero, add_zero, sq]; exact mul_pos ha (mul_self_pos.mpr h0)
  · positivity

private lemma mat2_posSemidef {a b d : ℝ} (ha : 0 < a) (hdet : b ^ 2 ≤ a * d) :
    (mat2 a b b d).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr mat2_isSymm) fun x ↦ ?_
  rw [show star x ⬝ᵥ mat2 a b b d *ᵥ x = a * (x 0) ^ 2 + 2 * b * x 0 * x 1 + d * (x 1) ^ 2 by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, mat2, Matrix.of_apply]; ring]
  have h1 : a * (a * (x 0) ^ 2 + 2 * b * x 0 * x 1 + d * (x 1) ^ 2) =
      (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * (x 1) ^ 2 := by ring
  nlinarith [sq_nonneg (a * x 0 + b * x 1), mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg (x 1))]

/-- Positive `2 × 2` witness for Lieb's concavity theorem with non-commuting symmetric matrices. -/
theorem lieb_concavity_witness_fin_two :
    ∃ (H X₁ X₂ : Matrix (Fin 2) (Fin 2) ℝ),
      H.IsSymm ∧ X₁.PosDef ∧ X₂.PosDef ∧ H * X₁ ≠ X₁ * H ∧
        (1 / 2 : ℝ) * (exp (H + cfc Real.log X₁)).trace +
          (1 / 2 : ℝ) * (exp (H + cfc Real.log X₂)).trace ≤
          (exp (H + cfc Real.log ((1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂))).trace := by
  let H := mat2 0 0 0 1; let X₁ := mat2 2 1 1 2; let X₂ := mat2 2 (-1) (-1) 2
  have hX₁ : X₁.PosDef := mat2_posDef (by norm_num) (by norm_num)
  have hX₂ : X₂.PosDef := mat2_posDef (by norm_num) (by norm_num)
  exact ⟨H, X₁, X₂, mat2_isSymm, hX₁, hX₂, fun h ↦ by
      have := congr_fun₂ h 0 1; simp [H, X₁, mat2, Matrix.mul_apply, Fin.sum_univ_two] at this,
    by simpa only [smul_eq_mul] using (concaveOn_trace_exp_add_cfc_log_real mat2_isSymm).2 hX₁
        hX₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)⟩

open scoped Matrix.Norms.L2Operator in
/-- Positive `2 × 2` witness for Matrix Bernstein MGF inequality on Pauli `X = [[0,1],[1,0]]`. -/
theorem exp_smul_le_witness_fin_two :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ, X.IsSymm ∧ X 0 1 ≠ 0 ∧ ‖X‖ ≤ 1 ∧
      exp ((1 : ℝ) • X) ≤
        1 + (1 : ℝ) • X + ((1 : ℝ) ^ 2 / (2 * (1 - 1 * 1 / 3))) • X ^ 2 := by
  let X := mat2 0 1 1 0
  have hnorm : ‖X‖ ≤ 1 := by
    have hX2 : Xᴴ * X = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X, mat2, Matrix.mul_apply, Fin.sum_univ_two]
    have hsq := Matrix.l2_opNorm_conjTranspose_mul_self X; rw [hX2] at hsq
    nlinarith [l2_opNorm_one_le (n := Fin 2) (𝕜 := ℝ), norm_nonneg X]
  exact ⟨X, mat2_isSymm, by simp [X, mat2], hnorm,
    exp_smul_le_one_add_add_sq mat2_isSymm hnorm zero_le_one (by norm_num)⟩

open scoped Matrix.Norms.L2Operator in
/-- Sharpness witness for `θ * b < 3` in `exp_smul_le_one_add_add_sq` at `X = 1, b = 1, θ = 4`. -/
theorem not_exp_smul_le_of_mul_ge_three_fin_two :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    X.IsSymm ∧ ‖X‖ ≤ 1 ∧ ¬ (exp ((4 : ℝ) • X) ≤
        1 + (4 : ℝ) • X + ((4 : ℝ) ^ 2 / (2 * (1 - 4 * 1 / 3))) • X ^ 2) := by
  intro X; refine ⟨isSymm_one, l2_opNorm_one_le, fun hle ↦ ?_⟩
  have hdiag := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (Pi.single 0 1)
  rw [show exp ((4 : ℝ) • X) = Real.exp 4 • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
    rw [← cfc_real_exp_eq_exp (isHermitian_smul_real (isHermitian_iff_isSymm.mpr isSymm_one) 4),
      show (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = algebraMap ℝ _ 4 from
        (Algebra.algebraMap_eq_smul_one 4).symm, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]]
    at hdiag
  simp only [RCLike.re_to_real, star_trivial, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_single, single_dotProduct,
    mul_one, one_mul, Pi.single_eq_same, smul_eq_mul] at hdiag
  norm_num [X] at hdiag; linarith [Real.exp_pos 4]

/-- Negative witness: `A = [[0, 2], [2, 0]] ≤ B = [[4, 0], [0, 1]]`, yet `¬ (exp A ≤ exp B)`. -/
theorem not_exp_le_exp_of_le_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ B.IsSymm ∧ A * B ≠ B * A ∧ A ≤ B ∧ ¬ (exp A ≤ exp B) := by
  let A := mat2 0 2 2 0; let B := mat2 4 0 0 1
  refine ⟨A, B, mat2_isSymm, mat2_isSymm, fun h ↦ by
      have := congr_fun₂ h 0 1; simp [A, B, mat2, Matrix.mul_apply, Fin.sum_univ_two] at this,
    Matrix.le_iff.mpr (by
      rw [show B - A = mat2 4 (-2) (-2) 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, mat2]]
      exact mat2_posSemidef (by norm_num) (by norm_num)), fun hexp_le ↦ ?_⟩
  have hdiag : 0 ≤ (exp B) 1 1 - (exp A) 1 1 := by
    simpa [dotProduct, mulVec, Fin.sum_univ_two, Pi.single_apply, sub_apply] using
      (Matrix.le_iff.mp hexp_le).re_dotProduct_nonneg (Pi.single 1 1)
  rw [show (exp B) 1 1 = Real.exp 1 by
    rw [show B = diagonal ![4, 1] by ext i j; fin_cases i <;> fin_cases j <;> simp [B, mat2],
      Matrix.exp_diagonal]; simp [Real.exp_eq_exp_ℝ]] at hdiag
  let c : ℝ := (Real.sqrt 2)⁻¹; let U : Matrix (Fin 2) (Fin 2) ℝ := mat2 c c c (-c)
  have hc2 : c * c = 1 / 2 := by
    simp only [c]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hUU : U * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, mat2, Matrix.mul_apply, Fin.sum_univ_two, hc2] <;> ring
  let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨U, U, hUU, hUU⟩
  rw [show (exp A) 1 1 = (Real.exp 2 + Real.exp (-2)) / 2 by
    rw [show A = u.val * diagonal ![2, -2] * (u⁻¹).val by
        change A = U * diagonal ![2, -2] * U; ext i j; fin_cases i <;> fin_cases j <;>
          simp [A, U, mat2, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hc2],
      Matrix.exp_units_conj u (diagonal ![2, -2]), Matrix.exp_diagonal,
      show (u : Matrix (Fin 2) (Fin 2) ℝ) = U from rfl,
      show ((u⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) = U from rfl]
    simp [U, mat2, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_eq_exp_ℝ]
    linear_combination (exp (2 : ℝ) + exp (-2 : ℝ)) * hc2] at hdiag
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-2)]

end Witnesses

end Matrix
