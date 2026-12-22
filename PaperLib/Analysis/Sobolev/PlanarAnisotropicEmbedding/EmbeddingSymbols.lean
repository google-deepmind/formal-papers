/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.EuclideanMultiplierCLM

import PaperLib.Analysis.StokesOseenExterior.BinaryDerivCalculus
import PaperLib.Analysis.StokesOseenExterior.LizorkinMultiplier

/-!
# Planar Anisotropic Embedding Fourier Multiplier Symbols ($\beta = 1/3$)

Anisotropic Fourier multiplier symbols on $\mathbb{R}^2$ for the $2$D anisotropic Sobolev
embedding at Lizorkin order $\beta = 1/2 - 1/6 = 1/3$, proved unconditionally under standard Lean
axioms:

1. **Anisotropic denominator and embedding symbols**:
   $D(\xi) = 1 + (2\pi \xi_0)^2 + (\xi_1 / \xi_0)^2$ (`anisotropicDenom`), with zero-order,
   $x_0$-derivative, and anisotropic shear symbols $m_0(\xi) = D(\xi)^{-1}$
   (`anisotropicEmbedSym0`), $m_1(\xi) = (-2\pi i \xi_0) / D(\xi)$ (`anisotropicEmbedSym1`), and
   $m_2(\xi) = (\xi_1 / \xi_0) / D(\xi)$ (`anisotropicEmbedSym2`), together with Hermitian symmetry,
   pointwise boundedness, measurability, and smooth regularity off the coordinate axes.
2. **Lizorkin $\beta = 1/3$ bounds and $(L^2, L^6)$ multipliers**:
   `exists_satisfiesLizorkinSymbolBound_anisotropicEmbedSym0`..`2` and
   `exists_isEuclideanLpMultiplier_anisotropicEmbedSyms`.
3. **Non-degenerate witness**:
   `exists_nonzero_euclideanLpMultiplierCLM_anisotropicEmbedSym0` exhibits a smooth compactly
   supported bump function in $L^2(\mathbb{R}^2)$ mapped to a nonzero element of $L^6(\mathbb{R}^2)$
   by `euclideanLpMultiplierCLM` for `anisotropicEmbedSym0`.

## Main definitions

All public declarations live in `PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding`:

* `anisotropicDenom`, `anisotropicEmbedSym0`, `anisotropicEmbedSym1`, `anisotropicEmbedSym2`

## Main results

* `one_le_anisotropicDenom`, `anisotropicDenom_neg`, `anisotropicEmbedSym0_neg`,
  `anisotropicEmbedSym1_neg`, `anisotropicEmbedSym2_neg`
* `measurable_anisotropicDenom`, `measurable_anisotropicEmbedSym0`,
  `contDiffOn_anisotropicEmbedSym0`, `norm_anisotropicEmbedSym0_le`,
  `norm_anisotropicEmbedSym1_le`, `norm_anisotropicEmbedSym2_le`
* `exists_satisfiesLizorkinSymbolBound_anisotropicEmbedSym0`,
  `exists_satisfiesLizorkinSymbolBound_anisotropicEmbedSym1`,
  `exists_satisfiesLizorkinSymbolBound_anisotropicEmbedSym2`,
  `exists_isEuclideanLpMultiplier_anisotropicEmbedSyms`
* `exists_nonzero_euclideanLpMultiplierCLM_anisotropicEmbedSym0`

## References

* P. I. Lizorkin, *Multipliers of Fourier integrals and bounds of convolution in spaces with
  mixed norms. Applications*, Math. USSR-Izv. **4** (1970), 225–255,
  DOI `10.1070/im1970v004n01abeh000901`.
* J. Duoandikoetxea and D. Cruz-Uribe, *Fourier Analysis*, Grad. Stud. Math., vol. 29, AMS, 2000,
  DOI `10.1090/gsm/029`.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Grad. Texts in Math., vol. 250, Springer,
  2014, DOI `10.1007/978-1-4939-1230-8`.
* H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren Math. Wiss., vol. 343, Springer, 2011,
  DOI `10.1007/978-3-642-16830-7`.
* Claudianor O. Alves, Rui Ding, Chao Ji, *Existence and multiplicity of normalized solutions
  for the generalized Kadomtsev-Petviashvili equation in $\mathbb{R}^2$*, arXiv:2506.04967
  (2025) (source licensed under CC BY 4.0).
-/

noncomputable section

namespace PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding

open Filter MeasureTheory Set TauCeti.PDE
open scoped ContDiff ENNReal FourierTransform NNReal SchwartzMap Topology
  ComplexInnerProductSpace

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Anisotropic Embedding Symbols ($m_0, m_1, m_2$) at $\beta = 1/3$ -/

section EmbeddingSymbols

/-- Anisotropic denominator $D(\xi) = 1 + (2\pi \xi_0)^2 + (\xi_1 / \xi_0)^2$ for planar
anisotropic Sobolev embeddings on $\mathbb{R}^2$. -/
@[expose] public def anisotropicDenom (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + (2 * Real.pi * ξ 0) ^ 2 + (ξ 1 / ξ 0) ^ 2

/-- Zero-order planar anisotropic embedding symbol $m_0(\xi) = D(\xi)^{-1}$. -/
@[expose] public def anisotropicEmbedSym0 (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((1 / anisotropicDenom ξ : ℝ) : ℂ)

/-- First-order $x_0$-derivative planar anisotropic embedding symbol
$m_1(\xi) = (-2\pi i \xi_0) / D(\xi)$. -/
@[expose] public def anisotropicEmbedSym1 (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (-2 * Real.pi * Complex.I * (ξ 0 : ℂ)) / (anisotropicDenom ξ : ℂ)

/-- Anisotropic shear embedding symbol $m_2(\xi) = (\xi_1 / \xi_0) / D(\xi)$. -/
@[expose] public def anisotropicEmbedSym2 (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (((ξ 1 / ξ 0) / anisotropicDenom ξ : ℝ) : ℂ)

/-- Pointwise lower bound `1 ≤ anisotropicDenom ξ`. -/
public lemma one_le_anisotropicDenom (ξ : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ anisotropicDenom ξ := by
  rw [anisotropicDenom]; linarith [sq_nonneg (2 * Real.pi * ξ 0), sq_nonneg (ξ 1 / ξ 0)]

/-- Even symmetry of `anisotropicDenom`. -/
@[simp]
public theorem anisotropicDenom_neg (ξ : EuclideanSpace ℝ (Fin 2)) :
    anisotropicDenom (-ξ) = anisotropicDenom ξ := by
  simp [anisotropicDenom]

/-- Hermitian symmetry of `anisotropicEmbedSym0`. -/
public theorem anisotropicEmbedSym0_neg (ξ : EuclideanSpace ℝ (Fin 2)) :
    anisotropicEmbedSym0 (-ξ) = star (anisotropicEmbedSym0 ξ) := by
  simp [anisotropicEmbedSym0]

/-- Hermitian symmetry of `anisotropicEmbedSym1`. -/
public theorem anisotropicEmbedSym1_neg (ξ : EuclideanSpace ℝ (Fin 2)) :
    anisotropicEmbedSym1 (-ξ) = star (anisotropicEmbedSym1 ξ) := by
  simp only [anisotropicEmbedSym1, anisotropicDenom_neg, PiLp.neg_apply, mul_neg,
    Complex.ofReal_neg, Complex.star_def, map_div₀, map_mul, map_neg, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf

/-- Hermitian symmetry of `anisotropicEmbedSym2`. -/
public theorem anisotropicEmbedSym2_neg (ξ : EuclideanSpace ℝ (Fin 2)) :
    anisotropicEmbedSym2 (-ξ) = star (anisotropicEmbedSym2 ξ) := by
  simp [anisotropicEmbedSym2, anisotropicDenom]

private lemma measurable_euc2_coord (j : Fin 2) : Measurable (fun ξ : E₂ ↦ ξ j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

/-- Borel measurability of `anisotropicDenom`. -/
public lemma measurable_anisotropicDenom : Measurable anisotropicDenom :=
  (measurable_const.add ((measurable_const.mul (measurable_euc2_coord 0)).pow_const 2)).add
    (((measurable_euc2_coord 1).div (measurable_euc2_coord 0)).pow_const 2)

/-- Borel measurability of `anisotropicEmbedSym0`. -/
public lemma measurable_anisotropicEmbedSym0 : Measurable anisotropicEmbedSym0 :=
  Complex.continuous_ofReal.measurable.comp (measurable_const.div measurable_anisotropicDenom)

/-- Uniform pointwise norm bound `‖anisotropicEmbedSym0 ξ‖ ≤ 1`. -/
public lemma norm_anisotropicEmbedSym0_le (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖anisotropicEmbedSym0 ξ‖ ≤ 1 := by
  have h1 := one_le_anisotropicDenom ξ
  rw [anisotropicEmbedSym0, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ h1 (by linarith)

/-- Uniform pointwise norm bound `‖anisotropicEmbedSym1 ξ‖ ≤ 1`. -/
public lemma norm_anisotropicEmbedSym1_le (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖anisotropicEmbedSym1 ξ‖ ≤ 1 := by
  have h1 := one_le_anisotropicDenom ξ
  rw [anisotropicEmbedSym1, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    show ‖(-2 : ℂ) * Real.pi * Complex.I * (ξ 0 : ℂ)‖ = |2 * Real.pi * ξ 0| by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_mul]]
  refine div_le_one_of_le₀ ?_ (by linarith)
  rw [anisotropicDenom]; nlinarith [sq_nonneg (|2 * Real.pi * ξ 0| - 1),
    sq_abs (2 * Real.pi * ξ 0), sq_nonneg (ξ 1 / ξ 0)]

/-- Uniform pointwise norm bound `‖anisotropicEmbedSym2 ξ‖ ≤ 1`. -/
public lemma norm_anisotropicEmbedSym2_le (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖anisotropicEmbedSym2 ξ‖ ≤ 1 := by
  have h1 := one_le_anisotropicDenom ξ
  rw [anisotropicEmbedSym2, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (by linarith : 0 ≤ anisotropicDenom ξ)]
  refine div_le_one_of_le₀ ?_ (by linarith)
  rw [anisotropicDenom]; nlinarith [sq_nonneg (|ξ 1 / ξ 0| - 1),
    sq_abs (ξ 1 / ξ 0), sq_nonneg (2 * Real.pi * ξ 0)]

private lemma cPartialDeriv_congr_on_local {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {f g : EuclideanSpace ℝ (Fin d) → ℂ} (hfg : EqOn f g U) (j : Fin d) :
    EqOn (cPartialDeriv j f) (cPartialDeriv j g) U := fun x hx ↦ by
  rw [cPartialDeriv_def, cPartialDeriv_def,
    (Filter.eventuallyEq_iff_exists_mem.2 ⟨U, hU.mem_nhds hx, hfg⟩).fderiv_eq]

private lemma diffAt_of_cd {U : Set E₂} (hU : IsOpen U) {f : E₂ → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {y : E₂} (hy : y ∈ U) : DifferentiableAt ℝ f y :=
  (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)

private lemma hasDerivAt_shift_coord {d : ℕ} (j : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    {ξ : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f ξ) :
    HasDerivAt (fun t : ℝ ↦ f (ξ + t • EuclideanSpace.single j 1)) (cPartialDeriv j f ξ) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ ξ + t • EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add ξ
  have hf' : HasFDerivAt f (fderiv ℝ f ξ) (ξ + (0 : ℝ) • EuclideanSpace.single j 1) := by
    simpa [zero_smul, add_zero] using hf.hasFDerivAt
  simpa only [Function.comp_def, cPartialDeriv_def] using hf'.comp_hasDerivAt (0 : ℝ) hline

private lemma cPartialDeriv_eq_of_hasDerivAt {d : ℕ} (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {ξ : EuclideanSpace ℝ (Fin d)} {v : ℂ}
    (hf : DifferentiableAt ℝ f ξ)
    (hd : HasDerivAt (fun t : ℝ ↦ f (ξ + t • EuclideanSpace.single j 1)) v 0) :
    cPartialDeriv j f ξ = v := (hd.unique (hasDerivAt_shift_coord j hf)).symm

private lemma add_smul_single_coord (y : E₂) (t : ℝ) :
    ((y + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = y 0 + t ∧
      (y + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = y 1) ∧
    ((y + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = y 0 ∧
      (y + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = y 1 + t) := by
  simp [EuclideanSpace.single]

private lemma binIdx_fin2_eval {U : Set E₂} (hU : IsOpen U) {f f₀ f₁ f₀₁ : E₂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hf0 : ∀ y ∈ U, cPartialDeriv 0 f y = f₀ y)
    (hf1 : ∀ y ∈ U, cPartialDeriv 1 f y = f₁ y)
    (hf01 : ∀ y ∈ U, cPartialDeriv 0 f₁ y = f₀₁ y) {ξ : E₂} (hξ : ξ ∈ U) :
    complexMultiIndexPartialDeriv (binIdx (∅ : Finset (Fin 2))) f ξ = f ξ ∧
    complexMultiIndexPartialDeriv (binIdx ({0} : Finset (Fin 2))) f ξ = f₀ ξ ∧
    complexMultiIndexPartialDeriv (binIdx ({1} : Finset (Fin 2))) f ξ = f₁ ξ ∧
    complexMultiIndexPartialDeriv (binIdx ({0, 1} : Finset (Fin 2))) f ξ = f₀₁ ξ := by
  have h0eq : EqOn (complexMultiIndexPartialDeriv (binIdx (∅ : Finset (Fin 2))) f) f U :=
    fun _ _ ↦ by simp [binIdx_empty]
  have h1eq : EqOn (complexMultiIndexPartialDeriv (binIdx ({1} : Finset (Fin 2))) f) f₁ U :=
    fun y hy ↦ by
    rw [show ({1} : Finset (Fin 2)) = insert 1 ∅ from rfl,
      complexMultiIndexPartialDeriv_binIdx_insert hU (Finset.notMem_empty 1) hf hy,
      cPartialDeriv_congr_on_local hU h0eq 1 hy, hf1 y hy]
  refine ⟨h0eq hξ, ?_, h1eq hξ, ?_⟩
  · rw [show ({0} : Finset (Fin 2)) = insert 0 ∅ from rfl,
      complexMultiIndexPartialDeriv_binIdx_insert hU (Finset.notMem_empty 0) hf hξ,
      cPartialDeriv_congr_on_local hU h0eq 0 hξ, hf0 ξ hξ]
  · rw [show ({0, 1} : Finset (Fin 2)) = insert 0 {1} from rfl,
      complexMultiIndexPartialDeriv_binIdx_insert hU (by decide) hf hξ,
      cPartialDeriv_congr_on_local hU h1eq 0 hξ, hf01 ξ hξ]

private lemma coord_contDiffOn_div_zero :
    ContDiffOn ℝ ∞ (fun ξ : E₂ ↦ ((ξ 0 : ℝ) : ℂ)) (nonZeroCoordSet 2) ∧
    ContDiffOn ℝ ∞ (fun ξ : E₂ ↦ ((ξ 1 : ℝ) : ℂ)) (nonZeroCoordSet 2) ∧
    ContDiffOn ℝ ∞ (fun ξ : E₂ ↦ (((ξ 0 : ℝ) : ℂ))⁻¹) (nonZeroCoordSet 2) := by
  have hc0 : ContDiff ℝ ∞ (fun ξ : E₂ ↦ ((ξ 0 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj 0 : E₂ →L[ℝ] ℝ).contDiff
  have hc1 : ContDiff ℝ ∞ (fun ξ : E₂ ↦ ((ξ 1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj 1 : E₂ →L[ℝ] ℝ).contDiff
  exact ⟨hc0.contDiffOn, hc1.contDiffOn,
    hc0.contDiffOn.inv fun ξ hξ ↦ Complex.ofReal_ne_zero.2 (mem_nonZeroCoordSet.1 hξ 0)⟩

private lemma anisotropicDenomC_contDiffOn :
    ContDiffOn ℝ ∞ (fun ξ : E₂ ↦ (anisotropicDenom ξ : ℂ)) (nonZeroCoordSet 2) := by
  obtain ⟨hc0, hc1, hc0inv⟩ := coord_contDiffOn_div_zero
  exact (((contDiffOn_const (c := (1 : ℂ))).add ((contDiffOn_const (c := (2 * Real.pi : ℂ)).mul
    hc0).pow 2)).add ((hc1.mul hc0inv).pow 2)).congr fun ξ _ ↦ by
      simp [anisotropicDenom, div_eq_mul_inv]

/-- Smoothness of `anisotropicEmbedSym0` on `nonZeroCoordSet 2`. -/
public lemma contDiffOn_anisotropicEmbedSym0 :
    ContDiffOn ℝ ∞ anisotropicEmbedSym0 (nonZeroCoordSet 2) :=
  (anisotropicDenomC_contDiffOn.inv fun ξ _ ↦
    Complex.ofReal_ne_zero.2 (by linarith [one_le_anisotropicDenom ξ])).congr
      fun ξ _ ↦ by simp [anisotropicEmbedSym0]

private lemma finset_fin2_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · left; ext i; fin_cases i <;> simp [h0, h1]

private lemma hasDerivAt_const_add (a : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t) 1 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).const_add a

private lemma hasDerivAt_const_div_add (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ a / (b + t)) (-a / b ^ 2) 0 := by
  convert (hasDerivAt_const (0 : ℝ) a).div (hasDerivAt_const_add b) (by simpa using hb) using 1
  simp [neg_div]

private lemma div_sq_le_36_div {a b : ℝ} (hb : 0 < b) (ha : a ≤ 4 * b) : a / b ^ 2 ≤ 36 / b := by
  rw [div_le_div_iff₀ (pow_pos hb 2) hb]; nlinarith

private lemma anisotropicDenomC_inv_binIdx_bound :
    ∀ S : Finset (Fin 2), ∀ ξ ∈ nonZeroCoordSet 2,
      (∏ k ∈ S, |ξ k|) * ‖complexMultiIndexPartialDeriv (binIdx S)
        (fun y : E₂ ↦ (anisotropicDenom y : ℂ)⁻¹) ξ‖ ≤ 36 / anisotropicDenom ξ := by
  have hU := isOpen_nonZeroCoordSet 2
  let D : E₂ → ℂ := fun y ↦ (anisotropicDenom y : ℂ)
  let d₀ : E₂ → ℂ := fun y ↦ ((8 * Real.pi ^ 2 * y 0 - 2 * y 1 ^ 2 / y 0 ^ 3 : ℝ) : ℂ)
  let d₁ : E₂ → ℂ := fun y ↦ ((2 * y 1 / y 0 ^ 2 : ℝ) : ℂ)
  let d₀₁ : E₂ → ℂ := fun y ↦ ((-4 * y 1 / y 0 ^ 3 : ℝ) : ℂ)
  have hD_cd := anisotropicDenomC_contDiffOn
  have hD_ne : ∀ y ∈ nonZeroCoordSet 2, D y ≠ 0 := fun y _ ↦
    Complex.ofReal_ne_zero.2 (by linarith [one_le_anisotropicDenom y])
  have hDinv_cd : ContDiffOn ℝ ∞ (fun y ↦ (D y)⁻¹) (nonZeroCoordSet 2) := hD_cd.inv hD_ne
  obtain ⟨_, hc1, hc0inv⟩ := coord_contDiffOn_div_zero
  have hd₁_cd : ContDiffOn ℝ ∞ d₁ (nonZeroCoordSet 2) :=
    ((contDiffOn_const.mul hc1).mul (hc0inv.pow 2)).congr fun y _ ↦ by
      dsimp only [d₁]; push_cast; rw [div_eq_mul_inv, inv_pow]
  have hcD0 : ∀ y ∈ nonZeroCoordSet 2, cPartialDeriv 0 D y = d₀ y := fun y hy ↦ by
    have hy0 := mem_nonZeroCoordSet.1 hy 0
    refine cPartialDeriv_eq_of_hasDerivAt 0 (diffAt_of_cd hU hD_cd hy) ?_
    have ha : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi * (y 0 + t)) ^ 2)
        (8 * Real.pi ^ 2 * y 0) 0 := by
      convert ((hasDerivAt_const_add (y 0)).const_mul (2 * Real.pi)).pow 2 using 1; simp; ring
    have hb : HasDerivAt (fun t : ℝ ↦ (y 1 / (y 0 + t)) ^ 2) (-(2 * y 1 ^ 2 / y 0 ^ 3)) 0 := by
      convert (hasDerivAt_const_div_add (y 1) hy0).pow 2 using 1; simp; ring
    rw [show (fun t : ℝ ↦ D (y + t • EuclideanSpace.single 0 1)) =
        fun t : ℝ ↦ ((1 + (2 * Real.pi * (y 0 + t)) ^ 2 + (y 1 / (y 0 + t)) ^ 2 : ℝ) : ℂ) from
      funext fun t ↦ by simp [D, anisotropicDenom, (add_smul_single_coord y t).1]]
    convert (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ha).add hb).ofReal_comp using 1
    simp only [d₀]; push_cast; ring
  have hcD1 : ∀ y ∈ nonZeroCoordSet 2, cPartialDeriv 1 D y = d₁ y := fun y hy ↦ by
    refine cPartialDeriv_eq_of_hasDerivAt 1 (diffAt_of_cd hU hD_cd hy) ?_
    have hb : HasDerivAt (fun t : ℝ ↦ ((y 1 + t) / y 0) ^ 2) (2 * y 1 / y 0 ^ 2) 0 := by
      convert ((hasDerivAt_const_add (y 1)).div_const (y 0)).pow 2 using 1; simp; ring
    rw [show (fun t : ℝ ↦ D (y + t • EuclideanSpace.single 1 1)) =
        fun t : ℝ ↦ ((1 + (2 * Real.pi * y 0) ^ 2 + ((y 1 + t) / y 0) ^ 2 : ℝ) : ℂ) from
      funext fun t ↦ by simp [D, anisotropicDenom, (add_smul_single_coord y t).2]]
    convert ((hasDerivAt_const (0 : ℝ) (1 + (2 * Real.pi * y 0) ^ 2)).add hb).ofReal_comp using 1
    simp only [d₁, zero_add]
  have hcd₁0 : ∀ y ∈ nonZeroCoordSet 2, cPartialDeriv 0 d₁ y = d₀₁ y := fun y hy ↦ by
    have hy0 := mem_nonZeroCoordSet.1 hy 0
    refine cPartialDeriv_eq_of_hasDerivAt 0 (diffAt_of_cd hU hd₁_cd hy) ?_
    have hsq : HasDerivAt (fun t : ℝ ↦ (y 0 + t) ^ 2) (2 * y 0) 0 := by
      convert (hasDerivAt_const_add (y 0)).pow 2 using 1; simp
    have hdiv := (hasDerivAt_const (0 : ℝ) (2 * y 1)).div hsq (by simpa using pow_ne_zero 2 hy0)
    rw [show (fun t : ℝ ↦ d₁ (y + t • EuclideanSpace.single 0 1)) =
        fun t : ℝ ↦ ((2 * y 1 / (y 0 + t) ^ 2 : ℝ) : ℂ) from
      funext fun t ↦ by simp [d₁, (add_smul_single_coord y t).1]]
    refine HasDerivAt.ofReal_comp ?_; convert hdiv using 1; field_simp [hy0]; ring
  have hbd_d₀ : ∀ y ∈ nonZeroCoordSet 2,
      |y 0| * ‖d₀ y‖ ≤ 4 * anisotropicDenom y := fun y hy ↦ by
    have hy0 := mem_nonZeroCoordSet.1 hy 0
    dsimp only [d₀]; rw [Complex.norm_real, Real.norm_eq_abs, ← abs_mul,
      show y 0 * (8 * Real.pi ^ 2 * y 0 - 2 * y 1 ^ 2 / y 0 ^ 3) =
        2 * (2 * Real.pi * y 0) ^ 2 - 2 * (y 1 / y 0) ^ 2 by field_simp; ring,
      anisotropicDenom]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    linarith [sq_nonneg (2 * Real.pi * y 0), sq_nonneg (y 1 / y 0)]
  have hbd_d₁ : ∀ y ∈ nonZeroCoordSet 2,
      |y 1| * ‖d₁ y‖ ≤ 4 * anisotropicDenom y := fun y hy ↦ by
    have hy0 := mem_nonZeroCoordSet.1 hy 0
    dsimp only [d₁]; rw [Complex.norm_real, Real.norm_eq_abs, ← abs_mul,
      show y 1 * (2 * y 1 / y 0 ^ 2) = 2 * (y 1 / y 0) ^ 2 by field_simp,
      abs_of_nonneg (by positivity), anisotropicDenom]
    linarith [sq_nonneg (2 * Real.pi * y 0), sq_nonneg (y 1 / y 0)]
  have hbd_d₀₁ : ∀ y ∈ nonZeroCoordSet 2,
      |y 0| * |y 1| * ‖d₀₁ y‖ ≤ 4 * anisotropicDenom y := fun y hy ↦ by
    have hy0 := mem_nonZeroCoordSet.1 hy 0
    dsimp only [d₀₁]; rw [Complex.norm_real, Real.norm_eq_abs, mul_assoc, ← abs_mul, ← abs_mul,
      show y 0 * (y 1 * (-4 * y 1 / y 0 ^ 3)) = -(4 * (y 1 / y 0) ^ 2) by field_simp,
      abs_neg, abs_of_nonneg (by positivity), anisotropicDenom]
    linarith [sq_nonneg (2 * Real.pi * y 0), sq_nonneg (y 1 / y 0)]
  have hc_inv : ∀ j : Fin 2, ∀ y ∈ nonZeroCoordSet 2,
      cPartialDeriv j (fun z ↦ (D z)⁻¹) y = -(cPartialDeriv j D y / D y ^ 2) := fun j y hy ↦ by
    have hdiff : DifferentiableAt ℝ D y := diffAt_of_cd hU hD_cd hy
    refine cPartialDeriv_eq_of_hasDerivAt j (hdiff.inv (hD_ne y hy)) ?_
    convert (hasDerivAt_shift_coord j hdiff).inv
      (by rw [zero_smul, add_zero]; exact hD_ne y hy) using 1
    simp only [zero_smul, add_zero, neg_div]
  let f₀₁ : E₂ → ℂ := fun y ↦ -d₀₁ y / D y ^ 2 + 2 * d₀ y * d₁ y / D y ^ 3
  have hinv_eval : ∀ y ∈ nonZeroCoordSet 2,
      complexMultiIndexPartialDeriv (binIdx (∅ : Finset (Fin 2))) (fun z ↦ (D z)⁻¹) y = (D y)⁻¹ ∧
      complexMultiIndexPartialDeriv (binIdx ({0} : Finset (Fin 2))) (fun z ↦ (D z)⁻¹) y =
        -(d₀ y / D y ^ 2) ∧
      complexMultiIndexPartialDeriv (binIdx ({1} : Finset (Fin 2))) (fun z ↦ (D z)⁻¹) y =
        -(d₁ y / D y ^ 2) ∧
      complexMultiIndexPartialDeriv (binIdx ({0, 1} : Finset (Fin 2))) (fun z ↦ (D z)⁻¹) y =
        f₀₁ y := fun y hy ↦ by
    refine binIdx_fin2_eval hU hDinv_cd (fun z hz ↦ by rw [hc_inv 0 z hz, hcD0 z hz])
      (fun z hz ↦ by rw [hc_inv 1 z hz, hcD1 z hz]) (fun z hz ↦ ?_) hy
    have hd_d₁ := diffAt_of_cd hU hd₁_cd hz
    have hd_D : DifferentiableAt ℝ D z := diffAt_of_cd hU hD_cd hz
    have hd_quot : ContDiffOn ℝ ∞ (fun w ↦ -(d₁ w / D w ^ 2)) (nonZeroCoordSet 2) :=
      (hd₁_cd.mul ((hD_cd.pow 2).inv fun w hw ↦ pow_ne_zero 2 (hD_ne w hw))).neg.congr
        fun w _ ↦ by dsimp only [D]; simp [div_eq_mul_inv]
    refine cPartialDeriv_eq_of_hasDerivAt 0 (diffAt_of_cd hU hd_quot hz) ?_
    have hlD2 : HasDerivAt (fun t : ℝ ↦ D (z + t • EuclideanSpace.single 0 1) ^ 2)
        (2 * D z * d₀ z) 0 := by
      convert (hasDerivAt_shift_coord 0 hd_D).pow 2 using 1
      simp only [zero_smul, add_zero, hcD0 z hz]; ring
    have hdiv := ((hasDerivAt_shift_coord 0 hd_d₁).div hlD2
      (by simpa using pow_ne_zero 2 (hD_ne z hz))).neg
    rw [hcd₁0 z hz] at hdiv; simp only [zero_smul, add_zero] at hdiv
    convert hdiv using 1; have hne := hD_ne z hz; simp only [f₀₁]; field_simp; ring
  intro S ξ hξ
  have hDpos : 0 < anisotropicDenom ξ := by linarith [one_le_anisotropicDenom ξ]
  have hDn : ‖D ξ‖ = anisotropicDenom ξ := by
    simp [D, Complex.norm_real, Real.norm_of_nonneg hDpos.le]
  obtain ⟨he0, he1, he2, he3⟩ := hinv_eval ξ hξ
  rcases finset_fin2_cases S with rfl | rfl | rfl | rfl
  · rw [Finset.prod_empty, one_mul, he0, norm_inv, hDn, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hDpos.le
  · rw [Finset.prod_singleton, he1, norm_neg, norm_div, norm_pow, hDn, ← mul_div_assoc]
    exact div_sq_le_36_div hDpos (hbd_d₀ ξ hξ)
  · rw [Finset.prod_singleton, he2, norm_neg, norm_div, norm_pow, hDn, ← mul_div_assoc]
    exact div_sq_le_36_div hDpos (hbd_d₁ ξ hξ)
  · rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), he3]
    have htri : |ξ 0| * |ξ 1| * ‖f₀₁ ξ‖ ≤
        (|ξ 0| * |ξ 1| * ‖d₀₁ ξ‖) / anisotropicDenom ξ ^ 2 +
        2 * ((|ξ 0| * ‖d₀ ξ‖) / anisotropicDenom ξ) *
          ((|ξ 1| * ‖d₁ ξ‖) / anisotropicDenom ξ) / anisotropicDenom ξ := by
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans_eq ?_
      simp only [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_ofNat, hDn]; ring
    have h1b : (|ξ 0| * |ξ 1| * ‖d₀₁ ξ‖) / anisotropicDenom ξ ^ 2 ≤ 4 / anisotropicDenom ξ := by
      rw [div_le_div_iff₀ (pow_pos hDpos 2) hDpos]; nlinarith [hbd_d₀₁ ξ hξ]
    have h2b : 2 * ((|ξ 0| * ‖d₀ ξ‖) / anisotropicDenom ξ) *
        ((|ξ 1| * ‖d₁ ξ‖) / anisotropicDenom ξ) / anisotropicDenom ξ ≤
        32 / anisotropicDenom ξ := by
      have ha : (|ξ 0| * ‖d₀ ξ‖) / anisotropicDenom ξ ≤ 4 := (div_le_iff₀ hDpos).2 (hbd_d₀ ξ hξ)
      have hb : (|ξ 1| * ‖d₁ ξ‖) / anisotropicDenom ξ ≤ 4 := (div_le_iff₀ hDpos).2 (hbd_d₁ ξ hξ)
      refine div_le_div_of_nonneg_right ?_ hDpos.le
      nlinarith [div_nonneg (mul_nonneg (abs_nonneg (ξ 0)) (norm_nonneg (d₀ ξ))) hDpos.le,
        div_nonneg (mul_nonneg (abs_nonneg (ξ 1)) (norm_nonneg (d₁ ξ))) hDpos.le]
    exact (htri.trans (add_le_add h1b h2b)).trans_eq (by ring)

private lemma anisotropicEmbed_weight_base_le (ξ : E₂) (hξ : ξ ∈ nonZeroCoordSet 2) :
    (∏ j : Fin 2, |ξ j| ^ (1 / 3 : ℝ)) ≤
      ((2 * Real.pi * ξ 0) ^ 2) ^ (1 / 3 : ℝ) * ((ξ 1 / ξ 0) ^ 2) ^ (1 / 6 : ℝ) := by
  have hx0 : 0 < |ξ 0| := abs_pos.2 (mem_nonZeroCoordSet.1 hξ 0)
  have hx1 : 0 < |ξ 1| := abs_pos.2 (mem_nonZeroCoordSet.1 hξ 1)
  have ha : ((2 * Real.pi * ξ 0) ^ 2) ^ (1 / 3 : ℝ) =
      (2 * Real.pi) ^ (2 / 3 : ℝ) * |ξ 0| ^ (2 / 3 : ℝ) := by
    rw [← sq_abs (2 * Real.pi * ξ 0), ← Real.rpow_natCast |2 * Real.pi * ξ 0| 2,
      ← Real.rpow_mul (abs_nonneg _), abs_mul, abs_of_pos Real.two_pi_pos,
      Real.mul_rpow Real.two_pi_pos.le hx0.le]; ring_nf
  have hb : ((ξ 1 / ξ 0) ^ 2) ^ (1 / 6 : ℝ) = |ξ 1| ^ (1 / 3 : ℝ) * |ξ 0| ^ (-1 / 3 : ℝ) := by
    rw [← sq_abs (ξ 1 / ξ 0), ← Real.rpow_natCast |ξ 1 / ξ 0| 2,
      ← Real.rpow_mul (abs_nonneg _), show ((2 : ℕ) : ℝ) * (1 / 6) = 1 / 3 by norm_num, abs_div,
      Real.div_rpow hx1.le hx0.le, div_eq_mul_inv, ← Real.rpow_neg hx0.le]; ring_nf
  rw [Fin.prod_univ_two, ha, hb]
  calc |ξ 0| ^ (1 / 3 : ℝ) * |ξ 1| ^ (1 / 3 : ℝ)
      ≤ (2 * Real.pi) ^ (2 / 3 : ℝ) * (|ξ 0| ^ (1 / 3 : ℝ) * |ξ 1| ^ (1 / 3 : ℝ)) :=
        le_mul_of_one_le_left (by positivity)
          (Real.one_le_rpow (by linarith [Real.two_le_pi]) (by norm_num))
    _ = (2 * Real.pi) ^ (2 / 3 : ℝ) *
          ((|ξ 0| ^ (2 / 3 : ℝ) * |ξ 0| ^ (-1 / 3 : ℝ)) * |ξ 1| ^ (1 / 3 : ℝ)) := by
        congr 1; rw [← Real.rpow_add hx0, show (2 / 3 : ℝ) + -1 / 3 = 1 / 3 by norm_num]
    _ = _ := by ring

private lemma abs_eq_sq_rpow_half (x : ℝ) : |x| = (x ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← sq_abs x, ← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg _)]; norm_num

private lemma anisotropicEmbed_amgm2_le {a b w₁ w₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) : a ^ w₁ * b ^ w₂ ≤ 1 + a + b :=
  (Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ ha hb hw).trans (by nlinarith)

private lemma anisotropicEmbed_lizorkin_of_numer {m N : E₂ → ℂ} {W : E₂ → ℝ}
    (hm_meas : AEStronglyMeasurable m volume) (hm_bdd : ∀ ξ : E₂, ‖m ξ‖ ≤ 1)
    (hm_eq : EqOn m (fun y ↦ N y * (anisotropicDenom y : ℂ)⁻¹) (nonZeroCoordSet 2))
    (hN_cd : ContDiffOn ℝ ∞ N (nonZeroCoordSet 2))
    (hW : ∀ ξ ∈ nonZeroCoordSet 2,
      (∏ j : Fin 2, |ξ j| ^ (1 / 3 : ℝ)) * W ξ ≤ anisotropicDenom ξ)
    (hN_bd : ∀ T : Finset (Fin 2), ∀ ξ ∈ nonZeroCoordSet 2,
      (∏ k ∈ T, |ξ k|) * ‖complexMultiIndexPartialDeriv (binIdx T) N ξ‖ ≤ W ξ) :
    SatisfiesLizorkinSymbolBound 2 (1 / 3) 144 m := by
  have hU := isOpen_nonZeroCoordSet 2
  have hDinv_cd : ContDiffOn ℝ ∞ (fun y : E₂ ↦ (anisotropicDenom y : ℂ)⁻¹)
      (nonZeroCoordSet 2) :=
    anisotropicDenomC_contDiffOn.inv fun y _ ↦
      Complex.ofReal_ne_zero.2 (by linarith [one_le_anisotropicDenom y])
  refine satisfiesLizorkinSymbolBound_iff.2 ⟨by norm_num, by norm_num, by norm_num,
    fun φ ↦ (𝓕 φ).integrable.bdd_mul hm_meas (Filter.Eventually.of_forall hm_bdd),
    ((hN_cd.mul hDinv_cd).congr hm_eq).of_le (by simp), fun α hα ξ hξ ↦ ?_⟩
  rw [eq_binIdx_of_isBinaryMultiIndex hα]
  set S := Finset.univ.filter fun i : Fin 2 ↦ α i = 1
  have hDpos : 0 < anisotropicDenom ξ := by linarith [one_le_anisotropicDenom ξ]
  have hW0 : 0 ≤ W ξ :=
    (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _)).trans (hN_bd ∅ ξ hξ)
  have hprod_split : (∏ j : Fin 2, |ξ j| ^ (1 / 3 + (binIdx S j : ℝ))) =
      (∏ j : Fin 2, |ξ j| ^ (1 / 3 : ℝ)) * ∏ j ∈ S, |ξ j| := by
    rw [show (∏ j : Fin 2, |ξ j| ^ (1 / 3 + (binIdx S j : ℝ))) =
        (∏ j : Fin 2, |ξ j| ^ (1 / 3 : ℝ)) * ∏ j : Fin 2, |ξ j| ^ (binIdx S j : ℝ) by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦
        Real.rpow_add (abs_pos.2 (mem_nonZeroCoordSet.1 hξ j)) _ _]
    congr 1; rw [← Finset.prod_subset (Finset.subset_univ S)]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [binIdx_apply, hj]
    · intro j _ hj; simp [binIdx_apply, hj]
  rw [hprod_split, complexMultiIndexPartialDeriv_binIdx_congr_on hU S hm_eq hξ,
    complexMultiIndexPartialDeriv_binIdx_mul hU S hN_cd hDinv_cd hξ]
  have hterm : ∀ T ∈ S.powerset, (∏ j ∈ S, |ξ j|) *
      (‖complexMultiIndexPartialDeriv (binIdx T) N ξ‖ *
        ‖complexMultiIndexPartialDeriv (binIdx (S \ T)) (fun y ↦ (anisotropicDenom y : ℂ)⁻¹) ξ‖) ≤
      36 * W ξ / anisotropicDenom ξ := fun T hT ↦ by
    rw [show (∏ j ∈ S, |ξ j|) = (∏ j ∈ T, |ξ j|) * ∏ j ∈ S \ T, |ξ j| by
      rw [← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hT)]]
    calc ((∏ j ∈ T, |ξ j|) * ∏ j ∈ S \ T, |ξ j|) * _
        = ((∏ j ∈ T, |ξ j|) * ‖complexMultiIndexPartialDeriv (binIdx T) N ξ‖) *
            ((∏ j ∈ S \ T, |ξ j|) *
              ‖complexMultiIndexPartialDeriv (binIdx (S \ T))
                (fun y ↦ (anisotropicDenom y : ℂ)⁻¹) ξ‖) := by ring
      _ ≤ W ξ * (36 / anisotropicDenom ξ) :=
          mul_le_mul (hN_bd T ξ hξ) (anisotropicDenomC_inv_binIdx_bound (S \ T) ξ hξ)
            (by positivity) hW0
      _ = 36 * W ξ / anisotropicDenom ξ := by ring
  have hsum_le : (∏ j ∈ S, |ξ j|) *
      ‖∑ T ∈ S.powerset, complexMultiIndexPartialDeriv (binIdx T) N ξ *
        complexMultiIndexPartialDeriv (binIdx (S \ T)) (fun y ↦ (anisotropicDenom y : ℂ)⁻¹) ξ‖ ≤
      4 * (36 * W ξ / anisotropicDenom ξ) := by
    calc (∏ j ∈ S, |ξ j|) * _
        ≤ ∑ T ∈ S.powerset, (∏ j ∈ S, |ξ j|) *
            (‖complexMultiIndexPartialDeriv (binIdx T) N ξ‖ *
              ‖complexMultiIndexPartialDeriv (binIdx (S \ T))
                (fun y ↦ (anisotropicDenom y : ℂ)⁻¹) ξ‖) := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ (norm_mul _ _).le))
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      _ ≤ ∑ _T ∈ S.powerset, (36 * W ξ / anisotropicDenom ξ) := Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ S.card * (36 * W ξ / anisotropicDenom ξ) := by
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ 4 * (36 * W ξ / anisotropicDenom ξ) := mul_le_mul_of_nonneg_right
          ((pow_le_pow_right₀ (by norm_num) (by simpa using Finset.card_le_univ S)).trans
            (by norm_num)) (by positivity)
  calc ((∏ j : Fin 2, |ξ j| ^ (1 / 3 : ℝ)) * ∏ j ∈ S, |ξ j|) * _
      = (∏ j : Fin 2, |ξ j| ^ (1 / 3 : ℝ)) * ((∏ j ∈ S, |ξ j|) * _) := by ring
    _ ≤ (∏ j : Fin 2, |ξ j| ^ (1 / 3 : ℝ)) * (4 * (36 * W ξ / anisotropicDenom ξ)) :=
        mul_le_mul_of_nonneg_left hsum_le (Finset.prod_nonneg fun _ _ ↦ by positivity)
    _ = 144 * (((∏ j : Fin 2, |ξ j| ^ (1 / 3 : ℝ)) * W ξ) / anisotropicDenom ξ) := by ring
    _ ≤ 144 * (anisotropicDenom ξ / anisotropicDenom ξ) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hW ξ hξ) hDpos.le) (by norm_num)
    _ = 144 := by rw [div_self hDpos.ne', mul_one]

/-- Existence of a Lizorkin $\beta = 1/3$ symbol bound for `anisotropicEmbedSym0`. -/
public theorem exists_satisfiesLizorkinSymbolBound_anisotropicEmbedSym0 :
    ∃ B > 0, SatisfiesLizorkinSymbolBound 2 (1 / 3) B anisotropicEmbedSym0 := by
  refine ⟨144, by norm_num, ?_⟩
  have hU := isOpen_nonZeroCoordSet 2
  refine anisotropicEmbed_lizorkin_of_numer (N := fun _ ↦ (1 : ℂ)) (W := fun _ ↦ 1)
    measurable_anisotropicEmbedSym0.aestronglyMeasurable
    norm_anisotropicEmbedSym0_le
    (fun ξ _ ↦ by simp [anisotropicEmbedSym0, div_eq_mul_inv])
    contDiffOn_const
    (fun ξ hξ ↦ by
      rw [mul_one, anisotropicDenom]
      have hgm := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1 / 3) (w₂ := 1 / 6) (w₃ := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)
        (sq_nonneg (2 * Real.pi * ξ 0)) (sq_nonneg (ξ 1 / ξ 0)) zero_le_one (by norm_num)
      linarith [(anisotropicEmbed_weight_base_le ξ hξ).trans (by simpa using hgm),
        sq_nonneg (2 * Real.pi * ξ 0), sq_nonneg (ξ 1 / ξ 0)])
    (fun T ξ hξ ↦ by
      obtain ⟨he0, he1, he2, he3⟩ := binIdx_fin2_eval hU (f := fun _ ↦ (1 : ℂ)) contDiffOn_const
        (fun y _ ↦ cPartialDeriv_eq_of_hasDerivAt 0 (differentiableAt_const 1)
          (hasDerivAt_const 0 _))
        (fun y _ ↦ cPartialDeriv_eq_of_hasDerivAt 1 (differentiableAt_const 1)
          (hasDerivAt_const 0 _))
        (fun y _ ↦ cPartialDeriv_eq_of_hasDerivAt 0 (differentiableAt_const 0)
          (hasDerivAt_const 0 _)) hξ
      rcases finset_fin2_cases T with rfl | rfl | rfl | rfl
      · rw [Finset.prod_empty, one_mul, he0]; norm_num
      all_goals simp [he1, he2, he3])

/-- Existence of a Lizorkin $\beta = 1/3$ symbol bound for `anisotropicEmbedSym1`. -/
public theorem exists_satisfiesLizorkinSymbolBound_anisotropicEmbedSym1 :
    ∃ B > 0, SatisfiesLizorkinSymbolBound 2 (1 / 3) B anisotropicEmbedSym1 := by
  refine ⟨144, by norm_num, ?_⟩
  have hU := isOpen_nonZeroCoordSet 2
  let N : E₂ → ℂ := fun y ↦ -2 * Real.pi * Complex.I * (y 0 : ℂ)
  have hN_cd : ContDiffOn ℝ ∞ N (nonZeroCoordSet 2) :=
    contDiffOn_const.mul coord_contDiffOn_div_zero.1
  refine anisotropicEmbed_lizorkin_of_numer (N := N) (W := fun ξ ↦ |2 * Real.pi * ξ 0|)
    (((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_euc2_coord 0))).div
        (Complex.continuous_ofReal.measurable.comp
          measurable_anisotropicDenom)).aestronglyMeasurable)
    norm_anisotropicEmbedSym1_le
    (fun ξ _ ↦ by rw [anisotropicEmbedSym1, div_eq_mul_inv])
    hN_cd
    (fun ξ hξ ↦ by
      have ha0 : 0 ≤ (2 * Real.pi * ξ 0) ^ 2 := sq_nonneg _
      calc (∏ j : Fin 2, |ξ j| ^ (1 / 3 : ℝ)) * |2 * Real.pi * ξ 0|
          ≤ (((2 * Real.pi * ξ 0) ^ 2) ^ (1 / 3 : ℝ) * ((ξ 1 / ξ 0) ^ 2) ^ (1 / 6 : ℝ)) *
              ((2 * Real.pi * ξ 0) ^ 2) ^ (1 / 2 : ℝ) := by
            rw [abs_eq_sq_rpow_half]
            exact mul_le_mul_of_nonneg_right (anisotropicEmbed_weight_base_le ξ hξ) (by positivity)
        _ = ((2 * Real.pi * ξ 0) ^ 2) ^ (5 / 6 : ℝ) * ((ξ 1 / ξ 0) ^ 2) ^ (1 / 6 : ℝ) := by
            rw [mul_right_comm, ← Real.rpow_add' ha0 (by norm_num)]; norm_num
        _ ≤ anisotropicDenom ξ := by
            rw [anisotropicDenom]
            exact anisotropicEmbed_amgm2_le ha0 (sq_nonneg _)
              (by norm_num) (by norm_num) (by norm_num))
    (fun T ξ hξ ↦ by
      have hc0 : ∀ y ∈ nonZeroCoordSet 2,
          cPartialDeriv 0 N y = (-2 * Real.pi * Complex.I : ℂ) := fun y hy ↦ by
        refine cPartialDeriv_eq_of_hasDerivAt 0 (diffAt_of_cd hU hN_cd hy) ?_
        rw [show (fun t : ℝ ↦ N (y + t • EuclideanSpace.single 0 1)) =
            fun t : ℝ ↦ -2 * Real.pi * Complex.I * ((y 0 + t : ℝ) : ℂ) from
          funext fun t ↦ by simp [N, (add_smul_single_coord y t).1]]
        simpa using
          (hasDerivAt_const_add (y 0)).ofReal_comp.const_mul (-2 * Real.pi * Complex.I : ℂ)
      have hc1 : ∀ y ∈ nonZeroCoordSet 2, cPartialDeriv 1 N y = 0 := fun y hy ↦ by
        refine cPartialDeriv_eq_of_hasDerivAt 1 (diffAt_of_cd hU hN_cd hy) ?_
        rw [show (fun t : ℝ ↦ N (y + t • EuclideanSpace.single 1 1)) = fun _ ↦ N y from
          funext fun t ↦ by simp [N, (add_smul_single_coord y t).2]]
        exact hasDerivAt_const 0 (N y)
      obtain ⟨he0, he1, he2, he3⟩ := binIdx_fin2_eval hU hN_cd hc0 hc1 (fun y _ ↦
        cPartialDeriv_eq_of_hasDerivAt 0 (differentiableAt_const 0) (hasDerivAt_const 0 _)) hξ
      rcases finset_fin2_cases T with rfl | rfl | rfl | rfl
      · simp [N, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      · rw [Finset.prod_singleton, he1]; simp [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        ring_nf; rfl
      · rw [Finset.prod_singleton, he2, norm_zero, mul_zero]; positivity
      · rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), he3, norm_zero, mul_zero]; positivity)

/-- Existence of a Lizorkin $\beta = 1/3$ symbol bound for `anisotropicEmbedSym2`. -/
public theorem exists_satisfiesLizorkinSymbolBound_anisotropicEmbedSym2 :
    ∃ B > 0, SatisfiesLizorkinSymbolBound 2 (1 / 3) B anisotropicEmbedSym2 := by
  refine ⟨144, by norm_num, ?_⟩
  have hU := isOpen_nonZeroCoordSet 2
  let N : E₂ → ℂ := fun y ↦ ((y 1 / y 0 : ℝ) : ℂ)
  obtain ⟨_, hc1, hc0inv⟩ := coord_contDiffOn_div_zero
  have hN_cd : ContDiffOn ℝ ∞ N (nonZeroCoordSet 2) :=
    (hc1.mul hc0inv).congr fun y _ ↦ by simp [N, div_eq_mul_inv]
  refine anisotropicEmbed_lizorkin_of_numer (N := N) (W := fun ξ ↦ |ξ 1 / ξ 0|)
    (Complex.continuous_ofReal.measurable.comp
      (((measurable_euc2_coord 1).div (measurable_euc2_coord 0)).div
        measurable_anisotropicDenom)).aestronglyMeasurable
    norm_anisotropicEmbedSym2_le
    (fun ξ _ ↦ by rw [anisotropicEmbedSym2, div_eq_mul_inv]; simp [N])
    hN_cd
    (fun ξ hξ ↦ by
      have hb0 : 0 ≤ (ξ 1 / ξ 0) ^ 2 := sq_nonneg _
      calc (∏ j : Fin 2, |ξ j| ^ (1 / 3 : ℝ)) * |ξ 1 / ξ 0|
          ≤ (((2 * Real.pi * ξ 0) ^ 2) ^ (1 / 3 : ℝ) * ((ξ 1 / ξ 0) ^ 2) ^ (1 / 6 : ℝ)) *
              ((ξ 1 / ξ 0) ^ 2) ^ (1 / 2 : ℝ) := by
            rw [abs_eq_sq_rpow_half]
            exact mul_le_mul_of_nonneg_right (anisotropicEmbed_weight_base_le ξ hξ) (by positivity)
        _ = ((2 * Real.pi * ξ 0) ^ 2) ^ (1 / 3 : ℝ) * ((ξ 1 / ξ 0) ^ 2) ^ (2 / 3 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add' hb0 (by norm_num)]; norm_num
        _ ≤ anisotropicDenom ξ := by
            rw [anisotropicDenom]
            exact anisotropicEmbed_amgm2_le (sq_nonneg _) hb0
              (by norm_num) (by norm_num) (by norm_num))
    (fun T ξ hξ ↦ by
      have hy0 := mem_nonZeroCoordSet.1 hξ 0
      have hc0 : ∀ y ∈ nonZeroCoordSet 2,
          cPartialDeriv 0 N y = ((-y 1 / y 0 ^ 2 : ℝ) : ℂ) := fun y hy ↦ by
        refine cPartialDeriv_eq_of_hasDerivAt 0 (diffAt_of_cd hU hN_cd hy) ?_
        rw [show (fun t : ℝ ↦ N (y + t • EuclideanSpace.single 0 1)) =
            fun t : ℝ ↦ ((y 1 / (y 0 + t) : ℝ) : ℂ) from
          funext fun t ↦ by simp [N, (add_smul_single_coord y t).1]]
        exact (hasDerivAt_const_div_add (y 1) (mem_nonZeroCoordSet.1 hy 0)).ofReal_comp
      have hc1 : ∀ y ∈ nonZeroCoordSet 2,
          cPartialDeriv 1 N y = ((1 / y 0 : ℝ) : ℂ) := fun y hy ↦ by
        refine cPartialDeriv_eq_of_hasDerivAt 1 (diffAt_of_cd hU hN_cd hy) ?_
        rw [show (fun t : ℝ ↦ N (y + t • EuclideanSpace.single 1 1)) =
            fun t : ℝ ↦ (((y 1 + t) / y 0 : ℝ) : ℂ) from
          funext fun t ↦ by simp [N, (add_smul_single_coord y t).2]]
        exact ((hasDerivAt_const_add (y 1)).div_const (y 0)).ofReal_comp
      have hc01 : ∀ y ∈ nonZeroCoordSet 2,
          cPartialDeriv 0 (fun z : E₂ ↦ ((1 / z 0 : ℝ) : ℂ)) y =
            ((-1 / y 0 ^ 2 : ℝ) : ℂ) := fun y hy ↦ by
        rw [cPartialDeriv_congr_on_local hU
          (fun z _ ↦ by simp : EqOn (fun z : E₂ ↦ ((1 / z 0 : ℝ) : ℂ))
            (fun z ↦ (((z 0 : ℝ) : ℂ))⁻¹) (nonZeroCoordSet 2)) 0 hy]
        refine cPartialDeriv_eq_of_hasDerivAt 0 (diffAt_of_cd hU hc0inv hy) ?_
        rw [show (fun t : ℝ ↦
            ((((y + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 : ℝ) : ℂ))⁻¹) =
            fun t : ℝ ↦ ((1 / (y 0 + t) : ℝ) : ℂ) from
          funext fun t ↦ by simp [(add_smul_single_coord y t).1]]
        exact (hasDerivAt_const_div_add 1 (mem_nonZeroCoordSet.1 hy 0)).ofReal_comp
      obtain ⟨he0, he1, he2, he3⟩ := binIdx_fin2_eval hU hN_cd hc0 hc1 hc01 hξ
      rcases finset_fin2_cases T with rfl | rfl | rfl | rfl
      · rw [Finset.prod_empty, one_mul, he0]
        dsimp only [N]; rw [Complex.norm_real, Real.norm_eq_abs]
      · rw [Finset.prod_singleton, he1, Complex.norm_real, Real.norm_eq_abs, ← abs_mul,
          show ξ 0 * (-ξ 1 / ξ 0 ^ 2) = -(ξ 1 / ξ 0) by field_simp, abs_neg]
      · rw [Finset.prod_singleton, he2, Complex.norm_real, Real.norm_eq_abs, ← abs_mul,
          show ξ 1 * (1 / ξ 0) = ξ 1 / ξ 0 by ring]
      · rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), he3, Complex.norm_real,
          Real.norm_eq_abs, mul_assoc, ← abs_mul, ← abs_mul,
          show ξ 0 * (ξ 1 * (-1 / ξ 0 ^ 2)) = -(ξ 1 / ξ 0) by field_simp, abs_neg])

/-- Bounded $(L^2(\mathbb{R}^2), L^6(\mathbb{R}^2))$ Fourier multipliers for the planar
anisotropic embedding symbols `anisotropicEmbedSym0`, `anisotropicEmbedSym1`, and
`anisotropicEmbedSym2`. -/
public theorem exists_isEuclideanLpMultiplier_anisotropicEmbedSyms :
    (∃ C, IsEuclideanLpMultiplier 2 2 6 C anisotropicEmbedSym0) ∧
    (∃ C, IsEuclideanLpMultiplier 2 2 6 C anisotropicEmbedSym1) ∧
    (∃ C, IsEuclideanLpMultiplier 2 2 6 C anisotropicEmbedSym2) := by
  obtain ⟨C, _, hC⟩ := lizorkin_fourier_multiplier_proved
    (d := 2) (by norm_num) (q := 2) (s := 6) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 - 1 / 6 : ℝ) = 1 / 3 by norm_num] at hC
  obtain ⟨_, _, h0⟩ := exists_satisfiesLizorkinSymbolBound_anisotropicEmbedSym0
  obtain ⟨_, _, h1⟩ := exists_satisfiesLizorkinSymbolBound_anisotropicEmbedSym1
  obtain ⟨_, _, h2⟩ := exists_satisfiesLizorkinSymbolBound_anisotropicEmbedSym2
  exact ⟨⟨_, hC _ _ h0⟩, ⟨_, hC _ _ h1⟩, ⟨_, hC _ _ h2⟩⟩

end EmbeddingSymbols

/-! ### Section 2: Non-Degenerate Witness -/

section Witness

local instance instFactOneLeOfRealTwo_EmbeddingSymbols : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) :=
  PaperLib.Analysis.Fourier.fact_one_le_ofReal (by norm_num)

local instance instFactOneLeOfRealSix_EmbeddingSymbols : Fact (1 ≤ ENNReal.ofReal (6 : ℝ)) :=
  PaperLib.Analysis.Fourier.fact_one_le_ofReal (by norm_num)

/-- Positive `[Nontrivial]` multiplier witness: `euclideanLpMultiplierCLM` for
`anisotropicEmbedSym0` maps a smooth bump Schwartz function in $L^2(\mathbb{R}^2)$ to a nonzero
element of $L^6(\mathbb{R}^2)$. -/
public theorem exists_nonzero_euclideanLpMultiplierCLM_anisotropicEmbedSym0 :
    ∃ (C : ℝ) (hm : IsEuclideanLpMultiplier 2 2 6 C anisotropicEmbedSym0)
      (f : Lp ℂ (ENNReal.ofReal 2) (volume : Measure (EuclideanSpace ℝ (Fin 2)))),
      @PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM 2 2 6 C anisotropicEmbedSym0 hm
        (PaperLib.Analysis.Fourier.fact_one_le_ofReal (by norm_num))
        (PaperLib.Analysis.Fourier.fact_one_le_ofReal (by norm_num)) f ≠ 0 := by
  obtain ⟨C, hm⟩ := exists_isEuclideanLpMultiplier_anisotropicEmbedSyms.1
  let b : ContDiffBump (0 : E₂) := ⟨1, 2, zero_lt_one, by norm_num⟩
  let φ : 𝓢(E₂, ℂ) :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hφ_ne : φ.toLp 2 volume ≠ 0 := fun h0 ↦ by
    have hae : (φ : E₂ → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [φ.coeFn_toLp (p := 2) (by simp) volume,
        Lp.coeFn_zero ℂ 2 (volume : Measure E₂)] with x hx₁ hx₂
      rw [← hx₁, h0, hx₂]
    have h0eq : (φ 0 : ℂ) = 0 := congrFun (Measure.eq_of_ae_eq hae φ.continuous continuous_const) 0
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    rw [show φ 0 = (b 0 : ℂ) from rfl, hb0] at h0eq; norm_num at h0eq
  refine ⟨C, hm, φ.toLp (ENNReal.ofReal 2) volume, fun hzero ↦ hφ_ne ?_⟩
  let g := fun ξ ↦ anisotropicEmbedSym0 ξ * 𝓕 φ ξ
  have hg_int : Integrable g volume := ((isEuclideanLpMultiplier_iff.1 hm).2 φ).1
  have hg_mem2 : MemLp g 2 volume :=
    ((𝓕 φ).memLp 2 (by simp) volume).mono hg_int.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by
        simpa [g, norm_mul] using
          mul_le_mul_of_nonneg_right (norm_anisotropicEmbedSym0_le ξ) (norm_nonneg _))
  have hop0 : euclideanFourierMultiplierOp anisotropicEmbedSym0 φ =ᵐ[volume] 0 := by
    filter_upwards [PaperLib.Analysis.Fourier.coeFn_euclideanLpMultiplierCLM_toLp hm φ,
      Lp.coeFn_zero ℂ (ENNReal.ofReal 6) (volume : Measure E₂)] with x hx₁ hx₂
    rw [← hx₁, hzero, hx₂]
  have hinv0 : 𝓕⁻ (hg_mem2.toLp g) = 0 := Lp.ext <| by
    filter_upwards [PaperLib.Analysis.Fourier.lp2_fourierInv_multiplier_ae hg_int hg_mem2, hop0,
      Lp.coeFn_zero ℂ 2 (volume : Measure E₂)] with x hx₁ hx₂ hx₃; rw [hx₁, hx₂, hx₃]
  have hg0 : hg_mem2.toLp g = 0 := by simpa using congrArg 𝓕 hinv0
  have hf0 : (fun ξ ↦ (𝓕 φ : 𝓢(E₂, ℂ)) ξ) =ᵐ[volume] 0 := by
    filter_upwards [hg_mem2.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure E₂)] with ξ h₁ h₂
    have hmul0 : anisotropicEmbedSym0 ξ * (𝓕 φ : 𝓢(E₂, ℂ)) ξ = 0 := by
      have : (hg_mem2.toLp g : E₂ → ℂ) ξ = 0 := by rw [hg0, h₂]; rfl
      change g ξ = 0; rwa [← h₁]
    have hne : anisotropicEmbedSym0 ξ ≠ 0 := by
      rw [anisotropicEmbedSym0, Complex.ofReal_ne_zero]
      exact div_ne_zero one_ne_zero (by linarith [one_le_anisotropicDenom ξ])
    exact (mul_eq_zero.1 hmul0).resolve_left hne
  apply (Lp.fourierTransformₗᵢ E₂ ℂ).injective
  rw [map_zero]; change 𝓕 (φ.toLp 2 volume) = 0; rw [SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 φ).coeFn_toLp (p := 2) (by simp) volume, hf0,
    Lp.coeFn_zero ℂ 2 (volume : Measure E₂)] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃]

end Witness

end PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding
