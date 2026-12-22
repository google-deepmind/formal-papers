module

public import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.EmbeddingSymbols

import PaperLib.Analysis.StokesOseenExterior.BinaryDerivCalculus
import PaperLib.Analysis.StokesOseenExterior.LizorkinMultiplier
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Generalized Lizorkin Bound for `anisotropicEmbedSym0` ($\beta \in [0, 2/3]$)

Extends the $\beta = 1/3$ Lizorkin symbol estimate for
`anisotropicEmbedSym0 ξ = (1 + (2π ξ₀)² + (ξ₁ / ξ₀)²)⁻¹` to the full fractional interval
$0 \le \beta \le 2/3$, proving
`SatisfiesLizorkinSymbolBound 2 β 144 anisotropicEmbedSym0` and boundedness
as an $(L^r(\mathbb{R}^2), L^s(\mathbb{R}^2))$ Fourier multiplier whenever
$1 < r \le s$ and $1/r - 1/s \le 2/3$.

## Main declarations

* `FourierMultiplier.satisfiesLizorkinSymbolBound_kpEmbedSym0_of_mem_Icc`
* `FourierMultiplier.exists_isEuclideanLpMultiplier_kpEmbedSym0_of_le`

## References

* Claudianor O. Alves, Rui Ding, Chao Ji, *Existence and multiplicity of normalized solutions
  for the generalized Kadomtsev-Petviashvili equation in $\mathbb{R}^2$*, arXiv:2506.04967
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FourierMultiplier

open Filter MeasureTheory Set
open PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding
  (anisotropicDenom anisotropicEmbedSym0 one_le_anisotropicDenom
    exists_satisfiesLizorkinSymbolBound_anisotropicEmbedSym0)
open scoped ContDiff ENNReal NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma cPartialDeriv_congr_on_local {U : Set E₂} (hU : IsOpen U) {f g : E₂ → ℂ}
    (hfg : EqOn f g U) (j : Fin 2) :
    EqOn (TauCeti.PDE.cPartialDeriv j f) (TauCeti.PDE.cPartialDeriv j g) U := fun x hx ↦ by
  rw [TauCeti.PDE.cPartialDeriv_def, TauCeti.PDE.cPartialDeriv_def,
    (Filter.eventuallyEq_iff_exists_mem.2 ⟨U, hU.mem_nhds hx, hfg⟩).fderiv_eq]

private lemma diffAt_of_cd {U : Set E₂} (hU : IsOpen U) {f : E₂ → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {y : E₂} (hy : y ∈ U) : DifferentiableAt ℝ f y :=
  (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)

private lemma hasDerivAt_shift_coord (j : Fin 2) {f : E₂ → ℂ} {ξ : E₂}
    (hf : DifferentiableAt ℝ f ξ) :
    HasDerivAt (fun t : ℝ ↦ f (ξ + t • EuclideanSpace.single j 1))
      (TauCeti.PDE.cPartialDeriv j f ξ) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ ξ + t • EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add ξ
  simpa only [Function.comp_def, TauCeti.PDE.cPartialDeriv_def] using
    (by simpa [zero_smul, add_zero] using hf.hasFDerivAt :
      HasFDerivAt f (fderiv ℝ f ξ) (ξ + (0 : ℝ) • EuclideanSpace.single j 1)).comp_hasDerivAt 0
      hline

private lemma cPartialDeriv_eq_of_hasDerivAt (j : Fin 2) {f : E₂ → ℂ} {ξ : E₂} {v : ℂ}
    (hf : DifferentiableAt ℝ f ξ)
    (hd : HasDerivAt (fun t : ℝ ↦ f (ξ + t • EuclideanSpace.single j 1)) v 0) :
    TauCeti.PDE.cPartialDeriv j f ξ = v := (hd.unique (hasDerivAt_shift_coord j hf)).symm

private lemma add_smul_single_coord (y : E₂) (t : ℝ) :
    ((y + t • e₀) 0 = y 0 + t ∧ (y + t • e₀) 1 = y 1) ∧
    ((y + t • e₁) 0 = y 0 ∧ (y + t • e₁) 1 = y 1 + t) := by simp [EuclideanSpace.single]

private lemma binIdx_fin2_eval {U : Set E₂} (hU : IsOpen U) {f f₀ f₁ f₀₁ : E₂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hf0 : ∀ y ∈ U, TauCeti.PDE.cPartialDeriv 0 f y = f₀ y)
    (hf1 : ∀ y ∈ U, TauCeti.PDE.cPartialDeriv 1 f y = f₁ y)
    (hf01 : ∀ y ∈ U, TauCeti.PDE.cPartialDeriv 0 f₁ y = f₀₁ y) {ξ : E₂} (hξ : ξ ∈ U) :
    TauCeti.PDE.complexMultiIndexPartialDeriv
        (TauCeti.PDE.binIdx (∅ : Finset (Fin 2))) f ξ = f ξ ∧
    TauCeti.PDE.complexMultiIndexPartialDeriv
        (TauCeti.PDE.binIdx ({0} : Finset (Fin 2))) f ξ = f₀ ξ ∧
    TauCeti.PDE.complexMultiIndexPartialDeriv
        (TauCeti.PDE.binIdx ({1} : Finset (Fin 2))) f ξ = f₁ ξ ∧
    TauCeti.PDE.complexMultiIndexPartialDeriv
        (TauCeti.PDE.binIdx ({0, 1} : Finset (Fin 2))) f ξ = f₀₁ ξ := by
  have h0eq : EqOn (TauCeti.PDE.complexMultiIndexPartialDeriv
      (TauCeti.PDE.binIdx (∅ : Finset (Fin 2))) f) f U := fun _ _ ↦ by
    simp [TauCeti.PDE.binIdx_empty]
  have h1eq : EqOn (TauCeti.PDE.complexMultiIndexPartialDeriv
      (TauCeti.PDE.binIdx ({1} : Finset (Fin 2))) f) f₁ U := fun y hy ↦ by
    rw [show ({1} : Finset (Fin 2)) = insert 1 ∅ from rfl,
      TauCeti.PDE.complexMultiIndexPartialDeriv_binIdx_insert hU (Finset.notMem_empty 1) hf hy,
      cPartialDeriv_congr_on_local hU h0eq 1 hy, hf1 y hy]
  refine ⟨h0eq hξ, ?_, h1eq hξ, ?_⟩
  · rw [show ({0} : Finset (Fin 2)) = insert 0 ∅ from rfl,
      TauCeti.PDE.complexMultiIndexPartialDeriv_binIdx_insert hU (Finset.notMem_empty 0) hf hξ,
      cPartialDeriv_congr_on_local hU h0eq 0 hξ, hf0 ξ hξ]
  · rw [show ({0, 1} : Finset (Fin 2)) = insert 0 {1} from rfl,
      TauCeti.PDE.complexMultiIndexPartialDeriv_binIdx_insert hU (by decide) hf hξ,
      cPartialDeriv_congr_on_local hU h1eq 0 hξ, hf01 ξ hξ]

private lemma finset_fin2_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · left; ext i; fin_cases i <;> simp [h0, h1]

private lemma kpDenomC_inv_binIdx_bound :
    ∀ S : Finset (Fin 2), ∀ ξ ∈ TauCeti.PDE.nonZeroCoordSet 2,
      (∏ k ∈ S, |ξ k|) * ‖TauCeti.PDE.complexMultiIndexPartialDeriv (TauCeti.PDE.binIdx S)
        anisotropicEmbedSym0 ξ‖ ≤ 36 / anisotropicDenom ξ := by
  have hD_eq (y : E₂) : anisotropicDenom y = 1 + (2 * Real.pi * y 0) ^ 2 + (y 1 / y 0) ^ 2 := rfl
  have hSym0_eq (y : E₂) : anisotropicEmbedSym0 y = ((1 / anisotropicDenom y : ℝ) : ℂ) := rfl
  have hU := TauCeti.PDE.isOpen_nonZeroCoordSet 2
  let D : E₂ → ℂ := fun y ↦ (anisotropicDenom y : ℂ)
  let d₀ : E₂ → ℂ := fun y ↦ ((8 * Real.pi ^ 2 * y 0 - 2 * y 1 ^ 2 / y 0 ^ 3 : ℝ) : ℂ)
  let d₁ : E₂ → ℂ := fun y ↦ ((2 * y 1 / y 0 ^ 2 : ℝ) : ℂ)
  let d₀₁ : E₂ → ℂ := fun y ↦ ((-4 * y 1 / y 0 ^ 3 : ℝ) : ℂ)
  have hc0 : ContDiff ℝ ∞ (fun ξ : E₂ ↦ ((ξ 0 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj 0 : E₂ →L[ℝ] ℝ).contDiff
  have hc1 : ContDiff ℝ ∞ (fun ξ : E₂ ↦ ((ξ 1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj 1 : E₂ →L[ℝ] ℝ).contDiff
  have hc0inv : ContDiffOn ℝ ∞ (fun ξ : E₂ ↦ (((ξ 0 : ℝ) : ℂ))⁻¹)
      (TauCeti.PDE.nonZeroCoordSet 2) :=
    hc0.contDiffOn.inv fun ξ hξ ↦ Complex.ofReal_ne_zero.2 (TauCeti.PDE.mem_nonZeroCoordSet.1 hξ 0)
  have hD_cd : ContDiffOn ℝ ∞ D (TauCeti.PDE.nonZeroCoordSet 2) :=
    (((contDiffOn_const (c := (1 : ℂ))).add ((contDiffOn_const (c := (2 * Real.pi : ℂ)).mul
      hc0.contDiffOn).pow 2)).add ((hc1.contDiffOn.mul hc0inv).pow 2)).congr fun ξ _ ↦ by
      simp [D, hD_eq, div_eq_mul_inv]
  have hD_ne : ∀ y ∈ TauCeti.PDE.nonZeroCoordSet 2, D y ≠ 0 := fun y _ ↦
    Complex.ofReal_ne_zero.2 (by linarith [one_le_anisotropicDenom y])
  have hDinv_cd : ContDiffOn ℝ ∞ (fun y ↦ (D y)⁻¹) (TauCeti.PDE.nonZeroCoordSet 2) :=
    hD_cd.inv hD_ne
  have hd₁_cd : ContDiffOn ℝ ∞ d₁ (TauCeti.PDE.nonZeroCoordSet 2) :=
    ((contDiffOn_const.mul hc1.contDiffOn).mul (hc0inv.pow 2)).congr fun y _ ↦ by
      dsimp only [d₁]; push_cast; rw [div_eq_mul_inv, inv_pow]
  have hca (a : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add a
  have hda (a : ℝ) {b : ℝ} (hb : b ≠ 0) : HasDerivAt (fun t : ℝ ↦ a / (b + t)) (-a / b ^ 2) 0 := by
    convert (hasDerivAt_const (0 : ℝ) a).div (hca b) (by simpa using hb) using 1; simp [neg_div]
  have hcD0 : ∀ y ∈ TauCeti.PDE.nonZeroCoordSet 2, TauCeti.PDE.cPartialDeriv 0 D y = d₀ y :=
    fun y hy ↦ by
      have hy0 := TauCeti.PDE.mem_nonZeroCoordSet.1 hy 0
      refine cPartialDeriv_eq_of_hasDerivAt 0 (diffAt_of_cd hU hD_cd hy) ?_
      have ha : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi * (y 0 + t)) ^ 2)
          (8 * Real.pi ^ 2 * y 0) 0 := by
        convert ((hca (y 0)).const_mul (2 * Real.pi)).pow 2 using 1; simp; ring
      have hb : HasDerivAt (fun t : ℝ ↦ (y 1 / (y 0 + t)) ^ 2) (-(2 * y 1 ^ 2 / y 0 ^ 3)) 0 := by
        convert (hda (y 1) hy0).pow 2 using 1; simp; ring
      rw [show (fun t : ℝ ↦ D (y + t • e₀)) =
          fun t : ℝ ↦ ((1 + (2 * Real.pi * (y 0 + t)) ^ 2 + (y 1 / (y 0 + t)) ^ 2 : ℝ) : ℂ) from
        funext fun t ↦ by simp [D, hD_eq, (add_smul_single_coord y t).1]]
      convert (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ha).add hb).ofReal_comp using 1
      simp only [d₀]; push_cast; ring
  have hcD1 : ∀ y ∈ TauCeti.PDE.nonZeroCoordSet 2, TauCeti.PDE.cPartialDeriv 1 D y = d₁ y :=
    fun y hy ↦ by
      refine cPartialDeriv_eq_of_hasDerivAt 1 (diffAt_of_cd hU hD_cd hy) ?_
      have hb : HasDerivAt (fun t : ℝ ↦ ((y 1 + t) / y 0) ^ 2) (2 * y 1 / y 0 ^ 2) 0 := by
        convert ((hca (y 1)).div_const (y 0)).pow 2 using 1; simp; ring
      rw [show (fun t : ℝ ↦ D (y + t • e₁)) =
          fun t : ℝ ↦ ((1 + (2 * Real.pi * y 0) ^ 2 + ((y 1 + t) / y 0) ^ 2 : ℝ) : ℂ) from
        funext fun t ↦ by simp [D, hD_eq, (add_smul_single_coord y t).2]]
      convert ((hasDerivAt_const (0 : ℝ) (1 + (2 * Real.pi * y 0) ^ 2)).add hb).ofReal_comp
        using 1
      simp only [d₁, zero_add]
  have hcd₁0 : ∀ y ∈ TauCeti.PDE.nonZeroCoordSet 2, TauCeti.PDE.cPartialDeriv 0 d₁ y = d₀₁ y :=
    fun y hy ↦ by
      have hy0 := TauCeti.PDE.mem_nonZeroCoordSet.1 hy 0
      refine cPartialDeriv_eq_of_hasDerivAt 0 (diffAt_of_cd hU hd₁_cd hy) ?_
      have hsq : HasDerivAt (fun t : ℝ ↦ (y 0 + t) ^ 2) (2 * y 0) 0 := by
        convert (hca (y 0)).pow 2 using 1; simp
      rw [show (fun t : ℝ ↦ d₁ (y + t • e₀)) =
          fun t : ℝ ↦ ((2 * y 1 / (y 0 + t) ^ 2 : ℝ) : ℂ) from
        funext fun t ↦ by simp [d₁, (add_smul_single_coord y t).1]]
      refine HasDerivAt.ofReal_comp ?_
      convert (hasDerivAt_const (0 : ℝ) (2 * y 1)).div hsq (by simpa using pow_ne_zero 2 hy0)
        using 1
      field_simp [hy0]; ring
  have hbd_d₀ : ∀ y ∈ TauCeti.PDE.nonZeroCoordSet 2,
      |y 0| * ‖d₀ y‖ ≤ 4 * anisotropicDenom y := fun y hy ↦ by
    have hy0 := TauCeti.PDE.mem_nonZeroCoordSet.1 hy 0
    dsimp only [d₀]; rw [Complex.norm_real, Real.norm_eq_abs, ← abs_mul,
      show y 0 * (8 * Real.pi ^ 2 * y 0 - 2 * y 1 ^ 2 / y 0 ^ 3) =
        2 * (2 * Real.pi * y 0) ^ 2 - 2 * (y 1 / y 0) ^ 2 by field_simp; ring,
      hD_eq]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    linarith [sq_nonneg (2 * Real.pi * y 0), sq_nonneg (y 1 / y 0)]
  have hbd_d₁ : ∀ y ∈ TauCeti.PDE.nonZeroCoordSet 2,
      |y 1| * ‖d₁ y‖ ≤ 4 * anisotropicDenom y := fun y hy ↦ by
    have hy0 := TauCeti.PDE.mem_nonZeroCoordSet.1 hy 0
    dsimp only [d₁]; rw [Complex.norm_real, Real.norm_eq_abs, ← abs_mul,
      show y 1 * (2 * y 1 / y 0 ^ 2) = 2 * (y 1 / y 0) ^ 2 by field_simp,
      abs_of_nonneg (by positivity), hD_eq]
    linarith [sq_nonneg (2 * Real.pi * y 0), sq_nonneg (y 1 / y 0)]
  have hbd_d₀₁ : ∀ y ∈ TauCeti.PDE.nonZeroCoordSet 2,
      |y 0| * |y 1| * ‖d₀₁ y‖ ≤ 4 * anisotropicDenom y := fun y hy ↦ by
    have hy0 := TauCeti.PDE.mem_nonZeroCoordSet.1 hy 0
    dsimp only [d₀₁]; rw [Complex.norm_real, Real.norm_eq_abs, mul_assoc, ← abs_mul, ← abs_mul,
      show y 0 * (y 1 * (-4 * y 1 / y 0 ^ 3)) = -(4 * (y 1 / y 0) ^ 2) by field_simp,
      abs_neg, abs_of_nonneg (by positivity), hD_eq]
    linarith [sq_nonneg (2 * Real.pi * y 0), sq_nonneg (y 1 / y 0)]
  have hc_inv : ∀ j : Fin 2, ∀ y ∈ TauCeti.PDE.nonZeroCoordSet 2,
      TauCeti.PDE.cPartialDeriv j (fun z ↦ (D z)⁻¹) y =
        -(TauCeti.PDE.cPartialDeriv j D y / D y ^ 2) := fun j y hy ↦ by
    have hdiff := diffAt_of_cd hU hD_cd hy
    refine cPartialDeriv_eq_of_hasDerivAt j (hdiff.inv (hD_ne y hy)) ?_
    convert (hasDerivAt_shift_coord j hdiff).inv
      (by rw [zero_smul, add_zero]; exact hD_ne y hy) using 1
    simp only [zero_smul, add_zero, neg_div]
  let f₀₁ : E₂ → ℂ := fun y ↦ -d₀₁ y / D y ^ 2 + 2 * d₀ y * d₁ y / D y ^ 3
  have hinv_eval : ∀ y ∈ TauCeti.PDE.nonZeroCoordSet 2,
      TauCeti.PDE.complexMultiIndexPartialDeriv (TauCeti.PDE.binIdx (∅ : Finset (Fin 2)))
          (fun z ↦ (D z)⁻¹) y = (D y)⁻¹ ∧
      TauCeti.PDE.complexMultiIndexPartialDeriv (TauCeti.PDE.binIdx ({0} : Finset (Fin 2)))
          (fun z ↦ (D z)⁻¹) y = -(d₀ y / D y ^ 2) ∧
      TauCeti.PDE.complexMultiIndexPartialDeriv (TauCeti.PDE.binIdx ({1} : Finset (Fin 2)))
          (fun z ↦ (D z)⁻¹) y = -(d₁ y / D y ^ 2) ∧
      TauCeti.PDE.complexMultiIndexPartialDeriv (TauCeti.PDE.binIdx ({0, 1} : Finset (Fin 2)))
          (fun z ↦ (D z)⁻¹) y = f₀₁ y := fun y hy ↦ by
    refine binIdx_fin2_eval hU hDinv_cd (fun z hz ↦ by rw [hc_inv 0 z hz, hcD0 z hz])
      (fun z hz ↦ by rw [hc_inv 1 z hz, hcD1 z hz]) (fun z hz ↦ ?_) hy
    have hd_quot : ContDiffOn ℝ ∞ (fun w ↦ -(d₁ w / D w ^ 2)) (TauCeti.PDE.nonZeroCoordSet 2) :=
      (hd₁_cd.mul ((hD_cd.pow 2).inv fun w hw ↦ pow_ne_zero 2 (hD_ne w hw))).neg.congr
        fun w _ ↦ by dsimp only [D]; simp [div_eq_mul_inv]
    refine cPartialDeriv_eq_of_hasDerivAt 0 (diffAt_of_cd hU hd_quot hz) ?_
    have hlD2 : HasDerivAt (fun t : ℝ ↦ D (z + t • e₀) ^ 2) (2 * D z * d₀ z) 0 := by
      convert (hasDerivAt_shift_coord 0 (diffAt_of_cd hU hD_cd hz)).pow 2 using 1
      simp only [zero_smul, add_zero, hcD0 z hz]; ring
    have hdiv := ((hasDerivAt_shift_coord 0 (diffAt_of_cd hU hd₁_cd hz)).div hlD2
      (by simpa using pow_ne_zero 2 (hD_ne z hz))).neg
    rw [hcd₁0 z hz] at hdiv; simp only [zero_smul, add_zero] at hdiv
    convert hdiv using 1; have hne := hD_ne z hz; simp only [f₀₁]; field_simp; ring
  have hsym0_eq : (fun y : E₂ ↦ (D y)⁻¹) = anisotropicEmbedSym0 := by
    ext y; simp [D, hSym0_eq]
  intro S ξ hξ; rw [← hsym0_eq]
  have hDpos : 0 < anisotropicDenom ξ := by linarith [one_le_anisotropicDenom ξ]
  have hDn : ‖D ξ‖ = anisotropicDenom ξ := by
    simp [D, Complex.norm_real, Real.norm_of_nonneg hDpos.le]
  have hdiv_sq : ∀ {a : ℝ}, a ≤ 4 * anisotropicDenom ξ →
      a / anisotropicDenom ξ ^ 2 ≤ 36 / anisotropicDenom ξ := fun {a} ha ↦ by
    rw [div_le_div_iff₀ (pow_pos hDpos 2) hDpos]; nlinarith
  obtain ⟨he0, he1, he2, he3⟩ := hinv_eval ξ hξ
  rcases finset_fin2_cases S with rfl | rfl | rfl | rfl
  · rw [Finset.prod_empty, one_mul, he0, norm_inv, hDn, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hDpos.le
  · rw [Finset.prod_singleton, he1, norm_neg, norm_div, norm_pow, hDn, ← mul_div_assoc]
    exact hdiv_sq (hbd_d₀ ξ hξ)
  · rw [Finset.prod_singleton, he2, norm_neg, norm_div, norm_pow, hDn, ← mul_div_assoc]
    exact hdiv_sq (hbd_d₁ ξ hξ)
  · rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), he3]
    have htri : |ξ 0| * |ξ 1| * ‖f₀₁ ξ‖ ≤
        (|ξ 0| * |ξ 1| * ‖d₀₁ ξ‖) / anisotropicDenom ξ ^ 2 +
          2 * ((|ξ 0| * ‖d₀ ξ‖) / anisotropicDenom ξ) *
            ((|ξ 1| * ‖d₁ ξ‖) / anisotropicDenom ξ) / anisotropicDenom ξ := by
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans_eq ?_
      simp only [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_ofNat, hDn]; ring
    have h1b : (|ξ 0| * |ξ 1| * ‖d₀₁ ξ‖) / anisotropicDenom ξ ^ 2 ≤
        4 / anisotropicDenom ξ := by
      rw [div_le_div_iff₀ (pow_pos hDpos 2) hDpos]; nlinarith [hbd_d₀₁ ξ hξ]
    have h2b : 2 * ((|ξ 0| * ‖d₀ ξ‖) / anisotropicDenom ξ) *
        ((|ξ 1| * ‖d₁ ξ‖) / anisotropicDenom ξ) / anisotropicDenom ξ ≤
        32 / anisotropicDenom ξ := by
      have ha : (|ξ 0| * ‖d₀ ξ‖) / anisotropicDenom ξ ≤ 4 :=
        (div_le_iff₀ hDpos).2 (hbd_d₀ ξ hξ)
      have hb : (|ξ 1| * ‖d₁ ξ‖) / anisotropicDenom ξ ≤ 4 :=
        (div_le_iff₀ hDpos).2 (hbd_d₁ ξ hξ)
      refine div_le_div_of_nonneg_right ?_ hDpos.le
      nlinarith [div_nonneg (mul_nonneg (abs_nonneg (ξ 0)) (norm_nonneg (d₀ ξ))) hDpos.le,
        div_nonneg (mul_nonneg (abs_nonneg (ξ 1)) (norm_nonneg (d₁ ξ))) hDpos.le]
    exact (htri.trans (add_le_add h1b h2b)).trans_eq (by ring)

private lemma kpEmbedSym0_weight_beta_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 2 / 3)
    {ξ : E₂} (hξ : ξ ∈ TauCeti.PDE.nonZeroCoordSet 2) :
    (∏ j : Fin 2, |ξ j| ^ β) ≤ anisotropicDenom ξ := by
  have hD_eq (y : E₂) : anisotropicDenom y = 1 + (2 * Real.pi * y 0) ^ 2 + (y 1 / y 0) ^ 2 := rfl
  have hx0 : 0 < |ξ 0| := abs_pos.2 (TauCeti.PDE.mem_nonZeroCoordSet.1 hξ 0)
  have hx1 : 0 < |ξ 1| := abs_pos.2 (TauCeti.PDE.mem_nonZeroCoordSet.1 hξ 1)
  have ha : ((2 * Real.pi * ξ 0) ^ 2) ^ β = (2 * Real.pi) ^ (2 * β) * |ξ 0| ^ (2 * β) := by
    rw [← sq_abs (2 * Real.pi * ξ 0), ← Real.rpow_natCast |2 * Real.pi * ξ 0| 2,
      ← Real.rpow_mul (abs_nonneg _), abs_mul, abs_of_pos Real.two_pi_pos,
      Real.mul_rpow Real.two_pi_pos.le hx0.le]; ring_nf
  have hb : ((ξ 1 / ξ 0) ^ 2) ^ (β / 2) = |ξ 1| ^ β * |ξ 0| ^ (-β) := by
    rw [← sq_abs (ξ 1 / ξ 0), ← Real.rpow_natCast |ξ 1 / ξ 0| 2,
      ← Real.rpow_mul (abs_nonneg _), show ((2 : ℕ) : ℝ) * (β / 2) = β by ring, abs_div,
      Real.div_rpow hx1.le hx0.le, div_eq_mul_inv, ← Real.rpow_neg hx0.le]
  have hbase : (∏ j : Fin 2, |ξ j| ^ β) ≤
      ((2 * Real.pi * ξ 0) ^ 2) ^ β * ((ξ 1 / ξ 0) ^ 2) ^ (β / 2) := by
    rw [Fin.prod_univ_two, ha, hb]
    calc |ξ 0| ^ β * |ξ 1| ^ β
        ≤ (2 * Real.pi) ^ (2 * β) * (|ξ 0| ^ β * |ξ 1| ^ β) :=
          le_mul_of_one_le_left (by positivity)
            (Real.one_le_rpow (by linarith [Real.two_le_pi]) (by linarith))
      _ = (2 * Real.pi) ^ (2 * β) * ((|ξ 0| ^ (2 * β) * |ξ 0| ^ (-β)) * |ξ 1| ^ β) := by
          congr 1; rw [← Real.rpow_add hx0, show 2 * β + -β = β by ring]
      _ = ((2 * Real.pi) ^ (2 * β) * |ξ 0| ^ (2 * β)) * (|ξ 1| ^ β * |ξ 0| ^ (-β)) := by ring
  have hgm := Real.geom_mean_le_arith_mean3_weighted (w₁ := β) (w₂ := β / 2)
    (w₃ := 1 - 3 * β / 2) hβ0 (by linarith) (by linarith)
    (sq_nonneg (2 * Real.pi * ξ 0)) (sq_nonneg (ξ 1 / ξ 0)) zero_le_one (by ring)
  simp only [Real.one_rpow, mul_one] at hgm
  rw [hD_eq]
  have ha_le : β * (2 * Real.pi * ξ 0) ^ 2 ≤ 1 * (2 * Real.pi * ξ 0) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hb_le : β / 2 * (ξ 1 / ξ 0) ^ 2 ≤ 1 * (ξ 1 / ξ 0) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- Generalized Lizorkin symbol bound for `anisotropicEmbedSym0` across the entire fractional
range $0 \le \beta \le 2/3$:
`SatisfiesLizorkinSymbolBound 2 β 144 anisotropicEmbedSym0`. -/
theorem satisfiesLizorkinSymbolBound_kpEmbedSym0_of_mem_Icc {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 2 / 3) :
    TauCeti.PDE.SatisfiesLizorkinSymbolBound 2 β 144
      PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.anisotropicEmbedSym0 := by
  obtain ⟨_, _, hbase_bound⟩ := exists_satisfiesLizorkinSymbolBound_anisotropicEmbedSym0
  have hbase := TauCeti.PDE.satisfiesLizorkinSymbolBound_iff.1 hbase_bound
  refine TauCeti.PDE.satisfiesLizorkinSymbolBound_iff.2
    ⟨hβ0, by linarith, by norm_num, hbase.2.2.2.1, hbase.2.2.2.2.1, fun α hα ξ hξ ↦ ?_⟩
  rw [TauCeti.PDE.eq_binIdx_of_isBinaryMultiIndex hα]
  set S := Finset.univ.filter fun i : Fin 2 ↦ α i = 1
  have hDpos : 0 < anisotropicDenom ξ := by linarith [one_le_anisotropicDenom ξ]
  have hprod_split :
      (∏ j : Fin 2, |ξ j| ^ (β + (TauCeti.PDE.binIdx S j : ℝ))) =
        (∏ j : Fin 2, |ξ j| ^ β) * ∏ j ∈ S, |ξ j| := by
    rw [show (∏ j : Fin 2, |ξ j| ^ (β + (TauCeti.PDE.binIdx S j : ℝ))) =
        (∏ j : Fin 2, |ξ j| ^ β) * ∏ j : Fin 2, |ξ j| ^ (TauCeti.PDE.binIdx S j : ℝ) by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦
        Real.rpow_add (abs_pos.2 (TauCeti.PDE.mem_nonZeroCoordSet.1 hξ j)) _ _]
    congr 1; rw [← Finset.prod_subset (Finset.subset_univ S)]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [TauCeti.PDE.binIdx_apply, hj]
    · intro j _ hj; simp [TauCeti.PDE.binIdx_apply, hj]
  rw [hprod_split, mul_assoc]
  calc _ ≤ anisotropicDenom ξ * (36 / anisotropicDenom ξ) :=
        mul_le_mul (kpEmbedSym0_weight_beta_le hβ0 hβ1 hξ) (kpDenomC_inv_binIdx_bound S ξ hξ)
          (by positivity) hDpos.le
    _ = 36 := mul_div_cancel₀ _ hDpos.ne'
    _ ≤ 144 := by norm_num

/-- For any exponents $1 < r \le s$ with $1/r - 1/s \le 2/3$, `anisotropicEmbedSym0` defines a
bounded $(L^r(\mathbb{R}^2), L^s(\mathbb{R}^2))$ Fourier multiplier with a strictly positive
constant. -/
theorem exists_isEuclideanLpMultiplier_kpEmbedSym0_of_le {r s : ℝ} (hr : 1 < r) (hrs : r ≤ s)
    (hgap : 1 / r - 1 / s ≤ 2 / 3) :
    ∃ C > 0, TauCeti.PDE.IsEuclideanLpMultiplier 2 r s C
      PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.anisotropicEmbedSym0 := by
  have hβ0 : 0 ≤ 1 / r - 1 / s := sub_nonneg.2 (one_div_le_one_div_of_le (by linarith) hrs)
  obtain ⟨C, hCpos, hC⟩ := TauCeti.PDE.lizorkin_fourier_multiplier_proved (d := 2) (by norm_num)
    hr hrs (by linarith)
  exact ⟨C * 144, by positivity,
    hC 144 _ (satisfiesLizorkinSymbolBound_kpEmbedSym0_of_mem_Icc hβ0 hgap)⟩

end FourierMultiplier
