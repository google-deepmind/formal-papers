module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
public import TauCeti.Analysis.Fourier.L2Multiplier.L1
public import TauCeti.Analysis.Fourier.L2Multiplier.Operator
public import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
public import TauCeti.Analysis.Fourier.RieszTransform.Basic

import PaperLib.Analysis.StokesOseenExterior.HomogeneousLittlewoodPaley
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.Postcomposition
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# One-Dimensional Dyadic Fourier Multipliers

This module builds the Hilbert-space-valued one-dimensional Fourier multiplier machinery forming
the engine behind the $d$-dimensional sharp dyadic Littlewood–Paley decomposition:

1. **General $L^2$ Fourier multiplier helpers**: post-composition commutation with $L^2$ Fourier
   multipliers, reflection formula for `𝓕⁻`, and pointwise inverse Fourier integral representation
   on $L^1 \cap L^2$ and Schwartz functions.
2. **One-dimensional half-line and interval projections**: expressing the frequency projection
   $P_{(0, \infty)}$ via the one-dimensional Riesz (Hilbert) transform and delegating the
   vector-valued half-line family bound to `HomogeneousLittlewoodPaley` yields uniform $L^p$
   estimates for finite families of half-lines $(a_i, \infty)$ and intervals $(a_i, b_i]$.
3. **One-dimensional sharp dyadic Littlewood–Paley**: combining the homogeneous smooth
   Littlewood–Paley inequality from `HomogeneousLittlewoodPaley` with the vector-valued interval
   projection bound gives the one-dimensional sharp dyadic Littlewood–Paley forward inequality for
   every complex Hilbert space $F$ and $1 < p < \infty$.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal NNReal FourierTransform ComplexInnerProductSpace SchwartzMap
  RealInnerProductSpace

namespace TauCeti.PDE

/-! ### General $L^2$ Fourier Transform and Multiplier Helpers -/

section L2FourierHelpers

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Post-composition by a continuous $\mathbb{C}$-linear map commutes with every $L^2$ Fourier
multiplier. -/
theorem compLpL_fourierMultiplierCLM (L : F →L[ℂ] G) (m : Lp ℂ ∞ (volume : Measure E))
    (f : Lp F 2 (volume : Measure E)) :
    L.compLpL 2 (volume : Measure E) (Lp.fourierMultiplierCLM F m f) =
      Lp.fourierMultiplierCLM G m (L.compLpL 2 (volume : Measure E) f) :=
  (Lp.fourierMultiplierCLM_compLp m L f).symm

/-- On $L^2(E, F)$, the inverse Fourier transform is the reflection of the Fourier transform. -/
theorem fourierInv_eq_compMeasurePreserving_neg (f : Lp F 2 (volume : Measure E)) :
    𝓕⁻ f = Lp.compMeasurePreserving (fun x : E ↦ -x) (Measure.measurePreserving_neg volume)
      (𝓕 f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_fourierInv f,
    Lp.coeFn_compMeasurePreserving (𝓕 f) (Measure.measurePreserving_neg volume)] with x h1 h2
  rw [h1, h2, Function.comp_apply]

/-- On $L^1 \cap L^2$, the $L^2$ inverse Fourier transform agrees almost everywhere with the
inverse Fourier integral. -/
theorem coeFn_fourierInv_toLp {f : E → F} (hf : Integrable f) (hf₂ : MemLp f 2) :
    ⇑(𝓕⁻ (hf₂.toLp f) : Lp F 2 (volume : Measure E)) =ᵐ[volume] 𝓕⁻ f :=
  hf.coeFn_fourierInv_toLp hf₂

/-- For a Schwartz function $\varphi$ and a bounded symbol $m$, the $L^2$ multiplier agrees almost
everywhere with the inverse Fourier integral $\mathcal{F}^{-1}[m \mathcal{F}\varphi]$. -/
theorem coeFn_fourierMultiplierCLM_schwartz {m : Lp ℂ ∞ (volume : Measure E)} {m' : E → ℂ}
    (hm : (m : E → ℂ) =ᵐ[volume] m') (φ : 𝓢(E, F))
    (hint : Integrable (fun ξ ↦ m' ξ • 𝓕 φ ξ) volume) :
    ⇑(Lp.fourierMultiplierCLM F m (φ.toLp 2)) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m' ξ • 𝓕 φ ξ) := by
  have hmem : MemLp (fun ξ ↦ m' ξ • 𝓕 φ ξ) 2 volume := by
    have hEq : (m • 𝓕 (φ.toLp 2) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ ↦ m' ξ • 𝓕 φ ξ := by
      rw [SchwartzMap.toLp_fourier_eq]
      filter_upwards [Lp.coeFn_lpSMul (r := 2) m ((𝓕 φ).toLp 2), hm,
        (𝓕 φ).coeFn_toLp (p := 2) two_ne_zero] with ξ h1 h2 h3
      rw [h1, Pi.smul_apply', h2, h3]
    exact (Lp.memLp _).ae_eq hEq
  have hlp : (m • 𝓕 (φ.toLp 2) : Lp F 2 (volume : Measure E)) = hmem.toLp _ := by
    apply Lp.ext
    rw [SchwartzMap.toLp_fourier_eq]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) m ((𝓕 φ).toLp 2), hm,
      (𝓕 φ).coeFn_toLp (p := 2) two_ne_zero, hmem.coeFn_toLp] with ξ h1 h2 h3 h4
    rw [h1, Pi.smul_apply', h2, h3, h4]
  rw [Lp.fourierMultiplierCLM_apply, hlp]
  exact hint.coeFn_fourierInv_toLp hmem

end L2FourierHelpers

/-! ### One-Dimensional Modulation, Half-Line Projections, and Vector-Valued Bounds -/

section OneDimProjections

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Indicator symbol of a measurable set $S \subseteq E$ in $L^\infty(E; \mathbb{C})$. -/
def indicatorSymbolLp {E : Type*} [MeasureSpace E]
    (S : Set E) (hS : MeasurableSet S) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_top_of_bound ((measurable_const.indicator hS).aestronglyMeasurable) 1
    (.of_forall fun ξ ↦ by
      by_cases h : ξ ∈ S <;> simp [h])).toLp
    (S.indicator fun _ ↦ (1 : ℂ))

theorem coeFn_indicatorSymbolLp {E : Type*} [MeasureSpace E]
    (S : Set E) (hS : MeasurableSet S) :
    (indicatorSymbolLp S hS : E → ℂ) =ᵐ[volume] S.indicator (fun _ ↦ (1 : ℂ)) :=
  MemLp.coeFn_toLp _

variable (F) in
/-- One-dimensional frequency projection onto the half-line $(a, \infty)$. -/
def halfLineProj1D (a : ℝ) : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM F (indicatorSymbolLp (Ioi a) measurableSet_Ioi)

lemma halfLineProj1D_def (a : ℝ) :
    halfLineProj1D F a =
      Lp.fourierMultiplierCLM F (indicatorSymbolLp (Ioi a) measurableSet_Ioi) := by
  simp [halfLineProj1D]

variable (F) in
/-- One-dimensional frequency projection onto the half-open interval $(a, b]$. -/
def intervalProj1D (a b : ℝ) : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM F (indicatorSymbolLp (Ioc a b) measurableSet_Ioc)

/-- The half-line projection $P_{(0, \infty)}$ equals $\frac{1}{2}(I + i R_1)$ via the
one-dimensional Riesz (Hilbert) transform $R_1$. -/
theorem halfLineProj1D_zero_eq_riesz :
    halfLineProj1D F 0 =
      ((2 : ℂ)⁻¹) • (ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure ℝ)) +
        Complex.I • TauCeti.rieszTransform F (1 : ℝ)) := by
  let oneSym : Lp ℂ ∞ (volume : Measure ℝ) := indicatorSymbolLp Set.univ MeasurableSet.univ
  have hone_ae : (oneSym : ℝ → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
    filter_upwards [coeFn_indicatorSymbolLp (Set.univ : Set ℝ) MeasurableSet.univ] with ξ hξ
    simpa using hξ
  have hsym : indicatorSymbolLp (Ioi (0 : ℝ)) measurableSet_Ioi =
      ((2 : ℂ)⁻¹) • (oneSym + Complex.I • TauCeti.rieszSymbolLp (1 : ℝ)) := by
    apply Lp.ext
    filter_upwards [coeFn_indicatorSymbolLp (Ioi (0 : ℝ)) measurableSet_Ioi,
      Lp.coeFn_smul ((2 : ℂ)⁻¹) (oneSym + Complex.I • TauCeti.rieszSymbolLp (1 : ℝ)),
      Lp.coeFn_add oneSym (Complex.I • TauCeti.rieszSymbolLp (1 : ℝ)),
      hone_ae,
      Lp.coeFn_smul Complex.I (TauCeti.rieszSymbolLp (1 : ℝ)),
      TauCeti.coeFn_rieszSymbolLp (1 : ℝ),
      Measure.ae_ne (volume : Measure ℝ) (0 : ℝ)] with ξ h1 h2 h3 h4 h5 h6 hne
    rw [h1, h2, Pi.smul_apply, h3, Pi.add_apply, h4, h5, Pi.smul_apply, h6]
    simp only [smul_eq_mul, TauCeti.rieszSymbol_apply, RCLike.inner_apply, conj_trivial,
      one_mul, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ξ ∉ Ioi (0 : ℝ) := not_lt.2 hlt.le
      rw [Set.indicator_of_notMem hnot, abs_of_neg hlt, div_neg, div_self hne]
      push_cast
      have hI : Complex.I * (-Complex.I * -1) = -1 := by
        calc Complex.I * (-Complex.I * -1) = Complex.I * Complex.I := by ring
          _ = -1 := Complex.I_mul_I
      rw [hI]
      ring
    · have hmem : ξ ∈ Ioi (0 : ℝ) := hgt
      rw [Set.indicator_of_mem hmem, abs_of_pos hgt, div_self hne]
      push_cast
      have hI : Complex.I * (-Complex.I * 1) = 1 := by
        calc Complex.I * (-Complex.I * 1) = -(Complex.I * Complex.I) := by ring
          _ = 1 := by rw [Complex.I_mul_I, neg_neg]
      rw [hI]
      ring
  have hone : Lp.fourierMultiplierCLM F oneSym =
      ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure ℝ)) := by
    rw [Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1) hone_ae, one_smul]
  rw [halfLineProj1D, hsym, Lp.fourierMultiplierCLM_smul, Lp.fourierMultiplierCLM_add,
    Lp.fourierMultiplierCLM_smul, hone, TauCeti.rieszTransform_def]

/-- $L^p$ boundedness of the one-dimensional projection $P_{(0, \infty)}$ for any complex Hilbert
space $F$ and $1 < p < \infty$. -/
theorem exists_eLpNorm_halfLineProj1D_zero_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure ℝ),
      eLpNorm (halfLineProj1D F 0 f) p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszTransform_le (E := ℝ) (F := F) hp hp_top
  refine ⟨1 + C, fun f ↦ ?_⟩
  have hrepr : halfLineProj1D F 0 f =
      ((2 : ℂ)⁻¹) • (f + Complex.I • TauCeti.rieszTransform F (1 : ℝ) f) := by
    rw [halfLineProj1D_zero_eq_riesz]
    simp
  have hae : (halfLineProj1D F 0 f : ℝ → F) =ᵐ[volume]
      ((2 : ℂ)⁻¹) • (fun x ↦ f x + Complex.I • TauCeti.rieszTransform F (1 : ℝ) f x) := by
    rw [hrepr]
    filter_upwards [Lp.coeFn_smul ((2 : ℂ)⁻¹) (f + Complex.I • TauCeti.rieszTransform F (1 : ℝ) f),
      Lp.coeFn_add f (Complex.I • TauCeti.rieszTransform F (1 : ℝ) f),
      Lp.coeFn_smul Complex.I (TauCeti.rieszTransform F (1 : ℝ) f)] with x h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.smul_apply, Pi.smul_apply]
  rw [eLpNorm_congr_ae hae, eLpNorm_const_smul]
  have hhalf : ‖((2 : ℂ)⁻¹)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, norm_inv, Complex.norm_ofNat]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  have hadd : eLpNorm (fun x ↦ f x + Complex.I • TauCeti.rieszTransform F (1 : ℝ) f x) p volume ≤
      eLpNorm f p volume + eLpNorm (TauCeti.rieszTransform F (1 : ℝ) f) p volume := by
    change eLpNorm ((f : ℝ → F) + Complex.I • (TauCeti.rieszTransform F (1 : ℝ) f : ℝ → F)) p
      volume ≤ _
    refine (eLpNorm_add_le hp.le).trans_eq ?_
    congr 1
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul]
  calc ‖((2 : ℂ)⁻¹)‖ₑ *
        eLpNorm (fun x ↦ f x + Complex.I • TauCeti.rieszTransform F (1 : ℝ) f x) p volume
      ≤ 1 * (eLpNorm f p volume + eLpNorm (TauCeti.rieszTransform F (1 : ℝ) f) p volume) := by
        gcongr
    _ ≤ eLpNorm f p volume + C * eLpNorm f p volume := by
        rw [one_mul]
        gcongr
        simpa using hC (1 : ℝ) f
    _ = ↑(1 + C) * eLpNorm f p volume := by
        push_cast
        ring

private lemma indicatorSymbolLp_Ioi_eq_halfLineLp (a : ℝ) :
    indicatorSymbolLp (Ioi a) measurableSet_Ioi = halfLineLp a := by
  apply Lp.ext
  filter_upwards [coeFn_indicatorSymbolLp (Ioi a) measurableSet_Ioi, coeFn_halfLineLp a]
    with ξ h1 h2
  rw [h1, h2, halfLineIndicator_apply, Set.indicator_apply]
  simp

/-- Vector-valued one-dimensional half-line projection bound: for any complex Hilbert space $G$
and $1 < p < \infty$, there exists $C$ independent of the cardinality $n$ and the cutoffs $a_i$
such that
$\bigl\|\bigl(\sum_i \|P_{(a_i, \infty)} g_i\|^2\bigr)^{1/2}\bigr\|_p \le
C \bigl\|\bigl(\sum_i \|g_i\|^2\bigr)^{1/2}\bigr\|_p$. -/
theorem exists_eLpNorm_vector_halfLineProj1D_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (a : Fin n → ℝ) (g : Fin n → Lp G 2 (volume : Measure ℝ)),
      eLpNorm (fun x ↦ (∑ i : Fin n, ‖halfLineProj1D G (a i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        volume ≤
        C * eLpNorm (fun x ↦ (∑ i : Fin n, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_halfLine_family_le (F := G) hp hp_top
  refine ⟨C, fun n a g ↦ ?_⟩
  simpa only [halfLineProj1D, indicatorSymbolLp_Ioi_eq_halfLineLp] using
    hC (Finset.univ : Finset (Fin n)) a g

private lemma intervalProj1D_eq_sub {a b : ℝ} (hab : a ≤ b) :
    intervalProj1D F a b = halfLineProj1D F a - halfLineProj1D F b := by
  have hsym : indicatorSymbolLp (Ioc a b) measurableSet_Ioc =
      indicatorSymbolLp (Ioi a) measurableSet_Ioi -
        indicatorSymbolLp (Ioi b) measurableSet_Ioi := by
    apply Lp.ext
    filter_upwards [coeFn_indicatorSymbolLp (Ioc a b) measurableSet_Ioc,
      Lp.coeFn_sub (indicatorSymbolLp (Ioi a) measurableSet_Ioi)
        (indicatorSymbolLp (Ioi b) measurableSet_Ioi),
      coeFn_indicatorSymbolLp (Ioi a) measurableSet_Ioi,
      coeFn_indicatorSymbolLp (Ioi b) measurableSet_Ioi] with ξ h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4]
    by_cases ha : ξ ∈ Ioi a <;> by_cases hb : ξ ∈ Ioi b
    · have hnot : ξ ∉ Ioc a b := fun h ↦ not_lt.2 h.2 hb
      simp [Set.indicator_of_notMem hnot, Set.indicator_of_mem ha, Set.indicator_of_mem hb]
    · have hmem : ξ ∈ Ioc a b := ⟨ha, not_lt.1 hb⟩
      simp [Set.indicator_of_mem hmem, Set.indicator_of_mem ha, Set.indicator_of_notMem hb]
    · exfalso; exact ha (hab.trans_lt hb)
    · have hnot : ξ ∉ Ioc a b := fun h ↦ ha h.1
      simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem ha, Set.indicator_of_notMem hb]
  rw [intervalProj1D, halfLineProj1D, halfLineProj1D, hsym, sub_eq_add_neg,
    Lp.fourierMultiplierCLM_add, ← neg_one_smul ℂ (indicatorSymbolLp (Ioi b) measurableSet_Ioi),
    Lp.fourierMultiplierCLM_smul, neg_one_smul, ← sub_eq_add_neg]

private lemma ennreal_add_sq_le_four_mul (u v : ℝ≥0∞) :
    (u + v) ^ 2 ≤ 4 * (u ^ 2 + v ^ 2) := by
  have hmax : u + v ≤ 2 * max u v := by
    calc u + v ≤ max u v + max u v := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max u v := by ring
  calc (u + v) ^ 2 ≤ (2 * max u v) ^ 2 := by gcongr
    _ = 4 * (max u v) ^ 2 := by ring
    _ ≤ 4 * (u ^ 2 + v ^ 2) := by
      gcongr
      rcases le_total u v with h | h
      · rw [max_eq_right h]; exact le_add_left le_rfl
      · rw [max_eq_left h]; exact le_add_right le_rfl

private lemma ennreal_rpow_half_add_le (A B : ℝ≥0∞) :
    (A + B) ^ (2⁻¹ : ℝ) ≤ 2 * (A ^ (2⁻¹ : ℝ) + B ^ (2⁻¹ : ℝ)) := by
  have h1 : A + B ≤ 4 * max A B := by
    calc A + B ≤ max A B + max A B := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max A B := by ring
      _ ≤ 4 * max A B := by gcongr; norm_num
  have h4 : (4 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 2 := by
    rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num,
      ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
  calc (A + B) ^ (2⁻¹ : ℝ) ≤ (4 * max A B) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = 2 * (max A B) ^ (2⁻¹ : ℝ) := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h4]
    _ ≤ 2 * (A ^ (2⁻¹ : ℝ) + B ^ (2⁻¹ : ℝ)) := by
      gcongr
      rcases le_total A B with h | h
      · rw [max_eq_right h]; exact le_add_left le_rfl
      · rw [max_eq_left h]; exact le_add_right le_rfl

/-- Vector-valued one-dimensional interval projection bound for arbitrary intervals $(a_i, b_i]$
with $a_i \le b_i$. -/
theorem exists_eLpNorm_vector_intervalProj1D_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (a b : Fin n → ℝ) (_ : ∀ i, a i ≤ b i)
      (g : Fin n → Lp G 2 (volume : Measure ℝ)),
      eLpNorm (fun x ↦ (∑ i : Fin n, ‖intervalProj1D G (a i) (b i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        volume ≤
        C * eLpNorm (fun x ↦ (∑ i : Fin n, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_vector_halfLineProj1D_le (G := G) hp hp_top
  refine ⟨8 * C, fun n a b hab g ↦ ?_⟩
  let A : ℝ → ℝ≥0∞ := fun x ↦ (∑ i : Fin n, ‖halfLineProj1D G (a i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  let B : ℝ → ℝ≥0∞ := fun x ↦ (∑ i : Fin n, ‖halfLineProj1D G (b i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hmeas_lhs : AEStronglyMeasurable
      (fun x ↦ (∑ i : Fin n, ‖intervalProj1D G (a i) (b i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume :=
    ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  have hmeasA : AEStronglyMeasurable A volume :=
    ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  have hmeasB : AEStronglyMeasurable B volume :=
    ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  have hae : ∀ᵐ x ∂(volume : Measure ℝ),
      (∑ i : Fin n, ‖intervalProj1D G (a i) (b i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ≤
        4 * (A x + B x) := by
    have hsub : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i : Fin n,
        intervalProj1D G (a i) (b i) (g i) x =
          halfLineProj1D G (a i) (g i) x - halfLineProj1D G (b i) (g i) x :=
      ae_all_iff.2 fun i ↦ by
        rw [intervalProj1D_eq_sub (hab i), sub_apply]
        exact Lp.coeFn_sub _ _
    filter_upwards [hsub] with x hx
    have hsum : ∑ i : Fin n, ‖intervalProj1D G (a i) (b i) (g i) x‖ₑ ^ 2 ≤
        4 * ((∑ i : Fin n, ‖halfLineProj1D G (a i) (g i) x‖ₑ ^ 2) +
          (∑ i : Fin n, ‖halfLineProj1D G (b i) (g i) x‖ₑ ^ 2)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hx i]
      calc ‖halfLineProj1D G (a i) (g i) x - halfLineProj1D G (b i) (g i) x‖ₑ ^ 2
          ≤ (‖halfLineProj1D G (a i) (g i) x‖ₑ + ‖halfLineProj1D G (b i) (g i) x‖ₑ) ^ 2 := by
            gcongr; exact eNorm_sub_le
        _ ≤ 4 * (‖halfLineProj1D G (a i) (g i) x‖ₑ ^ 2 +
              ‖halfLineProj1D G (b i) (g i) x‖ₑ ^ 2) := ennreal_add_sq_le_four_mul _ _
    have h4 : (4 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 2 := by
      rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num,
        ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
    calc (∑ i : Fin n, ‖intervalProj1D G (a i) (b i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
        ≤ (4 * ((∑ i : Fin n, ‖halfLineProj1D G (a i) (g i) x‖ₑ ^ 2) +
            (∑ i : Fin n, ‖halfLineProj1D G (b i) (g i) x‖ₑ ^ 2))) ^ (2⁻¹ : ℝ) :=
          ENNReal.rpow_le_rpow hsum (by norm_num)
      _ = 2 * ((∑ i : Fin n, ‖halfLineProj1D G (a i) (g i) x‖ₑ ^ 2) +
            (∑ i : Fin n, ‖halfLineProj1D G (b i) (g i) x‖ₑ ^ 2)) ^ (2⁻¹ : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h4]
      _ ≤ 2 * (2 * (A x + B x)) := by gcongr; exact ennreal_rpow_half_add_le _ _
      _ = 4 * (A x + B x) := by ring
  calc eLpNorm (fun x ↦ (∑ i : Fin n, ‖intervalProj1D G (a i) (b i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        volume
      ≤ eLpNorm (fun x ↦ (4 : ℝ≥0∞) * (A x + B x)) p volume :=
        eLpNorm_mono_eNorm_ae hmeas_lhs (hae.mono fun x hx ↦ by simpa using hx)
    _ = 4 * eLpNorm (A + B) p volume :=
        eLpNorm_const_mul_ennreal (hmeasA.add hmeasB)
    _ ≤ 4 * (eLpNorm A p volume + eLpNorm B p volume) := by
        gcongr
        exact eLpNorm_add_le hp.le
    _ ≤ 4 * (C * eLpNorm (fun x ↦ (∑ i : Fin n, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume +
          C * eLpNorm (fun x ↦ (∑ i : Fin n, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume) := by
        gcongr
        · exact hC n a g
        · exact hC n b g
    _ = ↑(8 * C) * eLpNorm (fun x ↦ (∑ i : Fin n, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
        push_cast
        ring

end OneDimProjections

/-! ### One-Dimensional Sharp Dyadic Littlewood–Paley Forward Inequality -/

section OneDimSharpDyadicLP

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The one-dimensional sharp dyadic interval indexed by $(k, \sigma) \in \mathbb{Z} \times
\mathrm{Bool}$: $(2^k, 2^{k+1}]$ when $\sigma = \mathrm{true}$, and $[-2^{k+1}, -2^k)$ when
$\sigma = \mathrm{false}$. These form a pairwise disjoint partition of $\mathbb{R} \setminus \{0\}$.
-/
def dyadicInterval1D (ι : ℤ × Bool) : Set ℝ :=
  if ι.2 then Ioc ((2 : ℝ) ^ ι.1) ((2 : ℝ) ^ (ι.1 + 1))
  else Ico (-((2 : ℝ) ^ (ι.1 + 1))) (-((2 : ℝ) ^ ι.1))

@[simp]
lemma dyadicInterval1D_true (k : ℤ) :
    dyadicInterval1D (k, true) = Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
  simp [dyadicInterval1D]

@[simp]
lemma dyadicInterval1D_false (k : ℤ) :
    dyadicInterval1D (k, false) = Ico (-((2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ k)) := by
  simp [dyadicInterval1D]

lemma measurableSet_dyadicInterval1D (ι : ℤ × Bool) : MeasurableSet (dyadicInterval1D ι) := by
  rcases ι with ⟨k, _ | _⟩
  · rw [dyadicInterval1D_false]; exact measurableSet_Ico
  · rw [dyadicInterval1D_true]; exact measurableSet_Ioc

lemma pairwiseDisjoint_dyadicInterval1D : Pairwise (Function.onFun Disjoint dyadicInterval1D) := by
  intro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rcases b₁, b₂ with ⟨_ | _, _ | _⟩
  · simp only [dyadicInterval1D_false, mem_Ico] at hx₁ hx₂
    have hk : k₁ ≠ k₂ := fun h ↦ hne (by simp [h])
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := zpow_le_zpow_right₀ one_le_two (by omega)
      linarith
    · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ := zpow_le_zpow_right₀ one_le_two (by omega)
      linarith
  · simp only [dyadicInterval1D_false, dyadicInterval1D_true, mem_Ico, mem_Ioc] at hx₁ hx₂
    have h1 : (0 : ℝ) < (2 : ℝ) ^ k₁ := zpow_pos two_pos _
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k₂ := zpow_pos two_pos _
    linarith
  · simp only [dyadicInterval1D_false, dyadicInterval1D_true, mem_Ico, mem_Ioc] at hx₁ hx₂
    have h1 : (0 : ℝ) < (2 : ℝ) ^ k₁ := zpow_pos two_pos _
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k₂ := zpow_pos two_pos _
    linarith
  · simp only [dyadicInterval1D_true, mem_Ioc] at hx₁ hx₂
    have hk : k₁ ≠ k₂ := fun h ↦ hne (by simp [h])
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := zpow_le_zpow_right₀ one_le_two (by omega)
      linarith
    · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ := zpow_le_zpow_right₀ one_le_two (by omega)
      linarith

lemma exists_unique_mem_dyadicInterval1D {x : ℝ} (hx : x ≠ 0) :
    ∃! ι : ℤ × Bool, x ∈ dyadicInterval1D ι := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow (neg_pos.2 hlt) one_lt_two
    have hmem : x ∈ dyadicInterval1D (k, false) := by
      rw [dyadicInterval1D_false, mem_Ico]
      exact ⟨by linarith, by linarith⟩
    refine ⟨(k, false), hmem, fun ι hι ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.1 (pairwiseDisjoint_dyadicInterval1D hne) hι hmem
  · obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow hgt one_lt_two
    have hmem : x ∈ dyadicInterval1D (k, true) := by
      rw [dyadicInterval1D_true, mem_Ioc]
      exact ⟨hk1, hk2⟩
    refine ⟨(k, true), hmem, fun ι hι ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.1 (pairwiseDisjoint_dyadicInterval1D hne) hι hmem

lemma mem_dyadicInterval1D_ne_zero {ι : ℤ × Bool} {x : ℝ} (hx : x ∈ dyadicInterval1D ι) :
    x ≠ 0 := by
  rcases ι with ⟨k, _ | _⟩
  · simp only [dyadicInterval1D_false, mem_Ico] at hx
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos _
    linarith
  · simp only [dyadicInterval1D_true, mem_Ioc] at hx
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos _
    linarith

variable (F) in
/-- One-dimensional sharp dyadic frequency projection $S_\iota$ onto `dyadicInterval1D ι`. -/
def sharpDyadic1D (ι : ℤ × Bool) :
    Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM F (indicatorSymbolLp (dyadicInterval1D ι)
    (measurableSet_dyadicInterval1D ι))

variable (F) in
lemma sharpDyadic1D_def (ι : ℤ × Bool) :
    sharpDyadic1D F ι =
      Lp.fourierMultiplierCLM F (indicatorSymbolLp (dyadicInterval1D ι)
        (measurableSet_dyadicInterval1D ι)) := by
  simp [sharpDyadic1D]

private lemma sharpDyadic1D_eq_intervalProj1D (ι : ℤ × Bool) :
    sharpDyadic1D F ι =
      if ι.2 then intervalProj1D F ((2 : ℝ) ^ ι.1) ((2 : ℝ) ^ (ι.1 + 1))
      else intervalProj1D F (-((2 : ℝ) ^ (ι.1 + 1))) (-((2 : ℝ) ^ ι.1)) := by
  rcases ι with ⟨k, _ | _⟩
  · simp only [sharpDyadic1D, intervalProj1D, Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply Lp.ext
    filter_upwards [coeFn_indicatorSymbolLp (dyadicInterval1D (k, false))
        (measurableSet_dyadicInterval1D (k, false)),
      coeFn_indicatorSymbolLp (Ioc (-((2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ k))) measurableSet_Ioc,
      Measure.ae_ne (volume : Measure ℝ) (-((2 : ℝ) ^ (k + 1))),
      Measure.ae_ne (volume : Measure ℝ) (-((2 : ℝ) ^ k))] with ξ h1 h2 hne1 hne2
    rw [h1, h2, dyadicInterval1D_false]
    have hiff : ξ ∈ Ico (-((2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ k)) ↔
        ξ ∈ Ioc (-((2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ k)) := by
      simp only [mem_Ico, mem_Ioc]
      constructor <;> rintro ⟨ha, hb⟩
      · exact ⟨lt_of_le_of_ne ha (Ne.symm hne1), hb.le⟩
      · exact ⟨ha.le, lt_of_le_of_ne hb hne2⟩
    by_cases h : ξ ∈ Ico (-((2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ k))
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.1 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.2 h)]
  · rfl

private lemma sharpDyadic1D_eq_comp_smooth (ι : ℤ × Bool) (f : Lp F 2 (volume : Measure ℝ)) :
    sharpDyadic1D F ι f =
      sharpDyadic1D F ι
        (Lp.fourierMultiplierCLM F ((homLPSymbol1D ι.1).toLp ∞ volume) f +
          Lp.fourierMultiplierCLM F ((homLPSymbol1D (ι.1 + 1)).toLp ∞ volume) f) := by
  rw [← add_apply, ← Lp.fourierMultiplierCLM_add, sharpDyadic1D,
    Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
  congr 2
  apply Lp.ext
  filter_upwards [coeFn_indicatorSymbolLp (dyadicInterval1D ι) (measurableSet_dyadicInterval1D ι),
    Lp.coeFn_lpSMul (r := ∞)
      (indicatorSymbolLp (dyadicInterval1D ι) (measurableSet_dyadicInterval1D ι))
      ((homLPSymbol1D ι.1).toLp ∞ volume + (homLPSymbol1D (ι.1 + 1)).toLp ∞ volume),
    Lp.coeFn_add ((homLPSymbol1D ι.1).toLp ∞ volume) ((homLPSymbol1D (ι.1 + 1)).toLp ∞ volume),
    (homLPSymbol1D ι.1).coeFn_toLp (p := ∞) ENNReal.top_ne_zero volume,
    (homLPSymbol1D (ι.1 + 1)).coeFn_toLp (p := ∞) ENNReal.top_ne_zero volume] with ξ h1 h2 h3 h4 h5
  rw [h1, h2, Pi.smul_apply', h1, h3, Pi.add_apply, h4, h5, homLPSymbol1D_apply,
    homLPSymbol1D_apply, smul_eq_mul]
  by_cases hmem : ξ ∈ dyadicInterval1D ι
  · rw [Set.indicator_of_mem hmem, one_mul]
    have habs : (2 : ℝ) ^ ι.1 ≤ |ξ| ∧ |ξ| ≤ (2 : ℝ) ^ (ι.1 + 1) := by
      rcases ι with ⟨k, _ | _⟩
      · simp only [dyadicInterval1D_false, mem_Ico] at hmem
        have hneg : ξ < 0 := hmem.2.trans (neg_lt_zero.2 (zpow_pos two_pos k))
        rw [abs_of_neg hneg]
        exact ⟨by linarith, by linarith⟩
      · simp only [dyadicInterval1D_true, mem_Ioc] at hmem
        have hpos : 0 < ξ := (zpow_pos two_pos k).trans hmem.1
        rw [abs_of_pos hpos]
        exact ⟨hmem.1.le, hmem.2⟩
    have hsum : stdBump1D.littlewoodPaley ι.1 ξ + stdBump1D.littlewoodPaley (ι.1 + 1) ξ = 1 := by
      have htel : stdBump1D.littlewoodPaley ι.1 ξ + stdBump1D.littlewoodPaley (ι.1 + 1) ξ =
          stdBump1D (((2 : ℝ) ^ (ι.1 + 1))⁻¹ • ξ) - stdBump1D (((2 : ℝ) ^ (ι.1 - 1))⁻¹ • ξ) := by
        simp only [ContDiffBump.littlewoodPaley_apply, add_sub_cancel_right]
        ring
      rw [htel]
      have h_in : stdBump1D (((2 : ℝ) ^ (ι.1 + 1))⁻¹ • ξ) = 1 := by
        apply stdBump1D.one_of_mem_closedBall
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_inv, abs_of_pos (zpow_pos two_pos _), stdBump1D_rIn]
        change ((2 : ℝ) ^ (ι.1 + 1))⁻¹ * |ξ| ≤ 1
        rw [inv_mul_le_iff₀ (zpow_pos two_pos _), mul_one]
        exact habs.2
      have h_out : stdBump1D (((2 : ℝ) ^ (ι.1 - 1))⁻¹ • ξ) = 0 := by
        apply stdBump1D.zero_of_le_dist
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_inv, abs_of_pos (zpow_pos two_pos _), stdBump1D_rOut]
        change (2 : ℝ) ≤ ((2 : ℝ) ^ (ι.1 - 1))⁻¹ * |ξ|
        rw [le_inv_mul_iff₀ (zpow_pos two_pos _)]
        have hpow : (2 : ℝ) ^ (ι.1 - 1) * 2 = (2 : ℝ) ^ ι.1 := by
          rw [zpow_sub_one₀ (two_ne_zero (α := ℝ)), mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
        linarith [habs.1]
      rw [h_in, h_out, sub_zero]
    rw [← Complex.ofReal_add, hsum, Complex.ofReal_one]
  · rw [Set.indicator_of_notMem hmem, zero_mul]

/-- **One-dimensional sharp dyadic Littlewood–Paley forward inequality** for any complex Hilbert
space $F$ and $1 < p < \infty$:
$\bigl\|\bigl(\sum_{\iota \in \mathbb{Z} \times \mathrm{Bool}} \|S_\iota f\|^2\bigr)^{1/2}\bigr\|_p
\le C \|f\|_p$. -/
theorem exists_eLpNorm_sharpDyadic1D_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure ℝ),
      eLpNorm (fun x ↦ (∑' ι : ℤ × Bool, ‖sharpDyadic1D F ι f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm f p volume := by
  obtain ⟨C_I, hC_I⟩ := exists_eLpNorm_vector_intervalProj1D_le (G := F) hp hp_top
  obtain ⟨C_LP, hC_LP⟩ := exists_eLpNorm_homLP1D_le (F := F) hp hp_top
  refine ⟨4 * C_I * C_LP, fun f ↦ ?_⟩
  let P : ℤ → Lp F 2 (volume : Measure ℝ) := fun k ↦
    Lp.fourierMultiplierCLM F ((homLPSymbol1D k).toLp ∞ volume) f
  let S : ℕ → ℝ → ℝ≥0∞ := fun N x ↦
    (∑ ι ∈ (Finset.Ioc (-(N : ℤ)) (N : ℤ)) ×ˢ (Finset.univ : Finset Bool),
      ‖sharpDyadic1D F ι f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hmeasS : ∀ N, AEMeasurable (S N) volume := fun N ↦
    (Finset.aemeasurable_fun_sum _ fun ι _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  have hmonoS : Monotone (fun N x ↦ S N x) := fun N₁ N₂ hN x ↦
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset
      (Finset.product_subset_product (Finset.Ioc_subset_Ioc (by omega) (by omega))
        Finset.Subset.rfl)) (by norm_num)
  have hsup : ∀ x, (∑' ι : ℤ × Bool, ‖sharpDyadic1D F ι f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) =
      ⨆ N : ℕ, S N x := fun x ↦ by
    rw [← ENNReal.iSup_rpow_of_pos (by norm_num)]
    congr 1
    rw [tsum_eq_iSup_sum]
    refine le_antisymm (iSup_le fun s ↦ ?_)
      (iSup_le fun N ↦ le_iSup (fun s : Finset (ℤ × Bool) ↦ ∑ ι ∈ s,
        ‖sharpDyadic1D F ι f x‖ₑ ^ 2)
        ((Finset.Ioc (-(N : ℤ)) (N : ℤ)) ×ˢ (Finset.univ : Finset Bool)))
    let M : ℕ := s.sup (fun ι ↦ ι.1.natAbs + 1)
    refine le_trans (Finset.sum_le_sum_of_subset ?_)
      (le_iSup (fun N : ℕ ↦ ∑ ι ∈ (Finset.Ioc (-(N : ℤ)) (N : ℤ)) ×ˢ Finset.univ,
        ‖sharpDyadic1D F ι f x‖ₑ ^ 2) M)
    intro ι hι
    have hle : ι.1.natAbs + 1 ≤ M := Finset.le_sup (f := fun ι : ℤ × Bool ↦ ι.1.natAbs + 1) hι
    rw [Finset.mem_product]
    refine ⟨Finset.mem_Ioc.2 (by omega), Finset.mem_univ _⟩
  simp_rw [hsup]
  rw [eLpNorm_iSup_eq_iSup_eLpNorm hmeasS (.of_forall fun x a b hab ↦ hmonoS hab x)]
  refine iSup_le fun N ↦ ?_
  let s : Finset (ℤ × Bool) := (Finset.Ioc (-(N : ℤ)) (N : ℤ)) ×ˢ Finset.univ
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let a : Fin s.card → ℝ := fun i ↦
    if (e i).val.2 then (2 : ℝ) ^ (e i).val.1 else -((2 : ℝ) ^ ((e i).val.1 + 1))
  let b : Fin s.card → ℝ := fun i ↦
    if (e i).val.2 then (2 : ℝ) ^ ((e i).val.1 + 1) else -((2 : ℝ) ^ (e i).val.1)
  have hab : ∀ i, a i ≤ b i := fun i ↦ by
    dsimp [a, b]
    split_ifs
    · exact zpow_le_zpow_right₀ one_le_two (by omega)
    · exact neg_le_neg (zpow_le_zpow_right₀ one_le_two (by omega))
  let g : Fin s.card → Lp F 2 (volume : Measure ℝ) := fun i ↦
    P (e i).val.1 + P ((e i).val.1 + 1)
  have hS_eq : S N = fun x ↦
      (∑ i : Fin s.card, ‖intervalProj1D F (a i) (b i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
    ext x
    simp only [S]
    congr 1
    rw [← Finset.sum_coe_sort s (fun ι ↦ ‖sharpDyadic1D F ι f x‖ₑ ^ 2),
      ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hproj : sharpDyadic1D F (e i).val f = intervalProj1D F (a i) (b i) (g i) := by
      rw [sharpDyadic1D_eq_comp_smooth (e i).val f, sharpDyadic1D_eq_intervalProj1D (e i).val]
      dsimp [a, b, g, P]
      cases (e i).val.2 <;> rfl
    rw [hproj]
  have hbound_g : ∀ᵐ x ∂(volume : Measure ℝ),
      (∑ i : Fin s.card, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ≤
        4 * (∑' k : ℤ, ‖P k x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
    have hadd : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i : Fin s.card,
        g i x = P (e i).val.1 x + P ((e i).val.1 + 1) x :=
      ae_all_iff.2 fun i ↦ Lp.coeFn_add _ _
    filter_upwards [hadd] with x hx
    have hsum : ∑ i : Fin s.card, ‖g i x‖ₑ ^ 2 ≤
        16 * ∑' k : ℤ, ‖P k x‖ₑ ^ 2 := by
      have hstep1 : ∑ i : Fin s.card, ‖g i x‖ₑ ^ 2 ≤
          4 * (∑ ι ∈ s, ‖P ι.1 x‖ₑ ^ 2 + ∑ ι ∈ s, ‖P (ι.1 + 1) x‖ₑ ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_coe_sort s,
          ← Equiv.sum_comp e]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hx i]
        calc ‖P (e i).val.1 x + P ((e i).val.1 + 1) x‖ₑ ^ 2
            ≤ (‖P (e i).val.1 x‖ₑ + ‖P ((e i).val.1 + 1) x‖ₑ) ^ 2 := by
              gcongr; exact eNorm_add_le _ _
          _ ≤ 4 * (‖P (e i).val.1 x‖ₑ ^ 2 + ‖P ((e i).val.1 + 1) x‖ₑ ^ 2) :=
              ennreal_add_sq_le_four_mul _ _
      have hterm1 : ∑ ι ∈ s, ‖P ι.1 x‖ₑ ^ 2 ≤ 2 * ∑' k : ℤ, ‖P k x‖ₑ ^ 2 := by
        have hrew : ∑ ι ∈ s, ‖P ι.1 x‖ₑ ^ 2 =
            2 * ∑ k ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ), ‖P k x‖ₑ ^ 2 := by
          rw [show s = (Finset.Ioc (-(N : ℤ)) (N : ℤ)) ×ˢ Finset.univ from rfl,
            Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
        rw [hrew]
        gcongr
        exact sum_le_tsum (α := ℝ≥0∞) _
      have hterm2 : ∑ ι ∈ s, ‖P (ι.1 + 1) x‖ₑ ^ 2 ≤ 2 * ∑' k : ℤ, ‖P k x‖ₑ ^ 2 := by
        have hrew : ∑ ι ∈ s, ‖P (ι.1 + 1) x‖ₑ ^ 2 =
            2 * ∑ k ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ), ‖P (k + 1) x‖ₑ ^ 2 := by
          rw [show s = (Finset.Ioc (-(N : ℤ)) (N : ℤ)) ×ˢ Finset.univ from rfl,
            Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
        rw [hrew]
        gcongr
        have hinj : Function.Injective (fun k : ℤ ↦ k + 1) := fun k₁ k₂ h ↦ by
          dsimp at h; omega
        rw [← Finset.sum_image (f := fun k : ℤ ↦ ‖P k x‖ₑ ^ 2) (fun k₁ _ k₂ _ h ↦ hinj h)]
        exact sum_le_tsum (α := ℝ≥0∞) _
      calc ∑ i : Fin s.card, ‖g i x‖ₑ ^ 2
          ≤ 4 * (2 * ∑' k : ℤ, ‖P k x‖ₑ ^ 2 + 2 * ∑' k : ℤ, ‖P k x‖ₑ ^ 2) :=
            hstep1.trans (by gcongr)
        _ = 16 * ∑' k : ℤ, ‖P k x‖ₑ ^ 2 := by ring
    have h16 : (16 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 4 := by
      rw [show (16 : ℝ≥0∞) = (4 : ℝ≥0∞) ^ (2 : ℝ) by norm_num,
        ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
    calc (∑ i : Fin s.card, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
        ≤ (16 * ∑' k : ℤ, ‖P k x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow hsum (by norm_num)
      _ = 4 * (∑' k : ℤ, ‖P k x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h16]
  have hmeas_g : AEStronglyMeasurable
      (fun x ↦ (∑ i : Fin s.card, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume :=
    ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  have hmeas_hom : AEStronglyMeasurable
      (fun x ↦ (∑' k : ℤ, ‖P k x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume :=
    ((AEMeasurable.tsum fun k ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  calc eLpNorm (S N) p volume
      ≤ C_I * eLpNorm (fun x ↦ (∑ i : Fin s.card, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
        rw [hS_eq]; exact hC_I s.card a b hab g
    _ ≤ C_I * eLpNorm (fun x ↦ (4 : ℝ≥0∞) * (∑' k : ℤ, ‖P k x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
        gcongr
        exact eLpNorm_mono_eNorm_ae hmeas_g (hbound_g.mono fun x hx ↦ by simpa using hx)
    _ = C_I * (4 * eLpNorm (fun x ↦ (∑' k : ℤ, ‖P k x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume) := by
        congr 1
        exact eLpNorm_const_mul_ennreal hmeas_hom
    _ ≤ C_I * (4 * (C_LP * eLpNorm f p volume)) := by gcongr; exact hC_LP f
    _ = ↑(4 * C_I * C_LP) * eLpNorm f p volume := by push_cast; ring

end OneDimSharpDyadicLP

end TauCeti.PDE
