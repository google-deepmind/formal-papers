module

public import PaperLib.Analysis.Fourier.Delsarte
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.Approximation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Positive-Definite Fourier Theory and the Delsarte Extremal Problem on `UnitAddTorus`

This module develops Fourier-positive-definite functions and Borel measures together with the
primal and dual Delsarte extremal problems on the compact additive torus
`UnitAddTorus ι = (ℝ / ℤ)^ι` (`[Fintype ι]`). All results are proved under standard Lean axioms.

1. **Fourier-positive-definite functions and measures**: predicates
   `PaperLib.UnitAddTorus.IsPosDefFourier` and `PaperLib.UnitAddTorus.IsPosDefMeasure`, cone
   closure, absolute Fourier summability and uniform Fourier inversion (via multidimensional Fejér
   convergence from
   `PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.Approximation`), evenness
   `f (-x) = f x`, discrete quadratic-form nonnegativity, and the Plancherel pairing bound
   `0 ≤ ∫ x, φ x ∂μ - (μ Set.univ).toReal * ∫ x, φ x`.
2. **Primal and dual Delsarte problems and weak duality**: admissible classes
   `PaperLib.UnitAddTorus.DelsartePrimalSet` and `PaperLib.UnitAddTorus.DelsarteDualSet`, optimal
   values `PaperLib.UnitAddTorus.delsarteConstant` and
   `PaperLib.UnitAddTorus.delsarteDualConstant`, discrete pair-difference measures
   `PaperLib.UnitAddTorus.delsarteMeasureOfFinset` on `Finset.IsDifferenceAvoiding` subsets
   (`PaperLib.Analysis.Fourier.Delsarte`), pairwise and supremum weak duality, and strictly
   positive primal witnesses on open neighborhoods of `0`.

## Main definitions

* `PaperLib.UnitAddTorus.IsPosDefFourier`, `PaperLib.UnitAddTorus.IsPosDefMeasure`: Fourier
  positive-definiteness predicates for functions and finite Borel measures on `UnitAddTorus ι`.
* `PaperLib.UnitAddTorus.delsarteMeasureOfFinset`: normalized pair-difference discrete measure on
  `UnitAddTorus ι`.
* `PaperLib.UnitAddTorus.DelsartePrimalSet`, `PaperLib.UnitAddTorus.delsarteConstant`: primal
  Delsarte admissible class and extremal constant.
* `PaperLib.UnitAddTorus.DelsarteDualSet`, `PaperLib.UnitAddTorus.delsarteDualConstant`: dual
  Delsarte admissible class and extremal constant.

## Main results

* `PaperLib.UnitAddTorus.IsPosDefFourier.summable_re_mFourierCoeff`,
  `PaperLib.UnitAddTorus.IsPosDefFourier.hasSum_mFourier`,
  `PaperLib.UnitAddTorus.integral_le_eval_zero`,
  `PaperLib.UnitAddTorus.isPosDefFourier_apply_neg`,
  `PaperLib.UnitAddTorus.IsPosDefFourier.sum_mul_mul_sub_nonneg`: summability, Fourier inversion,
  mean bound, evenness, and discrete quadratic-form nonnegativity.
* `PaperLib.UnitAddTorus.IsPosDefMeasure.hasSum_re_mFourierCoeff_mul`,
  `PaperLib.UnitAddTorus.IsPosDefMeasure.integral_nonneg_of_isPosDefFourier`,
  `PaperLib.UnitAddTorus.IsPosDefMeasure.sub_toReal_univ_mul_integral_nonneg`: Plancherel pairing
  identities and nonnegativity bounds.
* `PaperLib.UnitAddTorus.delsarte_weakDuality_pair`,
  `PaperLib.UnitAddTorus.delsarteConstant_mul_delsarteDualConstant_le_one`,
  `PaperLib.UnitAddTorus.exists_mem_delsartePrimalSet_integral_pos`,
  `PaperLib.UnitAddTorus.delsarteConstant_pos`,
  `PaperLib.UnitAddTorus.one_le_delsarteDualConstant`: weak duality and strictly positive primal
  witnesses on open neighborhoods of `0`.

## References

* H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Ann. of Math. 157 (2003),
  no. 2, 689–714. DOI: `10.4007/annals.2003.157.689`.
* H. Groemer, *Geometric Applications of Fourier Series and Spherical Harmonics*, Cambridge
  Univ. Press, 1996. DOI: `10.1017/cbo9780511530005`.
* R. J. Blattner, *Positive definite measures*, Proc. Amer. Math. Soc. 14 (1963), no. 3,
  423–428. DOI: `10.1090/s0002-9939-1963-0147580-9`.
* Frederik Broucke, Máté Matolcsi, Szilárd Gy. Révész, *On a question of Gowers related to
  Littlewood's conjecture*, arXiv:2607.27780 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal NNReal Topology

namespace PaperLib.UnitAddTorus

open _root_.UnitAddTorus

/-! ### 1. Positive-Definite Fourier Functions and Measures on `UnitAddTorus` -/

section PosDef

variable {ι : Type*} [Fintype ι]

private lemma mFourier_apply_neg (k : ι → ℤ) (x : UnitAddTorus ι) :
    mFourier k (-x) = mFourier (-k) x := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, AddCircle.fourier_apply, smul_neg,
      neg_smul]

private lemma mFourier_sub (k : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier k (x - y) = mFourier k x * mFourier (-k) y := by
  rw [sub_eq_add_neg, mFourier_apply_add, mFourier_apply_neg]

private lemma nonneg_of_hasSum {α : Type*} {g : α → ℝ} {s : ℝ} (hnn : ∀ a, 0 ≤ g a)
    (hg : HasSum g s) : 0 ≤ s :=
  ge_of_tendsto' hg fun _ ↦ Finset.sum_nonneg fun a _ ↦ hnn a

/-- A real-valued function `f : UnitAddTorus ι → ℝ` is **Fourier positive-definite** if every
Fourier coefficient `mFourierCoeff (f · : ℂ) k` has zero imaginary part and nonnegative real
part. -/
def IsPosDefFourier (f : UnitAddTorus ι → ℝ) : Prop :=
  ∀ k : ι → ℤ,
    (mFourierCoeff (fun x ↦ (f x : ℂ)) k).im = 0 ∧
      0 ≤ (mFourierCoeff (fun x ↦ (f x : ℂ)) k).re

/-- Definitional equality for `PaperLib.UnitAddTorus.IsPosDefFourier`. -/
theorem isPosDefFourier_def (f : UnitAddTorus ι → ℝ) :
    IsPosDefFourier f =
      (∀ k : ι → ℤ,
        (mFourierCoeff (fun x ↦ (f x : ℂ)) k).im = 0 ∧
          0 ≤ (mFourierCoeff (fun x ↦ (f x : ℂ)) k).re) := by
  rfl

/-- Characterization of `PaperLib.UnitAddTorus.IsPosDefFourier`. -/
@[grind =]
theorem isPosDefFourier_iff {f : UnitAddTorus ι → ℝ} :
    IsPosDefFourier f ↔
      ∀ k : ι → ℤ,
        (mFourierCoeff (fun x ↦ (f x : ℂ)) k).im = 0 ∧
          0 ≤ (mFourierCoeff (fun x ↦ (f x : ℂ)) k).re :=
  Iff.rfl

/-- Coercion of the real part of a Fourier coefficient recovers the full coefficient when
`IsPosDefFourier f` holds. -/
theorem IsPosDefFourier.ofReal_re_mFourierCoeff {f : UnitAddTorus ι → ℝ}
    (hf : IsPosDefFourier f) (k : ι → ℤ) :
    ((mFourierCoeff (fun x ↦ (f x : ℂ)) k).re : ℂ) = mFourierCoeff (fun x ↦ (f x : ℂ)) k :=
  Complex.ext rfl (hf k).1.symm

/-- The zero function is Fourier positive-definite. -/
theorem isPosDefFourier_zero : IsPosDefFourier (0 : UnitAddTorus ι → ℝ) := by
  intro k
  simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]

/-- Pointwise addition of integrable Fourier positive-definite functions preserves
`IsPosDefFourier`. -/
theorem IsPosDefFourier.add {f g : UnitAddTorus ι → ℝ} (hf_int : Integrable f)
    (hg_int : Integrable g) (hf : IsPosDefFourier f) (hg : IsPosDefFourier g) :
    IsPosDefFourier (f + g) := by
  intro k
  have h1 : Integrable (fun x : UnitAddTorus ι ↦ mFourier (-k) x • (f x : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp hf_int).bdd_mul
      (mFourier (-k)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (norm_mFourier_apply (-k) x).le)
  have h2 : Integrable (fun x : UnitAddTorus ι ↦ mFourier (-k) x • (g x : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp hg_int).bdd_mul
      (mFourier (-k)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (norm_mFourier_apply (-k) x).le)
  have hadd : mFourierCoeff (fun x ↦ ((f + g) x : ℂ)) k =
      mFourierCoeff (fun x ↦ (f x : ℂ)) k + mFourierCoeff (fun x ↦ (g x : ℂ)) k := by
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Pi.add_apply,
      Complex.ofReal_add, smul_add]
    exact integral_add h1 h2
  rw [hadd]
  exact ⟨by simp [(hf k).1, (hg k).1], add_nonneg (hf k).2 (hg k).2⟩

/-- Nonnegative scalar multiplication preserves `IsPosDefFourier`. -/
theorem IsPosDefFourier.smul {c : ℝ} (hc : 0 ≤ c) {f : UnitAddTorus ι → ℝ}
    (hf : IsPosDefFourier f) : IsPosDefFourier (c • f) := by
  intro k
  have hsmul : mFourierCoeff (fun x ↦ ((c • f) x : ℂ)) k =
      (c : ℂ) * mFourierCoeff (fun x ↦ (f x : ℂ)) k := by
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    ring
  rw [hsmul, ← hf.ofReal_re_mFourierCoeff k, ← Complex.ofReal_mul]
  exact ⟨Complex.ofReal_im _, mul_nonneg hc (hf k).2⟩

/-- Every nonnegative constant function on `UnitAddTorus ι` is Fourier positive-definite. -/
theorem isPosDefFourier_const {c : ℝ} (hc : 0 ≤ c) :
    IsPosDefFourier (fun _ : UnitAddTorus ι ↦ c) := by
  intro k
  have h1 : mFourierCoeff (fun _ : UnitAddTorus ι ↦ (c : ℂ)) k =
      (c : ℂ) * mFourierCoeff (mFourier (0 : ι → ℤ)) k := by
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, mFourier_zero,
      one_apply, smul_eq_mul, mul_one, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    ring
  rw [h1, TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_apply]
  split_ifs <;> simp [hc]

private def toComplexContinuousMap (f : C(UnitAddTorus ι, ℝ)) : C(UnitAddTorus ι, ℂ) :=
  ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ f

private lemma re_mFourierCoeff_zero_eq_integral (f : C(UnitAddTorus ι, ℝ)) :
    (mFourierCoeff (fun x ↦ (f x : ℂ)) 0).re = ∫ x : UnitAddTorus ι, f x := by
  have hint : Integrable f := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp only [neg_zero, mFourier_zero, one_apply, one_smul]
  have hcomm := Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint)
  simpa using hcomm.symm

/-- Finite partial sums of real Fourier coefficients of a continuous `IsPosDefFourier` function are
bounded above by `f 0`. -/
theorem IsPosDefFourier.sum_re_mFourierCoeff_le_eval_zero {f : C(UnitAddTorus ι, ℝ)}
    (hf : IsPosDefFourier f) (F : Finset (ι → ℤ)) :
    ∑ k ∈ F, (mFourierCoeff (fun x ↦ (f x : ℂ)) k).re ≤ f 0 := by
  classical
  let a : (ι → ℤ) → ℝ := fun k ↦ (mFourierCoeff (fun x ↦ (f x : ℂ)) k).re
  let M : ℕ := F.sup fun k ↦ Finset.univ.sup fun i : ι ↦ (k i).natAbs
  let fC : C(UnitAddTorus ι, ℂ) := toComplexContinuousMap f
  have hint : Integrable (fC : UnitAddTorus ι → ℂ) :=
    fC.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpi : Tendsto (fun N : ℕ ↦ fun _ : ι ↦ N) atTop (Filter.pi fun _ ↦ atTop) :=
    tendsto_pi.mpr fun _ ↦ tendsto_id
  have hsub : ∀ᶠ N : ℕ in atTop,
      ∑ k ∈ F, mBartlettWeight (fun _ ↦ N) k * a k ≤ (mFejerConv (fun _ ↦ N) fC 0).re := by
    filter_upwards [Filter.Ici_mem_atTop M] with N hN
    rw [Set.mem_Ici] at hN
    let B := Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(N : ℤ)) N
    have hFB : F ⊆ B := by
      intro k hk
      rw [Fintype.mem_piFinset]
      intro i
      have h1 : Finset.univ.sup (fun j : ι ↦ (k j).natAbs) ≤ M :=
        Finset.le_sup (f := fun m : ι → ℤ ↦ Finset.univ.sup fun j : ι ↦ (m j).natAbs) hk
      have h2 : (k i).natAbs ≤ Finset.univ.sup (fun j : ι ↦ (k j).natAbs) :=
        Finset.le_sup (f := fun j : ι ↦ (k j).natAbs) (Finset.mem_univ i)
      rw [Finset.mem_Icc]
      omega
    have hfejer0 : (mFejerConv (fun _ ↦ N) fC 0).re =
        ∑ k ∈ B, mBartlettWeight (fun _ ↦ N) k * a k := by
      rw [mFejerConv_eq_sum_mBartlettWeight_mFourierCoeff hint (fun _ ↦ N) 0, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hm0 : mFourier k (0 : UnitAddTorus ι) = 1 := by simp [mFourier]
      change ((mBartlettWeight (fun _ ↦ N) k : ℂ) * mFourierCoeff (fun x ↦ (f x : ℂ)) k *
        mFourier k 0).re = _
      rw [hm0, mul_one, ← hf.ofReal_re_mFourierCoeff k, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hfejer0]
    exact Finset.sum_le_sum_of_subset_of_nonneg hFB fun k _ _ ↦
      mul_nonneg (mBartlettWeight_nonneg _ k) (hf k).2
  have hlhs : Tendsto (fun N : ℕ ↦ ∑ k ∈ F, mBartlettWeight (fun _ ↦ N) k * a k)
      atTop (𝓝 (∑ k ∈ F, a k)) := by
    simpa using tendsto_finsetSum F fun k _ ↦
      ((tendsto_mBartlettWeight k).comp hpi).mul_const (a k)
  have hrhs : Tendsto (fun N : ℕ ↦ (mFejerConv (fun _ ↦ N) fC 0).re) atTop (𝓝 (f 0)) :=
    (Complex.continuous_re.tendsto (fC 0)).comp
      (((tendstoUniformly_mFejerConv fC).tendsto_at 0).comp hpi)
  exact le_of_tendsto_of_tendsto hlhs hrhs hsub

/-- For continuous `f` satisfying `IsPosDefFourier f`, the real Fourier coefficients are
summable. -/
theorem IsPosDefFourier.summable_re_mFourierCoeff {f : C(UnitAddTorus ι, ℝ)}
    (hf : IsPosDefFourier f) :
    Summable fun k : ι → ℤ ↦ (mFourierCoeff (fun x ↦ (f x : ℂ)) k).re :=
  summable_of_sum_le (fun k ↦ (hf k).2) hf.sum_re_mFourierCoeff_le_eval_zero

/-- For continuous `f` satisfying `IsPosDefFourier f`, the complex Fourier coefficients are
summable. -/
theorem IsPosDefFourier.summable_mFourierCoeff {f : C(UnitAddTorus ι, ℝ)}
    (hf : IsPosDefFourier f) :
    Summable (mFourierCoeff fun x : UnitAddTorus ι ↦ (f x : ℂ)) := by
  have h := Complex.ofRealCLM.summable hf.summable_re_mFourierCoeff
  exact h.congr fun k ↦ hf.ofReal_re_mFourierCoeff k

/-- Pointwise absolutely convergent Fourier inversion for continuous `IsPosDefFourier` functions. -/
theorem IsPosDefFourier.hasSum_mFourier {f : C(UnitAddTorus ι, ℝ)} (hf : IsPosDefFourier f)
    (x : UnitAddTorus ι) :
    HasSum (fun k : ι → ℤ ↦ mFourierCoeff (fun y ↦ (f y : ℂ)) k * mFourier k x) (f x : ℂ) :=
  hasSum_mFourier_series_apply_of_summable (f := toComplexContinuousMap f)
    hf.summable_mFourierCoeff x

/-- Uniformly convergent Fourier series in `C(UnitAddTorus ι, ℂ)` for continuous `IsPosDefFourier`
functions. -/
theorem IsPosDefFourier.hasSum_mFourier_continuousMap {f : C(UnitAddTorus ι, ℝ)}
    (hf : IsPosDefFourier f) :
    HasSum (fun k : ι → ℤ ↦ mFourierCoeff (fun y ↦ (f y : ℂ)) k • mFourier k)
      (ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ f) :=
  hasSum_mFourier_series_of_summable (f := toComplexContinuousMap f) hf.summable_mFourierCoeff

/-- At the origin, the Fourier coefficients of a continuous `IsPosDefFourier` function sum to
`f 0`. -/
theorem IsPosDefFourier.hasSum_re_mFourierCoeff {f : C(UnitAddTorus ι, ℝ)}
    (hf : IsPosDefFourier f) :
    HasSum (fun k : ι → ℤ ↦ (mFourierCoeff (fun x ↦ (f x : ℂ)) k).re) (f 0) := by
  have h0 := Complex.reCLM.hasSum (hf.hasSum_mFourier 0)
  have hm0 (k : ι → ℤ) : mFourier k (0 : UnitAddTorus ι) = 1 := by simp [mFourier]
  simpa [hm0] using h0

/-- Total sum identity `∑' k, (mFourierCoeff f k).re = f 0` for continuous `IsPosDefFourier`
functions. -/
theorem IsPosDefFourier.tsum_re_mFourierCoeff {f : C(UnitAddTorus ι, ℝ)}
    (hf : IsPosDefFourier f) :
    ∑' k : ι → ℤ, (mFourierCoeff (fun x ↦ (f x : ℂ)) k).re = f 0 :=
  hf.hasSum_re_mFourierCoeff.tsum_eq

/-- For continuous `f : C(UnitAddTorus ι, ℝ)` with `IsPosDefFourier f`, `∫ x, f x ≤ f 0`. -/
theorem integral_le_eval_zero {f : C(UnitAddTorus ι, ℝ)} (hf : IsPosDefFourier f) :
    ∫ x : UnitAddTorus ι, f x ≤ f 0 := by
  rw [← re_mFourierCoeff_zero_eq_integral]
  simpa using hf.sum_re_mFourierCoeff_le_eval_zero {0}

/-- Every continuous Fourier positive-definite function on `UnitAddTorus ι` is even:
`f (-x) = f x`. -/
theorem isPosDefFourier_apply_neg {f : C(UnitAddTorus ι, ℝ)} (hf : IsPosDefFourier f)
    (x : UnitAddTorus ι) : f (-x) = f x := by
  have h1 := Complex.conjCLE.toContinuousLinearMap.hasSum (hf.hasSum_mFourier x)
  have h2 := hf.hasSum_mFourier (-x)
  have hterm (k : ι → ℤ) :
      mFourierCoeff (fun y ↦ (f y : ℂ)) k * mFourier k (-x) =
        (Complex.conjCLE.toContinuousLinearMap ∘
          fun k : ι → ℤ ↦ mFourierCoeff (fun y ↦ (f y : ℂ)) k * mFourier k x) k := by
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul]
    rw [← hf.ofReal_re_mFourierCoeff k, Complex.conj_ofReal, ← mFourier_neg, mFourier_apply_neg]
  have h1' : HasSum (fun k : ι → ℤ ↦ mFourierCoeff (fun y ↦ (f y : ℂ)) k * mFourier k (-x))
      (f x : ℂ) := by
    simpa [Complex.conjCLE_apply] using h1.congr_fun hterm
  exact Complex.ofReal_injective (h2.unique h1')

/-- Discrete quadratic-form nonnegativity for continuous `IsPosDefFourier` functions:
`0 ≤ ∑ x ∈ Z, ∑ y ∈ Z, c x * c y * f (x - y)`. -/
theorem IsPosDefFourier.sum_mul_mul_sub_nonneg {f : C(UnitAddTorus ι, ℝ)} (hf : IsPosDefFourier f)
    (Z : Finset (UnitAddTorus ι)) (c : UnitAddTorus ι → ℝ) :
    0 ≤ ∑ x ∈ Z, ∑ y ∈ Z, c x * c y * f (x - y) := by
  let a : (ι → ℤ) → ℝ := fun k ↦ (mFourierCoeff (fun w ↦ (f w : ℂ)) k).re
  have hpair (x y : UnitAddTorus ι) :
      HasSum (fun k : ι → ℤ ↦ ((c x * c y : ℝ) : ℂ) * ((a k : ℂ) * mFourier k (x - y)))
        ((c x * c y * f (x - y) : ℝ) : ℂ) := by
    have h := (hf.hasSum_mFourier (x - y)).mul_left ((c x * c y : ℝ) : ℂ)
    have hcongr (k : ι → ℤ) :
        ((c x * c y : ℝ) : ℂ) * ((a k : ℂ) * mFourier k (x - y)) =
          ((c x * c y : ℝ) : ℂ) * (mFourierCoeff (fun w ↦ (f w : ℂ)) k * mFourier k (x - y)) := by
      rw [hf.ofReal_re_mFourierCoeff k]
    simpa [Complex.ofReal_mul, mul_assoc] using h.congr_fun hcongr
  have hsum :
      HasSum (fun k : ι → ℤ ↦
          ∑ x ∈ Z, ∑ y ∈ Z, ((c x * c y : ℝ) : ℂ) * ((a k : ℂ) * mFourier k (x - y)))
        (∑ x ∈ Z, ∑ y ∈ Z, ((c x * c y * f (x - y) : ℝ) : ℂ)) :=
    hasSum_sum fun x _ ↦ hasSum_sum fun y _ ↦ hpair x y
  have hfact (k : ι → ℤ) :
      (∑ x ∈ Z, ∑ y ∈ Z, ((c x * c y : ℝ) : ℂ) * ((a k : ℂ) * mFourier k (x - y))) =
        ((a k * Complex.normSq (∑ x ∈ Z, (c x : ℂ) * mFourier k x) : ℝ) : ℂ) := by
    let S : ℂ := ∑ x ∈ Z, (c x : ℂ) * mFourier k x
    have hconj : conj S = ∑ y ∈ Z, (c y : ℂ) * mFourier (-k) y := by
      simp only [S, map_sum, map_mul, Complex.conj_ofReal]
      exact Finset.sum_congr rfl fun y _ ↦
        congrArg ((c y : ℂ) * ·) (mFourier_neg (n := k) (x := y)).symm
    have hLHS :
        (∑ x ∈ Z, ∑ y ∈ Z, ((c x * c y : ℝ) : ℂ) * ((a k : ℂ) * mFourier k (x - y))) =
          (a k : ℂ) * (S * conj S) := by
      rw [hconj, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mFourier_sub, Complex.ofReal_mul]
      ring
    rw [hLHS, Complex.mul_conj, Complex.ofReal_mul]
  simp_rw [hfact] at hsum
  have hre := Complex.reCLM.hasSum hsum
  simp only [Complex.reCLM_apply, Complex.ofReal_re, map_sum] at hre
  exact nonneg_of_hasSum (fun k ↦ mul_nonneg (hf k).2 (Complex.normSq_nonneg _)) hre

/-- A finite Borel measure `μ` on `UnitAddTorus ι` is **Fourier positive-definite** if
`IsFiniteMeasure μ` and every Fourier–Stieltjes coefficient `∫ x, mFourier (-k) x ∂μ` has zero
imaginary part and nonnegative real part. -/
def IsPosDefMeasure (μ : Measure (UnitAddTorus ι)) : Prop :=
  IsFiniteMeasure μ ∧
    ∀ k : ι → ℤ, (∫ x, mFourier (-k) x ∂μ).im = 0 ∧ 0 ≤ (∫ x, mFourier (-k) x ∂μ).re

/-- Definitional equality for `PaperLib.UnitAddTorus.IsPosDefMeasure`. -/
theorem isPosDefMeasure_def (μ : Measure (UnitAddTorus ι)) :
    IsPosDefMeasure μ =
      (IsFiniteMeasure μ ∧
        ∀ k : ι → ℤ, (∫ x, mFourier (-k) x ∂μ).im = 0 ∧ 0 ≤ (∫ x, mFourier (-k) x ∂μ).re) := by
  rfl

/-- Characterization of `PaperLib.UnitAddTorus.IsPosDefMeasure`. -/
@[grind =]
theorem isPosDefMeasure_iff {μ : Measure (UnitAddTorus ι)} :
    IsPosDefMeasure μ ↔
      IsFiniteMeasure μ ∧
        ∀ k : ι → ℤ, (∫ x, mFourier (-k) x ∂μ).im = 0 ∧ 0 ≤ (∫ x, mFourier (-k) x ∂μ).re :=
  Iff.rfl

/-- Coercion of the real part of a Fourier–Stieltjes integral recovers the full integral when
`IsPosDefMeasure μ` holds. -/
theorem IsPosDefMeasure.ofReal_re_integral_mFourier {μ : Measure (UnitAddTorus ι)}
    (hμ : IsPosDefMeasure μ) (k : ι → ℤ) :
    ((∫ x, mFourier k x ∂μ).re : ℂ) = ∫ x, mFourier k x ∂μ := by
  have hk := hμ.2 (-k)
  rw [neg_neg] at hk
  exact Complex.ext rfl hk.1.symm

/-- Addition of finite Fourier positive-definite measures preserves `IsPosDefMeasure`. -/
theorem IsPosDefMeasure.add {μ ν : Measure (UnitAddTorus ι)}
    (hμ : IsPosDefMeasure μ) (hν : IsPosDefMeasure ν) :
    IsPosDefMeasure (μ + ν) := by
  have : IsFiniteMeasure μ := hμ.1
  have : IsFiniteMeasure ν := hν.1
  refine ⟨inferInstance, fun k ↦ ?_⟩
  have hm : Integrable (mFourier (-k)) (μ + ν) :=
    (mFourier (-k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_add_measure hm.left_of_add_measure hm.right_of_add_measure]
  exact ⟨by simp [(hμ.2 k).1, (hν.2 k).1], add_nonneg (hμ.2 k).2 (hν.2 k).2⟩

/-- Scalar multiplication by `c : ℝ≥0` preserves `IsPosDefMeasure`. -/
theorem IsPosDefMeasure.smul (c : ℝ≥0) {μ : Measure (UnitAddTorus ι)}
    (hμ : IsPosDefMeasure μ) : IsPosDefMeasure (c • μ) := by
  have : IsFiniteMeasure μ := hμ.1
  refine ⟨inferInstance, fun k ↦ ?_⟩
  change (∫ x, mFourier (-k) x ∂((c : ℝ≥0∞) • μ)).im = 0 ∧
    0 ≤ (∫ x, mFourier (-k) x ∂((c : ℝ≥0∞) • μ)).re
  rw [integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul,
    ← hμ.ofReal_re_integral_mFourier (-k), ← Complex.ofReal_mul]
  exact ⟨Complex.ofReal_im _, mul_nonneg c.coe_nonneg (hμ.2 k).2⟩

/-- Pushforward under negation `Neg.neg` preserves `IsPosDefMeasure`. -/
theorem IsPosDefMeasure.map_neg {μ : Measure (UnitAddTorus ι)}
    (hμ : IsPosDefMeasure μ) :
    IsPosDefMeasure (μ.map Neg.neg) := by
  have : IsFiniteMeasure μ := hμ.1
  refine ⟨inferInstance, fun k ↦ ?_⟩
  rw [integral_map measurable_neg.aemeasurable (mFourier (-k)).continuous.aestronglyMeasurable]
  simp_rw [mFourier_apply_neg, neg_neg]
  simpa using hμ.2 (-k)

/-- Plancherel series identity pairing an `IsPosDefMeasure` with a continuous
`IsPosDefFourier` function. -/
theorem IsPosDefMeasure.hasSum_re_mFourierCoeff_mul {μ : Measure (UnitAddTorus ι)}
    (hμ : IsPosDefMeasure μ) {φ : C(UnitAddTorus ι, ℝ)}
    (hφ : IsPosDefFourier φ) :
    HasSum (fun k : ι → ℤ ↦
        (mFourierCoeff (fun x ↦ (φ x : ℂ)) k).re * (∫ x, mFourier k x ∂μ).re)
      (∫ x, φ x ∂μ) := by
  have : IsFiniteMeasure μ := hμ.1
  let L₀ : C(UnitAddTorus ι, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g ↦ ∫ x, g x ∂μ
      map_add' := fun f g ↦ integral_add
        (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c f ↦ integral_const_mul c f }
  let L : C(UnitAddTorus ι, ℂ) →L[ℂ] ℂ :=
    L₀.mkContinuous (μ.real Set.univ) fun g ↦ by
      calc
        ‖∫ x, g x ∂μ‖ ≤ ∫ x, ‖g x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖g‖ ∂μ := integral_mono
            (g.continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
            (integrable_const ‖g‖) fun x ↦ g.norm_coe_le_norm x
        _ = μ.real Set.univ * ‖g‖ := by simp [measureReal_def]
  have hL := L.hasSum hφ.hasSum_mFourier_continuousMap
  have hterm (k : ι → ℤ) :
      (((mFourierCoeff (fun y ↦ (φ y : ℂ)) k).re * (∫ x, mFourier k x ∂μ).re : ℝ) : ℂ) =
        (L ∘ fun k : ι → ℤ ↦ mFourierCoeff (fun y ↦ (φ y : ℂ)) k • mFourier k) k := by
    change _ = ∫ x, mFourierCoeff (fun y ↦ (φ y : ℂ)) k * mFourier k x ∂μ
    rw [integral_const_mul, Complex.ofReal_mul, hφ.ofReal_re_mFourierCoeff k,
      hμ.ofReal_re_integral_mFourier k]
  have hL' : HasSum (fun k : ι → ℤ ↦
      (((mFourierCoeff (fun y ↦ (φ y : ℂ)) k).re * (∫ x, mFourier k x ∂μ).re : ℝ) : ℂ))
      (L (ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ φ)) :=
    hL.congr_fun hterm
  have hre := Complex.reCLM.hasSum hL'
  have hrhs : (L (ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ φ)).re =
      ∫ x, φ x ∂μ := by
    change (∫ x, (φ x : ℂ) ∂μ).re = ∫ x, φ x ∂μ
    have hint : Integrable φ μ :=
      φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    simpa using (Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint)).symm
  simpa [hrhs] using hre

/-- Pairing nonnegativity: if `μ` satisfies `IsPosDefMeasure μ` and `φ : C(UnitAddTorus ι, ℝ)`
satisfies `IsPosDefFourier φ`, then `0 ≤ ∫ x, φ x ∂μ`. -/
theorem IsPosDefMeasure.integral_nonneg_of_isPosDefFourier {μ : Measure (UnitAddTorus ι)}
    (hμ : IsPosDefMeasure μ) {φ : C(UnitAddTorus ι, ℝ)}
    (hφ : IsPosDefFourier φ) : 0 ≤ ∫ x, φ x ∂μ :=
  nonneg_of_hasSum (fun k ↦ mul_nonneg (hφ k).2 (by simpa using (hμ.2 (-k)).2))
    (hμ.hasSum_re_mFourierCoeff_mul hφ)

/-- Mean-subtracted pairing bound: if `μ` satisfies `IsPosDefMeasure μ` and
`φ : C(UnitAddTorus ι, ℝ)` satisfies `IsPosDefFourier φ`, then
`0 ≤ ∫ x, φ x ∂μ - (μ Set.univ).toReal * ∫ x, φ x`. -/
theorem IsPosDefMeasure.sub_toReal_univ_mul_integral_nonneg {μ : Measure (UnitAddTorus ι)}
    (hμ : IsPosDefMeasure μ) {φ : C(UnitAddTorus ι, ℝ)}
    (hφ : IsPosDefFourier φ) :
    0 ≤ ∫ x, φ x ∂μ - (μ Set.univ).toReal * ∫ x, φ x := by
  have : IsFiniteMeasure μ := hμ.1
  have hsum := hμ.hasSum_re_mFourierCoeff_mul hφ
  have hle := sum_le_hasSum ({0} : Finset (ι → ℤ))
    (fun k _ ↦ mul_nonneg (hφ k).2 (by simpa using (hμ.2 (-k)).2)) hsum
  simp only [Finset.sum_singleton, re_mFourierCoeff_zero_eq_integral, mFourier_zero,
    one_apply, integral_const, measureReal_def, Complex.real_smul, mul_one,
    Complex.ofReal_re] at hle
  linarith

end PosDef

/-! ### 2. Primal and Dual Delsarte Classes, Packing Bound, and Weak Duality -/

section DiscretePacking

variable {ι : Type*}

private lemma measure_finsetSum_apply {α β : Type*} [MeasurableSpace α] (s : Finset β)
    (μ : β → Measure α) (A : Set α) :
    (∑ b ∈ s, μ b) A = ∑ b ∈ s, μ b A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert b s hb ih => simp [Finset.sum_insert hb, ih]

/-- The canonical normalized pair-difference discrete measure
`|Z|⁻¹ • ∑ x ∈ Z, ∑ y ∈ Z, Measure.dirac (x - y)` associated to a finite subset
`Z : Finset (UnitAddTorus ι)`. -/
def delsarteMeasureOfFinset (Z : Finset (UnitAddTorus ι)) : Measure (UnitAddTorus ι) :=
  (Z.card : ℝ≥0∞)⁻¹ • ∑ x ∈ Z, ∑ y ∈ Z, Measure.dirac (x - y)

/-- Definitional equality for `PaperLib.UnitAddTorus.delsarteMeasureOfFinset`. -/
theorem delsarteMeasureOfFinset_def (Z : Finset (UnitAddTorus ι)) :
    delsarteMeasureOfFinset Z =
      (Z.card : ℝ≥0∞)⁻¹ • ∑ x ∈ Z, ∑ y ∈ Z, Measure.dirac (x - y) := by
  rfl

/-- Evaluation of `PaperLib.UnitAddTorus.delsarteMeasureOfFinset` on any set `s`. -/
theorem delsarteMeasureOfFinset_apply (Z : Finset (UnitAddTorus ι)) (s : Set (UnitAddTorus ι)) :
    delsarteMeasureOfFinset Z s =
      (Z.card : ℝ≥0∞)⁻¹ * ∑ x ∈ Z, ∑ y ∈ Z, Measure.dirac (x - y) s := by
  simp only [delsarteMeasureOfFinset, smul_apply, smul_eq_mul, measure_finsetSum_apply]

/-- `delsarteMeasureOfFinset Z` is always a finite measure. -/
instance instIsFiniteMeasureDelsarteMeasureOfFinset (Z : Finset (UnitAddTorus ι)) :
    IsFiniteMeasure (delsarteMeasureOfFinset Z) := by
  constructor
  rw [delsarteMeasureOfFinset_apply Z Set.univ]
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · simp
  · have hne0 : (Z.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hZ.card_pos.ne'
    have hnetop : (Z.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top Z.card
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, nsmul_eq_mul, mul_one, ← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop,
      one_mul]
    exact ENNReal.natCast_lt_top Z.card

/-- Total mass of `delsarteMeasureOfFinset Z` for nonempty `Z`. -/
theorem delsarteMeasureOfFinset_univ {Z : Finset (UnitAddTorus ι)} (hZ : Z.Nonempty) :
    delsarteMeasureOfFinset Z Set.univ = Z.card := by
  have hne0 : (Z.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hZ.card_pos.ne'
  have hnetop : (Z.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top Z.card
  rw [delsarteMeasureOfFinset_apply Z Set.univ]
  simp [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop]

/-- Real total mass `(delsarteMeasureOfFinset Z Set.univ).toReal = Z.card` for nonempty `Z`. -/
theorem toReal_delsarteMeasureOfFinset_univ {Z : Finset (UnitAddTorus ι)} (hZ : Z.Nonempty) :
    (delsarteMeasureOfFinset Z Set.univ).toReal = Z.card := by
  rw [delsarteMeasureOfFinset_univ hZ, ENNReal.toReal_natCast]

end DiscretePacking

section Delsarte

variable {ι : Type*} [Fintype ι]

/-- The **primal Delsarte admissible set** `DelsartePrimalSet Ω` on `UnitAddTorus ι`: continuous
functions `φ : C(UnitAddTorus ι, ℝ)` that are nonpositive outside `Ω`, normalized by `φ 0 = 1`, and
Fourier positive-definite. -/
def DelsartePrimalSet (Ω : Set (UnitAddTorus ι)) : Set C(UnitAddTorus ι, ℝ) :=
  { φ : C(UnitAddTorus ι, ℝ) | (∀ x ∉ Ω, φ x ≤ 0) ∧ φ 0 = 1 ∧ IsPosDefFourier φ }

/-- Definitional equality for `PaperLib.UnitAddTorus.DelsartePrimalSet`. -/
theorem delsartePrimalSet_def (Ω : Set (UnitAddTorus ι)) :
    DelsartePrimalSet Ω =
      { φ : C(UnitAddTorus ι, ℝ) | (∀ x ∉ Ω, φ x ≤ 0) ∧ φ 0 = 1 ∧ IsPosDefFourier φ } := by
  rfl

/-- Membership characterization for `PaperLib.UnitAddTorus.DelsartePrimalSet`. -/
@[grind =]
theorem mem_delsartePrimalSet_iff {Ω : Set (UnitAddTorus ι)} {φ : C(UnitAddTorus ι, ℝ)} :
    φ ∈ DelsartePrimalSet Ω ↔ (∀ x ∉ Ω, φ x ≤ 0) ∧ φ 0 = 1 ∧ IsPosDefFourier φ :=
  Iff.rfl

/-- The **primal Delsarte constant**
`delsarteConstant Ω = sup { ∫ φ : φ ∈ DelsartePrimalSet Ω }`. -/
def delsarteConstant (Ω : Set (UnitAddTorus ι)) : ℝ :=
  sSup ((fun φ : C(UnitAddTorus ι, ℝ) ↦ ∫ x, (φ x : ℝ)) '' DelsartePrimalSet Ω)

/-- Definitional equality for `PaperLib.UnitAddTorus.delsarteConstant`. -/
theorem delsarteConstant_def (Ω : Set (UnitAddTorus ι)) :
    delsarteConstant Ω =
      sSup ((fun φ : C(UnitAddTorus ι, ℝ) ↦ ∫ x, (φ x : ℝ)) '' DelsartePrimalSet Ω) := by
  rfl

/-- The primal objective values on `DelsartePrimalSet Ω` are always bounded above by `1`. -/
theorem bddAbove_image_delsartePrimalSet (Ω : Set (UnitAddTorus ι)) :
    BddAbove ((fun φ : C(UnitAddTorus ι, ℝ) ↦ ∫ x, (φ x : ℝ)) '' DelsartePrimalSet Ω) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨φ, ⟨-, hφ0, hφpd⟩, rfl⟩
  exact (integral_le_eval_zero hφpd).trans_eq hφ0

/-- Every primal admissible function `φ ∈ DelsartePrimalSet Ω` satisfies
`∫ x, φ x ≤ delsarteConstant Ω`. -/
theorem integral_le_delsarteConstant {Ω : Set (UnitAddTorus ι)} {φ : C(UnitAddTorus ι, ℝ)}
    (hφ : φ ∈ DelsartePrimalSet Ω) :
    ∫ x, φ x ≤ delsarteConstant Ω :=
  le_csSup (bddAbove_image_delsartePrimalSet Ω) ⟨φ, hφ, rfl⟩

/-- `PaperLib.UnitAddTorus.delsarteConstant Ω` is always nonnegative. -/
theorem delsarteConstant_nonneg (Ω : Set (UnitAddTorus ι)) :
    0 ≤ delsarteConstant Ω := by
  rw [delsarteConstant_def]
  rcases Set.eq_empty_or_nonempty (DelsartePrimalSet Ω) with hemp | ⟨φ, hφ⟩
  · simp [hemp]
  · have h0 : 0 ≤ ∫ x, φ x := by
      rw [← re_mFourierCoeff_zero_eq_integral]
      exact (hφ.2.2 0).2
    exact h0.trans (le_csSup (bddAbove_image_delsartePrimalSet Ω) ⟨φ, hφ, rfl⟩)

/-- `PaperLib.UnitAddTorus.delsarteConstant Ω` is always bounded above by `1`. -/
theorem delsarteConstant_le_one (Ω : Set (UnitAddTorus ι)) :
    delsarteConstant Ω ≤ 1 := by
  rw [delsarteConstant_def]
  rcases Set.eq_empty_or_nonempty (DelsartePrimalSet Ω) with hemp | hne
  · simp [hemp]
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨φ, ⟨-, hφ0, hφpd⟩, rfl⟩
    exact (integral_le_eval_zero hφpd).trans_eq hφ0

/-- The **dual Delsarte admissible set** `DelsarteDualSet Ω` on `UnitAddTorus ι`: finite Borel
measures `ν` vanishing on `Ω \ {0}`, normalized by `ν {0} = 1`, and satisfying
`IsPosDefMeasure ν`. -/
def DelsarteDualSet (Ω : Set (UnitAddTorus ι)) : Set (Measure (UnitAddTorus ι)) :=
  { ν | IsFiniteMeasure ν ∧ ν (Ω \ {0}) = 0 ∧ ν {0} = 1 ∧ IsPosDefMeasure ν }

/-- Definitional equality for `PaperLib.UnitAddTorus.DelsarteDualSet`. -/
theorem delsarteDualSet_def (Ω : Set (UnitAddTorus ι)) :
    DelsarteDualSet Ω =
      { ν | IsFiniteMeasure ν ∧ ν (Ω \ {0}) = 0 ∧ ν {0} = 1 ∧ IsPosDefMeasure ν } := by
  rfl

/-- Membership characterization for `PaperLib.UnitAddTorus.DelsarteDualSet`. -/
@[grind =]
theorem mem_delsarteDualSet_iff {Ω : Set (UnitAddTorus ι)} {ν : Measure (UnitAddTorus ι)} :
    ν ∈ DelsarteDualSet Ω ↔
      IsFiniteMeasure ν ∧ ν (Ω \ {0}) = 0 ∧ ν {0} = 1 ∧ IsPosDefMeasure ν :=
  Iff.rfl

/-- The Dirac mass at `0` belongs to `DelsarteDualSet Ω` for every `Ω`. -/
theorem dirac_zero_mem_delsarteDualSet (Ω : Set (UnitAddTorus ι)) :
    Measure.dirac (0 : UnitAddTorus ι) ∈ DelsarteDualSet Ω := by
  refine ⟨inferInstance, by simp [Measure.dirac_apply], by simp, inferInstance, fun k ↦ ?_⟩
  rw [integral_dirac]
  have h1 : mFourier (-k) (0 : UnitAddTorus ι) = 1 := by simp [mFourier]
  simp [h1]

/-- The **dual Delsarte constant**
`delsarteDualConstant Ω = sup { (ν Set.univ).toReal : ν ∈ DelsarteDualSet Ω }`. -/
def delsarteDualConstant (Ω : Set (UnitAddTorus ι)) : ℝ :=
  sSup ((fun ν : Measure (UnitAddTorus ι) ↦ (ν Set.univ).toReal) '' DelsarteDualSet Ω)

/-- Definitional equality for `PaperLib.UnitAddTorus.delsarteDualConstant`. -/
theorem delsarteDualConstant_def (Ω : Set (UnitAddTorus ι)) :
    delsarteDualConstant Ω =
      sSup ((fun ν : Measure (UnitAddTorus ι) ↦ (ν Set.univ).toReal) '' DelsarteDualSet Ω) := by
  rfl

/-- `delsarteMeasureOfFinset Z` is Fourier positive-definite for every finite set `Z`. -/
theorem isPosDefMeasure_delsarteMeasureOfFinset (Z : Finset (UnitAddTorus ι)) :
    IsPosDefMeasure (delsarteMeasureOfFinset Z) := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · simp only [delsarteMeasureOfFinset, Finset.card_empty, Nat.cast_zero, Finset.sum_empty,
      smul_zero, isPosDefMeasure_iff, integral_zero_measure, Complex.zero_im, Complex.zero_re,
      le_refl, and_self, implies_true, and_true]
    infer_instance
  · let μsum : Measure (UnitAddTorus ι) := ∑ x ∈ Z, ∑ y ∈ Z, Measure.dirac (x - y)
    have hfin_row (x : UnitAddTorus ι) :
        IsFiniteMeasure (∑ y ∈ Z, Measure.dirac (x - y)) := by
      constructor
      rw [measure_finsetSum_apply]
      simp
    have : IsFiniteMeasure μsum := by
      constructor
      rw [measure_finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr fun x _ ↦
        measure_lt_top (∑ y ∈ Z, Measure.dirac (x - y)) Set.univ
    have hne0 : (Z.card : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hZ.card_pos.ne'
    have hcast : (Z.card : ℝ≥0∞)⁻¹ = (((Z.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_inv hne0, ENNReal.coe_natCast]
    rw [delsarteMeasureOfFinset_def, hcast]
    change IsPosDefMeasure ((Z.card : ℝ≥0)⁻¹ • μsum)
    refine IsPosDefMeasure.smul (Z.card : ℝ≥0)⁻¹ ⟨this, fun k ↦ ?_⟩
    have hint_row (x : UnitAddTorus ι) :
        ∫ w, mFourier (-k) w ∂(∑ y ∈ Z, Measure.dirac (x - y)) =
          ∑ y ∈ Z, mFourier (-k) (x - y) := by
      rw [integral_finsetSum_measure
        (fun y _ ↦ (mFourier (-k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
      exact Finset.sum_congr rfl fun y _ ↦ integral_dirac _ _
    have hint : ∫ w, mFourier (-k) w ∂μsum = ∑ x ∈ Z, ∑ y ∈ Z, mFourier (-k) (x - y) := by
      rw [integral_finsetSum_measure
        (fun x _ ↦ (mFourier (-k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
      exact Finset.sum_congr rfl fun x _ ↦ hint_row x
    change (∫ w, mFourier (-k) w ∂μsum).im = 0 ∧ 0 ≤ (∫ w, mFourier (-k) w ∂μsum).re
    rw [hint]
    let S : ℂ := ∑ x ∈ Z, mFourier (-k) x
    have hconj : conj S = ∑ y ∈ Z, mFourier k y := by
      simp only [S, map_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [← mFourier_neg, neg_neg]
    have hsq : (∑ x ∈ Z, ∑ y ∈ Z, mFourier (-k) (x - y)) = ((Complex.normSq S : ℝ) : ℂ) := by
      rw [← Complex.mul_conj, hconj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mFourier_sub, neg_neg]
    rw [hsq]
    exact ⟨Complex.ofReal_im _, Complex.normSq_nonneg _⟩

/-- If `Z` is nonempty and `Ω`-difference-avoiding, then `delsarteMeasureOfFinset Z` belongs to
`DelsarteDualSet Ω`. -/
theorem delsarteMeasureOfFinset_mem_delsarteDualSet {Ω : Set (UnitAddTorus ι)}
    {Z : Finset (UnitAddTorus ι)} (hZ : Z.Nonempty) (havoid : Finset.IsDifferenceAvoiding Ω Z) :
    delsarteMeasureOfFinset Z ∈ DelsarteDualSet Ω := by
  classical
  have hne0 : (Z.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hZ.card_pos.ne'
  have hnetop : (Z.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top Z.card
  refine ⟨inferInstance, ?_, ?_, isPosDefMeasure_delsarteMeasureOfFinset Z⟩
  · rw [delsarteMeasureOfFinset_apply Z (Ω \ {0})]
    have hzero : ∑ x ∈ Z, ∑ y ∈ Z, Measure.dirac (x - y) (Ω \ {0}) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
      have hnot : x - y ∉ Ω \ {0} := by
        by_cases hxy : x = y
        · subst hxy; simp
        · exact fun hm ↦ (Finset.isDifferenceAvoiding_iff Ω Z).mp havoid x hx y hy hxy hm.1
      rw [Measure.dirac_apply, Set.indicator_of_notMem hnot]
    rw [hzero, mul_zero]
  · rw [delsarteMeasureOfFinset_apply Z {0}]
    have hdiag (x : UnitAddTorus ι) (hx : x ∈ Z) :
        ∑ y ∈ Z, Measure.dirac (x - y) {0} = 1 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx
        have hne : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
        simp [hne]
      · intro hnot
        exact absurd hx hnot
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul, mul_one,
      ENNReal.inv_mul_cancel hne0 hnetop]

/-- **Weak Duality (Pairwise Form)**: for every `φ ∈ DelsartePrimalSet Ω` and
`ν ∈ DelsarteDualSet Ω`, `(∫ x, φ x) * (ν Set.univ).toReal ≤ 1`. -/
theorem delsarte_weakDuality_pair {Ω : Set (UnitAddTorus ι)} {φ : C(UnitAddTorus ι, ℝ)}
    {ν : Measure (UnitAddTorus ι)} (hφ : φ ∈ DelsartePrimalSet Ω)
    (hν : ν ∈ DelsarteDualSet Ω) :
    (∫ x, φ x) * (ν Set.univ).toReal ≤ 1 := by
  obtain ⟨hφ_compl, hφ0, hφ_pd⟩ := hφ
  obtain ⟨hν_fin, hν_diff, hν0, hν_pd⟩ := hν
  have h1 : 0 ≤ ∫ x, φ x ∂ν - (ν Set.univ).toReal * ∫ x, φ x :=
    hν_pd.sub_toReal_univ_mul_integral_nonneg hφ_pd
  have hint : Integrable φ ν :=
    φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsplit : ∫ x, φ x ∂ν =
      (∫ x in ({0} : Set (UnitAddTorus ι)), φ x ∂ν) +
        ∫ x in ({0} : Set (UnitAddTorus ι))ᶜ, φ x ∂ν :=
    (integral_add_compl (measurableSet_singleton 0) hint).symm
  have hzero_pt : ∫ x in ({0} : Set (UnitAddTorus ι)), φ x ∂ν = 1 := by
    rw [integral_singleton, measureReal_def, hν0, ENNReal.toReal_one, one_smul, hφ0]
  have hae : ∀ᵐ x ∂ν.restrict ({0} : Set (UnitAddTorus ι))ᶜ, φ x ≤ 0 := by
    rw [ae_restrict_iff' (measurableSet_singleton 0).compl, Filter.Eventually, mem_ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hν_diff
    change ¬ (x ∈ ({0} : Set (UnitAddTorus ι))ᶜ → φ x ≤ 0) at hx
    push Not at hx
    refine ⟨?_, hx.1⟩
    by_contra hxΩ
    exact (hφ_compl x hxΩ).not_gt hx.2
  have hcompl_le : ∫ x in ({0} : Set (UnitAddTorus ι))ᶜ, φ x ∂ν ≤ 0 := by
    calc
      ∫ x in ({0} : Set (UnitAddTorus ι))ᶜ, φ x ∂ν
          ≤ ∫ _ in ({0} : Set (UnitAddTorus ι))ᶜ, (0 : ℝ) ∂ν :=
            integral_mono_ae hint.integrableOn (integrable_zero _ _ _) hae
      _ = 0 := integral_zero _ _
  linarith

/-- Any primal witness `φ ∈ DelsartePrimalSet Ω` with `0 < ∫ x, φ x` certifies that the dual
objective values on `DelsarteDualSet Ω` are bounded above. -/
theorem bddAbove_image_delsarteDualSet_of_exists_pos {Ω : Set (UnitAddTorus ι)}
    (hex : ∃ φ ∈ DelsartePrimalSet Ω, 0 < ∫ x, φ x) :
    BddAbove ((fun ν : Measure (UnitAddTorus ι) ↦ (ν Set.univ).toReal) '' DelsarteDualSet Ω) := by
  obtain ⟨φ, hφ, hφ_pos⟩ := hex
  refine ⟨(∫ x, φ x)⁻¹, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  have h := mul_le_mul_of_nonneg_left (delsarte_weakDuality_pair hφ hν) (inv_nonneg.mpr hφ_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hφ_pos.ne', one_mul, mul_one] at h

/-- **Delsarte Packing Bound (Dual Form)**: if `Z` is nonempty and `Ω`-difference-avoiding and the
dual objective values on `DelsarteDualSet Ω` are bounded above, then
`(Z.card : ℝ) ≤ delsarteDualConstant Ω`. -/
theorem card_le_delsarteDualConstant {Ω : Set (UnitAddTorus ι)} {Z : Finset (UnitAddTorus ι)}
    (hZ : Z.Nonempty) (havoid : Finset.IsDifferenceAvoiding Ω Z)
    (hbdd : BddAbove
      ((fun ν : Measure (UnitAddTorus ι) ↦ (ν Set.univ).toReal) '' DelsarteDualSet Ω)) :
    (Z.card : ℝ) ≤ delsarteDualConstant Ω := by
  rw [← toReal_delsarteMeasureOfFinset_univ hZ]
  exact le_csSup hbdd ⟨delsarteMeasureOfFinset Z,
    delsarteMeasureOfFinset_mem_delsarteDualSet hZ havoid, rfl⟩

/-- **Delsarte Packing Bound (Primal Form)**: for every `Ω`-difference-avoiding finite set `Z` and
every `φ ∈ DelsartePrimalSet Ω`, `(Z.card : ℝ) * ∫ x, φ x ≤ 1`. -/
theorem card_mul_integral_le_one_of_isDifferenceAvoiding {Ω : Set (UnitAddTorus ι)}
    {Z : Finset (UnitAddTorus ι)} (havoid : Finset.IsDifferenceAvoiding Ω Z)
    {φ : C(UnitAddTorus ι, ℝ)} (hφ : φ ∈ DelsartePrimalSet Ω) :
    (Z.card : ℝ) * ∫ x, φ x ≤ 1 := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · simp
  · have h := delsarte_weakDuality_pair hφ (delsarteMeasureOfFinset_mem_delsarteDualSet hZ havoid)
    rw [toReal_delsarteMeasureOfFinset_univ hZ, mul_comm] at h
    exact h

/-- **Weak Duality (Supremum Form)**: `delsarteConstant Ω * delsarteDualConstant Ω ≤ 1` for every
subset `Ω ⊆ UnitAddTorus ι`. -/
theorem delsarteConstant_mul_delsarteDualConstant_le_one (Ω : Set (UnitAddTorus ι)) :
    delsarteConstant Ω * delsarteDualConstant Ω ≤ 1 := by
  have hc_nn : 0 ≤ delsarteConstant Ω := delsarteConstant_nonneg Ω
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · rw [← hc0, zero_mul]; exact zero_le_one
  by_cases hd_pos : 0 < delsarteDualConstant Ω
  · have hex : ∃ φ ∈ DelsartePrimalSet Ω, 0 < ∫ x, φ x := by
      by_contra hno
      push Not at hno
      have hle0 : delsarteConstant Ω ≤ 0 := by
        rw [delsarteConstant_def]
        rcases Set.eq_empty_or_nonempty (DelsartePrimalSet Ω) with hemp | hne
        · simp [hemp]
        · refine csSup_le (hne.image _) ?_
          rintro _ ⟨φ, hφ, rfl⟩
          exact hno φ hφ
      linarith
    have hdual_ne : ((fun ν : Measure (UnitAddTorus ι) ↦ (ν Set.univ).toReal) ''
        DelsarteDualSet Ω).Nonempty :=
      Set.Nonempty.image _ ⟨Measure.dirac 0, dirac_zero_mem_delsarteDualSet Ω⟩
    have hc_le : delsarteConstant Ω ≤ (delsarteDualConstant Ω)⁻¹ := by
      have hprimal_ne : (DelsartePrimalSet Ω).Nonempty := by
        obtain ⟨φ, hφ, -⟩ := hex; exact ⟨φ, hφ⟩
      rw [delsarteConstant_def]
      refine csSup_le (hprimal_ne.image _) ?_
      rintro _ ⟨φ, hφ, rfl⟩
      have hφ_nn : 0 ≤ ∫ x, φ x := by
        rw [← re_mFourierCoeff_zero_eq_integral]
        exact (hφ.2.2 0).2
      rcases eq_or_lt_of_le hφ_nn with h0 | hpos
      · dsimp only; rw [← h0]; exact inv_nonneg.mpr hd_pos.le
      · have hd_le : delsarteDualConstant Ω ≤ (∫ x, φ x)⁻¹ := by
          rw [delsarteDualConstant_def]
          refine csSup_le hdual_ne ?_
          rintro _ ⟨ν, hν, rfl⟩
          have hm := mul_le_mul_of_nonneg_left (delsarte_weakDuality_pair hφ hν)
            (inv_nonneg.mpr hpos.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, mul_one] at hm
        have hm := mul_le_mul_of_nonneg_left hd_le hpos.le
        rw [mul_inv_cancel₀ hpos.ne'] at hm
        have hm2 := mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hd_pos.le)
        rwa [mul_assoc, mul_inv_cancel₀ hd_pos.ne', mul_one, one_mul] at hm2
    have hm := mul_le_mul_of_nonneg_right hc_le hd_pos.le
    rwa [inv_mul_cancel₀ hd_pos.ne'] at hm
  · push Not at hd_pos
    exact (mul_nonpos_of_nonneg_of_nonpos hc_nn hd_pos).trans zero_le_one

private local instance instIsOpenPosMeasureVolumeUnitAddTorus :
    Measure.IsOpenPosMeasure (volume : Measure (UnitAddTorus ι)) := by
  have : ∀ _ : ι, Measure.IsOpenPosMeasure (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
    fun _ ↦ inferInstance
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  infer_instance

/-- **Existence of a strictly positive primal Delsarte witness**: if `Ω` is an open neighborhood of
`0` in `UnitAddTorus ι`, there exists `φ ∈ DelsartePrimalSet Ω` with `0 < ∫ x, φ x`. -/
theorem exists_mem_delsartePrimalSet_integral_pos {Ω : Set (UnitAddTorus ι)} (hΩopen : IsOpen Ω)
    (hΩ0 : 0 ∈ Ω) :
    ∃ φ ∈ DelsartePrimalSet Ω, 0 < ∫ x : UnitAddTorus ι, φ x := by
  have hsub_cont : Continuous fun p : UnitAddTorus ι × UnitAddTorus ι ↦ p.1 - p.2 :=
    continuous_fst.sub continuous_snd
  have hmem_nhds : (fun p : UnitAddTorus ι × UnitAddTorus ι ↦ p.1 - p.2) ⁻¹' Ω ∈
      𝓝 ((0 : UnitAddTorus ι), (0 : UnitAddTorus ι)) :=
    (hΩopen.preimage hsub_cont).mem_nhds (by simp [hΩ0])
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem_nhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hprod_sub⟩ := hmem_nhds
  obtain ⟨V, hV_sub, hV_open, hV0⟩ := mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
  have hVV : ∀ y ∈ V, ∀ z ∈ V, y - z ∈ Ω := fun y hy z hz ↦
    Set.mem_preimage.mp (hprod_sub (Set.mk_mem_prod (hV_sub hy).1 (hV_sub hz).2))
  have hdisj : Disjoint Vᶜ ({0} : Set (UnitAddTorus ι)) :=
    Set.disjoint_singleton_right.mpr (notMem_compl_iff.mpr hV0)
  obtain ⟨g, hg_compl, hg0_eq, hg_Icc⟩ :=
    exists_continuous_zero_one_of_isClosed hV_open.isClosed_compl isClosed_singleton hdisj
  have hg0 : g 0 = 1 := hg0_eq (Set.mem_singleton 0)
  have hg_nn (y : UnitAddTorus ι) : 0 ≤ g y := (hg_Icc y).1
  have hg_pos : 0 < ∫ y : UnitAddTorus ι, g y :=
    (integral_pos_iff_support_of_nonneg hg_nn
      (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).mpr
      ((g.continuous.isOpen_support).measure_pos volume ⟨0, by simp [hg0]⟩)
  have hgsq_pos : 0 < ∫ y : UnitAddTorus ι, g y * g y :=
    (integral_pos_iff_support_of_nonneg (fun y ↦ mul_self_nonneg (g y))
      ((g.continuous.mul g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))).mpr
      (((g.continuous.mul g.continuous).isOpen_support).measure_pos volume ⟨0, by simp [hg0]⟩)
  let ψ_fun : UnitAddTorus ι → ℝ := fun x ↦ ∫ y : UnitAddTorus ι, g (x + y) * g y
  have hψ_cont : Continuous ψ_fun := by
    rw [Metric.continuous_iff]
    intro x ε hε
    let η : ℝ := (ε / 2) / (‖g‖ + 1)
    have hη : 0 < η := div_pos (half_pos hε) (by positivity)
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous g.continuous) η hη
    refine ⟨δ, hδ, fun x' hx' ↦ ?_⟩
    rw [Real.dist_eq]
    have hx'g : Integrable (fun y : UnitAddTorus ι ↦ g (x' + y) * g y) :=
      ((g.continuous.comp (continuous_const.add continuous_id)).mul g.continuous)
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hxg : Integrable (fun y : UnitAddTorus ι ↦ g (x + y) * g y) :=
      ((g.continuous.comp (continuous_const.add continuous_id)).mul g.continuous)
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hsub : ψ_fun x' - ψ_fun x =
        ∫ y : UnitAddTorus ι, (g (x' + y) - g (x + y)) * g y := by
      simpa [ψ_fun, sub_mul] using (integral_sub hx'g hxg).symm
    rw [hsub]
    have hbound : ‖∫ y : UnitAddTorus ι, (g (x' + y) - g (x + y)) * g y‖ ≤
        ∫ _ : UnitAddTorus ι, η * (‖g‖ + 1) := by
      refine norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hd : dist (x' + y) (x + y) < δ := by simpa [dist_add_right] using hx'
      have h1 : |g (x' + y) - g (x + y)| ≤ η := (Real.dist_eq _ _ ▸ huc hd).le
      have h2 : |g y| ≤ ‖g‖ + 1 := by
        have hgy : |g y| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm y
        linarith
      exact mul_le_mul h1 h2 (abs_nonneg _) hη.le
    rw [Real.norm_eq_abs] at hbound
    have heval : (∫ _ : UnitAddTorus ι, η * (‖g‖ + 1)) = ε / 2 := by
      simp only [integral_const, probReal_univ, one_smul, η]
      exact div_mul_cancel₀ _ (by positivity)
    linarith
  let ψ : C(UnitAddTorus ι, ℝ) := ⟨ψ_fun, hψ_cont⟩
  have hψ0 : ψ 0 = ∫ y : UnitAddTorus ι, g y * g y := by
    change ∫ y : UnitAddTorus ι, g (0 + y) * g y = _
    simp
  have hψ_compl : ∀ x ∉ Ω, ψ x = 0 := by
    intro x hxΩ
    change ∫ y : UnitAddTorus ι, g (x + y) * g y = 0
    have hzero (y : UnitAddTorus ι) : g (x + y) * g y = 0 := by
      by_cases hy : y ∈ V
      · have hxy : x + y ∉ V := fun hxyV ↦ hxΩ (by simpa using hVV (x + y) hxyV y hy)
        rw [hg_compl hxy, Pi.zero_apply, zero_mul]
      · rw [hg_compl hy, Pi.zero_apply, mul_zero]
    simp [hzero]
  have hψ_int : ∫ x : UnitAddTorus ι, ψ x = (∫ y : UnitAddTorus ι, g y) ^ 2 := by
    have hprod_int : Integrable (Function.uncurry fun x y : UnitAddTorus ι ↦ g (x + y) * g y)
        (volume.prod volume) :=
      ((g.continuous.comp (continuous_fst.add continuous_snd)).mul
        (g.continuous.comp continuous_snd)).integrable_of_hasCompactSupport (.of_compactSpace _)
    change ∫ x : UnitAddTorus ι, ∫ y : UnitAddTorus ι, g (x + y) * g y = _
    rw [integral_integral_swap hprod_int]
    have hinner (y : UnitAddTorus ι) :
        (∫ x : UnitAddTorus ι, g (x + y) * g y) = (∫ x : UnitAddTorus ι, g x) * g y := by
      rw [integral_mul_const, integral_add_right_eq_self (fun x : UnitAddTorus ι ↦ g x) y]
    simp_rw [hinner, integral_const_mul, sq]
  have hψ_pd : IsPosDefFourier ψ := by
    intro k
    let gℂ : UnitAddTorus ι → ℂ := fun y ↦ (g y : ℂ)
    have hF_cont : Continuous fun p : UnitAddTorus ι × UnitAddTorus ι ↦
        mFourier (-k) p.1 * ((g (p.1 + p.2) : ℂ) * (g p.2 : ℂ)) :=
      ((mFourier (-k)).continuous.comp continuous_fst).mul
        (((Complex.continuous_ofReal.comp g.continuous).comp
          (continuous_fst.add continuous_snd)).mul
          ((Complex.continuous_ofReal.comp g.continuous).comp continuous_snd))
    have hF_int : Integrable (Function.uncurry fun x y : UnitAddTorus ι ↦
        mFourier (-k) x * ((g (x + y) : ℂ) * (g y : ℂ))) (volume.prod volume) :=
      hF_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hcoeff : mFourierCoeff (fun x ↦ (ψ x : ℂ)) k =
        ((Complex.normSq (mFourierCoeff gℂ k) : ℝ) : ℂ) := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      have hcast (x : UnitAddTorus ι) :
          mFourier (-k) x • (ψ x : ℂ) =
            ∫ y : UnitAddTorus ι, mFourier (-k) x * ((g (x + y) : ℂ) * (g y : ℂ)) := by
        have hgy : Integrable (fun y : UnitAddTorus ι ↦ g (x + y) * g y) :=
          ((g.continuous.comp (continuous_const.add continuous_id)).mul g.continuous)
            |>.integrable_of_hasCompactSupport (.of_compactSpace _)
        have hofR := Complex.ofRealCLM.integral_comp_comm hgy
        change mFourier (-k) x * ((∫ y : UnitAddTorus ι, g (x + y) * g y : ℝ) : ℂ) = _
        rw [← Complex.ofRealCLM_apply, ← hofR, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp [Complex.ofReal_mul]
      simp_rw [hcast]
      rw [integral_integral_swap hF_int]
      have hinner (y : UnitAddTorus ι) :
          (∫ x : UnitAddTorus ι, mFourier (-k) x * ((g (x + y) : ℂ) * (g y : ℂ))) =
            (mFourier k y * (g y : ℂ)) * mFourierCoeff gℂ k := by
        have hshift := integral_add_right_eq_self
          (μ := (volume : Measure (UnitAddTorus ι)))
          (fun z : UnitAddTorus ι ↦ mFourier (-k) (z - y) * ((g z : ℂ) * (g y : ℂ))) y
        simp only [add_sub_cancel_right] at hshift
        rw [hshift]
        have hrew (z : UnitAddTorus ι) :
            mFourier (-k) (z - y) * ((g z : ℂ) * (g y : ℂ)) =
              (mFourier k y * (g y : ℂ)) * (mFourier (-k) z * gℂ z) := by
          rw [mFourier_sub, neg_neg]; ring
        simp_rw [hrew, integral_const_mul, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          smul_eq_mul]
      simp_rw [hinner, integral_mul_const]
      have hconj : (∫ y : UnitAddTorus ι, mFourier k y * (g y : ℂ)) =
          conj (mFourierCoeff gℂ k) := by
        rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
        have hg_int : Integrable (fun y : UnitAddTorus ι ↦ mFourier (-k) y • gℂ y) :=
          ((Complex.continuous_ofReal.comp g.continuous).integrable_of_hasCompactSupport
            (.of_compactSpace _)).bdd_mul (mFourier (-k)).continuous.aestronglyMeasurable
            (Eventually.of_forall fun y ↦ (norm_mFourier_apply (-k) y).le)
        have hc := (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hg_int).symm
        simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hc
        rw [hc]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [smul_eq_mul, map_mul, ← mFourier_neg, neg_neg, Complex.conj_ofReal]
      rw [hconj, mul_comm, Complex.mul_conj]
    rw [hcoeff]
    exact ⟨Complex.ofReal_im _, Complex.normSq_nonneg _⟩
  let φ : C(UnitAddTorus ι, ℝ) := (ψ 0)⁻¹ • ψ
  have hψ0_pos : 0 < ψ 0 := hψ0 ▸ hgsq_pos
  refine ⟨φ, ⟨?_, ?_, hψ_pd.smul (inv_nonneg.mpr hψ0_pos.le)⟩, ?_⟩
  · intro x hxΩ
    simp [φ, hψ_compl x hxΩ]
  · simp [φ, inv_mul_cancel₀ hψ0_pos.ne']
  · change 0 < ∫ x : UnitAddTorus ι, (ψ 0)⁻¹ * ψ x
    rw [integral_const_mul, hψ_int]
    exact mul_pos (inv_pos.mpr hψ0_pos) (sq_pos_of_pos hg_pos)

/-- For any open neighborhood `Ω` of `0` in `UnitAddTorus ι`, `0 < delsarteConstant Ω`. -/
theorem delsarteConstant_pos {Ω : Set (UnitAddTorus ι)} (hΩopen : IsOpen Ω) (hΩ0 : 0 ∈ Ω) :
    0 < delsarteConstant Ω := by
  obtain ⟨φ, hφ, hpos⟩ := exists_mem_delsartePrimalSet_integral_pos hΩopen hΩ0
  exact hpos.trans_le (integral_le_delsarteConstant hφ)

/-- For any open neighborhood `Ω` of `0` in `UnitAddTorus ι`, the dual objective values on
`DelsarteDualSet Ω` are bounded above. -/
theorem bddAbove_image_delsarteDualSet {Ω : Set (UnitAddTorus ι)} (hΩopen : IsOpen Ω)
    (hΩ0 : 0 ∈ Ω) :
    BddAbove ((fun ν : Measure (UnitAddTorus ι) ↦ (ν Set.univ).toReal) '' DelsarteDualSet Ω) :=
  bddAbove_image_delsarteDualSet_of_exists_pos
    (exists_mem_delsartePrimalSet_integral_pos hΩopen hΩ0)

/-- For any open neighborhood `Ω` of `0` in `UnitAddTorus ι`, `1 ≤ delsarteDualConstant Ω`. -/
theorem one_le_delsarteDualConstant {Ω : Set (UnitAddTorus ι)} (hΩopen : IsOpen Ω) (hΩ0 : 0 ∈ Ω) :
    1 ≤ delsarteDualConstant Ω := by
  have h1 : ((Measure.dirac (0 : UnitAddTorus ι)) Set.univ).toReal = 1 := by simp
  rw [← h1]
  exact le_csSup (bddAbove_image_delsarteDualSet hΩopen hΩ0)
    ⟨Measure.dirac 0, dirac_zero_mem_delsarteDualSet Ω, rfl⟩

/-- **Delsarte Packing Bound on Open Zero Neighborhoods**: for any open neighborhood `Ω` of `0` in
`UnitAddTorus ι` and any `Ω`-difference-avoiding finite subset `Z`,
`(Z.card : ℝ) ≤ delsarteDualConstant Ω`. -/
theorem card_le_delsarteDualConstant_of_isOpen {Ω : Set (UnitAddTorus ι)} (hΩopen : IsOpen Ω)
    (hΩ0 : 0 ∈ Ω) {Z : Finset (UnitAddTorus ι)} (havoid : Finset.IsDifferenceAvoiding Ω Z) :
    (Z.card : ℝ) ≤ delsarteDualConstant Ω := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · simpa using (zero_le_one (α := ℝ)).trans (one_le_delsarteDualConstant hΩopen hΩ0)
  · exact card_le_delsarteDualConstant hZ havoid (bddAbove_image_delsarteDualSet hΩopen hΩ0)

end Delsarte

end PaperLib.UnitAddTorus
