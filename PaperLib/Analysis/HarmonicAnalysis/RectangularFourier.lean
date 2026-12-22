module

public import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import PaperLib.Analysis.HarmonicAnalysis.CarlesonHuntCorollaries

/-!
# Rectangular and Box Fourier Projections on `UnitAddTorus ι`

This module defines arbitrary integer-box Fourier projections `UnitAddTorus.boxProjSum` and
symmetric rectangular Fourier partial sums `UnitAddTorus.rectPartialSum` on the finite-dimensional
unit torus `UnitAddTorus ι = ι → UnitAddCircle` (`[Fintype ι]`), establishes their algebraic and
$L^p$ operator API, and proves uniform $L^p$ boundedness of arbitrary box projections and
Pringsheim $L^p$ convergence for `1 < p < ∞` under standard Lean axioms from the one-dimensional
Carleson–Hunt theorem (`AddCircle.carleson_hunt_eLpNorm_circlePartialSum_le`).

## Main declarations

* `UnitAddTorus.boxProjSum`, `UnitAddTorus.boxProjSum_def`, `UnitAddTorus.boxProjSum_apply`,
  `UnitAddTorus.continuous_boxProjSum`, `UnitAddTorus.boxProjSum_add`,
  `UnitAddTorus.boxProjSum_sub`, `UnitAddTorus.boxProjSum_const_smul`,
  `UnitAddTorus.boxProjSum_congr_ae`, `UnitAddTorus.boxProjSum_mFourier`,
  `UnitAddTorus.boxProjSum_eq_self_of_finset_sum`: arbitrary integer-box Fourier projections.
* `UnitAddTorus.rectPartialSum`, `UnitAddTorus.rectPartialSum_def`,
  `UnitAddTorus.rectPartialSum_apply`, `UnitAddTorus.continuous_rectPartialSum`,
  `UnitAddTorus.rectPartialSum_mFourier`, `UnitAddTorus.rectPartialSum_eq_self_of_finset_sum`:
  symmetric rectangular Fourier partial sums.
* `UnitAddTorus.eLpNorm_boxProjSum_le`, `UnitAddTorus.eLpNorm_rectPartialSum_le`:
  uniform $L^p$ boundedness of box and rectangular Fourier projections for `1 < p < ∞`.
* `UnitAddTorus.boxProjSumLp`, `UnitAddTorus.coeFn_boxProjSumLp`,
  `UnitAddTorus.boxProjSumLp_add`, `UnitAddTorus.boxProjSumLp_sub`,
  `UnitAddTorus.boxProjSumLp_smul`, `UnitAddTorus.boxProjSumLp_mFourierLp`,
  `UnitAddTorus.norm_boxProjSumLp_le`, `UnitAddTorus.norm_boxProjSumLp_two_le`,
  `UnitAddTorus.rectPartialSumLp`, `UnitAddTorus.rectPartialSumLp_def`,
  `UnitAddTorus.coeFn_rectPartialSumLp`, `UnitAddTorus.rectPartialSumLp_mFourierLp`,
  `UnitAddTorus.norm_rectPartialSumLp_le`: bundled $L^p$ operators and sharp $L^2$ contraction.
* `UnitAddTorus.tendsto_Lp_boxProjSum`, `UnitAddTorus.tendsto_Lp_rectPartialSum`,
  `UnitAddTorus.tendsto_eLpNorm_boxProjSum`, `UnitAddTorus.tendsto_eLpNorm_rectPartialSum`:
  Pringsheim $L^p$ convergence of box and rectangular Fourier partial sums for `1 < p < ∞`.
* `UnitAddTorus.rectPartialSum_mFourier_witness`, `UnitAddTorus.boxProjSum_of_exists_lt`,
  `UnitAddTorus.not_exists_eLpNorm_one_rectPartialSum_le`,
  `UnitAddTorus.not_exists_eLpNorm_one_boxProjSum_le`: non-vacuity witnesses and $L^1$ sharpness.

## References

* Vladimir Kulbatov, Jan Lang, Cornelia Schneider, Jan Vybíral, *Bases of Lebesgue spaces formed
  by neural networks*, arXiv:2511.23179 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Finset NNReal Topology

namespace UnitAddTorus

/-! ### 1. Private Helpers for `mFourierCoeff` and 1D Box Projections -/

private lemma unitAddCircle_volume_eq_haarAddCircle :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩; simp [AddCircle.volume_eq_smul_haarAddCircle]

private lemma norm_mFourier_apply' {ι : Type*} [Fintype ι] (n : ι → ℤ)
    (x : UnitAddTorus ι) : ‖mFourier n x‖ = 1 := by simp [mFourier, AddCircle.fourier_apply]

private lemma mFourierCoeff_congr_ae {ι : Type*} [Fintype ι] {f g : UnitAddTorus ι → ℂ}
    (hfg : f =ᵐ[volume] g) (k : ι → ℤ) : mFourierCoeff f k = mFourierCoeff g k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (hfg.mono fun z hz ↦ by dsimp only; rw [hz])

private lemma integrable_mFourier_mul {ι : Type*} [Fintype ι] {f : UnitAddTorus ι → ℂ}
    (hf : Integrable f volume) (k : ι → ℤ) : Integrable (fun z ↦ mFourier k z * f z) volume :=
  hf.bdd_mul (mFourier k).continuous.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ (norm_mFourier_apply' k z).le)

private lemma integrable_of_continuous_torus {ι : Type*} [Fintype ι]
    {f : UnitAddTorus ι → ℂ} (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma memLp_finset_sum' {α κ E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset κ) (f : κ → α → E)
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x by
      ext x; simp [Finset.sum_insert ha]]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 2. Box Projections and Symmetric Rectangular Partial Sums -/

/-- The rectangular box Fourier projection `∑ k ∈ ∏ i, [a i, b i], f̂(k) mFourier k x`
on `UnitAddTorus ι`. -/
def boxProjSum {ι : Type*} [Fintype ι] (a b : ι → ℤ) (f : UnitAddTorus ι → ℂ)
    (x : UnitAddTorus ι) : ℂ :=
  by classical
     exact ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (a i) (b i)),
       mFourierCoeff f k * mFourier k x

/-- Function-level definitional formula for `UnitAddTorus.boxProjSum`. -/
theorem boxProjSum_def {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℤ)
    (f : UnitAddTorus ι → ℂ) :
    boxProjSum a b f = fun x ↦ ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (a i) (b i)),
      mFourierCoeff f k * mFourier k x := by
  ext x; rw [boxProjSum]; congr 1; ext k; simp [Fintype.mem_piFinset]

/-- Pointwise evaluation formula for `UnitAddTorus.boxProjSum`. -/
@[simp, grind =] theorem boxProjSum_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℤ) (f : UnitAddTorus ι → ℂ) (x : UnitAddTorus ι) :
    boxProjSum a b f x = ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (a i) (b i)),
      mFourierCoeff f k * mFourier k x := congrFun (boxProjSum_def a b f) x

/-- Every box Fourier projection of the zero function is zero. -/
@[simp, grind =] theorem boxProjSum_zero_fun {ι : Type*} [Fintype ι] (a b : ι → ℤ)
    (x : UnitAddTorus ι) : boxProjSum a b (0 : UnitAddTorus ι → ℂ) x = 0 := by
  classical simp [boxProjSum_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]

/-- Continuity of the box Fourier projection `boxProjSum a b f`. -/
@[fun_prop] theorem continuous_boxProjSum {ι : Type*} [Fintype ι] (a b : ι → ℤ)
    (f : UnitAddTorus ι → ℂ) : Continuous (boxProjSum a b f) := by
  classical rw [boxProjSum_def]; fun_prop

/-- Scalar homogeneity of `boxProjSum a b`. -/
@[simp] theorem boxProjSum_const_smul {ι : Type*} [Fintype ι] (a b : ι → ℤ) (c : ℂ)
    (f : UnitAddTorus ι → ℂ) (x : UnitAddTorus ι) :
    boxProjSum a b (fun y ↦ c * f y) x = c * boxProjSum a b f x := by
  classical
  simp only [boxProjSum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show (fun y ↦ c * f y) = c • f from rfl, mFourierCoeff_smul, smul_eq_mul]; ring

/-- Additivity of `boxProjSum a b` for volume-integrable functions. -/
theorem boxProjSum_add {ι : Type*} [Fintype ι] (a b : ι → ℤ) {f g : UnitAddTorus ι → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (x : UnitAddTorus ι) :
    boxProjSum a b (f + g) x = boxProjSum a b f x + boxProjSum a b g x := by
  classical
  simp only [boxProjSum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mFourierCoeff_add hf hg, add_mul]

/-- Subtractivity of `boxProjSum a b` for volume-integrable functions. -/
theorem boxProjSum_sub {ι : Type*} [Fintype ι] (a b : ι → ℤ) {f g : UnitAddTorus ι → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (x : UnitAddTorus ι) :
    boxProjSum a b (f - g) x = boxProjSum a b f x - boxProjSum a b g x := by
  rw [show f - g = f + fun y ↦ (-1 : ℂ) * g y by ext y; simp [sub_eq_add_neg],
    boxProjSum_add a b hf (hg.const_mul (-1)), boxProjSum_const_smul]; ring

/-- Almost-everywhere congruence for `boxProjSum a b`. -/
theorem boxProjSum_congr_ae {ι : Type*} [Fintype ι] (a b : ι → ℤ)
    {f g : UnitAddTorus ι → ℂ} (hfg : f =ᵐ[volume] g) (x : UnitAddTorus ι) :
    boxProjSum a b f x = boxProjSum a b g x := by
  classical
  simp only [boxProjSum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (· * mFourier k x) (mFourierCoeff_congr_ae hfg k)

/-- Exact evaluation of `boxProjSum a b` on a Fourier monomial `mFourier n`. -/
theorem boxProjSum_mFourier {ι : Type*} [Fintype ι] (a b n : ι → ℤ) (x : UnitAddTorus ι) :
    boxProjSum a b (mFourier n) x =
      if ∀ i, a i ≤ n i ∧ n i ≤ b i then mFourier n x else 0 := by
  classical
  rw [boxProjSum_apply]
  have hmem : (∀ i, a i ≤ n i ∧ n i ≤ b i) ↔
      n ∈ Fintype.piFinset (fun i ↦ Finset.Icc (a i) (b i)) := by
    simp [Fintype.mem_piFinset, Finset.mem_Icc]
  by_cases hn : ∀ i, a i ≤ n i ∧ n i ≤ b i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, Finset.sum_eq_single n
      (fun k _ hkn ↦ by
        rw [TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_eq_of_ne hkn, zero_mul])
      (fun hnot ↦ absurd (hmem.mp hn) hnot)]; simp [TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : k ≠ n := fun h ↦ hn (hmem.mpr (h ▸ hk))
    rw [TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_eq_of_ne hne, zero_mul]

/-- Exact reproduction of trigonometric polynomials by `boxProjSum a b` when the box contains the
support `s`. -/
theorem boxProjSum_eq_self_of_finset_sum {ι : Type*} [Fintype ι] {a b : ι → ℤ}
    (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ)
    (hs : ∀ k ∈ s, ∀ i, a i ≤ k i ∧ k i ≤ b i) (x : UnitAddTorus ι) :
    boxProjSum a b (fun y ↦ ∑ k ∈ s, c k * mFourier k y) x =
      ∑ k ∈ s, c k * mFourier k x := by
  classical
  rw [boxProjSum_apply]
  have hsub : s ⊆ Fintype.piFinset (fun i ↦ Finset.Icc (a i) (b i)) := fun k hk ↦ by
    simp only [Fintype.mem_piFinset, Finset.mem_Icc]; exact hs k hk
  rw [← Finset.sum_subset hsub (fun k _ hks ↦ by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_sum_mul_mFourier, ite_eq_right hks, zero_mul])]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_sum_mul_mFourier, ite_eq_left hk]

/-- The symmetric rectangular Fourier partial sum of multi-order `N : ι → ℕ` on
`UnitAddTorus ι`, defined as `boxProjSum (fun i ↦ -(N i : ℤ)) (fun i ↦ (N i : ℤ))`. -/
def rectPartialSum {ι : Type*} [Fintype ι] (N : ι → ℕ) (f : UnitAddTorus ι → ℂ)
    (x : UnitAddTorus ι) : ℂ :=
  boxProjSum (fun i ↦ -(N i : ℤ)) (fun i ↦ (N i : ℤ)) f x

/-- Function-level definitional formula for `UnitAddTorus.rectPartialSum`. -/
theorem rectPartialSum_def {ι : Type*} [Fintype ι] (N : ι → ℕ) (f : UnitAddTorus ι → ℂ) :
    rectPartialSum N f = boxProjSum (fun i ↦ -(N i : ℤ)) (fun i ↦ (N i : ℤ)) f := by rfl

/-- Pointwise evaluation formula for `UnitAddTorus.rectPartialSum`. -/
@[simp, grind =] theorem rectPartialSum_apply {ι : Type*} [Fintype ι] (N : ι → ℕ)
    (f : UnitAddTorus ι → ℂ) (x : UnitAddTorus ι) :
    rectPartialSum N f x = boxProjSum (fun i ↦ -(N i : ℤ)) (fun i ↦ (N i : ℤ)) f x := by rfl

/-- Continuity of the rectangular Fourier partial sum `rectPartialSum N f`. -/
@[fun_prop] theorem continuous_rectPartialSum {ι : Type*} [Fintype ι] (N : ι → ℕ)
    (f : UnitAddTorus ι → ℂ) : Continuous (rectPartialSum N f) := by
  rw [rectPartialSum_def]; exact continuous_boxProjSum _ _ f

/-- Exact evaluation of `rectPartialSum N` on a Fourier monomial `mFourier n`. -/
theorem rectPartialSum_mFourier {ι : Type*} [Fintype ι] (N : ι → ℕ) (n : ι → ℤ)
    (x : UnitAddTorus ι) :
    rectPartialSum N (mFourier n) x =
      if ∀ i, (n i).natAbs ≤ N i then mFourier n x else 0 := by
  rw [rectPartialSum_apply, boxProjSum_mFourier]
  simp only [show ∀ i, (-(N i : ℤ) ≤ n i ∧ n i ≤ (N i : ℤ)) ↔ (n i).natAbs ≤ N i by
    intro i; omega]

/-- Exact reproduction of trigonometric polynomials by `rectPartialSum N` once each `N i`
exceeds the maximum frequency `(k i).natAbs` on `s`. -/
theorem rectPartialSum_eq_self_of_finset_sum {ι : Type*} [Fintype ι] (s : Finset (ι → ℤ))
    (c : (ι → ℤ) → ℂ) {N : ι → ℕ} (hN : ∀ i, s.sup (fun k ↦ (k i).natAbs) ≤ N i)
    (x : UnitAddTorus ι) :
    rectPartialSum N (fun y ↦ ∑ k ∈ s, c k * mFourier k y) x =
      ∑ k ∈ s, c k * mFourier k x := by
  rw [rectPartialSum_apply]; refine boxProjSum_eq_self_of_finset_sum s c (fun k hk i ↦ ?_) x
  have hle : (k i).natAbs ≤ N i := (Finset.le_sup (f := fun m ↦ (m i).natAbs) hk).trans (hN i)
  omega

/-! ### 3. Uniform $L^p$ Boundedness of Arbitrary Box Projections (`1 < p < ∞`) -/

private def circleBoxSum (a b : ℤ) (f : UnitAddCircle → ℂ) (x : UnitAddCircle) : ℂ :=
  ∑ k ∈ Finset.Icc a b, AddCircle.fourierCoeff f k * AddCircle.fourier k x

private lemma fourierCoeff_fourier_mul_unit (c : ℤ) (f : UnitAddCircle → ℂ) (j : ℤ) :
    AddCircle.fourierCoeff (fun y ↦ AddCircle.fourier (-c) y * f y) j =
        AddCircle.fourierCoeff f (j + c) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩; simp only [AddCircle.fourierCoeff]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← AddCircle.fourier_add,
      show -j + -c = -(j + c) by ring])

private lemma eLpNorm_fourier_mul_unit (c : ℤ) (p : ℝ≥0∞) {f : UnitAddCircle → ℂ}
    (hf : AEStronglyMeasurable f AddCircle.haarAddCircle) :
    eLpNorm (fun y ↦ AddCircle.fourier c y * f y) p AddCircle.haarAddCircle =
      eLpNorm f p AddCircle.haarAddCircle :=
  eLpNorm_congr_norm_ae ((AddCircle.fourier c).continuous.aestronglyMeasurable.mul hf) hf
    (Eventually.of_forall fun _ ↦ by simp [AddCircle.fourier_apply])

private lemma memLp_fourier_mul_unit (c : ℤ) {p : ℝ≥0∞} {f : UnitAddCircle → ℂ}
    (hf : MemLp f p AddCircle.haarAddCircle) :
    MemLp (fun y ↦ AddCircle.fourier c y * f y) p AddCircle.haarAddCircle :=
  memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (by
    rw [eLpNorm_fourier_mul_unit c p hf.aestronglyMeasurable]; exact hf.eLpNorm_lt_top)

private lemma circleBoxSum_even_eq (a : ℤ) (m : ℕ) (f : UnitAddCircle → ℂ) (x : UnitAddCircle) :
    circleBoxSum a (a + 2 * (m : ℤ)) f x =
      AddCircle.fourier (a + m) x *
        AddCircle.circlePartialSum m (fun y ↦ AddCircle.fourier (-(a + m)) y * f y) x := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [circleBoxSum, AddCircle.circlePartialSum_apply, Finset.mul_sum]
  refine Finset.sum_nbij (fun k ↦ k - (a + m))
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ _ _ _ hab ↦ by dsimp only at hab; omega)
    (fun j hj ↦ ⟨j + (a + m), Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
      rw [Finset.mem_coe, Finset.mem_Icc] at hj; omega)), by dsimp only; omega⟩)
    (fun k _ ↦ by
      rw [fourierCoeff_fourier_mul_unit, show k - (a + m) + (a + m) = k by ring, smul_eq_mul]
      calc AddCircle.fourierCoeff f k * AddCircle.fourier k x
          = AddCircle.fourierCoeff f k *
              (AddCircle.fourier (a + m) x * AddCircle.fourier (k - (a + m)) x) := by
            rw [← AddCircle.fourier_add, show (a + m : ℤ) + (k - (a + m)) = k by ring]
        _ = AddCircle.fourier (a + m) x *
              (AddCircle.fourier (k - (a + m)) x * AddCircle.fourierCoeff f k) := by ring)

private lemma enorm_fourierCoeff_le_eLpNorm_unit {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : UnitAddCircle → ℂ} (hf : MemLp f p AddCircle.haarAddCircle) (k : ℤ) :
    ‖AddCircle.fourierCoeff f k‖ₑ ≤ eLpNorm f p AddCircle.haarAddCircle := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  refine ((by
    rw [AddCircle.fourierCoeff, eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
      (lintegral_congr fun _ ↦ by simp [AddCircle.fourier_apply, eNorm_eq_nnNorm]) :
    ‖AddCircle.fourierCoeff f k‖ₑ ≤ eLpNorm f 1 AddCircle.haarAddCircle)).trans
    (eLpNorm_le_eLpNorm_of_exponent_le hp)

private lemma exists_eLpNorm_circleBoxSum_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (a b : ℤ) (f : UnitAddCircle → ℂ), MemLp f p AddCircle.haarAddCircle →
      eLpNorm (circleBoxSum a b f) p AddCircle.haarAddCircle ≤
        C * eLpNorm f p AddCircle.haarAddCircle := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨C₁, hC₁⟩ := AddCircle.carleson_hunt_eLpNorm_circlePartialSum_le (T := 1) hp hp_top
  refine ⟨C₁ + 1, fun a b f hf ↦ ?_⟩
  have heven (a₀ : ℤ) (m : ℕ) :
      eLpNorm (circleBoxSum a₀ (a₀ + 2 * (m : ℤ)) f) p AddCircle.haarAddCircle ≤
        C₁ * eLpNorm f p AddCircle.haarAddCircle := by
    rw [funext (circleBoxSum_even_eq a₀ m f), eLpNorm_fourier_mul_unit _ _
      (AddCircle.continuous_circlePartialSum _ _).aestronglyMeasurable]
    exact (hC₁ _ (memLp_fourier_mul_unit (-(a₀ + m)) hf) m).trans_eq
      (by rw [eLpNorm_fourier_mul_unit _ _ hf.aestronglyMeasurable])
  by_cases hab : b < a
  · rw [show circleBoxSum a b f = 0 by
      ext x; simp [circleBoxSum, Finset.Icc_eq_empty (not_le.mpr hab)]]; simp
  · set n : ℕ := (b - a).toNat
    have hn : (n : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr (not_lt.mp hab))
    rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
    · rw [show b = a + 2 * (m : ℤ) by omega]
      exact (heven a m).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_add_right le_rfl)) _)
    · have hb : b = a + 2 * (m : ℤ) + 1 := by omega
      have hsplit : circleBoxSum a b f = circleBoxSum a (a + 2 * (m : ℤ)) f +
          fun x ↦ AddCircle.fourierCoeff f b * AddCircle.fourier b x := by
        ext x; simp only [circleBoxSum, Pi.add_apply]
        rw [show Finset.Icc a b = insert b (Finset.Icc a (a + 2 * (m : ℤ))) by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
      have htail : eLpNorm
          (fun x : UnitAddCircle ↦ AddCircle.fourierCoeff f b * AddCircle.fourier b x) p
          AddCircle.haarAddCircle ≤ eLpNorm f p AddCircle.haarAddCircle := by
        rw [eLpNorm_congr_norm_ae (by fun_prop)
            (aestronglyMeasurable_const (b := AddCircle.fourierCoeff f b))
            (Eventually.of_forall fun _ ↦ by simp [AddCircle.fourier_apply]),
          eLpNorm_const _ (zero_lt_one.trans hp).ne' (IsProbabilityMeasure.ne_zero _),
          measure_univ, ENNReal.one_rpow, mul_one]
        exact enorm_fourierCoeff_le_eLpNorm_unit hp.le hf b
      rw [hsplit]
      refine (eLpNorm_add_le hp.le).trans ((add_le_add (heven a m) htail).trans_eq ?_)
      rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]

private lemma piFinSuccAbove_zero_symm_eq_cons (d : ℕ) (y₀ : UnitAddCircle)
    (y' : UnitAddTorus (Fin d)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0).symm (y₀, y') =
      Fin.cons y₀ y' := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]

private lemma mFourier_finCons {d : ℕ} (k : Fin (d + 1) → ℤ) (y₀ : UnitAddCircle)
    (y' : UnitAddTorus (Fin d)) :
    mFourier k (Fin.cons y₀ y') = AddCircle.fourier (k 0) y₀ * mFourier (Fin.tail k) y' := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.tail]

private def sliceCoeff {d : ℕ} (f : UnitAddTorus (Fin (d + 1)) → ℂ) (k' : Fin d → ℤ)
    (y₀ : UnitAddCircle) : ℂ := mFourierCoeff (fun u ↦ f (Fin.cons y₀ u)) k'

private lemma integrable_sliceCoeff {d : ℕ} {f : UnitAddTorus (Fin (d + 1)) → ℂ}
    (hf : Integrable f volume) (k' : Fin d → ℤ) : Integrable (sliceCoeff f k') volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0).symm
  have hcomp : Integrable (fun q : UnitAddCircle × UnitAddTorus (Fin d) ↦ f (Fin.cons q.1 q.2))
      volume := (hmp.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hf).congr
    (Eventually.of_forall fun q ↦ by simp [e])
  have hint := (hcomp.bdd_mul
    ((mFourier (-k')).continuous.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun q ↦ (norm_mFourier_apply' (-k') q.2).le)).integral_prod_left
  refine hint.congr (Eventually.of_forall fun y₀ ↦ ?_)
  dsimp only [sliceCoeff]; rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; rfl

private lemma mFourierCoeff_finCons {d : ℕ} {f : UnitAddTorus (Fin (d + 1)) → ℂ}
    (hf : Integrable f volume) (k : Fin (d + 1) → ℤ) :
    mFourierCoeff f k = AddCircle.fourierCoeff (sliceCoeff f (Fin.tail k)) (k 0) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0).symm
  have hp_int : Integrable (fun q : UnitAddCircle × UnitAddTorus (Fin d) ↦
      mFourier (-k) (e.symm q) * f (e.symm q)) volume :=
    hmp.integrable_comp_emb e.symm.measurableEmbedding |>.mpr (integrable_mFourier_mul hf (-k))
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    ← hmp.integral_comp' (g := fun z ↦ mFourier (-k) z • f z)]; simp only [smul_eq_mul]
  have hprod : (volume : Measure (UnitAddCircle × UnitAddTorus (Fin d))) =
      (volume : Measure UnitAddCircle).prod (volume : Measure (UnitAddTorus (Fin d))) := rfl
  rw [hprod, integral_prod _ (by simpa only [hprod] using hp_int), AddCircle.fourierCoeff,
    ← unitAddCircle_volume_eq_haarAddCircle]
  refine integral_congr_ae (Eventually.of_forall fun y₀ ↦ ?_)
  dsimp only [sliceCoeff]; rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  rw [show (fun y : UnitAddTorus (Fin d) ↦ mFourier (-k) (e.symm (y₀, y)) *
      f (e.symm (y₀, y))) = fun y ↦ (AddCircle.fourier (-k 0) y₀) *
      (mFourier (-Fin.tail k) y * f (Fin.cons y₀ y)) by
    ext y; rw [piFinSuccAbove_zero_symm_eq_cons, mFourier_finCons, Pi.neg_apply,
      show Fin.tail (-k) = -Fin.tail k from rfl, mul_assoc], integral_const_mul]; rfl

private lemma memLp_sliceCoeff {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : UnitAddTorus (Fin (d + 1)) → ℂ} (hf : MemLp f p volume) (k' : Fin d → ℤ) :
    MemLp (sliceCoeff f k') p volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0).symm
  let H : UnitAddCircle × UnitAddTorus (Fin d) → ℂ :=
    fun q ↦ mFourier (-k') q.2 * f (Fin.cons q.1 q.2)
  have hF_meas : AEStronglyMeasurable (fun q : UnitAddCircle × UnitAddTorus (Fin d) ↦
      f (Fin.cons q.1 q.2)) volume :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).congr
      (Eventually.of_forall fun q ↦ by simp [e])
  have hH_meas : AEStronglyMeasurable H volume :=
    ((mFourier (-k')).continuous.comp continuous_snd).aestronglyMeasurable.mul hF_meas
  have hH_mem : MemLp H p volume :=
    (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr <| by
      rw [eLpNorm_congr_norm_ae hH_meas hF_meas
          (Eventually.of_forall fun q ↦ by simp [H, norm_mFourier_apply']),
        show (fun q : UnitAddCircle × UnitAddTorus (Fin d) ↦ f (Fin.cons q.1 q.2)) =
          f ∘ e.symm from funext fun q ↦ by simp [e],
        eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp]
      exact hf.eLpNorm_lt_top
  have hsec_ae : eLpNorm (sliceCoeff f k') p volume ≤
      eLpNorm (fun y₀ ↦ eLpNorm (fun y' ↦ H (y₀, y')) p volume) p volume := by
    refine eLpNorm_mono_eNorm (integrable_sliceCoeff (hf.integrable hp) k').aestronglyMeasurable
      fun y₀ ↦ ?_
    dsimp only [sliceCoeff]; rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have h1 : ‖∫ y', mFourier (-k') y' • f (Fin.cons y₀ y')‖ₑ ≤ ∫⁻ y', ‖H (y₀, y')‖ₑ := by
      simpa only [H, smul_eq_mul] using eNorm_integral_le_lintegral_eNorm _
    by_cases hy₀ : AEStronglyMeasurable (fun y' ↦ H (y₀, y')) volume
    · exact h1.trans (by
        rw [← eLpNorm_one_eq_lintegral_eNorm hy₀]; exact eLpNorm_le_eLpNorm_of_exponent_le hp)
    · rw [show (fun z ↦ mFourier (-k') z • f (Fin.cons y₀ z)) = fun z ↦ H (y₀, z) from rfl,
        integral_non_aestronglyMeasurable hy₀]; simp
  refine (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr (hsec_ae.trans_lt ?_)
  have hprod : (volume : Measure (UnitAddCircle × UnitAddTorus (Fin d))) =
      (volume : Measure UnitAddCircle).prod (volume : Measure (UnitAddTorus (Fin d))) := rfl
  rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (by simpa only [hprod] using hH_meas)]
  exact hH_mem.eLpNorm_lt_top

private lemma boxProjSum_finSucc_eq_circleBoxSum {d : ℕ} (a b : Fin (d + 1) → ℤ)
    {f : UnitAddTorus (Fin (d + 1)) → ℂ} (hf : Integrable f volume)
    (x₀ : UnitAddCircle) (y' : UnitAddTorus (Fin d)) :
    boxProjSum a b f (Fin.cons x₀ y') = circleBoxSum (a 0) (b 0)
      (fun y₀ ↦ boxProjSum (Fin.tail a) (Fin.tail b) (fun u ↦ f (Fin.cons y₀ u)) y') x₀ := by
  classical
  let box' : Finset (Fin d → ℤ) :=
    Fintype.piFinset (fun j ↦ Finset.Icc (Fin.tail a j) (Fin.tail b j))
  have hfc (k₀ : ℤ) : AddCircle.fourierCoeff (fun y₀ ↦ boxProjSum (Fin.tail a) (Fin.tail b)
      (fun u ↦ f (Fin.cons y₀ u)) y') k₀ =
      ∑ k' ∈ box', mFourier k' y' * mFourierCoeff f (Fin.cons k₀ k') := by
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    rw [show (fun y₀ ↦ boxProjSum (Fin.tail a) (Fin.tail b) (fun u ↦ f (Fin.cons y₀ u)) y') =
        ∑ k' ∈ box', fun y₀ ↦ mFourier k' y' • sliceCoeff f k' y₀ by
      ext y₀; rw [boxProjSum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k' _ ↦ by simp [sliceCoeff, smul_eq_mul, mul_comm],
      AddCircle.fourierCoeff_sum box' _ (fun k' _ ↦ by
        rw [← unitAddCircle_volume_eq_haarAddCircle]
        exact (integrable_sliceCoeff hf k').smul (mFourier k' y')), Finset.sum_apply]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    have hcoeff := (mFourierCoeff_finCons hf (Fin.cons k₀ k')).symm
    simp only [Fin.cons_zero, Fin.tail_cons] at hcoeff
    rw [show (fun y₀ ↦ mFourier k' y' • sliceCoeff f k' y₀) =
        mFourier k' y' • sliceCoeff f k' from rfl, AddCircle.fourierCoeff_const_smul, smul_eq_mul,
      hcoeff]
  rw [circleBoxSum]; simp_rw [hfc, Finset.sum_mul]; rw [← Finset.sum_product', boxProjSum_apply]
  let φ : (Fin (d + 1) → ℤ) → ℤ × (Fin d → ℤ) := fun k ↦ (k 0, Fin.tail k)
  refine Finset.sum_nbij φ
    (fun k hk ↦ by
      rw [Finset.mem_product, Finset.mem_Icc]
      simp only [box', φ, Fintype.mem_piFinset, Finset.mem_Icc, Fin.tail] at hk ⊢
      exact ⟨hk 0, fun j ↦ hk j.succ⟩)
    (fun k₁ _ k₂ _ h ↦ by
      ext i; cases i using Fin.cases with
      | zero => exact congrArg Prod.fst h
      | succ j => exact congrFun (congrArg Prod.snd h) j)
    (fun ⟨k₀, k'⟩ hmem ↦ by
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hmem
      simp only [box', Fintype.mem_piFinset, Finset.mem_Icc, Fin.tail] at hmem
      exact ⟨Fin.cons k₀ k', Finset.mem_coe.mpr (by
        simp only [Fintype.mem_piFinset, Finset.mem_Icc]; intro i
        cases i using Fin.cases with
        | zero => exact hmem.1
        | succ j => simpa using hmem.2 j), rfl⟩)
    (fun k _ ↦ by dsimp only [φ]; rw [Fin.cons_self_tail k, mFourier_finCons]; ring)

private lemma eLpNorm_boxProjSum_fin_le (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (a b : Fin d → ℤ) (f : UnitAddTorus (Fin d) → ℂ),
      MemLp f p volume → eLpNorm (boxProjSum a b f) p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_circleBoxSum_le hp hp_top
  refine ⟨C₁ ^ d, ?_⟩
  induction d with
  | zero =>
    intro a b f _
    have hbox : boxProjSum a b f = f := by
      classical
      ext x
      rw [boxProjSum_apply, Fintype.piFinset_of_isEmpty,
        Finset.sum_eq_single (0 : Fin 0 → ℤ) (fun k _ hk ↦ absurd (Subsingleton.elim k 0) hk)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        mFourier_zero, one_apply, mul_one,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        show (fun z : UnitAddTorus (Fin 0) ↦ mFourier (-0) z • f z) = fun _ ↦ f x by
          ext z; rw [neg_zero, mFourier_zero, one_apply, one_smul,
            Subsingleton.elim z x], integral_const, probReal_univ, one_smul]
    simp [hbox]
  | succ d ih =>
    intro a b f hf
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0
    have hmp : MeasurePreserving e.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0).symm
    have hswap : MeasurePreserving Prod.swap
        (volume : Measure (UnitAddTorus (Fin d) × UnitAddCircle))
        (volume : Measure (UnitAddCircle × UnitAddTorus (Fin d))) :=
      Measure.measurePreserving_swap
    let G : UnitAddCircle × UnitAddTorus (Fin d) → ℂ :=
      fun q ↦ boxProjSum a b f (Fin.cons q.1 q.2)
    have hG_meas : AEStronglyMeasurable G volume :=
      ((continuous_boxProjSum a b f).aestronglyMeasurable.comp_quasiMeasurePreserving
        hmp.quasiMeasurePreserving).congr (Eventually.of_forall fun q ↦ by simp [G, e])
    have hbox_eq : eLpNorm (boxProjSum a b f) p volume = eLpNorm G p volume :=
      (eLpNorm_comp_measurePreserving (p := p) (continuous_boxProjSum a b f).aestronglyMeasurable
        hmp).symm.trans (eLpNorm_congr_ae (Eventually.of_forall fun q ↦ by simp [G, e]))
    let S : UnitAddCircle × UnitAddTorus (Fin d) → ℂ :=
      fun q ↦ boxProjSum (Fin.tail a) (Fin.tail b) (fun u ↦ f (Fin.cons q.1 u)) q.2
    have hS_meas : AEStronglyMeasurable S volume := by
      classical
      let box' := Fintype.piFinset (fun j ↦ Finset.Icc (Fin.tail a j) (Fin.tail b j))
      rw [show S = fun q ↦ ∑ k' ∈ box', sliceCoeff f k' q.1 * mFourier k' q.2 by
        ext q; dsimp only [S, sliceCoeff]; rw [boxProjSum_apply]]
      exact Finset.aestronglyMeasurable_fun_sum box' fun k' _ ↦
        (integrable_sliceCoeff (hf.integrable hp.le) k').aestronglyMeasurable.comp_fst.mul
          ((mFourier k').continuous.comp continuous_snd).aestronglyMeasurable
    have hslice_mem (y' : UnitAddTorus (Fin d)) :
        MemLp (fun y₀ ↦ S (y₀, y')) p AddCircle.haarAddCircle := by
      classical
      let box' := Fintype.piFinset (fun j ↦ Finset.Icc (Fin.tail a j) (Fin.tail b j))
      rw [show (fun y₀ ↦ S (y₀, y')) =
          fun y₀ ↦ ∑ k' ∈ box', mFourier k' y' • sliceCoeff f k' y₀ by
        ext y₀; dsimp only [S]; rw [boxProjSum_apply]
        exact Finset.sum_congr rfl fun k' _ ↦ by simp [sliceCoeff, smul_eq_mul, mul_comm],
        ← unitAddCircle_volume_eq_haarAddCircle]
      exact memLp_finset_sum' box' (fun k' y₀ ↦ mFourier k' y' • sliceCoeff f k' y₀)
        fun k' _ ↦ (memLp_sliceCoeff hp.le hf k').const_smul (mFourier k' y')
    have h1d (y' : UnitAddTorus (Fin d)) : eLpNorm (fun x₀ ↦ G (x₀, y')) p volume ≤
        C₁ * eLpNorm (fun y₀ ↦ S (y₀, y')) p volume := by
      rw [show (fun x₀ ↦ G (x₀, y')) = circleBoxSum (a 0) (b 0) (fun y₀ ↦ S (y₀, y')) from
          funext fun x₀ ↦ boxProjSum_finSucc_eq_circleBoxSum a b (hf.integrable hp.le) x₀ y',
        unitAddCircle_volume_eq_haarAddCircle]
      exact hC₁ (a 0) (b 0) (fun y₀ ↦ S (y₀, y')) (hslice_mem y')
    have houter1 : eLpNorm G p volume ≤ C₁ * eLpNorm S p volume := by
      have hG_swap : eLpNorm G p volume =
          eLpNorm (fun y' ↦ eLpNorm (fun x₀ ↦ G (x₀, y')) p volume) p volume := by
        rw [← eLpNorm_comp_measurePreserving hG_meas hswap]
        exact TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm
          (hG_meas.comp_quasiMeasurePreserving hswap.quasiMeasurePreserving)
      have hS_swap : eLpNorm S p volume =
          eLpNorm (fun y' ↦ eLpNorm (fun y₀ ↦ S (y₀, y')) p volume) p volume := by
        rw [← eLpNorm_comp_measurePreserving hS_meas hswap]
        exact TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm
          (hS_meas.comp_quasiMeasurePreserving hswap.quasiMeasurePreserving)
      rw [hG_swap, hS_swap]
      have hmeas_lhs : AEStronglyMeasurable
          (fun y' ↦ eLpNorm (fun x₀ ↦ G (x₀, y')) p volume) volume :=
        (hG_meas.comp_quasiMeasurePreserving hswap.quasiMeasurePreserving).eLpNorm_prod_right
      have hmeas_rhs : AEStronglyMeasurable
          (fun y' ↦ eLpNorm (fun y₀ ↦ S (y₀, y')) p volume) volume :=
        (hS_meas.comp_quasiMeasurePreserving hswap.quasiMeasurePreserving).eLpNorm_prod_right
      exact (eLpNorm_mono_eNorm (g := fun y' ↦ (C₁ : ℝ≥0∞) *
          eLpNorm (fun y₀ ↦ S (y₀, y')) p volume) hmeas_lhs fun y' ↦ by
        simpa only [eNorm_eq_self] using h1d y').trans_eq (eLpNorm_const_mul_ennreal hmeas_rhs)
    have hf_prod_mem : MemLp (fun q : UnitAddCircle × UnitAddTorus (Fin d) ↦
        f (Fin.cons q.1 q.2)) p (volume.prod volume) :=
      (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp)).mpr <| by
        rw [show (fun q : UnitAddCircle × UnitAddTorus (Fin d) ↦ f (Fin.cons q.1 q.2)) =
          f ∘ e.symm from funext fun q ↦ by simp [e]]
        exact (hf.comp_measurePreserving hmp).eLpNorm_lt_top
    have houter2 : eLpNorm S p volume ≤ (C₁ ^ d : ℝ≥0) * eLpNorm f p volume := by
      have hS_iter : eLpNorm S p volume =
          eLpNorm (fun y₀ ↦ eLpNorm (fun y' ↦ S (y₀, y')) p volume) p volume :=
        TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hS_meas
      have hf_iter : eLpNorm f p volume =
          eLpNorm (fun y₀ ↦ eLpNorm (fun u ↦ f (Fin.cons y₀ u)) p volume) p volume := by
        have heq : eLpNorm (fun q : UnitAddCircle × UnitAddTorus (Fin d) ↦
            f (Fin.cons q.1 q.2)) p volume = eLpNorm f p volume :=
          (eLpNorm_congr_ae (Eventually.of_forall fun q ↦ by simp [e])).trans
            (eLpNorm_comp_measurePreserving (p := p) hf.aestronglyMeasurable hmp)
        rw [← heq]
        exact TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf_prod_mem.aestronglyMeasurable
      rw [hS_iter, hf_iter]
      refine (eLpNorm_mono_eNorm_ae (g := fun y₀ ↦ ((C₁ ^ d : ℝ≥0) : ℝ≥0∞) *
          eLpNorm (fun u ↦ f (Fin.cons y₀ u)) p volume) hS_meas.eLpNorm_prod_right ?_).trans_eq
        (eLpNorm_const_mul_ennreal hf_prod_mem.aestronglyMeasurable.eLpNorm_prod_right)
      filter_upwards [hf_prod_mem.ae_memLp_prod_right] with y₀ hy₀
      simpa only [eNorm_eq_self] using
        ih (Fin.tail a) (Fin.tail b) (fun u ↦ f (Fin.cons y₀ u)) hy₀
    rw [hbox_eq]
    refine houter1.trans ((mul_le_mul_right houter2 _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.coe_mul, pow_succ']

/-- **Uniform $L^p$ boundedness of arbitrary box Fourier projections** on `UnitAddTorus ι`
(`1 < p < ∞`): there exists `C : ℝ≥0` independent of `a, b : ι → ℤ` and `f` such that
`eLpNorm (boxProjSum a b f) p volume ≤ C * eLpNorm f p volume`. -/
theorem eLpNorm_boxProjSum_le {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (a b : ι → ℤ) (f : UnitAddTorus ι → ℂ), MemLp f p volume →
      eLpNorm (boxProjSum a b f) p volume ≤ C * eLpNorm f p volume := by
  classical
  obtain ⟨C, hC⟩ := eLpNorm_boxProjSum_fin_le (Fintype.card ι) hp hp_top
  refine ⟨C, fun a b f hf ↦ ?_⟩
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let Φ : UnitAddTorus (Fin (Fintype.card ι)) ≃ᵐ UnitAddTorus ι :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ UnitAddCircle) σ
  have hmp : MeasurePreserving Φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ UnitAddCircle) σ
  have hmf (k : ι → ℤ) (z : UnitAddTorus (Fin (Fintype.card ι))) :
      mFourier (k ∘ σ) z = mFourier k (Φ z) := by
    simp only [mFourier, ContinuousMap.coe_mk, Function.comp_apply]
    rw [← σ.prod_comp fun i ↦ AddCircle.fourier (k i) (Φ z i)]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp [Φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hfc (k : ι → ℤ) : mFourierCoeff (f ∘ Φ) (k ∘ σ) = mFourierCoeff f k := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      ← hmp.integral_comp' (g := fun x ↦ mFourier (-k) x • f x)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [Function.comp_def, smul_eq_mul]
    rw [show (-fun x ↦ k (σ x)) = (-k) ∘ σ from rfl, hmf (-k) z]
  have hbox (z : UnitAddTorus (Fin (Fintype.card ι))) :
      boxProjSum (a ∘ σ) (b ∘ σ) (f ∘ Φ) z = boxProjSum a b f (Φ z) := by
    rw [boxProjSum_apply, boxProjSum_apply]
    refine Finset.sum_nbij (fun m ↦ m ∘ σ.symm)
      (fun m hm ↦ by
        simp only [Fintype.mem_piFinset, Finset.mem_Icc, Function.comp_apply] at hm ⊢
        exact fun i ↦ by simpa using hm (σ.symm i))
      (fun m₁ _ m₂ _ h ↦ by ext j; simpa using congrFun h (σ j))
      (fun k hk ↦ by
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc] at hk
        exact ⟨k ∘ σ, Finset.mem_coe.mpr (by
          simp only [Fintype.mem_piFinset, Finset.mem_Icc, Function.comp_apply]
          exact fun j ↦ hk (σ j)), by ext i; simp⟩)
      (fun m _ ↦ by
        have hm : m = (m ∘ σ.symm) ∘ σ := by ext j; simp
        nth_rw 1 [hm]; nth_rw 2 [hm]
        rw [hfc (m ∘ σ.symm), hmf (m ∘ σ.symm) z])
  rw [← eLpNorm_comp_measurePreserving (continuous_boxProjSum a b f).aestronglyMeasurable hmp,
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp,
    show (boxProjSum a b f ∘ Φ) = boxProjSum (a ∘ σ) (b ∘ σ) (f ∘ Φ) from
      funext fun z ↦ (hbox z).symm]
  exact hC (a ∘ σ) (b ∘ σ) (f ∘ Φ) (hf.comp_measurePreserving hmp)

/-- **Uniform $L^p$ boundedness of symmetric rectangular Fourier partial sums** (`1 < p < ∞`). -/
theorem eLpNorm_rectPartialSum_le {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (N : ι → ℕ) (f : UnitAddTorus ι → ℂ), MemLp f p volume →
      eLpNorm (rectPartialSum N f) p volume ≤ C * eLpNorm f p volume :=
  let ⟨C, hC⟩ := eLpNorm_boxProjSum_le (ι := ι) hp hp_top
  ⟨C, fun N f hf ↦ by rw [rectPartialSum_def]; exact hC _ _ f hf⟩

/-! ### 4. Bundled $L^p$ Operators and Sharp $L^2$ Contraction -/

/-- Bundled box Fourier projection operator on `Lp ℂ p (volume : Measure (UnitAddTorus ι))`. -/
def boxProjSumLp {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ι → ℤ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus ι))) :
    Lp ℂ p (volume : Measure (UnitAddTorus ι)) :=
  ContinuousMap.toLp p volume ℂ ⟨boxProjSum a b f, continuous_boxProjSum a b f⟩

/-- Almost-everywhere evaluation of the bundled $L^p$ box projection `boxProjSumLp`. -/
theorem coeFn_boxProjSumLp {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a b : ι → ℤ) (f : Lp ℂ p (volume : Measure (UnitAddTorus ι))) :
    ⇑(boxProjSumLp p a b f) =ᵐ[volume] boxProjSum a b f :=
  ContinuousMap.coeFn_toLp volume ⟨boxProjSum a b f, continuous_boxProjSum a b f⟩

/-- Additivity of `boxProjSumLp p a b`. -/
@[simp] theorem boxProjSumLp_add {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [hp : Fact (1 ≤ p)]
    (a b : ι → ℤ) (f g : Lp ℂ p (volume : Measure (UnitAddTorus ι))) :
    boxProjSumLp p a b (f + g) = boxProjSumLp p a b f + boxProjSumLp p a b g := by
  apply Lp.ext
  filter_upwards [coeFn_boxProjSumLp p a b (f + g),
    Lp.coeFn_add (boxProjSumLp p a b f) (boxProjSumLp p a b g),
    coeFn_boxProjSumLp p a b f, coeFn_boxProjSumLp p a b g] with x hfg hadd hf hg
  rw [hfg, hadd, Pi.add_apply, hf, hg, boxProjSum_congr_ae a b (Lp.coeFn_add f g) x,
    boxProjSum_add a b ((Lp.memLp f).integrable hp.out) ((Lp.memLp g).integrable hp.out) x]

/-- Scalar homogeneity of `boxProjSumLp p a b`. -/
@[simp] theorem boxProjSumLp_smul {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a b : ι → ℤ) (c : ℂ) (f : Lp ℂ p (volume : Measure (UnitAddTorus ι))) :
    boxProjSumLp p a b (c • f) = c • boxProjSumLp p a b f := by
  apply Lp.ext
  filter_upwards [coeFn_boxProjSumLp p a b (c • f),
    Lp.coeFn_smul c (boxProjSumLp p a b f), coeFn_boxProjSumLp p a b f] with x hcf hsm hf
  rw [hcf, hsm, Pi.smul_apply, hf, boxProjSum_congr_ae a b (Lp.coeFn_smul c f) x, smul_eq_mul]
  exact boxProjSum_const_smul a b c f x

/-- Subtractivity of `boxProjSumLp p a b`. -/
@[simp] theorem boxProjSumLp_sub {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a b : ι → ℤ) (f g : Lp ℂ p (volume : Measure (UnitAddTorus ι))) :
    boxProjSumLp p a b (f - g) = boxProjSumLp p a b f - boxProjSumLp p a b g := by
  rw [show f - g = f + (-1 : ℂ) • g by module, boxProjSumLp_add, boxProjSumLp_smul]; module

/-- Exact action of `boxProjSumLp p a b` on Fourier monomials
`ContinuousMap.toLp p volume ℂ (mFourier n)`. -/
theorem boxProjSumLp_mFourierLp {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a b n : ι → ℤ) :
    boxProjSumLp p a b (ContinuousMap.toLp p volume ℂ (mFourier n)) =
      if ∀ i, a i ≤ n i ∧ n i ≤ b i then
        ContinuousMap.toLp p volume ℂ (mFourier n) else 0 := by
  apply Lp.ext
  have hcoe : ⇑(ContinuousMap.toLp (E := ℂ) p (volume : Measure (UnitAddTorus ι)) ℂ
      (mFourier n)) =ᵐ[volume] mFourier n := ContinuousMap.coeFn_toLp volume (mFourier n)
  split_ifs with hn
  · filter_upwards [coeFn_boxProjSumLp p a b (ContinuousMap.toLp p volume ℂ (mFourier n)),
      hcoe] with x hx hfn
    rw [hx, hfn, boxProjSum_congr_ae a b hcoe x, boxProjSum_mFourier,
      ite_eq_left_iff.mpr fun h ↦ absurd hn h]
  · filter_upwards [coeFn_boxProjSumLp p a b (ContinuousMap.toLp p volume ℂ (mFourier n)),
      Lp.coeFn_zero ℂ p (volume : Measure (UnitAddTorus ι))] with x hx h0
    rw [hx, h0, Pi.zero_apply, boxProjSum_congr_ae a b hcoe x, boxProjSum_mFourier,
      ite_eq_right_iff.mpr fun h ↦ absurd h hn]

/-- Uniform $L^p$ operator norm bound for `boxProjSumLp` (`1 < p < ∞`). -/
theorem norm_boxProjSumLp_le {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (a b : ι → ℤ) (f : Lp ℂ p (volume : Measure (UnitAddTorus ι))),
      ‖boxProjSumLp p a b f‖ ≤ (C : ℝ) * ‖f‖ := by
  obtain ⟨C, hC⟩ := eLpNorm_boxProjSum_le (ι := ι) hp hp_top
  refine ⟨C, fun a b f ↦ ?_⟩
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top f)) ?_
  rw [eLpNorm_congr_ae (coeFn_boxProjSumLp p a b f)]; exact hC a b f (Lp.memLp f)

/-- Sharp $L^2$ contraction bound for `boxProjSumLp 2 a b`: `‖boxProjSumLp 2 a b f‖ ≤ ‖f‖`. -/
theorem norm_boxProjSumLp_two_le {ι : Type*} [Fintype ι] (a b : ι → ℤ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus ι))) :
    ‖boxProjSumLp 2 a b f‖ ≤ ‖f‖ := by
  classical
  have : IsFiniteMeasure (volume : Measure (UnitAddTorus ι)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  let box : Finset (ι → ℤ) := Fintype.piFinset (fun i ↦ Finset.Icc (a i) (b i))
  let toLpVol (n : ι → ℤ) : Lp ℂ 2 (volume : Measure (UnitAddTorus ι)) :=
    ContinuousMap.toLp 2 volume ℂ (mFourier n)
  have hortho : Orthonormal ℂ toLpVol := by
    rw [orthonormal_iff_ite]; intro m n
    rw [ContinuousMap.inner_toLp, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle,
      ← ContinuousMap.inner_toLp (Measure.pi fun _ ↦ AddCircle.haarAddCircle)
        (mFourier m) (mFourier n)]
    exact (orthonormal_iff_ite.mp (orthonormal_mFourier (d := ι))) m n
  have hrep : boxProjSumLp 2 a b f = ∑ k ∈ box, mFourierCoeff f k • toLpVol k := by
    rw [boxProjSumLp, show (⟨boxProjSum a b f, continuous_boxProjSum a b f⟩ :
        C(UnitAddTorus ι, ℂ)) = ∑ k ∈ box, mFourierCoeff f k • mFourier k by
      ext x; simp [boxProjSum_apply, box], map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
  have hinner (k : ι → ℤ) : inner ℂ (toLpVol k) f = mFourierCoeff f k := by
    rw [L2.inner_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (E := ℂ)
        (volume : Measure (UnitAddTorus ι)) (𝕜 := ℂ) (mFourier k)] with x hx
    rw [RCLike.inner_apply, hx, ← mFourier_neg, smul_eq_mul, mul_comm]
  have hsq : ‖boxProjSumLp 2 a b f‖ ^ 2 = ∑ k ∈ box, ‖mFourierCoeff f k‖ ^ 2 := by
    have hi : inner ℂ (boxProjSumLp 2 a b f) (boxProjSumLp 2 a b f) =
        (‖boxProjSumLp 2 a b f‖ ^ 2 : ℂ) := inner_self_eq_norm_sq_to_K _
    have hsum := hortho.inner_sum (mFourierCoeff f) (mFourierCoeff f) box
    rw [← hrep, hi] at hsum
    have hre := congrArg Complex.re hsum
    simp only [Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre
  have hle : ∑ k ∈ box, ‖mFourierCoeff f k‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    simpa only [hinner] using hortho.sum_inner_products_le f (s := box)
  nlinarith [norm_nonneg (boxProjSumLp 2 a b f), norm_nonneg f]

/-- Bundled symmetric rectangular Fourier partial sum operator on
`Lp ℂ p (volume : Measure (UnitAddTorus ι))`. -/
def rectPartialSumLp {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ι → ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus ι))) :
    Lp ℂ p (volume : Measure (UnitAddTorus ι)) :=
  boxProjSumLp p (fun i ↦ -(N i : ℤ)) (fun i ↦ (N i : ℤ)) f

/-- Definitional identity for `UnitAddTorus.rectPartialSumLp`. -/
theorem rectPartialSumLp_def {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ι → ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus ι))) :
    rectPartialSumLp p N f = boxProjSumLp p (fun i ↦ -(N i : ℤ)) (fun i ↦ (N i : ℤ)) f := by rfl

/-- Almost-everywhere evaluation of the bundled $L^p$ rectangular partial sum
`rectPartialSumLp p N f`. -/
theorem coeFn_rectPartialSumLp {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (N : ι → ℕ) (f : Lp ℂ p (volume : Measure (UnitAddTorus ι))) :
    ⇑(rectPartialSumLp p N f) =ᵐ[volume] rectPartialSum N f := coeFn_boxProjSumLp p _ _ f

/-- Exact action of `rectPartialSumLp p N` on Fourier monomials
`ContinuousMap.toLp p volume ℂ (mFourier n)`. -/
theorem rectPartialSumLp_mFourierLp {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (N : ι → ℕ) (n : ι → ℤ) :
    rectPartialSumLp p N (ContinuousMap.toLp p volume ℂ (mFourier n)) =
      if ∀ i, (n i).natAbs ≤ N i then
        ContinuousMap.toLp p volume ℂ (mFourier n) else 0 := by
  rw [rectPartialSumLp_def, boxProjSumLp_mFourierLp]
  simp only [show ∀ i, (-(N i : ℤ) ≤ n i ∧ n i ≤ (N i : ℤ)) ↔ (n i).natAbs ≤ N i by
    intro i; omega]

/-- Uniform $L^p$ operator norm bound for `rectPartialSumLp` (`1 < p < ∞`). -/
theorem norm_rectPartialSumLp_le {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (N : ι → ℕ) (f : Lp ℂ p (volume : Measure (UnitAddTorus ι))),
      ‖rectPartialSumLp p N f‖ ≤ (C : ℝ) * ‖f‖ :=
  let ⟨C, hC⟩ := norm_boxProjSumLp_le (ι := ι) hp hp_top
  ⟨C, fun N f ↦ by rw [rectPartialSumLp_def]; exact hC _ _ f⟩

/-! ### 5. Pringsheim $L^p$ Convergence (`1 < p < ∞`) -/

private lemma span_toLp_mFourier_closure_eq_top {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (Submodule.span ℂ (Set.range fun n : ι → ℤ ↦
      ContinuousMap.toLp (E := ℂ) p (volume : Measure (UnitAddTorus ι)) ℂ
        (mFourier n))).topologicalClosure = ⊤ := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus ι)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
    Function.comp_def] using
    (ContinuousMap.toLp_denseRange ℂ (volume : Measure (UnitAddTorus ι)) ℂ
      hp).topologicalClosure_map_submodule span_mFourier_closure_eq_top

/-- **Pringsheim $L^p$ convergence of arbitrary rectangular box projections** (`1 < p < ∞`):
as `(M₁, M₂) → (∞, ∞)` in `(ι → ℕ) × (ι → ℕ)`, the box projections
`boxProjSumLp p (-M₁) M₂ f` converge to `f` in `Lp ℂ p volume`. -/
theorem tendsto_Lp_boxProjSum {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℂ p (volume : Measure (UnitAddTorus ι))) :
    Tendsto (fun ab : (ι → ℕ) × (ι → ℕ) ↦
      boxProjSumLp p (fun i ↦ -(ab.1 i : ℤ)) (fun i ↦ (ab.2 i : ℤ)) f)
      (atTop ×ˢ atTop) (𝓝 f) := by
  obtain ⟨C, hC⟩ := norm_boxProjSumLp_le (ι := ι) hp hp_top
  rw [Metric.tendsto_nhds]; intro ε hε
  let toLpVol (n : ι → ℤ) : Lp ℂ p (volume : Measure (UnitAddTorus ι)) :=
    ContinuousMap.toLp p volume ℂ (mFourier n)
  have hdense : f ∈ (Submodule.span ℂ (Set.range toLpVol)).topologicalClosure := by
    rw [span_toLp_mFourier_closure_eq_top hp_top]; trivial
  obtain ⟨P, hPmem, hPdist⟩ :=
    Metric.mem_closure_iff.mp hdense _ (div_pos hε (by positivity : (0 : ℝ) < (C : ℝ) + 2))
  change P ∈ Submodule.span ℂ (Set.range toLpVol) at hPmem
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hPmem
  let M : ι → ℕ := fun i ↦ c.support.sup (fun k ↦ (k i).natAbs)
  refine Filter.eventually_of_mem (Filter.prod_mem_prod (Filter.Ici_mem_atTop M)
    (Filter.Ici_mem_atTop M)) fun ab hab ↦ ?_
  have hPfix : boxProjSumLp p (fun i ↦ -(ab.1 i : ℤ)) (fun i ↦ (ab.2 i : ℤ))
      (c.sum fun k a ↦ a • toLpVol k) = c.sum fun k a ↦ a • toLpVol k := by
    simp only [Finsupp.sum]
    have hsupp : ∀ k ∈ c.support, ∀ i, -(ab.1 i : ℤ) ≤ k i ∧ k i ≤ (ab.2 i : ℤ) := fun k hk i ↦ by
      have hsup : (k i).natAbs ≤ M i := Finset.le_sup (f := fun m ↦ (m i).natAbs) hk
      have h1 : M i ≤ ab.1 i := hab.1 i; have h2 : M i ≤ ab.2 i := hab.2 i; omega
    clear hPdist; revert hsupp
    induction c.support using Finset.induction_on with
    | empty =>
      intro _; simp only [Finset.sum_empty]; apply Lp.ext
      filter_upwards [coeFn_boxProjSumLp p (fun i ↦ -(ab.1 i : ℤ)) (fun i ↦ (ab.2 i : ℤ)) 0,
        Lp.coeFn_zero ℂ p (volume : Measure (UnitAddTorus ι))] with x hx h0
      rw [hx, h0, Pi.zero_apply, boxProjSum_congr_ae _ _
        (Lp.coeFn_zero ℂ p (volume : Measure (UnitAddTorus ι))) x]
      exact boxProjSum_zero_fun _ _ x
    | insert k s hk ih =>
      intro hsupp
      rw [Finset.sum_insert hk, boxProjSumLp_add,
        ih (fun m hm ↦ hsupp m (Finset.mem_insert_of_mem hm)),
        boxProjSumLp_smul, boxProjSumLp_mFourierLp]
      simp [hsupp k (Finset.mem_insert_self k s), toLpVol]
  rw [dist_eq_norm, show boxProjSumLp p (fun i ↦ -(ab.1 i : ℤ)) (fun i ↦ (ab.2 i : ℤ)) f - f =
      boxProjSumLp p (fun i ↦ -(ab.1 i : ℤ)) (fun i ↦ (ab.2 i : ℤ))
        (f - c.sum fun k a ↦ a • toLpVol k) + ((c.sum fun k a ↦ a • toLpVol k) - f) by
    rw [boxProjSumLp_sub, hPfix]; abel]
  have htri : ‖boxProjSumLp p (fun i ↦ -(ab.1 i : ℤ)) (fun i ↦ (ab.2 i : ℤ))
        (f - c.sum fun k a ↦ a • toLpVol k) + ((c.sum fun k a ↦ a • toLpVol k) - f)‖ ≤
      ((C : ℝ) + 1) * dist f (c.sum fun k a ↦ a • toLpVol k) := by
    refine (norm_add_le _ _).trans ?_
    have h1 := hC (fun i ↦ -(ab.1 i : ℤ)) (fun i ↦ (ab.2 i : ℤ))
      (f - c.sum fun k a ↦ a • toLpVol k)
    rw [show ‖f - c.sum fun k a ↦ a • toLpVol k‖ = dist f (c.sum fun k a ↦ a • toLpVol k) from
      (dist_eq_norm _ _).symm] at h1
    rw [show ‖(c.sum fun k a ↦ a • toLpVol k) - f‖ = dist f (c.sum fun k a ↦ a • toLpVol k) by
      rw [← dist_eq_norm, dist_comm]]
    linarith [h1]
  refine htri.trans_lt ((mul_le_mul_of_nonneg_left hPdist.le (by positivity)).trans_lt ?_)
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-- **Pringsheim $L^p$ convergence of symmetric rectangular Fourier partial sums** (`1 < p < ∞`)
in `Lp ℂ p volume`. -/
theorem tendsto_Lp_rectPartialSum {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℂ p (volume : Measure (UnitAddTorus ι))) :
    Tendsto (fun N : ι → ℕ ↦ rectPartialSumLp p N f) atTop (𝓝 f) := by
  simp_rw [rectPartialSumLp_def]
  change Tendsto ((fun ab : (ι → ℕ) × (ι → ℕ) ↦
    boxProjSumLp p (fun i ↦ -(ab.1 i : ℤ)) (fun i ↦ (ab.2 i : ℤ)) f) ∘ fun N ↦ (N, N))
    atTop (𝓝 f)
  exact (tendsto_Lp_boxProjSum hp hp_top f).comp (tendsto_id.prodMk tendsto_id)

/-- **Pringsheim $L^p$ seminorm convergence of box Fourier projections** (`1 < p < ∞`). -/
theorem tendsto_eLpNorm_boxProjSum {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) {f : UnitAddTorus ι → ℂ} (hf : MemLp f p volume) :
    Tendsto (fun ab : (ι → ℕ) × (ι → ℕ) ↦
      eLpNorm (fun x ↦ boxProjSum (fun i ↦ -(ab.1 i : ℤ)) (fun i ↦ (ab.2 i : ℤ)) f x - f x)
        p volume) (atTop ×ˢ atTop) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
    (tendsto_Lp_boxProjSum hp hp_top (hf.toLp f))).congr fun ab ↦ eLpNorm_congr_ae ?_
  filter_upwards [coeFn_boxProjSumLp p (fun i ↦ -(ab.1 i : ℤ)) (fun i ↦ (ab.2 i : ℤ))
      (hf.toLp f), hf.coeFn_toLp] with x h1 h2
  simp [h1, h2, boxProjSum_congr_ae _ _ hf.coeFn_toLp x]

/-- **Pringsheim $L^p$ seminorm convergence of rectangular Fourier partial sums**
(`1 < p < ∞`). -/
theorem tendsto_eLpNorm_rectPartialSum {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) {f : UnitAddTorus ι → ℂ} (hf : MemLp f p volume) :
    Tendsto (fun N : ι → ℕ ↦
      eLpNorm (fun x ↦ rectPartialSum N f x - f x) p volume) atTop (𝓝 0) := by
  simp_rw [rectPartialSum_def]
  change Tendsto ((fun ab : (ι → ℕ) × (ι → ℕ) ↦
    eLpNorm (fun x ↦ boxProjSum (fun i ↦ -(ab.1 i : ℤ)) (fun i ↦ (ab.2 i : ℤ)) f x - f x)
      p volume) ∘ fun N ↦ (N, N)) atTop (𝓝 0)
  exact (tendsto_eLpNorm_boxProjSum hp hp_top hf).comp (tendsto_id.prodMk tendsto_id)

/-! ### 6. Non-Vacuity Witnesses and $L^1$ Sharpness Counterexamples -/

/-- Vanishing of `boxProjSum a b f` whenever some coordinate interval `[a i, b i]` is empty. -/
theorem boxProjSum_of_exists_lt {ι : Type*} [Fintype ι] {a b : ι → ℤ}
    (hab : ∃ i, b i < a i) (f : UnitAddTorus ι → ℂ) (x : UnitAddTorus ι) :
    boxProjSum a b f x = 0 := by
  classical
  obtain ⟨i, hi⟩ := hab; rw [boxProjSum_apply]
  have hpi : Fintype.piFinset (fun j ↦ Finset.Icc (a j) (b j)) = ∅ :=
    Fintype.piFinset_eq_empty.mpr ⟨i, Finset.Icc_eq_empty (not_le.mpr hi)⟩
  simp [hpi]

/-- Concrete non-vacuity witness on `UnitAddTorus ι`: `rectPartialSum N` preserves an in-box
Fourier mode `mFourier k₁` while annihilating an out-of-box perturbation `2 * mFourier k₂`. -/
theorem rectPartialSum_mFourier_witness {ι : Type*} [Fintype ι] {N : ι → ℕ}
    {k₁ k₂ : ι → ℤ} (hk₁ : ∀ i, (k₁ i).natAbs ≤ N i) (hk₂ : ∃ i, N i < (k₂ i).natAbs)
    (x : UnitAddTorus ι) :
    rectPartialSum N (fun y ↦ mFourier k₁ y + (2 : ℂ) * mFourier k₂ y) x = mFourier k₁ x := by
  rw [rectPartialSum_apply,
    show (fun y ↦ mFourier k₁ y + (2 : ℂ) * mFourier k₂ y) =
      (mFourier k₁ : UnitAddTorus ι → ℂ) + fun y ↦ (2 : ℂ) * mFourier k₂ y from rfl,
    boxProjSum_add _ _ (integrable_of_continuous_torus (mFourier k₁).continuous)
      (integrable_of_continuous_torus (by fun_prop)), boxProjSum_const_smul]
  change rectPartialSum N (mFourier k₁) x + (2 : ℂ) * rectPartialSum N (mFourier k₂) x = _
  rw [rectPartialSum_mFourier, rectPartialSum_mFourier]; obtain ⟨i₀, hi₀⟩ := hk₂
  simp [hk₁, show ¬ ∀ i, (k₂ i).natAbs ≤ N i from fun h ↦ hi₀.not_ge (h i₀)]

private lemma mFourierCoeff_comp_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (g : UnitAddCircle → ℂ) (k : ι → ℤ) :
    mFourierCoeff (fun x : UnitAddTorus ι ↦ g (x i₀)) k =
      if ∀ j, j ≠ i₀ → k j = 0 then AddCircle.fourierCoeff g (k i₀) else 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    show (fun x : UnitAddTorus ι ↦ mFourier (-k) x • g (x i₀)) =
        fun x ↦ ∏ j : ι, (AddCircle.fourier (-k j) (x j) * if j = i₀ then g (x j) else 1) by
      ext x; simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, smul_eq_mul,
        Finset.prod_mul_distrib]; congr 1
      rw [Finset.prod_eq_single i₀ (fun j _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp,
    show (volume : Measure (UnitAddTorus ι)) =
        Measure.pi fun _ ↦ (volume : Measure UnitAddCircle) from rfl,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun j (y : UnitAddCircle) ↦ AddCircle.fourier (-k j) y * if j = i₀ then g y else 1),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [↓reduceIte, AddCircle.fourierCoeff, smul_eq_mul]
  have hrest : (∏ j ∈ Finset.univ.erase i₀,
      ∫ y : UnitAddCircle, AddCircle.fourier (-k j) y * if j = i₀ then g y else 1) =
      if ∀ j, j ≠ i₀ → k j = 0 then 1 else 0 := by
    by_cases hzero : ∀ j, j ≠ i₀ → k j = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hzero h]
      exact Finset.prod_eq_one fun j hj ↦ by
        have hjne := Finset.ne_of_mem_erase hj
        simp [hjne, hzero j hjne, unitAddCircle_volume_eq_haarAddCircle]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzero]
      push Not at hzero; obtain ⟨j₀, hj₀ne, hj₀⟩ := hzero
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj₀ne, Finset.mem_univ j₀⟩) ?_
      simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hj₀ne, mul_one,
        unitAddCircle_volume_eq_haarAddCircle]
      have hortho := (orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T := 1))) (k j₀) 0
      simpa [ContinuousMap.inner_toLp, AddCircle.fourier_zero, hj₀] using hortho
  rw [hrest]; split_ifs <;> simp [unitAddCircle_volume_eq_haarAddCircle]

/-- **$p = 1$ sharpness for `rectPartialSum`** on any nonempty finite-dimensional torus
`UnitAddTorus ι`: no uniform $L^1$ bound exists for `rectPartialSum N`. -/
theorem not_exists_eLpNorm_one_rectPartialSum_le {ι : Type*} [Fintype ι] [Nonempty ι] :
    ¬ ∃ C : ℝ≥0, ∀ (N : ι → ℕ) (f : UnitAddTorus ι → ℂ), MemLp f 1 volume →
      eLpNorm (rectPartialSum N f) 1 volume ≤ C * eLpNorm f 1 volume := by
  classical
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rintro ⟨C, hC⟩
  refine AddCircle.not_exists_eLpNorm_one_circlePartialSum_le (T := 1) ⟨C, fun g hg n ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let f : UnitAddTorus ι → ℂ := fun x ↦ g (x i₀)
  have heval : MeasurePreserving (Function.eval i₀ : UnitAddTorus ι → UnitAddCircle)
      volume volume := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, unitAddCircle_volume_eq_haarAddCircle]
    exact measurePreserving_eval _ i₀
  have hg_vol : MemLp g 1 volume := by rwa [unitAddCircle_volume_eq_haarAddCircle]
  have hf_mem : MemLp f 1 volume := hg_vol.comp_measurePreserving heval
  have hrect_eq : rectPartialSum (fun _ ↦ n) f =
      fun x ↦ AddCircle.circlePartialSum n g (x i₀) := by
    ext x; rw [rectPartialSum_apply, boxProjSum_apply, AddCircle.circlePartialSum_apply]
    let ι₀ : ℤ → (ι → ℤ) := fun k₀ j ↦ if j = i₀ then k₀ else 0
    have hι₀_inj : Function.Injective ι₀ := fun k₁ k₂ h ↦ by simpa [ι₀] using congrFun h i₀
    let box : Finset (ι → ℤ) := Fintype.piFinset (fun _ : ι ↦ Finset.Icc (-(n : ℤ)) (n : ℤ))
    have hsub : (Finset.Icc (-(n : ℤ)) (n : ℤ)).image ι₀ ⊆ box := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨k₀, hk₀, rfl⟩; rw [Finset.mem_Icc] at hk₀
      simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, ι₀]; intro j; split_ifs <;> omega
    have hvanish : ∀ k ∈ box, k ∉ (Finset.Icc (-(n : ℤ)) (n : ℤ)).image ι₀ →
        mFourierCoeff f k * mFourier k x = 0 := fun k hk hnot ↦ by
      have hne : ¬ ∀ j, j ≠ i₀ → k j = 0 := fun hsupp ↦ hnot (Finset.mem_image.mpr ⟨k i₀, by
        simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hk
        exact Finset.mem_Icc.mpr (hk i₀), by
        ext j; dsimp [ι₀]; split_ifs with hji
        · subst hji; rfl
        · exact (hsupp j hji).symm⟩)
      rw [show f = fun z ↦ g (z i₀) from rfl, mFourierCoeff_comp_eval,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
    rw [← Finset.sum_subset hsub hvanish, Finset.sum_image (fun _ _ _ _ h ↦ hι₀_inj h)]
    refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
    have hk : ∀ j, j ≠ i₀ → ι₀ k₀ j = 0 := fun j hj ↦ by simp [ι₀, hj]
    have hi₀_eq : ι₀ k₀ i₀ = k₀ := by simp [ι₀]
    have hm : mFourier (ι₀ k₀) x = AddCircle.fourier k₀ (x i₀) := by
      simp only [mFourier, ContinuousMap.coe_mk, ι₀,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ↓reduceIte]
      rw [Finset.prod_eq_one fun j hj ↦ by simp [Finset.ne_of_mem_erase hj], mul_one]
    rw [show f = fun z ↦ g (z i₀) from rfl, mFourierCoeff_comp_eval,
      ite_eq_left_iff.mpr fun h ↦ absurd hk h, hi₀_eq, hm, smul_eq_mul, mul_comm]
  have heLp_lhs : eLpNorm (rectPartialSum (fun _ ↦ n) f) 1 volume =
      eLpNorm (AddCircle.circlePartialSum n g) 1 AddCircle.haarAddCircle := by
    rw [hrect_eq, show (fun x : UnitAddTorus ι ↦ AddCircle.circlePartialSum n g (x i₀)) =
        AddCircle.circlePartialSum n g ∘ Function.eval i₀ from rfl,
      eLpNorm_comp_measurePreserving
        (AddCircle.continuous_circlePartialSum n g).aestronglyMeasurable heval,
      unitAddCircle_volume_eq_haarAddCircle]
  have heLp_rhs : eLpNorm f 1 volume = eLpNorm g 1 AddCircle.haarAddCircle := by
    rw [show f = g ∘ Function.eval i₀ from rfl,
      eLpNorm_comp_measurePreserving (by
        rw [unitAddCircle_volume_eq_haarAddCircle]; exact hg.aestronglyMeasurable) heval,
      unitAddCircle_volume_eq_haarAddCircle]
  rw [← heLp_lhs, ← heLp_rhs]; exact hC (fun _ ↦ n) f hf_mem

/-- **$p = 1$ sharpness for `boxProjSum`** on any nonempty finite-dimensional torus
`UnitAddTorus ι`: no uniform $L^1$ bound exists for arbitrary box projections. -/
theorem not_exists_eLpNorm_one_boxProjSum_le {ι : Type*} [Fintype ι] [Nonempty ι] :
    ¬ ∃ C : ℝ≥0, ∀ (a b : ι → ℤ) (f : UnitAddTorus ι → ℂ), MemLp f 1 volume →
      eLpNorm (boxProjSum a b f) 1 volume ≤ C * eLpNorm f 1 volume := by
  rintro ⟨C, hC⟩
  exact not_exists_eLpNorm_one_rectPartialSum_le (ι := ι)
    ⟨C, fun N f hf ↦ by rw [rectPartialSum_def]; exact hC _ _ f hf⟩

end UnitAddTorus
