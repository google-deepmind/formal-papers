module

public import PaperLib.MeasureTheory.Function.SymmetricRearrangement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement
public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Convergence

import PaperLib.MeasureTheory.Function.RieszRearrangement1D
import PaperLib.MeasureTheory.Function.SteinerFamilyConvergence
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# The $n$-Dimensional Riesz Rearrangement Inequality

Unconditional proof under standard Lean axioms of the $n$-dimensional Riesz rearrangement
inequality on any
finite-dimensional real inner product space `E` (including `EuclideanSpace ℝ (Fin n)` and `ℝ`),
for both measurable sets and nonnegative a.e.-measurable functions:

$$\int_E \int_E f(x)\,g(x - y)\,h(y)\,dy\,dx
  \le \int_E \int_E f^*(x)\,g^*(x - y)\,h^*(y)\,dy\,dx.$$

1. **Steiner symmetrization monotonicity**: Orthogonal line coordinates split the triple integral
   into 1D slices, where `lintegral_indicator_riesz_1d` yields monotonicity along every unit
   direction (`lintegral_indicator_riesz_le_steinerSymmetrization`,
   `lintegral_indicator_riesz_le_iterateSteinerSymmetrization`).
2. **Simultaneous convergence & set Riesz inequality**: Combining $L^1$ continuity with
   `exists_tendsto_volume_iterateSteinerSymmetrization_triple` yields
   `lintegral_indicator_riesz_le_symmetrizedBall` and `lintegral_indicator_riesz_le_ball`
   (including `[Subsingleton E]` and infinite-measure sets).
3. **Functional Riesz inequality, radial self-rearrangement, and Bochner forms**: Three-function
   layer cake proves `lintegral_riesz_le_schwarzRearrangement`, pointwise radial self-rearrangement
   `schwarzRearrangement_eq_of_radial_antitone`, and Bochner specializations
   `integral_riesz_le_schwarzRearrangement` and `integral_riesz_symmetric_kernel_le`, together with
   strict-inequality and positive equality witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `MeasureTheory.lintegral_indicator_riesz_le_steinerSymmetrization`,
  `MeasureTheory.lintegral_indicator_riesz_le_iterateSteinerSymmetrization`,
  `MeasureTheory.lintegral_indicator_riesz_le_symmetrizedBall`,
  `MeasureTheory.lintegral_indicator_riesz_le_ball`,
  `MeasureTheory.lintegral_riesz_le_schwarzRearrangement`,
  `MeasureTheory.schwarzRearrangement_eq_of_radial_antitone`,
  `MeasureTheory.integral_riesz_le_schwarzRearrangement`,
  `MeasureTheory.integral_riesz_symmetric_kernel_le`,
  `MeasureTheory.exists_lintegral_indicator_riesz_fin2_strict`,
  `MeasureTheory.exists_pos_lintegral_indicator_riesz_fin2_eq`.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set TauCeti Topology
open scoped ENNReal symmDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-! ### Elementary identities and bounds for the Riesz triple integral of sets -/

private abbrev rieszSet (A B C : Set E) : ℝ≥0∞ :=
  ∫⁻ x : E, ∫⁻ y : E, A.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y

private lemma rieszSet_congr_ae {A₁ A₂ B₁ B₂ C₁ C₂ : Set E}
    (hA : A₁ =ᵐ[volume] A₂) (hB : B₁ =ᵐ[volume] B₂) (hC : C₁ =ᵐ[volume] C₂) :
    rieszSet A₁ B₁ C₁ = rieszSet A₂ B₂ C₂ := by
  have hind : ∀ {S₁ S₂ : Set E}, S₁ =ᵐ[volume] S₂ →
      S₁.indicator (1 : E → ℝ≥0∞) =ᵐ[volume] S₂.indicator 1 := fun {S₁ S₂} hS ↦
    hS.mono fun z hz ↦ by
      by_cases h : z ∈ S₁ <;> simp [h, ← hz]
  refine lintegral_congr_ae ?_; filter_upwards [hind hA] with x hAx
  refine lintegral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure E)
    x).quasiMeasurePreserving.ae_eq_comp (hind hB), hind hC] with y hyB hyC
  simp only [Function.comp_apply] at hyB; rw [hAx, hyB, hyC]

private lemma rieszSet_mono {A₁ A₂ B₁ B₂ C₁ C₂ : Set E}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hC : C₁ ⊆ C₂) :
    rieszSet A₁ B₁ C₁ ≤ rieszSet A₂ B₂ C₂ :=
  lintegral_mono fun x ↦ lintegral_mono fun y ↦
    mul_le_mul' (mul_le_mul' (Set.indicator_le_indicator_of_subset hA (fun _ ↦ zero_le) x)
      (Set.indicator_le_indicator_of_subset hB (fun _ ↦ zero_le) (x - y)))
      (Set.indicator_le_indicator_of_subset hC (fun _ ↦ zero_le) y)

private lemma rieszSet_symm_swap {A B C : Set E} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    rieszSet A B C = rieszSet C (Neg.neg ⁻¹' B) A := by
  have hm : Measurable fun p : E × E ↦ A.indicator (1 : E → ℝ≥0∞) p.1 *
      B.indicator 1 (p.1 - p.2) * C.indicator 1 p.2 :=
    (((measurable_const.indicator hA).comp measurable_fst).mul
      ((measurable_const.indicator hB).comp (measurable_fst.sub measurable_snd))).mul
      ((measurable_const.indicator hC).comp measurable_snd)
  rw [rieszSet, lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
  rw [show B.indicator (1 : E → ℝ≥0∞) (x - y) = (Neg.neg ⁻¹' B).indicator 1 (y - x) by
    rw [← neg_sub y x]; rfl]; ring

private lemma rieszSet_symm_mid {A B C : Set E} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    rieszSet A B C = rieszSet B A (Neg.neg ⁻¹' C) := by
  have hsh : rieszSet A B C = ∫⁻ x : E, ∫⁻ u : E, B.indicator (1 : E → ℝ≥0∞) u *
      A.indicator 1 x * (Neg.neg ⁻¹' C).indicator 1 (u - x) := by
    refine lintegral_congr fun x ↦ ?_; rw [← lintegral_sub_left_eq_self _ x]
    refine lintegral_congr fun u ↦ ?_
    rw [sub_sub_cancel, show C.indicator (1 : E → ℝ≥0∞) (x - u) =
      (Neg.neg ⁻¹' C).indicator 1 (u - x) by rw [← neg_sub u x]; rfl]; ring
  have hm : Measurable fun p : E × E ↦ B.indicator (1 : E → ℝ≥0∞) p.2 *
      A.indicator 1 p.1 * (Neg.neg ⁻¹' C).indicator 1 (p.2 - p.1) :=
    (((measurable_const.indicator hB).comp measurable_snd).mul
      ((measurable_const.indicator hA).comp measurable_fst)).mul
      ((measurable_const.indicator (measurable_neg hC)).comp (measurable_snd.sub measurable_fst))
  rw [hsh, lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun u ↦ ?_; rw [← lintegral_sub_left_eq_self _ u]
  exact lintegral_congr fun y ↦ by rw [sub_sub_cancel]

private lemma rieszSet_univ_right {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    rieszSet A B univ = volume A * volume B := by
  have heq : rieszSet A B univ = ∫⁻ x in A, ∫⁻ y : E, B.indicator 1 (x - y) := by
    rw [rieszSet, ← lintegral_indicator hA]
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
  rw [heq]
  simp_rw [lintegral_sub_left_eq_self (B.indicator (1 : E → ℝ≥0∞)),
    lintegral_indicator_one hB, setLIntegral_const, mul_comm]

private lemma rieszSet_univ_left {B C : Set E} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    rieszSet univ B C = volume B * volume C := by
  rw [rieszSet_symm_swap MeasurableSet.univ hB hC, rieszSet_univ_right hC (measurable_neg hB),
    (Measure.measurePreserving_neg (volume : Measure E)).measure_preimage hB.nullMeasurableSet,
    mul_comm]

private lemma rieszSet_univ_mid {A C : Set E} (hA : MeasurableSet A) (hC : MeasurableSet C) :
    rieszSet A univ C = volume A * volume C := by
  rw [rieszSet_symm_mid hA MeasurableSet.univ hC, rieszSet_univ_left hA (measurable_neg hC),
    (Measure.measurePreserving_neg (volume : Measure E)).measure_preimage hC.nullMeasurableSet]

private lemma rieszSet_le_add_first {A A' B C : Set E}
    (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    rieszSet A B C ≤ rieszSet A' B C + volume (A ∆ A') * volume C := by
  have hsplit : ∀ x y : E,
      A.indicator (1 : E → ℝ≥0∞) x * B.indicator 1 (x - y) * C.indicator 1 y ≤
        A'.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y +
          (A \ A').indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y := fun x y ↦ by
    by_cases hx : x ∈ A <;> by_cases hx' : x ∈ A' <;> simp [hx, hx']
  have hm1 : Measurable fun x : E ↦
      ∫⁻ y, A'.indicator (1 : E → ℝ≥0∞) x * B.indicator 1 (x - y) * C.indicator 1 y :=
    Measurable.lintegral_prod_right'
      ((((measurable_const.indicator hA').comp measurable_fst).mul
        ((measurable_const.indicator hB).comp (measurable_fst.sub measurable_snd))).mul
        ((measurable_const.indicator hC).comp measurable_snd))
  have hle : rieszSet A B C ≤ rieszSet A' B C + rieszSet (A \ A') B C := by
    calc rieszSet A B C
        ≤ ∫⁻ x, ((∫⁻ y, A'.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y) +
            ∫⁻ y, (A \ A').indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y) := by
          refine lintegral_mono fun x ↦ ?_; rw [← lintegral_add_left]
          · exact lintegral_mono (hsplit x)
          · exact (((measurable_const.indicator hA').comp measurable_const).mul
              ((measurable_const.indicator hB).comp (measurable_const.sub measurable_id))).mul
              (measurable_const.indicator hC)
      _ = rieszSet A' B C + rieszSet (A \ A') B C := lintegral_add_left hm1 _
  have hdiff : rieszSet (A \ A') B C ≤ volume (A \ A') * volume C :=
    (rieszSet_mono Subset.rfl (subset_univ B) Subset.rfl).trans_eq
      (rieszSet_univ_mid (hA.diff hA') hC)
  exact hle.trans (add_le_add_right
    (hdiff.trans (mul_le_mul_left (measure_mono subset_union_left) _)) _)

private lemma rieszSet_le_add_symmDiff {A A' B B' C C' : Set E}
    (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hB : MeasurableSet B) (hB' : MeasurableSet B')
    (hC : MeasurableSet C) (hC' : MeasurableSet C') :
    rieszSet A B C ≤ rieszSet A' B' C' +
      volume (A ∆ A') * volume C + volume (B ∆ B') * volume C +
      volume (C ∆ C') * volume A' := by
  have h1 := rieszSet_le_add_first hA hA' hB hC
  have h2 : rieszSet A' B C ≤ rieszSet A' B' C + volume (B ∆ B') * volume C := by
    rw [rieszSet_symm_mid hA' hB hC, rieszSet_symm_mid hA' hB' hC]
    have h := rieszSet_le_add_first hB hB' hA' (measurable_neg hC)
    rwa [(Measure.measurePreserving_neg (volume : Measure E)).measure_preimage
      hC.nullMeasurableSet] at h
  have h3 : rieszSet A' B' C ≤ rieszSet A' B' C' + volume (C ∆ C') * volume A' := by
    rw [rieszSet_symm_swap hA' hB' hC, rieszSet_symm_swap hA' hB' hC']
    exact rieszSet_le_add_first hC hC' (measurable_neg hB') hA'
  calc rieszSet A B C
      ≤ rieszSet A' B C + volume (A ∆ A') * volume C := h1
    _ ≤ (rieszSet A' B' C + volume (B ∆ B') * volume C) + volume (A ∆ A') * volume C :=
        add_le_add_left h2 _
    _ ≤ ((rieszSet A' B' C' + volume (C ∆ C') * volume A') + volume (B ∆ B') * volume C) +
          volume (A ∆ A') * volume C := add_le_add_left (add_le_add_left h3 _) _
    _ = rieszSet A' B' C' + volume (A ∆ A') * volume C + volume (B ∆ B') * volume C +
          volume (C ∆ C') * volume A' := by ac_rfl

/-! ### Steiner symmetrization increases the Riesz triple integral -/

private lemma rieszSet_eq_lintegral_slices (e : E) (he : ‖e‖ = 1) {A B C : Set E}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    rieszSet A B C =
      ∫⁻ y₁ : (ℝ ∙ e)ᗮ, ∫⁻ y₂ : (ℝ ∙ e)ᗮ,
        ∫⁻ t : ℝ, ∫⁻ s : ℝ,
          ({u : ℝ | (y₁ : E) + u • e ∈ A}).indicator 1 t *
          ({u : ℝ | ((y₁ - y₂ : (ℝ ∙ e)ᗮ) : E) + u • e ∈ B}).indicator 1 (t - s) *
          ({u : ℝ | (y₂ : E) + u • e ∈ C}).indicator 1 s := by
  have hm_xy : Measurable fun p : E × E ↦
      A.indicator (1 : E → ℝ≥0∞) p.1 * B.indicator 1 (p.1 - p.2) * C.indicator 1 p.2 :=
    (((measurable_const.indicator hA).comp measurable_fst).mul
      ((measurable_const.indicator hB).comp (measurable_fst.sub measurable_snd))).mul
      ((measurable_const.indicator hC).comp measurable_snd)
  rw [rieszSet, lintegral_eq_lintegral_lintegral_line e he
    (Measurable.lintegral_prod_right' hm_xy).aemeasurable]
  refine lintegral_congr fun y₁ ↦ ?_
  have hinner : ∀ t : ℝ,
      (∫⁻ y : E, A.indicator (1 : E → ℝ≥0∞) ((y₁ : E) + t • e) *
          B.indicator 1 (((y₁ : E) + t • e) - y) * C.indicator 1 y) =
        ∫⁻ y₂ : (ℝ ∙ e)ᗮ, ∫⁻ s : ℝ,
          A.indicator 1 ((y₁ : E) + t • e) *
          B.indicator 1 (((y₁ : E) + t • e) - ((y₂ : E) + s • e)) *
          C.indicator 1 ((y₂ : E) + s • e) := fun t ↦
    lintegral_eq_lintegral_lintegral_line e he
      (hm_xy.comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [hinner]
  have hm_ts : Measurable fun p : (ℝ × (ℝ ∙ e)ᗮ) × ℝ ↦
      A.indicator (1 : E → ℝ≥0∞) ((y₁ : E) + p.1.1 • e) *
      B.indicator 1 (((y₁ : E) + p.1.1 • e) - ((p.1.2 : E) + p.2 • e)) *
      C.indicator 1 ((p.1.2 : E) + p.2 • e) := by
    have h1 : Measurable fun p : (ℝ × (ℝ ∙ e)ᗮ) × ℝ ↦ (y₁ : E) + p.1.1 • e :=
      measurable_const.add ((measurable_fst.comp measurable_fst).smul_const e)
    have h2 : Measurable fun p : (ℝ × (ℝ ∙ e)ᗮ) × ℝ ↦ (p.1.2 : E) + p.2 • e :=
      (continuous_subtypeVal.measurable.comp (measurable_snd.comp measurable_fst)).add
        (measurable_snd.smul_const e)
    exact (((measurable_const.indicator hA).comp h1).mul
      ((measurable_const.indicator hB).comp (h1.sub h2))).mul
      ((measurable_const.indicator hC).comp h2)
  rw [lintegral_lintegral_swap (Measurable.lintegral_prod_right' hm_ts).aemeasurable]
  refine lintegral_congr fun y₂ ↦ lintegral_congr fun t ↦ lintegral_congr fun s ↦ ?_
  have hsub : ((y₁ : E) + t • e) - ((y₂ : E) + s • e) =
      ((y₁ - y₂ : (ℝ ∙ e)ᗮ) : E) + (t - s) • e := by
    rw [Submodule.coe_sub, sub_smul]; abel
  rw [hsub]; rfl

/-- **Single Steiner symmetrization increases the Riesz triple integral**: for any unit vector
`e : E` and any three null-measurable sets `A, B, C : Set E`, Steiner symmetrization along `e`
can only increase the Riesz triple convolution integral. -/
theorem lintegral_indicator_riesz_le_steinerSymmetrization (e : E) (he : ‖e‖ = 1)
    {A B C : Set E} (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    (hC : NullMeasurableSet C volume) :
    ∫⁻ x : E, ∫⁻ y : E, A.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y ≤
      ∫⁻ x : E, ∫⁻ y : E,
        (TauCeti.steinerSymmetrization e he A).indicator 1 x *
        (TauCeti.steinerSymmetrization e he B).indicator 1 (x - y) *
        (TauCeti.steinerSymmetrization e he C).indicator 1 y := by
  obtain ⟨A₀, -, hA₀m, hA₀eq⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨B₀, -, hB₀m, hB₀eq⟩ := hB.exists_measurable_subset_ae_eq
  obtain ⟨C₀, -, hC₀m, hC₀eq⟩ := hC.exists_measurable_subset_ae_eq
  change rieszSet A B C ≤ rieszSet _ _ _
  rw [rieszSet_congr_ae hA₀eq.symm hB₀eq.symm hC₀eq.symm,
    rieszSet_congr_ae (steinerSymmetrization_ae_eq e he hA₀eq.symm)
      (steinerSymmetrization_ae_eq e he hB₀eq.symm)
      (steinerSymmetrization_ae_eq e he hC₀eq.symm),
    rieszSet_eq_lintegral_slices e he hA₀m hB₀m hC₀m,
    rieszSet_eq_lintegral_slices e he
      (measurableSet_steinerSymmetrization e he hA₀m)
      (measurableSet_steinerSymmetrization e he hB₀m)
      (measurableSet_steinerSymmetrization e he hC₀m)]
  refine lintegral_mono fun y₁ ↦ lintegral_mono fun y₂ ↦ ?_
  simp_rw [lineSection_steinerSymmetrization]
  have hsec : ∀ {S : Set E} (y : E), MeasurableSet S →
      NullMeasurableSet {u : ℝ | y + u • e ∈ S} volume := fun y hS ↦
    (hS.preimage (continuous_const.add (continuous_id.smul continuous_const)).measurable)
      |>.nullMeasurableSet
  exact lintegral_indicator_riesz_1d (hsec y₁ hA₀m)
    (hsec (y₁ - y₂ : (ℝ ∙ e)ᗮ) hB₀m) (hsec y₂ hC₀m)

/-- **Iterated Steiner symmetrization increases the Riesz triple integral**: for any sequence of
unit vectors `e : ℕ → E`, any `n : ℕ`, and any three null-measurable sets `A, B, C : Set E`,
applying `n` successive Steiner symmetrizations can only increase the Riesz triple integral. -/
theorem lintegral_indicator_riesz_le_iterateSteinerSymmetrization
    (e : ℕ → E) (he : ∀ k, ‖e k‖ = 1) {A B C : Set E}
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    (hC : NullMeasurableSet C volume) (n : ℕ) :
    ∫⁻ x : E, ∫⁻ y : E, A.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y ≤
      ∫⁻ x : E, ∫⁻ y : E,
        (TauCeti.iterateSteinerSymmetrization e he A n).indicator 1 x *
        (TauCeti.iterateSteinerSymmetrization e he B n).indicator 1 (x - y) *
        (TauCeti.iterateSteinerSymmetrization e he C n).indicator 1 y := by
  induction n with
  | zero => simp only [iterateSteinerSymmetrization_zero]; exact le_rfl
  | succ n ih =>
    simp only [iterateSteinerSymmetrization_succ]
    exact ih.trans (lintegral_indicator_riesz_le_steinerSymmetrization (e n) (he n)
      (nullMeasurableSet_iterateSteinerSymmetrization e he hA n)
      (nullMeasurableSet_iterateSteinerSymmetrization e he hB n)
      (nullMeasurableSet_iterateSteinerSymmetrization e he hC n))

/-! ### Unconditional $n$-Dimensional Riesz Rearrangement Inequality for Sets -/

private lemma lintegral_indicator_riesz_le_symmetrizedBall_finite [Nontrivial E]
    {A B C : Set E} (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    (hC : NullMeasurableSet C volume)
    (hAfin : volume A ≠ ∞) (hBfin : volume B ≠ ∞) (hCfin : volume C ≠ ∞) :
    rieszSet A B C ≤
      rieszSet (symmetrizedBall volume A) (symmetrizedBall volume B)
        (symmetrizedBall volume C) := by
  obtain ⟨rA, rB, rC, hrA, hrB, hrC, e, he, hlimA, hlimB, hlimC⟩ :=
    exists_tendsto_volume_iterateSteinerSymmetrization_triple hA hB hC hAfin hBfin hCfin
  rw [symmetrizedBall_eq_ball_of_measure_ball_eq volume hrA,
    symmetrizedBall_eq_ball_of_measure_ball_eq volume hrB,
    symmetrizedBall_eq_ball_of_measure_ball_eq volume hrC]
  have hstep : ∀ n : ℕ, rieszSet A B C ≤
      rieszSet (ball (0 : E) rA) (ball (0 : E) rB) (ball (0 : E) rC) +
        volume (iterateSteinerSymmetrization e he A n ∆ ball (0 : E) rA) * volume C +
        volume (iterateSteinerSymmetrization e he B n ∆ ball (0 : E) rB) * volume C +
        volume (iterateSteinerSymmetrization e he C n ∆ ball (0 : E) rC) * volume A := by
    intro n
    obtain ⟨A₀, -, hA₀m, hA₀eq⟩ :=
      (nullMeasurableSet_iterateSteinerSymmetrization e he hA n).exists_measurable_subset_ae_eq
    obtain ⟨B₀, -, hB₀m, hB₀eq⟩ :=
      (nullMeasurableSet_iterateSteinerSymmetrization e he hB n).exists_measurable_subset_ae_eq
    obtain ⟨C₀, -, hC₀m, hC₀eq⟩ :=
      (nullMeasurableSet_iterateSteinerSymmetrization e he hC n).exists_measurable_subset_ae_eq
    have h1 : rieszSet A B C ≤ rieszSet A₀ B₀ C₀ := by
      rw [← rieszSet_congr_ae hA₀eq.symm hB₀eq.symm hC₀eq.symm]
      exact lintegral_indicator_riesz_le_iterateSteinerSymmetrization e he hA hB hC n
    have h2 := rieszSet_le_add_symmDiff hA₀m (measurableSet_ball (x := (0 : E)) (ε := rA))
      hB₀m (measurableSet_ball (x := (0 : E)) (ε := rB))
      hC₀m (measurableSet_ball (x := (0 : E)) (ε := rC))
    rw [measure_congr (hA₀eq.symmDiff EventuallyEqSet.rfl),
      measure_congr (hB₀eq.symmDiff EventuallyEqSet.rfl),
      measure_congr (hC₀eq.symmDiff EventuallyEqSet.rfl),
      measure_congr hC₀eq, volume_iterateSteinerSymmetrization e he hC n, hrA] at h2
    exact h1.trans h2
  refine ge_of_tendsto' (x := atTop) ?_ hstep
  simpa only [zero_mul, add_zero] using
    (((ENNReal.Tendsto.mul_const hlimA (Or.inr hCfin)).const_add
      (rieszSet (ball (0 : E) rA) (ball (0 : E) rB) (ball (0 : E) rC))).add
      (ENNReal.Tendsto.mul_const hlimB (Or.inr hCfin))).add
      (ENNReal.Tendsto.mul_const hlimC (Or.inr hAfin))

/-- **Unconditional $n$-dimensional Riesz rearrangement inequality for sets**: for any three
null-measurable sets `A, B, C : Set E` in a finite-dimensional real inner product space `E`,
replacing each set by its symmetrized ball `symmetrizedBall volume ·` can only increase the
triple convolution integral. -/
theorem lintegral_indicator_riesz_le_symmetrizedBall {A B C : Set E}
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    (hC : NullMeasurableSet C volume) :
    ∫⁻ x : E, ∫⁻ y : E, A.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y ≤
      ∫⁻ x : E, ∫⁻ y : E,
        (symmetrizedBall volume A).indicator 1 x *
        (symmetrizedBall volume B).indicator 1 (x - y) *
        (symmetrizedBall volume C).indicator 1 y := by
  change rieszSet A B C ≤ rieszSet _ _ _
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hsymm : ∀ S : Set E, symmetrizedBall volume S = S := fun S ↦ by
      ext x
      rw [mem_symmetrizedBall_iff, norm_of_subsingleton, ball_zero, measure_empty]
      refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero h.ne'
        rwa [Subsingleton.elim x y]
      · rw [Subsingleton.eq_univ_of_nonempty (s := S) ⟨x, hx⟩]
        exact isOpen_univ.measure_pos volume univ_nonempty
    rw [hsymm A, hsymm B, hsymm C]
  · obtain ⟨A₀, -, hA₀m, hA₀eq⟩ := hA.exists_measurable_subset_ae_eq
    obtain ⟨B₀, -, hB₀m, hB₀eq⟩ := hB.exists_measurable_subset_ae_eq
    obtain ⟨C₀, -, hC₀m, hC₀eq⟩ := hC.exists_measurable_subset_ae_eq
    have hvolA : volume A₀ = volume A := measure_congr hA₀eq
    have hvolB : volume B₀ = volume B := measure_congr hB₀eq
    have hvolC : volume C₀ = volume C := measure_congr hC₀eq
    rw [rieszSet_congr_ae hA₀eq.symm hB₀eq.symm hC₀eq.symm]
    by_cases hAtop : volume A = ∞
    · rw [symmetrizedBall_eq_univ_of_measure_eq_top volume hAtop,
        rieszSet_univ_left (measurableSet_symmetrizedBall volume B)
          (measurableSet_symmetrizedBall volume C),
        measure_symmetrizedBall, measure_symmetrizedBall, ← hvolB, ← hvolC]
      exact (rieszSet_mono (subset_univ A₀) Subset.rfl Subset.rfl).trans_eq
        (rieszSet_univ_left hB₀m hC₀m)
    · by_cases hBtop : volume B = ∞
      · rw [symmetrizedBall_eq_univ_of_measure_eq_top volume hBtop,
          rieszSet_univ_mid (measurableSet_symmetrizedBall volume A)
            (measurableSet_symmetrizedBall volume C),
          measure_symmetrizedBall, measure_symmetrizedBall, ← hvolA, ← hvolC]
        exact (rieszSet_mono Subset.rfl (subset_univ B₀) Subset.rfl).trans_eq
          (rieszSet_univ_mid hA₀m hC₀m)
      · by_cases hCtop : volume C = ∞
        · rw [symmetrizedBall_eq_univ_of_measure_eq_top volume hCtop,
            rieszSet_univ_right (measurableSet_symmetrizedBall volume A)
              (measurableSet_symmetrizedBall volume B),
            measure_symmetrizedBall, measure_symmetrizedBall, ← hvolA, ← hvolB]
          exact (rieszSet_mono Subset.rfl Subset.rfl (subset_univ C₀)).trans_eq
            (rieszSet_univ_right hA₀m hB₀m)
        · rw [rieszSet_congr_ae hA₀eq hB₀eq hC₀eq]
          exact lintegral_indicator_riesz_le_symmetrizedBall_finite hA hB hC hAtop hBtop hCtop

/-- **Centered-ball formulation of the $n$-dimensional set Riesz rearrangement inequality**: if
centered open balls `ball 0 rA`, `ball 0 rB`, `ball 0 rC` have the same volumes as `A`, `B`, `C`,
then the Riesz triple integral of `(A, B, C)` is bounded by that of the three centered balls. -/
theorem lintegral_indicator_riesz_le_ball {A B C : Set E}
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    (hC : NullMeasurableSet C volume)
    {rA rB rC : ℝ} (hrA : volume (Metric.ball (0 : E) rA) = volume A)
    (hrB : volume (Metric.ball (0 : E) rB) = volume B)
    (hrC : volume (Metric.ball (0 : E) rC) = volume C) :
    ∫⁻ x : E, ∫⁻ y : E, A.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y ≤
      ∫⁻ x : E, ∫⁻ y : E,
        (Metric.ball (0 : E) rA).indicator 1 x *
        (Metric.ball (0 : E) rB).indicator 1 (x - y) *
        (Metric.ball (0 : E) rC).indicator 1 y := by
  have h := lintegral_indicator_riesz_le_symmetrizedBall hA hB hC
  rwa [symmetrizedBall_eq_ball_of_measure_ball_eq volume hrA,
    symmetrizedBall_eq_ball_of_measure_ball_eq volume hrB,
    symmetrizedBall_eq_ball_of_measure_ball_eq volume hrC] at h

/-! ### Unconditional $n$-Dimensional Functional Riesz Rearrangement Inequality -/

private lemma lintegral_triple_eq_layerCake_E {f g h : E → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ x : E, ∫⁻ y : E, f x * g (x - y) * h y) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        rieszSet {x | ENNReal.ofReal r < f x}
          {z | ENNReal.ofReal s < g z} {y | ENNReal.ofReal t < h y} := by
  let μI : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let ind (a : ℝ≥0∞) (u : ℝ) : ℝ≥0∞ := ({v | ENNReal.ofReal v < a}).indicator 1 u
  have hm_ic : ∀ {α : Type _} [MeasurableSpace α] {u : α → ℝ} {v : α → ℝ≥0∞},
      Measurable u → Measurable v → Measurable fun a ↦ ind (v a) (u a) := by
    intro _ _ u v hu hv
    rw [show (fun a ↦ ind (v a) (u a)) = {a | ENNReal.ofReal (u a) < v a}.indicator 1 from
      funext fun a ↦ by simp only [ind, Set.indicator, Pi.one_apply, mem_ofPred_eq]]
    exact measurable_const.indicator (measurableSet_lt (ENNReal.measurable_ofReal.comp hu) hv)
  have hmi : ∀ a : ℝ≥0∞, Measurable (ind a) := fun a ↦
    measurable_const.indicator
      (measurableSet_lt ENNReal.measurable_ofReal (measurable_const (a := a)))
  have hlayer : ∀ a : ℝ≥0∞, a = ∫⁻ r, ind a r ∂μI := fun a ↦ by
    have hm := measurableSet_lt ENNReal.measurable_ofReal (measurable_const (a := a))
    rw [lintegral_indicator_one hm, Measure.restrict_apply hm]
    rcases eq_or_ne a ∞ with rfl | ha
    · rw [show {u : ℝ | ENNReal.ofReal u < ∞} ∩ Ioi (0 : ℝ) = Ioi 0 by ext; simp,
        Real.volume_Ioi]
    · rw [show {u : ℝ | ENNReal.ofReal u < a} ∩ Ioi (0 : ℝ) = Ioo 0 a.toReal by
        ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le ha).1 h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le ha).2 h2, h1⟩⟩,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]
  let F : (E × E) × (ℝ × ℝ × ℝ) → ℝ≥0∞ := fun q ↦
    ind (f q.1.1) q.2.1 * ind (g (q.1.1 - q.1.2)) q.2.2.1 * ind (h q.1.2) q.2.2.2
  have hFm : Measurable F :=
    ((hm_ic (measurable_fst.comp measurable_snd) (hf.comp (measurable_fst.comp measurable_fst))).mul
      (hm_ic (measurable_fst.comp (measurable_snd.comp measurable_snd))
        (hg.comp ((measurable_fst.comp measurable_fst).sub
          (measurable_snd.comp measurable_fst))))).mul
      (hm_ic (measurable_snd.comp (measurable_snd.comp measurable_snd))
        (hh.comp (measurable_snd.comp measurable_fst)))
  let νxy : Measure (E × E) := volume.prod volume
  have hpoint : ∀ xy : E × E, f xy.1 * g (xy.1 - xy.2) * h xy.2 =
      ∫⁻ rst, F (xy, rst) ∂(μI.prod (μI.prod μI)) := fun ⟨x, y⟩ ↦ by
    have hmr : Measurable fun rst ↦ F ((x, y), rst) :=
      hFm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hmr.aemeasurable]
    simp_rw [show ∀ r : ℝ, (∫⁻ st : ℝ × ℝ, F ((x, y), (r, st)) ∂(μI.prod μI)) =
      ∫⁻ s, ∫⁻ t, F ((x, y), (r, s, t)) ∂μI ∂μI from fun _ ↦
        lintegral_prod _ (hmr.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    rw [mul_assoc, hlayer (f x), hlayer (g (x - y)), hlayer (h y),
      ← lintegral_mul_const _ (hmi _)]
    refine lintegral_congr fun _ ↦ ?_
    rw [← lintegral_mul_const _ (hmi _), ← lintegral_const_mul _ ((hmi _).mul_const _)]
    exact lintegral_congr fun _ ↦ by rw [← mul_assoc, ← lintegral_const_mul _ (hmi _)]
  have hLHS : (∫⁻ x : E, ∫⁻ y : E, f x * g (x - y) * h y) =
      ∫⁻ xy : E × E, f xy.1 * g (xy.1 - xy.2) * h xy.2 ∂νxy :=
    (lintegral_prod _ (((hf.comp measurable_fst).mul
      (hg.comp (measurable_fst.sub measurable_snd))).mul
      (hh.comp measurable_snd)).aemeasurable).symm
  have hInt : Measurable fun rst ↦ ∫⁻ xy : E × E, F (xy, rst) ∂νxy :=
    Measurable.lintegral_prod_right' (hFm.comp measurable_swap)
  rw [hLHS, lintegral_congr hpoint, lintegral_lintegral_swap hFm.aemeasurable,
    lintegral_prod _ hInt.aemeasurable]
  refine lintegral_congr fun r ↦ ?_
  rw [lintegral_prod (f := fun st : ℝ × ℝ ↦ ∫⁻ xy : E × E, F (xy, (r, st)) ∂νxy)
    (hInt.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  refine lintegral_congr fun s ↦ lintegral_congr fun t ↦ ?_
  rw [lintegral_prod (f := fun xy : E × E ↦ F (xy, (r, s, t)))
    (hFm.comp (measurable_id.prodMk measurable_const)).aemeasurable]
  exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by
    simp only [F, ind, Set.indicator, Pi.one_apply, mem_ofPred_eq]

/-- **Unconditional $n$-dimensional Riesz rearrangement inequality for functions**: for any three
nonnegative a.e.-measurable functions `f, g, h : E → ℝ≥0∞` on a finite-dimensional real
inner product space `E`, replacing each function by its symmetric decreasing (Schwarz)
rearrangement can only increase the triple convolution integral. -/
theorem lintegral_riesz_le_schwarzRearrangement {f g h : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) (hh : AEMeasurable h volume) :
    ∫⁻ x : E, ∫⁻ y : E, f x * g (x - y) * h y ≤
      ∫⁻ x : E, ∫⁻ y : E,
        TauCeti.schwarzRearrangement volume f x *
        TauCeti.schwarzRearrangement volume g (x - y) *
        TauCeti.schwarzRearrangement volume h y := by
  let F := hf.mk f
  let G := hg.mk g
  let H := hh.mk h
  have hLHS : (∫⁻ x : E, ∫⁻ y : E, f x * g (x - y) * h y) =
      ∫⁻ x : E, ∫⁻ y : E, F x * G (x - y) * H y := by
    refine lintegral_congr_ae ?_
    filter_upwards [hf.ae_eq_mk] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure E)
      x).quasiMeasurePreserving.ae_eq_comp hg.ae_eq_mk, hh.ae_eq_mk] with y hyG hyH
    simp only [Function.comp_apply] at hyG
    rw [hx, hyG, hyH]
  rw [hLHS, TauCeti.schwarzRearrangement_congr_ae volume hf.ae_eq_mk,
    TauCeti.schwarzRearrangement_congr_ae volume hg.ae_eq_mk,
    TauCeti.schwarzRearrangement_congr_ae volume hh.ae_eq_mk,
    lintegral_triple_eq_layerCake_E hf.measurable_mk hg.measurable_mk hh.measurable_mk,
    lintegral_triple_eq_layerCake_E (TauCeti.measurable_schwarzRearrangement volume F)
      (TauCeti.measurable_schwarzRearrangement volume G)
      (TauCeti.measurable_schwarzRearrangement volume H)]
  refine setLIntegral_mono' measurableSet_Ioi fun r _ ↦
    setLIntegral_mono' measurableSet_Ioi fun s _ ↦
      setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  rw [TauCeti.setOf_lt_schwarzRearrangement volume F,
    TauCeti.setOf_lt_schwarzRearrangement volume G,
    TauCeti.setOf_lt_schwarzRearrangement volume H,
    ← symmetrizedBall_def, ← symmetrizedBall_def, ← symmetrizedBall_def]
  exact lintegral_indicator_riesz_le_symmetrizedBall
    (measurableSet_lt measurable_const hf.measurable_mk).nullMeasurableSet
    (measurableSet_lt measurable_const hg.measurable_mk).nullMeasurableSet
    (measurableSet_lt measurable_const hh.measurable_mk).nullMeasurableSet

/-! ### Self-rearrangement of continuous radially nonincreasing functions -/

/-- **Exact pointwise self-rearrangement of continuous radially nonincreasing functions**: on a
nontrivial finite-dimensional real inner product space `E`, if `J : E → ℝ` is continuous and
radially nonincreasing (`‖x‖ ≤ ‖y‖ → J y ≤ J x`), then
`TauCeti.schwarzRearrangement volume (fun x ↦ ENNReal.ofReal (J x)) x = ENNReal.ofReal (J x)`
for every `x : E`. -/
theorem schwarzRearrangement_eq_of_radial_antitone [Nontrivial E] {J : E → ℝ}
    (hJ_cont : Continuous J) (hJ_anti : ∀ x y : E, ‖x‖ ≤ ‖y‖ → J y ≤ J x) (x : E) :
    TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (J z)) x =
      ENNReal.ofReal (J x) := by
  classical
  refine eq_of_forall_lt_iff fun t ↦ ?_
  rw [TauCeti.lt_schwarzRearrangement_iff]
  constructor
  · intro hlt
    have hnot_sub : ¬ ({y : E | t < ENNReal.ofReal (J y)} ⊆ closedBall (0 : E) ‖x‖) := by
      intro hsub
      have hle : volume {y : E | t < ENNReal.ofReal (J y)} ≤ volume (ball (0 : E) ‖x‖) :=
        (measure_mono hsub).trans (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 ‖x‖).le
      exact hlt.not_ge hle
    obtain ⟨y, hy_mem, hy_not⟩ := not_subset.mp hnot_sub
    have hnorm : ‖x‖ < ‖y‖ := by
      simpa only [mem_closedBall_zero_iff, not_le] using hy_not
    exact hy_mem.trans_le (ENNReal.ofReal_le_ofReal (hJ_anti x y hnorm.le))
  · intro htx
    have hopen : IsOpen {y : E | t < ENNReal.ofReal (J y)} :=
      isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp hJ_cont)
    obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hopen x htx
    have hsub : ball (0 : E) (‖x‖ + δ / 2) ⊆ {y : E | t < ENNReal.ofReal (J y)} := by
      intro y hy
      rw [mem_ball_zero_iff] at hy
      obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
      let z : E := if x = 0 then (δ / 2) • u else (1 + (δ / 2) / ‖x‖) • x
      have hz_norm : ‖z‖ = ‖x‖ + δ / 2 := by
        by_cases hx0 : x = 0
        · simp [z, hx0, norm_smul, hu, hδ.le]
        · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have h1 : 0 ≤ 1 + (δ / 2) / ‖x‖ := by positivity
          simp only [z, hx0, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1]
          field_simp
      have hz_ball : z ∈ ball x δ := by
        rw [mem_ball, dist_eq_norm]
        by_cases hx0 : x = 0
        · simp only [z, hx0, ↓reduceIte, sub_zero, norm_smul, hu, mul_one, Real.norm_eq_abs,
            abs_of_pos (half_pos hδ)]
          exact half_lt_self hδ
        · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have hdiff : z - x = ((δ / 2) / ‖x‖) • x := by
            simp only [z, hx0, ↓reduceIte]
            rw [add_smul, one_smul, add_sub_cancel_left]
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
            div_mul_cancel₀ _ hxpos.ne']
          exact half_lt_self hδ
      have htz : t < ENNReal.ofReal (J z) := hball_sub hz_ball
      exact htz.trans_le (ENNReal.ofReal_le_ofReal (hJ_anti y z (hz_norm ▸ hy.le)))
    have hlt_ball : volume (ball (0 : E) ‖x‖) < volume (ball (0 : E) (‖x‖ + δ / 2)) :=
      (Measure.addHaar_ball_lt_addHaar_ball_iff volume 0 (norm_nonneg x)).mpr
        (by linarith [half_pos hδ])
    exact hlt_ball.trans_le (measure_mono hsub)

/-! ### Real-valued Bochner integral forms of the Riesz rearrangement inequality -/

private lemma integral_triple_eq_toReal_lintegral {f g h : E → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) (hh_nn : ∀ x, 0 ≤ h x)
    (h_int : Integrable (fun p : E × E ↦ f p.1 * g (p.1 - p.2) * h p.2) (volume.prod volume)) :
    (∫ x : E, ∫ y : E, f x * g (x - y) * h y) =
      (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (f x) * ENNReal.ofReal (g (x - y)) * ENNReal.ofReal (h y)).toReal := by
  let F : E × E → ℝ := fun p ↦ f p.1 * g (p.1 - p.2) * h p.2
  have hprod_eq : (∫ x : E, ∫ y : E, f x * g (x - y) * h y) =
      ∫ p : E × E, F p ∂(volume.prod volume) := (integral_prod F h_int).symm
  have hnonneg : 0 ≤ᵐ[volume.prod volume] F :=
    .of_forall fun p ↦ mul_nonneg (mul_nonneg (hf_nn p.1) (hg_nn (p.1 - p.2))) (hh_nn p.2)
  rw [hprod_eq, integral_eq_lintegral_of_nonneg_ae hnonneg h_int.aestronglyMeasurable]
  congr 1
  have hpt : ∀ p : E × E, ENNReal.ofReal (F p) =
      ENNReal.ofReal (f p.1) * ENNReal.ofReal (g (p.1 - p.2)) * ENNReal.ofReal (h p.2) := by
    intro p; dsimp only [F]
    rw [ENNReal.ofReal_mul (mul_nonneg (hf_nn p.1) (hg_nn (p.1 - p.2))),
      ENNReal.ofReal_mul (hf_nn p.1)]
  have hm_prod : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal (f p.1) *
      ENNReal.ofReal (g (p.1 - p.2)) * ENNReal.ofReal (h p.2)) (volume.prod volume) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      h_int.aestronglyMeasurable.aemeasurable).congr (.of_forall hpt)
  rw [lintegral_congr hpt, lintegral_prod _ hm_prod]

/-- **Real-valued Bochner form of the $n$-dimensional Riesz rearrangement inequality**: for
nonnegative measurable `f, g, h : E → ℝ`, letting `f*(x) = (schwarzRearrangement volume
(ofReal ∘ f) x).toReal` (and similarly `g*`, `h*`), if `f*, g*, h*` are a.e. finite and the
rearranged triple integrand is jointly integrable, then
$$\int_E \int_E f(x)\,g(x - y)\,h(y)\,dy\,dx
  \le \int_E \int_E f^*(x)\,g^*(x - y)\,h^*(y)\,dy\,dx.$$ -/
theorem integral_riesz_le_schwarzRearrangement {f g h : E → ℝ}
    (hf_meas : AEMeasurable f volume) (hg_meas : AEMeasurable g volume)
    (hh_meas : AEMeasurable h volume)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) (hh_nn : ∀ x, 0 ≤ h x)
    (hf_fin : ∀ᵐ x ∂volume,
      TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (f z)) x ≠ ∞)
    (hg_fin : ∀ᵐ x ∂volume,
      TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) x ≠ ∞)
    (hh_fin : ∀ᵐ x ∂volume,
      TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (h z)) x ≠ ∞)
    (h_int : Integrable (fun p : E × E ↦ f p.1 * g (p.1 - p.2) * h p.2) (volume.prod volume))
    (h_int_rearr : Integrable (fun p : E × E ↦
      (TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (f z)) p.1).toReal *
      (TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) (p.1 - p.2)).toReal *
      (TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (h z)) p.2).toReal)
      (volume.prod volume)) :
    (∫ x : E, ∫ y : E, f x * g (x - y) * h y) ≤
      ∫ x : E, ∫ y : E,
        (TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (f z)) x).toReal *
        (TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) (x - y)).toReal *
        (TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (h z)) y).toReal := by
  let fS := TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (f z))
  let gS := TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z))
  let hS := TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (h z))
  rw [integral_triple_eq_toReal_lintegral hf_nn hg_nn hh_nn h_int,
    integral_triple_eq_toReal_lintegral (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) h_int_rearr]
  have hrearr_eq :
      (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (fS x).toReal * ENNReal.ofReal (gS (x - y)).toReal *
          ENNReal.ofReal (hS y).toReal) =
      ∫⁻ x : E, ∫⁻ y : E, fS x * gS (x - y) * hS y := by
    refine lintegral_congr_ae ?_; filter_upwards [hf_fin] with x hx
    refine lintegral_congr_ae ?_
    have hg_shift : ∀ᵐ y ∂volume, gS (x - y) ≠ ∞ :=
      (Measure.measurePreserving_sub_left (volume : Measure E) x).quasiMeasurePreserving.ae hg_fin
    filter_upwards [hg_shift, hh_fin] with y hyG hyH
    rw [ENNReal.ofReal_toReal hx, ENNReal.ofReal_toReal hyG, ENNReal.ofReal_toReal hyH]
  have hrhs_ne_top : (∫⁻ x : E, ∫⁻ y : E, fS x * gS (x - y) * hS y) ≠ ∞ := by
    rw [← hrearr_eq]
    have hprod_fin := (hasFiniteIntegral_iff_ofReal (.of_forall fun p : E × E ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg)).mp h_int_rearr.hasFiniteIntegral
    have hme : ∀ q : E → ℝ≥0∞,
        Measurable fun x ↦ ENNReal.ofReal (TauCeti.schwarzRearrangement volume q x).toReal :=
      fun _ ↦ ENNReal.measurable_ofReal.comp
        (ENNReal.measurable_toReal.comp (TauCeti.measurable_schwarzRearrangement _ _))
    have hm : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal (fS p.1).toReal *
        ENNReal.ofReal (gS (p.1 - p.2)).toReal * ENNReal.ofReal (hS p.2).toReal)
        (volume.prod volume) :=
      ((((hme _).comp measurable_fst).mul
        ((hme _).comp (measurable_fst.sub measurable_snd))).mul
        ((hme _).comp measurable_snd)).aemeasurable
    have hprod_eq : (∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (fS x).toReal * ENNReal.ofReal (gS (x - y)).toReal *
          ENNReal.ofReal (hS y).toReal) =
        ∫⁻ p : E × E,
          ENNReal.ofReal ((fS p.1).toReal * (gS (p.1 - p.2)).toReal * (hS p.2).toReal)
            ∂(volume.prod volume) := by
      rw [← lintegral_prod _ hm]
      exact lintegral_congr fun _ ↦ by
        rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact (hprod_eq.trans_lt hprod_fin).ne
  rw [hrearr_eq]
  exact ENNReal.toReal_mono hrhs_ne_top
    (lintegral_riesz_le_schwarzRearrangement
      (ENNReal.measurable_ofReal.comp_aemeasurable hf_meas)
      (ENNReal.measurable_ofReal.comp_aemeasurable hg_meas)
      (ENNReal.measurable_ofReal.comp_aemeasurable hh_meas))

/-- **Symmetric-kernel domain specialization of the $n$-dimensional Riesz inequality**: on a
nontrivial finite-dimensional real inner product space `E`, for a measurable domain `Ω`,
nonnegative measurable `u : E → ℝ`, and a continuous nonnegative radially nonincreasing
kernel `J : E → ℝ`, letting `u*(x) = (symmDecreasingRearr volume Ω (ofReal ∘ u) x).toReal`,
$$\int_\Omega \int_\Omega u(x)\,J(x - y)\,u(y)\,dy\,dx
  \le \int_{\Omega^*} \int_{\Omega^*} u^*(x)\,J(x - y)\,u^*(y)\,dy\,dx.$$ -/
theorem integral_riesz_symmetric_kernel_le [Nontrivial E] {Ω : Set E}
    (hΩ : MeasurableSet Ω) {u J : E → ℝ}
    (hu_meas : AEMeasurable u volume) (hu_nn : ∀ x, 0 ≤ u x)
    (hJ_cont : Continuous J) (hJ_nn : ∀ x, 0 ≤ J x)
    (hJ_anti : ∀ x y : E, ‖x‖ ≤ ‖y‖ → J y ≤ J x)
    (hu_fin : ∀ᵐ x ∂volume,
      symmDecreasingRearr volume Ω (fun z ↦ ENNReal.ofReal (u z)) x ≠ ∞)
    (h_int : Integrable (fun p : E × E ↦
      Ω.indicator u p.1 * J (p.1 - p.2) * Ω.indicator u p.2) (volume.prod volume))
    (h_int_rearr : Integrable (fun p : E × E ↦
      (symmDecreasingRearr volume Ω (fun z ↦ ENNReal.ofReal (u z)) p.1).toReal *
      J (p.1 - p.2) *
      (symmDecreasingRearr volume Ω (fun z ↦ ENNReal.ofReal (u z)) p.2).toReal)
      (volume.prod volume)) :
    (∫ x in Ω, ∫ y in Ω, u x * J (x - y) * u y) ≤
      ∫ x in symmetrizedBall volume Ω, ∫ y in symmetrizedBall volume Ω,
        (symmDecreasingRearr volume Ω (fun z ↦ ENNReal.ofReal (u z)) x).toReal *
        J (x - y) *
        (symmDecreasingRearr volume Ω (fun z ↦ ENNReal.ofReal (u z)) y).toReal := by
  let uS : E → ℝ≥0∞ := symmDecreasingRearr volume Ω (fun z ↦ ENNReal.ofReal (u z))
  have hLHS : (∫ x in Ω, ∫ y in Ω, u x * J (x - y) * u y) =
      ∫ x : E, ∫ y : E, Ω.indicator u x * J (x - y) * Ω.indicator u y := by
    rw [← integral_indicator hΩ]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · simp only [Set.indicator_of_mem hx]; rw [← integral_indicator hΩ]
      exact integral_congr_ae (.of_forall fun y ↦ by by_cases hy : y ∈ Ω <;> simp [hy])
    · simp [hx]
  have hRHS : (∫ x in symmetrizedBall volume Ω, ∫ y in symmetrizedBall volume Ω,
        (uS x).toReal * J (x - y) * (uS y).toReal) =
      ∫ x : E, ∫ y : E, (uS x).toReal * J (x - y) * (uS y).toReal := by
    rw [← integral_indicator (measurableSet_symmetrizedBall volume Ω)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ symmetrizedBall volume Ω
    · simp only [Set.indicator_of_mem hx]
      rw [← integral_indicator (measurableSet_symmetrizedBall volume Ω)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ symmetrizedBall volume Ω
      · simp [hy]
      · simp [hy, uS, symmDecreasingRearr_eq_zero_of_notMem volume _ hy]
    · simp [hx, uS, symmDecreasingRearr_eq_zero_of_notMem volume _ hx]
  have hJ_rearr : ∀ z : E,
      (TauCeti.schwarzRearrangement volume (fun w ↦ ENNReal.ofReal (J w)) z).toReal = J z :=
    fun z ↦ by
      rw [schwarzRearrangement_eq_of_radial_antitone hJ_cont hJ_anti z,
        ENNReal.toReal_ofReal (hJ_nn z)]
  have hu_rearr_eq : TauCeti.schwarzRearrangement volume
      (fun z ↦ ENNReal.ofReal (Ω.indicator u z)) = uS := by
    dsimp only [uS]; rw [symmDecreasingRearr_def]; congr 1
    ext z; by_cases hz : z ∈ Ω <;> simp [hz]
  rw [hLHS, hRHS]
  have hmain := integral_riesz_le_schwarzRearrangement
    (hu_meas.indicator hΩ) hJ_cont.measurable.aemeasurable (hu_meas.indicator hΩ)
    (fun x ↦ Set.indicator_nonneg (fun y _ ↦ hu_nn y) x) hJ_nn
    (fun x ↦ Set.indicator_nonneg (fun y _ ↦ hu_nn y) x)
    (by rwa [hu_rearr_eq])
    (.of_forall fun z ↦ by
      rw [schwarzRearrangement_eq_of_radial_antitone hJ_cont hJ_anti z]
      exact ENNReal.ofReal_ne_top)
    (by rwa [hu_rearr_eq]) h_int (by simpa only [hu_rearr_eq, hJ_rearr] using h_int_rearr)
  simpa only [hu_rearr_eq, hJ_rearr] using hmain

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

private lemma rieszSet_ball_pos {r : ℝ} (hr : 0 < r) :
    0 < rieszSet (ball (0 : E) r) (ball (0 : E) r) (ball (0 : E) r) := by
  let B : Set E := ball 0 r; let H : Set E := ball 0 (r / 2)
  have hH_sub : H ⊆ B := ball_subset_ball (half_lt_self hr).le
  have hle : volume H * volume H ≤ rieszSet B B B := by
    have h1 : volume H * volume H =
        ∫⁻ x, H.indicator (fun _ ↦ ∫⁻ y, H.indicator (1 : E → ℝ≥0∞) y) x := by
      rw [lintegral_indicator measurableSet_ball, setLIntegral_const,
        lintegral_indicator_one measurableSet_ball]
    rw [h1]; refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ H
    · rw [Set.indicator_of_mem hx]; refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ H
      · have hxy : x - y ∈ B := by
          rw [mem_ball_zero_iff] at hx hy ⊢
          exact (norm_sub_le x y).trans_lt (by linarith)
        simp [hy, hH_sub hx, hH_sub hy, hxy]
      · simp [hy]
    · simp [hx]
  exact lt_of_lt_of_le (ENNReal.mul_pos (measure_ball_pos volume 0 (half_pos hr)).ne'
    (measure_ball_pos volume 0 (half_pos hr)).ne') hle

/-- **Strict-inequality witness on `EuclideanSpace ℝ (Fin 2)`**: for a shifted unit ball
`A = ball c 1` with `‖c‖ = 3` and centered unit balls `B = C = ball 0 1`, the original Riesz
triple integral is `0`, whereas the rearranged triple integral is strictly positive. -/
theorem exists_lintegral_indicator_riesz_fin2_strict :
    ∃ A B C : Set (EuclideanSpace ℝ (Fin 2)),
      NullMeasurableSet A volume ∧ NullMeasurableSet B volume ∧ NullMeasurableSet C volume ∧
      (∫⁻ x, ∫⁻ y, A.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y) <
        ∫⁻ x, ∫⁻ y,
          (symmetrizedBall volume A).indicator 1 x *
          (symmetrizedBall volume B).indicator 1 (x - y) *
          (symmetrizedBall volume C).indicator 1 y := by
  obtain ⟨c, hc_norm⟩ :=
    exists_norm_eq (EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) ≤ 3)
  let A : Set (EuclideanSpace ℝ (Fin 2)) := ball c 1
  let B : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  refine ⟨A, B, B, measurableSet_ball.nullMeasurableSet, measurableSet_ball.nullMeasurableSet,
    measurableSet_ball.nullMeasurableSet, ?_⟩
  have h0 : ∀ x y : EuclideanSpace ℝ (Fin 2),
      A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) x *
        B.indicator 1 (x - y) * B.indicator 1 y = 0 := fun x y ↦ by
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ B
      · have hnot : x - y ∉ B := fun hxy ↦ by
          rw [mem_ball, dist_eq_norm] at hx; rw [mem_ball_zero_iff] at hy hxy
          have h1 : ‖c‖ ≤ ‖c - x‖ + ‖x - y‖ + ‖y‖ :=
            calc ‖c‖ = ‖(c - x) + (x - y) + y‖ := by congr 1; abel
              _ ≤ ‖(c - x) + (x - y)‖ + ‖y‖ := norm_add_le _ _
              _ ≤ ‖c - x‖ + ‖x - y‖ + ‖y‖ := add_le_add_left (norm_add_le _ _) _
          rw [norm_sub_rev] at h1; linarith
        simp [hnot]
      · simp [hy]
    · simp [hx]
  change rieszSet A B B < rieszSet _ _ _
  rw [show rieszSet A B B = 0 by simp [rieszSet, h0],
    symmetrizedBall_eq_ball_of_measure_ball_eq volume (Measure.addHaar_ball_center volume c 1).symm,
    symmetrizedBall_eq_ball_of_measure_ball_eq volume rfl]
  exact rieszSet_ball_pos zero_lt_one

/-- **Positive equality witness on `EuclideanSpace ℝ (Fin 2)`**: centered unit balls
`A = B = C = ball 0 1` coincide with their own symmetrized balls and achieve positive equality. -/
theorem exists_pos_lintegral_indicator_riesz_fin2_eq :
    ∃ A B C : Set (EuclideanSpace ℝ (Fin 2)),
      NullMeasurableSet A volume ∧ NullMeasurableSet B volume ∧ NullMeasurableSet C volume ∧
      0 < (∫⁻ x, ∫⁻ y, A.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y) ∧
      (∫⁻ x, ∫⁻ y, A.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y) =
        ∫⁻ x, ∫⁻ y,
          (symmetrizedBall volume A).indicator 1 x *
          (symmetrizedBall volume B).indicator 1 (x - y) *
          (symmetrizedBall volume C).indicator 1 y := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  refine ⟨B, B, B, measurableSet_ball.nullMeasurableSet, measurableSet_ball.nullMeasurableSet,
    measurableSet_ball.nullMeasurableSet, rieszSet_ball_pos zero_lt_one, by
      rw [symmetrizedBall_eq_ball_of_measure_ball_eq volume rfl]⟩

end MeasureTheory
