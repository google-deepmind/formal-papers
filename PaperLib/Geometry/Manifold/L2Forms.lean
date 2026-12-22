module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Distributional Exterior Derivative and `L²` Complex `1`-Forms on Riemannian Manifolds

This module develops `L²` complex `1`-forms and the distributional exterior derivative `d` on a
general (possibly noncompact!) Lindelöf smooth Riemannian manifold `M` without boundary, built
directly on `TauCeti.riemannianVolume`, `TauCeti.Manifold.integral_divergence_eq_zero`,
`TauCeti.RoughForm`, and `TauCeti.alternatingFormInner`, with **no** `[CompactSpace M]` assumption.

## Main declarations

* `TauCeti.Manifold.sigmaFinite_riemannianVolume`: `SigmaFinite (TauCeti.riemannianVolume I M)`
  from `[LindelofSpace M]` and `isLocallyFiniteMeasure_riemannianVolume`.
* `TauCeti.Manifold.complexOneFormInner`, `TauCeti.Manifold.complexOneFormNorm`: intrinsic
  pointwise Hermitian inner product and norm on `TangentSpace I x →L[ℝ] ℂ` (basis-independent,
  expressed via `TauCeti.alternatingFormInner` on real and imaginary parts).
* `TauCeti.Manifold.borelOrthonormalFrame`: global Borel-measurable orthonormal frame on `M`
  obtained from a countable chart cover and Gram–Schmidt orthonormalization on disjointified
  Borel pieces.
* `TauCeti.Manifold.L2ComplexOneForm`, `TauCeti.Manifold.L2ComplexOneForm.toRoughOneForm`,
  `TauCeti.Manifold.L2ComplexOneForm.ofRoughOneForm`,
  `TauCeti.Manifold.L2ComplexOneForm.inner_eq_integral`: the Hilbert space of `L²` complex
  `1`-forms with intrinsic pointwise inner-product identity.
* `TauCeti.Manifold.HasDistributionalExtDeriv`: weak exterior derivative `du = η` tested against
  compactly supported smooth vector fields via `TauCeti.divergence`.
* `TauCeti.Manifold.HasDistributionalExtDeriv.ae_eq`: a.e. uniqueness of the weak exterior
  derivative.
* `TauCeti.Manifold.hasDistributionalExtDeriv_of_contMDiff`: consistency with classical
  differentials of `C¹` complex functions via
  `TauCeti.Manifold.integral_mul_divergence_of_hasCompactSupport_right`.

## References

* El Maati Ouhabaz, *Weak type $(1,1)$ estimates for Riesz transforms of elliptic operators and
  magnetic Schrödinger operators*, arXiv:2610.19469 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bundle FiberBundle Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace TauCeti.Manifold

/-! ### `σ`-compactness and `σ`-finiteness of `riemannianVolume` without `[CompactSpace M]` -/

section SigmaFinite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [MeasurableSpace M] [BorelSpace M] in
/-- A locally compact Lindelöf space is `σ`-compact. -/
theorem sigmaCompactSpace_of_lindelof [LocallyCompactSpace M] : SigmaCompactSpace M := by
  choose K hKc hKnhds using fun x : M ↦ exists_compact_mem_nhds x
  obtain ⟨t, htc, hcover⟩ := LindelofSpace.elim_nhds_subcover K hKnhds
  refine SigmaCompactSpace.of_countable (K '' t) (htc.image K)
    (forall_mem_image.2 fun x _ ↦ hKc x) ?_
  rwa [sUnion_image]

/-- The Riemannian volume measure of a Lindelöf continuous Riemannian manifold is `σ`-finite,
with no compactness assumption on `M`. -/
instance sigmaFinite_riemannianVolume : SigmaFinite (riemannianVolume I M) := by
  choose s hsx hsμ using (riemannianVolume I M).finiteAt_nhds
  obtain ⟨t, htc, hcover⟩ := LindelofSpace.elim_nhds_subcover s hsx
  refine Measure.sigmaFinite_of_countable (S := s '' t) (htc.image s)
    (forall_mem_image.2 fun x _ ↦ hsμ x) ?_
  rwa [sUnion_image]

end SigmaFinite

/-! ### Pointwise Hermitian inner product and norm on complex `1`-forms -/

section PointwiseMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Convert a continuous `ℝ`-linear functional `TangentSpace I x →L[ℝ] ℝ` to a real `1`-form in
`TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ`. -/
def realOneFormOfCLM (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) α

/-- Real part of a complex `1`-form `η : TangentSpace I x →L[ℝ] ℂ`, as a real `1`-form. -/
def complexOneFormRe (x : M) (η : TangentSpace I x →L[ℝ] ℂ) :
    TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
  realOneFormOfCLM x (Complex.reCLM.comp η)

/-- Imaginary part of a complex `1`-form `η : TangentSpace I x →L[ℝ] ℂ`, as a real `1`-form. -/
def complexOneFormIm (x : M) (η : TangentSpace I x →L[ℝ] ℂ) :
    TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
  realOneFormOfCLM x (Complex.imCLM.comp η)

/-- Intrinsic pointwise Hermitian inner product on complex `1`-forms at `x : M`, conjugate-linear
in the first argument and linear in the second (matching Mathlib's `InnerProductSpace ℂ`):
`⟪η₁, η₂⟫_x = (⟨Re η₁, Re η₂⟩ + ⟨Im η₁, Im η₂⟩) + i (⟨Re η₁, Im η₂⟩ - ⟨Im η₁, Re η₂⟩)`. -/
def complexOneFormInner (x : M) (η₁ η₂ : TangentSpace I x →L[ℝ] ℂ) : ℂ :=
  let r₁ := complexOneFormRe x η₁
  let i₁ := complexOneFormIm x η₁
  let r₂ := complexOneFormRe x η₂
  let i₂ := complexOneFormIm x η₂
  ⟨alternatingFormInner (TangentSpace I x) 1 r₁ r₂ +
      alternatingFormInner (TangentSpace I x) 1 i₁ i₂,
    alternatingFormInner (TangentSpace I x) 1 r₁ i₂ -
      alternatingFormInner (TangentSpace I x) 1 i₁ r₂⟩

/-- Intrinsic pointwise Hermitian norm of a complex `1`-form at `x : M`. -/
def complexOneFormNorm (x : M) (η : TangentSpace I x →L[ℝ] ℂ) : ℝ :=
  Real.sqrt (complexOneFormInner x η η).re

theorem complexOneFormInner_def (x : M) (η₁ η₂ : TangentSpace I x →L[ℝ] ℂ) :
    complexOneFormInner x η₁ η₂ =
      ⟨alternatingFormInner (TangentSpace I x) 1 (complexOneFormRe x η₁) (complexOneFormRe x η₂) +
          alternatingFormInner (TangentSpace I x) 1 (complexOneFormIm x η₁) (complexOneFormIm x η₂),
        alternatingFormInner (TangentSpace I x) 1 (complexOneFormRe x η₁) (complexOneFormIm x η₂) -
          alternatingFormInner (TangentSpace I x) 1
            (complexOneFormIm x η₁) (complexOneFormRe x η₂)⟩ :=
  rfl

theorem complexOneFormNorm_def (x : M) (η : TangentSpace I x →L[ℝ] ℂ) :
    complexOneFormNorm x η = Real.sqrt (complexOneFormInner x η η).re := rfl

/-- Evaluation of `complexOneFormInner` in any orthonormal basis `b` of `TangentSpace I x`:
`complexOneFormInner x η₁ η₂ = ∑ j, star (η₁ (b j)) * η₂ (b j)`. -/
theorem complexOneFormInner_eq_sum {ι : Type*} [Fintype ι] [LinearOrder ι] {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (η₁ η₂ : TangentSpace I x →L[ℝ] ℂ) :
    complexOneFormInner x η₁ η₂ = ∑ j : ι, star (η₁ (b j)) * η₂ (b j) := by
  have h1 (α β : TangentSpace I x →L[ℝ] ℝ) :
      alternatingFormInner (TangentSpace I x) 1 (realOneFormOfCLM x α) (realOneFormOfCLM x β) =
        ∑ j : ι, α (b j) * β (b j) := by
    rw [alternatingFormInner_eq_sum b]
    refine Finset.sum_bij (fun s _ ↦ powersetCard.ofFinEmbEquiv.symm s 0)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro s₁ _ s₂ _ h
      apply powersetCard.ofFinEmbEquiv.symm.injective
      ext k
      rw [Subsingleton.elim k 0]
      exact h
    · intro j _
      let emb : Fin 1 ↪o ι := OrderEmbedding.ofStrictMono (fun _ ↦ j) (fun a b h ↦ by
        rw [Subsingleton.elim a b] at h; exact (lt_irrefl _ h).elim)
      refine ⟨powersetCard.ofFinEmbEquiv emb, Finset.mem_univ _, ?_⟩
      simp only [Equiv.symm_apply_apply]
      rfl
    · intro s _
      simp [realOneFormOfCLM, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  apply Complex.ext
  · simp only [complexOneFormInner_def, complexOneFormRe, complexOneFormIm, h1,
      Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      neg_mul, sub_neg_eq_add, Finset.sum_add_distrib]
  · simp only [complexOneFormInner_def, complexOneFormRe, complexOneFormIm, h1,
      Complex.im_sum, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, neg_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Pointwise Hermitian self-inner-product is real and equals `∑ j, ‖η (b j)‖²`. -/
theorem complexOneFormInner_self_re_eq_sum {ι : Type*} [Fintype ι] [LinearOrder ι] {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (η : TangentSpace I x →L[ℝ] ℂ) :
    (complexOneFormInner x η η).re = ∑ j : ι, ‖η (b j)‖ ^ 2 := by
  rw [complexOneFormInner_eq_sum b, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Pointwise squared norm of a complex `1`-form equals `Re ⟪η, η⟫_x`. -/
theorem complexOneFormNorm_sq (x : M) (η : TangentSpace I x →L[ℝ] ℂ) :
    complexOneFormNorm x η ^ 2 = (complexOneFormInner x η η).re := by
  rw [complexOneFormNorm_def]
  exact Real.sq_sqrt (add_nonneg (alternatingFormInner_self_nonneg _)
    (alternatingFormInner_self_nonneg _))

/-- Pointwise norm of a complex `1`-form vanishes iff the `1`-form is zero. -/
@[simp]
theorem complexOneFormNorm_eq_zero_iff (x : M) (η : TangentSpace I x →L[ℝ] ℂ) :
    complexOneFormNorm x η = 0 ↔ η = 0 := by
  constructor
  · intro h
    have hsq : (complexOneFormInner x η η).re = 0 := by
      rw [← complexOneFormNorm_sq, h, zero_pow two_ne_zero]
    rw [complexOneFormInner_def] at hsq
    dsimp only at hsq
    have hnn_r := alternatingFormInner_self_nonneg (complexOneFormRe x η)
    have hnn_i := alternatingFormInner_self_nonneg (complexOneFormIm x η)
    have hr0 : alternatingFormInner (TangentSpace I x) 1
        (complexOneFormRe x η) (complexOneFormRe x η) = 0 := by linarith
    have hi0 : alternatingFormInner (TangentSpace I x) 1
        (complexOneFormIm x η) (complexOneFormIm x η) = 0 := by linarith
    have hre := alternatingFormInner_self_eq_zero.mp hr0
    have him := alternatingFormInner_self_eq_zero.mp hi0
    ext v
    have hv1 : (η v).re = 0 := by
      have := congrArg (fun α : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ ↦ α ![v]) hre
      simpa [complexOneFormRe, realOneFormOfCLM] using this
    have hv2 : (η v).im = 0 := by
      have := congrArg (fun α : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ ↦ α ![v]) him
      simpa [complexOneFormIm, realOneFormOfCLM] using this
    exact Complex.ext hv1 hv2
  · rintro rfl
    have h0 : realOneFormOfCLM (I := I) x (0 : TangentSpace I x →L[ℝ] ℝ) = 0 := by
      ext v; simp [realOneFormOfCLM]
    have hr0 : complexOneFormRe (I := I) x (0 : TangentSpace I x →L[ℝ] ℂ) = 0 := by
      rw [complexOneFormRe, ContinuousLinearMap.comp_zero, h0]
    have hi0 : complexOneFormIm (I := I) x (0 : TangentSpace I x →L[ℝ] ℂ) = 0 := by
      rw [complexOneFormIm, ContinuousLinearMap.comp_zero, h0]
    rw [complexOneFormNorm_def, complexOneFormInner_def, hr0, hi0]
    simp

theorem complexOneFormNorm_nonneg (x : M) (η : TangentSpace I x →L[ℝ] ℂ) :
    0 ≤ complexOneFormNorm x η := Real.sqrt_nonneg _

end PointwiseMetric

/-! ### Global Borel-measurable orthonormal frame and `L²` complex `1`-forms -/

section BorelFrameAndL2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Countable chart cover `(α_n : ℕ → M)` whose trivialization base sets cover `M` (existence
from `LindelofSpace M` whenever `M` is nonempty). -/
theorem exists_countable_chart_cover [Nonempty M] :
    ∃ α : ℕ → M, ⋃ n : ℕ, (trivializationAt E (TangentSpace I) (α n)).baseSet = Set.univ := by
  obtain ⟨t, htc, hcover⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : M ↦ (trivializationAt E (TangentSpace I) x).baseSet)
    (fun x ↦ (trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x))
  have ht_ne : t.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : (Set.univ : Set M) = ∅ := by simpa [h] using hcover.symm
    exact Set.univ_nonempty.ne_empty this
  obtain ⟨α, hα⟩ := htc.exists_eq_range ht_ne
  refine ⟨α, ?_⟩
  rw [← Set.sUnion_range, ← Set.image_univ]
  have h1 : (⋃ n : ℕ, (trivializationAt E (TangentSpace I) (α n)).baseSet) =
      ⋃ x ∈ t, (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [hα]; simp
  rw [Set.image_univ, Set.sUnion_range, h1, hcover]

variable (I M) in
/-- Global Borel-measurable orthonormal frame on `M`: on each disjointified Borel piece
`B_n = U_n \ ⋃_{k < n} U_k` of a countable trivialization cover `U_n`, uses the Gram–Schmidt
orthonormal basis of the `n`-th trivialization. -/
def borelOrthonormalFrame (x : M) :
    OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) := by
  classical
  have _ : Nonempty M := ⟨x⟩
  let α : ℕ → M := (exists_countable_chart_cover (I := I) (M := M)).choose
  have hcov : ⋃ n : ℕ, (trivializationAt E (TangentSpace I) (α n)).baseSet = Set.univ :=
    (exists_countable_chart_cover (I := I) (M := M)).choose_spec
  have hex : ∃ n : ℕ, x ∈ (trivializationAt E (TangentSpace I) (α n)).baseSet :=
    Set.mem_iUnion.mp (by rw [hcov]; trivial)
  exact (trivializationAt E (TangentSpace I) (α (Nat.find hex))).orthonormalBasis
    (Module.finBasis ℝ E) ⟨x, Nat.find_spec hex⟩

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma orthonormalBasis_congr {α : ℕ → M} {x : M} {m n : ℕ} (hmn : m = n)
    (hm : x ∈ (trivializationAt E (TangentSpace I) (α m)).baseSet)
    (hn : x ∈ (trivializationAt E (TangentSpace I) (α n)).baseSet) :
    (trivializationAt E (TangentSpace I) (α m)).orthonormalBasis (Module.finBasis ℝ E) ⟨x, hm⟩ =
      (trivializationAt E (TangentSpace I) (α n)).orthonormalBasis
        (Module.finBasis ℝ E) ⟨x, hn⟩ := by
  subst hmn; rfl

/-- Evaluation of any continuous section of the dual/complex `1`-form bundle against
`borelOrthonormalFrame I M` is Borel measurable: on each disjointified Borel piece `B_n`, the
frame is continuous (hence Borel measurable). -/
theorem measurable_apply_borelOrthonormalFrame_of_continuous_section
    {η : (x : M) → TangentSpace I x →L[ℝ] ℂ}
    (hη : ∀ α : M, ∀ i : Fin (Module.finrank ℝ E),
      ContinuousOn (fun x ↦ η x ((trivializationAt E (TangentSpace I) α).localFrame
        (Module.finBasis ℝ E) i x)) (trivializationAt E (TangentSpace I) α).baseSet) :
    Measurable (fun x : M ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
      η x (borelOrthonormalFrame I M x i))) := by
  classical
  by_cases hM : Nonempty M
  · have _ : Nonempty M := hM
    let α : ℕ → M := (exists_countable_chart_cover (I := I) (M := M)).choose
    have hcov : ⋃ n : ℕ, (trivializationAt E (TangentSpace I) (α n)).baseSet = Set.univ :=
      (exists_countable_chart_cover (I := I) (M := M)).choose_spec
    let U : ℕ → Set M := fun n ↦ (trivializationAt E (TangentSpace I) (α n)).baseSet
    have hUopen : ∀ n, IsOpen (U n) := fun n ↦
      (trivializationAt E (TangentSpace I) (α n)).open_baseSet
    let B : ℕ → Set M := disjointed U
    have hBmeas : ∀ n, MeasurableSet (B n) :=
      MeasurableSet.disjointed fun n ↦ (hUopen n).measurableSet
    have hBcov : ⋃ n, B n = Set.univ := by rw [iUnion_disjointed, hcov]
    have hcont_on : ∀ n, ContinuousOn (fun x : M ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
        if hx : x ∈ U n then η x ((trivializationAt E (TangentSpace I) (α n)).orthonormalBasis
          (Module.finBasis ℝ E) ⟨x, hx⟩ i) else 0)) (U n) := by
      intro n
      refine (PiLp.continuous_toLp 2 (fun _ : Fin (Module.finrank ℝ E) ↦ ℂ)).comp_continuousOn ?_
      rw [continuousOn_pi]
      intro i
      let e := trivializationAt E (TangentSpace I) (α n)
      let b := Module.finBasis ℝ E
      have hsec_cont : Continuous (fun y : e.baseSet ↦
          TotalSpace.mk' E (y : M) (e.orthonormalBasis b y i)) :=
        e.continuous_orthonormalBasis b i
      have hcoord_cont (j : Fin (Module.finrank ℝ E)) :
          ContinuousOn (fun x : M ↦ if hx : x ∈ e.baseSet then
            b.repr ((e ⟨x, e.orthonormalBasis b ⟨x, hx⟩ i⟩).2) j else 0) e.baseSet := by
        intro x hx
        have hcomp : Continuous (fun y : e.baseSet ↦
            b.repr ((e ⟨(y : M), e.orthonormalBasis b y i⟩).2) j) := by
          have h1 : Continuous (fun y : e.baseSet ↦
              (e ⟨(y : M), e.orthonormalBasis b y i⟩).2) := by
            refine continuous_snd.comp (e.continuousOn.comp_continuous hsec_cont fun y ↦ ?_)
            rw [e.mem_source]; exact y.property
          exact (continuous_apply j).comp (b.equivFun.toContinuousLinearEquiv.continuous.comp h1)
        have hlim := (hcomp.continuousAt (x := ⟨x, hx⟩)).tendsto
        rw [ContinuousWithinAt]
        have hopen : e.baseSet ∈ 𝓝 x := e.open_baseSet.mem_nhds hx
        rw [nhdsWithin_eq_nhds.mpr hopen]
        have hopen_sub : Topology.IsOpenEmbedding (Subtype.val : e.baseSet → M) :=
          e.open_baseSet.isOpenEmbedding_subtypeVal
        have hnhds := hopen_sub.map_nhds_eq ⟨x, hx⟩
        rw [← hnhds, Filter.tendsto_map'_iff]
        simpa only [dite_eq_left_of_eq_true (eq_true hx)] using
          hlim.congr fun y ↦ by simp [y.property]
      have hsum_cont : ContinuousOn (fun x : M ↦ ∑ j : Fin (Module.finrank ℝ E),
          (if hx : x ∈ e.baseSet then
            b.repr ((e ⟨x, e.orthonormalBasis b ⟨x, hx⟩ i⟩).2) j else 0) •
            η x (e.localFrame b j x)) e.baseSet := by
        refine Finset.induction_on Finset.univ (by simp [continuousOn_const])
          fun a s ha ih ↦ ?_
        exact (((hcoord_cont a).smul (hη (α n) a)).add ih).congr fun x _ ↦ by
          simp [Finset.sum_insert ha, e, b]
      refine hsum_cont.congr fun x hx ↦ ?_
      simp only [U, e, dite_eq_left_of_eq_true (eq_true hx)]
      have hexp : e.orthonormalBasis b ⟨x, hx⟩ i =
          ∑ j : Fin (Module.finrank ℝ E),
            b.repr ((e ⟨x, e.orthonormalBasis b ⟨x, hx⟩ i⟩).2) j • e.localFrame b j x := by
        have h1 := (b.sum_repr ((e ⟨x, e.orthonormalBasis b ⟨x, hx⟩ i⟩).2)).symm
        have h2 := congrArg (e.symmL ℝ x) h1
        rw [map_sum] at h2
        have hlhs : e.symmL ℝ x (e ⟨x, e.orthonormalBasis b ⟨x, hx⟩ i⟩).2 =
            e.orthonormalBasis b ⟨x, hx⟩ i := by
          rw [e.symmL_apply hx]
          exact e.symm_apply_apply_mk hx _
        rw [hlhs] at h2
        conv_lhs => rw [h2]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, symmL_basis_eq_localFrame b j]
      conv_lhs => rw [show ((trivializationAt E (TangentSpace I) (α n)).orthonormalBasis
          (Module.finBasis ℝ E) ⟨x, hx⟩ i) = e.orthonormalBasis b ⟨x, hx⟩ i from rfl, hexp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
    refine measurable_of_isOpen fun s hs ↦ ?_
    let f : ℕ → M → EuclideanSpace ℂ (Fin (Module.finrank ℝ E)) := fun n x ↦
      WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
        if hx : x ∈ U n then η x ((trivializationAt E (TangentSpace I) (α n)).orthonormalBasis
          (Module.finBasis ℝ E) ⟨x, hx⟩ i) else 0)
    have hpre : (fun x : M ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
        η x (borelOrthonormalFrame I M x i))) ⁻¹' s =
        ⋃ n : ℕ, B n ∩ (U n ∩ f n ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      have hx_cov : x ∈ ⋃ n, B n := by rw [hBcov]; trivial
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx_cov
      have hU_sub : B n ⊆ U n := disjointed_subset U n
      have hex : ∃ k : ℕ, x ∈ U k := ⟨n, hU_sub hxn⟩
      have hfind_eq : Nat.find hex = n := by
        rw [Nat.find_eq_iff]
        refine ⟨hU_sub hxn, fun k hkn hxk ↦ ?_⟩
        rw [show B n = U n ∩ ⋂ j, ⋂ (_ : j < n), (U j)ᶜ from disjointed_eq_inter_compl U n] at hxn
        exact (Set.mem_iInter₂.mp hxn.2 k hkn) hxk
      have hframe_eq : (WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
          η x (borelOrthonormalFrame I M x i))) = f n x := by
        ext i
        simp only [f, dite_eq_left_of_eq_true (eq_true (hU_sub hxn))]
        have hbf : borelOrthonormalFrame I M x =
            (trivializationAt E (TangentSpace I) (α n)).orthonormalBasis
              (Module.finBasis ℝ E) ⟨x, hU_sub hxn⟩ :=
          orthonormalBasis_congr hfind_eq _ _
        rw [hbf]
      constructor
      · intro hxs
        exact ⟨n, hxn, hU_sub hxn, by rwa [← hframe_eq]⟩
      · rintro ⟨m, hxm, -, hms⟩
        have hmn : m = n := by
          by_contra hne
          exact Set.disjoint_left.mp (disjoint_disjointed U hne) hxm hxn
        subst hmn
        rwa [hframe_eq]
    rw [hpre]
    refine MeasurableSet.iUnion fun n ↦ (hBmeas n).inter ?_
    exact ((hcont_on n).isOpen_inter_preimage (hUopen n) hs).measurableSet
  · have _ : IsEmpty M := not_nonempty_iff.mp hM
    exact measurable_of_empty _

variable (I M) in
/-- The Hilbert space `L²(M; T*M ⊗ ℂ)` of `L²` complex `1`-forms on `(M, g)`, represented via the
global Borel orthonormal frame as `Lp (EuclideanSpace ℂ (Fin d)) 2 (riemannianVolume I M)`. -/
abbrev L2ComplexOneForm : Type _ :=
  Lp (EuclideanSpace ℂ (Fin (Module.finrank ℝ E))) 2 (riemannianVolume I M)

namespace L2ComplexOneForm

/-- Convert an element `η ∈ L2ComplexOneForm I M` to a rough complex `1`-form
`(x : M) → TangentSpace I x →L[ℝ] ℂ` via the global Borel orthonormal frame. -/
def toRoughOneForm (η : L2ComplexOneForm I M) (x : M) : TangentSpace I x →L[ℝ] ℂ :=
  ∑ i : Fin (Module.finrank ℝ E),
    (innerSL ℝ (borelOrthonormalFrame I M x i)).smulRight (η x i)

theorem toRoughOneForm_def (η : L2ComplexOneForm I M) (x : M) :
    toRoughOneForm η x =
      ∑ i : Fin (Module.finrank ℝ E),
        (innerSL ℝ (borelOrthonormalFrame I M x i)).smulRight (η x i) := rfl

/-- Evaluating `toRoughOneForm η x` on the `i`-th frame vector recovers the `i`-th coordinate
`η x i`. -/
@[simp, grind =]
theorem toRoughOneForm_apply_frame (η : L2ComplexOneForm I M) (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    toRoughOneForm η x (borelOrthonormalFrame I M x i) = η x i := by
  rw [toRoughOneForm_def, FunLike.coe_sum, Finset.sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, (borelOrthonormalFrame I M x).orthonormal.1 i, one_pow,
      one_smul]
  · intro j _ hji
    rw [(borelOrthonormalFrame I M x).orthonormal.2 hji, zero_smul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Pointwise Hermitian inner product of `toRoughOneForm η₁` and `toRoughOneForm η₂` equals the
EuclideanSpace inner product `⟪η₁ x, η₂ x⟫_ℂ` at every point `x : M`. -/
theorem complexOneFormInner_toRoughOneForm (η₁ η₂ : L2ComplexOneForm I M) (x : M) :
    complexOneFormInner x (toRoughOneForm η₁ x) (toRoughOneForm η₂ x) =
      ⟪η₁ x, η₂ x⟫_ℂ := by
  rw [complexOneFormInner_eq_sum (borelOrthonormalFrame I M x),
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [toRoughOneForm_apply_frame, dotProduct, Pi.star_apply, mul_comm]

/-- Pointwise norm of `toRoughOneForm η` equals `‖η x‖` at every point `x : M`. -/
theorem complexOneFormNorm_toRoughOneForm (η : L2ComplexOneForm I M) (x : M) :
    complexOneFormNorm x (toRoughOneForm η x) = ‖η x‖ := by
  rw [← sq_eq_sq₀ (complexOneFormNorm_nonneg x _) (norm_nonneg _), complexOneFormNorm_sq,
    complexOneFormInner_toRoughOneForm, ← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq (𝕜 := ℂ)]

/-- The `L²` inner product on `L2ComplexOneForm I M` equals the integral of the intrinsic
pointwise Hermitian inner product `complexOneFormInner`. -/
theorem inner_eq_integral (η₁ η₂ : L2ComplexOneForm I M) :
    ⟪η₁, η₂⟫_ℂ = ∫ x, complexOneFormInner x (toRoughOneForm η₁ x) (toRoughOneForm η₂ x)
      ∂riemannianVolume I M := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ (complexOneFormInner_toRoughOneForm η₁ η₂ x).symm)

/-- Convert a rough complex `1`-form `α : (x : M) → TangentSpace I x →L[ℝ] ℂ` whose frame
coordinates lie in `L²` into an element of `L2ComplexOneForm I M`. -/
def ofRoughOneForm (α : (x : M) → TangentSpace I x →L[ℝ] ℂ)
    (hα : MemLp (fun x ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
      α x (borelOrthonormalFrame I M x i))) 2 (riemannianVolume I M)) :
    L2ComplexOneForm I M :=
  hα.toLp _

/-- Almost everywhere, `toRoughOneForm (ofRoughOneForm α hα) x = α x`. -/
theorem toRoughOneForm_ofRoughOneForm_ae (α : (x : M) → TangentSpace I x →L[ℝ] ℂ)
    (hα : MemLp (fun x ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
      α x (borelOrthonormalFrame I M x i))) 2 (riemannianVolume I M)) :
    ∀ᵐ x ∂riemannianVolume I M, toRoughOneForm (ofRoughOneForm α hα) x = α x := by
  filter_upwards [hα.coeFn_toLp] with x hx
  have hval : ∀ i : Fin (Module.finrank ℝ E),
      toRoughOneForm (ofRoughOneForm α hα) x (borelOrthonormalFrame I M x i) =
        α x (borelOrthonormalFrame I M x i) := fun i ↦ by
    rw [toRoughOneForm_apply_frame, ofRoughOneForm, hx]
  ext v
  rw [← (borelOrthonormalFrame I M x).sum_repr' v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, hval i]

/-- Intrinsic pointwise norm of `toRoughOneForm (ofRoughOneForm α hα)` agrees a.e. with
`complexOneFormNorm x (α x)`. -/
theorem norm_ofRoughOneForm_ae (α : (x : M) → TangentSpace I x →L[ℝ] ℂ)
    (hα : MemLp (fun x ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
      α x (borelOrthonormalFrame I M x i))) 2 (riemannianVolume I M)) :
    ∀ᵐ x ∂riemannianVolume I M, ‖ofRoughOneForm α hα x‖ = complexOneFormNorm x (α x) := by
  filter_upwards [toRoughOneForm_ofRoughOneForm_ae α hα] with x hx
  rw [← complexOneFormNorm_toRoughOneForm, hx]

end L2ComplexOneForm

variable (I) in
/-- A rough complex `1`-form `η` is locally integrable on `M` if its frame representation is
locally integrable with respect to `riemannianVolume I M`. -/
def IsLocallyIntegrableOneForm (η : (x : M) → TangentSpace I x →L[ℝ] ℂ) : Prop :=
  LocallyIntegrable (fun x ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
    η x (borelOrthonormalFrame I M x i))) (riemannianVolume I M)

theorem isLocallyIntegrableOneForm_def (η : (x : M) → TangentSpace I x →L[ℝ] ℂ) :
    IsLocallyIntegrableOneForm I η ↔
      LocallyIntegrable (fun x ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
        η x (borelOrthonormalFrame I M x i))) (riemannianVolume I M) :=
  Iff.rfl

end BorelFrameAndL2

/-! ### Distributional exterior derivative on noncompact Riemannian manifolds -/

section DistributionalExtDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Distributional exterior derivative** on a smooth (possibly noncompact) Riemannian manifold
without boundary: `u : M → ℂ` has distributional exterior derivative
`η : (x : M) → TangentSpace I x →L[ℝ] ℂ` if `u` and `η` are locally integrable and for every
compactly supported smooth vector field `X`,
`∫ x, η x (X x) ∂vol = - ∫ x, u x * (divergence I X x : ℂ) ∂vol`. -/
def HasDistributionalExtDeriv (u : M → ℂ) (η : (x : M) → TangentSpace I x →L[ℝ] ℂ) : Prop :=
  LocallyIntegrable u (riemannianVolume I M) ∧
  IsLocallyIntegrableOneForm I η ∧
  ∀ (X : (x : M) → TangentSpace I x),
    ContMDiff I I.tangent ∞ (T% X) →
    HasCompactSupport (β := E) X →
    ∫ x, η x (X x) ∂riemannianVolume I M =
      - ∫ x, u x * (divergence I X x : ℂ) ∂riemannianVolume I M

theorem hasDistributionalExtDeriv_def (u : M → ℂ) (η : (x : M) → TangentSpace I x →L[ℝ] ℂ) :
    HasDistributionalExtDeriv I u η ↔
      LocallyIntegrable u (riemannianVolume I M) ∧
      IsLocallyIntegrableOneForm I η ∧
      ∀ (X : (x : M) → TangentSpace I x),
        ContMDiff I I.tangent ∞ (T% X) →
        HasCompactSupport (β := E) X →
        ∫ x, η x (X x) ∂riemannianVolume I M =
          - ∫ x, u x * (divergence I X x : ℂ) ∂riemannianVolume I M :=
  Iff.rfl

/-- Compatibility of `HasDistributionalExtDeriv` with a.e. equality of `u` and `η`. -/
theorem HasDistributionalExtDeriv.congr_ae {u u' : M → ℂ}
    {η η' : (x : M) → TangentSpace I x →L[ℝ] ℂ}
    (h : HasDistributionalExtDeriv I u η)
    (hu : u =ᵐ[riemannianVolume I M] u')
    (hη : ∀ᵐ x ∂riemannianVolume I M, η x = η' x) :
    HasDistributionalExtDeriv I u' η' := by
  refine ⟨h.1.congr hu, ?_, fun X hX hXc ↦ ?_⟩
  · refine h.2.1.congr ?_
    filter_upwards [hη] with x hx
    ext i; simp [hx]
  · rw [← integral_congr_ae
        (hη.mono fun x hx ↦ congrArg (fun L : TangentSpace I x →L[ℝ] ℂ ↦ L (X x)) hx),
      h.2.2 X hX hXc, integral_congr_ae (hu.mono fun x hx ↦ by rw [hx])]

end DistributionalExtDeriv

section DistributionalExtDerivProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M] [LocallyCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Evaluating a locally integrable complex `1`-form on a smooth vector field produces a locally
integrable complex function. -/
theorem IsLocallyIntegrableOneForm.locallyIntegrable_apply
    {η : (x : M) → TangentSpace I x →L[ℝ] ℂ} (hη : IsLocallyIntegrableOneForm I η)
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X)) :
    LocallyIntegrable (fun x ↦ η x (X x)) (riemannianVolume I M) := by
  have hrepr : (fun x ↦ η x (X x)) = fun x ↦
      ∑ i : Fin (Module.finrank ℝ E),
        (⟪borelOrthonormalFrame I M x i, X x⟫_ℝ : ℝ) •
          η x (borelOrthonormalFrame I M x i) := by
    funext x
    conv_lhs => rw [← (borelOrthonormalFrame I M x).sum_repr' (X x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  have hX_meas : Measurable (fun x : M ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
      (⟪borelOrthonormalFrame I M x i, X x⟫_ℝ : ℂ))) := by
    let αX : (x : M) → TangentSpace I x →L[ℝ] ℂ :=
      fun x ↦ Complex.ofRealCLM.comp (innerSL ℝ (X x))
    have hαX_cont : ∀ α : M, ∀ i : Fin (Module.finrank ℝ E),
        ContinuousOn (fun x ↦ αX x ((trivializationAt E (TangentSpace I) α).localFrame
          (Module.finBasis ℝ E) i x)) (trivializationAt E (TangentSpace I) α).baseSet := by
      intro α i
      let e := trivializationAt E (TangentSpace I) α
      have hfr : ContinuousOn (fun x ↦ TotalSpace.mk' E x
          (e.localFrame (Module.finBasis ℝ E) i x)) e.baseSet :=
        (e.contMDiffOn_localFrame_baseSet (I := I) (n := ∞) (Module.finBasis ℝ E)
          i).continuousOn
      have hX_cont : ContinuousOn (fun x ↦ TotalSpace.mk' E x (X x)) e.baseSet :=
        hX.continuous.continuousOn
      have hin : ContinuousOn (fun x ↦ ⟪X x, e.localFrame (Module.finBasis ℝ E) i x⟫_ℝ)
          e.baseSet := hX_cont.inner_bundle hfr
      exact (Complex.continuous_ofReal.comp_continuousOn hin).congr fun x _ ↦ by
        simp [αX, e]
    have hm := measurable_apply_borelOrthonormalFrame_of_continuous_section hαX_cont
    have heq : (fun x : M ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
        αX x (borelOrthonormalFrame I M x i))) =
        fun x : M ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
          (⟪borelOrthonormalFrame I M x i, X x⟫_ℝ : ℂ)) :=
      funext fun x ↦ by ext i; simp [αX, real_inner_comm]
    rwa [heq] at hm
  rw [locallyIntegrable_iff]
  intro K hK
  have hnormX_cont : Continuous (fun x : M ↦ ‖X x‖) :=
    (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp hX.continuous
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hnormX_cont.continuousOn
  have hint_η : IntegrableOn (fun x ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
      η x (borelOrthonormalFrame I M x i))) K (riemannianVolume I M) :=
    hη.integrableOn_isCompact hK
  have hmeas_eval : AEStronglyMeasurable (fun x ↦ η x (X x))
      ((riemannianVolume I M).restrict K) := by
    rw [hrepr]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ (f := fun i x ↦
        (⟪borelOrthonormalFrame I M x i, X x⟫_ℝ : ℝ) •
          η x (borelOrthonormalFrame I M x i)) fun i _ ↦ ?_
    have h1 : AEStronglyMeasurable (fun x ↦ ⟪borelOrthonormalFrame I M x i, X x⟫_ℝ)
        ((riemannianVolume I M).restrict K) := by
      have hm1 : Measurable (fun x ↦ (WithLp.toLp 2 (fun j : Fin (Module.finrank ℝ E) ↦
          (⟪borelOrthonormalFrame I M x j, X x⟫_ℝ : ℂ)) i).re) :=
        Complex.continuous_re.measurable.comp
          ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) i).measurable.comp hX_meas)
      exact hm1.aestronglyMeasurable.congr (ae_of_all _ fun x ↦ by simp)
    have h2 : AEStronglyMeasurable (fun x ↦ η x (borelOrthonormalFrame I M x i))
        ((riemannianVolume I M).restrict K) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℂ) i).comp_aestronglyMeasurable
        hint_η.aestronglyMeasurable
    exact h1.smul h2
  refine (hint_η.norm.const_mul (max C 0)).mono' hmeas_eval ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hxK
  have hX_le : ‖X x‖ ≤ max C 0 := by
    have := hC x hxK
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left C 0)
  have hcs : ‖η x (X x)‖ ≤ ‖WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
      η x (borelOrthonormalFrame I M x i))‖ * ‖X x‖ := by
    rw [congrFun hrepr x]
    have hle1 : ‖∑ i : Fin (Module.finrank ℝ E),
        (⟪borelOrthonormalFrame I M x i, X x⟫_ℝ : ℝ) •
          η x (borelOrthonormalFrame I M x i)‖ ≤
        ∑ i : Fin (Module.finrank ℝ E),
          |⟪borelOrthonormalFrame I M x i, X x⟫_ℝ| *
            ‖η x (borelOrthonormalFrame I M x i)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
    have hcs2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i : Fin (Module.finrank ℝ E) ↦ ‖η x (borelOrthonormalFrame I M x i)‖)
      (fun i : Fin (Module.finrank ℝ E) ↦ |⟪borelOrthonormalFrame I M x i, X x⟫_ℝ|)
    have hsum_X : ∑ i : Fin (Module.finrank ℝ E),
        |⟪borelOrthonormalFrame I M x i, X x⟫_ℝ| ^ 2 = ‖X x‖ ^ 2 := by
      simp_rw [sq_abs]
      have hparseval := (borelOrthonormalFrame I M x).sum_sq_norm_inner_right (X x)
      simpa only [Real.norm_eq_abs, sq_abs] using hparseval
    have hsum_η : Real.sqrt (∑ i : Fin (Module.finrank ℝ E),
        ‖η x (borelOrthonormalFrame I M x i)‖ ^ 2) =
        ‖WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
          η x (borelOrthonormalFrame I M x i))‖ := by
      rw [EuclideanSpace.norm_eq]
    calc ‖∑ i : Fin (Module.finrank ℝ E),
          (⟪borelOrthonormalFrame I M x i, X x⟫_ℝ : ℝ) •
            η x (borelOrthonormalFrame I M x i)‖
        ≤ ∑ i : Fin (Module.finrank ℝ E),
            ‖η x (borelOrthonormalFrame I M x i)‖ *
              |⟪borelOrthonormalFrame I M x i, X x⟫_ℝ| := by
          refine hle1.trans_eq (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
      _ ≤ Real.sqrt (∑ i, ‖η x (borelOrthonormalFrame I M x i)‖ ^ 2) *
            Real.sqrt (∑ i, |⟪borelOrthonormalFrame I M x i, X x⟫_ℝ| ^ 2) := hcs2
      _ = _ := by rw [hsum_η, hsum_X, Real.sqrt_sq (norm_nonneg _)]
  calc ‖η x (X x)‖ ≤ ‖WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
        η x (borelOrthonormalFrame I M x i))‖ * ‖X x‖ := hcs
    _ ≤ ‖WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
        η x (borelOrthonormalFrame I M x i))‖ * max C 0 :=
      mul_le_mul_of_nonneg_left hX_le (norm_nonneg _)
    _ = max C 0 * ‖WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
        η x (borelOrthonormalFrame I M x i))‖ := mul_comm _ _

omit [I.Boundaryless] in
/-- **A.e. uniqueness** of the distributional exterior derivative: if `u` has distributional
exterior derivatives `η₁` and `η₂`, then `η₁ x = η₂ x` almost everywhere with respect to
`riemannianVolume`. -/
theorem HasDistributionalExtDeriv.ae_eq {u : M → ℂ}
    {η₁ η₂ : (x : M) → TangentSpace I x →L[ℝ] ℂ}
    (h₁ : HasDistributionalExtDeriv I u η₁) (h₂ : HasDistributionalExtDeriv I u η₂) :
    ∀ᵐ x ∂riemannianVolume I M, η₁ x = η₂ x := by
  let _ : SigmaCompactSpace M := sigmaCompactSpace_of_lindelof (M := M)
  have hzero_field : ∀ (X : (x : M) → TangentSpace I x), ContMDiff I I.tangent ∞ (T% X) →
      ∀ᵐ x ∂riemannianVolume I M, η₁ x (X x) = η₂ x (X x) := by
    intro X hX
    have hloc1 := h₁.2.1.locallyIntegrable_apply hX
    have hloc2 := h₂.2.1.locallyIntegrable_apply hX
    have hloc : LocallyIntegrable (fun x ↦ η₁ x (X x) - η₂ x (X x)) (riemannianVolume I M) :=
      hloc1.sub hloc2
    have hae0 : ∀ᵐ x ∂riemannianVolume I M, η₁ x (X x) - η₂ x (X x) = 0 := by
      refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hloc fun g hg hgc ↦ ?_
      let gX : (x : M) → TangentSpace I x := fun x ↦ g x • X x
      have hgX : ContMDiff I I.tangent ∞ (T% gX) := hg.smul_section hX
      have hgXc : HasCompactSupport (β := E) gX :=
        hgc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)
      have heq1 := h₁.2.2 gX hgX hgXc
      have heq2 := h₂.2.2 gX hgX hgXc
      have hint1 : Integrable (fun x ↦ g x • η₁ x (X x)) (riemannianVolume I M) :=
        hloc1.integrable_smul_left_of_hasCompactSupport hg.continuous hgc
      have hint2 : Integrable (fun x ↦ g x • η₂ x (X x)) (riemannianVolume I M) :=
        hloc2.integrable_smul_left_of_hasCompactSupport hg.continuous hgc
      have hsub : ∫ x, g x • (η₁ x (X x) - η₂ x (X x)) ∂riemannianVolume I M =
          (∫ x, η₁ x (gX x) ∂riemannianVolume I M) - (∫ x, η₂ x (gX x) ∂riemannianVolume I M) := by
        simp_rw [smul_sub]
        rw [integral_sub hint1 hint2]
        congr 1 <;> refine integral_congr_ae (ae_of_all _ fun x ↦ by simp [gX, map_smul])
      rw [hsub, heq1, heq2, sub_self]
    exact hae0.mono fun x hx ↦ sub_eq_zero.mp hx
  choose F hF hFeq using fun x : M ↦
    (trivializationAt E (TangentSpace I) x).exists_contMDiff_eventuallyEq_localFrame
      (I := I) (Module.finBasis ℝ E) le_rfl
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)
  have hW : ∀ x : M, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
      W ⊆ (trivializationAt E (TangentSpace I) x).baseSet ∧
      ∀ i, ∀ y ∈ W, F x i y =
        (trivializationAt E (TangentSpace I) x).localFrame (Module.finBasis ℝ E) i y := by
    intro x
    have hall : ∀ᶠ y in 𝓝 x, y ∈ (trivializationAt E (TangentSpace I) x).baseSet ∧
        ∀ i, F x i y = (trivializationAt E (TangentSpace I) x).localFrame
          (Module.finBasis ℝ E) i y :=
      Filter.eventually_and.mpr ⟨(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x),
        hFeq x⟩
    obtain ⟨W, hWsub, hWopen, hxW⟩ := mem_nhds_iff.mp hall
    exact ⟨W, hWopen, hxW, fun y hy ↦ (hWsub hy).1, fun i y hy ↦ (hWsub hy).2 i⟩
  choose W hWopen hxW hWbase hWF using hW
  obtain ⟨t, htc, hcover⟩ :=
    LindelofSpace.elim_nhds_subcover W fun x ↦ (hWopen x).mem_nhds (hxW x)
  have hall_ae : ∀ᵐ y ∂riemannianVolume I M, ∀ x ∈ t, ∀ i : Fin (Module.finrank ℝ E),
      η₁ y (F x i y) = η₂ y (F x i y) :=
    (ae_ball_iff htc).mpr fun x _ ↦ ae_all_iff.mpr fun i ↦ hzero_field (F x i) (hF x i)
  filter_upwards [hall_ae] with y hy
  have hy_cov : y ∈ ⋃ x ∈ t, W x := by rw [hcover]; trivial
  obtain ⟨x, hxt, hyW⟩ := Set.mem_iUnion₂.mp hy_cov
  let e := trivializationAt E (TangentSpace I) x
  let b := e.basisAt (Module.finBasis ℝ E) (hWbase x hyW)
  refine ContinuousLinearMap.coe_injective (b.ext fun i ↦ ?_)
  have hbi : b i = F x i y := by
    rw [hWF x i y hyW, e.localFrame_apply_of_mem_baseSet _ (hWbase x hyW)]
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, hbi]
  exact hy x hxt i

/-- **Consistency with smooth functions**: for any `C¹` complex function `u : M → ℂ`, its
classical differential `x ↦ mvfderiv I u x` is its distributional exterior derivative. -/
theorem hasDistributionalExtDeriv_of_contMDiff {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 1 u) :
    HasDistributionalExtDeriv I u (fun x ↦ mvfderiv I u x) := by
  let _ : SigmaCompactSpace M := sigmaCompactSpace_of_lindelof (M := M)
  have _ : IsManifold I (0 + 1) M := by norm_num; infer_instance
  have _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have huRe : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ (u x).re) :=
    Complex.reCLM.contMDiff.comp hu
  have huIm : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ (u x).im) :=
    Complex.imCLM.contMDiff.comp hu
  have hgradRe_cont : Continuous (fun x ↦ TotalSpace.mk' E x (mgradient I (fun y ↦ (u y).re) x)) :=
    (contMDiff_mgradient (I := I) (n := 0) (by simpa using huRe)).continuous
  have hgradIm_cont : Continuous (fun x ↦ TotalSpace.mk' E x (mgradient I (fun y ↦ (u y).im) x)) :=
    (contMDiff_mgradient (I := I) (n := 0) (by simpa using huIm)).continuous
  have hmvf_split (x : M) (v : TangentSpace I x) :
      mvfderiv I u x v =
        (inner ℝ (mgradient I (fun y ↦ (u y).re) x) v : ℂ) +
          Complex.I * (inner ℝ (mgradient I (fun y ↦ (u y).im) x) v : ℂ) := by
    have hd : MDifferentiableAt I 𝓘(ℝ, ℂ) u x := (hu x).mdifferentiableAt one_ne_zero
    have h1 : inner ℝ (mgradient I (fun y ↦ (u y).re) x) v = (mvfderiv I u x v).re := by
      rw [inner_mgradient]
      exact mvfderiv_comp_apply_of_differentiableAt (I := I)
        (φ := Complex.reCLM) (g := u) Complex.reCLM.differentiableAt hd v |>.trans
        (by rw [Complex.reCLM.fderiv]; rfl)
    have h2 : inner ℝ (mgradient I (fun y ↦ (u y).im) x) v = (mvfderiv I u x v).im := by
      rw [inner_mgradient]
      exact mvfderiv_comp_apply_of_differentiableAt (I := I)
        (φ := Complex.imCLM) (g := u) Complex.imCLM.differentiableAt hd v |>.trans
        (by rw [Complex.imCLM.fderiv]; rfl)
    rw [h1, h2]
    simp [mul_comm Complex.I]
  refine ⟨hu.continuous.locallyIntegrable, ?_, fun X hX hXc ↦ ?_⟩
  · have hmeas : Measurable (fun x : M ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
        mvfderiv I u x (borelOrthonormalFrame I M x i))) := by
      refine measurable_apply_borelOrthonormalFrame_of_continuous_section fun α i ↦ ?_
      let e := trivializationAt E (TangentSpace I) α
      have hfr : ContinuousOn (fun x ↦ TotalSpace.mk' E x
          (e.localFrame (Module.finBasis ℝ E) i x)) e.baseSet :=
        (e.contMDiffOn_localFrame_baseSet (I := I) (n := ∞) (Module.finBasis ℝ E) i).continuousOn
      have hre_c : ContinuousOn (fun x ↦ (inner ℝ (mgradient I (fun y ↦ (u y).re) x)
          (e.localFrame (Module.finBasis ℝ E) i x) : ℂ)) e.baseSet :=
        Complex.continuous_ofReal.comp_continuousOn (hgradRe_cont.continuousOn.inner_bundle hfr)
      have him_c : ContinuousOn (fun x ↦ Complex.I * (inner ℝ (mgradient I (fun y ↦ (u y).im) x)
          (e.localFrame (Module.finBasis ℝ E) i x) : ℂ)) e.baseSet :=
        continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn
            (hgradIm_cont.continuousOn.inner_bundle hfr))
      exact (hre_c.add him_c).congr fun x _ ↦ hmvf_split x _
    rw [IsLocallyIntegrableOneForm, locallyIntegrable_iff]
    intro K hK
    have hnorm_cont : Continuous (fun x : M ↦
        ‖mgradient I (fun y ↦ (u y).re) x‖ + ‖mgradient I (fun y ↦ (u y).im) x‖) :=
      (continuous_norm_mgradient huRe).add (continuous_norm_mgradient huIm)
    refine (hnorm_cont.continuousOn.integrableOn_compact hK).mono'
      hmeas.aestronglyMeasurable.restrict ?_
    refine ae_of_all _ fun x ↦ ?_
    have hsq : ‖WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
        mvfderiv I u x (borelOrthonormalFrame I M x i))‖ ^ 2 =
        ‖mgradient I (fun y ↦ (u y).re) x‖ ^ 2 + ‖mgradient I (fun y ↦ (u y).im) x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hpt_sq (i : Fin (Module.finrank ℝ E)) :
          ‖mvfderiv I u x (borelOrthonormalFrame I M x i)‖ ^ 2 =
            inner ℝ (mgradient I (fun y ↦ (u y).re) x) (borelOrthonormalFrame I M x i) ^ 2 +
            inner ℝ (mgradient I (fun y ↦ (u y).im) x) (borelOrthonormalFrame I M x i) ^ 2 := by
        rw [hmvf_split x _, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      simp_rw [hpt_sq, Finset.sum_add_distrib]
      congr 1
      · simpa only [Real.norm_eq_abs, sq_abs] using
          (borelOrthonormalFrame I M x).sum_sq_norm_inner_left (mgradient I (fun y ↦ (u y).re) x)
      · simpa only [Real.norm_eq_abs, sq_abs] using
          (borelOrthonormalFrame I M x).sum_sq_norm_inner_left (mgradient I (fun y ↦ (u y).im) x)
    have hle_sq : ‖WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
        mvfderiv I u x (borelOrthonormalFrame I M x i))‖ ^ 2 ≤
        (‖mgradient I (fun y ↦ (u y).re) x‖ + ‖mgradient I (fun y ↦ (u y).im) x‖) ^ 2 := by
      rw [hsq]; nlinarith [norm_nonneg (mgradient I (fun y ↦ (u y).re) x),
        norm_nonneg (mgradient I (fun y ↦ (u y).im) x)]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
        mvfderiv I u x (borelOrthonormalFrame I M x i))),
      norm_nonneg (mgradient I (fun y ↦ (u y).re) x),
      norm_nonneg (mgradient I (fun y ↦ (u y).im) x)]
  · have hX1 : ContMDiff I I.tangent 1 (T% X) := hX.of_le (by simp)
    have hRe := integral_mul_divergence_of_hasCompactSupport_right (I := I) huRe hX1 hXc
    have hIm := integral_mul_divergence_of_hasCompactSupport_right (I := I) huIm hX1 hXc
    have hpt (x : M) : mvfderiv I u x (X x) =
        (mvfderiv I (fun y ↦ (u y).re) x (X x) : ℂ) +
          Complex.I * (mvfderiv I (fun y ↦ (u y).im) x (X x) : ℂ) := by
      simpa only [inner_mgradient] using hmvf_split x (X x)
    have hpt_u (x : M) : u x * (divergence I X x : ℂ) =
        (((u x).re * divergence I X x : ℝ) : ℂ) +
          Complex.I * (((u x).im * divergence I X x : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    have hcont_re_d : Continuous (fun x ↦ mvfderiv I (fun y ↦ (u y).re) x (X x)) :=
      (hgradRe_cont.inner_bundle hX.continuous).congr fun x ↦ inner_mgradient (X x)
    have hcont_im_d : Continuous (fun x ↦ mvfderiv I (fun y ↦ (u y).im) x (X x)) :=
      (hgradIm_cont.inner_bundle hX.continuous).congr fun x ↦ inner_mgradient (X x)
    have hsupp_re_d : HasCompactSupport (fun x ↦ mvfderiv I (fun y ↦ (u y).re) x (X x)) :=
      hXc.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun x hx ↦
        Function.mem_support.mpr fun h0 ↦
          Function.mem_support.mp hx (by
            have h0' : X x = (0 : TangentSpace I x) := h0
            rw [h0', map_zero]))
    have hsupp_im_d : HasCompactSupport (fun x ↦ mvfderiv I (fun y ↦ (u y).im) x (X x)) :=
      hXc.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun x hx ↦
        Function.mem_support.mpr fun h0 ↦
          Function.mem_support.mp hx (by
            have h0' : X x = (0 : TangentSpace I x) := h0
            rw [h0', map_zero]))
    have hint_re_d_r : Integrable (fun x ↦ mvfderiv I (fun y ↦ (u y).re) x (X x))
        (riemannianVolume I M) :=
      hcont_re_d.integrable_of_hasCompactSupport hsupp_re_d
    have hint_im_d_r : Integrable (fun x ↦ mvfderiv I (fun y ↦ (u y).im) x (X x))
        (riemannianVolume I M) :=
      hcont_im_d.integrable_of_hasCompactSupport hsupp_im_d
    have hint_re_u_r : Integrable (fun x ↦ (u x).re * divergence I X x)
        (riemannianVolume I M) :=
      (huRe.continuous.mul (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num)
        (by norm_num) (by simpa using hX1)).continuous).integrable_of_hasCompactSupport
          (hXc.divergence I).mul_left
    have hint_im_u_r : Integrable (fun x ↦ (u x).im * divergence I X x)
        (riemannianVolume I M) :=
      (huIm.continuous.mul (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num)
        (by norm_num) (by simpa using hX1)).continuous).integrable_of_hasCompactSupport
          (hXc.divergence I).mul_left
    have hof {f : M → ℝ} (hf : Integrable f (riemannianVolume I M)) :
        ∫ a, (f a : ℂ) ∂riemannianVolume I M =
          Complex.ofReal (∫ a, f a ∂riemannianVolume I M) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hf
    have hof_int {f : M → ℝ} (hf : Integrable f (riemannianVolume I M)) :
        Integrable (fun a ↦ (f a : ℂ)) (riemannianVolume I M) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hf
    simp_rw [hpt, hpt_u]
    rw [integral_add (hof_int hint_re_d_r) ((hof_int hint_im_d_r).const_mul Complex.I),
        integral_add (hof_int hint_re_u_r) ((hof_int hint_im_u_r).const_mul Complex.I),
        integral_const_mul, integral_const_mul,
        hof hint_re_d_r, hof hint_im_d_r, hof hint_re_u_r, hof hint_im_u_r,
        hRe, hIm]
    push_cast; ring

end DistributionalExtDerivProps

end TauCeti.Manifold

end
