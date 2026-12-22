module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.LinearIsometry
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Geometry.Euclidean.Circle
import TauCeti.Probability.Distributions.Uniform.AddCircle

/-!
# Random Hyperplane Separation and Orthogonally Invariant Laws

This module develops orthogonally invariant measures on real inner product spaces and proves the
random hyperplane separation and sign-collision probability identities (Goemans–Williamson, 1995;
Charikar, 2002). For any orthogonally invariant probability measure `μ` on a finite-dimensional
real inner product space `E` with `μ {0} = 0` (including `ProbabilityTheory.stdGaussian E` and the
ambient pushforward of `TauCeti.Probability.uniformSphereMeasure E`), every hyperplane through the
origin is `μ`-null, every open half-space has measure `1 / 2`, and for nonzero `u, v ∈ E`,
* `μ.real {g : E | ⟪g, u⟫_ℝ * ⟪g, v⟫_ℝ < 0} = InnerProductGeometry.angle u v / Real.pi`,
* `μ.real {g : E | Real.sign ⟪g, u⟫_ℝ = Real.sign ⟪g, v⟫_ℝ} =
    1 - InnerProductGeometry.angle u v / Real.pi`.

## Main declarations

* `ProbabilityTheory.IsOrthogonallyInvariant` (`isOrthogonallyInvariant_def`,
  `isOrthogonallyInvariant_iff`, `IsOrthogonallyInvariant.map_eq`, `measure_preimage`,
  `isOrthogonallyInvariant_zero`, `smul`, `add`, `restrict_compl_singleton_zero`).
* `ProbabilityTheory.isOrthogonallyInvariant_stdGaussian`, `stdGaussian_singleton_zero`,
  `isOrthogonallyInvariant_map_uniformSphereMeasure`, `map_uniformSphereMeasure_singleton_zero`,
  `isProbabilityMeasure_map_uniformSphereMeasure`.
* `ProbabilityTheory.IsOrthogonallyInvariant.measure_inner_eq_zero`, `ae_inner_ne_zero`,
  `measureReal_inner_gt_zero`, `measure_inner_gt_zero`.
* `ProbabilityTheory.IsOrthogonallyInvariant.measureReal_inner_mul_neg`, `measure_inner_mul_neg`,
  `measureReal_sign_inner_ne`, `measureReal_sign_inner_eq`, `measure_sign_inner_eq`,
  `measureReal_inner_mul_pos`, `stdGaussian_measureReal_inner_mul_neg`,
  `stdGaussian_measureReal_sign_inner_eq`, `uniformSphereMeasure_measureReal_inner_mul_neg`,
  `uniformSphereMeasure_measureReal_sign_inner_eq`, `stdGaussian_sign_collision_orthogonal_finTwo`.

## References

* Brian Keith-Norambuena, *An Information-Geometric Justification for Composite Coherence in
  Event-Based Narrative Extraction*, arXiv:2606.29118 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set Real InnerProductGeometry
open scoped InnerProductSpace ENNReal

namespace ProbabilityTheory

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- A measure `μ` on a real normed space `E` is *orthogonally invariant* if it is preserved by
pushforward along every `ℝ`-linear isometric self-equivalence `E ≃ₗᵢ[ℝ] E`. -/
def IsOrthogonallyInvariant (μ : Measure E) : Prop :=
  ∀ f : E ≃ₗᵢ[ℝ] E, μ.map f = μ

theorem isOrthogonallyInvariant_def (μ : Measure E) :
    IsOrthogonallyInvariant μ = ∀ f : E ≃ₗᵢ[ℝ] E, μ.map f = μ := by rfl

@[simp] theorem isOrthogonallyInvariant_iff {μ : Measure E} :
    IsOrthogonallyInvariant μ ↔ ∀ f : E ≃ₗᵢ[ℝ] E, μ.map f = μ := by rfl

/-- Pushforward invariance under a linear isometric equivalence. -/
theorem IsOrthogonallyInvariant.map_eq {μ : Measure E} (hμ : IsOrthogonallyInvariant μ)
    (f : E ≃ₗᵢ[ℝ] E) : μ.map f = μ := hμ f

/-- The zero measure is orthogonally invariant. -/
theorem isOrthogonallyInvariant_zero : IsOrthogonallyInvariant (0 : Measure E) :=
  fun _ ↦ Measure.map_zero _

/-- Preimage measure invariance under a linear isometric equivalence on a Borel space. -/
theorem IsOrthogonallyInvariant.measure_preimage [BorelSpace E] {μ : Measure E}
    (hμ : IsOrthogonallyInvariant μ) (f : E ≃ₗᵢ[ℝ] E) {s : Set E} (hs : MeasurableSet s) :
    μ (f ⁻¹' s) = μ s := by
  rw [← Measure.map_apply f.continuous.measurable hs, hμ.map_eq f]

/-- Scalar multiples of orthogonally invariant measures are orthogonally invariant on a Borel
space. -/
theorem IsOrthogonallyInvariant.smul [BorelSpace E] {μ : Measure E}
    (hμ : IsOrthogonallyInvariant μ) (c : ℝ≥0∞) : IsOrthogonallyInvariant (c • μ) := by
  intro f; ext s hs
  rw [Measure.map_apply f.continuous.measurable hs, smul_apply, hμ.measure_preimage f hs,
    smul_apply]

/-- Sums of orthogonally invariant measures are orthogonally invariant on a Borel space. -/
theorem IsOrthogonallyInvariant.add [BorelSpace E] {μ ν : Measure E}
    (hμ : IsOrthogonallyInvariant μ) (hν : IsOrthogonallyInvariant ν) :
    IsOrthogonallyInvariant (μ + ν) := fun f ↦ by
  rw [Measure.map_add _ _ f.continuous.measurable, hμ.map_eq f, hν.map_eq f]

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Restricting an orthogonally invariant measure to the complement of `{0}` preserves orthogonal
invariance. -/
theorem IsOrthogonallyInvariant.restrict_compl_singleton_zero {μ : Measure E}
    (hμ : IsOrthogonallyInvariant μ) : IsOrthogonallyInvariant (μ.restrict {(0 : E)}ᶜ) := by
  intro f
  have hmeas : MeasurableSet ({(0 : E)}ᶜ : Set E) := isClosed_singleton.isOpen_compl.measurableSet
  ext s hs
  rw [Measure.map_apply f.continuous.measurable hs,
    Measure.restrict_apply (f.continuous.measurable hs), Measure.restrict_apply hs]
  have hpre : f ⁻¹' s ∩ {(0 : E)}ᶜ = f ⁻¹' (s ∩ {(0 : E)}ᶜ) := by
    ext x; simp [map_eq_zero_iff f f.injective]
  rw [hpre, hμ.measure_preimage f (hs.inter hmeas)]

end Normed

section Examples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The standard multivariate Gaussian measure `stdGaussian E` on a finite-dimensional real inner
product space is orthogonally invariant. -/
theorem isOrthogonallyInvariant_stdGaussian : IsOrthogonallyInvariant (stdGaussian E) :=
  fun f ↦ stdGaussian_map f

/-- On a nontrivial finite-dimensional real inner product space, `stdGaussian E` assigns zero mass
to `{0}`. -/
theorem stdGaussian_singleton_zero [Nontrivial E] : stdGaussian E {(0 : E)} = 0 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    withDensity_apply _ (measurableSet_singleton (0 : E)),
    setLIntegral_measure_zero _ _ (measure_singleton (0 : E))]

/-- Pushing `TauCeti.Probability.uniformSphereMeasure E` forward to `E` along subtype coercion
yields an orthogonally invariant measure on `E`. -/
theorem isOrthogonallyInvariant_map_uniformSphereMeasure :
    IsOrthogonallyInvariant
      ((TauCeti.Probability.uniformSphereMeasure E).map ((↑) : sphere (0 : E) 1 → E)) := by
  intro f
  have hm_coe : Measurable ((↑) : sphere (0 : E) 1 → E) := measurable_subtypeVal
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 :=
    Subtype.map f fun x hx ↦ by rw [mem_sphere_zero_iff_norm] at hx ⊢; simpa using hx
  have hm_sub : Measurable g := (f.continuous.comp continuous_subtypeVal).measurable.subtype_mk
  rw [Measure.map_map f.continuous.measurable hm_coe,
    show (f : E → E) ∘ ((↑) : sphere (0 : E) 1 → E) = ((↑) : sphere (0 : E) 1 → E) ∘ g from rfl,
    ← Measure.map_map hm_coe hm_sub]
  exact congrArg (Measure.map ((↑) : sphere (0 : E) 1 → E)) f.map_uniformSphereMeasure

/-- The ambient pushforward of `TauCeti.Probability.uniformSphereMeasure E` assigns zero mass to
`{0}`. -/
theorem map_uniformSphereMeasure_singleton_zero :
    ((TauCeti.Probability.uniformSphereMeasure E).map ((↑) : sphere (0 : E) 1 → E)) {(0 : E)} =
      0 := by
  rw [Measure.map_apply measurable_subtypeVal (measurableSet_singleton (0 : E))]
  have hpre : ((↑) : sphere (0 : E) 1 → E) ⁻¹' {(0 : E)} = ∅ := by
    ext ⟨x, hx⟩
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    intro hx0; have hnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx; simp [hx0] at hnorm
  simp [hpre]

/-- On a nontrivial finite-dimensional real inner product space, the ambient pushforward of
`TauCeti.Probability.uniformSphereMeasure E` is a probability measure. -/
theorem isProbabilityMeasure_map_uniformSphereMeasure [Nontrivial E] :
    IsProbabilityMeasure
      ((TauCeti.Probability.uniformSphereMeasure E).map ((↑) : sphere (0 : E) 1 → E)) :=
  ⟨by rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ,
    measure_univ]⟩

end Examples

section HyperplaneNullity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def vandermondeVec {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (t : ℝ) : E :=
  ∑ i : Fin d, t ^ (i : ℕ) • b i

private lemma vandermondeVec_ne_zero {d : ℕ} (hd : 0 < d) (b : OrthonormalBasis (Fin d) ℝ E)
    (t : ℝ) : vandermondeVec b t ≠ 0 := by
  intro h0; let i₀ : Fin d := ⟨0, hd⟩
  have hinner : ⟪vandermondeVec b t, b i₀⟫_ℝ = 1 := by
    simp only [vandermondeVec, sum_inner, real_inner_smul_left, b.inner_eq_ite]
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro i _ hne; simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [h0, inner_zero_left] at hinner; exact zero_ne_one hinner

private lemma card_vandermonde_orth_le {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    {g : E} (hg : g ≠ 0) (N : ℕ) :
    ((Finset.range N).filter (fun k : ℕ ↦ ⟪g, vandermondeVec b (k : ℝ)⟫_ℝ = 0)).card ≤ d := by
  let P : Polynomial ℝ := ∑ i : Fin d, Polynomial.C ⟪g, b i⟫_ℝ * Polynomial.X ^ (i : ℕ)
  have hcoeff_sum : ∀ m : ℕ,
      P.coeff m = ∑ i : Fin d, (Polynomial.C ⟪g, b i⟫_ℝ * Polynomial.X ^ (i : ℕ)).coeff m := by
    intro m; dsimp [P]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  have hcoeff_lt : ∀ m : ℕ, (hm : m < d) → P.coeff m = ⟪g, b ⟨m, hm⟩⟫_ℝ := fun m hm ↦ by
    rw [hcoeff_sum m]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro i _ hne; simp [show ¬ (m = (i : ℕ)) from fun h ↦ hne (Fin.ext h.symm)]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hcoeff_ge : ∀ m : ℕ, d ≤ m → P.coeff m = 0 := fun m hm ↦ by
    rw [hcoeff_sum m]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [show ¬ (m = (i : ℕ)) from (i.isLt.trans_le hm).ne']
  have hP_ne : P ≠ 0 := fun hP0 ↦ hg <| b.repr.injective <| by
    ext i; have hc : P.coeff (i : ℕ) = 0 := by simp [hP0]
    rw [hcoeff_lt i.val i.isLt] at hc
    simpa [OrthonormalBasis.repr_apply_apply, real_inner_comm] using hc
  have hdeg : P.natDegree ≤ d :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ hcoeff_ge m hm.le
  let S := (Finset.range N).filter (fun k : ℕ ↦ ⟪g, vandermondeVec b (k : ℝ)⟫_ℝ = 0)
  have himg_sub : S.image (Nat.cast : ℕ → ℝ) ⊆ P.roots.toFinset := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hk_orth : ⟪g, vandermondeVec b (k : ℝ)⟫_ℝ = 0 := (Finset.mem_filter.mp hk).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    have hmap := map_sum (Polynomial.evalRingHom (k : ℝ))
      (fun i : Fin d ↦ Polynomial.C ⟪g, b i⟫_ℝ * Polynomial.X ^ (i : ℕ)) Finset.univ
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at hmap
    rw [show P.eval (k : ℝ) = _ from hmap, ← hk_orth, vandermondeVec, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, mul_comm]
  exact (Finset.card_image_of_injective S Nat.cast_injective).symm.trans_le
    ((Finset.card_le_card himg_sub).trans ((Multiset.toFinset_card_le P.roots).trans
      ((Polynomial.card_roots' P).trans hdeg)))

section Measurable

variable [MeasurableSpace E] [BorelSpace E]

private lemma measure_inner_eq_zero_congr {μ : Measure E} (hμ : IsOrthogonallyInvariant μ)
    {u w : E} (hu : u ≠ 0) (hw : w ≠ 0) :
    μ {g : E | ⟪g, w⟫_ℝ = 0} = μ {g : E | ⟪g, u⟫_ℝ = 0} := by
  have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hw_norm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hu_sph : ‖u‖⁻¹ • u ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_norm]
  have hw_sph : ‖w‖⁻¹ • w ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_norm]
  obtain ⟨e, he⟩ :=
    LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ) hw_sph hu_sph
  have hset_u : {g : E | ⟪g, u⟫_ℝ = 0} = {g : E | ⟪g, ‖u‖⁻¹ • u⟫_ℝ = 0} := by
    ext g; simp [inner_smul_right, inv_eq_zero, hu_norm]
  have hset_w : {g : E | ⟪g, w⟫_ℝ = 0} = {g : E | ⟪g, ‖w‖⁻¹ • w⟫_ℝ = 0} := by
    ext g; simp [inner_smul_right, inv_eq_zero, hw_norm]
  have hpre : e ⁻¹' {g : E | ⟪g, ‖u‖⁻¹ • u⟫_ℝ = 0} = {g : E | ⟪g, ‖w‖⁻¹ • w⟫_ℝ = 0} := by
    ext g; change ⟪e g, ‖u‖⁻¹ • u⟫_ℝ = 0 ↔ ⟪g, ‖w‖⁻¹ • w⟫_ℝ = 0; rw [← he, e.inner_map_map]
  rw [hset_w, hset_u, ← hpre,
    hμ.measure_preimage e (isClosed_eq (by fun_prop) continuous_const).measurableSet]

variable [FiniteDimensional ℝ E]

/-- Every hyperplane `{g : E | ⟪g, u⟫_ℝ = 0}` (`u ≠ 0`) has measure zero under any orthogonally
invariant finite measure `μ` on a finite-dimensional real inner product space with `μ {0} = 0`. -/
theorem IsOrthogonallyInvariant.measure_inner_eq_zero {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : IsOrthogonallyInvariant μ) (h0 : μ {(0 : E)} = 0) {u : E} (hu : u ≠ 0) :
    μ {g : E | ⟪g, u⟫_ℝ = 0} = 0 := by
  have : Nontrivial E := ⟨⟨u, 0, hu⟩⟩
  set d := Module.finrank ℝ E; have hd : 0 < d := Module.finrank_pos
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let A : ℕ → Set E := fun k ↦ {g : E | g ≠ 0 ∧ ⟪g, vandermondeVec b (k : ℝ)⟫_ℝ = 0}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    isClosed_singleton.isOpen_compl.measurableSet.inter
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hA_eq : ∀ k : ℕ, μ (A k) = μ {g : E | ⟪g, u⟫_ℝ = 0} := fun k ↦ by
    have hsub : {g : E | ⟪g, vandermondeVec b (k : ℝ)⟫_ℝ = 0} \ A k ⊆ {(0 : E)} := by
      rintro g ⟨hg1, hg2⟩; by_contra hg0; exact hg2 ⟨hg0, hg1⟩
    have hunion : A k ∪ ({g : E | ⟪g, vandermondeVec b (k : ℝ)⟫_ℝ = 0} \ A k) =
        {g : E | ⟪g, vandermondeVec b (k : ℝ)⟫_ℝ = 0} := union_sdiff_cancel fun _ hg ↦ hg.2
    have hmeas_eq : μ {g : E | ⟪g, vandermondeVec b (k : ℝ)⟫_ℝ = 0} = μ (A k) := by
      rw [← hunion, measure_union disjoint_sdiff_self_right
        ((isClosed_eq (by fun_prop) continuous_const).measurableSet.diff (hA_meas k)),
        measure_mono_null hsub h0, add_zero]
    rw [← hmeas_eq, measure_inner_eq_zero_congr hμ hu (vandermondeVec_ne_zero hd b (k : ℝ))]
  set m : ℝ≥0∞ := μ {g : E | ⟪g, u⟫_ℝ = 0}
  have hm_bound : ∀ N : ℕ, (N : ℝ≥0∞) * m ≤ (d : ℝ≥0∞) * μ univ := fun N ↦ by
    have hlint_eq : ∫⁻ g, (∑ k ∈ Finset.range N, (A k).indicator (1 : E → ℝ≥0∞) g) ∂μ =
        ∑ k ∈ Finset.range N, ∫⁻ g, (A k).indicator (1 : E → ℝ≥0∞) g ∂μ := by
      induction N with
      | zero => simp
      | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        have hf : Measurable (fun g : E ↦ ∑ k ∈ Finset.range n, (A k).indicator (1 : E → ℝ≥0∞) g) :=
          Finset.measurable_fun_sum (Finset.range n) fun k _ ↦
            measurable_const.indicator (hA_meas k)
        change ∫⁻ g, (fun g : E ↦ ∑ k ∈ Finset.range n, (A k).indicator (1 : E → ℝ≥0∞) g) g +
            (A n).indicator (1 : E → ℝ≥0∞) g ∂μ = _
        rw [lintegral_add_left hf, ih]
    have hpt : ∀ g : E,
        ∑ k ∈ Finset.range N, (A k).indicator (1 : E → ℝ≥0∞) g ≤ (d : ℝ≥0∞) := fun g ↦ by
      rcases eq_or_ne g 0 with rfl | hg
      · simp [A]
      · have hsum_card : ∑ k ∈ Finset.range N, (A k).indicator (1 : E → ℝ≥0∞) g =
            (((Finset.range N).filter (fun k : ℕ ↦ ⟪g, vandermondeVec b (k : ℝ)⟫_ℝ = 0)).card :
              ℝ≥0∞) := by
          rw [Finset.card_filter]; push_cast; refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : ⟪g, vandermondeVec b (k : ℝ)⟫_ℝ = 0 <;> simp [A, hg, hk]
        exact hsum_card.trans_le (Nat.cast_le.mpr (card_vandermonde_orth_le b hg N))
    have hlint : ∫⁻ g, (∑ k ∈ Finset.range N, (A k).indicator (1 : E → ℝ≥0∞) g) ∂μ ≤
        ∫⁻ _, (d : ℝ≥0∞) ∂μ := lintegral_mono hpt
    rw [hlint_eq, lintegral_const] at hlint
    have hterm : ∀ k ∈ Finset.range N, ∫⁻ g, (A k).indicator (1 : E → ℝ≥0∞) g ∂μ = m :=
      fun k _ ↦ by rw [lintegral_indicator_one (hA_meas k), hA_eq k]
    rwa [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlint
  by_contra hm_ne
  have hc_pos : 0 < m.toReal := ENNReal.toReal_pos hm_ne (measure_lt_top μ _).ne
  have hrhs_lt : (d : ℝ≥0∞) * μ univ < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.natCast_ne_top d).lt_top (measure_lt_top μ univ)
  obtain ⟨N, hN⟩ := exists_nat_gt (((d : ℝ≥0∞) * μ univ).toReal / m.toReal)
  have hle_real := ENNReal.toReal_mono hrhs_lt.ne (hm_bound N)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle_real
  linarith [(div_lt_iff₀ hc_pos).mp hN]

/-- Under an orthogonally invariant finite measure `μ` with `μ {0} = 0`, `⟪g, u⟫_ℝ ≠ 0` holds
`μ`-almost everywhere for any `u ≠ 0`. -/
theorem IsOrthogonallyInvariant.ae_inner_ne_zero {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : IsOrthogonallyInvariant μ) (h0 : μ {(0 : E)} = 0) {u : E} (hu : u ≠ 0) :
    ∀ᵐ g ∂μ, ⟪g, u⟫_ℝ ≠ 0 := by rw [ae_iff]; simpa using hμ.measure_inner_eq_zero h0 hu

/-- Every open half-space `{g : E | 0 < ⟪g, u⟫_ℝ}` (`u ≠ 0`) has real measure `1 / 2` under any
orthogonally invariant probability measure `μ` with `μ {0} = 0`. -/
theorem IsOrthogonallyInvariant.measureReal_inner_gt_zero {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsOrthogonallyInvariant μ) (h0 : μ {(0 : E)} = 0) {u : E} (hu : u ≠ 0) :
    μ.real {g : E | 0 < ⟪g, u⟫_ℝ} = 1 / 2 := by
  let Spos : Set E := {g : E | 0 < ⟪g, u⟫_ℝ}; let Sneg : Set E := {g : E | ⟪g, u⟫_ℝ < 0}
  let Szero : Set E := {g : E | ⟪g, u⟫_ℝ = 0}
  have hm_pos : MeasurableSet Spos := isOpen_lt continuous_const (by fun_prop) |>.measurableSet
  have hm_neg : MeasurableSet Sneg := isOpen_lt (by fun_prop) continuous_const |>.measurableSet
  have hm_zero : MeasurableSet Szero := isClosed_eq (by fun_prop) continuous_const |>.measurableSet
  have hsymm : μ Sneg = μ Spos := by
    have hpre : (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) ⁻¹' Spos = Sneg := by
      ext g; change 0 < ⟪-g, u⟫_ℝ ↔ ⟪g, u⟫_ℝ < 0; simp
    rw [← hpre, hμ.measure_preimage (LinearIsometryEquiv.neg ℝ) hm_pos]
  have huniv : Spos ∪ Sneg ∪ Szero = univ := by
    ext g; simp only [Spos, Sneg, Szero, mem_union, mem_univ, iff_true]
    rcases lt_trichotomy ⟪g, u⟫_ℝ 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hdisj1 : Disjoint Spos Sneg := Set.disjoint_left.mpr fun g h1 h2 ↦
    lt_asymm (show 0 < ⟪g, u⟫_ℝ from h1) (show ⟪g, u⟫_ℝ < 0 from h2)
  have hdisj2 : Disjoint (Spos ∪ Sneg) Szero := Set.disjoint_left.mpr fun g h h0' ↦
    h.elim (fun h1 ↦ (show 0 < ⟪g, u⟫_ℝ from h1).ne' h0')
      (fun h2 ↦ (show ⟪g, u⟫_ℝ < 0 from h2).ne h0')
  have hsum : μ.real univ = μ.real Spos + μ.real Sneg + μ.real Szero := by
    rw [← huniv, measureReal_union hdisj2 hm_zero, measureReal_union hdisj1 hm_neg]
  have huniv1 : μ.real univ = 1 := by simp [measureReal_def]
  have hzero : μ.real Szero = 0 := by simp [measureReal_def, Szero, hμ.measure_inner_eq_zero h0 hu]
  have heq_real : μ.real Sneg = μ.real Spos := by simp [measureReal_def, hsymm]
  change μ.real Spos = 1 / 2; linarith

/-- `ℝ≥0∞`-valued measure of an open half-space `{g : E | 0 < ⟪g, u⟫_ℝ}` (`u ≠ 0`) under an
orthogonally invariant probability measure `μ` with `μ {0} = 0`. -/
theorem IsOrthogonallyInvariant.measure_inner_gt_zero {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsOrthogonallyInvariant μ) (h0 : μ {(0 : E)} = 0) {u : E} (hu : u ≠ 0) :
    μ {g : E | 0 < ⟪g, u⟫_ℝ} = 1 / 2 := by
  rw [← ofReal_measureReal, hμ.measureReal_inner_gt_zero h0 hu,
    ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

end Measurable

end HyperplaneNullity

section Separation

local instance instFactTwoPiPosHyperplaneSep : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

section PlaneRotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def planeRotMap (e₁ e₂ : E) (α : ℝ) : E →ₗ[ℝ] E where
  toFun g :=
    g - ⟪e₁, g⟫_ℝ • e₁ - ⟪e₂, g⟫_ℝ • e₂ +
      (Real.cos α * ⟪e₁, g⟫_ℝ - Real.sin α * ⟪e₂, g⟫_ℝ) • e₁ +
      (Real.sin α * ⟪e₁, g⟫_ℝ + Real.cos α * ⟪e₂, g⟫_ℝ) • e₂
  map_add' x y := by simp only [inner_add_right, add_smul, sub_smul, mul_add]; abel
  map_smul' r x := by
    simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_add, smul_smul]
    have hr1 : r * (Real.cos α * ⟪e₁, x⟫_ℝ - Real.sin α * ⟪e₂, x⟫_ℝ) =
        Real.cos α * (r * ⟪e₁, x⟫_ℝ) - Real.sin α * (r * ⟪e₂, x⟫_ℝ) := by ring
    have hr2 : r * (Real.sin α * ⟪e₁, x⟫_ℝ + Real.cos α * ⟪e₂, x⟫_ℝ) =
        Real.sin α * (r * ⟪e₁, x⟫_ℝ) + Real.cos α * (r * ⟪e₂, x⟫_ℝ) := by ring
    rw [hr1, hr2]

private lemma planeRotMap_apply (e₁ e₂ : E) (α : ℝ) (g : E) :
    planeRotMap e₁ e₂ α g =
      g - ⟪e₁, g⟫_ℝ • e₁ - ⟪e₂, g⟫_ℝ • e₂ +
        (Real.cos α * ⟪e₁, g⟫_ℝ - Real.sin α * ⟪e₂, g⟫_ℝ) • e₁ +
        (Real.sin α * ⟪e₁, g⟫_ℝ + Real.cos α * ⟪e₂, g⟫_ℝ) • e₂ := rfl

private lemma inner_e₁_planeRotMap {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0)
    (α : ℝ) (g : E) :
    ⟪e₁, planeRotMap e₁ e₂ α g⟫_ℝ = Real.cos α * ⟪e₁, g⟫_ℝ - Real.sin α * ⟪e₂, g⟫_ℝ := by
  rw [planeRotMap_apply]
  simp only [inner_add_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁,
    horth]; ring

private lemma inner_e₂_planeRotMap {e₁ e₂ : E} (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0)
    (α : ℝ) (g : E) :
    ⟪e₂, planeRotMap e₁ e₂ α g⟫_ℝ = Real.sin α * ⟪e₁, g⟫_ℝ + Real.cos α * ⟪e₂, g⟫_ℝ := by
  have horth' : ⟪e₂, e₁⟫_ℝ = 0 := by rwa [real_inner_comm]
  rw [planeRotMap_apply]
  simp only [inner_add_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₂,
    horth']; ring

private lemma planeRotMap_comp_neg {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫_ℝ = 0) (α : ℝ) (g : E) :
    planeRotMap e₁ e₂ (-α) (planeRotMap e₁ e₂ α g) = g := by
  set w := planeRotMap e₁ e₂ α g with hw_def
  have h1 := inner_e₁_planeRotMap he₁ horth α g
  have h2 := inner_e₂_planeRotMap he₂ horth α g
  have hperp : w - ⟪e₁, w⟫_ℝ • e₁ - ⟪e₂, w⟫_ℝ • e₂ = g - ⟪e₁, g⟫_ℝ • e₁ - ⟪e₂, g⟫_ℝ • e₂ := by
    rw [h1, h2, hw_def, planeRotMap_apply]; abel
  rw [planeRotMap_apply e₁ e₂ (-α) w, hperp, h1, h2, Real.cos_neg, Real.sin_neg]
  have hc1 : Real.cos α * (Real.cos α * ⟪e₁, g⟫_ℝ - Real.sin α * ⟪e₂, g⟫_ℝ) -
      (-Real.sin α) * (Real.sin α * ⟪e₁, g⟫_ℝ + Real.cos α * ⟪e₂, g⟫_ℝ) = ⟪e₁, g⟫_ℝ := by
    linear_combination (Real.cos_sq_add_sin_sq α) * ⟪e₁, g⟫_ℝ
  have hc2 : (-Real.sin α) * (Real.cos α * ⟪e₁, g⟫_ℝ - Real.sin α * ⟪e₂, g⟫_ℝ) +
      Real.cos α * (Real.sin α * ⟪e₁, g⟫_ℝ + Real.cos α * ⟪e₂, g⟫_ℝ) = ⟪e₂, g⟫_ℝ := by
    linear_combination (Real.cos_sq_add_sin_sq α) * ⟪e₂, g⟫_ℝ
  rw [hc1, hc2]; abel

private lemma norm_planeRotMap {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫_ℝ = 0) (α : ℝ) (g : E) :
    ‖planeRotMap e₁ e₂ α g‖ = ‖g‖ := by
  let gperp : E := g - ⟪e₁, g⟫_ℝ • e₁ - ⟪e₂, g⟫_ℝ • e₂
  have horth' : ⟪e₂, e₁⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hg₁ : ⟪gperp, e₁⟫_ℝ = 0 := by
    simp [gperp, inner_sub_left, real_inner_smul_left, he₁, horth', real_inner_comm g e₁]
  have hg₂ : ⟪gperp, e₂⟫_ℝ = 0 := by
    simp [gperp, inner_sub_left, real_inner_smul_left, he₂, horth, real_inner_comm g e₂]
  have horth_sum : ∀ a b : ℝ, ‖gperp + a • e₁ + b • e₂‖ ^ 2 = ‖gperp‖ ^ 2 + a ^ 2 + b ^ 2 := by
    intro a b
    have ho1 : ⟪gperp, a • e₁⟫_ℝ = 0 := by simp [inner_smul_right, hg₁]
    have ho2 : ⟪gperp + a • e₁, b • e₂⟫_ℝ = 0 := by
      simp [inner_add_left, real_inner_smul_left, inner_smul_right, hg₂, horth]
    rw [norm_add_sq_real, ho2, mul_zero, add_zero, norm_add_sq_real, ho1, mul_zero, add_zero,
      norm_smul, norm_smul, he₁, he₂, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  have hg_decomp : g = gperp + ⟪e₁, g⟫_ℝ • e₁ + ⟪e₂, g⟫_ℝ • e₂ := by dsimp only [gperp]; abel
  have hrot_decomp : planeRotMap e₁ e₂ α g =
      gperp + (Real.cos α * ⟪e₁, g⟫_ℝ - Real.sin α * ⟪e₂, g⟫_ℝ) • e₁ +
        (Real.sin α * ⟪e₁, g⟫_ℝ + Real.cos α * ⟪e₂, g⟫_ℝ) • e₂ := rfl
  have hsq : ‖planeRotMap e₁ e₂ α g‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [hrot_decomp, horth_sum]; conv_rhs => rw [hg_decomp]
    rw [horth_sum]
    have htrig :
        (Real.cos α * ⟪e₁, g⟫_ℝ - Real.sin α * ⟪e₂, g⟫_ℝ) ^ 2 +
          (Real.sin α * ⟪e₁, g⟫_ℝ + Real.cos α * ⟪e₂, g⟫_ℝ) ^ 2 =
          ⟪e₁, g⟫_ℝ ^ 2 + ⟪e₂, g⟫_ℝ ^ 2 := by
      linear_combination (Real.cos_sq_add_sin_sq α) * (⟪e₁, g⟫_ℝ ^ 2 + ⟪e₂, g⟫_ℝ ^ 2)
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def planeRotEquiv {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫_ℝ = 0) (α : ℝ) : E ≃ₗᵢ[ℝ] E where
  toFun := planeRotMap e₁ e₂ α
  invFun := planeRotMap e₁ e₂ (-α)
  left_inv := planeRotMap_comp_neg he₁ he₂ horth α
  right_inv g := by simpa using planeRotMap_comp_neg he₁ he₂ horth (-α) g
  map_add' := (planeRotMap e₁ e₂ α).map_add
  map_smul' := (planeRotMap e₁ e₂ α).map_smul
  norm_map' := norm_planeRotMap he₁ he₂ horth α

private lemma planeRotEquiv_apply {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫_ℝ = 0) (α : ℝ) (g : E) :
    planeRotEquiv he₁ he₂ horth α g = planeRotMap e₁ e₂ α g := rfl

private def planeProj (e₁ e₂ : E) (g : E) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![⟪e₁, g⟫_ℝ, ⟪e₂, g⟫_ℝ]

private lemma continuous_planeProj (e₁ e₂ : E) : Continuous (planeProj e₁ e₂) := by
  unfold planeProj
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp <;> fun_prop

private def planeAngle (e₁ e₂ : E) (g : E) : AddCircle (2 * Real.pi) :=
  TauCeti.circleSphereHomeomorph.symm
    (TauCeti.sphereDirection (TauCeti.circleSphereHomeomorph 0) (planeProj e₁ e₂ g))

private lemma planeAngle_planeRotEquiv {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫_ℝ = 0) (α : ℝ) {g : E} (hg : planeProj e₁ e₂ g ≠ 0) :
    planeAngle e₁ e₂ (planeRotEquiv he₁ he₂ horth α g) =
      (α : AddCircle (2 * Real.pi)) + planeAngle e₁ e₂ g := by
  set x := planeProj e₁ e₂ g
  set r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hg
  obtain ⟨β, hβ⟩ := QuotientAddGroup.mk_surjective (planeAngle e₁ e₂ g)
  have hdir : TauCeti.sphereDirection (TauCeti.circleSphereHomeomorph 0) x =
      TauCeti.circleSphereHomeomorph (β : AddCircle (2 * Real.pi)) := by
    rw [hβ]; exact (TauCeti.circleSphereHomeomorph.apply_symm_apply _).symm
  have hx_eq : x = r • WithLp.toLp 2 ![Real.cos β, Real.sin β] := by
    have h1 := TauCeti.norm_smul_sphereDirection (TauCeti.circleSphereHomeomorph 0) x
    rw [hdir, TauCeti.circleSphereHomeomorph_coe] at h1; exact h1.symm
  have hx0 : ⟪e₁, g⟫_ℝ = r * Real.cos β := by
    simpa [planeProj, x] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hx_eq
  have hx1 : ⟪e₂, g⟫_ℝ = r * Real.sin β := by
    simpa [planeProj, x] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hx_eq
  let u_rot : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    TauCeti.circleSphereHomeomorph ((α + β : ℝ) : AddCircle (2 * Real.pi))
  have hrot_proj : planeProj e₁ e₂ (planeRotEquiv he₁ he₂ horth α g) = r • (u_rot : _) := by
    ext i; simp only [u_rot, TauCeti.circleSphereHomeomorph_coe]
    fin_cases i
    · simp only [planeProj, planeRotEquiv_apply, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
        Fin.zero_eta, Matrix.cons_val_zero]
      rw [inner_e₁_planeRotMap he₁ horth, hx0, hx1, Real.cos_add]; ring
    · simp only [planeProj, planeRotEquiv_apply, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
        Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [inner_e₂_planeRotMap he₂ horth, hx0, hx1, Real.sin_add]; ring
  change TauCeti.circleSphereHomeomorph.symm
      (TauCeti.sphereDirection (TauCeti.circleSphereHomeomorph 0)
        (planeProj e₁ e₂ (planeRotEquiv he₁ he₂ horth α g))) =
      (α : AddCircle (2 * Real.pi)) + planeAngle e₁ e₂ g
  rw [hrot_proj,
    TauCeti.sphereDirection_smul_of_pos (e := TauCeti.circleSphereHomeomorph 0) hr u_rot]
  simp only [u_rot, TauCeti.circleSphereHomeomorph.symm_apply_apply]
  rw [QuotientAddGroup.mk_add, hβ]

private lemma measurable_planeAngle [MeasurableSpace E] [BorelSpace E] (e₁ e₂ : E) :
    Measurable (planeAngle e₁ e₂) :=
  TauCeti.circleSphereHomeomorph.symm.measurable.comp
    ((TauCeti.measurable_sphereDirection _).comp (continuous_planeProj e₁ e₂).measurable)

end PlaneRotation

private lemma uniformMeasure_cos_mul_cos_sub_neg {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    TauCeti.Probability.uniformMeasure (-(Real.pi / 2)) (-(Real.pi / 2) + 2 * Real.pi)
        {s : ℝ | Real.cos s * Real.cos (s - θ) < 0} =
      ENNReal.ofReal (θ / Real.pi) := by
  let a : ℝ := -(Real.pi / 2)
  let b : ℝ := -(Real.pi / 2) + 2 * Real.pi
  have ha : a = -(Real.pi / 2) := rfl
  have hb : b = -(Real.pi / 2) + 2 * Real.pi := rfl
  let I₁ : Set ℝ := Ioo a (a + θ)
  let I₂ : Set ℝ := Ioo (Real.pi / 2) (Real.pi / 2 + θ)
  let S : Set ℝ := {s : ℝ | Real.cos s * Real.cos (s - θ) < 0}
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsub : I₁ ∪ I₂ ⊆ S ∩ Ioc a b := by
    rintro s (hs | hs)
    · have hs1 : -(Real.pi / 2) < s := by simpa [ha] using hs.1
      have hs2 : s < -(Real.pi / 2) + θ := by simpa [ha] using hs.2
      have hc1 : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨hs1, by linarith⟩
      have hc2 : Real.cos (s - θ) < 0 := by
        have hpos := Real.cos_pos_of_mem_Ioo (x := s - θ + Real.pi) ⟨by linarith, by linarith⟩
        rw [Real.cos_add_pi] at hpos; linarith
      exact ⟨mul_neg_of_pos_of_neg hc1 hc2, hs.1, by linarith [hb]⟩
    · have hs1 : Real.pi / 2 < s := hs.1
      have hs2 : s < Real.pi / 2 + θ := hs.2
      have hc1 : Real.cos s < 0 := by
        have hpos := Real.cos_pos_of_mem_Ioo (x := s - Real.pi) ⟨by linarith, by linarith⟩
        rw [Real.cos_sub_pi] at hpos; linarith
      have hc2 : 0 < Real.cos (s - θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      exact ⟨mul_neg_of_neg_of_pos hc1 hc2, by linarith [ha], by linarith [hb]⟩
  have hdiff_sub : (S ∩ Ioc a b) \ (I₁ ∪ I₂) ⊆
      {a + θ} ∪ ({Real.pi / 2} ∪ ({Real.pi / 2 + θ} ∪ {b})) := by
    intro s hs
    rcases hs with ⟨⟨hneg, hsa, hsb⟩, hnot⟩
    change Real.cos s * Real.cos (s - θ) < 0 at hneg
    by_contra hpts
    simp only [mem_union, mem_singleton_iff, not_or] at hpts
    rcases hpts with ⟨hne1, hne2, hne3, hne4⟩
    have hsb_lt : s < b := lt_of_le_of_ne hsb hne4
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · exact hnot (Or.inl ⟨hsa, hlt1⟩)
    · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · have hc1 : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [ha], hlt2⟩
        have hc2 : 0 < Real.cos (s - θ) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [ha], by linarith⟩
        linarith [mul_pos hc1 hc2]
      · rcases lt_or_gt_of_ne hne3 with hlt3 | hgt3
        · exact hnot (Or.inr ⟨hgt2, hlt3⟩)
        · have hc1 : Real.cos s < 0 := by
            have hpos := Real.cos_pos_of_mem_Ioo (x := s - Real.pi)
              ⟨by linarith, by linarith [hb]⟩
            rw [Real.cos_sub_pi] at hpos; linarith
          have hc2 : Real.cos (s - θ) < 0 := by
            have hpos := Real.cos_pos_of_mem_Ioo (x := s - θ - Real.pi)
              ⟨by linarith, by linarith [hb]⟩
            rw [Real.cos_sub_pi] at hpos; linarith
          linarith [mul_pos_of_neg_of_neg hc1 hc2]
  have hvol_pts : volume ({a + θ} ∪ ({Real.pi / 2} ∪ ({Real.pi / 2 + θ} ∪ {b})) : Set ℝ) = 0 :=
    measure_union_null (measure_singleton _) (measure_union_null (measure_singleton _)
      (measure_union_null (measure_singleton _) (measure_singleton _)))
  have hvol_diff : volume ((S ∩ Ioc a b) \ (I₁ ∪ I₂)) = 0 := measure_mono_null hdiff_sub hvol_pts
  have hvol_eq : volume (S ∩ Ioc a b) = volume (I₁ ∪ I₂) := by
    have hunion : (I₁ ∪ I₂) ∪ ((S ∩ Ioc a b) \ (I₁ ∪ I₂)) = S ∩ Ioc a b :=
      union_sdiff_cancel hsub
    have hm_S : MeasurableSet S := isOpen_lt (by fun_prop) continuous_const |>.measurableSet
    rw [← hunion, measure_union disjoint_sdiff_self_right
      ((hm_S.inter measurableSet_Ioc).diff (measurableSet_Ioo.union measurableSet_Ioo)),
      hvol_diff, add_zero]
  have hdisj : Disjoint I₁ I₂ := by
    refine Set.disjoint_left.mpr fun s hs1 hs2 ↦ ?_
    have hs1_ub : s < a + θ := hs1.2; have hs2_lb : Real.pi / 2 < s := hs2.1; linarith [ha]
  have hvol_union : volume (I₁ ∪ I₂) = ENNReal.ofReal (2 * θ) := by
    rw [measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
      show a + θ - a = θ by ring, show Real.pi / 2 + θ - Real.pi / 2 = θ by ring,
      ← ENNReal.ofReal_add hθ0.le hθ0.le]
    ring_nf
  rw [TauCeti.Probability.uniformMeasure_apply, hvol_eq, hvol_union,
    show b - a = 2 * Real.pi by linarith [ha, hb], ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
  congr 1; field_simp [hpi.ne']

private lemma sign_eq_iff_not_mul_neg {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.sign x = Real.sign y ↔ ¬ (x * y < 0) := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos <;>
    rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
  · simp [Real.sign_of_neg hx_neg, Real.sign_of_neg hy_neg,
      (mul_pos_of_neg_of_neg hx_neg hy_neg).le]
  · simp [Real.sign_of_neg hx_neg, Real.sign_of_pos hy_pos,
      mul_neg_of_neg_of_pos hx_neg hy_pos]; norm_num
  · simp [Real.sign_of_pos hx_pos, Real.sign_of_neg hy_neg,
      mul_neg_of_pos_of_neg hx_pos hy_neg]; norm_num
  · simp [Real.sign_of_pos hx_pos, Real.sign_of_pos hy_pos, (mul_pos hx_pos hy_pos).le]

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma map_planeAngle_eq_haarAddCircle {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsOrthogonallyInvariant μ) (h0 : μ {(0 : E)} = 0) {e₁ e₂ : E}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) :
    μ.map (planeAngle e₁ e₂) = AddCircle.haarAddCircle := by
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by simp [h] at he₁
  have hproj0 : μ {g : E | planeProj e₁ e₂ g = 0} = 0 := by
    refine measure_mono_null (fun g hg ↦ ?_) (hμ.measure_inner_eq_zero h0 he₁_ne)
    have h0' : ⟪e₁, g⟫_ℝ = 0 := by
      simpa [planeProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hg
    change ⟪g, e₁⟫_ℝ = 0; rwa [real_inner_comm]
  have hae_proj : ∀ᵐ g ∂μ, planeProj e₁ e₂ g ≠ 0 := by
    rw [ae_iff]; simpa only [not_not] using hproj0
  let ν : Measure (AddCircle (2 * Real.pi)) := μ.map (planeAngle e₁ e₂)
  have hm_ang : Measurable (planeAngle e₁ e₂) := measurable_planeAngle e₁ e₂
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hm_ang MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : Measure.IsAddLeftInvariant ν := ⟨fun a ↦ by
    obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective a
    dsimp only [ν]
    rw [Measure.map_map (measurable_const_add _) hm_ang]
    have hae_eq : ((fun z : AddCircle (2 * Real.pi) ↦ (α : AddCircle (2 * Real.pi)) + z) ∘
        planeAngle e₁ e₂) =ᵐ[μ] (planeAngle e₁ e₂ ∘ planeRotEquiv he₁ he₂ horth α) := by
      filter_upwards [hae_proj] with g hg
      exact (planeAngle_planeRotEquiv he₁ he₂ horth α hg).symm
    rw [Measure.map_congr hae_eq,
      ← Measure.map_map hm_ang (planeRotEquiv he₁ he₂ horth α).continuous.measurable,
      hμ.map_eq]⟩
  have : Measure.IsAddHaarMeasure ν :=
    Measure.isAddHaarMeasure_of_isCompact_nonempty_interior ν univ isCompact_univ
      (by simp) (by simp) (by simp)
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure ν AddCircle.haarAddCircle

/-- **Random hyperplane separation probability** (Goemans–Williamson, 1995; Charikar, 2002): for
any orthogonally invariant probability measure `μ` on a finite-dimensional real inner product space
`E` with `μ {0} = 0` and any nonzero vectors `u, v ∈ E`, the probability that `⟪g, u⟫_ℝ` and
`⟪g, v⟫_ℝ` have strictly opposite signs is `InnerProductGeometry.angle u v / Real.pi`. -/
theorem IsOrthogonallyInvariant.measureReal_inner_mul_neg {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsOrthogonallyInvariant μ) (h0 : μ {(0 : E)} = 0) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    μ.real {g : E | ⟪g, u⟫_ℝ * ⟪g, v⟫_ℝ < 0} = angle u v / Real.pi := by
  rcases eq_or_lt_of_le (angle_nonneg u v) with hθ0 | hθ_pos
  · obtain ⟨_, r, hr_pos, rfl⟩ := angle_eq_zero_iff.mp hθ0.symm
    have hempty : {g : E | ⟪g, u⟫_ℝ * ⟪g, r • u⟫_ℝ < 0} = ∅ := by
      ext g; simp only [inner_smul_right, mem_empty_iff_false, iff_false]
      change ¬ (⟪g, u⟫_ℝ * (r * ⟪g, u⟫_ℝ) < 0); rw [not_lt]
      nlinarith [mul_self_nonneg ⟪g, u⟫_ℝ]
    rw [← hθ0, zero_div, hempty, measureReal_empty]
  · rcases eq_or_lt_of_le (angle_le_pi u v) with hθπ | hθ_lt
    · obtain ⟨_, r, hr_neg, rfl⟩ := angle_eq_pi_iff.mp hθπ
      have hset : {g : E | ⟪g, u⟫_ℝ * ⟪g, r • u⟫_ℝ < 0} = {g : E | ⟪g, u⟫_ℝ = 0}ᶜ := by
        ext g; change ⟪g, u⟫_ℝ * ⟪g, r • u⟫_ℝ < 0 ↔ ¬ ⟪g, u⟫_ℝ = 0
        rw [inner_smul_right]
        exact ⟨fun hlt hzero ↦ by simp [hzero] at hlt,
          fun hne ↦ by nlinarith [mul_self_pos.mpr hne]⟩
      have hm0 : MeasurableSet {g : E | ⟪g, u⟫_ℝ = 0} :=
        isClosed_eq (by fun_prop) continuous_const |>.measurableSet
      rw [hθπ, div_self Real.pi_ne_zero, hset, measureReal_compl hm0]
      simp [measureReal_def, hμ.measure_inner_eq_zero h0 hu]
    · set θ := angle u v
      have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set e₁ : E := ‖u‖⁻¹ • u
      have he₁ : ‖e₁‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_norm.ne']
      set v₁ : E := ‖v‖⁻¹ • v
      have hv₁ : ‖v₁‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_norm.ne']
      have hcos : ⟪e₁, v₁⟫_ℝ = Real.cos θ := by
        dsimp only [e₁, v₁, θ]; rw [real_inner_smul_left, inner_smul_right, cos_angle]
        field_simp [hu_norm.ne', hv_norm.ne']
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      set e₂ : E := (Real.sin θ)⁻¹ • (v₁ - Real.cos θ • e₁)
      have horth : ⟪e₁, e₂⟫_ℝ = 0 := by simp [e₂, inner_smul_right, inner_sub_right, hcos, he₁]
      have he₂ : ‖e₂‖ = 1 := by
        have hsub_sq : ‖v₁ - Real.cos θ • e₁‖ ^ 2 = Real.sin θ ^ 2 := by
          rw [norm_sub_sq_real, hv₁, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₁, one_pow,
            mul_one, inner_smul_right, real_inner_comm e₁ v₁, hcos]
          linear_combination -(Real.cos_sq_add_sin_sq θ)
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hsin_pos.le,
          (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).mp hsub_sq, inv_mul_cancel₀ hsin_pos.ne']
      have hv_decomp : v = ‖v‖ • (Real.cos θ • e₁ + Real.sin θ • e₂) := by
        have hv₁_eq : Real.cos θ • e₁ + Real.sin θ • e₂ = v₁ := by
          dsimp only [e₂]; rw [smul_inv_smul₀ hsin_pos.ne', add_sub_cancel]
        rw [hv₁_eq]; dsimp only [v₁]; rw [smul_inv_smul₀ hv_norm.ne']
      have hu_decomp : u = ‖u‖ • e₁ := by dsimp only [e₁]; rw [smul_inv_smul₀ hu_norm.ne']
      let chart : AddCircle (2 * Real.pi) → ℝ :=
        fun z ↦ (AddCircle.equivIco (2 * Real.pi) (-(Real.pi / 2)) z : ℝ)
      let t : E → ℝ := chart ∘ planeAngle e₁ e₂
      have hm_chart : Measurable chart :=
        measurable_subtypeVal.comp
          (AddCircle.measurableEquivIco (2 * Real.pi) (-(Real.pi / 2))).measurable
      have hm_t : Measurable t := hm_chart.comp (measurable_planeAngle e₁ e₂)
      have hmap_t : μ.map t =
          TauCeti.Probability.uniformMeasure (-(Real.pi / 2)) (-(Real.pi / 2) + 2 * Real.pi) := by
        rw [show t = chart ∘ planeAngle e₁ e₂ from rfl,
          ← Measure.map_map hm_chart (measurable_planeAngle e₁ e₂),
          map_planeAngle_eq_haarAddCircle hμ h0 he₁ he₂ horth]
        exact TauCeti.Probability.map_coe_equivIco_haarAddCircle (-(Real.pi / 2))
      have he₁_ne : e₁ ≠ 0 := fun h ↦ by simp [h] at he₁
      have hproj0 : μ {g : E | planeProj e₁ e₂ g = 0} = 0 := by
        refine measure_mono_null (fun g hg ↦ ?_) (hμ.measure_inner_eq_zero h0 he₁_ne)
        have h0' : ⟪e₁, g⟫_ℝ = 0 := by
          simpa [planeProj] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hg
        change ⟪g, e₁⟫_ℝ = 0; rwa [real_inner_comm]
      have hae_iff : ∀ᵐ g ∂μ, (⟪g, u⟫_ℝ * ⟪g, v⟫_ℝ < 0) ↔
          (Real.cos (t g) * Real.cos (t g - θ) < 0) := by
        have hae_proj : ∀ᵐ g ∂μ, planeProj e₁ e₂ g ≠ 0 := by
          rw [ae_iff]; simpa only [not_not] using hproj0
        filter_upwards [hae_proj] with g hg
        set x := planeProj e₁ e₂ g
        set r := ‖x‖
        have hcoe : ((t g : ℝ) : AddCircle (2 * Real.pi)) = planeAngle e₁ e₂ g :=
          AddCircle.coe_equivIco
        have hdir : TauCeti.sphereDirection (TauCeti.circleSphereHomeomorph 0) x =
            TauCeti.circleSphereHomeomorph ((t g : ℝ) : AddCircle (2 * Real.pi)) := by
          rw [hcoe]; exact (TauCeti.circleSphereHomeomorph.apply_symm_apply _).symm
        have hx_eq : x = r • WithLp.toLp 2 ![Real.cos (t g), Real.sin (t g)] := by
          have h1 := TauCeti.norm_smul_sphereDirection (TauCeti.circleSphereHomeomorph 0) x
          rw [hdir, TauCeti.circleSphereHomeomorph_coe] at h1; exact h1.symm
        have hx0 : ⟪e₁, g⟫_ℝ = r * Real.cos (t g) := by
          simpa [planeProj, x] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hx_eq
        have hx1 : ⟪e₂, g⟫_ℝ = r * Real.sin (t g) := by
          simpa [planeProj, x] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hx_eq
        have hx0' : ⟪g, e₁⟫_ℝ = r * Real.cos (t g) := by rwa [real_inner_comm e₁ g]
        have hx1' : ⟪g, e₂⟫_ℝ = r * Real.sin (t g) := by rwa [real_inner_comm e₂ g]
        have hgu : ⟪g, u⟫_ℝ = (‖u‖ * r) * Real.cos (t g) := by
          calc ⟪g, u⟫_ℝ = ⟪g, ‖u‖ • e₁⟫_ℝ := congrArg (⟪g, ·⟫_ℝ) hu_decomp
            _ = ‖u‖ * ⟪g, e₁⟫_ℝ := real_inner_smul_right g e₁ ‖u‖
            _ = (‖u‖ * r) * Real.cos (t g) := by rw [hx0']; ring
        have hgv : ⟪g, v⟫_ℝ = (‖v‖ * r) * Real.cos (t g - θ) := by
          calc ⟪g, v⟫_ℝ = ⟪g, ‖v‖ • (Real.cos θ • e₁ + Real.sin θ • e₂)⟫_ℝ :=
              congrArg (⟪g, ·⟫_ℝ) hv_decomp
            _ = ‖v‖ * (Real.cos θ * ⟪g, e₁⟫_ℝ + Real.sin θ * ⟪g, e₂⟫_ℝ) := by
              rw [real_inner_smul_right g _ ‖v‖, inner_add_right,
                real_inner_smul_right g e₁ (Real.cos θ), real_inner_smul_right g e₂ (Real.sin θ)]
            _ = (‖v‖ * r) * Real.cos (t g - θ) := by rw [hx0', hx1', Real.cos_sub]; ring
        have hscale_pos : 0 < (‖u‖ * r) * (‖v‖ * r) := by
          have hr : 0 < r := norm_pos_iff.mpr hg; positivity
        rw [hgu, hgv, show (‖u‖ * r) * Real.cos (t g) * ((‖v‖ * r) * Real.cos (t g - θ)) =
          ((‖u‖ * r) * (‖v‖ * r)) * (Real.cos (t g) * Real.cos (t g - θ)) by ring]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hscale_pos h⟩
      have hm_cos : MeasurableSet {s : ℝ | Real.cos s * Real.cos (s - θ) < 0} :=
        isOpen_lt (by fun_prop) continuous_const |>.measurableSet
      have hmeas_eq : μ {g : E | ⟪g, u⟫_ℝ * ⟪g, v⟫_ℝ < 0} =
          μ (t ⁻¹' {s : ℝ | Real.cos s * Real.cos (s - θ) < 0}) :=
        measure_congr (by filter_upwards [hae_iff] with g hg; exact hg)
      rw [measureReal_def, hmeas_eq, ← Measure.map_apply hm_t hm_cos, hmap_t,
        uniformMeasure_cos_mul_cos_sub_neg hθ_pos hθ_lt,
        ENNReal.toReal_ofReal (div_nonneg hθ_pos.le Real.pi_pos.le)]

/-- `ℝ≥0∞`-valued random hyperplane separation probability under an orthogonally invariant
probability measure `μ` with `μ {0} = 0`. -/
theorem IsOrthogonallyInvariant.measure_inner_mul_neg {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsOrthogonallyInvariant μ) (h0 : μ {(0 : E)} = 0) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    μ {g : E | ⟪g, u⟫_ℝ * ⟪g, v⟫_ℝ < 0} = ENNReal.ofReal (angle u v / Real.pi) := by
  rw [← ofReal_measureReal, hμ.measureReal_inner_mul_neg h0 hu hv]

/-- **Random hyperplane sign-collision probability** (Goemans–Williamson, 1995; Charikar, 2002):
`μ.real {g : E | Real.sign ⟪g, u⟫_ℝ = Real.sign ⟪g, v⟫_ℝ} = 1 - angle u v / Real.pi`. -/
theorem IsOrthogonallyInvariant.measureReal_sign_inner_eq {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsOrthogonallyInvariant μ) (h0 : μ {(0 : E)} = 0) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    μ.real {g : E | Real.sign ⟪g, u⟫_ℝ = Real.sign ⟪g, v⟫_ℝ} = 1 - angle u v / Real.pi := by
  have hae : {g : E | Real.sign ⟪g, u⟫_ℝ = Real.sign ⟪g, v⟫_ℝ} =ᵐ[μ]
      {g : E | ⟪g, u⟫_ℝ * ⟪g, v⟫_ℝ < 0}ᶜ := by
    filter_upwards [hμ.ae_inner_ne_zero h0 hu, hμ.ae_inner_ne_zero h0 hv] with g hgu hgv
    exact sign_eq_iff_not_mul_neg hgu hgv
  have hm_sep : MeasurableSet {g : E | ⟪g, u⟫_ℝ * ⟪g, v⟫_ℝ < 0} :=
    isOpen_lt (by fun_prop) continuous_const |>.measurableSet
  have huniv : μ.real univ = 1 := by simp [measureReal_def]
  rw [measureReal_congr hae, measureReal_compl hm_sep, huniv,
    hμ.measureReal_inner_mul_neg h0 hu hv]

/-- `ℝ≥0∞`-valued sign-collision probability under an orthogonally invariant probability measure
`μ` with `μ {0} = 0`. -/
theorem IsOrthogonallyInvariant.measure_sign_inner_eq {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsOrthogonallyInvariant μ) (h0 : μ {(0 : E)} = 0) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    μ {g : E | Real.sign ⟪g, u⟫_ℝ = Real.sign ⟪g, v⟫_ℝ} =
      ENNReal.ofReal (1 - angle u v / Real.pi) := by
  rw [← ofReal_measureReal, hμ.measureReal_sign_inner_eq h0 hu hv]

/-- Under an orthogonally invariant probability measure `μ` with `μ {0} = 0`, the probability of
distinct hyperplane signs `Real.sign ⟪g, u⟫_ℝ ≠ Real.sign ⟪g, v⟫_ℝ` is `angle u v / Real.pi`. -/
theorem IsOrthogonallyInvariant.measureReal_sign_inner_ne {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsOrthogonallyInvariant μ) (h0 : μ {(0 : E)} = 0) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    μ.real {g : E | Real.sign ⟪g, u⟫_ℝ ≠ Real.sign ⟪g, v⟫_ℝ} = angle u v / Real.pi := by
  have hae : {g : E | Real.sign ⟪g, u⟫_ℝ ≠ Real.sign ⟪g, v⟫_ℝ} =ᵐ[μ]
      {g : E | ⟪g, u⟫_ℝ * ⟪g, v⟫_ℝ < 0} := by
    filter_upwards [hμ.ae_inner_ne_zero h0 hu, hμ.ae_inner_ne_zero h0 hv] with g hgu hgv
    exact (not_congr (sign_eq_iff_not_mul_neg hgu hgv)).trans not_not
  rw [measureReal_congr hae, hμ.measureReal_inner_mul_neg h0 hu hv]

/-- Under an orthogonally invariant probability measure `μ` with `μ {0} = 0`, the probability of
strictly concordant inner products `0 < ⟪g, u⟫_ℝ * ⟪g, v⟫_ℝ` is `1 - angle u v / Real.pi`. -/
theorem IsOrthogonallyInvariant.measureReal_inner_mul_pos {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsOrthogonallyInvariant μ) (h0 : μ {(0 : E)} = 0) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    μ.real {g : E | 0 < ⟪g, u⟫_ℝ * ⟪g, v⟫_ℝ} = 1 - angle u v / Real.pi := by
  have hae : {g : E | 0 < ⟪g, u⟫_ℝ * ⟪g, v⟫_ℝ} =ᵐ[μ]
      {g : E | Real.sign ⟪g, u⟫_ℝ = Real.sign ⟪g, v⟫_ℝ} := by
    filter_upwards [hμ.ae_inner_ne_zero h0 hu, hμ.ae_inner_ne_zero h0 hv] with g hgu hgv
    refine ⟨fun hpos ↦ (sign_eq_iff_not_mul_neg hgu hgv).mpr
      (not_lt_of_gt (show 0 < ⟪g, u⟫_ℝ * ⟪g, v⟫_ℝ from hpos)), fun hsign ↦ ?_⟩
    exact lt_of_le_of_ne (not_lt.mp ((sign_eq_iff_not_mul_neg hgu hgv).mp hsign))
      (mul_ne_zero hgu hgv).symm
  rw [measureReal_congr hae, hμ.measureReal_sign_inner_eq h0 hu hv]

/-- Standard Gaussian random hyperplane separation probability: for `u ≠ 0` and `v ≠ 0`,
`(stdGaussian E).real {g : E | ⟪g, u⟫_ℝ * ⟪g, v⟫_ℝ < 0} = angle u v / Real.pi`. -/
theorem stdGaussian_measureReal_inner_mul_neg {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    (stdGaussian E).real {g : E | ⟪g, u⟫_ℝ * ⟪g, v⟫_ℝ < 0} = angle u v / Real.pi := by
  have : Nontrivial E := ⟨⟨u, 0, hu⟩⟩
  exact isOrthogonallyInvariant_stdGaussian.measureReal_inner_mul_neg stdGaussian_singleton_zero
    hu hv

/-- Standard Gaussian SimHash sign-collision probability: for `u ≠ 0` and `v ≠ 0`,
`(stdGaussian E).real {g : E | Real.sign ⟪g, u⟫_ℝ = Real.sign ⟪g, v⟫_ℝ} =
  1 - angle u v / Real.pi`. -/
theorem stdGaussian_measureReal_sign_inner_eq {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    (stdGaussian E).real {g : E | Real.sign ⟪g, u⟫_ℝ = Real.sign ⟪g, v⟫_ℝ} =
      1 - angle u v / Real.pi := by
  have : Nontrivial E := ⟨⟨u, 0, hu⟩⟩
  exact isOrthogonallyInvariant_stdGaussian.measureReal_sign_inner_eq stdGaussian_singleton_zero
    hu hv

/-- Uniform unit-sphere random hyperplane separation probability: for `u ≠ 0` and `v ≠ 0`,
`(TauCeti.Probability.uniformSphereMeasure E).real
  {w : sphere (0 : E) 1 | ⟪(w : E), u⟫_ℝ * ⟪(w : E), v⟫_ℝ < 0} = angle u v / Real.pi`. -/
theorem uniformSphereMeasure_measureReal_inner_mul_neg {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    (TauCeti.Probability.uniformSphereMeasure E).real
        {w : sphere (0 : E) 1 | ⟪(w : E), u⟫_ℝ * ⟪(w : E), v⟫_ℝ < 0} =
      angle u v / Real.pi := by
  have : Nontrivial E := ⟨⟨u, 0, hu⟩⟩
  have : IsProbabilityMeasure
      ((TauCeti.Probability.uniformSphereMeasure E).map ((↑) : sphere (0 : E) 1 → E)) :=
    isProbabilityMeasure_map_uniformSphereMeasure
  have hm_sep : MeasurableSet {g : E | ⟪g, u⟫_ℝ * ⟪g, v⟫_ℝ < 0} :=
    isOpen_lt (by fun_prop) continuous_const |>.measurableSet
  have hpush := isOrthogonallyInvariant_map_uniformSphereMeasure.measureReal_inner_mul_neg
    (E := E) map_uniformSphereMeasure_singleton_zero hu hv
  rwa [map_measureReal_apply measurable_subtypeVal hm_sep] at hpush

/-- Uniform unit-sphere sign-collision probability: for `u ≠ 0` and `v ≠ 0`,
`(TauCeti.Probability.uniformSphereMeasure E).real
  {w : sphere (0 : E) 1 | Real.sign ⟪(w : E), u⟫_ℝ = Real.sign ⟪(w : E), v⟫_ℝ} =
  1 - angle u v / Real.pi`. -/
theorem uniformSphereMeasure_measureReal_sign_inner_eq {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    (TauCeti.Probability.uniformSphereMeasure E).real
        {w : sphere (0 : E) 1 | Real.sign ⟪(w : E), u⟫_ℝ = Real.sign ⟪(w : E), v⟫_ℝ} =
      1 - angle u v / Real.pi := by
  have : Nontrivial E := ⟨⟨u, 0, hu⟩⟩
  have : IsProbabilityMeasure
      ((TauCeti.Probability.uniformSphereMeasure E).map ((↑) : sphere (0 : E) 1 → E)) :=
    isProbabilityMeasure_map_uniformSphereMeasure
  have hm_sign : Measurable Real.sign := by
    have heq : Real.sign = fun r : ℝ ↦
        (Iio (0 : ℝ)).indicator (fun _ ↦ (-1 : ℝ)) r +
          (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) r := by
      ext r
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · simp [Real.sign_of_neg hr, hr, not_lt.mpr hr.le]
      · simp
      · simp [Real.sign_of_pos hr, hr, not_lt.mpr hr.le]
    rw [heq]
    exact (measurable_const.indicator measurableSet_Iio).add
      (measurable_const.indicator measurableSet_Ioi)
  have hm_in_u : Measurable (fun g : E ↦ ⟪g, u⟫_ℝ) := by fun_prop
  have hm_in_v : Measurable (fun g : E ↦ ⟪g, v⟫_ℝ) := by fun_prop
  have hm_eq : MeasurableSet {g : E | Real.sign ⟪g, u⟫_ℝ = Real.sign ⟪g, v⟫_ℝ} :=
    measurableSet_eq_fun (hm_sign.comp hm_in_u) (hm_sign.comp hm_in_v)
  have hpush := isOrthogonallyInvariant_map_uniformSphereMeasure.measureReal_sign_inner_eq
    (E := E) map_uniformSphereMeasure_singleton_zero hu hv
  rwa [map_measureReal_apply measurable_subtypeVal hm_eq] at hpush

/-- Concrete non-vacuity sanity check on `EuclideanSpace ℝ (Fin 2)`: the standard basis vectors
have sign-collision probability `1 / 2` under `stdGaussian`. -/
theorem stdGaussian_sign_collision_orthogonal_finTwo :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
      {g | Real.sign ⟪g, e₀⟫_ℝ = Real.sign ⟪g, e₁⟫_ℝ} = 1 / 2 := by
  intro e₀ e₁
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ _ ↦ v 0) h
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrArg (fun v : EuclideanSpace ℝ _ ↦ v 1) h
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  rw [stdGaussian_measureReal_sign_inner_eq he₀ he₁,
    (inner_eq_zero_iff_angle_eq_pi_div_two e₀ e₁).mp horth]
  field_simp [Real.pi_ne_zero]; norm_num

end FiniteDim

end Separation

end ProbabilityTheory
