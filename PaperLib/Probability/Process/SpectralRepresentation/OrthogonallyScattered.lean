module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.VectorMeasure.Integral

/-!
# Orthogonally Scattered Random Measures and Polarized Complex Spectral Measures

This module develops the Hilbert-space and vector-measure foundations for the spectral
representation of second-order stationary processes in `L²(Ω, P; ℂ)`:

1. **Orthogonally scattered `L²(P)`-valued random measures (`OrthogonallyScatteredMeasure`)**:
   modeled canonically via Kolmogorov's isometric stochastic spectral integral
   `stochIntegral : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 P` over a finite control measure `μ` on a measurable
   space `Λ`.
2. **Countably additive random vector measure (`OrthogonallyScatteredMeasure.toVectorMeasure`)**:
   assigns to each measurable set `Δ ⊆ Λ` the random variable `Φ.stochIntegral (1_Δ)` in
   `Lp ℂ 2 P`, forming a genuine `MeasureTheory.VectorMeasure Λ (Lp ℂ 2 P)` whose values on
   disjoint measurable sets are orthogonal in `L²(P)` and satisfy `𝔼[|Φ(Δ)|²] = μ.real Δ`.
3. **Kolmogorov's isometric extension (`OrthogonallyScatteredMeasure.ofSpanDense`)**:
   constructs the unique `OrthogonallyScatteredMeasure` sending a dense-span family
   `e : ι → Lp ℂ 2 μ` to an `L²(P)` family `Z : ι → Lp ℂ 2 P` with matching Gram inner products
   `⟪Z i, Z j⟫_ℂ = ⟪e i, e j⟫_ℂ`, without any finiteness restriction on the index type `ι`.
4. **Polarized complex cross-spectral measures (`polarizedComplexMeasure`)**:
   combines four finite positive measures `ν₁, ν₂, ν₃, ν₄` on `Λ` via complex polarization
   `4⁻¹ * (ν₁ - ν₂ + i ν₃ - i ν₄)` into a `VectorMeasure Λ ℂ` of finite total variation, proves
   the pairing integral formula against `ContinuousLinearMap.mul ℝ ℂ`, and establishes
   sesquilinear cross-covariance identification for pairs of orthogonally scattered measures.

## Main declarations (in `PaperLib.ProbabilityTheory`)

* `OrthogonallyScatteredMeasure`: orthogonally scattered `L²(P)`-valued random spectral measure
  with control measure `μ`.
* `OrthogonallyScatteredMeasure.id`: canonical self-representation on `(Λ, μ)`.
* `OrthogonallyScatteredMeasure.toVectorMeasure`: the induced countably additive
  `VectorMeasure Λ (Lp ℂ 2 P)`.
* `OrthogonallyScatteredMeasure.stochIntegral_indicatorConstLp`,
  `OrthogonallyScatteredMeasure.integral_mul_conj_stochIntegral`,
  `OrthogonallyScatteredMeasure.integral_mul_conj_toVectorMeasure`,
  `OrthogonallyScatteredMeasure.integral_mul_conj_toVectorMeasure_of_disjoint`,
  `OrthogonallyScatteredMeasure.integral_mul_conj_toVectorMeasure_self`:
  stochastic integral and `L²(P)` orthogonality calculus.
* `OrthogonallyScatteredMeasure.norm_linearCombination_sq_eq`,
  `OrthogonallyScatteredMeasure.ofSpanDense`,
  `OrthogonallyScatteredMeasure.ofSpanDense_stochIntegral_apply`,
  `OrthogonallyScatteredMeasure.eq_ofSpanDense_of_forall_stochIntegral_eq`,
  `OrthogonallyScatteredMeasure.ext_of_span_dense`:
  Kolmogorov isometric extension and uniqueness from a dense-span family.
* `polarizedComplexMeasure`, `variation_polarizedComplexMeasure_le`,
  `isFiniteMeasure_variation_polarizedComplexMeasure`,
  `integral_polarizedComplexMeasure_of_integrable`, `integral_polarizedComplexMeasure`:
  polarized complex vector measures, finite total variation, and vector-measure integration.
* `OrthogonallyScatteredMeasure.integral_mul_conj_toVectorMeasure_eq_polarized`:
  cross-spectral expectation identity from agreement on a dense-span family.

## References

* N . Modarresi, S . Rezakhah, *A new structure for analyzing discrete scale invariant
  processes: Covariance and Spectra*, arXiv:1003.1187 (2010) (source licensed under CC BY 3.0).
-/

public section

open Complex ComplexConjugate Filter Finset MeasureTheory Set
open scoped ENNReal Function InnerProductSpace NNReal symmDiff Topology

namespace PaperLib.ProbabilityTheory

/-! ### Orthogonally Scattered `L²(P)`-Valued Random Measures -/

section OrthogonallyScattered

/-- An orthogonally scattered `L²(Ω, P; ℂ)`-valued random spectral measure on a measurable space
`Λ` with finite control measure `μ`, represented by Kolmogorov's isometric stochastic spectral
integral `stochIntegral : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 P`. -/
@[ext]
structure OrthogonallyScatteredMeasure (Λ : Type*) [MeasurableSpace Λ] (μ : Measure Λ)
    [IsFiniteMeasure μ] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) where
  /-- Kolmogorov's isometric stochastic spectral integral from `L²(μ)` into `L²(P)`. -/
  stochIntegral : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 P

namespace OrthogonallyScatteredMeasure

section Id

variable {Λ : Type*} [MeasurableSpace Λ]

/-- The canonical tautological orthogonally scattered spectral measure on `(Λ, μ)` whose
stochastic integral is the identity isometry on `Lp ℂ 2 μ`. -/
noncomputable def id (μ : Measure Λ) [IsFiniteMeasure μ] : OrthogonallyScatteredMeasure Λ μ μ where
  stochIntegral := LinearIsometry.id

/-- Definitional unfolding of `OrthogonallyScatteredMeasure.id`. -/
theorem id_def (μ : Measure Λ) [IsFiniteMeasure μ] :
    id μ = ⟨LinearIsometry.id⟩ := by rfl

@[simp, grind =]
theorem id_stochIntegral_apply {μ : Measure Λ} [IsFiniteMeasure μ] (f : Lp ℂ 2 μ) :
    (id μ).stochIntegral f = f := by rfl

end Id

section Basic

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsFiniteMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem sum_indicatorConstLp_eq_biUnion {f : ℕ → Set Λ}
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) (s : Finset ℕ) :
    (∑ i ∈ s, indicatorConstLp 2 (hf i) (measure_ne_top μ (f i)) (1 : ℂ)) =
      indicatorConstLp 2 (s.measurableSet_biUnion fun i _ ↦ hf i)
        (measure_ne_top μ (⋃ i ∈ s, f i)) (1 : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hdisj : Disjoint (f a) (⋃ i ∈ s, f i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hd fun hia ↦ ha (hia ▸ hi)
    have hmeas_s : MeasurableSet (⋃ i ∈ s, f i) := s.measurableSet_biUnion fun i _ ↦ hf i
    have hunion : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by simp
    rw [Finset.sum_insert ha, ih,
      ← indicatorConstLp_disjoint_union (hf a) hmeas_s (measure_ne_top μ _)
        (measure_ne_top μ _) hdisj (1 : ℂ)]
    exact (indicatorConstLp_inj ((hf a).union hmeas_s) _ _ _ one_ne_zero).mpr
      (by rw [hunion])

private theorem hasSum_indicatorConstLp_iUnion {f : ℕ → Set Λ}
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) :
    HasSum (fun i ↦ indicatorConstLp 2 (hf i) (measure_ne_top μ (f i)) (1 : ℂ))
      (indicatorConstLp 2 (MeasurableSet.iUnion hf) (measure_ne_top μ (⋃ i, f i)) (1 : ℂ)) := by
  rw [HasSum]
  let U : Set Λ := ⋃ i, f i
  have hU : MeasurableSet U := MeasurableSet.iUnion hf
  let t : Finset ℕ → Set Λ := fun s ↦ ⋃ i ∈ s, f i
  have ht : ∀ s, MeasurableSet (t s) := fun s ↦ s.measurableSet_biUnion fun i _ ↦ hf i
  have hsum_eq : (fun s : Finset ℕ ↦
      ∑ i ∈ s, indicatorConstLp 2 (hf i) (measure_ne_top μ (f i)) (1 : ℂ)) =
      fun s ↦ indicatorConstLp 2 (ht s) (measure_ne_top μ (t s)) (1 : ℂ) :=
    funext (sum_indicatorConstLp_eq_biUnion hf hd)
  rw [hsum_eq]
  refine tendsto_indicatorConstLp_set (by simp : (2 : ℝ≥0∞) ≠ ∞) ?_
  let rem : ℕ → Set Λ := fun N ↦ U \ t (Finset.range N)
  have hrem_meas : ∀ N, MeasurableSet (rem N) := fun N ↦ hU.diff (ht (Finset.range N))
  have hrem_anti : Antitone rem := fun m n hmn ↦
    Set.sdiff_subset_sdiff_right (biUnion_subset_biUnion_left (Finset.range_mono hmn))
  have hrem_inter : (⋂ N, rem N) = ∅ := by
    ext x
    simp only [mem_iInter, rem, Set.mem_sdiff, U, t, mem_iUnion, Finset.mem_range,
      mem_empty_iff_false, iff_false]
    intro hx
    rcases (hx 0).1 with ⟨i, hi⟩
    exact (hx (i + 1)).2 ⟨i, Nat.lt_succ_self i, hi⟩
  have hrem_lim : Tendsto (fun N ↦ μ (rem N)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (fun N ↦ (hrem_meas N).nullMeasurableSet) hrem_anti
      ⟨0, measure_ne_top μ _⟩
    rwa [hrem_inter, measure_empty] at h
  rw [ENNReal.tendsto_nhds_zero] at hrem_lim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := (hrem_lim ε hε).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨Finset.range N, fun s hs ↦ ?_⟩
  have htsU : t s ⊆ U := iUnion₂_subset fun i _ ↦ subset_iUnion f i
  have hsymm : t s ∆ U = U \ t s := symmDiff_of_le htsU
  have hsub : U \ t s ⊆ rem N := Set.sdiff_subset_sdiff_right (biUnion_subset_biUnion_left hs)
  exact (hsymm ▸ measure_mono hsub).trans (hN N le_rfl)

variable (μ) in
/-- Partial sums of disjoint set indicators `∑ i < N, 1_{f i}` converge in `Lp ℂ 2 μ` to the
indicator of the countable union `⋃ i, f i`. -/
theorem tendsto_sum_range_indicatorConstLp {f : ℕ → Set Λ}
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) :
    Tendsto
      (fun N ↦ ∑ i ∈ Finset.range N, indicatorConstLp 2 (hf i) (measure_ne_top μ (f i)) (1 : ℂ))
      atTop
      (𝓝 (indicatorConstLp 2 (MeasurableSet.iUnion hf) (measure_ne_top μ (⋃ i, f i)) (1 : ℂ))) :=
  (hasSum_indicatorConstLp_iUnion hf hd).tendsto_sum_nat

/-- The countably additive `Lp ℂ 2 P`-valued vector measure associated to an orthogonally
scattered spectral measure `Φ`, sending each measurable set `Δ` to `Φ.stochIntegral (1_Δ)` and
non-measurable sets to `0`. -/
noncomputable def toVectorMeasure (Φ : OrthogonallyScatteredMeasure Λ μ P) :
    VectorMeasure Λ (Lp ℂ 2 P) where
  measureOf' Δ := by
    classical exact
      if hΔ : MeasurableSet Δ then
        Φ.stochIntegral (indicatorConstLp 2 hΔ (measure_ne_top μ Δ) 1)
      else 0
  empty' := by simp
  not_measurable' _ hΔ := by classical exact dite_eq_right hΔ
  m_iUnion' f hf hd := by
    classical
    simp only [hf, MeasurableSet.iUnion hf, ↓reduceDIte]
    exact (hasSum_indicatorConstLp_iUnion hf hd).map
      Φ.stochIntegral.toLinearMap.toAddMonoidHom Φ.stochIntegral.continuous

/-- Definitional characterization of `toVectorMeasure` on arbitrary sets. -/
theorem toVectorMeasure_def (Φ : OrthogonallyScatteredMeasure Λ μ P) (Δ : Set Λ) :
    Φ.toVectorMeasure Δ = by
      classical exact
        if hΔ : MeasurableSet Δ then
          Φ.stochIntegral (indicatorConstLp 2 hΔ (measure_ne_top μ Δ) 1)
        else 0 := by rfl

theorem toVectorMeasure_apply_of_measurableSet (Φ : OrthogonallyScatteredMeasure Λ μ P)
    {Δ : Set Λ} (hΔ : MeasurableSet Δ) :
    Φ.toVectorMeasure Δ = Φ.stochIntegral (indicatorConstLp 2 hΔ (measure_ne_top μ Δ) 1) := by
  classical
  simp [toVectorMeasure_def, hΔ]

@[grind =]
theorem toVectorMeasure_empty (Φ : OrthogonallyScatteredMeasure Λ μ P) :
    Φ.toVectorMeasure ∅ = 0 :=
  Φ.toVectorMeasure.empty

/-- Finite additivity of `Φ.toVectorMeasure` on disjoint measurable sets. -/
@[grind =]
theorem toVectorMeasure_union (Φ : OrthogonallyScatteredMeasure Λ μ P) {Δ₁ Δ₂ : Set Λ}
    (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂) (hdisj : Disjoint Δ₁ Δ₂) :
    Φ.toVectorMeasure (Δ₁ ∪ Δ₂) = Φ.toVectorMeasure Δ₁ + Φ.toVectorMeasure Δ₂ :=
  Φ.toVectorMeasure.of_union hdisj hΔ₁ hΔ₂

/-- The stochastic integral of a constant indicator `c • 1_Δ` equals `c • Φ.toVectorMeasure Δ`. -/
@[simp, grind =]
theorem stochIntegral_indicatorConstLp (Φ : OrthogonallyScatteredMeasure Λ μ P) {Δ : Set Λ}
    (hΔ : MeasurableSet Δ) (hμΔ : μ Δ ≠ ∞) (c : ℂ) :
    Φ.stochIntegral (indicatorConstLp 2 hΔ hμΔ c) = c • Φ.toVectorMeasure Δ := by
  have heq : indicatorConstLp 2 hΔ hμΔ c =
      c • indicatorConstLp 2 hΔ (measure_ne_top μ Δ) (1 : ℂ) := by
    ext1
    have h1 := @indicatorConstLp_coeFn _ _ _ 2 μ _ Δ hΔ hμΔ c
    have h2 := Lp.coeFn_smul c (indicatorConstLp 2 hΔ (measure_ne_top μ Δ) (1 : ℂ))
    have h3 := @indicatorConstLp_coeFn _ _ _ 2 μ _ Δ hΔ (measure_ne_top μ Δ) (1 : ℂ)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx2, Pi.smul_apply, hx3]
    by_cases hx : x ∈ Δ <;> simp [hx]
  rw [heq, Φ.stochIntegral.map_smul, toVectorMeasure_apply_of_measurableSet Φ hΔ]

/-- Isometric preservation of `L²` inner products by `Φ.stochIntegral`. -/
@[grind =]
theorem inner_stochIntegral (Φ : OrthogonallyScatteredMeasure Λ μ P) (f g : Lp ℂ 2 μ) :
    ⟪Φ.stochIntegral f, Φ.stochIntegral g⟫_ℂ = ⟪f, g⟫_ℂ :=
  Φ.stochIntegral.inner_map_map f g

/-- Pointwise products `ω ↦ (Φ.stochIntegral f) ω * conj ((Φ.stochIntegral g) ω)` are `P`-integrable
for all `f, g : Lp ℂ 2 μ`. -/
theorem integrable_mul_conj_stochIntegral (Φ : OrthogonallyScatteredMeasure Λ μ P)
    (f g : Lp ℂ 2 μ) :
    Integrable (fun ω ↦ (Φ.stochIntegral f) ω * conj ((Φ.stochIntegral g) ω)) P := by
  have h := L2.integrable_inner (𝕜 := ℂ) (Φ.stochIntegral g) (Φ.stochIntegral f)
  exact h.congr (Eventually.of_forall fun ω ↦ by simp)

/-- Kolmogorov's `L²` cross-covariance isometry:
`∫ ω, (Φ.stochIntegral f) ω * conj ((Φ.stochIntegral g) ω) ∂P = ∫ x, f x * conj (g x) ∂μ`. -/
@[simp]
theorem integral_mul_conj_stochIntegral (Φ : OrthogonallyScatteredMeasure Λ μ P)
    (f g : Lp ℂ 2 μ) :
    (∫ ω, (Φ.stochIntegral f) ω * conj ((Φ.stochIntegral g) ω) ∂P) =
      ∫ x, f x * conj (g x) ∂μ := by
  have hL : (∫ ω, (Φ.stochIntegral f) ω * conj ((Φ.stochIntegral g) ω) ∂P) =
      ⟪Φ.stochIntegral g, Φ.stochIntegral f⟫_ℂ := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp)
  have hR : (∫ x, f x * conj (g x) ∂μ) = ⟪g, f⟫_ℂ := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
  rw [hL, hR, Φ.stochIntegral.inner_map_map]

/-- Covariance of `Φ.toVectorMeasure` on arbitrary measurable sets `Δ₁` and `Δ₂`:
`∫ ω, (Φ.toVectorMeasure Δ₁) ω * conj ((Φ.toVectorMeasure Δ₂) ω) ∂P = μ.real (Δ₁ ∩ Δ₂)`. -/
theorem integral_mul_conj_toVectorMeasure (Φ : OrthogonallyScatteredMeasure Λ μ P)
    {Δ₁ Δ₂ : Set Λ} (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂) :
    (∫ ω, (Φ.toVectorMeasure Δ₁) ω * conj ((Φ.toVectorMeasure Δ₂) ω) ∂P) =
      (μ.real (Δ₁ ∩ Δ₂) : ℂ) := by
  rw [toVectorMeasure_apply_of_measurableSet Φ hΔ₁,
    toVectorMeasure_apply_of_measurableSet Φ hΔ₂,
    integral_mul_conj_stochIntegral]
  have hR : (∫ x, (indicatorConstLp 2 hΔ₁ (measure_ne_top μ Δ₁) (1 : ℂ)) x *
      conj ((indicatorConstLp 2 hΔ₂ (measure_ne_top μ Δ₂) (1 : ℂ)) x) ∂μ) =
      ⟪indicatorConstLp 2 hΔ₂ (measure_ne_top μ Δ₂) (1 : ℂ),
        indicatorConstLp 2 hΔ₁ (measure_ne_top μ Δ₁) (1 : ℂ)⟫_ℂ := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
  rw [hR, L2.inner_indicatorConstLp_one_indicatorConstLp_one hΔ₂ hΔ₁, Set.inter_comm Δ₂ Δ₁]
  simp

/-- Orthogonal scattering property: for disjoint measurable sets `Δ₁` and `Δ₂`,
`Φ.toVectorMeasure Δ₁` and `Φ.toVectorMeasure Δ₂` are orthogonal in `L²(P)`. -/
theorem integral_mul_conj_toVectorMeasure_of_disjoint (Φ : OrthogonallyScatteredMeasure Λ μ P)
    {Δ₁ Δ₂ : Set Λ} (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂)
    (hdisj : Disjoint Δ₁ Δ₂) :
    (∫ ω, (Φ.toVectorMeasure Δ₁) ω * conj ((Φ.toVectorMeasure Δ₂) ω) ∂P) = 0 := by
  rw [integral_mul_conj_toVectorMeasure Φ hΔ₁ hΔ₂, hdisj.inter_eq, measureReal_empty, ofReal_zero]

/-- Variance control identity: for every measurable set `Δ`,
`∫ ω, (Φ.toVectorMeasure Δ) ω * conj ((Φ.toVectorMeasure Δ) ω) ∂P = μ.real Δ`. -/
@[simp]
theorem integral_mul_conj_toVectorMeasure_self (Φ : OrthogonallyScatteredMeasure Λ μ P)
    {Δ : Set Λ} (hΔ : MeasurableSet Δ) :
    (∫ ω, (Φ.toVectorMeasure Δ) ω * conj ((Φ.toVectorMeasure Δ) ω) ∂P) = (μ.real Δ : ℂ) := by
  rw [integral_mul_conj_toVectorMeasure Φ hΔ hΔ, Set.inter_self]

end Basic

/-! ### Kolmogorov's Isometric Extension from Dense-Span Families -/

section LinearCombinationNorm

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Any two families `e : ι → Lp ℂ 2 μ` and `Z : ι → Lp ℂ 2 P` with identical Gram inner products
have identical squared norms on all finite `ℂ`-linear combinations. -/
theorem norm_linearCombination_sq_eq {ι : Type*} {e : ι → Lp ℂ 2 μ} {Z : ι → Lp ℂ 2 P}
    (hZ : ∀ i j : ι, ⟪Z i, Z j⟫_ℂ = ⟪e i, e j⟫_ℂ) (c : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ Z c‖ ^ 2 = ‖Finsupp.linearCombination ℂ e c‖ ^ 2 := by
  have hinner :
      ⟪Finsupp.linearCombination ℂ Z c, Finsupp.linearCombination ℂ Z c⟫_ℂ =
        ⟪Finsupp.linearCombination ℂ e c, Finsupp.linearCombination ℂ e c⟫_ℂ := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hZ j i]
  have hZ_re := norm_sq_eq_re_inner (𝕜 := ℂ) (Finsupp.linearCombination ℂ Z c)
  have he_re := norm_sq_eq_re_inner (𝕜 := ℂ) (Finsupp.linearCombination ℂ e c)
  rw [hZ_re, he_re, hinner]

/-- Any two families `e : ι → Lp ℂ 2 μ` and `Z : ι → Lp ℂ 2 P` with identical Gram inner products
have identical norms on all finite `ℂ`-linear combinations. -/
theorem norm_linearCombination_eq {ι : Type*} {e : ι → Lp ℂ 2 μ} {Z : ι → Lp ℂ 2 P}
    (hZ : ∀ i j : ι, ⟪Z i, Z j⟫_ℂ = ⟪e i, e j⟫_ℂ) (c : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ Z c‖ = ‖Finsupp.linearCombination ℂ e c‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_linearCombination_sq_eq hZ c)

end LinearCombinationNorm

section KolmogorovExtension

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsFiniteMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Kolmogorov's isometric extension constructor.** Given an arbitrarily indexed family
`e : ι → Lp ℂ 2 μ` whose `ℂ`-linear span is dense in `Lp ℂ 2 μ` and a family `Z : ι → Lp ℂ 2 P`
preserving all pairwise `L²` inner products `⟪Z i, Z j⟫_ℂ = ⟪e i, e j⟫_ℂ`, extends `e i ↦ Z i`
uniquely to an `OrthogonallyScatteredMeasure Λ μ P`. -/
noncomputable def ofSpanDense {ι : Type*} {e : ι → Lp ℂ 2 μ} {Z : ι → Lp ℂ 2 P}
    (he : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (hZ : ∀ i j : ι, ⟪Z i, Z j⟫_ℂ = ⟪e i, e j⟫_ℂ) :
    OrthogonallyScatteredMeasure Λ μ P where
  stochIntegral :=
    (Finsupp.linearCombination ℂ Z).extendOfIsometry
      (by
        rw [denseRange_iff_closure_range, ← LinearMap.coe_range,
          Finsupp.range_linearCombination, ← Submodule.topologicalClosure_coe, he,
          Submodule.top_coe])
      (norm_linearCombination_eq hZ)

/-- Definitional unfolding of `OrthogonallyScatteredMeasure.ofSpanDense`. -/
theorem ofSpanDense_def {ι : Type*} {e : ι → Lp ℂ 2 μ} {Z : ι → Lp ℂ 2 P}
    (he : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (hZ : ∀ i j : ι, ⟪Z i, Z j⟫_ℂ = ⟪e i, e j⟫_ℂ) :
    (ofSpanDense he hZ).stochIntegral =
      (Finsupp.linearCombination ℂ Z).extendOfIsometry
        (by
          rw [denseRange_iff_closure_range, ← LinearMap.coe_range,
            Finsupp.range_linearCombination, ← Submodule.topologicalClosure_coe, he,
            Submodule.top_coe])
        (norm_linearCombination_eq hZ) := by rfl

/-- `ofSpanDense` maps each spanning generator `e i` to `Z i`. -/
@[simp]
theorem ofSpanDense_stochIntegral_apply {ι : Type*} {e : ι → Lp ℂ 2 μ} {Z : ι → Lp ℂ 2 P}
    (he : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (hZ : ∀ i j : ι, ⟪Z i, Z j⟫_ℂ = ⟪e i, e j⟫_ℂ) (i : ι) :
    (ofSpanDense he hZ).stochIntegral (e i) = Z i := by
  have he_single : Finsupp.linearCombination ℂ e (Finsupp.single i 1) = e i := by simp
  have hZ_single : Finsupp.linearCombination ℂ Z (Finsupp.single i 1) = Z i := by simp
  rw [ofSpanDense_def, ← he_single, ← hZ_single, LinearMap.extendOfIsometry_eq]

/-- Two orthogonally scattered measures agreeing on a dense-span family `e : ι → Lp ℂ 2 μ` are
equal. -/
theorem ext_of_span_dense {ι : Type*} {e : ι → Lp ℂ 2 μ}
    (he : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    {Φ₁ Φ₂ : OrthogonallyScatteredMeasure Λ μ P}
    (h : ∀ i : ι, Φ₁.stochIntegral (e i) = Φ₂.stochIntegral (e i)) :
    Φ₁ = Φ₂ := by
  ext1
  apply LinearIsometry.ext
  have hmem : ∀ x ∈ Submodule.span ℂ (Set.range e),
      Φ₁.stochIntegral x = Φ₂.stochIntegral x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      exact h i
    | zero => simp
    | add _ _ _ _ ihx ihy => rw [map_add, map_add, ihx, ihy]
    | smul c _ _ ihx => rw [map_smul, map_smul, ihx]
  intro x
  have htop : x ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure := by
    rw [he]; trivial
  have hxcl : x ∈ closure (Submodule.span ℂ (Set.range e) : Set (Lp ℂ 2 μ)) := by
    rwa [← Submodule.topologicalClosure_coe]
  exact closure_minimal (fun y hy ↦ hmem y hy)
    (isClosed_eq Φ₁.stochIntegral.continuous Φ₂.stochIntegral.continuous) hxcl

/-- Uniqueness of Kolmogorov's extension: any `OrthogonallyScatteredMeasure` sending `e i` to `Z i`
for all `i : ι` coincides with `ofSpanDense he hZ`. -/
theorem eq_ofSpanDense_of_forall_stochIntegral_eq {ι : Type*} {e : ι → Lp ℂ 2 μ}
    {Z : ι → Lp ℂ 2 P}
    (he : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (hZ : ∀ i j : ι, ⟪Z i, Z j⟫_ℂ = ⟪e i, e j⟫_ℂ)
    {Φ : OrthogonallyScatteredMeasure Λ μ P}
    (hΦ : ∀ i : ι, Φ.stochIntegral (e i) = Z i) :
    Φ = ofSpanDense he hZ :=
  ext_of_span_dense he fun i ↦ (hΦ i).trans (ofSpanDense_stochIntegral_apply he hZ i).symm

end KolmogorovExtension

end OrthogonallyScatteredMeasure

end OrthogonallyScattered

/-! ### Polarized Complex Cross-Spectral Measures -/

section PolarizedComplexMeasure

variable {Λ : Type*} [MeasurableSpace Λ]

/-- Embedding of a finite nonnegative measure `ν` into `VectorMeasure Λ ℂ` via `Δ ↦ (ν.real Δ : ℂ)`
on measurable sets. -/
private noncomputable def measureToComplexVectorMeasure (ν : Measure Λ) [IsFiniteMeasure ν] :
    VectorMeasure Λ ℂ :=
  ν.toSignedMeasure.mapRange Complex.ofRealCLM.toLinearMap.toAddMonoidHom
    Complex.ofRealCLM.continuous

private theorem measureToComplexVectorMeasure_apply_of_measurableSet (ν : Measure Λ)
    [IsFiniteMeasure ν] {Δ : Set Λ} (hΔ : MeasurableSet Δ) :
    measureToComplexVectorMeasure ν Δ = (ν.real Δ : ℂ) := by
  change Complex.ofRealCLM (ν.toSignedMeasure Δ) = (ν.real Δ : ℂ)
  rw [Measure.toSignedMeasure_apply_measurable hΔ]
  rfl

private theorem variation_measureToComplexVectorMeasure (ν : Measure Λ) [IsFiniteMeasure ν] :
    (measureToComplexVectorMeasure ν).variation = ν := by
  have henorm : ∀ E, MeasurableSet E → ‖measureToComplexVectorMeasure ν E‖ₑ = ν E := by
    intro E hE
    rw [measureToComplexVectorMeasure_apply_of_measurableSet ν hE, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
      ofReal_measureReal (measure_ne_top ν E)]
  apply le_antisymm
  · exact MeasureTheory.VectorMeasure.variation_le_of_forall_eNorm_le fun E hE ↦ (henorm E hE).le
  · refine Measure.le_iff.mpr fun E hE ↦ ?_
    exact (henorm E hE).symm.le.trans (MeasureTheory.VectorMeasure.eNorm_measure_le_variation _ E)

private theorem integral_mul_measureToComplexVectorMeasure (ν : Measure Λ) [IsFiniteMeasure ν]
    (f : Λ → ℂ) :
    (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; measureToComplexVectorMeasure ν]) =
      ∫ x, f x ∂ν := by
  rw [VectorMeasure.integral_eq_setToFun, ← VectorMeasure.integral_toSignedMeasure (μ := ν),
    VectorMeasure.integral_eq_setToFun]
  have hvar1 : (measureToComplexVectorMeasure ν).variation = ν :=
    variation_measureToComplexVectorMeasure ν
  have hvar2 : ν.toSignedMeasure.variation = ν := Measure.variation_toSignedMeasure
  have htrans : ⇑((measureToComplexVectorMeasure ν).transpose (ContinuousLinearMap.mul ℝ ℂ)) =
      ⇑(ν.toSignedMeasure.transpose (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip) := by
    apply DFunLike.coe_fn_eq.mpr
    ext s hsm z : 2
    change z * (measureToComplexVectorMeasure ν s) = (ν.toSignedMeasure s) • z
    rw [measureToComplexVectorMeasure_apply_of_measurableSet ν hsm,
      Measure.toSignedMeasure_apply_measurable hsm, Complex.real_smul, mul_comm]
  have hdom := htrans ▸ dominatedFinMeasAdditive_cbmApplyMeasure ν.toSignedMeasure
    (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip
  exact (setToFun_congr_measure 1 1 ENNReal.one_ne_top ENNReal.one_ne_top
    (by simp [hvar1, hvar2]) (by simp [hvar1, hvar2]) _ hdom f).trans
    (setToFun_congr_left hdom _ htrans f)

private theorem integral_mul_complex_smul_vectorMeasure (c : ℂ) (μ : VectorMeasure Λ ℂ)
    (f : Λ → ℂ) :
    (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; c • μ]) =
      c * ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : (0 : ℂ) • μ = 0 := by ext s _; simp
    rw [h0, zero_mul]
    simp
  have hvar : (c • μ).variation = ‖c‖₊ • μ.variation := VectorMeasure.variation_smul
  have hint_iff : ∀ g : Λ → ℂ, (c • μ).Integrable g ↔ μ.Integrable g := by
    intro g
    simp only [VectorMeasure.Integrable, hvar]
    rw [← Measure.coe_nnreal_smul]
    exact integrable_smul_measure (ENNReal.coe_ne_zero.mpr (nnNorm_ne_zero_iff.mpr hc))
      ENNReal.coe_ne_top
  by_cases hf : μ.Integrable f; swap
  · rw [VectorMeasure.integral_undef (mt (hint_iff f).mp hf), VectorMeasure.integral_undef hf,
      mul_zero]
  apply hf.induction (P := fun g ↦
    (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; c • μ]) =
      c * ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; μ])
  · intro z s hs hμs
    have hcs : (c • μ).variation s ≠ ∞ := by
      rw [hvar, smul_apply, ENNReal.smul_def]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top hμs.ne
    rw [VectorMeasure.integral_eq_setToFun, VectorMeasure.integral_eq_setToFun,
      setToFun_indicator_const _ hs hcs z, setToFun_indicator_const _ hs hμs.ne z]
    change z * (c * μ s) = c * (z * μ s)
    ring
  · intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
    rw [VectorMeasure.integral_add ((hint_iff f₁).mpr hf₁) ((hint_iff f₂).mpr hf₂),
      VectorMeasure.integral_add hf₁ hf₂, ih₁, ih₂, mul_add]
  · have hle : (c • μ).variation ≤ (‖c‖₊ : ℝ≥0∞) • μ.variation := by
      rw [hvar]; rfl
    have hL : Continuous fun g : Λ →₁[μ.variation] ℂ ↦
        ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; c • μ] := by
      have heq : (fun g : Λ →₁[μ.variation] ℂ ↦
          ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; c • μ]) =
          fun g : Λ →₁[μ.variation] ℂ ↦
            ∫ᵛ x, ((Integrable.of_measure_le_smul ENNReal.coe_ne_top hle
              (L1.integrable_coeFn g)).toL1 g) x ∂[ContinuousLinearMap.mul ℝ ℂ; c • μ] := by
        ext1 g
        exact VectorMeasure.integral_congr_ae (Integrable.coeFn_toL1 _).symm
      rw [heq]
      exact VectorMeasure.continuous_integral.comp
        (continuous_L1_toL1 (‖c‖₊ : ℝ≥0∞) ENNReal.coe_ne_top hle)
    have hR : Continuous fun g : Λ →₁[μ.variation] ℂ ↦
        c * ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
      continuous_const.mul VectorMeasure.continuous_integral
    exact isClosed_eq hL hR
  · intro f₁ f₂ hfg _ ih
    have hfg' : f₁ =ᵐ[(c • μ).variation] f₂ := by
      rw [hvar]
      exact Measure.ae_smul_measure hfg _
    rw [← VectorMeasure.integral_congr_ae hfg', ih, VectorMeasure.integral_congr_ae hfg]

/-- **Polarized complex cross-spectral measure.** Combines four finite nonnegative measures
`ν₁, ν₂, ν₃, ν₄` on `Λ` into the complex vector measure
`Δ ↦ 4⁻¹ * (ν₁.real Δ - ν₂.real Δ + i * ν₃.real Δ - i * ν₄.real Δ)` on measurable sets `Δ`. -/
noncomputable def polarizedComplexMeasure (ν₁ ν₂ ν₃ ν₄ : Measure Λ)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₃] [IsFiniteMeasure ν₄] :
    VectorMeasure Λ ℂ where
  measureOf' Δ := by
    classical exact
      if MeasurableSet Δ then
        (4 : ℂ)⁻¹ * ((ν₁.real Δ : ℂ) - (ν₂.real Δ : ℂ) +
          Complex.I * (ν₃.real Δ : ℂ) - Complex.I * (ν₄.real Δ : ℂ))
      else 0
  empty' := by simp
  not_measurable' _ hΔ := by classical exact ite_eq_right hΔ
  m_iUnion' f hf hd := by
    classical
    have hreal : ∀ (ν : Measure Λ) [IsFiniteMeasure ν],
        HasSum (fun i ↦ (ν.real (f i) : ℂ)) (ν.real (⋃ i, f i) : ℂ) := by
      intro ν _
      have hs : HasSum (fun i ↦ ν.real (f i)) (ν.real (⋃ i, f i)) := by
        simp only [measure_iUnion hd hf, measureReal_def]
        rw [ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _]
        exact (summable_measure_toReal hf hd).hasSum
      exact hs.map Complex.ofRealLI.toLinearMap.toAddMonoidHom Complex.continuous_ofReal
    have hcomb : HasSum
        (fun i ↦ (4 : ℂ)⁻¹ * ((ν₁.real (f i) : ℂ) - (ν₂.real (f i) : ℂ) +
          Complex.I * (ν₃.real (f i) : ℂ) - Complex.I * (ν₄.real (f i) : ℂ)))
        ((4 : ℂ)⁻¹ * ((ν₁.real (⋃ i, f i) : ℂ) - (ν₂.real (⋃ i, f i) : ℂ) +
          Complex.I * (ν₃.real (⋃ i, f i) : ℂ) - Complex.I * (ν₄.real (⋃ i, f i) : ℂ))) :=
      (((hreal ν₁).sub (hreal ν₂)).add ((hreal ν₃).mul_left Complex.I) |>.sub
        ((hreal ν₄).mul_left Complex.I)).mul_left (4 : ℂ)⁻¹
    simpa only [hf, MeasurableSet.iUnion hf, ite_true] using hcomb

/-- Definitional formula for `polarizedComplexMeasure` on arbitrary sets. -/
theorem polarizedComplexMeasure_def (ν₁ ν₂ ν₃ ν₄ : Measure Λ)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₃] [IsFiniteMeasure ν₄]
    (Δ : Set Λ) :
    polarizedComplexMeasure ν₁ ν₂ ν₃ ν₄ Δ = by
      classical exact
        if MeasurableSet Δ then
          (4 : ℂ)⁻¹ * ((ν₁.real Δ : ℂ) - (ν₂.real Δ : ℂ) +
            Complex.I * (ν₃.real Δ : ℂ) - Complex.I * (ν₄.real Δ : ℂ))
        else 0 := by rfl

@[simp, grind =]
theorem polarizedComplexMeasure_apply_of_measurableSet (ν₁ ν₂ ν₃ ν₄ : Measure Λ)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₃] [IsFiniteMeasure ν₄]
    {Δ : Set Λ} (hΔ : MeasurableSet Δ) :
    polarizedComplexMeasure ν₁ ν₂ ν₃ ν₄ Δ =
      (4 : ℂ)⁻¹ * ((ν₁.real Δ : ℂ) - (ν₂.real Δ : ℂ) +
        Complex.I * (ν₃.real Δ : ℂ) - Complex.I * (ν₄.real Δ : ℂ)) := by
  rw [polarizedComplexMeasure_def, ite_eq_left hΔ]

private theorem polarizedComplexMeasure_eq_linear_comb (ν₁ ν₂ ν₃ ν₄ : Measure Λ)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₃] [IsFiniteMeasure ν₄] :
    polarizedComplexMeasure ν₁ ν₂ ν₃ ν₄ =
      (4 : ℂ)⁻¹ • ((measureToComplexVectorMeasure ν₁ - measureToComplexVectorMeasure ν₂) +
        (Complex.I • measureToComplexVectorMeasure ν₃ -
          Complex.I • measureToComplexVectorMeasure ν₄)) := by
  ext Δ hΔ
  rw [polarizedComplexMeasure_apply_of_measurableSet _ _ _ _ hΔ]
  simp only [smul_apply, add_apply, sub_apply,
    measureToComplexVectorMeasure_apply_of_measurableSet _ hΔ, smul_eq_mul]
  ring

/-- The total variation of `polarizedComplexMeasure ν₁ ν₂ ν₃ ν₄` is dominated by
`4⁻¹ • (ν₁ + ν₂ + ν₃ + ν₄)`. -/
theorem variation_polarizedComplexMeasure_le (ν₁ ν₂ ν₃ ν₄ : Measure Λ)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₃] [IsFiniteMeasure ν₄] :
    (polarizedComplexMeasure ν₁ ν₂ ν₃ ν₄).variation ≤ (4⁻¹ : ℝ≥0) • (ν₁ + ν₂ + ν₃ + ν₄) := by
  rw [polarizedComplexMeasure_eq_linear_comb, VectorMeasure.variation_smul]
  have hnorm4 : ‖(4 : ℂ)⁻¹‖₊ = (4⁻¹ : ℝ≥0) := by
    ext; simp
  rw [hnorm4]
  gcongr
  have h1 : (measureToComplexVectorMeasure ν₁ - measureToComplexVectorMeasure ν₂).variation ≤
      ν₁ + ν₂ := by
    refine VectorMeasure.variation_sub_le.trans ?_
    rw [variation_measureToComplexVectorMeasure, variation_measureToComplexVectorMeasure]
  have h2 : (Complex.I • measureToComplexVectorMeasure ν₃ -
      Complex.I • measureToComplexVectorMeasure ν₄).variation ≤ ν₃ + ν₄ := by
    refine VectorMeasure.variation_sub_le.trans ?_
    rw [VectorMeasure.variation_smul, VectorMeasure.variation_smul, Complex.nnNorm_I, one_smul,
      one_smul, variation_measureToComplexVectorMeasure, variation_measureToComplexVectorMeasure]
  refine VectorMeasure.variation_add_le.trans ?_
  calc
    (measureToComplexVectorMeasure ν₁ - measureToComplexVectorMeasure ν₂).variation +
        (Complex.I • measureToComplexVectorMeasure ν₃ -
          Complex.I • measureToComplexVectorMeasure ν₄).variation
      ≤ (ν₁ + ν₂) + (ν₃ + ν₄) := add_le_add h1 h2
    _ = ν₁ + ν₂ + ν₃ + ν₄ := by abel

/-- The total variation of `polarizedComplexMeasure ν₁ ν₂ ν₃ ν₄` is a finite measure. -/
instance isFiniteMeasure_variation_polarizedComplexMeasure (ν₁ ν₂ ν₃ ν₄ : Measure Λ)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₃] [IsFiniteMeasure ν₄] :
    IsFiniteMeasure (polarizedComplexMeasure ν₁ ν₂ ν₃ ν₄).variation :=
  isFiniteMeasure_of_le _ (variation_polarizedComplexMeasure_le ν₁ ν₂ ν₃ ν₄)

/-- Pairing integral of a function `f : Λ → ℂ` integrable under each `ν₁, ν₂, ν₃, ν₄` against
`polarizedComplexMeasure ν₁ ν₂ ν₃ ν₄` via `ContinuousLinearMap.mul ℝ ℂ`. -/
theorem integral_polarizedComplexMeasure_of_integrable (ν₁ ν₂ ν₃ ν₄ : Measure Λ)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₃] [IsFiniteMeasure ν₄]
    {f : Λ → ℂ} (hf₁ : Integrable f ν₁) (hf₂ : Integrable f ν₂)
    (hf₃ : Integrable f ν₃) (hf₄ : Integrable f ν₄) :
    (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; polarizedComplexMeasure ν₁ ν₂ ν₃ ν₄]) =
      4⁻¹ * ((∫ x, f x ∂ν₁) - (∫ x, f x ∂ν₂) +
        Complex.I * (∫ x, f x ∂ν₃) - Complex.I * (∫ x, f x ∂ν₄)) := by
  let m₁ := measureToComplexVectorMeasure ν₁
  let m₂ := measureToComplexVectorMeasure ν₂
  let m₃ := measureToComplexVectorMeasure ν₃
  let m₄ := measureToComplexVectorMeasure ν₄
  have hi₁ : m₁.Integrable f := by
    simpa [VectorMeasure.Integrable, m₁, variation_measureToComplexVectorMeasure] using hf₁
  have hi₂ : m₂.Integrable f := by
    simpa [VectorMeasure.Integrable, m₂, variation_measureToComplexVectorMeasure] using hf₂
  have hi₃ : (Complex.I • m₃).Integrable f := by
    simpa [VectorMeasure.Integrable, m₃, VectorMeasure.variation_smul,
      variation_measureToComplexVectorMeasure] using hf₃
  have hi₄ : (Complex.I • m₄).Integrable f := by
    simpa [VectorMeasure.Integrable, m₄, VectorMeasure.variation_smul,
      variation_measureToComplexVectorMeasure] using hf₄
  rw [polarizedComplexMeasure_eq_linear_comb, integral_mul_complex_smul_vectorMeasure,
    VectorMeasure.integral_add_vectorMeasure (hi₁.sub_vectorMeasure hi₂)
      (hi₃.sub_vectorMeasure hi₄),
    VectorMeasure.integral_sub_vectorMeasure hi₁ hi₂,
    VectorMeasure.integral_sub_vectorMeasure hi₃ hi₄,
    integral_mul_complex_smul_vectorMeasure, integral_mul_complex_smul_vectorMeasure,
    integral_mul_measureToComplexVectorMeasure, integral_mul_measureToComplexVectorMeasure,
    integral_mul_measureToComplexVectorMeasure, integral_mul_measureToComplexVectorMeasure]
  ring

/-- Pairing integral of a bounded measurable function `f : Λ → ℂ` against
`polarizedComplexMeasure ν₁ ν₂ ν₃ ν₄` via `ContinuousLinearMap.mul ℝ ℂ`. -/
theorem integral_polarizedComplexMeasure (ν₁ ν₂ ν₃ ν₄ : Measure Λ)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₃] [IsFiniteMeasure ν₄]
    {f : Λ → ℂ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; polarizedComplexMeasure ν₁ ν₂ ν₃ ν₄]) =
      4⁻¹ * ((∫ x, f x ∂ν₁) - (∫ x, f x ∂ν₂) +
        Complex.I * (∫ x, f x ∂ν₃) - Complex.I * (∫ x, f x ∂ν₄)) := by
  rcases hbdd with ⟨C, hC⟩
  have hint : ∀ (ν : Measure Λ) [IsFiniteMeasure ν], Integrable f ν := fun ν _ ↦
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  exact integral_polarizedComplexMeasure_of_integrable ν₁ ν₂ ν₃ ν₄
    (hint ν₁) (hint ν₂) (hint ν₃) (hint ν₄)

end PolarizedComplexMeasure

/-! ### Cross-Spectral Identification via Dominated `L²` Restriction -/

section CrossSpectralIdentification

variable {Λ : Type*} [MeasurableSpace Λ] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem memLp_of_le_smul {ν μ : Measure Λ} {p : ℝ≥0∞} {f : Λ → ℂ} (hf : MemLp f p μ)
    (c : ℝ≥0) (hle : ν ≤ c • μ) : MemLp f p ν :=
  (hf.smul_measure (c := (c : ℝ≥0∞)) ENNReal.coe_ne_top).mono_measure
    (hle.trans_eq (Measure.coe_nnreal_smul c μ).symm)

/-- Continuous `ℂ`-linear restriction map `Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν` induced by a measure
domination `ν ≤ c • μ` (`c : ℝ≥0`). -/
private noncomputable def lpMonoMeasureCLM {ν μ : Measure Λ} (c : ℝ≥0) (hle : ν ≤ c • μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_of_le_smul (Lp.memLp f) c hle).toLp f
      map_add' := fun f g ↦ by
        ext1
        refine (MemLp.coeFn_toLp _).trans ?_
        have hfg : (⇑(f + g) : Λ → ℂ) =ᵐ[ν] ⇑f + ⇑g :=
          (Measure.absolutelyContinuous_of_le_smul hle).ae_eq (Lp.coeFn_add f g)
        exact hfg.trans ((Lp.coeFn_add _ _).trans
          ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))).symm
      map_smul' := fun r f ↦ by
        ext1
        refine (MemLp.coeFn_toLp _).trans ?_
        have hrf : (⇑(r • f) : Λ → ℂ) =ᵐ[ν] r • ⇑f :=
          (Measure.absolutelyContinuous_of_le_smul hle).ae_eq (Lp.coeFn_smul r f)
        exact hrf.trans ((Lp.coeFn_smul r _).trans ((MemLp.coeFn_toLp _).const_smul r)).symm }
    ((c : ℝ) ^ (1 / (2 : ℝ)))
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      rcases eq_or_ne c 0 with rfl | hc
      · have hν0 : ν = 0 := Measure.nonpos_iff_eq_zero'.mp (hle.trans (by simp))
        simp [hν0]
      have h1 : eLpNorm (⇑f) 2 ν ≤ ((c : ℝ≥0∞) ^ (1 / (2 : ℝ))) * eLpNorm (⇑f) 2 μ := by
        refine (eLpNorm_mono_measure (⇑f) hle).trans ?_
        rw [← Measure.coe_nnreal_smul,
          eLpNorm_smul_measure_of_ne_zero (ENNReal.coe_ne_zero.mpr hc), smul_eq_mul]
        have hto : ((1 / 2 : ℝ≥0∞).toReal) = (1 / (2 : ℝ)) := by norm_num
        rw [hto]
      have hfin : ((c : ℝ≥0∞) ^ (1 / (2 : ℝ))) * eLpNorm (⇑f) 2 μ ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
          (Lp.eLpNorm_ne_top f)
      refine (ENNReal.toReal_mono hfin h1).trans_eq ?_
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal]

private theorem lpMonoMeasureCLM_toLp {ν μ : Measure Λ} (c : ℝ≥0) (hle : ν ≤ c • μ)
    {g : Λ → ℂ} (hg : MemLp g 2 μ) (hg' : MemLp g 2 ν) :
    lpMonoMeasureCLM c hle (hg.toLp g) = hg'.toLp g := by
  ext1
  have h1 := MemLp.coeFn_toLp (memLp_of_le_smul (Lp.memLp (hg.toLp g)) c hle)
  have h2 := (Measure.absolutelyContinuous_of_le_smul hle).ae_eq (MemLp.coeFn_toLp hg)
  have h3 := MemLp.coeFn_toLp hg'
  exact h1.trans (h2.trans h3.symm)

private theorem lpMonoMeasureCLM_indicatorConstLp {ν μ : Measure Λ} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (c : ℝ≥0) (hle : ν ≤ c • μ) {Δ : Set Λ} (hΔ : MeasurableSet Δ) :
    lpMonoMeasureCLM c hle (indicatorConstLp 2 hΔ (measure_ne_top μ Δ) (1 : ℂ)) =
      indicatorConstLp 2 hΔ (measure_ne_top ν Δ) (1 : ℂ) := by
  rw [indicatorConstLp, indicatorConstLp]
  exact lpMonoMeasureCLM_toLp c hle _ _

/-- **Cross-spectral covariance identification.** Let `Φ₁` and `Φ₂` be orthogonally scattered
measures on `Λ` with finite control measures `μ₁` and `μ₂`, and let `ν₁, ν₂, ν₃, ν₄` be finite
measures dominated by `C • (μ₁ + μ₂)`. If a family `e : ι → Λ → ℂ` of `L²(μ₁ + μ₂)` functions
has dense span in `Lp ℂ 2 (μ₁ + μ₂)` and satisfies
`∫ ω, Φ₁(e i) ω * conj (Φ₂(e j) ω) ∂P = ∫ᵛ x, e i x * conj (e j x) ∂[mul; polarized ν₁..ν₄]`
for all `i, j : ι`, then for all measurable sets `Δ₁, Δ₂ ⊆ Λ`,
`∫ ω, (Φ₁.toVectorMeasure Δ₁) ω * conj ((Φ₂.toVectorMeasure Δ₂) ω) ∂P =
  polarizedComplexMeasure ν₁ ν₂ ν₃ ν₄ (Δ₁ ∩ Δ₂)`. -/
theorem OrthogonallyScatteredMeasure.integral_mul_conj_toVectorMeasure_eq_polarized
    {μ₁ μ₂ ν₁ ν₂ ν₃ ν₄ : Measure Λ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₃] [IsFiniteMeasure ν₄]
    (Φ₁ : OrthogonallyScatteredMeasure Λ μ₁ P)
    (Φ₂ : OrthogonallyScatteredMeasure Λ μ₂ P)
    {C : ℝ≥0}
    (hν₁ : ν₁ ≤ C • (μ₁ + μ₂)) (hν₂ : ν₂ ≤ C • (μ₁ + μ₂))
    (hν₃ : ν₃ ≤ C • (μ₁ + μ₂)) (hν₄ : ν₄ ≤ C • (μ₁ + μ₂))
    {ι : Type*} {e : ι → Λ → ℂ} (he_mem : ∀ i, MemLp (e i) 2 (μ₁ + μ₂))
    (he_dense :
      (Submodule.span ℂ (Set.range fun i ↦ (he_mem i).toLp (e i))).topologicalClosure = ⊤)
    (he_cov : ∀ i j : ι,
      (∫ ω, (Φ₁.stochIntegral ((he_mem i).mono_measure (Measure.le_add_right le_rfl) |>.toLp (e i)))
          ω * conj ((Φ₂.stochIntegral
            ((he_mem j).mono_measure (Measure.le_add_left le_rfl) |>.toLp (e j))) ω) ∂P) =
        4⁻¹ * ((∫ x, e i x * conj (e j x) ∂ν₁) - (∫ x, e i x * conj (e j x) ∂ν₂) +
          Complex.I * (∫ x, e i x * conj (e j x) ∂ν₃) -
          Complex.I * (∫ x, e i x * conj (e j x) ∂ν₄)))
    {Δ₁ Δ₂ : Set Λ} (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂) :
    (∫ ω, (Φ₁.toVectorMeasure Δ₁) ω * conj ((Φ₂.toVectorMeasure Δ₂) ω) ∂P) =
      polarizedComplexMeasure ν₁ ν₂ ν₃ ν₄ (Δ₁ ∩ Δ₂) := by
  let μ := μ₁ + μ₂
  have hle₁ : μ₁ ≤ (1 : ℝ≥0) • μ := by simp [μ, Measure.le_add_right le_rfl]
  have hle₂ : μ₂ ≤ (1 : ℝ≥0) • μ := by simp [μ, Measure.le_add_left le_rfl]
  let r₁ := lpMonoMeasureCLM 1 hle₁
  let r₂ := lpMonoMeasureCLM 1 hle₂
  let q₁ := lpMonoMeasureCLM C hν₁
  let q₂ := lpMonoMeasureCLM C hν₂
  let q₃ := lpMonoMeasureCLM C hν₃
  let q₄ := lpMonoMeasureCLM C hν₄
  let L₁ : Lp ℂ 2 μ → Lp ℂ 2 μ → ℂ := fun f g ↦
    ⟪Φ₂.stochIntegral (r₂ g), Φ₁.stochIntegral (r₁ f)⟫_ℂ
  let L₂ : Lp ℂ 2 μ → Lp ℂ 2 μ → ℂ := fun f g ↦
    4⁻¹ * (⟪q₁ g, q₁ f⟫_ℂ - ⟪q₂ g, q₂ f⟫_ℂ +
      Complex.I * ⟪q₃ g, q₃ f⟫_ℂ - Complex.I * ⟪q₄ g, q₄ f⟫_ℂ)
  have hL₁_add_right : ∀ f x y, L₁ f (x + y) = L₁ f x + L₁ f y := fun f x y ↦ by
    dsimp only [L₁]; rw [map_add, map_add, inner_add_left]
  have hL₂_add_right : ∀ f x y, L₂ f (x + y) = L₂ f x + L₂ f y := fun f x y ↦ by
    dsimp only [L₂]; rw [map_add, map_add, map_add, map_add, inner_add_left, inner_add_left,
      inner_add_left, inner_add_left]; ring
  have hL₁_smul_right : ∀ f (c : ℂ) x, L₁ f (c • x) = conj c * L₁ f x := fun f c x ↦ by
    dsimp only [L₁]; rw [map_smul, map_smul, inner_smul_left]
  have hL₂_smul_right : ∀ f (c : ℂ) x, L₂ f (c • x) = conj c * L₂ f x := fun f c x ↦ by
    dsimp only [L₂]; rw [map_smul, map_smul, map_smul, map_smul, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left]; ring
  have hL₁_add_left : ∀ x y g, L₁ (x + y) g = L₁ x g + L₁ y g := fun x y g ↦ by
    dsimp only [L₁]; rw [map_add, map_add, inner_add_right]
  have hL₂_add_left : ∀ x y g, L₂ (x + y) g = L₂ x g + L₂ y g := fun x y g ↦ by
    dsimp only [L₂]; rw [map_add, map_add, map_add, map_add, inner_add_right, inner_add_right,
      inner_add_right, inner_add_right]; ring
  have hL₁_smul_left : ∀ (c : ℂ) x g, L₁ (c • x) g = c * L₁ x g := fun c x g ↦ by
    dsimp only [L₁]; rw [map_smul, map_smul, inner_smul_right]
  have hL₂_smul_left : ∀ (c : ℂ) x g, L₂ (c • x) g = c * L₂ x g := fun c x g ↦ by
    dsimp only [L₂]; rw [map_smul, map_smul, map_smul, map_smul, inner_smul_right,
      inner_smul_right, inner_smul_right, inner_smul_right]; ring
  let S : Submodule ℂ (Lp ℂ 2 μ) := Submodule.span ℂ (Set.range fun i ↦ (he_mem i).toLp (e i))
  have hgen : ∀ i j : ι, L₁ ((he_mem i).toLp (e i)) ((he_mem j).toLp (e j)) =
      L₂ ((he_mem i).toLp (e i)) ((he_mem j).toLp (e j)) := by
    intro i j
    have hL₁ : L₁ ((he_mem i).toLp (e i)) ((he_mem j).toLp (e j)) =
        ∫ ω, (Φ₁.stochIntegral ((he_mem i).mono_measure (Measure.le_add_right le_rfl) |>.toLp
          (e i))) ω * conj ((Φ₂.stochIntegral
            ((he_mem j).mono_measure (Measure.le_add_left le_rfl) |>.toLp (e j))) ω) ∂P := by
      dsimp only [L₁, r₁, r₂]
      rw [lpMonoMeasureCLM_toLp 1 hle₂ (he_mem j)
          ((he_mem j).mono_measure (Measure.le_add_left le_rfl)),
        lpMonoMeasureCLM_toLp 1 hle₁ (he_mem i)
          ((he_mem i).mono_measure (Measure.le_add_right le_rfl)),
        L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp)
    have hq_inner : ∀ {ν : Measure Λ} (hle : ν ≤ C • μ),
        ⟪lpMonoMeasureCLM C hle ((he_mem j).toLp (e j)),
          lpMonoMeasureCLM C hle ((he_mem i).toLp (e i))⟫_ℂ =
          ∫ x, e i x * conj (e j x) ∂ν := by
      intro ν hle
      have hmi := memLp_of_le_smul (he_mem i) C hle
      have hmj := memLp_of_le_smul (he_mem j) C hle
      rw [lpMonoMeasureCLM_toLp C hle (he_mem j) hmj,
        lpMonoMeasureCLM_toLp C hle (he_mem i) hmi, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hmj, MemLp.coeFn_toLp hmi] with x hxj hxi
      simp [hxj, hxi]
    dsimp only [L₂, q₁, q₂, q₃, q₄]
    rw [hL₁, hq_inner hν₁, hq_inner hν₂, hq_inner hν₃, hq_inner hν₄, he_cov i j]
  have hspan_left : ∀ i : ι, ∀ g ∈ S,
      L₁ ((he_mem i).toLp (e i)) g = L₂ ((he_mem i).toLp (e i)) g := by
    intro i g hg
    induction hg using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨j, rfl⟩
      exact hgen i j
    | zero => simp [L₁, L₂]
    | add x y _ _ ihx ihy =>
      rw [hL₁_add_right, hL₂_add_right, ihx, ihy]
    | smul c x _ ihx =>
      rw [hL₁_smul_right, hL₂_smul_right, ihx]
  have hcont_right : ∀ f : Lp ℂ 2 μ, Continuous (L₁ f) ∧ Continuous (L₂ f) := fun f ↦
    ⟨(Φ₂.stochIntegral.continuous.comp r₂.continuous).inner continuous_const, by
      dsimp only [L₂]; fun_prop⟩
  have hcont_left : ∀ g : Lp ℂ 2 μ, Continuous (fun f ↦ L₁ f g) ∧ Continuous (fun f ↦ L₂ f g) :=
    fun g ↦ ⟨continuous_const.inner (Φ₁.stochIntegral.continuous.comp r₁.continuous), by
      dsimp only [L₂]; fun_prop⟩
  have hgen_all_g : ∀ i : ι, ∀ g : Lp ℂ 2 μ,
      L₁ ((he_mem i).toLp (e i)) g = L₂ ((he_mem i).toLp (e i)) g := by
    intro i g
    have htop : g ∈ S.topologicalClosure := by rw [he_dense]; trivial
    have hgcl : g ∈ closure (S : Set (Lp ℂ 2 μ)) := by rwa [← Submodule.topologicalClosure_coe]
    exact closure_minimal (fun y hy ↦ hspan_left i y hy)
      (isClosed_eq (hcont_right _).1 (hcont_right _).2) hgcl
  have hspan_all : ∀ g : Lp ℂ 2 μ, ∀ f ∈ S, L₁ f g = L₂ f g := by
    intro g f hf
    induction hf using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      exact hgen_all_g i g
    | zero => simp [L₁, L₂]
    | add x y _ _ ihx ihy =>
      rw [hL₁_add_left, hL₂_add_left, ihx, ihy]
    | smul c x _ ihx =>
      rw [hL₁_smul_left, hL₂_smul_left, ihx]
  have hall : ∀ f g : Lp ℂ 2 μ, L₁ f g = L₂ f g := by
    intro f g
    have htop : f ∈ S.topologicalClosure := by rw [he_dense]; trivial
    have hfcl : f ∈ closure (S : Set (Lp ℂ 2 μ)) := by rwa [← Submodule.topologicalClosure_coe]
    exact closure_minimal (fun y hy ↦ hspan_all g y hy)
      (isClosed_eq (hcont_left g).1 (hcont_left g).2) hfcl
  let f₁ := indicatorConstLp 2 hΔ₁ (measure_ne_top μ Δ₁) (1 : ℂ)
  let f₂ := indicatorConstLp 2 hΔ₂ (measure_ne_top μ Δ₂) (1 : ℂ)
  have hspec := hall f₁ f₂
  have hLHS : L₁ f₁ f₂ =
      ∫ ω, (Φ₁.toVectorMeasure Δ₁) ω * conj ((Φ₂.toVectorMeasure Δ₂) ω) ∂P := by
    dsimp only [L₁, r₁, r₂, f₁, f₂]
    rw [lpMonoMeasureCLM_indicatorConstLp, lpMonoMeasureCLM_indicatorConstLp,
      ← Φ₁.toVectorMeasure_apply_of_measurableSet hΔ₁,
      ← Φ₂.toVectorMeasure_apply_of_measurableSet hΔ₂, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp)
  have hRHS : L₂ f₁ f₂ = polarizedComplexMeasure ν₁ ν₂ ν₃ ν₄ (Δ₁ ∩ Δ₂) := by
    dsimp only [L₂, q₁, q₂, q₃, q₄, f₁, f₂]
    simp only [lpMonoMeasureCLM_indicatorConstLp]
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one hΔ₂ hΔ₁,
      L2.inner_indicatorConstLp_one_indicatorConstLp_one hΔ₂ hΔ₁,
      L2.inner_indicatorConstLp_one_indicatorConstLp_one hΔ₂ hΔ₁,
      L2.inner_indicatorConstLp_one_indicatorConstLp_one hΔ₂ hΔ₁,
      Set.inter_comm Δ₂ Δ₁,
      polarizedComplexMeasure_apply_of_measurableSet _ _ _ _ (hΔ₁.inter hΔ₂)]
    simp
  exact hLHS.symm.trans (hspec.trans hRHS)

end CrossSpectralIdentification

end PaperLib.ProbabilityTheory
