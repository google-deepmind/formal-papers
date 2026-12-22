module

public import TauCeti.MeasureTheory.Function.Lp.Translation

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Kolmogorov–Riesz–Aubin–Simon Compactness and Uniform `Lᵖ`-Integrability

This module develops the metric approximation lemma for total boundedness, the three
characterizing properties of totally bounded subsets of Bochner `Lᵖ` spaces
(`Lᵖ`-equivanishing, `Lᵖ`-equicontinuity, and total boundedness in the mean), the
Kolmogorov–Riesz–Aubin–Simon compactness characterization in `Lᵖ(E, μ; B)` for any
finite-dimensional real normed space `E` carrying an additive Haar measure `μ`, any real Banach
space `B`, and any `1 ≤ p < ∞`, together with uniform `Lᵖ`-integrability and an explicit
sharpness witness on `ℝ`.

## Main declarations

* `Metric.totallyBounded_of_approx`, `Metric.totallyBounded_univ_of_approx`: metric
  approximation criteria for total boundedness via finite-resolution maps into pseudometric
  spaces.
* `MeasureTheory.IsLpEquivanishing`: uniform smallness of `Lᵖ` tails outside large balls, with
  `isLpEquivanishing_def`, `isLpEquivanishing_iff_exists_single`, `IsLpEquivanishing.subset`,
  `isLpEquivanishing_empty`, `isLpEquivanishing_singleton`, `isLpEquivanishing_union`,
  `Set.Finite.isLpEquivanishing`, and `TotallyBounded.isLpEquivanishing`.
* `MeasureTheory.IsLpEquicontinuous`: uniform `Lᵖ` continuity of translations, with
  `isLpEquicontinuous_def`, `isLpEquicontinuous_iff_integral`, `IsLpEquicontinuous.subset`,
  `isLpEquicontinuous_empty`, `isLpEquicontinuous_singleton`, `isLpEquicontinuous_union`,
  `Set.Finite.isLpEquicontinuous`, and `TotallyBounded.isLpEquicontinuous`.
* `MeasureTheory.IsTotallyBoundedInMean`: total boundedness of set integrals over bounded
  measurable sets, with `isTotallyBoundedInMean_def`, `IsTotallyBoundedInMean.subset`,
  `isTotallyBoundedInMean_empty`, and `TotallyBounded.isTotallyBoundedInMean`.
* `MeasureTheory.IsUniformlyLpIntegrable`: uniform `Lᵖ`-integrability on arbitrary measure
  spaces, with `isUniformlyLpIntegrable_def`, `IsUniformlyLpIntegrable.subset`,
  `isUniformlyLpIntegrable_empty`, `isUniformlyLpIntegrable_singleton`,
  `isUniformlyLpIntegrable_union`, `Set.Finite.isUniformlyLpIntegrable`, and
  `TotallyBounded.isUniformlyLpIntegrable`.
* `MeasureTheory.totallyBounded_Lp_iff`: the Kolmogorov–Riesz–Aubin–Simon theorem
  characterizing total boundedness in `Lᵖ(E, μ; B)` (`1 ≤ p < ∞`) by `Lᵖ`-equivanishing,
  `Lᵖ`-equicontinuity, and total boundedness in the mean.
* `MeasureTheory.IsUniformlyLpIntegrable.of_isBounded_of_equivanishing_of_equicontinuous` and
  `MeasureTheory.IsUniformlyLpIntegrable.exists_setIntegral_norm_rpow_lt`: deduction of uniform
  `Lᵖ`-integrability from boundedness, `Lᵖ`-equivanishing, and `Lᵖ`-equicontinuity, and uniform
  absolute continuity of `Lᵖ` integrals on sets of small measure.
* `MeasureTheory.escapingIndicators`, `MeasureTheory.not_isLpEquivanishing_escapingIndicators`,
  `MeasureTheory.not_totallyBounded_escapingIndicators`: concrete sharpness witness in
  `L²(ℝ; ℝ)` showing that boundedness and `L²`-equicontinuity alone do not imply total
  boundedness.

## References

* Harald Hanche-Olsen, Helge Holden, *The Aubin-Lions-Dubinskii theorems on compactness in
  Bochner spaces*, arXiv:2402.07308 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### Metric approximation criterion for total boundedness -/

namespace Metric

universe u

/-- A subset `s` of a pseudometric space is totally bounded if for every `ε > 0` there is a
map `Φ` into a pseudometric space `W` (in the same universe) whose image `Φ '' s` is totally
bounded and which resolves distances on `s` to within `ε` from some scale `δ > 0`. -/
theorem totallyBounded_of_approx {X : Type u} [PseudoMetricSpace X] {s : Set X}
    (h : ∀ ε > 0, ∃ (W : Type u) (_ : PseudoMetricSpace W) (Φ : X → W) (δ : ℝ),
      0 < δ ∧ TotallyBounded (Φ '' s) ∧
        ∀ x ∈ s, ∀ y ∈ s, dist (Φ x) (Φ y) < δ → dist x y < ε) :
    TotallyBounded s := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨W, _, Φ, δ, hδ, htb, hres⟩ := h ε hε
  obtain ⟨u, hus, hufin, hucov⟩ :=
    (totallyBounded_iff_subset.mp htb) {p : W × W | dist p.1 p.2 < δ / 2}
      (Metric.dist_mem_uniformity (half_pos hδ))
  choose g hg_mem hg_eq using fun w (hw : w ∈ u) ↦ hus hw
  refine ⟨⋃ w : u, {g w.val w.property}, ?_, fun x hx ↦ ?_⟩
  · have : Finite u := hufin.to_subtype
    exact finite_iUnion fun _ ↦ finite_singleton _
  · obtain ⟨w, hwu, hwx⟩ := mem_iUnion₂.mp (hucov ⟨x, hx, rfl⟩)
    refine mem_iUnion₂.mpr ⟨g w hwu, mem_iUnion.mpr ⟨⟨w, hwu⟩, mem_singleton _⟩, ?_⟩
    rw [mem_ball]
    refine hres x hx (g w hwu) (hg_mem w hwu) ?_
    rw [hg_eq w hwu]
    linarith [show dist (Φ x) w < δ / 2 from hwx]

/-- Whole-space version of `Metric.totallyBounded_of_approx`: a pseudometric space `X` is
totally bounded if for every `ε > 0` it admits a map into a pseudometric space `W` with totally
bounded range that resolves distances to within `ε` from some positive scale `δ`. -/
theorem totallyBounded_univ_of_approx {X : Type u} [PseudoMetricSpace X]
    (h : ∀ ε > 0, ∃ (W : Type u) (_ : PseudoMetricSpace W) (Φ : X → W) (δ : ℝ),
      0 < δ ∧ TotallyBounded (Set.range Φ) ∧
        ∀ x y : X, dist (Φ x) (Φ y) < δ → dist x y < ε) :
    TotallyBounded (Set.univ : Set X) :=
  totallyBounded_of_approx fun ε hε ↦
    let ⟨W, hW, Φ, δ, hδ, htb, hres⟩ := h ε hε
    ⟨W, hW, Φ, δ, hδ, by simpa only [Set.image_univ] using htb, fun x _ y _ ↦ hres x y⟩

end Metric

/-! ### Core `Lᵖ` compactness predicates -/

namespace MeasureTheory

private theorem real_rpow_add_le_mul_rpow_add_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 1 ≤ r) : (a + b) ^ r ≤ (2 : ℝ) ^ (r - 1) * (a ^ r + b ^ r) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have he := ENNReal.rpow_add_le_mul_rpow_add_rpow (ENNReal.ofReal a) (ENNReal.ofReal b) hr
  rw [← ENNReal.ofReal_add ha hb, ENNReal.ofReal_rpow_of_nonneg (add_nonneg ha hb) hr0,
    ENNReal.ofReal_rpow_of_nonneg ha hr0, ENNReal.ofReal_rpow_of_nonneg hb hr0,
    ← ENNReal.ofReal_add (Real.rpow_nonneg ha r) (Real.rpow_nonneg hb r),
    ← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hr),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)] at he
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

private theorem setIntegral_norm_rpow_le_two_rpow_mul {α B : Type*} [MeasurableSpace α]
    [NormedAddCommGroup B] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f g : Lp B p μ) (s : Set α) :
    ∫ x in s, ‖f x‖ ^ p.toReal ∂μ ≤
      (2 : ℝ) ^ (p.toReal - 1) * (‖f - g‖ ^ p.toReal + ∫ x in s, ‖g x‖ ^ p.toReal ∂μ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hf_int := ((Lp.memLp f).integrable_norm_rpow hp0 hp).integrableOn (s := s)
  have hg_int := ((Lp.memLp g).integrable_norm_rpow hp0 hp).integrableOn (s := s)
  have hfg_int := ((Lp.memLp (f - g)).integrable_norm_rpow hp0 hp).integrableOn (s := s)
  have hpoint : ∀ᵐ x ∂μ.restrict s, ‖f x‖ ^ p.toReal ≤
      (2 : ℝ) ^ (p.toReal - 1) * (‖(f - g) x‖ ^ p.toReal + ‖g x‖ ^ p.toReal) := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub f g)] with x hx
    have htri : ‖f x‖ ≤ ‖(f - g) x‖ + ‖g x‖ := by
      rw [hx, Pi.sub_apply]; exact norm_le_norm_sub_add (f x) (g x)
    exact (Real.rpow_le_rpow (norm_nonneg _) htri (zero_le_one.trans hr)).trans
      (real_rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hr)
  calc ∫ x in s, ‖f x‖ ^ p.toReal ∂μ
      ≤ ∫ x in s, (2 : ℝ) ^ (p.toReal - 1) * (‖(f - g) x‖ ^ p.toReal + ‖g x‖ ^ p.toReal) ∂μ :=
        integral_mono_ae hf_int ((hfg_int.add hg_int).const_mul _) hpoint
    _ = (2 : ℝ) ^ (p.toReal - 1) *
          (∫ x in s, ‖(f - g) x‖ ^ p.toReal ∂μ + ∫ x in s, ‖g x‖ ^ p.toReal ∂μ) := by
        rw [integral_const_mul, integral_add hfg_int hg_int]
    _ ≤ (2 : ℝ) ^ (p.toReal - 1) * (‖f - g‖ ^ p.toReal + ∫ x in s, ‖g x‖ ^ p.toReal ∂μ) := by
        gcongr
        rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp (f - g)]
        exact setIntegral_le_integral ((Lp.memLp (f - g)).integrable_norm_rpow hp0 hp)
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)

private theorem exists_nat_setIntegral_lt_of_antitone_nullMeasurable {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {φ : α → ℝ} (hφ : Integrable φ μ)
    {s : ℕ → Set α} (hsm : ∀ n, NullMeasurableSet (s n) μ) (hanti : Antitone s)
    (hempty : ⋂ n, s n = ∅) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∫ x in s N, φ x ∂μ < ε := by
  have hunion : ⋃ n, (s n)ᶜ = Set.univ := by rw [← compl_iInter, hempty, compl_empty]
  have htend : Tendsto (fun n ↦ ∫ x in (s n)ᶜ, φ x ∂μ) atTop (𝓝 (∫ x, φ x ∂μ)) := by
    simpa only [hunion, Measure.restrict_univ] using tendsto_setIntegral_of_monotone₀
      (fun n ↦ (hsm n).compl) (fun _ _ hij ↦ compl_subset_compl.mpr (hanti hij)) hφ.integrableOn
  have hsub : Tendsto (fun n ↦ ∫ x in s n, φ x ∂μ) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun n ↦ (∫ x, φ x ∂μ) - ∫ x in (s n)ᶜ, φ x ∂μ) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := ∫ x, φ x ∂μ)).sub htend
    exact hdiff.congr fun n ↦ by linarith [integral_add_compl₀ (hsm n) hφ]
  exact ((tendsto_order.mp hsub).2 ε hε).exists

private theorem finite_of_empty_singleton_union {α : Type*} {P : Set α → Prop}
    (hempty : P ∅) (hsing : ∀ a, P {a}) (hunion : ∀ s t, P s → P t → P (s ∪ t))
    {F : Set α} (hF : F.Finite) : P F :=
  Set.Finite.induction_on (motive := fun s _ ↦ P s) F hF hempty
    fun {a s} _ _ hs ↦ by rw [insert_eq]; exact hunion {a} s (hsing a) hs

private theorem setIntegral_norm_rpow_mono {α B : Type*} [MeasurableSpace α]
    [NormedAddCommGroup B] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp B p μ) {s t : Set α} (hst : s ⊆ t) :
    ∫ x in s, ‖f x‖ ^ p.toReal ∂μ ≤ ∫ x in t, ‖f x‖ ^ p.toReal ∂μ :=
  setIntegral_mono_set
    ((Lp.memLp f).integrable_norm_rpow
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp).integrableOn
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hst.eventuallySubset

section Equivanishing

variable {E B : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [NormedAddCommGroup B]
  {μ : Measure E} {p : ℝ≥0∞}

/-- A family `F ⊆ Lp B p μ` is **`Lᵖ`-equivanishing** if the `Lᵖ`-mass outside `{x | ‖x‖ ≤ r}`
tends to `0` as `r → ∞`, uniformly over `f ∈ F`. -/
def IsLpEquivanishing (F : Set (Lp B p μ)) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, ∀ r ≥ R, ∀ f ∈ F, ∫ x in {x : E | r < ‖x‖}, ‖f x‖ ^ p.toReal ∂μ < ε

/-- Definitional unfolding of `MeasureTheory.IsLpEquivanishing`. -/
theorem isLpEquivanishing_def (F : Set (Lp B p μ)) :
    IsLpEquivanishing F ↔
      ∀ ε > 0, ∃ R : ℝ, ∀ r ≥ R, ∀ f ∈ F, ∫ x in {x : E | r < ‖x‖}, ‖f x‖ ^ p.toReal ∂μ < ε :=
  Iff.rfl

/-- For `1 ≤ p < ∞`, `IsLpEquivanishing F` is equivalent to finding for each `ε > 0` a single
threshold `R` whose tail integral is uniformly `< ε`. -/
theorem isLpEquivanishing_iff_exists_single [Fact (1 ≤ p)] (hp : p ≠ ∞) (F : Set (Lp B p μ)) :
    IsLpEquivanishing F ↔
      ∀ ε > 0, ∃ R : ℝ, ∀ f ∈ F, ∫ x in {x : E | R < ‖x‖}, ‖f x‖ ^ p.toReal ∂μ < ε :=
  ⟨fun h ε hε ↦ let ⟨R, hR⟩ := h ε hε; ⟨R, hR R le_rfl⟩, fun h ε hε ↦
    let ⟨R, hR⟩ := h ε hε
    ⟨R, fun _ hr f hf ↦ lt_of_le_of_lt
      (setIntegral_norm_rpow_mono hp f fun _ (hx : _ < ‖_‖) ↦ lt_of_le_of_lt hr hx) (hR f hf)⟩⟩

/-- Subsets of `Lᵖ`-equivanishing families are `Lᵖ`-equivanishing. -/
theorem IsLpEquivanishing.subset {F G : Set (Lp B p μ)} (hG : IsLpEquivanishing G)
    (hFG : F ⊆ G) : IsLpEquivanishing F :=
  fun ε hε ↦ let ⟨R, hR⟩ := hG ε hε; ⟨R, fun r hr f hf ↦ hR r hr f (hFG hf)⟩

/-- The empty family is `Lᵖ`-equivanishing. -/
@[simp]
theorem isLpEquivanishing_empty : IsLpEquivanishing (∅ : Set (Lp B p μ)) :=
  fun _ _ ↦ ⟨0, fun _ _ _ hf ↦ hf.elim⟩

/-- Every singleton in `Lp B p μ` (`1 ≤ p < ∞`) on a space with `OpensMeasurableSpace E`
is `Lᵖ`-equivanishing. -/
theorem isLpEquivanishing_singleton [OpensMeasurableSpace E] [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp B p μ) : IsLpEquivanishing ({f} : Set (Lp B p μ)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [isLpEquivanishing_iff_exists_single hp]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_setIntegral_lt_of_antitone_nullMeasurable
    ((Lp.memLp f).integrable_norm_rpow hp0 hp)
    (fun n : ℕ ↦ (isOpen_lt continuous_const continuous_norm).measurableSet.nullMeasurableSet)
    (fun _ _ hij _ (hx : _ < ‖_‖) ↦ lt_of_le_of_lt (Nat.cast_le.mpr hij) hx)
    (by ext x; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
      not_lt]; exact exists_nat_ge ‖x‖) hε
  exact ⟨(N : ℝ), fun g hg ↦ by rwa [mem_singleton_iff.mp hg]⟩

/-- The union of two `Lᵖ`-equivanishing families is `Lᵖ`-equivanishing. -/
theorem isLpEquivanishing_union {F G : Set (Lp B p μ)} (hF : IsLpEquivanishing F)
    (hG : IsLpEquivanishing G) : IsLpEquivanishing (F ∪ G) := fun ε hε ↦ by
  obtain ⟨RF, hRF⟩ := hF ε hε
  obtain ⟨RG, hRG⟩ := hG ε hε
  exact ⟨max RF RG, fun r hr f hf ↦ hf.elim
    (fun h ↦ hRF r ((le_max_left _ _).trans hr) f h)
    (fun h ↦ hRG r ((le_max_right _ _).trans hr) f h)⟩

/-- Every finite subset of `Lp B p μ` (`1 ≤ p < ∞`) on a space with `OpensMeasurableSpace E`
is `Lᵖ`-equivanishing. -/
theorem _root_.Set.Finite.isLpEquivanishing [OpensMeasurableSpace E] [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {F : Set (Lp B p μ)} (hF : F.Finite) : IsLpEquivanishing F :=
  finite_of_empty_singleton_union isLpEquivanishing_empty (isLpEquivanishing_singleton hp)
    (fun _ _ ↦ isLpEquivanishing_union) hF

/-- Every totally bounded subset of `Lp B p μ` (`1 ≤ p < ∞`) on a space with
`OpensMeasurableSpace E` is `Lᵖ`-equivanishing. -/
theorem _root_.TotallyBounded.isLpEquivanishing [OpensMeasurableSpace E] [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {F : Set (Lp B p μ)} (hF : TotallyBounded F) : IsLpEquivanishing F := by
  have hr0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  intro ε hε
  set C : ℝ := (2 : ℝ) ^ (p.toReal - 1)
  have hC : 0 < C := Real.rpow_pos_of_pos two_pos _
  set η : ℝ := ε / (2 * C)
  have hη : 0 < η := by positivity
  obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp hF (η ^ p.toReal⁻¹) (by positivity)
  obtain ⟨R, hR⟩ := htfin.isLpEquivanishing hp η hη
  refine ⟨R, fun r hrR f hf ↦ ?_⟩
  obtain ⟨g, hgt, hfg⟩ := mem_iUnion₂.mp (htcov hf)
  rw [mem_ball, dist_eq_norm] at hfg
  have hfg_pow : ‖f - g‖ ^ p.toReal < η :=
    (Real.rpow_lt_rpow (norm_nonneg _) hfg hr0).trans_eq (Real.rpow_inv_rpow hη.le hr0.ne')
  calc ∫ x in {x : E | r < ‖x‖}, ‖f x‖ ^ p.toReal ∂μ
      ≤ C * (‖f - g‖ ^ p.toReal + ∫ x in {x : E | r < ‖x‖}, ‖g x‖ ^ p.toReal ∂μ) :=
        setIntegral_norm_rpow_le_two_rpow_mul hp f g _
    _ < C * (η + η) := mul_lt_mul_of_pos_left (add_lt_add hfg_pow (hR r hrR g hgt)) hC
    _ = ε := by dsimp only [η]; field_simp [hC.ne']; ring

end Equivanishing

section Equicontinuous

variable {E B : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {μ : Measure E} [μ.IsAddRightInvariant]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A family `F ⊆ Lp B p μ` is **`Lᵖ`-equicontinuous** if translations converge uniformly in
`Lᵖ` on `F`: for every `ε > 0` there is `δ > 0` such that `‖μ.translateLp p h f - f‖ < ε`
whenever `‖h‖ < δ` and `f ∈ F`. -/
def IsLpEquicontinuous (F : Set (Lp B p μ)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h : E, ‖h‖ < δ → ∀ f ∈ F, ‖μ.translateLp p h f - f‖ < ε

/-- Definitional unfolding of `MeasureTheory.IsLpEquicontinuous`. -/
theorem isLpEquicontinuous_def (F : Set (Lp B p μ)) :
    IsLpEquicontinuous F ↔
      ∀ ε > 0, ∃ δ > 0, ∀ h : E, ‖h‖ < δ → ∀ f ∈ F, ‖μ.translateLp p h f - f‖ < ε :=
  Iff.rfl

private theorem norm_translateLp_sub_rpow (hp : p ≠ ∞) (h : E) (f : Lp B p μ) :
    ‖μ.translateLp p h f - f‖ ^ p.toReal = ∫ x, ‖f (x + h) - f x‖ ^ p.toReal ∂μ := by
  rw [← Lp.integral_norm_rpow_eq_norm_rpow (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (μ.translateLp p h f) f,
    Measure.coeFn_translateLp (mu := μ) h f] with x hx hy
  rw [hx, Pi.sub_apply, hy, Function.comp_apply]

/-- For `1 ≤ p < ∞`, `IsLpEquicontinuous F` is equivalent to the integral form
`∀ ε > 0, ∃ δ > 0, ∀ h, ‖h‖ < δ → ∀ f ∈ F, ∫ x, ‖f (x + h) - f x‖ ^ p.toReal ∂μ < ε`. -/
theorem isLpEquicontinuous_iff_integral (hp : p ≠ ∞) (F : Set (Lp B p μ)) :
    IsLpEquicontinuous F ↔
      ∀ ε > 0, ∃ δ > 0, ∀ h : E, ‖h‖ < δ → ∀ f ∈ F, ∫ x, ‖f (x + h) - f x‖ ^ p.toReal ∂μ < ε := by
  have hr0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  refine ⟨fun hF ε hε ↦ ?_, fun hF ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hδF⟩ := hF (ε ^ p.toReal⁻¹) (by positivity)
    exact ⟨δ, hδ, fun h hh f hf ↦ by
      rw [← norm_translateLp_sub_rpow hp h f]
      exact (Real.rpow_lt_rpow (norm_nonneg _) (hδF h hh f hf) hr0).trans_eq
        (Real.rpow_inv_rpow hε.le hr0.ne')⟩
  · obtain ⟨δ, hδ, hδF⟩ := hF (ε ^ p.toReal) (by positivity)
    exact ⟨δ, hδ, fun h hh f hf ↦ (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hr0).mp
      (norm_translateLp_sub_rpow hp h f ▸ hδF h hh f hf)⟩

/-- Subsets of `Lᵖ`-equicontinuous families are `Lᵖ`-equicontinuous. -/
theorem IsLpEquicontinuous.subset {F G : Set (Lp B p μ)} (hG : IsLpEquicontinuous G)
    (hFG : F ⊆ G) : IsLpEquicontinuous F :=
  fun ε hε ↦ let ⟨δ, hδ, hδG⟩ := hG ε hε; ⟨δ, hδ, fun h hh f hf ↦ hδG h hh f (hFG hf)⟩

/-- The empty family is `Lᵖ`-equicontinuous. -/
@[simp]
theorem isLpEquicontinuous_empty : IsLpEquicontinuous (∅ : Set (Lp B p μ)) :=
  fun _ _ ↦ ⟨1, one_pos, fun _ _ _ hf ↦ hf.elim⟩

/-- Every singleton in `Lp B p μ` (`1 ≤ p < ∞`) is `Lᵖ`-equicontinuous when `μ` is a locally
finite inner-regular Borel right-invariant measure. -/
theorem isLpEquicontinuous_singleton [BorelSpace E] [μ.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure μ] (hp : p ≠ ∞) (f : Lp B p μ) :
    IsLpEquicontinuous ({f} : Set (Lp B p μ)) := fun ε hε ↦ by
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.mp
    ((Measure.continuous_translateLp (mu := μ) hp f).continuousAt (x := (0 : E))) ε hε
  refine ⟨δ, hδ, fun h hh g hg ↦ ?_⟩
  rw [mem_singleton_iff.mp hg]
  simpa only [dist_zero_right, Measure.translateLp_zero, dist_eq_norm] using hδf (by simpa using hh)

/-- The union of two `Lᵖ`-equicontinuous families is `Lᵖ`-equicontinuous. -/
theorem isLpEquicontinuous_union {F G : Set (Lp B p μ)} (hF : IsLpEquicontinuous F)
    (hG : IsLpEquicontinuous G) : IsLpEquicontinuous (F ∪ G) := fun ε hε ↦ by
  obtain ⟨δF, hδF, hF'⟩ := hF ε hε
  obtain ⟨δG, hδG, hG'⟩ := hG ε hε
  exact ⟨min δF δG, lt_min hδF hδG, fun h hh f hf ↦ hf.elim
    (fun h' ↦ hF' h (hh.trans_le (min_le_left _ _)) f h')
    (fun h' ↦ hG' h (hh.trans_le (min_le_right _ _)) f h')⟩

/-- Every finite subset of `Lp B p μ` (`1 ≤ p < ∞`) is `Lᵖ`-equicontinuous. -/
theorem _root_.Set.Finite.isLpEquicontinuous [BorelSpace E] [μ.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure μ] (hp : p ≠ ∞) {F : Set (Lp B p μ)} (hF : F.Finite) :
    IsLpEquicontinuous F :=
  finite_of_empty_singleton_union isLpEquicontinuous_empty (isLpEquicontinuous_singleton hp)
    (fun _ _ ↦ isLpEquicontinuous_union) hF

/-- Every totally bounded subset of `Lp B p μ` (`1 ≤ p < ∞`) is `Lᵖ`-equicontinuous. -/
theorem _root_.TotallyBounded.isLpEquicontinuous [BorelSpace E] [μ.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure μ] (hp : p ≠ ∞) {F : Set (Lp B p μ)} (hF : TotallyBounded F) :
    IsLpEquicontinuous F := fun ε hε ↦ by
  obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp hF (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hδt⟩ := htfin.isLpEquicontinuous hp (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun h hh f hf ↦ ?_⟩
  obtain ⟨g, hgt, hfg⟩ := mem_iUnion₂.mp (htcov hf)
  rw [mem_ball, dist_eq_norm] at hfg
  have htr_iso : ‖μ.translateLp p h f - μ.translateLp p h g‖ = ‖f - g‖ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  have htri : ‖μ.translateLp p h f - f‖ ≤
      ‖μ.translateLp p h f - μ.translateLp p h g‖ + ‖μ.translateLp p h g - g‖ + ‖g - f‖ := by
    rw [show μ.translateLp p h f - f =
        (μ.translateLp p h f - μ.translateLp p h g) + (μ.translateLp p h g - g) + (g - f) by abel]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  linarith [hδt h hh g hgt, show ‖g - f‖ < ε / 3 by rwa [norm_sub_rev]]

end Equicontinuous

section TotallyBoundedInMean

variable {E B : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [NormedAddCommGroup B]
  [NormedSpace ℝ B] {μ : Measure E} {p : ℝ≥0∞}

/-- A family `F ⊆ Lp B p μ` is **totally bounded in the mean** if for every bounded measurable
set `s ⊆ E`, the set of Bochner integrals `{∫ x in s, f x ∂μ | f ∈ F}` is totally bounded in
`B`. -/
def IsTotallyBoundedInMean (F : Set (Lp B p μ)) : Prop :=
  ∀ s : Set E, Bornology.IsBounded s → MeasurableSet s →
    TotallyBounded ((fun f : Lp B p μ ↦ ∫ x in s, f x ∂μ) '' F)

/-- Definitional unfolding of `MeasureTheory.IsTotallyBoundedInMean`. -/
theorem isTotallyBoundedInMean_def (F : Set (Lp B p μ)) :
    IsTotallyBoundedInMean F ↔
      ∀ s : Set E, Bornology.IsBounded s → MeasurableSet s →
        TotallyBounded ((fun f : Lp B p μ ↦ ∫ x in s, f x ∂μ) '' F) :=
  Iff.rfl

/-- Subsets of families totally bounded in the mean are totally bounded in the mean. -/
theorem IsTotallyBoundedInMean.subset {F G : Set (Lp B p μ)} (hG : IsTotallyBoundedInMean G)
    (hFG : F ⊆ G) : IsTotallyBoundedInMean F :=
  fun s hs hms ↦ (hG s hs hms).subset (Set.image_mono hFG)

/-- The empty family is totally bounded in the mean. -/
@[simp]
theorem isTotallyBoundedInMean_empty : IsTotallyBoundedInMean (∅ : Set (Lp B p μ)) :=
  fun _ _ _ ↦ by simpa only [Set.image_empty] using totallyBounded_empty

private theorem norm_setIntegral_le_mul_norm [ProperSpace E] [IsLocallyFiniteMeasure μ]
    [Fact (1 ≤ p)] {s : Set E} (hs : Bornology.IsBounded s) (f : Lp B p μ) :
    ‖∫ x in s, f x ∂μ‖ ≤ ((μ.restrict s) Set.univ ^ (1 - 1 / p.toReal)).toReal * ‖f‖ := by
  have : IsFiniteMeasure (μ.restrict s) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hs.measure_lt_top⟩
  calc ‖∫ x in s, f x ∂μ‖
      ≤ ∫ x in s, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ((μ.restrict s) Set.univ ^ (1 - 1 / p.toReal)).toReal *
          (eLpNorm (⇑f) p (μ.restrict s)).toReal :=
        ((Lp.memLp f).restrict s).integral_norm_le_mul_eLpNorm Fact.out
    _ ≤ ((μ.restrict s) Set.univ ^ (1 - 1 / p.toReal)).toReal * ‖f‖ := by
        gcongr; rw [Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
          (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- Every totally bounded subset of `Lp B p μ` (`1 ≤ p`, proper domain, locally finite measure)
is totally bounded in the mean. -/
theorem _root_.TotallyBounded.isTotallyBoundedInMean [ProperSpace E] [IsLocallyFiniteMeasure μ]
    [Fact (1 ≤ p)] {F : Set (Lp B p μ)} (hF : TotallyBounded F) :
    IsTotallyBoundedInMean F := fun s hs _ ↦ by
  have : IsFiniteMeasure (μ.restrict s) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hs.measure_lt_top⟩
  set C : ℝ := ((μ.restrict s) Set.univ ^ (1 - 1 / p.toReal)).toReal
  refine hF.image (Metric.uniformContinuous_iff.mpr fun ε hε ↦
    ⟨ε / (C + 1), by positivity, fun f g hfg ↦ ?_⟩)
  rw [dist_eq_norm] at hfg ⊢
  have hsub : (∫ x in s, f x ∂μ) - (∫ x in s, g x ∂μ) = ∫ x in s, (f - g) x ∂μ := by
    rw [← integral_sub (((Lp.memLp f).restrict s).integrable Fact.out)
      (((Lp.memLp g).restrict s).integrable Fact.out)]
    exact integral_congr_ae ((ae_restrict_of_ae (Lp.coeFn_sub f g)).mono fun _ hx ↦ hx.symm)
  calc ‖(∫ x in s, f x ∂μ) - (∫ x in s, g x ∂μ)‖
      = ‖∫ x in s, (f - g) x ∂μ‖ := by rw [hsub]
    _ ≤ C * ‖f - g‖ := norm_setIntegral_le_mul_norm hs (f - g)
    _ ≤ (C + 1) * ‖f - g‖ := by gcongr; linarith
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hfg (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

end TotallyBoundedInMean

section UniformlyLpIntegrable

variable {α B : Type*} [MeasurableSpace α] [NormedAddCommGroup B] {μ : Measure α} {p : ℝ≥0∞}

/-- A family `F ⊆ Lp B p μ` is **uniformly `Lᵖ`-integrable** if for every `ε > 0` there exists
`r : ℝ` such that `∫ x in {x | r < ‖f x‖}, ‖f x‖ ^ p.toReal ∂μ < ε` for all `f ∈ F`. -/
def IsUniformlyLpIntegrable (F : Set (Lp B p μ)) : Prop :=
  ∀ ε > 0, ∃ r : ℝ, ∀ f ∈ F, ∫ x in {x : α | r < ‖f x‖}, ‖f x‖ ^ p.toReal ∂μ < ε

/-- Definitional unfolding of `MeasureTheory.IsUniformlyLpIntegrable`. -/
theorem isUniformlyLpIntegrable_def (F : Set (Lp B p μ)) :
    IsUniformlyLpIntegrable F ↔
      ∀ ε > 0, ∃ r : ℝ, ∀ f ∈ F, ∫ x in {x : α | r < ‖f x‖}, ‖f x‖ ^ p.toReal ∂μ < ε :=
  Iff.rfl

/-- Subsets of uniformly `Lᵖ`-integrable families are uniformly `Lᵖ`-integrable. -/
theorem IsUniformlyLpIntegrable.subset {F G : Set (Lp B p μ)} (hG : IsUniformlyLpIntegrable G)
    (hFG : F ⊆ G) : IsUniformlyLpIntegrable F :=
  fun ε hε ↦ let ⟨r, hr⟩ := hG ε hε; ⟨r, fun f hf ↦ hr f (hFG hf)⟩

/-- The empty family is uniformly `Lᵖ`-integrable. -/
@[simp]
theorem isUniformlyLpIntegrable_empty : IsUniformlyLpIntegrable (∅ : Set (Lp B p μ)) :=
  fun _ _ ↦ ⟨0, fun _ hf ↦ hf.elim⟩

/-- Every singleton in `Lp B p μ` (`1 ≤ p < ∞`) on any measure space is uniformly
`Lᵖ`-integrable. -/
theorem isUniformlyLpIntegrable_singleton [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : Lp B p μ) :
    IsUniformlyLpIntegrable ({f} : Set (Lp B p μ)) := fun ε hε ↦ by
  obtain ⟨N, hN⟩ := exists_nat_setIntegral_lt_of_antitone_nullMeasurable
    ((Lp.memLp f).integrable_norm_rpow (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp)
    (fun n : ℕ ↦ nullMeasurableSet_lt aemeasurable_const
      (Lp.aestronglyMeasurable f).norm.aemeasurable)
    (fun _ _ hij _ (hx : _ < ‖f _‖) ↦ lt_of_le_of_lt (Nat.cast_le.mpr hij) hx)
    (by ext x; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
      not_lt]; exact exists_nat_ge ‖f x‖) hε
  exact ⟨(N : ℝ), fun g hg ↦ by rwa [mem_singleton_iff.mp hg]⟩

/-- The union of two uniformly `Lᵖ`-integrable families is uniformly `Lᵖ`-integrable for
`1 ≤ p < ∞`. -/
theorem isUniformlyLpIntegrable_union [Fact (1 ≤ p)] (hp : p ≠ ∞) {F G : Set (Lp B p μ)}
    (hF : IsUniformlyLpIntegrable F) (hG : IsUniformlyLpIntegrable G) :
    IsUniformlyLpIntegrable (F ∪ G) := fun ε hε ↦ by
  obtain ⟨rF, hrF⟩ := hF ε hε
  obtain ⟨rG, hrG⟩ := hG ε hε
  exact ⟨max rF rG, fun f hf ↦ hf.elim
    (fun h ↦ lt_of_le_of_lt (setIntegral_norm_rpow_mono hp f
      fun _ (hx : _ < ‖f _‖) ↦ lt_of_le_of_lt (le_max_left _ _) hx) (hrF f h))
    (fun h ↦ lt_of_le_of_lt (setIntegral_norm_rpow_mono hp f
      fun _ (hx : _ < ‖f _‖) ↦ lt_of_le_of_lt (le_max_right _ _) hx) (hrG f h))⟩

/-- Every finite subset of `Lp B p μ` (`1 ≤ p < ∞`) is uniformly `Lᵖ`-integrable. -/
theorem _root_.Set.Finite.isUniformlyLpIntegrable [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {F : Set (Lp B p μ)} (hF : F.Finite) : IsUniformlyLpIntegrable F :=
  finite_of_empty_singleton_union isUniformlyLpIntegrable_empty
    (isUniformlyLpIntegrable_singleton hp) (fun _ _ ↦ isUniformlyLpIntegrable_union hp) hF

/-- Every totally bounded subset of `Lp B p μ` (`1 ≤ p < ∞`) on any measure space is uniformly
`Lᵖ`-integrable. -/
theorem _root_.TotallyBounded.isUniformlyLpIntegrable [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {F : Set (Lp B p μ)} (hF : TotallyBounded F) : IsUniformlyLpIntegrable F := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  intro ε hε
  set C : ℝ := (2 : ℝ) ^ (p.toReal - 1)
  have hC : 0 < C := Real.rpow_pos_of_pos two_pos _
  set η : ℝ := ε / (3 * C)
  have hη : 0 < η := by positivity
  obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp hF (η ^ p.toReal⁻¹) (by positivity)
  obtain ⟨r₀, hr₀⟩ := htfin.isUniformlyLpIntegrable hp η hη
  set r₁ : ℝ := max r₀ 1
  refine ⟨2 * r₁, fun f hf ↦ ?_⟩
  obtain ⟨g, hgt, hfg⟩ := mem_iUnion₂.mp (htcov hf)
  rw [mem_ball, dist_eq_norm] at hfg
  have hfg_pow : ‖f - g‖ ^ p.toReal < η :=
    (Real.rpow_lt_rpow (norm_nonneg _) hfg hr0).trans_eq (Real.rpow_inv_rpow hη.le hr0.ne')
  set S : Set α := {x : α | 2 * r₁ < ‖f x‖}
  have hind_meas : NullMeasurableSet {x : α | r₀ < ‖g x‖} μ :=
    nullMeasurableSet_lt aemeasurable_const (Lp.aestronglyMeasurable g).norm.aemeasurable
  have hind_int : Integrable ({x : α | r₀ < ‖g x‖}.indicator fun y ↦ ‖g y‖ ^ p.toReal) μ :=
    ((Lp.memLp g).integrable_norm_rpow hp0 hp).indicator₀ hind_meas
  have hdom : ∀ᵐ x ∂μ.restrict S, ‖g x‖ ^ p.toReal ≤ ‖(f - g) x‖ ^ p.toReal +
      {x : α | r₀ < ‖g x‖}.indicator (fun y ↦ ‖g y‖ ^ p.toReal) x := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub f g), ae_restrict_mem₀
      (nullMeasurableSet_lt aemeasurable_const (Lp.aestronglyMeasurable f).norm.aemeasurable)]
      with x hx hxS
    rw [mem_ofPred_eq] at hxS
    by_cases hgx : r₁ < ‖g x‖
    · rw [indicator_of_mem (lt_of_le_of_lt (le_max_left _ _) hgx)]
      linarith [Real.rpow_nonneg (norm_nonneg ((f - g) x)) p.toReal]
    · push Not at hgx
      have hsub : r₁ < ‖(f - g) x‖ := by
        rw [hx, Pi.sub_apply]; linarith [norm_le_norm_sub_add (f x) (g x)]
      have hpow : ‖g x‖ ^ p.toReal ≤ ‖(f - g) x‖ ^ p.toReal :=
        Real.rpow_le_rpow (norm_nonneg _) (le_trans hgx hsub.le) hr0.le
      linarith [Set.indicator_nonneg (s := {x : α | r₀ < ‖g x‖})
        (f := fun y ↦ ‖g y‖ ^ p.toReal) (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x]
  have hfg_int := ((Lp.memLp (f - g)).integrable_norm_rpow hp0 hp).integrableOn (s := S)
  have hgS_le : ∫ x in S, ‖g x‖ ^ p.toReal ∂μ < 2 * η := by
    have h1 : ∫ x in S, ‖g x‖ ^ p.toReal ∂μ ≤ ∫ x in S, (‖(f - g) x‖ ^ p.toReal +
        {x : α | r₀ < ‖g x‖}.indicator (fun y ↦ ‖g y‖ ^ p.toReal) x) ∂μ :=
      integral_mono_ae ((Lp.memLp g).integrable_norm_rpow hp0 hp).integrableOn
        (hfg_int.add hind_int.integrableOn) hdom
    rw [integral_add hfg_int hind_int.integrableOn] at h1
    have h3 : ∫ x in S, ‖(f - g) x‖ ^ p.toReal ∂μ ≤ ‖f - g‖ ^ p.toReal := by
      rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp (f - g)]
      exact setIntegral_le_integral ((Lp.memLp (f - g)).integrable_norm_rpow hp0 hp)
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    have h4 : ∫ x in S, {x : α | r₀ < ‖g x‖}.indicator (fun y ↦ ‖g y‖ ^ p.toReal) x ∂μ ≤
        ∫ x in {x : α | r₀ < ‖g x‖}, ‖g x‖ ^ p.toReal ∂μ := by
      rw [← integral_indicator₀ hind_meas]
      exact setIntegral_le_integral hind_int (ae_of_all _ fun x ↦
        Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x)
    linarith [hr₀ g hgt]
  calc ∫ x in S, ‖f x‖ ^ p.toReal ∂μ
      ≤ C * (‖f - g‖ ^ p.toReal + ∫ x in S, ‖g x‖ ^ p.toReal ∂μ) :=
        setIntegral_norm_rpow_le_two_rpow_mul hp f g S
    _ < C * (η + 2 * η) := mul_lt_mul_of_pos_left (add_lt_add hfg_pow hgS_le) hC
    _ = ε := by dsimp only [η]; field_simp [hC.ne']; ring

/-- Uniform `Lᵖ`-integrability implies uniform absolute continuity of the `Lᵖ`-norm integrals on
measurable sets of small measure, for any measure space `(α, μ)` and `1 ≤ p < ∞`. -/
theorem IsUniformlyLpIntegrable.exists_setIntegral_norm_rpow_lt [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {F : Set (Lp B p μ)} (hF : IsUniformlyLpIntegrable F) :
    ∀ ε > 0, ∃ δ > 0, ∀ D : Set α, MeasurableSet D → μ D < ENNReal.ofReal δ →
      ∀ f ∈ F, ∫ x in D, ‖f x‖ ^ p.toReal ∂μ < ε := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  intro ε hε
  obtain ⟨r₀, hr₀⟩ := hF (ε / 2) (half_pos hε)
  set r : ℝ := max r₀ 1
  have hr_pow_pos : 0 < r ^ p.toReal :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  set δ : ℝ := ε / (2 * r ^ p.toReal)
  refine ⟨δ, by positivity, fun D hD hμD f hf ↦ ?_⟩
  have hμD_ne_top : μ D ≠ ∞ := (lt_of_lt_of_le hμD le_top).ne
  have hμD_real : μ.real D < δ := by
    rw [measureReal_def]
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ δ)] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hμD
  set S : Set α := {x : α | r < ‖f x‖}
  have hS_null : NullMeasurableSet S μ :=
    nullMeasurableSet_lt aemeasurable_const (Lp.aestronglyMeasurable f).norm.aemeasurable
  have hsplit : ∫ x in D, ‖f x‖ ^ p.toReal ∂μ =
      ∫ x in D ∩ S, ‖f x‖ ^ p.toReal ∂μ + ∫ x in D ∩ Sᶜ, ‖f x‖ ^ p.toReal ∂μ := by
    have h := integral_add_compl₀ (μ := μ.restrict D)
      (hS_null.mono_ac Measure.restrict_le_self.absolutelyContinuous)
      ((Lp.memLp f).integrable_norm_rpow hp0 hp).integrableOn
    rw [Measure.restrict_restrict₀ (hS_null.mono_ac Measure.restrict_le_self.absolutelyContinuous),
      Measure.restrict_restrict₀
        (hS_null.compl.mono_ac Measure.restrict_le_self.absolutelyContinuous),
      inter_comm S D, inter_comm Sᶜ D] at h
    exact h.symm
  have htail : ∫ x in D ∩ S, ‖f x‖ ^ p.toReal ∂μ < ε / 2 :=
    lt_of_le_of_lt (setIntegral_norm_rpow_mono hp f fun _ hx ↦
      lt_of_le_of_lt (le_max_left _ _) (show r < ‖f _‖ from hx.2)) (hr₀ f hf)
  have hlow : ∫ x in D ∩ Sᶜ, ‖f x‖ ^ p.toReal ∂μ < ε / 2 := by
    have : IsFiniteMeasure (μ.restrict (D ∩ Sᶜ)) := isFiniteMeasure_restrict.2
      (ne_top_of_le_ne_top hμD_ne_top (measure_mono inter_subset_left))
    have hle1 : ∫ x in D ∩ Sᶜ, ‖f x‖ ^ p.toReal ∂μ ≤ ∫ x in D ∩ Sᶜ, r ^ p.toReal ∂μ := by
      refine integral_mono_ae ((Lp.memLp f).integrable_norm_rpow hp0 hp).integrableOn
        (integrable_const _) ?_
      filter_upwards [ae_restrict_mem₀ (hD.nullMeasurableSet.inter hS_null.compl)] with x hx
      exact Real.rpow_le_rpow (norm_nonneg _) (not_lt.mp hx.2) hr0.le
    have hle2 : ∫ x in D ∩ Sᶜ, r ^ p.toReal ∂μ ≤ μ.real D * r ^ p.toReal := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_left hμD_ne_top) hr_pow_pos.le
    have hlt3 : μ.real D * r ^ p.toReal < ε / 2 := by
      calc μ.real D * r ^ p.toReal < δ * r ^ p.toReal :=
            mul_lt_mul_of_pos_right hμD_real hr_pow_pos
        _ = ε / 2 := by dsimp only [δ]; field_simp [hr_pow_pos.ne']
    linarith
  linarith

end UniformlyLpIntegrable

/-! ### Kolmogorov–Riesz–Aubin–Simon Theorem -/

section LatticeCubes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def coordCube {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (δ : ℝ) : Set E :=
  e ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ico (-δ) δ

private def latticeCube {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (δ : ℝ) (k : Fin d → ℤ) : Set E :=
  (fun x ↦ x + e.symm (fun i ↦ 2 * δ * (k i : ℝ))) '' coordCube e δ

private theorem latticeCube_eq_preimage {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (δ : ℝ)
    (k : Fin d → ℤ) :
    latticeCube e δ k = (fun x ↦ x + -e.symm (fun i ↦ 2 * δ * (k i : ℝ))) ⁻¹' coordCube e δ := by
  ext x
  simp only [latticeCube, Set.mem_image, Set.mem_preimage]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa only [add_neg_cancel_right] using hy,
    fun hx ↦ ⟨x + -e.symm (fun i ↦ 2 * δ * (k i : ℝ)), hx, neg_add_cancel_right _ _⟩⟩

private theorem measurableSet_coordCube [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (δ : ℝ) : MeasurableSet (coordCube e δ) :=
  (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage e.continuous.measurable

private theorem isBounded_coordCube {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    Bornology.IsBounded (coordCube e δ) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
  refine ⟨‖(e.symm : (Fin d → ℝ) →L[ℝ] E)‖ * δ, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  have hex : ‖e x‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ.le).mpr fun i ↦
    by rw [Real.norm_eq_abs, abs_le]; exact ⟨(hx i (mem_univ i)).1, (hx i (mem_univ i)).2.le⟩
  calc ‖x‖ = ‖e.symm (e x)‖ := by rw [e.symm_apply_apply]
    _ ≤ ‖(e.symm : (Fin d → ℝ) →L[ℝ] E)‖ * ‖e x‖ := e.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖(e.symm : (Fin d → ℝ) →L[ℝ] E)‖ * δ := mul_le_mul_of_nonneg_left hex (norm_nonneg _)

private theorem coordCube_double_eq_smul {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (δ : ℝ) :
    coordCube e (2 * δ) = (2 : ℝ) • coordCube e δ := by
  ext x
  simp only [coordCube, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico, Set.mem_smul_set]
  refine ⟨fun hx ↦ ⟨(2⁻¹ : ℝ) • x, fun i ↦ ?_, by simp⟩, fun ⟨y, hy, hx⟩ i ↦ ?_⟩
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  · rw [← hx]; simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩

private theorem measurableSet_latticeCube [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (δ : ℝ) (k : Fin d → ℤ) : MeasurableSet (latticeCube e δ k) :=
  latticeCube_eq_preimage e δ k ▸
    (measurableSet_coordCube e δ).preimage (continuous_id.add continuous_const).measurable

private theorem isBounded_latticeCube {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (k : Fin d → ℤ) : Bornology.IsBounded (latticeCube e δ k) :=
  (isometry_add_right _).lipschitzWith.isBounded_image (isBounded_coordCube e hδ)

private theorem pairwise_disjoint_latticeCube {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) {δ : ℝ}
    (hδ : 0 < δ) : Pairwise fun k₁ k₂ ↦ Disjoint (latticeCube e δ k₁) (latticeCube e δ k₂) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
  apply hne; ext i
  have hcoord : e y₁ i + 2 * δ * (k₁ i : ℝ) = e y₂ i + 2 * δ * (k₂ i : ℝ) := by
    simpa only [map_add, ContinuousLinearEquiv.apply_symm_apply, Pi.add_apply] using
      (congrArg (fun z ↦ e z i) hxy).symm
  have h1 := hy₁ i (mem_univ i); have h2 := hy₂ i (mem_univ i)
  have hlt : |(k₁ i : ℝ) - (k₂ i : ℝ)| < 1 :=
    abs_lt.mpr ⟨by nlinarith [h1.1, h1.2, h2.1, h2.2], by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
  have hint : |(k₁ i - k₂ i : ℤ)| < 1 :=
    Int.cast_lt (R := ℝ).mp (by simpa only [Int.cast_abs, Int.cast_sub, Int.cast_one] using hlt)
  have habs := abs_lt.mp hint
  omega

private theorem sub_mem_coordCube_double {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (δ : ℝ)
    (k : Fin d → ℤ) {x y : E} (hx : x ∈ latticeCube e δ k) (hy : y ∈ latticeCube e δ k) :
    y - x ∈ coordCube e (2 * δ) := by
  rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
  rw [show (v + e.symm fun i ↦ 2 * δ * (k i : ℝ)) -
      (u + e.symm fun i ↦ 2 * δ * (k i : ℝ)) = v - u by abel]
  intro i _
  simp only [map_sub, Pi.sub_apply, mem_Ico]
  exact ⟨by linarith [(hu i (mem_univ i)).2, (hv i (mem_univ i)).1],
    by linarith [(hu i (mem_univ i)).1, (hv i (mem_univ i)).2]⟩

private theorem closedBall_subset_biUnion_latticeCube {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) {δ : ℝ}
    (hδ : 0 < δ) (R : ℝ) :
    ∃ I : Finset (Fin d → ℤ), closedBall (0 : E) R ⊆ ⋃ k ∈ I, latticeCube e δ k := by
  set M : ℕ := Nat.ceil ((‖(e : E →L[ℝ] (Fin d → ℝ))‖ * max R 0 + δ) / (2 * δ)) + 1
  let I : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  refine ⟨I, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hx
  let k : Fin d → ℤ := fun i ↦ Int.floor ((e x i + δ) / (2 * δ))
  have hk_mem : k ∈ I := by
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_
    have hnorm_ex : |e x i| ≤ ‖(e : E →L[ℝ] (Fin d → ℝ))‖ * max R 0 :=
      (show |e x i| ≤ ‖e x‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (e x) i).trans
        ((e.toContinuousLinearMap.le_opNorm x).trans
          (mul_le_mul_of_nonneg_left (hx.trans (le_max_left R 0)) (norm_nonneg _)))
    have hbound : |(e x i + δ) / (2 * δ)| ≤ (M : ℝ) - 1 := by
      have hM : (‖(e : E →L[ℝ] (Fin d → ℝ))‖ * max R 0 + δ) / (2 * δ) ≤ (M : ℝ) - 1 := by
        dsimp only [M]; push_cast
        linarith [Nat.le_ceil ((‖(e : E →L[ℝ] (Fin d → ℝ))‖ * max R 0 + δ) / (2 * δ))]
      have habs : |e x i + δ| ≤ ‖(e : E →L[ℝ] (Fin d → ℝ))‖ * max R 0 + δ := by
        linarith [abs_add_le (e x i) δ, abs_of_pos hδ]
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * δ)]
      exact (div_le_div_of_nonneg_right habs (by positivity)).trans hM
    rw [abs_le] at hbound
    exact ⟨Int.cast_le (R := ℝ).mp
        (by push_cast; linarith [Int.sub_one_lt_floor ((e x i + δ) / (2 * δ))]),
      Int.cast_le (R := ℝ).mp
        (by push_cast; linarith [Int.floor_le ((e x i + δ) / (2 * δ))])⟩
  refine mem_iUnion₂.mpr ⟨k, hk_mem, x - e.symm (fun i ↦ 2 * δ * (k i : ℝ)), fun i _ ↦ ?_,
    sub_add_cancel _ _⟩
  simp only [map_sub, ContinuousLinearEquiv.apply_symm_apply, Pi.sub_apply, mem_Ico]
  exact ⟨by linarith [(le_div_iff₀ (by positivity)).mp (Int.floor_le ((e x i + δ) / (2 * δ)))],
    by linarith [(div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one ((e x i + δ) / (2 * δ)))]⟩

end LatticeCubes

section KolmogorovRiesz

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem coordCube_measure_pos {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    0 < μ (coordCube e δ) :=
  lt_of_lt_of_le
    (((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage e.continuous).measure_pos μ
      ⟨0, fun _ _ ↦ by simp [hδ]⟩)
    (measure_mono fun _ hx i _ ↦ ⟨(hx i (mem_univ i)).1.le, (hx i (mem_univ i)).2⟩)

omit [BorelSpace E] in
private theorem coordCube_measure_lt_top {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    μ (coordCube e δ) < ∞ :=
  (isBounded_coordCube e hδ).measure_lt_top

omit [FiniteDimensional ℝ E] in
private theorem measure_latticeCube {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (δ : ℝ) (k : Fin d → ℤ) :
    μ (latticeCube e δ k) = μ (coordCube e δ) :=
  latticeCube_eq_preimage e δ k ▸ measure_preimage_add_right μ _ _

/-- Pointwise Jensen bound on a lattice cube `Q_k`: `‖f x - avg_{Q_k} f‖ₑ^p` is at most
`(μ Q)⁻¹ * ∫⁻_{Q_k} ‖f x - f y‖ₑ^p`. -/
private theorem enorm_sub_avg_rpow_le [CompleteSpace B] {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hp : p ≠ ∞) (k : Fin d → ℤ) (f : Lp B p μ) (x : E) :
    ‖f x - (μ.real (coordCube e δ))⁻¹ • ∫ y in latticeCube e δ k, f y ∂μ‖ₑ ^ p.toReal ≤
      (μ (coordCube e δ))⁻¹ * ∫⁻ y in latticeCube e δ k, ‖f x - f y‖ₑ ^ p.toReal ∂μ := by
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hr0 : 0 < p.toReal := one_pos.trans_le hr
  set Q := coordCube e δ; set Qk := latticeCube e δ k
  have hQ_pos : 0 < μ Q := coordCube_measure_pos e hδ
  have hQ_lt : μ Q < ∞ := coordCube_measure_lt_top e hδ
  have hQ_real_pos : 0 < μ.real Q := ENNReal.toReal_pos hQ_pos.ne' hQ_lt.ne
  have hQk_meas : μ Qk = μ Q := measure_latticeCube e δ k
  have : IsFiniteMeasure (μ.restrict Qk) :=
    ⟨by simpa only [Measure.restrict_apply_univ, hQk_meas] using hQ_lt⟩
  have hdiff_eq :
      f x - (μ.real Q)⁻¹ • ∫ y in Qk, f y ∂μ = (μ.real Q)⁻¹ • ∫ y in Qk, (f x - f y) ∂μ := by
    rw [integral_sub (integrable_const (f x)) (((Lp.memLp f).restrict Qk).integrable Fact.out),
      setIntegral_const, smul_sub,
      show μ.real Qk = μ.real Q by rw [measureReal_def, hQk_meas, measureReal_def],
      inv_smul_smul₀ hQ_real_pos.ne']
  have hnorm_le : ‖f x - (μ.real Q)⁻¹ • ∫ y in Qk, f y ∂μ‖ₑ ≤
      (μ Q)⁻¹ * ∫⁻ y in Qk, ‖f x - f y‖ₑ ∂μ := by
    rw [hdiff_eq, eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hQ_real_pos.le),
      show ENNReal.ofReal (μ.real Q)⁻¹ = (μ Q)⁻¹ by
        rw [measureReal_def, ← ENNReal.toReal_inv,
          ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hQ_pos.ne')]]
    exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
  calc ‖f x - (μ.real Q)⁻¹ • ∫ y in Qk, f y ∂μ‖ₑ ^ p.toReal
      ≤ ((μ Q)⁻¹ * ∫⁻ y in Qk, ‖f x - f y‖ₑ ∂μ) ^ p.toReal :=
        ENNReal.rpow_le_rpow hnorm_le hr0.le
    _ = (μ Q)⁻¹ ^ p.toReal * (∫⁻ y in Qk, ‖f x - f y‖ₑ ∂μ) ^ p.toReal :=
        ENNReal.mul_rpow_of_nonneg _ _ hr0.le
    _ ≤ (μ Q)⁻¹ ^ p.toReal * ((μ.restrict Qk) Set.univ ^ (p.toReal - 1) *
          ∫⁻ y in Qk, ‖f x - f y‖ₑ ^ p.toReal ∂μ) :=
        mul_le_mul_right (TauCeti.rpow_lintegral_le_measure_univ_rpow_mul hr) _
    _ = (μ Q)⁻¹ * ∫⁻ y in Qk, ‖f x - f y‖ₑ ^ p.toReal ∂μ := by
        rw [Measure.restrict_apply_univ, hQk_meas, ← mul_assoc, ENNReal.inv_rpow,
          ENNReal.rpow_sub _ _ hQ_pos.ne' hQ_lt.ne, ENNReal.rpow_one, div_eq_mul_inv, ← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.rpow_pos hQ_pos hQ_lt.ne).ne'
            (ENNReal.rpow_ne_top_of_nonneg hr0.le hQ_lt.ne), one_mul]

/-- Fubini-Tonelli double-integral estimate: the sum of `∫⁻_{Q_k} ‖f x - avg_{Q_k} f‖ₑ^p` over
`k ∈ I` is bounded by `(μ Q)⁻¹ * ∫⁻_{2Q} ∫⁻_E ‖f (x + h) - f x‖ₑ^p`. -/
private theorem sum_setLIntegral_sub_avg_le [CompleteSpace B] {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hp : p ≠ ∞) (I : Finset (Fin d → ℤ)) (f : Lp B p μ) :
    ∑ k ∈ I, ∫⁻ x in latticeCube e δ k,
        ‖f x - (μ.real (coordCube e δ))⁻¹ • ∫ y in latticeCube e δ k, f y ∂μ‖ₑ ^ p.toReal ∂μ ≤
      (μ (coordCube e δ))⁻¹ *
        ∫⁻ h in coordCube e (2 * δ), ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ ∂μ := by
  set Q := coordCube e δ; set Q2 := coordCube e (2 * δ)
  have hQ_pos : 0 < μ Q := coordCube_measure_pos e hδ
  have hstep (k : Fin d → ℤ) : ∫⁻ x in latticeCube e δ k,
        ‖f x - (μ.real Q)⁻¹ • ∫ y in latticeCube e δ k, f y ∂μ‖ₑ ^ p.toReal ∂μ ≤
      (μ Q)⁻¹ * ∫⁻ x in latticeCube e δ k, ∫⁻ h in Q2, ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ ∂μ := by
    have hinner : ∫⁻ x in latticeCube e δ k, ∫⁻ y in latticeCube e δ k,
          ‖f x - f y‖ₑ ^ p.toReal ∂μ ∂μ ≤
        ∫⁻ x in latticeCube e δ k, ∫⁻ h in Q2, ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ ∂μ := by
      refine setLIntegral_mono' (measurableSet_latticeCube e δ k) fun x hx ↦ ?_
      have hshift : ∫⁻ y in latticeCube e δ k, ‖f x - f y‖ₑ ^ p.toReal ∂μ =
          ∫⁻ h in ((x + ·) ⁻¹' latticeCube e δ k), ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ := by
        rw [← lintegral_indicator (measurableSet_latticeCube e δ k),
          ← lintegral_add_left_eq_self _ x,
          ← lintegral_indicator ((measurableSet_latticeCube e δ k).preimage
            (measurable_const_add x))]
        exact lintegral_congr fun h ↦ by
          by_cases hh : x + h ∈ latticeCube e δ k <;> simp [hh, eNorm_sub_rev]
      rw [hshift]
      exact lintegral_mono_set fun h hh ↦ by
        simpa only [add_sub_cancel_left] using sub_mem_coordCube_double e δ k hx hh
    calc ∫⁻ x in latticeCube e δ k,
            ‖f x - (μ.real Q)⁻¹ • ∫ y in latticeCube e δ k, f y ∂μ‖ₑ ^ p.toReal ∂μ
        ≤ ∫⁻ x in latticeCube e δ k,
            ((μ Q)⁻¹ * ∫⁻ y in latticeCube e δ k, ‖f x - f y‖ₑ ^ p.toReal ∂μ) ∂μ :=
          lintegral_mono (enorm_sub_avg_rpow_le e hδ hp k f)
      _ = (μ Q)⁻¹ * ∫⁻ x in latticeCube e δ k,
            ∫⁻ y in latticeCube e δ k, ‖f x - f y‖ₑ ^ p.toReal ∂μ ∂μ :=
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hQ_pos.ne')
      _ ≤ (μ Q)⁻¹ * ∫⁻ x in latticeCube e δ k,
            ∫⁻ h in Q2, ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ ∂μ := mul_le_mul_right hinner _
  set g : E → B := (Lp.aestronglyMeasurable f).mk f
  have hfg_ae : (⇑f : E → B) =ᵐ[μ] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hjoint : Measurable (fun z : E × E ↦ ‖g (z.1 + z.2) - g z.1‖ₑ ^ p.toReal) := by
    have hg : StronglyMeasurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
    exact ((hg.comp_measurable measurable_add).sub
      (hg.comp_measurable measurable_fst)).eNorm.pow_const _
  have hcongr_in : ∀ᵐ x ∂μ, ∫⁻ h in Q2, ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ =
      ∫⁻ h in Q2, ‖g (x + h) - g x‖ₑ ^ p.toReal ∂μ := by
    filter_upwards [hfg_ae] with x hgx
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae
      ((measurePreserving_add_left μ x).quasiMeasurePreserving.ae_eq_comp hfg_ae)] with h hh
    simp only [Function.comp_apply] at hh; rw [hh, hgx]
  have hcongr_out (h : E) :
      ∫⁻ x, ‖g (x + h) - g x‖ₑ ^ p.toReal ∂μ = ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfg_ae,
      (measurePreserving_add_right μ h).quasiMeasurePreserving.ae_eq_comp hfg_ae] with x hgx hh
    simp only [Function.comp_apply] at hh; rw [hgx, hh]
  calc ∑ k ∈ I, ∫⁻ x in latticeCube e δ k,
          ‖f x - (μ.real Q)⁻¹ • ∫ y in latticeCube e δ k, f y ∂μ‖ₑ ^ p.toReal ∂μ
      ≤ ∑ k ∈ I, (μ Q)⁻¹ * ∫⁻ x in latticeCube e δ k,
          ∫⁻ h in Q2, ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ ∂μ := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = (μ Q)⁻¹ * ∫⁻ x in ⋃ k ∈ I, latticeCube e δ k,
          ∫⁻ h in Q2, ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ ∂μ := by
        rw [← Finset.mul_sum, lintegral_biUnion_finset
          (fun k₁ _ k₂ _ hne ↦ pairwise_disjoint_latticeCube e hδ hne)
          (fun k _ ↦ measurableSet_latticeCube e δ k)]
    _ ≤ (μ Q)⁻¹ * ∫⁻ x, ∫⁻ h in Q2, ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ ∂μ :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ = (μ Q)⁻¹ * ∫⁻ h in Q2, ∫⁻ x, ‖g (x + h) - g x‖ₑ ^ p.toReal ∂μ ∂μ := by
        rw [lintegral_congr_ae hcongr_in, lintegral_lintegral_swap hjoint.aemeasurable]
    _ = (μ Q)⁻¹ * ∫⁻ h in Q2, ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ ∂μ := by
        congr 1
        exact setLIntegral_congr_fun (measurableSet_coordCube e (2 * δ)) fun h _ ↦ hcongr_out h

private theorem sum_setIntegral_sub_avg_rpow_lt [CompleteSpace B] {d : ℕ}
    (hd : d = Module.finrank ℝ E) (e : E ≃L[ℝ] (Fin d → ℝ)) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hp : p ≠ ∞) (I : Finset (Fin d → ℤ)) (f : Lp B p μ)
    (heq : ∀ h ∈ coordCube e (2 * δ), ∫ x, ‖f (x + h) - f x‖ ^ p.toReal ∂μ < η ^ p.toReal) :
    ∑ k ∈ I, ∫ x in latticeCube e δ k,
      ‖f x - (μ.real (coordCube e δ))⁻¹ • ∫ y in latticeCube e δ k, f y ∂μ‖ ^ p.toReal ∂μ <
      (2 : ℝ) ^ d * η ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set Q := coordCube e δ; set Q2 := coordCube e (2 * δ)
  have hQ_pos : 0 < μ Q := coordCube_measure_pos e hδ
  have hQ_lt : μ Q < ∞ := coordCube_measure_lt_top e hδ
  have hQ2_pos : 0 < μ Q2 := coordCube_measure_pos e (by positivity)
  have hQ2_lt : μ Q2 < ∞ := coordCube_measure_lt_top e (by positivity)
  have hQ2_meas : μ Q2 = ENNReal.ofReal ((2 : ℝ) ^ d) * μ Q := by
    rw [show Q2 = (2 : ℝ) • Q from coordCube_double_eq_smul e δ,
      Measure.addHaar_smul_of_nonneg μ (by positivity : (0 : ℝ) ≤ 2), ← hd]
  have hinner_eq (h : E) : ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ =
      ENNReal.ofReal (∫ x, ‖f (x + h) - f x‖ ^ p.toReal ∂μ) := by
    have hmem : MemLp (fun x ↦ f (x + h) - f x) p μ :=
      ((Lp.memLp f).comp_measurePreserving (measurePreserving_add_right μ h)).sub (Lp.memLp f)
    rw [ofReal_integral_eq_lintegral_ofReal (hmem.integrable_norm_rpow hp0 hp)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr fun _ ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
  have hle_top : ∫⁻ h in Q2, ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := η ^ p.toReal)) hQ2_lt.ne) ?_
    rw [← setLIntegral_const Q2 (ENNReal.ofReal (η ^ p.toReal))]
    exact setLIntegral_mono' (measurableSet_coordCube e (2 * δ)) fun h hh ↦ by
      rw [hinner_eq h]; exact ENNReal.ofReal_le_ofReal (heq h hh).le
  have hstrict_rhs : (μ Q)⁻¹ * ∫⁻ h in Q2, ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ ∂μ <
      ENNReal.ofReal ((2 : ℝ) ^ d * η ^ p.toReal) := by
    have hbound : ∫⁻ h in Q2, ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ ∂μ <
        μ Q2 * ENNReal.ofReal (η ^ p.toReal) :=
      (setLIntegral_strict_mono (measurableSet_coordCube e (2 * δ)) hQ2_pos.ne'
        measurable_const hle_top (ae_of_all _ fun h hh ↦ by
          rw [hinner_eq h]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (heq h hh))).trans_eq
        (by rw [setLIntegral_const, mul_comm])
    calc (μ Q)⁻¹ * ∫⁻ h in Q2, ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ p.toReal ∂μ ∂μ
        < (μ Q)⁻¹ * (μ Q2 * ENNReal.ofReal (η ^ p.toReal)) :=
          ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr hQ_lt.ne)
            (ENNReal.inv_ne_top.mpr hQ_pos.ne') hbound
      _ = ENNReal.ofReal ((2 : ℝ) ^ d * η ^ p.toReal) := by
          rw [hQ2_meas, mul_comm (ENNReal.ofReal ((2 : ℝ) ^ d)) (μ Q), mul_assoc, ← mul_assoc,
            ENNReal.inv_mul_cancel hQ_pos.ne' hQ_lt.ne, one_mul,
            ← ENNReal.ofReal_mul (by positivity)]
  have hlhs_eq : ENNReal.ofReal (∑ k ∈ I, ∫ x in latticeCube e δ k,
        ‖f x - (μ.real Q)⁻¹ • ∫ y in latticeCube e δ k, f y ∂μ‖ ^ p.toReal ∂μ) =
      ∑ k ∈ I, ∫⁻ x in latticeCube e δ k,
        ‖f x - (μ.real Q)⁻¹ • ∫ y in latticeCube e δ k, f y ∂μ‖ₑ ^ p.toReal ∂μ := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have : IsFiniteMeasure (μ.restrict (latticeCube e δ k)) :=
      ⟨by simpa only [Measure.restrict_apply_univ, measure_latticeCube] using hQ_lt⟩
    have hmem : MemLp (fun x ↦ f x - (μ.real Q)⁻¹ • ∫ y in latticeCube e δ k, f y ∂μ)
        p (μ.restrict (latticeCube e δ k)) := ((Lp.memLp f).restrict _).sub (memLp_const _)
    rw [ofReal_integral_eq_lintegral_ofReal (hmem.integrable_norm_rpow hp0 hp)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr fun _ ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp
    (hlhs_eq ▸ lt_of_le_of_lt (sum_setLIntegral_sub_avg_le e hδ hp I f) hstrict_rhs)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Fact (1 ≤ p)] in
/-- Total boundedness of the finite-dimensional cube-averaging map `P : F → (I → B)` from
total boundedness in the mean. -/
private theorem totallyBounded_cubeAverage {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (I : Finset (Fin d → ℤ)) {F : Set (Lp B p μ)} (htbm : IsTotallyBoundedInMean F) :
    TotallyBounded ((fun (f : Lp B p μ) (k : I) ↦
      (μ.real (coordCube e δ))⁻¹ • ∫ y in latticeCube e δ k.val, f y ∂μ) '' F) := by
  let P : Lp B p μ → (I → B) := fun f k ↦
    (μ.real (coordCube e δ))⁻¹ • ∫ y in latticeCube e δ k.val, f y ∂μ
  have hcoord (k : I) : TotallyBounded ((fun f : Lp B p μ ↦ P f k) '' F) := by
    have htbk := htbm (latticeCube e δ k.val) (isBounded_latticeCube e hδ k.val)
      (measurableSet_latticeCube e δ k.val)
    have hsmul : UniformContinuous (fun v : B ↦ (μ.real (coordCube e δ))⁻¹ • v) :=
      ((μ.real (coordCube e δ))⁻¹ • ContinuousLinearMap.id ℝ B).uniformContinuous
    simpa only [P, Set.image_image] using htbk.image hsmul
  have hpi : TotallyBounded (Set.univ.pi fun k : I ↦ (fun f : Lp B p μ ↦ P f k) '' F) := by
    rw [Metric.totallyBounded_iff]
    intro r hr
    choose t htfin htcov using fun k : I ↦ Metric.totallyBounded_iff.mp (hcoord k) r hr
    refine ⟨Set.univ.pi fun k : I ↦ t k, Set.Finite.pi fun k ↦ htfin k, fun v hv ↦ ?_⟩
    choose w hwt hwv using fun k : I ↦ mem_iUnion₂.mp (htcov k (hv k (mem_univ k)))
    refine mem_iUnion₂.mpr ⟨w, fun k _ ↦ hwt k, ?_⟩
    rw [mem_ball, dist_pi_lt_iff hr]
    exact fun k ↦ by simpa only [mem_ball] using hwv k
  refine hpi.subset ?_
  rintro _ ⟨f, hf, rfl⟩ k _
  exact ⟨f, hf, rfl⟩

/-- Resolution step in the Kolmogorov–Riesz–Aubin–Simon proof: if `f, g : Lp B p μ` have small
tails off `U = ⋃ k ∈ I, Q_k`, small cube-average approximation errors on `U`, and close cube
averages `avg f k, avg g k`, then `‖f - g‖ < ε`. -/
private theorem norm_sub_lt_of_cube_approx [CompleteSpace B] {d : ℕ}
    (hd : d = Module.finrank ℝ E) (e : E ≃L[ℝ] (Fin d → ℝ)) {δ R η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hp : p ≠ ∞) (I : Finset (Fin d → ℤ))
    (hIcov : closedBall (0 : E) R ⊆ ⋃ k ∈ I, latticeCube e δ k) (f g : Lp B p μ)
    (hRf : ∫ x in {x : E | R < ‖x‖}, ‖f x‖ ^ p.toReal ∂μ < η ^ p.toReal)
    (hRg : ∫ x in {x : E | R < ‖x‖}, ‖g x‖ ^ p.toReal ∂μ < η ^ p.toReal)
    (heqf : ∀ h ∈ coordCube e (2 * δ), ∫ x, ‖f (x + h) - f x‖ ^ p.toReal ∂μ < η ^ p.toReal)
    (heqg : ∀ h ∈ coordCube e (2 * δ), ∫ x, ‖g (x + h) - g x‖ ^ p.toReal ∂μ < η ^ p.toReal)
    (havg : ∀ k : I,
      ‖(μ.real (coordCube e δ))⁻¹ • ∫ y in latticeCube e δ k.val, f y ∂μ -
        (μ.real (coordCube e δ))⁻¹ • ∫ y in latticeCube e δ k.val, g y ∂μ‖ <
        η / (((I.card : ℝ) + 1) * μ.real (coordCube e δ)) ^ p.toReal⁻¹) :
    ‖f - g‖ < (3 + 2 * (2 : ℝ) ^ ((d : ℝ) / p.toReal)) * η := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set Q := coordCube e δ
  have hQ_lt : μ Q < ∞ := coordCube_measure_lt_top e hδ
  have hQ_real_pos : 0 < μ.real Q := ENNReal.toReal_pos (coordCube_measure_pos e hδ).ne' hQ_lt.ne
  set U : Set E := ⋃ k ∈ I, latticeCube e δ k
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion I fun k _ ↦ measurableSet_latticeCube e δ k
  have hUc_sub : Uᶜ ⊆ {x : E | R < ‖x‖} := fun x hx ↦
    lt_of_not_ge fun hle ↦ hx (hIcov (by simpa [mem_closedBall_zero_iff] using hle))
  have heLpNorm_ind_rpow {S : Set E} (hS : MeasurableSet S) {w : E → B}
      (hw : AEStronglyMeasurable w μ) :
      (eLpNorm (S.indicator w) p μ).toReal ^ p.toReal = ∫ x in S, ‖w x‖ ^ p.toReal ∂μ := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hp0 hp (hw.indicator hS),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      inv_mul_cancel₀ hr0.ne', Real.rpow_one, ← integral_indicator hS]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ S <;> simp [hx, Real.zero_rpow hr0.ne']
  have htail_lt (u : Lp B p μ)
      (hRu : ∫ x in {x : E | R < ‖x‖}, ‖u x‖ ^ p.toReal ∂μ < η ^ p.toReal) :
      (eLpNorm (Uᶜ.indicator ⇑u) p μ).toReal < η :=
    (Real.rpow_lt_rpow_iff ENNReal.toReal_nonneg hη.le hr0).mp <|
      (heLpNorm_ind_rpow hU_meas.compl (Lp.aestronglyMeasurable u)).symm ▸
        lt_of_le_of_lt (setIntegral_norm_rpow_mono hp u hUc_sub) hRu
  let avg : Lp B p μ → (Fin d → ℤ) → B := fun u k ↦ (μ.real Q)⁻¹ • ∫ y in latticeCube e δ k, u y ∂μ
  let A : Lp B p μ → E → B := fun u x ↦ ∑ k ∈ I, (latticeCube e δ k).indicator (fun _ ↦ avg u k) x
  have hA_mem (u : Lp B p μ) : MemLp (A u) p μ :=
    (memLp_finsetSum I fun k _ ↦ memLp_indicator_const p
      (measurableSet_latticeCube e δ k).nullMeasurableSet (avg u k)
      (Or.inr (by rw [measure_latticeCube]; exact hQ_lt.ne))).ae_eq
      (ae_of_all _ fun x ↦ by simp [A])
  have hA_eq_on (u : Lp B p μ) {k : Fin d → ℤ} (hk : k ∈ I) {x : E}
      (hx : x ∈ latticeCube e δ k) : A u x = avg u k := by
    dsimp only [A]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
      simp [Set.disjoint_left.mp (pairwise_disjoint_latticeCube e hδ hjk.symm) hx])
      (fun hni ↦ absurd hk hni)]
    simp [hx]
  have heLpNorm_U_rpow {w : E → B} (hw : MemLp w p μ) :
      (eLpNorm (U.indicator w) p μ).toReal ^ p.toReal =
        ∑ k ∈ I, ∫ x in latticeCube e δ k, ‖w x‖ ^ p.toReal ∂μ := by
    rw [heLpNorm_ind_rpow hU_meas hw.aestronglyMeasurable,
      integral_biUnion_finset I (fun k _ ↦ measurableSet_latticeCube e δ k)
        (fun k₁ _ k₂ _ hne ↦ pairwise_disjoint_latticeCube e hδ hne)
        (fun k _ ↦ (hw.integrable_norm_rpow hp0 hp).integrableOn)]
  have happrox_lt (u : Lp B p μ)
      (hequ : ∀ h ∈ coordCube e (2 * δ), ∫ x, ‖u (x + h) - u x‖ ^ p.toReal ∂μ < η ^ p.toReal) :
      (eLpNorm (U.indicator (⇑u - A u)) p μ).toReal < (2 : ℝ) ^ ((d : ℝ) / p.toReal) * η := by
    refine (Real.rpow_lt_rpow_iff ENNReal.toReal_nonneg (by positivity) hr0).mp ?_
    rw [heLpNorm_U_rpow ((Lp.memLp u).sub (hA_mem u)), Real.mul_rpow (by positivity) hη.le,
      ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hr0.ne', Real.rpow_natCast]
    have hcongr : ∑ k ∈ I, ∫ x in latticeCube e δ k, ‖(⇑u - A u) x‖ ^ p.toReal ∂μ =
        ∑ k ∈ I, ∫ x in latticeCube e δ k, ‖u x - avg u k‖ ^ p.toReal ∂μ :=
      Finset.sum_congr rfl fun k hk ↦ setIntegral_congr_fun (measurableSet_latticeCube e δ k)
        fun x hx ↦ by simp [hA_eq_on u hk hx]
    rw [hcongr]
    exact sum_setIntegral_sub_avg_rpow_lt hd e hδ hη hp I u hequ
  have hmid_lt : (eLpNorm (U.indicator (A f - A g)) p μ).toReal < η := by
    set Ncard : ℝ := (I.card : ℝ) + 1
    set δ_avg : ℝ := η / (Ncard * μ.real Q) ^ p.toReal⁻¹
    refine (Real.rpow_lt_rpow_iff ENNReal.toReal_nonneg hη.le hr0).mp ?_
    rw [heLpNorm_U_rpow ((hA_mem f).sub (hA_mem g))]
    have hpow_eq : ∑ k ∈ I, ∫ x in latticeCube e δ k, ‖(A f - A g) x‖ ^ p.toReal ∂μ =
        ∑ k ∈ I, μ.real Q * ‖avg f k - avg g k‖ ^ p.toReal :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hcongr : ∫ x in latticeCube e δ k, ‖(A f - A g) x‖ ^ p.toReal ∂μ =
            ∫ _ in latticeCube e δ k, ‖avg f k - avg g k‖ ^ p.toReal ∂μ :=
          setIntegral_congr_fun (measurableSet_latticeCube e δ k) fun x hx ↦ by
            simp [hA_eq_on f hk hx, hA_eq_on g hk hx]
        rw [hcongr, setIntegral_const, smul_eq_mul, measureReal_def, measure_latticeCube,
          ← measureReal_def]
    rw [hpow_eq]
    have hsum_le : ∑ k ∈ I, μ.real Q * ‖avg f k - avg g k‖ ^ p.toReal ≤
        (I.card : ℝ) * (μ.real Q * δ_avg ^ p.toReal) := by
      calc ∑ k ∈ I, μ.real Q * ‖avg f k - avg g k‖ ^ p.toReal
          ≤ ∑ _k ∈ I, (μ.real Q * δ_avg ^ p.toReal) :=
            Finset.sum_le_sum fun k hk ↦ by gcongr; exact (havg ⟨k, hk⟩).le
        _ = (I.card : ℝ) * (μ.real Q * δ_avg ^ p.toReal) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlt_card : (I.card : ℝ) * (μ.real Q * δ_avg ^ p.toReal) <
        Ncard * (μ.real Q * δ_avg ^ p.toReal) :=
      mul_lt_mul_of_pos_right (by dsimp only [Ncard]; linarith) (by positivity)
    have heq_η : Ncard * (μ.real Q * δ_avg ^ p.toReal) = η ^ p.toReal := by
      dsimp only [δ_avg]
      rw [Real.div_rpow hη.le (by positivity), Real.rpow_inv_rpow (by positivity) hr0.ne']
      field_simp [hQ_real_pos.ne', (by positivity : (0 : ℝ) < Ncard).ne']
    linarith
  have hsplit : (⇑(f - g) : E → B) =ᵐ[μ]
      Uᶜ.indicator ⇑f - Uᶜ.indicator ⇑g +
        (U.indicator (⇑f - A f) + (U.indicator (A f - A g) - U.indicator (⇑g - A g))) := by
    filter_upwards [Lp.coeFn_sub f g] with x hx
    rw [hx, Pi.sub_apply]; by_cases hxU : x ∈ U <;> simp [hxU]
  have hle_enn : eLpNorm (⇑(f - g)) p μ ≤
      eLpNorm (Uᶜ.indicator ⇑f) p μ + eLpNorm (Uᶜ.indicator ⇑g) p μ +
        (eLpNorm (U.indicator (⇑f - A f)) p μ +
          (eLpNorm (U.indicator (A f - A g)) p μ + eLpNorm (U.indicator (⇑g - A g)) p μ)) := by
    rw [eLpNorm_congr_ae hsplit]
    exact (eLpNorm_add_le hp1).trans (add_le_add (eLpNorm_sub_le hp1)
      ((eLpNorm_add_le hp1).trans (add_le_add le_rfl (eLpNorm_sub_le hp1))))
  have hfin1 : eLpNorm (Uᶜ.indicator ⇑f) p μ ≠ ∞ :=
    ((Lp.memLp f).indicator hU_meas.compl.nullMeasurableSet).eLpNorm_ne_top
  have hfin2 : eLpNorm (Uᶜ.indicator ⇑g) p μ ≠ ∞ :=
    ((Lp.memLp g).indicator hU_meas.compl.nullMeasurableSet).eLpNorm_ne_top
  have hfin3 : eLpNorm (U.indicator (⇑f - A f)) p μ ≠ ∞ :=
    (((Lp.memLp f).sub (hA_mem f)).indicator hU_meas.nullMeasurableSet).eLpNorm_ne_top
  have hfin4 : eLpNorm (U.indicator (A f - A g)) p μ ≠ ∞ :=
    (((hA_mem f).sub (hA_mem g)).indicator hU_meas.nullMeasurableSet).eLpNorm_ne_top
  have hfin5 : eLpNorm (U.indicator (⇑g - A g)) p μ ≠ ∞ :=
    (((Lp.memLp g).sub (hA_mem g)).indicator hU_meas.nullMeasurableSet).eLpNorm_ne_top
  have hle_real : ‖f - g‖ ≤
      (eLpNorm (Uᶜ.indicator ⇑f) p μ).toReal + (eLpNorm (Uᶜ.indicator ⇑g) p μ).toReal +
        ((eLpNorm (U.indicator (⇑f - A f)) p μ).toReal +
          ((eLpNorm (U.indicator (A f - A g)) p μ).toReal +
            (eLpNorm (U.indicator (⇑g - A g)) p μ).toReal)) := by
    rw [Lp.norm_def]
    simpa only [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_add hfin4 hfin5,
      ENNReal.toReal_add hfin3 (ENNReal.add_ne_top.mpr ⟨hfin4, hfin5⟩),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
        (ENNReal.add_ne_top.mpr ⟨hfin3, ENNReal.add_ne_top.mpr ⟨hfin4, hfin5⟩⟩)] using
      ENNReal.toReal_mono (by finiteness) hle_enn
  linarith [htail_lt f hRf, htail_lt g hRg, happrox_lt f heqf, happrox_lt g heqg]

/-- **Kolmogorov–Riesz–Aubin–Simon Theorem**: for any finite-dimensional real normed space `E`
with an additive Haar measure `μ`, any real Banach space `B`, and `1 ≤ p < ∞`, a subset
`F ⊆ Lp B p μ` is totally bounded if and only if it is `Lᵖ`-equivanishing, `Lᵖ`-equicontinuous,
and totally bounded in the mean. -/
theorem totallyBounded_Lp_iff [CompleteSpace B] (hp : p ≠ ∞) (F : Set (Lp B p μ)) :
    TotallyBounded F ↔
      IsLpEquivanishing F ∧ IsLpEquicontinuous F ∧ IsTotallyBoundedInMean F := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine ⟨fun hF ↦ ⟨hF.isLpEquivanishing hp, hF.isLpEquicontinuous hp, hF.isTotallyBoundedInMean⟩,
    fun ⟨hev, hec, htbm⟩ ↦ ?_⟩
  set d : ℕ := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ E).equivFunL
  refine Metric.totallyBounded_of_approx fun ε hε ↦ ?_
  set K : ℝ := 3 + 2 * (2 : ℝ) ^ ((d : ℝ) / p.toReal)
  have hK : 0 < K := by positivity
  set η : ℝ := ε / K
  have hη : 0 < η := by positivity
  obtain ⟨R₀, hR₀⟩ := (isLpEquivanishing_iff_exists_single hp F).mp hev (η ^ p.toReal)
    (by positivity)
  set R : ℝ := max R₀ 0
  have hR : ∀ f ∈ F, ∫ x in {x : E | R < ‖x‖}, ‖f x‖ ^ p.toReal ∂μ < η ^ p.toReal := fun f hf ↦
    lt_of_le_of_lt (setIntegral_norm_rpow_mono hp f fun _ (hx : R < ‖_‖) ↦
      lt_of_le_of_lt (le_max_left _ _) hx) (hR₀ f hf)
  obtain ⟨ρ, hρ, hρF⟩ :=
    (isLpEquicontinuous_iff_integral hp F).mp hec (η ^ p.toReal) (by positivity)
  set δ : ℝ := ρ / (4 * (‖(e.symm : (Fin d → ℝ) →L[ℝ] E)‖ + 1))
  have hδ : 0 < δ := by positivity
  have hQ2_ball : ∀ h ∈ coordCube e (2 * δ), ‖h‖ < ρ := fun h hh ↦ by
    have heh : ‖e h‖ ≤ 2 * δ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨(hh i (mem_univ i)).1, (hh i (mem_univ i)).2.le⟩
    calc ‖h‖ = ‖e.symm (e h)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖(e.symm : (Fin d → ℝ) →L[ℝ] E)‖ * ‖e h‖ := e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ (‖(e.symm : (Fin d → ℝ) →L[ℝ] E)‖ + 1) * (2 * δ) :=
          mul_le_mul (by linarith) heh (norm_nonneg _) (by positivity)
      _ = ρ / 2 := by
          dsimp only [δ]
          have hpos : (0 : ℝ) < ‖(e.symm : (Fin d → ℝ) →L[ℝ] E)‖ + 1 := by positivity
          field_simp [hpos.ne']; ring
      _ < ρ := half_lt_self hρ
  obtain ⟨I, hIcov⟩ := closedBall_subset_biUnion_latticeCube e hδ R
  set Q := coordCube e δ
  have hQ_real_pos : 0 < μ.real Q :=
    ENNReal.toReal_pos (coordCube_measure_pos e hδ).ne' (coordCube_measure_lt_top e hδ).ne
  let Φ : Lp B p μ → ULift (I → B) := fun f ↦
    ULift.up fun k : I ↦ (μ.real Q)⁻¹ • ∫ y in latticeCube e δ k.val, f y ∂μ
  have hΦ_tb : TotallyBounded (Φ '' F) := by
    have hup : UniformContinuous (ULift.up : (I → B) → ULift (I → B)) :=
      Isometry.uniformContinuous fun _ _ ↦ rfl
    simpa only [Φ, Set.image_image] using (totallyBounded_cubeAverage e hδ I htbm).image hup
  set δ_avg : ℝ := η / (((I.card : ℝ) + 1) * μ.real Q) ^ p.toReal⁻¹
  refine ⟨ULift (I → B), inferInstance, Φ, δ_avg, by positivity, hΦ_tb, fun f hf g hg hfg ↦ ?_⟩
  rw [dist_eq_norm]
  have havg : ∀ k : I,
      ‖(μ.real Q)⁻¹ • ∫ y in latticeCube e δ k.val, f y ∂μ -
        (μ.real Q)⁻¹ • ∫ y in latticeCube e δ k.val, g y ∂μ‖ < δ_avg := fun k ↦ by
    simpa only [dist_eq_norm] using
      (dist_pi_lt_iff (by positivity : 0 < δ_avg)).mp
        (show dist (Φ f).down (Φ g).down < δ_avg from hfg) k
  have hlt := norm_sub_lt_of_cube_approx rfl e hδ hη hp I hIcov f g (hR f hf) (hR g hg)
    (fun h hh ↦ hρF h (hQ2_ball h hh) f hf) (fun h hh ↦ hρF h (hQ2_ball h hh) g hg) havg
  rwa [show K * η = ε from mul_div_cancel₀ ε hK.ne'] at hlt

/-! ### Uniform `Lᵖ`-integrability from boundedness, equivanishing, and equicontinuity -/

/-- A bounded, `Lᵖ`-equivanishing, and `Lᵖ`-equicontinuous subset of `Lp B p μ` (`1 ≤ p < ∞`)
on a finite-dimensional real normed space `E` with additive Haar measure `μ` is uniformly
`Lᵖ`-integrable. -/
theorem IsUniformlyLpIntegrable.of_isBounded_of_equivanishing_of_equicontinuous
    (hp : p ≠ ∞) {F : Set (Lp B p μ)} (hbdd : Bornology.IsBounded F)
    (hev : IsLpEquivanishing F) (hec : IsLpEquicontinuous F) :
    IsUniformlyLpIntegrable F := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let normLp : Lp B p μ → Lp ℝ p μ := fun f ↦ (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)
  set G : Set (Lp ℝ p μ) := normLp '' F
  have hnorm_ae (f : Lp B p μ) : ∀ᵐ x ∂μ, (normLp f) x = ‖f x‖ := (Lp.memLp f).norm.coeFn_toLp
  have hnorm_eq (f : Lp B p μ) : ‖normLp f‖ = ‖f‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f), ← Lp.norm_def]
  have hG_ev : IsLpEquivanishing G := fun ε hε ↦ by
    obtain ⟨R, hR⟩ := hev ε hε
    refine ⟨R, fun r hr g ⟨f, hf, hfg⟩ ↦ ?_⟩
    rw [← hfg, integral_congr_ae ((ae_restrict_of_ae (hnorm_ae f)).mono fun x hx ↦ by
      rw [hx, Real.norm_of_nonneg (norm_nonneg _)])]
    exact hR r hr f hf
  have hG_ec : IsLpEquicontinuous G := (isLpEquicontinuous_iff_integral hp G).mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, hδF⟩ := (isLpEquicontinuous_iff_integral hp F).mp hec ε hε
    refine ⟨δ, hδ, fun h hh g ⟨f, hf, hfg⟩ ↦ ?_⟩
    rw [← hfg]
    refine lt_of_le_of_lt (integral_mono_ae
      ((((Lp.memLp (normLp f)).comp_measurePreserving (measurePreserving_add_right μ h)).sub
        (Lp.memLp (normLp f))).integrable_norm_rpow hp0 hp)
      ((((Lp.memLp f).comp_measurePreserving (measurePreserving_add_right μ h)).sub
        (Lp.memLp f)).integrable_norm_rpow hp0 hp) ?_) (hδF h hh f hf)
    filter_upwards [hnorm_ae f,
      (measurePreserving_add_right μ h).quasiMeasurePreserving.ae_eq_comp (hnorm_ae f)]
      with x hx1 hx2
    simp only [Function.comp_apply, Pi.sub_apply] at hx2 ⊢; rw [hx1, hx2]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (by simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le (f (x + h)) (f x)) hr0.le
  have hG_tbm : IsTotallyBoundedInMean G := fun s hs _ ↦ by
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Lp B p μ)).mp hbdd
    set C : ℝ := ((μ.restrict s) Set.univ ^ (1 - 1 / p.toReal)).toReal * max M 0
    refine (isCompact_closedBall (0 : ℝ) C).totallyBounded.subset ?_
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (norm_setIntegral_le_mul_norm hs (normLp f)).trans <| by
      rw [hnorm_eq f]
      exact mul_le_mul_of_nonneg_left
        ((mem_closedBall_zero_iff.mp (hM hf)).trans (le_max_left M 0)) ENNReal.toReal_nonneg
  have hG_ui : IsUniformlyLpIntegrable G :=
    ((totallyBounded_Lp_iff hp G).mpr ⟨hG_ev, hG_ec, hG_tbm⟩).isUniformlyLpIntegrable hp
  intro ε hε
  obtain ⟨r, hr⟩ := hG_ui ε hε
  refine ⟨r, fun f hf ↦ ?_⟩
  have hset_ae : ({x : E | r < ‖f x‖} : Set E) =ᵐ[μ] {x : E | r < ‖(normLp f) x‖} := by
    filter_upwards [hnorm_ae f] with x hx; simp [hx]
  have hcongr : ∫ x in {x : E | r < ‖f x‖}, ‖f x‖ ^ p.toReal ∂μ =
      ∫ x in {x : E | r < ‖(normLp f) x‖}, ‖(normLp f) x‖ ^ p.toReal ∂μ := by
    rw [setIntegral_congr_set hset_ae]
    refine integral_congr_ae ((ae_restrict_of_ae (hnorm_ae f)).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Real.norm_of_nonneg (norm_nonneg _)]
  rw [hcongr]
  exact hr (normLp f) ⟨f, hf, rfl⟩

end KolmogorovRiesz

/-! ### Sharpness witness: escaping indicators in `L²(ℝ; ℝ)` -/

section SharpnessWitness

/-- The sequence of unit-interval indicator functions `1_{(n, n + 1)}` in `L²(ℝ; ℝ)`. -/
def escapingIndicators : Set (Lp ℝ 2 (volume : Measure ℝ)) :=
  Set.range fun n : ℕ ↦
    indicatorConstLp 2 (measurableSet_Ioo (a := (n : ℝ)) (b := (n : ℝ) + 1))
      (by simp [Real.volume_Ioo]) (1 : ℝ)

/-- The escaping indicator family `1_{(n, n + 1)}` in `L²(ℝ; ℝ)` is not `L²`-equivanishing. -/
theorem not_isLpEquivanishing_escapingIndicators :
    ¬ IsLpEquivanishing escapingIndicators := by
  intro hev
  obtain ⟨R, hR⟩ := hev (1 / 2) (by positivity)
  set n : ℕ := Nat.ceil (max R 0) + 1
  have hRn : R < (n : ℝ) := by
    dsimp only [n]; push_cast; linarith [Nat.le_ceil (max R 0), le_max_left R 0]
  set f : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (measurableSet_Ioo (a := (n : ℝ)) (b := (n : ℝ) + 1))
      (by simp [Real.volume_Ioo]) (1 : ℝ)
  have hlt := hR R le_rfl f ⟨n, rfl⟩
  have hsub : Set.Ioo (n : ℝ) ((n : ℝ) + 1) ⊆ {x : ℝ | R < ‖x‖} := fun x hx ↦ by
    rw [mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (lt_of_le_of_lt (Nat.cast_nonneg n) hx.1)]
    exact lt_trans hRn hx.1
  have h1 : (1 : ℝ) = ∫ x in Set.Ioo (n : ℝ) ((n : ℝ) + 1), ‖f x‖ ^ (2 : ℝ≥0∞).toReal ∂volume := by
    have hcongr : ∫ x in Set.Ioo (n : ℝ) ((n : ℝ) + 1), ‖f x‖ ^ (2 : ℝ≥0∞).toReal ∂volume =
        ∫ _ in Set.Ioo (n : ℝ) ((n : ℝ) + 1), (1 : ℝ) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2)
        (hs := measurableSet_Ioo (a := (n : ℝ)) (b := (n : ℝ) + 1))
        (hμs := by simp [Real.volume_Ioo]) (c := (1 : ℝ))),
        ae_restrict_mem measurableSet_Ioo] with x hfx hxI
      rw [hfx, Set.indicator_of_mem hxI]; simp
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo]; simp
  have hge : (1 : ℝ) ≤ ∫ x in {x : ℝ | R < ‖x‖}, ‖f x‖ ^ (2 : ℝ≥0∞).toReal ∂volume :=
    h1.le.trans (setIntegral_norm_rpow_mono (by norm_num) f hsub)
  linarith

/-- The escaping indicator family `1_{(n, n + 1)}` in `L²(ℝ; ℝ)` is not totally bounded. -/
theorem not_totallyBounded_escapingIndicators : ¬ TotallyBounded escapingIndicators :=
  fun htb ↦ not_isLpEquivanishing_escapingIndicators (htb.isLpEquivanishing (by norm_num))

end SharpnessWitness

end MeasureTheory
