module

public import PaperLib.Analysis.TimeScales.RdContinuous

/-!
# Signed Delta Integrals and Fundamental Theorems of Dynamic Calculus

Foundational development of oriented $\Delta$-integrals and dynamic $\Delta$-calculus on an
arbitrary time scale `𝕋 : TimeScale`:

1. **Signed $\Delta$-integral & continuity**: `TimeScale.signedDeltaIntegral`, interval
   additivity `signedDeltaIntegral_add` / `IsRdContinuous.signedDeltaIntegral_add`, linearity,
   norm bounds, and continuity within `𝕋` (`IsRdContinuous.continuousWithinAt_signedDeltaIntegral`).
2. **Order & product rules**: `TimeScale.deltaIntegral_nonneg`, `TimeScale.deltaIntegral_mono`,
   `TimeScale.deltaMeasure_singleton_of_isRightScattered`, `TimeScale.hasDeltaDerivAt_mul`,
   linearity rules, and `HasDeltaDerivAt.sigma_eq_add_mu_mul`.
3. **Time-scale monotonicity & Fundamental Theorems**: `TimeScale.HasDeltaDerivAt.nonneg_of_Ico`,
   `TimeScale.HasDeltaDerivAt.eq_const_of_Ico`, first fundamental theorems
   `TimeScale.hasDerivWithinAt_signedDeltaIntegral_of_continuousWithinAt` and
   `TimeScale.hasDeltaDerivAt_signedDeltaIntegral_of_exists_gt`, and the second fundamental theorem
   `TimeScale.deltaIntegral_eq_sub_of_hasDeltaDerivAt`.

## References

* Abdul Awal Hadi Ahmed, Bipan Hazarika, *On Abstract Nonlinear Integro-Dynamic Equations in
  Time Scale*, arXiv:2404.11616 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace TimeScale

/-! ### 1. Signed Delta Integrals and Continuity -/

section SignedIntegral

/-- The oriented $\Delta$-integral $\int_a^b f(t)\,\Delta t$ taking values in a normed space `Y`,
given by $\int_{[a, b)_\mathbb{T}} f\,d\mu_\Delta$ if `a ≤ b` and
$-\int_{[b, a)_\mathbb{T}} f\,d\mu_\Delta$ if `b < a`. -/
@[expose] noncomputable def signedDeltaIntegral (𝕋 : TimeScale) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (a b : ℝ) (f : ℝ → Y) : Y :=
  if a ≤ b then ∫ t in 𝕋.Ico a b, f t ∂𝕋.deltaMeasure else
    -(∫ t in 𝕋.Ico b a, f t ∂𝕋.deltaMeasure)

theorem signedDeltaIntegral_def (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (a b : ℝ) (f : ℝ → Y) :
    𝕋.signedDeltaIntegral a b f =
      if a ≤ b then ∫ t in 𝕋.Ico a b, f t ∂𝕋.deltaMeasure else
        -(∫ t in 𝕋.Ico b a, f t ∂𝕋.deltaMeasure) :=
  rfl

theorem signedDeltaIntegral_of_le {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {a b : ℝ} (hab : a ≤ b) (f : ℝ → Y) :
    𝕋.signedDeltaIntegral a b f = ∫ t in 𝕋.Ico a b, f t ∂𝕋.deltaMeasure := by
  simp [signedDeltaIntegral_def, hab]

theorem signedDeltaIntegral_of_lt {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {a b : ℝ} (hba : b < a) (f : ℝ → Y) :
    𝕋.signedDeltaIntegral a b f = -(∫ t in 𝕋.Ico b a, f t ∂𝕋.deltaMeasure) := by
  simp [signedDeltaIntegral_def, not_le_of_gt hba]

@[simp]
theorem signedDeltaIntegral_self (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (a : ℝ) (f : ℝ → Y) : 𝕋.signedDeltaIntegral a a f = 0 := by
  have hemp : 𝕋.Ico a a = ∅ := by
    ext t
    simp only [mem_Ico, mem_empty_iff_false, iff_false]
    rintro ⟨hat, hta, -⟩
    exact not_lt_of_ge hat hta
  simp [signedDeltaIntegral_def, hemp]

theorem signedDeltaIntegral_swap (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (a b : ℝ) (f : ℝ → Y) :
    𝕋.signedDeltaIntegral b a f = -𝕋.signedDeltaIntegral a b f := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [signedDeltaIntegral_of_le hab.le, signedDeltaIntegral_of_lt hab]
  · simp
  · rw [signedDeltaIntegral_of_lt hba, signedDeltaIntegral_of_le hba.le, neg_neg]

theorem signedDeltaIntegral_add {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {a b c : ℝ} (f : ℝ → Y)
    (h1 : IntegrableOn f (𝕋.Ico (min a (min b c)) (max a (max b c))) 𝕋.deltaMeasure) :
    𝕋.signedDeltaIntegral a b f + 𝕋.signedDeltaIntegral b c f =
      𝕋.signedDeltaIntegral a c f := by
  have hint : ∀ x y : ℝ, min a (min b c) ≤ x → y ≤ max a (max b c) →
      IntegrableOn f (𝕋.Ico x y) 𝕋.deltaMeasure := fun x y hx hy ↦
    h1.mono_set fun t ht ↦ mem_Ico.mpr
      ⟨hx.trans (mem_Ico.mp ht).1, (mem_Ico.mp ht).2.1.trans_le hy, (mem_Ico.mp ht).2.2⟩
  have hle : ∀ {x y z : ℝ}, x ≤ y → y ≤ z → min a (min b c) ≤ x → z ≤ max a (max b c) →
      𝕋.signedDeltaIntegral x y f + 𝕋.signedDeltaIntegral y z f =
        𝕋.signedDeltaIntegral x z f := fun hxy hyz hx hz ↦ by
    rw [signedDeltaIntegral_of_le hxy, signedDeltaIntegral_of_le hyz,
      signedDeltaIntegral_of_le (hxy.trans hyz),
      setIntegral_deltaMeasure_Ico_add hxy hyz
        (hint _ _ hx (hyz.trans hz)) (hint _ _ (hx.trans hxy) hz)]
  have hx1 : min a (min b c) ≤ a := min_le_left _ _
  have hx2 : min a (min b c) ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hx3 : min a (min b c) ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  have hz1 : a ≤ max a (max b c) := le_max_left _ _
  have hz2 : b ≤ max a (max b c) := (le_max_left _ _).trans (le_max_right _ _)
  have hz3 : c ≤ max a (max b c) := (le_max_right _ _).trans (le_max_right _ _)
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb <;>
    rcases le_total a c with hac | hca
  · exact hle hab hbc hx1 hz3
  · exact hle hab hbc hx1 hz3
  · have h := hle hac hcb hx1 hz2
    rw [← h, signedDeltaIntegral_swap 𝕋 c b, add_assoc, add_neg_cancel, add_zero]
  · have h := hle hca hab hx3 hz2
    rw [eq_sub_of_add_eq' h, signedDeltaIntegral_swap 𝕋 b c, signedDeltaIntegral_swap 𝕋 a c]
    abel
  · have h := hle hba hac hx2 hz3
    rw [signedDeltaIntegral_swap 𝕋 b a, ← h]
    abel
  · have h := hle hbc hca hx2 hz1
    rw [signedDeltaIntegral_swap 𝕋 b a, signedDeltaIntegral_swap 𝕋 c a, ← h]
    abel
  · have h := hle hcb hba hx3 hz1
    rw [signedDeltaIntegral_swap 𝕋 b a, signedDeltaIntegral_swap 𝕋 c b,
      signedDeltaIntegral_swap 𝕋 c a, ← h]
    abel
  · have h := hle hcb hba hx3 hz1
    rw [signedDeltaIntegral_swap 𝕋 b a, signedDeltaIntegral_swap 𝕋 c b,
      signedDeltaIntegral_swap 𝕋 c a, ← h]
    abel

theorem IsRdContinuous.signedDeltaIntegral_add {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f) {a b c : ℝ}
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hc : c ∈ 𝕋) :
    𝕋.signedDeltaIntegral a b f + 𝕋.signedDeltaIntegral b c f =
      𝕋.signedDeltaIntegral a c f := by
  have hmin : min a (min b c) ∈ 𝕋 := by simp only [min_def]; split_ifs <;> assumption
  have hmax : max a (max b c) ∈ 𝕋 := by simp only [max_def]; split_ifs <;> assumption
  exact TimeScale.signedDeltaIntegral_add f (hf.integrableOn_deltaMeasure_Ico hmin hmax)

theorem signedDeltaIntegral_neg {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (a b : ℝ) (f : ℝ → Y) :
    𝕋.signedDeltaIntegral a b (fun t ↦ -f t) = -𝕋.signedDeltaIntegral a b f := by
  by_cases hab : a ≤ b
  · simp [signedDeltaIntegral_of_le hab, integral_neg]
  · simp [signedDeltaIntegral_of_lt (lt_of_not_ge hab), integral_neg]

theorem signedDeltaIntegral_sub {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {a b : ℝ} {f g : ℝ → Y}
    (hf : IntegrableOn f (𝕋.Ico (min a b) (max a b)) 𝕋.deltaMeasure)
    (hg : IntegrableOn g (𝕋.Ico (min a b) (max a b)) 𝕋.deltaMeasure) :
    𝕋.signedDeltaIntegral a b (fun t ↦ f t - g t) =
      𝕋.signedDeltaIntegral a b f - 𝕋.signedDeltaIntegral a b g := by
  by_cases hab : a ≤ b
  · rw [min_eq_left hab, max_eq_right hab] at hf hg
    simp only [signedDeltaIntegral_of_le hab, integral_sub hf hg]
  · have hba : b < a := lt_of_not_ge hab
    rw [min_eq_right hba.le, max_eq_left hba.le] at hf hg
    simp only [signedDeltaIntegral_of_lt hba, integral_sub hf hg]
    abel

theorem signedDeltaIntegral_const (𝕋 : TimeScale) {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (c : ℝ) :
    𝕋.signedDeltaIntegral a b (fun _ ↦ c) = c * (b - a) := by
  by_cases hab : a ≤ b
  · rw [signedDeltaIntegral_of_le hab]
    exact deltaIntegral_const ha hb hab c
  · have hba : b < a := lt_of_not_ge hab
    rw [signedDeltaIntegral_of_lt hba, ← deltaIntegral_def, deltaIntegral_const hb ha hba.le c]
    ring

theorem signedDeltaIntegral_const_smul (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (c : Y) :
    𝕋.signedDeltaIntegral a b (fun _ ↦ c) = (b - a) • c := by
  by_cases hab : a ≤ b
  · rw [signedDeltaIntegral_of_le hab, setIntegral_const, Measure.real_def,
      deltaMeasure_Ico_eq ha hb, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  · have hba : b < a := lt_of_not_ge hab
    rw [signedDeltaIntegral_of_lt hba, setIntegral_const, Measure.real_def,
      deltaMeasure_Ico_eq hb ha, ENNReal.toReal_ofReal (sub_nonneg.mpr hba.le), ← neg_smul,
      neg_sub]

theorem norm_signedDeltaIntegral_le {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : ℝ → Y} {a b C : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    (hC : ∀ t ∈ 𝕋.Ico (min a b) (max a b), ‖f t‖ ≤ C) :
    ‖𝕋.signedDeltaIntegral a b f‖ ≤ C * |b - a| := by
  by_cases hab : a ≤ b
  · rw [min_eq_left hab, max_eq_right hab] at hC
    rw [signedDeltaIntegral_of_le hab, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact norm_integral_deltaMeasure_Ico_le_of_le ha hb hab hC
  · have hba : b < a := lt_of_not_ge hab
    rw [min_eq_right hba.le, max_eq_left hba.le] at hC
    rw [signedDeltaIntegral_of_lt hba, norm_neg, abs_of_neg (sub_neg.mpr hba), neg_sub]
    exact norm_integral_deltaMeasure_Ico_le_of_le hb ha hba.le hC

/-- For any `rd`-continuous function `f`, the indefinite signed $\Delta$-integral is continuous
within `𝕋` at every point of `𝕋`. -/
theorem IsRdContinuous.continuousWithinAt_signedDeltaIntegral {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f)
    {a t : ℝ} (ha : a ∈ 𝕋) (ht : t ∈ 𝕋) :
    ContinuousWithinAt (fun s ↦ 𝕋.signedDeltaIntegral a s f) (𝕋 : Set ℝ) t := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨lo, hlo, hlole⟩ : ∃ lo ∈ 𝕋, lo ≤ t ∧ (lo < t ∨ ∀ s ∈ 𝕋, t ≤ s) := by
    by_cases hex : ∃ s ∈ 𝕋, s < t
    · obtain ⟨s, hs, hst⟩ := hex
      exact ⟨s, hs, hst.le, Or.inl hst⟩
    · exact ⟨t, ht, le_rfl, Or.inr fun s hs ↦ not_lt.mp fun hst ↦ hex ⟨s, hs, hst⟩⟩
  obtain ⟨hi, hhi, hlehi⟩ : ∃ hi ∈ 𝕋, t ≤ hi ∧ (t < hi ∨ ∀ s ∈ 𝕋, s ≤ t) := by
    by_cases hex : ∃ s ∈ 𝕋, t < s
    · obtain ⟨s, hs, hts⟩ := hex
      exact ⟨s, hs, hts.le, Or.inl hts⟩
    · exact ⟨t, ht, le_rfl, Or.inr fun s hs ↦ not_lt.mp fun hts ↦ hex ⟨s, hs, hts⟩⟩
  obtain ⟨C, hC⟩ := hf.exists_bound_on_Icc hlo hhi
  let K := max C 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δl : ℝ := if h : lo < t then t - lo else 1
  let δr : ℝ := if h : t < hi then hi - t else 1
  have hδl : 0 < δl := by dsimp [δl]; split_ifs with h <;> linarith
  have hδr : 0 < δr := by dsimp [δr]; split_ifs with h <;> linarith
  refine ⟨min (min δl δr) (ε / K), lt_min (lt_min hδl hδr) (div_pos hε hK), fun s hs hst ↦ ?_⟩
  rw [Real.dist_eq] at hst
  have hs_lo : lo ≤ s := by
    rcases hlole.2 with hlt | hmin
    · have h1 : t - s ≤ |s - t| := by rw [abs_sub_comm]; exact le_abs_self _
      have h2 : |s - t| < t - lo := by
        simpa [δl, hlt] using lt_of_lt_of_le hst ((min_le_left _ _).trans (min_le_left _ _))
      linarith
    · exact hlole.1.trans (hmin s hs)
  have hs_hi : s ≤ hi := by
    rcases hlehi.2 with hlt | hmax
    · have h1 : s - t ≤ |s - t| := le_abs_self _
      have h2 : |s - t| < hi - t := by
        simpa [δr, hlt] using lt_of_lt_of_le hst ((min_le_left _ _).trans (min_le_right _ _))
      linarith
    · exact (hmax s hs).trans hlehi.1
  rw [dist_eq_norm, show 𝕋.signedDeltaIntegral a s f - 𝕋.signedDeltaIntegral a t f =
      𝕋.signedDeltaIntegral t s f from by
    rw [sub_eq_iff_eq_add, add_comm, hf.signedDeltaIntegral_add ha ht hs]]
  have hbound : ∀ u ∈ 𝕋.Ico (min t s) (max t s), ‖f u‖ ≤ K := fun u hu ↦
    (hC u (mem_Icc.mpr ⟨(le_min hlole.1 hs_lo).trans (mem_Ico.mp hu).1,
      (mem_Ico.mp hu).2.1.le.trans (max_le hlehi.1 hs_hi), (mem_Ico.mp hu).2.2⟩)).trans
      (le_max_left _ _)
  calc ‖𝕋.signedDeltaIntegral t s f‖ ≤ K * |s - t| := norm_signedDeltaIntegral_le ht hs hbound
    _ < K * (ε / K) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hst (min_le_right _ _)) hK
    _ = ε := mul_div_cancel₀ _ hK.ne'

theorem IsRdContinuous.congr_carrier {𝕋 : TimeScale} {Y : Type*} [TopologicalSpace Y]
    {f g : ℝ → Y} (hf : 𝕋.IsRdContinuous f) (hfg : ∀ t ∈ 𝕋, f t = g t) :
    𝕋.IsRdContinuous g := by
  refine ⟨fun t ht ↦ (hf.1 t ht).congr (fun s hs ↦ (hfg s hs).symm) (hfg t ht.1).symm,
    fun t ht ↦ ?_⟩
  obtain ⟨l, hl⟩ := hf.2 t ht
  exact ⟨l, hl.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ hfg s hs.1)⟩

end SignedIntegral

/-! ### 2. Measure Atoms, Integral Monotonicity, and Dynamic Calculus Rules -/

section CalculusRules

/-- At any right-scattered point `t ∈ 𝕋`, the singleton `{t}` has $\Delta$-measure `𝕋.mu t`. -/
theorem deltaMeasure_singleton_of_isRightScattered {𝕋 : TimeScale} {t : ℝ}
    (ht : 𝕋.IsRightScattered t) :
    𝕋.deltaMeasure {t} = ENNReal.ofReal (𝕋.mu t) := by
  have hIco : 𝕋.Ico t (𝕋.sigma t) = {t} := by
    ext u
    simp only [mem_Ico, mem_singleton_iff]
    refine ⟨fun ⟨htu, hus, hu⟩ ↦ le_antisymm ?_ htu, ?_⟩
    · by_contra! hut
      exact 𝕋.notMem_of_lt_lt_sigma hut hus hu
    · rintro rfl
      exact ⟨le_rfl, ht.2, ht.1⟩
  rw [← hIco, deltaMeasure_Ico_eq ht.1 (sigma_mem ht.1), mu_def]

/-- Nonnegativity of `TimeScale.deltaIntegral` for pointwise nonnegative integrands on
`𝕋.Ico a b`. -/
theorem deltaIntegral_nonneg {𝕋 : TimeScale} {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ 𝕋.Ico a b, 0 ≤ f t) : 0 ≤ 𝕋.deltaIntegral a b f := by
  rw [deltaIntegral_def]
  exact setIntegral_nonneg (𝕋.measurableSet_Ico a b) hf

/-- Monotonicity of `TimeScale.deltaIntegral` on `𝕋.Ico a b`. -/
theorem deltaIntegral_mono {𝕋 : TimeScale} {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (𝕋.Ico a b) 𝕋.deltaMeasure)
    (hg : IntegrableOn g (𝕋.Ico a b) 𝕋.deltaMeasure)
    (hfg : ∀ t ∈ 𝕋.Ico a b, f t ≤ g t) :
    𝕋.deltaIntegral a b f ≤ 𝕋.deltaIntegral a b g := by
  rw [deltaIntegral_def, deltaIntegral_def]
  exact setIntegral_mono_on hf hg (𝕋.measurableSet_Ico a b) hfg

/-- Product rule for `HasDeltaDerivAt`: `(f * g)^Δ = f' * g^σ + f * g'` at `t`. -/
theorem hasDeltaDerivAt_mul {𝕋 : TimeScale} {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : 𝕋.HasDeltaDerivAt f f' t) (hg : 𝕋.HasDeltaDerivAt g g' t) :
    𝕋.HasDeltaDerivAt (fun s ↦ f s * g s) (f' * g (𝕋.sigma t) + f t * g') t := by
  refine ⟨hf.1, fun ε hε ↦ ?_⟩
  let M : ℝ := |g (𝕋.sigma t)| + |f t| + 1 + |g'|
  have hM : 0 < M := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := hf.2 (ε / (3 * M)) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := hg.2 (ε / (3 * M)) (by positivity)
  obtain ⟨δ₃, hδ₃, h3⟩ := Metric.continuousWithinAt_iff.mp hf.continuousWithinAt
    (min 1 (ε / (3 * M))) (lt_min zero_lt_one (by positivity))
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun s hs hdist ↦ ?_⟩
  have hfs_dist : |f s - f t| < min 1 (ε / (3 * M)) := by
    rw [← Real.dist_eq]
    exact h3 hs (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _)))
  have hfs_le : |f s| ≤ |f t| + 1 := by
    calc |f s| = |f t + (f s - f t)| := by rw [add_sub_cancel]
      _ ≤ |f t| + |f s - f t| := abs_add_le _ _
      _ ≤ |f t| + 1 := add_le_add le_rfl (hfs_dist.le.trans (min_le_left _ _))
  have hfst : |f s - f t| ≤ ε / (3 * M) := hfs_dist.le.trans (min_le_right _ _)
  have hf_err := h1 s hs (lt_of_lt_of_le hdist (min_le_left _ _))
  have hg_err := h2 s hs (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _)))
  have hid : f (𝕋.sigma t) * g (𝕋.sigma t) - f s * g s -
      (f' * g (𝕋.sigma t) + f t * g') * (𝕋.sigma t - s) =
      (f (𝕋.sigma t) - f s - f' * (𝕋.sigma t - s)) * g (𝕋.sigma t) +
        f s * (g (𝕋.sigma t) - g s - g' * (𝕋.sigma t - s)) +
        (f s - f t) * g' * (𝕋.sigma t - s) := by ring
  rw [hid]
  have t1 : |(f (𝕋.sigma t) - f s - f' * (𝕋.sigma t - s)) * g (𝕋.sigma t)| ≤
      (ε / 3) * |𝕋.sigma t - s| := by
    rw [abs_mul]
    calc |f (𝕋.sigma t) - f s - f' * (𝕋.sigma t - s)| * |g (𝕋.sigma t)|
        ≤ (ε / (3 * M) * |𝕋.sigma t - s|) * |g (𝕋.sigma t)| :=
          mul_le_mul_of_nonneg_right hf_err (abs_nonneg _)
      _ = (ε / 3) * (|g (𝕋.sigma t)| / M) * |𝕋.sigma t - s| := by field_simp [hM.ne']
      _ ≤ (ε / 3) * 1 * |𝕋.sigma t - s| := by
          gcongr
          rw [div_le_one hM]
          dsimp [M]; linarith [abs_nonneg (f t), abs_nonneg g']
      _ = (ε / 3) * |𝕋.sigma t - s| := by ring
  have t2 : |f s * (g (𝕋.sigma t) - g s - g' * (𝕋.sigma t - s))| ≤
      (ε / 3) * |𝕋.sigma t - s| := by
    rw [abs_mul]
    calc |f s| * |g (𝕋.sigma t) - g s - g' * (𝕋.sigma t - s)|
        ≤ (|f t| + 1) * (ε / (3 * M) * |𝕋.sigma t - s|) :=
          mul_le_mul hfs_le hg_err (abs_nonneg _) (by positivity)
      _ = (ε / 3) * ((|f t| + 1) / M) * |𝕋.sigma t - s| := by field_simp [hM.ne']
      _ ≤ (ε / 3) * 1 * |𝕋.sigma t - s| := by
          gcongr
          rw [div_le_one hM]
          dsimp [M]; linarith [abs_nonneg (g (𝕋.sigma t)), abs_nonneg g']
      _ = (ε / 3) * |𝕋.sigma t - s| := by ring
  have t3 : |(f s - f t) * g' * (𝕋.sigma t - s)| ≤ (ε / 3) * |𝕋.sigma t - s| := by
    rw [abs_mul, abs_mul]
    calc |f s - f t| * |g'| * |𝕋.sigma t - s|
        ≤ (ε / (3 * M)) * |g'| * |𝕋.sigma t - s| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfst (abs_nonneg _))
            (abs_nonneg _)
      _ = (ε / 3) * (|g'| / M) * |𝕋.sigma t - s| := by field_simp [hM.ne']
      _ ≤ (ε / 3) * 1 * |𝕋.sigma t - s| := by
          gcongr
          rw [div_le_one hM]
          dsimp [M]; linarith [abs_nonneg (g (𝕋.sigma t)), abs_nonneg (f t)]
      _ = (ε / 3) * |𝕋.sigma t - s| := by ring
  calc |((f (𝕋.sigma t) - f s - f' * (𝕋.sigma t - s)) * g (𝕋.sigma t) +
          f s * (g (𝕋.sigma t) - g s - g' * (𝕋.sigma t - s))) +
          (f s - f t) * g' * (𝕋.sigma t - s)|
      ≤ |(f (𝕋.sigma t) - f s - f' * (𝕋.sigma t - s)) * g (𝕋.sigma t) +
          f s * (g (𝕋.sigma t) - g s - g' * (𝕋.sigma t - s))| +
          |(f s - f t) * g' * (𝕋.sigma t - s)| := abs_add_le _ _
    _ ≤ (|(f (𝕋.sigma t) - f s - f' * (𝕋.sigma t - s)) * g (𝕋.sigma t)| +
          |f s * (g (𝕋.sigma t) - g s - g' * (𝕋.sigma t - s))|) +
          |(f s - f t) * g' * (𝕋.sigma t - s)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((ε / 3) * |𝕋.sigma t - s| + (ε / 3) * |𝕋.sigma t - s|) + (ε / 3) * |𝕋.sigma t - s| :=
        add_le_add (add_le_add t1 t2) t3
    _ = ε * |𝕋.sigma t - s| := by ring

theorem hasDeltaDerivAt_const (𝕋 : TimeScale) (c : ℝ) {t : ℝ} (ht : t ∈ 𝕋.kappaTop) :
    𝕋.HasDeltaDerivAt (fun _ ↦ c) 0 t :=
  ⟨ht, fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by simpa using mul_nonneg hε.le (abs_nonneg _)⟩⟩

theorem hasDeltaDerivAt_id (𝕋 : TimeScale) {t : ℝ} (ht : t ∈ 𝕋.kappaTop) :
    𝕋.HasDeltaDerivAt (fun s ↦ s) 1 t :=
  ⟨ht, fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by
    simpa [sub_sub_cancel] using mul_nonneg hε.le (abs_nonneg _)⟩⟩

theorem hasDeltaDerivAt_add {𝕋 : TimeScale} {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : 𝕋.HasDeltaDerivAt f f' t) (hg : 𝕋.HasDeltaDerivAt g g' t) :
    𝕋.HasDeltaDerivAt (fun s ↦ f s + g s) (f' + g') t := by
  refine ⟨hf.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := hf.2 (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := hg.2 (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist ↦ ?_⟩
  have hid : (f (𝕋.sigma t) + g (𝕋.sigma t)) - (f s + g s) - (f' + g') * (𝕋.sigma t - s) =
      (f (𝕋.sigma t) - f s - f' * (𝕋.sigma t - s)) +
        (g (𝕋.sigma t) - g s - g' * (𝕋.sigma t - s)) := by ring
  rw [hid]
  calc |(f (𝕋.sigma t) - f s - f' * (𝕋.sigma t - s)) +
          (g (𝕋.sigma t) - g s - g' * (𝕋.sigma t - s))|
      ≤ |f (𝕋.sigma t) - f s - f' * (𝕋.sigma t - s)| +
          |g (𝕋.sigma t) - g s - g' * (𝕋.sigma t - s)| := abs_add_le _ _
    _ ≤ (ε / 2) * |𝕋.sigma t - s| + (ε / 2) * |𝕋.sigma t - s| :=
        add_le_add (h1 s hs (lt_of_lt_of_le hdist (min_le_left _ _)))
          (h2 s hs (lt_of_lt_of_le hdist (min_le_right _ _)))
    _ = ε * |𝕋.sigma t - s| := by ring

theorem hasDeltaDerivAt_neg {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (hf : 𝕋.HasDeltaDerivAt f f' t) :
    𝕋.HasDeltaDerivAt (fun s ↦ -f s) (-f') t := by
  refine ⟨hf.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ := hf.2 ε hε
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  have hid : -f (𝕋.sigma t) - (-f s) - (-f') * (𝕋.sigma t - s) =
      -(f (𝕋.sigma t) - f s - f' * (𝕋.sigma t - s)) := by ring
  rw [hid, abs_neg]
  exact h s hs hdist

theorem hasDeltaDerivAt_sub {𝕋 : TimeScale} {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : 𝕋.HasDeltaDerivAt f f' t) (hg : 𝕋.HasDeltaDerivAt g g' t) :
    𝕋.HasDeltaDerivAt (fun s ↦ f s - g s) (f' - g') t := by
  simpa only [sub_eq_add_neg] using hasDeltaDerivAt_add hf (hasDeltaDerivAt_neg hg)

theorem hasDeltaDerivAt_const_mul {𝕋 : TimeScale} (c : ℝ) {f : ℝ → ℝ} {f' t : ℝ}
    (hf : 𝕋.HasDeltaDerivAt f f' t) :
    𝕋.HasDeltaDerivAt (fun s ↦ c * f s) (c * f') t := by
  simpa using hasDeltaDerivAt_mul (hasDeltaDerivAt_const 𝕋 c hf.1) hf

theorem HasDeltaDerivAt.sigma_eq_add_mu_mul {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (hf : 𝕋.HasDeltaDerivAt f f' t) :
    f (𝕋.sigma t) = f t + 𝕋.mu t * f' := by
  by_cases hrs : 𝕋.IsRightScattered t
  · have hdiv := ((hasDeltaDerivAt_iff_of_isRightScattered hrs).mp hf).2
    have hmul : f (𝕋.sigma t) - f t = f' * 𝕋.mu t := by
      rw [hdiv, div_mul_cancel₀ _ hrs.mu_pos.ne']
    linarith
  · have hsig : 𝕋.sigma t = t :=
      le_antisymm (not_lt.mp fun hlt ↦ hrs ⟨hf.1.1, hlt⟩) (𝕋.le_sigma t)
    have hmu : 𝕋.mu t = 0 := by rw [mu_def, hsig, sub_self]
    rw [hsig, hmu, zero_mul, add_zero]

end CalculusRules

/-! ### 3. Monotonicity and Fundamental Theorems of Dynamic Calculus -/

section FundamentalTheorems

/-- Time-scale monotonicity (induction principle): if `f` is continuous on `𝕋.Icc a b` (`a ≤ b`
in `𝕋`) and has nonnegative $\Delta$-derivative at every `t ∈ 𝕋.Ico a b`, then `f a ≤ f b`. -/
theorem HasDeltaDerivAt.nonneg_of_Ico {𝕋 : TimeScale} {f : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b)
    (hcont : ContinuousOn f (𝕋.Icc a b))
    (hderiv : ∀ t ∈ 𝕋.Ico a b, ∃ f' ≥ 0, 𝕋.HasDeltaDerivAt f f' t) :
    f a ≤ f b := by
  suffices h : ∀ ε > 0, -ε * (b - a) ≤ f b - f a by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have h1 := h (δ / (b - a + 1)) (by positivity)
    have h2 : δ / (b - a + 1) * (b - a) ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  intro ε hε
  let S : Set ℝ := {t ∈ 𝕋.Icc a b | -ε * (t - a) ≤ f t - f a}
  have haS : a ∈ S := ⟨mem_Icc.mpr ⟨le_rfl, hab, ha⟩, by simp⟩
  have hSbdd : BddAbove S := ⟨b, fun _ ht ↦ (mem_Icc.mp ht.1).2.1⟩
  have hSclosed : IsClosed S := by
    have hcont' : ContinuousOn (fun t ↦ (f t - f a) + ε * (t - a)) (𝕋.Icc a b) :=
      (hcont.sub continuousOn_const).add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hpre := hcont'.preimage_isClosed_of_isClosed (𝕋.isClosed_Icc a b)
      (isClosed_Ici : IsClosed (Set.Ici (0 : ℝ)))
    convert hpre using 1
    ext t
    simp only [S, mem_inter_iff, mem_preimage, mem_Ici, mem_ofPred_eq]
    constructor
    · rintro ⟨ht, hle⟩; exact ⟨ht, by linarith⟩
    · rintro ⟨ht, hle⟩; exact ⟨ht, by linarith⟩
  let c := sSup S
  have hcS : c ∈ S := hSclosed.csSup_mem ⟨a, haS⟩ hSbdd
  have hc_le_b : c ≤ b := (mem_Icc.mp hcS.1).2.1
  rcases eq_or_lt_of_le hc_le_b with hcb_eq | hcb
  · rw [← hcb_eq]; exact hcS.2
  · exfalso
    have hcIco : c ∈ 𝕋.Ico a b :=
      mem_Ico.mpr ⟨(mem_Icc.mp hcS.1).1, hcb, (mem_Icc.mp hcS.1).2.2⟩
    obtain ⟨f', hf'0, hdf⟩ := hderiv c hcIco
    by_cases hrs : 𝕋.IsRightScattered c
    · have hsig : 𝕋.sigma c ∈ 𝕋.Icc a b := 𝕋.sigma_mem_Icc_of_mem_Ico hb hcIco
      have hdiv := ((hasDeltaDerivAt_iff_of_isRightScattered hrs).mp hdf).2
      have hmul : f (𝕋.sigma c) - f c = f' * 𝕋.mu c := by
        rw [hdiv, div_mul_cancel₀ _ hrs.mu_pos.ne']
      have hle_fc : f c ≤ f (𝕋.sigma c) := by nlinarith [hrs.mu_pos]
      have hmem : 𝕋.sigma c ∈ S := ⟨hsig, by
        have hmu : c ≤ 𝕋.sigma c := 𝕋.le_sigma c
        nlinarith [hcS.2]⟩
      exact not_lt_of_ge (le_csSup hSbdd hmem) hrs.2
    · have hc_rd : 𝕋.IsRightDense c := by
        refine ⟨(mem_Ico.mp hcIco).2.2, ⟨b, hb, hcb⟩, le_antisymm ?_ (𝕋.le_sigma c)⟩
        by_contra! hgt
        exact hrs ⟨(mem_Ico.mp hcIco).2.2, hgt⟩
      obtain ⟨δ, hδ, hbound⟩ := hdf.2 (ε / 2) (half_pos hε)
      obtain ⟨s, hs, hcs, hsc⟩ :=
        (isRightDense_iff_forall_exists.mp hc_rd).2 (min δ (b - c)) (lt_min hδ (sub_pos.mpr hcb))
      have hsIcc : s ∈ 𝕋.Icc a b := mem_Icc.mpr
        ⟨(mem_Icc.mp hcS.1).1.trans hcs.le,
          (hsc.trans_le (add_le_of_le_sub_left (min_le_right δ (b - c)))).le.trans
            (by linarith), hs⟩
      have hdist : |s - c| < δ := by
        rw [abs_of_pos (sub_pos.mpr hcs)]
        exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
      have hb1 := hbound s hs hdist
      rw [hc_rd.sigma_eq, abs_of_neg (sub_neg.mpr hcs), neg_sub] at hb1
      have hfc_fs : f c - f s - f' * (c - s) ≤ (ε / 2) * (s - c) := (le_abs_self _).trans hb1
      have hmem : s ∈ S := ⟨hsIcc, by
        have : -ε * (s - c) ≤ f s - f c := by nlinarith [hcS.2]
        nlinarith [hcS.2]⟩
      exact not_lt_of_ge (le_csSup hSbdd hmem) hcs

theorem HasDeltaDerivAt.eq_const_of_Ico {𝕋 : TimeScale} {f : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b)
    (hcont : ContinuousOn f (𝕋.Icc a b))
    (hderiv : ∀ t ∈ 𝕋.Ico a b, 𝕋.HasDeltaDerivAt f 0 t) :
    f b = f a := by
  have h1 := HasDeltaDerivAt.nonneg_of_Ico ha hb hab hcont
    fun t ht ↦ ⟨0, le_rfl, hderiv t ht⟩
  have h2 := HasDeltaDerivAt.nonneg_of_Ico ha hb hab (f := fun s ↦ -f s) hcont.neg
    fun t ht ↦ ⟨0, le_rfl, by simpa using hasDeltaDerivAt_neg (hderiv t ht)⟩
  linarith

/-- At any point `t ∈ 𝕋` where a normed-space `rd`-continuous function `f : ℝ → Y` is continuous
within `𝕋`, the indefinite signed $\Delta$-integral has `HasDerivWithinAt` within `𝕋` equal to
`f t`. -/
theorem hasDerivWithinAt_signedDeltaIntegral_of_continuousWithinAt {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {f : ℝ → Y}
    (hf : 𝕋.IsRdContinuous f) {a t : ℝ} (ha : a ∈ 𝕋) (ht : t ∈ 𝕋)
    (hcont : ContinuousWithinAt f (𝕋 : Set ℝ) t) :
    HasDerivWithinAt (fun s ↦ 𝕋.signedDeltaIntegral a s f) (f t) (𝕋 : Set ℝ) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
  rw [Metric.nhdsWithin_basis_ball.eventually_iff]
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  rw [Set.mem_inter_iff, Metric.mem_ball, Real.dist_eq] at hs
  have hs_mem : s ∈ 𝕋 := hs.2
  have hmin_mem : min t s ∈ 𝕋 := by simp only [min_def]; split_ifs <;> [exact ht; exact hs_mem]
  have hmax_mem : max t s ∈ 𝕋 := by simp only [max_def]; split_ifs <;> [exact hs_mem; exact ht]
  have hid : 𝕋.signedDeltaIntegral a s f - 𝕋.signedDeltaIntegral a t f - (s - t) • f t =
      𝕋.signedDeltaIntegral t s (fun u ↦ f u - f t) := by
    rw [show 𝕋.signedDeltaIntegral a s f - 𝕋.signedDeltaIntegral a t f =
        𝕋.signedDeltaIntegral t s f from by
      rw [sub_eq_iff_eq_add, add_comm, hf.signedDeltaIntegral_add ha ht hs_mem]]
    rw [signedDeltaIntegral_sub
      (hf.integrableOn_deltaMeasure_Ico hmin_mem hmax_mem)
      ((isRdContinuous_const 𝕋 (f t)).integrableOn_deltaMeasure_Ico hmin_mem hmax_mem),
      signedDeltaIntegral_const_smul 𝕋 ht hs_mem (f t)]
  rw [hid, Real.norm_eq_abs]
  refine norm_signedDeltaIntegral_le (Y := Y) ht hs_mem fun u hu ↦ ?_
  rw [← dist_eq_norm]
  refine (hc (mem_Ico.mp hu).2.2 ?_).le
  rw [Real.dist_eq]
  have h1 : |s - t| < δ := hs.1
  rw [abs_lt] at h1
  rw [abs_lt]
  constructor
  · have hmin_lt : t - δ < min t s := lt_min (by linarith) (by linarith)
    linarith [(mem_Ico.mp hu).1]
  · have hmax_lt : max t s < t + δ := max_lt (by linarith) (by linarith)
    linarith [(mem_Ico.mp hu).2.1]

/-- At a right-dense point `t`, the indefinite signed $\Delta$-integral of any normed-space
`rd`-continuous function has `HasDerivWithinAt` within `𝕋` equal to `f t`. -/
theorem hasDerivWithinAt_signedDeltaIntegral_of_isRightDense {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {f : ℝ → Y}
    (hf : 𝕋.IsRdContinuous f) {a t : ℝ} (ha : a ∈ 𝕋) (ht : 𝕋.IsRightDense t) :
    HasDerivWithinAt (fun s ↦ 𝕋.signedDeltaIntegral a s f) (f t) (𝕋 : Set ℝ) t :=
  hasDerivWithinAt_signedDeltaIntegral_of_continuousWithinAt hf ha ht.1 (hf.1 t ht)

/-- First fundamental theorem of $\Delta$-calculus: for `a ∈ 𝕋` and `rd`-continuous `f : ℝ → ℝ`,
`s ↦ 𝕋.signedDeltaIntegral a s f` has $\Delta$-derivative `f t` at every `t ∈ 𝕋` with
`∃ u ∈ 𝕋, t < u`. -/
theorem hasDeltaDerivAt_signedDeltaIntegral_of_exists_gt {𝕋 : TimeScale} {f : ℝ → ℝ}
    (hf : 𝕋.IsRdContinuous f) {a t : ℝ} (ha : a ∈ 𝕋) (ht : t ∈ 𝕋) (hgt : ∃ u ∈ 𝕋, t < u) :
    𝕋.HasDeltaDerivAt (fun s ↦ 𝕋.signedDeltaIntegral a s f) (f t) t := by
  by_cases hrs : 𝕋.IsRightScattered t
  · rw [hasDeltaDerivAt_iff_of_isRightScattered hrs]
    refine ⟨hf.continuousWithinAt_signedDeltaIntegral ha ht, ?_⟩
    have hsig : 𝕋.sigma t ∈ 𝕋 := sigma_mem ht
    rw [show 𝕋.signedDeltaIntegral a (𝕋.sigma t) f - 𝕋.signedDeltaIntegral a t f =
        𝕋.signedDeltaIntegral t (𝕋.sigma t) f from by
      rw [sub_eq_iff_eq_add, add_comm, hf.signedDeltaIntegral_add ha ht hsig]]
    rw [signedDeltaIntegral_of_le (𝕋.le_sigma t)]
    have hIco : 𝕋.Ico t (𝕋.sigma t) = {t} := by
      ext u; simp only [mem_Ico, mem_singleton_iff]
      refine ⟨fun ⟨htu, hus, hu⟩ ↦ le_antisymm ?_ htu, ?_⟩
      · by_contra! hut; exact 𝕋.notMem_of_lt_lt_sigma hut hus hu
      · rintro rfl; exact ⟨le_rfl, hrs.2, ht⟩
    rw [hIco, MeasureTheory.integral_singleton, smul_eq_mul, Measure.real_def,
      deltaMeasure_singleton_of_isRightScattered hrs, ENNReal.toReal_ofReal hrs.mu_pos.le,
      mul_comm, mul_div_cancel_right₀ _ hrs.mu_pos.ne']
  · have hrd : 𝕋.IsRightDense t := by
      refine ⟨ht, hgt, le_antisymm ?_ (𝕋.le_sigma t)⟩
      by_contra! hlt; exact hrs ⟨ht, hlt⟩
    rw [hasDeltaDerivAt_of_isRightDense hrd]
    exact hasDerivWithinAt_signedDeltaIntegral_of_isRightDense hf ha hrd

/-- First fundamental theorem of $\Delta$-calculus at any point `t ∈ 𝕋.kappaTop` where `f` is
continuous within `𝕋`. -/
theorem hasDeltaDerivAt_signedDeltaIntegral_of_continuousWithinAt {𝕋 : TimeScale} {f : ℝ → ℝ}
    (hf : 𝕋.IsRdContinuous f) {a t : ℝ} (ha : a ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop)
    (hcont : ContinuousWithinAt f (𝕋 : Set ℝ) t) :
    𝕋.HasDeltaDerivAt (fun s ↦ 𝕋.signedDeltaIntegral a s f) (f t) t := by
  by_cases hgt : ∃ u ∈ 𝕋, t < u
  · exact hasDeltaDerivAt_signedDeltaIntegral_of_exists_gt hf ha ht.1 hgt
  · have hrs_false : ¬ 𝕋.IsRightScattered t := fun hrs ↦ hgt ⟨𝕋.sigma t, sigma_mem ht.1, hrs.2⟩
    have hsig : 𝕋.sigma t = t :=
      le_antisymm (not_lt.mp fun h ↦ hrs_false ⟨ht.1, h⟩) (𝕋.le_sigma t)
    rw [hasDeltaDerivAt_iff_hasDerivWithinAt ht hsig]
    exact hasDerivWithinAt_signedDeltaIntegral_of_continuousWithinAt hf ha ht.1 hcont

/-- Second fundamental theorem of $\Delta$-calculus: if `F` is continuous on `𝕋.Icc a b` (`a ≤ b`
in `𝕋`) and `F^Δ = f` on `𝕋.Ico a b` for an `rd`-continuous `f`, then
`F b - F a = 𝕋.deltaIntegral a b f`. -/
theorem deltaIntegral_eq_sub_of_hasDeltaDerivAt {𝕋 : TimeScale} {F f : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b)
    (hF : ContinuousOn F (𝕋.Icc a b))
    (hf : 𝕋.IsRdContinuous f)
    (hderiv : ∀ t ∈ 𝕋.Ico a b, 𝕋.HasDeltaDerivAt F (f t) t) :
    F b - F a = 𝕋.deltaIntegral a b f := by
  let G : ℝ → ℝ := fun t ↦ F t - 𝕋.signedDeltaIntegral a t f
  have hGcont : ContinuousOn G (𝕋.Icc a b) := by
    refine hF.sub fun t ht ↦ ?_
    exact (hf.continuousWithinAt_signedDeltaIntegral ha (mem_Icc.mp ht).2.2).mono
      (𝕋.Icc_subset_carrier a b)
  have hGderiv : ∀ t ∈ 𝕋.Ico a b, 𝕋.HasDeltaDerivAt G 0 t := fun t ht ↦ by
    have ht_mem := (mem_Ico.mp ht).2.2
    have ht_lt : ∃ u ∈ 𝕋, t < u := ⟨b, hb, (mem_Ico.mp ht).2.1⟩
    have h1 := hderiv t ht
    have h2 := hasDeltaDerivAt_signedDeltaIntegral_of_exists_gt hf ha ht_mem ht_lt
    simpa [G] using hasDeltaDerivAt_sub h1 h2
  have hGb := HasDeltaDerivAt.eq_const_of_Ico ha hb hab hGcont hGderiv
  dsimp [G] at hGb
  rw [signedDeltaIntegral_self, sub_zero, signedDeltaIntegral_of_le hab, ← deltaIntegral_def] at hGb
  linarith

end FundamentalTheorems

end TimeScale
