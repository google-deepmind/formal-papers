module

public import PaperLib.Analysis.DifferenceEquation.TimeScale.Defs
public import PaperLib.Analysis.TimeScales.RdContinuous

/-!
# Right-Dense Continuity and Regularity Spaces on Time Scales

This module develops Stefan Hilger's regulated function space `C_rd(𝕋)` of right-dense continuous
functions on a time scale `𝕋` (interfacing with `_root_.TimeScale.IsRdContinuous` from
`PaperLib.Analysis.TimeScales.RdContinuous` via `IsRdContinuous.toTimeScale`), together with the
higher delta-regularity spaces `C_rd^Δ(𝕋)` and `C_rd^{Δ²}(𝕋)` used for delta antiderivatives,
boundary value problems, and dynamic equations.

## Main definitions and results

* `PaperLib.Analysis.TimeScale.IsRdContinuous`,
  `PaperLib.Analysis.TimeScale.IsRdContinuous.toTimeScale`: right-dense continuity `f ∈ C_rd(𝕋)`
  (continuity within `𝕋` at every point `t ∈ 𝕋` with `σ(t) = t`, and existence of finite left-sided
  limits within `𝕋` at every left-dense point of `𝕋`), embedding into
  `_root_.TimeScale.IsRdContinuous`, congruence, derived-domain restriction to `𝕋^κ`, commutative
  `ℝ`-algebra and absolute-value closure, quotient closure, and specializations to `ℝ`, `[a, b]`,
  `hℤ`, and `ℤ`.
* `PaperLib.Analysis.TimeScale.IsCrdDelta`, `PaperLib.Analysis.TimeScale.IsCrdDelta2`: the
  regularity spaces `C_rd^Δ(𝕋)` and `C_rd^{Δ²}(𝕋)`, continuity and rd-continuity inclusions,
  congruence, derived-domain characterizations, and algebraic closure rules.
* `PaperLib.Analysis.TimeScale.isRdContinuous_sigma`,
  `PaperLib.Analysis.TimeScale.isRdContinuous_mu`,
  `PaperLib.Analysis.TimeScale.not_continuousWithinAt_mu_hybrid_one`,
  `PaperLib.Analysis.TimeScale.isRdContinuous_comp_sigma_of_continuousOn`: rd-continuity of the
  forward jump `σ`, graininess `μ`, and jump compositions `f ∘ σ`, contrasted with discontinuity of
  `μ` at the left-dense right-scattered interface `t = 1` of `[0, 1] ∪ [2, 3]`.
* `PaperLib.Analysis.TimeScale.clamp`, `PaperLib.Analysis.TimeScale.isRdContinuous_clamp`,
  `PaperLib.Analysis.TimeScale.IsRdContinuous.subinterval`,
  `PaperLib.Analysis.TimeScale.IsRdContinuous.exists_abs_le_icc`,
  `PaperLib.Analysis.TimeScale.IsRdContinuous.exists_abs_le_of_isCompact`: global constant-endpoint
  clamping from `[a, b]_𝕋` to `𝕋`, sharp subinterval restriction, and boundedness of rd-continuous
  functions on compact time-scale intervals and compact time scales.

## References

* S. Hilger, *Analysis on measure chains — a unified approach to continuous and discrete calculus*,
  Results Math. **18** (1990), 18–56, `doi:10.1007/BF03323153`.
* M. Bohner and A. Peterson, *Dynamic Equations on Time Scales: An Introduction with Applications*,
  Birkhäuser, Boston, 2001, `doi:10.1007/978-1-4612-0201-1`.
* D. Fraňková, *Regulated functions*, Math. Bohem. **116** (1991), 20–59,
  `doi:10.21136/MB.1991.126195`.
* Douglas R. Anderson, *Hyers-Ulam stability of second-order linear dynamic equations on time
  scales*, arXiv:1008.3726 (2010) (source licensed under CC BY 3.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Analysis.TimeScale

/-! ### 1. Right-dense continuity and higher delta-regularity spaces -/

/-- Right-dense continuity (`C_rd(𝕋)`): `f` is continuous within `T` at every `t ∈ T` satisfying
`T.sigma t = t`, and admits a finite left-sided limit within `T` at every left-dense point of
`T`. -/
@[expose] def IsRdContinuous (T : TimeScale) (f : ℝ → ℝ) : Prop :=
  (∀ t ∈ T, T.sigma t = t → ContinuousWithinAt f (T : Set ℝ) t) ∧
    (∀ t ∈ T, T.IsLeftDense t →
      ∃ L : ℝ, Filter.Tendsto f (nhdsWithin t ((T : Set ℝ) ∩ Set.Iio t)) (nhds L))

/-- Explicit unfolding of `TimeScale.IsRdContinuous`. -/
theorem isRdContinuous_def (T : TimeScale) (f : ℝ → ℝ) :
    T.IsRdContinuous f =
      ((∀ t ∈ T, T.sigma t = t → ContinuousWithinAt f (T : Set ℝ) t) ∧
        (∀ t ∈ T, T.IsLeftDense t →
          ∃ L : ℝ, Filter.Tendsto f (nhdsWithin t ((T : Set ℝ) ∩ Set.Iio t)) (nhds L))) := rfl

@[grind =] theorem isRdContinuous_iff {T : TimeScale} {f : ℝ → ℝ} :
    T.IsRdContinuous f ↔
      (∀ t ∈ T, T.sigma t = t → ContinuousWithinAt f (T : Set ℝ) t) ∧
        (∀ t ∈ T, T.IsLeftDense t →
          ∃ L : ℝ, Filter.Tendsto f (nhdsWithin t ((T : Set ℝ) ∩ Set.Iio t)) (nhds L)) := Iff.rfl

/-- An rd-continuous function is continuous within `T` at every `t ∈ T` with `T.sigma t = t`. -/
theorem IsRdContinuous.continuousWithinAt_of_sigma_eq {T : TimeScale} {f : ℝ → ℝ}
    (hf : T.IsRdContinuous f) {t : ℝ} (ht : t ∈ T) (hσ : T.sigma t = t) :
    ContinuousWithinAt f (T : Set ℝ) t :=
  hf.1 t ht hσ

/-- An rd-continuous function is continuous within `T` at every right-dense point of `T`. -/
theorem IsRdContinuous.continuousWithinAt_of_isRightDense {T : TimeScale} {f : ℝ → ℝ}
    (hf : T.IsRdContinuous f) {t : ℝ} (hrd : T.IsRightDense t) :
    ContinuousWithinAt f (T : Set ℝ) t := by
  rcases isRightDense_iff.mp hrd with ⟨ht, -, hσ⟩
  exact hf.1 t ht hσ

/-- An rd-continuous function has a finite left-sided limit within `T` at every left-dense point
of `T`. -/
theorem IsRdContinuous.exists_tendsto_left {T : TimeScale} {f : ℝ → ℝ}
    (hf : T.IsRdContinuous f) {t : ℝ} (hld : T.IsLeftDense t) :
    ∃ L : ℝ, Filter.Tendsto f (nhdsWithin t ((T : Set ℝ) ∩ Set.Iio t)) (nhds L) :=
  hf.2 t (isLeftDense_iff.mp hld).1 hld

/-- Every function satisfying `PaperLib.Analysis.TimeScale.IsRdContinuous` satisfies the canonical
`_root_.TimeScale.IsRdContinuous` predicate. -/
theorem IsRdContinuous.toTimeScale {T : TimeScale} {f : ℝ → ℝ} (hf : T.IsRdContinuous f) :
    _root_.TimeScale.IsRdContinuous T f :=
  ⟨fun _ ⟨ht, _, hσ⟩ ↦ hf.1 _ ht hσ, fun _ hld ↦ hf.2 _ hld.1 hld⟩

/-- The space `C_rd^Δ(𝕋)` of functions that are delta-differentiable on `T.kappa` such that
`T.deltaDeriv f` is continuous within `T.kappa` at every `t ∈ T.kappa` with `T.sigma t = t` and
admits a finite left-sided limit within `T.kappa` at every left-dense point `t ∈ T.kappa` of `T`. -/
@[expose] def IsCrdDelta (T : TimeScale) (f : ℝ → ℝ) : Prop :=
  (∀ t ∈ T.kappa, T.DeltaDifferentiableAt f t) ∧
    (∀ t ∈ T.kappa, T.sigma t = t → ContinuousWithinAt (T.deltaDeriv f) T.kappa t) ∧
    (∀ t ∈ T.kappa, T.IsLeftDense t →
      ∃ L : ℝ, Filter.Tendsto (T.deltaDeriv f) (nhdsWithin t (T.kappa ∩ Set.Iio t)) (nhds L))

/-- Explicit unfolding of `TimeScale.IsCrdDelta`. -/
theorem isCrdDelta_def (T : TimeScale) (f : ℝ → ℝ) :
    T.IsCrdDelta f =
      ((∀ t ∈ T.kappa, T.DeltaDifferentiableAt f t) ∧
        (∀ t ∈ T.kappa, T.sigma t = t → ContinuousWithinAt (T.deltaDeriv f) T.kappa t) ∧
        (∀ t ∈ T.kappa, T.IsLeftDense t →
          ∃ L : ℝ,
            Filter.Tendsto (T.deltaDeriv f) (nhdsWithin t (T.kappa ∩ Set.Iio t)) (nhds L))) := rfl

@[grind =] theorem isCrdDelta_iff {T : TimeScale} {f : ℝ → ℝ} :
    T.IsCrdDelta f ↔
      (∀ t ∈ T.kappa, T.DeltaDifferentiableAt f t) ∧
        (∀ t ∈ T.kappa, T.sigma t = t → ContinuousWithinAt (T.deltaDeriv f) T.kappa t) ∧
        (∀ t ∈ T.kappa, T.IsLeftDense t →
          ∃ L : ℝ,
            Filter.Tendsto (T.deltaDeriv f) (nhdsWithin t (T.kappa ∩ Set.Iio t)) (nhds L)) :=
  Iff.rfl

/-- Every `f ∈ C_rd^Δ(𝕋)` is delta-differentiable at each `t ∈ T.kappa`. -/
theorem IsCrdDelta.deltaDifferentiableAt {T : TimeScale} {f : ℝ → ℝ}
    (hf : T.IsCrdDelta f) {t : ℝ} (ht : t ∈ T.kappa) : T.DeltaDifferentiableAt f t :=
  hf.1 t ht

/-- The space `C_rd^{Δ²}(𝕋)` of twice-regular delta-differentiable functions: `f ∈ C_rd^Δ(𝕋)` and,
whenever `T.kappa` is nonempty, `T.deltaDeriv f ∈ C_rd^Δ(𝕋^κ)`. -/
@[expose] def IsCrdDelta2 (T : TimeScale) (f : ℝ → ℝ) : Prop :=
  T.IsCrdDelta f ∧ ∀ h : T.kappa.Nonempty, (T.kappaTimeScale h).IsCrdDelta (T.deltaDeriv f)

/-- Explicit unfolding of `TimeScale.IsCrdDelta2`. -/
theorem isCrdDelta2_def (T : TimeScale) (f : ℝ → ℝ) :
    T.IsCrdDelta2 f =
      (T.IsCrdDelta f ∧
        ∀ h : T.kappa.Nonempty, (T.kappaTimeScale h).IsCrdDelta (T.deltaDeriv f)) := rfl

@[grind =] theorem isCrdDelta2_iff {T : TimeScale} {f : ℝ → ℝ} :
    T.IsCrdDelta2 f ↔
      T.IsCrdDelta f ∧
        ∀ h : T.kappa.Nonempty, (T.kappaTimeScale h).IsCrdDelta (T.deltaDeriv f) := Iff.rfl

/-- Every function that is continuous on `T` is rd-continuous on `T`. -/
theorem isRdContinuous_of_continuousOn {T : TimeScale} {f : ℝ → ℝ}
    (hf : ContinuousOn f (T : Set ℝ)) : T.IsRdContinuous f :=
  ⟨fun t ht _ ↦ hf t ht,
   fun t ht _ ↦ ⟨f t, (hf t ht).mono inter_subset_left⟩⟩

/-- Every `f ∈ C_rd^Δ(𝕋)` is continuous on all of `T`. -/
theorem IsCrdDelta.continuousOn {T : TimeScale} {f : ℝ → ℝ} (hf : T.IsCrdDelta f) :
    ContinuousOn f (T : Set ℝ) :=
  continuousOn_of_deltaDifferentiableOn_kappa hf.1

/-- Every `f ∈ C_rd^Δ(𝕋)` is rd-continuous on `T`. -/
theorem IsCrdDelta.isRdContinuous {T : TimeScale} {f : ℝ → ℝ} (hf : T.IsCrdDelta f) :
    T.IsRdContinuous f :=
  isRdContinuous_of_continuousOn hf.continuousOn

/-- Every `f ∈ C_rd^{Δ²}(𝕋)` belongs to `C_rd^Δ(𝕋)`. -/
theorem IsCrdDelta2.isCrdDelta {T : TimeScale} {f : ℝ → ℝ} (hf : T.IsCrdDelta2 f) :
    T.IsCrdDelta f :=
  hf.1

/-- Every `f ∈ C_rd^{Δ²}(𝕋)` is continuous on all of `T`. -/
theorem IsCrdDelta2.continuousOn {T : TimeScale} {f : ℝ → ℝ} (hf : T.IsCrdDelta2 f) :
    ContinuousOn f (T : Set ℝ) :=
  hf.isCrdDelta.continuousOn

/-- Every `f ∈ C_rd^{Δ²}(𝕋)` is rd-continuous on `T`. -/
theorem IsCrdDelta2.isRdContinuous {T : TimeScale} {f : ℝ → ℝ} (hf : T.IsCrdDelta2 f) :
    T.IsRdContinuous f :=
  hf.isCrdDelta.isRdContinuous

/-- Right-dense continuity on `T` depends only on the values of `f` on `T`. -/
theorem IsRdContinuous.congr {T : TimeScale} {f₁ f₂ : ℝ → ℝ}
    (hf : T.IsRdContinuous f₁) (h : Set.EqOn f₁ f₂ (T : Set ℝ)) : T.IsRdContinuous f₂ := by
  refine ⟨fun t ht hσ ↦ (hf.1 t ht hσ).congr h.symm (h ht).symm, fun t ht hld ↦ ?_⟩
  rcases hf.2 t ht hld with ⟨L, hL⟩
  exact ⟨L, hL.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ h hs.1)⟩

/-- Membership in `C_rd^Δ(𝕋)` depends only on the values of `f` on `T`. -/
theorem IsCrdDelta.congr {T : TimeScale} {f₁ f₂ : ℝ → ℝ}
    (hf : T.IsCrdDelta f₁) (h : Set.EqOn f₁ f₂ (T : Set ℝ)) : T.IsCrdDelta f₂ := by
  have hdd : T.deltaDeriv f₁ = T.deltaDeriv f₂ := funext fun _ ↦ deltaDeriv_congr_of_eqOn h
  refine ⟨fun t ht ↦ ?_, hdd ▸ hf.2.1, hdd ▸ hf.2.2⟩
  rcases hf.1 t ht with ⟨f', hf'⟩
  exact ⟨f', hf'.congr_of_eqOn h (T.kappa_subset ht)⟩

/-- Membership in `C_rd^{Δ²}(𝕋)` depends only on the values of `f` on `T`. -/
theorem IsCrdDelta2.congr {T : TimeScale} {f₁ f₂ : ℝ → ℝ}
    (hf : T.IsCrdDelta2 f₁) (h : Set.EqOn f₁ f₂ (T : Set ℝ)) : T.IsCrdDelta2 f₂ := by
  have hdd : T.deltaDeriv f₁ = T.deltaDeriv f₂ := funext fun _ ↦ deltaDeriv_congr_of_eqOn h
  exact ⟨hf.1.congr h, fun hne ↦ hdd ▸ hf.2 hne⟩

/-! #### Derived-domain bridges to `T.kappaTimeScale` -/

private lemma continuousWithinAt_of_notMem_kappa {S : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ S) (htκ : t ∉ S.kappa) : ContinuousWithinAt f (S : Set ℝ) t := by
  have hno_hi : ¬ ((S : Set ℝ) ∩ Set.Ioi t).Nonempty := fun hne ↦
    htκ (mem_kappa_iff.mpr ⟨ht, Or.inl hne⟩)
  have hmax : ∀ s ∈ S, s ≤ t := fun s hs ↦ not_lt.mp fun hts ↦ hno_hi ⟨s, hs, hts⟩
  by_cases hlow : ((S : Set ℝ) ∩ Set.Iio t).Nonempty
  · have hrho : S.rho t < t := lt_of_le_of_ne (S.rho_le t) fun heq ↦
      htκ (mem_kappa_iff.mpr ⟨ht, Or.inr (isLeftDense_iff.mpr ⟨ht, hlow, heq⟩)⟩)
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦
      ⟨t - S.rho t, sub_pos.mpr hrho, fun s hs hd ↦ ?_⟩
    obtain rfl : s = t := le_antisymm (hmax s hs) (not_lt.mp fun hst ↦ by
      linarith [le_rho_of_lt hs hst, (abs_lt.mp (Real.dist_eq s t ▸ hd)).1])
    simpa using hε
  · refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨1, zero_lt_one, fun s hs _ ↦ ?_⟩
    obtain rfl : s = t := le_antisymm (hmax s hs) (not_lt.mp fun hst ↦ hlow ⟨s, hs, hst⟩)
    simpa using hε

private lemma kappa_inter_Iio_eq {T : TimeScale} {t : ℝ} (ht : t ∈ T) :
    T.kappa ∩ Set.Iio t = (T : Set ℝ) ∩ Set.Iio t :=
  Subset.antisymm (inter_subset_inter_left _ T.kappa_subset)
    fun _ ⟨hsT, hst⟩ ↦ ⟨mem_kappa_of_lt hsT ht hst, hst⟩

private lemma isLeftDense_kappaTimeScale_iff {T : TimeScale} (h : T.kappa.Nonempty) {t : ℝ}
    (ht : t ∈ T.kappa) : (T.kappaTimeScale h).IsLeftDense t ↔ T.IsLeftDense t := by
  rw [isLeftDense_iff_forall_pos, isLeftDense_iff_forall_pos]
  refine ⟨fun ⟨_, hp⟩ ↦ ⟨T.kappa_subset ht, fun δ hδ ↦ ?_⟩,
    fun ⟨_, hp⟩ ↦ ⟨ht, fun δ hδ ↦ ?_⟩⟩
  · rcases hp δ hδ with ⟨s, hsκ, hds, hst⟩
    exact ⟨s, T.kappa_subset hsκ, hds, hst⟩
  · rcases hp δ hδ with ⟨s, hsT, hds, hst⟩
    exact ⟨s, mem_kappa_of_lt hsT (T.kappa_subset ht) hst, hds, hst⟩

/-- When `∀ t ∈ T.kappa2, T.sigma t ∈ T.kappa` and `h : T.kappa.Nonempty`, right-dense continuity
on `T` restricts to right-dense continuity on `T.kappaTimeScale h`. -/
theorem IsRdContinuous.kappaTimeScale {T : TimeScale} (h : T.kappa.Nonempty)
    (hσ : ∀ t ∈ T.kappa2, T.sigma t ∈ T.kappa) {f : ℝ → ℝ} (hf : T.IsRdContinuous f) :
    (T.kappaTimeScale h).IsRdContinuous f := by
  refine ⟨fun t ht hsigK ↦ ?_, fun t ht hldK ↦ ?_⟩
  · rw [mem_kappaTimeScale_iff] at ht
    by_cases ht2 : t ∈ T.kappa2
    · have hsigT : T.sigma t = t := by
        rwa [sigma_kappaTimeScale_of_mem_kappa h (T.kappa_subset ht) (hσ t ht2)] at hsigK
      exact (hf.1 t (T.kappa_subset ht) hsigT).mono T.kappa_subset
    · exact continuousWithinAt_of_notMem_kappa ht (by rwa [kappa_kappaTimeScale])
  · rw [mem_kappaTimeScale_iff] at ht
    have hldT : T.IsLeftDense t := (isLeftDense_kappaTimeScale_iff h ht).mp hldK
    rw [coe_kappaTimeScale, kappa_inter_Iio_eq (T.kappa_subset ht)]
    exact hf.2 t (T.kappa_subset ht) hldT

/-- When `∀ t ∈ T.kappa2, T.sigma t ∈ T.kappa` and `h : T.kappa.Nonempty`, `T.IsCrdDelta f` is
equivalent to delta-differentiability on `T.kappa` together with rd-continuity of `T.deltaDeriv f`
on `T.kappaTimeScale h`. -/
theorem isCrdDelta_iff_kappaTimeScale {T : TimeScale} (h : T.kappa.Nonempty)
    (hσ : ∀ t ∈ T.kappa2, T.sigma t ∈ T.kappa) {f : ℝ → ℝ} :
    T.IsCrdDelta f ↔
      (∀ t ∈ T.kappa, T.DeltaDifferentiableAt f t) ∧
        (T.kappaTimeScale h).IsRdContinuous (T.deltaDeriv f) := by
  constructor
  · rintro ⟨hd, hc, hlim⟩
    refine ⟨hd, fun t ht hsigK ↦ ?_, fun t ht hldK ↦ ?_⟩
    · rw [mem_kappaTimeScale_iff] at ht
      by_cases ht2 : t ∈ T.kappa2
      · have hsigT : T.sigma t = t := by
          rwa [sigma_kappaTimeScale_of_mem_kappa h (T.kappa_subset ht) (hσ t ht2)] at hsigK
        exact hc t ht hsigT
      · exact continuousWithinAt_of_notMem_kappa ht (by rwa [kappa_kappaTimeScale])
    · rw [mem_kappaTimeScale_iff] at ht
      exact hlim t ht ((isLeftDense_kappaTimeScale_iff h ht).mp hldK)
  · rintro ⟨hd, hrd⟩
    refine ⟨hd, fun t ht hsigT ↦ ?_, fun t ht hldT ↦ ?_⟩
    · have hσ_mem : T.sigma t ∈ T.kappa := hsigT.symm ▸ ht
      have hsigK : (T.kappaTimeScale h).sigma t = t := by
        rw [sigma_kappaTimeScale_of_mem_kappa h (T.kappa_subset ht) hσ_mem, hsigT]
      exact hrd.1 t ht hsigK
    · exact hrd.2 t ht ((isLeftDense_kappaTimeScale_iff h ht).mpr hldT)

/-- Whenever `T.kappa = T`, every `t ∈ T.kappa2` satisfies `T.sigma t ∈ T.kappa`. -/
theorem sigma_mem_kappa_of_kappa_eq_self {T : TimeScale} (hκ : T.kappa = (T : Set ℝ)) :
    ∀ t ∈ T.kappa2, T.sigma t ∈ T.kappa := by
  intro t ht
  rw [hκ]
  exact T.sigma_mem (T.kappa2_subset ht)

/-- On the uniform grid `step h hh` (`h > 0`), `sigma` maps `kappa2` into `kappa`. -/
theorem sigma_mem_kappa_step (h : ℝ) (hh : 0 < h) :
    ∀ t ∈ (step h hh).kappa2, (step h hh).sigma t ∈ (step h hh).kappa :=
  sigma_mem_kappa_of_kappa_eq_self (kappa_step h hh)

/-- On any compact subinterval of the uniform grid `step h hh` (`h > 0`), `sigma` maps `kappa2`
into `kappa`. -/
theorem sigma_mem_kappa_subinterval_step {h a b : ℝ} (hh : 0 < h)
    (ha : a ∈ step h hh) (hb : b ∈ step h hh) (hab : a ≤ b) :
    ∀ t ∈ ((step h hh).subinterval a b ha hb hab).kappa2,
      ((step h hh).subinterval a b ha hb hab).sigma t ∈
        ((step h hh).subinterval a b ha hb hab).kappa := by
  let S := (step h hh).subinterval a b ha hb hab
  intro t ht
  rcases (mem_kappa2_iff.mp ht).2 with hne | ⟨htS, hld⟩
  · exact sigma_mem_kappa_of_mem_kappa2 ht (Or.inl hne)
  · rcases hld h hh with ⟨s, hsκ, hds, hst⟩
    rcases (mem_subinterval_iff.mp htS).1 with ⟨n, rfl⟩
    rcases (mem_subinterval_iff.mp (S.kappa_subset hsκ)).1 with ⟨m, rfl⟩
    have hm1 : ((n - 1 : ℤ) : ℝ) * h < (m : ℝ) * h := by push_cast; linarith
    have hn1 : n - 1 < m := Int.cast_lt.mp (lt_of_mul_lt_mul_right hm1 hh.le)
    have hn2 : m < n := Int.cast_lt.mp (lt_of_mul_lt_mul_right hst hh.le)
    omega

/-! ### 2. Algebra, lattice closure, and canonical specializations -/

/-- Every constant function is rd-continuous on `T`. -/
theorem isRdContinuous_const (T : TimeScale) (c : ℝ) : T.IsRdContinuous (fun _ ↦ c) :=
  isRdContinuous_of_continuousOn continuousOn_const

/-- The identity function `t ↦ t` is rd-continuous on `T`. -/
theorem isRdContinuous_id (T : TimeScale) : T.IsRdContinuous (fun t ↦ t) :=
  isRdContinuous_of_continuousOn continuousOn_id

/-- `IsRdContinuous` is closed under pointwise addition. -/
theorem IsRdContinuous.add {T : TimeScale} {f g : ℝ → ℝ}
    (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g) :
    T.IsRdContinuous (fun t ↦ f t + g t) := by
  refine ⟨fun t ht hσ ↦ (hf.1 t ht hσ).add (hg.1 t ht hσ), fun t ht hld ↦ ?_⟩
  rcases hf.2 t ht hld with ⟨Lf, hLf⟩
  rcases hg.2 t ht hld with ⟨Lg, hLg⟩
  exact ⟨Lf + Lg, hLf.add hLg⟩

/-- `IsRdContinuous` is closed under pointwise negation. -/
theorem IsRdContinuous.neg {T : TimeScale} {f : ℝ → ℝ} (hf : T.IsRdContinuous f) :
    T.IsRdContinuous (fun t ↦ -f t) := by
  refine ⟨fun t ht hσ ↦ (hf.1 t ht hσ).neg, fun t ht hld ↦ ?_⟩
  rcases hf.2 t ht hld with ⟨L, hL⟩
  exact ⟨-L, hL.neg⟩

/-- `IsRdContinuous` is closed under pointwise subtraction. -/
theorem IsRdContinuous.sub {T : TimeScale} {f g : ℝ → ℝ}
    (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g) :
    T.IsRdContinuous (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- `IsRdContinuous` is closed under pointwise multiplication. -/
theorem IsRdContinuous.mul {T : TimeScale} {f g : ℝ → ℝ}
    (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g) :
    T.IsRdContinuous (fun t ↦ f t * g t) := by
  refine ⟨fun t ht hσ ↦ (hf.1 t ht hσ).mul (hg.1 t ht hσ), fun t ht hld ↦ ?_⟩
  rcases hf.2 t ht hld with ⟨Lf, hLf⟩
  rcases hg.2 t ht hld with ⟨Lg, hLg⟩
  exact ⟨Lf * Lg, hLf.mul hLg⟩

/-- `IsRdContinuous` is closed under left scalar multiplication. -/
theorem IsRdContinuous.const_mul {T : TimeScale} {f : ℝ → ℝ} (c : ℝ)
    (hf : T.IsRdContinuous f) : T.IsRdContinuous (fun t ↦ c * f t) :=
  (isRdContinuous_const T c).mul hf

/-- `IsRdContinuous` is closed under right scalar multiplication. -/
theorem IsRdContinuous.mul_const {T : TimeScale} {f : ℝ → ℝ}
    (hf : T.IsRdContinuous f) (c : ℝ) : T.IsRdContinuous (fun t ↦ f t * c) :=
  hf.mul (isRdContinuous_const T c)

/-- `IsRdContinuous` is closed under pointwise absolute value `t ↦ |f t|`. -/
theorem IsRdContinuous.abs {T : TimeScale} {f : ℝ → ℝ} (hf : T.IsRdContinuous f) :
    T.IsRdContinuous (fun t ↦ |f t|) := by
  refine ⟨fun t ht hσ ↦ (hf.1 t ht hσ).abs, fun t ht hld ↦ ?_⟩
  rcases hf.2 t ht hld with ⟨L, hL⟩
  exact ⟨|L|, hL.abs⟩

/-- `IsRdContinuous` is closed under reciprocals when `g` is nonvanishing on `T` and has nonzero
left-sided limits at all left-dense points of `T`. -/
theorem IsRdContinuous.inv {T : TimeScale} {g : ℝ → ℝ} (hg : T.IsRdContinuous g)
    (hne : ∀ t ∈ T, g t ≠ 0)
    (hlim : ∀ t ∈ T, T.IsLeftDense t →
      ∃ L ≠ 0, Filter.Tendsto g (nhdsWithin t ((T : Set ℝ) ∩ Set.Iio t)) (nhds L)) :
    T.IsRdContinuous (fun t ↦ (g t)⁻¹) := by
  refine ⟨fun t ht hσ ↦ (hg.1 t ht hσ).inv₀ (hne t ht), fun t ht hld ↦ ?_⟩
  rcases hlim t ht hld with ⟨L, hL0, hLg⟩
  exact ⟨L⁻¹, hLg.inv₀ hL0⟩

/-- `IsRdContinuous` is closed under division when `g` is nonvanishing on `T` and has nonzero
left-sided limits at all left-dense points of `T`. -/
theorem IsRdContinuous.div {T : TimeScale} {f g : ℝ → ℝ}
    (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g)
    (hne : ∀ t ∈ T, g t ≠ 0)
    (hlim : ∀ t ∈ T, T.IsLeftDense t →
      ∃ L ≠ 0, Filter.Tendsto g (nhdsWithin t ((T : Set ℝ) ∩ Set.Iio t)) (nhds L)) :
    T.IsRdContinuous (fun t ↦ f t / g t) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hne hlim)

/-- Dividing an rd-continuous function `f` by a continuous nonvanishing function `g` on `T`
produces an rd-continuous function on `T`. -/
theorem IsRdContinuous.div_of_continuousOn {T : TimeScale} {f g : ℝ → ℝ}
    (hf : T.IsRdContinuous f) (hg : ContinuousOn g (T : Set ℝ))
    (hne : ∀ t ∈ T, g t ≠ 0) :
    T.IsRdContinuous (fun t ↦ f t / g t) :=
  hf.div (isRdContinuous_of_continuousOn hg) hne fun t ht _ ↦
    ⟨g t, hne t ht, (hg t ht).mono inter_subset_left⟩

/-! #### Algebra closure for `IsCrdDelta` and `IsCrdDelta2` -/

/-- Every constant function belongs to `C_rd^Δ(𝕋)`. -/
theorem isCrdDelta_const (T : TimeScale) (c : ℝ) : T.IsCrdDelta (fun _ ↦ c) := by
  have hdd : T.deltaDeriv (fun _ ↦ c) = fun _ ↦ 0 := funext (deltaDeriv_const T c)
  exact ⟨fun t _ ↦ deltaDifferentiableAt_const T c t,
    fun _ _ _ ↦ hdd ▸ continuousWithinAt_const,
    fun _ _ _ ↦ ⟨0, hdd ▸ tendsto_const_nhds⟩⟩

/-- The identity function `t ↦ t` belongs to `C_rd^Δ(𝕋)`. -/
theorem isCrdDelta_id (T : TimeScale) : T.IsCrdDelta (fun t ↦ t) := by
  have heq : ∀ s ∈ T.kappa, T.deltaDeriv (fun t ↦ t) s = 1 :=
    fun _ ht ↦ deltaDeriv_id ht
  refine ⟨fun t _ ↦ deltaDifferentiableAt_id T t,
    fun t ht _ ↦ continuousWithinAt_const.congr heq (heq t ht),
    fun t _ _ ↦ ⟨1, tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun s hs ↦ (heq s hs.1).symm)⟩⟩

private lemma deltaDeriv_add_eq {T : TimeScale} {f g : ℝ → ℝ}
    (hf : ∀ t ∈ T.kappa, T.DeltaDifferentiableAt f t)
    (hg : ∀ t ∈ T.kappa, T.DeltaDifferentiableAt g t) :
    T.deltaDeriv (fun t ↦ f t + g t) = fun t ↦ T.deltaDeriv f t + T.deltaDeriv g t := by
  ext t
  by_cases ht : t ∈ T.kappa
  · exact deltaDeriv_add ht (hf t ht) (hg t ht)
  · simp [deltaDeriv_eq_zero_of_notMem_kappa ht]

/-- `IsCrdDelta` is closed under pointwise addition. -/
theorem IsCrdDelta.add {T : TimeScale} {f g : ℝ → ℝ}
    (hf : T.IsCrdDelta f) (hg : T.IsCrdDelta g) :
    T.IsCrdDelta (fun t ↦ f t + g t) := by
  have hdd := deltaDeriv_add_eq hf.1 hg.1
  refine ⟨fun t ht ↦ (hf.1 t ht).add (hg.1 t ht),
    fun t ht hσ ↦ hdd ▸ (hf.2.1 t ht hσ).add (hg.2.1 t ht hσ),
    fun t ht hld ↦ ?_⟩
  rcases hf.2.2 t ht hld with ⟨Lf, hLf⟩
  rcases hg.2.2 t ht hld with ⟨Lg, hLg⟩
  exact ⟨Lf + Lg, hdd ▸ hLf.add hLg⟩

/-- `IsCrdDelta` is closed under pointwise negation. -/
theorem IsCrdDelta.neg {T : TimeScale} {f : ℝ → ℝ} (hf : T.IsCrdDelta f) :
    T.IsCrdDelta (fun t ↦ -f t) := by
  have hdd : T.deltaDeriv (fun t ↦ -f t) = fun t ↦ -T.deltaDeriv f t :=
    funext (deltaDeriv_neg T f)
  refine ⟨fun t ht ↦ (hf.1 t ht).neg,
    fun t ht hσ ↦ hdd ▸ (hf.2.1 t ht hσ).neg,
    fun t ht hld ↦ ?_⟩
  rcases hf.2.2 t ht hld with ⟨L, hL⟩
  exact ⟨-L, hdd ▸ hL.neg⟩

/-- `IsCrdDelta` is closed under pointwise subtraction. -/
theorem IsCrdDelta.sub {T : TimeScale} {f g : ℝ → ℝ}
    (hf : T.IsCrdDelta f) (hg : T.IsCrdDelta g) :
    T.IsCrdDelta (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- `IsCrdDelta` is closed under left scalar multiplication. -/
theorem IsCrdDelta.const_mul {T : TimeScale} {f : ℝ → ℝ} (c : ℝ) (hf : T.IsCrdDelta f) :
    T.IsCrdDelta (fun t ↦ c * f t) := by
  have hdd : T.deltaDeriv (fun t ↦ c * f t) = fun t ↦ c * T.deltaDeriv f t :=
    funext (deltaDeriv_const_mul T c f)
  refine ⟨fun t ht ↦ (hf.1 t ht).const_mul c,
    fun t ht hσ ↦ hdd ▸ (hf.2.1 t ht hσ).const_mul c,
    fun t ht hld ↦ ?_⟩
  rcases hf.2.2 t ht hld with ⟨L, hL⟩
  exact ⟨c * L, hdd ▸ hL.const_mul c⟩

/-- `IsCrdDelta` is closed under right scalar multiplication. -/
theorem IsCrdDelta.mul_const {T : TimeScale} {f : ℝ → ℝ} (hf : T.IsCrdDelta f) (c : ℝ) :
    T.IsCrdDelta (fun t ↦ f t * c) := by
  simpa only [mul_comm] using hf.const_mul c

/-- Every constant function belongs to `C_rd^{Δ²}(𝕋)`. -/
theorem isCrdDelta2_const (T : TimeScale) (c : ℝ) : T.IsCrdDelta2 (fun _ ↦ c) := by
  have hdd : T.deltaDeriv (fun _ ↦ c) = fun _ ↦ 0 := funext (deltaDeriv_const T c)
  exact ⟨isCrdDelta_const T c, fun h ↦ hdd ▸ isCrdDelta_const (T.kappaTimeScale h) 0⟩

/-- The identity function `t ↦ t` belongs to `C_rd^{Δ²}(𝕋)`. -/
theorem isCrdDelta2_id (T : TimeScale) : T.IsCrdDelta2 (fun t ↦ t) :=
  ⟨isCrdDelta_id T, fun h ↦
    (isCrdDelta_const (T.kappaTimeScale h) 1).congr fun _ ht ↦ (deltaDeriv_id ht).symm⟩

/-- `IsCrdDelta2` is closed under pointwise addition. -/
theorem IsCrdDelta2.add {T : TimeScale} {f g : ℝ → ℝ}
    (hf : T.IsCrdDelta2 f) (hg : T.IsCrdDelta2 g) :
    T.IsCrdDelta2 (fun t ↦ f t + g t) :=
  ⟨hf.1.add hg.1, fun h ↦ deltaDeriv_add_eq hf.1.1 hg.1.1 ▸ (hf.2 h).add (hg.2 h)⟩

/-- `IsCrdDelta2` is closed under pointwise negation. -/
theorem IsCrdDelta2.neg {T : TimeScale} {f : ℝ → ℝ} (hf : T.IsCrdDelta2 f) :
    T.IsCrdDelta2 (fun t ↦ -f t) := by
  have hdd : T.deltaDeriv (fun t ↦ -f t) = fun t ↦ -T.deltaDeriv f t :=
    funext (deltaDeriv_neg T f)
  exact ⟨hf.1.neg, fun h ↦ hdd ▸ (hf.2 h).neg⟩

/-- `IsCrdDelta2` is closed under pointwise subtraction. -/
theorem IsCrdDelta2.sub {T : TimeScale} {f g : ℝ → ℝ}
    (hf : T.IsCrdDelta2 f) (hg : T.IsCrdDelta2 g) :
    T.IsCrdDelta2 (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- `IsCrdDelta2` is closed under left scalar multiplication. -/
theorem IsCrdDelta2.const_mul {T : TimeScale} {f : ℝ → ℝ} (c : ℝ) (hf : T.IsCrdDelta2 f) :
    T.IsCrdDelta2 (fun t ↦ c * f t) := by
  have hdd : T.deltaDeriv (fun t ↦ c * f t) = fun t ↦ c * T.deltaDeriv f t :=
    funext (deltaDeriv_const_mul T c f)
  exact ⟨hf.1.const_mul c, fun h ↦ hdd ▸ (hf.2 h).const_mul c⟩

/-- `IsCrdDelta2` is closed under right scalar multiplication. -/
theorem IsCrdDelta2.mul_const {T : TimeScale} {f : ℝ → ℝ} (hf : T.IsCrdDelta2 f) (c : ℝ) :
    T.IsCrdDelta2 (fun t ↦ f t * c) := by
  simpa only [mul_comm] using hf.const_mul c

/-! #### Specializations to canonical time scales -/

/-- On `TimeScale.real`, right-dense continuity coincides with ordinary continuity on `ℝ`. -/
theorem isRdContinuous_real_iff {f : ℝ → ℝ} : real.IsRdContinuous f ↔ Continuous f := by
  refine ⟨fun hf ↦ continuous_iff_continuousAt.mpr fun t ↦ ?_,
    fun hf ↦ isRdContinuous_of_continuousOn hf.continuousOn⟩
  simpa only [coe_real, continuousWithinAt_univ] using hf.1 t (mem_real t) (sigma_real t)

/-- On the compact interval `[a, b]` (`a ≤ b`), right-dense continuity coincides with
`ContinuousOn f (Set.Icc a b)`. -/
theorem isRdContinuous_iccSpan_iff {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} :
    (iccSpan a b hab).IsRdContinuous f ↔ ContinuousOn f (Set.Icc a b) :=
  ⟨fun hf t ht ↦ hf.1 t ht (sigma_iccSpan_of_mem hab ht),
    fun hf ↦ isRdContinuous_of_continuousOn hf⟩

/-- Every function `f : ℝ → ℝ` is rd-continuous on the uniform grid `step h hh` (`h > 0`). -/
theorem isRdContinuous_step {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) :
    (step h hh).IsRdContinuous f :=
  isRdContinuous_of_continuousOn
    (continuousOn_of_deltaDifferentiableOn_kappa
      fun _ ht ↦ deltaDifferentiableAt_step hh f ((step h hh).kappa_subset ht))

/-- Every function `f : ℝ → ℝ` is rd-continuous on `TimeScale.int`. -/
theorem isRdContinuous_int (f : ℝ → ℝ) : int.IsRdContinuous f :=
  isRdContinuous_step zero_lt_one f

/-! ### 3. Graininess regularity and jump composition -/

private lemma continuousWithinAt_sigma_of_sigma_eq {T : TimeScale} {t : ℝ}
    (ht : t ∈ T) (hσ : T.sigma t = t) : ContinuousWithinAt T.sigma (T : Set ℝ) t := by
  rw [Metric.continuousWithinAt_iff, hσ]
  intro ε hε
  by_cases hne : ((T : Set ℝ) ∩ Set.Ioi t).Nonempty
  · rcases (isRightDense_iff_forall_pos.mp (isRightDense_iff.mpr ⟨ht, hne, hσ⟩)).2 ε hε with
      ⟨r, hrT, htr, hrε⟩
    refine ⟨min ε (r - t), lt_min hε (sub_pos.mpr htr), fun s hsT hd ↦ ?_⟩
    rw [Real.dist_eq] at hd ⊢
    rcases lt_or_ge s t with hst | hts
    · have h1 : s ≤ T.sigma s := T.le_sigma s
      have h2 : T.sigma s ≤ t := T.sigma_le_of_lt ht hst
      have hdε : |s - t| < ε := hd.trans_le (min_le_left _ _)
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hdε).1], by linarith⟩
    · have hsr : s < r := by linarith [(abs_lt.mp (hd.trans_le (min_le_right _ _))).2]
      have h1 : t ≤ T.sigma s := hts.trans (T.le_sigma s)
      have h2 : T.sigma s ≤ r := T.sigma_le_of_lt hrT hsr
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · refine ⟨ε, hε, fun s hsT hd ↦ ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have hst : s ≤ t := not_lt.mp fun hts ↦ hne ⟨s, hsT, hts⟩
    have h1 : s ≤ T.sigma s := T.le_sigma s
    have h2 : T.sigma s ≤ t := hσ ▸ T.sigma_mono hst
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hd).1], by linarith⟩

private lemma tendsto_sigma_left {T : TimeScale} {t : ℝ} (ht : t ∈ T) :
    Filter.Tendsto T.sigma (nhdsWithin t ((T : Set ℝ) ∩ Set.Iio t))
      (nhdsWithin t (T : Set ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦
    ⟨ε, hε, fun s ⟨hsT, hst⟩ hd ↦ ?_⟩,
    eventually_nhdsWithin_of_forall fun s hs ↦ T.sigma_mem hs.1⟩
  rw [Real.dist_eq] at hd ⊢
  have h1 : s ≤ T.sigma s := T.le_sigma s
  have h2 : T.sigma s ≤ t := T.sigma_le_of_lt ht hst
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hd).1], by linarith⟩

/-- The forward jump operator `T.sigma` is rd-continuous on every time scale `T`. -/
theorem isRdContinuous_sigma (T : TimeScale) : T.IsRdContinuous T.sigma :=
  ⟨fun _ ht hσ ↦ continuousWithinAt_sigma_of_sigma_eq ht hσ,
   fun t ht _ ↦ ⟨t, (tendsto_sigma_left ht).mono_right nhdsWithin_le_nhds⟩⟩

/-- The forward graininess function `T.mu` is rd-continuous on every time scale `T`. -/
theorem isRdContinuous_mu (T : TimeScale) : T.IsRdContinuous T.mu := by
  have heq : T.mu = fun t ↦ T.sigma t - t := funext T.mu_def
  exact heq ▸ (isRdContinuous_sigma T).sub (isRdContinuous_id T)

private lemma sigma_hybrid_of_mem_Ico {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    hybrid.sigma s = s := by
  refine le_antisymm ?_ (hybrid.le_sigma s)
  by_contra! hlt
  let u := min 1 ((s + hybrid.sigma s) / 2)
  have hu : u ∈ hybrid := Or.inl ⟨le_min (by linarith) (by linarith), min_le_left _ _⟩
  have hle := sigma_le_of_lt hu (lt_min hs1 (by linarith))
  linarith [min_le_right 1 ((s + hybrid.sigma s) / 2)]

private lemma not_continuousWithinAt_mu_hybrid_icc_one :
    ¬ ContinuousWithinAt hybrid.mu (hybrid.icc 0 1) 1 := by
  intro hc
  rcases Metric.continuousWithinAt_iff.mp hc (1 / 2) (by norm_num) with ⟨δ, hδ, hb⟩
  let s := max 0 (1 - δ / 2)
  have hs_lt : s < 1 := max_lt zero_lt_one (by linarith)
  have hs_icc : s ∈ hybrid.icc 0 1 := mem_icc_iff.mpr
    ⟨Or.inl ⟨le_max_left _ _, hs_lt.le⟩, le_max_left _ _, hs_lt.le⟩
  have hs_dist : dist s 1 < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right 0 (1 - δ / 2)], by linarith⟩
  have hmu_s : hybrid.mu s = 0 :=
    mu_eq_zero_iff.mpr (sigma_hybrid_of_mem_Ico (le_max_left _ _) hs_lt)
  have hd := hb hs_icc hs_dist
  rw [hmu_s, mu_hybrid_one, Real.dist_eq] at hd
  norm_num at hd

/-- On `TimeScale.hybrid = [0, 1] ∪ [2, 3]`, the graininess `hybrid.mu` is not continuous within
`hybrid` at the left-dense right-scattered interface `t = 1`. -/
theorem not_continuousWithinAt_mu_hybrid_one :
    ¬ ContinuousWithinAt hybrid.mu (hybrid : Set ℝ) 1 :=
  fun hc ↦ not_continuousWithinAt_mu_hybrid_icc_one (hc.mono (hybrid.icc_subset 0 1))

/-- If `f` is continuous on `T`, then the forward-jump composition `t ↦ f (T.sigma t)` is
rd-continuous on `T`. -/
theorem isRdContinuous_comp_sigma_of_continuousOn {T : TimeScale} {f : ℝ → ℝ}
    (hf : ContinuousOn f (T : Set ℝ)) : T.IsRdContinuous (fun t ↦ f (T.sigma t)) :=
  ⟨fun t ht hσ ↦ (hf (T.sigma t) (T.sigma_mem ht)).comp
      (continuousWithinAt_sigma_of_sigma_eq ht hσ) fun _ hs ↦ T.sigma_mem hs,
   fun t ht _ ↦ ⟨f t, Filter.Tendsto.comp (hf t ht) (tendsto_sigma_left ht)⟩⟩

/-- `IsCrdDelta` is closed under pointwise multiplication on any time scale `T`. -/
theorem IsCrdDelta.mul {T : TimeScale} {f g : ℝ → ℝ}
    (hf : T.IsCrdDelta f) (hg : T.IsCrdDelta g) :
    T.IsCrdDelta (fun t ↦ f t * g t) := by
  have hfσ : T.IsRdContinuous (fun t ↦ f (T.sigma t)) :=
    isRdContinuous_comp_sigma_of_continuousOn hf.continuousOn
  have heq : ∀ t ∈ T.kappa, T.deltaDeriv (fun t ↦ f t * g t) t =
      T.deltaDeriv f t * g t + f (T.sigma t) * T.deltaDeriv g t :=
    fun t ht ↦ deltaDeriv_mul ht (hf.1 t ht) (hg.1 t ht)
  refine ⟨fun t ht ↦ (hf.1 t ht).mul (hg.1 t ht),
    fun t ht hσ ↦ ?_, fun t ht hld ↦ ?_⟩
  · have hc_sum : ContinuousWithinAt
        (fun x ↦ T.deltaDeriv f x * g x + f (T.sigma x) * T.deltaDeriv g x) T.kappa t :=
      ((hf.2.1 t ht hσ).mul ((hg.continuousOn t (T.kappa_subset ht)).mono T.kappa_subset)).add
        (((hfσ.1 t (T.kappa_subset ht) hσ).mono T.kappa_subset).mul (hg.2.1 t ht hσ))
    exact hc_sum.congr heq (heq t ht)
  · rcases hf.2.2 t ht hld with ⟨Lf, hLf⟩
    rcases hg.2.2 t ht hld with ⟨Lg, hLg⟩
    rcases hfσ.2 t (T.kappa_subset ht) hld with ⟨Lσ, hLσ⟩
    have hLσ' : Filter.Tendsto (fun x ↦ f (T.sigma x))
        (nhdsWithin t (T.kappa ∩ Set.Iio t)) (nhds Lσ) := by
      rwa [kappa_inter_Iio_eq (T.kappa_subset ht)]
    have hg_left : Filter.Tendsto g (nhdsWithin t (T.kappa ∩ Set.Iio t)) (nhds (g t)) :=
      (hg.continuousOn t (T.kappa_subset ht)).mono
        (inter_subset_left.trans T.kappa_subset)
    exact ⟨Lf * g t + Lσ * Lg, ((hLf.mul hg_left).add (hLσ'.mul hLg)).congr'
      (eventually_nhdsWithin_of_forall fun s hs ↦ (heq s hs.1).symm)⟩

/-! ### 4. Global clamping extension, subinterval restriction, and compact boundedness -/

/-- Clamping extension of `f` outside `[a, b]` by constant endpoint values `f a` on `(-∞, a)` and
`f b` on `(b, ∞)`. -/
@[expose] noncomputable def clamp (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < a then f a else if b < t then f b else f t

/-- Explicit unfolding of `TimeScale.clamp`. -/
theorem clamp_def (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    clamp a b f t = if t < a then f a else if b < t then f b else f t := rfl

/-- On `(-∞, a)`, `clamp a b f` takes the constant value `f a`. -/
theorem clamp_of_lt_left {a b : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : t < a) :
    clamp a b f t = f a := by simp [clamp_def, ht]

/-- For `a ≤ b`, on `(b, ∞)`, `clamp a b f` takes the constant value `f b`. -/
theorem clamp_of_gt_right {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {t : ℝ} (ht : b < t) :
    clamp a b f t = f b := by
  have hna : ¬ t < a := not_lt.mpr (hab.trans ht.le)
  simp [clamp_def, hna, ht]

@[simp] theorem clamp_of_mem_Icc {a b : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Icc a b) :
    clamp a b f t = f t := by
  have hna : ¬ t < a := not_lt.mpr ht.1
  have hnb : ¬ b < t := not_lt.mpr ht.2
  simp [clamp_def, hna, hnb]

/-- `clamp a b f` agrees with `f` everywhere on `T.icc a b`. -/
theorem eqOn_clamp_icc (T : TimeScale) (a b : ℝ) (f : ℝ → ℝ) :
    Set.EqOn (clamp a b f) f (T.icc a b) :=
  fun _ ht ↦ clamp_of_mem_Icc ht.2

private lemma clamp_of_le_left {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) {t : ℝ} (ht : t ≤ a) :
    clamp a b f t = f a := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact clamp_of_lt_left hlt
  · exact clamp_of_mem_Icc ⟨le_rfl, hab⟩

private lemma clamp_of_ge_right {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) {t : ℝ} (ht : b ≤ t) :
    clamp a b f t = f b := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact clamp_of_gt_right hab hlt
  · exact clamp_of_mem_Icc ⟨hab, le_rfl⟩

/-- Global clamping extension: if `f` is rd-continuous on the compact subinterval time scale
`T.subinterval a b ha hb hab`, then `clamp a b f` is rd-continuous on the ambient time scale `T`. -/
theorem isRdContinuous_clamp {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : (T.subinterval a b ha hb hab).IsRdContinuous f) :
    T.IsRdContinuous (clamp a b f) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hconst : clamp a a f = fun _ ↦ f a := funext fun t ↦
      (le_or_gt t a).elim (clamp_of_le_left le_rfl f) (clamp_of_gt_right le_rfl)
    exact hconst ▸ isRdContinuous_const T (f a)
  · let S := T.subinterval a b ha hb hab
    have hc_b : ContinuousWithinAt (clamp a b f) (T : Set ℝ) b := by
      have hfb : ContinuousWithinAt f (T.icc a b) b :=
        hf.1 b (mem_subinterval_iff.mpr ⟨hb, hab, le_rfl⟩)
          (sigma_subinterval_right T a b ha hb hab)
      rw [Metric.continuousWithinAt_iff, clamp_of_mem_Icc ⟨hab, le_rfl⟩]
      intro ε hε
      rcases Metric.continuousWithinAt_iff.mp hfb ε hε with ⟨δ₁, hδ₁, hb₁⟩
      refine ⟨min δ₁ (b - a), lt_min hδ₁ (sub_pos.mpr hab_lt), fun s hsT hd ↦ ?_⟩
      rcases le_or_gt s b with hsb | hbs
      · have has : a ≤ s := by
          linarith [(abs_lt.mp (Real.dist_eq s b ▸ hd.trans_le (min_le_right _ _))).1]
        rw [clamp_of_mem_Icc ⟨has, hsb⟩]
        exact hb₁ (mem_icc_iff.mpr ⟨hsT, has, hsb⟩) (hd.trans_le (min_le_left _ _))
      · rw [clamp_of_ge_right hab f hbs.le, dist_self]; exact hε
    refine ⟨fun t ht hσ ↦ ?_, fun t ht hld ↦ ?_⟩
    · rcases lt_trichotomy t a with hta | rfl | hat
      · exact continuousWithinAt_const.congr_of_eventuallyEq
          (Filter.Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds hta))
            fun s hs ↦ clamp_of_lt_left hs) (clamp_of_lt_left hta)
      · have hσS : S.sigma t = t := by
          rw [sigma_subinterval_of_lt ha hb hab (mem_ico_iff.mpr ⟨ha, le_rfl, hab_lt⟩), hσ]
        have hfa : ContinuousWithinAt f (T.icc t b) t :=
          hf.1 t (mem_subinterval_iff.mpr ⟨ha, le_rfl, hab⟩) hσS
        rw [Metric.continuousWithinAt_iff, clamp_of_mem_Icc ⟨le_rfl, hab⟩]
        intro ε hε
        rcases Metric.continuousWithinAt_iff.mp hfa ε hε with ⟨δ₁, hδ₁, hb₁⟩
        refine ⟨min δ₁ (b - t), lt_min hδ₁ (sub_pos.mpr hab_lt), fun s hsT hd ↦ ?_⟩
        rcases lt_or_ge s t with hst | hts
        · rw [clamp_of_le_left hab f hst.le, dist_self]; exact hε
        · have hsb : s ≤ b := by
            linarith [(abs_lt.mp (Real.dist_eq s t ▸ hd.trans_le (min_le_right _ _))).2]
          rw [clamp_of_mem_Icc ⟨hts, hsb⟩]
          exact hb₁ (mem_icc_iff.mpr ⟨hsT, hts, hsb⟩) (hd.trans_le (min_le_left _ _))
      · obtain htb | rfl | hbt := lt_trichotomy t b
        · have hσS : S.sigma t = t := by
            rw [sigma_subinterval_of_lt ha hb hab (mem_ico_iff.mpr ⟨ht, hat.le, htb⟩), hσ]
          have hft : ContinuousWithinAt f (T.icc a b) t :=
            hf.1 t (mem_subinterval_iff.mpr ⟨ht, hat.le, htb.le⟩) hσS
          have hft' : ContinuousWithinAt (clamp a b f) (T.icc a b) t :=
            hft.congr (fun s hs ↦ clamp_of_mem_Icc hs.2) (clamp_of_mem_Icc ⟨hat.le, htb.le⟩)
          have hnhds : nhdsWithin t (T : Set ℝ) = nhdsWithin t (T.icc a b) :=
            le_antisymm
              ((nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioo_mem_nhds hat htb))).symm.trans_le
                (nhdsWithin_mono t fun s ⟨hsI, hsT⟩ ↦ mem_icc_iff.mpr ⟨hsT, hsI.1.le, hsI.2.le⟩))
              (nhdsWithin_mono t (T.icc_subset a b))
          rwa [ContinuousWithinAt, hnhds]
        · exact hc_b
        · exact continuousWithinAt_const.congr_of_eventuallyEq
            (Filter.Eventually.mono (nhdsWithin_le_nhds (Ioi_mem_nhds hbt))
              fun s hs ↦ clamp_of_gt_right hab hs) (clamp_of_gt_right hab hbt)
    · rcases le_or_gt t a with hta | hat
      · exact ⟨f a, tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun s hs ↦
            (clamp_of_lt_left (hs.2.trans_le hta)).symm)⟩
      · obtain htb | rfl | hbt := lt_trichotomy t b
        · have hldS : S.IsLeftDense t := by
            refine isLeftDense_iff_forall_pos.mpr
              ⟨mem_subinterval_iff.mpr ⟨ht, hat.le, htb.le⟩, fun δ hδ ↦ ?_⟩
            rcases (isLeftDense_iff_forall_pos.mp hld).2 (min δ (t - a))
                (lt_min hδ (sub_pos.mpr hat)) with ⟨s, hsT, hds, hst⟩
            refine ⟨s, mem_subinterval_iff.mpr ⟨hsT, ?_, hst.le.trans htb.le⟩,
              by linarith [min_le_left δ (t - a)], hst⟩
            linarith [min_le_right δ (t - a)]
          rcases hf.2 t (mem_subinterval_iff.mpr ⟨ht, hat.le, htb.le⟩) hldS with ⟨L, hL⟩
          have hnhds : nhdsWithin t ((T : Set ℝ) ∩ Set.Iio t) =
              nhdsWithin t (T.icc a b ∩ Set.Iio t) :=
            le_antisymm
              ((nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioo_mem_nhds hat htb))).symm.trans_le
                (nhdsWithin_mono t fun s ⟨hsI, hsT, hst⟩ ↦
                  ⟨mem_icc_iff.mpr ⟨hsT, hsI.1.le, hsI.2.le⟩, hst⟩))
              (nhdsWithin_mono t (inter_subset_inter_left _ (T.icc_subset a b)))
          exact ⟨L, hnhds ▸ hL.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
            (clamp_of_mem_Icc hs.1.2).symm)⟩
        · exact ⟨clamp a t f t, hc_b.mono inter_subset_left⟩
        · exact ⟨f b, tendsto_const_nhds.congr'
            (Filter.Eventually.mono (nhdsWithin_le_nhds (Ioi_mem_nhds hbt))
              fun s hs ↦ (clamp_of_gt_right hab hs).symm)⟩

private lemma isLeftDense_of_subinterval {T : TimeScale} {a b : ℝ}
    {ha : a ∈ T} {hb : b ∈ T} {hab : a ≤ b} {t : ℝ}
    (hld : (T.subinterval a b ha hb hab).IsLeftDense t) : T.IsLeftDense t := by
  rcases isLeftDense_iff_forall_pos.mp hld with ⟨ht, hp⟩
  refine isLeftDense_iff_forall_pos.mpr ⟨(mem_subinterval_iff.mp ht).1, fun δ hδ ↦ ?_⟩
  rcases hp δ hδ with ⟨s, hsS, hds, hst⟩
  exact ⟨s, (mem_subinterval_iff.mp hsS).1, hds, hst⟩

/-- On the half-open subinterval `T.ico a b`, rd-continuity on `T` implies relative continuity
within `T.icc a b` at every `t ∈ T.ico a b` with `(T.subinterval a b ha hb hab).sigma t = t`. -/
theorem IsRdContinuous.continuousWithinAt_subinterval_of_lt {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {f : ℝ → ℝ} (hf : T.IsRdContinuous f)
    {t : ℝ} (ht : t ∈ T.ico a b) (hσ : (T.subinterval a b ha hb hab).sigma t = t) :
    ContinuousWithinAt f (T.icc a b) t := by
  rw [sigma_subinterval_of_lt ha hb hab ht] at hσ
  exact (hf.1 t (mem_ico_iff.mp ht).1 hσ).mono (T.icc_subset a b)

/-- Sharp subinterval restriction: `T.IsRdContinuous f` restricts to rd-continuity on
`T.subinterval a b ha hb hab` whenever `T.sigma b = b` or `b` is not left-dense in
`T.subinterval a b ha hb hab`. -/
theorem IsRdContinuous.subinterval {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {f : ℝ → ℝ} (hf : T.IsRdContinuous f)
    (hb_reg : T.sigma b = b ∨ ¬ (T.subinterval a b ha hb hab).IsLeftDense b) :
    (T.subinterval a b ha hb hab).IsRdContinuous f := by
  refine ⟨fun t ht hσ ↦ ?_, fun t ht hldS ↦ ?_⟩
  · rcases mem_subinterval_iff.mp ht with ⟨htT, hat, htb⟩
    rcases lt_or_eq_of_le htb with hlt | rfl
    · exact hf.continuousWithinAt_subinterval_of_lt ha hb hab
        (mem_ico_iff.mpr ⟨htT, hat, hlt⟩) hσ
    · rcases hb_reg with hσb | hnld
      · exact (hf.1 t hb hσb).mono (T.icc_subset a t)
      · refine continuousWithinAt_of_notMem_kappa ht fun hκ ↦ ?_
        rcases (mem_kappa_iff.mp hκ).2 with ⟨s, hsS, hts⟩ | hld
        · exact hts.not_ge (mem_subinterval_iff.mp hsS).2.2
        · exact hnld hld
  · rcases hf.2 t (mem_subinterval_iff.mp ht).1 (isLeftDense_of_subinterval hldS) with ⟨L, hL⟩
    exact ⟨L, hL.mono_left (nhdsWithin_mono t (inter_subset_inter_left _ (T.icc_subset a b)))⟩

/-- Sharpness of `IsRdContinuous.subinterval`: on `hybrid = [0, 1] ∪ [2, 3]`, `hybrid.mu` is
rd-continuous on `hybrid`, yet its restriction to `[0, 1]_hybrid` fails to be rd-continuous because
`b = 1` is simultaneously left-dense in `[0, 1]_hybrid` and right-scattered in `hybrid`. -/
theorem not_isRdContinuous_subinterval_mu_hybrid :
    ¬ (hybrid.subinterval 0 1 (Or.inl ⟨le_rfl, zero_le_one⟩)
        one_mem_hybrid zero_le_one).IsRdContinuous hybrid.mu :=
  fun hrd ↦ not_continuousWithinAt_mu_hybrid_icc_one
    (hrd.1 1 (mem_subinterval_iff.mpr ⟨one_mem_hybrid, zero_le_one, le_rfl⟩)
      (sigma_subinterval_right hybrid 0 1 (Or.inl ⟨le_rfl, zero_le_one⟩)
        one_mem_hybrid zero_le_one))

private lemma exists_isRdContinuous_subinterval_eq_of_ne_right {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {d : ℝ → ℝ}
    (hc_lt : ∀ t ∈ T.ico a b,
      (T.subinterval a b ha hb hab).sigma t = t → ContinuousWithinAt d (T.icc a b) t)
    (hld_lt : ∀ t ∈ T.ico a b, (T.subinterval a b ha hb hab).IsLeftDense t →
      ∃ L : ℝ, Filter.Tendsto d (nhdsWithin t (T.icc a b ∩ Set.Iio t)) (nhds L))
    (hlim_b : (T.subinterval a b ha hb hab).IsLeftDense b →
      ∃ L : ℝ, Filter.Tendsto d (nhdsWithin b (T.icc a b ∩ Set.Iio b)) (nhds L)) :
    ∃ d₁ : ℝ → ℝ, (T.subinterval a b ha hb hab).IsRdContinuous d₁ ∧ ∀ t ≠ b, d₁ t = d t := by
  let S := T.subinterval a b ha hb hab
  by_cases hldb : S.IsLeftDense b
  · rcases hlim_b hldb with ⟨L, hL⟩
    refine ⟨Function.update d b L, ⟨fun t ht hσS ↦ ?_, fun t ht hldS ↦ ?_⟩,
      fun t ht ↦ Function.update_of_ne ht L d⟩
    · rcases mem_subinterval_iff.mp ht with ⟨htT, hat, htb⟩
      rcases lt_or_eq_of_le htb with hlt | rfl
      · have hc := hc_lt t (mem_ico_iff.mpr ⟨htT, hat, hlt⟩) hσS
        have hev : Function.update d b L =ᶠ[nhdsWithin t (T.icc a b)] d :=
          Filter.Eventually.mono (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hlt.ne))
            fun s hs ↦ Function.update_of_ne hs L d
        exact hc.congr_of_eventuallyEq hev (Function.update_of_ne hlt.ne L d)
      · rw [Metric.continuousWithinAt_iff]
        intro ε hε
        rcases Metric.tendsto_nhdsWithin_nhds.mp hL ε hε with ⟨δ, hδ, hbδ⟩
        refine ⟨δ, hδ, fun s hsI hd ↦ ?_⟩
        rcases lt_or_eq_of_le (mem_icc_iff.mp hsI).2.2 with hsb | rfl
        · simpa [Function.update_of_ne hsb.ne] using hbδ ⟨hsI, hsb⟩ hd
        · simp [hε]
    · rcases mem_subinterval_iff.mp ht with ⟨htT, hat, htb⟩
      rcases lt_or_eq_of_le htb with hlt | rfl
      · rcases hld_lt t (mem_ico_iff.mpr ⟨htT, hat, hlt⟩) hldS with ⟨Lt, hLt⟩
        exact ⟨Lt, hLt.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
          (Function.update_of_ne (hs.2.trans hlt).ne L d).symm)⟩
      · exact ⟨L, hL.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
          (Function.update_of_ne hs.2.ne L d).symm)⟩
  · refine ⟨d, ⟨fun t ht hσS ↦ ?_, fun t ht hldS ↦ ?_⟩, fun _ _ ↦ rfl⟩
    · rcases mem_subinterval_iff.mp ht with ⟨htT, hat, htb⟩
      rcases lt_or_eq_of_le htb with hlt | rfl
      · exact hc_lt t (mem_ico_iff.mpr ⟨htT, hat, hlt⟩) hσS
      · refine continuousWithinAt_of_notMem_kappa ht fun hκ ↦ ?_
        rcases (mem_kappa_iff.mp hκ).2 with ⟨s, hsS, hts⟩ | hld
        · exact hts.not_ge (mem_subinterval_iff.mp hsS).2.2
        · exact hldb hld
    · rcases mem_subinterval_iff.mp ht with ⟨htT, hat, htb⟩
      rcases lt_or_eq_of_le htb with hlt | rfl
      · exact hld_lt t (mem_ico_iff.mpr ⟨htT, hat, hlt⟩) hldS
      · exact (hldb hldS).elim

/-- For any `F ∈ C_rd^Δ(𝕋)` and `a, b ∈ T` with `a ≤ b`, there exists a globally rd-continuous
function `g` on `T` agreeing with `T.deltaDeriv F` on the half-open subinterval `T.ico a b`. -/
theorem IsCrdDelta.exists_isRdContinuous_eqOn_ico {T : TimeScale} {F : ℝ → ℝ}
    (hF : T.IsCrdDelta F) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) :
    ∃ g : ℝ → ℝ, T.IsRdContinuous g ∧ Set.EqOn g (T.deltaDeriv F) (T.ico a b) := by
  let d := T.deltaDeriv F
  rcases exists_isRdContinuous_subinterval_eq_of_ne_right (d := d) ha hb hab
      (fun t ht hσS ↦ by
        rw [sigma_subinterval_of_lt ha hb hab ht] at hσS
        have htκ : t ∈ T.kappa :=
          mem_kappa_of_lt (mem_ico_iff.mp ht).1 hb (mem_ico_iff.mp ht).2.2
        have hmem : Set.Iio b ∈ nhdsWithin t (T.icc a b) :=
          nhdsWithin_le_nhds (Iio_mem_nhds (mem_ico_iff.mp ht).2.2)
        have hsub : Set.Iio b ∩ T.icc a b ⊆ T.kappa :=
          fun s ⟨hsb, hsI⟩ ↦ mem_kappa_of_lt (mem_icc_iff.mp hsI).1 hb hsb
        have hle : nhdsWithin t (T.icc a b) ≤ nhdsWithin t T.kappa :=
          (nhdsWithin_inter_of_mem hmem).symm.trans_le (nhdsWithin_mono t hsub)
        exact (hF.2.1 t htκ hσS).mono_of_mem_nhdsWithin (hle self_mem_nhdsWithin))
      (fun t ht hldS ↦ by
        have htκ : t ∈ T.kappa :=
          mem_kappa_of_lt (mem_ico_iff.mp ht).1 hb (mem_ico_iff.mp ht).2.2
        rcases hF.2.2 t htκ (isLeftDense_of_subinterval hldS) with ⟨L, hL⟩
        exact ⟨L, hL.mono_left (nhdsWithin_mono t fun s ⟨hsI, hst⟩ ↦
          ⟨mem_kappa_of_lt (mem_icc_iff.mp hsI).1 (mem_ico_iff.mp ht).1 hst, hst⟩)⟩)
      (fun hldb ↦ by
        have hldbT := isLeftDense_of_subinterval hldb
        rcases hF.2.2 b (mem_kappa_iff.mpr ⟨hb, Or.inr hldbT⟩) hldbT with ⟨L, hL⟩
        exact ⟨L, hL.mono_left (nhdsWithin_mono b fun s ⟨hsI, hsb⟩ ↦
          ⟨mem_kappa_of_lt (mem_icc_iff.mp hsI).1 hb hsb, hsb⟩)⟩) with
    ⟨d₁, hd₁, heq⟩
  exact ⟨clamp a b d₁, isRdContinuous_clamp ha hb hab hd₁, fun s hs ↦ by
    rw [clamp_of_mem_Icc ⟨(mem_ico_iff.mp hs).2.1, (mem_ico_iff.mp hs).2.2.le⟩]
    exact heq s (mem_ico_iff.mp hs).2.2.ne⟩

/-! #### Boundedness on compact time-scale intervals and compact time scales -/

/-- Every rd-continuous function `f` on a compact time scale `T` is globally bounded on `T`. -/
theorem IsRdContinuous.exists_abs_le_of_isCompact {T : TimeScale} (hc : IsCompact (T : Set ℝ))
    {f : ℝ → ℝ} (hf : T.IsRdContinuous f) : ∃ M ≥ 0, ∀ t ∈ T, |f t| ≤ M := by
  have ha : sInf (T : Set ℝ) ∈ T := T.isClosed.csInf_mem T.nonempty hc.bddBelow
  have hb : sSup (T : Set ℝ) ∈ T := T.isClosed.csSup_mem T.nonempty hc.bddAbove
  rcases hf.toTimeScale.exists_bound_on_Icc ha hb with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hmem : t ∈ _root_.TimeScale.Icc T (sInf (T : Set ℝ)) (sSup (T : Set ℝ)) :=
    ⟨⟨csInf_le hc.bddBelow ht, le_csSup hc.bddAbove ht⟩, ht⟩
  simpa only [Real.norm_eq_abs] using (hC t hmem).trans (le_max_left _ _)

/-- Every rd-continuous function `f` on the compact subinterval time scale
`T.subinterval a b ha hb hab` is bounded on `T.icc a b`. -/
theorem IsRdContinuous.exists_abs_le_subinterval {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : (T.subinterval a b ha hb hab).IsRdContinuous f) :
    ∃ M ≥ 0, ∀ t ∈ T.icc a b, |f t| ≤ M :=
  hf.exists_abs_le_of_isCompact (T.isCompact_icc a b)

/-- Every rd-continuous function `f` on `T` is bounded on every compact time-scale interval
`T.icc a b` (`a, b ∈ T`, `a ≤ b`). -/
theorem IsRdContinuous.exists_abs_le_icc {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {f : ℝ → ℝ} (hf : T.IsRdContinuous f) :
    ∃ M ≥ 0, ∀ t ∈ T.icc a b, |f t| ≤ M := by
  have _ := hab
  rcases hf.toTimeScale.exists_bound_on_Icc ha hb with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hmem : t ∈ _root_.TimeScale.Icc T a b := ⟨⟨ht.2.1, ht.2.2⟩, ht.1⟩
  simpa only [Real.norm_eq_abs] using (hC t hmem).trans (le_max_left _ _)

end PaperLib.Analysis.TimeScale
