/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.BoundedVariation.TotalVariation
public import TauCeti.Analysis.BoundedVariation.Perimeter
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Multiplication
import TauCeti.Analysis.BoundedVariation.Poincare
import TauCeti.Analysis.BoundedVariation.Sobolev.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Radially Decreasing Comparison and Annulus Exhaustion for Total Variation

Tools for distributional total variation (`TauCeti.totalVariationOn`) and De Giorgi perimeter
(`TauCeti.perimeter`) on finite-dimensional real inner product spaces with an additive Haar measure:
1. Open annuli (`TauCeti.openAnnulus`) and open exteriors (`TauCeti.openExterior`), connectedness
   of open annuli in dimension `d ≥ 2`, and ball perimeter in open exteriors.
2. Radially decreasing comparison (`TauCeti.totalVariationOn_le_of_radially_decreasing`,
   `TauCeti.totalVariationOn_openExterior_le_of_radially_decreasing`).
3. Annulus exhaustion in dimension `d ≥ 2`
   (`TauCeti.locallyIntegrable_and_totalVariationOn_le_of_annulus_exhaustion`).
4. Sharpness in dimension `1` (`TauCeti.not_annulus_exhaustion_dim_one`).

## References

* Emanuel Carneiro, Julian Weigt, *On the variation and asymptotics of maximal functions*,
  arXiv:2610.18544 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Module Set Filter TopologicalSpace TestFunction
open scoped ENNReal NNReal ContDiff Distributions Topology Pointwise

/-! ### Open annuli and open exteriors -/

section Opens

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The open annulus `{x : E | a < ‖x‖ ∧ ‖x‖ < b}` centered at the origin. -/
def openAnnulus (a b : ℝ) : Opens E :=
  ⟨{x : E | a < ‖x‖ ∧ ‖x‖ < b},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

/-- Unfolding lemma for the underlying set of `TauCeti.openAnnulus`. -/
theorem openAnnulus_def (a b : ℝ) :
    (openAnnulus (E := E) a b : Set E) = {x : E | a < ‖x‖ ∧ ‖x‖ < b} := (rfl)

@[simp]
theorem mem_openAnnulus {a b : ℝ} {x : E} : x ∈ openAnnulus a b ↔ a < ‖x‖ ∧ ‖x‖ < b := Iff.rfl

/-- `TauCeti.openAnnulus` is antitone in the inner radius and monotone in the outer radius. -/
theorem openAnnulus_mono {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    openAnnulus (E := E) a₁ b₁ ≤ openAnnulus a₂ b₂ :=
  fun _ hx ↦ ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩

/-- An open annulus with `b ≤ a` is empty. -/
theorem openAnnulus_eq_bot {a b : ℝ} (h : b ≤ a) : openAnnulus (E := E) a b = ⊥ := by
  ext x; simp only [SetLike.mem_coe, mem_openAnnulus, Opens.coe_bot, mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2⟩; linarith

/-- The open exterior `{x : E | r < ‖x‖}` of the closed ball of radius `r` centered at `0`. -/
def openExterior (r : ℝ) : Opens E :=
  ⟨{x : E | r < ‖x‖}, isOpen_lt continuous_const continuous_norm⟩

/-- Unfolding lemma for the underlying set of `TauCeti.openExterior`. -/
theorem openExterior_def (r : ℝ) : (openExterior (E := E) r : Set E) = {x : E | r < ‖x‖} := (rfl)

@[simp]
theorem mem_openExterior {r : ℝ} {x : E} : x ∈ openExterior r ↔ r < ‖x‖ := Iff.rfl

/-- `TauCeti.openExterior` is antitone in the radius. -/
theorem openExterior_anti {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    openExterior (E := E) r₂ ≤ openExterior r₁ := fun _ hx ↦ h.trans_lt hx

/-- For negative radius, the open exterior is the whole space. -/
theorem openExterior_eq_top {r : ℝ} (hr : r < 0) : openExterior (E := E) r = ⊤ := by
  ext x; simp [hr.trans_le (norm_nonneg x)]

end Opens

section ConnectedAnnulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem isConnected_norm_preimage (hd : 2 ≤ finrank ℝ E) {I : Set ℝ}
    (hI : IsConnected I) (hIpos : ∀ t ∈ I, 0 < t) : IsConnected {x : E | ‖x‖ ∈ I} := by
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]; exact_mod_cast (show 1 < finrank ℝ E by omega)
  have himg : (fun p : ℝ × E ↦ p.1 • p.2) '' (I ×ˢ sphere (0 : E) 1) = {x : E | ‖x‖ ∈ I} := by
    ext x; simp only [mem_image, mem_prod, mem_sphere_zero_iff_norm, Prod.exists, mem_ofPred_eq]
    refine ⟨fun ⟨t, v, ⟨ht, hv⟩, h⟩ ↦ ?_, fun hxI ↦ ?_⟩
    · subst h; rwa [norm_smul, Real.norm_of_nonneg (hIpos t ht).le, hv, mul_one]
    · have hx : 0 < ‖x‖ := hIpos ‖x‖ hxI
      exact ⟨‖x‖, ‖x‖⁻¹ • x, ⟨hxI, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx.le),
        inv_mul_cancel₀ hx.ne']⟩, smul_inv_smul₀ hx.ne' x⟩
  rw [← himg]
  exact (hI.prod (isConnected_sphere hrank 0 zero_le_one)).image _
    (continuous_fst.smul continuous_snd).continuousOn

/-- In dimension at least `2`, every nonempty open annulus `A(a, b)` with `0 ≤ a < b` is
connected. -/
theorem isConnected_openAnnulus (hd : 2 ≤ finrank ℝ E) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsConnected (openAnnulus (E := E) a b : Set E) :=
  isConnected_norm_preimage hd (isConnected_Ioo hab) fun _ ht ↦ ha.trans_lt ht.1

end ConnectedAnnulus

/-! ### Radially decreasing comparison -/

section RadiallyDecreasingHelpers

private theorem eventually_norm_gt_of_cocompact {E : Type*} [NormedAddCommGroup E]
    {P : E → Prop} (hP : ∀ᶠ x in cocompact E, P x) : ∃ M : ℝ, ∀ x : E, M < ‖x‖ → P x := by
  obtain ⟨K, hK, hKP⟩ := hasBasis_cocompact.eventually_iff.1 hP
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : E)
  exact ⟨M, fun x hx ↦ hKP fun hxK ↦ not_lt.2 (mem_closedBall_zero_iff.1 (hM hxK)) hx⟩

end RadiallyDecreasingHelpers

section RadiallyDecreasing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Monotonicity of ball perimeters.** The perimeter of a ball in the whole space is monotone
in its radius. -/
theorem perimeter_ball_mono {c : E} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    perimeter μ ⊤ (ball c r₁) ≤ perimeter μ ⊤ (ball c r₂) := by
  rcases le_or_gt r₁ 0 with hr₁ | hr₁
  · rw [ball_eq_empty.2 hr₁, perimeter_empty]; exact bot_le
  · rw [perimeter_ball hr₁, perimeter_ball (hr₁.trans_le h)]; gcongr

omit [μ.IsAddHaarMeasure] in
/-- A ball of radius at most `R₀` is disjoint from `openExterior R₀`, so its perimeter there is
zero. -/
theorem perimeter_openExterior_ball_of_le {R₀ r : ℝ} (h : r ≤ R₀) :
    perimeter μ (openExterior R₀) (ball 0 r) = 0 := by
  rw [perimeter_congr_of_inter_eq (t := ∅) (by
    ext x; simp only [mem_inter_iff, mem_ball_zero_iff, SetLike.mem_coe, mem_openExterior,
      empty_inter, mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun hx ↦ hx.le.trans h), perimeter_empty]

/-- A ball of radius strictly larger than `R₀` has the same perimeter in `openExterior R₀` as in
the whole space. -/
theorem perimeter_openExterior_ball_of_lt {R₀ r : ℝ} (h : R₀ < r) :
    perimeter μ (openExterior R₀) (ball 0 r) = perimeter μ ⊤ (ball 0 r) := by
  refine le_antisymm (perimeter_mono le_top) ?_
  let V : Opens E := ⟨ball 0 r, isOpen_ball⟩
  have hcover : openExterior (E := E) R₀ ⊔ V = ⊤ := by
    ext x; simp only [Opens.coe_sup, Opens.coe_top, mem_union, SetLike.mem_coe, mem_openExterior,
      Opens.coe_mk, mem_ball_zero_iff, mem_univ, iff_true, V]
    exact (lt_or_ge ‖x‖ r).elim Or.inr fun hx ↦ Or.inl (h.trans_le hx)
  have hV0 : perimeter μ V (ball 0 r) = 0 := by
    rw [perimeter_congr_of_inter_eq (by simp [V] : ball (0 : E) r ∩ (V : Set E) = univ ∩ V),
      perimeter_univ]
  have hind : ((ball (0 : E) r).indicator fun _ ↦ (1 : ℝ)) = (ball (0 : E) r).indicator 1 := rfl
  rw [← hcover, perimeter_def]
  exact (totalVariationOn_sup_le
    (((locallyIntegrable_const (1 : ℝ)).indicator measurableSet_ball).locallyIntegrableOn _)).trans
    (by rw [hind, ← perimeter_def, ← perimeter_def, hV0, add_zero])

/-- The perimeter of an origin-centered ball in an open exterior `openExterior R₀` is monotone in
the radius. -/
theorem perimeter_openExterior_ball_mono {R₀ r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    perimeter μ (openExterior R₀) (ball 0 r₁) ≤ perimeter μ (openExterior R₀) (ball 0 r₂) := by
  rcases le_or_gt r₁ R₀ with hr₁ | hr₁
  · rw [perimeter_openExterior_ball_of_le hr₁]; exact bot_le
  · rw [perimeter_openExterior_ball_of_lt hr₁, perimeter_openExterior_ball_of_lt (hr₁.trans_le h)]
    exact perimeter_ball_mono h

private theorem locallyIntegrableOn_openExterior_of_radially_decreasing {R₀ : ℝ} {f : E → ℝ}
    (hf_nonneg : ∀ x ∈ openExterior R₀, 0 ≤ f x)
    (hf_rad : ∀ x ∈ openExterior R₀, ∀ y ∈ openExterior R₀, ‖x‖ ≤ ‖y‖ → f y ≤ f x) :
    LocallyIntegrableOn f (openExterior (E := E) R₀ : Set E) μ := by
  set Ω : Set E := (openExterior (E := E) R₀ : Set E)
  have hΩmeas : MeasurableSet Ω := (openExterior R₀).isOpen.measurableSet
  have hmeas_inter (t : ℝ) : MeasurableSet ({x : E | t < f x} ∩ Ω) := by
    set S := {x : E | t < f x} ∩ Ω
    rcases S.eq_empty_or_nonempty with hS | hSne
    · rw [hS]; exact MeasurableSet.empty
    by_cases hbdd : BddAbove (norm '' S)
    · set R := sSup (norm '' S)
      have hsub₁ : ball (0 : E) R ∩ Ω ⊆ S := fun x ⟨hxR, hxΩ⟩ ↦ by
        obtain ⟨_, ⟨y, hyS, rfl⟩, hxy⟩ :=
          (lt_csSup_iff hbdd (hSne.image norm)).1 (mem_ball_zero_iff.1 hxR)
        exact ⟨hyS.1.trans_le (hf_rad x hxΩ y hyS.2 hxy.le), hxΩ⟩
      have hsub₂ : S ⊆ closedBall (0 : E) R ∩ Ω := fun x hxS ↦
        ⟨mem_closedBall_zero_iff.2 (le_csSup hbdd ⟨x, hxS, rfl⟩), hxS.2⟩
      by_cases hsph : ∃ y ∈ S, ‖y‖ = R
      · obtain ⟨y, hyS, hyR⟩ := hsph
        rw [show S = closedBall (0 : E) R ∩ Ω from Subset.antisymm hsub₂ fun x ⟨hxR, hxΩ⟩ ↦
          ⟨hyS.1.trans_le (hf_rad x hxΩ y hyS.2
            ((mem_closedBall_zero_iff.1 hxR).trans hyR.symm.le)), hxΩ⟩]
        exact measurableSet_closedBall.inter hΩmeas
      · push Not at hsph
        rw [show S = ball (0 : E) R ∩ Ω from Subset.antisymm (fun x hxS ↦ ⟨mem_ball_zero_iff.2
          (lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hsub₂ hxS).1) (hsph x hxS)), hxS.2⟩) hsub₁]
        exact measurableSet_ball.inter hΩmeas
    · rw [show S = Ω from Subset.antisymm inter_subset_right fun x hxΩ ↦ by
        have hnot : ¬ ∀ r ∈ norm '' S, r ≤ ‖x‖ := fun h ↦ hbdd ⟨‖x‖, h⟩
        push Not at hnot; obtain ⟨_, ⟨y, hyS, rfl⟩, hxy⟩ := hnot
        exact ⟨hyS.1.trans_le (hf_rad x hxΩ y hyS.2 hxy.le), hxΩ⟩]
      exact hΩmeas
  have hind_meas : Measurable (Ω.indicator f) := measurable_of_Ioi fun t ↦ by
    rw [show Ω.indicator f ⁻¹' Ioi t =
        if 0 ≤ t then {x : E | t < f x} ∩ Ω else ({x : E | t < f x} ∩ Ω) ∪ Ωᶜ by
      ext x; split_ifs with ht <;> (by_cases hx : x ∈ Ω <;> simp [hx, ht, not_le.1])]
    split_ifs <;> [exact hmeas_inter t; exact (hmeas_inter t).union hΩmeas.compl]
  have haes : AEStronglyMeasurable f (μ.restrict Ω) := hind_meas.aestronglyMeasurable.congr
    ((ae_restrict_mem hΩmeas).mono fun _ hx ↦ indicator_of_mem hx f)
  refine (locallyIntegrableOn_iff (openExterior R₀).isOpen.isLocallyClosed).2 fun K hKΩ hK ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact integrableOn_empty
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
  exact Integrable.of_bound (haes.mono_measure (Measure.restrict_mono hKΩ le_rfl)) (f x₀)
    ((ae_restrict_mem hK.measurableSet).mono fun x hxK ↦ by
      rw [Real.norm_of_nonneg (hf_nonneg x (hKΩ hxK))]
      exact hf_rad x₀ (hKΩ hx₀K) x (hKΩ hxK) (hx₀min hxK))

private theorem ae_eq_ball_superlevel_openExterior [Nontrivial E] {R₀ : ℝ} {f : E → ℝ}
    (hf_rad : ∀ x ∈ openExterior R₀, ∀ y ∈ openExterior R₀, ‖x‖ ≤ ‖y‖ → f y ≤ f x)
    (hf_lim : Tendsto f (cocompact E) (𝓝 0)) {t : ℝ} (ht : 0 < t)
    (hne : ({x : E | t < f x} ∩ (openExterior (E := E) R₀ : Set E)).Nonempty) :
    BddAbove (norm '' ({x : E | t < f x} ∩ (openExterior (E := E) R₀ : Set E))) ∧
      {x : E | t < f x} =ᵐ[μ.restrict (openExterior (E := E) R₀ : Set E)]
        ball (0 : E)
          (sSup (norm '' ({x : E | t < f x} ∩ (openExterior (E := E) R₀ : Set E)))) := by
  set Ω : Set E := (openExterior (E := E) R₀ : Set E); set S : Set E := {x : E | t < f x} ∩ Ω
  obtain ⟨M, hM⟩ := eventually_norm_gt_of_cocompact (hf_lim.eventually (Iio_mem_nhds ht))
  have hbdd : BddAbove (norm '' S) := ⟨M, fun _ ⟨x, hxS, hx⟩ ↦ by
    subst hx; by_contra hgt; exact absurd (hM x (not_le.1 hgt)) (not_lt.2 hxS.1.le)⟩
  set R := sSup (norm '' S)
  refine ⟨hbdd, eventuallyEqSet_iff.2 ?_⟩
  filter_upwards [ae_restrict_mem (openExterior R₀).isOpen.measurableSet,
    eventuallyEqSet_iff.1 (ae_restrict_of_ae (μ.addHaar_closedBall_ae_eq_ball 0 R).symm)]
    with x hxΩ hball
  refine ⟨fun hxf ↦ hball.2 (mem_closedBall_zero_iff.2 (le_csSup hbdd ⟨x, ⟨hxf, hxΩ⟩, rfl⟩)),
    fun hxb ↦ ?_⟩
  obtain ⟨_, ⟨y, hyS, rfl⟩, hxy⟩ := (lt_csSup_iff hbdd (hne.image norm)).1 (mem_ball_zero_iff.1 hxb)
  exact hyS.1.trans_le (hf_rad x hxΩ y hyS.2 hxy.le)

/-- **Perimeter of a positive superlevel set of a radially decreasing function.**
If `f : E → ℝ` is radially decreasing and vanishes at infinity (`Tendsto f (cocompact E) (𝓝 0)`),
then for every `t > 0`, a nonempty superlevel set `{x | t < f x}` has perimeter equal to
`perimeter μ ⊤ (ball 0 (sSup (norm '' {x | t < f x})))`. -/
theorem perimeter_setOf_lt_of_radially_decreasing {f : E → ℝ}
    (hf_rad : ∀ x y : E, ‖x‖ ≤ ‖y‖ → f y ≤ f x) (hf_lim : Tendsto f (cocompact E) (𝓝 0))
    {t : ℝ} (ht : 0 < t) (hne : {x : E | t < f x}.Nonempty) :
    perimeter μ ⊤ {x : E | t < f x} =
      perimeter μ ⊤ (ball (0 : E) (sSup (norm '' {x : E | t < f x}))) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · simp
  have htop : (openExterior (E := E) (-1) : Set E) = univ := by
    rw [openExterior_eq_top (by norm_num), Opens.coe_top]
  have hae := (ae_eq_ball_superlevel_openExterior (μ := μ) (R₀ := -1)
    (fun x _ y _ hxy ↦ hf_rad x y hxy) hf_lim ht (by simpa [htop] using hne)).2
  rw [openExterior_eq_top (by norm_num), Opens.coe_top, inter_univ] at hae
  exact perimeter_congr_ae hae

/-- **Radially decreasing comparison on an open exterior.**
Let `Ω = openExterior R₀ = {x : E | R₀ < ‖x‖}`, and let `f, g : E → ℝ` be nonnegative and radially
decreasing on `Ω`, with `g ≤ f` on `Ω` and `f → 0` along `cocompact E`. Then
`|Dg|(Ω) ≤ |Df|(Ω)`. -/
theorem totalVariationOn_openExterior_le_of_radially_decreasing {R₀ : ℝ} {f g : E → ℝ}
    (hf_nonneg : ∀ x ∈ openExterior R₀, 0 ≤ f x) (hg_nonneg : ∀ x ∈ openExterior R₀, 0 ≤ g x)
    (hf_rad : ∀ x ∈ openExterior R₀, ∀ y ∈ openExterior R₀, ‖x‖ ≤ ‖y‖ → f y ≤ f x)
    (hg_rad : ∀ x ∈ openExterior R₀, ∀ y ∈ openExterior R₀, ‖x‖ ≤ ‖y‖ → g y ≤ g x)
    (hgf : ∀ x ∈ openExterior R₀, g x ≤ f x) (hf_lim : Tendsto f (cocompact E) (𝓝 0)) :
    totalVariationOn μ (openExterior R₀) g ≤ totalVariationOn μ (openExterior R₀) f := by
  rcases subsingleton_or_nontrivial E with _ | _
  · simp [totalVariationOn_of_subsingleton]
  set Ω : Opens E := openExterior R₀
  have hmem_coc : ∀ᶠ x in cocompact E, x ∈ (Ω : Set E) := hasBasis_cocompact.eventually_iff.2
    ⟨closedBall (0 : E) (max R₀ 0), isCompact_closedBall _ _, fun _ hx ↦
      (le_max_left R₀ 0).trans_lt (not_le.1 (mt mem_closedBall_zero_iff.2 hx))⟩
  have hg_lim : Tendsto g (cocompact E) (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hf_lim (hmem_coc.mono hg_nonneg) (hmem_coc.mono hgf)
  rw [totalVariationOn_eq_lintegral_perimeter
      (locallyIntegrableOn_openExterior_of_radially_decreasing (μ := μ) hg_nonneg hg_rad),
    totalVariationOn_eq_lintegral_perimeter
      (locallyIntegrableOn_openExterior_of_radially_decreasing (μ := μ) hf_nonneg hf_rad)]
  refine lintegral_mono_ae ?_
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by rw [ae_iff]; simp] with t ht
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rw [perimeter_congr_of_inter_eq (t := univ) (by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, univ_inter, and_iff_right_iff_imp]
      exact fun hx ↦ hneg.trans_le (hg_nonneg x hx)), perimeter_univ]; exact bot_le
  · by_cases hg_ne : ({x : E | t < g x} ∩ (Ω : Set E)).Nonempty
    · have hsub : {x : E | t < g x} ∩ (Ω : Set E) ⊆ {x : E | t < f x} ∩ (Ω : Set E) :=
        fun x ⟨hxg, hxΩ⟩ ↦ ⟨hxg.trans_le (hgf x hxΩ), hxΩ⟩
      obtain ⟨_, hae_g⟩ := ae_eq_ball_superlevel_openExterior (μ := μ) hg_rad hg_lim hpos hg_ne
      obtain ⟨hbdd_f, hae_f⟩ :=
        ae_eq_ball_superlevel_openExterior (μ := μ) hf_rad hf_lim hpos (hg_ne.mono hsub)
      rw [perimeter_congr_ae hae_g, perimeter_congr_ae hae_f]
      exact perimeter_openExterior_ball_mono
        (csSup_le_csSup hbdd_f (hg_ne.image norm) (image_mono hsub))
    · rw [not_nonempty_iff_eq_empty] at hg_ne
      rw [perimeter_congr_of_inter_eq (by simpa using hg_ne :
        {x : E | t < g x} ∩ (Ω : Set E) = ∅ ∩ (Ω : Set E)), perimeter_empty]; exact bot_le

/-- **Radially decreasing comparison on the whole space.**
Let `f, g : E → ℝ` be nonnegative and radially decreasing (`‖x‖ ≤ ‖y‖ → f y ≤ f x` and similarly
for `g`), with `g ≤ f` everywhere and `f → 0` along `cocompact E`. Then
`totalVariationOn μ ⊤ g ≤ totalVariationOn μ ⊤ f`. -/
theorem totalVariationOn_le_of_radially_decreasing {f g : E → ℝ}
    (hf_nonneg : ∀ x : E, 0 ≤ f x) (hg_nonneg : ∀ x : E, 0 ≤ g x)
    (hf_rad : ∀ x y : E, ‖x‖ ≤ ‖y‖ → f y ≤ f x) (hg_rad : ∀ x y : E, ‖x‖ ≤ ‖y‖ → g y ≤ g x)
    (hgf : ∀ x : E, g x ≤ f x) (hf_lim : Tendsto f (cocompact E) (𝓝 0)) :
    totalVariationOn μ ⊤ g ≤ totalVariationOn μ ⊤ f := by
  rw [← openExterior_eq_top (E := E) (r := -1) (by norm_num)]
  exact totalVariationOn_openExterior_le_of_radially_decreasing (fun x _ ↦ hf_nonneg x)
    (fun x _ ↦ hg_nonneg x) (fun x _ y _ hxy ↦ hf_rad x y hxy) (fun x _ y _ hxy ↦ hg_rad x y hxy)
    (fun x _ ↦ hgf x) hf_lim

end RadiallyDecreasing

/-! ### Annulus exhaustion in dimension `d ≥ 2` -/

section AnnulusHelpers

private theorem exists_chain_of_isConnected_cover {E : Type*} [PseudoMetricSpace E]
    {s : Finset E} {K : Set E} {ρ : ℝ} (hKconn : IsConnected K)
    (hcover : K ⊆ ⋃ x ∈ s, ball x ρ) (hmeet : ∀ x ∈ s, (ball x ρ ∩ K).Nonempty)
    {x₀ : E} (hx₀ : x₀ ∈ s) : ∀ x ∈ s, Relation.ReflTransGen
      (fun a b : E ↦ a ∈ s ∧ b ∈ s ∧ (ball a ρ ∩ ball b ρ).Nonempty) x₀ x := by
  let R : E → E → Prop := fun a b ↦ a ∈ s ∧ b ∈ s ∧ (ball a ρ ∩ ball b ρ).Nonempty
  classical
  let V₁ : Set E := ⋃ x ∈ s.filter (fun x ↦ Relation.ReflTransGen R x₀ x), ball x ρ
  let V₂ : Set E := ⋃ x ∈ s.filter (fun x ↦ ¬ Relation.ReflTransGen R x₀ x), ball x ρ
  have hKsub : K ⊆ V₁ ∪ V₂ := fun z hz ↦ by
    obtain ⟨x, hxs, hzx⟩ := mem_iUnion₂.1 (hcover hz)
    by_cases h : Relation.ReflTransGen R x₀ x
    · exact Or.inl (mem_biUnion (Finset.mem_filter.2 ⟨hxs, h⟩) hzx)
    · exact Or.inr (mem_biUnion (Finset.mem_filter.2 ⟨hxs, h⟩) hzx)
  have hdisj : Disjoint V₁ V₂ := Set.disjoint_left.2 fun z hz₁ hz₂ ↦ by
    obtain ⟨x, hx₁, hzx⟩ := mem_iUnion₂.1 hz₁; obtain ⟨y, hy₂, hzy⟩ := mem_iUnion₂.1 hz₂
    rw [Finset.mem_filter] at hx₁ hy₂
    exact hy₂.2 (hx₁.2.tail ⟨hx₁.1, hy₂.1, z, hzx, hzy⟩)
  obtain ⟨z₀, hz₀B, hz₀K⟩ := hmeet x₀ hx₀
  intro x hxs; by_contra hnot
  obtain ⟨z, hzB, hzK⟩ := hmeet x hxs
  obtain ⟨w, _, hw₁, hw₂⟩ := hKconn.isPreconnected V₁ V₂
    (isOpen_biUnion fun _ _ ↦ isOpen_ball) (isOpen_biUnion fun _ _ ↦ isOpen_ball) hKsub
    ⟨z₀, hz₀K, mem_biUnion (Finset.mem_filter.2 ⟨hx₀, .refl⟩) hz₀B⟩
    ⟨z, hzK, mem_biUnion (Finset.mem_filter.2 ⟨hxs, hnot⟩) hzB⟩
  exact Set.disjoint_left.1 hdisj hw₁ hw₂

private theorem rpow_sum_mul_le_sum_mul_rpow {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    {w x : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i) (hsum : ∑ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, w i * x i) ^ p ≤ ∑ i ∈ s, w i * x i ^ p := by
  set S := ∑ i ∈ s, w i
  rcases eq_or_lt_of_le (Finset.sum_nonneg hw) with hS0 | hSpos
  · have hw0 := (Finset.sum_eq_zero_iff_of_nonneg hw).1 hS0.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by simp [hw0 i hi],
      Finset.sum_eq_zero fun i hi ↦ by simp [hw0 i hi], Real.zero_rpow (by linarith)]
  · have hconv := (convexOn_rpow hp).map_sum_le (t := s) (w := fun i ↦ w i / S) (p := x)
      (fun i hi ↦ div_nonneg (hw i hi) hSpos.le) (by rw [← Finset.sum_div, div_self hSpos.ne'])
      (fun i hi ↦ hx i hi)
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] at hconv
    rw [Real.div_rpow (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hx i hi)) hSpos.le,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hSpos p) hSpos] at hconv
    have hSp : S ^ p ≤ S := by simpa using Real.rpow_le_rpow_of_exponent_ge hSpos hsum hp
    exact le_of_mul_le_mul_right (hconv.trans (mul_le_mul_of_nonneg_left hSp
      (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_nonneg (hx i hi) p)))) hSpos

private theorem sum_range_half_pow_sub_le_one (n : ℕ) :
    ∑ k ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ (n - k) ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one,
      show ∑ k ∈ Finset.range m, ((2 : ℝ)⁻¹) ^ (m + 1 - k) =
          (2 : ℝ)⁻¹ * ∑ k ∈ Finset.range m, ((2 : ℝ)⁻¹) ^ (m - k) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
          rw [Nat.succ_sub (Finset.mem_range.1 hk).le, pow_succ']]
    linarith

private theorem smul_openAnnulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r a b : ℝ} (hr : 0 < r) :
    r • (openAnnulus (E := E) a b : Set E) = (openAnnulus (E := E) (r * a) (r * b) : Set E) := by
  ext y; simp only [mem_smul_set, openAnnulus_def, mem_ofPred_eq]
  refine ⟨fun ⟨x, ⟨hax, hxb⟩, hxy⟩ ↦ ?_,
    fun ⟨hay, hyb⟩ ↦ ⟨r⁻¹ • y, ⟨?_, ?_⟩, smul_inv_smul₀ hr.ne' y⟩⟩
  · subst hxy; rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact ⟨mul_lt_mul_of_pos_left hax hr, mul_lt_mul_of_pos_left hxb hr⟩
  · rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), lt_inv_mul_iff₀ hr]
  · rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_lt_iff₀ hr]

private theorem contDiff_comp_norm_of_const_near_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {ε c : ℝ} (hε : 0 < ε) (hconst : ∀ t < ε, ψ t = c) :
    ContDiff ℝ ∞ (fun x : E ↦ ψ ‖x‖) ∧
      ∀ x : E, ‖fderiv ℝ (fun y : E ↦ ψ ‖y‖) x‖ ≤ |deriv ψ ‖x‖| := by
  have hev0 : (fun y : E ↦ ψ ‖y‖) =ᶠ[𝓝 (0 : E)] fun _ ↦ c := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with y hy
    exact hconst ‖y‖ (mem_ball_zero_iff.1 hy)
  refine ⟨contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hx : x = 0
    · subst hx; exact (contDiffAt_const (c := c)).congr_of_eventuallyEq hev0
    · exact hψ.contDiffAt.comp x (contDiffAt_norm ℝ hx), fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; rw [hev0.fderiv_eq, fderiv_const_apply, norm_zero]; exact abs_nonneg _
  · have hcomp : HasFDerivAt (fun y : E ↦ ψ ‖y‖) ((deriv ψ ‖x‖) • fderiv ℝ (norm : E → ℝ) x) x :=
      (hψ.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x
        ((contDiffAt_norm (n := (∞ : WithTop ℕ∞)) ℝ hx).differentiableAt (by simp)).hasFDerivAt
    rw [hcomp.fderiv, norm_smul, Real.norm_eq_abs]
    have h1 : LipschitzWith 1 (norm : E → ℝ) := LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa [one_mul, Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le a b
    exact mul_le_of_le_one_right (abs_nonneg _)
      (by simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) h1)

private theorem enorm_sub_le_add (a b c : ℝ) : ‖a - b‖ₑ ≤ ‖a - c‖ₑ + ‖c - b‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub a c b)

private theorem nat_mul_one_div_conj_eq_pred {d : ℕ} (hd : 2 ≤ d) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (d : ℝ≥0) p) :
    (d : ℝ) * (1 / (p : ℝ)) = ((d - 1 : ℕ) : ℝ) := by
  have hconj : (d : ℝ)⁻¹ + (p : ℝ)⁻¹ = 1 := by
    simpa using congrArg NNReal.toReal hp.inv_add_inv_eq_one
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, one_div,
    show (p : ℝ)⁻¹ = 1 - (d : ℝ)⁻¹ by linarith, mul_sub, mul_one, mul_inv_cancel₀ hdpos.ne']

private theorem integrable_mul_of_hasCompactSupport {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [T2Space E] {μ : Measure E} {g h : E → ℝ}
    (hg_cont : Continuous g) (hg_comp : HasCompactSupport g)
    (hh_int : IntegrableOn h (tsupport g) μ) : Integrable (fun x ↦ g x * h x) μ := by
  have htsm : MeasurableSet (tsupport g) := hg_comp.isCompact.isClosed.measurableSet
  obtain ⟨M, hM⟩ := hg_comp.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
  have hbound : IntegrableOn (fun x ↦ M * ‖h x‖) (tsupport g) μ := hh_int.norm.const_mul M
  refine (hbound.integrable_indicator htsm).mono'
    ((hg_cont.aestronglyMeasurable.mul
      (hh_int.integrable_indicator htsm).aestronglyMeasurable).congr (.of_forall fun x ↦ by
        by_cases hx : x ∈ tsupport g <;>
          simp [indicator_of_mem, indicator_of_notMem, hx, image_eq_zero_of_notMem_tsupport]))
    (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport g
  · rw [indicator_of_mem hx, norm_mul]; exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_mul, norm_zero]

private theorem tsum_sum_range_half_pow_mul_le (a : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ∑ k ∈ Finset.range n, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (n - k)) * a k) ≤
      ∑' k : ℕ, a k := by
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  have hswap : (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range n,
      ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (n - k)) * a k) = ∑ k ∈ Finset.range N,
      (∑ m ∈ Finset.range (N - (k + 1)), ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (m + 1))) * a k := by
    have h1 : ∀ n ∈ Finset.range N, ∑ k ∈ Finset.range n,
        ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (n - k)) * a k = ∑ k ∈ Finset.range N,
          if k < n then ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (n - k)) * a k else 0 := fun n hn ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ ⟨h.trans (Finset.mem_range.1 hn), h⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine (Finset.sum_nbij (fun m ↦ m + (k + 1)) ?_ (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
      ?_ fun m _ ↦ by congr 3; omega).symm
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
    · intro n hn; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn ⊢
      exact ⟨n - (k + 1), by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
  have hgeo (L : ℕ) : (∑ m ∈ Finset.range L, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (m + 1))) ≤ 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    induction L with
    | zero => simp
    | succ l ih =>
      have hsum : ∑ m ∈ Finset.range (l + 1), ((2 : ℝ)⁻¹) ^ (m + 1) =
          (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ * ∑ m ∈ Finset.range l, ((2 : ℝ)⁻¹) ^ (m + 1) := by
        rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
        exact congrArg₂ (· + ·) (by norm_num) (Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ'])
      linarith
  rw [hswap]
  exact ((Finset.sum_le_sum fun k _ ↦ mul_le_mul_left (hgeo _) (a k)).trans_eq (by simp)).trans
    (sum_le_tsum (Finset.range N))

private theorem tsum_totalVariationOn_dyadic_annuli_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {C : ℝ≥0∞} {f : E → ℝ} {R : ℝ} (hR : 0 < R)
    (hloc : ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ →
      LocallyIntegrableOn f (openAnnulus (E := E) r₁ r₂ : Set E) μ)
    (hvar : ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ → totalVariationOn μ (openAnnulus r₁ r₂) f ≤ C) :
    ∑' k : ℕ, totalVariationOn μ
        (openAnnulus (((2 : ℝ)⁻¹ ^ k * R) / 8) (8 * ((2 : ℝ)⁻¹ ^ k * R))) f ≤ 6 * C := by
  set r : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k * R
  set W : ℕ → Opens E := fun k ↦ openAnnulus (r k / 8) (8 * r k)
  have hmod (j M : ℕ) : ∑ m ∈ Finset.range M, totalVariationOn μ (W (6 * m + j)) f ≤ C := by
    have hdisj {m₁ m₂ : ℕ} (hlt : m₁ < m₂) : Disjoint (W (6 * m₁ + j)) (W (6 * m₂ + j)) := by
      rw [← Opens.coe_disjoint, Set.disjoint_left]; intro x hx₁ hx₂
      have hpow : (2 : ℝ)⁻¹ ^ (6 * m₂ + j) ≤ (2 : ℝ)⁻¹ ^ (6 * m₁ + j + 6) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      have h1 : 8 * ((2 : ℝ)⁻¹ ^ (6 * m₂ + j) * R) ≤ 8 * ((2 : ℝ)⁻¹ ^ (6 * m₁ + j + 6) * R) := by
        gcongr
      rw [show (2 : ℝ)⁻¹ ^ (6 * m₁ + j + 6) = (2 : ℝ)⁻¹ ^ (6 * m₁ + j) / 64 by
        rw [pow_add]; norm_num; ring] at h1
      dsimp [W, r] at hx₁ hx₂; linarith [hx₁.1, hx₂.2]
    let U : ℕ → Opens E := fun N ↦ (Finset.range N).sup fun m ↦ W (6 * m + j)
    have hU_mem (N : ℕ) (x : E) : x ∈ U N ↔ ∃ m < N, x ∈ W (6 * m + j) := by
      induction N with
      | zero => simp [U]
      | succ N ih =>
        simp only [U, Finset.range_add_one, Finset.sup_insert] at ih ⊢
        change x ∈ W (6 * N + j) ∨ x ∈ U N ↔ _; rw [ih]
        exact ⟨fun h ↦ h.elim (fun hN ↦ ⟨N, Nat.lt_succ_self N, hN⟩)
            fun ⟨m, hm, hxm⟩ ↦ ⟨m, Nat.lt_succ_of_lt hm, hxm⟩,
          fun ⟨m, hm, hxm⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.1 hm).elim
            (fun hlt ↦ Or.inr ⟨m, hlt, hxm⟩) fun heq ↦ Or.inl (heq ▸ hxm)⟩
    have hU_sub (N : ℕ) : U N ≤ openAnnulus (r (6 * N + j) / 8) (8 * r 0) := fun x hx ↦ by
      obtain ⟨m, hm, hxm⟩ := (hU_mem N x).1 hx
      have h1 := pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
        (show 6 * m + j ≤ 6 * N + j by omega)
      have h2 := pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
        (Nat.zero_le (6 * m + j))
      exact ⟨(show r (6 * N + j) / 8 ≤ r (6 * m + j) / 8 by dsimp [r]; gcongr).trans_lt hxm.1,
        hxm.2.trans_le (by dsimp [r]; gcongr)⟩
    have hr_lt (N : ℕ) : r (6 * N + j) / 8 < 8 * r 0 := by
      have hle : r (6 * N + j) ≤ r 0 := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.zero_le _)) hR.le
      linarith [show 0 < r 0 by positivity]
    have hsum_eq (N : ℕ) : (∑ m ∈ Finset.range N, totalVariationOn μ (W (6 * m + j)) f) =
        totalVariationOn μ (U N) f := by
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, U, Finset.sup_empty]
        refine (le_antisymm (totalVariationOn_le_iff.2 fun φ _ ↦ ?_) bot_le).symm
        have hφ : φ = 0 := by
          ext x
          exact image_eq_zero_of_notMem_tsupport fun hx ↦ by simpa using φ.tsupport_subset hx
        simp [hφ]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hUs : U (N + 1) = U N ⊔ W (6 * N + j) := by
          simp only [U, Finset.range_add_one, Finset.sup_insert, sup_comm]
        have hdisj' : Disjoint (U N) (W (6 * N + j)) := by
          rw [← Opens.coe_disjoint, Set.disjoint_left]; intro x hx₁ hx₂
          obtain ⟨m, hm, hxm⟩ := (hU_mem N x).1 hx₁
          exact Set.disjoint_left.1 (Opens.coe_disjoint.2 (hdisj hm)) hxm hx₂
        rw [hUs, totalVariationOn_sup_of_disjoint ((hloc _ _ (by positivity)
          (hr_lt (N + 1))).mono_set (by rw [← Opens.coe_sup, ← hUs]; exact hU_sub (N + 1))) hdisj']
    rw [hsum_eq M]
    exact (totalVariationOn_mono (hU_sub M)).trans (hvar _ _ (by positivity) (hr_lt M))
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  have hsplit : ∑ k ∈ Finset.range N, totalVariationOn μ (W k) f ≤
      ∑ j ∈ Finset.range 6, ∑ m ∈ Finset.range N, totalVariationOn μ (W (6 * m + j)) f := by
    rw [← Finset.sum_product']
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (s := (Finset.range N).image fun k ↦ (k % 6, k / 6)) (t := Finset.range 6 ×ˢ Finset.range N)
      (f := fun p : ℕ × ℕ ↦ totalVariationOn μ (W (6 * p.2 + p.1)) f) (fun p hp ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp; have hkN := Finset.mem_range.1 hk
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨Nat.mod_lt k (by norm_num), Nat.div_lt_of_lt_mul (by omega)⟩) (fun _ _ _ ↦ bot_le))
    rw [Finset.sum_image]
    · exact Finset.sum_le_sum fun k _ ↦ by rw [Nat.div_add_mod k 6]
    · intro a _ b _ hab; rw [Prod.mk.injEq] at hab
      have := Nat.div_add_mod a 6; have := Nat.div_add_mod b 6; omega
  exact (hsplit.trans (Finset.sum_le_sum fun j _ ↦ hmod j N)).trans_eq (by simp)

end AnnulusHelpers

section AnnulusExhaustion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem measure_openAnnulus_pos [Nontrivial E] {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < μ (openAnnulus (E := E) a b : Set E) := by
  obtain ⟨e, he⟩ := exists_norm_eq (E := E) (c := (a + b) / 2) (by linarith)
  exact (openAnnulus a b).isOpen.measure_pos μ
    ⟨e, by rw [openAnnulus_def, mem_ofPred_eq, he]; constructor <;> linarith⟩

omit [BorelSpace E] in
private theorem measure_openAnnulus_lt_top (a b : ℝ) : μ (openAnnulus (E := E) a b : Set E) < ⊤ :=
  (measure_mono (fun _ hx ↦ mem_ball_zero_iff.2 hx.2 :
    (openAnnulus (E := E) a b : Set E) ⊆ ball 0 b)).trans_lt measure_ball_lt_top

private theorem exists_L1_poincare_unit_annulus (hd : 2 ≤ finrank ℝ E) :
    ∃ (x₀ : E) (C_L1 : ℝ≥0∞), C_L1 ≠ ⊤ ∧
      ball x₀ (1 / 16 : ℝ) ⊆ (openAnnulus (E := E) (1 / 8) 8 : Set E) ∧
      ∀ u : E → ℝ, LocallyIntegrableOn u (openAnnulus (E := E) (1 / 8) 8 : Set E) μ →
        ∫⁻ x in (openAnnulus (E := E) (1 / 4) 4 : Set E),
          ‖u x - ⨍ y in ball x₀ (1 / 16 : ℝ), u y ∂μ‖ₑ ∂μ ≤
            C_L1 * totalVariationOn μ (openAnnulus (1 / 8) 8) u := by
  set K : Set E := {x : E | ‖x‖ ∈ Icc (1 / 4 : ℝ) 4}; set U : Opens E := openAnnulus (1 / 8) 8
  have hKcomp : IsCompact K := (isCompact_closedBall (0 : E) 4).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun _ hx ↦ mem_closedBall_zero_iff.2 hx.2
  have hKconn : IsConnected K :=
    isConnected_norm_preimage hd (isConnected_Icc (by norm_num)) fun _ ht ↦ by linarith [ht.1]
  obtain ⟨s₀, hs₀K, hs₀fin, hcover₀⟩ := hKcomp.elim_finite_subcover_image
    (fun x _ ↦ isOpen_ball (x := x) (ε := (1 / 16 : ℝ)))
    (fun x hx ↦ mem_biUnion hx (mem_ball_self (by norm_num)))
  classical
  let s : Finset E := hs₀fin.toFinset
  have hsK : ∀ x ∈ s, x ∈ K := fun _ hx ↦ hs₀K (hs₀fin.mem_toFinset.1 hx)
  have hcover : K ⊆ ⋃ x ∈ s, ball x (1 / 16 : ℝ) := by simpa [s] using hcover₀
  obtain ⟨x₀, hx₀⟩ : s.Nonempty := by
    obtain ⟨z, hzK⟩ := hKconn.nonempty
    obtain ⟨x, hxs, _⟩ := mem_iUnion₂.1 (hcover hzK); exact ⟨x, hxs⟩
  have hball_sub : ∀ x ∈ s, ball x (1 / 16 : ℝ) ⊆ (U : Set E) := fun x hxs y hy ↦ by
    have hx := hsK x hxs; rw [mem_ball, dist_eq_norm] at hy
    have h1 := norm_sub_norm_le x y; rw [norm_sub_rev] at h1
    have h2 := norm_sub_norm_le y x; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set C_ball : ℝ≥0∞ := ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * (1 / 16 : ℝ))
  have hPball : ∀ x ∈ s, ∀ u : E → ℝ, LocallyIntegrableOn u U μ →
      ∫⁻ z in ball x (1 / 16 : ℝ), ‖u z - ⨍ y in ball x (1 / 16 : ℝ), u y ∂μ‖ₑ ∂μ ≤
        C_ball * totalVariationOn μ U u := fun x hxs u hu ↦
    (setLIntegral_enorm_sub_setAverage_le_mul_totalVariationOn_of_eq_ball
      (Ω := ⟨ball x _, isOpen_ball⟩) rfl (hu.mono_set (hball_sub x hxs))).trans
      (mul_le_mul_right (totalVariationOn_mono (hball_sub x hxs)) C_ball)
  have hstep : ∀ a ∈ s, ∀ b ∈ s, (ball a (1 / 16 : ℝ) ∩ ball b (1 / 16 : ℝ)).Nonempty →
      ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ u : E → ℝ, LocallyIntegrableOn u U μ →
        ‖(⨍ y in ball a (1 / 16 : ℝ), u y ∂μ) - (⨍ y in ball b (1 / 16 : ℝ), u y ∂μ)‖ₑ ≤
          M * totalVariationOn μ U u := fun a has b hbs hab ↦ by
    set I := ball a (1 / 16 : ℝ) ∩ ball b (1 / 16 : ℝ)
    have hIne : μ I ≠ 0 := ((isOpen_ball.inter isOpen_ball).measure_pos μ hab).ne'
    refine ⟨2 * C_ball / μ I, ENNReal.div_ne_top (ENNReal.mul_ne_top (by norm_num)
      ENNReal.ofReal_ne_top) hIne, fun u hu ↦ ?_⟩
    set m₁ := ⨍ y in ball a (1 / 16 : ℝ), u y ∂μ; set m₂ := ⨍ y in ball b (1 / 16 : ℝ), u y ∂μ
    have hmul : μ I * ‖m₁ - m₂‖ₑ ≤ 2 * C_ball * totalVariationOn μ U u := by
      have hle : ∫⁻ _ in I, ‖m₁ - m₂‖ₑ ∂μ ≤ (∫⁻ z in I, ‖u z - m₁‖ₑ ∂μ) +
          (∫⁻ z in I, ‖u z - m₂‖ₑ ∂μ) := by
        have hpt : ∀ z : E, ‖m₁ - m₂‖ₑ ≤ ‖u z - m₁‖ₑ + ‖u z - m₂‖ₑ := fun z ↦ by
          simpa only [eNorm_sub_rev m₁ (u z)] using enorm_sub_le_add m₁ m₂ (u z)
        exact (lintegral_mono hpt).trans_eq (lintegral_add_left'
          (((hu.mono_set (inter_subset_left.trans (hball_sub a has))).aestronglyMeasurable.sub
            aestronglyMeasurable_const).eNorm) _)
      rw [setLIntegral_const, mul_comm] at hle
      exact hle.trans ((add_le_add
        ((lintegral_mono_set inter_subset_left).trans (hPball a has u hu))
        ((lintegral_mono_set inter_subset_right).trans (hPball b hbs u hu))).trans_eq (by ring))
    exact (by rw [← mul_assoc, ENNReal.inv_mul_cancel hIne
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne, one_mul] :
      ‖m₁ - m₂‖ₑ = (μ I)⁻¹ * (μ I * ‖m₁ - m₂‖ₑ)).le.trans
      ((mul_le_mul_right hmul _).trans_eq (by rw [div_eq_mul_inv]; ring))
  have hchain := exists_chain_of_isConnected_cover hKconn hcover
    (fun x hxs ↦ ⟨x, mem_ball_self (by norm_num), hsK x hxs⟩) hx₀
  have hdiff : ∀ x ∈ s, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ u : E → ℝ, LocallyIntegrableOn u U μ →
      ‖(⨍ y in ball x (1 / 16 : ℝ), u y ∂μ) - (⨍ y in ball x₀ (1 / 16 : ℝ), u y ∂μ)‖ₑ ≤
        M * totalVariationOn μ U u := fun x hxs ↦ by
    induction hchain x hxs with
    | refl => exact ⟨0, ENNReal.zero_ne_top, fun _ _ ↦ by simp⟩
    | tail _ hxy ih =>
      obtain ⟨M₁, hM₁, hb₁⟩ := ih hxy.1
      obtain ⟨M₂, hM₂, hb₂⟩ := hstep _ hxy.2.1 _ hxy.1 (by simpa [inter_comm] using hxy.2.2)
      exact ⟨M₂ + M₁, ENNReal.add_ne_top.2 ⟨hM₂, hM₁⟩, fun u hu ↦ (enorm_sub_le_add _ _ _).trans
        ((add_le_add (hb₂ u hu) (hb₁ u hu)).trans_eq (add_mul _ _ _).symm)⟩
  choose M hM_ne hM_bound using fun x (hx : x ∈ s) ↦ hdiff x hx
  set C_L1 : ℝ≥0∞ := ∑ x ∈ s.attach, (C_ball + μ (ball x.val (1 / 16 : ℝ)) * M x.val x.property)
  refine ⟨x₀, C_L1, ENNReal.sum_ne_top.2 fun x _ ↦ ENNReal.add_ne_top.2
      ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top measure_ball_lt_top.ne (hM_ne x.val x.property)⟩,
    hball_sub x₀ hx₀, fun u hu ↦ ?_⟩
  set c₀ := ⨍ y in ball x₀ (1 / 16 : ℝ), u y ∂μ
  have hAsub : (openAnnulus (E := E) (1 / 4) 4 : Set E) ⊆ ⋃ x : s, ball x.val (1 / 16 : ℝ) := by
    intro z hz; obtain ⟨x, hxs, hzx⟩ := mem_iUnion₂.1 (hcover ⟨hz.1.le, hz.2.le⟩)
    exact mem_iUnion.2 ⟨⟨x, hxs⟩, hzx⟩
  refine (((lintegral_mono_set hAsub).trans (lintegral_iUnion_le _ _)).trans_eq
    (by rw [tsum_fintype, Finset.univ_eq_attach])).trans <| (Finset.sum_le_sum fun ⟨x, hxs⟩ _ ↦ by
      set mx := ⨍ y in ball x (1 / 16 : ℝ), u y ∂μ
      refine ((lintegral_mono fun z ↦ enorm_sub_le_add (u z) c₀ mx).trans_eq (by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm])).trans ?_
      rw [add_mul, mul_assoc]
      exact add_le_add (hPball x hxs u hu)
        (mul_le_mul_right (hM_bound x hxs u hu) _)).trans_eq (Finset.sum_mul _ _ _).symm

private theorem exists_unit_annulus_poincare_and_mean_osc (hd : 2 ≤ finrank ℝ E) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) :
    ∃ (K₁ K₂ : ℝ≥0∞), K₁ ≠ ⊤ ∧ K₂ ≠ ⊤ ∧
      ∀ u : E → ℝ, LocallyIntegrableOn u (openAnnulus (E := E) (1 / 8) 8 : Set E) μ →
        eLpNorm (fun x ↦ u x - ⨍ y in (openAnnulus (E := E) (1 / 2) 1 : Set E), u y ∂μ) p
            (μ.restrict (openAnnulus (E := E) (1 / 2) 1 : Set E)) ≤
          K₁ * totalVariationOn μ (openAnnulus (1 / 8) 8) u ∧
        ‖(⨍ y in (openAnnulus (E := E) (1 / 2) 1 : Set E), u y ∂μ) -
            (⨍ y in (openAnnulus (E := E) 1 2 : Set E), u y ∂μ)‖ₑ ≤
          K₂ * totalVariationOn μ (openAnnulus (1 / 8) 8) u := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x₀, C_L1, hC_L1_ne, -, hL1⟩ := exists_L1_poincare_unit_annulus (μ := μ) hd
  obtain ⟨ψ₁, hψ₁_cd, hψ₁_nn, hψ₁_le, hψ₁_zero, hψ₁_one, -⟩ :=
    exists_contDiff_plateau (a := (3 / 8 : ℝ)) (b := 3) (δ := 1 / 8) (by norm_num)
  obtain ⟨hχ₁_cd, hχ₁_fderiv⟩ := contDiff_comp_norm_of_const_near_zero (E := E) hψ₁_cd
    (ε := 3 / 8) (c := 0) (by norm_num) fun t ht ↦ hψ₁_zero t fun h ↦ absurd ht (not_lt.2 h.1.le)
  set χ₁ : E → ℝ := fun x ↦ ψ₁ ‖x‖
  have hχ₁_tsupp : tsupport χ₁ ⊆ (openAnnulus (E := E) (1 / 4) 4 : Set E) :=
    (closure_minimal (fun x hx ↦ by
      by_contra hnot; exact hx (hψ₁_zero ‖x‖ fun h ↦ hnot ⟨h.1.le, h.2.le⟩))
      (isClosed_Icc.preimage continuous_norm)).trans fun _ hx ↦
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hχ₁_comp : HasCompactSupport χ₁ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 3) fun x hx ↦ by
      by_contra hnot; exact hx (hψ₁_zero ‖x‖ fun h ↦ hnot (mem_closedBall_zero_iff.2 h.2.le))
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (3 / 8 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    ((hψ₁_cd.continuous_deriv (by simp)).continuousOn)
  have hχ₁_grad : ∀ x : E, ‖fderiv ℝ χ₁ x‖ ≤ M₁ := fun x ↦ (hχ₁_fderiv x).trans <| by
    by_cases hx : ‖x‖ ∈ Icc (3 / 8 : ℝ) 3
    · simpa [Real.norm_eq_abs] using hM₁ ‖x‖ hx
    · have hev : ψ₁ =ᶠ[𝓝 ‖x‖] fun _ ↦ (0 : ℝ) := by
        rcases not_and_or.1 hx with hlt | hgt
        · filter_upwards [Iio_mem_nhds (not_le.1 hlt)] with t ht
          exact hψ₁_zero t fun h ↦ absurd ht (not_lt.2 h.1.le)
        · filter_upwards [Ioi_mem_nhds (not_le.1 hgt)] with t ht
          exact hψ₁_zero t fun h ↦ absurd ht (not_lt.2 h.2.le)
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact (norm_nonneg _).trans (hM₁ (1 : ℝ) ⟨by norm_num, by norm_num⟩)
  set A₁ : Set E := (openAnnulus (E := E) (1 / 2) 1 : Set E)
  set A₂ : Set E := (openAnnulus (E := E) 1 2 : Set E)
  have hA₁_pos : μ A₁ ≠ 0 := (measure_openAnnulus_pos (μ := μ) (by norm_num) (by norm_num)).ne'
  have hA₁_top : μ A₁ ≠ ⊤ := (measure_openAnnulus_lt_top (μ := μ) _ _).ne
  have hA₂_pos : μ A₂ ≠ 0 := (measure_openAnnulus_pos (μ := μ) (by norm_num) (by norm_num)).ne'
  have hA₂_top : μ A₂ ≠ ⊤ := (measure_openAnnulus_lt_top (μ := μ) _ _).ne
  set C_S : ℝ≥0∞ := (eLpNormLESNormFDerivOneConst μ p : ℝ≥0∞)
  set C_sob : ℝ≥0∞ := C_S * (1 + ENNReal.ofReal M₁ * C_L1)
  set K₁ : ℝ≥0∞ := C_sob + (μ A₁) ^ (p : ℝ)⁻¹ * ((μ A₁)⁻¹ * C_L1)
  set K₂ : ℝ≥0∞ := ((μ A₁)⁻¹ + (μ A₂)⁻¹) * C_L1
  refine ⟨K₁, K₂, ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
        ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC_L1_ne⟩),
       ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA₁_top)
         (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hA₁_pos) hC_L1_ne)⟩,
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.inv_ne_top.2 hA₁_pos, ENNReal.inv_ne_top.2 hA₂_pos⟩) hC_L1_ne, fun u hu ↦ ?_⟩
  set U : Opens E := openAnnulus (1 / 8) 8; set c₀ := ⨍ y in ball x₀ (1 / 16 : ℝ), u y ∂μ
  set m₁ := ⨍ y in A₁, u y ∂μ; set m₂ := ⨍ y in A₂, u y ∂μ
  have hmean_sub : ∀ {S : Set E}, S ⊆ (openAnnulus (E := E) (1 / 4) 4 : Set E) →
      μ S ≠ 0 → μ S ≠ ⊤ → ‖(⨍ y in S, u y ∂μ) - c₀‖ₑ ≤ (μ S)⁻¹ * C_L1 * totalVariationOn μ U u :=
      fun {S} hS hS0 hStop ↦ by
    have hSm : AEStronglyMeasurable u (μ.restrict S) := hu.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (hS.trans (openAnnulus_mono (by norm_num) (by norm_num))) le_rfl)
    exact ((enorm_setAverage_sub_le_setLAverage hSm hS0 hStop c₀).trans_eq
      (by rw [setLAverage_eq, div_eq_mul_inv, mul_comm])).trans
      ((mul_le_mul_right ((lintegral_mono_set hS).trans (hL1 u hu)) _).trans_eq
        (mul_assoc _ _ _).symm)
  have hm₁ := hmean_sub (openAnnulus_mono (by norm_num) (by norm_num)) hA₁_pos hA₁_top
  have hm₂ := hmean_sub (openAnnulus_mono (by norm_num) (by norm_num)) hA₂_pos hA₂_top
  have huc₀_loc : LocallyIntegrableOn (fun x ↦ u x - c₀) (openAnnulus (E := E) (1 / 4) 4 : Set E)
      μ := (hu.mono_set (openAnnulus_mono (by norm_num) (by norm_num))).sub
    (locallyIntegrableOn_const c₀)
  have hprod_int : Integrable (χ₁ * (fun x ↦ u x - c₀)) μ :=
    integrable_mul_of_hasCompactSupport hχ₁_cd.continuous hχ₁_comp
      (huc₀_loc.integrableOn_compact_subset hχ₁_tsupp hχ₁_comp.isCompact)
  have hvar_cut : totalVariationOn μ ⊤ (χ₁ * (fun x ↦ u x - c₀)) ≤
      (1 + ENNReal.ofReal M₁ * C_L1) * totalVariationOn μ U u := by
    have hvar_eq : totalVariationOn μ (openAnnulus (1 / 4) 4) (fun x ↦ u x - c₀) ≤
        totalVariationOn μ U u := by
      rw [show (fun x ↦ u x - c₀) = (fun x ↦ u x + (-c₀)) by ext; ring, totalVariationOn_add_const]
      exact totalVariationOn_mono (openAnnulus_mono (by norm_num) (by norm_num))
    refine (totalVariationOn_top_mul_le (μ := μ) (Ω := openAnnulus (1 / 4) 4) hχ₁_cd
      (fun x ↦ by rw [abs_of_nonneg (hψ₁_nn ‖x‖)]; exact hψ₁_le ‖x‖)
      hχ₁_tsupp hχ₁_grad huc₀_loc).trans ?_
    rw [ENNReal.ofReal_one]
    exact (add_le_add (mul_le_mul_right hvar_eq 1) (mul_le_mul_right (hL1 u hu) _)).trans_eq
      (by ring)
  have hsob_c₀ : eLpNorm (fun x ↦ u x - c₀) p (μ.restrict A₁) ≤ C_sob * totalVariationOn μ U u := by
    have heq : eLpNorm (fun x ↦ u x - c₀) p (μ.restrict A₁) =
        eLpNorm (χ₁ * (fun x ↦ u x - c₀)) p (μ.restrict A₁) :=
      eLpNorm_congr_ae ((ae_restrict_mem (openAnnulus (E := E) _ _).isOpen.measurableSet).mono
        fun x hx ↦ by
          have h1 : χ₁ x = 1 := hψ₁_one ‖x‖ ⟨by linarith [hx.1], by linarith [hx.2]⟩
          simp [Pi.mul_apply, h1])
    rw [heq]
    exact ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_le_totalVariationOn hprod_int hp)).trans
      (by simpa only [C_sob, mul_assoc] using mul_le_mul_right hvar_cut C_S)
  have hp1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp.symm.lt.le
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.symm.pos.ne'
  have htri : ‖m₁ - m₂‖ₑ ≤ ‖m₁ - c₀‖ₑ + ‖m₂ - c₀‖ₑ := by
    simpa only [eNorm_sub_rev c₀ m₂] using enorm_sub_le_add m₁ m₂ c₀
  refine ⟨?_, (htri.trans (add_le_add hm₁ hm₂)).trans_eq (by simp only [K₂]; ring)⟩
  have hsplit : (fun x ↦ u x - m₁) = (fun x ↦ u x - c₀) + (fun _ ↦ c₀ - m₁) := by ext; simp
  have htr : eLpNorm (fun x ↦ u x - m₁) p (μ.restrict A₁) ≤
      eLpNorm (fun x ↦ u x - c₀) p (μ.restrict A₁) +
        eLpNorm (fun _ : E ↦ c₀ - m₁) p (μ.restrict A₁) := hsplit ▸ eLpNorm_add_le hp1
  have hconst : eLpNorm (fun _ : E ↦ c₀ - m₁) p (μ.restrict A₁) ≤
      (μ A₁) ^ (p : ℝ)⁻¹ * ((μ A₁)⁻¹ * C_L1) * totalVariationOn μ U u := by
    rw [eLpNorm_const' (c₀ - m₁) hp0 ENNReal.coe_ne_top, Measure.restrict_apply_univ,
      ENNReal.coe_toReal, one_div, eNorm_sub_rev, mul_comm]
    exact (mul_le_mul_right hm₁ _).trans_eq (by ring)
  exact htr.trans ((add_le_add hsob_c₀ hconst).trans_eq (by simp only [K₁]; ring))

private theorem setAverage_comp_smul_openAnnulus {r a b : ℝ} (hr : 0 < r) (f : E → ℝ) :
    ⨍ x in (openAnnulus (E := E) a b : Set E), f (r • x) ∂μ =
      ⨍ y in (openAnnulus (E := E) (r * a) (r * b) : Set E), f y ∂μ := by
  set s : Set E := (openAnnulus (E := E) a b : Set E)
  have hmeas : μ.real (r • s) = r ^ finrank ℝ E * μ.real s := by
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg μ hr.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← measureReal_def]
  rw [← smul_openAnnulus (E := E) hr, setAverage_eq, setAverage_eq,
    Measure.setIntegral_comp_smul μ f s hr.ne', hmeas,
    abs_of_nonneg (inv_nonneg.2 (pow_nonneg hr.le _)), smul_smul, mul_inv_rev,
    mul_comm (μ.real s)⁻¹]

private theorem map_smul_measureEquiv {r : ℝ} (hr : 0 < r) :
    Measure.map ((Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv : E → E) μ =
      ENNReal.ofReal (r ^ finrank ℝ E)⁻¹ • μ := by
  have h := Measure.map_addHaar_smul μ hr.ne'
  rwa [abs_of_nonneg (inv_nonneg.2 (pow_nonneg hr.le _))] at h

private theorem setLIntegral_comp_smul_openAnnulus {r a b : ℝ} (hr : 0 < r) (g : E → ℝ≥0∞) :
    ∫⁻ y in (openAnnulus (E := E) (r * a) (r * b) : Set E), g y ∂μ =
      ENNReal.ofReal (r ^ finrank ℝ E) *
        ∫⁻ x in (openAnnulus (E := E) a b : Set E), g (r • x) ∂μ := by
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv
  have hpre : e ⁻¹' (openAnnulus (E := E) (r * a) (r * b) : Set E) =
      (openAnnulus (E := E) a b : Set E) := by
    ext x; simp [e, openAnnulus_def, norm_smul, Real.norm_of_nonneg hr.le, mul_lt_mul_iff_right₀ hr]
  have h1 : ∫⁻ x in (openAnnulus (E := E) a b : Set E), g (r • x) ∂μ =
      ENNReal.ofReal (r ^ finrank ℝ E)⁻¹ *
        ∫⁻ y in (openAnnulus (E := E) (r * a) (r * b) : Set E), g y ∂μ := by
    rw [show ∫⁻ x in (openAnnulus (E := E) a b : Set E), g (r • x) ∂μ =
        ∫⁻ y in (openAnnulus (E := E) (r * a) (r * b) : Set E), g y ∂(Measure.map e μ) by
      rw [← hpre, e.restrict_map μ, lintegral_map_equiv]; rfl,
      map_smul_measureEquiv hr, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
    mul_inv_cancel₀ (pow_pos hr _).ne', ENNReal.ofReal_one, one_mul]

private theorem locallyIntegrableOn_comp_smul_openAnnulus {r a b : ℝ} (hr : 0 < r) {f : E → ℝ}
    (hf : LocallyIntegrableOn f (openAnnulus (E := E) (r * a) (r * b) : Set E) μ) :
    LocallyIntegrableOn (fun x ↦ f (r • x)) (openAnnulus (E := E) a b : Set E) μ := by
  refine (locallyIntegrableOn_iff (openAnnulus a b).isOpen.isLocallyClosed).2 fun K hKsub hK ↦ ?_
  have hint : IntegrableOn f (r • K) μ := hf.integrableOn_compact_subset
    (by rw [← smul_openAnnulus (E := E) hr]; exact Set.smul_set_mono hKsub)
    (hK.image (continuous_const_smul r))
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv
  have hpre : e ⁻¹' (r • K) = K := by ext x; simp [e, smul_mem_smul_set_iff₀ hr.ne']
  have h2 : Integrable f ((Measure.map e μ).restrict (r • K)) := by
    rw [map_smul_measureEquiv hr, Measure.restrict_smul]
    exact hint.smul_measure ENNReal.ofReal_ne_top
  rw [e.restrict_map μ (r • K), hpre] at h2; exact (integrable_map_equiv e f).1 h2

private theorem exists_scaled_annulus_poincare_and_mean_osc (hd : 2 ≤ finrank ℝ E) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) :
    ∃ (K₁ K₂ : ℝ≥0∞), K₁ ≠ ⊤ ∧ K₂ ≠ ⊤ ∧
      ∀ (r : ℝ), 0 < r → ∀ f : E → ℝ,
        LocallyIntegrableOn f (openAnnulus (E := E) (r / 8) (8 * r) : Set E) μ →
        eLpNorm (fun x ↦ f x - ⨍ y in (openAnnulus (E := E) (r / 2) r : Set E), f y ∂μ) p
            (μ.restrict (openAnnulus (E := E) (r / 2) r : Set E)) ≤
          K₁ * totalVariationOn μ (openAnnulus (r / 8) (8 * r)) f ∧
        ‖(⨍ y in (openAnnulus (E := E) (r / 2) r : Set E), f y ∂μ) -
            (⨍ y in (openAnnulus (E := E) r (2 * r) : Set E), f y ∂μ)‖ₑ ≤
          K₂ * ENNReal.ofReal (r / r ^ finrank ℝ E) *
            totalVariationOn μ (openAnnulus (r / 8) (8 * r)) f := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hunit⟩ := exists_unit_annulus_poincare_and_mean_osc (μ := μ) hd hp
  refine ⟨K₁, K₂, hK₁, hK₂, fun r hr f hf ↦ ?_⟩
  have hr1 : r * (1 / 8 : ℝ) = r / 8 := mul_one_div r 8
  have hr3 : r * (1 / 2 : ℝ) = r / 2 := mul_one_div r 2
  have hu_loc : LocallyIntegrableOn (fun x ↦ f (r • x)) (openAnnulus (E := E) (1 / 8) 8 : Set E)
      μ := locallyIntegrableOn_comp_smul_openAnnulus hr (by rwa [hr1, mul_comm r 8])
  obtain ⟨hpoinc, hosc⟩ := hunit (fun x ↦ f (r • x)) hu_loc
  have hvar_scale : totalVariationOn μ (openAnnulus (1 / 8) 8) (fun x ↦ f (r • x)) =
      ENNReal.ofReal (r / r ^ finrank ℝ E) *
        totalVariationOn μ (openAnnulus (r / 8) (8 * r)) f := by
    simpa only [abs_of_pos hr] using totalVariationOn_comp_smul (r := r) (fun x hx ↦ by
      rw [SetLike.mem_coe, mem_openAnnulus, norm_smul, Real.norm_of_nonneg hr.le]
      rw [SetLike.mem_coe, mem_openAnnulus] at hx
      exact ⟨by linarith [mul_lt_mul_of_pos_left hx.1 hr],
        by linarith [mul_lt_mul_of_pos_left hx.2 hr]⟩) (fun y hy ↦ by
      rw [SetLike.mem_coe, mem_openAnnulus, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      rw [SetLike.mem_coe, mem_openAnnulus] at hy
      exact ⟨(lt_inv_mul_iff₀ hr).2 (by linarith [hy.1]),
        (inv_mul_lt_iff₀ hr).2 (by linarith [hy.2])⟩)
  have havg₁ := (setAverage_comp_smul_openAnnulus (μ := μ) (a := 1 / 2) (b := 1) hr f).trans
    (by rw [hr3, mul_one])
  have havg₂ := (setAverage_comp_smul_openAnnulus (μ := μ) (a := 1) (b := 2) hr f).trans
    (by rw [mul_one, mul_comm r 2])
  rw [havg₁, hvar_scale] at hpoinc; rw [havg₁, havg₂, hvar_scale, ← mul_assoc] at hosc
  refine ⟨?_, hosc⟩
  have hp0 : p ≠ 0 := hp.symm.pos.ne'
  set c := ⨍ y in (openAnnulus (E := E) (r / 2) r : Set E), f y ∂μ
  have hnorm_scale :
      eLpNorm (fun x ↦ f x - c) p (μ.restrict (openAnnulus (E := E) (r / 2) r : Set E)) =
        ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * eLpNorm (fun x ↦ f (r • x) - c) p
          (μ.restrict (openAnnulus (E := E) (1 / 2) 1 : Set E)) := by
    rw [eLpNorm_nnreal_eq_lintegral hp0 (f := fun x ↦ f x - c)
        ((hf.mono_set (openAnnulus_mono (by linarith) (by linarith))).aestronglyMeasurable.sub
          aestronglyMeasurable_const),
      eLpNorm_nnreal_eq_lintegral hp0 (f := fun x ↦ f (r • x) - c)
        ((hu_loc.mono_set (openAnnulus_mono (by norm_num) (by norm_num))).aestronglyMeasurable.sub
          aestronglyMeasurable_const)]
    have hlint := setLIntegral_comp_smul_openAnnulus (μ := μ) (a := 1 / 2) (b := 1) hr
      (fun y ↦ ‖f y - c‖ₑ ^ (p : ℝ))
    rw [hr3, mul_one] at hlint; rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1; rw [ENNReal.ofReal_rpow_of_pos (pow_pos hr _), ← Real.rpow_natCast,
      ← Real.rpow_mul hr.le, nat_mul_one_div_conj_eq_pred hd hp, Real.rpow_natCast]
  have hcancel : ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * ENNReal.ofReal (r / r ^ finrank ℝ E) =
      1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _),
      show r ^ (finrank ℝ E - 1) * (r / r ^ finrank ℝ E) = 1 by
        rw [← mul_div_assoc, ← pow_succ, show finrank ℝ E - 1 + 1 = finrank ℝ E by omega,
          div_self (pow_pos hr _).ne'], ENNReal.ofReal_one]
  exact (hnorm_scale.le.trans (mul_le_mul_right hpoinc _)).trans_eq
    (by rw [show ENNReal.ofReal (r ^ (finrank ℝ E - 1)) *
      (K₁ * (ENNReal.ofReal (r / r ^ finrank ℝ E) *
        totalVariationOn μ (openAnnulus (r / 8) (8 * r)) f)) =
      (ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * ENNReal.ofReal (r / r ^ finrank ℝ E)) *
        (K₁ * totalVariationOn μ (openAnnulus (r / 8) (8 * r)) f) by ring, hcancel, one_mul])

private theorem ball_ae_eq_iUnion_dyadic_openAnnulus [Nontrivial E] {R : ℝ} (hR : 0 < R) :
    ball (0 : E) R =ᵐ[μ]
      ⋃ n : ℕ, (openAnnulus (E := E) (((2 : ℝ)⁻¹ ^ n * R) / 2) ((2 : ℝ)⁻¹ ^ n * R) : Set E) := by
  set r : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ n * R
  set A : ℕ → Set E := fun n ↦ (openAnnulus (E := E) (r n / 2) (r n) : Set E)
  refine ae_eq_set.2 ⟨measure_mono_null ?_ (measure_union_null_iff.2
      ⟨μ.addHaar_sphere 0 0, measure_iUnion_null fun n ↦ μ.addHaar_sphere 0 (r n / 2)⟩), ?_⟩
  · intro x ⟨hxB, hxU⟩; rw [mem_ball_zero_iff] at hxB
    by_cases hx0 : x = 0
    · exact Or.inl (by simp [hx0])
    · right
      have htend : Tendsto r atTop (𝓝 0) := by
        simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
          (by norm_num) (by norm_num)).mul_const R
      obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds (norm_pos_iff.2 hx0))).exists
      have hex : ∃ n : ℕ, r (n + 1) ≤ ‖x‖ := ⟨N, (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ N)) hR.le).trans hN.le⟩
      classical
      set n := Nat.find hex; have hn : r (n + 1) ≤ ‖x‖ := Nat.find_spec hex
      rw [show r (n + 1) = r n / 2 by dsimp [r]; rw [pow_succ]; ring] at hn
      have hlt : ‖x‖ < r n := by
        cases hnc : n with
        | zero => simpa [r] using hxB
        | succ m => exact not_le.1 (Nat.find_min hex (show m < Nat.find hex by omega))
      rcases eq_or_lt_of_le hn with heq | hgt
      · exact mem_iUnion.2 ⟨n, by rw [mem_sphere_zero_iff_norm]; exact heq.symm⟩
      · exact absurd (mem_iUnion.2 ⟨n, (show x ∈ A n from ⟨hgt, hlt⟩)⟩) hxU
  · have hsub : (⋃ n : ℕ, A n) ⊆ ball (0 : E) R := iUnion_subset fun n x hx ↦
      mem_ball_zero_iff.2 (hx.2.trans_le <| by
        simpa [r] using mul_le_mul_of_nonneg_right
          (pow_le_one₀ (a := (2 : ℝ)⁻¹) (by positivity) (by norm_num) (n := n)) hR.le)
    rw [sdiff_eq_empty.2 hsub, measure_empty]

private theorem tsum_mul_enorm_sub_avg_rpow_lt_top (hd : 2 ≤ finrank ℝ E) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) {R : ℝ} (hR : 0 < R)
    {K₂ : ℝ≥0∞} (hK₂ : K₂ ≠ ⊤) {c : ℕ → ℝ} {v : ℕ → ℝ≥0∞}
    (hv_ne : ∀ k, v k ≠ ⊤) (htsum_vp : (∑' k : ℕ, (v k) ^ (p : ℝ)) < ⊤)
    (hadj : ∀ k : ℕ, ‖c (k + 1) - c k‖ₑ ≤
      K₂ * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * R) / ((2 : ℝ)⁻¹ ^ (k + 1) * R) ^ finrank ℝ E) *
        v (k + 1)) :
    (∑' n : ℕ,
      μ (openAnnulus (E := E) (((2 : ℝ)⁻¹ ^ n * R) / 2) ((2 : ℝ)⁻¹ ^ n * R) : Set E) *
        ‖c n - c 0‖ₑ ^ (p : ℝ)) < ⊤ := by
  set r : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ n * R
  set A : ℕ → Set E := fun n ↦ (openAnnulus (E := E) (r n / 2) (r n) : Set E)
  have hr_pos (n : ℕ) : 0 < r n := by positivity
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.symm.lt.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := hp.symm.pos
  set B : ℝ≥0∞ :=
    μ (ball (0 : E) 1) ^ (1 / (p : ℝ)) * K₂ * ENNReal.ofReal ((2 : ℝ) ^ (finrank ℝ E - 1))
  have hB_ne : B ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne) hK₂)
    ENNReal.ofReal_ne_top
  have hterm (n : ℕ) : μ (A n) * ‖c n - c 0‖ₑ ^ (p : ℝ) ≤ B ^ (p : ℝ) *
      ∑ k ∈ Finset.range n, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (n - k)) * (v (k + 1)) ^ (p : ℝ) := by
    have hμAn_rpow : μ (A n) ^ (1 / (p : ℝ)) ≤
        ENNReal.ofReal ((r n) ^ (finrank ℝ E - 1)) * μ (ball (0 : E) 1) ^ (1 / (p : ℝ)) := by
      have hμAn : μ (A n) ≤ ENNReal.ofReal ((r n) ^ finrank ℝ E) * μ (ball (0 : E) 1) :=
        (measure_mono (fun _ (hx : _ ∈ A n) ↦ mem_ball_zero_iff.2 hx.2)).trans_eq
          (μ.addHaar_ball_of_pos 0 (hr_pos n))
      refine ((ENNReal.rpow_le_rpow hμAn (by positivity)).trans_eq
        (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))).trans_eq ?_
      congr 1; rw [ENNReal.ofReal_rpow_of_pos (pow_pos (hr_pos n) _), ← Real.rpow_natCast,
        ← Real.rpow_mul (hr_pos n).le, nat_mul_one_div_conj_eq_pred hd hp, Real.rpow_natCast]
    have htele : ‖c n - c 0‖ₑ ≤ ∑ k ∈ Finset.range n, ‖c (k + 1) - c k‖ₑ := by
      rw [← Finset.sum_range_sub c n]; exact eNorm_sum_le (Finset.range n) (fun k ↦ c (k + 1) - c k)
    have hratio : ∀ k ∈ Finset.range n,
        (r n) ^ (finrank ℝ E - 1) * (r (k + 1) / (r (k + 1)) ^ finrank ℝ E) ≤
          (2 : ℝ) ^ (finrank ℝ E - 1) * ((2 : ℝ)⁻¹) ^ (n - k) := fun k hk ↦ by
      have hkn : k < n := Finset.mem_range.1 hk
      have hsimp : r (k + 1) / (r (k + 1)) ^ finrank ℝ E = ((r (k + 1)) ^ (finrank ℝ E - 1))⁻¹ := by
        rw [show (r (k + 1)) ^ finrank ℝ E = (r (k + 1)) ^ (finrank ℝ E - 1) * r (k + 1) by
          rw [← pow_succ, show finrank ℝ E - 1 + 1 = finrank ℝ E by omega],
          mul_comm, div_mul_eq_div_div, div_self (hr_pos (k + 1)).ne', one_div]
      rw [hsimp, ← div_eq_mul_inv, ← div_pow, show r n / r (k + 1) = (2 : ℝ) * ((2 : ℝ)⁻¹) ^ (n - k)
        by dsimp [r]; rw [mul_div_mul_right _ _ hR.ne',
          show ((2 : ℝ)⁻¹) ^ n = ((2 : ℝ)⁻¹) ^ (n - k) * ((2 : ℝ)⁻¹) ^ k by
            rw [← pow_add, show (n - k) + k = n by omega], pow_succ]; field_simp, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← pow_mul]; exact pow_le_pow_of_le_one (by positivity) (by norm_num)
        (Nat.le_mul_of_pos_right _ (by omega))
    have hbase : μ (A n) ^ (1 / (p : ℝ)) * ‖c n - c 0‖ₑ ≤
        B * ∑ k ∈ Finset.range n, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (n - k)) * v (k + 1) := by
      refine ((mul_le_mul' hμAn_rpow htele).trans_eq (Finset.mul_sum _ _ _)).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have h1 : (ENNReal.ofReal ((r n) ^ (finrank ℝ E - 1)) * μ (ball (0 : E) 1) ^ (1 / (p : ℝ))) *
          ‖c (k + 1) - c k‖ₑ ≤ (μ (ball (0 : E) 1) ^ (1 / (p : ℝ)) * K₂) *
          (ENNReal.ofReal ((r n) ^ (finrank ℝ E - 1)) *
            ENNReal.ofReal (r (k + 1) / (r (k + 1)) ^ finrank ℝ E)) * v (k + 1) :=
        (mul_le_mul_right (hadj k) _).trans_eq (by ring)
      have hle := ENNReal.ofReal_le_ofReal (hratio k hk)
      rw [ENNReal.ofReal_mul (pow_nonneg (hr_pos n).le _),
        ENNReal.ofReal_mul (by positivity)] at hle
      exact h1.trans
        ((mul_le_mul_left (mul_le_mul_right hle _) _).trans_eq (by simp only [B]; ring))
    have hjensen :
        (∑ k ∈ Finset.range n, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (n - k)) * v (k + 1)) ^ (p : ℝ) ≤
          ∑ k ∈ Finset.range n, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (n - k)) * (v (k + 1)) ^ (p : ℝ) := by
      conv_lhs => arg 1; arg 2; ext k; rw [← ENNReal.ofReal_toReal (hv_ne (k + 1)),
        ← ENNReal.ofReal_mul (by positivity)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
        ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hp_pos.le]
      refine (ENNReal.ofReal_le_ofReal (rpow_sum_mul_le_sum_mul_rpow (Finset.range n) hp_ge1
        (w := fun k ↦ ((2 : ℝ)⁻¹) ^ (n - k)) (x := fun k ↦ (v (k + 1)).toReal)
        (fun _ _ ↦ by positivity) (fun _ _ ↦ ENNReal.toReal_nonneg)
        (sum_range_half_pow_sub_le_one n))).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      exact Finset.sum_le_sum fun k _ ↦ by
        rw [ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
          ENNReal.ofReal_toReal (hv_ne (k + 1))]
    have hrp := ENNReal.rpow_le_rpow hbase hp_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le] at hrp
    exact hrp.trans (mul_le_mul_right hjensen _)
  have hshift_le : (∑' k : ℕ, (v (k + 1)) ^ (p : ℝ)) ≤ ∑' k : ℕ, (v k) ^ (p : ℝ) :=
    ENNReal.tsum_le_of_sum_range_le fun N ↦
      (show ∑ k ∈ Finset.range N, (v (k + 1)) ^ (p : ℝ) ≤
        ∑ k ∈ Finset.range (N + 1), (v k) ^ (p : ℝ) by
        rw [Finset.sum_range_succ']; exact le_add_right le_rfl).trans
          (sum_le_tsum (Finset.range (N + 1)))
  exact ((tsum_le_tsum hterm).trans_eq ENNReal.tsum_mul_left).trans_lt <|
    (mul_le_mul_right ((tsum_sum_range_half_pow_mul_le _).trans hshift_le) _).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp_pos.le hB_ne) htsum_vp)

private theorem memLp_ball_of_forall_openAnnulus (hd : 2 ≤ finrank ℝ E) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (finrank ℝ E) p) {f : E → ℝ}
    (hloc : ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ →
      LocallyIntegrableOn f (openAnnulus (E := E) r₁ r₂ : Set E) μ)
    (hvar : ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ → totalVariationOn μ (openAnnulus r₁ r₂) f ≤ C)
    {R : ℝ} (hR : 0 < R) : MemLp f p (μ.restrict (ball (0 : E) R)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨K₁, K₂, hK₁, hK₂, hscale⟩ := exists_scaled_annulus_poincare_and_mean_osc (μ := μ) hd hp
  set r : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ n * R
  set A : ℕ → Set E := fun n ↦ (openAnnulus (E := E) (r n / 2) (r n) : Set E)
  set c : ℕ → ℝ := fun n ↦ ⨍ y in A n, f y ∂μ
  set v : ℕ → ℝ≥0∞ := fun n ↦ totalVariationOn μ (openAnnulus (r n / 8) (8 * r n)) f
  have hr_pos (n : ℕ) : 0 < r n := by positivity
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro m n hne; wlog hmn : m < n generalizing m n
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.1 hmn) hne.symm)).symm
    rw [Function.onFun, Set.disjoint_left]; intro x hxm hxn
    have hle : r n ≤ r m / 2 := (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) (by norm_num) hmn) hR.le).trans_eq
      (by dsimp [r]; rw [pow_succ]; ring)
    linarith [hxm.1, hxn.2]
  have hball_ae := ball_ae_eq_iUnion_dyadic_openAnnulus (μ := μ) hR
  have htsum_v : ∑' k, v k ≤ 6 * C := tsum_totalVariationOn_dyadic_annuli_le hR hloc hvar
  have h6C_ne : 6 * C ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hC
  have hv_le (k : ℕ) : v k ≤ 6 * C := (le_tsum v k).trans htsum_v
  have hf_meas : AEStronglyMeasurable f (μ.restrict (ball (0 : E) R)) := by
    rw [Measure.restrict_congr_set hball_ae]
    exact aestronglyMeasurable_iUnion_iff.2 fun n ↦
      (hloc (r n / 2) (r n) (by positivity) (by linarith [hr_pos n])).aestronglyMeasurable
  have hp0 : p ≠ 0 := hp.symm.pos.ne'; have hp_pos : (0 : ℝ) < (p : ℝ) := hp.symm.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.symm.lt.le
  have htsum_vp_lt : (∑' k : ℕ, (v k) ^ (p : ℝ)) < ⊤ := by
    have hterm (k : ℕ) : (v k) ^ (p : ℝ) ≤ (6 * C) ^ ((p : ℝ) - 1) * v k := by
      rw [show (v k) ^ (p : ℝ) = (v k) ^ ((p : ℝ) - 1) * (v k) ^ (1 : ℝ) by
          rw [← ENNReal.rpow_add_of_nonneg ((p : ℝ) - 1) 1 (by linarith) zero_le_one]; ring_nf,
        ENNReal.rpow_one]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (hv_le k) (by linarith)) (v k)
    exact ((tsum_le_tsum hterm).trans_eq ENNReal.tsum_mul_left).trans_lt <|
      (mul_le_mul_right htsum_v _).trans_lt <|
        ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) h6C_ne) h6C_ne.lt_top
  have hpart1 : (∑' n : ℕ, ∫⁻ x in A n, ‖f x - c n‖ₑ ^ (p : ℝ) ∂μ) < ⊤ := by
    have hterm (n : ℕ) :
        ∫⁻ x in A n, ‖f x - c n‖ₑ ^ (p : ℝ) ∂μ ≤ K₁ ^ (p : ℝ) * (v n) ^ (p : ℝ) := by
      have hpn := (hscale (r n) (hr_pos n) f
        (hloc (r n / 8) (8 * r n) (by positivity) (by linarith [hr_pos n]))).1
      rw [eLpNorm_nnreal_eq_lintegral hp0 (f := fun x ↦ f x - c n) ((hloc (r n / 2) (r n)
        (by positivity) (by linarith [hr_pos n])).aestronglyMeasurable.sub
        aestronglyMeasurable_const)] at hpn
      have hrp := ENNReal.rpow_le_rpow hpn hp_pos.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le] at hrp
    exact ((tsum_le_tsum hterm).trans_eq ENNReal.tsum_mul_left).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp_pos.le hK₁) htsum_vp_lt)
  have hpart2 : (∑' n : ℕ, μ (A n) * ‖c n - c 0‖ₑ ^ (p : ℝ)) < ⊤ :=
    tsum_mul_enorm_sub_avg_rpow_lt_top (μ := μ) hd hp hR hK₂
      (fun k ↦ ne_top_of_le_ne_top h6C_ne (hv_le k)) htsum_vp_lt fun k ↦ by
        have hosc := (hscale (r (k + 1)) (hr_pos (k + 1)) f
          (hloc (r (k + 1) / 8) (8 * r (k + 1)) (by positivity)
            (by linarith [hr_pos (k + 1)]))).2
        have h2r : 2 * r (k + 1) = r k := by dsimp [r]; rw [pow_succ]; ring
        rwa [show (openAnnulus (E := E) (r (k + 1)) (2 * r (k + 1)) : Set E) = A k by
          simp only [A, h2r, show r k / 2 = r (k + 1) by linarith]] at hosc
  have hmem_sub : MemLp (fun x ↦ f x - c 0) p (μ.restrict (ball (0 : E) R)) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.coe_ne_zero.mpr hp0),
      eLpNorm_nnreal_eq_lintegral hp0 (f := fun x ↦ f x - c 0)
        (hf_meas.sub aestronglyMeasurable_const)]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    rw [Measure.restrict_congr_set hball_ae,
      lintegral_iUnion (fun _ ↦ (openAnnulus _ _).isOpen.measurableSet) hA_disj]
    have hsplit_n (n : ℕ) : ∫⁻ x in A n, ‖f x - c 0‖ₑ ^ (p : ℝ) ∂μ ≤
        (2 : ℝ≥0∞) ^ (p : ℝ) * (∫⁻ x in A n, ‖f x - c n‖ₑ ^ (p : ℝ) ∂μ) +
          (2 : ℝ≥0∞) ^ (p : ℝ) * (μ (A n) * ‖c n - c 0‖ₑ ^ (p : ℝ)) := by
      have hpt (x : E) : ‖f x - c 0‖ₑ ^ (p : ℝ) ≤
          (2 : ℝ≥0∞) ^ (p : ℝ) * ‖f x - c n‖ₑ ^ (p : ℝ) +
            (2 : ℝ≥0∞) ^ (p : ℝ) * ‖c n - c 0‖ₑ ^ (p : ℝ) := by
        have hle : ‖f x - c 0‖ₑ ≤ 2 * max ‖f x - c n‖ₑ ‖c n - c 0‖ₑ :=
          (enorm_sub_le_add _ _ _).trans
            (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
        refine ((ENNReal.rpow_le_rpow hle hp_pos.le).trans_eq
          (ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le)).trans ?_
        rw [← mul_add]; refine mul_le_mul_right ?_ _
        rcases le_total ‖f x - c n‖ₑ ‖c n - c 0‖ₑ with h | h
        · rw [max_eq_right h]; exact le_add_left le_rfl
        · rw [max_eq_left h]; exact le_add_right le_rfl
      refine (lintegral_mono hpt).trans_eq ?_
      rw [lintegral_add_right _ measurable_const,
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le (by norm_num)),
        setLIntegral_const]; ring
    have h2p : (2 : ℝ≥0∞) ^ (p : ℝ) < ⊤ := ENNReal.rpow_lt_top_of_nonneg hp_pos.le (by norm_num)
    exact ((tsum_le_tsum hsplit_n).trans_eq (by
      rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left])).trans_lt
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top h2p hpart1, ENNReal.mul_lt_top h2p hpart2⟩)
  have : IsFiniteMeasure (μ.restrict (ball (0 : E) R)) := ⟨by simpa using measure_ball_lt_top⟩
  simpa only [show (fun x ↦ f x - c 0) + (fun _ ↦ c 0) = f by ext; simp] using
    hmem_sub.add (memLp_const (c 0))

private theorem tendsto_integral_fderiv_radial_cutoff (hd : 2 ≤ finrank ℝ E) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) {f : E → ℝ} (hloc_f : LocallyIntegrable f μ)
    {R L : ℝ} (hL_nn : 0 ≤ L) (hmem : MemLp f p (μ.restrict (ball (0 : E) R)))
    {φ : 𝓓((⊤ : Opens E), E)} (hφ : ∀ x, ‖φ x‖ ≤ 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_3lt : ∀ n, 3 * ε n < R)
    (hε_tend : Tendsto ε atTop (𝓝 0)) {η : ℕ → E → ℝ}
    (hη_grad : ∀ n x, ‖fderiv ℝ (η n) x‖ ≤ L / ε n)
    (hη_zero_out : ∀ n x, 3 * ε n < ‖x‖ → fderiv ℝ (η n) x = 0) :
    Tendsto (fun n ↦ ∫ x, fderiv ℝ (η n) x (φ x) * f x ∂μ) atTop (𝓝 0) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hd_pos : (0 : ℝ) < finrank ℝ E := by exact_mod_cast (show 0 < finrank ℝ E by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := hp.symm.pos
  have hconj_real : Real.HolderConjugate (finrank ℝ E : ℝ) (p : ℝ) :=
    ⟨by rw [inv_one]; simpa using congrArg NNReal.toReal hp.inv_add_inv_eq_one, hd_pos, hp_pos⟩
  have hf_ball_lt : (∫⁻ x in ball (0 : E) R, ‖f x‖ₑ ^ (p : ℝ) ∂μ) < ⊤ := by
    have h := hmem.eLpNorm_lt_top
    rw [eLpNorm_nnreal_eq_lintegral hp.symm.pos.ne' hmem.aestronglyMeasurable] at h
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at h; exact lt_irrefl ⊤ h
  have htail_zero : Tendsto (fun n ↦ ∫⁻ x in closedBall (0 : E) (3 * ε n),
      ‖f x‖ₑ ^ (p : ℝ) ∂μ) atTop (𝓝 0) := by
    have hrew (n : ℕ) : (∫⁻ x in closedBall (0 : E) (3 * ε n), ‖f x‖ₑ ^ (p : ℝ) ∂μ) =
        ∫⁻ x in ball (0 : E) R,
          (closedBall (0 : E) (3 * ε n)).indicator (fun y ↦ ‖f y‖ₑ ^ (p : ℝ)) x ∂μ := by
      rw [setLIntegral_indicator measurableSet_closedBall, inter_eq_left.2 fun x hx ↦
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt (hε_3lt n))]
    simp_rw [hrew]
    simpa using tendsto_lintegral_of_dominated_convergence' (μ := μ.restrict (ball (0 : E) R))
      (F := fun n x ↦ (closedBall (0 : E) (3 * ε n)).indicator (fun y ↦ ‖f y‖ₑ ^ (p : ℝ)) x)
      (f := fun _ ↦ (0 : ℝ≥0∞)) (bound := fun x ↦ ‖f x‖ₑ ^ (p : ℝ))
      (fun n ↦ (hmem.aestronglyMeasurable.aemeasurable.eNorm.pow_const
        (p : ℝ)).indicator measurableSet_closedBall)
      (fun n ↦ .of_forall fun x ↦ indicator_le_self _ _ x) hf_ball_lt.ne <| by
        filter_upwards [ae_restrict_of_ae (show ∀ᵐ x ∂μ, x ≠ 0 by rw [ae_iff]; simp)] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(by simpa using hε_tend.const_mul 3 :
          Tendsto (fun n ↦ 3 * ε n) atTop (𝓝 0)).eventually (Iio_mem_nhds (norm_pos_iff.2 hx))]
          with n hn
        rw [indicator_of_notMem (by rw [mem_closedBall_zero_iff, not_le]; exact mem_Iio.1 hn)]
  set K_err : ℝ≥0∞ := ENNReal.ofReal (3 * L) * μ (ball (0 : E) 1) ^ (1 / (finrank ℝ E : ℝ))
  have hK_err_ne : K_err ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne)
  have hbound_err (n : ℕ) : ENNReal.ofReal ‖∫ x, fderiv ℝ (η n) x (φ x) * f x ∂μ‖ ≤
      K_err * (∫⁻ x in closedBall (0 : E) (3 * ε n), ‖f x‖ₑ ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ)) := by
    have hεn : 0 < ε n := hε_pos n
    have h1 : ENNReal.ofReal ‖∫ x, fderiv ℝ (η n) x (φ x) * f x ∂μ‖ ≤
        ENNReal.ofReal (L / ε n) * ∫⁻ x in closedBall (0 : E) (3 * ε n), ‖f x‖ₑ ∂μ := by
      have h0 : ENNReal.ofReal ‖∫ x, fderiv ℝ (η n) x (φ x) * f x ∂μ‖ ≤
          ∫⁻ x, ‖fderiv ℝ (η n) x (φ x) * f x‖ₑ ∂μ := by
        rw [ofReal_norm]; exact eNorm_integral_le_lintegral_eNorm _
      refine h0.trans ((lintegral_mono fun x ↦ ?_).trans_eq (by
        rw [lintegral_indicator measurableSet_closedBall,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]))
      by_cases hx : x ∈ closedBall (0 : E) (3 * ε n)
      · rw [indicator_of_mem hx, eNorm_mul, ← ofReal_norm]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal <| (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul (hη_grad n x) (hφ x) (norm_nonneg _)
            (by positivity)).trans_eq (mul_one _))) _
      · rw [indicator_of_notMem hx, hη_zero_out n x (not_le.1 (mt mem_closedBall_zero_iff.2 hx)),
          zero_apply, zero_mul, eNorm_zero]
    have hholder : ∫⁻ x in closedBall (0 : E) (3 * ε n), ‖f x‖ₑ ∂μ ≤
        (μ (closedBall (0 : E) (3 * ε n))) ^ (1 / (finrank ℝ E : ℝ)) *
          (∫⁻ x in closedBall (0 : E) (3 * ε n), ‖f x‖ₑ ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ)) := by
      simpa [ENNReal.one_rpow, setLIntegral_const] using
        ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (closedBall (0 : E) (3 * ε n)))
          hconj_real aemeasurable_const
          (hloc_f.aestronglyMeasurable.mono_measure Measure.restrict_le_self).eNorm
          (f := fun _ ↦ (1 : ℝ≥0∞))
    have hvol : ENNReal.ofReal (L / ε n) *
        (μ (closedBall (0 : E) (3 * ε n))) ^ (1 / (finrank ℝ E : ℝ)) = K_err := by
      rw [μ.addHaar_closedBall 0 (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        show ENNReal.ofReal ((3 * ε n) ^ finrank ℝ E) ^ (1 / (finrank ℝ E : ℝ)) =
          ENNReal.ofReal (3 * ε n) by
          rw [ENNReal.ofReal_rpow_of_pos (pow_pos (by positivity) _), ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity), mul_one_div_cancel hd_pos.ne', Real.rpow_one],
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        show (L / ε n) * (3 * ε n) = 3 * L by field_simp [hεn.ne']]
    exact (h1.trans (mul_le_mul_right hholder _)).trans_eq (by rw [← mul_assoc, hvol])
  have hrhs_tend : Tendsto (fun n ↦ K_err *
      (∫⁻ x in closedBall (0 : E) (3 * ε n), ‖f x‖ₑ ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ)))
      atTop (𝓝 0) := by
    have hrp := (ENNReal.continuous_rpow_const (y := 1 / (p : ℝ)).tendsto 0).comp htail_zero
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at hrp
    simpa using ENNReal.Tendsto.const_mul hrp (Or.inr hK_err_ne)
  have htoReal : Tendsto (fun n ↦ (ENNReal.ofReal ‖∫ x, fderiv ℝ (η n) x (φ x) * f x ∂μ‖).toReal)
      atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend
        (fun _ ↦ bot_le) hbound_err)
  rw [ENNReal.toReal_zero] at htoReal
  exact htoReal.congr fun n ↦ ENNReal.toReal_ofReal (norm_nonneg _)

/-- **Annulus exhaustion (all-annuli form).**
Let `E` have dimension `d ≥ 2`, `C < ∞`, and suppose `f : E → ℝ` is locally integrable on every
open annulus `A(r₁, r₂)` (`0 < r₁ < r₂`) with `totalVariationOn μ (openAnnulus r₁ r₂) f ≤ C`.
Then `f` is locally integrable on `E` and `totalVariationOn μ ⊤ f ≤ C`. -/
theorem locallyIntegrable_and_totalVariationOn_le_of_forall_openAnnulus
    (hd : 2 ≤ finrank ℝ E) {C : ℝ≥0∞} (hC : C ≠ ⊤) {f : E → ℝ}
    (hloc : ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ →
      LocallyIntegrableOn f (openAnnulus (E := E) r₁ r₂ : Set E) μ)
    (hvar : ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ → totalVariationOn μ (openAnnulus r₁ r₂) f ≤ C) :
    LocallyIntegrable f μ ∧ totalVariationOn μ ⊤ f ≤ C := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set p : ℝ≥0 := NNReal.conjExponent (finrank ℝ E)
  have hp : NNReal.HolderConjugate (finrank ℝ E) p :=
    NNReal.HolderConjugate.conjExponent (by exact_mod_cast (show 1 < finrank ℝ E by omega))
  have hp1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp.symm.lt.le
  have hmem_ball : ∀ R > 0, MemLp f p (μ.restrict (ball (0 : E) R)) := fun R hR ↦
    memLp_ball_of_forall_openAnnulus hd hC hp hloc hvar hR
  have hloc_f : LocallyIntegrable f μ := by
    rw [locallyIntegrable_iff]; intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E)
    have : IsFiniteMeasure (μ.restrict (ball (0 : E) (max R 1))) :=
      ⟨by simpa using measure_ball_lt_top⟩
    have hint : IntegrableOn f (ball (0 : E) (max R 1)) μ := memLp_one_iff_integrable.1
      ((hmem_ball (max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right R 1))).mono_exponent hp1)
    exact hint.mono_set (hR.trans (ball_subset_ball (le_max_left R 1)))
  refine ⟨hloc_f, totalVariationOn_le_iff.2 fun φ hφ ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : E)
  set R := max R₀ 1; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have htsupp_φ : tsupport (φ : E → E) ⊆ ball (0 : E) R :=
    hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  set ε : ℕ → ℝ := fun n ↦ R / (4 * ((n : ℝ) + 1)); have hε_pos (n : ℕ) : 0 < ε n := by positivity
  have hε_3lt (n : ℕ) : 3 * ε n < R := by
    dsimp [ε]; rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ((n : ℝ) + 1))]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R / 4) :
      Tendsto (fun n : ℕ ↦ (R / 4) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0)).congr
      fun n ↦ by dsimp [ε]; field_simp
  set η : ℕ → E → ℝ := fun n x ↦ Real.smoothTransition ((‖x‖ - 2 * ε n) / ε n)
  have hη_props (n : ℕ) : ContDiff ℝ ∞ (η n) ∧ (∀ x, 0 ≤ η n x ∧ η n x ≤ 1) ∧
      (∀ x, ‖x‖ ≤ 2 * ε n → η n x = 0) ∧ (∀ x, 3 * ε n ≤ ‖x‖ → η n x = 1) ∧
      (∀ x, ‖fderiv ℝ (η n) x‖ ≤ L / ε n) ∧ (∀ x, 3 * ε n < ‖x‖ → fderiv ℝ (η n) x = 0) := by
    set ψn : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - 2 * ε n) / ε n)
    have hψn_cd : ContDiff ℝ ∞ ψn := Real.smoothTransition.contDiff.comp (by fun_prop)
    obtain ⟨hcd, hfderiv⟩ := contDiff_comp_norm_of_const_near_zero (E := E) hψn_cd
      (ε := 2 * ε n) (c := 0) (by linarith [hε_pos n]) fun t ht ↦
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (hε_pos n).le)
    refine ⟨hcd, fun _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      fun _ hx ↦ Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (hε_pos n).le),
      fun _ hx ↦ Real.smoothTransition.one_of_one_le ((one_le_div (hε_pos n)).2 (by linarith)),
      fun x ↦ (hfderiv x).trans ?_, fun x hx ↦ ?_⟩
    · have hd_ψ : HasDerivAt ψn (deriv Real.smoothTransition ((‖x‖ - 2 * ε n) / ε n) * (ε n)⁻¹)
          ‖x‖ := (Real.smoothTransition.contDiff.differentiable
            (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasDerivAt.comp ‖x‖
          (by simpa using ((hasDerivAt_id ‖x‖).sub_const (2 * ε n)).div_const (ε n))
      rw [hd_ψ.deriv, abs_mul, abs_of_pos (inv_pos.2 (hε_pos n)), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using hL _) (hε_pos n).le
    · have hev : η n =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
        exact Real.smoothTransition.one_of_one_le ((one_le_div (hε_pos n)).2 (by linarith))
      rw [hev.fderiv_eq, fderiv_const_apply]
  have hbound_n (n : ℕ) :
      ENNReal.ofReal (∫ x, (η n x * divergenceCLM φ x + fderiv ℝ (η n) x (φ x)) * f x ∂μ) ≤ C := by
    obtain ⟨hη_cd, hη_01, hη_zero, -, -, -⟩ := hη_props n
    have hη_tsupp : tsupport (η n) ⊆ {x : E | 2 * ε n ≤ ‖x‖} :=
      closure_minimal (fun x hx ↦ by by_contra hlt; exact hx (hη_zero x (not_le.1 hlt).le))
        (isClosed_le continuous_const continuous_norm)
    have htsupp_n : tsupport (fun x ↦ η n x • φ x) ⊆ (openAnnulus (E := E) (ε n) R : Set E) := by
      intro x hx
      have hlow : 2 * ε n ≤ ‖x‖ := hη_tsupp (tsupport_smul_subset_left (η n) (φ : E → E) hx)
      exact ⟨by linarith [hε_pos n],
        mem_ball_zero_iff.1 (htsupp_φ (tsupport_smul_subset_right (η n) (φ : E → E) hx))⟩
    let φn : 𝓓(openAnnulus (ε n) R, E) :=
      ⟨fun x ↦ η n x • φ x, hη_cd.smul φ.contDiff, φ.hasCompactSupport.smul_left, htsupp_n⟩
    have hφn_norm (x : E) : ‖φn x‖ ≤ 1 := by
      simp only [φn, coe_mk, norm_smul, Real.norm_of_nonneg (hη_01 x).1]
      exact (mul_le_of_le_one_right (hη_01 x).1 (hφ x)).trans (hη_01 x).2
    have hdiv_n (x : E) :
        divergenceCLM φn x = η n x * divergenceCLM φ x + fderiv ℝ (η n) x (φ x) := by
      rw [divergenceCLM_apply, divergenceCLM_apply]
      exact trace_fderiv_smul (hη_cd.differentiable (by simp) x)
        (φ.contDiff.differentiable (by simp) x)
    have h1 := ofReal_integral_le_totalVariationOn (μ := μ) (u := f) φn hφn_norm
    simp_rw [hdiv_n] at h1
    exact h1.trans (hvar (ε n) R (hε_pos n) (by linarith [hε_pos n, hε_3lt n]))
  have hmain_int : Integrable (fun x ↦ divergenceCLM φ x * f x) μ := by
    simpa using (divergenceCLM φ).integrable_smul (hloc_f.locallyIntegrableOn _)
  have hterm1_bound (n : ℕ) (x : E) : ‖η n x * (divergenceCLM φ x * f x)‖ ≤
      ‖divergenceCLM φ x * f x‖ := by
    rw [norm_mul, Real.norm_of_nonneg ((hη_props n).2.1 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) ((hη_props n).2.1 x).2
  have hterm1_int (n : ℕ) : Integrable (fun x ↦ η n x * (divergenceCLM φ x * f x)) μ :=
    hmain_int.norm.mono' ((hη_props n).1.continuous.aestronglyMeasurable.mul
      hmain_int.aestronglyMeasurable) (.of_forall (hterm1_bound n))
  have hterm2_int (n : ℕ) : Integrable (fun x ↦ fderiv ℝ (η n) x (φ x) * f x) μ := by
    have hcomp : HasCompactSupport (fun x ↦ fderiv ℝ (η n) x (φ x)) :=
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun x hx ↦
        subset_tsupport _ fun h0 ↦ hx (by simp [h0])
    exact integrable_mul_of_hasCompactSupport
      (((hη_props n).1.continuous_fderiv (by simp)).clm_apply φ.contDiff.continuous)
      hcomp (hloc_f.integrableOn_isCompact hcomp.isCompact)
  have htend1 : Tendsto (fun n ↦ ∫ x, η n x * (divergenceCLM φ x * f x) ∂μ) atTop
      (𝓝 (∫ x, divergenceCLM φ x * f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖divergenceCLM φ x * f x‖)
      (fun n ↦ (hterm1_int n).aestronglyMeasurable) hmain_int.norm
      (fun n ↦ .of_forall (hterm1_bound n)) ?_
    filter_upwards [show ∀ᵐ x ∂μ, x ≠ 0 by rw [ae_iff]; simp] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(by simpa using hε_tend.const_mul 3 :
      Tendsto (fun n ↦ 3 * ε n) atTop (𝓝 0)).eventually (Iio_mem_nhds (norm_pos_iff.2 hx))]
      with n hn
    rw [(hη_props n).2.2.2.1 x (mem_Iio.1 hn).le, one_mul]
  have htend2 := tendsto_integral_fderiv_radial_cutoff hd hp hloc_f ((norm_nonneg _).trans (hL 0))
    (hmem_ball R hR_pos) hφ hε_pos hε_3lt hε_tend
    (fun n ↦ (hη_props n).2.2.2.2.1) (fun n ↦ (hη_props n).2.2.2.2.2)
  have hsum_tend : Tendsto (fun n ↦ ENNReal.ofReal
      (∫ x, (η n x * divergenceCLM φ x + fderiv ℝ (η n) x (φ x)) * f x ∂μ)) atTop
      (𝓝 (ENNReal.ofReal (∫ x, divergenceCLM φ x * f x ∂μ))) := by
    have heq (n : ℕ) : (∫ x, (η n x * divergenceCLM φ x + fderiv ℝ (η n) x (φ x)) * f x ∂μ) =
        (∫ x, η n x * (divergenceCLM φ x * f x) ∂μ) + (∫ x, fderiv ℝ (η n) x (φ x) * f x ∂μ) := by
      rw [← integral_add (hterm1_int n) (hterm2_int n)]; congr 1 with x; ring
    simp_rw [heq]; exact ENNReal.tendsto_ofReal (by simpa using htend1.add htend2)
  exact le_of_tendsto hsum_tend (.of_forall hbound_n)

/-- **Annulus exhaustion in dimension `d ≥ 2`.**
Let `E` have dimension `d ≥ 2`, `C < ∞`, and let `a b : ℕ → ℝ` satisfy `a_n → 0` and `b_n → ∞`.
If `f : E → ℝ` is locally integrable on each open annulus `A(a_n, b_n)` with uniformly bounded
total variation `totalVariationOn μ (openAnnulus (a n) (b n)) f ≤ C`, then `f` is locally
integrable on `E` and `totalVariationOn μ ⊤ f ≤ C`. -/
theorem locallyIntegrable_and_totalVariationOn_le_of_annulus_exhaustion
    (hd : 2 ≤ finrank ℝ E) {C : ℝ≥0∞} (hC : C ≠ ⊤) {f : E → ℝ} {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop atTop)
    (hloc : ∀ n, LocallyIntegrableOn f (openAnnulus (E := E) (a n) (b n) : Set E) μ)
    (hvar : ∀ n, totalVariationOn μ (openAnnulus (a n) (b n)) f ≤ C) :
    LocallyIntegrable f μ ∧ totalVariationOn μ ⊤ f ≤ C := by
  have hex : ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ →
      ∃ n, openAnnulus (E := E) r₁ r₂ ≤ openAnnulus (a n) (b n) := fun r₁ r₂ hr₁ _ ↦ by
    obtain ⟨n, hn1, hn2⟩ :=
      ((ha.eventually (Iio_mem_nhds hr₁)).and (hb.eventually (eventually_gt_atTop r₂))).exists
    exact ⟨n, openAnnulus_mono hn1.le hn2.le⟩
  exact locallyIntegrable_and_totalVariationOn_le_of_forall_openAnnulus hd hC
    (fun r₁ r₂ hr₁ hr₁₂ ↦ by obtain ⟨n, hn⟩ := hex r₁ r₂ hr₁ hr₁₂; exact (hloc n).mono_set hn)
    (fun r₁ r₂ hr₁ hr₁₂ ↦ by
      obtain ⟨n, hn⟩ := hex r₁ r₂ hr₁ hr₁₂; exact (totalVariationOn_mono hn).trans (hvar n))

end AnnulusExhaustion

/-! ### Sharpness counterexample in dimension `1` -/

section DimOneCounterexample

/-- On `ℝ`, the Heaviside indicator `1_{(0, ∞)}` is locally constant on every open annulus
`A(a, b)` with `0 < a`, so its total variation on `A(a, b)` vanishes. -/
theorem totalVariationOn_indicator_Ioi_zero_openAnnulus {a b : ℝ} (ha : 0 < a) :
    totalVariationOn volume (openAnnulus a b) ((Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) = 0 := by
  let U₁ : Opens ℝ := ⟨Ioo (-b) (-a), isOpen_Ioo⟩
  let U₂ : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hdecomp : openAnnulus (E := ℝ) a b = U₁ ⊔ U₂ := by
    ext x; simp only [SetLike.mem_coe, mem_openAnnulus, Real.norm_eq_abs, Opens.coe_sup, mem_union,
      Opens.coe_mk, mem_Ioo, U₁, U₂]
    rcases lt_or_ge x 0 with hx | hx
    · rw [abs_of_neg hx]; exact ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨by linarith, by linarith⟩,
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩) fun ⟨h1, _⟩ ↦ by linarith⟩
    · rw [abs_of_nonneg hx]; exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ by linarith) id⟩
  have hU₁ : totalVariationOn volume U₁ ((Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) = 0 := by
    have hae : (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) =ᵐ[volume.restrict U₁] (0 : ℝ → ℝ) :=
      (ae_restrict_mem isOpen_Ioo.measurableSet).mono fun _ hx ↦
        indicator_of_notMem (not_lt.2 (by linarith [hx.2])) _
    rw [totalVariationOn_congr_ae hae, totalVariationOn_zero]
  have hU₂ : totalVariationOn volume U₂ ((Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) = 0 := by
    have hae : (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) =ᵐ[volume.restrict U₂] fun _ ↦ (1 : ℝ) :=
      (ae_restrict_mem isOpen_Ioo.measurableSet).mono fun _ hx ↦
        indicator_of_mem (ha.trans hx.1) _
    rw [totalVariationOn_congr_ae hae, totalVariationOn_const]
  have hli : LocallyIntegrableOn ((Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ))
      (U₁ ⊔ U₂ : Opens ℝ) volume :=
    ((locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ioi).locallyIntegrableOn _
  rw [hdecomp]
  exact le_antisymm ((totalVariationOn_sup_le hli).trans (by rw [hU₁, hU₂, add_zero])) bot_le

private theorem integral_divergenceCLM_indicator_Ioi (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x, divergenceCLM φ x * (Ioi (0 : ℝ)).indicator 1 x = -φ 0 := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℝ)
  set R' := max R 1; have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have htsupp : tsupport φ ⊆ ball (0 : ℝ) R' := hR.trans (ball_subset_ball (le_max_left R 1))
  have hφR' : φ R' = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦ by
    have := mem_ball_zero_iff.1 (htsupp hx)
    rw [Real.norm_eq_abs, abs_of_pos hR'_pos] at this; exact lt_irrefl R' this
  have heq : (fun x ↦ divergenceCLM φ x * (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) x) =
      (Ioc 0 R').indicator (deriv (φ : ℝ → ℝ)) := by
    ext x; rw [divergenceCLM_apply_eq_deriv]
    by_cases hx : x ∈ Ioc 0 R'
    · simp [hx, hx.1]
    · rw [indicator_of_notMem hx]
      by_cases hx0 : 0 < x
      · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ by
          have hlt := mem_ball_zero_iff.1 (htsupp (tsupport_deriv_subset hmem))
          rw [Real.norm_eq_abs, abs_of_pos hx0] at hlt; exact hx ⟨hx0, hlt.le⟩]
      · simp [hx0]
  rw [heq, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hR'_pos.le,
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ φ.contDiff.differentiable (by simp) x)
      ((φ.contDiff.continuous_deriv (by simp)).intervalIntegrable _ _), hφR', zero_sub]

/-- On `ℝ`, the Heaviside indicator `1_{(0, ∞)}` has total variation `1` on the whole line. -/
theorem totalVariationOn_indicator_Ioi_zero_top :
    totalVariationOn volume (⊤ : Opens ℝ) ((Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) = 1 := by
  refine le_antisymm (totalVariationOn_le_iff.2 fun φ hφ ↦ ?_) ?_
  · rw [integral_divergenceCLM_indicator_Ioi, ← ENNReal.ofReal_one]
    have h0 := hφ 0; rw [Real.norm_eq_abs, abs_le] at h0
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · let θ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let φ : 𝓓((⊤ : Opens ℝ), ℝ) :=
      ⟨fun x ↦ -θ x, θ.contDiff.neg, θ.hasCompactSupport.neg, by simp⟩
    have hle := ofReal_integral_le_totalVariationOn (μ := volume)
      (u := (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) φ fun x ↦ by
        simp only [φ, coe_mk, norm_neg, Real.norm_of_nonneg θ.nonneg]; exact θ.le_one
    rw [integral_divergenceCLM_indicator_Ioi] at hle
    simpa [φ, θ.one_of_mem_closedBall (mem_closedBall_self zero_le_one)] using hle

/-- **Sharpness of the dimension hypothesis `2 ≤ finrank ℝ E` in annulus exhaustion.**
In dimension `1`, there exists a locally integrable function `f : ℝ → ℝ` with zero total variation
on every open annulus `A(a, b)` (`0 < a < b`), yet nonzero total variation on `ℝ`. -/
theorem not_annulus_exhaustion_dim_one :
    ∃ f : ℝ → ℝ,
      (∀ a b : ℝ, 0 < a → a < b →
        LocallyIntegrableOn f (openAnnulus (E := ℝ) a b : Set ℝ) volume) ∧
      (∀ a b : ℝ, 0 < a → a < b → totalVariationOn volume (openAnnulus a b) f = 0) ∧
      totalVariationOn volume (⊤ : Opens ℝ) f = 1 :=
  ⟨(Ioi (0 : ℝ)).indicator 1, fun _ _ _ _ ↦
      ((locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ioi).locallyIntegrableOn _,
    fun _ _ ha _ ↦ totalVariationOn_indicator_Ioi_zero_openAnnulus ha,
    totalVariationOn_indicator_Ioi_zero_top⟩

end DimOneCounterexample

end TauCeti
