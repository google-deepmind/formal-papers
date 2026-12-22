/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.DivergenceOrlicz

import PaperLib.Data.EReal.Lattice
import PaperLib.Data.EReal.Scaling
import PaperLib.MeasureTheory.Function.Lp.Dual
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density

/-!
# Perspective Excess, Bounded Strong Duality, and Endpoint Behavior

This module establishes the core finite-dimensional-partition and boundary tools for general-space
strong duality of $f$-divergence induced risk measures $\rho_{\phi,\delta}$ on arbitrary
probability spaces $(\Omega, P)$:

* `ProbabilityTheory.divPerspective`: nonnegative perspective excess
  $(t, y) \mapsto \sup_{z \in \mathrm{dom}(\phi)} ((z - 1) y - t \phi(z))^+$ in `ℝ≥0∞`, lower
  semicontinuous down to $t = 0$.
* `ProbabilityTheory.fDivRisk_eq_iSup_density_of_bdd`: strong duality over
  `ProbabilityTheory.fDivDensityBall P φ δ` for every bounded measurable loss and $\delta \ge 0$,
  proved by uniform finite-range discretization and pushforward to `DivergenceDuality`.
* `ProbabilityTheory.fDivRisk_eq_integral_of_forall_gt_one_eq_top`: collapse to expectation when
  $\phi(z) = \infty$ for all $z > 1$.
* `ProbabilityTheory.exists_subgrad_one_of_interior`: existence of a supporting affine line at $1$
  when $1 \in \mathrm{int}(\mathrm{dom}(\phi))$.

## Main declarations

* `ProbabilityTheory.divPerspective`
* `ProbabilityTheory.fDivRisk_eq_iSup_density_of_bdd`
* `ProbabilityTheory.fDivRisk_eq_integral_of_forall_gt_one_eq_top`
* `ProbabilityTheory.exists_subgrad_one_of_interior`

## References

* Rui Ding, *f-Betas and Portfolio Optimization with f-Divergence induced Risk Measures*,
  arXiv:2302.00452 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set InformationTheory Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Perspective excess and finite-partition bounded strong duality -/

section BoundedStrongDuality

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma coe_real_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, EReal.coe_add, ih]

private lemma finset_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact EReal.add_ne_bot_iff.mpr ⟨hf a (Finset.mem_insert_self a t),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

/-- Nonnegative perspective excess $\sup_{z \in \mathrm{dom}(\phi)} ((z - 1) y - t \phi(z))^+$ in
`ℝ≥0∞`, extending $(t, y) \mapsto t E_\phi(y / t)$ lower semicontinuously down to $t = 0$. -/
@[expose] noncomputable def divPerspective (φ : ℝ → EReal) (t y : ℝ) : ℝ≥0∞ :=
  ⨆ z : ℝ, if φ z = ⊤ ∨ φ z = ⊥ then 0 else ENNReal.ofReal ((z - 1) * y - t * (φ z).toReal)

/-- Definitional equality for `ProbabilityTheory.divPerspective`. -/
lemma divPerspective_def (φ : ℝ → EReal) (t y : ℝ) :
    divPerspective φ t y =
      ⨆ z : ℝ, if φ z = ⊤ ∨ φ z = ⊥ then 0 else ENNReal.ofReal ((z - 1) * y - t * (φ z).toReal) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.divPerspective`. -/
@[simp, grind =]
lemma divPerspective_apply (φ : ℝ → EReal) (t y : ℝ) :
    divPerspective φ t y =
      ⨆ z : ℝ, if φ z = ⊤ ∨ φ z = ⊥ then 0 else ENNReal.ofReal ((z - 1) * y - t * (φ z).toReal) :=
  rfl

/-- Joint lower semicontinuity of `(t, y) ↦ divPerspective φ t y` on `ℝ × ℝ`. -/
theorem lowerSemicontinuous_divPerspective (φ : ℝ → EReal) :
    LowerSemicontinuous (fun p : ℝ × ℝ ↦ divPerspective φ p.1 p.2) := by
  refine lowerSemicontinuous_iSup fun z ↦ ?_
  by_cases hz : φ z = ⊤ ∨ φ z = ⊥
  · simp only [hz, ↓reduceIte]; exact lowerSemicontinuous_const
  · simp only [hz, ↓reduceIte]
    exact (ENNReal.continuous_ofReal.comp
      (((continuous_const.mul continuous_snd).sub
        (continuous_fst.mul continuous_const)))).lowerSemicontinuous

/-- When `φ ≥ 0` everywhere, `t ↦ divPerspective φ t y` is antitone. -/
theorem divPerspective_antitone_fst {φ : ℝ → EReal} (hnn : ∀ z, 0 ≤ φ z)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (y : ℝ) :
    divPerspective φ t₂ y ≤ divPerspective φ t₁ y := by
  refine iSup_mono fun z ↦ ?_
  by_cases hz : φ z = ⊤ ∨ φ z = ⊥
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have hr_nn : 0 ≤ (φ z).toReal := EReal.toReal_nonneg (hnn z)
    exact ENNReal.ofReal_le_ofReal (by linarith [mul_le_mul_of_nonneg_right ht hr_nn])

/-- For `t > 0`, `divPerspective φ t y` equals `ENNReal.ofReal t * divConjugateExcess φ (y / t)`. -/
theorem divPerspective_eq_mul_divConjugateExcess {φ : ℝ → EReal} (hbot : ∀ z, φ z ≠ ⊥)
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    divPerspective φ t y = ENNReal.ofReal t * divConjugateExcess φ (y / t) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun z ↦ ?_
    by_cases hz : φ z = ⊤ ∨ φ z = ⊥
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      have htop : φ z ≠ ⊤ := fun h ↦ hz (Or.inl h)
      set r := (φ z).toReal
      have hr : φ z = (r : EReal) := (EReal.coe_toReal htop (hbot z)).symm
      have hle : ((z * (y / t) - r - y / t : ℝ) : EReal) ≤
          divConjugate φ (y / t) - ((y / t : ℝ) : EReal) := by
        have hsub := sub_le_divConjugate φ z (y / t)
        rw [hr, ← EReal.coe_sub] at hsub
        exact EReal.sub_le_sub hsub (le_refl ((y / t : ℝ) : EReal))
      have h_enn :=
        (EReal.toENNReal_le_toENNReal hle).trans_eq (divConjugateExcess_def φ (y / t)).symm
      rw [EReal.real_coe_toENNReal] at h_enn
      have hm := mul_le_mul_right h_enn (ENNReal.ofReal t)
      rw [← ENNReal.ofReal_mul ht.le] at hm
      have hid : t * (z * (y / t) - r - y / t) = (z - 1) * y - t * r := by
        field_simp [ht.ne']; ring
      rwa [hid] at hm
  · have ht_pos : 0 < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl ht_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
    set B := divPerspective φ t y / ENNReal.ofReal t
    by_cases hB : B = ⊤
    · rw [hB]; exact le_top
    · have hB_nn : 0 ≤ B.toReal := ENNReal.toReal_nonneg
      rw [← ENNReal.ofReal_toReal hB, divConjugateExcess_def]
      refine (EReal.toENNReal_le_toENNReal ?_).trans_eq (EReal.real_coe_toENNReal _)
      rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
        ← EReal.coe_add, divConjugate_le_iff]
      intro z
      by_cases htop : φ z = ⊤
      · simp [htop]
      · have hz_ne : ¬ (φ z = ⊤ ∨ φ z = ⊥) := fun h ↦ h.elim htop (hbot z)
        set r := (φ z).toReal
        have hr : φ z = (r : EReal) := (EReal.coe_toReal htop (hbot z)).symm
        have hle_sup : ENNReal.ofReal ((z - 1) * y - t * r) ≤ divPerspective φ t y := by
          refine le_iSup_of_le z ?_; simp [hz_ne, r]
        have hdiv_le : ENNReal.ofReal ((z - 1) * y - t * r) / ENNReal.ofReal t ≤ B :=
          ENNReal.div_le_div_right hle_sup (ENNReal.ofReal t)
        have hdiv_eq : ENNReal.ofReal ((z - 1) * y - t * r) / ENNReal.ofReal t =
            ENNReal.ofReal (((z - 1) * y - t * r) / t) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos ht, mul_comm,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), mul_comm t⁻¹]
        rw [hdiv_eq, ← ENNReal.ofReal_toReal hB, ENNReal.ofReal_le_ofReal_iff hB_nn] at hdiv_le
        rw [hr, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hm := mul_le_mul_of_nonneg_left hdiv_le ht.le
        rw [mul_div_cancel₀ _ ht.ne'] at hm
        have hid : t * (z * (y / t) - r) = t * (y / t) + ((z - 1) * y - t * r) := by
          field_simp [ht.ne']; ring
        have hlt' : t * (z * (y / t) - r) ≤ t * (B.toReal + y / t) := by linarith
        exact le_of_mul_le_mul_left hlt' ht

/-- Pointwise Fenchel-type lower bound from `divPerspective φ t y ≠ ⊤`. -/
theorem le_divPerspective_toReal_of_ne_top {φ : ℝ → EReal} (hbot : ∀ z, φ z ≠ ⊥)
    {t y : ℝ} {z : ℝ} (hz : φ z ≠ ⊤) (htop : divPerspective φ t y ≠ ⊤) :
    (z - 1) * y - t * (φ z).toReal ≤ (divPerspective φ t y).toReal := by
  have hz' : ¬ (φ z = ⊤ ∨ φ z = ⊥) := fun h ↦ h.elim hz (hbot z)
  have hle : ENNReal.ofReal ((z - 1) * y - t * (φ z).toReal) ≤ divPerspective φ t y :=
    le_iSup_of_le z (by simp [hz'])
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hle

private lemma pushforward_fin_toPMF_eq {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {idx : Ω → Fin N} (hidx : Measurable idx) :
    let p : Fin N → ℝ := fun i ↦ (P.map idx).real {i}
    IsProbDist p ∧
      ∀ (hp : IsProbDist p), hp.toPMF.toMeasure = P.map idx := by
  intro p
  have _ : IsProbabilityMeasure (P.map idx) :=
    (Measure.isProbabilityMeasure_map_iff hidx.aemeasurable).mpr inferInstance
  have hp : IsProbDist p := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ ENNReal.toReal_nonneg, ?_⟩
    have hsum : ∑ i : Fin N, (P.map idx).real {i} =
        (P.map idx).real (⋃ i ∈ Finset.univ, {i}) := by
      rw [measureReal_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
        fun i _ ↦ measurableSet_singleton i]
    rw [hsum, show (⋃ i ∈ (Finset.univ : Finset (Fin N)), ({i} : Set (Fin N))) = Set.univ by
      ext; simp, probReal_univ]
  refine ⟨hp, fun hp' ↦ Measure.ext_of_singleton fun i ↦ ?_⟩
  dsimp only [p]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), hp'.toPMF_apply]
  exact ENNReal.ofReal_toReal (measure_ne_top (P.map idx) {i})

/-- **Strong duality for bounded measurable losses** on an arbitrary probability space `(Ω, P)`
when `0 ≤ δ`: `fDivRisk P φ δ X = ⨆ Z ∈ fDivDensityBall P φ δ, ∫ X * Z ∂P`. -/
theorem fDivRisk_eq_iSup_density_of_bdd {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    {X : Ω → ℝ} (hX_meas : AEStronglyMeasurable X P) {M : ℝ} (hXM : ∀ᵐ ω ∂P, |X ω| ≤ M) :
    fDivRisk P φ δ X =
      ⨆ Z ∈ fDivDensityBall P φ δ, ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal) := by
  set M' := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hXM' : ∀ᵐ ω ∂P, |X ω| ≤ M' := hXM.mono fun _ h ↦ h.trans (le_max_left M 0)
  have hX_int : Integrable X P :=
    (integrable_const M').mono hX_meas (hXM'.mono fun ω h ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg hM'_nn] using h)
  refine le_antisymm ?_ (iSup₂_le fun Z hZ ↦ ?_)
  · set X₀ : Ω → ℝ := hX_meas.mk X
    have hX₀_meas : Measurable X₀ := hX_meas.stronglyMeasurable_mk.measurable
    have hX_eq_X₀ : X =ᵐ[P] X₀ := hX_meas.ae_eq_mk
    set X₁ : Ω → ℝ := fun ω ↦ max (-M') (min M' (X₀ ω))
    have hX₁_meas : Measurable X₁ := measurable_const.max (measurable_const.min hX₀_meas)
    have hX_eq_X₁ : X =ᵐ[P] X₁ := by
      filter_upwards [hXM', hX_eq_X₀] with ω hMω heq
      have hle : |X₀ ω| ≤ M' := by rwa [← heq]
      rcases abs_le.mp hle with ⟨hlo, hhi⟩
      dsimp [X₁]
      rw [min_eq_right hhi, max_eq_right hlo]
      exact heq
    have hX₁_bdd : ∀ ω, -M' ≤ X₁ ω ∧ X₁ ω ≤ M' := fun ω ↦
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    rw [fDivRisk_congr_ae φ δ hX_eq_X₁]
    set S : EReal := ⨆ Z ∈ fDivDensityBall P φ δ, ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal)
    have hS_ge : ((∫ ω, X ω ∂P : ℝ) : EReal) ≤ S := by
      have h1Z : ((∫ ω, X ω * 1 ∂P : ℝ) : EReal) ≤ S :=
        le_iSup₂_of_le
          (f := fun Z (_ : Z ∈ fDivDensityBall P φ δ) ↦ ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal))
          (fun _ : Ω ↦ (1 : ℝ)) (mem_fDivDensityBall_self h1 hδ) le_rfl
      simpa using h1Z
    rcases eq_or_ne S ⊤ with hStop | hStop
    · rw [hStop]; exact le_top
    have hS_bot : S ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _) hS_ge).ne'
    have hS_coe : S = ((S.toReal : ℝ) : EReal) := (EReal.coe_toReal hStop hS_bot).symm
    have hle_eps : ∀ ε : ℝ, 0 < ε → fDivRisk P φ δ X₁ ≤ ((S.toReal + ε : ℝ) : EReal) := by
      intro ε hε
      set N : ℕ := Nat.ceil ((2 * M' + 1) / ε) + 1
      have hN_pos : 0 < N := Nat.succ_pos _
      have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      set h : ℝ := (2 * M' + 1) / (N : ℝ)
      have hh_pos : 0 < h := by positivity
      have hh_lt : h < ε := by
        have hlt : (2 * M' + 1) / ε < (N : ℝ) := by
          have hle := Nat.le_ceil ((2 * M' + 1) / ε)
          have hcast : (Nat.ceil ((2 * M' + 1) / ε) : ℝ) < (N : ℝ) := by
            exact_mod_cast Nat.lt_succ_self _
          linarith
        dsimp only [h]
        rw [div_lt_iff₀ hN_real]
        rw [div_lt_iff₀ hε] at hlt
        linarith
      set idx_nat : Ω → ℕ := fun ω ↦ min (Nat.floor ((X₁ ω + M') / h)) (N - 1)
      set idx : Ω → Fin N := fun ω ↦
        ⟨idx_nat ω, lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN_pos zero_lt_one)⟩
      have hX₁_nonneg : ∀ ω, 0 ≤ (X₁ ω + M') / h := fun ω ↦
        div_nonneg (by linarith [(hX₁_bdd ω).1]) hh_pos.le
      have hX₁_lt_N : ∀ ω, (X₁ ω + M') / h < (N : ℝ) := fun ω ↦ by
        rw [div_lt_iff₀ hh_pos]
        have hNh : (N : ℝ) * h = 2 * M' + 1 := by dsimp [h]; field_simp [hN_real.ne']
        linarith [(hX₁_bdd ω).2]
      have hfloor_lt : ∀ ω, Nat.floor ((X₁ ω + M') / h) < N := fun ω ↦
        (Nat.floor_lt (hX₁_nonneg ω)).mpr (hX₁_lt_N ω)
      have hidx_eq : ∀ ω, (idx ω).val = Nat.floor ((X₁ ω + M') / h) := fun ω ↦
        min_eq_left (Nat.le_sub_one_of_lt (hfloor_lt ω))
      have hidx_meas : Measurable idx := by
        refine measurable_to_countable' fun i ↦ ?_
        have hpre : idx ⁻¹' {i} =
            {ω : Ω | ((i.val : ℝ) ≤ (X₁ ω + M') / h) ∧ (X₁ ω + M') / h < ((i.val : ℝ) + 1)} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Fin.ext_iff,
            hidx_eq ω]
          have hnn := hX₁_nonneg ω
          exact ⟨fun heq ↦ by rw [← heq]; exact ⟨Nat.floor_le hnn, Nat.lt_floor_add_one _⟩,
            fun ⟨hlo, hhi⟩ ↦ (Nat.floor_eq_iff hnn).mpr ⟨hlo, hhi⟩⟩
        rw [hpre]
        have hm_quot : Measurable (fun ω ↦ (X₁ ω + M') / h) :=
          (hX₁_meas.add measurable_const).div_const h
        exact (measurableSet_le measurable_const hm_quot).inter
          (measurableSet_lt hm_quot measurable_const)
      set c : Fin N → ℝ := fun i ↦ -M' + (i : ℝ) * h
      have hc_le : ∀ ω, (c ∘ idx) ω ≤ X₁ ω := fun ω ↦ by
        simp only [Function.comp_apply, c, hidx_eq ω]
        have hfl := mul_le_mul_of_nonneg_right (Nat.floor_le (hX₁_nonneg ω)) hh_pos.le
        rw [div_mul_cancel₀ _ hh_pos.ne'] at hfl
        linarith
      have hle_ch : ∀ ω, X₁ ω ≤ (c ∘ idx) ω + h := fun ω ↦ by
        simp only [Function.comp_apply, c, hidx_eq ω]
        have hfl := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((X₁ ω + M') / h)) hh_pos
        rw [div_mul_cancel₀ _ hh_pos.ne'] at hfl
        linarith
      obtain ⟨hp, hpmf⟩ := pushforward_fin_toPMF_eq (P := P) hidx_meas
      set p : Fin N → ℝ := fun i ↦ (P.map idx).real {i}
      obtain ⟨qStar, hqStar_mem, _, hqStar_eq, _⟩ :=
        exists_isMaxOn_fDivProbBall hp hconv hlsc hbot hneg h1 hδ c
      rw [mem_fDivProbBall_iff] at hqStar_mem
      rcases hqStar_mem with ⟨hqStar_dist, hqStar_ac, hqStar_div⟩
      obtain ⟨hqStar_φ_top, hqStar_φ_le⟩ :
          (∀ i, p i ≠ 0 → φ (qStar i / p i) ≠ ⊤) ∧ ∑ i, p i * (φ (qStar i / p i)).toReal ≤ δ := by
        have hdiv_le := hqStar_div
        rw [discreteFDiv_of_ac φ hqStar_ac] at hdiv_le
        have hterm_top : ∀ i, p i ≠ 0 → φ (qStar i / p i) ≠ ⊤ := by
          intro i hi htop
          have hi_pos : 0 < p i := lt_of_le_of_ne (hp.nonneg i) (Ne.symm hi)
          have hsum_top : (∑ j : Fin N, if p j = 0 then (0 : EReal)
              else (p j : EReal) * φ (qStar j / p j)) = ⊤ := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right hi, htop,
              EReal.coe_mul_top_of_pos hi_pos, EReal.top_add_of_ne_bot]
            refine finset_sum_ne_bot _ fun j _ ↦ ?_
            by_cases hj : p j = 0
            · simp [hj]
            · simp only [ite_eq_right hj]
              exact (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hbot _),
                Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.mpr (hp.nonneg j))⟩
          exact EReal.coe_ne_top δ (top_le_iff.mp (hsum_top ▸ hdiv_le))
        refine ⟨hterm_top, ?_⟩
        have hsum_coe : (∑ j : Fin N, if p j = 0 then (0 : EReal)
            else (p j : EReal) * φ (qStar j / p j)) =
            ((∑ j : Fin N, p j * (φ (qStar j / p j)).toReal : ℝ) : EReal) := by
          rw [coe_real_finset_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : p j = 0
          · simp [hj]
          · simp only [ite_eq_right hj, EReal.coe_mul, EReal.coe_toReal (hterm_top j hj) (hbot _)]
        rw [hsum_coe, EReal.coe_le_coe_iff] at hdiv_le
        exact hdiv_le
      set Z' : Fin N → ℝ := fun i ↦ if p i = 0 then 1 else qStar i / p i
      set Z : Ω → ℝ := Z' ∘ idx
      have hZ'_nn : ∀ i, 0 ≤ Z' i := fun i ↦ by
        by_cases hi : p i = 0
        · simp [Z', hi]
        · simp only [Z', ite_eq_right hi]
          exact div_nonneg (hqStar_dist.nonneg i) (hp.nonneg i)
      have hZ_meas : Measurable Z := (measurable_of_countable Z').comp hidx_meas
      have hZ_int : Integrable Z P := by
        refine (integrable_const (∑ i : Fin N, |Z' i|)).mono' hZ_meas.aestronglyMeasurable ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (Z' i)) (Finset.mem_univ (idx ω))
      have hφZ_top : ∀ᵐ ω ∂P, φ (Z ω) ≠ ⊤ := by
        refine ae_of_all _ fun ω ↦ ?_
        dsimp only [Z, Function.comp_apply, Z']
        by_cases hi : p (idx ω) = 0
        · simp [hi, h1]
        · simp only [ite_eq_right hi]; exact hqStar_φ_top (idx ω) hi
      have hφZ_int : Integrable (fun ω ↦ (φ (Z ω)).toReal) P := by
        have hm : Measurable (fun ω ↦ (φ (Z ω)).toReal) :=
          (measurable_of_countable fun i ↦ (φ (Z' i)).toReal).comp hidx_meas
        refine (integrable_const (∑ i : Fin N, |(φ (Z' i)).toReal|)).mono' hm.aestronglyMeasurable
          ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun i ↦ |(φ (Z' i)).toReal|)
          (fun i _ ↦ abs_nonneg _) (Finset.mem_univ (idx ω))
      have hZ_one : ∫ ω, Z ω ∂P = 1 := by
        have hmap := integral_map (μ := P) hidx_meas.aemeasurable
          (measurable_of_countable Z').aestronglyMeasurable
        rw [← hpmf hp, integral_toPMF_toMeasure hp] at hmap
        change ∫ ω, Z' (idx ω) ∂P = 1
        rw [← hmap]
        calc ∑ i : Fin N, p i * Z' i
            = ∑ i : Fin N, qStar i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hi : p i = 0
              · simp [Z', hi, hqStar_ac i hi]
              · simp [Z', hi, mul_div_cancel₀ _ hi]
          _ = 1 := hqStar_dist.sum_eq_one
      have hφZ_le : ∫ ω, (φ (Z ω)).toReal ∂P ≤ δ := by
        have hmap := integral_map (μ := P) hidx_meas.aemeasurable
          (measurable_of_countable (fun i ↦ (φ (Z' i)).toReal)).aestronglyMeasurable
        rw [← hpmf hp, integral_toPMF_toMeasure hp] at hmap
        change ∫ ω, (φ (Z' (idx ω))).toReal ∂P ≤ δ
        rw [← hmap]
        have heq : (∑ i : Fin N, p i * (φ (Z' i)).toReal) =
            ∑ i : Fin N, p i * (φ (qStar i / p i)).toReal := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : p i = 0 <;> simp [Z', hi]
        exact heq ▸ hqStar_φ_le
      have hZ_mem : Z ∈ fDivDensityBall P φ δ := by
        rw [mem_fDivDensityBall_iff]
        exact ⟨hZ_int, ae_of_all _ fun ω ↦ hZ'_nn (idx ω), hZ_one, hφZ_top, hφZ_int, hφZ_le⟩
      have hcidx_int : Integrable (c ∘ idx) P :=
        (integrable_const (∑ i : Fin N, |c i|)).mono'
          ((measurable_of_countable c).comp hidx_meas).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs]
            exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (c i)) (Finset.mem_univ (idx ω)))
      have hX₁_int : Integrable X₁ P := hX_int.congr hX_eq_X₁
      have hmono : fDivRisk P φ δ X₁ ≤ fDivRisk P φ δ (fun ω ↦ (c ∘ idx) ω + h) :=
        fDivRisk_mono hneg h1 δ hX₁_int (hcidx_int.add (integrable_const h)) hle_ch
      have hadd_c : fDivRisk P φ δ (fun ω ↦ (c ∘ idx) ω + h) =
          fDivRisk P φ δ (c ∘ idx) + (h : EReal) :=
        fDivRisk_add_const φ δ hcidx_int h
      have hcomp_eq : fDivRisk P φ δ (c ∘ idx) = ((∑ i, qStar i * c i : ℝ) : EReal) := by
        rw [← fDivRisk_comp_measurable hidx_meas.aemeasurable φ δ
          (measurable_of_countable c).aestronglyMeasurable, ← hpmf hp, hqStar_eq]
      have hXZ_cidx : ∫ ω, (c ∘ idx) ω * Z ω ∂P = ∑ i, qStar i * c i := by
        have hmap := integral_map (μ := P) hidx_meas.aemeasurable
          (measurable_of_countable fun i ↦ c i * Z' i).aestronglyMeasurable
        rw [← hpmf hp, integral_toPMF_toMeasure hp] at hmap
        change ∫ ω, c (idx ω) * Z' (idx ω) ∂P = ∑ i, qStar i * c i
        rw [← hmap]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : p i = 0
        · simp [Z', hi, hqStar_ac i hi]
        · simp only [Z', ite_eq_right hi]; field_simp [hi]
      have hXZ_int : Integrable (fun ω ↦ X ω * Z ω) P := by
        refine (hZ_int.const_mul M').mono' (hX_meas.mul hZ_int.aestronglyMeasurable) ?_
        filter_upwards [hXM'] with ω hω
        have hnn_Z : 0 ≤ Z ω := hZ'_nn (idx ω)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn_Z]
        exact mul_le_mul_of_nonneg_right hω hnn_Z
      have hX₁Z_int : Integrable (fun ω ↦ X₁ ω * Z ω) P :=
        hXZ_int.congr (hX_eq_X₁.mono fun ω hω ↦ by dsimp only; rw [hω])
      have hcidxZ_int : Integrable (fun ω ↦ (c ∘ idx) ω * Z ω) P := by
        refine (hZ_int.const_mul (∑ i : Fin N, |c i|)).mono'
          (((measurable_of_countable c).comp hidx_meas).mul hZ_meas).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        dsimp only [Z, Function.comp_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hZ'_nn (idx ω))]
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun i _ ↦ abs_nonneg (c i)) (Finset.mem_univ (idx ω)))
          (hZ'_nn (idx ω))
      have hcidx_le_X₁Z : ∫ ω, (c ∘ idx) ω * Z ω ∂P ≤ ∫ ω, X₁ ω * Z ω ∂P :=
        integral_mono hcidxZ_int hX₁Z_int fun ω ↦
          mul_le_mul_of_nonneg_right (hc_le ω) (hZ'_nn (idx ω))
      have hX₁Z_eq : ∫ ω, X₁ ω * Z ω ∂P = ∫ ω, X ω * Z ω ∂P :=
        integral_congr_ae (hX_eq_X₁.mono fun ω hω ↦ by dsimp only; rw [hω.symm])
      have hXZ_le_S : ∫ ω, X ω * Z ω ∂P ≤ S.toReal := by
        have hle_S : ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal) ≤ (S.toReal : EReal) :=
          (le_iSup₂_of_le
            (f := fun Z (_ : Z ∈ fDivDensityBall P φ δ) ↦ ((∫ ω, X ω * Z ω ∂P : ℝ) : EReal))
            Z hZ_mem le_rfl).trans_eq hS_coe
        exact EReal.coe_le_coe_iff.mp hle_S
      calc fDivRisk P φ δ X₁
          ≤ fDivRisk P φ δ (fun ω ↦ (c ∘ idx) ω + h) := hmono
        _ = ((∑ i, qStar i * c i : ℝ) : EReal) + (h : EReal) := by rw [hadd_c, hcomp_eq]
        _ = ((∫ ω, (c ∘ idx) ω * Z ω ∂P + h : ℝ) : EReal) := by
          rw [← hXZ_cidx, EReal.coe_add]
        _ ≤ ((S.toReal + ε : ℝ) : EReal) := by
          rw [EReal.coe_le_coe_iff]
          linarith [hcidx_le_X₁Z, hX₁Z_eq, hXZ_le_S, hh_lt]
    by_contra hnot
    push Not at hnot
    rw [hS_coe] at hnot
    induction hf : fDivRisk P φ δ X₁ with
    | bot => exact absurd (hf ▸ hnot) (not_lt_of_gt (EReal.bot_lt_coe S.toReal))
    | top =>
      have h1' := hle_eps 1 zero_lt_one
      rw [hf] at h1'
      exact EReal.coe_ne_top _ (top_le_iff.mp h1')
    | coe r =>
      rw [hf, EReal.coe_lt_coe_iff] at hnot
      have h1' := hle_eps ((r - S.toReal) / 2) (half_pos (sub_pos.mpr hnot))
      rw [hf, EReal.coe_le_coe_iff] at h1'
      linarith
  · rw [mem_fDivDensityBall_iff] at hZ
    rcases hZ with ⟨hZ_int, hZ_nn, hZ_one, hφZ_top, hφZ_int, hφZ_le⟩
    have hXZ_int : Integrable (fun ω ↦ X ω * Z ω) P := by
      refine (hZ_int.const_mul M').mono' (hX_meas.mul hZ_int.aestronglyMeasurable) ?_
      filter_upwards [hXM', hZ_nn] with ω hω hZ_nn'
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hZ_nn']
      exact mul_le_mul_of_nonneg_right hω hZ_nn'
    exact integral_mul_le_fDivRisk h1 hbot δ hX_int hZ_int hXZ_int hZ_one hφZ_top
      hφZ_int hφZ_le

end BoundedStrongDuality

/-! ### Endpoint Collapse and Interior Supporting Lines -/

section EndpointAndSubgradient

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma divConjugateExcess_le_ofReal_of_forall {φ : ℝ → EReal} {y B : ℝ}
    (h : ∀ z : ℝ, ((z * y : ℝ) : EReal) - φ z ≤ ((y + B : ℝ) : EReal)) :
    divConjugateExcess φ y ≤ ENNReal.ofReal B := by
  rw [divConjugateExcess_def]
  have hconj : divConjugate φ y ≤ ((y + B : ℝ) : EReal) := divConjugate_le_iff.mpr h
  have hsub : divConjugate φ y - (y : EReal) ≤ (B : EReal) := by
    have h1 := EReal.sub_le_sub hconj (le_refl (y : EReal))
    rwa [← EReal.coe_sub, add_sub_cancel_left] at h1
  exact (EReal.toENNReal_le_toENNReal hsub).trans_eq (EReal.real_coe_toENNReal B)

/-- When `φ(z) = ⊤` for all `z > 1` (and `φ(z) = ⊤` for `z < 0`, `φ 1 = 0`), the only feasible
probability density in `fDivDensityBall P φ δ` is `Z = 1` a.e., and `fDivRisk P φ δ X` collapses
to `∫ ω, X ω ∂P` for every `X ∈ L¹(P)` and `0 ≤ δ`. -/
theorem fDivRisk_eq_integral_of_forall_gt_one_eq_top {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → EReal} (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) (hgt1 : ∀ z > 1, φ z = ⊤)
    {δ : ℝ} (hδ : 0 ≤ δ) {X : Ω → ℝ} (hX : Integrable X P) :
    fDivRisk P φ δ X = ((∫ ω, X ω ∂P : ℝ) : EReal) := by
  refine le_antisymm ?_ (integral_le_fDivRisk P φ hδ hX)
  obtain ⟨y₀, hy₀_top⟩ := exists_divConjugate_ne_top hconv hlsc hbot h1
  have hy₀_bot : divConjugate φ y₀ ≠ ⊥ :=
    divConjugate_ne_bot (z₀ := 1) (by rw [h1]; exact EReal.coe_ne_top 0) y₀
  set M₀ := (divConjugate φ y₀).toReal
  have hM₀_coe : (M₀ : EReal) = divConjugate φ y₀ := EReal.coe_toReal hy₀_top hy₀_bot
  have hy₀_le_M₀ : 0 ≤ M₀ - y₀ := by
    have hle := id_le_divConjugate h1 y₀
    rw [← hM₀_coe, EReal.coe_le_coe_iff] at hle
    linarith
  have hφ_lb : ∀ z : ℝ, ((z * y₀ - M₀ : ℝ) : EReal) ≤ φ z := by
    intro z
    by_cases hz : φ z = ⊤
    · rw [hz]; exact le_top
    · have hsub := sub_le_divConjugate φ z y₀
      rw [← hM₀_coe, ← EReal.coe_toReal hz (hbot z), ← EReal.coe_sub, EReal.coe_le_coe_iff]
        at hsub
      rw [← EReal.coe_toReal hz (hbot z), EReal.coe_le_coe_iff]
      linarith
  have hdom_enn (t : ℝ) (n : ℕ) (ω : Ω) :
      divConjugateExcess φ (X ω / t + (n : ℝ)) ≤
        ENNReal.ofReal (|X ω / t - y₀| + (M₀ - y₀)) := by
    refine divConjugateExcess_le_ofReal_of_forall fun z ↦ ?_
    by_cases hz0 : z < 0
    · simp [hneg z hz0]
    by_cases hz1 : 1 < z
    · simp [hgt1 z hz1]
    have hz_le : z ≤ 1 := not_lt.mp hz1
    have hsub := EReal.sub_le_sub (le_refl ((z * (X ω / t + (n : ℝ)) : ℝ) : EReal)) (hφ_lb z)
    rw [← EReal.coe_sub] at hsub
    refine hsub.trans (EReal.coe_le_coe_iff.mpr ?_)
    have hlin : z * (X ω / t + (n : ℝ)) - (z * y₀ - M₀) =
        (X ω / t + (n : ℝ)) + ((z - 1) * (X ω / t - y₀) + (z - 1) * (n : ℝ) + (M₀ - y₀)) := by
      ring
    have hn_le : (z - 1) * (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz_le) (Nat.cast_nonneg n)
    have habs_le : (z - 1) * (X ω / t - y₀) ≤ |X ω / t - y₀| := by
      calc (z - 1) * (X ω / t - y₀)
          ≤ |(z - 1) * (X ω / t - y₀)| := le_abs_self _
        _ = |z - 1| * |X ω / t - y₀| := abs_mul _ _
        _ ≤ 1 * |X ω / t - y₀| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            rw [abs_le]; constructor <;> linarith
        _ = |X ω / t - y₀| := one_mul _
    linarith
  have hle_eps : ∀ ε : ℝ, 0 < ε → fDivRisk P φ δ X ≤ ((∫ ω, X ω ∂P + ε : ℝ) : EReal) := by
    intro ε hε
    set t : ℝ := min 1 (ε / (4 * max δ 1))
    have ht : 0 < t := lt_min zero_lt_one (div_pos hε (by positivity))
    have htδ : t * δ < ε / 2 := by
      have h1' : t ≤ ε / (4 * max δ 1) := min_le_right _ _
      have h2' := mul_le_mul_of_nonneg_right h1' hδ
      have h3' : ε / (4 * max δ 1) * δ ≤ ε / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [le_max_left δ 1, le_max_right δ 1]
      linarith
    set F : ℕ → Ω → ℝ := fun n ω ↦ (divConjugateExcess φ (X ω / t + (n : ℝ))).toReal
    set bound : Ω → ℝ := fun ω ↦ |X ω / t - y₀| + (M₀ - y₀)
    have hbound_int : Integrable bound P :=
      ((hX.div_const t).sub (integrable_const y₀)).norm.add (integrable_const (M₀ - y₀))
    have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) P :=
      ((measurable_divConjugateExcess φ).comp_aemeasurable
        ((hX.aemeasurable.div_const t).add_const (n : ℝ))).ennreal_toReal.aestronglyMeasurable
    have hF_bound (n : ℕ) : ∀ᵐ ω ∂P, ‖F n ω‖ ≤ bound ω := by
      refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have hne_top : ENNReal.ofReal (bound ω) ≠ ⊤ := ENNReal.ofReal_ne_top
      exact (ENNReal.toReal_mono hne_top (hdom_enn t n ω)).trans_eq
        (ENNReal.toReal_ofReal (add_nonneg (abs_nonneg _) hy₀_le_M₀))
    have hF_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (𝓝 0) := by
      refine ae_of_all _ fun ω ↦ Metric.tendsto_atTop.mpr fun r hr ↦ ?_
      have hr2 : 0 < r / 2 := half_pos hr
      have hlsc_open' : IsOpen {z : ℝ | ((-(r / 2) : ℝ) : EReal) < φ z} :=
        hlsc.isOpen_preimage ((-(r / 2) : ℝ) : EReal)
      have h1_mem' : (1 : ℝ) ∈ {z : ℝ | ((-(r / 2) : ℝ) : EReal) < φ z} := by
        change ((-(r / 2) : ℝ) : EReal) < φ 1
        rw [h1, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
        linarith
      obtain ⟨η', hη', hη'_ball⟩ := Metric.isOpen_iff.mp hlsc_open' 1 h1_mem'
      set K' : ℝ := max 0 (y₀ + max 0 ((M₀ - y₀) / η'))
      obtain ⟨N, hN⟩ := exists_nat_gt (K' - X ω / t)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hKy : K' ≤ X ω / t + (n : ℝ) := by
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have h_le_r2 : divConjugateExcess φ (X ω / t + (n : ℝ)) ≤ ENNReal.ofReal (r / 2) := by
        have hy_nn : 0 ≤ X ω / t + (n : ℝ) := (le_max_left _ _).trans hKy
        have hy_y₀ : max 0 ((M₀ - y₀) / η') ≤ X ω / t + (n : ℝ) - y₀ := by
          have := (le_max_right (0 : ℝ) _).trans hKy
          linarith
        refine divConjugateExcess_le_ofReal_of_forall fun z ↦ ?_
        by_cases hz0 : z < 0
        · simp [hneg z hz0]
        by_cases hz1 : 1 < z
        · simp [hgt1 z hz1]
        have hz_le : z ≤ 1 := not_lt.mp hz1
        by_cases hnear : 1 - η' < z
        · have hdist : dist z 1 < η' := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
          have hsub := EReal.sub_le_sub (le_refl ((z * (X ω / t + (n : ℝ)) : ℝ) : EReal))
            (hη'_ball hdist).le
          rw [← EReal.coe_sub] at hsub
          refine hsub.trans (EReal.coe_le_coe_iff.mpr ?_)
          have hzy := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz_le) hy_nn
          linarith
        · have hz_far : z - 1 ≤ -η' := by linarith
          have hsub := EReal.sub_le_sub (le_refl ((z * (X ω / t + (n : ℝ)) : ℝ) : EReal))
            (hφ_lb z)
          rw [← EReal.coe_sub] at hsub
          refine hsub.trans (EReal.coe_le_coe_iff.mpr ?_)
          have hmul : (z - 1) * (X ω / t + (n : ℝ) - y₀) ≤ (-η') * ((M₀ - y₀) / η') := by
            calc (z - 1) * (X ω / t + (n : ℝ) - y₀)
                ≤ (-η') * (X ω / t + (n : ℝ) - y₀) :=
                  mul_le_mul_of_nonneg_right hz_far ((le_max_left _ _).trans hy_y₀)
              _ ≤ (-η') * ((M₀ - y₀) / η') :=
                  mul_le_mul_of_nonpos_left ((le_max_right _ _).trans hy_y₀) (by linarith)
          have hcancel : (-η') * ((M₀ - y₀) / η') = -(M₀ - y₀) := by field_simp [hη'.ne']
          have h_nonpos : (z - 1) * (X ω / t + (n : ℝ) - y₀) + (M₀ - y₀) ≤ 0 := by linarith
          have hid : z * (X ω / t + (n : ℝ)) - (z * y₀ - M₀) =
              (X ω / t + (n : ℝ)) + ((z - 1) * (X ω / t + (n : ℝ) - y₀) + (M₀ - y₀)) := by ring
          linarith
      have hF_le : F n ω ≤ r / 2 :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le_r2).trans_eq (ENNReal.toReal_ofReal hr2.le)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      linarith
    have htend := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound
      hF_tendsto
    simp only [integral_zero] at htend
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (ε / (2 * t)) (div_pos hε (by positivity))
    have hI_lt : ∫ ω, F N ω ∂P < ε / (2 * t) := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
        at h
      exact h
    have hF_int : Integrable (F N) P :=
      hbound_int.mono' (hF_meas N) (hF_bound N)
    have hlin_eq : ∫⁻ ω, divConjugateExcess φ (X ω / t - (-(N : ℝ))) ∂P =
        ENNReal.ofReal (∫ ω, F N ω ∂P) := by
      have hcongr : (fun ω ↦ divConjugateExcess φ (X ω / t - (-(N : ℝ)))) =
          fun ω ↦ ENNReal.ofReal (F N ω) := by
        ext ω
        rw [sub_neg_eq_add]
        exact (ENNReal.ofReal_toReal
          (lt_of_le_of_lt (hdom_enn t N ω) ENNReal.ofReal_lt_top).ne).symm
      rw [hcongr]
      exact (ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ fun _ ↦
        ENNReal.toReal_nonneg)).symm
    have hobj := fDivRisk_le_obj P φ δ X ht (-(N : ℝ))
    rw [fDivRiskObj_of_integrable φ δ hX, hlin_eq, ← ENNReal.ofReal_mul ht.le] at hobj
    have hI_nn : 0 ≤ t * ∫ ω, F N ω ∂P :=
      mul_nonneg ht.le (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
    rw [EReal.coe_ennreal_ofReal, max_eq_left hI_nn, ← EReal.coe_add] at hobj
    refine hobj.trans (EReal.coe_le_coe_iff.mpr ?_)
    have htI : t * ∫ ω, F N ω ∂P < ε / 2 := by
      have hm := mul_lt_mul_of_pos_left hI_lt ht
      rwa [show t * (ε / (2 * t)) = ε / 2 by field_simp [ht.ne']] at hm
    linarith
  by_contra hnot
  push Not at hnot
  induction hf : fDivRisk P φ δ X with
  | bot => exact fDivRisk_ne_bot P φ hδ X hf
  | top =>
    have h1' := hle_eps 1 zero_lt_one
    rw [hf] at h1'
    exact EReal.coe_ne_top _ (top_le_iff.mp h1')
  | coe r =>
    rw [hf, EReal.coe_lt_coe_iff] at hnot
    have h1' := hle_eps ((r - ∫ ω, X ω ∂P) / 2) (half_pos (sub_pos.mpr hnot))
    rw [hf, EReal.coe_le_coe_iff] at h1'
    linarith

/-- If `φ : ℝ → EReal` is proper and epigraph-convex with `φ 1 = 0` and finite points on both
sides of `1` (`∃ z₁ < 1, φ z₁ ≠ ⊤` and `∃ z₂ > 1, φ z₂ ≠ ⊤`), then `φ` admits a real supporting
slope `a` at `1`: `∀ z, ((a * (z - 1) : ℝ) : EReal) ≤ φ z`. -/
theorem exists_subgrad_one_of_interior {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hbot : ∀ z, φ z ≠ ⊥) (h1 : φ 1 = 0)
    (hz₁ : ∃ z₁ < 1, φ z₁ ≠ ⊤) (hz₂ : ∃ z₂ > 1, φ z₂ ≠ ⊤) :
    ∃ a : ℝ, ∀ z : ℝ, ((a * (z - 1) : ℝ) : EReal) ≤ φ z := by
  have hsecant : ∀ {x y : ℝ}, x < 1 → φ x ≠ ⊤ → 1 < y → φ y ≠ ⊤ →
      (φ x).toReal / (x - 1) ≤ (φ y).toReal / (y - 1) := by
    intro x y hx hfx hy hfy
    have hx1 : 0 < 1 - x := sub_pos.mpr hx
    have hy1 : 0 < y - 1 := sub_pos.mpr hy
    have hyx : 0 < y - x := by linarith
    set α : ℝ := (y - 1) / (y - x)
    set β : ℝ := (1 - x) / (y - x)
    have hα : 0 ≤ α := by positivity
    have hβ : 0 ≤ β := by positivity
    have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [hyx.ne']; ring
    have hpt := hconv
      (show (x, (φ x).toReal) ∈ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} from
        (EReal.coe_toReal hfx (hbot x)).symm.le)
      (show (y, (φ y).toReal) ∈ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} from
        (EReal.coe_toReal hfy (hbot y)).symm.le)
      hα hβ hαβ
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hpt
    have h1_eq : α * x + β * y = 1 := by dsimp [α, β]; field_simp [hyx.ne']; ring
    rw [h1_eq, h1, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hpt
    have hmul : 0 ≤ (y - 1) * (φ x).toReal + (1 - x) * (φ y).toReal := by
      have hm := mul_le_mul_of_nonneg_right hpt hyx.le
      rw [zero_mul] at hm
      have hid : (α * (φ x).toReal + β * (φ y).toReal) * (y - x) =
          (y - 1) * (φ x).toReal + (1 - x) * (φ y).toReal := by
        dsimp [α, β]; field_simp [hyx.ne']
      linarith
    have hdiv := div_nonneg hmul (mul_pos hy1 hx1).le
    have hdiv_eq : ((y - 1) * (φ x).toReal + (1 - x) * (φ y).toReal) / ((y - 1) * (1 - x)) =
        (φ y).toReal / (y - 1) - (φ x).toReal / (x - 1) := by
      field_simp [hy1.ne', hx1.ne', sub_ne_zero.mpr hx.ne]; ring
    linarith
  let S : Set ℝ := {r : ℝ | ∃ x < 1, φ x ≠ ⊤ ∧ r = (φ x).toReal / (x - 1)}
  rcases hz₁ with ⟨z₁, hz₁_lt, hz₁_top⟩
  rcases hz₂ with ⟨z₂, hz₂_lt, hz₂_top⟩
  have hS_ne : S.Nonempty := ⟨(φ z₁).toReal / (z₁ - 1), z₁, hz₁_lt, hz₁_top, rfl⟩
  have hS_bdd : BddAbove S := ⟨(φ z₂).toReal / (z₂ - 1), by
    rintro r ⟨x, hx, hfx, rfl⟩
    exact hsecant hx hfx hz₂_lt hz₂_top⟩
  refine ⟨sSup S, fun z ↦ ?_⟩
  rcases lt_trichotomy z 1 with hz_lt | rfl | hz_gt
  · by_cases hfz : φ z = ⊤
    · rw [hfz]; exact le_top
    · have hmem : (φ z).toReal / (z - 1) ∈ S := ⟨z, hz_lt, hfz, rfl⟩
      have hle : (φ z).toReal / (z - 1) ≤ sSup S := le_csSup hS_bdd hmem
      have hz1_neg : z - 1 < 0 := sub_neg.mpr hz_lt
      have hm := mul_le_mul_of_nonpos_right hle hz1_neg.le
      rw [div_mul_cancel₀ _ hz1_neg.ne] at hm
      rw [← EReal.coe_toReal hfz (hbot z), EReal.coe_le_coe_iff]
      exact hm
  · simp [h1]
  · by_cases hfz : φ z = ⊤
    · rw [hfz]; exact le_top
    · have hle : sSup S ≤ (φ z).toReal / (z - 1) := by
        refine csSup_le hS_ne ?_
        rintro r ⟨x, hx, hfx, rfl⟩
        exact hsecant hx hfx hz_gt hfz
      have hz1_pos : 0 < z - 1 := sub_pos.mpr hz_gt
      have hm := mul_le_mul_of_nonneg_right hle hz1_pos.le
      rw [div_mul_cancel₀ _ hz1_pos.ne'] at hm
      rw [← EReal.coe_toReal hfz (hbot z), EReal.coe_le_coe_iff]
      exact hm

end EndpointAndSubgradient

end ProbabilityTheory
