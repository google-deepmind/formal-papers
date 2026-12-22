module

public import PaperLib.Analysis.PDE.DiagonalHyperbolic.CoefficientBounds
public import PaperLib.Analysis.PDE.DiagonalHyperbolic.Defs

import PaperLib.Analysis.PDE.DiagonalHyperbolic.LocalExistence
import PaperLib.Analysis.PDE.DiagonalHyperbolic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Slab Continuation, Maximal Lifespan, and Blow-Up Alternative for 1D Diagonal Hyperbolic PDEs

Maximal forward classical `C^1_b` continuation theory for `n × n` diagonal quasilinear hyperbolic
systems `∂_t u_i(t, x) + λ_i(t, x, u(t, x)) ∂_x u_i(t, x) = g_i(t, x, u(t, x))` (`i : Fin n`),
proved under standard Lean axioms.

## Main declarations

- `DiagonalHyperbolic.HasLocallyUniformDiagC1Bounds`, `DiagonalHyperbolic.IsAdmissibleDiagInit`,
  `DiagonalHyperbolic.exists_extension_isCompactlyEnclosedDiagSolOn`: locally uniform `C^1`
  coefficient hypotheses, admissible `C^1_b` initial data, and quantitative forward slab
  continuation via Courant–Lax iteration and slab gluing.
- `DiagonalHyperbolic.eq_of_isCompactlyEnclosedDiagSolOn_and_isClassicalDiagSolOn`,
  `DiagonalHyperbolic.eq_on_min_of_isCompactlyEnclosedDiagSolOn`: global slab uniqueness coherence
  across overlapping intervals on open state domains.
- `DiagonalHyperbolic.diagMaxLifespan`, `DiagonalHyperbolic.diagMaxSol`,
  `DiagonalHyperbolic.diagMaxLifespan_pos`,
  `DiagonalHyperbolic.ofReal_sub_lt_diagMaxLifespan_of_sol`,
  `DiagonalHyperbolic.eq_diagMaxSol_of_isCompactlyEnclosedDiagSolOn`,
  `DiagonalHyperbolic.isCompactlyEnclosedDiagSolOn_diagMaxSol`,
  `DiagonalHyperbolic.eq_diagMaxSol_of_isClassicalDiagSolOn`,
  `DiagonalHyperbolic.isLocalDiagSolOn_diagMaxSol`, `DiagonalHyperbolic.diagMaxSol_init`:
  canonical maximal lifespan `T* ∈ ℝ≥0∞` and coherent maximal classical solution on `[t₀, t₀ + T*)`.
- `DiagonalHyperbolic.lt_add_toReal_diagMaxLifespan_of_lt_top`,
  `DiagonalHyperbolic.halfOpenHorizon_diagMaxLifespan_of_lt_top`,
  `DiagonalHyperbolic.not_compactlyEnclosed_and_deriv_bounded_of_lt_top`: continuation / blow-up
  alternative characterizing finite maximal lifespan.
- `DiagonalHyperbolic.diagMaxLifespan_dampedTransport_eq_top`,
  `DiagonalHyperbolic.hasLocallyUniformDiagC1Bounds_riccatiOde`,
  `DiagonalHyperbolic.isAdmissibleDiagInit_const_one`,
  `DiagonalHyperbolic.diagMaxLifespan_riccatiOde_eq_one`: global linear damped-transport witness
  (`T* = ⊤`) and nonlinear Riccati blow-up witness (`T* = 1`).

## References

* Yuusuke Sugiyama, *Global existence and Blow-up for the 1D damped compressible Euler equations
  with time and space dependent perturbation*, arXiv:2212.11072 (2022) (source licensed under
  CC0 1.0).
-/

public section
noncomputable section
namespace DiagonalHyperbolic

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal Interval NNReal

/-! ### 1. Locally Uniform `C^1` Coefficient Hypotheses and Admissible Initial Data -/

/-- Locally uniform `C^1` regularity and quantitative bounds for `(lam, g)` on `[t₀, ∞) × ℝ × U`. -/
def HasLocallyUniformDiagC1Bounds {n : ℕ} (U : Set (Fin n → ℝ)) (t₀ : ℝ)
    (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ Tmax ≥ t₀, ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ U →
    ∃ Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ,
      HasUniformDiagC1Bounds U K t₀ Tmax lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w

/-- Defining equation for `HasLocallyUniformDiagC1Bounds`. -/
theorem hasLocallyUniformDiagC1Bounds_def {n : ℕ} (U : Set (Fin n → ℝ)) (t₀ : ℝ)
    (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    HasLocallyUniformDiagC1Bounds U t₀ lam g =
      (∀ Tmax ≥ t₀, ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ U →
        ∃ Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ,
          HasUniformDiagC1Bounds U K t₀ Tmax lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w) := by rfl

theorem hasLocallyUniformDiagC1Bounds_iff {n : ℕ} {U : Set (Fin n → ℝ)} {t₀ : ℝ}
    {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)} :
    HasLocallyUniformDiagC1Bounds U t₀ lam g ↔
      ∀ Tmax ≥ t₀, ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ U →
        ∃ Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ,
          HasUniformDiagC1Bounds U K t₀ Tmax lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w := by rfl

/-- Monotonicity of `HasLocallyUniformDiagC1Bounds` under advancing the initial time `t₀ ≤ t₁`. -/
theorem HasLocallyUniformDiagC1Bounds.mono_time {n : ℕ} {U : Set (Fin n → ℝ)} {t₀ t₁ : ℝ}
    {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hloc : HasLocallyUniformDiagC1Bounds U t₀ lam g) (ht : t₀ ≤ t₁) :
    HasLocallyUniformDiagC1Bounds U t₁ lam g := fun Tmax hT K hK hKU ↦ by
  obtain ⟨Mlam, Llam_x, Llam_w, Mg, Lg_x, Lg_w, hb⟩ := hloc Tmax (ht.trans hT) K hK hKU
  exact ⟨Mlam, Llam_x, Llam_w, Mg, Lg_x, Lg_w, hb.mono_slab hT (Icc_subset_Icc_left ht)⟩

/-- Admissible `C^1_b` initial datum compactly enclosed in `U` with bounded spatial derivative. -/
def IsAdmissibleDiagInit {n : ℕ} (U : Set (Fin n → ℝ)) (u₀ : ℝ → (Fin n → ℝ)) : Prop :=
  ContDiff ℝ 1 u₀ ∧ (∃ K₀ : Set (Fin n → ℝ), IsCompact K₀ ∧ K₀ ⊆ U ∧ ∀ x : ℝ, u₀ x ∈ K₀) ∧
    ∃ B₀ ≥ 0, ∀ x : ℝ, ∀ i : Fin n, |deriv (fun y ↦ u₀ y i) x| ≤ B₀

/-- Defining equation for `IsAdmissibleDiagInit`. -/
theorem isAdmissibleDiagInit_def {n : ℕ} (U : Set (Fin n → ℝ)) (u₀ : ℝ → (Fin n → ℝ)) :
    IsAdmissibleDiagInit U u₀ =
      (ContDiff ℝ 1 u₀ ∧ (∃ K₀ : Set (Fin n → ℝ), IsCompact K₀ ∧ K₀ ⊆ U ∧ ∀ x : ℝ, u₀ x ∈ K₀) ∧
        ∃ B₀ ≥ 0, ∀ x : ℝ, ∀ i : Fin n, |deriv (fun y ↦ u₀ y i) x| ≤ B₀) := by rfl

theorem isAdmissibleDiagInit_iff {n : ℕ} {U : Set (Fin n → ℝ)}
    {u₀ : ℝ → (Fin n → ℝ)} :
    IsAdmissibleDiagInit U u₀ ↔
      ContDiff ℝ 1 u₀ ∧ (∃ K₀ : Set (Fin n → ℝ), IsCompact K₀ ∧ K₀ ⊆ U ∧ ∀ x : ℝ, u₀ x ∈ K₀) ∧
        ∃ B₀ ≥ 0, ∀ x : ℝ, ∀ i : Fin n, |deriv (fun y ↦ u₀ y i) x| ≤ B₀ := by rfl

/-! ### 2. Slab Continuation and Uniqueness Coherence -/

section ContinuationAndUniqueness

private lemma contDiff_slice_of_isClassicalDiagSolOn {n : ℕ} {U : Set (Fin n → ℝ)}
    {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {u₀ : ℝ → (Fin n → ℝ)} {t₀ t₁ t : ℝ}
    {u : ℝ → ℝ → (Fin n → ℝ)} (hu : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u) (ht : t ∈ Icc t₀ t₁) :
    ContDiff ℝ 1 (u t) :=
  contDiffOn_univ.mp ((hu.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ _ ↦ mem_spaceTimeSlab.mpr ht).congr fun _ _ ↦ rfl)

private lemma exists_isCompactlyEnclosedDiagSolOn_of_admissible {n : ℕ} {U : Set (Fin n → ℝ)}
    {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {u₀ : ℝ → (Fin n → ℝ)} {t₀ : ℝ}
    (hU : IsOpen U) (hloc : HasLocallyUniformDiagC1Bounds U t₀ lam g)
    (hinit : IsAdmissibleDiagInit U u₀) : ∃ δ > 0, ∃ u : ℝ → ℝ → (Fin n → ℝ),
      IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ (t₀ + δ) u := by
  obtain ⟨hu₀_c1, ⟨K₀, hK₀, hK₀U, hu₀_mem⟩, B₀, hB₀, hu₀_deriv⟩ := hinit
  obtain ⟨ρ, hρ, hρU⟩ := exists_thickenedCompact_subset hU hK₀ hK₀U
  obtain ⟨Mlam, Llam_x, Llam_w, Mg, Lg_x, Lg_w, hb⟩ :=
    hloc (t₀ + 1) (by linarith) (thickenedCompact K₀ ρ) (isCompact_thickenedCompact hK₀ ρ) hρU
  have hb' := hasUniformDiagC1Bounds_iff.mp hb
  have hδ : 0 < courantLaxStep ρ ((t₀ + 1) - t₀) B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w :=
    courantLaxStep_pos hρ (by linarith) hB₀ hb'.1.2.1 hb'.1.2.2.1 hb'.1.2.2.2.1 hb'.1.2.2.2.2.1
      hb'.1.2.2.2.2.2.1 hb'.1.2.2.2.2.2.2
  obtain ⟨u, hu, _, _⟩ := exists_isCompactlyEnclosedDiagSolOn hU hK₀ hρ hρU (by linarith) hb hB₀
    hu₀_c1 hu₀_mem hu₀_deriv
  exact ⟨_, hδ, u, hu⟩

/-- **Slab continuation**: any classical compactly enclosed `C^1_b` slab solution `u` on `[t₀, T]`
extends to `[t₀, T + δ]` (`δ > 0`) agreeing with `u` on `[t₀, T] × ℝ`. -/
theorem exists_extension_isCompactlyEnclosedDiagSolOn {n : ℕ} {U : Set (Fin n → ℝ)}
    {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {u₀ : ℝ → (Fin n → ℝ)} {t₀ T : ℝ}
    {u : ℝ → ℝ → (Fin n → ℝ)} (hU : IsOpen U) (hloc : HasLocallyUniformDiagC1Bounds U t₀ lam g)
    (hu : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ T u) :
    ∃ δ > 0, ∃ v : ℝ → ℝ → (Fin n → ℝ),
      IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ (T + δ) v ∧
        ∀ t ∈ Icc t₀ T, ∀ x : ℝ, v t x = u t x := by
  have ht₀T : t₀ ≤ T := hu.isClassicalDiagSolOn.le; have hT_mem : T ∈ Icc t₀ T := ⟨ht₀T, le_rfl⟩
  obtain ⟨K, hK, hKU, hmem⟩ := hu.exists_compact
  obtain ⟨M, hM0, hM⟩ := hu.isBoundedC1Slab.exists_bound
  have hslice : IsAdmissibleDiagInit U (u T) :=
    ⟨contDiff_slice_of_isClassicalDiagSolOn hu.isClassicalDiagSolOn hT_mem,
      ⟨K, hK, hKU, fun x ↦ hmem T hT_mem x⟩, M, hM0, fun x i ↦ (hM T hT_mem x i).2.2⟩
  obtain ⟨δ, hδ, w, hw⟩ :=
    exists_isCompactlyEnclosedDiagSolOn_of_admissible hU (hloc.mono_time ht₀T) hslice
  exact ⟨δ, hδ, glueSlabField T u w, hu.glue hw, fun t ht x ↦ glueSlabField_of_le u w x ht.2⟩

/-- **Slab uniqueness against arbitrary classical solutions**: a compactly enclosed `C^1_b` slab
solution `u₁` on `[t₀, T₁]` coincides on `[t₀, min T₁ T₂] × ℝ` with any classical solution `u₂` on
`[t₀, T₂]` sharing initial data `u₀`. -/
theorem eq_of_isCompactlyEnclosedDiagSolOn_and_isClassicalDiagSolOn {n : ℕ} {U : Set (Fin n → ℝ)}
    {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {u₀ : ℝ → (Fin n → ℝ)} {t₀ T₁ T₂ : ℝ}
    {u₁ u₂ : ℝ → ℝ → (Fin n → ℝ)} (hU : IsOpen U)
    (hloc : HasLocallyUniformDiagC1Bounds U t₀ lam g)
    (hu₁ : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ T₁ u₁)
    (hu₂ : IsClassicalDiagSolOn U lam g u₀ t₀ T₂ u₂) :
    ∀ t ∈ Icc t₀ (min T₁ T₂), ∀ x : ℝ, u₁ t x = u₂ t x := by
  set T := min T₁ T₂; have ht₀ : t₀ ≤ T := le_min hu₁.isClassicalDiagSolOn.le hu₂.le
  have hsub₁ : Icc t₀ T ⊆ Icc t₀ T₁ := Icc_subset_Icc_right (min_le_left T₁ T₂)
  have hsub₂ : Icc t₀ T ⊆ Icc t₀ T₂ := Icc_subset_Icc_right (min_le_right T₁ T₂)
  have hu₁' : IsClassicalDiagSolOn U lam g u₀ t₀ T u₁ :=
    (funext hu₁.isClassicalDiagSolOn.init : u₁ t₀ = u₀) ▸ hu₁.isClassicalDiagSolOn.mono ht₀ hsub₁
  have hu₂' : IsClassicalDiagSolOn U lam g u₀ t₀ T u₂ :=
    (funext hu₂.init : u₂ t₀ = u₀) ▸ hu₂.mono ht₀ hsub₂
  obtain ⟨K, hK, hKU, hmem⟩ := hu₁.exists_compact
  obtain ⟨M₁, hM₁0, hM₁⟩ := hu₁.isBoundedC1Slab.exists_bound
  obtain ⟨Mlam, Llam_x, Llam_w, Mg, Lg_x, Lg_w, hb⟩ := hloc T ht₀ K hK hKU
  have hb' := hasUniformDiagC1Bounds_iff.mp hb
  have hlam_diff (i : Fin n) (t : ℝ) (ht : t ∈ Icc t₀ T) (x : ℝ) :
      DifferentiableOn ℝ (fun w ↦ lam t x w i) U :=
    (((hb'.2.2.2.1 t ht i).1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun w hw ↦ ⟨mem_univ x, hw⟩).congr fun _ _ ↦ rfl).differentiableOn one_ne_zero
  have hg_diff (i : Fin n) (t : ℝ) (ht : t ∈ Icc t₀ T) (x : ℝ) :
      DifferentiableOn ℝ (fun w ↦ g t x w i) U :=
    (((hb'.2.2.2.1 t ht i).2.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun w hw ↦ ⟨mem_univ x, hw⟩).congr fun _ _ ↦ rfl).differentiableOn one_ne_zero
  have hlam_lip₁ (i : Fin n) (s : ℝ) (hs : s ∈ Icc t₀ T) (y₁ y₂ : ℝ) :
      |lam s y₁ (u₁ s y₁) i - lam s y₂ (u₁ s y₂) i| ≤ (Llam_x + Llam_w * M₁) * |y₁ - y₂| := by
    have hs₁ : s ∈ Icc t₀ T₁ := hsub₁ hs
    let p : ℝ → (Fin n → ℝ) := fun y j ↦ deriv (fun z ↦ u₁ s z j) y
    have hderiv (y : ℝ) := hb.hasDerivAt_lam_comp hU hs (hKU (hmem s hs₁ y))
      (hasDerivAt_pi.mpr (hu₁.isClassicalDiagSolOn.hasDerivAt_space hs₁ y)) i
    have hbound (y : ℝ) : ‖deriv (fun z ↦ lam s z (u₁ s y) i) y +
        fderiv ℝ (fun z ↦ lam s y z i) (u₁ s y) (p y)‖ ≤ Llam_x + Llam_w * M₁ := by
      have hpt := hb'.2.2.2.2.2 s hs y (u₁ s y) (hmem s hs₁ y) i
      have hp_norm : ‖p y‖ ≤ M₁ := (pi_norm_le_iff_of_nonneg hM₁0).mpr fun j ↦ by
        rw [Real.norm_eq_abs]; exact (hM₁ s hs₁ y j).2.2
      rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans (add_le_add hpt.2.1 ?_)
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (fun z ↦ lam s y z i) (u₁ s y)).le_opNorm (p y)).trans
        (mul_le_mul hpt.2.2.1 hp_norm (norm_nonneg _) hb'.1.2.2.2.1)
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ (hderiv y).hasDerivWithinAt) (fun y _ ↦ hbound y) (mem_univ y₂) (mem_univ y₁)
  exact eq_on_spaceTimeSlab_of_fderiv_continuousOn hU hu₁' hu₂'
    (fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn hb'.2.1)
    (fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn hb'.2.2.1)
    hlam_diff hg_diff (fun i ↦ (hb'.2.2.2.2.1 i).2.1) (fun i ↦ (hb'.2.2.2.2.1 i).2.2.2)
    (fun t ht x i ↦ (hb'.2.2.2.2.2 t ht x (u₁ t x) (hmem t (hsub₁ ht) x) i).1) hlam_lip₁

/-- **Uniqueness coherence**: any two compactly enclosed `C^1_b` slab solutions sharing `(t₀, u₀)`
agree on `[t₀, min T₁ T₂] × ℝ`. -/
theorem eq_on_min_of_isCompactlyEnclosedDiagSolOn {n : ℕ} {U : Set (Fin n → ℝ)}
    {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {u₀ : ℝ → (Fin n → ℝ)} {t₀ T₁ T₂ : ℝ}
    {u₁ u₂ : ℝ → ℝ → (Fin n → ℝ)} (hU : IsOpen U)
    (hloc : HasLocallyUniformDiagC1Bounds U t₀ lam g)
    (hu₁ : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ T₁ u₁)
    (hu₂ : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ T₂ u₂) :
    ∀ t ∈ Icc t₀ (min T₁ T₂), ∀ x : ℝ, u₁ t x = u₂ t x :=
  eq_of_isCompactlyEnclosedDiagSolOn_and_isClassicalDiagSolOn hU hloc hu₁ hu₂.isClassicalDiagSolOn

end ContinuationAndUniqueness

/-! ### 3. Canonical Maximal Lifespan and Coherent Maximal Solution -/

/-- Canonical maximal forward lifespan `T* ∈ ℝ≥0∞` of compactly enclosed `C^1_b` slab solutions. -/
def diagMaxLifespan {n : ℕ} (U : Set (Fin n → ℝ))
    (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (u₀ : ℝ → (Fin n → ℝ)) (t₀ : ℝ) : ℝ≥0∞ :=
  sSup ((fun T : ℝ ↦ ENNReal.ofReal (T - t₀)) ''
    {T : ℝ | ∃ u, IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ T u})

/-- Defining equation for `diagMaxLifespan`. -/
theorem diagMaxLifespan_def {n : ℕ} (U : Set (Fin n → ℝ))
    (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (u₀ : ℝ → (Fin n → ℝ)) (t₀ : ℝ) :
    diagMaxLifespan U lam g u₀ t₀ = sSup ((fun T : ℝ ↦ ENNReal.ofReal (T - t₀)) ''
      {T : ℝ | ∃ u, IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ T u}) := by rfl

/-- Canonical maximal classical solution evaluating a compactly enclosed `C^1_b` slab solution
covering time `t` whenever one exists, and `u₀ x` otherwise. -/
def diagMaxSol {n : ℕ} (U : Set (Fin n → ℝ))
    (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (u₀ : ℝ → (Fin n → ℝ)) (t₀ t x : ℝ) :
    Fin n → ℝ := by
  classical
  exact if h : ∃ T u, t ∈ Icc t₀ T ∧ IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ T u then
    h.choose_spec.choose t x else u₀ x

/-- Defining equation for `diagMaxSol`. -/
theorem diagMaxSol_def {n : ℕ} (U : Set (Fin n → ℝ))
    (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (u₀ : ℝ → (Fin n → ℝ)) (t₀ t x : ℝ) :
    diagMaxSol U lam g u₀ t₀ t x = by
      classical
      exact if h : ∃ T u, t ∈ Icc t₀ T ∧ IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ T u then
        h.choose_spec.choose t x else u₀ x := by rfl

section MaximalSolutionAPI
variable {n : ℕ} {U : Set (Fin n → ℝ)} {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {u₀ : ℝ → (Fin n → ℝ)} {t₀ T : ℝ}

private lemma isCompactlyEnclosedDiagSolOn_congr {v₁ v₂ : ℝ → ℝ → (Fin n → ℝ)}
    (hv : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ T v₁)
    (heq : ∀ t ∈ Icc t₀ T, ∀ x : ℝ, v₂ t x = v₁ t x) :
    IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ T v₂ := by
  obtain ⟨hsol, hbd, K, hK, hKU, hmem⟩ := isCompactlyEnclosedDiagSolOn_iff.mp hv
  obtain ⟨ht₀, hc1, hdom, hinit, hpde⟩ := isClassicalDiagSolOn_iff.mp hsol
  obtain ⟨_, _, M, hM0, hM⟩ := isBoundedC1Slab_iff.mp hbd
  have hc1' : ContDiffOn ℝ 1 (uncurry v₂) (spaceTimeSlab t₀ T) :=
    hc1.congr fun p hp ↦ heq p.1 (mem_spaceTimeSlab.mp hp) p.2
  refine isCompactlyEnclosedDiagSolOn_iff.mpr
    ⟨isClassicalDiagSolOn_iff.mpr ⟨ht₀, hc1', fun t ht x ↦ heq t ht x ▸ hdom t ht x,
        fun x ↦ (heq t₀ ⟨le_rfl, ht₀⟩ x).trans (hinit x), fun t ht x i ↦ ?_⟩,
      isBoundedC1Slab_iff.mpr ⟨ht₀, hc1', M, hM0, fun t ht x i ↦ ?_⟩,
      K, hK, hKU, fun t ht x ↦ heq t ht x ▸ hmem t ht x⟩
  · obtain ⟨qt, qx, hqt, hqx, heqn⟩ := hpde t ht x i
    exact ⟨qt, qx, hqt.congr (fun τ hτ ↦ congrFun (heq τ hτ x) i) (congrFun (heq t ht x) i),
      (show (fun y ↦ v₂ t y i) = fun y ↦ v₁ t y i from funext fun y ↦ congrFun (heq t ht y) i) ▸
        hqx, by rwa [heq t ht x]⟩
  · obtain ⟨hv_le, hdt_le, hdx_le⟩ := hM t ht x i
    rw [congrFun (heq t ht x) i,
      derivWithin_congr (fun τ hτ ↦ congrFun (heq τ hτ x) i) (congrFun (heq t ht x) i),
      show (fun y ↦ v₂ t y i) = fun y ↦ v₁ t y i from funext fun y ↦ congrFun (heq t ht y) i]
    exact ⟨hv_le, hdt_le, hdx_le⟩

/-- Strict positivity of `diagMaxLifespan` for admissible initial data. -/
theorem diagMaxLifespan_pos (hU : IsOpen U) (hloc : HasLocallyUniformDiagC1Bounds U t₀ lam g)
    (hinit : IsAdmissibleDiagInit U u₀) : 0 < diagMaxLifespan U lam g u₀ t₀ := by
  obtain ⟨δ, hδ, u, hu⟩ := exists_isCompactlyEnclosedDiagSolOn_of_admissible hU hloc hinit
  exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < (t₀ + δ) - t₀)).trans_le
    (le_sSup (mem_image_of_mem _ ⟨u, hu⟩))

/-- Every compactly enclosed slab solution ends strictly before `diagMaxLifespan`. -/
theorem ofReal_sub_lt_diagMaxLifespan_of_sol {u : ℝ → ℝ → (Fin n → ℝ)} (hU : IsOpen U)
    (hloc : HasLocallyUniformDiagC1Bounds U t₀ lam g)
    (hu : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ T u) :
    ENNReal.ofReal (T - t₀) < diagMaxLifespan U lam g u₀ t₀ := by
  obtain ⟨δ, hδ, v, hv, _⟩ := exists_extension_isCompactlyEnclosedDiagSolOn hU hloc hu
  have ht₀T : t₀ ≤ T := hu.isClassicalDiagSolOn.le
  exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < (T + δ) - t₀)).mpr
    (by linarith)).trans_le (le_sSup (mem_image_of_mem _ ⟨v, hv⟩))

/-- Every compactly enclosed slab solution coincides with `diagMaxSol` on `[t₀, T] × ℝ`. -/
theorem eq_diagMaxSol_of_isCompactlyEnclosedDiagSolOn {u : ℝ → ℝ → (Fin n → ℝ)} (hU : IsOpen U)
    (hloc : HasLocallyUniformDiagC1Bounds U t₀ lam g)
    (hu : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ T u) :
    ∀ t ∈ Icc t₀ T, ∀ x : ℝ, u t x = diagMaxSol U lam g u₀ t₀ t x := fun t ht x ↦ by
  classical
  rw [diagMaxSol_def]; split_ifs with h
  · exact eq_on_min_of_isCompactlyEnclosedDiagSolOn hU hloc hu h.choose_spec.choose_spec.2
      t ⟨ht.1, le_min ht.2 h.choose_spec.choose_spec.1.2⟩ x
  · exact False.elim (h ⟨T, u, ht, hu⟩)

/-- `diagMaxSol` is a classical compactly enclosed `C^1_b` slab solution on `[t₀, T]` whenever
`t₀ ≤ T` and `ENNReal.ofReal (T - t₀) < diagMaxLifespan U lam g u₀ t₀`. -/
theorem isCompactlyEnclosedDiagSolOn_diagMaxSol (hU : IsOpen U)
    (hloc : HasLocallyUniformDiagC1Bounds U t₀ lam g) (ht₀ : t₀ ≤ T)
    (hlt : ENNReal.ofReal (T - t₀) < diagMaxLifespan U lam g u₀ t₀) :
    IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ T (diagMaxSol U lam g u₀ t₀) := by
  obtain ⟨_, ⟨T', ⟨u, hu⟩, rfl⟩, hlt'⟩ := lt_sSup_iff.mp hlt
  have hT'_pos : 0 < T' - t₀ := by
    by_contra hle; simp [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle)] at hlt'
  have hTT' : T ≤ T' := by linarith [(ENNReal.ofReal_lt_ofReal_iff hT'_pos).mp hlt']
  have huT : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ T u :=
    (funext hu.isClassicalDiagSolOn.init : u t₀ = u₀) ▸ hu.mono ht₀ (Icc_subset_Icc_right hTT')
  exact isCompactlyEnclosedDiagSolOn_congr huT fun t ht x ↦
    (eq_diagMaxSol_of_isCompactlyEnclosedDiagSolOn hU hloc huT t ht x).symm

/-- Any classical solution `v` on `[t₀, T]` with `ENNReal.ofReal (T - t₀) < diagMaxLifespan`
coincides with `diagMaxSol` on `[t₀, T] × ℝ`. -/
theorem eq_diagMaxSol_of_isClassicalDiagSolOn {v : ℝ → ℝ → (Fin n → ℝ)} (hU : IsOpen U)
    (hloc : HasLocallyUniformDiagC1Bounds U t₀ lam g)
    (hv : IsClassicalDiagSolOn U lam g u₀ t₀ T v)
    (hlt : ENNReal.ofReal (T - t₀) < diagMaxLifespan U lam g u₀ t₀) :
    ∀ t ∈ Icc t₀ T, ∀ x : ℝ, v t x = diagMaxSol U lam g u₀ t₀ t x := fun t ht x ↦
  (eq_of_isCompactlyEnclosedDiagSolOn_and_isClassicalDiagSolOn hU hloc
    (isCompactlyEnclosedDiagSolOn_diagMaxSol hU hloc hv.le hlt) hv t
    ⟨ht.1, le_min ht.2 ht.2⟩ x).symm

/-- `diagMaxSol` is a local-in-time classical `C^1_b` solution on its maximal half-open horizon. -/
theorem isLocalDiagSolOn_diagMaxSol (hU : IsOpen U)
    (hloc : HasLocallyUniformDiagC1Bounds U t₀ lam g) :
    IsLocalDiagSolOn U lam g u₀ t₀ (diagMaxLifespan U lam g u₀ t₀) (diagMaxSol U lam g u₀ t₀) :=
  isLocalDiagSolOn_iff.mpr fun _ hT ↦ isCompactlyEnclosedDiagSolOn_diagMaxSol hU hloc
    (mem_halfOpenHorizon.mp hT).1 (mem_halfOpenHorizon.mp hT).2

/-- At initial time `t = t₀`, `diagMaxSol` evaluates to `u₀`. -/
@[simp, grind =] theorem diagMaxSol_init (U : Set (Fin n → ℝ))
    (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (u₀ : ℝ → (Fin n → ℝ)) (t₀ x : ℝ) :
    diagMaxSol U lam g u₀ t₀ t₀ x = u₀ x := by
  classical
  rw [diagMaxSol_def]; split_ifs with h
  · exact h.choose_spec.choose_spec.2.isClassicalDiagSolOn.init x
  · rfl

/-! ### 4. Continuation / Blow-Up Alternative -/

/-- When `diagMaxLifespan U lam g u₀ t₀ < ⊤` for admissible initial data, the terminal time
`t₀ + (diagMaxLifespan U lam g u₀ t₀).toReal` strictly exceeds `t₀`. -/
theorem lt_add_toReal_diagMaxLifespan_of_lt_top (hU : IsOpen U)
    (hloc : HasLocallyUniformDiagC1Bounds U t₀ lam g) (hinit : IsAdmissibleDiagInit U u₀)
    (hfin : diagMaxLifespan U lam g u₀ t₀ < ⊤) :
    t₀ < t₀ + (diagMaxLifespan U lam g u₀ t₀).toReal := by
  linarith [ENNReal.toReal_pos (diagMaxLifespan_pos hU hloc hinit).ne' hfin.ne]

/-- Identification of `halfOpenHorizon t₀ (diagMaxLifespan U lam g u₀ t₀)` with `Ico` when
finite. -/
theorem halfOpenHorizon_diagMaxLifespan_of_lt_top (hfin : diagMaxLifespan U lam g u₀ t₀ < ⊤) :
    halfOpenHorizon t₀ (diagMaxLifespan U lam g u₀ t₀) =
      Ico t₀ (t₀ + (diagMaxLifespan U lam g u₀ t₀).toReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hfin.ne]
  exact halfOpenHorizon_ofReal t₀ ENNReal.toReal_nonneg

/-- **Continuation / blow-up alternative**: if `diagMaxLifespan U lam g u₀ t₀ < ⊤`, then on
`[t₀, Tstar)`, `diagMaxSol` cannot simultaneously remain in a compact subset `K ⊆ U` and have
uniformly bounded spatial derivative `∂_x u`. -/
theorem not_compactlyEnclosed_and_deriv_bounded_of_lt_top (hU : IsOpen U)
    (hloc : HasLocallyUniformDiagC1Bounds U t₀ lam g) (hinit : IsAdmissibleDiagInit U u₀)
    (hfin : diagMaxLifespan U lam g u₀ t₀ < ⊤) :
    let Tstar := t₀ + (diagMaxLifespan U lam g u₀ t₀).toReal
    ¬ ((∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ U ∧
          ∀ t ∈ Ico t₀ Tstar, ∀ x : ℝ, diagMaxSol U lam g u₀ t₀ t x ∈ K) ∧
        ∃ M ≥ 0, ∀ t ∈ Ico t₀ Tstar, ∀ x : ℝ, ∀ i : Fin n,
          |deriv (fun y ↦ diagMaxSol U lam g u₀ t₀ t y i) x| ≤ M) := by
  intro Tstar; rintro ⟨⟨K, hK, hKU, hK_mem⟩, ⟨M, hM0, hM_deriv⟩⟩
  set L := diagMaxLifespan U lam g u₀ t₀
  have hL_pos : 0 < L.toReal := ENNReal.toReal_pos (diagMaxLifespan_pos hU hloc hinit).ne' hfin.ne
  have ht₀_lt : t₀ < Tstar := by dsimp only [Tstar]; linarith
  obtain ⟨ρ, hρ, hρU⟩ := exists_thickenedCompact_subset hU hK hKU
  obtain ⟨Mlam, Llam_x, Llam_w, Mg, Lg_x, Lg_w, hb⟩ :=
    hloc (Tstar + 1) (by linarith) (thickenedCompact K ρ) (isCompact_thickenedCompact hK ρ) hρU
  have hb' := hasUniformDiagC1Bounds_iff.mp hb
  set δ := courantLaxStep ρ 1 M Mlam Llam_x Llam_w Mg Lg_x Lg_w
  have hδ : 0 < δ := courantLaxStep_pos hρ zero_lt_one hM0 hb'.1.2.1 hb'.1.2.2.1 hb'.1.2.2.2.1
    hb'.1.2.2.2.2.1 hb'.1.2.2.2.2.2.1 hb'.1.2.2.2.2.2.2
  set t₁ := max t₀ (Tstar - δ / 2)
  have ht₀₁ : t₀ ≤ t₁ := le_max_left _ _; have ht₁_lt : t₁ < Tstar := max_lt ht₀_lt (by linarith)
  have ht₁_mem : t₁ ∈ Ico t₀ Tstar := ⟨ht₀₁, ht₁_lt⟩
  have hlt_L : ENNReal.ofReal (t₁ - t₀) < L := by
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (by dsimp only [Tstar] at ht₁_lt; linarith)
  have hu₁ := isCompactlyEnclosedDiagSolOn_diagMaxSol hU hloc ht₀₁ hlt_L
  have hb₁ := hb.mono_slab (by linarith : t₁ ≤ t₁ + 1)
    (Icc_subset_Icc ht₀₁ (by linarith : t₁ + 1 ≤ Tstar + 1))
  have hslice_c1 := contDiff_slice_of_isClassicalDiagSolOn hu₁.isClassicalDiagSolOn ⟨ht₀₁, le_rfl⟩
  obtain ⟨w, hw, _, _⟩ := exists_isCompactlyEnclosedDiagSolOn hU hK hρ hρU
    (by linarith : t₁ < t₁ + 1) hb₁ hM0 hslice_c1 (hK_mem t₁ ht₁_mem) (hM_deriv t₁ ht₁_mem)
  rw [add_sub_cancel_left] at hw
  have hlt_ext := ofReal_sub_lt_diagMaxLifespan_of_sol hU hloc (hu₁.glue hw)
  have hge_ext : L ≤ ENNReal.ofReal ((t₁ + δ) - t₀) := by
    rw [← ENNReal.ofReal_toReal hfin.ne]; have hle : Tstar - δ / 2 ≤ t₁ := le_max_right _ _
    exact ENNReal.ofReal_le_ofReal (by dsimp only [Tstar] at hle; linarith)
  exact (hlt_ext.trans_le hge_ext).false

end MaximalSolutionAPI

/-! ### 5. Global Existence and Finite-Time Blow-Up Sharpness Witnesses -/

section LifespanWitnesses

/-- **Global existence witness (`T* = ⊤`)**: the scalar damped transport equation
`∂_t u + c₀ ∂_x u = -μ u` with initial data `sin x` has infinite maximal lifespan. -/
theorem diagMaxLifespan_dampedTransport_eq_top (c₀ μ t₀ : ℝ) :
    diagMaxLifespan (n := 1) univ (fun _ _ _ _ ↦ c₀) (fun _ _ w i ↦ -μ * w i)
      (fun x _ ↦ Real.sin x) t₀ = ⊤ := by
  set L := diagMaxLifespan (n := 1) univ (fun _ _ _ _ ↦ c₀) (fun _ _ w i ↦ -μ * w i)
    (fun x _ ↦ Real.sin x) t₀
  by_contra hne
  have hfin : L < ⊤ := lt_top_iff_ne_top.mpr hne; set R := L.toReal + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hsol := isCompactlyEnclosedDiagSolOn_dampedTransportWitness c₀ μ t₀
    (t₁ := t₀ + R) (by linarith)
  have hle : ENNReal.ofReal ((t₀ + R) - t₀) ≤ L := le_sSup (mem_image_of_mem _ ⟨_, hsol⟩)
  rw [add_sub_cancel_left, ← ENNReal.ofReal_toReal hfin.ne] at hle
  linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle]

/-- Locally uniform `C^1` bounds for the scalar quadratic Riccati system `∂_t u = u^2` on `univ`. -/
theorem hasLocallyUniformDiagC1Bounds_riccatiOde :
    HasLocallyUniformDiagC1Bounds (n := 1) univ 0 0 (fun _ _ w _ ↦ (w 0) ^ 2) := by
  intro Tmax hT K hK _; obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  set R : ℝ := max 0 R₀; have hR : 0 ≤ R := le_max_left 0 R₀
  let L₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
  have hfd_eq (w : Fin 1 → ℝ) : fderiv ℝ (fun z : Fin 1 → ℝ ↦ (z 0) ^ 2) w = (2 * w 0) • L₀ := by
    change fderiv ℝ ((fun r : ℝ ↦ r ^ 2) ∘ L₀) w = (2 * w 0) • L₀
    have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * w 0) (w 0) := by
      simpa using hasDerivAt_pow 2 (w 0)
    exact ((hd.comp_hasFDerivAt w L₀.hasFDerivAt).congr_fderiv (f' := (2 * w 0) • L₀)
      (by ext v; simp [L₀])).fderiv
  refine ⟨0, 0, 0, R ^ 2, 0, 2 * R * ‖L₀‖, hasUniformDiagC1Bounds_iff.mpr
    ⟨⟨hT, le_rfl, le_rfl, le_rfl, sq_nonneg R, le_rfl, by positivity⟩, continuousOn_const,
      (continuous_pi fun _ ↦ (L₀.continuous.comp
        (continuous_snd.comp continuous_snd)).pow 2).continuousOn,
      fun _ _ _ ↦ ⟨contDiffOn_const, ((L₀.contDiff.comp contDiff_snd).pow 2).contDiffOn⟩,
      fun i ↦ ?_, fun _ _ _ w hw _ ↦ ?_⟩⟩
  · have h1 : (fun p : ℝ × ℝ × (Fin 1 → ℝ) ↦
        deriv (fun y ↦ (0 : ℝ → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ)) p.1 y p.2.2 i) p.2.1) = 0 := by
      ext; simp
    have h2 : (fun p : ℝ × ℝ × (Fin 1 → ℝ) ↦
        fderiv ℝ (fun z ↦ (0 : ℝ → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ)) p.1 p.2.1 z i) p.2.2) = 0 := by
      ext; simp
    have h3 : (fun p : ℝ × ℝ × (Fin 1 → ℝ) ↦ deriv (fun _ : ℝ ↦ (p.2.2 0) ^ 2) p.2.1) = 0 := by
      ext; simp
    refine ⟨h1 ▸ continuousOn_const, h2 ▸ continuousOn_const, h3 ▸ continuousOn_const, ?_⟩
    exact ((continuous_const.mul (L₀.continuous.comp (continuous_snd.comp continuous_snd))).smul
      continuous_const).continuousOn.congr fun p _ ↦ hfd_eq p.2.2
  · have hw_abs : |w 0| ≤ R :=
      ((Real.norm_eq_abs _ ▸ norm_le_pi_norm w 0).trans (hR₀ w hw)).trans (le_max_right 0 R₀)
    have hsq : |(w 0) ^ 2| ≤ R ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hw_abs 2
    have hfn : ‖fderiv ℝ (fun z : Fin 1 → ℝ ↦ (z 0) ^ 2) w‖ ≤ 2 * R * ‖L₀‖ := by
      rw [hfd_eq w, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_abs zero_le_two)
        (norm_nonneg L₀)
    exact ⟨by simp, by simp, by simp, hsq, by simp, hfn⟩

/-- Constant initial profile `u₀ ≡ 1` is an admissible initial datum on `univ`. -/
theorem isAdmissibleDiagInit_const_one : IsAdmissibleDiagInit (n := 1) univ (fun _ _ ↦ 1) :=
  ⟨contDiff_const, ⟨{fun _ ↦ 1}, isCompact_singleton, subset_univ _, fun _ ↦ rfl⟩,
    0, le_rfl, fun _ _ ↦ by simp⟩

/-- **Finite-time blow-up sharpness witness (`T* = 1`)**: `∂_t u = u^2` (`λ = 0`, `g(w) = w_0^2`)
with `u₀ ≡ 1` at `t₀ = 0` has exact maximal forward lifespan `1`, instantiating the blow-up
alternative via `u(t, x) = (1 - t)⁻¹ → ∞` as `t → 1⁻` while `∂_x u ≡ 0`. -/
theorem diagMaxLifespan_riccatiOde_eq_one :
    diagMaxLifespan (n := 1) univ 0 (fun _ _ w _ ↦ (w 0) ^ 2) (fun _ _ ↦ 1) 0 = 1 := by
  set L := diagMaxLifespan (n := 1) univ 0 (fun _ _ w _ ↦ (w 0) ^ 2) (fun _ _ ↦ 1) 0
  refine le_antisymm (sSup_le ?_) (le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_)
  · rintro _ ⟨T, ⟨u, hu⟩, rfl⟩
    suffices hlt : T < 1 by
      dsimp only; rw [sub_zero, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hlt.le
    by_contra hge; have hT1 : 1 ≤ T := not_lt.mp hge
    let y : ℝ → ℝ := fun t ↦ u t 0 0
    have hy_cont : ContinuousOn y (Icc 0 1) :=
      (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).continuous.comp_continuousOn
        hu.isClassicalDiagSolOn.contDiffOn.continuousOn).comp
        (continuousOn_id.prodMk continuousOn_const)
        fun t (ht : t ∈ Icc 0 1) ↦ mem_spaceTimeSlab.mpr ⟨ht.1, ht.2.trans hT1⟩).congr
        fun _ _ ↦ rfl
    have hy0 : y 0 = 1 := congrFun (hu.isClassicalDiagSolOn.init 0) 0
    have hy_dw (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt y ((y t) ^ 2) (Icc 0 1) t := by
      obtain ⟨qt, _, hqt, _, hpde⟩ :=
        (isClassicalDiagSolOn_iff.mp hu.isClassicalDiagSolOn).2.2.2.2 t ⟨ht.1, ht.2.trans hT1⟩ 0 0
      refine (hqt.mono (Icc_subset_Icc_right hT1)).congr_deriv ?_
      simp at hpde; dsimp only [y]; linarith
    have hy_di (t : ℝ) (ht : t ∈ Ioo 0 1) : HasDerivAt y ((y t) ^ 2) t :=
      (hy_dw t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hy_ge1 (t : ℝ) (ht : t ∈ Icc 0 1) : 1 ≤ y t := by
      have hsub : uIcc 0 t ⊆ Icc 0 1 := by
        rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
      have hftc := integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hy_cont.mono (Icc_subset_Icc_right ht.2)) (fun s hs ↦ hy_di s ⟨hs.1, hs.2.trans_le ht.2⟩)
        ((hy_cont.pow 2).mono hsub).intervalIntegrable
      linarith [intervalIntegral.integral_nonneg (μ := volume) ht.1 fun s _ ↦ sq_nonneg (y s)]
    have hy_ne (t : ℝ) (ht : t ∈ Icc 0 1) : y t ≠ 0 := by linarith [hy_ge1 t ht]
    have hz_ftc := integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((hy_cont.inv₀ hy_ne).add continuousOn_id)
      (fun t ht ↦ by
        have h1 : HasDerivAt (fun s ↦ (y s)⁻¹ + s) 0 t :=
          ((hy_di t ht).inv (hy_ne t (Ioo_subset_Icc_self ht)) |>.add
            (hasDerivAt_id' t)).congr_deriv (by field_simp [hy_ne t (Ioo_subset_Icc_self ht)]; ring)
        exact h1)
      intervalIntegrable_const
    simp [hy0] at hz_ftc
    linarith [hy_ge1 1 ⟨zero_le_one, le_rfl⟩]
  · have hr_top : r ≠ ⊤ := (hr.trans_le le_top).ne
    have h_eq := ENNReal.ofReal_toReal hr_top
    set T := r.toReal; have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
    have hT1 : T < 1 := by
      rw [← h_eq, ← ENNReal.ofReal_one] at hr
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hr
    let u : ℝ → ℝ → (Fin 1 → ℝ) := fun t _ _ ↦ (1 - t)⁻¹
    have h1T : 0 < 1 - T := by linarith
    have hc1 : ContDiffOn ℝ 1 (uncurry u) (spaceTimeSlab 0 T) :=
      contDiffOn_pi.mpr fun _ ↦ (contDiffOn_const.sub contDiffOn_fst).inv fun p hp ↦ by
        linarith [(mem_spaceTimeSlab.mp hp).2]
    have hdt (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (fun τ ↦ (1 - τ)⁻¹) (((1 - t)⁻¹) ^ 2) t := by
      have hne : 1 - t ≠ 0 := by linarith [ht.2]
      have h1 : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      exact (h1.inv hne).congr_deriv (by field_simp [hne])
    have hsol : IsClassicalDiagSolOn univ 0 (fun _ _ w _ ↦ (w 0) ^ 2) (fun _ _ ↦ 1) 0 T u :=
      isClassicalDiagSolOn_iff.mpr ⟨hT0, hc1, fun _ _ _ ↦ mem_univ _, fun _ ↦ by ext; simp [u],
        fun t ht x _ ↦ ⟨((1 - t)⁻¹) ^ 2, 0, (hdt t ht).hasDerivWithinAt,
          hasDerivAt_const x (1 - t)⁻¹, by simp [u]⟩⟩
    set B : ℝ := (1 - T)⁻¹; have hB0 : 0 < B := inv_pos.mpr h1T
    have hinv_le (t : ℝ) (ht : t ∈ Icc 0 T) : |(1 - t)⁻¹| ≤ B := by
      rw [abs_of_pos (inv_pos.mpr (by linarith [ht.2]))]; exact inv_anti₀ h1T (by linarith [ht.2])
    have hbd : IsBoundedC1Slab u 0 T := by
      refine isBoundedC1Slab_iff.mpr
        ⟨hT0, hc1, B + B ^ 2, by positivity, fun t ht x _ ↦ ⟨?_, ?_, ?_⟩⟩
      · exact (hinv_le t ht).trans (by nlinarith)
      · rcases eq_or_lt_of_le hT0 with h0 | hpos
        · have hT_eq : T = 0 := h0.symm
          have ht_eq : t = 0 := le_antisymm (ht.2.trans_eq hT_eq) ht.1
          rw [hT_eq, ht_eq, Icc_self, derivWithin_zero_of_not_accPt fun h ↦
            (accPt_iff_frequently.mp h) (Eventually.of_forall fun _ ⟨hne, hy⟩ ↦ hne hy), abs_zero]
          positivity
        · rw [((hdt t ht).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hpos t ht), abs_pow]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hinv_le t ht) 2).trans (by linarith)
      · dsimp only [u]; rw [deriv_const, abs_zero]; positivity
    have henc : IsCompactlyEnclosedDiagSolOn univ 0 (fun _ _ w _ ↦ (w 0) ^ 2) (fun _ _ ↦ 1)
        0 T u :=
      isCompactlyEnclosedDiagSolOn_iff.mpr ⟨hsol, hbd, closedBall 0 B, isCompact_closedBall 0 B,
        subset_univ _, fun t ht _ ↦ by
          rw [mem_closedBall, dist_zero_right]
          exact (pi_norm_le_iff_of_nonneg hB0.le).mpr fun _ ↦ by
            simpa only [Real.norm_eq_abs, u] using hinv_le t ht⟩
    rw [← h_eq, ← sub_zero T]; exact le_sSup (mem_image_of_mem _ ⟨u, henc⟩)

end LifespanWitnesses

end DiagonalHyperbolic
