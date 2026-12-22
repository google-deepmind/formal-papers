/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Dependence.Copula.SurvivalSklar

/-!
# Coordinate Reflections of Bivariate Copulas and Mixed-Monotonicity Sklar Duality

This module defines the single-coordinate reflections `ProbabilityTheory.Copula.flipLeft` and
`ProbabilityTheory.Copula.flipRight` on bivariate copulas (`C_L(u, v) = v - C(1 - u, v)` and
`C_R(u, v) = u - C(u, 1 - v)`), establishes their Klein four-group and dihedral $D_4$ algebraic
relations with `Copula.survival` and `Copula.swap`, order-reversing concordance isomorphisms,
closed-form action on canonical families (`indep`, `frechetUpper`, `frechetLower`, `fgm`, `mix`),
and mixed strictly monotone / strictly antitone Sklar pushforward dualities under standard Lean
axioms.

## Main definitions

* `ProbabilityTheory.Copula.flipLeft`, `ProbabilityTheory.Copula.flipRight`: single-coordinate
  reflections of a bivariate copula.
* `ProbabilityTheory.Copula.flipLeftOrderIso`, `ProbabilityTheory.Copula.flipRightOrderIso`:
  involutive order-reversing concordance isomorphisms `Copula ≃o Copulaᵒᵈ`.

## Main results

* `ProbabilityTheory.Copula.flipLeft_flipLeft`, `ProbabilityTheory.Copula.flipRight_flipRight`,
  `ProbabilityTheory.Copula.flipLeft_flipRight`, `ProbabilityTheory.Copula.flipRight_flipLeft`,
  `ProbabilityTheory.Copula.flipLeft_survival`, `ProbabilityTheory.Copula.survival_flipLeft`,
  `ProbabilityTheory.Copula.flipRight_survival`, `ProbabilityTheory.Copula.survival_flipRight`,
  `ProbabilityTheory.Copula.swap_flipLeft`, `ProbabilityTheory.Copula.swap_flipRight`:
  involutive, Klein-4, and dihedral $D_4$ commutation relations with survival and transpose.
* `ProbabilityTheory.Copula.flipLeft_indep`, `ProbabilityTheory.Copula.flipRight_indep`,
  `ProbabilityTheory.Copula.flipLeft_frechetUpper`,
  `ProbabilityTheory.Copula.flipLeft_frechetLower`,
  `ProbabilityTheory.Copula.flipRight_frechetUpper`,
  `ProbabilityTheory.Copula.flipRight_frechetLower`, `ProbabilityTheory.Copula.flipLeft_fgm`,
  `ProbabilityTheory.Copula.flipRight_fgm`, `ProbabilityTheory.Copula.flipLeft_mix`,
  `ProbabilityTheory.Copula.flipRight_mix`: action on canonical copula families and mixtures.
* `ProbabilityTheory.sklarCopula_map_prodMap_of_strictAnti_fst`,
  `ProbabilityTheory.sklarCopula_map_prodMap_of_strictMono_fst_strictAnti_snd`: mixed strictly
  monotone / strictly antitone Sklar pushforward dualities for atomless-marginal laws.

## References

* Roger B. Nelsen, *An Introduction to Copulas*, 2nd ed., Springer, 2006,
  `doi:10.1007/0-387-28678-0`.
* Harry Joe, *Multivariate Models and Multivariate Dependence Concepts*, Chapman & Hall/CRC, 1997,
  `doi:10.1201/b13150`.
* Christian Genest, Johanna Nešlehová, and Jean-François Quessy, *Tests of symmetry for bivariate
  copulas*, Ann. Inst. Statist. Math. (2011), `doi:10.1007/s10463-011-0337-6`.
* Jialing Han, Yu-Ning Li, *Approximate Factor Model with S-vine Copula Structure*,
  arXiv:2508.11619 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set

namespace ProbabilityTheory

namespace Copula

/-! ### 1. Single-coordinate reflections `flipLeft` and `flipRight` -/

/-- Left-coordinate reflection `(u, v) ↦ v - C(1 - u, v)` of a bivariate copula `C`,
corresponding to replacing `(U, V)` by `(1 - U, V)`. -/
def flipLeft (C : Copula) : Copula where
  toFun u v := (v : ℝ) - C (unitInterval.symm u) v
  zero_right' u := by simp
  zero_left' v := by simp [unitInterval.symm_zero]
  one_right' u := by simp [unitInterval.coe_symm_eq]
  one_left' v := by simp [unitInterval.symm_one]
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    have h := C.rectVol_nonneg (unitInterval.symm_le_symm.mpr hu) hv
    rw [rectVol_def] at h
    linarith

/-- Pointwise evaluation of `Copula.flipLeft`. -/
@[simp, grind =]
theorem flipLeft_apply (C : Copula) (u v : unitInterval) :
    C.flipLeft u v = (v : ℝ) - C (unitInterval.symm u) v := by
  rw [← toFun_eq_coe]
  rfl

/-- Right-coordinate reflection `(u, v) ↦ u - C(u, 1 - v)` of a bivariate copula `C`,
corresponding to replacing `(U, V)` by `(U, 1 - V)`. -/
def flipRight (C : Copula) : Copula where
  toFun u v := (u : ℝ) - C u (unitInterval.symm v)
  zero_right' u := by simp [unitInterval.symm_zero]
  zero_left' v := by simp
  one_right' u := by simp [unitInterval.symm_one]
  one_left' v := by simp [unitInterval.coe_symm_eq]
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    have h := C.rectVol_nonneg hu (unitInterval.symm_le_symm.mpr hv)
    rw [rectVol_def] at h
    linarith

/-- Pointwise evaluation of `Copula.flipRight`. -/
@[simp, grind =]
theorem flipRight_apply (C : Copula) (u v : unitInterval) :
    C.flipRight u v = (u : ℝ) - C u (unitInterval.symm v) := by
  rw [← toFun_eq_coe]
  rfl

/-! ### 2. Algebraic involutions, dihedral relations, and order automorphisms -/

/-- Left reflection of bivariate copulas is an involution. -/
@[simp]
theorem flipLeft_flipLeft (C : Copula) : C.flipLeft.flipLeft = C := by
  ext u v
  simp only [flipLeft_apply, unitInterval.symm_symm]
  ring

/-- Right reflection of bivariate copulas is an involution. -/
@[simp]
theorem flipRight_flipRight (C : Copula) : C.flipRight.flipRight = C := by
  ext u v
  simp only [flipRight_apply, unitInterval.symm_symm]
  ring

/-- Composing `flipLeft` then `flipRight` yields `Copula.survival`. -/
@[simp]
theorem flipLeft_flipRight (C : Copula) : C.flipLeft.flipRight = C.survival := by
  ext u v
  simp only [flipRight_apply, flipLeft_apply, survival_apply, unitInterval.coe_symm_eq]
  ring

/-- Composing `flipRight` then `flipLeft` yields `Copula.survival`. -/
@[simp]
theorem flipRight_flipLeft (C : Copula) : C.flipRight.flipLeft = C.survival := by
  ext u v
  simp only [flipLeft_apply, flipRight_apply, survival_apply, unitInterval.coe_symm_eq]
  ring

/-- Left reflection followed by survival yields right reflection. -/
@[simp]
theorem flipLeft_survival (C : Copula) : C.flipLeft.survival = C.flipRight := by
  rw [← flipLeft_flipRight, flipLeft_flipLeft]

/-- Survival followed by left reflection yields right reflection. -/
@[simp]
theorem survival_flipLeft (C : Copula) : C.survival.flipLeft = C.flipRight := by
  rw [← flipRight_flipLeft, flipLeft_flipLeft]

/-- Right reflection followed by survival yields left reflection. -/
@[simp]
theorem flipRight_survival (C : Copula) : C.flipRight.survival = C.flipLeft := by
  rw [← flipRight_flipLeft, flipRight_flipRight]

/-- Survival followed by right reflection yields left reflection. -/
@[simp]
theorem survival_flipRight (C : Copula) : C.survival.flipRight = C.flipLeft := by
  rw [← flipLeft_flipRight, flipRight_flipRight]

/-- Coordinate transposition conjugates `flipLeft` into `flipRight`. -/
theorem swap_flipLeft (C : Copula) : C.flipLeft.swap = C.swap.flipRight := by
  ext u v
  simp [flipLeft_apply, flipRight_apply]

/-- Coordinate transposition conjugates `flipRight` into `flipLeft`. -/
theorem swap_flipRight (C : Copula) : C.flipRight.swap = C.swap.flipLeft := by
  ext u v
  simp [flipLeft_apply, flipRight_apply]

/-- Left coordinate reflection `C ↦ C.flipLeft` as an order-reversing isomorphism
`Copula ≃o Copulaᵒᵈ`. -/
def flipLeftOrderIso : Copula ≃o Copulaᵒᵈ where
  toFun C := OrderDual.toDual C.flipLeft
  invFun C := (OrderDual.ofDual C).flipLeft
  left_inv C := by simp
  right_inv C := by simp
  map_rel_iff' := by
    intro C₁ C₂
    change OrderDual.toDual C₁.flipLeft ≤ OrderDual.toDual C₂.flipLeft ↔ C₁ ≤ C₂
    rw [OrderDual.toDual_le_toDual, le_def, le_def]
    simp only [flipLeft_apply]
    constructor
    · intro h u v
      have h' := h (unitInterval.symm u) v
      simp only [unitInterval.symm_symm] at h'
      linarith
    · intro h u v
      linarith [h (unitInterval.symm u) v]

/-- Evaluation of `Copula.flipLeftOrderIso` agrees with `OrderDual.toDual ∘ Copula.flipLeft`. -/
@[simp]
theorem flipLeftOrderIso_apply (C : Copula) :
    flipLeftOrderIso C = OrderDual.toDual C.flipLeft :=
  (rfl)

/-- Right coordinate reflection `C ↦ C.flipRight` as an order-reversing isomorphism
`Copula ≃o Copulaᵒᵈ`. -/
def flipRightOrderIso : Copula ≃o Copulaᵒᵈ where
  toFun C := OrderDual.toDual C.flipRight
  invFun C := (OrderDual.ofDual C).flipRight
  left_inv C := by simp
  right_inv C := by simp
  map_rel_iff' := by
    intro C₁ C₂
    change OrderDual.toDual C₁.flipRight ≤ OrderDual.toDual C₂.flipRight ↔ C₁ ≤ C₂
    rw [OrderDual.toDual_le_toDual, le_def, le_def]
    simp only [flipRight_apply]
    constructor
    · intro h u v
      have h' := h u (unitInterval.symm v)
      simp only [unitInterval.symm_symm] at h'
      linarith
    · intro h u v
      linarith [h u (unitInterval.symm v)]

/-- Evaluation of `Copula.flipRightOrderIso` agrees with `OrderDual.toDual ∘ Copula.flipRight`. -/
@[simp]
theorem flipRightOrderIso_apply (C : Copula) :
    flipRightOrderIso C = OrderDual.toDual C.flipRight :=
  (rfl)

/-! ### 3. Action on canonical copula families -/

/-- The independence copula is invariant under left reflection. -/
@[simp]
theorem flipLeft_indep : indep.flipLeft = indep := by
  ext u v
  simp only [flipLeft_apply, indep_apply, unitInterval.coe_symm_eq]
  ring

/-- The independence copula is invariant under right reflection. -/
@[simp]
theorem flipRight_indep : indep.flipRight = indep := by
  ext u v
  simp only [flipRight_apply, indep_apply, unitInterval.coe_symm_eq]
  ring

/-- Left reflection maps `frechetUpper` to `frechetLower`. -/
@[simp]
theorem flipLeft_frechetUpper : frechetUpper.flipLeft = frechetLower := by
  ext u v
  simp only [flipLeft_apply, frechetUpper_apply, frechetLower_apply, unitInterval.coe_symm_eq]
  rcases le_total (1 - (u : ℝ)) v with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

/-- Left reflection maps `frechetLower` to `frechetUpper`. -/
@[simp]
theorem flipLeft_frechetLower : frechetLower.flipLeft = frechetUpper := by
  rw [← flipLeft_frechetUpper, flipLeft_flipLeft]

/-- Right reflection maps `frechetUpper` to `frechetLower`. -/
@[simp]
theorem flipRight_frechetUpper : frechetUpper.flipRight = frechetLower := by
  ext u v
  simp only [flipRight_apply, frechetUpper_apply, frechetLower_apply, unitInterval.coe_symm_eq]
  rcases le_total (u : ℝ) (1 - (v : ℝ)) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

/-- Right reflection maps `frechetLower` to `frechetUpper`. -/
@[simp]
theorem flipRight_frechetLower : frechetLower.flipRight = frechetUpper := by
  rw [← flipRight_frechetUpper, flipRight_flipRight]

/-- Left reflection negates the FGM dependence parameter: `(fgm θ hθ).flipLeft = fgm (-θ) _`. -/
@[simp]
theorem flipLeft_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (fgm θ hθ).flipLeft = fgm (-θ) (Set.mem_Icc.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩) := by
  ext u v
  rw [flipLeft_apply, fgm_apply, fgm_apply, unitInterval.coe_symm_eq]
  ring

/-- Right reflection negates the FGM dependence parameter: `(fgm θ hθ).flipRight = fgm (-θ) _`. -/
@[simp]
theorem flipRight_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (fgm θ hθ).flipRight =
      fgm (-θ) (Set.mem_Icc.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩) := by
  ext u v
  rw [flipRight_apply, fgm_apply, fgm_apply, unitInterval.coe_symm_eq]
  ring

/-- Left reflection preserves convex mixtures of bivariate copulas. -/
theorem flipLeft_mix (t : unitInterval) (C₁ C₂ : Copula) :
    (mix t C₁ C₂).flipLeft = mix t C₁.flipLeft C₂.flipLeft := by
  ext u v
  simp only [flipLeft_apply, mix_apply]
  ring

/-- Right reflection preserves convex mixtures of bivariate copulas. -/
theorem flipRight_mix (t : unitInterval) (C₁ C₂ : Copula) :
    (mix t C₁ C₂).flipRight = mix t C₁.flipRight C₂.flipRight := by
  ext u v
  simp only [flipRight_apply, mix_apply]
  ring

end Copula

/-! ### 4. Mixed strictly monotone / strictly antitone Sklar pushforward dualities -/

private lemma fst_map_prodMap_refl (π : Measure (ℝ × ℝ)) {φ ψ : ℝ → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    (π.map (Prod.map φ ψ)).fst = π.fst.map φ := by
  rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (hφ.prodMap hψ),
    Measure.map_map hφ measurable_fst]
  rfl

private lemma snd_map_prodMap_refl (π : Measure (ℝ × ℝ)) {φ ψ : ℝ → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    (π.map (Prod.map φ ψ)).snd = π.snd.map ψ := by
  rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (hφ.prodMap hψ),
    Measure.map_map hψ measurable_snd]
  rfl

private lemma cdfUnit_map_strictMono_refl (μ : Measure ℝ) [IsProbabilityMeasure μ] {φ : ℝ → ℝ}
    (hφ : StrictMono φ) (x : ℝ) : cdfUnit (μ.map φ) (φ x) = cdfUnit μ x := by
  ext
  rw [coe_cdfUnit, coe_cdfUnit, μ.cdf_map φ hφ.monotone.measurable.aemeasurable, cdf_eq_real]
  congr 1
  ext z
  simp [hφ.le_iff_le]

private lemma cdfUnit_map_strictAnti_refl (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {φ : ℝ → ℝ} (hφ : StrictAnti φ) (x : ℝ) :
    cdfUnit (μ.map φ) (φ x) = survivalUnit μ x := by
  ext
  rw [coe_cdfUnit, coe_survivalUnit, survivalFun_eq_measureReal_Ioi,
    μ.cdf_map φ hφ.antitone.measurable.aemeasurable]
  have hpre : φ ⁻¹' Set.Iic (φ x) = Set.Ici x := by
    ext t
    simp [hφ.le_iff_ge]
  rw [hpre]
  refine (measureReal_eq_measureReal_of_null_sdiff Set.Ioi_subset_Ici_self ?_).symm
  have hsdiff : Set.Ici x \ Set.Ioi x = {x} := by
    ext t
    simp [le_antisymm_iff]
  rw [hsdiff, measureReal_def, measure_singleton, ENNReal.toReal_zero]

private lemma measureReal_Ici_prod_Iic_eq_Ioi (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] (x y : ℝ) :
    π.real (Set.Ici x ×ˢ Set.Iic y) = π.real (Set.Ioi x ×ˢ Set.Iic y) := by
  refine (measureReal_eq_measureReal_of_null_sdiff
    (Set.prod_mono Set.Ioi_subset_Ici_self Subset.rfl) ?_).symm
  rw [measureReal_eq_zero_iff]
  have hsub : (Set.Ici x ×ˢ Set.Iic y) \ (Set.Ioi x ×ˢ Set.Iic y) ⊆ {x} ×ˢ Set.univ := by
    rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hnot⟩
    simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_Iic, not_and_or, not_lt] at hnot
    rcases hnot with hax | hby
    · exact ⟨le_antisymm hax ha, trivial⟩
    · exact False.elim (hby hb)
  have hnull : π ({x} ×ˢ Set.univ) = 0 := by
    rw [Set.prod_univ, ← Measure.fst_apply (measurableSet_singleton x)]
    exact measure_singleton x
  exact measure_mono_null hsub hnull

private lemma measureReal_Iic_prod_Iic_add_Ioi (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (x y : ℝ) :
    π.real (Set.Iic x ×ˢ Set.Iic y) + π.real (Set.Ioi x ×ˢ Set.Iic y) = cdf π.snd y := by
  have hs : Set.Iic x ×ˢ Set.Iic y ∪ Set.Ioi x ×ˢ Set.Iic y = Set.univ ×ˢ Set.Iic y := by
    ext ⟨a, b⟩
    simp only [Set.mem_union, Set.mem_prod, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim And.right And.right,
      fun hb ↦ (le_or_gt a x).imp (fun ha ↦ ⟨ha, hb⟩) (fun ha ↦ ⟨ha, hb⟩)⟩
  have hdisj : Disjoint (Set.Iic x ×ˢ Set.Iic y) (Set.Ioi x ×ˢ Set.Iic y) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.1
  rw [← measureReal_union hdisj (measurableSet_Ioi.prod measurableSet_Iic), hs, cdf_eq_real,
    Measure.snd, map_measureReal_apply measurable_snd measurableSet_Iic, Set.univ_prod]

private lemma measureReal_Iic_prod_Ici_eq_Ioi (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.snd] (x y : ℝ) :
    π.real (Set.Iic x ×ˢ Set.Ici y) = π.real (Set.Iic x ×ˢ Set.Ioi y) := by
  refine (measureReal_eq_measureReal_of_null_sdiff
    (Set.prod_mono Subset.rfl Set.Ioi_subset_Ici_self) ?_).symm
  rw [measureReal_eq_zero_iff]
  have hsub : (Set.Iic x ×ˢ Set.Ici y) \ (Set.Iic x ×ˢ Set.Ioi y) ⊆ Set.univ ×ˢ {y} := by
    rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hnot⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_Ioi, not_and_or, not_lt] at hnot
    rcases hnot with hax | hby
    · exact False.elim (hax ha)
    · exact ⟨trivial, le_antisymm hby hb⟩
  have hnull : π (Set.univ ×ˢ {y}) = 0 := by
    rw [Set.univ_prod, ← Measure.snd_apply (measurableSet_singleton y)]
    exact measure_singleton y
  exact measure_mono_null hsub hnull

private lemma measureReal_Iic_prod_Iic_add_Iic_Ioi (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (x y : ℝ) :
    π.real (Set.Iic x ×ˢ Set.Iic y) + π.real (Set.Iic x ×ˢ Set.Ioi y) = cdf π.fst x := by
  have hs : Set.Iic x ×ˢ Set.Iic y ∪ Set.Iic x ×ˢ Set.Ioi y = Set.Iic x ×ˢ Set.univ := by
    ext ⟨a, b⟩
    simp only [Set.mem_union, Set.mem_prod, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, and_true]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun ha ↦ (le_or_gt b y).imp (fun hb ↦ ⟨ha, hb⟩) (fun hb ↦ ⟨ha, hb⟩)⟩
  have hdisj : Disjoint (Set.Iic x ×ˢ Set.Iic y) (Set.Iic x ×ˢ Set.Ioi y) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.not_ge h1.2
  rw [← measureReal_union hdisj (measurableSet_Iic.prod measurableSet_Ioi), hs, cdf_eq_real,
    Measure.fst, map_measureReal_apply measurable_fst measurableSet_Iic, Set.prod_univ]

/-- **Mixed first-coordinate reflection duality for Sklar's copula**: pushing a bivariate
probability measure `π` with atomless marginals forward along `Prod.map φ ψ` where `φ` is strictly
antitone and `ψ` is strictly monotone turns `sklarCopula` into `(sklarCopula π).flipLeft`. -/
theorem sklarCopula_map_prodMap_of_strictAnti_fst (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {φ ψ : ℝ → ℝ}
    (hφ : StrictAnti φ) (hψ : StrictMono ψ) :
    @sklarCopula (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.antitone.measurable hφ.injective
        hψ.monotone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.antitone.measurable hψ.monotone.measurable
        hψ.injective) = (sklarCopula π).flipLeft := by
  have hφm : Measurable φ := hφ.antitone.measurable
  have hψm : Measurable ψ := hψ.monotone.measurable
  let _ : NullSingletonClass (π.map (Prod.map φ ψ)).fst :=
    nullSingletonClass_fst_map_prodMap π hφm hφ.injective hψm
  let _ : NullSingletonClass (π.map (Prod.map φ ψ)).snd :=
    nullSingletonClass_snd_map_prodMap π hφm hψm hψ.injective
  -- Step 1: By involutivity of `flipLeft` and Sklar uniqueness, match `jointCdf π` pointwise.
  suffices h : (@sklarCopula (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφm hφ.injective hψm)
      (nullSingletonClass_snd_map_prodMap π hφm hψm hψ.injective)).flipLeft =
      sklarCopula π by
    rw [← h, Copula.flipLeft_flipLeft]
  refine eq_sklarCopula_of_jointCdf_eq π fun x y ↦ ?_
  -- Step 2: Evaluate the pushed-forward Sklar representation at `(φ x, ψ y)`.
  rw [Copula.flipLeft_apply, coe_cdfUnit]
  have hrep := jointCdf_eq_sklarCopula (π.map (Prod.map φ ψ)) (φ x) (ψ y)
  rw [fst_map_prodMap_refl π hφm hψm, snd_map_prodMap_refl π hφm hψm,
    cdfUnit_map_strictAnti_refl π.fst hφ x, cdfUnit_map_strictMono_refl π.snd hψ y,
    survivalUnit_eq_symm_cdfUnit π.fst x] at hrep
  -- Step 3: Pull back `(-∞, φ x] × (-∞, ψ y]` and discard the null `{x} × (-∞, y]` edge.
  rw [← hrep, jointCdf_def, jointCdf_def,
    map_measureReal_apply (hφm.prodMap hψm) (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : Prod.map φ ψ ⁻¹' (Set.Iic (φ x) ×ˢ Set.Iic (ψ y)) = Set.Ici x ×ˢ Set.Iic y := by
    ext ⟨a, b⟩
    simp [hφ.le_iff_ge, hψ.le_iff_le]
  rw [hpre, measureReal_Ici_prod_Iic_eq_Ioi π x y]
  linarith [measureReal_Iic_prod_Iic_add_Ioi π x y]

/-- **Mixed second-coordinate reflection duality for Sklar's copula**: pushing a bivariate
probability measure `π` with atomless marginals forward along `Prod.map φ ψ` where `φ` is strictly
monotone and `ψ` is strictly antitone turns `sklarCopula` into `(sklarCopula π).flipRight`. -/
theorem sklarCopula_map_prodMap_of_strictMono_fst_strictAnti_snd (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd] {φ ψ : ℝ → ℝ}
    (hφ : StrictMono φ) (hψ : StrictAnti ψ) :
    @sklarCopula (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.monotone.measurable hφ.injective
        hψ.antitone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.monotone.measurable hψ.antitone.measurable
        hψ.injective) = (sklarCopula π).flipRight := by
  have hφm : Measurable φ := hφ.monotone.measurable
  have hψm : Measurable ψ := hψ.antitone.measurable
  let _ : NullSingletonClass (π.map (Prod.map φ ψ)).fst :=
    nullSingletonClass_fst_map_prodMap π hφm hφ.injective hψm
  let _ : NullSingletonClass (π.map (Prod.map φ ψ)).snd :=
    nullSingletonClass_snd_map_prodMap π hφm hψm hψ.injective
  -- Step 1: By involutivity of `flipRight` and Sklar uniqueness, match `jointCdf π` pointwise.
  suffices h : (@sklarCopula (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφm hφ.injective hψm)
      (nullSingletonClass_snd_map_prodMap π hφm hψm hψ.injective)).flipRight =
      sklarCopula π by
    rw [← h, Copula.flipRight_flipRight]
  refine eq_sklarCopula_of_jointCdf_eq π fun x y ↦ ?_
  -- Step 2: Evaluate the pushed-forward Sklar representation at `(φ x, ψ y)`.
  rw [Copula.flipRight_apply, coe_cdfUnit]
  have hrep := jointCdf_eq_sklarCopula (π.map (Prod.map φ ψ)) (φ x) (ψ y)
  rw [fst_map_prodMap_refl π hφm hψm, snd_map_prodMap_refl π hφm hψm,
    cdfUnit_map_strictMono_refl π.fst hφ x, cdfUnit_map_strictAnti_refl π.snd hψ y,
    survivalUnit_eq_symm_cdfUnit π.snd y] at hrep
  -- Step 3: Pull back `(-∞, φ x] × (-∞, ψ y]` and discard the null `(-∞, x] × {y}` edge.
  rw [← hrep, jointCdf_def, jointCdf_def,
    map_measureReal_apply (hφm.prodMap hψm) (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : Prod.map φ ψ ⁻¹' (Set.Iic (φ x) ×ˢ Set.Iic (ψ y)) = Set.Iic x ×ˢ Set.Ici y := by
    ext ⟨a, b⟩
    simp [hφ.le_iff_le, hψ.le_iff_ge]
  rw [hpre, measureReal_Iic_prod_Ici_eq_Ioi π x y]
  linarith [measureReal_Iic_prod_Iic_add_Iic_Ioi π x y]

end ProbabilityTheory
