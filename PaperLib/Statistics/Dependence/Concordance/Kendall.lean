module

public import PaperLib.Statistics.Dependence.Copula.Basic
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import PaperLib.Statistics.Dependence.Copula.SurvivalSklar
public import Mathlib.Basic.Real.Sign

/-!
# Kendall's Tau, Strict Monotone Invariance, Extremal Couplings, and U-Statistics

This module develops Kendall's rank correlation and its finite-sample U-statistic on planar
probability laws and real random variables:

1. **Concordance Kernel and Population Kendall's Tau**: Pairwise sign kernel
   `ProbabilityTheory.concordanceKernel`, population `ProbabilityTheory.kendallTau` and
   `ProbabilityTheory.kendallTauFun`, finite-sample U-statistic `ProbabilityTheory.kendallUStat`,
   and the exact integral representation `ProbabilityTheory.kendallTau_eq_integral`.
2. **Invariance, Independence, and Extremal Attainment**: Swap symmetry, strict monotone and
   strict antitone coordinate transformations, unconditional vanishing on product measures (atoms
   permitted), `±1` attainment on diagonal, quantile, and antithetic couplings under atom-free
   marginals, and Dirac tie witnesses.
3. **Sklar Copula Determination and U-Statistic Unbiasedness**: Invariance of `kendallTau` under
   equal Sklar copulas for atom-free marginals (`ProbabilityTheory.eq_kendallTau_of_sklarCopula_eq`)
   and exact unbiasedness of `ProbabilityTheory.kendallUStat` for `n ≥ 2`
   (`ProbabilityTheory.integral_kendallUStat`).

## Main declarations

* `ProbabilityTheory.concordanceKernel`, `ProbabilityTheory.kendallTau`,
  `ProbabilityTheory.kendallTauFun`, `ProbabilityTheory.kendallUStat`: pairwise concordance kernel,
  population Kendall's tau, and finite-sample Kendall U-statistic.
* `ProbabilityTheory.integrable_concordanceKernel`, `ProbabilityTheory.kendallTau_eq_integral`,
  `ProbabilityTheory.abs_kendallTau_le_one`, `ProbabilityTheory.kendallTau_mem_Icc`: integrability,
  integral formula, and unit-interval bounds.
* `ProbabilityTheory.kendallTau_map_swap`,
  `ProbabilityTheory.kendallTau_map_prodMap_of_strictMono`,
  `ProbabilityTheory.kendallTau_map_prodMap_of_strictAnti`,
  `ProbabilityTheory.kendallTau_map_prodMap_of_strictMono_strictAnti`,
  `ProbabilityTheory.kendallTau_map_prodMap_of_strictAnti_strictMono`: swap and strict monotone /
  antitone transformation laws.
* `ProbabilityTheory.kendallTau_prod`, `ProbabilityTheory.IndepFun.kendallTauFun_eq_zero`,
  `ProbabilityTheory.kendallTau_map_diag`, `ProbabilityTheory.kendallTau_quantileCoupling`,
  `ProbabilityTheory.kendallTau_antitheticCoupling`, `ProbabilityTheory.kendallTau_dirac`,
  `ProbabilityTheory.kendallTau_map_diag_dirac`: independence vanishing, extremal attainment, and
  atomic tie witnesses.
* `ProbabilityTheory.eq_kendallTau_of_sklarCopula_eq`,
  `ProbabilityTheory.integrable_kendallUStat`, `ProbabilityTheory.integral_kendallUStat`: Sklar
  copula determination and U-statistic unbiasedness.

## References

* Francesca Arrigo, Desmond J. Higham, Vanni Noferini, *A Theory for Backtrack-Downweighted
  Walks*, arXiv:2012.02999 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Pairwise Concordance Kernel and Population Kendall's Tau -/

private lemma monotone_sign : Monotone Real.sign := fun a b hab ↦ by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    first | linarith | simp [Real.sign_of_neg, Real.sign_of_pos, *]

private lemma ae_prod_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P : α → Prop} (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ p : α × α ∂(μ.prod μ), P p.1 ∧ P p.2 :=
  (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hP).and
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hP)

/-- The **pairwise concordance kernel** `K(z₁, z₂) = sgn((x₁ - x₂)(y₁ - y₂))` on `(ℝ × ℝ)²`. -/
def concordanceKernel (z₁ z₂ : ℝ × ℝ) : ℝ := Real.sign ((z₁.1 - z₂.1) * (z₁.2 - z₂.2))

/-- Definitional unfolding of `ProbabilityTheory.concordanceKernel`. -/
theorem concordanceKernel_def (z₁ z₂ : ℝ × ℝ) :
    concordanceKernel z₁ z₂ = Real.sign ((z₁.1 - z₂.1) * (z₁.2 - z₂.2)) := (rfl)

/-- Multiplicative factorization of `concordanceKernel` into coordinatewise signs. -/
theorem concordanceKernel_eq_mul_sign (z₁ z₂ : ℝ × ℝ) :
    concordanceKernel z₁ z₂ = Real.sign (z₁.1 - z₂.1) * Real.sign (z₁.2 - z₂.2) := by
  rw [concordanceKernel_def]
  rcases lt_trichotomy (z₁.1 - z₂.1) 0 with ha | ha | ha <;>
    rcases lt_trichotomy (z₁.2 - z₂.2) 0 with hb | hb | hb
  · simp [Real.sign_of_neg ha, Real.sign_of_neg hb, Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
  · simp [hb]
  · simp [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
  · simp [ha]
  · simp [ha]
  · simp [ha]
  · simp [Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
  · simp [hb]
  · simp [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]

/-- Symmetry `concordanceKernel z₁ z₂ = concordanceKernel z₂ z₁`. -/
theorem concordanceKernel_comm (z₁ z₂ : ℝ × ℝ) :
    concordanceKernel z₁ z₂ = concordanceKernel z₂ z₁ := by
  rw [concordanceKernel_def, concordanceKernel_def]; congr 1; ring

/-- The concordance kernel vanishes on equal pairs `(z, z)`. -/
@[simp, grind =] theorem concordanceKernel_self (z : ℝ × ℝ) : concordanceKernel z z = 0 := by
  simp [concordanceKernel_def]

/-- Swapping coordinates in both arguments leaves `concordanceKernel` unchanged. -/
@[simp] theorem concordanceKernel_swap (z₁ z₂ : ℝ × ℝ) :
    concordanceKernel z₁.swap z₂.swap = concordanceKernel z₁ z₂ := by
  rw [concordanceKernel_def, concordanceKernel_def, Prod.fst_swap, Prod.snd_swap,
    Prod.fst_swap, Prod.snd_swap, mul_comm]

/-- Pointwise bound `|concordanceKernel z₁ z₂| ≤ 1`. -/
theorem abs_concordanceKernel_le_one (z₁ z₂ : ℝ × ℝ) : |concordanceKernel z₁ z₂| ≤ 1 := by
  rw [concordanceKernel_def]
  rcases Real.sign_apply_eq ((z₁.1 - z₂.1) * (z₁.2 - z₂.2)) with h | h | h <;> simp [h]

/-- Joint Borel measurability of `concordanceKernel` on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
@[fun_prop] theorem measurable_concordanceKernel :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ concordanceKernel p.1 p.2 :=
  monotone_sign.measurable.comp
    (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).mul
      ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))

/-- **Population Kendall's tau** of a planar measure `π` on `ℝ × ℝ`, defined via `π.prod π` as
concordance probability minus discordance probability. -/
def kendallTau (π : Measure (ℝ × ℝ)) : ℝ :=
  (π.prod π).real {p : (ℝ × ℝ) × (ℝ × ℝ) | 0 < (p.1.1 - p.2.1) * (p.1.2 - p.2.2)} -
    (π.prod π).real {p : (ℝ × ℝ) × (ℝ × ℝ) | (p.1.1 - p.2.1) * (p.1.2 - p.2.2) < 0}

/-- Definitional unfolding of `ProbabilityTheory.kendallTau`. -/
theorem kendallTau_def (π : Measure (ℝ × ℝ)) :
    kendallTau π =
      (π.prod π).real {p : (ℝ × ℝ) × (ℝ × ℝ) | 0 < (p.1.1 - p.2.1) * (p.1.2 - p.2.2)} -
        (π.prod π).real {p : (ℝ × ℝ) × (ℝ × ℝ) | (p.1.1 - p.2.1) * (p.1.2 - p.2.2) < 0} := (rfl)

/-- **Population Kendall's tau** of random variables `X` and `Y` under `μ`. -/
def kendallTauFun {Ω : Type*} {mΩ : MeasurableSpace Ω} (X Y : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  kendallTau (μ.map fun ω ↦ (X ω, Y ω))

/-- Definitional unfolding of `ProbabilityTheory.kendallTauFun`. -/
theorem kendallTauFun_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (X Y : Ω → ℝ) (μ : Measure Ω) :
    kendallTauFun X Y μ = kendallTau (μ.map fun ω ↦ (X ω, Y ω)) := (rfl)

/-- **Finite-sample Kendall second-order U-statistic** on `z : Fin n → ℝ × ℝ`. -/
def kendallUStat {n : ℕ} (z : Fin n → ℝ × ℝ) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
      concordanceKernel (z p.1) (z p.2)

/-- Definitional unfolding of `ProbabilityTheory.kendallUStat`. -/
theorem kendallUStat_def {n : ℕ} (z : Fin n → ℝ × ℝ) :
    kendallUStat z =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          concordanceKernel (z p.1) (z p.2) := (rfl)

/-! ### 2. Integral Representation, Monotone Invariance, and Extremal Couplings -/

/-- `concordanceKernel` is integrable under `π.prod π` for any finite planar measure `π`. -/
theorem integrable_concordanceKernel (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] :
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ concordanceKernel p.1 p.2) (π.prod π) :=
  Integrable.of_bound measurable_concordanceKernel.aestronglyMeasurable 1
    (.of_forall fun p ↦ (Real.norm_eq_abs _).trans_le (abs_concordanceKernel_le_one p.1 p.2))

/-- **Integral representation of Kendall's tau** under any finite planar measure `π`. -/
theorem kendallTau_eq_integral (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] :
    kendallTau π = ∫ p, concordanceKernel p.1 p.2 ∂(π.prod π) := by
  let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ (p.1.1 - p.2.1) * (p.1.2 - p.2.2)
  have hg : Measurable g :=
    (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).mul
      ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))
  let Cpos : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | 0 < g p}
  let Cneg : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | g p < 0}
  have hpos : MeasurableSet Cpos := measurableSet_lt measurable_const hg
  have hneg : MeasurableSet Cneg := measurableSet_lt hg measurable_const
  have hpt : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ concordanceKernel p.1 p.2) =
      fun p ↦ Cpos.indicator (fun _ ↦ (1 : ℝ)) p - Cneg.indicator (fun _ ↦ (1 : ℝ)) p := by
    ext p; rw [concordanceKernel_def]
    change Real.sign (g p) = Cpos.indicator (fun _ ↦ 1) p - Cneg.indicator (fun _ ↦ 1) p
    rcases lt_trichotomy (g p) 0 with hlt | heq | hgt
    · simp [Cpos, Cneg, Real.sign_of_neg hlt, hlt, hlt.not_gt]
    · simp [Cpos, Cneg, heq]
    · simp [Cpos, Cneg, Real.sign_of_pos hgt, hgt, hgt.not_gt]
  rw [hpt, integral_sub ((integrable_const (1 : ℝ)).indicator hpos)
    ((integrable_const (1 : ℝ)).indicator hneg)]
  change kendallTau π = (∫ p, Cpos.indicator 1 p ∂(π.prod π)) - ∫ p, Cneg.indicator 1 p ∂(π.prod π)
  rw [integral_indicator_one hpos, integral_indicator_one hneg, kendallTau_def]

/-- `|kendallTau π| ≤ 1` for every probability measure `π` on `ℝ × ℝ`. -/
theorem abs_kendallTau_le_one (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] :
    |kendallTau π| ≤ 1 := by
  rw [kendallTau_eq_integral]
  calc |∫ p, concordanceKernel p.1 p.2 ∂(π.prod π)|
      ≤ ∫ p, ‖concordanceKernel p.1 p.2‖ ∂(π.prod π) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ concordanceKernel p.1 p.2)
    _ ≤ ∫ _ : (ℝ × ℝ) × (ℝ × ℝ), (1 : ℝ) ∂(π.prod π) :=
        integral_mono (integrable_concordanceKernel π).norm (integrable_const 1) fun p ↦
          (Real.norm_eq_abs _).trans_le (abs_concordanceKernel_le_one p.1 p.2)
    _ = 1 := by simp

/-- `kendallTau π ∈ Set.Icc (-1) 1` for every probability measure `π` on `ℝ × ℝ`. -/
theorem kendallTau_mem_Icc (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] :
    kendallTau π ∈ Set.Icc (-1) 1 := abs_le.mp (abs_kendallTau_le_one π)

private lemma kendallTau_map_eq_integral {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {Φ : α → ℝ × ℝ} (hΦ : Measurable Φ) :
    kendallTau (ν.map Φ) = ∫ p, concordanceKernel (Φ p.1) (Φ p.2) ∂(ν.prod ν) := by
  rw [kendallTau_eq_integral, Measure.map_prod_map ν ν hΦ hΦ,
    integral_map (hΦ.prodMap hΦ).aemeasurable measurable_concordanceKernel.aestronglyMeasurable]
  rfl

/-- Coordinate swap symmetry of Kendall's tau. -/
theorem kendallTau_map_swap (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] :
    kendallTau (π.map Prod.swap) = kendallTau π := by
  rw [kendallTau_map_eq_integral π measurable_swap, kendallTau_eq_integral]
  simp only [concordanceKernel_swap]

private lemma sign_sub_comp_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ) (x₁ x₂ : ℝ) :
    Real.sign (φ x₁ - φ x₂) = 1 * Real.sign (x₁ - x₂) := by
  rw [one_mul]
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · rw [Real.sign_of_neg (sub_neg.mpr (hφ hlt)), Real.sign_of_neg (sub_neg.mpr hlt)]
  · simp
  · rw [Real.sign_of_pos (sub_pos.mpr (hφ hgt)), Real.sign_of_pos (sub_pos.mpr hgt)]

private lemma sign_sub_comp_strictAnti {φ : ℝ → ℝ} (hφ : StrictAnti φ) (x₁ x₂ : ℝ) :
    Real.sign (φ x₁ - φ x₂) = (-1) * Real.sign (x₁ - x₂) := by
  rw [neg_one_mul]
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · rw [Real.sign_of_pos (sub_pos.mpr (hφ hlt)), Real.sign_of_neg (sub_neg.mpr hlt), neg_neg]
  · simp
  · rw [Real.sign_of_neg (sub_neg.mpr (hφ hgt)), Real.sign_of_pos (sub_pos.mpr hgt)]

private lemma kendallTau_map_prodMap_aux (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    {φ ψ : ℝ → ℝ} {s₁ s₂ : ℝ} (hφm : Measurable φ) (hψm : Measurable ψ)
    (hφ : ∀ a b, Real.sign (φ a - φ b) = s₁ * Real.sign (a - b))
    (hψ : ∀ a b, Real.sign (ψ a - ψ b) = s₂ * Real.sign (a - b)) :
    kendallTau (π.map (Prod.map φ ψ)) = (s₁ * s₂) * kendallTau π := by
  rw [kendallTau_map_eq_integral π (hφm.prodMap hψm), kendallTau_eq_integral, ← integral_const_mul]
  congr 1; ext p
  rw [concordanceKernel_eq_mul_sign, concordanceKernel_eq_mul_sign, Prod.map_fst, Prod.map_fst,
    Prod.map_snd, Prod.map_snd, hφ, hψ]
  ring

/-- **Strict monotone invariance of Kendall's tau** under two strictly increasing maps. -/
theorem kendallTau_map_prodMap_of_strictMono (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    kendallTau (π.map (Prod.map φ ψ)) = kendallTau π := by
  simpa using kendallTau_map_prodMap_aux π hφ.monotone.measurable hψ.monotone.measurable
    (sign_sub_comp_strictMono hφ) (sign_sub_comp_strictMono hψ)

/-- Invariance of `kendallTau` under two strictly decreasing coordinate maps. -/
theorem kendallTau_map_prodMap_of_strictAnti (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictAnti ψ) :
    kendallTau (π.map (Prod.map φ ψ)) = kendallTau π := by
  simpa using kendallTau_map_prodMap_aux π hφ.antitone.measurable hψ.antitone.measurable
    (sign_sub_comp_strictAnti hφ) (sign_sub_comp_strictAnti hψ)

/-- Negation of `kendallTau` under strictly increasing `φ` and strictly decreasing `ψ`. -/
theorem kendallTau_map_prodMap_of_strictMono_strictAnti (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictAnti ψ) :
    kendallTau (π.map (Prod.map φ ψ)) = -kendallTau π := by
  simpa using kendallTau_map_prodMap_aux π hφ.monotone.measurable hψ.antitone.measurable
    (sign_sub_comp_strictMono hφ) (sign_sub_comp_strictAnti hψ)

/-- Negation of `kendallTau` under strictly decreasing `φ` and strictly increasing `ψ`. -/
theorem kendallTau_map_prodMap_of_strictAnti_strictMono (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictMono ψ) :
    kendallTau (π.map (Prod.map φ ψ)) = -kendallTau π := by
  simpa using kendallTau_map_prodMap_aux π hφ.antitone.measurable hψ.monotone.measurable
    (sign_sub_comp_strictAnti hφ) (sign_sub_comp_strictMono hψ)

/-- **Unconditional vanishing of Kendall's tau under independence** (atoms permitted). -/
@[simp] theorem kendallTau_prod (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    kendallTau (μ.prod ν) = 0 := by
  rw [kendallTau_eq_integral, integral_prod _ (integrable_concordanceKernel (μ.prod ν))]
  have hinner (z₁ : ℝ × ℝ) : (∫ z₂ : ℝ × ℝ, concordanceKernel z₁ z₂ ∂(μ.prod ν)) =
      (∫ x₂ : ℝ, Real.sign (z₁.1 - x₂) ∂μ) * (∫ y₂ : ℝ, Real.sign (z₁.2 - y₂) ∂ν) := by
    simp_rw [concordanceKernel_eq_mul_sign]
    exact integral_prod_mul (fun x₂ : ℝ ↦ Real.sign (z₁.1 - x₂))
      (fun y₂ : ℝ ↦ Real.sign (z₁.2 - y₂))
  simp_rw [hinner]
  rw [integral_prod_mul (fun x₁ : ℝ ↦ ∫ x₂ : ℝ, Real.sign (x₁ - x₂) ∂μ)
    (fun y₁ : ℝ ↦ ∫ y₂ : ℝ, Real.sign (y₁ - y₂) ∂ν)]
  have hsign_int : Integrable (fun q : ℝ × ℝ ↦ Real.sign (q.1 - q.2)) (μ.prod μ) :=
    Integrable.of_bound
      (monotone_sign.measurable.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable 1
      (.of_forall fun q ↦ (Real.norm_eq_abs _).trans_le <| by
        rcases Real.sign_apply_eq (q.1 - q.2) with h | h | h <;> simp [h])
  have hanti : (∫ x₁ : ℝ, (∫ x₂ : ℝ, Real.sign (x₁ - x₂) ∂μ) ∂μ) = 0 := by
    rw [← integral_prod _ hsign_int]
    have hme : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
      MeasurableEquiv.prodComm.measurableEmbedding
    have hswap : (∫ q : ℝ × ℝ, Real.sign (q.2 - q.1) ∂(μ.prod μ)) =
        ∫ q : ℝ × ℝ, Real.sign (q.1 - q.2) ∂(μ.prod μ) :=
      (hme.integral_map (μ := μ.prod μ) (fun q : ℝ × ℝ ↦ Real.sign (q.1 - q.2))).symm.trans
        (by rw [(Measure.measurePreserving_swap (μ := μ) (ν := μ)).map_eq])
    have hneg : (∫ q : ℝ × ℝ, Real.sign (q.2 - q.1) ∂(μ.prod μ)) =
        -∫ q : ℝ × ℝ, Real.sign (q.1 - q.2) ∂(μ.prod μ) := by
      rw [← integral_neg]; congr 1; ext q
      rw [show q.2 - q.1 = -(q.1 - q.2) by ring, Real.sign_neg]
    linarith
  rw [hanti, zero_mul]

/-- Independent almost-everywhere measurable real random variables have zero `kendallTauFun`. -/
theorem IndepFun.kendallTauFun_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[μ] Y)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    kendallTauFun X Y μ = 0 := by
  rw [kendallTauFun_def, hXY.map_prod_eq_prod_map_map hX hY, kendallTau_prod]

private lemma ae_ne_prod_of_noAtoms (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ] :
    ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ≠ p.2 := by
  rw [ae_iff]; simp only [not_not]
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have hslice (x : ℝ) : μ (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := by
    rw [show Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} by ext y; simp [eq_comm],
      measure_singleton]
  simp_rw [hslice]; simp

/-- **Comonotonic diagonal attainment**: for atom-free `μ`, pushing along `x ↦ (x, x)` yields
`kendallTau = 1`. -/
theorem kendallTau_map_diag (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    kendallTau (μ.map fun x : ℝ ↦ (x, x)) = 1 := by
  rw [kendallTau_map_eq_integral μ (Φ := fun x : ℝ ↦ (x, x)) (measurable_id.prodMk measurable_id)]
  have hae : (fun p : ℝ × ℝ ↦ concordanceKernel (p.1, p.1) (p.2, p.2)) =ᵐ[μ.prod μ]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_ne_prod_of_noAtoms μ] with p hp
    exact Real.sign_of_pos (mul_self_pos.mpr (sub_ne_zero.mpr hp))
  rw [integral_congr_ae hae]; simp

private lemma kendallTau_map_volume_Ioo {Φ : ℝ → ℝ × ℝ} (hΦ : Measurable Φ) {c : ℝ}
    (hc : ∀ ⦃s t⦄, s ∈ Set.Ioo (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 → s < t →
      concordanceKernel (Φ s) (Φ t) = c) :
    kendallTau ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map Φ) = c := by
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : IsProbabilityMeasure U := ⟨by simp [U]⟩
  rw [kendallTau_map_eq_integral U hΦ]
  have hae : (fun p : ℝ × ℝ ↦ concordanceKernel (Φ p.1) (Φ p.2)) =ᵐ[U.prod U] fun _ ↦ c := by
    filter_upwards [ae_prod_of_ae (ae_restrict_mem measurableSet_Ioo), ae_ne_prod_of_noAtoms U]
      with p ⟨hp1, hp2⟩ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hc hp1 hp2 hlt
    · rw [concordanceKernel_comm]; exact hc hp2 hp1 hgt
  rw [integral_congr_ae hae]; simp

/-- **Comonotonic quantile-coupling attainment** under atom-free marginals. -/
@[simp] theorem kendallTau_quantileCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] :
    kendallTau (μ.quantileCoupling ν) = 1 := by
  rw [Measure.quantileCoupling_def]
  exact kendallTau_map_volume_Ioo (by fun_prop) fun s t hs ht hst ↦
    (concordanceKernel_def _ _).trans <| Real.sign_of_pos <| mul_pos_of_neg_of_neg
      (sub_neg.mpr (μ.strictMonoOn_quantile_of_noAtoms hs ht hst))
      (sub_neg.mpr (ν.strictMonoOn_quantile_of_noAtoms hs ht hst))

/-- **Countermonotonic antithetic-coupling attainment** under atom-free marginals. -/
@[simp] theorem kendallTau_antitheticCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] :
    kendallTau (μ.antitheticCoupling ν) = -1 := by
  rw [Measure.antitheticCoupling_def]
  exact kendallTau_map_volume_Ioo (by fun_prop) fun s t hs ht hst ↦
    (concordanceKernel_def _ _).trans <| Real.sign_of_neg <| mul_neg_of_neg_of_pos
      (sub_neg.mpr (μ.strictMonoOn_quantile_of_noAtoms hs ht hst))
      (sub_pos.mpr (ν.strictMonoOn_quantile_of_noAtoms ⟨by linarith [ht.2], by linarith [ht.1]⟩
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)))

/-- Atomic tie witness: `kendallTau (Measure.dirac z) = 0`. -/
@[simp] theorem kendallTau_dirac (z : ℝ × ℝ) : kendallTau (Measure.dirac z) = 0 := by
  rw [kendallTau_eq_integral, Measure.dirac_prod_dirac, integral_dirac, concordanceKernel_self]

/-- Atomic diagonal tie witness: without atom-freeness, pushing
`Measure.dirac x` along the diagonal yields `kendallTau = 0 ≠ 1`. -/
theorem kendallTau_map_diag_dirac (x : ℝ) :
    kendallTau ((Measure.dirac x).map fun t : ℝ ↦ (t, t)) = 0 := by
  rw [Measure.map_dirac' (f := fun t : ℝ ↦ (t, t)) (measurable_id.prodMk measurable_id),
    kendallTau_dirac]

/-! ### 3. Sklar Copula Determination and U-Statistic Unbiasedness -/

private lemma kendallTau_map_cdf_marginals (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] :
    kendallTau (π.map (Prod.map (cdf π.fst) (cdf π.snd))) = kendallTau π := by
  have hG : Measurable (Prod.map (cdf π.fst) (cdf π.snd)) :=
    (monotone_cdf π.fst).measurable.prodMap (monotone_cdf π.snd).measurable
  rw [kendallTau_map_eq_integral π hG, kendallTau_eq_integral]
  have hA1 : ∀ᵐ z : ℝ × ℝ ∂π, π.fst.quantile (cdf π.fst z.1) = z.1 :=
    (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun
      ((Measure.measurable_quantile π.fst).comp (monotone_cdf π.fst).measurable)
      measurable_id)).mp π.fst.quantile_cdf_ae
  have hA2 : ∀ᵐ z : ℝ × ℝ ∂π, π.snd.quantile (cdf π.snd z.2) = z.2 :=
    (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun
      ((Measure.measurable_quantile π.snd).comp (monotone_cdf π.snd).measurable)
      measurable_id)).mp π.snd.quantile_cdf_ae
  have hsign (ν : Measure ℝ) (a b : ℝ) (ha : ν.quantile (cdf ν a) = a)
      (hb : ν.quantile (cdf ν b) = b) : Real.sign (cdf ν a - cdf ν b) = Real.sign (a - b) := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hne : cdf ν a ≠ cdf ν b := fun e ↦
        hlt.ne (ha.symm.trans ((congrArg ν.quantile e).trans hb))
      rw [Real.sign_of_neg (sub_neg.mpr ((monotone_cdf ν hlt.le).lt_of_ne hne)),
        Real.sign_of_neg (sub_neg.mpr hlt)]
    · simp
    · have hne : cdf ν b ≠ cdf ν a := fun e ↦
        hgt.ne (hb.symm.trans ((congrArg ν.quantile e).trans ha))
      rw [Real.sign_of_pos (sub_pos.mpr ((monotone_cdf ν hgt.le).lt_of_ne hne)),
        Real.sign_of_pos (sub_pos.mpr hgt)]
  refine integral_congr_ae ?_
  filter_upwards [ae_prod_of_ae (hA1.and hA2)] with p ⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩
  rw [concordanceKernel_eq_mul_sign, concordanceKernel_eq_mul_sign, Prod.map_fst, Prod.map_fst,
    Prod.map_snd, Prod.map_snd, hsign π.fst p.1.1 p.2.1 h11 h21, hsign π.snd p.1.2 p.2.2 h12 h22]

private lemma jointCdf_map_cdf_marginals (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (x y : ℝ) :
    jointCdf (π.map (Prod.map (cdf π.fst) (cdf π.snd))) x y = (sklarCopula π).cdf x y := by
  rw [jointCdf_def, map_measureReal_apply
    ((monotone_cdf π.fst).measurable.prodMap (monotone_cdf π.snd).measurable)
    (measurableSet_Iic.prod measurableSet_Iic)]
  by_cases hx0 : x < 0
  · have hemp : Prod.map (cdf π.fst) (cdf π.snd) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) = ∅ :=
      Set.eq_empty_of_forall_notMem fun (z : ℝ × ℝ) hz ↦
        (cdf_nonneg π.fst z.1).not_gt ((Set.mem_Iic.mp hz.1).trans_lt hx0)
    rw [hemp, measureReal_empty, (sklarCopula π).cdf_of_nonpos_left hx0.le y]
  by_cases hy0 : y < 0
  · have hemp : Prod.map (cdf π.fst) (cdf π.snd) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) = ∅ :=
      Set.eq_empty_of_forall_notMem fun (z : ℝ × ℝ) hz ↦
        (cdf_nonneg π.snd z.2).not_gt ((Set.mem_Iic.mp hz.2).trans_lt hy0)
    rw [hemp, measureReal_empty, (sklarCopula π).cdf_of_nonpos_right x hy0.le]
  push Not at hx0 hy0
  have hclamp {c r : ℝ} (hr : 0 ≤ r) (hc : c ≤ 1) :
      c ≤ r ↔ c ≤ (Set.projIcc 0 1 zero_le_one r : ℝ) := by
    rcases le_or_gt r 1 with hr1 | hr1
    · rw [Set.projIcc_of_mem zero_le_one ⟨hr, hr1⟩]
    · rw [Set.projIcc_of_right_le zero_le_one hr1.le]
      exact ⟨fun _ ↦ hc, fun _ ↦ hc.trans hr1.le⟩
  have hset : Prod.map (cdf π.fst) (cdf π.snd) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) =
      {z : ℝ × ℝ | cdf π.fst z.1 ≤ Set.projIcc 0 1 zero_le_one x ∧
        cdf π.snd z.2 ≤ Set.projIcc 0 1 zero_le_one y} := by
    ext z
    simp only [mem_preimage, mem_prod, mem_Iic, Prod.map_fst, Prod.map_snd, Set.mem_ofPred_eq]
    rw [hclamp hx0 (cdf_le_one π.fst z.1), hclamp hy0 (cdf_le_one π.snd z.2)]
  rw [hset, Copula.cdf_def, ← sklarCopula_apply]

/-- **Sklar copula determination of Kendall's tau**: planar probability
measures with atom-free marginals and equal Sklar copulas have equal `kendallTau`. -/
theorem eq_kendallTau_of_sklarCopula_eq {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    [NullSingletonClass π₁.fst] [NullSingletonClass π₁.snd]
    [NullSingletonClass π₂.fst] [NullSingletonClass π₂.snd]
    (hcop : sklarCopula π₁ = sklarCopula π₂) :
    kendallTau π₁ = kendallTau π₂ := by
  have hlaw : π₁.map (Prod.map (cdf π₁.fst) (cdf π₁.snd)) =
      π₂.map (Prod.map (cdf π₂.fst) (cdf π₂.snd)) :=
    eq_of_jointCdf_eq fun x y ↦ by
      rw [jointCdf_map_cdf_marginals, jointCdf_map_cdf_marginals, hcop]
  rw [← kendallTau_map_cdf_marginals π₁, ← kendallTau_map_cdf_marginals π₂, hlaw]

private lemma measurePreserving_eval_pair {n : ℕ} (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (fun z : Fin n → ℝ × ℝ ↦ (z i, z j))
      (Measure.pi fun _ : Fin n ↦ π) (π.prod π) where
  measurable := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  map_eq := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    let f : Fin n → Set (ℝ × ℝ) := fun k ↦ if k = i then s else if k = j then t else Set.univ
    have hpre : (fun z : Fin n → ℝ × ℝ ↦ (z i, z j)) ⁻¹' (s ×ˢ t) = Set.univ.pi f := by
      ext z; simp only [mem_preimage, mem_prod, Set.mem_univ_pi, f]
      refine ⟨fun ⟨hzi, hzj⟩ k ↦ ?_, fun hk ↦ ⟨by simpa using hk i, by simpa [hij.symm] using hk j⟩⟩
      by_cases hki : k = i
      · subst hki; simp [hzi]
      · by_cases hkj : k = j
        · subst hkj; simp [hki, hzj]
        · simp [hki, hkj]
    rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hs.prod ht),
      hpre, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ π (f k)) (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ π (f k)) hj_mem]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, π (f k) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        simp [f, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
    simp [f, hij.symm, hrest]

/-- `kendallUStat` is integrable under `Measure.pi (fun _ : Fin n ↦ π)` for every `n` and
finite `π`. -/
theorem integrable_kendallUStat (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] (n : ℕ) :
    Integrable (kendallUStat (n := n)) (Measure.pi fun _ : Fin n ↦ π) := by
  rw [funext kendallUStat_def]
  refine Integrable.const_mul (integrable_finsetSum _ fun p _ ↦ ?_) _
  have hm : Measurable fun z : Fin n → ℝ × ℝ ↦ concordanceKernel (z p.1) (z p.2) := by fun_prop
  exact Integrable.of_bound hm.aestronglyMeasurable 1
    (.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (abs_concordanceKernel_le_one _ _))

/-- **U-statistic unbiasedness of Kendall's tau**: for every probability measure `π` on `ℝ × ℝ`
and every `n ≥ 2`, `∫ z, kendallUStat z ∂(Measure.pi fun _ ↦ π) = kendallTau π`. -/
theorem integral_kendallUStat (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] {n : ℕ}
    (hn : 2 ≤ n) :
    (∫ z : Fin n → ℝ × ℝ, kendallUStat z ∂(Measure.pi fun _ : Fin n ↦ π)) = kendallTau π := by
  let P : Measure (Fin n → ℝ × ℝ) := Measure.pi fun _ : Fin n ↦ π
  let D : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
  have hterm_int (p : Fin n × Fin n) :
      Integrable (fun z : Fin n → ℝ × ℝ ↦ concordanceKernel (z p.1) (z p.2)) P := by
    have hm : Measurable fun z : Fin n → ℝ × ℝ ↦ concordanceKernel (z p.1) (z p.2) := by fun_prop
    exact Integrable.of_bound hm.aestronglyMeasurable 1
      (.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (abs_concordanceKernel_le_one _ _))
  have hterm_eval {p : Fin n × Fin n} (hp : p ∈ D) :
      (∫ z : Fin n → ℝ × ℝ, concordanceKernel (z p.1) (z p.2) ∂P) = kendallTau π := by
    have hmp := measurePreserving_eval_pair π (Finset.mem_filter.mp hp).2
    rw [kendallTau_eq_integral, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable measurable_concordanceKernel.aestronglyMeasurable]
  have hcard_diag : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n := by
    have heq : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) =
        Finset.univ.image (fun i : Fin n ↦ (i, i)) := by ext ⟨i, j⟩; simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]
  have hcard_D : (D.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n))) (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
    simp only [not_ne_iff, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
    rw [hcard_diag] at htot
    have hcast : (D.card : ℝ) + (n : ℝ) = (n : ℝ) * (n : ℝ) := by exact_mod_cast htot
    linarith
  have hn_pos : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_ne_zero (by linarith) (by linarith)
  simp_rw [kendallUStat_def]
  change (∫ z : Fin n → ℝ × ℝ,
    ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ p ∈ D, concordanceKernel (z p.1) (z p.2) ∂P) = kendallTau π
  rw [integral_const_mul, integral_finsetSum D fun p _ ↦ hterm_int p,
    Finset.sum_congr rfl fun p hp ↦ hterm_eval hp, Finset.sum_const, nsmul_eq_mul, hcard_D,
    inv_mul_cancel_left₀ hn_pos]

end ProbabilityTheory

end

end
