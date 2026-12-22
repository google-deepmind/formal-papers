module

public import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Basic

import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Max
import TauCeti.Probability.Distributions.GeneralizedExtremeValue.PDF
import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Quantile
import TauCeti.Probability.Distributions.Relations

/-!
# Convergence of Types, Max-Stability, and Fisher–Tippett–Gnedenko Classification
Non-degenerate laws, right support endpoints and their left-neighborhood filters, positive affine
type rigidity, Khinchin–Gnedenko convergence of types, Poisson-exponential tail equivalence,
monotone multiplicative-affine rigidity, and the Fisher–Tippett–Gnedenko classification theorem on
`ℝ`.

## Main declarations
* `ProbabilityTheory.IsNonDegenerateLaw`, `ProbabilityTheory.rightEndpoint`,
  `ProbabilityTheory.rightEndpointLeftFilter`, `ProbabilityTheory.SamePosAffineType`,
  `ProbabilityTheory.IsMaxStable`, `ProbabilityTheory.InMaxDomainOfAttractionAlong`,
  `ProbabilityTheory.InMaxDomainOfAttraction`.
* `ProbabilityTheory.cdf_map_sub_div_of_pos`,
  `ProbabilityTheory.nullSingletonClass_generalizedExtremeValueMeasure`,
  `ProbabilityTheory.continuous_cdf_generalizedExtremeValueMeasure`,
  `ProbabilityTheory.rightEndpoint_eq_coe_of_cdf`,
  `ProbabilityTheory.rightEndpointLeftFilter_of_eq_top`,
  `ProbabilityTheory.rightEndpointLeftFilter_of_eq_coe`,
  `ProbabilityTheory.eventually_cdf_lt_one_rightEndpointLeftFilter`,
  `ProbabilityTheory.eventually_gt_rightEndpointLeftFilter`,
  `ProbabilityTheory.tendsto_rightEndpointLeftFilter_of_tendsto_lt`.
* `ProbabilityTheory.tendsto_quantile_of_tendsto_probabilityMeasure`,
  `ProbabilityTheory.tendsto_map_sub_div_of_tendsto_ratio`,
  `ProbabilityTheory.existsUnique_tendsto_ratio_of_tendsto_map_sub_div`,
  `ProbabilityTheory.InMaxDomainOfAttraction.of_samePosAffineType`,
  `ProbabilityTheory.InMaxDomainOfAttraction.of_samePosAffineType_left`.
* `ProbabilityTheory.tendsto_pow_exp_neg_iff_tendsto_mul_one_sub`,
  `ProbabilityTheory.tendsto_pow_zero_iff_tendsto_mul_one_sub_atTop`,
  `ProbabilityTheory.mul_affine_functional_eq_of_monotoneOn`,
  `ProbabilityTheory.isMaxStable_iff_exists_inMaxDomainOfAttraction`,
  `ProbabilityTheory.isMaxStable_iff_exists_generalizedExtremeValueMeasure`,
  `ProbabilityTheory.eq_of_generalizedExtremeValueMeasure_eq`,
  `ProbabilityTheory.samePosAffineType_generalizedExtremeValueMeasure_iff`,
  `ProbabilityTheory.exists_unique_generalizedExtremeValueMeasure_of_inMaxDomainOfAttraction`.

## References

* Suchandan Kayal, *Failure extropy, dynamic failure extropy and their weighted versions*,
  arXiv:2104.13705 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability

namespace ProbabilityTheory

/-! ### 1. Core Definitions, Non-Degeneracy, Right Endpoints, and Positive Affine Types -/
/-- A Borel probability measure `μ` on `ℝ` distinct from every point mass `Measure.dirac c`. -/
class IsNonDegenerateLaw (μ : Measure ℝ) : Prop extends IsProbabilityMeasure μ where
  /-- A non-degenerate law does not concentrate all its mass at any single real point. -/
  ne_dirac : ∀ c : ℝ, μ ≠ Measure.dirac c

/-- Every non-degenerate law on `ℝ` is a probability measure. -/
theorem IsNonDegenerateLaw.isProbabilityMeasure (μ : Measure ℝ) [IsNonDegenerateLaw μ] :
    IsProbabilityMeasure μ := inferInstance

/-- Unfolds `IsNonDegenerateLaw μ` into probability measure and non-Dirac conditions. -/
@[simp, grind =] theorem isNonDegenerateLaw_iff {μ : Measure ℝ} : IsNonDegenerateLaw μ ↔
    IsProbabilityMeasure μ ∧ ∀ c : ℝ, μ ≠ Measure.dirac c := ⟨fun h ↦ ⟨h.toIsProbabilityMeasure,
    h.ne_dirac⟩, fun ⟨hp, hd⟩ ↦ @IsNonDegenerateLaw.mk μ hp hd⟩

/-- The *right endpoint* `x*(μ) ∈ EReal` of `μ`, defined as `sup {(x : EReal) | cdf μ x < 1}`. -/
noncomputable def rightEndpoint (μ : Measure ℝ) : EReal :=
  sSup ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | cdf μ x < 1})

/-- Definitional unfolding of `rightEndpoint`. -/
@[grind =] theorem rightEndpoint_def (μ : Measure ℝ) :
    rightEndpoint μ = sSup ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | cdf μ x < 1}) := (rfl)

/-- The left-neighborhood filter on `ℝ` approaching `rightEndpoint μ` strictly from below: equals
`atTop` when `rightEndpoint μ = ⊤` and `𝓝[<] x₀` when `rightEndpoint μ = (x₀ : EReal)`. -/
noncomputable def rightEndpointLeftFilter (μ : Measure ℝ) : Filter ℝ :=
  comap ((↑) : ℝ → EReal) (𝓝[<] (rightEndpoint μ))

/-- Definitional unfolding of `rightEndpointLeftFilter`. -/
@[grind =] theorem rightEndpointLeftFilter_def (μ : Measure ℝ) :
    rightEndpointLeftFilter μ = comap ((↑) : ℝ → EReal) (𝓝[<] (rightEndpoint μ)) := (rfl)

/-- `μ` and `ν` have the *same positive affine type* if `∃ a > 0, ∃ b, μ.map (b + a * ·) = ν`. -/
def SamePosAffineType (μ ν : Measure ℝ) : Prop := ∃ a > 0, ∃ b : ℝ, μ.map (fun x ↦ b + a * x) = ν

/-- Unfolds `SamePosAffineType μ ν` into existence of a positive affine pushforward `μ ↦ ν`. -/
@[simp, grind =] theorem samePosAffineType_iff {μ ν : Measure ℝ} : SamePosAffineType μ ν ↔ ∃ a > 0,
    ∃ b : ℝ, μ.map (fun x ↦ b + a * x) = ν := Iff.rfl

/-- Non-degenerate law `μ` on `ℝ` whose positive integer `cdf` powers are positive affine types. -/
class IsMaxStable (μ : Measure ℝ) : Prop extends IsNonDegenerateLaw μ where
  /-- Every positive integer power of `cdf μ` is a positive affine rescaling of `cdf μ`. -/
  exists_pos_affine_cdf_pow : ∀ n : ℕ, 0 < n → ∃ a > 0, ∃ b : ℝ, ∀ x : ℝ, cdf μ (b + a * x) ^ n =
    cdf μ x

/-- Unfolds `IsMaxStable μ` into non-degeneracy and positive affine rescaling of CDF powers. -/
@[simp, grind =] theorem isMaxStable_iff {μ : Measure ℝ} : IsMaxStable μ ↔ IsNonDegenerateLaw μ ∧ ∀
    n : ℕ, 0 < n → ∃ a > 0, ∃ b : ℝ, ∀ x : ℝ, cdf μ (b + a * x) ^ n = cdf μ x := ⟨fun h ↦
    ⟨h.toIsNonDegenerateLaw, h.exists_pos_affine_cdf_pow⟩, fun ⟨hnd, hp⟩ ↦ @IsMaxStable.mk μ hnd hp⟩

/-- `μ` lies in the maximum domain of attraction of `ν` along `a, b : ℕ → ℝ` (`a n > 0` for `n ≥
1`, with `cdf μ (b n + a n * x) ^ n → cdf ν x` at every continuity point `x` of `cdf ν`). -/
def InMaxDomainOfAttractionAlong (μ ν : Measure ℝ) (a b : ℕ → ℝ) : Prop := IsProbabilityMeasure μ ∧
    IsProbabilityMeasure ν ∧ (∀ n ≥ 1, 0 < a n) ∧ ∀ x : ℝ, ContinuousAt (cdf ν) x → Tendsto (fun n :
    ℕ ↦ cdf μ (b n + a n * x) ^ n) atTop (𝓝 (cdf ν x))

/-- Unfolds `InMaxDomainOfAttractionAlong μ ν a b` into its probability, scale, and CDF clauses. -/
@[simp, grind =] theorem inMaxDomainOfAttractionAlong_iff {μ ν : Measure ℝ} {a b : ℕ → ℝ} :
    InMaxDomainOfAttractionAlong μ ν a b ↔ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ (∀ n ≥
    1, 0 < a n) ∧ ∀ x : ℝ, ContinuousAt (cdf ν) x → Tendsto (fun n : ℕ ↦ cdf μ (b n + a n * x) ^ n)
    atTop (𝓝 (cdf ν x)) := Iff.rfl

/-- Membership of `μ` in the *maximum domain of attraction* of `ν` along some `(a, b)`. -/
def InMaxDomainOfAttraction (μ ν : Measure ℝ) : Prop := ∃ a b : ℕ → ℝ, InMaxDomainOfAttractionAlong
    μ ν a b

/-- Unfolds `InMaxDomainOfAttraction μ ν` into existence of normalizing sequences `a, b`. -/
@[simp, grind =] theorem inMaxDomainOfAttraction_iff {μ ν : Measure ℝ} : InMaxDomainOfAttraction μ ν
    ↔ ∃ a b : ℕ → ℝ, InMaxDomainOfAttractionAlong μ ν a b := Iff.rfl

private theorem map_blockMax_sub_div (μ : Measure ℝ) (n : ℕ) [NeZero n] (a b : ℝ) : (Measure.pi fun
    _ : Fin n ↦ μ).map (fun y ↦ (Finset.univ.sup' Finset.univ_nonempty y - b) / a) = ((Measure.pi
    fun _ : Fin n ↦ μ).map (fun y ↦ Finset.univ.sup' Finset.univ_nonempty y)).map (fun z ↦ (z - b) /
    a) := by
  have hmax : Measurable (fun y : Fin n → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty y) := by
    simp_rw [Finset.sup'_univ_eq_ciSup]; exact Measurable.iSup fun i ↦ measurable_pi_apply i
  exact (Measure.map_map (g := fun z : ℝ ↦ (z - b) / a) (by fun_prop) hmax).symm

private theorem cdf_map_max_pi (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) [NeZero n] (x : ℝ) :
    cdf ((Measure.pi fun _ : Fin n ↦ μ).map (fun y ↦ Finset.univ.sup' Finset.univ_nonempty y)) x =
    cdf μ x ^ n := by
  have hi : iIndepFun (fun i (y : Fin n → ℝ) ↦ y i) (Measure.pi fun _ : Fin n ↦ μ) := iIndepFun_pi
    (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  simpa only [Fintype.card_fin] using
    cdf_max_iid hi (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw) x

private theorem map_sub_div_eq_map_affine (μ : Measure ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) : μ.map (fun
    x ↦ (x - b) / a) = μ.map (fun x ↦ -b / a + a⁻¹ * x) := by
  congr 1; ext x; field_simp [ha.ne']; ring

/-- Cumulative distribution function of a location-scale standardized probability measure
`μ.map (fun y ↦ (y - b) / a)` for `0 < a`. -/
theorem cdf_map_sub_div_of_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a)
    (b x : ℝ) : cdf (μ.map (fun y ↦ (y - b) / a)) x = cdf μ (b + a * x) := by
  rw [map_sub_div_eq_map_affine μ ha b, cdf_map_affine_of_pos (inv_pos.mpr ha)]
  congr 1; field_simp [ha.ne']; ring

private theorem dense_continuousAt_cdf (μ : Measure ℝ) : Dense {x | ContinuousAt (cdf μ) x} := by
  simpa [compl_ofPred] using (cdf μ).mono.countable_not_continuousAt.dense_compl ℝ

/-- For `[IsNonDegenerateLaw μ]`, `IsMaxStable μ` iff `n`-fold maxima are positive affine images. -/
theorem isMaxStable_iff_map_max_pi {μ : Measure ℝ} [hnd : IsNonDegenerateLaw μ] : IsMaxStable μ ↔ ∀
    (n : ℕ) [NeZero n], ∃ a > 0, ∃ b : ℝ, (Measure.pi fun _ : Fin n ↦ μ).map (fun x ↦
    Finset.univ.sup' Finset.univ_nonempty x) = μ.map (fun x ↦ b + a * x) := by
  refine isMaxStable_iff.trans ⟨fun ⟨_, hpow⟩ n _ ↦ ?_, fun hmap ↦ ⟨hnd, fun n hn ↦ ?_⟩⟩
  · obtain ⟨a, ha, b, hb⟩ := hpow n (NeZero.pos n); refine ⟨a, ha, b, Measure.eq_of_cdf _ _ ?_⟩
    ext x; rw [cdf_map_max_pi, cdf_map_affine_of_pos ha, ← hb ((x - b) / a)]
    congr 2; field_simp [ha.ne']; ring
  · let _ : NeZero n := ⟨hn.ne'⟩; obtain ⟨a, ha, b, hb⟩ := hmap n; refine ⟨a, ha, b, fun x ↦ ?_⟩
    have hcdf := congrFun (congrArg (fun ρ : Measure ℝ ↦ (cdf ρ : ℝ → ℝ)) hb) (b + a * x)
    change cdf _ (b + a * x) = cdf _ (b + a * x) at hcdf
    rw [cdf_map_max_pi, cdf_map_affine_of_pos ha] at hcdf
    rwa [show (b + a * x - b) / a = x by field_simp [ha.ne']; ring] at hcdf

/-- `InMaxDomainOfAttractionAlong μ ν a b` iff normalized block maxima converge weakly to `ν`. -/
theorem inMaxDomainOfAttractionAlong_iff_tendsto_blockMax {μ ν : Measure ℝ} [hμ :
    IsProbabilityMeasure μ] [hν : IsProbabilityMeasure ν] {a b : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 < a n) :
    InMaxDomainOfAttractionAlong μ ν a b ↔ Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ ↦
    (⟨(Measure.pi fun _ : Fin (n + 1) ↦ μ).map (fun y ↦ (Finset.univ.sup' Finset.univ_nonempty y - b
    (n + 1)) / a (n + 1)), inferInstance⟩ : ProbabilityMeasure ℝ)) atTop (𝓝 (⟨ν, hν⟩ :
    ProbabilityMeasure ℝ)) := by
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨(Measure.pi fun _ : Fin (n + 1) ↦ μ).map (fun y ↦
    (Finset.univ.sup' Finset.univ_nonempty y - b (n + 1)) / a (n + 1)), inferInstance⟩
  have hcdf_eq (n : ℕ) (x : ℝ) :
      cdf (μs n : Measure ℝ) x = cdf μ (b (n + 1) + a (n + 1) * x) ^ (n + 1) := by
    change cdf ((Measure.pi _).map _) x = _; rw [map_blockMax_sub_div,
      cdf_map_sub_div_of_pos _ (ha _ (Nat.succ_le_succ (Nat.zero_le n))), cdf_map_max_pi]
  let νP : ProbabilityMeasure ℝ := ⟨ν, hν⟩; change _ ↔ Tendsto μs atTop (𝓝 νP)
  rw [inMaxDomainOfAttractionAlong_iff,
    ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf]
  exact ⟨fun ⟨_, _, _, hlim⟩ x hx ↦ ((tendsto_add_atTop_iff_nat 1).mpr (hlim x hx)).congr fun n ↦
    (hcdf_eq n x).symm, fun hlim ↦ ⟨hμ, hν, ha, fun x hx ↦ (tendsto_add_atTop_iff_nat 1).mp ((hlim x
    hx).congr fun n ↦ hcdf_eq n x)⟩⟩

private theorem tendsto_map_blockMax_of_along {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [hν : IsProbabilityMeasure ν] {a b : ℕ → ℝ} (h : InMaxDomainOfAttractionAlong μ ν a b) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ ↦ (⟨((Measure.pi fun _ : Fin (n + 1) ↦ μ).map
      (fun y ↦ Finset.univ.sup' Finset.univ_nonempty y)).map (fun x ↦ (x - b (n + 1)) / a (n + 1)),
      inferInstance⟩ : ProbabilityMeasure ℝ)) atTop (𝓝 ⟨ν, hν⟩) :=
  ((inMaxDomainOfAttractionAlong_iff_tendsto_blockMax h.2.2.1).mp h).congr fun n ↦ Subtype.ext
    (map_blockMax_sub_div μ (n + 1) (a (n + 1)) (b (n + 1)))

/-! ### 2. Non-Degeneracy Characterizations, Right Endpoints, and Positive Affine Type Rigidity -/
/-- A Borel probability measure `μ` on `ℝ` is non-degenerate iff `∃ x, 0 < cdf μ x ∧ cdf μ x < 1`.
-/
theorem isNonDegenerateLaw_iff_exists_cdf_mem_Ioo {μ : Measure ℝ} [hμ : IsProbabilityMeasure μ] :
    IsNonDegenerateLaw μ ↔ ∃ x : ℝ, 0 < cdf μ x ∧ cdf μ x < 1 := by
  refine isNonDegenerateLaw_iff.trans ⟨fun ⟨_, hnd⟩ ↦ ?_, fun ⟨x, hx0, hx1⟩ ↦ ⟨hμ, fun c hc ↦ ?_⟩⟩
  · by_contra! h01; let S : Set ℝ := {x : ℝ | cdf μ x = 1}
    obtain ⟨x₀, hx₀⟩ := ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds (zero_lt_one'
      ℝ))).exists; have hSne : S.Nonempty := ⟨x₀, le_antisymm (cdf_le_one μ x₀) (h01 x₀ hx₀)⟩
    have hSbdd : BddBelow S := (Measure.bddBelow_setOf_le_cdf μ zero_lt_one).mono fun x (hx : cdf μ
      x = 1) ↦ hx.symm.le
    have hc1 : cdf μ (sInf S) = 1 := le_antisymm (cdf_le_one μ _) <| by
      have hinf := le_ciInf fun r : Ioi (sInf S) ↦ by
        obtain ⟨y, hy, hyr⟩ := exists_lt_of_csInf_lt hSne r.property
        exact (hy : cdf μ y = 1).symm.le.trans (monotone_cdf μ hyr.le)
      rwa [StieltjesFunction.iInf_Ioi_eq] at hinf
    refine hnd (sInf S) (Measure.eq_of_cdf _ _ ?_); ext y; rw [cdf_dirac]; split_ifs with hcy
    · exact le_antisymm (cdf_le_one μ y) (hc1.symm.le.trans (monotone_cdf μ hcy))
    · by_contra! hy0
      exact (not_le.mp hcy).not_ge (csInf_le hSbdd (le_antisymm (cdf_le_one μ y) (h01 y
        (lt_of_le_of_ne (cdf_nonneg μ y) hy0.symm))))
  · rw [hc, cdf_dirac] at hx0 hx1; split_ifs at hx0 hx1 <;> linarith

/-- A Borel probability measure `μ` on `ℝ` is non-degenerate iff `μ.quantile` varies on `(0, 1)`. -/
theorem isNonDegenerateLaw_iff_exists_quantile_lt {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    IsNonDegenerateLaw μ ↔ ∃ u₁ ∈ Ioo (0 : ℝ) 1, ∃ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ ∧ μ.quantile u₁ <
    μ.quantile u₂ := by
  rw [isNonDegenerateLaw_iff_exists_cdf_mem_Ioo]
  refine ⟨fun ⟨x, hx0, hx1⟩ ↦ ?_, fun ⟨u₁, hu₁, u₂, hu₂, _, hq⟩ ↦ ⟨μ.quantile u₁, hu₁.1.trans_le
    (Measure.le_cdf_quantile μ hu₁.2), ((Measure.lt_quantile_iff μ hu₂.1 hu₂.2).mp hq).trans hu₂.2⟩⟩
  exact ⟨cdf μ x / 2, ⟨by linarith, by linarith⟩, (cdf μ x + 1) / 2, ⟨by linarith, by linarith⟩,
    by linarith, lt_of_le_of_lt (b := x)
      ((Measure.quantile_le_iff μ (by linarith) (by linarith)).mpr (by linarith))
      ((Measure.lt_quantile_iff μ (by linarith) (by linarith)).mpr (by linarith))⟩

/-- Every generalized extreme-value law with positive scale `0 < s` is non-degenerate. -/
theorem isNonDegenerateLaw_generalizedExtremeValueMeasure {s : ℝ} (hs : 0 < s) (m ξ : ℝ) :
    IsNonDegenerateLaw (generalizedExtremeValueMeasure m s ξ) := by
  let _ := isProbabilityMeasure_generalizedExtremeValueMeasure hs m ξ
  have hcdf : cdf (generalizedExtremeValueMeasure m s ξ) m = exp (-1) := by
    by_cases hξ : ξ = 0
    · subst hξ; rw [cdf_generalizedExtremeValueMeasure_zero hs m m]; simp
    · simp [cdf_generalizedExtremeValueMeasure_eq hs hξ m m]
  exact isNonDegenerateLaw_iff_exists_cdf_mem_Ioo.mpr ⟨m, hcdf ▸ exp_pos _, hcdf ▸
    exp_lt_one_iff.mpr (by norm_num)⟩

/-- Every generalized extreme-value law is atomless (absolutely continuous w.r.t. Lebesgue). -/
instance nullSingletonClass_generalizedExtremeValueMeasure (m s ξ : ℝ) :
    NullSingletonClass (generalizedExtremeValueMeasure m s ξ) := by
  rw [generalizedExtremeValueMeasure_eq_withDensity]; infer_instance

/-- For positive scale `0 < s`, the cumulative distribution function of
`generalizedExtremeValueMeasure m s ξ` is continuous on `ℝ`. -/
theorem continuous_cdf_generalizedExtremeValueMeasure {s : ℝ} (hs : 0 < s) (m ξ : ℝ) :
    Continuous (cdf (generalizedExtremeValueMeasure m s ξ)) := by
  let _ := isProbabilityMeasure_generalizedExtremeValueMeasure hs m ξ
  exact Measure.continuous_cdf_of_noAtoms _

/-- Every Dirac measure `Measure.dirac c` on `ℝ` fails `IsNonDegenerateLaw`. -/
theorem not_isNonDegenerateLaw_dirac (c : ℝ) : ¬ IsNonDegenerateLaw (Measure.dirac c) := fun h ↦
    h.ne_dirac c rfl

/-- Non-vacuity witness for `IsNonDegenerateLaw`. -/
theorem exists_isNonDegenerateLaw : ∃ μ : Measure ℝ, IsNonDegenerateLaw μ :=
    ⟨generalizedExtremeValueMeasure 0 1 0, isNonDegenerateLaw_generalizedExtremeValueMeasure
    zero_lt_one 0 0⟩

/-- Non-tautology witness for `IsNonDegenerateLaw` among Borel probability measures on `ℝ`. -/
theorem exists_isProbabilityMeasure_not_isNonDegenerateLaw : ∃ μ : Measure ℝ, IsProbabilityMeasure μ
    ∧ ¬ IsNonDegenerateLaw μ := ⟨Measure.dirac 0, inferInstance, not_isNonDegenerateLaw_dirac 0⟩

/-- For every Borel measure `μ` on `ℝ`, `⊥ < rightEndpoint μ` (including every probability law). -/
theorem bot_lt_rightEndpoint (μ : Measure ℝ) : ⊥ < rightEndpoint μ := by
  obtain ⟨x, hx⟩ := ((tendsto_cdf_atBot μ).eventually (eventually_lt_nhds (zero_lt_one' ℝ))).exists
  exact lt_sSup_iff.mpr ⟨(x : EReal), ⟨x, hx, rfl⟩, EReal.bot_lt_coe x⟩

/-- For every Borel measure `μ` on `ℝ`, `(x : EReal) < rightEndpoint μ ↔ cdf μ x < 1`. -/
theorem coe_lt_rightEndpoint_iff (μ : Measure ℝ) {x : ℝ} : (x : EReal) < rightEndpoint μ ↔ cdf μ x <
    1 := by
  rw [rightEndpoint_def, lt_sSup_iff]; refine ⟨fun ⟨_, ⟨y, hy, rfl⟩, hxy⟩ ↦
      (monotone_cdf μ (EReal.coe_lt_coe_iff.mp hxy).le).trans_lt hy, fun hx ↦ ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (((cdf μ).right_continuous x).eventually
    (Iio_mem_nhds hx))
  refine ⟨((x + δ / 2 : ℝ) : EReal), ⟨x + δ / 2, hsub ⟨?_, le_add_of_nonneg_right (half_pos hδ).le⟩,
    rfl⟩, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith

/-- For every Borel measure `μ` on `ℝ`, `rightEndpoint μ ≤ (x : EReal) ↔ cdf μ x = 1`. -/
theorem rightEndpoint_le_coe_iff (μ : Measure ℝ) {x : ℝ} : rightEndpoint μ ≤ (x : EReal) ↔ cdf μ x =
    1 := by
  rw [← not_lt, coe_lt_rightEndpoint_iff]
  exact ⟨fun h ↦ le_antisymm (cdf_le_one μ x) (not_lt.mp h), fun h ↦ by linarith⟩

/-- For every Borel measure `μ` on `ℝ`, `rightEndpoint μ = ⊤ ↔ ∀ x : ℝ, cdf μ x < 1`. -/
theorem rightEndpoint_eq_top_iff (μ : Measure ℝ) : rightEndpoint μ = ⊤ ↔ ∀ x : ℝ, cdf μ x < 1 := by
  refine ⟨fun htop x ↦ (coe_lt_rightEndpoint_iff μ).mp (htop ▸ EReal.coe_lt_top x), fun hlt ↦ ?_⟩
  rw [eq_top_iff]; refine le_of_forall_lt fun b hb ↦ ?_
  cases b with
  | bot => exact bot_lt_rightEndpoint μ
  | coe x => exact (coe_lt_rightEndpoint_iff μ).mpr (hlt x)
  | top => exact (lt_irrefl _ hb).elim

/-- Characterization of a finite right endpoint `rightEndpoint μ = (c : EReal)` via `cdf μ c = 1`
and `cdf μ x < 1` for all `x < c`. -/
theorem rightEndpoint_eq_coe_of_cdf {μ : Measure ℝ} {c : ℝ} (hc : cdf μ c = 1)
    (hlt : ∀ x < c, cdf μ x < 1) : rightEndpoint μ = (c : EReal) := by
  refine le_antisymm ((rightEndpoint_le_coe_iff μ).mpr hc) (le_of_forall_lt fun z hz ↦ ?_)
  rcases eq_or_ne z ⊥ with rfl | hbot
  · exact bot_lt_rightEndpoint μ
  · lift z to ℝ using ⟨(hz.trans_le le_top).ne, hbot⟩ with x
    exact (coe_lt_rightEndpoint_iff μ).mpr (hlt x (EReal.coe_lt_coe_iff.mp hz))

/-- When `rightEndpoint μ = ⊤`, `rightEndpointLeftFilter μ` coincides with `atTop`. -/
theorem rightEndpointLeftFilter_of_eq_top {μ : Measure ℝ} (h : rightEndpoint μ = ⊤) :
    rightEndpointLeftFilter μ = atTop := by
  rw [rightEndpointLeftFilter_def, h]
  have hlt : 𝓝[<] (⊤ : EReal) = 𝓝[≠] (⊤ : EReal) := by congr 1; ext z; simp [lt_top_iff_ne_top]
  rw [hlt, EReal.nhdsWithin_top, comap_map EReal.coe_injective]

/-- When `rightEndpoint μ = (x₀ : EReal)` is finite, `rightEndpointLeftFilter μ = 𝓝[<] x₀`. -/
theorem rightEndpointLeftFilter_of_eq_coe {μ : Measure ℝ} {x₀ : ℝ} (h : rightEndpoint μ = (x₀ :
    EReal)) : rightEndpointLeftFilter μ = 𝓝[<] x₀ := by
  rw [rightEndpointLeftFilter_def, h, nhdsWithin, nhdsWithin, comap_inf, comap_principal,
    EReal.nhds_coe, comap_map EReal.coe_injective, EReal.preimage_coe_Iio]

/-- The right-endpoint left filter of the zero measure is `𝓝[<] 0`. -/
@[simp] theorem rightEndpointLeftFilter_zero : rightEndpointLeftFilter (0 : Measure ℝ) = 𝓝[<] 0 :=
  rightEndpointLeftFilter_of_eq_coe <| rightEndpoint_eq_coe_of_cdf
    (by rw [cdf_zero, ite_eq_left le_rfl])
    (fun x hx ↦ by rw [cdf_zero, ite_eq_right hx.not_ge]; exact zero_lt_one)

/-- The right-endpoint left filter of `Measure.dirac c` is `𝓝[<] c`. -/
@[simp] theorem rightEndpointLeftFilter_dirac (c : ℝ) :
    rightEndpointLeftFilter (Measure.dirac c) = 𝓝[<] c :=
  rightEndpointLeftFilter_of_eq_coe <| rightEndpoint_eq_coe_of_cdf
    (by rw [cdf_dirac, ite_eq_left le_rfl])
    (fun x hx ↦ by rw [cdf_dirac, ite_eq_right hx.not_ge]; exact zero_lt_one)

/-- For every Borel measure `μ` on `ℝ`, `rightEndpointLeftFilter μ` is nontrivial (`NeBot`). -/
instance neBot_rightEndpointLeftFilter (μ : Measure ℝ) : (rightEndpointLeftFilter μ).NeBot := by
  rcases eq_or_ne (rightEndpoint μ) ⊤ with htop | hntop
  · rw [rightEndpointLeftFilter_of_eq_top htop]; infer_instance
  · lift rightEndpoint μ to ℝ using ⟨hntop, (bot_lt_rightEndpoint μ).ne'⟩ with x₀ hx₀
    rw [rightEndpointLeftFilter_of_eq_coe hx₀.symm]; infer_instance

/-- For every Borel measure `μ` on `ℝ`, `rightEndpointLeftFilter μ` is countably generated. -/
instance isCountablyGenerated_rightEndpointLeftFilter (μ : Measure ℝ) :
    (rightEndpointLeftFilter μ).IsCountablyGenerated := by
  rcases eq_or_ne (rightEndpoint μ) ⊤ with htop | hntop
  · rw [rightEndpointLeftFilter_of_eq_top htop]; infer_instance
  · lift rightEndpoint μ to ℝ using ⟨hntop, (bot_lt_rightEndpoint μ).ne'⟩ with x₀ hx₀
    rw [rightEndpointLeftFilter_of_eq_coe hx₀.symm]; infer_instance

/-- Along `rightEndpointLeftFilter μ`, `cdf μ t < 1` holds eventually. -/
theorem eventually_cdf_lt_one_rightEndpointLeftFilter (μ : Measure ℝ) : ∀ᶠ t in
    rightEndpointLeftFilter μ, cdf μ t < 1 := by
  rw [rightEndpointLeftFilter_def, eventually_comap]
  filter_upwards [self_mem_nhdsWithin] with z hz t rfl using (coe_lt_rightEndpoint_iff μ).mp hz

/-- For any `x₀` strictly below `rightEndpoint μ`, `x₀ < t` holds eventually along
`rightEndpointLeftFilter μ`. -/
theorem eventually_gt_rightEndpointLeftFilter {μ : Measure ℝ} {x₀ : ℝ}
    (hx₀ : (x₀ : EReal) < rightEndpoint μ) : ∀ᶠ t in rightEndpointLeftFilter μ, x₀ < t := by
  rw [rightEndpointLeftFilter_def, eventually_comap]
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx₀)] with z hz t rfl
  exact EReal.coe_lt_coe_iff.mp hz

/-- If `(g i : EReal) → rightEndpoint μ` and eventually `cdf μ (g i) < 1`, then `g` tends to
`rightEndpointLeftFilter μ`. -/
theorem tendsto_rightEndpointLeftFilter_of_tendsto_lt {ι : Type*} {l : Filter ι} {μ : Measure ℝ}
    {g : ι → ℝ} (hlim : Tendsto (fun i ↦ (g i : EReal)) l (𝓝 (rightEndpoint μ)))
    (hlt : ∀ᶠ i in l, cdf μ (g i) < 1) : Tendsto g l (rightEndpointLeftFilter μ) := by
  rw [rightEndpointLeftFilter_def, tendsto_comap_iff]
  exact tendsto_nhdsWithin_iff.mpr ⟨hlim, hlt.mono fun _ hi ↦ (coe_lt_rightEndpoint_iff μ).mpr hi⟩

/-- As `u ↑ 1`, `(μ.quantile u : EReal)` tends to `rightEndpoint μ` in `EReal`. -/
theorem tendsto_quantile_nhdsLT_one_rightEndpoint (μ : Measure ℝ) [IsProbabilityMeasure μ] : Tendsto
    (fun u ↦ (μ.quantile u : EReal)) (𝓝[<] 1) (𝓝 (rightEndpoint μ)) := by
  have hsup : (⨆ x : μ.support, (x.val : EReal)) = rightEndpoint μ := by
    refine le_antisymm (iSup_le fun x ↦ ?_) (sSup_le ?_)
    · by_contra! hlt; obtain ⟨c, hrc, hcx⟩ := EReal.exists_between_coe_real hlt
      linarith [(rightEndpoint_le_coe_iff μ).mp hrc.le, Measure.cdf_lt_one_of_mem_support_of_lt μ
        x.property (EReal.coe_lt_coe_iff.mp hcx)]
    · rintro _ ⟨x, hx, rfl⟩; by_contra! hlt
      have hbound : ∀ᵐ y ∂μ, y ≤ x := by
        filter_upwards [μ.support_mem_ae] with y hy using EReal.coe_le_coe_iff.mp ((le_iSup (fun z :
          μ.support ↦ (z.val : EReal)) ⟨y, hy⟩).trans hlt.le)
      linarith [Measure.cdf_eq_one_of_ae_le μ hbound, show cdf μ x < 1 from hx]
  exact hsup ▸ Measure.tendsto_quantile_nhdsLT_one μ

/-- `SamePosAffineType` is reflexive on `Measure ℝ`. -/
theorem SamePosAffineType.refl (μ : Measure ℝ) : SamePosAffineType μ μ := ⟨1, zero_lt_one, 0, by
    simp⟩

/-- `SamePosAffineType` is symmetric on `Measure ℝ`. -/
theorem SamePosAffineType.symm {μ ν : Measure ℝ} (h : SamePosAffineType μ ν) : SamePosAffineType ν μ
    := by
  obtain ⟨a, ha, b, rfl⟩ := h; refine ⟨a⁻¹, inv_pos.mpr ha, -b / a, ?_⟩
  rw [map_affine_map_affine, show -b / a + a⁻¹ * b = 0 by field_simp [ha.ne']; ring,
    inv_mul_cancel₀ ha.ne']; simp

/-- `SamePosAffineType` is transitive on `Measure ℝ`. -/
theorem SamePosAffineType.trans {μ ν ρ : Measure ℝ} (h₁ : SamePosAffineType μ ν) (h₂ :
    SamePosAffineType ν ρ) : SamePosAffineType μ ρ := by
  obtain ⟨a₁, ha₁, b₁, rfl⟩ := h₁; obtain ⟨a₂, ha₂, b₂, rfl⟩ := h₂
  exact ⟨a₂ * a₁, mul_pos ha₂ ha₁, b₂ + a₂ * b₁, (map_affine_map_affine b₁ a₁ b₂ a₂).symm⟩

/-- `SamePosAffineType` is an equivalence relation on `Measure ℝ`. -/
theorem equivalence_samePosAffineType : Equivalence SamePosAffineType := ⟨SamePosAffineType.refl,
    SamePosAffineType.symm, SamePosAffineType.trans⟩

/-- Positive affine equivalence preserves `IsProbabilityMeasure`. -/
theorem SamePosAffineType.isProbabilityMeasure {μ ν : Measure ℝ} (h : SamePosAffineType μ ν)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure ν := by
  obtain ⟨_, _, _, rfl⟩ := h; infer_instance

/-- Positive affine equivalence preserves `IsNonDegenerateLaw`. -/
theorem SamePosAffineType.isNonDegenerateLaw {μ ν : Measure ℝ} (h : SamePosAffineType μ ν)
    [IsNonDegenerateLaw μ] : IsNonDegenerateLaw ν := by
  let _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  refine isNonDegenerateLaw_iff.mpr ⟨inferInstance, fun c hc ↦ ?_⟩
  obtain ⟨a, _, b, hνμ⟩ := h.symm; exact IsNonDegenerateLaw.ne_dirac (b + a * c) (μ := μ) <| by
    rw [← hνμ, hc]; exact Measure.map_dirac' (f := fun x : ℝ ↦ b + a * x) (by fun_prop) c

/-- Positive affine equivalence preserves `IsMaxStable`. -/
theorem SamePosAffineType.isMaxStable {μ ν : Measure ℝ} (h : SamePosAffineType μ ν) [IsMaxStable μ]
    : IsMaxStable ν := by
  let _ : IsNonDegenerateLaw ν := h.isNonDegenerateLaw
  obtain ⟨α, hα, β, rfl⟩ := h; refine isMaxStable_iff.mpr ⟨inferInstance, fun n hn ↦ ?_⟩
  obtain ⟨a, ha, b, hpow⟩ := IsMaxStable.exists_pos_affine_cdf_pow (μ := μ) n hn
  refine ⟨a, ha, β * (1 - a) + α * b, fun y ↦ ?_⟩
  rw [cdf_map_affine_of_pos hα, cdf_map_affine_of_pos hα,
    show (β * (1 - a) + α * b + a * y - β) / α = b + a * ((y - β) / α) by field_simp [hα.ne']; ring,
    hpow]

/-- Positive affine pushforwards of a non-degenerate law `μ` determine `(a, b)` (`a > 0`) uniquely.
-/
theorem eq_and_eq_of_map_pos_affine_eq {μ : Measure ℝ} [IsNonDegenerateLaw μ] {a₁ a₂ b₁ b₂ : ℝ} (ha₁
    : 0 < a₁) (ha₂ : 0 < a₂) (heq : μ.map (fun x ↦ b₁ + a₁ * x) = μ.map (fun x ↦ b₂ + a₂ * x)) : a₁
    = a₂ ∧ b₁ = b₂ := by
  obtain ⟨u₁, hu₁, u₂, hu₂, _, hqlt⟩ := (isNonDegenerateLaw_iff_exists_quantile_lt (μ := μ)).mp
    inferInstance
  have hq {u : ℝ} (hu : u ∈ Ioo 0 1) : b₁ + a₁ * μ.quantile u = b₂ + a₂ * μ.quantile u := by
    rw [← quantile_map_affine_pos ha₁ hu.1 hu.2, heq, quantile_map_affine_pos ha₂ hu.1 hu.2]
  have ha : a₁ = a₂ := by
    rcases mul_eq_zero.mp (show (a₁ - a₂) * (μ.quantile u₂ - μ.quantile u₁) = 0 by
      linarith [hq hu₁, hq hu₂]) with h1 | h2 <;> linarith
  exact ⟨ha, by subst ha; linarith [hq hu₁]⟩

/-! ### 3. Khinchin–Gnedenko Convergence of Types -/
/-- Weak convergence in `ProbabilityMeasure ℝ` implies `quantile` convergence on `Ioo 0 1`. -/
theorem tendsto_quantile_of_tendsto_probabilityMeasure {ι : Type*} {l : Filter ι} {μs : ι →
    ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (h : Tendsto μs l (𝓝 μ)) {u : ℝ} (hu : u ∈ Ioo
    0 1) (hcont : ContinuousWithinAt (μ : Measure ℝ).quantile (Ioo 0 1) u) : Tendsto (fun i ↦ (μs i
    : Measure ℝ).quantile u) l (𝓝 ((μ : Measure ℝ).quantile u)) := by
  have hdense := dense_continuousAt_cdf (μ : Measure ℝ)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨x₁, ⟨hx₁_lo, hx₁_hi⟩, hx₁_c⟩ := hdense.inter_open_nonempty
      (Ioo a ((μ : Measure ℝ).quantile u)) isOpen_Ioo (nonempty_Ioo.mpr ha)
    filter_upwards [(ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt h hx₁_c).eventually
      (Iio_mem_nhds ((Measure.lt_quantile_iff (μ : Measure ℝ) hu.1 hu.2).mp hx₁_hi))] with i hi
    exact hx₁_lo.trans ((Measure.lt_quantile_iff (μs i : Measure ℝ) hu.1 hu.2).mpr hi)
  · obtain ⟨x₂, ⟨hx₂_lo, hx₂_hi⟩, hx₂_c⟩ := hdense.inter_open_nonempty
      (Ioo ((μ : Measure ℝ).quantile u) b) isOpen_Ioo (nonempty_Ioo.mpr hb)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((hcont.continuousAt (Ioo_mem_nhds hu.1
      hu.2)).eventually (Iio_mem_nhds hx₂_lo)); let v := min (u + δ / 2) ((u + 1) / 2)
    have huv : u < v := lt_min (by linarith) (by linarith [hu.2])
    have hv1 : v < 1 := (min_le_right _ _).trans_lt (by linarith [hu.2])
    have hqv : (μ : Measure ℝ).quantile v < x₂ := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr huv)]
      linarith [min_le_left (u + δ / 2) ((u + 1) / 2)]
    have hF₂ : u < cdf (μ : Measure ℝ) x₂ := huv.trans_le ((Measure.le_cdf_quantile (μ : Measure ℝ)
      hv1).trans (monotone_cdf (μ : Measure ℝ) hqv.le))
    filter_upwards [(ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt h hx₂_c).eventually
      (Ioi_mem_nhds hF₂)] with i hi
    exact ((Measure.quantile_le_iff (μs i : Measure ℝ) hu.1 hu.2).mpr hi.le).trans_lt hx₂_hi

/-- Forward Khinchin–Gnedenko convergence of types: if `(μ n).map (fun x ↦ (x - b n) / a n)` (`a n
> 0`) converges weakly to `ν`, `α n / a n → c > 0`, and `(β n - b n) / a n → d`, then `(μ n).map
(fun x ↦ (x - β n) / α n)` (`α n > 0`) converges weakly to `ν.map (fun y ↦ (y - d) / c)`. -/
theorem tendsto_map_sub_div_of_tendsto_ratio {μ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : ProbabilityMeasure ℝ} {a b α β : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hα : ∀ n, 0 < α n) (hlim :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n ↦ (⟨(μ n).map (fun x ↦ (x - b n) / a n),
    inferInstance⟩ : ProbabilityMeasure ℝ)) atTop (𝓝 ν)) {c d : ℝ} (hc : 0 < c) (hratio : Tendsto
    (fun n ↦ α n / a n) atTop (𝓝 c)) (hshift : Tendsto (fun n ↦ (β n - b n) / a n) atTop (𝓝 d)) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n ↦ (⟨(μ n).map (fun x ↦ (x - β n) / α n),
    inferInstance⟩ : ProbabilityMeasure ℝ)) atTop (𝓝 (ν.map (fun y ↦ (y - d) / c))) := by
  let ρ : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨(μ n).map (fun x ↦ (x - b n) / a n), inferInstance⟩
  have hlim_ρ : Tendsto ρ atTop (𝓝 ν) := hlim
  have hm := ProbabilityMeasure.continuous_map_of_continuous_uncurry (f := fun q : ℝ × ℝ ↦ fun y : ℝ
    ↦ (y - q.1) * q.2) (by fun_prop)
  have hlim_map := (hm.tendsto ((d, c⁻¹), ν)).comp ((hshift.prodMk_nhds (hratio.inv₀
    hc.ne')).prodMk_nhds hlim_ρ); simp_rw [div_eq_mul_inv (b := c)]
  refine hlim_map.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change ((μ n).map _).map (fun y ↦ (y - (β n - b n) / a n) * (α n / a n)⁻¹) = (μ n).map (fun x ↦ (x
    - β n) * (α n)⁻¹); rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext x; simp only [Function.comp_apply]; field_simp [(ha n).ne', (hα n).ne']; ring

/-- Converse Khinchin–Gnedenko convergence of types: if `(μ n).map (fun x ↦ (x - b n) / a n)` (`a n
> 0`) and `(μ n).map (fun x ↦ (x - β n) / α n)` (`α n > 0`) converge weakly in `ProbabilityMeasure
ℝ` to non-degenerate laws `ν` and `ν'`, then there exist unique `(c, d)` with `0 < c`, `α n / a n →
c`, `(β n - b n) / a n → d`, and `(ν' : Measure ℝ) = (ν : Measure ℝ).map (fun y ↦ (y - d) / c)`. -/
theorem existsUnique_tendsto_ratio_of_tendsto_map_sub_div {μ : ℕ → Measure ℝ} [∀ n,
    IsProbabilityMeasure (μ n)] {ν ν' : ProbabilityMeasure ℝ} [IsNonDegenerateLaw ν.toMeasure]
    [IsNonDegenerateLaw ν'.toMeasure] {a b α β : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hα : ∀ n, 0 < α n)
    (hlim₁ : Tendsto (β := ProbabilityMeasure ℝ) (fun n ↦ (⟨(μ n).map (fun x ↦ (x - b n) / a n),
    inferInstance⟩ : ProbabilityMeasure ℝ)) atTop (𝓝 ν)) (hlim₂ : Tendsto (β := ProbabilityMeasure
    ℝ) (fun n ↦ (⟨(μ n).map (fun x ↦ (x - β n) / α n), inferInstance⟩ : ProbabilityMeasure ℝ)) atTop
    (𝓝 ν')) : ∃! p : ℝ × ℝ, 0 < p.1 ∧ Tendsto (fun n ↦ α n / a n) atTop (𝓝 p.1) ∧ Tendsto (fun n ↦
    (β n - b n) / a n) atTop (𝓝 p.2) ∧ (ν' : Measure ℝ) = (ν : Measure ℝ).map (fun y ↦ (y - p.2) /
    p.1) := by
  let ρ₁ : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨(μ n).map (fun x ↦ (x - b n) / a n), inferInstance⟩
  let ρ₂ : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨(μ n).map (fun x ↦ (x - β n) / α n), inferInstance⟩
  have hlim_ρ₁ : Tendsto ρ₁ atTop (𝓝 ν) := hlim₁; have hlim_ρ₂ : Tendsto ρ₂ atTop (𝓝 ν') := hlim₂
  let q₁ := ν.toMeasure.quantile; let q₂ := ν'.toMeasure.quantile
  obtain ⟨w₁, hw₁, w₂, hw₂, _, hqw⟩ := (isNonDegenerateLaw_iff_exists_quantile_lt (μ :=
    ν.toMeasure)).mp inferInstance; obtain ⟨v₁, hv₁, v₂, hv₂, _, hqv⟩ :=
    (isNonDegenerateLaw_iff_exists_quantile_lt (μ := ν'.toMeasure)).mp inferInstance
  let D := {u ∈ Ioo (0 : ℝ) 1 | ¬ContinuousWithinAt q₁ (Ioo 0 1) u} ∪
    {u ∈ Ioo (0 : ℝ) 1 | ¬ContinuousWithinAt q₂ (Ioo 0 1) u}
  have hD : Dense Dᶜ := ((Measure.monotoneOn_quantile _).countable_not_continuousWithinAt.union
    (Measure.monotoneOn_quantile _).countable_not_continuousWithinAt).dense_compl ℝ
  obtain ⟨u₁, ⟨hu₁0, hu₁m⟩, hu₁D⟩ := hD.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr
    (lt_min hv₁.1 hw₁.1)); obtain ⟨u₂, ⟨hu₂m, hu₂1⟩, hu₂D⟩ := hD.inter_open_nonempty _ isOpen_Ioo
    (nonempty_Ioo.mpr (max_lt hv₂.2 hw₂.2))
  have hu₁ : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨hu₁0, hu₁m.trans ((min_le_left _ _).trans_lt hv₁.2)⟩
  have hu₂ : u₂ ∈ Ioo (0 : ℝ) 1 := ⟨(hv₂.1.trans_le (le_max_left _ _)).trans hu₂m, hu₂1⟩
  have hq_span {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0
    1) (hst : ρ.quantile s < ρ.quantile t) (h1 : u₁ ≤ s) (h2 : t ≤ u₂) : ρ.quantile u₁ < ρ.quantile
    u₂ := ((Measure.monotoneOn_quantile ρ hu₁ hs h1).trans_lt hst).trans_le
    (Measure.monotoneOn_quantile ρ ht hu₂ h2); have hqν_lt := hq_span hw₁ hw₂ hqw (hu₁m.le.trans
    (min_le_right _ _)) ((le_max_right _ _).trans hu₂m.le); have hqν'_lt := hq_span hv₁ hv₂ hqv
    (hu₁m.le.trans (min_le_left _ _)) ((le_max_left _ _).trans hu₂m.le)
  have hq_rel (n : ℕ) {u : ℝ} (hu : u ∈ Ioo 0 1) : (ρ₁ n : Measure ℝ).quantile u =
      (β n - b n) / a n + (α n / a n) * (ρ₂ n : Measure ℝ).quantile u := by
    change ((μ n).map _).quantile u = _ + _ * ((μ n).map _).quantile u
    rw [map_sub_div_eq_map_affine (μ n) (ha n), map_sub_div_eq_map_affine (μ n) (hα n),
      quantile_map_affine_pos (inv_pos.mpr (ha n)) hu.1 hu.2,
      quantile_map_affine_pos (inv_pos.mpr (hα n)) hu.1 hu.2]
    field_simp [(ha n).ne', (hα n).ne']; ring
  have hql₁ {u : ℝ} (hu : u ∈ Ioo 0 1) (hd : u ∉ D) :=
    tendsto_quantile_of_tendsto_probabilityMeasure hlim_ρ₁ hu
      (by by_contra hc; exact hd (Or.inl ⟨hu, hc⟩))
  have hql₂ {u : ℝ} (hu : u ∈ Ioo 0 1) (hd : u ∉ D) :=
    tendsto_quantile_of_tendsto_probabilityMeasure hlim_ρ₂ hu
      (by by_contra hc; exact hd (Or.inr ⟨hu, hc⟩))
  let c := (q₁ u₂ - q₁ u₁) / (q₂ u₂ - q₂ u₁); let d := q₁ u₁ - c * q₂ u₁
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hqν_lt) (sub_pos.mpr hqν'_lt)
  have hden : q₂ u₂ - q₂ u₁ ≠ 0 := (sub_pos.mpr hqν'_lt).ne'
  have hc_lim : Tendsto (fun n ↦ α n / a n) atTop (𝓝 c) :=
    (((hql₁ hu₂ hu₂D).sub (hql₁ hu₁ hu₁D)).div ((hql₂ hu₂ hu₂D).sub (hql₂ hu₁ hu₁D)) hden).congr' <|
      (((hql₂ hu₂ hu₂D).sub (hql₂ hu₁ hu₁D)).eventually_ne hden).mono fun n hn ↦ by
        dsimp only [Pi.div_apply]
        rw [hq_rel n hu₂, hq_rel n hu₁, show (β n - b n) / a n + α n / a n *
          (ρ₂ n : Measure ℝ).quantile u₂ - ((β n - b n) / a n + α n / a n *
          (ρ₂ n : Measure ℝ).quantile u₁) = α n / a n * ((ρ₂ n : Measure ℝ).quantile u₂ -
          (ρ₂ n : Measure ℝ).quantile u₁) by ring, mul_div_cancel_right₀ _ hn]
  have hd_lim : Tendsto (fun n ↦ (β n - b n) / a n) atTop (𝓝 d) :=
    ((hql₁ hu₁ hu₁D).sub (hc_lim.mul (hql₂ hu₁ hu₁D))).congr fun n ↦ by linarith [hq_rel n hu₁]
  have hν'_eq := tendsto_nhds_unique hlim₂
    (tendsto_map_sub_div_of_tendsto_ratio ha hα hlim₁ hc_pos hc_lim hd_lim)
  exact ⟨(c, d), ⟨hc_pos, hc_lim, hd_lim, congrArg ProbabilityMeasure.toMeasure hν'_eq⟩,
    fun ⟨_, _⟩ ⟨_, hc', hd', _⟩ ↦ Prod.ext (tendsto_nhds_unique hc' hc_lim)
      (tendsto_nhds_unique hd' hd_lim)⟩

/-- Any two non-degenerate maximum-domain limits `ν, ν'` of `μ` satisfy `SamePosAffineType ν ν'`. -/
theorem samePosAffineType_of_inMaxDomainOfAttraction {μ ν ν' : Measure ℝ} [hν : IsNonDegenerateLaw
    ν] [hν' : IsNonDegenerateLaw ν'] (h₁ : InMaxDomainOfAttraction μ ν) (h₂ :
    InMaxDomainOfAttraction μ ν') : SamePosAffineType ν ν' := by
  obtain ⟨a₁, b₁, ha₁_doa⟩ := h₁; obtain ⟨a₂, b₂, ha₂_doa⟩ := h₂
  let _ : IsProbabilityMeasure μ := ha₁_doa.1
  let νP : ProbabilityMeasure ℝ := ⟨ν, hν.toIsProbabilityMeasure⟩
  let ν'P : ProbabilityMeasure ℝ := ⟨ν', hν'.toIsProbabilityMeasure⟩
  let _ : IsNonDegenerateLaw νP.toMeasure := hν; let _ : IsNonDegenerateLaw ν'P.toMeasure := hν'
  obtain ⟨⟨c, d⟩, ⟨hc, _, _, heq⟩, _⟩ := existsUnique_tendsto_ratio_of_tendsto_map_sub_div (ν := νP)
    (ν' := ν'P) (fun n ↦ ha₁_doa.2.2.1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n))) (fun n ↦
    ha₂_doa.2.2.1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n))) (tendsto_map_blockMax_of_along
    ha₁_doa) (tendsto_map_blockMax_of_along ha₂_doa)
  exact ⟨c⁻¹, inv_pos.mpr hc, -d / c, (map_sub_div_eq_map_affine ν hc d).symm.trans heq.symm⟩

/-- Closure of `InMaxDomainOfAttraction μ` under `SamePosAffineType`. -/
theorem InMaxDomainOfAttraction.of_samePosAffineType {μ ν ν' : Measure ℝ} (h :
    InMaxDomainOfAttraction μ ν) (htype : SamePosAffineType ν ν') : InMaxDomainOfAttraction μ ν' :=
    by
  obtain ⟨a, b, hdoa⟩ := h; obtain ⟨α, hα, β, rfl⟩ := htype
  let _ : IsProbabilityMeasure μ := hdoa.1; let _ : IsProbabilityMeasure ν := hdoa.2.1
  refine ⟨fun n ↦ a n / α, fun n ↦ b n - a n * β / α,
    (inMaxDomainOfAttractionAlong_iff_tendsto_blockMax fun n hn ↦ div_pos (hdoa.2.2.1 n hn) hα).mpr
    ?_⟩
  have hlim := (ProbabilityMeasure.continuous_map (f := fun z : ℝ ↦ β + α * z) (by
    fun_prop)).tendsto ⟨ν, hdoa.2.1⟩ |>.comp ((inMaxDomainOfAttractionAlong_iff_tendsto_blockMax
    hdoa.2.2.1).mp hdoa)
  refine hlim.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change ((Measure.pi _).map _).map (fun z ↦ β + α * z) = (Measure.pi _).map _
  rw [Measure.map_map (by fun_prop) (by
    simp_rw [Finset.sup'_univ_eq_ciSup]; exact ((Measurable.iSup fun i ↦
      measurable_pi_apply i).sub_const _).div_const _)]
  congr 1; ext y; simp only [Function.comp_apply]
  field_simp [(hdoa.2.2.1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).ne', hα.ne']; ring

/-- Closure of `InMaxDomainOfAttraction · ν` under `SamePosAffineType` in the source law. -/
theorem InMaxDomainOfAttraction.of_samePosAffineType_left {μ μ' ν : Measure ℝ}
    (h : InMaxDomainOfAttraction μ ν) (htype : SamePosAffineType μ μ') :
    InMaxDomainOfAttraction μ' ν := by
  obtain ⟨a, b, hμ, hν, ha_pos, hlim⟩ := h
  obtain ⟨α, hα, β, rfl⟩ := htype
  let _ : IsProbabilityMeasure μ := hμ; let _ : IsProbabilityMeasure ν := hν
  refine ⟨fun n ↦ α * a n, fun n ↦ β + α * b n, inferInstance, hν,
    fun n hn ↦ mul_pos hα (ha_pos n hn), fun x hx ↦ (hlim x hx).congr fun n ↦ ?_⟩
  rw [cdf_map_affine_of_pos hα]; congr 2; field_simp [hα.ne']; ring

/-- Under `InMaxDomainOfAttraction μ ν`, non-degenerate `ν'` is attracted by `μ` iff same type. -/
theorem samePosAffineType_iff_inMaxDomainOfAttraction {μ ν ν' : Measure ℝ} [IsNonDegenerateLaw ν]
    [IsNonDegenerateLaw ν'] (h : InMaxDomainOfAttraction μ ν) : SamePosAffineType ν ν' ↔
    InMaxDomainOfAttraction μ ν' := ⟨h.of_samePosAffineType,
    samePosAffineType_of_inMaxDomainOfAttraction h⟩

/-! ### 4. Poisson-Exponential Tail Equivalence -/
/-- For `p n ∈ [0, 1]` eventually and any `τ : ℝ`, `p n ^ n → exp (-τ) ↔ (n : ℝ) * (1 - p n) → τ`.
-/
theorem tendsto_pow_exp_neg_iff_tendsto_mul_one_sub {p : ℕ → ℝ} {τ : ℝ} (hp : ∀ᶠ n in atTop, p n ∈
    Icc (0 : ℝ) 1) : Tendsto (fun n : ℕ ↦ p n ^ n) atTop (𝓝 (exp (-τ))) ↔ Tendsto (fun n : ℕ ↦ (n :
    ℝ) * (1 - p n)) atTop (𝓝 τ) := by
  refine ⟨fun hpow ↦ ?_, fun hmul ↦ ?_⟩
  · have hp_pos : ∀ᶠ n in atTop, 0 < p n := by
      filter_upwards [hp, hpow.eventually (Ioi_mem_nhds (exp_pos (-τ))), eventually_gt_atTop 0] with
        n hn hpown hn0
      exact lt_of_le_of_ne hn.1 fun h0 ↦ by rw [← h0, zero_pow hn0.ne'] at hpown; linarith
    have hnlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * log (p n)) atTop (𝓝 (-τ)) := by
      have hl := (continuousAt_log (exp_pos (-τ)).ne').tendsto.comp hpow; rw [log_exp] at hl
      exact hl.congr' (hp_pos.mono fun n _ ↦ log_pow (p n) n)
    have hlog_zero : Tendsto (fun n : ℕ ↦ log (p n)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) * log (p n)) * (n : ℝ)⁻¹) atTop (𝓝 (-τ * 0)) :=
        hnlog.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [mul_zero] at hinv; exact hinv.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
        field_simp [Nat.cast_ne_zero.mpr hn.ne'])
    let q : ℝ → ℝ := fun v ↦ if v = 0 then 1 else (exp v - 1) / v
    have hq_cont : ContinuousAt q 0 := continuousAt_iff_punctured_nhds.mpr <| by
      have hs := (Real.hasDerivAt_exp 0).tendsto_slope_zero; rw [exp_zero] at hs
      refine (show q 0 = 1 by simp [q]) ▸ hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v (hv : v ≠ 0)
      simp only [q, hv, ↓reduceIte, zero_add, smul_eq_mul, inv_mul_eq_div]
    have hq_lim : Tendsto (fun n : ℕ ↦ q (log (p n))) atTop (𝓝 1) := by
      have hc := hq_cont.tendsto.comp hlog_zero; rwa [show q 0 = 1 by simp [q]] at hc
    have hprod := (show Tendsto (fun n : ℕ ↦ -(n : ℝ) * log (p n)) atTop (𝓝 τ) by
      simpa [neg_mul] using hnlog.neg).mul hq_lim
    rw [mul_one] at hprod; refine hprod.congr' (hp_pos.mono fun n hn ↦ ?_)
    by_cases hlog0 : log (p n) = 0
    · have hp1 : p n = 1 := by have h := congrArg exp hlog0; rwa [exp_log hn, exp_zero] at h
      simp [hp1, q]
    · simp only [q, hlog0, ↓reduceIte, exp_log hn]; field_simp [hlog0]; ring
  · have hneg : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n - 1)) atTop (𝓝 (-τ)) :=
      hmul.neg.congr fun n ↦ by ring
    exact (Real.tendsto_one_add_pow_exp_of_tendsto hneg).congr fun n ↦ by ring_nf

/-- For `p n ∈ [0, 1]` eventually, `p n ^ n → 0 ↔ (n : ℝ) * (1 - p n) → +∞`. -/
theorem tendsto_pow_zero_iff_tendsto_mul_one_sub_atTop {p : ℕ → ℝ} (hp : ∀ᶠ n in atTop, p n ∈ Icc (0
    : ℝ) 1) : Tendsto (fun n : ℕ ↦ p n ^ n) atTop (𝓝 0) ↔ Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - p n))
    atTop atTop := by
  refine ⟨fun hpow ↦ tendsto_atTop.mpr fun b ↦ ?_, fun hmul ↦ ?_⟩
  · let M : ℝ := max b 1
    filter_upwards [hp, hpow.eventually (Iio_mem_nhds (exp_pos (-2 * M))), eventually_ge_atTop (⌈4 *
      M⌉₊ + 1)] with n hn hpown hnN
    by_contra! hlt; have hltM : (n : ℝ) * (1 - p n) < M := hlt.trans_le (le_max_left b 1)
    have hnR_ge : 4 * M < (n : ℝ) := by
      linarith [Nat.le_ceil (4 * M), (by exact_mod_cast hnN : (⌈4 * M⌉₊ : ℝ) + 1 ≤ n)]
    have h4u : 4 * (1 - p n) < 1 := by
      have hnR_pos : 0 < (n : ℝ) := by linarith [le_max_right b 1]
      nlinarith [mul_nonneg hnR_pos.le (sub_nonneg.mpr hn.2)]
    have hbound : exp (-(2 * (1 - p n))) ≤ p n := by
      rw [exp_neg]; refine (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr ?_
      exact (by nlinarith [hn.2] : 1 ≤ p n * (2 * (1 - p n) + 1)).trans
        (mul_le_mul_of_nonneg_left (add_one_le_exp _) hn.1)
    exact hpown.not_ge <| (exp_le_exp.mpr (by linarith : -2 * M ≤ (n : ℝ) * -(2 * (1 - p n)))).trans
      (by rw [exp_natCast_mul]; exact pow_le_pow_left₀ (exp_pos _).le hbound n)
  · have hexp_zero : Tendsto (fun n : ℕ ↦ exp (-((n : ℝ) * (1 - p n)))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero (hp.mono fun n hn
      ↦ pow_nonneg hn.1 n) (hp.mono fun n hn ↦ ?_)
    have hle : p n ≤ exp (-(1 - p n)) := by simpa using add_one_le_exp (-(1 - p n))
    have hpow_le := pow_le_pow_left₀ hn.1 hle n; rwa [← exp_natCast_mul, mul_neg] at hpow_le

/-- Cumulative distribution Poisson-exponential equivalence when `0 < cdf ν x`. -/
theorem tendsto_cdf_pow_iff_tendsto_mul_one_sub_cdf {μ ν : Measure ℝ} (a b : ℕ → ℝ) {x : ℝ} (hx : 0
    < cdf ν x) : Tendsto (fun n : ℕ ↦ cdf μ (b n + a n * x) ^ n) atTop (𝓝 (cdf ν x)) ↔ Tendsto (fun
    n : ℕ ↦ (n : ℝ) * (1 - cdf μ (b n + a n * x))) atTop (𝓝 (-log (cdf ν x))) := by
  have hexp : exp (- -log (cdf ν x)) = cdf ν x := by rw [neg_neg, exp_log hx]
  simpa only [hexp] using tendsto_pow_exp_neg_iff_tendsto_mul_one_sub (τ := -log (cdf ν x))
    (Eventually.of_forall fun _ ↦ ⟨cdf_nonneg μ _, cdf_le_one μ _⟩)

/-- Cumulative distribution boundary Poisson-exponential equivalence when `cdf ν x = 0`. -/
theorem tendsto_cdf_pow_zero_iff_tendsto_mul_one_sub_cdf_atTop {μ ν : Measure ℝ} (a b : ℕ → ℝ) {x :
    ℝ} (hx : cdf ν x = 0) : Tendsto (fun n : ℕ ↦ cdf μ (b n + a n * x) ^ n) atTop (𝓝 (cdf ν x)) ↔
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - cdf μ (b n + a n * x))) atTop atTop := hx ▸
    tendsto_pow_zero_iff_tendsto_mul_one_sub_atTop (Eventually.of_forall fun _ ↦ ⟨cdf_nonneg μ _,
    cdf_le_one μ _⟩)

/-! ### 5. Monotone Multiplicative-Affine Functional Equation -/
private theorem additive_eq_mul_of_monotone_or_antitone {g : ℝ → ℝ} (hadd : ∀ x y : ℝ, g (x + y) = g
    x + g y) (hmono : Monotone g ∨ Antitone g) : ∀ x : ℝ, g x = g 1 * x := by
  have haux {h : ℝ → ℝ} (hh_add : ∀ x y : ℝ, h (x + y) = h x + h y) (hh_mono : Monotone h) (x : ℝ) :
      h x = h 1 * x := by
    have hh0 : h 0 = 0 := by have h0 := hh_add 0 0; rw [zero_add] at h0; linarith
    let f : ℝ →+ ℝ := ⟨⟨h, hh0⟩, hh_add⟩
    have hrat (q : ℚ) : h q = h 1 * q := by
      simpa [f, smul_eq_mul, mul_comm] using map_ratCast_smul f ℝ ℝ q 1
    have hh1 : 0 ≤ h 1 := hh0 ▸ hh_mono (zero_le_one' ℝ)
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    let δ := ε / (h 1 + 1); have hδ : 0 < δ := div_pos hε (by linarith)
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self x hδ)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ)
    have h1 := (hrat q₁).symm.trans_le (hh_mono hq₁_hi.le)
    have h2 := (hh_mono hq₂_lo.le).trans_eq (hrat q₂)
    have hd : (h 1 + 1) * δ = ε := mul_div_cancel₀ ε (by linarith)
    rw [Real.dist_eq, abs_le]; constructor <;> nlinarith
  exact hmono.elim (haux hadd) fun ha x ↦ by
    linarith [haux (h := fun y ↦ -g y) (fun u v ↦ by rw [hadd]; ring)
      (fun _ _ huv ↦ neg_le_neg (ha huv)) x]

private theorem rpow_sub_one_div_strictMonoOn {γ : ℝ} (hγ : γ ≠ 0) : StrictMonoOn (fun s : ℝ ↦ (s ^
    γ - 1) / γ) (Ioi 0) := fun x hx _ _ hxy ↦ by
  rcases lt_or_gt_of_ne hγ with hneg | hpos
  · exact (div_lt_div_right_of_neg hneg).mpr (by linarith [Real.rpow_lt_rpow_of_neg hx hxy hneg])
  · exact div_lt_div_of_pos_right (by linarith [Real.rpow_lt_rpow hx.le hxy hpos]) hpos

/-- Logarithmic branch (`A = 1`) of `ψ (t * s) = B t + ψ s` on `(0, ∞)` for monotone nonconstant
`ψ`. -/
theorem mul_affine_functional_eq_of_monotoneOn_const_scale {ψ B : ℝ → ℝ} (hmono : MonotoneOn ψ (Ioi
    0) ∨ AntitoneOn ψ (Ioi 0)) (hnonconst : ∃ s₁ ∈ Ioi (0 : ℝ), ∃ s₂ ∈ Ioi (0 : ℝ), ψ s₁ ≠ ψ s₂)
    (hfe : ∀ t > 0, ∀ s > 0, ψ (t * s) = B t + ψ s) : ∃! c : ℝ, c ≠ 0 ∧ (MonotoneOn ψ (Ioi 0) → 0 <
    c) ∧ (AntitoneOn ψ (Ioi 0) → c < 0) ∧ (∀ t > 0, B t = c * log t) ∧ ∀ s > 0, ψ s = ψ 1 + c * log
    s := by
  let g : ℝ → ℝ := fun x ↦ ψ (exp x) - ψ 1
  have hB (t : ℝ) (ht : 0 < t) : B t = ψ t - ψ 1 := by
    have h1 := hfe t ht 1 zero_lt_one; rw [mul_one] at h1; linarith
  have hg_eq := additive_eq_mul_of_monotone_or_antitone (g := g) (fun x y ↦ by
      dsimp only [g]; rw [exp_add, hfe _ (exp_pos x) _ (exp_pos y), hB _ (exp_pos x)]; ring)
    (hmono.imp (fun hm x y hxy ↦ sub_le_sub_right (hm (exp_pos x) (exp_pos y) (exp_le_exp.mpr hxy))
      _) (fun ha x y hxy ↦ sub_le_sub_right (ha (exp_pos x) (exp_pos y) (exp_le_exp.mpr hxy)) _))
  let c := g 1; have hψ_eq (s : ℝ) (hs : 0 < s) : ψ s = ψ 1 + c * log s := by
    have hlog := hg_eq (log s); dsimp only [g] at hlog; rw [exp_log hs] at hlog; linarith
  have hB_eq (t : ℝ) (ht : 0 < t) : B t = c * log t := by rw [hB t ht, hψ_eq t ht]; ring
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := hnonconst
    exact hne (by rw [hψ_eq s₁ hs₁, hψ_eq s₂ hs₂, hc0, zero_mul, zero_mul])
  have hψe : ψ (exp 1) = ψ 1 + c := by simpa using hψ_eq (exp 1) (exp_pos 1)
  have he1 : (1 : ℝ) ≤ exp 1 := (one_lt_exp_iff.mpr zero_lt_one).le
  refine ⟨c, ⟨hc_ne, fun hm ↦ lt_of_le_of_ne (by linarith [hm zero_lt_one (exp_pos 1) he1])
    hc_ne.symm, fun ha ↦ lt_of_le_of_ne (by linarith [ha zero_lt_one (exp_pos 1) he1]) hc_ne, hB_eq,
    hψ_eq⟩, fun c' ⟨_, _, _, hB', _⟩ ↦ ?_⟩
  have h1 := hB' (exp 1) (exp_pos 1); have h2 := hB_eq (exp 1) (exp_pos 1); simp at h1 h2; linarith

/-- Power branch (`∃ t₀ > 0, A t₀ ≠ 1`) of `ψ (t * s) = B t + A t * ψ s` on `(0, ∞)`. -/
theorem mul_affine_functional_eq_of_monotoneOn_nonconst_scale {ψ A B : ℝ → ℝ} (hmono : MonotoneOn ψ
    (Ioi 0) ∨ AntitoneOn ψ (Ioi 0)) (hnonconst : ∃ s₁ ∈ Ioi (0 : ℝ), ∃ s₂ ∈ Ioi (0 : ℝ), ψ s₁ ≠ ψ
    s₂) (hA_pos : ∀ t > 0, 0 < A t) (hfe : ∀ t > 0, ∀ s > 0, ψ (t * s) = B t + A t * ψ s) (hA_ne : ∃
    t₀ > 0, A t₀ ≠ 1) : ∃! p : ℝ × ℝ, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (MonotoneOn ψ (Ioi 0) → 0 < p.2) ∧
    (AntitoneOn ψ (Ioi 0) → p.2 < 0) ∧ (∀ t > 0, A t = t ^ p.1) ∧ (∀ t > 0, B t = ψ 1 * (1 - t ^
    p.1) + p.2 * (t ^ p.1 - 1) / p.1) ∧ ∀ s > 0, ψ s = ψ 1 + p.2 * (s ^ p.1 - 1) / p.1 := by
  let σ : ℝ → ℝ := fun u ↦ ψ u - ψ 1
  have hB (t : ℝ) (ht : 0 < t) : B t = ψ t - A t * ψ 1 := by
    have h1 := hfe t ht 1 zero_lt_one; rw [mul_one] at h1; linarith
  have hσ_fe (t s : ℝ) (ht : 0 < t) (hs : 0 < s) : σ (t * s) = σ t + A t * σ s := by
    dsimp only [σ]; rw [hfe t ht s hs, hB t ht]; ring
  obtain ⟨s₁, hs₁, s₂, hs₂, hψ_ne⟩ := hnonconst; obtain ⟨t₀, ht₀, hAt₀⟩ := hA_ne
  have hσ_diff_ne : σ s₂ - σ s₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hψ_ne (by dsimp [σ] at h; linarith)
  have hcomm (t s : ℝ) (ht : 0 < t) (hs : 0 < s) : (A t - 1) * σ s = σ t * (A s - 1) := by
    have h1 := hσ_fe t s ht hs; have h2 := hσ_fe s t hs ht; rw [mul_comm s t] at h2; linarith
  have hσ_t₀_ne : σ t₀ ≠ 0 := fun h0 ↦ hσ_diff_ne <| by
    have hs0 {s : ℝ} (hs : 0 < s) : σ s = 0 := (mul_eq_zero.mp (by rw [hcomm t₀ s ht₀ hs, h0,
      zero_mul])).resolve_left (sub_ne_zero.mpr hAt₀)
    rw [hs0 hs₂, hs0 hs₁, sub_zero]
  let k := σ t₀ / (A t₀ - 1); have hk_ne : k ≠ 0 := div_ne_zero hσ_t₀_ne (sub_ne_zero.mpr hAt₀)
  have hσ_eq_k (s : ℝ) (hs : 0 < s) : σ s = k * (A s - 1) := by
    have hc := hcomm t₀ s ht₀ hs; dsimp only [k]
    field_simp [sub_ne_zero.mpr hAt₀] at hc ⊢; linarith
  have hA_eq_σ (s : ℝ) (hs : 0 < s) : A s = 1 + k⁻¹ * σ s := by
    rw [hσ_eq_k s hs]; field_simp [hk_ne]; ring
  have hA_mul (t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) : A (t₁ * t₂) = A t₁ * A t₂ := by
    have hs := hσ_fe t₁ t₂ ht₁ ht₂
    rw [hσ_eq_k _ (mul_pos ht₁ ht₂), hσ_eq_k t₁ ht₁, hσ_eq_k t₂ ht₂] at hs
    exact mul_left_cancel₀ hk_ne (by linarith)
  have hA_mono : MonotoneOn A (Ioi 0) ∨ AntitoneOn A (Ioi 0) :=
    (le_or_gt 0 k⁻¹).elim
      (fun _ ↦ hmono.imp
        (fun hm _ hx _ hy h ↦ by rw [hA_eq_σ _ hx, hA_eq_σ _ hy]; nlinarith [hm hx hy h])
        fun ha _ hx _ hy h ↦ by rw [hA_eq_σ _ hx, hA_eq_σ _ hy]; nlinarith [ha hx hy h])
      fun _ ↦ hmono.symm.imp
        (fun ha _ hx _ hy h ↦ by rw [hA_eq_σ _ hx, hA_eq_σ _ hy]; nlinarith [ha hx hy h])
        fun hm _ hx _ hy h ↦ by rw [hA_eq_σ _ hx, hA_eq_σ _ hy]; nlinarith [hm hx hy h]
  let h : ℝ → ℝ := fun x ↦ log (A (exp x))
  have hh_eq := additive_eq_mul_of_monotone_or_antitone (g := h) (fun x y ↦ by
      dsimp only [h]; rw [exp_add, hA_mul _ _ (exp_pos x) (exp_pos y),
        log_mul (hA_pos _ (exp_pos x)).ne' (hA_pos _ (exp_pos y)).ne'])
    (hA_mono.imp (fun hm x y hxy ↦ log_le_log (hA_pos _ (exp_pos x)) (hm (exp_pos x) (exp_pos y)
      (exp_le_exp.mpr hxy))) (fun ha x y hxy ↦ log_le_log (hA_pos _ (exp_pos y)) (ha (exp_pos x)
      (exp_pos y) (exp_le_exp.mpr hxy))))
  let γ := h 1; have hA_rpow (t : ℝ) (ht : 0 < t) : A t = t ^ γ := by
    have hexp := congrArg exp (hh_eq (log t)); dsimp only [h] at hexp
    rw [exp_log ht, exp_log (hA_pos t ht)] at hexp; rwa [rpow_def_of_pos ht, mul_comm (log t) γ]
  have hγ_ne : γ ≠ 0 := fun hγ0 ↦ hAt₀ (by rw [hA_rpow t₀ ht₀, hγ0, rpow_zero])
  let c := k * γ; have hc_ne : c ≠ 0 := mul_ne_zero hk_ne hγ_ne
  have hψ_eq (s : ℝ) (hs : 0 < s) : ψ s = ψ 1 + c * (s ^ γ - 1) / γ := by
    have hσs := hσ_eq_k s hs; rw [hA_rpow s hs] at hσs; dsimp only [σ, c] at hσs ⊢
    field_simp [hγ_ne]; linarith
  have hB_eq (t : ℝ) (ht : 0 < t) : B t = ψ 1 * (1 - t ^ γ) + c * (t ^ γ - 1) / γ := by
    rw [hB t ht, hψ_eq t ht, hA_rpow t ht]; ring
  have hbase_pos : 0 < ((2 : ℝ) ^ γ - 1) / γ := by
    simpa using rpow_sub_one_div_strictMonoOn hγ_ne (zero_lt_one' ℝ) zero_lt_two one_lt_two
  have hψ2 : ψ 2 = ψ 1 + c * (((2 : ℝ) ^ γ - 1) / γ) := by
    rw [hψ_eq 2 zero_lt_two, mul_div_assoc]
  refine ⟨(γ, c), ⟨hγ_ne, hc_ne, fun hm ↦ lt_of_le_of_ne (nonneg_of_mul_nonneg_left
      (by have h := hm zero_lt_one zero_lt_two one_lt_two.le; linarith) hbase_pos) hc_ne.symm,
    fun ha ↦ lt_of_le_of_ne (nonpos_of_mul_nonpos_left
      (by have h := ha zero_lt_one zero_lt_two one_lt_two.le; linarith) hbase_pos) hc_ne,
    hA_rpow, hB_eq, hψ_eq⟩, fun ⟨γ', c'⟩ ⟨_, _, _, _, hA', _, hψ'⟩ ↦ ?_⟩
  have hγ_eq : γ' = γ := exp_injective <| by
    have he := hA' (exp 1) (exp_pos 1)
    simpa [hA_rpow (exp 1) (exp_pos 1), rpow_def_of_pos (exp_pos 1)] using he.symm
  subst hγ_eq; have h2 := hψ' 2 zero_lt_two; rw [hψ2, mul_div_assoc] at h2
  exact Prod.ext rfl (mul_right_cancel₀ hbase_pos.ne' (by linarith))

/-- Dichotomy for monotone nonconstant `ψ` satisfying `ψ (t * s) = B t + A t * ψ s` (`A > 0`). -/
theorem mul_affine_functional_eq_of_monotoneOn {ψ A B : ℝ → ℝ} (hmono : MonotoneOn ψ (Ioi 0) ∨
    AntitoneOn ψ (Ioi 0)) (hnonconst : ∃ s₁ ∈ Ioi (0 : ℝ), ∃ s₂ ∈ Ioi (0 : ℝ), ψ s₁ ≠ ψ s₂) (hA_pos
    : ∀ t > 0, 0 < A t) (hfe : ∀ t > 0, ∀ s > 0, ψ (t * s) = B t + A t * ψ s) : Xor ((∀ t > 0, A t =
    1) ∧ ∃! c : ℝ, c ≠ 0 ∧ (MonotoneOn ψ (Ioi 0) → 0 < c) ∧ (AntitoneOn ψ (Ioi 0) → c < 0) ∧ (∀ t >
    0, B t = c * log t) ∧ ∀ s > 0, ψ s = ψ 1 + c * log s) ((∃ t > 0, A t ≠ 1) ∧ ∃! p : ℝ × ℝ, p.1 ≠
    0 ∧ p.2 ≠ 0 ∧ (MonotoneOn ψ (Ioi 0) → 0 < p.2) ∧ (AntitoneOn ψ (Ioi 0) → p.2 < 0) ∧ (∀ t > 0, A
    t = t ^ p.1) ∧ (∀ t > 0, B t = ψ 1 * (1 - t ^ p.1) + p.2 * (t ^ p.1 - 1) / p.1) ∧ ∀ s > 0, ψ s =
    ψ 1 + p.2 * (s ^ p.1 - 1) / p.1) := by
  by_cases hA1 : ∀ t > 0, A t = 1
  · refine Or.inl ⟨⟨hA1, mul_affine_functional_eq_of_monotoneOn_const_scale hmono hnonconst ?_⟩,
      fun ⟨⟨t, ht, hne⟩, _⟩ ↦ hne (hA1 t ht)⟩
    intro t ht s hs; rw [hfe t ht s hs, hA1 t ht, one_mul]
  · push Not at hA1
    exact Or.inr ⟨⟨hA1,
      mul_affine_functional_eq_of_monotoneOn_nonconst_scale hmono hnonconst hA_pos hfe hA1⟩,
      fun ⟨hall, _⟩ ↦ by obtain ⟨t, ht, hne⟩ := hA1; exact hne (hall t ht)⟩

/-! ### 6. Fisher–Tippett–Gnedenko Classification -/
private theorem mul_affine_ext_of_nat {ψ : ℝ → ℝ} (hmono : MonotoneOn ψ (Ioi 0)) (hleft : ∀ t > 0,
    ContinuousWithinAt ψ (Iio t) t) (hnonconst : ∃ s₁ ∈ Ioi (0 : ℝ), ∃ s₂ ∈ Ioi (0 : ℝ), ψ s₁ ≠ ψ
    s₂) {a b : ℕ → ℝ} (ha : ∀ n : ℕ, 0 < n → 0 < a n) (hnat : ∀ n : ℕ, 0 < n → ∀ s > 0, ψ ((n : ℝ) *
    s) = b n + a n * ψ s) : ∃ A B : ℝ → ℝ, (∀ t > 0, 0 < A t) ∧ ∀ t > 0, ∀ s > 0, ψ (t * s) = B t +
    A t * ψ s := by
  have hrat (q : ℚ) (hq : 0 < q) (s : ℝ) (hs : 0 < s) : ψ ((q : ℝ) * s) =
      (b q.num.natAbs - b q.den) / a q.den + (a q.num.natAbs / a q.den) * ψ s := by
    have h1 := hnat q.num.natAbs (Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne') s hs
    have h2 := hnat q.den q.den_pos ((q : ℝ) * s) (mul_pos (Rat.cast_pos.mpr hq) hs)
    have hmul : (q.den : ℝ) * ((q : ℝ) * s) = (q.num.natAbs : ℝ) * s := by
      have hnum : (q.num : ℝ) = (q.num.natAbs : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le]
      rw [Rat.cast_def, hnum]; field_simp [Nat.cast_ne_zero.mpr q.den_pos.ne']
    rw [hmul, h1] at h2; field_simp [(ha q.den q.den_pos).ne']; linarith
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hnonconst
  obtain ⟨v₁, hv₁, v₂, hv₂, hv_lt, hψv_lt⟩ :
      ∃ v₁ ∈ Ioi (0 : ℝ), ∃ v₂ ∈ Ioi (0 : ℝ), v₁ < v₂ ∧ ψ v₁ < ψ v₂ := by
    rcases lt_trichotomy u₁ u₂ with h | rfl | h
    · exact ⟨u₁, hu₁, u₂, hu₂, h, lt_of_le_of_ne (hmono hu₁ hu₂ h.le) hne⟩
    · exact (hne rfl).elim
    · exact ⟨u₂, hu₂, u₁, hu₁, h, lt_of_le_of_ne (hmono hu₂ hu₁ h.le) hne.symm⟩
  have hrat_rel (q : ℚ) (hq : 0 < q) (s : ℝ) (hs : 0 < s) : ψ ((q : ℝ) * s) = ψ ((q : ℝ) * v₁) +
      ((ψ ((q : ℝ) * v₂) - ψ ((q : ℝ) * v₁)) / (ψ v₂ - ψ v₁)) * (ψ s - ψ v₁) := by
    rw [hrat q hq s hs, hrat q hq v₁ hv₁, hrat q hq v₂ hv₂]
    field_simp [(sub_pos.mpr hψv_lt).ne']; ring
  let A : ℝ → ℝ := fun t ↦ (ψ (t * v₂) - ψ (t * v₁)) / (ψ v₂ - ψ v₁)
  let B : ℝ → ℝ := fun t ↦ ψ (t * v₁) - A t * ψ v₁
  have hfe_all (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : 0 < s) : ψ (t * s) = B t + A t * ψ s := by
    choose q hq_lo hq_hi using fun k : ℕ ↦ exists_rat_btwn (max_lt (half_lt_self ht) (sub_lt_self t
      (inv_pos.mpr (by positivity : (0 : ℝ) < k + 1))))
    have hq_pos (k : ℕ) : 0 < q k := Rat.cast_pos.mp ((half_pos ht).trans ((le_max_left _
      _).trans_lt (hq_lo k)))
    have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝 t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds (fun k ↦ ((le_max_right
        _ _).trans_lt (hq_lo k)).le) (fun k ↦ (hq_hi k).le)
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    have hlim_u {u : ℝ} (hu : 0 < u) : Tendsto (fun k ↦ ψ ((q k : ℝ) * u)) atTop (𝓝 (ψ (t * u))) :=
      (hleft (t * u) (mul_pos ht hu)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hq_lim.mul_const u,
      Eventually.of_forall fun k ↦ mul_lt_mul_of_pos_right (hq_hi k) hu⟩)
    have hrhs_lim : Tendsto (fun k ↦ ψ ((q k : ℝ) * v₁) +
          ((ψ ((q k : ℝ) * v₂) - ψ ((q k : ℝ) * v₁)) / (ψ v₂ - ψ v₁)) * (ψ s - ψ v₁))
        atTop (𝓝 (B t + A t * ψ s)) := by
      have h := (hlim_u hv₁).add ((((hlim_u hv₂).sub (hlim_u hv₁)).div_const (ψ v₂ - ψ
        v₁)).mul_const (ψ s - ψ v₁))
      rwa [show ψ (t * v₁) + ((ψ (t * v₂) - ψ (t * v₁)) / (ψ v₂ - ψ v₁)) * (ψ s - ψ v₁) =
        B t + A t * ψ s by dsimp only [A, B]; ring] at h
    exact tendsto_nhds_unique (hlim_u hs) ((funext fun k ↦ hrat_rel (q k) (hq_pos k) s hs) ▸
      hrhs_lim)
  refine ⟨A, B, fun t ht ↦ lt_of_le_of_ne (div_nonneg (sub_nonneg.mpr (hmono (mul_pos ht hv₁)
    (mul_pos ht hv₂) (mul_le_mul_of_nonneg_left hv_lt.le ht.le))) (sub_nonneg.mpr hψv_lt.le)) fun h0
    ↦ ?_, hfe_all⟩; have h1 := hfe_all t ht (t⁻¹ * v₁) (mul_pos (inv_pos.mpr ht) hv₁)
  have h2 := hfe_all t ht (t⁻¹ * v₂) (mul_pos (inv_pos.mpr ht) hv₂)
  rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, ← h0, zero_mul, add_zero] at h1 h2
  exact hψv_lt.ne (h1.trans h2.symm)

private noncomputable def maxStableNorm (ν : Measure ℝ) [IsMaxStable ν] (n : ℕ) : ℝ × ℝ :=
  if hn : 0 < n then
    let ha := Classical.choose_spec (IsMaxStable.exists_pos_affine_cdf_pow (μ := ν) n hn)
    (Classical.choose (IsMaxStable.exists_pos_affine_cdf_pow (μ := ν) n hn), Classical.choose ha.2)
  else (1, 0)

private theorem maxStableNorm_spec (ν : Measure ℝ) [IsMaxStable ν] {n : ℕ} (hn : 0 < n) : 0 <
    (maxStableNorm ν n).1 ∧ ∀ x : ℝ, cdf ν ((maxStableNorm ν n).2 + (maxStableNorm ν n).1 * x) ^ n =
    cdf ν x := by
  dsimp only [maxStableNorm]; rw [dite_eq_left hn]
  exact ⟨(Classical.choose_spec (IsMaxStable.exists_pos_affine_cdf_pow (μ := ν) n hn)).1,
    Classical.choose_spec (Classical.choose_spec (IsMaxStable.exists_pos_affine_cdf_pow (μ := ν) n
    hn)).2⟩

/-- Every max-stable law belongs to its own maximum domain of attraction. -/
theorem IsMaxStable.inMaxDomainOfAttraction_self (ν : Measure ℝ) [hν : IsMaxStable ν] :
    InMaxDomainOfAttraction ν ν := by
  let _ : IsProbabilityMeasure ν := hν.toIsProbabilityMeasure
  exact ⟨fun n ↦ (maxStableNorm ν n).1, fun n ↦ (maxStableNorm ν n).2, inferInstance, inferInstance,
    fun _ hn ↦ (maxStableNorm_spec ν hn).1, fun x _ ↦ tendsto_const_nhds.congr'
    ((eventually_gt_atTop 0).mono fun _ hn ↦ ((maxStableNorm_spec ν hn).2 x).symm)⟩

/-- For `[IsNonDegenerateLaw ν]`, `IsMaxStable ν ↔ ∃ μ, InMaxDomainOfAttraction μ ν`. -/
theorem isMaxStable_iff_exists_inMaxDomainOfAttraction {ν : Measure ℝ} [hν : IsNonDegenerateLaw ν] :
    IsMaxStable ν ↔ ∃ μ : Measure ℝ, InMaxDomainOfAttraction μ ν := by
  refine ⟨fun hms ↦ ⟨ν, hms.inMaxDomainOfAttraction_self⟩, fun ⟨μ, a, b, hdoa⟩ ↦ ?_⟩
  let _ : IsProbabilityMeasure μ := hdoa.1
  let _ : IsProbabilityMeasure ν := hν.toIsProbabilityMeasure
  refine isMaxStable_iff.mpr ⟨hν, fun k hk ↦ ?_⟩
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk; let Fk : ℝ → ℝ := fun x ↦ (cdf ν x) ^ ((k : ℝ)⁻¹)
  have hrpow_cont {y : ℝ} := ContinuousAt.rpow_const (continuousAt_id (x := y)) (Or.inr (inv_pos.mpr
    hkR).le)
  have hFk_bot : Tendsto Fk atBot (𝓝 0) := by
    have h := hrpow_cont.tendsto.comp (tendsto_cdf_atBot ν)
    rwa [id_eq, zero_rpow (inv_pos.mpr hkR).ne'] at h
  have hFk_top : Tendsto Fk atTop (𝓝 1) := by
    have h := hrpow_cont.tendsto.comp (tendsto_cdf_atTop ν); rwa [id_eq, one_rpow] at h
  let S : StieltjesFunction ℝ := ⟨Fk, fun x _ hxy ↦ Real.rpow_le_rpow (cdf_nonneg ν x) (monotone_cdf
    ν hxy) (inv_nonneg.mpr hkR.le), fun x ↦ hrpow_cont.comp_continuousWithinAt ((cdf
    ν).right_continuous x)⟩
  let hνk_prob : IsProbabilityMeasure S.measure := ⟨by simpa using S.measure_univ hFk_bot hFk_top⟩
  have hcdf_νk (x : ℝ) : cdf S.measure x = (cdf ν x) ^ ((k : ℝ)⁻¹) :=
    congrFun (congrArg StieltjesFunction.toFun (cdf_measure_stieltjesFunction S hFk_bot hFk_top)) x
  obtain ⟨x₀, hx₀_0, hx₀_1⟩ := (isNonDegenerateLaw_iff_exists_cdf_mem_Ioo (μ := ν)).mp hν
  have hνk_nd : IsNonDegenerateLaw S.measure := isNonDegenerateLaw_iff_exists_cdf_mem_Ioo.mpr ⟨x₀,
    hcdf_νk x₀ ▸ rpow_pos_of_pos hx₀_0 _, hcdf_νk x₀ ▸ Real.rpow_lt_one hx₀_0.le hx₀_1 (inv_pos.mpr
    hkR)⟩
  have ha1 (n : ℕ) : 0 < a (n + 1) := hdoa.2.2.1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n)); have
    hak (n : ℕ) : 0 < a ((n + 1) * k) := hdoa.2.2.1 ((n + 1) * k) (Nat.mul_pos (Nat.succ_pos n) hk)
  let ρk : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨((Measure.pi fun _ : Fin (n + 1) ↦ μ).map (fun y ↦
    Finset.univ.sup' Finset.univ_nonempty y)).map (fun x ↦ (x - b ((n + 1) * k)) / a ((n + 1) * k)),
    inferInstance⟩
  let νkP : ProbabilityMeasure ℝ := ⟨S.measure, hνk_prob⟩
  have hlim₂ : Tendsto ρk atTop (𝓝 νkP) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_cdf_of_dense (dense_continuousAt_cdf ν) fun x hx ↦
      ?_
    have hmul_top : Tendsto (fun n : ℕ ↦ (n + 1) * k) atTop atTop := tendsto_atTop.mpr fun m ↦
      (eventually_ge_atTop m).mono fun n hn ↦ by nlinarith
    have hsubseq : Tendsto (fun n : ℕ ↦ (cdf μ (b ((n + 1) * k) + a ((n + 1) * k) * x) ^ (n + 1)) ^
      k) atTop (𝓝 (cdf ν x)) := ((hdoa.2.2.2 x hx).comp hmul_top).congr fun n ↦ by simp only
      [Function.comp_apply, pow_mul]
    rw [show cdf (νkP : Measure ℝ) x = (cdf ν x) ^ ((k : ℝ)⁻¹) from hcdf_νk x]
    refine (hrpow_cont.tendsto.comp hsubseq).congr fun n ↦ ?_
    change ((cdf μ (b ((n + 1) * k) + a ((n + 1) * k) * x) ^ (n + 1)) ^ k) ^ ((k : ℝ)⁻¹) = cdf
      (((Measure.pi _).map _).map _) x
    rw [← rpow_natCast _ k, ← rpow_mul (pow_nonneg (cdf_nonneg μ _) _), mul_inv_cancel₀ hkR.ne',
      rpow_one, cdf_map_sub_div_of_pos _ (hak n), cdf_map_max_pi]
  let νP : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  let _ : IsNonDegenerateLaw νP.toMeasure := hν; let _ : IsNonDegenerateLaw νkP.toMeasure := hνk_nd
  obtain ⟨⟨αk, βk⟩, ⟨hαk, _, _, heq⟩, _⟩ := existsUnique_tendsto_ratio_of_tendsto_map_sub_div (ν :=
    νP) (ν' := νkP) ha1 hak (tendsto_map_blockMax_of_along hdoa) hlim₂
  refine ⟨αk, hαk, βk, fun x ↦ ?_⟩
  have hcdf_eq : cdf S.measure x = cdf (ν.map (fun y ↦ (y - βk) / αk)) x :=
    congrFun (congrArg (fun ρ : Measure ℝ ↦ (cdf ρ : ℝ → ℝ)) heq) x
  rw [hcdf_νk, cdf_map_sub_div_of_pos ν hαk] at hcdf_eq
  refine (congrArg (· ^ k) hcdf_eq.symm).trans ?_
  rw [← rpow_natCast _ k, ← rpow_mul (cdf_nonneg ν x), inv_mul_cancel₀ hkR.ne', rpow_one]

/-- Every generalized extreme-value law with positive scale `0 < s` is max-stable. -/
theorem isMaxStable_generalizedExtremeValueMeasure {s : ℝ} (hs : 0 < s) (m ξ : ℝ) : IsMaxStable
    (generalizedExtremeValueMeasure m s ξ) := by
  let _ := isNonDegenerateLaw_generalizedExtremeValueMeasure hs m ξ
  refine isMaxStable_iff_map_max_pi.mpr fun n _ ↦ ?_
  have ha : 0 < (Fintype.card (Fin n) : ℝ) ^ ξ :=
    rpow_pos_of_pos (by rw [Fintype.card_fin]; exact Nat.cast_pos.mpr (NeZero.pos n)) ξ
  let b : ℝ := if ξ = 0 then s * log (Fintype.card (Fin n)) else m * (1 - (Fintype.card (Fin n) : ℝ)
    ^ ξ) + s * ((Fintype.card (Fin n) : ℝ) ^ ξ - 1) / ξ
  refine ⟨(Fintype.card (Fin n) : ℝ) ^ ξ, ha, b, ?_⟩
  rw [map_max_pi_generalizedExtremeValueMeasure (ι := Fin n),
    map_affine_generalizedExtremeValueMeasure ha b m s ξ]
  congr 1; · dsimp only [b]; split_ifs with hξ; · subst hξ; simp only [rpow_zero]; ring
             · ring
  · ring

/-- Every Dirac measure `Measure.dirac c` on `ℝ` fails `IsMaxStable`. -/
theorem not_isMaxStable_dirac (c : ℝ) : ¬ IsMaxStable (Measure.dirac c) := fun h ↦
    not_isNonDegenerateLaw_dirac c h.toIsNonDegenerateLaw

/-- Non-vacuity witness for `IsMaxStable`. -/
theorem exists_isMaxStable : ∃ ν : Measure ℝ, IsMaxStable ν := ⟨generalizedExtremeValueMeasure 0 1
    0, isMaxStable_generalizedExtremeValueMeasure zero_lt_one 0 0⟩

/-- Non-tautology witness for `IsMaxStable` among Borel probability measures on `ℝ`. -/
theorem exists_isProbabilityMeasure_not_isMaxStable : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ¬
    IsMaxStable ν := ⟨Measure.dirac 0, inferInstance, not_isMaxStable_dirac 0⟩

/-- `IsMaxStable ν ↔ ∃ m s ξ, 0 < s ∧ ν = generalizedExtremeValueMeasure m s ξ`. -/
theorem isMaxStable_iff_exists_generalizedExtremeValueMeasure {ν : Measure ℝ} : IsMaxStable ν ↔ ∃ m
    s ξ : ℝ, 0 < s ∧ ν = generalizedExtremeValueMeasure m s ξ := by
  refine ⟨fun hms ↦ ?_, fun ⟨m, s, ξ, hs, hν_eq⟩ ↦ hν_eq ▸
    isMaxStable_generalizedExtremeValueMeasure hs m ξ⟩
  let _ : IsNonDegenerateLaw ν := hms.toIsNonDegenerateLaw
  let _ : IsProbabilityMeasure ν := inferInstance; let φ : ℝ → ℝ := fun t ↦ exp (-t⁻¹)
  have hφ_mem {t : ℝ} (ht : 0 < t) : φ t ∈ Ioo (0 : ℝ) 1 := ⟨exp_pos _, exp_lt_one_iff.mpr
    (neg_neg_of_pos (inv_pos.mpr ht))⟩; have hφ_sm : StrictMonoOn φ (Ioi 0) := fun _ ht₁ _ _ hlt ↦
    exp_lt_exp.mpr (neg_lt_neg (inv_strictAnti₀ ht₁ hlt)); let ψ : ℝ → ℝ := fun t ↦ ν.quantile (φ t)
  have hψ_mono : MonotoneOn ψ (Ioi 0) := fun t₁ ht₁ t₂ ht₂ hle ↦ (eq_or_lt_of_le hle).elim (fun h ↦
    h ▸ le_rfl) fun hlt ↦ Measure.monotoneOn_quantile ν (hφ_mem ht₁) (hφ_mem ht₂) (hφ_sm ht₁ ht₂
    hlt).le
  have hψ_leftCont (t : ℝ) (ht : 0 < t) : ContinuousWithinAt ψ (Iio t) t := by
    rw [ContinuousWithinAt, (nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Ioi_mem_nhds ht))).symm]
    exact (Measure.continuousWithinAt_Iio_quantile ν (hφ_mem ht).2).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨(continuous_exp.continuousAt.comp (continuousAt_inv₀
      ht.ne').neg).continuousWithinAt, eventually_mem_nhdsWithin.mono fun y hy ↦ hφ_sm hy.2 ht
      hy.1⟩)
  have hq_ψ {u : ℝ} (hu : u ∈ Ioo 0 1) : ν.quantile u = ψ (-log u)⁻¹ := by
    dsimp only [ψ, φ]; rw [inv_inv, neg_neg, exp_log hu.1]
  have hψ_nonconst : ∃ s₁ ∈ Ioi (0 : ℝ), ∃ s₂ ∈ Ioi (0 : ℝ), ψ s₁ ≠ ψ s₂ := by
    obtain ⟨u₁, hu₁, u₂, hu₂, _, hqlt⟩ := (isNonDegenerateLaw_iff_exists_quantile_lt (μ := ν)).mp
      inferInstance
    exact ⟨(-log u₁)⁻¹, inv_pos.mpr (neg_pos.mpr (log_neg hu₁.1 hu₁.2)),
      (-log u₂)⁻¹, inv_pos.mpr (neg_pos.mpr (log_neg hu₂.1 hu₂.2)),
      by rw [← hq_ψ hu₁, ← hq_ψ hu₂]; exact hqlt.ne⟩
  have hψ_nat (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 < s) :
      ψ ((n : ℝ) * s) = (maxStableNorm ν n).2 + (maxStableNorm ν n).1 * ψ s := by
    obtain ⟨ha, hpow⟩ := maxStableNorm_spec ν hn; have hns := mul_pos (Nat.cast_pos.mpr hn) hs
    rw [← quantile_map_affine_pos ha (hφ_mem hs).1 (hφ_mem hs).2]
    refine eq_of_forall_ge_iff fun y ↦ ?_
    rw [Measure.quantile_le_iff _ (hφ_mem hns).1 (hφ_mem hns).2,
      Measure.quantile_le_iff _ (hφ_mem hs).1 (hφ_mem hs).2, cdf_map_affine_of_pos ha,
      ← hpow ((y - (maxStableNorm ν n).2) / (maxStableNorm ν n).1),
      mul_div_cancel₀ _ ha.ne', add_sub_cancel, show φ s = φ ((n : ℝ) * s) ^ n by
        dsimp [φ]; rw [← exp_natCast_mul]; congr 1; field_simp [Nat.cast_ne_zero.mpr hn.ne',
          hs.ne']]
    exact ⟨fun h ↦ pow_le_pow_left₀ (hφ_mem hns).1.le h n,
      le_of_pow_le_pow_left₀ hn.ne' (cdf_nonneg ν y)⟩
  obtain ⟨A, B, hA_pos, hfe⟩ := mul_affine_ext_of_nat hψ_mono hψ_leftCont hψ_nonconst (fun _ hn ↦
    (maxStableNorm_spec ν hn).1) hψ_nat
  have hgev_eq (s ξ : ℝ) (hs : 0 < s) (hmatch : ∀ u ∈ Ioo (0 : ℝ) 1,
        ν.quantile u = (generalizedExtremeValueMeasure (ψ 1) s ξ).quantile u) :
      ν = generalizedExtremeValueMeasure (ψ 1) s ξ := by
    let _ := isProbabilityMeasure_generalizedExtremeValueMeasure hs (ψ 1) ξ
    rw [← Measure.map_quantile_volume_Ioo ν, ← Measure.map_quantile_volume_Ioo
      (generalizedExtremeValueMeasure (ψ 1) s ξ)]
    exact Measure.map_congr ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hmatch))
  rcases mul_affine_functional_eq_of_monotoneOn (Or.inl hψ_mono) hψ_nonconst hA_pos hfe with
    ⟨⟨_, ⟨s, ⟨_, hc_pos, _, _, hψ_eq⟩, _⟩⟩, _⟩ |
    ⟨⟨_, ⟨⟨ξ, s⟩, ⟨hξ_ne, _, hs_pos, _, _, _, hψ_eq⟩, _⟩⟩, _⟩
  · refine ⟨ψ 1, s, 0, hc_pos hψ_mono, hgev_eq s 0 (hc_pos hψ_mono) fun u hu ↦ ?_⟩
    rw [hq_ψ hu, hψ_eq _ (inv_pos.mpr (neg_pos.mpr (log_neg hu.1 hu.2))),
      quantile_generalizedExtremeValueMeasure (ψ 1) 0 (hc_pos hψ_mono) hu, ite_eq_left rfl, log_inv,
      mul_neg, sub_eq_add_neg]
  · refine ⟨ψ 1, s, ξ, hs_pos hψ_mono, hgev_eq s ξ (hs_pos hψ_mono) fun u hu ↦ ?_⟩
    have hlog_pos : 0 < -log u := neg_pos.mpr (log_neg hu.1 hu.2)
    rw [hq_ψ hu, hψ_eq _ (inv_pos.mpr hlog_pos), quantile_generalizedExtremeValueMeasure (ψ 1) ξ
      (hs_pos hψ_mono) hu, ite_eq_right hξ_ne, inv_rpow hlog_pos.le, ← rpow_neg hlog_pos.le]

/-- Parameter uniqueness for positive-scale generalized extreme-value laws. -/
theorem eq_of_generalizedExtremeValueMeasure_eq {m₁ s₁ ξ₁ m₂ s₂ ξ₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 <
    s₂) (heq : generalizedExtremeValueMeasure m₁ s₁ ξ₁ = generalizedExtremeValueMeasure m₂ s₂ ξ₂) :
    m₁ = m₂ ∧ s₁ = s₂ ∧ ξ₁ = ξ₂ := by
  let g : ℝ → ℝ → ℝ := fun ξ w ↦ if ξ = 0 then -log w else (w ^ (-ξ) - 1) / ξ
  have hq_eval {m s ξ w : ℝ} (hs : 0 < s) (hw : 0 < w) :
      (generalizedExtremeValueMeasure m s ξ).quantile (exp (-w)) = m + s * g ξ w := by
    have hmem : exp (-w) ∈ Ioo (0 : ℝ) 1 := ⟨exp_pos _, exp_lt_one_iff.mpr (neg_neg_of_pos hw)⟩
    rw [quantile_generalizedExtremeValueMeasure m ξ hs hmem, log_exp, neg_neg]
    dsimp only [g]; split_ifs <;> ring
  have hg_one (ξ : ℝ) : g ξ 1 = 0 := by dsimp only [g]; split_ifs <;> simp
  have hq_eq (w : ℝ) : (generalizedExtremeValueMeasure m₁ s₁ ξ₁).quantile (exp (-w)) =
    (generalizedExtremeValueMeasure m₂ s₂ ξ₂).quantile (exp (-w)) := by rw [heq]
  have hm_eq : m₁ = m₂ := by
    have h := hq_eq 1; rw [hq_eval hs₁ one_pos, hq_eval hs₂ one_pos, hg_one, hg_one] at h; linarith
  subst hm_eq; have hg_pos {ξ : ℝ} : 0 < g ξ (2 : ℝ)⁻¹ := by
    dsimp only [g]; split_ifs with hξ
    · rw [log_inv, neg_neg]; exact log_pos one_lt_two
    · rw [inv_rpow zero_le_two, ← rpow_neg zero_le_two, neg_neg]
      simpa using rpow_sub_one_div_strictMonoOn hξ (zero_lt_one' ℝ) zero_lt_two one_lt_two
  have hg_ratio (ξ : ℝ) : g ξ (2 : ℝ)⁻¹ / (-g ξ 2) = (2 : ℝ) ^ ξ := by
    dsimp only [g]; split_ifs with hξ
    · subst hξ; rw [log_inv, neg_neg, div_self (log_pos one_lt_two).ne', rpow_zero]
    · rw [inv_rpow zero_le_two, ← rpow_neg zero_le_two, neg_neg, rpow_neg zero_le_two ξ]
      have hden_ne : 1 - (2 : ℝ) ^ ξ ≠ 0 := fun h0 ↦
        (mul_ne_zero (log_pos one_lt_two).ne' hξ) <| exp_injective <| by
          rw [← rpow_def_of_pos zero_lt_two, exp_zero]; linarith
      field_simp [hξ, (rpow_pos_of_pos zero_lt_two ξ).ne', hden_ne]; ring
  have hsg {w : ℝ} (hw : 0 < w) : s₁ * g ξ₁ w = s₂ * g ξ₂ w := by
    have h := hq_eq w; rw [hq_eval hs₁ hw, hq_eval hs₂ hw] at h; linarith
  have hratio_eq : (2 : ℝ) ^ ξ₁ = (2 : ℝ) ^ ξ₂ := by
    rw [← hg_ratio ξ₁, ← hg_ratio ξ₂, ← mul_div_mul_left (g ξ₁ _) _ hs₁.ne',
      ← mul_div_mul_left (g ξ₂ _) _ hs₂.ne', hsg (inv_pos.mpr zero_lt_two), mul_neg, mul_neg,
      hsg zero_lt_two]
  have hξ_eq : ξ₁ = ξ₂ := mul_left_cancel₀ (log_pos one_lt_two).ne' <| exp_injective <| by
    simpa only [rpow_def_of_pos zero_lt_two] using hratio_eq
  subst hξ_eq; exact ⟨rfl, mul_right_cancel₀ hg_pos.ne' (hsg (inv_pos.mpr zero_lt_two)), rfl⟩

/-- Positive-scale GEV laws have the same positive affine type iff `ξ₁ = ξ₂`. -/
theorem samePosAffineType_generalizedExtremeValueMeasure_iff {m₁ s₁ ξ₁ m₂ s₂ ξ₂ : ℝ} (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) : SamePosAffineType (generalizedExtremeValueMeasure m₁ s₁ ξ₁)
    (generalizedExtremeValueMeasure m₂ s₂ ξ₂) ↔ ξ₁ = ξ₂ := by
  refine ⟨fun ⟨a, ha, b, hmap⟩ ↦ ?_, fun hξ ↦ ?_⟩
  · rw [map_affine_generalizedExtremeValueMeasure ha b m₁ s₁ ξ₁] at hmap
    exact (eq_of_generalizedExtremeValueMeasure_eq (mul_pos ha hs₁) hs₂ hmap).2.2
  · subst hξ; refine ⟨s₂ / s₁, div_pos hs₂ hs₁, m₂ - (s₂ / s₁) * m₁, ?_⟩
    rw [map_affine_generalizedExtremeValueMeasure (div_pos hs₂ hs₁)]; congr 1; · ring
    · exact div_mul_cancel₀ s₂ hs₁.ne'

/-- Extremal types theorem: every non-degenerate maximum-domain limit `ν` is a unique GEV law. -/
theorem exists_unique_generalizedExtremeValueMeasure_of_inMaxDomainOfAttraction {μ ν : Measure ℝ}
    [IsNonDegenerateLaw ν] (h : InMaxDomainOfAttraction μ ν) : ∃! p : (ℝ × ℝ) × ℝ, 0 < p.1.2 ∧ ν =
    generalizedExtremeValueMeasure p.1.1 p.1.2 p.2 := by
  obtain ⟨m, s, ξ, hs, rfl⟩ := isMaxStable_iff_exists_generalizedExtremeValueMeasure.mp
    (isMaxStable_iff_exists_inMaxDomainOfAttraction.mpr ⟨μ, h⟩)
  refine ⟨((m, s), ξ), ⟨hs, rfl⟩, ?_⟩; rintro ⟨⟨m', s'⟩, ξ'⟩ ⟨hs', heq⟩
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_generalizedExtremeValueMeasure_eq hs hs' heq; rfl

end ProbabilityTheory
