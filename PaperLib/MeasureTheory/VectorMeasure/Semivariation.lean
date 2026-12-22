module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Semivariation
public import TauCeti.MeasureTheory.VectorMeasure.Operations

import Mathlib.Analysis.Normed.Module.HahnBanach

import all Mathlib.MeasureTheory.VectorMeasure.Variation.Semivariation

/-!
# Calculus of Semivariation for Vector Measures

This module develops the algebraic and analytic calculus of the semivariation of a countably
additive vector measure, proves the Bartle–Dunford–Schwartz subset norm sandwich, and establishes
countable subadditivity and sequential continuity of semivariation at $\emptyset$.

Given a measurable space $X$ and a real normed space $E$, Mathlib defines
`MeasureTheory.VectorMeasure.semivariation` of $\mu: \Sigma \to E$ on $s \subseteq X$ as
$\sup_{\lVert \ell \rVert \le 1} |\ell \circ \mu|(s) \in [0, \infty]$ (accessed here via
`import all` and exported through `MeasureTheory.VectorMeasure.semivariation_def`). Building on
Mathlib and `TauCeti` vector-measure operations, we establish:

1. **Elementary semivariation identities and operations**: evaluation at $\emptyset$, zero and
   negated measures, subadditivity, real scalar homogeneity, operator-norm bounds under
   `MeasureTheory.VectorMeasure.mapRangeL`, measurable restriction and Dirac formulas, global
   finiteness on arbitrary sets, and collapse to total variation on `MeasureTheory.SignedMeasure`.
2. **Subset norm sandwich, countable subadditivity, and continuity at $\emptyset$**: the
   Bartle–Dunford–Schwartz bounds
   $\sup_{t \subseteq s,\, t \in \Sigma} \lVert \mu(t) \rVert_e \le
   \lVert \mu \rVert_{\mathrm{sv}}(s) \le
   2 \sup_{t \subseteq s,\, t \in \Sigma} \lVert \mu(t) \rVert_e$
   for measurable $s$, nullity criteria, countable subadditivity over countable unions, and
   convergence $\lVert \mu \rVert_{\mathrm{sv}}(S_n) \to 0$ along $S_n \downarrow \emptyset$.

## Main declarations

- `MeasureTheory.VectorMeasure.semivariation_def`, `MeasureTheory.VectorMeasure.semivariation_smul`,
  `MeasureTheory.VectorMeasure.semivariation_mapRangeL_le`,
  `MeasureTheory.VectorMeasure.semivariation_restrict_apply`,
  `MeasureTheory.VectorMeasure.semivariation_dirac`,
  `MeasureTheory.VectorMeasure.semivariation_eq_variation`: semivariation calculus.
- `MeasureTheory.VectorMeasure.iSup_enorm_subset_le_semivariation`,
  `MeasureTheory.VectorMeasure.semivariation_le_two_mul_iSup_enorm_subset`,
  `MeasureTheory.VectorMeasure.semivariation_eq_zero_iff`,
  `MeasureTheory.VectorMeasure.semivariation_iUnion_le`,
  `MeasureTheory.VectorMeasure.tendsto_semivariation_of_antitone_iInter_empty`: subset sandwich,
  nullity, countable subadditivity, and sequential continuity at $\emptyset$.

## Source correspondence

- Subsection:
  - Definition: `semivariation_def`,
    `variation_mapRange_le_semivariation`, `variation_mapRange_le_semivariation_of_norm_le_one`,
    `semivariation_empty`, `semivariation_zero`, `semivariation_zero_apply`, `semivariation_neg`,
    `semivariation_neg_apply`, `semivariation_add_le`, `semivariation_sub_le`,
    `semivariation_finset_sum_le`, `semivariation_smul`, `semivariation_mapRangeL_le`,
    `semivariation_restrict_le`, `semivariation_restrict_apply`, `semivariation_dirac_of_mem`,
    `semivariation_dirac_of_notMem`, `semivariation_dirac'`, `semivariation_dirac`,
    `semivariation_lt_top`, `semivariation_ne_top`, `semivariation_eq_variation`,
    `exists_semivariation_pos_lt_top`
  - Proposition:
    `iSup_enorm_subset_le_semivariation`, `semivariation_le_two_mul_iSup_enorm_subset`,
    `semivariation_eq_zero_iff`, `semivariation_univ_eq_zero_iff`, `semivariation_iUnion_le`,
    `tendsto_semivariation_of_antitone_iInter_empty`

## References

* Serhii Favorov, *Local Versions of the Wiener-Levi Theorem*, arXiv:1912.11298 (2019) (source
  licensed under CC0 1.0).
-/

public section

open Set Filter
open scoped ENNReal NNReal Topology Function

namespace MeasureTheory.VectorMeasure

/-! ### Elementary identities and operations on semivariation -/

section SemivariationProperties

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit dual-supremum formula for `MeasureTheory.VectorMeasure.semivariation`. -/
theorem semivariation_def (μ : VectorMeasure X E) (s : Set X) :
    μ.semivariation s = ⨆ ℓ ∈ {ℓ : StrongDual ℝ E | ‖ℓ‖ₑ ≤ 1},
      (μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous).variation s := by
  rfl

/-- For any unit-ball continuous linear functional $\ell \in E^*$ ($\lVert \ell \rVert_e \le 1$),
the variation of $\ell \circ \mu$ is bounded pointwise by `μ.semivariation`. -/
theorem variation_mapRange_le_semivariation (μ : VectorMeasure X E) {ℓ : StrongDual ℝ E}
    (hℓ : ℓ ∈ {ℓ : StrongDual ℝ E | ‖ℓ‖ₑ ≤ 1}) (s : Set X) :
    (μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous).variation s ≤ μ.semivariation s := by
  rw [semivariation_def]
  exact le_biSup (fun φ : StrongDual ℝ E ↦ (μ.mapRange (φ : E →+ ℝ) φ.continuous).variation s) hℓ

/-- Real-norm form of `variation_mapRange_le_semivariation` for $\ell \in E^*$ with
$\lVert \ell \rVert \le 1$. -/
theorem variation_mapRange_le_semivariation_of_norm_le_one (μ : VectorMeasure X E)
    {ℓ : StrongDual ℝ E} (hℓ : ‖ℓ‖ ≤ 1) (s : Set X) :
    (μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous).variation s ≤ μ.semivariation s :=
  variation_mapRange_le_semivariation μ
    (by simp [eNorm_eq_nnNorm, ← NNReal.coe_le_one, hℓ]) s

private lemma mapRange_neg_eq (μ : VectorMeasure X E) (ℓ : StrongDual ℝ E) :
    (-μ).mapRange (ℓ : E →+ ℝ) ℓ.continuous = -(μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous) := by
  ext t; simp

private lemma mapRange_restrict_eq (μ : VectorMeasure X E) (ℓ : StrongDual ℝ E) {A : Set X}
    (hA : MeasurableSet A) :
    (μ.restrict A).mapRange (ℓ : E →+ ℝ) ℓ.continuous =
      (μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous).restrict A := by
  ext t ht; simp [restrict_apply, hA, ht]

private lemma mapRange_dirac_eq (x : X) (v : E) (ℓ : StrongDual ℝ E) :
    (dirac x v).mapRange (ℓ : E →+ ℝ) ℓ.continuous = dirac x (ℓ v) := by
  ext t ht; by_cases hx : x ∈ t <;> simp [ht, hx]

/-- The semivariation of any vector measure on the empty set is zero. -/
@[simp, grind =]
theorem semivariation_empty (μ : VectorMeasure X E) : μ.semivariation ∅ = 0 := by
  simp [semivariation_def]

/-- The semivariation of the zero vector measure is the zero set function. -/
@[simp, grind =]
theorem semivariation_zero : (0 : VectorMeasure X E).semivariation = 0 := by
  ext s; simp [semivariation_def]

/-- Evaluating the semivariation of the zero vector measure on any set yields zero. -/
theorem semivariation_zero_apply (s : Set X) : (0 : VectorMeasure X E).semivariation s = 0 := by
  simp

/-- Negating a vector measure preserves its semivariation function. -/
@[simp, grind =]
theorem semivariation_neg (μ : VectorMeasure X E) : (-μ).semivariation = μ.semivariation := by
  ext s; simp [semivariation_def, mapRange_neg_eq]

/-- Negating a vector measure preserves its semivariation on every set. -/
theorem semivariation_neg_apply (μ : VectorMeasure X E) (s : Set X) :
    (-μ).semivariation s = μ.semivariation s := by
  simp

/-- Semivariation is subadditive in the vector measure. -/
theorem semivariation_add_le (μ₁ μ₂ : VectorMeasure X E) (s : Set X) :
    (μ₁ + μ₂).semivariation s ≤ μ₁.semivariation s + μ₂.semivariation s := by
  rw [semivariation_def]
  refine iSup₂_le fun ℓ hℓ ↦ ?_
  rw [mapRange_add]
  exact (variation_add_le s).trans (add_le_add
    (variation_mapRange_le_semivariation μ₁ hℓ s) (variation_mapRange_le_semivariation μ₂ hℓ s))

/-- The semivariation of a difference of vector measures is bounded by the sum of their
semivariations. -/
theorem semivariation_sub_le (μ₁ μ₂ : VectorMeasure X E) (s : Set X) :
    (μ₁ - μ₂).semivariation s ≤ μ₁.semivariation s + μ₂.semivariation s := by
  rw [sub_eq_add_neg, ← semivariation_neg_apply μ₂ s]
  exact semivariation_add_le μ₁ (-μ₂) s

/-- Semivariation is subadditive over finite sums of vector measures. -/
theorem semivariation_finset_sum_le {ι : Type*} (I : Finset ι) (μ : ι → VectorMeasure X E)
    (s : Set X) : (∑ i ∈ I, μ i).semivariation s ≤ ∑ i ∈ I, (μ i).semivariation s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (semivariation_add_le _ _ s).trans (by gcongr)

private lemma semivariation_smul_le (c : ℝ) (μ : VectorMeasure X E) (s : Set X) :
    (c • μ).semivariation s ≤ ‖c‖ₑ * μ.semivariation s := by
  rw [semivariation_def]
  refine iSup₂_le fun ℓ hℓ ↦ ?_
  have h_map : (c • μ).mapRange (ℓ : E →+ ℝ) ℓ.continuous =
      c • (μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous) :=
    mapRange_smul (f := ℓ.toLinearMap) ℓ.continuous
  rw [h_map, variation_smul, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ← eNorm_eq_nnNorm]
  gcongr
  exact variation_mapRange_le_semivariation μ hℓ s

/-- Semivariation is homogeneous with respect to real scalar multiplication. -/
@[simp, grind =]
theorem semivariation_smul (c : ℝ) (μ : VectorMeasure X E) (s : Set X) :
    (c • μ).semivariation s = ‖c‖ₑ * μ.semivariation s := by
  refine le_antisymm (semivariation_smul_le c μ s) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  calc ‖c‖ₑ * μ.semivariation s
    _ = ‖c‖ₑ * (c⁻¹ • (c • μ)).semivariation s := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * (c • μ).semivariation s) := by
        gcongr; exact semivariation_smul_le c⁻¹ (c • μ) s
    _ = (c • μ).semivariation s := by
        rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul]

/-- Restricting a vector measure to any subset $A \subseteq X$ does not increase its semivariation
on any set $s \subseteq X$. -/
theorem semivariation_restrict_le (μ : VectorMeasure X E) (A s : Set X) :
    (μ.restrict A).semivariation s ≤ μ.semivariation s := by
  by_cases hA : MeasurableSet A
  · rw [semivariation_def]
    refine iSup₂_le fun ℓ hℓ ↦ ?_
    rw [mapRange_restrict_eq μ ℓ hA, variation_restrict hA]
    exact (Measure.restrict_le_self s).trans (variation_mapRange_le_semivariation μ hℓ s)
  · simp [restrict_not_measurable μ hA]

/-- For a measurable set $A \subseteq X$, the semivariation of $\mu \mathbin{\llcorner} A$ on any
set $s \subseteq X$ equals $\mu.\mathrm{semivariation}(s \cap A)$. -/
@[simp, grind =]
theorem semivariation_restrict_apply (μ : VectorMeasure X E) {A : Set X} (hA : MeasurableSet A)
    (s : Set X) : (μ.restrict A).semivariation s = μ.semivariation (s ∩ A) := by
  simp only [semivariation_def]
  refine iSup_congr fun ℓ ↦ iSup_congr fun _ ↦ ?_
  rw [mapRange_restrict_eq μ ℓ hA, variation_restrict hA, Measure.restrict_apply' hA]

/-- On any set containing $x$, the Dirac vector measure $\delta_{x, v}$ has semivariation
$\lVert v \rVert_e$. -/
@[simp]
theorem semivariation_dirac_of_mem {x : X} {s : Set X} (hx : x ∈ s) (v : E) :
    (dirac x v).semivariation s = ‖v‖ₑ := by
  refine le_antisymm ?_ ?_
  · rw [semivariation_def]
    refine iSup₂_le fun ℓ hℓ ↦ ?_
    rw [mapRange_dirac_eq, variation_dirac, _root_.smul_apply, Measure.dirac_apply_of_mem hx,
      smul_eq_mul, mul_one]
    exact (ℓ.le_opENorm v).trans (mul_le_of_le_one_left (by positivity) hℓ)
  · obtain ⟨ℓ, hℓ_norm, hℓv⟩ := exists_dual_vector'' ℝ v
    have hℓ : ℓ ∈ {ℓ : StrongDual ℝ E | ‖ℓ‖ₑ ≤ 1} := by
      simp [eNorm_eq_nnNorm, ← NNReal.coe_le_one, hℓ_norm]
    have h_enorm : ‖v‖ₑ = ‖ℓ v‖ₑ := by simp [← ofReal_norm, hℓv]
    calc ‖v‖ₑ
      _ = ((dirac x v).mapRange (ℓ : E →+ ℝ) ℓ.continuous).variation s := by
          rw [h_enorm, mapRange_dirac_eq, variation_dirac, _root_.smul_apply,
            Measure.dirac_apply_of_mem hx, smul_eq_mul, mul_one]
      _ ≤ (dirac x v).semivariation s := variation_mapRange_le_semivariation (dirac x v) hℓ s

/-- On a measurable set not containing $x$, $\delta_{x, v}$ has zero semivariation. -/
theorem semivariation_dirac_of_notMem {x : X} {s : Set X} (hs : MeasurableSet s) (hx : x ∉ s)
    (v : E) : (dirac x v).semivariation s = 0 := by
  simp only [semivariation_def, ENNReal.iSup_eq_zero]
  intro ℓ _
  rw [mapRange_dirac_eq, variation_dirac, _root_.smul_apply, Measure.dirac_apply' x hs,
    indicator_of_notMem hx, smul_eq_mul, mul_zero]

/-- On any measurable set $s \subseteq X$, the semivariation of $\delta_{x, v}$ equals
$\lVert v \rVert_e$ if $x \in s$ and $0$ otherwise. -/
@[simp]
theorem semivariation_dirac' (x : X) (v : E) {s : Set X} (hs : MeasurableSet s) :
    (dirac x v).semivariation s = s.indicator (fun _ ↦ ‖v‖ₑ) x := by
  by_cases hx : x ∈ s
  · rw [semivariation_dirac_of_mem hx, indicator_of_mem hx]
  · rw [semivariation_dirac_of_notMem hs hx, indicator_of_notMem hx]

/-- When singletons in $X$ are measurable, the semivariation of $\delta_{x, v}$ on any subset
$s \subseteq X$ equals $\lVert v \rVert_e$ if $x \in s$ and $0$ otherwise. -/
@[simp]
theorem semivariation_dirac [MeasurableSingletonClass X] (x : X) (v : E) (s : Set X) :
    (dirac x v).semivariation s = s.indicator (fun _ ↦ ‖v‖ₑ) x := by
  by_cases hx : x ∈ s
  · rw [semivariation_dirac_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, ← nonpos_iff_eq_zero]
    exact (semivariation_mono (subset_compl_singleton_iff.mpr hx)).trans_eq
      (semivariation_dirac_of_notMem (measurableSet_singleton x).compl (by simp) v)

/-- The semivariation of any vector measure on any subset of $X$ is strictly less than $\infty$. -/
@[simp]
theorem semivariation_lt_top (μ : VectorMeasure X E) (s : Set X) : μ.semivariation s < ∞ :=
  semivariation_apply_le_bound.trans_lt ENNReal.coe_lt_top

/-- The semivariation of any vector measure on any subset of $X$ is finite ($\ne \infty$). -/
@[simp, aesop (rule_sets := [finiteness]) safe apply]
theorem semivariation_ne_top (μ : VectorMeasure X E) (s : Set X) : μ.semivariation s ≠ ∞ :=
  (semivariation_lt_top μ s).ne

/-- For a real-valued signed measure, semivariation coincides with total variation on every set. -/
@[simp, grind =]
theorem semivariation_eq_variation (μ : SignedMeasure X) (s : Set X) :
    (μ : VectorMeasure X ℝ).semivariation s = μ.variation s := by
  refine le_antisymm semivariation_le_variation ?_
  let ℓ : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  have hℓ : ℓ ∈ {ℓ : StrongDual ℝ ℝ | ‖ℓ‖ₑ ≤ 1} := by
    rw [Set.mem_ofPred_eq, eNorm_eq_nnNorm, ENNReal.coe_le_one_iff, ← NNReal.coe_le_one, coe_nnNorm]
    exact ContinuousLinearMap.norm_id_le
  have h_id : μ.mapRange (ℓ : ℝ →+ ℝ) ℓ.continuous = μ := by ext t; simp [ℓ]
  exact h_id ▸ variation_mapRange_le_semivariation μ hℓ s

/-- On any nonempty measurable space with a nontrivial real normed target space, there exists a
vector measure with strictly positive, finite total semivariation on `Set.univ`. -/
theorem exists_semivariation_pos_lt_top [Nonempty X] [Nontrivial E] :
    ∃ μ : VectorMeasure X E, 0 < μ.semivariation univ ∧ μ.semivariation univ < ⊤ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨dirac x v, by simp [hv], semivariation_lt_top _ _⟩

end SemivariationProperties

section SemivariationMapRangeL

variable {X E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Composing a vector measure with a continuous linear map $\varphi \in \mathcal{L}(E, F)$
multiplies its semivariation by at most $\lVert \varphi \rVert_e$. -/
theorem semivariation_mapRangeL_le (φ : E →L[ℝ] F) (μ : VectorMeasure X E) (s : Set X) :
    (mapRangeL φ μ).semivariation s ≤ ‖φ‖ₑ * μ.semivariation s := by
  rcases eq_or_ne φ 0 with rfl | hφ
  · have h0 : mapRangeL (0 : E →L[ℝ] F) μ = 0 := by ext t; simp
    simp [h0]
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  rw [semivariation_def]
  refine iSup₂_le fun ℓ hℓ ↦ ?_
  rw [Set.mem_ofPred_eq] at hℓ
  have hℓ_norm : ‖ℓ‖ ≤ 1 := by
    rwa [eNorm_eq_nnNorm, ENNReal.coe_le_one_iff, ← NNReal.coe_le_one, coe_nnNorm] at hℓ
  let ℓ' : StrongDual ℝ E := ‖φ‖⁻¹ • (ℓ.comp φ)
  have hℓ' : ℓ' ∈ {ψ : StrongDual ℝ E | ‖ψ‖ₑ ≤ 1} := by
    rw [Set.mem_ofPred_eq, eNorm_eq_nnNorm, ENNReal.coe_le_one_iff, ← NNReal.coe_le_one, coe_nnNorm]
    calc ‖ℓ'‖
      _ = ‖φ‖⁻¹ * ‖ℓ.comp φ‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφ_pos.le)]
      _ ≤ ‖φ‖⁻¹ * (‖ℓ‖ * ‖φ‖) := by gcongr; exact ℓ.opNorm_comp_le φ
      _ ≤ ‖φ‖⁻¹ * (1 * ‖φ‖) := by gcongr
      _ = 1 := by rw [one_mul, inv_mul_cancel₀ hφ_pos.ne']
  have h_eq : (mapRangeL φ μ).mapRange (ℓ : F →+ ℝ) ℓ.continuous =
      ‖φ‖ • (μ.mapRange (ℓ' : E →+ ℝ) ℓ'.continuous) := by
    ext t; simp [ℓ', mul_inv_cancel_left₀ hφ_pos.ne']
  rw [h_eq, variation_smul, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ← eNorm_eq_nnNorm, eNorm_norm]
  gcongr
  exact variation_mapRange_le_semivariation μ hℓ' s

end SemivariationMapRangeL

/-! ### Bartle–Dunford–Schwartz subset norm sandwich, countable subadditivity, and continuity -/

section SubsetSandwich

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Bartle–Dunford–Schwartz subset norm lower bound.** The supremum of $\lVert \mu(t) \rVert_e$
over measurable subsets $t \subseteq s$ is at most $\mu.\mathrm{semivariation}(s)$. -/
theorem iSup_enorm_subset_le_semivariation (μ : VectorMeasure X E) (s : Set X) :
    (⨆ t ∈ {t : Set X | t ⊆ s ∧ MeasurableSet t}, ‖μ t‖ₑ) ≤ μ.semivariation s :=
  iSup₂_le fun _ ht ↦ eNorm_apply_le_semivariation_of_subset ht.1

/-- **Bartle–Dunford–Schwartz subset norm upper bound.** For measurable $s \subseteq X$,
$\mu.\mathrm{semivariation}(s)$ is at most twice $\sup_{t \subseteq s,\, t \in \Sigma}
\lVert \mu(t) \rVert_e$. -/
theorem semivariation_le_two_mul_iSup_enorm_subset (μ : VectorMeasure X E) {s : Set X}
    (hs : MeasurableSet s) :
    μ.semivariation s ≤ 2 * ⨆ t ∈ {t : Set X | t ⊆ s ∧ MeasurableSet t}, ‖μ t‖ₑ := by
  refine forall_lt_iff_le.mp fun a ha ↦ ?_
  obtain ⟨t, hts, ht_meas, hta⟩ := exists_subset_lt_eNorm_apply_of_lt_semivariation hs ha
  refine hta.trans_le ?_
  gcongr
  exact le_biSup (fun u ↦ ‖μ u‖ₑ) ⟨hts, ht_meas⟩

/-- For measurable $s \subseteq X$, $\mu.\mathrm{semivariation}(s) = 0$ iff $\mu(t) = 0$ for every
measurable subset $t \subseteq s$. -/
theorem semivariation_eq_zero_iff {μ : VectorMeasure X E} {s : Set X} (hs : MeasurableSet s) :
    μ.semivariation s = 0 ↔ ∀ ⦃t : Set X⦄, t ⊆ s → MeasurableSet t → μ t = 0 := by
  refine ⟨fun h0 t hts _ ↦ ?_, fun h0 ↦ ?_⟩
  · rw [← eNorm_eq_zero, ← nonpos_iff_eq_zero, ← h0]
    exact eNorm_apply_le_semivariation_of_subset hts
  · rw [← nonpos_iff_eq_zero]
    have hsup : (⨆ t ∈ {t : Set X | t ⊆ s ∧ MeasurableSet t}, ‖μ t‖ₑ) = 0 := by
      simp only [ENNReal.iSup_eq_zero, Set.mem_ofPred_eq, and_imp]
      intro t hts ht; simp [h0 hts ht]
    exact (semivariation_le_two_mul_iSup_enorm_subset μ hs).trans_eq (by rw [hsup, mul_zero])

/-- The semivariation of $\mu$ on `Set.univ` vanishes if and only if $\mu = 0$. -/
@[simp, grind =]
theorem semivariation_univ_eq_zero_iff {μ : VectorMeasure X E} :
    μ.semivariation Set.univ = 0 ↔ μ = 0 := by
  rw [semivariation_eq_zero_iff MeasurableSet.univ, VectorMeasure.ext_iff]; simp

/-- **Countable subadditivity of semivariation.** For any countable family of subsets $A_i$ of $X$,
$\mu.\mathrm{semivariation}(\bigcup_i A_i) \le \sum_i \mu.\mathrm{semivariation}(A_i)$. -/
theorem semivariation_iUnion_le {ι : Type*} [Countable ι] (μ : VectorMeasure X E) (A : ι → Set X) :
    μ.semivariation (⋃ i, A i) ≤ ∑' i, μ.semivariation (A i) := by
  rw [semivariation_def]
  refine iSup₂_le fun ℓ hℓ ↦ (measure_iUnion_le A).trans ?_
  gcongr with i
  exact variation_mapRange_le_semivariation μ hℓ (A i)

/-- **Sequential continuity of semivariation at $\emptyset$.** Along any decreasing sequence of
measurable sets $S_n$ with $\bigcap_n S_n = \emptyset$, $\mu.\mathrm{semivariation}(S_n) \to 0$. -/
theorem tendsto_semivariation_of_antitone_iInter_empty (μ : VectorMeasure X E) {S : ℕ → Set X}
    (hS_anti : Antitone S) (hS_meas : ∀ n, MeasurableSet (S n)) (hS_inter : ⋂ n, S n = ∅) :
    Tendsto (fun n ↦ μ.semivariation (S n)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rw [Filter.eventually_atTop]
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ≥0, (0 : ℝ≥0∞) < ↑δ ∧ (δ : ℝ≥0∞) < min ε 1 :=
    ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min hε zero_lt_one)
  have hδ_pos' : 0 < δ := by exact_mod_cast hδ_pos
  have hδ4_pos : (0 : ℝ≥0∞) < ((δ / 4 : ℝ≥0) : ℝ≥0∞) := by positivity
  by_contra! h_not
  have h_gt : ∀ n, (δ : ℝ≥0∞) < μ.semivariation (S n) := fun n ↦ by
    obtain ⟨m, hnm, hm⟩ := h_not n
    exact (hδ_lt.trans (lt_of_le_of_lt (min_le_left _ _) hm)).trans_le
      (semivariation_mono (hS_anti hnm))
  choose T hTS hT_meas hT_norm using fun n ↦
    exists_subset_lt_eNorm_apply_of_lt_semivariation (hS_meas n) (h_gt n)
  have h_step : ∀ n, ∃ m > n, ‖μ (T n ∩ S m)‖ₑ < ((δ / 4 : ℝ≥0) : ℝ≥0∞) := fun n ↦ by
    have h_inter : ⋂ m, T n ∩ S m = ∅ := by rw [← inter_iInter, hS_inter, inter_empty]
    have h_tend : Tendsto (fun m ↦ μ (T n ∩ S m)) atTop (𝓝 0) := by
      have h1 := tendsto_vectorMeasure_iInter_atTop_nat (v := μ)
        (fun i j hij ↦ inter_subset_inter_right (T n) (hS_anti hij))
        (fun m ↦ (hT_meas n).inter (hS_meas m))
      rwa [h_inter, empty] at h1
    have h_enorm := tendsto_zero_iff_eNorm_tendsto_zero.mp h_tend
    obtain ⟨M, hM⟩ := ((tendsto_order.mp h_enorm).2 _ hδ4_pos).exists_forall_of_atTop
    exact ⟨max (n + 1) M, by omega, hM _ (le_max_right _ _)⟩
  choose φ hφ_gt hφ_lt using h_step
  let idx : ℕ → ℕ := fun k ↦ φ^[k] 0
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ by
    simpa only [idx, Function.iterate_succ', Function.comp_apply] using hφ_gt _
  let U : ℕ → Set X := fun k ↦ T (idx k) \ S (idx (k + 1))
  have hU_meas : ∀ k, MeasurableSet (U k) := fun k ↦
    (hT_meas (idx k)).diff (hS_meas (idx (k + 1)))
  have hU_disj : Pairwise (Disjoint on U) := (pairwise_disjoint_on _).2 fun j k hjk ↦
    disjoint_sdiff_left.mono (sdiff_subset_sdiff_left (hTS (idx j)))
      ((sdiff_subset.trans (hTS (idx k))).trans
        (hS_anti (hidx_strict.monotone (Nat.succ_le_of_lt hjk))))
  have hU_norm : ∀ k, ((δ / 4 : ℝ≥0) : ℝ≥0∞) ≤ ‖μ (U k)‖ₑ := fun k ↦ by
    have h_decomp : μ (T (idx k)) = μ (T (idx k) ∩ S (idx (k + 1))) + μ (U k) := by
      have h_eq := μ.of_add_of_sdiff ((hT_meas (idx k)).inter (hS_meas (idx (k + 1))))
        (hT_meas (idx k)) inter_subset_left
      have hsdiff : T (idx k) \ (T (idx k) ∩ S (idx (k + 1))) = U k := by
        ext x; simp only [U, Set.mem_sdiff, mem_inter_iff]; tauto
      exact hsdiff ▸ h_eq.symm
    have h1 : ((δ / 2 : ℝ≥0) : ℝ≥0∞) ≤ ‖μ (T (idx k))‖ₑ := by
      refine (ENNReal.mul_le_mul_iff_right (a := 2) (by simp) (by simp)).mp ?_
      exact (show 2 * ((δ / 2 : ℝ≥0) : ℝ≥0∞) = ↑δ by norm_cast; ring).trans_le (hT_norm (idx k)).le
    have h4 : ‖μ (T (idx k) ∩ S (idx (k + 1)))‖ₑ ≤ ((δ / 4 : ℝ≥0) : ℝ≥0∞) := by
      simpa only [idx, Function.iterate_succ', Function.comp_apply] using (hφ_lt (idx k)).le
    refine (ENNReal.add_le_add_iff_left (a := ((δ / 4 : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top).mp ?_
    calc ((δ / 4 : ℝ≥0) : ℝ≥0∞) + ((δ / 4 : ℝ≥0) : ℝ≥0∞)
      _ = ((δ / 2 : ℝ≥0) : ℝ≥0∞) := by norm_cast; ring
      _ ≤ ‖μ (T (idx k))‖ₑ := h1
      _ ≤ ‖μ (T (idx k) ∩ S (idx (k + 1)))‖ₑ + ‖μ (U k)‖ₑ := h_decomp ▸ eNorm_add_le _ _
      _ ≤ ((δ / 4 : ℝ≥0) : ℝ≥0∞) + ‖μ (U k)‖ₑ := by gcongr
  have h_sum := μ.hasSum_of_disjoint_iUnion hU_meas hU_disj
  have h_zero := tendsto_zero_iff_eNorm_tendsto_zero.mp h_sum.summable.tendsto_atTop_zero
  obtain ⟨k, hk⟩ := ((tendsto_order.mp h_zero).2 _ hδ4_pos).exists
  exact not_lt_of_ge (hU_norm k) hk

end SubsetSandwich

end MeasureTheory.VectorMeasure
