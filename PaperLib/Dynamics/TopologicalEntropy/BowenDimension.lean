/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.TopologicalEntropy.BowenCaratheodory

import Mathlib.Algebra.Order.Floor.Extended
import PaperLib.Data.EReal.ENNReal

/-!
# Bowen Dimension Topological Entropy, Countable Stability, and Capacity Entropies

This module develops the scale-limit Bowen–Pesin dimension topological entropy
`Dynamics.bowenTopEntropy`, lower capacity topological entropy `Dynamics.lowerCapTopEntropy`, and
upper capacity topological entropy `Dynamics.upperCapTopEntropy` in `ℝ≥0∞` on pseudometric spaces,
together with countable subadditivity and countable-union stability of Bowen dimension entropy,
capacity sandwich inequalities and separated-set exponential growth formulas, quantitative
separated-set extraction below `Dynamics.lowerCapTopEntropy`, Pesin's coincidence theorem
identifying Bowen and capacity topological entropies with `(Dynamics.coverEntropy f K).toENNReal` on
compact forward-invariant subsets `K` under continuous maps, and nontrivial separation witnesses on
the one-sided full binary shift. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Dynamics.bowenTopEntropy`: scale-limit Bowen–Pesin dimension topological entropy in `ℝ≥0∞`.
* `Dynamics.lowerCapTopEntropy`: scale-limit lower capacity topological entropy in `ℝ≥0∞`.
* `Dynamics.upperCapTopEntropy`: scale-limit upper capacity topological entropy in `ℝ≥0∞`.
* `Dynamics.eventuallyFalseShiftSet`: forward-invariant countable dense subset of `ℕ → Bool`
  consisting of eventually-`false` sequences.

## Main results

* `Dynamics.tendsto_bowenCarathScaleEntropy`, `Dynamics.tendsto_lowerCapScaleEntropy`,
  `Dynamics.tendsto_upperCapScaleEntropy`: right-hand limit convergence as `ε → 0⁺` (`𝓝[>] 0`).
* `Dynamics.bowenCarathPremeasure_iUnion_le`, `Dynamics.bowenCarathMeasure_iUnion_le`,
  `Dynamics.bowenCarathScaleEntropy_iUnion_eq_iSup`, `Dynamics.bowenTopEntropy_iUnion_eq_iSup`,
  `Dynamics.tendsto_bowenTopEntropy_iUnion_of_monotone`,
  `Dynamics.bowenTopEntropy_singleton_eq_zero`, `Dynamics.bowenTopEntropy_of_countable`,
  `Dynamics.bowenTopEntropy_of_finite`: countable subadditivity, countable-union stability,
  monotone exhaustion, and countable/finite-set vanishing.
* `Dynamics.bowenTopEntropy_le_lowerCapTopEntropy`,
  `Dynamics.lowerCapTopEntropy_le_upperCapTopEntropy`,
  `Dynamics.bowenTopEntropy_le_upperCapTopEntropy`,
  `Dynamics.lowerCapTopEntropy_eq_iSup_expGrowthInf_metricSep`,
  `Dynamics.upperCapTopEntropy_eq_iSup_expGrowthSup_metricSep`,
  `Dynamics.upperCapTopEntropy_eq_coverEntropy`,
  `Dynamics.lowerCapTopEntropy_eq_coverEntropyInf`,
  `Dynamics.lowerCapTopEntropy_eq_upperCapTopEntropy_of_mapsTo`,
  `Dynamics.exists_pos_forall_eventually_metricSepMaxcard_ge_of_lt_lowerCapTopEntropy`:
  capacity sandwich inequalities, separated-set characterizations, and quantitative separated-set
  extraction.
* `Dynamics.bowenTopEntropy_eq_coverEntropy`, `Dynamics.lowerCapTopEntropy_eq_coverEntropy`,
  `Dynamics.bowenTopEntropy_eq_lowerCapTopEntropy_of_isCompact`: Pesin–Bowen coincidence on compact
  forward-invariant subsets under continuous maps.
* `Dynamics.bowenTopEntropy_id_eq_zero`, `Dynamics.bowenTopEntropy_oneSidedShift_bool_pos`,
  `Dynamics.bowenTopEntropy_eventuallyFalseShiftSet_lt_lowerCapTopEntropy`: nontrivial zero,
  positive, and strict noncompact separation witnesses.

## References

* R. Bowen (1973), *Topological Entropy for Noncompact Sets*, Transactions of the American
  Mathematical Society **184**, 125–136, `doi:10.1090/s0002-9947-1973-0338317-x`.
* Ya. B. Pesin and B. S. Pitskel' (1984), *Topological pressure and the variational principle for
  noncompact sets*, Functional Analysis and Its Applications **18**, 307–318,
  `doi:10.1007/bf01083692`.
* Y. B. Pesin (1997), *Dimension Theory in Dynamical Systems: Contemporary Views and Applications*,
  University of Chicago Press, `doi:10.7208/chicago/9780226662237.001.0001`.
* L. Barreira and Y. Pesin (2007), *Nonuniform Hyperbolicity: Dynamics of Systems with Nonzero
  Lyapunov Exponents*, Cambridge University Press, `doi:10.1017/cbo9781107326026`.
* Jinhua Zhang, *Entropy properties of mostly expanding partially hyperbolic diffeomorphisms*,
  arXiv:2401.12465 (2024) (source licensed under CC BY 4.0).

## Tags

Bowen topological entropy, Pesin capacity entropy, noncompact sets, Carathéodory dimension
structure, countable stability
-/

public section

namespace Dynamics

open Set Filter Topology Bornology ExpGrowth ENNReal
open scoped NNReal ENNReal

/-! ## Section 1: Scale-Limit Bowen Dimension and Capacity Topological Entropies -/

section DefinitionsAndBasic

variable {X : Type*} [PseudoMetricSpace X]

/-- Scale-limit Bowen–Pesin dimension topological entropy
$h_{\mathrm{top}}^B(f, Z) = \sup_{\varepsilon > 0} h_{\mathrm{top}}^B(Z, f, \varepsilon)$
in `ℝ≥0∞`. -/
@[expose] noncomputable def bowenTopEntropy (f : X → X) (Z : Set X) : ℝ≥0∞ :=
  ⨆ ε : {ε : ℝ // 0 < ε}, bowenCarathScaleEntropy f Z ε.val

/-- Definitional unfolding of `Dynamics.bowenTopEntropy`. -/
theorem bowenTopEntropy_def (f : X → X) (Z : Set X) :
    bowenTopEntropy f Z = ⨆ ε : {ε : ℝ // 0 < ε}, bowenCarathScaleEntropy f Z ε.val := rfl

/-- Scale-limit lower Bowen capacity topological entropy
$\underline{Ch}_{\mathrm{top}}(f, Z) = \sup_{\varepsilon > 0} \underline{CP}(Z, \varepsilon)$
in `ℝ≥0∞`. -/
@[expose] noncomputable def lowerCapTopEntropy (f : X → X) (Z : Set X) : ℝ≥0∞ :=
  ⨆ ε : {ε : ℝ // 0 < ε}, lowerCapScaleEntropy f Z ε.val

/-- Definitional unfolding of `Dynamics.lowerCapTopEntropy`. -/
theorem lowerCapTopEntropy_def (f : X → X) (Z : Set X) :
    lowerCapTopEntropy f Z = ⨆ ε : {ε : ℝ // 0 < ε}, lowerCapScaleEntropy f Z ε.val := rfl

/-- Scale-limit upper Bowen capacity topological entropy
$\overline{Ch}_{\mathrm{top}}(f, Z) = \sup_{\varepsilon > 0} \overline{CP}(Z, \varepsilon)$
in `ℝ≥0∞`. -/
@[expose] noncomputable def upperCapTopEntropy (f : X → X) (Z : Set X) : ℝ≥0∞ :=
  ⨆ ε : {ε : ℝ // 0 < ε}, upperCapScaleEntropy f Z ε.val

/-- Definitional unfolding of `Dynamics.upperCapTopEntropy`. -/
theorem upperCapTopEntropy_def (f : X → X) (Z : Set X) :
    upperCapTopEntropy f Z = ⨆ ε : {ε : ℝ // 0 < ε}, upperCapScaleEntropy f Z ε.val := rfl

/-- Bounded-supremum formula for `Dynamics.bowenTopEntropy` over `0 < ε`. -/
theorem bowenTopEntropy_eq_biSup (f : X → X) (Z : Set X) :
    bowenTopEntropy f Z = ⨆ (ε : ℝ) (_ : 0 < ε), bowenCarathScaleEntropy f Z ε :=
  iSup_subtype

/-- Bounded-supremum formula for `Dynamics.lowerCapTopEntropy` over `0 < ε`. -/
theorem lowerCapTopEntropy_eq_biSup (f : X → X) (Z : Set X) :
    lowerCapTopEntropy f Z = ⨆ (ε : ℝ) (_ : 0 < ε), lowerCapScaleEntropy f Z ε :=
  iSup_subtype

/-- Bounded-supremum formula for `Dynamics.upperCapTopEntropy` over `0 < ε`. -/
theorem upperCapTopEntropy_eq_biSup (f : X → X) (Z : Set X) :
    upperCapTopEntropy f Z = ⨆ (ε : ℝ) (_ : 0 < ε), upperCapScaleEntropy f Z ε :=
  iSup_subtype

/-- Upper bound `bowenCarathScaleEntropy f Z ε ≤ bowenTopEntropy f Z` at any positive scale `ε`. -/
theorem bowenCarathScaleEntropy_le_bowenTopEntropy (f : X → X) (Z : Set X) {ε : ℝ} (hε : 0 < ε) :
    bowenCarathScaleEntropy f Z ε ≤ bowenTopEntropy f Z :=
  le_iSup (fun δ : {ε : ℝ // 0 < ε} ↦ bowenCarathScaleEntropy f Z δ.val) ⟨ε, hε⟩

/-- Upper bound `lowerCapScaleEntropy f Z ε ≤ lowerCapTopEntropy f Z` at any positive scale `ε`. -/
theorem lowerCapScaleEntropy_le_lowerCapTopEntropy (f : X → X) (Z : Set X) {ε : ℝ} (hε : 0 < ε) :
    lowerCapScaleEntropy f Z ε ≤ lowerCapTopEntropy f Z :=
  le_iSup (fun δ : {ε : ℝ // 0 < ε} ↦ lowerCapScaleEntropy f Z δ.val) ⟨ε, hε⟩

/-- Upper bound `upperCapScaleEntropy f Z ε ≤ upperCapTopEntropy f Z` at any positive scale `ε`. -/
theorem upperCapScaleEntropy_le_upperCapTopEntropy (f : X → X) (Z : Set X) {ε : ℝ} (hε : 0 < ε) :
    upperCapScaleEntropy f Z ε ≤ upperCapTopEntropy f Z :=
  le_iSup (fun δ : {ε : ℝ // 0 < ε} ↦ upperCapScaleEntropy f Z δ.val) ⟨ε, hε⟩

/-- Right-hand limit convergence `lim_{ε → 0⁺} bowenCarathScaleEntropy f Z ε = bowenTopEntropy f Z`.
-/
theorem tendsto_bowenCarathScaleEntropy (f : X → X) (Z : Set X) :
    Tendsto (fun ε : ℝ ↦ bowenCarathScaleEntropy f Z ε) (𝓝[>] 0) (𝓝 (bowenTopEntropy f Z)) := by
  have heq : sSup ((fun ε : ℝ ↦ bowenCarathScaleEntropy f Z ε) '' Set.Ioi 0) =
      bowenTopEntropy f Z := by
    rw [sSup_image, bowenTopEntropy_eq_biSup]; rfl
  exact heq ▸ (bowenCarathScaleEntropy_anti_radius f Z).tendsto_nhdsGT 0

/-- Right-hand limit convergence `lim_{ε → 0⁺} lowerCapScaleEntropy f Z ε = lowerCapTopEntropy f Z`.
-/
theorem tendsto_lowerCapScaleEntropy (f : X → X) (Z : Set X) :
    Tendsto (fun ε : ℝ ↦ lowerCapScaleEntropy f Z ε) (𝓝[>] 0) (𝓝 (lowerCapTopEntropy f Z)) := by
  have heq : sSup ((fun ε : ℝ ↦ lowerCapScaleEntropy f Z ε) '' Set.Ioi 0) =
      lowerCapTopEntropy f Z := by
    rw [sSup_image, lowerCapTopEntropy_eq_biSup]; rfl
  exact heq ▸ (lowerCapScaleEntropy_anti_radius f Z).tendsto_nhdsGT 0

/-- Right-hand limit convergence `lim_{ε → 0⁺} upperCapScaleEntropy f Z ε = upperCapTopEntropy f Z`.
-/
theorem tendsto_upperCapScaleEntropy (f : X → X) (Z : Set X) :
    Tendsto (fun ε : ℝ ↦ upperCapScaleEntropy f Z ε) (𝓝[>] 0) (𝓝 (upperCapTopEntropy f Z)) := by
  have heq : sSup ((fun ε : ℝ ↦ upperCapScaleEntropy f Z ε) '' Set.Ioi 0) =
      upperCapTopEntropy f Z := by
    rw [sSup_image, upperCapTopEntropy_eq_biSup]; rfl
  exact heq ▸ (upperCapScaleEntropy_anti_radius f Z).tendsto_nhdsGT 0

private lemma upperCapScaleEntropy_empty_aux (f : X → X) (ε : ℝ) :
    upperCapScaleEntropy f ∅ ε = 0 := by
  rw [upperCapScaleEntropy_def]; refine nonpos_iff_eq_zero.mp (iInf₂_le (0 : ℝ≥0) ?_)
  rw [upperCapMeasure_def]
  have h0 : (fun N ↦ capCarathPremeasure f ∅ ((0 : ℝ≥0) : ℝ) N ε) = fun _ ↦ 0 := by
    funext N; rw [capCarathPremeasure_eq_metricSpanMincard_mul]
    simp [metricSpanMincard_eq_coverMincard]
  rw [h0, limsup_const]

private lemma lowerCapScaleEntropy_empty_aux (f : X → X) (ε : ℝ) :
    lowerCapScaleEntropy f ∅ ε = 0 :=
  nonpos_iff_eq_zero.mp <|
    (lowerCapScaleEntropy_le_upperCapScaleEntropy f ∅ ε).trans_eq
      (upperCapScaleEntropy_empty_aux f ε)

/-- On the empty set, `Dynamics.bowenTopEntropy` vanishes. -/
@[simp] theorem bowenTopEntropy_empty (f : X → X) : bowenTopEntropy f ∅ = 0 := by
  simp [bowenTopEntropy_def]

/-- On the empty set, `Dynamics.lowerCapTopEntropy` vanishes. -/
@[simp] theorem lowerCapTopEntropy_empty (f : X → X) : lowerCapTopEntropy f ∅ = 0 := by
  simp [lowerCapTopEntropy_def, lowerCapScaleEntropy_empty_aux]

/-- On the empty set, `Dynamics.upperCapTopEntropy` vanishes. -/
@[simp] theorem upperCapTopEntropy_empty (f : X → X) : upperCapTopEntropy f ∅ = 0 := by
  simp [upperCapTopEntropy_def, upperCapScaleEntropy_empty_aux]

/-- Subset monotonicity of `Dynamics.bowenTopEntropy` in `Z`. -/
theorem bowenTopEntropy_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂) :
    bowenTopEntropy f Z₁ ≤ bowenTopEntropy f Z₂ :=
  iSup_mono fun ε ↦ bowenCarathScaleEntropy_mono_subset hZ ε.val

/-- Subset monotonicity of `Dynamics.lowerCapTopEntropy` in `Z`. -/
theorem lowerCapTopEntropy_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂) :
    lowerCapTopEntropy f Z₁ ≤ lowerCapTopEntropy f Z₂ :=
  iSup_mono fun ε ↦ lowerCapScaleEntropy_mono_subset hZ ε.val

/-- Subset monotonicity of `Dynamics.upperCapTopEntropy` in `Z`. -/
theorem upperCapTopEntropy_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂) :
    upperCapTopEntropy f Z₁ ≤ upperCapTopEntropy f Z₂ :=
  iSup_mono fun ε ↦ upperCapScaleEntropy_mono_subset hZ ε.val

end DefinitionsAndBasic

/-! ## Section 2: Countable Subadditivity and Countable Union Stability -/

section CountableUnionStability

variable {X : Type*} [PseudoMetricSpace X]

/-- Countable subadditivity of `Dynamics.bowenCarathPremeasure` on `⋃ k : ℕ, Z k`. -/
theorem bowenCarathPremeasure_iUnion_le (f : X → X) (Z : ℕ → Set X) (s : ℝ) (N : ℕ) (ε : ℝ) :
    bowenCarathPremeasure f (⋃ k, Z k) s N ε ≤ ∑' k, bowenCarathPremeasure f (Z k) s N ε := by
  classical
  -- Step 1: For any `δ > 0`, pick near-optimal countable Bowen-ball covers `I k` of each `Z k`.
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hfin ↦ ?_
  have hterm_lt : ∀ k : ℕ, bowenCarathPremeasure f (Z k) s N ε <
      bowenCarathPremeasure f (Z k) s N ε + (δ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := fun k ↦
    ENNReal.lt_add_right (ne_top_of_tsum_ne_top hfin.ne k)
      (mul_ne_zero (ENNReal.coe_pos.mpr hδ).ne' (ENNReal.pow_ne_zero (by simp) _))
  have hex : ∀ k : ℕ, ∃ I : Set (X × ℕ), I.Countable ∧ (∀ p ∈ I, N ≤ p.2) ∧
      (Z k ⊆ ⋃ p ∈ I, bowenBall f p.2 p.1 ε) ∧
      (∑' p : I, ENNReal.ofReal (Real.exp (-s * (p.val.2 : ℝ)))) <
        bowenCarathPremeasure f (Z k) s N ε + (δ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := fun k ↦ by
    have hk := hterm_lt k
    nth_rw 1 [bowenCarathPremeasure_def] at hk
    simp only [iInf_lt_iff] at hk
    obtain ⟨I, hI_cnt, hI_N, hI_cov, hI_sum⟩ := hk
    exact ⟨I, hI_cnt, hI_N, hI_cov, hI_sum⟩
  choose I hI_cnt hI_N hI_cov hI_sum using hex
  -- Step 2: Combine `⋃ k, I k` into a countable admissible cover of `⋃ k, Z k` and sum weights.
  have hU_cnt : (⋃ k, I k).Countable := countable_iUnion hI_cnt
  have hU_N : ∀ p ∈ ⋃ k, I k, N ≤ p.2 := by
    rintro p hp; obtain ⟨k, hk⟩ := mem_iUnion.mp hp; exact hI_N k p hk
  have hU_cov : (⋃ k, Z k) ⊆ ⋃ p ∈ ⋃ k, I k, bowenBall f p.2 p.1 ε := by
    refine iUnion_subset fun k z hz ↦ ?_
    obtain ⟨p, hpk, hzp⟩ := mem_iUnion₂.mp (hI_cov k hz)
    exact mem_iUnion₂.mpr ⟨p, mem_iUnion_of_mem k hpk, hzp⟩
  have hhalf_sum : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 1 := by
    calc ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1)
        = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k :=
          tsum_congr fun k ↦ by rw [pow_succ, mul_comm]
      _ = (2⁻¹ : ℝ≥0∞) * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.tsum_mul_left
      _ = (2⁻¹ : ℝ≥0∞) * 2 := by rw [ENNReal.tsum_geometric_two]
      _ = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
  calc bowenCarathPremeasure f (⋃ k, Z k) s N ε
      ≤ ∑' p : ⋃ k, I k, ENNReal.ofReal (Real.exp (-s * (p.val.2 : ℝ))) :=
        bowenCarathPremeasure_le_tsum hU_cnt hU_N hU_cov
    _ ≤ ∑' k, ∑' p : I k, ENNReal.ofReal (Real.exp (-s * (p.val.2 : ℝ))) :=
        tsum_iUnion_le_tsum (fun p : X × ℕ ↦ ENNReal.ofReal (Real.exp (-s * (p.2 : ℝ)))) I
    _ ≤ ∑' k, (bowenCarathPremeasure f (Z k) s N ε + (δ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1)) :=
        tsum_le_tsum fun k ↦ (hI_sum k).le
    _ = (∑' k, bowenCarathPremeasure f (Z k) s N ε) +
          ∑' k, (δ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := tsum_add
    _ = (∑' k, bowenCarathPremeasure f (Z k) s N ε) + δ := by
        rw [ENNReal.tsum_mul_left, hhalf_sum, mul_one]

/-- Countable subadditivity of `Dynamics.bowenCarathMeasure` on `⋃ k : ℕ, Z k`. -/
theorem bowenCarathMeasure_iUnion_le (f : X → X) (Z : ℕ → Set X) (s : ℝ) (ε : ℝ) :
    bowenCarathMeasure f (⋃ k, Z k) s ε ≤ ∑' k, bowenCarathMeasure f (Z k) s ε := by
  rw [bowenCarathMeasure_def]
  refine iSup_le fun N ↦ (bowenCarathPremeasure_iUnion_le f Z s N ε).trans ?_
  exact tsum_le_tsum fun k ↦ le_iSup (fun n ↦ bowenCarathPremeasure f (Z k) s n ε) N

/-- Countable-union stability of `Dynamics.bowenCarathScaleEntropy` at any scale `ε`. -/
theorem bowenCarathScaleEntropy_iUnion_eq_iSup (f : X → X) (Z : ℕ → Set X) (ε : ℝ) :
    bowenCarathScaleEntropy f (⋃ k, Z k) ε = ⨆ k, bowenCarathScaleEntropy f (Z k) ε := by
  refine le_antisymm ?_ (iSup_le fun k ↦ bowenCarathScaleEntropy_mono_subset (subset_iUnion Z k) ε)
  rcases eq_top_or_lt_top (⨆ k, bowenCarathScaleEntropy f (Z k) ε) with htop | _
  · exact htop ▸ le_top
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_top_or_lt_top c with rfl | hc_fin
  · exact le_top
  lift c to ℝ≥0 using hc_fin.ne
  have hk0 : ∀ k : ℕ, bowenCarathMeasure f (Z k) (c : ℝ) ε = 0 := fun k ↦
    bowenCarathMeasure_eq_zero_of_lt
      ((le_iSup (fun j ↦ bowenCarathScaleEntropy f (Z j) ε) k).trans_lt hc)
  have hU0 : bowenCarathMeasure f (⋃ k, Z k) (c : ℝ) ε = 0 :=
    nonpos_iff_eq_zero.mp ((bowenCarathMeasure_iUnion_le f Z (c : ℝ) ε).trans_eq (by simp [hk0]))
  rw [bowenCarathScaleEntropy_def]
  exact iInf₂_le c hU0

/-- **Countable-union stability of Bowen dimension entropy**:
`bowenTopEntropy f (⋃ k, Z k) = ⨆ k, bowenTopEntropy f (Z k)`. -/
theorem bowenTopEntropy_iUnion_eq_iSup (f : X → X) (Z : ℕ → Set X) :
    bowenTopEntropy f (⋃ k, Z k) = ⨆ k, bowenTopEntropy f (Z k) := by
  simp_rw [bowenTopEntropy_def, bowenCarathScaleEntropy_iUnion_eq_iSup]
  exact iSup_comm

/-- Monotone exhaustion convergence for `Dynamics.bowenTopEntropy`: if `Z : ℕ → Set X` is monotone,
then `bowenTopEntropy f (Z k) → bowenTopEntropy f (⋃ k, Z k)` as `k → ∞`. -/
theorem tendsto_bowenTopEntropy_iUnion_of_monotone (f : X → X) {Z : ℕ → Set X} (hZ : Monotone Z) :
    Tendsto (fun k ↦ bowenTopEntropy f (Z k)) atTop (𝓝 (bowenTopEntropy f (⋃ k, Z k))) := by
  rw [bowenTopEntropy_iUnion_eq_iSup]
  exact tendsto_atTop_iSup fun _ _ hkl ↦ bowenTopEntropy_mono_subset (hZ hkl)

private lemma bowenCarathScaleEntropy_singleton_eq_zero_of_pos (f : X → X) (x : X)
    {ε : ℝ} (hε : 0 < ε) :
    bowenCarathScaleEntropy f {x} ε = 0 := by
  refine nonpos_iff_eq_zero.mp <| le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_top_or_lt_top c with rfl | hc_fin
  · exact le_top
  lift c to ℝ≥0 using hc_fin.ne
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hc)
  have hpre : ∀ N : ℕ, bowenCarathPremeasure f {x} (c : ℝ) N ε ≤
      ENNReal.ofReal (Real.exp (-(c : ℝ) * (N : ℝ))) := fun N ↦ by
    have hcov : ({x} : Set X) ⊆ ⋃ p ∈ ({(x, N)} : Finset (X × ℕ)),
        bowenBall f p.2 p.1 ε := fun y hy ↦ by
      rw [mem_singleton_iff.mp hy]
      exact mem_iUnion₂.mpr ⟨(x, N), Finset.mem_singleton_self _, fun k _ ↦ by simp [hε]⟩
    simpa using bowenCarathPremeasure_le_finset_sum
      (I := {(x, N)}) (fun p hp ↦ by rw [Finset.mem_singleton.mp hp]) hcov
  have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (Real.exp (-(c : ℝ) * (N : ℝ))))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp <| Real.tendsto_exp_atBot.comp <|
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos) tendsto_natCast_atTop_atTop
  have hm0 : bowenCarathMeasure f {x} (c : ℝ) ε = 0 :=
    nonpos_iff_eq_zero.mp <| le_of_tendsto_of_tendsto
      (tendsto_atTop_iSup (bowenCarathPremeasure_monotone_horizon f {x} (c : ℝ) ε))
      hlim (Eventually.of_forall hpre)
  rw [bowenCarathScaleEntropy_def]
  exact iInf₂_le c hm0

/-- Every singleton `{x}` has zero Bowen dimension topological entropy. -/
@[simp] theorem bowenTopEntropy_singleton_eq_zero (f : X → X) (x : X) :
    bowenTopEntropy f {x} = 0 := by
  rw [bowenTopEntropy_def]
  simp [bowenCarathScaleEntropy_singleton_eq_zero_of_pos f x (ε := _) (Subtype.prop _)]

/-- Every countable subset `Z ⊆ X` has zero Bowen dimension topological entropy. -/
theorem bowenTopEntropy_of_countable (f : X → X) {Z : Set X} (hZ : Z.Countable) :
    bowenTopEntropy f Z = 0 := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
  · simp
  obtain ⟨g, rfl⟩ := hZ.exists_eq_range hZ_ne
  have hunion : Set.range g = ⋃ k : ℕ, ({g k} : Set X) := by ext y; simp [eq_comm]
  rw [hunion, bowenTopEntropy_iUnion_eq_iSup]
  simp

/-- Every finite subset `Z ⊆ X` has zero Bowen dimension topological entropy. -/
theorem bowenTopEntropy_of_finite (f : X → X) {Z : Set X} (hZ : Z.Finite) :
    bowenTopEntropy f Z = 0 :=
  bowenTopEntropy_of_countable f hZ.countable

end CountableUnionStability

/-! ## Section 3: Capacity Sandwich Inequalities and Separated-Set Extraction -/

section CapacitySandwichAndExtraction

variable {X : Type*} [PseudoMetricSpace X]

/-- Universal inequality `bowenTopEntropy f Z ≤ lowerCapTopEntropy f Z`. -/
theorem bowenTopEntropy_le_lowerCapTopEntropy (f : X → X) (Z : Set X) :
    bowenTopEntropy f Z ≤ lowerCapTopEntropy f Z :=
  iSup_mono fun ε ↦ bowenCarathScaleEntropy_le_lowerCapScaleEntropy f Z ε.val

/-- Universal inequality `lowerCapTopEntropy f Z ≤ upperCapTopEntropy f Z`. -/
theorem lowerCapTopEntropy_le_upperCapTopEntropy (f : X → X) (Z : Set X) :
    lowerCapTopEntropy f Z ≤ upperCapTopEntropy f Z :=
  iSup_mono fun ε ↦ lowerCapScaleEntropy_le_upperCapScaleEntropy f Z ε.val

/-- Universal inequality `bowenTopEntropy f Z ≤ upperCapTopEntropy f Z`. -/
theorem bowenTopEntropy_le_upperCapTopEntropy (f : X → X) (Z : Set X) :
    bowenTopEntropy f Z ≤ upperCapTopEntropy f Z :=
  (bowenTopEntropy_le_lowerCapTopEntropy f Z).trans (lowerCapTopEntropy_le_upperCapTopEntropy f Z)

/-- For nonempty `Z`, `lowerCapTopEntropy f Z` equals the supremum over `ε > 0` of the lower
exponential growth rate of `n ↦ metricSepMaxcard f Z n ε`. -/
theorem lowerCapTopEntropy_eq_iSup_expGrowthInf_metricSep (f : X → X) {Z : Set X}
    (hZ : Z.Nonempty) :
    lowerCapTopEntropy f Z =
      ⨆ ε : {ε : ℝ // 0 < ε},
        (expGrowthInf fun n ↦ (metricSepMaxcard f Z n ε.val : ℝ≥0∞)).toENNReal := by
  rw [lowerCapTopEntropy_def]
  apply le_antisymm
  · refine iSup_le fun ε ↦ ?_
    rw [lowerCapScaleEntropy_eq_expGrowthInf_metricSpan f hZ ε.val]
    exact le_iSup_of_le ⟨ε.val, ε.property⟩ <| EReal.toENNReal_le_toENNReal <|
      expGrowthInf_monotone fun n ↦
        ENat.toENNReal_mono (metricSpanMincard_le_metricSepMaxcard f Z n ε.property)
  · refine iSup_le fun ε ↦ ?_
    have hle := expGrowthInf_metricSep_two_mul_le_lowerCapScaleEntropy f hZ (half_pos ε.property)
    rw [mul_div_cancel₀ ε.val two_ne_zero] at hle
    exact hle.trans (le_iSup (fun δ : {ε : ℝ // 0 < ε} ↦ lowerCapScaleEntropy f Z δ.val)
      ⟨ε.val / 2, half_pos ε.property⟩)

/-- For nonempty `Z`, `upperCapTopEntropy f Z` equals the supremum over `ε > 0` of the upper
exponential growth rate of `n ↦ metricSepMaxcard f Z n ε`. -/
theorem upperCapTopEntropy_eq_iSup_expGrowthSup_metricSep (f : X → X) {Z : Set X}
    (hZ : Z.Nonempty) :
    upperCapTopEntropy f Z =
      ⨆ ε : {ε : ℝ // 0 < ε},
        (expGrowthSup fun n ↦ (metricSepMaxcard f Z n ε.val : ℝ≥0∞)).toENNReal := by
  rw [upperCapTopEntropy_def]
  apply le_antisymm
  · refine iSup_le fun ε ↦ ?_
    rw [upperCapScaleEntropy_eq_expGrowthSup_metricSpan f hZ ε.val]
    exact le_iSup_of_le ⟨ε.val, ε.property⟩ <| EReal.toENNReal_le_toENNReal <|
      expGrowthSup_monotone fun n ↦
        ENat.toENNReal_mono (metricSpanMincard_le_metricSepMaxcard f Z n ε.property)
  · refine iSup_le fun ε ↦ ?_
    have hle := expGrowthSup_metricSep_two_mul_le_upperCapScaleEntropy f hZ (half_pos ε.property)
    rw [mul_div_cancel₀ ε.val two_ne_zero] at hle
    exact hle.trans (le_iSup (fun δ : {ε : ℝ // 0 < ε} ↦ upperCapScaleEntropy f Z δ.val)
      ⟨ε.val / 2, half_pos ε.property⟩)

/-- Unconditional identity `upperCapTopEntropy f Z = (coverEntropy f Z).toENNReal` for every subset
`Z ⊆ X` on any pseudometric space (with both sides vanishing at `Z = ∅`). -/
theorem upperCapTopEntropy_eq_coverEntropy (f : X → X) (Z : Set X) :
    upperCapTopEntropy f Z = (coverEntropy f Z).toENNReal := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · simp
  rw [upperCapTopEntropy_eq_iSup_expGrowthSup_metricSep f hZ,
    coverEntropy_eq_sSup_metricSep, EReal.toENNReal_sSup_image, Set.image_image, sSup_image,
    iSup_subtype]
  rfl

/-- Unconditional identity `lowerCapTopEntropy f Z = (coverEntropyInf f Z).toENNReal` for every
subset `Z ⊆ X` on any pseudometric space (with both sides vanishing at `Z = ∅`). -/
theorem lowerCapTopEntropy_eq_coverEntropyInf (f : X → X) (Z : Set X) :
    lowerCapTopEntropy f Z = (coverEntropyInf f Z).toENNReal := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · simp
  rw [lowerCapTopEntropy_eq_iSup_expGrowthInf_metricSep f hZ,
    coverEntropyInf_eq_sSup_metricSep, EReal.toENNReal_sSup_image, Set.image_image, sSup_image,
    iSup_subtype]
  rfl

/-- Under forward invariance `MapsTo f Z Z`, `lowerCapTopEntropy f Z` coincides with
`upperCapTopEntropy f Z` and `(coverEntropy f Z).toENNReal`. -/
theorem lowerCapTopEntropy_eq_upperCapTopEntropy_of_mapsTo {f : X → X} {Z : Set X}
    (hf : MapsTo f Z Z) :
    lowerCapTopEntropy f Z = upperCapTopEntropy f Z := by
  rw [lowerCapTopEntropy_eq_coverEntropyInf, upperCapTopEntropy_eq_coverEntropy,
    coverEntropyInf_eq_coverEntropy f hf]

/-- **Quantitative separated-set extraction below `Dynamics.lowerCapTopEntropy`**: if `Z` is
nonempty and `ENNReal.ofReal r < lowerCapTopEntropy f Z`, then there exists a positive threshold
`ξ₁ > 0` such that for every `ξ ∈ Set.Ioc 0 ξ₁`, eventually in `n : ℕ` one has
`ENNReal.ofReal (Real.exp (n * r)) ≤ metricSepMaxcard f Z n (2 * ξ)` together with an explicit
finite `(n, 2 * ξ)`-separated witness `S : Finset X` in `Z` satisfying `exp (n * r) ≤ S.card`. -/
theorem exists_pos_forall_eventually_metricSepMaxcard_ge_of_lt_lowerCapTopEntropy {f : X → X}
    {Z : Set X} (hZ : Z.Nonempty) {r : ℝ} (hr : ENNReal.ofReal r < lowerCapTopEntropy f Z) :
    ∃ ξ₁ > 0, ∀ ξ ∈ Set.Ioc 0 ξ₁, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp ((n : ℝ) * r)) ≤ (metricSepMaxcard f Z n (2 * ξ) : ℝ≥0∞) ∧
        ∃ S : Finset X, (S : Set X) ⊆ Z ∧ IsMetricSeparated f Z n (2 * ξ) S ∧
          Real.exp ((n : ℝ) * r) ≤ (S.card : ℝ) := by
  classical
  -- Step 1: Extract a witness scale `ε₀ > 0` and propagate the strict growth-rate gap to `2 * ξ`.
  rw [lowerCapTopEntropy_eq_iSup_expGrowthInf_metricSep f hZ, lt_iSup_iff] at hr
  obtain ⟨⟨ε₀, hε₀⟩, hlt⟩ := hr
  refine ⟨ε₀ / 2, half_pos hε₀, fun ξ hξ ↦ ?_⟩
  have h2ξ_le : 2 * ξ ≤ ε₀ := by linarith [hξ.2]
  have hmono_sep : expGrowthInf (fun n ↦ (metricSepMaxcard f Z n ε₀ : ℝ≥0∞)) ≤
      expGrowthInf (fun n ↦ (metricSepMaxcard f Z n (2 * ξ) : ℝ≥0∞)) :=
    expGrowthInf_monotone fun n ↦ ENat.toENNReal_mono <| biSup_mono fun _ hs ↦
      ⟨hs.1, fun _ hx _ hy hne ↦
        let ⟨k, hk, hdist⟩ := hs.2 hx hy hne; ⟨k, hk, h2ξ_le.trans hdist⟩⟩
  have hr_er : (r : EReal) < expGrowthInf (fun n ↦ (metricSepMaxcard f Z n (2 * ξ) : ℝ≥0∞)) := by
    have hlt' : ENNReal.ofReal r <
        (expGrowthInf (fun n ↦ (metricSepMaxcard f Z n (2 * ξ) : ℝ≥0∞))).toENNReal :=
      hlt.trans_le (EReal.toENNReal_le_toENNReal hmono_sep)
    have hpos_rhs : (0 : EReal) < expGrowthInf (fun n ↦ (metricSepMaxcard f Z n (2 * ξ) : ℝ≥0∞)) :=
      EReal.toENNReal_pos_iff.mp (zero_le.trans_lt hlt')
    rcases le_or_gt r 0 with hr0 | hr_pos
    · exact (EReal.coe_nonpos.mpr hr0).trans_lt hpos_rhs
    · have hr_eq : (r : EReal) = ((ENNReal.ofReal r : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hr_pos.le]
      rw [hr_eq, ← EReal.coe_toENNReal hpos_rhs.le]
      exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hlt'
  -- Step 2: Insert `r < q < expGrowthInf` to obtain strict eventual bounds `exp (n * r) < s_n`.
  obtain ⟨q, hrq, hq_lt⟩ := EReal.exists_between_coe_real hr_er
  have hrq_real : r < q := EReal.coe_lt_coe_iff.mp hrq
  have hev_q := eventually_exp_le hq_lt
  have hev_strict : ∀ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) * r) < Real.exp ((q : ℝ) * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [mul_comm q (n : ℝ)]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hrq_real hn_pos)
  filter_upwards [hev_q, hev_strict] with n hn_ge hn_lt
  have hexp_eq : EReal.exp ((q : EReal) * (n : EReal)) =
      ENNReal.ofReal (Real.exp (q * (n : ℝ))) := by
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
  rw [hexp_eq] at hn_ge
  have hle_enn : ENNReal.ofReal (Real.exp ((n : ℝ) * r)) ≤
      (metricSepMaxcard f Z n (2 * ξ) : ℝ≥0∞) :=
    (ENNReal.ofReal_le_ofReal hn_lt.le).trans hn_ge
  have hlt_enn : ENNReal.ofReal (Real.exp ((n : ℝ) * r)) <
      (metricSepMaxcard f Z n (2 * ξ) : ℝ≥0∞) :=
    (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hn_lt |>.trans_le hn_ge
  -- Step 3: Extract a finite `(n, 2 * ξ)`-separated witness `S ⊆ Z` from the strict supremum bound.
  refine ⟨hle_enn, ?_⟩
  have hlt_iSup : ENNReal.ofReal (Real.exp ((n : ℝ) * r)) <
      ⨆ (S : Finset X) (_ : IsMetricSeparated f Z n (2 * ξ) S), (S.card : ℝ≥0∞) := by
    simpa only [metricSepMaxcard_def, ENat.toENNReal_iSup, ENat.toENNReal_coe] using hlt_enn
  rw [lt_iSup_iff] at hlt_iSup
  obtain ⟨S, hS_lt⟩ := hlt_iSup
  rw [lt_iSup_iff] at hS_lt
  obtain ⟨hS_sep, hS_card⟩ := hS_lt
  refine ⟨S, hS_sep.1, hS_sep, ?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg S.card)).mp
    (hS_card.le.trans_eq (ENNReal.ofReal_natCast S.card).symm)

end CapacitySandwichAndExtraction

/-! ## Section 4: Pesin Coincidence on Compact Forward-Invariant Subsets -/

section CompactInvariantCoincidence

private lemma coe_restrict_iterate {X : Type*} {f : X → X} {Z : Set X} (hf_inv : MapsTo f Z Z)
    (k : ℕ) (z : Z) :
    (((hf_inv.restrict f Z Z)^[k] z : Z) : X) = f^[k] (z : X) :=
  Function.Semiconj.iterate_right (f := Subtype.val) (fun _ ↦ rfl) k z

variable {X : Type*} [PseudoMetricSpace X]

private lemma bowenCarathScaleEntropy_restrict_le_dim {f : X → X} {Z : Set X}
    (hf_inv : MapsTo f Z Z) (r : ℝ) :
    bowenCarathScaleEntropy (hf_inv.restrict f Z Z) Set.univ (2 * r) ≤
      bowenCarathScaleEntropy f Z r := by
  classical
  let fZ : Z → Z := hf_inv.restrict f Z Z
  rw [bowenCarathScaleEntropy_def, bowenCarathScaleEntropy_def]
  refine iInf_mono fun s ↦ iInf_mono' fun hs ↦
    ⟨nonpos_iff_eq_zero.mp ((iSup_mono fun N ↦ ?_).trans_eq hs), le_rfl⟩
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · have hu : (Set.univ : Set (∅ : Set X)) = ∅ := eq_empty_of_isEmpty _
    rw [hu, bowenCarathPremeasure_empty]; exact zero_le
  · -- Step 1: Recenter each ambient `r`-Bowen ball intersecting `Z` at a point of `Z`.
    refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hN ↦ le_iInf fun hcov ↦ ?_
    let I' : Set (X × ℕ) := {p ∈ I | (bowenBall f p.2 p.1 r ∩ Z).Nonempty}
    have hI'sub : I' ⊆ I := fun _ hp ↦ hp.1
    let g : X × ℕ → Z × ℕ := fun p ↦
      if h : (bowenBall f p.2 p.1 r ∩ Z).Nonempty then (⟨h.some, h.some_mem.2⟩, p.2)
      else (⟨z₀, hz₀⟩, p.2)
    have hg2 : ∀ p, (g p).2 = p.2 := fun p ↦ by dsimp only [g]; split_ifs <;> rfl
    have hgN : ∀ q ∈ g '' I', N ≤ q.2 := by rintro _ ⟨p, hp, rfl⟩; rw [hg2]; exact hN p hp.1
    have hgcov : Set.univ ⊆ ⋃ q ∈ g '' I', bowenBall fZ q.2 q.1 (2 * r) := fun z _ ↦ by
      obtain ⟨p, hpI, hzp⟩ := mem_iUnion₂.mp (hcov z.property)
      have hne : (bowenBall f p.2 p.1 r ∩ Z).Nonempty := ⟨z.val, hzp, z.property⟩
      refine mem_iUnion₂.mpr ⟨g p, ⟨p, ⟨hpI, hne⟩, rfl⟩, fun k hk ↦ ?_⟩
      have hk' : k < p.2 := by rwa [hg2] at hk
      simp only [g, dite_eq_left hne, Subtype.dist_eq, fZ, coe_restrict_iterate]
      linarith [dist_triangle_right (f^[k] z.val) (f^[k] hne.some) (f^[k] p.1),
        hzp k hk', hne.some_mem.1 k hk']
    -- Step 2: Compare Carathéodory weight sums via an injective right-inverse on `g '' I'`.
    have htsum_img : (∑' q : g '' I', ENNReal.ofReal (Real.exp (-(s : ℝ) * (q.val.2 : ℝ)))) ≤
        ∑' p : I', ENNReal.ofReal (Real.exp (-(s : ℝ) * (p.val.2 : ℝ))) := by
      have hinv : ∀ q : g '' I', ∃ p : I', g p.val = q.val := by
        rintro ⟨q, p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩
      choose sec hsec using hinv
      have hinj : Function.Injective sec :=
        fun _ _ h ↦ Subtype.ext (by rw [← hsec _, ← hsec _, h])
      have heq : ∀ q : g '' I', ENNReal.ofReal (Real.exp (-(s : ℝ) * (q.val.2 : ℝ))) =
          ENNReal.ofReal (Real.exp (-(s : ℝ) * ((sec q).val.2 : ℝ))) := fun q ↦ by
        rw [← congrArg Prod.snd (hsec q), hg2 (sec q).val]
      simp_rw [heq]
      exact tsum_comp_le_tsum_of_injective hinj
        (fun p : I' ↦ ENNReal.ofReal (Real.exp (-(s : ℝ) * (p.val.2 : ℝ))))
    exact (bowenCarathPremeasure_le_tsum ((hI.mono hI'sub).image g) hgN hgcov).trans <|
      htsum_img.trans (tsum_comp_le_tsum_of_injective (Set.inclusion_injective hI'sub)
        (fun p : I ↦ ENNReal.ofReal (Real.exp (-(s : ℝ) * (p.val.2 : ℝ)))))

private lemma capCarathPremeasure_le_restrict_dim {f : X → X} {Z : Set X} (hf_inv : MapsTo f Z Z)
    (s : ℝ) (N : ℕ) (r : ℝ) :
    capCarathPremeasure f Z s N r ≤
      capCarathPremeasure (hf_inv.restrict f Z Z) Set.univ s N r := by
  rw [capCarathPremeasure_eq_metricSpanMincard_mul, capCarathPremeasure_eq_metricSpanMincard_mul]
  refine mul_le_mul_left (ENat.toENNReal_mono ?_) _
  rw [metricSpanMincard_def, metricSpanMincard_def]
  refine le_iInf₂ fun t ht ↦ ?_
  classical
  have hspan : IsMetricSpanning f Z N r (t.image Subtype.val : Set X) := fun y hy ↦ by
    obtain ⟨z, hzt, hyz⟩ := ht ⟨y, hy⟩ (mem_univ _)
    refine ⟨z.val, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hzt), fun k hk ↦ ?_⟩
    have hlt := hyz k hk
    rwa [Subtype.dist_eq, coe_restrict_iterate, coe_restrict_iterate] at hlt
  exact (iInf₂_le (t.image Subtype.val) hspan).trans (Nat.cast_le.mpr Finset.card_image_le)

private lemma upperCapScaleEntropy_le_bowenCarathScaleEntropy_of_isCompact {f : X → X}
    (hf_cont : Continuous f) {K : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hf_inv : MapsTo f K K) {ε : ℝ} (hε : 0 < ε) :
    upperCapScaleEntropy f K (2 * ε) ≤ bowenCarathScaleEntropy f K (ε / 8) := by
  classical
  -- Step 1: Build a finite open cover `𝒰` of `K` with diameter `≤ ε` and Lebesgue number `≥ ε / 4`.
  let fK : K → K := hf_inv.restrict f K K
  have hfK_cont : Continuous fK :=
    Continuous.subtype_mk (hf_cont.comp continuous_subtypeVal) (fun z ↦ hf_inv z.property)
  have hK_cspace : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ (X := K)).totallyBounded (ε / 4) (by positivity)
  let 𝒰 : Finset (Set K) := ht_fin.toFinset.image (fun c ↦ Metric.ball c (ε / 2))
  have h𝒰_cov : IsOpenCover (Set.univ : Set K) (𝒰 : Set (Set K)) := by
    refine ⟨fun U hU ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
      exact Metric.isOpen_ball
    · obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (ht_cov hx)
      refine mem_sUnion.mpr ⟨Metric.ball c (ε / 2), Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (ht_fin.mem_toFinset.mpr hct)), Metric.mem_ball.mpr ?_⟩
      have hlt := Metric.mem_ball.mp hxc; linarith
  have h𝒰_diam : ∀ U ∈ (𝒰 : Set (Set K)), IsBounded U ∧ Metric.diam U ≤ ε := fun U hU ↦ by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
    exact ⟨Metric.isBounded_ball,
      (Metric.diam_ball (half_pos hε).le).trans (by ring_nf; exact le_rfl)⟩
  have h𝒰_leb : ∀ x : K, ∃ U ∈ (𝒰 : Set (Set K)), Metric.ball x (ε / 4) ⊆ U := fun x ↦ by
    obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
    refine ⟨Metric.ball c (ε / 2), Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (ht_fin.mem_toFinset.mpr hct)), fun y hy ↦ ?_⟩
    rw [Metric.mem_ball] at hxc hy ⊢; linarith [dist_triangle y x c]
  -- Step 2: Chain ambient restriction, Pesin open-cover coincidence on `K`, and intrinsic lifting.
  have : Nonempty K := hK_ne.to_subtype
  have hpesin := openCoverCarathEntropy_eq_capEntropies hfK_cont isCompact_univ
    Set.univ_nonempty (mapsTo_univ fK _) h𝒰_cov
  have h1 : upperCapScaleEntropy f K (2 * ε) ≤ upperCapScaleEntropy fK Set.univ (2 * ε) := by
    rw [upperCapScaleEntropy_def, upperCapScaleEntropy_def]
    exact iInf_mono fun s ↦ iInf_mono' fun hs ↦
      ⟨nonpos_iff_eq_zero.mp ((limsup_le_limsup (Eventually.of_forall fun N ↦
        capCarathPremeasure_le_restrict_dim hf_inv (s : ℝ) N (2 * ε))).trans_eq hs), le_rfl⟩
  have h2 : upperCapScaleEntropy fK Set.univ (2 * ε) ≤
      bowenCarathScaleEntropy fK Set.univ (ε / 4) :=
    calc upperCapScaleEntropy fK Set.univ (2 * ε)
        ≤ openCoverUpperCapEntropy fK Set.univ (𝒰 : Set (Set K)) :=
          upperCapScaleEntropy_le_openCoverUpperCapEntropy hε h𝒰_diam
      _ = openCoverCarathEntropy fK Set.univ (𝒰 : Set (Set K)) := (hpesin.1.trans hpesin.2).symm
      _ ≤ bowenCarathScaleEntropy fK Set.univ (ε / 4) :=
          openCoverCarathEntropy_le_bowenCarathScaleEntropy h𝒰_leb
  have h3 : bowenCarathScaleEntropy fK Set.univ (ε / 4) ≤ bowenCarathScaleEntropy f K (ε / 8) := by
    simpa [show (2 : ℝ) * (ε / 8) = ε / 4 by ring] using
      bowenCarathScaleEntropy_restrict_le_dim hf_inv (ε / 8)
  exact h1.trans (h2.trans h3)

/-- **Pesin–Bowen Coincidence Theorem (Bowen dimension entropy)**: on any compact forward-invariant
subset `K` of a pseudometric space under a continuous map `f`,
`bowenTopEntropy f K = (coverEntropy f K).toENNReal` (vanishing when `K = ∅`, where
`coverEntropy f ∅ = ⊥` and `⊥.toENNReal = 0`). -/
theorem bowenTopEntropy_eq_coverEntropy {f : X → X} (hf_cont : Continuous f) {K : Set X}
    (hK_comp : IsCompact K) (hf_inv : MapsTo f K K) :
    bowenTopEntropy f K = (coverEntropy f K).toENNReal := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp
  rw [← upperCapTopEntropy_eq_coverEntropy]
  refine le_antisymm (bowenTopEntropy_le_upperCapTopEntropy f K) ?_
  rw [upperCapTopEntropy_def]
  refine iSup_le fun ε ↦ ?_
  have hε2 : 0 < ε.val / 2 := half_pos ε.property
  have hle := upperCapScaleEntropy_le_bowenCarathScaleEntropy_of_isCompact
    hf_cont hK_comp hK_ne hf_inv hε2
  rw [mul_div_cancel₀ ε.val two_ne_zero] at hle
  exact hle.trans (bowenCarathScaleEntropy_le_bowenTopEntropy f K (by positivity))

/-- **Pesin–Bowen Coincidence Theorem (lower capacity entropy)**: on any forward-invariant subset
`K` (in particular any compact forward-invariant subset),
`lowerCapTopEntropy f K = (coverEntropy f K).toENNReal`. -/
theorem lowerCapTopEntropy_eq_coverEntropy {f : X → X} {K : Set X} (hf_inv : MapsTo f K K) :
    lowerCapTopEntropy f K = (coverEntropy f K).toENNReal := by
  rw [lowerCapTopEntropy_eq_upperCapTopEntropy_of_mapsTo hf_inv, upperCapTopEntropy_eq_coverEntropy]

/-- Four-way coincidence `bowenTopEntropy = lowerCapTopEntropy = upperCapTopEntropy =
(coverEntropy f K).toENNReal` on compact forward-invariant subsets under continuous maps. -/
theorem bowenTopEntropy_eq_lowerCapTopEntropy_of_isCompact {f : X → X} (hf_cont : Continuous f)
    {K : Set X} (hK_comp : IsCompact K) (hf_inv : MapsTo f K K) :
    bowenTopEntropy f K = lowerCapTopEntropy f K ∧
      lowerCapTopEntropy f K = upperCapTopEntropy f K ∧
      upperCapTopEntropy f K = (coverEntropy f K).toENNReal :=
  ⟨(bowenTopEntropy_eq_coverEntropy hf_cont hK_comp hf_inv).trans
      (lowerCapTopEntropy_eq_coverEntropy hf_inv).symm,
    lowerCapTopEntropy_eq_upperCapTopEntropy_of_mapsTo hf_inv,
    upperCapTopEntropy_eq_coverEntropy f K⟩

end CompactInvariantCoincidence

/-! ## Section 5: Nontrivial Zero, Positive, and Noncompact Separation Witnesses -/

section NontrivialWitnesses

/-- On any totally bounded subset `Z` of a pseudometric space (for instance `[0, 1] ⊆ ℝ`), the
identity map has zero Bowen dimension topological entropy. -/
theorem bowenTopEntropy_id_eq_zero {X : Type*} [PseudoMetricSpace X] {Z : Set X}
    (hZ_tb : TotallyBounded Z) :
    bowenTopEntropy (id : X → X) Z = 0 := by
  rw [bowenTopEntropy_def]
  simp [bowenCarathScaleEntropy_id_eq_zero hZ_tb (Subtype.prop _)]

/-- On the one-sided full binary shift `(ℕ → Bool, Dynamics.oneSidedShift)` equipped with
`Dynamics.oneSidedShiftMetricSpace Bool`, the Bowen dimension topological entropy is strictly
positive (`0 < bowenTopEntropy`). -/
theorem bowenTopEntropy_oneSidedShift_bool_pos :
    let _ := oneSidedShiftMetricSpace Bool
    0 < bowenTopEntropy (oneSidedShift (A := Bool)) Set.univ := by
  let _ := oneSidedShiftMetricSpace Bool
  exact bowenCarathScaleEntropy_oneSidedShift_bool_pos.trans_le
    (bowenCarathScaleEntropy_le_bowenTopEntropy (oneSidedShift (A := Bool)) Set.univ
      (by norm_num : (0 : ℝ) < 1 / 2))

/-- The forward-invariant countable dense subset of `ℕ → Bool` consisting of eventually-`false`
binary sequences. -/
@[expose] def eventuallyFalseShiftSet : Set (ℕ → Bool) :=
  {x : ℕ → Bool | ∃ N : ℕ, ∀ k ≥ N, x k = false}

/-- Definitional unfolding of `Dynamics.eventuallyFalseShiftSet`. -/
theorem eventuallyFalseShiftSet_def :
    eventuallyFalseShiftSet = {x : ℕ → Bool | ∃ N : ℕ, ∀ k ≥ N, x k = false} := rfl

/-- Membership characterization for `Dynamics.eventuallyFalseShiftSet`. -/
theorem mem_eventuallyFalseShiftSet_iff {x : ℕ → Bool} :
    x ∈ eventuallyFalseShiftSet ↔ ∃ N : ℕ, ∀ k ≥ N, x k = false := Iff.rfl

/-- `Dynamics.eventuallyFalseShiftSet` is forward-invariant under `Dynamics.oneSidedShift`. -/
theorem mapsTo_oneSidedShift_eventuallyFalseShiftSet :
    MapsTo (oneSidedShift (A := Bool)) eventuallyFalseShiftSet eventuallyFalseShiftSet := by
  rintro x ⟨N, hxN⟩
  exact ⟨N, fun k hk ↦ by rw [oneSidedShift_apply]; exact hxN (k + 1) (by omega)⟩

/-- `Dynamics.eventuallyFalseShiftSet` is countable. -/
theorem countable_eventuallyFalseShiftSet : eventuallyFalseShiftSet.Countable := by
  have hunion : eventuallyFalseShiftSet =
      ⋃ N : ℕ, (fun w : Fin N → Bool ↦ fun k : ℕ ↦ if hk : k < N then w ⟨k, hk⟩ else false) ''
        Set.univ := by
    ext x; simp only [mem_eventuallyFalseShiftSet_iff, mem_iUnion, mem_image, mem_univ, true_and]
    refine ⟨fun ⟨N, hxN⟩ ↦ ⟨N, fun k ↦ x k.val, funext fun k ↦ ?_⟩, ?_⟩
    · by_cases hk : k < N
      · exact dite_eq_left hk
      · rw [dite_eq_right hk, hxN k (by omega)]
    · rintro ⟨N, w, rfl⟩; exact ⟨N, fun k hk ↦ dite_eq_right (by omega)⟩
  rw [hunion]
  exact countable_iUnion fun N ↦ (Set.to_countable _).image _

/-- `Dynamics.eventuallyFalseShiftSet` is dense in `ℕ → Bool` under
`Dynamics.oneSidedShiftMetricSpace Bool`. -/
theorem dense_eventuallyFalseShiftSet :
    let _ := oneSidedShiftMetricSpace Bool
    Dense eventuallyFalseShiftSet := by
  let _ := oneSidedShiftMetricSpace Bool
  refine Metric.dense_iff.mpr fun x ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  let y : ℕ → Bool := fun k ↦ if k < N then x k else false
  refine ⟨y, ?_, ⟨N, fun k hk ↦ ite_eq_right (by omega)⟩⟩
  rw [Metric.mem_ball]
  by_cases hne : y = x
  · rw [hne, dist_self]; exact hε
  · have hfd : N ≤ PiNat.firstDiff y x := by
      by_contra hlt
      exact PiNat.apply_firstDiff_ne hne (ite_eq_left (Nat.lt_of_not_ge hlt))
    calc dist y x = (1 / 2 : ℝ) ^ PiNat.firstDiff y x := PiNat.dist_eq_of_ne hne
      _ ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hfd
      _ < ε := hN

/-- On `Dynamics.eventuallyFalseShiftSet`, `Dynamics.bowenTopEntropy` vanishes by countable-set
vanishing. -/
theorem bowenTopEntropy_eventuallyFalseShiftSet_eq_zero :
    let _ := oneSidedShiftMetricSpace Bool
    bowenTopEntropy (oneSidedShift (A := Bool)) eventuallyFalseShiftSet = 0 := by
  let _ := oneSidedShiftMetricSpace Bool
  exact bowenTopEntropy_of_countable (oneSidedShift (A := Bool)) countable_eventuallyFalseShiftSet

/-- On `Dynamics.eventuallyFalseShiftSet`, `Dynamics.lowerCapTopEntropy` is strictly positive. -/
theorem lowerCapTopEntropy_eventuallyFalseShiftSet_pos :
    let _ := oneSidedShiftMetricSpace Bool
    0 < lowerCapTopEntropy (oneSidedShift (A := Bool)) eventuallyFalseShiftSet := by
  classical
  let _ := oneSidedShiftMetricSpace Bool
  -- Step 1: Embed all `2 ^ n` binary words of length `n` into `(n, 1)`-separated sequences in `Z₀`.
  have hne : eventuallyFalseShiftSet.Nonempty := ⟨fun _ ↦ false, 0, fun _ _ ↦ rfl⟩
  have hcard_ge : ∀ n : ℕ, 1 ≤ n →
      ((2 ^ n : ℕ) : ℕ∞) ≤
        metricSepMaxcard (oneSidedShift (A := Bool)) eventuallyFalseShiftSet n 1 := fun n _ ↦ by
    let embed : (Fin n → Bool) → (ℕ → Bool) := fun w k ↦ if hk : k < n then w ⟨k, hk⟩ else false
    have hinj : Function.Injective embed := fun w₁ w₂ heq ↦ funext fun j ↦ by
      simpa [embed, j.isLt] using congrFun heq j.val
    let S : Finset (ℕ → Bool) := (Finset.univ : Finset (Fin n → Bool)).image embed
    have hS_sep : IsMetricSeparated (oneSidedShift (A := Bool))
        eventuallyFalseShiftSet n 1 (S : Set (ℕ → Bool)) := by
      refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact ⟨n, fun k hk ↦ dite_eq_right (by omega)⟩
      · obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h ↦ hxy (congrArg embed h))
        refine ⟨j.val, j.isLt, ?_⟩
        have h0_ne : ((oneSidedShift (A := Bool))^[j.val] (embed w₁)) 0 ≠
            ((oneSidedShift (A := Bool))^[j.val] (embed w₂)) 0 := by
          simpa [oneSidedShift_iterate_apply, embed, j.isLt] using hj
        have hne_s : (oneSidedShift (A := Bool))^[j.val] (embed w₁) ≠
            (oneSidedShift (A := Bool))^[j.val] (embed w₂) := fun h ↦ h0_ne (congrFun h 0)
        have hfd : PiNat.firstDiff ((oneSidedShift (A := Bool))^[j.val] (embed w₁))
            ((oneSidedShift (A := Bool))^[j.val] (embed w₂)) = 0 := by
          by_contra hpos
          exact h0_ne (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
        rw [PiNat.dist_eq_of_ne hne_s, hfd, pow_zero]
    have hScard : S.card = 2 ^ n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    exact hScard ▸ le_iSup₂ (f := fun (s : Finset (ℕ → Bool))
      (_ : IsMetricSeparated (oneSidedShift (A := Bool)) eventuallyFalseShiftSet n 1 s) ↦
        (s.card : ℕ∞)) S hS_sep
  -- Step 2: Deduce `log 2 ≤ expGrowthInf (s_n)` at scale `ε = 1` and bound `lowerCapTopEntropy`.
  have hpow : ENNReal.log (2 : ℝ≥0∞) ≤
      expGrowthInf (fun n : ℕ ↦
        (metricSepMaxcard (oneSidedShift (A := Bool)) eventuallyFalseShiftSet n 1 : ℝ≥0∞)) := by
    rw [← expGrowthInf_pow (b := (2 : ℝ≥0∞))]
    exact expGrowthInf_eventually_monotone <| eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have h1 := ENat.toENNReal_mono (hcard_ge n hn)
      rwa [ENat.toENNReal_coe, Nat.cast_pow, Nat.cast_ofNat] at h1⟩
  have hlog_pos : (0 : ℝ≥0∞) < (ENNReal.log (2 : ℝ≥0∞)).toENNReal := by
    rw [EReal.toENNReal_pos_iff]
    exact ENNReal.zero_lt_log_iff.mpr one_lt_two
  refine hlog_pos.trans_le ?_
  rw [lowerCapTopEntropy_eq_iSup_expGrowthInf_metricSep (oneSidedShift (A := Bool)) hne]
  exact (EReal.toENNReal_le_toENNReal hpow).trans
    (le_iSup (fun ε : {ε : ℝ // 0 < ε} ↦
      (expGrowthInf fun n ↦
        (metricSepMaxcard (oneSidedShift (A := Bool)) eventuallyFalseShiftSet n ε.val :
          ℝ≥0∞)).toENNReal)
      ⟨1, zero_lt_one⟩)

/-- **Strict noncompact separation witness**: on the forward-invariant countable dense subset
`Dynamics.eventuallyFalseShiftSet` of `ℕ → Bool`, `bowenTopEntropy = 0 < lowerCapTopEntropy`,
demonstrating that compactness cannot be omitted in `Dynamics.bowenTopEntropy_eq_coverEntropy`. -/
theorem bowenTopEntropy_eventuallyFalseShiftSet_lt_lowerCapTopEntropy :
    let _ := oneSidedShiftMetricSpace Bool
    bowenTopEntropy (oneSidedShift (A := Bool)) eventuallyFalseShiftSet <
      lowerCapTopEntropy (oneSidedShift (A := Bool)) eventuallyFalseShiftSet := by
  dsimp only
  let _ := oneSidedShiftMetricSpace Bool
  have h0 : bowenTopEntropy (oneSidedShift (A := Bool)) eventuallyFalseShiftSet = 0 :=
    bowenTopEntropy_eventuallyFalseShiftSet_eq_zero
  rw [h0]
  exact lowerCapTopEntropy_eventuallyFalseShiftSet_pos

end NontrivialWitnesses

end Dynamics
