module

public import PaperLib.Probability.SkorokhodSpace.Compactness
public import PaperLib.Probability.SkorokhodSpace.IntervalUniform
public import Mathlib.MeasureTheory.Measure.Tight

import Mathlib.Topology.Metrizable.Uniformity

/-!
# Rescaling, Metric-Space Moduli, and Arzelà–Ascoli Compactness on `SkorokhodIcc`

Establishes compactness, modulus, tightness-extraction, path-lifting, and compact-exhaustion
results for `ProbabilityTheory.SkorokhodIcc T E` ($D([0, T], E)$) under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.skorokhodIccUniformEquivIccOne`,
  `PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne`: uniform and topological linear
  time-rescaling equivalences $D([0, T], E) \simeq D([0, 1], E)$ for $T > 0$.
- `PaperLib.ProbabilityTheory.SkorokhodIcc.modulus3`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.stepModulus`: metric-space three-point modulus $w''$
  and $\delta$-sparse step-partition modulus $w'$ on $D([0, 1], E)$.

## Main results

- **Tightness extraction and 1D modulus bounds**:
  `PaperLib.ProbabilityTheory.SkorokhodD01.tendsto_skorokhodStepModulus_nhdsGT_zero`,
  `PaperLib.ProbabilityTheory.SkorokhodD01.isCompact_bddAbove_supAbsFunctional`,
  `PaperLib.ProbabilityTheory.SkorokhodD01.isCompact_exists_skorokhodStepModulus_lt`,
  `PaperLib.ProbabilityTheory.skorokhodModulus3_le_of_skorokhodStepModulus_lt`,
  `PaperLib.ProbabilityTheory.abs_sub_zero_lt_of_skorokhodStepModulus_lt`,
  `PaperLib.ProbabilityTheory.abs_sub_one_sub_lt_of_skorokhodStepModulus_lt`,
  `PaperLib.MeasureTheory.IsTightMeasureSet.exists_supAbs_le_of_skorokhodIcc`, and
  `PaperLib.MeasureTheory.IsTightMeasureSet.exists_skorokhodStepModulus_lt_of_skorokhodIcc`.
- **Coordinate three-point modulus algebra**:
  `PaperLib.ProbabilityTheory.SkorokhodIcc.min_sup_abs_le_two_mul_of_pair` and
  `PaperLib.ProbabilityTheory.SkorokhodIcc.min_sum_sq_le_of_pair`.
- **Metric-space moduli and Arzelà–Ascoli compactness**:
  `PaperLib.ProbabilityTheory.SkorokhodIcc.exists_osc_partition`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.stepModulus_le_of_modulus3`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.stepModulus_le_of_entourage`, and
  `PaperLib.ProbabilityTheory.SkorokhodIcc.isCompact_closure_of_compact_eval_and_stepModulus`.
- **Path lifting and measure-exhaustion uniqueness**:
  `PaperLib.ProbabilityTheory.SkorokhodIcc.exists_lift_of_isCompact_range` and
  `PaperLib.MeasureTheory.eq_of_map_eq_of_isCompact_exhaustion`.

## References

* [P. Billingsley, *Convergence of Probability Measures*][billingsley1999] (1999), 2nd ed.,
  John Wiley & Sons, New York, Chapter 3 (§§12–16), ISBN 0-471-19745-9.
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence* (1986),
  John Wiley & Sons, New York, Chapter 3 (§§5–6), ISBN 0-471-08186-8.
* A. Jakubowski, *On the Skorokhod topology*, Ann. Inst. H. Poincaré Probab. Statist. **22**
  (1986), no. 3, 263–285.
* I. Mitoma, *Tightness of probabilities on $C([0,1]; \mathcal{S}')$ and
  $D([0,1]; \mathcal{S}')$*, Ann. Probab. **11** (1983), no. 4, 989–999.

## Tags

Skorokhod space, cadlag paths, Arzelà–Ascoli compactness, tightness, modulus of continuity
-/

public section

open Filter Set MeasureTheory TopologicalSpace
open scoped NNReal ENNReal Topology Uniformity unitInterval

open ProbabilityTheory
open ProbabilityTheory.SkorokhodD01 (exists_osc_partition)
open ProbabilityTheory.SkorokhodIcc (TimeChange uniformity_hasBasis nhds_hasBasis
  skorokhodEntourage skorokhodEntourage_mono map const)

namespace PaperLib

namespace ProbabilityTheory

section PartitionHelper

private lemma exists_mem_Ico_part {k : ℕ} {s : Fin (k + 2) → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ j : Fin (k + 1), s j.castSucc ≤ x ∧ x < s j.succ := by
  classical
  let S := Finset.univ.filter fun i : Fin (k + 2) ↦ s i ≤ x
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
  let m := S.max' hne
  have hm_le : s m ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  have hm_lt : m < Fin.last (k + 1) := by
    by_contra! hge; rw [le_antisymm (Fin.le_last m) hge, hs1] at hm_le; linarith
  let j : Fin (k + 1) := ⟨m.val, hm_lt⟩; have hcs : j.castSucc = m := Fin.ext rfl
  refine ⟨j, hcs.symm ▸ hm_le, ?_⟩; by_contra! hle
  exact not_lt_of_ge (Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
    (show m < j.succ from hcs ▸ j.castSucc_lt_succ)

end PartitionHelper

/-! ### Part 1: Rescaling Equivalence on $[0, T]$ for Uniform State Spaces -/

section RescaleGeneral

/-- Uniform equivalence $D([0, T], E) \simeq_u D([0, 1], E)$ ($T > 0$) for any uniform space
$E$, given by linear time rescaling $u \mapsto u T$. -/
@[expose] noncomputable def skorokhodIccUniformEquivIccOne {T : ℝ} (hT : 0 < T) {E : Type*}
    [UniformSpace E] : SkorokhodIcc T E ≃ᵤ SkorokhodIcc 1 E where
  toFun x := ⟨x ∘ iccZeroOneOrderIso T hT,
    isCadlag_comp_orderIso x.isCadlag (iccZeroOneOrderIso T hT)⟩
  invFun f := ⟨f ∘ (iccZeroOneOrderIso T hT).symm,
    isCadlag_comp_orderIso f.isCadlag (iccZeroOneOrderIso T hT).symm⟩
  left_inv x := by ext t; simp
  right_inv f := by ext u; simp
  uniformContinuous_toFun := by
    refine (SkorokhodIcc.uniformity_hasBasis.tendsto_iff
      SkorokhodIcc.uniformity_hasBasis).mpr fun q ⟨hq1, hq2⟩ ↦ ?_
    refine ⟨(q.1 * T, q.2), ⟨mul_pos hq1 hT, hq2⟩, fun ⟨x, y⟩ ⟨γ, hγt, hγu⟩ ↦ ?_⟩
    let γ1 : SkorokhodIcc.TimeChange 1 :=
      (iccZeroOneOrderIso T hT).trans (γ.trans (iccZeroOneOrderIso T hT).symm)
    refine ⟨γ1, fun u ↦ ?_, fun u ↦ ?_⟩
    · have ht := hγt (iccZeroOneOrderIso T hT u)
      have hsub : (γ1 u : ℝ) - (u : ℝ) =
          ((γ (iccZeroOneOrderIso T hT u) : ℝ) - (u : ℝ) * T) / T := by
        change (γ (iccZeroOneOrderIso T hT u) : ℝ) / T - (u : ℝ) = _; field_simp [hT.ne']
      rw [hsub, abs_div, abs_of_pos hT, div_lt_iff₀ hT]
      simpa [coe_iccZeroOneOrderIso] using ht
    · simpa [γ1] using hγu (iccZeroOneOrderIso T hT u)
  uniformContinuous_invFun := by
    refine (SkorokhodIcc.uniformity_hasBasis.tendsto_iff
      SkorokhodIcc.uniformity_hasBasis).mpr fun q ⟨hq1, hq2⟩ ↦ ?_
    refine ⟨(q.1 / T, q.2), ⟨div_pos hq1 hT, hq2⟩, fun ⟨f, g⟩ ⟨γ, hγt, hγu⟩ ↦ ?_⟩
    let γT : SkorokhodIcc.TimeChange T :=
      (iccZeroOneOrderIso T hT).symm.trans (γ.trans (iccZeroOneOrderIso T hT))
    refine ⟨γT, fun t ↦ ?_, fun t ↦ ?_⟩
    · have ht := hγt ((iccZeroOneOrderIso T hT).symm t)
      have hsub : (γT t : ℝ) - (t : ℝ) =
          ((γ ((iccZeroOneOrderIso T hT).symm t) : ℝ) - (t : ℝ) / T) * T := by
        change (γ ((iccZeroOneOrderIso T hT).symm t) : ℝ) * T - (t : ℝ) = _; field_simp [hT.ne']
      rw [hsub, abs_mul, abs_of_pos hT, ← lt_div_iff₀ hT]
      simpa [coe_iccZeroOneOrderIso_symm] using ht
    · simpa [γT] using hγu ((iccZeroOneOrderIso T hT).symm t)

@[simp, grind =]
lemma skorokhodIccUniformEquivIccOne_apply {T : ℝ} (hT : 0 < T) {E : Type*} [UniformSpace E]
    (x : SkorokhodIcc T E) (u : I) :
    skorokhodIccUniformEquivIccOne hT x u = x (iccZeroOneOrderIso T hT u) := rfl

@[simp, grind =]
lemma skorokhodIccUniformEquivIccOne_symm_apply {T : ℝ} (hT : 0 < T) {E : Type*} [UniformSpace E]
    (f : SkorokhodIcc 1 E) (t : Icc (0 : ℝ) T) :
    (skorokhodIccUniformEquivIccOne hT).symm f t = f ((iccZeroOneOrderIso T hT).symm t) := rfl

/-- Homeomorphism $D([0, T], E) \simeq_t D([0, 1], E)$ ($T > 0$) for any uniform space $E$. -/
@[expose] noncomputable def skorokhodIccEquivIccOne {T : ℝ} (hT : 0 < T) {E : Type*}
    [UniformSpace E] : SkorokhodIcc T E ≃ₜ SkorokhodIcc 1 E :=
  (skorokhodIccUniformEquivIccOne hT).toHomeomorph

@[simp, grind =]
lemma skorokhodIccEquivIccOne_apply {T : ℝ} (hT : 0 < T) {E : Type*} [UniformSpace E]
    (x : SkorokhodIcc T E) (u : I) :
    skorokhodIccEquivIccOne hT x u = x (iccZeroOneOrderIso T hT u) := rfl

@[simp, grind =]
lemma skorokhodIccEquivIccOne_symm_apply {T : ℝ} (hT : 0 < T) {E : Type*} [UniformSpace E]
    (f : SkorokhodIcc 1 E) (t : Icc (0 : ℝ) T) :
    (skorokhodIccEquivIccOne hT).symm f t = f ((iccZeroOneOrderIso T hT).symm t) := rfl

end RescaleGeneral

/-! ### Part 2: Tightness Extraction and 1D Modulus Bounds -/

namespace SkorokhodD01

/-- For every $f \in \mathcal{D}[0, 1]$ and $\varepsilon > 0$, there exists $\delta \in (0, 1)$
with $w'(f, \delta) < \varepsilon$. -/
theorem tendsto_skorokhodStepModulus_nhdsGT_zero (f : SkorokhodD01) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ skorokhodStepModulus f δ < ε := by
  rcases exists_osc_partition f (half_pos hε) with ⟨k, t, ht0, ht1, ht_mono, ht_osc⟩
  let g : Fin (k + 1) → ℝ := fun j ↦ (t j.succ : ℝ) - (t j.castSucc : ℝ)
  let gap : ℝ := Finset.univ.inf' Finset.univ_nonempty g
  have hgap_pos : 0 < gap :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ sub_pos.mpr (ht_mono j.castSucc_lt_succ)
  have hgap_le : gap ≤ 1 := by
    have h0 := Finset.inf'_le g (Finset.mem_univ (0 : Fin (k + 1)))
    linarith [(t (0 : Fin (k + 1)).succ).property.2, (t (0 : Fin (k + 1)).castSucc).property.1]
  refine ⟨gap / 2, half_pos hgap_pos, by linarith, ?_⟩
  refine (skorokhodStepModulus_le_of_partition (half_pos hε).le ht0 ht1 (fun j ↦ ?_)
    fun j u v hu1 hu2 hv1 hv2 ↦ (ht_osc j u v hu1 hu2 hv1 hv2).le).trans_lt (half_lt_self hε)
  linarith [Finset.inf'_le g (Finset.mem_univ j)]

/-- On any compact $K \subseteq \mathcal{D}[0, 1]$, `supAbsFunctional` is bounded above. -/
theorem isCompact_bddAbove_supAbsFunctional {K : Set SkorokhodD01} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f ∈ K, supAbsFunctional f ≤ M := by
  obtain ⟨B, hB⟩ := (hK.image continuous_supAbsFunctional).bddAbove
  exact ⟨max B 0, le_max_right _ _, fun f hf ↦ (hB ⟨f, hf, rfl⟩).trans (le_max_left _ _)⟩

/-- On any compact $K \subseteq \mathcal{D}[0, 1]$, `skorokhodStepModulus` vanishes uniformly. -/
theorem isCompact_exists_skorokhodStepModulus_lt {K : Set SkorokhodD01} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ f ∈ K, skorokhodStepModulus f δ < ε := by
  let U : ℕ → Set SkorokhodD01 := fun n ↦ {f | skorokhodStepModulus f (1 / ((n : ℝ) + 2)) < ε}
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦
    isOpen_skorokhodStepModulus_lt (by rw [div_lt_one (by positivity)]; linarith) ε
  have hU_cov : K ⊆ ⋃ n : ℕ, U n := fun f _ ↦ by
    rcases tendsto_skorokhodStepModulus_nhdsGT_zero f hε with ⟨δ₀, hδ₀, _, hmod⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ₀
    have hle : 1 / ((n : ℝ) + 2) ≤ δ₀ :=
      (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hn.le
    exact mem_iUnion.mpr ⟨n, (skorokhodStepModulus_mono f hle).trans_lt hmod⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open hU_cov
  let N : ℕ := t.sup id
  refine ⟨1 / ((N : ℝ) + 2), by positivity, by rw [div_lt_one (by positivity)]; linarith,
    fun f hf ↦ ?_⟩
  rcases mem_iUnion₂.mp (ht hf) with ⟨n, hn, hfn⟩
  have hnN : 1 / ((N : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) (by
      have hle : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.le_sup (f := id) hn); linarith)
  exact (skorokhodStepModulus_mono f hnN).trans_lt hfn

end SkorokhodD01

/-- Upper bound $w''(f, \delta) \le \varepsilon$ from $w'(f, \delta) < \varepsilon$ for
$\delta < 1$. -/
theorem skorokhodModulus3_le_of_skorokhodStepModulus_lt {f : SkorokhodD01} {δ ε : ℝ}
    (hδ1 : δ < 1) (h : skorokhodStepModulus f δ < ε) :
    skorokhodModulus3 f δ ≤ ε := by
  have hε : 0 < ε := (skorokhodStepModulus_nonneg f δ).trans_lt h
  refine skorokhodModulus3_le hε.le fun t₁ t t₂ h1 h2 hlen ↦ ?_
  rcases exists_partition_of_skorokhodStepModulus_lt hδ1 h with ⟨k, p, hp0, hp1, hgap, hosc⟩
  have hp0' : (p 0 : ℝ) = 0 := congrArg Subtype.val hp0
  have hp1' : (p (Fin.last (k + 1)) : ℝ) = 1 := congrArg Subtype.val hp1
  have hlen' : (t₂ : ℝ) - (t₁ : ℝ) ≤ δ := hlen
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := t₂)) with rfl | ht₂_lt
  · rcases eq_or_lt_of_le h2 with rfl | ht_lt
    · simpa using hε.le
    · rcases exists_mem_Ico_part (s := fun i ↦ (p i : ℝ)) hp0' hp1' t.property.1 ht_lt with
        ⟨j, hj1, hj2⟩
      have hj1' : p j.castSucc ≤ t₁ := by
        by_contra! hlt
        linarith [hgap j, show (p j.succ : ℝ) ≤ 1 from (p j.succ).property.2,
          show (t₁ : ℝ) < p j.castSucc from hlt, show (1 : ℝ) - (t₁ : ℝ) ≤ δ from hlen']
      exact (min_le_left _ _).trans (hosc j t t₁ hj1 hj2 hj1' (h1.trans_lt hj2)).le
  · rcases exists_mem_Ico_part (s := fun i ↦ (p i : ℝ)) hp0' hp1' t.property.1
        (h2.trans_lt ht₂_lt) with ⟨j, hj1, hj2⟩
    by_cases ht₁ : p j.castSucc ≤ t₁
    · exact (min_le_left _ _).trans (hosc j t t₁ hj1 hj2 ht₁ (h1.trans_lt hj2)).le
    · have ht₂ : t₂ < p j.succ := by
        by_contra! hle
        linarith [hgap j, show (t₁ : ℝ) < p j.castSucc from not_le.mp ht₁,
          show (p j.succ : ℝ) ≤ t₂ from hle]
      exact (min_le_right _ _).trans (hosc j t₂ t (hj1.trans h2) ht₂ hj1 hj2).le

/-- Initial oscillation bound $|f(s) - f(0)| < \varepsilon$ for $s < \delta$ whenever
$w'(f, \delta) < \varepsilon$ ($\delta \in (0, 1)$). -/
lemma abs_sub_zero_lt_of_skorokhodStepModulus_lt {f : SkorokhodD01} {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (h : skorokhodStepModulus f δ < ε) :
    ∀ s : I, (s : ℝ) < δ → |f s - f 0| < ε := by
  rcases exists_partition_of_skorokhodStepModulus_lt hδ1 h with ⟨k, p, hp0, _, hgap, hosc⟩
  intro s hs
  have h1 : δ < (p (0 : Fin (k + 1)).succ : ℝ) := by simpa [hp0] using hgap 0
  exact hosc 0 s 0 (hp0 ▸ s.property.1) (hs.trans h1) hp0.le (by exact_mod_cast hδ0.trans h1)

/-- Terminal oscillation bound $|f(s) - f(1 - \delta)| < \varepsilon$ for $s \in [1 - \delta, 1)$
whenever $w'(f, \delta) < \varepsilon$ ($\delta \in (0, 1)$). -/
lemma abs_sub_one_sub_lt_of_skorokhodStepModulus_lt {f : SkorokhodD01} {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (h : skorokhodStepModulus f δ < ε) :
    ∀ s : I, 1 - δ ≤ (s : ℝ) → s < 1 →
      |f s - f ⟨1 - δ, by linarith, by linarith⟩| < ε := by
  rcases exists_partition_of_skorokhodStepModulus_lt hδ1 h with ⟨k, p, _, hp1, hgap, hosc⟩
  intro s hs1 hs2
  have hlast : (p (Fin.last k).succ : ℝ) = 1 := by rw [Fin.succ_last, hp1]; rfl
  have hcs : (p (Fin.last k).castSucc : ℝ) < 1 - δ := by linarith [hgap (Fin.last k)]
  have hp_lt : p (Fin.last k).succ = 1 := by rw [Fin.succ_last, hp1]
  have hpt_lt : (⟨1 - δ, by linarith, by linarith⟩ : I) < p (Fin.last k).succ :=
    hp_lt.symm ▸ (Subtype.coe_lt_coe.mp (by change 1 - δ < 1; linarith) :
      (⟨1 - δ, by linarith, by linarith⟩ : I) < 1)
  exact hosc (Fin.last k) s ⟨1 - δ, by linarith, by linarith⟩
    (hcs.le.trans hs1) (hp_lt ▸ hs2) hcs.le hpt_lt

end ProbabilityTheory

namespace MeasureTheory.IsTightMeasureSet

open PaperLib.ProbabilityTheory

/-- Extract a uniform supremum bound on `SkorokhodIcc T ℝ` ($T > 0$) from tightness. -/
theorem exists_supAbs_le_of_skorokhodIcc {T : ℝ} (hT : 0 < T)
    {S : Set (Measure (SkorokhodIcc T ℝ))} (hS : IsTightMeasureSet S)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ μ ∈ S,
      μ {x | M < supAbsFunctional (skorokhodIccEquivD01 hT x)} ≤ η := by
  rcases isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hS η hη with
    ⟨K, hK, hK_le⟩
  rcases SkorokhodD01.isCompact_bddAbove_supAbsFunctional
      (hK.image (skorokhodIccEquivD01 hT).continuous) with ⟨M, hM0, hM⟩
  refine ⟨M, hM0, fun μ hμ ↦ (measure_mono fun x hx ↦ ?_).trans (hK_le μ hμ)⟩
  exact fun hxK ↦ not_lt_of_ge (hM _ ⟨x, hxK, rfl⟩) hx

/-- Extract a uniform step-modulus gauge $\delta \in (0, 1)$ on `SkorokhodIcc T ℝ` ($T > 0$) from
tightness. -/
theorem exists_skorokhodStepModulus_lt_of_skorokhodIcc {T : ℝ} (hT : 0 < T)
    {S : Set (Measure (SkorokhodIcc T ℝ))} (hS : IsTightMeasureSet S)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ μ ∈ S,
      μ {x | ε ≤ skorokhodStepModulus (skorokhodIccEquivD01 hT x) δ} ≤ η := by
  rcases isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hS η hη with
    ⟨K, hK, hK_le⟩
  rcases SkorokhodD01.isCompact_exists_skorokhodStepModulus_lt
      (hK.image (skorokhodIccEquivD01 hT).continuous) hε with ⟨δ, hδ0, hδ1, hδ⟩
  refine ⟨δ, hδ0, hδ1, fun μ hμ ↦ (measure_mono fun x hx ↦ ?_).trans (hK_le μ hμ)⟩
  exact fun hxK ↦ not_lt_of_ge hx (hδ _ ⟨x, hxK, rfl⟩)

end MeasureTheory.IsTightMeasureSet

namespace ProbabilityTheory.SkorokhodIcc

/-! ### Part 3: Coordinate Three-Point Modulus Algebra -/

section CoordAlgebra

/-- If every coordinate $i \in F$ and every pairwise sum $(i, j)$ ($i \ne j$) satisfy
$\min(|a_i|, |b_i|) \le \eta$ and $\min(|a_i + a_j|, |b_i + b_j|) \le \eta$, then
$\min(|a_i|, |b_j|) \le 2\eta$ for all $i, j \in F$. -/
theorem min_sup_abs_le_two_mul_of_pair {ι : Type*} (F : Finset ι) (a b : ι → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (h1 : ∀ i ∈ F, min |a i| |b i| ≤ η)
    (h2 : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → min |a i + a j| |b i + b j| ≤ η) :
    ∀ i ∈ F, ∀ j ∈ F, min |a i| |b j| ≤ 2 * η := by
  intro i hi j hj
  by_cases hij : i = j
  · subst hij; exact (h1 i hi).trans (by linarith)
  · by_contra! hgt
    have hai : 2 * η < |a i| := (lt_min_iff.mp hgt).1
    have hbj : 2 * η < |b j| := (lt_min_iff.mp hgt).2
    have hbi : |b i| ≤ η := by
      rcases min_cases |a i| |b i| with ⟨_, _h⟩ | ⟨_h, _⟩ <;> linarith [h1 i hi]
    have haj : |a j| ≤ η := by
      rcases min_cases |a j| |b j| with ⟨_h, _⟩ | ⟨_, _h⟩ <;> linarith [h1 j hj]
    have ha1 := abs_add_le (a i + a j) (-a j); rw [add_neg_cancel_right, abs_neg] at ha1
    have hb1 := abs_add_le (b j + b i) (-b i)
    rw [add_neg_cancel_right, abs_neg, add_comm (b j) (b i)] at hb1
    exact not_lt_of_ge (h2 i hi j hj hij) (lt_min (by linarith) (by linarith))

/-- Sum-of-squares corollary of `min_sup_abs_le_two_mul_of_pair`:
$\min\bigl(\sum_{i \in F} a_i^2,\, \sum_{i \in F} b_i^2\bigr) \le |F| \cdot (2\eta)^2$. -/
theorem min_sum_sq_le_of_pair {ι : Type*} (F : Finset ι) (a b : ι → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (h1 : ∀ i ∈ F, min |a i| |b i| ≤ η)
    (h2 : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → min |a i + a j| |b i + b j| ≤ η) :
    min (∑ i ∈ F, a i ^ 2) (∑ i ∈ F, b i ^ 2) ≤ (F.card : ℝ) * (2 * η) ^ 2 := by
  have hpair := min_sup_abs_le_two_mul_of_pair F a b hη h1 h2
  by_cases ha : ∀ i ∈ F, |a i| ≤ 2 * η
  · refine (min_le_left _ _).trans ?_
    calc ∑ i ∈ F, a i ^ 2 ≤ ∑ _i ∈ F, (2 * η) ^ 2 := Finset.sum_le_sum fun i hi ↦ by
          rw [← sq_abs (a i)]; exact sq_le_sq' (by linarith [abs_nonneg (a i)]) (ha i hi)
      _ = (F.card : ℝ) * (2 * η) ^ 2 := by simp
  · push Not at ha; rcases ha with ⟨i₀, hi₀, hai₀⟩
    refine (min_le_right _ _).trans ?_
    calc ∑ j ∈ F, b j ^ 2 ≤ ∑ _j ∈ F, (2 * η) ^ 2 := Finset.sum_le_sum fun j hj ↦ by
          have hbj : |b j| ≤ 2 * η := by
            rcases min_cases |a i₀| |b j| with ⟨_, _h⟩ | ⟨_h, _⟩ <;> linarith [hpair i₀ hi₀ j hj]
          rw [← sq_abs (b j)]; exact sq_le_sq' (by linarith [abs_nonneg (b j)]) hbj
      _ = (F.card : ℝ) * (2 * η) ^ 2 := by simp

end CoordAlgebra

/-! ### Part 4: Metric-Space Moduli and Arzelà–Ascoli Compactness on $D([0, 1], E)$ -/

section MetricModuli

variable {E : Type*} [PseudoMetricSpace E]

private lemma exists_dist_bound (f : SkorokhodIcc 1 E) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t : I, dist (f t) (f 0) ≤ R := by
  have hbdd := isBounded_image_of_isCadlag_of_isCompact f.isCadlag isCompact_univ
  rcases (Metric.isBounded_iff_subset_closedBall (f 0)).mp hbdd with ⟨R, hR⟩
  exact ⟨max R 0, le_max_right _ _, fun t ↦
    (Metric.mem_closedBall.mp (hR ⟨t, mem_univ t, rfl⟩)).trans (le_max_left _ _)⟩

/-- Billingsley's three-point modulus on $D([0, 1], E)$ for a pseudometric space $E$. -/
@[expose] noncomputable def modulus3 (f : SkorokhodIcc 1 E) (δ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ t₁ t t₂ : I, t₁ ≤ t ∧ t ≤ t₂ ∧ (t₂ : ℝ) - (t₁ : ℝ) ≤ δ ∧
    r = min (dist (f t) (f t₁)) (dist (f t₂) (f t))}

private lemma modulus3_def (f : SkorokhodIcc 1 E) (δ : ℝ) :
    modulus3 f δ =
      sSup {r : ℝ | ∃ t₁ t t₂ : I, t₁ ≤ t ∧ t ≤ t₂ ∧ (t₂ : ℝ) - (t₁ : ℝ) ≤ δ ∧
        r = min (dist (f t) (f t₁)) (dist (f t₂) (f t))} := rfl

lemma min_dist_le_modulus3 (f : SkorokhodIcc 1 E) {δ : ℝ} {t₁ t t₂ : I}
    (h1 : t₁ ≤ t) (h2 : t ≤ t₂) (hδ : (t₂ : ℝ) - (t₁ : ℝ) ≤ δ) :
    min (dist (f t) (f t₁)) (dist (f t₂) (f t)) ≤ modulus3 f δ := by
  obtain ⟨R, _, hR⟩ := exists_dist_bound f
  refine le_csSup ⟨2 * R, ?_⟩ ⟨t₁, t, t₂, h1, h2, hδ, rfl⟩
  rintro _ ⟨a, b, c, _, _, _, rfl⟩
  exact (min_le_left _ _).trans
    (by linarith [dist_triangle_right (f b) (f a) (f 0), hR b, hR a])

lemma modulus3_nonneg (f : SkorokhodIcc 1 E) (δ : ℝ) : 0 ≤ modulus3 f δ := by
  by_cases hδ : 0 ≤ δ
  · simpa using min_dist_le_modulus3 f (t₁ := 0) (t := 0) (t₂ := 0) le_rfl le_rfl (by simpa)
  · rw [modulus3_def, show {r : ℝ | ∃ t₁ t t₂ : I, t₁ ≤ t ∧ t ≤ t₂ ∧
        (t₂ : ℝ) - (t₁ : ℝ) ≤ δ ∧ r = min (dist (f t) (f t₁)) (dist (f t₂) (f t))} = ∅ by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t₁ t t₂ h1 h2 _ _; linarith [show (t₁ : ℝ) ≤ (t₂ : ℝ) from h1.trans h2],
      Real.sSup_empty]

lemma modulus3_le {f : SkorokhodIcc 1 E} {δ c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t₁ t t₂ : I, t₁ ≤ t → t ≤ t₂ → (t₂ : ℝ) - (t₁ : ℝ) ≤ δ →
      min (dist (f t) (f t₁)) (dist (f t₂) (f t)) ≤ c) : modulus3 f δ ≤ c :=
  Real.sSup_le (by rintro _ ⟨t₁, t, t₂, h1, h2, hδ, rfl⟩; exact h t₁ t t₂ h1 h2 hδ) hc

lemma modulus3_mono (f : SkorokhodIcc 1 E) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    modulus3 f δ₁ ≤ modulus3 f δ₂ :=
  modulus3_le (modulus3_nonneg f δ₂) fun _ _ _ h1 h2 hle ↦
    min_dist_le_modulus3 f h1 h2 (hle.trans hδ)

@[simp]
lemma modulus3_const (c : E) (δ : ℝ) : modulus3 (const c : SkorokhodIcc 1 E) δ = 0 :=
  le_antisymm (modulus3_le le_rfl fun _ _ _ _ _ _ ↦ by simp) (modulus3_nonneg _ δ)

/-- Billingsley's $\delta$-sparse step-partition modulus on $D([0, 1], E)$ for a pseudometric
space $E$. -/
@[expose] noncomputable def stepModulus (f : SkorokhodIcc 1 E) (δ : ℝ) : ℝ :=
  if δ < 1 then
    sInf {c : ℝ | 0 ≤ c ∧ ∃ (k : ℕ) (t : Fin (k + 2) → I),
      t 0 = 0 ∧ t (Fin.last (k + 1)) = 1 ∧ StrictMono t ∧
      (∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
      ∀ (j : Fin (k + 1)) (u v : I),
        t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ →
          dist (f u) (f v) ≤ c}
  else sSup {r : ℝ | ∃ u v : I, u < 1 ∧ v < 1 ∧ r = dist (f u) (f v)}

private lemma stepModulus_def (f : SkorokhodIcc 1 E) (δ : ℝ) :
    stepModulus f δ =
      if δ < 1 then
        sInf {c : ℝ | 0 ≤ c ∧ ∃ (k : ℕ) (t : Fin (k + 2) → I),
          t 0 = 0 ∧ t (Fin.last (k + 1)) = 1 ∧ StrictMono t ∧
          (∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
          ∀ (j : Fin (k + 1)) (u v : I),
            t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ →
              dist (f u) (f v) ≤ c}
      else sSup {r : ℝ | ∃ u v : I, u < 1 ∧ v < 1 ∧ r = dist (f u) (f v)} := rfl

private lemma bddAbove_oscIco (f : SkorokhodIcc 1 E) :
    BddAbove {r : ℝ | ∃ u v : I, u < 1 ∧ v < 1 ∧ r = dist (f u) (f v)} := by
  obtain ⟨R, _, hR⟩ := exists_dist_bound f
  refine ⟨2 * R, ?_⟩
  rintro _ ⟨u, v, _, _, rfl⟩
  linarith [dist_triangle_right (f u) (f v) (f 0), hR u, hR v]

private lemma stepModulusSet_nonempty (f : SkorokhodIcc 1 E) {δ : ℝ} (hδ : δ < 1) :
    {c : ℝ | 0 ≤ c ∧ ∃ (k : ℕ) (t : Fin (k + 2) → I),
      t 0 = 0 ∧ t (Fin.last (k + 1)) = 1 ∧ StrictMono t ∧
      (∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
      ∀ (j : Fin (k + 1)) (u v : I),
        t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ →
          dist (f u) (f v) ≤ c}.Nonempty := by
  obtain ⟨R, hR0, hR⟩ := exists_dist_bound f
  exact ⟨2 * R, by linarith, 0, ![0, 1], rfl, rfl,
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j; norm_num,
    fun j ↦ by fin_cases j; simpa using hδ,
    fun _ u v _ _ _ _ ↦ by linarith [dist_triangle_right (f u) (f v) (f 0), hR u, hR v]⟩

lemma stepModulus_nonneg (f : SkorokhodIcc 1 E) (δ : ℝ) : 0 ≤ stepModulus f δ := by
  rw [stepModulus_def]; split_ifs
  · exact Real.sInf_nonneg fun _ hc ↦ hc.1
  · exact le_csSup (bddAbove_oscIco f) ⟨0, 0, by norm_num, by norm_num, by simp⟩

lemma stepModulus_le_of_partition {f : SkorokhodIcc 1 E} {δ c : ℝ} (hc : 0 ≤ c)
    {k : ℕ} {t : Fin (k + 2) → I} (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1)
    (ht_mono : StrictMono t) (hgap : ∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ))
    (hosc : ∀ (j : Fin (k + 1)) (u v : I),
      t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ → dist (f u) (f v) ≤ c) :
    stepModulus f δ ≤ c := by
  have hδ : δ < 1 := by
    linarith [hgap 0, (t (0 : Fin (k + 1)).succ).property.2, (t (0 : Fin (k +
        1)).castSucc).property.1]
  rw [stepModulus_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hδ).elim]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hc, k, t, ht0, ht1, ht_mono, hgap, hosc⟩

lemma exists_partition_of_stepModulus_lt {f : SkorokhodIcc 1 E} {δ ε : ℝ}
    (hδ : δ < 1) (h : stepModulus f δ < ε) :
    ∃ (k : ℕ) (t : Fin (k + 2) → I),
      t 0 = 0 ∧ t (Fin.last (k + 1)) = 1 ∧ StrictMono t ∧
      (∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
      ∀ (j : Fin (k + 1)) (u v : I),
        t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ →
          dist (f u) (f v) < ε := by
  rw [stepModulus_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hδ).elim] at h
  rcases exists_lt_of_csInf_lt (stepModulusSet_nonempty f hδ) h with
    ⟨c, ⟨_, k, t, ht0, ht1, ht_mono, hgap, hosc⟩, hcε⟩
  exact ⟨k, t, ht0, ht1, ht_mono, hgap, fun j u v hu1 hu2 hv1 hv2 ↦
    (hosc j u v hu1 hu2 hv1 hv2).trans_lt hcε⟩

lemma stepModulus_mono (f : SkorokhodIcc 1 E) {δ₁ δ₂ : ℝ} (h12 : δ₁ ≤ δ₂) :
    stepModulus f δ₁ ≤ stepModulus f δ₂ := by
  by_cases hδ₂ : δ₂ < 1
  · have hδ₁ : δ₁ < 1 := h12.trans_lt hδ₂
    simp only [stepModulus_def, hδ₁, hδ₂, ↓reduceIte]
    refine csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ (stepModulusSet_nonempty f hδ₂) ?_
    rintro c ⟨hc, k, t, ht0, ht1, ht_mono, hgap, hosc⟩
    exact ⟨hc, k, t, ht0, ht1, ht_mono, fun j ↦ h12.trans_lt (hgap j), hosc⟩
  · by_cases hδ₁ : δ₁ < 1
    · rw [show stepModulus f δ₂ =
        sSup {r : ℝ | ∃ u v : I, u < 1 ∧ v < 1 ∧ r = dist (f u) (f v)} by
        simp only [stepModulus_def, hδ₂, ↓reduceIte]]
      exact stepModulus_le_of_partition (k := 0) (t := ![0, 1])
        (le_csSup (bddAbove_oscIco f) ⟨0, 0, by norm_num, by norm_num, by simp⟩) rfl rfl
        (Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j; norm_num)
        (fun j ↦ by fin_cases j; simpa using hδ₁)
        (fun j u v _ hu2 _ hv2 ↦ by
          fin_cases j; exact le_csSup (bddAbove_oscIco f) ⟨u, v, hu2, hv2, rfl⟩)
    · simp only [stepModulus_def, hδ₁, hδ₂, ↓reduceIte, le_rfl]

@[simp]
lemma stepModulus_const (c : E) (δ : ℝ) : stepModulus (const c : SkorokhodIcc 1 E) δ = 0 := by
  refine le_antisymm ?_ (stepModulus_nonneg _ δ)
  by_cases hδ : δ < 1
  · exact stepModulus_le_of_partition (k := 0) (t := ![0, 1]) le_rfl rfl rfl
      (Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j; norm_num)
      (fun j ↦ by fin_cases j; simpa using hδ) (fun _ _ _ _ _ _ _ ↦ by simp)
  · rw [stepModulus_def, ite_eq_right_iff.mpr fun hnot ↦ (hδ hnot).elim]
    exact Real.sSup_le (by rintro _ ⟨_, _, _, _, rfl⟩; simp) le_rfl

private def IsOscPartIcc (f : SkorokhodIcc 1 E) (ε b : ℝ) (k : ℕ) (t : Fin (k + 2) → I) : Prop :=
  t 0 = 0 ∧ (t (Fin.last (k + 1)) : ℝ) = b ∧ StrictMono t ∧
    ∀ (j : Fin (k + 1)) (u v : I),
      t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ → dist (f u) (f v) < ε

private lemma snoc_isOscPartIcc {f : SkorokhodIcc 1 E} {ε b₀ : ℝ} {k : ℕ} {t : Fin (k + 2) → I}
    (ht : IsOscPartIcc f ε b₀ k t) {b : I} (hb : t (Fin.last (k + 1)) < b)
    (hb_osc : ∀ u v : I, t (Fin.last (k + 1)) ≤ u → u < b →
      t (Fin.last (k + 1)) ≤ v → v < b → dist (f u) (f v) < ε) :
    IsOscPartIcc f ε (b : ℝ) (k + 1) (Fin.snoc t b) := by
  have hcs : ∀ i : Fin (k + 2), (Fin.snoc t b : Fin (k + 3) → I) i.castSucc = t i :=
    fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ I) b t i
  have hlast : (Fin.snoc t b : Fin (k + 3) → I) (Fin.last (k + 2)) = b :=
    Fin.snoc_last (α := fun _ ↦ I) b t
  refine ⟨by rw [← Fin.castSucc_zero, hcs, ht.1], congrArg Subtype.val hlast,
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ Fin.lastCases
      (by rw [Fin.succ_last, hlast, hcs]; exact hb)
      (fun i ↦ by rw [Fin.succ_castSucc, hcs, hcs]; exact ht.2.2.1 i.castSucc_lt_succ) j,
    fun j ↦ Fin.lastCases
      (fun u v hu1 hu2 hv1 hv2 ↦ by
        rw [hcs] at hu1 hv1; rw [Fin.succ_last, hlast] at hu2 hv2; exact hb_osc u v hu1 hu2 hv1 hv2)
      (fun i u v hu1 hu2 hv1 hv2 ↦ by
        rw [hcs] at hu1 hv1; rw [Fin.succ_castSucc, hcs] at hu2 hv2
        exact ht.2.2.2 i u v hu1 hu2 hv1 hv2) j⟩

/-- Every càdlàg path $f \in D([0, 1], E)$ admits a finite strictly increasing partition of $[0, 1]$
on each half-open cell of which the oscillation of $f$ is strictly less than $\varepsilon$. -/
theorem exists_osc_partition (f : SkorokhodIcc 1 E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (t : Fin (k + 2) → I),
      t 0 = 0 ∧ t (Fin.last (k + 1)) = 1 ∧ StrictMono t ∧
      ∀ (j : Fin (k + 1)) (u v : I),
        t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ →
          dist (f u) (f v) < ε := by
  have hright : ∀ (t : I) (η : ℝ), 0 < η →
      ∃ δ > 0, ∀ s : I, t ≤ s → (s : ℝ) < (t : ℝ) + δ → dist (f s) (f t) < η := fun t η hη ↦ by
    rcases Metric.tendsto_nhdsWithin_nhds.mp (f.isRightContinuous t) η hη with ⟨δ, hδ, hδ_lt⟩
    refine ⟨δ, hδ, fun s hts hs ↦ ?_⟩
    rcases eq_or_lt_of_le hts with rfl | hlt
    · simpa using hη
    · exact hδ_lt hlt (by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr (show (t : ℝ) < s from hlt))]
        linarith)
  let A : Set ℝ := {b | 0 < b ∧ b ≤ 1 ∧ ∃ k t, IsOscPartIcc f ε b k t}
  have hA_ne : A.Nonempty := by
    rcases hright 0 (ε / 2) (half_pos hε) with ⟨δ, hδ, hδ_lt⟩
    let d : ℝ := min δ 1; have hd_pos : 0 < d := lt_min hδ zero_lt_one
    refine ⟨d, hd_pos, min_le_right δ 1, 0, ![0, ⟨d, hd_pos.le, min_le_right δ 1⟩], rfl, rfl,
      Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j; exact hd_pos,
      fun j u v _ hu2 _ hv2 ↦ ?_⟩
    fin_cases j
    have hu := hδ_lt u unitInterval.nonneg'
      (by linarith [show (u : ℝ) < d from hu2, min_le_left δ 1, show ((0 : I) : ℝ) = 0 from rfl])
    have hv := hδ_lt v unitInterval.nonneg'
      (by linarith [show (v : ℝ) < d from hv2, min_le_left δ 1, show ((0 : I) : ℝ) = 0 from rfl])
    linarith [dist_triangle_right (f u) (f v) (f 0)]
  have hA_bdd : BddAbove A := ⟨1, fun _ hb ↦ hb.2.1⟩
  let tStar : ℝ := sSup A
  have htStar_pos : 0 < tStar := by
    rcases hA_ne with ⟨b₀, hb₀⟩; exact hb₀.1.trans_le (le_csSup hA_bdd hb₀)
  have htStar_le : tStar ≤ 1 := csSup_le hA_ne fun _ hb ↦ hb.2.1
  let tStarI : I := ⟨tStar, htStar_pos.le, htStar_le⟩
  have htStar_mem : tStar ∈ A := by
    rcases f.isCadlag.tendsto_nhdsLT tStarI with ⟨L, hL⟩
    rcases Metric.tendsto_nhdsWithin_nhds.mp hL (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hδ₁_lt⟩
    rcases exists_lt_of_lt_csSup hA_ne (sub_lt_self tStar hδ₁) with ⟨b, hbA, hb_gt⟩
    rcases eq_or_lt_of_le (le_csSup hA_bdd hbA) with rfl | hb_lt
    · exact hbA
    · rcases hbA with ⟨_, _, k, t, ht⟩
      refine ⟨htStar_pos, htStar_le, k + 1, Fin.snoc t tStarI, snoc_isOscPartIcc ht
        (by rw [← Subtype.coe_lt_coe, ht.2.1]; exact hb_lt) fun u v hu1 hu2 hv1 hv2 ↦ ?_⟩
      have hdist : ∀ w : I, t (Fin.last (k + 1)) ≤ w → w < tStarI → dist (f w) L < ε / 2 :=
        fun w hw1 hw2 ↦ hδ₁_lt hw2 (by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr (Subtype.coe_lt_coe.mpr hw2))]
          linarith [show b ≤ (w : ℝ) from ht.2.1 ▸ hw1])
      linarith [dist_triangle_right (f u) (f v) L, hdist u hu1 hu2, hdist v hv1 hv2]
  have htStar_eq_one : tStar = 1 := by
    by_contra hne
    have htStar_lt : tStarI < 1 := lt_of_le_of_ne htStar_le fun h ↦ hne (congrArg Subtype.val h)
    rcases hright tStarI (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, hδ₂_lt⟩
    let d₂ : ℝ := min δ₂ (1 - tStar); have hd₂_pos : 0 < d₂ := lt_min hδ₂ (sub_pos.mpr htStar_lt)
    have hnext_le : tStar + d₂ ≤ 1 := by linarith [min_le_right δ₂ (1 - tStar)]
    let nextI : I := ⟨tStar + d₂, by linarith, hnext_le⟩
    rcases htStar_mem with ⟨_, _, k, t, ht⟩
    have hlt_next : t (Fin.last (k + 1)) < nextI := by
      rw [← Subtype.coe_lt_coe, ht.2.1]; change tStar < tStar + d₂; linarith
    have hmem : tStar + d₂ ∈ A :=
      ⟨by linarith, hnext_le, k + 1, Fin.snoc t nextI,
        snoc_isOscPartIcc ht hlt_next fun u v hu1 hu2 hv1 hv2 ↦ by
          have hu := hδ₂_lt u (by change tStar ≤ (u : ℝ); rw [← ht.2.1]; exact hu1)
            (by linarith [show (u : ℝ) < tStar + d₂ from hu2, min_le_left δ₂ (1 - tStar)])
          have hv := hδ₂_lt v (by change tStar ≤ (v : ℝ); rw [← ht.2.1]; exact hv1)
            (by linarith [show (v : ℝ) < tStar + d₂ from hv2, min_le_left δ₂ (1 - tStar)])
          linarith [dist_triangle_right (f u) (f v) (f tStarI)]⟩
    linarith [le_csSup hA_bdd hmem]
  rcases htStar_mem with ⟨_, _, k, t, ht⟩
  exact ⟨k, t, ht.1, Subtype.ext (ht.2.1.trans htStar_eq_one), ht.2.2.1, ht.2.2.2⟩

private lemma exists_split_of_modulus3 (f : SkorokhodIcc 1 E) {η M : ℝ}
    (hM : 0 ≤ M) (hw3 : modulus3 f η ≤ M) {a b : I} (hab : a ≤ b)
    (hlen : (b : ℝ) - (a : ℝ) ≤ η) :
    ∃ tStar : I, a ≤ tStar ∧ tStar ≤ b ∧
      (∀ u : I, a ≤ u → u < tStar → dist (f u) (f a) ≤ M) ∧
      (∀ u v : I, tStar ≤ u → u ≤ b → tStar ≤ v → v ≤ b → dist (f u) (f v) ≤ 2 * M) := by
  let S : Set ℝ := {x : ℝ | ∃ t : I, a ≤ t ∧ t ≤ b ∧ (t : ℝ) = x ∧ M < dist (f t) (f a)}
  by_cases hS : S.Nonempty
  · have hS_bdd : BddBelow S := ⟨(a : ℝ), by rintro _ ⟨t, hat, _, rfl, _⟩; exact hat⟩
    let xStar : ℝ := sInf S
    have ha_le : (a : ℝ) ≤ xStar := le_csInf hS (by rintro _ ⟨t, hat, _, rfl, _⟩; exact hat)
    have hle_b : xStar ≤ (b : ℝ) := by
      rcases hS with ⟨_, t, _, htb, rfl, _⟩
      exact (csInf_le hS_bdd ⟨t, ‹_›, htb, rfl, ‹_›⟩).trans htb
    let tStar : I := ⟨xStar, a.property.1.trans ha_le, hle_b.trans b.property.2⟩
    have hleft : ∀ u : I, a ≤ u → u < tStar → dist (f u) (f a) ≤ M := fun u hau hut ↦ by
      by_contra! hgt
      exact not_lt_of_ge (csInf_le hS_bdd ⟨u, hau, hut.le.trans hle_b, rfl, hgt⟩) hut
    have huv_le : ∀ p q : I, tStar < p → p ≤ q → q ≤ b → dist (f p) (f q) ≤ 2 * M := by
      intro p q htp hpq hqb
      rcases exists_lt_of_csInf_lt hS (show xStar < (p : ℝ) from htp) with
        ⟨_, ⟨s, has, _, rfl, _⟩, hsp⟩
      have hsp' : s ≤ p := le_of_lt (show (s : ℝ) < p from hsp)
      have hmp := (min_dist_le_modulus3 f has hsp'
        (by linarith [show (p : ℝ) ≤ b from hpq.trans hqb])).trans hw3
      have hmq := (min_dist_le_modulus3 f has (hsp'.trans hpq)
        (by linarith [show (q : ℝ) ≤ b from hqb])).trans hw3
      have hp_le : dist (f p) (f s) ≤ M := by
        rcases min_cases (dist (f s) (f a)) (dist (f p) (f s)) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have hq_le : dist (f q) (f s) ≤ M := by
        rcases min_cases (dist (f s) (f a)) (dist (f q) (f s)) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      linarith [dist_triangle_right (f p) (f q) (f s)]
    have hright_gt : ∀ u v : I, tStar < u → u ≤ b → tStar < v → v ≤ b → dist (f u) (f v) ≤ 2 * M :=
      fun u v htu hub htv hvb ↦ (le_total u v).elim (fun h ↦ huv_le u v htu h hvb)
        (fun h ↦ dist_comm (f u) (f v) ▸ huv_le v u htv h hub)
    have hstar_v : ∀ v : I, tStar < v → v ≤ b → dist (f tStar) (f v) ≤ 2 * M := fun v htv hvb ↦ by
      have : (𝓝[>] tStar).NeBot := nhdsGT_neBot_of_exists_gt ⟨v, htv⟩
      refine le_of_tendsto ((f.isRightContinuous tStar).dist tendsto_const_nhds) ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds htv)] with u h1 h2
      exact hright_gt u v h1 (h2.le.trans hvb) htv hvb
    refine ⟨tStar, ha_le, hle_b, hleft, fun u v htu hub htv hvb ↦ ?_⟩
    rcases eq_or_lt_of_le htu with rfl | htu' <;> rcases eq_or_lt_of_le htv with rfl | htv'
    · simpa using by linarith
    · exact hstar_v v htv' hvb
    · rw [dist_comm]; exact hstar_v u htu' hub
    · exact hright_gt u v htu' hub htv' hvb
  · exact ⟨b, hab, le_rfl, fun u hau hub ↦ by by_contra! hgt; exact hS ⟨u, u, hau, hub.le, rfl,
    hgt⟩,
      fun u v hu1 hu2 hv1 hv2 ↦ by rw [le_antisymm hu2 hu1, le_antisymm hv2 hv1]; simpa using hM⟩

private lemma exists_sparse_partition_from (f : SkorokhodIcc 1 E) {δ M : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hM : 0 ≤ M) (hw3 : modulus3 f (3 * δ) ≤ M)
    (h1 : ∀ s : I, 1 - 4 * δ ≤ (s : ℝ) → s < 1 →
      dist (f s) (f ⟨1 - 4 * δ, by linarith, by linarith⟩) ≤ M) :
    ∀ (n : ℕ) (t₀ r₀ : I), 1 - (t₀ : ℝ) ≤ (n : ℝ) * δ →
      ((r₀ = 1 ∧ δ < 1 - (t₀ : ℝ)) ∨ (3 / 2 * δ ≤ (r₀ : ℝ) - (t₀ : ℝ))) →
      (∀ u v : I, t₀ ≤ u → u < r₀ → t₀ ≤ v → v < r₀ → dist (f u) (f v) ≤ 2 * M) →
      ∃ (k : ℕ) (t : Fin (k + 2) → I), t 0 = t₀ ∧ t (Fin.last (k + 1)) = 1 ∧ StrictMono t ∧
        (∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
        ∀ (j : Fin (k + 1)) (u v : I), t j.castSucc ≤ u → u < t j.succ →
          t j.castSucc ≤ v → v < t j.succ → dist (f u) (f v) ≤ 4 * M := by
  intro n; induction n with
  | zero => intro t₀ r₀ hn hr _; have : 1 ≤ (t₀ : ℝ) := by simpa using hn
            rcases hr with ⟨_, hlt⟩ | hgap <;> linarith [r₀.property.2]
  | succ n ih =>
    intro t₀ r₀ hn hr hosc
    by_cases hdone : r₀ = 1 ∨ 1 - 4 * δ ≤ (t₀ : ℝ)
    · have hgap0 : δ < 1 - (t₀ : ℝ) := by rcases hr with ⟨_, _⟩ | _ <;> linarith [r₀.property.2]
      refine ⟨0, ![t₀, 1], rfl, rfl, Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
          fin_cases j; change (t₀ : ℝ) < 1; linarith,
        fun j ↦ by fin_cases j; simpa using hgap0, fun j u v hu1 hu2 hv1 hv2 ↦ ?_⟩
      fin_cases j; rcases hdone with rfl | ht1
      · exact (hosc u v hu1 hu2 hv1 hv2).trans (by linarith)
      · linarith [dist_triangle_right (f u) (f v) (f ⟨1 - 4 * δ, by linarith, by linarith⟩),
          h1 u (ht1.trans hu1) hu2, h1 v (ht1.trans hv1) hv2]
    · push Not at hdone; rcases hdone with ⟨hr_ne1, ht0_lt⟩
      have hr_gap : 3 / 2 * δ ≤ (r₀ : ℝ) - (t₀ : ℝ) := hr.resolve_left fun h ↦ hr_ne1 h.1
      let a : I := ⟨(t₀ : ℝ) + 5 / 4 * δ, by linarith [t₀.property.1], by linarith⟩
      let b : I := ⟨min 1 ((a : ℝ) +
        3 * δ), le_min zero_le_one (by linarith [a.property.1]), min_le_left _ _⟩
      rcases exists_split_of_modulus3 f hM hw3 (show a ≤ b from le_min a.property.2 (by linarith))
        (by change min 1 ((a : ℝ) + 3 * δ) - (a : ℝ) ≤ 3 * δ
            linarith [min_le_right 1 ((a : ℝ) + 3 * δ)]) with ⟨tStar, ha_le, _, hleft, hright⟩
      have hstep : ∃ t₁ r₁ : I, δ < (t₁ : ℝ) - (t₀ : ℝ) ∧ 1 - (t₁ : ℝ) ≤ (n : ℝ) * δ ∧
          ((r₁ = 1 ∧ δ < 1 - (t₁ : ℝ)) ∨ (3 / 2 * δ ≤ (r₁ : ℝ) - (t₁ : ℝ))) ∧
          (∀ u v : I, t₀ ≤ u → u < t₁ → t₀ ≤ v → v < t₁ → dist (f u) (f v) ≤ 4 * M) ∧
          (∀ u v : I, t₁ ≤ u → u < r₁ → t₁ ≤ v → v < r₁ → dist (f u) (f v) ≤ 2 * M) := by
        have ha_lt_r : a < r₀ := by change (t₀ : ℝ) + 5 / 4 * δ < (r₀ : ℝ); linarith
        by_cases hcase : tStar = 1 ∨ (a : ℝ) + 3 / 2 * δ ≤ (tStar : ℝ)
        · exact ⟨a, tStar, by change δ < ((t₀ : ℝ) + 5 / 4 * δ) - t₀; linarith,
            by push_cast at hn; change 1 - ((t₀ : ℝ) + 5 / 4 * δ) ≤ _; linarith,
            hcase.elim (fun h ↦ Or.inl ⟨h, by change δ < 1 - ((t₀ : ℝ) + 5 / 4 * δ); linarith⟩)
              (fun h ↦ Or.inr (by linarith)),
            fun u v hu1 hu2 hv1 hv2 ↦
              (hosc u v hu1 (hu2.trans ha_lt_r) hv1 (hv2.trans ha_lt_r)).trans (by linarith),
            fun u v hu1 hu2 hv1 hv2 ↦ by
              linarith [dist_triangle_right (f u) (f v) (f a), hleft u hu1 hu2, hleft v hv1 hv2]⟩
        · push Not at hcase
          refine ⟨tStar, b, by linarith [show (t₀ : ℝ) + 5 / 4 * δ ≤ tStar from ha_le],
            by push_cast at hn; linarith [show (t₀ : ℝ) + 5 / 4 * δ ≤ tStar from ha_le], ?_,
            fun u v hu1 hu2 hv1 hv2 ↦ ?_,
              fun u v hu1 hu2 hv1 hv2 ↦ hright u v hu1 hu2.le hv1 hv2.le⟩
          · by_cases hb1 : b = 1
            · exact Or.inl ⟨hb1, by linarith [show (a : ℝ) = t₀ + 5 / 4 * δ from rfl]⟩
            · have : (b : ℝ) = a + 3 * δ := min_eq_right (le_of_lt (by
                simpa [b] using lt_of_le_of_ne b.property.2 fun h ↦ hb1 (Subtype.ext h)))
              exact Or.inr (by linarith)
          · have ha_ge : t₀ ≤ a := by change (t₀ : ℝ) ≤ t₀ + 5 / 4 * δ; linarith
            have hbnd : ∀ w : I, t₀ ≤ w → w < tStar → dist (f w) (f a) ≤ 2 * M := fun w hw1 hw2 ↦
              if hwa : w < a then hosc w a hw1 (hwa.trans ha_lt_r) ha_ge ha_lt_r
              else (hleft w (not_lt.mp hwa) hw2).trans (by linarith)
            linarith [dist_triangle_right (f u) (f v) (f a), hbnd u hu1 hu2, hbnd v hv1 hv2]
      rcases hstep with ⟨t₁, r₁, hgap0, hn₁, hr₁, hosc0, hosc1⟩
      rcases ih t₁ r₁ hn₁ hr₁ hosc1 with ⟨k', t', ht'0, ht'1, ht'_mono, hgap', hosc'⟩
      refine ⟨k' + 1, Fin.cons t₀ t', rfl, by rw [← Fin.succ_last, Fin.cons_succ]; exact ht'1,
        Fin.strictMono_iff_lt_succ.mpr fun j ↦ Fin.cases
          (by rw [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one, ht'0]
              exact Subtype.coe_lt_coe.mp (by linarith))
          (fun i ↦ by simpa using ht'_mono i.castSucc_lt_succ) j,
        fun j ↦ Fin.cases (by simpa [ht'0] using hgap0) (fun i ↦ by simpa using hgap' i) j,
        fun j ↦ Fin.cases (fun u v hu1 hu2 hv1 hv2 ↦ by
            simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one, ht'0]
              at hu1 hu2 hv1 hv2; exact hosc0 u v hu1 hu2 hv1 hv2)
          (fun i u v hu1 hu2 hv1 hv2 ↦ by
            rw [← Fin.succ_castSucc, Fin.cons_succ] at hu1 hv1; rw [Fin.cons_succ] at hu2 hv2
            exact hosc' i u v hu1 hu2 hv1 hv2) j⟩

/-- **Billingsley's modulus comparison on $D([0, 1], E)$**: if $0 < \delta < 1/4$, $M \ge 0$,
$w''(f, 3\delta) \le M$, and boundary oscillations on $[0, 2\delta)$ and $[1 - 4\delta, 1)$ are at
most $M$, then $w'(f, \delta) \le 4 M$. -/
theorem stepModulus_le_of_modulus3 (f : SkorokhodIcc 1 E) {δ M : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hM : 0 ≤ M) (hw3 : modulus3 f (3 * δ) ≤ M)
    (h0 : ∀ s : I, (s : ℝ) < 2 * δ → dist (f s) (f 0) ≤ M)
    (h1 : ∀ s : I, 1 - 4 * δ ≤ (s : ℝ) → s < 1 →
      dist (f s) (f ⟨1 - 4 * δ, by linarith, by linarith⟩) ≤ M) :
    stepModulus f δ ≤ 4 * M := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  rcases exists_sparse_partition_from f hδ0 hδ4 hM hw3 h1 n 0 ⟨2 * δ, by linarith, by linarith⟩
    (by have := (div_lt_iff₀ hδ0).mp hn; change 1 - 0 ≤ (n : ℝ) * δ; linarith)
    (Or.inr (by change 3 / 2 * δ ≤ 2 * δ - 0; linarith))
    (fun u v _ hu2 _ hv2 ↦ by linarith [dist_triangle_right (f u) (f v) (f 0), h0 u hu2, h0 v hv2])
    with ⟨k, t, ht0, ht1, ht_mono, hgap, hosc⟩
  exact stepModulus_le_of_partition (by linarith) ht0 ht1 ht_mono hgap hosc

/-- Stability of `stepModulus` under $J_1$ entourage perturbations on $D([0, 1], E)$. -/
lemma stepModulus_le_of_entourage {f g : SkorokhodIcc 1 E} {δ η : ℝ}
    (hη0 : 0 < η) (hηδ : η < δ / 4) (hδ1 : δ < 1)
    (hfg : (f, g) ∈ skorokhodEntourage 1 η {p : E × E | dist p.1 p.2 < η}) :
    stepModulus g (δ / 2) ≤ stepModulus f δ + 2 * η := by
  rcases hfg with ⟨γ, hγt, hγu⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases exists_partition_of_stepModulus_lt hδ1
    (lt_add_of_pos_right (stepModulus f δ) hε) with ⟨k, t, ht0, ht1, ht_mono, hgap, hosc⟩
  let s : Fin (k + 2) → I := fun i ↦ γ.symm (t i)
  have hs0 : s 0 = 0 := by dsimp [s]; rw [ht0]; exact TimeChange.map_zero γ.symm zero_le_one
  have hs1 : s (Fin.last (k + 1)) = 1 := by
    dsimp [s]; rw [ht1]; exact TimeChange.map_right γ.symm zero_le_one
  refine (stepModulus_le_of_partition (c := stepModulus f δ + ε + 2 * η)
    (by linarith [stepModulus_nonneg f δ]) hs0 hs1 (γ.symm.strictMono.comp ht_mono)
    (fun j ↦ ?_) (fun j u v hu1 hu2 hv1 hv2 ↦ ?_)).trans_eq (by ring)
  · have hdt : ∀ i, |(s i : ℝ) - (t i : ℝ)| < η := fun i ↦ by
      have h := hγt (γ.symm (t i)); rwa [γ.apply_symm_apply, abs_sub_comm] at h
    linarith [(abs_lt.mp (hdt j.castSucc)).2, (abs_lt.mp (hdt j.succ)).1, hgap j]
  · have hu := hγu u; have hv := hγu v; simp only [mem_ofPred_eq] at hu hv
    have hfuv := hosc j (γ u) (γ v) (by simpa [s] using γ.monotone hu1)
      (by simpa [s] using γ.strictMono hu2) (by simpa [s] using γ.monotone hv1)
      (by simpa [s] using γ.strictMono hv2)
    linarith [dist_triangle (g u) (f (γ u)) (f (γ v)), dist_triangle (g u) (f (γ v)) (g v),
      dist_comm (g u) (f (γ u))]

end MetricModuli

/-! ### Arzelà–Ascoli Compactness on `SkorokhodIcc 1 E` -/

section ArzelaAscoli

private lemma t0Space_skorokhodIcc_one {E : Type*} [MetricSpace E] :
    T0Space (SkorokhodIcc 1 E) := by
  rw [t0Space_iff_inseparable]; intro x y hxy
  have hker : ∀ ε > 0, ∀ η > 0,
      (x, y) ∈ skorokhodEntourage 1 ε {p : E × E | dist p.1 p.2 < η} := fun ε hε η hη ↦
    inseparable_iff_ker_uniformity.mp hxy _
      (uniformity_hasBasis.mem_of_mem (i := (ε, _)) ⟨hε, Metric.dist_mem_uniformity hη⟩)
  ext t₀
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := t₀)) with rfl | ht₀
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rcases hker 1 zero_lt_one η hη with ⟨γ, _, hγu⟩
    have h1 := hγu 1; have hγ1 : γ 1 = 1 := TimeChange.map_right γ zero_le_one
    rw [hγ1] at h1; simpa using h1.le
  · let r : ℕ → ℝ := fun n ↦ min (1 / ((n : ℝ) + 1)) ((1 - (t₀ : ℝ)) / 2)
    have hr_pos : ∀ n, 0 < r n :=
      fun n ↦ lt_min (by positivity) (by linarith [show (t₀ : ℝ) < 1 from ht₀])
    let s : ℕ → I := fun n ↦ ⟨(t₀ : ℝ) + r n, by linarith [t₀.property.1, hr_pos n],
      by linarith [t₀.property.2, min_le_right (1 / ((n : ℝ) + 1)) ((1 - (t₀ : ℝ)) / 2)]⟩
    choose γ hγt hγu using fun n : ℕ ↦
      hker (r n / 2) (half_pos (hr_pos n)) (1 / ((n : ℝ) + 1)) (by positivity)
    have hr_tend : Tendsto r atTop (𝓝 0) := squeeze_zero (fun n ↦ (hr_pos n).le)
      (fun _ ↦ min_le_left _ _) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hs_gt : ∀ n, t₀ < s n := fun n ↦ lt_add_of_pos_right (t₀ : ℝ) (hr_pos n)
    have hs_tend : Tendsto s atTop (𝓝[>] t₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ (tendsto_subtype_rng.mpr (by simpa using (tendsto_const_nhds (x := (t₀ : ℝ))).add hr_tend))
      (Eventually.of_forall hs_gt)
    have hγs_gt : ∀ n, t₀ < γ n (s n) := fun n ↦ by
      have := (abs_lt.mp (hγt n (s n))).1; change (t₀ : ℝ) < γ n (s n)
      linarith [show (s n : ℝ) = t₀ + r n from rfl, hr_pos n]
    have hγs_tend : Tendsto (fun n ↦ γ n (s n)) atTop (𝓝[>] t₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_subtype_rng.mpr (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero
          (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hr_tend.const_mul (3 / 2 : ℝ)))))
        (Eventually.of_forall hγs_gt)
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hγs_gt n)))]
      linarith [(abs_lt.mp (hγt n (s n))).2, show (s n : ℝ) = t₀ + r n from rfl, hr_pos n]
    have h1 : Tendsto (fun n ↦ dist (x (γ n (s n))) (y (s n))) atTop (𝓝 (dist (x t₀) (y t₀))) :=
      ((x.isRightContinuous t₀).tendsto.comp hγs_tend).dist
        ((y.isRightContinuous t₀).tendsto.comp hs_tend)
    have h2 : Tendsto (fun n ↦ dist (x (γ n (s n))) (y (s n))) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (by simpa using hγu n (s n) :
        dist (x (γ n (s n))) (y (s n)) < _).le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact (tendsto_nhds_unique h1 h2).le

private lemma isCountablyGenerated_uniformity_skorokhodIcc_one {E : Type*} [MetricSpace E] :
    IsCountablyGenerated (𝓤 (SkorokhodIcc 1 E)) := by
  let b : ℕ → Set (SkorokhodIcc 1 E × SkorokhodIcc 1 E) := fun n ↦
    skorokhodEntourage 1 (1 / ((n : ℝ) + 1)) {p : E × E | dist p.1 p.2 < 1 / ((n : ℝ) + 1)}
  refine Filter.HasBasis.isCountablyGenerated (ι := ℕ) (p := fun _ ↦ True) (s := b) ⟨fun s ↦ ?_⟩
  refine ⟨fun hs ↦ ?_, fun ⟨n, _, hn⟩ ↦ Filter.mem_of_superset (uniformity_hasBasis.mem_of_mem
    (i := (1 / ((n : ℝ) + 1), {p : E × E | dist p.1 p.2 < 1 / ((n : ℝ) + 1)}))
    ⟨by positivity, Metric.dist_mem_uniformity (by positivity)⟩) hn⟩
  rcases uniformity_hasBasis.mem_iff.mp hs with ⟨q, ⟨hq1, hq2⟩, hq_sub⟩
  rcases Metric.mem_uniformity_dist.mp hq2 with ⟨δ, hδ, hδ_sub⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hq1 hδ)
  exact ⟨n, trivial, (skorokhodEntourage_mono (hn.le.trans (min_le_left _ _))
    fun p hp ↦ hδ_sub ((show dist p.1 p.2 < 1 / ((n : ℝ) + 1) from hp).trans
      (hn.trans_le (min_le_right _ _)))).trans hq_sub⟩

private noncomputable def partIdxIcc {k : ℕ} (s : Fin (k + 2) → ℝ) (x : ℝ) : Fin (k + 2) := by
  classical
  exact if h : (Finset.univ.filter fun i ↦ s i ≤ x).Nonempty then
    (Finset.univ.filter fun i ↦ s i ≤ x).max' h else 0

private lemma partIdxIcc_eq_of_mem_Ico {k : ℕ} {s : Fin (k + 2) → ℝ} (hs : StrictMono s)
    (j : Fin (k + 1)) {x : ℝ} (hx1 : s j.castSucc ≤ x) (hx2 : x < s j.succ) :
    partIdxIcc s x = j.castSucc := by
  dsimp only [partIdxIcc]; split_ifs with h
  · refine le_antisymm (Finset.max'_le _ h j.castSucc fun i hi ↦ ?_)
      (Finset.le_max' _ j.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩))
    by_contra! hgt
    exact not_le.mpr hx2 ((hs.monotone (Fin.le_iff_val_le_val.mpr
      (Nat.succ_le_of_lt hgt))).trans (Finset.mem_filter.mp hi).2)
  · exact absurd ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩⟩ h

private lemma partIdxIcc_one {k : ℕ} {s : Fin (k + 2) → ℝ} (hs1 : s (Fin.last (k + 1)) = 1) :
    partIdxIcc s 1 = Fin.last (k + 1) := by
  dsimp only [partIdxIcc]; split_ifs with h
  · exact le_antisymm (Fin.le_last _) (Finset.le_max' _ (Fin.last (k + 1))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1.le⟩))
  · exact absurd ⟨Fin.last (k + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1.le⟩⟩ h

private noncomputable def stepFunIcc {E : Type*} [TopologicalSpace E] {k : ℕ}
    {s : Fin (k + 2) → ℝ} (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s)
    (y : Fin (k + 2) → E) : SkorokhodIcc 1 E :=
  ⟨fun t ↦ y (partIdxIcc s t.val), by
    classical
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with rfl | ht
      · change Tendsto _ (𝓝[>] (1 : I)) _
        rw [show Ioi (1 : I) = ∅ by ext u; simp [not_lt_of_ge (unitInterval.le_one' (t := u))],
          nhdsWithin_empty]; exact tendsto_bot
      · rcases exists_mem_Ico_part hs0 hs1 t.property.1 ht with ⟨j, hj1, hj2⟩
        change Tendsto (fun u : I ↦ y (partIdxIcc s u.val)) (𝓝[>] t) (𝓝 (y (partIdxIcc s t.val)))
        rw [partIdxIcc_eq_of_mem_Ico hs j hj1 hj2]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds ((isOpen_lt continuous_subtypeVal continuous_const).mem_nhds hj2)]
          with u hu1 hu2
        rw [partIdxIcc_eq_of_mem_Ico hs j (hj1.trans (show (t : ℝ) < u from hu1).le) hu2]
    · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht | ht
      · exact ⟨y 0, by rw [← ht, show Iio (0 : I) =
        ∅ by ext u; simp, nhdsWithin_empty]; exact tendsto_bot⟩
      · let S := Finset.univ.filter fun i : Fin (k + 2) ↦ s i < (t : ℝ)
        have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hs0]⟩⟩
        let m := S.max' hne; have hm_lt_t : s m < t :=
          (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
        have hm_lt_last : m < Fin.last (k + 1) := by
          by_contra! hge; rw [le_antisymm
              (Fin.le_last m) hge, hs1] at hm_lt_t; linarith [t.property.2]
        let j : Fin (k + 1) := ⟨m.val, hm_lt_last⟩; have hcs : j.castSucc = m := Fin.ext rfl
        have ht_le_succ : (t : ℝ) ≤ s j.succ := by
          by_contra! hlt
          exact not_lt_of_ge (Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hlt⟩))
            (show m < j.succ from hcs ▸ j.castSucc_lt_succ)
        refine ⟨y j.castSucc, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((isOpen_lt continuous_const continuous_subtypeVal).mem_nhds (hcs.symm ▸ hm_lt_t))]
          with u h1 h2
        rw [partIdxIcc_eq_of_mem_Ico hs j h2.le ((show (u : ℝ) < t from h1).trans_le ht_le_succ)]⟩

private noncomputable def pwLinVal {k : ℕ} (t s : Fin (k + 2) → ℝ) (x : ℝ) : ℝ :=
  if h : (partIdxIcc t x).val < k + 1 then
    let j : Fin (k + 1) := ⟨(partIdxIcc t x).val, h⟩
    s j.castSucc + (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc) * (x - t j.castSucc)
  else 1

private lemma pwLinVal_eq_on_Ico {k : ℕ} {t s : Fin (k + 2) → ℝ} (ht : StrictMono t)
    (j : Fin (k + 1)) {x : ℝ} (hx1 : t j.castSucc ≤ x) (hx2 : x < t j.succ) :
    pwLinVal t s x =
      s j.castSucc +
        (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc) * (x - t j.castSucc) := by
  simp only [pwLinVal, partIdxIcc_eq_of_mem_Ico ht j hx1 hx2, Fin.val_castSucc, j.isLt,
    ↓reduceDIte, Fin.eta]

private lemma pwLinVal_maps_Ico {k : ℕ} {t s : Fin (k + 2) → ℝ} (ht : StrictMono t)
    (hs : StrictMono s) (j : Fin (k + 1)) {x : ℝ} (hx1 : t j.castSucc ≤ x) (hx2 : x < t j.succ) :
    s j.castSucc ≤ pwLinVal t s x ∧ pwLinVal t s x < s j.succ := by
  rw [pwLinVal_eq_on_Ico ht j hx1 hx2]
  have hd := sub_pos.mpr (ht j.castSucc_lt_succ); have hs_pos := sub_pos.mpr (hs j.castSucc_lt_succ)
  refine ⟨by linarith [mul_nonneg (div_nonneg hs_pos.le hd.le) (sub_nonneg.mpr hx1)], ?_⟩
  have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_right hx2 (t j.castSucc)) (div_pos hs_pos hd)
  rw [div_mul_cancel₀ _ hd.ne'] at hmul; linarith

private lemma monotoneOn_pwLinVal {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) : MonotoneOn (pwLinVal t s) I := by
  intro x hx y hy hxy
  have hone : pwLinVal t s 1 = 1 := by simp [pwLinVal, partIdxIcc_one ht1]
  rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
  · rw [hone]; rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · rw [hone]
    · rcases exists_mem_Ico_part ht0 ht1 hx.1 hx_lt with ⟨j, hj1, hj2⟩
      exact (pwLinVal_maps_Ico ht hs j hj1 hj2).2.le.trans (hs1 ▸ hs.monotone (Fin.le_last j.succ))
  · rcases exists_mem_Ico_part ht0 ht1 hx.1 (hxy.trans_lt hy_lt) with ⟨j₁, h1, h2⟩
    rcases exists_mem_Ico_part ht0 ht1 hy.1 hy_lt with ⟨j₂, h3, h4⟩
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact (pwLinVal_maps_Ico ht hs j₁ h1 h2).2.le.trans
        ((hs.monotone (Fin.succ_le_castSucc_iff.mpr hlt)).trans
          (pwLinVal_maps_Ico ht hs j₂ h3 h4).1)
    · rw [pwLinVal_eq_on_Ico ht j₁ h1 h2, pwLinVal_eq_on_Ico ht j₁ h3 h4]; gcongr
      exact div_nonneg (sub_nonneg.mpr (hs.monotone (Fin.castSucc_le_succ j₁)))
        (sub_nonneg.mpr (ht.monotone (Fin.castSucc_le_succ j₁)))
    · linarith [ht.monotone (Fin.succ_le_castSucc_iff.mpr hgt)]

private lemma pwLinVal_sub_self_abs_le {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    {ε : ℝ} (h_close : ∀ i : Fin (k + 2), |s i - t i| ≤ ε) {x : ℝ} (hx : x ∈ I) :
    |pwLinVal t s x - x| ≤ ε := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · simp only [pwLinVal, partIdxIcc_one ht1, Fin.val_last, lt_self_iff_false, ↓reduceDIte, sub_self,
      abs_zero]; exact (abs_nonneg _).trans (h_close 0)
  · rcases exists_mem_Ico_part ht0 ht1 hx.1 hx_lt with ⟨j, hj1, hj2⟩
    rw [pwLinVal_eq_on_Ico ht j hj1 hj2]
    let α : ℝ := (x - t j.castSucc) / (t j.succ - t j.castSucc)
    have hd := sub_pos.mpr (ht j.castSucc_lt_succ)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hj1) hd.le
    have hα1 : α ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hj2.le _)
    have hid : s j.castSucc + (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc) *
        (x - t j.castSucc) - x =
        (1 - α) * (s j.castSucc - t j.castSucc) + α * (s j.succ - t j.succ) := by
      dsimp only [α]; have hne := hd.ne'; field_simp [hne]; ring
    rw [hid]
    calc |(1 - α) * (s j.castSucc - t j.castSucc) + α * (s j.succ - t j.succ)|
        ≤ (1 - α) * |s j.castSucc - t j.castSucc| + α * |s j.succ - t j.succ| :=
          (abs_add_le _ _).trans_eq (by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0])
      _ ≤ (1 - α) * ε + α * ε := add_le_add
          (mul_le_mul_of_nonneg_left (h_close j.castSucc) (sub_nonneg.mpr hα1))
          (mul_le_mul_of_nonneg_left (h_close j.succ) hα0)
      _ = ε := by ring

private noncomputable def pwLinTimeChangeIcc {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) : TimeChange 1 :=
  have hmem : ∀ {a b : Fin (k + 2) → ℝ}, a 0 = 0 → a (Fin.last (k + 1)) = 1 → StrictMono a →
      b 0 = 0 → b (Fin.last (k + 1)) = 1 → StrictMono b → ∀ x : I, pwLinVal a b x.val ∈ I :=
    fun {a b} ha0 ha1 ha hb0 hb1 hb x ↦ by
      have h0 : pwLinVal a b 0 = 0 := by
        rw [pwLinVal_eq_on_Ico ha 0 ha0.le (ha0 ▸ ha (0 : Fin (k + 1)).castSucc_lt_succ)]
        simp only [Fin.castSucc_zero, ha0, hb0, sub_self, mul_zero, add_zero]
      exact ⟨h0.symm.trans_le (monotoneOn_pwLinVal ha0 ha1 ha hb1 hb ⟨le_rfl,
        zero_le_one⟩ x.property x.property.1),
        (monotoneOn_pwLinVal ha0 ha1 ha hb1 hb x.property ⟨zero_le_one, le_rfl⟩
            x.property.2).trans_eq
          (by simp [pwLinVal, partIdxIcc_one ha1])⟩
  have hinv : ∀ {a b : Fin (k + 2) → ℝ}, a 0 = 0 → a (Fin.last (k + 1)) = 1 → StrictMono a →
      b (Fin.last (k + 1)) = 1 → StrictMono b → ∀ x ∈ I, pwLinVal b a (pwLinVal a b x) = x :=
    fun {a b} ha0 ha1 ha hb1 hb x hx ↦ by
      rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · simp [pwLinVal, partIdxIcc_one ha1, partIdxIcc_one hb1]
      · rcases exists_mem_Ico_part ha0 ha1 hx.1 hx_lt with ⟨j, hj1, hj2⟩
        have hm := pwLinVal_maps_Ico ha hb j hj1 hj2
        rw [pwLinVal_eq_on_Ico hb j hm.1 hm.2, pwLinVal_eq_on_Ico ha j hj1 hj2]
        have han := sub_ne_zero.mpr (ha j.castSucc_lt_succ).ne'
        have hbn := sub_ne_zero.mpr (hb j.castSucc_lt_succ).ne'
        field_simp [han, hbn]; ring
  let f : I → I := fun x ↦ ⟨pwLinVal t s x.val, hmem ht0 ht1 ht hs0 hs1 hs x⟩
  let g : I → I := fun y ↦ ⟨pwLinVal s t y.val, hmem hs0 hs1 hs ht0 ht1 ht y⟩
  have hfg : ∀ x, g (f x) = x := fun x ↦ Subtype.ext (hinv ht0 ht1 ht hs1 hs x.val x.property)
  { toFun := f, invFun := g, left_inv := hfg,
    right_inv := fun y ↦ Subtype.ext (hinv hs0 hs1 hs ht1 ht y.val y.property),
    map_rel_iff' := fun {x y} ↦
      ⟨fun h ↦ Subtype.coe_le_coe.mp (by
          have hle := monotoneOn_pwLinVal hs0 hs1 hs ht1 ht (f x).property (f y).property h
          have hx : pwLinVal s t (f x).val = x.val := congrArg Subtype.val (hfg x)
          have hy : pwLinVal s t (f y).val = y.val := congrArg Subtype.val (hfg y)
          rw [hx, hy] at hle; exact hle),
        fun h ↦ monotoneOn_pwLinVal ht0 ht1 ht hs1 hs x.property y.property h⟩ }

private lemma isCadlag_of_uniform_pow_half {E : Type*} [MetricSpace E] {K₀ : Set E}
    (hK₀ : IsCompact K₀) {g : ℕ → SkorokhodIcc 1 E} {f : I → E}
    (hgK : ∀ m : ℕ, ∀ t : I, g m t ∈ K₀)
    (h : ∀ m : ℕ, ∀ t : I, dist (f t) (g m t) ≤ (1 / 2 : ℝ) ^ m) : IsCadlag f := by
  have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨fun t ↦ Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨m, hm⟩ := (hpow.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3))).exists
    rcases Metric.tendsto_nhdsWithin_nhds.mp ((g m).isRightContinuous t)
        (ε / 3) (by linarith) with ⟨δ, hδ, hgm⟩
    refine ⟨δ, hδ, fun s hts hdist ↦ ?_⟩
    linarith [dist_triangle4 (f s) (g m s) (g m t) (f t), dist_comm (f t) (g m t),
      h m s, h m t, hgm hts hdist]
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht | ht
    · exact ⟨f 0, by rw [← ht, show Iio (0 : I) =
      ∅ by ext u; simp, nhdsWithin_empty]; exact tendsto_bot⟩
    · choose L hL using fun m ↦ (g m).isCadlag.tendsto_nhdsLT t
      have hL_mem : ∀ m, L m ∈ K₀ := fun m ↦ by
        have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
        exact hK₀.isClosed.mem_of_tendsto (hL m) (Eventually.of_forall fun s ↦ hgK m s)
      have hL_cauchy : CauchySeq L := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := (hpow.eventually (Iio_mem_nhds
          (by linarith : 0 < ε / 2))).exists_forall_of_atTop
        refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
        have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
        have hle : dist (L m₁) (L m₂) ≤ (1 / 2 : ℝ) ^ m₁ + (1 / 2 : ℝ) ^ m₂ :=
          le_of_tendsto ((hL m₁).dist (hL m₂)) (Eventually.of_forall fun s ↦ by
            linarith [dist_triangle (g m₁ s) (f s) (g m₂ s), dist_comm (g m₁ s) (f s),
              h m₁ s, h m₂ s])
        linarith [hN m₁ hm₁, hN m₂ hm₂]
      obtain ⟨Lstar, _, φ, hφ_mono, hLstar_sub⟩ := hK₀.tendsto_subseq hL_mem
      have hLstar := tendsto_nhds_of_cauchySeq_of_subseq hL_cauchy hφ_mono.tendsto_atTop hLstar_sub
      refine ⟨Lstar, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
      obtain ⟨m, hm1, hm2⟩ := ((hpow.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3))).and
        (hLstar.eventually (Metric.ball_mem_nhds Lstar (by linarith : 0 < ε / 3)))).exists
      rcases Metric.tendsto_nhdsWithin_nhds.mp (hL m) (ε / 3) (by linarith) with ⟨δ, hδ, hgm⟩
      exact ⟨δ, hδ, fun s hst hdist ↦ (dist_triangle4 (f s) (g m s) (L m) Lstar).trans_lt
        (by linarith [h m s, hgm hst hdist, Metric.mem_ball.mp hm2])⟩

private lemma exists_subseq_diag {P : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ → ∃ θ : ℕ → ℕ, StrictMono θ ∧ P m (ψ ∘ θ))
    (hsub : ∀ (m : ℕ) (ψ ρ : ℕ → ℕ), StrictMono ρ → P m ψ → P m (ψ ∘ ρ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, P m (fun n ↦ φ (m + 1 + n)) := by
  classical
  let seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := Nat.rec ⟨id, strictMono_id⟩ fun m ⟨ψ, hψ⟩ ↦
    ⟨ψ ∘ (hstep m ψ hψ).choose, hψ.comp (hstep m ψ hψ).choose_spec.1⟩
  have hcomp : ∀ m k : ℕ, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (seq (m + k)).val = (seq m).val ∘ ρ := by
    intro m k; induction k with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ k ih =>
      rcases ih with ⟨ρ, hρ, heq⟩
      let θ := (hstep (m + k) (seq (m + k)).val (seq (m + k)).property).choose
      exact ⟨ρ ∘ θ, hρ.comp (hstep (m + k) (seq (m + k)).val (seq (m + k)).property).choose_spec.1,
        by change (seq (m + k)).val ∘ θ = (seq m).val ∘ (ρ ∘ θ); rw [heq]; rfl⟩
  let φ : ℕ → ℕ := fun n ↦ (seq n).val n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    (seq n).property (lt_of_le_of_lt ((hstep n (seq n).val (seq n).property).choose_spec.1.id_le n)
      ((hstep n (seq n).val (seq n).property).choose_spec.1 (Nat.lt_succ_self n)))
  refine ⟨φ, hφ_mono, fun m ↦ ?_⟩
  let tailIdx : ℕ → ℕ := fun n ↦ (hcomp (m + 1) n).choose (m + 1 + n)
  have htail_eq : (fun n ↦ φ (m + 1 + n)) = (seq (m + 1)).val ∘ tailIdx :=
    funext fun n ↦ congrFun (hcomp (m + 1) n).choose_spec.2 (m + 1 + n)
  rw [htail_eq]
  refine hsub m (seq (m +
    1)).val tailIdx (fun a b hab ↦ ?_) (hstep m (seq m).val (seq m).property).choose_spec.2
  have hlt : φ (m + 1 + a) < φ (m + 1 + b) := hφ_mono (by omega)
  rw [congrFun htail_eq a, congrFun htail_eq b] at hlt; exact (seq (m +
      1)).property.lt_iff_lt.mp hlt

private lemma nat_lt_of_partition_gap {k : ℕ} {t : Fin (k + 2) → I} {δ : ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1)
    (hgap : ∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) :
    (k + 1 : ℝ) * δ < 1 := by
  let g : ℕ → ℝ := fun i ↦ if hi : i < k + 2 then (t ⟨i, hi⟩ : ℝ) else 0
  have hsum_lt :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j (_ : j ∈ Finset.univ) ↦ hgap j
  have htel : ∑ j : Fin (k + 1), ((t j.succ : ℝ) - (t j.castSucc : ℝ)) = 1 := by
    have hcongr : ∑ j : Fin (k + 1), ((t j.succ : ℝ) - (t j.castSucc : ℝ)) =
        ∑ j : Fin (k + 1), (g (j.val + 1) - g j.val) := Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [g]
      rw [dite_eq_left (show j.val + 1 < k + 2 from j.succ.isLt),
        dite_eq_left (show j.val < k + 2 from j.castSucc.isLt)]
      rfl
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun i ↦ g (i + 1) - g i), Finset.sum_range_sub g (k + 1)]
    simp only [g, Nat.lt_succ_self, Nat.zero_lt_succ, ↓reduceDIte]
    change (t (Fin.last (k + 1)) : ℝ) - (t 0 : ℝ) = 1; simp [ht0, ht1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, htel] at hsum_lt
  simpa using hsum_lt

/-- **Arzelà–Ascoli compactness criterion on $D([0, 1], E)$**: for any metric space $E$ and
compact $K_0 \subseteq E$, if every $f \in A$ takes values in $K_0$ and
$\sup_{f \in A} w'(f, \delta) \to 0$ as $\delta \downarrow 0$, then $\overline{A}$ is compact in
`SkorokhodIcc 1 E`. -/
theorem isCompact_closure_of_compact_eval_and_stepModulus {E : Type*} [MetricSpace E]
    {K₀ : Set E} (hK₀ : IsCompact K₀) {A : Set (SkorokhodIcc 1 E)}
    (hAK₀ : ∀ f ∈ A, ∀ t : I, f t ∈ K₀)
    (hmod : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ f ∈ A, stepModulus f δ < ε) :
    IsCompact (closure A) := by
  classical
  have hclK₀ : ∀ g ∈ closure A, ∀ t : I, g t ∈ K₀ := fun g hg t ↦ by
    rw [← hK₀.isClosed.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨f, hfA, γ, _, hγu⟩ := (mem_closure_iff_nhds_basis (nhds_hasBasis g)).mp hg
      (1, {p : E × E | dist p.1 p.2 < ε}) ⟨zero_lt_one, Metric.dist_mem_uniformity hε⟩
    exact ⟨f (γ.symm t), hAK₀ f hfA (γ.symm t), by simpa [dist_comm] using hγu (γ.symm t)⟩
  have hcl_mod : ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ g ∈ closure A, stepModulus g δ < ε := fun ε hε ↦ by
    rcases hmod (ε / 2) (half_pos hε) with ⟨δ, hδ0, hδ1, hδ⟩
    refine ⟨δ / 2, half_pos hδ0, by linarith, fun g hg ↦ ?_⟩
    let η : ℝ := min (δ / 8) (ε / 8); have hη : 0 < η := lt_min (by linarith) (by linarith)
    obtain ⟨f, hfA, γ, hγt, hγu⟩ := (mem_closure_iff_nhds_basis (nhds_hasBasis g)).mp hg
      (η, {p : E × E | dist p.1 p.2 < η}) ⟨hη, Metric.dist_mem_uniformity hη⟩
    have hfg : (f, g) ∈ skorokhodEntourage 1 η {p : E × E | dist p.1 p.2 < η} :=
      ⟨γ.symm, fun t ↦ by have h := hγt (γ.symm t); rwa [γ.apply_symm_apply, abs_sub_comm] at h,
        fun t ↦ by simpa [dist_comm] using hγu (γ.symm t)⟩
    have hstep := stepModulus_le_of_entourage hη ((min_le_left _ _).trans_lt (by linarith)) hδ1 hfg
    linarith [hδ f hfA, min_le_right (δ / 8) (ε / 8)]
  have : T0Space (SkorokhodIcc 1 E) := t0Space_skorokhodIcc_one
  have : IsCountablyGenerated (𝓤 (SkorokhodIcc 1 E)) :=
    isCountablyGenerated_uniformity_skorokhodIcc_one
  have : MetrizableSpace (SkorokhodIcc 1 E) := UniformSpace.metrizableSpace
  rw [isCompact_iff_isSeqCompact]; intro fn hfn
  have hδ_ex : ∀ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ f ∈ closure A, stepModulus f δ < (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
    rcases hcl_mod ((1 / 2 : ℝ) ^ (m + 1)) (by positivity) with ⟨δ₀, hδ₀, _, hδ₀_lt⟩
    exact ⟨min δ₀ (1 / 4), lt_min hδ₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      fun f hf ↦ (stepModulus_mono f (min_le_left _ _)).trans_lt (hδ₀_lt f hf)⟩
  choose δ hδ_pos hδ_lt hδ_mod using hδ_ex
  let P : ℕ → (ℕ → ℕ) → Prop := fun m ψ ↦
    ∃ (k : ℕ) (s : Fin (k + 2) → ℝ) (y : Fin (k + 2) → E) (t : ℕ → Fin (k + 2) → I),
      s 0 = 0 ∧ s (Fin.last (k + 1)) = 1 ∧ (∀ j : Fin (k + 1), δ m ≤ s j.succ - s j.castSucc) ∧
      (∀ i, y i ∈ K₀) ∧
      (∀ n, t n 0 = 0 ∧ t n (Fin.last (k + 1)) = 1 ∧
        (∀ j : Fin (k + 1), δ m < (t n j.succ : ℝ) - (t n j.castSucc : ℝ)) ∧
        ∀ (j : Fin (k + 1)) (u v : I), t n j.castSucc ≤ u → u < t n j.succ →
          t n j.castSucc ≤ v → v < t n j.succ →
            dist (fn (ψ n) u) (fn (ψ n) v) < (1 / 2 : ℝ) ^ (m + 1)) ∧
      (∀ i, Tendsto (fun n ↦ (t n i : ℝ)) atTop (𝓝 (s i))) ∧
      (∀ i, Tendsto (fun n ↦ fn (ψ n) (t n i)) atTop (𝓝 (y i)))
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ → ∃ θ : ℕ → ℕ, StrictMono θ ∧ P m (ψ ∘ θ) := by
    intro m ψ _
    choose kn tn htn0 htn1 _ htn_gap htn_osc using fun n ↦
      exists_partition_of_stepModulus_lt ((hδ_lt m).trans (by norm_num))
        (hδ_mod m (fn (ψ n)) (hfn (ψ n)))
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ m)
    have hkn_lt : ∀ n, kn n < N := fun n ↦ by
      have h1 := (lt_div_iff₀ (hδ_pos m)).mpr
        (nat_lt_of_partition_gap (htn0 n) (htn1 n) (htn_gap n))
      exact_mod_cast (by linarith : (kn n : ℝ) < (N : ℝ))
    obtain ⟨k₀, hk₀_inf⟩ := Finite.exists_infinite_fiber (fun n ↦ (⟨kn n, hkn_lt n⟩ : Fin N))
    obtain ⟨θ₁, hθ₁_mono, hθ₁_eq⟩ := Filter.extraction_of_frequently_atTop
      (Filter.frequently_atTop.mpr fun a ↦ by
        obtain ⟨b, hb_mem, hb_gt⟩ := (Set.infinite_coe_iff.mp hk₀_inf).exists_gt a
        exact ⟨b, hb_gt.le, congrArg Fin.val (Set.mem_singleton_iff.mp hb_mem)⟩)
    let k : ℕ := k₀.val; have hθ₁_eq' : ∀ n, k = kn (θ₁ n) := fun n ↦ (hθ₁_eq n).symm
    let t₁ : ℕ → Fin (k + 2) → I := fun n i ↦ tn (θ₁ n) (Fin.cast (by rw [hθ₁_eq' n]) i)
    obtain ⟨⟨s, y⟩, hy_mem, θ₂, hθ₂_mono, hθ₂_tend⟩ :=
      ((isCompact_univ_pi fun _ : Fin (k + 2) ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_univ_pi fun _ : Fin (k + 2) ↦ hK₀)).tendsto_subseq
      (x := fun n ↦ (fun i ↦ (t₁ n i : ℝ), fun i ↦ fn (ψ (θ₁ n)) (t₁ n i)))
      (fun n ↦ ⟨fun i _ ↦ (t₁ n i).property, fun i _ ↦ hclK₀ _ (hfn _) _⟩)
    have hs_tend := tendsto_pi_nhds.mp ((continuous_fst.tendsto _).comp hθ₂_tend)
    have hy_tend := tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp hθ₂_tend)
    have ht₁_prop : ∀ n, t₁ n 0 = 0 ∧ t₁ n (Fin.last (k + 1)) = 1 ∧
        (∀ j : Fin (k + 1), δ m < (t₁ n j.succ : ℝ) - (t₁ n j.castSucc : ℝ)) ∧
        ∀ (j : Fin (k + 1)) (u v : I), t₁ n j.castSucc ≤ u → u < t₁ n j.succ →
          t₁ n j.castSucc ≤ v → v < t₁ n j.succ →
            dist (fn (ψ (θ₁ n)) u) (fn (ψ (θ₁ n)) v) < (1 / 2 : ℝ) ^ (m + 1) := fun n ↦
      ⟨htn0 (θ₁ n), by simpa [t₁, Fin.cast_last] using htn1 (θ₁ n),
        fun j ↦ htn_gap (θ₁ n) (Fin.cast (by rw [hθ₁_eq' n]) j),
        fun j u v hu1 hu2 hv1 hv2 ↦ htn_osc (θ₁ n)
          (Fin.cast (by rw [hθ₁_eq' n]) j) u v hu1 hu2 hv1 hv2⟩
    refine ⟨θ₁ ∘ θ₂, hθ₁_mono.comp hθ₂_mono, k, s, y, fun n ↦ t₁ (θ₂ n),
      tendsto_nhds_unique (hs_tend 0) (by simp [fun n ↦ (ht₁_prop (θ₂ n)).1]),
      tendsto_nhds_unique (hs_tend (Fin.last (k + 1))) (by simp [fun n ↦ (ht₁_prop (θ₂ n)).2.1]),
      fun j ↦ ge_of_tendsto ((hs_tend j.succ).sub (hs_tend j.castSucc))
        (Eventually.of_forall fun n ↦ ((ht₁_prop (θ₂ n)).2.2.1 j).le),
      fun i ↦ hy_mem.2 i (mem_univ i), fun n ↦ ht₁_prop (θ₂ n), hs_tend, hy_tend⟩
  obtain ⟨φ, hφ_mono, hφ_P⟩ := exists_subseq_diag hstep
    (by rintro m ψ ρ hρ ⟨k, s, y, t, hs0, hs1, hsgap, hyK, htprop, hstend, hytend⟩
        exact ⟨k, s, y, fun n ↦ t (ρ n), hs0, hs1, hsgap, hyK, fun n ↦ htprop (ρ n),
          fun i ↦ (hstend i).comp hρ.tendsto_atTop, fun i ↦ (hytend i).comp hρ.tendsto_atTop⟩)
  choose km sm ym tm hsm0 hsm1 hsm_gap hymK htm_prop htm_tend hym_tend using hφ_P
  have hsm_mono : ∀ m, StrictMono (sm m) := fun m ↦
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ by linarith [hsm_gap m j, hδ_pos m]
  let gm : ℕ → SkorokhodIcc 1 E := fun m ↦ stepFunIcc (hsm0 m) (hsm1 m) (hsm_mono m) (ym m)
  have hgmK : ∀ m t, gm m t ∈ K₀ := fun m t ↦ hymK m _
  have hym1_eq : ∀ m, ym m (Fin.last (km m + 1)) = ym 0 (Fin.last (km 0 + 1)) := fun m ↦ by
    have hfn1 : ∀ r, Tendsto (fun n ↦ fn (φ (r + 1 + n)) 1) atTop
        (𝓝 (ym r (Fin.last (km r + 1)))) := fun r ↦ by
      simpa only [fun n ↦ (htm_prop r n).2.1] using hym_tend r (Fin.last (km r + 1))
    exact tendsto_nhds_unique (hfn1 m) (((hfn1 0).comp (tendsto_add_atTop_nat m)).congr fun n ↦ by
      change fn (φ (0 + 1 + (n + m))) 1 = fn (φ (m + 1 + n)) 1; ring_nf)
  have hgm_cauchy : ∀ m₁ m₂ : ℕ, ∀ t : I,
      dist (gm m₁ t) (gm m₂ t) ≤ (1 / 2 : ℝ) ^ m₁ + (1 / 2 : ℝ) ^ m₂ := by
    intro m₁ m₂ t; rcases eq_or_lt_of_le t.property.2 with ht1 | ht_lt
    · rw [show t = 1 from Subtype.ext ht1]
      change dist (ym m₁ (partIdxIcc (sm m₁) 1)) (ym m₂ (partIdxIcc (sm m₂) 1)) ≤ _
      rw [partIdxIcc_one (hsm1 m₁), partIdxIcc_one (hsm1 m₂), hym1_eq m₁, hym1_eq m₂, dist_self]
      positivity
    · rcases exists_mem_Ico_part (hsm0 m₁) (hsm1 m₁) t.property.1 ht_lt with ⟨j₁, hj₁1, hj₁2⟩
      rcases exists_mem_Ico_part (hsm0 m₂) (hsm1 m₂) t.property.1 ht_lt with ⟨j₂, hj₂1, hj₂2⟩
      let b : ℝ := min (sm m₁ j₁.succ) (sm m₂ j₂.succ)
      let u : I := ⟨((t : ℝ) + b) / 2, by linarith [t.property.1, lt_min hj₁2 hj₂2], by
        linarith [min_le_left (sm m₁ j₁.succ) (sm m₂ j₂.succ),
          hsm1 m₁ ▸ (hsm_mono m₁).monotone (Fin.le_last j₁.succ), lt_min hj₁2 hj₂2]⟩
      have hEv (r s : ℕ) (j : Fin (km r + 1)) (h1 : sm r j.castSucc < (u : ℝ))
          (h2 : (u : ℝ) < sm r j.succ) :
          ∀ᶠ n in atTop, dist (fn (φ (r + 1 + (n + s))) u) (ym r j.castSucc) < (1 / 2 : ℝ) ^ r := by
        filter_upwards [((htm_tend r j.castSucc).comp (tendsto_add_atTop_nat s)).eventually
          (Iio_mem_nhds h1), ((htm_tend r j.succ).comp (tendsto_add_atTop_nat s)).eventually
          (Ioi_mem_nhds h2), ((hym_tend r j.castSucc).comp (tendsto_add_atTop_nat s)).eventually
          (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (r + 1)))]
          with n hlt1 hlt2 hball
        have hosc := (htm_prop r (n + s)).2.2.2 j u (tm r (n + s) j.castSucc) (le_of_lt hlt1) hlt2
          le_rfl (Subtype.coe_lt_coe.mp (by linarith [(htm_prop r (n + s)).2.2.1 j, hδ_pos r]))
        simp only [Function.comp_apply] at hball
        linarith [dist_triangle (fn (φ (r + 1 + (n + s))) u)
          (fn (φ (r + 1 + (n + s))) (tm r (n + s) j.castSucc)) (ym r j.castSucc),
          show (1 / 2 : ℝ) ^ (r + 1) + (1 / 2 : ℝ) ^ (r + 1) = (1 / 2 : ℝ) ^ r by ring]
      obtain ⟨n, h1, h2⟩ := ((hEv m₁ m₂ j₁
        (by change sm m₁ j₁.castSucc < ((t : ℝ) + b) / 2; linarith [lt_min hj₁2 hj₂2])
        (by change ((t : ℝ) + b) / 2 < sm m₁ j₁.succ
            linarith [lt_min hj₁2 hj₂2, min_le_left (sm m₁ j₁.succ) (sm m₂ j₂.succ)])).and
        (hEv m₂ m₁ j₂ (by change sm m₂ j₂.castSucc < ((t : ℝ) + b) / 2; linarith [lt_min hj₁2 hj₂2])
        (by change ((t : ℝ) + b) / 2 < sm m₂ j₂.succ
            linarith [lt_min hj₁2 hj₂2, min_le_right (sm m₁ j₁.succ) (sm m₂ j₂.succ)]))).exists
      rw [show m₁ + 1 + (n + m₂) = m₂ + 1 + (n + m₁) by omega] at h1
      change dist (ym m₁ (partIdxIcc (sm m₁) t.val)) (ym m₂ (partIdxIcc (sm m₂) t.val)) ≤ _
      rw [partIdxIcc_eq_of_mem_Ico (hsm_mono m₁) j₁ hj₁1 hj₁2,
        partIdxIcc_eq_of_mem_Ico (hsm_mono m₂) j₂ hj₂1 hj₂2]
      linarith [dist_triangle_left (ym m₁ j₁.castSucc) (ym m₂ j₂.castSucc)
        (fn (φ (m₂ + 1 + (n + m₁))) u)]
  have hpow0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex_lim : ∀ t : I, ∃ z : E, Tendsto (fun m ↦ gm m t) atTop (𝓝 z) := fun t ↦ by
    have hcauchy : CauchySeq (fun m ↦ gm m t) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := (hpow0.eventually (Iio_mem_nhds
        (by linarith : 0 < ε / 2))).exists_forall_of_atTop
      exact ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ by linarith [hgm_cauchy m₁ m₂ t, hN m₁ hm₁, hN m₂ hm₂]⟩
    obtain ⟨z, _, ψ, hψ_mono, hz_sub⟩ := hK₀.tendsto_subseq (fun m ↦ hgmK m t)
    exact ⟨z, tendsto_nhds_of_cauchySeq_of_subseq hcauchy hψ_mono.tendsto_atTop hz_sub⟩
  choose ffun hffun using hex_lim
  have hf_unif : ∀ m : ℕ, ∀ t : I, dist (ffun t) (gm m t) ≤ (1 / 2 : ℝ) ^ m := fun m t ↦
    le_of_tendsto_of_tendsto ((hffun t).dist tendsto_const_nhds)
      (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ) ^ m)).add hpow0)
      (Eventually.of_forall fun m₂ ↦ by dsimp only; rw [dist_comm]; exact hgm_cauchy m m₂ t)
  let f : SkorokhodIcc 1 E := ⟨ffun, isCadlag_of_uniform_pow_half hK₀ hgmK hf_unif⟩
  have hfn_tend : Tendsto (fn ∘ φ) atTop (𝓝 f) := by
    rw [(nhds_hasBasis f).tendsto_right_iff]; rintro ⟨q₁, q₂⟩ ⟨hq₁, hq₂⟩
    rcases Metric.mem_uniformity_dist.mp hq₂ with ⟨ε, hε, hε_sub⟩
    obtain ⟨m, hm1, hm2⟩ := ((hpow0.eventually (Iio_mem_nhds hq₁)).and
      (hpow0.eventually (Iio_mem_nhds (by linarith : 0 < ε / 2)))).exists
    obtain ⟨N, hN⟩ := ((eventually_all.mpr fun i ↦ ((htm_tend m i).eventually
      (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m))).mono fun n hn ↦ by
        simpa only [Metric.mem_ball, Real.dist_eq] using hn.le).and
      (eventually_all.mpr fun i ↦ ((hym_tend m i).eventually (Metric.ball_mem_nhds _
        (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1)))).mono fun n hn ↦ by
          simpa only [Metric.mem_ball] using hn.le)).exists_forall_of_atTop
    rw [eventually_atTop]; refine ⟨m + 1 + N, fun n hn ↦ ?_⟩
    let p : ℕ := n - (m + 1); have hnp : m + 1 + p = n := by omega
    rcases hN p (by omega) with ⟨htp, hyp⟩
    have htm_mono : StrictMono (fun i ↦ (tm m p i : ℝ)) :=
      Fin.strictMono_iff_lt_succ.mpr fun j ↦ by linarith [(htm_prop m p).2.2.1 j, hδ_pos m]
    have htm0 : (tm m p 0 : ℝ) = 0 := congrArg Subtype.val (htm_prop m p).1
    have htm1 : (tm m p (Fin.last (km m + 1)) : ℝ) = 1 := congrArg Subtype.val (htm_prop m p).2.1
    let lam : TimeChange 1 := pwLinTimeChangeIcc (hsm0 m) (hsm1 m) (hsm_mono m) htm0 htm1 htm_mono
    refine ⟨lam.symm, fun t ↦ ?_, fun t ↦ hε_sub ?_⟩
    · have hlt := (pwLinVal_sub_self_abs_le (hsm0 m) (hsm1 m) (hsm_mono m) htp
        (lam.symm t).property).trans_lt hm1
      change |(lam (lam.symm t) : ℝ) - (lam.symm t : ℝ)| < q₁ at hlt
      rwa [lam.apply_symm_apply, abs_sub_comm] at hlt
    · let s : I := lam.symm t
      have hgm_f : dist (gm m s) (f s) ≤ (1 / 2 : ℝ) ^ m := by rw [dist_comm]; exact hf_unif m s
      have hfn_gm : dist (fn (φ n) t) (gm m s) ≤ (1 / 2 : ℝ) ^ m := by
        rw [← hnp, show t = lam s from (lam.apply_symm_apply t).symm]
        rcases eq_or_lt_of_le s.property.2 with hs1 | hs_lt
        · have hlam1 : lam 1 = 1 := TimeChange.map_right lam zero_le_one
          rw [show s = 1 from Subtype.ext hs1, hlam1]
          change dist (fn (φ (m + 1 + p)) 1) (ym m (partIdxIcc (sm m) 1)) ≤ _
          rw [partIdxIcc_one (hsm1 m), ← (htm_prop m p).2.1]
          linarith [hyp (Fin.last (km m + 1)), show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) by positivity,
            show (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m by ring]
        · rcases exists_mem_Ico_part (hsm0 m) (hsm1 m) s.property.1 hs_lt with ⟨j, hj1, hj2⟩
          have hmaps := pwLinVal_maps_Ico (hsm_mono m) htm_mono j hj1 hj2
          change dist (fn (φ (m + 1 + p)) (lam s)) (ym m (partIdxIcc (sm m) s.val)) ≤ _
          rw [partIdxIcc_eq_of_mem_Ico (hsm_mono m) j hj1 hj2]
          have hosc := (htm_prop m p).2.2.2 j (lam s) (tm m p j.castSucc)
            hmaps.1 hmaps.2 le_rfl (htm_mono j.castSucc_lt_succ)
          linarith [dist_triangle (fn (φ (m + 1 + p)) (lam s))
            (fn (φ (m + 1 + p)) (tm m p j.castSucc)) (ym m j.castSucc), hyp j.castSucc,
            show (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m by ring]
      change dist (f (lam.symm t)) (fn (φ n) t) < ε
      linarith [dist_triangle (f s) (gm m s) (fn (φ n) t), dist_comm (f s) (gm m s),
        dist_comm (gm m s) (fn (φ n) t)]
  exact ⟨f, isClosed_closure.mem_of_tendsto hfn_tend (Eventually.of_forall fun n ↦ hfn (φ n)),
    φ, hφ_mono, hfn_tend⟩

end ArzelaAscoli

/-! ### Part 5: Path Lifting Along Compact Ranges -/

section PathLifting

/-- If $x \in D([0, T], E)$ takes values in $\iota(K_0)$ for a compact $K_0 \subseteq F$ and
continuous injection $\iota : F \to E$ into a Hausdorff space $E$, then $x$ lifts to
$y \in D([0, T], F)$ with values in $K_0$. -/
theorem exists_lift_of_isCompact_range {T : ℝ} {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [T2Space E] {ι : F → E} (hι_cont : Continuous ι)
    (hι_inj : Function.Injective ι) {K₀ : Set F} (hK₀ : IsCompact K₀)
    (x : SkorokhodIcc T E) (hx : ∀ t, x t ∈ ι '' K₀) :
    ∃ y : SkorokhodIcc T F, (∀ t, y t ∈ K₀) ∧ map ι hι_cont y = x := by
  classical
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀
  let φ : K₀ → E := fun z ↦ ι z.val
  have hφ_emb : Topology.IsClosedEmbedding φ :=
    (hι_cont.comp continuous_subtypeVal).isClosedEmbedding fun _ _ h ↦ Subtype.ext (hι_inj h)
  choose z_fun hz_eq using fun t ↦ show ∃ z : K₀, φ z = x t from
    let ⟨w, hw, hwt⟩ := hx t; ⟨⟨w, hw⟩, hwt⟩
  have hz_cadlag : IsCadlag z_fun := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · change Tendsto z_fun (𝓝[>] t) (𝓝 (z_fun t))
      rw [hφ_emb.isEmbedding.isInducing.tendsto_nhds_iff]
      simpa only [Function.comp_def, hz_eq] using (x.isRightContinuous t).tendsto
    · rcases (𝓝[<] t).eq_or_neBot with hbot | _
      · exact ⟨z_fun t, by rw [hbot]; exact tendsto_bot⟩
      · obtain ⟨L, hL⟩ := x.isCadlag.tendsto_nhdsLT t
        rcases hφ_emb.isClosed_range.mem_of_tendsto hL
          (Eventually.of_forall fun s ↦ ⟨z_fun s, hz_eq s⟩) with ⟨L₀, hL₀⟩
        exact ⟨L₀, hφ_emb.isEmbedding.isInducing.tendsto_nhds_iff.mpr
          (by simpa only [Function.comp_def, hz_eq, hL₀] using hL)⟩
  exact ⟨⟨fun t ↦ (z_fun t).val, hz_cadlag.continuous_comp continuous_subtypeVal⟩,
    fun t ↦ (z_fun t).property, by ext t; exact hz_eq t⟩

end PathLifting

end ProbabilityTheory.SkorokhodIcc

namespace MeasureTheory

/-- Injectivity of pushforward measures along a continuous injection on a compact exhaustion:
Borel measures on a Borel space $X$ concentrated on $\bigcup_{n \in \mathbb{N}} K_n$
($K_n$ compact) with equal pushforwards under a continuous injection $\Phi : X \to Y$ into a
Hausdorff Borel space $Y$ are equal. -/
theorem eq_of_map_eq_of_isCompact_exhaustion {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {Φ : X → Y} (hΦ_cont : Continuous Φ) (hΦ_inj : Function.Injective Φ)
    {K : ℕ → Set X} (hK_comp : ∀ n, IsCompact (K n))
    {μ ν : Measure X}
    (hμ_supp : μ (⋃ n, K n)ᶜ = 0) (hν_supp : ν (⋃ n, K n)ᶜ = 0)
    (hmap : μ.map Φ = ν.map Φ) : μ = ν := by
  have hrest : ∀ n : ℕ, μ.restrict (K n) = ν.restrict (K n) := fun n ↦ by
    have : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK_comp n)
    let φ : K n → Y := fun z ↦ Φ z.val
    have hφ_memb : MeasurableEmbedding φ :=
      ((hΦ_cont.comp continuous_subtypeVal).isClosedEmbedding
        fun _ _ h ↦ Subtype.ext (hΦ_inj h)).measurableEmbedding
    ext S hS
    rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
    have hS'_meas : MeasurableSet ((Subtype.val : K n → X) ⁻¹' S) :=
      continuous_subtypeVal.measurable hS
    have himg_meas : MeasurableSet (Φ '' (S ∩ K n)) := by
      have himg : Φ '' (S ∩ K n) = φ '' ((Subtype.val : K n → X) ⁻¹' S) := by
        ext y; constructor <;> rintro ⟨a, ha⟩
        · exact ⟨⟨a, ha.1.2⟩, ha.1.1, ha.2⟩
        · exact ⟨a.val, ⟨ha.1, a.property⟩, ha.2⟩
      rw [himg]; exact hφ_memb.measurableSet_image.mpr hS'_meas
    have hpre : Φ ⁻¹' (Φ '' (S ∩ K n)) = S ∩ K n := hΦ_inj.preimage_image (S ∩ K n)
    have h1 := congrArg (fun m ↦ m (Φ '' (S ∩ K n))) hmap
    rwa [Measure.map_apply hΦ_cont.measurable himg_meas,
      Measure.map_apply hΦ_cont.measurable himg_meas, hpre] at h1
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_supp),
    ← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν_supp), Measure.restrict_iUnion_congr]
  exact hrest

end MeasureTheory

end PaperLib
