module

public import PaperLib.Probability.Coupling.MaximalCoupling
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Partial.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.MeasureTheory.OptimalTransport.Cost.WeakConvergence

/-!
# Dobrushin Maximal Couplings and Piccoli–Rossi Unbalanced Optimal Transport

Develops the Jordan–Hahn lattice-meet subtraction formulas, Dobrushin's maximal coupling optimality
for discrete Hamming and bounded vanishing-diagonal costs (reusing
`ProbabilityTheory.dobrushinCoupling`, `ProbabilityTheory.isCoupling_dobrushinCoupling`, and the
overlap–variation identities `ProbabilityTheory.two_mul_inf_univ_add_etvDist` and
`ProbabilityTheory.two_mul_inf_real_univ_add_tvDist` from
`PaperLib.Probability.Coupling.MaximalCoupling`), and Piccoli–Rossi–Villani unbalanced optimal
transport with linear mass-deviation penalty:

1. **Jordan–Hahn lattice-meet subtraction & domination**: `(μ - ν)_+ ≤ μ`, `(μ - ν)_- ≤ ν`, and
   `μ ⊓ ν = μ - (μ - ν)_+ = ν - (μ - ν)_-`, complementing the additive overlap–variation identities
   from `PaperLib.Probability.Coupling.MaximalCoupling`.
2. **Dobrushin maximal coupling for Hamming transport**: optimality of
   `ProbabilityTheory.dobrushinCoupling μ ν` for `hammingCost`,
   `2 * TauCeti.transportCost hammingCost μ ν = etvDist μ ν`, and bounded-cost / `W_1` bounds.
3. **Piccoli–Rossi unbalanced transport**: `IsSubCoupling` and `unbalancedTransportCost`, with
   mass-difference lower bounds, `partialTransportCost` bridge, and `etvDist` diagonal bound.
4. **Truncation, triangle inequality, and weak convergence**: equal-mass truncated-cost identity,
   general-mass standard Borel triangle inequality, `ProbabilityMeasure` weak-convergence
   metrization (`0 < lam < ∞`), Polish separation (`0 < lam ≤ ∞`), and `ℝ` unequal-mass witness.

## Main declarations

- `MeasureTheory.posPart_toJordanDecomposition_toSignedMeasure_sub_le`,
  `MeasureTheory.negPart_toJordanDecomposition_toSignedMeasure_sub_le`,
  `MeasureTheory.inf_eq_sub_posPart_toJordanDecomposition`,
  `MeasureTheory.inf_eq_sub_negPart_toJordanDecomposition`.
- `MeasureTheory.hammingCost`, `MeasureTheory.two_mul_lintegral_hammingCost_dobrushinCoupling`,
  `MeasureTheory.isOptimalCoupling_dobrushinCoupling`,
  `MeasureTheory.two_mul_transportCost_hammingCost`,
  `MeasureTheory.two_mul_transportCost_le_mul_etvDist`,
  `MeasureTheory.two_mul_wassersteinEDist_one_le_mul_etvDist`.
- `MeasureTheory.IsSubCoupling`, `MeasureTheory.unbalancedTransportCost`,
  `MeasureTheory.unbalancedTransportCost_eq_iInf_partialTransportCost`,
  `MeasureTheory.unbalancedTransportCost_le_mul_etvDist`,
  `MeasureTheory.unbalancedTransportCost_eq_transportCost_min`,
  `MeasureTheory.unbalancedTransportCost_edist_triangle`,
  `MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_unbalancedTransportCost_edist`,
  `MeasureTheory.unbalancedTransportCost_edist_eq_zero_iff`,
  `MeasureTheory.exists_unequal_mass_transportCost_top_unbalancedTransportCost_one_real`.

## References

* Bakytzhan Kurmanbek, Elina Robeva, *Multivariate Super-Resolution without Separation*,
  arXiv:2210.09979 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory
/-! ### 1. Jordan–Hahn lattice-meet subtraction and domination -/

section JordanMeet

variable {X : Type*} [MeasurableSpace X]

/-- The positive part of the Jordan decomposition of `μ - ν` is dominated by `μ`. -/
theorem posPart_toJordanDecomposition_toSignedMeasure_sub_le (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart ≤ μ :=
  (Measure.le_add_left le_rfl).trans_eq ProbabilityTheory.inf_add_toJordanDecomposition_posPart

/-- The negative part of the Jordan decomposition of `μ - ν` is dominated by `ν`. -/
theorem negPart_toJordanDecomposition_toSignedMeasure_sub_le (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart ≤ ν :=
  (Measure.le_add_left le_rfl).trans_eq ProbabilityTheory.inf_add_toJordanDecomposition_negPart

/-- The lattice meet `μ ⊓ ν` equals `μ` minus the positive part of `μ - ν`. -/
theorem inf_eq_sub_posPart_toJordanDecomposition (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ ⊓ ν = μ - (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart := by
  nth_rw 2 [← ProbabilityTheory.inf_add_toJordanDecomposition_posPart (μ := μ) (ν := ν)]
  exact Measure.add_sub_cancel.symm

/-- The lattice meet `μ ⊓ ν` equals `ν` minus the negative part of `μ - ν`. -/
theorem inf_eq_sub_negPart_toJordanDecomposition (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ ⊓ ν = ν - (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart := by
  nth_rw 2 [← ProbabilityTheory.inf_add_toJordanDecomposition_negPart (μ := μ) (ν := ν)]
  exact Measure.add_sub_cancel.symm

end JordanMeet
/-! ### 2. Dobrushin maximal coupling and discrete Hamming cost -/

section DobrushinDef

variable {X : Type*}

/-- The discrete Hamming cost on `X × X`, equal to `0` on the diagonal and `1` off the diagonal. -/
def hammingCost (z : X × X) : ℝ≥0∞ :=
  have := Classical.propDecidable (z.1 = z.2)
  if z.1 = z.2 then 0 else 1

/-- Explicit conditional formula for `MeasureTheory.hammingCost`. -/
theorem hammingCost_def (z : X × X) :
    hammingCost z = (have := Classical.propDecidable (z.1 = z.2); if z.1 = z.2 then 0 else 1) :=
  rfl

/-- On the diagonal, the discrete Hamming cost vanishes. -/
@[simp, grind =]
theorem hammingCost_self (x : X) : hammingCost (x, x) = 0 := by simp [hammingCost]

/-- Off the diagonal, the discrete Hamming cost equals `1`. -/
theorem hammingCost_of_ne {x y : X} (h : x ≠ y) : hammingCost (x, y) = 1 := by simp [hammingCost, h]

/-- The discrete Hamming cost is symmetric. -/
theorem hammingCost_comm (x y : X) : hammingCost (x, y) = hammingCost (y, x) :=
  by classical exact if h : x = y then h ▸ rfl else
    (hammingCost_of_ne h).trans (hammingCost_of_ne (Ne.symm h)).symm

end DobrushinDef

section DobrushinMaximal

variable {X : Type*} [MeasurableSpace X]

/-- Under `[MeasurableEq X]`, the discrete Hamming cost is jointly measurable. -/
theorem measurable_hammingCost [MeasurableEq X] :
    Measurable (hammingCost : X × X → ℝ≥0∞) := by
  have h : (hammingCost : X × X → ℝ≥0∞) = {z : X × X | z.1 ≠ z.2}.indicator 1 := by
    ext z; by_cases hz : z.1 = z.2 <;> simp [hammingCost, hz]
  exact h ▸ measurable_const.indicator (measurableSet_eq_fun measurable_fst measurable_snd).compl

/-- Integrating `hammingCost` against `π` computes the off-diagonal mass `π {z | z.1 ≠ z.2}`. -/
theorem lintegral_hammingCost [MeasurableEq X] (π : Measure (X × X)) :
    ∫⁻ z, hammingCost z ∂π = π {z : X × X | z.1 ≠ z.2} := by
  have h : (hammingCost : X × X → ℝ≥0∞) = {z : X × X | z.1 ≠ z.2}.indicator 1 := by
    ext z; by_cases hz : z.1 = z.2 <;> simp [hammingCost, hz]
  have hmeas : MeasurableSet {z : X × X | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [h, lintegral_indicator_one hmeas]

/-- Twice the Hamming cost of `ProbabilityTheory.dobrushinCoupling μ ν` equals `etvDist μ ν`. -/
theorem two_mul_lintegral_hammingCost_dobrushinCoupling [MeasurableEq X] {μ ν : Measure X}
    [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    2 * ∫⁻ z, hammingCost z ∂ProbabilityTheory.dobrushinCoupling μ ν = etvDist μ ν := by
  rw [lintegral_hammingCost]
  exact ProbabilityTheory.two_mul_dobrushinCoupling_compl_diagonal hmass

/-- **Dobrushin's maximal coupling theorem**: `ProbabilityTheory.dobrushinCoupling` is optimal for
`hammingCost`. -/
theorem isOptimalCoupling_dobrushinCoupling [MeasurableEq X] {μ ν : Measure X}
    [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    TauCeti.IsOptimalCoupling hammingCost (ProbabilityTheory.dobrushinCoupling μ ν) μ ν := by
  refine TauCeti.isOptimalCoupling_iff.2 ⟨ProbabilityTheory.isCoupling_dobrushinCoupling hmass,
    fun σ hσ ↦ ?_⟩
  rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top,
    two_mul_lintegral_hammingCost_dobrushinCoupling hmass, lintegral_hammingCost]
  exact ProbabilityTheory.etvDist_le_two_mul_measure_compl_diagonal hσ

/-- For equal-mass finite measures under `[MeasurableEq X]`, `2 * T_{hammingCost} = etvDist`. -/
theorem two_mul_transportCost_hammingCost [MeasurableEq X] {μ ν : Measure X}
    [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    2 * TauCeti.transportCost hammingCost μ ν = etvDist μ ν := by
  rw [← (isOptimalCoupling_dobrushinCoupling hmass).lintegral_eq,
    two_mul_lintegral_hammingCost_dobrushinCoupling hmass]

/-- For `c : X × X → ℝ≥0∞` vanishing on the diagonal and bounded by `M ≠ ∞`, twice the transport
cost between equal-mass finite measures is at most `M * etvDist μ ν`. -/
theorem two_mul_transportCost_le_mul_etvDist [MeasurableEq X] {c : X × X → ℝ≥0∞} {M : ℝ≥0∞}
    (hdiag : ∀ x, c (x, x) = 0) (hbound : ∀ z, c z ≤ M) (hM : M ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    2 * TauCeti.transportCost c μ ν ≤ M * etvDist μ ν := by
  have hcle : c ≤ fun z ↦ M * hammingCost z := fun ⟨x, y⟩ ↦ by
    by_cases hxy : x = y
    · subst hxy; simp [hdiag]
    · simpa [hammingCost_of_ne hxy] using hbound (x, y)
  refine (mul_le_mul_right (TauCeti.transportCost_mono hcle) 2).trans_eq ?_
  have hMmul : TauCeti.transportCost (fun z ↦ M * hammingCost z) μ ν =
      M * TauCeti.transportCost hammingCost μ ν := by
    rcases eq_or_ne M 0 with rfl | hM0
    · simpa using
        TauCeti.transportCost_zero ⟨_, ProbabilityTheory.isCoupling_dobrushinCoupling hmass⟩
    · exact TauCeti.transportCost_const_mul hM0 hM
  rw [hMmul, ← mul_assoc, mul_comm 2 M, mul_assoc, two_mul_transportCost_hammingCost hmass]

/-- On an extended pseudometric space with measurable distance and measurable diagonal bounded by
`D ≠ ∞`, `2 * TauCeti.wassersteinEDist 1 μ ν ≤ D * etvDist μ ν` on equal-mass finite measures. -/
theorem two_mul_wassersteinEDist_one_le_mul_etvDist {Y : Type*} [PseudoEMetricSpace Y]
    [MeasurableSpace Y] [MeasurableEq Y] (hd : Measurable fun z : Y × Y ↦ edist z.1 z.2)
    {D : ℝ≥0∞} (hD : ∀ x y : Y, edist x y ≤ D) (hD_top : D ≠ ∞)
    {μ ν : Measure Y} [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    2 * TauCeti.wassersteinEDist 1 μ ν ≤ D * etvDist μ ν := by
  rw [TauCeti.wassersteinEDist_one_eq_transportCost hd]
  exact two_mul_transportCost_le_mul_etvDist edist_self (fun z ↦ hD z.1 z.2) hD_top hmass

end DobrushinMaximal
/-! ### 3. Sub-couplings and Piccoli–Rossi unbalanced optimal transport cost -/

section SubCoupling

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- `IsSubCoupling π μ ν` states that `π : Measure (X × Y)` is a sub-coupling between `μ` and `ν`:
its first marginal is dominated by `μ` and its second marginal is dominated by `ν`. -/
structure IsSubCoupling (π : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) : Prop where
  /-- The first marginal of a sub-coupling is at most the source measure `μ`. -/
  fst_le : π.fst ≤ μ
  /-- The second marginal of a sub-coupling is at most the target measure `ν`. -/
  snd_le : π.snd ≤ ν

/-- Characterization of `MeasureTheory.IsSubCoupling` by its first and second marginal bounds. -/
@[simp, grind =]
theorem isSubCoupling_iff {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} :
    IsSubCoupling π μ ν ↔ π.fst ≤ μ ∧ π.snd ≤ ν :=
  ⟨fun h ↦ ⟨h.fst_le, h.snd_le⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The zero measure on `X × Y` is a sub-coupling of any pair of measures `μ` and `ν`. -/
theorem isSubCoupling_zero (μ : Measure X) (ν : Measure Y) :
    IsSubCoupling (0 : Measure (X × Y)) μ ν :=
  ⟨Measure.fst_zero.trans_le (Measure.zero_le μ), Measure.snd_zero.trans_le (Measure.zero_le ν)⟩

/-- Every full coupling (`TauCeti.IsCoupling`) is a sub-coupling. -/
theorem _root_.TauCeti.IsCoupling.isSubCoupling {π : Measure (X × Y)} {μ : Measure X}
    {ν : Measure Y} (hπ : TauCeti.IsCoupling π μ ν) :
    IsSubCoupling π μ ν := ⟨hπ.fst_eq.le, hπ.snd_eq.le⟩

/-- Exchanging coordinates sends a sub-coupling of `μ` and `ν` to a sub-coupling of `ν` and `μ`. -/
protected theorem IsSubCoupling.swap {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hπ : IsSubCoupling π μ ν) : IsSubCoupling (π.map Prod.swap) ν μ :=
  ⟨Measure.fst_map_swap.le.trans hπ.snd_le, Measure.snd_map_swap.le.trans hπ.fst_le⟩

/-- Positive non-vacuity witness on `ℝ × ℝ`: `Measure.dirac (0, 0)` is a nonzero strict
sub-coupling between `Measure.dirac 0` and `(2 : ℝ≥0∞) • Measure.dirac 0`. -/
theorem exists_isSubCoupling_real_witness :
    ∃ π : Measure (ℝ × ℝ), π ≠ 0 ∧
      IsSubCoupling π (Measure.dirac (0 : ℝ)) ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) := by
  refine ⟨Measure.dirac ((0 : ℝ), (0 : ℝ)), Measure.measure_univ_ne_zero.1 (by simp), ?_⟩
  have hc := TauCeti.isCoupling_dirac_dirac (0 : ℝ) (0 : ℝ)
  refine ⟨hc.fst_eq.le, hc.snd_eq.le.trans (Measure.le_iff.2 fun s _ ↦ ?_)⟩
  simpa only [smul_apply, smul_eq_mul, one_mul] using
    mul_le_mul_left (one_le_two : (1 : ℝ≥0∞) ≤ 2) (Measure.dirac (0 : ℝ) s)

/-- Negative non-tautology witness on `ℝ × ℝ`: `(2 : ℝ≥0∞) • Measure.dirac (0, 0)` fails to be a
sub-coupling of `Measure.dirac 0` with itself. -/
theorem exists_not_isSubCoupling_real_witness :
    ∃ π : Measure (ℝ × ℝ), ¬ IsSubCoupling π (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ)) :=
  ⟨(2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (0 : ℝ)), fun h ↦ by
    have hu := h.fst_le univ; rw [Measure.fst_univ] at hu; simp at hu⟩

/-- **Piccoli–Rossi unbalanced optimal transport cost** for cost `c` and penalty `lam`. -/
def unbalancedTransportCost (c : X × Y → ℝ≥0∞) (lam : ℝ≥0∞) (μ : Measure X)
    (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × Y)) (_ : IsSubCoupling π μ ν),
    (∫⁻ z, c z ∂π + lam * ((μ univ - π univ) + (ν univ - π univ)))

/-- Explicit infimum formula for `MeasureTheory.unbalancedTransportCost`. -/
theorem unbalancedTransportCost_def (c : X × Y → ℝ≥0∞) (lam : ℝ≥0∞) (μ : Measure X)
    (ν : Measure Y) :
    unbalancedTransportCost c lam μ ν =
      ⨅ (π : Measure (X × Y)) (_ : IsSubCoupling π μ ν),
        (∫⁻ z, c z ∂π + lam * ((μ univ - π univ) + (ν univ - π univ))) :=
  rfl

/-- Every sub-coupling bounds `unbalancedTransportCost` from above by its objective. -/
theorem unbalancedTransportCost_le {c : X × Y → ℝ≥0∞} {lam : ℝ≥0∞} {μ : Measure X}
    {ν : Measure Y} {π : Measure (X × Y)} (hπ : IsSubCoupling π μ ν) :
    unbalancedTransportCost c lam μ ν ≤
      ∫⁻ z, c z ∂π + lam * ((μ univ - π univ) + (ν univ - π univ)) := iInf₂_le π hπ

/-- A lower bound valid for every sub-coupling bounds `unbalancedTransportCost` from below. -/
theorem le_unbalancedTransportCost {c : X × Y → ℝ≥0∞} {lam a : ℝ≥0∞} {μ : Measure X}
    {ν : Measure Y}
    (h : ∀ π, IsSubCoupling π μ ν →
      a ≤ ∫⁻ z, c z ∂π + lam * ((μ univ - π univ) + (ν univ - π univ))) :
    a ≤ unbalancedTransportCost c lam μ ν := le_iInf₂ h

/-- `unbalancedTransportCost c lam μ ν` is strictly below `a` iff some sub-coupling is. -/
theorem unbalancedTransportCost_lt_iff {c : X × Y → ℝ≥0∞} {lam a : ℝ≥0∞} {μ : Measure X}
    {ν : Measure Y} :
    unbalancedTransportCost c lam μ ν < a ↔
      ∃ π, IsSubCoupling π μ ν ∧
        ∫⁻ z, c z ∂π + lam * ((μ univ - π univ) + (ν univ - π univ)) < a := by
  simp only [unbalancedTransportCost, iInf_lt_iff, exists_prop]

/-- When the mass-deviation penalty is `0`, `MeasureTheory.unbalancedTransportCost` vanishes. -/
@[simp, grind =]
theorem unbalancedTransportCost_zero_penalty (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    unbalancedTransportCost c 0 μ ν = 0 :=
  le_antisymm
    (by simpa using unbalancedTransportCost_le (c := c) (lam := 0) (isSubCoupling_zero μ ν)) bot_le

end SubCoupling
/-! ### 4. Elementary bounds, partial-transport decomposition, and total-variation control -/

section BasicAndPartial

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Zero-plan upper bound**: `unbalancedTransportCost c lam μ ν ≤ lam * (μ univ + ν univ)`. -/
theorem unbalancedTransportCost_le_mul_add_univ (c : X × Y → ℝ≥0∞) (lam : ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) :
    unbalancedTransportCost c lam μ ν ≤ lam * (μ univ + ν univ) := by
  simpa using unbalancedTransportCost_le (c := c) (lam := lam) (isSubCoupling_zero μ ν)

/-- **Balanced transport upper bound**: for arbitrary measures `μ` and `ν`,
`unbalancedTransportCost c lam μ ν ≤ TauCeti.transportCost c μ ν`. -/
theorem unbalancedTransportCost_le_transportCost (c : X × Y → ℝ≥0∞) (lam : ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) :
    unbalancedTransportCost c lam μ ν ≤ TauCeti.transportCost c μ ν :=
  TauCeti.le_transportCost fun _ hπ ↦
    (unbalancedTransportCost_le hπ.isSubCoupling).trans_eq <| by
      rw [hπ.measure_univ_left, hπ.measure_univ_right, tsub_self, add_zero, mul_zero, add_zero]

/-- **Symmetric mass-excess lower bound**: for arbitrary measures `μ` and `ν`,
`lam * max (μ univ - ν univ) (ν univ - μ univ) ≤ unbalancedTransportCost c lam μ ν`. -/
theorem mul_max_sub_le_unbalancedTransportCost (c : X × Y → ℝ≥0∞) (lam : ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) :
    lam * max (μ univ - ν univ) (ν univ - μ univ) ≤ unbalancedTransportCost c lam μ ν :=
  le_unbalancedTransportCost fun π hπ ↦ by
    have h1 : π univ ≤ μ univ := by rw [← Measure.fst_univ]; exact hπ.fst_le univ
    have h2 : π univ ≤ ν univ := by rw [← Measure.snd_univ]; exact hπ.snd_le univ
    have hmax : max (μ univ - ν univ) (ν univ - μ univ) ≤
        (μ univ - π univ) + (ν univ - π univ) :=
      max_le ((tsub_le_tsub_left h2 (μ univ)).trans le_self_add)
        ((tsub_le_tsub_left h1 (ν univ)).trans le_add_self)
    exact (mul_le_mul_right hmax lam).trans le_add_self

/-- **Real mass-difference lower bound**: for finite measures `μ` and `ν`,
`lam * ‖μ.real univ - ν.real univ‖ₑ ≤ unbalancedTransportCost c lam μ ν`. -/
theorem mul_enorm_measureReal_sub_le_unbalancedTransportCost (c : X × Y → ℝ≥0∞) (lam : ℝ≥0∞)
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    lam * ‖μ.real univ - ν.real univ‖ₑ ≤ unbalancedTransportCost c lam μ ν := by
  have heq : ‖μ.real univ - ν.real univ‖ₑ = max (μ univ - ν univ) (ν univ - μ univ) := by
    rw [Real.eNorm_eq_ofReal_abs]
    rcases le_total (ν.real univ) (μ.real univ) with h | h
    · have h' : ν univ ≤ μ univ := by
        rw [← ofReal_measureReal (μ := ν), ← ofReal_measureReal (μ := μ)]
        exact ENNReal.ofReal_le_ofReal h
      rw [abs_of_nonneg (sub_nonneg.2 h), tsub_eq_zero_of_le h', max_eq_left (by positivity),
        ENNReal.ofReal_sub _ measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]
    · have h' : μ univ ≤ ν univ := by
        rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν)]
        exact ENNReal.ofReal_le_ofReal h
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), tsub_eq_zero_of_le h',
        max_eq_right (by positivity), ENNReal.ofReal_sub _ measureReal_nonneg, ofReal_measureReal,
        ofReal_measureReal]
  exact heq ▸ mul_max_sub_le_unbalancedTransportCost c lam μ ν

/-- **Bridge to partial optimal transport**: for measures of equal total mass
`μ univ = ν univ`, `unbalancedTransportCost c lam μ ν` equals the infimum over `ε ≤ μ univ` of
`TauCeti.partialTransportCost c μ ν ε + 2 * lam * ε`. -/
theorem unbalancedTransportCost_eq_iInf_partialTransportCost (c : X × Y → ℝ≥0∞) (lam : ℝ≥0∞)
    {μ : Measure X} {ν : Measure Y} (hmass : μ univ = ν univ) :
    unbalancedTransportCost c lam μ ν =
      ⨅ (ε : ℝ≥0∞) (_ : ε ≤ μ univ), (TauCeti.partialTransportCost c μ ν ε + 2 * lam * ε) := by
  refine le_antisymm (le_iInf₂ fun ε _ ↦ ?_) (le_unbalancedTransportCost fun π hπ ↦ ?_)
  · rw [TauCeti.partialTransportCost_def]
    simp only [ENNReal.iInf_add]
    refine le_iInf fun π ↦ le_iInf fun hfst ↦ le_iInf fun hsnd ↦ le_iInf fun hπmass ↦ ?_
    have hdef : μ univ - π univ ≤ ε := tsub_le_iff_left.2 hπmass
    calc unbalancedTransportCost c lam μ ν
        ≤ ∫⁻ z, c z ∂π + lam * ((μ univ - π univ) + (ν univ - π univ)) :=
          unbalancedTransportCost_le ⟨hfst, hsnd⟩
      _ = ∫⁻ z, c z ∂π + 2 * lam * (μ univ - π univ) := by
          rw [← hmass, ← two_mul (μ univ - π univ), ← mul_assoc, mul_comm lam 2]
      _ ≤ ∫⁻ z, c z ∂π + 2 * lam * ε := by gcongr
  · set ε := μ univ - π univ
    have hπ_le : π univ ≤ μ univ := by rw [← Measure.fst_univ]; exact hπ.fst_le univ
    have hπmass : μ univ ≤ π univ + ε := by rw [add_comm, tsub_add_cancel_of_le hπ_le]
    calc (⨅ (δ : ℝ≥0∞) (_ : δ ≤ μ univ), (TauCeti.partialTransportCost c μ ν δ + 2 * lam * δ))
        ≤ TauCeti.partialTransportCost c μ ν ε + 2 * lam * ε := iInf₂_le ε (tsub_le_self : ε ≤ _)
      _ ≤ ∫⁻ z, c z ∂π + 2 * lam * ε :=
          add_le_add (TauCeti.partialTransportCost_le_lintegral hπ.fst_le hπ.snd_le hπmass) le_rfl
      _ = ∫⁻ z, c z ∂π + lam * ((μ univ - π univ) + (ν univ - π univ)) := by
          rw [← hmass, ← two_mul ε, ← mul_assoc, mul_comm 2 lam]

/-- **Diagonal sub-coupling total-variation bound**: when `∀ x, c (x, x) = 0`, arbitrary finite
measures `μ, ν` satisfy `unbalancedTransportCost c lam μ ν ≤ lam * etvDist μ ν`. -/
theorem unbalancedTransportCost_le_mul_etvDist {c : X × X → ℝ≥0∞} (hdiag : ∀ x, c (x, x) = 0)
    (lam : ℝ≥0∞) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    unbalancedTransportCost c lam μ ν ≤ lam * etvDist μ ν := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have hc := Measure.isCoupling_diagonalCoupling (μ ⊓ ν)
  have hsub : IsSubCoupling (μ ⊓ ν).diagonalCoupling μ ν :=
    ⟨hc.fst_eq.le.trans inf_le_left, hc.snd_eq.le.trans inf_le_right⟩
  have hint : ∫⁻ z, c z ∂(μ ⊓ ν).diagonalCoupling = 0 := nonpos_iff_eq_zero.1 <| by
    rw [← (Measure.measurePreserving_diagonal (μ ⊓ ν)).map_eq]
    exact (lintegral_map_le c (measurable_id'.prodMk measurable_id').aemeasurable).trans
      (by simp [hdiag])
  have htv : (μ univ - (μ ⊓ ν) univ) + (ν univ - (μ ⊓ ν) univ) = etvDist μ ν := by
    rw [← Measure.sub_apply .univ inf_le_left, ← Measure.sub_apply .univ inf_le_right,
      ← ProbabilityTheory.etvDist_eq_sub_inf_univ_add]
  exact (unbalancedTransportCost_le hsub).trans_eq <| by
    rw [hint, zero_add, hc.measure_univ_left.symm, htv]

/-- When `c` vanishes on the diagonal and `μ` is finite, `unbalancedTransportCost c lam μ μ = 0`. -/
@[simp]
theorem unbalancedTransportCost_self_eq_zero {c : X × X → ℝ≥0∞} (hdiag : ∀ x, c (x, x) = 0)
    (lam : ℝ≥0∞) (μ : Measure X) [IsFiniteMeasure μ] :
    unbalancedTransportCost c lam μ μ = 0 :=
  nonpos_iff_eq_zero.1 ((unbalancedTransportCost_le_mul_etvDist hdiag lam μ μ).trans_eq (by simp))

end BasicAndPartial
/-! ### 5. Truncated-cost identity, triangle inequality, weak convergence, and Polish separation -/

section TruncationAndMetric

/-- **Piccoli–Rossi–Villani truncated-cost identity**: for measurable `c` and equal-mass finite
measures `μ, ν`, `unbalancedTransportCost c lam μ ν = TauCeti.transportCost (min c (2 * lam)) μ ν`
for all `lam ∈ [0, ∞]`. -/
theorem unbalancedTransportCost_eq_transportCost_min {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {c : X × Y → ℝ≥0∞} (hc : Measurable c)
    (lam : ℝ≥0∞) {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) :
    unbalancedTransportCost c lam μ ν =
      TauCeti.transportCost (fun z ↦ min (c z) (2 * lam)) μ ν := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  refine le_antisymm (TauCeti.le_transportCost fun πbar hπbar ↦ ?_)
    (le_unbalancedTransportCost fun π hπ ↦ ?_)
  · have : IsFiniteMeasure πbar := hπbar.isFiniteMeasure
    set E : Set (X × Y) := {z | c z ≤ 2 * lam}
    have hE : MeasurableSet E := hc measurableSet_Iic
    have hsub : IsSubCoupling (πbar.restrict E) μ ν :=
      ⟨(Measure.fst_mono Measure.restrict_le_self).trans hπbar.fst_eq.le,
       (Measure.snd_mono Measure.restrict_le_self).trans hπbar.snd_eq.le⟩
    have hπEc : πbar univ - (πbar.restrict E) univ = πbar Eᶜ := by
      rw [← measure_add_measure_compl hE (μ := πbar), Measure.restrict_apply_univ,
        ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
    calc unbalancedTransportCost c lam μ ν
        ≤ ∫⁻ z, c z ∂πbar.restrict E +
            lam * ((μ univ - (πbar.restrict E) univ) + (ν univ - (πbar.restrict E) univ)) :=
          unbalancedTransportCost_le hsub
      _ = ∫⁻ z in E, c z ∂πbar + 2 * lam * πbar Eᶜ := by
          rw [← hmass, hπbar.measure_univ_left, hπEc, ← two_mul, ← mul_assoc, mul_comm lam 2]
      _ = ∫⁻ z, min (c z) (2 * lam) ∂πbar := by
          rw [← lintegral_add_compl (fun z ↦ min (c z) (2 * lam)) hE,
            setLIntegral_congr_fun hE (fun _ hz ↦ min_eq_left hz),
            setLIntegral_congr_fun hE.compl (fun _ hz ↦ min_eq_right (le_of_not_ge hz)),
            setLIntegral_const]
  · obtain ⟨ρ, -, hπρ, hρmass⟩ :=
      TauCeti.exists_isCoupling_add_of_le_marginals hmass hπ.fst_le hπ.snd_le
    calc TauCeti.transportCost (fun z ↦ min (c z) (2 * lam)) μ ν
        ≤ (∫⁻ z, min (c z) (2 * lam) ∂π) + ∫⁻ z, min (c z) (2 * lam) ∂ρ :=
          (TauCeti.transportCost_le_lintegral hπρ _).trans_eq (lintegral_add_measure _ _ _)
      _ ≤ (∫⁻ z, c z ∂π) + ∫⁻ _, 2 * lam ∂ρ :=
          add_le_add (lintegral_mono fun _ ↦ min_le_left _ _)
            (lintegral_mono fun _ ↦ min_le_right _ _)
      _ = ∫⁻ z, c z ∂π + lam * ((μ univ - π univ) + (ν univ - π univ)) := by
          rw [lintegral_const, hρmass, ← hmass, ← two_mul (μ univ - π univ), ← mul_assoc,
            mul_comm 2 lam, mul_assoc]

private lemma compProd_mono_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ μ₂ : Measure α} [SFinite μ₁] [SFinite μ₂] (h : μ₁ ≤ μ₂)
    (κ : Kernel α β) [IsSFiniteKernel κ] :
    μ₁ ⊗ₘ κ ≤ μ₂ ⊗ₘ κ :=
  Measure.le_iff.2 fun _ hs ↦ by
    rw [Measure.compProd_apply hs, Measure.compProd_apply hs]; exact lintegral_mono' h le_rfl

private lemma ennreal_sub_mass_triangle {m r n r₁ r₂ s : ℝ≥0∞}
    (hm_top : m ≠ ∞) (hr_top : r ≠ ∞) (hn_top : n ≠ ∞)
    (hr₁_m : r₁ ≤ m) (hr₁_r : r₁ ≤ r) (hr₂_r : r₂ ≤ r) (hr₂_n : r₂ ≤ n)
    (hs₁ : s ≤ r₁) (hs₂ : s ≤ r₂) (hadd : r₁ + r₂ ≤ s + r) :
    (m - s) + (n - s) ≤ ((m - r₁) + (r - r₁)) + ((r - r₂) + (n - r₂)) := by
  have hr₁_top : r₁ ≠ ∞ := (lt_of_le_of_lt hr₁_r hr_top.lt_top).ne
  have hr₂_top : r₂ ≠ ∞ := (lt_of_le_of_lt hr₂_r hr_top.lt_top).ne
  have hs_top : s ≠ ∞ := (lt_of_le_of_lt hs₁ hr₁_top.lt_top).ne
  rw [← ENNReal.ofReal_toReal hm_top, ← ENNReal.ofReal_toReal hn_top,
    ← ENNReal.ofReal_toReal hr_top, ← ENNReal.ofReal_toReal hr₁_top,
    ← ENNReal.ofReal_toReal hr₂_top, ← ENNReal.ofReal_toReal hs_top]
  have _ := ENNReal.toReal_mono hm_top (hs₁.trans hr₁_m)
  have _ := ENNReal.toReal_mono hn_top (hs₂.trans hr₂_n)
  have _ := ENNReal.toReal_mono hm_top hr₁_m; have _ := ENNReal.toReal_mono hr_top hr₁_r
  have _ := ENNReal.toReal_mono hr_top hr₂_r; have _ := ENNReal.toReal_mono hn_top hr₂_n
  have hadd' : r₁.toReal + r₂.toReal ≤ s.toReal + r.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hs_top, hr_top⟩) hadd
    rwa [ENNReal.toReal_add hr₁_top hr₂_top, ENNReal.toReal_add hs_top hr_top] at h
  repeat rw [← ENNReal.ofReal_sub _ (by positivity)]
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Metric triangle inequality for unbalanced optimal transport**: on a standard Borel extended
pseudometric space with jointly measurable extended distance, `unbalancedTransportCost` satisfies
the triangle inequality across all finite measures `μ, ρ, ν` of arbitrary finite total masses. -/
theorem unbalancedTransportCost_edist_triangle {X : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (lam : ℝ≥0∞)
    (μ ρ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [IsFiniteMeasure ν] :
    unbalancedTransportCost (fun z : X × X ↦ edist z.1 z.2) lam μ ν ≤
      unbalancedTransportCost (fun z : X × X ↦ edist z.1 z.2) lam μ ρ +
        unbalancedTransportCost (fun z : X × X ↦ edist z.1 z.2) lam ρ ν := by
  rw [unbalancedTransportCost_def (fun z : X × X ↦ edist z.1 z.2) lam μ ρ]
  simp only [ENNReal.iInf_add]
  refine le_iInf₂ fun π₁₂ h₁₂ ↦ ?_
  rw [unbalancedTransportCost_def (fun z : X × X ↦ edist z.1 z.2) lam ρ ν]
  simp only [ENNReal.add_iInf]
  refine le_iInf₂ fun π₂₃ h₂₃ ↦ ?_
  rcases isEmpty_or_nonempty X with hX | hX
  · refine (unbalancedTransportCost_le (isSubCoupling_zero μ ν)).trans ?_
    simp [Measure.eq_zero_of_isEmpty μ, Measure.eq_zero_of_isEmpty ν]
  have : IsFiniteMeasure π₁₂ :=
    ⟨(Measure.fst_univ.symm.trans_le (h₁₂.fst_le univ)).trans_lt (measure_lt_top _ _)⟩
  have : IsFiniteMeasure π₂₃ :=
    ⟨(Measure.fst_univ.symm.trans_le (h₂₃.fst_le univ)).trans_lt (measure_lt_top _ _)⟩
  set ρ₁ := π₁₂.snd; set ρ₂ := π₂₃.fst; set σ := ρ₁ ⊓ ρ₂; set ϖ := π₁₂.map Prod.swap
  have : IsFiniteMeasure ρ₁ := isFiniteMeasure_of_le ρ h₁₂.snd_le
  have : IsFiniteMeasure ρ₂ := isFiniteMeasure_of_le ρ h₂₃.fst_le
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le ρ₁ inf_le_left
  have : IsFiniteMeasure ϖ := Measure.isFiniteMeasure_map π₁₂ Prod.swap
  set π₁₂' := (σ ⊗ₘ ϖ.condKernel).map Prod.swap
  set π₂₃' := σ ⊗ₘ π₂₃.condKernel
  have h12_le : π₁₂' ≤ π₁₂ := by
    have hle : σ ≤ ϖ.fst := (Measure.fst_map_swap (ρ := π₁₂)).symm ▸ inf_le_left
    have hcomp_le := (compProd_mono_left hle ϖ.condKernel).trans_eq
      (Measure.disintegrate ϖ ϖ.condKernel)
    have hswap : ϖ.map Prod.swap = π₁₂ := by
      simp [ϖ, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq]
    exact hswap ▸ Measure.map_mono hcomp_le measurable_swap
  have h23_le : π₂₃' ≤ π₂₃ :=
    (compProd_mono_left (inf_le_right : σ ≤ π₂₃.fst) π₂₃.condKernel).trans_eq
      (Measure.disintegrate π₂₃ π₂₃.condKernel)
  have : IsFiniteMeasure π₂₃' := isFiniteMeasure_of_le π₂₃ h23_le
  have h12_snd : π₁₂'.snd = σ := by rw [Measure.snd_map_swap, Measure.fst_compProd]
  obtain ⟨π₁₃, h13_fst, h13_snd, h13_int⟩ :=
    MeasureTheory.Measure.exists_comp_lintegral_le_of_exists_glue
      (MeasureTheory.Measure.exists_glue_of_standardBorel_right π₁₂' π₂₃'
        (h12_snd.trans (Measure.fst_compProd σ π₂₃.condKernel).symm))
      (c := fun z : X × X ↦ edist z.1 z.2) hd hd (fun x y z ↦ edist_triangle x y z)
  have hsub13 : IsSubCoupling π₁₃ μ ν :=
    ⟨h13_fst.le.trans ((Measure.fst_mono h12_le).trans h₁₂.fst_le),
     h13_snd.le.trans ((Measure.snd_mono h23_le).trans h₂₃.snd_le)⟩
  have h13_univ : π₁₃ univ = σ univ := by
    rw [← Measure.fst_univ, h13_fst, Measure.fst_univ, ← Measure.snd_univ, h12_snd]
  have hint_le : ∫⁻ z, edist z.1 z.2 ∂π₁₃ ≤
      (∫⁻ z, edist z.1 z.2 ∂π₁₂) + ∫⁻ z, edist z.1 z.2 ∂π₂₃ :=
    h13_int.trans (add_le_add (lintegral_mono' h12_le le_rfl) (lintegral_mono' h23_le le_rfl))
  have hσ_add : ρ₁ univ + ρ₂ univ ≤ σ univ + ρ univ := by
    set P := ρ₁ - σ
    set N := ρ₂ - σ
    have hP : σ + P = ρ₁ := by rw [add_comm]; exact Measure.sub_add_cancel_of_le inf_le_left
    have hN : σ + N = ρ₂ := by rw [add_comm]; exact Measure.sub_add_cancel_of_le inf_le_right
    obtain ⟨H, hH, hPH, hNHc⟩ := ProbabilityTheory.mutuallySingular_sub_inf (μ := ρ₁) (ν := ρ₂)
    have hPu : P univ = P Hᶜ := by rw [← measure_add_measure_compl hH (μ := P), hPH, zero_add]
    have hNu : N univ = N H := by rw [← measure_add_measure_compl hH (μ := N), hNHc, add_zero]
    have h1 : σ Hᶜ + P Hᶜ ≤ ρ Hᶜ := by rw [← add_apply, hP]; exact h₁₂.snd_le Hᶜ
    have h2 : σ H + N H ≤ ρ H := by rw [← add_apply, hN]; exact h₂₃.fst_le H
    calc ρ₁ univ + ρ₂ univ
        = (σ univ + P univ) + (σ univ + N univ) := by rw [← hP, ← hN, add_apply, add_apply]
      _ = σ univ + ((σ H + N H) + (σ Hᶜ + P Hᶜ)) := by
          rw [hPu, hNu, ← measure_add_measure_compl hH (μ := σ)]
          abel
      _ ≤ σ univ + (ρ H + ρ Hᶜ) := add_le_add le_rfl (add_le_add h2 h1)
      _ = σ univ + ρ univ := by rw [measure_add_measure_compl hH]
  have hmass_ineq :
      (μ univ - π₁₃ univ) + (ν univ - π₁₃ univ) ≤
        ((μ univ - π₁₂ univ) + (ρ univ - π₁₂ univ)) +
          ((ρ univ - π₂₃ univ) + (ν univ - π₂₃ univ)) := by
    have h12u : π₁₂ univ = ρ₁ univ := Measure.snd_univ.symm
    have h23u : π₂₃ univ = ρ₂ univ := Measure.fst_univ.symm
    rw [h13_univ, h12u, h23u]
    exact ennreal_sub_mass_triangle (measure_ne_top μ univ) (measure_ne_top ρ univ)
      (measure_ne_top ν univ) (by rw [← h12u, ← Measure.fst_univ]; exact h₁₂.fst_le univ)
      (h₁₂.snd_le univ) (h₂₃.fst_le univ)
      (by rw [← h23u, ← Measure.snd_univ]; exact h₂₃.snd_le univ)
      ((inf_le_left : σ ≤ ρ₁) univ) ((inf_le_right : σ ≤ ρ₂) univ) hσ_add
  calc unbalancedTransportCost (fun z : X × X ↦ edist z.1 z.2) lam μ ν
      ≤ ∫⁻ z, edist z.1 z.2 ∂π₁₃ + lam * ((μ univ - π₁₃ univ) + (ν univ - π₁₃ univ)) :=
        unbalancedTransportCost_le hsub13
    _ ≤ ((∫⁻ z, edist z.1 z.2 ∂π₁₂) + ∫⁻ z, edist z.1 z.2 ∂π₂₃) +
          lam * (((μ univ - π₁₂ univ) + (ρ univ - π₁₂ univ)) +
            ((ρ univ - π₂₃ univ) + (ν univ - π₂₃ univ))) :=
        add_le_add hint_le (by gcongr)
    _ = (∫⁻ z, edist z.1 z.2 ∂π₁₂ + lam * ((μ univ - π₁₂ univ) + (ρ univ - π₁₂ univ))) +
          (∫⁻ z, edist z.1 z.2 ∂π₂₃ + lam * ((ρ univ - π₂₃ univ) + (ν univ - π₂₃ univ))) := by
        rw [mul_add]; abel

private noncomputable def lpTruncModulus (lam : ℝ≥0∞) (ε : ℝ) : ℝ :=
  min (ε / 2) ((2 * lam).toReal / 2)

private lemma lpTruncModulus_pos {lam : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_top : lam ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : 0 < lpTruncModulus lam ε :=
  lt_min (half_pos hε)
    (half_pos (ENNReal.toReal_pos (ENNReal.mul_pos two_ne_zero hlam0.ne').ne'
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hlam_top)))

private lemma levyProkhorovDist_lt_of_transportCost_min_edist_lt
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {lam : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_top : lam ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) (P Q : ProbabilityMeasure X)
    (h : TauCeti.transportCost (fun z : X × X ↦ min (edist z.1 z.2) (2 * lam))
      (P : Measure X) (Q : Measure X) <
      ENNReal.ofReal (lpTruncModulus lam ε) * ENNReal.ofReal (lpTruncModulus lam ε)) :
    dist (LevyProkhorov.ofMeasure P) (LevyProkhorov.ofMeasure Q) < ε := by
  have hr_pos := lpTruncModulus_pos hlam0 hlam_top hε
  have h2lam0 : 0 < 2 * lam := ENNReal.mul_pos two_ne_zero hlam0.ne'
  have h2lam_top : 2 * lam ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hlam_top
  have hr_lt : ENNReal.ofReal (lpTruncModulus lam ε) < 2 * lam :=
    (ENNReal.ofReal_lt_iff_lt_toReal hr_pos.le h2lam_top).2 <|
      (min_le_right _ _).trans_lt (half_lt_self (ENNReal.toReal_pos h2lam0.ne' h2lam_top))
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.transportCost_lt_iff.1 h
  let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hLP_le : levyProkhorovEDist (P : Measure X) (Q : Measure X) ≤
      ENNReal.ofReal (lpTruncModulus lam ε) :=
    levyProkhorovEDist_le_of_forall_le _ _ _ fun δ B hδr hδtop hB ↦ by
      set δ' := min δ (2 * lam)
      have hr_lt_δ' : ENNReal.ofReal (lpTruncModulus lam ε) < δ' := lt_min hδr hr_lt
      have hδ'0 : δ' ≠ 0 := (pos_of_gt ((ENNReal.ofReal_pos.2 hr_pos).trans hr_lt_δ')).ne'
      have hδ'top : δ' ≠ ∞ := ((min_le_left _ _).trans_lt hδtop).ne
      have hsub : {z : X × X | δ ≤ edist z.1 z.2} ⊆
          {z : X × X | δ' ≤ min (edist z.1 z.2) (2 * lam)} :=
        fun _ (hz : δ ≤ edist _ _) ↦ min_le_min hz le_rfl
      have hbad : π {z : X × X | δ ≤ edist z.1 z.2} ≤ δ :=
        ((measure_mono hsub).trans
          (meas_ge_le_lintegral_div (measurable_edist.min measurable_const).aemeasurable
            hδ'0 hδ'top)).trans <|
          ((ENNReal.div_lt_iff (Or.inl hδ'0) (Or.inl hδ'top)).2
            (hπ_lt.trans (ENNReal.mul_lt_mul hr_lt_δ' hr_lt_δ'))).le.trans (min_le_left _ _)
      refine (hπ.measure_le_of_measure_setOf_le hbad hB).trans
        (add_le_add_left (measure_mono ?_) _)
      rintro y ⟨x, hx, hxy⟩
      rw [Metric.mem_thickening_iff_exists_edist_lt]
      exact ⟨x, hx, by rwa [edist_comm, ENNReal.ofReal_toReal hδtop.ne]⟩
  rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hLP_le).trans_eq
    (ENNReal.toReal_ofReal hr_pos.le)).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

/-- **Metrization of weak convergence** on `ProbabilityMeasure X` for `0 < lam < ∞`. -/
theorem tendsto_probabilityMeasure_iff_tendsto_unbalancedTransportCost_edist
    {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {lam : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_top : lam ≠ ∞)
    {ι : Type*} {L : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto μs L (𝓝 μ) ↔
      Tendsto (fun i ↦ unbalancedTransportCost (fun z : X × X ↦ edist z.1 z.2) lam
        (μs i : Measure X) (μ : Measure X)) L (𝓝 0) := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have heq (i : ι) :
      unbalancedTransportCost (fun z : X × X ↦ edist z.1 z.2) lam
        (μs i : Measure X) (μ : Measure X) =
      TauCeti.transportCost (fun z : X × X ↦ min (edist z.1 z.2) (2 * lam))
        (μs i : Measure X) (μ : Measure X) :=
    unbalancedTransportCost_eq_transportCost_min measurable_edist lam
      (by simp : (μs i : Measure X) univ = (μ : Measure X) univ)
  simp_rw [heq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine TauCeti.tendsto_transportCost_of_tendsto_probabilityMeasure
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hlam_top)
      (fun _ ↦ min_le_right _ _) (fun ε hε ↦ ⟨ε, hε, fun _ _ hxy ↦ ?_⟩) h
    exact (min_le_left _ _).trans hxy.le
  · suffices hLP : Tendsto (fun i ↦ LevyProkhorov.ofMeasure (μs i)) L
        (𝓝 (LevyProkhorov.ofMeasure μ)) by
      exact (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto _).comp hLP
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hr := ENNReal.ofReal_pos.2 (lpTruncModulus_pos hlam0 hlam_top hε)
    filter_upwards [h.eventually (gt_mem_nhds (ENNReal.mul_pos hr.ne' hr.ne'))] with i hi using
      levyProkhorovDist_lt_of_transportCost_min_edist_lt hlam0 hlam_top hε (μs i) μ hi

private lemma transportCost_smul_measure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) {m : ℝ≥0∞} (hm0 : m ≠ 0)
    (hm_top : m ≠ ∞) :
    TauCeti.transportCost c (m • μ) (m • ν) = m * TauCeti.transportCost c μ ν := by
  refine le_antisymm ?_ (TauCeti.le_transportCost fun π hπ ↦ ?_)
  · conv_rhs => rw [TauCeti.transportCost_def]
    rw [ENNReal.mul_iInf_of_ne hm0 hm_top]
    refine le_iInf fun π ↦ ?_
    by_cases hπ : TauCeti.IsCoupling π μ ν
    · rw [iInf_pos hπ]
      exact (TauCeti.transportCost_le_lintegral (hπ.smul m) c).trans_eq
        (by rw [lintegral_smul_measure, smul_eq_mul])
    · rw [iInf_neg hπ, ENNReal.mul_top hm0]; exact le_top
  · have hπ' : TauCeti.IsCoupling (m⁻¹ • π) μ ν := by
      have h := hπ.smul m⁻¹
      rwa [smul_smul, smul_smul, ENNReal.inv_mul_cancel hm0 hm_top, one_smul, one_smul] at h
    calc m * TauCeti.transportCost c μ ν
        ≤ m * ∫⁻ z, c z ∂(m⁻¹ • π) := by gcongr; exact TauCeti.transportCost_le_lintegral hπ' c
      _ = ∫⁻ z, c z ∂π := by
          rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel hm0 hm_top, one_mul]

/-- **Polish separation**: for `0 < lam ≤ ∞` and finite Borel measures `μ, ν` on a Polish metric
space, `unbalancedTransportCost edist lam μ ν = 0 ↔ μ = ν`. -/
theorem unbalancedTransportCost_edist_eq_zero_iff {X : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {lam : ℝ≥0∞} (hlam0 : 0 < lam) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    unbalancedTransportCost (fun z : X × X ↦ edist z.1 z.2) lam μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact unbalancedTransportCost_self_eq_zero edist_self _ _⟩
  have hmax0 : max (μ univ - ν univ) (ν univ - μ univ) = 0 :=
    (mul_eq_zero.1 (nonpos_iff_eq_zero.1
      ((mul_max_sub_le_unbalancedTransportCost _ lam μ ν).trans_eq h))).resolve_left hlam0.ne'
  have hmass : μ univ = ν univ :=
    le_antisymm (tsub_eq_zero_iff_le.1 (nonpos_iff_eq_zero.1 ((le_max_left _ _).trans_eq hmax0)))
      (tsub_eq_zero_iff_le.1 (nonpos_iff_eq_zero.1 ((le_max_right _ _).trans_eq hmax0)))
  have hmin : TauCeti.transportCost (fun z : X × X ↦ min (edist z.1 z.2) (2 * lam)) μ ν = 0 := by
    rwa [← unbalancedTransportCost_eq_transportCost_min measurable_edist lam hmass]
  by_cases hlam_top : lam = ∞
  · subst hlam_top
    have htop : (fun z : X × X ↦ min (edist z.1 z.2) (2 * ∞)) = fun z ↦ edist z.1 z.2 := by
      ext z; simp
    rw [htop, ← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist] at hmin
    exact TauCeti.eq_of_wassersteinEDist_eq_zero one_ne_zero μ ν hmin
  · by_cases hμ0 : μ = 0
    · exact hμ0.trans (Measure.measure_univ_eq_zero.1 (by simpa [hμ0] using hmass.symm)).symm
    · have hν0 : ν ≠ 0 := fun h0 ↦ hμ0 (Measure.measure_univ_eq_zero.1 (by simpa [h0] using hmass))
      have hm0 : μ univ ≠ 0 := Measure.measure_univ_ne_zero.2 hμ0
      have hm_top : μ univ ≠ ∞ := measure_ne_top μ univ
      let _ : NeZero μ := ⟨hμ0⟩; let _ : NeZero ν := ⟨hν0⟩
      set μbar : Measure X := (μ univ)⁻¹ • μ; set νbar : Measure X := (ν univ)⁻¹ • ν
      let _ : IsProbabilityMeasure μbar := inferInstance
      let _ : IsProbabilityMeasure νbar := inferInstance
      have hμeq : μ univ • μbar = μ := by
        change μ univ • ((μ univ)⁻¹ • μ) = μ
        rw [smul_smul, ENNReal.mul_inv_cancel hm0 hm_top, one_smul]
      have hνeq : μ univ • νbar = ν := by
        change μ univ • ((ν univ)⁻¹ • ν) = ν
        rw [← hmass, smul_smul, ENNReal.mul_inv_cancel hm0 hm_top, one_smul]
      have hmin_bar :
          TauCeti.transportCost (fun z : X × X ↦ min (edist z.1 z.2) (2 * lam)) μbar νbar = 0 := by
        rw [← hμeq, ← hνeq, transportCost_smul_measure _ _ _ hm0 hm_top] at hmin
        exact (mul_eq_zero.1 hmin).resolve_left hm0
      let P : ProbabilityMeasure X := ⟨μbar, inferInstance⟩
      let Q : ProbabilityMeasure X := ⟨νbar, inferInstance⟩
      have hLP0 : dist (LevyProkhorov.ofMeasure P) (LevyProkhorov.ofMeasure Q) = 0 :=
        le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ (zero_add ε).symm ▸ by
          have hr := ENNReal.ofReal_pos.2 (lpTruncModulus_pos hlam0 hlam_top hε)
          exact (levyProkhorovDist_lt_of_transportCost_min_edist_lt hlam0 hlam_top hε P Q
            (hmin_bar.trans_lt (ENNReal.mul_pos hr.ne' hr.ne'))).le) dist_nonneg
      have hPQ : P = Q := congrArg LevyProkhorov.toMeasure (eq_of_dist_eq_zero hLP0)
      have hbar_eq : μbar = νbar := congrArg ProbabilityMeasure.toMeasure hPQ
      rw [← hμeq, ← hνeq, hbar_eq]

/-- Explicit unequal-mass separation witness on `ℝ` (`T_d = ∞` while `U_{d, 1} = 1`). -/
theorem exists_unequal_mass_transportCost_top_unbalancedTransportCost_one_real :
    TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2)
        (Measure.dirac (0 : ℝ)) ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) = ∞ ∧
      unbalancedTransportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1
        (Measure.dirac (0 : ℝ)) ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) = 1 := by
  set μ : Measure ℝ := Measure.dirac (0 : ℝ)
  set ν : Measure ℝ := (2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)
  have hμu : μ univ = 1 := by simp [μ]
  have hνu : ν univ = 2 := by simp [ν]
  have : IsFiniteMeasure ν := ⟨hνu ▸ ENNReal.ofNat_lt_top⟩
  refine ⟨TauCeti.transportCost_eq_top_of_measure_univ_ne (by rw [hμu, hνu]; norm_num) _,
    le_antisymm ?_ ?_⟩
  · have hle := unbalancedTransportCost_le_mul_etvDist (X := ℝ)
      (c := fun z ↦ edist z.1 z.2) edist_self 1 μ ν
    rw [one_mul] at hle
    have hμ_le_ν : μ ≤ ν := Measure.le_iff.2 fun s _ ↦ by
      simpa only [μ, ν, smul_apply, smul_eq_mul, one_mul] using
        mul_le_mul_left (one_le_two : (1 : ℝ≥0∞) ≤ 2) (Measure.dirac (0 : ℝ) s)
    have hinf : (μ ⊓ ν) univ = 1 := by rw [inf_eq_left.2 hμ_le_ν, hμu]
    have hid := ProbabilityTheory.two_mul_inf_univ_add_etvDist (μ := μ) (ν := ν)
    rw [hμu, hνu, hinf, mul_one, show (1 : ℝ≥0∞) + 2 = 2 + 1 by norm_num] at hid
    exact hle.trans_eq ((ENNReal.add_right_inj ENNReal.ofNat_ne_top).1 hid)
  · have hlow := mul_max_sub_le_unbalancedTransportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1 μ ν
    rwa [one_mul, hμu, hνu, tsub_eq_zero_of_le (one_le_two : (1 : ℝ≥0∞) ≤ 2),
      show (2 : ℝ≥0∞) = 1 + 1 by norm_num, ENNReal.add_sub_cancel_right ENNReal.one_ne_top,
      max_eq_right (by positivity)] at hlow

end TruncationAndMetric

end MeasureTheory
