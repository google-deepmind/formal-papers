module

public import PaperLib.Dynamics.LatticeDensity.IntervalBanachDensity
public import PaperLib.Meta.Megatheorem
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Sets.Opens

import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Følner-Progressive Cube Measures and Dynamical Return Sets

Discrete Følner sequences on `ℕ_{≥ 1}`, generic points along Følner sequences, and
Følner-progressive Borel probability measures on `Y^{k+1}` following Kra, Moreira, Richter, and
Robertson (2026, *Invent. Math.* 243, 1–31). Under standard Lean axioms, this module deduces
open-box progressivity from continuous observable progressivity on compact metric Borel spaces,
constructs an explicit nontrivial progressive system on `ZMod 2` representing the positive even
integers, and refutes progressive open-return systems for the empty set. It then states the
Kra–Moreira–Richter–Robertson progressive cube measure theorem as a canonical `megatheorem` with
its open-box `@[megatheorem_corollary]`.

## Main declarations

- `PaperLib.MeasureTheory.IsNatFolnerSeq`, `PaperLib.MeasureTheory.isNatFolnerSeq_Icc`,
  `PaperLib.MeasureTheory.IsNatFolnerSeq.tendsto_card_atTop`: Følner sequences in `ℕ_{≥ 1}`,
  initial intervals, and cardinality divergence.
- `PaperLib.MeasureTheory.IsNatFolnerGeneric`, `PaperLib.MeasureTheory.IsFolnerProgressiveMeasure`:
  Følner generic points and Følner-progressive Borel probability measures on `Fin (k + 1) → Y`.
- `PaperLib.MeasureTheory.IsFolnerProgressiveMeasure.liminf_open_box_pos`,
  `PaperLib.MeasureTheory.exists_folnerProgressiveMeasure_even_zmod_two`,
  `PaperLib.MeasureTheory.not_exists_folnerProgressiveMeasure_empty`: open-box deduction, explicit
  `ZMod 2` base case, and empty-set sharpness proved under standard Lean axioms.
- `PaperLib.MeasureTheory.kmrr_exists_folner_progressive_system`,
  `PaperLib.MeasureTheory.exists_folner_progressive_open_box_system`:
  Kra–Moreira–Richter–Robertson (2026) `megatheorem` and open-box `@[megatheorem_corollary]`.

## References

* Shisheng Li, Yong Su, *Solutions to several problems on infinite sumset configurations*,
  arXiv:2610.39637 (2026) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2610.39637): https://github.com/daizisheng/kmrr25.
-/

public section

open _root_.MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

section NatFolnerSeq

/-- A sequence `Φ : ℕ → Finset ℕ` is a Følner sequence in `ℕ_{≥ 1}` if every window `Φ N` is
nonempty, consists of positive integers, and satisfies `|((Φ N + 1) ∩ Φ N)| / |Φ N| → 1`. -/
@[expose]
def IsNatFolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧ (∀ N : ℕ, ∀ n ∈ Φ N, 1 ≤ n) ∧
    Filter.Tendsto (fun N : ℕ ↦ (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 1)

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsNatFolnerSeq`. -/
theorem isNatFolnerSeq_def (Φ : ℕ → Finset ℕ) :
    IsNatFolnerSeq Φ = ((∀ N : ℕ, (Φ N).Nonempty) ∧ (∀ N : ℕ, ∀ n ∈ Φ N, 1 ≤ n) ∧
      Filter.Tendsto (fun N : ℕ ↦ (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ))
        Filter.atTop (nhds 1)) := rfl

/-- Characterization of `PaperLib.MeasureTheory.IsNatFolnerSeq`. -/
@[grind =]
theorem isNatFolnerSeq_iff (Φ : ℕ → Finset ℕ) :
    IsNatFolnerSeq Φ ↔ (∀ N : ℕ, (Φ N).Nonempty) ∧ (∀ N : ℕ, ∀ n ∈ Φ N, 1 ≤ n) ∧
      Filter.Tendsto (fun N : ℕ ↦ (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ))
        Filter.atTop (nhds 1) := Iff.rfl

/-- Every window `Φ N` of a `ℕ_{≥ 1}` Følner sequence is nonempty. -/
theorem IsNatFolnerSeq.nonempty {Φ : ℕ → Finset ℕ} (hΦ : IsNatFolnerSeq Φ) (N : ℕ) :
    (Φ N).Nonempty := hΦ.1 N

/-- Every element of `Φ N` in a `ℕ_{≥ 1}` Følner sequence is at least `1`. -/
theorem IsNatFolnerSeq.one_le {Φ : ℕ → Finset ℕ} (hΦ : IsNatFolnerSeq Φ) {N n : ℕ}
    (hn : n ∈ Φ N) : 1 ≤ n := hΦ.2.1 N n hn

/-- Unit-shift asymptotic invariance ratio for a `ℕ_{≥ 1}` Følner sequence. -/
theorem IsNatFolnerSeq.tendsto_inter_div {Φ : ℕ → Finset ℕ} (hΦ : IsNatFolnerSeq Φ) :
    Filter.Tendsto (fun N : ℕ ↦ (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 1) := hΦ.2.2

/-- Precomposing a `ℕ_{≥ 1}` Følner sequence with `ψ : ℕ → ℕ` tending to `∞` yields a `ℕ_{≥ 1}`
Følner sequence. -/
theorem IsNatFolnerSeq.comp_tendsto {Φ : ℕ → Finset ℕ} (hΦ : IsNatFolnerSeq Φ) {ψ : ℕ → ℕ}
    (hψ : Filter.Tendsto ψ Filter.atTop Filter.atTop) : IsNatFolnerSeq (fun N ↦ Φ (ψ N)) :=
  ⟨fun N ↦ hΦ.nonempty (ψ N), fun _ _ hn ↦ hΦ.one_le hn, hΦ.tendsto_inter_div.comp hψ⟩

/-- The expanding positive integer intervals `N ↦ Finset.Icc 1 (N + 1)` form a Følner sequence in
`ℕ_{≥ 1}`. -/
theorem isNatFolnerSeq_Icc : IsNatFolnerSeq (fun N ↦ Finset.Icc 1 (N + 1)) := by
  refine ⟨fun N ↦ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩,
    fun _ _ hn ↦ (Finset.mem_Icc.mp hn).1, ?_⟩
  have hinter : ∀ N : ℕ,
      (Finset.Icc 1 (N + 1)).image (· + 1) ∩ Finset.Icc 1 (N + 1) = Finset.Icc 2 (N + 1) := by
    intro N; ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_Icc]
    exact ⟨by rintro ⟨⟨y, ⟨_, _⟩, rfl⟩, _, _⟩; omega,
      fun ⟨hx1, hx2⟩ ↦ ⟨⟨x - 1, ⟨by omega, by omega⟩, by omega⟩, by omega, hx2⟩⟩
  have hratio : (fun N : ℕ ↦
      (((Finset.Icc 1 (N + 1)).image (· + 1) ∩ Finset.Icc 1 (N + 1)).card : ℝ) /
        ((Finset.Icc 1 (N + 1)).card : ℝ)) = fun N : ℕ ↦ 1 - 1 / ((N : ℝ) + 1) := by
    ext N
    rw [hinter N, Nat.card_Icc, Nat.card_Icc, show N + 1 + 1 - 2 = N by omega,
      show N + 1 + 1 - 1 = N + 1 by omega, Nat.cast_add, Nat.cast_one]
    have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  rw [hratio]
  simpa only [sub_zero] using
    tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The window cardinalities `(Φ N).card` of any `ℕ_{≥ 1}` Følner sequence tend to `∞`. -/
theorem IsNatFolnerSeq.tendsto_card_atTop {Φ : ℕ → Finset ℕ} (hΦ : IsNatFolnerSeq Φ) :
    Filter.Tendsto (fun N : ℕ ↦ (Φ N).card) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro B
  have heps : (0 : ℝ) < 1 / ((B : ℝ) + 1) := by positivity
  refine (hΦ.tendsto_inter_div.eventually
    (Ioi_mem_nhds (by linarith : 1 - 1 / ((B : ℝ) + 1) < 1))).mono fun N hN ↦ ?_
  let m : ℕ := (Φ N).min' (hΦ.nonempty N)
  have hm_not : m ∉ (Φ N).image (· + 1) ∩ Φ N := by
    simp only [Finset.mem_inter, Finset.mem_image, not_and]
    rintro ⟨k, hk, hkm⟩ _; have := Finset.min'_le (Φ N) k hk; omega
  have hlt_card : ((Φ N).image (· + 1) ∩ Φ N).card + 1 ≤ (Φ N).card :=
    Nat.succ_le_of_lt (Finset.card_lt_card (ssubset_of_subset_not_subset Finset.inter_subset_right
      fun hsub ↦ hm_not (hsub (Finset.min'_mem (Φ N) (hΦ.nonempty N)))))
  have hcard_pos : (0 : ℝ) < ((Φ N).card : ℝ) := Nat.cast_pos.mpr (hΦ.nonempty N).card_pos
  have hdiv_le : (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ) ≤
      1 - 1 / ((Φ N).card : ℝ) := by
    rw [one_sub_div hcard_pos.ne']
    refine div_le_div_of_nonneg_right ?_ hcard_pos.le
    have hcast : (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) + 1 ≤ ((Φ N).card : ℝ) := by
      exact_mod_cast hlt_card
    linarith
  have hB_lt : (B : ℝ) + 1 < ((Φ N).card : ℝ) :=
    (one_div_lt_one_div hcard_pos (by positivity)).mp (by linarith)
  have hB_nat : B + 1 < (Φ N).card := by exact_mod_cast hB_lt
  omega

end NatFolnerSeq

section Definitions

/-- A point `a : Y` is generic for `μ` along `Φ` under `T` if the empirical Følner averages of
every continuous observable `f : C(Y, ℝ)` along the orbit of `a` converge to `∫ y, f y ∂μ`. -/
@[expose]
def IsNatFolnerGeneric {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (T : Y → Y) (μ : Measure Y) (Φ : ℕ → Finset ℕ) (a : Y) : Prop :=
  ∀ f : C(Y, ℝ), Filter.Tendsto (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, f (T^[n] a))
    Filter.atTop (nhds (∫ y, f y ∂μ))

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsNatFolnerGeneric`. -/
theorem isNatFolnerGeneric_def {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (T : Y → Y) (μ : Measure Y) (Φ : ℕ → Finset ℕ) (a : Y) :
    IsNatFolnerGeneric T μ Φ a =
      (∀ f : C(Y, ℝ), Filter.Tendsto (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, f (T^[n] a))
        Filter.atTop (nhds (∫ y, f y ∂μ))) := rfl

/-- Characterization of `PaperLib.MeasureTheory.IsNatFolnerGeneric`. -/
@[grind =]
theorem isNatFolnerGeneric_iff {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (T : Y → Y) (μ : Measure Y) (Φ : ℕ → Finset ℕ) (a : Y) :
    IsNatFolnerGeneric T μ Φ a ↔
      ∀ f : C(Y, ℝ), Filter.Tendsto (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, f (T^[n] a))
        Filter.atTop (nhds (∫ y, f y ∂μ)) := Iff.rfl

/-- A Borel probability measure `σ` on `Fin (k + 1) → Y` is *Følner-progressive* at basepoint
`a : Y` along `Φ` under `T` (Kra, Moreira, Richter, and Robertson 2026, *Invent. Math.* 243,
1–31, Definition 4.5 and Theorems 6.1–6.2) if its initial coordinate is concentrated at `a` and,
for every nonnegative `G : C(Fin k → Y, ℝ)` with positive `σ`-integral on the last `k`
coordinates, the Følner lower correlation average between `(x_1, ..., x_k)` and
`(T^n x_0, ..., T^n x_{k-1})` is strictly positive. -/
@[expose]
def IsFolnerProgressiveMeasure {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {k : ℕ} (T : Y → Y) (Φ : ℕ → Finset ℕ) (a : Y) (σ : Measure (Fin (k + 1) → Y)) : Prop :=
  IsProbabilityMeasure σ ∧ σ {x : Fin (k + 1) → Y | x 0 = a} = 1 ∧
    ∀ G : C(Fin k → Y, ℝ), (∀ z, 0 ≤ G z) → 0 < ∫ x, G (fun j : Fin k ↦ x j.succ) ∂σ →
      0 < Filter.liminf (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
        ∫ x, G (fun j : Fin k ↦ x j.succ) * G (fun j : Fin k ↦ T^[n] (x j.castSucc)) ∂σ)
        Filter.atTop

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsFolnerProgressiveMeasure`. -/
theorem isFolnerProgressiveMeasure_def {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {k : ℕ} (T : Y → Y) (Φ : ℕ → Finset ℕ) (a : Y) (σ : Measure (Fin (k + 1) → Y)) :
    IsFolnerProgressiveMeasure T Φ a σ =
      (IsProbabilityMeasure σ ∧ σ {x : Fin (k + 1) → Y | x 0 = a} = 1 ∧
        ∀ G : C(Fin k → Y, ℝ), (∀ z, 0 ≤ G z) → 0 < ∫ x, G (fun j : Fin k ↦ x j.succ) ∂σ →
          0 < Filter.liminf (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
            ∫ x, G (fun j : Fin k ↦ x j.succ) * G (fun j : Fin k ↦ T^[n] (x j.castSucc)) ∂σ)
            Filter.atTop) := rfl

/-- Characterization of `PaperLib.MeasureTheory.IsFolnerProgressiveMeasure`. -/
@[grind =]
theorem isFolnerProgressiveMeasure_iff {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {k : ℕ} (T : Y → Y) (Φ : ℕ → Finset ℕ) (a : Y) (σ : Measure (Fin (k + 1) → Y)) :
    IsFolnerProgressiveMeasure T Φ a σ ↔
      IsProbabilityMeasure σ ∧ σ {x : Fin (k + 1) → Y | x 0 = a} = 1 ∧
        ∀ G : C(Fin k → Y, ℝ), (∀ z, 0 ≤ G z) → 0 < ∫ x, G (fun j : Fin k ↦ x j.succ) ∂σ →
          0 < Filter.liminf (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
            ∫ x, G (fun j : Fin k ↦ x j.succ) * G (fun j : Fin k ↦ T^[n] (x j.castSucc)) ∂σ)
            Filter.atTop := Iff.rfl

/-- A Følner-progressive measure is a probability measure. -/
theorem IsFolnerProgressiveMeasure.isProbabilityMeasure {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] {k : ℕ} {T : Y → Y} {Φ : ℕ → Finset ℕ} {a : Y}
    {σ : Measure (Fin (k + 1) → Y)} (hσ : IsFolnerProgressiveMeasure T Φ a σ) :
    IsProbabilityMeasure σ := hσ.1

/-- A Følner-progressive measure at `a` gives full measure `1` to `{x | x 0 = a}`. -/
theorem IsFolnerProgressiveMeasure.first_coord_eq {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] {k : ℕ} {T : Y → Y} {Φ : ℕ → Finset ℕ} {a : Y}
    {σ : Measure (Fin (k + 1) → Y)} (hσ : IsFolnerProgressiveMeasure T Φ a σ) :
    σ {x : Fin (k + 1) → Y | x 0 = a} = 1 := hσ.2.1

/-- Positivity of the Følner lower correlation average for any nonnegative continuous observable
with positive tail integral. -/
theorem IsFolnerProgressiveMeasure.liminf_pos {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] {k : ℕ} {T : Y → Y} {Φ : ℕ → Finset ℕ} {a : Y}
    {σ : Measure (Fin (k + 1) → Y)} (hσ : IsFolnerProgressiveMeasure T Φ a σ)
    (G : C(Fin k → Y, ℝ)) (hG_nn : ∀ z, 0 ≤ G z)
    (hG_pos : 0 < ∫ x, G (fun j : Fin k ↦ x j.succ) ∂σ) :
    0 < Filter.liminf (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
      ∫ x, G (fun j : Fin k ↦ x j.succ) * G (fun j : Fin k ↦ T^[n] (x j.castSucc)) ∂σ)
      Filter.atTop := hσ.2.2 G hG_nn hG_pos

end Definitions

section OpenBoxProgressivity

private lemma liminf_open_box_pos_of_observable
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {k : ℕ} {T : Y → Y} (hT : Continuous T) {Φ : ℕ → Finset ℕ} (hΦ : IsNatFolnerSeq Φ)
    {a : Y} {σ : Measure (Fin (k + 1) → Y)} (hσ : IsFolnerProgressiveMeasure T Φ a σ)
    {U : Fin k → Set Y} (hU : ∀ j : Fin k, IsOpen (U j))
    (G : C(Fin k → Y, ℝ)) (hG_nn : ∀ z, 0 ≤ G z)
    (hG_le : ∀ z : Fin k → Y, G z ≤ ({z : Fin k → Y | ∀ j : Fin k, z j ∈ U j}).indicator 1 z)
    (hG_pos : 0 < ∫ x, G (fun j : Fin k ↦ x j.succ) ∂σ) :
    0 < Filter.liminf (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
      σ.real {x : Fin (k + 1) → Y |
        (∀ j : Fin k, x j.succ ∈ U j) ∧ ∀ j : Fin k, T^[n] (x j.castSucc) ∈ U j})
      Filter.atTop := by
  have hprob : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  let V : Set (Fin k → Y) := {z : Fin k → Y | ∀ j : Fin k, z j ∈ U j}
  let π₁ : (Fin (k + 1) → Y) → (Fin k → Y) := fun x j ↦ x j.succ
  let π₀ : ℕ → (Fin (k + 1) → Y) → (Fin k → Y) := fun n x j ↦ T^[n] (x j.castSucc)
  let O : ℕ → Set (Fin (k + 1) → Y) := fun n ↦
    {x : Fin (k + 1) → Y | (∀ j : Fin k, x j.succ ∈ U j) ∧ ∀ j : Fin k, T^[n] (x j.castSucc) ∈ U j}
  have hG_one : ∀ z : Fin k → Y, G z ≤ 1 := fun z ↦
    (hG_le z).trans (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) z)
  have hint_le : ∀ n : ℕ, ∫ x, G (π₁ x) * G (π₀ n x) ∂σ ≤ σ.real (O n) := fun n ↦ by
    have hO_open : IsOpen (O n) := by
      have h1 : IsOpen {x : Fin (k + 1) → Y | ∀ j : Fin k, x j.succ ∈ U j} := by
        rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun j ↦ (hU j).preimage (continuous_apply j.succ)
      have h2 : IsOpen {x : Fin (k + 1) → Y | ∀ j : Fin k, T^[n] (x j.castSucc) ∈ U j} := by
        rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun j ↦
          (hU j).preimage ((hT.iterate n).comp (continuous_apply j.castSucc))
      exact h1.inter h2
    have hprod_le_one : ∀ x : Fin (k + 1) → Y, G (π₁ x) * G (π₀ n x) ≤ 1 := fun x ↦
      (mul_le_mul_of_nonneg_left (hG_one _) (hG_nn _)).trans (by linarith [hG_one (π₁ x)])
    have hcont_prod : Continuous (fun x : Fin (k + 1) → Y ↦ G (π₁ x) * G (π₀ n x)) :=
      (G.continuous.comp (continuous_pi fun j ↦ continuous_apply j.succ)).mul
        (G.continuous.comp
          (continuous_pi fun j ↦ (hT.iterate n).comp (continuous_apply j.castSucc)))
    have hint_lhs : Integrable (fun x : Fin (k + 1) → Y ↦ G (π₁ x) * G (π₀ n x)) σ :=
      Integrable.of_bound hcont_prod.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hG_nn _) (hG_nn _))]; exact hprod_le_one x)
    have hint_rhs : Integrable ((O n).indicator (fun _ : Fin (k + 1) → Y ↦ (1 : ℝ))) σ :=
      (integrable_indicator_iff hO_open.measurableSet).mpr (integrable_const 1).integrableOn
    have hpt : ∀ x, G (π₁ x) * G (π₀ n x) ≤
        (O n).indicator (fun _ : Fin (k + 1) → Y ↦ (1 : ℝ)) x := fun x ↦ by
      by_cases hx : x ∈ O n
      · rw [Set.indicator_of_mem hx]; exact hprod_le_one x
      · rw [Set.indicator_of_notMem hx]
        have hnot : π₁ x ∉ V ∨ π₀ n x ∉ V := by by_contra hb; push Not at hb; exact hx hb
        rcases hnot with h1 | h2
        · simp [le_antisymm ((hG_le _).trans (by rw [Set.indicator_of_notMem h1])) (hG_nn _)]
        · simp [le_antisymm ((hG_le _).trans (by rw [Set.indicator_of_notMem h2])) (hG_nn _)]
    exact (integral_mono hint_lhs hint_rhs hpt).trans_eq
      (by rw [integral_indicator hO_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one])
  refine (hσ.liminf_pos G hG_nn hG_pos).trans_le (Filter.liminf_le_liminf ?_ ?_ ?_)
  · exact Filter.Eventually.of_forall fun N ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hint_le n) (by positivity)
  · exact Filter.isBoundedUnder_of ⟨0, fun N ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ mul_nonneg (hG_nn _) (hG_nn _))⟩
  · refine (Filter.isBoundedUnder_of ⟨1, fun N ↦ ?_⟩).isCoboundedUnder_ge
    have hpos_card : (0 : ℝ) < ((Φ N).card : ℝ) := Nat.cast_pos.mpr (hΦ.nonempty N).card_pos
    have hsum_le : ∑ n ∈ Φ N, σ.real (O n) ≤ ((Φ N).card : ℝ) :=
      (Finset.sum_le_sum fun _ _ ↦
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)).trans (by simp)
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (inv_mul_cancel₀ hpos_card.ne')

/-- **Open-box progressivity of Følner-progressive measures**: on a compact metric Borel space
`Y`, every Følner-progressive Borel probability measure `σ` satisfies open-box correlation
progressivity for any family of open subsets `U : Fin k → Set Y` with
`0 < σ {x | ∀ j, x j.succ ∈ U j}`. -/
theorem IsFolnerProgressiveMeasure.liminf_open_box_pos
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {k : ℕ} {T : Y → Y} (hT : Continuous T) {Φ : ℕ → Finset ℕ} (hΦ : IsNatFolnerSeq Φ)
    {a : Y} {σ : Measure (Fin (k + 1) → Y)} (hσ : IsFolnerProgressiveMeasure T Φ a σ)
    {U : Fin k → Set Y} (hU : ∀ j : Fin k, IsOpen (U j))
    (hU_pos : 0 < σ {x : Fin (k + 1) → Y | ∀ j : Fin k, x j.succ ∈ U j}) :
    0 < Filter.liminf (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
      σ.real {x : Fin (k + 1) → Y |
        (∀ j : Fin k, x j.succ ∈ U j) ∧ ∀ j : Fin k, T^[n] (x j.castSucc) ∈ U j})
      Filter.atTop := by
  have hprob : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  let V : Set (Fin k → Y) := {z : Fin k → Y | ∀ j : Fin k, z j ∈ U j}
  have hV_open : IsOpen V := by
    change IsOpen {z : Fin k → Y | ∀ j : Fin k, z j ∈ U j}; rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦ (hU j).preimage (continuous_apply j)
  rcases Set.eq_empty_or_nonempty Vᶜ with hVc_empty | hVc
  · refine liminf_open_box_pos_of_observable hT hΦ hσ hU (ContinuousMap.const _ 1)
      (fun _ ↦ zero_le_one) (fun z ↦ ?_) (by simp)
    change (1 : ℝ) ≤ V.indicator 1 z
    rw [Set.compl_empty_iff.mp hVc_empty, Set.indicator_univ, Pi.one_apply]
  · let Gm : ℕ → C(Fin k → Y, ℝ) := fun m ↦
      ⟨fun z ↦ min 1 ((m : ℝ) * Metric.infDist z Vᶜ),
        continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Vᶜ))⟩
    have hGm_nn : ∀ m z, 0 ≤ Gm m z := fun m _ ↦
      le_min zero_le_one (mul_nonneg (Nat.cast_nonneg m) Metric.infDist_nonneg)
    have hGm_le : ∀ m z, Gm m z ≤ V.indicator 1 z := fun m z ↦ by
      by_cases hz : z ∈ V
      · rw [Set.indicator_of_mem hz, Pi.one_apply]; exact min_le_left _ _
      · have hzc : z ∈ Vᶜ := hz
        rw [Set.indicator_of_notMem hz]; simp [Gm, Metric.infDist_zero_of_mem hzc]
    let succSet : Set (Fin (k + 1) → Y) := {x : Fin (k + 1) → Y | ∀ j : Fin k, x j.succ ∈ U j}
    have hsucc_open : IsOpen succSet :=
      hV_open.preimage (continuous_pi fun j ↦ continuous_apply j.succ)
    have hpt_lim : ∀ x : Fin (k + 1) → Y,
        Filter.Tendsto (fun m : ℕ ↦ Gm m (fun j : Fin k ↦ x j.succ)) Filter.atTop
          (nhds (succSet.indicator (fun _ : Fin (k + 1) → Y ↦ (1 : ℝ)) x)) := fun x ↦ by
      by_cases hx : x ∈ succSet
      · rw [Set.indicator_of_mem hx]
        have hd_pos : 0 < Metric.infDist (fun j : Fin k ↦ x j.succ) Vᶜ :=
          (hV_open.isClosed_compl.notMem_iff_infDist_pos hVc).mp (fun hc ↦ hc hx)
        obtain ⟨M, hM⟩ := exists_nat_gt (Metric.infDist (fun j : Fin k ↦ x j.succ) Vᶜ)⁻¹
        refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop M).mono fun m hm ↦ ?_)
        exact (min_eq_left ((inv_le_iff_one_le_mul₀ hd_pos).mp
          (hM.le.trans (Nat.cast_le.mpr hm)))).symm
      · rw [Set.indicator_of_notMem hx]
        have hxc : (fun j : Fin k ↦ x j.succ) ∈ Vᶜ := hx
        exact tendsto_const_nhds.congr fun m ↦ by simp [Gm, Metric.infDist_zero_of_mem hxc]
    have hint_lim : Filter.Tendsto (fun m : ℕ ↦ ∫ x, Gm m (fun j : Fin k ↦ x j.succ) ∂σ)
        Filter.atTop (nhds (∫ x, succSet.indicator (fun _ : Fin (k + 1) → Y ↦ (1 : ℝ)) x ∂σ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ ((Gm m).continuous.comp
          (continuous_pi fun j ↦ continuous_apply j.succ)).aestronglyMeasurable)
        (integrable_const 1)
        (fun m ↦ Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (hGm_nn m _)]; exact min_le_left _ _)
        (Filter.Eventually.of_forall hpt_lim)
    have hint_pos : 0 < ∫ x, succSet.indicator (fun _ : Fin (k + 1) → Y ↦ (1 : ℝ)) x ∂σ := by
      rw [integral_indicator hsucc_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
      exact ENNReal.toReal_pos hU_pos.ne' (measure_ne_top σ succSet)
    obtain ⟨m, hm_pos⟩ := (hint_lim.eventually (Ioi_mem_nhds hint_pos)).exists
    exact liminf_open_box_pos_of_observable hT hΦ hσ hU (Gm m) (hGm_nn m) (hGm_le m) hm_pos

end OpenBoxProgressivity

section ZModTwoWitnessAndSharpness

private lemma sum_Icc_two_mul (M : ℕ) (h : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 (2 * M), h n = ∑ m ∈ Finset.range M, (h (2 * m + 1) + h (2 * m + 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have htop1 : Finset.Icc 1 (2 * (M + 1)) = insert (2 * M + 2) (Finset.Icc 1 (2 * M + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have htop2 : Finset.Icc 1 (2 * M + 1) = insert (2 * M + 1) (Finset.Icc 1 (2 * M)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [htop1, Finset.sum_insert (by simp), htop2, Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ]; ring

private lemma iterate_addRight_one_zmod_two (n : ℕ) (b : ZMod 2) :
    ((Homeomorph.addRight (1 : ZMod 2) : ZMod 2 ≃ₜ ZMod 2) : ZMod 2 → ZMod 2)^[n] b =
      b + (n : ZMod 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Homeomorph.coe_addRight, Nat.cast_add, Nat.cast_one]
    ring

private lemma isProbabilityMeasure_half_count_zmod_two :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (ZMod 2))) :=
  ⟨by simp [Measure.count_univ, ENNReal.inv_mul_cancel]⟩

private lemma integral_half_count_zmod_two (g : ZMod 2 → ℝ) :
    ∫ b, g b ∂((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (ZMod 2))) = (2 : ℝ)⁻¹ * (g 0 + g 1) := by
  let μ : Measure (ZMod 2) := (2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (ZMod 2))
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_half_count_zmod_two
  rw [integral_fintype Integrable.of_finite,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), smul_eq_mul, smul_eq_mul]
  have h0 : μ.real {0} = (2 : ℝ)⁻¹ := by simp [μ, Measure.real]
  have h1 : μ.real {1} = (2 : ℝ)⁻¹ := by simp [μ, Measure.real]
  rw [h0, h1]; ring

private lemma ergodic_addRight_one_zmod_two :
    Ergodic (Homeomorph.addRight (1 : ZMod 2))
      ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (ZMod 2))) := by
  let T : ZMod 2 ≃ₜ ZMod 2 := Homeomorph.addRight (1 : ZMod 2)
  let μ : Measure (ZMod 2) := (2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (ZMod 2))
  have hmp : MeasurePreserving T μ μ := by
    refine ⟨T.continuous.measurable, Measure.ext fun s _ ↦ ?_⟩
    rw [Measure.map_apply T.continuous.measurable MeasurableSet.of_discrete]
    simp only [μ, smul_apply, smul_eq_mul]; congr 1
    have hpre : T ⁻¹' s = T.symm '' s := by
      ext x; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hx ↦ ⟨T x, hx, T.symm_apply_apply x⟩,
        by rintro ⟨y, hy, rfl⟩; rwa [T.apply_symm_apply]⟩
    rw [hpre, Measure.count_injective_image T.symm.injective s]
  have hzmod_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  refine Ergodic.of_preimage_eq hmp fun s _ hs ↦ Filter.eventuallyEmptyOrUniv_iff.mpr ?_
  by_cases h0 : (0 : ZMod 2) ∈ s
  · refine Or.inl (Filter.Eventually.of_forall fun x ↦ ?_)
    have h1 : (1 : ZMod 2) ∈ s := by simpa [T] using hs.symm ▸ h0
    rcases hzmod_cases x with rfl | rfl <;> assumption
  · refine Or.inr (Filter.Eventually.of_forall fun x ↦ ?_)
    have h1 : (1 : ZMod 2) ∉ s := fun h1s ↦ by
      have hmem : (1 : ZMod 2) + 1 ∈ s := by simpa [T] using hs.symm ▸ h1s
      exact h0 ((by decide : (1 : ZMod 2) + 1 = 0) ▸ hmem)
    rcases hzmod_cases x with rfl | rfl <;> assumption

/-- **Concrete nontrivial Følner-progressive witness on `ZMod 2`**: for every `k : ℕ`, the cyclic
shift `T(y) = y + 1` on `ZMod 2` with normalized counting measure `μ = 2⁻¹ • Measure.count`,
expanding even windows `Φ N = Finset.Icc 1 (2 * (N + 1))`, basepoint `0`, open return set `{0}`,
and arithmetic-progression measure `σ = Measure.map (fun b i ↦ i * b) μ` forms an ergodic,
Følner-generic, Følner-progressive system representing `{n : ℕ | 1 ≤ n ∧ Even n}`. -/
theorem exists_folnerProgressiveMeasure_even_zmod_two (k : ℕ) :
    ∃ (T : ZMod 2 ≃ₜ ZMod 2) (μ : Measure (ZMod 2)) (_ : IsProbabilityMeasure μ)
      (E : TopologicalSpace.Opens (ZMod 2)) (Φ : ℕ → Finset ℕ) (_ : IsNatFolnerSeq Φ)
      (σ : Measure (Fin (k + 1) → ZMod 2)),
      Ergodic T μ ∧ IsNatFolnerGeneric T μ Φ (0 : ZMod 2) ∧
        IsFolnerProgressiveMeasure T Φ (0 : ZMod 2) σ ∧
        {n : ℕ | 1 ≤ n ∧ Even n} =
          {n : ℕ | 1 ≤ n ∧ (T : ZMod 2 → ZMod 2)^[n] 0 ∈ (E : Set (ZMod 2))} ∧
        0 < σ {x : Fin (k + 1) → ZMod 2 | ∀ j : Fin k, x j.succ ∈ (E : Set (ZMod 2))} := by
  let T : ZMod 2 ≃ₜ ZMod 2 := Homeomorph.addRight (1 : ZMod 2)
  let μ : Measure (ZMod 2) := (2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (ZMod 2))
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_half_count_zmod_two
  let E : TopologicalSpace.Opens (ZMod 2) := ⟨{0}, isOpen_discrete _⟩
  let Φ : ℕ → Finset ℕ := fun N ↦ Finset.Icc 1 (2 * (N + 1))
  have hΦ : IsNatFolnerSeq Φ := isNatFolnerSeq_Icc.comp_tendsto (ψ := fun N ↦ 2 * N + 1)
    (Filter.tendsto_atTop_mono (fun N ↦ by dsimp only [id_eq]; omega) Filter.tendsto_id)
  let diag : ZMod 2 → (Fin (k + 1) → ZMod 2) := fun b i ↦ (i.val : ZMod 2) * b
  have hdiag_meas : Measurable diag := measurable_of_finite diag
  let σ : Measure (Fin (k + 1) → ZMod 2) := Measure.map diag μ
  have hσ_prob : IsProbabilityMeasure σ :=
    ⟨by rw [Measure.map_apply hdiag_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hcard_Φ : ∀ N : ℕ, ((Φ N).card : ℝ) = 2 * ((N : ℝ) + 1) := fun N ↦ by
    simp only [Φ, Nat.card_Icc, show 2 * (N + 1) + 1 - 1 = 2 * (N + 1) by omega]; push_cast; ring
  have hodd_cast : ∀ m : ℕ, ((2 * m + 1 : ℕ) : ZMod 2) = 1 := fun m ↦ by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
  have heven_cast : ∀ m : ℕ, ((2 * m + 2 : ℕ) : ZMod 2) = 0 := fun m ↦ by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hgen : IsNatFolnerGeneric T μ Φ (0 : ZMod 2) := fun f ↦ by
    have hconst : (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, f (T^[n] 0)) =
        fun _ ↦ ∫ y, f y ∂μ := by
      ext N; rw [hcard_Φ N, integral_half_count_zmod_two]
      change (2 * ((N : ℝ) + 1))⁻¹ * ∑ n ∈ Finset.Icc 1 (2 * (N + 1)), f (T^[n] 0) = _
      rw [sum_Icc_two_mul (N + 1)]
      have hpair : ∀ m : ℕ, f (T^[2 * m + 1] 0) + f (T^[2 * m + 2] 0) = f 0 + f 1 := fun m ↦ by
        rw [iterate_addRight_one_zmod_two, iterate_addRight_one_zmod_two, zero_add, zero_add,
          hodd_cast, heven_cast, add_comm]
      simp_rw [hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hconst]; exact tendsto_const_nhds
  have hσ_first : σ {x : Fin (k + 1) → ZMod 2 | x 0 = 0} = 1 := by
    rw [Measure.map_apply hdiag_meas MeasurableSet.of_discrete,
      show diag ⁻¹' {x : Fin (k + 1) → ZMod 2 | x 0 = 0} = Set.univ by ext b; simp [diag],
      measure_univ]
  have hσ_prog : IsFolnerProgressiveMeasure T Φ (0 : ZMod 2) σ := by
    refine ⟨hσ_prob, hσ_first, fun G hG_nn hG_pos ↦ ?_⟩
    let z0 : Fin k → ZMod 2 := fun j ↦ diag 0 j.succ
    let z1 : Fin k → ZMod 2 := fun j ↦ diag 1 j.succ
    let w0 : Fin k → ZMod 2 := fun _ ↦ 1
    let w1 : Fin k → ZMod 2 := fun j ↦ (j.val : ZMod 2)
    have hint_map : ∀ H : (Fin (k + 1) → ZMod 2) → ℝ,
        ∫ x, H x ∂σ = (2 : ℝ)⁻¹ * (H (diag 0) + H (diag 1)) := fun H ↦ by
      rw [integral_map hdiag_meas.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
        integral_half_count_zmod_two]
    rw [hint_map] at hG_pos
    let L : ℝ := 4⁻¹ * (G z0 * G w0 + G z1 ^ 2 + G z0 ^ 2 + G z1 * G w1)
    have hconst_seq : (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
        ∫ x, G (fun j : Fin k ↦ x j.succ) * G (fun j : Fin k ↦ T^[n] (x j.castSucc)) ∂σ) =
        fun _ ↦ L := by
      ext N; rw [hcard_Φ N]
      change (2 * ((N : ℝ) + 1))⁻¹ * ∑ n ∈ Finset.Icc 1 (2 * (N + 1)),
        ∫ x, G (fun j : Fin k ↦ x j.succ) * G (fun j : Fin k ↦ T^[n] (x j.castSucc)) ∂σ = L
      rw [sum_Icc_two_mul (N + 1)]
      have hpair : ∀ m : ℕ,
          (∫ x, G (fun j : Fin k ↦ x j.succ) *
              G (fun j : Fin k ↦ T^[2 * m + 1] (x j.castSucc)) ∂σ) +
            (∫ x, G (fun j : Fin k ↦ x j.succ) *
              G (fun j : Fin k ↦ T^[2 * m + 2] (x j.castSucc)) ∂σ) =
            (2 : ℝ)⁻¹ * (G z0 * G w0 + G z1 ^ 2 + G z0 ^ 2 + G z1 * G w1) := fun m ↦ by
        rw [hint_map, hint_map]
        have h0_odd : (fun j : Fin k ↦ T^[2 * m + 1] (diag 0 j.castSucc)) = w0 := by
          ext j; dsimp only [T, diag, w0]
          rw [iterate_addRight_one_zmod_two, hodd_cast, mul_zero, zero_add]
        have h1_odd : (fun j : Fin k ↦ T^[2 * m + 1] (diag 1 j.castSucc)) = z1 := by
          ext j; dsimp only [T, diag, z1]
          rw [iterate_addRight_one_zmod_two, hodd_cast, Fin.val_castSucc, Fin.val_succ,
            Nat.cast_add, Nat.cast_one, mul_one, mul_one]
        have h0_even : (fun j : Fin k ↦ T^[2 * m + 2] (diag 0 j.castSucc)) = z0 := by
          ext j; dsimp only [T, diag, z0]
          rw [iterate_addRight_one_zmod_two, heven_cast, mul_zero, mul_zero, add_zero]
        have h1_even : (fun j : Fin k ↦ T^[2 * m + 2] (diag 1 j.castSucc)) = w1 := by
          ext j; dsimp only [T, diag, w1]
          rw [iterate_addRight_one_zmod_two, heven_cast, Fin.val_castSucc, mul_one, add_zero]
        rw [h0_odd, h1_odd, h0_even, h1_even]
        change (2 : ℝ)⁻¹ * (G z0 * G w0 + G z1 * G z1) +
          (2 : ℝ)⁻¹ * (G z0 * G z0 + G z1 * G w1) = _; ring
      simp_rw [hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [L]; field_simp; ring
    rw [hconst_seq, Filter.liminf_const]
    have hsq_pos : 0 < G z0 ^ 2 + G z1 ^ 2 := by
      rcases lt_or_ge 0 (G z0) with hz0 | hz0
      · linarith [sq_pos_of_pos hz0, sq_nonneg (G z1)]
      · linarith [sq_pos_of_pos (by linarith [hG_nn z0] : 0 < G z1), sq_nonneg (G z0)]
    dsimp only [L]
    linarith [mul_nonneg (hG_nn z0) (hG_nn w0), mul_nonneg (hG_nn z1) (hG_nn w1)]
  have hret : {n : ℕ | 1 ≤ n ∧ Even n} =
      {n : ℕ | 1 ≤ n ∧ (T : ZMod 2 → ZMod 2)^[n] 0 ∈ (E : Set (ZMod 2))} := by
    ext n
    simp only [Set.mem_ofPred_eq, E, TopologicalSpace.Opens.coe_mk, Set.mem_singleton_iff, T,
      iterate_addRight_one_zmod_two, zero_add, ZMod.natCast_eq_zero_iff_even]
  have hbox_pos :
      0 < σ {x : Fin (k + 1) → ZMod 2 | ∀ j : Fin k, x j.succ ∈ (E : Set (ZMod 2))} := by
    rw [Measure.map_apply hdiag_meas MeasurableSet.of_discrete]
    refine (by simp [μ] : 0 < μ {0}).trans_le (measure_mono (Set.singleton_subset_iff.mpr ?_))
    simp [diag, E]
  exact ⟨T, μ, hμ_prob, E, Φ, hΦ, σ, ergodic_addRight_one_zmod_two, hgen, hσ_prog, hret, hbox_pos⟩

/-- **Hypothesis sharpness (`A = ∅`)**: when `k ≥ 1`, no continuous dynamical system `(Y, T)` on a
compact metric Borel space can admit a Følner-progressive measure `σ` at `a` along a `ℕ_{≥ 1}`
Følner sequence `Φ`, an open return set `E` with empty positive-time return set, and a shift `t`
giving positive `σ`-mass to `{x | ∀ j, T^[t] (x j.succ) ∈ E}`. -/
theorem not_exists_folnerProgressiveMeasure_empty
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {k : ℕ} (hk : 1 ≤ k) (T : Y → Y) (hT : Continuous T) (a : Y)
    (E : TopologicalSpace.Opens Y) (Φ : ℕ → Finset ℕ) (hΦ : IsNatFolnerSeq Φ)
    (σ : Measure (Fin (k + 1) → Y)) (hσ : IsFolnerProgressiveMeasure T Φ a σ) (t : ℕ)
    (hE : (∅ : Set ℕ) = {n : ℕ | 1 ≤ n ∧ T^[n] a ∈ (E : Set Y)}) :
    ¬ 0 < σ {x : Fin (k + 1) → Y | ∀ j : Fin k, T^[t] (x j.succ) ∈ (E : Set Y)} := by
  intro hpos
  have hprob : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  let U : Fin k → Set Y := fun _ ↦ T^[t] ⁻¹' (E : Set Y)
  let O : ℕ → Set (Fin (k + 1) → Y) := fun n ↦
    {x : Fin (k + 1) → Y | (∀ j : Fin k, x j.succ ∈ U j) ∧ ∀ j : Fin k, T^[n] (x j.castSucc) ∈ U j}
  have hlim := hσ.liminf_open_box_pos hT hΦ (fun _ : Fin k ↦ E.isOpen.preimage (hT.iterate t)) hpos
  have hex_N : ∃ N : ℕ, ∃ n ∈ Φ N, σ (O n) ≠ 0 := by
    by_contra hall_zero; push Not at hall_zero
    have hzero_seq : (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, σ.real (O n)) = fun _ ↦ 0 := by
      ext N
      have hsum : ∑ n ∈ Φ N, σ.real (O n) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by simp [Measure.real, hall_zero N n hn]
      simp [hsum]
    rw [hzero_seq, Filter.liminf_const] at hlim
    exact lt_irrefl 0 hlim
  obtain ⟨N, n, hn_mem, hOn_ne⟩ := hex_N
  let A0 : Set (Fin (k + 1) → Y) := {x : Fin (k + 1) → Y | x 0 = a}
  have hA0_compl : σ A0ᶜ = 0 := (prob_compl_eq_zero_iff
    (isClosed_singleton.preimage (continuous_apply 0)).measurableSet).mpr hσ.first_coord_eq
  have hinter_nonempty : (O n ∩ A0).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hOn_ne (measure_mono_null
      (Set.disjoint_iff_inter_eq_empty.mpr hemp).subset_compl_right hA0_compl)
  obtain ⟨x, ⟨_, hx_shift⟩, hx0⟩ := hinter_nonempty
  have hmem_U : T^[n] (x (⟨0, hk⟩ : Fin k).castSucc) ∈ U ⟨0, hk⟩ := hx_shift ⟨0, hk⟩
  rw [show (⟨0, hk⟩ : Fin k).castSucc = 0 by ext; rfl, hx0] at hmem_U
  have hmem_E : T^[t + n] a ∈ (E : Set Y) := by rw [Function.iterate_add_apply]; exact hmem_U
  have hn1 : 1 ≤ t + n := by have := hΦ.one_le hn_mem; omega
  exact Set.notMem_empty (t + n) (hE ▸ ⟨hn1, hmem_E⟩)

end ZModTwoWitnessAndSharpness

section KmrrMegatheorem

/-- **Kra–Moreira–Richter–Robertson Progressive Cube Measure Theorem** (Kra, Moreira, Richter,
and Robertson 2026, *Invent. Math.* 243, no. 1, 1–31, Theorems 4.8, 4.9, 6.1, and 6.2): for
every subset `A ⊆ {n : ℕ | 1 ≤ n}` of positive upper Banach density and every integer `k ≥ 1`,
there exist a compact metrizable topological system `(Y, T)` with an ergodic invariant Borel
probability measure `μ`, a generic point `a ∈ Y` along a Følner sequence `Φ` in `ℕ`, an open
return set `E ⊆ Y` representing `A`, a Følner-progressive Borel probability measure `σ` on
`Y^{k+1}`, and a shift `t : ℕ` giving positive `σ`-mass to `Y × (T^{-t} E)^k`. -/
megatheorem kmrr_exists_folner_progressive_system {A : Set ℕ} (hA1 : ∀ n ∈ A, 1 ≤ n)
    (hAdens : 0 < Dynamics.upperBanachDensityNat A) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (T : Y ≃ₜ Y) (μ : Measure Y) (_ : IsProbabilityMeasure μ)
      (a : Y) (E : TopologicalSpace.Opens Y) (Φ : ℕ → Finset ℕ) (_ : IsNatFolnerSeq Φ)
      (σ : Measure (Fin (k + 1) → Y)) (t : ℕ),
      Ergodic T μ ∧ IsNatFolnerGeneric T μ Φ a ∧ IsFolnerProgressiveMeasure T Φ a σ ∧
        A = {n : ℕ | 1 ≤ n ∧ T^[n] a ∈ (E : Set Y)} ∧
        0 < σ {x : Fin (k + 1) → Y | ∀ j : Fin k, T^[t] (x j.succ) ∈ (E : Set Y)}

/-- **Open-box progressive cube system for sets of positive upper Banach density**: for every
subset `A ⊆ {n : ℕ | 1 ≤ n}` of positive upper Banach density and every `k ≥ 1`, there exist a
compact metric Borel system `(Y, T)` with ergodic invariant probability measure `μ`, a generic
point `a` along a `ℕ_{≥ 1}` Følner sequence `Φ`, an open return set `E` representing `A`, a Borel
probability measure `σ` on `Fin (k + 1) → Y` concentrated on `{x | x 0 = a}`, and a shift `t : ℕ`
giving positive `σ`-mass to `Y × (T^{-t} E)^k` and satisfying open-box correlation progressivity
for all open boxes of positive tail mass. -/
@[megatheorem_corollary]
theorem exists_folner_progressive_open_box_system {A : Set ℕ} (hA1 : ∀ n ∈ A, 1 ≤ n)
    (hAdens : 0 < Dynamics.upperBanachDensityNat A) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (T : Y ≃ₜ Y) (μ : Measure Y) (_ : IsProbabilityMeasure μ)
      (a : Y) (E : TopologicalSpace.Opens Y) (Φ : ℕ → Finset ℕ) (_ : IsNatFolnerSeq Φ)
      (σ : Measure (Fin (k + 1) → Y)) (_ : IsProbabilityMeasure σ) (t : ℕ),
      Ergodic T μ ∧ IsNatFolnerGeneric T μ Φ a ∧
        A = {n : ℕ | 1 ≤ n ∧ T^[n] a ∈ (E : Set Y)} ∧
        σ {x : Fin (k + 1) → Y | x 0 = a} = 1 ∧
        0 < σ {x : Fin (k + 1) → Y | ∀ j : Fin k, T^[t] (x j.succ) ∈ (E : Set Y)} ∧
        ∀ U : Fin k → Set Y, (∀ j : Fin k, IsOpen (U j)) →
          0 < σ {x : Fin (k + 1) → Y | ∀ j : Fin k, x j.succ ∈ U j} →
          0 < Filter.liminf
            (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
              σ.real {x : Fin (k + 1) → Y |
                (∀ j : Fin k, x j.succ ∈ U j) ∧ ∀ j : Fin k, T^[n] (x j.castSucc) ∈ U j})
            Filter.atTop := by
  obtain ⟨Y, mY, cY, msY, bY, T, μ, hμ, a, E, Φ, hΦ, σ, t, herg, hgen, hσ, hA, hpos⟩ :=
    kmrr_exists_folner_progressive_system hA1 hAdens hk
  exact ⟨Y, mY, cY, msY, bY, T, μ, hμ, a, E, Φ, hΦ, σ, hσ.isProbabilityMeasure, t, herg, hgen,
    hA, hσ.first_coord_eq, hpos, fun U hU hU_pos ↦ hσ.liminf_open_box_pos T.continuous hΦ hU hU_pos⟩

end KmrrMegatheorem

end PaperLib.MeasureTheory

end
