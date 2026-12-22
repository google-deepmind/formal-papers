module

public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Statistics.TimeSeries.Autocovariance
public import PaperLib.Statistics.TimeSeries.FunctionalDependence

import PaperLib.Statistics.TimeSeries.ARMAFilter

/-!
# Two-Sided Strict Stationarity and Integer-Set Separation Distance

This module develops two-sided strictly stationary stochastic processes $X : \mathbb{Z} \to \Omega
\to E$ via invariance of the trajectory pushforward law under `ProbabilityTheory.intShift`, their
permanence under integer translations, instantaneous measurable transformations, and restriction to
one-sided processes `ProbabilityTheory.IsStationaryProcess`, their second-order bridge to
`ProbabilityTheory.IsWeaklyStationary`, and the $\mathbb{N}_\infty$-valued separation distance
`ProbabilityTheory.intSetDist` on subsets of $\mathbb{Z}$.

## Main declarations

- `ProbabilityTheory.IsIntStationary`: two-sided strict stationarity of $X : \mathbb{Z} \to \Omega
  \to E$ under $\mu$.
- `ProbabilityTheory.IsIntStationary.map_shift_eq`,
  `ProbabilityTheory.IsIntStationary.identDistrib_coord`,
  `ProbabilityTheory.IsIntStationary.identDistrib_pair`,
  `ProbabilityTheory.IsIntStationary.shift`,
  `ProbabilityTheory.IsIntStationary.comp_measurable`,
  `ProbabilityTheory.IsIntStationary.isStationaryProcess`,
  `ProbabilityTheory.IsIntStationary.isWeaklyStationary`: translation invariance, coordinate and
  lag-pair distributional invariance, measurable factor closure, one-sided restriction, and weak
  stationarity under $L^2(\mu)$.
- `ProbabilityTheory.isIntStationary_of_iIndepFun_identDistrib`: two-sided independent and
  identically distributed sequences are strictly stationary.
- `ProbabilityTheory.intSetDist`, `ProbabilityTheory.coe_lt_intSetDist_iff`,
  `ProbabilityTheory.intSetDist_Icc_of_lt`: $\mathbb{N}_\infty$-valued integer-set separation
  distance $\mathrm{dist}(I, J) = \inf\{|a - b| : a \in I, b \in J\}$ and its Galois comparison and
  interval evaluation formulas.
- `ProbabilityTheory.exists_nontrivial_isIntStationary`,
  `ProbabilityTheory.exists_nontrivial_not_isIntStationary`: positive and negative witnesses on
  `[Nontrivial]` probability spaces.

## References

* Nadezhda Gribkova, Mengqi Wang, Ričardas Zitikis, *Fundamentals of non-parametric statistical
  inference for integrated quantiles*, arXiv:2501.17722 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section IntStationary

variable {Ω E E' : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace E']

/-- A two-sided discrete-time stochastic process `X : ℤ → Ω → E` is *strictly stationary* with
respect to `μ` if every coordinate `X t` is `μ`-almost everywhere measurable and the two-sided left
shift `ProbabilityTheory.intShift E` preserves the trajectory law `μ.map (fun ω t ↦ X t ω)`. -/
def IsIntStationary (X : ℤ → Ω → E) (μ : Measure Ω) : Prop :=
  (∀ t : ℤ, AEMeasurable (X t) μ) ∧
    MeasurePreserving (intShift E) (μ.map fun ω (t : ℤ) ↦ X t ω) (μ.map fun ω (t : ℤ) ↦ X t ω)

/-- Definitional equality for `ProbabilityTheory.IsIntStationary`. -/
lemma isIntStationary_def (X : ℤ → Ω → E) (μ : Measure Ω) :
    IsIntStationary X μ =
      ((∀ t : ℤ, AEMeasurable (X t) μ) ∧
        MeasurePreserving (intShift E)
          (μ.map fun ω (t : ℤ) ↦ X t ω) (μ.map fun ω (t : ℤ) ↦ X t ω)) := rfl

/-- Unfolding equivalence for `ProbabilityTheory.IsIntStationary`. -/
@[grind =]
lemma isIntStationary_iff {X : ℤ → Ω → E} {μ : Measure Ω} :
    IsIntStationary X μ ↔
      (∀ t : ℤ, AEMeasurable (X t) μ) ∧
        MeasurePreserving (intShift E)
          (μ.map fun ω (t : ℤ) ↦ X t ω) (μ.map fun ω (t : ℤ) ↦ X t ω) := Iff.rfl

/-- Every coordinate of a two-sided strictly stationary process is almost-everywhere measurable. -/
lemma IsIntStationary.aemeasurable {X : ℤ → Ω → E} {μ : Measure Ω}
    (hX : IsIntStationary X μ) (t : ℤ) : AEMeasurable (X t) μ := hX.1 t

/-- The trajectory map `ω ↦ (t ↦ X t ω)` of a two-sided strictly stationary process is
almost-everywhere measurable. -/
lemma IsIntStationary.aemeasurable_path {X : ℤ → Ω → E} {μ : Measure Ω}
    (hX : IsIntStationary X μ) : AEMeasurable (fun ω (t : ℤ) ↦ X t ω) μ :=
  AEMeasurable.of_eval hX.1

/-- `ProbabilityTheory.intShift E` preserves the trajectory law of a strictly stationary process. -/
lemma IsIntStationary.measurePreserving_intShift {X : ℤ → Ω → E} {μ : Measure Ω}
    (hX : IsIntStationary X μ) :
    MeasurePreserving (intShift E) (μ.map fun ω (t : ℤ) ↦ X t ω) (μ.map fun ω (t : ℤ) ↦ X t ω) :=
  hX.2

private def intTranslate (E : Type*) (k : ℤ) (x : ℤ → E) (t : ℤ) : E := x (t + k)

private lemma measurable_intTranslate (k : ℤ) : Measurable (intTranslate E k) :=
  Measurable.of_eval fun t ↦ measurable_pi_apply (t + k)

/-- For every integer shift `k : ℤ`, the translated trajectory `ω ↦ (t ↦ X (t + k) ω)` has the
same distribution on `ℤ → E` as `ω ↦ (t ↦ X t ω)`. -/
theorem IsIntStationary.map_shift_eq {X : ℤ → Ω → E} {μ : Measure Ω}
    (hX : IsIntStationary X μ) (k : ℤ) :
    μ.map (fun ω (t : ℤ) ↦ X (t + k) ω) = μ.map (fun ω (t : ℤ) ↦ X t ω) := by
  set P := μ.map (fun ω (t : ℤ) ↦ X t ω)
  have hiter_nat : ∀ n : ℕ, P.map (intTranslate E (n : ℤ)) = P := by
    intro n
    induction n with
    | zero =>
      have hid : intTranslate E 0 = id := by ext x t; simp [intTranslate]
      rw [Int.natCast_zero, hid, Measure.map_id]
    | succ n ih =>
      have hfn : intTranslate E ((n + 1 : ℕ) : ℤ) = intShift E ∘ intTranslate E (n : ℤ) := by
        ext x t
        simp only [Function.comp_apply, intTranslate, intShift_apply, Nat.cast_add, Nat.cast_one]
        congr 1; ring
      rw [hfn, ← Measure.map_map measurable_intShift (measurable_intTranslate (n : ℤ)), ih,
        hX.2.map_eq]
  have hiter_int : P.map (intTranslate E k) = P := by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact hiter_nat n
    · calc P.map (intTranslate E (-(n : ℤ)))
          = (P.map (intTranslate E (n : ℤ))).map (intTranslate E (-(n : ℤ))) := by
              rw [hiter_nat n]
        _ = P.map (intTranslate E (-(n : ℤ)) ∘ intTranslate E (n : ℤ)) :=
              Measure.map_map (measurable_intTranslate (-(n : ℤ))) (measurable_intTranslate (n : ℤ))
        _ = P := by
              have hid : intTranslate E (-(n : ℤ)) ∘ intTranslate E (n : ℤ) = id := by
                ext x t; simp [intTranslate]
              rw [hid, Measure.map_id]
  have hcomp : (intTranslate E k ∘ fun ω (t : ℤ) ↦ X t ω) = fun ω (t : ℤ) ↦ X (t + k) ω := rfl
  rw [← hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_intTranslate k).aemeasurable
    hX.aemeasurable_path]
  exact hiter_int

/-- Two-sided strict stationarity is preserved under deterministic integer time shifts
`t ↦ X (t + k)`. -/
theorem IsIntStationary.shift {X : ℤ → Ω → E} {μ : Measure Ω}
    (hX : IsIntStationary X μ) (k : ℤ) :
    IsIntStationary (fun t ↦ X (t + k)) μ :=
  ⟨fun t ↦ hX.aemeasurable (t + k), by rw [hX.map_shift_eq k]; exact hX.2⟩

/-- Every coordinate `X t` of a two-sided strictly stationary process is identically distributed
with `X 0`. -/
theorem IsIntStationary.identDistrib_coord {X : ℤ → Ω → E} {μ : Measure Ω}
    (hX : IsIntStationary X μ) (t : ℤ) :
    IdentDistrib (X t) (X 0) μ μ := by
  refine ⟨hX.aemeasurable t, hX.aemeasurable 0, ?_⟩
  change μ.map (fun ω ↦ X t ω) = μ.map (fun ω ↦ X 0 ω)
  have h0 : (fun ω ↦ X t ω) = (fun x : ℤ → E ↦ x 0) ∘ (fun ω (s : ℤ) ↦ X (s + t) ω) := by
    ext ω; simp
  have h1 : (fun ω ↦ X 0 ω) = (fun x : ℤ → E ↦ x 0) ∘ (fun ω (s : ℤ) ↦ X s ω) := rfl
  rw [h0, h1, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable
      (hX.shift t).aemeasurable_path,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable
      hX.aemeasurable_path,
    hX.map_shift_eq t]

/-- Every coordinate pair `(X t, X s)` has the same joint distribution as `(X (t - s), X 0)`. -/
theorem IsIntStationary.identDistrib_pair {X : ℤ → Ω → E} {μ : Measure Ω}
    (hX : IsIntStationary X μ) (t s : ℤ) :
    IdentDistrib (fun ω ↦ (X t ω, X s ω)) (fun ω ↦ (X (t - s) ω, X 0 ω)) μ μ := by
  have hp : Measurable (fun x : ℤ → E ↦ (x (t - s), x 0)) :=
    (measurable_pi_apply (t - s)).prodMk (measurable_pi_apply 0)
  refine ⟨(hX.aemeasurable t).prodMk (hX.aemeasurable s),
    (hX.aemeasurable (t - s)).prodMk (hX.aemeasurable 0), ?_⟩
  have hL : (fun ω ↦ (X t ω, X s ω)) =
      (fun x : ℤ → E ↦ (x (t - s), x 0)) ∘ (fun ω (u : ℤ) ↦ X (u + s) ω) := by
    ext ω <;> simp
  have hR : (fun ω ↦ (X (t - s) ω, X 0 ω)) =
      (fun x : ℤ → E ↦ (x (t - s), x 0)) ∘ (fun ω (u : ℤ) ↦ X u ω) := rfl
  rw [hL, hR,
    ← AEMeasurable.map_map_of_aemeasurable hp.aemeasurable (hX.shift s).aemeasurable_path,
    ← AEMeasurable.map_map_of_aemeasurable hp.aemeasurable hX.aemeasurable_path,
    hX.map_shift_eq s]

/-- Integrability of coordinates is shift-invariant for two-sided strictly stationary processes. -/
theorem IsIntStationary.integrable_iff {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] {X : ℤ → Ω → F} {μ : Measure Ω} (hX : IsIntStationary X μ) (t : ℤ) :
    Integrable (X t) μ ↔ Integrable (X 0) μ :=
  (hX.identDistrib_coord t).integrable_iff

/-- Bochner integrals of coordinates are constant across `t : ℤ` for two-sided strictly stationary
processes. -/
theorem IsIntStationary.integral_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {X : ℤ → Ω → F} {μ : Measure Ω}
    (hX : IsIntStationary X μ) (t : ℤ) :
    ∫ ω, X t ω ∂μ = ∫ ω, X 0 ω ∂μ :=
  (hX.identDistrib_coord t).integral_eq

/-- `MemLp` membership of coordinates is shift-invariant for two-sided strictly stationary
processes. -/
theorem IsIntStationary.memLp_iff {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] {X : ℤ → Ω → F} {μ : Measure Ω} (hX : IsIntStationary X μ) (t : ℤ) (p : ℝ≥0∞) :
    MemLp (X t) p μ ↔ MemLp (X 0) p μ :=
  (hX.identDistrib_coord t).memLp_iff

/-- Instantaneous post-composition by a measurable map `g : E → E'` preserves two-sided strict
stationarity. -/
theorem IsIntStationary.comp_measurable {X : ℤ → Ω → E} {μ : Measure Ω}
    (hX : IsIntStationary X μ) {g : E → E'} (hg : Measurable g) :
    IsIntStationary (fun t ω ↦ g (X t ω)) μ := by
  refine ⟨fun t ↦ hg.comp_aemeasurable (hX.aemeasurable t), ?_⟩
  let G : (ℤ → E) → (ℤ → E') := fun x t ↦ g (x t)
  have hG : Measurable G := Measurable.of_eval fun t ↦ hg.comp (measurable_pi_apply t)
  have hpath : (fun ω (t : ℤ) ↦ g (X t ω)) = G ∘ (fun ω (t : ℤ) ↦ X t ω) := rfl
  have hcomm : intShift E' ∘ G = G ∘ intShift E := rfl
  refine ⟨measurable_intShift, ?_⟩
  rw [hpath, ← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hX.aemeasurable_path,
    Measure.map_map measurable_intShift hG, hcomm,
    ← Measure.map_map hG measurable_intShift, hX.2.map_eq]

/-- Restricting a two-sided strictly stationary process to `n ↦ X (t₀ + n)` yields a one-sided
strictly stationary process (`ProbabilityTheory.IsStationaryProcess`). -/
theorem IsIntStationary.isStationaryProcess {X : ℤ → Ω → E} {μ : Measure Ω}
    (hX : IsIntStationary X μ) (t₀ : ℤ) :
    IsStationaryProcess (fun n : ℕ ↦ X (t₀ + (n : ℤ))) μ := by
  refine ⟨fun n ↦ hX.aemeasurable (t₀ + (n : ℤ)), ?_⟩
  let R : (ℤ → E) → (ℕ → E) := fun x n ↦ x (t₀ + (n : ℤ))
  have hR : Measurable R := Measurable.of_eval fun n ↦ measurable_pi_apply (t₀ + (n : ℤ))
  have hpath : TauCeti.Probability.pathLaw μ (fun n : ℕ ↦ X (t₀ + (n : ℤ))) =
      (μ.map fun ω (t : ℤ) ↦ X t ω).map R := by
    rw [TauCeti.Probability.pathLaw,
      AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hX.aemeasurable_path]
    rfl
  have hcomm : TauCeti.Probability.shift E ∘ R = R ∘ intShift E := by
    ext x n; simp [R, TauCeti.Probability.shift_apply, add_assoc]
  refine ⟨TauCeti.Probability.measurable_shift, ?_⟩
  rw [hpath, Measure.map_map TauCeti.Probability.measurable_shift hR, hcomm,
    ← Measure.map_map hR measurable_intShift, hX.2.map_eq]

/-- Every two-sided strictly stationary real-valued process with `MemLp (X 0) 2 μ` is weakly
stationary (`ProbabilityTheory.IsWeaklyStationary`). -/
theorem IsIntStationary.isWeaklyStationary {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsIntStationary X μ) (hX0 : MemLp (X 0) 2 μ) :
    IsWeaklyStationary X μ := by
  have hmem : ∀ t : ℤ, MemLp (X t) 2 μ := fun t ↦ (hX.memLp_iff t 2).mpr hX0
  refine ⟨hmem, fun t ↦ hX.integral_eq t, fun t s ↦ ?_⟩
  have hmul : Continuous (fun p : ℝ × ℝ ↦ (p.1 - ∫ ω, X 0 ω ∂μ) * (p.2 - ∫ ω, X 0 ω ∂μ)) := by
    fun_prop
  have hid := (hX.identDistrib_pair t s).comp hmul.measurable
  simpa only [Function.comp_def, covariance, hX.integral_eq t, hX.integral_eq s,
    hX.integral_eq (t - s)] using hid.integral_eq

/-- Any two-sided sequence of mutually independent and identically distributed random variables on a
probability space is strictly stationary. -/
theorem isIntStationary_of_iIndepFun_identDistrib {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℤ → Ω → E} (hindep : iIndepFun X μ)
    (hident : ∀ t : ℤ, IdentDistrib (X t) (X 0) μ μ) :
    IsIntStationary X μ := by
  have haem : ∀ t : ℤ, AEMeasurable (X t) μ := fun t ↦ (hident t).aemeasurable_fst
  refine ⟨haem, ?_⟩
  let Y : ℤ → Ω → E := fun t ↦ (haem t).mk (X t)
  have hY_meas : ∀ t : ℤ, Measurable (Y t) := fun t ↦ (haem t).measurable_mk
  have hXY : ∀ t : ℤ, X t =ᵐ[μ] Y t := fun t ↦ (haem t).ae_eq_mk
  have hpath_eq : (fun ω (t : ℤ) ↦ X t ω) =ᵐ[μ] fun ω (t : ℤ) ↦ Y t ω := by
    filter_upwards [ae_all_iff.mpr hXY] with ω hω using funext hω
  have hindepY : iIndepFun Y μ := iIndepFun.congr hXY hindep
  have hlaw : μ.map (fun ω (t : ℤ) ↦ X t ω) = Measure.infinitePi (fun _ : ℤ ↦ μ.map (X 0)) := by
    rw [Measure.map_congr hpath_eq]
    have hmap := (iIndepFun_iff_map_fun_eq_infinitePi_map hY_meas).mp hindepY
    have hcongr : (fun i : ℤ ↦ μ.map (Y i)) = fun _ : ℤ ↦ μ.map (X 0) :=
      funext fun t ↦ (Measure.map_congr (hXY t)).symm.trans (hident t).map_eq
    exact hmap.trans (congrArg Measure.infinitePi hcongr)
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (haem 0) MeasurableSet.univ]; simp⟩
  rw [hlaw]
  exact measurePreserving_intShift_infinitePi_const (μ.map (X 0))

end IntStationary

/-! ### Integer-set separation distance -/

section IntSetDist

/-- Separation distance $\mathrm{dist}(I, J) = \inf\{|a - b| : a \in I, b \in J\} \in
\mathbb{N}_\infty$ between two subsets of $\mathbb{Z}$ (equal to $\top$ if either subset is empty).
-/
noncomputable def intSetDist (I J : Set ℤ) : ℕ∞ :=
  ⨅ a ∈ I, ⨅ b ∈ J, ((a - b).natAbs : ℕ∞)

/-- Definitional equality for `ProbabilityTheory.intSetDist`. -/
lemma intSetDist_def (I J : Set ℤ) :
    intSetDist I J = ⨅ a ∈ I, ⨅ b ∈ J, ((a - b).natAbs : ℕ∞) := rfl

private lemma intSetDist_le_swap (I J : Set ℤ) : intSetDist I J ≤ intSetDist J I :=
  le_iInf₂ fun b hb ↦ le_iInf₂ fun a ha ↦
    (iInf₂_le a ha).trans ((iInf₂_le b hb).trans_eq (by rw [← Int.natAbs_neg, neg_sub]))

/-- Symmetry of `ProbabilityTheory.intSetDist`. -/
theorem intSetDist_comm (I J : Set ℤ) : intSetDist I J = intSetDist J I :=
  le_antisymm (intSetDist_le_swap I J) (intSetDist_le_swap J I)

/-- Galois characterization of strict separation `(m : ℕ∞) < intSetDist I J`. -/
@[simp, grind =]
theorem coe_lt_intSetDist_iff {I J : Set ℤ} {m : ℕ} :
    (m : ℕ∞) < intSetDist I J ↔ ∀ a ∈ I, ∀ b ∈ J, m < (a - b).natAbs := by
  simp only [intSetDist_def, ← ENat.add_one_le_iff (ENat.natCast_ne_top m), le_iInf_iff]
  refine forall₂_congr fun a _ ↦ forall₂_congr fun b _ ↦ ?_
  exact_mod_cast Nat.succ_le_iff

/-- Positive separation distance `0 < intSetDist I J` implies set disjointness `Disjoint I J`. -/
theorem disjoint_of_zero_lt_intSetDist {I J : Set ℤ} (h : (0 : ℕ∞) < intSetDist I J) :
    Disjoint I J := by
  rw [Set.disjoint_left]
  intro a haI haJ
  have hlt := (coe_lt_intSetDist_iff (m := 0)).mp (by simpa using h) a haI a haJ
  simp at hlt

/-- Exact separation distance between ordered nonempty integer intervals `[a₁, b₁]` and `[a₂, b₂]`
when `b₁ < a₂`. -/
theorem intSetDist_Icc_of_lt {a₁ b₁ a₂ b₂ : ℤ} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (hlt : b₁ < a₂) :
    intSetDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) = ((a₂ - b₁).natAbs : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · exact (iInf₂_le b₁ ⟨h1, le_rfl⟩).trans
      ((iInf₂_le a₂ ⟨le_rfl, h2⟩).trans_eq (by rw [← Int.natAbs_neg, neg_sub]))
  · refine le_iInf₂ fun a ha ↦ le_iInf₂ fun b hb ↦ ?_
    have hnonneg : 0 ≤ a₂ - b₁ := by linarith
    have hle : a₂ - b₁ ≤ b - a := by linarith [ha.2, hb.1]
    have hnat : (a₂ - b₁).natAbs ≤ (a - b).natAbs := by
      rw [← Int.natAbs_neg (a - b), neg_sub]
      rw [← Int.toNat_of_nonneg hnonneg, ← Int.toNat_of_nonneg (hnonneg.trans hle)]
      exact Int.toNat_le_toNat hle
    exact_mod_cast hnat

end IntSetDist

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

local instance instIsProbabilityMeasureHalfDiracBool : IsProbabilityMeasure
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
  ⟨by
    suffices (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 by simpa using this
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

/-- Positive non-vacuity witness: there exists a `[Nontrivial]` probability space carrying a
two-sided strictly stationary real-valued process with unit coordinate variance. -/
theorem exists_nontrivial_isIntStationary :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : ℤ → Ω → ℝ),
      IsIntStationary X μ ∧ Var[X 0; μ] = 1 := by
  let ν : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  let P : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ ν
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : ℤ → (ℤ → Bool) → ℝ := fun t ω ↦ f (ω t)
  have hf : Measurable f := measurable_of_finite f
  refine ⟨ℤ → Bool, inferInstance, inferInstance, P, inferInstance, X, ?_, ?_⟩
  · have hcoord : IsIntStationary (fun t (ω : ℤ → Bool) ↦ ω t) P := by
      refine ⟨fun t ↦ (measurable_pi_apply t).aemeasurable, ?_⟩
      have hid : (fun (ω : ℤ → Bool) (t : ℤ) ↦ ω t) = id := rfl
      rw [hid, Measure.map_id]
      exact measurePreserving_intShift_infinitePi_const ν
    exact hcoord.comp_measurable hf
  · have : ∀ b : Bool, IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) := fun _ ↦ ⟨by simp⟩
    have hmap : P.map (fun ω : ℤ → Bool ↦ ω 0) = ν := by
      simpa [P] using Measure.infinitePi_map_eval (fun _ : ℤ ↦ ν) (0 : ℤ)
    have hmean : ∫ ω, X 0 ω ∂P = 0 := by
      change ∫ ω, f (ω 0) ∂P = 0
      rw [← integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable, hmap,
        integral_add_measure (.of_finite) (.of_finite), integral_smul_measure,
        integral_smul_measure]
      simp [f]
    have hsq : ∀ ω : ℤ → Bool, X 0 ω ^ 2 = 1 := by
      intro ω
      cases h : ω 0 <;> simp [X, f, h]
    have hmem : MemLp (X 0) 2 P :=
      MemLp.of_bound (hf.comp (measurable_pi_apply 0)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by cases h : ω 0 <;> simp [X, f, h])
    rw [variance_eq_integral hmem.aemeasurable, hmean]
    simp [hsq]

/-- Negative witness: there exists a `[Nontrivial]` probability space carrying a measurable bounded
two-sided process that is not strictly stationary. -/
theorem exists_nontrivial_not_isIntStationary :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : ℤ → Ω → ℝ),
      (∀ t, Measurable (X t)) ∧ ¬ IsIntStationary X μ := by
  refine ⟨Bool, inferInstance, inferInstance, Measure.dirac true, inferInstance,
    fun t _ ↦ if t = 0 then 1 else 0, fun _ ↦ measurable_const, fun h ↦ ?_⟩
  have h1 := h.integral_eq 1
  simp at h1

end Witnesses

end ProbabilityTheory
