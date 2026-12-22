module

public import PaperLib.Statistics.TimeSeries.BeveridgeNelson
public import PaperLib.Statistics.TimeSeries.IntStationary

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Probability.Independence.Integration

/-!
# Berkes–Hörmann–Schauer $S$-Mixing Processes and Causal AR(1) Verification

This module develops Berkes–Hörmann–Schauer $S$-mixing for two-sided real-valued discrete-time
stochastic processes $X : \mathbb{Z} \to \Omega \to \mathbb{R}$, finite integer intervals
(`ProbabilityTheory.IsIntInterval`), measurable block post-composition and two-block separation
independence, rate-comparison permanence, causal first-order autoregressive processes
(`ProbabilityTheory.ar1Process`, `ProbabilityTheory.ar1Approx`), their almost-sure absolute
convergence, innovation recursion, strict stationarity, exact $L^2$ truncation remainder, separated
block independence, and polynomial/super-polynomial $S$-mixing rate verification, together with
positive and negative witnesses on `[Nontrivial]` probability spaces.

## Main declarations

- `ProbabilityTheory.IsIntInterval`, `ProbabilityTheory.isIntInterval_Icc`,
  `ProbabilityTheory.isIntInterval_singleton`, `ProbabilityTheory.isIntInterval_empty`: finite
  order-connected subsets of $\mathbb{Z}$ and their basic closure properties.
- `ProbabilityTheory.IsSMixingFamily`, `ProbabilityTheory.IsSMixingWith`,
  `ProbabilityTheory.IsSMixing`, `ProbabilityTheory.IsSMixingFamily.iIndepFun_comp`,
  `ProbabilityTheory.IsSMixingFamily.indepFun_pair`, `ProbabilityTheory.IsSMixingFamily.of_le`,
  `ProbabilityTheory.IsSMixingWith.of_le`: $S$-mixing predicates, block independence, and rate
  comparison permanence.
- `ProbabilityTheory.ar1Process`, `ProbabilityTheory.ar1Approx`,
  `ProbabilityTheory.ae_summable_abs_ar1Process`, `ProbabilityTheory.ar1Process_ae_eq_mul_add`,
  `ProbabilityTheory.isIntStationary_ar1Process`,
  `ProbabilityTheory.integral_ar1Process_sub_ar1Approx_sq`,
  `ProbabilityTheory.iIndepFun_ar1Approx_of_max_lt_intSetDist`,
  `ProbabilityTheory.isSMixingFamily_ar1Process`,
  `ProbabilityTheory.isSMixingWith_ar1Process_rpow`,
  `ProbabilityTheory.isBigO_ar1_sMixingDelta_rpow`: causal AR(1) stationarity, $L^2$ tail formula,
  separated block independence, and $S$-mixing rate verification.
- `ProbabilityTheory.exists_nontrivial_isSMixing_ar1`,
  `ProbabilityTheory.exists_nontrivial_isSMixing`,
  `ProbabilityTheory.exists_nontrivial_not_isSMixing`: positive and negative `[Nontrivial]`
  witnesses.

## References

* Nadezhda Gribkova, Mengqi Wang, Ričardas Zitikis, *Fundamentals of non-parametric statistical
  inference for integrated quantiles*, arXiv:2501.17722 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Finite Integer Intervals -/

section IntInterval

/-- A subset `I : Set ℤ` is a *finite integer interval* if it is finite and order-connected in
`ℤ` (`a ∈ I → b ∈ I → a ≤ c ≤ b → c ∈ I`). -/
def IsIntInterval (I : Set ℤ) : Prop := I.Finite ∧ I.OrdConnected

/-- Definitional equality for `ProbabilityTheory.IsIntInterval`. -/
lemma isIntInterval_def (I : Set ℤ) : IsIntInterval I = (I.Finite ∧ I.OrdConnected) := rfl

@[grind =]
lemma isIntInterval_iff {I : Set ℤ} : IsIntInterval I ↔ I.Finite ∧ I.OrdConnected := Iff.rfl

/-- Every `IsIntInterval` is a finite subset of `ℤ`. -/
lemma IsIntInterval.finite {I : Set ℤ} (hI : IsIntInterval I) : I.Finite := hI.1

/-- Every `IsIntInterval` is order-connected in `ℤ`. -/
lemma IsIntInterval.ordConnected {I : Set ℤ} (hI : IsIntInterval I) : I.OrdConnected := hI.2

/-- The empty subset of `ℤ` is a finite integer interval. -/
@[simp] lemma isIntInterval_empty : IsIntInterval (∅ : Set ℤ) :=
  ⟨Set.finite_empty, Set.ordConnected_empty⟩

/-- Every singleton `{a}` in `ℤ` is a finite integer interval. -/
@[simp] lemma isIntInterval_singleton (a : ℤ) : IsIntInterval ({a} : Set ℤ) :=
  ⟨Set.finite_singleton a, Set.ordConnected_singleton⟩

/-- Every closed integer interval `Set.Icc a b` is a finite integer interval. -/
@[simp] lemma isIntInterval_Icc (a b : ℤ) : IsIntInterval (Set.Icc a b) :=
  ⟨Set.finite_Icc a b, Set.ordConnected_Icc⟩

/-- Every half-open integer interval `Set.Ico a b` is a finite integer interval. -/
@[simp] lemma isIntInterval_Ico (a b : ℤ) : IsIntInterval (Set.Ico a b) :=
  ⟨Set.finite_Ico a b, Set.ordConnected_Ico⟩

/-- Every half-open integer interval `Set.Ioc a b` is a finite integer interval. -/
@[simp] lemma isIntInterval_Ioc (a b : ℤ) : IsIntInterval (Set.Ioc a b) :=
  ⟨Set.finite_Ioc a b, Set.ordConnected_Ioc⟩

/-- Every open integer interval `Set.Ioo a b` is a finite integer interval. -/
@[simp] lemma isIntInterval_Ioo (a b : ℤ) : IsIntInterval (Set.Ioo a b) :=
  ⟨Set.finite_Ioo a b, Set.ordConnected_Ioo⟩

/-- Finite integer intervals are closed under binary intersection. -/
lemma IsIntInterval.inter {I J : Set ℤ} (hI : IsIntInterval I) (hJ : IsIntInterval J) :
    IsIntInterval (I ∩ J) :=
  ⟨hI.finite.inter_of_left J, hI.ordConnected.inter hJ.ordConnected⟩

end IntInterval

/-! ### 2. Berkes–Hörmann–Schauer $S$-Mixing Processes -/

section SMixingDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An approximating family `Υ : ℕ → ℤ → Ω → ℝ` witnesses that `X : ℤ → Ω → ℝ` is $S$-mixing
under `μ` with deterministic sequences `γ δ : ℕ → ℝ` when: every `X t` and `Υ m t` (`m ≥ 1`) is
measurable, `0 ≤ γ m` and `0 ≤ δ m` (`m ≥ 1`) with `γ m → 0` and `δ m → 0`,
`μ.real {ω | γ m ≤ |X t ω - Υ m t ω|} ≤ δ m` (`m ≥ 1`), and separated approximating blocks over
finite integer intervals (`m i + m j < intSetDist (I i) (I j)`) are mutually independent. -/
def IsSMixingFamily (X : ℤ → Ω → ℝ) (μ : Measure Ω)
    (Υ : ℕ → ℤ → Ω → ℝ) (γ δ : ℕ → ℝ) : Prop :=
  (∀ t : ℤ, Measurable (X t)) ∧
    ((∀ m : ℕ, 1 ≤ m → 0 ≤ γ m) ∧ (∀ m : ℕ, 1 ≤ m → 0 ≤ δ m)) ∧
    (Tendsto γ atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0)) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ t : ℤ, Measurable (Υ m t)) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ t : ℤ, μ.real {ω | γ m ≤ |X t ω - Υ m t ω|} ≤ δ m) ∧
    (∀ (r : ℕ) (I : Fin r → Set ℤ) (m : Fin r → ℕ),
      (∀ i : Fin r, IsIntInterval (I i)) → (∀ i : Fin r, 1 ≤ m i) →
      Pairwise (fun i j ↦ ((m i + m j : ℕ) : ℕ∞) < intSetDist (I i) (I j)) →
      iIndepFun (fun i ω (t : I i) ↦ Υ (m i) t.val ω) μ)

/-- Definitional equality for `ProbabilityTheory.IsSMixingFamily`. -/
lemma isSMixingFamily_def (X : ℤ → Ω → ℝ) (μ : Measure Ω)
    (Υ : ℕ → ℤ → Ω → ℝ) (γ δ : ℕ → ℝ) :
    IsSMixingFamily X μ Υ γ δ =
      ((∀ t : ℤ, Measurable (X t)) ∧
        ((∀ m : ℕ, 1 ≤ m → 0 ≤ γ m) ∧ (∀ m : ℕ, 1 ≤ m → 0 ≤ δ m)) ∧
        (Tendsto γ atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0)) ∧
        (∀ m : ℕ, 1 ≤ m → ∀ t : ℤ, Measurable (Υ m t)) ∧
        (∀ m : ℕ, 1 ≤ m → ∀ t : ℤ, μ.real {ω | γ m ≤ |X t ω - Υ m t ω|} ≤ δ m) ∧
        (∀ (r : ℕ) (I : Fin r → Set ℤ) (m : Fin r → ℕ),
          (∀ i : Fin r, IsIntInterval (I i)) → (∀ i : Fin r, 1 ≤ m i) →
          Pairwise (fun i j ↦ ((m i + m j : ℕ) : ℕ∞) < intSetDist (I i) (I j)) →
          iIndepFun (fun i ω (t : I i) ↦ Υ (m i) t.val ω) μ)) := rfl

@[grind =] lemma isSMixingFamily_iff {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    {Υ : ℕ → ℤ → Ω → ℝ} {γ δ : ℕ → ℝ} :
    IsSMixingFamily X μ Υ γ δ ↔
      (∀ t : ℤ, Measurable (X t)) ∧
        ((∀ m : ℕ, 1 ≤ m → 0 ≤ γ m) ∧ (∀ m : ℕ, 1 ≤ m → 0 ≤ δ m)) ∧
        (Tendsto γ atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0)) ∧
        (∀ m : ℕ, 1 ≤ m → ∀ t : ℤ, Measurable (Υ m t)) ∧
        (∀ m : ℕ, 1 ≤ m → ∀ t : ℤ, μ.real {ω | γ m ≤ |X t ω - Υ m t ω|} ≤ δ m) ∧
        (∀ (r : ℕ) (I : Fin r → Set ℤ) (m : Fin r → ℕ),
          (∀ i : Fin r, IsIntInterval (I i)) → (∀ i : Fin r, 1 ≤ m i) →
          Pairwise (fun i j ↦ ((m i + m j : ℕ) : ℕ∞) < intSetDist (I i) (I j)) →
          iIndepFun (fun i ω (t : I i) ↦ Υ (m i) t.val ω) μ) := Iff.rfl

/-- `X : ℤ → Ω → ℝ` is $S$-mixing with deterministic rate pair `(γ, δ)` under `μ` if there exists
an approximating family `Υ` satisfying `ProbabilityTheory.IsSMixingFamily X μ Υ γ δ`. -/
def IsSMixingWith (X : ℤ → Ω → ℝ) (μ : Measure Ω) (γ δ : ℕ → ℝ) : Prop :=
  ∃ Υ : ℕ → ℤ → Ω → ℝ, IsSMixingFamily X μ Υ γ δ

/-- Definitional equality for `ProbabilityTheory.IsSMixingWith`. -/
lemma isSMixingWith_def (X : ℤ → Ω → ℝ) (μ : Measure Ω) (γ δ : ℕ → ℝ) :
    IsSMixingWith X μ γ δ = ∃ Υ : ℕ → ℤ → Ω → ℝ, IsSMixingFamily X μ Υ γ δ := rfl

@[simp, grind =] lemma isSMixingWith_iff {X : ℤ → Ω → ℝ} {μ : Measure Ω} {γ δ : ℕ → ℝ} :
    IsSMixingWith X μ γ δ ↔ ∃ Υ : ℕ → ℤ → Ω → ℝ, IsSMixingFamily X μ Υ γ δ := Iff.rfl

/-- `X : ℤ → Ω → ℝ` is $S$-mixing under `μ` if it is $S$-mixing with respect to some rate pair
`(γ, δ)`. -/
def IsSMixing (X : ℤ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∃ γ δ : ℕ → ℝ, IsSMixingWith X μ γ δ

/-- Definitional equality for `ProbabilityTheory.IsSMixing`. -/
lemma isSMixing_def (X : ℤ → Ω → ℝ) (μ : Measure Ω) :
    IsSMixing X μ = ∃ γ δ : ℕ → ℝ, IsSMixingWith X μ γ δ := rfl

@[simp, grind =] lemma isSMixing_iff {X : ℤ → Ω → ℝ} {μ : Measure Ω} :
    IsSMixing X μ ↔ ∃ γ δ : ℕ → ℝ, IsSMixingWith X μ γ δ := Iff.rfl

/-- Any `IsSMixingFamily` witness yields `IsSMixingWith` at the same rates. -/
lemma IsSMixingFamily.isSMixingWith {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    {Υ : ℕ → ℤ → Ω → ℝ} {γ δ : ℕ → ℝ} (h : IsSMixingFamily X μ Υ γ δ) :
    IsSMixingWith X μ γ δ := ⟨Υ, h⟩

/-- Any `IsSMixingWith` witness yields `IsSMixing`. -/
lemma IsSMixingWith.isSMixing {X : ℤ → Ω → ℝ} {μ : Measure Ω} {γ δ : ℕ → ℝ}
    (h : IsSMixingWith X μ γ δ) : IsSMixing X μ := ⟨γ, δ, h⟩

/-- Any `IsSMixingFamily` witness yields `IsSMixing`. -/
lemma IsSMixingFamily.isSMixing {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    {Υ : ℕ → ℤ → Ω → ℝ} {γ δ : ℕ → ℝ} (h : IsSMixingFamily X μ Υ γ δ) :
    IsSMixing X μ := h.isSMixingWith.isSMixing

section Accessors

variable {X : ℤ → Ω → ℝ} {μ : Measure Ω} {Υ : ℕ → ℤ → Ω → ℝ} {γ δ : ℕ → ℝ}

/-- Every coordinate `X t` of an `IsSMixingFamily` process is measurable. -/
lemma IsSMixingFamily.measurable_process (h : IsSMixingFamily X μ Υ γ δ) (t : ℤ) :
    Measurable (X t) := h.1 t

/-- Nonnegativity of `γ m` for `1 ≤ m`. -/
lemma IsSMixingFamily.gamma_nonneg (h : IsSMixingFamily X μ Υ γ δ) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ γ m := h.2.1.1 m hm

/-- Nonnegativity of `δ m` for `1 ≤ m`. -/
lemma IsSMixingFamily.delta_nonneg (h : IsSMixingFamily X μ Υ γ δ) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ δ m := h.2.1.2 m hm

/-- Convergence `γ m → 0` as `m → ∞`. -/
lemma IsSMixingFamily.tendsto_gamma (h : IsSMixingFamily X μ Υ γ δ) :
    Tendsto γ atTop (𝓝 0) := h.2.2.1.1

/-- Convergence `δ m → 0` as `m → ∞`. -/
lemma IsSMixingFamily.tendsto_delta (h : IsSMixingFamily X μ Υ γ δ) :
    Tendsto δ atTop (𝓝 0) := h.2.2.1.2

/-- Every approximating variable `Υ m t` (`1 ≤ m`) is measurable. -/
lemma IsSMixingFamily.measurable_approx (h : IsSMixingFamily X μ Υ γ δ) {m : ℕ} (hm : 1 ≤ m)
    (t : ℤ) : Measurable (Υ m t) := h.2.2.2.1 m hm t

/-- Tail-probability bound `μ.real {ω | γ m ≤ |X t ω - Υ m t ω|} ≤ δ m` for `1 ≤ m`. -/
lemma IsSMixingFamily.measureReal_sub_ge_le (h : IsSMixingFamily X μ Υ γ δ) {m : ℕ} (hm : 1 ≤ m)
    (t : ℤ) : μ.real {ω | γ m ≤ |X t ω - Υ m t ω|} ≤ δ m := h.2.2.2.2.1 m hm t

/-- Mutual independence of separated approximating block vectors. -/
lemma IsSMixingFamily.iIndepFun_blocks (h : IsSMixingFamily X μ Υ γ δ) {r : ℕ}
    (I : Fin r → Set ℤ) (m : Fin r → ℕ) (hI : ∀ i : Fin r, IsIntInterval (I i))
    (hm : ∀ i : Fin r, 1 ≤ m i)
    (hsep : Pairwise (fun i j ↦ ((m i + m j : ℕ) : ℕ∞) < intSetDist (I i) (I j))) :
    iIndepFun (fun i ω (t : I i) ↦ Υ (m i) t.val ω) μ :=
  h.2.2.2.2.2 r I m hI hm hsep

/-- Post-composing separated approximating block vectors with measurable maps
`g i : (I i → ℝ) → E i` preserves mutual independence under `μ`. -/
theorem IsSMixingFamily.iIndepFun_comp {r : ℕ} {E : Fin r → Type*}
    [∀ i, MeasurableSpace (E i)] (h : IsSMixingFamily X μ Υ γ δ)
    (I : Fin r → Set ℤ) (m : Fin r → ℕ) (hI : ∀ i : Fin r, IsIntInterval (I i))
    (hm : ∀ i : Fin r, 1 ≤ m i)
    (hsep : Pairwise (fun i j ↦ ((m i + m j : ℕ) : ℕ∞) < intSetDist (I i) (I j)))
    (g : ∀ i : Fin r, (I i → ℝ) → E i) (hg : ∀ i : Fin r, Measurable (g i)) :
    iIndepFun (fun i ω ↦ g i (fun t : I i ↦ Υ (m i) t.val ω)) μ :=
  (h.iIndepFun_blocks I m hI hm hsep).comp g hg

/-- Two-block independence specialization: if `I₁` and `I₂` are finite integer intervals and
`1 ≤ m₁`, `1 ≤ m₂` satisfy `((m₁ + m₂ : ℕ) : ℕ∞) < intSetDist I₁ I₂`, then the block vectors
`ω ↦ (t : I₁) ↦ Υ m₁ t.1 ω` and `ω ↦ (t : I₂) ↦ Υ m₂ t.1 ω` are independent under `μ`. -/
theorem IsSMixingFamily.indepFun_pair (h : IsSMixingFamily X μ Υ γ δ)
    {I₁ I₂ : Set ℤ} (hI₁ : IsIntInterval I₁) (hI₂ : IsIntInterval I₂)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hsep : ((m₁ + m₂ : ℕ) : ℕ∞) < intSetDist I₁ I₂) :
    IndepFun (fun ω (t : I₁) ↦ Υ m₁ t.val ω) (fun ω (t : I₂) ↦ Υ m₂ t.val ω) μ := by
  let I : Fin 2 → Set ℤ := fun i ↦ if i.val = 0 then I₁ else I₂
  let m : Fin 2 → ℕ := fun i ↦ if i.val = 0 then m₁ else m₂
  have hI : ∀ i : Fin 2, IsIntInterval (I i) := fun i ↦ by fin_cases i <;> assumption
  have hm : ∀ i : Fin 2, 1 ≤ m i := fun i ↦ by fin_cases i <;> assumption
  have hdist : Pairwise (fun i j ↦ ((m i + m j : ℕ) : ℕ∞) < intSetDist (I i) (I j)) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hsep
    · change ((m₂ + m₁ : ℕ) : ℕ∞) < intSetDist I₂ I₁
      rwa [add_comm m₂ m₁, intSetDist_comm I₂ I₁]
    · exact (hij rfl).elim
  exact (h.iIndepFun_blocks I m hI hm hdist).indepFun (show (0 : Fin 2) ≠ 1 by decide)

/-- Single-coordinate independence specialization: if `1 ≤ m₁`, `1 ≤ m₂`, and
`m₁ + m₂ < (s - t).natAbs`, then `Υ m₁ s` and `Υ m₂ t` are independent under `μ`. -/
theorem IsSMixingFamily.indepFun_coord (h : IsSMixingFamily X μ Υ γ δ)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {s t : ℤ}
    (hsep : m₁ + m₂ < (s - t).natAbs) :
    IndepFun (Υ m₁ s) (Υ m₂ t) μ := by
  have hdist : ((m₁ + m₂ : ℕ) : ℕ∞) < intSetDist {s} {t} := by
    rw [coe_lt_intSetDist_iff]; intro a ha b hb
    rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; exact hsep
  exact (h.indepFun_pair (isIntInterval_singleton s) (isIntInterval_singleton t) hm₁ hm₂ hdist).comp
    (measurable_pi_apply (⟨s, Set.mem_singleton s⟩ : ({s} : Set ℤ)))
    (measurable_pi_apply (⟨t, Set.mem_singleton t⟩ : ({t} : Set ℤ)))

/-- Monotonicity of `IsSMixingFamily` in the rate sequences `(γ, δ)`: enlarging `γ` and `δ` while
maintaining convergence to `0` preserves `IsSMixingFamily` on any `[IsFiniteMeasure μ]` space. -/
theorem IsSMixingFamily.of_le [IsFiniteMeasure μ] (h : IsSMixingFamily X μ Υ γ δ)
    {γ' δ' : ℕ → ℝ} (hγ : ∀ m : ℕ, 1 ≤ m → γ m ≤ γ' m) (hδ : ∀ m : ℕ, 1 ≤ m → δ m ≤ δ' m)
    (htγ : Tendsto γ' atTop (𝓝 0)) (htδ : Tendsto δ' atTop (𝓝 0)) :
    IsSMixingFamily X μ Υ γ' δ' :=
  ⟨h.measurable_process,
    ⟨fun m hm ↦ (h.gamma_nonneg hm).trans (hγ m hm),
      fun m hm ↦ (h.delta_nonneg hm).trans (hδ m hm)⟩,
    ⟨htγ, htδ⟩, fun m hm t ↦ h.measurable_approx hm t,
    fun m hm t ↦ (measureReal_mono fun _ hω ↦ (hγ m hm).trans hω).trans
      ((h.measureReal_sub_ge_le hm t).trans (hδ m hm)),
    h.2.2.2.2.2⟩

/-- Monotonicity of `IsSMixingWith` in the rate sequences `(γ, δ)` on a finite-measure space. -/
theorem IsSMixingWith.of_le [IsFiniteMeasure μ] (h : IsSMixingWith X μ γ δ)
    {γ' δ' : ℕ → ℝ} (hγ : ∀ m : ℕ, 1 ≤ m → γ m ≤ γ' m) (hδ : ∀ m : ℕ, 1 ≤ m → δ m ≤ δ' m)
    (htγ : Tendsto γ' atTop (𝓝 0)) (htδ : Tendsto δ' atTop (𝓝 0)) :
    IsSMixingWith X μ γ' δ' :=
  let ⟨Υ, hΥ⟩ := h; ⟨Υ, hΥ.of_le hγ hδ htγ htδ⟩

end Accessors

end SMixingDefs

/-! ### 3. Causal AR(1) Process and $S$-Mixing Verification -/

section CausalAR1

/-- Causal autoregressive process of order $1$:
$X_t(\omega) = \sum_{k = 0}^{\infty} \varphi^k \varepsilon_{t - k}(\omega)$. -/
noncomputable def ar1Process {Ω : Type*} (φ : ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  ∑' k : ℕ, φ ^ k * ε (t - (k : ℤ)) ω

/-- Definitional equality for `ProbabilityTheory.ar1Process`. -/
lemma ar1Process_def {Ω : Type*} (φ : ℝ) (ε : ℤ → Ω → ℝ) :
    ar1Process φ ε = fun t ω ↦ ∑' k : ℕ, φ ^ k * ε (t - (k : ℤ)) ω := rfl

@[simp, grind =] lemma ar1Process_apply {Ω : Type*} (φ : ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    ar1Process φ ε t ω = ∑' k : ℕ, φ ^ k * ε (t - (k : ℤ)) ω := rfl

/-- Identification of `ar1Process` with `causalLinearProcess (fun k ↦ φ ^ k) ε`. -/
lemma ar1Process_eq_causalLinearProcess {Ω : Type*} (φ : ℝ) (ε : ℤ → Ω → ℝ) :
    ar1Process φ ε = causalLinearProcess (fun k : ℕ ↦ φ ^ k) ε := rfl

/-- Order-$m$ causal AR(1) truncation:
$\Upsilon_t^{(m)}(\omega) = \sum_{k = 0}^{m} \varphi^k \varepsilon_{t - k}(\omega)$. -/
def ar1Approx {Ω : Type*} (φ : ℝ) (ε : ℤ → Ω → ℝ) (m : ℕ) (t : ℤ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), φ ^ k * ε (t - (k : ℤ)) ω

/-- Definitional equality for `ProbabilityTheory.ar1Approx`. -/
lemma ar1Approx_def {Ω : Type*} (φ : ℝ) (ε : ℤ → Ω → ℝ) :
    ar1Approx φ ε = fun m t ω ↦ ∑ k ∈ Finset.range (m + 1), φ ^ k * ε (t - (k : ℤ)) ω := rfl

@[simp, grind =] lemma ar1Approx_apply {Ω : Type*} (φ : ℝ) (ε : ℤ → Ω → ℝ) (m : ℕ) (t : ℤ) (ω : Ω) :
    ar1Approx φ ε m t ω = ∑ k ∈ Finset.range (m + 1), φ ^ k * ε (t - (k : ℤ)) ω := rfl

section MeasurabilityAndStationarity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Every coordinate `ar1Process φ ε t` is measurable whenever every innovation `ε s` is
measurable. -/
theorem measurable_ar1Process {φ : ℝ} {ε : ℤ → Ω → ℝ} (hmeas : ∀ s : ℤ, Measurable (ε s))
    (t : ℤ) : Measurable (ar1Process φ ε t) :=
  Measurable.tsum fun k ↦ measurable_const.mul (hmeas (t - (k : ℤ)))

/-- Every truncated approximation `ar1Approx φ ε m t` is measurable whenever every innovation `ε s`
is measurable. -/
theorem measurable_ar1Approx {φ : ℝ} {ε : ℤ → Ω → ℝ} (hmeas : ∀ s : ℤ, Measurable (ε s))
    (m : ℕ) (t : ℤ) : Measurable (ar1Approx φ ε m t) :=
  Finset.measurable_fun_sum (Finset.range (m + 1)) fun k _ ↦
    measurable_const.mul (hmeas (t - (k : ℤ)))

private lemma isWhiteNoise_of_iid_centered {ε : ℤ → Ω → ℝ}
    (hindep : iIndepFun ε μ) (hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) μ μ)
    (hmean0 : ∫ ω, ε 0 ω ∂μ = 0) (hmem0 : MemLp (ε 0) 2 μ) :
    IsWhiteNoise ε (Var[ε 0; μ]) μ :=
  have hmem : ∀ t : ℤ, MemLp (ε t) 2 μ := fun t ↦ (hident t).memLp_iff.mpr hmem0
  ⟨hmem, fun t ↦ (hident t).integral_eq.trans hmean0, fun t ↦ (hident t).variance_eq,
    fun t s hts ↦ (hindep.indepFun hts).covariance_eq_zero (hmem t) (hmem s)⟩

/-- For i.i.d. innovations `ε` with `∫ ε 0 = 0`, `MemLp (ε 0) 2 μ`, and `|φ| < 1`, the causal AR(1)
series `∑' k, φ ^ k * ε (t - k) ω` converges absolutely `μ`-almost surely at every `t : ℤ`. -/
theorem ae_summable_abs_ar1Process [IsProbabilityMeasure μ] {φ : ℝ} (hφ : |φ| < 1)
    {ε : ℤ → Ω → ℝ} (hindep : iIndepFun ε μ) (hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) μ μ)
    (hmean0 : ∫ ω, ε 0 ω ∂μ = 0) (hmem0 : MemLp (ε 0) 2 μ) (t : ℤ) :
    ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ |φ ^ k * ε (t - (k : ℤ)) ω|) := by
  have hsumm : Summable (fun k : ℕ ↦ |φ ^ k|) := by
    simpa only [abs_pow] using summable_geometric_of_lt_one (abs_nonneg φ) hφ
  exact (isWhiteNoise_of_iid_centered hindep hident hmean0 hmem0).ae_summable_abs_mul_lag hsumm t

/-- Every coordinate `ar1Process φ ε t` belongs to $L^2(\mu)$ under centered $L^2$ i.i.d.
innovations and `|φ| < 1`. -/
theorem memLp_ar1Process [IsProbabilityMeasure μ] {φ : ℝ} (hφ : |φ| < 1)
    {ε : ℤ → Ω → ℝ} (hindep : iIndepFun ε μ) (hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) μ μ)
    (hmean0 : ∫ ω, ε 0 ω ∂μ = 0) (hmem0 : MemLp (ε 0) 2 μ) (t : ℤ) :
    MemLp (ar1Process φ ε t) 2 μ := by
  have hsumm : Summable (fun k : ℕ ↦ |φ ^ k|) := by
    simpa only [abs_pow] using summable_geometric_of_lt_one (abs_nonneg φ) hφ
  exact (isWhiteNoise_of_iid_centered hindep hident hmean0 hmem0).memLp_causalLinearProcess hsumm t

/-- Almost-sure autoregressive recursion `ar1Process φ ε t =ᵐ[μ] φ * ar1Process φ ε (t - 1) + ε t`
for `|φ| < 1` and centered $L^2$ i.i.d. innovations. -/
theorem ar1Process_ae_eq_mul_add [IsProbabilityMeasure μ] {φ : ℝ} (hφ : |φ| < 1)
    {ε : ℤ → Ω → ℝ} (hindep : iIndepFun ε μ) (hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) μ μ)
    (hmean0 : ∫ ω, ε 0 ω ∂μ = 0) (hmem0 : MemLp (ε 0) 2 μ) (t : ℤ) :
    ar1Process φ ε t =ᵐ[μ] fun ω ↦ φ * ar1Process φ ε (t - 1) ω + ε t ω := by
  filter_upwards [ae_summable_abs_ar1Process hφ hindep hident hmean0 hmem0 t] with ω ht
  rw [ar1Process_apply, ar1Process_apply, ht.of_abs.tsum_eq_zero_add]
  simp only [pow_zero, Nat.cast_zero, sub_zero, one_mul]
  have hshift : (∑' k : ℕ, φ ^ (k + 1) * ε (t - ((k + 1 : ℕ) : ℤ)) ω) =
      φ * ∑' k : ℕ, φ ^ k * ε (t - 1 - (k : ℤ)) ω := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    rw [show t - ((k + 1 : ℕ) : ℤ) = t - 1 - (k : ℤ) by push_cast; ring, pow_succ', mul_assoc]
  rw [hshift, add_comm]

/-- Two-sided strict stationarity of `ar1Process φ ε` driven by measurable i.i.d. innovations. -/
theorem isIntStationary_ar1Process [IsProbabilityMeasure μ] {φ : ℝ}
    {ε : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, Measurable (ε t)) (hindep : iIndepFun ε μ)
    (hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) μ μ) :
    IsIntStationary (ar1Process φ ε) μ := by
  let F : (ℤ → ℝ) → (ℤ → ℝ) := fun x t ↦ ∑' k : ℕ, φ ^ k * x (t - (k : ℤ))
  have hF_meas : Measurable F := Measurable.of_eval fun t ↦
    Measurable.tsum fun k ↦ measurable_const.mul (measurable_pi_apply (t - (k : ℤ)))
  have hstat_ε : IsIntStationary ε μ := isIntStationary_of_iIndepFun_identDistrib hindep hident
  have hcomm : intShift ℝ ∘ F = F ∘ intShift ℝ := by
    ext x t; simp only [Function.comp_apply, intShift_apply, F]
    exact tsum_congr fun k ↦ by congr 2; ring
  have hpath : (fun ω (t : ℤ) ↦ ar1Process φ ε t ω) = F ∘ fun ω (t : ℤ) ↦ ε t ω := rfl
  refine ⟨fun t ↦ (measurable_ar1Process hmeas t).aemeasurable, measurable_intShift, ?_⟩
  rw [hpath, ← AEMeasurable.map_map_of_aemeasurable hF_meas.aemeasurable hstat_ε.aemeasurable_path,
    Measure.map_map measurable_intShift hF_meas, hcomm,
    ← Measure.map_map hF_meas measurable_intShift, hstat_ε.measurePreserving_intShift.map_eq]

/-- Exact $L^2(\mu)$ truncation-error formula
$\mathbb{E}[(X_t - \Upsilon_t^{(m)})^2] = \varphi^{2(m + 1)} \mathrm{Var}(\varepsilon_0) /
(1 - \varphi^2)$ for the causal AR(1) process with $|\varphi| < 1$. -/
theorem integral_ar1Process_sub_ar1Approx_sq [IsProbabilityMeasure μ] {φ : ℝ} (hφ : |φ| < 1)
    {ε : ℤ → Ω → ℝ} (hindep : iIndepFun ε μ) (hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) μ μ)
    (hmean0 : ∫ ω, ε 0 ω ∂μ = 0) (hmem0 : MemLp (ε 0) 2 μ) (m : ℕ) (t : ℤ) :
    ∫ ω, (ar1Process φ ε t ω - ar1Approx φ ε m t ω) ^ 2 ∂μ =
      φ ^ (2 * (m + 1)) * Var[ε 0; μ] / (1 - φ ^ 2) := by
  have hwn := isWhiteNoise_of_iid_centered hindep hident hmean0 hmem0
  have hsumm : Summable (fun k : ℕ ↦ |φ ^ k|) := by
    simpa only [abs_pow] using summable_geometric_of_lt_one (abs_nonneg φ) hφ
  let c : ℕ → ℝ := fun k ↦ if m + 1 ≤ k then φ ^ k else 0
  have hc_summ : Summable (fun k : ℕ ↦ |c k|) := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun k ↦ by dsimp only [c]; split_ifs <;> simp) hsumm
  have hae : (fun ω ↦ (ar1Process φ ε t ω - ar1Approx φ ε m t ω) ^ 2) =ᵐ[μ]
      fun ω ↦ (causalLinearProcess c ε t ω) ^ 2 := by
    filter_upwards [ae_summable_abs_ar1Process hφ hindep hident hmean0 hmem0 t] with ω hω
    have hc_ω : Summable (fun k : ℕ ↦ c k * ε (t - (k : ℤ)) ω) :=
      (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ by
        dsimp only [c]; split_ifs
        · exact le_rfl
        · simpa only [zero_mul, abs_zero] using abs_nonneg (φ ^ k * ε (t - (k : ℤ)) ω)) hω).of_abs
    have hinit : ∑ k ∈ Finset.range (m + 1), c k * ε (t - (k : ℤ)) ω = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hlt : ¬ m + 1 ≤ k := by rw [Finset.mem_range] at hk; omega
        rw [show c k = 0 from ite_eq_right_iff.mpr fun hle ↦ (hlt hle).elim, zero_mul]
    congr 1
    rw [ar1Process_apply, ar1Approx_apply, ← hω.of_abs.sum_add_tsum_nat_add (m + 1),
      add_sub_cancel_left, causalLinearProcess_apply, ← hc_ω.sum_add_tsum_nat_add (m + 1),
      hinit, zero_add]
    exact tsum_congr fun k ↦ by
      rw [show c (k + (m + 1)) = φ ^ (k + (m + 1)) from
        ite_eq_left_iff.mpr fun hlt ↦ (hlt (by omega)).elim]
  rw [integral_congr_ae hae, hwn.integral_causalLinearProcess_sq_eq hc_summ t]
  have hφ2 : φ ^ 2 < 1 := by simpa only [sq_abs] using pow_lt_one₀ (abs_nonneg φ) hφ two_ne_zero
  have hc2_summ : Summable (fun k : ℕ ↦ (c k) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      dsimp only [c]; split_ifs
      · exact le_of_eq (pow_right_comm φ k 2)
      · simpa using pow_nonneg (sq_nonneg φ) k) (summable_geometric_of_lt_one (sq_nonneg φ) hφ2)
  have hzero : ∑ k ∈ Finset.range (m + 1), (c k) ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hlt : ¬ m + 1 ≤ k := by rw [Finset.mem_range] at hk; omega
      rw [show c k = 0 from ite_eq_right_iff.mpr fun hle ↦ (hlt hle).elim, sq, zero_mul]
  have htsum_c2 : (∑' k : ℕ, (c k) ^ 2) = φ ^ (2 * (m + 1)) / (1 - φ ^ 2) := by
    rw [← hc2_summ.sum_add_tsum_nat_add (m + 1), hzero, zero_add]
    have hshift : (fun k : ℕ ↦ (c (k + (m + 1))) ^ 2) =
        fun k : ℕ ↦ φ ^ (2 * (m + 1)) * (φ ^ 2) ^ k := funext fun k ↦ by
      rw [show c (k + (m + 1)) = φ ^ (k + (m + 1)) from
        ite_eq_left_iff.mpr fun hlt ↦ (hlt (by omega)).elim, ← pow_mul, ← pow_mul]; ring_nf
    rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg φ) hφ2, div_eq_mul_inv]
  rw [htsum_c2]; ring

end MeasurabilityAndStationarity

section BlockIndependenceAndSMixing

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Mutual independence of causal AR(1) block approximations `ar1Approx φ ε (m i)` across finite
integer intervals `I : Fin r → Set ℤ` whenever
`((max (m i) (m j) : ℕ) : ℕ∞) < intSetDist (I i) (I j)` for all `i ≠ j`. -/
theorem iIndepFun_ar1Approx_of_max_lt_intSetDist [IsProbabilityMeasure μ] (φ : ℝ)
    {ε : ℤ → Ω → ℝ} (hmeas : ∀ s : ℤ, Measurable (ε s)) (hindep : iIndepFun ε μ)
    {r : ℕ} (I : Fin r → Set ℤ) (m : Fin r → ℕ) (hI : ∀ i : Fin r, IsIntInterval (I i))
    (hsep : Pairwise (fun i j ↦ ((max (m i) (m j) : ℕ) : ℕ∞) < intSetDist (I i) (I j))) :
    iIndepFun (fun i ω (t : I i) ↦ ar1Approx φ ε (m i) t.val ω) μ := by
  let J : Fin r → Finset ℤ := fun i ↦
    (hI i).finite.toFinset.biUnion fun t ↦ Finset.Icc (t - (m i : ℤ)) t
  have hdisj : Pairwise (Disjoint on J) := by
    intro i j hij; rw [Function.onFun, Finset.disjoint_left]; intro u hui huj
    rw [Finset.mem_biUnion] at hui huj; obtain ⟨s, hs, hus⟩ := hui; obtain ⟨t, ht, hut⟩ := huj
    rw [Finset.mem_Icc] at hus hut
    have hlt : max (m i) (m j) < (s - t).natAbs :=
      (coe_lt_intSetDist_iff.mp (hsep hij)) s ((hI i).finite.mem_toFinset.mp hs)
        t ((hI j).finite.mem_toFinset.mp ht)
    have hmi : (m i : ℤ) ≤ (max (m i) (m j) : ℤ) := by exact_mod_cast le_max_left (m i) (m j)
    have hmj : (m j : ℤ) ≤ (max (m i) (m j) : ℤ) := by exact_mod_cast le_max_right (m i) (m j)
    have habs : |s - t| ≤ (max (m i) (m j) : ℤ) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hle_nat : (s - t).natAbs ≤ max (m i) (m j) := by
      exact_mod_cast (Int.natCast_natAbs (s - t) ▸ habs)
    omega
  have hindJ := hindep.finsets_comp (fun s ↦ (hmeas s).aemeasurable) J hdisj
  have hmem_J : ∀ (i : Fin r) (t : I i) (k : ℕ), k ∈ Finset.range (m i + 1) →
      t.val - (k : ℤ) ∈ J i := fun i t k hk ↦ by
    rw [Finset.mem_biUnion]
    refine ⟨t.val, (hI i).finite.mem_toFinset.mpr t.property, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · have hk' : (k : ℤ) ≤ (m i : ℤ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      linarith
    · linarith [Nat.cast_nonneg (α := ℤ) k]
  let g : ∀ i : Fin r, (J i → ℝ) → (I i → ℝ) := fun i v t ↦
    ∑ k ∈ (Finset.range (m i +
        1)).attach, φ ^ k.val * v ⟨t.val - (k.val : ℤ), hmem_J i t k.val k.property⟩
  have hg_meas : ∀ i : Fin r, Measurable (g i) := fun i ↦ measurable_pi_iff.mpr fun t ↦
    Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (measurable_pi_apply (⟨t.val -
          (k.val : ℤ), hmem_J i t k.val k.property⟩ : J i))
  have hcomp : (fun i ω (t : I i) ↦ ar1Approx φ ε (m i) t.val ω) =
      fun i ↦ g i ∘ (fun ω (s : J i) ↦ ε s.val ω) := funext fun i ↦ funext fun ω ↦ funext fun t ↦
    (Finset.sum_attach (Finset.range (m i + 1)) (fun k ↦ φ ^ k * ε (t.val - (k : ℤ)) ω)).symm
  rw [hcomp]; exact hindJ.comp g hg_meas

/-- **Causal AR(1) $S$-mixing verification**: for measurable i.i.d. innovations `ε : ℤ → Ω → ℝ`
with `∫ ε 0 = 0`, `MemLp (ε 0) 2 μ`, and `|φ| < 1`, and for any positive sequence `γ : ℕ → ℝ`
(`1 ≤ m → 0 < γ m`) with `γ m → 0` and `φ ^ (2 * (m + 1)) / γ m ^ 2 → 0`, `ar1Process φ ε` is
`IsSMixingFamily` with `ar1Approx φ ε`, threshold `γ`, and tail rate
`δ m = φ ^ (2 * (m + 1)) / γ m ^ 2 * (Var[ε 0; μ] / (1 - φ ^ 2))`. -/
theorem isSMixingFamily_ar1Process [IsProbabilityMeasure μ] {φ : ℝ} (hφ : |φ| < 1)
    {ε : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, Measurable (ε t)) (hindep : iIndepFun ε μ)
    (hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) μ μ)
    (hmean0 : ∫ ω, ε 0 ω ∂μ = 0) (hmem0 : MemLp (ε 0) 2 μ)
    {γ : ℕ → ℝ} (hγ_pos : ∀ m : ℕ, 1 ≤ m → 0 < γ m) (hγ_lim : Tendsto γ atTop (𝓝 0))
    (hratio_lim : Tendsto (fun m : ℕ ↦ φ ^ (2 * (m + 1)) / γ m ^ 2) atTop (𝓝 0)) :
    IsSMixingFamily (ar1Process φ ε) μ (ar1Approx φ ε) γ
      (fun m ↦ φ ^ (2 * (m + 1)) / γ m ^ 2 * (Var[ε 0; μ] / (1 - φ ^ 2))) := by
  have h1mφ2 : 0 < 1 - φ ^ 2 := by
    have hsq : φ ^ 2 < 1 := by simpa only [sq_abs] using pow_lt_one₀ (abs_nonneg φ) hφ two_ne_zero
    linarith
  have hφ_even_nn : ∀ m : ℕ, 0 ≤ φ ^ (2 * (m + 1)) := fun m ↦ by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg φ) (m + 1)
  have hconst_nn : 0 ≤ Var[ε 0; μ] / (1 - φ ^ 2) := div_nonneg (variance_nonneg (ε 0) μ) h1mφ2.le
  refine ⟨measurable_ar1Process hmeas,
    ⟨fun m hm ↦ (hγ_pos m hm).le,
      fun m _ ↦ mul_nonneg (div_nonneg (hφ_even_nn m) (sq_nonneg (γ m))) hconst_nn⟩,
    ⟨hγ_lim, by simpa only [zero_mul] using hratio_lim.mul_const (Var[ε 0; μ] / (1 - φ ^ 2))⟩,
    fun m _ t ↦ measurable_ar1Approx hmeas m t, fun m hm t ↦ ?_, fun r I m hI _ hsep ↦ ?_⟩
  · have hγm2 : 0 < γ m ^ 2 := sq_pos_of_pos (hγ_pos m hm)
    let D : Ω → ℝ := fun ω ↦ ar1Process φ ε t ω - ar1Approx φ ε m t ω
    have hD_mem2 : MemLp D 2 μ := by
      refine (memLp_ar1Process hφ hindep hident hmean0 hmem0 t).sub ?_
      rw [show ar1Approx φ ε m t = ∑ k ∈ Finset.range (m + 1),
          fun ω ↦ φ ^ k * ε (t - (k : ℤ)) ω by ext ω; simp [ar1Approx_apply]]
      exact memLp_finsetSum' (Finset.range (m + 1)) fun k _ ↦
        ((hident (t - (k : ℤ))).memLp_iff.mpr hmem0).const_mul (φ ^ k)
    have hset_eq : {ω | γ m ≤ |D ω|} = {ω | γ m ^ 2 ≤ (D ω) ^ 2} := by
      ext ω; simp only [Set.mem_ofPred_eq]; rw [← sq_abs (D ω)]
      exact ⟨fun h ↦ pow_le_pow_left₀ (hγ_pos m hm).le h 2,
        fun h ↦ le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg _) h⟩
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (f := fun ω ↦ (D ω) ^ 2) (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hD_mem2.integrable_sq (γ m ^ 2)
    rw [← hset_eq,
      integral_ar1Process_sub_ar1Approx_sq hφ hindep hident hmean0 hmem0 m t] at hmarkov
    have hdiv : μ.real {ω | γ m ≤ |D ω|} ≤
        (φ ^ (2 * (m + 1)) * Var[ε 0; μ] / (1 - φ ^ 2)) / γ m ^ 2 :=
      (le_div_iff₀' hγm2).mpr hmarkov
    exact hdiv.trans_eq (by ring)
  · refine iIndepFun_ar1Approx_of_max_lt_intSetDist φ hmeas hindep I m hI fun i j hij ↦ ?_
    have hle : ((max (m i) (m j) : ℕ) : ℕ∞) ≤ ((m i + m j : ℕ) : ℕ∞) := by
      exact_mod_cast max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    exact hle.trans_lt (hsep hij)

/-- Super-polynomial decay of the causal AR(1) $S$-mixing tail rate under polynomial thresholds
`γ m = (m : ℝ) ^ (-a)`: for `|φ| < 1`, any `a : ℝ`, any constant `C : ℝ`, and every `A : ℝ`,
`φ ^ (2 * (m + 1)) / ((m : ℝ) ^ (-a)) ^ 2 * C =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)`. -/
theorem isBigO_ar1_sMixingDelta_rpow {φ : ℝ} (hφ : |φ| < 1) (a C A : ℝ) :
    (fun m : ℕ ↦ φ ^ (2 * (m + 1)) / ((m : ℝ) ^ (-a)) ^ 2 * C) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ (-A) := by
  by_cases hφ0 : φ = 0
  · subst hφ0; refine Asymptotics.IsBigO.of_bound 0 (Eventually.of_forall fun m ↦ ?_)
    simp [zero_pow (by omega : 2 * (m + 1) ≠ 0)]
  · have hφ2_pos : 0 < φ ^ 2 := sq_pos_of_ne_zero hφ0
    have hφ2_lt : φ ^ 2 < 1 := by
      simpa only [sq_abs] using pow_lt_one₀ (abs_nonneg φ) hφ two_ne_zero
    have hlog_pos : 0 < -Real.log (φ ^ 2) := neg_pos.mpr (Real.log_neg hφ2_pos hφ2_lt)
    have hlo_nat : (fun m : ℕ ↦ Real.exp (-(-Real.log (φ ^ 2)) * (m : ℝ))) =o[atTop]
        fun m : ℕ ↦ (m : ℝ) ^ (-(2 * a + A)) :=
      (isLittleO_exp_neg_mul_rpow_atTop hlog_pos (-(2 * a + A))).comp_tendsto
        tendsto_natCast_atTop_atTop
    rw [show (fun m : ℕ ↦ Real.exp (-(-Real.log (φ ^ 2)) * (m : ℝ))) = fun m : ℕ ↦ (φ ^ 2) ^ m from
      funext fun m ↦ by rw [neg_neg, ← Real.rpow_def_of_pos hφ2_pos, Real.rpow_natCast]] at hlo_nat
    refine ((hlo_nat.const_mul_left (φ ^ 2 * C)).isBigO.mul
      (Asymptotics.isBigO_refl (fun m : ℕ ↦ (m : ℝ) ^ (2 * a)) atTop)).congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hrpow_sq : (((m : ℝ) ^ (-a)) ^ 2)⁻¹ = (m : ℝ) ^ (2 * a) := by
        rw [← Real.rpow_natCast ((m : ℝ) ^ (-a)) 2, ← Real.rpow_mul hm_pos.le,
          ← Real.rpow_neg hm_pos.le]; congr 1; push_cast; ring
      calc φ ^ 2 * C * (φ ^ 2) ^ m * (m : ℝ) ^ (2 * a)
          = (φ ^ 2) ^ (m + 1) * (((m : ℝ) ^ (-a)) ^ 2)⁻¹ * C := by rw [hrpow_sq, pow_succ']; ring
        _ = φ ^ (2 * (m + 1)) / ((m : ℝ) ^ (-a)) ^ 2 * C := by rw [← pow_mul, div_eq_mul_inv]
    · filter_upwards [eventually_ge_atTop 1] with m hm
      rw [← Real.rpow_add (by exact_mod_cast hm : (0 : ℝ) < m)]; congr 1; ring

/-- Polynomial-threshold specialization of `isSMixingFamily_ar1Process`: for `0 < a`, setting
`γ m = (m : ℝ) ^ (-a)` makes `ar1Process φ ε` an `IsSMixingFamily` with `ar1Approx φ ε` and
`δ m = φ ^ (2 * (m + 1)) / ((m : ℝ) ^ (-a)) ^ 2 * (Var[ε 0; μ] / (1 - φ ^ 2))`. -/
theorem isSMixingFamily_ar1Process_rpow [IsProbabilityMeasure μ] {φ : ℝ} (hφ : |φ| < 1)
    {ε : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, Measurable (ε t)) (hindep : iIndepFun ε μ)
    (hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) μ μ)
    (hmean0 : ∫ ω, ε 0 ω ∂μ = 0) (hmem0 : MemLp (ε 0) 2 μ) {a : ℝ} (ha : 0 < a) :
    IsSMixingFamily (ar1Process φ ε) μ (ar1Approx φ ε) (fun m : ℕ ↦ (m : ℝ) ^ (-a))
      (fun m : ℕ ↦ φ ^ (2 * (m + 1)) / ((m : ℝ) ^ (-a)) ^ 2 *
        (Var[ε 0; μ] / (1 - φ ^ 2))) := by
  have hγ_pos : ∀ m : ℕ, 1 ≤ m → 0 < (m : ℝ) ^ (-a) := fun m hm ↦
    Real.rpow_pos_of_pos (by exact_mod_cast hm) (-a)
  have hγ_lim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have hbig := isBigO_ar1_sMixingDelta_rpow hφ a 1 1; simp only [mul_one] at hbig
  exact isSMixingFamily_ar1Process hφ hmeas hindep hident hmean0 hmem0 hγ_pos hγ_lim
    (hbig.trans_tendsto ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop))

/-- Polynomial-threshold `IsSMixingWith` corollary for `ar1Process φ ε` with `γ m = (m : ℝ) ^ (-a)`
(`0 < a`). -/
theorem isSMixingWith_ar1Process_rpow [IsProbabilityMeasure μ] {φ : ℝ} (hφ : |φ| < 1)
    {ε : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, Measurable (ε t)) (hindep : iIndepFun ε μ)
    (hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) μ μ)
    (hmean0 : ∫ ω, ε 0 ω ∂μ = 0) (hmem0 : MemLp (ε 0) 2 μ) {a : ℝ} (ha : 0 < a) :
    IsSMixingWith (ar1Process φ ε) μ (fun m : ℕ ↦ (m : ℝ) ^ (-a))
      (fun m : ℕ ↦ φ ^ (2 * (m + 1)) / ((m : ℝ) ^ (-a)) ^ 2 *
        (Var[ε 0; μ] / (1 - φ ^ 2))) :=
  (isSMixingFamily_ar1Process_rpow hφ hmeas hindep hident hmean0 hmem0 ha).isSMixingWith

end BlockIndependenceAndSMixing

end CausalAR1

/-! ### 4. Positive and Negative Witnesses on `[Nontrivial]` Probability Spaces -/

section Witnesses

/-- Positive AR(1) witness: on a `[Nontrivial]` probability space, the causal AR(1) process with
parameter `φ` (`|φ| < 1`) driven by i.i.d. Rademacher innovations is strictly stationary,
`IsSMixing`, and has strictly positive coordinate variance `1 / (1 - φ ^ 2)`. -/
theorem exists_nontrivial_isSMixing_ar1 {φ : ℝ} (hφ : |φ| < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ε : ℤ → Ω → ℝ),
      IsIntStationary (ar1Process φ ε) μ ∧
        IsSMixing (ar1Process φ ε) μ ∧
        Var[ar1Process φ ε 0; μ] = 1 / (1 - φ ^ 2) := by
  let P : Measure (ℤ → Bool) := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  have hwn := isWhiteNoise_rademacherCoordProcess
  have hφ_bool : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) := Measurable.of_discrete
  have hε_meas : ∀ t : ℤ, Measurable (rademacherCoordProcess t) := fun t ↦
    hφ_bool.comp (measurable_pi_apply t)
  have hε_indep : iIndepFun rademacherCoordProcess P :=
    iIndepFun_infinitePi (P := fun _ : ℤ ↦ fairCoinMeasure)
      (X := fun _ : ℤ ↦ fun b : Bool ↦ if b then (1 : ℝ) else -1) (fun _ ↦ hφ_bool)
  have hε_ident : ∀ t : ℤ, IdentDistrib (rademacherCoordProcess t)
      (rademacherCoordProcess 0) P P := fun t ↦ by
    refine ⟨(hε_meas t).aemeasurable, (hε_meas 0).aemeasurable, ?_⟩
    change (Measure.infinitePi fun _ : ℤ ↦ fairCoinMeasure).map
        ((fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘ fun ω : ℤ → Bool ↦ ω t) =
      (Measure.infinitePi fun _ : ℤ ↦ fairCoinMeasure).map
        ((fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘ fun ω : ℤ → Bool ↦ ω 0)
    rw [← Measure.map_map hφ_bool (measurable_pi_apply t),
      ← Measure.map_map hφ_bool (measurable_pi_apply 0),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hsumm : Summable (fun k : ℕ ↦ |φ ^ k|) := by
    simpa only [abs_pow] using summable_geometric_of_lt_one (abs_nonneg φ) hφ
  have hvar_ar1 : Var[ar1Process φ rademacherCoordProcess 0; P] = 1 / (1 - φ ^ 2) := by
    rw [ar1Process_eq_causalLinearProcess, hwn.variance_causalLinearProcess_eq hsumm 0, one_mul]
    have hφ2 : φ ^ 2 < 1 := by
      simpa only [sq_abs] using pow_lt_one₀ (abs_nonneg φ) hφ two_ne_zero
    rw [show (fun j : ℕ ↦ (φ ^ j) ^ 2) = fun j : ℕ ↦ (φ ^ 2) ^ j from
      funext fun j ↦ pow_right_comm φ j 2, tsum_geometric_of_lt_one (sq_nonneg φ) hφ2, one_div]
  refine ⟨ℤ → Bool, inferInstance, inferInstance, P, inferInstance, rademacherCoordProcess,
    isIntStationary_ar1Process hε_meas hε_indep hε_ident,
    (isSMixingFamily_ar1Process_rpow hφ hε_meas hε_indep hε_ident
      (hwn.integral_eq_zero 0) (hwn.memLp 0) zero_lt_one).isSMixing, hvar_ar1⟩

/-- Positive witness: on a `[Nontrivial]` probability space, an i.i.d. Rademacher sequence is
strictly stationary and `IsSMixing` with unit coordinate variance. -/
theorem exists_nontrivial_isSMixing :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : ℤ → Ω → ℝ),
      IsIntStationary X μ ∧ IsSMixing X μ ∧ Var[X 0; μ] = 1 := by
  obtain ⟨Ω, mΩ, hnt, μ, hprob, ε, hstat, hmix, hvar⟩ :=
    exists_nontrivial_isSMixing_ar1 (φ := 0) (by norm_num)
  exact ⟨Ω, mΩ, hnt, μ, hprob, ar1Process 0 ε, hstat, hmix, by simpa using hvar⟩

/-- Negative witness: on a `[Nontrivial]` probability space, a constant-in-time non-degenerate
Rademacher random variable `X t ω = ξ ω` (`Var[ξ; μ] = 1`) is strictly stationary yet NOT
`IsSMixing`. -/
theorem exists_nontrivial_not_isSMixing :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ξ : Ω → ℝ),
      Measurable ξ ∧ Var[ξ; μ] = 1 ∧
        IsIntStationary (fun (_ : ℤ) ω ↦ ξ ω) μ ∧
        ¬ IsSMixing (fun (_ : ℤ) ω ↦ ξ ω) μ := by
  let ξ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hξ_meas : Measurable ξ := Measurable.of_discrete
  have hmean : ∫ b, ξ b ∂fairCoinMeasure = 0 := by rw [integral_fairCoinMeasure]; norm_num [ξ]
  have hmem2 : MemLp ξ 2 fairCoinMeasure := MemLp.of_bound hξ_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun b ↦ by cases b <;> simp [ξ])
  have hvar : Var[ξ; fairCoinMeasure] = 1 := by
    rw [variance_eq_integral hmem2.aemeasurable, hmean, integral_fairCoinMeasure]; norm_num [ξ]
  have hstat : IsIntStationary (fun (_ : ℤ) b ↦ ξ b) fairCoinMeasure := by
    refine ⟨fun _ ↦ hξ_meas.aemeasurable, measurable_intShift, ?_⟩
    rw [Measure.map_map measurable_intShift (Measurable.of_eval fun _ ↦ hξ_meas)]; rfl
  refine ⟨Bool, inferInstance, inferInstance, fairCoinMeasure, inferInstance, ξ,
    hξ_meas, hvar, hstat, ?_⟩
  rintro ⟨γ, δ, Υ, hfam⟩
  have hevγ := hfam.tendsto_gamma.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hevδ := hfam.tendsto_delta.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hevγ.and hevδ)
  let m : ℕ := max N 1
  have hm1 : 1 ≤ m := le_max_right N 1
  have hγm : γ m ≤ 1 / 2 := (hN m (le_max_left N 1)).1
  have hδm : δ m < 1 / 2 := (hN m (le_max_left N 1)).2
  have hind : IndepFun (Υ m 0) (Υ m ((2 * m + 1 : ℕ) : ℤ)) fairCoinMeasure := by
    refine hfam.indepFun_coord hm1 hm1 ?_
    rw [zero_sub, Int.natAbs_neg, Int.natAbs_natCast]; omega
  have hν_single : ∀ b : Bool, fairCoinMeasure {b} = (2⁻¹ : ℝ≥0∞) := fun b ↦ by
    have hint : ∫ x, ({b} : Set Bool).indicator (fun _ ↦ (1 : ℝ)) x ∂fairCoinMeasure = 1 / 2 := by
      rw [integral_fairCoinMeasure]; cases b <;> simp
    rw [integral_indicator_const _ (MeasurableSet.singleton b), smul_eq_mul, mul_one] at hint
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp
      (by simpa [Measure.real] using hint)
  have hpt_err : ∀ (t : ℤ) (b : Bool), |ξ b - Υ m t b| < γ m := fun t b ↦ by
    by_contra hge; push Not at hge
    have hνb : (1 / 2 : ℝ) ≤ fairCoinMeasure.real {b} := by
      rw [Measure.real, hν_single b]; norm_num [ENNReal.toReal_inv]
    linarith [(hνb.trans (measureReal_mono (Set.singleton_subset_iff.mpr hge))).trans
      (hfam.measureReal_sub_ge_le hm1 t)]
  have hpre : ∀ t : ℤ, Υ m t ⁻¹' Set.Ioi (0 : ℝ) = {true} := fun t ↦ by
    have hpos : 0 < Υ m t true := by
      have h := (abs_lt.mp ((hpt_err t true).trans_le hγm)).2; simp only [ξ, ↓reduceIte] at h
      linarith
    have hneg : Υ m t false < 0 := by
      have h := (abs_lt.mp ((hpt_err t false).trans_le hγm)).1
      simp only [ξ, Bool.false_eq_true, ↓reduceIte] at h; linarith
    ext b; cases b <;> simp [hneg.not_gt, hpos]
  have hmul := hind.measure_inter_preimage_eq_mul (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ))
    measurableSet_Ioi measurableSet_Ioi
  rw [hpre 0, hpre ((2 * m + 1 : ℕ) : ℤ), Set.inter_self, hν_single true] at hmul
  have hreal := congrArg ENNReal.toReal hmul
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv] at hreal

end Witnesses

end ProbabilityTheory
