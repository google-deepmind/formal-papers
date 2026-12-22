module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Statistics.Robust.Contamination
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Empirical `(1 - α)`-Trimmings and Measure-Theoretic Coincidence

Reusable theory for empirical `(1 - α)`-trimming weight polytopes and empirical probability
trimmings on measurable and metric spaces:

1. **Empirical `(1 - α)`-trimming weights**: `ChanceConstrained.IsEmpiricalTrimmingWeights` on
   `Fin N → ℝ` (compactness, convexity, and nonemptiness characterization `0 < α ∧ α ≤ 1` for
   `0 < N`).
2. **Empirical `(1 - α)`-trimmings set**: `ChanceConstrained.empiricalTrimmingSet` on `Measure Ξ`,
   including `ChanceConstrained.nonempty_empiricalTrimmingSet_iff`,
   `ChanceConstrained.empiricalTrimmingSet_one`, antitonicity in `α`, convex-combination closure,
   the exact set-equality bridge `ChanceConstrained.empiricalTrimmingSet_eq_measureTrimmingSet` to
   `ProbabilityTheory.measureTrimmingSet` (handling repeated sample points via proportional mass
   splitting), weak compactness
   `ChanceConstrained.isCompact_empiricalTrimmingSet_probabilityMeasure`, and
   `W₁`-compactness `ChanceConstrained.isCompact_empiricalTrimmingSet_wassersteinSpace`.
3. **Non-tautology exclusion witness**:
   `ChanceConstrained.dirac_two_notMem_empiricalTrimmingSet_real_fin3` verifying that a Dirac point
   mass at a sample point exceeds the `(1 - 1 / 2)`-trimming weight bound while a spread trimming
   belongs to `empiricalTrimmingSet`.

## Main declarations

- `ChanceConstrained.IsEmpiricalTrimmingWeights`,
  `ChanceConstrained.isEmpiricalTrimmingWeights_def`,
  `ChanceConstrained.isEmpiricalTrimmingWeights_iff`,
  `ChanceConstrained.IsEmpiricalTrimmingWeights.nonneg`,
  `ChanceConstrained.IsEmpiricalTrimmingWeights.le_bound`,
  `ChanceConstrained.IsEmpiricalTrimmingWeights.sum_eq_one`,
  `ChanceConstrained.IsEmpiricalTrimmingWeights.isWeightVec`,
  `ChanceConstrained.IsEmpiricalTrimmingWeights.domain_pos_le`,
  `ChanceConstrained.isCompact_setOf_isEmpiricalTrimmingWeights`,
  `ChanceConstrained.convex_setOf_isEmpiricalTrimmingWeights`,
  `ChanceConstrained.nonempty_setOf_isEmpiricalTrimmingWeights_iff`.
- `ChanceConstrained.empiricalTrimmingSet`, `ChanceConstrained.empiricalTrimmingSet_def`,
  `ChanceConstrained.mem_empiricalTrimmingSet_iff`,
  `ChanceConstrained.nonempty_empiricalTrimmingSet_iff`,
  `ChanceConstrained.isProbabilityMeasure_of_mem_empiricalTrimmingSet`,
  `ChanceConstrained.empiricalFiniteMeasure_mem_empiricalTrimmingSet`,
  `ChanceConstrained.empiricalTrimmingSet_one`,
  `ChanceConstrained.empiricalTrimmingSet_antitone_alpha`,
  `ChanceConstrained.convex_empiricalTrimmingSet`,
  `ChanceConstrained.empiricalTrimmingSet_eq_measureTrimmingSet`,
  `ChanceConstrained.isCompact_empiricalTrimmingSet_probabilityMeasure`,
  `ChanceConstrained.isCompact_empiricalTrimmingSet_wassersteinSpace`,
  `ChanceConstrained.dirac_two_notMem_empiricalTrimmingSet_real_fin3`.

## References

* Adrián Esteban-Pérez, Juan M. Morales, *Distributionally Robust Optimal Power Flow with
  Contextual Information*, arXiv:2109.07896 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ChanceConstrained

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Private helpers -/

private lemma empiricalFiniteMeasure_eq_finiteProbMeasure_local {Ξ : Type*} [MeasurableSpace Ξ]
    {N : ℕ} (hN : 0 < N) (ξ : Fin N → Ξ) :
    (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) =
      finiteProbMeasure ξ (fun _ : Fin N ↦ (N : ℝ)⁻¹) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, finiteProbMeasure_def]
  simp only [Fintype.card_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast]

private lemma finiteProbMeasure_smul_add_smul {Ξ : Type*} [MeasurableSpace Ξ] {N : ℕ}
    (ξ : Fin N → Ξ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {b₁ b₂ : Fin N → ℝ}
    (hb₁ : ∀ i, 0 ≤ b₁ i) (hb₂ : ∀ i, 0 ≤ b₂ i) :
    ENNReal.ofReal t • finiteProbMeasure ξ b₁ +
        ENNReal.ofReal (1 - t) • finiteProbMeasure ξ b₂ =
      finiteProbMeasure ξ (fun i ↦ t * b₁ i + (1 - t) * b₂ i) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  simp only [finiteProbMeasure_def, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib,
    ← add_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_mul h1t,
    ← ENNReal.ofReal_add (mul_nonneg ht0 (hb₁ i)) (mul_nonneg h1t (hb₂ i))]

private lemma integral_finiteProbMeasure_continuous {Ξ : Type*} [MeasurableSpace Ξ]
    {N : ℕ} (ξ : Fin N → Ξ) {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i) {f : Ξ → ℝ}
    (hf : StronglyMeasurable f) :
    Integrable f (finiteProbMeasure ξ b) ∧
      ∫ z, f z ∂finiteProbMeasure ξ b = ∑ i : Fin N, b i * f (ξ i) := by
  have hint_term : ∀ i : Fin N, Integrable f (ENNReal.ofReal (b i) • Measure.dirac (ξ i)) :=
    fun i ↦ (integrable_dirac' hf (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [finiteProbMeasure_def]
  refine ⟨integrable_finsetSum_measure.mpr fun i _ ↦ hint_term i, ?_⟩
  rw [integral_finsetSum_measure fun i _ ↦ hint_term i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac' f _ hf, ENNReal.toReal_ofReal (hb i), smul_eq_mul]

/-! ### 1. Empirical `(1 - α)`-trimmings -/

section EmpiricalTrimmings

/-- Probability weight vectors `b : Fin N → ℝ` whose entries are nonnegative, sum to `1`, and are
bounded above by `(N * α)⁻¹` (corresponding to a `(1 - α)`-trimming of an empirical measure). -/
def IsEmpiricalTrimmingWeights {N : ℕ} (α : ℝ) (b : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ b i ∧ b i ≤ ((N : ℝ) * α)⁻¹) ∧ ∑ i, b i = 1

/-- Definitional unfolding of `ChanceConstrained.IsEmpiricalTrimmingWeights`. -/
theorem isEmpiricalTrimmingWeights_def {N : ℕ} (α : ℝ) (b : Fin N → ℝ) :
    IsEmpiricalTrimmingWeights α b =
      ((∀ i, 0 ≤ b i ∧ b i ≤ ((N : ℝ) * α)⁻¹) ∧ ∑ i, b i = 1) :=
  rfl

/-- Characterization of `ChanceConstrained.IsEmpiricalTrimmingWeights`. -/
@[simp, grind =]
theorem isEmpiricalTrimmingWeights_iff {N : ℕ} {α : ℝ} {b : Fin N → ℝ} :
    IsEmpiricalTrimmingWeights α b ↔
      (∀ i, 0 ≤ b i ∧ b i ≤ ((N : ℝ) * α)⁻¹) ∧ ∑ i, b i = 1 :=
  Iff.rfl

/-- Every entry of an empirical trimming weight vector is nonnegative. -/
theorem IsEmpiricalTrimmingWeights.nonneg {N : ℕ} {α : ℝ} {b : Fin N → ℝ}
    (hb : IsEmpiricalTrimmingWeights α b) (i : Fin N) : 0 ≤ b i :=
  (hb.1 i).1

/-- Every entry of an empirical trimming weight vector is bounded above by `(N * α)⁻¹`. -/
theorem IsEmpiricalTrimmingWeights.le_bound {N : ℕ} {α : ℝ} {b : Fin N → ℝ}
    (hb : IsEmpiricalTrimmingWeights α b) (i : Fin N) : b i ≤ ((N : ℝ) * α)⁻¹ :=
  (hb.1 i).2

/-- The entries of an empirical trimming weight vector sum to `1`. -/
theorem IsEmpiricalTrimmingWeights.sum_eq_one {N : ℕ} {α : ℝ} {b : Fin N → ℝ}
    (hb : IsEmpiricalTrimmingWeights α b) : ∑ i, b i = 1 :=
  hb.2

/-- Every empirical trimming weight vector is a probability weight vector. -/
theorem IsEmpiricalTrimmingWeights.isWeightVec {N : ℕ} {α : ℝ} {b : Fin N → ℝ}
    (hb : IsEmpiricalTrimmingWeights α b) : IsWeightVec b :=
  ⟨hb.nonneg, hb.sum_eq_one⟩

/-- An empirical trimming weight vector forces `0 < N`, `0 < α`, and `α ≤ 1`. -/
theorem IsEmpiricalTrimmingWeights.domain_pos_le {N : ℕ} {α : ℝ} {b : Fin N → ℝ}
    (hb : IsEmpiricalTrimmingWeights α b) : 0 < N ∧ 0 < α ∧ α ≤ 1 := by
  have hne : Nonempty (Fin N) := hb.isWeightVec.nonempty
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr hne
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hα_pos : 0 < α := by
    by_contra hle
    push Not at hle
    have hmul : (N : ℝ) * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN_pos.le hle
    have hinv : ((N : ℝ) * α)⁻¹ ≤ 0 := inv_nonpos.mpr hmul
    have hb0 : ∀ i : Fin N, b i = 0 := fun i ↦
      le_antisymm ((hb.le_bound i).trans hinv) (hb.nonneg i)
    have hsum := hb.sum_eq_one
    simp [hb0] at hsum
  have hsum_le : (1 : ℝ) ≤ α⁻¹ := by
    calc (1 : ℝ) = ∑ i : Fin N, b i := hb.sum_eq_one.symm
      _ ≤ ∑ _i : Fin N, ((N : ℝ) * α)⁻¹ := Finset.sum_le_sum fun i _ ↦ hb.le_bound i
      _ = (N : ℝ) * ((N : ℝ) * α)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = α⁻¹ := by field_simp [hN_pos.ne', hα_pos.ne']
  have hα_le : α ≤ 1 := by
    simpa [inv_inv] using inv_anti₀ zero_lt_one hsum_le
  exact ⟨hN, hα_pos, hα_le⟩

/-- Compactness of `{b : Fin N → ℝ | IsEmpiricalTrimmingWeights α b}`. -/
theorem isCompact_setOf_isEmpiricalTrimmingWeights (N : ℕ) (α : ℝ) :
    IsCompact {b : Fin N → ℝ | IsEmpiricalTrimmingWeights α b} := by
  have hnonneg : IsClosed {b : Fin N → ℝ | ∀ i, 0 ≤ b i} := by
    rw [show {b : Fin N → ℝ | ∀ i, 0 ≤ b i} = ⋂ i, {b | 0 ≤ b i} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have hbound : IsClosed {b : Fin N → ℝ | ∀ i, b i ≤ ((N : ℝ) * α)⁻¹} := by
    rw [show {b : Fin N → ℝ | ∀ i, b i ≤ ((N : ℝ) * α)⁻¹} =
        ⋂ i, {b | b i ≤ ((N : ℝ) * α)⁻¹} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const
  have hsum : IsClosed {b : Fin N → ℝ | ∑ i, b i = 1} :=
    isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const
  have hclosed : IsClosed {b : Fin N → ℝ | IsEmpiricalTrimmingWeights α b} := by
    rw [show {b : Fin N → ℝ | IsEmpiricalTrimmingWeights α b} =
        {b | ∀ i, 0 ≤ b i} ∩ ({b | ∀ i, b i ≤ ((N : ℝ) * α)⁻¹} ∩ {b | ∑ i, b i = 1}) by
      ext; simp only [IsEmpiricalTrimmingWeights, Set.mem_inter_iff, Set.mem_ofPred_eq,
        forall_and]; tauto]
    exact hnonneg.inter (hbound.inter hsum)
  have hbox : IsCompact (Set.univ.pi fun _ : Fin N ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset hclosed fun b hb i _ ↦ ⟨hb.nonneg i, hb.isWeightVec.le_one i⟩

/-- Convexity of `{b : Fin N → ℝ | IsEmpiricalTrimmingWeights α b}`. -/
theorem convex_setOf_isEmpiricalTrimmingWeights (N : ℕ) (α : ℝ) :
    Convex ℝ {b : Fin N → ℝ | IsEmpiricalTrimmingWeights α b} := by
  intro b₁ hb₁ b₂ hb₂ s t hs ht hst
  refine ⟨fun i ↦ ?_, ?_⟩
  · refine ⟨add_nonneg (mul_nonneg hs (hb₁.nonneg i)) (mul_nonneg ht (hb₂.nonneg i)), ?_⟩
    calc s * b₁ i + t * b₂ i
        ≤ s * ((N : ℝ) * α)⁻¹ + t * ((N : ℝ) * α)⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_left (hb₁.le_bound i) hs)
            (mul_le_mul_of_nonneg_left (hb₂.le_bound i) ht)
      _ = (s + t) * ((N : ℝ) * α)⁻¹ := by ring
      _ = ((N : ℝ) * α)⁻¹ := by rw [hst, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hb₁.sum_eq_one, hb₂.sum_eq_one, mul_one, hst]

/-- Characterization of nonemptiness of `{b : Fin N → ℝ | IsEmpiricalTrimmingWeights α b}` for
`0 < N`: it is nonempty if and only if `0 < α ∧ α ≤ 1`. -/
theorem nonempty_setOf_isEmpiricalTrimmingWeights_iff {N : ℕ} (hN : 0 < N) {α : ℝ} :
    {b : Fin N → ℝ | IsEmpiricalTrimmingWeights α b}.Nonempty ↔ 0 < α ∧ α ≤ 1 := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨hb.domain_pos_le.2.1, hb.domain_pos_le.2.2⟩
  · rintro ⟨hα0, hα1⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    refine ⟨fun _ : Fin N ↦ (N : ℝ)⁻¹, fun i ↦ ⟨by positivity, ?_⟩, ?_⟩
    · refine inv_anti₀ (mul_pos hN_pos hα0) ?_
      simpa using mul_le_mul_of_nonneg_left hα1 hN_pos.le
    · simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne']

/-- The set of empirical `(1 - α)`-trimmings associated with samples `ξ : Fin N → Ξ`: all finite
probability measures `MeasureTheory.finiteProbMeasure ξ b` whose weights `b` satisfy
`ChanceConstrained.IsEmpiricalTrimmingWeights α b`. -/
noncomputable def empiricalTrimmingSet {Ξ : Type*} [MeasurableSpace Ξ] {N : ℕ} (α : ℝ)
    (ξ : Fin N → Ξ) : Set (Measure Ξ) :=
  {B | ∃ b : Fin N → ℝ, IsEmpiricalTrimmingWeights α b ∧ B = finiteProbMeasure ξ b}

/-- Definitional unfolding of `ChanceConstrained.empiricalTrimmingSet`. -/
theorem empiricalTrimmingSet_def {Ξ : Type*} [MeasurableSpace Ξ] {N : ℕ} (α : ℝ)
    (ξ : Fin N → Ξ) :
    empiricalTrimmingSet α ξ =
      {B | ∃ b : Fin N → ℝ, IsEmpiricalTrimmingWeights α b ∧ B = finiteProbMeasure ξ b} :=
  rfl

/-- Membership characterization for `ChanceConstrained.empiricalTrimmingSet`. -/
@[simp, grind =]
theorem mem_empiricalTrimmingSet_iff {Ξ : Type*} [MeasurableSpace Ξ] {N : ℕ} {α : ℝ}
    {ξ : Fin N → Ξ} {B : Measure Ξ} :
    B ∈ empiricalTrimmingSet α ξ ↔
      ∃ b : Fin N → ℝ, IsEmpiricalTrimmingWeights α b ∧ B = finiteProbMeasure ξ b :=
  Iff.rfl

/-- Characterization of nonemptiness of `ChanceConstrained.empiricalTrimmingSet α ξ` for `0 < N`:
it is nonempty if and only if `0 < α ∧ α ≤ 1`. -/
theorem nonempty_empiricalTrimmingSet_iff {Ξ : Type*} [MeasurableSpace Ξ] {N : ℕ} (hN : 0 < N)
    {α : ℝ} (ξ : Fin N → Ξ) :
    (empiricalTrimmingSet α ξ).Nonempty ↔ 0 < α ∧ α ≤ 1 := by
  constructor
  · rintro ⟨_, b, hb, rfl⟩
    exact ⟨hb.domain_pos_le.2.1, hb.domain_pos_le.2.2⟩
  · intro h
    obtain ⟨b, hb⟩ := (nonempty_setOf_isEmpiricalTrimmingWeights_iff hN).mpr h
    exact ⟨_, b, hb, rfl⟩

/-- Every measure belonging to `ChanceConstrained.empiricalTrimmingSet` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_empiricalTrimmingSet {Ξ : Type*} [MeasurableSpace Ξ]
    {N : ℕ} {α : ℝ} {ξ : Fin N → Ξ} {B : Measure Ξ} (hB : B ∈ empiricalTrimmingSet α ξ) :
    IsProbabilityMeasure B := by
  obtain ⟨b, hb, rfl⟩ := hB
  exact isProbabilityMeasure_finiteProbMeasure ξ hb.isWeightVec

/-- For `0 < N` and `α ∈ (0, 1]`, `TauCeti.Probability.empiricalFiniteMeasure ξ` belongs to
`ChanceConstrained.empiricalTrimmingSet α ξ`. -/
theorem empiricalFiniteMeasure_mem_empiricalTrimmingSet {Ξ : Type*} [MeasurableSpace Ξ] {N : ℕ}
    (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ξ : Fin N → Ξ) :
    (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) ∈ empiricalTrimmingSet α ξ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨fun _ ↦ (N : ℝ)⁻¹, ⟨fun _ ↦ ⟨by positivity, ?_⟩, ?_⟩,
    empiricalFiniteMeasure_eq_finiteProbMeasure_local hN ξ⟩
  · refine inv_anti₀ (mul_pos hN_pos hα0) ?_
    simpa using mul_le_mul_of_nonneg_left hα1 hN_pos.le
  · simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne']

/-- At `α = 1` with `0 < N`, `ChanceConstrained.empiricalTrimmingSet 1 ξ` collapses to the
singleton empirical measure. -/
theorem empiricalTrimmingSet_one {Ξ : Type*} [MeasurableSpace Ξ] {N : ℕ} (hN : 0 < N)
    (ξ : Fin N → Ξ) :
    empiricalTrimmingSet 1 ξ = {(TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ)} := by
  ext B
  simp only [mem_empiricalTrimmingSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hdiff_nonneg : ∀ i : Fin N, 0 ≤ (N : ℝ)⁻¹ - b i := fun i ↦
      sub_nonneg.mpr (by simpa using hb.le_bound i)
    have hdiff_sum : ∑ i : Fin N, ((N : ℝ)⁻¹ - b i) = 0 := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne', hb.sum_eq_one, sub_self]
    have hbeq : b = fun _ ↦ (N : ℝ)⁻¹ := by
      ext i
      have h0 : (N : ℝ)⁻¹ - b i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hdiff_nonneg j).mp hdiff_sum i
          (Finset.mem_univ i)
      linarith
    rw [hbeq, empiricalFiniteMeasure_eq_finiteProbMeasure_local hN ξ]
  · rintro rfl
    exact empiricalFiniteMeasure_mem_empiricalTrimmingSet hN zero_lt_one le_rfl ξ

/-- Antitonicity of `ChanceConstrained.empiricalTrimmingSet` in `α`: for `0 < α₁ ≤ α₂`,
`empiricalTrimmingSet α₂ ξ ⊆ empiricalTrimmingSet α₁ ξ`. -/
theorem empiricalTrimmingSet_antitone_alpha {Ξ : Type*} [MeasurableSpace Ξ] {N : ℕ}
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) (ξ : Fin N → Ξ) :
    empiricalTrimmingSet α₂ ξ ⊆ empiricalTrimmingSet α₁ ξ := by
  rintro B ⟨b, hb, rfl⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hb.domain_pos_le.1
  refine ⟨b, ⟨fun i ↦ ⟨hb.nonneg i, (hb.le_bound i).trans ?_⟩, hb.sum_eq_one⟩, rfl⟩
  exact inv_anti₀ (mul_pos hN_pos hα₁) (mul_le_mul_of_nonneg_left hα hN_pos.le)

/-- Closure of `ChanceConstrained.empiricalTrimmingSet` under convex combinations
`ENNReal.ofReal t • B₁ + ENNReal.ofReal (1 - t) • B₂` for `t ∈ [0, 1]`. -/
theorem convex_empiricalTrimmingSet {Ξ : Type*} [MeasurableSpace Ξ] {N : ℕ} (α : ℝ)
    (ξ : Fin N → Ξ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {B₁ B₂ : Measure Ξ}
    (hB₁ : B₁ ∈ empiricalTrimmingSet α ξ) (hB₂ : B₂ ∈ empiricalTrimmingSet α ξ) :
    ENNReal.ofReal t • B₁ + ENNReal.ofReal (1 - t) • B₂ ∈ empiricalTrimmingSet α ξ := by
  obtain ⟨b₁, hb₁, rfl⟩ := hB₁
  obtain ⟨b₂, hb₂, rfl⟩ := hB₂
  refine ⟨t • b₁ + (1 - t) • b₂,
    convex_setOf_isEmpiricalTrimmingWeights N α hb₁ hb₂ ht.1 (sub_nonneg.mpr ht.2)
      (by ring), ?_⟩
  exact finiteProbMeasure_smul_add_smul ξ ht.1 ht.2 hb₁.nonneg hb₂.nonneg

/-- **Bridge to Huber-style measure trimmings**: when singletons are measurable, `0 < N`, and
`0 < α`, `ChanceConstrained.empiricalTrimmingSet α ξ` coincides with
`ProbabilityTheory.measureTrimmingSet (1 - α)` applied to
`(TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ)`
(splitting mass proportionally across any repeated sample points). -/
theorem empiricalTrimmingSet_eq_measureTrimmingSet {Ξ : Type*} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α)
    (ξ : Fin N → Ξ) :
    empiricalTrimmingSet α ξ =
      measureTrimmingSet (1 - α) (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) := by
  classical
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  ext B
  rw [mem_empiricalTrimmingSet_iff, mem_measureTrimmingSet_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨isProbabilityMeasure_finiteProbMeasure ξ hb.isWeightVec, fun A hA ↦ ?_⟩
    rw [sub_sub_cancel, finiteProbMeasure_apply ξ b hA,
      TauCeti.Probability.empiricalFiniteMeasure_apply hA, Fintype.card_fin, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hα0.le]
    gcongr
    have hmul : α * b i ≤ (N : ℝ)⁻¹ := by
      have := mul_le_mul_of_nonneg_left (hb.le_bound i) hα0.le
      refine this.trans_eq ?_
      field_simp [hN_pos.ne', hα0.ne']
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hN_pos]
    exact ENNReal.ofReal_le_ofReal hmul
  · rintro ⟨hB_prob, hB_dom⟩
    let S₀ : Finset Ξ := Finset.univ.image ξ
    have hS₀_meas : MeasurableSet (S₀ : Set Ξ) := S₀.measurableSet
    have hP₀_null :
        (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) (S₀ : Set Ξ)ᶜ = 0 := by
      rw [TauCeti.Probability.empiricalFiniteMeasure_apply hS₀_meas.compl]
      simp [S₀, Set.indicator_of_notMem]
    have hB_null : B (S₀ : Set Ξ)ᶜ = 0 := by
      have hle := hB_dom (S₀ : Set Ξ)ᶜ hS₀_meas.compl
      rw [sub_sub_cancel, hP₀_null, nonpos_iff_eq_zero, mul_eq_zero] at hle
      exact hle.resolve_left (ENNReal.ofReal_pos.mpr hα0).ne'
    have hB_ae : ∀ᵐ a ∂B, a ∈ S₀ := mem_ae_iff.mpr hB_null
    have hB_decomp : B = ∑ a ∈ S₀, B {a} • Measure.dirac a := Measure.ae_mem_finset_iff.mp hB_ae
    have hB_sum_one : ∑ a ∈ S₀, (B {a}).toReal = 1 := by
      have h1 : (1 : ℝ≥0∞) = ∑ a ∈ S₀, B {a} := by
        calc (1 : ℝ≥0∞) = B Set.univ := hB_prob.measure_univ.symm
          _ = (∑ a ∈ S₀, B {a} • Measure.dirac a) Set.univ := congrArg (· Set.univ) hB_decomp
          _ = ∑ a ∈ S₀, B {a} := by simp
      rw [← ENNReal.toReal_sum fun a _ ↦ measure_ne_top B {a}, ← h1, ENNReal.toReal_one]
    let fib : Ξ → Finset (Fin N) := fun a ↦ Finset.univ.filter fun i ↦ ξ i = a
    have hfib_pos : ∀ i : Fin N, 0 < (fib (ξ i)).card := fun i ↦
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    have hdom_real : ∀ a : Ξ, α * (B {a}).toReal ≤ (N : ℝ)⁻¹ * ((fib a).card : ℝ) := fun a ↦ by
      have hle := hB_dom {a} (measurableSet_singleton a)
      rw [sub_sub_cancel, TauCeti.Probability.empiricalFiniteMeasure_apply
        (measurableSet_singleton a), Fintype.card_fin] at hle
      have hind : (∑ i : Fin N, ({a} : Set Ξ).indicator (1 : Ξ → ℝ≥0∞) (ξ i)) =
          ((fib a).card : ℝ≥0∞) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hxi : ξ i = a <;> simp [hxi]
      rw [hind] at hle
      have hne_top_r : ((N : ℕ) : ℝ≥0∞)⁻¹ * ((fib a).card : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN.ne'))
          (ENNReal.natCast_ne_top _)
      have hr := ENNReal.toReal_mono hne_top_r hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα0.le, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hr
    let b : Fin N → ℝ := fun i ↦ (B {ξ i}).toReal / ((fib (ξ i)).card : ℝ)
    have hb_nonneg : ∀ i, 0 ≤ b i := fun i ↦
      div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    have hb_le : ∀ i, b i ≤ ((N : ℝ) * α)⁻¹ := fun i ↦ by
      have hcard_pos : (0 : ℝ) < (fib (ξ i)).card := Nat.cast_pos.mpr (hfib_pos i)
      have h1 : α * (B {ξ i}).toReal ≤ (N : ℝ)⁻¹ * ((fib (ξ i)).card : ℝ) := hdom_real (ξ i)
      dsimp only [b]
      rw [div_le_iff₀ hcard_pos]
      have h2 := div_le_div_of_nonneg_right h1 hα0.le
      rw [mul_div_cancel_left₀ _ hα0.ne'] at h2
      refine h2.trans_eq ?_
      field_simp [hN_pos.ne', hα0.ne']
    have hfib_sum : ∀ a ∈ S₀, ∑ _i ∈ fib a, (B {a}).toReal / ((fib a).card : ℝ) =
        (B {a}).toReal := fun a ha ↦ by
      obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp ha
      have hcard_pos : (0 : ℝ) < (fib (ξ i₀)).card := Nat.cast_pos.mpr (hfib_pos i₀)
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
    have hb_sum : ∑ i : Fin N, b i = 1 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := ξ) (t := S₀)
        (fun i _ ↦ Finset.mem_image_of_mem ξ (Finset.mem_univ i))]
      calc ∑ a ∈ S₀, ∑ i ∈ fib a, b i
          = ∑ a ∈ S₀, ∑ _i ∈ fib a, (B {a}).toReal / ((fib a).card : ℝ) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [b, (Finset.mem_filter.mp hi).2]
        _ = ∑ a ∈ S₀, (B {a}).toReal := Finset.sum_congr rfl hfib_sum
        _ = 1 := hB_sum_one
    refine ⟨b, ⟨fun i ↦ ⟨hb_nonneg i, hb_le i⟩, hb_sum⟩, ?_⟩
    rw [finiteProbMeasure_def, ← Finset.sum_fiberwise_of_maps_to (g := ξ) (t := S₀)
      (fun i _ ↦ Finset.mem_image_of_mem ξ (Finset.mem_univ i))]
    have hterm_eq : ∀ a ∈ S₀,
        (∑ i ∈ fib a, ENNReal.ofReal (b i) • Measure.dirac (ξ i)) =
          B {a} • Measure.dirac a := fun a ha ↦ by
      have h1 : (∑ i ∈ fib a, ENNReal.ofReal (b i) • Measure.dirac (ξ i)) =
          (∑ i ∈ fib a, ENNReal.ofReal (b i)) • Measure.dirac a := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2]
      rw [h1, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hb_nonneg i]
      have hsum_b : ∑ i ∈ fib a, b i = (B {a}).toReal := by
        calc ∑ i ∈ fib a, b i
            = ∑ _i ∈ fib a, (B {a}).toReal / ((fib a).card : ℝ) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              simp only [b, (Finset.mem_filter.mp hi).2]
          _ = (B {a}).toReal := hfib_sum a ha
      rw [hsum_b, ENNReal.ofReal_toReal (measure_ne_top B {a})]
    rw [Finset.sum_congr rfl hterm_eq, ← hB_decomp]

/-- Under `[TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]`, the empirical
trimming set viewed inside `ProbabilityMeasure Ξ` is weakly compact. -/
theorem isCompact_empiricalTrimmingSet_probabilityMeasure {Ξ : Type*} [TopologicalSpace Ξ]
    [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] {N : ℕ} (α : ℝ) (ξ : Fin N → Ξ) :
    IsCompact {μ : ProbabilityMeasure Ξ | (μ : Measure Ξ) ∈ empiricalTrimmingSet α ξ} := by
  let K : Set (Fin N → ℝ) := {b | IsEmpiricalTrimmingWeights α b}
  have hK : IsCompact K := isCompact_setOf_isEmpiricalTrimmingWeights N α
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → ProbabilityMeasure Ξ := fun b ↦
    ⟨finiteProbMeasure ξ b.val, isProbabilityMeasure_finiteProbMeasure ξ b.property.isWeightVec⟩
  have hf_cont : Continuous f := by
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    intro g
    have hg : StronglyMeasurable (g : Ξ → ℝ) := g.continuous.measurable.stronglyMeasurable
    have heq : (fun b : K ↦ ∫ x, g x ∂(f b : Measure Ξ)) =
        fun b : K ↦ ∑ i : Fin N, b.val i * g (ξ i) := by
      ext b
      exact (integral_finiteProbMeasure_continuous ξ b.property.nonneg hg).2
    rw [heq]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp continuous_subtypeVal).mul continuous_const
  have hrange : {μ : ProbabilityMeasure Ξ | (μ : Measure Ξ) ∈ empiricalTrimmingSet α ξ} =
      Set.range f := by
    ext μ
    simp only [Set.mem_ofPred_eq, mem_empiricalTrimmingSet_iff, Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨b, hb, hEq⟩
      exact ⟨b, hb, ProbabilityMeasure.toMeasure_injective hEq.symm⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, rfl⟩
  rw [hrange]
  exact isCompact_range hf_cont

/-- On a second-countable standard-Borel pseudometric space, the empirical trimming set viewed
inside `TauCeti.WassersteinSpace 1 Ξ` is compact in the `1`-Wasserstein topology. -/
theorem isCompact_empiricalTrimmingSet_wassersteinSpace {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] [SecondCountableTopology Ξ] [StandardBorelSpace Ξ]
    {N : ℕ} (α : ℝ) (ξ : Fin N → Ξ) :
    IsCompact {μ : TauCeti.WassersteinSpace 1 Ξ |
      ((μ : ProbabilityMeasure Ξ) : Measure Ξ) ∈ empiricalTrimmingSet α ξ} := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let K : Set (Fin N → ℝ) := {b | IsEmpiricalTrimmingWeights α b}
  have hK : IsCompact K := isCompact_setOf_isEmpiricalTrimmingWeights N α
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  by_cases hK_ne : K.Nonempty
  · obtain ⟨b₀, hb₀⟩ := hK_ne
    have hN : 0 < N := hb₀.domain_pos_le.1
    let i₀ : Fin N := ⟨0, hN⟩
    have hm_mom : ∀ b : K, TauCeti.HasFiniteMoment 1 (finiteProbMeasure ξ b.val) := fun b ↦
      b.property.isWeightVec.hasFiniteMoment_finiteProbMeasure ξ 1
    let f : K → TauCeti.WassersteinSpace 1 Ξ := fun b ↦
      TauCeti.WassersteinSpace.mk
        ⟨finiteProbMeasure ξ b.val, isProbabilityMeasure_finiteProbMeasure ξ b.property.isWeightVec⟩
        (hm_mom b)
    have hf_cont : Continuous f := by
      let D : ℝ := ∑ i : Fin N, dist (ξ i) (ξ i₀)
      have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ dist_nonneg
      rw [Metric.continuous_iff]
      intro b₀' ε hε
      have hfin : (0 : ℝ) < (N : ℝ) * (D + 1) := by positivity
      refine ⟨ε / ((N : ℝ) * (D + 1)), div_pos hε hfin, fun b hb ↦ ?_⟩
      rw [TauCeti.WassersteinSpace.dist_def]
      have hf_eq : ∀ w : K, ((f w : ProbabilityMeasure Ξ) : Measure Ξ) =
          finiteProbMeasure ξ w.val :=
        fun w ↦ congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
      rw [hf_eq b, hf_eq b₀']
      let _ : IsProbabilityMeasure (finiteProbMeasure ξ b.val) :=
        isProbabilityMeasure_finiteProbMeasure ξ b.property.isWeightVec
      let _ : IsProbabilityMeasure (finiteProbMeasure ξ b₀'.val) :=
        isProbabilityMeasure_finiteProbMeasure ξ b₀'.property.isWeightVec
      have hW_eq := TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero
        (hm_mom b) (hm_mom b₀') (ξ i₀)
      have hbound : ∀ (g : Ξ → ℝ), LipschitzWith 1 g → g (ξ i₀) = 0 →
          ENNReal.ofReal (∫ x, g x ∂finiteProbMeasure ξ b.val -
            ∫ x, g x ∂finiteProbMeasure ξ b₀'.val) ≤
            ENNReal.ofReal (D * dist b b₀') := fun g hg hg0 ↦ by
        apply ENNReal.ofReal_le_ofReal
        have hint : ∀ w : K, ∫ x, g x ∂finiteProbMeasure ξ w.val =
            ∑ i : Fin N, w.val i * g (ξ i) := fun w ↦ by
          rw [finiteProbMeasure_def, integral_finsetSum_measure (fun i _ ↦
            (integrable_dirac' hg.continuous.measurable.stronglyMeasurable (by simp)).smul_measure
              ENNReal.ofReal_ne_top)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_smul_measure, integral_dirac' _ _
            hg.continuous.measurable.stronglyMeasurable,
            ENNReal.toReal_ofReal (w.property.nonneg i), smul_eq_mul]
        rw [hint b, hint b₀', ← Finset.sum_sub_distrib]
        calc ∑ i : Fin N, (b.val i * g (ξ i) - b₀'.val i * g (ξ i))
            = ∑ i : Fin N, (b.val i - b₀'.val i) * g (ξ i) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
          _ ≤ ∑ i : Fin N, |b.val i - b₀'.val i| * |g (ξ i)| :=
              Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
          _ ≤ ∑ i : Fin N, dist b b₀' * dist (ξ i) (ξ i₀) := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ ?_ (abs_nonneg _) dist_nonneg
              · exact (Real.dist_eq (b.val i) (b₀'.val i)).symm.le.trans
                  (dist_le_pi_dist b.val b₀'.val i)
              · simpa [hg0, Real.dist_eq] using hg.dist_le_mul (ξ i) (ξ i₀)
          _ = D * dist b b₀' := by
              rw [← Finset.mul_sum, mul_comm]
      have hW_le : TauCeti.wassersteinEDist 1 (finiteProbMeasure ξ b.val)
          (finiteProbMeasure ξ b₀'.val) ≤ ENNReal.ofReal (D * dist b b₀') := by
        rw [hW_eq]
        exact iSup₂_le fun g hg ↦ iSup_le fun hg0 ↦ hbound g hg hg0
      have hreal : (TauCeti.wassersteinEDist 1 (finiteProbMeasure ξ b.val)
          (finiteProbMeasure ξ b₀'.val)).toReal ≤ D * dist b b₀' := by
        calc (TauCeti.wassersteinEDist 1 (finiteProbMeasure ξ b.val)
              (finiteProbMeasure ξ b₀'.val)).toReal
            ≤ (ENNReal.ofReal (D * dist b b₀')).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hW_le
          _ = D * dist b b₀' := ENNReal.toReal_ofReal (mul_nonneg hD_nonneg dist_nonneg)
      have hlt : D * dist b b₀' < ε := by
        calc D * dist b b₀' ≤ (D + 1) * dist b b₀' := by
              nlinarith [show 0 ≤ dist b b₀' from dist_nonneg]
          _ ≤ (D + 1) * (N : ℝ) * dist b b₀' := by
              have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
              nlinarith [show 0 ≤ (D + 1) * dist b b₀' from mul_nonneg (by positivity) dist_nonneg]
          _ = ((N : ℝ) * (D + 1)) * dist b b₀' := by ring
          _ < ((N : ℝ) * (D + 1)) * (ε / ((N : ℝ) * (D + 1))) :=
              mul_lt_mul_of_pos_left hb hfin
          _ = ε := mul_div_cancel₀ _ hfin.ne'
      exact hreal.trans_lt hlt
    have hf_eq : ∀ w : K, ((f w : ProbabilityMeasure Ξ) : Measure Ξ) = finiteProbMeasure ξ w.val :=
      fun w ↦ congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
    have hrange : {μ : TauCeti.WassersteinSpace 1 Ξ |
        ((μ : ProbabilityMeasure Ξ) : Measure Ξ) ∈ empiricalTrimmingSet α ξ} =
        Set.range f := by
      ext μ
      simp only [Set.mem_ofPred_eq, mem_empiricalTrimmingSet_iff, Set.mem_range, Subtype.exists]
      constructor
      · rintro ⟨b, hb, hEq⟩
        exact ⟨b, hb, TauCeti.WassersteinSpace.toProbabilityMeasure_injective
          (ProbabilityMeasure.toMeasure_injective ((hf_eq ⟨b, hb⟩).trans hEq.symm))⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨b, hb, hf_eq ⟨b, hb⟩⟩
    rw [hrange]
    exact isCompact_range hf_cont
  · have hempty : {μ : TauCeti.WassersteinSpace 1 Ξ |
        ((μ : ProbabilityMeasure Ξ) : Measure Ξ) ∈ empiricalTrimmingSet α ξ} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro μ ⟨b, hb, _⟩
      exact hK_ne ⟨b, hb⟩
    rw [hempty]
    exact isCompact_empty

end EmpiricalTrimmings

/-! ### 2. Non-tautology exclusion witness on `ℝ` -/

section Witnesses

/-- Non-tautology trimming exclusion witness on `ℝ`: although `2` is a sample point of
`ξ = ![0, 1, 2]`, `Measure.dirac 2 ∉ empiricalTrimmingSet (1 / 2) ξ` because its unit mass `1`
exceeds the `(1 - 1 / 2)`-trimming weight bound `(3 * (1 / 2))⁻¹ = 2 / 3`, while
`finiteProbMeasure ξ ![0, 1 / 3, 2 / 3]` belongs to `empiricalTrimmingSet (1 / 2) ξ`. -/
theorem dirac_two_notMem_empiricalTrimmingSet_real_fin3 :
    Measure.dirac (2 : ℝ) ∉ empiricalTrimmingSet (1 / 2) (![0, 1, 2] : Fin 3 → ℝ) ∧
      finiteProbMeasure (![0, 1, 2] : Fin 3 → ℝ) ![0, 1 / 3, 2 / 3] ∈
        empiricalTrimmingSet (1 / 2) (![0, 1, 2] : Fin 3 → ℝ) := by
  let ξ : Fin 3 → ℝ := ![0, 1, 2]
  constructor
  · rintro ⟨b, hb, hEq⟩
    have h2 := congrArg (fun μ : Measure ℝ ↦ μ {(2 : ℝ)}) hEq
    rw [Measure.dirac_apply' _ (measurableSet_singleton (2 : ℝ)),
      finiteProbMeasure_apply_of_measurableSingletonClass] at h2
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply,
      Fin.sum_univ_three, Fin.isValue] at h2
    have h0v : (![0, 1, 2] : Fin 3 → ℝ) 0 = 0 := rfl
    have h1v : (![0, 1, 2] : Fin 3 → ℝ) 1 = 1 := rfl
    have h2v : (![0, 1, 2] : Fin 3 → ℝ) 2 = 2 := rfl
    rw [h0v, h1v, h2v] at h2
    have h0 : (0 : ℝ) ∉ ({2} : Set ℝ) := by norm_num
    have h1 : (1 : ℝ) ∉ ({2} : Set ℝ) := by norm_num
    have h2m : (2 : ℝ) ∈ ({2} : Set ℝ) := rfl
    rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, Set.indicator_of_mem h2m] at h2
    simp only [Pi.one_apply, mul_zero, add_zero, zero_add, mul_one] at h2
    have hb2 : b 2 ≤ 2 / 3 := (hb.le_bound 2).trans_eq (by norm_num)
    have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 / 3) := by
      rw [h2]
      exact ENNReal.ofReal_le_ofReal hb2
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
    norm_num at hle
  · refine ⟨![0, 1 / 3, 2 / 3], ⟨fun i ↦ ?_, ?_⟩, rfl⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]
      norm_num

end Witnesses

end ChanceConstrained
