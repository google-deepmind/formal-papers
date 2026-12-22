module

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Finite-Prefix and Row-Wise One-Dependent Bernoulli Domination

This module develops Liggett–Schonmann–Stacey style stochastic domination couplings for finite
$1$-dependent Boolean sequences and row-wise independent $1$-dependent arrays by i.i.d. Bernoulli
product measures:

1. **Finite-prefix $1$-dependent-to-i.i.d.-Bernoulli($q$) domination coupling**:
   Given a probability space $(\Omega, \mu)$, a $1$-dependent finite sequence
   $X : \mathrm{Fin}\,(N + 1) \to \Omega \to \mathrm{Bool}$, and $q \in [1/2, 1]$ satisfying
   $\mu\{X_j = \mathrm{false}\} \le (1 - q)^2$ for every $j$, we construct measurable variables
   $Y_j \le X_j \circ \mathrm{fst}$ on the enlarged product space
   $\Omega \times (\mathrm{Fin}\,(N + 1) \to \mathbb{R})$ with i.i.d. $\mathrm{Unif}[0, 1]$
   auxiliary randomness whose joint law is `bernoulliHomMeasure (Fin (N + 1)) q`, yielding
   stochastic domination on every increasing event and a row-wise independent product extension.
2. **Non-vacuity witness**:
   We construct an explicit non-independent paired-OR $1$-dependent witness on $\mathbb{N} \to
   \mathrm{Bool}$ saturating $\mu\{X_j = \mathrm{false}\} = (1 - 1023 / 1024)^2$.

## Main declarations

- `ProbabilityTheory.IsOneDependentPrefix`, `ProbabilityTheory.isOneDependentPrefix_def`,
  `ProbabilityTheory.isOneDependentPrefix_iff_subtype`: finite-prefix $1$-dependence predicate.
- `ProbabilityTheory.exists_bernoulliHomMeasure_coupling_of_isOneDependentPrefix`,
  `ProbabilityTheory.bernoulliHomMeasure_real_le_of_isOneDependentPrefix`,
  `ProbabilityTheory.exists_bernoulliHomMeasure_rowwise_coupling`,
  `ProbabilityTheory.bernoulliHomMeasure_real_le_of_rowwise_isOneDependentPrefix`:
  explicit $1$-dependent domination couplings and upper-set stochastic domination.
- `ProbabilityTheory.exists_nontrivial_oneDependent_witness`: non-independent $1$-dependent
  saturation witness.

## Formalization notes

None.

## References

* A. M. B. Nascimento, *Multiple Phase Transitions for an Infinite System of Spiking Neurons*,
  arXiv:2102.03416 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped ENNReal NNReal

/-! ### Finite-prefix 1-dependent-to-i.i.d.-Bernoulli domination coupling -/

section OneDependentDomination

/-- A finite family `X : Fin n → Ω → Bool` is **1-dependent** (sequentially prefix-independent at
lag $\ge 2$) under $\mu$ if every $X_j$ is independent under $\mu$ of the prefix
$(X_i)_{i < j - 1}$. -/
def IsOneDependentPrefix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → Bool) : Prop :=
  ∀ j : Fin n, IndepFun (X j) (fun ω (i : Fin (j.val - 1)) ↦ X ⟨i.val, by omega⟩ ω) μ

/-- Definitional expansion of `IsOneDependentPrefix`. -/
theorem isOneDependentPrefix_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → Bool) :
    IsOneDependentPrefix μ X ↔
      ∀ j : Fin n, IndepFun (X j) (fun ω (i : Fin (j.val - 1)) ↦ X ⟨i.val, by omega⟩ ω) μ :=
  Iff.rfl

/-- Characterization of `IsOneDependentPrefix` via the subtype
$\{i : \mathrm{Fin}\, n \mid i + 1 < j\}$ of strictly lag-separated preceding coordinates. -/
theorem isOneDependentPrefix_iff_subtype {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (X : Fin n → Ω → Bool) :
    IsOneDependentPrefix μ X ↔
      ∀ j : Fin n,
        IndepFun (X j) (fun ω (i : {i : Fin n // i.val + 1 < j.val}) ↦ X i.val ω) μ := by
  refine forall_congr' fun j ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcomp : (fun ω (i : {i : Fin n // i.val + 1 < j.val}) ↦ X i.val ω) =
        (fun (f : Fin (j.val - 1) → Bool) (i : {i : Fin n // i.val + 1 < j.val}) ↦
          f ⟨i.val.val, by have := i.property; omega⟩) ∘
          (fun ω (i : Fin (j.val - 1)) ↦ X ⟨i.val, by omega⟩ ω) := rfl
    rw [hcomp]
    exact h.comp measurable_id (measurable_of_countable _)
  · have hcomp : (fun ω (i : Fin (j.val - 1)) ↦ X ⟨i.val, by omega⟩ ω) =
        (fun (f : {i : Fin n // i.val + 1 < j.val} → Bool) (i : Fin (j.val - 1)) ↦
          f ⟨⟨i.val, Nat.lt_trans (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le j.val 1)) j.isLt⟩,
            Nat.add_lt_of_lt_sub i.isLt⟩) ∘
          (fun ω (i : {i : Fin n // i.val + 1 < j.val}) ↦ X i.val ω) := rfl
    rw [hcomp]
    exact h.comp measurable_id (measurable_of_countable _)

private lemma isProbabilityMeasure_unitUniform :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

private lemma unitUniform_real_Iic {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real {t : ℝ | t ≤ c} = c := by
  have hset : {t : ℝ | t ≤ c} = Set.Iic c := rfl
  rw [measureReal_def, hset, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 c := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hc1⟩⟩
  rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hc0]

private lemma measurable_bool_of_true {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Bool}
    (hf : MeasurableSet (f ⁻¹' {true})) : Measurable f := by
  classical
  intro s _
  have hpre : f ⁻¹' s =
      (if true ∈ s then f ⁻¹' {true} else ∅) ∪
      (if false ∈ s then (f ⁻¹' {true})ᶜ else ∅) := by
    ext ω; cases h : f ω <;> simp [h]
  rw [hpre]
  have h1 : MeasurableSet (if true ∈ s then f ⁻¹' {true} else ∅) := by
    split_ifs <;> simp [hf]
  have h2 : MeasurableSet (if false ∈ s then (f ⁻¹' {true})ᶜ else ∅) := by
    split_ifs <;> simp [hf.compl]
  exact h1.union h2

private lemma indepFun_prod_fst_pair {Ω₁ Ω₂ α β γ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Ω₁ → α} {g : Ω₁ → β} {h : Ω₂ → γ}
    (hfg : IndepFun f g μ₁) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ f p.1) (fun p : Ω₁ × Ω₂ ↦ (g p.1, h p.2)) (μ₁.prod μ₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have ht1 : MeasurableSet ((fun p : Ω₁ × Ω₂ ↦ (g p.1, h p.2)) ⁻¹' t) :=
    ht.preimage ((hg.comp measurable_fst).prodMk (hh.comp measurable_snd))
  have hs1 : MeasurableSet ((fun p : Ω₁ × Ω₂ ↦ f p.1) ⁻¹' s) :=
    hs.preimage (hf.comp measurable_fst)
  rw [Measure.prod_apply_symm (hs1.inter ht1), Measure.prod_apply_symm hs1,
    Measure.prod_apply_symm ht1]
  have heq_slice : ∀ e : Ω₂,
      μ₁ ((fun ω ↦ (ω, e)) ⁻¹'
        ((fun p : Ω₁ × Ω₂ ↦ f p.1) ⁻¹' s ∩
          (fun p : Ω₁ × Ω₂ ↦ (g p.1, h p.2)) ⁻¹' t)) =
        μ₁ (f ⁻¹' s) * μ₁ ((fun ω ↦ (ω, e)) ⁻¹'
          ((fun p : Ω₁ × Ω₂ ↦ (g p.1, h p.2)) ⁻¹' t)) := by
    intro e
    let te : Set β := {b | (b, h e) ∈ t}
    have hte : MeasurableSet te := ht.preimage (measurable_id.prodMk measurable_const)
    have h1 : (fun ω ↦ (ω, e)) ⁻¹'
        ((fun p : Ω₁ × Ω₂ ↦ f p.1) ⁻¹' s ∩
          (fun p : Ω₁ × Ω₂ ↦ (g p.1, h p.2)) ⁻¹' t) = (f ⁻¹' s) ∩ (g ⁻¹' te) := by
      ext ω; simp [te]
    have h2 : (fun ω ↦ (ω, e)) ⁻¹'
        ((fun p : Ω₁ × Ω₂ ↦ (g p.1, h p.2)) ⁻¹' t) = g ⁻¹' te := by
      ext ω; simp [te]
    rw [h1, h2]
    exact hfg.measure_inter_preimage_eq_mul s te hs hte
  simp_rw [heq_slice]
  have hint_s : ∫⁻ e : Ω₂, μ₁ ((fun ω ↦ (ω, e)) ⁻¹'
      ((fun p : Ω₁ × Ω₂ ↦ f p.1) ⁻¹' s)) ∂μ₂ = μ₁ (f ⁻¹' s) := by
    have hslice : ∀ e : Ω₂,
        μ₁ ((fun ω ↦ (ω, e)) ⁻¹' ((fun p : Ω₁ × Ω₂ ↦ f p.1) ⁻¹' s)) = μ₁ (f ⁻¹' s) := by
      intro e; rfl
    simp_rw [hslice, lintegral_const, measure_univ, mul_one]
  rw [hint_s, lintegral_const_mul _ (measurable_measure_prodMk_right ht1)]

private lemma indepFun_prod_prefix_snd_eval {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] {k : Fin (N + 1)} :
    IndepFun
      (fun p : Ω × (Fin (N + 1) → ℝ) ↦ (p.1, fun i : Fin k.val ↦ p.2 ⟨i.val, by omega⟩))
      (fun p : Ω × (Fin (N + 1) → ℝ) ↦ p.2 k)
      (μ.prod (Measure.pi fun _ : Fin (N + 1) ↦ ρ)) := by
  let ν := Measure.pi (fun _ : Fin (N + 1) ↦ ρ)
  have hpi : iIndepFun (fun i (u : Fin (N + 1) → ℝ) ↦ u i) ν :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hdisj : Disjoint {i : Fin (N + 1) | i.val < k.val} {k} :=
    Set.disjoint_singleton_right.mpr (by simp)
  have hset := hpi.indepFun_set {i : Fin (N + 1) | i.val < k.val} {k} hdisj
    (fun i ↦ measurable_pi_apply i)
  have hind_u : IndepFun (fun u : Fin (N + 1) → ℝ ↦ fun i : Fin k.val ↦ u ⟨i.val, by omega⟩)
      (fun u ↦ u k) ν := by
    have hc1 : (fun u : Fin (N + 1) → ℝ ↦ fun i : Fin k.val ↦ u ⟨i.val, by omega⟩) =
        (fun z (i : Fin k.val) ↦ z ⟨⟨i.val, by omega⟩, i.isLt⟩) ∘
          (fun u (i : {i : Fin (N + 1) // i.val < k.val}) ↦ u i.val) := rfl
    have hc2 : (fun u : Fin (N + 1) → ℝ ↦ u k) =
        (fun z ↦ z ⟨k, Set.mem_singleton k⟩) ∘
          (fun u (i : ({k} : Set (Fin (N + 1)))) ↦ u i.val) := rfl
    rw [hc1, hc2]
    exact hset.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _) (measurable_pi_apply _)
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hs_m : MeasurableSet ((fun p : Ω × (Fin (N + 1) → ℝ) ↦
      (p.1, fun i : Fin k.val ↦ p.2 ⟨i.val, by omega⟩)) ⁻¹' s) :=
    hs.preimage (measurable_fst.prodMk
      ((Measurable.of_eval fun i ↦ measurable_pi_apply _).comp measurable_snd))
  have ht_m : MeasurableSet ((fun p : Ω × (Fin (N + 1) → ℝ) ↦ p.2 k) ⁻¹' t) :=
    ht.preimage ((measurable_pi_apply k).comp measurable_snd)
  rw [Measure.prod_apply (hs_m.inter ht_m), Measure.prod_apply hs_m, Measure.prod_apply ht_m]
  have hslice : ∀ ω : Ω,
      ν (Prod.mk ω ⁻¹' ((fun p : Ω × (Fin (N + 1) → ℝ) ↦
          (p.1, fun i : Fin k.val ↦ p.2 ⟨i.val, by omega⟩)) ⁻¹' s ∩
        (fun p : Ω × (Fin (N + 1) → ℝ) ↦ p.2 k) ⁻¹' t)) =
      ν (Prod.mk ω ⁻¹' ((fun p : Ω × (Fin (N + 1) → ℝ) ↦
          (p.1, fun i : Fin k.val ↦ p.2 ⟨i.val, by omega⟩)) ⁻¹' s)) *
        ν ((fun u : Fin (N + 1) → ℝ ↦ u k) ⁻¹' t) := by
    intro ω
    let sω : Set (Fin k.val → ℝ) := {v | (ω, v) ∈ s}
    have hsω : MeasurableSet sω := hs.preimage (measurable_const.prodMk measurable_id)
    have h1 : Prod.mk ω ⁻¹' ((fun p : Ω × (Fin (N + 1) → ℝ) ↦
        (p.1, fun i : Fin k.val ↦ p.2 ⟨i.val, by omega⟩)) ⁻¹' s ∩
      (fun p : Ω × (Fin (N + 1) → ℝ) ↦ p.2 k) ⁻¹' t) =
      (fun u : Fin (N + 1) → ℝ ↦ fun i : Fin k.val ↦ u ⟨i.val, by omega⟩) ⁻¹' sω ∩
        (fun u : Fin (N + 1) → ℝ ↦ u k) ⁻¹' t := by
      ext u; simp [sω]
    have h2 : Prod.mk ω ⁻¹' ((fun p : Ω × (Fin (N + 1) → ℝ) ↦
        (p.1, fun i : Fin k.val ↦ p.2 ⟨i.val, by omega⟩)) ⁻¹' s) =
      (fun u : Fin (N + 1) → ℝ ↦ fun i : Fin k.val ↦ u ⟨i.val, by omega⟩) ⁻¹' sω := by
      ext u; simp [sω]
    rw [h1, h2]
    exact hind_u.measure_inter_preimage_eq_mul sω t hsω ht
  have hslice_int : ∫⁻ ω : Ω, ν (Prod.mk ω ⁻¹' ((fun p : Ω × (Fin (N + 1) → ℝ) ↦
      (p.1, fun i : Fin k.val ↦ p.2 ⟨i.val, by omega⟩)) ⁻¹' s ∩
      (fun p : Ω × (Fin (N + 1) → ℝ) ↦ p.2 k) ⁻¹' t)) ∂μ =
      ∫⁻ ω : Ω, ν (Prod.mk ω ⁻¹' ((fun p : Ω × (Fin (N + 1) → ℝ) ↦
        (p.1, fun i : Fin k.val ↦ p.2 ⟨i.val, by omega⟩)) ⁻¹' s)) *
        ν ((fun u : Fin (N + 1) → ℝ ↦ u k) ⁻¹' t) ∂μ := by
    refine lintegral_congr fun ω ↦ hslice ω
  rw [hslice_int]
  have hint_t : ∫⁻ ω : Ω, ν (Prod.mk ω ⁻¹'
      ((fun p : Ω × (Fin (N + 1) → ℝ) ↦ p.2 k) ⁻¹' t)) ∂μ =
      ν ((fun u : Fin (N + 1) → ℝ ↦ u k) ⁻¹' t) := by
    have hct : ∀ ω : Ω, ν (Prod.mk ω ⁻¹'
        ((fun p : Ω × (Fin (N + 1) → ℝ) ↦ p.2 k) ⁻¹' t)) =
        ν ((fun u : Fin (N + 1) → ℝ ↦ u k) ⁻¹' t) := fun _ ↦ rfl
    simp_rw [hct, lintegral_const, measure_univ, mul_one]
  rw [hint_t, lintegral_mul_const _ (measurable_measure_prodMk_left hs_m)]

private lemma bernoulliHomMeasure_fin_real_singleton (n : ℕ) (q : unitInterval)
    (y : Fin n → Bool) :
    (bernoulliHomMeasure (Fin n) q).real {y} =
      ∏ i : Fin n, if y i then (q : ℝ) else 1 - (q : ℝ) := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]

private lemma pushforward_isOneDependentPrefix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (X : Fin (N + 1) → Ω → Bool)
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : IsOneDependentPrefix μ X) :
    IsOneDependentPrefix (μ.map (fun ω j ↦ X j ω)) (fun j x ↦ x j) := by
  let φ : Ω → Fin (N + 1) → Bool := fun ω j ↦ X j ω
  have hφ : Measurable φ := Measurable.of_eval hX_meas
  intro j
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [Measure.map_apply hφ ((hs.preimage (measurable_pi_apply j)).inter
      (ht.preimage (Measurable.of_eval fun i ↦ measurable_pi_apply _))),
    Measure.map_apply hφ (hs.preimage (measurable_pi_apply j)),
    Measure.map_apply hφ (ht.preimage (Measurable.of_eval fun i ↦ measurable_pi_apply _))]
  exact (hX_indep j).measure_inter_preimage_eq_mul s t hs ht

private lemma exists_canonical_bernoulliHomMeasure_coupling_lt_one
    {N : ℕ} (ν : Measure (Fin (N + 1) → Bool)) [IsProbabilityMeasure ν]
    (h_indep : IsOneDependentPrefix ν (fun j x ↦ x j))
    {q : unitInterval} (hq_half : (1 / 2 : ℝ) ≤ (q : ℝ)) (hq_lt : (q : ℝ) < 1)
    (hle : ∀ j : Fin (N + 1), ν.real {x | x j = false} ≤ (1 - (q : ℝ)) ^ 2) :
    ∃ F : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) → Fin (N + 1) → Bool,
      Measurable F ∧
      (∀ x u j, F (x, u) j ≤ x j) ∧
      HasLaw F (bernoulliHomMeasure (Fin (N + 1)) q)
        (ν.prod (Measure.pi fun _ : Fin (N + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have hρ_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitUniform
  let ρ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let νU : Measure (Fin (N + 1) → ℝ) := Measure.pi (fun _ : Fin (N + 1) ↦ ρ)
  let P : Measure ((Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ)) := ν.prod νU
  have hq_pos : 0 < (q : ℝ) := by linarith
  have h1q_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr hq_lt
  have hprefix : ∀ (k : ℕ) (hk : k ≤ N + 1),
      ∃ g : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) → Fin k → Bool,
        Measurable g ∧
        (∀ (i : Fin k) x u, g (x, u) i ≤ x ⟨i.val, by omega⟩) ∧
        (∀ (r : ℕ) (hr : r ≤ k) x x' u u',
          (∀ i : Fin r, x ⟨i.val, by omega⟩ = x' ⟨i.val, by omega⟩) →
          (∀ i : Fin r, u ⟨i.val, by omega⟩ = u' ⟨i.val, by omega⟩) →
          ∀ i : Fin r, g (x, u) ⟨i.val, by omega⟩ = g (x', u') ⟨i.val, by omega⟩) ∧
        HasLaw g (bernoulliHomMeasure (Fin k) q) P := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ Fin.elim0, measurable_const, fun i ↦ Fin.elim0 i,
        fun r hr _ _ _ _ _ _ i ↦ by have hi := i.isLt; exfalso; omega, ?_⟩
      refine ⟨aemeasurable_const, Measure.ext_of_singleton fun y ↦ ?_⟩
      have hy : y = Fin.elim0 := Subsingleton.elim y Fin.elim0
      subst hy
      have hpre : (fun _ : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) ↦
          (Fin.elim0 : Fin 0 → Bool)) ⁻¹' {Fin.elim0} = Set.univ := by ext; simp
      rw [Measure.map_apply measurable_const (measurableSet_singleton _), hpre, measure_univ,
        bernoulliHomMeasure_def, bernoulliProdMeasure_singleton]
      simp
    | succ k ih =>
      intro hk1
      obtain ⟨g, hg_meas, hg_le, hg_pref, hg_law⟩ := ih (by omega)
      let jk : Fin (N + 1) := ⟨k, hk1⟩
      let A : (Fin k → Bool) → Set ((Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ)) :=
        fun y ↦ {p | g p = y}
      have hA_meas : ∀ y, MeasurableSet (A y) := fun y ↦
        (measurableSet_singleton y).preimage hg_meas
      have hA_prob : ∀ y : Fin k → Bool,
          P.real (A y) = ∏ i : Fin k, if y i then (q : ℝ) else 1 - (q : ℝ) := fun y ↦ by
        have hpre : A y = g ⁻¹' {y} := rfl
        rw [hpre, measureReal_def, ← Measure.map_apply hg_meas (measurableSet_singleton y),
          hg_law.map_eq, ← measureReal_def, bernoulliHomMeasure_fin_real_singleton]
      have hA_pos : ∀ y : Fin k → Bool, 0 < P.real (A y) := fun y ↦ by
        rw [hA_prob y]
        exact Finset.prod_pos fun i _ ↦ by cases y i <;> simp [hq_pos, h1q_pos]
      let pCond : (Fin k → Bool) → ℝ :=
        fun y ↦ P.real (A y ∩ {p | p.1 jk = true}) / P.real (A y)
      have hq_le_pCond : ∀ y, (q : ℝ) ≤ pCond y := by
        intro y
        have hpart : P.real (A y ∩ {p | p.1 jk = true}) +
            P.real (A y ∩ {p | p.1 jk = false}) = P.real (A y) := by
          have hmT : MeasurableSet {p : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) | p.1 jk = true} :=
            (measurableSet_singleton true).preimage ((measurable_pi_apply jk).comp measurable_fst)
          have hcompl : A y ∩ {p | p.1 jk = false} = A y \ (A y ∩ {p | p.1 jk = true}) := by
            ext p; cases hp : p.1 jk <;> simp [hp]
          rw [hcompl, measureReal_sdiff Set.inter_subset_left ((hA_meas y).inter hmT)
            (measure_ne_top _ _)]
          ring
        have hfalse_le : P.real (A y ∩ {p | p.1 jk = false}) ≤ (1 - (q : ℝ)) * P.real (A y) := by
          have hmf : P.real {p : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) | p.1 jk = false} =
              ν.real {x | x jk = false} := by
            have hset : {x : Fin (N + 1) → Bool | x jk = false} = (fun x ↦ x jk) ⁻¹' {false} :=
              rfl
            have hpre : {p : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) | p.1 jk = false} =
                Prod.fst ⁻¹' {x | x jk = false} := rfl
            rw [hpre, measureReal_def, ← Measure.map_apply measurable_fst
                (hset ▸ (measurableSet_singleton false).preimage (measurable_pi_apply jk)),
              Measure.map_fst_prod, measure_univ, one_smul, measureReal_def]
          cases k with
          | zero =>
            have hA_univ : A y = Set.univ := by ext p; simp [A, Subsingleton.elim (g p) y]
            have hPunv : P.real Set.univ = 1 := by simp [measureReal_def]
            simp only [hA_univ, Set.univ_inter, hPunv, mul_one, hmf]
            calc ν.real {x | x jk = false}
              _ ≤ (1 - (q : ℝ)) ^ 2 := hle jk
              _ = (1 - (q : ℝ)) * (1 - (q : ℝ)) := sq (1 - (q : ℝ))
              _ ≤ (1 - (q : ℝ)) * 1 := mul_le_mul_of_nonneg_left
                  (by linarith [q.property.1]) h1q_pos.le
              _ = 1 - (q : ℝ) := mul_one _
          | succ k' =>
            let y' : Fin k' → Bool := Fin.init y
            let gPrev : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) → Fin k' → Bool :=
              fun p i ↦ g p (Fin.castSucc i)
            let A' : Set ((Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ)) := {p | gPrev p = y'}
            have hA_sub : A y ⊆ A' := fun p hp ↦ by ext i; exact congrFun hp (Fin.castSucc i)
            have hA_ge : (1 - (q : ℝ)) * P.real A' ≤ P.real (A y) := by
              have hgPrev_meas : Measurable gPrev :=
                Measurable.of_eval fun i ↦ (measurable_pi_apply (Fin.castSucc i)).comp hg_meas
              have hgPrev_law : HasLaw gPrev (bernoulliHomMeasure (Fin k') q) P := by
                refine ⟨hgPrev_meas.aemeasurable, Measure.ext_of_singleton fun z ↦ ?_⟩
                have hpre : gPrev ⁻¹' {z} = g ⁻¹' {Fin.snoc z true, Fin.snoc z false} := by
                  ext p
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
                  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
                  · have : Fin.init (g p) = z := h
                    rw [← Fin.snoc_init_self (g p), this]
                    cases g p (Fin.last k') <;> simp
                  · rcases h with h | h <;> ext i <;> simp [gPrev, h]
                have hmeas_snoc : MeasurableSet ({Fin.snoc z true, Fin.snoc z false} :
                    Set (Fin (k' + 1) → Bool)) := (measurableSet_singleton _).insert _
                rw [Measure.map_apply hgPrev_meas (measurableSet_singleton z),
                  hpre, ← Measure.map_apply hg_meas hmeas_snoc, hg_law.map_eq,
                  ← ENNReal.ofReal_toReal (measure_ne_top _ _),
                  ← ENNReal.ofReal_toReal (measure_ne_top (bernoulliHomMeasure (Fin k') q) _),
                  ← measureReal_def, ← measureReal_def]
                congr 1
                have hdisj_tf :
                    (Fin.snoc z (true : Bool) : Fin (k' + 1) → Bool) ≠
                      Fin.snoc z (false : Bool) := fun h ↦ by
                  have hlast := congrFun h (Fin.last k')
                  simp only [Fin.snoc_last] at hlast
                  exact Bool.noConfusion hlast.symm
                have hunion : ({Fin.snoc z (true : Bool), Fin.snoc z (false : Bool)} :
                    Set (Fin (k' + 1) → Bool)) =
                    {Fin.snoc z (true : Bool)} ∪ {Fin.snoc z (false : Bool)} := by
                  ext; simp [or_comm]
                rw [hunion, measureReal_union (Set.disjoint_singleton.mpr hdisj_tf)
                  (measurableSet_singleton _), bernoulliHomMeasure_fin_real_singleton,
                  bernoulliHomMeasure_fin_real_singleton, bernoulliHomMeasure_fin_real_singleton,
                  Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
                simp only [Fin.snoc_castSucc, Fin.snoc_last, ite_true, Bool.false_eq_true,
                  ite_false]
                ring
              have hA'_prob : P.real A' =
                  ∏ i : Fin k', if y' i then (q : ℝ) else 1 - (q : ℝ) := by
                have hpreA' : A' = gPrev ⁻¹' {y'} := rfl
                rw [hpreA', measureReal_def,
                  ← Measure.map_apply hgPrev_meas (measurableSet_singleton y'),
                  hgPrev_law.map_eq, ← measureReal_def, bernoulliHomMeasure_fin_real_singleton]
              rw [hA_prob y, hA'_prob, Fin.prod_univ_castSucc]
              have hprod_nn :
                  0 ≤ ∏ i : Fin k', if y (Fin.castSucc i) then (q : ℝ) else 1 - (q : ℝ) :=
                Finset.prod_nonneg fun i _ ↦ by
                  cases y (Fin.castSucc i)
                  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
                  · simp only [↓reduceIte]; exact hq_pos.le
              have hprod_eq :
                  (∏ i : Fin k', if y' i then (q : ℝ) else 1 - (q : ℝ)) =
                    ∏ i : Fin k', if y (Fin.castSucc i) then (q : ℝ) else 1 - (q : ℝ) := rfl
              rw [hprod_eq, mul_comm (1 - (q : ℝ))]
              refine mul_le_mul_of_nonneg_left ?_ hprod_nn
              cases y (Fin.last k')
              · simp
              · simp; linarith
            let projPrev : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) →
                (Fin k' → Bool) × (Fin k' → ℝ) :=
              fun p ↦ (fun i ↦ p.1 ⟨i.val, by omega⟩, fun i ↦ p.2 ⟨i.val, by omega⟩)
            let gPrevMap : (Fin k' → Bool) × (Fin k' → ℝ) → Fin k' → Bool := fun z i ↦
              g (fun j ↦ if hj : j.val < k' then z.1 ⟨j.val, hj⟩ else false,
                 fun j ↦ if hj : j.val < k' then z.2 ⟨j.val, hj⟩ else 0)
                ⟨i.val, by omega⟩
            have hgPrev_eq : gPrev = gPrevMap ∘ projPrev := by
              ext p i
              exact hg_pref k' (by omega) p.1 _ p.2 _
                (fun r ↦ by simp [projPrev]) (fun r ↦ by simp [projPrev]) i
            have hgPrevMap_meas : Measurable gPrevMap := by
              refine Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp (hg_meas.comp ?_)
              refine (Measurable.of_eval fun j ↦ ?_).prodMk (Measurable.of_eval fun j ↦ ?_)
              · by_cases hj : j.val < k'
                · simp only [hj, ↓reduceDIte]
                  exact (measurable_pi_apply (⟨j.val, hj⟩ : Fin k')).comp measurable_fst
                · simp only [hj, ↓reduceDIte]; exact measurable_const
              · by_cases hj : j.val < k'
                · simp only [hj, ↓reduceDIte]
                  exact (measurable_pi_apply (⟨j.val, hj⟩ : Fin k')).comp measurable_snd
                · simp only [hj, ↓reduceDIte]; exact measurable_const
            have hind_ext : IndepFun (fun p : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) ↦ p.1 jk)
                (fun p ↦ (fun i : Fin k' ↦ p.1 ⟨i.val, by omega⟩, p.2)) P :=
              indepFun_prod_fst_pair (h_indep jk) (measurable_pi_apply jk)
                (Measurable.of_eval fun i ↦ measurable_pi_apply _) measurable_id
            have hproj_comp : projPrev =
                (fun z : (Fin k' → Bool) × (Fin (N + 1) → ℝ) ↦
                  (z.1, fun i : Fin k' ↦ z.2 ⟨i.val, by omega⟩)) ∘
                  (fun p : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) ↦
                    (fun i : Fin k' ↦ p.1 ⟨i.val, by omega⟩, p.2)) := rfl
            have hind_gPrev : IndepFun
                (fun p : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) ↦ p.1 jk) gPrev P := by
              rw [hgPrev_eq, hproj_comp]
              exact hind_ext.comp measurable_id (hgPrevMap_meas.comp (measurable_fst.prodMk
                ((Measurable.of_eval fun i ↦ measurable_pi_apply _).comp measurable_snd)))
            have hinter_eq : A' ∩ {p | p.1 jk = false} =
                (fun p ↦ p.1 jk) ⁻¹' {false} ∩ gPrev ⁻¹' {y'} := by
              ext p; simp only [A', Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
                Set.mem_singleton_iff, and_comm]
            have hind_mul : P.real (A' ∩ {p | p.1 jk = false}) =
                P.real {p | p.1 jk = false} * P.real A' := by
              rw [hinter_eq, measureReal_def,
                hind_gPrev.measure_inter_preimage_eq_mul {false} {y'}
                  (measurableSet_singleton false) (measurableSet_singleton y'),
                ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
              rfl
            calc P.real (A y ∩ {p | p.1 jk = false})
              _ ≤ P.real (A' ∩ {p | p.1 jk = false}) :=
                  measureReal_mono (Set.inter_subset_inter_left _ hA_sub) (measure_ne_top _ _)
              _ = ν.real {x | x jk = false} * P.real A' := by rw [hind_mul, hmf]
              _ ≤ (1 - (q : ℝ)) ^ 2 * P.real A' :=
                  mul_le_mul_of_nonneg_right (hle jk) measureReal_nonneg
              _ = (1 - (q : ℝ)) * ((1 - (q : ℝ)) * P.real A') := by ring
              _ ≤ (1 - (q : ℝ)) * P.real (A y) := mul_le_mul_of_nonneg_left hA_ge h1q_pos.le
        dsimp only [pCond]
        rw [le_div_iff₀ (hA_pos y)]
        linarith
      let next : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) → Bool :=
        fun p ↦ decide (p.1 jk = true ∧ p.2 jk ≤ (q : ℝ) / pCond (g p))
      let gNext : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) → Fin (k + 1) → Bool :=
        fun p ↦ Fin.snoc (g p) (next p)
      have hnext_meas : Measurable next := by
        refine measurable_bool_of_true ?_
        have htrue : next ⁻¹' {true} = {p | p.1 jk = true} ∩
            ⋃ y : Fin k → Bool, A y ∩ {p | p.2 jk ≤ (q : ℝ) / pCond y} := by
          ext p
          simp only [Set.mem_preimage, Set.mem_singleton_iff, next, decide_eq_true_eq,
            Set.mem_inter_iff, Set.mem_iUnion, A, Set.mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, g p, rfl, h2⟩, fun ⟨h1, y, hy, h2⟩ ↦ ⟨h1, hy ▸ h2⟩⟩
        rw [htrue]
        refine ((measurableSet_singleton true).preimage
          ((measurable_pi_apply jk).comp measurable_fst)).inter ?_
        exact MeasurableSet.iUnion fun y ↦ (hA_meas y).inter
          (measurableSet_Iic.preimage ((measurable_pi_apply jk).comp measurable_snd))
      have hgNext_meas : Measurable gNext := by
        refine Measurable.of_eval fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [gNext, Fin.snoc_last]; exact hnext_meas
        · simp only [gNext, Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp hg_meas
      have hgNext_le : ∀ (i : Fin (k + 1)) x u, gNext (x, u) i ≤ x ⟨i.val, by omega⟩ := by
        intro i x u
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [gNext, Fin.snoc_last, next, jk, Fin.val_last]
          change decide (x ⟨k, hk1⟩ = true ∧ u ⟨k, hk1⟩ ≤ (q : ℝ) / pCond (g (x, u))) ≤
            x ⟨k, hk1⟩
          cases hxk : x ⟨k, hk1⟩
          · exact Bool.false_le false
          · exact Bool.le_true _
        · simpa [gNext] using hg_le j x u
      have hgNext_pref : ∀ (r : ℕ) (hr : r ≤ k + 1) x x' u u',
          (∀ i : Fin r, x ⟨i.val, by omega⟩ = x' ⟨i.val, by omega⟩) →
          (∀ i : Fin r, u ⟨i.val, by omega⟩ = u' ⟨i.val, by omega⟩) →
          ∀ i : Fin r, gNext (x, u) ⟨i.val, by omega⟩ = gNext (x', u') ⟨i.val, by omega⟩ := by
        intro r hr x x' u u' hx hu i
        by_cases hrk : r ≤ k
        · have h_eq : (⟨i.val, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨i.val, by omega⟩ := rfl
          rw [h_eq]
          simpa only [gNext, Fin.snoc_castSucc] using hg_pref r hrk x x' u u' hx hu i
        · obtain rfl : r = k + 1 := by omega
          by_cases hik : i.val < k
          · have h_eq : (⟨i.val, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨i.val, hik⟩ := rfl
            rw [h_eq]
            simpa only [gNext, Fin.snoc_castSucc] using hg_pref k le_rfl x x' u u'
              (fun j ↦ hx ⟨j.val, by omega⟩) (fun j ↦ hu ⟨j.val, by omega⟩) ⟨i.val, hik⟩
          · have hi_eq : (⟨i.val, by omega⟩ : Fin (k + 1)) = Fin.last k := by
              ext; exact le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.le_of_not_lt hik)
            rw [hi_eq]
            have hg_eq : g (x, u) = g (x', u') := funext fun j ↦
              hg_pref k le_rfl x x' u u'
                (fun m ↦ hx ⟨m.val, by omega⟩) (fun m ↦ hu ⟨m.val, by omega⟩) j
            have hxk := hx ⟨k, Nat.lt_succ_self k⟩
            have huk := hu ⟨k, Nat.lt_succ_self k⟩
            simp [gNext, next, jk, hg_eq, hxk, huk]
      have hgNext_law : HasLaw gNext (bernoulliHomMeasure (Fin (k + 1)) q) P := by
        refine ⟨hgNext_meas.aemeasurable, Measure.ext_of_singleton fun z ↦ ?_⟩
        let y : Fin k → Bool := Fin.init z
        let b : Bool := z (Fin.last k)
        have hz_snoc : z = Fin.snoc y b := (Fin.snoc_init_self z).symm
        have htrue_prob : P.real (A y ∩ {p | next p = true}) = (q : ℝ) * P.real (A y) := by
          let c : ℝ := (q : ℝ) / pCond y
          have hpCond_pos : 0 < pCond y := lt_of_lt_of_le hq_pos (hq_le_pCond y)
          have hc0 : 0 ≤ c := div_nonneg hq_pos.le hpCond_pos.le
          have hc1 : c ≤ 1 := (div_le_one hpCond_pos).mpr (hq_le_pCond y)
          have hpre_eq : A y ∩ {p | next p = true} =
              (A y ∩ {p | p.1 jk = true}) ∩ {p | p.2 jk ≤ c} := by
            ext p
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, next, decide_eq_true_eq, c]
            exact ⟨fun ⟨hpA, hp1, hp2⟩ ↦ ⟨⟨hpA, hp1⟩, by rwa [show g p = y from hpA] at hp2⟩,
              fun ⟨⟨hpA, hp1⟩, hp2⟩ ↦ ⟨hpA, hp1, by rwa [show g p = y from hpA]⟩⟩
          let gMap : (Fin (N + 1) → Bool) × (Fin k → ℝ) → Fin k → Bool := fun z ↦
            g (z.1, fun j ↦ if hj : j.val < k then z.2 ⟨j.val, hj⟩ else 0)
          have hgMap_meas : Measurable gMap := by
            refine hg_meas.comp (measurable_fst.prodMk (Measurable.of_eval fun j ↦ ?_))
            by_cases hj : j.val < k
            · simp only [hj, ↓reduceDIte]
              exact (measurable_pi_apply (⟨j.val, hj⟩ : Fin k)).comp measurable_snd
            · simp only [hj, ↓reduceDIte]; exact measurable_const
          have hg_factor : g = gMap ∘
              (fun p : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) ↦
                (p.1, fun i : Fin k ↦ p.2 ⟨i.val, by omega⟩)) := by
            ext p i
            exact hg_pref k le_rfl p.1 p.1 p.2 _ (fun _ ↦ rfl) (fun j ↦ by simp) i
          have h_ind_jk : IndepFun
              (fun p : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) ↦ (g p, p.1 jk))
              (fun p ↦ p.2 jk) P := by
            have hcomp : (fun p : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) ↦ (g p, p.1 jk)) =
                (fun z : (Fin (N + 1) → Bool) × (Fin k → ℝ) ↦ (gMap z, z.1 jk)) ∘
                  (fun p ↦ (p.1, fun i : Fin k ↦ p.2 ⟨i.val, by omega⟩)) := by
              ext p
              · exact congrFun (congrFun hg_factor p) _
              · rfl
            rw [hcomp]
            exact (indepFun_prod_prefix_snd_eval (μ := ν) (ρ := ρ) (k := jk)).comp
              (hgMap_meas.prodMk ((measurable_pi_apply jk).comp measurable_fst)) measurable_id
          have hleft_pre : A y ∩ {p | p.1 jk = true} =
              (fun p ↦ (g p, p.1 jk)) ⁻¹' {(y, true)} := by
            ext p; simp [A, Prod.ext_iff]
          have hright_pre : {p : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) | p.2 jk ≤ c} =
              (fun p ↦ p.2 jk) ⁻¹' Set.Iic c := rfl
          have hmul := h_ind_jk.measure_inter_preimage_eq_mul {(y, true)} (Set.Iic c)
            (measurableSet_singleton _) measurableSet_Iic
          rw [hpre_eq, measureReal_def, hleft_pre, hright_pre, hmul, ENNReal.toReal_mul,
            ← measureReal_def, ← measureReal_def, ← hleft_pre, ← hright_pre]
          have h_c_prob : P.real {p | p.2 jk ≤ c} = c := by
            have hpre_u : {p : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) | p.2 jk ≤ c} =
                ((fun u : Fin (N + 1) → ℝ ↦ u jk) ∘ Prod.snd) ⁻¹' Set.Iic c := rfl
            have hlaw_u :
                (P.map ((fun u : Fin (N + 1) → ℝ ↦ u jk) ∘ Prod.snd)) = ρ := by
              rw [← Measure.map_map (measurable_pi_apply jk) measurable_snd,
                Measure.map_snd_prod, measure_univ, one_smul]
              exact (measurePreserving_eval (fun _ : Fin (N + 1) ↦ ρ) jk).map_eq
            rw [hpre_u, measureReal_def, ← Measure.map_apply
              ((measurable_pi_apply jk).comp measurable_snd) measurableSet_Iic,
              hlaw_u, ← measureReal_def]
            exact unitUniform_real_Iic hc0 hc1
          rw [h_c_prob]
          have h_cond_eq : P.real (A y ∩ {p | p.1 jk = true}) = pCond y * P.real (A y) :=
            (div_mul_cancel₀ _ (hA_pos y).ne').symm
          rw [h_cond_eq]
          dsimp only [c]
          field_simp [hpCond_pos.ne']
        have hfalse_prob : P.real (A y ∩ {p | next p = false}) = (1 - (q : ℝ)) * P.real (A y) := by
          have hdiff : A y ∩ {p | next p = false} = A y \ (A y ∩ (next ⁻¹' {true})) := by
            ext p; cases hp : next p <;> simp [hp]
          rw [hdiff, measureReal_sdiff Set.inter_subset_left
            ((hA_meas y).inter ((measurableSet_singleton true).preimage hnext_meas))
            (measure_ne_top _ _)]
          change P.real (A y) - P.real (A y ∩ {p | next p = true}) = (1 - (q : ℝ)) * P.real (A y)
          rw [htrue_prob]
          ring
        have hpre_z : gNext ⁻¹' {z} = A y ∩ {p | next p = b} := by
          ext p
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, A,
            Set.mem_ofPred_eq, gNext]
          rw [hz_snoc]
          refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
          · have := congrArg Fin.init h
            simpa only [Fin.init_snoc] using this
          · have := congrFun h (Fin.last k)
            simpa only [Fin.snoc_last] using this
          · rw [h1, h2]
        rw [Measure.map_apply hgNext_meas (measurableSet_singleton z),
          ← ENNReal.ofReal_toReal (measure_ne_top P _),
          ← ENNReal.ofReal_toReal (measure_ne_top (bernoulliHomMeasure (Fin (k + 1)) q) _),
          ← measureReal_def, ← measureReal_def, hpre_z]
        congr 1
        rw [bernoulliHomMeasure_fin_real_singleton, Fin.prod_univ_castSucc, hz_snoc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [(hA_prob y).symm, mul_comm (P.real (A y))]
        cases hb : b
        · simp [hfalse_prob]
        · simp [htrue_prob]
      exact ⟨gNext, hgNext_meas, hgNext_le, hgNext_pref, hgNext_law⟩
  obtain ⟨g, hg_meas, hg_le, _, hg_law⟩ := hprefix (N + 1) le_rfl
  exact ⟨g, hg_meas, fun x u j ↦ hg_le j x u, hg_law⟩

private lemma exists_canonical_bernoulliHomMeasure_coupling
    {N : ℕ} (ν : Measure (Fin (N + 1) → Bool)) [IsProbabilityMeasure ν]
    (h_indep : IsOneDependentPrefix ν (fun j x ↦ x j))
    {q : unitInterval} (hq : (1 / 2 : ℝ) ≤ (q : ℝ))
    (hle : ∀ j : Fin (N + 1), ν.real {x | x j = false} ≤ (1 - (q : ℝ)) ^ 2) :
    ∃ F : (Fin (N + 1) → Bool) × (Fin (N + 1) → ℝ) → Fin (N + 1) → Bool,
      Measurable F ∧
      (∀ x u j, F (x, u) j ≤ x j) ∧
      HasLaw F (bernoulliHomMeasure (Fin (N + 1)) q)
        (ν.prod (Measure.pi fun _ : Fin (N + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  by_cases hq1 : (q : ℝ) = 1
  · have hq_eq : q = 1 := Subtype.ext hq1
    have hρ_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      isProbabilityMeasure_unitUniform
    refine ⟨Prod.fst, measurable_fst, fun x u j ↦ le_rfl, measurable_fst.aemeasurable, ?_⟩
    rw [← Function.id_comp Prod.fst, ← Measure.map_map measurable_id measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id, hq_eq, bernoulliHomMeasure_one]
    refine Measure.ext_of_singleton fun x ↦ ?_
    have hnull_j : ∀ j : Fin (N + 1), ν {z | z j = false} = 0 := fun j ↦ by
      have h0 := hle j
      rw [hq1, sub_self, sq, mul_zero] at h0
      have hreal0 : ν.real {z | z j = false} = 0 := le_antisymm h0 measureReal_nonneg
      exact (MeasureTheory.measureReal_eq_zero_iff (μ := ν) (s := {z | z j = false})
        (measure_ne_top _ _)).mp hreal0
    by_cases hx : x = fun _ ↦ true
    · subst hx
      have hcompl : ({(fun _ : Fin (N + 1) ↦ true)} : Set (Fin (N + 1) → Bool))ᶜ =
          ⋃ j : Fin (N + 1), {z | z j = false} := by ext z; simp [funext_iff]
      have hzero : ν ({(fun _ : Fin (N + 1) ↦ true)}ᶜ) = 0 := by
        rw [hcompl]; exact measure_iUnion_null hnull_j
      have h1 : ν {fun _ : Fin (N + 1) ↦ true} = 1 := by
        have hpc := prob_compl_eq_one_sub (μ := ν)
          (measurableSet_singleton (fun _ : Fin (N + 1) ↦ true))
        rw [hzero] at hpc
        have hsub : ν {fun _ : Fin (N + 1) ↦ true} ≤ 1 := prob_le_one
        exact le_antisymm hsub (tsub_eq_zero_iff_le.mp hpc.symm)
      rw [h1, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    · obtain ⟨j, hj⟩ : ∃ j : Fin (N + 1), x j = false := by
        by_contra h; push Not at h
        exact hx (funext fun j ↦ Bool.eq_true_of_not_eq_false (h j))
      rw [measure_mono_null (fun z hz ↦ by simp only [Set.mem_singleton_iff] at hz; rwa [hz])
        (hnull_j j), Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr fun h ↦ hx h.symm)]
  · exact exists_canonical_bernoulliHomMeasure_coupling_lt_one ν h_indep hq
      (lt_of_le_of_ne q.property.2 hq1) hle

/-- **Finite-prefix 1-dependent domination coupling**: given a $1$-dependent finite Boolean
sequence $X : \mathrm{Fin}\,(N + 1) \to \Omega \to \mathrm{Bool}$ under $\mu$ and $q \in [1/2, 1]$
such that $\mu\{X_j = \mathrm{false}\} \le (1 - q)^2$ for all $j$, there exists a measurable
family $Y : \mathrm{Fin}\,(N + 1) \to (\Omega \times (\mathrm{Fin}\,(N + 1) \to \mathbb{R})) \to
\mathrm{Bool}$ satisfying $Y_j \le X_j \circ \mathrm{fst}$ everywhere and having joint law
`bernoulliHomMeasure (Fin (N + 1)) q` under
$\mu \otimes \bigotimes_{j} \mathrm{Unif}[0, 1]$. -/
theorem exists_bernoulliHomMeasure_coupling_of_isOneDependentPrefix
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : ℕ} (X : Fin (N + 1) → Ω → Bool) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : IsOneDependentPrefix μ X) {q : unitInterval} (hq : (1 / 2 : ℝ) ≤ (q : ℝ))
    (hle : ∀ j : Fin (N + 1), μ.real {ω | X j ω = false} ≤ (1 - (q : ℝ)) ^ 2) :
    ∃ Y : Fin (N + 1) → (Ω × (Fin (N + 1) → ℝ)) → Bool,
      (∀ j, Measurable (Y j)) ∧
      (∀ j p, Y j p ≤ X j p.1) ∧
      HasLaw (fun p j ↦ Y j p) (bernoulliHomMeasure (Fin (N + 1)) q)
        (μ.prod (Measure.pi fun _ : Fin (N + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have hρ_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitUniform
  let φ : Ω → Fin (N + 1) → Bool := fun ω j ↦ X j ω
  have hφ : Measurable φ := Measurable.of_eval hX_meas
  let ν : Measure (Fin (N + 1) → Bool) := μ.map φ
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  have hν_le : ∀ j : Fin (N + 1), ν.real {x | x j = false} ≤ (1 - (q : ℝ)) ^ 2 := fun j ↦ by
    have hset : {x : Fin (N + 1) → Bool | x j = false} = (fun x ↦ x j) ⁻¹' {false} := rfl
    rw [measureReal_def, hset, Measure.map_apply hφ
      ((measurableSet_singleton false).preimage (measurable_pi_apply j)), ← measureReal_def]
    exact hle j
  obtain ⟨F, hF_meas, hF_le, hF_law⟩ := exists_canonical_bernoulliHomMeasure_coupling ν
    (pushforward_isOneDependentPrefix μ X hX_meas hX_indep) hq hν_le
  let νU := Measure.pi (fun _ : Fin (N + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1))
  let Y : Fin (N + 1) → (Ω × (Fin (N + 1) → ℝ)) → Bool := fun j p ↦ F (φ p.1, p.2) j
  refine ⟨Y, fun j ↦ (measurable_pi_apply j).comp (hF_meas.comp
      ((hφ.comp measurable_fst).prodMk measurable_snd)),
    fun j p ↦ hF_le (φ p.1) p.2 j, ?_⟩
  have hprod_law : HasLaw (fun p : Ω × (Fin (N + 1) → ℝ) ↦ (φ p.1, p.2)) (ν.prod νU)
      (μ.prod νU) := by
    refine ⟨((hφ.comp measurable_fst).prodMk measurable_snd).aemeasurable, ?_⟩
    rw [show (fun p : Ω × (Fin (N + 1) → ℝ) ↦ (φ p.1, p.2)) = Prod.map φ id from rfl,
      ← Measure.map_prod_map μ νU hφ measurable_id, Measure.map_id]
  simpa [Y, Function.comp_def] using hF_law.comp hprod_law

/-- **Upper-set stochastic domination for 1-dependent finite sequences**: under the hypotheses of
`exists_bernoulliHomMeasure_coupling_of_isOneDependentPrefix`, for every measurable increasing event
$U \subseteq (\mathrm{Fin}\,(N + 1) \to \mathrm{Bool})$,
$\mathbb{P}_q(U) \le \mu\{\omega \mid (j \mapsto X_j(\omega)) \in U\}$. -/
theorem bernoulliHomMeasure_real_le_of_isOneDependentPrefix
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : ℕ} (X : Fin (N + 1) → Ω → Bool) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : IsOneDependentPrefix μ X) {q : unitInterval} (hq : (1 / 2 : ℝ) ≤ (q : ℝ))
    (hle : ∀ j : Fin (N + 1), μ.real {ω | X j ω = false} ≤ (1 - (q : ℝ)) ^ 2)
    {U : Set (Fin (N + 1) → Bool)} (hU : IsUpperSet U) (hmU : MeasurableSet U) :
    (bernoulliHomMeasure (Fin (N + 1)) q).real U ≤ μ.real {ω | (fun j ↦ X j ω) ∈ U} := by
  have hρ_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitUniform
  let νU := Measure.pi (fun _ : Fin (N + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1))
  obtain ⟨Y, hY_meas, hY_le, hY_law⟩ :=
    exists_bernoulliHomMeasure_coupling_of_isOneDependentPrefix μ X hX_meas hX_indep hq hle
  have hY_vec_meas : Measurable (fun p : Ω × (Fin (N + 1) → ℝ) ↦ fun j ↦ Y j p) :=
    Measurable.of_eval hY_meas
  have hX_vec_meas : Measurable (fun ω ↦ fun j ↦ X j ω) := Measurable.of_eval hX_meas
  have hsub : (fun p ↦ fun j ↦ Y j p) ⁻¹' U ⊆ Prod.fst ⁻¹' ((fun ω j ↦ X j ω) ⁻¹' U) :=
    fun p hp ↦ hU (fun j ↦ hY_le j p) hp
  rw [← hY_law.map_eq, measureReal_def, Measure.map_apply hY_vec_meas hmU, ← measureReal_def]
  calc (μ.prod νU).real ((fun p j ↦ Y j p) ⁻¹' U)
    _ ≤ (μ.prod νU).real (Prod.fst ⁻¹' ((fun ω j ↦ X j ω) ⁻¹' U)) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = μ.real {ω | (fun j ↦ X j ω) ∈ U} := by
        rw [measureReal_def, ← Measure.map_apply measurable_fst (hmU.preimage hX_vec_meas),
          Measure.map_fst_prod, measure_univ, one_smul, ← measureReal_def]
        rfl

/-- **Row-wise independent 1-dependent domination coupling**: combining mutually independent
$1$-dependent rows $(X_{r, j})_{j}$ over $r \in \mathrm{Fin}\, R$ yields a measurable family
$(Y_{r, j})$ on the enlarged product space with $Y_{r, j} \le X_{r, j} \circ \mathrm{fst}$
everywhere and joint law `bernoulliHomMeasure (Fin R × Fin (L + 1)) q`. -/
theorem exists_bernoulliHomMeasure_rowwise_coupling
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {R L : ℕ} (X : Fin R → Fin (L + 1) → Ω → Bool)
    (hX_meas : ∀ r j, Measurable (X r j))
    (hX_rows : iIndepFun (fun r ω j ↦ X r j ω) μ)
    (hX_row_indep : ∀ r, IsOneDependentPrefix μ (X r))
    {q : unitInterval} (hq : (1 / 2 : ℝ) ≤ (q : ℝ))
    (hle : ∀ r j, μ.real {ω | X r j ω = false} ≤ (1 - (q : ℝ)) ^ 2) :
    ∃ Y : Fin R → Fin (L + 1) → (Ω × (Fin R → Fin (L + 1) → ℝ)) → Bool,
      (∀ r j, Measurable (Y r j)) ∧
      (∀ r j p, Y r j p ≤ X r j p.1) ∧
      HasLaw (fun p (rj : Fin R × Fin (L + 1)) ↦ Y rj.1 rj.2 p)
        (bernoulliHomMeasure (Fin R × Fin (L + 1)) q)
        (μ.prod (Measure.pi fun _ : Fin R ↦
          Measure.pi fun _ : Fin (L + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have hρ_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitUniform
  let ρ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let νRow : Measure (Fin (L + 1) → ℝ) := Measure.pi (fun _ : Fin (L + 1) ↦ ρ)
  let νAll : Measure (Fin R → Fin (L + 1) → ℝ) := Measure.pi (fun _ : Fin R ↦ νRow)
  let P : Measure (Ω × (Fin R → Fin (L + 1) → ℝ)) := μ.prod νAll
  have hrow_ex : ∀ r : Fin R,
      ∃ F : (Fin (L + 1) → Bool) × (Fin (L + 1) → ℝ) → Fin (L + 1) → Bool,
        Measurable F ∧ (∀ x u j, F (x, u) j ≤ x j) ∧
        HasLaw F (bernoulliHomMeasure (Fin (L + 1)) q)
          ((μ.map (fun ω j ↦ X r j ω)).prod νRow) := by
    intro r
    let φr : Ω → Fin (L + 1) → Bool := fun ω j ↦ X r j ω
    have hφr : Measurable φr := Measurable.of_eval (hX_meas r)
    let νr := μ.map φr
    have hνr_prob : IsProbabilityMeasure νr :=
      (Measure.isProbabilityMeasure_map_iff hφr.aemeasurable).mpr inferInstance
    have hνr_le : ∀ j, νr.real {x | x j = false} ≤ (1 - (q : ℝ)) ^ 2 := fun j ↦ by
      have hset : {x : Fin (L + 1) → Bool | x j = false} = (fun x ↦ x j) ⁻¹' {false} := rfl
      rw [measureReal_def, hset, Measure.map_apply hφr
        ((measurableSet_singleton false).preimage (measurable_pi_apply j)), ← measureReal_def]
      exact hle r j
    exact exists_canonical_bernoulliHomMeasure_coupling νr
      (pushforward_isOneDependentPrefix μ (X r) (hX_meas r) (hX_row_indep r)) hq hνr_le
  choose F hF_meas hF_le hF_law using hrow_ex
  let Y : Fin R → Fin (L + 1) → (Ω × (Fin R → Fin (L + 1) → ℝ)) → Bool :=
    fun r j p ↦ F r (fun i ↦ X r i p.1, p.2 r) j
  have hY_meas : ∀ r j, Measurable (Y r j) := fun r j ↦
    (measurable_pi_apply j).comp ((hF_meas r).comp
      (((Measurable.of_eval (hX_meas r)).comp measurable_fst).prodMk
        ((measurable_pi_apply r).comp measurable_snd)))
  let W : Fin R → (Ω × (Fin R → Fin (L + 1) → ℝ)) → (Fin (L + 1) → Bool) :=
    fun r p ↦ F r (fun i ↦ X r i p.1, p.2 r)
  have hW_law : ∀ r, HasLaw (W r) (bernoulliHomMeasure (Fin (L + 1)) q) P := by
    intro r
    let φr : Ω → Fin (L + 1) → Bool := fun ω j ↦ X r j ω
    have hφr : Measurable φr := Measurable.of_eval (hX_meas r)
    have hpair_law : HasLaw (fun p : Ω × (Fin R → Fin (L + 1) → ℝ) ↦ (φr p.1, p.2 r))
        ((μ.map φr).prod νRow) P := by
      have hind := indepFun_prod (μ := μ) (ν := νAll) hφr (measurable_pi_apply r)
      have hl1 : HasLaw (fun p : Ω × (Fin R → Fin (L + 1) → ℝ) ↦ φr p.1) (μ.map φr) P :=
        ⟨(hφr.comp measurable_fst).aemeasurable, by
          rw [← Function.comp_def φr Prod.fst, ← Measure.map_map hφr measurable_fst,
            Measure.map_fst_prod, measure_univ, one_smul]⟩
      have hl2 : HasLaw (fun p : Ω × (Fin R → Fin (L + 1) → ℝ) ↦ p.2 r) νRow P :=
        ⟨((measurable_pi_apply r).comp measurable_snd).aemeasurable, by
          rw [← Function.comp_def (fun u : Fin R → Fin (L + 1) → ℝ ↦ u r) Prod.snd,
            ← Measure.map_map (measurable_pi_apply r) measurable_snd,
            Measure.map_snd_prod, measure_univ, one_smul,
            (measurePreserving_eval (fun _ : Fin R ↦ νRow) r).map_eq]⟩
      exact hind.hasLaw_prod hl1 hl2
    simpa [W, φr, Function.comp_def] using (hF_law r).comp hpair_law
  have hPair_indep : iIndepFun (fun r (p : Ω × (Fin R → Fin (L + 1) → ℝ)) ↦
      (fun j ↦ X r j p.1, p.2 r)) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let E : Set (Ω × (Fin R → Fin (L + 1) → ℝ)) :=
      ⋂ r ∈ S, (fun p ↦ (fun j ↦ X r j p.1, p.2 r)) ⁻¹' (sets r)
    have hmeas_r : ∀ r ∈ S,
        MeasurableSet ((fun p : Ω × (Fin R → Fin (L + 1) → ℝ) ↦
          (fun j ↦ X r j p.1, p.2 r)) ⁻¹' (sets r)) := fun r hr ↦
      (hsets r hr).preimage (((Measurable.of_eval (hX_meas r)).comp measurable_fst).prodMk
        ((measurable_pi_apply r).comp measurable_snd))
    have hE_meas : MeasurableSet E := S.measurableSet_biInter hmeas_r
    rw [Measure.prod_apply_symm hE_meas]
    have hslice : ∀ u : Fin R → Fin (L + 1) → ℝ,
        μ ((fun ω ↦ (ω, u)) ⁻¹' E) =
          ∏ r ∈ S, μ {ω | (fun j ↦ X r j ω, u r) ∈ sets r} := by
      intro u
      have hpre_u : (fun ω ↦ (ω, u)) ⁻¹' E =
          ⋂ r ∈ S, (fun ω ↦ fun j ↦ X r j ω) ⁻¹' {x | (x, u r) ∈ sets r} := by
        ext ω; simp [E]
      rw [hpre_u]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX_rows) S
        (fun r hr ↦ (hsets r hr).preimage (measurable_id.prodMk measurable_const))
    simp_rw [hslice]
    let f : Fin R → (Fin (L + 1) → ℝ) → ℝ≥0∞ :=
      fun r x ↦ μ {ω | (fun j ↦ X r j ω, x) ∈ sets r}
    have hf_meas : ∀ r ∈ S, Measurable (f r) := fun r hr ↦
      measurable_measure_prodMk_right ((hsets r hr).preimage
        (((Measurable.of_eval (hX_meas r)).comp measurable_fst).prodMk measurable_snd))
    have h_fubini : ∀ (T : Finset (Fin R)), (∀ r ∈ T, Measurable (f r)) →
        ∫⁻ u : Fin R → Fin (L + 1) → ℝ, ∏ r ∈ T, f r (u r) ∂νAll =
          ∏ r ∈ T, ∫⁻ x : Fin (L + 1) → ℝ, f r x ∂νRow := by
      intro T
      induction T using Finset.induction with
      | empty => intro _; simp
      | @insert a T' haT' ih =>
        intro hT
        simp only [Finset.prod_insert haT']
        have hf_a : Measurable (fun u : Fin R → Fin (L + 1) → ℝ ↦ f a (u a)) :=
          (hT a (Finset.mem_insert_self a T')).comp (measurable_pi_apply a)
        have hf_T : Measurable (fun u : Fin R → Fin (L + 1) → ℝ ↦ ∏ r ∈ T', f r (u r)) :=
          Finset.measurable_prod T' fun r hr ↦
            (hT r (Finset.mem_insert_of_mem hr)).comp (measurable_pi_apply r)
        have hpi_ind : iIndepFun (fun r (u : Fin R → Fin (L + 1) → ℝ) ↦ u r) νAll :=
          iIndepFun_pi fun _ ↦ aemeasurable_id
        have h_ind_aT : IndepFun (fun u ↦ f a (u a)) (fun u ↦ ∏ r ∈ T', f r (u r)) νAll := by
          have hset := hpi_ind.indepFun_set {a} (T' : Set (Fin R))
            (Set.disjoint_singleton_left.mpr haT') (fun r ↦ measurable_pi_apply r)
          have hc1 : (fun u : Fin R → Fin (L + 1) → ℝ ↦ f a (u a)) =
              (fun z : ({a} : Set (Fin R)) → _ ↦ f a (z ⟨a, Set.mem_singleton a⟩)) ∘
                (fun u (r : ({a} : Set (Fin R))) ↦ u r.val) := rfl
          have hc2 : (fun u : Fin R → Fin (L + 1) → ℝ ↦ ∏ r ∈ T', f r (u r)) =
              (fun z : ↥(T' : Set (Fin R)) → (Fin (L + 1) → ℝ) ↦
                ∏ r : ↥(T' : Set (Fin R)), f r.val (z r)) ∘
                (fun u (r : ↥(T' : Set (Fin R))) ↦ u r.val) := by
            ext u; simp only [Function.comp_apply]
            exact (Finset.prod_coe_sort T' (fun r ↦ f r (u r))).symm
          rw [hc1, hc2]
          exact hset.comp ((hT a (Finset.mem_insert_self a T')).comp (measurable_pi_apply _))
            (Finset.measurable_prod Finset.univ fun r _ ↦
              (hT r.val (Finset.mem_insert_of_mem r.property)).comp (measurable_pi_apply r))
        have hmul_int :
            ∫⁻ (u : Fin R → Fin (L + 1) → ℝ), f a (u a) * ∏ r ∈ T', f r (u r) ∂νAll =
              (∫⁻ u, f a (u a) ∂νAll) * (∫⁻ u, ∏ r ∈ T', f r (u r) ∂νAll) :=
          lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf_a hf_T h_ind_aT
        rw [hmul_int, ih (fun r hr ↦ hT r (Finset.mem_insert_of_mem hr))]
        congr 1
        rw [← (measurePreserving_eval (fun _ : Fin R ↦ νRow) a).map_eq,
          lintegral_map (hT a (Finset.mem_insert_self a T')) (measurable_pi_apply a)]
    rw [h_fubini S hf_meas]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [Measure.prod_apply_symm (hmeas_r r hr)]
    have h_int_eq : ∀ u : Fin R → Fin (L + 1) → ℝ,
        μ ((fun ω ↦ (ω, u)) ⁻¹' ((fun p : Ω × (Fin R → Fin (L + 1) → ℝ) ↦
          (fun j ↦ X r j p.1, p.2 r)) ⁻¹' (sets r))) = f r (u r) := fun _ ↦ rfl
    simp_rw [h_int_eq]
    rw [← (measurePreserving_eval (fun _ : Fin R ↦ νRow) r).map_eq,
      lintegral_map (hf_meas r hr) (measurable_pi_apply r)]
  have hW_indep : iIndepFun W P := hPair_indep.comp (fun r ↦ F r) hF_meas
  have hW_pi : HasLaw (fun p r ↦ W r p)
      (Measure.pi fun _ : Fin R ↦ bernoulliHomMeasure (Fin (L + 1)) q) P :=
    hW_indep.hasLaw_pi hW_law
  let uncurry : (Fin R → Fin (L + 1) → Bool) → (Fin R × Fin (L + 1) → Bool) :=
    fun ξ p ↦ ξ p.1 p.2
  have huncurry_meas : Measurable uncurry := measurable_of_countable _
  have huncurry_law : HasLaw (uncurry ∘ (fun p r ↦ W r p))
      ((Measure.pi fun _ : Fin R ↦ bernoulliHomMeasure (Fin (L + 1)) q).map uncurry) P :=
    (hasLaw_map huncurry_meas.aemeasurable).comp hW_pi
  have hmap_eq : (Measure.pi fun _ : Fin R ↦ bernoulliHomMeasure (Fin (L + 1)) q).map uncurry =
      bernoulliHomMeasure (Fin R × Fin (L + 1)) q := by
    refine Measure.ext_of_singleton fun ξ ↦ ?_
    have hpre : uncurry ⁻¹' {ξ} = {fun r j ↦ ξ (r, j)} := by
      ext ζ; simp [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Prod.forall, uncurry]
    rw [Measure.map_apply huncurry_meas (measurableSet_singleton ξ), hpre, Measure.pi_singleton]
    have hprod_r : ∀ r : Fin R,
        bernoulliHomMeasure (Fin (L + 1)) q {fun j ↦ ξ (r, j)} =
          ∏ j : Fin (L + 1),
            if ξ (r, j) then (unitInterval.toNNReal q : ℝ≥0∞)
            else (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) := by
      intro r
      rw [bernoulliHomMeasure_def, bernoulliProdMeasure_singleton]
    simp_rw [hprod_r]
    rw [bernoulliHomMeasure_def]
    have hprod_all :
        ∏ x : Fin R × Fin (L + 1),
            (if ξ x = true then (unitInterval.toNNReal q : ℝ≥0∞)
             else (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞)) =
          bernoulliProdMeasure (fun _ : Fin R × Fin (L + 1) ↦ q) {ξ} := by
      rw [bernoulliProdMeasure_singleton]
    rw [← hprod_all]
    exact (Fintype.prod_prod_type (fun rj : Fin R × Fin (L + 1) ↦
      if ξ rj then (unitInterval.toNNReal q : ℝ≥0∞)
      else (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞))).symm
  rw [hmap_eq] at huncurry_law
  exact ⟨Y, hY_meas, fun r j p ↦ hF_le r _ _ j, huncurry_law⟩

/-- **Row-wise upper-set stochastic domination**: under the hypotheses of
`exists_bernoulliHomMeasure_rowwise_coupling`, for every measurable increasing event
$U \subseteq ((\mathrm{Fin}\, R \times \mathrm{Fin}\,(L + 1)) \to \mathrm{Bool})$,
$\mathbb{P}_q(U) \le \mu\{\omega \mid ((r, j) \mapsto X_{r, j}(\omega)) \in U\}$. -/
theorem bernoulliHomMeasure_real_le_of_rowwise_isOneDependentPrefix
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {R L : ℕ} (X : Fin R → Fin (L + 1) → Ω → Bool)
    (hX_meas : ∀ r j, Measurable (X r j))
    (hX_rows : iIndepFun (fun r ω j ↦ X r j ω) μ)
    (hX_row_indep : ∀ r, IsOneDependentPrefix μ (X r))
    {q : unitInterval} (hq : (1 / 2 : ℝ) ≤ (q : ℝ))
    (hle : ∀ r j, μ.real {ω | X r j ω = false} ≤ (1 - (q : ℝ)) ^ 2)
    {U : Set (Fin R × Fin (L + 1) → Bool)} (hU : IsUpperSet U) (hmU : MeasurableSet U) :
    (bernoulliHomMeasure (Fin R × Fin (L + 1)) q).real U ≤
      μ.real {ω | (fun rj : Fin R × Fin (L + 1) ↦ X rj.1 rj.2 ω) ∈ U} := by
  have hρ_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitUniform
  let νAll := Measure.pi fun _ : Fin R ↦
    Measure.pi fun _ : Fin (L + 1) ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
  obtain ⟨Y, hY_meas, hY_le, hY_law⟩ :=
    exists_bernoulliHomMeasure_rowwise_coupling μ X hX_meas hX_rows hX_row_indep hq hle
  have hY_vec_meas : Measurable (fun p (rj : Fin R × Fin (L + 1)) ↦ Y rj.1 rj.2 p) :=
    Measurable.of_eval fun rj ↦ hY_meas rj.1 rj.2
  have hX_vec_meas : Measurable (fun ω (rj : Fin R × Fin (L + 1)) ↦ X rj.1 rj.2 ω) :=
    Measurable.of_eval fun rj ↦ hX_meas rj.1 rj.2
  have hsub : (fun p (rj : Fin R × Fin (L + 1)) ↦ Y rj.1 rj.2 p) ⁻¹' U ⊆
      Prod.fst ⁻¹' ((fun ω (rj : Fin R × Fin (L + 1)) ↦ X rj.1 rj.2 ω) ⁻¹' U) :=
    fun p hp ↦ hU (fun rj ↦ hY_le rj.1 rj.2 p) hp
  rw [← hY_law.map_eq, measureReal_def, Measure.map_apply hY_vec_meas hmU, ← measureReal_def]
  calc (μ.prod νAll).real ((fun p (rj : Fin R × Fin (L + 1)) ↦ Y rj.1 rj.2 p) ⁻¹' U)
    _ ≤ (μ.prod νAll).real
        (Prod.fst ⁻¹' ((fun ω (rj : Fin R × Fin (L + 1)) ↦ X rj.1 rj.2 ω) ⁻¹' U)) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = μ.real {ω | (fun rj : Fin R × Fin (L + 1) ↦ X rj.1 rj.2 ω) ∈ U} := by
        rw [measureReal_def, ← Measure.map_apply measurable_fst (hmU.preimage hX_vec_meas),
          Measure.map_fst_prod, measure_univ, one_smul, ← measureReal_def]
        rfl

end OneDependentDomination

/-! ### Non-vacuity witness -/

section NonVacuityWitness

private lemma bernoulliHomMeasure_paired_false {ι : Type*} (p₀ : unitInterval) {a b : ι}
    (hab : a ≠ b) :
    (bernoulliHomMeasure ι p₀).real {ω | ω a = false ∧ ω b = false} = (1 - (p₀ : ℝ)) ^ 2 := by
  classical
  let S : Set ι := {a, b}
  let fS : Fintype S := Set.Finite.fintype (Set.toFinite S)
  let c₀ : ↥S → Bool := fun _ ↦ false
  have hpre : {ω : ι → Bool | ω a = false ∧ ω b = false} =
      S.domRestrict ⁻¹' ({c₀} : Set (↥S → Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      rw [Set.mem_singleton_iff]
      ext ⟨m, hm⟩
      rcases hm with rfl | rfl <;> simp [c₀, h1, h2]
    · intro h
      rw [Set.mem_singleton_iff] at h
      exact ⟨congrFun h ⟨a, Set.mem_insert a {b}⟩, congrFun h ⟨b, Set.mem_insert_of_mem a rfl⟩⟩
  have hm : Measurable (S.domRestrict (π := fun _ : ι ↦ Bool)) :=
    Measurable.of_eval fun i : ↥S ↦ measurable_pi_apply i.val
  rw [hpre, measureReal_def, ← Measure.map_apply hm (measurableSet_singleton c₀),
    bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure, ← measureReal_def,
    bernoulliProdMeasure_real_singleton]
  have hcard : Fintype.card S = 2 := by
    rw [← Set.toFinset_card]
    have : S.toFinset = {a, b} := by ext m; simp [S]
    rw [this, Finset.card_pair hab]
  simp [c₀, hcard, sq]

private lemma bernoulliHomMeasure_triple_false {ι : Type*} (p₀ : unitInterval) {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (bernoulliHomMeasure ι p₀).real {ω | ω a = false ∧ ω b = false ∧ ω c = false} =
      (1 - (p₀ : ℝ)) ^ 3 := by
  classical
  let S : Set ι := {a, b, c}
  let fS : Fintype S := Set.Finite.fintype (Set.toFinite S)
  let c₀ : ↥S → Bool := fun _ ↦ false
  have hpre : {ω : ι → Bool | ω a = false ∧ ω b = false ∧ ω c = false} =
      S.domRestrict ⁻¹' ({c₀} : Set (↥S → Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [Set.mem_singleton_iff]
      ext ⟨m, hm⟩
      rcases hm with rfl | rfl | rfl <;> simp [c₀, h1, h2, h3]
    · intro h
      rw [Set.mem_singleton_iff] at h
      exact ⟨congrFun h ⟨a, Set.mem_insert a {b, c}⟩,
        congrFun h ⟨b, Set.mem_insert_of_mem a (Set.mem_insert b {c})⟩,
        congrFun h ⟨c, Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl)⟩⟩
  have hm : Measurable (S.domRestrict (π := fun _ : ι ↦ Bool)) :=
    Measurable.of_eval fun i : ↥S ↦ measurable_pi_apply i.val
  rw [hpre, measureReal_def, ← Measure.map_apply hm (measurableSet_singleton c₀),
    bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure, ← measureReal_def,
    bernoulliProdMeasure_real_singleton]
  have hcard : Fintype.card S = 3 := by
    rw [← Set.toFinset_card]
    have : S.toFinset = {a, b, c} := by ext m; simp [S]
    rw [this, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  simp [c₀, hcard, pow_succ]

/-- **Non-vacuity witness for finite-prefix $1$-dependent domination**: paired-OR variables
$X_j(\omega) = \omega_j \lor \omega_{j + 1}$ under `bernoulliHomMeasure ℕ (1023 / 1024)` are
genuinely $1$-dependent (not mutually independent for $N \ge 1$) and saturate
$\mu\{X_j = \mathrm{false}\} = (1 - 1023 / 1024)^2$, so
`bernoulliHomMeasure_real_le_of_isOneDependentPrefix` applies nontrivially. -/
theorem exists_nontrivial_oneDependent_witness (N : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Fin (N + 2) → Ω → Bool),
      (∀ j, Measurable (X j)) ∧
      IsOneDependentPrefix μ X ∧
      ¬IndepFun (X 0) (X 1) μ ∧
      (∀ j, μ.real {ω | X j ω = false} = (1 - (1023 / 1024 : ℝ)) ^ 2) := by
  let p₀ : unitInterval := ⟨1023 / 1024, by constructor <;> norm_num⟩
  let μ : Measure (ℕ → Bool) := bernoulliHomMeasure ℕ p₀
  let X : Fin (N + 2) → (ℕ → Bool) → Bool := fun j ω ↦ ω j.val || ω (j.val + 1)
  refine ⟨ℕ → Bool, inferInstance, μ, inferInstance, X, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 || p.2)).comp
      (Measurable.prodMk (measurable_pi_apply j.val) (measurable_pi_apply (j.val + 1)))
  · intro j
    have hdisj : Disjoint ({j.val, j.val + 1} : Set ℕ) {m : ℕ | m < j.val} := by
      rw [Set.disjoint_left]
      intro m hm1 hm2
      rcases hm1 with rfl | rfl <;> simp at hm2
    have hind := indepFun_domRestrict_bernoulliProdMeasure (fun _ : ℕ ↦ p₀) hdisj
    have hc1 : X j = (fun f : ({j.val, j.val + 1} : Set ℕ) → Bool ↦
        f ⟨j.val, by simp⟩ || f ⟨j.val + 1, by simp⟩) ∘ ({j.val, j.val + 1} : Set ℕ).domRestrict :=
          rfl
    have hc2 : (fun ω (i : Fin (j.val - 1)) ↦
        X ⟨i.val, Nat.lt_trans (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le j.val 1)) j.isLt⟩ ω) =
        (fun (f : {m : ℕ | m < j.val} → Bool) (i : Fin (j.val - 1)) ↦
          f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le j.val 1)⟩ ||
          f ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ∘
          ({m : ℕ | m < j.val} : Set ℕ).domRestrict := rfl
    rw [hc1, hc2]
    exact hind.comp (measurable_of_countable _) (measurable_of_countable _)
  · intro hind
    have hm0 : μ.real {ω | X 0 ω = false} = (1 / 1024 : ℝ) ^ 2 := by
      have heq : {ω : ℕ → Bool | X 0 ω = false} = {ω | ω 0 = false ∧ ω 1 = false} := by
        ext ω; simp [X, Bool.or_eq_false_iff]
      rw [heq, bernoulliHomMeasure_paired_false (ι := ℕ) p₀ (by decide : (0 : ℕ) ≠ 1)]
      norm_num [p₀]
    have hm1 : μ.real {ω | X 1 ω = false} = (1 / 1024 : ℝ) ^ 2 := by
      have heq : {ω : ℕ → Bool | X 1 ω = false} = {ω | ω 1 = false ∧ ω 2 = false} := by
        ext ω; simp [X, Bool.or_eq_false_iff]
      rw [heq, bernoulliHomMeasure_paired_false (ι := ℕ) p₀ (by decide : (1 : ℕ) ≠ 2)]
      norm_num [p₀]
    have hm01 : μ.real ({ω | X 0 ω = false} ∩ {ω | X 1 ω = false}) = (1 / 1024 : ℝ) ^ 3 := by
      have heq : ({ω : ℕ → Bool | X 0 ω = false} ∩ {ω | X 1 ω = false}) =
          {ω | ω 0 = false ∧ ω 1 = false ∧ ω 2 = false} := by
        ext ω; simp [X, Bool.or_eq_false_iff]; tauto
      rw [heq, bernoulliHomMeasure_triple_false (ι := ℕ) p₀
        (by decide : (0 : ℕ) ≠ 1) (by decide : (0 : ℕ) ≠ 2) (by decide : (1 : ℕ) ≠ 2)]
      norm_num [p₀]
    have hmul := hind.measure_inter_preimage_eq_mul {false} {false}
      (measurableSet_singleton false) (measurableSet_singleton false)
    have hpre0 : X 0 ⁻¹' {false} = {ω | X 0 ω = false} := rfl
    have hpre1 : X 1 ⁻¹' {false} = {ω | X 1 ω = false} := rfl
    rw [hpre0, hpre1] at hmul
    have hmul_real : μ.real ({ω | X 0 ω = false} ∩ {ω | X 1 ω = false}) =
        μ.real {ω | X 0 ω = false} * μ.real {ω | X 1 ω = false} := by
      rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    rw [hm01, hm0, hm1] at hmul_real
    norm_num at hmul_real
  · intro j
    have heq : {ω : ℕ → Bool | X j ω = false} = {ω | ω j.val = false ∧ ω (j.val + 1) = false} := by
      ext ω; simp [X, Bool.or_eq_false_iff]
    rw [heq]
    exact bernoulliHomMeasure_paired_false (ι := ℕ) p₀ (by omega)


end NonVacuityWitness

end ProbabilityTheory
