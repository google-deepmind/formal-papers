module

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.LogSobolev.Entropy

import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Self-Bounding Functions and McDiarmid–Reed Lower-Tail Concentration

This module develops lower-certifiable (`r`-self-bounding) functions on heterogeneous finite
product spaces `∀ i : ι, α i` and proves the McDiarmid–Reed (2006) Theorem 2 lower-tail
Bernstein concentration inequalities via entropy tensorization and an elementary differential
inequality without rational integration.

1. **Lower-certifiability predicate (`ProbabilityTheory.IsLowerCertifiable`)**:
   definitional and `@[simp, grind =]` characterizations without `[DecidableEq ι]`, monotonicity
   in the certificate constant `r`, constant functions, equivalence transport along
   `Equiv.piCongrLeft` and `MeasurableEquiv.piCongrLeft`, and coordinate-update restriction.
2. **Coordinate lower infimum and self-bounding entropy inequality**:
   coordinatewise infimum `sInf (f '' {y | ∀ j, j ≠ i → y j = x j})` for nonnegative
   `1`-bounded-differences `r`-lower-certifiable functions, and the exponential entropy bound
   `(Measure.pi μ).entropy (fun x ↦ exp (-λ * f x)) ≤ r * bennettPhi λ * ∫ x, f x * exp (-λ * f x)`.
3. **McDiarmid–Reed ODE integration**:
   exponential-moment bound `log ∫ exp (λ * (∫ f - f)) ≤ r * (∫ f) * λ ^ 2 / (2 * (1 - λ / 3))`
   via `Real.exp_le_one_add_add_sq_div_of_le` and monotonicity of
   `s ↦ log (-(log ∫ exp (-s * f)) / s) + C * s`.
4. **McDiarmid–Reed lower-tail Bernstein inequalities**:
   general `Measure.pi μ` lower-tail bounds (covering `t = 0`, `∫ f < t`, and `r = 0`),
   automatic `[∀ i, Countable (α i)]` product bounds, `iIndepFun` random-variable versions for
   countable and finite discrete codomains, and strict `<` threshold corollaries.
5. **Non-vacuity and sharpness witnesses**:
   explicit positive witness on `(Fin 2 → Bool, Measure.pi (fun _ ↦ fairCoinBool))` with `r = 2`
   and expectation `1 / 4`, together with a negative sharpness witness on `Fin 4 → Bool` showing
   that the threshold-`3` weight indicator fails `IsLowerCertifiable · 2`.

## Main declarations

* `ProbabilityTheory.IsLowerCertifiable`,
  `ProbabilityTheory.isLowerCertifiable_def`,
  `ProbabilityTheory.isLowerCertifiable_iff`,
  `ProbabilityTheory.IsLowerCertifiable.mono`,
  `ProbabilityTheory.isLowerCertifiable_const`,
  `ProbabilityTheory.IsLowerCertifiable.comp_piCongrLeft`,
  `ProbabilityTheory.IsLowerCertifiable.comp_measurableEquiv_piCongrLeft`,
  `ProbabilityTheory.IsLowerCertifiable.of_update`
* `ProbabilityTheory.IsLowerCertifiable.entropy_exp_neg_mul_le`,
  `ProbabilityTheory.IsLowerCertifiable.log_integral_exp_mul_integral_sub_le`
* `ProbabilityTheory.IsLowerCertifiable.measureReal_le_integral_sub_le`,
  `ProbabilityTheory.IsLowerCertifiable.measureReal_lt_integral_sub_le`,
  `ProbabilityTheory.IsLowerCertifiable.measureReal_le_integral_sub_le_of_countable`,
  `ProbabilityTheory.IsLowerCertifiable.measureReal_lt_integral_sub_le_of_countable`,
  `ProbabilityTheory.iIndepFun.measureReal_comp_le_integral_sub_le_of_isLowerCertifiable`,
  `ProbabilityTheory.iIndepFun.measureReal_comp_lt_integral_sub_le_of_isLowerCertifiable`,
  `ProbabilityTheory.iIndepFun.measureReal_comp_le_integral_sub_le_of_finite`,
  `ProbabilityTheory.iIndepFun.measureReal_comp_lt_integral_sub_le_of_finite`
* `ProbabilityTheory.finTwoAndIndicator`,
  `ProbabilityTheory.isLowerCertifiable_finTwoAndIndicator`,
  `ProbabilityTheory.hasBoundedDifferences_finTwoAndIndicator`,
  `ProbabilityTheory.integral_finTwoAndIndicator_fairCoinBool`,
  `ProbabilityTheory.measureReal_finTwoAndIndicator_le_integral_sub_le`,
  `ProbabilityTheory.finFourThresholdThreeIndicator`,
  `ProbabilityTheory.hasBoundedDifferences_finFourThresholdThreeIndicator`,
  `ProbabilityTheory.not_isLowerCertifiable_finFourThresholdThreeIndicator`,
  `ProbabilityTheory.exists_nontrivial_selfBounding_witnesses`
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Lower-Certifiability Predicate and Structural API -/

section Defs

variable {ι : Type*} {α : ι → Type*}

/-- A real-valued function `f` on a dependent product `∀ i, α i` is **`r`-lower-certifiable** if
for every configuration `x`, there exists a finite witness subset `J : Finset ι` of cardinality at
most `r * f x` such that every configuration `y` agreeing with `x` on `J` satisfies `f x ≤ f y`. -/
def IsLowerCertifiable (f : (∀ i, α i) → ℝ) (r : ℝ) : Prop :=
  ∀ x, ∃ J : Finset ι, (J.card : ℝ) ≤ r * f x ∧ ∀ y, (∀ i ∈ J, y i = x i) → f x ≤ f y

/-- Definitional unfolding of `ProbabilityTheory.IsLowerCertifiable`. -/
theorem isLowerCertifiable_def (f : (∀ i, α i) → ℝ) (r : ℝ) :
    IsLowerCertifiable f r =
      ∀ x, ∃ J : Finset ι, (J.card : ℝ) ≤ r * f x ∧ ∀ y, (∀ i ∈ J, y i = x i) → f x ≤ f y := by
  rfl

/-- Unfolding characterization of `ProbabilityTheory.IsLowerCertifiable`. -/
@[simp, grind =]
theorem isLowerCertifiable_iff (f : (∀ i, α i) → ℝ) (r : ℝ) :
    IsLowerCertifiable f r ↔
      ∀ x, ∃ J : Finset ι, (J.card : ℝ) ≤ r * f x ∧ ∀ y, (∀ i ∈ J, y i = x i) → f x ≤ f y :=
  Iff.rfl

/-- Monotonicity of `IsLowerCertifiable` in the certificate factor `r` for nonnegative functions. -/
theorem IsLowerCertifiable.mono {f : (∀ i, α i) → ℝ} {r₁ r₂ : ℝ}
    (hf : IsLowerCertifiable f r₁) (hr : r₁ ≤ r₂) (hnn : ∀ x, 0 ≤ f x) :
    IsLowerCertifiable f r₂ := by
  intro x
  obtain ⟨J, hJ_card, hJ_spec⟩ := hf x
  exact ⟨J, hJ_card.trans (mul_le_mul_of_nonneg_right hr (hnn x)), hJ_spec⟩

/-- Any nonnegative constant function on `∀ i, α i` is `r`-lower-certifiable for all `0 ≤ r`. -/
theorem isLowerCertifiable_const {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    IsLowerCertifiable (fun _ : ∀ i, α i ↦ c) r := by
  intro _
  exact ⟨∅, by simpa using mul_nonneg hr hc, fun _ _ ↦ le_rfl⟩

/-- Reindexing coordinates along a bijection `e : κ ≃ ι` via `Equiv.piCongrLeft` preserves
`IsLowerCertifiable`. -/
theorem IsLowerCertifiable.comp_piCongrLeft {κ : Type*} (e : κ ≃ ι)
    {f : (∀ i, α i) → ℝ} {r : ℝ} (hf : IsLowerCertifiable f r) :
    IsLowerCertifiable (fun y : ∀ k, α (e k) ↦ f (Equiv.piCongrLeft α e y)) r := by
  intro y
  obtain ⟨J, hJ_card, hJ_spec⟩ := hf (Equiv.piCongrLeft α e y)
  refine ⟨J.map e.symm.toEmbedding, ?_, fun y' hy' ↦ hJ_spec _ fun i hi ↦ ?_⟩
  · simpa only [Finset.card_map] using hJ_card
  · obtain ⟨k, rfl⟩ := e.surjective i
    have hk : k ∈ J.map e.symm.toEmbedding := Finset.mem_map.mpr ⟨e k, hi, e.symm_apply_apply k⟩
    simpa only [Equiv.piCongrLeft_apply_apply] using hy' k hk

/-- Equivalence characterization of `IsLowerCertifiable` under `Equiv.piCongrLeft`. -/
theorem isLowerCertifiable_comp_piCongrLeft_iff {κ : Type*} (e : κ ≃ ι)
    {f : (∀ i, α i) → ℝ} {r : ℝ} :
    IsLowerCertifiable (fun y : ∀ k, α (e k) ↦ f (Equiv.piCongrLeft α e y)) r ↔
      IsLowerCertifiable f r := by
  refine ⟨fun h x ↦ ?_, fun h ↦ h.comp_piCongrLeft e⟩
  let φ := Equiv.piCongrLeft α e
  obtain ⟨K, hK_card, hK_spec⟩ := h (φ.symm x)
  refine ⟨K.map e.toEmbedding, ?_, fun y hy ↦ ?_⟩
  · simpa only [φ, Finset.card_map, Equiv.apply_symm_apply] using hK_card
  · have hstep := hK_spec (φ.symm y) fun k hk ↦ by
      simp only [φ, Equiv.piCongrLeft_symm_apply]
      exact hy (e k) (Finset.mem_map.mpr ⟨k, hk, rfl⟩)
    simpa only [φ, Equiv.apply_symm_apply] using hstep

/-- Reindexing coordinates along `MeasurableEquiv.piCongrLeft` preserves `IsLowerCertifiable`. -/
theorem IsLowerCertifiable.comp_measurableEquiv_piCongrLeft {κ : Type*}
    [∀ i, MeasurableSpace (α i)] (e : κ ≃ ι) {f : (∀ i, α i) → ℝ} {r : ℝ}
    (hf : IsLowerCertifiable f r) :
    IsLowerCertifiable (fun y : ∀ k, α (e k) ↦ f (MeasurableEquiv.piCongrLeft α e y)) r :=
  hf.comp_piCongrLeft e

/-- Fixing a single coordinate `k` to `a : α k` via `Function.update` preserves
`IsLowerCertifiable`. -/
theorem IsLowerCertifiable.of_update [DecidableEq ι] {f : (∀ i, α i) → ℝ} {r : ℝ}
    (hf : IsLowerCertifiable f r) (k : ι) (a : α k) :
    IsLowerCertifiable (fun x ↦ f (Function.update x k a)) r := by
  intro x
  obtain ⟨J, hJ_card, hJ_spec⟩ := hf (Function.update x k a)
  refine ⟨J, hJ_card, fun y hy ↦ hJ_spec (Function.update y k a) fun i hi ↦ ?_⟩
  by_cases hik : i = k
  · subst hik
    simp
  · simp [Function.update_of_ne hik, hy i hi]

end Defs

/-! ### 2. Coordinate Lower Infimum and Self-Bounding Entropy Inequality -/

section SelfBoundingEntropy

private noncomputable def coordLowerInf {ι : Type*} {α : ι → Type*}
    (f : (∀ i, α i) → ℝ) (i : ι) (x : ∀ j, α j) : ℝ :=
  sInf (f '' {y | ∀ j, j ≠ i → y j = x j})

private lemma coordLowerInf_nonempty {ι : Type*} {α : ι → Type*}
    (f : (∀ i, α i) → ℝ) (i : ι) (x : ∀ j, α j) :
    (f '' {y | ∀ j, j ≠ i → y j = x j}).Nonempty :=
  ⟨f x, x, fun _ _ ↦ rfl, rfl⟩

private lemma coordLowerInf_bddBelow {ι : Type*} {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} (hbd : HasBoundedDifferences f (fun _ ↦ 1))
    (i : ι) (x : ∀ j, α j) :
    BddBelow (f '' {y | ∀ j, j ≠ i → y j = x j}) := by
  refine ⟨f x - 1, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h0 := (abs_sub_le_iff.mp ((hasBoundedDifferences_iff.mp hbd) i x y fun j hj ↦
    (hy j hj).symm)).1
  linarith

private lemma coordLowerInf_le {ι : Type*} {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} (hbd : HasBoundedDifferences f (fun _ ↦ 1))
    (i : ι) (x : ∀ j, α j) :
    coordLowerInf f i x ≤ f x :=
  csInf_le (coordLowerInf_bddBelow hbd i x) ⟨x, fun _ _ ↦ rfl, rfl⟩

private lemma sub_coordLowerInf_le_one {ι : Type*} {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} (hbd : HasBoundedDifferences f (fun _ ↦ 1))
    (i : ι) (x : ∀ j, α j) :
    f x - coordLowerInf f i x ≤ 1 := by
  have hle : f x - 1 ≤ coordLowerInf f i x := by
    refine le_csInf (coordLowerInf_nonempty f i x) ?_
    rintro _ ⟨y, hy, rfl⟩
    have h0 := (abs_sub_le_iff.mp ((hasBoundedDifferences_iff.mp hbd) i x y fun j hj ↦
      (hy j hj).symm)).1
    linarith
  linarith

private lemma coordLowerInf_eq_of_forall_ne {ι : Type*} {α : ι → Type*}
    (f : (∀ i, α i) → ℝ) {i : ι} {x x' : ∀ j, α j} (hxx' : ∀ j, j ≠ i → x' j = x j) :
    coordLowerInf f i x' = coordLowerInf f i x := by
  dsimp only [coordLowerInf]
  congr 2
  ext y
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h j hj ↦ (h j hj).trans (hxx' j hj),
    fun h j hj ↦ (h j hj).trans (hxx' j hj).symm⟩

private lemma coordLowerInf_update {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (f : (∀ i, α i) → ℝ) (i : ι) (x : ∀ j, α j) (v : α i) :
    coordLowerInf f i (Function.update x i v) = coordLowerInf f i x :=
  coordLowerInf_eq_of_forall_ne f fun _ hj ↦ Function.update_of_ne hj v x

private lemma coordLowerInf_eq_self_of_notMem {ι : Type*} {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} (hbd : HasBoundedDifferences f (fun _ ↦ 1))
    {x : ∀ i, α i} {J : Finset ι} (hJ : ∀ y, (∀ j ∈ J, y j = x j) → f x ≤ f y)
    {i : ι} (hi : i ∉ J) :
    coordLowerInf f i x = f x := by
  refine le_antisymm (coordLowerInf_le hbd i x) (le_csInf (coordLowerInf_nonempty f i x) ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact hJ y fun j hj ↦ hy j (fun heq ↦ hi (heq ▸ hj))

private lemma sum_sub_coordLowerInf_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} (hbd : HasBoundedDifferences f (fun _ ↦ 1))
    {r : ℝ} (hcert : IsLowerCertifiable f r) (x : ∀ i, α i) :
    ∑ i : ι, (f x - coordLowerInf f i x) ≤ r * f x := by
  classical
  obtain ⟨J, hJ_card, hJ_spec⟩ := hcert x
  calc
    ∑ i : ι, (f x - coordLowerInf f i x)
      ≤ ∑ i : ι, (if i ∈ J then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi : i ∈ J
          · simp only [hi, ↓reduceIte]
            exact sub_coordLowerInf_le_one hbd i x
          · simp only [hi, ↓reduceIte, coordLowerInf_eq_self_of_notMem hbd hJ_spec hi, sub_self,
              le_refl]
    _ = (J.card : ℝ) := by
          simp [Finset.sum_ite_mem]
    _ ≤ r * f x := hJ_card

private lemma measurable_coordLowerInf_of_countable {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, Countable (α i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f) (i : ι) :
    Measurable fun x : ∀ k, α k ↦ sInf (f '' {y | ∀ j, j ≠ i → y j = x j}) := by
  classical
  have heq : (fun x : ∀ k, α k ↦ sInf (f '' {y | ∀ j, j ≠ i → y j = x j})) =
      fun x ↦ ⨅ v : α i, f (Function.update x i v) := by
    ext x
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y i, ?_⟩
      congr 1
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, hy j hj]
    · rintro ⟨v, rfl⟩
      exact ⟨Function.update x i v, fun j hj ↦ Function.update_of_ne hj v x, rfl⟩
  rw [heq]
  refine Measurable.iInf fun v ↦ hf_meas.comp ?_
  exact (measurable_update' (a := i)).comp (measurable_id.prodMk measurable_const)

private lemma integrable_exp_neg_and_mul_log_selfBounding {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {f : Ω → ℝ} {M lam : ℝ} (hlam : 0 ≤ lam)
    (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω) (hf_le : ∀ ω, f ω ≤ M) :
    let g : Ω → ℝ := fun ω ↦ Real.exp (-lam * f ω)
    Integrable g ν ∧ Integrable (fun ω ↦ g ω * Real.log (g ω)) ν := by
  intro g
  have hg_meas : Measurable g := (hf_meas.const_mul (-lam)).exp
  have hg_le_one : ∀ ω, g ω ≤ 1 := fun ω ↦ Real.exp_le_one_iff.mpr (by nlinarith [hf_nn ω])
  refine ⟨Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hg_le_one ω), ?_⟩
  have hlog : (fun ω ↦ g ω * Real.log (g ω)) = fun ω ↦ (-lam) * (f ω * g ω) := by
    ext ω
    dsimp only [g]
    rw [Real.log_exp]
    ring
  rw [hlog]
  refine (Integrable.of_bound (hf_meas.mul hg_meas).aestronglyMeasurable M
    (ae_of_all _ fun ω ↦ ?_)).const_mul (-lam)
  change ‖f ω * g ω‖ ≤ M
  rw [Real.norm_of_nonneg (mul_nonneg (hf_nn ω) (Real.exp_nonneg _))]
  calc
    f ω * g ω ≤ f ω * 1 := mul_le_mul_of_nonneg_left (hg_le_one ω) (hf_nn ω)
    _ ≤ M := by linarith [hf_le ω]

private lemma bennettPhi_mul_le_mul_bennettPhi_of_le_one {lam Δ : ℝ} (hlam : 0 ≤ lam)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    bennettPhi (lam * Δ) ≤ Δ * bennettPhi lam := by
  have hquad := bennettPhi_mul_le_div_sq_mul_bennettPhi (b := 1) (t := lam) (x := Δ)
    zero_lt_one hlam hΔ1
  rw [one_pow, div_one, mul_one] at hquad
  have hsq : Δ ^ 2 ≤ Δ := by nlinarith
  exact hquad.trans (mul_le_mul_of_nonneg_right hsq (bennettPhi_nonneg lam))

private lemma entropyDefect_exp_neg_eq (lam m x : ℝ) :
    entropyDefect (Real.exp (-lam * m)) (Real.exp (-lam * x)) =
      Real.exp (-lam * x) * bennettPhi (lam * (x - m)) := by
  rw [entropyDefect_apply, bennettPhi_def, Real.log_exp, Real.log_exp]
  have hexp : Real.exp (-lam * m) = Real.exp (-lam * x) * Real.exp (lam * (x - m)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- **Self-bounding exponential entropy inequality.** Let `f : (∀ i, α i) → ℝ` be measurable,
nonnegative, have bounded differences `1`, and be `r`-lower-certifiable, with measurable
coordinate lower infima `sInf (f '' {y | ∀ j, j ≠ i → y j = x j})`. Then for every `0 ≤ lam`,
`(Measure.pi μ).entropy (fun x ↦ exp (-lam * f x)) ≤
  r * bennettPhi lam * ∫ x, f x * exp (-lam * f x) ∂Measure.pi μ`. -/
theorem IsLowerCertifiable.entropy_exp_neg_mul_le
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hbd : HasBoundedDifferences f (fun _ ↦ 1))
    {r : ℝ} (hcert : IsLowerCertifiable f r)
    (hinf_meas : ∀ i, Measurable fun x : ∀ k, α k ↦ sInf (f '' {y | ∀ j, j ≠ i → y j = x j}))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (Measure.pi μ).entropy (fun x ↦ Real.exp (-lam * f x)) ≤
      r * bennettPhi lam * ∫ x, f x * Real.exp (-lam * f x) ∂Measure.pi μ := by
  classical
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  let x₀ : ∀ i, α i := fun i ↦ Classical.choice (hne i)
  have : Nonempty (∀ i, α i) := ⟨x₀⟩
  set P : Measure (∀ i, α i) := Measure.pi μ
  set M : ℝ := (∑ _i : ι, (1 : ℝ)) + |f x₀|
  have hf_le : ∀ x, f x ≤ M := fun x ↦ (le_abs_self _).trans (hbd.abs_le_sum_add_abs x₀ x)
  set g : (∀ i, α i) → ℝ := fun x ↦ Real.exp (-lam * f x)
  have hg_meas : Measurable g := (hf_meas.const_mul (-lam)).exp
  have hg_le_one : ∀ x, g x ≤ 1 := fun x ↦ Real.exp_le_one_iff.mpr (by nlinarith [hf_nn x])
  obtain ⟨hg_int, hglog_int⟩ :=
    integrable_exp_neg_and_mul_log_selfBounding P hlam hf_meas hf_nn hf_le
  let Δ : ι → (∀ i, α i) → ℝ := fun i x ↦ f x - coordLowerInf f i x
  have hΔ_meas : ∀ i, Measurable (Δ i) := fun i ↦ hf_meas.sub (hinf_meas i)
  have hΔ_nn : ∀ i x, 0 ≤ Δ i x := fun i x ↦ sub_nonneg.mpr (coordLowerInf_le hbd i x)
  have hΔ_le : ∀ i x, Δ i x ≤ 1 := fun i x ↦ sub_coordLowerInf_le_one hbd i x
  have hterm_int : ∀ i, Integrable (fun x ↦ g x * Δ i x) P := fun i ↦
    Integrable.of_bound (hg_meas.mul (hΔ_meas i)).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      change ‖g x * Δ i x‖ ≤ 1
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hΔ_nn i x))]
      exact (mul_le_mul (hg_le_one x) (hΔ_le i x) (hΔ_nn i x) zero_le_one).trans_eq (one_mul 1))
  have hslice_le : ∀ i,
      ∫ x, TauCeti.entropyAlong μ g i x ∂P ≤
        bennettPhi lam * ∫ x, g x * Δ i x ∂P := by
    intro i
    let H : (∀ j, α j) × α i → ℝ :=
      fun p ↦ g (Function.update p.1 i p.2) * Δ i (Function.update p.1 i p.2)
    have hmp := TauCeti.measurePreserving_update_prod_pi μ i
    have hH_int : Integrable H (P.prod (μ i)) := hmp.integrable_comp_of_integrable (hterm_int i)
    have hlhs_int := TauCeti.integrable_entropyAlong μ hg_meas.aestronglyMeasurable hglog_int i
    have hpt : ∀ x, TauCeti.entropyAlong μ g i x ≤
        bennettPhi lam * ∫ y, H (x, y) ∂μ i := by
      intro x
      rw [TauCeti.entropyAlong_def]
      obtain ⟨hgy_int, hgylog_int⟩ := integrable_exp_neg_and_mul_log_selfBounding (μ i) hlam
        (hf_meas.comp (measurable_update x))
        (fun y ↦ hf_nn (Function.update x i y))
        (fun y ↦ hf_le (Function.update x i y))
      have hdef_le := Measure.entropy_le_integral_entropyDefect (μ := μ i)
        (g := fun y ↦ g (Function.update x i y))
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hgy_int hgylog_int
        (t := Real.exp (-lam * coordLowerInf f i x)) (Real.exp_pos _)
      have hHy_int : Integrable (fun y ↦ H (x, y)) (μ i) :=
        Integrable.of_bound
          ((hg_meas.comp (measurable_update x)).mul
            ((hΔ_meas i).comp (measurable_update x))).aestronglyMeasurable 1
          (ae_of_all _ fun y ↦ by
            change ‖H (x, y)‖ ≤ 1
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hΔ_nn i _))]
            exact (mul_le_mul (hg_le_one _) (hΔ_le i _) (hΔ_nn i _) zero_le_one).trans_eq
              (one_mul 1))
      refine hdef_le.trans ((integral_mono (Measure.integrable_entropyDefect hgy_int hgylog_int _)
        (hHy_int.const_mul _) fun y ↦ ?_).trans_eq (integral_const_mul _ _))
      set u := Function.update x i y
      have hdef_eq : entropyDefect (Real.exp (-lam * coordLowerInf f i x)) (g u) =
          g u * bennettPhi (lam * Δ i u) := by
        dsimp only [g, Δ]
        rw [← coordLowerInf_update f i x y]
        exact entropyDefect_exp_neg_eq lam (coordLowerInf f i u) (f u)
      change entropyDefect (Real.exp (-lam * coordLowerInf f i x)) (g u) ≤ _
      rw [hdef_eq]
      calc
        g u * bennettPhi (lam * Δ i u)
          ≤ g u * (Δ i u * bennettPhi lam) :=
              mul_le_mul_of_nonneg_left
                (bennettPhi_mul_le_mul_bennettPhi_of_le_one hlam (hΔ_nn i u) (hΔ_le i u))
                (Real.exp_nonneg _)
        _ = bennettPhi lam * H (x, y) := by
              dsimp only [H, u]
              ring
    have hrhs_eq : ∫ x, (∫ y, H (x, y) ∂μ i) ∂P = ∫ x, g x * Δ i x ∂P := by
      rw [← integral_prod _ hH_int]
      exact hmp.hasLaw.integral_comp (hterm_int i).aestronglyMeasurable
    calc
      ∫ x, TauCeti.entropyAlong μ g i x ∂P
        ≤ ∫ x, bennettPhi lam * (∫ y, H (x, y) ∂μ i) ∂P :=
            integral_mono hlhs_int (hH_int.integral_prod_left.const_mul _) hpt
      _ = bennettPhi lam * ∫ x, g x * Δ i x ∂P := by
            rw [integral_const_mul, hrhs_eq]
  have hf_exp_int : Integrable (fun x ↦ f x * g x) P :=
    Integrable.of_bound (hf_meas.mul hg_meas).aestronglyMeasurable M (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hf_nn x) (Real.exp_nonneg _))]
      calc
        f x * g x ≤ f x * 1 := mul_le_mul_of_nonneg_left (hg_le_one x) (hf_nn x)
        _ ≤ M := by linarith [hf_le x])
  have hsum_int : Integrable (fun x ↦ ∑ i : ι, g x * Δ i x) P :=
    integrable_finsetSum _ fun i _ ↦ hterm_int i
  calc
    P.entropy g
      ≤ ∑ i : ι, ∫ x, TauCeti.entropyAlong μ g i x ∂P :=
          TauCeti.entropy_pi_le_sum_integral μ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
            hg_meas.aestronglyMeasurable hglog_int
    _ ≤ ∑ i : ι, bennettPhi lam * ∫ x, g x * Δ i x ∂P :=
          Finset.sum_le_sum fun i _ ↦ hslice_le i
    _ = bennettPhi lam * ∫ x, ∑ i : ι, g x * Δ i x ∂P := by
          rw [← Finset.mul_sum, integral_finsetSum _ fun i _ ↦ hterm_int i]
    _ ≤ bennettPhi lam * ∫ x, r * (f x * g x) ∂P := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono hsum_int (hf_exp_int.const_mul r) fun x ↦ ?_) (bennettPhi_nonneg lam)
          rw [← Finset.mul_sum]
          calc
            g x * ∑ i : ι, Δ i x ≤ g x * (r * f x) :=
              mul_le_mul_of_nonneg_left (sum_sub_coordLowerInf_le hbd hcert x) (Real.exp_nonneg _)
            _ = r * (f x * g x) := by ring
    _ = r * bennettPhi lam * ∫ x, f x * Real.exp (-lam * f x) ∂P := by
          rw [integral_const_mul]
          dsimp only [g]
          ring

end SelfBoundingEntropy

/-! ### 3. McDiarmid–Reed ODE Integration -/

section BennettBoundAndODE

private lemma integral_exp_neg_pos_lt_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ} {M : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ M)
    (hm_pos : 0 < ∫ x, f x ∂P) {s : ℝ} (hs : 0 < s) :
    0 < ∫ x, Real.exp (-s * f x) ∂P ∧ ∫ x, Real.exp (-s * f x) ∂P < 1 := by
  have hint := (integrable_exp_neg_and_mul_log_selfBounding P hs.le hf_meas hf_nn hf_le).1
  refine ⟨integral_exp_pos hint, ?_⟩
  have hle_one : ∀ x, Real.exp (-s * f x) ≤ 1 := fun x ↦
    Real.exp_le_one_iff.mpr (by nlinarith [hf_nn x])
  have hint_le : ∫ x, Real.exp (-s * f x) ∂P ≤ 1 := by
    simpa using integral_mono hint (integrable_const 1) hle_one
  refine lt_of_le_of_ne hint_le fun heq ↦ ?_
  have hsub_int : ∫ x, (1 - Real.exp (-s * f x)) ∂P = 0 := by
    rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, smul_eq_mul,
      one_mul, heq, sub_self]
  have hsub_ae : (fun x ↦ 1 - Real.exp (-s * f x)) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (hle_one x))
      ((integrable_const 1).sub hint)).mp hsub_int
  have hf_ae0 : f =ᵐ[P] 0 := by
    filter_upwards [hsub_ae] with x hx
    have hexp1 : Real.exp (-s * f x) = 1 := by linarith [show 1 - Real.exp (-s * f x) = 0 from hx]
    have hmul0 : -s * f x = 0 := by
      rw [← Real.log_exp (-s * f x), hexp1, Real.log_one]
    exact (mul_eq_zero.mp hmul0).resolve_left (neg_ne_zero.mpr hs.ne')
  have hm0 : ∫ x, f x ∂P = 0 := integral_eq_zero_of_ae hf_ae0
  linarith

private lemma entropy_exp_neg_eq_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ) (s : ℝ) :
    P.entropy (fun x ↦ Real.exp (-s * f x)) =
      -s * (∫ x, f x * Real.exp (-s * f x) ∂P) -
        (∫ x, Real.exp (-s * f x) ∂P) * Real.log (∫ x, Real.exp (-s * f x) ∂P) := by
  rw [Measure.entropy_def]
  have hlog : ∫ x, Real.exp (-s * f x) * Real.log (Real.exp (-s * f x)) ∂P =
      -s * ∫ x, f x * Real.exp (-s * f x) ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.log_exp]
    ring
  rw [hlog]

private lemma neg_log_integral_exp_neg_div_props {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ} {M : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ M)
    (hm_pos : 0 < ∫ y, f y ∂P) :
    let φ : ℝ → ℝ := fun s ↦ ∫ x, Real.exp (-s * f x) ∂P
    let g : ℝ → ℝ := fun s ↦ -Real.log (φ s) / s
    (∀ s : ℝ, 0 < φ s) ∧
    (∀ {s : ℝ}, 0 < s → 0 < g s) ∧
    (∀ {s : ℝ}, 0 < s →
      HasDerivAt g (-(P.entropy (fun x ↦ Real.exp (-s * f x))) / (s ^ 2 * φ s)) s) ∧
    Tendsto g (𝓝[>] 0) (𝓝 (∫ y, f y ∂P)) ∧
    (∀ {s : ℝ}, 0 < s → ∫ x, f x * Real.exp (-s * f x) ∂P ≤ φ s * g s) := by
  intro φ g
  set m : ℝ := ∫ y, f y ∂P
  have hE_all_int : ∀ s : ℝ, Integrable (fun x ↦ Real.exp (s * (-f x))) P := fun s ↦
    integrable_exp_mul_of_mem_Icc (a := -M) (b := 0) hf_meas.neg.aemeasurable
      (ae_of_all _ fun x ↦ ⟨by linarith [hf_le x], by linarith [hf_nn x]⟩)
  have hφ_eq : ∀ s : ℝ, φ s = mgf (fun x ↦ -f x) P s := fun s ↦ by
    dsimp only [φ, mgf]
    congr 1
    ext x
    congr 1
    ring
  have hφ_pos_all : ∀ s : ℝ, 0 < φ s := fun s ↦ by
    rw [hφ_eq]
    exact integral_exp_pos (hE_all_int s)
  have hφ_lt_one : ∀ {s : ℝ}, 0 < s → φ s < 1 := fun hs ↦
    (integral_exp_neg_pos_lt_one P hf_meas hf_nn hf_le hm_pos hs).2
  have hg_pos : ∀ {s : ℝ}, 0 < s → 0 < g s := fun {s} hs ↦
    div_pos (neg_pos.mpr (Real.log_neg (hφ_pos_all s) (hφ_lt_one hs))) hs
  have hφ_d : ∀ s : ℝ, HasDerivAt φ (-(∫ x, f x * Real.exp (-s * f x) ∂P)) s := by
    intro s
    have hmem : s ∈ interior (integrableExpSet (fun x ↦ -f x) P) := by
      have huniv : integrableExpSet (fun x ↦ -f x) P = Set.univ := by
        ext t
        simp only [integrableExpSet, Set.mem_ofPred_eq, mem_univ, iff_true]
        exact hE_all_int t
      rw [huniv, interior_univ]
      trivial
    have hd := hasDerivAt_mgf hmem
    have hfn : mgf (fun x ↦ -f x) P = φ := funext fun t ↦ (hφ_eq t).symm
    rw [hfn] at hd
    have hnum : ∫ x, (-f x) * Real.exp (s * (-f x)) ∂P =
        -(∫ x, f x * Real.exp (-s * f x) ∂P) := by
      rw [← integral_neg]
      congr 1
      ext x
      ring_nf
    rwa [hnum] at hd
  have hF_d : ∀ s : ℝ,
      HasDerivAt (fun u ↦ Real.log (φ u)) (-(∫ x, f x * Real.exp (-s * f x) ∂P) / φ s) s :=
    fun s ↦ (hφ_d s).log (hφ_pos_all s).ne'
  have hg_d : ∀ {s : ℝ}, 0 < s →
      HasDerivAt g (-(P.entropy (fun x ↦ Real.exp (-s * f x))) / (s ^ 2 * φ s)) s := by
    intro s hs
    have hnegF : HasDerivAt (fun u ↦ -Real.log (φ u))
        ((∫ x, f x * Real.exp (-s * f x) ∂P) / φ s) s :=
      ((hF_d s).fun_neg).congr_deriv (by ring)
    refine (hnegF.fun_div (hasDerivAt_id s) hs.ne').congr_deriv ?_
    rw [entropy_exp_neg_eq_sub P f s]
    have hφ_ne' : (∫ x, Real.exp (-(s * f x)) ∂P) ≠ 0 := by
      simpa only [φ, neg_mul] using (hφ_pos_all s).ne'
    dsimp only [id_eq, φ]
    simp_rw [neg_mul]
    field_simp [hs.ne', hφ_ne']
    ring_nf
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 m) := by
    have hF0 : Real.log (φ 0) = 0 := by simp [φ]
    have hF_d0 : HasDerivAt (fun u ↦ -Real.log (φ u)) m 0 := by
      simpa [φ, m] using (hF_d 0).fun_neg
    exact ((hasDerivAt_iff_tendsto_slope.mp hF_d0).mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) fun _ hu ↦ ne_of_gt hu)).congr fun s ↦ by
      simp [slope_def_field, g, hF0]
  have hI_le : ∀ {s : ℝ}, 0 < s → ∫ x, f x * Real.exp (-s * f x) ∂P ≤ φ s * g s := by
    intro s hs0
    obtain ⟨hg_int, hglog_int⟩ :=
      integrable_exp_neg_and_mul_log_selfBounding P hs0.le hf_meas hf_nn hf_le
    have hent_nn : 0 ≤ P.entropy (fun x ↦ Real.exp (-s * f x)) :=
      P.entropy_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hg_int hglog_int
    rw [entropy_exp_neg_eq_sub P f s] at hent_nn
    set I : ℝ := ∫ x, f x * Real.exp (-s * f x) ∂P
    have hneg : s * I ≤ -(φ s * Real.log (φ s)) := by linarith
    have hfg : -(φ s * Real.log (φ s)) = s * (φ s * g s) := by
      dsimp only [g]
      field_simp [hs0.ne']
    rw [hfg] at hneg
    exact le_of_mul_le_mul_left hneg hs0
  exact ⟨hφ_pos_all, hg_pos, hg_d, hg_tend, hI_le⟩

private lemma log_integral_exp_mul_integral_sub_le_of_mean_pos
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hbd : HasBoundedDifferences f (fun _ ↦ 1))
    {r : ℝ} (hr : 0 ≤ r) (hcert : IsLowerCertifiable f r)
    (hinf_meas : ∀ i, Measurable fun x : ∀ k, α k ↦ sInf (f '' {y | ∀ j, j ≠ i → y j = x j}))
    (hm_pos : 0 < ∫ y, f y ∂Measure.pi μ) {lam : ℝ} (hlam0 : 0 < lam) (hlam3 : lam < 3) :
    Real.log (∫ x, Real.exp (lam * (∫ y, f y ∂Measure.pi μ - f x)) ∂Measure.pi μ) ≤
      r * (∫ y, f y ∂Measure.pi μ) * lam ^ 2 / (2 * (1 - lam / 3)) := by
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  let x₀ : ∀ i, α i := fun i ↦ Classical.choice (hne i)
  have : Nonempty (∀ i, α i) := ⟨x₀⟩
  set P : Measure (∀ i, α i) := Measure.pi μ
  set m : ℝ := ∫ y, f y ∂P
  set M : ℝ := (∑ _i : ι, (1 : ℝ)) + |f x₀|
  have hf_le : ∀ x, f x ≤ M := fun x ↦ (le_abs_self _).trans (hbd.abs_le_sum_add_abs x₀ x)
  obtain ⟨hφ_pos_all, hg_pos, hg_d, hg_tend, hI_le⟩ :=
    neg_log_integral_exp_neg_div_props P hf_meas hf_nn hf_le hm_pos
  let φ : ℝ → ℝ := fun s ↦ ∫ x, Real.exp (-s * f x) ∂P
  let g : ℝ → ℝ := fun s ↦ -Real.log (φ s) / s
  set C : ℝ := r / (2 * (1 - lam / 3))
  let k : ℝ → ℝ := fun s ↦ Real.log (g s) + C * s
  have hk_d : ∀ s ∈ Ioc (0 : ℝ) lam,
      HasDerivAt k (-(P.entropy (fun x ↦ Real.exp (-s * f x))) / (s ^ 2 * φ s * g s) + C) s := by
    intro s hs
    have hlog_g := (hg_d hs.1).log (hg_pos hs.1).ne'
    have hlin : HasDerivAt (fun u ↦ C * u) C s := by
      simpa using (hasDerivAt_id s).const_mul C
    refine (hlog_g.add hlin).congr_deriv ?_
    ring
  have hk_deriv_nn : ∀ s ∈ Ioc (0 : ℝ) lam, 0 ≤ deriv k s := by
    intro s hs
    rw [(hk_d s hs).deriv]
    have hs0 : 0 < s := hs.1
    have hφs : 0 < φ s := hφ_pos_all s
    have hgs : 0 < g s := hg_pos hs0
    have hent_le := hcert.entropy_exp_neg_mul_le μ hf_meas hf_nn hbd hinf_meas hs0.le
    have hphi_le : bennettPhi s ≤ s ^ 2 / (2 * (1 - lam / 3)) := by
      rw [bennettPhi_def]
      linarith [Real.exp_le_one_add_add_sq_div_of_le hs.2 hlam0.le hlam3]
    have hent_le2 : P.entropy (fun x ↦ Real.exp (-s * f x)) ≤ C * (s ^ 2 * φ s * g s) := by
      calc
        P.entropy (fun x ↦ Real.exp (-s * f x))
          ≤ r * bennettPhi s * ∫ x, f x * Real.exp (-s * f x) ∂P := hent_le
        _ ≤ r * bennettPhi s * (φ s * g s) :=
              mul_le_mul_of_nonneg_left (hI_le hs0) (mul_nonneg hr (bennettPhi_nonneg s))
        _ ≤ r * (s ^ 2 / (2 * (1 - lam / 3))) * (φ s * g s) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi_le hr)
                (mul_nonneg hφs.le hgs.le)
        _ = C * (s ^ 2 * φ s * g s) := by
              dsimp only [C]
              ring
    have hden_pos : 0 < s ^ 2 * φ s * g s := by positivity
    have hdiv : P.entropy (fun x ↦ Real.exp (-s * f x)) / (s ^ 2 * φ s * g s) ≤ C :=
      (div_le_iff₀ hden_pos).mpr hent_le2
    rw [neg_div]
    linarith
  have hk_mono : MonotoneOn k (Ioc 0 lam) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 lam)
      (fun s hs ↦ (hk_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hk_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ hk_deriv_nn s (interior_subset hs)
  have hk_tend : Tendsto k (𝓝[>] 0) (𝓝 (Real.log m)) := by
    have hlog_tend : Tendsto (fun s ↦ Real.log (g s)) (𝓝[>] 0) (𝓝 (Real.log m)) :=
      (Real.continuousAt_log hm_pos.ne').tendsto.comp hg_tend
    have hlin_tend : Tendsto (fun s ↦ C * s) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ ↦ C * s) 0 :=
        (continuous_const.mul continuous_id).continuousAt
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [k, add_zero] using hlog_tend.add hlin_tend
  have hlogm_le : Real.log m ≤ Real.log (g lam) + C * lam := by
    refine le_of_tendsto hk_tend ?_
    filter_upwards [Ioo_mem_nhdsGT hlam0] with s hs
    exact hk_mono ⟨hs.1, hs.2.le⟩ ⟨hlam0, le_rfl⟩ hs.2.le
  have hexp_le : m * Real.exp (-C * lam) ≤ g lam := by
    have hsub : Real.log m - C * lam ≤ Real.log (g lam) := by linarith
    have hexp := Real.exp_le_exp.mpr hsub
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hm_pos, Real.exp_log (hg_pos hlam0),
      ← neg_mul] at hexp
    exact hexp
  have hFlam_le : Real.log (φ lam) ≤ -lam * m * Real.exp (-C * lam) := by
    have hmul := mul_le_mul_of_nonneg_left hexp_le hlam0.le
    rw [show lam * g lam = -Real.log (φ lam) by dsimp only [g]; field_simp [hlam0.ne']] at hmul
    linarith
  have hshift_eq : ∫ x, Real.exp (lam * (m - f x)) ∂P = Real.exp (lam * m) * φ lam := by
    have heq : (fun x ↦ Real.exp (lam * (m - f x))) =
        fun x ↦ Real.exp (lam * m) * Real.exp (-lam * f x) := by
      ext x
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq, integral_const_mul]
  rw [hshift_eq, Real.log_mul (Real.exp_pos _).ne' (hφ_pos_all lam).ne', Real.log_exp]
  have h1exp : 1 - Real.exp (-C * lam) ≤ C * lam := by
    linarith [Real.add_one_le_exp (-C * lam)]
  calc
    lam * m + Real.log (φ lam) ≤ lam * m + -lam * m * Real.exp (-C * lam) :=
      add_le_add_right hFlam_le _
    _ = lam * m * (1 - Real.exp (-C * lam)) := by ring
    _ ≤ lam * m * (C * lam) := mul_le_mul_of_nonneg_left h1exp (mul_nonneg hlam0.le hm_pos.le)
    _ = r * m * lam ^ 2 / (2 * (1 - lam / 3)) := by
          dsimp only [C]
          ring

/-- **McDiarmid–Reed exponential moment bound.** For a measurable nonnegative function
`f : (∀ i, α i) → ℝ` with bounded differences `1`, `r`-lower-certifiability (`0 ≤ r`), and
measurable coordinate lower infima, every `0 ≤ lam < 3` satisfies
`log ∫ exp (lam * (∫ f - f)) ∂Measure.pi μ ≤ r * (∫ f) * lam ^ 2 / (2 * (1 - lam / 3))`. -/
theorem IsLowerCertifiable.log_integral_exp_mul_integral_sub_le
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hbd : HasBoundedDifferences f (fun _ ↦ 1))
    {r : ℝ} (hr : 0 ≤ r) (hcert : IsLowerCertifiable f r)
    (hinf_meas : ∀ i, Measurable fun x : ∀ k, α k ↦ sInf (f '' {y | ∀ j, j ≠ i → y j = x j}))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam3 : lam < 3) :
    Real.log (∫ x, Real.exp (lam * (∫ y, f y ∂Measure.pi μ - f x)) ∂Measure.pi μ) ≤
      r * (∫ y, f y ∂Measure.pi μ) * lam ^ 2 / (2 * (1 - lam / 3)) := by
  rcases hlam0.eq_or_lt with rfl | hlam_pos
  · simp
  have hm_nn : 0 ≤ ∫ y, f y ∂Measure.pi μ := integral_nonneg hf_nn
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
    have : Nonempty (∀ i, α i) := ⟨fun i ↦ Classical.choice (hne i)⟩
    have hf_ae0 : f =ᵐ[Measure.pi μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hf_nn (hbd.integrable μ hf_meas)).mp hm0.symm
    have hexp_ae1 : (fun x ↦ Real.exp (lam * (∫ y, f y ∂Measure.pi μ - f x))) =ᵐ[Measure.pi μ]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hf_ae0] with x hx
      have hx0 : f x = 0 := hx
      rw [← hm0, hx0, sub_zero, mul_zero, Real.exp_zero]
    rw [integral_congr_ae hexp_ae1, integral_const, probReal_univ, smul_eq_mul, mul_one,
      Real.log_one, ← hm0, mul_zero, zero_mul, zero_div]
  · exact log_integral_exp_mul_integral_sub_le_of_mean_pos μ hf_meas hf_nn hbd hr hcert
      hinf_meas hm_pos hlam_pos hlam3

end BennettBoundAndODE

/-! ### 4. McDiarmid–Reed (2006) Theorem 2 Lower-Tail Bernstein Inequalities -/

section LowerTailInequalities

private lemma eq_const_of_isLowerCertifiable_zero {ι : Type*} {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} (hcert : IsLowerCertifiable f 0) (x y : ∀ i, α i) :
    f x = f y := by
  have hle : ∀ u v : ∀ i, α i, f u ≤ f v := fun u v ↦ by
    obtain ⟨J, hJ_card, hJ_spec⟩ := hcert u
    rw [zero_mul] at hJ_card
    have hJ0 : J = ∅ :=
      Finset.card_eq_zero.mp (by exact_mod_cast le_antisymm hJ_card (Nat.cast_nonneg _))
    exact hJ_spec v fun i hi ↦ absurd (hJ0 ▸ hi) (Finset.notMem_empty i)
  exact le_antisymm (hle x y) (hle y x)

/-- **McDiarmid–Reed (2006) Theorem 2 lower-tail Bernstein inequality** on heterogeneous product
probability spaces: for measurable `f ≥ 0` with bounded differences `1`, `r`-lower-certifiability
(`0 ≤ r`), and measurable coordinate lower infima, and for every `0 ≤ t`,
`(Measure.pi μ).real {x | f x ≤ ∫ y, f y ∂Measure.pi μ - t} ≤
  exp (-(t ^ 2 / (2 * (r * ∫ y, f y ∂Measure.pi μ + t / 3))))`. -/
theorem IsLowerCertifiable.measureReal_le_integral_sub_le
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hbd : HasBoundedDifferences f (fun _ ↦ 1))
    {r : ℝ} (hr : 0 ≤ r) (hcert : IsLowerCertifiable f r)
    (hinf_meas : ∀ i, Measurable fun x : ∀ k, α k ↦ sInf (f '' {y | ∀ j, j ≠ i → y j = x j}))
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x ≤ ∫ y, f y ∂Measure.pi μ - t} ≤
      Real.exp (-(t ^ 2 / (2 * (r * ∫ y, f y ∂Measure.pi μ + t / 3)))) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [measureReal_le_one]
  set P : Measure (∀ i, α i) := Measure.pi μ
  set m : ℝ := ∫ y, f y ∂P
  by_cases hmt : m < t
  · have hempty : {x : ∀ i, α i | f x ≤ m - t} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [hf_nn x]
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  push Not at hmt
  have hm_pos : 0 < m := ht_pos.trans_le hmt
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
    let x₀ : ∀ i, α i := fun i ↦ Classical.choice (hne i)
    have hconst : f = fun _ ↦ f x₀ := funext fun x ↦ eq_const_of_isLowerCertifiable_zero hcert x x₀
    have hm_eq : m = f x₀ := by
      dsimp only [m]
      rw [hconst]
      simp
    have hempty : {x : ∀ i, α i | f x ≤ m - t} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [hconst, hm_eq]
      linarith
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  set D : ℝ := r * m + t / 3
  have hD_pos : 0 < D := by positivity
  set lam : ℝ := t / D
  have hlam_pos : 0 < lam := div_pos ht_pos hD_pos
  have hlam3 : lam < 3 := by
    rw [div_lt_iff₀ hD_pos]
    dsimp only [D]
    nlinarith [mul_pos hr_pos hm_pos]
  have hmgf := hcert.log_integral_exp_mul_integral_sub_le μ hf_meas hf_nn hbd hr_pos.le
    hinf_meas hlam_pos.le hlam3
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  let x₀ : ∀ i, α i := fun i ↦ Classical.choice (hne i)
  have : Nonempty (∀ i, α i) := ⟨x₀⟩
  set K : ℝ := (∑ _i : ι, (1 : ℝ)) + |f x₀| + |m|
  have hint_exp : Integrable (fun x ↦ Real.exp (lam * (m - f x))) P := by
    refine integrable_exp_mul_of_mem_Icc (a := -K) (b := K)
      (measurable_const.sub hf_meas).aemeasurable (ae_of_all _ fun x ↦ abs_le.mp ?_)
    calc
      |m - f x| ≤ |m| + |f x| := abs_sub m (f x)
      _ ≤ |m| + ((∑ _i : ι, (1 : ℝ)) + |f x₀|) := by gcongr; exact hbd.abs_le_sum_add_abs x₀ x
      _ = K := by dsimp only [K]; ring
  have hE_pos : 0 < ∫ x, Real.exp (lam * (m - f x)) ∂P := integral_exp_pos hint_exp
  have hset : {x : ∀ i, α i | f x ≤ m - t} = {x : ∀ i, α i | t ≤ m - f x} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  have hmarkov : P.real {x | t ≤ m - f x} ≤
      Real.exp (-lam * t) * ∫ x, Real.exp (lam * (m - f x)) ∂P :=
    measure_ge_le_exp_mul_mgf t hlam_pos.le hint_exp
  have hInt_le : ∫ x, Real.exp (lam * (m - f x)) ∂P ≤
      Real.exp (r * m * lam ^ 2 / (2 * (1 - lam / 3))) := by
    rw [← Real.exp_log hE_pos]
    exact Real.exp_le_exp.mpr hmgf
  refine hmarkov.trans ((mul_le_mul_of_nonneg_left hInt_le (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  have h1lam : 1 - lam / 3 = (r * m) / D := by
    dsimp only [lam, D]
    field_simp [hD_pos.ne']
    ring
  rw [h1lam]
  have hrm_ne : r * m ≠ 0 := (mul_pos hr_pos hm_pos).ne'
  dsimp only [lam]
  field_simp [hD_pos.ne', hrm_ne]
  ring

/-- Strict-threshold corollary of `IsLowerCertifiable.measureReal_le_integral_sub_le`. -/
theorem IsLowerCertifiable.measureReal_lt_integral_sub_le
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hbd : HasBoundedDifferences f (fun _ ↦ 1))
    {r : ℝ} (hr : 0 ≤ r) (hcert : IsLowerCertifiable f r)
    (hinf_meas : ∀ i, Measurable fun x : ∀ k, α k ↦ sInf (f '' {y | ∀ j, j ≠ i → y j = x j}))
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x < ∫ y, f y ∂Measure.pi μ - t} ≤
      Real.exp (-(t ^ 2 / (2 * (r * ∫ y, f y ∂Measure.pi μ + t / 3)))) :=
  (measureReal_mono fun _ hx ↦ show f _ ≤ _ from le_of_lt hx).trans
    (hcert.measureReal_le_integral_sub_le μ hf_meas hf_nn hbd hr hinf_meas ht)

/-- **McDiarmid–Reed (2006) Theorem 2 lower-tail Bernstein inequality** for countable coordinate
spaces: measurability of the coordinate lower infima is deduced automatically from `[∀ i, Countable
(α i)]` and `Measurable f`. -/
theorem IsLowerCertifiable.measureReal_le_integral_sub_le_of_countable
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, Countable (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hbd : HasBoundedDifferences f (fun _ ↦ 1))
    {r : ℝ} (hr : 0 ≤ r) (hcert : IsLowerCertifiable f r)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x ≤ ∫ y, f y ∂Measure.pi μ - t} ≤
      Real.exp (-(t ^ 2 / (2 * (r * ∫ y, f y ∂Measure.pi μ + t / 3)))) :=
  hcert.measureReal_le_integral_sub_le μ hf_meas hf_nn hbd hr
    (fun i ↦ measurable_coordLowerInf_of_countable hf_meas i) ht

/-- Strict-threshold corollary of
`IsLowerCertifiable.measureReal_le_integral_sub_le_of_countable`. -/
theorem IsLowerCertifiable.measureReal_lt_integral_sub_le_of_countable
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, Countable (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hbd : HasBoundedDifferences f (fun _ ↦ 1))
    {r : ℝ} (hr : 0 ≤ r) (hcert : IsLowerCertifiable f r)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x < ∫ y, f y ∂Measure.pi μ - t} ≤
      Real.exp (-(t ^ 2 / (2 * (r * ∫ y, f y ∂Measure.pi μ + t / 3)))) :=
  (measureReal_mono fun _ hx ↦ show f _ ≤ _ from le_of_lt hx).trans
    (hcert.measureReal_le_integral_sub_le_of_countable μ hf_meas hf_nn hbd hr ht)

/-- **McDiarmid–Reed (2006) Theorem 2 lower-tail Bernstein inequality for independent random
variables** taking values in a countable measurable space `S`. -/
theorem iIndepFun.measureReal_comp_le_integral_sub_le_of_isLowerCertifiable
    {ι Ω S : Type*} [Finite ι] [MeasurableSpace Ω] [MeasurableSpace S] [Countable S]
    {P : Measure Ω} {X : ι → Ω → S} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) {f : (ι → S) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hbd : HasBoundedDifferences f (fun _ ↦ 1))
    {r : ℝ} (hr : 0 ≤ r) (hcert : IsLowerCertifiable f r) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | f (fun i ↦ X i ω) ≤ ∫ ω', f (fun i ↦ X i ω') ∂P - t} ≤
      Real.exp (-(t ^ 2 / (2 * (r * ∫ ω', f (fun i ↦ X i ω') ∂P + t / 3)))) := by
  have : Fintype ι := Fintype.ofFinite ι
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  let μ : ι → Measure S := fun i ↦ P.map (X i)
  let φ : Ω → (ι → S) := fun ω i ↦ X i ω
  have hmp : MeasurePreserving φ P (Measure.pi μ) :=
    ⟨Measurable.of_eval hX_meas, hX_indep.map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable⟩
  have hmean : ∫ ω', f (φ ω') ∂P = ∫ y, f y ∂Measure.pi μ := by
    simpa only [Function.comp_def] using hmp.hasLaw.integral_comp hf_meas.aestronglyMeasurable
  have hset : {ω | f (φ ω) ≤ ∫ ω', f (φ ω') ∂P - t} =
      φ ⁻¹' {x | f x ≤ ∫ y, f y ∂Measure.pi μ - t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hmean]
  have hmeas_set : MeasurableSet {x : ι → S | f x ≤ ∫ y, f y ∂Measure.pi μ - t} :=
    measurableSet_le hf_meas measurable_const
  change P.real {ω | f (φ ω) ≤ ∫ ω', f (φ ω') ∂P - t} ≤
    Real.exp (-(t ^ 2 / (2 * (r * ∫ ω', f (φ ω') ∂P + t / 3))))
  rw [hset, hmean, hmp.measureReal_preimage hmeas_set.nullMeasurableSet]
  exact hcert.measureReal_le_integral_sub_le_of_countable μ hf_meas hf_nn hbd hr ht

/-- Strict-threshold corollary of
`iIndepFun.measureReal_comp_le_integral_sub_le_of_isLowerCertifiable`. -/
theorem iIndepFun.measureReal_comp_lt_integral_sub_le_of_isLowerCertifiable
    {ι Ω S : Type*} [Finite ι] [MeasurableSpace Ω] [MeasurableSpace S] [Countable S]
    {P : Measure Ω} {X : ι → Ω → S} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) {f : (ι → S) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hbd : HasBoundedDifferences f (fun _ ↦ 1))
    {r : ℝ} (hr : 0 ≤ r) (hcert : IsLowerCertifiable f r) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | f (fun i ↦ X i ω) < ∫ ω', f (fun i ↦ X i ω') ∂P - t} ≤
      Real.exp (-(t ^ 2 / (2 * (r * ∫ ω', f (fun i ↦ X i ω') ∂P + t / 3)))) := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  exact (measureReal_mono fun _ hx ↦ show f _ ≤ _ from le_of_lt hx).trans
    (hX_indep.measureReal_comp_le_integral_sub_le_of_isLowerCertifiable hX_meas hf_meas hf_nn
      hbd hr hcert ht)

/-- **McDiarmid–Reed (2006) Theorem 2 lower-tail Bernstein inequality for independent random
variables** taking values in a finite discrete measurable space `S`
(`Measurable f` is automatic). -/
theorem iIndepFun.measureReal_comp_le_integral_sub_le_of_finite
    {ι Ω S : Type*} [Finite ι] [MeasurableSpace Ω] [MeasurableSpace S]
    [Finite S] [DiscreteMeasurableSpace S]
    {P : Measure Ω} {X : ι → Ω → S} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) {f : (ι → S) → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hbd : HasBoundedDifferences f (fun _ ↦ 1))
    {r : ℝ} (hr : 0 ≤ r) (hcert : IsLowerCertifiable f r) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | f (fun i ↦ X i ω) ≤ ∫ ω', f (fun i ↦ X i ω') ∂P - t} ≤
      Real.exp (-(t ^ 2 / (2 * (r * ∫ ω', f (fun i ↦ X i ω') ∂P + t / 3)))) :=
  hX_indep.measureReal_comp_le_integral_sub_le_of_isLowerCertifiable hX_meas
    Measurable.of_discrete hf_nn hbd hr hcert ht

/-- Strict-threshold corollary of `iIndepFun.measureReal_comp_le_integral_sub_le_of_finite`. -/
theorem iIndepFun.measureReal_comp_lt_integral_sub_le_of_finite
    {ι Ω S : Type*} [Finite ι] [MeasurableSpace Ω] [MeasurableSpace S]
    [Finite S] [DiscreteMeasurableSpace S]
    {P : Measure Ω} {X : ι → Ω → S} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) {f : (ι → S) → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hbd : HasBoundedDifferences f (fun _ ↦ 1))
    {r : ℝ} (hr : 0 ≤ r) (hcert : IsLowerCertifiable f r) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | f (fun i ↦ X i ω) < ∫ ω', f (fun i ↦ X i ω') ∂P - t} ≤
      Real.exp (-(t ^ 2 / (2 * (r * ∫ ω', f (fun i ↦ X i ω') ∂P + t / 3)))) := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  exact (measureReal_mono fun _ hx ↦ show f _ ≤ _ from le_of_lt hx).trans
    (hX_indep.measureReal_comp_le_integral_sub_le_of_finite hX_meas hf_nn hbd hr hcert ht)

end LowerTailInequalities

/-! ### 5. Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- Two-bit Boolean AND indicator `x ↦ 1_{x 0 && x 1}` on `Fin 2 → Bool`, serving as a positive
`2`-lower-certifiable self-bounding witness. -/
@[expose]
def finTwoAndIndicator (x : Fin 2 → Bool) : ℝ :=
  if x 0 && x 1 then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.finTwoAndIndicator`. -/
theorem finTwoAndIndicator_def (x : Fin 2 → Bool) :
    finTwoAndIndicator x = if x 0 && x 1 then 1 else 0 :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.finTwoAndIndicator`. -/
@[simp, grind =]
theorem finTwoAndIndicator_apply (x : Fin 2 → Bool) :
    finTwoAndIndicator x = if x 0 && x 1 then 1 else 0 :=
  rfl

/-- `finTwoAndIndicator` is `2`-lower-certifiable on `Fin 2 → Bool`. -/
theorem isLowerCertifiable_finTwoAndIndicator :
    IsLowerCertifiable finTwoAndIndicator 2 := by
  intro x
  by_cases hx : x 0 && x 1
  · refine ⟨Finset.univ, ?_, fun y hy ↦ ?_⟩
    · simp [finTwoAndIndicator_apply, hx]
    · have hyx : y = x := funext fun i ↦ hy i (Finset.mem_univ i)
      rw [hyx]
  · refine ⟨∅, ?_, fun y _ ↦ ?_⟩
    · simp [finTwoAndIndicator_apply, hx]
    · have hfx : finTwoAndIndicator x = 0 := by simp [finTwoAndIndicator_apply, hx]
      rw [hfx, finTwoAndIndicator_apply]
      split_ifs <;> norm_num

/-- `finTwoAndIndicator` has coordinatewise bounded differences `1`. -/
theorem hasBoundedDifferences_finTwoAndIndicator :
    HasBoundedDifferences finTwoAndIndicator (fun _ ↦ 1) := by
  rw [hasBoundedDifferences_iff]
  intro _ x x' _
  simp only [finTwoAndIndicator_apply]
  split_ifs <;> norm_num

/-- Under the symmetric fair-coin product `Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool)`,
`finTwoAndIndicator` has exact expectation `1 / 4`. -/
theorem integral_finTwoAndIndicator_fairCoinBool :
    ∫ x, finTwoAndIndicator x ∂Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool) = 1 / 4 := by
  set P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool
  have hsingle : ∀ x : Fin 2 → Bool, P.real {x} = 1 / 4 := by
    intro x
    have hset : ({x} : Set (Fin 2 → Bool)) = Set.univ.pi fun i ↦ {x i} := by
      ext y
      simp [funext_iff]
    have hpi : P {x} = ∏ i : Fin 2, Measure.fairCoinBool {x i} := by
      rw [hset]
      exact Measure.pi_pi (fun _ : Fin 2 ↦ Measure.fairCoinBool) (fun i ↦ {x i})
    have hcoin : ∀ b : Bool, Measure.fairCoinBool ({b} : Set Bool) = (2⁻¹ : ℝ≥0∞) := fun b ↦ by
      cases b <;> simp [Measure.fairCoinBool_apply]
    rw [Measure.real, hpi]
    simp only [hcoin, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [integral_fintype Integrable.of_finite]
  simp_rw [hsingle, smul_eq_mul, ← Finset.mul_sum]
  have hsum : ∑ x : Fin 2 → Bool, finTwoAndIndicator x = 1 := by
    rw [Finset.sum_eq_single (fun _ ↦ true)]
    · simp [finTwoAndIndicator_apply]
    · intro x _ hxne
      have hnot : ¬ (x 0 && x 1) = true := by
        intro h
        apply hxne
        ext i
        fin_cases i <;> simp_all
      simp [finTwoAndIndicator_apply, hnot]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum, mul_one]

/-- Positive concentration witness: McDiarmid–Reed lower-tail inequality instantiated on
`finTwoAndIndicator` under `Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool)`. -/
theorem measureReal_finTwoAndIndicator_le_integral_sub_le {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool)).real
        {x | finTwoAndIndicator x ≤ 1 / 4 - t} ≤
      Real.exp (-(t ^ 2 / (2 * (2 * (1 / 4) + t / 3)))) := by
  have h := isLowerCertifiable_finTwoAndIndicator.measureReal_le_integral_sub_le_of_countable
    (fun _ : Fin 2 ↦ Measure.fairCoinBool) Measurable.of_discrete
    (fun x ↦ by simp only [finTwoAndIndicator_apply]; split_ifs <;> norm_num)
    hasBoundedDifferences_finTwoAndIndicator (by norm_num) ht
  rwa [integral_finTwoAndIndicator_fairCoinBool] at h

/-- Four-bit threshold-3 Hamming-weight indicator `x ↦ 1_{#{i | x i} ≥ 3}` on `Fin 4 → Bool`,
serving as a sharpness witness failing `IsLowerCertifiable · 2`. -/
@[expose]
def finFourThresholdThreeIndicator (x : Fin 4 → Bool) : ℝ :=
  if 3 ≤ (Finset.univ.filter fun i ↦ x i).card then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.finFourThresholdThreeIndicator`. -/
theorem finFourThresholdThreeIndicator_def (x : Fin 4 → Bool) :
    finFourThresholdThreeIndicator x =
      if 3 ≤ (Finset.univ.filter fun i ↦ x i).card then 1 else 0 :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.finFourThresholdThreeIndicator`. -/
@[simp, grind =]
theorem finFourThresholdThreeIndicator_apply (x : Fin 4 → Bool) :
    finFourThresholdThreeIndicator x =
      if 3 ≤ (Finset.univ.filter fun i ↦ x i).card then 1 else 0 :=
  rfl

/-- `finFourThresholdThreeIndicator` has coordinatewise bounded differences `1`. -/
theorem hasBoundedDifferences_finFourThresholdThreeIndicator :
    HasBoundedDifferences finFourThresholdThreeIndicator (fun _ ↦ 1) := by
  rw [hasBoundedDifferences_iff]
  intro _ x x' _
  simp only [finFourThresholdThreeIndicator_apply]
  split_ifs <;> norm_num

/-- Sharpness counterexample: `finFourThresholdThreeIndicator` on `Fin 4 → Bool` has bounded
differences `1` yet fails `IsLowerCertifiable · 2`. -/
theorem not_isLowerCertifiable_finFourThresholdThreeIndicator :
    ¬ IsLowerCertifiable finFourThresholdThreeIndicator 2 := by
  intro hcert
  let x : Fin 4 → Bool := fun i ↦ decide (i ≠ 3)
  have hx_card : (Finset.univ.filter fun i ↦ x i).card = 3 := by decide
  have hx_val : finFourThresholdThreeIndicator x = 1 := by
    simp [finFourThresholdThreeIndicator_apply, hx_card]
  obtain ⟨J, hJ_card, hJ_spec⟩ := hcert x
  rw [hx_val, mul_one] at hJ_card
  have hJ_le : J.card ≤ 2 := by exact_mod_cast hJ_card
  have hex : ∃ i₀ : Fin 4, i₀ ≠ 3 ∧ i₀ ∉ J := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ.erase (3 : Fin 4) ⊆ J := fun i hi ↦ by
      obtain ⟨hne, _⟩ := Finset.mem_erase.mp hi
      exact hall i hne
    have hcard_erase : (Finset.univ.erase (3 : Fin 4)).card = 3 := by decide
    have := Finset.card_le_card hsub
    omega
  obtain ⟨i₀, hi₀3, hi₀J⟩ := hex
  let y : Fin 4 → Bool := Function.update x i₀ false
  have hy_agree : ∀ i ∈ J, y i = x i := fun i hi ↦
    Function.update_of_ne (fun heq ↦ by subst heq; exact hi₀J hi) false x
  have hy_ge := hJ_spec y hy_agree
  have hy_sub : (Finset.univ.filter fun i ↦ y i) = (Finset.univ.erase (3 : Fin 4)).erase i₀ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, y, x]
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi, and_comm]
  have hy_card : (Finset.univ.filter fun i ↦ y i).card = 2 := by
    rw [hy_sub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₀3, Finset.mem_univ _⟩),
      show (Finset.univ.erase (3 : Fin 4)).card = 3 by decide]
  have hy_val : finFourThresholdThreeIndicator y = 0 := by
    simp [finFourThresholdThreeIndicator_apply, hy_card]
  linarith

/-- Combined non-vacuity and sharpness witness on `[Nontrivial]` finite Boolean product spaces. -/
theorem exists_nontrivial_selfBounding_witnesses :
    (∃ (n : ℕ) (_ : Nontrivial (Fin n → Bool)) (f : (Fin n → Bool) → ℝ),
      (∀ x, 0 ≤ f x) ∧ HasBoundedDifferences f (fun _ ↦ 1) ∧ IsLowerCertifiable f 2 ∧
      0 < ∫ x, f x ∂Measure.pi (fun _ : Fin n ↦ Measure.fairCoinBool)) ∧
    (∃ (m : ℕ) (_ : Nontrivial (Fin m → Bool)) (g : (Fin m → Bool) → ℝ),
      (∀ x, 0 ≤ g x) ∧ HasBoundedDifferences g (fun _ ↦ 1) ∧ ¬ IsLowerCertifiable g 2) :=
  ⟨⟨2, inferInstance, finTwoAndIndicator,
      fun x ↦ by simp only [finTwoAndIndicator_apply]; split_ifs <;> norm_num,
      hasBoundedDifferences_finTwoAndIndicator,
      isLowerCertifiable_finTwoAndIndicator,
      by rw [integral_finTwoAndIndicator_fairCoinBool]; norm_num⟩,
    ⟨4, inferInstance, finFourThresholdThreeIndicator,
      fun x ↦ by simp only [finFourThresholdThreeIndicator_apply]; split_ifs <;> norm_num,
      hasBoundedDifferences_finFourThresholdThreeIndicator,
      not_isLowerCertifiable_finFourThresholdThreeIndicator⟩⟩

end Witnesses

end ProbabilityTheory
