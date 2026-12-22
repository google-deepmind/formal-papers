module

public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Mixture Measures, Mixture Transition Kernels, and Finite Mixture Hierarchies

This module characterizes standard simplex weight functions (`Convexity.StdSimplex`) and their
positive-multiplier rescalings, constructs binary and $k$-fold convex mixtures of real-valued
densities, measures, and `ProbabilityTheory.Kernel` transition kernels (establishing Markov kernel
closure, pushforward law compatibility, characteristic function linearity, and bridges to
`TauCeti.Probability.finiteMixtureMeasure`), and formalizes the inductive binary decomposition of
$(k + 1)$-fold mixture hierarchies together with nontrivial separation witnesses on $\mathbb{R}$.

## Main declarations

- `ProbabilityTheory.rescaleStdSimplex`: positive-multiplier
  rescaling on the standard simplex (`Convexity.StdSimplex`).
- `ProbabilityTheory.binaryMixtureDensity`, `ProbabilityTheory.mixtureDensity`,
  `ProbabilityTheory.binaryMixtureMeasure`, `ProbabilityTheory.mixtureMeasure`,
  `ProbabilityTheory.binaryMixtureKernel`, `ProbabilityTheory.mixtureKernel`: binary and $k$-fold
  convex mixtures of functions, measures, and transition kernels.
- `ProbabilityTheory.mixtureMeasure_coe_stdSimplex_eq_finiteMixtureMeasure`,
  `ProbabilityTheory.mixtureKernel_coe_stdSimplex_apply`: bridges identifying finite
  mixtures over `Convexity.StdSimplex ℝ≥0 (Fin k)` with `TauCeti.Probability.finiteMixtureMeasure`.
- `ProbabilityTheory.kMixtureDensities`, `ProbabilityTheory.finiteMixtureDensities`,
  `ProbabilityTheory.kMixtureLaws`, `ProbabilityTheory.finiteMixtureLaws`,
  `ProbabilityTheory.mem_kMixtureDensities_succ_iff`,
  `ProbabilityTheory.mem_kMixtureLaws_succ_iff`: $k$-fold and finite mixture classes and their
  inductive binary decompositions.
- `ProbabilityTheory.isMarkovKernel_mixtureKernel`,
  `ProbabilityTheory.instIsMarkovKernelMixtureKernelStdSimplex`,
  `ProbabilityTheory.mixtureKernel_comp_measure`,
  `ProbabilityTheory.charFun_mixtureMeasure`: Markov kernel closure of simplex mixtures,
  compatibility with measure pushforwards, and linearity of characteristic functions across finite
  mixtures.

## References

* Zhijian He, Shifeng Huo, Tianhui Yang, *An adaptive mixture-population Monte Carlo method for
  likelihood-free inference*, arXiv:2112.00420 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section StdSimplex

open Finset

namespace ProbabilityTheory

/-- Every standard simplex point on an index type $I$ has at least one strictly positive
coordinate. -/
lemma exists_pos_stdSimplex_weights {I : Type*} (t : Convexity.StdSimplex ℝ I) :
    ∃ i : I, 0 < t.weights i := by
  obtain ⟨i, hi⟩ := t.support_weights_nonempty
  exact ⟨i, lt_of_le_of_ne (t.weights_nonneg i) (Finsupp.mem_support_iff.mp hi).symm⟩

/-- For any standard simplex point $t$ on a finite index type $I$ and strictly positive multipliers
$\theta_i > 0$, the weighted sum $\sum_{j \in I} t_j \theta_j$ is strictly positive. -/
lemma sum_stdSimplex_weights_mul_pos {I : Type*} [Fintype I]
    (t : Convexity.StdSimplex ℝ I) {θ : I → ℝ} (hθ : ∀ i, 0 < θ i) :
    0 < ∑ j, t.weights j * θ j := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_stdSimplex_weights t
  exact lt_of_lt_of_le (mul_pos hi₀ (hθ i₀))
    (single_le_sum (fun j _ ↦ mul_nonneg (t.weights_nonneg j) (hθ j).le) (mem_univ i₀))

/-- Positive-multiplier rescaling of a standard simplex point $t$ on a finite type $I$ by strictly
positive weights $\theta_i > 0$, producing the normalized standard simplex point with coordinates
$t_i \theta_i / \sum_{j \in I} t_j \theta_j$. -/
noncomputable def rescaleStdSimplex {I : Type*} [Fintype I]
    (t : Convexity.StdSimplex ℝ I) (θ : I → ℝ) (hθ : ∀ i, 0 < θ i) :
    Convexity.StdSimplex ℝ I where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦
    t.weights i * θ i / ∑ j, t.weights j * θ j
  nonneg i := by
    simpa using div_nonneg (mul_nonneg (t.weights_nonneg i) (hθ i).le)
      (sum_stdSimplex_weights_mul_pos t hθ).le
  total := by
    simp [Finsupp.sum_fintype, ← sum_div, div_self (sum_stdSimplex_weights_mul_pos t hθ).ne']

/-- Explicit equational unfolding of `ProbabilityTheory.rescaleStdSimplex` weights. -/
lemma rescaleStdSimplex_def {I : Type*} [Fintype I]
    (t : Convexity.StdSimplex ℝ I) (θ : I → ℝ) (hθ : ∀ i, 0 < θ i) :
    (rescaleStdSimplex t θ hθ).weights =
      Finsupp.equivFunOnFinite.symm fun i ↦ t.weights i * θ i / ∑ j, t.weights j * θ j :=
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.rescaleStdSimplex`. -/
@[simp, grind =]
lemma rescaleStdSimplex_weights_apply {I : Type*} [Fintype I]
    (t : Convexity.StdSimplex ℝ I) (θ : I → ℝ) (hθ : ∀ i, 0 < θ i) (i : I) :
    (rescaleStdSimplex t θ hθ).weights i = t.weights i * θ i / ∑ j, t.weights j * θ j := by
  simp [rescaleStdSimplex_def]

end ProbabilityTheory

namespace Convexity

/-- The standard simplex over $\mathbb{R}$ on $\mathrm{Fin}\,0$ is empty. -/
instance instIsEmptyStdSimplexFinZero : IsEmpty (StdSimplex ℝ (Fin 0)) :=
  ⟨fun t ↦ by
    have h := t.total_of_fintype
    simp at h⟩

end Convexity

namespace ProbabilityTheory

/-- On $\mathrm{Fin}\,1$, the weight function of every standard simplex point equals the constant
vector $1$. -/
lemma stdSimplex_fin_one_weights (t : Convexity.StdSimplex ℝ (Fin 1)) :
    (t.weights : Fin 1 → ℝ) = fun _ ↦ 1 := by
  ext i
  fin_cases i
  simp

/-- Non-vacuity witness: on the nontrivial space $\mathrm{Fin}\,2 \to \mathbb{R}$, the uniform
vector $(1/2, 1/2)$ belongs to the range of standard simplex weight functions. -/
lemma exists_mem_range_stdSimplex_weights_fin_two :
    ∃ (_ : Nontrivial (Fin 2 → ℝ)) (w : Fin 2 → ℝ),
      w ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)) :=
  ⟨inferInstance, fun _ ↦ 1 / 2,
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩⟩

/-- Non-tautology witness: on the nontrivial space $\mathrm{Fin}\,2 \to \mathbb{R}$, the zero
vector does not belong to the range of standard simplex weight functions. -/
lemma exists_not_mem_range_stdSimplex_weights_fin_two :
    ∃ (_ : Nontrivial (Fin 2 → ℝ)) (w : Fin 2 → ℝ),
      w ∉ Set.range (fun t : Convexity.StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)) := by
  refine ⟨inferInstance, 0, fun h ↦ ?_⟩
  have hsum := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp h).2
  simp at hsum

end ProbabilityTheory

end StdSimplex

section MixtureDefinitions

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- Binary convex combination $\alpha p + (1 - \alpha) q$ of two real-valued functions on $X$. -/
def binaryMixtureDensity {X : Type*} (α : ℝ) (p q : X → ℝ) (x : X) : ℝ :=
  α * p x + (1 - α) * q x

/-- Explicit equational unfolding of `ProbabilityTheory.binaryMixtureDensity`. -/
lemma binaryMixtureDensity_def {X : Type*} (α : ℝ) (p q : X → ℝ) :
    binaryMixtureDensity α p q = fun x ↦ α * p x + (1 - α) * q x :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.binaryMixtureDensity`. -/
@[simp, grind =]
lemma binaryMixtureDensity_apply {X : Type*} (α : ℝ) (p q : X → ℝ) (x : X) :
    binaryMixtureDensity α p q x = α * p x + (1 - α) * q x :=
  rfl

/-- $k$-fold linear combination $\sum_{i=0}^{k-1} w_i p_i$ of real-valued functions on $X$. -/
def mixtureDensity {X : Type*} {k : ℕ} (w : Fin k → ℝ) (p : Fin k → X → ℝ) (x : X) : ℝ :=
  ∑ i, w i * p i x

/-- Explicit equational unfolding of `ProbabilityTheory.mixtureDensity`. -/
lemma mixtureDensity_def {X : Type*} {k : ℕ} (w : Fin k → ℝ) (p : Fin k → X → ℝ) :
    mixtureDensity w p = fun x ↦ ∑ i, w i * p i x :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.mixtureDensity`. -/
@[simp, grind =]
lemma mixtureDensity_apply {X : Type*} {k : ℕ} (w : Fin k → ℝ) (p : Fin k → X → ℝ) (x : X) :
    mixtureDensity w p x = ∑ i, w i * p i x :=
  rfl

/-- Binary nonnegative linear combination $\alpha P + (1 - \alpha) Q$ of two measures on $\Omega$.
-/
noncomputable def binaryMixtureMeasure {Ω : Type*} [MeasurableSpace Ω]
    (α : ℝ) (P Q : Measure Ω) : Measure Ω :=
  ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q

/-- Explicit equational unfolding of `ProbabilityTheory.binaryMixtureMeasure`. -/
lemma binaryMixtureMeasure_def {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (P Q : Measure Ω) :
    binaryMixtureMeasure α P Q = ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q :=
  rfl

/-- Set evaluation of `ProbabilityTheory.binaryMixtureMeasure`. -/
@[simp, grind =]
lemma binaryMixtureMeasure_apply {Ω : Type*} [MeasurableSpace Ω]
    (α : ℝ) (P Q : Measure Ω) (s : Set Ω) :
    binaryMixtureMeasure α P Q s = ENNReal.ofReal α * P s + ENNReal.ofReal (1 - α) * Q s := by
  simp [binaryMixtureMeasure_def]

/-- $k$-fold nonnegative linear combination $\sum_{i=0}^{k-1} w_i P_i$ of measures on $\Omega$. -/
noncomputable def mixtureMeasure {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} (w : Fin k → ℝ) (P : Fin k → Measure Ω) : Measure Ω :=
  ∑ i, ENNReal.ofReal (w i) • P i

/-- Explicit equational unfolding of `ProbabilityTheory.mixtureMeasure`. -/
lemma mixtureMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} (w : Fin k → ℝ) (P : Fin k → Measure Ω) :
    mixtureMeasure w P = ∑ i, ENNReal.ofReal (w i) • P i :=
  rfl

/-- Set evaluation of `ProbabilityTheory.mixtureMeasure`. -/
@[simp, grind =]
lemma mixtureMeasure_apply {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} (w : Fin k → ℝ) (P : Fin k → Measure Ω) (s : Set Ω) :
    mixtureMeasure w P s = ∑ i, ENNReal.ofReal (w i) * P i s := by
  simp [mixtureMeasure_def]

/-- On `Convexity.StdSimplex ℝ≥0 (Fin k)`, `ProbabilityTheory.mixtureMeasure` agrees with
`TauCeti.Probability.finiteMixtureMeasure`. -/
@[simp]
theorem mixtureMeasure_coe_stdSimplex_eq_finiteMixtureMeasure
    {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (P : Fin k → Measure Ω) :
    mixtureMeasure (fun i ↦ (p.weights i : ℝ)) P =
      TauCeti.Probability.finiteMixtureMeasure p P := by
  simp [mixtureMeasure_def, TauCeti.Probability.finiteMixtureMeasure_def]

/-- Pointwise measurability of a binary measure combination of two transition kernels. -/
lemma measurable_binaryMixtureMeasure {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (α : ℝ) (κ η : Kernel S Ω) :
    Measurable (fun s : S ↦ binaryMixtureMeasure α (κ s) (η s)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have h_eq : (fun s : S ↦ binaryMixtureMeasure α (κ s) (η s) B) =
      fun s : S ↦ ENNReal.ofReal α * κ s B + ENNReal.ofReal (1 - α) * η s B := by
    ext s
    exact binaryMixtureMeasure_apply α (κ s) (η s) B
  rw [h_eq]
  exact (measurable_const.mul (Kernel.measurable_coe κ hB)).add
    (measurable_const.mul (Kernel.measurable_coe η hB))

/-- Binary mixture transition kernel $M_\alpha(\kappa, \eta)(s) = \alpha \kappa(s) +
(1 - \alpha) \eta(s)$ from $S$ to $\Omega$. -/
noncomputable def binaryMixtureKernel {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (α : ℝ) (κ η : Kernel S Ω) : Kernel S Ω where
  toFun s := binaryMixtureMeasure α (κ s) (η s)
  measurable' := measurable_binaryMixtureMeasure α κ η

/-- Explicit equational unfolding of `ProbabilityTheory.binaryMixtureKernel`. -/
lemma binaryMixtureKernel_def {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (α : ℝ) (κ η : Kernel S Ω) :
    binaryMixtureKernel α κ η =
      ⟨fun s ↦ binaryMixtureMeasure α (κ s) (η s), measurable_binaryMixtureMeasure α κ η⟩ :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.binaryMixtureKernel`. -/
@[simp, grind =]
lemma binaryMixtureKernel_apply {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (α : ℝ) (κ η : Kernel S Ω) (s : S) :
    binaryMixtureKernel α κ η s = binaryMixtureMeasure α (κ s) (η s) :=
  rfl

/-- Pointwise measurability of a $k$-fold measure combination of transition kernels. -/
lemma measurable_mixtureMeasure {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {k : ℕ} (w : Fin k → ℝ) (κ : Fin k → Kernel S Ω) :
    Measurable (fun s : S ↦ mixtureMeasure w (fun i ↦ κ i s)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have h_eq : (fun s : S ↦ mixtureMeasure w (fun i ↦ κ i s) B) =
      fun s : S ↦ ∑ i, ENNReal.ofReal (w i) * κ i s B := by
    ext s
    exact mixtureMeasure_apply w (fun i ↦ κ i s) B
  rw [h_eq]
  exact Finset.measurable_sum univ fun i _ ↦ measurable_const.mul (Kernel.measurable_coe (κ i) hB)

/-- $k$-fold mixture transition kernel $M_w(\kappa)(s) = \sum_{i=0}^{k-1} w_i \kappa_i(s)$ from
$S$ to $\Omega$. -/
noncomputable def mixtureKernel {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {k : ℕ} (w : Fin k → ℝ) (κ : Fin k → Kernel S Ω) : Kernel S Ω where
  toFun s := mixtureMeasure w (fun i ↦ κ i s)
  measurable' := measurable_mixtureMeasure w κ

/-- Explicit equational unfolding of `ProbabilityTheory.mixtureKernel`. -/
lemma mixtureKernel_def {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {k : ℕ} (w : Fin k → ℝ) (κ : Fin k → Kernel S Ω) :
    mixtureKernel w κ =
      ⟨fun s ↦ mixtureMeasure w (fun i ↦ κ i s), measurable_mixtureMeasure w κ⟩ :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.mixtureKernel`. -/
@[simp, grind =]
lemma mixtureKernel_apply {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {k : ℕ} (w : Fin k → ℝ) (κ : Fin k → Kernel S Ω) (s : S) :
    mixtureKernel w κ s = mixtureMeasure w (fun i ↦ κ i s) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.mixtureKernel` at coerced simplex weights from
`Convexity.StdSimplex ℝ≥0 (Fin k)` in terms of `TauCeti.Probability.finiteMixtureMeasure`. -/
theorem mixtureKernel_coe_stdSimplex_apply
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {k : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (κ : Fin k → Kernel S Ω) (s : S) :
    mixtureKernel (fun i ↦ (p.weights i : ℝ)) κ s =
      TauCeti.Probability.finiteMixtureMeasure p (fun i ↦ κ i s) := by
  simp

end ProbabilityTheory

end MixtureDefinitions

section MixtureHierarchy

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

/-- The class $\mathcal{S}_k$ of $k$-fold convex combinations of functions in
$S \subseteq (X \to \mathbb{R})$ with standard simplex weights. -/
def kMixtureDensities {X : Type*} (S : Set (X → ℝ)) (k : ℕ) : Set (X → ℝ) :=
  {f | ∃ (t : Convexity.StdSimplex ℝ (Fin k)) (p : Fin k → X → ℝ),
    (∀ i, p i ∈ S) ∧ f = mixtureDensity (t.weights : Fin k → ℝ) p}

/-- Explicit equational unfolding of `ProbabilityTheory.kMixtureDensities`. -/
lemma kMixtureDensities_def {X : Type*} (S : Set (X → ℝ)) (k : ℕ) :
    kMixtureDensities S k =
      {f | ∃ (t : Convexity.StdSimplex ℝ (Fin k)) (p : Fin k → X → ℝ),
        (∀ i, p i ∈ S) ∧ f = mixtureDensity (t.weights : Fin k → ℝ) p} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.kMixtureDensities`. -/
@[simp, grind =]
lemma mem_kMixtureDensities_iff {X : Type*} {S : Set (X → ℝ)} {k : ℕ} {f : X → ℝ} :
    f ∈ kMixtureDensities S k ↔
      ∃ (t : Convexity.StdSimplex ℝ (Fin k)) (p : Fin k → X → ℝ),
        (∀ i, p i ∈ S) ∧ f = mixtureDensity (t.weights : Fin k → ℝ) p :=
  Iff.rfl

/-- Coordinate characterization of $\mathcal{S}_k$ in terms of nonnegative weight vectors summing
to $1$. -/
lemma mem_kMixtureDensities_iff_weights {X : Type*} {S : Set (X → ℝ)} {k : ℕ} {f : X → ℝ} :
    f ∈ kMixtureDensities S k ↔
      ∃ (w : Fin k → ℝ) (p : Fin k → X → ℝ),
        ((∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) ∧ (∀ i, p i ∈ S) ∧ f = mixtureDensity w p := by
  rw [mem_kMixtureDensities_iff]
  constructor
  · rintro ⟨t, p, hp, rfl⟩
    exact ⟨t.weights, p, ⟨t.weights_nonneg, t.total_of_fintype⟩, hp, rfl⟩
  · rintro ⟨w, p, hw, hp, rfl⟩
    obtain ⟨t, rfl⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr hw
    exact ⟨t, p, hp, rfl⟩

/-- The class $\mathcal{S}_* = \bigcup_{k \in \mathbb{N}} \mathcal{S}_k$ of all finite convex
combinations of functions in $S \subseteq (X \to \mathbb{R})$. -/
def finiteMixtureDensities {X : Type*} (S : Set (X → ℝ)) : Set (X → ℝ) :=
  ⋃ k : ℕ, kMixtureDensities S k

/-- Explicit equational unfolding of `ProbabilityTheory.finiteMixtureDensities`. -/
lemma finiteMixtureDensities_def {X : Type*} (S : Set (X → ℝ)) :
    finiteMixtureDensities S = ⋃ k : ℕ, kMixtureDensities S k :=
  rfl

/-- Membership characterization for `ProbabilityTheory.finiteMixtureDensities`. -/
@[simp, grind =]
lemma mem_finiteMixtureDensities_iff {X : Type*} {S : Set (X → ℝ)} {f : X → ℝ} :
    f ∈ finiteMixtureDensities S ↔ ∃ k : ℕ, f ∈ kMixtureDensities S k :=
  Set.mem_iUnion

/-- The class $\mathcal{P}_k$ of $k$-fold mixtures of measures in $S$ with standard simplex
weights. -/
def kMixtureLaws {Ω : Type*} [MeasurableSpace Ω]
    (S : Set (Measure Ω)) (k : ℕ) : Set (Measure Ω) :=
  {Q | ∃ (t : Convexity.StdSimplex ℝ (Fin k)) (P : Fin k → Measure Ω),
    (∀ i, P i ∈ S) ∧ Q = mixtureMeasure (t.weights : Fin k → ℝ) P}

/-- Explicit equational unfolding of `ProbabilityTheory.kMixtureLaws`. -/
lemma kMixtureLaws_def {Ω : Type*} [MeasurableSpace Ω] (S : Set (Measure Ω)) (k : ℕ) :
    kMixtureLaws S k =
      {Q | ∃ (t : Convexity.StdSimplex ℝ (Fin k)) (P : Fin k → Measure Ω),
        (∀ i, P i ∈ S) ∧ Q = mixtureMeasure (t.weights : Fin k → ℝ) P} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.kMixtureLaws`. -/
@[simp, grind =]
lemma mem_kMixtureLaws_iff {Ω : Type*} [MeasurableSpace Ω]
    {S : Set (Measure Ω)} {k : ℕ} {Q : Measure Ω} :
    Q ∈ kMixtureLaws S k ↔
      ∃ (t : Convexity.StdSimplex ℝ (Fin k)) (P : Fin k → Measure Ω),
        (∀ i, P i ∈ S) ∧ Q = mixtureMeasure (t.weights : Fin k → ℝ) P :=
  Iff.rfl

/-- Coordinate characterization of $\mathcal{P}_k$ in terms of nonnegative weight vectors summing
to $1$. -/
lemma mem_kMixtureLaws_iff_weights {Ω : Type*} [MeasurableSpace Ω]
    {S : Set (Measure Ω)} {k : ℕ} {Q : Measure Ω} :
    Q ∈ kMixtureLaws S k ↔
      ∃ (w : Fin k → ℝ) (P : Fin k → Measure Ω),
        ((∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) ∧ (∀ i, P i ∈ S) ∧ Q = mixtureMeasure w P := by
  rw [mem_kMixtureLaws_iff]
  constructor
  · rintro ⟨t, P, hP, rfl⟩
    exact ⟨t.weights, P, ⟨t.weights_nonneg, t.total_of_fintype⟩, hP, rfl⟩
  · rintro ⟨w, P, hw, hP, rfl⟩
    obtain ⟨t, rfl⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr hw
    exact ⟨t, P, hP, rfl⟩

/-- The class $\mathcal{P}_* = \bigcup_{k \in \mathbb{N}} \mathcal{P}_k$ of all finite mixtures of
measures in $S$. -/
def finiteMixtureLaws {Ω : Type*} [MeasurableSpace Ω]
    (S : Set (Measure Ω)) : Set (Measure Ω) :=
  ⋃ k : ℕ, kMixtureLaws S k

/-- Explicit equational unfolding of `ProbabilityTheory.finiteMixtureLaws`. -/
lemma finiteMixtureLaws_def {Ω : Type*} [MeasurableSpace Ω] (S : Set (Measure Ω)) :
    finiteMixtureLaws S = ⋃ k : ℕ, kMixtureLaws S k :=
  rfl

/-- Membership characterization for `ProbabilityTheory.finiteMixtureLaws`. -/
@[simp, grind =]
lemma mem_finiteMixtureLaws_iff {Ω : Type*} [MeasurableSpace Ω]
    {S : Set (Measure Ω)} {Q : Measure Ω} :
    Q ∈ finiteMixtureLaws S ↔ ∃ k : ℕ, Q ∈ kMixtureLaws S k :=
  Set.mem_iUnion

/-- The $0$-fold mixture density class $\mathcal{S}_0$ is empty. -/
@[simp]
lemma kMixtureDensities_zero {X : Type*} (S : Set (X → ℝ)) :
    kMixtureDensities S 0 = ∅ := by
  ext f
  simp only [mem_kMixtureDensities_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro t
  exact isEmptyElim t

/-- The $0$-fold mixture law class $\mathcal{P}_0$ is empty. -/
@[simp]
lemma kMixtureLaws_zero {Ω : Type*} [MeasurableSpace Ω] (S : Set (Measure Ω)) :
    kMixtureLaws S 0 = ∅ := by
  ext Q
  simp only [mem_kMixtureLaws_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro t
  exact isEmptyElim t

/-- The $1$-fold mixture density class $\mathcal{S}_1$ equals $S$. -/
@[simp]
lemma kMixtureDensities_one {X : Type*} (S : Set (X → ℝ)) :
    kMixtureDensities S 1 = S := by
  ext f
  rw [mem_kMixtureDensities_iff_weights]
  constructor
  · rintro ⟨w, p, ⟨-, hw₁⟩, hp, rfl⟩
    have hw0 : w 0 = 1 := by simpa using hw₁
    have h_eq : mixtureDensity w p = p 0 := by
      ext x
      simp [hw0]
    rw [h_eq]
    exact hp 0
  · intro hf
    refine ⟨fun _ ↦ 1, fun _ ↦ f, ⟨fun _ ↦ zero_le_one, by simp⟩, fun _ ↦ hf, ?_⟩
    ext x
    simp

/-- The $1$-fold mixture law class $\mathcal{P}_1$ equals $S$. -/
@[simp]
lemma kMixtureLaws_one {Ω : Type*} [MeasurableSpace Ω] (S : Set (Measure Ω)) :
    kMixtureLaws S 1 = S := by
  ext Q
  rw [mem_kMixtureLaws_iff_weights]
  constructor
  · rintro ⟨w, P, ⟨-, hw₁⟩, hP, rfl⟩
    have hw0 : w 0 = 1 := by simpa using hw₁
    have h_eq : mixtureMeasure w P = P 0 := by
      ext A _
      simp [hw0]
    rw [h_eq]
    exact hP 0
  · intro hQ
    refine ⟨fun _ ↦ 1, fun _ ↦ Q, ⟨fun _ ↦ zero_le_one, by simp⟩, fun _ ↦ hQ, ?_⟩
    ext A _
    simp

/-- Every $k$-fold mixture density class $\mathcal{S}_k$ is contained in $\mathcal{S}_*$. -/
lemma subset_kMixtureDensities_finiteMixtureDensities {X : Type*} (S : Set (X → ℝ)) (k : ℕ) :
    kMixtureDensities S k ⊆ finiteMixtureDensities S :=
  Set.subset_iUnion (kMixtureDensities S) k

/-- Every $k$-fold mixture law class $\mathcal{P}_k$ is contained in $\mathcal{P}_*$. -/
lemma subset_kMixtureLaws_finiteMixtureLaws {Ω : Type*} [MeasurableSpace Ω]
    (S : Set (Measure Ω)) (k : ℕ) :
    kMixtureLaws S k ⊆ finiteMixtureLaws S :=
  Set.subset_iUnion (kMixtureLaws S) k

private lemma fin_snoc_mem {α : Type*} {S : Set α} {k : ℕ} {p : Fin k → α} {x : α}
    (hp : ∀ i, p i ∈ S) (hx : x ∈ S) (i : Fin (k + 1)) :
    Fin.snoc (α := fun _ ↦ α) p x i ∈ S :=
  Fin.lastCases (by simpa using hx) (fun j ↦ by simpa using hp j) i

private lemma stdSimplex_snoc {k : ℕ} {w₁ : Fin k → ℝ} {α : ℝ}
    (hw₁₀ : ∀ i, 0 ≤ w₁ i) (hw₁₁ : ∑ i, w₁ i = 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let w : Fin (k + 1) → ℝ := Fin.snoc (fun i ↦ α * w₁ i) (1 - α)
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := by
  intro w
  refine ⟨fun i ↦ ?_, ?_⟩
  · refine Fin.lastCases (by simpa [w] using sub_nonneg.mpr hα1) (fun j ↦ ?_) i
    simpa [w] using mul_nonneg hα0 (hw₁₀ j)
  · simp only [w]
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    simp_rw [Fin.snoc_castSucc, ← mul_sum, hw₁₁, mul_one, add_sub_cancel]

private lemma stdSimplex_succ_weights {k : ℕ} {w : Fin (k + 1) → ℝ}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) :
    let α := ∑ i : Fin k, w (Fin.castSucc i)
    0 ≤ α ∧ w (Fin.last k) = 1 - α ∧ α ≤ 1 := by
  intro α
  have hα0 : 0 ≤ α := sum_nonneg fun i _ ↦ hw₀ (Fin.castSucc i)
  have h_last : w (Fin.last k) = 1 - α := by
    rw [Fin.sum_univ_castSucc] at hw₁
    linarith
  have hα1 : α ≤ 1 := by linarith [hw₀ (Fin.last k), h_last]
  exact ⟨hα0, h_last, hα1⟩

/-- For $k \ge 1$, the mixture density classes satisfy $\mathcal{S}_k \subseteq
\mathcal{S}_{k+1}$. -/
lemma kMixtureDensities_mono_k {X : Type*} (S : Set (X → ℝ)) {k : ℕ} (hk : 1 ≤ k) :
    kMixtureDensities S k ⊆ kMixtureDensities S (k + 1) := by
  intro f hf
  rw [mem_kMixtureDensities_iff_weights] at hf ⊢
  rcases hf with ⟨w, p, ⟨hw₀, hw₁⟩, hp, rfl⟩
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  refine ⟨Fin.snoc w 0, Fin.snoc p (p 0), ?_, fin_snoc_mem hp (hp 0), ?_⟩
  · simpa using stdSimplex_snoc hw₀ hw₁ zero_le_one le_rfl
  · ext x
    simp only [mixtureDensity_apply]
    rw [Fin.sum_univ_castSucc, Fin.snoc_last, zero_mul, add_zero]
    simp_rw [Fin.snoc_castSucc]

/-- For $k \ge 1$, the mixture law classes satisfy $\mathcal{P}_k \subseteq \mathcal{P}_{k+1}$. -/
lemma kMixtureLaws_mono_k {Ω : Type*} [MeasurableSpace Ω]
    (S : Set (Measure Ω)) {k : ℕ} (hk : 1 ≤ k) :
    kMixtureLaws S k ⊆ kMixtureLaws S (k + 1) := by
  intro Q hQ
  rw [mem_kMixtureLaws_iff_weights] at hQ ⊢
  rcases hQ with ⟨w, P, ⟨hw₀, hw₁⟩, hP, rfl⟩
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  refine ⟨Fin.snoc w 0, Fin.snoc P (P 0), ?_, fin_snoc_mem hP (hP 0), ?_⟩
  · simpa using stdSimplex_snoc hw₀ hw₁ zero_le_one le_rfl
  · ext A _
    simp only [mixtureMeasure_apply]
    rw [Fin.sum_univ_castSucc, Fin.snoc_last, ENNReal.ofReal_zero, zero_mul, add_zero]
    simp_rw [Fin.snoc_castSucc]

/-- For every $k \ge 1$, the base function class $S$ is contained in $\mathcal{S}_k$. -/
lemma self_subset_kMixtureDensities {X : Type*} (S : Set (X → ℝ)) {k : ℕ} (hk : 1 ≤ k) :
    S ⊆ kMixtureDensities S k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih => exact ih.trans (kMixtureDensities_mono_k S hm)

/-- The base function class $S$ is contained in the finite mixture class $\mathcal{S}_*$. -/
lemma self_subset_finiteMixtureDensities {X : Type*} (S : Set (X → ℝ)) :
    S ⊆ finiteMixtureDensities S :=
  (self_subset_kMixtureDensities S le_rfl).trans
    (subset_kMixtureDensities_finiteMixtureDensities S 1)

/-- For every $k \ge 1$, the base measure class $S$ is contained in $\mathcal{P}_k$. -/
lemma self_subset_kMixtureLaws {Ω : Type*} [MeasurableSpace Ω]
    (S : Set (Measure Ω)) {k : ℕ} (hk : 1 ≤ k) :
    S ⊆ kMixtureLaws S k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih => exact ih.trans (kMixtureLaws_mono_k S hm)

/-- The base measure class $S$ is contained in the finite mixture law class $\mathcal{P}_*$. -/
lemma self_subset_finiteMixtureLaws {Ω : Type*} [MeasurableSpace Ω] (S : Set (Measure Ω)) :
    S ⊆ finiteMixtureLaws S :=
  (self_subset_kMixtureLaws S le_rfl).trans (subset_kMixtureLaws_finiteMixtureLaws S 1)

/-- A binary convex combination $\alpha f_1 + (1 - \alpha) f_2$ of $f_1 \in \mathcal{S}_k$ and
$f_2 \in S$ with $\alpha \in [0, 1]$ belongs to $\mathcal{S}_{k+1}$. -/
lemma binaryMixtureDensity_mem_kMixtureDensities_succ {X : Type*} {S : Set (X → ℝ)} {k : ℕ}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {f₁ f₂ : X → ℝ}
    (hf₁ : f₁ ∈ kMixtureDensities S k) (hf₂ : f₂ ∈ S) :
    binaryMixtureDensity α f₁ f₂ ∈ kMixtureDensities S (k + 1) := by
  rw [mem_kMixtureDensities_iff_weights] at hf₁ ⊢
  rcases hf₁ with ⟨w₁, p₁, ⟨hw₁₀, hw₁₁⟩, hp₁, rfl⟩
  let w : Fin (k + 1) → ℝ := Fin.snoc (fun i ↦ α * w₁ i) (1 - α)
  let p : Fin (k + 1) → X → ℝ := Fin.snoc p₁ f₂
  refine ⟨w, p, stdSimplex_snoc hw₁₀ hw₁₁ hα0 hα1, fin_snoc_mem hp₁ hf₂, ?_⟩
  ext x
  simp only [binaryMixtureDensity_apply, mixtureDensity_apply, w, p]
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_last]
  simp_rw [Fin.snoc_castSucc, mul_assoc, ← mul_sum]

/-- Inductive decomposition of $(k+1)$-fold density mixtures ($k \ge 1$): a function belongs to
$\mathcal{S}_{k+1}$ if and only if it is a binary convex combination
$\alpha f_1 + (1 - \alpha) f_2$ with $\alpha \in [0, 1]$, $f_1 \in \mathcal{S}_k$, and
$f_2 \in S$. -/
theorem mem_kMixtureDensities_succ_iff {X : Type*} (S : Set (X → ℝ)) {k : ℕ} (hk : 1 ≤ k)
    {f : X → ℝ} :
    f ∈ kMixtureDensities S (k + 1) ↔
      ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ ∃ f₁ ∈ kMixtureDensities S k, ∃ f₂ ∈ S,
        f = binaryMixtureDensity α f₁ f₂ := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  constructor
  · rw [mem_kMixtureDensities_iff_weights]
    rintro ⟨w, p, ⟨hw₀, hw₁⟩, hp, rfl⟩
    let α := ∑ i : Fin k, w (Fin.castSucc i)
    obtain ⟨hα0, h_last, hα1⟩ := stdSimplex_succ_weights hw₀ hw₁
    rcases eq_or_lt_of_le hα0 with hα_zero | hα_pos
    · have hw_zero : ∀ i : Fin k, w (Fin.castSucc i) = 0 := fun i ↦
        (sum_eq_zero_iff_of_nonneg fun j _ ↦ hw₀ (Fin.castSucc j)).mp
          hα_zero.symm i (mem_univ i)
      refine ⟨0, le_rfl, zero_le_one, p 0, self_subset_kMixtureDensities S hk (hp 0),
        p (Fin.last k), hp (Fin.last k), ?_⟩
      ext x
      simp only [mixtureDensity_apply, binaryMixtureDensity_apply, zero_mul, zero_add, sub_zero,
        one_mul]
      rw [Fin.sum_univ_castSucc]
      simp [hw_zero, h_last]
    · let w₁ : Fin k → ℝ := fun i ↦ w (Fin.castSucc i) / α
      let p₁ : Fin k → X → ℝ := fun i ↦ p (Fin.castSucc i)
      have hf₁_mem : mixtureDensity w₁ p₁ ∈ kMixtureDensities S k := by
        rw [mem_kMixtureDensities_iff_weights]
        refine ⟨w₁, p₁, ⟨fun i ↦ div_nonneg (hw₀ _) hα_pos.le, ?_⟩,
          fun i ↦ hp (Fin.castSucc i), rfl⟩
        dsimp [w₁]
        rw [← sum_div, div_self hα_pos.ne']
      refine ⟨α, hα0, hα1, mixtureDensity w₁ p₁, hf₁_mem,
        p (Fin.last k), hp (Fin.last k), ?_⟩
      ext x
      simp only [mixtureDensity_apply, binaryMixtureDensity_apply, mul_sum]
      rw [Fin.sum_univ_castSucc, h_last]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      dsimp [w₁, p₁]
      rw [← mul_assoc, mul_div_cancel₀ _ hα_pos.ne']
  · rintro ⟨α, hα0, hα1, f₁, hf₁, f₂, hf₂, rfl⟩
    exact binaryMixtureDensity_mem_kMixtureDensities_succ hα0 hα1 hf₁ hf₂

/-- A binary convex combination $\alpha P_1 + (1 - \alpha) P_2$ of $P_1 \in \mathcal{P}_k$ and
$P_2 \in S$ with $\alpha \in [0, 1]$ belongs to $\mathcal{P}_{k+1}$. -/
lemma binaryMixtureMeasure_mem_kMixtureLaws_succ {Ω : Type*} [MeasurableSpace Ω]
    {S : Set (Measure Ω)} {k : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P₁ P₂ : Measure Ω} (hP₁ : P₁ ∈ kMixtureLaws S k) (hP₂ : P₂ ∈ S) :
    binaryMixtureMeasure α P₁ P₂ ∈ kMixtureLaws S (k + 1) := by
  rw [mem_kMixtureLaws_iff_weights] at hP₁ ⊢
  rcases hP₁ with ⟨w₁, P₁_comp, ⟨hw₁₀, hw₁₁⟩, hP₁_mem, rfl⟩
  let w : Fin (k + 1) → ℝ := Fin.snoc (fun i ↦ α * w₁ i) (1 - α)
  let P : Fin (k + 1) → Measure Ω := Fin.snoc P₁_comp P₂
  refine ⟨w, P, stdSimplex_snoc hw₁₀ hw₁₁ hα0 hα1, fin_snoc_mem hP₁_mem hP₂, ?_⟩
  ext A _
  simp only [binaryMixtureMeasure_apply, mixtureMeasure_apply, w, P]
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_last, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  simp [Fin.snoc_castSucc, ENNReal.ofReal_mul hα0, mul_assoc]

/-- Inductive decomposition of $(k+1)$-fold mixture laws ($k \ge 1$): a measure belongs to
$\mathcal{P}_{k+1}$ if and only if it is a binary convex combination
$\alpha P_1 + (1 - \alpha) P_2$ with $\alpha \in [0, 1]$, $P_1 \in \mathcal{P}_k$, and
$P_2 \in S$. -/
theorem mem_kMixtureLaws_succ_iff {Ω : Type*} [MeasurableSpace Ω]
    (S : Set (Measure Ω)) {k : ℕ} (hk : 1 ≤ k) {Q : Measure Ω} :
    Q ∈ kMixtureLaws S (k + 1) ↔
      ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ ∃ P₁ ∈ kMixtureLaws S k, ∃ P₂ ∈ S,
        Q = binaryMixtureMeasure α P₁ P₂ := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  constructor
  · rw [mem_kMixtureLaws_iff_weights]
    rintro ⟨w, P, ⟨hw₀, hw₁⟩, hP, rfl⟩
    let α := ∑ i : Fin k, w (Fin.castSucc i)
    obtain ⟨hα0, h_last, hα1⟩ := stdSimplex_succ_weights hw₀ hw₁
    rcases eq_or_lt_of_le hα0 with hα_zero | hα_pos
    · have hw_zero : ∀ i : Fin k, w (Fin.castSucc i) = 0 := fun i ↦
        (sum_eq_zero_iff_of_nonneg fun j _ ↦ hw₀ (Fin.castSucc j)).mp
          hα_zero.symm i (mem_univ i)
      refine ⟨0, le_rfl, zero_le_one, P 0, self_subset_kMixtureLaws S hk (hP 0),
        P (Fin.last k), hP (Fin.last k), ?_⟩
      ext A _
      simp only [mixtureMeasure_apply, binaryMixtureMeasure_apply, ENNReal.ofReal_zero, zero_mul,
        zero_add, sub_zero, ENNReal.ofReal_one, one_mul]
      rw [Fin.sum_univ_castSucc]
      simp [hw_zero, h_last]
    · let w₁ : Fin k → ℝ := fun i ↦ w (Fin.castSucc i) / α
      let P₁ : Fin k → Measure Ω := fun i ↦ P (Fin.castSucc i)
      have hw₁_mem : mixtureMeasure w₁ P₁ ∈ kMixtureLaws S k := by
        rw [mem_kMixtureLaws_iff_weights]
        refine ⟨w₁, P₁, ⟨fun i ↦ div_nonneg (hw₀ _) hα_pos.le, ?_⟩,
          fun i ↦ hP (Fin.castSucc i), rfl⟩
        dsimp [w₁]
        rw [← sum_div, div_self hα_pos.ne']
      refine ⟨α, hα0, hα1, mixtureMeasure w₁ P₁, hw₁_mem, P (Fin.last k), hP (Fin.last k), ?_⟩
      ext A _
      simp only [mixtureMeasure_apply, binaryMixtureMeasure_apply, mul_sum]
      rw [Fin.sum_univ_castSucc, h_last]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      dsimp [w₁, P₁]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hα0, mul_div_cancel₀ _ hα_pos.ne']
  · rintro ⟨α, hα0, hα1, P₁, hP₁, P₂, hP₂, rfl⟩
    exact binaryMixtureMeasure_mem_kMixtureLaws_succ hα0 hα1 hP₁ hP₂

/-- Non-vacuity witness: on $\mathbb{R}$, the affine shift $x \mapsto x + 1$ belongs to the
$2$-fold mixture density class of $\{x \mapsto x,\, x \mapsto x + 2\}$. -/
theorem exists_mem_kMixtureDensities_two :
    (fun x : ℝ ↦ x + 1) ∈ kMixtureDensities {fun x : ℝ ↦ x, fun x : ℝ ↦ x + 2} 2 := by
  rw [mem_kMixtureDensities_iff_weights]
  refine ⟨fun _ ↦ 1 / 2, ![fun x : ℝ ↦ x, fun x : ℝ ↦ x + 2],
    ⟨fun _ ↦ by norm_num, by simp⟩, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · ext x
    simp only [mixtureDensity_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Non-tautology witness: on $\mathbb{R}$, the affine shift $x \mapsto x + 3$ does not belong to
the $2$-fold mixture density class of $\{x \mapsto x,\, x \mapsto x + 2\}$. -/
theorem exists_not_mem_kMixtureDensities_two :
    (fun x : ℝ ↦ x + 3) ∉ kMixtureDensities {fun x : ℝ ↦ x, fun x : ℝ ↦ x + 2} 2 := by
  rw [mem_kMixtureDensities_iff_weights]
  rintro ⟨w, p, ⟨hw₀, hw₁⟩, hp, h_eq⟩
  have hval := congr_fun h_eq 0
  simp only [mixtureDensity_apply, Fin.sum_univ_two, zero_add] at hval
  have hp_le (i : Fin 2) : p i 0 ≤ 2 := by
    rcases Set.mem_insert_iff.mp (hp i) with h | h
    · rw [h]
      norm_num
    · rw [Set.mem_singleton_iff.mp h]
      norm_num
  have hw_sum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw₁
  nlinarith [hw₀ 0, hw₀ 1, hp_le 0, hp_le 1]

/-- Non-vacuity witness: on $\mathbb{R}$, the uniform two-point probability measure
$\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ belongs to the $2$-fold mixture law class of
$\{\delta_0, \delta_1\}$. -/
theorem exists_mem_kMixtureLaws_two :
    ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) ∈
      kMixtureLaws {Measure.dirac (0 : ℝ), Measure.dirac (1 : ℝ)} 2 := by
  rw [mem_kMixtureLaws_iff_weights]
  refine ⟨fun _ ↦ 1 / 2, ![Measure.dirac (0 : ℝ), Measure.dirac (1 : ℝ)],
    ⟨fun _ ↦ by norm_num, by simp⟩, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · ext s _
    simp [Fin.sum_univ_two]

/-- Non-tautology witness: on $\mathbb{R}$, the Dirac measure $\delta_2$ does not belong to the
$2$-fold mixture law class of $\{\delta_0, \delta_1\}$. -/
theorem exists_not_mem_kMixtureLaws_two :
    Measure.dirac (2 : ℝ) ∉ kMixtureLaws {Measure.dirac (0 : ℝ), Measure.dirac (1 : ℝ)} 2 := by
  rw [mem_kMixtureLaws_iff_weights]
  rintro ⟨w, P, -, hP, h_eq⟩
  have hval : Measure.dirac (2 : ℝ) ({2} : Set ℝ) = mixtureMeasure w P ({2} : Set ℝ) := by
    rw [h_eq]
  have hP_zero (i : Fin 2) : P i ({2} : Set ℝ) = 0 := by
    rcases Set.mem_insert_iff.mp (hP i) with h | h
    · rw [h]
      simp
    · rw [Set.mem_singleton_iff.mp h]
      simp
  simp [Fin.sum_univ_two, hP_zero 0, hP_zero 1] at hval

end ProbabilityTheory

end MixtureHierarchy

section MixtureMarkovKernel

open MeasureTheory Finset Complex
open scoped ENNReal

namespace ProbabilityTheory

/-- If $w_i \ge 0$, $\sum_{i=0}^{k-1} w_i = 1$, and each $P_i$ is a probability measure on
$\Omega$, then the $k$-fold mixture measure $M_w(P)$ is a probability measure on $\Omega$. -/
theorem isProbabilityMeasure_mixtureMeasure {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {w : Fin k → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (P : Fin k → Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] :
    IsProbabilityMeasure (mixtureMeasure w P) where
  measure_univ := by
    rw [mixtureMeasure_apply]
    simp only [measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw₀ i, hw₁, ENNReal.ofReal_one]

/-- If $\alpha \in [0, 1]$ and $\kappa, \eta$ are Markov kernels from $S$ to $\Omega$, then the
binary mixture kernel $M_\alpha(\kappa, \eta)$ is a Markov kernel. -/
theorem isMarkovKernel_binaryMixtureKernel {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (κ η : Kernel S Ω)
    [IsMarkovKernel κ] [IsMarkovKernel η] :
    IsMarkovKernel (binaryMixtureKernel α κ η) where
  isProbabilityMeasure s :=
    ⟨by
      rw [binaryMixtureKernel_apply, binaryMixtureMeasure_apply, measure_univ, measure_univ,
        mul_one, mul_one, ← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1), add_sub_cancel,
        ENNReal.ofReal_one]⟩

/-- If $w_i \ge 0$, $\sum_{i=0}^{k-1} w_i = 1$, and each $\kappa_i$ is a Markov kernel from $S$ to
$\Omega$, then the $k$-fold mixture kernel $M_w(\kappa)$ is a Markov kernel. -/
theorem isMarkovKernel_mixtureKernel {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {k : ℕ} {w : Fin k → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (κ : Fin k → Kernel S Ω)
    [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (mixtureKernel w κ) where
  isProbabilityMeasure s := isProbabilityMeasure_mixtureMeasure hw₀ hw₁ (fun i ↦ κ i s)

/-- For any standard simplex point $t \in \Delta_{k-1}$ and family of Markov kernels $\kappa_i$,
the mixture kernel $M_t(\kappa)$ is a Markov kernel. -/
instance instIsMarkovKernelMixtureKernelStdSimplex {S Ω : Type*}
    [MeasurableSpace S] [MeasurableSpace Ω] {k : ℕ}
    (t : Convexity.StdSimplex ℝ (Fin k)) (κ : Fin k → Kernel S Ω) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (mixtureKernel (t.weights : Fin k → ℝ) κ) :=
  isMarkovKernel_mixtureKernel t.weights_nonneg t.total_of_fintype κ

/-- Pushforward composition of an initial measure $\mu$ on $S$ through a $k$-fold mixture kernel
$M_w(\kappa)$ equals the $k$-fold mixture of the individual pushforward measures
$\kappa_i \star \mu$. -/
theorem mixtureKernel_comp_measure {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {k : ℕ} (w : Fin k → ℝ) (κ : Fin k → Kernel S Ω) (μ : Measure S) :
    (mixtureKernel w κ) ∘ₘ μ = mixtureMeasure w (fun i ↦ κ i ∘ₘ μ) := by
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
  have h_eq : (fun s : S ↦ mixtureKernel w κ s B) =
      fun s : S ↦ ∑ i : Fin k, ENNReal.ofReal (w i) * κ i s B := by
    ext s
    exact mixtureMeasure_apply w (fun i ↦ κ i s) B
  rw [h_eq, lintegral_finsetSum' univ
    (f := fun i (s : S) ↦ ENNReal.ofReal (w i) * κ i s B)
    (fun i _ ↦ (measurable_const.mul (Kernel.measurable_coe (κ i) hB)).aemeasurable),
    mixtureMeasure_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_const_mul _ (Kernel.measurable_coe (κ i) hB),
    Measure.bind_apply hB (Kernel.aemeasurable _)]

/-- If $t$ belongs to the standard simplex on $\mathrm{Fin}\,k$ and every component pushforward law
$\kappa_i \star \mu$ belongs to $\mathcal{P}$, then the mixture pushforward law
$M_t(\kappa) \star \mu$ belongs to $\mathcal{P}_k$. -/
theorem mixtureKernel_comp_measure_mem_kMixtureLaws {S Ω : Type*}
    [MeasurableSpace S] [MeasurableSpace Ω] {P_set : Set (Measure Ω)} {k : ℕ}
    (t : Convexity.StdSimplex ℝ (Fin k)) {κ : Fin k → Kernel S Ω} {μ : Measure S}
    (hκ : ∀ i, κ i ∘ₘ μ ∈ P_set) :
    (mixtureKernel (t.weights : Fin k → ℝ) κ) ∘ₘ μ ∈ kMixtureLaws P_set k :=
  ⟨t, fun i ↦ κ i ∘ₘ μ, hκ, mixtureKernel_comp_measure (t.weights : Fin k → ℝ) κ μ⟩

/-- Linearity of the characteristic function across a nonnegative finite mixture of finite
measures on a real inner product Borel space. -/
theorem charFun_mixtureMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (P : Fin k → Measure E)
    [∀ i, IsFiniteMeasure (P i)] (t : E) :
    charFun (mixtureMeasure w P) t = ∑ i : Fin k, (w i : ℂ) * charFun (P i) t := by
  rw [charFun_apply, mixtureMeasure_def, integral_finsetSum_measure]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), real_smul, charFun_apply]
  · intro i _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x ↦ ?_)
    · exact (Complex.continuous_exp.comp
        ((continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).measurable.aestronglyMeasurable
    · rw [norm_exp_ofReal_mul_I]

end ProbabilityTheory

end MixtureMarkovKernel
