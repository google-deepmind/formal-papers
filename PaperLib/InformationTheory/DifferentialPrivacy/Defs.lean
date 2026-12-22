module

public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix

/-!
# Foundational Definitions of Differential Privacy and Algorithmic Replicability

Foundational discrete definitions, measure-theoretic bridges, and basic structural properties for
differential privacy, the McSherry–Talwar exponential mechanism, and algorithmic replicability
under shared randomness, bridging `ProbabilityTheory.IsProbDist`, `ProbabilityTheory.finTvDist`,
`TauCeti.RealPlans`, and `TauCeti.IsCoupling`.

## Main declarations

- `ProbabilityTheory.IsProbDist.toMeasure_toPMF_singleton`, `InformationTheory.sampleMeasure`:
  bridges from finite real probability distributions to `PMF.toMeasure` and $n$-sample measures.
- `InformationTheory.IsDiscreteMarkovKernel`, `InformationTheory.IsDiscreteMarkovKernel.toMeasure`,
  `InformationTheory.idKernel`, `InformationTheory.compKernel`, `InformationTheory.prodKernel`:
  discrete Markov kernels and kernel operations.
- `InformationTheory.IsApproxDP`, `InformationTheory.IsPureDP`, `InformationTheory.AdjChain`,
  `InformationTheory.HasSensitivity`, `InformationTheory.expMechanism`: discrete differential
  privacy, $k$-step adjacency chains, query sensitivity, and the exponential mechanism.
- `InformationTheory.IsReplicable`, `InformationTheory.IsDiscreteCoupling`,
  `InformationTheory.maximalCoupling`: discrete algorithmic replicability and couplings.

## References

* Leonhard Grosse, Sara Saeidian, Tobias Oechtering, *Extremal Mechanisms for Pointwise Maximal
  Leakage*, arXiv:2310.07381 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal

namespace ProbabilityTheory

section ProbDistMeasureBridge

variable {Y : Type*}

/-- For a finite probability distribution $P : Y \to \mathbb{R}$, $\sum_{y \in S} P(y) \ge 0$. -/
lemma IsProbDist.sum_finset_nonneg [Fintype Y] {P : Y → ℝ} (hP : IsProbDist P) (S : Finset Y) :
    0 ≤ ∑ y ∈ S, P y := Finset.sum_nonneg fun y _ ↦ hP.nonneg y

/-- For a finite probability distribution $P : Y \to \mathbb{R}$, $\sum_{y \in S} P(y) \le 1$. -/
lemma IsProbDist.sum_finset_le_one [Fintype Y] {P : Y → ℝ} (hP : IsProbDist P) (S : Finset Y) :
    ∑ y ∈ S, P y ≤ 1 := by
  rw [← hP.sum_eq_one]; exact Finset.sum_le_univ_sum_of_nonneg fun y ↦ hP.nonneg y

/-- On a finite measurable space with measurable singletons, the measure of $\{y\}$ under
`hP.toPMF.toMeasure` equals `ENNReal.ofReal (P y)`. -/
@[grind =]
lemma IsProbDist.toMeasure_toPMF_singleton [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {P : Y → ℝ} (hP : IsProbDist P) (y : Y) :
    hP.toPMF.toMeasure {y} = ENNReal.ofReal (P y) := by
  rw [PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y), hP.toPMF_apply]

/-- On a finite measurable space with measurable singletons, the real measure of $\{y\}$ under
`hP.toPMF.toMeasure` equals $P(y)$. -/
@[simp, grind =]
lemma IsProbDist.measureReal_toMeasure_toPMF_singleton [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {P : Y → ℝ} (hP : IsProbDist P) (y : Y) :
    hP.toPMF.toMeasure.real {y} = P y := by
  rw [MeasureTheory.measureReal_def, hP.toMeasure_toPMF_singleton,
    ENNReal.toReal_ofReal (hP.nonneg y)]

/-- On a finite measurable space with measurable singletons, the real measure of $S \subseteq Y$
under `hP.toPMF.toMeasure` equals $\sum_{y \in S} P(y)$. -/
@[simp, grind =]
lemma IsProbDist.measureReal_toMeasure_toPMF_finset [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {P : Y → ℝ} (hP : IsProbDist P) (S : Finset Y) :
    hP.toPMF.toMeasure.real (S : Set Y) = ∑ y ∈ S, P y := by
  rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum fun y _ ↦ hP.toPMF.apply_ne_top y]
  exact Finset.sum_congr rfl fun y _ ↦ hP.toReal_toPMF_apply y

/-- On a finite measurable space with measurable singletons, the real measure of $E \subseteq Y$
under `hP.toPMF.toMeasure` equals $\sum_{y \in Y} \mathbf{1}_E(y) P(y)$. -/
lemma IsProbDist.measureReal_toMeasure_toPMF_eq_sum [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {P : Y → ℝ} (hP : IsProbDist P) (E : Set Y) :
    hP.toPMF.toMeasure.real E = ∑ y : Y, E.indicator P y := by
  classical
  have hE : E = ((Finset.univ.filter (· ∈ E) : Finset Y) : Set Y) := by ext y; simp
  rw [hE, hP.measureReal_toMeasure_toPMF_finset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ E <;> simp [hy]

end ProbDistMeasureBridge

end ProbabilityTheory

namespace InformationTheory

open MeasureTheory ProbabilityTheory

section SingletonSumAndSampleMeasure

variable {X Y : Type*}

/-- For any probability measure $P$ on a finite measurable space $Y$ with measurable singletons,
the real singleton masses sum to $\sum_{y \in Y} P.\mathrm{real}(\{y\}) = 1$. -/
lemma sum_probReal_singleton [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure Y) [IsProbabilityMeasure P] : ∑ y : Y, P.real {y} = 1 := by
  rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- For any $\sigma$-finite measure $P$ on a finite measurable space $Y$ with measurable singletons
and $B \subseteq Y$, $P.\mathrm{real}(B)$ equals $\sum_y \mathbf{1}_B(y) P.\mathrm{real}(\{y\})$. -/
lemma measureReal_eq_sum_singleton [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure Y) [SigmaFinite P] (B : Set Y) :
    P.real B = ∑ y : Y, B.indicator (fun y ↦ P.real {y}) y := by
  classical
  have hB : B = ((Finset.univ.filter (· ∈ B) : Finset Y) : Set Y) := by ext y; simp
  rw [hB, ← MeasureTheory.sum_measureReal_singleton, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ B <;> simp [hy]

/-- For any $\sigma$-finite measure $P$ on a measurable space $Y$ with measurable singletons and
finite set $B \subseteq Y$, $P.\mathrm{real}(B) = \sum_{y \in B} P.\mathrm{real}(\{y\})$. -/
lemma measureReal_finset_eq_sum_singleton [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : Measure Y) [SigmaFinite P] (B : Finset Y) :
    P.real (B : Set Y) = ∑ y ∈ B, P.real {y} :=
  (MeasureTheory.sum_measureReal_singleton (s := B)).symm

/-- On a finite measurable space $Y$ with measurable singletons, the singleton mass function
$y \mapsto \mu.\mathrm{real}(\{y\})$ of a probability measure $\mu$ satisfies `IsProbDist`. -/
lemma isProbDist_measureReal_singleton [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure Y) [IsProbabilityMeasure μ] :
    IsProbDist (fun y : Y ↦ μ.real {y}) :=
  isProbDist_iff.mpr ⟨fun _ ↦ measureReal_nonneg, sum_probReal_singleton μ⟩

/-- Joint distribution $\mu_D^{\otimes n}$ of $n$ independent and identically distributed samples
drawn from a measure $\mu_D$ on $X$, defined as `Measure.pi` on $\mathrm{Fin}\,n \to X$. -/
noncomputable def sampleMeasure [MeasurableSpace X] (μD : Measure X) (n : ℕ) :
    Measure (Fin n → X) := Measure.pi fun _ ↦ μD

/-- Unfolding formula for `InformationTheory.sampleMeasure`. -/
@[grind =]
lemma sampleMeasure_def [MeasurableSpace X] (μD : Measure X) (n : ℕ) :
    sampleMeasure μD n = Measure.pi fun _ ↦ μD := by rfl

/-- If $\mu_D$ is finite on $X$, then `sampleMeasure μD n` is finite on $\mathrm{Fin}\,n \to X$. -/
instance sampleMeasure_isFiniteMeasure [MeasurableSpace X] (μD : Measure X) [IsFiniteMeasure μD]
    (n : ℕ) : IsFiniteMeasure (sampleMeasure μD n) := by rw [sampleMeasure_def]; infer_instance

/-- If $\mu_D$ is $\sigma$-finite on $X$, then `sampleMeasure μD n` is $\sigma$-finite. -/
instance sampleMeasure_sigmaFinite [MeasurableSpace X] (μD : Measure X) [SigmaFinite μD]
    (n : ℕ) : SigmaFinite (sampleMeasure μD n) := by rw [sampleMeasure_def]; infer_instance

/-- If $\mu_D$ is a probability measure, then `sampleMeasure μD n` is a probability measure. -/
instance sampleMeasure_isProbabilityMeasure [MeasurableSpace X] (μD : Measure X)
    [IsProbabilityMeasure μD] (n : ℕ) : IsProbabilityMeasure (sampleMeasure μD n) := by
  rw [sampleMeasure_def]; infer_instance

/-- Evaluation of `sampleMeasure μD n` on $\{S\}$ as the product of coordinate singleton masses. -/
@[simp, grind =]
lemma sampleMeasure_singleton [MeasurableSpace X] (μD : Measure X) [SigmaFinite μD] {n : ℕ}
    (S : Fin n → X) : sampleMeasure μD n {S} = ∏ i : Fin n, μD {S i} :=
  Measure.pi_singleton (fun _ ↦ μD) S

/-- Real evaluation of `sampleMeasure μD n` on $\{S\}$ as the product of real singleton masses. -/
@[simp, grind =]
lemma sampleMeasure_real_singleton [MeasurableSpace X] (μD : Measure X) [SigmaFinite μD] {n : ℕ}
    (S : Fin n → X) : (sampleMeasure μD n).real {S} = ∏ i : Fin n, μD.real {S i} := by
  simp [MeasureTheory.measureReal_def, sampleMeasure_singleton, ENNReal.toReal_prod]

end SingletonSumAndSampleMeasure

section DiscreteMarkovKernels

variable {D Y Z : Type*}

/-- A discrete Markov kernel (randomized mechanism) $M : D \to Y \to \mathbb{R}$ into a finite
space $Y$ assigns a finite probability distribution $M(x)$ on $Y$ to each input $x \in D$. -/
@[expose] def IsDiscreteMarkovKernel [Fintype Y] (M : D → Y → ℝ) : Prop :=
  ∀ x : D, IsProbDist (M x)

/-- Unfolding formula for `InformationTheory.IsDiscreteMarkovKernel`. -/
lemma isDiscreteMarkovKernel_def [Fintype Y] (M : D → Y → ℝ) :
    IsDiscreteMarkovKernel M = ∀ x : D, IsProbDist (M x) := by rfl

/-- Characterization of `InformationTheory.IsDiscreteMarkovKernel` via `IsProbDist`. -/
@[simp, grind =]
lemma isDiscreteMarkovKernel_iff [Fintype Y] {M : D → Y → ℝ} :
    IsDiscreteMarkovKernel M ↔ ∀ x : D, IsProbDist (M x) := Iff.rfl

/-- Characterization of `IsDiscreteMarkovKernel` by nonnegativity and row normalization. -/
lemma isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one [Fintype Y] {M : D → Y → ℝ} :
    IsDiscreteMarkovKernel M ↔ (∀ x y, 0 ≤ M x y) ∧ ∀ x, ∑ y : Y, M x y = 1 := by
  simp only [isDiscreteMarkovKernel_iff, isProbDist_iff, forall_and]

/-- Transition probabilities of a discrete Markov kernel are nonnegative. -/
lemma IsDiscreteMarkovKernel.nonneg [Fintype Y] {M : D → Y → ℝ} (hM : IsDiscreteMarkovKernel M)
    (x : D) (y : Y) : 0 ≤ M x y := (hM x).nonneg y

/-- Every row of a discrete Markov kernel sums to $1$. -/
lemma IsDiscreteMarkovKernel.sum_eq_one [Fintype Y] {M : D → Y → ℝ} (hM : IsDiscreteMarkovKernel M)
    (x : D) : ∑ y : Y, M x y = 1 := (hM x).sum_eq_one

/-- Every transition probability of a discrete Markov kernel is at most $1$. -/
lemma IsDiscreteMarkovKernel.le_one [Fintype Y] {M : D → Y → ℝ} (hM : IsDiscreteMarkovKernel M)
    (x : D) (y : Y) : M x y ≤ 1 := (hM x).le_one y

/-- Event probabilities under a discrete Markov kernel are nonnegative. -/
lemma IsDiscreteMarkovKernel.sum_finset_nonneg [Fintype Y] {M : D → Y → ℝ}
    (hM : IsDiscreteMarkovKernel M) (x : D) (S : Finset Y) : 0 ≤ ∑ y ∈ S, M x y :=
  (hM x).sum_finset_nonneg S

/-- Event probabilities under a discrete Markov kernel are at most $1$. -/
lemma IsDiscreteMarkovKernel.sum_finset_le_one [Fintype Y] {M : D → Y → ℝ}
    (hM : IsDiscreteMarkovKernel M) (x : D) (S : Finset Y) : ∑ y ∈ S, M x y ≤ 1 :=
  (hM x).sum_finset_le_one S

/-- On a nonempty domain $D$ and finite $Y$, the zero kernel is not a discrete Markov kernel. -/
lemma not_isDiscreteMarkovKernel_zero [Nonempty D] [Fintype Y] :
    ¬ IsDiscreteMarkovKernel (fun (_ : D) (_ : Y) ↦ (0 : ℝ)) := by
  obtain ⟨x₀⟩ := ‹Nonempty D›; exact fun h ↦ not_isProbDist_zero (h x₀)

/-- Positive witness on nontrivial carriers: any nontrivial $D$ and finite nontrivial $Y$ admit an
input-dependent discrete Markov kernel. -/
lemma exists_isDiscreteMarkovKernel (D Y : Type*) [Nontrivial D] [Fintype Y] [Nontrivial Y] :
    ∃ M : D → Y → ℝ, (∃ x₀ x₁ : D, M x₀ ≠ M x₁) ∧ IsDiscreteMarkovKernel M := by
  classical
  obtain ⟨x₀, x₁, hx⟩ := exists_pair_ne D
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  let M : D → Y → ℝ := fun x ↦ if x = x₀ then Pi.single y₀ 1 else Pi.single y₁ 1
  have hne : M x₀ ≠ M x₁ := fun heq ↦ by have h0 := congr_fun heq y₀; simp [M, hx.symm, hy] at h0
  refine ⟨M, ⟨x₀, x₁, hne⟩, fun x ↦ ?_⟩
  dsimp [M]; split_ifs
  · exact isProbDist_pi_single y₀
  · exact isProbDist_pi_single y₁

/-- Negative witness on nontrivial carriers: $D$ and finite $Y$ admit a non-Markov kernel. -/
lemma exists_not_isDiscreteMarkovKernel :
    ∃ (D Y : Type) (_ : Nontrivial D) (_ : Fintype Y) (_ : Nontrivial Y) (M : D → Y → ℝ),
      ¬ IsDiscreteMarkovKernel M :=
  ⟨Bool, Bool, inferInstance, inferInstance, inferInstance, fun _ _ ↦ 0,
    not_isDiscreteMarkovKernel_zero⟩

/-- Probability-measure-valued kernel $x \mapsto \mu_{M(x)}$ induced by a discrete Markov kernel
$M : D \to Y \to \mathbb{R}$ via `PMF.toMeasure`. -/
noncomputable def IsDiscreteMarkovKernel.toMeasure [Fintype Y] [MeasurableSpace Y]
    {M : D → Y → ℝ} (hM : IsDiscreteMarkovKernel M) (x : D) : Measure Y := (hM x).toPMF.toMeasure

/-- Unfolding formula for `InformationTheory.IsDiscreteMarkovKernel.toMeasure`. -/
lemma IsDiscreteMarkovKernel.toMeasure_def [Fintype Y] [MeasurableSpace Y]
    {M : D → Y → ℝ} (hM : IsDiscreteMarkovKernel M) :
    hM.toMeasure = fun x ↦ (hM x).toPMF.toMeasure := by rfl

/-- Pointwise evaluation of `InformationTheory.IsDiscreteMarkovKernel.toMeasure`. -/
@[simp, grind =]
lemma IsDiscreteMarkovKernel.toMeasure_apply [Fintype Y] [MeasurableSpace Y]
    {M : D → Y → ℝ} (hM : IsDiscreteMarkovKernel M) (x : D) :
    hM.toMeasure x = (hM x).toPMF.toMeasure := by rfl

/-- Every output measure `hM.toMeasure x` of a discrete Markov kernel is a probability measure. -/
instance IsDiscreteMarkovKernel.toMeasure_isProbabilityMeasure [Fintype Y] [MeasurableSpace Y]
    {M : D → Y → ℝ} (hM : IsDiscreteMarkovKernel M) (x : D) :
    IsProbabilityMeasure (hM.toMeasure x) := by rw [hM.toMeasure_apply]; infer_instance

/-- Real singleton measure of `hM.toMeasure x` at $\{y\}$ equals $M(x, y)$. -/
@[grind =]
lemma IsDiscreteMarkovKernel.measureReal_toMeasure_singleton [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {M : D → Y → ℝ} (hM : IsDiscreteMarkovKernel M) (x : D) (y : Y) :
    (hM.toMeasure x).real {y} = M x y := (hM x).measureReal_toMeasure_toPMF_singleton y

/-- Real finite-event measure of `hM.toMeasure x` on $S$ equals $\sum_{y \in S} M(x, y)$. -/
@[grind =]
lemma IsDiscreteMarkovKernel.measureReal_toMeasure_finset [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {M : D → Y → ℝ} (hM : IsDiscreteMarkovKernel M) (x : D)
    (S : Finset Y) : (hM.toMeasure x).real (S : Set Y) = ∑ y ∈ S, M x y :=
  (hM x).measureReal_toMeasure_toPMF_finset S

/-- Real measure of $E \subseteq Y$ under `hM.toMeasure x` is $\sum_y \mathbf{1}_E(y) M(x, y)$. -/
lemma IsDiscreteMarkovKernel.measureReal_toMeasure_eq_sum [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {M : D → Y → ℝ} (hM : IsDiscreteMarkovKernel M) (x : D)
    (E : Set Y) : (hM.toMeasure x).real E = ∑ y : Y, E.indicator (M x) y :=
  (hM x).measureReal_toMeasure_toPMF_eq_sum E

/-- Deterministic identity Markov kernel $\mathrm{id}_Y(y, y') = \mathbf{1}_{\{y\}}(y')$ on $Y$. -/
noncomputable def idKernel (y y' : Y) : ℝ := ({y} : Set Y).indicator 1 y'

/-- Unfolding formula for `InformationTheory.idKernel`. -/
lemma idKernel_def : idKernel (Y := Y) = fun y y' ↦ ({y} : Set Y).indicator 1 y' := by rfl

/-- Pointwise evaluation of `InformationTheory.idKernel`. -/
@[grind =]
lemma idKernel_apply (y y' : Y) : idKernel y y' = ({y} : Set Y).indicator 1 y' := by rfl

/-- Diagonal evaluation `idKernel y y = 1`. -/
@[simp, grind =]
lemma idKernel_self (y : Y) : idKernel y y = 1 := by simp [idKernel_apply]

/-- Off-diagonal evaluation `idKernel y y' = 0` for $y \ne y'$. -/
lemma idKernel_of_ne {y y' : Y} (h : y ≠ y') : idKernel y y' = 0 :=
  Set.indicator_of_notMem (by simpa [eq_comm] using h) 1

/-- Conditional expression for `InformationTheory.idKernel` when $Y$ has decidable equality. -/
lemma idKernel_eq_ite [DecidableEq Y] (y y' : Y) : idKernel y y' = if y = y' then 1 else 0 := by
  by_cases h : y = y'
  · subst h; simp
  · simp [idKernel_of_ne h, h]

/-- Sequential (post-processing) kernel composition
$(K \circ M)(x, z) = \sum_{y \in Y} M(x, y) K(y, z)$ over a finite intermediate space $Y$. -/
def compKernel [Fintype Y] (M : D → Y → ℝ) (K : Y → Z → ℝ) (x : D) (z : Z) : ℝ :=
  ∑ y : Y, M x y * K y z

/-- Unfolding formula for `InformationTheory.compKernel`. -/
lemma compKernel_def [Fintype Y] (M : D → Y → ℝ) (K : Y → Z → ℝ) :
    compKernel M K = fun x z ↦ ∑ y : Y, M x y * K y z := by rfl

/-- Pointwise evaluation of `InformationTheory.compKernel`. -/
@[simp, grind =]
lemma compKernel_apply [Fintype Y] (M : D → Y → ℝ) (K : Y → Z → ℝ) (x : D) (z : Z) :
    compKernel M K x z = ∑ y : Y, M x y * K y z := by rfl

/-- Independent product kernel $(M_1 \otimes M_2)(x, (y, z)) = M_1(x, y) M_2(x, z)$. -/
def prodKernel (M₁ : D → Y → ℝ) (M₂ : D → Z → ℝ) (x : D) (p : Y × Z) : ℝ :=
  M₁ x p.1 * M₂ x p.2

/-- Unfolding formula for `InformationTheory.prodKernel`. -/
lemma prodKernel_def (M₁ : D → Y → ℝ) (M₂ : D → Z → ℝ) :
    prodKernel M₁ M₂ = fun x p ↦ M₁ x p.1 * M₂ x p.2 := by rfl

/-- Pointwise evaluation of `InformationTheory.prodKernel`. -/
@[simp, grind =]
lemma prodKernel_apply (M₁ : D → Y → ℝ) (M₂ : D → Z → ℝ) (x : D) (p : Y × Z) :
    prodKernel M₁ M₂ x p = M₁ x p.1 * M₂ x p.2 := by rfl

end DiscreteMarkovKernels

section DiscreteDifferentialPrivacy

variable {D Y : Type*}

/-- A mechanism $M : D \to Y \to \mathbb{R}$ is $(\varepsilon, \delta)$-differentially private with
respect to $\mathrm{Adj}$ on $D$ if for every adjacent pair $x, x' \in D$ and finite event
$S \subseteq Y$, $\sum_{y \in S} M(x, y) \le e^\varepsilon (\sum_{y \in S} M(x', y)) + \delta$. -/
def IsApproxDP (Adj : D → D → Prop) (M : D → Y → ℝ) (ε δ : ℝ) : Prop :=
  ∀ ⦃x x' : D⦄, Adj x x' → ∀ S : Finset Y,
    ∑ y ∈ S, M x y ≤ Real.exp ε * (∑ y ∈ S, M x' y) + δ

/-- Unfolding formula for `InformationTheory.IsApproxDP`. -/
lemma isApproxDP_def (Adj : D → D → Prop) (M : D → Y → ℝ) (ε δ : ℝ) : IsApproxDP Adj M ε δ =
      (∀ ⦃x x' : D⦄, Adj x x' → ∀ S : Finset Y,
        ∑ y ∈ S, M x y ≤ Real.exp ε * (∑ y ∈ S, M x' y) + δ) := by rfl

/-- Characterization of `InformationTheory.IsApproxDP`. -/
@[simp, grind =]
lemma isApproxDP_iff {Adj : D → D → Prop} {M : D → Y → ℝ} {ε δ : ℝ} : IsApproxDP Adj M ε δ ↔
      ∀ ⦃x x' : D⦄, Adj x x' → ∀ S : Finset Y,
        ∑ y ∈ S, M x y ≤ Real.exp ε * (∑ y ∈ S, M x' y) + δ := Iff.rfl

/-- A mechanism $M : D \to Y \to \mathbb{R}$ is $\varepsilon$-pure differentially private if it is
$(\varepsilon, 0)$-differentially private with respect to $\mathrm{Adj}$. -/
def IsPureDP (Adj : D → D → Prop) (M : D → Y → ℝ) (ε : ℝ) : Prop := IsApproxDP Adj M ε 0

/-- Unfolding formula for `InformationTheory.IsPureDP`. -/
lemma isPureDP_def (Adj : D → D → Prop) (M : D → Y → ℝ) (ε : ℝ) :
    IsPureDP Adj M ε = IsApproxDP Adj M ε 0 := by rfl

/-- Characterization of `InformationTheory.IsPureDP` as `IsApproxDP Adj M ε 0`. -/
@[simp, grind =]
lemma isPureDP_iff {Adj : D → D → Prop} {M : D → Y → ℝ} {ε : ℝ} :
    IsPureDP Adj M ε ↔ IsApproxDP Adj M ε 0 := Iff.rfl

/-- Positive witness on nontrivial carriers: a discrete Markov kernel satisfying `IsPureDP` under
inequality adjacency at $\varepsilon = 0$. -/
lemma exists_isPureDP :
    ∃ (D Y : Type) (_ : Nontrivial D) (_ : Fintype Y) (_ : Nontrivial Y) (M : D → Y → ℝ),
      IsDiscreteMarkovKernel M ∧ IsPureDP (· ≠ ·) M 0 :=
  ⟨Bool, Bool, inferInstance, inferInstance, inferInstance, fun _ ↦ Pi.single true 1,
    fun _ ↦ isProbDist_pi_single true, fun _ _ _ _ ↦ by simp⟩

/-- Negative witness on nontrivial carriers: a discrete Markov kernel that is not
$(0, 1 / 2)$-differentially private under inequality adjacency. -/
lemma exists_not_isApproxDP (D Y : Type*) [Nontrivial D] [Fintype Y] [Nontrivial Y] :
    ∃ M : D → Y → ℝ, IsDiscreteMarkovKernel M ∧ ¬ IsApproxDP (· ≠ ·) M 0 (1 / 2) := by
  classical
  obtain ⟨x₀, x₁, hx⟩ := exists_pair_ne D
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  let M : D → Y → ℝ := fun x ↦ if x = x₀ then Pi.single y₀ 1 else Pi.single y₁ 1
  have hM : IsDiscreteMarkovKernel M := fun x ↦ by
    dsimp [M]; split_ifs
    · exact isProbDist_pi_single y₀
    · exact isProbDist_pi_single y₁
  refine ⟨M, hM, fun hDP ↦ ?_⟩
  have h := hDP hx ({y₀} : Finset Y)
  simp only [M, ↓reduceIte, hx.symm, Finset.sum_singleton, Pi.single_eq_same,
    Pi.single_eq_of_ne hy, Real.exp_zero, mul_zero, zero_add] at h
  linarith

/-- Positive witness on nontrivial carriers: a discrete Markov kernel satisfying `IsApproxDP` at
$(\varepsilon, \delta) = (0, 0)$. -/
lemma exists_isApproxDP :
    ∃ (D Y : Type) (_ : Nontrivial D) (_ : Fintype Y) (_ : Nontrivial Y) (M : D → Y → ℝ),
      IsDiscreteMarkovKernel M ∧ IsApproxDP (· ≠ ·) M 0 0 := exists_isPureDP

/-- Negative witness on nontrivial carriers: a discrete Markov kernel that is not $0$-pure
differentially private under inequality adjacency. -/
lemma exists_not_isPureDP (D Y : Type*) [Nontrivial D] [Fintype Y] [Nontrivial Y] :
    ∃ M : D → Y → ℝ, IsDiscreteMarkovKernel M ∧ ¬ IsPureDP (· ≠ ·) M 0 := by
  obtain ⟨M, hM, hnot⟩ := exists_not_isApproxDP D Y
  exact ⟨M, hM, fun hPure ↦ hnot fun _ _ hadj S ↦ by linarith [hPure hadj S]⟩

/-- Inductive $k$-step adjacency chain relation $x_0 \sim x_1 \sim \dots \sim x_k$ on $D$. -/
inductive AdjChain (Adj : D → D → Prop) : ℕ → D → D → Prop
  /-- Zero-step chain connecting any dataset to itself. -/
  | zero (x : D) : AdjChain Adj 0 x x
  /-- Extending a $k$-step chain from $x_0$ to $x_k$ by $\mathrm{Adj}(x_k, x')$. -/
  | succ {k : ℕ} {x₀ xₖ x' : D} :
      AdjChain Adj k x₀ xₖ → Adj xₖ x' → AdjChain Adj (k + 1) x₀ x'

/-- Characterization of $0$-step adjacency chains as equality. -/
@[simp, grind =]
lemma adjChain_zero_iff {Adj : D → D → Prop} {x y : D} :
    AdjChain Adj 0 x y ↔ x = y := ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ AdjChain.zero x⟩

/-- A single adjacency step $\mathrm{Adj}(x, x')$ forms a $1$-step adjacency chain. -/
lemma AdjChain.one {Adj : D → D → Prop} {x x' : D} (h : Adj x x') : AdjChain Adj 1 x x' :=
  AdjChain.succ (AdjChain.zero x) h

/-- Characterization of $1$-step adjacency chains as single adjacency steps. -/
@[simp, grind =]
lemma adjChain_one_iff {Adj : D → D → Prop} {x y : D} : AdjChain Adj 1 x y ↔ Adj x y := by
  refine ⟨fun h ↦ ?_, AdjChain.one⟩; cases h with | succ h0 hadj => cases h0; exact hadj

/-- Concatenating a $k_1$-step chain and a $k_2$-step chain yields a $(k_1 + k_2)$-step chain. -/
lemma AdjChain.trans {Adj : D → D → Prop} :
    ∀ {k₁ k₂ : ℕ} {x y z : D}, AdjChain Adj k₁ x y → AdjChain Adj k₂ y z →
      AdjChain Adj (k₁ + k₂) x z
  | _, 0, _, _, _, h₁, AdjChain.zero _ => h₁
  | _, _ + 1, _, _, _, h₁, AdjChain.succ h₂ hadj => AdjChain.succ (h₁.trans h₂) hadj

/-- Symmetry of $k$-step adjacency chains when $\mathrm{Adj}$ is symmetric. -/
lemma AdjChain.symm {Adj : D → D → Prop} (hSymm : ∀ ⦃u v : D⦄, Adj u v → Adj v u) :
    ∀ {k : ℕ} {x y : D}, AdjChain Adj k x y → AdjChain Adj k y x
  | 0, x, _, AdjChain.zero _ => AdjChain.zero x
  | _ + 1, _, _, AdjChain.succ hxy hyz => by
      simpa [Nat.add_comm] using (AdjChain.one (hSymm hyz)).trans (hxy.symm hSymm)

/-- Any sequence $x : \mathbb{N} \to D$ with $\mathrm{Adj}(x_i, x_{i + 1})$ for all $i < k$ forms a
$k$-step adjacency chain from $x_0$ to $x_k$. -/
lemma adjChain_of_chain {Adj : D → D → Prop} {x : ℕ → D} :
    ∀ {k : ℕ}, (∀ i < k, Adj (x i) (x (i + 1))) → AdjChain Adj k (x 0) (x k)
  | 0, _ => AdjChain.zero (x 0)
  | k + 1, hchain =>
      AdjChain.succ (adjChain_of_chain fun i hi ↦ hchain i (Nat.lt_succ_of_lt hi))
        (hchain k (Nat.lt_succ_self k))

/-- Distinct elements are never connected by a $0$-step adjacency chain. -/
lemma not_adjChain_zero_of_ne {Adj : D → D → Prop} {x y : D} (h : x ≠ y) :
    ¬ AdjChain Adj 0 x y := mt adjChain_zero_iff.mp h

/-- Positive witness on a nontrivial carrier: distinct elements connected by a $1$-step chain. -/
lemma exists_adjChain_one (D : Type*) [Nontrivial D] :
    ∃ x y : D, x ≠ y ∧ AdjChain (· ≠ ·) 1 x y := by
  obtain ⟨x, y, hne⟩ := exists_pair_ne D; exact ⟨x, y, hne, AdjChain.one hne⟩

/-- Negative witness on a nontrivial carrier: elements not connected by a $0$-step chain. -/
lemma exists_not_adjChain_zero (D : Type*) [Nontrivial D] (Adj : D → D → Prop) :
    ∃ x y : D, ¬ AdjChain Adj 0 x y := by
  obtain ⟨x, y, hne⟩ := exists_pair_ne D; exact ⟨x, y, not_adjChain_zero_of_ne hne⟩

end DiscreteDifferentialPrivacy

section ExponentialMechanism

variable {D Y : Type*}

/-- A quality score function $q : D \to Y \to \mathbb{R}$ has sensitivity $\Delta$ with respect to
$\mathrm{Adj}$ if $|q(x, y) - q(x', y)| \le \Delta$ for all adjacent $x, x' \in D$ and $y \in Y$. -/
def HasSensitivity (Adj : D → D → Prop) (q : D → Y → ℝ) (Δ : ℝ) : Prop :=
  ∀ ⦃x x' : D⦄, Adj x x' → ∀ y : Y, |q x y - q x' y| ≤ Δ

/-- Unfolding formula for `InformationTheory.HasSensitivity`. -/
lemma hasSensitivity_def (Adj : D → D → Prop) (q : D → Y → ℝ) (Δ : ℝ) :
    HasSensitivity Adj q Δ = (∀ ⦃x x' : D⦄, Adj x x' → ∀ y : Y, |q x y - q x' y| ≤ Δ) := by rfl

/-- Characterization of `InformationTheory.HasSensitivity`. -/
@[simp, grind =]
lemma hasSensitivity_iff {Adj : D → D → Prop} {q : D → Y → ℝ} {Δ : ℝ} :
    HasSensitivity Adj q Δ ↔ ∀ ⦃x x' : D⦄, Adj x x' → ∀ y : Y, |q x y - q x' y| ≤ Δ := Iff.rfl

/-- An input-independent score $q(x, y) = c(y)$ has sensitivity $\Delta$ for $\Delta \ge 0$. -/
lemma hasSensitivity_const (Adj : D → D → Prop) (c : Y → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    HasSensitivity Adj (fun _ y ↦ c y) Δ := fun _ _ _ _ ↦ by simpa using hΔ

/-- On `Bool`, the indicator score $q(x, y) = \mathbf{1}_{x = y}$ has sensitivity $1$ under
inequality adjacency. -/
lemma hasSensitivity_indicator_one : HasSensitivity (fun x x' : Bool ↦ x ≠ x')
    (fun x y : Bool ↦ if x = y then 1 else 0) 1 := by
  rw [hasSensitivity_iff]; intro x x' hx y
  cases x <;> cases x' <;> first | cases hx rfl | (cases y <;> norm_num)

/-- On `Bool`, the indicator score $q(x, y) = \mathbf{1}_{x = y}$ does not have sensitivity $1 / 2$
under inequality adjacency. -/
lemma not_hasSensitivity_indicator_half : ¬ HasSensitivity (fun x x' : Bool ↦ x ≠ x')
        (fun x y : Bool ↦ if x = y then 1 else 0) (1 / 2) := by
  intro hS; have h := hS (x := true) (x' := false) (by decide) true; norm_num at h

/-- Positive witness on nontrivial carriers: an input- and candidate-dependent score with
sensitivity $1$. -/
lemma exists_hasSensitivity (D Y : Type*) [Nontrivial D] [Nontrivial Y] :
    ∃ q : D → Y → ℝ, (∃ x y₀ y₁, q x y₀ ≠ q x y₁) ∧ HasSensitivity (· ≠ ·) q 1 := by
  classical
  obtain ⟨x₀, _, _⟩ := exists_pair_ne D
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  let q : D → Y → ℝ := fun x y ↦ if x = x₀ ∧ y = y₀ then 1 else 0
  refine ⟨q, ⟨x₀, y₀, y₁, by simp [q, hy.symm]⟩, fun x x' _ y ↦ ?_⟩
  dsimp [q]; split_ifs <;> norm_num

/-- Negative witness on nontrivial carriers: a score without sensitivity $1 / 2$. -/
lemma exists_not_hasSensitivity (D Y : Type*) [Nontrivial D] [Nontrivial Y] :
    ∃ q : D → Y → ℝ, ¬ HasSensitivity (· ≠ ·) q (1 / 2) := by
  classical
  obtain ⟨x₀, x₁, hx⟩ := exists_pair_ne D
  obtain ⟨y₀, _, _⟩ := exists_pair_ne Y
  refine ⟨fun x _ ↦ if x = x₀ then 1 else 0, fun hS ↦ ?_⟩
  have h := hS hx y₀; simp only [↓reduceIte, hx.symm, sub_zero, abs_one] at h; linarith

/-- Partition function $Z(x) = \sum_{y' \in Y} \exp(\varepsilon q(x, y') / (2 \Delta))$ of the
McSherry–Talwar exponential mechanism on a finite candidate space $Y$. -/
noncomputable def expMechanismZ [Fintype Y] (q : D → Y → ℝ) (Δ ε : ℝ) (x : D) : ℝ :=
  ∑ y' : Y, Real.exp (ε * q x y' / (2 * Δ))

/-- Unfolding formula for `InformationTheory.expMechanismZ`. -/
lemma expMechanismZ_def [Fintype Y] (q : D → Y → ℝ) (Δ ε : ℝ) :
    expMechanismZ q Δ ε = fun x ↦ ∑ y' : Y, Real.exp (ε * q x y' / (2 * Δ)) := by rfl

/-- Pointwise evaluation of `InformationTheory.expMechanismZ`. -/
@[simp, grind =]
lemma expMechanismZ_apply [Fintype Y] (q : D → Y → ℝ) (Δ ε : ℝ) (x : D) :
    expMechanismZ q Δ ε x = ∑ y' : Y, Real.exp (ε * q x y' / (2 * Δ)) := by rfl

/-- The McSherry–Talwar exponential mechanism
$M_E(x, y) = \exp(\varepsilon q(x, y) / (2 \Delta)) / Z(x)$ on a finite candidate space $Y$. -/
noncomputable def expMechanism [Fintype Y] (q : D → Y → ℝ) (Δ ε : ℝ) (x : D) (y : Y) : ℝ :=
  Real.exp (ε * q x y / (2 * Δ)) / expMechanismZ q Δ ε x

/-- Unfolding formula for `InformationTheory.expMechanism`. -/
lemma expMechanism_def [Fintype Y] (q : D → Y → ℝ) (Δ ε : ℝ) :
    expMechanism q Δ ε = fun x y ↦ Real.exp (ε * q x y / (2 * Δ)) / expMechanismZ q Δ ε x := by rfl

/-- Pointwise evaluation of `InformationTheory.expMechanism`. -/
@[simp, grind =]
lemma expMechanism_apply [Fintype Y] (q : D → Y → ℝ) (Δ ε : ℝ) (x : D) (y : Y) :
    expMechanism q Δ ε x y = Real.exp (ε * q x y / (2 * Δ)) / expMechanismZ q Δ ε x := by rfl

/-- Optimal quality score $\mathrm{OPT}(x) = \max_{y \in Y} q(x, y)$ on a nonempty finite $Y$. -/
noncomputable def optScore [Fintype Y] [Nonempty Y] (q : D → Y → ℝ) (x : D) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (q x)

/-- Unfolding formula for `InformationTheory.optScore`. -/
lemma optScore_def [Fintype Y] [Nonempty Y] (q : D → Y → ℝ) :
    optScore q = fun x ↦ Finset.univ.sup' Finset.univ_nonempty (q x) := by rfl

/-- Pointwise evaluation of `InformationTheory.optScore`. -/
@[simp, grind =]
lemma optScore_apply [Fintype Y] [Nonempty Y] (q : D → Y → ℝ) (x : D) :
    optScore q x = Finset.univ.sup' Finset.univ_nonempty (q x) := by rfl

/-- Suboptimal candidate set
$B_t(x) = \{y \in Y \mid q(x, y) \le \mathrm{OPT}(x) - (2 \Delta / \varepsilon)(\ln |Y| + t)\}$. -/
noncomputable def suboptimalSet [Fintype Y] [Nonempty Y] (q : D → Y → ℝ) (Δ ε : ℝ) (x : D)
    (t : ℝ) : Finset Y :=
  Finset.univ.filter fun y ↦
    q x y ≤ optScore q x - (2 * Δ / ε) * (Real.log (Fintype.card Y) + t)

/-- Unfolding formula for `InformationTheory.suboptimalSet`. -/
lemma suboptimalSet_def [Fintype Y] [Nonempty Y] (q : D → Y → ℝ) (Δ ε : ℝ) (x : D) (t : ℝ) :
    suboptimalSet q Δ ε x t =
      Finset.univ.filter fun y ↦
        q x y ≤ optScore q x - (2 * Δ / ε) * (Real.log (Fintype.card Y) + t) := by rfl

/-- Membership characterization for `InformationTheory.suboptimalSet`. -/
@[simp, grind =]
lemma mem_suboptimalSet_iff [Fintype Y] [Nonempty Y] {q : D → Y → ℝ} {Δ ε : ℝ} {x : D} {t : ℝ}
    {y : Y} :
    y ∈ suboptimalSet q Δ ε x t ↔
      q x y ≤ optScore q x - (2 * Δ / ε) * (Real.log (Fintype.card Y) + t) := by
  simp only [suboptimalSet, Finset.mem_filter, Finset.mem_univ, true_and]

end ExponentialMechanism

section ReplicabilityAndCouplings

variable {Ω D Y : Type*}

/-- Pairwise disagreement probability
$\sum_{\omega \in \Omega} \mathbf{1}_{A(\omega, S_1) \ne A(\omega, S_2)}(\omega) \mu(\omega)$ of a
shared-randomness algorithm $A : \Omega \to D \to Y$ on datasets $S_1, S_2 \in D$. -/
noncomputable def seedDisagreementProb [Fintype Ω] (μ : Ω → ℝ) (A : Ω → D → Y) (S₁ S₂ : D) : ℝ :=
  ∑ ω : Ω, {ω : Ω | A ω S₁ ≠ A ω S₂}.indicator μ ω

/-- Unfolding formula for `InformationTheory.seedDisagreementProb`. -/
lemma seedDisagreementProb_def [Fintype Ω] (μ : Ω → ℝ) (A : Ω → D → Y) : seedDisagreementProb μ A =
      fun S₁ S₂ ↦ ∑ ω : Ω, {ω : Ω | A ω S₁ ≠ A ω S₂}.indicator μ ω := by rfl

/-- Pointwise evaluation of `InformationTheory.seedDisagreementProb`. -/
@[grind =]
lemma seedDisagreementProb_apply [Fintype Ω] (μ : Ω → ℝ) (A : Ω → D → Y) (S₁ S₂ : D) :
    seedDisagreementProb μ A S₁ S₂ =
      ∑ ω : Ω, {ω : Ω | A ω S₁ ≠ A ω S₂}.indicator μ ω := by rfl

/-- Filtered-sum expression for `InformationTheory.seedDisagreementProb` under `[DecidableEq Y]`. -/
lemma seedDisagreementProb_eq_sum_filter [Fintype Ω] [DecidableEq Y] (μ : Ω → ℝ) (A : Ω → D → Y)
    (S₁ S₂ : D) :
    seedDisagreementProb μ A S₁ S₂ =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ A ω S₁ ≠ A ω S₂), μ ω := by
  rw [seedDisagreementProb_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : A ω S₁ ≠ A ω S₂ <;> simp [h]

/-- Pairwise seed disagreement probability of any dataset $S$ with itself is $0$. -/
@[simp, grind =]
lemma seedDisagreementProb_self [Fintype Ω] (μ : Ω → ℝ) (A : Ω → D → Y) (S : D) :
    seedDisagreementProb μ A S S = 0 := by simp [seedDisagreementProb_apply]

/-- Symmetry of `InformationTheory.seedDisagreementProb` in $(S_1, S_2)$. -/
lemma seedDisagreementProb_comm [Fintype Ω] (μ : Ω → ℝ) (A : Ω → D → Y) (S₁ S₂ : D) :
    seedDisagreementProb μ A S₁ S₂ = seedDisagreementProb μ A S₂ S₁ := by
  simp_rw [seedDisagreementProb_apply, ne_comm]

/-- Total disagreement probability of $A : \Omega \to D \to Y$ across two independent dataset draws
from $P : D \to \mathbb{R}$ and shared seed $\mu : \Omega \to \mathbb{R}$. -/
noncomputable def disagreeProb [Fintype Ω] [Fintype D] (μ : Ω → ℝ) (P : D → ℝ)
    (A : Ω → D → Y) : ℝ :=
  ∑ S₁ : D, ∑ S₂ : D, P S₁ * P S₂ * seedDisagreementProb μ A S₁ S₂

/-- Unfolding formula for `InformationTheory.disagreeProb`. -/
lemma disagreeProb_def [Fintype Ω] [Fintype D] (μ : Ω → ℝ) (P : D → ℝ) : disagreeProb μ P =
      fun (A : Ω → D → Y) ↦ ∑ S₁ : D, ∑ S₂ : D, P S₁ * P S₂ * seedDisagreementProb μ A S₁ S₂ := by
  rfl

/-- Evaluation formula for `InformationTheory.disagreeProb`. -/
@[grind =]
lemma disagreeProb_apply [Fintype Ω] [Fintype D] (μ : Ω → ℝ) (P : D → ℝ) (A : Ω → D → Y) :
    disagreeProb μ P A = ∑ S₁ : D, ∑ S₂ : D, P S₁ * P S₂ * seedDisagreementProb μ A S₁ S₂ := by rfl

/-- Pairwise coincidence probability
$\sum_{\omega \in \Omega} \mathbf{1}_{A(\omega, S_1) = A(\omega, S_2)}(\omega) \mu(\omega)$ of a
shared-randomness algorithm $A : \Omega \to D \to Y$ on datasets $S_1, S_2 \in D$. -/
noncomputable def seedSameOutputProb [Fintype Ω] (μ : Ω → ℝ) (A : Ω → D → Y) (S₁ S₂ : D) : ℝ :=
  ∑ ω : Ω, {ω : Ω | A ω S₁ = A ω S₂}.indicator μ ω

/-- Unfolding formula for `InformationTheory.seedSameOutputProb`. -/
lemma seedSameOutputProb_def [Fintype Ω] (μ : Ω → ℝ) (A : Ω → D → Y) : seedSameOutputProb μ A =
      fun S₁ S₂ ↦ ∑ ω : Ω, {ω : Ω | A ω S₁ = A ω S₂}.indicator μ ω := by rfl

/-- Pointwise evaluation of `InformationTheory.seedSameOutputProb`. -/
@[grind =]
lemma seedSameOutputProb_apply [Fintype Ω] (μ : Ω → ℝ) (A : Ω → D → Y) (S₁ S₂ : D) :
    seedSameOutputProb μ A S₁ S₂ =
      ∑ ω : Ω, {ω : Ω | A ω S₁ = A ω S₂}.indicator μ ω := by rfl

/-- Filtered-sum expression for `InformationTheory.seedSameOutputProb` under `[DecidableEq Y]`. -/
lemma seedSameOutputProb_eq_sum_filter [Fintype Ω] [DecidableEq Y] (μ : Ω → ℝ) (A : Ω → D → Y)
    (S₁ S₂ : D) :
    seedSameOutputProb μ A S₁ S₂ =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ A ω S₁ = A ω S₂), μ ω := by
  rw [seedSameOutputProb_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : A ω S₁ = A ω S₂ <;> simp [h]

/-- Pairwise seed coincidence probability of $S$ with itself equals the total seed mass. -/
@[simp, grind =]
lemma seedSameOutputProb_self [Fintype Ω] (μ : Ω → ℝ) (A : Ω → D → Y) (S : D) :
    seedSameOutputProb μ A S S = ∑ ω : Ω, μ ω := by simp [seedSameOutputProb_apply]

/-- Symmetry of `InformationTheory.seedSameOutputProb` in $(S_1, S_2)$. -/
lemma seedSameOutputProb_comm [Fintype Ω] (μ : Ω → ℝ) (A : Ω → D → Y) (S₁ S₂ : D) :
    seedSameOutputProb μ A S₁ S₂ = seedSameOutputProb μ A S₂ S₁ := by
  simp_rw [seedSameOutputProb_apply, eq_comm]

/-- Total coincidence probability of $A : \Omega \to D \to Y$ across two independent dataset draws
from $P : D \to \mathbb{R}$ and shared seed $\mu : \Omega \to \mathbb{R}$. -/
noncomputable def sameOutputProb [Fintype Ω] [Fintype D] (μ : Ω → ℝ) (P : D → ℝ)
    (A : Ω → D → Y) : ℝ :=
  ∑ S₁ : D, ∑ S₂ : D, P S₁ * P S₂ * seedSameOutputProb μ A S₁ S₂

/-- Unfolding formula for `InformationTheory.sameOutputProb`. -/
lemma sameOutputProb_def [Fintype Ω] [Fintype D] (μ : Ω → ℝ) (P : D → ℝ) : sameOutputProb μ P =
      fun (A : Ω → D → Y) ↦ ∑ S₁ : D, ∑ S₂ : D, P S₁ * P S₂ * seedSameOutputProb μ A S₁ S₂ := by rfl

/-- Evaluation formula for `InformationTheory.sameOutputProb`. -/
@[grind =]
lemma sameOutputProb_apply [Fintype Ω] [Fintype D] (μ : Ω → ℝ) (P : D → ℝ) (A : Ω → D → Y) :
    sameOutputProb μ P A = ∑ S₁ : D, ∑ S₂ : D, P S₁ * P S₂ * seedSameOutputProb μ A S₁ S₂ := by rfl

/-- A shared-randomness algorithm $A : \Omega \to D \to Y$ is $\rho$-replicable with respect to
$\mu : \Omega \to \mathbb{R}$ and $P : D \to \mathbb{R}$ if `disagreeProb μ P A ≤ ρ`. -/
def IsReplicable [Fintype Ω] [Fintype D] (μ : Ω → ℝ) (P : D → ℝ) (A : Ω → D → Y) (ρ : ℝ) : Prop :=
  disagreeProb μ P A ≤ ρ

/-- Unfolding formula for `InformationTheory.IsReplicable`. -/
lemma isReplicable_def [Fintype Ω] [Fintype D] (μ : Ω → ℝ) (P : D → ℝ) (A : Ω → D → Y) (ρ : ℝ) :
    IsReplicable μ P A ρ = (disagreeProb μ P A ≤ ρ) := by rfl

/-- Characterization of `InformationTheory.IsReplicable` via `disagreeProb`. -/
@[simp, grind =]
lemma isReplicable_iff [Fintype Ω] [Fintype D] {μ : Ω → ℝ} {P : D → ℝ} {A : Ω → D → Y} {ρ : ℝ} :
    IsReplicable μ P A ρ ↔ disagreeProb μ P A ≤ ρ := Iff.rfl

/-- Positive witness on nontrivial carriers: probability distributions $\mu, P$ and a
$0$-replicable algorithm $A$. -/
lemma exists_isReplicable (Ω D Y : Type*) [Fintype Ω] [Nontrivial Ω] [Fintype D] [Nontrivial D]
    [Nontrivial Y] :
    ∃ (μ : Ω → ℝ) (P : D → ℝ) (A : Ω → D → Y),
      IsProbDist μ ∧ IsProbDist P ∧ IsReplicable μ P A 0 := by
  classical
  obtain ⟨ω₀, _, _⟩ := exists_pair_ne Ω
  obtain ⟨S₀, _, _⟩ := exists_pair_ne D
  obtain ⟨y₀, _, _⟩ := exists_pair_ne Y
  refine ⟨Pi.single ω₀ 1, Pi.single S₀ 1, fun _ _ ↦ y₀,
    isProbDist_pi_single ω₀, isProbDist_pi_single S₀, ?_⟩
  simp [isReplicable_iff, disagreeProb_apply, seedDisagreementProb_apply]

/-- Negative witness on nontrivial carriers: probability distributions $\mu, P$ and an algorithm $A$
that is not $0$-replicable. -/
lemma exists_not_isReplicable (Ω D Y : Type*) [Fintype Ω] [Nontrivial Ω] [Fintype D]
    [Nontrivial D] [Nontrivial Y] :
    ∃ (μ : Ω → ℝ) (P : D → ℝ) (A : Ω → D → Y),
      IsProbDist μ ∧ IsProbDist P ∧ ¬ IsReplicable μ P A 0 := by
  classical
  obtain ⟨ω₀, _, _⟩ := exists_pair_ne Ω
  obtain ⟨S₀, S₁, hS⟩ := exists_pair_ne D
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  let μ : Ω → ℝ := Pi.single ω₀ 1
  let P : D → ℝ := fun S ↦ if S = S₀ then 1 / 2 else if S = S₁ then 1 / 2 else 0
  let A : Ω → D → Y := fun _ S ↦ if S = S₀ then y₀ else y₁
  have hP : IsProbDist P := by
    refine isProbDist_iff.mpr ⟨fun S ↦ by dsimp [P]; split_ifs <;> norm_num, ?_⟩
    have hsum := (Finset.add_sum_erase Finset.univ P (Finset.mem_univ S₀)).symm
    have hS₁ : S₁ ∈ Finset.univ.erase S₀ := Finset.mem_erase.mpr ⟨hS.symm, Finset.mem_univ S₁⟩
    have hsum₂ := (Finset.add_sum_erase _ P hS₁).symm
    have hrest : ∑ S ∈ (Finset.univ.erase S₀).erase S₁, P S = 0 :=
      Finset.sum_eq_zero fun S hmem ↦ by
        have hne₁ := (Finset.mem_erase.mp hmem).1
        have hne₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
        simp [P, hne₀, hne₁]
    rw [hsum, hsum₂, hrest]; simp only [P, ↓reduceIte, hS.symm, add_zero]; norm_num
  refine ⟨μ, P, A, isProbDist_pi_single ω₀, hP, fun hRep ↦ ?_⟩
  rw [isReplicable_iff, disagreeProb_apply] at hRep
  have hnonneg (S₁' S₂' : D) : 0 ≤ P S₁' * P S₂' * seedDisagreementProb μ A S₁' S₂' :=
    mul_nonneg (mul_nonneg (hP.nonneg S₁') (hP.nonneg S₂')) <| Finset.sum_nonneg fun ω _ ↦
      Set.indicator_nonneg (fun ω' _ ↦ (isProbDist_pi_single ω₀).nonneg ω') ω
  have hterm : P S₀ * P S₁ * seedDisagreementProb μ A S₀ S₁ ≤
      ∑ S₁' : D, ∑ S₂' : D, P S₁' * P S₂' * seedDisagreementProb μ A S₁' S₂' :=
    (Finset.single_le_sum (fun S₂' _ ↦ hnonneg S₀ S₂') (Finset.mem_univ S₁)).trans
      (Finset.single_le_sum
        (fun S₁' _ ↦ Finset.sum_nonneg fun S₂' _ ↦ hnonneg S₁' S₂') (Finset.mem_univ S₀))
  have hseed : seedDisagreementProb μ A S₀ S₁ = 1 := by
    have hne : ∀ ω : Ω, A ω S₀ ≠ A ω S₁ := by simp [A, hS.symm, hy]
    simp [seedDisagreementProb_apply, hne, μ]
  have hval : P S₀ * P S₁ * seedDisagreementProb μ A S₀ S₁ = 1 / 4 := by
    rw [hseed]; simp only [P, ↓reduceIte, hS.symm]; norm_num
  linarith

/-- A function $\pi : Y \times Y \to \mathbb{R}$ on a finite type $Y$ is a discrete coupling of
$P, Q : Y \to \mathbb{R}$ if $\pi \ge 0$ with row sums $P$ and column sums $Q$. -/
def IsDiscreteCoupling [Fintype Y] (π : Y × Y → ℝ) (P Q : Y → ℝ) : Prop :=
  (∀ p, 0 ≤ π p) ∧ (∀ y₁ : Y, ∑ y₂ : Y, π (y₁, y₂) = P y₁) ∧
    (∀ y₂ : Y, ∑ y₁ : Y, π (y₁, y₂) = Q y₂)

/-- Unfolding formula for `InformationTheory.IsDiscreteCoupling`. -/
lemma isDiscreteCoupling_def [Fintype Y] (π : Y × Y → ℝ) (P Q : Y → ℝ) : IsDiscreteCoupling π P Q =
      ((∀ p, 0 ≤ π p) ∧ (∀ y₁ : Y, ∑ y₂ : Y, π (y₁, y₂) = P y₁) ∧
        (∀ y₂ : Y, ∑ y₁ : Y, π (y₁, y₂) = Q y₂)) := by rfl

/-- Characterization of `InformationTheory.IsDiscreteCoupling`. -/
@[simp, grind =]
lemma isDiscreteCoupling_iff [Fintype Y] {π : Y × Y → ℝ} {P Q : Y → ℝ} : IsDiscreteCoupling π P Q ↔
      (∀ p, 0 ≤ π p) ∧ (∀ y₁ : Y, ∑ y₂ : Y, π (y₁, y₂) = P y₁) ∧
        (∀ y₂ : Y, ∑ y₁ : Y, π (y₁, y₂) = Q y₂) := Iff.rfl

/-- Every entry of a discrete coupling is nonnegative. -/
lemma IsDiscreteCoupling.nonneg [Fintype Y] {π : Y × Y → ℝ} {P Q : Y → ℝ}
    (hπ : IsDiscreteCoupling π P Q) (p : Y × Y) : 0 ≤ π p := hπ.1 p

/-- Left marginal identity of a discrete coupling: $\sum_{y_2} \pi(y_1, y_2) = P(y_1)$. -/
lemma IsDiscreteCoupling.sum_snd_eq [Fintype Y] {π : Y × Y → ℝ} {P Q : Y → ℝ}
    (hπ : IsDiscreteCoupling π P Q) (y₁ : Y) : ∑ y₂ : Y, π (y₁, y₂) = P y₁ := hπ.2.1 y₁

/-- Right marginal identity of a discrete coupling: $\sum_{y_1} \pi(y_1, y_2) = Q(y_2)$. -/
lemma IsDiscreteCoupling.sum_fst_eq [Fintype Y] {π : Y × Y → ℝ} {P Q : Y → ℝ}
    (hπ : IsDiscreteCoupling π P Q) (y₂ : Y) : ∑ y₁ : Y, π (y₁, y₂) = Q y₂ := hπ.2.2 y₂

/-- Every discrete coupling $\pi$ whose first marginal $P$ is a probability distribution is itself
a probability distribution on $Y \times Y$. -/
lemma IsDiscreteCoupling.isProbDist [Fintype Y] {π : Y × Y → ℝ} {P Q : Y → ℝ}
    (hπ : IsDiscreteCoupling π P Q) (hP : IsProbDist P) : IsProbDist π := by
  refine isProbDist_iff.mpr ⟨hπ.nonneg, ?_⟩; rw [Fintype.sum_prod_type]
  exact (Finset.sum_congr rfl fun y₁ _ ↦ hπ.sum_snd_eq y₁).trans hP.sum_eq_one

/-- Bridge equivalence between `InformationTheory.IsDiscreteCoupling` and `TauCeti.RealPlans` for
finite probability distributions $P$ and $Q$. -/
lemma isDiscreteCoupling_iff_mem_realPlans [Fintype Y] {π : Y × Y → ℝ} {P Q : Y → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) :
    IsDiscreteCoupling π P Q ↔ π ∈ TauCeti.RealPlans hP.toPMF hQ.toPMF := by
  change IsDiscreteCoupling π P Q ↔
    (∀ q, 0 ≤ π q) ∧ (∀ i, ∑ j, π (i, j) = (hP.toPMF i).toReal) ∧
      ∀ j, ∑ i, π (i, j) = (hQ.toPMF j).toReal
  simp_rw [hP.toReal_toPMF_apply, hQ.toReal_toPMF_apply]; rfl

/-- Any discrete coupling $\pi$ of finite probability distributions $P, Q$ on $Y$ induces a
measure-theoretic coupling `TauCeti.IsCoupling` between `hP.toPMF.toMeasure` and
`hQ.toPMF.toMeasure`. -/
lemma IsDiscreteCoupling.isCoupling_toMeasure [Fintype Y] [MeasurableSpace Y]
    {π : Y × Y → ℝ} {P Q : Y → ℝ}
    (hπ : IsDiscreteCoupling π P Q) (hP : IsProbDist P) (hQ : IsProbDist Q) :
    TauCeti.IsCoupling (hπ.isProbDist hP).toPMF.toMeasure hP.toPMF.toMeasure
      hQ.toPMF.toMeasure := by
  have hplan : π ∈ TauCeti.RealPlans hP.toPMF hQ.toPMF :=
    (isDiscreteCoupling_iff_mem_realPlans hP hQ).mp hπ
  have hpmf : (TauCeti.TransportMatrix.ofRealFun hplan).toPMF = (hπ.isProbDist hP).toPMF := by
    ext ⟨y₁, y₂⟩; simp
  rw [← hpmf]; exact (TauCeti.TransportMatrix.ofRealFun hplan).isCoupling_toPMF_toMeasure

/-- Every measure-theoretic transport coupling $\gamma$ between `hP.toPMF.toMeasure` and
`hQ.toPMF.toMeasure` on a finite space with measurable singletons arises from the discrete
coupling $p \mapsto \gamma.\mathrm{real}(\{p\})$. -/
lemma isDiscreteCoupling_measureReal_singleton_of_isCoupling [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {γ : Measure (Y × Y)} {P Q : Y → ℝ} (hP : IsProbDist P)
    (hQ : IsProbDist Q) (hγ : TauCeti.IsCoupling γ hP.toPMF.toMeasure hQ.toPMF.toMeasure) :
    ∃ hπ : IsDiscreteCoupling (fun p ↦ γ.real {p}) P Q,
      γ = (hπ.isProbDist hP).toPMF.toMeasure := by
  obtain ⟨A, rfl⟩ := hγ.exists_transportMatrix
  have hdisc : IsDiscreteCoupling A.toRealFun P Q :=
    (isDiscreteCoupling_iff_mem_realPlans hP hQ).mpr A.toRealFun_mem_realPlans
  have hpmf : A.toPMF = (hdisc.isProbDist hP).toPMF := by
    ext ⟨y₁, y₂⟩; simp [A.apply_ne_top y₁ y₂]
  have hfun : (fun p ↦ A.toPMF.toMeasure.real {p}) = A.toRealFun := funext fun p ↦ by
    rw [hpmf, (hdisc.isProbDist hP).measureReal_toMeasure_toPMF_singleton]
  rw [hfun]; exact ⟨hdisc, congrArg PMF.toMeasure hpmf⟩

/-- For finite probability distributions $P, Q$ on a measurable space $Y$ with measurable
singletons, $\pi$ is a discrete coupling of $P$ and $Q$ if and only if $\pi$ is a probability
distribution whose induced measure is a transport coupling of `hP.toPMF.toMeasure` and
`hQ.toPMF.toMeasure`. -/
lemma isDiscreteCoupling_iff_isCoupling_toMeasure [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {π : Y × Y → ℝ} {P Q : Y → ℝ} (hP : IsProbDist P)
    (hQ : IsProbDist Q) :
    IsDiscreteCoupling π P Q ↔
      ∃ hπ : IsProbDist π,
        TauCeti.IsCoupling hπ.toPMF.toMeasure hP.toPMF.toMeasure hQ.toPMF.toMeasure := by
  refine ⟨fun hπ ↦ ⟨hπ.isProbDist hP, hπ.isCoupling_toMeasure hP hQ⟩, fun ⟨hπ, hγ⟩ ↦ ?_⟩
  have hdisc := (isDiscreteCoupling_measureReal_singleton_of_isCoupling hP hQ hγ).1
  rwa [funext hπ.measureReal_toMeasure_toPMF_singleton] at hdisc

/-- The zero function on $Y \times Y$ is never a discrete coupling when $P$ is a probability
distribution. -/
lemma not_isDiscreteCoupling_zero [Fintype Y] {P Q : Y → ℝ} (hP : IsProbDist P) :
    ¬ IsDiscreteCoupling (0 : Y × Y → ℝ) P Q := fun hπ ↦ not_isProbDist_zero (hπ.isProbDist hP)

/-- Positive witness on a finite nontrivial carrier: distinct probability distributions $P, Q$ and
a valid discrete coupling between them. -/
lemma exists_isDiscreteCoupling (Y : Type*) [Fintype Y] [Nontrivial Y] :
    ∃ (P Q : Y → ℝ) (π : Y × Y → ℝ),
      IsProbDist P ∧ IsProbDist Q ∧ P ≠ Q ∧ IsDiscreteCoupling π P Q := by
  classical
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  let P : Y → ℝ := Pi.single y₀ 1
  let Q : Y → ℝ := Pi.single y₁ 1
  have hP : IsProbDist P := isProbDist_pi_single y₀
  have hQ : IsProbDist Q := isProbDist_pi_single y₁
  have hne : P ≠ Q := fun heq ↦ by have h0 := congr_fun heq y₀; simp [P, Q, hy] at h0
  refine ⟨P, Q, fun p ↦ P p.1 * Q p.2, hP, hQ, hne,
    fun p ↦ mul_nonneg (hP.nonneg p.1) (hQ.nonneg p.2), fun a ↦ ?_, fun b ↦ ?_⟩
  · simp only [← Finset.mul_sum, hQ.sum_eq_one, mul_one]
  · simp only [← Finset.sum_mul, hP.sum_eq_one, one_mul]

/-- Negative witness on a finite nontrivial carrier: probability distributions $P, Q$ and a
function $\pi : Y \times Y \to \mathbb{R}$ that is not a discrete coupling of $P$ and $Q$. -/
lemma exists_not_isDiscreteCoupling (Y : Type*) [Fintype Y] [Nontrivial Y] :
    ∃ (P Q : Y → ℝ) (π : Y × Y → ℝ),
      IsProbDist P ∧ IsProbDist Q ∧ ¬ IsDiscreteCoupling π P Q := by
  classical
  obtain ⟨y₀, _, _⟩ := exists_pair_ne Y
  exact ⟨Pi.single y₀ 1, Pi.single y₀ 1, 0, isProbDist_pi_single y₀, isProbDist_pi_single y₀,
    not_isDiscreteCoupling_zero (isProbDist_pi_single y₀)⟩

/-- Disagreement probability $\sum_{p \in Y \times Y} \mathbf{1}_{p.1 \ne p.2}(p) \pi(p)$ of a
discrete coupling $\pi : Y \times Y \to \mathbb{R}$. -/
noncomputable def couplingDisagreementProb [Fintype Y] (π : Y × Y → ℝ) : ℝ :=
  ∑ p : Y × Y, {p : Y × Y | p.1 ≠ p.2}.indicator π p

/-- Unfolding formula for `InformationTheory.couplingDisagreementProb`. -/
lemma couplingDisagreementProb_def [Fintype Y] : couplingDisagreementProb (Y := Y) =
      fun π ↦ ∑ p : Y × Y, {p : Y × Y | p.1 ≠ p.2}.indicator π p := by rfl

/-- Evaluation formula for `InformationTheory.couplingDisagreementProb`. -/
@[grind =]
lemma couplingDisagreementProb_apply [Fintype Y] (π : Y × Y → ℝ) :
    couplingDisagreementProb π = ∑ p : Y × Y, {p : Y × Y | p.1 ≠ p.2}.indicator π p := by rfl

/-- Filtered-sum form of `InformationTheory.couplingDisagreementProb` under `[DecidableEq Y]`. -/
lemma couplingDisagreementProb_eq_sum_filter [Fintype Y] [DecidableEq Y] (π : Y × Y → ℝ) :
    couplingDisagreementProb π =
      ∑ p ∈ Finset.univ.filter (fun p : Y × Y ↦ p.1 ≠ p.2), π p := by
  rw [couplingDisagreementProb_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : p.1 ≠ p.2 <;> simp [h]

/-- Explicit maximal coupling of $P, Q : Y \to \mathbb{R}$ on a finite space $Y$, placing mass
$\min(P(y), Q(y))$ on the diagonal $(y, y)$ and coupling the residual distributions independently
normalized by `ProbabilityTheory.finTvDist P Q`. -/
noncomputable def maximalCoupling [Fintype Y] (P Q : Y → ℝ) (p : Y × Y) : ℝ :=
  {q : Y × Y | q.1 = q.2}.indicator (fun q ↦ min (P q.1) (Q q.1)) p +
    (P p.1 - min (P p.1) (Q p.1)) * (Q p.2 - min (P p.2) (Q p.2)) / finTvDist P Q

/-- Unfolding formula for `InformationTheory.maximalCoupling`. -/
lemma maximalCoupling_def [Fintype Y] (P Q : Y → ℝ) : maximalCoupling P Q =
      fun p ↦ {q : Y × Y | q.1 = q.2}.indicator (fun q ↦ min (P q.1) (Q q.1)) p +
        (P p.1 - min (P p.1) (Q p.1)) * (Q p.2 - min (P p.2) (Q p.2)) / finTvDist P Q := by rfl

/-- Pointwise evaluation of `InformationTheory.maximalCoupling`. -/
@[grind =]
lemma maximalCoupling_apply [Fintype Y] (P Q : Y → ℝ) (p : Y × Y) : maximalCoupling P Q p =
      {q : Y × Y | q.1 = q.2}.indicator (fun q ↦ min (P q.1) (Q q.1)) p +
        (P p.1 - min (P p.1) (Q p.1)) * (Q p.2 - min (P p.2) (Q p.2)) / finTvDist P Q := by rfl

/-- Conditional `ite` formula for `InformationTheory.maximalCoupling` under `[DecidableEq Y]`. -/
lemma maximalCoupling_eq_ite [Fintype Y] [DecidableEq Y] (P Q : Y → ℝ) (p : Y × Y) :
    maximalCoupling P Q p =
      (if p.1 = p.2 then min (P p.1) (Q p.1) else 0) +
        (P p.1 - min (P p.1) (Q p.1)) * (Q p.2 - min (P p.2) (Q p.2)) / finTvDist P Q := by
  rw [maximalCoupling_apply]; congr 1
  by_cases h : p.1 = p.2 <;> simp [h]

/-- On the diagonal $(y, y)$, the residual product vanishes and `maximalCoupling` evaluates to
$\min(P(y), Q(y))$. -/
@[simp, grind =]
lemma maximalCoupling_diag [Fintype Y] (P Q : Y → ℝ) (y : Y) :
    maximalCoupling P Q (y, y) = min (P y) (Q y) := by
  rw [maximalCoupling_apply, Set.indicator_of_mem rfl]
  have hzero : (P y - min (P y) (Q y)) * (Q y - min (P y) (Q y)) = 0 := by
    rcases le_total (P y) (Q y) with hPQ | hQP
    · rw [min_eq_left hPQ, sub_self, zero_mul]
    · rw [min_eq_right hQP, sub_self, mul_zero]
  rw [hzero, zero_div, add_zero]

end ReplicabilityAndCouplings

end InformationTheory
