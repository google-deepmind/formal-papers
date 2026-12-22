module

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
import PaperLib.InformationTheory.DifferentialPrivacy.Basic

/-!
# Local Differential Privacy and Binary Randomized Response Monoids

This module develops discrete and measure-theoretic local differential privacy, the product-kernel
bridge from local differential privacy to central differential privacy under dataset Hamming
adjacency, and the binary randomized-response mechanism together with its composition monoid:

1. **Discrete local differential privacy**: $(\varepsilon, \delta)$-local differential privacy
   `PaperLib.InformationTheory.IsLocalDP`, $\varepsilon$-pure local differential privacy
   `PaperLib.InformationTheory.IsPureLocalDP`, characterization via `IsApproxDP` with trivial
   adjacency, pointwise pure characterization, parameter monotonicity, and post-processing
   invariance under `compKernel`.
2. **Product-dataset bridge to central differential privacy**: independent coordinatewise product
   kernel `PaperLib.InformationTheory.piKernel`, discrete Markov kernel preservation, and the
   theorem that applying an $(\varepsilon, \delta)$-locally differentially private Markov kernel
   independently across $n$ records yields an $(\varepsilon, \delta)$-centrally differentially
   private mechanism with respect to `AdjacentDatasets`.
3. **Measure-theoretic local differential privacy**:
   `PaperLib.InformationTheory.IsMeasureLocalDP` via pairwise `IsApproxIndistinguishable`, exact
   bridge to `PaperLib.InformationTheory.IsLocalDP` for `toMeasure` of discrete Markov kernels,
   parameter monotonicity, and measurable post-processing invariance.
4. **Binary randomized response and its composition monoid**: the two-parameter asymmetric binary
   randomized-response kernel `PaperLib.InformationTheory.randomizedResponseKernel`, Markov kernel
   validity on $[0, 1]^2$, closed-form composition law under `compKernel`, closure of the open
   simplex $0 < p < q < 1$, monoid unit and associativity laws, exact commutativity
   characterization $p(1 - q') = p'(1 - q)$, commutativity of symmetric randomized response
   ($p = 1 - q$), sharp pure local differential privacy bounds, and non-vacuity/sharpness
   witnesses.

## Main definitions

- `PaperLib.InformationTheory.IsLocalDP`: discrete $(\varepsilon, \delta)$-local differential
  privacy for a mechanism $M : X \to Y \to \mathbb{R}$.
- `PaperLib.InformationTheory.IsPureLocalDP`: discrete $\varepsilon$-pure local differential
  privacy (`IsLocalDP M ε 0`).
- `PaperLib.InformationTheory.piKernel`: coordinatewise independent $n$-fold product kernel
  $M^{\otimes n}$ on $n$-sample datasets.
- `PaperLib.InformationTheory.IsMeasureLocalDP`: measure-theoretic $(\varepsilon, \delta)$-local
  differential privacy via pairwise `IsApproxIndistinguishable`.
- `PaperLib.InformationTheory.randomizedResponseKernel`: two-parameter asymmetric binary
  randomized-response kernel on `Bool`.

## Main results

- `PaperLib.InformationTheory.isLocalDP_iff_isApproxDP`,
  `PaperLib.InformationTheory.IsLocalDP.mono`,
  `PaperLib.InformationTheory.IsLocalDP.compKernel`: discrete $(\varepsilon, \delta)$-local
  differential privacy and post-processing invariance.
- `PaperLib.InformationTheory.isPureLocalDP_iff_pointwise`,
  `PaperLib.InformationTheory.IsPureLocalDP.isLocalDP`,
  `PaperLib.InformationTheory.IsPureLocalDP.mono`,
  `PaperLib.InformationTheory.IsPureLocalDP.compKernel`: discrete $\varepsilon$-pure local
  differential privacy.
- `PaperLib.InformationTheory.isDiscreteMarkovKernel_piKernel`,
  `PaperLib.InformationTheory.IsLocalDP.isApproxDP_piKernel`,
  `PaperLib.InformationTheory.IsPureLocalDP.isPureDP_piKernel`: product-dataset Markov kernel and
  local-to-central differential privacy bridge.
- `PaperLib.InformationTheory.isMeasureLocalDP_toMeasure_iff`,
  `PaperLib.InformationTheory.IsMeasureLocalDP.mono`,
  `PaperLib.InformationTheory.IsMeasureLocalDP.map`: measure-theoretic local differential privacy.
- `PaperLib.InformationTheory.isDiscreteMarkovKernel_randomizedResponseKernel`,
  `PaperLib.InformationTheory.isDiscreteMarkovKernel_randomizedResponseKernel_iff`,
  `PaperLib.InformationTheory.compKernel_randomizedResponseKernel`,
  `PaperLib.InformationTheory.randomizedResponseKernel_Ioo_closed`,
  `PaperLib.InformationTheory.compKernel_randomizedResponseKernel_id_left`,
  `PaperLib.InformationTheory.compKernel_randomizedResponseKernel_id_right`,
  `PaperLib.InformationTheory.compKernel_randomizedResponseKernel_assoc`,
  `PaperLib.InformationTheory.compKernel_randomizedResponseKernel_comm_iff`,
  `PaperLib.InformationTheory.compKernel_randomizedResponseKernel_comm_of_symm`,
  `PaperLib.InformationTheory.isPureLocalDP_randomizedResponseKernel`,
  `PaperLib.InformationTheory.isPureLocalDP_randomizedResponseKernel_symm`,
  `PaperLib.InformationTheory.not_isPureLocalDP_randomizedResponseKernel_of_lt`,
  `PaperLib.InformationTheory.exists_isLocalDP`,
  `PaperLib.InformationTheory.exists_not_isLocalDP`: binary randomized response, its composition
  monoid, sharp pure LDP guarantees, and witnesses.

## References

- S. P. Kasiviswanathan, H. K. Lee, K. Nissim, S. Raskhodnikova, and A. Smith,
  *What Can We Learn Privately?*, SIAM J. Comput. **40** (2011), no. 3, 793–826,
  `doi:10.1137/090756090`.
- S. L. Warner, *Randomized Response: A Survey Technique for Eliminating Evasive Answer Bias*,
  J. Amer. Statist. Assoc. **60** (1965), no. 309, 63–69,
  `doi:10.1080/01621459.1965.10480775`.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer, 2021, ISBN `978-3-030-61871-1`,
  `doi:10.1007/978-3-030-61871-1`.
* Thomas Carette, *A normal approximation for joint frequency estimatation under Local
  Differential Privacy*, arXiv:2205.11121 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open _root_.InformationTheory
open scoped BigOperators

namespace PaperLib.InformationTheory

/-! ### Discrete local differential privacy -/

section DiscreteLocalDP

variable {X Y Z : Type*}

/-- A discrete mechanism $M : X \to Y \to \mathbb{R}$ is $(\varepsilon, \delta)$-locally
differentially private if for all inputs $x, x' \in X$ and every finite event $S \subseteq Y$,
$\sum_{y \in S} M(x, y) \le e^\varepsilon \sum_{y \in S} M(x', y) + \delta$. -/
@[expose]
def IsLocalDP (M : X → Y → ℝ) (ε δ : ℝ) : Prop :=
  ∀ ⦃x x' : X⦄, ∀ S : Finset Y, ∑ y ∈ S, M x y ≤ Real.exp ε * (∑ y ∈ S, M x' y) + δ

/-- Unfolding formula for `PaperLib.InformationTheory.IsLocalDP`. -/
lemma isLocalDP_def (M : X → Y → ℝ) (ε δ : ℝ) :
    IsLocalDP M ε δ =
      (∀ ⦃x x' : X⦄, ∀ S : Finset Y, ∑ y ∈ S, M x y ≤ Real.exp ε * (∑ y ∈ S, M x' y) + δ) :=
  rfl

/-- Characterization of `PaperLib.InformationTheory.IsLocalDP`. -/
@[grind =]
lemma isLocalDP_iff {M : X → Y → ℝ} {ε δ : ℝ} :
    IsLocalDP M ε δ ↔
      ∀ ⦃x x' : X⦄, ∀ S : Finset Y, ∑ y ∈ S, M x y ≤ Real.exp ε * (∑ y ∈ S, M x' y) + δ :=
  Iff.rfl

/-- Equivalence between $(\varepsilon, \delta)$-local differential privacy and central
$(\varepsilon, \delta)$-differential privacy with respect to the complete adjacency relation. -/
theorem isLocalDP_iff_isApproxDP (M : X → Y → ℝ) (ε δ : ℝ) :
    IsLocalDP M ε δ ↔ IsApproxDP (fun _ _ : X ↦ True) M ε δ := by
  rw [isLocalDP_iff, isApproxDP_iff]
  exact ⟨fun h _ _ _ S ↦ h S, fun h _ _ S ↦ h trivial S⟩

/-- Monotonicity of `PaperLib.InformationTheory.IsLocalDP` in the privacy parameters $\varepsilon$
and $\delta$ for a nonnegative mechanism. -/
lemma IsLocalDP.mono {M : X → Y → ℝ} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hM : IsLocalDP M ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂)
    (hnonneg : ∀ x y, 0 ≤ M x y) :
    IsLocalDP M ε₂ δ₂ := by
  rw [isLocalDP_iff_isApproxDP] at hM ⊢
  exact hM.mono hε hδ hnonneg

/-- Post-processing invariance of $(\varepsilon, \delta)$-local differential privacy under any
discrete Markov kernel $K : Y \to Z \to \mathbb{R}$. -/
theorem IsLocalDP.compKernel [Fintype Y] [Fintype Z] {M : X → Y → ℝ} {K : Y → Z → ℝ}
    {ε δ : ℝ} (hM : IsLocalDP M ε δ) (hK : IsDiscreteMarkovKernel K) :
    IsLocalDP (compKernel M K) ε δ := by
  rw [isLocalDP_iff_isApproxDP] at hM ⊢
  exact hM.compKernel hK

/-- A discrete mechanism $M : X \to Y \to \mathbb{R}$ is $\varepsilon$-pure locally differentially
private if it satisfies `PaperLib.InformationTheory.IsLocalDP M ε 0`. -/
@[expose]
def IsPureLocalDP (M : X → Y → ℝ) (ε : ℝ) : Prop :=
  IsLocalDP M ε 0

/-- Unfolding formula for `PaperLib.InformationTheory.IsPureLocalDP`. -/
lemma isPureLocalDP_def (M : X → Y → ℝ) (ε : ℝ) :
    IsPureLocalDP M ε = IsLocalDP M ε 0 :=
  rfl

/-- Characterization of `PaperLib.InformationTheory.IsPureLocalDP` as `IsLocalDP M ε 0`. -/
@[simp, grind =]
lemma isPureLocalDP_iff {M : X → Y → ℝ} {ε : ℝ} :
    IsPureLocalDP M ε ↔ IsLocalDP M ε 0 :=
  Iff.rfl

/-- Pointwise characterization of $\varepsilon$-pure local differential privacy:
`IsPureLocalDP M ε` holds if and only if $M(x, y) \le e^\varepsilon M(x', y)$ for all
$x, x' \in X$ and $y \in Y$. -/
theorem isPureLocalDP_iff_pointwise (M : X → Y → ℝ) (ε : ℝ) :
    IsPureLocalDP M ε ↔ ∀ ⦃x x' : X⦄, ∀ y : Y, M x y ≤ Real.exp ε * M x' y := by
  rw [isPureLocalDP_iff, isLocalDP_iff_isApproxDP, ← isPureDP_iff, isPureDP_iff_pointwise]
  exact ⟨fun h _ _ y ↦ h trivial y, fun h _ _ _ y ↦ h y⟩

/-- Pointwise inequality $M(x, y) \le e^\varepsilon M(x', y)$ extracted from
$\varepsilon$-pure local differential privacy. -/
lemma IsPureLocalDP.pointwise {M : X → Y → ℝ} {ε : ℝ}
    (hM : IsPureLocalDP M ε) (x x' : X) (y : Y) :
    M x y ≤ Real.exp ε * M x' y :=
  (isPureLocalDP_iff_pointwise M ε).mp hM y

/-- Every $\varepsilon$-pure locally differentially private mechanism is
$(\varepsilon, \delta)$-locally differentially private for any $\delta \ge 0$. -/
lemma IsPureLocalDP.isLocalDP {M : X → Y → ℝ} {ε δ : ℝ}
    (hM : IsPureLocalDP M ε) (hδ : 0 ≤ δ) :
    IsLocalDP M ε δ := by
  rw [isPureLocalDP_iff, isLocalDP_iff_isApproxDP, ← isPureDP_iff] at hM
  rw [isLocalDP_iff_isApproxDP]
  exact hM.isApproxDP hδ

/-- Monotonicity of `PaperLib.InformationTheory.IsPureLocalDP` in $\varepsilon$ for a nonnegative
mechanism. -/
lemma IsPureLocalDP.mono {M : X → Y → ℝ} {ε₁ ε₂ : ℝ}
    (hM : IsPureLocalDP M ε₁) (hε : ε₁ ≤ ε₂) (hnonneg : ∀ x y, 0 ≤ M x y) :
    IsPureLocalDP M ε₂ := by
  rw [isPureLocalDP_iff] at hM ⊢
  exact hM.mono hε le_rfl hnonneg

/-- Post-processing invariance of $\varepsilon$-pure local differential privacy under any discrete
Markov kernel $K : Y \to Z \to \mathbb{R}$. -/
theorem IsPureLocalDP.compKernel [Fintype Y] [Fintype Z] {M : X → Y → ℝ} {K : Y → Z → ℝ}
    {ε : ℝ} (hM : IsPureLocalDP M ε) (hK : IsDiscreteMarkovKernel K) :
    IsPureLocalDP (compKernel M K) ε := by
  rw [isPureLocalDP_iff] at hM ⊢
  exact hM.compKernel hK

end DiscreteLocalDP

/-! ### Product-dataset local-to-central differential privacy bridge -/

section ProductKernelBridge

variable {X Y : Type*}

/-- Coordinatewise independent product mechanism
$(M^{\otimes n})(D, y) = \prod_{i = 0}^{n - 1} M(D_i, y_i)$ applying $M : X \to Y \to \mathbb{R}$
independently to each record of an $n$-sample dataset $D : \mathrm{Fin}\,n \to X$. -/
@[expose]
def piKernel {n : ℕ} (M : X → Y → ℝ) (D : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∏ i : Fin n, M (D i) (y i)

/-- Unfolding formula for `PaperLib.InformationTheory.piKernel`. -/
lemma piKernel_def {n : ℕ} (M : X → Y → ℝ) :
    piKernel (n := n) M = fun D y ↦ ∏ i : Fin n, M (D i) (y i) :=
  rfl

/-- Pointwise evaluation of `PaperLib.InformationTheory.piKernel`. -/
@[simp, grind =]
lemma piKernel_apply {n : ℕ} (M : X → Y → ℝ) (D : Fin n → X) (y : Fin n → Y) :
    piKernel M D y = ∏ i : Fin n, M (D i) (y i) :=
  rfl

/-- Applying a discrete Markov kernel $M : X \to Y \to \mathbb{R}$ coordinatewise via `piKernel`
produces a discrete Markov kernel on $n$-sample datasets. -/
theorem isDiscreteMarkovKernel_piKernel {n : ℕ} [Fintype Y] {M : X → Y → ℝ}
    (hM : IsDiscreteMarkovKernel M) :
    IsDiscreteMarkovKernel (piKernel (n := n) M) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun D y ↦ ?_, fun D ↦ ?_⟩
  · rw [piKernel_apply]
    exact Finset.prod_nonneg fun i _ ↦ hM.nonneg (D i) (y i)
  · simp only [piKernel_apply]
    rw [← Fintype.prod_sum (fun i y ↦ M (D i) y)]
    exact (Finset.prod_congr rfl fun i _ ↦ hM.sum_eq_one (D i)).trans (by simp)

/-- Local-to-central bridge for $(\varepsilon, \delta)$-differential privacy: applying an
$(\varepsilon, \delta)$-locally differentially private discrete Markov kernel independently to
each coordinate of an $n$-sample dataset yields an $(\varepsilon, \delta)$-centrally differentially
private mechanism with respect to `AdjacentDatasets`. -/
theorem IsLocalDP.isApproxDP_piKernel {n : ℕ} [Fintype Y] {M : X → Y → ℝ}
    (hM : IsDiscreteMarkovKernel M) {ε δ : ℝ}
    (hLDP : IsLocalDP M ε δ) :
    IsApproxDP AdjacentDatasets (piKernel (n := n) M) ε δ := by
  rw [isApproxDP_iff]
  intro D D' hAdj S
  rw [adjacentDatasets_iff] at hAdj
  rcases hAdj with ⟨i₀, hEq⟩
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    classical
    let e : Y × (Fin m → Y) ≃ (Fin (m + 1) → Y) :=
      { toFun := fun p ↦ i₀.insertNth p.1 p.2
        invFun := fun y ↦ (y i₀, i₀.removeNth y)
        left_inv := fun ⟨y₀, z⟩ ↦ by simp
        right_inv := fun y ↦ Fin.insertNth_self_removeNth i₀ y }
    let w : (Fin m → Y) → ℝ := fun z ↦ ∏ j : Fin m, M (D (i₀.succAbove j)) (z j)
    let Sz : (Fin m → Y) → Finset Y :=
      fun z ↦ Finset.univ.filter fun y₀ ↦ e (y₀, z) ∈ S
    have hpi_w : ∀ {E : Fin (m + 1) → X}, (∀ i, i ≠ i₀ → E i = D i) →
        ∀ (y₀ : Y) (z : Fin m → Y),
          piKernel M E (e (y₀, z)) = M (E i₀) y₀ * w z := by
      intro E hED y₀ z
      change piKernel M E (i₀.insertNth y₀ z) = M (E i₀) y₀ * w z
      rw [piKernel_apply, Fin.prod_univ_succAbove _ i₀]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by rw [hED (i₀.succAbove j) (Fin.succAbove_ne i₀ j)]
    have hsum_eq : ∀ {E : Fin (m + 1) → X}, (∀ i, i ≠ i₀ → E i = D i) →
        ∑ y ∈ S, piKernel M E y =
          ∑ z : Fin m → Y, w z * (∑ y₀ ∈ Sz z, M (E i₀) y₀) := by
      intro E hED
      calc
        ∑ y ∈ S, piKernel M E y
            = ∑ y : Fin (m + 1) → Y, if y ∈ S then piKernel M E y else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ p : Y × (Fin m → Y), if e p ∈ S then piKernel M E (e p) else 0 :=
          (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
        _ = ∑ z : Fin m → Y, ∑ y₀ : Y,
              if e (y₀, z) ∈ S then piKernel M E (e (y₀, z)) else 0 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
        _ = ∑ z : Fin m → Y, w z * (∑ y₀ ∈ Sz z, M (E i₀) y₀) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          dsimp only [Sz]
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
          split_ifs
          · rw [hpi_w hED y₀ z]; ring
          · rfl
    have hw_nonneg : ∀ z : Fin m → Y, 0 ≤ w z :=
      fun z ↦ Finset.prod_nonneg fun j _ ↦ hM.nonneg _ _
    have hw_sum : ∑ z : Fin m → Y, w z = 1 := by
      simp only [w]
      rw [← Fintype.prod_sum (fun j (y : Y) ↦ M (D (i₀.succAbove j)) y)]
      exact (Finset.prod_congr rfl fun j _ ↦ hM.sum_eq_one _).trans (by simp)
    calc
      ∑ y ∈ S, piKernel M D y
          = ∑ z : Fin m → Y, w z * (∑ y₀ ∈ Sz z, M (D i₀) y₀) :=
        hsum_eq fun _ _ ↦ rfl
      _ ≤ ∑ z : Fin m → Y, w z * (Real.exp ε * (∑ y₀ ∈ Sz z, M (D' i₀) y₀) + δ) :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hLDP (Sz z)) (hw_nonneg z)
      _ = ∑ z : Fin m → Y,
            (Real.exp ε * (w z * (∑ y₀ ∈ Sz z, M (D' i₀) y₀)) + w z * δ) :=
        Finset.sum_congr rfl fun z _ ↦ by ring
      _ = Real.exp ε * (∑ z : Fin m → Y, w z * (∑ y₀ ∈ Sz z, M (D' i₀) y₀)) +
            (∑ z : Fin m → Y, w z) * δ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = Real.exp ε * (∑ y ∈ S, piKernel M D' y) + δ := by
        rw [← hsum_eq (fun i hi ↦ (hEq i hi).symm), hw_sum, one_mul]

/-- Local-to-central bridge for $\varepsilon$-pure differential privacy: applying an
$\varepsilon$-pure locally differentially private discrete Markov kernel independently to each
coordinate of an $n$-sample dataset yields an $\varepsilon$-pure centrally differentially private
mechanism with respect to `AdjacentDatasets`. -/
theorem IsPureLocalDP.isPureDP_piKernel {n : ℕ} [Fintype Y] {M : X → Y → ℝ}
    (hM : IsDiscreteMarkovKernel M) {ε : ℝ}
    (hLDP : IsPureLocalDP M ε) :
    IsPureDP AdjacentDatasets (piKernel (n := n) M) ε := by
  rw [isPureDP_iff]
  exact (isPureLocalDP_iff.mp hLDP).isApproxDP_piKernel hM

end ProductKernelBridge

/-! ### Measure-theoretic local differential privacy -/

section MeasureLocalDP

variable {X Y Y' : Type*}

/-- A measure-valued mechanism $A : X \to \mathrm{Measure}\,Y$ is $(\varepsilon, \delta)$-locally
differentially private if $A(x) \approx_{\varepsilon, \delta} A(x')$ for all inputs
$x, x' \in X$. -/
@[expose]
def IsMeasureLocalDP [MeasurableSpace Y] (A : X → Measure Y) (ε δ : ℝ) : Prop :=
  ∀ x x' : X, IsApproxIndistinguishable ε δ (A x) (A x')

/-- Unfolding formula for `PaperLib.InformationTheory.IsMeasureLocalDP`. -/
lemma isMeasureLocalDP_def [MeasurableSpace Y] (A : X → Measure Y) (ε δ : ℝ) :
    IsMeasureLocalDP A ε δ = (∀ x x' : X, IsApproxIndistinguishable ε δ (A x) (A x')) :=
  rfl

/-- Characterization of `PaperLib.InformationTheory.IsMeasureLocalDP`. -/
@[grind =]
lemma isMeasureLocalDP_iff [MeasurableSpace Y] {A : X → Measure Y} {ε δ : ℝ} :
    IsMeasureLocalDP A ε δ ↔ ∀ x x' : X, IsApproxIndistinguishable ε δ (A x) (A x') :=
  Iff.rfl

/-- Bridge equating measure-theoretic $(\varepsilon, \delta)$-local differential privacy of
`IsDiscreteMarkovKernel.toMeasure` with discrete `PaperLib.InformationTheory.IsLocalDP` on a finite
measurable space with measurable singletons. -/
theorem isMeasureLocalDP_toMeasure_iff [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {M : X → Y → ℝ} (hM : IsDiscreteMarkovKernel M)
    (ε δ : ℝ) :
    IsMeasureLocalDP hM.toMeasure ε δ ↔ IsLocalDP M ε δ := by
  rw [isMeasureLocalDP_iff, isLocalDP_iff]
  refine ⟨fun h x x' T ↦ ?_, fun h x x' ↦ ?_⟩
  · have hT := ((h x x').approxIndistinguishableReal T.measurableSet).1
    rwa [hM.measureReal_toMeasure_finset, hM.measureReal_toMeasure_finset] at hT
  · classical
    rw [isApproxIndistinguishable_iff_forall]
    intro E _
    let T : Finset Y := Finset.univ.filter (· ∈ E)
    have hE : E = (T : Set Y) := by ext y; simp [T]
    rw [hE, hM.measureReal_toMeasure_finset, hM.measureReal_toMeasure_finset,
      approxIndistinguishableReal_iff]
    exact ⟨h T, h T⟩

/-- Monotonicity in privacy parameters for `PaperLib.InformationTheory.IsMeasureLocalDP`. -/
lemma IsMeasureLocalDP.mono [MeasurableSpace Y] {A : X → Measure Y} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h : IsMeasureLocalDP A ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsMeasureLocalDP A ε₂ δ₂ :=
  fun x x' ↦ (h x x').mono hε hδ

/-- Measurable post-processing invariance for `PaperLib.InformationTheory.IsMeasureLocalDP`. -/
theorem IsMeasureLocalDP.map [MeasurableSpace Y] [MeasurableSpace Y']
    {A : X → Measure Y} {ε δ : ℝ} (h : IsMeasureLocalDP A ε δ) {f : Y → Y'}
    (hf : Measurable f) :
    IsMeasureLocalDP (fun x ↦ (A x).map f) ε δ :=
  fun x x' ↦ (h x x').map hf

end MeasureLocalDP

/-! ### Binary randomized-response kernel and composition monoid -/

section RandomizedResponseMonoid

/-- Asymmetric two-parameter binary randomized-response kernel on `Bool`: sends `true` to `true`
with probability $q$ (and `false` with probability $1 - q$), and sends `false` to `true` with
probability $p$ (and `false` with probability $1 - p$). -/
@[expose]
def randomizedResponseKernel (p q : ℝ) (x y : Bool) : ℝ :=
  if x then (if y then q else 1 - q) else (if y then p else 1 - p)

/-- Unfolding formula for `PaperLib.InformationTheory.randomizedResponseKernel`. -/
lemma randomizedResponseKernel_def (p q : ℝ) :
    randomizedResponseKernel p q =
      fun x y ↦ if x then (if y then q else 1 - q) else (if y then p else 1 - p) :=
  rfl

/-- Evaluation of `PaperLib.InformationTheory.randomizedResponseKernel` at `(true, true)`. -/
@[simp, grind =]
lemma randomizedResponseKernel_true_true (p q : ℝ) :
    randomizedResponseKernel p q true true = q :=
  rfl

/-- Evaluation of `PaperLib.InformationTheory.randomizedResponseKernel` at `(true, false)`. -/
@[simp, grind =]
lemma randomizedResponseKernel_true_false (p q : ℝ) :
    randomizedResponseKernel p q true false = 1 - q :=
  rfl

/-- Evaluation of `PaperLib.InformationTheory.randomizedResponseKernel` at `(false, true)`. -/
@[simp, grind =]
lemma randomizedResponseKernel_false_true (p q : ℝ) :
    randomizedResponseKernel p q false true = p :=
  rfl

/-- Evaluation of `PaperLib.InformationTheory.randomizedResponseKernel` at `(false, false)`. -/
@[simp, grind =]
lemma randomizedResponseKernel_false_false (p q : ℝ) :
    randomizedResponseKernel p q false false = 1 - p :=
  rfl

/-- The binary randomized-response kernel `randomizedResponseKernel p q` is a discrete Markov
kernel whenever $p, q \in [0, 1]$. -/
theorem isDiscreteMarkovKernel_randomizedResponseKernel {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsDiscreteMarkovKernel (randomizedResponseKernel p q) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · cases x <;> cases y <;> simp <;> linarith
  · rw [Fintype.sum_bool]
    cases x <;> simp

/-- Exact parameter characterization: `randomizedResponseKernel p q` is a discrete Markov
kernel if and only if $p, q \in [0, 1]$. -/
theorem isDiscreteMarkovKernel_randomizedResponseKernel_iff {p q : ℝ} :
    IsDiscreteMarkovKernel (randomizedResponseKernel p q) ↔
      (0 ≤ p ∧ p ≤ 1) ∧ (0 ≤ q ∧ q ≤ 1) := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨hp0, hp1⟩, ⟨hq0, hq1⟩⟩ ↦
    isDiscreteMarkovKernel_randomizedResponseKernel hp0 hp1 hq0 hq1⟩
  have hft := h.nonneg false true
  have hff := h.nonneg false false
  have htt := h.nonneg true true
  have htf := h.nonneg true false
  simp only [randomizedResponseKernel_false_true, randomizedResponseKernel_false_false,
    randomizedResponseKernel_true_true, randomizedResponseKernel_true_false] at hft hff htt htf
  exact ⟨⟨hft, by linarith⟩, ⟨htt, by linarith⟩⟩

/-- Sequential composition of binary randomized-response kernels: post-processing
`randomizedResponseKernel p q` by `randomizedResponseKernel p' q'` yields
`randomizedResponseKernel (p * (q' - p') + p') (q * (q' - p') + p')`. -/
theorem compKernel_randomizedResponseKernel (p q p' q' : ℝ) :
    compKernel (randomizedResponseKernel p q) (randomizedResponseKernel p' q') =
      randomizedResponseKernel (p * (q' - p') + p') (q * (q' - p') + p') := by
  ext x y
  rw [compKernel_apply, Fintype.sum_bool]
  cases x <;> cases y <;> simp <;> ring

/-- Closure of the open order simplex $0 < p < q < 1$ under binary randomized-response
composition $(p, q) \star (p', q') = (p(q' - p') + p',\, q(q' - p') + p')$. -/
theorem randomizedResponseKernel_Ioo_closed {p q p' q' : ℝ}
    (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1)
    (hp'0 : 0 < p') (hp'q' : p' < q') (hq'1 : q' < 1) :
    0 < p * (q' - p') + p' ∧
      p * (q' - p') + p' < q * (q' - p') + p' ∧
      q * (q' - p') + p' < 1 := by
  have hdiff : 0 < q' - p' := sub_pos.mpr hp'q'
  have h1 : p * (q' - p') < q * (q' - p') := mul_lt_mul_of_pos_right hpq hdiff
  have h2 : q * (q' - p') < 1 * (q' - p') := mul_lt_mul_of_pos_right hq1 hdiff
  refine ⟨add_pos (mul_pos hp0 hdiff) hp'0, by linarith, by linarith⟩

/-- Identification of the identity element `randomizedResponseKernel 0 1` with `idKernel`. -/
lemma randomizedResponseKernel_zero_one :
    randomizedResponseKernel 0 1 = (idKernel : Bool → Bool → ℝ) := by
  ext x y
  cases x <;> cases y <;> simp [idKernel_eq_ite]

/-- Left unit law for the binary randomized-response composition monoid with identity
`randomizedResponseKernel 0 1`. -/
@[simp]
lemma compKernel_randomizedResponseKernel_id_left (p q : ℝ) :
    compKernel (randomizedResponseKernel 0 1) (randomizedResponseKernel p q) =
      randomizedResponseKernel p q := by
  rw [compKernel_randomizedResponseKernel]
  simp

/-- Right unit law for the binary randomized-response composition monoid with identity
`randomizedResponseKernel 0 1`. -/
@[simp]
lemma compKernel_randomizedResponseKernel_id_right (p q : ℝ) :
    compKernel (randomizedResponseKernel p q) (randomizedResponseKernel 0 1) =
      randomizedResponseKernel p q := by
  rw [compKernel_randomizedResponseKernel]
  simp

/-- Associativity of sequential composition on binary randomized-response kernels. -/
lemma compKernel_randomizedResponseKernel_assoc (p₁ q₁ p₂ q₂ p₃ q₃ : ℝ) :
    compKernel
        (compKernel (randomizedResponseKernel p₁ q₁) (randomizedResponseKernel p₂ q₂))
        (randomizedResponseKernel p₃ q₃) =
      compKernel (randomizedResponseKernel p₁ q₁)
        (compKernel (randomizedResponseKernel p₂ q₂) (randomizedResponseKernel p₃ q₃)) :=
  compKernel_assoc _ _ _

/-- Exact commutativity characterization for binary randomized-response kernels:
`compKernel (randomizedResponseKernel p' q') (randomizedResponseKernel p q)` equals
`compKernel (randomizedResponseKernel p q) (randomizedResponseKernel p' q')` if and only if
$p(1 - q') = p'(1 - q)$. -/
theorem compKernel_randomizedResponseKernel_comm_iff (p q p' q' : ℝ) :
    compKernel (randomizedResponseKernel p' q') (randomizedResponseKernel p q) =
      compKernel (randomizedResponseKernel p q) (randomizedResponseKernel p' q') ↔
      p * (1 - q') = p' * (1 - q) := by
  rw [compKernel_randomizedResponseKernel, compKernel_randomizedResponseKernel]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hft := congr_fun (congr_fun h false) true
    simp only [randomizedResponseKernel_false_true] at hft
    linarith
  · ext x y
    cases x <;> cases y <;> simp only [randomizedResponseKernel_true_true,
      randomizedResponseKernel_true_false, randomizedResponseKernel_false_true,
      randomizedResponseKernel_false_false] <;> linarith

/-- Commutativity of symmetric binary randomized-response kernels ($p = 1 - q$ and
$p' = 1 - q'$). -/
theorem compKernel_randomizedResponseKernel_comm_of_symm {p q p' q' : ℝ}
    (hp : p = 1 - q) (hp' : p' = 1 - q') :
    compKernel (randomizedResponseKernel p' q') (randomizedResponseKernel p q) =
      compKernel (randomizedResponseKernel p q) (randomizedResponseKernel p' q') := by
  rw [compKernel_randomizedResponseKernel_comm_iff, hp, hp']
  ring

/-- Sharp pure local differential privacy guarantee for asymmetric binary randomized response:
for $0 < p < q < 1$, `randomizedResponseKernel p q` is
$\max\bigl(\ln(q / p),\, \ln((1 - p) / (1 - q))\bigr)$-pure locally differentially private. -/
theorem isPureLocalDP_randomizedResponseKernel {p q : ℝ}
    (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    IsPureLocalDP (randomizedResponseKernel p q)
      (max (Real.log (q / p)) (Real.log ((1 - p) / (1 - q)))) := by
  rw [isPureLocalDP_iff_pointwise]
  set ε := max (Real.log (q / p)) (Real.log ((1 - p) / (1 - q)))
  have hq0 : 0 < q := hp0.trans hpq
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1p : 0 < 1 - p := sub_pos.mpr (hpq.trans hq1)
  have hε_nonneg : 0 ≤ ε :=
    le_trans (Real.log_pos ((one_lt_div hp0).mpr hpq)).le (le_max_left _ _)
  have h1_le_exp : 1 ≤ Real.exp ε := Real.one_le_exp hε_nonneg
  have hqp_le : q / p ≤ Real.exp ε := by
    rw [← Real.exp_log (div_pos hq0 hp0)]
    exact Real.exp_le_exp.mpr (le_max_left _ _)
  have h1pq_le : (1 - p) / (1 - q) ≤ Real.exp ε := by
    rw [← Real.exp_log (div_pos h1p h1q)]
    exact Real.exp_le_exp.mpr (le_max_right _ _)
  have hq_le : q ≤ Real.exp ε * p := by
    have hmul := mul_le_mul_of_nonneg_right hqp_le hp0.le
    rwa [div_mul_cancel₀ _ hp0.ne'] at hmul
  have h1p_le : 1 - p ≤ Real.exp ε * (1 - q) := by
    have hmul := mul_le_mul_of_nonneg_right h1pq_le h1q.le
    rwa [div_mul_cancel₀ _ h1q.ne'] at hmul
  intro x x' y
  cases x <;> cases x' <;> cases y <;>
    simp only [randomizedResponseKernel_true_true, randomizedResponseKernel_true_false,
      randomizedResponseKernel_false_true, randomizedResponseKernel_false_false]
  · exact le_mul_of_one_le_left h1p.le h1_le_exp
  · exact le_mul_of_one_le_left hp0.le h1_le_exp
  · exact h1p_le
  · exact hpq.le.trans (le_mul_of_one_le_left hq0.le h1_le_exp)
  · exact (sub_le_sub_left hpq.le 1).trans (le_mul_of_one_le_left h1p.le h1_le_exp)
  · exact hq_le
  · exact le_mul_of_one_le_left h1q.le h1_le_exp
  · exact le_mul_of_one_le_left hq0.le h1_le_exp

/-- Sharp pure local differential privacy guarantee for symmetric binary randomized response
(Warner's mechanism): for $0 < p < 1 / 2$, `randomizedResponseKernel p (1 - p)` is
$\ln((1 - p) / p)$-pure locally differentially private. -/
theorem isPureLocalDP_randomizedResponseKernel_symm {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    IsPureLocalDP (randomizedResponseKernel p (1 - p)) (Real.log ((1 - p) / p)) := by
  have hpq : p < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have h := isPureLocalDP_randomizedResponseKernel hp0 hpq hq1
  have hsub : 1 - (1 - p) = p := by ring
  rwa [hsub, max_self] at h

/-- Sharpness witness: for $0 < p < q < 1$, `randomizedResponseKernel p q` fails
$\varepsilon'$-pure local differential privacy for every
$\varepsilon' < \max\bigl(\ln(q / p),\, \ln((1 - p) / (1 - q))\bigr)$. -/
theorem not_isPureLocalDP_randomizedResponseKernel_of_lt {p q ε' : ℝ}
    (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1)
    (hlt : ε' < max (Real.log (q / p)) (Real.log ((1 - p) / (1 - q)))) :
    ¬ IsPureLocalDP (randomizedResponseKernel p q) ε' := by
  rw [isPureLocalDP_iff_pointwise]
  intro hLDP
  have hq0 : 0 < q := hp0.trans hpq
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1p : 0 < 1 - p := sub_pos.mpr (hpq.trans hq1)
  rcases lt_max_iff.mp hlt with hlt1 | hlt2
  · have hpt := hLDP (x := true) (x' := false) true
    simp only [randomizedResponseKernel_true_true, randomizedResponseKernel_false_true] at hpt
    have hdiv : q / p ≤ Real.exp ε' := (div_le_iff₀ hp0).mpr hpt
    have hlog : Real.log (q / p) ≤ ε' :=
      (Real.log_le_iff_le_exp (div_pos hq0 hp0)).mpr hdiv
    linarith
  · have hpt := hLDP (x := false) (x' := true) false
    simp only [randomizedResponseKernel_false_false, randomizedResponseKernel_true_false] at hpt
    have hdiv : (1 - p) / (1 - q) ≤ Real.exp ε' := (div_le_iff₀ h1q).mpr hpt
    have hlog : Real.log ((1 - p) / (1 - q)) ≤ ε' :=
      (Real.log_le_iff_le_exp (div_pos h1p h1q)).mpr hdiv
    linarith

/-- Non-vacuity witness: on `Bool`, symmetric randomized response with $p = 1 / 3$ and
$q = 2 / 3$ is an input-dependent discrete Markov kernel satisfying $(\ln 2, 0)$-local differential
privacy. -/
lemma exists_isLocalDP :
    ∃ (X Y : Type) (_ : Nontrivial X) (_ : Fintype Y) (_ : Nontrivial Y) (M : X → Y → ℝ),
      (∃ x₀ x₁ : X, M x₀ ≠ M x₁) ∧ IsDiscreteMarkovKernel M ∧
        IsLocalDP M (Real.log 2) 0 := by
  refine ⟨Bool, Bool, inferInstance, inferInstance, inferInstance,
    randomizedResponseKernel (1 / 3) (2 / 3), ⟨true, false, fun h ↦ ?_⟩,
    isDiscreteMarkovKernel_randomizedResponseKernel
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  · have hval := congr_fun h true
    simp only [randomizedResponseKernel_true_true, randomizedResponseKernel_false_true] at hval
    norm_num at hval
  · have hsymm := isPureLocalDP_randomizedResponseKernel_symm (p := 1 / 3)
      (by norm_num) (by norm_num)
    have hnorm : (1 - (1 / 3 : ℝ)) / (1 / 3) = 2 := by norm_num
    have hq : (1 - (1 / 3 : ℝ)) = 2 / 3 := by norm_num
    rw [hnorm, hq] at hsymm
    exact isPureLocalDP_iff.mp hsymm

/-- Sharpness witness: on `Bool`, for every $\varepsilon \in \mathbb{R}$ and $\delta < 1$, the
noiseless identity kernel `randomizedResponseKernel 0 1` is a discrete Markov kernel that is not
$(\varepsilon, \delta)$-locally differentially private. -/
lemma exists_not_isLocalDP (ε : ℝ) {δ : ℝ} (hδ : δ < 1) :
    ∃ (X Y : Type) (_ : Nontrivial X) (_ : Fintype Y) (_ : Nontrivial Y) (M : X → Y → ℝ),
      IsDiscreteMarkovKernel M ∧ ¬ IsLocalDP M ε δ := by
  refine ⟨Bool, Bool, inferInstance, inferInstance, inferInstance,
    randomizedResponseKernel 0 1,
    isDiscreteMarkovKernel_randomizedResponseKernel
      le_rfl zero_le_one zero_le_one le_rfl,
    fun hLDP ↦ ?_⟩
  have h := (isLocalDP_iff.mp hLDP) (x := true) (x' := false) ({true} : Finset Bool)
  simp only [Finset.sum_singleton, randomizedResponseKernel_true_true,
    randomizedResponseKernel_false_true, mul_zero, zero_add] at h
  linarith

end RandomizedResponseMonoid

end PaperLib.InformationTheory
