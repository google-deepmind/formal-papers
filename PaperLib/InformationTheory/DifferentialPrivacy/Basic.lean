module

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs

/-!
# Discrete Differential Privacy, Composition, and the Exponential Mechanism

This module establishes the algebraic closure laws of discrete Markov transition kernels, the
pointwise and monotonicity calculus of discrete differential privacy, post-processing invariance via
bounded test-function expectations, sequential and multi-step group privacy composition, and the
privacy and utility guarantees of the McSherry–Talwar exponential mechanism:

1. **Closure and algebraic laws of discrete Markov kernels**: `InformationTheory.idKernel` is a
   discrete Markov kernel (`InformationTheory.isDiscreteMarkovKernel_idKernel`), sequential
   composition `InformationTheory.compKernel` satisfies left and right unit laws
   (`InformationTheory.idKernel_compKernel`, `InformationTheory.compKernel_idKernel`) and
   associativity (`InformationTheory.compKernel_assoc`), and
   `InformationTheory.IsDiscreteMarkovKernel` is closed under sequential composition
   (`InformationTheory.IsDiscreteMarkovKernel.compKernel`) and independent products
   (`InformationTheory.IsDiscreteMarkovKernel.prodKernel`).
2. **Pointwise characterization, monotonicity, post-processing, and composition**: pointwise
   equivalence for pure differential privacy (`InformationTheory.isPureDP_iff_pointwise`),
   parameter monotonicity (`InformationTheory.IsApproxDP.mono`, `InformationTheory.IsPureDP.mono`,
   `InformationTheory.IsPureDP.isApproxDP`), bounded test-function expectation inequalities
   (`InformationTheory.IsApproxDP.sum_mul_le_of_mem_Icc`), post-processing invariance
   (`InformationTheory.IsApproxDP.compKernel_of_sum_finset_le_one`,
   `InformationTheory.IsPureDP.compKernel_of_sum_finset_le_one`,
   `InformationTheory.IsApproxDP.compKernel`, `InformationTheory.IsPureDP.compKernel`), pure and
   approximate independent composition (`InformationTheory.IsPureDP.prodKernel`,
   `InformationTheory.IsApproxDP.prodKernel`), and $k$-step group privacy along `AdjChain`s
   (`InformationTheory.IsPureDP.adjChain`, `InformationTheory.IsPureDP.of_adjChain`,
   `InformationTheory.IsPureDP.pointwise_of_adjChain`,
   `InformationTheory.IsPureDP.sum_le_of_chain`).
3. **McSherry–Talwar exponential mechanism privacy and utility**: partition function positivity
   (`InformationTheory.expMechanismZ_pos`) and nonnegativity
   (`InformationTheory.expMechanismZ_nonneg`), Markov kernel validity
   (`InformationTheory.expMechanism_isDiscreteMarkovKernel`), pure and approximate differential
   privacy (`InformationTheory.isPureDP_expMechanism`, `InformationTheory.isApproxDP_expMechanism`),
   optimal score characterization (`InformationTheory.le_optScore`,
   `InformationTheory.optScore_le_iff`, `InformationTheory.exists_eq_optScore`), and the suboptimal
   tail bound (`InformationTheory.expMechanism_suboptimalSet_sum_le`).

## Main declarations

- `InformationTheory.isDiscreteMarkovKernel_idKernel`, `InformationTheory.compKernel_idKernel`,
  `InformationTheory.idKernel_compKernel`, `InformationTheory.compKernel_assoc`,
  `InformationTheory.IsDiscreteMarkovKernel.compKernel`,
  `InformationTheory.IsDiscreteMarkovKernel.prodKernel`: unit laws, associativity, and Markov
  kernel closure under sequential and independent product composition.
- `InformationTheory.isPureDP_iff_pointwise`, `InformationTheory.IsPureDP.pointwise`,
  `InformationTheory.IsApproxDP.mono`, `InformationTheory.IsPureDP.mono`,
  `InformationTheory.IsPureDP.isApproxDP`: pointwise characterization of pure differential privacy
  and parameter monotonicity.
- `InformationTheory.IsApproxDP.sum_mul_le_of_mem_Icc`,
  `InformationTheory.IsApproxDP.compKernel_of_sum_finset_le_one`,
  `InformationTheory.IsPureDP.compKernel_of_sum_finset_le_one`,
  `InformationTheory.IsApproxDP.compKernel`, `InformationTheory.IsPureDP.compKernel`: bounded
  test-function expectation inequality and post-processing invariance of discrete differential
  privacy.
- `InformationTheory.IsPureDP.prodKernel`, `InformationTheory.IsApproxDP.prodKernel`,
  `InformationTheory.IsPureDP.adjChain`, `InformationTheory.IsPureDP.of_adjChain`,
  `InformationTheory.IsPureDP.pointwise_of_adjChain`,
  `InformationTheory.IsPureDP.sum_le_of_chain`: pure and approximate independent composition and
  $k$-step group privacy along adjacency chains.
- `InformationTheory.expMechanismZ_pos`, `InformationTheory.expMechanism_isDiscreteMarkovKernel`,
  `InformationTheory.isPureDP_expMechanism`, `InformationTheory.isApproxDP_expMechanism`,
  `InformationTheory.optScore_le_iff`, `InformationTheory.expMechanism_suboptimalSet_sum_le`:
  positivity, Markov kernel validity, $\varepsilon$-pure differential privacy, optimal score
  supremum characterization, and utility tail bound for the McSherry–Talwar exponential mechanism.

## References

* Ziqi Zhou, Onur Günlü, Rafael G. L. D'Oliveira, Muriel Médard, Parastoo Sadeghi, et al.,
  *Rainbow Differential Privacy*, arXiv:2202.03974 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace InformationTheory

open ProbabilityTheory

section MarkovKernelClosure

variable {D Y Z W : Type*}

/-- The identity kernel `idKernel` on a finite space $Y$ is a discrete Markov transition kernel. -/
theorem isDiscreteMarkovKernel_idKernel [Fintype Y] :
    IsDiscreteMarkovKernel (idKernel : Y → Y → ℝ) := by
  classical
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun y y' ↦ ?_, fun y ↦ ?_⟩
  · rw [idKernel_eq_ite]
    split_ifs <;> norm_num
  · simp only [idKernel_eq_ite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Pointwise right-unit law for `compKernel` with `idKernel` applied to $(x, y)$. -/
@[grind =]
lemma compKernel_idKernel_apply [Fintype Y] (M : D → Y → ℝ) (x : D) (y : Y) :
    compKernel M idKernel x y = M x y := by
  classical
  simp only [compKernel_apply, idKernel_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Right-unit law for sequential kernel composition `compKernel` with `idKernel`. -/
@[simp, grind =]
lemma compKernel_idKernel [Fintype Y] (M : D → Y → ℝ) :
    compKernel M idKernel = M := by
  ext x y
  exact compKernel_idKernel_apply M x y

/-- Pointwise left-unit law for `compKernel` with `idKernel` applied to $(y, z)$. -/
@[grind =]
lemma idKernel_compKernel_apply [Fintype Y] (K : Y → Z → ℝ) (y : Y) (z : Z) :
    compKernel idKernel K y z = K y z := by
  classical
  simp only [compKernel_apply, idKernel_eq_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Left-unit law for sequential kernel composition `compKernel` with `idKernel`. -/
@[simp, grind =]
lemma idKernel_compKernel [Fintype Y] (K : Y → Z → ℝ) :
    compKernel idKernel K = K := by
  ext y z
  exact idKernel_compKernel_apply K y z

/-- Associativity of sequential kernel composition `compKernel`. -/
lemma compKernel_assoc [Fintype Y] [Fintype Z] (M : D → Y → ℝ) (K₁ : Y → Z → ℝ) (K₂ : Z → W → ℝ) :
    compKernel (compKernel M K₁) K₂ = compKernel M (compKernel K₁ K₂) := by
  ext x w
  simp only [compKernel_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring

/-- Sequential composition of two discrete Markov kernels is a discrete Markov kernel. -/
theorem IsDiscreteMarkovKernel.compKernel [Fintype Y] [Fintype Z] {M : D → Y → ℝ} {K : Y → Z → ℝ}
    (hM : IsDiscreteMarkovKernel M) (hK : IsDiscreteMarkovKernel K) :
    IsDiscreteMarkovKernel (compKernel M K) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x z ↦ ?_, fun x ↦ ?_⟩
  · rw [compKernel_apply]
    exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hM.nonneg x y) (hK.nonneg y z)
  · simp only [compKernel_apply]
    rw [Finset.sum_comm]
    calc
      ∑ y : Y, ∑ z : Z, M x y * K y z = ∑ y : Y, M x y * (∑ z : Z, K y z) :=
        Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum Finset.univ (K y) (M x y)).symm
      _ = ∑ y : Y, M x y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hK.sum_eq_one y, mul_one]
      _ = 1 := hM.sum_eq_one x

/-- Independent product of two discrete Markov kernels is a discrete Markov kernel. -/
theorem IsDiscreteMarkovKernel.prodKernel [Fintype Y] [Fintype Z] {M₁ : D → Y → ℝ} {M₂ : D → Z → ℝ}
    (hM₁ : IsDiscreteMarkovKernel M₁) (hM₂ : IsDiscreteMarkovKernel M₂) :
    IsDiscreteMarkovKernel (prodKernel M₁ M₂) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x p ↦ ?_, fun x ↦ ?_⟩
  · rw [prodKernel_apply]
    exact mul_nonneg (hM₁.nonneg x p.1) (hM₂.nonneg x p.2)
  · simp only [prodKernel_apply]
    rw [Fintype.sum_prod_type]
    calc
      ∑ y : Y, ∑ z : Z, M₁ x y * M₂ x z = ∑ y : Y, M₁ x y * (∑ z : Z, M₂ x z) :=
        Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum Finset.univ (M₂ x) (M₁ x y)).symm
      _ = ∑ y : Y, M₁ x y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hM₂.sum_eq_one x, mul_one]
      _ = 1 := hM₁.sum_eq_one x

example :
    IsDiscreteMarkovKernel
      (compKernel (fun x y : Bool ↦ if x = y then 3 / 4 else 1 / 4)
        (fun y z : Bool ↦ if y = z then 2 / 3 else 1 / 3)) := by
  refine IsDiscreteMarkovKernel.compKernel ?_ ?_
  · rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x y ↦ by cases x <;> cases y <;> norm_num, fun x ↦ ?_⟩
    cases x <;> (simp; norm_num)
  · rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun y z ↦ by cases y <;> cases z <;> norm_num, fun y ↦ ?_⟩
    cases y <;> (simp; norm_num)

end MarkovKernelClosure

section DiscreteDPTheorems

variable {D Y Z : Type*}

/-- Pointwise characterization of $\varepsilon$-pure differential privacy: `IsPureDP Adj M ε` holds
if and only if $M(x, y) \le e^\varepsilon M(x', y)$ for all adjacent $x, x' \in D$ and outcomes
$y \in Y$. -/
theorem isPureDP_iff_pointwise (Adj : D → D → Prop) (M : D → Y → ℝ) (ε : ℝ) :
    IsPureDP Adj M ε ↔ ∀ ⦃x x' : D⦄, Adj x x' → ∀ y : Y, M x y ≤ Real.exp ε * M x' y := by
  rw [isPureDP_iff, isApproxDP_iff]
  refine ⟨fun h x x' hx y ↦ ?_, fun h x x' hx S ↦ ?_⟩
  · simpa using h hx {y}
  · rw [add_zero, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ ↦ h hx y

/-- Pointwise inequality $M(x, y) \le e^\varepsilon M(x', y)$ extracted from $\varepsilon$-pure
differential privacy on adjacent datasets $\mathrm{Adj}(x, x')$. -/
lemma IsPureDP.pointwise {Adj : D → D → Prop} {M : D → Y → ℝ} {ε : ℝ}
    (hM : IsPureDP Adj M ε) {x x' : D} (hx : Adj x x') (y : Y) :
    M x y ≤ Real.exp ε * M x' y :=
  (isPureDP_iff_pointwise Adj M ε).mp hM hx y

/-- Monotonicity of `IsApproxDP` in the privacy parameters $\varepsilon$ and $\delta$ for a
nonnegative mechanism. -/
lemma IsApproxDP.mono {Adj : D → D → Prop} {M : D → Y → ℝ} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hM : IsApproxDP Adj M ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂)
    (hnonneg : ∀ x y, 0 ≤ M x y) :
    IsApproxDP Adj M ε₂ δ₂ := by
  rw [isApproxDP_iff] at hM ⊢
  intro x x' hx S
  have hS : 0 ≤ ∑ y ∈ S, M x' y := Finset.sum_nonneg fun y _ ↦ hnonneg x' y
  have hexp : Real.exp ε₁ ≤ Real.exp ε₂ := Real.exp_le_exp.mpr hε
  calc
    ∑ y ∈ S, M x y ≤ Real.exp ε₁ * (∑ y ∈ S, M x' y) + δ₁ := hM hx S
    _ ≤ Real.exp ε₂ * (∑ y ∈ S, M x' y) + δ₂ :=
      add_le_add (mul_le_mul_of_nonneg_right hexp hS) hδ

/-- Monotonicity of `IsPureDP` in the privacy parameter $\varepsilon$ for a nonnegative
mechanism. -/
lemma IsPureDP.mono {Adj : D → D → Prop} {M : D → Y → ℝ} {ε₁ ε₂ : ℝ}
    (hM : IsPureDP Adj M ε₁) (hε : ε₁ ≤ ε₂) (hnonneg : ∀ x y, 0 ≤ M x y) :
    IsPureDP Adj M ε₂ := by
  rw [isPureDP_iff] at hM ⊢
  exact hM.mono hε le_rfl hnonneg

/-- Every $\varepsilon$-pure differentially private mechanism is $(\varepsilon, \delta)$-DP for any
$\delta \ge 0$, without sign restrictions on $M$. -/
lemma IsPureDP.isApproxDP {Adj : D → D → Prop} {M : D → Y → ℝ} {ε δ : ℝ}
    (hM : IsPureDP Adj M ε) (hδ : 0 ≤ δ) :
    IsApproxDP Adj M ε δ := by
  rw [isPureDP_iff, isApproxDP_iff] at hM
  rw [isApproxDP_iff]
  intro x x' hx S
  linarith [hM hx S]

/-- Any dataset-independent mechanism $M(x, y) = P(y)$ is $0$-pure differentially private. -/
lemma isPureDP_const (Adj : D → D → Prop) (P : Y → ℝ) :
    IsPureDP Adj (fun _ ↦ P) 0 := by
  rw [isPureDP_iff_pointwise]
  intro _ _ _ y
  simp

/-- On `Bool` with inequality adjacency $x \ne x'$, the binary randomized-response mechanism
$M(x, y) = \frac{2}{3}\mathbf{1}_{x = y} + \frac{1}{3}\mathbf{1}_{x \ne y}$ satisfies
$(\ln 2, 0)$-approximate differential privacy. -/
lemma isApproxDP_randomizedResponse_bool :
    IsApproxDP (fun x x' : Bool ↦ x ≠ x')
      (fun x y : Bool ↦ if x = y then (2 / 3 : ℝ) else 1 / 3) (Real.log 2) 0 := by
  rw [← isPureDP_iff, isPureDP_iff_pointwise]
  intro x x' _ y
  rw [Real.exp_log (by norm_num)]
  cases x <;> cases x' <;> cases y <;> norm_num

/-- Non-tautology witness: on `Bool` under inequality adjacency $x \ne x'$, the deterministic
indicator mechanism $M(x, y) = \mathbf{1}_{x = y}$ is not $(0, 0)$-differentially private. -/
lemma not_isApproxDP_indicator_zero :
    ¬ IsApproxDP (fun x x' : Bool ↦ x ≠ x') (fun x y : Bool ↦ if x = y then 1 else 0) 0 0 := by
  rw [isApproxDP_iff]
  intro hDP
  have h := hDP (x := true) (x' := false) (by decide) {true}
  norm_num at h

/-- Bounded test-function expectation inequality for $(\varepsilon, \delta)$-differential privacy:
for adjacent datasets $\mathrm{Adj}(x, x')$ and any $g : Y \to \mathbb{R}$ taking values in
$[0, 1]$, $\sum_{y \in Y} M(x, y) g(y) \le e^\varepsilon \sum_{y \in Y} M(x', y) g(y) + \delta$. -/
theorem IsApproxDP.sum_mul_le_of_mem_Icc [Fintype Y] {Adj : D → D → Prop} {M : D → Y → ℝ}
    {ε δ : ℝ} (hM : IsApproxDP Adj M ε δ) {x x' : D} (hx : Adj x x') {g : Y → ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) :
    ∑ y : Y, M x y * g y ≤ Real.exp ε * (∑ y : Y, M x' y * g y) + δ := by
  classical
  rw [isApproxDP_iff] at hM
  let Spos : Finset Y := Finset.univ.filter fun y ↦ Real.exp ε * M x' y < M x y
  have hpoint : ∀ y : Y,
      (M x y - Real.exp ε * M x' y) * g y ≤
        if y ∈ Spos then M x y - Real.exp ε * M x' y else 0 := by
    intro y
    by_cases hy : y ∈ Spos
    · simp only [hy, ↓reduceIte]
      have hpos : 0 < M x y - Real.exp ε * M x' y := by
        simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        linarith
      nlinarith [hg1 y]
    · simp only [hy, ↓reduceIte]
      have hnonpos : M x y - Real.exp ε * M x' y ≤ 0 := by
        simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg hnonpos (hg0 y)
  have hsum :
      ∑ y : Y, (M x y - Real.exp ε * M x' y) * g y ≤
        ∑ y ∈ Spos, (M x y - Real.exp ε * M x' y) := by
    calc
      ∑ y : Y, (M x y - Real.exp ε * M x' y) * g y ≤
          ∑ y : Y, (if y ∈ Spos then M x y - Real.exp ε * M x' y else 0) :=
        Finset.sum_le_sum fun y _ ↦ hpoint y
      _ = ∑ y ∈ Spos, (M x y - Real.exp ε * M x' y) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hSpos : ∑ y ∈ Spos, M x y ≤ Real.exp ε * (∑ y ∈ Spos, M x' y) + δ := hM hx Spos
  have hSpos_sub : ∑ y ∈ Spos, (M x y - Real.exp ε * M x' y) ≤ δ := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hExpand :
      ∑ y : Y, (M x y - Real.exp ε * M x' y) * g y =
        (∑ y : Y, M x y * g y) - Real.exp ε * (∑ y : Y, M x' y * g y) := by
    calc
      ∑ y : Y, (M x y - Real.exp ε * M x' y) * g y =
          ∑ y : Y, (M x y * g y - Real.exp ε * (M x' y * g y)) :=
        Finset.sum_congr rfl fun y _ ↦ by ring
      _ = (∑ y : Y, M x y * g y) - Real.exp ε * (∑ y : Y, M x' y * g y) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- Post-processing invariance of approximate differential privacy under a sub-Markovian kernel into
an arbitrary outcome type $Z$: if $M : D \to Y \to \mathbb{R}$ is $(\varepsilon, \delta)$-DP on
finite $Y$ and $K : Y \to Z \to \mathbb{R}$ satisfies $K(y, z) \ge 0$ and $\sum_{z \in T} K(y, z)
\le 1$ for every finite $T \subseteq Z$, then `compKernel M K` is $(\varepsilon, \delta)$-DP. -/
theorem IsApproxDP.compKernel_of_sum_finset_le_one [Fintype Y] {Adj : D → D → Prop}
    {M : D → Y → ℝ} {K : Y → Z → ℝ} {ε δ : ℝ} (hM : IsApproxDP Adj M ε δ)
    (hK₀ : ∀ y z, 0 ≤ K y z) (hK₁ : ∀ y (T : Finset Z), ∑ z ∈ T, K y z ≤ 1) :
    IsApproxDP Adj (InformationTheory.compKernel M K) ε δ := by
  rw [isApproxDP_iff]
  intro x x' hx T
  let g : Y → ℝ := fun y ↦ ∑ z ∈ T, K y z
  have hg0 : ∀ y, 0 ≤ g y := fun y ↦ Finset.sum_nonneg fun z _ ↦ hK₀ y z
  have hg1 : ∀ y, g y ≤ 1 := fun y ↦ hK₁ y T
  have hSwap : ∀ w : D, ∑ z ∈ T, ∑ y : Y, M w y * K y z = ∑ y : Y, M w y * g y := by
    intro w
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum T (K y) (M w y)).symm
  simp only [compKernel_apply]
  rw [hSwap x, hSwap x']
  exact hM.sum_mul_le_of_mem_Icc hx hg0 hg1

/-- Post-processing invariance of $\varepsilon$-pure differential privacy under a sub-Markovian
kernel $K : Y \to Z \to \mathbb{R}$ into an arbitrary outcome type $Z$ satisfying $K(y, z) \ge 0$
and $\sum_{z \in T} K(y, z) \le 1$ for every finite $T \subseteq Z$. -/
theorem IsPureDP.compKernel_of_sum_finset_le_one [Fintype Y] {Adj : D → D → Prop}
    {M : D → Y → ℝ} {K : Y → Z → ℝ} {ε : ℝ} (hM : IsPureDP Adj M ε)
    (hK₀ : ∀ y z, 0 ≤ K y z) (hK₁ : ∀ y (T : Finset Z), ∑ z ∈ T, K y z ≤ 1) :
    IsPureDP Adj (InformationTheory.compKernel M K) ε := by
  rw [isPureDP_iff] at hM ⊢
  exact hM.compKernel_of_sum_finset_le_one hK₀ hK₁

/-- Post-processing invariance of approximate differential privacy: if $M : D \to Y \to \mathbb{R}$
is $(\varepsilon, \delta)$-differentially private and $K : Y \to Z \to \mathbb{R}$ is a discrete
Markov kernel, then `compKernel M K` is $(\varepsilon, \delta)$-differentially private. -/
theorem IsApproxDP.compKernel [Fintype Y] [Fintype Z] {Adj : D → D → Prop} {M : D → Y → ℝ}
    {K : Y → Z → ℝ} {ε δ : ℝ} (hM : IsApproxDP Adj M ε δ) (hK : IsDiscreteMarkovKernel K) :
    IsApproxDP Adj (compKernel M K) ε δ :=
  hM.compKernel_of_sum_finset_le_one hK.nonneg hK.sum_finset_le_one

/-- Post-processing invariance of $\varepsilon$-pure differential privacy under any discrete Markov
kernel $K : Y \to Z \to \mathbb{R}$. -/
theorem IsPureDP.compKernel [Fintype Y] [Fintype Z] {Adj : D → D → Prop} {M : D → Y → ℝ}
    {K : Y → Z → ℝ} {ε : ℝ} (hM : IsPureDP Adj M ε) (hK : IsDiscreteMarkovKernel K) :
    IsPureDP Adj (compKernel M K) ε :=
  hM.compKernel_of_sum_finset_le_one hK.nonneg hK.sum_finset_le_one

/-- Independent composition for pure differential privacy: if $M_1 : D \to Y \to \mathbb{R}$ is
$\varepsilon_1$-pure DP, $M_2 : D \to Z \to \mathbb{R}$ is $\varepsilon_2$-pure DP, and both take
nonnegative values, then `prodKernel M₁ M₂` is $(\varepsilon_1 + \varepsilon_2)$-pure DP. -/
theorem IsPureDP.prodKernel {Adj : D → D → Prop} {M₁ : D → Y → ℝ} {M₂ : D → Z → ℝ}
    {ε₁ ε₂ : ℝ} (hM₁ : IsPureDP Adj M₁ ε₁) (hM₂ : IsPureDP Adj M₂ ε₂)
    (h₁ : ∀ x y, 0 ≤ M₁ x y) (h₂ : ∀ x z, 0 ≤ M₂ x z) :
    IsPureDP Adj (prodKernel M₁ M₂) (ε₁ + ε₂) := by
  rw [isPureDP_iff_pointwise]
  intro x x' hx p
  simp only [prodKernel_apply]
  have hp₁ := hM₁.pointwise hx p.1
  have hp₂ := hM₂.pointwise hx p.2
  calc
    M₁ x p.1 * M₂ x p.2 ≤ (Real.exp ε₁ * M₁ x' p.1) * (Real.exp ε₂ * M₂ x' p.2) :=
      mul_le_mul hp₁ hp₂ (h₂ x p.2) (mul_nonneg (Real.exp_nonneg ε₁) (h₁ x' p.1))
    _ = Real.exp (ε₁ + ε₂) * (M₁ x' p.1 * M₂ x' p.2) := by
      rw [Real.exp_add]
      ring

/-- Fiber decomposition of the sum of `prodKernel M₁ M₂ x` over a finite event
$S \subseteq Y \times Z$ into iterated sums over $y \in Y$ and $\{z \in Z \mid (y, z) \in S\}$
under `[DecidableEq Y] [DecidableEq Z]`. -/
lemma sum_prodKernel_eq_sum_fiber [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]
    (M₁ : D → Y → ℝ) (M₂ : D → Z → ℝ) (x : D) (S : Finset (Y × Z)) :
    ∑ p ∈ S, prodKernel M₁ M₂ x p =
      ∑ y : Y, M₁ x y * (∑ z ∈ Finset.univ.filter (fun z ↦ (y, z) ∈ S), M₂ x z) := by
  calc
    ∑ p ∈ S, prodKernel M₁ M₂ x p =
        ∑ p : Y × Z, if p ∈ S then M₁ x p.1 * M₂ x p.2 else 0 := by
      simp_rw [prodKernel_apply]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ y : Y, ∑ z : Z, if (y, z) ∈ S then M₁ x y * M₂ x z else 0 := Fintype.sum_prod_type _
    _ = ∑ y : Y, M₁ x y * (∑ z ∈ Finset.univ.filter (fun z ↦ (y, z) ∈ S), M₂ x z) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_filter]

/-- Independent composition for approximate differential privacy: if $M_1$ is an
$(\varepsilon_1, \delta_1)$-DP discrete Markov kernel and $M_2$ is an
$(\varepsilon_2, \delta_2)$-DP discrete Markov kernel, then `prodKernel M₁ M₂` is
$(\varepsilon_1 + \varepsilon_2, \delta_1 + \delta_2)$-differentially private. -/
theorem IsApproxDP.prodKernel [Fintype Y] [Fintype Z] {Adj : D → D → Prop}
    {M₁ : D → Y → ℝ} {M₂ : D → Z → ℝ} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hM₁ : IsApproxDP Adj M₁ ε₁ δ₁) (hM₂ : IsApproxDP Adj M₂ ε₂ δ₂)
    (hK₁ : IsDiscreteMarkovKernel M₁) (hK₂ : IsDiscreteMarkovKernel M₂) :
    IsApproxDP Adj (prodKernel M₁ M₂) (ε₁ + ε₂) (δ₁ + δ₂) := by
  classical
  have hM₂_iff := isApproxDP_iff.mp hM₂
  rw [isApproxDP_iff]
  intro x x' hx S
  have hδ₂ : 0 ≤ δ₂ := by simpa using hM₂_iff hx ∅
  let Sy : Y → Finset Z := fun y ↦ Finset.univ.filter fun z ↦ (y, z) ∈ S
  let a : Y → ℝ := fun y ↦ ∑ z ∈ Sy y, M₂ x z
  let b : Y → ℝ := fun y ↦ ∑ z ∈ Sy y, M₂ x' z
  let g : Y → ℝ := fun y ↦ min 1 (Real.exp ε₂ * b y)
  have hb0 : ∀ y, 0 ≤ b y := fun y ↦ hK₂.sum_finset_nonneg x' (Sy y)
  have hg0 : ∀ y, 0 ≤ g y := fun y ↦
    le_min zero_le_one (mul_nonneg (Real.exp_nonneg ε₂) (hb0 y))
  have hg1 : ∀ y, g y ≤ 1 := fun y ↦ min_le_left 1 (Real.exp ε₂ * b y)
  have hag : ∀ y, a y ≤ g y + δ₂ := by
    intro y
    have ha1 : a y ≤ 1 + δ₂ := by linarith [hK₂.sum_finset_le_one x (Sy y)]
    have ha2 : a y ≤ Real.exp ε₂ * b y + δ₂ := hM₂_iff hx (Sy y)
    have hsub : a y - δ₂ ≤ min 1 (Real.exp ε₂ * b y) := le_min (by linarith) (by linarith)
    linarith
  have hStep1 : ∑ y : Y, M₁ x y * a y ≤ (∑ y : Y, M₁ x y * g y) + δ₂ := by
    calc
      ∑ y : Y, M₁ x y * a y ≤ ∑ y : Y, M₁ x y * (g y + δ₂) :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hag y) (hK₁.nonneg x y)
      _ = ∑ y : Y, (M₁ x y * g y + M₁ x y * δ₂) :=
        Finset.sum_congr rfl fun y _ ↦ mul_add (M₁ x y) (g y) δ₂
      _ = (∑ y : Y, M₁ x y * g y) + (∑ y : Y, M₁ x y) * δ₂ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ y : Y, M₁ x y * g y) + δ₂ := by rw [hK₁.sum_eq_one x, one_mul]
  have hStep2 : ∑ y : Y, M₁ x y * g y ≤ Real.exp ε₁ * (∑ y : Y, M₁ x' y * g y) + δ₁ :=
    hM₁.sum_mul_le_of_mem_Icc hx hg0 hg1
  have hStep3 : ∑ y : Y, M₁ x' y * g y ≤ Real.exp ε₂ * (∑ y : Y, M₁ x' y * b y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hgb : g y ≤ Real.exp ε₂ * b y := min_le_right 1 (Real.exp ε₂ * b y)
    calc
      M₁ x' y * g y ≤ M₁ x' y * (Real.exp ε₂ * b y) :=
        mul_le_mul_of_nonneg_left hgb (hK₁.nonneg x' y)
      _ = Real.exp ε₂ * (M₁ x' y * b y) := by ring
  have hStep3' :
      Real.exp ε₁ * (∑ y : Y, M₁ x' y * g y) ≤
        Real.exp (ε₁ + ε₂) * (∑ y : Y, M₁ x' y * b y) := by
    calc
      Real.exp ε₁ * (∑ y : Y, M₁ x' y * g y) ≤
          Real.exp ε₁ * (Real.exp ε₂ * (∑ y : Y, M₁ x' y * b y)) :=
        mul_le_mul_of_nonneg_left hStep3 (Real.exp_nonneg ε₁)
      _ = Real.exp (ε₁ + ε₂) * (∑ y : Y, M₁ x' y * b y) := by rw [Real.exp_add, mul_assoc]
  rw [sum_prodKernel_eq_sum_fiber M₁ M₂ x S, sum_prodKernel_eq_sum_fiber M₁ M₂ x' S]
  linarith

/-- Group privacy along a $k$-step `AdjChain`: if $M : D \to Y \to \mathbb{R}$ is $\varepsilon$-pure
differentially private and `AdjChain Adj k x₀ xₖ`, then
$\sum_{y \in S} M(x_0, y) \le e^{k \varepsilon} \sum_{y \in S} M(x_k, y)$ for every finite
$S \subseteq Y$. -/
theorem IsPureDP.adjChain {Adj : D → D → Prop} {M : D → Y → ℝ} {ε : ℝ}
    (hM : IsPureDP Adj M ε) {k : ℕ} {x₀ xₖ : D} (h : AdjChain Adj k x₀ xₖ) (S : Finset Y) :
    ∑ y ∈ S, M x₀ y ≤ Real.exp ((k : ℝ) * ε) * (∑ y ∈ S, M xₖ y) := by
  have hM_iff := isApproxDP_iff.mp (isPureDP_iff.mp hM)
  induction h with
  | zero x => simp
  | @succ k x₀ xₖ x' _ hstep ih =>
    have hLast : ∑ y ∈ S, M xₖ y ≤ Real.exp ε * (∑ y ∈ S, M x' y) := by
      simpa using hM_iff hstep S
    calc
      ∑ y ∈ S, M x₀ y ≤ Real.exp ((k : ℝ) * ε) * (∑ y ∈ S, M xₖ y) := ih
      _ ≤ Real.exp ((k : ℝ) * ε) * (Real.exp ε * (∑ y ∈ S, M x' y)) :=
        mul_le_mul_of_nonneg_left hLast (Real.exp_nonneg _)
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * ε) * (∑ y ∈ S, M x' y) := by
        rw [← mul_assoc, ← Real.exp_add]
        push_cast
        ring_nf

/-- $k$-step group privacy packaged as `IsPureDP` with respect to `AdjChain Adj k`. -/
theorem IsPureDP.of_adjChain {Adj : D → D → Prop} {M : D → Y → ℝ} {ε : ℝ}
    (hM : IsPureDP Adj M ε) (k : ℕ) :
    IsPureDP (AdjChain Adj k) M ((k : ℝ) * ε) := by
  rw [isPureDP_iff, isApproxDP_iff]
  intro x₀ xₖ hchain S
  simpa using hM.adjChain hchain S

/-- Pointwise $k$-step group privacy bound along an `AdjChain`. -/
lemma IsPureDP.pointwise_of_adjChain {Adj : D → D → Prop} {M : D → Y → ℝ} {ε : ℝ}
    (hM : IsPureDP Adj M ε) {k : ℕ} {x₀ xₖ : D} (h : AdjChain Adj k x₀ xₖ) (y : Y) :
    M x₀ y ≤ Real.exp ((k : ℝ) * ε) * M xₖ y :=
  (hM.of_adjChain k).pointwise h y

/-- Group privacy along an indexed sequence of adjacent datasets: if $M : D \to Y \to \mathbb{R}$ is
$\varepsilon$-pure DP and $\mathrm{Adj}(x_i, x_{i + 1})$ for all $i < k$, then
$\sum_{y \in S} M(x_0, y) \le e^{k \varepsilon} \sum_{y \in S} M(x_k, y)$ for every finite
$S \subseteq Y$. -/
theorem IsPureDP.sum_le_of_chain {Adj : D → D → Prop} {M : D → Y → ℝ} {ε : ℝ}
    (hM : IsPureDP Adj M ε) {k : ℕ} {x : ℕ → D}
    (hchain : ∀ i < k, Adj (x i) (x (i + 1))) (S : Finset Y) :
    ∑ y ∈ S, M (x 0) y ≤ Real.exp ((k : ℝ) * ε) * (∑ y ∈ S, M (x k) y) :=
  hM.adjChain (adjChain_of_chain hchain) S

example :
    IsPureDP (fun x x' : Bool ↦ x ≠ x')
      (compKernel (fun x y : Bool ↦ if x = y then 2 / 3 else 1 / 3)
        (fun y z : Bool ↦ if y = z then 3 / 4 else 1 / 4))
      (Real.log 2) := by
  refine IsPureDP.compKernel ?_ ?_
  · rw [isPureDP_iff_pointwise]
    intro x x' _ y
    rw [Real.exp_log (by norm_num)]
    cases x <;> cases x' <;> cases y <;> norm_num
  · rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun y z ↦ by cases y <;> cases z <;> norm_num, fun y ↦ ?_⟩
    cases y <;> (simp; norm_num)

end DiscreteDPTheorems

section ExponentialMechanismTheorems

variable {D Y : Type*}

/-- Sensitivity bound on the Gibbs weight of the exponential mechanism: if $q$ has sensitivity
$\Delta > 0$ and $\varepsilon \ge 0$, then for adjacent $\mathrm{Adj}(x, x')$ and any $y \in Y$,
$\exp(\varepsilon q(x, y) / (2 \Delta)) \le e^{\varepsilon / 2}
\exp(\varepsilon q(x', y) / (2 \Delta))$. -/
lemma exp_score_le_of_hasSensitivity {Adj : D → D → Prop} {q : D → Y → ℝ} {Δ ε : ℝ}
    (hq : HasSensitivity Adj q Δ) (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    {x x' : D} (hx : Adj x x') (y : Y) :
    Real.exp (ε * q x y / (2 * Δ)) ≤
      Real.exp (ε / 2) * Real.exp (ε * q x' y / (2 * Δ)) := by
  rw [hasSensitivity_iff] at hq
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hdiff : q x y - q x' y ≤ Δ := (abs_le.mp (hq hx y)).2
  have hmul : ε * (q x y - q x' y) ≤ ε * Δ := mul_le_mul_of_nonneg_left hdiff hε
  have hdiv : ε * (q x y - q x' y) / (2 * Δ) ≤ ε * Δ / (2 * Δ) :=
    div_le_div_of_nonneg_right hmul (by positivity)
  have hsub :
      ε * q x y / (2 * Δ) - ε * q x' y / (2 * Δ) = ε * (q x y - q x' y) / (2 * Δ) := by ring
  have hcancel : ε * Δ / (2 * Δ) = ε / 2 := by
    have hΔne : Δ ≠ 0 := ne_of_gt hΔ
    field_simp
  linarith

/-- On a nonempty finite candidate space $Y$, the partition function `expMechanismZ q Δ ε x` is
strictly positive. -/
theorem expMechanismZ_pos [Fintype Y] [Nonempty Y] (q : D → Y → ℝ) (Δ ε : ℝ) (x : D) :
    0 < expMechanismZ q Δ ε x := by
  rw [expMechanismZ_apply]
  exact Finset.sum_pos (fun y' _ ↦ Real.exp_pos (ε * q x y' / (2 * Δ))) Finset.univ_nonempty

/-- The partition function `expMechanismZ q Δ ε x` is nonnegative on any finite candidate space
$Y$. -/
lemma expMechanismZ_nonneg [Fintype Y] (q : D → Y → ℝ) (Δ ε : ℝ) (x : D) :
    0 ≤ expMechanismZ q Δ ε x := by
  rw [expMechanismZ_apply]
  exact Finset.sum_nonneg fun y' _ ↦ Real.exp_nonneg (ε * q x y' / (2 * Δ))

/-- On a nonempty finite candidate space $Y$, the McSherry–Talwar exponential mechanism is a
discrete Markov transition kernel. -/
theorem expMechanism_isDiscreteMarkovKernel [Fintype Y] [Nonempty Y] (q : D → Y → ℝ) (Δ ε : ℝ) :
    IsDiscreteMarkovKernel (expMechanism q Δ ε) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [expMechanism_apply]
    exact div_nonneg (Real.exp_nonneg _) (expMechanismZ_nonneg q Δ ε x)
  · have hZ : 0 < expMechanismZ q Δ ε x := expMechanismZ_pos q Δ ε x
    simp_rw [expMechanism_apply, ← Finset.sum_div, ← expMechanismZ_apply]
    exact div_self (ne_of_gt hZ)

/-- Sensitivity bound on the partition function `expMechanismZ`: if $q$ has sensitivity $\Delta > 0$
and $\varepsilon \ge 0$, then $Z(x') \le e^{\varepsilon / 2} Z(x)$ for adjacent
$\mathrm{Adj}(x, x')$. -/
lemma expMechanismZ_le_of_hasSensitivity [Fintype Y] {Adj : D → D → Prop} {q : D → Y → ℝ}
    {Δ ε : ℝ} (hq : HasSensitivity Adj q Δ) (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    {x x' : D} (hx : Adj x x') :
    expMechanismZ q Δ ε x' ≤ Real.exp (ε / 2) * expMechanismZ q Δ ε x := by
  have hq_symm : HasSensitivity (fun a b ↦ Adj b a) q Δ := by
    rw [hasSensitivity_iff] at hq ⊢
    intro a b hab y
    rw [abs_sub_comm]
    exact hq hab y
  simp only [expMechanismZ_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ ↦ exp_score_le_of_hasSensitivity hq_symm hΔ hε hx y

/-- McSherry–Talwar exponential mechanism privacy: if $q : D \to Y \to \mathbb{R}$ has sensitivity
$\Delta > 0$ and $\varepsilon \ge 0$, then `expMechanism q Δ ε` is $\varepsilon$-pure differentially
private. -/
theorem isPureDP_expMechanism [Fintype Y] {Adj : D → D → Prop} {q : D → Y → ℝ} {Δ ε : ℝ}
    (hq : HasSensitivity Adj q Δ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    IsPureDP Adj (expMechanism q Δ ε) ε := by
  rw [isPureDP_iff_pointwise]
  intro x x' hx y
  have : Nonempty Y := ⟨y⟩
  have hZx : 0 < expMechanismZ q Δ ε x := expMechanismZ_pos q Δ ε x
  have hZx' : 0 < expMechanismZ q Δ ε x' := expMechanismZ_pos q Δ ε x'
  have hNum := exp_score_le_of_hasSensitivity hq hΔ hε hx y
  have hDen := expMechanismZ_le_of_hasSensitivity hq hΔ hε hx
  have hDenDiv : (expMechanismZ q Δ ε x)⁻¹ ≤ Real.exp (ε / 2) * (expMechanismZ q Δ ε x')⁻¹ := by
    rw [inv_le_iff_one_le_mul₀' hZx]
    have h1 : expMechanismZ q Δ ε x' * (expMechanismZ q Δ ε x')⁻¹ = 1 :=
      mul_inv_cancel₀ (ne_of_gt hZx')
    nlinarith [Real.exp_pos (ε / 2)]
  calc
    expMechanism q Δ ε x y = Real.exp (ε * q x y / (2 * Δ)) * (expMechanismZ q Δ ε x)⁻¹ := by
      rw [expMechanism_apply, div_eq_mul_inv]
    _ ≤ (Real.exp (ε / 2) * Real.exp (ε * q x' y / (2 * Δ))) *
          (Real.exp (ε / 2) * (expMechanismZ q Δ ε x')⁻¹) := by
      refine mul_le_mul hNum hDenDiv (inv_nonneg.mpr (le_of_lt hZx)) ?_
      positivity
    _ = (Real.exp (ε / 2) * Real.exp (ε / 2)) * expMechanism q Δ ε x' y := by
      rw [expMechanism_apply, div_eq_mul_inv]
      ring
    _ = Real.exp ε * expMechanism q Δ ε x' y := by
      rw [← Real.exp_add, add_halves]

/-- $(\varepsilon, \delta)$-approximate differential privacy of `expMechanism q Δ ε` for any
$\Delta > 0$, $\varepsilon \ge 0$, and $\delta \ge 0$. -/
theorem isApproxDP_expMechanism [Fintype Y] {Adj : D → D → Prop} {q : D → Y → ℝ} {Δ ε δ : ℝ}
    (hq : HasSensitivity Adj q Δ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP Adj (expMechanism q Δ ε) ε δ :=
  (isPureDP_expMechanism hq hΔ hε).isApproxDP hδ

/-- Every candidate score $q(x, y)$ is bounded above by the optimal score `optScore q x`. -/
lemma le_optScore [Fintype Y] [Nonempty Y] (q : D → Y → ℝ) (x : D) (y : Y) :
    q x y ≤ optScore q x := by
  rw [optScore_apply]
  exact Finset.le_sup' (q x) (Finset.mem_univ y)

/-- Supremum characterization of `optScore`: `optScore q x ≤ c` if and only if $q(x, y) \le c$ for
every candidate $y \in Y$. -/
@[grind =]
lemma optScore_le_iff [Fintype Y] [Nonempty Y] (q : D → Y → ℝ) (x : D) (c : ℝ) :
    optScore q x ≤ c ↔ ∀ y : Y, q x y ≤ c := by
  refine ⟨fun h y ↦ (le_optScore q x y).trans h, fun h ↦ ?_⟩
  rw [optScore_apply]
  exact Finset.sup'_le Finset.univ_nonempty (q x) fun y _ ↦ h y

/-- Existence of an optimal candidate $y^* \in Y$ attaining `q x y^* = optScore q x`. -/
lemma exists_eq_optScore [Fintype Y] [Nonempty Y] (q : D → Y → ℝ) (x : D) :
    ∃ y : Y, q x y = optScore q x := by
  rw [optScore_apply]
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (q x)
  exact ⟨y, hy.symm⟩

/-- Lower bound on `expMechanismZ` by the optimal candidate weight:
$\exp(\varepsilon\,\mathrm{OPT}(x) / (2 \Delta)) \le Z(x)$. -/
lemma exp_optScore_le_expMechanismZ [Fintype Y] [Nonempty Y] (q : D → Y → ℝ) (Δ ε : ℝ) (x : D) :
    Real.exp (ε * optScore q x / (2 * Δ)) ≤ expMechanismZ q Δ ε x := by
  obtain ⟨y, hy⟩ := exists_eq_optScore q x
  rw [← hy, expMechanismZ_apply]
  exact Finset.single_le_sum (f := fun y' ↦ Real.exp (ε * q x y' / (2 * Δ)))
    (fun y' _ ↦ Real.exp_nonneg _) (Finset.mem_univ y)

/-- Pointwise probability bound on `suboptimalSet`: for $\Delta > 0$, $\varepsilon > 0$, and every
$y \in B_t(x)$, `expMechanism q Δ ε x y ≤ (Fintype.card Y)⁻¹ * Real.exp (-t)`. -/
lemma expMechanism_le_of_mem_suboptimalSet [Fintype Y] [Nonempty Y] (q : D → Y → ℝ) {Δ ε : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (x : D) (t : ℝ) {y : Y}
    (hy : y ∈ suboptimalSet q Δ ε x t) :
    expMechanism q Δ ε x y ≤ (Fintype.card Y : ℝ)⁻¹ * Real.exp (-t) := by
  rw [mem_suboptimalSet_iff] at hy
  have hcard : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hZx : 0 < expMechanismZ q Δ ε x := expMechanismZ_pos q Δ ε x
  have hZopt : Real.exp (ε * optScore q x / (2 * Δ)) ≤ expMechanismZ q Δ ε x :=
    exp_optScore_le_expMechanismZ q Δ ε x
  have hexp_arg :
      ε * q x y / (2 * Δ) ≤
        ε * optScore q x / (2 * Δ) + (-Real.log (Fintype.card Y) + (-t)) := by
    have hmul :
        (ε / (2 * Δ)) * q x y ≤
          (ε / (2 * Δ)) * (optScore q x - (2 * Δ / ε) * (Real.log (Fintype.card Y) + t)) :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    have hcancel : (ε / (2 * Δ)) * (2 * Δ / ε) = 1 := by
      have hΔne : Δ ≠ 0 := ne_of_gt hΔ
      have hεne : ε ≠ 0 := ne_of_gt hε
      field_simp
    calc
      ε * q x y / (2 * Δ) = (ε / (2 * Δ)) * q x y := by ring
      _ ≤ (ε / (2 * Δ)) * (optScore q x - (2 * Δ / ε) * (Real.log (Fintype.card Y) + t)) := hmul
      _ = ε * optScore q x / (2 * Δ) -
            ((ε / (2 * Δ)) * (2 * Δ / ε)) * (Real.log (Fintype.card Y) + t) := by ring
      _ = ε * optScore q x / (2 * Δ) + (-Real.log (Fintype.card Y) + (-t)) := by
        rw [hcancel]
        ring
  have hNum :
      Real.exp (ε * q x y / (2 * Δ)) ≤
        Real.exp (ε * optScore q x / (2 * Δ)) * ((Fintype.card Y : ℝ)⁻¹ * Real.exp (-t)) := by
    calc
      Real.exp (ε * q x y / (2 * Δ)) ≤
          Real.exp (ε * optScore q x / (2 * Δ) + (-Real.log (Fintype.card Y) + (-t))) :=
        Real.exp_le_exp.mpr hexp_arg
      _ = Real.exp (ε * optScore q x / (2 * Δ)) *
            (Real.exp (-Real.log (Fintype.card Y)) * Real.exp (-t)) := by
        rw [Real.exp_add, Real.exp_add]
      _ = Real.exp (ε * optScore q x / (2 * Δ)) * ((Fintype.card Y : ℝ)⁻¹ * Real.exp (-t)) := by
        rw [Real.exp_neg, Real.exp_log hcard]
  rw [expMechanism_apply, div_le_iff₀ hZx]
  calc
    Real.exp (ε * q x y / (2 * Δ)) ≤
        Real.exp (ε * optScore q x / (2 * Δ)) * ((Fintype.card Y : ℝ)⁻¹ * Real.exp (-t)) := hNum
    _ ≤ expMechanismZ q Δ ε x * ((Fintype.card Y : ℝ)⁻¹ * Real.exp (-t)) := by
      refine mul_le_mul_of_nonneg_right hZopt ?_
      positivity
    _ = (Fintype.card Y : ℝ)⁻¹ * Real.exp (-t) * expMechanismZ q Δ ε x := by ring

/-- McSherry–Talwar exponential mechanism utility tail bound: for $\Delta > 0$, $\varepsilon > 0$,
and any $t \in \mathbb{R}$, the total mass assigned by `expMechanism q Δ ε x` to the suboptimal set
$B_t(x) = \{y \in Y \mid q(x, y) \le \mathrm{OPT}(x) - (2 \Delta / \varepsilon)(\ln |Y| + t)\}$ is
at most $e^{-t}$. -/
theorem expMechanism_suboptimalSet_sum_le [Fintype Y] [Nonempty Y] (q : D → Y → ℝ) {Δ ε : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (x : D) (t : ℝ) :
    ∑ y ∈ suboptimalSet q Δ ε x t, expMechanism q Δ ε x y ≤ Real.exp (-t) := by
  have hcard_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_le : ((suboptimalSet q Δ ε x t).card : ℝ) ≤ Fintype.card Y := by
    exact_mod_cast (suboptimalSet q Δ ε x t).card_le_univ
  calc
    ∑ y ∈ suboptimalSet q Δ ε x t, expMechanism q Δ ε x y ≤
        ∑ _ ∈ suboptimalSet q Δ ε x t, (Fintype.card Y : ℝ)⁻¹ * Real.exp (-t) :=
      Finset.sum_le_sum fun _ hy ↦ expMechanism_le_of_mem_suboptimalSet q hΔ hε x t hy
    _ = ((suboptimalSet q Δ ε x t).card : ℝ) * ((Fintype.card Y : ℝ)⁻¹ * Real.exp (-t)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card Y : ℝ) * ((Fintype.card Y : ℝ)⁻¹ * Real.exp (-t)) := by
      refine mul_le_mul_of_nonneg_right hcard_le ?_
      positivity
    _ = Real.exp (-t) := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hcard_pos), one_mul]

/-- Non-vacuity witness: for the non-constant score $q(x, y) = 4\,\mathbf{1}_{x = y}$ on `Bool`
with $\Delta = 1$, $\varepsilon = 1$, $x = \mathrm{true}$, and $t = 1 > 0$, the suboptimal set
`suboptimalSet q 1 1 true 1` is nonempty. -/
lemma suboptimalSet_nonempty_bool :
    (suboptimalSet (fun x y : Bool ↦ if x = y then (4 : ℝ) else 0) 1 1 true 1).Nonempty := by
  refine ⟨false, ?_⟩
  rw [mem_suboptimalSet_iff]
  have hopt : optScore (fun x y : Bool ↦ if x = y then (4 : ℝ) else 0) true = 4 := by
    apply le_antisymm
    · rw [optScore_le_iff]
      intro y
      cases y <;> norm_num
    · exact le_optScore (fun x y : Bool ↦ if x = y then (4 : ℝ) else 0) true true
  have hlog : Real.log (Fintype.card Bool) ≤ 1 := by
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [hopt]
  norm_num at hlog ⊢
  linarith

/-- Non-vacuity witness: the exponential mechanism for the non-constant indicator score
$q(x, y) = \mathbf{1}_{x = y}$ on `Bool` is $1$-pure differentially private under $x \ne x'$. -/
lemma isPureDP_expMechanism_bool :
    IsPureDP (fun x x' : Bool ↦ x ≠ x')
      (expMechanism (fun x y : Bool ↦ if x = y then (1 : ℝ) else 0) 1 1) 1 :=
  isPureDP_expMechanism hasSensitivity_indicator_one (by norm_num) (by norm_num)

end ExponentialMechanismTheorems

end InformationTheory
