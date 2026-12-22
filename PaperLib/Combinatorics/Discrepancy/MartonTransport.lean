module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Marton's Transportation-Entropy Inequality on the Binary Hypercube

This module develops Marton's discrete transportation-entropy inequality on $\{0, 1\}^m$ equipped
with the Hamming metric and derives its two-distribution and Hamming-diameter consequences:
finite probability distributions (`Discrepancy.IsProbDist`, `Discrepancy.uniformBoolDist`,
`Discrepancy.finsetProbDist`), finite couplings and Markov gluing (`Discrepancy.IsCoupling`,
`Discrepancy.IsCoupling.comp`), binary KL divergence and the Bernoulli Pinsker inequality
(`Discrepancy.bernoulliKL`, `Discrepancy.two_mul_sub_half_sq_le_bernoulliKL`), KL divergence to
uniform on $\mathrm{Fin}\,m \to \mathrm{Bool}$ and its `Fin.cons` chain rule
(`Discrepancy.klUniform`, `Discrepancy.klUniform_succ`), Marton's transportation-entropy
inequality (`Discrepancy.exists_isCoupling_sum_hammingDist_le`), two-distribution and
Hamming-diameter corollaries (`Discrepancy.exists_mem_hammingDist_le_of_isProbDist`,
`Discrepancy.exists_mem_hammingDist_ge_of_exp_le_card`), and witnesses on $\mathrm{Fin}\,2 \to
\mathrm{Bool}$ and $\mathrm{Fin}\,4 \to \mathrm{Bool}$.

## Main declarations

- `Discrepancy.IsProbDist`, `Discrepancy.uniformBoolDist`, `Discrepancy.finsetProbDist`:
  finite probability distributions, uniform binary hypercube law, and `Finset`-supported uniform
  distribution.
- `Discrepancy.IsCoupling`, `Discrepancy.IsCoupling.comp`,
  `Discrepancy.IsCoupling.sum_comp_hammingDist_le`: finite couplings, gluing composition, and
  expected Hamming distance triangle inequality.
- `Discrepancy.bernoulliKL`, `Discrepancy.two_mul_sub_half_sq_le_bernoulliKL`: binary relative
  entropy to $\mathrm{Bernoulli}(1/2)$ and the Bernoulli Pinsker inequality.
- `Discrepancy.klUniform`, `Discrepancy.klUniform_nonneg`, `Discrepancy.klUniform_finsetProbDist`,
  `Discrepancy.condTailFalse`, `Discrepancy.condTailTrue`, `Discrepancy.klUniform_succ`:
  KL divergence to uniform, subset evaluation, conditional tails, and chain rule under `Fin.cons`.
- `Discrepancy.bitCoupling`, `Discrepancy.exists_isCoupling_sum_hammingDist_le`: optimal $1$-bit
  coupling and Marton's transportation-entropy inequality on $\{0, 1\}^m$.
- `Discrepancy.exists_mem_hammingDist_le_of_isProbDist`,
  `Discrepancy.exists_mem_hammingDist_ge_of_exp_le_card`: two-distribution Hamming proximity and
  large-subset Hamming diameter lower bound.

## References

* Tomasz Kobos, Marin Varivoda, *A Complex Analogue of Spencer's Six Standard Deviations Theorem
  and the Complex Banach-Mazur Distance*, arXiv:2602.12868 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Discrepancy

/-! ### Section 1: Finite Probability Distributions -/

section ProbDist

variable {α : Type*}

/-- A real-valued function $\mu : \alpha \to \mathbb{R}$ on a finite type $\alpha$ is a finite
probability distribution if $\mu(x) \ge 0$ for all $x$ and $\sum_{x \in \alpha} \mu(x) = 1$. -/
def IsProbDist [Fintype α] (μ : α → ℝ) : Prop := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- Explicit definitional formula for `Discrepancy.IsProbDist`. -/
lemma isProbDist_def [Fintype α] (μ : α → ℝ) :
    IsProbDist μ = ((∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1) := rfl

/-- Characterization of `Discrepancy.IsProbDist`. -/
lemma isProbDist_iff [Fintype α] {μ : α → ℝ} :
    IsProbDist μ ↔ (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1 := Iff.rfl

/-- Every value of a finite probability distribution is nonnegative. -/
lemma IsProbDist.nonneg [Fintype α] {μ : α → ℝ} (hμ : IsProbDist μ) (x : α) : 0 ≤ μ x := hμ.1 x

/-- The total mass of a finite probability distribution equals $1$. -/
lemma IsProbDist.sum_eq_one [Fintype α] {μ : α → ℝ} (hμ : IsProbDist μ) : ∑ x, μ x = 1 := hμ.2

/-- Every point mass of a finite probability distribution is at most $1$. -/
lemma IsProbDist.le_one [Fintype α] {μ : α → ℝ} (hμ : IsProbDist μ) (x : α) : μ x ≤ 1 :=
  (Finset.single_le_sum (fun y _ ↦ hμ.nonneg y) (Finset.mem_univ x)).trans_eq hμ.sum_eq_one

/-- Any finite type supporting a probability distribution is nonempty. -/
lemma IsProbDist.nonempty [Fintype α] {μ : α → ℝ} (hμ : IsProbDist μ) : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum : ∑ x, μ x = 0 := by simp
  linarith [hμ.sum_eq_one]

/-- Every finite probability distribution assigns strictly positive mass to at least one point. -/
lemma IsProbDist.exists_pos [Fintype α] {μ : α → ℝ} (hμ : IsProbDist μ) : ∃ x, 0 < μ x := by
  by_contra! hle
  have hsum : ∑ x, μ x = 0 := Finset.sum_eq_zero fun x _ ↦ le_antisymm (hle x) (hμ.nonneg x)
  linarith [hμ.sum_eq_one]

/-- Probabilistic pigeonhole principle: if $\mathbb{E}_\mu[f] \le B$ for a finite probability
distribution $\mu$, then there exists $x$ with $\mu(x) > 0$ and $f(x) \le B$. -/
lemma IsProbDist.exists_pos_le_of_sum_mul_le [Fintype α] {μ : α → ℝ} (hμ : IsProbDist μ)
    {f : α → ℝ} {B : ℝ} (hle : ∑ x, μ x * f x ≤ B) : ∃ x, 0 < μ x ∧ f x ≤ B := by
  by_contra! hgt
  obtain ⟨x₀, hx₀⟩ := hμ.exists_pos
  have hlt : ∑ x, μ x * B < ∑ x, μ x * f x := by
    refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀,
      mul_lt_mul_of_pos_left (hgt x₀ hx₀) hx₀⟩
    rcases (hμ.nonneg x).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (hgt x hpos).le hpos.le
  have hB : ∑ x, μ x * B = B := by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]
  linarith

/-- Uniform probability distribution $x \mapsto 2^{-m}$ on $\mathrm{Fin}\,m \to \mathrm{Bool}$. -/
noncomputable def uniformBoolDist (m : ℕ) : (Fin m → Bool) → ℝ := fun _ ↦ (2 : ℝ) ^ (-(m : ℤ))

/-- Explicit definitional formula for `Discrepancy.uniformBoolDist`. -/
lemma uniformBoolDist_def (m : ℕ) : uniformBoolDist m = fun _ ↦ (2 : ℝ) ^ (-(m : ℤ)) := rfl

/-- Pointwise evaluation of `Discrepancy.uniformBoolDist`. -/
@[simp, grind =] lemma uniformBoolDist_apply (m : ℕ) (x : Fin m → Bool) :
    uniformBoolDist m x = (2 : ℝ) ^ (-(m : ℤ)) := rfl

/-- Every weight of `Discrepancy.uniformBoolDist` is strictly positive. -/
lemma uniformBoolDist_pos (m : ℕ) (x : Fin m → Bool) : 0 < uniformBoolDist m x := by
  rw [uniformBoolDist_apply]; positivity

/-- Every weight of `Discrepancy.uniformBoolDist` is nonzero. -/
lemma uniformBoolDist_ne_zero (m : ℕ) (x : Fin m → Bool) : uniformBoolDist m x ≠ 0 :=
  (uniformBoolDist_pos m x).ne'

/-- Scaling identity $2^m \cdot \mathrm{uniformBoolDist}\,m\,x = 1$. -/
lemma two_pow_mul_uniformBoolDist (m : ℕ) (x : Fin m → Bool) :
    (2 : ℝ) ^ m * uniformBoolDist m x = 1 := by
  rw [uniformBoolDist_apply, ← zpow_natCast (2 : ℝ) m,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp

/-- Recursive relation for `Discrepancy.uniformBoolDist` under `Fin.cons`. -/
lemma uniformBoolDist_succ (m : ℕ) (b : Bool) (x : Fin m → Bool) :
    uniformBoolDist (m + 1) (Fin.cons b x) = (2⁻¹ : ℝ) * uniformBoolDist m x := by
  simp only [uniformBoolDist_apply, Nat.cast_add, Nat.cast_one]
  rw [show -((m : ℤ) + 1) = (-1 : ℤ) + -(m : ℤ) by ring,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

/-- `Discrepancy.uniformBoolDist m` is a probability distribution on $\mathrm{Fin}\,m \to
\mathrm{Bool}$ for every $m : \mathbb{N}$. -/
lemma isProbDist_uniformBoolDist (m : ℕ) : IsProbDist (uniformBoolDist m) := by
  refine ⟨fun x ↦ (uniformBoolDist_pos m x).le, ?_⟩
  rw [Finset.sum_congr rfl fun x _ ↦ uniformBoolDist_apply m x, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact two_pow_mul_uniformBoolDist m (fun _ ↦ false)

/-- Uniform probability distribution supported on a finite subset $A : \mathrm{Finset}\,\alpha$,
assigning $|A|^{-1}$ to elements of $A$ and $0$ outside $A$. -/
noncomputable def finsetProbDist (A : Finset α) : α → ℝ :=
  have := Classical.decEq α
  fun x ↦ if x ∈ A then (A.card : ℝ)⁻¹ else 0

/-- Explicit definitional formula for `Discrepancy.finsetProbDist` under `[DecidableEq α]`. -/
lemma finsetProbDist_def [DecidableEq α] (A : Finset α) :
    finsetProbDist A = fun x ↦ if x ∈ A then (A.card : ℝ)⁻¹ else 0 := by
  ext x; dsimp [finsetProbDist]; congr!

/-- Pointwise evaluation of `Discrepancy.finsetProbDist` under `[DecidableEq α]`. -/
@[simp, grind =] lemma finsetProbDist_apply [DecidableEq α] (A : Finset α) (x : α) :
    finsetProbDist A x = if x ∈ A then (A.card : ℝ)⁻¹ else 0 :=
  congrFun (finsetProbDist_def A) x

/-- Pointwise evaluation of `Discrepancy.finsetProbDist` at a member of $A$. -/
lemma finsetProbDist_apply_of_mem {A : Finset α} {x : α} (hx : x ∈ A) :
    finsetProbDist A x = (A.card : ℝ)⁻¹ := by
  classical
  simp [hx]

/-- Pointwise evaluation of `Discrepancy.finsetProbDist` outside $A$. -/
lemma finsetProbDist_apply_of_notMem {A : Finset α} {x : α} (hx : x ∉ A) :
    finsetProbDist A x = 0 := by
  classical
  simp [hx]

/-- For any nonempty finite subset $A$, `Discrepancy.finsetProbDist A` is a finite probability
distribution. -/
lemma isProbDist_finsetProbDist [Fintype α] {A : Finset α} (hA : A.Nonempty) :
    IsProbDist (finsetProbDist A) := by
  classical
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ A
    · rw [finsetProbDist_apply_of_mem hx]; positivity
    · rw [finsetProbDist_apply_of_notMem hx]
  · simp_rw [finsetProbDist_apply]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_pos.mpr hA.card_pos).ne']

end ProbDist

/-! ### Section 2: Finite Couplings, Gluing Composition, and Cost Triangle Inequality -/

section Coupling

variable {α β γ : Type*}

/-- A joint function $\pi : \alpha \times \beta \to \mathbb{R}$ is a coupling of $\mu : \alpha
\to \mathbb{R}$ and $\nu : \beta \to \mathbb{R}$ if $\pi$ is pointwise nonnegative and has row
marginals $\mu$ and column marginals $\nu$. -/
def IsCoupling [Fintype α] [Fintype β] (μ : α → ℝ) (ν : β → ℝ) (π : α × β → ℝ) : Prop :=
  (∀ p, 0 ≤ π p) ∧ (∀ x, ∑ y, π (x, y) = μ x) ∧ (∀ y, ∑ x, π (x, y) = ν y)

/-- Explicit definitional formula for `Discrepancy.IsCoupling`. -/
lemma isCoupling_def [Fintype α] [Fintype β] (μ : α → ℝ) (ν : β → ℝ) (π : α × β → ℝ) :
    IsCoupling μ ν π =
      ((∀ p, 0 ≤ π p) ∧ (∀ x, ∑ y, π (x, y) = μ x) ∧ (∀ y, ∑ x, π (x, y) = ν y)) := rfl

/-- Logical characterization of `Discrepancy.IsCoupling`. -/
lemma isCoupling_iff [Fintype α] [Fintype β] {μ : α → ℝ} {ν : β → ℝ}
    {π : α × β → ℝ} :
    IsCoupling μ ν π ↔
      (∀ p, 0 ≤ π p) ∧ (∀ x, ∑ y, π (x, y) = μ x) ∧ (∀ y, ∑ x, π (x, y) = ν y) := Iff.rfl

/-- Every entry of a coupling is nonnegative. -/
lemma IsCoupling.nonneg [Fintype α] [Fintype β] {μ : α → ℝ} {ν : β → ℝ} {π : α × β → ℝ}
    (hπ : IsCoupling μ ν π) (p : α × β) : 0 ≤ π p := hπ.1 p

/-- Summing a coupling over its second coordinate recovers its first marginal. -/
lemma IsCoupling.sum_snd [Fintype α] [Fintype β] {μ : α → ℝ} {ν : β → ℝ} {π : α × β → ℝ}
    (hπ : IsCoupling μ ν π) (x : α) : ∑ y, π (x, y) = μ x := hπ.2.1 x

/-- Summing a coupling over its first coordinate recovers its second marginal. -/
lemma IsCoupling.sum_fst [Fintype α] [Fintype β] {μ : α → ℝ} {ν : β → ℝ} {π : α × β → ℝ}
    (hπ : IsCoupling μ ν π) (y : β) : ∑ x, π (x, y) = ν y := hπ.2.2 y

/-- If $\pi$ is a coupling of $\mu$ and $\nu$ and $\mu$ is a probability distribution, then
$\pi$ is a probability distribution on $\alpha \times \beta$. -/
lemma IsCoupling.isProbDist_prod [Fintype α] [Fintype β] {μ : α → ℝ} {ν : β → ℝ}
    {π : α × β → ℝ} (hπ : IsCoupling μ ν π) (hμ : IsProbDist μ) : IsProbDist π := by
  refine ⟨hπ.nonneg, ?_⟩
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_congr rfl fun x _ ↦ hπ.sum_snd x).trans hμ.sum_eq_one

/-- Reversing coordinates turns a coupling of $(\mu, \nu)$ into a coupling of $(\nu, \mu)$. -/
lemma IsCoupling.symm [Fintype α] [Fintype β] {μ : α → ℝ} {ν : β → ℝ} {π : α × β → ℝ}
    (hπ : IsCoupling μ ν π) : IsCoupling ν μ (fun p ↦ π (p.2, p.1)) :=
  ⟨fun p ↦ hπ.nonneg (p.2, p.1), fun y ↦ hπ.sum_fst y, fun x ↦ hπ.sum_snd x⟩

/-- Independent product coupling $(x, y) \mapsto \mu(x)\nu(y)$ of two finite probability
distributions. -/
lemma IsCoupling.prod [Fintype α] [Fintype β] {μ : α → ℝ} {ν : β → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) : IsCoupling μ ν (fun p ↦ μ p.1 * ν p.2) := by
  refine ⟨fun p ↦ mul_nonneg (hμ.nonneg p.1) (hν.nonneg p.2), fun x ↦ ?_, fun y ↦ ?_⟩
  · dsimp only; rw [← Finset.mul_sum, hν.sum_eq_one, mul_one]
  · dsimp only; rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]

private lemma glue_weight_nonneg [Fintype α] [Fintype β] [Fintype γ] {μ : α → ℝ} {ν : β → ℝ}
    {ρ : γ → ℝ} {π₁ : α × β → ℝ} {π₂ : β × γ → ℝ} (h₁ : IsCoupling μ ν π₁)
    (h₂ : IsCoupling ν ρ π₂) (x : α) (y : β) (z : γ) :
    0 ≤ if ν y = 0 then 0 else π₁ (x, y) * π₂ (y, z) / ν y := by
  split_ifs with hy
  · exact le_rfl
  · have hν : 0 ≤ ν y :=
      (h₁.sum_fst y) ▸ Finset.sum_nonneg fun x' _ ↦ h₁.nonneg (x', y)
    exact div_nonneg (mul_nonneg (h₁.nonneg (x, y)) (h₂.nonneg (y, z))) hν

private lemma glue_sum_z [Fintype α] [Fintype β] [Fintype γ] {μ : α → ℝ} {ν : β → ℝ}
    {ρ : γ → ℝ} {π₁ : α × β → ℝ} {π₂ : β × γ → ℝ} (h₁ : IsCoupling μ ν π₁)
    (h₂ : IsCoupling ν ρ π₂) (x : α) (y : β) :
    (∑ z : γ, if ν y = 0 then 0 else π₁ (x, y) * π₂ (y, z) / ν y) = π₁ (x, y) := by
  by_cases hy : ν y = 0
  · have h0 : π₁ (x, y) = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
      h₁.nonneg (x', y)).mp ((h₁.sum_fst y).trans hy) x (Finset.mem_univ x)
    simp [hy, h0]
  · simp only [hy, ↓reduceIte, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [h₂.sum_snd y, mul_assoc, mul_inv_cancel₀ hy, mul_one]

private lemma glue_sum_x [Fintype α] [Fintype β] [Fintype γ] {μ : α → ℝ} {ν : β → ℝ}
    {ρ : γ → ℝ} {π₁ : α × β → ℝ} {π₂ : β × γ → ℝ} (h₁ : IsCoupling μ ν π₁)
    (h₂ : IsCoupling ν ρ π₂) (y : β) (z : γ) :
    (∑ x : α, if ν y = 0 then 0 else π₁ (x, y) * π₂ (y, z) / ν y) = π₂ (y, z) := by
  by_cases hy : ν y = 0
  · have h0 : π₂ (y, z) = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun z' _ ↦
      h₂.nonneg (y, z')).mp ((h₂.sum_snd y).trans hy) z (Finset.mem_univ z)
    simp [hy, h0]
  · simp only [hy, ↓reduceIte, div_eq_mul_inv, ← Finset.sum_mul]
    rw [h₁.sum_fst y, mul_comm (ν y), mul_assoc, mul_inv_cancel₀ hy, mul_one]

/-- **Gluing lemma for finite couplings**: given couplings $\pi_1$ of $(\mu, \nu)$ and $\pi_2$ of
$(\nu, \rho)$, the conditional product $(x, z) \mapsto \sum_y \pi_1(x, y)\pi_2(y, z)/\nu(y)$ (with
$0$ summands when $\nu(y) = 0$) is a coupling of $(\mu, \rho)$. -/
theorem IsCoupling.comp [Fintype α] [Fintype β] [Fintype γ] {μ : α → ℝ} {ν : β → ℝ}
    {ρ : γ → ℝ} {π₁ : α × β → ℝ} {π₂ : β × γ → ℝ}
    (h₁ : IsCoupling μ ν π₁) (h₂ : IsCoupling ν ρ π₂) :
    IsCoupling μ ρ (fun p : α × γ ↦
      ∑ y : β, if ν y = 0 then 0 else π₁ (p.1, y) * π₂ (y, p.2) / ν y) := by
  refine ⟨fun p ↦ Finset.sum_nonneg fun y _ ↦ glue_weight_nonneg h₁ h₂ p.1 y p.2,
    fun x ↦ ?_, fun z ↦ ?_⟩
  · rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun y _ ↦ glue_sum_z h₁ h₂ x y).trans (h₁.sum_snd x)
  · rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun y _ ↦ glue_sum_x h₁ h₂ y z).trans (h₂.sum_fst z)

/-- **Glued coupling triangle inequality for general costs**: for any cost functions satisfying
$d_{13}(x, z) \le d_{12}(x, y) + d_{23}(y, z)$, the expected $d_{13}$-cost of the glued coupling of
$\pi_1$ and $\pi_2$ is at most the sum of the expected costs of $\pi_1$ and $\pi_2$. -/
theorem IsCoupling.sum_comp_le_of_triangle [Fintype α] [Fintype β] [Fintype γ]
    {μ : α → ℝ} {ν : β → ℝ} {ρ : γ → ℝ} {π₁ : α × β → ℝ} {π₂ : β × γ → ℝ}
    (h₁ : IsCoupling μ ν π₁) (h₂ : IsCoupling ν ρ π₂)
    (d₁₂ : α → β → ℝ) (d₂₃ : β → γ → ℝ) (d₁₃ : α → γ → ℝ)
    (htri : ∀ x y z, d₁₃ x z ≤ d₁₂ x y + d₂₃ y z) :
    ∑ p : α × γ,
        (∑ y : β, if ν y = 0 then 0 else π₁ (p.1, y) * π₂ (y, p.2) / ν y) * d₁₃ p.1 p.2 ≤
      (∑ p : α × β, π₁ p * d₁₂ p.1 p.2) + (∑ p : β × γ, π₂ p * d₂₃ p.1 p.2) := by
  let w : α → β → γ → ℝ := fun x y z ↦ if ν y = 0 then 0 else π₁ (x, y) * π₂ (y, z) / ν y
  have h1 : (∑ x, ∑ z, ∑ y, w x y z * d₁₂ x y) = ∑ p : α × β, π₁ p * d₁₂ p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.sum_mul, glue_sum_z h₁ h₂ x y]
  have h2 : (∑ x, ∑ z, ∑ y, w x y z * d₂₃ y z) = ∑ p : β × γ, π₂ p * d₂₃ p.1 p.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ z, ∑ x, ∑ y, w x y z * d₂₃ y z
        = ∑ z, ∑ y, ∑ x, w x y z * d₂₃ y z := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ y, ∑ z, ∑ x, w x y z * d₂₃ y z := Finset.sum_comm
      _ = ∑ y, ∑ z, π₂ (y, z) * d₂₃ y z := Finset.sum_congr rfl fun y _ ↦
            Finset.sum_congr rfl fun z _ ↦ by rw [← Finset.sum_mul, glue_sum_x h₁ h₂ y z]
  calc ∑ p : α × γ, (∑ y : β, w p.1 y p.2) * d₁₃ p.1 p.2
      = ∑ x, ∑ z, ∑ y, w x y z * d₁₃ x z := by rw [Fintype.sum_prod_type]; simp_rw [Finset.sum_mul]
    _ ≤ ∑ x, ∑ z, ∑ y, (w x y z * d₁₂ x y + w x y z * d₂₃ y z) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun y _ ↦ by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (htri x y z) (glue_weight_nonneg h₁ h₂ x y z)
    _ = (∑ p : α × β, π₁ p * d₁₂ p.1 p.2) + (∑ p : β × γ, π₂ p * d₂₃ p.1 p.2) := by
          simp_rw [Finset.sum_add_distrib, h1, h2]

/-- **Triangle inequality for expected Hamming distance under glued couplings**. -/
theorem IsCoupling.sum_comp_hammingDist_le {ι : Type*} {δ : ι → Type*} [Fintype ι]
    [∀ i, DecidableEq (δ i)] [Fintype (∀ i, δ i)]
    {μ ν ρ : (∀ i, δ i) → ℝ} {π₁ π₂ : (∀ i, δ i) × (∀ i, δ i) → ℝ}
    (h₁ : IsCoupling μ ν π₁) (h₂ : IsCoupling ν ρ π₂) :
    ∑ p : (∀ i, δ i) × (∀ i, δ i),
        (∑ y : ∀ i, δ i, if ν y = 0 then 0 else π₁ (p.1, y) * π₂ (y, p.2) / ν y) *
          (hammingDist p.1 p.2 : ℝ) ≤
      (∑ p : (∀ i, δ i) × (∀ i, δ i), π₁ p * (hammingDist p.1 p.2 : ℝ)) +
        (∑ p : (∀ i, δ i) × (∀ i, δ i), π₂ p * (hammingDist p.1 p.2 : ℝ)) :=
  h₁.sum_comp_le_of_triangle h₂ (fun x y ↦ (hammingDist x y : ℝ))
    (fun y z ↦ (hammingDist y z : ℝ)) (fun x z ↦ (hammingDist x z : ℝ))
    fun x y z ↦ by exact_mod_cast hammingDist_triangle x y z

end Coupling

/-! ### Section 3: Binary KL Divergence and Bernoulli Pinsker Inequality -/

section BernoulliKL

/-- Binary Kullback–Leibler divergence $D_{\mathrm{KL}}(\mathrm{Bernoulli}(p) \parallel
\mathrm{Bernoulli}(1/2))$ in nats, guarding the $p = 0$ and $p = 1$ boundary logarithms. -/
noncomputable def bernoulliKL (p : ℝ) : ℝ :=
  (if p = 0 then 0 else p * Real.log (2 * p)) +
    (if p = 1 then 0 else (1 - p) * Real.log (2 * (1 - p)))

/-- Explicit definitional formula for `Discrepancy.bernoulliKL`. -/
lemma bernoulliKL_def (p : ℝ) :
    bernoulliKL p =
      (if p = 0 then 0 else p * Real.log (2 * p)) +
        (if p = 1 then 0 else (1 - p) * Real.log (2 * (1 - p))) := rfl

private lemma bernoulliKL_eq_mul_log (p : ℝ) :
    bernoulliKL p = p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) := by
  rw [bernoulliKL_def]
  by_cases h0 : p = 0
  · simp [h0]
  · by_cases h1 : p = 1 <;> simp [h0, h1]

/-- At $p = 0$, `bernoulliKL 0 = Real.log 2`. -/
@[simp] lemma bernoulliKL_zero : bernoulliKL 0 = Real.log 2 := by simp [bernoulliKL_def]

/-- At $p = 1$, `bernoulliKL 1 = Real.log 2`. -/
@[simp] lemma bernoulliKL_one : bernoulliKL 1 = Real.log 2 := by simp [bernoulliKL_def]

/-- At $p = 1 / 2$, `bernoulliKL (2⁻¹) = 0`. -/
@[simp] lemma bernoulliKL_half : bernoulliKL (2⁻¹ : ℝ) = 0 := by
  simp only [bernoulliKL_def]; norm_num

/-- Symmetry of `Discrepancy.bernoulliKL` under $p \mapsto 1 - p$. -/
lemma bernoulliKL_one_sub (p : ℝ) : bernoulliKL (1 - p) = bernoulliKL p := by
  simp only [bernoulliKL_eq_mul_log, sub_sub_cancel, add_comm]

/-- Closed-form interior evaluation of `Discrepancy.bernoulliKL` for $0 < p < 1$. -/
lemma bernoulliKL_of_pos_of_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    bernoulliKL p = p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) := by
  simp [bernoulliKL_def, hp0.ne', hp1.ne]

private lemma two_mul_sub_half_sq_le_bernoulliKL_right {p : ℝ} (hp12 : 1 / 2 ≤ p)
    (hp1 : p ≤ 1) : 2 * (p - 1 / 2) ^ 2 ≤ bernoulliKL p := by
  let g : ℝ → ℝ :=
    fun x ↦ x * Real.log (2 * x) + (1 - x) * Real.log (2 * (1 - x)) - 2 * (x - 1 / 2) ^ 2
  let g' : ℝ → ℝ := fun x ↦ Real.log (2 * x) - Real.log (2 * (1 - x)) - (4 * x - 2)
  have hint_ico : interior (Set.Ico (1 / 2 : ℝ) 1) = Set.Ioo (1 / 2) 1 := interior_Ico
  have hint_icc : interior (Set.Icc (1 / 2 : ℝ) 1) = Set.Ioo (1 / 2) 1 := interior_Icc
  have hg'_nonneg : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1, 0 ≤ g' x := by
    have hg'_cont : ContinuousOn g' (Set.Ico (1 / 2 : ℝ) 1) :=
      (((by fun_prop : ContinuousOn (fun x : ℝ ↦ 2 * x) _).log fun x hx ↦ by
        linarith [hx.1]).sub ((by fun_prop : ContinuousOn (fun x : ℝ ↦ 2 * (1 - x)) _).log
        fun x hx ↦ by linarith [hx.2])).sub (by fun_prop)
    have hg'_deriv : ∀ x ∈ interior (Set.Ico (1 / 2 : ℝ) 1),
        HasDerivWithinAt g' (x⁻¹ + (1 - x)⁻¹ - 4) (interior (Set.Ico (1 / 2 : ℝ) 1)) x := by
      intro x hx; rw [hint_ico, Set.mem_Ioo] at hx
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (2 * t)) x⁻¹ x := by
        convert ((hasDerivAt_id' x).const_mul 2).log (by linarith [hx.1] : 2 * x ≠ 0) using 1
        field_simp [show x ≠ 0 by linarith [hx.1]]
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (2 * (1 - t))) (-(1 - x)⁻¹) x := by
        convert (((hasDerivAt_id' x).const_sub 1).const_mul 2).log
          (by linarith [hx.2] : 2 * (1 - x) ≠ 0) using 1
        field_simp [show 1 - x ≠ 0 by linarith [hx.2]]
      have h3 : HasDerivAt (fun t : ℝ ↦ 4 * t - 2) 4 x := by
        simpa using ((hasDerivAt_id' x).const_mul 4).sub_const 2
      have htot := (h1.fun_sub h2).fun_sub h3
      rw [sub_neg_eq_add] at htot; exact htot.hasDerivWithinAt
    have hg'_mono : MonotoneOn g' (Set.Ico (1 / 2 : ℝ) 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _) hg'_cont hg'_deriv ?_
      intro x hx; rw [hint_ico, Set.mem_Ioo] at hx
      have hid : (x⁻¹ + (1 - x)⁻¹ - 4) * (x * (1 - x)) = (2 * x - 1) ^ 2 := by
        field_simp [show x ≠ 0 by linarith [hx.1], show 1 - x ≠ 0 by linarith [hx.2]]; ring
      exact nonneg_of_mul_nonneg_left (hid ▸ sq_nonneg _)
        (mul_pos (by linarith [hx.1]) (by linarith [hx.2]))
    intro x hx
    exact (by norm_num [g'] : g' (1 / 2) = 0) ▸
      hg'_mono ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hx.2⟩ hx.1.le
  have hg_cont : ContinuousOn g (Set.Icc (1 / 2 : ℝ) 1) := by
    have heq : g = fun x ↦ (1 / 2 : ℝ) * ((2 * x) * Real.log (2 * x)) +
        (1 / 2 : ℝ) * ((2 * (1 - x)) * Real.log (2 * (1 - x))) - 2 * (x - 1 / 2) ^ 2 := by
      ext x; ring
    rw [heq]
    have h1 : Continuous fun x : ℝ ↦ (2 * x) * Real.log (2 * x) :=
      Real.continuous_mul_log.comp (by fun_prop)
    have h2 : Continuous fun x : ℝ ↦ (2 * (1 - x)) * Real.log (2 * (1 - x)) :=
      Real.continuous_mul_log.comp (by fun_prop)
    exact (((continuous_const.mul h1).add (continuous_const.mul h2)).sub
      (by fun_prop)).continuousOn
  have hg_deriv : ∀ x ∈ interior (Set.Icc (1 / 2 : ℝ) 1),
      HasDerivWithinAt g (g' x) (interior (Set.Icc (1 / 2 : ℝ) 1)) x := by
    intro x hx; rw [hint_icc, Set.mem_Ioo] at hx
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log (2 * t)) (Real.log (2 * x) + 1) x := by
      convert (hasDerivAt_id' x).fun_mul
        (((hasDerivAt_id' x).const_mul 2).log (by linarith [hx.1] : 2 * x ≠ 0)) using 1
      field_simp [show x ≠ 0 by linarith [hx.1]]
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (2 * (1 - t)))
        (-Real.log (2 * (1 - x)) - 1) x := by
      convert ((hasDerivAt_id' x).const_sub 1).fun_mul
        ((((hasDerivAt_id' x).const_sub 1).const_mul 2).log
          (by linarith [hx.2] : 2 * (1 - x) ≠ 0)) using 1
      field_simp [show 1 - x ≠ 0 by linarith [hx.2]]; ring
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1 / 2) ^ 2) (4 * x - 2) x := by
      convert (((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).pow 2).const_mul 2 using 1; ring
    convert ((h1.fun_add h2).fun_sub h3).hasDerivWithinAt using 1; dsimp [g']; ring
  have hg_mono : MonotoneOn g (Set.Icc (1 / 2 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hg_cont hg_deriv fun x hx ↦
      hg'_nonneg x (hint_icc ▸ hx)
  have hle := hg_mono ⟨le_rfl, by norm_num⟩ ⟨hp12, hp1⟩ hp12
  rw [show g (1 / 2) = 0 by norm_num [g]] at hle
  linarith [show g p = bernoulliKL p - 2 * (p - 1 / 2) ^ 2 by rw [bernoulliKL_eq_mul_log]]

/-- **Bernoulli Pinsker inequality**: for all $p \in [0, 1]$,
$2(p - 1/2)^2 \le D_{\mathrm{KL}}(\mathrm{Bernoulli}(p) \parallel \mathrm{Bernoulli}(1/2))$. -/
theorem two_mul_sub_half_sq_le_bernoulliKL {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * (p - 1 / 2) ^ 2 ≤ bernoulliKL p := by
  by_cases hp12 : 1 / 2 ≤ p
  · exact two_mul_sub_half_sq_le_bernoulliKL_right hp12 hp1
  · have h := two_mul_sub_half_sq_le_bernoulliKL_right (by linarith) (by linarith : 1 - p ≤ 1)
    rw [bernoulliKL_one_sub] at h
    rwa [show ((1 - p) - 1 / 2) ^ 2 = (p - 1 / 2) ^ 2 by ring] at h

/-- Nonnegativity of `Discrepancy.bernoulliKL` on $[0, 1]$. -/
lemma bernoulliKL_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ bernoulliKL p :=
  (mul_nonneg zero_le_two (sq_nonneg _)).trans (two_mul_sub_half_sq_le_bernoulliKL hp0 hp1)

private lemma abs_sub_half_le_sqrt_bernoulliKL_div_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |p - 1 / 2| ≤ √(bernoulliKL p / 2) :=
  (Real.sqrt_sq_eq_abs _).symm.trans_le
    (Real.sqrt_le_sqrt (by linarith [two_mul_sub_half_sq_le_bernoulliKL hp0 hp1]))

end BernoulliKL

/-! ### Section 4: KL Divergence to Uniform on `{0, 1}^m` and Chain Rule -/

section KLUniform

/-- Kullback–Leibler divergence $D_{\mathrm{KL}}(\mu \parallel U_m) = \sum_{x \in \{0,1\}^m}
\mu(x)\log(2^m \mu(x))$ from $\mu$ to the uniform distribution on $\mathrm{Fin}\,m \to
\mathrm{Bool}$ (with zero summands when $\mu(x) = 0$). -/
noncomputable def klUniform {m : ℕ} (μ : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ x : Fin m → Bool, if μ x = 0 then 0 else μ x * Real.log ((2 : ℝ) ^ m * μ x)

/-- Explicit definitional formula for `Discrepancy.klUniform`. -/
lemma klUniform_def {m : ℕ} (μ : (Fin m → Bool) → ℝ) :
    klUniform μ =
      ∑ x : Fin m → Bool, if μ x = 0 then 0 else μ x * Real.log ((2 : ℝ) ^ m * μ x) := rfl

private lemma klUniform_eq_sum_mul_log {m : ℕ} (μ : (Fin m → Bool) → ℝ) :
    klUniform μ = ∑ x : Fin m → Bool, μ x * Real.log ((2 : ℝ) ^ m * μ x) := by
  rw [klUniform_def]; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs with hx <;> simp [hx]

/-- The KL divergence from `Discrepancy.uniformBoolDist m` to itself vanishes. -/
@[simp] lemma klUniform_uniformBoolDist (m : ℕ) : klUniform (uniformBoolDist m) = 0 := by
  rw [klUniform_def]; exact Finset.sum_eq_zero fun x _ ↦ by simp

/-- For $m = 0$, every probability distribution on $\mathrm{Fin}\,0 \to \mathrm{Bool}$ has
`klUniform μ = 0`. -/
lemma klUniform_zero_of_isProbDist {μ : (Fin 0 → Bool) → ℝ} (hμ : IsProbDist μ) :
    klUniform μ = 0 := by
  have h1 : μ finZeroElim = 1 := by
    rw [← hμ.sum_eq_one, Fintype.sum_eq_single finZeroElim fun x hx ↦
      absurd (Subsingleton.elim x finZeroElim) hx]
  rw [klUniform_def, Fintype.sum_eq_single finZeroElim fun x hx ↦
    absurd (Subsingleton.elim x finZeroElim) hx, h1]
  simp

/-- Nonnegativity of `Discrepancy.klUniform` for any finite probability distribution $\mu$. -/
theorem klUniform_nonneg {m : ℕ} {μ : (Fin m → Bool) → ℝ} (hμ : IsProbDist μ) :
    0 ≤ klUniform μ := by
  rw [klUniform_eq_sum_mul_log]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hterm : ∀ x : Fin m → Bool,
      μ x - uniformBoolDist m x ≤ μ x * Real.log ((2 : ℝ) ^ m * μ x) := fun x ↦ by
    have hdiv := div_le_div_of_nonneg_right
      (Real.self_sub_one_le_mul_log (mul_nonneg hpow.le (hμ.nonneg x))) hpow.le
    have hlhs : ((2 : ℝ) ^ m * μ x - 1) / (2 : ℝ) ^ m = μ x - uniformBoolDist m x := by
      rw [uniformBoolDist_apply, sub_div, mul_div_cancel_left₀ _ hpow.ne', one_div,
        ← zpow_natCast (2 : ℝ) m, zpow_neg]
    have hrhs : (2 : ℝ) ^ m * μ x * Real.log ((2 : ℝ) ^ m * μ x) / (2 : ℝ) ^ m =
        μ x * Real.log ((2 : ℝ) ^ m * μ x) := by
      rw [mul_assoc, mul_div_cancel_left₀ _ hpow.ne']
    rwa [hlhs, hrhs] at hdiv
  calc 0 = (∑ x : Fin m → Bool, μ x) - ∑ x : Fin m → Bool, uniformBoolDist m x := by
          rw [hμ.sum_eq_one, (isProbDist_uniformBoolDist m).sum_eq_one, sub_self]
    _ = ∑ x : Fin m → Bool, (μ x - uniformBoolDist m x) := (Finset.sum_sub_distrib _ _).symm
    _ ≤ ∑ x : Fin m → Bool, μ x * Real.log ((2 : ℝ) ^ m * μ x) :=
          Finset.sum_le_sum fun x _ ↦ hterm x

/-- KL divergence of `Discrepancy.finsetProbDist A` to uniform equals
$\log(2^m / |A|)$ whenever $A : \mathrm{Finset}\,(\mathrm{Fin}\,m \to \mathrm{Bool})$ is
nonempty. -/
theorem klUniform_finsetProbDist {m : ℕ} {A : Finset (Fin m → Bool)} (hA : A.Nonempty) :
    klUniform (finsetProbDist A) = Real.log ((2 : ℝ) ^ m / (A.card : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  rw [klUniform_def]
  have hite : ∀ x : Fin m → Bool,
      (if finsetProbDist A x = 0 then 0
        else finsetProbDist A x * Real.log ((2 : ℝ) ^ m * finsetProbDist A x)) =
      if x ∈ A then (A.card : ℝ)⁻¹ * Real.log ((2 : ℝ) ^ m / (A.card : ℝ)) else 0 := fun x ↦ by
    by_cases hx : x ∈ A
    · simp [hx, inv_ne_zero hcard_pos.ne', div_eq_mul_inv]
    · simp [hx]
  simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]

private lemma sum_fin_succ_bool {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    ∑ z, F z = (∑ x, F (Fin.cons true x)) + (∑ x, F (Fin.cons false x)) := by
  rw [← (Fin.consEquiv (fun _ ↦ Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]; rfl

/-- Conditional distribution on $\mathrm{Fin}\,m \to \mathrm{Bool}$ obtained by conditioning $\mu$
on coordinate $0$ equal to `true` (falling back to `Discrepancy.uniformBoolDist m` when the
`true`-marginal vanishes). -/
noncomputable def condTailTrue {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ) : (Fin m → Bool) → ℝ :=
  let p := ∑ x : Fin m → Bool, μ (Fin.cons true x)
  if p = 0 then uniformBoolDist m else fun x ↦ μ (Fin.cons true x) / p

/-- Explicit definitional formula for `Discrepancy.condTailTrue`. -/
lemma condTailTrue_def {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ) :
    condTailTrue μ =
      let p := ∑ x : Fin m → Bool, μ (Fin.cons true x)
      if p = 0 then uniformBoolDist m else fun x ↦ μ (Fin.cons true x) / p := rfl

/-- Pointwise evaluation of `Discrepancy.condTailTrue`. -/
@[simp, grind =] lemma condTailTrue_apply {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ)
    (x : Fin m → Bool) :
    condTailTrue μ x =
      if (∑ y : Fin m → Bool, μ (Fin.cons true y)) = 0 then uniformBoolDist m x
      else μ (Fin.cons true x) / ∑ y : Fin m → Bool, μ (Fin.cons true y) := by
  dsimp only [condTailTrue]; split_ifs <;> rfl

/-- Conditional distribution on $\mathrm{Fin}\,m \to \mathrm{Bool}$ obtained by conditioning $\mu$
on coordinate $0$ equal to `false` (falling back to `Discrepancy.uniformBoolDist m` when the
`false`-marginal vanishes). -/
noncomputable def condTailFalse {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ) : (Fin m → Bool) → ℝ :=
  let q := ∑ x : Fin m → Bool, μ (Fin.cons false x)
  if q = 0 then uniformBoolDist m else fun x ↦ μ (Fin.cons false x) / q

/-- Explicit definitional formula for `Discrepancy.condTailFalse`. -/
lemma condTailFalse_def {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ) :
    condTailFalse μ =
      let q := ∑ x : Fin m → Bool, μ (Fin.cons false x)
      if q = 0 then uniformBoolDist m else fun x ↦ μ (Fin.cons false x) / q := rfl

/-- Pointwise evaluation of `Discrepancy.condTailFalse`. -/
@[simp, grind =] lemma condTailFalse_apply {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ)
    (x : Fin m → Bool) :
    condTailFalse μ x =
      if (∑ y : Fin m → Bool, μ (Fin.cons false y)) = 0 then uniformBoolDist m x
      else μ (Fin.cons false x) / ∑ y : Fin m → Bool, μ (Fin.cons false y) := by
  dsimp only [condTailFalse]; split_ifs <;> rfl

private lemma sum_cons_true_add_false {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ} (hμ : IsProbDist μ) :
    (∑ x : Fin m → Bool, μ (Fin.cons true x)) +
      (∑ x : Fin m → Bool, μ (Fin.cons false x)) = 1 := by
  rw [← sum_fin_succ_bool μ, hμ.sum_eq_one]

private lemma isProbDist_condBranch {m : ℕ} (f : (Fin m → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    IsProbDist (fun x ↦ if (∑ y, f y) = 0 then uniformBoolDist m x else f x / ∑ y, f y) := by
  by_cases hs : (∑ y, f y) = 0
  · simp only [isProbDist_iff, hs, ↓reduceIte]; exact isProbDist_uniformBoolDist m
  · have hs_nn : 0 ≤ ∑ y, f y := Finset.sum_nonneg fun x _ ↦ hf x
    refine ⟨fun x ↦ ?_, ?_⟩
    · simp only [hs, ↓reduceIte]; exact div_nonneg (hf x) hs_nn
    · simp only [hs, ↓reduceIte, div_eq_mul_inv]; rw [← Finset.sum_mul, mul_inv_cancel₀ hs]

private lemma mul_condBranch_eq {m : ℕ} (f : (Fin m → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (x : Fin m → Bool) :
    (∑ y, f y) * (if (∑ y, f y) = 0 then uniformBoolDist m x else f x / ∑ y, f y) = f x := by
  by_cases hs : (∑ y, f y) = 0
  · simp only [hs, ↓reduceIte, zero_mul]
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hf y).mp hs x (Finset.mem_univ x)).symm
  · simp only [hs, ↓reduceIte, mul_div_cancel₀ _ hs]

/-- `Discrepancy.condTailTrue μ` is a finite probability distribution whenever $\mu$ is. -/
lemma isProbDist_condTailTrue {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ} (hμ : IsProbDist μ) :
    IsProbDist (condTailTrue μ) := by
  rw [funext (condTailTrue_apply μ)]
  exact isProbDist_condBranch (fun x ↦ μ (Fin.cons true x)) fun x ↦ hμ.nonneg (Fin.cons true x)

/-- `Discrepancy.condTailFalse μ` is a finite probability distribution whenever $\mu$ is. -/
lemma isProbDist_condTailFalse {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ} (hμ : IsProbDist μ) :
    IsProbDist (condTailFalse μ) := by
  rw [funext (condTailFalse_apply μ)]
  exact isProbDist_condBranch (fun x ↦ μ (Fin.cons false x)) fun x ↦ hμ.nonneg (Fin.cons false x)

/-- Factorization $\mu(\mathrm{cons}\,\mathrm{true}\,x) = p \cdot \mathrm{condTailTrue}\,\mu\,x$
where $p = \sum_y \mu(\mathrm{cons}\,\mathrm{true}\,y)$. -/
lemma mul_condTailTrue_eq {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ} (hμ : IsProbDist μ)
    (x : Fin m → Bool) :
    (∑ y : Fin m → Bool, μ (Fin.cons true y)) * condTailTrue μ x = μ (Fin.cons true x) := by
  simpa only [condTailTrue_apply] using
    mul_condBranch_eq (fun y ↦ μ (Fin.cons true y)) (fun y ↦ hμ.nonneg (Fin.cons true y)) x

/-- Factorization $\mu(\mathrm{cons}\,\mathrm{false}\,x) = (1 - p) \cdot
\mathrm{condTailFalse}\,\mu\,x$ where $p = \sum_y \mu(\mathrm{cons}\,\mathrm{true}\,y)$. -/
lemma mul_condTailFalse_eq {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ} (hμ : IsProbDist μ)
    (x : Fin m → Bool) :
    (1 - ∑ y : Fin m → Bool, μ (Fin.cons true y)) * condTailFalse μ x = μ (Fin.cons false x) := by
  have hq : 1 - ∑ y : Fin m → Bool, μ (Fin.cons true y) =
      ∑ y : Fin m → Bool, μ (Fin.cons false y) := by linarith [sum_cons_true_add_false hμ]
  rw [hq]; simpa only [condTailFalse_apply] using
    mul_condBranch_eq (fun y ↦ μ (Fin.cons false y)) (fun y ↦ hμ.nonneg (Fin.cons false y)) x

private lemma sum_branch_klUniform {m : ℕ} {c : ℝ} (hc0 : 0 ≤ c) {ν : (Fin m → Bool) → ℝ}
    (hν : IsProbDist ν) :
    ∑ x : Fin m → Bool, (c * ν x) * Real.log ((2 : ℝ) ^ (m + 1) * (c * ν x)) =
      (if c = 0 then 0 else c * Real.log (2 * c)) + c * klUniform ν := by
  by_cases hc : c = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    rw [klUniform_eq_sum_mul_log]
    have hterm : ∀ x : Fin m → Bool,
        (c * ν x) * Real.log ((2 : ℝ) ^ (m + 1) * (c * ν x)) =
          c * (ν x * Real.log (2 * c)) + c * (ν x * Real.log ((2 : ℝ) ^ m * ν x)) := fun x ↦ by
      rcases (hν.nonneg x).eq_or_lt with h0 | hx_pos
      · simp [← h0]
      · rw [show (2 : ℝ) ^ (m + 1) * (c * ν x) = (2 * c) * ((2 : ℝ) ^ m * ν x) by
          rw [pow_succ']; ring, Real.log_mul (by positivity) (by positivity)]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]

/-- **Chain rule for `Discrepancy.klUniform`** under arbitrary conditional decomposition
$\mu(\mathrm{cons}\,\mathrm{false}\,x) = (1 - p)\mu_0(x)$ and
$\mu(\mathrm{cons}\,\mathrm{true}\,x) = p\mu_1(x)$. -/
theorem klUniform_succ_of_eq {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ} (hμ : IsProbDist μ)
    {p : ℝ} {μ₀ μ₁ : (Fin m → Bool) → ℝ} (hμ₀ : IsProbDist μ₀) (hμ₁ : IsProbDist μ₁)
    (hfalse : ∀ x, μ (Fin.cons false x) = (1 - p) * μ₀ x)
    (htrue : ∀ x, μ (Fin.cons true x) = p * μ₁ x) :
    klUniform μ = bernoulliKL p + (1 - p) * klUniform μ₀ + p * klUniform μ₁ := by
  have hp_eq : p = ∑ x : Fin m → Bool, μ (Fin.cons true x) := by
    simp_rw [htrue, ← Finset.mul_sum, hμ₁.sum_eq_one, mul_one]
  have hp0 : 0 ≤ p := hp_eq ▸ Finset.sum_nonneg fun x _ ↦ hμ.nonneg (Fin.cons true x)
  have h1mp0 : 0 ≤ 1 - p := by
    have hq_eq : 1 - p = ∑ x : Fin m → Bool, μ (Fin.cons false x) := by
      simp_rw [hfalse, ← Finset.mul_sum, hμ₀.sum_eq_one, mul_one]
    exact hq_eq ▸ Finset.sum_nonneg fun x _ ↦ hμ.nonneg (Fin.cons false x)
  rw [klUniform_eq_sum_mul_log, sum_fin_succ_bool]
  simp_rw [htrue, hfalse]
  rw [sum_branch_klUniform hp0 hμ₁, sum_branch_klUniform h1mp0 hμ₀, bernoulliKL_def]
  simp only [sub_eq_zero.trans eq_comm]; ring

/-- **Chain rule for `Discrepancy.klUniform`** under `Fin.cons`, splitting at coordinate $0$ into
marginal $p = \sum_x \mu(\mathrm{cons}\,\mathrm{true}\,x)$ and conditional tail distributions
`Discrepancy.condTailFalse μ` and `Discrepancy.condTailTrue μ`. -/
theorem klUniform_succ {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ} (hμ : IsProbDist μ) :
    let p := ∑ x : Fin m → Bool, μ (Fin.cons true x)
    klUniform μ =
      bernoulliKL p + (1 - p) * klUniform (condTailFalse μ) + p * klUniform (condTailTrue μ) :=
  klUniform_succ_of_eq hμ (isProbDist_condTailFalse hμ) (isProbDist_condTailTrue hμ)
    (fun x ↦ (mul_condTailFalse_eq hμ x).symm) (fun x ↦ (mul_condTailTrue_eq hμ x).symm)

end KLUniform

/-! ### Section 5: Marton's Transportation-Entropy Inequality on `{0, 1}^m` -/

section Marton

/-- Optimal $1$-bit coupling on $\mathrm{Bool} \times \mathrm{Bool}$ between $\mathrm{Bernoulli}(p)$
and $\mathrm{Bernoulli}(1/2)$, placing maximum possible mass on the diagonal. -/
noncomputable def bitCoupling (p : ℝ) : Bool × Bool → ℝ
  | (false, false) => min (1 - p) (1 / 2)
  | (false, true) => max (1 / 2 - p) 0
  | (true, false) => max (p - 1 / 2) 0
  | (true, true) => min p (1 / 2)

/-- Explicit definitional formula for `Discrepancy.bitCoupling` at `(false, false)`. -/
@[simp] lemma bitCoupling_false_false (p : ℝ) :
    bitCoupling p (false, false) = min (1 - p) (1 / 2) := rfl

/-- Explicit definitional formula for `Discrepancy.bitCoupling` at `(false, true)`. -/
@[simp] lemma bitCoupling_false_true (p : ℝ) :
    bitCoupling p (false, true) = max (1 / 2 - p) 0 := rfl

/-- Explicit definitional formula for `Discrepancy.bitCoupling` at `(true, false)`. -/
@[simp] lemma bitCoupling_true_false (p : ℝ) :
    bitCoupling p (true, false) = max (p - 1 / 2) 0 := rfl

/-- Explicit definitional formula for `Discrepancy.bitCoupling` at `(true, true)`. -/
@[simp] lemma bitCoupling_true_true (p : ℝ) :
    bitCoupling p (true, true) = min p (1 / 2) := rfl

private lemma bitCoupling_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : Bool × Bool) :
    0 ≤ bitCoupling p q := by rcases q with ⟨_ | _, _ | _⟩ <;> simp [hp0, hp1]

private lemma sum_bitCoupling_snd {p : ℝ} (b₁ : Bool) :
    (∑ b₂ : Bool, bitCoupling p (b₁, b₂)) = if b₁ then p else 1 - p := by
  rw [Fintype.sum_bool]
  cases b₁ <;> by_cases hp : p ≤ 1 / 2 <;> simp [min_def, max_def] <;> split_ifs <;> linarith

private lemma sum_bitCoupling_fst {p : ℝ} (b₂ : Bool) :
    (∑ b₁ : Bool, bitCoupling p (b₁, b₂)) = (1 / 2 : ℝ) := by
  rw [Fintype.sum_bool]
  cases b₂ <;> by_cases hp : p ≤ 1 / 2 <;> simp [min_def, max_def] <;> split_ifs <;> linarith

/-- For $0 \le p \le 1$, `Discrepancy.bitCoupling p` is a coupling of $\mathrm{Bernoulli}(p)$ and
the uniform law on $\mathrm{Bool}$. -/
lemma isCoupling_bitCoupling {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsCoupling (fun b : Bool ↦ if b then p else 1 - p) (fun _ : Bool ↦ (1 / 2 : ℝ))
      (bitCoupling p) :=
  ⟨bitCoupling_nonneg hp0 hp1, sum_bitCoupling_snd, sum_bitCoupling_fst⟩

/-- The disagreement probability under `Discrepancy.bitCoupling p` equals $|p - 1/2|$. -/
lemma sum_bitCoupling_ne (p : ℝ) :
    ∑ q : Bool × Bool, bitCoupling p q * (if q.1 ≠ q.2 then (1 : ℝ) else 0) = |p - 1 / 2| := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  by_cases hp : p ≤ 1 / 2
  · rw [abs_of_nonpos (by linarith)]; simp [max_def]; split_ifs <;> linarith
  · rw [abs_of_pos (by linarith)]; simp [max_def]; split_ifs <;> linarith

private lemma hammingDist_cons_cons {m : ℕ} (b₁ b₂ : Bool) (x₁ x₂ : Fin m → Bool) :
    hammingDist (Fin.cons b₁ x₁ : Fin (m + 1) → Bool) (Fin.cons b₂ x₂) =
      (if b₁ ≠ b₂ then 1 else 0) + hammingDist x₁ x₂ := by
  simp only [hammingDist, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private lemma sqrt_convex_comb_le {p x y : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : (1 - p) * √x + p * √y ≤ √((1 - p) * x + p * y) := by
  have h1mp : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hsq : ((1 - p) * √x + p * √y) ^ 2 ≤ (1 - p) * x + p * y := by
    have hdiff : ((1 - p) * √x + p * √y) ^ 2 =
        (1 - p) ^ 2 * (√x) ^ 2 + p ^ 2 * (√y) ^ 2 + 2 * p * (1 - p) * (√x * √y) := by ring
    rw [hdiff, Real.sq_sqrt hx, Real.sq_sqrt hy]
    nlinarith [mul_nonneg (mul_nonneg hp0 h1mp) (sq_nonneg (√x - √y)), Real.sq_sqrt hx,
      Real.sq_sqrt hy]
  exact (Real.sqrt_sq (add_nonneg (mul_nonneg h1mp (Real.sqrt_nonneg x))
    (mul_nonneg hp0 (Real.sqrt_nonneg y)))).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma sqrt_add_sqrt_mul_le {m A B : ℝ} (hm : 0 ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    √A + √m * √B ≤ √((m + 1) * (A + B)) := by
  have hsq : (√A + √m * √B) ^ 2 ≤ (m + 1) * (A + B) := by
    have h1 : (√A + √m * √B) ^ 2 = (√A) ^ 2 + (√m) ^ 2 * (√B) ^ 2 + 2 * √m * √A * √B := by ring
    have h2 : (√m * √A - √B) ^ 2 = (√m) ^ 2 * (√A) ^ 2 + (√B) ^ 2 - 2 * √m * √A * √B := by ring
    rw [h1, Real.sq_sqrt hA, Real.sq_sqrt hm, Real.sq_sqrt hB]
    rw [Real.sq_sqrt hm, Real.sq_sqrt hA, Real.sq_sqrt hB] at h2
    linarith [sq_nonneg (√m * √A - √B)]
  exact (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg A)
    (mul_nonneg (Real.sqrt_nonneg m) (Real.sqrt_nonneg B)))).symm.trans_le (Real.sqrt_le_sqrt hsq)

private noncomputable def stepCoupling {m : ℕ} (p : ℝ)
    (π₀ π₁ : (Fin m → Bool) × (Fin m → Bool) → ℝ) :
    (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) → ℝ :=
  fun q ↦ bitCoupling p (q.1 0, q.2 0) *
    (if q.1 0 then π₁ (Fin.tail q.1, Fin.tail q.2) else π₀ (Fin.tail q.1, Fin.tail q.2))

private lemma isCoupling_stepCoupling {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ} (hμ : IsProbDist μ)
    {π₀ π₁ : (Fin m → Bool) × (Fin m → Bool) → ℝ}
    (hπ₀ : IsCoupling (condTailFalse μ) (uniformBoolDist m) π₀)
    (hπ₁ : IsCoupling (condTailTrue μ) (uniformBoolDist m) π₁) :
    IsCoupling μ (uniformBoolDist (m + 1))
      (stepCoupling (∑ x : Fin m → Bool, μ (Fin.cons true x)) π₀ π₁) := by
  set p := ∑ x : Fin m → Bool, μ (Fin.cons true x)
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun x _ ↦ hμ.nonneg (Fin.cons true x)
  have hp1 : p ≤ 1 := by
    have hq0 : 0 ≤ ∑ x : Fin m → Bool, μ (Fin.cons false x) :=
      Finset.sum_nonneg fun x _ ↦ hμ.nonneg (Fin.cons false x)
    linarith [sum_cons_true_add_false hμ]
  have hc := isCoupling_bitCoupling hp0 hp1
  refine ⟨fun q ↦ mul_nonneg (hc.nonneg _) (by split_ifs; exacts [hπ₁.nonneg _, hπ₀.nonneg _]),
    fun z₁ ↦ ?_, fun z₂ ↦ ?_⟩
  · rw [sum_fin_succ_bool]
    have ht : ∀ b₂ : Bool, ∑ x₂ : Fin m → Bool, stepCoupling p π₀ π₁ (z₁, Fin.cons b₂ x₂) =
        bitCoupling p (z₁ 0, b₂) *
          (if z₁ 0 then condTailTrue μ (Fin.tail z₁) else condTailFalse μ (Fin.tail z₁)) := by
      intro b₂; simp only [stepCoupling, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum]
      congr 1; split_ifs <;> [exact hπ₁.sum_snd (Fin.tail z₁); exact hπ₀.sum_snd (Fin.tail z₁)]
    rw [ht true, ht false, ← add_mul, ← Fintype.sum_bool (fun b₂ ↦ bitCoupling p (z₁ 0, b₂)),
      hc.sum_snd (z₁ 0)]
    cases hb : z₁ 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mul_condTailFalse_eq hμ (Fin.tail z₁), ← hb, Fin.cons_self_tail z₁]
    · simp only [↓reduceIte]; rw [mul_condTailTrue_eq hμ (Fin.tail z₁), ← hb, Fin.cons_self_tail z₁]
  · rw [sum_fin_succ_bool]
    have hst : ∑ x₁, stepCoupling p π₀ π₁ (Fin.cons true x₁, z₂) =
        bitCoupling p (true, z₂ 0) * uniformBoolDist m (Fin.tail z₂) := by
      simp only [stepCoupling, Fin.cons_zero, Fin.tail_cons, ↓reduceIte, ← Finset.mul_sum,
        hπ₁.sum_fst (Fin.tail z₂)]
    have hsf : ∑ x₁, stepCoupling p π₀ π₁ (Fin.cons false x₁, z₂) =
        bitCoupling p (false, z₂ 0) * uniformBoolDist m (Fin.tail z₂) := by
      simp only [stepCoupling, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ↓reduceIte,
        ← Finset.mul_sum, hπ₀.sum_fst (Fin.tail z₂)]
    rw [hst, hsf, ← add_mul, ← Fintype.sum_bool (fun b₁ ↦ bitCoupling p (b₁, z₂ 0)),
      hc.sum_fst (z₂ 0), one_div, ← uniformBoolDist_succ m (z₂ 0) (Fin.tail z₂),
      Fin.cons_self_tail z₂]

private lemma sum_stepCoupling_hammingDist {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {μ₀ μ₁ : (Fin m → Bool) → ℝ} (hμ₀ : IsProbDist μ₀) (hμ₁ : IsProbDist μ₁)
    {π₀ π₁ : (Fin m → Bool) × (Fin m → Bool) → ℝ}
    (hπ₀ : IsCoupling μ₀ (uniformBoolDist m) π₀)
    (hπ₁ : IsCoupling μ₁ (uniformBoolDist m) π₁) :
    ∑ q : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool),
        stepCoupling p π₀ π₁ q * (hammingDist q.1 q.2 : ℝ) =
      |p - 1 / 2| + ((1 - p) * ∑ q, π₀ q * (hammingDist q.1 q.2 : ℝ) +
          p * ∑ q, π₁ q * (hammingDist q.1 q.2 : ℝ)) := by
  have hc := isCoupling_bitCoupling hp0 hp1
  rw [Fintype.sum_prod_type]; simp_rw [sum_fin_succ_bool]
  have hsplit : ∀ b₁ b₂ : Bool, ∀ x₁ : Fin m → Bool,
      ∑ x₂ : Fin m → Bool, stepCoupling p π₀ π₁ (Fin.cons b₁ x₁, Fin.cons b₂ x₂) *
          (hammingDist (Fin.cons b₁ x₁ : Fin (m + 1) → Bool) (Fin.cons b₂ x₂) : ℝ) =
      bitCoupling p (b₁, b₂) * (if b₁ ≠ b₂ then (1 : ℝ) else 0) *
          (if b₁ then μ₁ x₁ else μ₀ x₁) + bitCoupling p (b₁, b₂) *
          ∑ x₂ : Fin m → Bool,
            (if b₁ then π₁ (x₁, x₂) else π₀ (x₁, x₂)) * (hammingDist x₁ x₂ : ℝ) := by
    intro b₁ b₂ x₁
    have hterm : ∀ x₂ : Fin m → Bool,
        stepCoupling p π₀ π₁ (Fin.cons b₁ x₁, Fin.cons b₂ x₂) *
            (hammingDist (Fin.cons b₁ x₁ : Fin (m + 1) → Bool) (Fin.cons b₂ x₂) : ℝ) =
          bitCoupling p (b₁, b₂) * (if b₁ ≠ b₂ then (1 : ℝ) else 0) *
              (if b₁ then π₁ (x₁, x₂) else π₀ (x₁, x₂)) + bitCoupling p (b₁, b₂) *
              ((if b₁ then π₁ (x₁, x₂) else π₀ (x₁, x₂)) * (hammingDist x₁ x₂ : ℝ)) := by
      intro x₂; dsimp only [stepCoupling]
      simp only [Fin.cons_zero, Fin.tail_cons, hammingDist_cons_cons, Nat.cast_add]
      split_ifs <;> simp <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2; split_ifs <;> [exact hπ₁.sum_snd x₁; exact hπ₀.sum_snd x₁]
  have hsum_b : ∀ b₁ : Bool, ∑ x₁ : Fin m → Bool,
        ((∑ x₂, stepCoupling p π₀ π₁ (Fin.cons b₁ x₁, Fin.cons true x₂) *
            (hammingDist (Fin.cons b₁ x₁ : Fin (m + 1) → Bool) (Fin.cons true x₂) : ℝ)) +
          (∑ x₂, stepCoupling p π₀ π₁ (Fin.cons b₁ x₁, Fin.cons false x₂) *
            (hammingDist (Fin.cons b₁ x₁ : Fin (m + 1) → Bool) (Fin.cons false x₂) : ℝ))) =
      (bitCoupling p (b₁, true) * (if b₁ ≠ true then (1 : ℝ) else 0) +
          bitCoupling p (b₁, false) * (if b₁ ≠ false then (1 : ℝ) else 0)) +
        (if b₁ then p else 1 - p) *
          ∑ q : (Fin m → Bool) × (Fin m → Bool),
            (if b₁ then π₁ q else π₀ q) * (hammingDist q.1 q.2 : ℝ) := by
    intro b₁
    simp_rw [hsplit b₁ true, hsplit b₁ false, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmu : ∑ x₁ : Fin m → Bool, (if b₁ then μ₁ x₁ else μ₀ x₁) = 1 := by
      cases b₁ <;> [simpa using hμ₀.sum_eq_one; simpa using hμ₁.sum_eq_one]
    have hc_sum : bitCoupling p (b₁, true) + bitCoupling p (b₁, false) =
        if b₁ then p else 1 - p := by
      rw [← Fintype.sum_bool (fun b₂ ↦ bitCoupling p (b₁, b₂)), hc.sum_snd b₁]
    have hprod : ∑ x₁, ∑ x₂, (if b₁ then π₁ (x₁, x₂) else π₀ (x₁, x₂)) * (hammingDist x₁ x₂ : ℝ) =
        ∑ q : (Fin m → Bool) × (Fin m → Bool),
          (if b₁ then π₁ q else π₀ q) * (hammingDist q.1 q.2 : ℝ) := by
      rw [Fintype.sum_prod_type]
    rw [hmu, mul_one, mul_one, hprod, ← hc_sum]; ring
  have ht := hsum_b true; have hf := hsum_b false
  simp only [Finset.sum_add_distrib, ne_eq, not_true_eq_false, Bool.true_eq_false,
    Bool.false_eq_true, not_false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one]
    at ht hf
  have hbit : bitCoupling p (true, false) + bitCoupling p (false, true) = |p - 1 / 2| := by
    have hs := sum_bitCoupling_ne p
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hs
    simpa [add_comm] using hs
  simp only [Finset.sum_add_distrib]; linarith

/-- **Marton's transportation-entropy inequality on the binary hypercube**: for every
$m : \mathbb{N}$ and every probability distribution $\mu$ on $\mathrm{Fin}\,m \to \mathrm{Bool}$,
there exists a coupling $\pi$ of $\mu$ and `Discrepancy.uniformBoolDist m` with expected Hamming
distance at most $\sqrt{(m / 2)\,D_{\mathrm{KL}}(\mu \parallel U_m)}$. -/
theorem exists_isCoupling_sum_hammingDist_le (m : ℕ) {μ : (Fin m → Bool) → ℝ}
    (hμ : IsProbDist μ) :
    ∃ π : (Fin m → Bool) × (Fin m → Bool) → ℝ, IsCoupling μ (uniformBoolDist m) π ∧
      ∑ p : (Fin m → Bool) × (Fin m → Bool), π p * (hammingDist p.1 p.2 : ℝ) ≤
        √((m : ℝ) / 2 * klUniform μ) := by
  induction m with
  | zero =>
    refine ⟨fun p ↦ μ p.1 * uniformBoolDist 0 p.2,
      IsCoupling.prod hμ (isProbDist_uniformBoolDist 0), ?_⟩
    have hzero : ∀ p : (Fin 0 → Bool) × (Fin 0 → Bool), hammingDist p.1 p.2 = 0 := fun p ↦ by
      simp [Subsingleton.elim p.1 p.2]
    simp [hzero]
  | succ m ih =>
    set p : ℝ := ∑ x : Fin m → Bool, μ (Fin.cons true x)
    have hp0 : 0 ≤ p := Finset.sum_nonneg fun x _ ↦ hμ.nonneg (Fin.cons true x)
    have h1mp0 : 0 ≤ 1 - p := by
      have hq0 : 0 ≤ ∑ x : Fin m → Bool, μ (Fin.cons false x) :=
        Finset.sum_nonneg fun x _ ↦ hμ.nonneg (Fin.cons false x)
      linarith [sum_cons_true_add_false hμ]
    have hp1 : p ≤ 1 := by linarith
    have hμ₀ := isProbDist_condTailFalse hμ; have hμ₁ := isProbDist_condTailTrue hμ
    obtain ⟨π₀, hπ₀, hE₀⟩ := ih hμ₀; obtain ⟨π₁, hπ₁, hE₁⟩ := ih hμ₁
    refine ⟨stepCoupling p π₀ π₁, isCoupling_stepCoupling hμ hπ₀ hπ₁, ?_⟩
    rw [sum_stepCoupling_hammingDist hp0 hp1 hμ₀ hμ₁ hπ₀ hπ₁]
    have hD₀ := klUniform_nonneg hμ₀; have hD₁ := klUniform_nonneg hμ₁
    have hhead := abs_sub_half_le_sqrt_bernoulliKL_div_two hp0 hp1
    have hfac : ∀ ν : (Fin m → Bool) → ℝ,
        √((m : ℝ) / 2 * klUniform ν) = √(m : ℝ) * √(klUniform ν / 2) := fun ν ↦ by
      rw [show (m : ℝ) / 2 * klUniform ν = (m : ℝ) * (klUniform ν / 2) by ring,
        Real.sqrt_mul (Nat.cast_nonneg m)]
    have h1 := add_le_add (mul_le_mul_of_nonneg_left hE₀ h1mp0) (mul_le_mul_of_nonneg_left hE₁ hp0)
    rw [hfac (condTailFalse μ), hfac (condTailTrue μ)] at h1
    have hconc := sqrt_convex_comb_le hp0 hp1
      (div_nonneg hD₀ zero_le_two) (div_nonneg hD₁ zero_le_two)
    have htail : (1 - p) * ∑ q, π₀ q * (hammingDist q.1 q.2 : ℝ) +
          p * ∑ q, π₁ q * (hammingDist q.1 q.2 : ℝ) ≤
        √(m : ℝ) *
          √(((1 - p) * klUniform (condTailFalse μ) + p * klUniform (condTailTrue μ)) / 2) := by
      have hrhs : (1 - p) * (klUniform (condTailFalse μ) / 2) +
          p * (klUniform (condTailTrue μ) / 2) =
          ((1 - p) * klUniform (condTailFalse μ) + p * klUniform (condTailTrue μ)) / 2 := by ring
      calc (1 - p) * ∑ q, π₀ q * (hammingDist q.1 q.2 : ℝ) +
            p * ∑ q, π₁ q * (hammingDist q.1 q.2 : ℝ)
          ≤ √(m : ℝ) * ((1 - p) * √(klUniform (condTailFalse μ) / 2) +
              p * √(klUniform (condTailTrue μ) / 2)) := by linarith
        _ ≤ √(m : ℝ) * √(((1 - p) * klUniform (condTailFalse μ) +
              p * klUniform (condTailTrue μ)) / 2) := by
            rw [← hrhs]; exact mul_le_mul_of_nonneg_left hconc (Real.sqrt_nonneg _)
    have hcs := sqrt_add_sqrt_mul_le (Nat.cast_nonneg m)
      (div_nonneg (bernoulliKL_nonneg hp0 hp1) zero_le_two)
      (div_nonneg (add_nonneg (mul_nonneg h1mp0 hD₀) (mul_nonneg hp0 hD₁)) zero_le_two)
    have hkl := klUniform_succ hμ; dsimp only at hkl
    have hchain : ((m : ℝ) + 1) * (bernoulliKL p / 2 +
          ((1 - p) * klUniform (condTailFalse μ) + p * klUniform (condTailTrue μ)) / 2) =
        ((m + 1 : ℕ) : ℝ) / 2 * klUniform μ := by push_cast; rw [hkl]; ring
    rw [hchain] at hcs; linarith

end Marton

/-! ### Section 6: Two-Distribution, Hamming-Diameter Corollaries, and Witnesses -/

section Corollaries

/-- **Two-distribution Marton proximity bound**: for any two finite probability distributions
$\mu, \nu$ on $\mathrm{Fin}\,m \to \mathrm{Bool}$, there exist support points $x, y$ with $\mu(x) >
0$, $\nu(y) > 0$, and $d_{\mathrm{H}}(x, y) \le \sqrt{(m/2)\,D_{\mathrm{KL}}(\mu \parallel U_m)} +
\sqrt{(m/2)\,D_{\mathrm{KL}}(\nu \parallel U_m)}$. -/
theorem exists_mem_hammingDist_le_of_isProbDist {m : ℕ} {μ ν : (Fin m → Bool) → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    ∃ x y : Fin m → Bool, 0 < μ x ∧ 0 < ν y ∧
      (hammingDist x y : ℝ) ≤ √((m : ℝ) / 2 * klUniform μ) + √((m : ℝ) / 2 * klUniform ν) := by
  obtain ⟨π₁, hπ₁, hE₁⟩ := exists_isCoupling_sum_hammingDist_le m hμ
  obtain ⟨π₂, hπ₂, hE₂⟩ := exists_isCoupling_sum_hammingDist_le m hν
  let π₂' : (Fin m → Bool) × (Fin m → Bool) → ℝ := fun p ↦ π₂ (p.2, p.1)
  have hπ₂' : IsCoupling (uniformBoolDist m) ν π₂' := hπ₂.symm
  let π : (Fin m → Bool) × (Fin m → Bool) → ℝ := fun p ↦
    ∑ u : Fin m → Bool,
      if uniformBoolDist m u = 0 then 0 else π₁ (p.1, u) * π₂' (u, p.2) / uniformBoolDist m u
  have hπ : IsCoupling μ ν π := hπ₁.comp hπ₂'
  have hE₂' : ∑ p : (Fin m → Bool) × (Fin m → Bool), π₂' p * (hammingDist p.1 p.2 : ℝ) =
      ∑ p : (Fin m → Bool) × (Fin m → Bool), π₂ p * (hammingDist p.1 p.2 : ℝ) := by
    rw [← Equiv.sum_comp (Equiv.prodComm _ _)]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, π₂']; rw [hammingDist_comm]
  have htri : ∑ p : (Fin m → Bool) × (Fin m → Bool), π p * (hammingDist p.1 p.2 : ℝ) ≤
      √((m : ℝ) / 2 * klUniform μ) + √((m : ℝ) / 2 * klUniform ν) := by
    linarith [hπ₁.sum_comp_hammingDist_le hπ₂']
  obtain ⟨⟨x, y⟩, hxy_pos, hdist⟩ := (hπ.isProbDist_prod hμ).exists_pos_le_of_sum_mul_le htri
  have hμx : 0 < μ x := (hπ.sum_snd x) ▸ lt_of_lt_of_le hxy_pos
    (Finset.single_le_sum (fun y' _ ↦ hπ.nonneg (x, y')) (Finset.mem_univ y))
  have hνy : 0 < ν y := (hπ.sum_fst y) ▸ lt_of_lt_of_le hxy_pos
    (Finset.single_le_sum (fun x' _ ↦ hπ.nonneg (x', y)) (Finset.mem_univ x))
  exact ⟨x, y, hμx, hνy, hdist⟩

/-- **Two-set Marton Hamming proximity bound**: any two nonempty subsets $A, B \subseteq
\{0, 1\}^m$ contain points $x \in A$ and $y \in B$ at Hamming distance at most
$\sqrt{(m/2)\log(2^m/|A|)} + \sqrt{(m/2)\log(2^m/|B|)}$. -/
theorem exists_mem_hammingDist_le_of_finset {m : ℕ} {A B : Finset (Fin m → Bool)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, (hammingDist x y : ℝ) ≤
      √((m : ℝ) / 2 * Real.log ((2 : ℝ) ^ m / (A.card : ℝ))) +
        √((m : ℝ) / 2 * Real.log ((2 : ℝ) ^ m / (B.card : ℝ))) := by
  obtain ⟨x, y, hx, hy, hdist⟩ := exists_mem_hammingDist_le_of_isProbDist
    (isProbDist_finsetProbDist hA) (isProbDist_finsetProbDist hB)
  have hxA : x ∈ A := by
    by_contra hnot; rw [finsetProbDist_apply_of_notMem hnot] at hx; exact lt_irrefl _ hx
  have hyB : y ∈ B := by
    by_contra hnot; rw [finsetProbDist_apply_of_notMem hnot] at hy; exact lt_irrefl _ hy
  rw [klUniform_finsetProbDist hA, klUniform_finsetProbDist hB] at hdist
  exact ⟨x, hxA, y, hyB, hdist⟩

private lemma hammingDist_map_not_eq_sub {m : ℕ} (x y : Fin m → Bool) :
    hammingDist x (fun i ↦ !(y i)) = m - hammingDist x y := by
  have hcomp : (Finset.univ.filter fun i : Fin m ↦ x i ≠ !(y i)) =
      Finset.univ \ (Finset.univ.filter fun i : Fin m ↦ x i ≠ y i) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, ne_eq]
    cases x i <;> cases y i <;> simp
  have hcard := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m))
    (Finset.univ.filter fun i : Fin m ↦ x i ≠ y i)
  rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hcard
  rw [hammingDist, hcomp]
  change (Finset.univ \ (Finset.univ.filter fun i : Fin m ↦ x i ≠ y i)).card =
    m - (Finset.univ.filter fun i : Fin m ↦ x i ≠ y i).card
  omega

/-- **Marton Hamming-diameter lower bound**: if a nonempty subset $A \subseteq \{0, 1\}^m$ has
cardinality $|A| \ge 2^m e^{-\varepsilon m}$ with $\varepsilon \ge 0$, then there exist
$x, y \in A$ with $(1 - \sqrt{2\varepsilon}) m \le d_{\mathrm{H}}(x, y)$. -/
theorem exists_mem_hammingDist_ge_of_exp_le_card {m : ℕ} {A : Finset (Fin m → Bool)}
    (hA : A.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (hcard : (2 : ℝ) ^ m * Real.exp (-ε * m) ≤ (A.card : ℝ)) :
    ∃ x ∈ A, ∃ y ∈ A, (1 - √(2 * ε)) * (m : ℝ) ≤ (hammingDist x y : ℝ) := by
  let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
    ⟨fun x i ↦ !(x i), fun x i ↦ !(x i), fun x ↦ by ext i; simp, fun x ↦ by ext i; simp⟩
  obtain ⟨x, hxA, z, hzB, hdist⟩ :=
    exists_mem_hammingDist_le_of_finset hA (hA.map (f := flip.toEmbedding))
  obtain ⟨y, hyA, rfl⟩ := Finset.mem_map.mp hzB
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hlog_le : Real.log ((2 : ℝ) ^ m / (A.card : ℝ)) ≤ ε * (m : ℝ) := by
    have hdiv : (2 : ℝ) ^ m / (A.card : ℝ) ≤ Real.exp (ε * (m : ℝ)) := by
      rw [div_le_iff₀ hA_pos]
      have hmul := mul_le_mul_of_nonneg_right hcard (Real.exp_pos (ε * m)).le
      have hexp : Real.exp (-ε * (m : ℝ)) * Real.exp (ε * (m : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      linarith [show (2 : ℝ) ^ m * Real.exp (-ε * (m : ℝ)) * Real.exp (ε * (m : ℝ)) =
        (2 : ℝ) ^ m by rw [mul_assoc, hexp, mul_one]]
    exact (Real.log_le_log (by positivity) hdiv).trans_eq (Real.log_exp _)
  have hsqrt_le : √((m : ℝ) / 2 * Real.log ((2 : ℝ) ^ m / (A.card : ℝ))) ≤
      √(ε / 2) * (m : ℝ) := by
    have hprod : (m : ℝ) / 2 * Real.log ((2 : ℝ) ^ m / (A.card : ℝ)) ≤ ε / 2 * (m : ℝ) ^ 2 := by
      calc (m : ℝ) / 2 * Real.log ((2 : ℝ) ^ m / (A.card : ℝ))
          ≤ (m : ℝ) / 2 * (ε * (m : ℝ)) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = ε / 2 * (m : ℝ) ^ 2 := by ring
    calc √((m : ℝ) / 2 * Real.log ((2 : ℝ) ^ m / (A.card : ℝ)))
        ≤ √(ε / 2 * (m : ℝ) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = √(ε / 2) * (m : ℝ) := by
          rw [Real.sqrt_mul (div_nonneg hε zero_le_two), Real.sqrt_sq (Nat.cast_nonneg m)]
  have htwo_sqrt : 2 * √(ε / 2) = √(2 * ε) := by
    calc 2 * √(ε / 2) = √(2 ^ 2) * √(ε / 2) := by rw [Real.sqrt_sq zero_le_two]
      _ = √(2 ^ 2 * (ε / 2)) := (Real.sqrt_mul (sq_nonneg 2) _).symm
      _ = √(2 * ε) := by congr 1; ring
  have hflip_dist : (hammingDist x (flip.toEmbedding y) : ℝ) = (m : ℝ) - (hammingDist x y : ℝ) := by
    change (hammingDist x (fun i ↦ !(y i)) : ℝ) = (m : ℝ) - (hammingDist x y : ℝ)
    rw [hammingDist_map_not_eq_sub x y,
      Nat.cast_sub ((hammingDist_le_card_fintype (x := x) (y := y)).trans_eq (Fintype.card_fin m))]
  rw [Finset.card_map, hflip_dist] at hdist
  have h2 : √((m : ℝ) / 2 * Real.log ((2 : ℝ) ^ m / (A.card : ℝ))) +
      √((m : ℝ) / 2 * Real.log ((2 : ℝ) ^ m / (A.card : ℝ))) ≤ √(2 * ε) * (m : ℝ) := by
    calc √((m : ℝ) / 2 * Real.log ((2 : ℝ) ^ m / (A.card : ℝ))) +
          √((m : ℝ) / 2 * Real.log ((2 : ℝ) ^ m / (A.card : ℝ)))
        ≤ √(ε / 2) * (m : ℝ) + √(ε / 2) * (m : ℝ) := add_le_add hsqrt_le hsqrt_le
      _ = (2 * √(ε / 2)) * (m : ℝ) := by ring
      _ = √(2 * ε) * (m : ℝ) := by rw [htwo_sqrt]
  exact ⟨x, hxA, y, hyA, by linarith⟩

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have he4 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 1) (by norm_num [he4] : Real.exp 1 < 2 ^ 2)
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog; linarith

private lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_log zero_lt_two Real.exp_one_gt_two).trans_eq (Real.log_exp 1)

/-- Strict gap witness for Bernoulli Pinsker at $p = 1$: $2(1 - 1/2)^2 < D_{\mathrm{KL}}(1 \parallel
1/2)$. -/
lemma two_mul_sub_half_sq_lt_bernoulliKL_one : 2 * ((1 : ℝ) - 1 / 2) ^ 2 < bernoulliKL 1 := by
  rw [bernoulliKL_one]; linarith [log_two_gt_half]

/-- Domain sharpness witness for Bernoulli Pinsker: outside $[0, 1]$, at $p = 2$, the inequality
$2(p - 1/2)^2 \le D_{\mathrm{KL}}(p \parallel 1/2)$ fails. -/
lemma not_two_mul_sub_half_sq_le_bernoulliKL_two :
    ¬ 2 * ((2 : ℝ) - 1 / 2) ^ 2 ≤ bernoulliKL 2 := by
  have hval : bernoulliKL 2 = 3 * Real.log 2 := by
    rw [bernoulliKL_eq_mul_log]
    rw [show Real.log (2 * (2 : ℝ)) = 2 * Real.log 2 by
      rw [show (2 * (2 : ℝ)) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]
    rw [show Real.log (2 * (1 - (2 : ℝ))) = Real.log 2 by
      rw [show (2 * (1 - (2 : ℝ))) = -(2 : ℝ) by norm_num, Real.log_neg_eq_log]]
    ring
  rw [hval]; linarith [log_two_lt_one]

/-- Non-vacuity witness on $\mathrm{Fin}\,2 \to \mathrm{Bool}$: the uniform distribution on the
half-cube $\{x \mid x_0 = \mathrm{true}\}$ has KL divergence $\log 2$ to uniform and admits a
coupling of expected Hamming distance at most $\sqrt{\log 2} < 1$. -/
lemma exists_isCoupling_sum_hammingDist_le_fin_two_halfCube :
    let A : Finset (Fin 2 → Bool) := Finset.univ.filter fun x ↦ x 0 = true
    klUniform (finsetProbDist A) = Real.log 2 ∧
      ∃ π : (Fin 2 → Bool) × (Fin 2 → Bool) → ℝ,
        IsCoupling (finsetProbDist A) (uniformBoolDist 2) π ∧
          ∑ p, π p * (hammingDist p.1 p.2 : ℝ) ≤ √(Real.log 2) ∧ √(Real.log 2) < 1 := by
  let A : Finset (Fin 2 → Bool) := Finset.univ.filter fun x ↦ x 0 = true
  have hA_ne : A.Nonempty := ⟨fun _ ↦ true, by simp [A]⟩
  have hA_card : A.card = 2 := by decide
  have hkl : klUniform (finsetProbDist A) = Real.log 2 := by
    rw [klUniform_finsetProbDist hA_ne, hA_card]; norm_num
  obtain ⟨π, hπ, hE⟩ := exists_isCoupling_sum_hammingDist_le 2 (isProbDist_finsetProbDist hA_ne)
  rw [hkl] at hE
  have hsqrt_lt : √(Real.log 2) < 1 :=
    (Real.sqrt_lt_sqrt (by linarith [log_two_gt_half]) log_two_lt_one).trans_eq Real.sqrt_one
  exact ⟨hkl, π, hπ, by simpa using hE, hsqrt_lt⟩

/-- Two-distribution witness on $\mathrm{Fin}\,2 \to \mathrm{Bool}$: opposite half-cubes $A_0, A_1$
contain points within Hamming distance $2\sqrt{\log 2}$. -/
lemma exists_mem_hammingDist_le_fin_two_halfCubes :
    let A₀ : Finset (Fin 2 → Bool) := Finset.univ.filter fun x ↦ x 0 = false
    let A₁ : Finset (Fin 2 → Bool) := Finset.univ.filter fun x ↦ x 0 = true
    ∃ x ∈ A₀, ∃ y ∈ A₁, (hammingDist x y : ℝ) ≤ 2 * √(Real.log 2) := by
  let A₀ : Finset (Fin 2 → Bool) := Finset.univ.filter fun x ↦ x 0 = false
  let A₁ : Finset (Fin 2 → Bool) := Finset.univ.filter fun x ↦ x 0 = true
  have hc0 : A₀.card = 2 := by decide
  have hc1 : A₁.card = 2 := by decide
  obtain ⟨x, hx, y, hy, hdist⟩ := exists_mem_hammingDist_le_of_finset (A := A₀) (B := A₁)
    ⟨fun _ ↦ false, by simp [A₀]⟩ ⟨fun _ ↦ true, by simp [A₁]⟩
  rw [hc0, hc1, show ((2 : ℝ) ^ 2 / ((2 : ℕ) : ℝ)) = 2 by norm_num] at hdist
  norm_num at hdist; exact ⟨x, hx, y, hy, by linarith⟩

/-- Sharpness check on $\mathrm{Fin}\,2 \to \mathrm{Bool}$: a singleton $A = \{\mathbf{0}\}$ fails
the $\varepsilon = 0$ density lower bound $4 \le |A|$ and fails to contain two points at Hamming
distance $2$. -/
lemma not_exists_mem_hammingDist_ge_of_singleton_fin_two :
    let A : Finset (Fin 2 → Bool) := {fun _ ↦ false}
    ¬ ((2 : ℝ) ^ 2 * Real.exp (-0 * 2) ≤ (A.card : ℝ)) ∧
      ¬ ∃ x ∈ A, ∃ y ∈ A, (2 : ℝ) ≤ (hammingDist x y : ℝ) := by
  let A : Finset (Fin 2 → Bool) := {fun _ ↦ false}
  refine ⟨by simp, ?_⟩
  rintro ⟨x, hx, y, hy, hdist⟩
  rw [Finset.mem_singleton] at hx hy; subst hx; subst hy; simp at hdist; norm_num at hdist

/-- Exact diameter attainment witness on $\mathrm{Fin}\,4 \to \mathrm{Bool}$: taking $A =
\mathrm{Finset.univ}$ and $\varepsilon = 0$ in `exists_mem_hammingDist_ge_of_exp_le_card` produces
antipodal points at Hamming distance $4$. -/
lemma exists_mem_hammingDist_ge_univ_fin_four :
    ∃ x ∈ (Finset.univ : Finset (Fin 4 → Bool)),
      ∃ y ∈ (Finset.univ : Finset (Fin 4 → Bool)), (4 : ℝ) ≤ (hammingDist x y : ℝ) := by
  simpa using exists_mem_hammingDist_ge_of_exp_le_card (m := 4)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4 → Bool)).Nonempty) le_rfl (by norm_num)

/-- Non-trivial subset witness on $\mathrm{Fin}\,4 \to \mathrm{Bool}$: the half-cube
$A = \{x \mid x_0 = \mathrm{true}\}$ of cardinality $8$ satisfies $2^4 e^{-(1/4) \cdot 4} \le |A|$,
and `exists_mem_hammingDist_ge_of_exp_le_card` certifies a pair in $A$ at Hamming distance strictly
greater than $1$. -/
lemma exists_mem_hammingDist_gt_one_halfCube_fin_four :
    let A : Finset (Fin 4 → Bool) := Finset.univ.filter fun x ↦ x 0 = true
    (2 : ℝ) ^ 4 * Real.exp (-(1 / 4 : ℝ) * 4) ≤ (A.card : ℝ) ∧
      ∃ x ∈ A, ∃ y ∈ A, (1 : ℝ) < (hammingDist x y : ℝ) := by
  let A : Finset (Fin 4 → Bool) := Finset.univ.filter fun x ↦ x 0 = true
  have hA_ne : A.Nonempty := ⟨fun _ ↦ true, by simp [A]⟩
  have hA_card : A.card = 8 := by decide
  have hexp_inv : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ zero_lt_two Real.exp_one_gt_two
  have hcard : (2 : ℝ) ^ 4 * Real.exp (-(1 / 4 : ℝ) * 4) ≤ (A.card : ℝ) := by
    calc (2 : ℝ) ^ 4 * Real.exp (-(1 / 4 : ℝ) * 4) = 16 * Real.exp (-1) := by norm_num
      _ ≤ 16 * (1 / 2) := by linarith
      _ = (A.card : ℝ) := by rw [hA_card]; norm_num
  obtain ⟨x, hx, y, hy, hdist⟩ :=
    exists_mem_hammingDist_ge_of_exp_le_card hA_ne (by norm_num) hcard
  have hsqrt : √(2 * (1 / 4 : ℝ)) < 3 / 4 := by
    have hsq : √((3 / 4 : ℝ) ^ 2) = 3 / 4 := Real.sqrt_sq (by norm_num)
    have hlt := Real.sqrt_lt_sqrt (by norm_num) (show 2 * (1 / 4 : ℝ) < (3 / 4) ^ 2 by norm_num)
    linarith
  exact ⟨hcard, x, hx, y, hy, by linarith⟩

end Corollaries

end Discrepancy
