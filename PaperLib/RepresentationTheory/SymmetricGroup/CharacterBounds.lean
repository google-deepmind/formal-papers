module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Derangements.Basic
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import PaperLib.RepresentationTheory.SymmetricGroup.DerangementBound
import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker
import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.RepresentationTheory.Symmetric.Four.Basic
import TauCeti.RepresentationTheory.Symmetric.Specht.Completeness
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

/-!
# Asymptotic Character Ratio Bounds for the Symmetric Group

This module formalizes normalized irreducible character ratios
`TauCeti.normalizedSpechtChar μ σ = (TauCeti.spechtChar μ σ : ℝ) / (TauCeti.spechtChar μ 1 : ℝ)`
for the symmetric group $\mathfrak{S}_n = \mathrm{Equiv.Perm}(\mathrm{Fin}\,n)$, proves Roichman's
(1996) uniform character bound and its ergonomic corollaries under standard Lean axioms, proves
Larsen–Shalev's (2008) asymptotic derangement character bound and its normalized ratio form under
standard Lean axioms, and proves base-case evaluations and hypothesis-sharpness counterexamples:

1. **Normalized Specht character ratio and edge-ratio interface**:
   `TauCeti.normalizedSpechtChar`, `TauCeti.partitionEdgeRatio`, conjugation and transpose
   symmetries, and exact evaluations (under standard Lean axioms) on the identity, the trivial and
   sign shapes `(n)` and `(1^n)`, and the standard shape `(m + 1, 1)` (building on
   `TauCeti.spechtChar_singletonSecondRow` from `Kronecker`).
2. **Roichman's uniform character ratio bound (1996)** (`TauCeti.roichman_spechtChar_bound`,
   proved under standard Lean axioms via `PaperLib.Roichman.roichman_spechtChar_bound_proof`, with
   corollaries `TauCeti.roichman_normalizedSpechtChar_bound` and
   `TauCeti.roichman_derangement_exp_bound`) and
   **Larsen–Shalev's derangement character bound (2008)**
   (`TauCeti.larsen_shalev_spechtChar_derangement_bound` and
   `TauCeti.normalizedSpechtChar_derangement_bound`, proved under standard Lean axioms via
   `YoungDiagram.eventually_abs_spechtChar_derangement_le_rpow`).
3. **Sharpness (under standard Lean axioms) and non-vacuity theorems**:
   - Failure of Roichman's bound at $n = 4$ (`TauCeti.not_roichman_spechtChar_bound_four`),
     realized at $\mu = (2, 2) \vdash 4$ and $\sigma = (0\,1)(2\,3)$, establishing sharpness of
     $5 \le n$.
   - Exact derangement evaluation (`TauCeti.abs_normalizedSpechtChar_singletonSecondRow_derangement`
     and `TauCeti.exists_derangement_five_normalizedSpechtChar_eq_inv_four`), showing
     $\lvert \chi^{(m+1,1)}(\sigma) / \chi^{(m+1,1)}(1) \rvert = 1 / (m + 1) = 1 / f^{(m+1,1)}$.

## Main declarations

- `TauCeti.normalizedSpechtChar`, `TauCeti.partitionEdgeRatio`.
- Theorems (under standard Lean axioms):
  `TauCeti.roichman_spechtChar_bound`,
  `TauCeti.roichman_normalizedSpechtChar_bound`,
  `TauCeti.roichman_derangement_exp_bound`,
  `TauCeti.larsen_shalev_spechtChar_derangement_bound`,
  `TauCeti.normalizedSpechtChar_derangement_bound`,
  `TauCeti.spechtChar_singletonSecondRow_of_mem_derangements`,
  `TauCeti.abs_normalizedSpechtChar_singletonSecondRow_derangement`,
  `TauCeti.spechtChar_twoTwo_swap_mul_swap`, `TauCeti.not_roichman_spechtChar_bound_four`,
  `TauCeti.abs_normalizedSpechtChar_four_one_derangement`,
  `TauCeti.exists_derangement_five_normalizedSpechtChar_eq_inv_four`.
-/

@[expose] public section

open scoped BigOperators Nat

namespace TauCeti

/-! ### 1. Normalized Specht Character Ratios and Exact Special Shapes -/

/-- The **normalized irreducible character ratio**
$\widetilde{\chi}^\mu(\sigma) := \chi^\mu(\sigma) / \chi^\mu(1)$ of the Specht module $S^\mu$
evaluated at $\sigma \in \mathfrak{S}_n$. Since $\chi^\mu(1) = \dim_{\mathbb{Q}} S^\mu \ge 1$, the
denominator is strictly positive for every $n \in \mathbb{N}$ and $\mu \vdash n$. -/
noncomputable def normalizedSpechtChar {n : ℕ} (μ : n.Partition) (σ : Equiv.Perm (Fin n)) : ℝ :=
  (spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)

/-- Unfolding formula for `TauCeti.normalizedSpechtChar`. -/
theorem normalizedSpechtChar_def {n : ℕ} (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    normalizedSpechtChar μ σ = (spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ) := rfl

/-- The **edge ratio** $\max(\mu_1 / n,\, (\mu^{\mathsf{T}})_1 / n)$ of a partition $\mu \vdash n$,
measuring the largest relative row or column length of its Young diagram (and equal to $0$ when
$n = 0$). -/
noncomputable def partitionEdgeRatio {n : ℕ} (μ : n.Partition) : ℝ :=
  max (((YoungDiagram.ofPartition μ).rowLen 0 : ℝ) / (n : ℝ))
    (((YoungDiagram.ofPartition μ).colLen 0 : ℝ) / (n : ℝ))

/-- Unfolding formula for `TauCeti.partitionEdgeRatio`. -/
theorem partitionEdgeRatio_def {n : ℕ} (μ : n.Partition) :
    partitionEdgeRatio μ =
      max (((YoungDiagram.ofPartition μ).rowLen 0 : ℝ) / (n : ℝ))
        (((YoungDiagram.ofPartition μ).colLen 0 : ℝ) / (n : ℝ)) := rfl

/-- The real-cast degree `(spechtChar μ 1 : ℝ)` of every Specht module is strictly positive. -/
theorem spechtChar_one_cast_pos {n : ℕ} (μ : n.Partition) : (0 : ℝ) < (spechtChar μ 1 : ℝ) := by
  exact_mod_cast spechtChar_one_pos μ

/-- At the identity permutation, `normalizedSpechtChar μ 1 = 1`. -/
@[simp]
theorem normalizedSpechtChar_one {n : ℕ} (μ : n.Partition) :
    normalizedSpechtChar μ 1 = 1 :=
  div_self (spechtChar_one_cast_pos μ).ne'

/-- Class-function invariance of `normalizedSpechtChar` under conjugation. -/
@[simp]
theorem normalizedSpechtChar_conj {n : ℕ} (μ : n.Partition) (σ τ : Equiv.Perm (Fin n)) :
    normalizedSpechtChar μ (τ * σ * τ⁻¹) = normalizedSpechtChar μ σ := by
  simp [normalizedSpechtChar_def]

/-- For the trivial partition `(n)`, `normalizedSpechtChar (indiscrete n) σ = 1`. -/
@[simp]
theorem normalizedSpechtChar_indiscrete (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    normalizedSpechtChar (_root_.Nat.Partition.indiscrete n) σ = 1 := by
  simp [normalizedSpechtChar_def]

/-- For the sign partition `(1^n)`, `normalizedSpechtChar (ones n) σ = sgn(σ)`. -/
@[simp]
theorem normalizedSpechtChar_ones (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    normalizedSpechtChar (Nat.Partition.ones n) σ = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  simp [normalizedSpechtChar_def]

/-- Conjugate-partition twist for `normalizedSpechtChar`:
$\widetilde{\chi}^{\mu^{\mathsf{T}}}(\sigma) =
\mathrm{sgn}(\sigma)\,\widetilde{\chi}^\mu(\sigma)$. -/
theorem normalizedSpechtChar_conjugate {n : ℕ} (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    normalizedSpechtChar μ.conjugate σ =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * normalizedSpechtChar μ σ := by
  rw [normalizedSpechtChar_def, spechtChar_conjugate, spechtChar_conjugate, map_one, Units.val_one,
    one_mul, Int.cast_mul, mul_div_assoc, ← normalizedSpechtChar_def]

/-- `partitionEdgeRatio` is nonnegative. -/
theorem partitionEdgeRatio_nonneg {n : ℕ} (μ : n.Partition) : 0 ≤ partitionEdgeRatio μ :=
  le_max_of_le_left (by positivity)

/-- `partitionEdgeRatio` is bounded above by `1`. -/
theorem partitionEdgeRatio_le_one {n : ℕ} (μ : n.Partition) : partitionEdgeRatio μ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [partitionEdgeRatio_def]
  · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hr : (YoungDiagram.ofPartition μ).rowLen 0 ≤ n := by
      rw [YoungDiagram.rowLen_ofPartition]
      rcases hsort : μ.parts.sort (· ≥ ·) with _ | ⟨a, tl⟩
      · simp
      · simp only [List.getD_cons_zero]
        have hmem : a ∈ μ.parts.sort (· ≥ ·) := by rw [hsort]; exact List.mem_cons_self
        exact μ.le_of_mem_parts ((Multiset.mem_sort _).mp hmem)
    have hc : (YoungDiagram.ofPartition μ).colLen 0 ≤ n := by
      rw [YoungDiagram.colLen_zero_ofPartition]
      exact μ.card_parts_le
    rw [partitionEdgeRatio_def, max_le_iff, div_le_one hnR, div_le_one hnR]
    exact ⟨by exact_mod_cast hr, by exact_mod_cast hc⟩

/-- `partitionEdgeRatio` is invariant under partition conjugation. -/
@[simp]
theorem partitionEdgeRatio_conjugate {n : ℕ} (μ : n.Partition) :
    partitionEdgeRatio μ.conjugate = partitionEdgeRatio μ := by
  simp [partitionEdgeRatio_def, max_comm]

/-- On any derangement $\sigma \in \mathrm{derangements}(\mathrm{Fin}(m + 2))$, the standard
character satisfies $\chi^{(m+1,1)}(\sigma) = -1$. -/
theorem spechtChar_singletonSecondRow_of_mem_derangements {m : ℕ}
    {σ : Equiv.Perm (Fin (m + 2))} (hσ : σ ∈ derangements (Fin (m + 2))) :
    spechtChar (Nat.Partition.singletonSecondRow m) σ = -1 := by
  have hempty : (Finset.univ.filter fun x : Fin (m + 2) ↦ σ x = x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _
    exact hσ x
  rw [spechtChar_singletonSecondRow, hempty, Finset.card_empty]
  norm_num

/-- On any derangement $\sigma \in \mathrm{derangements}(\mathrm{Fin}(m + 2))$, the normalized
standard character has absolute value $1 / (m + 1) = 1 / \chi^{(m+1,1)}(1)$. -/
theorem abs_normalizedSpechtChar_singletonSecondRow_derangement {m : ℕ}
    {σ : Equiv.Perm (Fin (m + 2))} (hσ : σ ∈ derangements (Fin (m + 2))) :
    |normalizedSpechtChar (Nat.Partition.singletonSecondRow m) σ| = 1 / ((m : ℝ) + 1) := by
  rw [normalizedSpechtChar_def, spechtChar_singletonSecondRow_of_mem_derangements hσ,
    spechtChar_one, finrank_spechtModule_singletonSecondRow]
  push_cast
  rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]

/-! ### 2. Main Character Ratio Bounds: Roichman (1996) and Larsen–Shalev (2008) -/

/-- **Roichman's Character Ratio Bound** (Roichman 1996, *Invent. Math.* **125**):
there exist universal constants $c > 0$ and $q \in (0, 1)$ such that for every integer
$n \ge 5$, every partition $\mu \vdash n$, and every permutation $\sigma \in \mathfrak{S}_n$,
$$\left\lvert \frac{\chi^\mu(\sigma)}{\chi^\mu(1)} \right\rvert
  \le \left(\max\!\left(\frac{\mu_1}{n},\, \frac{(\mu^{\mathsf{T}})_1}{n},\, q\right)\right)^{c \,
  \lvert\mathrm{supp}(\sigma)\rvert}.$$
The domain restriction $n \ge 5$ ($n > 4$ in Roichman 1996) is sharp: at $n = 4$,
$\mu = (2, 2)$, and $\sigma = (0\,1)(2\,3)$ one has
$\lvert\chi^{(2,2)}(\sigma)/\chi^{(2,2)}(1)\rvert = 1$ while
$\max(\mu_1/4, (\mu^{\mathsf{T}})_1/4) = 1/2$ and $\lvert\mathrm{supp}(\sigma)\rvert = 4$
(see `TauCeti.not_roichman_spechtChar_bound_four`). -/
theorem roichman_spechtChar_bound :
    ∃ c q : ℝ, 0 < c ∧ 0 < q ∧ q < 1 ∧
      ∀ ⦃n : ℕ⦄, 5 ≤ n → ∀ (μ : n.Partition) (σ : Equiv.Perm (Fin n)),
        |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| ≤
          (max (max (((YoungDiagram.ofPartition μ).rowLen 0 : ℝ) / (n : ℝ))
            (((YoungDiagram.ofPartition μ).colLen 0 : ℝ) / (n : ℝ))) q) ^
            (c * (σ.supportFinset.card : ℝ)) :=
  PaperLib.Roichman.roichman_spechtChar_bound_proof

/-- **Larsen–Shalev Derangement Character Bound** (Larsen–Shalev 2008, *Invent. Math.* **174**,
specialized to derangements $\sigma \in \mathrm{derangements}(\mathrm{Fin}\,n)$,
where $1$-cycles are absent so the cycle-growth exponent satisfies $E(\sigma) \le 1/2$):
for every $\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that for all $n \ge N$, every
partition $\mu \vdash n$, and every derangement $\sigma \in \mathrm{derangements}(\mathrm{Fin}\,n)$,
$$\lvert \chi^\mu(\sigma) \rvert \le \chi^\mu(1)^{1/2 + \varepsilon}.$$ -/
theorem larsen_shalev_spechtChar_derangement_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ ⦃n : ℕ⦄, N ≤ n →
      ∀ (μ : n.Partition) {σ : Equiv.Perm (Fin n)}, σ ∈ derangements (Fin n) →
        |(spechtChar μ σ : ℝ)| ≤ (spechtChar μ 1 : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  exact YoungDiagram.eventually_abs_spechtChar_derangement_le_rpow

/-! ### 3. Ergonomic Corollaries -/

/-- Roichman's character bound written in terms of `TauCeti.normalizedSpechtChar` and
`TauCeti.partitionEdgeRatio`. -/
theorem roichman_normalizedSpechtChar_bound :
    ∃ c q : ℝ, 0 < c ∧ 0 < q ∧ q < 1 ∧
      ∀ ⦃n : ℕ⦄, 5 ≤ n → ∀ (μ : n.Partition) (σ : Equiv.Perm (Fin n)),
        |normalizedSpechtChar μ σ| ≤
          (max (partitionEdgeRatio μ) q) ^ (c * (σ.supportFinset.card : ℝ)) :=
  roichman_spechtChar_bound

/-- Exponential normalized character bound on derangements derived from Roichman's theorem: there
exist universal constants $c > 0$ and $q \in (0, 1)$ such that for every $n \ge 5$, every
partition $\mu \vdash n$, and every derangement $\sigma \in \mathrm{derangements}(\mathrm{Fin}\,n)$,
$$\lvert \widetilde{\chi}^\mu(\sigma) \rvert \le
  \exp\!\left(-c \cdot \min\!\left(n - \max(\mu_1, (\mu^{\mathsf{T}})_1),\,
    n(1 - q)\right)\right).$$ -/
theorem roichman_derangement_exp_bound :
    ∃ c q : ℝ, 0 < c ∧ 0 < q ∧ q < 1 ∧
      ∀ ⦃n : ℕ⦄, 5 ≤ n → ∀ (μ : n.Partition) {σ : Equiv.Perm (Fin n)},
        σ ∈ derangements (Fin n) →
          |normalizedSpechtChar μ σ| ≤
            Real.exp (-c * min ((n : ℝ) - max ((YoungDiagram.ofPartition μ).rowLen 0 : ℝ)
              ((YoungDiagram.ofPartition μ).colLen 0 : ℝ)) ((n : ℝ) * (1 - q))) := by
  obtain ⟨c, q, hc, hq0, hq1, hroich⟩ := roichman_normalizedSpechtChar_bound
  refine ⟨c, q, hc, hq0, hq1, fun {n} hn μ {σ} hσ ↦ ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hsupp : σ.supportFinset = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_supportFinset_iff, hσ x]
  have hcard : (σ.supportFinset.card : ℝ) = (n : ℝ) := by simp [hsupp]
  let b : ℝ := max (partitionEdgeRatio μ) q
  have hb0 : 0 < b := lt_of_lt_of_le hq0 (le_max_right _ _)
  have hstep1 : |normalizedSpechtChar μ σ| ≤ b ^ (c * (n : ℝ)) := by
    simpa [b, hcard] using hroich hn μ σ
  have h1sub : 1 - b = min ((n : ℝ) - max ((YoungDiagram.ofPartition μ).rowLen 0 : ℝ)
      ((YoungDiagram.ofPartition μ).colLen 0 : ℝ)) ((n : ℝ) * (1 - q)) / (n : ℝ) := by
    have hdiv : max (((YoungDiagram.ofPartition μ).rowLen 0 : ℝ) / (n : ℝ))
        (((YoungDiagram.ofPartition μ).colLen 0 : ℝ) / (n : ℝ)) =
        max ((YoungDiagram.ofPartition μ).rowLen 0 : ℝ)
          ((YoungDiagram.ofPartition μ).colLen 0 : ℝ) / (n : ℝ) := by
      rcases le_total ((YoungDiagram.ofPartition μ).rowLen 0 : ℝ)
        ((YoungDiagram.ofPartition μ).colLen 0 : ℝ) with hle | hle
      · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle hn0.le)]
      · rw [max_eq_left hle, max_eq_left (div_le_div_of_nonneg_right hle hn0.le)]
    have hqdiv : q = ((n : ℝ) * q) / (n : ℝ) := by field_simp
    have hb_eq : b = max (max ((YoungDiagram.ofPartition μ).rowLen 0 : ℝ)
        ((YoungDiagram.ofPartition μ).colLen 0 : ℝ)) ((n : ℝ) * q) / (n : ℝ) := by
      rw [show b = max (partitionEdgeRatio μ) q from rfl, partitionEdgeRatio_def, hdiv]
      conv_lhs => rw [hqdiv]
      rcases le_total (max ((YoungDiagram.ofPartition μ).rowLen 0 : ℝ)
        ((YoungDiagram.ofPartition μ).colLen 0 : ℝ)) ((n : ℝ) * q) with hle | hle
      · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle hn0.le)]
      · rw [max_eq_left hle, max_eq_left (div_le_div_of_nonneg_right hle hn0.le)]
    rw [hb_eq, show (1 : ℝ) - max (max ((YoungDiagram.ofPartition μ).rowLen 0 : ℝ)
        ((YoungDiagram.ofPartition μ).colLen 0 : ℝ)) ((n : ℝ) * q) / (n : ℝ) =
        ((n : ℝ) - max (max ((YoungDiagram.ofPartition μ).rowLen 0 : ℝ)
          ((YoungDiagram.ofPartition μ).colLen 0 : ℝ)) ((n : ℝ) * q)) / (n : ℝ) by field_simp]
    congr 1
    rcases le_total (max ((YoungDiagram.ofPartition μ).rowLen 0 : ℝ)
      ((YoungDiagram.ofPartition μ).colLen 0 : ℝ)) ((n : ℝ) * q) with hle | hle
    · rw [max_eq_right hle, min_eq_right (by linarith)]
      ring
    · rw [max_eq_left hle, min_eq_left (by linarith)]
  have hlog : Real.log b ≤ -(1 - b) := by
    have h := Real.add_one_le_exp (-(1 - b))
    rw [show -(1 - b) + 1 = b by ring] at h
    exact (Real.log_le_iff_le_exp hb0).mpr h
  refine hstep1.trans ?_
  rw [Real.rpow_def_of_pos hb0]
  apply Real.exp_le_exp.mpr
  have hmul : Real.log b * (c * (n : ℝ)) ≤ (-(1 - b)) * (c * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hlog (by positivity)
  refine hmul.trans_eq ?_
  rw [h1sub]
  field_simp

/-- Normalized ratio form of Larsen–Shalev's derangement bound: for every $\varepsilon > 0$ there
exists $N \in \mathbb{N}$ such that for all $n \ge N$, every partition $\mu \vdash n$, and every
derangement $\sigma \in \mathrm{derangements}(\mathrm{Fin}\,n)$,
$$\lvert \widetilde{\chi}^\mu(\sigma) \rvert \le \chi^\mu(1)^{-(1/2 - \varepsilon)}.$$ -/
theorem normalizedSpechtChar_derangement_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ ⦃n : ℕ⦄, N ≤ n → ∀ (μ : n.Partition) {σ : Equiv.Perm (Fin n)},
      σ ∈ derangements (Fin n) →
        |normalizedSpechtChar μ σ| ≤ 1 / (spechtChar μ 1 : ℝ) ^ ((1 : ℝ) / 2 - ε) := by
  obtain ⟨N, hN⟩ := larsen_shalev_spechtChar_derangement_bound ε hε
  refine ⟨N, fun {n} hn μ {σ} hσ ↦ ?_⟩
  have hd : 0 < (spechtChar μ 1 : ℝ) := spechtChar_one_cast_pos μ
  rw [normalizedSpechtChar_def, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  calc
    |(spechtChar μ σ : ℝ)| ≤ (spechtChar μ 1 : ℝ) ^ ((1 : ℝ) / 2 + ε) := hN hn μ hσ
    _ = ((spechtChar μ 1 : ℝ) ^ (-((1 : ℝ) / 2 - ε) + 1)) := by
      congr 1; ring
    _ = 1 / (spechtChar μ 1 : ℝ) ^ ((1 : ℝ) / 2 - ε) * (spechtChar μ 1 : ℝ) := by
      rw [Real.rpow_add_one hd.ne', Real.rpow_neg hd.le, ← one_div]

/-! ### 4. Sharpness (under standard Lean axioms) and Counterexample Theorems -/

/-- The partition $(2, 2) \vdash 4$. -/
def partitionTwoTwo : (4 : ℕ).Partition :=
  _root_.Nat.Partition.ofSums 4 {2, 2} (by simp)

/-- The parts of `TauCeti.partitionTwoTwo` are `{2, 2}`. -/
@[simp]
theorem partitionTwoTwo_parts : partitionTwoTwo.parts = {2, 2} := by
  simp [partitionTwoTwo, Multiset.filter_eq_self]

/-- The decreasingly sorted parts of `TauCeti.partitionTwoTwo` are `[2, 2]`. -/
theorem sort_parts_partitionTwoTwo : partitionTwoTwo.parts.sort (· ≥ ·) = [2, 2] := by
  rw [partitionTwoTwo_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
    Multiset.sort_singleton]

/-- First row length of $(2, 2) \vdash 4$ is $2$. -/
theorem rowLen_zero_partitionTwoTwo :
    (YoungDiagram.ofPartition partitionTwoTwo).rowLen 0 = 2 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_partitionTwoTwo]
  rfl

/-- First column length of $(2, 2) \vdash 4$ is $2$. -/
theorem colLen_zero_partitionTwoTwo :
    (YoungDiagram.ofPartition partitionTwoTwo).colLen 0 = 2 := by
  rw [YoungDiagram.colLen_zero_ofPartition, partitionTwoTwo_parts]
  rfl

/-- Edge ratio of $(2, 2) \vdash 4$ is $1/2$. -/
theorem partitionEdgeRatio_partitionTwoTwo : partitionEdgeRatio partitionTwoTwo = 1 / 2 := by
  rw [partitionEdgeRatio_def, rowLen_zero_partitionTwoTwo, colLen_zero_partitionTwoTwo]
  norm_num

/-- Exact evaluation on $\mathfrak{S}_4$: the $2$-dimensional Specht module $S^{(2,2)}$ has degree
$\chi^{(2,2)}(1) = 2$ and character value $\chi^{(2,2)}((0\,1)(2\,3)) = 2$ on the double
transposition $(0\,1)(2\,3)$. -/
theorem spechtChar_twoTwo_swap_mul_swap :
    spechtChar partitionTwoTwo 1 = 2 ∧
      spechtChar partitionTwoTwo (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) = 2 := by
  let E := symmetricGroupFourTwoDimensionalRepresentation ℚ
  have : E.IsIrreducible :=
    isIrreducible_symmetricGroupFourTwoDimensionalRepresentation (by norm_num)
  obtain ⟨ν, ⟨e⟩, _⟩ := existsUnique_nonempty_equiv_spechtModule E
  have hcharE : ∀ σ : Equiv.Perm (Fin 4), E.character σ = (spechtChar ν σ : ℚ) := fun σ ↦ by
    rw [spechtChar_cast, ← FDRep.character_ρ]
    exact congrFun (Representation.char_iso e) σ
  have hrep0 : symmetricGroupFourClassData.rep ⟨0, by decide⟩ = (1 : Equiv.Perm (Fin 4)) := by
    rw [rep_symmetricGroupFourClassData]; rfl
  have hrep2 : symmetricGroupFourClassData.rep ⟨2, by decide⟩ =
      Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 := by
    rw [rep_symmetricGroupFourClassData]; rfl
  have hE1 : E.character 1 = 2 := by
    have h0 :=
      char_symmetricGroupFourTwoDimensionalRepresentation_symmetricGroupFourClassData_rep
        (k := ℚ) ⟨0, by decide⟩
    rw [hrep0] at h0
    refine h0.trans ?_
    norm_num [Fin.cast, Matrix.cons_val]
  have hEσ : E.character (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) = 2 := by
    have h2 :=
      char_symmetricGroupFourTwoDimensionalRepresentation_symmetricGroupFourClassData_rep
        (k := ℚ) ⟨2, by decide⟩
    rw [hrep2] at h2
    refine h2.trans ?_
    norm_num [Fin.cast, Matrix.cons_val]
  have hν1 : spechtChar ν 1 = 2 := by exact_mod_cast (hcharE 1).symm.trans hE1
  have hνσ : spechtChar ν (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) = 2 := by
    exact_mod_cast (hcharE _).symm.trans hEσ
  -- Identify `ν = partitionTwoTwo` by showing every other partition of `4` has degree `1` or `3`.
  have hν_eq : ν = partitionTwoTwo := by
    have hsum := ν.sum_sort_parts
    have hpos : ∀ x ∈ ν.parts.sort (· ≥ ·), 0 < x := fun x hx ↦
      ν.parts_pos ((Multiset.mem_sort _).mp hx)
    have hsorted := (Multiset.pairwise_sort ν.parts (· ≥ ·)).sortedGE
    suffices hsort : ν.parts.sort (· ≥ ·) = [2, 2] from
      _root_.Nat.Partition.sort_parts_injective (hsort.trans sort_parts_partitionTwoTwo.symm)
    rcases hp : ν.parts.sort (· ≥ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tl⟩⟩⟩⟩
    · simp [hp] at hsum
    · simp only [hp, List.sum_cons, List.sum_nil, add_zero] at hsum
      have hν_ind : ν = _root_.Nat.Partition.indiscrete 4 :=
        _root_.Nat.Partition.ext (by
          rw [← Multiset.sort_eq ν.parts (· ≥ ·), hp, hsum,
            _root_.Nat.Partition.indiscrete_parts (by decide)]; rfl)
      rw [hν_ind, spechtChar_indiscrete] at hν1
      omega
    · simp only [hp, List.sum_cons, List.sum_nil, add_zero] at hsum
      have ha : 0 < a := hpos a (by simp [hp])
      have hb : 0 < b := hpos b (by simp [hp])
      have hba : b ≤ a := by
        rw [hp] at hsorted
        exact List.Pairwise.rel_head_tail hsorted.pairwise (by simp)
      have hab : a = 3 ∧ b = 1 ∨ a = 2 ∧ b = 2 := by omega
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hν_std : ν = Nat.Partition.singletonSecondRow 2 :=
          _root_.Nat.Partition.sort_parts_injective
            (hp.trans (Nat.Partition.sort_parts_singletonSecondRow 2).symm)
        rw [hν_std, spechtChar_one, finrank_spechtModule_singletonSecondRow] at hν1
        omega
      · rfl
    · simp only [hp, List.sum_cons, List.sum_nil, add_zero] at hsum
      have ha : 0 < a := hpos a (by simp [hp])
      have hb : 0 < b := hpos b (by simp [hp])
      have hc : 0 < c := hpos c (by simp [hp])
      have hba : b ≤ a := by
        rw [hp] at hsorted; exact List.Pairwise.rel_head_tail hsorted.pairwise (by simp)
      have hcb : c ≤ b := by
        rw [hp] at hsorted; exact List.Pairwise.rel_head_tail hsorted.pairwise.tail (by simp)
      have habc : a = 2 ∧ b = 1 ∧ c = 1 := by omega
      rcases habc with ⟨rfl, rfl, rfl⟩
      have hconj : ν.conjugate = Nat.Partition.singletonSecondRow 2 := by
        apply _root_.Nat.Partition.sort_parts_injective
        change ν.conjugate.parts.sort (· ≥ ·) =
          (Nat.Partition.singletonSecondRow 2).parts.sort (· ≥ ·)
        rw [_root_.Nat.Partition.conjugate_parts_sort, Nat.Partition.sort_parts_singletonSecondRow]
        have hlen : (YoungDiagram.ofPartition ν).transpose.colLen 0 = 2 := by
          rw [YoungDiagram.colLen_transpose, YoungDiagram.rowLen_ofPartition, hp]; rfl
        rw [YoungDiagram.rowLens, hlen]
        have hc0 : (YoungDiagram.ofPartition ν).transpose.rowLen 0 = 3 := by
          rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_ofPartition,
            ← Multiset.sort_eq ν.parts (· ≥ ·), hp]
          decide
        have hc1 : (YoungDiagram.ofPartition ν).transpose.rowLen 1 = 1 := by
          rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_ofPartition,
            ← Multiset.sort_eq ν.parts (· ≥ ·), hp]
          decide
        simp [List.range_succ, hc0, hc1]
      have hdeg_conj : spechtChar ν.conjugate 1 = 3 := by
        rw [hconj, spechtChar_one, finrank_spechtModule_singletonSecondRow]; norm_num
      rw [spechtChar_conjugate, map_one, Units.val_one, one_mul, hν1] at hdeg_conj
      omega
    · simp only [hp, List.sum_cons] at hsum
      have ha : 0 < a := hpos a (by simp [hp])
      have hb : 0 < b := hpos b (by simp [hp])
      have hc : 0 < c := hpos c (by simp [hp])
      have hd : 0 < d := hpos d (by simp [hp])
      have htl : tl = [] := by
        cases tl with
        | nil => rfl
        | cons f tl' =>
          have hf : 0 < f := hpos f (by simp [hp])
          simp only [List.sum_cons] at hsum
          omega
      subst htl
      simp only [List.sum_nil, add_zero] at hsum
      have habcd : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
      rcases habcd with ⟨rfl, rfl, rfl, rfl⟩
      have hν_ones : ν = Nat.Partition.ones 4 :=
        _root_.Nat.Partition.ext (by
          rw [← Multiset.sort_eq ν.parts (· ≥ ·), hp, Nat.Partition.ones_parts]; rfl)
      rw [hν_ones, spechtChar_ones, map_one, Units.val_one] at hν1
      omega
  subst hν_eq
  exact ⟨hν1, hνσ⟩

/-- **Sharpness of $5 \le n$ in Roichman's character bound**: the bound fails at $n = 4$ for every
choice of $c > 0$ and $q \in (0, 1)$, witnessed by $\mu = (2, 2) \vdash 4$ and the double
transposition $\sigma = (0\,1)(2\,3) \in \mathfrak{S}_4$. -/
theorem not_roichman_spechtChar_bound_four :
    ¬ ∃ c q : ℝ, 0 < c ∧ 0 < q ∧ q < 1 ∧
      ∀ (μ : (4 : ℕ).Partition) (σ : Equiv.Perm (Fin 4)),
        |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| ≤
          (max (max (((YoungDiagram.ofPartition μ).rowLen 0 : ℝ) / 4)
            (((YoungDiagram.ofPartition μ).colLen 0 : ℝ) / 4)) q) ^
            (c * (σ.supportFinset.card : ℝ)) := by
  rintro ⟨c, q, hc, hq0, hq1, hbound⟩
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have h := hbound partitionTwoTwo σ
  obtain ⟨h1, hσ⟩ := spechtChar_twoTwo_swap_mul_swap
  have hsupp : σ.supportFinset.card = 4 := by decide
  rw [h1, hσ, rowLen_zero_partitionTwoTwo, colLen_zero_partitionTwoTwo, hsupp] at h
  norm_num at h
  have hbase_pos : 0 < max (2⁻¹ : ℝ) q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hbase_lt : max (2⁻¹ : ℝ) q < 1 := max_lt (by norm_num) hq1
  have hexp_pos : 0 < c * 4 := by positivity
  have hrpow_lt : (max (2⁻¹ : ℝ) q) ^ (c * 4) < 1 := Real.rpow_lt_one hbase_pos.le hbase_lt hexp_pos
  linarith

/-- Concrete $n = 5$ evaluation: $\lvert\widetilde{\chi}^{(4,1)}(\sigma)\rvert = 1/4$ on every
derangement $\sigma \in \mathrm{derangements}(\mathrm{Fin}\,5)$. -/
theorem abs_normalizedSpechtChar_four_one_derangement
    {σ : Equiv.Perm (Fin 5)} (hσ : σ ∈ derangements (Fin 5)) :
    |normalizedSpechtChar (Nat.Partition.singletonSecondRow 3) σ| = 1 / 4 := by
  have h := abs_normalizedSpechtChar_singletonSecondRow_derangement (m := 3) hσ
  norm_num at h ⊢
  exact h

/-- Concrete non-vacuity witness on $\mathfrak{S}_5$: the $5$-cycle $(0\,1\,2\,3\,4)$ is a
derangement on $\mathrm{Fin}\,5$ on which $\lvert\widetilde{\chi}^{(4,1)}(\sigma)\rvert = 1/4 > 0$,
jointly inhabiting the hypotheses $5 \le n$ and $\sigma \in \mathrm{derangements}(\mathrm{Fin}\,n)$
of both `roichman_spechtChar_bound` and `roichman_derangement_exp_bound`. -/
theorem exists_derangement_five_normalizedSpechtChar_eq_inv_four :
    ∃ σ : Equiv.Perm (Fin 5), σ ∈ derangements (Fin 5) ∧
      |normalizedSpechtChar (Nat.Partition.singletonSecondRow 3) σ| = 1 / 4 := by
  let σ : Equiv.Perm (Fin 5) := Equiv.addRight 1
  have hσ : σ ∈ derangements (Fin 5) := by
    change ∀ x : Fin 5, σ x ≠ x
    decide
  exact ⟨σ, hσ, abs_normalizedSpechtChar_four_one_derangement hσ⟩

end TauCeti
