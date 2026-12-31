module

public import PaperLib.Optimization.GameTheory.CooperativeCore

/-!
# Equitable Core Allocations: Equal Profit Method and Contribution-Based Allocation

This module develops benefit-game adaptations of two minimax linear-programming core-selection
mechanisms for transferable-utility cooperative games under standard Lean axioms:

- **Equal Profit Method (`IsEPMFeasible`, `IsEPMOptimal`, Frisk et al. 2010)**: relative profit
  gains (`relProfitGain`), pairwise relative profit differences (`relProfitDiff`), EPM feasibility
  with strictly positive standalone singleton worths (`IsEPMFeasible.singleton_pos`) and minimax
  optimality, spread nonnegativity (`IsEPMFeasible.alpha_nonneg`), feasibility equivalence with
  core nonemptiness under positive singleton worths (`exists_isEPMFeasible_iff_coreSet_nonempty`),
  Weierstrass compactness attainment of optimal EPM allocations (`exists_isEPMOptimal`), and
  zero-spread proportional-worth characterizations (`isEPMFeasible_zero_iff`,
  `eq_of_isEPMFeasible_zero`).
- **Contribution-Based Allocation (`contribWeight`, `IsCBAFeasible`, `IsCBAOptimal`, Dai & Chen
  2012)**: two-parameter normalized contribution weights (`contribWeight`, `contribWeight_pos`,
  `sum_contribWeight_eq_one`), CBA feasibility with strictly positive weights
  (`IsCBAFeasible.weight_pos`) and minimax optimality, spread nonnegativity
  (`IsCBAFeasible.beta_nonneg`), feasibility equivalence with the nonnegative core under positive
  weights (`exists_isCBAFeasible_iff`, `exists_isCBAFeasible_iff_coreSet_nonempty`), Weierstrass
  compactness attainment (`exists_isCBAOptimal`, `exists_isCBAOptimal_of_singleton_nonneg`), and
  zero-spread closed-form surplus sharing (`isCBAFeasible_zero_iff`,
  `eq_surplusShare_of_isCBAFeasible_zero`).

## Source conventions

Frisk et al. (2010, DOI: 10.1016/j.ejor.2010.01.015) introduce EPM for relative cost savings
subject to cost-core stability. Here the characteristic function gives benefits: core
inequalities are lower bounds on coalition allocations, not upper bounds on costs.
Dai and Chen (2012, DOI: 10.1016/j.cie.2011.11.029) motivate contribution-based profit
allocation. The CBA predicate below uses the local weighted-singleton-surplus criterion
on a nonnegative benefit core. The compactness and algebraic results concern these Lean
models, not a restatement of the full applied allocation models in the cited papers.

## Main declarations

- `CooperativeGame.relProfitGain`, `CooperativeGame.relProfitDiff`,
  `CooperativeGame.relProfitGain_eq_div_sub_one`,
  `CooperativeGame.relProfitGain_sub_eq_relProfitDiff`: relative profit gains and pairwise relative
  profit differences.
- `CooperativeGame.IsEPMFeasible`, `CooperativeGame.IsEPMOptimal`,
  `CooperativeGame.IsEPMFeasible.singleton_pos`, `CooperativeGame.IsEPMFeasible.alpha_nonneg`,
  `CooperativeGame.exists_isEPMFeasible_iff_coreSet_nonempty`,
  `CooperativeGame.not_exists_isEPMFeasible_of_coreSet_eq_empty`,
  `CooperativeGame.exists_isEPMOptimal`, `CooperativeGame.isEPMFeasible_zero_iff`,
  `CooperativeGame.eq_of_isEPMFeasible_zero`: Equal Profit Method feasibility, compactness
  attainment, and zero-spread characterization.
- `CooperativeGame.contribWeight`, `CooperativeGame.contribWeight_pos`,
  `CooperativeGame.contribWeight_pos_of_forall_pos`, `CooperativeGame.sum_contribWeight_eq_one`:
  two-parameter normalized contribution weights.
- `CooperativeGame.IsCBAFeasible`, `CooperativeGame.IsCBAOptimal`,
  `CooperativeGame.IsCBAFeasible.weight_pos`, `CooperativeGame.IsCBAFeasible.beta_nonneg`,
  `CooperativeGame.exists_isCBAFeasible_iff`,
  `CooperativeGame.exists_isCBAFeasible_iff_coreSet_nonempty`,
  `CooperativeGame.not_exists_isCBAFeasible_of_coreSet_eq_empty`,
  `CooperativeGame.exists_isCBAOptimal`,
  `CooperativeGame.exists_isCBAOptimal_of_singleton_nonneg`,
  `CooperativeGame.isCBAFeasible_zero_iff`,
  `CooperativeGame.eq_surplusShare_of_isCBAFeasible_zero`: Contribution-Based Allocation
  feasibility, compactness attainment, and closed-form zero-spread surplus sharing.
-/

public section

namespace CooperativeGame

/-! ### Private topological and pairwise-difference helpers -/

private lemma continuous_finset_sup' {α X : Type*} [TopologicalSpace X] {s : Finset α}
    (hs : s.Nonempty) {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ s.sup' hs (fun a ↦ f a x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma pairwise_sub_le_two_mul_sum_abs {ι : Type*} [Fintype ι] (u : ι → ℝ) (i j : ι) :
    u i - u j ≤ 2 * ∑ k : ι, |u k| := by
  have hi : |u i| ≤ ∑ k : ι, |u k| :=
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (u k)) (Finset.mem_univ i)
  have hj : |u j| ≤ ∑ k : ι, |u k| :=
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (u k)) (Finset.mem_univ j)
  have h1 : u i ≤ |u i| := le_abs_self (u i)
  have h2 : -u j ≤ |u j| := neg_le_abs (u j)
  linarith

private lemma forall_sub_le_zero_iff_eq {ι : Type*} (u : ι → ℝ) :
    (∀ i j : ι, u i - u j ≤ 0) ↔ ∀ i j : ι, u i = u j := by
  constructor
  · intro h i j
    exact le_antisymm (sub_nonpos.mp (h i j)) (sub_nonpos.mp (h j i))
  · intro h i j
    rw [h i j, sub_self]

/-! ### Equal Profit Method (Frisk et al. 2010) -/

section EqualProfitMethod

variable {ι : Type*}

/-- Relative profit gain `(x i - v {i}) / v {i}` of player `i` above its standalone worth
`v {i}`. -/
noncomputable def relProfitGain (v : Finset ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  (x i - v {i}) / v {i}

/-- Definitional unfolding of `relProfitGain`. -/
theorem relProfitGain_def (v : Finset ι → ℝ) (x : ι → ℝ) (i : ι) :
    relProfitGain v x i = (x i - v {i}) / v {i} := by
  rfl

/-- At the standalone payoff profile `k ↦ v {k}`, every player's relative profit gain vanishes. -/
@[simp]
theorem relProfitGain_singleton_self (v : Finset ι → ℝ) (i : ι) :
    relProfitGain v (fun k ↦ v {k}) i = 0 := by
  rw [relProfitGain_def]
  simp

/-- Pairwise relative profit difference `x i / v {i} - x j / v {j}` between players `i` and `j`. -/
noncomputable def relProfitDiff (v : Finset ι → ℝ) (x : ι → ℝ) (i j : ι) : ℝ :=
  x i / v {i} - x j / v {j}

/-- Definitional unfolding of `relProfitDiff`. -/
theorem relProfitDiff_def (v : Finset ι → ℝ) (x : ι → ℝ) (i j : ι) :
    relProfitDiff v x i j = x i / v {i} - x j / v {j} := by
  rfl

/-- Diagonal pairwise relative profit difference vanishes. -/
@[simp, grind =]
theorem relProfitDiff_self (v : Finset ι → ℝ) (x : ι → ℝ) (i : ι) :
    relProfitDiff v x i i = 0 := by
  rw [relProfitDiff_def]
  simp

/-- Antisymmetry of `relProfitDiff` upon swapping players `i` and `j`. -/
theorem relProfitDiff_antisymm (v : Finset ι → ℝ) (x : ι → ℝ) (i j : ι) :
    relProfitDiff v x i j = -relProfitDiff v x j i := by
  rw [relProfitDiff_def, relProfitDiff_def]
  ring

/-- When `v {i} ≠ 0`, `relProfitGain v x i` equals `x i / v {i} - 1`. -/
theorem relProfitGain_eq_div_sub_one {v : Finset ι → ℝ} {x : ι → ℝ} {i : ι}
    (hv : v {i} ≠ 0) :
    relProfitGain v x i = x i / v {i} - 1 := by
  rw [relProfitGain_def, sub_div, div_self hv]

/-- When `v {i} ≠ 0` and `v {j} ≠ 0`, the difference of relative profit gains equals
`relProfitDiff v x i j`. -/
theorem relProfitGain_sub_eq_relProfitDiff {v : Finset ι → ℝ} {x : ι → ℝ} {i j : ι}
    (hvi : v {i} ≠ 0) (hvj : v {j} ≠ 0) :
    relProfitGain v x i - relProfitGain v x j = relProfitDiff v x i j := by
  rw [relProfitGain_eq_div_sub_one hvi, relProfitGain_eq_div_sub_one hvj, relProfitDiff_def]
  ring

section Fintype

variable [Fintype ι]

/-- Feasibility predicate for the benefit-game adaptation of the Frisk et al. (2010)
*Equal Profit Method* (EPM) minimax linear program. Every player has strictly positive
standalone worth `0 < v {i}`, and `(α, x)` satisfies `x i / v {i} - x j / v {j} ≤ α` for all `i, j`,
`x ∈ coreSet v`, and `0 ≤ x i` for all `i`. -/
def IsEPMFeasible (v : Finset ι → ℝ) (α : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i : ι, 0 < v {i}) ∧ (∀ i j : ι, x i / v {i} - x j / v {j} ≤ α) ∧
    IsInCore v x ∧ ∀ i : ι, 0 ≤ x i

/-- Definitional unfolding of `IsEPMFeasible`. -/
theorem isEPMFeasible_def (v : Finset ι → ℝ) (α : ℝ) (x : ι → ℝ) :
    IsEPMFeasible v α x =
      ((∀ i : ι, 0 < v {i}) ∧ (∀ i j : ι, x i / v {i} - x j / v {j} ≤ α) ∧
        IsInCore v x ∧ ∀ i : ι, 0 ≤ x i) := by
  rfl

/-- Characterization of `IsEPMFeasible` via positive singleton worths, spread bounds, core
membership, and coordinate nonnegativity. -/
@[simp, grind =]
theorem isEPMFeasible_iff {v : Finset ι → ℝ} {α : ℝ} {x : ι → ℝ} :
    IsEPMFeasible v α x ↔
      (∀ i : ι, 0 < v {i}) ∧ (∀ i j : ι, x i / v {i} - x j / v {j} ≤ α) ∧
        IsInCore v x ∧ ∀ i : ι, 0 ≤ x i :=
  Iff.rfl

/-- Optimality predicate for the Equal Profit Method: `(α, x)` is EPM-feasible and achieves the
minimum spread `α ≤ α'` among all EPM-feasible pairs `(α', x')`. -/
def IsEPMOptimal (v : Finset ι → ℝ) (α : ℝ) (x : ι → ℝ) : Prop :=
  IsEPMFeasible v α x ∧ ∀ α' x', IsEPMFeasible v α' x' → α ≤ α'

/-- Definitional unfolding of `IsEPMOptimal`. -/
theorem isEPMOptimal_def (v : Finset ι → ℝ) (α : ℝ) (x : ι → ℝ) :
    IsEPMOptimal v α x = (IsEPMFeasible v α x ∧ ∀ α' x', IsEPMFeasible v α' x' → α ≤ α') := by
  rfl

/-- Characterization of `IsEPMOptimal` via feasibility and minimum spread. -/
@[simp, grind =]
theorem isEPMOptimal_iff {v : Finset ι → ℝ} {α : ℝ} {x : ι → ℝ} :
    IsEPMOptimal v α x ↔ IsEPMFeasible v α x ∧ ∀ α' x', IsEPMFeasible v α' x' → α ≤ α' :=
  Iff.rfl

/-- Strict positivity of standalone singleton worths from `IsEPMFeasible`. -/
theorem IsEPMFeasible.singleton_pos {v : Finset ι → ℝ} {α : ℝ} {x : ι → ℝ}
    (h : IsEPMFeasible v α x) (i : ι) :
    0 < v {i} :=
  (isEPMFeasible_iff.mp h).1 i

/-- Pairwise relative profit bound from `IsEPMFeasible`. -/
theorem IsEPMFeasible.spread_le {v : Finset ι → ℝ} {α : ℝ} {x : ι → ℝ}
    (h : IsEPMFeasible v α x) (i j : ι) :
    x i / v {i} - x j / v {j} ≤ α :=
  (isEPMFeasible_iff.mp h).2.1 i j

/-- Core membership from `IsEPMFeasible`. -/
theorem IsEPMFeasible.isInCore {v : Finset ι → ℝ} {α : ℝ} {x : ι → ℝ}
    (h : IsEPMFeasible v α x) :
    IsInCore v x :=
  (isEPMFeasible_iff.mp h).2.2.1

/-- Coordinate nonnegativity from `IsEPMFeasible`. -/
theorem IsEPMFeasible.nonneg {v : Finset ι → ℝ} {α : ℝ} {x : ι → ℝ}
    (h : IsEPMFeasible v α x) (i : ι) :
    0 ≤ x i :=
  (isEPMFeasible_iff.mp h).2.2.2 i

/-- Over a nonempty player set, any EPM-feasible spread bound `α` is nonnegative. -/
theorem IsEPMFeasible.alpha_nonneg [Nonempty ι] {v : Finset ι → ℝ} {α : ℝ} {x : ι → ℝ}
    (h : IsEPMFeasible v α x) :
    0 ≤ α := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hself := h.spread_le i i
  linarith

/-- If Gillies' core is empty, no EPM-feasible pair exists. -/
theorem not_exists_isEPMFeasible_of_coreSet_eq_empty {v : Finset ι → ℝ}
    (hempty : coreSet v = ∅) :
    ¬ ∃ α x, IsEPMFeasible v α x := by
  rintro ⟨α, x, h⟩
  have hmem : x ∈ coreSet v := isInCore_iff.mp h.isInCore
  rw [hempty] at hmem
  exact Set.notMem_empty x hmem

/-- When every player has strictly positive standalone worth `0 < v {i}`, an EPM-feasible pair
exists if and only if Gillies' core `coreSet v` is nonempty. -/
theorem exists_isEPMFeasible_iff_coreSet_nonempty {v : Finset ι → ℝ}
    (hv : ∀ i : ι, 0 < v {i}) :
    (∃ α x, IsEPMFeasible v α x) ↔ (coreSet v).Nonempty := by
  constructor
  · rintro ⟨α, x, h⟩
    exact ⟨x, isInCore_iff.mp h.isInCore⟩
  · rintro ⟨x, hx⟩
    have hxc : IsInCore v x := isInCore_iff.mpr hx
    refine ⟨2 * ∑ k : ι, |x k / v {k}|, x,
      isEPMFeasible_iff.mpr ⟨hv, ?_, hxc, fun i ↦ (hv i).le.trans (hxc.singleton_le i)⟩⟩
    intro i j
    exact pairwise_sub_le_two_mul_sum_abs (fun k ↦ x k / v {k}) i j

/-- **Weierstrass Compactness Attainment for EPM**: over a nonempty player set with positive
singleton worths `0 < v {i}`, if `coreSet v` is nonempty, then an EPM-optimal core allocation
exists. -/
theorem exists_isEPMOptimal [Nonempty ι] {v : Finset ι → ℝ} (hv : ∀ i : ι, 0 < v {i})
    (hne : (coreSet v).Nonempty) :
    ∃ α x, IsEPMOptimal v α x := by
  have hp_ne : (Finset.univ ×ˢ Finset.univ : Finset (ι × ι)).Nonempty :=
    Finset.univ_nonempty.product Finset.univ_nonempty
  let spread : (ι → ℝ) → ℝ := fun x ↦
    (Finset.univ ×ˢ Finset.univ).sup' hp_ne fun p ↦ x p.1 / v {p.1} - x p.2 / v {p.2}
  have hcont : Continuous spread := by
    refine continuous_finset_sup' hp_ne fun p _ ↦ ?_
    have h1 : Continuous fun x : ι → ℝ ↦ x p.1 := continuous_apply p.1
    have h2 : Continuous fun x : ι → ℝ ↦ x p.2 := continuous_apply p.2
    exact (h1.div_const (v {p.1})).sub (h2.div_const (v {p.2}))
  obtain ⟨x, hx_mem, hx_min⟩ := (isCompact_coreSet v).exists_isMinOn hne hcont.continuousOn
  have hxc : IsInCore v x := isInCore_iff.mpr hx_mem
  refine ⟨spread x, x, isEPMOptimal_iff.mpr
    ⟨isEPMFeasible_iff.mpr ⟨hv, ?_, hxc, fun i ↦ (hv i).le.trans (hxc.singleton_le i)⟩, ?_⟩⟩
  · intro i j
    exact Finset.le_sup' (f := fun p : ι × ι ↦ x p.1 / v {p.1} - x p.2 / v {p.2}) (b := (i, j))
      (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩)
  · intro α' x' h'
    have hx'_le : spread x ≤ spread x' := hx_min (isInCore_iff.mp h'.isInCore)
    have hα' : spread x' ≤ α' :=
      Finset.sup'_le hp_ne _ fun p _ ↦ h'.spread_le p.1 p.2
    exact hx'_le.trans hα'

/-- Zero-spread EPM feasibility holds if and only if standalone worths are strictly positive and
`x` is a nonnegative core allocation whose relative payoffs `x i / v {i}` are equal across all
players. -/
theorem isEPMFeasible_zero_iff {v : Finset ι → ℝ} {x : ι → ℝ} :
    IsEPMFeasible v 0 x ↔
      (∀ i : ι, 0 < v {i}) ∧ (∀ i j : ι, x i / v {i} = x j / v {j}) ∧
        IsInCore v x ∧ ∀ i : ι, 0 ≤ x i := by
  rw [isEPMFeasible_iff, forall_sub_le_zero_iff_eq (fun i ↦ x i / v {i})]

/-- Closed-form proportional-worth formula for any zero-spread EPM-feasible allocation. -/
theorem eq_of_isEPMFeasible_zero {v : Finset ι → ℝ} {x : ι → ℝ}
    (h0 : IsEPMFeasible v 0 x) (i : ι) :
    x i = v {i} * (v Finset.univ / ∑ k : ι, v {k}) := by
  have hvk : ∀ k : ι, v {k} ≠ 0 := fun k ↦ (h0.singleton_pos k).ne'
  have hsum_pos : 0 < ∑ k : ι, v {k} :=
    Finset.sum_pos (fun k _ ↦ h0.singleton_pos k) ⟨i, Finset.mem_univ i⟩
  have hsum : ∑ k : ι, v {k} ≠ 0 := hsum_pos.ne'
  rcases isEPMFeasible_zero_iff.mp h0 with ⟨_, heq, hcore, _⟩
  have hxk : ∀ k : ι, x k = v {k} * (x i / v {i}) := by
    intro k
    have hk := heq k i
    rw [div_eq_iff (hvk k)] at hk
    linarith
  have heff : ∑ k : ι, x k = v Finset.univ := isEfficient_iff.mp hcore.isEfficient
  have htot : (∑ k : ι, v {k}) * (x i / v {i}) = v Finset.univ := by
    rw [Finset.sum_mul, ← Finset.sum_congr rfl fun k _ ↦ hxk k, heff]
  have hratio : x i / v {i} = v Finset.univ / ∑ k : ι, v {k} := by
    rw [eq_div_iff hsum]
    linarith
  rw [← hratio]
  exact (mul_div_cancel₀ (x i) (hvk i)).symm

end Fintype

end EqualProfitMethod

/-! ### Contribution-Based Allocation (Dai & Chen 2012) -/

section ContributionBasedAllocation

variable {ι : Type*} [Fintype ι]

/-- Two-parameter normalized contribution weight in the local CBA adaptation of Dai–Chen (2012):
`(θ₁ * c i + θ₂ * R i) / (θ₁ * ∑ k, c k + θ₂ * ∑ k, R k)` for player `i`. -/
noncomputable def contribWeight (θ₁ θ₂ : ℝ) (c R : ι → ℝ) (i : ι) : ℝ :=
  (θ₁ * c i + θ₂ * R i) / (θ₁ * ∑ k, c k + θ₂ * ∑ k, R k)

/-- Definitional unfolding of `contribWeight`. -/
theorem contribWeight_def (θ₁ θ₂ : ℝ) (c R : ι → ℝ) (i : ι) :
    contribWeight θ₁ θ₂ c R i =
      (θ₁ * c i + θ₂ * R i) / (θ₁ * ∑ k, c k + θ₂ * ∑ k, R k) := by
  rfl

/-- Strict positivity of `contribWeight θ₁ θ₂ c R i` under positive numerator and denominator. -/
theorem contribWeight_pos {θ₁ θ₂ : ℝ} {c R : ι → ℝ} {i : ι}
    (hnum : 0 < θ₁ * c i + θ₂ * R i)
    (hden : 0 < θ₁ * ∑ k, c k + θ₂ * ∑ k, R k) :
    0 < contribWeight θ₁ θ₂ c R i := by
  rw [contribWeight_def]
  exact div_pos hnum hden

/-- Strict positivity of `contribWeight θ₁ θ₂ c R i` whenever `0 < θ₁ * c k + θ₂ * R k` for every
player `k`. -/
theorem contribWeight_pos_of_forall_pos {θ₁ θ₂ : ℝ} {c R : ι → ℝ}
    (hpos : ∀ k : ι, 0 < θ₁ * c k + θ₂ * R k) (i : ι) :
    0 < contribWeight θ₁ θ₂ c R i := by
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  have hsum : 0 < ∑ k : ι, (θ₁ * c k + θ₂ * R k) :=
    Finset.sum_pos (fun k _ ↦ hpos k) hne
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  exact contribWeight_pos (hpos i) hsum

/-- Whenever the aggregate denominator `θ₁ * ∑ k, c k + θ₂ * ∑ k, R k` is nonzero, the contribution
weights sum to `1`. -/
theorem sum_contribWeight_eq_one {θ₁ θ₂ : ℝ} {c R : ι → ℝ}
    (hden : θ₁ * ∑ k, c k + θ₂ * ∑ k, R k ≠ 0) :
    ∑ i : ι, contribWeight θ₁ θ₂ c R i = 1 := by
  simp_rw [contribWeight_def, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  exact mul_inv_cancel₀ hden

/-- Feasibility predicate for the local *Contribution-Based Allocation* (CBA) minimax
program inspired by Dai–Chen (2012), with weight vector `w : ι → ℝ`: every player has strictly
positive contribution weight `0 < w i`, and `(β, x)` satisfies
`(x i - v {i}) / w i - (x j - v {j}) / w j ≤ β` for all `i, j`, `x ∈ coreSet v`, and
`0 ≤ x i` for all `i`. -/
def IsCBAFeasible (v : Finset ι → ℝ) (w : ι → ℝ) (β : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i : ι, 0 < w i) ∧
    (∀ i j : ι, (x i - v {i}) / w i - (x j - v {j}) / w j ≤ β) ∧
    IsInCore v x ∧ ∀ i : ι, 0 ≤ x i

/-- Definitional unfolding of `IsCBAFeasible`. -/
theorem isCBAFeasible_def (v : Finset ι → ℝ) (w : ι → ℝ) (β : ℝ) (x : ι → ℝ) :
    IsCBAFeasible v w β x =
      ((∀ i : ι, 0 < w i) ∧
        (∀ i j : ι, (x i - v {i}) / w i - (x j - v {j}) / w j ≤ β) ∧
        IsInCore v x ∧ ∀ i : ι, 0 ≤ x i) := by
  rfl

/-- Characterization of `IsCBAFeasible` via positive weights, weighted-surplus bounds, core
membership, and coordinate nonnegativity. -/
@[simp, grind =]
theorem isCBAFeasible_iff {v : Finset ι → ℝ} {w : ι → ℝ} {β : ℝ} {x : ι → ℝ} :
    IsCBAFeasible v w β x ↔
      (∀ i : ι, 0 < w i) ∧
        (∀ i j : ι, (x i - v {i}) / w i - (x j - v {j}) / w j ≤ β) ∧
        IsInCore v x ∧ ∀ i : ι, 0 ≤ x i :=
  Iff.rfl

/-- Optimality predicate for Contribution-Based Allocation: `(β, x)` is CBA-feasible for `(v, w)`
and achieves the minimum spread `β ≤ β'` among all CBA-feasible pairs `(β', x')`. -/
def IsCBAOptimal (v : Finset ι → ℝ) (w : ι → ℝ) (β : ℝ) (x : ι → ℝ) : Prop :=
  IsCBAFeasible v w β x ∧ ∀ β' x', IsCBAFeasible v w β' x' → β ≤ β'

/-- Definitional unfolding of `IsCBAOptimal`. -/
theorem isCBAOptimal_def (v : Finset ι → ℝ) (w : ι → ℝ) (β : ℝ) (x : ι → ℝ) :
    IsCBAOptimal v w β x =
      (IsCBAFeasible v w β x ∧ ∀ β' x', IsCBAFeasible v w β' x' → β ≤ β') := by
  rfl

/-- Characterization of `IsCBAOptimal` via feasibility and minimum spread. -/
@[simp, grind =]
theorem isCBAOptimal_iff {v : Finset ι → ℝ} {w : ι → ℝ} {β : ℝ} {x : ι → ℝ} :
    IsCBAOptimal v w β x ↔
      IsCBAFeasible v w β x ∧ ∀ β' x', IsCBAFeasible v w β' x' → β ≤ β' :=
  Iff.rfl

/-- Strict positivity of contribution weights from `IsCBAFeasible`. -/
theorem IsCBAFeasible.weight_pos {v : Finset ι → ℝ} {w : ι → ℝ} {β : ℝ} {x : ι → ℝ}
    (h : IsCBAFeasible v w β x) (i : ι) :
    0 < w i :=
  (isCBAFeasible_iff.mp h).1 i

/-- Pairwise weighted-surplus bound from `IsCBAFeasible`. -/
theorem IsCBAFeasible.spread_le {v : Finset ι → ℝ} {w : ι → ℝ} {β : ℝ} {x : ι → ℝ}
    (h : IsCBAFeasible v w β x) (i j : ι) :
    (x i - v {i}) / w i - (x j - v {j}) / w j ≤ β :=
  (isCBAFeasible_iff.mp h).2.1 i j

/-- Core membership from `IsCBAFeasible`. -/
theorem IsCBAFeasible.isInCore {v : Finset ι → ℝ} {w : ι → ℝ} {β : ℝ} {x : ι → ℝ}
    (h : IsCBAFeasible v w β x) :
    IsInCore v x :=
  (isCBAFeasible_iff.mp h).2.2.1

/-- Coordinate nonnegativity from `IsCBAFeasible`. -/
theorem IsCBAFeasible.nonneg {v : Finset ι → ℝ} {w : ι → ℝ} {β : ℝ} {x : ι → ℝ}
    (h : IsCBAFeasible v w β x) (i : ι) :
    0 ≤ x i :=
  (isCBAFeasible_iff.mp h).2.2.2 i

/-- Over a nonempty player set, any CBA-feasible spread bound `β` is nonnegative. -/
theorem IsCBAFeasible.beta_nonneg [Nonempty ι] {v : Finset ι → ℝ} {w : ι → ℝ} {β : ℝ} {x : ι → ℝ}
    (h : IsCBAFeasible v w β x) :
    0 ≤ β := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hself := h.spread_le i i
  linarith

/-- If Gillies' core is empty, no CBA-feasible pair exists. -/
theorem not_exists_isCBAFeasible_of_coreSet_eq_empty {v : Finset ι → ℝ} {w : ι → ℝ}
    (hempty : coreSet v = ∅) :
    ¬ ∃ β x, IsCBAFeasible v w β x := by
  rintro ⟨β, x, h⟩
  have hmem : x ∈ coreSet v := isInCore_iff.mp h.isInCore
  rw [hempty] at hmem
  exact Set.notMem_empty x hmem

/-- Under strictly positive contribution weights `0 < w i`, a CBA-feasible pair `(β, x)` exists if
and only if the nonnegative core `coreSet v ∩ {x | ∀ i, 0 ≤ x i}` is nonempty. -/
theorem exists_isCBAFeasible_iff {v : Finset ι → ℝ} {w : ι → ℝ} (hw : ∀ i : ι, 0 < w i) :
    (∃ β x, IsCBAFeasible v w β x) ↔ (coreSet v ∩ {x | ∀ i, 0 ≤ x i}).Nonempty := by
  constructor
  · rintro ⟨β, x, h⟩
    exact ⟨x, isInCore_iff.mp h.isInCore, h.nonneg⟩
  · rintro ⟨x, hx_core, hx_nonneg⟩
    refine ⟨2 * ∑ k : ι, |(x k - v {k}) / w k|, x,
      isCBAFeasible_iff.mpr ⟨hw, ?_, isInCore_iff.mpr hx_core, hx_nonneg⟩⟩
    intro i j
    exact pairwise_sub_le_two_mul_sum_abs (fun k ↦ (x k - v {k}) / w k) i j

/-- Under strictly positive contribution weights `0 < w i` and nonnegative standalone worths
`0 ≤ v {i}`, a CBA-feasible pair exists if and only if `coreSet v` is nonempty. -/
theorem exists_isCBAFeasible_iff_coreSet_nonempty {v : Finset ι → ℝ} {w : ι → ℝ}
    (hw : ∀ i : ι, 0 < w i) (hv : ∀ i : ι, 0 ≤ v {i}) :
    (∃ β x, IsCBAFeasible v w β x) ↔ (coreSet v).Nonempty := by
  rw [exists_isCBAFeasible_iff hw]
  constructor
  · rintro ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    have hxc : IsInCore v x := isInCore_iff.mpr hx
    exact ⟨x, hx, fun i ↦ (hv i).trans (hxc.singleton_le i)⟩

/-- **Weierstrass Compactness Attainment for CBA**: over a nonempty player set with strictly
positive weights `0 < w i`, whenever the nonnegative core `coreSet v ∩ {x | ∀ i, 0 ≤ x i}` is
nonempty, a CBA-optimal pair `(β, x)` exists. -/
theorem exists_isCBAOptimal [Nonempty ι] {v : Finset ι → ℝ} {w : ι → ℝ}
    (hw : ∀ i : ι, 0 < w i)
    (hne : (coreSet v ∩ {x | ∀ i, 0 ≤ x i}).Nonempty) :
    ∃ β x, IsCBAOptimal v w β x := by
  have hp_ne : (Finset.univ ×ˢ Finset.univ : Finset (ι × ι)).Nonempty :=
    Finset.univ_nonempty.product Finset.univ_nonempty
  let spread : (ι → ℝ) → ℝ := fun x ↦
    (Finset.univ ×ˢ Finset.univ).sup' hp_ne fun p ↦
      (x p.1 - v {p.1}) / w p.1 - (x p.2 - v {p.2}) / w p.2
  have hcont : Continuous spread := by
    refine continuous_finset_sup' hp_ne fun p _ ↦ ?_
    have h1 : Continuous fun x : ι → ℝ ↦ x p.1 := continuous_apply p.1
    have h2 : Continuous fun x : ι → ℝ ↦ x p.2 := continuous_apply p.2
    exact ((h1.sub continuous_const).div_const (w p.1)).sub
      ((h2.sub continuous_const).div_const (w p.2))
  have hclosed_nonneg : IsClosed {x : ι → ℝ | ∀ i : ι, 0 ≤ x i} := by
    have heq : {x : ι → ℝ | ∀ i : ι, 0 ≤ x i} = ⋂ i : ι, {x : ι → ℝ | 0 ≤ x i} := by
      ext x
      simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have hcomp : IsCompact (coreSet v ∩ {x | ∀ i, 0 ≤ x i}) :=
    (isCompact_coreSet v).inter_right hclosed_nonneg
  obtain ⟨x, ⟨hx_core, hx_nonneg⟩, hx_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨spread x, x, isCBAOptimal_iff.mpr
    ⟨isCBAFeasible_iff.mpr ⟨hw, ?_, isInCore_iff.mpr hx_core, hx_nonneg⟩, ?_⟩⟩
  · intro i j
    exact Finset.le_sup'
      (f := fun p : ι × ι ↦ (x p.1 - v {p.1}) / w p.1 - (x p.2 - v {p.2}) / w p.2) (b := (i, j))
      (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩)
  · intro β' x' h'
    have hx'_le : spread x ≤ spread x' :=
      hx_min ⟨isInCore_iff.mp h'.isInCore, h'.nonneg⟩
    have hβ' : spread x' ≤ β' :=
      Finset.sup'_le hp_ne _ fun p _ ↦ h'.spread_le p.1 p.2
    exact hx'_le.trans hβ'

/-- Specialization of `exists_isCBAOptimal`: when `0 < w i` and `0 ≤ v {i}` for all `i` and
`coreSet v` is nonempty over a nonempty player set, a CBA-optimal core allocation exists. -/
theorem exists_isCBAOptimal_of_singleton_nonneg [Nonempty ι] {v : Finset ι → ℝ} {w : ι → ℝ}
    (hw : ∀ i : ι, 0 < w i) (hv : ∀ i : ι, 0 ≤ v {i}) (hne : (coreSet v).Nonempty) :
    ∃ β x, IsCBAOptimal v w β x := by
  rcases hne with ⟨x, hx⟩
  have hxc : IsInCore v x := isInCore_iff.mpr hx
  exact exists_isCBAOptimal hw ⟨x, hx, fun i ↦ (hv i).trans (hxc.singleton_le i)⟩

/-- Zero-spread CBA feasibility holds if and only if weights are strictly positive and `x` is a
nonnegative core allocation whose weighted surpluses `(x i - v {i}) / w i` are equal across all
players. -/
theorem isCBAFeasible_zero_iff {v : Finset ι → ℝ} {w : ι → ℝ} {x : ι → ℝ} :
    IsCBAFeasible v w 0 x ↔
      (∀ i : ι, 0 < w i) ∧
        (∀ i j : ι, (x i - v {i}) / w i = (x j - v {j}) / w j) ∧
        IsInCore v x ∧ ∀ i : ι, 0 ≤ x i := by
  rw [isCBAFeasible_iff, forall_sub_le_zero_iff_eq (fun i ↦ (x i - v {i}) / w i)]

/-- **Proportional Surplus-Sharing Formula**: when `∑ k, w k = 1`, any zero-spread CBA-feasible
core allocation `x` is uniquely given by `x i = v {i} + w i * (v Finset.univ - ∑ k, v {k})`. -/
theorem eq_surplusShare_of_isCBAFeasible_zero {v : Finset ι → ℝ} {w : ι → ℝ} {x : ι → ℝ}
    (hw_sum : ∑ k : ι, w k = 1) (h0 : IsCBAFeasible v w 0 x) (i : ι) :
    x i = v {i} + w i * (v Finset.univ - ∑ k : ι, v {k}) := by
  have hw_ne : ∀ k : ι, w k ≠ 0 := fun k ↦ (h0.weight_pos k).ne'
  rcases isCBAFeasible_zero_iff.mp h0 with ⟨_, heq, hcore, _⟩
  have hxk : ∀ k : ι, x k - v {k} = w k * ((x i - v {i}) / w i) := by
    intro k
    have hk := heq k i
    rw [div_eq_iff (hw_ne k)] at hk
    linarith
  have heff : ∑ k : ι, x k = v Finset.univ := isEfficient_iff.mp hcore.isEfficient
  have htot : v Finset.univ - ∑ k : ι, v {k} = (x i - v {i}) / w i := by
    calc
      v Finset.univ - ∑ k : ι, v {k}
          = ∑ k : ι, x k - ∑ k : ι, v {k} := by rw [heff]
      _ = ∑ k : ι, (x k - v {k}) := (Finset.sum_sub_distrib x fun k ↦ v {k}).symm
      _ = ∑ k : ι, w k * ((x i - v {i}) / w i) := Finset.sum_congr rfl fun k _ ↦ hxk k
      _ = (∑ k : ι, w k) * ((x i - v {i}) / w i) := (Finset.sum_mul _ _ _).symm
      _ = (x i - v {i}) / w i := by rw [hw_sum, one_mul]
  have hmul : x i - v {i} = w i * (v Finset.univ - ∑ k : ι, v {k}) := by
    rw [htot, mul_div_cancel₀ _ (hw_ne i)]
  linarith

end ContributionBasedAllocation

end CooperativeGame
