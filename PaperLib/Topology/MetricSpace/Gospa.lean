module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Generalized Optimal Subpattern Assignment (GOSPA) Metric on Finite Sets

This module formalizes the Generalized Optimal Subpattern Assignment (GOSPA) metric
$d_p^{(c, 2)}$ on finite subsets of a pseudometric space $(\alpha, d)$ for cutoff $c > 0$,
exponent $1 \le p < \infty$, and cardinality mismatch parameter $\alpha_{\mathrm{card}} = 2$.
For finite sets $X, Y \subseteq \alpha$, a partial assignment $\gamma \subseteq X \times Y$ is a
one-to-one partial matching between $X$ and $Y$, and
\[
  d_p^{(c,2)}(X, Y) := \Bigl(\inf_{\gamma \in \Gamma(X, Y)} \Bigl(
    \sum_{(x, y) \in \gamma} d(x, y)^p
    + \frac{c^p}{2}\bigl(|X| - |\gamma| + |Y| - |\gamma|\bigr)
  \Bigr)\Bigr)^{1/p}.
\]

We prove the full metric axioms (nonnegativity, symmetry, identity of indiscernibles on metric
spaces, and the triangle inequality via bipartite path decomposition and Minkowski's inequality),
equivalence with the $c$-truncated single-target distance formulation, exact closed-form
evaluations on empty and singleton finite sets, and concrete nontrivial witnesses on $\mathbb{R}$.

## Main declarations

- `Metric.IsGospaAssignment`, `Metric.isGospaAssignment_iff`,
  `Metric.IsGospaAssignment.empty`, `Metric.IsGospaAssignment.swap`,
  `Metric.IsGospaAssignment.card_le_left`, `Metric.IsGospaAssignment.card_le_right`:
  partial one-to-one assignments between finite sets and their basic bounds.
- `Metric.gospaCost`, `Metric.gospaCost_def`, `Metric.gospaCost_nonneg`,
  `Metric.gospaDistPow`, `Metric.gospaDistPow_def`, `Metric.gospaDistPow_nonneg`,
  `Metric.exists_gospaAssignment_eq_gospaDistPow`:
  assignment cost, infimal $p$-th power GOSPA cost, and finite attainment.
- `Metric.gospaDist`, `Metric.gospaDist_def`, `Metric.gospaDist_nonneg`,
  `Metric.gospaDist_of_not_pos`, `Metric.gospaDist_rpow`,
  `Metric.gospaDist_self`, `Metric.gospaDist_comm`, `Metric.gospaDist_eq_zero_iff`,
  `Metric.gospaDist_triangle`, `Metric.gospaDist_eq_trunc`:
  GOSPA distance $d_p^{(c,2)}$, metric axioms, and equivalence with truncated pair distances.
- `Metric.gospaDist_empty_empty`, `Metric.gospaDist_singleton_empty`,
  `Metric.gospaDist_empty_singleton`, `Metric.gospaDist_singleton_singleton`,
  `Metric.gospaDist_two_singleton_empty`, `Metric.gospaDist_two_empty_singleton`,
  `Metric.gospaDist_two_singleton_singleton_sq`:
  closed-form evaluations on empty and singleton finite sets, including the $p = 2$ squared case.
- `Metric.gospaPseudoMetricSpace`, `Metric.gospaMetricSpace`:
  explicit `PseudoMetricSpace (Finset α)` and `MetricSpace (Finset α)` constructors.
- `Metric.gospaDist_real_pair_witness`, `Metric.gospaDist_real_cutoff_witness`,
  `Metric.gospaDist_real_triangle_strict_witness`:
  concrete nontrivial computations and strict triangle-inequality witnesses on $\mathbb{R}$.

## References

* Marcel Hernandez, Angel Garcia-Fernandez, Simon Maskell, *Non-Myopic Sensor Control for Target
  Search and Track Using a Sample-Based GOSPA Implementation*, arXiv:2308.07088 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Metric

section Assignments

variable {α β : Type*}

/-- A finite subset `γ ⊆ X ×ˢ Y` is a partial GOSPA assignment between `X` and `Y` if it is both
left-unique and right-unique (a partial one-to-one matching). -/
def IsGospaAssignment (X : Finset α) (Y : Finset β) (γ : Finset (α × β)) : Prop :=
  (∀ q ∈ γ, q.1 ∈ X ∧ q.2 ∈ Y) ∧
    (∀ a b₁ b₂, (a, b₁) ∈ γ → (a, b₂) ∈ γ → b₁ = b₂) ∧
    (∀ a₁ a₂ b, (a₁, b) ∈ γ → (a₂, b) ∈ γ → a₁ = a₂)

/-- Characterization of `Metric.IsGospaAssignment`. -/
@[simp, grind =]
lemma isGospaAssignment_iff (X : Finset α) (Y : Finset β) (γ : Finset (α × β)) :
    IsGospaAssignment X Y γ ↔
      (∀ q ∈ γ, q.1 ∈ X ∧ q.2 ∈ Y) ∧
        (∀ a b₁ b₂, (a, b₁) ∈ γ → (a, b₂) ∈ γ → b₁ = b₂) ∧
        (∀ a₁ a₂ b, (a₁, b) ∈ γ → (a₂, b) ∈ γ → a₁ = a₂) :=
  Iff.rfl

/-- The empty matching is always a valid partial assignment. -/
lemma IsGospaAssignment.empty (X : Finset α) (Y : Finset β) :
    IsGospaAssignment X Y ∅ := by
  simp [isGospaAssignment_iff]

/-- Swapping coordinates turns a partial assignment from `X` to `Y` into one from `Y` to `X`. -/
lemma IsGospaAssignment.swap {X : Finset α} {Y : Finset β} {γ : Finset (α × β)}
    (hγ : IsGospaAssignment X Y γ) :
    IsGospaAssignment Y X (γ.map (Equiv.prodComm α β).toEmbedding) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_map.mp hq with ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨(hγ.1 _ hab).2, (hγ.1 _ hab).1⟩
  · intro b a₁ a₂ h₁ h₂
    rcases Finset.mem_map.mp h₁ with ⟨⟨x₁, y₁⟩, hxy₁, e₁⟩
    rcases Finset.mem_map.mp h₂ with ⟨⟨x₂, y₂⟩, hxy₂, e₂⟩
    simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Prod.mk.injEq] at e₁ e₂
    rw [← e₁.2, ← e₂.2]
    exact hγ.2.2 x₁ x₂ b (e₁.1 ▸ hxy₁) (e₂.1 ▸ hxy₂)
  · intro b₁ b₂ a h₁ h₂
    rcases Finset.mem_map.mp h₁ with ⟨⟨x₁, y₁⟩, hxy₁, e₁⟩
    rcases Finset.mem_map.mp h₂ with ⟨⟨x₂, y₂⟩, hxy₂, e₂⟩
    simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Prod.mk.injEq] at e₁ e₂
    rw [← e₁.1, ← e₂.1]
    exact hγ.2.1 a y₁ y₂ (e₁.2 ▸ hxy₁) (e₂.2 ▸ hxy₂)

/-- Every partial assignment `γ` between `X` and `Y` has cardinality at most `X.card`. -/
lemma IsGospaAssignment.card_le_left {X : Finset α} {Y : Finset β} {γ : Finset (α × β)}
    (hγ : IsGospaAssignment X Y γ) : γ.card ≤ X.card := by
  classical
  have hinj : Set.InjOn Prod.fst (γ : Set (α × β)) := by
    intro q₁ hq₁ q₂ hq₂ hfst
    ext
    · exact hfst
    · exact hγ.2.1 q₁.1 q₁.2 q₂.2 hq₁ (hfst ▸ hq₂)
  calc
    γ.card = (γ.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ X.card := Finset.card_le_card fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨q, hq, rfl⟩
      exact (hγ.1 q hq).1

/-- Every partial assignment `γ` between `X` and `Y` has cardinality at most `Y.card`. -/
lemma IsGospaAssignment.card_le_right {X : Finset α} {Y : Finset β} {γ : Finset (α × β)}
    (hγ : IsGospaAssignment X Y γ) : γ.card ≤ Y.card := by
  classical
  have hinj : Set.InjOn Prod.snd (γ : Set (α × β)) := by
    intro q₁ hq₁ q₂ hq₂ hsnd
    ext
    · exact hγ.2.2 q₁.1 q₂.1 q₁.2 hq₁ (hsnd ▸ hq₂)
    · exact hsnd
  calc
    γ.card = (γ.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Y.card := Finset.card_le_card fun b hb ↦ by
      rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
      exact (hγ.1 q hq).2

private lemma gospaAssignment_set_finite (X : Finset α) (Y : Finset β) :
    {γ : Finset (α × β) | IsGospaAssignment X Y γ}.Finite := by
  classical
  refine ((X ×ˢ Y).powerset : Finset (Finset (α × β))).finite_toSet.subset ?_
  intro γ hγ
  simp only [Finset.mem_coe, Finset.mem_powerset, Finset.subset_iff, Finset.mem_product]
  exact fun q hq ↦ hγ.1 q hq

end Assignments

section CostAndDist

variable {α : Type*} [PseudoMetricSpace α]

/-- Unnormalized $p$-th power GOSPA objective of a partial assignment `γ` between `X` and `Y`
with cutoff `c` and exponent `p`. -/
noncomputable def gospaCost (c p : ℝ) (X Y : Finset α) (γ : Finset (α × α)) : ℝ :=
  (∑ q ∈ γ, dist q.1 q.2 ^ p) +
    (c ^ p / 2) * (((X.card : ℝ) - γ.card) + ((Y.card : ℝ) - γ.card))

/-- Definitional unfolding of `Metric.gospaCost`. -/
lemma gospaCost_def (c p : ℝ) (X Y : Finset α) (γ : Finset (α × α)) :
    gospaCost c p X Y γ =
      (∑ q ∈ γ, dist q.1 q.2 ^ p) +
        (c ^ p / 2) * (((X.card : ℝ) - γ.card) + ((Y.card : ℝ) - γ.card)) := by
  rfl

/-- Nonnegativity of `Metric.gospaCost` on valid assignments when `0 ≤ c`. -/
lemma gospaCost_nonneg {c : ℝ} (hc : 0 ≤ c) (p : ℝ) {X Y : Finset α} {γ : Finset (α × α)}
    (hγ : IsGospaAssignment X Y γ) : 0 ≤ gospaCost c p X Y γ := by
  rw [gospaCost_def]
  have hsum : 0 ≤ ∑ q ∈ γ, dist q.1 q.2 ^ p :=
    Finset.sum_nonneg fun q _ ↦ Real.rpow_nonneg dist_nonneg p
  have h1 : (0 : ℝ) ≤ (X.card : ℝ) - γ.card := sub_nonneg.mpr (Nat.cast_le.mpr hγ.card_le_left)
  have h2 : (0 : ℝ) ≤ (Y.card : ℝ) - γ.card := sub_nonneg.mpr (Nat.cast_le.mpr hγ.card_le_right)
  have hc2 : 0 ≤ c ^ p / 2 := div_nonneg (Real.rpow_nonneg hc p) (by norm_num)
  exact add_nonneg hsum (mul_nonneg hc2 (add_nonneg h1 h2))

/-- Infimum of `Metric.gospaCost` over all partial assignments between `X` and `Y`. -/
noncomputable def gospaDistPow (c p : ℝ) (X Y : Finset α) : ℝ :=
  sInf {r : ℝ | ∃ γ, IsGospaAssignment X Y γ ∧ r = gospaCost c p X Y γ}

/-- Definitional unfolding of `Metric.gospaDistPow`. -/
lemma gospaDistPow_def (c p : ℝ) (X Y : Finset α) :
    gospaDistPow c p X Y =
      sInf {r : ℝ | ∃ γ, IsGospaAssignment X Y γ ∧ r = gospaCost c p X Y γ} := by
  rfl

private lemma gospaCost_set_nonempty (c p : ℝ) (X Y : Finset α) :
    {r : ℝ | ∃ γ, IsGospaAssignment X Y γ ∧ r = gospaCost c p X Y γ}.Nonempty :=
  ⟨gospaCost c p X Y ∅, ∅, IsGospaAssignment.empty X Y, rfl⟩

private lemma gospaCost_set_bddBelow {c : ℝ} (hc : 0 ≤ c) (p : ℝ) (X Y : Finset α) :
    BddBelow {r : ℝ | ∃ γ, IsGospaAssignment X Y γ ∧ r = gospaCost c p X Y γ} := by
  refine ⟨0, ?_⟩
  rintro r ⟨γ, hγ, rfl⟩
  exact gospaCost_nonneg hc p hγ

/-- Every valid partial assignment attains an upper bound on `Metric.gospaDistPow`. -/
private lemma gospaDistPow_le_of_isGospaAssignment {c : ℝ} (hc : 0 ≤ c) (p : ℝ)
    {X Y : Finset α} {γ : Finset (α × α)} (hγ : IsGospaAssignment X Y γ) :
    gospaDistPow c p X Y ≤ gospaCost c p X Y γ :=
  csInf_le (gospaCost_set_bddBelow hc p X Y) ⟨γ, hγ, rfl⟩

/-- Every lower bound over all valid partial assignments bounds `Metric.gospaDistPow` below. -/
private lemma le_gospaDistPow_of_forall (c p : ℝ) (X Y : Finset α) {r : ℝ}
    (hr : ∀ γ, IsGospaAssignment X Y γ → r ≤ gospaCost c p X Y γ) :
    r ≤ gospaDistPow c p X Y :=
  le_csInf (gospaCost_set_nonempty c p X Y) (by rintro _ ⟨γ, hγ, rfl⟩; exact hr γ hγ)

/-- There exists a partial assignment realizing `Metric.gospaDistPow`. -/
theorem exists_gospaAssignment_eq_gospaDistPow {c : ℝ} (hc : 0 ≤ c) (p : ℝ)
    (X Y : Finset α) :
    ∃ γ, IsGospaAssignment X Y γ ∧ gospaCost c p X Y γ = gospaDistPow c p X Y := by
  classical
  have hfin := gospaAssignment_set_finite X Y
  let S := hfin.toFinset
  have hSne : S.Nonempty := ⟨∅, hfin.mem_toFinset.mpr (IsGospaAssignment.empty X Y)⟩
  obtain ⟨γ, hγS, hγmin⟩ := S.exists_min_image (gospaCost c p X Y) hSne
  have hγ : IsGospaAssignment X Y γ := hfin.mem_toFinset.mp hγS
  refine ⟨γ, hγ, le_antisymm ?_ (gospaDistPow_le_of_isGospaAssignment hc p hγ)⟩
  exact le_gospaDistPow_of_forall c p X Y fun γ' hγ' ↦
    hγmin γ' (hfin.mem_toFinset.mpr hγ')

/-- Nonnegativity of `Metric.gospaDistPow` when `0 ≤ c`. -/
lemma gospaDistPow_nonneg {c : ℝ} (hc : 0 ≤ c) (p : ℝ) (X Y : Finset α) :
    0 ≤ gospaDistPow c p X Y :=
  le_gospaDistPow_of_forall c p X Y fun _ hγ ↦ gospaCost_nonneg hc p hγ

/-- The $\alpha = 2$ Generalized Optimal Subpattern Assignment (GOSPA) metric $d_p^{(c,2)}(X, Y)$
with cutoff `c > 0` and exponent `p > 0` (totalized to `0` off `{0 < c ∧ 0 < p}`). -/
noncomputable def gospaDist (c p : ℝ) (X Y : Finset α) : ℝ :=
  if 0 < c ∧ 0 < p then (gospaDistPow c p X Y) ^ (1 / p) else 0

/-- Definitional unfolding of `Metric.gospaDist`. -/
lemma gospaDist_def (c p : ℝ) (X Y : Finset α) :
    gospaDist c p X Y = if 0 < c ∧ 0 < p then (gospaDistPow c p X Y) ^ (1 / p) else 0 := by
  rfl

/-- On invalid parameter ranges (`¬ (0 < c ∧ 0 < p)`), `Metric.gospaDist` vanishes. -/
@[simp]
lemma gospaDist_of_not_pos {c p : ℝ} (h : ¬ (0 < c ∧ 0 < p)) (X Y : Finset α) :
    gospaDist c p X Y = 0 := ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

/-- Nonnegativity of `Metric.gospaDist`. -/
lemma gospaDist_nonneg (c p : ℝ) (X Y : Finset α) : 0 ≤ gospaDist c p X Y := by
  by_cases h : 0 < c ∧ 0 < p
  · rw [gospaDist_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)]
    exact Real.rpow_nonneg (gospaDistPow_nonneg h.1.le p X Y) (1 / p)
  · simp [gospaDist_of_not_pos h]

/-- Raising `Metric.gospaDist c p X Y` to the `p`-th power recovers `Metric.gospaDistPow c p X Y`
for `0 < c` and `0 < p`. -/
lemma gospaDist_rpow {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (X Y : Finset α) :
    gospaDist c p X Y ^ p = gospaDistPow c p X Y := by
  rw [gospaDist_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ⟨hc, hp⟩),
    ← Real.rpow_mul (gospaDistPow_nonneg hc.le p X Y)]
  simp [hp.ne']

/-- Characterization of upper bounds on `Metric.gospaDist` in terms of `Metric.gospaDistPow`. -/
lemma gospaDist_le_iff {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (X Y : Finset α) {r : ℝ}
    (hr : 0 ≤ r) :
    gospaDist c p X Y ≤ r ↔ gospaDistPow c p X Y ≤ r ^ p := by
  rw [gospaDist_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ⟨hc, hp⟩)]
  have hpow : 0 ≤ gospaDistPow c p X Y := gospaDistPow_nonneg hc.le p X Y
  constructor
  · intro h
    calc
      gospaDistPow c p X Y = ((gospaDistPow c p X Y) ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul hpow, one_div_mul_cancel hp.ne', Real.rpow_one]
      _ ≤ r ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hpow _) h hp.le
  · intro h
    calc
      (gospaDistPow c p X Y) ^ (1 / p) ≤ (r ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hpow h (one_div_nonneg.mpr hp.le)
      _ = r := by rw [← Real.rpow_mul hr, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Self-distance vanishes: `Metric.gospaDist c p X X = 0`. -/
@[simp]
theorem gospaDist_self {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (X : Finset α) :
    gospaDist c p X X = 0 := by
  classical
  let γ : Finset (α × α) := X.image (fun x ↦ (x, x))
  have hγ : IsGospaAssignment X X γ := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
      exact ⟨hx, hx⟩
    · intro a b₁ b₂ h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨x₁, _, e₁⟩
      rcases Finset.mem_image.mp h₂ with ⟨x₂, _, e₂⟩
      simp only [Prod.mk.injEq] at e₁ e₂
      rw [← e₁.2, ← e₂.2, e₁.1, e₂.1]
    · intro a₁ a₂ b h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨x₁, _, e₁⟩
      rcases Finset.mem_image.mp h₂ with ⟨x₂, _, e₂⟩
      simp only [Prod.mk.injEq] at e₁ e₂
      rw [← e₁.1, ← e₂.1, e₁.2, e₂.2]
  have hcard : γ.card = X.card :=
    Finset.card_image_of_injective X (fun x y h ↦ (Prod.mk.inj h).1)
  have hsum : (∑ q ∈ γ, dist q.1 q.2 ^ p) = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩
    simp [Real.zero_rpow hp.ne']
  have hcost : gospaCost c p X X γ = 0 := by
    rw [gospaCost_def, hsum, hcard]
    ring
  have hpow : gospaDistPow c p X X = 0 :=
    le_antisymm (hcost ▸ gospaDistPow_le_of_isGospaAssignment hc.le p hγ)
      (gospaDistPow_nonneg hc.le p X X)
  rw [gospaDist_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ⟨hc, hp⟩),
    hpow, Real.zero_rpow (one_div_ne_zero hp.ne')]

/-- Symmetry of `Metric.gospaDist`. -/
theorem gospaDist_comm (c p : ℝ) (X Y : Finset α) :
    gospaDist c p X Y = gospaDist c p Y X := by
  classical
  by_cases h : 0 < c ∧ 0 < p
  · suffices hpow : gospaDistPow c p X Y = gospaDistPow c p Y X by
      rw [gospaDist_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h),
        gospaDist_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h), hpow]
    have swap_cost : ∀ (A B : Finset α) (γ : Finset (α × α)),
        gospaCost c p B A (γ.map (Equiv.prodComm α α).toEmbedding) = gospaCost c p A B γ := by
      intro A B γ
      rw [gospaCost_def, gospaCost_def, Finset.sum_map, Finset.card_map]
      have hdist : ∑ q ∈ γ, dist ((Equiv.prodComm α α).toEmbedding q).1
            ((Equiv.prodComm α α).toEmbedding q).2 ^ p =
          ∑ q ∈ γ, dist q.1 q.2 ^ p :=
        Finset.sum_congr rfl fun q _ ↦ by simp [dist_comm]
      rw [hdist]
      ring
    refine le_antisymm ?_ ?_
    · refine le_gospaDistPow_of_forall c p Y X fun γ hγ ↦ ?_
      have h1 := gospaDistPow_le_of_isGospaAssignment h.1.le p hγ.swap
      rwa [swap_cost] at h1
    · refine le_gospaDistPow_of_forall c p X Y fun γ hγ ↦ ?_
      have h1 := gospaDistPow_le_of_isGospaAssignment h.1.le p hγ.swap
      rwa [swap_cost] at h1
  · simp [gospaDist_of_not_pos h]

private lemma gospaCost_trunc_le {c p : ℝ} (hc : 0 < c)
    {X Y : Finset α} {γ : Finset (α × α)} (hγ : IsGospaAssignment X Y γ) :
    gospaDistPow c p X Y ≤
      (∑ q ∈ γ, (min (dist q.1 q.2) c) ^ p) +
        (c ^ p / 2) * (((X.card : ℝ) - γ.card) + ((Y.card : ℝ) - γ.card)) := by
  classical
  let γ' := γ.filter fun q ↦ dist q.1 q.2 ≤ c
  have hγ'_sub : γ' ⊆ γ := Finset.filter_subset _ _
  have hγ' : IsGospaAssignment X Y γ' :=
    ⟨fun q hq ↦ hγ.1 q (hγ'_sub hq),
      fun a b₁ b₂ h₁ h₂ ↦ hγ.2.1 a b₁ b₂ (hγ'_sub h₁) (hγ'_sub h₂),
      fun a₁ a₂ b h₁ h₂ ↦ hγ.2.2 a₁ a₂ b (hγ'_sub h₁) (hγ'_sub h₂)⟩
  have hle : gospaDistPow c p X Y ≤ gospaCost c p X Y γ' :=
    gospaDistPow_le_of_isGospaAssignment hc.le p hγ'
  refine hle.trans_eq ?_
  let γ'' := γ.filter fun q ↦ ¬ dist q.1 q.2 ≤ c
  have hpart : γ' ∪ γ'' = γ := Finset.filter_union_filter_not_eq _ γ
  have hdisj : Disjoint γ' γ'' := Finset.disjoint_filter_filter_not γ γ _
  have hcard : (γ.card : ℝ) = γ'.card + γ''.card := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hpart] at this
    exact_mod_cast this
  have hsum1 : ∑ q ∈ γ', dist q.1 q.2 ^ p = ∑ q ∈ γ', (min (dist q.1 q.2) c) ^ p := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqle : dist q.1 q.2 ≤ c := (Finset.mem_filter.mp hq).2
    rw [min_eq_left hqle]
  have hsum2 : ∑ q ∈ γ'', (min (dist q.1 q.2) c) ^ p = (γ''.card : ℝ) * c ^ p := by
    have : ∑ q ∈ γ'', (min (dist q.1 q.2) c) ^ p = ∑ _q ∈ γ'', c ^ p := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqgt : c < dist q.1 q.2 := lt_of_not_ge (Finset.mem_filter.mp hq).2
      rw [min_eq_right hqgt.le]
    rw [this, Finset.sum_const, nsmul_eq_mul]
  have hsum_all : ∑ q ∈ γ, (min (dist q.1 q.2) c) ^ p =
      (∑ q ∈ γ', (min (dist q.1 q.2) c) ^ p) + (γ''.card : ℝ) * c ^ p := by
    rw [← hpart, Finset.sum_union hdisj, hsum2]
  rw [gospaCost_def, hsum1, hsum_all, hcard]
  ring

/-- Equivalence of `Metric.gospaDist` with the formulation using $c$-truncated single-target
distances `min (dist x y) c`. -/
theorem gospaDist_eq_trunc {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (X Y : Finset α) :
    gospaDist c p X Y =
      (sInf {r : ℝ | ∃ γ, IsGospaAssignment X Y γ ∧
        r = (∑ q ∈ γ, (min (dist q.1 q.2) c) ^ p) +
          (c ^ p / 2) * (((X.card : ℝ) - γ.card) + ((Y.card : ℝ) - γ.card))}) ^ (1 / p) := by
  rw [gospaDist_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ⟨hc, hp⟩)]
  congr 1
  let truncCost := fun γ : Finset (α × α) ↦
    (∑ q ∈ γ, (min (dist q.1 q.2) c) ^ p) +
      (c ^ p / 2) * (((X.card : ℝ) - γ.card) + ((Y.card : ℝ) - γ.card))
  have hne : {r : ℝ | ∃ γ, IsGospaAssignment X Y γ ∧ r = truncCost γ}.Nonempty :=
    ⟨truncCost ∅, ∅, IsGospaAssignment.empty X Y, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ γ, IsGospaAssignment X Y γ ∧ r = truncCost γ} := by
    refine ⟨0, ?_⟩
    rintro r ⟨γ, hγ, rfl⟩
    refine add_nonneg (Finset.sum_nonneg fun q _ ↦
      Real.rpow_nonneg (le_min dist_nonneg hc.le) p) ?_
    refine mul_nonneg (div_nonneg (Real.rpow_nonneg hc.le p) (by norm_num)) (add_nonneg ?_ ?_)
    · exact sub_nonneg.mpr (Nat.cast_le.mpr hγ.card_le_left)
    · exact sub_nonneg.mpr (Nat.cast_le.mpr hγ.card_le_right)
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro r ⟨γ, hγ, rfl⟩
    exact gospaCost_trunc_le hc hγ
  · refine le_gospaDistPow_of_forall c p X Y fun γ hγ ↦ ?_
    refine (csInf_le hbdd ⟨γ, hγ, rfl⟩).trans ?_
    refine add_le_add (Finset.sum_le_sum fun q _ ↦ ?_) le_rfl
    exact Real.rpow_le_rpow (le_min dist_nonneg hc.le) (min_le_left _ _) hp.le

end CostAndDist

/-- Identity of indiscernibles on metric spaces: `Metric.gospaDist c p X Y = 0 ↔ X = Y`. -/
theorem gospaDist_eq_zero_iff {α : Type*} [MetricSpace α] {c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    (X Y : Finset α) :
    gospaDist c p X Y = 0 ↔ X = Y := by
  constructor
  · intro hzero
    have hpow : gospaDistPow c p X Y = 0 := by
      rw [← gospaDist_rpow hc hp, hzero, Real.zero_rpow hp.ne']
    obtain ⟨γ, hγ, hcost⟩ := exists_gospaAssignment_eq_gospaDistPow hc.le p X Y
    rw [hpow, gospaCost_def] at hcost
    have hsum_nonneg : 0 ≤ ∑ q ∈ γ, dist q.1 q.2 ^ p :=
      Finset.sum_nonneg fun q _ ↦ Real.rpow_nonneg dist_nonneg p
    have hcard_nonneg : 0 ≤ (c ^ p / 2) * (((X.card : ℝ) - γ.card) + ((Y.card : ℝ) - γ.card)) :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg hc.le p) (by norm_num))
        (add_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hγ.card_le_left))
          (sub_nonneg.mpr (Nat.cast_le.mpr hγ.card_le_right)))
    have hsum_zero : ∑ q ∈ γ, dist q.1 q.2 ^ p = 0 := by linarith
    have hcard_zero : (c ^ p / 2) * (((X.card : ℝ) - γ.card) + ((Y.card : ℝ) - γ.card)) = 0 := by
      linarith
    have hcpos : 0 < c ^ p / 2 := div_pos (Real.rpow_pos_of_pos hc p) (by norm_num)
    have hdiff_zero : ((X.card : ℝ) - γ.card) + ((Y.card : ℝ) - γ.card) = 0 :=
      (mul_eq_zero.mp hcard_zero).resolve_left hcpos.ne'
    have hXsub : (X.card : ℝ) - γ.card = 0 := by
      linarith [sub_nonneg.mpr (Nat.cast_le.mpr hγ.card_le_left : (γ.card : ℝ) ≤ X.card),
        sub_nonneg.mpr (Nat.cast_le.mpr hγ.card_le_right : (γ.card : ℝ) ≤ Y.card)]
    have hYsub : (Y.card : ℝ) - γ.card = 0 := by linarith
    have hXcard : γ.card = X.card := by exact_mod_cast (sub_eq_zero.mp hXsub).symm
    have hYcard : γ.card = Y.card := by exact_mod_cast (sub_eq_zero.mp hYsub).symm
    have hdiag : ∀ q ∈ γ, q.1 = q.2 := by
      intro q hq
      have hq_rpow : dist q.1 q.2 ^ p = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun (r : α × α) _ ↦
          Real.rpow_nonneg dist_nonneg p).mp hsum_zero q hq
      have hd : dist q.1 q.2 = 0 := by
        by_contra hne
        have : 0 < dist q.1 q.2 ^ p :=
          Real.rpow_pos_of_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hne)) p
        linarith
      exact dist_eq_zero.mp hd
    classical
    have hinj1 : Set.InjOn Prod.fst (γ : Set (α × α)) := fun q₁ hq₁ q₂ hq₂ hfst ↦
      Prod.ext hfst (hγ.2.1 q₁.1 q₁.2 q₂.2 hq₁ (hfst ▸ hq₂))
    have himg1 : γ.image Prod.fst = X := Finset.eq_of_subset_of_card_le
      (fun a ha ↦ by rcases Finset.mem_image.mp ha with ⟨q, hq, rfl⟩; exact (hγ.1 q hq).1)
      (by rw [Finset.card_image_of_injOn hinj1, hXcard])
    have hinj2 : Set.InjOn Prod.snd (γ : Set (α × α)) := fun q₁ hq₁ q₂ hq₂ hsnd ↦
      Prod.ext (hγ.2.2 q₁.1 q₂.1 q₁.2 hq₁ (hsnd ▸ hq₂)) hsnd
    have himg2 : γ.image Prod.snd = Y := Finset.eq_of_subset_of_card_le
      (fun b hb ↦ by rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩; exact (hγ.1 q hq).2)
      (by rw [Finset.card_image_of_injOn hinj2, hYcard])
    rw [← himg1, ← himg2]
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, (hdiag q hq).symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, hdiag q hq⟩
  · rintro rfl
    exact gospaDist_self hc hp X

section Triangle

private noncomputable def composeAssignments {α : Type*} (γ₁ γ₂ : Finset (α × α)) :
    Finset (α × α) := by
  classical
  exact (γ₁ ×ˢ γ₂).filter (fun p ↦ p.1.2 = p.2.1) |>.image (fun p ↦ (p.1.1, p.2.2))

private lemma mem_composeAssignments {α : Type*} {γ₁ γ₂ : Finset (α × α)} {x z : α} :
    (x, z) ∈ composeAssignments γ₁ γ₂ ↔ ∃ y, (x, y) ∈ γ₁ ∧ (y, z) ∈ γ₂ := by
  classical
  simp only [composeAssignments, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro ⟨a, b, c, d, ⟨⟨hab, hcd⟩, hbc⟩, hxz⟩
    simp only [Prod.mk.injEq] at hxz
    subst hbc
    exact ⟨b, hxz.1 ▸ hab, hxz.2 ▸ hcd⟩
  · rintro ⟨y, hxy, hyz⟩
    exact ⟨x, y, y, z, ⟨⟨hxy, hyz⟩, rfl⟩, rfl⟩

private lemma isGospaAssignment_compose {α : Type*} {X Y Z : Finset α}
    {γ₁ γ₂ : Finset (α × α)}
    (hγ₁ : IsGospaAssignment X Y γ₁) (hγ₂ : IsGospaAssignment Y Z γ₂) :
    IsGospaAssignment X Z (composeAssignments γ₁ γ₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, z⟩ hxz
    rcases mem_composeAssignments.mp hxz with ⟨y, hxy, hyz⟩
    exact ⟨(hγ₁.1 _ hxy).1, (hγ₂.1 _ hyz).2⟩
  · intro x z₁ z₂ h₁ h₂
    rcases mem_composeAssignments.mp h₁ with ⟨y₁, hxy₁, hyz₁⟩
    rcases mem_composeAssignments.mp h₂ with ⟨y₂, hxy₂, hyz₂⟩
    have hy : y₁ = y₂ := hγ₁.2.1 x y₁ y₂ hxy₁ hxy₂
    exact hγ₂.2.1 y₂ z₁ z₂ (hy ▸ hyz₁) hyz₂
  · intro x₁ x₂ z h₁ h₂
    rcases mem_composeAssignments.mp h₁ with ⟨y₁, hxy₁, hyz₁⟩
    rcases mem_composeAssignments.mp h₂ with ⟨y₂, hxy₂, hyz₂⟩
    have hy : y₁ = y₂ := hγ₂.2.2 y₁ y₂ z hyz₁ hyz₂
    exact hγ₁.2.2 x₁ x₂ y₂ (hy ▸ hxy₁) hxy₂

/-- Triangle inequality for `Metric.gospaDist` when `0 < c` and `1 ≤ p`. -/
theorem gospaDist_triangle {α : Type*} [PseudoMetricSpace α] {c p : ℝ} (hc : 0 < c) (hp : 1 ≤ p)
    (X Y Z : Finset α) :
    gospaDist c p X Z ≤ gospaDist c p X Y + gospaDist c p Y Z := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨γ₁, hγ₁, hcost₁⟩ := exists_gospaAssignment_eq_gospaDistPow hc.le p X Y
  obtain ⟨γ₂, hγ₂, hcost₂⟩ := exists_gospaAssignment_eq_gospaDistPow hc.le p Y Z
  let γ := composeAssignments γ₁ γ₂
  have hγ : IsGospaAssignment X Z γ := isGospaAssignment_compose hγ₁ hγ₂
  let a : ℝ := c / (2 : ℝ) ^ (1 / p)
  have ha0 : 0 ≤ a := div_nonneg hc.le (Real.rpow_nonneg (by norm_num) _)
  have hap : a ^ p = c ^ p / 2 := by
    rw [Real.div_rpow hc.le (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_mul (by norm_num),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  let X₁ : Finset α := γ₁.image Prod.fst
  let X_un : Finset α := X \ X₁
  let Z₂ : Finset α := γ₂.image Prod.snd
  let Z_un : Finset α := Z \ Z₂
  let Y₁ : Finset α := γ₁.image Prod.snd
  let Y₂ : Finset α := γ₂.image Prod.fst
  let matchX (y : α) : α := if h : ∃ x, (x, y) ∈ γ₁ then h.choose else y
  let matchZ (y : α) : α := if h : ∃ z, (y, z) ∈ γ₂ then h.choose else y
  have hmatchX : ∀ {y}, y ∈ Y₁ → (matchX y, y) ∈ γ₁ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨x, y'⟩, hxy, rfl⟩
    have hex : ∃ x, (x, y') ∈ γ₁ := ⟨x, hxy⟩
    dsimp only [matchX]
    split_ifs
    exact ‹∃ x, (x, y') ∈ γ₁›.choose_spec
  have hmatchZ : ∀ {y}, y ∈ Y₂ → (y, matchZ y) ∈ γ₂ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨y', z⟩, hyz, rfl⟩
    have hex : ∃ z, (y', z) ∈ γ₂ := ⟨z, hyz⟩
    dsimp only [matchZ]
    split_ifs
    exact ‹∃ z, (y', z) ∈ γ₂›.choose_spec
  let I := α ⊕ α ⊕ α
  let S : Finset I :=
    (Y.image Sum.inl) ∪ (X_un.image (Sum.inr ∘ Sum.inl)) ∪ (Z_un.image (Sum.inr ∘ Sum.inr))
  let w : I → ℝ := fun idx ↦ match idx with
    | Sum.inl y => if y ∈ Y₁ ∧ y ∈ Y₂ then dist (matchX y) (matchZ y)
                   else if y ∈ Y₁ ∨ y ∈ Y₂ then a else 0
    | Sum.inr (Sum.inl _) => a
    | Sum.inr (Sum.inr _) => a
  let u : I → ℝ := fun idx ↦ match idx with
    | Sum.inl y => if y ∈ Y₁ then dist (matchX y) y else a
    | Sum.inr (Sum.inl _) => a
    | Sum.inr (Sum.inr _) => 0
  let v : I → ℝ := fun idx ↦ match idx with
    | Sum.inl y => if y ∈ Y₂ then dist y (matchZ y) else a
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr _) => a
  have hw_nonneg : ∀ i ∈ S, 0 ≤ w i := by
    intro i _
    rcases i with y | x | z
    · simp only [w]
      split_ifs <;> first | exact dist_nonneg | exact ha0 | exact le_rfl
    · exact ha0
    · exact ha0
  have hu_nonneg : ∀ i ∈ S, 0 ≤ u i := by
    intro i _
    rcases i with y | x | z
    · simp only [u]
      split_ifs <;> first | exact dist_nonneg | exact ha0
    · exact ha0
    · exact le_rfl
  have hv_nonneg : ∀ i ∈ S, 0 ≤ v i := by
    intro i _
    rcases i with y | x | z
    · simp only [v]
      split_ifs <;> first | exact dist_nonneg | exact ha0
    · exact le_rfl
    · exact ha0
  have hw_le : ∀ i ∈ S, w i ≤ u i + v i := by
    intro i _
    rcases i with y | x | z
    · simp only [w, u, v]
      by_cases h1 : y ∈ Y₁ <;> by_cases h2 : y ∈ Y₂ <;> simp only [h1, h2, and_self, and_true,
        and_false, or_self, or_true, or_false, ↓reduceIte]
      · exact dist_triangle _ _ _
      · linarith [dist_nonneg (x := matchX y) (y := y)]
      · linarith [dist_nonneg (x := y) (y := matchZ y)]
      · linarith
    · simp [w, u, v]
    · simp [w, u, v]
  have hd1 : Disjoint (Y.image (Sum.inl : α → I)) (X_un.image (Sum.inr ∘ Sum.inl : α → I)) := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    cases h
  have hd2 : Disjoint (Y.image (Sum.inl : α → I) ∪ X_un.image (Sum.inr ∘ Sum.inl : α → I))
      (Z_un.image (Sum.inr ∘ Sum.inr : α → I)) := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · rcases Finset.mem_image.mp h1a with ⟨_, _, h⟩; cases h
    · rcases Finset.mem_image.mp h1b with ⟨_, _, h⟩; cases h
  have hinj1 : Function.Injective (Sum.inl : α → I) := Sum.inl_injective
  have hinj2 : Function.Injective (Sum.inr ∘ Sum.inl : α → I) :=
    Sum.inr_injective.comp Sum.inl_injective
  have hinj3 : Function.Injective (Sum.inr ∘ Sum.inr : α → I) :=
    Sum.inr_injective.comp Sum.inr_injective
  have hS_split : ∑ i ∈ S, (fun idx ↦ w idx ^ p) i =
      (∑ y ∈ Y, w (Sum.inl y) ^ p) + (∑ x ∈ X_un, a ^ p) + (∑ z ∈ Z_un, a ^ p) := by
    rw [Finset.sum_union hd2, Finset.sum_union hd1,
      Finset.sum_image (g := (Sum.inl : α → I)) (fun _ _ _ _ h ↦ hinj1 h),
      Finset.sum_image (g := (Sum.inr ∘ Sum.inl : α → I)) (fun _ _ _ _ h ↦ hinj2 h),
      Finset.sum_image (g := (Sum.inr ∘ Sum.inr : α → I)) (fun _ _ _ _ h ↦ hinj3 h)]
    rfl
  have hS_split_u : ∑ i ∈ S, u i ^ p =
      (∑ y ∈ Y, u (Sum.inl y) ^ p) + (∑ x ∈ X_un, a ^ p) := by
    have hz : ∑ z ∈ Z_un, u (Sum.inr (Sum.inr z)) ^ p = 0 := by
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      simp [u, Real.zero_rpow hp0.ne']
    rw [Finset.sum_union hd2, Finset.sum_union hd1,
      Finset.sum_image (g := (Sum.inl : α → I)) (fun _ _ _ _ h ↦ hinj1 h),
      Finset.sum_image (g := (Sum.inr ∘ Sum.inl : α → I)) (fun _ _ _ _ h ↦ hinj2 h),
      Finset.sum_image (g := (Sum.inr ∘ Sum.inr : α → I)) (fun _ _ _ _ h ↦ hinj3 h)]
    change (∑ y ∈ Y, u (Sum.inl y) ^ p) + (∑ x ∈ X_un, a ^ p) +
      (∑ z ∈ Z_un, u (Sum.inr (Sum.inr z)) ^ p) = _
    rw [hz, add_zero]
  have hS_split_v : ∑ i ∈ S, v i ^ p =
      (∑ y ∈ Y, v (Sum.inl y) ^ p) + (∑ z ∈ Z_un, a ^ p) := by
    have hx : ∑ x ∈ X_un, v (Sum.inr (Sum.inl x)) ^ p = 0 := by
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      simp [v, Real.zero_rpow hp0.ne']
    rw [Finset.sum_union hd2, Finset.sum_union hd1,
      Finset.sum_image (g := (Sum.inl : α → I)) (fun _ _ _ _ h ↦ hinj1 h),
      Finset.sum_image (g := (Sum.inr ∘ Sum.inl : α → I)) (fun _ _ _ _ h ↦ hinj2 h),
      Finset.sum_image (g := (Sum.inr ∘ Sum.inr : α → I)) (fun _ _ _ _ h ↦ hinj3 h)]
    change (∑ y ∈ Y, v (Sum.inl y) ^ p) + (∑ x ∈ X_un, v (Sum.inr (Sum.inl x)) ^ p) +
      (∑ z ∈ Z_un, a ^ p) = _
    rw [hx, add_zero]
  have hY1_sub : Y₁ ⊆ Y := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩; exact (hγ₁.1 q hq).2
  have hY2_sub : Y₂ ⊆ Y := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩; exact (hγ₂.1 q hq).1
  have hX1_sub : X₁ ⊆ X := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩; exact (hγ₁.1 q hq).1
  have hZ2_sub : Z₂ ⊆ Z := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩; exact (hγ₂.1 q hq).2
  have hY1_card : Y₁.card = γ₁.card := Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ h ↦
    Prod.ext (hγ₁.2.2 q₁.1 q₂.1 q₁.2 hq₁ (h ▸ hq₂)) h
  have hX1_card : X₁.card = γ₁.card := Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ h ↦
    Prod.ext h (hγ₁.2.1 q₁.1 q₁.2 q₂.2 hq₁ (h ▸ hq₂))
  have hY2_card : Y₂.card = γ₂.card := Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ h ↦
    Prod.ext h (hγ₂.2.1 q₁.1 q₁.2 q₂.2 hq₁ (h ▸ hq₂))
  have hZ2_card : Z₂.card = γ₂.card := Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ h ↦
    Prod.ext (hγ₂.2.2 q₁.1 q₂.1 q₁.2 hq₁ (h ▸ hq₂)) h
  have hu_eq : ∑ i ∈ S, u i ^ p = gospaCost c p X Y γ₁ := by
    rw [hS_split_u]
    have h1 : ∑ y ∈ Y, u (Sum.inl y) ^ p =
        (∑ y ∈ Y₁, dist (matchX y) y ^ p) + ((Y.card : ℝ) - Y₁.card) * (c ^ p / 2) := by
      have hite : ∑ y ∈ Y, u (Sum.inl y) ^ p =
          ∑ y ∈ Y, (if y ∈ Y₁ then dist (matchX y) y ^ p else a ^ p) :=
        Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ Y₁ <;> simp [u, hy]
      rw [hite, ← Finset.sum_filter_add_sum_filter_not Y (· ∈ Y₁)]
      have hf1 : Y.filter (· ∈ Y₁) = Y₁ := by
        ext y; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hy ↦ hY1_sub hy
      have hf2 : Y.filter (· ∉ Y₁) = Y \ Y₁ := by ext y; simp [Finset.mem_sdiff]
      have hs1 : ∑ y ∈ Y.filter (· ∈ Y₁), (if y ∈ Y₁ then dist (matchX y) y ^ p else a ^ p) =
          ∑ y ∈ Y₁, dist (matchX y) y ^ p := by
        rw [hf1]
        exact Finset.sum_congr rfl fun y hy ↦ by simp [hy]
      have hs2 : ∑ y ∈ Y.filter (· ∉ Y₁), (if y ∈ Y₁ then dist (matchX y) y ^ p else a ^ p) =
          ((Y.card : ℝ) - Y₁.card) * (c ^ p / 2) := by
        calc
          ∑ y ∈ Y.filter (· ∉ Y₁), (if y ∈ Y₁ then dist (matchX y) y ^ p else a ^ p)
              = ∑ _y ∈ Y \ Y₁, a ^ p := by
            rw [hf2]
            exact Finset.sum_congr rfl fun y hy ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hy).2
          _ = ((Y.card : ℝ) - Y₁.card) * (c ^ p / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, hap, Finset.card_sdiff_of_subset hY1_sub,
              Nat.cast_sub (Finset.card_le_card hY1_sub)]
      rw [hs1, hs2]
    have hmatch1 : ∑ y ∈ Y₁, dist (matchX y) y ^ p = ∑ q ∈ γ₁, dist q.1 q.2 ^ p := by
      refine Finset.sum_bij (fun y _ ↦ (matchX y, y)) (fun y hy ↦ hmatchX hy) ?_ ?_ ?_
      · intro y₁ _ y₂ _ h; exact (Prod.mk.inj h).2
      · rintro ⟨x, y⟩ hxy
        have hy : y ∈ Y₁ := Finset.mem_image.mpr ⟨(x, y), hxy, rfl⟩
        refine ⟨y, hy, Prod.ext ?_ rfl⟩
        exact hγ₁.2.2 _ x y (hmatchX hy) hxy
      · intro _ _; rfl
    have hXun : ∑ _x ∈ X_un, a ^ p = ((X.card : ℝ) - X₁.card) * (c ^ p / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, hap, Finset.card_sdiff_of_subset hX1_sub,
        Nat.cast_sub (Finset.card_le_card hX1_sub)]
    rw [h1, hmatch1, hXun, hY1_card, hX1_card, gospaCost_def]
    ring
  have hv_eq : ∑ i ∈ S, v i ^ p = gospaCost c p Y Z γ₂ := by
    rw [hS_split_v]
    have h1 : ∑ y ∈ Y, v (Sum.inl y) ^ p =
        (∑ y ∈ Y₂, dist y (matchZ y) ^ p) + ((Y.card : ℝ) - Y₂.card) * (c ^ p / 2) := by
      have hite : ∑ y ∈ Y, v (Sum.inl y) ^ p =
          ∑ y ∈ Y, (if y ∈ Y₂ then dist y (matchZ y) ^ p else a ^ p) :=
        Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ Y₂ <;> simp [v, hy]
      rw [hite, ← Finset.sum_filter_add_sum_filter_not Y (· ∈ Y₂)]
      have hf1 : Y.filter (· ∈ Y₂) = Y₂ := by
        ext y; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hy ↦ hY2_sub hy
      have hf2 : Y.filter (· ∉ Y₂) = Y \ Y₂ := by ext y; simp [Finset.mem_sdiff]
      have hs1 : ∑ y ∈ Y.filter (· ∈ Y₂), (if y ∈ Y₂ then dist y (matchZ y) ^ p else a ^ p) =
          ∑ y ∈ Y₂, dist y (matchZ y) ^ p := by
        rw [hf1]
        exact Finset.sum_congr rfl fun y hy ↦ by simp [hy]
      have hs2 : ∑ y ∈ Y.filter (· ∉ Y₂), (if y ∈ Y₂ then dist y (matchZ y) ^ p else a ^ p) =
          ((Y.card : ℝ) - Y₂.card) * (c ^ p / 2) := by
        calc
          ∑ y ∈ Y.filter (· ∉ Y₂), (if y ∈ Y₂ then dist y (matchZ y) ^ p else a ^ p)
              = ∑ _y ∈ Y \ Y₂, a ^ p := by
            rw [hf2]
            exact Finset.sum_congr rfl fun y hy ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hy).2
          _ = ((Y.card : ℝ) - Y₂.card) * (c ^ p / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, hap, Finset.card_sdiff_of_subset hY2_sub,
              Nat.cast_sub (Finset.card_le_card hY2_sub)]
      rw [hs1, hs2]
    have hmatch2 : ∑ y ∈ Y₂, dist y (matchZ y) ^ p = ∑ q ∈ γ₂, dist q.1 q.2 ^ p := by
      refine Finset.sum_bij (fun y _ ↦ (y, matchZ y)) (fun y hy ↦ hmatchZ hy) ?_ ?_ ?_
      · intro y₁ _ y₂ _ h; exact (Prod.mk.inj h).1
      · rintro ⟨y, z⟩ hyz
        have hy : y ∈ Y₂ := Finset.mem_image.mpr ⟨(y, z), hyz, rfl⟩
        refine ⟨y, hy, Prod.ext rfl ?_⟩
        exact hγ₂.2.1 y _ z (hmatchZ hy) hyz
      · intro _ _; rfl
    have hZun : ∑ _z ∈ Z_un, a ^ p = ((Z.card : ℝ) - Z₂.card) * (c ^ p / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, hap, Finset.card_sdiff_of_subset hZ2_sub,
        Nat.cast_sub (Finset.card_le_card hZ2_sub)]
    rw [h1, hmatch2, hZun, hY2_card, hZ2_card, gospaCost_def]
    ring
  let Y₁₂ : Finset α := Y₁ ∩ Y₂
  have hY12_sub : Y₁₂ ⊆ Y := Finset.inter_subset_left.trans hY1_sub
  have hmatch_bij : ∑ y ∈ Y₁₂, dist (matchX y) (matchZ y) ^ p = ∑ q ∈ γ, dist q.1 q.2 ^ p := by
    refine Finset.sum_bij (fun y _ ↦ (matchX y, matchZ y)) ?_ ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hy1, hy2⟩
      exact mem_composeAssignments.mpr ⟨y, hmatchX hy1, hmatchZ hy2⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      rcases Finset.mem_inter.mp hy₁ with ⟨hy1a, _⟩
      rcases Finset.mem_inter.mp hy₂ with ⟨hy1b, _⟩
      exact hγ₁.2.1 _ y₁ y₂ (hmatchX hy1a) ((Prod.mk.inj heq).1 ▸ hmatchX hy1b)
    · rintro ⟨x, z⟩ hxz
      rcases mem_composeAssignments.mp hxz with ⟨y, hxy, hyz⟩
      have hy : y ∈ Y₁₂ := Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨(x, y), hxy, rfl⟩, Finset.mem_image.mpr ⟨(y, z), hyz, rfl⟩⟩
      refine ⟨y, hy, Prod.ext ?_ ?_⟩
      · exact hγ₁.2.2 _ x y (hmatchX (Finset.mem_inter.mp hy).1) hxy
      · exact hγ₂.2.1 y _ z (hmatchZ (Finset.mem_inter.mp hy).2) hyz
    · intro _ _; rfl
  have hY12_card : Y₁₂.card = γ.card := by
    refine Finset.card_bij (fun y _ ↦ (matchX y, matchZ y)) ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hy1, hy2⟩
      exact mem_composeAssignments.mpr ⟨y, hmatchX hy1, hmatchZ hy2⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      rcases Finset.mem_inter.mp hy₁ with ⟨hy1a, _⟩
      rcases Finset.mem_inter.mp hy₂ with ⟨hy1b, _⟩
      exact hγ₁.2.1 _ y₁ y₂ (hmatchX hy1a) ((Prod.mk.inj heq).1 ▸ hmatchX hy1b)
    · rintro ⟨x, z⟩ hxz
      rcases mem_composeAssignments.mp hxz with ⟨y, hxy, hyz⟩
      have hy : y ∈ Y₁₂ := Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨(x, y), hxy, rfl⟩, Finset.mem_image.mpr ⟨(y, z), hyz, rfl⟩⟩
      refine ⟨y, hy, Prod.ext ?_ ?_⟩
      · exact hγ₁.2.2 _ x y (hmatchX (Finset.mem_inter.mp hy).1) hxy
      · exact hγ₂.2.1 y _ z (hmatchZ (Finset.mem_inter.mp hy).2) hyz
  have hw_eq : ∑ i ∈ S, w i ^ p = gospaCost c p X Z γ := by
    rw [hS_split]
    have hY_terms : ∑ y ∈ Y, w (Sum.inl y) ^ p =
        (∑ y ∈ Y₁₂, dist (matchX y) (matchZ y) ^ p) +
          ((Y₁.card : ℝ) - Y₁₂.card + ((Y₂.card : ℝ) - Y₁₂.card)) * (c ^ p / 2) := by
      have hite : ∑ y ∈ Y, w (Sum.inl y) ^ p =
          ∑ y ∈ Y, ((if y ∈ Y₁ ∧ y ∈ Y₂ then dist (matchX y) (matchZ y) ^ p else 0) +
            (if y ∈ Y₁ \ Y₂ then a ^ p else 0) + (if y ∈ Y₂ \ Y₁ then a ^ p else 0)) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases h1 : y ∈ Y₁ <;> by_cases h2 : y ∈ Y₂ <;> simp [w, h1, h2, Real.zero_rpow hp0.ne']
      rw [hite, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hf12 : ∑ y ∈ Y, (if y ∈ Y₁ ∧ y ∈ Y₂ then dist (matchX y) (matchZ y) ^ p else 0) =
          ∑ y ∈ Y₁₂, dist (matchX y) (matchZ y) ^ p := by
        rw [← Finset.sum_filter]
        congr 1
        ext y
        simp only [Finset.mem_filter, Y₁₂, Finset.mem_inter, and_iff_right_iff_imp]
        exact fun ⟨h1, _⟩ ↦ hY1_sub h1
      have hf1 : ∑ y ∈ Y, (if y ∈ Y₁ \ Y₂ then a ^ p else 0) =
          ((Y₁.card : ℝ) - Y₁₂.card) * (c ^ p / 2) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hap]
        have hf : Y.filter (· ∈ Y₁ \ Y₂) = Y₁ \ Y₂ := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_sdiff, and_iff_right_iff_imp]
          exact fun ⟨h1, _⟩ ↦ hY1_sub h1
        rw [hf]
        have hsub : Y₁₂ ⊆ Y₁ := Finset.inter_subset_left
        have hdiff : (Y₁ \ Y₂).card = Y₁.card - Y₁₂.card := by
          dsimp only [Y₁₂]
          have := Finset.card_sdiff_add_card_inter Y₁ Y₂
          omega
        rw [hdiff, Nat.cast_sub (Finset.card_le_card hsub)]
      have hf2 : ∑ y ∈ Y, (if y ∈ Y₂ \ Y₁ then a ^ p else 0) =
          ((Y₂.card : ℝ) - Y₁₂.card) * (c ^ p / 2) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hap]
        have hf : Y.filter (· ∈ Y₂ \ Y₁) = Y₂ \ Y₁ := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_sdiff, and_iff_right_iff_imp]
          exact fun ⟨h2, _⟩ ↦ hY2_sub h2
        rw [hf]
        have hsub : Y₁₂ ⊆ Y₂ := Finset.inter_subset_right
        have hdiff : (Y₂ \ Y₁).card = Y₂.card - Y₁₂.card := by
          have hcomm : Y₁₂ = Y₂ ∩ Y₁ := Finset.inter_comm Y₁ Y₂
          rw [hcomm]
          have := Finset.card_sdiff_add_card_inter Y₂ Y₁
          omega
        rw [hdiff, Nat.cast_sub (Finset.card_le_card hsub)]
      rw [hf12, hf1, hf2]
      ring
    have hXun : ∑ _x ∈ X_un, a ^ p = ((X.card : ℝ) - X₁.card) * (c ^ p / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, hap, Finset.card_sdiff_of_subset hX1_sub,
        Nat.cast_sub (Finset.card_le_card hX1_sub)]
    have hZun : ∑ _z ∈ Z_un, a ^ p = ((Z.card : ℝ) - Z₂.card) * (c ^ p / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, hap, Finset.card_sdiff_of_subset hZ2_sub,
        Nat.cast_sub (Finset.card_le_card hZ2_sub)]
    rw [hY_terms, hmatch_bij, hXun, hZun, hX1_card, hY1_card, hY2_card, hZ2_card, hY12_card,
      gospaCost_def]
    ring
  have hmink := Real.Lp_add_le_of_nonneg (s := S) (f := u) (g := v) hp hu_nonneg hv_nonneg
  have hpow_le : (∑ i ∈ S, w i ^ p) ^ (1 / p) ≤ (∑ i ∈ S, (u i + v i) ^ p) ^ (1 / p) := by
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hw_nonneg i hi) p)
      (Finset.sum_le_sum fun i hi ↦
        Real.rpow_le_rpow (hw_nonneg i hi) (hw_le i hi) hp0.le)
      (one_div_nonneg.mpr hp0.le)
  have hXY : (∑ i ∈ S, u i ^ p) ^ (1 / p) = gospaDist c p X Y := by
    rw [hu_eq, hcost₁, gospaDist_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ⟨hc, hp0⟩)]
  have hYZ : (∑ i ∈ S, v i ^ p) ^ (1 / p) = gospaDist c p Y Z := by
    rw [hv_eq, hcost₂, gospaDist_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ⟨hc, hp0⟩)]
  have hXZ : gospaDist c p X Z ≤ (∑ i ∈ S, w i ^ p) ^ (1 / p) := by
    rw [gospaDist_le_iff hc hp0 X Z
      (Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hw_nonneg i hi) p) _)]
    have hS0 : 0 ≤ ∑ i ∈ S, w i ^ p :=
      Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hw_nonneg i hi) p
    rw [← Real.rpow_mul hS0, one_div_mul_cancel hp0.ne', Real.rpow_one, hw_eq]
    exact gospaDistPow_le_of_isGospaAssignment hc.le p hγ
  exact hXZ.trans (hpow_le.trans (hmink.trans_eq (by rw [hXY, hYZ])))

end Triangle

section Evaluations

variable {α : Type*} [PseudoMetricSpace α]

/-- Distance between two empty target sets vanishes. -/
@[simp]
theorem gospaDist_empty_empty (c p : ℝ) :
    gospaDist c p (∅ : Finset α) ∅ = 0 := by
  by_cases h : 0 < c ∧ 0 < p
  · exact gospaDist_self h.1 h.2 ∅
  · exact gospaDist_of_not_pos h ∅ ∅

/-- GOSPA distance between a singleton `{x}` and `∅`. -/
theorem gospaDist_singleton_empty {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (x : α) :
    gospaDist c p ({x} : Finset α) ∅ = c / (2 : ℝ) ^ (1 / p) := by
  have hunique : ∀ γ, IsGospaAssignment ({x} : Finset α) (∅ : Finset α) γ → γ = ∅ := by
    intro γ hγ
    ext q
    simp only [Finset.notMem_empty, iff_false]
    intro hq
    exact (Finset.notMem_empty q.2) (hγ.1 q hq).2
  have hpow : gospaDistPow c p ({x} : Finset α) ∅ = c ^ p / 2 := by
    refine le_antisymm ?_ ?_
    · refine (gospaDistPow_le_of_isGospaAssignment hc.le p (IsGospaAssignment.empty {x} ∅)).trans_eq
        ?_
      simp [gospaCost_def]
    · refine le_gospaDistPow_of_forall c p ({x} : Finset α) ∅ fun γ hγ ↦ ?_
      rw [hunique γ hγ, gospaCost_def]
      simp
  rw [gospaDist_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ⟨hc, hp⟩), hpow,
    Real.div_rpow (Real.rpow_nonneg hc.le p) (by norm_num),
    ← Real.rpow_mul hc.le, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- GOSPA distance between `∅` and a singleton `{y}`. -/
theorem gospaDist_empty_singleton {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (y : α) :
    gospaDist c p ∅ ({y} : Finset α) = c / (2 : ℝ) ^ (1 / p) := by
  rw [gospaDist_comm, gospaDist_singleton_empty hc hp]

/-- GOSPA distance between two singletons `{x}` and `{y}` equals `min (dist x y) c`. -/
theorem gospaDist_singleton_singleton {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (x y : α) :
    gospaDist c p ({x} : Finset α) ({y} : Finset α) = min (dist x y) c := by
  have hmem : IsGospaAssignment ({x} : Finset α) ({y} : Finset α) {(x, y)} := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      simp only [Finset.mem_singleton] at hq
      subst hq
      simp
    · intro _ _ _ h₁ h₂
      simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rw [h₁.2, h₂.2]
    · intro _ _ _ h₁ h₂
      simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rw [h₁.1, h₂.1]
  have hcases : ∀ γ, IsGospaAssignment ({x} : Finset α) ({y} : Finset α) γ →
      γ = ∅ ∨ γ = {(x, y)} := by
    intro γ hγ
    by_cases hne : γ.Nonempty
    · right
      obtain ⟨q, hq⟩ := hne
      have hq1 : q.1 = x := Finset.mem_singleton.mp (hγ.1 q hq).1
      have hq2 : q.2 = y := Finset.mem_singleton.mp (hγ.1 q hq).2
      have hqeq : q = (x, y) := Prod.ext hq1 hq2
      ext r
      simp only [Finset.mem_singleton]
      constructor
      · intro hr
        have hr1 : r.1 = x := Finset.mem_singleton.mp (hγ.1 r hr).1
        have hr2 : r.2 = y := Finset.mem_singleton.mp (hγ.1 r hr).2
        exact Prod.ext hr1 hr2
      · rintro rfl
        exact hqeq ▸ hq
    · left
      exact Finset.not_nonempty_iff_eq_empty.mp hne
  have hpow : gospaDistPow c p ({x} : Finset α) ({y} : Finset α) =
      min (dist x y ^ p) (c ^ p) := by
    refine le_antisymm ?_ ?_
    · refine le_min ?_ ?_
      · refine (gospaDistPow_le_of_isGospaAssignment hc.le p hmem).trans_eq ?_
        simp [gospaCost_def]
      · refine (gospaDistPow_le_of_isGospaAssignment hc.le p
          (IsGospaAssignment.empty {x} {y})).trans_eq ?_
        rw [gospaCost_def]
        simp
        ring
    · refine le_gospaDistPow_of_forall c p ({x} : Finset α) ({y} : Finset α) fun γ hγ ↦ ?_
      rcases hcases γ hγ with rfl | rfl
      · rw [gospaCost_def]
        simp only [Finset.sum_empty, Finset.card_empty, Finset.card_singleton, Nat.cast_zero,
          Nat.cast_one, sub_zero, zero_add]
        nlinarith [min_le_right (dist x y ^ p) (c ^ p)]
      · rw [gospaCost_def]
        simp only [Finset.sum_singleton, Finset.card_singleton, sub_self, add_zero, mul_zero]
        exact min_le_left _ _
  have hmin_eq : (min (dist x y ^ p) (c ^ p)) ^ (1 / p) = min (dist x y) c := by
    by_cases hdc : dist x y ≤ c
    · have hpow_le : dist x y ^ p ≤ c ^ p := Real.rpow_le_rpow dist_nonneg hdc hp.le
      rw [min_eq_left hpow_le, min_eq_left hdc, ← Real.rpow_mul dist_nonneg,
        mul_one_div_cancel hp.ne', Real.rpow_one]
    · have hcd : c ≤ dist x y := (lt_of_not_ge hdc).le
      have hpow_le : c ^ p ≤ dist x y ^ p := Real.rpow_le_rpow hc.le hcd hp.le
      rw [min_eq_right hpow_le, min_eq_right hcd, ← Real.rpow_mul hc.le,
        mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [gospaDist_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ⟨hc, hp⟩), hpow, hmin_eq]

/-- For $p = 2$, $d_2^{(c,2)}(\{x\}, \emptyset) = c / \sqrt{2}$. -/
theorem gospaDist_two_singleton_empty {c : ℝ} (hc : 0 < c) (x : α) :
    gospaDist c 2 ({x} : Finset α) ∅ = c / Real.sqrt 2 := by
  rw [gospaDist_singleton_empty hc (by norm_num), Real.sqrt_eq_rpow]

/-- For $p = 2$, $d_2^{(c,2)}(\emptyset, \{y\}) = c / \sqrt{2}$. -/
theorem gospaDist_two_empty_singleton {c : ℝ} (hc : 0 < c) (y : α) :
    gospaDist c 2 ∅ ({y} : Finset α) = c / Real.sqrt 2 := by
  rw [gospaDist_comm, gospaDist_two_singleton_empty hc]

/-- For $p = 2$, the squared singleton-singleton GOSPA distance splits via the cutoff indicator:
$[d_2^{(c,2)}(\{x\}, \{y\})]^2 =
\mathbf{1}_{d(x,y) \le c}\, d(x,y)^2 + (1 - \mathbf{1}_{d(x,y) \le c})\, c^2$. -/
theorem gospaDist_two_singleton_singleton_sq {c : ℝ} (hc : 0 < c) (x y : α) :
    gospaDist c 2 ({x} : Finset α) ({y} : Finset α) ^ 2 =
      (if dist x y ≤ c then 1 else 0) * dist x y ^ 2 +
        (1 - (if dist x y ≤ c then 1 else 0)) * c ^ 2 := by
  rw [gospaDist_singleton_singleton hc (by norm_num)]
  split_ifs with h
  · simp [min_eq_left h]
  · simp [min_eq_right (lt_of_not_ge h).le]

end Evaluations

section MetricConstructors

/-- Explicit `PseudoMetricSpace (Finset α)` structure induced by `Metric.gospaDist c p`
for `0 < c` and `1 ≤ p`. (Not registered as a global instance to avoid diamonds.) -/
@[instance_reducible]
noncomputable def gospaPseudoMetricSpace {α : Type*} [PseudoMetricSpace α]
    {c p : ℝ} (hc : 0 < c) (hp : 1 ≤ p) : PseudoMetricSpace (Finset α) where
  dist := gospaDist c p
  dist_self := gospaDist_self hc (lt_of_lt_of_le zero_lt_one hp)
  dist_comm := gospaDist_comm c p
  dist_triangle := gospaDist_triangle hc hp

/-- Explicit `MetricSpace (Finset α)` structure induced by `Metric.gospaDist c p`
when `α` is a `MetricSpace` and `0 < c`, `1 ≤ p`. -/
@[instance_reducible]
noncomputable def gospaMetricSpace {α : Type*} [MetricSpace α]
    {c p : ℝ} (hc : 0 < c) (hp : 1 ≤ p) : MetricSpace (Finset α) :=
  @MetricSpace.mk (Finset α) (gospaPseudoMetricSpace hc hp)
    fun h ↦ (gospaDist_eq_zero_iff hc (lt_of_lt_of_le zero_lt_one hp) _ _).mp h


/-- The distance of the explicit GOSPA pseudometric structure is `gospaDist c p`. -/
theorem _root_.PaperLib.Metric.gospaPseudoMetricSpace_dist {α : Type*} [PseudoMetricSpace α]
    {c p : ℝ} (hc : 0 < c) (hp : 1 ≤ p) (X Y : Finset α) :
    @dist (Finset α) (_root_.Metric.gospaPseudoMetricSpace (α := α) hc hp).toDist X Y =
      _root_.Metric.gospaDist c p X Y := by
  delta _root_.Metric.gospaPseudoMetricSpace
  rfl

/-- The distance of the explicit GOSPA metric structure is `gospaDist c p`. -/
theorem _root_.PaperLib.Metric.gospaMetricSpace_dist {α : Type*} [MetricSpace α]
    {c p : ℝ} (hc : 0 < c) (hp : 1 ≤ p) (X Y : Finset α) :
    @dist (Finset α) (_root_.Metric.gospaMetricSpace (α := α) hc hp).toDist X Y =
      _root_.Metric.gospaDist c p X Y := by
  delta _root_.Metric.gospaMetricSpace _root_.Metric.gospaPseudoMetricSpace
  rfl

end MetricConstructors

section Witnesses

/-- Concrete two-point matching witness on `ℝ`: `d_1^{(2,2)}({0, 4}, {1, 3}) = 2`. -/
theorem gospaDist_real_pair_witness :
    gospaDist 2 1 ({(0 : ℝ), 4} : Finset ℝ) ({1, 3} : Finset ℝ) = 2 := by
  have hassign : IsGospaAssignment ({(0 : ℝ), 4} : Finset ℝ) ({1, 3} : Finset ℝ)
      ({(0, 1), (4, 3)} : Finset (ℝ × ℝ)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> simp
    · intro a b₁ b₂ h₁ h₂
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h₂ with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;> first | rfl | norm_num at h2a
    · intro a₁ a₂ b h₁ h₂
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h₂ with ⟨rfl, h2b⟩ | ⟨rfl, h2b⟩ <;> first | rfl | norm_num at h2b
  have hle : gospaDistPow 2 1 ({(0 : ℝ), 4} : Finset ℝ) ({1, 3} : Finset ℝ) ≤ 2 := by
    refine (gospaDistPow_le_of_isGospaAssignment (by norm_num) 1 hassign).trans_eq ?_
    rw [gospaCost_def]
    have hne : ((0 : ℝ), (1 : ℝ)) ≠ (4, 3) := by norm_num
    rw [Finset.sum_pair hne, Finset.card_pair hne]
    have hx : ({(0 : ℝ), 4} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    have hy : ({(1 : ℝ), 3} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    rw [hx, hy]
    norm_num [Real.dist_eq]
  have hge : 2 ≤ gospaDistPow 2 1 ({(0 : ℝ), 4} : Finset ℝ) ({1, 3} : Finset ℝ) := by
    refine le_gospaDistPow_of_forall 2 1 ({(0 : ℝ), 4} : Finset ℝ) ({1, 3} : Finset ℝ) fun γ hγ ↦ ?_
    rw [gospaCost_def]
    have hx : ({(0 : ℝ), 4} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    have hy : ({(1 : ℝ), 3} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    have hdist_ge : ∀ q ∈ γ, (1 : ℝ) ≤ dist q.1 q.2 := by
      intro q hq
      have hq1 := (hγ.1 q hq).1
      have hq2 := (hγ.1 q hq).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
      rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2 <;>
        rw [h1, h2, Real.dist_eq] <;> norm_num
    have hsum_ge : (γ.card : ℝ) ≤ ∑ q ∈ γ, dist q.1 q.2 ^ (1 : ℝ) := by
      calc
        (γ.card : ℝ) = ∑ _q ∈ γ, (1 : ℝ) := by simp
        _ ≤ ∑ q ∈ γ, dist q.1 q.2 ^ (1 : ℝ) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          simpa using hdist_ge q hq
    rw [hx, hy]
    nlinarith [show (γ.card : ℝ) ≤ 2 from by exact_mod_cast hx ▸ hγ.card_le_left]
  rw [gospaDist_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ⟨by norm_num, by norm_num⟩),
    le_antisymm hle hge]
  norm_num

/-- Cutoff activation witness on `ℝ`: `d_2^{(1,2)}({0}, {5}) = 1 < 5`. -/
theorem gospaDist_real_cutoff_witness :
    gospaDist 1 2 ({(0 : ℝ)} : Finset ℝ) ({5} : Finset ℝ) = 1 := by
  rw [gospaDist_singleton_singleton (by norm_num) (by norm_num)]
  norm_num [Real.dist_eq]

/-- Strict triangle-inequality witness on `ℝ` for $p = 2, c = 2$:
$d_2^{(2,2)}(\emptyset, \{0, 2\}) = 2 < \sqrt{2} + \sqrt{2}$. -/
theorem gospaDist_real_triangle_strict_witness :
    gospaDist 2 2 (∅ : Finset ℝ) ({0, 2} : Finset ℝ) <
      gospaDist 2 2 (∅ : Finset ℝ) ({0} : Finset ℝ) +
        gospaDist 2 2 ({0} : Finset ℝ) ({0, 2} : Finset ℝ) := by
  have h02 : gospaDist 2 2 (∅ : Finset ℝ) ({0, 2} : Finset ℝ) = 2 := by
    have hunique : ∀ γ, IsGospaAssignment (∅ : Finset ℝ) ({0, 2} : Finset ℝ) γ → γ = ∅ := by
      intro γ hγ; ext q; simp only [Finset.notMem_empty, iff_false]
      intro hq; exact (Finset.notMem_empty q.1) (hγ.1 q hq).1
    have hpow : gospaDistPow 2 2 (∅ : Finset ℝ) ({0, 2} : Finset ℝ) = 4 := by
      refine le_antisymm ?_ ?_
      · refine (gospaDistPow_le_of_isGospaAssignment (by norm_num) 2
          (IsGospaAssignment.empty ∅ {0, 2})).trans_eq ?_
        rw [gospaCost_def, Finset.card_empty, Finset.card_pair (by norm_num)]
        norm_num
      · refine le_gospaDistPow_of_forall 2 2 (∅ : Finset ℝ) ({0, 2} : Finset ℝ) fun γ hγ ↦ ?_
        rw [hunique γ hγ, gospaCost_def, Finset.card_empty, Finset.card_pair (by norm_num)]
        norm_num
    rw [gospaDist_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ⟨by norm_num, by norm_num⟩),
      hpow]
    norm_num
  have h0 : gospaDist 2 2 (∅ : Finset ℝ) ({0} : Finset ℝ) = Real.sqrt 2 := by
    rw [gospaDist_two_empty_singleton (by norm_num),
      div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))]
    norm_num
  have h12 : gospaDist 2 2 ({0} : Finset ℝ) ({0, 2} : Finset ℝ) = Real.sqrt 2 := by
    have hassign : IsGospaAssignment ({(0 : ℝ)} : Finset ℝ) ({0, 2} : Finset ℝ) {(0, 0)} := by
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        simp only [Finset.mem_singleton] at hq
        subst hq
        simp
      · intro a b₁ b₂ h₁ h₂
        simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
        rw [h₁.2, h₂.2]
      · intro a₁ a₂ b h₁ h₂
        simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
        rw [h₁.1, h₂.1]
    have hle : gospaDistPow 2 2 ({(0 : ℝ)} : Finset ℝ) ({0, 2} : Finset ℝ) ≤ 2 := by
      refine (gospaDistPow_le_of_isGospaAssignment (by norm_num) 2 hassign).trans_eq ?_
      rw [gospaCost_def, Finset.card_singleton, Finset.card_pair (by norm_num)]
      norm_num
    have hge : 2 ≤ gospaDistPow 2 2 ({(0 : ℝ)} : Finset ℝ) ({0, 2} : Finset ℝ) := by
      refine le_gospaDistPow_of_forall 2 2 ({(0 : ℝ)} : Finset ℝ) ({0, 2} : Finset ℝ) fun γ hγ ↦ ?_
      rw [gospaCost_def, Finset.card_singleton, Finset.card_pair (by norm_num)]
      have hcard : (γ.card : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_singleton (0 : ℝ)) ▸ hγ.card_le_left
      have hsum : 0 ≤ ∑ q ∈ γ, dist q.1 q.2 ^ (2 : ℝ) :=
        Finset.sum_nonneg fun q _ ↦ Real.rpow_nonneg dist_nonneg 2
      nlinarith
    rw [gospaDist_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ⟨by norm_num, by norm_num⟩),
      le_antisymm hle hge, ← Real.sqrt_eq_rpow]
  rw [h02, h0, h12]
  have hsq : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

end Witnesses

end Metric
