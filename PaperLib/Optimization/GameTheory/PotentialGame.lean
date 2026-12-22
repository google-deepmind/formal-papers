module

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Monderer–Shapley Potential Games and Finite Improvement Paths

This module develops Monderer and Shapley's theory of exact, weighted, and ordinal potential games
(`IsExactPotentialOn`, `IsExactPotential`, `IsWeightedPotentialOn`, `IsOrdinalPotentialOn`), their
hierarchy and constant-difference uniqueness (`IsExactPotentialOn.sub_eq_sub`), pure equilibrium
attainment at global potential maximizers and on compact strategy spaces
(`exists_isNashEquilibriumOn_of_isWeightedPotentialOn_compact`), strict better-response dynamics and
finite improvement path bounds (`BetterResponseStepOn`, `IsImprovementPathOn`,
`exists_isNashEquilibriumOn_of_isOrdinalPotentialOn_finite`), the Monderer–Shapley four-cycle
characterization (`exists_isExactPotentialOn_iff_fourCycle`), and the Cournot oligopoly potential
game (`cournotPayoff`, `cournotPotential`, `exists_cournot_isNashEquilibriumOn`) contrasted with
Matching Pennies.

## Main declarations

- `GameTheory.IsExactPotentialOn`, `GameTheory.IsExactPotential`,
  `GameTheory.IsWeightedPotentialOn`, `GameTheory.IsOrdinalPotentialOn`: exact, weighted, and
  ordinal potential predicates.
- `GameTheory.isWeightedPotentialOn_one_iff`, `GameTheory.IsExactPotentialOn.isOrdinalPotentialOn`,
  `GameTheory.IsWeightedPotentialOn.isOrdinalPotentialOn`,
  `GameTheory.IsExactPotentialOn.sub_eq_sub`: potential hierarchy and uniqueness up to a constant.
- `GameTheory.IsOrdinalPotentialOn.isNashEquilibriumOn_of_isMaxOn`,
  `GameTheory.IsWeightedPotentialOn.isNashEquilibriumOn_of_isMaxOn`,
  `GameTheory.exists_isNashEquilibriumOn_of_isWeightedPotentialOn_compact`: potential maximizers and
  existence on compact strategy spaces.
- `GameTheory.BetterResponseStepOn`, `GameTheory.IsImprovementPathOn`,
  `GameTheory.IsOrdinalPotentialOn.not_transGen_betterResponseStepOn_self`,
  `GameTheory.IsOrdinalPotentialOn.improvementPath_length_le_pred`,
  `GameTheory.exists_isNashEquilibriumOn_of_isOrdinalPotentialOn_finite`: strict better-response
  dynamics, cycle-freedom, path-length bounds, and finite equilibrium existence.
- `GameTheory.exists_isExactPotentialOn_iff_fourCycle`: Monderer–Shapley four-cycle
  characterization of exact potential games.
- `GameTheory.cournotPayoff`, `GameTheory.cournotPotential`,
  `GameTheory.isExactPotential_cournotPotential`, `GameTheory.exists_cournot_isNashEquilibriumOn`,
  `GameTheory.not_exists_isExactPotential_matchingPennies`,
  `GameTheory.not_exists_isOrdinalPotentialOn_matchingPennies`: Cournot oligopoly potential and
  Matching Pennies non-potentiality witnesses.

## References

* Stefanos Leonardos, Georgios Piliouras, *Exploration-Exploitation in Multi-Agent Learning:
  Catastrophe Theory Meets Game Theory*, arXiv:2012.03083 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace GameTheory

section CoordinateInterpolation

variable {ι : Type*} {X : ι → Type*}

/-- Hybrid profile interpolating coordinatewise from anchor `a` to target `x` along an enumeration
`e : ι ≃ Fin n`: coordinates with `e j < m` take `x j` and remaining coordinates take `a j`. -/
private def hybridProfile {n : ℕ} (e : ι ≃ Fin n) (a x : ∀ j, X j) (m : ℕ) : ∀ j, X j :=
  fun j ↦ if (e j : ℕ) < m then x j else a j

private lemma hybridProfile_zero {n : ℕ} (e : ι ≃ Fin n) (a x : ∀ j, X j) :
    hybridProfile e a x 0 = a := by
  ext j; simp [hybridProfile]

private lemma hybridProfile_card {n : ℕ} (e : ι ≃ Fin n) (a x : ∀ j, X j) :
    hybridProfile e a x n = x := by
  ext j; simp [hybridProfile, (e j).isLt]

private lemma hybridProfile_mem {n : ℕ} {S : ∀ i, Set (X i)} (e : ι ≃ Fin n) {a x : ∀ j, X j}
    (ha : a ∈ Set.pi Set.univ S) (hx : x ∈ Set.pi Set.univ S) (m : ℕ) :
    hybridProfile e a x m ∈ Set.pi Set.univ S := by
  intro j _
  simp only [hybridProfile]
  split_ifs
  · exact hx j trivial
  · exact ha j trivial

private lemma hybridProfile_succ [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n) (a x : ∀ j, X j)
    (m : Fin n) :
    hybridProfile e a x ((m : ℕ) + 1) =
      Function.update (hybridProfile e a x m) (e.symm m) (x (e.symm m)) := by
  ext j
  by_cases hjm : j = e.symm m
  · subst hjm; simp [hybridProfile]
  · have he_ne : (e j : ℕ) ≠ (m : ℕ) := fun heq ↦
      hjm ((e.symm_apply_apply j).symm.trans (congr_arg e.symm (Fin.ext heq)))
    have hlt_iff : (e j : ℕ) < (m : ℕ) + 1 ↔ (e j : ℕ) < (m : ℕ) := by omega
    simp only [Function.update_of_ne hjm, hybridProfile, hlt_iff]

private lemma hybridProfile_update_eq_of_le [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n)
    (a x : ∀ j, X j) (i : ι) (yi : X i) {k : ℕ} (hk : k ≤ (e i : ℕ)) :
    hybridProfile e a (Function.update x i yi) k = hybridProfile e a x k := by
  ext j
  simp only [hybridProfile]
  split_ifs with hlt
  · exact Function.update_of_ne (fun hEq ↦ by subst hEq; omega) yi x
  · rfl

private lemma hybridProfile_update_eq_of_lt [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n)
    (a x : ∀ j, X j) (i : ι) (yi : X i) {k : ℕ} (hk : (e i : ℕ) < k) :
    hybridProfile e a (Function.update x i yi) k =
      Function.update (hybridProfile e a x k) i yi := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [hybridProfile, hk]
  · simp [hybridProfile, Function.update_of_ne hji]

private lemma update_mem_univ_pi [DecidableEq ι] {S : ∀ i, Set (X i)} {x : ∀ j, X j}
    (hx : x ∈ Set.pi Set.univ S) {i : ι} {y : X i} (hy : y ∈ S i) :
    Function.update x i y ∈ Set.pi Set.univ S := by
  intro j _
  by_cases hji : j = i
  · subst hji; simpa only [Function.update_self] using hy
  · simpa only [Function.update_of_ne hji] using hx j trivial

end CoordinateInterpolation

section PotentialHierarchy

variable {ι : Type*} {X : ι → Type*} {β γ : Type*} [DecidableEq ι]

/-- Map $\Phi$ is an exact potential for payoff family $u$ on the constrained profile space
$\prod_i S_i$ if every unilateral deviation within $S_i$ changes $u_i$ and $\Phi$ by the same
additive group increment. -/
def IsExactPotentialOn [AddCommGroup β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (Φ : (∀ j, X j) → β) : Prop :=
  ∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
    u i (Function.update x i y) - u i x = Φ (Function.update x i y) - Φ x

/-- Definitional equality for `IsExactPotentialOn`. -/
theorem isExactPotentialOn_def [AddCommGroup β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (Φ : (∀ j, X j) → β) :
    IsExactPotentialOn S u Φ =
      (∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
        u i (Function.update x i y) - u i x = Φ (Function.update x i y) - Φ x) := rfl

/-- Logical characterization of `IsExactPotentialOn`. -/
@[grind =]
theorem isExactPotentialOn_iff [AddCommGroup β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β} :
    IsExactPotentialOn S u Φ ↔
      ∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
        u i (Function.update x i y) - u i x = Φ (Function.update x i y) - Φ x := Iff.rfl

/-- Map $\Phi$ is an unconstrained exact potential for payoff family $u$ across the full ambient
profile space $\prod_j X_j$. -/
def IsExactPotential [AddCommGroup β] (u : ι → (∀ j, X j) → β) (Φ : (∀ j, X j) → β) : Prop :=
  ∀ (x : ∀ j, X j) (i : ι) (y : X i),
    u i (Function.update x i y) - u i x = Φ (Function.update x i y) - Φ x

/-- Definitional equality for `IsExactPotential`. -/
theorem isExactPotential_def [AddCommGroup β] (u : ι → (∀ j, X j) → β) (Φ : (∀ j, X j) → β) :
    IsExactPotential u Φ =
      (∀ (x : ∀ j, X j) (i : ι) (y : X i),
        u i (Function.update x i y) - u i x = Φ (Function.update x i y) - Φ x) := rfl

/-- Logical characterization of `IsExactPotential`. -/
@[simp, grind =]
theorem isExactPotential_iff [AddCommGroup β] {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β} :
    IsExactPotential u Φ ↔
      ∀ (x : ∀ j, X j) (i : ι) (y : X i),
        u i (Function.update x i y) - u i x = Φ (Function.update x i y) - Φ x := Iff.rfl

/-- Constrained exact potentiality on `fun _ ↦ Set.univ` coincides with `IsExactPotential`. -/
@[simp]
theorem isExactPotentialOn_univ_iff [AddCommGroup β] {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β} :
    IsExactPotentialOn (fun _ ↦ Set.univ) u Φ ↔ IsExactPotential u Φ := by
  simp only [isExactPotentialOn_iff, Set.pi_univ, Set.mem_univ, forall_const, isExactPotential_iff]

/-- Every ambient exact potential restricts to an exact potential on any feasible family $S$. -/
theorem IsExactPotential.isExactPotentialOn [AddCommGroup β]
    {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β} (h : IsExactPotential u Φ)
    (S : ∀ i, Set (X i)) : IsExactPotentialOn S u Φ :=
  fun x _ i y _ ↦ h x i y

/-- Map $\Phi$ is a $w$-weighted potential for payoff family $u$ on $\prod_i S_i$ over a ring
$\beta$ if every unilateral deviation scales the potential increment by weight $w_i$. -/
def IsWeightedPotentialOn [Ring β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (w : ι → β) (Φ : (∀ j, X j) → β) : Prop :=
  ∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
    u i (Function.update x i y) - u i x = w i * (Φ (Function.update x i y) - Φ x)

/-- Definitional equality for `IsWeightedPotentialOn`. -/
theorem isWeightedPotentialOn_def [Ring β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (w : ι → β) (Φ : (∀ j, X j) → β) :
    IsWeightedPotentialOn S u w Φ =
      (∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
        u i (Function.update x i y) - u i x = w i * (Φ (Function.update x i y) - Φ x)) := rfl

/-- Logical characterization of `IsWeightedPotentialOn`. -/
@[grind =]
theorem isWeightedPotentialOn_iff [Ring β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {w : ι → β} {Φ : (∀ j, X j) → β} :
    IsWeightedPotentialOn S u w Φ ↔
      ∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
        u i (Function.update x i y) - u i x = w i * (Φ (Function.update x i y) - Φ x) := Iff.rfl

/-- Over any ring $\beta$, a map $\Phi$ is a unit-weighted potential (`w = fun _ ↦ 1`) on
$\prod_i S_i$ if and only if $\Phi$ is an exact potential on $\prod_i S_i$. -/
@[simp]
theorem isWeightedPotentialOn_one_iff [Ring β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β} :
    IsWeightedPotentialOn S u (fun _ ↦ 1) Φ ↔ IsExactPotentialOn S u Φ := by
  simp only [isWeightedPotentialOn_iff, one_mul, isExactPotentialOn_iff]

/-- Every exact potential over a ring $\beta$ is a $1$-weighted potential. -/
theorem IsExactPotentialOn.isWeightedPotentialOn_one [Ring β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β}
    (h : IsExactPotentialOn S u Φ) :
    IsWeightedPotentialOn S u (fun _ ↦ 1) Φ :=
  isWeightedPotentialOn_one_iff.mpr h

/-- Map $\Phi$ into a preordered set $\gamma$ is an ordinal potential for preordered payoffs $u$ on
$\prod_i S_i$ if strict unilateral payoff improvements coincide with strict potential increases. -/
def IsOrdinalPotentialOn [Preorder β] [Preorder γ] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (Φ : (∀ j, X j) → γ) : Prop :=
  ∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
    u i x < u i (Function.update x i y) ↔ Φ x < Φ (Function.update x i y)

/-- Definitional equality for `IsOrdinalPotentialOn`. -/
theorem isOrdinalPotentialOn_def [Preorder β] [Preorder γ]
    (S : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → β) (Φ : (∀ j, X j) → γ) :
    IsOrdinalPotentialOn S u Φ =
      (∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
        u i x < u i (Function.update x i y) ↔ Φ x < Φ (Function.update x i y)) := rfl

/-- Logical characterization of `IsOrdinalPotentialOn`. -/
@[simp, grind =]
theorem isOrdinalPotentialOn_iff [Preorder β] [Preorder γ]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → γ} :
    IsOrdinalPotentialOn S u Φ ↔
      ∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
        u i x < u i (Function.update x i y) ↔ Φ x < Φ (Function.update x i y) := Iff.rfl

/-- Over any ordered additive abelian group $\beta$, every exact potential on $\prod_i S_i$ is an
ordinal potential on $\prod_i S_i$. -/
theorem IsExactPotentialOn.isOrdinalPotentialOn [AddCommGroup β]
    [PartialOrder β] [IsOrderedAddMonoid β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β} (h : IsExactPotentialOn S u Φ) :
    IsOrdinalPotentialOn S u Φ := by
  intro x hx i y hy
  rw [← sub_pos, h x hx i y hy, sub_pos]

/-- Over an ordered ring $\beta$ in which left multiplication by each weight $w_i$ preserves and
reflects strict positivity, every $w$-weighted potential on $\prod_i S_i$ is an ordinal potential
on $\prod_i S_i$. -/
theorem IsWeightedPotentialOn.isOrdinalPotentialOn_of_mul_pos_iff
    [Ring β] [PartialOrder β] [IsOrderedAddMonoid β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {w : ι → β} {Φ : (∀ j, X j) → β}
    (h : IsWeightedPotentialOn S u w Φ) (hw : ∀ i d, 0 < w i * d ↔ 0 < d) :
    IsOrdinalPotentialOn S u Φ := by
  intro x hx i y hy
  rw [← sub_pos, h x hx i y hy, hw i, sub_pos]

/-- Over a linearly ordered strictly ordered ring $\beta$, every $w$-weighted potential on
$\prod_i S_i$ with strictly positive weights $0 < w_i$ is an ordinal potential on $\prod_i S_i$. -/
theorem IsWeightedPotentialOn.isOrdinalPotentialOn [Ring β]
    [LinearOrder β] [IsStrictOrderedRing β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {w : ι → β} {Φ : (∀ j, X j) → β}
    (h : IsWeightedPotentialOn S u w Φ) (hw : ∀ i, 0 < w i) :
    IsOrdinalPotentialOn S u Φ :=
  h.isOrdinalPotentialOn_of_mul_pos_iff fun i _ ↦ mul_pos_iff_of_pos_left (hw i)

/-- Constant-difference uniqueness of exact potentials: on a finite player set $\iota$, any two
exact potentials $\Phi_1, \Phi_2$ for $u$ on $\prod_i S_i$ satisfy
$\Phi_1(x) - \Phi_2(x) = \Phi_1(y) - \Phi_2(y)$ for all feasible profiles $x, y \in \prod_i S_i$. -/
theorem IsExactPotentialOn.sub_eq_sub [Finite ι] [AddCommGroup β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {Φ₁ Φ₂ : (∀ j, X j) → β}
    (hΦ₁ : IsExactPotentialOn S u Φ₁) (hΦ₂ : IsExactPotentialOn S u Φ₂)
    {x y : ∀ j, X j} (hx : x ∈ Set.pi Set.univ S) (hy : y ∈ Set.pi Set.univ S) :
    Φ₁ x - Φ₂ x = Φ₁ y - Φ₂ y := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hstep : ∀ k ≤ Fintype.card ι,
      Φ₁ (hybridProfile e x y k) - Φ₂ (hybridProfile e x y k) = Φ₁ x - Φ₂ x := by
    intro k hk
    induction k with
    | zero => rw [hybridProfile_zero]
    | succ k ih =>
      let m : Fin (Fintype.card ι) := ⟨k, hk⟩
      have hz : hybridProfile e x y k ∈ Set.pi Set.univ S := hybridProfile_mem e hx hy k
      have hy_m : y (e.symm m) ∈ S (e.symm m) := hy (e.symm m) trivial
      have h1 := hΦ₁ (hybridProfile e x y k) hz (e.symm m) (y (e.symm m)) hy_m
      have h2 := hΦ₂ (hybridProfile e x y k) hz (e.symm m) (y (e.symm m)) hy_m
      have heq_inc :
          Φ₁ (hybridProfile e x y (k + 1)) - Φ₁ (hybridProfile e x y k) =
            Φ₂ (hybridProfile e x y (k + 1)) - Φ₂ (hybridProfile e x y k) := by
        change Φ₁ (hybridProfile e x y ((m : ℕ) + 1)) - Φ₁ (hybridProfile e x y m) =
          Φ₂ (hybridProfile e x y ((m : ℕ) + 1)) - Φ₂ (hybridProfile e x y m)
        rw [hybridProfile_succ, ← h1, h2]
      exact (sub_eq_sub_iff_sub_eq_sub.mp heq_inc).trans (ih (Nat.le_of_succ_le hk))
  have hcard := hstep (Fintype.card ι) le_rfl
  rw [hybridProfile_card] at hcard
  exact hcard.symm

/-- Unconstrained constant-difference uniqueness of exact potentials over a finite player set. -/
theorem IsExactPotential.sub_eq_sub [Finite ι] [AddCommGroup β]
    {u : ι → (∀ j, X j) → β} {Φ₁ Φ₂ : (∀ j, X j) → β}
    (hΦ₁ : IsExactPotential u Φ₁) (hΦ₂ : IsExactPotential u Φ₂) (x y : ∀ j, X j) :
    Φ₁ x - Φ₂ x = Φ₁ y - Φ₂ y :=
  (hΦ₁.isExactPotentialOn (fun _ ↦ Set.univ)).sub_eq_sub
    (hΦ₂.isExactPotentialOn (fun _ ↦ Set.univ)) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)

end PotentialHierarchy

section PotentialMaximizers

variable {ι : Type*} {X : ι → Type*} {β γ : Type*} [DecidableEq ι]

/-- Any global maximizer $x$ of an ordinal potential $\Phi$ on $\prod_i S_i$ is a constrained pure
Nash equilibrium when the payoff codomain $\beta$ is linearly ordered. -/
theorem IsOrdinalPotentialOn.isNashEquilibriumOn_of_isMaxOn
    [LinearOrder β] [Preorder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hpot : IsOrdinalPotentialOn S u Φ) {x : ∀ j, X j}
    (hx : x ∈ Set.pi Set.univ S) (hmax : IsMaxOn Φ (Set.pi Set.univ S) x) :
    IsNashEquilibriumOn S u x := by
  rw [isNashEquilibriumOn_iff]
  refine ⟨fun i ↦ hx i trivial, fun i y hy ↦ ?_⟩
  have hle : Φ (Function.update x i y) ≤ Φ x :=
    isMaxOn_iff.mp hmax (Function.update x i y) (update_mem_univ_pi hx hy)
  exact not_lt.mp (mt (hpot x hx i y hy).mp (not_lt_of_ge hle))

/-- Any global maximizer $x$ of a $w$-weighted potential $\Phi$ on $\prod_i S_i$ over a partially
ordered ring $\beta$ with nonnegative weights $0 \le w_i$ is a constrained pure Nash equilibrium. -/
theorem IsWeightedPotentialOn.isNashEquilibriumOn_of_isMaxOn
    [Ring β] [PartialOrder β] [IsOrderedRing β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {w : ι → β} {Φ : (∀ j, X j) → β}
    (hpot : IsWeightedPotentialOn S u w Φ) (hw : ∀ i, 0 ≤ w i) {x : ∀ j, X j}
    (hx : x ∈ Set.pi Set.univ S) (hmax : IsMaxOn Φ (Set.pi Set.univ S) x) :
    IsNashEquilibriumOn S u x := by
  rw [isNashEquilibriumOn_iff]
  refine ⟨fun i ↦ hx i trivial, fun i y hy ↦ ?_⟩
  have hsub_le : Φ (Function.update x i y) - Φ x ≤ 0 :=
    sub_nonpos.mpr (isMaxOn_iff.mp hmax (Function.update x i y) (update_mem_univ_pi hx hy))
  have hu_sub : u i (Function.update x i y) - u i x ≤ 0 := by
    rw [hpot x hx i y hy]
    exact mul_nonpos_of_nonneg_of_nonpos (hw i) hsub_le
  exact sub_nonpos.mp hu_sub

/-- Any global maximizer $x$ of an exact potential $\Phi$ on $\prod_i S_i$ over an ordered additive
abelian group $\beta$ is a constrained pure Nash equilibrium. -/
theorem IsExactPotentialOn.isNashEquilibriumOn_of_isMaxOn
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β} (hpot : IsExactPotentialOn S u Φ)
    {x : ∀ j, X j} (hx : x ∈ Set.pi Set.univ S) (hmax : IsMaxOn Φ (Set.pi Set.univ S) x) :
    IsNashEquilibriumOn S u x := by
  rw [isNashEquilibriumOn_iff]
  refine ⟨fun i ↦ hx i trivial, fun i y hy ↦ ?_⟩
  have hsub_le : Φ (Function.update x i y) - Φ x ≤ 0 :=
    sub_nonpos.mpr (isMaxOn_iff.mp hmax (Function.update x i y) (update_mem_univ_pi hx hy))
  exact sub_nonpos.mp (by rw [hpot x hx i y hy]; exact hsub_le)

/-- Pure Nash equilibrium existence for continuous weighted real potential games on nonempty compact
strategy spaces: $\Phi$ attains its global maximum on $\prod_i S_i$ at a constrained pure Nash
equilibrium. -/
theorem exists_isNashEquilibriumOn_of_isWeightedPotentialOn_compact
    [∀ i, TopologicalSpace (X i)] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    {w : ι → ℝ} {Φ : (∀ j, X j) → ℝ} (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsCompact (S i))
    (hw : ∀ i, 0 ≤ w i) (hpot : IsWeightedPotentialOn S u w Φ)
    (hcont : ContinuousOn Φ (Set.pi Set.univ S)) :
    ∃ x, IsNashEquilibriumOn S u x ∧ IsMaxOn Φ (Set.pi Set.univ S) x := by
  have hpi_ne : (Set.pi Set.univ S).Nonempty :=
    ⟨fun i ↦ (hne i).choose, fun i _ ↦ (hne i).choose_spec⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_univ_pi hcomp).exists_isMaxOn hpi_ne hcont
  exact ⟨x, hpot.isNashEquilibriumOn_of_isMaxOn hw hx hmax, hmax⟩

end PotentialMaximizers

section ImprovementDynamics

variable {ι : Type*} {X : ι → Type*} {β γ : Type*} [DecidableEq ι]

/-- Unilateral strict better-response step on $\prod_i S_i$: `BetterResponseStepOn S u x y` holds
when $x \in \prod_i S_i$ and some player $i$ switches to $z \in S_i$ so that
$y = (z, x_{-i})$ and $u_i(x) < u_i(y)$. -/
def BetterResponseStepOn [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (x y : ∀ j, X j) : Prop :=
  x ∈ Set.pi Set.univ S ∧ ∃ i, ∃ z ∈ S i, y = Function.update x i z ∧ u i x < u i y

/-- Definitional equality for `BetterResponseStepOn`. -/
theorem betterResponseStepOn_def [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (x y : ∀ j, X j) :
    BetterResponseStepOn S u x y =
      (x ∈ Set.pi Set.univ S ∧ ∃ i, ∃ z ∈ S i, y = Function.update x i z ∧ u i x < u i y) := rfl

/-- Logical characterization of `BetterResponseStepOn`. -/
@[simp, grind =]
theorem betterResponseStepOn_iff [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {x y : ∀ j, X j} :
    BetterResponseStepOn S u x y ↔
      x ∈ Set.pi Set.univ S ∧ ∃ i, ∃ z ∈ S i, y = Function.update x i z ∧ u i x < u i y := Iff.rfl

/-- Source profile feasibility for `BetterResponseStepOn`. -/
theorem BetterResponseStepOn.left_mem [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {x y : ∀ j, X j}
    (h : BetterResponseStepOn S u x y) : x ∈ Set.pi Set.univ S := h.1

/-- Target profile feasibility for `BetterResponseStepOn`. -/
theorem BetterResponseStepOn.right_mem [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {x y : ∀ j, X j}
    (h : BetterResponseStepOn S u x y) : y ∈ Set.pi Set.univ S := by
  rcases h with ⟨hx, i, z, hz, rfl, -⟩
  exact update_mem_univ_pi hx hz

/-- When payoffs are linearly ordered, a feasible profile $x \in \prod_i S_i$ is a constrained Nash
equilibrium if and only if it admits no outgoing strict better-response step. -/
theorem isNashEquilibriumOn_iff_not_exists_betterResponseStepOn
    [LinearOrder β] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {x : ∀ j, X j}
    (hx : x ∈ Set.pi Set.univ S) :
    IsNashEquilibriumOn S u x ↔ ¬ ∃ y, BetterResponseStepOn S u x y := by
  rw [isNashEquilibriumOn_iff]
  constructor
  · rintro ⟨-, hle⟩ ⟨_, _, i, z, hz, rfl, hlt⟩
    exact not_lt_of_ge (hle i z hz) hlt
  · intro hno
    refine ⟨fun i ↦ hx i trivial, fun i z hz ↦ le_of_not_gt fun hlt ↦ hno ?_⟩
    exact ⟨Function.update x i z, hx, i, z, hz, rfl, hlt⟩

/-- Finite improvement path $(x^{(0)}, \dots, x^{(m)})$ of length $m$ in $\prod_i S_i$: every
vertex belongs to $\prod_i S_i$ and each consecutive transition is a strict better-response step. -/
def IsImprovementPathOn [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) {m : ℕ} (path : Fin (m + 1) → ∀ j, X j) : Prop :=
  (∀ k : Fin (m + 1), path k ∈ Set.pi Set.univ S) ∧
    ∀ k : Fin m, BetterResponseStepOn S u (path k.castSucc) (path k.succ)

/-- Definitional equality for `IsImprovementPathOn`. -/
theorem isImprovementPathOn_def [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) {m : ℕ} (path : Fin (m + 1) → ∀ j, X j) :
    IsImprovementPathOn S u path =
      ((∀ k : Fin (m + 1), path k ∈ Set.pi Set.univ S) ∧
        ∀ k : Fin m, BetterResponseStepOn S u (path k.castSucc) (path k.succ)) := rfl

/-- Logical characterization of `IsImprovementPathOn`. -/
@[simp, grind =]
theorem isImprovementPathOn_iff [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {m : ℕ} {path : Fin (m + 1) → ∀ j, X j} :
    IsImprovementPathOn S u path ↔
      (∀ k : Fin (m + 1), path k ∈ Set.pi Set.univ S) ∧
        ∀ k : Fin m, BetterResponseStepOn S u (path k.castSucc) (path k.succ) := Iff.rfl

/-- An ordinal potential increases strictly across every unilateral strict better-response step. -/
theorem IsOrdinalPotentialOn.lt_of_betterResponseStepOn
    [Preorder β] [Preorder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hpot : IsOrdinalPotentialOn S u Φ) {x y : ∀ j, X j}
    (hstep : BetterResponseStepOn S u x y) : Φ x < Φ y := by
  rcases hstep with ⟨hx, i, z, hz, rfl, hlt⟩
  exact (hpot x hx i z hz).mp hlt

/-- An ordinal potential increases strictly across transitive `BetterResponseStepOn` paths. -/
theorem IsOrdinalPotentialOn.lt_of_transGen_betterResponseStepOn
    [Preorder β] [Preorder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hpot : IsOrdinalPotentialOn S u Φ) {x y : ∀ j, X j}
    (htrans : Relation.TransGen (BetterResponseStepOn S u) x y) : Φ x < Φ y := by
  induction htrans with
  | single h => exact hpot.lt_of_betterResponseStepOn h
  | tail _ h ih => exact ih.trans (hpot.lt_of_betterResponseStepOn h)

/-- Irreflexivity of the transitive closure of `BetterResponseStepOn` in any ordinal potential game:
no nontrivial better-response cycle exists. -/
theorem IsOrdinalPotentialOn.not_transGen_betterResponseStepOn_self
    [Preorder β] [Preorder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hpot : IsOrdinalPotentialOn S u Φ) (x : ∀ j, X j) :
    ¬ Relation.TransGen (BetterResponseStepOn S u) x x :=
  fun hcyc ↦ lt_irrefl (Φ x) (hpot.lt_of_transGen_betterResponseStepOn hcyc)

/-- Along any finite sequence of strict better-response steps, an ordinal potential is strictly
increasing in the step index. -/
theorem IsOrdinalPotentialOn.lt_of_betterResponseStepOn_path
    [Preorder β] [Preorder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hpot : IsOrdinalPotentialOn S u Φ) {m : ℕ}
    {path : Fin (m + 1) → ∀ j, X j}
    (hstep : ∀ k : Fin m, BetterResponseStepOn S u (path k.castSucc) (path k.succ))
    {p q : Fin (m + 1)} (hpq : p < q) :
    Φ (path p) < Φ (path q) := by
  have haux : ∀ d (hq : (p : ℕ) + d + 1 < m + 1),
      Φ (path p) < Φ (path ⟨(p : ℕ) + d + 1, hq⟩) := by
    intro d
    induction d with
    | zero =>
      intro hq
      exact hpot.lt_of_betterResponseStepOn (hstep ⟨p, Nat.lt_of_succ_lt_succ hq⟩)
    | succ d ih =>
      intro hq
      exact (ih (by omega)).trans
        (hpot.lt_of_betterResponseStepOn (hstep ⟨(p : ℕ) + d + 1, Nat.lt_of_succ_lt_succ hq⟩))
  have hlt_nat : (p : ℕ) < (q : ℕ) := hpq
  have heq_q : q = ⟨(p : ℕ) + ((q : ℕ) - (p : ℕ) - 1) + 1, by omega⟩ := by
    ext; dsimp only; omega
  rw [heq_q]
  exact haux ((q : ℕ) - (p : ℕ) - 1) (by omega)

/-- No positive-length sequence of strict better-response steps in an ordinal potential game can
return to its starting profile. -/
theorem IsOrdinalPotentialOn.ne_of_betterResponseStepOn_path
    [Preorder β] [Preorder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hpot : IsOrdinalPotentialOn S u Φ) {m : ℕ} (hm : 0 < m)
    {path : Fin (m + 1) → ∀ j, X j}
    (hstep : ∀ k : Fin m, BetterResponseStepOn S u (path k.castSucc) (path k.succ)) :
    path 0 ≠ path (Fin.last m) := by
  intro heq
  have hlt := hpot.lt_of_betterResponseStepOn_path hstep (p := 0) (q := Fin.last m) hm
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- On a finite constrained profile space $\prod_i S_i$, every improvement path of an ordinal
potential game has strictly fewer steps than $|\prod_i S_i|$. -/
theorem IsOrdinalPotentialOn.improvementPath_length_lt
    [Preorder β] [Preorder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hpot : IsOrdinalPotentialOn S u Φ)
    (hfin : (Set.pi Set.univ S).Finite) {m : ℕ} {path : Fin (m + 1) → ∀ j, X j}
    (hpath : IsImprovementPathOn S u path) :
    m < hfin.toFinset.card := by
  classical
  have hinj : Function.Injective path := by
    intro p q hpq
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact (lt_irrefl _ (hpq ▸ hpot.lt_of_betterResponseStepOn_path hpath.2 hlt)).elim
    · rfl
    · exact (lt_irrefl _ (hpq ▸ hpot.lt_of_betterResponseStepOn_path hpath.2 hgt)).elim
  have hsub : Finset.univ.image path ⊆ hfin.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, -, rfl⟩
    exact hfin.mem_toFinset.mpr (hpath.1 k)
  have hcard : m + 1 ≤ hfin.toFinset.card := by
    calc
      m + 1 = (Finset.univ : Finset (Fin (m + 1))).card := (Finset.card_fin (m + 1)).symm
      _ = (Finset.univ.image path).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ hfin.toFinset.card := Finset.card_le_card hsub
  omega

/-- On a finite constrained profile space $\prod_i S_i$, every improvement path of an ordinal
potential game has length $m \le |\prod_i S_i| - 1$ (with $1 \le |\prod_i S_i|$ witnessed by
`path 0`). -/
theorem IsOrdinalPotentialOn.improvementPath_length_le_pred
    [Preorder β] [Preorder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hpot : IsOrdinalPotentialOn S u Φ)
    (hfin : (Set.pi Set.univ S).Finite) {m : ℕ} {path : Fin (m + 1) → ∀ j, X j}
    (hpath : IsImprovementPathOn S u path) :
    m ≤ hfin.toFinset.card - 1 := by
  have hlt := hpot.improvementPath_length_lt hfin hpath
  omega

/-- Every finite nonempty ordinal potential game with linearly ordered payoff and potential
codomains possesses a pure-strategy Nash equilibrium on $\prod_i S_i$. -/
theorem exists_isNashEquilibriumOn_of_isOrdinalPotentialOn_finite
    [LinearOrder β] [LinearOrder γ] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {Φ : (∀ j, X j) → γ} (hfin : (Set.pi Set.univ S).Finite)
    (hne : (Set.pi Set.univ S).Nonempty) (hpot : IsOrdinalPotentialOn S u Φ) :
    ∃ x, IsNashEquilibriumOn S u x := by
  obtain ⟨x, hx_mem, hx_max⟩ :=
    Finset.exists_max_image hfin.toFinset Φ (hfin.toFinset_nonempty.mpr hne)
  exact ⟨x, hpot.isNashEquilibriumOn_of_isMaxOn (hfin.mem_toFinset.mp hx_mem)
    (isMaxOn_iff.mpr fun y hy ↦ hx_max y (hfin.mem_toFinset.mpr hy))⟩

end ImprovementDynamics

section MondererShapleyFourCycle

variable {ι : Type*} {X : ι → Type*} {β : Type*} [DecidableEq ι] [AddCommGroup β]

/-- Necessity of Monderer and Shapley's four-cycle path-independence identity for any exact
potential on $\prod_i S_i$. -/
theorem IsExactPotentialOn.fourCycle {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {Φ : (∀ j, X j) → β} (hΦ : IsExactPotentialOn S u Φ)
    {x : ∀ j, X j} (hx : x ∈ Set.pi Set.univ S) {i j : ι} (hij : i ≠ j)
    {yi : X i} (hyi : yi ∈ S i) {yj : X j} (hyj : yj ∈ S j) :
    (u i (Function.update x i yi) - u i x) +
        (u j (Function.update (Function.update x i yi) j yj) - u j (Function.update x i yi)) =
      (u j (Function.update x j yj) - u j x) +
        (u i (Function.update (Function.update x i yi) j yj) - u i (Function.update x j yj)) := by
  have h1 := hΦ x hx i yi hyi
  have h2 := hΦ (Function.update x i yi) (update_mem_univ_pi hx hyi) j yj hyj
  have h3 := hΦ x hx j yj hyj
  have h4 := hΦ (Function.update x j yj) (update_mem_univ_pi hx hyj) i yi hyi
  rw [← Function.update_comm hij yi yj x] at h4
  rw [h1, h2, h3, h4]
  abel

/-- Monderer–Shapley four-cycle characterization: over a finite player set $\iota$ with nonempty
feasible strategy sets $S_i$ and additive abelian group payoffs $\beta$, the game $u$ admits an
exact potential on $\prod_i S_i$ if and only if unilateral payoff increments commute around every
two-player four-cycle in $\prod_i S_i$. -/
theorem exists_isExactPotentialOn_iff_fourCycle [Finite ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} (hS : ∀ i, (S i).Nonempty) :
    (∃ Φ : (∀ j, X j) → β, IsExactPotentialOn S u Φ) ↔
      ∀ x ∈ Set.pi Set.univ S, ∀ i j : ι, i ≠ j → ∀ yi ∈ S i, ∀ yj ∈ S j,
        (u i (Function.update x i yi) - u i x) +
            (u j (Function.update (Function.update x i yi) j yj) -
              u j (Function.update x i yi)) =
          (u j (Function.update x j yj) - u j x) +
            (u i (Function.update (Function.update x i yi) j yj) -
              u i (Function.update x j yj)) := by
  constructor
  · rintro ⟨Φ, hΦ⟩ x hx i j hij yi hyi yj hyj
    exact hΦ.fourCycle hx hij hyi hyj
  · intro h4
    let _ : Fintype ι := Fintype.ofFinite ι
    let n := Fintype.card ι
    let e : ι ≃ Fin n := Fintype.equivFin ι
    let a : ∀ k, X k := fun k ↦ (hS k).choose
    have ha : a ∈ Set.pi Set.univ S := fun k _ ↦ (hS k).choose_spec
    let Φ : (∀ k, X k) → β := fun z ↦
      ∑ m : Fin n,
        (u (e.symm m) (hybridProfile e a z ((m : ℕ) + 1)) -
          u (e.symm m) (hybridProfile e a z m))
    refine ⟨Φ, fun x hx i yi hyi ↦ ?_⟩
    let x' := Function.update x i yi
    let h := hybridProfile e a x
    let h' := hybridProfile e a x'
    let p : Fin n := e i
    let Δ : ℕ → β := fun k ↦ u i (h' k) - u i (h k)
    have hΔ_le : ∀ k ≤ (p : ℕ), Δ k = 0 := fun k hk ↦ by
      simp only [Δ, h', h, x', hybridProfile_update_eq_of_le e a x i yi hk, sub_self]
    have hterm : ∀ m : Fin n,
        (u (e.symm m) (h' ((m : ℕ) + 1)) - u (e.symm m) (h' m)) -
          (u (e.symm m) (h ((m : ℕ) + 1)) - u (e.symm m) (h m)) =
          Δ ((m : ℕ) + 1) - Δ m := by
      intro m
      rcases lt_trichotomy (m : ℕ) (p : ℕ) with hlt | heq | hgt
      · have hle1 : (m : ℕ) + 1 ≤ (p : ℕ) := hlt
        have hle0 : (m : ℕ) ≤ (p : ℕ) := Nat.le_of_lt hlt
        rw [hΔ_le ((m : ℕ) + 1) hle1, hΔ_le m hle0]
        simp only [h', h, x', hybridProfile_update_eq_of_le e a x i yi hle1,
          hybridProfile_update_eq_of_le e a x i yi hle0, sub_self]
      · have hm_eq_p : m = p := Fin.ext heq
        subst hm_eq_p
        have hei : e.symm p = i := e.symm_apply_apply i
        have hp_eq : h' p = h p := hybridProfile_update_eq_of_le e a x i yi le_rfl
        rw [hei, hΔ_le p le_rfl, sub_zero, hp_eq]
        dsimp only [Δ]
        abel
      · let jm := e.symm m
        have hij : i ≠ jm := fun hEq ↦ by
          have hp_eq : p = m := (congr_arg e hEq).trans (e.apply_symm_apply m)
          have : (p : ℕ) = (m : ℕ) := congr_arg Fin.val hp_eq
          omega
        have hw : h m ∈ Set.pi Set.univ S := hybridProfile_mem e ha hx m
        have h_wi : Function.update (h m) i yi = h' m :=
          (hybridProfile_update_eq_of_lt e a x i yi hgt).symm
        have h_wj : Function.update (h m) jm (x jm) = h ((m : ℕ) + 1) :=
          (hybridProfile_succ e a x m).symm
        have h_wij : Function.update (Function.update (h m) i yi) jm (x jm) = h' ((m : ℕ) + 1) := by
          rw [h_wi, ← Function.update_of_ne hij.symm yi x]
          exact (hybridProfile_succ e a x' m).symm
        have hcycle := h4 (h m) hw i jm hij yi hyi (x jm) (hx jm trivial)
        rw [h_wij, h_wi, h_wj] at hcycle
        dsimp only [Δ, jm] at hcycle ⊢
        calc
          (u (e.symm m) (h' ((m : ℕ) + 1)) - u (e.symm m) (h' m)) -
              (u (e.symm m) (h ((m : ℕ) + 1)) - u (e.symm m) (h m))
            = ((u i (h' m) - u i (h m)) +
                (u (e.symm m) (h' ((m : ℕ) + 1)) - u (e.symm m) (h' m))) -
              (u i (h' m) - u i (h m)) -
              (u (e.symm m) (h ((m : ℕ) + 1)) - u (e.symm m) (h m)) := by abel
          _ = ((u (e.symm m) (h ((m : ℕ) + 1)) - u (e.symm m) (h m)) +
                (u i (h' ((m : ℕ) + 1)) - u i (h ((m : ℕ) + 1)))) -
              (u i (h' m) - u i (h m)) -
              (u (e.symm m) (h ((m : ℕ) + 1)) - u (e.symm m) (h m)) := by rw [hcycle]
          _ = (u i (h' ((m : ℕ) + 1)) - u i (h ((m : ℕ) + 1))) -
              (u i (h' m) - u i (h m)) := by abel
    have hsum : Φ x' - Φ x = u i x' - u i x := by
      change (∑ m : Fin n, (u (e.symm m) (h' ((m : ℕ) + 1)) - u (e.symm m) (h' m))) -
        (∑ m : Fin n, (u (e.symm m) (h ((m : ℕ) + 1)) - u (e.symm m) (h m))) = u i x' - u i x
      simp only [← Finset.sum_sub_distrib, hterm]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ Δ (k + 1) - Δ k) n, Finset.sum_range_sub,
        hΔ_le 0 (Nat.zero_le _), sub_zero]
      simp only [Δ, h', h, n, hybridProfile_card]
    exact hsum.symm

/-- Unconstrained Monderer–Shapley four-cycle characterization of exact potential games over finite
player sets with nonempty strategy types. -/
theorem exists_isExactPotential_iff_fourCycle [Finite ι] [∀ i, Nonempty (X i)]
    {u : ι → (∀ j, X j) → β} :
    (∃ Φ : (∀ j, X j) → β, IsExactPotential u Φ) ↔
      ∀ (x : ∀ j, X j) (i j : ι), i ≠ j → ∀ (yi : X i) (yj : X j),
        (u i (Function.update x i yi) - u i x) +
            (u j (Function.update (Function.update x i yi) j yj) -
              u j (Function.update x i yi)) =
          (u j (Function.update x j yj) - u j x) +
            (u i (Function.update (Function.update x i yi) j yj) -
              u i (Function.update x j yj)) := by
  have hS : ∀ i, (Set.univ : Set (X i)).Nonempty := fun _ ↦ Set.univ_nonempty
  have hiff := exists_isExactPotentialOn_iff_fourCycle (S := fun _ ↦ Set.univ) (u := u) hS
  simpa only [isExactPotentialOn_univ_iff, Set.pi_univ, Set.mem_univ, forall_const] using hiff

end MondererShapleyFourCycle

section CournotModel

variable {ι : Type*} [Fintype ι]

/-- Linear-demand Cournot oligopoly payoff for firm $i$:
$u_i(x) = x_i(P_0 - b \sum_j x_j) - c_i(x_i)$. -/
noncomputable def cournotPayoff (P₀ b : ℝ) (c : ι → ℝ → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  x i * (P₀ - b * ∑ j, x j) - c i (x i)

/-- Definitional equality for `cournotPayoff`. -/
theorem cournotPayoff_def (P₀ b : ℝ) (c : ι → ℝ → ℝ) :
    cournotPayoff P₀ b c = fun i x ↦ x i * (P₀ - b * ∑ j, x j) - c i (x i) := rfl

/-- Pointwise evaluation of `cournotPayoff`. -/
@[simp, grind =]
theorem cournotPayoff_apply (P₀ b : ℝ) (c : ι → ℝ → ℝ) (i : ι) (x : ι → ℝ) :
    cournotPayoff P₀ b c i x = x i * (P₀ - b * ∑ j, x j) - c i (x i) := rfl

/-- Symmetric Monderer–Shapley exact potential for the linear-demand Cournot oligopoly:
$\Phi_{\mathrm{C}}(x) = P_0 \sum_j x_j - \frac{b}{2}((\sum_j x_j)^2 + \sum_j x_j^2) -
\sum_j c_j(x_j)$. -/
noncomputable def cournotPotential (P₀ b : ℝ) (c : ι → ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  P₀ * (∑ j, x j) - (b / 2) * ((∑ j, x j) ^ 2 + ∑ j, x j ^ 2) - ∑ j, c j (x j)

/-- Definitional equality for `cournotPotential`. -/
theorem cournotPotential_def (P₀ b : ℝ) (c : ι → ℝ → ℝ) : cournotPotential P₀ b c =
      fun x ↦ P₀ * (∑ j, x j) - (b / 2) * ((∑ j, x j) ^ 2 + ∑ j, x j ^ 2) - ∑ j, c j (x j) := rfl

/-- Pointwise evaluation of `cournotPotential`. -/
@[simp, grind =]
theorem cournotPotential_apply (P₀ b : ℝ) (c : ι → ℝ → ℝ) (x : ι → ℝ) : cournotPotential P₀ b c x =
      P₀ * (∑ j, x j) - (b / 2) * ((∑ j, x j) ^ 2 + ∑ j, x j ^ 2) - ∑ j, c j (x j) := rfl

private lemma sum_comp_update_eq_add_erase {α M : Type*} [DecidableEq ι]
    [AddCommMonoid M] (g : ι → α → M) (x : ι → α) (i : ι) (y : α) :
    ∑ j, g j (Function.update x i y j) =
      g i y + ∑ j ∈ Finset.univ.erase i, g j (x j) := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ g j (Function.update x i y j))
    (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- `cournotPotential P₀ b c` is an ambient exact potential for `cournotPayoff P₀ b c` on
$\iota \to \mathbb{R}$ for arbitrary cost functions $c_i : \mathbb{R} \to \mathbb{R}$. -/
theorem isExactPotential_cournotPotential [DecidableEq ι] (P₀ b : ℝ) (c : ι → ℝ → ℝ) :
    IsExactPotential (cournotPayoff P₀ b c) (cournotPotential P₀ b c) := by
  intro x i y
  have hsum_x : ∑ j, x j = x i + ∑ j ∈ Finset.univ.erase i, x j :=
    (Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)).symm
  have hsq_x : ∑ j, x j ^ 2 = x i ^ 2 + ∑ j ∈ Finset.univ.erase i, x j ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ x j ^ 2) (Finset.mem_univ i)).symm
  have hc_x : ∑ j, c j (x j) = c i (x i) + ∑ j ∈ Finset.univ.erase i, c j (x j) :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ c j (x j)) (Finset.mem_univ i)).symm
  simp only [cournotPayoff_apply, cournotPotential_apply, Function.update_self,
    sum_comp_update_eq_add_erase (fun _ q ↦ q) x i y,
    sum_comp_update_eq_add_erase (fun _ q ↦ q ^ 2) x i y,
    sum_comp_update_eq_add_erase c x i y, hsum_x, hsq_x, hc_x]
  ring

/-- `cournotPotential P₀ b c` is a constrained exact potential for `cournotPayoff P₀ b c` on any
feasible strategy family $S$. -/
theorem isExactPotentialOn_cournotPotential [DecidableEq ι] (P₀ b : ℝ) (c : ι → ℝ → ℝ)
    (S : ι → Set ℝ) :
    IsExactPotentialOn S (cournotPayoff P₀ b c) (cournotPotential P₀ b c) :=
  (isExactPotential_cournotPotential P₀ b c).isExactPotentialOn S

/-- Pure Cournot–Nash equilibrium existence: on compact capacity intervals $[0, M_i]$ ($0 \le M_i$),
if each firm's cost function $c_i$ is continuous on $[0, M_i]$, then the linear-demand Cournot
oligopoly possesses at least one pure-strategy Nash equilibrium. -/
theorem exists_cournot_isNashEquilibriumOn [DecidableEq ι] (P₀ b : ℝ)
    {c : ι → ℝ → ℝ} {M : ι → ℝ} (hM : ∀ i, 0 ≤ M i)
    (hc : ∀ i, ContinuousOn (c i) (Set.Icc 0 (M i))) :
    ∃ x, IsNashEquilibriumOn (fun i ↦ Set.Icc 0 (M i)) (cournotPayoff P₀ b c) x := by
  let S : ι → Set ℝ := fun i ↦ Set.Icc 0 (M i)
  have hne : ∀ i, (S i).Nonempty := fun i ↦ Set.nonempty_Icc.mpr (hM i)
  have hcomp : ∀ i, IsCompact (S i) := fun _ ↦ isCompact_Icc
  have hfin_sum (f : ι → (ι → ℝ) → ℝ) (hf : ∀ j, ContinuousOn (f j) (Set.pi Set.univ S)) :
      ContinuousOn (fun x : ι → ℝ ↦ ∑ j, f j x) (Set.pi Set.univ S) := by
    classical
    suffices ∀ t : Finset ι, ContinuousOn (fun x : ι → ℝ ↦ ∑ j ∈ t, f j x) (Set.pi Set.univ S) from
      this Finset.univ
    intro t; induction t using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using continuousOn_const
    | insert j t hjt ih => simp_rw [Finset.sum_insert hjt]; exact (hf j).add ih
  have hsum_cont : ContinuousOn (fun x : ι → ℝ ↦ ∑ j, x j) (Set.pi Set.univ S) :=
    hfin_sum (fun j x ↦ x j) fun j ↦ (continuous_apply j).continuousOn
  have hsq_cont : ContinuousOn (fun x : ι → ℝ ↦ ∑ j, x j ^ 2) (Set.pi Set.univ S) :=
    hfin_sum (fun j x ↦ x j ^ 2) fun j ↦ ((continuous_apply j).pow 2).continuousOn
  have hcost_cont : ContinuousOn (fun x : ι → ℝ ↦ ∑ j, c j (x j)) (Set.pi Set.univ S) :=
    hfin_sum (fun j x ↦ c j (x j)) fun j ↦
      (hc j).comp (continuous_apply j).continuousOn
        (fun x (hx : x ∈ Set.pi Set.univ S) ↦ hx j trivial)
  have hpot_cont : ContinuousOn (cournotPotential P₀ b c) (Set.pi Set.univ S) :=
    ((continuousOn_const.mul hsum_cont).sub
      (continuousOn_const.mul ((hsum_cont.pow 2).add hsq_cont))).sub hcost_cont
  have hpot : IsWeightedPotentialOn S (cournotPayoff P₀ b c) (fun _ ↦ 1)
      (cournotPotential P₀ b c) :=
    (isExactPotentialOn_cournotPotential P₀ b c S).isWeightedPotentialOn_one
  obtain ⟨x, hx, -⟩ := exists_isNashEquilibriumOn_of_isWeightedPotentialOn_compact hne hcomp
    (fun _ ↦ zero_le_one) hpot hpot_cont
  exact ⟨x, hx⟩

end CournotModel

section PotentialGameWitnesses

/-- Matching Pennies violates the Monderer–Shapley four-cycle identity at $(0, 0)$ with players
$0 \ne 1$ and deviations $y_0 = y_1 = 1$ (yielding $-4 \ne 4$). -/
theorem not_fourCycle_matchingPennies :
    ¬ ∀ (x : Fin 2 → Fin 2) (i j : Fin 2), i ≠ j → ∀ (yi yj : Fin 2),
      (matchingPenniesPayoff i (Function.update x i yi) - matchingPenniesPayoff i x) +
          (matchingPenniesPayoff j (Function.update (Function.update x i yi) j yj) -
            matchingPenniesPayoff j (Function.update x i yi)) =
        (matchingPenniesPayoff j (Function.update x j yj) - matchingPenniesPayoff j x) +
          (matchingPenniesPayoff i (Function.update (Function.update x i yi) j yj) -
            matchingPenniesPayoff i (Function.update x j yj)) := by
  intro h4
  have h := h4 (fun _ ↦ 0) 0 1 (by decide) 1 1
  simp only [matchingPenniesPayoff_zero, matchingPenniesPayoff_one, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    one_ne_zero, zero_ne_one, ↓reduceIte] at h
  norm_num at h

/-- Matching Pennies admits no constrained exact potential on `Set.univ`. -/
theorem not_exists_isExactPotentialOn_matchingPennies : ¬ ∃ Φ : (Fin 2 → Fin 2) → ℝ,
      IsExactPotentialOn (fun _ ↦ Set.univ) matchingPenniesPayoff Φ := by
  rintro ⟨Φ, hΦ⟩
  exact not_fourCycle_matchingPennies fun x i j hij yi yj ↦
    hΦ.fourCycle (fun _ _ ↦ trivial) hij trivial trivial

/-- Matching Pennies admits no ambient exact potential over $\mathbb{R}$. -/
theorem not_exists_isExactPotential_matchingPennies :
    ¬ ∃ Φ : (Fin 2 → Fin 2) → ℝ, IsExactPotential matchingPenniesPayoff Φ := by
  rintro ⟨Φ, hΦ⟩
  exact not_exists_isExactPotentialOn_matchingPennies
    ⟨Φ, hΦ.isExactPotentialOn (fun _ ↦ Set.univ)⟩

/-- Four-step strict better-response cycle $(0, 0) \to (0, 1) \to (1, 1) \to (1, 0) \to (0, 0)$ in
Matching Pennies. -/
theorem transGen_betterResponseStepOn_matchingPennies_zero :
    Relation.TransGen (BetterResponseStepOn (fun _ ↦ Set.univ) matchingPenniesPayoff)
      (fun _ ↦ 0) (fun _ ↦ 0) := by
  let x₀ : Fin 2 → Fin 2 := fun _ ↦ 0
  let x₁ : Fin 2 → Fin 2 := Function.update x₀ 1 1
  let x₂ : Fin 2 → Fin 2 := Function.update x₁ 0 1
  let x₃ : Fin 2 → Fin 2 := Function.update x₂ 1 0
  have hs01 : BetterResponseStepOn (fun _ ↦ Set.univ) matchingPenniesPayoff x₀ x₁ :=
    ⟨fun _ _ ↦ trivial, 1, 1, trivial, rfl, by simp [x₀, x₁]⟩
  have hs12 : BetterResponseStepOn (fun _ ↦ Set.univ) matchingPenniesPayoff x₁ x₂ :=
    ⟨fun _ _ ↦ trivial, 0, 1, trivial, rfl, by simp [x₀, x₁, x₂]⟩
  have hs23 : BetterResponseStepOn (fun _ ↦ Set.univ) matchingPenniesPayoff x₂ x₃ :=
    ⟨fun _ _ ↦ trivial, 1, 0, trivial, rfl, by simp [x₁, x₂, x₃]⟩
  have hx30 : Function.update x₃ 0 0 = x₀ := by ext i; fin_cases i <;> simp [x₀, x₃]
  have hs30 : BetterResponseStepOn (fun _ ↦ Set.univ) matchingPenniesPayoff x₃ x₀ :=
    ⟨fun _ _ ↦ trivial, 0, 0, trivial, hx30.symm, by simp [x₀, x₂, x₃]⟩
  exact (((Relation.TransGen.single hs01).tail hs12).tail hs23).tail hs30

/-- Matching Pennies admits no ordinal potential on `Set.univ` into any preorder $\gamma$. -/
theorem not_exists_isOrdinalPotentialOn_matchingPennies {γ : Type*} [Preorder γ] :
    ¬ ∃ Φ : (Fin 2 → Fin 2) → γ,
      IsOrdinalPotentialOn (fun _ ↦ Set.univ) matchingPenniesPayoff Φ := by
  rintro ⟨Φ, hΦ⟩
  exact hΦ.not_transGen_betterResponseStepOn_self (fun _ ↦ 0)
    transGen_betterResponseStepOn_matchingPennies_zero

/-- Matching Pennies admits no positively weighted potential on `Set.univ` over $\mathbb{R}$. -/
theorem not_exists_isWeightedPotentialOn_matchingPennies :
    ¬ ∃ (w : Fin 2 → ℝ) (Φ : (Fin 2 → Fin 2) → ℝ),
      (∀ i, 0 < w i) ∧ IsWeightedPotentialOn (fun _ ↦ Set.univ) matchingPenniesPayoff w Φ := by
  rintro ⟨w, Φ, hw, hΦ⟩
  exact not_exists_isOrdinalPotentialOn_matchingPennies ⟨Φ, hΦ.isOrdinalPotentialOn hw⟩

/-- Nontrivial positive witness for `IsExactPotentialOn` via a two-firm Cournot oligopoly. -/
theorem exists_nontrivial_isExactPotentialOn :
    ∃ (n : ℕ) (S : Fin n → Set ℝ) (u : Fin n → (Fin n → ℝ) → ℝ) (Φ : (Fin n → ℝ) → ℝ),
      Nontrivial (Fin n) ∧ IsExactPotentialOn S u Φ :=
  ⟨2, fun _ ↦ Set.Icc 0 1, cournotPayoff 4 1 (fun _ q ↦ q),
    cournotPotential 4 1 (fun _ q ↦ q), inferInstance,
    isExactPotentialOn_cournotPotential 4 1 (fun _ q ↦ q) (fun _ ↦ Set.Icc 0 1)⟩

/-- Nontrivial negative witness for `IsExactPotentialOn` on binary two-player spaces. -/
theorem exists_nontrivial_not_isExactPotentialOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (Φ : (Fin n → Fin m) → ℝ),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ ¬ IsExactPotentialOn S u Φ :=
  ⟨2, 2, fun _ ↦ Set.univ, matchingPenniesPayoff, fun _ ↦ 0, inferInstance, inferInstance,
    fun h ↦ not_exists_isExactPotentialOn_matchingPennies ⟨fun _ ↦ 0, h⟩⟩

/-- Strict separation witness between `IsWeightedPotentialOn` and `IsExactPotentialOn` on nontrivial
player and strategy spaces: asymmetric coordination $u_0(x) = x_0 x_1$, $u_1(x) = 2 x_0 x_1$ admits
the positively weighted potential $\Phi(x) = x_0 x_1$ with weights $(1, 2)$ yet admits no exact
potential. -/
theorem exists_nontrivial_isWeightedPotentialOn_not_exists_isExactPotentialOn :
    ∃ (n : ℕ) (S : Fin n → Set ℝ) (u : Fin n → (Fin n → ℝ) → ℝ) (w : Fin n → ℝ)
      (Φ : (Fin n → ℝ) → ℝ),
      Nontrivial (Fin n) ∧ (∀ i, 0 < w i) ∧ IsWeightedPotentialOn S u w Φ ∧
        ¬ ∃ Ψ, IsExactPotentialOn S u Ψ := by
  let u : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ (if i = 0 then 1 else 2) * (x 0 * x 1)
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let Φ : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
  refine ⟨2, fun _ ↦ Set.univ, u, w, Φ, inferInstance, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [w]
  · intro x _ i y _
    fin_cases i
    · simp only [Fin.zero_eta, u, w, Φ, ↓reduceIte, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring
    · simp only [Fin.mk_one, u, w, Φ, one_ne_zero, ↓reduceIte, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; ring
  · rintro ⟨Ψ, hΨ⟩
    have h4 := hΨ.fourCycle (x := fun _ ↦ 0) (fun _ _ ↦ trivial) (i := 0) (j := 1) (by decide)
      (yi := 1) trivial (yj := 1) trivial
    simp only [u, ↓reduceIte, one_ne_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h4
    norm_num at h4

/-- Nontrivial negative witness for `IsWeightedPotentialOn` with positive weights on binary
two-player spaces. -/
theorem exists_nontrivial_not_isWeightedPotentialOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (w : Fin n → ℝ) (Φ : (Fin n → Fin m) → ℝ),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ (∀ i, 0 < w i) ∧
        ¬ IsWeightedPotentialOn S u w Φ :=
  ⟨2, 2, fun _ ↦ Set.univ, matchingPenniesPayoff, fun _ ↦ 1, fun _ ↦ 0, inferInstance,
    inferInstance, fun _ ↦ one_pos,
    fun h ↦ not_exists_isWeightedPotentialOn_matchingPennies
      ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ one_pos, h⟩⟩

/-- Nontrivial positive witness for `IsOrdinalPotentialOn` on two-player real spaces. -/
theorem exists_nontrivial_isOrdinalPotentialOn :
    ∃ (n : ℕ) (S : Fin n → Set ℝ) (u : Fin n → (Fin n → ℝ) → ℝ) (Φ : (Fin n → ℝ) → ℝ),
      Nontrivial (Fin n) ∧ IsOrdinalPotentialOn S u Φ :=
  ⟨2, fun _ ↦ Set.Icc 0 1, cournotPayoff 4 1 (fun _ q ↦ q),
    cournotPotential 4 1 (fun _ q ↦ q), inferInstance,
    (isExactPotentialOn_cournotPotential 4 1 (fun _ q ↦ q)
      (fun _ ↦ Set.Icc 0 1)).isOrdinalPotentialOn⟩

/-- Nontrivial negative witness for `IsOrdinalPotentialOn` on binary two-player spaces. -/
theorem exists_nontrivial_not_isOrdinalPotentialOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (Φ : (Fin n → Fin m) → ℝ),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ ¬ IsOrdinalPotentialOn S u Φ :=
  ⟨2, 2, fun _ ↦ Set.univ, matchingPenniesPayoff, fun _ ↦ 0, inferInstance, inferInstance,
    fun h ↦ not_exists_isOrdinalPotentialOn_matchingPennies ⟨fun _ ↦ 0, h⟩⟩

/-- Nontrivial positive witness for `BetterResponseStepOn` on binary two-player spaces. -/
theorem exists_nontrivial_betterResponseStepOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (x y : Fin n → Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ BetterResponseStepOn S u x y :=
  ⟨2, 2, fun _ ↦ Set.univ, matchingPenniesPayoff, fun _ ↦ 0,
    Function.update (fun _ : Fin 2 ↦ (0 : Fin 2)) 1 1, inferInstance, inferInstance,
    fun _ _ ↦ trivial, 1, 1, trivial, rfl, by simp⟩

/-- Nontrivial negative witness for `BetterResponseStepOn`: at the mutual-defection equilibrium of
the Prisoner's Dilemma, no strict better-response step exists. -/
theorem exists_nontrivial_not_betterResponseStepOn :
    ∃ (n m : ℕ) (S : Fin n → Set (Fin m)) (u : Fin n → (Fin n → Fin m) → ℝ)
      (x y : Fin n → Fin m),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ x ∈ Set.pi Set.univ S ∧
        y ∈ Set.pi Set.univ S ∧ ¬ BetterResponseStepOn S u x y := by
  refine ⟨2, 2, fun _ ↦ Set.univ, prisonersDilemmaPayoff, fun _ ↦ 1, fun _ ↦ 0,
    inferInstance, inferInstance, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun hstep ↦ ?_⟩
  have hne : IsNashEquilibriumOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff (fun _ ↦ 1) :=
    isNashEquilibriumOn_univ_iff.mpr isNashEquilibrium_const_one_prisonersDilemma
  exact (isNashEquilibriumOn_iff_not_exists_betterResponseStepOn (fun _ _ ↦ trivial)).mp hne
    ⟨fun _ ↦ 0, hstep⟩

/-- Nontrivial positive witness for `IsImprovementPathOn` on binary two-player spaces. -/
theorem exists_nontrivial_isImprovementPathOn :
    ∃ (n k : ℕ) (S : Fin n → Set (Fin k)) (u : Fin n → (Fin n → Fin k) → ℝ)
      (path : Fin 2 → Fin n → Fin k),
      Nontrivial (Fin n) ∧ Nontrivial (Fin k) ∧ IsImprovementPathOn S u path := by
  let x₀ : Fin 2 → Fin 2 := fun _ ↦ 0
  let x₁ : Fin 2 → Fin 2 := Function.update x₀ 1 1
  refine ⟨2, 2, fun _ ↦ Set.univ, matchingPenniesPayoff, ![x₀, x₁], inferInstance, inferInstance,
    fun _ _ _ ↦ trivial, fun j ↦ ?_⟩
  fin_cases j
  exact ⟨fun _ _ ↦ trivial, 1, 1, trivial, rfl, by simp [x₀, x₁]⟩

/-- Nontrivial negative witness for `IsImprovementPathOn` on binary two-player spaces. -/
theorem exists_nontrivial_not_isImprovementPathOn :
    ∃ (n k : ℕ) (S : Fin n → Set (Fin k)) (u : Fin n → (Fin n → Fin k) → ℝ)
      (path : Fin 2 → Fin n → Fin k),
      Nontrivial (Fin n) ∧ Nontrivial (Fin k) ∧ (∀ j, path j ∈ Set.pi Set.univ S) ∧
        ¬ IsImprovementPathOn S u path := by
  refine ⟨2, 2, fun _ ↦ Set.univ, prisonersDilemmaPayoff, fun _ _ ↦ 1, inferInstance,
    inferInstance, fun _ _ _ ↦ trivial, fun hpath ↦ ?_⟩
  have hne : IsNashEquilibriumOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff (fun _ ↦ 1) :=
    isNashEquilibriumOn_univ_iff.mpr isNashEquilibrium_const_one_prisonersDilemma
  exact (isNashEquilibriumOn_iff_not_exists_betterResponseStepOn (fun _ _ ↦ trivial)).mp hne
    ⟨fun _ ↦ 1, hpath.2 0⟩

end PotentialGameWitnesses

end GameTheory

end
