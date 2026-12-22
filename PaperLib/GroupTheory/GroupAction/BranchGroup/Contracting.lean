/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GroupAction.BranchGroup.Stabilizers
public import PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar

/-!
# Contracting and Non-Contracting Self-Similar Tree Automorphism Groups

This module develops contracting self-similar subgroups of rooted tree automorphism groups
`TreeAut X`, the self-replicating infinite-order non-contracting criterion, and canonical positive
and negative benchmark witnesses on the binary tree `TreeAut (Fin 2)`, building on
`PaperLib.GroupTheory.GroupAction.BranchGroup.Stabilizers` and
`PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Contracting self-similar subgroups (`PaperLib.TreeAut.IsContracting`)**:
   Characterization via finite subsets and `Finset`s of `G` and positive depth thresholds, together
   with automatic contraction for finite self-similar subgroups
   (`PaperLib.TreeAut.isContracting_of_finite`, `PaperLib.TreeAut.isContracting_bot`).
2. **Self-replicating non-contracting criterion**:
   If $g \in G$ has infinite order and fixes a nonempty word $u \neq []$ with $g|_u = g$, then $G$
   is not contracting (`PaperLib.TreeAut.not_isContracting_of_restrict_eq_self`,
   `PaperLib.TreeAut.not_isContracting_of_mem_vertexStabilizer`,
   `PaperLib.TreeAut.not_isContracting_of_restrictLetter_eq_self`).
3. **Binary odometer contraction and non-contracting Mealy witness**:
   The infinite cyclic binary odometer subgroup `Subgroup.zpowers Fin2.odometer` is contracting with
   nucleus $\{\tau^{-1}, 1, \tau\}$ (`PaperLib.TreeAut.Fin2.isContracting_zpowers_odometer`,
   demonstrating sharpness of $u \neq []$), whereas `⊤ : Subgroup (TreeAut (Fin 2))` and the
   $3$-state Mealy automaton group of `PaperLib.TreeAut.Fin2.nonContractingAutomaton` are not
   contracting (`PaperLib.TreeAut.Fin2.not_isContracting_top`).

## Main definitions

- `PaperLib.TreeAut.IsContracting`: predicate asserting that a subgroup of `TreeAut X` is
  self-similar and admits a finite attracting subset of sections.
- `PaperLib.TreeAut.Fin2.nonContractingAutomaton`, `PaperLib.TreeAut.Fin2.nonContractingElem`:
  $3$-state invertible binary Mealy automaton and its self-replicating infinite-order state `0`.

## Main results

- `PaperLib.TreeAut.IsContracting.isSelfSimilar`, `PaperLib.TreeAut.isContracting_iff_finset`,
  `PaperLib.TreeAut.isContracting_iff_exists_pos`, `PaperLib.TreeAut.isContracting_of_finite`,
  `PaperLib.TreeAut.isContracting_bot`
- `PaperLib.TreeAut.not_isContracting_of_restrict_eq_self`,
  `PaperLib.TreeAut.not_isContracting_of_mem_vertexStabilizer`,
  `PaperLib.TreeAut.not_isContracting_of_restrictLetter_eq_self`
- `PaperLib.TreeAut.Fin2.isContracting_zpowers_odometer`,
  `PaperLib.TreeAut.Fin2.exists_isContracting_and_restrict_nil_not_isOfFinOrder`,
  `PaperLib.TreeAut.Fin2.not_isOfFinOrder_nonContractingElem`,
  `PaperLib.TreeAut.Fin2.not_isContracting_automatonGroup_nonContractingAutomaton`,
  `PaperLib.TreeAut.Fin2.not_isContracting_top`

## References

- V. Nekrashevych, *Self-Similar Groups*, Mathematical Surveys and Monographs **117**, American
  Mathematical Society, Providence, RI, 2005, `doi:10.1090/surv/117`.
* Sagar Saha, K. V. Krishna, *A Branch Group in a Class of Non-Contracting Weakly Regular Branch
  Groups*, arXiv:2311.06393 (2023) (source licensed under CC BY 4.0).

## Tags

rooted tree automorphism, self-similar group, contracting group, Mealy automaton, binary odometer
-/

public section

open TreeAut

namespace PaperLib.TreeAut

/-! ### 1. Contracting Self-Similar Subgroups -/

section Contracting

variable {X : Type*}

/-- A subgroup $G \le \mathrm{Aut}(X^*)$ is contracting if $G$ is self-similar and there exists a
finite subset $S \subseteq G$ such that for every $g \in G$ there is a depth threshold
$k \in \mathbb{N}$ with $g|_u \in S$ whenever $|u| \ge k$. -/
@[expose] def IsContracting (G : Subgroup (TreeAut X)) : Prop :=
  IsSelfSimilar G ∧
    ∃ S : Set (TreeAut X), S.Finite ∧ S ⊆ G ∧
      ∀ g ∈ G, ∃ k : ℕ, ∀ u : List X, k ≤ u.length → g.restrict u ∈ S

/-- Definitional unfolding of `PaperLib.TreeAut.IsContracting G`. -/
theorem isContracting_def (G : Subgroup (TreeAut X)) :
    IsContracting G =
      (IsSelfSimilar G ∧
        ∃ S : Set (TreeAut X), S.Finite ∧ S ⊆ G ∧
          ∀ g ∈ G, ∃ k : ℕ, ∀ u : List X, k ≤ u.length → g.restrict u ∈ S) := rfl

/-- Characterization of `PaperLib.TreeAut.IsContracting G` via a finite attracting subset
$S \subseteq G$. -/
@[grind =]
theorem isContracting_iff {G : Subgroup (TreeAut X)} :
    IsContracting G ↔
      IsSelfSimilar G ∧
        ∃ S : Set (TreeAut X), S.Finite ∧ S ⊆ G ∧
          ∀ g ∈ G, ∃ k : ℕ, ∀ u : List X, k ≤ u.length → g.restrict u ∈ S := Iff.rfl

/-- Every contracting subgroup of `TreeAut X` is self-similar. -/
theorem IsContracting.isSelfSimilar {G : Subgroup (TreeAut X)} (h : IsContracting G) :
    IsSelfSimilar G := h.1

/-- `Finset` formulation of `PaperLib.TreeAut.IsContracting`. -/
theorem isContracting_iff_finset {G : Subgroup (TreeAut X)} :
    IsContracting G ↔
      IsSelfSimilar G ∧
        ∃ S : Finset (TreeAut X), (S : Set (TreeAut X)) ⊆ G ∧
          ∀ g ∈ G, ∃ k : ℕ, ∀ u : List X, k ≤ u.length → g.restrict u ∈ S := by
  rw [isContracting_iff]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨S, hS_fin, hSG, hsec⟩
    refine ⟨hS_fin.toFinset, by simpa using hSG, fun g hg ↦ ?_⟩
    obtain ⟨k, hk⟩ := hsec g hg
    exact ⟨k, fun u hu ↦ hS_fin.mem_toFinset.mpr (hk u hu)⟩
  · rintro ⟨S, hSG, hsec⟩
    refine ⟨(S : Set (TreeAut X)), S.finite_toSet, hSG, fun g hg ↦ ?_⟩
    obtain ⟨k, hk⟩ := hsec g hg
    exact ⟨k, fun u hu ↦ Finset.mem_coe.mpr (hk u hu)⟩

/-- Positive-threshold formulation of `PaperLib.TreeAut.IsContracting` requiring $k > 0$ for every
$g \in G$. -/
theorem isContracting_iff_exists_pos {G : Subgroup (TreeAut X)} :
    IsContracting G ↔
      IsSelfSimilar G ∧
        ∃ S : Set (TreeAut X), S.Finite ∧ S ⊆ G ∧
          ∀ g ∈ G, ∃ k > 0, ∀ u : List X, k ≤ u.length → g.restrict u ∈ S := by
  rw [isContracting_iff]
  refine and_congr_right' (exists_congr fun S ↦ and_congr_right' (and_congr_right' ?_))
  refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h g hg
    exact ⟨k + 1, Nat.succ_pos k, fun u hu ↦ hk u (Nat.le_of_succ_le hu)⟩
  · obtain ⟨k, _, hk⟩ := h g hg
    exact ⟨k, hk⟩

/-- Every finite self-similar subgroup $G \le \mathrm{Aut}(X^*)$ is contracting, witnessed by taking
$S = G$ and $k = 0$. -/
theorem isContracting_of_finite {G : Subgroup (TreeAut X)} [Finite G]
    (hss : IsSelfSimilar G) : IsContracting G :=
  ⟨hss, (G : Set (TreeAut X)), Set.toFinite (G : Set (TreeAut X)), Set.Subset.rfl,
    fun g hg ↦ ⟨0, fun u _ ↦ hss g hg u⟩⟩

/-- The trivial subgroup $\bot \le \mathrm{Aut}(X^*)$ is contracting. -/
theorem isContracting_bot : IsContracting (⊥ : Subgroup (TreeAut X)) :=
  isContracting_of_finite isSelfSimilar_bot

/-! ### 2. Self-Replicating Non-Contracting Criterion -/

private def iterWord (u : List X) : ℕ → List X
  | 0 => []
  | n + 1 => u ++ iterWord u n

private theorem length_iterWord (u : List X) (n : ℕ) :
    (iterWord u n).length = n * u.length := by
  induction n with
  | zero => simp [iterWord]
  | succ n ih => rw [iterWord, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem pow_fix_and_restrict {g : TreeAut X} {u : List X} (hfix : g u = u)
    (hsec : g.restrict u = g) (m : ℕ) :
    (g ^ m) u = u ∧ (g ^ m).restrict u = g ^ m := by
  induction m with
  | zero => exact ⟨one_apply u, one_restrict u⟩
  | succ m ih =>
    rw [pow_succ]
    refine ⟨by rw [mul_apply, hfix, ih.1], ?_⟩
    rw [restrict_mul, hfix, ih.2, hsec]

private theorem restrict_iterWord_eq {g : TreeAut X} {u : List X} (hsec : g.restrict u = g)
    (n : ℕ) : g.restrict (iterWord u n) = g := by
  induction n with
  | zero => simp [iterWord]
  | succ n ih => rw [iterWord, restrict_append, hsec, ih]

/-- **Self-replicating non-contracting criterion** (Nekrashevych; Davis–Elder–Reeves): if $g \in G$
has infinite order and satisfies $g(u) = u$ and $g|_u = g$ for a nonempty word $u \in X^*$, then
$G$ is not contracting. -/
theorem not_isContracting_of_restrict_eq_self {G : Subgroup (TreeAut X)} {g : TreeAut X}
    (hg : g ∈ G) {u : List X} (hu : u ≠ []) (hfix : g u = u) (hsec : g.restrict u = g)
    (hinf : ¬ IsOfFinOrder g) : ¬ IsContracting G := by
  rintro ⟨_, S, hS_fin, _, hS_sec⟩
  have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu
  have hpow_mem : ∀ m : ℕ, g ^ m ∈ S := fun m ↦ by
    obtain ⟨k, hk⟩ := hS_sec (g ^ m) (G.pow_mem hg m)
    have hpow := pow_fix_and_restrict hfix hsec m
    have hlen : k ≤ (iterWord u k).length := by
      rw [length_iterWord]
      exact Nat.le_mul_of_pos_right k hu_pos
    have hmem := hk (iterWord u k) hlen
    rwa [restrict_iterWord_eq hpow.2 k] at hmem
  let F := hS_fin.toFinset
  let f : Fin (F.card + 1) → F := fun m ↦ ⟨g ^ m.val, hS_fin.mem_toFinset.mpr (hpow_mem m.val)⟩
  have hnot_inj : ¬ Function.Injective f := fun hinj ↦ by
    have hcard := Fintype.card_le_of_injective f hinj
    simp [F] at hcard
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, heq, hij⟩ := hnot_inj
  have heq_val : g ^ i.val = g ^ j.val := congrArg Subtype.val heq
  have hij_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
  apply hinf
  rw [isOfFinOrder_iff_pow_eq_one]
  rcases Nat.lt_or_gt_of_ne hij_val with hlt | hgt
  · refine ⟨j.val - i.val, by omega, ?_⟩
    apply mul_right_cancel (b := g ^ i.val)
    rw [one_mul, ← pow_add, Nat.sub_add_cancel hlt.le, heq_val]
  · refine ⟨i.val - j.val, by omega, ?_⟩
    apply mul_right_cancel (b := g ^ j.val)
    rw [one_mul, ← pow_add, Nat.sub_add_cancel hgt.le, heq_val]

/-- Vertex-stabilizer formulation of `not_isContracting_of_restrict_eq_self`: if
$g \in \mathrm{St}_G(u)$ for $u \neq []$ satisfies $g|_u = g$ and has infinite order, then $G$ is
not contracting. -/
theorem not_isContracting_of_mem_vertexStabilizer {G : Subgroup (TreeAut X)} {u : List X}
    (hu : u ≠ []) {g : TreeAut X} (hg : g ∈ vertexStabilizer G u) (hsec : g.restrict u = g)
    (hinf : ¬ IsOfFinOrder g) : ¬ IsContracting G :=
  not_isContracting_of_restrict_eq_self hg.1 hu hg.2 hsec hinf

/-- Single-letter specialization of `not_isContracting_of_restrict_eq_self`: if $g \in G$ fixes
$x \in X$ at level $1$, satisfies $g|_x = g$, and has infinite order, then $G$ is not
contracting. -/
theorem not_isContracting_of_restrictLetter_eq_self {G : Subgroup (TreeAut X)} {g : TreeAut X}
    (hg : g ∈ G) (x : X) (hfix : g.firstLevelPerm x = x) (hsec : g.restrictLetter x = g)
    (hinf : ¬ IsOfFinOrder g) : ¬ IsContracting G :=
  not_isContracting_of_restrict_eq_self hg (List.cons_ne_nil x [])
    (by rw [apply_singleton, hfix]) hsec hinf

end Contracting

/-! ### 3. Binary Odometer Contraction and Non-Contracting Mealy Witness -/

namespace Fin2

section BinaryWitnesses

open _root_.TreeAut.Fin2

private theorem restrictLetter_odometer_zpow (m : ℤ) (x : Fin 2) :
    ∃ m' : ℤ, (m'.natAbs ≤ 1 ∨ m'.natAbs < m.natAbs) ∧
      (odometer ^ m).restrictLetter x = odometer ^ m' := by
  set q := m / 2
  have hmod : m = 2 * q ∨ m = 2 * q + 1 := by omega
  rcases hmod with h_even | h_odd
  · refine ⟨q, by omega, ?_⟩
    rw [h_even]
    refine ((eq_restrict_iff (odometer ^ (2 * q)) [x]).mpr fun w ↦ ?_).symm
    rw [List.singleton_append, odometer_zpow_two_mul_cons, odometer_zpow_two_mul_cons q x [],
      apply_nil]
    rfl
  · fin_cases x
    · refine ⟨q, by omega, ?_⟩
      rw [h_odd, zpow_add, zpow_one]
      refine ((eq_restrict_iff (odometer ^ (2 * q) * odometer) [0]).mpr fun w ↦ ?_).symm
      rw [mul_apply, mul_apply, List.singleton_append, odometer_zero_cons,
        odometer_zero_cons [], odometer_zpow_two_mul_cons, odometer_zpow_two_mul_cons q 1 [],
        apply_nil]
      rfl
    · refine ⟨q + 1, by omega, ?_⟩
      rw [h_odd, zpow_add, zpow_one]
      refine ((eq_restrict_iff (odometer ^ (2 * q) * odometer) [1]).mpr fun w ↦ ?_).symm
      have hq1 : odometer ^ q * odometer = odometer ^ (q + 1) := by rw [zpow_add, zpow_one]
      rw [mul_apply, mul_apply, List.singleton_append, odometer_one_cons,
        odometer_one_cons [], apply_nil, odometer_zpow_two_mul_cons,
        odometer_zpow_two_mul_cons q 0 [], apply_nil, ← mul_apply, hq1]
      rfl

private theorem restrict_odometer_zpow_of_le_length (u : List (Fin 2)) (m : ℤ)
    (hu : m.natAbs - 1 ≤ u.length) :
    ∃ m' : ℤ, m'.natAbs ≤ 1 ∧ (odometer ^ m).restrict u = odometer ^ m' := by
  induction u generalizing m with
  | nil =>
    exact ⟨m, by rw [List.length_nil] at hu; omega, restrict_nil (odometer ^ m)⟩
  | cons x w ih =>
    obtain ⟨m₁, hm₁_bound, hm₁_eq⟩ := restrictLetter_odometer_zpow m x
    have hm₁_len : m₁.natAbs - 1 ≤ w.length := by
      rw [List.length_cons] at hu
      omega
    obtain ⟨m', hm'_le, hm'_eq⟩ := ih m₁ hm₁_len
    exact ⟨m', hm'_le, by rw [restrict_cons, hm₁_eq, hm'_eq]⟩

/-- On the binary tree, the infinite cyclic subgroup $\langle \tau \rangle$ generated by
`TreeAut.Fin2.odometer` is contracting with nucleus $\{\tau^{-1}, 1, \tau\}$. Since
$\tau([]) = []$, $\tau|_{[]} = \tau$, and $\tau$ has infinite order, this also witnesses sharpness
of $u \neq []$ in `PaperLib.TreeAut.not_isContracting_of_restrict_eq_self`. -/
theorem isContracting_zpowers_odometer : IsContracting (Subgroup.zpowers odometer) := by
  refine ⟨isSelfSimilar_zpowers_odometer,
    ({odometer⁻¹, 1, odometer} : Set (TreeAut (Fin 2))), by simp, ?_, ?_⟩
  · rintro g (rfl | rfl | rfl)
    · exact Subgroup.inv_mem _ (Subgroup.mem_zpowers odometer)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers odometer
  · intro g hg
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    refine ⟨m.natAbs - 1, fun u hu ↦ ?_⟩
    obtain ⟨m', hm'_le, hm'_eq⟩ := restrict_odometer_zpow_of_le_length u m hu
    rw [hm'_eq]
    have hm'_cases : m' = -1 ∨ m' = 0 ∨ m' = 1 := by omega
    rcases hm'_cases with rfl | rfl | rfl <;> simp

/-- Sharpness witness for `hu : u ≠ []` in
`PaperLib.TreeAut.not_isContracting_of_restrict_eq_self`: on `Fin 2`, `odometer` belongs to the
contracting group `Subgroup.zpowers odometer`, fixes `[]` with `odometer.restrict [] = odometer`,
and has infinite order. -/
theorem exists_isContracting_and_restrict_nil_not_isOfFinOrder :
    odometer ∈ Subgroup.zpowers odometer ∧ odometer [] = [] ∧
      odometer.restrict [] = odometer ∧ ¬ IsOfFinOrder odometer ∧
      IsContracting (Subgroup.zpowers odometer) :=
  ⟨Subgroup.mem_zpowers odometer, apply_nil odometer, restrict_nil odometer,
    not_isOfFinOrder_odometer, isContracting_zpowers_odometer⟩

/-- $3$-state invertible Mealy automaton on `Fin 2` whose state `0` fixes level $1$ and satisfies
$q_0|_0 = q_0$ and $q_0|_1 = \tau$ (`TreeAut.Fin2.odometer`), with states `1` and `2` realizing
$\tau$ and $1$. -/
@[expose] def nonContractingAutomaton : MealyAutomaton (Fin 3) (Fin 2) where
  output
    | 0 => 1
    | 1 => Equiv.swap 0 1
    | 2 => 1
  step
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 2
    | 1, 1 => 1
    | 2, _ => 2

/-- Self-replicating infinite-order tree automorphism $q_0 \in \mathrm{Aut}(\{0, 1\}^*)$ induced by
state `0` of `PaperLib.TreeAut.Fin2.nonContractingAutomaton`. -/
@[expose] def nonContractingElem : TreeAut (Fin 2) := nonContractingAutomaton.toTreeAut 0

/-- Definitional unfolding of `PaperLib.TreeAut.Fin2.nonContractingElem`. -/
theorem nonContractingElem_def : nonContractingElem = nonContractingAutomaton.toTreeAut 0 := rfl

/-- `PaperLib.TreeAut.Fin2.nonContractingElem` acts trivially on level $1$. -/
@[simp, grind =]
theorem firstLevelPerm_nonContractingElem : nonContractingElem.firstLevelPerm = 1 :=
  nonContractingAutomaton.firstLevelPerm_toTreeAut 0

/-- The section of `PaperLib.TreeAut.Fin2.nonContractingElem` at `0` is
`PaperLib.TreeAut.Fin2.nonContractingElem` itself. -/
@[simp, grind =]
theorem restrictLetter_nonContractingElem_zero :
    nonContractingElem.restrictLetter 0 = nonContractingElem :=
  nonContractingAutomaton.restrictLetter_toTreeAut 0 0

private theorem toTreeAut_nonContractingAutomaton_two :
    nonContractingAutomaton.toTreeAut 2 = 1 := by
  ext1 w
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [apply_cons, nonContractingAutomaton.firstLevelPerm_toTreeAut,
      nonContractingAutomaton.restrictLetter_toTreeAut]
    exact congrArg (x :: ·) ih

private theorem toTreeAut_nonContractingAutomaton_one :
    nonContractingAutomaton.toTreeAut 1 = odometer := by
  ext1 w
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [apply_cons, nonContractingAutomaton.firstLevelPerm_toTreeAut,
      nonContractingAutomaton.restrictLetter_toTreeAut]
    fin_cases x
    · change (Equiv.swap (0 : Fin 2) 1) 0 :: nonContractingAutomaton.toTreeAut 2 w =
        odometer (0 :: w)
      rw [toTreeAut_nonContractingAutomaton_two, one_apply, odometer_zero_cons]
      rfl
    · change (Equiv.swap (0 : Fin 2) 1) 1 :: nonContractingAutomaton.toTreeAut 1 w =
        odometer (1 :: w)
      rw [ih, odometer_one_cons]
      rfl

/-- The section of `PaperLib.TreeAut.Fin2.nonContractingElem` at `1` equals
`TreeAut.Fin2.odometer`. -/
@[simp, grind =]
theorem restrictLetter_nonContractingElem_one :
    nonContractingElem.restrictLetter 1 = odometer :=
  (nonContractingAutomaton.restrictLetter_toTreeAut 0 1).trans
    toTreeAut_nonContractingAutomaton_one

/-- `PaperLib.TreeAut.Fin2.nonContractingElem` has infinite order in `TreeAut (Fin 2)` because its
section at `1` is `TreeAut.Fin2.odometer`. -/
theorem not_isOfFinOrder_nonContractingElem : ¬ IsOfFinOrder nonContractingElem := by
  intro hfin
  obtain ⟨n, hn_pos, hn_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hpow : ∀ m : ℕ, (nonContractingElem ^ m).restrictLetter 1 = odometer ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, restrictLetter_mul, firstLevelPerm_nonContractingElem, Equiv.Perm.one_apply,
        ih, restrictLetter_nonContractingElem_one, pow_succ]
  have hodo : odometer ^ n = 1 := by
    rw [← hpow n, hn_eq, one_restrictLetter]
  exact not_isOfFinOrder_odometer (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, hodo⟩)

/-- The finitely generated self-similar automaton group of
`PaperLib.TreeAut.Fin2.nonContractingAutomaton` is not contracting. -/
theorem not_isContracting_automatonGroup_nonContractingAutomaton :
    ¬ IsContracting nonContractingAutomaton.automatonGroup :=
  not_isContracting_of_restrictLetter_eq_self
    (nonContractingAutomaton.toTreeAut_mem_automatonGroup 0) 0
    rfl restrictLetter_nonContractingElem_zero not_isOfFinOrder_nonContractingElem

/-- The full binary rooted tree automorphism group `⊤ : Subgroup (TreeAut (Fin 2))` is not
contracting. -/
theorem not_isContracting_top : ¬ IsContracting (⊤ : Subgroup (TreeAut (Fin 2))) :=
  not_isContracting_of_restrictLetter_eq_self (Subgroup.mem_top nonContractingElem) 0
    rfl restrictLetter_nonContractingElem_zero not_isOfFinOrder_nonContractingElem

end BinaryWitnesses

end Fin2

end PaperLib.TreeAut
