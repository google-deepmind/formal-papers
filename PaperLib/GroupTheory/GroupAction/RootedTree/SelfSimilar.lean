module

public import PaperLib.GroupTheory.GroupAction.RootedTree.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Spherically Transitive Odometers, Mealy Automata, and Self-Similar Subgroups

This module develops spherically transitive rooted tree automorphisms, invertible Mealy automata,
and self-similar subgroups of `TreeAut X`, building on
`PaperLib.GroupTheory.GroupAction.RootedTree.Basic`:

1. **Spherically transitive automorphisms (`TreeAut.IsSphericallyTransitive`)**:
   Characterization via single cycles on every level $X^n$
   (`TreeAut.isSphericallyTransitive_iff_forall_isCycleOn_univ`), invariance under inversion and
   conjugation, level-$n$ order $|X|^n$ (`TreeAut.IsSphericallyTransitive.orderOf_levelHom`), and
   infinite order over finite alphabets with $|X| \ge 2$
   (`TreeAut.IsSphericallyTransitive.not_isOfFinOrder`).
2. **Invertible Mealy automata and the binary odometer**:
   Invertible Mealy automata `TreeAut.MealyAutomaton`, their state automorphisms `toTreeAut`
   and generated automaton groups `automatonGroup`, and the binary odometer
   `TreeAut.Fin2.odometer` with spherical transitivity and infinite order.
3. **Self-similar subgroups (`TreeAut.IsSelfSimilar`)**:
   Characterization via single-letter sections, closure criteria, self-similarity of automaton
   groups (`TreeAut.MealyAutomaton.isSelfSimilar_automatonGroup`), `⊤`, `⊥`, intersections, and
   `Subgroup.zpowers TreeAut.Fin2.odometer`, together with the non-self-similar cyclic witness
   `TreeAut.nonSelfSimilarElem`.

## Main declarations

- `TreeAut.IsSphericallyTransitive`,
  `TreeAut.isSphericallyTransitive_iff_forall_isCycleOn_univ`,
  `Equiv.Perm.isCycleOn_univ_iff_isCycle_and_card_support`,
  `TreeAut.IsSphericallyTransitive.orderOf_levelHom`,
  `TreeAut.IsSphericallyTransitive.not_isOfFinOrder`
- `TreeAut.MealyAutomaton`, `TreeAut.MealyAutomaton.toTreeAut`,
  `TreeAut.MealyAutomaton.automatonGroup`, `TreeAut.Fin2.odometer`,
  `TreeAut.Fin2.isSphericallyTransitive_odometer`, `TreeAut.Fin2.not_isOfFinOrder_odometer`
- `TreeAut.IsSelfSimilar`, `TreeAut.isSelfSimilar_iff_forall_restrictLetter`,
  `TreeAut.MealyAutomaton.isSelfSimilar_automatonGroup`, `TreeAut.isSelfSimilar_top`,
  `TreeAut.Fin2.isSelfSimilar_zpowers_odometer`, `TreeAut.nonSelfSimilarElem`,
  `TreeAut.not_isSelfSimilar_zpowers_nonSelfSimilarElem`

## References

* Victor Petrogradsky, *Dice periodic groups*, arXiv:2504.00838 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

/-! ### 1. Spherically Transitive Odometers, Mealy Automata, and Self-Similar Subgroups -/

section SphericalTransitivityAndSelfSimilarity

namespace TreeAut

variable {X : Type*}

/-- A rooted tree automorphism $g \in \mathrm{Aut}(X^*)$ is spherically transitive if the cyclic
subgroup $\langle g \rangle$ acts transitively on $X^n$ for every $n \in \mathbb{N}$. -/
def IsSphericallyTransitive (g : TreeAut X) : Prop :=
  ∀ n : ℕ, MulAction.IsPretransitive (Subgroup.zpowers g) (List.Vector X n)

/-- Definitional unfolding of `g.IsSphericallyTransitive`. -/
theorem isSphericallyTransitive_def (g : TreeAut X) :
    g.IsSphericallyTransitive =
      ∀ n : ℕ, MulAction.IsPretransitive (Subgroup.zpowers g) (List.Vector X n) := rfl

/-- `g` is spherically transitive iff `Subgroup.zpowers g` acts pretransitively at every
level `n`. -/
@[grind =]
theorem isSphericallyTransitive_iff {g : TreeAut X} :
    g.IsSphericallyTransitive ↔
      ∀ n : ℕ, MulAction.IsPretransitive (Subgroup.zpowers g) (List.Vector X n) := Iff.rfl

/-- An automorphism $g \in \mathrm{Aut}(X^*)$ is spherically transitive if and only if $\pi_n(g)$
is a single cycle on $X^n$ (`Equiv.Perm.IsCycleOn Set.univ`) for every $n \in \mathbb{N}$. -/
theorem isSphericallyTransitive_iff_forall_isCycleOn_univ (g : TreeAut X) :
    g.IsSphericallyTransitive ↔
      ∀ n : ℕ, (levelHom n g).IsCycleOn (Set.univ : Set (List.Vector X n)) := by
  refine forall_congr' fun n ↦ ⟨fun h ↦ ⟨Set.bijOn_univ.mpr (levelHom n g).bijective,
    fun u _ v _ ↦ ?_⟩, fun h ↦ ⟨fun u v ↦ ?_⟩⟩
  · obtain ⟨⟨_, k, rfl⟩, hk⟩ := h.exists_smul_eq u v
    exact ⟨k, by rwa [← map_zpow]⟩
  · obtain ⟨k, hk⟩ := h.2 (Set.mem_univ u) (Set.mem_univ v)
    refine ⟨⟨g ^ k, k, rfl⟩, ?_⟩
    have hsmul : (⟨g ^ k, k, rfl⟩ : Subgroup.zpowers g) • u = levelHom n (g ^ k) u := rfl
    rwa [hsmul, map_zpow]

/-- Level-`n` restriction of a spherically transitive automorphism is a full cycle on
`List.Vector X n`. -/
theorem IsSphericallyTransitive.isCycleOn_univ {g : TreeAut X} (hg : g.IsSphericallyTransitive)
    (n : ℕ) : (levelHom n g).IsCycleOn (Set.univ : Set (List.Vector X n)) :=
  (isSphericallyTransitive_iff_forall_isCycleOn_univ g).mp hg n

/-- The inverse of a spherically transitive tree automorphism is spherically transitive. -/
theorem IsSphericallyTransitive.inv {g : TreeAut X} (hg : g.IsSphericallyTransitive) :
    g⁻¹.IsSphericallyTransitive :=
  (isSphericallyTransitive_iff_forall_isCycleOn_univ g⁻¹).mpr fun n ↦ by
    rw [map_inv, Equiv.Perm.isCycleOn_inv]
    exact hg.isCycleOn_univ n

/-- Any conjugate of a spherically transitive tree automorphism is spherically transitive. -/
theorem IsSphericallyTransitive.conj {g : TreeAut X} (hg : g.IsSphericallyTransitive)
    (h : TreeAut X) : (h * g * h⁻¹).IsSphericallyTransitive :=
  (isSphericallyTransitive_iff_forall_isCycleOn_univ _).mpr fun n ↦ by
    rw [map_mul, map_mul, map_inv]
    have h1 := (hg.isCycleOn_univ n).conj (g := levelHom n h)
    rwa [Set.image_univ, (levelHom n h).surjective.range_eq] at h1

/-- The identity automorphism on a nontrivial alphabet is not spherically transitive. -/
theorem not_isSphericallyTransitive_one [Nontrivial X] :
    ¬ (1 : TreeAut X).IsSphericallyTransitive := fun h ↦ by
  have h1 := h.isCycleOn_univ 1
  rw [map_one, Equiv.Perm.isCycleOn_one] at h1
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (List.Vector.singletonEquiv.injective (h1 (Set.mem_univ _) (Set.mem_univ _)))

end TreeAut

namespace Equiv.Perm

/-- On a finite nontrivial type $\alpha$, a permutation $\sigma$ is a single cycle on $\alpha$
if and only if it is a cycle of support cardinality $|\alpha|$. -/
theorem isCycleOn_univ_iff_isCycle_and_card_support {α : Type*} [Fintype α]
    [DecidableEq α] [Nontrivial α] (σ : Equiv.Perm α) :
    σ.IsCycleOn (_root_.Set.univ : _root_.Set α) ↔
      σ.IsCycle ∧ σ.supportFinset.card = Fintype.card α := by
  refine ⟨fun hσ ↦ ?_, fun ⟨hσ, hcard⟩ ↦ ?_⟩
  · have hnt : (_root_.Set.univ : _root_.Set α).Nontrivial := _root_.Set.nontrivial_univ
    have hsupp : σ.supportFinset = Finset.univ := by
      ext x; simp [hσ.apply_ne hnt (_root_.Set.mem_univ x)]
    exact ⟨isCycle_iff_exists_isCycleOn.mpr
      ⟨_root_.Set.univ, hnt, hσ, fun _ _ ↦ _root_.Set.mem_univ _⟩,
      by rw [hsupp, Finset.card_univ]⟩
  · have hsupp : σ.supportFinset = Finset.univ := Finset.eq_univ_of_card σ.supportFinset hcard
    have hne : ∀ x : α, σ x ≠ x := fun x ↦ by
      rw [← mem_supportFinset_iff, hsupp]; exact Finset.mem_univ x
    exact ⟨_root_.Set.bijOn_univ.mpr σ.bijective, fun x _ y _ ↦ hσ.sameCycle (hne x) (hne y)⟩

end Equiv.Perm

namespace TreeAut

variable {X : Type*}

/-- If $g \in \mathrm{Aut}(X^*)$ is spherically transitive on a finite nonempty alphabet $X$, then
the level-$n$ permutation $\pi_n(g)$ has order $|X|^n$ for every $n \in \mathbb{N}$. -/
theorem IsSphericallyTransitive.orderOf_levelHom [Finite X] [Nonempty X]
    {g : TreeAut X} (hg : g.IsSphericallyTransitive) (n : ℕ) :
    orderOf (levelHom n g) = Nat.card X ^ n := by
  classical
  cases nonempty_fintype X
  by_cases hX : Nontrivial X
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero]
      exact orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)
    · have : Nontrivial (List.Vector X n) := by
        rw [← Fintype.one_lt_card_iff_nontrivial, card_vector]
        exact Nat.one_lt_pow (Nat.ne_of_gt hn) Fintype.one_lt_card
      obtain ⟨hcyc, hcard⟩ :=
        (Equiv.Perm.isCycleOn_univ_iff_isCycle_and_card_support (levelHom n g)).mp
          (hg.isCycleOn_univ n)
      rw [hcyc.orderOf, hcard, card_vector, Nat.card_eq_fintype_card]
  · rw [not_nontrivial_iff_subsingleton] at hX
    have hcard1 : Nat.card X = 1 := Nat.card_unique
    have : Subsingleton (List.Vector X n) := by
      rw [← Fintype.card_le_one_iff_subsingleton, card_vector, ← Nat.card_eq_fintype_card, hcard1,
        one_pow]
    rw [hcard1, one_pow]
    exact orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)

/-- Over a finite alphabet $X$ with $|X| \ge 2$, every spherically transitive tree automorphism
has infinite order in $\mathrm{Aut}(X^*)$. -/
theorem IsSphericallyTransitive.not_isOfFinOrder_of_two_le_card [Finite X]
    (hX : 2 ≤ Nat.card X) {g : TreeAut X} (hg : g.IsSphericallyTransitive) :
    ¬ IsOfFinOrder g := fun hfin ↦ by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hX
  have hle : orderOf (levelHom (orderOf g) g) ≤ orderOf g :=
    Nat.le_of_dvd (orderOf_pos_iff.mpr hfin) (orderOf_map_dvd (levelHom (orderOf g)) g)
  rw [hg.orderOf_levelHom] at hle
  exact Nat.not_lt.mpr
    (le_trans (Nat.pow_le_pow_left hX (orderOf g)) hle) Nat.lt_two_pow_self

/-- Over a finite nontrivial alphabet $X$, every spherically transitive tree automorphism has
infinite order in $\mathrm{Aut}(X^*)$. -/
theorem IsSphericallyTransitive.not_isOfFinOrder [Finite X] [Nontrivial X]
    {g : TreeAut X} (hg : g.IsSphericallyTransitive) : ¬ IsOfFinOrder g :=
  hg.not_isOfFinOrder_of_two_le_card Finite.one_lt_card

/-- Invertible Mealy automaton $(Q, X, \lambda, \varphi)$ with state set $Q$, alphabet $X$,
output permutations $\lambda : Q \to \mathrm{Sym}(X)$, and state transition
$\varphi : Q \to X \to Q$. -/
@[ext]
structure MealyAutomaton (Q X : Type*) where
  /-- Output permutation $\lambda(q, \cdot) \in \mathrm{Sym}(X)$ at state $q \in Q$. -/
  output : Q → Equiv.Perm X
  /-- State transition function $(q, x) \mapsto \varphi(q, x) \in Q$. -/
  step : Q → X → Q

namespace MealyAutomaton

variable {Q X : Type*}

/-- Recursive word transduction of state $q \in Q$ of a Mealy automaton $M$ on `List X`. -/
def evalFun (M : MealyAutomaton Q X) : Q → List X → List X
  | _, [] => []
  | q, x :: w => M.output q x :: M.evalFun (M.step q x) w

/-- Multi-letter state transition $q \cdot v \in Q$ of $M$ along a word $v \in X^*$. -/
def stepWord (M : MealyAutomaton Q X) : Q → List X → Q
  | q, [] => q
  | q, x :: w => M.stepWord (M.step q x) w

/-- Transitioning on the empty word leaves the Mealy state unchanged. -/
@[simp, grind =]
theorem stepWord_nil (M : MealyAutomaton Q X) (q : Q) : M.stepWord q [] = q := rfl

/-- Transitioning on `x :: w` steps through `x` and continues with `w`. -/
@[simp, grind =]
theorem stepWord_cons (M : MealyAutomaton Q X) (q : Q) (x : X) (w : List X) :
    M.stepWord q (x :: w) = M.stepWord (M.step q x) w := rfl

/-- Underlying permutation of `List X` induced by state $q \in Q$ of a Mealy automaton $M$. -/
def toPerm (M : MealyAutomaton Q X) (q : Q) : Equiv.Perm (List X) where
  toFun := M.evalFun q
  invFun := (MealyAutomaton.mk (fun s ↦ (M.output s)⁻¹)
    (fun s y ↦ M.step s ((M.output s)⁻¹ y))).evalFun q
  left_inv w := by
    induction w generalizing q with
    | nil => rfl
    | cons x w ih =>
      simp only [evalFun, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      exact congrArg (x :: ·) (ih (M.step q x))
  right_inv w := by
    induction w generalizing q with
    | nil => rfl
    | cons x w ih =>
      simp only [evalFun, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact congrArg (x :: ·) (ih (M.step q ((M.output q).symm x)))

/-- Rooted tree automorphism $q_* \in \mathrm{Aut}(X^*)$ induced by state $q \in Q$ of an
invertible Mealy automaton $M$. -/
def toTreeAut (M : MealyAutomaton Q X) (q : Q) : TreeAut X :=
  ⟨M.toPerm q,
    fun w ↦ by
      dsimp [toPerm]
      induction w generalizing q with
      | nil => rfl
      | cons x w ih => rw [evalFun, List.length_cons, List.length_cons, ih],
    fun {v w} h ↦ by
      dsimp [toPerm]
      induction v generalizing q w with
      | nil => exact List.nil_prefix
      | cons x v ih =>
        rcases w with _ | ⟨y, w⟩
        · simp at h
        obtain ⟨rfl, hvw⟩ := List.cons_prefix_cons.mp h
        exact List.cons_prefix_cons.mpr ⟨rfl, ih (M.step q x) hvw⟩⟩

/-- Wreath decomposition of the Mealy state automorphism `M.toTreeAut q`. -/
theorem toTreeAut_eq_wreathMk (M : MealyAutomaton Q X) (q : Q) :
    M.toTreeAut q = wreathMk (M.output q) (fun x ↦ M.toTreeAut (M.step q x)) := by
  ext1 w; cases w <;> rfl

/-- `M.toTreeAut q` acts on `x :: w` by `M.output q x :: M.toTreeAut (M.step q x) w`. -/
@[simp, grind =]
theorem toTreeAut_cons (M : MealyAutomaton Q X) (q : Q) (x : X) (w : List X) :
    M.toTreeAut q (x :: w) = M.output q x :: M.toTreeAut (M.step q x) w := rfl

/-- First-level permutation of `M.toTreeAut q` equals `M.output q`. -/
@[simp, grind =]
theorem firstLevelPerm_toTreeAut (M : MealyAutomaton Q X) (q : Q) :
    (M.toTreeAut q).firstLevelPerm = M.output q := by
  rw [toTreeAut_eq_wreathMk, firstLevelPerm_wreathMk]

/-- Single-letter section of the state automorphism $q_*$ equals the state automorphism of the
successor state: $(q_*)|_x = \varphi(q, x)_*$. -/
@[simp, grind =]
theorem restrictLetter_toTreeAut (M : MealyAutomaton Q X) (q : Q) (x : X) :
    (M.toTreeAut q).restrictLetter x = M.toTreeAut (M.step q x) := by
  rw [toTreeAut_eq_wreathMk, restrictLetter_wreathMk]

/-- Section of `M.toTreeAut q` at word `v` equals `M.toTreeAut (M.stepWord q v)`. -/
@[simp, grind =]
theorem restrict_toTreeAut (M : MealyAutomaton Q X) (q : Q) (v : List X) :
    (M.toTreeAut q).restrict v = M.toTreeAut (M.stepWord q v) := by
  induction v generalizing q with
  | nil => simp [stepWord_nil]
  | cons x v ih => rw [restrict_cons, restrictLetter_toTreeAut, stepWord_cons, ih]

/-- Uniqueness of the family of state automorphisms satisfying the Mealy wreath recursion. -/
theorem eq_toTreeAut_of_wreathMk (M : MealyAutomaton Q X) {g : Q → TreeAut X}
    (hg : ∀ q : Q, g q = wreathMk (M.output q) (fun x ↦ g (M.step q x))) (q : Q) :
    g q = M.toTreeAut q := by
  ext1 w
  induction w generalizing q with
  | nil => simp
  | cons x w ih =>
    rw [hg q, toTreeAut_eq_wreathMk, wreathMk_cons, wreathMk_cons, ih (M.step q x)]

/-- Set $\{q_* \mid q \in Q\} \subseteq \mathrm{Aut}(X^*)$ of state automorphisms of $M$. -/
def stateSet (M : MealyAutomaton Q X) : Set (TreeAut X) := Set.range M.toTreeAut

/-- Definitional unfolding of `M.stateSet` as `Set.range M.toTreeAut`. -/
theorem stateSet_def (M : MealyAutomaton Q X) : M.stateSet = Set.range M.toTreeAut := rfl

/-- `g` lies in `M.stateSet` iff `g = M.toTreeAut q` for some state `q`. -/
@[simp, grind =]
theorem mem_stateSet_iff (M : MealyAutomaton Q X) {g : TreeAut X} :
    g ∈ M.stateSet ↔ ∃ q : Q, M.toTreeAut q = g := Iff.rfl

/-- Automaton group $\langle \{q_* \mid q \in Q\} \rangle \le \mathrm{Aut}(X^*)$ generated by the
state automorphisms of an invertible Mealy automaton $M$. -/
def automatonGroup (M : MealyAutomaton Q X) : Subgroup (TreeAut X) :=
  Subgroup.closure M.stateSet

/-- Definitional unfolding of `M.automatonGroup` as the subgroup generated by `M.stateSet`. -/
theorem automatonGroup_def (M : MealyAutomaton Q X) :
    M.automatonGroup = Subgroup.closure M.stateSet := rfl

/-- Every state automorphism $q_*$ belongs to the generated automaton group of $M$. -/
theorem toTreeAut_mem_automatonGroup (M : MealyAutomaton Q X) (q : Q) :
    M.toTreeAut q ∈ M.automatonGroup :=
  Subgroup.subset_closure ⟨q, rfl⟩

end MealyAutomaton

namespace Fin2

/-- Binary odometer $\tau \in \mathrm{Aut}(\{0, 1\}^*)$ satisfying $\tau(0 w) = 1 w$ and
$\tau(1 w) = 0\,\tau(w)$. -/
def odometer : TreeAut (Fin 2) :=
  MealyAutomaton.toTreeAut
    ⟨fun b : Bool ↦ if b then Equiv.swap 0 1 else 1, fun b x ↦ b && decide (x = 1)⟩ true

/-- The binary odometer acts on the first level as the swap `Equiv.swap 0 1`. -/
@[simp, grind =]
theorem firstLevelPerm_odometer : odometer.firstLevelPerm = Equiv.swap 0 1 := by
  simp [odometer]

/-- The section of the binary odometer at letter `0` is the identity. -/
@[simp, grind =]
theorem restrictLetter_odometer_zero : odometer.restrictLetter 0 = 1 := by
  rw [odometer, MealyAutomaton.restrictLetter_toTreeAut]
  ext1 w
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [apply_cons, MealyAutomaton.firstLevelPerm_toTreeAut,
      MealyAutomaton.restrictLetter_toTreeAut]
    exact congrArg (x :: ·) ih

/-- The section of the binary odometer at letter `1` is the odometer itself. -/
@[simp, grind =]
theorem restrictLetter_odometer_one : odometer.restrictLetter 1 = odometer := by
  rw [odometer, MealyAutomaton.restrictLetter_toTreeAut]
  rfl

/-- Evaluation of the binary odometer on a word starting with $0$: $\tau(0 w) = 1 w$. -/
@[grind =]
theorem odometer_zero_cons (w : List (Fin 2)) : odometer (0 :: w) = 1 :: w := by
  rw [apply_cons, firstLevelPerm_odometer, restrictLetter_odometer_zero]; rfl

/-- Evaluation of the binary odometer on a word starting with $1$: $\tau(1 w) = 0\,\tau(w)$. -/
@[grind =]
theorem odometer_one_cons (w : List (Fin 2)) : odometer (1 :: w) = 0 :: odometer w := by
  rw [apply_cons, firstLevelPerm_odometer, restrictLetter_odometer_one]; rfl

/-- The binary odometer is non-identity. -/
theorem odometer_ne_one : odometer ≠ 1 := fun h ↦ by
  simpa using congrArg (fun g : TreeAut (Fin 2) ↦ g.firstLevelPerm 0) h

/-- The underlying permutation of `List (Fin 2)` induced by `TreeAut.Fin2.odometer` is
non-identity. -/
theorem coe_odometer_ne_one : (odometer.val : Equiv.Perm (List (Fin 2))) ≠ 1 :=
  Subtype.coe_ne_coe.mpr odometer_ne_one

/-- The underlying permutation of `List (Fin 2)` induced by `TreeAut.Fin2.odometer` is a rooted
tree automorphism. -/
theorem isTreeAutPerm_odometer : IsTreeAutPerm odometer.val := odometer.property

/-- The cyclic subgroup generated by the binary odometer is nontrivial. -/
theorem zpowers_odometer_ne_bot : Subgroup.zpowers odometer ≠ ⊥ :=
  Subgroup.zpowers_ne_bot.mpr odometer_ne_one

/-- Even powers of the binary odometer fix the first letter and act by half the exponent
on the tail. -/
theorem odometer_zpow_two_mul_cons (k : ℤ) (x : Fin 2) (w : List (Fin 2)) :
    (odometer ^ (2 * k)) (x :: w) = x :: (odometer ^ k) w := by
  have hnat : ∀ (m : ℕ) (u : List (Fin 2)),
      (odometer ^ (2 * m)) (x :: u) = x :: (odometer ^ m) u := by
    have hsq : ∀ u : List (Fin 2), (odometer ^ 2) (x :: u) = x :: odometer u := fun u ↦ by
      rw [sq, mul_apply]; fin_cases x <;> simp
    intro m
    induction m with
    | zero => intro u; simp
    | succ m ih =>
      intro u; rw [Nat.mul_succ, pow_add, mul_apply, hsq, ih, ← mul_apply, ← pow_succ]
  cases k with
  | ofNat n => exact hnat n w
  | negSucc n =>
    apply (odometer ^ (2 * (n + 1))).injective
    rw [← mul_apply, ← zpow_natCast, ← zpow_add,
      show ((2 * (n + 1) : ℕ) : ℤ) + 2 * Int.negSucc n = 0 by omega, zpow_zero, one_apply,
      zpow_natCast, hnat (n + 1), ← mul_apply, ← zpow_natCast, ← zpow_add,
      show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, one_apply]

/-- The binary odometer $\tau \in \mathrm{Aut}(\{0, 1\}^*)$ is spherically transitive. -/
theorem isSphericallyTransitive_odometer : odometer.IsSphericallyTransitive := by
  have hreach : ∀ (n : ℕ) (w : List.Vector (Fin 2) n),
      ∃ k : ℤ, (odometer ^ k) (List.replicate n (0 : Fin 2)) = w.val := by
    intro n
    induction n with
    | zero => exact fun w ↦ ⟨0, (List.length_eq_zero_iff.mp w.property).symm⟩
    | succ n ih =>
      intro w
      obtain ⟨x, u, rfl⟩ := List.Vector.exists_eq_cons w
      obtain ⟨k, hk⟩ := ih u
      fin_cases x
      · exact ⟨2 * k, by rw [List.replicate_succ, odometer_zpow_two_mul_cons, hk]; rfl⟩
      · exact ⟨1 + 2 * k, by
          rw [zpow_add, zpow_one, mul_apply, List.replicate_succ, odometer_zpow_two_mul_cons, hk]
          simp⟩
  intro n
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨ku, hku⟩ := hreach n u
  obtain ⟨kv, hkv⟩ := hreach n v
  refine ⟨⟨odometer ^ (kv - ku), kv - ku, rfl⟩, Subtype.ext ?_⟩
  have hsmul : ((⟨odometer ^ (kv - ku), kv - ku, rfl⟩ : Subgroup.zpowers odometer) • u).val =
      (odometer ^ (kv - ku)) u.val := rfl
  rw [hsmul, ← hku, ← mul_apply, ← zpow_add, sub_add_cancel, hkv]

/-- The binary odometer has infinite order in $\mathrm{Aut}(\{0, 1\}^*)$. -/
theorem not_isOfFinOrder_odometer : ¬ IsOfFinOrder odometer :=
  isSphericallyTransitive_odometer.not_isOfFinOrder

end Fin2

/-- A subgroup $G \le \mathrm{Aut}(X^*)$ is self-similar if $g|_v \in G$ for all $g \in G$ and
all words $v \in X^*$. -/
def IsSelfSimilar (G : Subgroup (TreeAut X)) : Prop :=
  ∀ g ∈ G, ∀ v : List X, g.restrict v ∈ G

/-- Definitional unfolding of `IsSelfSimilar G`. -/
theorem isSelfSimilar_def (G : Subgroup (TreeAut X)) :
    IsSelfSimilar G = ∀ g ∈ G, ∀ v : List X, g.restrict v ∈ G := rfl

/-- `G` is self-similar iff `g.restrict v ∈ G` for all `g ∈ G` and `v : List X`. -/
@[grind =]
theorem isSelfSimilar_iff {G : Subgroup (TreeAut X)} :
    IsSelfSimilar G ↔ ∀ g ∈ G, ∀ v : List X, g.restrict v ∈ G := Iff.rfl

/-- A subgroup $G \le \mathrm{Aut}(X^*)$ is self-similar if and only if it is closed under all
single-letter sections $g|_x$ for $g \in G$ and $x \in X$. -/
theorem isSelfSimilar_iff_forall_restrictLetter (G : Subgroup (TreeAut X)) :
    IsSelfSimilar G ↔ ∀ g ∈ G, ∀ x : X, g.restrictLetter x ∈ G := by
  refine ⟨fun hG g hg x ↦ hG g hg [x], fun hG g hg v ↦ ?_⟩
  induction v generalizing g with
  | nil => simpa using hg
  | cons x v ih => rw [restrict_cons]; exact ih _ (hG g hg x)

/-- If every single-letter section of a generating set $S \subseteq \mathrm{Aut}(X^*)$ lies in
$\langle S \rangle$, then $\langle S \rangle$ is self-similar. -/
theorem isSelfSimilar_closure_of_forall_restrictLetter_mem {S : Set (TreeAut X)}
    (hS : ∀ g ∈ S, ∀ x : X, g.restrictLetter x ∈ Subgroup.closure S) :
    IsSelfSimilar (Subgroup.closure S) := by
  rw [isSelfSimilar_iff_forall_restrictLetter]
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact hS g hg
  | one => intro x; rw [one_restrictLetter]; exact Subgroup.one_mem _
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    intro x; rw [restrictLetter_mul]; exact Subgroup.mul_mem _ (ih₁ _) (ih₂ _)
  | inv g _ ih => intro x; rw [restrictLetter_inv]; exact Subgroup.inv_mem _ (ih _)

/-- For any invertible Mealy automaton $M$, the generated group `M.automatonGroup` is a
self-similar subgroup of $\mathrm{Aut}(X^*)$. -/
theorem MealyAutomaton.isSelfSimilar_automatonGroup {Q : Type*} (M : MealyAutomaton Q X) :
    IsSelfSimilar M.automatonGroup := by
  apply isSelfSimilar_closure_of_forall_restrictLetter_mem
  rintro _ ⟨q, rfl⟩ x
  rw [M.restrictLetter_toTreeAut]
  exact M.toTreeAut_mem_automatonGroup (M.step q x)

/-- The full rooted tree automorphism group $\top \le \mathrm{Aut}(X^*)$ is self-similar. -/
theorem isSelfSimilar_top : IsSelfSimilar (⊤ : Subgroup (TreeAut X)) :=
  fun _ _ _ ↦ Subgroup.mem_top _

/-- The trivial subgroup $\bot \le \mathrm{Aut}(X^*)$ is self-similar. -/
theorem isSelfSimilar_bot : IsSelfSimilar (⊥ : Subgroup (TreeAut X)) := by
  intro g hg v
  rw [Subgroup.mem_bot] at hg ⊢
  simp [hg]

/-- The intersection of two self-similar subgroups of $\mathrm{Aut}(X^*)$ is self-similar. -/
theorem IsSelfSimilar.inf {G H : Subgroup (TreeAut X)} (hG : IsSelfSimilar G)
    (hH : IsSelfSimilar H) : IsSelfSimilar (G ⊓ H) :=
  fun g ⟨hgG, hgH⟩ v ↦ ⟨hG g hgG v, hH g hgH v⟩

/-- On the binary tree, the cyclic subgroup $\langle \tau \rangle$ generated by the binary odometer
is self-similar. -/
theorem Fin2.isSelfSimilar_zpowers_odometer :
    IsSelfSimilar (Subgroup.zpowers Fin2.odometer) := by
  rw [Subgroup.zpowers_eq_closure]
  refine isSelfSimilar_closure_of_forall_restrictLetter_mem ?_
  rintro g rfl x
  rw [← Subgroup.zpowers_eq_closure]
  fin_cases x
  · dsimp
    rw [Fin2.restrictLetter_odometer_zero]
    exact Subgroup.one_mem _
  · dsimp
    rw [Fin2.restrictLetter_odometer_one]
    exact Subgroup.mem_zpowers _

/-- Element $h \in \mathrm{Aut}(\{0, 1\}^*)$ fixing the first level ($\sigma_h = 1$) with sections
$h|_0 = \tau$ (`Fin2.odometer`) and $h|_1 = 1$. -/
def nonSelfSimilarElem : TreeAut (Fin 2) :=
  wreathMk 1 (fun x ↦ if x = 0 then Fin2.odometer else 1)

/-- Definitional unfolding of the non-self-similar witness `nonSelfSimilarElem`. -/
theorem nonSelfSimilarElem_def :
    nonSelfSimilarElem = wreathMk 1 (fun x ↦ if x = 0 then Fin2.odometer else 1) := rfl

/-- `nonSelfSimilarElem` acts trivially on the first level. -/
@[simp, grind =]
theorem firstLevelPerm_nonSelfSimilarElem : nonSelfSimilarElem.firstLevelPerm = 1 :=
  firstLevelPerm_wreathMk _ _

/-- The section of `nonSelfSimilarElem` at `0` is `Fin2.odometer`. -/
@[simp, grind =]
theorem restrictLetter_nonSelfSimilarElem_zero :
    nonSelfSimilarElem.restrictLetter 0 = Fin2.odometer := by
  simp [nonSelfSimilarElem]

/-- The section of `nonSelfSimilarElem` at `1` is `1`. -/
@[simp, grind =]
theorem restrictLetter_nonSelfSimilarElem_one :
    nonSelfSimilarElem.restrictLetter 1 = 1 := by
  simp [nonSelfSimilarElem]

/-- The element `TreeAut.nonSelfSimilarElem` is non-identity. -/
theorem nonSelfSimilarElem_ne_one : nonSelfSimilarElem ≠ 1 := fun h ↦
  Fin2.odometer_ne_one (by simpa using congrArg (fun g : TreeAut (Fin 2) ↦ g.restrictLetter 0) h)

/-- The cyclic subgroup generated by `TreeAut.nonSelfSimilarElem` is nontrivial. -/
theorem zpowers_nonSelfSimilarElem_ne_bot : Subgroup.zpowers nonSelfSimilarElem ≠ ⊥ :=
  Subgroup.zpowers_ne_bot.mpr nonSelfSimilarElem_ne_one

/-- The binary odometer $\tau = h|_0$ does not belong to $\langle h \rangle =
\mathrm{zpowers}(\mathrm{nonSelfSimilarElem})$. -/
theorem not_mem_zpowers_nonSelfSimilarElem_odometer :
    Fin2.odometer ∉ Subgroup.zpowers nonSelfSimilarElem := fun hmem ↦ by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hperm := congrArg (fun g : TreeAut (Fin 2) ↦ g.firstLevelPerm 0) hk
  simp at hperm

/-- The cyclic subgroup $\langle h \rangle \le \mathrm{Aut}(\{0, 1\}^*)$ generated by
`TreeAut.nonSelfSimilarElem` is not self-similar because $h|_0 = \tau \notin \langle h \rangle$. -/
theorem not_isSelfSimilar_zpowers_nonSelfSimilarElem :
    ¬ IsSelfSimilar (Subgroup.zpowers nonSelfSimilarElem) := fun hG ↦ by
  have hmem := hG nonSelfSimilarElem (Subgroup.mem_zpowers _) [0]
  rw [restrict_singleton, restrictLetter_nonSelfSimilarElem_zero] at hmem
  exact not_mem_zpowers_nonSelfSimilarElem_odometer hmem

end TreeAut

end SphericalTransitivityAndSelfSimilarity
