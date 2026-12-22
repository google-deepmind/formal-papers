module

public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Essential Variables, Non-Degenerate Boolean Functions, and Subcube Factorization

This module develops the theory of essential (active) variables, non-degenerate Boolean
functions, and canonical subcube factorization on finite Boolean hypercubes:

1. **Essential variables and non-degeneracy**: `BooleanFunction.IsEssential`,
   `BooleanFunction.essentialVars`, `BooleanFunction.numEssentialVars`, and
   `BooleanFunction.IsNonDegenerate`, characterizing coordinates whose single-bit flip alters
   the output of a Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$.
2. **Insensitivity invariance and extremal witnesses**: `BooleanFunction.eq_of_eq_on_essential`,
   proving that any two inputs agreeing on `BooleanFunction.essentialVars` yield identical
   function values, together with exact essential-variable characterizations for constant
   functions, global parity `BooleanFunction.parity`, and finite disjunction
   `BooleanFunction.orBool`.
3. **Subcube lifting, restriction, and canonical non-degenerate factorization**:
   `BooleanFunction.embedSubcube` and `BooleanFunction.restrictSubcube`, proving that every
   Boolean function factors uniquely through a non-degenerate function on its essential
   variable set (`BooleanFunction.existsUnique_nonDegenerate_factorization`), and deriving the
   exact binomial stratum count `BooleanFunction.card_numEssentialVars_eq_choose_mul`.

## Main declarations

- `BooleanFunction.IsEssential`, `BooleanFunction.essentialVars`,
  `BooleanFunction.numEssentialVars`, `BooleanFunction.IsNonDegenerate`: essential-variable
  predicates, active support set, count, and non-degeneracy predicate.
- `BooleanFunction.eq_of_eq_on_essential`: coincidence of function values on inputs agreeing on
  all essential variables.
- `BooleanFunction.embedSubcube`, `BooleanFunction.restrictSubcube`,
  `BooleanFunction.relabelVars`, `BooleanFunction.relabelVarsEquiv`: subcube lifting,
  restriction, and coordinate relabeling equivalence.
- `BooleanFunction.existsUnique_nonDegenerate_factorization`,
  `BooleanFunction.card_essentialVars_eq`,
  `BooleanFunction.card_numEssentialVars_eq_choose_mul`: unique factorization onto essential
  variables and exact binomial enumeration of functions with $m$ essential variables.

## References

* Claus Kadelka, *On the number of non-degenerate canalizing Boolean functions*,
  arXiv:2510.26556 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanFunction

/-! ### Essential Variables and Non-Degenerate Boolean Functions -/

section EssentialDefs

variable {ι : Type*} [DecidableEq ι]

/-- A Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ is *essential* in the
variable $i \in \iota$ if there exists an input $x : \iota \to \mathrm{Bool}$ such that
$f(x) \ne f(x^{\oplus i})$. -/
def IsEssential (f : (ι → Bool) → Bool) (i : ι) : Prop :=
  ∃ x : ι → Bool, f x ≠ f (flipCoord i x)

/-- Definitional unfolding of `BooleanFunction.IsEssential`. -/
lemma isEssential_def (f : (ι → Bool) → Bool) (i : ι) :
    IsEssential f i = ∃ x : ι → Bool, f x ≠ f (flipCoord i x) :=
  rfl

/-- Characterization of `BooleanFunction.IsEssential` via single-coordinate flips. -/
lemma isEssential_iff {f : (ι → Bool) → Bool} {i : ι} :
    IsEssential f i ↔ ∃ x : ι → Bool, f x ≠ f (flipCoord i x) :=
  Iff.rfl

/-- A variable $i \in \iota$ is non-essential (degenerate) for $f$ if and only if flipping
coordinate $i$ never changes the value of $f$. -/
lemma not_isEssential_iff {f : (ι → Bool) → Bool} {i : ι} :
    ¬ IsEssential f i ↔ ∀ x : ι → Bool, f x = f (flipCoord i x) := by
  simp [IsEssential]

instance instDecidableIsEssential [Fintype ι] (f : (ι → Bool) → Bool) (i : ι) :
    Decidable (IsEssential f i) :=
  Fintype.decidableExistsFintype

/-- A Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ is *non-degenerate* if
every variable $i \in \iota$ is essential for $f$. -/
def IsNonDegenerate (f : (ι → Bool) → Bool) : Prop :=
  ∀ i : ι, IsEssential f i

/-- Definitional unfolding of `BooleanFunction.IsNonDegenerate`. -/
lemma isNonDegenerate_def (f : (ι → Bool) → Bool) :
    IsNonDegenerate f = ∀ i : ι, IsEssential f i :=
  rfl

/-- Characterization of `BooleanFunction.IsNonDegenerate`. -/
@[simp, grind =]
lemma isNonDegenerate_iff {f : (ι → Bool) → Bool} :
    IsNonDegenerate f ↔ ∀ i : ι, IsEssential f i :=
  Iff.rfl

instance instDecidableIsNonDegenerate [Fintype ι] (f : (ι → Bool) → Bool) :
    Decidable (IsNonDegenerate f) :=
  Fintype.decidableForallFintype

/-- On an empty variable type, every Boolean function is vacuously non-degenerate. -/
lemma isNonDegenerate_of_isEmpty [IsEmpty ι] (f : (ι → Bool) → Bool) :
    IsNonDegenerate f :=
  fun i ↦ IsEmpty.elim ‹IsEmpty ι› i

/-- No variable is essential for a constant Boolean function. -/
lemma not_isEssential_const (c : Bool) (i : ι) :
    ¬ IsEssential (fun _ : ι → Bool ↦ c) i := by
  simp [IsEssential]

/-- On a nonempty variable set, no constant Boolean function is non-degenerate. -/
lemma not_isNonDegenerate_const [Nonempty ι] (c : Bool) :
    ¬ IsNonDegenerate (fun _ : ι → Bool ↦ c) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro h
  exact not_isEssential_const c i (h i)

/-- If two inputs $x, y : \iota \to \mathrm{Bool}$ on a finite index set agree on every essential
variable of $f$, then $f(x) = f(y)$. -/
theorem eq_of_eq_on_essential [Finite ι] {f : (ι → Bool) → Bool} {x y : ι → Bool}
    (h : ∀ i : ι, IsEssential f i → x i = y i) :
    f x = f y := by
  cases nonempty_fintype ι
  suffices ∀ (k : ℕ) (z : ι → Bool),
      (Finset.univ.filter (fun i ↦ z i ≠ y i)).card ≤ k →
      (∀ i : ι, IsEssential f i → z i = y i) → f z = f y from
    this (Finset.univ.filter (fun i ↦ x i ≠ y i)).card x le_rfl h
  intro k
  induction k with
  | zero =>
    intro z hk _
    have hempty : Finset.univ.filter (fun i ↦ z i ≠ y i) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    have hzy : z = y := by
      ext i
      by_contra hne
      have hi : i ∈ Finset.univ.filter (fun j ↦ z j ≠ y j) := by simp [hne]
      rw [hempty] at hi
      exact Finset.notMem_empty i hi
    rw [hzy]
  | succ k ih =>
    intro z hk hz
    by_cases heq : z = y
    · rw [heq]
    · obtain ⟨i, hi⟩ : ∃ i : ι, z i ≠ y i := by
        by_contra hall
        push Not at hall
        exact heq (funext hall)
      have hnotess : ¬ IsEssential f i := fun hess ↦ hi (hz i hess)
      have hstep : f z = f (flipCoord i z) := (not_isEssential_iff.mp hnotess) z
      have hflip_eq : flipCoord i z i = y i := by
        rw [flipCoord_same]
        cases hzi : z i <;> cases hyi : y i <;> simp_all
      have hsub : Finset.univ.filter (fun j ↦ flipCoord i z j ≠ y j) ⊆
          (Finset.univ.filter (fun j ↦ z j ≠ y j)).erase i := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · rintro rfl
          exact hj hflip_eq
        · have hji : j ≠ i := fun hji ↦ hj (hji ▸ hflip_eq)
          rwa [flipCoord_of_ne z hji] at hj
      have hcard_lt : (Finset.univ.filter (fun j ↦ flipCoord i z j ≠ y j)).card <
          (Finset.univ.filter (fun j ↦ z j ≠ y j)).card := by
        refine lt_of_le_of_lt (Finset.card_le_card hsub) ?_
        exact Finset.card_erase_lt_of_mem (by simp [hi])
      rw [hstep]
      refine ih (flipCoord i z) (Nat.le_of_lt_succ (lt_of_lt_of_le hcard_lt hk)) ?_
      intro j hj
      by_cases hji : j = i
      · subst hji
        exact hflip_eq
      · rw [flipCoord_of_ne z hji]
        exact hz j hj

end EssentialDefs

section FiniteEssential

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite set of essential variables of $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$. -/
def essentialVars (f : (ι → Bool) → Bool) : Finset ι :=
  Finset.univ.filter (fun i ↦ IsEssential f i)

/-- Definitional unfolding of `BooleanFunction.essentialVars`. -/
lemma essentialVars_def (f : (ι → Bool) → Bool) :
    essentialVars f = Finset.univ.filter (fun i ↦ IsEssential f i) :=
  rfl

/-- A coordinate $i \in \iota$ belongs to `BooleanFunction.essentialVars` of $f$ if and only if
$i$ is essential for $f$. -/
@[simp, grind =]
lemma mem_essentialVars_iff {f : (ι → Bool) → Bool} {i : ι} :
    i ∈ essentialVars f ↔ IsEssential f i := by
  simp [essentialVars]

/-- The number of essential variables of $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$. -/
def numEssentialVars (f : (ι → Bool) → Bool) : ℕ :=
  (essentialVars f).card

/-- Definitional unfolding of `BooleanFunction.numEssentialVars`. -/
lemma numEssentialVars_def (f : (ι → Bool) → Bool) :
    numEssentialVars f = (essentialVars f).card :=
  rfl

/-- The number of essential variables of $f$ is at most `Fintype.card ι`. -/
lemma numEssentialVars_le (f : (ι → Bool) → Bool) :
    numEssentialVars f ≤ Fintype.card ι :=
  (essentialVars f).card_le_univ

/-- A Boolean function on a finite variable set is non-degenerate if and only if its set of
essential variables is `Finset.univ`. -/
lemma isNonDegenerate_iff_essentialVars_eq_univ {f : (ι → Bool) → Bool} :
    IsNonDegenerate f ↔ essentialVars f = Finset.univ := by
  simp [IsNonDegenerate, Finset.eq_univ_iff_forall]

/-- A Boolean function on a finite variable set is non-degenerate if and only if its number of
essential variables equals `Fintype.card ι`. -/
lemma isNonDegenerate_iff_numEssentialVars_eq {f : (ι → Bool) → Bool} :
    IsNonDegenerate f ↔ numEssentialVars f = Fintype.card ι := by
  rw [isNonDegenerate_iff_essentialVars_eq_univ, numEssentialVars, Finset.card_eq_iff_eq_univ]

/-! ### Constant, Parity, and Disjunction Witnesses -/

/-- The essential variable set of a constant Boolean function is empty. -/
@[simp]
lemma essentialVars_const (c : Bool) :
    essentialVars (fun _ : ι → Bool ↦ c) = ∅ := by
  ext i
  simp [not_isEssential_const]

/-- A constant Boolean function has $0$ essential variables. -/
@[simp]
lemma numEssentialVars_const (c : Bool) :
    numEssentialVars (fun _ : ι → Bool ↦ c) = 0 := by
  simp [numEssentialVars]

/-- Every variable is essential for the global parity function `BooleanFunction.parity`. -/
lemma isEssential_parity (i : ι) :
    IsEssential (parity (ι := ι)) i := by
  refine ⟨fun _ ↦ false, ?_⟩
  rw [parity_flipCoord]
  cases parity (fun _ : ι ↦ false) <;> decide

/-- The essential variable set of `BooleanFunction.parity` is `Finset.univ`. -/
@[simp]
lemma essentialVars_parity :
    essentialVars (parity (ι := ι)) = Finset.univ := by
  ext i
  simp [isEssential_parity]

/-- The global parity function on $\iota$ has `Fintype.card ι` essential variables. -/
@[simp]
lemma numEssentialVars_parity :
    numEssentialVars (parity (ι := ι)) = Fintype.card ι := by
  simp [numEssentialVars]

/-- The global parity function `BooleanFunction.parity` is non-degenerate. -/
lemma isNonDegenerate_parity :
    IsNonDegenerate (parity (ι := ι)) :=
  fun i ↦ isEssential_parity i

/-- Every variable is essential for the finite disjunction `BooleanFunction.orBool`. -/
lemma isEssential_orBool (i : ι) :
    IsEssential (orBool (ι := ι)) i := by
  refine ⟨fun _ ↦ false, ?_⟩
  rw [orBool_false]
  have h1 : orBool (flipCoord i (fun _ : ι ↦ false)) = true :=
    orBool_eq_true_of_eq_true (i := i) (by simp [flipCoord_same])
  rw [h1]
  decide

/-- The essential variable set of `BooleanFunction.orBool` is `Finset.univ`. -/
@[simp]
lemma essentialVars_orBool :
    essentialVars (orBool (ι := ι)) = Finset.univ := by
  ext i
  simp [isEssential_orBool]

/-- The finite disjunction `BooleanFunction.orBool` on $\iota$ has `Fintype.card ι` essential
variables. -/
@[simp]
lemma numEssentialVars_orBool :
    numEssentialVars (orBool (ι := ι)) = Fintype.card ι := by
  simp [numEssentialVars]

/-- The finite disjunction `BooleanFunction.orBool` is non-degenerate. -/
lemma isNonDegenerate_orBool :
    IsNonDegenerate (orBool (ι := ι)) :=
  fun i ↦ isEssential_orBool i

end FiniteEssential

/-! ### Subcube Embedding, Restriction, and Canonical Factorization -/

section SubcubeFactorization

variable {ι : Type*}

/-- Lift a Boolean function $g : (s \to \mathrm{Bool}) \to \mathrm{Bool}$ supported on a subset
$s \subseteq \iota$ to $(\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ by forgetting coordinates
outside $s$. -/
def embedSubcube (s : Finset ι) (g : (s → Bool) → Bool) (x : ι → Bool) : Bool :=
  g (fun j ↦ x j.val)

/-- Definitional unfolding of `BooleanFunction.embedSubcube`. -/
lemma embedSubcube_def (s : Finset ι) (g : (s → Bool) → Bool) :
    embedSubcube s g = fun x ↦ g (fun j ↦ x j.val) :=
  rfl

/-- Evaluation of `BooleanFunction.embedSubcube`. -/
@[simp, grind =]
lemma embedSubcube_apply (s : Finset ι) (g : (s → Bool) → Bool) (x : ι → Bool) :
    embedSubcube s g x = g (fun j ↦ x j.val) :=
  rfl

/-- Restrict a Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ to a subset
$s \subseteq \iota$ by setting coordinates outside $s$ to `false`. -/
def restrictSubcube [DecidableEq ι] (s : Finset ι) (f : (ι → Bool) → Bool) (y : s → Bool) : Bool :=
  f (fun i ↦ if h : i ∈ s then y ⟨i, h⟩ else false)

/-- Definitional unfolding of `BooleanFunction.restrictSubcube`. -/
lemma restrictSubcube_def [DecidableEq ι] (s : Finset ι) (f : (ι → Bool) → Bool) :
    restrictSubcube s f = fun y ↦ f (fun i ↦ if h : i ∈ s then y ⟨i, h⟩ else false) :=
  rfl

/-- Evaluation of `BooleanFunction.restrictSubcube`. -/
@[simp, grind =]
lemma restrictSubcube_apply [DecidableEq ι] (s : Finset ι) (f : (ι → Bool) → Bool) (y : s → Bool) :
    restrictSubcube s f y = f (fun i ↦ if h : i ∈ s then y ⟨i, h⟩ else false) :=
  rfl

/-- Restricting a lifted subcube function `embedSubcube s g` back to $s$ recovers $g$. -/
@[simp]
lemma restrictSubcube_embedSubcube [DecidableEq ι] (s : Finset ι) (g : (s → Bool) → Bool) :
    restrictSubcube s (embedSubcube s g) = g := by
  ext y
  simp only [restrictSubcube_apply, embedSubcube_apply]
  congr 1
  ext ⟨i, hi⟩
  simp [hi]

/-- Lifting Boolean functions from a subset $s \subseteq \iota$ via `embedSubcube s` is
injective. -/
lemma embedSubcube_injective (s : Finset ι) :
    Function.Injective (embedSubcube s) := by
  classical
  intro g₁ g₂ h
  have hr := congrArg (restrictSubcube s) h
  simpa using hr

/-- A variable $i \in \iota$ is essential for `embedSubcube s g` if and only if $i \in s$ and
$\langle i, h_i \rangle$ is essential for $g$. -/
lemma isEssential_embedSubcube_iff [DecidableEq ι] (s : Finset ι) (g : (s → Bool) → Bool) (i : ι) :
    IsEssential (embedSubcube s g) i ↔ ∃ hi : i ∈ s, IsEssential g ⟨i, hi⟩ := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases hi : i ∈ s
    · refine ⟨hi, fun j ↦ x j.val, ?_⟩
      simp only [embedSubcube_apply] at hx
      convert hx using 2
      ext ⟨k, hk⟩
      by_cases hki : k = i
      · subst hki
        simp [flipCoord_same]
      · have hne : (⟨k, hk⟩ : s) ≠ ⟨i, hi⟩ := fun h ↦ hki (congrArg Subtype.val h)
        rw [flipCoord_of_ne _ hne, flipCoord_of_ne _ hki]
    · exfalso
      simp only [embedSubcube_apply] at hx
      apply hx
      congr 1
      ext ⟨k, hk⟩
      have hki : k ≠ i := fun hki ↦ hi (hki ▸ hk)
      rw [flipCoord_of_ne _ hki]
  · rintro ⟨hi, y, hy⟩
    refine ⟨fun k ↦ if hk : k ∈ s then y ⟨k, hk⟩ else false, ?_⟩
    simp only [embedSubcube_apply]
    convert hy using 2
    · ext ⟨k, hk⟩
      simp [hk]
    · ext ⟨k, hk⟩
      by_cases hki : k = i
      · subst hki
        simp [hk, flipCoord_same]
      · have hne : (⟨k, hk⟩ : s) ≠ ⟨i, hi⟩ := fun h ↦ hki (congrArg Subtype.val h)
        rw [flipCoord_of_ne _ hne, flipCoord_of_ne _ hki]
        simp [hk]

/-- The essential variables of `embedSubcube s g` are the image of `essentialVars g` in $\iota$. -/
lemma essentialVars_embedSubcube [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (g : (s → Bool) → Bool) :
    essentialVars (embedSubcube s g) =
      (essentialVars g).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext i
  simp [isEssential_embedSubcube_iff]

/-- Lifting $g : (s \to \mathrm{Bool}) \to \mathrm{Bool}$ via `embedSubcube s` preserves the
number of essential variables. -/
@[simp]
lemma numEssentialVars_embedSubcube [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (g : (s → Bool) → Bool) :
    numEssentialVars (embedSubcube s g) = numEssentialVars g := by
  simp [numEssentialVars, essentialVars_embedSubcube]

/-- `embedSubcube s g` is non-degenerate on $\iota$ if and only if $s = \mathrm{univ}$ and $g$
is non-degenerate on $s$. -/
lemma isNonDegenerate_embedSubcube_iff [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (g : (s → Bool) → Bool) :
    IsNonDegenerate (embedSubcube s g) ↔ s = Finset.univ ∧ IsNonDegenerate g := by
  constructor
  · intro h
    have hs : s = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨hi, _⟩ := (isEssential_embedSubcube_iff s g i).mp (h i)
      exact hi
    refine ⟨hs, fun ⟨i, hi⟩ ↦ ?_⟩
    obtain ⟨_, hg⟩ := (isEssential_embedSubcube_iff s g i).mp (h i)
    exact hg
  · rintro ⟨rfl, hg⟩ i
    exact (isEssential_embedSubcube_iff Finset.univ g i).mpr
      ⟨Finset.mem_univ i, hg ⟨i, Finset.mem_univ i⟩⟩

/-- If `essentialVars f ⊆ s`, then $f$ is recovered identically from `restrictSubcube s f` via
`embedSubcube s`. -/
theorem embedSubcube_restrictSubcube_of_essentialVars_subset [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {s : Finset ι} (hs : essentialVars f ⊆ s) :
    embedSubcube s (restrictSubcube s f) = f := by
  ext x
  simp only [embedSubcube_apply, restrictSubcube_apply]
  refine eq_of_eq_on_essential fun i hi ↦ ?_
  have his : i ∈ s := hs (mem_essentialVars_iff.mpr hi)
  simp [his]

/-- **Canonical Non-Degenerate Factorization**: Every Boolean function
$f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ factors uniquely as
$f = \mathrm{embedSubcube}(\mathrm{essentialVars}(f), g)$ for a non-degenerate Boolean
function $g : (\mathrm{essentialVars}(f) \to \mathrm{Bool}) \to \mathrm{Bool}$. -/
theorem existsUnique_nonDegenerate_factorization [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    ∃! g : (essentialVars f → Bool) → Bool,
      IsNonDegenerate g ∧ embedSubcube (essentialVars f) g = f := by
  refine ⟨restrictSubcube (essentialVars f) f, ⟨?_, ?_⟩, ?_⟩
  · intro ⟨i, hi⟩
    have hf : embedSubcube (essentialVars f) (restrictSubcube (essentialVars f) f) = f :=
      embedSubcube_restrictSubcube_of_essentialVars_subset subset_rfl
    have hess :
        IsEssential (embedSubcube (essentialVars f) (restrictSubcube (essentialVars f) f)) i := by
      rw [hf]
      exact mem_essentialVars_iff.mp hi
    obtain ⟨_, hg⟩ := (isEssential_embedSubcube_iff (essentialVars f)
      (restrictSubcube (essentialVars f) f) i).mp hess
    exact hg
  · exact embedSubcube_restrictSubcube_of_essentialVars_subset subset_rfl
  · rintro g ⟨_, hg_eq⟩
    exact embedSubcube_injective (essentialVars f) (hg_eq.trans
      (embedSubcube_restrictSubcube_of_essentialVars_subset subset_rfl).symm)

/-! ### Variable Relabeling and Exact Binomial Stratum Counts -/

/-- Relabel the input coordinates of a Boolean function $f : (\iota \to \mathrm{Bool}) \to
\mathrm{Bool}$ along an equivalence $e : \kappa \simeq \iota$. -/
def relabelVars {κ : Type*} (e : κ ≃ ι) (f : (ι → Bool) → Bool) (y : κ → Bool) : Bool :=
  f (fun i ↦ y (e.symm i))

/-- Definitional unfolding of `BooleanFunction.relabelVars`. -/
lemma relabelVars_def {κ : Type*} (e : κ ≃ ι) (f : (ι → Bool) → Bool) :
    relabelVars e f = fun y ↦ f (fun i ↦ y (e.symm i)) :=
  rfl

/-- Equivalence between Boolean functions on $\iota$ and Boolean functions on $\kappa$ induced
by a variable bijection $e : \kappa \simeq \iota$. -/
def relabelVarsEquiv {κ : Type*} (e : κ ≃ ι) :
    ((ι → Bool) → Bool) ≃ ((κ → Bool) → Bool) where
  toFun := relabelVars e
  invFun := relabelVars e.symm
  left_inv f := by
    ext x
    simp [relabelVars]
  right_inv g := by
    ext y
    simp [relabelVars]

/-- Definitional unfolding of `BooleanFunction.relabelVarsEquiv`. -/
lemma relabelVarsEquiv_def {κ : Type*} (e : κ ≃ ι) :
    (relabelVarsEquiv e : ((ι → Bool) → Bool) → ((κ → Bool) → Bool)) = relabelVars e :=
  rfl

/-- Forward evaluation of `BooleanFunction.relabelVarsEquiv`. -/
@[simp, grind =]
lemma relabelVarsEquiv_apply {κ : Type*} (e : κ ≃ ι) (f : (ι → Bool) → Bool) (y : κ → Bool) :
    relabelVarsEquiv e f y = f (fun i ↦ y (e.symm i)) :=
  rfl

/-- Inverse evaluation of `BooleanFunction.relabelVarsEquiv`. -/
@[simp, grind =]
lemma relabelVarsEquiv_symm_apply {κ : Type*} (e : κ ≃ ι) (g : (κ → Bool) → Bool) (x : ι → Bool) :
    (relabelVarsEquiv e).symm g x = g (fun j ↦ x (e j)) :=
  rfl

/-- A coordinate $j \in \kappa$ is essential for `relabelVars e f` if and only if $e(j)$ is
essential for $f$. -/
lemma isEssential_relabelVars_iff {κ : Type*} [DecidableEq κ] [DecidableEq ι] (e : κ ≃ ι)
    (f : (ι → Bool) → Bool) (j : κ) :
    IsEssential (relabelVars e f) j ↔ IsEssential f (e j) := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun i ↦ y (e.symm i), ?_⟩
    simp only [relabelVars] at hy
    convert hy using 2
    ext i
    by_cases h : i = e j
    · subst h
      simp [flipCoord_same]
    · have hne : e.symm i ≠ j := fun h' ↦ h (by rw [← h', e.apply_symm_apply])
      rw [flipCoord_of_ne _ h, flipCoord_of_ne _ hne]
  · rintro ⟨x, hx⟩
    refine ⟨fun k ↦ x (e k), ?_⟩
    simp only [relabelVars]
    convert hx using 2
    · ext i
      simp
    · ext i
      by_cases h : i = e j
      · subst h
        simp [flipCoord_same]
      · have hne : e.symm i ≠ j := fun h' ↦ h (by rw [← h', e.apply_symm_apply])
        rw [flipCoord_of_ne _ h, flipCoord_of_ne _ hne]
        simp

/-- Relabeling variables along $e : \kappa \simeq \iota$ preserves the number of essential
variables. -/
@[simp]
lemma numEssentialVars_relabelVars {κ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (e : κ ≃ ι) (f : (ι → Bool) → Bool) :
    numEssentialVars (relabelVars e f) = numEssentialVars f := by
  simp only [numEssentialVars, essentialVars]
  refine Finset.card_bij (fun j _ ↦ e j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (isEssential_relabelVars_iff e f j).mp hj
  · intro j₁ _ j₂ _ h
    exact e.injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isEssential_relabelVars_iff e f (e.symm i)).mpr (by simpa using hi)

/-- Relabeling variables along $e : \kappa \simeq \iota$ preserves non-degeneracy. -/
lemma isNonDegenerate_relabelVars_iff {κ : Type*} [DecidableEq κ] [DecidableEq ι] (e : κ ≃ ι)
    (f : (ι → Bool) → Bool) :
    IsNonDegenerate (relabelVars e f) ↔ IsNonDegenerate f := by
  constructor
  · intro h i
    have hi := (isEssential_relabelVars_iff e f (e.symm i)).mp (h (e.symm i))
    simpa using hi
  · intro h j
    exact (isEssential_relabelVars_iff e f j).mpr (h (e j))

/-- Any two finite variable types in bijection have the same number of non-degenerate Boolean
functions. -/
theorem card_nonDegenerate_congr {κ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (e : κ ≃ ι) :
    Fintype.card {g : (κ → Bool) → Bool // IsNonDegenerate g} =
      Fintype.card {f : (ι → Bool) → Bool // IsNonDegenerate f} := by
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨g, hg⟩ ↦ ⟨(relabelVarsEquiv e).symm g,
        (isNonDegenerate_relabelVars_iff e.symm g).mpr hg⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨relabelVarsEquiv e f,
        (isNonDegenerate_relabelVars_iff e f).mpr hf⟩
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext ((relabelVarsEquiv e).apply_symm_apply g)
      right_inv := fun ⟨f, _⟩ ↦ Subtype.ext ((relabelVarsEquiv e).symm_apply_apply f) }

/-- The number of Boolean functions $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ whose
exact essential variable set equals $s \subseteq \iota$ equals the number of non-degenerate
Boolean functions on $\mathrm{Fin}\,|s|$. -/
theorem card_essentialVars_eq [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    (Finset.univ.filter (fun f : (ι → Bool) → Bool ↦ essentialVars f = s)).card =
      Fintype.card {g : (Fin s.card → Bool) → Bool // IsNonDegenerate g} := by
  have h1 : (Finset.univ.filter (fun f : (ι → Bool) → Bool ↦ essentialVars f = s)).card =
      Fintype.card {g : (s → Bool) → Bool // IsNonDegenerate g} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨f, hf⟩ ↦ ⟨restrictSubcube s f, ?_⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨embedSubcube s g, ?_⟩
        left_inv := fun ⟨f, hf⟩ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          exact Subtype.ext (embedSubcube_restrictSubcube_of_essentialVars_subset hf.le)
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (restrictSubcube_embedSubcube s g) }
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      intro ⟨i, hi⟩
      have hess : IsEssential (embedSubcube s (restrictSubcube s f)) i := by
        rw [embedSubcube_restrictSubcube_of_essentialVars_subset hf.le, ← mem_essentialVars_iff, hf]
        exact hi
      obtain ⟨_, hg⟩ := (isEssential_embedSubcube_iff s (restrictSubcube s f) i).mp hess
      exact hg
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext i
      rw [mem_essentialVars_iff, isEssential_embedSubcube_iff]
      exact ⟨fun ⟨hi, _⟩ ↦ hi, fun hi ↦ ⟨hi, hg ⟨i, hi⟩⟩⟩
  rw [h1]
  exact card_nonDegenerate_congr s.equivFin

/-- The number of $n$-input Boolean functions with exactly $m$ essential variables equals
$\binom{n}{m}$ times the number of non-degenerate $m$-input Boolean functions. -/
theorem card_numEssentialVars_eq_choose_mul (n m : ℕ) :
    (Finset.univ.filter (fun f : (Fin n → Bool) → Bool ↦ numEssentialVars f = m)).card =
      Nat.choose n m * Fintype.card {g : (Fin m → Bool) → Bool // IsNonDegenerate g} := by
  have hpart : Finset.univ.filter (fun f : (Fin n → Bool) → Bool ↦ numEssentialVars f = m) =
      (Finset.univ.powersetCard m).biUnion
        (fun s ↦ Finset.univ.filter (fun f : (Fin n → Bool) → Bool ↦ essentialVars f = s)) := by
    ext f
    simp [numEssentialVars, eq_comm]
  rw [hpart, Finset.card_biUnion]
  · simp_rw [card_essentialVars_eq]
    rw [Finset.sum_congr rfl (fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2])]
    simp [Finset.card_powersetCard]
  · intro s₁ _ s₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro f hf₁ hf₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
    exact hne (hf₁.symm.trans hf₂)

end SubcubeFactorization

end BooleanFunction
