/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import Mathlib.Data.ENat.Lattice

/-!
# Total Conditional Kolmogorov Complexity, Optimal Machines, and Step-Time Enumeration

This module develops machine-relative plain Kolmogorov complexity in `ℕ∞`, total programs and
total conditional Kolmogorov complexity, optimality of plain and total universal machines,
bounded-step runtime minimization for Kleene codes, lexicographic ordering on fixed-length binary
words, and prefix-filtered free program lists under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.plainComplexityCondOn`, `PaperLib.Computability.plainComplexityOn`,
  `PaperLib.Computability.plainComplexityNatOn`: machine-relative conditional, unconditional, and
  natural-number plain Kolmogorov complexity in `ℕ∞` (taking `⊤` when no program halts with the
  target output).
- `PaperLib.Computability.IsTotalProgram`, `PaperLib.Computability.totalComplexityCondOn`,
  `PaperLib.Computability.totalComplexityOn`, `PaperLib.Computability.totalComplexityNatOn`,
  `PaperLib.Computability.totalComplexityCond`, `PaperLib.Computability.totalComplexity`,
  `PaperLib.Computability.totalComplexityNat`: total programs and machine-relative / universal total
  Kolmogorov complexity in `ℕ∞`.
- `PaperLib.Computability.IsOptimalPlainMachine`, `PaperLib.Computability.IsTotalOptimalMachine`:
  optimality predicates for plain and total universal machines.
- `PaperLib.Computability.codeStepTime`, `PaperLib.Computability.freeProgs`: minimal halting
  step-time for Kleene codes via `Nat.rfind` over `Computability.evalPlainStep` and
  primitive-recursive prefix-filtered free program enumerations.

## Main results

- `PaperLib.Computability.plainComplexityCondOn_univPlainMachine`,
  `PaperLib.Computability.card_plainComplexityCondOn_lt`,
  `PaperLib.Computability.exists_length_eq_and_le_plainComplexityCondOn`: agreement with
  `Computability.plainComplexityCond` on `Computability.univPlainMachine`, unconditional sublevel
  counting bounds `≤ 2 ^ r - 1`, and existence of incompressible words of every length.
- `PaperLib.Computability.isOptimalPlainMachine_univPlainMachine`,
  `PaperLib.Computability.isTotalOptimalMachine_univPlainMachine`,
  `PaperLib.Computability.asymptoticEq_plainComplexityCondOn_of_isOptimalPlainMachine`,
  `PaperLib.Computability.asymptoticEq_totalComplexityCondOn_of_isTotalOptimalMachine`:
  prefix-adjunction optimality criteria, optimality of `Computability.univPlainMachine`, and
  finite-constant invariance of optimal machines.
- `PaperLib.Computability.totalComplexityCond_lt_top`,
  `PaperLib.Computability.totalComplexityCond_le_totalComplexityCondOn`,
  `PaperLib.Computability.totalComplexityCond_map_le`,
  `PaperLib.Computability.plainComplexityCond_le_totalComplexityCond`: finiteness, machine
  invariance, computable-map monotonicity, and comparison with plain complexity.
- `PaperLib.Computability.partrec_codeStepTime`, `PaperLib.Computability.mem_codeStepTime_iff`,
  `PaperLib.Computability.wordsOfLength_pairwise_lex`, `PaperLib.Computability.primrec_freeProgs`,
  `PaperLib.Computability.length_freeProgs`: partial recursiveness and minimality of
  `codeStepTime`, strict lexicographic ordering on `Computability.wordsOfLength`, and cardinality
  of `freeProgs`.

## References

- A. Shen, V. A. Uspensky, and N. Vereshchagin, *Kolmogorov Complexity and Algorithmic Randomness*,
  Mathematical Surveys and Monographs 220, American Mathematical Society, 2017,
  doi:10.1090/surv/220.
- M. Li and P. M. B. Vitányi, *An Introduction to Kolmogorov Complexity and Its Applications*,
  4th ed., Springer, 2019, ISBN 978-3-030-11297-4.
- R. G. Downey and D. R. Hirschfeldt, *Algorithmic Randomness and Complexity*, Springer, 2010,
  ISBN 978-0-387-95567-4.
* Nikolay Vereshchagin, *On information content in certain objects*, arXiv:2307.04530 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Computability Encodable Denumerable Computable

namespace Computability

section MachineRelativePlainENat

/-- Machine-relative conditional plain Kolmogorov complexity $C_F(x \mid y)$ in `ℕ∞`, defined as
the infimum of program lengths `p.length` over all binary programs `p` with `x ∈ F p y` (taking
value `⊤` when no such program exists). -/
@[expose] noncomputable def plainComplexityCondOn (F : List Bool → List Bool →. List Bool)
    (x y : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : x ∈ F p y), (p.length : ℕ∞)

/-- Definitional characterization of `PaperLib.Computability.plainComplexityCondOn`. -/
lemma plainComplexityCondOn_def (F : List Bool → List Bool →. List Bool) (x y : List Bool) :
    plainComplexityCondOn F x y = ⨅ (p : List Bool) (_ : x ∈ F p y), (p.length : ℕ∞) := rfl

/-- Machine-relative unconditional plain Kolmogorov complexity $C_F(x) := C_F(x \mid \varepsilon)$
in `ℕ∞`. -/
@[expose] noncomputable def plainComplexityOn (F : List Bool → List Bool →. List Bool)
    (x : List Bool) : ℕ∞ :=
  plainComplexityCondOn F x []

/-- Definitional characterization of `PaperLib.Computability.plainComplexityOn`. -/
lemma plainComplexityOn_def (F : List Bool → List Bool →. List Bool) (x : List Bool) :
    plainComplexityOn F x = plainComplexityCondOn F x [] := rfl

/-- Machine-relative plain Kolmogorov complexity $C_F(n) := C_F(0^n)$ of `n : ℕ` in `ℕ∞` via
`Computability.natAsString`. -/
@[expose] noncomputable def plainComplexityNatOn (F : List Bool → List Bool →. List Bool)
    (n : ℕ) : ℕ∞ :=
  plainComplexityOn F (natAsString n)

/-- Definitional characterization of `PaperLib.Computability.plainComplexityNatOn`. -/
lemma plainComplexityNatOn_def (F : List Bool → List Bool →. List Bool) (n : ℕ) :
    plainComplexityNatOn F n = plainComplexityOn F (natAsString n) := rfl

/-- Conditioning on `[]` in `PaperLib.Computability.plainComplexityCondOn` recovers
`PaperLib.Computability.plainComplexityOn`. -/
@[simp, grind =] lemma plainComplexityCondOn_nil (F : List Bool → List Bool →. List Bool)
    (x : List Bool) :
    plainComplexityCondOn F x [] = plainComplexityOn F x := rfl

/-- Minimality of `PaperLib.Computability.plainComplexityCondOn`: whenever `x ∈ F p y`,
`plainComplexityCondOn F x y ≤ p.length`. -/
lemma plainComplexityCondOn_le {F : List Bool → List Bool →. List Bool} {x y p : List Bool}
    (h : x ∈ F p y) :
    plainComplexityCondOn F x y ≤ p.length :=
  iInf₂_le p h

/-- Minimality of `PaperLib.Computability.plainComplexityOn`: whenever `x ∈ F p []`,
`plainComplexityOn F x ≤ p.length`. -/
lemma plainComplexityOn_le {F : List Bool → List Bool →. List Bool} {x p : List Bool}
    (h : x ∈ F p []) :
    plainComplexityOn F x ≤ p.length :=
  plainComplexityCondOn_le h

/-- Strict upper bound characterization of `PaperLib.Computability.plainComplexityCondOn` in `ℕ∞`:
`plainComplexityCondOn F x y < r` if and only if some program `p` satisfies
`(p.length : ℕ∞) < r` and `x ∈ F p y`. -/
lemma plainComplexityCondOn_lt_iff {F : List Bool → List Bool →. List Bool}
    {x y : List Bool} {r : ℕ∞} :
    plainComplexityCondOn F x y < r ↔ ∃ p : List Bool, (p.length : ℕ∞) < r ∧ x ∈ F p y := by
  simp only [plainComplexityCondOn, iInf_lt_iff, exists_prop]
  exact ⟨fun ⟨p, hp, hlen⟩ ↦ ⟨p, hlen, hp⟩, fun ⟨p, hlen, hp⟩ ↦ ⟨p, hp, hlen⟩⟩

/-- Strict upper bound characterization of `PaperLib.Computability.plainComplexityOn` in `ℕ∞`:
`plainComplexityOn F x < r` if and only if some program `p` satisfies `(p.length : ℕ∞) < r` and
`x ∈ F p []`. -/
lemma plainComplexityOn_lt_iff {F : List Bool → List Bool →. List Bool}
    {x : List Bool} {r : ℕ∞} :
    plainComplexityOn F x < r ↔ ∃ p : List Bool, (p.length : ℕ∞) < r ∧ x ∈ F p [] :=
  plainComplexityCondOn_lt_iff

/-- `PaperLib.Computability.plainComplexityCondOn F x y < ⊤` holds if and only if some program `p`
produces `x` from `y` on `F`. -/
lemma plainComplexityCondOn_lt_top_iff {F : List Bool → List Bool →. List Bool}
    {x y : List Bool} :
    plainComplexityCondOn F x y < ⊤ ↔ ∃ p : List Bool, x ∈ F p y := by
  simp [plainComplexityCondOn_lt_iff]

/-- `PaperLib.Computability.plainComplexityCondOn F x y = ⊤` holds if and only if no program `p`
produces `x` from `y` on `F`. -/
lemma plainComplexityCondOn_eq_top_iff {F : List Bool → List Bool →. List Bool}
    {x y : List Bool} :
    plainComplexityCondOn F x y = ⊤ ↔ ∀ p : List Bool, x ∉ F p y := by
  rw [← not_lt_top_iff, plainComplexityCondOn_lt_top_iff]
  push Not
  rfl

/-- Attainment of `PaperLib.Computability.plainComplexityCondOn`: whenever
`plainComplexityCondOn F x y < ⊤`, there exists a minimal program `p` with
`(p.length : ℕ∞) = plainComplexityCondOn F x y` and `x ∈ F p y`. -/
lemma exists_prog_plainComplexityCondOn {F : List Bool → List Bool →. List Bool}
    {x y : List Bool} (h : plainComplexityCondOn F x y < ⊤) :
    ∃ p : List Bool, (p.length : ℕ∞) = plainComplexityCondOn F x y ∧ x ∈ F p y := by
  classical
  obtain ⟨q, hq⟩ := plainComplexityCondOn_lt_top_iff.mp h
  have hex : ∃ n : ℕ, ∃ p : List Bool, p.length = n ∧ x ∈ F p y := ⟨q.length, q, rfl, hq⟩
  obtain ⟨p, hlen, hp⟩ := Nat.find_spec hex
  refine ⟨p, le_antisymm ?_ (plainComplexityCondOn_le hp), hp⟩
  refine le_iInf₂ fun p' hp' ↦ ?_
  rw [hlen, Nat.cast_le]
  exact Nat.find_min' hex ⟨p', rfl, hp'⟩

/-- Attainment of `PaperLib.Computability.plainComplexityOn`: whenever `plainComplexityOn F x < ⊤`,
there exists a minimal program `p` with `(p.length : ℕ∞) = plainComplexityOn F x` and
`x ∈ F p []`. -/
lemma exists_prog_plainComplexityOn {F : List Bool → List Bool →. List Bool}
    {x : List Bool} (h : plainComplexityOn F x < ⊤) :
    ∃ p : List Bool, (p.length : ℕ∞) = plainComplexityOn F x ∧ x ∈ F p [] :=
  exists_prog_plainComplexityCondOn h

/-- Non-strict natural-number upper bound characterization of
`PaperLib.Computability.plainComplexityCondOn`:
`plainComplexityCondOn F x y ≤ n` if and only if some program `p` of length at most `n` satisfies
`x ∈ F p y`. -/
lemma plainComplexityCondOn_le_iff {F : List Bool → List Bool →. List Bool}
    {x y : List Bool} {n : ℕ} :
    plainComplexityCondOn F x y ≤ n ↔ ∃ p : List Bool, p.length ≤ n ∧ x ∈ F p y := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hlen, hp⟩ ↦
    (plainComplexityCondOn_le hp).trans (Nat.cast_le.mpr hlen)⟩
  obtain ⟨p, hlen, hp⟩ := exists_prog_plainComplexityCondOn (h.trans_lt (ENat.natCast_lt_top n))
  exact ⟨p, Nat.cast_le.mp (hlen.trans_le h), hp⟩

/-- Non-strict natural-number upper bound characterization of
`PaperLib.Computability.plainComplexityOn`:
`plainComplexityOn F x ≤ n` if and only if some program `p` of length at most `n` satisfies
`x ∈ F p []`. -/
lemma plainComplexityOn_le_iff {F : List Bool → List Bool →. List Bool}
    {x : List Bool} {n : ℕ} :
    plainComplexityOn F x ≤ n ↔ ∃ p : List Bool, p.length ≤ n ∧ x ∈ F p [] :=
  plainComplexityCondOn_le_iff

/-- Evaluating `PaperLib.Computability.plainComplexityCondOn` on `Computability.univPlainMachine`
recovers `Computability.plainComplexityCond` coerced into `ℕ∞`. -/
@[simp, grind =]
theorem plainComplexityCondOn_univPlainMachine (x y : List Bool) :
    plainComplexityCondOn univPlainMachine x y = plainComplexityCond x y := by
  obtain ⟨p, hlen, hp⟩ := exists_prog_plainComplexityCond x y
  refine le_antisymm ?_ ?_
  · exact (plainComplexityCondOn_le hp).trans_eq (by rw [hlen])
  · exact le_iInf₂ fun q hq ↦ Nat.cast_le.mpr (plainComplexityCond_le hq)

/-- Evaluating `PaperLib.Computability.plainComplexityOn` on `Computability.univPlainMachine`
recovers `Computability.plainComplexity` coerced into `ℕ∞`. -/
@[simp, grind =]
theorem plainComplexityOn_univPlainMachine (x : List Bool) :
    plainComplexityOn univPlainMachine x = plainComplexity x :=
  plainComplexityCondOn_univPlainMachine x []

/-- Evaluating `PaperLib.Computability.plainComplexityNatOn` on `Computability.univPlainMachine`
recovers `Computability.plainComplexityNat` coerced into `ℕ∞`. -/
@[simp, grind =]
theorem plainComplexityNatOn_univPlainMachine (n : ℕ) :
    plainComplexityNatOn univPlainMachine n = plainComplexityNat n :=
  plainComplexityOn_univPlainMachine (natAsString n)

private noncomputable def witnessProgLt (F : List Bool → List Bool →. List Bool)
    (y : List Bool) (r : ℕ)
    (x : {x : List Bool | plainComplexityCondOn F x y < r}) :
    {σ : List Bool | σ.length < r} :=
  let h : ∃ p : List Bool, (p.length : ℕ∞) < r ∧ x.val ∈ F p y :=
    plainComplexityCondOn_lt_iff.mp x.property
  ⟨Classical.choose h, by
    rw [Set.mem_ofPred_eq]
    exact Nat.cast_lt.mp (Classical.choose_spec h).1⟩

private lemma witnessProgLt_injective (F : List Bool → List Bool →. List Bool)
    (y : List Bool) (r : ℕ) :
    Function.Injective (witnessProgLt F y r) := by
  intro x₁ x₂ h
  have h₁ := (Classical.choose_spec (plainComplexityCondOn_lt_iff.mp x₁.property)).2
  have h₂ := (Classical.choose_spec (plainComplexityCondOn_lt_iff.mp x₂.property)).2
  have heq : Classical.choose (plainComplexityCondOn_lt_iff.mp x₁.property) =
      Classical.choose (plainComplexityCondOn_lt_iff.mp x₂.property) :=
    Subtype.ext_iff.mp h
  rw [heq] at h₁
  exact Subtype.ext (Part.mem_unique h₁ h₂)

/-- For every partial machine `F : List Bool → List Bool →. List Bool`, auxiliary word `y`, and
bound `r : ℕ`, the strict sublevel set `{x : List Bool | plainComplexityCondOn F x y < r}` is
finite. -/
theorem finite_plainComplexityCondOn_lt (F : List Bool → List Bool →. List Bool)
    (y : List Bool) (r : ℕ) :
    {x : List Bool | plainComplexityCondOn F x y < r}.Finite := by
  have : Finite {σ : List Bool | σ.length < r} := (finite_length_lt r).to_subtype
  exact Set.finite_coe_iff.mp
    (Finite.of_injective (witnessProgLt F y r) (witnessProgLt_injective F y r))

/-- For every partial machine `F : List Bool → List Bool →. List Bool` and bound `r : ℕ`, the
unconditional strict sublevel set `{x : List Bool | plainComplexityOn F x < r}` is finite. -/
theorem finite_plainComplexityOn_lt (F : List Bool → List Bool →. List Bool) (r : ℕ) :
    {x : List Bool | plainComplexityOn F x < r}.Finite :=
  finite_plainComplexityCondOn_lt F [] r

/-- For every partial machine `F : List Bool → List Bool →. List Bool`, auxiliary word `y`, and
bound `r : ℕ`, the strict sublevel set `{x : List Bool | plainComplexityCondOn F x y < r}` has
`Nat.card` at most `2 ^ r - 1` (with `2 ^ 0 - 1 = 0` at `r = 0`). -/
theorem card_plainComplexityCondOn_lt (F : List Bool → List Bool →. List Bool)
    (y : List Bool) (r : ℕ) :
    Nat.card {x : List Bool | plainComplexityCondOn F x y < r} ≤ 2 ^ r - 1 := by
  have : Finite {σ : List Bool | σ.length < r} := (finite_length_lt r).to_subtype
  exact (Nat.card_le_card_of_injective (witnessProgLt F y r)
    (witnessProgLt_injective F y r)).trans_eq (natCard_length_lt r)

/-- For every partial machine `F : List Bool → List Bool →. List Bool` and bound `r : ℕ`, the
unconditional strict sublevel set `{x : List Bool | plainComplexityOn F x < r}` has `Nat.card`
at most `2 ^ r - 1`. -/
theorem card_plainComplexityOn_lt (F : List Bool → List Bool →. List Bool) (r : ℕ) :
    Nat.card {x : List Bool | plainComplexityOn F x < r} ≤ 2 ^ r - 1 :=
  card_plainComplexityCondOn_lt F [] r

/-- Existence of conditionally incompressible binary words of every length for any partial machine:
for every `F : List Bool → List Bool →. List Bool`, `n : ℕ`, and `y : List Bool`, there exists
`x : List Bool` with `x.length = n` and `(n : ℕ∞) ≤ plainComplexityCondOn F x y`. -/
theorem exists_length_eq_and_le_plainComplexityCondOn
    (F : List Bool → List Bool →. List Bool) (n : ℕ) (y : List Bool) :
    ∃ x : List Bool, x.length = n ∧ (n : ℕ∞) ≤ plainComplexityCondOn F x y := by
  by_contra h
  have hlt : ∀ x : List Bool, x.length = n → plainComplexityCondOn F x y < n :=
    fun x hx ↦ lt_of_not_ge fun hge ↦ h ⟨x, hx, hge⟩
  have : Finite {x : List Bool | plainComplexityCondOn F x y < n} :=
    (finite_plainComplexityCondOn_lt F y n).to_subtype
  let f : {x : List Bool // x ∈ stringsOfLength n} →
      {x : List Bool | plainComplexityCondOn F x y < n} :=
    fun x ↦ ⟨x.val, hlt x.val (mem_stringsOfLength.mp x.property)⟩
  have hinj : Function.Injective f := by
    intro x₁ x₂ hxy
    have hval : (f x₁).val = (f x₂).val := congrArg Subtype.val hxy
    exact Subtype.ext hval
  have hle : Nat.card {x : List Bool // x ∈ stringsOfLength n} ≤ 2 ^ n - 1 :=
    (Nat.card_le_card_of_injective f hinj).trans (card_plainComplexityCondOn_lt F y n)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_stringsOfLength] at hle
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

/-- Existence of unconditionally incompressible binary words of every length for any partial
machine `F`: for every `n : ℕ`, some word `x` of length `n` satisfies
`(n : ℕ∞) ≤ plainComplexityOn F x`. -/
theorem exists_length_eq_and_le_plainComplexityOn
    (F : List Bool → List Bool →. List Bool) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ (n : ℕ∞) ≤ plainComplexityOn F x :=
  exists_length_eq_and_le_plainComplexityCondOn F n []

end MachineRelativePlainENat

section TotalComplexityAndOptimalMachines

/-- A binary program `p : List Bool` is *total* on a machine
`F : List Bool → List Bool →. List Bool` if `(F p y).Dom` holds for every auxiliary input
`y : List Bool`. -/
@[expose] def IsTotalProgram (F : List Bool → List Bool →. List Bool) (p : List Bool) : Prop :=
  ∀ y : List Bool, (F p y).Dom

/-- Definitional characterization of `PaperLib.Computability.IsTotalProgram`. -/
lemma isTotalProgram_def (F : List Bool → List Bool →. List Bool) (p : List Bool) :
    IsTotalProgram F p = (∀ y : List Bool, (F p y).Dom) := rfl

/-- Logical characterization of `PaperLib.Computability.IsTotalProgram`. -/
lemma isTotalProgram_iff {F : List Bool → List Bool →. List Bool} {p : List Bool} :
    IsTotalProgram F p ↔ ∀ y : List Bool, (F p y).Dom := Iff.rfl

/-- A total program halts on every auxiliary input. -/
lemma IsTotalProgram.dom {F : List Bool → List Bool →. List Bool} {p : List Bool}
    (hp : IsTotalProgram F p) (y : List Bool) : (F p y).Dom :=
  hp y

/-- Every binary program `p` is total on the first-projection machine `(p, y) ↦ Part.some p`. -/
lemma isTotalProgram_fst (p : List Bool) :
    IsTotalProgram (fun q _ ↦ Part.some q) p :=
  fun _ ↦ trivial

/-- Machine-relative total conditional Kolmogorov complexity $CT_F(x \mid y)$ in `ℕ∞`, defined as
the infimum of program lengths `p.length` over all total programs `p` on `F` outputting `x` on
auxiliary input `y`. -/
@[expose] noncomputable def totalComplexityCondOn (F : List Bool → List Bool →. List Bool)
    (x y : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : x ∈ F p y ∧ IsTotalProgram F p), (p.length : ℕ∞)

/-- Definitional characterization of `PaperLib.Computability.totalComplexityCondOn`. -/
lemma totalComplexityCondOn_def (F : List Bool → List Bool →. List Bool) (x y : List Bool) :
    totalComplexityCondOn F x y =
      ⨅ (p : List Bool) (_ : x ∈ F p y ∧ IsTotalProgram F p), (p.length : ℕ∞) := rfl

/-- Machine-relative total unconditional Kolmogorov complexity
$CT_F(x) := CT_F(x \mid \varepsilon)$ in `ℕ∞`. -/
@[expose] noncomputable def totalComplexityOn (F : List Bool → List Bool →. List Bool)
    (x : List Bool) : ℕ∞ :=
  totalComplexityCondOn F x []

/-- Definitional characterization of `PaperLib.Computability.totalComplexityOn`. -/
lemma totalComplexityOn_def (F : List Bool → List Bool →. List Bool) (x : List Bool) :
    totalComplexityOn F x = totalComplexityCondOn F x [] := rfl

/-- Machine-relative total Kolmogorov complexity $CT_F(n) := CT_F(0^n)$ of `n : ℕ` in `ℕ∞` via
`Computability.natAsString`. -/
@[expose] noncomputable def totalComplexityNatOn (F : List Bool → List Bool →. List Bool)
    (n : ℕ) : ℕ∞ :=
  totalComplexityOn F (natAsString n)

/-- Definitional characterization of `PaperLib.Computability.totalComplexityNatOn`. -/
lemma totalComplexityNatOn_def (F : List Bool → List Bool →. List Bool) (n : ℕ) :
    totalComplexityNatOn F n = totalComplexityOn F (natAsString n) := rfl

/-- Conditioning on `[]` in `PaperLib.Computability.totalComplexityCondOn` recovers
`PaperLib.Computability.totalComplexityOn`. -/
@[simp, grind =] lemma totalComplexityCondOn_nil (F : List Bool → List Bool →. List Bool)
    (x : List Bool) :
    totalComplexityCondOn F x [] = totalComplexityOn F x := rfl

/-- Minimality of `PaperLib.Computability.totalComplexityCondOn`: whenever `x ∈ F p y` and
`IsTotalProgram F p`, `totalComplexityCondOn F x y ≤ p.length`. -/
lemma totalComplexityCondOn_le {F : List Bool → List Bool →. List Bool} {x y p : List Bool}
    (hx : x ∈ F p y) (htot : IsTotalProgram F p) :
    totalComplexityCondOn F x y ≤ p.length :=
  iInf₂_le p ⟨hx, htot⟩

/-- Minimality of `PaperLib.Computability.totalComplexityOn`: whenever `x ∈ F p []` and
`IsTotalProgram F p`, `totalComplexityOn F x ≤ p.length`. -/
lemma totalComplexityOn_le {F : List Bool → List Bool →. List Bool} {x p : List Bool}
    (hx : x ∈ F p []) (htot : IsTotalProgram F p) :
    totalComplexityOn F x ≤ p.length :=
  totalComplexityCondOn_le hx htot

/-- Strict upper bound characterization of `PaperLib.Computability.totalComplexityCondOn` in `ℕ∞`:
`totalComplexityCondOn F x y < r` if and only if some total program `p` on `F` satisfies
`(p.length : ℕ∞) < r` and `x ∈ F p y`. -/
lemma totalComplexityCondOn_lt_iff {F : List Bool → List Bool →. List Bool}
    {x y : List Bool} {r : ℕ∞} :
    totalComplexityCondOn F x y < r ↔
      ∃ p : List Bool, (p.length : ℕ∞) < r ∧ x ∈ F p y ∧ IsTotalProgram F p := by
  simp only [totalComplexityCondOn, iInf_lt_iff, exists_prop]
  exact ⟨fun ⟨p, ⟨hx, htot⟩, hlen⟩ ↦ ⟨p, hlen, hx, htot⟩,
    fun ⟨p, hlen, hx, htot⟩ ↦ ⟨p, ⟨hx, htot⟩, hlen⟩⟩

/-- Strict upper bound characterization of `PaperLib.Computability.totalComplexityOn` in `ℕ∞`. -/
lemma totalComplexityOn_lt_iff {F : List Bool → List Bool →. List Bool}
    {x : List Bool} {r : ℕ∞} :
    totalComplexityOn F x < r ↔
      ∃ p : List Bool, (p.length : ℕ∞) < r ∧ x ∈ F p [] ∧ IsTotalProgram F p :=
  totalComplexityCondOn_lt_iff

/-- `PaperLib.Computability.totalComplexityCondOn F x y < ⊤` holds if and only if some total
program `p` on `F` produces `x` from `y`. -/
lemma totalComplexityCondOn_lt_top_iff {F : List Bool → List Bool →. List Bool}
    {x y : List Bool} :
    totalComplexityCondOn F x y < ⊤ ↔
      ∃ p : List Bool, x ∈ F p y ∧ IsTotalProgram F p := by
  simp [totalComplexityCondOn_lt_iff]

/-- `PaperLib.Computability.totalComplexityCondOn F x y = ⊤` holds if and only if no total program
`p` on `F` produces `x` from `y`. -/
lemma totalComplexityCondOn_eq_top_iff {F : List Bool → List Bool →. List Bool}
    {x y : List Bool} :
    totalComplexityCondOn F x y = ⊤ ↔
      ∀ p : List Bool, ¬ (x ∈ F p y ∧ IsTotalProgram F p) := by
  rw [← not_lt_top_iff, totalComplexityCondOn_lt_top_iff]
  push Not
  rfl

/-- Attainment of `PaperLib.Computability.totalComplexityCondOn`: whenever
`totalComplexityCondOn F x y < ⊤`, there exists a minimal total program `p` on `F` with
`(p.length : ℕ∞) = totalComplexityCondOn F x y` and `x ∈ F p y`. -/
lemma exists_prog_totalComplexityCondOn {F : List Bool → List Bool →. List Bool}
    {x y : List Bool} (h : totalComplexityCondOn F x y < ⊤) :
    ∃ p : List Bool,
      (p.length : ℕ∞) = totalComplexityCondOn F x y ∧ x ∈ F p y ∧ IsTotalProgram F p := by
  classical
  obtain ⟨q, hqx, hqtot⟩ := totalComplexityCondOn_lt_top_iff.mp h
  have hex : ∃ n : ℕ, ∃ p : List Bool, p.length = n ∧ x ∈ F p y ∧ IsTotalProgram F p :=
    ⟨q.length, q, rfl, hqx, hqtot⟩
  obtain ⟨p, hlen, hx, htot⟩ := Nat.find_spec hex
  refine ⟨p, le_antisymm ?_ (totalComplexityCondOn_le hx htot), hx, htot⟩
  refine le_iInf₂ fun p' hp' ↦ ?_
  rw [hlen, Nat.cast_le]
  exact Nat.find_min' hex ⟨p', rfl, hp'.1, hp'.2⟩

/-- Attainment of `PaperLib.Computability.totalComplexityOn`: whenever `totalComplexityOn F x < ⊤`,
there exists a minimal total program `p` on `F` with
`(p.length : ℕ∞) = totalComplexityOn F x` and `x ∈ F p []`. -/
lemma exists_prog_totalComplexityOn {F : List Bool → List Bool →. List Bool}
    {x : List Bool} (h : totalComplexityOn F x < ⊤) :
    ∃ p : List Bool,
      (p.length : ℕ∞) = totalComplexityOn F x ∧ x ∈ F p [] ∧ IsTotalProgram F p :=
  exists_prog_totalComplexityCondOn h

/-- Non-strict natural-number upper bound characterization of
`PaperLib.Computability.totalComplexityCondOn`:
`totalComplexityCondOn F x y ≤ n` if and only if some total program `p` on `F` of length at most
`n` satisfies `x ∈ F p y`. -/
lemma totalComplexityCondOn_le_iff {F : List Bool → List Bool →. List Bool}
    {x y : List Bool} {n : ℕ} :
    totalComplexityCondOn F x y ≤ n ↔
      ∃ p : List Bool, p.length ≤ n ∧ x ∈ F p y ∧ IsTotalProgram F p := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hlen, hx, htot⟩ ↦
    (totalComplexityCondOn_le hx htot).trans (Nat.cast_le.mpr hlen)⟩
  obtain ⟨p, hlen, hx, htot⟩ :=
    exists_prog_totalComplexityCondOn (h.trans_lt (ENat.natCast_lt_top n))
  exact ⟨p, Nat.cast_le.mp (hlen.trans_le h), hx, htot⟩

/-- Non-strict natural-number upper bound characterization of
`PaperLib.Computability.totalComplexityOn`. -/
lemma totalComplexityOn_le_iff {F : List Bool → List Bool →. List Bool}
    {x : List Bool} {n : ℕ} :
    totalComplexityOn F x ≤ n ↔
      ∃ p : List Bool, p.length ≤ n ∧ x ∈ F p [] ∧ IsTotalProgram F p :=
  totalComplexityCondOn_le_iff

/-- Machine-relative plain Kolmogorov complexity never exceeds machine-relative total Kolmogorov
complexity: `plainComplexityCondOn F x y ≤ totalComplexityCondOn F x y`. -/
theorem plainComplexityCondOn_le_totalComplexityCondOn
    (F : List Bool → List Bool →. List Bool) (x y : List Bool) :
    plainComplexityCondOn F x y ≤ totalComplexityCondOn F x y :=
  le_iInf₂ fun _ hp ↦ plainComplexityCondOn_le hp.1

/-- Unconditional machine-relative plain Kolmogorov complexity never exceeds unconditional
machine-relative total Kolmogorov complexity: `plainComplexityOn F x ≤ totalComplexityOn F x`. -/
theorem plainComplexityOn_le_totalComplexityOn
    (F : List Bool → List Bool →. List Bool) (x : List Bool) :
    plainComplexityOn F x ≤ totalComplexityOn F x :=
  plainComplexityCondOn_le_totalComplexityCondOn F x []

/-- For every partial machine `F`, auxiliary input `y`, and bound `r : ℕ`, the strict sublevel set
`{x : List Bool | totalComplexityCondOn F x y < r}` is finite. -/
theorem finite_totalComplexityCondOn_lt (F : List Bool → List Bool →. List Bool)
    (y : List Bool) (r : ℕ) :
    {x : List Bool | totalComplexityCondOn F x y < r}.Finite :=
  (finite_plainComplexityCondOn_lt F y r).subset fun x hx ↦
    (plainComplexityCondOn_le_totalComplexityCondOn F x y).trans_lt hx

/-- For every partial machine `F`, auxiliary input `y`, and bound `r : ℕ`, the strict sublevel set
`{x : List Bool | totalComplexityCondOn F x y < r}` has `Nat.card` at most `2 ^ r - 1`. -/
theorem card_totalComplexityCondOn_lt (F : List Bool → List Bool →. List Bool)
    (y : List Bool) (r : ℕ) :
    Nat.card {x : List Bool | totalComplexityCondOn F x y < r} ≤ 2 ^ r - 1 := by
  have : Finite {x : List Bool | plainComplexityCondOn F x y < r} :=
    (finite_plainComplexityCondOn_lt F y r).to_subtype
  exact (Nat.card_le_card_of_injective
    (Set.inclusion fun x hx ↦ (plainComplexityCondOn_le_totalComplexityCondOn F x y).trans_lt hx)
    (Set.inclusion_injective _)).trans (card_plainComplexityCondOn_lt F y r)

/-- A machine `U : List Bool → List Bool →. List Bool` is an *optimal plain machine* if it is a
plain machine and for every plain machine `F` there exists `d : ℕ` such that
`plainComplexityCondOn U x y ≤ plainComplexityCondOn F x y + d` for all `x y : List Bool`. -/
@[expose] def IsOptimalPlainMachine (U : List Bool → List Bool →. List Bool) : Prop :=
  IsPlainMachine U ∧
    ∀ F, IsPlainMachine F →
      ∃ d : ℕ, ∀ x y, plainComplexityCondOn U x y ≤ plainComplexityCondOn F x y + d

/-- Definitional characterization of `PaperLib.Computability.IsOptimalPlainMachine`. -/
lemma isOptimalPlainMachine_def (U : List Bool → List Bool →. List Bool) :
    IsOptimalPlainMachine U =
      (IsPlainMachine U ∧
        ∀ F, IsPlainMachine F →
          ∃ d : ℕ, ∀ x y, plainComplexityCondOn U x y ≤ plainComplexityCondOn F x y + d) :=
  rfl

/-- Logical characterization of `PaperLib.Computability.IsOptimalPlainMachine`. -/
lemma isOptimalPlainMachine_iff {U : List Bool → List Bool →. List Bool} :
    IsOptimalPlainMachine U ↔
      IsPlainMachine U ∧
        ∀ F, IsPlainMachine F →
          ∃ d : ℕ, ∀ x y, plainComplexityCondOn U x y ≤ plainComplexityCondOn F x y + d :=
  Iff.rfl

/-- Every optimal plain machine is a plain machine. -/
lemma IsOptimalPlainMachine.isPlainMachine {U : List Bool → List Bool →. List Bool}
    (hU : IsOptimalPlainMachine U) : IsPlainMachine U :=
  hU.1

/-- Every plain machine whose halting graph contains a prefix-shifted copy of every plain
machine is an optimal plain machine. -/
theorem isOptimalPlainMachine_of_prefix_le {U : List Bool → List Bool →. List Bool}
    (hU : IsPlainMachine U)
    (hsim : ∀ F : List Bool → List Bool →. List Bool, IsPlainMachine F →
      ∃ π : List Bool, ∀ p y x : List Bool, x ∈ F p y → x ∈ U (π ++ p) y) :
    IsOptimalPlainMachine U := by
  refine ⟨hU, fun F hF ↦ ?_⟩
  obtain ⟨π, hπ⟩ := hsim F hF
  refine ⟨π.length, fun x y ↦ ?_⟩
  rcases eq_or_lt_of_le (le_top : plainComplexityCondOn F x y ≤ ⊤) with htop | hlt
  · simp [htop]
  · obtain ⟨p, hlen, hp⟩ := exists_prog_plainComplexityCondOn hlt
    calc plainComplexityCondOn U x y
        ≤ ((π ++ p).length : ℕ∞) := plainComplexityCondOn_le (hπ p y x hp)
      _ = (p.length : ℕ∞) + (π.length : ℕ∞) := by
          rw [List.length_append, Nat.cast_add, add_comm]
      _ = plainComplexityCondOn F x y + π.length := by rw [hlen]

/-- Every plain machine simulating all plain machines by prefix adjunction is an optimal plain
machine. -/
theorem isOptimalPlainMachine_of_prefix_sim {U : List Bool → List Bool →. List Bool}
    (hU : IsPlainMachine U)
    (hsim : ∀ F : List Bool → List Bool →. List Bool, IsPlainMachine F →
      ∃ π : List Bool, ∀ p y : List Bool, U (π ++ p) y = F p y) :
    IsOptimalPlainMachine U :=
  isOptimalPlainMachine_of_prefix_le hU fun F hF ↦
    let ⟨π, hπ⟩ := hsim F hF
    ⟨π, fun p y _ hx ↦ hπ p y ▸ hx⟩

/-- The normalized universal plain machine `Computability.univPlainMachine` is an optimal plain
machine. -/
theorem isOptimalPlainMachine_univPlainMachine : IsOptimalPlainMachine univPlainMachine :=
  isOptimalPlainMachine_of_prefix_sim isPlainMachine_univPlainMachine
    (fun _ hF ↦ universal_univPlainMachine hF)

/-- On any optimal plain machine `U`, `plainComplexityCondOn U x y < ⊤` for all
`x y : List Bool`. -/
theorem plainComplexityCondOn_lt_top_of_isOptimalPlainMachine
    {U : List Bool → List Bool →. List Bool} (hU : IsOptimalPlainMachine U) (x y : List Bool) :
    plainComplexityCondOn U x y < ⊤ := by
  obtain ⟨d, hd⟩ := hU.2 (fun p _ ↦ Part.some p) isPlainMachine_fst
  have hle : plainComplexityCondOn (fun p _ ↦ Part.some p) x y ≤ x.length :=
    plainComplexityCondOn_le (Part.mem_some x)
  calc plainComplexityCondOn U x y
      ≤ plainComplexityCondOn (fun p _ ↦ Part.some p) x y + d := hd x y
    _ ≤ (x.length : ℕ∞) + (d : ℕ∞) := by gcongr
    _ = ((x.length + d : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
    _ < ⊤ := ENat.natCast_lt_top _

/-- Any two optimal plain machines induce machine-relative conditional plain Kolmogorov
complexity functions in `ℕ∞` agreeing up to finite additive constants `d₁, d₂ : ℕ`. -/
theorem asymptoticEq_plainComplexityCondOn_of_isOptimalPlainMachine
    {U₁ U₂ : List Bool → List Bool →. List Bool}
    (h₁ : IsOptimalPlainMachine U₁) (h₂ : IsOptimalPlainMachine U₂) :
    (∃ d₁ : ℕ, ∀ x y : List Bool,
        plainComplexityCondOn U₁ x y ≤ plainComplexityCondOn U₂ x y + d₁) ∧
      (∃ d₂ : ℕ, ∀ x y : List Bool,
        plainComplexityCondOn U₂ x y ≤ plainComplexityCondOn U₁ x y + d₂) :=
  ⟨h₁.2 U₂ h₂.1, h₂.2 U₁ h₁.1⟩

/-- A machine `T : List Bool → List Bool →. List Bool` is a *total optimal machine* if it is a
plain machine and for every plain machine `F` there exists `c : ℕ` such that
`totalComplexityCondOn T x y ≤ totalComplexityCondOn F x y + c` for all `x y : List Bool`. -/
@[expose] def IsTotalOptimalMachine (T : List Bool → List Bool →. List Bool) : Prop :=
  IsPlainMachine T ∧
    ∀ F, IsPlainMachine F →
      ∃ c : ℕ, ∀ x y, totalComplexityCondOn T x y ≤ totalComplexityCondOn F x y + c

/-- Definitional characterization of `PaperLib.Computability.IsTotalOptimalMachine`. -/
lemma isTotalOptimalMachine_def (T : List Bool → List Bool →. List Bool) :
    IsTotalOptimalMachine T =
      (IsPlainMachine T ∧
        ∀ F, IsPlainMachine F →
          ∃ c : ℕ, ∀ x y, totalComplexityCondOn T x y ≤ totalComplexityCondOn F x y + c) :=
  rfl

/-- Logical characterization of `PaperLib.Computability.IsTotalOptimalMachine`. -/
lemma isTotalOptimalMachine_iff {T : List Bool → List Bool →. List Bool} :
    IsTotalOptimalMachine T ↔
      IsPlainMachine T ∧
        ∀ F, IsPlainMachine F →
          ∃ c : ℕ, ∀ x y, totalComplexityCondOn T x y ≤ totalComplexityCondOn F x y + c :=
  Iff.rfl

/-- Every total optimal machine is a plain machine. -/
lemma IsTotalOptimalMachine.isPlainMachine {T : List Bool → List Bool →. List Bool}
    (hT : IsTotalOptimalMachine T) : IsPlainMachine T :=
  hT.1

/-- Every plain machine whose halting graph contains a prefix-shifted copy of every plain
machine is a total optimal machine. -/
theorem isTotalOptimalMachine_of_prefix_le {T : List Bool → List Bool →. List Bool}
    (hT : IsPlainMachine T)
    (hsim : ∀ F : List Bool → List Bool →. List Bool, IsPlainMachine F →
      ∃ π : List Bool, ∀ p y x : List Bool, x ∈ F p y → x ∈ T (π ++ p) y) :
    IsTotalOptimalMachine T := by
  refine ⟨hT, fun F hF ↦ ?_⟩
  obtain ⟨π, hπ⟩ := hsim F hF
  refine ⟨π.length, fun x y ↦ ?_⟩
  rcases eq_or_lt_of_le (le_top : totalComplexityCondOn F x y ≤ ⊤) with htop | hlt
  · simp [htop]
  · obtain ⟨p, hlen, hx, htot⟩ := exists_prog_totalComplexityCondOn hlt
    have hTtot : IsTotalProgram T (π ++ p) := fun z ↦
      Part.dom_iff_mem.mpr ⟨_, hπ p z _ (Part.get_mem (htot z))⟩
    calc totalComplexityCondOn T x y
        ≤ ((π ++ p).length : ℕ∞) := totalComplexityCondOn_le (hπ p y x hx) hTtot
      _ = (p.length : ℕ∞) + (π.length : ℕ∞) := by
          rw [List.length_append, Nat.cast_add, add_comm]
      _ = totalComplexityCondOn F x y + π.length := by rw [hlen]

/-- Every plain machine simulating all plain machines by prefix adjunction is a total optimal
machine. -/
theorem isTotalOptimalMachine_of_prefix_sim {T : List Bool → List Bool →. List Bool}
    (hT : IsPlainMachine T)
    (hsim : ∀ F : List Bool → List Bool →. List Bool, IsPlainMachine F →
      ∃ π : List Bool, ∀ p y : List Bool, T (π ++ p) y = F p y) :
    IsTotalOptimalMachine T :=
  isTotalOptimalMachine_of_prefix_le hT fun F hF ↦
    let ⟨π, hπ⟩ := hsim F hF
    ⟨π, fun p y _ hx ↦ hπ p y ▸ hx⟩

/-- The normalized universal plain machine `Computability.univPlainMachine` is a total optimal
machine. -/
theorem isTotalOptimalMachine_univPlainMachine : IsTotalOptimalMachine univPlainMachine :=
  isTotalOptimalMachine_of_prefix_sim isPlainMachine_univPlainMachine
    (fun _ hF ↦ universal_univPlainMachine hF)

/-- On any total optimal machine `T`, `totalComplexityCondOn T x y < ⊤` for all
`x y : List Bool`. -/
theorem totalComplexityCondOn_lt_top_of_isTotalOptimalMachine
    {T : List Bool → List Bool →. List Bool} (hT : IsTotalOptimalMachine T) (x y : List Bool) :
    totalComplexityCondOn T x y < ⊤ := by
  obtain ⟨c, hc⟩ := hT.2 (fun p _ ↦ Part.some p) isPlainMachine_fst
  have hle : totalComplexityCondOn (fun p _ ↦ Part.some p) x y ≤ x.length :=
    totalComplexityCondOn_le (Part.mem_some x) (isTotalProgram_fst x)
  calc totalComplexityCondOn T x y
      ≤ totalComplexityCondOn (fun p _ ↦ Part.some p) x y + c := hc x y
    _ ≤ (x.length : ℕ∞) + (c : ℕ∞) := by gcongr
    _ = ((x.length + c : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
    _ < ⊤ := ENat.natCast_lt_top _

/-- Any two total optimal machines induce machine-relative total conditional Kolmogorov
complexity functions in `ℕ∞` agreeing up to finite additive constants `c₁, c₂ : ℕ`. -/
theorem asymptoticEq_totalComplexityCondOn_of_isTotalOptimalMachine
    {T₁ T₂ : List Bool → List Bool →. List Bool}
    (h₁ : IsTotalOptimalMachine T₁) (h₂ : IsTotalOptimalMachine T₂) :
    (∃ c₁ : ℕ, ∀ x y : List Bool,
        totalComplexityCondOn T₁ x y ≤ totalComplexityCondOn T₂ x y + c₁) ∧
      (∃ c₂ : ℕ, ∀ x y : List Bool,
        totalComplexityCondOn T₂ x y ≤ totalComplexityCondOn T₁ x y + c₂) :=
  ⟨h₁.2 T₂ h₂.1, h₂.2 T₁ h₁.1⟩

/-- Canonical total conditional Kolmogorov complexity $CT(x \mid y)$ in `ℕ∞`, defined as
`totalComplexityCondOn univPlainMachine x y`. -/
@[expose] noncomputable def totalComplexityCond (x y : List Bool) : ℕ∞ :=
  totalComplexityCondOn univPlainMachine x y

/-- Definitional characterization of `PaperLib.Computability.totalComplexityCond`. -/
lemma totalComplexityCond_def (x y : List Bool) :
    totalComplexityCond x y = totalComplexityCondOn univPlainMachine x y := rfl

/-- Canonical total unconditional Kolmogorov complexity $CT(x) := CT(x \mid \varepsilon)$ in
`ℕ∞`. -/
@[expose] noncomputable def totalComplexity (x : List Bool) : ℕ∞ :=
  totalComplexityCond x []

/-- Definitional characterization of `PaperLib.Computability.totalComplexity`. -/
lemma totalComplexity_def (x : List Bool) :
    totalComplexity x = totalComplexityCond x [] := rfl

/-- Canonical total Kolmogorov complexity $CT(n) := CT(0^n)$ of `n : ℕ` in `ℕ∞`. -/
@[expose] noncomputable def totalComplexityNat (n : ℕ) : ℕ∞ :=
  totalComplexity (natAsString n)

/-- Definitional characterization of `PaperLib.Computability.totalComplexityNat`. -/
lemma totalComplexityNat_def (n : ℕ) :
    totalComplexityNat n = totalComplexity (natAsString n) := rfl

/-- Conditioning on `[]` in `PaperLib.Computability.totalComplexityCond` recovers
`PaperLib.Computability.totalComplexity`. -/
@[simp, grind =] lemma totalComplexityCond_nil (x : List Bool) :
    totalComplexityCond x [] = totalComplexity x := rfl

/-- Minimality of `PaperLib.Computability.totalComplexityCond`: every total program `p` on
`Computability.univPlainMachine` producing `x` from `y` has
`(p.length : ℕ∞) ≥ totalComplexityCond x y`. -/
lemma totalComplexityCond_le {x y p : List Bool}
    (hx : x ∈ univPlainMachine p y) (htot : IsTotalProgram univPlainMachine p) :
    totalComplexityCond x y ≤ p.length :=
  totalComplexityCondOn_le hx htot

/-- Finiteness of `PaperLib.Computability.totalComplexityCond`: `totalComplexityCond x y < ⊤` for
all `x y : List Bool`. -/
theorem totalComplexityCond_lt_top (x y : List Bool) :
    totalComplexityCond x y < ⊤ :=
  totalComplexityCondOn_lt_top_of_isTotalOptimalMachine isTotalOptimalMachine_univPlainMachine x y

/-- Finiteness of `PaperLib.Computability.totalComplexity`: `totalComplexity x < ⊤` for all
`x : List Bool`. -/
theorem totalComplexity_lt_top (x : List Bool) :
    totalComplexity x < ⊤ :=
  totalComplexityCond_lt_top x []

/-- Attainment of `PaperLib.Computability.totalComplexityCond`: for all `x y : List Bool`, there
exists a total program `p` on `Computability.univPlainMachine` with
`(p.length : ℕ∞) = totalComplexityCond x y` and `x ∈ univPlainMachine p y`. -/
lemma exists_prog_totalComplexityCond (x y : List Bool) :
    ∃ p : List Bool,
      (p.length : ℕ∞) = totalComplexityCond x y ∧
        x ∈ univPlainMachine p y ∧ IsTotalProgram univPlainMachine p :=
  exists_prog_totalComplexityCondOn (totalComplexityCond_lt_top x y)

/-- Non-strict natural-number upper bound characterization of
`PaperLib.Computability.totalComplexityCond`:
`totalComplexityCond x y ≤ n` if and only if some total program `p` on
`Computability.univPlainMachine` of length at most `n` satisfies `x ∈ univPlainMachine p y`. -/
lemma totalComplexityCond_le_iff {x y : List Bool} {n : ℕ} :
    totalComplexityCond x y ≤ n ↔
      ∃ p : List Bool, p.length ≤ n ∧
        x ∈ univPlainMachine p y ∧ IsTotalProgram univPlainMachine p :=
  totalComplexityCondOn_le_iff

/-- Strict upper bound characterization of `PaperLib.Computability.totalComplexityCond` in `ℕ∞`. -/
lemma totalComplexityCond_lt_iff {x y : List Bool} {r : ℕ∞} :
    totalComplexityCond x y < r ↔
      ∃ p : List Bool, (p.length : ℕ∞) < r ∧
        x ∈ univPlainMachine p y ∧ IsTotalProgram univPlainMachine p :=
  totalComplexityCondOn_lt_iff

/-- Machine invariance for total conditional Kolmogorov complexity: for every plain machine `F`,
there exists `c : ℕ` such that `totalComplexityCond x y ≤ totalComplexityCondOn F x y + c` for
all `x y : List Bool`. -/
theorem totalComplexityCond_le_totalComplexityCondOn
    {F : List Bool → List Bool →. List Bool} (hF : IsPlainMachine F) :
    ∃ c : ℕ, ∀ x y : List Bool,
      totalComplexityCond x y ≤ totalComplexityCondOn F x y + c :=
  isTotalOptimalMachine_univPlainMachine.2 F hF

/-- Program-level machine invariance for total conditional Kolmogorov complexity: for every plain
machine `F`, there exists `c : ℕ` such that whenever `x ∈ F p y` and `IsTotalProgram F p`,
`totalComplexityCond x y ≤ p.length + c`. -/
theorem totalComplexityCond_le_of_isPlainMachine
    {F : List Bool → List Bool →. List Bool} (hF : IsPlainMachine F) :
    ∃ c : ℕ, ∀ p x y : List Bool,
      x ∈ F p y → IsTotalProgram F p → totalComplexityCond x y ≤ p.length + c := by
  obtain ⟨c, hc⟩ := totalComplexityCond_le_totalComplexityCondOn hF
  refine ⟨c, fun p x y hx htot ↦ ?_⟩
  have hle := totalComplexityCondOn_le hx htot
  exact (hc x y).trans (by gcongr)

/-- Applying a computable total function `f : List Bool → List Bool` increases
`PaperLib.Computability.totalComplexityCond` by at most a uniform additive constant:
`∃ c : ℕ, ∀ x y : List Bool, totalComplexityCond (f x) y ≤ totalComplexityCond x y + c`. -/
theorem totalComplexityCond_map_le {f : List Bool → List Bool} (hf : Computable f) :
    ∃ c : ℕ, ∀ x y : List Bool,
      totalComplexityCond (f x) y ≤ totalComplexityCond x y + c := by
  have hM : IsPlainMachine (fun p y ↦ (univPlainMachine p y).map f) :=
    isPlainMachine_iff.mpr
      (Partrec.map (isPlainMachine_iff.mp isPlainMachine_univPlainMachine)
        (hf.comp Computable.snd).to₂)
  obtain ⟨c, hc⟩ := totalComplexityCond_le_of_isPlainMachine hM
  refine ⟨c, fun x y ↦ ?_⟩
  obtain ⟨p, hlen, hx, htot⟩ := exists_prog_totalComplexityCond x y
  have htotM : IsTotalProgram (fun q z ↦ (univPlainMachine q z).map f) p :=
    fun z ↦ by simp [htot z]
  exact (hc p (f x) y (Part.mem_map f hx) htotM).trans_eq (by rw [hlen])

/-- Applying a computable total function `f : List Bool → List Bool` increases
`PaperLib.Computability.totalComplexity` by at most a uniform additive constant:
`∃ c : ℕ, ∀ x : List Bool, totalComplexity (f x) ≤ totalComplexity x + c`. -/
theorem totalComplexity_map_le {f : List Bool → List Bool} (hf : Computable f) :
    ∃ c : ℕ, ∀ x : List Bool,
      totalComplexity (f x) ≤ totalComplexity x + c := by
  obtain ⟨c, hc⟩ := totalComplexityCond_map_le hf
  exact ⟨c, fun x ↦ hc x []⟩

/-- Conditional plain Kolmogorov complexity is bounded above by total conditional Kolmogorov
complexity: `(plainComplexityCond x y : ℕ∞) ≤ totalComplexityCond x y`. -/
theorem plainComplexityCond_le_totalComplexityCond (x y : List Bool) :
    (plainComplexityCond x y : ℕ∞) ≤ totalComplexityCond x y := by
  rw [← plainComplexityCondOn_univPlainMachine]
  exact plainComplexityCondOn_le_totalComplexityCondOn univPlainMachine x y

/-- Unconditional plain Kolmogorov complexity is bounded above by total unconditional Kolmogorov
complexity: `(plainComplexity x : ℕ∞) ≤ totalComplexity x`. -/
theorem plainComplexity_le_totalComplexity (x : List Bool) :
    (plainComplexity x : ℕ∞) ≤ totalComplexity x :=
  plainComplexityCond_le_totalComplexityCond x []

/-- Total conditional Kolmogorov complexity is bounded above by total unconditional Kolmogorov
complexity up to a uniform additive constant:
`∃ c : ℕ, ∀ x y : List Bool, totalComplexityCond x y ≤ totalComplexity x + c`. -/
theorem totalComplexityCond_le_totalComplexity :
    ∃ c : ℕ, ∀ x y : List Bool,
      totalComplexityCond x y ≤ totalComplexity x + c := by
  have hM : IsPlainMachine (fun p _ ↦ univPlainMachine p []) :=
    isPlainMachine_iff.mpr
      (Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPlainMachine)
        Computable.fst (Computable.const []))
  obtain ⟨c, hc⟩ := totalComplexityCond_le_of_isPlainMachine hM
  refine ⟨c, fun x y ↦ ?_⟩
  obtain ⟨p, hlen, hx, htot⟩ := exists_prog_totalComplexityCond x []
  exact (hc p x y hx (fun _ ↦ htot [])).trans_eq (by rw [hlen]; rfl)

/-- Unconditional total Kolmogorov complexity is bounded above by word length up to a uniform
additive constant: `∃ c : ℕ, ∀ x : List Bool, totalComplexity x ≤ x.length + c`. -/
theorem totalComplexity_le_length :
    ∃ c : ℕ, ∀ x : List Bool, totalComplexity x ≤ x.length + c := by
  obtain ⟨c, hc⟩ := totalComplexityCond_le_of_isPlainMachine isPlainMachine_fst
  exact ⟨c, fun x ↦ hc x x [] (Part.mem_some x) (isTotalProgram_fst x)⟩

end TotalComplexityAndOptimalMachines

section StepTimeLexAndFreePrograms

private lemma primrec_replicate_false : Primrec (fun n : ℕ ↦ List.replicate n false) := by
  refine (Primrec.nat_rec₁ []
    (Primrec.list_cons.comp (Primrec.const false) Primrec.snd).to₂).of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Minimal step budget `k : ℕ` at which `Computability.evalPlainStep c p y k` halts (returns
`some _`), defined via `Nat.rfind`. -/
@[expose] def codeStepTime (c : Nat.Partrec.Code) (p y : List Bool) : Part ℕ :=
  Nat.rfind fun k ↦ Part.some (decide (evalPlainStep c p y k).isSome)

/-- Definitional characterization of `PaperLib.Computability.codeStepTime`. -/
lemma codeStepTime_def (c : Nat.Partrec.Code) (p y : List Bool) :
    codeStepTime c p y = Nat.rfind fun k ↦ Part.some (decide (evalPlainStep c p y k).isSome) :=
  rfl

/-- The minimal halting step-time `PaperLib.Computability.codeStepTime` is partial recursive
jointly in `(c, p, y)`. -/
lemma partrec_codeStepTime :
    Partrec (fun a : Nat.Partrec.Code × List Bool × List Bool ↦
      codeStepTime a.1 a.2.1 a.2.2) := by
  have hstep : Primrec (fun a : (Nat.Partrec.Code × List Bool × List Bool) × ℕ ↦
      decide (evalPlainStep a.1.1 a.1.2.1 a.1.2.2 a.2).isSome) :=
    Primrec.option_isSome.comp primrec_evalPlainStep
  exact Partrec.rfind hstep.to_comp.partrec

/-- For any fixed Kleene code `c`, `PaperLib.Computability.codeStepTime c` is partial recursive
in `(p, y)`. -/
lemma partrec_codeStepTime_code (c : Nat.Partrec.Code) :
    Partrec₂ (codeStepTime c) :=
  partrec_codeStepTime.comp ((Computable.const c).pair Computable.id)

/-- `PaperLib.Computability.codeStepTime c p y` halts if and only if some step budget `k`
satisfies `(evalPlainStep c p y k).isSome = true`. -/
lemma codeStepTime_dom_iff_exists_step {c : Nat.Partrec.Code} {p y : List Bool} :
    (codeStepTime c p y).Dom ↔ ∃ k : ℕ, (evalPlainStep c p y k).isSome = true := by
  rw [codeStepTime_def,
    Nat.rfind_dom (p := fun k ↦ Part.some (decide (evalPlainStep c p y k).isSome))]
  simp

/-- `PaperLib.Computability.codeStepTime c p y` halts if and only if
`Computability.evalPlainCode c p y` halts. -/
lemma codeStepTime_dom_iff {c : Nat.Partrec.Code} {p y : List Bool} :
    (codeStepTime c p y).Dom ↔ (evalPlainCode c p y).Dom := by
  rw [codeStepTime_dom_iff_exists_step, Part.dom_iff_mem]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hk
    exact ⟨x, mem_evalPlainCode_of_mem_evalPlainStep hx⟩
  · obtain ⟨k, hk⟩ := exists_mem_evalPlainStep_of_mem_evalPlainCode hx
    exact ⟨k, Option.isSome_iff_exists.mpr ⟨x, hk⟩⟩

/-- Whenever `k ∈ codeStepTime c p y`, bounded evaluation `Computability.evalPlainStep c p y k`
halts (`isSome = true`). -/
lemma evalPlainStep_codeStepTime {c : Nat.Partrec.Code} {p y : List Bool} {k : ℕ}
    (hk : k ∈ codeStepTime c p y) :
    (evalPlainStep c p y k).isSome = true := by
  simpa [codeStepTime_def] using Nat.rfind_spec hk

/-- Minimality of `PaperLib.Computability.codeStepTime`: whenever `k ∈ codeStepTime c p y` and
`j < k`, `Computability.evalPlainStep c p y j = none`. -/
lemma evalPlainStep_lt_codeStepTime_eq_none {c : Nat.Partrec.Code} {p y : List Bool}
    {k j : ℕ} (hk : k ∈ codeStepTime c p y) (hj : j < k) :
    evalPlainStep c p y j = none := by
  have hmin := Nat.rfind_min hk hj
  simpa [codeStepTime_def] using hmin

/-- Membership characterization of `PaperLib.Computability.codeStepTime`:
`k ∈ codeStepTime c p y` if and only if `(evalPlainStep c p y k).isSome = true` and
`evalPlainStep c p y j = none` for all `j < k`. -/
lemma mem_codeStepTime_iff {c : Nat.Partrec.Code} {p y : List Bool} {k : ℕ} :
    k ∈ codeStepTime c p y ↔
      (evalPlainStep c p y k).isSome = true ∧ ∀ j < k, evalPlainStep c p y j = none := by
  refine ⟨fun hk ↦ ⟨evalPlainStep_codeStepTime hk,
    fun j hj ↦ evalPlainStep_lt_codeStepTime_eq_none hk hj⟩, fun ⟨hk, hmin⟩ ↦ ?_⟩
  have hdom : (codeStepTime c p y).Dom := codeStepTime_dom_iff_exists_step.mpr ⟨k, hk⟩
  obtain ⟨k', hk'⟩ := Part.dom_iff_mem.mp hdom
  rcases lt_trichotomy k k' with hlt | rfl | hgt
  · have hnone := evalPlainStep_lt_codeStepTime_eq_none hk' hlt
    simp [hnone] at hk
  · exact hk'
  · have hnone := hmin k' hgt
    have hsome := evalPlainStep_codeStepTime hk'
    simp [hnone] at hsome

/-- For every `n : ℕ`, the list enumeration `Computability.wordsOfLength n` is strictly increasing
under the lexicographic order `List.Lex (· < ·)`. -/
theorem wordsOfLength_pairwise_lex (n : ℕ) :
    List.Pairwise (List.Lex (· < ·)) (wordsOfLength n) := by
  induction n with
  | zero =>
    rw [wordsOfLength_zero]
    exact List.pairwise_singleton _ _
  | succ n ih =>
    rw [wordsOfLength_succ, List.pairwise_append]
    refine ⟨?_, ?_, fun x hx y hy ↦ ?_⟩
    · rw [List.pairwise_map]
      exact ih.imp fun h ↦ List.Lex.cons h
    · rw [List.pairwise_map]
      exact ih.imp fun h ↦ List.Lex.cons h
    · rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨v, _, rfl⟩
      exact List.Lex.rel (by decide : (false : Bool) < true)

/-- Duplicate-free list of all binary programs of length `m` that do not extend `0^e`
(`List.replicate e false`), obtained by filtering `Computability.wordsOfLength m`. -/
@[expose] def freeProgs (e m : ℕ) : List (List Bool) :=
  (wordsOfLength m).filter fun p ↦ !(List.replicate e false <+: p)

/-- Definitional characterization of `PaperLib.Computability.freeProgs`. -/
lemma freeProgs_def (e m : ℕ) :
    freeProgs e m = (wordsOfLength m).filter fun p ↦ !(List.replicate e false <+: p) := rfl

/-- The filtered free-program enumeration `PaperLib.Computability.freeProgs` is primitive
recursive in `(e, m)`. -/
theorem primrec_freeProgs : Primrec₂ freeProgs := by
  have hpred : PrimrecPred (fun x : (ℕ × ℕ) × List Bool × List (List Bool) × List (List Bool) ↦
      List.replicate x.1.1 false <+: x.2.1) :=
    List.primrecRel_isPrefix.comp
      (primrec_replicate_false.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)
  have hstep : Primrec
      (fun x : (ℕ × ℕ) × List Bool × List (List Bool) × List (List Bool) ↦
        if List.replicate x.1.1 false <+: x.2.1 then x.2.2.2 else x.2.1 :: x.2.2.2) :=
    Primrec.ite hpred (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hrec := Primrec.list_rec (primrec_wordsOfLength.comp Primrec.snd) (Primrec.const [])
    hstep.to₂
  refine hrec.of_eq fun ⟨e, m⟩ ↦ ?_
  rw [freeProgs_def]
  induction wordsOfLength m with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : List.replicate e false <+: p <;> simp [hp, ih]

/-- A binary word `p` belongs to `PaperLib.Computability.freeProgs e m` if and only if
`p.length = m` and `¬ (List.replicate e false <+: p)`. -/
@[simp, grind =] lemma mem_freeProgs {e m : ℕ} {p : List Bool} :
    p ∈ freeProgs e m ↔ p.length = m ∧ ¬ (List.replicate e false <+: p) := by
  simp [freeProgs_def, mem_wordsOfLength]

/-- For all `e m : ℕ`, the list `PaperLib.Computability.freeProgs e m` has no duplicate
elements. -/
theorem nodup_freeProgs (e m : ℕ) : (freeProgs e m).Nodup :=
  (nodup_wordsOfLength m).filter _

/-- Exact length of `PaperLib.Computability.freeProgs e m` for all `e m : ℕ`:
`2 ^ m - 2 ^ (m - e)` when `e ≤ m`, and `2 ^ m` when `m < e`. -/
theorem length_freeProgs (e m : ℕ) :
    (freeProgs e m).length = if e ≤ m then 2 ^ m - 2 ^ (m - e) else 2 ^ m := by
  rw [← List.toFinset_card_of_nodup (nodup_freeProgs e m)]
  have htoFinset : (freeProgs e m).toFinset =
      (stringsOfLength m).filter (fun p ↦ !(List.replicate e false <+: p)) := by
    ext p
    simp [mem_freeProgs, mem_stringsOfLength]
  rw [htoFinset]
  split_ifs with h
  · have hsum :
        ((stringsOfLength m).filter (fun p ↦ List.replicate e false <+: p)).card +
          ((stringsOfLength m).filter (fun p ↦ ¬ (List.replicate e false <+: p))).card =
          (stringsOfLength m).card :=
      (stringsOfLength m).card_filter_add_card_filter_not (fun p ↦ List.replicate e false <+: p)
    let emb : List Bool ↪ List Bool :=
      ⟨fun q ↦ List.replicate e false ++ q,
        fun _ _ hq ↦ (List.append_right_inj (List.replicate e false)).mp hq⟩
    have hmap :
        (stringsOfLength m).filter (fun p ↦ List.replicate e false <+: p) =
          (stringsOfLength (m - e)).map emb := by
      ext p
      simp only [Finset.mem_filter, mem_stringsOfLength, Finset.mem_map]
      refine ⟨fun ⟨hp_len, q, hq⟩ ↦ ⟨q, ?_, hq⟩, fun ⟨q, hq_len, hq⟩ ↦ ⟨?_, q, hq⟩⟩
      · have hlen := congr_arg List.length hq
        rw [List.length_append, List.length_replicate, hp_len] at hlen
        omega
      · have hq' : List.replicate e false ++ q = p := hq
        rw [← hq', List.length_append, List.length_replicate, hq_len]
        omega
    rw [hmap, Finset.card_map, card_stringsOfLength, card_stringsOfLength] at hsum
    have hfilt_eq :
        ((stringsOfLength m).filter (fun p ↦ !(List.replicate e false <+: p))).card =
          ((stringsOfLength m).filter (fun p ↦ ¬ (List.replicate e false <+: p))).card := rfl
    omega
  · have hfilter :
        (stringsOfLength m).filter (fun p ↦ !(List.replicate e false <+: p)) =
          stringsOfLength m := by
      rw [Finset.filter_eq_self]
      intro p hp
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hpref
      have hlen := hpref.length_le
      rw [List.length_replicate, mem_stringsOfLength.mp hp] at hlen
      omega
    rw [hfilter, card_stringsOfLength]

/-- Exact length of `PaperLib.Computability.freeProgs e m` when `e ≤ m`:
`2 ^ m - 2 ^ (m - e)`. -/
theorem length_freeProgs_of_le {e m : ℕ} (h : e ≤ m) :
    (freeProgs e m).length = 2 ^ m - 2 ^ (m - e) := by
  rw [length_freeProgs]
  split_ifs
  rfl

/-- Exact length of `PaperLib.Computability.freeProgs e m` when `m < e`: `2 ^ m`. -/
theorem length_freeProgs_of_lt {e m : ℕ} (h : m < e) :
    (freeProgs e m).length = 2 ^ m := by
  rw [length_freeProgs]
  split_ifs
  · omega
  · rfl

end StepTimeLexAndFreePrograms

end Computability

end PaperLib

end
