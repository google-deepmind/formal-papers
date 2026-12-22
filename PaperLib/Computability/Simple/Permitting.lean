module

public import PaperLib.Computability.TuringDegree.SingleOracle.Use.Basic
public import PaperLib.Computability.TuringDegree.SingleOracle.Use.Compactness
public import Mathlib.Data.Nat.Nth

import TauCeti.Computability.Enumeration.Code
import TauCeti.Computability.Partrec.FiniteSet
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn

/-!
# Dekker Deficiency Sets, True Stages, and Permitting Constructions

Given an injective computable enumeration `f : ℕ → ℕ` of an infinite c.e. set `B = Set.range f`,
Dekker's deficiency set

`dekkerDeficiency f = {n : ℕ | ∃ m > n, f m < f n}`

collects the stages whose enumerated value is later undercut by a smaller number. Its complement
`(dekkerDeficiency f)ᶜ` consists of the *true* (non-deficient) stages of `f`.

This module establishes the foundational enumeration and permitting theorems for Dekker deficiency
sets directly on top of `Mathlib`, `TauCeti`, and `PaperLib`:

1. **Injective computable enumerations of infinite c.e. sets**: a set `B : Set ℕ` is infinite and
   c.e. if and only if `B = Set.range f` for an injective computable function `f : ℕ → ℕ`.
2. **True-stage geometry and c.e. structure of `dekkerDeficiency f`**: `(dekkerDeficiency f)ᶜ` is
   infinite for *every* function `f : ℕ → ℕ` without injectivity or computability assumptions; when
   `f` is computable, `dekkerDeficiency f` is c.e.; when `f` is injective, `f a < f b` whenever
   `a ∉ dekkerDeficiency f` and `a < b`, so `f` is strictly increasing along `(dekkerDeficiency f)ᶜ`
   and satisfies `k ≤ f (Nat.nth (· ∈ (dekkerDeficiency f)ᶜ) k)`.
3. **Non-domination of true stages**: when `f` is computable and injective and `Set.range f` is not
   computable, no computable function dominates the principal function
   `Nat.nth (· ∈ (dekkerDeficiency f)ᶜ)` of the complement (yielding hyperimmunity and
   hypersimplicity in `PaperLib.Computability.Simple.Hypersimple`).
4. **Bounded-use permitting and Turing equivalence**: for every injective computable `f : ℕ → ℕ`,
   some single-oracle program computes `(dekkerDeficiency f).oracle` from `(Set.range f).oracle`
   with oracle use bounded by `f n` at every input `n`, and `(dekkerDeficiency f).oracle` is Turing
   equivalent to `(Set.range f).oracle`.

## Main declarations

- `Set.Infinite.exists_injective_computable_range_eq`: every infinite c.e. subset of `ℕ` is the
  range of an injective computable function `ℕ → ℕ`.
- `Set.infinite_and_rePred_iff_exists_injective_computable_range_eq`: `B.Infinite ∧ REPred (· ∈ B)`
  holds iff `B = Set.range f` for some injective computable `f : ℕ → ℕ`.
- `TauCeti.dekkerDeficiency`: Dekker's deficiency set `{n : ℕ | ∃ m > n, f m < f n}`.
- `TauCeti.infinite_compl_dekkerDeficiency`: `(dekkerDeficiency f)ᶜ` is infinite for every
  `f : ℕ → ℕ`.
- `TauCeti.rePred_mem_dekkerDeficiency`: `dekkerDeficiency f` is c.e. whenever `f` is computable.
- `TauCeti.lt_apply_of_notMem_dekkerDeficiency`,
  `TauCeti.strictMonoOn_compl_dekkerDeficiency`,
  `TauCeti.strictMono_comp_nth_compl_dekkerDeficiency`,
  `TauCeti.le_apply_nth_compl_dekkerDeficiency`: one-sided true-stage dominance, strict
  monotonicity, and linear growth of an injective function along its true stages.
- `TauCeti.exists_lt_nth_compl_dekkerDeficiency`: no computable function dominates
  `Nat.nth (· ∈ (dekkerDeficiency f)ᶜ)` when `Set.range f` is noncomputable.
- `TauCeti.exists_code_eval_eq_dekkerDeficiency_and_evalUse_le`,
  `TauCeti.turingReducible_dekkerDeficiency_range`,
  `TauCeti.turingReducible_range_dekkerDeficiency`,
  `TauCeti.turingEquivalent_dekkerDeficiency_range`: bounded-use permitting reduction with oracle
  use at most `f n` and Turing equivalence between `(dekkerDeficiency f).oracle` and
  `(Set.range f).oracle`.
-/

public section

open scoped Computability
open TauCeti.Enumeration

/-! ### Injective computable enumerations of infinite c.e. sets -/

namespace Set

/-- Every infinite c.e. set of natural numbers is the range of an injective computable function
`f : ℕ → ℕ`. At step `k`, `f k` selects the first coordinate of the least pair code `⟨x, t⟩` such
that `x` has entered stage `t` of a computable stage enumeration of `B` and has not appeared among
`f 0, …, f (k - 1)`. -/
theorem Infinite.exists_injective_computable_range_eq {B : Set ℕ} (hBinf : B.Infinite)
    (hB : REPred (· ∈ B)) :
    ∃ f : ℕ → ℕ, Computable f ∧ Function.Injective f ∧ Set.range f = B := by
  obtain ⟨A, -, -, hAcomp, hAlim⟩ := rePred_iff_exists_stages.mp hB
  have hAlim' : stageLimit A = B := by simpa using hAlim
  let P : ℕ → ℕ → Prop := fun seen s ↦
    s.unpair.1 ∈ A s.unpair.2 ∧ seen.testBit s.unpair.1 = false
  have hmemA : ComputablePred fun q : ℕ × ℕ ↦ q.2 ∈ A q.1 :=
    TauCeti.computablePred_mem_of_computable_equivBitIndices hAcomp
  have hunp : Computable fun p : ℕ × ℕ ↦ p.2.unpair :=
    Computable.unpair.comp Computable.snd
  have hP₁ : ComputablePred fun p : ℕ × ℕ ↦ p.2.unpair.1 ∈ A p.2.unpair.2 :=
    (hmemA.decide.comp ((Computable.snd.comp hunp).pair
      (Computable.fst.comp hunp))).computablePred.of_eq fun p ↦ by simp
  have hP₂ : ComputablePred fun p : ℕ × ℕ ↦ p.1.testBit p.2.unpair.1 = false :=
    (Primrec.eq.comp
      (Primrec.nat_testBit.comp Primrec.fst
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
      (Primrec.const false)).computablePred
  have hP_comp : ComputablePred fun p : ℕ × ℕ ↦ P p.1 p.2 := hP₁.and hP₂
  have hP_ex : ∀ seen : ℕ, ∃ s : ℕ, P seen s := by
    intro seen
    obtain ⟨x, hxB, hxNot⟩ :=
      (hBinf.sdiff (Finset.finite_toSet (Finset.equivBitIndices seen))).nonempty
    rw [← hAlim', mem_stageLimit] at hxB
    obtain ⟨t, hxt⟩ := hxB
    have hbit : seen.testBit x = false := by
      simpa using hxNot
    refine ⟨Nat.pair x t, ?_⟩
    simp [P, hxt, hbit]
  let nextStep : ℕ → ℕ := fun seen ↦ Nat.find (hP_ex seen)
  have hNextStep : Computable nextStep := Computable.find hP_comp hP_ex
  let nextElem : ℕ → ℕ := fun seen ↦ (nextStep seen).unpair.1
  have hNextElem : Computable nextElem :=
    Computable.fst.comp (Computable.unpair.comp hNextStep)
  let seenCode : ℕ → ℕ := fun k ↦
    Nat.rec (motive := fun _ ↦ ℕ) 0 (fun _ acc ↦ acc ||| 2 ^ nextElem acc) k
  have hSeenCode : Computable seenCode :=
    Computable.nat_rec Computable.id (Computable.const 0)
      (Primrec.nat_lor.to_comp.comp (Computable.snd.comp Computable.snd)
        (Primrec.nat_pow.to_comp.comp (Computable.const 2)
          (hNextElem.comp (Computable.snd.comp Computable.snd)))).to₂
  let f : ℕ → ℕ := fun k ↦ nextElem (seenCode k)
  have hf : Computable f := hNextElem.comp hSeenCode
  have hbit_iff : ∀ k x : ℕ, (seenCode k).testBit x = true ↔ ∃ j < k, f j = x := by
    intro k x
    induction k with
    | zero => simp [seenCode]
    | succ k ih =>
      change (seenCode k ||| 2 ^ f k).testBit x = true ↔ ∃ j < k + 1, f j = x
      rw [Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow]
      simp only [decide_eq_true_eq, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, Or.inl hj, rfl⟩
        · exact ⟨k, Or.inr rfl, rfl⟩
      · rintro ⟨j, hj | rfl, rfl⟩
        · exact Or.inl ⟨j, hj, rfl⟩
        · exact Or.inr rfl
  have hf_mem : ∀ k : ℕ, f k ∈ B := by
    intro k
    have hspec := (Nat.find_spec (hP_ex (seenCode k))).1
    rw [← hAlim', mem_stageLimit]
    exact ⟨(nextStep (seenCode k)).unpair.2, hspec⟩
  have hf_fresh : ∀ k : ℕ, (seenCode k).testBit (f k) = false :=
    fun k ↦ (Nat.find_spec (hP_ex (seenCode k))).2
  have hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have htrue : (seenCode j).testBit (f j) = true :=
        (hbit_iff j (f j)).mpr ⟨i, hlt, hij⟩
      rw [hf_fresh j] at htrue
      cases htrue
    · rfl
    · have htrue : (seenCode i).testBit (f i) = true :=
        (hbit_iff i (f i)).mpr ⟨j, hgt, hij.symm⟩
      rw [hf_fresh i] at htrue
      cases htrue
  refine ⟨f, hf, hinj, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hf_mem k
  · intro y hyB
    by_contra hyNot
    have hyAll : ∀ j : ℕ, f j ≠ y := fun j hj ↦ hyNot ⟨j, hj⟩
    rw [← hAlim', mem_stageLimit] at hyB
    obtain ⟨t₀, hyt₀⟩ := hyB
    let S : ℕ := Nat.pair y t₀
    have hsub : Set.range f ⊆ Set.Iic S := by
      rintro _ ⟨k, rfl⟩
      have hyBit : (seenCode k).testBit y = false := by
        rw [Bool.eq_false_iff, ne_eq, hbit_iff]
        rintro ⟨j, -, hj⟩
        exact hyAll j hj
      have hPS : P (seenCode k) S := by
        simp [P, S, hyt₀, hyBit]
      have hle : nextStep (seenCode k) ≤ S := Nat.find_min' (hP_ex (seenCode k)) hPS
      exact (Nat.unpair_left_le _).trans hle
    exact Set.infinite_range_of_injective hinj ((Set.finite_Iic S).subset hsub)

/-- A set `B : Set ℕ` is infinite and c.e. if and only if it is the range of an injective
computable function `f : ℕ → ℕ`. -/
theorem infinite_and_rePred_iff_exists_injective_computable_range_eq {B : Set ℕ} :
    (B.Infinite ∧ REPred (· ∈ B)) ↔
      ∃ f : ℕ → ℕ, Computable f ∧ Function.Injective f ∧ Set.range f = B := by
  constructor
  · rintro ⟨hBinf, hB⟩
    exact hBinf.exists_injective_computable_range_eq hB
  · rintro ⟨f, hf, hinj, rfl⟩
    exact ⟨Set.infinite_range_of_injective hinj, hf.rePred_mem_range⟩

end Set

/-! ### Dekker deficiency sets and true stages -/

namespace TauCeti

/-- **Dekker's deficiency set** associated with an enumeration `f : ℕ → ℕ`: the set of stages `n`
for which some later stage `m > n` enumerates a strictly smaller value `f m < f n`. Its complement
`(dekkerDeficiency f)ᶜ` is the set of *true* (non-deficient) stages of `f`. -/
def dekkerDeficiency (f : ℕ → ℕ) : Set ℕ :=
  {n : ℕ | ∃ m > n, f m < f n}

/-- Definitional unfolding of `dekkerDeficiency`. -/
theorem dekkerDeficiency_def (f : ℕ → ℕ) :
    dekkerDeficiency f = {n : ℕ | ∃ m > n, f m < f n} :=
  (rfl)

/-- A stage `n` belongs to `dekkerDeficiency f` if and only if some later stage `m > n` enumerates
a strictly smaller value `f m < f n`. -/
@[simp, grind =]
theorem mem_dekkerDeficiency {f : ℕ → ℕ} {n : ℕ} :
    n ∈ dekkerDeficiency f ↔ ∃ m > n, f m < f n :=
  Iff.rfl

/-- A stage `n` is non-deficient (`n ∉ dekkerDeficiency f`) if and only if `f n ≤ f m` for every
later stage `m > n`. -/
theorem notMem_dekkerDeficiency {f : ℕ → ℕ} {n : ℕ} :
    n ∉ dekkerDeficiency f ↔ ∀ m > n, f n ≤ f m := by
  simp only [mem_dekkerDeficiency, not_exists, not_and, not_lt]

/-- A strictly monotone enumeration has no deficient stages. -/
theorem dekkerDeficiency_eq_empty_of_strictMono {f : ℕ → ℕ} (hf : StrictMono f) :
    dekkerDeficiency f = ∅ := by
  ext n
  simp only [mem_dekkerDeficiency, Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
  intro m hmn
  exact (hf hmn).le

/-- The identity enumeration has empty deficiency set. -/
@[simp]
theorem dekkerDeficiency_id : dekkerDeficiency (id : ℕ → ℕ) = ∅ :=
  dekkerDeficiency_eq_empty_of_strictMono strictMono_id

private theorem computable_swap_zero_one : Computable (Equiv.swap (0 : ℕ) 1 : ℕ → ℕ) := by
  have h0 : ComputablePred fun x : ℕ ↦ x = 0 :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).computablePred
  have h1 : ComputablePred fun x : ℕ ↦ x = 1 :=
    (Primrec.eq.comp Primrec.id (Primrec.const 1)).computablePred
  refine (ComputablePred.ite (Computable.const 1)
    (ComputablePred.ite (Computable.const 0) Computable.id h1) h0).of_eq fun x ↦ ?_
  rcases x with _ | _ | x <;> simp [Equiv.swap_apply_of_ne_of_ne]

/-- Non-vacuity witness: swapping `0` and `1` makes stage `0` deficient (`0 ∈ dekkerDeficiency`). -/
theorem exists_mem_dekkerDeficiency :
    ∃ (f : ℕ → ℕ) (n : ℕ), Computable f ∧ Function.Bijective f ∧ n ∈ dekkerDeficiency f := by
  classical
  refine ⟨Equiv.swap 0 1, 0, computable_swap_zero_one, (Equiv.swap 0 1).bijective, ?_⟩
  rw [mem_dekkerDeficiency]
  exact ⟨1, Nat.zero_lt_one, by simp⟩

/-- Non-tautology witness: for `Equiv.swap 0 1`, stage `1` is a true stage
(`1 ∉ dekkerDeficiency`). -/
theorem exists_notMem_dekkerDeficiency :
    ∃ (f : ℕ → ℕ) (n : ℕ), Computable f ∧ Function.Bijective f ∧
      (dekkerDeficiency f).Nonempty ∧ n ∉ dekkerDeficiency f := by
  classical
  refine ⟨Equiv.swap 0 1, 1, computable_swap_zero_one, (Equiv.swap 0 1).bijective, ⟨0, ?_⟩, ?_⟩
  · rw [mem_dekkerDeficiency]
    exact ⟨1, Nat.zero_lt_one, by simp⟩
  · rw [notMem_dekkerDeficiency]
    intro m hm
    have hm0 : m ≠ 0 := by omega
    have hm1 : m ≠ 1 := by omega
    simp [Equiv.swap_apply_of_ne_of_ne hm0 hm1]

/-- For *every* function `f : ℕ → ℕ` (with no injectivity or computability assumptions), the set
`(dekkerDeficiency f)ᶜ` of true stages is infinite: above any `N`, any stage attaining the minimum
of `f` on `Set.Ioi N` is non-deficient. -/
theorem infinite_compl_dekkerDeficiency (f : ℕ → ℕ) : (dekkerDeficiency f)ᶜ.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  have hne : (f '' Set.Ioi N).Nonempty := ⟨f (N + 1), N + 1, Nat.lt_succ_self N, rfl⟩
  obtain ⟨m₀, hm₀N, hm₀eq⟩ := Nat.sInf_mem hne
  refine ⟨m₀, ?_, hm₀N⟩
  rw [Set.mem_compl_iff, notMem_dekkerDeficiency]
  intro m hm
  rw [hm₀eq]
  exact Nat.sInf_le ⟨m, hm₀N.trans hm, rfl⟩

/-- When `f : ℕ → ℕ` is computable, Dekker's deficiency set `dekkerDeficiency f` is c.e. -/
theorem rePred_mem_dekkerDeficiency {f : ℕ → ℕ} (hf : Computable f) :
    REPred (· ∈ dekkerDeficiency f) := by
  have hgt : ComputablePred fun p : ℕ × ℕ ↦ p.1 < p.2 :=
    (Primrec.nat_lt.comp Primrec.fst Primrec.snd).computablePred
  have hltf : ComputablePred fun p : ℕ × ℕ ↦ f p.2 < f p.1 :=
    (Primrec.nat_lt.decide.to_comp.comp
      (hf.comp Computable.snd) (hf.comp Computable.fst)).computablePred
  exact (ComputablePred.rePred_exists (p := fun n m ↦ n < m ∧ f m < f n) (hgt.and hltf)).of_eq
    fun _ ↦ Iff.rfl

/-- If stage `a` is non-deficient for an injective function `f : ℕ → ℕ`, then `f a < f b` for every
later stage `b > a` (without requiring `b` to be non-deficient). -/
theorem lt_apply_of_notMem_dekkerDeficiency {f : ℕ → ℕ} (hinj : Function.Injective f) {a b : ℕ}
    (ha : a ∉ dekkerDeficiency f) (hab : a < b) : f a < f b :=
  lt_of_le_of_ne ((notMem_dekkerDeficiency.mp ha) b hab) (hinj.ne hab.ne)

/-- An injective function `f : ℕ → ℕ` is strictly monotone on its set of true stages
`(dekkerDeficiency f)ᶜ`. -/
theorem strictMonoOn_compl_dekkerDeficiency {f : ℕ → ℕ} (hinj : Function.Injective f) :
    StrictMonoOn f (dekkerDeficiency f)ᶜ :=
  fun _ ha _ _ hab ↦ lt_apply_of_notMem_dekkerDeficiency hinj ha hab

/-- Along the order-isomorphic enumeration `Nat.nth (· ∈ (dekkerDeficiency f)ᶜ)` of the true stages
of an injective function `f : ℕ → ℕ`, the values of `f` increase strictly. -/
theorem strictMono_comp_nth_compl_dekkerDeficiency {f : ℕ → ℕ} (hinj : Function.Injective f) :
    StrictMono (f ∘ Nat.nth (· ∈ (dekkerDeficiency f)ᶜ)) := by
  have hinf : (Set.ofPred (· ∈ (dekkerDeficiency f)ᶜ)).Infinite :=
    infinite_compl_dekkerDeficiency f
  intro i j hij
  exact strictMonoOn_compl_dekkerDeficiency hinj
    (Nat.nth_mem_of_infinite hinf i)
    (Nat.nth_mem_of_infinite hinf j)
    ((Nat.nth_lt_nth hinf).mpr hij)

/-- At the `k`-th true stage of an injective function `f : ℕ → ℕ`, `f` takes a value at least `k`.
In particular, all values of `f` strictly below `k` must already have been enumerated by the `k`-th
true stage. -/
theorem le_apply_nth_compl_dekkerDeficiency {f : ℕ → ℕ} (hinj : Function.Injective f) (k : ℕ) :
    k ≤ f (Nat.nth (· ∈ (dekkerDeficiency f)ᶜ) k) :=
  (strictMono_comp_nth_compl_dekkerDeficiency hinj).id_le k

/-- **Hyperimmunity of the true stages of a noncomputable c.e. enumeration.** If `f : ℕ → ℕ` is
computable and injective and `Set.range f` is not computable, then no computable function `g`
dominates the principal function `Nat.nth (· ∈ (dekkerDeficiency f)ᶜ)` of
`(dekkerDeficiency f)ᶜ`. -/
theorem exists_lt_nth_compl_dekkerDeficiency {f : ℕ → ℕ} (hf : Computable f)
    (hinj : Function.Injective f) (hnc : ¬ComputablePred (· ∈ Set.range f))
    {g : ℕ → ℕ} (hg : Computable g) :
    ∃ k : ℕ, g k < Nat.nth (· ∈ (dekkerDeficiency f)ᶜ) k := by
  by_contra! hdom
  have hinf : (Set.ofPred (· ∈ (dekkerDeficiency f)ᶜ)).Infinite :=
    infinite_compl_dekkerDeficiency f
  have hiff : ∀ x : ℕ, x ∈ Set.range f ↔ ∃ m < g x + 1, f m = x := by
    intro x
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨m, ?_, rfl⟩
      by_contra hge
      have hgt : Nat.nth (· ∈ (dekkerDeficiency f)ᶜ) (f m) < m := by
        have := hdom (f m)
        omega
      have htrue : Nat.nth (· ∈ (dekkerDeficiency f)ᶜ) (f m) ∉ dekkerDeficiency f :=
        Nat.nth_mem_of_infinite hinf (f m)
      have hlt : f (Nat.nth (· ∈ (dekkerDeficiency f)ᶜ) (f m)) < f m :=
        lt_apply_of_notMem_dekkerDeficiency hinj htrue hgt
      have hge_val := le_apply_nth_compl_dekkerDeficiency hinj (f m)
      omega
    · rintro ⟨m, -, rfl⟩
      exact ⟨m, rfl⟩
  have heq : ComputablePred fun p : ℕ × ℕ ↦ f p.2 = p.1 :=
    (Primrec.eq.decide.to_comp.comp
      (hf.comp Computable.snd) Computable.fst).computablePred
  have hbnd : ComputablePred fun p : ℕ × ℕ ↦ ∃ m < p.2, f m = p.1 :=
    ComputablePred.exists_lt (p := fun x m ↦ f m = x) heq
  have hdec : ComputablePred (· ∈ Set.range f) :=
    (hbnd.decide.comp
      (Computable.id.pair (Computable.succ.comp hg))).computablePred.of_eq fun x ↦ by
        simp [hiff x]
  exact hnc hdec

/-! ### Permitting and Turing equivalence -/

/-- For an injective function `f : ℕ → ℕ`, a stage `n` is deficient if and only if some number
`y < f n` belongs to `Set.range f` without having appeared among `f 0, …, f n`. -/
theorem mem_dekkerDeficiency_iff_exists_lt {f : ℕ → ℕ} (hinj : Function.Injective f) (n : ℕ) :
    n ∈ dekkerDeficiency f ↔ ∃ y < f n, y ∈ Set.range f ∧ ∀ j < n + 1, f j ≠ y := by
  constructor
  · rintro ⟨m, hmn, hfm⟩
    refine ⟨f m, hfm, ⟨m, rfl⟩, fun j hj hfj ↦ ?_⟩
    have hjm : j = m := hinj hfj
    omega
  · rintro ⟨_, hlt, ⟨m, rfl⟩, hnot⟩
    refine ⟨m, ?_, hlt⟩
    by_contra hle
    exact hnot m (by omega) rfl

private lemma use_eq_zero_of_evaln_none {k : ℕ} {c : Oracle.Single.Code} {n : ℕ}
    {d : Oracle.Single.Code.Halt} (h : Oracle.Single.Code.evaln (fun _ ↦ none) k c n = some d) :
    d.use = 0 := by
  induction k generalizing c n d with
  | zero => simp at h
  | succ k ihk =>
    induction c generalizing n d with
    | zero => obtain ⟨-, rfl⟩ := Oracle.Single.Code.evaln_succ_zero_eq_some.mp h; rfl
    | succ => obtain ⟨-, rfl⟩ := Oracle.Single.Code.evaln_succ_succ_eq_some.mp h; rfl
    | left => obtain ⟨-, rfl⟩ := Oracle.Single.Code.evaln_succ_left_eq_some.mp h; rfl
    | right => obtain ⟨-, rfl⟩ := Oracle.Single.Code.evaln_succ_right_eq_some.mp h; rfl
    | oracle =>
      obtain ⟨-, _, hy, -⟩ := Oracle.Single.Code.evaln_succ_oracle_eq_some.mp h
      simp at hy
    | pair _ _ ihf ihg =>
      obtain ⟨-, df, dg, hdf, hdg, rfl⟩ := Oracle.Single.Code.evaln_succ_pair_eq_some.mp h
      simp [ihf hdf, ihg hdg]
    | comp _ _ ihf ihg =>
      obtain ⟨-, dg, df, hdg, hdf, rfl⟩ := Oracle.Single.Code.evaln_succ_comp_eq_some.mp h
      simp [ihg hdg, ihf hdf]
    | prec _ _ ihf ihg =>
      rw [← Nat.pair_unpair n] at h
      generalize n.unpair.1 = a, n.unpair.2 = m at h
      cases m with
      | zero => exact ihf (Oracle.Single.Code.evaln_succ_prec_zero_eq_some.mp h).2
      | succ _ =>
        obtain ⟨-, di, d', hdi, hd', rfl⟩ := Oracle.Single.Code.evaln_succ_prec_succ_eq_some.mp h
        simp [ihk hdi, ihg hd']
    | rfind' _ ihf =>
      rw [← Nat.pair_unpair n] at h
      obtain ⟨-, dx, hdx, ⟨-, rfl⟩ | ⟨-, d', hd', rfl⟩⟩ :=
        Oracle.Single.Code.evaln_succ_rfind'_eq_some.mp h
      · exact ihf (d := dx) hdx
      · simp [ihf (d := dx) hdx, ihk hd']

private lemma exists_code_evalHalt_eq_zero {g : ℕ → ℕ} (hg : Computable g) :
    ∃ c : Oracle.Single.Code, ∀ (O : ℕ →. ℕ) (n : ℕ),
      PaperLib.Oracle.Single.Code.evalHalt O c n = Part.some ⟨g n, 0⟩ := by
  obtain ⟨c, hc⟩ :=
    Oracle.Single.Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.mp hg.partrec)
  refine ⟨c, fun O n ↦ ?_⟩
  let O₀ : ℕ →. ℕ := fun _ ↦ Part.none
  have heval : Oracle.Single.Code.eval O₀ c n = Part.some (g n) := by
    rw [hc O₀]
    rfl
  have hdom : (PaperLib.Oracle.Single.Code.evalHalt O₀ c n).Dom := by
    rw [PaperLib.Oracle.Single.Code.dom_evalHalt_iff, heval]
    trivial
  have hd : (PaperLib.Oracle.Single.Code.evalHalt O₀ c n).get hdom ∈
      PaperLib.Oracle.Single.Code.evalHalt O₀ c n := Part.get_mem hdom
  have hout : ((PaperLib.Oracle.Single.Code.evalHalt O₀ c n).get hdom).output = g n := by
    have hmem := PaperLib.Oracle.Single.Code.output_mem_eval hd
    rwa [heval, Part.mem_some_iff] at hmem
  obtain ⟨k, hk⟩ := PaperLib.Oracle.Single.Code.mem_evalHalt_iff.mp hd
  rw [PaperLib.Oracle.Single.Code.partAnswers_none] at hk
  have huse : ((PaperLib.Oracle.Single.Code.evalHalt O₀ c n).get hdom).use = 0 :=
    use_eq_zero_of_evaln_none hk
  have hext : (PaperLib.Oracle.Single.Code.evalHalt O₀ c n).get hdom = ⟨g n, 0⟩ :=
    Oracle.Single.Code.Halt.ext hout huse
  have hd₀ :
      (⟨g n, 0⟩ : Oracle.Single.Code.Halt) ∈ PaperLib.Oracle.Single.Code.evalHalt O₀ c n :=
    hext ▸ hd
  exact Part.eq_some_iff.mpr (PaperLib.Oracle.Single.Code.mem_evalHalt_of_use_eq_zero O hd₀ rfl)

private lemma evalHalt_prec_zero (O : ℕ →. ℕ) (cf cg : Oracle.Single.Code) (a : ℕ) :
    PaperLib.Oracle.Single.Code.evalHalt O (.prec cf cg) (Nat.pair a 0) =
      PaperLib.Oracle.Single.Code.evalHalt O cf a := by
  ext d
  simp only [PaperLib.Oracle.Single.Code.mem_evalHalt_iff]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp at hk
    | succ k => exact ⟨k + 1, (Oracle.Single.Code.evaln_succ_prec_zero_eq_some.mp hk).2⟩
  · rintro ⟨k, hk⟩
    refine ⟨max k (Nat.pair a 0) + 1, Oracle.Single.Code.evaln_succ_prec_zero_eq_some.mpr
      ⟨le_max_right _ _, Oracle.Single.Code.evaln_mono ?_ hk⟩⟩
    omega

private lemma evalHalt_prec_succ_of_eq_some {O : ℕ →. ℕ} {cf cg : Oracle.Single.Code} {a m : ℕ}
    {di d' : Oracle.Single.Code.Halt}
    (hdi : PaperLib.Oracle.Single.Code.evalHalt O (.prec cf cg) (Nat.pair a m) = Part.some di)
    (hd' : PaperLib.Oracle.Single.Code.evalHalt O cg (Nat.pair a (Nat.pair m di.output)) =
      Part.some d') :
    PaperLib.Oracle.Single.Code.evalHalt O (.prec cf cg) (Nat.pair a (m + 1)) =
      Part.some ⟨d'.output, max di.use d'.use⟩ := by
  rw [Part.eq_some_iff, PaperLib.Oracle.Single.Code.mem_evalHalt_iff] at hdi hd' ⊢
  obtain ⟨k₁, hk₁⟩ := hdi
  obtain ⟨k₂, hk₂⟩ := hd'
  let K := max (max k₁ k₂) (Nat.pair a (m + 1))
  exact ⟨K + 1, Oracle.Single.Code.evaln_succ_prec_succ_eq_some.mpr
    ⟨by omega, di, d', Oracle.Single.Code.evaln_mono (by omega) hk₁,
      Oracle.Single.Code.evaln_mono (by omega) hk₂, rfl⟩⟩

/-- **Bounded-use permitting reduction (`D(f) ≤_wtt range f` with use bound `f n`).** For any
injective computable enumeration `f : ℕ → ℕ`, there exists a single-oracle program `c` that
computes `(dekkerDeficiency f).oracle` from `(Set.range f).oracle` with oracle use bounded by
`f n` at every input `n`. -/
theorem exists_code_eval_eq_dekkerDeficiency_and_evalUse_le {f : ℕ → ℕ} (hf : Computable f)
    (hinj : Function.Injective f) :
    ∃ c : Oracle.Single.Code,
      Oracle.Single.Code.eval (Set.range f).oracle c = (dekkerDeficiency f).oracle ∧
      ∀ n u, u ∈ PaperLib.Oracle.Single.Code.evalUse (Set.range f).oracle c n → u ≤ f n := by
  classical
  have heq : ComputablePred fun p : ℕ × ℕ ↦ f p.2 = p.1 :=
    (Primrec.eq.decide.to_comp.comp
      (hf.comp Computable.snd) Computable.fst).computablePred
  have hbnd : ComputablePred fun p : ℕ × ℕ ↦ ∃ j < p.2, f j = p.1 :=
    ComputablePred.exists_lt (p := fun x j ↦ f j = x) heq
  have hseen : ComputablePred fun p : ℕ × ℕ ↦ ∃ j < p.1 + 1, f j = p.2 :=
    (hbnd.decide.comp
      (Computable.snd.pair (Computable.succ.comp Computable.fst))).computablePred
  have hfreshPred : ComputablePred fun p : ℕ × ℕ ↦ ∀ j < p.1 + 1, f j ≠ p.2 :=
    hseen.not.of_eq fun p ↦ by simp
  let freshInd : ℕ → ℕ → ℕ := fun n y ↦ if ∀ j < n + 1, f j ≠ y then 1 else 0
  have hfresh : Computable₂ freshInd :=
    (hfreshPred.decide.cond (Computable.const 1) (Computable.const 0)).to₂.of_eq
      fun ⟨n, y⟩ ↦ Bool.cond_decide _ 1 0
  let combFn : ℕ → ℕ := fun w ↦
    max w.unpair.1.unpair.2.unpair.2
      (min w.unpair.2 (freshInd w.unpair.1.unpair.1 w.unpair.1.unpair.2.unpair.1))
  have hp₁ : Primrec fun w : ℕ ↦ w.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hp₂ : Primrec fun w : ℕ ↦ w.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp hp₁)
  have hcomb : Computable combFn :=
    Primrec.nat_max.to_comp.comp (Primrec.snd.comp (Primrec.unpair.comp hp₂)).to_comp
      (Primrec.nat_min.to_comp.comp (Primrec.snd.comp Primrec.unpair).to_comp
        (hfresh.comp (Primrec.fst.comp (Primrec.unpair.comp hp₁)).to_comp
          (Primrec.fst.comp (Primrec.unpair.comp hp₂)).to_comp))
  obtain ⟨cComb, hcComb⟩ := exists_code_evalHalt_eq_zero hcomb
  obtain ⟨cPair, hcPair⟩ := exists_code_evalHalt_eq_zero
    (Primrec₂.natPair.to_comp.comp Computable.id hf : Computable fun n ↦ Nat.pair n (f n))
  let qY : Oracle.Single.Code := .comp .oracle (.comp .left .right)
  let argCode : Oracle.Single.Code := .pair (.pair .left .right) qY
  let stepQ : Oracle.Single.Code := .comp cComb argCode
  let scanCode : Oracle.Single.Code := .prec .zero stepQ
  let c : Oracle.Single.Code := .comp scanCode cPair
  let cand : ℕ → ℕ → ℕ := fun n y ↦ min ((Set.range f).indicator 1 y) (freshInd n y)
  have hstepQ : ∀ n y acc : ℕ,
      PaperLib.Oracle.Single.Code.evalHalt (Set.range f).oracle stepQ
          (Nat.pair n (Nat.pair y acc)) =
        Part.some ⟨max acc (cand n y), y + 1⟩ := by
    intro n y acc
    simp [stepQ, argCode, qY, hcComb, combFn, cand]
  have hscan : ∀ n m : ℕ,
      PaperLib.Oracle.Single.Code.evalHalt (Set.range f).oracle scanCode (Nat.pair n m) =
        Part.some ⟨if ∃ y < m, y ∈ Set.range f ∧ ∀ j < n + 1, f j ≠ y then 1 else 0, m⟩ := by
    intro n m
    induction m with
    | zero =>
      rw [evalHalt_prec_zero, PaperLib.Oracle.Single.Code.evalHalt_zero]
      simp
    | succ b ih =>
      rw [evalHalt_prec_succ_of_eq_some ih (hstepQ n b _)]
      congr 1
      refine Oracle.Single.Code.Halt.ext ?_ (Nat.max_eq_right b.le_succ)
      dsimp only
      by_cases hex : ∃ y < b, y ∈ Set.range f ∧ ∀ j < n + 1, f j ≠ y
      · have hcand_le : cand n b ≤ 1 :=
          (min_le_left _ _).trans (by by_cases hb : b ∈ Set.range f <;> simp [hb])
        have hex' : ∃ y < b + 1, y ∈ Set.range f ∧ ∀ j < n + 1, f j ≠ y := by
          obtain ⟨y, hyb, hy⟩ := hex
          exact ⟨y, Nat.lt_succ_of_lt hyb, hy⟩
        rw [ite_eq_left hex, ite_eq_left hex', max_eq_left hcand_le]
      · rw [ite_eq_right hex]
        by_cases hb : b ∈ Set.range f ∧ ∀ j < n + 1, f j ≠ b
        · have hcand_one : cand n b = 1 := by
            dsimp only [cand, freshInd]
            rw [Set.indicator_of_mem hb.1, ite_eq_left hb.2]
            rfl
          have hex' : ∃ y < b + 1, y ∈ Set.range f ∧ ∀ j < n + 1, f j ≠ y :=
            ⟨b, Nat.lt_succ_self b, hb⟩
          rw [hcand_one, ite_eq_left hex']
          rfl
        · have hcand_zero : cand n b = 0 := by
            dsimp only [cand, freshInd]
            by_cases hbr : b ∈ Set.range f
            · have hbf : ¬∀ j < n + 1, f j ≠ b := fun h ↦ hb ⟨hbr, h⟩
              rw [Set.indicator_of_mem hbr, ite_eq_right hbf]
              rfl
            · rw [Set.indicator_of_notMem hbr]
              exact Nat.zero_min _
          have hex' : ¬∃ y < b + 1, y ∈ Set.range f ∧ ∀ j < n + 1, f j ≠ y := by
            rintro ⟨y, hyb, hy⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hyb with hlt | rfl
            · exact hex ⟨y, hlt, hy⟩
            · exact hb hy
          rw [hcand_zero, ite_eq_right hex']
          rfl
  have hc_halt : ∀ n : ℕ,
      PaperLib.Oracle.Single.Code.evalHalt (Set.range f).oracle c n =
        Part.some ⟨(dekkerDeficiency f).indicator 1 n, f n⟩ := by
    intro n
    dsimp only [c]
    rw [PaperLib.Oracle.Single.Code.evalHalt_comp, hcPair, Part.bind_some, hscan, Part.map_some]
    congr 1
    refine Oracle.Single.Code.Halt.ext ?_ (Nat.zero_max (f n))
    dsimp only
    have hiff := mem_dekkerDeficiency_iff_exists_lt hinj n
    by_cases hn : n ∈ dekkerDeficiency f
    · rw [ite_eq_left (hiff.mp hn), Set.indicator_of_mem hn]
      rfl
    · rw [ite_eq_right (mt hiff.mpr hn), Set.indicator_of_notMem hn]
  refine ⟨c, funext fun n ↦ ?_, fun n u hu ↦ ?_⟩
  · rw [← PaperLib.Oracle.Single.Code.map_output_evalHalt, hc_halt, Part.map_some, Set.oracle_apply]
  · rw [PaperLib.Oracle.Single.Code.evalUse_def, hc_halt, Part.map_some, Part.mem_some_iff] at hu
    exact hu.le

/-- **Permitting reduction (`dekkerDeficiency f ≤ᵀ Set.range f`).** For an injective computable
enumeration `f : ℕ → ℕ`, deciding whether `n ∈ dekkerDeficiency f` reduces to checking whether
`Set.range f` contains any value `y < f n` not yet enumerated in `f 0, …, f n`. -/
theorem turingReducible_dekkerDeficiency_range {f : ℕ → ℕ} (hf : Computable f)
    (hinj : Function.Injective f) :
    (dekkerDeficiency f).oracle ≤ᵀ (Set.range f).oracle := by
  obtain ⟨c, hc, -⟩ := exists_code_eval_eq_dekkerDeficiency_and_evalUse_le hf hinj
  exact Oracle.Single.Code.turingReducible_iff_exists_code.mpr ⟨c, hc⟩

/-- **True-stage bounding reduction (`Set.range f ≤ᵀ dekkerDeficiency f`).** For an injective
computable enumeration `f : ℕ → ℕ`, an oracle for `dekkerDeficiency f` computes for each `x` a true
stage `n ∉ dekkerDeficiency f` with `x < f n`, reducing `x ∈ Set.range f` to the bounded search
`∃ k ≤ n, f k = x`. -/
theorem turingReducible_range_dekkerDeficiency {f : ℕ → ℕ} (hf : Computable f)
    (hinj : Function.Injective f) :
    (Set.range f).oracle ≤ᵀ (dekkerDeficiency f).oracle := by
  classical
  rw [Set.turingReducible_iff_computableIn_indicator]
  have hinf : (Set.ofPred (· ∈ (dekkerDeficiency f)ᶜ)).Infinite :=
    infinite_compl_dekkerDeficiency f
  have hex : ∀ x : ℕ, ∃ n : ℕ, n ∉ dekkerDeficiency f ∧ x < f n := by
    intro x
    let n := Nat.nth (· ∈ (dekkerDeficiency f)ᶜ) (x + 1)
    have hn : n ∉ dekkerDeficiency f := Nat.nth_mem_of_infinite hinf (x + 1)
    have hle : x + 1 ≤ f n := le_apply_nth_compl_dekkerDeficiency hinj (x + 1)
    exact ⟨n, hn, by omega⟩
  let cert : ℕ → ℕ → ℕ := fun x n ↦
    if (dekkerDeficiency f).indicator 1 n = 0 ∧ x < f n then 0 else 1
  have hcert_zero : ComputableIn₂ {(dekkerDeficiency f).oracle}
      (fun x n : ℕ ↦ decide ((dekkerDeficiency f).indicator 1 n = 0)) :=
    (Primrec.eq.decide.computableIn).comp
      (((dekkerDeficiency f).computableIn_indicator.comp ComputableIn.snd).pair
        (ComputableIn.const 0))
  have hcert_lt : ComputableIn₂ {(dekkerDeficiency f).oracle}
      (fun x n : ℕ ↦ decide (x < f n)) :=
    (Primrec.nat_lt.decide.computableIn).comp
      (ComputableIn.fst.pair (hf.computableIn.comp ComputableIn.snd))
  have hcert : ComputableIn₂ {(dekkerDeficiency f).oracle} cert :=
    RecursiveIn.of_eq
      ((Primrec.cond (Primrec.and.comp Primrec.fst Primrec.snd)
        (Primrec.const 0) (Primrec.const 1)).computableIn.comp
        (hcert_zero.pair hcert_lt))
      fun ⟨x, n⟩ ↦ by
        simp only [Part.some_inj, cert]
        by_cases h1 : n ∈ dekkerDeficiency f <;>
          by_cases h2 : x < f n <;> simp [h1, h2]
  let stageBound : ℕ → ℕ := fun x ↦ Nat.find (hex x)
  have hbound : ComputableIn {(dekkerDeficiency f).oracle} stageBound := by
    apply RecursiveIn.iff_nat.2
    refine (ComputableIn₂.iff_nat.1 hcert).rfind.of_eq_tot fun x ↦ ?_
    refine (Nat.mem_rfind (p := fun n : ℕ ↦
      (fun m ↦ decide (m = 0)) <$>
        Part.some (cert (Nat.pair x n).unpair.1 (Nat.pair x n).unpair.2))).2 ?_
    constructor
    · have hspec : stageBound x ∉ dekkerDeficiency f ∧ x < f (stageBound x) :=
        Nat.find_spec (hex x)
      have hcond : (dekkerDeficiency f).indicator 1 (stageBound x) = 0 ∧
          x < f (stageBound x) :=
        ⟨Set.indicator_of_notMem hspec.1 1, hspec.2⟩
      have hcert_eq : cert x (stageBound x) = 0 := ite_eq_left hcond
      change true ∈ Part.map (fun m ↦ decide (m = 0))
        (Part.some (cert (Nat.pair x (stageBound x)).unpair.1
          (Nat.pair x (stageBound x)).unpair.2))
      rw [Nat.unpair_pair, hcert_eq, Part.map_some]
      exact Part.mem_some true
    · intro m hm
      have hmin : ¬(m ∉ dekkerDeficiency f ∧ x < f m) := Nat.find_min (hex x) hm
      have hcond : ¬((dekkerDeficiency f).indicator 1 m = 0 ∧ x < f m) := by
        rintro ⟨hind, hlt⟩
        apply hmin
        refine ⟨fun hmD ↦ ?_, hlt⟩
        rw [Set.indicator_of_mem hmD] at hind
        exact one_ne_zero hind
      have hcert_eq : cert x m = 1 := ite_eq_right hcond
      change false ∈ Part.map (fun m ↦ decide (m = 0))
        (Part.some (cert (Nat.pair x m).unpair.1 (Nat.pair x m).unpair.2))
      rw [Nat.unpair_pair, hcert_eq, Part.map_some]
      exact Part.mem_some false
  have heq : ComputablePred fun p : ℕ × ℕ ↦ f p.2 = p.1 :=
    (Primrec.eq.decide.to_comp.comp
      (hf.comp Computable.snd) Computable.fst).computablePred
  have hbnd : ComputablePred fun p : ℕ × ℕ ↦ ∃ k < p.2, f k = p.1 :=
    ComputablePred.exists_lt (p := fun x k ↦ f k = x) heq
  let bndInd : ℕ → ℕ → ℕ := fun x b ↦ if ∃ k < b, f k = x then 1 else 0
  have hbndInd : Computable₂ bndInd :=
    (hbnd.decide.cond (Computable.const 1) (Computable.const 0)).to₂.of_eq
      fun ⟨x, b⟩ ↦ Bool.cond_decide _ 1 0
  have hcomp : ComputableIn {(dekkerDeficiency f).oracle}
      (fun x : ℕ ↦ bndInd x (stageBound x + 1)) :=
    hbndInd.computableIn.comp
      (ComputableIn.id.pair (Primrec.succ.computableIn.comp hbound))
  refine RecursiveIn.of_eq hcomp fun x ↦ ?_
  simp only [Part.some_inj, bndInd]
  have hiff : (∃ k < stageBound x + 1, f k = x) ↔ x ∈ Set.range f := by
    constructor
    · rintro ⟨k, -, rfl⟩
      exact ⟨k, rfl⟩
    · intro hxR
      obtain ⟨k, hfk⟩ := hxR
      refine ⟨k, ?_, hfk⟩
      by_contra hge
      have hspec : stageBound x ∉ dekkerDeficiency f ∧ x < f (stageBound x) :=
        Nat.find_spec (hex x)
      have hgt : stageBound x < k := by omega
      have hle : f (stageBound x) ≤ f k := (notMem_dekkerDeficiency.mp hspec.1) k hgt
      omega
  by_cases hx : x ∈ Set.range f
  · rw [ite_eq_left (hiff.mpr hx), Set.indicator_of_mem hx]
    rfl
  · rw [ite_eq_right (mt hiff.mp hx), Set.indicator_of_notMem hx]

/-- **Dekker's Turing equivalence theorem.** For every injective computable function `f : ℕ → ℕ`,
Dekker's deficiency set `dekkerDeficiency f` has the same Turing degree as `Set.range f`. -/
theorem turingEquivalent_dekkerDeficiency_range {f : ℕ → ℕ} (hf : Computable f)
    (hinj : Function.Injective f) :
    (dekkerDeficiency f).oracle ≡ᵀ (Set.range f).oracle :=
  ⟨turingReducible_dekkerDeficiency_range hf hinj,
    turingReducible_range_dekkerDeficiency hf hinj⟩

/-- In Mathlib's quotient `TuringDegree`, `dekkerDeficiency f` and `Set.range f` represent the
same degree for every injective computable `f : ℕ → ℕ`. -/
theorem toAntisymmetrization_oracle_dekkerDeficiency {f : ℕ → ℕ} (hf : Computable f)
    (hinj : Function.Injective f) :
    toAntisymmetrization TuringReducible (dekkerDeficiency f).oracle =
      toAntisymmetrization TuringReducible (Set.range f).oracle :=
  Quotient.sound (turingEquivalent_dekkerDeficiency_range hf hinj)

end TauCeti
