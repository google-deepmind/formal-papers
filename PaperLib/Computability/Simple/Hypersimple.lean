module

public import PaperLib.Computability.Simple.Permitting
public import Mathlib.Combinatorics.Colex
public import TauCeti.Computability.Simple.Post

import PaperLib.Computability.Simple.EffectiveSimple
import TauCeti.Computability.Partrec.FiniteSet
import TauCeti.Computability.RE

/-!
# Principal Functions, Strong Arrays, Hyperimmune Sets, and Hypersimple Sets

This module develops the theory of principal functions of infinite sets of natural numbers,
disjoint strong arrays of canonical binary finite-set codes, hyperimmune sets, and hypersimple
sets, culminating in the Kuznecov–Medvedev–Uspenskii strong-array characterization, finite
modification invariance, Dekker's deficiency-set theorem for hypersimple sets, and Post's strict
separation between simple and hypersimple sets.

1. **Principal functions and infinite computable subsets**:
   For an infinite set `X : Set ℕ`, Mathlib's `Nat.nth (· ∈ X)` is its strictly increasing
   principal function. We characterize `Nat.nth (· ∈ X) n ≤ B` via the prefix counting bound
   `n < (X ∩ Set.Iic B).ncard` (`Set.Infinite.nth_le_iff_lt_ncard_inter_Iic`), show that the range
   of any strictly monotone computable function `f : ℕ → ℕ` is computable with principal function
   `f` (`StrictMono.computablePred_mem_range`, `StrictMono.nth_mem_range`), prove that an infinite
   set is computable if and only if its principal function is computable
   (`Set.Infinite.computablePred_iff_computable_nth`), show that every infinite c.e. set contains
   an infinite computable subset (`Set.Infinite.exists_computablePred_subset_of_rePred`), and
   characterize immunity via infinite computable subsets (`Set.immune_iff_forall_computablePred`).
2. **Disjoint strong arrays, hyperimmunity, and hypersimplicity**:
   Using `Finset.equivBitIndices` as the canonical binary finite-set coding, we define disjoint
   strong arrays (`TauCeti.IsDisjointStrongArray`), hyperimmune sets (`Set.Hyperimmune`), and
   hypersimple sets (`Set.Hypersimple`), together with explicit positive and negative witnesses.
3. **Kuznecov–Medvedev–Uspenskii strong-array characterization**:
   An infinite set is hyperimmune if and only if it is disjoint from at least one member of every
   disjoint strong array (`Set.hyperimmune_iff_forall_isDisjointStrongArray`), and a c.e. coinfinite
   set is hypersimple if and only if it contains at least one member of every disjoint strong array
   (`Set.hypersimple_iff_forall_isDisjointStrongArray`).
4. **Implications, finite-modification invariance, Dekker's deficiency theorem, and Post's strict
   separation**:
   Every hyperimmune set is immune (`Set.Hyperimmune.immune`) and every hypersimple set is simple
   (`Set.Hypersimple.simple`). Both classes are invariant under finite set modifications
   (`Set.hyperimmune_congr_symmDiff_finite`, `Set.hypersimple_congr_symmDiff_finite`), non-vacuous
   via Dekker's deficiency set `TauCeti.dekkerDeficiency`
   (`TauCeti.hyperimmune_compl_dekkerDeficiency`, `TauCeti.hypersimple_dekkerDeficiency`,
   `Set.exists_hypersimple`, `Set.exists_hyperimmune`), and strictly contained in the immune and
   simple sets because `TauCeti.postSimpleSet` satisfies `Nat.nth (· ∈ postSimpleSetᶜ) n ≤ 2 * n`
   (`TauCeti.nth_compl_postSimpleSet_le`, `TauCeti.not_hypersimple_postSimpleSet`,
   `Set.exists_simple_and_not_hypersimple`).

## Main declarations

- `Set.Infinite.nth_le_iff_lt_ncard_inter_Iic`: prefix-cardinality characterization of the
  principal function `Nat.nth (· ∈ X)` of an infinite set `X`.
- `StrictMono.computablePred_mem_range`, `StrictMono.nth_mem_range`: the range of a strictly
  monotone computable function `f : ℕ → ℕ` is computable and has principal function `f`.
- `Set.Infinite.computablePred_iff_computable_nth`: an infinite set of natural numbers is
  computable if and only if its principal function is computable.
- `Set.Infinite.exists_computablePred_subset_of_rePred`: every infinite c.e. set of natural numbers
  contains an infinite computable subset.
- `Set.immune_iff_forall_computablePred`: a set of natural numbers is immune if and only if it is
  infinite and contains no infinite computable subset.
- `TauCeti.IsDisjointStrongArray`: predicate on `u : ℕ → ℕ` asserting that `u` is computable and
  `n ↦ Finset.equivBitIndices (u n)` is a pairwise disjoint family of nonempty finite sets.
- `Set.Hyperimmune`, `Set.Hypersimple`: hyperimmune and hypersimple sets of natural numbers.
- `Set.hyperimmune_iff_forall_isDisjointStrongArray`,
  `Set.hypersimple_iff_forall_isDisjointStrongArray`: Kuznecov–Medvedev–Uspenskii disjoint
  strong-array characterizations of hyperimmunity and hypersimplicity.
- `Set.Hyperimmune.immune`, `Set.Hypersimple.simple`: hyperimmune sets are immune and hypersimple
  sets are simple.
- `Set.Hyperimmune.diff_finite`, `Set.Hyperimmune.union_finite`,
  `Set.hyperimmune_congr_symmDiff_finite`, `Set.Hypersimple.union_finite`,
  `Set.Hypersimple.diff_finite`, `Set.hypersimple_congr_symmDiff_finite`: closure of hyperimmune
  and hypersimple sets under finite modifications.
- `TauCeti.nth_compl_postSimpleSet_le`, `TauCeti.not_hyperimmune_compl_postSimpleSet`,
  `TauCeti.not_hypersimple_postSimpleSet`: linear bound on the principal function of the complement
  of Post's simple set and refutation of its hypersimplicity.
- `TauCeti.hyperimmune_compl_dekkerDeficiency`, `TauCeti.hypersimple_dekkerDeficiency`,
  `TauCeti.simple_dekkerDeficiency`: Dekker's deficiency set of an injective computable enumeration
  with noncomputable range has hyperimmune complement and is hypersimple (hence simple).
- `Set.exists_immune_and_not_hyperimmune`, `Set.exists_simple_and_not_hypersimple`: strict
  separation of hyperimmunity from immunity and hypersimplicity from simplicity.
-/

public section

open Function

/-! ### Infinite Computable Subsets and the Principal Function -/

namespace StrictMono

/-- Membership in the range of a strictly monotone computable function `f : ℕ → ℕ` is computable
(with `(Set.range f).Infinite` via `Set.infinite_range_of_injective hf.injective`), because
`k ≤ f k` restricts `f k = x` to indices `k < x + 1`. -/
theorem computablePred_mem_range {f : ℕ → ℕ} (hf : StrictMono f) (hf_comp : Computable f) :
    ComputablePred (· ∈ Set.range f) := by
  have heq : ComputablePred (fun p : ℕ × ℕ ↦ f p.2 = p.1) :=
    (Primrec.eq.decide.to_comp.comp (hf_comp.comp Computable.snd) Computable.fst).computablePred
  have hex : ComputablePred (fun x : ℕ ↦ ∃ k < x + 1, f k = x) :=
    ((ComputablePred.exists_lt (p := fun x k ↦ f k = x) heq).decide.comp
      (Computable.id.pair Primrec.succ.to_comp)).computablePred
  refine hex.of_eq fun x ↦ ?_
  constructor
  · rintro ⟨k, -, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, Nat.lt_succ_of_le (hf.id_le k), rfl⟩

/-- The principal function `Nat.nth (· ∈ Set.range f)` of the range of a strictly monotone
function `f : ℕ → ℕ` equals `f`. -/
theorem nth_mem_range {f : ℕ → ℕ} (hf : StrictMono f) :
    Nat.nth (· ∈ Set.range f) = f := by
  ext n
  have h := Nat.nth_comp_of_strictMono (p := (· ∈ Set.range f)) (n := n) hf (fun _ hk ↦ hk)
    fun hfi ↦ absurd hfi (Set.infinite_range_of_injective hf.injective)
  simpa using h.symm

end StrictMono

namespace Set

/-- For an infinite set `X : Set ℕ`, the `n`-th element `Nat.nth (· ∈ X) n` is at most `B` if and
only if strictly more than `n` elements of `X` lie in the closed interval `Set.Iic B`. -/
theorem Infinite.nth_le_iff_lt_ncard_inter_Iic {X : Set ℕ} (hX : X.Infinite) {n B : ℕ} :
    Nat.nth (· ∈ X) n ≤ B ↔ n < (X ∩ Set.Iic B).ncard := by
  classical
  have hX' : (Set.ofPred (· ∈ X)).Infinite := hX
  rw [← Nat.lt_succ_iff, ← Nat.lt_nth_iff_count_lt hX', Nat.count_eq_card_filter_range]
  have hcoe : ((Finset.range (B + 1)).filter (· ∈ X) : Set ℕ) = X ∩ Set.Iic B := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Set.mem_inter_iff, Set.mem_Iic, and_comm]
  rw [← Set.ncard_coe_finset, hcoe]

/-- An infinite set `X : Set ℕ` is computable if and only if its principal function
`Nat.nth (· ∈ X)` is computable. -/
theorem Infinite.computablePred_iff_computable_nth {X : Set ℕ} (hX : X.Infinite) :
    ComputablePred (· ∈ X) ↔ Computable (Nat.nth (· ∈ X)) := by
  classical
  have hX' : (Set.ofPred (· ∈ X)).Infinite := hX
  constructor
  · intro hc
    have hEx0 : ∃ m, m ∈ X := hX.nonempty
    have hExStep : ∀ b : ℕ, ∃ m, b < m ∧ m ∈ X := fun b ↦ by
      obtain ⟨m, hmX, hbm⟩ := hX.exists_gt b
      exact ⟨m, hbm, hmX⟩
    let step : ℕ → ℕ := fun b ↦ Nat.find (hExStep b)
    have hStepComp : Computable step := by
      refine Computable.find ?_ hExStep
      exact Primrec.nat_lt.computablePred.and (hc.decide.comp Computable.snd).computablePred
    let g : ℕ → ℕ :=
      fun n ↦ Nat.rec (motive := fun _ ↦ ℕ) (Nat.find hEx0) (fun _ ih ↦ step ih) n
    have hgComp : Computable g :=
      Computable.nat_rec (h := fun _ p ↦ step p.2) Computable.id
        (Computable.const (Nat.find hEx0))
        (hStepComp.comp (Computable.snd.comp Computable.snd)).to₂
    refine hgComp.of_eq fun n ↦ ?_
    induction n with
    | zero =>
      simpa [g] using (Nat.nth_zero_of_exists (p := (· ∈ X)) hEx0).symm
    | succ n ih =>
      have hspec := Nat.find_spec (hExStep (g n))
      have hmin : ∀ m, m < step (g n) → ¬(g n < m ∧ m ∈ X) :=
        fun m hm ↦ Nat.find_min (hExStep (g n)) hm
      change step (g n) = Nat.nth (· ∈ X) (n + 1)
      apply le_antisymm
      · refine not_lt.1 fun hlt ↦ ?_
        have hmem : Nat.nth (· ∈ X) (n + 1) ∈ X := Nat.nth_mem_of_infinite hX' (n + 1)
        have hgt : g n < Nat.nth (· ∈ X) (n + 1) := by
          rw [ih]
          exact (Nat.nth_lt_nth hX').2 (Nat.lt_succ_self n)
        exact hmin _ hlt ⟨hgt, hmem⟩
      · rw [Nat.nth_add_one_le_iff hX' hspec.2, ← ih]
        exact hspec.1
  · intro hnth
    exact ((Nat.nth_strictMono hX').computablePred_mem_range hnth).of_eq fun x ↦ by
      rw [Nat.range_nth_of_infinite hX', Set.mem_ofPred_eq]

/-- Every infinite c.e. set of natural numbers contains an infinite computable subset. -/
theorem Infinite.exists_computablePred_subset_of_rePred {W : Set ℕ} (hWinf : W.Infinite)
    (hW : REPred (· ∈ W)) :
    ∃ C : Set ℕ, C ⊆ W ∧ C.Infinite ∧ ComputablePred (· ∈ C) := by
  classical
  obtain ⟨A, -, -, hAcomp, hAlim⟩ := TauCeti.Enumeration.rePred_iff_exists_stages.1 hW
  have hAmem : ComputablePred (fun p : ℕ × ℕ ↦ p.2 ∈ A p.1) :=
    TauCeti.computablePred_mem_of_computable_equivBitIndices hAcomp
  have hEx0 : ∃ m : ℕ, m.unpair.2 ∈ A m.unpair.1 := by
    obtain ⟨x, hxW⟩ := hWinf.nonempty
    have hxLim : x ∈ TauCeti.Enumeration.stageLimit A := by rwa [hAlim]
    obtain ⟨s, hs⟩ := TauCeti.Enumeration.mem_stageLimit.1 hxLim
    exact ⟨Nat.pair s x, by simpa [Nat.unpair_pair] using hs⟩
  have hExStep : ∀ b : ℕ, ∃ m : ℕ, b < m.unpair.2 ∧ m.unpair.2 ∈ A m.unpair.1 := fun b ↦ by
    obtain ⟨x, hxW, hbx⟩ := hWinf.exists_gt b
    have hxLim : x ∈ TauCeti.Enumeration.stageLimit A := by rwa [hAlim]
    obtain ⟨s, hs⟩ := TauCeti.Enumeration.mem_stageLimit.1 hxLim
    exact ⟨Nat.pair s x, by simp [Nat.unpair_pair, hbx, hs]⟩
  have hPredComp : ComputablePred
      (fun p : ℕ × ℕ ↦ p.1 < p.2.unpair.2 ∧ p.2.unpair.2 ∈ A p.2.unpair.1) := by
    have hlt : ComputablePred (fun p : ℕ × ℕ ↦ p.1 < p.2.unpair.2) :=
      (Primrec.nat_lt.decide.to_comp.comp Computable.fst
        (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd))).computablePred
    have hmem : ComputablePred (fun p : ℕ × ℕ ↦ p.2.unpair.2 ∈ A p.2.unpair.1) :=
      (hAmem.decide.comp (Primrec.unpair.to_comp.comp Computable.snd)).computablePred
    exact hlt.and hmem
  let step : ℕ → ℕ := fun b ↦ (Nat.find (hExStep b)).unpair.2
  have hStepComp : Computable step :=
    (Primrec.snd.to_comp.comp Primrec.unpair.to_comp).comp (Computable.find hPredComp hExStep)
  let g : ℕ → ℕ :=
    fun n ↦ Nat.rec (motive := fun _ ↦ ℕ) (Nat.find hEx0).unpair.2 (fun _ ih ↦ step ih) n
  have hgComp : Computable g :=
    Computable.nat_rec (h := fun _ p ↦ step p.2) Computable.id
      (Computable.const (Nat.find hEx0).unpair.2)
      (hStepComp.comp (Computable.snd.comp Computable.snd)).to₂
  have hgMono : StrictMono g :=
    strictMono_nat_of_lt_succ fun n ↦ (Nat.find_spec (hExStep (g n))).1
  have hgMem : ∀ n, g n ∈ W := by
    intro n
    have hlim : g n ∈ TauCeti.Enumeration.stageLimit A := by
      cases n with
      | zero => exact TauCeti.Enumeration.mem_stageLimit.2 ⟨_, Nat.find_spec hEx0⟩
      | succ n => exact TauCeti.Enumeration.mem_stageLimit.2 ⟨_, (Nat.find_spec (hExStep (g n))).2⟩
    rwa [hAlim] at hlim
  exact ⟨Set.range g, Set.range_subset_iff.2 hgMem,
    Set.infinite_range_of_injective hgMono.injective,
    hgMono.computablePred_mem_range hgComp⟩

/-- A set of natural numbers is immune if and only if it is infinite and contains no infinite
computable subset. -/
theorem immune_iff_forall_computablePred {X : Set ℕ} :
    X.Immune ↔ X.Infinite ∧ ∀ C : Set ℕ, ComputablePred (· ∈ C) → C.Infinite → ¬C ⊆ X := by
  constructor
  · intro hX
    exact ⟨hX.infinite, fun C hC hCinf ↦ hX.not_subset C hC.to_re hCinf⟩
  · rintro ⟨hXinf, hno⟩
    refine ⟨hXinf, fun W hW hWinf hWX ↦ ?_⟩
    obtain ⟨C, hCW, hCinf, hCcomp⟩ := hWinf.exists_computablePred_subset_of_rePred hW
    exact hno C hCcomp hCinf (hCW.trans hWX)

end Set

/-! ### Disjoint Strong Arrays -/

namespace TauCeti

/-- A function `u : ℕ → ℕ` is a **disjoint strong array** (with respect to the canonical binary
finite-set coding `Finset.equivBitIndices`) if `u` is computable and the decoded finite sets
`Finset.equivBitIndices (u n)` are nonempty and pairwise disjoint. -/
def IsDisjointStrongArray (u : ℕ → ℕ) : Prop :=
  Computable u ∧ (∀ n, (Finset.equivBitIndices (u n)).Nonempty) ∧
    Pairwise (Disjoint on fun n ↦ Finset.equivBitIndices (u n))

/-- Definitional equality for `TauCeti.IsDisjointStrongArray`. -/
theorem isDisjointStrongArray_def (u : ℕ → ℕ) :
    IsDisjointStrongArray u =
      (Computable u ∧ (∀ n, (Finset.equivBitIndices (u n)).Nonempty) ∧
        Pairwise (Disjoint on fun n ↦ Finset.equivBitIndices (u n))) := by
  rfl

/-- Equivalence characterization of `TauCeti.IsDisjointStrongArray`. -/
@[simp, grind =]
theorem isDisjointStrongArray_iff {u : ℕ → ℕ} :
    IsDisjointStrongArray u ↔
      Computable u ∧ (∀ n, (Finset.equivBitIndices (u n)).Nonempty) ∧
        Pairwise (Disjoint on fun n ↦ Finset.equivBitIndices (u n)) := by
  rfl

/-- The singleton binary codes `n ↦ 2 ^ n` (decoding to `{n}`) form a disjoint strong array. -/
theorem isDisjointStrongArray_two_pow : IsDisjointStrongArray (fun n ↦ 2 ^ n) := by
  refine ⟨(Primrec.nat_pow.comp (Primrec.const 2) Primrec.id).to_comp, fun n ↦ ⟨n, by simp⟩,
    fun i j hij ↦ ?_⟩
  simp [Function.onFun, Finset.equivBitIndices_apply, hij]

/-- The constant zero function `fun _ ↦ 0` (decoding everywhere to `∅`) is not a disjoint strong
array. -/
theorem not_isDisjointStrongArray_const_zero : ¬IsDisjointStrongArray (fun _ ↦ 0) := by
  intro h
  obtain ⟨x, hx⟩ := h.2.1 0
  simp at hx

/-- Non-vacuity witness: there exists a disjoint strong array. -/
theorem exists_isDisjointStrongArray : ∃ u : ℕ → ℕ, IsDisjointStrongArray u :=
  ⟨fun n ↦ 2 ^ n, isDisjointStrongArray_two_pow⟩

/-- Non-tautology witness: there exists a function `ℕ → ℕ` that is not a disjoint strong array. -/
theorem exists_not_isDisjointStrongArray : ∃ u : ℕ → ℕ, ¬IsDisjointStrongArray u :=
  ⟨fun _ ↦ 0, not_isDisjointStrongArray_const_zero⟩

/-- Disjoint strong arrays are closed under precomposition with injective computable functions. -/
theorem IsDisjointStrongArray.comp_injective {u g : ℕ → ℕ} (hu : IsDisjointStrongArray u)
    (hg : Computable g) (hinj : Function.Injective g) : IsDisjointStrongArray (u ∘ g) :=
  ⟨hu.1.comp hg, fun n ↦ hu.2.1 (g n), fun _ _ hij ↦ hu.2.2 (hinj.ne hij)⟩

end TauCeti

/-! ### Hyperimmune Sets, Hypersimple Sets, and Strong-Array Characterizations -/

namespace Set

/-- A set `X : Set ℕ` is **hyperimmune** if it is infinite and no total computable function
`f : ℕ → ℕ` dominates its principal function `Nat.nth (· ∈ X)` everywhere. -/
def Hyperimmune (X : Set ℕ) : Prop :=
  X.Infinite ∧ ∀ f : ℕ → ℕ, Computable f → ∃ n : ℕ, f n < Nat.nth (· ∈ X) n

/-- Definitional equality for `Set.Hyperimmune`. -/
theorem hyperimmune_def (X : Set ℕ) :
    X.Hyperimmune =
      (X.Infinite ∧ ∀ f : ℕ → ℕ, Computable f → ∃ n : ℕ, f n < Nat.nth (· ∈ X) n) := by
  rfl

/-- Equivalence characterization of `Set.Hyperimmune`. -/
@[simp, grind =]
theorem hyperimmune_iff {X : Set ℕ} :
    X.Hyperimmune ↔ X.Infinite ∧ ∀ f : ℕ → ℕ, Computable f → ∃ n : ℕ, f n < Nat.nth (· ∈ X) n := by
  rfl

/-- Equivalent non-domination formulation of `Set.Hyperimmune`: `X` is infinite and there is no
computable function `f : ℕ → ℕ` satisfying `∀ n, Nat.nth (· ∈ X) n ≤ f n`. -/
theorem hyperimmune_iff_not_exists_computable_dominate {X : Set ℕ} :
    X.Hyperimmune ↔
      X.Infinite ∧ ¬∃ f : ℕ → ℕ, Computable f ∧ ∀ n : ℕ, Nat.nth (· ∈ X) n ≤ f n := by
  rw [hyperimmune_iff]
  push Not
  rfl

/-- A set `A : Set ℕ` is **hypersimple** if it is c.e. (`REPred (· ∈ A)`) and its complement `Aᶜ`
is hyperimmune. -/
def Hypersimple (A : Set ℕ) : Prop :=
  REPred (· ∈ A) ∧ Aᶜ.Hyperimmune

/-- Definitional equality for `Set.Hypersimple`. -/
theorem hypersimple_def (A : Set ℕ) :
    A.Hypersimple = (REPred (· ∈ A) ∧ Aᶜ.Hyperimmune) := by
  rfl

/-- Equivalence characterization of `Set.Hypersimple`. -/
@[simp, grind =]
theorem hypersimple_iff {A : Set ℕ} :
    A.Hypersimple ↔ REPred (· ∈ A) ∧ Aᶜ.Hyperimmune := by
  rfl

/-- **Kuznecov–Medvedev–Uspenskii strong-array characterization of hyperimmunity.** A set `X` of
natural numbers is hyperimmune if and only if it is infinite and for every disjoint strong array
`u`, some decoded finite set `Finset.equivBitIndices (u n)` is disjoint from `X`. -/
theorem hyperimmune_iff_forall_isDisjointStrongArray {X : Set ℕ} :
    X.Hyperimmune ↔ X.Infinite ∧ ∀ u : ℕ → ℕ, TauCeti.IsDisjointStrongArray u →
      ∃ n : ℕ, Disjoint (Finset.equivBitIndices (u n) : Set ℕ) X := by
  constructor
  · rintro ⟨hX, hdom⟩
    refine ⟨hX, fun u ⟨huComp, _, huDisj⟩ ↦ ?_⟩
    classical
    let f : ℕ → ℕ := fun n ↦
      Nat.rec (motive := fun _ ↦ ℕ) (u 0) (fun k acc ↦ max acc (u (k + 1))) n
    have hfComp : Computable f := by
      have hstep : Computable fun p : ℕ × (ℕ × ℕ) ↦ max p.2.2 (u (p.2.1 + 1)) :=
        Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
          (huComp.comp (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))
      exact Computable.nat_rec Computable.id (Computable.const (u 0)) hstep.to₂
    have hfBound : ∀ n i, i ≤ n → u i ≤ f n := by
      intro n
      induction n with
      | zero =>
        intro i hi
        obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
        exact le_rfl
      | succ n ih =>
        intro i hi
        rcases hi.eq_or_lt with rfl | hlt
        · exact le_max_right _ _
        · exact (ih i (Nat.le_of_lt_succ hlt)).trans (le_max_left _ _)
    obtain ⟨n, hfn⟩ := hdom f hfComp
    by_contra! hmeet
    have hex : ∀ i : Fin (n + 1), ∃ x, x ∈ Finset.equivBitIndices (u i.val) ∧ x ∈ X := fun i ↦ by
      simpa only [Finset.mem_coe] using Set.not_disjoint_iff.1 (hmeet i.val)
    let pick : Fin (n + 1) → ℕ := fun i ↦ (hex i).choose
    have hpickD : ∀ i : Fin (n + 1), pick i ∈ Finset.equivBitIndices (u i.val) :=
      fun i ↦ (hex i).choose_spec.1
    have hpickX : ∀ i : Fin (n + 1), pick i ∈ X :=
      fun i ↦ (hex i).choose_spec.2
    have hpickInj : Function.Injective pick := by
      intro i j hij
      by_contra hne
      exact Finset.disjoint_left.1 (huDisj (Fin.val_ne_of_ne hne)) (hpickD i) (hij ▸ hpickD j)
    have hpickLe : ∀ i : Fin (n + 1), pick i ≤ f n := by
      intro i
      have hbit : pick i ∈ (u i.val).bitIndices := by
        simpa [Finset.equivBitIndices_apply] using hpickD i
      have hui : pick i ≤ u i.val :=
        ((pick i).lt_two_pow_self.trans_le (Nat.two_pow_le_of_mem_bitIndices hbit)).le
      exact hui.trans (hfBound n i.val (Nat.le_of_lt_succ i.isLt))
    have hsub : (Finset.univ.image pick : Set ℕ) ⊆ X ∩ Set.Iic (f n) := by
      rintro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact ⟨hpickX i, hpickLe i⟩
    have hcard : n < (X ∩ Set.Iic (f n)).ncard := by
      have : n + 1 ≤ (X ∩ Set.Iic (f n)).ncard := by
        calc n + 1 = (Finset.univ : Finset (Fin (n + 1))).card := by simp
          _ = (Finset.univ.image pick).card := (Finset.card_image_of_injective _ hpickInj).symm
          _ = ((Finset.univ.image pick : Finset ℕ) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
          _ ≤ (X ∩ Set.Iic (f n)).ncard :=
            Set.ncard_le_ncard hsub ((Set.finite_Iic _).inter_of_right _)
      omega
    exact hfn.not_ge (hX.nth_le_iff_lt_ncard_inter_Iic.2 hcard)
  · rintro ⟨hX, harray⟩
    refine ⟨hX, fun f hf ↦ ?_⟩
    by_contra! hdom
    classical
    have hX' : (Set.ofPred (· ∈ X)).Infinite := hX
    let bound : ℕ → ℕ := fun m ↦
      Nat.rec (motive := fun _ ↦ ℕ) 0 (fun _ b ↦ max b (f b) + 1) m
    have hboundComp : Computable bound := by
      have hstep : Computable fun p : ℕ × (ℕ × ℕ) ↦ max p.2.2 (f p.2.2) + 1 :=
        Primrec.succ.to_comp.comp
          (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
            (hf.comp (Computable.snd.comp Computable.snd)))
      exact Computable.nat_rec Computable.id (Computable.const 0) hstep.to₂
    have hboundStrict : StrictMono bound :=
      strictMono_nat_of_lt_succ fun m ↦ Nat.lt_succ_of_le (le_max_left _ _)
    let u : ℕ → ℕ := fun m ↦
      Nat.ldiff (Finset.equivBitIndices.symm (Finset.range (bound (m + 1))))
        (Finset.equivBitIndices.symm (Finset.range (bound m)))
    have hcodeRange : Computable fun m ↦ Finset.equivBitIndices.symm (Finset.range m) :=
      Primrec.equivBitIndices_symm_range.to_comp
    have huComp : Computable u :=
      Primrec.nat_ldiff.to_comp.comp
        (hcodeRange.comp (hboundComp.comp Primrec.succ.to_comp))
        (hcodeRange.comp hboundComp)
    have huEq : ∀ m, Finset.equivBitIndices (u m) =
        Finset.range (bound (m + 1)) \ Finset.range (bound m) := fun m ↦ by
      rw [Finset.equivBitIndices_ldiff, Finset.equivBitIndices.apply_symm_apply,
        Finset.equivBitIndices.apply_symm_apply]
    have huArr : TauCeti.IsDisjointStrongArray u := by
      refine ⟨huComp, fun m ↦ ?_, fun i j hij ↦ ?_⟩
      · rw [huEq]
        exact ⟨bound m, Finset.mem_sdiff.2
          ⟨Finset.mem_range.2 (hboundStrict (Nat.lt_succ_self m)), by simp⟩⟩
      · rw [Function.onFun, huEq, huEq, Finset.disjoint_left]
        intro x hxi hxj
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hxi hxj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hle : bound (i + 1) ≤ bound j := hboundStrict.monotone hlt
          omega
        · have hle : bound (j + 1) ≤ bound i := hboundStrict.monotone hgt
          omega
    obtain ⟨m, hdisj⟩ := harray u huArr
    have hbm : bound m ≤ Nat.nth (· ∈ X) (bound m) := (Nat.nth_strictMono hX').id_le (bound m)
    have hle : Nat.nth (· ∈ X) (bound m) < bound (m + 1) := by
      have hdom_bm : Nat.nth (· ∈ X) (bound m) ≤ f (bound m) := hdom (bound m)
      have hsucc : bound (m + 1) = max (bound m) (f (bound m)) + 1 := rfl
      omega
    have hmemD : Nat.nth (· ∈ X) (bound m) ∈ Finset.equivBitIndices (u m) := by
      rw [huEq, Finset.mem_sdiff, Finset.mem_range, Finset.mem_range]
      omega
    have hmemX : Nat.nth (· ∈ X) (bound m) ∈ X := Nat.nth_mem_of_infinite hX' (bound m)
    exact Set.disjoint_left.1 hdisj hmemD hmemX

/-- **Strong-array characterization of hypersimplicity.** A set `A` of natural numbers is
hypersimple if and only if it is c.e., coinfinite, and contains at least one member
`Finset.equivBitIndices (u n)` of every disjoint strong array `u`. -/
theorem hypersimple_iff_forall_isDisjointStrongArray {A : Set ℕ} :
    A.Hypersimple ↔ REPred (· ∈ A) ∧ Aᶜ.Infinite ∧ ∀ u : ℕ → ℕ, TauCeti.IsDisjointStrongArray u →
      ∃ n : ℕ, (Finset.equivBitIndices (u n) : Set ℕ) ⊆ A := by
  rw [hypersimple_iff, hyperimmune_iff_forall_isDisjointStrongArray]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun u ↦ imp_congr_right
    fun _ ↦ exists_congr fun n ↦ ?_
  exact Set.disjoint_compl_right_iff_subset

/-! ### Implications and Finite-Modification Closure -/

/-- Every hyperimmune set of natural numbers is immune. -/
theorem Hyperimmune.immune {X : Set ℕ} (hX : X.Hyperimmune) : X.Immune := by
  rw [immune_iff_forall_computablePred]
  refine ⟨hX.1, fun C hC hCinf hCX ↦ ?_⟩
  have hCnthComp : Computable (Nat.nth (· ∈ C)) :=
    (hCinf.computablePred_iff_computable_nth).1 hC
  obtain ⟨n, hn⟩ := hX.2 (Nat.nth (· ∈ C)) hCnthComp
  have hCinf' : (Set.ofPred (· ∈ C)).Infinite := hCinf
  have hle : Nat.nth (· ∈ X) n ≤ Nat.nth (· ∈ C) n :=
    Nat.nth_le_of_strictMonoOn_of_mapsTo (Nat.nth (· ∈ C))
      (fun k _ ↦ hCX (Nat.nth_mem_of_infinite hCinf' k))
      ((Nat.nth_strictMono hCinf').strictMonoOn _)
  exact hn.not_ge hle

/-- Every hypersimple set of natural numbers is simple. -/
theorem Hypersimple.simple {A : Set ℕ} (hA : A.Hypersimple) : A.Simple :=
  ⟨hA.1, hA.2.immune⟩

/-- No hyperimmune set is c.e. -/
theorem Hyperimmune.not_rePred {X : Set ℕ} (hX : X.Hyperimmune) : ¬REPred (· ∈ X) :=
  hX.immune.not_rePred

/-- No hypersimple set is computable. -/
theorem Hypersimple.not_computablePred {A : Set ℕ} (hA : A.Hypersimple) :
    ¬ComputablePred (· ∈ A) :=
  hA.simple.not_computablePred

/-- Removing a finite set from a hyperimmune set yields a hyperimmune set. -/
theorem Hyperimmune.diff_finite {X F : Set ℕ} (hX : X.Hyperimmune) (hF : F.Finite) :
    (X \ F).Hyperimmune := by
  have hInf : (X \ F).Infinite := hX.1.sdiff hF
  refine ⟨hInf, fun f hf ↦ ?_⟩
  obtain ⟨n, hn⟩ := hX.2 f hf
  refine ⟨n, hn.trans_le ?_⟩
  have hInf' : (Set.ofPred (· ∈ X \ F)).Infinite := hInf
  exact Nat.nth_le_of_strictMonoOn_of_mapsTo (Nat.nth (· ∈ X \ F))
    (fun k _ ↦ Set.sdiff_subset (Nat.nth_mem_of_infinite hInf' k))
    ((Nat.nth_strictMono hInf').strictMonoOn _)

/-- Adjoining a finite set to a hyperimmune set yields a hyperimmune set. -/
theorem Hyperimmune.union_finite {X F : Set ℕ} (hX : X.Hyperimmune) (hF : F.Finite) :
    (X ∪ F).Hyperimmune := by
  rw [hyperimmune_iff_forall_isDisjointStrongArray] at hX ⊢
  refine ⟨hX.1.mono Set.subset_union_left, fun u hu ↦ ?_⟩
  classical
  let bad : Set ℕ := {n | ¬Disjoint (Finset.equivBitIndices (u n) : Set ℕ) F}
  have hbadFin : bad.Finite := by
    have hchoose : ∀ n : bad, ∃ x ∈ F, x ∈ Finset.equivBitIndices (u n.val) := fun n ↦ by
      obtain ⟨x, hxD, hxF⟩ := Set.not_disjoint_iff.1 n.property
      exact ⟨x, hxF, Finset.mem_coe.1 hxD⟩
    let φ : bad → F := fun n ↦ ⟨(hchoose n).choose, (hchoose n).choose_spec.1⟩
    have hφInj : Function.Injective φ := by
      intro a b hab
      by_contra hne
      have habVal : (hchoose a).choose = (hchoose b).choose := congrArg Subtype.val hab
      exact Finset.disjoint_left.1 (hu.2.2 (Subtype.coe_ne_coe.2 hne))
        (hchoose a).choose_spec.2 (habVal ▸ (hchoose b).choose_spec.2)
    have : Finite F := hF.to_subtype
    have : Finite bad := Finite.of_injective φ hφInj
    exact Set.toFinite bad
  obtain ⟨B, hB⟩ := hbadFin.bddAbove
  let g : ℕ → ℕ := fun n ↦ n + (B + 1)
  have hgComp : Computable g :=
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const (B + 1))
  have hgInj : Function.Injective g := add_left_injective (B + 1)
  obtain ⟨m, hmX⟩ := hX.2 (u ∘ g) (hu.comp_injective hgComp hgInj)
  refine ⟨g m, Set.disjoint_union_right.2 ⟨hmX, ?_⟩⟩
  by_contra hnotDisj
  have hle : g m ≤ B := hB hnotDisj
  change m + (B + 1) ≤ B at hle
  omega

/-- Hyperimmunity is invariant under finite symmetric difference. -/
theorem hyperimmune_congr_symmDiff_finite {X Y : Set ℕ} (h : (symmDiff X Y).Finite) :
    X.Hyperimmune ↔ Y.Hyperimmune := by
  have hXY : (X \ Y).Finite := h.subset le_sup_left
  have hYX : (Y \ X).Finite := h.subset le_sup_right
  have heqY : Y = (X \ (X \ Y)) ∪ (Y \ X) := by
    ext x
    by_cases hxX : x ∈ X <;> by_cases hxY : x ∈ Y <;> simp [hxX, hxY]
  have heqX : X = (Y \ (Y \ X)) ∪ (X \ Y) := by
    ext x
    by_cases hxX : x ∈ X <;> by_cases hxY : x ∈ Y <;> simp [hxX, hxY]
  constructor
  · intro hX
    rw [heqY]
    exact (hX.diff_finite hXY).union_finite hYX
  · intro hY
    rw [heqX]
    exact (hY.diff_finite hYX).union_finite hXY

/-- Adjoining a finite set to a hypersimple set yields a hypersimple set. -/
theorem Hypersimple.union_finite {A F : Set ℕ} (hA : A.Hypersimple) (hF : F.Finite) :
    (A ∪ F).Hypersimple := by
  refine ⟨(hA.simple.union_finite hF).rePred, ?_⟩
  have hcompl : (A ∪ F)ᶜ = Aᶜ \ F := by
    ext x
    simp
  rw [hcompl]
  exact hA.2.diff_finite hF

/-- Removing a finite set from a hypersimple set yields a hypersimple set. -/
theorem Hypersimple.diff_finite {A F : Set ℕ} (hA : A.Hypersimple) (hF : F.Finite) :
    (A \ F).Hypersimple := by
  refine ⟨hA.1.and hF.computablePred_mem.not.to_re, ?_⟩
  have hcompl : (A \ F)ᶜ = Aᶜ ∪ F := by
    ext x
    by_cases hxA : x ∈ A <;> by_cases hxF : x ∈ F <;> simp [hxA, hxF]
  rw [hcompl]
  exact hA.2.union_finite hF

/-- Hypersimplicity is invariant under finite symmetric difference. -/
theorem hypersimple_congr_symmDiff_finite {A B : Set ℕ} (h : (symmDiff A B).Finite) :
    A.Hypersimple ↔ B.Hypersimple := by
  have hAB : (A \ B).Finite := h.subset le_sup_left
  have hBA : (B \ A).Finite := h.subset le_sup_right
  have heqB : B = (A \ (A \ B)) ∪ (B \ A) := by
    ext x
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  have heqA : A = (B \ (B \ A)) ∪ (A \ B) := by
    ext x
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  constructor
  · intro hA
    rw [heqB]
    exact (hA.diff_finite hAB).union_finite hBA
  · intro hB
    rw [heqA]
    exact (hB.diff_finite hBA).union_finite hAB

end Set

/-! ### Strict Separation via Post's Simple Set and Dekker's Deficiency Set -/

namespace TauCeti

/-- The `n`-th element of the complement of Post's simple set is at most `2 * n`, because
`|postSimpleSet ∩ [0, 2n]| ≤ n` leaves at least `n + 1` elements of `postSimpleSetᶜ` in
`[0, 2n]`. -/
theorem nth_compl_postSimpleSet_le (n : ℕ) : Nat.nth (· ∈ postSimpleSetᶜ) n ≤ 2 * n := by
  rw [infinite_compl_postSimpleSet.nth_le_iff_lt_ncard_inter_Iic]
  have hfinA : (postSimpleSet ∩ Set.Iic (2 * n)).Finite := (Set.finite_Iic _).inter_of_right _
  have hfinAc : (postSimpleSetᶜ ∩ Set.Iic (2 * n)).Finite := (Set.finite_Iic _).inter_of_right _
  have hdisj : Disjoint (postSimpleSet ∩ Set.Iic (2 * n)) (postSimpleSetᶜ ∩ Set.Iic (2 * n)) :=
    Set.disjoint_left.2 fun _ hA hAc ↦ hAc.1 hA.1
  have hunion : (postSimpleSet ∩ Set.Iic (2 * n)) ∪ (postSimpleSetᶜ ∩ Set.Iic (2 * n)) =
      Set.Iic (2 * n) := by
    rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
  have hsum : (postSimpleSet ∩ Set.Iic (2 * n)).ncard +
      (postSimpleSetᶜ ∩ Set.Iic (2 * n)).ncard = 2 * n + 1 := by
    have hcardIic : (Set.Iic (2 * n)).ncard = 2 * n + 1 := by
      rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
    rw [← Set.ncard_union_eq hdisj hfinA hfinAc, hunion, hcardIic]
  have hle := ncard_postSimpleSet_inter_Iic_le n
  omega

/-- The complement of Post's simple set is not hyperimmune, as `n ↦ 2 * n` is computable and
dominates its principal function everywhere. -/
theorem not_hyperimmune_compl_postSimpleSet : ¬postSimpleSetᶜ.Hyperimmune := by
  intro h
  have hcomp : Computable (fun n : ℕ ↦ 2 * n) :=
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp
  obtain ⟨n, hn⟩ := h.2 (fun n ↦ 2 * n) hcomp
  exact hn.not_ge (nth_compl_postSimpleSet_le n)

/-- Post's simple set is not hypersimple. -/
theorem not_hypersimple_postSimpleSet : ¬postSimpleSet.Hypersimple :=
  fun h ↦ not_hyperimmune_compl_postSimpleSet h.2

/-- **Hyperimmunity of Dekker true stages.** If `f : ℕ → ℕ` is computable and injective and its
range is not computable, then the complement `(dekkerDeficiency f)ᶜ` of true stages is
hyperimmune. -/
theorem hyperimmune_compl_dekkerDeficiency {f : ℕ → ℕ} (hf : Computable f)
    (hinj : Function.Injective f) (hnc : ¬ComputablePred (· ∈ Set.range f)) :
    (dekkerDeficiency f)ᶜ.Hyperimmune :=
  Set.hyperimmune_iff.mpr ⟨infinite_compl_dekkerDeficiency f,
    fun _ hg ↦ exists_lt_nth_compl_dekkerDeficiency hf hinj hnc hg⟩

/-- **Dekker's hypersimplicity theorem.** If `f : ℕ → ℕ` is computable and injective and its range
is not computable, then Dekker's deficiency set `dekkerDeficiency f` is hypersimple. -/
theorem hypersimple_dekkerDeficiency {f : ℕ → ℕ} (hf : Computable f)
    (hinj : Function.Injective f) (hnc : ¬ComputablePred (· ∈ Set.range f)) :
    (dekkerDeficiency f).Hypersimple :=
  Set.hypersimple_iff.mpr ⟨rePred_mem_dekkerDeficiency hf,
    hyperimmune_compl_dekkerDeficiency hf hinj hnc⟩

/-- **Simplicity of Dekker's deficiency set.** If `f : ℕ → ℕ` is computable and injective and
`Set.range f` is not computable, then `dekkerDeficiency f` is a simple set. -/
theorem simple_dekkerDeficiency {f : ℕ → ℕ} (hf : Computable f) (hinj : Function.Injective f)
    (hnc : ¬ComputablePred (· ∈ Set.range f)) :
    (dekkerDeficiency f).Simple :=
  (hypersimple_dekkerDeficiency hf hinj hnc).simple

end TauCeti

namespace Set

/-- **Dekker's existence theorem**: there exists a hypersimple set of natural numbers. -/
theorem exists_hypersimple : ∃ A : Set ℕ, A.Hypersimple := by
  have hPostInf : TauCeti.postSimpleSet.Infinite := fun hfin ↦
    TauCeti.simple_postSimpleSet.not_computablePred hfin.computablePred_mem
  obtain ⟨f, hfComp, hfInj, hfRange⟩ :=
    hPostInf.exists_injective_computable_range_eq TauCeti.rePred_mem_postSimpleSet
  exact ⟨TauCeti.dekkerDeficiency f, TauCeti.hypersimple_dekkerDeficiency hfComp hfInj
    (hfRange.symm ▸ TauCeti.simple_postSimpleSet.not_computablePred)⟩

/-- Non-vacuity witness: there exists a hyperimmune set of natural numbers. -/
theorem exists_hyperimmune : ∃ X : Set ℕ, X.Hyperimmune := by
  obtain ⟨A, hA⟩ := exists_hypersimple
  exact ⟨Aᶜ, hA.2⟩

/-- Strict separation of immunity and hyperimmunity: there exists an immune set of natural numbers
that is not hyperimmune. -/
theorem exists_immune_and_not_hyperimmune : ∃ X : Set ℕ, X.Immune ∧ ¬X.Hyperimmune :=
  ⟨TauCeti.postSimpleSetᶜ, TauCeti.simple_postSimpleSet.immune_compl,
    TauCeti.not_hyperimmune_compl_postSimpleSet⟩

/-- **Post's strict separation**: there exists a simple set of natural numbers that is not
hypersimple. -/
theorem exists_simple_and_not_hypersimple : ∃ A : Set ℕ, A.Simple ∧ ¬A.Hypersimple :=
  ⟨TauCeti.postSimpleSet, TauCeti.simple_postSimpleSet, TauCeti.not_hypersimple_postSimpleSet⟩

/-- Non-tautology witness: there exists a set of natural numbers that is not hyperimmune. -/
theorem exists_not_hyperimmune : ∃ X : Set ℕ, ¬X.Hyperimmune :=
  ⟨TauCeti.postSimpleSetᶜ, TauCeti.not_hyperimmune_compl_postSimpleSet⟩

/-- Non-tautology witness: there exists a set of natural numbers that is not hypersimple. -/
theorem exists_not_hypersimple : ∃ A : Set ℕ, ¬A.Hypersimple :=
  ⟨TauCeti.postSimpleSet, TauCeti.not_hypersimple_postSimpleSet⟩

end Set
