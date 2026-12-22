module

public import PaperLib.SetTheory.IteratedProperForcing.CompleteEmbedding
public import PaperLib.SetTheory.IteratedProperForcing.ProperForcingAxiom
public import PaperLib.SetTheory.IteratedProperForcing.ProperStage
public import PaperLib.Topology.Cardinal.OmegaOneFree

import PaperLib.SetTheory.Forcing.CrossIntersectingClique
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Rat.Encodable

/-!
# Boolean-Valued $\sigma$-Separation and Todorčević's Cross-Intersecting Proper Poset

This module develops set-theoretic and Boolean-valued $\sigma$-separation for $\omega_1$-indexed
pairs of subsets of $\mathbb{N}$ together with Todorčević's proper two-step forcing theorem
producing uncountable cross-intersecting subfamilies from non-$\sigma$-separated disjoint pairs:

1. **Set-theoretic exact, mod-finite, and strong $\sigma$-separation (`namespace Set`)**:
   - `Set.IsSigmaSeparated`, `Set.IsModFiniteSigmaSeparated`, and
     `Set.IsStronglyNonSigmaSeparated`, each equipped with its `_def` and `@[simp, grind =]` `_iff`
     characterization.
   - `Set.IsSigmaSeparated.isModFiniteSigmaSeparated`,
     `Set.IsStronglyNonSigmaSeparated.not_isModFiniteSigmaSeparated`,
     `Set.IsStronglyNonSigmaSeparated.not_isSigmaSeparated`, and
     `Set.isSigmaSeparated_iff_isModFiniteSigmaSeparated` (equivalence of exact and mod-finite
     $\sigma$-separation on countable domains for disjoint pairs).
2. **Boolean-valued $\sigma$-separation over complete Boolean algebras (`namespace Forcing`)**:
   - `Forcing.bvExactSeparates` and `Forcing.bvModFiniteSeparates` on arbitrary complete Boolean
     algebras `B`, together with `Forcing.bvExactSeparates_le_bvModFiniteSeparates`,
     `Forcing.exists_bvModFiniteSeparates_le_bvExactSeparates`, and
     `Forcing.forall_bvExactSeparates_eq_bot_iff` proving via finite Boolean case-splitting that
     exact and mod-finite Boolean non-$\sigma$-separation coincide whenever `a α n ⊓ b α n = ⊥`.
   - Ground-set Boolean embedding `Forcing.bvOfSet` and the two-valued characterization over
     `RegularOpenAlgebra PUnit.{u + 1}` (`Forcing.forall_bvModFiniteSeparates_punit_eq_bot_iff`).
3. **Dedekind-cut base case and hypothesis-sharpness counterexample (standard Lean axioms)**:
   - Unconditional rational Dedekind-cut pre-gap base case
     (`Forcing.exists_dedekind_nonSigmaSeparated_crossIntersecting_base`): at every universe level
     `u`, there exists a disjoint non-$\sigma$-separated family `a, b : ω₁ → Set ℕ` satisfying all
     hypotheses of Todorčević's theorem whose cross-intersecting forcing conclusion holds
     unconditionally under standard Lean axioms over the trivial proper poset `PUnit.{u + 1}`.
   - Sharpness counterexample (`Forcing.not_exists_crossIntersecting_const_disjoint_sharpness`):
     the constant disjoint pair `a α = {0}`, `b α = {1}` is $\sigma$-separated and refutes the
     existence of any cofinal cross-intersecting family over every `[Preorder P] [OrderTop P]`.
4. **Todorčević's proper two-step cross-intersecting forcing theorem and $\mathrm{PFA}$ dichotomy**:
   - `Forcing.todorcevic_exists_proper_twoStep_crossIntersecting` (Todorčević; Farah 2000, *Mem.
     Amer. Math. Soc.* 148, no. 702, Proposition 3.9.1 / Theorem 3.9.2, p. 145): over any proper
     forcing preorder `P`, a `P`-name for a disjoint mod-finitely non-$\sigma$-separated
     $\omega_1$-family admits a proper two-step extension `TwoStep F` adding an uncountable
     cross-intersecting subset of $\omega_1$.
   - Ground-model specialization `Forcing.exists_proper_poset_crossIntersecting` (via
     `P = PUnit.{u + 1}`) and the $\mathrm{PFA}$ dichotomy
     `Forcing.ProperForcingAxiom.exists_uncountable_crossIntersecting`.

## Main declarations

- `Set.IsSigmaSeparated`, `Set.IsModFiniteSigmaSeparated`, `Set.IsStronglyNonSigmaSeparated`,
  `Set.IsSigmaSeparated.isModFiniteSigmaSeparated`,
  `Set.IsStronglyNonSigmaSeparated.not_isModFiniteSigmaSeparated`,
  `Set.IsStronglyNonSigmaSeparated.not_isSigmaSeparated`,
  `Set.isSigmaSeparated_iff_isModFiniteSigmaSeparated`.
- `Forcing.bvExactSeparates`, `Forcing.bvModFiniteSeparates`,
  `Forcing.bvExactSeparates_le_bvModFiniteSeparates`,
  `Forcing.exists_bvModFiniteSeparates_le_bvExactSeparates`,
  `Forcing.forall_bvExactSeparates_eq_bot_iff`, `Forcing.bvOfSet`,
  `Forcing.forall_bvModFiniteSeparates_punit_eq_bot_iff`.
- `Forcing.exists_dedekind_nonSigmaSeparated_crossIntersecting_base`,
  `Forcing.not_exists_cofinal_pairwise_disjoint_omegaOne`,
  `Forcing.not_exists_crossIntersecting_const_disjoint_sharpness`.
- `Forcing.todorcevic_exists_proper_twoStep_crossIntersecting`,
  `Forcing.exists_proper_poset_crossIntersecting`,
  `Forcing.ProperForcingAxiom.exists_uncountable_crossIntersecting`.

## References

* Alan Dow, Klaas Pieter Hart, *$\mathsf{PFA}$ and $\omega_1$-free compact spaces*,
  arXiv:2104.13698 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Cardinal Ordinal

universe u

/-! ### 1. Set-Theoretic Exact, Mod-Finite, and Strong $\sigma$-Separation -/

namespace Set

/-- Two indexed families `(a i)` and `(b i)` of subsets of `α` are *(exactly) $\sigma$-separated* if
some countable family `𝒞 ⊆ 𝒫(α)` separates every pair `(a i, b i)` via `a i ⊆ C` and
`Disjoint (b i) C`. -/
def IsSigmaSeparated {ι α : Type*} (a b : ι → Set α) : Prop :=
  ∃ 𝒞 : Set (Set α), 𝒞.Countable ∧ ∀ i, ∃ C ∈ 𝒞, a i ⊆ C ∧ Disjoint (b i) C

/-- Definitional expansion of `Set.IsSigmaSeparated`. -/
theorem isSigmaSeparated_def {ι α : Type*} (a b : ι → Set α) :
    IsSigmaSeparated a b =
      ∃ 𝒞 : Set (Set α), 𝒞.Countable ∧ ∀ i, ∃ C ∈ 𝒞, a i ⊆ C ∧ Disjoint (b i) C := by
  rfl

/-- Logical characterization of `Set.IsSigmaSeparated`. -/
@[simp, grind =]
theorem isSigmaSeparated_iff {ι α : Type*} {a b : ι → Set α} :
    IsSigmaSeparated a b ↔
      ∃ 𝒞 : Set (Set α), 𝒞.Countable ∧ ∀ i, ∃ C ∈ 𝒞, a i ⊆ C ∧ Disjoint (b i) C := by
  rfl

/-- Two indexed families `(a i)` and `(b i)` of subsets of `α` are *$\sigma$-separated modulo finite
sets* if some countable family `𝒞 ⊆ 𝒫(α)` satisfies that every `i` admits `C ∈ 𝒞` with `a i \ C`
and `b i ∩ C` finite. -/
def IsModFiniteSigmaSeparated {ι α : Type*} (a b : ι → Set α) : Prop :=
  ∃ 𝒞 : Set (Set α), 𝒞.Countable ∧ ∀ i, ∃ C ∈ 𝒞, (a i \ C).Finite ∧ (b i ∩ C).Finite

/-- Definitional expansion of `Set.IsModFiniteSigmaSeparated`. -/
theorem isModFiniteSigmaSeparated_def {ι α : Type*} (a b : ι → Set α) :
    IsModFiniteSigmaSeparated a b =
      ∃ 𝒞 : Set (Set α), 𝒞.Countable ∧ ∀ i, ∃ C ∈ 𝒞, (a i \ C).Finite ∧ (b i ∩ C).Finite := by
  rfl

/-- Logical characterization of `Set.IsModFiniteSigmaSeparated`. -/
@[simp, grind =]
theorem isModFiniteSigmaSeparated_iff {ι α : Type*} {a b : ι → Set α} :
    IsModFiniteSigmaSeparated a b ↔
      ∃ 𝒞 : Set (Set α), 𝒞.Countable ∧ ∀ i, ∃ C ∈ 𝒞, (a i \ C).Finite ∧ (b i ∩ C).Finite := by
  rfl

/-- Two indexed families `(a i)` and `(b i)` are *strongly non-$\sigma$-separated* if every
countable family `𝒞 ⊆ 𝒫(α)` admits an index `i` such that every `C ∈ 𝒞` either meets `a i ∪ b i` in
a finite set or almost contains `a i ∪ b i`. -/
def IsStronglyNonSigmaSeparated {ι α : Type*} (a b : ι → Set α) : Prop :=
  ∀ 𝒞 : Set (Set α), 𝒞.Countable →
    ∃ i : ι, ∀ C ∈ 𝒞, ((a i ∪ b i) ∩ C).Finite ∨ ((a i ∪ b i) \ C).Finite

/-- Definitional expansion of `Set.IsStronglyNonSigmaSeparated`. -/
theorem isStronglyNonSigmaSeparated_def {ι α : Type*} (a b : ι → Set α) :
    IsStronglyNonSigmaSeparated a b =
      ∀ 𝒞 : Set (Set α), 𝒞.Countable →
        ∃ i : ι, ∀ C ∈ 𝒞, ((a i ∪ b i) ∩ C).Finite ∨ ((a i ∪ b i) \ C).Finite := by
  rfl

/-- Logical characterization of `Set.IsStronglyNonSigmaSeparated`. -/
@[simp, grind =]
theorem isStronglyNonSigmaSeparated_iff {ι α : Type*} {a b : ι → Set α} :
    IsStronglyNonSigmaSeparated a b ↔
      ∀ 𝒞 : Set (Set α), 𝒞.Countable →
        ∃ i : ι, ∀ C ∈ 𝒞, ((a i ∪ b i) ∩ C).Finite ∨ ((a i ∪ b i) \ C).Finite := by
  rfl

/-- Exact $\sigma$-separation implies $\sigma$-separation modulo finite sets. -/
theorem IsSigmaSeparated.isModFiniteSigmaSeparated {ι α : Type*} {a b : ι → Set α}
    (h : IsSigmaSeparated a b) : IsModFiniteSigmaSeparated a b := by
  obtain ⟨𝒞, h𝒞cnt, h𝒞⟩ := h
  refine ⟨𝒞, h𝒞cnt, fun i ↦ ?_⟩
  obtain ⟨C, hC𝒞, haC, hbC⟩ := h𝒞 i
  exact ⟨C, hC𝒞, Set.finite_empty.subset fun _ ⟨hxa, hxC⟩ ↦ hxC (haC hxa),
    by rw [hbC.inter_eq]; exact Set.finite_empty⟩

/-- For families of infinite sets, strong non-$\sigma$-separation implies failure of
$\sigma$-separation modulo finite sets. -/
theorem IsStronglyNonSigmaSeparated.not_isModFiniteSigmaSeparated {ι α : Type*} {a b : ι → Set α}
    (hstr : IsStronglyNonSigmaSeparated a b) (ha : ∀ i, (a i).Infinite)
    (hb : ∀ i, (b i).Infinite) : ¬ IsModFiniteSigmaSeparated a b := by
  rintro ⟨𝒞, h𝒞cnt, h𝒞⟩
  obtain ⟨i, hi⟩ := hstr 𝒞 h𝒞cnt
  obtain ⟨C, hC𝒞, haC, hbC⟩ := h𝒞 i
  rcases hi C hC𝒞 with hfin | hfin
  · refine ha i ((hfin.union haC).subset fun x hx ↦ ?_)
    by_cases hxC : x ∈ C
    · exact Or.inl ⟨Or.inl hx, hxC⟩
    · exact Or.inr ⟨hx, hxC⟩
  · refine hb i ((hfin.union hbC).subset fun x hx ↦ ?_)
    by_cases hxC : x ∈ C
    · exact Or.inr ⟨hx, hxC⟩
    · exact Or.inl ⟨Or.inr hx, hxC⟩

/-- For families of infinite sets, strong non-$\sigma$-separation implies failure of exact
$\sigma$-separation. -/
theorem IsStronglyNonSigmaSeparated.not_isSigmaSeparated {ι α : Type*} {a b : ι → Set α}
    (hstr : IsStronglyNonSigmaSeparated a b) (ha : ∀ i, (a i).Infinite)
    (hb : ∀ i, (b i).Infinite) : ¬ IsSigmaSeparated a b :=
  fun h ↦ (hstr.not_isModFiniteSigmaSeparated ha hb) h.isModFiniteSigmaSeparated

/-- On a countable ground type `α`, exact $\sigma$-separation and $\sigma$-separation modulo finite
sets coincide for pairwise-disjoint pairs `(a i, b i)`. -/
theorem isSigmaSeparated_iff_isModFiniteSigmaSeparated {ι α : Type*} [Countable α]
    {a b : ι → Set α} (hdisj : ∀ i, Disjoint (a i) (b i)) :
    IsSigmaSeparated a b ↔ IsModFiniteSigmaSeparated a b := by
  classical
  refine ⟨IsSigmaSeparated.isModFiniteSigmaSeparated, fun ⟨𝒞, h𝒞cnt, h𝒞⟩ ↦ ?_⟩
  let : Countable 𝒞 := h𝒞cnt.to_subtype
  let f : 𝒞 × Finset α × Finset α → Set α := fun p ↦ (p.1.val \ (p.2.1 : Set α)) ∪ (p.2.2 : Set α)
  refine ⟨Set.range f, Set.countable_range f, fun i ↦ ?_⟩
  obtain ⟨C, hC𝒞, haC, hbC⟩ := h𝒞 i
  refine ⟨f (⟨C, hC𝒞⟩, hbC.toFinset, haC.toFinset), Set.mem_range_self _, ?_, ?_⟩
  · intro x hxa
    by_cases hxC : x ∈ C
    · exact Or.inl ⟨hxC, fun hxb ↦ Set.disjoint_left.mp (hdisj i) hxa (hbC.mem_toFinset.mp hxb).1⟩
    · exact Or.inr (haC.mem_toFinset.mpr ⟨hxa, hxC⟩)
  · rw [Set.disjoint_left]
    rintro x hxb (⟨hxC, hnot⟩ | hxG)
    · exact hnot (hbC.mem_toFinset.mpr ⟨hxb, hxC⟩)
    · exact Set.disjoint_left.mp (hdisj i) (haC.mem_toFinset.mp hxG).1 hxb

end Set

/-! ### 2. Boolean-Valued $\sigma$-Separation on Complete Boolean Algebras -/

namespace Forcing

section BooleanSeparation

/-- Boolean truth value in a complete Boolean algebra `B` that the countable family `(c k)_{k ∈ ℕ}`
of Boolean subsets of `ℕ` exactly separates every pair `(a α, b α)` for
`α : (Ordinal.omega 1 : Ordinal.{u}).ToType`. -/
def bvExactSeparates {B : Type*} [CompleteBooleanAlgebra B]
    (a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B) (c : ℕ → ℕ → B) : B :=
  sInf (Set.range fun α ↦ ⨆ k : ℕ, (⨅ n : ℕ, a α n ⇨ c k n) ⊓ (⨅ n : ℕ, b α n ⇨ (c k n)ᶜ))

/-- Definitional expansion of `Forcing.bvExactSeparates`. -/
theorem bvExactSeparates_def {B : Type*} [CompleteBooleanAlgebra B]
    (a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B) (c : ℕ → ℕ → B) :
    bvExactSeparates a b c =
      sInf (Set.range fun α ↦
        ⨆ k : ℕ, (⨅ n : ℕ, a α n ⇨ c k n) ⊓ (⨅ n : ℕ, b α n ⇨ (c k n)ᶜ)) := by
  rfl

/-- Boolean truth value in a complete Boolean algebra `B` that the countable family `(c k)_{k ∈ ℕ}`
of Boolean subsets of `ℕ` separates every pair `(a α, b α)` modulo finite sets. -/
def bvModFiniteSeparates {B : Type*} [CompleteBooleanAlgebra B]
    (a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B) (c : ℕ → ℕ → B) : B :=
  sInf (Set.range fun α ↦
    ⨆ k : ℕ, (⨆ N : ℕ, ⨅ n ≥ N, a α n ⇨ c k n) ⊓ (⨆ N : ℕ, ⨅ n ≥ N, b α n ⇨ (c k n)ᶜ))

/-- Definitional expansion of `Forcing.bvModFiniteSeparates`. -/
theorem bvModFiniteSeparates_def {B : Type*} [CompleteBooleanAlgebra B]
    (a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B) (c : ℕ → ℕ → B) :
    bvModFiniteSeparates a b c =
      sInf (Set.range fun α ↦
        ⨆ k : ℕ, (⨆ N : ℕ, ⨅ n ≥ N, a α n ⇨ c k n) ⊓ (⨆ N : ℕ, ⨅ n ≥ N, b α n ⇨ (c k n)ᶜ)) := by
  rfl

/-- Exact Boolean separation implies mod-finite Boolean separation for every candidate `c`. -/
theorem bvExactSeparates_le_bvModFiniteSeparates {B : Type*} [CompleteBooleanAlgebra B]
    (a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B) (c : ℕ → ℕ → B) :
    bvExactSeparates a b c ≤ bvModFiniteSeparates a b c := by
  rw [bvExactSeparates_def, bvModFiniteSeparates_def]
  refine le_sInf ?_
  rintro _ ⟨α, rfl⟩
  refine sInf_le_of_le ⟨α, rfl⟩ (iSup_mono fun k ↦ inf_le_inf ?_ ?_)
  · exact le_iSup_of_le 0 (le_iInf₂ fun n _ ↦ iInf_le _ n)
  · exact le_iSup_of_le 0 (le_iInf₂ fun n _ ↦ iInf_le _ n)

/-- Finite Boolean partition-of-unity lemma over `Finset.range N`: in any complete Boolean algebra,
the join over all subsets `F ⊆ Finset.range N` of the minterms
`(⨅ m ∈ F, x m) ⊓ (⨅ m ∈ Finset.range N \ F, (x m)ᶜ)` equals `⊤`. -/
private lemma iSup_powerset_range_minterm_eq_top {B : Type*} [CompleteBooleanAlgebra B]
    (x : ℕ → B) (N : ℕ) :
    (⨆ F ∈ (Finset.range N).powerset,
      (⨅ m ∈ F, x m) ⊓ (⨅ m ∈ Finset.range N \ F, (x m)ᶜ)) = ⊤ := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    refine top_unique ?_
    rw [← ih]
    refine iSup₂_le fun F hF ↦ ?_
    have hFsub : F ⊆ Finset.range N := Finset.mem_powerset.mp hF
    have hNF : N ∉ F := fun hmem ↦ Finset.mem_range.mp (hFsub hmem) |>.false
    have hF_mem : F ∈ (Finset.range (N + 1)).powerset :=
      Finset.mem_powerset.mpr (hFsub.trans (Finset.range_mono (Nat.le_succ N)))
    have hins_mem : insert N F ∈ (Finset.range (N + 1)).powerset := by
      rw [Finset.mem_powerset, Finset.range_add_one]
      exact Finset.insert_subset_insert N hFsub
    have hsdiff_ins : Finset.range (N + 1) \ insert N F = Finset.range N \ F := by
      ext m
      by_cases hmF : m ∈ F <;>
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, hmF, or_true, or_false,
          not_true_eq_false, and_false, not_false_eq_true, and_true]
      omega
    have hsdiff_F : Finset.range (N + 1) \ F = insert N (Finset.range N \ F) := by
      ext m
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert]
      constructor
      · intro ⟨hlt, hmF⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | hEq
        · exact Or.inr ⟨h, hmF⟩
        · exact Or.inl hEq
      · rintro (hEq | ⟨h, hmF⟩)
        · exact ⟨hEq ▸ Nat.lt_succ_self N, hEq ▸ hNF⟩
        · exact ⟨Nat.lt_succ_of_lt h, hmF⟩
    let p : B := (⨅ m ∈ F, x m) ⊓ (⨅ m ∈ Finset.range N \ F, (x m)ᶜ)
    have h1 : x N ⊓ p ≤ (⨅ m ∈ insert N F, x m) ⊓ (⨅ m ∈ Finset.range (N + 1) \ insert N F,
        (x m)ᶜ) := by
      rw [Finset.iInf_insert, hsdiff_ins, ← inf_assoc]
    have h2 : (x N)ᶜ ⊓ p ≤ (⨅ m ∈ F, x m) ⊓ (⨅ m ∈ Finset.range (N + 1) \ F, (x m)ᶜ) := by
      rw [hsdiff_F, Finset.iInf_insert, inf_left_comm]
    calc
      p = (x N ⊔ (x N)ᶜ) ⊓ p := by rw [sup_compl_eq_top, top_inf_eq]
      _ = (x N ⊓ p) ⊔ ((x N)ᶜ ⊓ p) := inf_sup_right _ _ _
      _ ≤ ⨆ G ∈ (Finset.range (N + 1)).powerset,
            (⨅ m ∈ G, x m) ⊓ (⨅ m ∈ Finset.range (N + 1) \ G, (x m)ᶜ) :=
        sup_le (le_iSup₂_of_le _ hins_mem h1) (le_iSup₂_of_le _ hF_mem h2)

/-- Finite-modification refinement: when `∀ α n, a α n ⊓ b α n = ⊥`, every Boolean mod-finite
separating sequence `c : ℕ → ℕ → B` is bounded by the exact Boolean separation value of a modified
countable sequence `c' : ℕ → ℕ → B`. -/
theorem exists_bvModFiniteSeparates_le_bvExactSeparates {B : Type*} [CompleteBooleanAlgebra B]
    {a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B}
    (hdisj : ∀ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (n : ℕ), a α n ⊓ b α n = ⊥)
    (c : ℕ → ℕ → B) :
    ∃ c' : ℕ → ℕ → B, bvModFiniteSeparates a b c ≤ bvExactSeparates a b c' := by
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ × Finset ℕ)
  let d : ℕ × ℕ × Finset ℕ → ℕ → B := fun p n ↦
    if n < p.2.1 then (if n ∈ p.2.2 then ⊤ else ⊥) else c p.1 n
  refine ⟨fun m ↦ d (e m), ?_⟩
  rw [bvModFiniteSeparates_def, bvExactSeparates_def]
  refine le_sInf ?_
  rintro _ ⟨α, rfl⟩
  refine sInf_le_of_le ⟨α, rfl⟩ (iSup_le fun k ↦ ?_)
  rw [iSup_inf_eq]
  refine iSup_le fun N₁ ↦ ?_
  rw [inf_iSup_eq]
  refine iSup_le fun N₂ ↦ ?_
  let N : ℕ := max N₁ N₂
  let u : B := (⨅ n ≥ N, a α n ⇨ c k n) ⊓ (⨅ n ≥ N, b α n ⇨ (c k n)ᶜ)
  have hu_le : (⨅ n ≥ N₁, a α n ⇨ c k n) ⊓ (⨅ n ≥ N₂, b α n ⇨ (c k n)ᶜ) ≤ u :=
    inf_le_inf (le_iInf₂ fun n hn ↦ iInf₂_le n ((le_max_left N₁ N₂).trans hn))
      (le_iInf₂ fun n hn ↦ iInf₂_le n ((le_max_right N₁ N₂).trans hn))
  refine hu_le.trans ?_
  have hpart := iSup_powerset_range_minterm_eq_top (a α) N
  calc
    u = u ⊓ ⊤ := (inf_top_eq u).symm
    _ = u ⊓ ⨆ F ∈ (Finset.range N).powerset,
          (⨅ m ∈ F, a α m) ⊓ (⨅ m ∈ Finset.range N \ F, (a α m)ᶜ) := by rw [hpart]
    _ = ⨆ F ∈ (Finset.range N).powerset,
          u ⊓ ((⨅ m ∈ F, a α m) ⊓ (⨅ m ∈ Finset.range N \ F, (a α m)ᶜ)) := by
      simp_rw [inf_iSup_eq]
    _ ≤ ⨆ m : ℕ, (⨅ n : ℕ, a α n ⇨ d (e m) n) ⊓ (⨅ n : ℕ, b α n ⇨ (d (e m) n)ᶜ) := by
      refine iSup₂_le fun F hF ↦ ?_
      obtain ⟨m, hm⟩ := he (k, N, F)
      refine le_iSup_of_le m ?_
      rw [hm]
      refine le_inf (le_iInf fun n ↦ ?_) (le_iInf fun n ↦ ?_)
      · by_cases hn : n < N
        · by_cases hnF : n ∈ F
          · simp [d, hn, hnF]
          · have hns : n ∈ Finset.range N \ F :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hn, hnF⟩
            simp only [d, hn, hnF, ↓reduceIte, himp_bot]
            exact inf_le_right.trans (inf_le_right.trans (iInf₂_le n hns))
        · simp only [d, hn, ↓reduceIte]
          exact inf_le_left.trans (inf_le_left.trans (iInf₂_le n (Nat.le_of_not_lt hn)))
      · by_cases hn : n < N
        · by_cases hnF : n ∈ F
          · simp only [d, hn, hnF, ↓reduceIte, compl_top, himp_bot]
            have hle_a : u ⊓ ((⨅ m ∈ F, a α m) ⊓ (⨅ m ∈ Finset.range N \ F, (a α m)ᶜ)) ≤ a α n :=
              inf_le_right.trans (inf_le_left.trans (iInf₂_le n hnF))
            exact hle_a.trans (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (hdisj α n)))
          · simp [d, hn, hnF]
        · simp only [d, hn, ↓reduceIte]
          exact inf_le_left.trans (inf_le_right.trans (iInf₂_le n (Nat.le_of_not_lt hn)))

/-- Equivalence of Boolean exact and mod-finite non-$\sigma$-separation for disjoint Boolean pairs
`a α n ⊓ b α n = ⊥` in any complete Boolean algebra `B`. -/
theorem forall_bvExactSeparates_eq_bot_iff {B : Type*} [CompleteBooleanAlgebra B]
    {a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B}
    (hdisj : ∀ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (n : ℕ), a α n ⊓ b α n = ⊥) :
    (∀ c : ℕ → ℕ → B, bvExactSeparates a b c = ⊥) ↔
      ∀ c : ℕ → ℕ → B, bvModFiniteSeparates a b c = ⊥ := by
  refine ⟨fun hexact c ↦ ?_, fun hmod c ↦
    le_bot_iff.mp ((bvExactSeparates_le_bvModFiniteSeparates a b c).trans_eq (hmod c))⟩
  obtain ⟨c', hc'⟩ := exists_bvModFiniteSeparates_le_bvExactSeparates hdisj c
  exact le_bot_iff.mp (hc'.trans_eq (hexact c'))

/-- Canonical Boolean-valued characteristic function `ℕ → B` of a ground subset `S : Set ℕ`,
sending `n ∈ S` to `⊤` and `n ∉ S` to `⊥`. -/
noncomputable def bvOfSet (B : Type*) [CompleteBooleanAlgebra B] (S : Set ℕ) (n : ℕ) : B :=
  @ite B (n ∈ S) (Classical.propDecidable (n ∈ S)) ⊤ ⊥

/-- Definitional expansion of `Forcing.bvOfSet`. -/
theorem bvOfSet_def (B : Type*) [CompleteBooleanAlgebra B] (S : Set ℕ) (n : ℕ) :
    bvOfSet B S n = @ite B (n ∈ S) (Classical.propDecidable (n ∈ S)) ⊤ ⊥ := by
  rfl

/-- `bvOfSet B S n = ⊤` when `n ∈ S`. -/
@[simp]
theorem bvOfSet_of_mem (B : Type*) [CompleteBooleanAlgebra B] {S : Set ℕ} {n : ℕ} (h : n ∈ S) :
    bvOfSet B S n = ⊤ := by
  simp [bvOfSet_def, h]

/-- `bvOfSet B S n = ⊥` when `n ∉ S`. -/
@[simp]
theorem bvOfSet_of_notMem (B : Type*) [CompleteBooleanAlgebra B] {S : Set ℕ} {n : ℕ} (h : n ∉ S) :
    bvOfSet B S n = ⊥ := by
  simp [bvOfSet_def, h]

/-- Disjoint ground sets `S, T : Set ℕ` map to pointwise orthogonal Boolean predicates. -/
theorem bvOfSet_inf_eq_bot_of_disjoint (B : Type*) [CompleteBooleanAlgebra B] {S T : Set ℕ}
    (hST : Disjoint S T) (n : ℕ) : bvOfSet B S n ⊓ bvOfSet B T n = ⊥ := by
  by_cases hnS : n ∈ S
  · have hnT : n ∉ T := Set.disjoint_left.mp hST hnS
    simp [hnS, hnT]
  · simp [hnS]

/-- Every element of `RegularOpenAlgebra PUnit` is either `⊤` or `⊥`. -/
private lemma regularOpenAlgebra_punit_eq_top_or_eq_bot
    (u : RegularOpenAlgebra PUnit.{u + 1}) : u = ⊤ ∨ u = ⊥ := by
  by_cases h : PUnit.unit ∈ (u : LowerSet PUnit.{u + 1})
  · refine Or.inl (Subtype.ext (LowerSet.ext (Set.ext fun x ↦ ?_)))
    cases x
    exact iff_of_true h trivial
  · refine Or.inr (Subtype.ext (LowerSet.ext (Set.ext fun x ↦ ?_)))
    cases x
    exact iff_of_false h id

/-- Over `RegularOpenAlgebra PUnit.{u + 1}`, `⊥ ≠ ⊤` (`Nontrivial`). -/
private instance instNontrivialRegularOpenAlgebraOrderTop {P : Type*} [Preorder P] [OrderTop P] :
    Nontrivial (RegularOpenAlgebra P) :=
  ⟨⟨toRegularOpen (⊤ : P), ⊥, toRegularOpen_ne_bot (⊤ : P)⟩⟩

/-- Ground-model correspondence over `PUnit.{u + 1}`: a ground family `a, b : ω₁ → Set ℕ` is not
$\sigma$-separated modulo finite sets if and only if its Boolean lift over
`RegularOpenAlgebra PUnit.{u + 1}` satisfies `bvModFiniteSeparates = ⊥` for all `c`. -/
theorem forall_bvModFiniteSeparates_punit_eq_bot_iff
    (a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → Set ℕ) :
    (∀ c : ℕ → ℕ → RegularOpenAlgebra PUnit.{u + 1},
      bvModFiniteSeparates (fun α ↦ bvOfSet _ (a α)) (fun α ↦ bvOfSet _ (b α)) c = ⊥) ↔
      ¬ Set.IsModFiniteSigmaSeparated a b := by
  let B := RegularOpenAlgebra PUnit.{u + 1}
  have htop_ne_bot : (⊤ : B) ≠ ⊥ := top_ne_bot
  constructor
  · rintro hall ⟨𝒞, h𝒞cnt, h𝒞⟩
    by_cases h𝒞ne : 𝒞.Nonempty
    · obtain ⟨C, hC_range⟩ := h𝒞cnt.exists_eq_range h𝒞ne
      let c : ℕ → ℕ → B := fun k n ↦ bvOfSet B (C k) n
      have htop : bvModFiniteSeparates (fun α ↦ bvOfSet B (a α)) (fun α ↦ bvOfSet B (b α)) c =
          ⊤ := by
        rw [bvModFiniteSeparates_def]
        refine top_unique (le_sInf ?_)
        rintro _ ⟨α, rfl⟩
        obtain ⟨S, hS𝒞, haS, hbS⟩ := h𝒞 α
        rw [hC_range] at hS𝒞
        obtain ⟨k, rfl⟩ := hS𝒞
        obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n ≥ N₁, n ∈ a α → n ∈ C k := by
          refine ⟨haS.toFinset.sup id + 1, fun n hn hna ↦ by_contra fun hnC ↦ ?_⟩
          have hle : n ≤ haS.toFinset.sup id :=
            Finset.le_sup (f := id) (haS.mem_toFinset.mpr ⟨hna, hnC⟩)
          omega
        obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, ∀ n ≥ N₂, n ∈ b α → n ∉ C k := by
          refine ⟨hbS.toFinset.sup id + 1, fun n hn hnb hnC ↦ ?_⟩
          have hle : n ≤ hbS.toFinset.sup id :=
            Finset.le_sup (f := id) (hbS.mem_toFinset.mpr ⟨hnb, hnC⟩)
          omega
        refine le_iSup_of_le k (le_inf (le_iSup_of_le N₁ (le_iInf₂ fun n hn ↦ ?_))
          (le_iSup_of_le N₂ (le_iInf₂ fun n hn ↦ ?_)))
        · by_cases hna : n ∈ a α
          · simp [c, hna, hN₁ n hn hna]
          · simp [hna]
        · by_cases hnb : n ∈ b α
          · simp [c, hnb, hN₂ n hn hnb]
          · simp [hnb]
      exact htop_ne_bot (htop.symm.trans (hall c))
    · obtain ⟨α₀⟩ := Ordinal.nonempty_omegaOneToType.{u}
      obtain ⟨C, hC𝒞, _⟩ := h𝒞 α₀
      exact h𝒞ne ⟨C, hC𝒞⟩
  · intro hnot c
    rcases regularOpenAlgebra_punit_eq_bot_or_eq_top :
        regularOpenAlgebra_punit_eq_top_or_eq_bot
          (bvModFiniteSeparates (fun α ↦ bvOfSet B (a α)) (fun α ↦ bvOfSet B (b α)) c) with
      htop | hbot
    · exfalso
      refine hnot ⟨Set.range fun k : ℕ ↦ {n : ℕ | c k n = ⊤}, Set.countable_range _, fun α ↦ ?_⟩
      have hα_top : (⨆ k : ℕ, (⨆ N : ℕ, ⨅ n ≥ N, bvOfSet B (a α) n ⇨ c k n) ⊓
          (⨆ N : ℕ, ⨅ n ≥ N, bvOfSet B (b α) n ⇨ (c k n)ᶜ)) = ⊤ :=
        top_unique (htop ▸ sInf_le ⟨α, rfl⟩)
      have ⟨k, hk⟩ : ∃ k : ℕ, ((⨆ N : ℕ, ⨅ n ≥ N, bvOfSet B (a α) n ⇨ c k n) ⊓
          (⨆ N : ℕ, ⨅ n ≥ N, bvOfSet B (b α) n ⇨ (c k n)ᶜ)) ≠ ⊥ := by
        by_contra! hall_bot
        exact htop_ne_bot (hα_top.symm.trans (by simp [hall_bot]))
      have hk1 : (⨆ N : ℕ, ⨅ n ≥ N, bvOfSet B (a α) n ⇨ c k n) ≠ ⊥ :=
        fun h0 ↦ hk (le_bot_iff.mp (inf_le_left.trans_eq h0))
      have hk2 : (⨆ N : ℕ, ⨅ n ≥ N, bvOfSet B (b α) n ⇨ (c k n)ᶜ) ≠ ⊥ :=
        fun h0 ↦ hk (le_bot_iff.mp (inf_le_right.trans_eq h0))
      have ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, (⨅ n ≥ N₁, bvOfSet B (a α) n ⇨ c k n) ≠ ⊥ := by
        by_contra! h0
        exact hk1 (by simp [h0])
      have ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, (⨅ n ≥ N₂, bvOfSet B (b α) n ⇨ (c k n)ᶜ) ≠ ⊥ := by
        by_contra! h0
        exact hk2 (by simp [h0])
      refine ⟨{n : ℕ | c k n = ⊤}, ⟨k, rfl⟩,
        (Set.finite_lt_nat N₁).subset fun n ⟨hna, hnC⟩ ↦ ?_,
        (Set.finite_lt_nat N₂).subset fun n ⟨hnb, hnC⟩ ↦ ?_⟩
      · by_contra hge
        have hbot_c : c k n = ⊥ :=
          (regularOpenAlgebra_punit_eq_top_or_eq_bot (c k n)).resolve_left hnC
        have hle : (⨅ m ≥ N₁, bvOfSet B (a α) m ⇨ c k m) ≤ ⊥ := by
          refine (iInf₂_le n (Nat.le_of_not_lt hge)).trans ?_
          simp [hna, hbot_c]
        exact hN₁ (le_bot_iff.mp hle)
      · by_contra hge
        have htop_c : c k n = ⊤ := hnC
        have hle : (⨅ m ≥ N₂, bvOfSet B (b α) m ⇨ (c k m)ᶜ) ≤ ⊥ := by
          refine (iInf₂_le n (Nat.le_of_not_lt hge)).trans ?_
          simp [hnb, htop_c]
        exact hN₂ (le_bot_iff.mp hle)
    · exact hbot

end BooleanSeparation

/-! ### 3. Dedekind-Cut Base Case and Hypothesis-Sharpness Counterexample -/

section BaseCaseAndSharpness

/-- Dedekind-cut base case and non-vacuity witness under standard Lean axioms at arbitrary universe
level `u`: via an injection `(Ordinal.omega 1 : Ordinal.{u}).ToType → ℝ` and a surjection `ℕ → ℚ`,
the rational Dedekind-cut pre-gap family `a, b : ω₁ → Set ℕ` consists of disjoint infinite subsets
of `ℕ`, fails mod-finite $\sigma$-separation (hence satisfies `bvModFiniteSeparates = ⊥` over
`PUnit.{u + 1}`), and satisfies `((a α ∩ b β) ∪ (a β ∩ b α)).Nonempty` unconditionally for all
distinct `α ≠ β`. -/
theorem exists_dedekind_nonSigmaSeparated_crossIntersecting_base :
    ∃ a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → Set ℕ,
      (∀ α, (a α).Infinite) ∧
      (∀ α, (b α).Infinite) ∧
      (∀ α, Disjoint (a α) (b α)) ∧
      ¬ Set.IsModFiniteSigmaSeparated a b ∧
      (∀ c : ℕ → ℕ → RegularOpenAlgebra PUnit.{u + 1},
        bvModFiniteSeparates (fun α ↦ bvOfSet _ (a α)) (fun α ↦ bvOfSet _ (b α)) c = ⊥) ∧
      ∀ ⦃α β : (Ordinal.omega 1 : Ordinal.{u}).ToType⦄, α ≠ β →
        ((a α ∩ b β) ∪ (a β ∩ b α)).Nonempty := by
  have hle : #(Ordinal.omega 1 : Ordinal.{0}).ToType ≤ #ℝ := by
    rw [Ordinal.mk_omegaOneToType, Cardinal.mk_real]
    exact Cardinal.aleph_one_le_continuum
  obtain ⟨r₀⟩ := (Cardinal.le_def (Ordinal.omega 1 : Ordinal.{0}).ToType ℝ).mp hle
  let r : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℝ :=
    fun α ↦ r₀ (Ordinal.omegaOneToTypeOrderIso.{u, 0} α)
  have hr_inj : Function.Injective r :=
    r₀.injective.comp (Ordinal.omegaOneToTypeOrderIso.{u, 0}).injective
  obtain ⟨q, hq_surj⟩ := exists_surjective_nat ℚ
  let a : (Ordinal.omega 1 : Ordinal.{u}).ToType → Set ℕ := fun α ↦ {n : ℕ | (q n : ℝ) < r α}
  let b : (Ordinal.omega 1 : Ordinal.{u}).ToType → Set ℕ := fun α ↦ {n : ℕ | r α < (q n : ℝ)}
  have hbtwn_inf : ∀ x y : ℝ, x < y → {n : ℕ | x < (q n : ℝ) ∧ (q n : ℝ) < y}.Infinite := by
    intro x y hxy hfin
    classical
    let S : Finset ℝ := hfin.toFinset.image fun n ↦ (q n : ℝ)
    by_cases hSne : S.Nonempty
    · let m := S.min' hSne
      have hmS : m ∈ S := Finset.min'_mem S hSne
      obtain ⟨n₀, hn₀, hmEq⟩ := Finset.mem_image.mp hmS
      have hxm : x < m := hmEq ▸ (hfin.mem_toFinset.mp hn₀).1
      have hmy : m < y := hmEq ▸ (hfin.mem_toFinset.mp hn₀).2
      obtain ⟨s, hxs, hsm⟩ := exists_rat_btwn hxm
      obtain ⟨k, rfl⟩ := hq_surj s
      have hk_mem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hxs, hsm.trans hmy⟩
      have hle_k : m ≤ (q k : ℝ) := Finset.min'_le S _ (Finset.mem_image_of_mem _ hk_mem)
      exact not_lt_of_ge hle_k hsm
    · obtain ⟨s, hxs, hsy⟩ := exists_rat_btwn hxy
      obtain ⟨k, rfl⟩ := hq_surj s
      exact hSne ⟨(q k : ℝ), Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr ⟨hxs, hsy⟩)⟩
  have ha_inf : ∀ α, (a α).Infinite := fun α hfin ↦
    hbtwn_inf (r α - 1) (r α) (sub_lt_self _ zero_lt_one) (hfin.subset fun _ h ↦ h.2)
  have hb_inf : ∀ α, (b α).Infinite := fun α hfin ↦
    hbtwn_inf (r α) (r α + 1) (lt_add_one (r α)) (hfin.subset fun _ h ↦ h.1)
  have hdisj : ∀ α, Disjoint (a α) (b α) := fun α ↦
    Set.disjoint_left.mpr fun n (h1 : (q n : ℝ) < r α) (h2 : r α < (q n : ℝ)) ↦ lt_asymm h1 h2
  have hnot_sep : ¬ Set.IsModFiniteSigmaSeparated a b := by
    rintro ⟨𝒞, h𝒞cnt, h𝒞⟩
    let : Countable 𝒞 := h𝒞cnt.to_subtype
    classical
    let pick : (Ordinal.omega 1 : Ordinal.{u}).ToType → 𝒞 := fun α ↦
      ⟨Classical.choose (h𝒞 α), (Classical.choose_spec (h𝒞 α)).1⟩
    have hpick_inj : Function.Injective pick := by
      intro α β hEq
      by_contra hne
      have hCα := (Classical.choose_spec (h𝒞 α)).2
      have hCβ := (Classical.choose_spec (h𝒞 β)).2
      have hCEq : Classical.choose (h𝒞 α) = Classical.choose (h𝒞 β) := congrArg Subtype.val hEq
      rw [← hCEq] at hCβ
      rcases lt_or_gt_of_ne (hr_inj.ne hne) with hlt | hgt
      · refine hbtwn_inf (r α) (r β) hlt ((hCα.2.union hCβ.1).subset fun n ⟨h1, h2⟩ ↦ ?_)
        by_cases hnC : n ∈ Classical.choose (h𝒞 α)
        · exact Or.inl ⟨h1, hnC⟩
        · exact Or.inr ⟨h2, hnC⟩
      · refine hbtwn_inf (r β) (r α) hgt ((hCβ.2.union hCα.1).subset fun n ⟨h1, h2⟩ ↦ ?_)
        by_cases hnC : n ∈ Classical.choose (h𝒞 α)
        · exact Or.inl ⟨h1, hnC⟩
        · exact Or.inr ⟨h2, hnC⟩
    have hcnt : (Set.univ : Set (Ordinal.omega 1 : Ordinal.{u}).ToType).Countable := by
      rw [← Set.preimage_univ (f := pick)]
      exact (Set.countable_univ (α := 𝒞)).preimage hpick_inj
    obtain ⟨β, hβ⟩ := Ordinal.exists_gt_of_countable_omegaOneToType hcnt
    exact lt_irrefl β (hβ β trivial)
  have hcross : ∀ ⦃α β : (Ordinal.omega 1 : Ordinal.{u}).ToType⦄, α ≠ β →
      ((a α ∩ b β) ∪ (a β ∩ b α)).Nonempty := by
    intro α β hne
    rcases lt_or_gt_of_ne (hr_inj.ne hne) with hlt | hgt
    · obtain ⟨s, h1, h2⟩ := exists_rat_btwn hlt
      obtain ⟨n, rfl⟩ := hq_surj s
      exact ⟨n, Or.inr ⟨h2, h1⟩⟩
    · obtain ⟨s, h1, h2⟩ := exists_rat_btwn hgt
      obtain ⟨n, rfl⟩ := hq_surj s
      exact ⟨n, Or.inl ⟨h2, h1⟩⟩
  exact ⟨a, b, ha_inf, hb_inf, hdisj, hnot_sep,
    (forall_bvModFiniteSeparates_punit_eq_bot_iff a b).mpr hnot_sep, hcross⟩

/-- No nontrivial complete Boolean algebra admits a pairwise-orthogonal $\omega_1$-indexed family
whose tail joins all equal `⊤`. -/
theorem not_exists_cofinal_pairwise_disjoint_omegaOne {B : Type*} [CompleteBooleanAlgebra B]
    [Nontrivial B] :
    ¬ ∃ J : (Ordinal.omega 1 : Ordinal.{u}).ToType → B,
      (∀ γ : (Ordinal.omega 1 : Ordinal.{u}).ToType, ⨆ α ≥ γ, J α = ⊤) ∧
      ∀ ⦃α β : (Ordinal.omega 1 : Ordinal.{u}).ToType⦄, α ≠ β → J α ⊓ J β = ⊥ := by
  rintro ⟨J, hcof, hdisj⟩
  have hJ_bot : ∀ β : (Ordinal.omega 1 : Ordinal.{u}).ToType, J β = ⊥ := by
    intro β
    let γ := Ordinal.omegaOneSucc β
    calc
      J β = ⊤ ⊓ J β := (top_inf_eq (J β)).symm
      _ = (⨆ α ≥ γ, J α) ⊓ J β := by rw [hcof γ]
      _ = ⨆ α ≥ γ, J α ⊓ J β := by simp_rw [iSup_inf_eq]
      _ = ⊥ := by
        refine iSup₂_eq_bot.mpr fun α hαγ ↦ hdisj ?_
        exact ne_of_gt ((Ordinal.lt_omegaOneSucc β).trans_le hαγ)
  obtain ⟨γ₀⟩ := Ordinal.nonempty_omegaOneToType.{u}
  have htop_bot : (⊤ : B) = ⊥ := by
    rw [← hcof γ₀]
    simp [hJ_bot]
  exact top_ne_bot htop_bot

/-- Hypothesis-sharpness counterexample for `todorcevic_exists_proper_twoStep_crossIntersecting`:
over any `[Preorder P] [OrderTop P]`, the constant disjoint pair `a α = bvOfSet _ {0}`,
`b α = bvOfSet _ {1}` satisfies `a α n ⊓ b α n = ⊥` and is $\sigma$-separated
(`bvModFiniteSeparates = ⊤` at `{0}`), and no two-step extension `TwoStep F` admits a cofinal
cross-intersecting family `J`. -/
theorem not_exists_crossIntersecting_const_disjoint_sharpness
    (P : Type u) [Preorder P] [OrderTop P] :
    let a : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P :=
      fun _ ↦ bvOfSet (RegularOpenAlgebra P) {0}
    let b : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P :=
      fun _ ↦ bvOfSet (RegularOpenAlgebra P) {1}
    (∀ α n, a α n ⊓ b α n = ⊥) ∧
    (∃ c : ℕ → ℕ → RegularOpenAlgebra P, bvModFiniteSeparates a b c = ⊤) ∧
    ¬ ∃ (Q : P → Type u) (_ : ∀ p, Preorder (Q p)) (_ : ∀ p, OrderTop (Q p))
        (F : FiberedForcing P Q)
        (J : (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra (TwoStep F)),
        (∀ γ : (Ordinal.omega 1 : Ordinal.{u}).ToType, ⨆ α ≥ γ, J α = ⊤) ∧
        ∀ ⦃α β : (Ordinal.omega 1 : Ordinal.{u}).ToType⦄, α ≠ β →
          J α ⊓ J β ≤
            ⨆ n : ℕ, (TwoStep.isCompleteEmbedding_inl F).regularOpenHom
              ((a α n ⊓ b β n) ⊔ (a β n ⊓ b α n)) := by
  intro a b
  have hdisj : ∀ α n, a α n ⊓ b α n = ⊥ := fun _ ↦
    bvOfSet_inf_eq_bot_of_disjoint (RegularOpenAlgebra P) (by simp)
  have hsep : ∃ c : ℕ → ℕ → RegularOpenAlgebra P, bvModFiniteSeparates a b c = ⊤ := by
    refine ⟨fun _ ↦ bvOfSet (RegularOpenAlgebra P) {0}, top_unique ?_⟩
    refine (le_sInf ?_).trans (bvExactSeparates_le_bvModFiniteSeparates a b _)
    rintro _ ⟨α, rfl⟩
    refine le_iSup_of_le 0 (le_inf (le_iInf fun n ↦ ?_) (le_iInf fun n ↦ ?_))
    · by_cases hn : n = 0 <;> simp [a, hn]
    · by_cases hn : n = 1
      · subst hn
        simp [b]
      · simp [b, hn]
  refine ⟨hdisj, hsep, ?_⟩
  rintro ⟨Q, iPre, iTop, F, J, hcof, hcross⟩
  let _ := iPre; let _ := iTop
  have hpair_bot : ∀ ⦃α β : (Ordinal.omega 1 : Ordinal.{u}).ToType⦄, α ≠ β → J α ⊓ J β = ⊥ := by
    intro α β hne
    refine le_bot_iff.mp ((hcross hne).trans (iSup_le fun n ↦ ?_))
    have hinner : (a α n ⊓ b β n) ⊔ (a β n ⊓ b α n) = ⊥ := by
      by_cases hn0 : n = 0
      · subst hn0; simp [a, b]
      · simp [a, hn0]
    rw [hinner, map_bot]
  exact not_exists_cofinal_pairwise_disjoint_omegaOne ⟨J, hcof, hpair_bot⟩

end BaseCaseAndSharpness

/-! ### 4. Todorčević's Cross-Intersecting Proper Poset Theorem and Corollaries -/

section TodorcevicTheoremAndCorollaries

private abbrev CollapseTarget (P : Type u) [Preorder P] : Type u :=
  Sigma fun r : ℕ ↦
    ℕ → (Fin r → (Ordinal.omega 1 : Ordinal.{u}).ToType) → RegularOpenAlgebra P

private lemma bvExactSeparates_lift_bvCollapseFiber
    {P : Type u} [Preorder P] [OrderTop P] {X : Type u}
    {a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P}
    (hdisj : ∀ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (n : ℕ), a α n ⊓ b α n = ⊥)
    (hnonsep : ∀ c : ℕ → ℕ → RegularOpenAlgebra P, bvModFiniteSeparates a b c = ⊥) :
    let emb := TwoStep.isCompleteEmbedding_inl (bvCollapseFiber P X)
    ∀ c₁ : ℕ → ℕ → RegularOpenAlgebra (TwoStep (bvCollapseFiber P X)),
      bvExactSeparates (fun α n ↦ emb.regularOpenHom (a α n))
        (fun α n ↦ emb.regularOpenHom (b α n)) c₁ = ⊥ := by
  intro emb c₁
  have hexact : ∀ c : ℕ → ℕ → RegularOpenAlgebra P, bvExactSeparates a b c = ⊥ :=
    (forall_bvExactSeparates_eq_bot_iff hdisj).mpr hnonsep
  by_contra hne_bot
  obtain ⟨t₀, ht₀⟩ := exists_toRegularOpen_le hne_bot
  obtain ⟨uStar, huStar, w₀, hw₀⟩ := exists_regularOpen_seq_eq_bvCollapseFiber t₀
    (fun idx ↦ c₁ (Nat.unpair idx).1 (Nat.unpair idx).2)
  let qStar : TwoStep (bvCollapseFiber P X) := ⟨t₀.fst, uStar⟩
  have hqStar_t₀ : qStar ≤ t₀ :=
    ⟨le_rfl, huStar.trans_eq ((bvCollapseFiber P X).res_refl t₀.fst t₀.snd).symm⟩
  let c₀ : ℕ → ℕ → RegularOpenAlgebra P := fun k n ↦ w₀ (Nat.pair k n)
  have hq_eq : ∀ k n : ℕ,
      toRegularOpen qStar ⊓ c₁ k n = toRegularOpen qStar ⊓ emb.regularOpenHom (c₀ k n) :=
    fun k n ↦ by simpa [qStar, c₀, Nat.unpair_pair] using hw₀ (Nat.pair k n)
  have hq_le_c₁ : toRegularOpen qStar ≤ bvExactSeparates
      (fun α n ↦ emb.regularOpenHom (a α n)) (fun α n ↦ emb.regularOpenHom (b α n)) c₁ :=
    (toRegularOpen.monotone hqStar_t₀).trans ht₀
  have hq_le_lift : toRegularOpen qStar ≤ bvExactSeparates
      (fun α n ↦ emb.regularOpenHom (a α n)) (fun α n ↦ emb.regularOpenHom (b α n))
      (fun k n ↦ emb.regularOpenHom (c₀ k n)) := by
    rw [bvExactSeparates_def]
    refine le_sInf ?_
    rintro _ ⟨α, rfl⟩
    have hα : toRegularOpen qStar ≤ ⨆ k : ℕ, bvSepFactor
        (fun α' n ↦ emb.regularOpenHom (a α' n))
        (fun α' n ↦ emb.regularOpenHom (b α' n)) (c₁ k) α :=
      hq_le_c₁.trans (sInf_le ⟨α, rfl⟩)
    calc toRegularOpen qStar
        = toRegularOpen qStar ⊓ ⨆ k : ℕ, bvSepFactor
            (fun α' n ↦ emb.regularOpenHom (a α' n))
            (fun α' n ↦ emb.regularOpenHom (b α' n)) (c₁ k) α := (inf_eq_left.mpr hα).symm
      _ = ⨆ k : ℕ, (toRegularOpen qStar ⊓ bvSepFactor
            (fun α' n ↦ emb.regularOpenHom (a α' n))
            (fun α' n ↦ emb.regularOpenHom (b α' n)) (c₁ k) α) := inf_iSup_eq _ _
      _ ≤ ⨆ k : ℕ, bvSepFactor
            (fun α' n ↦ emb.regularOpenHom (a α' n))
            (fun α' n ↦ emb.regularOpenHom (b α' n))
            (fun n ↦ emb.regularOpenHom (c₀ k n)) α :=
          iSup_mono fun k ↦ inf_bvSepFactor_le_of_inf_eq (hq_eq k) α
  have hmap : emb.regularOpenHom (bvExactSeparates a b c₀) =
      bvExactSeparates (fun α n ↦ emb.regularOpenHom (a α n))
        (fun α n ↦ emb.regularOpenHom (b α n))
        (fun k n ↦ emb.regularOpenHom (c₀ k n)) := by
    rw [bvExactSeparates_def, bvExactSeparates_def, map_sInf, ← Set.range_comp]
    congr 2; ext α
    simp only [Function.comp_apply, map_iSup, map_inf, map_iInf, himp_eq, map_sup, map_compl]
  rw [← hmap, hexact c₀, map_bot] at hq_le_lift
  exact toRegularOpen_ne_bot qStar (le_bot_iff.mp hq_le_lift)

private noncomputable def sepCand {P : Type u} [Preorder P]
    (a₁ b₁ : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ →
      RegularOpenAlgebra (TwoStep (bvCollapseFiber P (CollapseTarget P))))
    (ξ : (Ordinal.omega 1 : Ordinal.{u}).ToType)
    (ih : ∀ ζ < ξ, (Ordinal.omega 1 : Ordinal.{u}).ToType →
      RegularOpenAlgebra (TwoStep (bvCollapseFiber P (CollapseTarget P))))
    (ζ : {β : (Ordinal.omega 1 : Ordinal.{u}).ToType // β < ξ})
    (r : ℕ) (j : Fin r)
    (prev : Fin j.val → {β : (Ordinal.omega 1 : Ordinal.{u}).ToType // β < ξ})
    (F : Fin r → Finset ℕ) (m : ℕ) :
    RegularOpenAlgebra (TwoStep (bvCollapseFiber P (CollapseTarget P))) :=
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let emb := TwoStep.isCompleteEmbedding_inl (bvCollapseFiber P (CollapseTarget P))
  ⨆ (seq : ℕ → (Fin r → Ω) → RegularOpenAlgebra P),
    bvCollapseEval ζ.val ⟨r, seq⟩ ⊓
    ⨆ (n : ℕ) (v : Fin r → Ω),
      emb.regularOpenHom (seq n v) ⊓
      (⨅ i : Fin j.val,
        crossWithVal a₁ b₁ (v ⟨i.val, i.isLt.trans j.isLt⟩) (ih (prev i).val (prev i).property)) ⊓
      (⨅ (t : Fin r) (_ : j.val < t.val) (m' : ℕ) (_ : m' ∈ F t), a₁ (v t) m') ⊓
      a₁ (v j) m

private structure LusinOrdVal {P : Type u} [Preorder P]
    (a₁ b₁ : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ →
      RegularOpenAlgebra (TwoStep (bvCollapseFiber P (CollapseTarget P))))
    (ξ : (Ordinal.omega 1 : Ordinal.{u}).ToType)
    (ih : ∀ ζ < ξ, (Ordinal.omega 1 : Ordinal.{u}).ToType →
      RegularOpenAlgebra (TwoStep (bvCollapseFiber P (CollapseTarget P)))) : Type u where
  val : (Ordinal.omega 1 : Ordinal.{u}).ToType →
    RegularOpenAlgebra (TwoStep (bvCollapseFiber P (CollapseTarget P)))
  pairwise_disj : ∀ ⦃α₁ α₂⦄, α₁ ≠ α₂ → val α₁ ⊓ val α₂ = ⊥
  dense_decide : ∀ t₀ : TwoStep (bvCollapseFiber P (CollapseTarget P)),
    ∃ s ≤ t₀, ∃ α ≥ ξ, toRegularOpen s ≤ val α
  sup_tail_eq_top : ⨆ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (_ : ξ ≤ α), val α = ⊤
  le_compl_sep :
    ∀ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType)
      (ζ : {β : (Ordinal.omega 1 : Ordinal.{u}).ToType // β < ξ})
      (r : ℕ) (j : Fin r)
      (prev : Fin j.val → {β : (Ordinal.omega 1 : Ordinal.{u}).ToType // β < ξ})
      (F : Fin r → Finset ℕ),
      val α ≤ (bvSepFactor a₁ b₁ (sepCand a₁ b₁ ξ ih ζ r j prev F) α)ᶜ

private lemma exists_lusinOrdVal {P : Type u} [Preorder P]
    {a₁ b₁ : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ →
      RegularOpenAlgebra (TwoStep (bvCollapseFiber P (CollapseTarget P)))}
    (hdisj₁ : ∀ α n, a₁ α n ⊓ b₁ α n = ⊥)
    (hexact₁ : ∀ c₁ : ℕ → ℕ →
      RegularOpenAlgebra (TwoStep (bvCollapseFiber P (CollapseTarget P))),
      bvExactSeparates a₁ b₁ c₁ = ⊥)
    (ξ : (Ordinal.omega 1 : Ordinal.{u}).ToType)
    (ih : ∀ ζ < ξ, (Ordinal.omega 1 : Ordinal.{u}).ToType →
      RegularOpenAlgebra (TwoStep (bvCollapseFiber P (CollapseTarget P)))) :
    Nonempty (LusinOrdVal a₁ b₁ ξ ih) := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let P₁ := TwoStep (bvCollapseFiber P (CollapseTarget P))
  let Sub := {β : Ω // β < ξ}
  have hSub_cnt : Countable Sub := (Ordinal.countable_Iio_omegaOneToType ξ).to_subtype
  let Idx := Unit ⊕ (Sub ⊕
    Sigma fun ζ : Sub ↦ Sigma fun r : ℕ ↦ Sigma fun j : Fin r ↦
      (Fin j.val → Sub) × (Fin r → Finset ℕ))
  have hIdx_cnt : Countable Idx := inferInstance
  have hIdx_ne : Nonempty Idx := ⟨Sum.inl ()⟩
  obtain ⟨eIdx, heIdx⟩ := exists_surjective_nat Idx
  let cOf : Idx → ℕ → RegularOpenAlgebra P₁
    | Sum.inl () => fun _ ↦ ⊥
    | Sum.inr (Sum.inl β) => a₁ β.val
    | Sum.inr (Sum.inr ⟨ζ, r, j, prev, F⟩) => sepCand a₁ b₁ ξ ih ζ r j prev F
  let c₁ : ℕ → ℕ → RegularOpenAlgebra P₁ := fun k ↦ cOf (eIdx k)
  let factorSup : Ω → RegularOpenAlgebra P₁ :=
    fun α ↦ ⨆ k : ℕ, bvSepFactor a₁ b₁ (c₁ k) α
  have hlt_top : ∀ β : Ω, β < ξ → factorSup β = ⊤ := fun β hβ ↦ by
    obtain ⟨k, hk⟩ := heIdx (Sum.inr (Sum.inl ⟨β, hβ⟩))
    refine top_unique ?_
    calc (⊤ : RegularOpenAlgebra P₁)
        = bvSepFactor a₁ b₁ (a₁ β) β := (bvSepFactor_self (hdisj₁ β)).symm
      _ = bvSepFactor a₁ b₁ (c₁ k) β := by simp [c₁, hk, cOf]
      _ ≤ factorSup β := le_iSup (fun m ↦ bvSepFactor a₁ b₁ (c₁ m) β) k
  let D : Set P₁ := {s : P₁ | ∃ α ≥ ξ, toRegularOpen s ≤ (factorSup α)ᶜ}
  have hD_dense : IsDense D := isDense_iff.mpr fun t₀ ↦ by
    have hinf_bot : sInf (Set.range factorSup) = ⊥ := hexact₁ c₁
    have hsup_top : (⨆ α : Ω, (factorSup α)ᶜ) = ⊤ := by
      have hc := congrArg Compl.compl hinf_bot
      rwa [compl_sInf, iSup_range, compl_bot] at hc
    have hex_α : ∃ α : Ω, toRegularOpen t₀ ⊓ (factorSup α)ᶜ ≠ ⊥ := by
      by_contra! hall
      have h0 : toRegularOpen t₀ = ⊥ := by
        calc toRegularOpen t₀
            = toRegularOpen t₀ ⊓ ⨆ α : Ω, (factorSup α)ᶜ := by rw [hsup_top, inf_top_eq]
          _ = ⨆ α : Ω, (toRegularOpen t₀ ⊓ (factorSup α)ᶜ) := inf_iSup_eq _ _
          _ = ⊥ := iSup_eq_bot.mpr hall
      exact toRegularOpen_ne_bot t₀ h0
    obtain ⟨α, hα_ne⟩ := hex_α
    obtain ⟨s₀, hs₀⟩ := exists_toRegularOpen_le hα_ne
    obtain ⟨s, hss₀, hst₀⟩ := compat_iff.mp
      ((toRegularOpen_le_iff.mp (hs₀.trans inf_le_left)) s₀ le_rfl)
    have hs_compl : toRegularOpen s ≤ (factorSup α)ᶜ :=
      (toRegularOpen.monotone hss₀).trans (hs₀.trans inf_le_right)
    have hξα : ξ ≤ α := by
      by_contra hlt
      rw [hlt_top α (lt_of_not_ge hlt), compl_top] at hs_compl
      exact toRegularOpen_ne_bot s (le_bot_iff.mp hs_compl)
    exact ⟨s, hst₀, α, hξα, hs_compl⟩
  obtain ⟨A, hAD, hA_max⟩ := hD_dense.exists_maxAntichain_subset
  obtain ⟨hA_anti, hA_pre⟩ := isMaxAntichain_compat_iff.mp hA_max
  choose αWit hαWit_ge hαWit_compl using fun a : A ↦ hAD a.property
  let val : Ω → RegularOpenAlgebra P₁ := fun α ↦
    ⨆ (a : A) (_ : αWit a = α), toRegularOpen a.val
  have hval_disj : ∀ ⦃α₁ α₂ : Ω⦄, α₁ ≠ α₂ → val α₁ ⊓ val α₂ = ⊥ := fun α₁ α₂ hne ↦ by
    dsimp only [val]
    simp_rw [iSup_inf_eq, inf_iSup_eq]
    refine iSup_eq_bot.mpr fun a₁ ↦ iSup_eq_bot.mpr fun h₁ ↦
      iSup_eq_bot.mpr fun a₂ ↦ iSup_eq_bot.mpr fun h₂ ↦ ?_
    have ha_ne : a₁.val ≠ a₂.val := fun heq ↦
      hne (h₁.symm.trans ((congrArg αWit (Subtype.ext heq)).trans h₂))
    exact disjoint_iff.mp (disjoint_toRegularOpen_iff.mpr
      (isAntichain_compat_iff.mp hA_anti a₁.property a₂.property ha_ne))
  have hval_dense : ∀ t₀ : P₁, ∃ s ≤ t₀, ∃ α ≥ ξ, toRegularOpen s ≤ val α := fun t₀ ↦ by
    obtain ⟨a, haA, hca⟩ := isPredense_iff.mp hA_pre t₀
    obtain ⟨s, hst₀, hsa⟩ := compat_iff.mp hca
    exact ⟨s, hst₀, αWit ⟨a, haA⟩, hαWit_ge ⟨a, haA⟩,
      (toRegularOpen.monotone hsa).trans (le_iSup₂_of_le ⟨a, haA⟩ rfl le_rfl)⟩
  have hval_top : (⨆ (α : Ω) (_ : ξ ≤ α), val α) = ⊤ := by
    by_contra hne_top
    have hc_ne : (⨆ (α : Ω) (_ : ξ ≤ α), val α)ᶜ ≠ ⊥ :=
      fun h0 ↦ hne_top (by simpa using congrArg Compl.compl h0)
    obtain ⟨t₀, ht₀⟩ := exists_toRegularOpen_le hc_ne
    obtain ⟨s, hst₀, α, hαξ, hs_val⟩ := hval_dense t₀
    have hs_sup : toRegularOpen s ≤ ⨆ (α' : Ω) (_ : ξ ≤ α'), val α' :=
      le_iSup₂_of_le α hαξ hs_val
    exact toRegularOpen_ne_bot s (le_bot_iff.mp
      ((le_inf hs_sup ((toRegularOpen.monotone hst₀).trans ht₀)).trans_eq inf_compl_eq_bot))
  have hval_sep : ∀ (α : Ω) (ζ : Sub) (r : ℕ) (j : Fin r)
      (prev : Fin j.val → Sub) (F : Fin r → Finset ℕ),
      val α ≤ (bvSepFactor a₁ b₁ (sepCand a₁ b₁ ξ ih ζ r j prev F) α)ᶜ :=
    fun α ζ r j prev F ↦ by
      obtain ⟨k, hk⟩ := heIdx (Sum.inr (Sum.inr ⟨ζ, r, j, prev, F⟩))
      refine iSup₂_le fun a ha_eq ↦ ?_
      have hle_k : bvSepFactor a₁ b₁ (sepCand a₁ b₁ ξ ih ζ r j prev F) α ≤ factorSup α := by
        have hc_eq : c₁ k = sepCand a₁ b₁ ξ ih ζ r j prev F := by simp [c₁, hk, cOf]
        rw [← hc_eq]
        exact le_iSup (fun m ↦ bvSepFactor a₁ b₁ (c₁ m) α) k
      exact (ha_eq ▸ hαWit_compl a).trans (compl_anti hle_k)
  exact ⟨⟨val, hval_disj, hval_dense, hval_top, hval_sep⟩⟩

private theorem hasForcedChainCondition_crossCliqueFiber
    {P : Type u} [Preorder P] [OrderTop P] [IsProper P]
    {a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P}
    (hdisj : ∀ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (n : ℕ), a α n ⊓ b α n = ⊥)
    (hnonsep : ∀ c : ℕ → ℕ → RegularOpenAlgebra P, bvModFiniteSeparates a b c = ⊥) :
    let F₀ := bvCollapseFiber P (CollapseTarget P)
    let emb₀ := TwoStep.isCompleteEmbedding_inl F₀
    let a₁ := fun α n ↦ emb₀.regularOpenHom (a α n)
    let b₁ := fun α n ↦ emb₀.regularOpenHom (b α n)
    ∃ G : (Ordinal.omega 1 : Ordinal.{u}).ToType →
        (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra (TwoStep F₀),
      (∀ ξ ⦃α₁ α₂⦄, α₁ ≠ α₂ → G ξ α₁ ⊓ G ξ α₂ = ⊥) ∧
      (∀ ξ, ⨆ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (_ : ξ ≤ α), G ξ α = ⊤) ∧
      (cliqueFiber (fun ξ ζ ↦ crossValPair a₁ b₁ (G ξ) (G ζ))).HasForcedChainCondition
        (Cardinal.aleph 1) := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let F₀ := bvCollapseFiber P (CollapseTarget P)
  let P₁ := TwoStep F₀
  let emb₀ := TwoStep.isCompleteEmbedding_inl F₀
  let a₁ : Ω → ℕ → RegularOpenAlgebra P₁ := fun α n ↦ emb₀.regularOpenHom (a α n)
  let b₁ : Ω → ℕ → RegularOpenAlgebra P₁ := fun α n ↦ emb₀.regularOpenHom (b α n)
  have hdisj₁ : ∀ α n, a₁ α n ⊓ b₁ α n = ⊥ := fun α n ↦ by
    dsimp only [a₁, b₁]; rw [← map_inf, hdisj α n, map_bot]
  have hexact₁ : ∀ c₁ : ℕ → ℕ → RegularOpenAlgebra P₁, bvExactSeparates a₁ b₁ c₁ = ⊥ :=
    bvExactSeparates_lift_bvCollapseFiber hdisj hnonsep
  let stepFn : ∀ (ξ : Ω), (∀ ζ < ξ, Ω → RegularOpenAlgebra P₁) → (Ω → RegularOpenAlgebra P₁) :=
    fun ξ ih ↦ (Classical.choice (exists_lusinOrdVal hdisj₁ hexact₁ ξ ih)).val
  let G : Ω → Ω → RegularOpenAlgebra P₁ := WellFounded.fix wellFounded_lt stepFn
  have hG_spec : ∀ ξ : Ω,
      (∀ ⦃α₁ α₂⦄, α₁ ≠ α₂ → G ξ α₁ ⊓ G ξ α₂ = ⊥) ∧
      (∀ t₀ : P₁, ∃ s ≤ t₀, ∃ α ≥ ξ, toRegularOpen s ≤ G ξ α) ∧
      (⨆ (α : Ω) (_ : ξ ≤ α), G ξ α = ⊤) ∧
      (∀ (α : Ω) (ζ : {β : Ω // β < ξ}) (r : ℕ) (j : Fin r)
        (prev : Fin j.val → {β : Ω // β < ξ}) (F : Fin r → Finset ℕ),
        G ξ α ≤ (bvSepFactor a₁ b₁ (sepCand a₁ b₁ ξ (fun ζ' _ ↦ G ζ') ζ r j prev F) α)ᶜ) :=
    fun ξ ↦ by
      let L := Classical.choice (exists_lusinOrdVal hdisj₁ hexact₁ ξ (fun ζ' _ ↦ G ζ'))
      have hfix : G ξ = L.val := WellFounded.fix_eq wellFounded_lt stepFn ξ
      rw [hfix]
      exact ⟨L.pairwise_disj, L.dense_decide, L.sup_tail_eq_top, L.le_compl_sep⟩
  let W : Ω → Ω → RegularOpenAlgebra P₁ := fun ξ ζ ↦ crossValPair a₁ b₁ (G ξ) (G ζ)
  let F₁ := cliqueFiber W
  refine ⟨G, fun ξ ↦ (hG_spec ξ).1, fun ξ ↦ (hG_spec ξ).2.2.1, ?_⟩
  let eOrd : Ω ≃ (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType :=
    Equiv.cast (congrArg Ordinal.ToType (Cardinal.ord_aleph 1).symm)
  obtain ⟨ω₀⟩ := Ordinal.nonempty_omegaOneToType.{u}
  intro t₀ z₀
  let z : Ω → CliqueName W t₀ := fun η ↦ z₀ (eOrd η)
  rcases exists_compat_or_root_petals_cliqueFiber W t₀ z with
    ⟨r, hrt₀, ξ, ζ, hne, hc⟩ | ⟨r₁, hr₁t₀, R, k, hk_pos, hpetals⟩
  · exact ⟨r, hrt₀, eOrd ξ, eOrd ζ, eOrd.injective.ne hne, hc⟩
  · obtain ⟨r₂, hr₂r₁, bx, hcoh_bx⟩ := exists_coherentlyUnbounded_crossBox a₁ b₁ G
      (fun ξ ↦ (hG_spec ξ).1)
      (fun ξ q ↦ let ⟨s, hs, α, _, h⟩ := (hG_spec ξ).2.1 q; ⟨s, hs, α, h⟩)
      z hr₁t₀ hpetals
    let MatchPat : (Fin k → Finset ℕ) → P₁ → Prop := fun F t ↦
      ∃ (η' : Ω) (dom' : Finset Ω) (hcard' : (dom' \ R).card = k) (y' : Fin k → Ω),
        MatchesCrossBox a₁ b₁ G z R bx t η' dom' hcard' y' ∧
        ∀ idx : Fin k, ∀ m ∈ F idx, toRegularOpen t ≤ a₁ (y' idx) m
    have hMatchPat_mono : ∀ {F : Fin k → Finset ℕ} {s t : P₁},
        s ≤ t → MatchPat F t → MatchPat F s := by
      rintro _ _ _ hst ⟨η', dom', hcard', y', hm, hF⟩
      exact ⟨η', dom', hcard', y', hm.mono hst,
        fun idx m hmF ↦ (toRegularOpen.monotone hst).trans (hF idx m hmF)⟩
    have hPat_ne : Nonempty (Fin k → Finset ℕ) := ⟨fun _ ↦ ∅⟩
    obtain ⟨ePat, hePat⟩ := exists_surjective_nat (Fin k → Finset ℕ)
    let Epat : ℕ → DenseOpenSet P₁ := fun n ↦
      ⟨{t : P₁ | MatchPat (ePat n) t ∨ ∀ t' ≤ t, ¬ MatchPat (ePat n) t'},
        isDense_iff.mpr fun t ↦ by
          by_cases hex : ∃ t' ≤ t, MatchPat (ePat n) t'
          · obtain ⟨t', ht', hm⟩ := hex; exact ⟨t', ht', Or.inl hm⟩
          · push Not at hex; exact ⟨t, le_rfl, Or.inr hex⟩,
        fun t s hst hmem ↦ hmem.elim
          (fun hm ↦ Or.inl (hMatchPat_mono hst hm))
          fun hno ↦ Or.inr fun t' ht' ↦ hno t' (ht'.trans hst)⟩
    obtain ⟨uStar, huStar, M, hM_le, hM_anti, hM_pre, hM_E⟩ :=
      exists_antichain_seq_bvCollapseFiber r₂.fst r₂.snd Epat
    let MPos : ℕ → Set P := fun n ↦
      {p : P | ∃ hp : p ∈ M n, MatchPat (ePat n) ⟨p, F₀.res (hM_le n p hp) uStar⟩}
    choose hpM ηWit domWit hcardWit yWit hMatchWit hPatWit using
      fun (n : ℕ) (u : MPos n) ↦ u.property
    let seqP : ℕ → (Fin k → Ω) → RegularOpenAlgebra P := fun n v ↦
      ⨆ (u : MPos n) (_ : yWit n u = v), toRegularOpen u.val
    let qStar : P₁ := ⟨r₂.fst, uStar⟩
    have hqStar_r₂ : qStar ≤ r₂ := ⟨le_rfl, huStar.trans_eq (F₀.res_refl r₂.fst r₂.snd).symm⟩
    obtain ⟨r₄, hr₄qStar, ζStar, hr₄_eval⟩ :=
      exists_le_bvCollapseEval qStar ⟨k, seqP⟩
    let Rbnd : ℕ → P → Ω → Prop := fun n p γ ↦
      (∃ u : MPos n, p ≤ u.val ∧ ηWit n u < γ) ∨ ∀ u : MPos n, ¬ Compat p u.val
    have hRbnd_persist : ∀ n {p q : P} {γ : Ω}, q ≤ p → Rbnd n p γ → Rbnd n q γ :=
      fun _ {_ _ _} hqp hR ↦ hR.elim
        (fun ⟨u, hp, hlt⟩ ↦ Or.inl ⟨u, hqp.trans hp, hlt⟩)
        fun hnc ↦ Or.inr fun u hc ↦ hnc u (hc.of_le_left hqp)
    have hRbnd_dense : ∀ n (p : P), ∃ q ≤ p, ∃ γ : Ω, Rbnd n q γ := fun n p ↦ by
      by_cases hex : ∃ u : MPos n, Compat p u.val
      · obtain ⟨u, hc⟩ := hex
        obtain ⟨q, hqp, hqu⟩ := compat_iff.mp hc
        exact ⟨q, hqp, Ordinal.omegaOneSucc (ηWit n u),
          Or.inl ⟨u, hqu, Ordinal.lt_omegaOneSucc _⟩⟩
      · push Not at hex; exact ⟨p, le_rfl, ω₀, Or.inr hex⟩
    obtain ⟨p₄, hp₄r₄, Abnd, hAbnd⟩ :=
      IsProper.exists_countableSubset_covering Rbnd hRbnd_persist hRbnd_dense r₄.fst
    obtain ⟨γBnd, hγBnd⟩ := Ordinal.exists_gt_of_countable_omegaOneToType
      (Set.CountableSubset.countable_coe Abnd)
    let r₄' : P₁ := ⟨p₄, F₀.res hp₄r₄ r₄.snd⟩
    have hr₄'_r₄ : r₄' ≤ r₄ := ⟨hp₄r₄, le_rfl⟩
    have hr₄'_r₂ : r₄' ≤ r₂ := (hr₄'_r₄.trans hr₄qStar).trans hqStar_r₂
    obtain ⟨r₅, hr₅r₄', γ₁, hγ₁_ge, η, dom_η, hcard_η, y_η, hη_ge, hβ_ge, hm_η⟩ :=
      hcoh_bx r₄' hr₄'_r₂ (max (Ordinal.omegaOneSucc ζStar) γBnd)
    have hγBnd_η : γBnd ≤ η := ((le_max_right _ γBnd).trans hγ₁_ge).trans hη_ge
    have hζ_lt_pet : ∀ idx : Fin k, ζStar < (dom_η \ R).orderEmbOfFin hcard_η idx := fun idx ↦
      Ordinal.omegaOneSucc_le_iff.mp
        (((le_max_left (Ordinal.omegaOneSucc ζStar) γBnd).trans hγ₁_ge).trans
          (hβ_ge _ (Finset.orderEmbOfFin_mem (dom_η \ R) hcard_η idx)))
    have hr₅_qStar : r₅ ≤ qStar := (hr₅r₄'.trans hr₄'_r₄).trans hr₄qStar
    have hr₅_eval : toRegularOpen r₅ ≤ bvCollapseEval ζStar ⟨k, seqP⟩ :=
      (toRegularOpen.monotone (hr₅r₄'.trans hr₄'_r₄)).trans hr₄_eval
    -- Finite induction on `j = 0, ..., k`
    have hInd : ∀ j : ℕ, j ≤ k →
        ∀ (q : P₁), q ≤ r₅ → ∀ F : Fin k → Finset ℕ,
          (∀ (t : Fin k), j ≤ t.val → ∀ m' ∈ F t, toRegularOpen q ≤ a₁ (y_η t) m') →
          ∃ (q' : P₁), q' ≤ q ∧ ∃ (n : ℕ) (u : MPos n),
            q' ≤ ⟨u.val, F₀.res (hM_le n u.val (hpM n u)) uStar⟩ ∧
            (∀ (i : Fin k), i.val < j →
              toRegularOpen q' ≤ crossPair a₁ b₁ (yWit n u i) (y_η i)) ∧
            (∀ (t : Fin k), j ≤ t.val → ∀ m' ∈ F t,
              toRegularOpen q' ≤ a₁ (yWit n u t) m') := by
      intro j
      induction j with
      | zero =>
        intro _ q hqr₅ F hF
        obtain ⟨n, hn⟩ := hePat F
        have hq_r₂ : q.fst ≤ r₂.fst := (hqr₅.trans hr₅_qStar).1
        obtain ⟨a, haM, hca⟩ := isPredenseBelow_iff.mp (hM_pre n) q.fst hq_r₂
        obtain ⟨p', hp'q, hp'a⟩ := compat_iff.mp hca
        let q' : P₁ := ⟨p', F₀.res hp'q q.snd⟩
        have hq'q : q' ≤ q := ⟨hp'q, le_rfl⟩
        let qa : P₁ := ⟨a, F₀.res (hM_le n a haM) uStar⟩
        have hq'qa : q' ≤ qa :=
          ⟨hp'a, ((F₀.res hp'q).monotone (hqr₅.trans hr₅_qStar).2).trans_eq
            ((F₀.res_trans hp'q hq_r₂ uStar).trans
              (F₀.res_trans hp'a (hM_le n a haM) uStar).symm)⟩
        have ha_pos : MatchPat (ePat n) qa := by
          rcases hM_E n a haM with hm_pos | hm_no
          · exact hm_pos
          · exfalso
            refine hm_no q' hq'qa ⟨η, dom_η, hcard_η, y_η, hm_η.mono (hq'q.trans hqr₅), ?_⟩
            rw [hn]
            exact fun idx m hmF ↦
              (toRegularOpen.monotone hq'q).trans (hF idx (Nat.zero_le _) m hmF)
        let u : MPos n := ⟨a, haM, ha_pos⟩
        refine ⟨q', hq'q, n, u, hq'qa, fun i hi ↦ False.elim (Nat.not_lt_zero i.val hi),
          fun t _ m' hm' ↦ ?_⟩
        have hmF : m' ∈ ePat n t := hn.symm ▸ hm'
        exact (toRegularOpen.monotone hq'qa).trans (hPatWit n u t m' hmF)
      | succ j ih =>
        intro hj1 q hqr₅ F hF
        have hj : j < k := Nat.lt_of_succ_le hj1
        let jFin : Fin k := ⟨j, hj⟩
        let ξ_j : Ω := (dom_η \ R).orderEmbOfFin hcard_η jFin
        let ζSub : {β : Ω // β < ξ_j} := ⟨ζStar, hζ_lt_pet jFin⟩
        let prev : Fin jFin.val → {β : Ω // β < ξ_j} := fun i ↦
          ⟨(dom_η \ R).orderEmbOfFin hcard_η ⟨i.val, i.isLt.trans hj⟩,
            ((dom_η \ R).orderEmbOfFin hcard_η).strictMono (Fin.mk_lt_mk.mpr i.isLt)⟩
        let C := sepCand a₁ b₁ ξ_j (fun ζ' _ ↦ G ζ') ζSub k jFin prev F
        have hClaimA : toRegularOpen q ≤ ⨅ m : ℕ, a₁ (y_η jFin) m ⇨ C m := by
          refine le_iInf fun m ↦ le_himp_iff.mpr ?_
          by_contra hnot_le
          have hne_c : (toRegularOpen q ⊓ a₁ (y_η jFin) m) ⊓ (C m)ᶜ ≠ ⊥ := by
            rw [← sdiff_eq]; exact fun h0 ↦ hnot_le (sdiff_eq_bot_iff.mp h0)
          obtain ⟨s₀, hs₀⟩ := exists_toRegularOpen_le hne_c
          obtain ⟨s₁, hs₁s₀, hs₁q⟩ := compat_iff.mp
            ((toRegularOpen_le_iff.mp ((hs₀.trans inf_le_left).trans inf_le_left)) s₀ le_rfl)
          let F' : Fin k → Finset ℕ := fun t ↦ if t = jFin then {m} else F t
          have hF' : ∀ (t : Fin k), j ≤ t.val → ∀ m' ∈ F' t,
              toRegularOpen s₁ ≤ a₁ (y_η t) m' := fun t hjt m' hm' ↦ by
            dsimp only [F'] at hm'
            by_cases htj : t = jFin
            · subst htj
              rw [ite_eq_left rfl, Finset.mem_singleton] at hm'
              subst hm'
              exact (toRegularOpen.monotone hs₁s₀).trans
                ((hs₀.trans inf_le_left).trans inf_le_right)
            · rw [ite_eq_right htj] at hm'
              have hj1t : j + 1 ≤ t.val :=
                Nat.succ_le_of_lt (lt_of_le_of_ne hjt fun h ↦ htj (Fin.ext h.symm))
              exact (toRegularOpen.monotone hs₁q).trans (hF t hj1t m' hm')
          obtain ⟨q', hq's₁, n, u, hq'qa, hcross_lt, ha_ge⟩ :=
            ih hj.le s₁ (hs₁q.trans hqr₅) F' hF'
          have hq'_r₅ : q' ≤ r₅ := (hq's₁.trans hs₁q).trans hqr₅
          have hq'_seq : toRegularOpen q' ≤ emb₀.regularOpenHom (seqP n (yWit n u)) := by
            have hqa_inl : (⟨u.val, F₀.res (hM_le n u.val (hpM n u)) uStar⟩ : P₁) ≤
                TwoStep.inl F₀ u.val := ⟨le_rfl, le_top.trans_eq (F₀.res_top le_rfl).symm⟩
            have hu_seq : toRegularOpen u.val ≤ seqP n (yWit n u) :=
              le_iSup₂_of_le u rfl le_rfl
            exact ((toRegularOpen.monotone (hq'qa.trans hqa_inl)).trans
              (emb₀.toRegularOpen_le_regularOpenHom u.val)).trans
              (OrderHomClass.mono emb₀.regularOpenHom hu_seq)
          have hq'_C : toRegularOpen q' ≤ C m := by
            refine le_iSup_of_le seqP (le_inf ((toRegularOpen.monotone hq'_r₅).trans hr₅_eval) ?_)
            refine le_iSup₂_of_le n (yWit n u)
              (le_inf (le_inf (le_inf hq'_seq ?_) ?_) ?_)
            · refine le_iInf fun i ↦ ?_
              let iFin : Fin k := ⟨i.val, i.isLt.trans hj⟩
              exact le_crossWithVal_of_le
                ((toRegularOpen.monotone hq'_r₅).trans (hm_η.2.2.1 iFin))
                (hcross_lt iFin i.isLt)
            · refine le_iInf fun t ↦ le_iInf fun hjt ↦ le_iInf fun m' ↦ le_iInf fun hm' ↦ ?_
              have htj : t ≠ jFin := fun h ↦ (ne_of_gt hjt) (congrArg Fin.val h)
              have hmF' : m' ∈ F' t := by dsimp only [F']; rwa [ite_eq_right htj]
              exact ha_ge t hjt.le m' hmF'
            · have hmF' : m ∈ F' jFin := by simp [F']
              exact ha_ge jFin le_rfl m hmF'
          have hq'_cC : toRegularOpen q' ≤ (C m)ᶜ :=
            (toRegularOpen.monotone (hq's₁.trans hs₁s₀)).trans (hs₀.trans inf_le_right)
          exact toRegularOpen_ne_bot q'
            (le_bot_iff.mp ((le_inf hq'_C hq'_cC).trans_eq inf_compl_eq_bot))
        have hq_not_sep : toRegularOpen q ≤ (bvSepFactor a₁ b₁ C (y_η jFin))ᶜ :=
          ((toRegularOpen.monotone hqr₅).trans (hm_η.2.2.1 jFin)).trans
            ((hG_spec ξ_j).2.2.2 (y_η jFin) ζSub k jFin prev F)
        have hex_m : ∃ m : ℕ, (toRegularOpen q ⊓ b₁ (y_η jFin) m) ⊓ C m ≠ ⊥ := by
          by_contra! hall
          have hB : toRegularOpen q ≤ ⨅ m : ℕ, b₁ (y_η jFin) m ⇨ (C m)ᶜ :=
            le_iInf fun m ↦ le_himp_iff.mpr
              (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (hall m)))
          exact toRegularOpen_ne_bot q
            (le_bot_iff.mp ((le_inf (le_inf hClaimA hB) hq_not_sep).trans_eq inf_compl_eq_bot))
        obtain ⟨m, hm_ne⟩ := hex_m
        have hex_seq : ∃ (n : ℕ) (v : Fin k → Ω),
            (toRegularOpen q ⊓ b₁ (y_η jFin) m) ⊓
              (emb₀.regularOpenHom (seqP n v) ⊓
                (⨅ i : Fin jFin.val,
                  crossWithVal a₁ b₁ (v ⟨i.val, i.isLt.trans hj⟩) (G (prev i).val)) ⊓
                (⨅ (t : Fin k) (_ : jFin.val < t.val) (m' : ℕ) (_ : m' ∈ F t), a₁ (v t) m') ⊓
                a₁ (v jFin) m) ≠ ⊥ := by
          by_contra! hall
          refine hm_ne ?_
          dsimp only [C, sepCand]
          simp_rw [inf_iSup_eq]
          refine iSup_eq_bot.mpr fun seq ↦ iSup_eq_bot.mpr fun n ↦ iSup_eq_bot.mpr fun v ↦ ?_
          by_cases hseq : seq = seqP
          · subst hseq
            exact le_bot_iff.mp ((inf_le_inf_left _ inf_le_right).trans_eq (hall n v))
          · have hne_pair : (⟨k, seq⟩ : CollapseTarget P) ≠ ⟨k, seqP⟩ :=
              fun h ↦ hseq (eq_of_heq (Sigma.mk.inj h).2)
            have hq_ev : toRegularOpen q ≤ bvCollapseEval ζSub.val ⟨k, seqP⟩ :=
              (toRegularOpen.monotone hqr₅).trans hr₅_eval
            have hdisj_ev : toRegularOpen q ⊓ bvCollapseEval ζSub.val ⟨k, seq⟩ = ⊥ :=
              le_bot_iff.mp ((inf_le_inf_right _ hq_ev).trans_eq
                (bvCollapseEval_inf_eq_bot_of_ne ζSub.val hne_pair.symm))
            exact le_bot_iff.mp
              ((le_inf (inf_le_left.trans inf_le_left)
                (inf_le_right.trans inf_le_left)).trans_eq hdisj_ev)
        obtain ⟨n, v, hnv_ne⟩ := hex_seq
        let restOf : (Fin k → Ω) → RegularOpenAlgebra P₁ := fun v' ↦
          (⨅ i : Fin jFin.val,
            crossWithVal a₁ b₁ (v' ⟨i.val, i.isLt.trans hj⟩) (G (prev i).val)) ⊓
          (⨅ (t : Fin k) (_ : jFin.val < t.val) (m' : ℕ) (_ : m' ∈ F t), a₁ (v' t) m') ⊓
          a₁ (v' jFin) m
        have hex_u : ∃ (u : MPos n), v = yWit n u ∧
            ((toRegularOpen q ⊓ b₁ (y_η jFin) m) ⊓ restOf v) ⊓
              emb₀.regularOpenHom (toRegularOpen u.val) ≠ ⊥ := by
          by_contra! hall
          refine hnv_ne ?_
          have hseq_map : emb₀.regularOpenHom (seqP n v) =
              ⨆ (u : MPos n) (_ : yWit n u = v), emb₀.regularOpenHom (toRegularOpen u.val) := by
            simp only [seqP, map_iSup]
          have hreassoc : (toRegularOpen q ⊓ b₁ (y_η jFin) m) ⊓
              (emb₀.regularOpenHom (seqP n v) ⊓
                (⨅ i : Fin jFin.val,
                  crossWithVal a₁ b₁ (v ⟨i.val, i.isLt.trans hj⟩) (G (prev i).val)) ⊓
                (⨅ (t : Fin k) (_ : jFin.val < t.val) (m' : ℕ) (_ : m' ∈ F t), a₁ (v t) m') ⊓
                a₁ (v jFin) m) =
              ((toRegularOpen q ⊓ b₁ (y_η jFin) m) ⊓ restOf v) ⊓
                emb₀.regularOpenHom (seqP n v) := by
            dsimp only [restOf]; ac_rfl
          rw [hreassoc, hseq_map]
          simp_rw [inf_iSup_eq]
          exact iSup_eq_bot.mpr fun u ↦ iSup_eq_bot.mpr fun huv ↦ hall u huv.symm
        obtain ⟨u, rfl, hu_ne⟩ := hex_u
        obtain ⟨w₀, hw₀⟩ := exists_toRegularOpen_le hu_ne
        obtain ⟨w₁, hw₁w₀, hw₁q⟩ := compat_iff.mp
          ((toRegularOpen_le_iff.mp
            (((hw₀.trans inf_le_left).trans inf_le_left).trans inf_le_left)) w₀ le_rfl)
        have hw₁_hom : toRegularOpen w₁ ≤ emb₀.regularOpenHom (toRegularOpen u.val) :=
          (toRegularOpen.monotone hw₁w₀).trans (hw₀.trans inf_le_right)
        have hw₁_inl : w₁ ≤ TwoStep.inl F₀ w₁.fst :=
          ⟨le_rfl, le_top.trans_eq (F₀.res_top le_rfl).symm⟩
        have hw₁_fst_hom : toRegularOpen w₁ ≤ emb₀.regularOpenHom (toRegularOpen w₁.fst) :=
          (toRegularOpen.monotone hw₁_inl).trans (emb₀.toRegularOpen_le_regularOpenHom w₁.fst)
        have hc_wu : Compat w₁.fst u.val := by
          by_contra hnc
          have h0 : toRegularOpen w₁.fst ⊓ toRegularOpen u.val = ⊥ :=
            disjoint_iff.mp (disjoint_toRegularOpen_iff.mpr hnc)
          have hle : toRegularOpen w₁ ≤
              emb₀.regularOpenHom (toRegularOpen w₁.fst ⊓ toRegularOpen u.val) :=
            (le_inf hw₁_fst_hom hw₁_hom).trans_eq (map_inf emb₀.regularOpenHom _ _).symm
          rw [h0, map_bot] at hle
          exact toRegularOpen_ne_bot w₁ (le_bot_iff.mp hle)
        obtain ⟨p', hp'w₁, hp'u⟩ := compat_iff.mp hc_wu
        let q_next : P₁ := ⟨p', F₀.res hp'w₁ w₁.snd⟩
        have hq_next_w₁ : q_next ≤ w₁ := ⟨hp'w₁, le_rfl⟩
        have hq_next_q : q_next ≤ q := hq_next_w₁.trans hw₁q
        have hq_next_w₀ : q_next ≤ w₀ := hq_next_w₁.trans hw₁w₀
        have hw₁_qStar : w₁ ≤ qStar := (hw₁q.trans hqr₅).trans hr₅_qStar
        let qa : P₁ := ⟨u.val, F₀.res (hM_le n u.val (hpM n u)) uStar⟩
        have hq_next_qa : q_next ≤ qa :=
          ⟨hp'u, ((F₀.res hp'w₁).monotone hw₁_qStar.2).trans_eq
            ((F₀.res_trans hp'w₁ hw₁_qStar.1 uStar).trans
              (F₀.res_trans hp'u (hM_le n u.val (hpM n u)) uStar).symm)⟩
        have hq_next_b : toRegularOpen q_next ≤ b₁ (y_η jFin) m :=
          (toRegularOpen.monotone hq_next_w₀).trans
            (((hw₀.trans inf_le_left).trans inf_le_left).trans inf_le_right)
        have hq_next_rest : toRegularOpen q_next ≤ restOf (yWit n u) :=
          (toRegularOpen.monotone hq_next_w₀).trans ((hw₀.trans inf_le_left).trans inf_le_right)
        refine ⟨q_next, hq_next_q, n, u, hq_next_qa, fun i hi ↦ ?_, fun t hjt m' hm' ↦ ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
          · let iSub : Fin jFin.val := ⟨i.val, hi_lt⟩
            have hcw : toRegularOpen q_next ≤
                crossWithVal a₁ b₁ (yWit n u i) (G ((dom_η \ R).orderEmbOfFin hcard_η i)) :=
              (hq_next_rest.trans (inf_le_left.trans inf_le_left)).trans (iInf_le _ iSub)
            have hG_i : toRegularOpen q_next ≤
                G ((dom_η \ R).orderEmbOfFin hcard_η i) (y_η i) :=
              (toRegularOpen.monotone (hq_next_q.trans hqr₅)).trans (hm_η.2.2.1 i)
            exact le_crossPair_of_le_crossWithVal ((hG_spec _).1) hG_i hcw
          · have hij : i = jFin := Fin.ext hi_eq
            subst hij
            exact le_iSup_of_le m ((le_inf (hq_next_rest.trans inf_le_right) hq_next_b).trans
              le_sup_left)
        · exact (hq_next_rest.trans (inf_le_left.trans inf_le_right)).trans
            (iInf_le_of_le t (iInf_le_of_le (Nat.lt_of_succ_le hjt)
              (iInf_le_of_le m' (iInf_le _ hm'))))
    obtain ⟨qFinal, hqFinal_r₅, n, u, hqFinal_qa, hdiag, _⟩ :=
      hInd k le_rfl r₅ le_rfl (fun _ ↦ ∅) (fun t ht ↦ False.elim (not_lt_of_ge ht t.isLt))
    obtain ⟨s_p, hs_p, γ, hγA, hRs⟩ := hAbnd n qFinal.fst ((hqFinal_r₅.trans hr₅r₄').1)
    have hs_u : s_p ≤ u.val := hs_p.trans hqFinal_qa.1
    have hη_lt : ηWit n u < η := by
      rcases hRs with ⟨u', hsu', hlt_γ⟩ | hnc
      · have hu'_eq : u' = u := Subtype.ext <| by
          by_contra hne
          exact isAntichain_compat_iff.mp (hM_anti n) (hpM n u') (hpM n u) hne
            (compat_iff.mpr ⟨s_p, hsu', hs_u⟩)
        subst hu'_eq
        exact (hlt_γ.trans (hγBnd γ hγA)).trans_le hγBnd_η
      · exact False.elim (hnc u (compat_iff.mpr ⟨s_p, le_rfl, hs_u⟩))
    have hqFinal_t₀ : qFinal ≤ t₀ :=
      (hqFinal_r₅.trans hr₅_qStar).trans (hqStar_r₂.trans (hr₂r₁.trans hr₁t₀))
    exact ⟨qFinal, hqFinal_t₀, eOrd (ηWit n u), eOrd η, eOrd.injective.ne hη_lt.ne,
      compat_of_matchesCrossBox (fun ξ ↦ (hG_spec ξ).1) hqFinal_t₀
        ((hMatchWit n u).mono hqFinal_qa) (hm_η.mono hqFinal_r₅) (fun i ↦ hdiag i i.isLt)⟩

/-- **Todorčević's Cross-Intersecting Proper Two-Step Forcing Theorem** (S. Todorčević; I. Farah,
*Analytic Quotients: Theory of Liftings for Quotients over Analytic Ideals on the Integers*, Mem.
Amer. Math. Soc. 148 (2000), no. 702, Proposition 3.9.1 / Theorem 3.9.2, p. 145 [MR1711328]):
over any proper forcing preorder `P` with greatest element, if `(a α, b α)` is a `P`-name for an
$\omega_1$-sequence of disjoint pairs of subsets of `ℕ` that is forced not to be $\sigma$-separated
modulo finite sets (`∀ c, bvModFiniteSeparates a b c = ⊥`), then there exist a fibered forcing
family `F : FiberedForcing P Q` with `TwoStep F` proper and Boolean truth values `J α` (`α ∈ dot J`)
in `RegularOpenAlgebra (TwoStep F)` forcing `dot J` to be cofinal in $\omega_1$ and forcing every
distinct pair `α ≠ β` in `dot J` to cross-intersect (`(a α ∩ b β) ∪ (a β ∩ b α) ≠ ∅`). -/
theorem todorcevic_exists_proper_twoStep_crossIntersecting
    (P : Type u) [Preorder P] [OrderTop P] [IsProper P]
    (a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P)
    (hdisj : ∀ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (n : ℕ), a α n ⊓ b α n = ⊥)
    (hnonsep : ∀ c : ℕ → ℕ → RegularOpenAlgebra P, bvModFiniteSeparates a b c = ⊥) :
    ∃ (Q : P → Type u) (_ : ∀ p, Preorder (Q p)) (_ : ∀ p, OrderTop (Q p))
      (F : FiberedForcing P Q)
      (J : (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra (TwoStep F)),
      IsProper (TwoStep F) ∧
      (∀ γ : (Ordinal.omega 1 : Ordinal.{u}).ToType, ⨆ α ≥ γ, J α = ⊤) ∧
      ∀ ⦃α β : (Ordinal.omega 1 : Ordinal.{u}).ToType⦄, α ≠ β →
        J α ⊓ J β ≤
          ⨆ n : ℕ, (TwoStep.isCompleteEmbedding_inl F).regularOpenHom
            ((a α n ⊓ b β n) ⊔ (a β n ⊓ b α n)) := by
  let emb₀ := TwoStep.isCompleteEmbedding_inl (bvCollapseFiber P (CollapseTarget P))
  obtain ⟨G, hG_disj, hG_top, hforced₁⟩ :=
    hasForcedChainCondition_crossCliqueFiber hdisj hnonsep
  exact exists_twoStep_of_crossClique emb₀.regularOpenHom
    (fun u hu h0 ↦ hu (emb₀.injective_regularOpenHom
      (h0.trans (map_bot emb₀.regularOpenHom).symm)))
    a b G hG_disj hG_top hforced₁

/-- Ground-model specialization of `todorcevic_exists_proper_twoStep_crossIntersecting` via
`P = PUnit.{u + 1}`: for every $\omega_1$-indexed family `a, b : ω₁ → Set ℕ` of disjoint subsets of
`ℕ` that is not $\sigma$-separated modulo finite sets, there exist a proper forcing preorder
`R : Type u` with `⊤` and a cofinal Boolean family `J : ω₁ → RegularOpenAlgebra R` whose compatible
distinct indices cross-intersect in the ground model. -/
theorem exists_proper_poset_crossIntersecting
    {a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → Set ℕ}
    (hdisj : ∀ α, Disjoint (a α) (b α))
    (hnonsep : ¬ Set.IsModFiniteSigmaSeparated a b) :
    ∃ (R : Type u) (_ : Preorder R) (_ : OrderTop R)
      (J : (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra R),
      IsProper R ∧
      (∀ γ : (Ordinal.omega 1 : Ordinal.{u}).ToType, ⨆ α ≥ γ, J α = ⊤) ∧
      ∀ ⦃α β : (Ordinal.omega 1 : Ordinal.{u}).ToType⦄, α ≠ β →
        J α ⊓ J β ≠ ⊥ → ((a α ∩ b β) ∪ (a β ∩ b α)).Nonempty := by
  let aBV : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra PUnit.{u + 1} :=
    fun α ↦ bvOfSet (RegularOpenAlgebra PUnit.{u + 1}) (a α)
  let bBV : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra PUnit.{u + 1} :=
    fun α ↦ bvOfSet (RegularOpenAlgebra PUnit.{u + 1}) (b α)
  have hdisjBV : ∀ α n, aBV α n ⊓ bBV α n = ⊥ := fun α ↦
    bvOfSet_inf_eq_bot_of_disjoint _ (hdisj α)
  have hnonsepBV : ∀ c, bvModFiniteSeparates aBV bBV c = ⊥ :=
    (forall_bvModFiniteSeparates_punit_eq_bot_iff a b).mpr hnonsep
  obtain ⟨Q, iPre, iTop, F, J, hprop, hcof, hcross⟩ :=
    todorcevic_exists_proper_twoStep_crossIntersecting PUnit.{u + 1} aBV bBV hdisjBV hnonsepBV
  let _ := iPre; let _ := iTop
  refine ⟨TwoStep F, inferInstance, inferInstance, J, hprop, hcof,
    fun {α β} hne hne_bot ↦ by_contra fun hempty ↦ hne_bot (le_bot_iff.mp ?_)⟩
  refine (hcross hne).trans (iSup_le fun n ↦ ?_)
  have hn1 : ¬ (n ∈ a α ∧ n ∈ b β) := fun h ↦ hempty ⟨n, Or.inl h⟩
  have hn2 : ¬ (n ∈ a β ∧ n ∈ b α) := fun h ↦ hempty ⟨n, Or.inr h⟩
  have h1 : aBV α n ⊓ bBV β n = ⊥ := by
    by_cases ha : n ∈ a α
    · have hb : n ∉ b β := fun hb ↦ hn1 ⟨ha, hb⟩
      simp [aBV, bBV, ha, hb]
    · simp [aBV, ha]
  have h2 : aBV β n ⊓ bBV α n = ⊥ := by
    by_cases ha : n ∈ a β
    · have hb : n ∉ b α := fun hb ↦ hn2 ⟨ha, hb⟩
      simp [aBV, bBV, ha, hb]
    · simp [aBV, ha]
  rw [h1, h2, bot_sup_eq, map_bot]

/-- **Todorčević's Uncountable Cross-Intersecting Dichotomy under $\mathrm{PFA}$**: under
`ProperForcingAxiom.{u}`, every $\omega_1$-indexed family `a, b : ω₁ → Set ℕ` of disjoint subsets
of `ℕ` that is not $\sigma$-separated modulo finite sets admits an uncountable index set `I ⊆ ω₁`
such that `((a α ∩ b β) ∪ (a β ∩ b α)).Nonempty` for all distinct `α, β ∈ I`. -/
theorem ProperForcingAxiom.exists_uncountable_crossIntersecting (hpfa : ProperForcingAxiom.{u})
    {a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → Set ℕ}
    (hdisj : ∀ α, Disjoint (a α) (b α))
    (hnonsep : ¬ Set.IsModFiniteSigmaSeparated a b) :
    ∃ I : Set (Ordinal.omega 1 : Ordinal.{u}).ToType,
      ¬ I.Countable ∧
      ∀ ⦃α β : (Ordinal.omega 1 : Ordinal.{u}).ToType⦄, α ∈ I → β ∈ I → α ≠ β →
        ((a α ∩ b β) ∪ (a β ∩ b α)).Nonempty := by
  obtain ⟨R, iPre, iTop, J, hprop, hcof, hcross⟩ :=
    exists_proper_poset_crossIntersecting hdisj hnonsep
  let _ := iPre; let _ := iTop; let _ := hprop
  let 𝒮 : Set (Set (RegularOpenAlgebra R)) :=
    Set.range fun γ : (Ordinal.omega 1 : Ordinal.{u}).ToType ↦ J '' Set.Ici γ
  have h𝒮card : #𝒮 ≤ Cardinal.aleph 1 :=
    (Cardinal.mk_range_le).trans_eq Ordinal.mk_omegaOneToType
  have hpfaAt : ProperForcingAxiomAt (Cardinal.aleph 1) := properForcingAxiom_def ▸ hpfa
  obtain ⟨U, hU⟩ := hpfaAt.exists_isSupCompleteUltrafilter_regularOpenAlgebra R 𝒮 h𝒮card
  let I : Set (Ordinal.omega 1 : Ordinal.{u}).ToType := {α | J α ∈ U}
  refine ⟨I, fun hIcnt ↦ ?_, fun {α β} hα hβ hne ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := Ordinal.exists_gt_of_countable_omegaOneToType hIcnt
    have hsup : sSup (J '' Set.Ici γ) ∈ U := by
      rw [sSup_image]
      change (⨆ α ≥ γ, J α) ∈ U
      rw [hcof γ]
      exact Order.PFilter.top_mem
    obtain ⟨_, ⟨α, hαγ, rfl⟩, hJαU⟩ := hU.preservesSup_of_mem ⟨γ, rfl⟩ hsup
    exact not_le_of_gt (hγ α hJαU) hαγ
  · exact hcross hne fun h0 ↦ hU.bot_notMem (h0 ▸ U.inf_mem hα hβ)

end TodorcevicTheoremAndCorollaries

end Forcing
