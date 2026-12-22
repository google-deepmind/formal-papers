module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Capacities, Convex Capacities, and Belief Functions

This module formalizes real-valued normalized monotone capacities
(`PaperLib.ProbabilityTheory.FiniteCapacity`) on finite sample spaces, convex ($2$-monotone /
supermodular) capacities (`PaperLib.ProbabilityTheory.IsConvexCapacity`), and Dempster–Shafer
belief functions (totally monotone capacities, `PaperLib.ProbabilityTheory.IsBeliefFunction`),
together with canonical constructions and strict separation witnesses on $\mathrm{Fin}\,3$,
proved under standard Lean axioms:

1. **Finite capacities**: `PaperLib.ProbabilityTheory.FiniteCapacity` equipped with `DFunLike`,
   extensionality, empty-set vanishing, full-space normalization, monotonicity, unit-interval
   bounds, and carrier nonemptiness.
2. **Convex capacities and belief functions**: `PaperLib.ProbabilityTheory.IsConvexCapacity` and
   its equivalence `PaperLib.ProbabilityTheory.isConvexCapacity_iff_isSubmodular_neg` with
   submodularity of the negated set function (`TauCeti.IsSubmodular`);
   `PaperLib.ProbabilityTheory.IsBeliefFunction` via total monotonicity of all finite orders and
   the implication `PaperLib.ProbabilityTheory.IsBeliefFunction.isConvexCapacity` ($n = 2$
   specialization).
3. **Canonical constructions**: probability-distribution capacities
   (`PaperLib.ProbabilityTheory.FiniteCapacity.ofProbDist`), binary and finite convex mixtures
   (`PaperLib.ProbabilityTheory.FiniteCapacity.mix`,
   `PaperLib.ProbabilityTheory.FiniteCapacity.finsetMix`), unanimity games
   (`PaperLib.ProbabilityTheory.FiniteCapacity.unanimity`), subset extensions
   (`PaperLib.ProbabilityTheory.FiniteCapacity.extend`), pushforward maps
   (`PaperLib.ProbabilityTheory.FiniteCapacity.map`), and equivalence pullbacks
   (`PaperLib.ProbabilityTheory.FiniteCapacity.comap`), along with their convexity and belief
   preservation theorems.
4. **Separation witnesses on $\mathrm{Fin}\,3$**: explicit normalized capacities on
   $\mathrm{Fin}\,3$ witnessing that monotonicity does not imply convexity
   (`PaperLib.ProbabilityTheory.exists_not_isConvexCapacity_fin_three`) and that convexity does
   not imply total monotonicity
   (`PaperLib.ProbabilityTheory.exists_isConvexCapacity_not_isBeliefFunction_fin_three`).

## Main definitions

- `PaperLib.ProbabilityTheory.FiniteCapacity`: normalized monotone real-valued set function on
  `Finset X`.
- `PaperLib.ProbabilityTheory.IsConvexCapacity`: convex ($2$-monotone / supermodular) capacity
  predicate.
- `PaperLib.ProbabilityTheory.IsBeliefFunction`: totally monotone capacity (Dempster–Shafer belief
  function) predicate.
- `PaperLib.ProbabilityTheory.FiniteCapacity.ofProbDist`,
  `PaperLib.ProbabilityTheory.FiniteCapacity.mix`,
  `PaperLib.ProbabilityTheory.FiniteCapacity.finsetMix`,
  `PaperLib.ProbabilityTheory.FiniteCapacity.unanimity`,
  `PaperLib.ProbabilityTheory.FiniteCapacity.extend`,
  `PaperLib.ProbabilityTheory.FiniteCapacity.map`,
  `PaperLib.ProbabilityTheory.FiniteCapacity.comap`: canonical capacity constructions.

## Main results

- `PaperLib.ProbabilityTheory.FiniteCapacity.nonneg`,
  `PaperLib.ProbabilityTheory.FiniteCapacity.le_one`,
  `PaperLib.ProbabilityTheory.FiniteCapacity.mem_Icc`,
  `PaperLib.ProbabilityTheory.FiniteCapacity.nonempty`: unit-interval bounds and carrier
  nonemptiness for finite capacities.
- `PaperLib.ProbabilityTheory.isConvexCapacity_iff_isSubmodular_neg`: equivalence between convex
  capacities and submodularity of the negated set function (`TauCeti.IsSubmodular`).
- `PaperLib.ProbabilityTheory.IsBeliefFunction.isConvexCapacity`: every belief function is a
  convex capacity.
- `PaperLib.ProbabilityTheory.isConvexCapacity_ofProbDist`,
  `PaperLib.ProbabilityTheory.isBeliefFunction_ofProbDist`,
  `PaperLib.ProbabilityTheory.isConvexCapacity_mix`,
  `PaperLib.ProbabilityTheory.isBeliefFunction_mix`,
  `PaperLib.ProbabilityTheory.isConvexCapacity_finsetMix`,
  `PaperLib.ProbabilityTheory.isBeliefFunction_finsetMix`,
  `PaperLib.ProbabilityTheory.isBeliefFunction_unanimity`,
  `PaperLib.ProbabilityTheory.isConvexCapacity_unanimity`,
  `PaperLib.ProbabilityTheory.isConvexCapacity_extend`,
  `PaperLib.ProbabilityTheory.isConvexCapacity_of_extend`,
  `PaperLib.ProbabilityTheory.isConvexCapacity_map`,
  `PaperLib.ProbabilityTheory.isConvexCapacity_comap`: convexity and belief-function preservation
  laws for canonical capacity constructions.
- `PaperLib.ProbabilityTheory.exists_not_isConvexCapacity_fin_three`,
  `PaperLib.ProbabilityTheory.exists_isConvexCapacity_not_isBeliefFunction_fin_three`: strict
  separation witnesses on $\mathrm{Fin}\,3$ between general capacities, convex capacities, and
  belief functions.

## References

- Dieter Denneberg (1994), *Non-Additive Measure and Integral*, Springer,
  doi:10.1007/978-94-017-2434-0.
- Lloyd S. Shapley (1971), "Cores of convex games", *International Journal of Game Theory*,
  doi:10.1007/bf01753431.
- Peter Walley (1991), *Statistical Reasoning with Imprecise Probabilities*, Springer,
  doi:10.1007/978-1-4899-3472-7.
* Larry G Epstein, Kaushil Patel, *Identifying Heterogeneous Decision Rules From Choices When
  Menus Are Unobserved*, arXiv:2405.09500 (2024) (source licensed under CC BY 4.0).
-/

public section

open ProbabilityTheory
open scoped BigOperators

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finite capacities -/

/-- A normalized monotone capacity on a finite type $X$, assigning $0$ to $\emptyset$, $1$ to
`Finset.univ`, and respecting subset inclusion. -/
@[ext]
structure FiniteCapacity (X : Type*) [Fintype X] where
  /-- Underlying set function `Finset X → ℝ`. -/
  toFun : Finset X → ℝ
  /-- The empty set has capacity $0$. -/
  map_empty' : toFun ∅ = 0
  /-- The full space has capacity $1$. -/
  map_univ' : toFun Finset.univ = 1
  /-- Monotonicity with respect to subset inclusion. -/
  mono' : Monotone toFun

namespace FiniteCapacity

section Basic

variable {X : Type*} [Fintype X]

/-- `DFunLike` coercion viewing a `FiniteCapacity X` as a function `Finset X → ℝ`. -/
instance instDFunLike : DFunLike (FiniteCapacity X) (Finset X) (fun _ ↦ ℝ) where
  coe := FiniteCapacity.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Function coercion of an explicitly constructed `FiniteCapacity`. -/
@[simp]
theorem coe_mk (f : Finset X → ℝ) (h0 : f ∅ = 0) (h1 : f Finset.univ = 1) (hm : Monotone f) :
    ⇑(mk f h0 h1 hm) = f :=
  rfl

/-- Unfolding the raw `toFun` field to the `DFunLike` coercion. -/
@[simp]
theorem toFun_eq_coe (ν : FiniteCapacity X) : ν.toFun = ν :=
  rfl

/-- Every finite capacity vanishes on $\emptyset$. -/
@[simp, grind =]
theorem map_empty (ν : FiniteCapacity X) : ν ∅ = 0 :=
  ν.map_empty'

/-- Every finite capacity assigns $1$ to `Finset.univ`. -/
@[simp, grind =]
theorem map_univ (ν : FiniteCapacity X) : ν Finset.univ = 1 :=
  ν.map_univ'

/-- Every finite capacity is monotone with respect to subset inclusion. -/
theorem mono (ν : FiniteCapacity X) {A B : Finset X} (h : A ⊆ B) : ν A ≤ ν B :=
  ν.mono' h

/-- Every finite capacity takes nonnegative values on all subsets. -/
@[simp, grind .]
theorem nonneg (ν : FiniteCapacity X) (A : Finset X) : 0 ≤ ν A := by
  rw [← ν.map_empty]
  exact ν.mono (Finset.empty_subset A)

/-- Every finite capacity is bounded above by $1$ on all subsets. -/
theorem le_one (ν : FiniteCapacity X) (A : Finset X) : ν A ≤ 1 := by
  rw [← ν.map_univ]
  exact ν.mono (Finset.subset_univ A)

/-- Every value of a finite capacity lies in the closed unit interval $[0, 1]$. -/
theorem mem_Icc (ν : FiniteCapacity X) (A : Finset X) : ν A ∈ Set.Icc 0 1 :=
  ⟨ν.nonneg A, ν.le_one A⟩

/-- Any finite type admitting a `FiniteCapacity` is nonempty. -/
theorem nonempty (ν : FiniteCapacity X) : Nonempty X := by
  by_contra! h
  have h10 : (1 : ℝ) = 0 := by
    rw [← ν.map_univ, Finset.univ_eq_empty, ν.map_empty]
  exact one_ne_zero h10

end Basic

end FiniteCapacity

/-! ### 2. Convex capacities and belief functions -/

section ConvexAndBelief

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A finite capacity $\nu$ is convex ($2$-monotone or supermodular) if for all subsets
$A, B \subseteq X$, $\nu(A) + \nu(B) \le \nu(A \cup B) + \nu(A \cap B)$. -/
class IsConvexCapacity (ν : FiniteCapacity X) : Prop where
  /-- Supermodularity inequality $\nu(A) + \nu(B) \le \nu(A \cup B) + \nu(A \cap B)$. -/
  supermodular : ∀ A B : Finset X, ν A + ν B ≤ ν (A ∪ B) + ν (A ∩ B)

/-- Characterization of `PaperLib.ProbabilityTheory.IsConvexCapacity` by pairwise
supermodularity. -/
@[grind =]
theorem isConvexCapacity_iff {ν : FiniteCapacity X} :
    IsConvexCapacity ν ↔ ∀ A B : Finset X, ν A + ν B ≤ ν (A ∪ B) + ν (A ∩ B) :=
  ⟨fun h ↦ h.supermodular, fun h ↦ ⟨h⟩⟩

/-- A finite capacity $\nu$ is convex if and only if its negation $S \mapsto -\nu(S)$ is
submodular on the lattice of finite subsets of $X$. -/
theorem isConvexCapacity_iff_isSubmodular_neg {ν : FiniteCapacity X} :
    IsConvexCapacity ν ↔ TauCeti.IsSubmodular (fun S : Finset X ↦ -ν S) := by
  rw [isConvexCapacity_iff, TauCeti.isSubmodular_def]
  refine forall₂_congr fun A B ↦ ?_
  change ν A + ν B ≤ ν (A ∪ B) + ν (A ∩ B) ↔ -ν (A ∪ B) + -ν (A ∩ B) ≤ -ν A + -ν B
  constructor <;> intro h <;> linarith

/-- A finite capacity $\nu$ is a belief function (or totally monotone capacity) if for every
$n \in \mathbb{N}$ and every family $K : \mathrm{Fin}\,n \to \mathrm{Finset}\,X$, the alternating
inclusion-exclusion sum over nonempty index subsets $J \subseteq \mathrm{Fin}\,n$ satisfies
$\sum_{\emptyset \ne J} (-1)^{|J|+1} \nu(\bigcap_{j \in J} K_j) \le \nu(\bigcup_j K_j)$. -/
def IsBeliefFunction (ν : FiniteCapacity X) : Prop :=
  ∀ (n : ℕ) (K : Fin n → Finset X),
    ∑ J ∈ Finset.univ.powerset.filter Finset.Nonempty,
      (-1 : ℝ) ^ (J.card + 1) * ν (J.fold (· ∩ ·) Finset.univ K) ≤
    ν (Finset.univ.biUnion K)

/-- Unfolding characterization of `PaperLib.ProbabilityTheory.IsBeliefFunction`. -/
theorem isBeliefFunction_def (ν : FiniteCapacity X) :
    IsBeliefFunction ν ↔
      ∀ (n : ℕ) (K : Fin n → Finset X),
        ∑ J ∈ Finset.univ.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (J.card + 1) * ν (J.fold (· ∩ ·) Finset.univ K) ≤
        ν (Finset.univ.biUnion K) :=
  Iff.rfl

/-- Every belief function is a convex capacity, obtained by specializing total monotonicity to
pairs of subsets ($n = 2$). -/
theorem IsBeliefFunction.isConvexCapacity {ν : FiniteCapacity X} (hν : IsBeliefFunction ν) :
    IsConvexCapacity ν := by
  rw [isConvexCapacity_iff]
  intro A B
  let K : Fin 2 → Finset X := fun i ↦ if i = 0 then A else B
  have hspec := hν 2 K
  have hpow : (Finset.univ : Finset (Fin 2)).powerset.filter Finset.Nonempty =
      ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by
    decide
  have hnot0 : ({0} : Finset (Fin 2)) ∉ ({{1}, {0, 1}} : Finset (Finset (Fin 2))) := by
    decide
  have hnot1 : ({1} : Finset (Fin 2)) ∉ ({{0, 1}} : Finset (Finset (Fin 2))) := by
    decide
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hbi : (Finset.univ : Finset (Fin 2)).biUnion K = A ∪ B := by
    ext x
    simp [K, Fin.exists_fin_two]
  rw [hpow, Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_singleton, hbi] at hspec
  simp only [Finset.card_singleton, Finset.card_insert_of_notMem h01, Finset.fold_singleton,
    Finset.fold_insert h01, Finset.inter_univ, K, ↓reduceIte, one_ne_zero] at hspec
  have hp2 : (-1 : ℝ) ^ (1 + 1) = 1 := by norm_num
  have hp3 : (-1 : ℝ) ^ (2 + 1) = -1 := by norm_num
  rw [hp2, hp3] at hspec
  linarith

end ConvexAndBelief

/-! ### 3. Canonical constructions and preservation laws -/

namespace FiniteCapacity

section ProbDistAndMix

variable {X : Type*} [Fintype X]

/-- The additive finite capacity induced by a finite probability distribution `p : X → ℝ`,
assigning `∑ x ∈ K, p x` to each subset `K : Finset X`. -/
def ofProbDist {p : X → ℝ} (hp : IsProbDist p) : FiniteCapacity X where
  toFun K := ∑ x ∈ K, p x
  map_empty' := Finset.sum_empty
  map_univ' := hp.sum_eq_one
  mono' _ _ hAB := Finset.sum_le_sum_of_subset_of_nonneg hAB fun x _ _ ↦ hp.nonneg x

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.FiniteCapacity.ofProbDist`. -/
theorem ofProbDist_def {p : X → ℝ} (hp : IsProbDist p) :
    ⇑(ofProbDist hp) = fun K ↦ ∑ x ∈ K, p x := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.FiniteCapacity.ofProbDist`. -/
@[simp, grind =]
theorem ofProbDist_apply {p : X → ℝ} (hp : IsProbDist p) (K : Finset X) :
    ofProbDist hp K = ∑ x ∈ K, p x := by
  rfl

/-- Binary convex combination `α * ν₁ K + (1 - α) * ν₂ K` of two finite capacities `ν₁, ν₂`
for `0 ≤ α ≤ 1`. -/
def mix (ν₁ ν₂ : FiniteCapacity X) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : FiniteCapacity X where
  toFun K := α * ν₁ K + (1 - α) * ν₂ K
  map_empty' := by simp
  map_univ' := by simp
  mono' _ _ hAB := add_le_add
    (mul_le_mul_of_nonneg_left (ν₁.mono hAB) h0)
    (mul_le_mul_of_nonneg_left (ν₂.mono hAB) (sub_nonneg.mpr h1))

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.FiniteCapacity.mix`. -/
theorem mix_def (ν₁ ν₂ : FiniteCapacity X) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ⇑(ν₁.mix ν₂ h0 h1) = fun K ↦ α * ν₁ K + (1 - α) * ν₂ K := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.FiniteCapacity.mix`. -/
@[simp, grind =]
theorem mix_apply (ν₁ ν₂ : FiniteCapacity X) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (K : Finset X) :
    ν₁.mix ν₂ h0 h1 K = α * ν₁ K + (1 - α) * ν₂ K := by
  rfl

end ProbDistAndMix

/-- Finite convex combination `∑ i, q i * ν i K` of a family of finite capacities `ν` weighted by
a probability distribution `q` on `I`. -/
def finsetMix {I X : Type*} [Fintype I] [Fintype X]
    {q : I → ℝ} (hq : IsProbDist q) (ν : I → FiniteCapacity X) : FiniteCapacity X where
  toFun K := ∑ i, q i * ν i K
  map_empty' := by simp
  map_univ' := by simp [hq.sum_eq_one]
  mono' _ _ hAB :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((ν i).mono hAB) (hq.nonneg i)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.FiniteCapacity.finsetMix`. -/
theorem finsetMix_def {I X : Type*} [Fintype I] [Fintype X]
    {q : I → ℝ} (hq : IsProbDist q) (ν : I → FiniteCapacity X) :
    ⇑(finsetMix hq ν) = fun K ↦ ∑ i, q i * ν i K := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.FiniteCapacity.finsetMix`. -/
@[simp, grind =]
theorem finsetMix_apply {I X : Type*} [Fintype I] [Fintype X]
    {q : I → ℝ} (hq : IsProbDist q) (ν : I → FiniteCapacity X) (K : Finset X) :
    finsetMix hq ν K = ∑ i, q i * ν i K := by
  rfl

section UnanimityAndExtend

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The unanimity game (categorical belief function focused on a nonempty subset `C : Finset X`),
assigning `1` to `K` when `C ⊆ K` and `0` otherwise. -/
def unanimity {C : Finset X} (hC : C.Nonempty) : FiniteCapacity X where
  toFun K := if C ⊆ K then 1 else 0
  map_empty' := by simp [hC.ne_empty]
  map_univ' := by simp
  mono' _ _ hAB := by
    dsimp only
    split_ifs with hA hB hB
    · exact le_rfl
    · exact absurd (hA.trans hAB) hB
    · exact zero_le_one
    · exact le_rfl

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.FiniteCapacity.unanimity`. -/
theorem unanimity_def {C : Finset X} (hC : C.Nonempty) :
    ⇑(unanimity hC) = fun K ↦ if C ⊆ K then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.FiniteCapacity.unanimity`. -/
@[simp, grind =]
theorem unanimity_apply {C : Finset X} (hC : C.Nonempty) (K : Finset X) :
    unanimity hC K = if C ⊆ K then 1 else 0 := by
  rfl

/-- Extension of a finite capacity `ν` on a nonempty subset `C : Finset X` to all of `X` via
`K ↦ ν ((K ∩ C).subtype (fun x ↦ x ∈ C))`. -/
def extend {C : Finset X} (hC : C.Nonempty) (ν : FiniteCapacity C) : FiniteCapacity X where
  toFun K := ν ((K ∩ C).subtype (fun x ↦ x ∈ C))
  map_empty' := by
    have hemp : (∅ ∩ C).subtype (fun x ↦ x ∈ C) = ∅ := by
      ext ⟨x, _⟩
      simp
    rw [hemp, ν.map_empty]
  map_univ' := by
    obtain ⟨c, hc⟩ := hC
    have hy : (⟨c, hc⟩ : C) ∈ (Finset.univ ∩ C).subtype (fun x ↦ x ∈ C) := by simp
    have huniv : (Finset.univ ∩ C).subtype (fun x ↦ x ∈ C) = Finset.univ := by
      rw [← Finset.insert_erase hy, ← Finset.insert_erase (Finset.mem_univ (⟨c, hc⟩ : C))]
      congr 1
      ext ⟨x, _⟩
      simp
    rw [huniv, ν.map_univ]
  mono' _ _ hAB := by
    refine ν.mono fun ⟨x, hx⟩ hmem ↦ ?_
    rw [Finset.mem_subtype, Finset.mem_inter] at hmem ⊢
    exact ⟨hAB hmem.1, hmem.2⟩

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.FiniteCapacity.extend`. -/
theorem extend_def {C : Finset X} (hC : C.Nonempty) (ν : FiniteCapacity C) :
    ⇑(ν.extend hC) = fun K ↦ ν ((K ∩ C).subtype (fun x ↦ x ∈ C)) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.FiniteCapacity.extend`. -/
@[simp, grind =]
theorem extend_apply {C : Finset X} (hC : C.Nonempty) (ν : FiniteCapacity C) (K : Finset X) :
    ν.extend hC K = ν ((K ∩ C).subtype (fun x ↦ x ∈ C)) := by
  rfl

/-- Evaluating `ν.extend hC` on the support subset `C` itself returns $1$. -/
theorem extend_univ_subset {C : Finset X} (hC : C.Nonempty) (ν : FiniteCapacity C) :
    (ν.extend hC) C = 1 := by
  rw [extend_apply]
  have hsub : (C ∩ C).subtype (fun x ↦ x ∈ C) = Finset.univ := by
    ext ⟨x, _⟩
    simp
  rw [hsub, ν.map_univ]

end UnanimityAndExtend

/-- Pushforward of a finite capacity `ψ : FiniteCapacity A` along a map `d : A → X`, assigning
`ψ (Finset.univ.filter (fun a ↦ d a ∈ K))` to `K : Finset X`. -/
noncomputable def map {A X : Type*} [Fintype A] [Fintype X]
    (d : A → X) (ψ : FiniteCapacity A) : FiniteCapacity X where
  toFun K := by classical exact ψ (Finset.univ.filter (fun a ↦ d a ∈ K))
  map_empty' := by classical simp
  map_univ' := by classical simp
  mono' _ _ hAB := by
    classical
    exact ψ.mono fun a ha ↦ by
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, hAB ha.2⟩

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.FiniteCapacity.map`. -/
theorem map_def {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    (d : A → X) (ψ : FiniteCapacity A) :
    ⇑(ψ.map d) = fun K ↦ ψ (Finset.univ.filter (fun a ↦ d a ∈ K)) := by
  ext K
  classical
  exact congrArg ψ (by ext a; simp)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.FiniteCapacity.map`. -/
@[simp, grind =]
theorem map_apply {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    (d : A → X) (ψ : FiniteCapacity A) (K : Finset X) :
    ψ.map d K = ψ (Finset.univ.filter (fun a ↦ d a ∈ K)) := by
  classical
  exact congrArg ψ (by ext a; simp)

/-- Pullback of a finite capacity `ν : FiniteCapacity Y` along an equivalence `e : X ≃ Y`,
assigning `ν (K.map e.toEmbedding)` to `K : Finset X`. -/
def comap {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (ν : FiniteCapacity Y) : FiniteCapacity X where
  toFun K := ν (K.map e.toEmbedding)
  map_empty' := by simp
  map_univ' := by
    have huniv : Finset.univ.map e.toEmbedding = (Finset.univ : Finset Y) := by
      ext y
      simp
    rw [huniv, ν.map_univ]
  mono' _ _ hAB := ν.mono (Finset.map_subset_map.mpr hAB)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.FiniteCapacity.comap`. -/
theorem comap_def {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (ν : FiniteCapacity Y) :
    ⇑(ν.comap e) = fun K ↦ ν (K.map e.toEmbedding) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.FiniteCapacity.comap`. -/
@[simp, grind =]
theorem comap_apply {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (ν : FiniteCapacity Y) (K : Finset X) :
    ν.comap e K = ν (K.map e.toEmbedding) := by
  rfl

end FiniteCapacity

section ConstructionProperties

/-- Every capacity induced by a finite probability distribution is convex. -/
theorem isConvexCapacity_ofProbDist {X : Type*} [Fintype X] [DecidableEq X]
    {p : X → ℝ} (hp : IsProbDist p) :
    IsConvexCapacity (FiniteCapacity.ofProbDist hp) := by
  rw [isConvexCapacity_iff]
  intro A B
  simp only [FiniteCapacity.ofProbDist_apply]
  exact le_of_eq Finset.sum_union_inter.symm

/-- Every capacity induced by a finite probability distribution is a belief function. -/
theorem isBeliefFunction_ofProbDist {X : Type*} [Fintype X] [DecidableEq X]
    {p : X → ℝ} (hp : IsProbDist p) :
    IsBeliefFunction (FiniteCapacity.ofProbDist hp) := by
  intro n K
  simp only [FiniteCapacity.ofProbDist_apply]
  rw [Finset.inclusion_exclusion_sum_biUnion (Finset.univ : Finset (Fin n)) K p,
    ← Finset.sum_attach (Finset.univ.powerset.filter Finset.Nonempty)]
  refine le_of_eq (Finset.sum_congr rfl fun J _ ↦ ?_)
  have hne : J.val.Nonempty := (Finset.mem_filter.mp J.property).2
  have hfold : J.val.inf' hne K = J.val.fold (· ∩ ·) Finset.univ K := Finset.inf'_eq_inf hne K
  rw [← hfold, zsmul_eq_mul]
  push_cast
  rfl

/-- A binary convex combination of convex capacities is convex. -/
theorem isConvexCapacity_mix {X : Type*} [Fintype X] [DecidableEq X]
    {ν₁ ν₂ : FiniteCapacity X} (h₁ : IsConvexCapacity ν₁) (h₂ : IsConvexCapacity ν₂)
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    IsConvexCapacity (ν₁.mix ν₂ h0 h1) := by
  rw [isConvexCapacity_iff]
  intro A B
  simp only [FiniteCapacity.mix_apply]
  have s₁ := h₁.supermodular A B
  have s₂ := h₂.supermodular A B
  nlinarith [sub_nonneg.mpr h1]

/-- A binary convex combination of belief functions is a belief function. -/
theorem isBeliefFunction_mix {X : Type*} [Fintype X] [DecidableEq X]
    {ν₁ ν₂ : FiniteCapacity X} (h₁ : IsBeliefFunction ν₁) (h₂ : IsBeliefFunction ν₂)
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    IsBeliefFunction (ν₁.mix ν₂ h0 h1) := by
  intro n K
  calc
    ∑ J ∈ Finset.univ.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (J.card + 1) * ν₁.mix ν₂ h0 h1 (J.fold (· ∩ ·) Finset.univ K)
      = α * (∑ J ∈ Finset.univ.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (J.card + 1) * ν₁ (J.fold (· ∩ ·) Finset.univ K)) +
        (1 - α) * (∑ J ∈ Finset.univ.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (J.card + 1) * ν₂ (J.fold (· ∩ ·) Finset.univ K)) := by
          simp only [FiniteCapacity.mix_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun J _ ↦ by ring)
            (Finset.sum_congr rfl fun J _ ↦ by ring)
    _ ≤ α * ν₁ (Finset.univ.biUnion K) + (1 - α) * ν₂ (Finset.univ.biUnion K) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (h₁ n K) h0)
            (mul_le_mul_of_nonneg_left (h₂ n K) (sub_nonneg.mpr h1))
    _ = ν₁.mix ν₂ h0 h1 (Finset.univ.biUnion K) := (FiniteCapacity.mix_apply ν₁ ν₂ h0 h1 _).symm

/-- A finite convex combination of convex capacities is convex. -/
theorem isConvexCapacity_finsetMix {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    {q : I → ℝ} (hq : IsProbDist q) {ν : I → FiniteCapacity X}
    (hν : ∀ i, IsConvexCapacity (ν i)) :
    IsConvexCapacity (FiniteCapacity.finsetMix hq ν) := by
  rw [isConvexCapacity_iff]
  intro A B
  simp only [FiniteCapacity.finsetMix_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := (hν i).supermodular A B
  have hqi := hq.nonneg i
  nlinarith

/-- A finite convex combination of belief functions is a belief function. -/
theorem isBeliefFunction_finsetMix {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    {q : I → ℝ} (hq : IsProbDist q) {ν : I → FiniteCapacity X}
    (hν : ∀ i, IsBeliefFunction (ν i)) :
    IsBeliefFunction (FiniteCapacity.finsetMix hq ν) := by
  intro n K
  simp only [FiniteCapacity.finsetMix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpull :
      (∑ J ∈ Finset.univ.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (J.card + 1) * (q i * ν i (J.fold (· ∩ ·) Finset.univ K))) =
        q i * ∑ J ∈ Finset.univ.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (J.card + 1) * ν i (J.fold (· ∩ ·) Finset.univ K) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ by ring
  rw [hpull]
  exact mul_le_mul_of_nonneg_left (hν i n K) (hq.nonneg i)

/-- Every unanimity game is a belief function. -/
theorem isBeliefFunction_unanimity {X : Type*} [Fintype X] [DecidableEq X]
    {C : Finset X} (hC : C.Nonempty) :
    IsBeliefFunction (FiniteCapacity.unanimity hC) := by
  intro n K
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ C ⊆ K i)
  have hterm :
      (∑ J ∈ Finset.univ.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (J.card + 1) * FiniteCapacity.unanimity hC (J.fold (· ∩ ·) Finset.univ K)) =
        ∑ J ∈ S.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (J.card + 1) := by
    have hsub :
        S.powerset.filter Finset.Nonempty =
          (Finset.univ.powerset.filter Finset.Nonempty).filter (fun J ↦ J ⊆ S) := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, S]
      tauto
    rw [hsub]
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [FiniteCapacity.unanimity_apply]
    have hiff : C ⊆ J.fold (· ∩ ·) Finset.univ K ↔ J ⊆ S := by
      have hfold : J.fold (· ∩ ·) Finset.univ K = J.inf K := rfl
      rw [hfold, Finset.le_inf_iff]
      simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and, S]
    split_ifs with h1 h2 h2
    · exact (mul_one _).symm
    · exact absurd (hiff.mpr h1) h2
    · exact absurd (hiff.mp h2) h1
    · exact (mul_zero _).symm
  rw [hterm]
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS]
    simp only [Finset.powerset_empty, Finset.filter_singleton, Finset.not_nonempty_empty,
      ↓reduceIte, Finset.sum_empty]
    exact FiniteCapacity.nonneg _ _
  · have hunion : C ⊆ Finset.univ.biUnion K := by
      obtain ⟨i₀, hi₀⟩ := hS
      have hCK : C ⊆ K i₀ := (Finset.mem_filter.mp hi₀).2
      exact hCK.trans (Finset.subset_biUnion_of_mem K (Finset.mem_univ i₀))
    rw [FiniteCapacity.unanimity_apply, ite_eq_left_iff.mpr fun h ↦ absurd hunion h]
    have hie := Finset.inclusion_exclusion_sum_biUnion S
      (fun _ ↦ (Finset.univ : Finset Unit)) (fun _ ↦ (1 : ℝ))
    have hbi : S.biUnion (fun _ ↦ (Finset.univ : Finset Unit)) = Finset.univ := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, and_true]
      exact iff_true_intro hS
    rw [hbi, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul] at hie
    have hsum1 :
        (∑ J ∈ S.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (J.card + 1)) = 1 := by
      calc
        (∑ J ∈ S.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (J.card + 1))
          = ∑ J : S.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (J.val.card + 1) :=
              (Finset.sum_attach (S.powerset.filter Finset.Nonempty)
                (fun J ↦ (-1 : ℝ) ^ (J.card + 1))).symm
        _ = ∑ J : S.powerset.filter Finset.Nonempty,
              (-1 : ℤ) ^ (J.val.card + 1) •
                ∑ _ ∈ J.val.inf' (Finset.mem_filter.mp J.property).2
                  (fun _ ↦ (Finset.univ : Finset Unit)), (1 : ℝ) := by
              refine Finset.sum_congr rfl fun J _ ↦ ?_
              have hinf :
                  J.val.inf' (Finset.mem_filter.mp J.property).2 (fun _ ↦
                      (Finset.univ : Finset Unit)) =
                    Finset.univ := by
                ext u
                simp
              rw [hinf, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul,
                zsmul_eq_mul, mul_one]
              push_cast
              rfl
        _ = 1 := hie.symm
    exact le_of_eq hsum1

/-- Every unanimity game is a convex capacity. -/
theorem isConvexCapacity_unanimity {X : Type*} [Fintype X] [DecidableEq X]
    {C : Finset X} (hC : C.Nonempty) :
    IsConvexCapacity (FiniteCapacity.unanimity hC) :=
  (isBeliefFunction_unanimity hC).isConvexCapacity

/-- Extending a convex capacity from a nonempty subset `C : Finset X` to `X` preserves convexity. -/
theorem isConvexCapacity_extend {X : Type*} [Fintype X] [DecidableEq X]
    {C : Finset X} (hC : C.Nonempty) {ν : FiniteCapacity C} (hν : IsConvexCapacity ν) :
    IsConvexCapacity (ν.extend hC) := by
  rw [isConvexCapacity_iff]
  intro A B
  simp only [FiniteCapacity.extend_apply]
  have hunion :
      ((A ∪ B) ∩ C).subtype (fun x ↦ x ∈ C) =
        (A ∩ C).subtype (fun x ↦ x ∈ C) ∪ (B ∩ C).subtype (fun x ↦ x ∈ C) := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_subtype, Finset.mem_union, Finset.mem_inter]
    tauto
  have hinter :
      ((A ∩ B) ∩ C).subtype (fun x ↦ x ∈ C) =
        (A ∩ C).subtype (fun x ↦ x ∈ C) ∩ (B ∩ C).subtype (fun x ↦ x ∈ C) := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_subtype, Finset.mem_inter]
    tauto
  rw [hunion, hinter]
  exact hν.supermodular ((A ∩ C).subtype (fun x ↦ x ∈ C)) ((B ∩ C).subtype (fun x ↦ x ∈ C))

/-- If the extension of a capacity `ν` from a nonempty subset `C : Finset X` to `X` is convex, then
`ν` itself is convex. -/
theorem isConvexCapacity_of_extend {X : Type*} [Fintype X] [DecidableEq X]
    {C : Finset X} (hC : C.Nonempty) {ν : FiniteCapacity C}
    (h : IsConvexCapacity (ν.extend hC)) :
    IsConvexCapacity ν := by
  rw [isConvexCapacity_iff]
  intro A' B'
  let emb : C ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  let A : Finset X := A'.map emb
  let B : Finset X := B'.map emb
  have hA : (A ∩ C).subtype (fun x ↦ x ∈ C) = A' := by
    ext ⟨x, hx⟩
    simp [A, emb, hx]
  have hB : (B ∩ C).subtype (fun x ↦ x ∈ C) = B' := by
    ext ⟨x, hx⟩
    simp [B, emb, hx]
  have hABu : ((A ∪ B) ∩ C).subtype (fun x ↦ x ∈ C) = A' ∪ B' := by
    ext ⟨x, hx⟩
    simp [A, B, emb, hx]
  have hABi : ((A ∩ B) ∩ C).subtype (fun x ↦ x ∈ C) = A' ∩ B' := by
    ext ⟨x, hx⟩
    simp [A, B, emb, hx]
  have hsup := h.supermodular A B
  simp only [FiniteCapacity.extend_apply, hA, hB, hABu, hABi] at hsup
  exact hsup

/-- Pushing forward a convex capacity along any map `d : A → X` preserves convexity. -/
theorem isConvexCapacity_map {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq A] [DecidableEq X] (d : A → X) {ψ : FiniteCapacity A}
    (hψ : IsConvexCapacity ψ) :
    IsConvexCapacity (ψ.map d) := by
  rw [isConvexCapacity_iff]
  intro K₁ K₂
  simp only [FiniteCapacity.map_apply]
  have hunion :
      Finset.univ.filter (fun a ↦ d a ∈ K₁ ∪ K₂) =
        Finset.univ.filter (fun a ↦ d a ∈ K₁) ∪ Finset.univ.filter (fun a ↦ d a ∈ K₂) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  have hinter :
      Finset.univ.filter (fun a ↦ d a ∈ K₁ ∩ K₂) =
        Finset.univ.filter (fun a ↦ d a ∈ K₁) ∩ Finset.univ.filter (fun a ↦ d a ∈ K₂) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  rw [hunion, hinter]
  exact hψ.supermodular
    (Finset.univ.filter (fun a ↦ d a ∈ K₁))
    (Finset.univ.filter (fun a ↦ d a ∈ K₂))

/-- Pulling back a convex capacity along an equivalence `e : X ≃ Y` preserves convexity. -/
theorem isConvexCapacity_comap {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) {ν : FiniteCapacity Y}
    (hν : IsConvexCapacity ν) :
    IsConvexCapacity (ν.comap e) := by
  rw [isConvexCapacity_iff]
  intro A B
  simp only [FiniteCapacity.comap_apply, Finset.map_union, Finset.map_inter]
  exact hν.supermodular (A.map e.toEmbedding) (B.map e.toEmbedding)

end ConstructionProperties

/-! ### 4. Separation witnesses on `Fin 3` -/

section SeparationWitnesses

private def finThreeCap (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) : FiniteCapacity (Fin 3) where
  toFun K := if K.card ≤ 1 then 0 else if K.card = 2 then m else 1
  map_empty' := by simp
  map_univ' := by simp
  mono' A B hAB := by
    dsimp only
    have hcard : A.card ≤ B.card := Finset.card_le_card hAB
    split_ifs <;> first | exact le_rfl | linarith | omega

private lemma finThreeCap_apply (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (K : Finset (Fin 3)) :
    finThreeCap m hm0 hm1 K = if K.card ≤ 1 then 0 else if K.card = 2 then m else 1 :=
  rfl

/-- Non-convex capacity witness on $\mathrm{Fin}\,3$: the normalized capacity assigning $0$ to
subsets of cardinality $\le 1$, $3/4$ to pairs, and $1$ to $\mathrm{Fin}\,3$ fails
supermodularity. -/
theorem exists_not_isConvexCapacity_fin_three :
    ∃ ν : FiniteCapacity (Fin 3), ¬ IsConvexCapacity ν := by
  refine ⟨finThreeCap (3 / 4) (by norm_num) (by norm_num), fun h ↦ ?_⟩
  have hsup := h.supermodular ({0, 1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3))
  have hu : ({0, 1} : Finset (Fin 3)) ∪ {0, 2} = {0, 1, 2} := by decide
  have hi : ({0, 1} : Finset (Fin 3)) ∩ {0, 2} = {0} := by decide
  rw [hu, hi] at hsup
  simp only [finThreeCap_apply] at hsup
  have hc1 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hc2 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hc3 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  have hc0 : ({0} : Finset (Fin 3)).card = 1 := by decide
  rw [hc1, hc2, hc3, hc0] at hsup
  norm_num at hsup

/-- Convex non-belief capacity witness on $\mathrm{Fin}\,3$: the normalized capacity assigning $0$
to subsets of cardinality $\le 1$, $1/2$ to pairs, and $1$ to $\mathrm{Fin}\,3$ is convex
($2$-monotone) yet fails $3$-monotonicity. -/
theorem exists_isConvexCapacity_not_isBeliefFunction_fin_three :
    ∃ ν : FiniteCapacity (Fin 3), IsConvexCapacity ν ∧ ¬ IsBeliefFunction ν := by
  let ν : FiniteCapacity (Fin 3) := finThreeCap (1 / 2) (by norm_num) (by norm_num)
  refine ⟨ν, ?_, ?_⟩
  · rw [isConvexCapacity_iff]
    intro A B
    have hcard := Finset.card_union_add_card_inter A B
    have hAuB : (A ∪ B).card ≤ 3 := Finset.card_le_univ (A ∪ B)
    have hAiB1 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    have hAiB2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    have hA : A.card ≤ 3 := Finset.card_le_univ A
    have hB : B.card ≤ 3 := Finset.card_le_univ B
    simp only [ν, finThreeCap_apply]
    split_ifs <;> first | linarith | omega
  · intro hbel
    let K : Fin 3 → Finset (Fin 3) := fun i ↦
      if i = 0 then {0, 1} else if i = 1 then {0, 2} else {1, 2}
    have hspec := hbel 3 K
    have hpow : (Finset.univ : Finset (Fin 3)).powerset.filter Finset.Nonempty =
        ({{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by
      decide
    have hbi : (Finset.univ : Finset (Fin 3)).biUnion K = {0, 1, 2} := by
      decide
    rw [hpow, hbi] at hspec
    have hn0 : ({0} : Finset (Fin 3)) ∉
        ({{1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by decide
    have hn1 : ({1} : Finset (Fin 3)) ∉
        ({{2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by decide
    have hn2 : ({2} : Finset (Fin 3)) ∉
        ({{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by decide
    have hn01 : ({0, 1} : Finset (Fin 3)) ∉
        ({{0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by decide
    have hn02 : ({0, 2} : Finset (Fin 3)) ∉
        ({{1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by decide
    have hn12 : ({1, 2} : Finset (Fin 3)) ∉
        ({{0, 1, 2}} : Finset (Finset (Fin 3))) := by decide
    rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert hn2,
      Finset.sum_insert hn01, Finset.sum_insert hn02, Finset.sum_insert hn12,
      Finset.sum_singleton] at hspec
    have hf0 : ({0} : Finset (Fin 3)).fold (· ∩ ·) Finset.univ K = {0, 1} := by decide
    have hf1 : ({1} : Finset (Fin 3)).fold (· ∩ ·) Finset.univ K = {0, 2} := by decide
    have hf2 : ({2} : Finset (Fin 3)).fold (· ∩ ·) Finset.univ K = {1, 2} := by decide
    have hf01 : ({0, 1} : Finset (Fin 3)).fold (· ∩ ·) Finset.univ K = {0} := by decide
    have hf02 : ({0, 2} : Finset (Fin 3)).fold (· ∩ ·) Finset.univ K = {1} := by decide
    have hf12 : ({1, 2} : Finset (Fin 3)).fold (· ∩ ·) Finset.univ K = {2} := by decide
    have hf012 : ({0, 1, 2} : Finset (Fin 3)).fold (· ∩ ·) Finset.univ K = ∅ := by decide
    rw [hf0, hf1, hf2, hf01, hf02, hf12, hf012] at hspec
    simp only [ν, finThreeCap_apply] at hspec
    have hc0 : ({0} : Finset (Fin 3)).card = 1 := by decide
    have hc1 : ({1} : Finset (Fin 3)).card = 1 := by decide
    have hc2 : ({2} : Finset (Fin 3)).card = 1 := by decide
    have hc01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hc02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
    have hc12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    have hc012 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
    have hcemp : (∅ : Finset (Fin 3)).card = 0 := by decide
    rw [hc0, hc1, hc2, hc01, hc02, hc12, hc012, hcemp] at hspec
    norm_num at hspec

end SeparationWitnesses

end PaperLib.ProbabilityTheory
