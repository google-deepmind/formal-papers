module

public import PaperLib.Topology.Algebra.Group.FreeTopological
public import PaperLib.Topology.Separation.PSpace

import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
import PaperLib.Topology.Compactness.Pseudocompact
import Mathlib.Analysis.Normed.Group.Completion
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Word-Length Filtration, M- and A-Equivalence, and Pseudocompact Permanence

This module develops the reduced $\ell^1$ word-length filtration on Markov's free abelian
topological group `FreeAbelianTopologicalGroup X`, the canonical abelianization of topological
group isomorphisms between Markov free topological groups, the $M$-equivalence and $A$-equivalence
relations on topological spaces, and three structural theorems of Arhangel'skiĭ and Tkachenko:
boundedness of pseudocompact subsets in the word-length filtration (`X →ᵇ ℝ` Banach--Steinhaus),
the topological embedding `A(X) → A(βX)` for pseudocompact Tychonoff spaces (with sharpness on
discrete `ℕ`), and invariance of pseudocompactness under $A$- and $M$-equivalence.

## Main declarations

- `FreeAbelianTopologicalGroup.wordLength`, `FreeAbelianTopologicalGroup.wordLengthBall`,
  `FreeAbelianTopologicalGroup.isCompact_wordLengthBall`: $\ell^1$ word length, filtration balls,
  and compactness of `wordLengthBall X n` for `[CompactSpace X]`.
- `MarkovFreeTopologicalGroup.abelianizeCongr`, `TopologicalSpace.MarkovEquivalent`,
  `TopologicalSpace.AbelianEquivalent`, `TopologicalSpace.MarkovEquivalent.abelianEquivalent`:
  induced isomorphism on `A(X)` and $M$- and $A$-equivalence relations.
- `FreeAbelianTopologicalGroup.exists_subset_wordLengthBall_of_isPseudocompact`,
  `FreeAbelianTopologicalGroup.exists_subset_wordLengthBall_of_isCompact`: word-length boundedness
  of pseudocompact and compact subsets of `A(X)`.
- `FreeAbelianTopologicalGroup.map_injective_of_injective`,
  `FreeAbelianTopologicalGroup.isInducing_map_stoneCechUnit`,
  `FreeAbelianTopologicalGroup.isEmbedding_map_stoneCechUnit`,
  `FreeAbelianTopologicalGroup.not_isEmbedding_map_stoneCechUnit_nat`: topological embedding
  `A(X) → A(βX)` for pseudocompact Tychonoff spaces and failure on discrete `ℕ`.
- `FreeAbelianTopologicalGroup.isPseudocompact_iff_of_equiv`,
  `TopologicalSpace.AbelianEquivalent.isPseudocompact_iff`,
  `TopologicalSpace.MarkovEquivalent.isPseudocompact_iff`: invariance of pseudocompactness under
  $A$-equivalence and $M$-equivalence for completely regular spaces.
- `FreeAbelianTopologicalGroup.not_isPseudocompact_of_nonempty`,
  `FreeAbelianTopologicalGroup.not_exists_subset_wordLengthBall_range_nsmul_unitInterval`,
  `FreeAbelianTopologicalGroup.not_isPseudocompact_range_nsmul_unitInterval`,
  `FreeAbelianTopologicalGroup.not_isPseudocompact_unitInterval`: unbounded word-length and
  non-pseudocompactness witnesses.

## References

* ZhouXiang Huang, *Countable compactness is $A$-invariant*, arXiv:2610.12131 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

universe u v w

open Filter Function Set Topology
open scoped BoundedContinuousFunction NNReal Pointwise unitInterval

section ContinuousSumHelper

private lemma continuous_sum_finset {X A ι : Type*} [TopologicalSpace X] [AddCommMonoid A]
    [TopologicalSpace A] [ContinuousAdd A] (s : Finset ι) (f : ι → X → A)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

end ContinuousSumHelper

/-! ### 1. Word-length filtration and compactness of filtration balls -/

namespace FreeAbelianTopologicalGroup

section WordLength

variable {X : Type u} [TopologicalSpace X]

private lemma eq_sum_support_coeff_smul_of (g : FreeAbelianTopologicalGroup X) :
    g = ∑ x ∈ (toFreeAbelianGroup g).support,
      FreeAddCommGroup.coeff x (toFreeAbelianGroup g) • of x := by
  simpa [map_sum, map_zsmul] using
    congrArg toFreeAbelianGroup.symm
      (FreeAddCommGroup.eq_sum_support_coeff_smul_of (toFreeAbelianGroup g))

private lemma lift_eq_sum_support {A : Type v} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] (f : C(X, A)) (g : FreeAbelianTopologicalGroup X) :
    lift f g = ∑ x ∈ (toFreeAbelianGroup g).support,
      FreeAddCommGroup.coeff x (toFreeAbelianGroup g) • f x := by
  conv_lhs => rw [eq_sum_support_coeff_smul_of g]
  simp only [map_sum, map_zsmul, lift_of]

private lemma wordLength_eq_sum_of_subset {g : FreeAbelianTopologicalGroup X} {S : Finset X}
    (hS : (toFreeAbelianGroup g).support ⊆ S) :
    (∑ x ∈ (toFreeAbelianGroup g).support,
        (FreeAddCommGroup.coeff x (toFreeAbelianGroup g)).natAbs) =
      ∑ x ∈ S, (FreeAddCommGroup.coeff x (toFreeAbelianGroup g)).natAbs :=
  Finset.sum_subset hS fun x _ hx ↦ by
    rw [(FreeAddCommGroup.notMem_support_iff x (toFreeAbelianGroup g)).mp hx, Int.natAbs_zero]

/-- The reduced $\ell^1$ **word length** of `g : FreeAbelianTopologicalGroup X`, defined as the sum
of the absolute values of its nonzero integer coefficients. -/
def wordLength (g : FreeAbelianTopologicalGroup X) : ℕ :=
  ∑ x ∈ (toFreeAbelianGroup g).support, (FreeAddCommGroup.coeff x (toFreeAbelianGroup g)).natAbs

/-- Definitional unfolding of `FreeAbelianTopologicalGroup.wordLength`. -/
lemma wordLength_def (g : FreeAbelianTopologicalGroup X) :
    wordLength g = ∑ x ∈ (toFreeAbelianGroup g).support,
      (FreeAddCommGroup.coeff x (toFreeAbelianGroup g)).natAbs := rfl

/-- The neutral element `0` of `FreeAbelianTopologicalGroup X` has word length `0`. -/
@[simp, grind =]
theorem wordLength_zero : wordLength (0 : FreeAbelianTopologicalGroup X) = 0 := by
  simp [wordLength_def]

/-- An element of `FreeAbelianTopologicalGroup X` has word length `0` if and only if it is `0`. -/
@[simp, grind =]
theorem wordLength_eq_zero_iff {g : FreeAbelianTopologicalGroup X} :
    wordLength g = 0 ↔ g = 0 := by
  rw [wordLength_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ toFreeAbelianGroup.injective ?_, fun h ↦ by simp [h]⟩
  rw [map_zero, ← FreeAddCommGroup.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  exact fun x hx ↦ (FreeAddCommGroup.mem_support_iff x (toFreeAbelianGroup g)).mp hx
    (Int.natAbs_eq_zero.mp (h x hx))

/-- Negation preserves `wordLength`. -/
@[simp, grind =]
theorem wordLength_neg (g : FreeAbelianTopologicalGroup X) : wordLength (-g) = wordLength g := by
  simp [wordLength_def]

/-- Every canonical generator `of x` has word length `1`. -/
@[simp, grind =]
theorem wordLength_of (x : X) : wordLength (of x) = 1 := by simp [wordLength_def]

/-- Triangle inequality for `wordLength` under addition. -/
theorem wordLength_add_le (g h : FreeAbelianTopologicalGroup X) :
    wordLength (g + h) ≤ wordLength g + wordLength h := by
  classical
  let S : Finset X := (toFreeAbelianGroup g).support ∪ (toFreeAbelianGroup h).support
  have hgh : (toFreeAbelianGroup (g + h)).support ⊆ S := by
    rw [map_add]; exact FreeAddCommGroup.support_add _ _
  rw [wordLength_def, wordLength_eq_sum_of_subset hgh, wordLength_def,
    wordLength_eq_sum_of_subset Finset.subset_union_left, wordLength_def,
    wordLength_eq_sum_of_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ ↦ by simp only [map_add]; exact Int.natAbs_add_le _ _

/-- Triangle inequality for `wordLength` under subtraction. -/
theorem wordLength_sub_le (g h : FreeAbelianTopologicalGroup X) :
    wordLength (g - h) ≤ wordLength g + wordLength h := by
  rw [sub_eq_add_neg, ← wordLength_neg h]; exact wordLength_add_le g (-h)

/-- Homogeneity of `wordLength` under integer scalar multiplication. -/
theorem wordLength_zsmul (k : ℤ) (g : FreeAbelianTopologicalGroup X) :
    wordLength (k • g) = k.natAbs * wordLength g := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [wordLength_def, wordLength_def, Finset.mul_sum, map_zsmul,
      FreeAddCommGroup.support_zsmul k hk]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [map_zsmul, smul_eq_mul, Int.natAbs_mul]

/-- Homogeneity of `wordLength` under natural scalar multiplication. -/
theorem wordLength_nsmul (k : ℕ) (g : FreeAbelianTopologicalGroup X) :
    wordLength (k • g) = k * wordLength g := by
  rw [← natCast_zsmul, wordLength_zsmul, Int.natAbs_natCast]

/-- Subadditivity of `wordLength` over finite sums. -/
theorem wordLength_sum_le {ι : Type*} (s : Finset ι) (f : ι → FreeAbelianTopologicalGroup X) :
    wordLength (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wordLength (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (wordLength_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- The support cardinality of `g` is bounded above by `wordLength g`. -/
theorem card_support_le_wordLength (g : FreeAbelianTopologicalGroup X) :
    (toFreeAbelianGroup g).support.card ≤ wordLength g := by
  rw [wordLength_def, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun x hx ↦ Nat.one_le_iff_ne_zero.mpr <|
    Int.natAbs_ne_zero.mpr <| (FreeAddCommGroup.mem_support_iff x (toFreeAbelianGroup g)).mp hx

/-- Every coefficient multiplicity of `g` is bounded in absolute value by `wordLength g`. -/
theorem natAbs_coeff_le_wordLength (x : X) (g : FreeAbelianTopologicalGroup X) :
    (FreeAddCommGroup.coeff x (toFreeAbelianGroup g)).natAbs ≤ wordLength g := by
  classical
  by_cases hx : x ∈ (toFreeAbelianGroup g).support
  · rw [wordLength_def]
    exact Finset.single_le_sum
      (f := fun y ↦ (FreeAddCommGroup.coeff y (toFreeAbelianGroup g)).natAbs)
      (fun _ _ ↦ Nat.zero_le _) hx
  · rw [(FreeAddCommGroup.notMem_support_iff x (toFreeAbelianGroup g)).mp hx, Int.natAbs_zero]
    exact Nat.zero_le _

end WordLength

section FunctorialWordLength

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- `FreeAbelianTopologicalGroup.map f` is contractive with respect to `wordLength`. -/
theorem wordLength_map_le (f : C(X, Y)) (g : FreeAbelianTopologicalGroup X) :
    wordLength (map f g) ≤ wordLength g := by
  have hmap : map f g = ∑ x ∈ (toFreeAbelianGroup g).support,
      FreeAddCommGroup.coeff x (toFreeAbelianGroup g) • of (f x) := by
    conv_lhs => rw [eq_sum_support_coeff_smul_of g]
    simp only [map_sum, map_zsmul, map_of]
  rw [hmap]
  refine (wordLength_sum_le _ _).trans ?_
  simp only [wordLength_zsmul, wordLength_of, mul_one]; rfl

private lemma coeff_map_apply_of_injective {f : C(X, Y)} (hf : Injective f)
    (g : FreeAbelianTopologicalGroup X) (x : X) :
    FreeAddCommGroup.coeff (f x) (toFreeAbelianGroup (map f g)) =
      FreeAddCommGroup.coeff x (toFreeAbelianGroup g) := by
  classical
  have hmap : toFreeAbelianGroup (map f g) = ∑ z ∈ (toFreeAbelianGroup g).support,
      FreeAddCommGroup.coeff z (toFreeAbelianGroup g) • FreeAddCommGroup.of (f z) := by
    conv_lhs => rw [eq_sum_support_coeff_smul_of g]
    simp only [map_sum, map_zsmul, map_of, toFreeAbelianGroup_of]
  rw [hmap, map_sum]
  by_cases hx : x ∈ (toFreeAbelianGroup g).support
  · rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hzx
      rw [map_zsmul, FreeAddCommGroup.coeff_of_of_ne (fun h ↦ hzx (hf h).symm), smul_zero]
    · exact fun hnot ↦ absurd hx hnot
  · rw [(FreeAddCommGroup.notMem_support_iff x (toFreeAbelianGroup g)).mp hx]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hzx : f x ≠ f z := fun h ↦ hx (hf h ▸ hz)
    rw [map_zsmul, FreeAddCommGroup.coeff_of_of_ne hzx, smul_zero]

/-- When `f : C(X, Y)` is injective, `FreeAbelianTopologicalGroup.map f` preserves `wordLength`
exactly. -/
theorem wordLength_map_of_injective {f : C(X, Y)} (hf : Injective f)
    (g : FreeAbelianTopologicalGroup X) :
    wordLength (map f g) = wordLength g := by
  refine le_antisymm (wordLength_map_le f g) ?_
  let emb : X ↪ Y := ⟨f, hf⟩
  have hsub : (toFreeAbelianGroup g).support.map emb ⊆ (toFreeAbelianGroup (map f g)).support := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [FreeAddCommGroup.mem_support_iff]
    change FreeAddCommGroup.coeff (f x) (toFreeAbelianGroup (map f g)) ≠ 0
    rw [coeff_map_apply_of_injective hf g x]
    exact (FreeAddCommGroup.mem_support_iff x (toFreeAbelianGroup g)).mp hx
  let hcoeff : Y → ℕ := fun y ↦ (FreeAddCommGroup.coeff y (toFreeAbelianGroup (map f g))).natAbs
  calc wordLength g
      = ∑ x ∈ (toFreeAbelianGroup g).support, hcoeff (emb x) :=
        Finset.sum_congr rfl fun x _ ↦ by
          change _ = (FreeAddCommGroup.coeff (f x) (toFreeAbelianGroup (map f g))).natAbs
          rw [coeff_map_apply_of_injective hf g x]
    _ = ∑ y ∈ (toFreeAbelianGroup g).support.map emb, hcoeff y :=
        (Finset.sum_map (toFreeAbelianGroup g).support emb hcoeff).symm
    _ ≤ wordLength (map f g) := by rw [wordLength_def]; exact Finset.sum_le_sum_of_subset hsub

/-- Homeomorphism congruence `FreeAbelianTopologicalGroup.congr e` preserves `wordLength`. -/
@[simp, grind =]
theorem wordLength_congr_apply (e : X ≃ₜ Y) (g : FreeAbelianTopologicalGroup X) :
    wordLength (congr e g) = wordLength g := by
  have heq : ContinuousAddMonoidHom.ofClass (congr e) =
      map ⟨e, e.continuous⟩ := hom_ext fun x ↦ by simp
  rw [show congr e g = map ⟨e, e.continuous⟩ g from DFunLike.congr_fun heq g]
  exact wordLength_map_of_injective e.injective g

/-- When `f : C(X, Y)` is injective, `FreeAbelianTopologicalGroup.map f` is injective. -/
theorem map_injective_of_injective {f : C(X, Y)} (hf : Injective f) :
    Injective (map f) := by
  intro g h hgh
  have hlen : wordLength (g - h) = 0 := by
    rw [← wordLength_map_of_injective hf (g - h), map_sub, hgh, sub_self, wordLength_zero]
  exact sub_eq_zero.mp (wordLength_eq_zero_iff.mp hlen)

end FunctorialWordLength

section WordLengthBall

variable (X : Type u) [TopologicalSpace X]

/-- The $n$-th **word-length filtration ball** $A_n(X) = \{g \in A(X) \mid \ell_X(g) \le n\}$. -/
def wordLengthBall (n : ℕ) : Set (FreeAbelianTopologicalGroup X) := {g | wordLength g ≤ n}

/-- Definitional unfolding of `FreeAbelianTopologicalGroup.wordLengthBall`. -/
lemma wordLengthBall_def (n : ℕ) : wordLengthBall X n = {g | wordLength g ≤ n} := rfl

/-- The `0`-th word-length filtration ball `wordLengthBall X 0` is the singleton `{0}`. -/
@[simp]
theorem wordLengthBall_zero : wordLengthBall X 0 = {0} := by ext g; simp [wordLengthBall_def]

/-- The filtration balls `wordLengthBall X n` exhaust `FreeAbelianTopologicalGroup X`. -/
theorem iUnion_wordLengthBall_eq_univ : (⋃ n : ℕ, wordLengthBall X n) = Set.univ :=
  Set.eq_univ_of_forall fun g ↦ Set.mem_iUnion.mpr ⟨wordLength g, by simp [wordLengthBall_def]⟩

end WordLengthBall

section WordLengthBallImplicit

variable {X : Type u} [TopologicalSpace X]

@[simp, grind =]
theorem mem_wordLengthBall_iff {n : ℕ} {g : FreeAbelianTopologicalGroup X} :
    g ∈ wordLengthBall X n ↔ wordLength g ≤ n := Iff.rfl

/-- `0` lies in every word-length filtration ball `wordLengthBall X n`. -/
theorem zero_mem_wordLengthBall (n : ℕ) :
    (0 : FreeAbelianTopologicalGroup X) ∈ wordLengthBall X n := by simp

/-- Monotonicity of `wordLengthBall X n` in the radius `n`. -/
theorem wordLengthBall_mono {m n : ℕ} (hmn : m ≤ n) :
    wordLengthBall X m ⊆ wordLengthBall X n := fun _ hg ↦ le_trans hg hmn

/-- Every generator `of x` lies in `wordLengthBall X 1`. -/
theorem of_mem_wordLengthBall_one (x : X) : of x ∈ wordLengthBall X 1 := by simp

/-- Symmetry of `wordLengthBall X n` under negation. -/
theorem neg_mem_wordLengthBall_iff {n : ℕ} {g : FreeAbelianTopologicalGroup X} :
    -g ∈ wordLengthBall X n ↔ g ∈ wordLengthBall X n := by simp

/-- Additive grading of word-length filtration balls:
`wordLengthBall X m + wordLengthBall X n ⊆ wordLengthBall X (m + n)`. -/
theorem add_mem_wordLengthBall {m n : ℕ} {g h : FreeAbelianTopologicalGroup X}
    (hg : g ∈ wordLengthBall X m) (hh : h ∈ wordLengthBall X n) :
    g + h ∈ wordLengthBall X (m + n) :=
  (wordLength_add_le g h).trans (Nat.add_le_add hg hh)

private def evalSignedGenerator : X ⊕ X ⊕ PUnit.{1} → FreeAbelianTopologicalGroup X
  | Sum.inl x => of x
  | Sum.inr (Sum.inl x) => -of x
  | Sum.inr (Sum.inr _) => 0

private lemma continuous_evalSignedGenerator :
    Continuous (evalSignedGenerator : X ⊕ X ⊕ PUnit.{1} → FreeAbelianTopologicalGroup X) :=
  continuous_sum_dom.mpr
    ⟨continuous_of, continuous_sum_dom.mpr ⟨continuous_of.neg, continuous_const⟩⟩

private lemma wordLength_evalSignedGenerator_le_one (u : X ⊕ X ⊕ PUnit.{1}) :
    wordLength (evalSignedGenerator (X := X) u) ≤ 1 := by
  rcases u with x | (x | _) <;> simp [evalSignedGenerator]

private def signedWordSum (n : ℕ) (u : Fin n → X ⊕ X ⊕ PUnit.{1}) :
    FreeAbelianTopologicalGroup X := ∑ i : Fin n, evalSignedGenerator (u i)

private lemma continuous_signedWordSum (n : ℕ) :
    Continuous (signedWordSum n : (Fin n → X ⊕ X ⊕ PUnit.{1}) → FreeAbelianTopologicalGroup X) :=
  continuous_sum_finset _ _ fun i _ ↦ continuous_evalSignedGenerator.comp (continuous_apply i)

private lemma wordLength_sub_of_pos {g : FreeAbelianTopologicalGroup X} {x₀ : X}
    (hx₀ : x₀ ∈ (toFreeAbelianGroup g).support)
    (hpos : 0 < FreeAddCommGroup.coeff x₀ (toFreeAbelianGroup g)) :
    wordLength (g - of x₀) + 1 = wordLength g := by
  classical
  have hsub_supp : (toFreeAbelianGroup (g - of x₀)).support ⊆ (toFreeAbelianGroup g).support := by
    intro x hx; by_contra hxnot
    have hne : x ≠ x₀ := fun h ↦ hxnot (h ▸ hx₀)
    refine (FreeAddCommGroup.mem_support_iff x _).mp hx ?_
    rw [map_sub, map_sub, toFreeAbelianGroup_of, FreeAddCommGroup.coeff_of_of_ne hne,
      (FreeAddCommGroup.notMem_support_iff x (toFreeAbelianGroup g)).mp hxnot, sub_zero]
  rw [wordLength_def, wordLength_eq_sum_of_subset hsub_supp, wordLength_def,
    ← Finset.add_sum_erase _ _ hx₀, ← Finset.add_sum_erase _ _ hx₀]
  have herase :
      ∑ x ∈ (toFreeAbelianGroup g).support.erase x₀,
          (FreeAddCommGroup.coeff x (toFreeAbelianGroup (g - of x₀))).natAbs =
        ∑ x ∈ (toFreeAbelianGroup g).support.erase x₀,
          (FreeAddCommGroup.coeff x (toFreeAbelianGroup g)).natAbs :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [map_sub, map_sub, toFreeAbelianGroup_of,
        FreeAddCommGroup.coeff_of_of_ne (Finset.ne_of_mem_erase hx), sub_zero]
  rw [herase, map_sub, map_sub, toFreeAbelianGroup_of, FreeAddCommGroup.coeff_of_self]; omega

private lemma wordLength_add_of_neg {g : FreeAbelianTopologicalGroup X} {x₀ : X}
    (hx₀ : x₀ ∈ (toFreeAbelianGroup g).support)
    (hneg : FreeAddCommGroup.coeff x₀ (toFreeAbelianGroup g) < 0) :
    wordLength (g + of x₀) + 1 = wordLength g := by
  have hx₀' : x₀ ∈ (toFreeAbelianGroup (-g)).support := by simpa using hx₀
  have hpos : 0 < FreeAddCommGroup.coeff x₀ (toFreeAbelianGroup (-g)) := by
    rw [map_neg, map_neg]; omega
  have heq := wordLength_sub_of_pos hx₀' hpos
  rwa [show -g - of x₀ = -(g + of x₀) by abel, wordLength_neg, wordLength_neg] at heq

private lemma range_signedWordSum_eq (n : ℕ) :
    Set.range (signedWordSum (X := X) n) = wordLengthBall X n := by
  refine Subset.antisymm (by
    rintro _ ⟨u, rfl⟩
    exact (wordLength_sum_le _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ wordLength_evalSignedGenerator_le_one (u i)).trans_eq (by simp))
    ?_
  induction n with
  | zero =>
    intro g hg; rw [wordLengthBall_zero, mem_singleton_iff] at hg
    exact ⟨Fin.elim0, by simp [signedWordSum, hg]⟩
  | succ n ih =>
    intro g hg
    by_cases hg0 : g = 0
    · exact ⟨fun _ ↦ Sum.inr (Sum.inr PUnit.unit),
        by simp [signedWordSum, evalSignedGenerator, hg0]⟩
    · obtain ⟨x₀, hx₀⟩ : (toFreeAbelianGroup g).support.Nonempty :=
        FreeAddCommGroup.nonempty_support_iff.mpr fun h0 ↦
          hg0 (toFreeAbelianGroup.injective (h0.trans (map_zero _).symm))
      rcases lt_or_gt_of_ne ((FreeAddCommGroup.mem_support_iff x₀ _).mp hx₀) with hneg | hpos
      · have hg' : g + of x₀ ∈ wordLengthBall X n := by
          rw [mem_wordLengthBall_iff] at hg ⊢; have := wordLength_add_of_neg hx₀ hneg; omega
        obtain ⟨u', hu'⟩ := ih hg'
        refine ⟨Fin.cons (Sum.inr (Sum.inl x₀)) u', ?_⟩
        rw [signedWordSum, Fin.sum_univ_succ]; change -of x₀ + signedWordSum n u' = g
        rw [hu', neg_add_cancel_comm_assoc]
      · have hg' : g - of x₀ ∈ wordLengthBall X n := by
          rw [mem_wordLengthBall_iff] at hg ⊢; have := wordLength_sub_of_pos hx₀ hpos; omega
        obtain ⟨u', hu'⟩ := ih hg'
        refine ⟨Fin.cons (Sum.inl x₀) u', ?_⟩
        rw [signedWordSum, Fin.sum_univ_succ]; change of x₀ + signedWordSum n u' = g
        rw [hu', add_sub_cancel]

/-- When `X` is compact, every word-length filtration ball `wordLengthBall X n` is compact in
`FreeAbelianTopologicalGroup X`. -/
theorem isCompact_wordLengthBall [CompactSpace X] (n : ℕ) :
    IsCompact (wordLengthBall X n) := by
  rw [← range_signedWordSum_eq n]; exact isCompact_range (continuous_signedWordSum n)

end WordLengthBallImplicit

end FreeAbelianTopologicalGroup

/-! ### 2. Abelianization of isomorphisms and $M$- / $A$-equivalence -/

namespace MarkovFreeTopologicalGroup

section AbelianizeCongr

/-- Functorial abelianization of a continuous homomorphism between Markov free topological groups,
characterized by `(abelianizeHom f) ∘ toFreeAbelian S = toFreeAbelian T ∘ f`. -/
def abelianizeHom {S : Type u} {T : Type v} [TopologicalSpace S] [TopologicalSpace T]
    (f : MarkovFreeTopologicalGroup S →ₜ* MarkovFreeTopologicalGroup T) :
    FreeAbelianTopologicalGroup S →ₜ+ FreeAbelianTopologicalGroup T :=
  FreeAbelianTopologicalGroup.lift
    ⟨fun s ↦ Multiplicative.toAdd (toFreeAbelian T (f (of s))),
      (toFreeAbelian T).continuous.comp (f.continuous.comp continuous_of)⟩

/-- Definitional unfolding of `MarkovFreeTopologicalGroup.abelianizeHom`. -/
lemma abelianizeHom_def {S : Type u} {T : Type v} [TopologicalSpace S] [TopologicalSpace T]
    (f : MarkovFreeTopologicalGroup S →ₜ* MarkovFreeTopologicalGroup T) :
    abelianizeHom f = FreeAbelianTopologicalGroup.lift
      ⟨fun s ↦ Multiplicative.toAdd (toFreeAbelian T (f (of s))),
        (toFreeAbelian T).continuous.comp (f.continuous.comp continuous_of)⟩ := rfl

@[simp]
theorem abelianizeHom_of {S : Type u} {T : Type v} [TopologicalSpace S] [TopologicalSpace T]
    (f : MarkovFreeTopologicalGroup S →ₜ* MarkovFreeTopologicalGroup T) (s : S) :
    abelianizeHom f (FreeAbelianTopologicalGroup.of s) =
      Multiplicative.toAdd (toFreeAbelian T (f (of s))) :=
  FreeAbelianTopologicalGroup.lift_of _ s

/-- `abelianizeHom f` intertwines `toFreeAbelian S` and `toFreeAbelian T`. -/
theorem abelianizeHom_toFreeAbelian {S : Type u} {T : Type v}
    [TopologicalSpace S] [TopologicalSpace T]
    (f : MarkovFreeTopologicalGroup S →ₜ* MarkovFreeTopologicalGroup T)
    (w : MarkovFreeTopologicalGroup S) :
    abelianizeHom f (Multiplicative.toAdd (toFreeAbelian S w)) =
      Multiplicative.toAdd (toFreeAbelian T (f w)) := by
  let ψ₁ : MarkovFreeTopologicalGroup S →ₜ* Multiplicative (FreeAbelianTopologicalGroup T) :=
    { toMonoidHom :=
        { toFun := fun u ↦
            Multiplicative.ofAdd (abelianizeHom f (Multiplicative.toAdd (toFreeAbelian S u)))
          map_one' := by simp
          map_mul' := fun u v ↦ by simp [← ofAdd_add] }
      continuous_toFun := (abelianizeHom f).continuous.comp (toFreeAbelian S).continuous }
  have heq : ψ₁ = (toFreeAbelian T).comp f := hom_ext fun s ↦ by
    change Multiplicative.ofAdd (abelianizeHom f (Multiplicative.toAdd (toFreeAbelian S (of s)))) =
      toFreeAbelian T (f (of s))
    rw [toFreeAbelian_of, toAdd_ofAdd, abelianizeHom_of, ofAdd_toAdd]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun heq w)

/-- Uniqueness of `abelianizeHom f`: any continuous additive homomorphism intertwining
`toFreeAbelian S` and `toFreeAbelian T` along `f` equals `abelianizeHom f`. -/
theorem abelianizeHom_unique {S : Type u} {T : Type v} [TopologicalSpace S] [TopologicalSpace T]
    (f : MarkovFreeTopologicalGroup S →ₜ* MarkovFreeTopologicalGroup T)
    {φ : FreeAbelianTopologicalGroup S →ₜ+ FreeAbelianTopologicalGroup T}
    (hφ : ∀ w : MarkovFreeTopologicalGroup S,
      φ (Multiplicative.toAdd (toFreeAbelian S w)) = Multiplicative.toAdd (toFreeAbelian T (f w))) :
    φ = abelianizeHom f :=
  FreeAbelianTopologicalGroup.hom_ext fun s ↦ by
    simpa [toFreeAbelian_of] using hφ (of s)

/-- Every topological group isomorphism
`MarkovFreeTopologicalGroup X ≃ₜ* MarkovFreeTopologicalGroup Y` canonically induces an additive
topological group isomorphism `FreeAbelianTopologicalGroup X ≃ₜ+ FreeAbelianTopologicalGroup Y`
compatible with `toFreeAbelian`. -/
def abelianizeCongr {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : MarkovFreeTopologicalGroup X ≃ₜ* MarkovFreeTopologicalGroup Y) :
    FreeAbelianTopologicalGroup X ≃ₜ+ FreeAbelianTopologicalGroup Y where
  toFun := abelianizeHom (ContinuousMonoidHom.ofClass e)
  invFun := abelianizeHom (ContinuousMonoidHom.ofClass e.symm)
  left_inv g := DFunLike.congr_fun
    (FreeAbelianTopologicalGroup.hom_ext
      (φ := (abelianizeHom (ContinuousMonoidHom.ofClass e.symm)).comp
        (abelianizeHom (ContinuousMonoidHom.ofClass e)))
      (ψ := ContinuousAddMonoidHom.id _) fun x ↦ by simp [abelianizeHom_toFreeAbelian]) g
  right_inv g := DFunLike.congr_fun
    (FreeAbelianTopologicalGroup.hom_ext
      (φ := (abelianizeHom (ContinuousMonoidHom.ofClass e)).comp
        (abelianizeHom (ContinuousMonoidHom.ofClass e.symm)))
      (ψ := ContinuousAddMonoidHom.id _) fun y ↦ by simp [abelianizeHom_toFreeAbelian]) g
  map_add' := (abelianizeHom (ContinuousMonoidHom.ofClass e)).map_add
  continuous_toFun := (abelianizeHom (ContinuousMonoidHom.ofClass e)).continuous
  continuous_invFun :=
    (abelianizeHom (ContinuousMonoidHom.ofClass e.symm)).continuous

@[simp]
theorem abelianizeCongr_toFreeAbelian {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : MarkovFreeTopologicalGroup X ≃ₜ* MarkovFreeTopologicalGroup Y)
    (w : MarkovFreeTopologicalGroup X) :
    abelianizeCongr e (Multiplicative.toAdd (toFreeAbelian X w)) =
      Multiplicative.toAdd (toFreeAbelian Y (e w)) :=
  abelianizeHom_toFreeAbelian (ContinuousMonoidHom.ofClass e) w

@[simp]
theorem abelianizeCongr_of {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : MarkovFreeTopologicalGroup X ≃ₜ* MarkovFreeTopologicalGroup Y) (x : X) :
    abelianizeCongr e (FreeAbelianTopologicalGroup.of x) =
      Multiplicative.toAdd (toFreeAbelian Y (e (of x))) :=
  abelianizeHom_of (ContinuousMonoidHom.ofClass e) x

/-- Uniqueness of `abelianizeCongr e`: any topological group isomorphism
`e' : FreeAbelianTopologicalGroup X ≃ₜ+ FreeAbelianTopologicalGroup Y` intertwining
`toFreeAbelian X` and `toFreeAbelian Y` along `e` coincides with `abelianizeCongr e`. -/
theorem abelianizeCongr_unique {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : MarkovFreeTopologicalGroup X ≃ₜ* MarkovFreeTopologicalGroup Y)
    {e' : FreeAbelianTopologicalGroup X ≃ₜ+ FreeAbelianTopologicalGroup Y}
    (he' : ∀ w : MarkovFreeTopologicalGroup X,
      e' (Multiplicative.toAdd (toFreeAbelian X w)) =
        Multiplicative.toAdd (toFreeAbelian Y (e w))) :
    e' = abelianizeCongr e := by
  have hhom : ContinuousAddMonoidHom.ofClass e' =
      abelianizeHom (ContinuousMonoidHom.ofClass e) :=
    abelianizeHom_unique (ContinuousMonoidHom.ofClass e) he'
  exact ContinuousAddEquiv.ext fun g ↦ DFunLike.congr_fun hhom g

/-- Every topological group isomorphism `e : F(X) ≃ₜ* F(Y)` induces a **unique** topological group
isomorphism `e' : A(X) ≃ₜ+ A(Y)` intertwining `toFreeAbelian X` and `toFreeAbelian Y`. -/
theorem existsUnique_abelianizeCongr {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : MarkovFreeTopologicalGroup X ≃ₜ* MarkovFreeTopologicalGroup Y) :
    ∃! e' : FreeAbelianTopologicalGroup X ≃ₜ+ FreeAbelianTopologicalGroup Y,
      ∀ w : MarkovFreeTopologicalGroup X,
        e' (Multiplicative.toAdd (toFreeAbelian X w)) =
          Multiplicative.toAdd (toFreeAbelian Y (e w)) :=
  ⟨abelianizeCongr e, abelianizeCongr_toFreeAbelian e, fun _ h ↦ abelianizeCongr_unique e h⟩

@[simp]
theorem abelianizeCongr_symm {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : MarkovFreeTopologicalGroup X ≃ₜ* MarkovFreeTopologicalGroup Y) :
    (abelianizeCongr e).symm = abelianizeCongr e.symm :=
  ContinuousAddEquiv.ext fun _ ↦ rfl

@[simp]
theorem abelianizeCongr_refl {X : Type u} [TopologicalSpace X] :
    abelianizeCongr (ContinuousMulEquiv.refl (MarkovFreeTopologicalGroup X)) =
      ContinuousAddEquiv.refl (FreeAbelianTopologicalGroup X) :=
  ContinuousAddEquiv.ext fun g ↦ DFunLike.congr_fun
    (FreeAbelianTopologicalGroup.hom_ext
      (φ := ContinuousAddMonoidHom.ofClass
        (abelianizeCongr (ContinuousMulEquiv.refl (MarkovFreeTopologicalGroup X))))
      (ψ := ContinuousAddMonoidHom.id _) fun x ↦ by simp) g

/-- Compatibility of `abelianizeCongr` with composition of topological group isomorphisms. -/
theorem abelianizeCongr_trans {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e₁ : MarkovFreeTopologicalGroup X ≃ₜ* MarkovFreeTopologicalGroup Y)
    (e₂ : MarkovFreeTopologicalGroup Y ≃ₜ* MarkovFreeTopologicalGroup Z) :
    abelianizeCongr (e₁.trans e₂) = (abelianizeCongr e₁).trans (abelianizeCongr e₂) :=
  ContinuousAddEquiv.ext fun g ↦ DFunLike.congr_fun
    (FreeAbelianTopologicalGroup.hom_ext
      (φ := ContinuousAddMonoidHom.ofClass (abelianizeCongr (e₁.trans e₂)))
      (ψ := ContinuousAddMonoidHom.ofClass
        ((abelianizeCongr e₁).trans (abelianizeCongr e₂)))
      fun x ↦ by simp) g

end AbelianizeCongr

end MarkovFreeTopologicalGroup

namespace TopologicalSpace

/-- Two topological spaces `X` and `Y` are **$M$-equivalent** (Markov-equivalent) if their Markov
free topological groups `MarkovFreeTopologicalGroup X` and `MarkovFreeTopologicalGroup Y` are
isomorphic as topological groups. -/
def MarkovEquivalent (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  Nonempty (MarkovFreeTopologicalGroup X ≃ₜ* MarkovFreeTopologicalGroup Y)

/-- Definitional unfolding of `TopologicalSpace.MarkovEquivalent`. -/
lemma markovEquivalent_def (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] :
    MarkovEquivalent X Y =
      Nonempty (MarkovFreeTopologicalGroup X ≃ₜ* MarkovFreeTopologicalGroup Y) := rfl

@[simp, grind =]
theorem markovEquivalent_iff {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] :
    MarkovEquivalent X Y ↔
      Nonempty (MarkovFreeTopologicalGroup X ≃ₜ* MarkovFreeTopologicalGroup Y) := Iff.rfl

/-- Reflexivity of `TopologicalSpace.MarkovEquivalent`. -/
theorem MarkovEquivalent.refl (X : Type u) [TopologicalSpace X] : MarkovEquivalent X X :=
  ⟨ContinuousMulEquiv.refl (MarkovFreeTopologicalGroup X)⟩

/-- Symmetry of `TopologicalSpace.MarkovEquivalent`. -/
theorem MarkovEquivalent.symm {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (h : MarkovEquivalent X Y) : MarkovEquivalent Y X := let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of `TopologicalSpace.MarkovEquivalent`. -/
theorem MarkovEquivalent.trans {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (h₁ : MarkovEquivalent X Y) (h₂ : MarkovEquivalent Y Z) : MarkovEquivalent X Z :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

/-- Homeomorphic spaces are $M$-equivalent. -/
theorem _root_.Homeomorph.markovEquivalent {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : MarkovEquivalent X Y :=
  ⟨MarkovFreeTopologicalGroup.congr e⟩

/-- Two topological spaces `X` and `Y` are **$A$-equivalent** (abelian-equivalent) if their Markov
free abelian topological groups `FreeAbelianTopologicalGroup X` and `FreeAbelianTopologicalGroup Y`
are isomorphic as additive topological groups. -/
def AbelianEquivalent (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  Nonempty (FreeAbelianTopologicalGroup X ≃ₜ+ FreeAbelianTopologicalGroup Y)

/-- Definitional unfolding of `TopologicalSpace.AbelianEquivalent`. -/
lemma abelianEquivalent_def (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] :
    AbelianEquivalent X Y =
      Nonempty (FreeAbelianTopologicalGroup X ≃ₜ+ FreeAbelianTopologicalGroup Y) := rfl

@[simp, grind =]
theorem abelianEquivalent_iff {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] :
    AbelianEquivalent X Y ↔
      Nonempty (FreeAbelianTopologicalGroup X ≃ₜ+ FreeAbelianTopologicalGroup Y) := Iff.rfl

/-- Reflexivity of `TopologicalSpace.AbelianEquivalent`. -/
theorem AbelianEquivalent.refl (X : Type u) [TopologicalSpace X] : AbelianEquivalent X X :=
  ⟨ContinuousAddEquiv.refl (FreeAbelianTopologicalGroup X)⟩

/-- Symmetry of `TopologicalSpace.AbelianEquivalent`. -/
theorem AbelianEquivalent.symm {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (h : AbelianEquivalent X Y) : AbelianEquivalent Y X := let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of `TopologicalSpace.AbelianEquivalent`. -/
theorem AbelianEquivalent.trans {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (h₁ : AbelianEquivalent X Y) (h₂ : AbelianEquivalent Y Z) : AbelianEquivalent X Z :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

/-- Homeomorphic spaces are $A$-equivalent. -/
theorem _root_.Homeomorph.abelianEquivalent {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : AbelianEquivalent X Y :=
  ⟨FreeAbelianTopologicalGroup.congr e⟩

/-- **Arhangel'skiĭ--Tkachenko, Proposition 7.10.1**: $M$-equivalence implies $A$-equivalence for
arbitrary topological spaces `X` and `Y`. -/
theorem MarkovEquivalent.abelianEquivalent {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (h : MarkovEquivalent X Y) : AbelianEquivalent X Y :=
  let ⟨e⟩ := h; ⟨MarkovFreeTopologicalGroup.abelianizeCongr e⟩

end TopologicalSpace

/-! ### 3. Boundedness of pseudocompact subsets in the word-length filtration -/

namespace FreeAbelianTopologicalGroup

section PseudocompactFiltration

variable {X : Type u} [TopologicalSpace X]

private lemma exists_bump_finset_of_t35 [T35Space X] (S : Finset X) (x₀ : X) :
    ∃ ψ : C(X, ℝ), ψ x₀ = 1 ∧ ∀ y ∈ S, y ≠ x₀ → ψ y = 0 := by
  classical
  have hK : IsClosed (↑(S.erase x₀) : Set X) := (Finset.finite_toSet _).isClosed
  obtain ⟨g, hg_cont, hg₀, hgK⟩ := CompletelyRegularSpace.completely_regular x₀ _ hK (by simp)
  refine ⟨⟨fun x ↦ 1 - (g x : ℝ), continuous_const.sub (continuous_subtypeVal.comp hg_cont)⟩,
    by simp [hg₀], fun y hy hne ↦ ?_⟩
  have hgy : g y = 1 := hgK (by simp [hne, hy]); simp [hgy]

private def evalBoundedLinear (g : FreeAbelianTopologicalGroup X) : (X →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ lift f.toContinuousMap g
      map_add' := fun f₁ f₂ ↦ by
        rw [lift_eq_sum_support, lift_eq_sum_support, lift_eq_sum_support, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ smul_add _ (f₁ x) (f₂ x)
      map_smul' := fun c f ↦ by
        rw [lift_eq_sum_support, lift_eq_sum_support, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [BoundedContinuousFunction.coe_toContinuousMap, smul_apply, smul_eq_mul,
          zsmul_eq_mul]; ring }
    (wordLength g : ℝ)
    fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, lift_eq_sum_support, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun x _ ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul, ← Nat.cast_sum, wordLength_def])
      rw [zsmul_eq_mul, abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (abs_nonneg _)

private lemma evalBoundedLinear_apply (g : FreeAbelianTopologicalGroup X) (f : X →ᵇ ℝ) :
    evalBoundedLinear g f = lift f.toContinuousMap g := rfl

private lemma norm_evalBoundedLinear [T35Space X] (g : FreeAbelianTopologicalGroup X) :
    ‖evalBoundedLinear g‖ = (wordLength g : ℝ) := by
  classical
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (Nat.cast_nonneg _) _) ?_
  let S : Finset X := (toFreeAbelianGroup g).support
  choose ψ hψ_one hψ_zero using fun s : ↥S ↦ exists_bump_finset_of_t35 S s.val
  let sgn : ↥S → ℝ := fun s ↦
    if 0 < FreeAddCommGroup.coeff s.val (toFreeAbelianGroup g) then 1 else -1
  let raw : X → ℝ := fun x ↦ ∑ s ∈ S.attach, sgn s * ψ s x
  have hraw_cont : Continuous raw :=
    continuous_sum_finset _ _ fun s _ ↦ continuous_const.mul (ψ s).continuous
  let clampFun : X → ℝ := fun x ↦ max (-1) (min 1 (raw x))
  have hclamp_cont : Continuous clampFun := continuous_const.max (continuous_const.min hraw_cont)
  have hclamp_norm : ∀ x : X, ‖clampFun x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let f₀ : X →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup clampFun hclamp_cont 1 hclamp_norm
  have hf₀_norm : ‖f₀‖ ≤ 1 :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hclamp_cont zero_le_one hclamp_norm
  have hf₀_eval : evalBoundedLinear g f₀ = (wordLength g : ℝ) := by
    rw [evalBoundedLinear_apply, lift_eq_sum_support, wordLength_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hraw_y : raw y = sgn ⟨y, hy⟩ := by
      dsimp only [raw]; rw [Finset.sum_eq_single ⟨y, hy⟩]
      · rw [hψ_one ⟨y, hy⟩, mul_one]
      · intro s _ hs; rw [hψ_zero s y hy (fun h ↦ hs (Subtype.ext h.symm)), mul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_attach S ⟨y, hy⟩) hnot
    have hf₀_y : f₀ y = sgn ⟨y, hy⟩ := by
      change max (-1) (min 1 (raw y)) = sgn ⟨y, hy⟩; rw [hraw_y]; dsimp only [sgn]
      split_ifs <;> norm_num
    change (FreeAddCommGroup.coeff y (toFreeAbelianGroup g)) • f₀ y =
      ((FreeAddCommGroup.coeff y (toFreeAbelianGroup g)).natAbs : ℝ)
    rw [hf₀_y, zsmul_eq_mul, Nat.cast_natAbs, Int.cast_abs]
    have hc_ne := (FreeAddCommGroup.mem_support_iff y _).mp hy
    dsimp only [sgn]; split_ifs with hpos
    · rw [mul_one, abs_of_pos (Int.cast_pos.mpr hpos)]
    · rw [mul_neg_one, abs_of_neg (Int.cast_lt_zero.mpr (by omega))]
  calc (wordLength g : ℝ) = evalBoundedLinear g f₀ := hf₀_eval.symm
    _ ≤ ‖evalBoundedLinear g f₀‖ := le_abs_self _
    _ ≤ ‖evalBoundedLinear g‖ * ‖f₀‖ := (evalBoundedLinear g).le_opNorm f₀
    _ ≤ ‖evalBoundedLinear g‖ * 1 := mul_le_mul_of_nonneg_left hf₀_norm (norm_nonneg _)
    _ = ‖evalBoundedLinear g‖ := mul_one _

/-- **Arhangel'skiĭ--Tkachenko, Corollary 7.5.4**: for every Tychonoff space `X`, every
pseudocompact subspace `P` of `FreeAbelianTopologicalGroup X` is contained in `wordLengthBall X n`
for some `n : ℕ`. -/
theorem exists_subset_wordLengthBall_of_isPseudocompact [T35Space X]
    {P : Set (FreeAbelianTopologicalGroup X)} [TopologicalSpace.IsPseudocompact P] :
    ∃ n : ℕ, P ⊆ wordLengthBall X n := by
  have hpwise : ∀ f : X →ᵇ ℝ, ∃ C : ℝ, ∀ p : P, ‖evalBoundedLinear p.val f‖ ≤ C := fun f ↦ by
    let φ : C(P, ℝ) := ⟨fun p ↦ lift f.toContinuousMap p.val,
      (lift f.toContinuousMap).continuous.comp continuous_subtypeVal⟩
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
      (TopologicalSpace.IsPseudocompact.isBounded_range φ)
    refine ⟨C, fun p ↦ ?_⟩
    have hp : dist (φ p) 0 ≤ C := Metric.mem_closedBall.mp (hC (mem_range_self p))
    rwa [dist_zero_right] at hp
  obtain ⟨C', hC'⟩ := banach_steinhaus (g := fun p : P ↦ evalBoundedLinear p.val) hpwise
  refine ⟨⌈max C' 0⌉₊, fun g hg ↦ ?_⟩
  rw [mem_wordLengthBall_iff, ← Nat.cast_le (α := ℝ), ← norm_evalBoundedLinear g]
  exact (hC' ⟨g, hg⟩).trans ((le_max_left C' 0).trans (Nat.le_ceil _))

/-- Every compact subset `P` of `FreeAbelianTopologicalGroup X` on a Tychonoff space `X` is
contained in `wordLengthBall X n` for some `n : ℕ`. -/
theorem exists_subset_wordLengthBall_of_isCompact [T35Space X]
    {P : Set (FreeAbelianTopologicalGroup X)} (hP : IsCompact P) :
    ∃ n : ℕ, P ⊆ wordLengthBall X n := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP
  exact exists_subset_wordLengthBall_of_isPseudocompact

end PseudocompactFiltration

/-! ### 4. Topological embedding $A(X) \hookrightarrow A(\beta X)$ for pseudocompact spaces -/

section StoneCechEmbedding

private lemma isInducing_of_nhds_zero {G H : Type*} [AddGroup G] [AddGroup H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalAddGroup G] [IsTopologicalAddGroup H]
    (Φ : G →ₜ+ H) (h0 : ∀ U ∈ 𝓝 (0 : G), ∃ W ∈ 𝓝 (0 : H), Φ ⁻¹' W ⊆ U) :
    IsInducing Φ := by
  refine isInducing_iff_nhds.mpr fun g ↦
    le_antisymm (map_le_iff_le_comap.mp Φ.continuous.continuousAt) fun S hS ↦ ?_
  have hU : (fun x : G ↦ x + g) ⁻¹' S ∈ 𝓝 (0 : G) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hS)
  obtain ⟨W, hW, hWU⟩ := h0 _ hU
  have hW' : (fun y : H ↦ y - Φ g) ⁻¹' W ∈ 𝓝 (Φ g) :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hW)
  refine Filter.mem_of_superset (Filter.preimage_mem_comap hW') fun z hz ↦ ?_
  simpa using hWU (by simpa [map_sub] using hz : Φ (z - g) ∈ W)

private lemma exists_symm_open_nhds_zero_three {G : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] {O : Set G} (hOo : IsOpen O)
    (h0O : (0 : G) ∈ O) :
    ∃ O' : Set G, IsOpen O' ∧ (0 : G) ∈ O' ∧ -O' = O' ∧ O' + O' + O' ⊆ O := by
  let add3 : G × G × G → G := fun p ↦ p.1 + p.2.1 + p.2.2
  have hcont3 : Continuous add3 :=
    (continuous_fst.add (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd)
  have hnhds3 : add3 ⁻¹' O ∈ 𝓝 ((0, 0, 0) : G × G × G) :=
    (hOo.preimage hcont3).mem_nhds (by simp [add3, h0O])
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds3
  obtain ⟨A₁, hA₁, Q, hQ, hAQ⟩ := hnhds3
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hQ
  obtain ⟨A₂, hA₂, A₃, hA₃, hA₂₃⟩ := hQ
  obtain ⟨B₁, hB₁A, hB₁o, h0B₁⟩ := mem_nhds_iff.mp hA₁
  obtain ⟨B₂, hB₂A, hB₂o, h0B₂⟩ := mem_nhds_iff.mp hA₂
  obtain ⟨B₃, hB₃A, hB₃o, h0B₃⟩ := mem_nhds_iff.mp hA₃
  let B : Set G := B₁ ∩ B₂ ∩ B₃
  have hBo : IsOpen B := (hB₁o.inter hB₂o).inter hB₃o
  have h0B : (0 : G) ∈ B := ⟨⟨h0B₁, h0B₂⟩, h0B₃⟩
  refine ⟨B ∩ (-B), hBo.inter hBo.neg, ⟨h0B, by simpa using h0B⟩,
    by ext x; simp [and_comm], ?_⟩
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
  have hprod : (a, (b, c)) ∈ A₁ ×ˢ Q :=
    ⟨hB₁A ha.1.1.1, hA₂₃ ⟨hB₂A hb.1.1.2, hB₃A hc.1.2⟩⟩
  exact hAQ hprod

private lemma exists_continuous_addGroupSeminorm_of_nhds_zero {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] {U : Set G} (hU : U ∈ 𝓝 (0 : G)) :
    ∃ p : AddGroupSeminorm G, Continuous p ∧ ∀ w : G, p w < 1 / 2 → w ∈ U := by
  classical
  obtain ⟨O₀, hO₀U, hO₀o, h0O₀⟩ := mem_nhds_iff.mp hU
  let V₀ : Set G := O₀ ∩ (-O₀)
  have hV₀ : IsOpen V₀ ∧ (0 : G) ∈ V₀ ∧ -V₀ = V₀ :=
    ⟨hO₀o.inter hO₀o.neg, ⟨h0O₀, by simpa using h0O₀⟩, by ext x; simp [V₀, and_comm]⟩
  let step : {S : Set G // IsOpen S ∧ (0 : G) ∈ S ∧ -S = S} →
      {S : Set G // IsOpen S ∧ (0 : G) ∈ S ∧ -S = S} := fun S ↦
    let h := exists_symm_open_nhds_zero_three S.property.1 S.property.2.1
    ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1,
      (Classical.choose_spec h).2.2.1⟩
  let seq : ℕ → {S : Set G // IsOpen S ∧ (0 : G) ∈ S ∧ -S = S} :=
    Nat.rec ⟨V₀, hV₀⟩ fun _ prev ↦ step prev
  let V : ℕ → Set G := fun n ↦ (seq n).val
  have h0V : ∀ n, (0 : G) ∈ V n := fun n ↦ (seq n).property.2.1
  have hthreeV : ∀ n, V (n + 1) + V (n + 1) + V (n + 1) ⊆ V n := fun n ↦
    (Classical.choose_spec (exists_symm_open_nhds_zero_three (seq n).property.1
        (seq n).property.2.1)).2.2.2
  have hantiV : Antitone V := antitone_nat_of_succ_le fun n x hx ↦ by
    simpa using hthreeV n (Set.add_mem_add (Set.add_mem_add hx (h0V (n + 1))) (h0V (n + 1)))
  let Vm : ℕ → Set (Multiplicative G) := fun n ↦ Multiplicative.toAdd ⁻¹' V n
  have hsymmm : ∀ n, (Vm n)⁻¹ = Vm n := fun n ↦ by
    ext x; change (-Multiplicative.toAdd x) ∈ V n ↔ Multiplicative.toAdd x ∈ V n
    rw [← Set.mem_neg, (seq n).property.2.2]
  have hcubem : ∀ n, Vm (n + 1) * Vm (n + 1) * Vm (n + 1) ⊆ Vm n := by
    rintro n _ ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact hthreeV n (Set.add_mem_add (Set.add_mem_add ha hb) hc)
  let d₀ := TopologicalGroup.birkhoffKakutaniPreNNDist Vm
  have hd₀_self := TopologicalGroup.birkhoffKakutaniPreNNDist_self (V := Vm) h0V
  have hd₀_comm := TopologicalGroup.birkhoffKakutaniPreNNDist_comm hsymmm
  let mDist : Dist (Multiplicative G) :=
    (PseudoMetricSpace.ofPreNNDist d₀ hd₀_self hd₀_comm).toDist
  have hm_comm : ∀ x y : Multiplicative G, @dist _ mDist x y = @dist _ mDist y x :=
    @(PseudoMetricSpace.ofPreNNDist d₀ hd₀_self hd₀_comm).dist_comm
  have hm_tri : ∀ x y z : Multiplicative G,
      @dist _ mDist x z ≤ @dist _ mDist x y + @dist _ mDist y z :=
    @(PseudoMetricSpace.ofPreNNDist d₀ hd₀_self hd₀_comm).dist_triangle
  have hrinv : TopologicalGroup.IsRightInvariantDist (@dist (Multiplicative G) mDist) :=
    TopologicalGroup.isRightInvariantDist_ofPreNNDist d₀ hd₀_self hd₀_comm
      (TopologicalGroup.birkhoffKakutaniPreNNDist_mul_right Vm)
  have hdist_le := PseudoMetricSpace.dist_ofPreNNDist_le d₀ hd₀_self hd₀_comm
  have hd₀_le := PseudoMetricSpace.le_two_mul_dist_ofPreNNDist d₀ hd₀_self hd₀_comm
    (TopologicalGroup.birkhoffKakutaniPreNNDist_four_point_le
      (fun m n hmn _ hx ↦ hantiV hmn hx) hcubem)
  let p : AddGroupSeminorm G :=
    { toFun := fun w ↦ @dist (Multiplicative G) mDist 1 (Multiplicative.ofAdd w)
      map_zero' := @(PseudoMetricSpace.ofPreNNDist d₀ hd₀_self hd₀_comm).dist_self 1
      add_le' := fun a b ↦ by
        have htr := hrinv 1 (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
        rw [one_mul] at htr
        have htri := hm_tri 1 (Multiplicative.ofAdd b)
          (Multiplicative.ofAdd a * Multiplicative.ofAdd b)
        change @dist _ mDist 1 (Multiplicative.ofAdd a * Multiplicative.ofAdd b) ≤ _; linarith
      neg' := fun a ↦ by
        have htr := hrinv 1 (Multiplicative.ofAdd a)⁻¹ (Multiplicative.ofAdd a)
        rw [one_mul, inv_mul_cancel] at htr
        change @dist _ mDist 1 (Multiplicative.ofAdd a)⁻¹ =
          @dist _ mDist 1 (Multiplicative.ofAdd a)
        rw [← htr, hm_comm] }
  have hp_le_pow : ∀ (n : ℕ) (z : G), z ∈ V n → p z ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro n z hz; refine (hdist_le 1 (Multiplicative.ofAdd z)).trans ?_
    change (TopologicalGroup.birkhoffKakutaniPreNNDist Vm 1 (Multiplicative.ofAdd z) : ℝ) ≤ _
    rw [TopologicalGroup.birkhoffKakutaniPreNNDist_def]; split_ifs with h
    · have hgt : n + 1 ≤ Nat.find h := by
        by_contra hlt; have hle : Nat.find h ≤ n := by omega
        have hmem : Multiplicative.ofAdd z * (1 : Multiplicative G)⁻¹ ∈ Vm (Nat.find h) := by
          simpa [Vm] using hantiV hle hz
        exact Nat.find_spec h hmem
      push_cast; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
    · push_cast; positivity
  have hp_cont : Continuous p := by
    refine continuous_iff_continuousAt.mpr fun w₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hnhds : (fun w : G ↦ w - w₀) ⁻¹' V n ∈ 𝓝 w₀ :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using (seq n).property.1.mem_nhds (h0V n))
    filter_upwards [hnhds] with w hw
    have h1 := map_add_le_add p (w - w₀) w₀; have h2 := map_add_le_add p (w₀ - w) w
    rw [sub_add_cancel] at h1 h2; rw [← neg_sub, map_neg_eq_map] at h2
    have hle₁ := hp_le_pow n (w - w₀) hw
    have hle₂ : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  refine ⟨p, hp_cont, fun w hw ↦ ?_⟩
  have hwV₀ : w ∈ V 0 := by
    by_contra hnot
    have hnot0 : Multiplicative.ofAdd w * (1 : Multiplicative G)⁻¹ ∉ Vm 0 := by
      simpa [Vm] using hnot
    have hd0_nn : d₀ 1 (Multiplicative.ofAdd w) = 1 := by
      dsimp only [d₀]; rw [TopologicalGroup.birkhoffKakutaniPreNNDist_def]; split_ifs with hex
      · rw [Nat.le_zero.mp (Nat.find_min' hex hnot0), pow_zero]
      · exact False.elim (hex ⟨0, hnot0⟩)
    have hd0_one : (d₀ 1 (Multiplicative.ofAdd w) : ℝ) = 1 := by exact_mod_cast hd0_nn
    have hle := hd₀_le 1 (Multiplicative.ofAdd w)
    change (d₀ 1 (Multiplicative.ofAdd w) : ℝ) ≤ 2 * p w at hle; linarith
  exact hO₀U hwV₀.1

private structure SeminormedFreeAbelian {X : Type u} [TopologicalSpace X]
    (_p : AddGroupSeminorm (FreeAbelianTopologicalGroup X)) where
  ofFreeAbelian ::
  val : FreeAddCommGroup X

private def seminormedFreeAbelianEquiv {X : Type u} [TopologicalSpace X]
    (p : AddGroupSeminorm (FreeAbelianTopologicalGroup X)) :
    SeminormedFreeAbelian p ≃ FreeAddCommGroup X :=
  ⟨SeminormedFreeAbelian.val, SeminormedFreeAbelian.ofFreeAbelian,
    fun a ↦ by cases a; rfl, fun _ ↦ rfl⟩

private instance instAddCommGroupSeminormedFreeAbelian {X : Type u} [TopologicalSpace X]
    (p : AddGroupSeminorm (FreeAbelianTopologicalGroup X)) :
    AddCommGroup (SeminormedFreeAbelian p) :=
  (seminormedFreeAbelianEquiv p).addCommGroup

private instance instSeminormedAddCommGroupSeminormedFreeAbelian {X : Type u} [TopologicalSpace X]
    (p : AddGroupSeminorm (FreeAbelianTopologicalGroup X)) :
    SeminormedAddCommGroup (SeminormedFreeAbelian p) :=
  (p.comp (toFreeAbelianGroup.symm.toAddMonoidHom.comp
    (seminormedFreeAbelianEquiv p).addEquiv.toAddMonoidHom)).toSeminormedAddCommGroup

private def toSeminormedFreeAbelian {X : Type u} [TopologicalSpace X]
    (p : AddGroupSeminorm (FreeAbelianTopologicalGroup X)) :
    FreeAbelianTopologicalGroup X →+ SeminormedFreeAbelian p :=
  (seminormedFreeAbelianEquiv p).addEquiv.symm.toAddMonoidHom.comp
    toFreeAbelianGroup.toAddMonoidHom

private lemma norm_toSeminormedFreeAbelian {X : Type u} [TopologicalSpace X]
    (p : AddGroupSeminorm (FreeAbelianTopologicalGroup X)) (w : FreeAbelianTopologicalGroup X) :
    ‖toSeminormedFreeAbelian p w‖ = p w := by
  change p (toFreeAbelianGroup.symm (toFreeAbelianGroup w)) = p w; simp

private lemma continuous_toSeminormedFreeAbelian {X : Type u} [TopologicalSpace X]
    {p : AddGroupSeminorm (FreeAbelianTopologicalGroup X)} (hp : Continuous p) :
    Continuous (toSeminormedFreeAbelian p) := by
  refine continuous_iff_continuousAt.mpr fun w₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hnhds : (fun w : FreeAbelianTopologicalGroup X ↦ p (w - w₀)) ⁻¹' Set.Iio ε ∈ 𝓝 w₀ :=
    (isOpen_Iio.preimage (hp.comp (continuous_id.sub continuous_const))).mem_nhds (by simp [hε])
  filter_upwards [hnhds] with w hw
  rwa [dist_eq_norm, ← map_sub, norm_toSeminormedFreeAbelian]

/-- For every pseudocompact space `X`, the canonical homomorphism
`FreeAbelianTopologicalGroup.map ⟨stoneCechUnit, continuous_stoneCechUnit⟩` into
`FreeAbelianTopologicalGroup (StoneCech X)` is a topological inducing map. -/
theorem isInducing_map_stoneCechUnit {X : Type u} [TopologicalSpace X]
    [TopologicalSpace.IsPseudocompact X] :
    IsInducing (map ⟨(stoneCechUnit : X → StoneCech X), continuous_stoneCechUnit⟩) := by
  let Φ := map ⟨(stoneCechUnit : X → StoneCech X), continuous_stoneCechUnit⟩
  refine isInducing_of_nhds_zero Φ fun U hU ↦ ?_
  obtain ⟨p, hp_cont, hp_ball⟩ := exists_continuous_addGroupSeminorm_of_nhds_zero hU
  let E := UniformSpace.Completion (SeminormedFreeAbelian p)
  let π : FreeAbelianTopologicalGroup X →ₜ+ E :=
    { toAddMonoidHom := UniformSpace.Completion.toCompl.comp (toSeminormedFreeAbelian p)
      continuous_toFun := UniformSpace.Completion.continuous_toCompl.comp
        (continuous_toSeminormedFreeAbelian hp_cont) }
  have hπ_norm : ∀ w : FreeAbelianTopologicalGroup X, ‖π w‖ = p w := fun w ↦ by
    change ‖((toSeminormedFreeAbelian p w : SeminormedFreeAbelian p) : E)‖ = p w
    rw [UniformSpace.Completion.norm_coe, norm_toSeminormedFreeAbelian]
  let f : X → E := fun x ↦ π (of x)
  have hf : Continuous f := π.continuous.comp continuous_of
  have : TopologicalSpace.IsPseudocompact (Set.range f) := TopologicalSpace.IsPseudocompact.range hf
  have : CompactSpace (Set.range f) :=
    TopologicalSpace.IsPseudocompact.compactSpace_of_metrizableSpace
  let πExt : FreeAbelianTopologicalGroup (StoneCech X) →ₜ+ E :=
    lift ⟨Subtype.val ∘ stoneCechExtend hf.rangeFactorization,
      continuous_subtypeVal.comp (continuous_stoneCechExtend hf.rangeFactorization)⟩
  have hcomp : πExt.comp Φ = π := hom_ext fun x ↦ by
    change πExt (Φ (of x)) = π (of x); rw [map_of, lift_of]
    change (stoneCechExtend hf.rangeFactorization (stoneCechUnit x)).val = f x
    rw [stoneCechExtend_stoneCechUnit]; rfl
  refine ⟨πExt ⁻¹' Metric.ball (0 : E) (1 / 2),
    (Metric.isOpen_ball.preimage πExt.continuous).mem_nhds (by simp [Metric.mem_ball]),
    fun w hw ↦ hp_ball w ?_⟩
  have hnorm_lt : ‖πExt (Φ w)‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have heq : πExt (Φ w) = π w := DFunLike.congr_fun hcomp w
  rwa [heq, hπ_norm] at hnorm_lt

/-- **Arhangel'skiĭ--Tkachenko, Corollary 7.7.5**: for every pseudocompact Tychonoff space `X`,
the canonical homomorphism `A(X) → A(βX)` induced by `stoneCechUnit` is a topological
embedding. -/
theorem isEmbedding_map_stoneCechUnit {X : Type u} [TopologicalSpace X] [T35Space X]
    [TopologicalSpace.IsPseudocompact X] :
    IsEmbedding (map ⟨(stoneCechUnit : X → StoneCech X), continuous_stoneCechUnit⟩) :=
  ⟨isInducing_map_stoneCechUnit, map_injective_of_injective injective_stoneCechUnit_of_t35Space⟩

end StoneCechEmbedding

/-! ### 5. Invariance of pseudocompactness under $A$- and $M$-equivalence -/

section PseudocompactInvariance

private lemma isPseudocompact_of_equiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [CompletelyRegularSpace Y]
    (e : FreeAbelianTopologicalGroup X ≃ₜ+ FreeAbelianTopologicalGroup Y)
    [TopologicalSpace.IsPseudocompact X] :
    TopologicalSpace.IsPseudocompact Y := by
  classical
  by_contra hnotY
  rw [TopologicalSpace.isPseudocompact_iff_forall_not_isDiscreteFamily_nat] at hnotY
  push Not at hnotY; obtain ⟨U, hUo, hUne, hUdisc⟩ := hnotY
  have hUdisj : ∀ {m n : ℕ} {y : Y}, y ∈ U m → y ∈ U n → m = n := fun hym hyn ↦ by
    obtain ⟨V, hVy, hsub⟩ := TopologicalSpace.isDiscreteFamily_iff_nhds.mp hUdisc _
    exact hsub ⟨_, mem_of_mem_nhds hVy, hym⟩ ⟨_, mem_of_mem_nhds hVy, hyn⟩
  choose t ht using hUne
  let w : ℕ → FreeAbelianTopologicalGroup X := fun n ↦ e.symm (of (t n))
  let L : ℕ → ℕ := fun n ↦ wordLength (w n)
  let c : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * ((L n : ℝ) + 1)
  have hbump : ∀ n : ℕ, ∃ ψ : Y → ℝ,
      Continuous ψ ∧ ψ (t n) = 1 ∧ ∀ y : Y, y ∉ U n → ψ y = 0 := fun n ↦ by
    obtain ⟨g, hg_cont, hgt, hg_compl⟩ :=
      CompletelyRegularSpace.completely_regular_isOpen (t n) (U n) (hUo n) (ht n)
    refine ⟨fun y ↦ 1 - (g y : ℝ), continuous_const.sub (continuous_subtypeVal.comp hg_cont),
      by simp [hgt], fun y hy ↦ ?_⟩
    have hgy : g y = 1 := hg_compl hy; simp [hgy]
  choose ψ hψ_cont hψ_tn hψ_out using hbump
  let f : Y → ℝ := fun y ↦
    if h : ∃ n : ℕ, y ∈ U n then c (Classical.choose h) * ψ (Classical.choose h) y else 0
  have hf_on : ∀ (n : ℕ) {y : Y}, y ∈ U n → f y = c n * ψ n y := fun n {y} hy ↦ by
    have hex : ∃ k : ℕ, y ∈ U k := ⟨n, hy⟩
    change (if h : ∃ k : ℕ, y ∈ U k then c (Classical.choose h) * ψ (Classical.choose h) y
      else 0) = c n * ψ n y
    rw [dite_eq_left hex, hUdisj (Classical.choose_spec hex) hy]
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y₀ ↦ by
    obtain ⟨V, hVy₀, hsub⟩ := TopologicalSpace.isDiscreteFamily_iff_nhds.mp hUdisc y₀
    by_cases hexV : ∃ n₀ : ℕ, (V ∩ U n₀).Nonempty
    · obtain ⟨n₀, hn₀⟩ := hexV
      refine (((continuous_const : Continuous fun _ : Y ↦ c n₀).mul
        (hψ_cont n₀)).continuousAt).congr ?_
      filter_upwards [hVy₀] with y hyV
      by_cases hyU : ∃ k : ℕ, y ∈ U k
      · obtain ⟨k, hyk⟩ := hyU
        exact (hsub ⟨y, hyV, hyk⟩ hn₀) ▸ (hf_on k hyk).symm
      · simp [f, hyU, hψ_out n₀ y fun h ↦ hyU ⟨n₀, h⟩]
    · refine (continuousAt_const : ContinuousAt (fun _ : Y ↦ (0 : ℝ)) y₀).congr ?_
      filter_upwards [hVy₀] with y hyV
      simp [f, show ¬ ∃ k : ℕ, y ∈ U k from fun ⟨k, hyk⟩ ↦ hexV ⟨k, y, hyV, hyk⟩]
  let φY : FreeAbelianTopologicalGroup Y →ₜ+ ℝ := lift ⟨f, hf_cont⟩
  let φX : FreeAbelianTopologicalGroup X →ₜ+ ℝ :=
    φY.comp (ContinuousAddMonoidHom.ofClass e)
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    (TopologicalSpace.IsPseudocompact.isBounded_range
      ⟨fun x : X ↦ φX (of x), φX.continuous.comp continuous_of⟩)
  let M : ℝ := max R 0
  have hM_nonneg : 0 ≤ M := le_max_right R 0
  have hφX_of : ∀ x : X, |φX (of x)| ≤ M := fun x ↦
    (by simpa [dist_zero_right, Real.norm_eq_abs] using
      Metric.mem_closedBall.mp (hR (mem_range_self x)) : |φX (of x)| ≤ R).trans (le_max_left R 0)
  have hφX_bound : ∀ g : FreeAbelianTopologicalGroup X,
      |φX g| ≤ ((wordLength g : ℝ) + 1) * M := fun g ↦ by
    have hg_sum : φX g = ∑ x ∈ (toFreeAbelianGroup g).support,
        FreeAddCommGroup.coeff x (toFreeAbelianGroup g) • φX (of x) := by
      conv_lhs => rw [eq_sum_support_coeff_smul_of g]
      simp only [map_sum, map_zsmul]
    rw [hg_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun x ↦
        ((FreeAddCommGroup.coeff x (toFreeAbelianGroup g)).natAbs : ℝ) * M) fun x _ ↦ ?_).trans ?_
    · rw [zsmul_eq_mul, abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (hφX_of x) (abs_nonneg _)
    · rw [← Finset.sum_mul, ← Nat.cast_sum, wordLength_def]; nlinarith
  let m : ℕ := ⌈M⌉₊
  have hm_eval : φX (w m) = ((m : ℝ) + 1) * ((L m : ℝ) + 1) := by
    change φY (e (e.symm (of (t m)))) = ((m : ℝ) + 1) * ((L m : ℝ) + 1)
    rw [e.apply_symm_apply, lift_of]; change f (t m) = _
    rw [hf_on m (ht m), hψ_tn m, mul_one]
  have hm_le : ((m : ℝ) + 1) * ((L m : ℝ) + 1) ≤ ((L m : ℝ) + 1) * M :=
    hm_eval.symm.le.trans ((le_abs_self _).trans (hφX_bound (w m)))
  have hLm_pos : 0 < (L m : ℝ) + 1 := by positivity
  have : (m : ℝ) + 1 ≤ M := by nlinarith
  linarith [Nat.le_ceil M]

/-- **Arhangel'skiĭ--Tkachenko, Theorem 7.10.10**: if `X` and `Y` are completely regular spaces and
`FreeAbelianTopologicalGroup X ≃ₜ+ FreeAbelianTopologicalGroup Y`, then `X` is pseudocompact if
and only if `Y` is pseudocompact. -/
theorem isPseudocompact_iff_of_equiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [CompletelyRegularSpace X] [CompletelyRegularSpace Y]
    (e : FreeAbelianTopologicalGroup X ≃ₜ+ FreeAbelianTopologicalGroup Y) :
    TopologicalSpace.IsPseudocompact X ↔ TopologicalSpace.IsPseudocompact Y :=
  ⟨fun _ ↦ isPseudocompact_of_equiv e, fun _ ↦ isPseudocompact_of_equiv e.symm⟩

end PseudocompactInvariance

end FreeAbelianTopologicalGroup

namespace TopologicalSpace

/-- $A$-equivalent completely regular spaces are simultaneously pseudocompact or
non-pseudocompact. -/
theorem AbelianEquivalent.isPseudocompact_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [CompletelyRegularSpace X] [CompletelyRegularSpace Y]
    (h : AbelianEquivalent X Y) :
    IsPseudocompact X ↔ IsPseudocompact Y :=
  let ⟨e⟩ := h; FreeAbelianTopologicalGroup.isPseudocompact_iff_of_equiv e

/-- $M$-equivalent completely regular spaces are simultaneously pseudocompact or
non-pseudocompact. -/
theorem MarkovEquivalent.isPseudocompact_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [CompletelyRegularSpace X] [CompletelyRegularSpace Y]
    (h : MarkovEquivalent X Y) :
    IsPseudocompact X ↔ IsPseudocompact Y :=
  h.abelianEquivalent.isPseudocompact_iff

end TopologicalSpace

/-! ### 6. Sharpness on discrete `ℕ` and unbounded word-length witnesses -/

namespace FreeAbelianTopologicalGroup

section Witnesses

/-- Sharpness of `[IsPseudocompact X]` in `isEmbedding_map_stoneCechUnit`: on discrete `ℕ`, the
canonical homomorphism `A(ℕ) → A(βℕ)` is not a topological embedding. -/
theorem not_isEmbedding_map_stoneCechUnit_nat :
    ¬ IsEmbedding (map ⟨(stoneCechUnit : ℕ → StoneCech ℕ), continuous_stoneCechUnit⟩) := by
  let Φ := map ⟨(stoneCechUnit : ℕ → StoneCech ℕ), continuous_stoneCechUnit⟩
  intro hemb
  have hdisc : DiscreteTopology (FreeAbelianTopologicalGroup ℕ) :=
    discreteTopology_of_discreteTopology
  obtain ⟨W, hWo, hWpre⟩ := hemb.isInducing.isOpen_iff.mp
    (isOpen_discrete ({(0 : FreeAbelianTopologicalGroup ℕ)} : Set _))
  have h0W : (0 : FreeAbelianTopologicalGroup (StoneCech ℕ)) ∈ W := by
    have h0pre : (0 : FreeAbelianTopologicalGroup ℕ) ∈ Φ ⁻¹' W := by rw [hWpre]; rfl
    simpa [Φ] using h0pre
  have hrange_ne : Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ≠ Set.univ := fun hrange ↦ by
    have hclosed : IsClosedEmbedding (stoneCechUnit : ℕ → StoneCech ℕ) :=
      ⟨isEmbedding_stoneCechUnit, by rw [hrange]; exact isClosed_univ⟩
    have : CompactSpace ℕ := hclosed.compactSpace
    exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ)
      (TopologicalSpace.isPseudocompact_iff_finite_of_discreteTopology.mp inferInstance)
  have hex_p : ∃ p : StoneCech ℕ, p ∉ Set.range (stoneCechUnit : ℕ → StoneCech ℕ) := by
    by_contra! hall; exact hrange_ne (Set.eq_univ_of_forall hall)
  obtain ⟨p, hp⟩ := hex_p
  let subOf : StoneCech ℕ × StoneCech ℕ → FreeAbelianTopologicalGroup (StoneCech ℕ) :=
    fun q ↦ of q.1 - of q.2
  have hsubOf_cont : Continuous subOf :=
    (continuous_of.comp continuous_fst).sub (continuous_of.comp continuous_snd)
  have hnhds_pp : subOf ⁻¹' W ∈ 𝓝 (p, p) :=
    (hWo.preimage hsubOf_cont).mem_nhds (by simp [subOf, h0W])
  rw [nhds_prod_eq, Filter.mem_prod_same_iff] at hnhds_pp
  obtain ⟨V₁, hV₁p, hV₁sub⟩ := hnhds_pp
  obtain ⟨V, hVV₁, hVo, hpV⟩ := mem_nhds_iff.mp hV₁p
  let S : Set ℕ := (stoneCechUnit : ℕ → StoneCech ℕ) ⁻¹' V
  have hS_inf : S.Infinite := by
    by_contra hnot_inf
    let K : Set (StoneCech ℕ) := (stoneCechUnit : ℕ → StoneCech ℕ) '' S
    have hK_closed : IsClosed K := ((Set.not_infinite.mp hnot_inf).image _).isClosed
    obtain ⟨_, ⟨hqV, hqK⟩, ⟨n, rfl⟩⟩ := denseRange_stoneCechUnit.inter_open_nonempty
      (V \ K) (hVo.sdiff hK_closed) ⟨p, hpV, fun ⟨n, _, hnp⟩ ↦ hp ⟨n, hnp⟩⟩
    exact hqK ⟨n, hqV, rfl⟩
  obtain ⟨m, hmS, n, hnS, hmn⟩ := hS_inf.nontrivial
  have hdiffW : Φ (of m - of n) ∈ W := by
    have hmem : (stoneCechUnit m, stoneCechUnit n) ∈ V₁ ×ˢ V₁ := ⟨hVV₁ hmS, hVV₁ hnS⟩
    have hsubW : of (stoneCechUnit m) - of (stoneCechUnit n) ∈ W := hV₁sub hmem
    simpa [Φ, map_sub] using hsubW
  have hdiff0 : of m - of n = 0 := by rwa [← mem_singleton_iff, ← hWpre]
  exact hmn (of_injective (sub_eq_zero.mp hdiff0))

/-- For any nonempty Tychonoff space `X`, `FreeAbelianTopologicalGroup X` is never
pseudocompact. -/
theorem not_isPseudocompact_of_nonempty {X : Type u} [TopologicalSpace X] [T35Space X]
    [Nonempty X] :
    ¬ TopologicalSpace.IsPseudocompact (FreeAbelianTopologicalGroup X) := by
  intro _
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have : TopologicalSpace.IsPseudocompact (Set.univ : Set (FreeAbelianTopologicalGroup X)) :=
    TopologicalSpace.IsPseudocompact.of_continuous_surjective
      (Homeomorph.Set.univ (FreeAbelianTopologicalGroup X)).symm.continuous
      (Homeomorph.Set.univ (FreeAbelianTopologicalGroup X)).symm.surjective
  obtain ⟨n, hn⟩ := exists_subset_wordLengthBall_of_isPseudocompact
    (P := (Set.univ : Set (FreeAbelianTopologicalGroup X)))
  have hmem := hn (Set.mem_univ ((n + 1) • of x₀))
  rw [mem_wordLengthBall_iff, wordLength_nsmul, wordLength_of, mul_one] at hmem; omega

/-- For any topological space `X` and any `x₀ : X`, the cyclic family `{k • of x₀ | k : ℕ}` in
`FreeAbelianTopologicalGroup X` is not contained in any single `wordLengthBall X n`. -/
theorem not_exists_subset_wordLengthBall_range_nsmul {X : Type u} [TopologicalSpace X] (x₀ : X) :
    ¬ ∃ n : ℕ, Set.range (fun k : ℕ ↦ k • of x₀) ⊆ wordLengthBall X n := by
  rintro ⟨n, hn⟩
  have hmem : (n + 1) • of x₀ ∈ wordLengthBall X n := hn ⟨n + 1, rfl⟩
  rw [mem_wordLengthBall_iff, wordLength_nsmul, wordLength_of, mul_one] at hmem; omega

/-- For any Tychonoff space `X` and any `x₀ : X`, the cyclic family `{k • of x₀ | k : ℕ}` in
`FreeAbelianTopologicalGroup X` is not pseudocompact. -/
theorem not_isPseudocompact_range_nsmul {X : Type u} [TopologicalSpace X] [T35Space X] (x₀ : X) :
    ¬ TopologicalSpace.IsPseudocompact (Set.range (fun k : ℕ ↦ k • of x₀)) :=
  fun _ ↦ not_exists_subset_wordLengthBall_range_nsmul x₀
    exists_subset_wordLengthBall_of_isPseudocompact

/-- Concrete unbounded word-length witness on `unitInterval`: the cyclic multiples `k • of 0` in
`FreeAbelianTopologicalGroup I` do not lie in any single `wordLengthBall I n`. -/
theorem not_exists_subset_wordLengthBall_range_nsmul_unitInterval :
    ¬ ∃ n : ℕ, Set.range (fun k : ℕ ↦ k • of (0 : I)) ⊆ wordLengthBall I n :=
  not_exists_subset_wordLengthBall_range_nsmul (0 : I)

/-- Concrete non-pseudocompact subspace witness on `unitInterval`: `{k • of 0 | k : ℕ}` in
`FreeAbelianTopologicalGroup I` is not pseudocompact. -/
theorem not_isPseudocompact_range_nsmul_unitInterval :
    ¬ TopologicalSpace.IsPseudocompact (Set.range (fun k : ℕ ↦ k • of (0 : I))) :=
  not_isPseudocompact_range_nsmul (0 : I)

/-- Even though `unitInterval` is compact Hausdorff, `FreeAbelianTopologicalGroup I` is not
pseudocompact. -/
theorem not_isPseudocompact_unitInterval :
    ¬ TopologicalSpace.IsPseudocompact (FreeAbelianTopologicalGroup I) :=
  not_isPseudocompact_of_nonempty

end Witnesses

end FreeAbelianTopologicalGroup

end
