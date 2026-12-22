module

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Post-Critically Finite Self-Similar Sets and Self-Similar Measures

This module develops Kigami's symbolic and topological framework for post-critically finite (p.c.f.)
self-similar sets extending `PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson`, together with
relative boundaries of open subsets and self-similar measures:
1. **Symbolic words, sequences, word maps, cells, and multinomial products**: finite words
   `Dynamics.Word`, length-$n$ word sets `Dynamics.wordsOfLength` and
   `Dynamics.wordsOfLengthFinset`, truncation `Dynamics.wordTruncate`, unilateral left shift
   `Dynamics.seqShift`, prefix restriction `Dynamics.seqRestrict`, prepending `Dynamics.seqPrepend`
   and `Dynamics.seqAppendWord`, iterated compositions `Dynamics.wordMap`, $n$-cells
   `Dynamics.ifsCell`, multiplicative weights `Dynamics.wordProd`, and the multinomial identity
   `Dynamics.sum_wordsOfLengthFinset_wordProd`.
2. **Coding maps, post-critically finite systems, and Kigami structure theorems**: symbolic coding
   maps `Dynamics.IsCodingMap` with existence and uniqueness `Dynamics.existsUnique_codingMap`,
   critical/post-critical sets `Dynamics.criticalOverlap`, `Dynamics.criticalSet`,
   `Dynamics.postCriticalSet`, boundary `Dynamics.ifsBoundary`, vertex hierarchies
   `Dynamics.ifsVertexSet` and `Dynamics.allVertices`, cell neighborhoods `Dynamics.pointNbhd`,
   injectivity `Dynamics.IsInjectiveIFS`, p.c.f. predicate `Dynamics.IsPcfIFS`, cell intersection
   formula `Dynamics.ifsCell_inter_ifsCell_eq_of_ne`, unique cell containment away from $V_1$
   `Dynamics.existsUnique_mem_ifsCell_of_notMem_ifsVertexSet_one`, relative boundaries
   `Dynamics.relBoundary` with connectedness and cell-localization theorems, uniform neighborhood
   shrinking `Dynamics.eventually_pointNbhd_subset_ball`, and vertex density
   `Dynamics.closure_allVertices_eq`.
3. **Self-similar measures and dyadic witnesses**: `Dynamics.IsSelfSimilarMeasure`, exact
   cell-measure identities (`measureReal_image_wordMap`, `measureReal_ifsCell`,
   `measureReal_ifsCell_of_uniform`), and positive/negative witnesses on $[0, 1] \subseteq
   \mathbb{R}$.

## Main declarations

- `Dynamics.Word`, `Dynamics.wordsOfLength`, `Dynamics.wordsOfLengthFinset`,
  `Dynamics.wordTruncate`, `Dynamics.seqShift`, `Dynamics.seqRestrict`, `Dynamics.seqPrepend`,
  `Dynamics.seqAppendWord`, `Dynamics.wordMap`, `Dynamics.ifsCell`, `Dynamics.wordProd`,
  `Dynamics.sum_wordsOfLengthFinset_wordProd`: symbolic words, sequence operations, word maps,
  $n$-cells, and multiplicative word weights.
- `Dynamics.IsCodingMap`, `Dynamics.existsUnique_codingMap`, `Dynamics.criticalOverlap`,
  `Dynamics.criticalSet`, `Dynamics.postCriticalSet`, `Dynamics.ifsBoundary`,
  `Dynamics.ifsVertexSet`, `Dynamics.allVertices`, `Dynamics.pointNbhd`, `Dynamics.IsInjectiveIFS`,
  `Dynamics.IsPcfIFS`: Kigami coding maps, critical/post-critical sets, boundary, vertex sets,
  cell neighborhoods, and p.c.f. IFS predicates.
- `Dynamics.ifsVertexSet_eq_iUnion_ifsBoundary`, `Dynamics.attractor_eq_iUnion_ifsCell`,
  `Dynamics.image_allVertices_subset`, `Dynamics.monotone_ifsVertexSet_of_boundary_subset`,
  `Dynamics.monotone_ifsVertexSet`, `Dynamics.ifsBoundary_nonempty_of_isPreconnected`,
  `Dynamics.ifsCell_inter_ifsCell_eq_of_ne`,
  `Dynamics.existsUnique_mem_ifsCell_of_notMem_ifsVertexSet_one`, `Dynamics.relBoundary`,
  `Dynamics.subset_or_relBoundary_inter_nonempty_of_isPreconnected`,
  `Dynamics.image_relBoundary_subset_of_inter_eq`,
  `Dynamics.exists_ifsCell_inter_nonempty_of_mem_relBoundary`,
  `Dynamics.mem_image_relBoundary_of_inter_eq`, `Dynamics.eventually_pointNbhd_subset_ball`,
  `Dynamics.closure_allVertices_eq`: core Kigami structural, topological, and relative-boundary
  theorems.
- `Dynamics.IsSelfSimilarMeasure`, `Dynamics.IsSelfSimilarMeasure.measureReal_image_wordMap`,
  `Dynamics.IsSelfSimilarMeasure.measureReal_ifsCell`,
  `Dynamics.IsSelfSimilarMeasure.measureReal_ifsCell_of_uniform`, `Dynamics.dyadicIFS`,
  `Dynamics.dyadicCodingMap`: self-similar measures and dyadic $[0, 1]$ witnesses.

## Source correspondence

- `sec:pcf-self-similar`: module overview
- `def:pcf-symbolic-and-boundary`: `Dynamics.Word`, `Dynamics.wordsOfLength`,
  `Dynamics.wordsOfLengthFinset`, `Dynamics.wordTruncate`, `Dynamics.seqShift`,
  `Dynamics.seqRestrict`, `Dynamics.seqPrepend`, `Dynamics.seqAppendWord`, `Dynamics.wordMap`,
  `Dynamics.ifsCell`, `Dynamics.wordProd`, `Dynamics.IsCodingMap`, `Dynamics.criticalOverlap`,
  `Dynamics.criticalSet`, `Dynamics.postCriticalSet`, `Dynamics.ifsBoundary`,
  `Dynamics.ifsVertexSet`, `Dynamics.allVertices`, `Dynamics.pointNbhd`, `Dynamics.IsInjectiveIFS`,
  `Dynamics.IsPcfIFS`, `Dynamics.relBoundary`, `Dynamics.IsSelfSimilarMeasure`
- `thm:pcf-coding-and-kigami-structure`: `Dynamics.sum_wordsOfLengthFinset_wordProd`,
  `Dynamics.existsUnique_codingMap`, `Dynamics.ifsVertexSet_eq_iUnion_ifsBoundary`,
  `Dynamics.attractor_eq_iUnion_ifsCell`, `Dynamics.image_allVertices_subset`,
  `Dynamics.monotone_ifsVertexSet_of_boundary_subset`, `Dynamics.monotone_ifsVertexSet`,
  `Dynamics.ifsBoundary_nonempty_of_isPreconnected`, `Dynamics.ifsCell_inter_ifsCell_eq_of_ne`,
  `Dynamics.existsUnique_mem_ifsCell_of_notMem_ifsVertexSet_one`,
  `Dynamics.subset_or_relBoundary_inter_nonempty_of_isPreconnected`,
  `Dynamics.image_relBoundary_subset_of_inter_eq`,
  `Dynamics.exists_ifsCell_inter_nonempty_of_mem_relBoundary`,
  `Dynamics.mem_image_relBoundary_of_inter_eq`, `Dynamics.eventually_pointNbhd_subset_ball`,
  `Dynamics.closure_allVertices_eq`, `Dynamics.IsSelfSimilarMeasure.measureReal_image_wordMap`,
  `Dynamics.IsSelfSimilarMeasure.measureReal_ifsCell`,
  `Dynamics.IsSelfSimilarMeasure.measureReal_ifsCell_of_uniform`
- `ex:pcf-dyadic-witnesses`: `Dynamics.dyadicIFS`, `Dynamics.dyadicCodingMap`,
  `Dynamics.isPcfIFS_dyadicIFS`, `Dynamics.isSelfSimilarMeasure_dyadic_volume`,
  `Dynamics.exists_isInjectiveIFS`, `Dynamics.exists_not_isInjectiveIFS`,
  `Dynamics.exists_isCodingMap`, `Dynamics.exists_not_isCodingMap`, `Dynamics.exists_isPcfIFS`,
  `Dynamics.exists_not_isPcfIFS`, `Dynamics.exists_isSelfSimilarMeasure`,
  `Dynamics.exists_not_isSelfSimilarMeasure`
-/

@[expose] public section

namespace Dynamics

section SymbolicWords

open Set
open scoped NNReal

variable {Sigma X : Type*}

/-- Finite words over an alphabet `Sigma`, represented as lists `List Sigma`. -/
abbrev Word (Sigma : Type*) := List Sigma

/-- The set $\Sigma^n$ of finite words of length $n$ over an alphabet $\Sigma$. -/
def wordsOfLength (Sigma : Type*) (n : ℕ) : Set (Word Sigma) := {w : Word Sigma | w.length = n}

lemma wordsOfLength_def (Sigma : Type*) (n : ℕ) :
    wordsOfLength Sigma n = {w : Word Sigma | w.length = n} := rfl

@[simp, grind =] lemma mem_wordsOfLength_iff {n : ℕ} {w : Word Sigma} :
    w ∈ wordsOfLength Sigma n ↔ w.length = n := Iff.rfl

@[simp] lemma wordsOfLength_zero (Sigma : Type*) : wordsOfLength Sigma 0 = {[]} := by
  ext w; simp [List.length_eq_zero_iff]

lemma cons_mem_wordsOfLength_succ {n : ℕ} {i : Sigma} {w : Word Sigma} :
    i :: w ∈ wordsOfLength Sigma (n + 1) ↔ w ∈ wordsOfLength Sigma n := by simp

/-- The finite set $\Sigma^n$ of words of length $n$ over a finite alphabet $\Sigma$. -/
def wordsOfLengthFinset (Sigma : Type*) [Fintype Sigma] : ℕ → Finset (Word Sigma)
  | 0 => {[]}
  | n + 1 =>
    Finset.univ.disjiUnion
      (fun i : Sigma ↦
        (wordsOfLengthFinset Sigma n).map
          ⟨fun u ↦ i :: u, by intro _ _ h; exact (List.cons.inj h).2⟩)
      (by
        intro i _ j _ hij
        refine Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ ?_
        rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp h₂ with ⟨_, _, hcons⟩
        exact hij (List.cons.inj hcons).1.symm)

lemma wordsOfLengthFinset_zero (Sigma : Type*) [Fintype Sigma] :
    wordsOfLengthFinset Sigma 0 = {[]} := rfl

@[simp, grind =]
lemma mem_wordsOfLengthFinset_iff [Fintype Sigma] {n : ℕ} {w : Word Sigma} :
    w ∈ wordsOfLengthFinset Sigma n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLengthFinset, List.length_eq_zero_iff]
  | succ n ih =>
    rw [wordsOfLengthFinset, Finset.mem_disjiUnion]
    simp only [Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, u, hu, rfl⟩; simp [ih.mp hu]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons i u => exact ⟨i, u, ih.mpr (Nat.succ.inj hw), rfl⟩

lemma coe_wordsOfLengthFinset (Sigma : Type*) [Fintype Sigma] (n : ℕ) :
    (wordsOfLengthFinset Sigma n : Set (Word Sigma)) = wordsOfLength Sigma n := by ext w; simp

@[simp]
lemma card_wordsOfLengthFinset (Sigma : Type*) [Fintype Sigma] (n : ℕ) :
    (wordsOfLengthFinset Sigma n).card = Fintype.card Sigma ^ n := by
  induction n with
  | zero => simp [wordsOfLengthFinset]
  | succ n ih =>
    rw [wordsOfLengthFinset, Finset.card_disjiUnion]
    simp [ih, pow_succ']

/-- Truncation $[w]_n$ of a finite word $w$ to its prefix of length at most $n$. -/
def wordTruncate (w : Word Sigma) (n : ℕ) : Word Sigma := w.take n

lemma wordTruncate_def (w : Word Sigma) (n : ℕ) : wordTruncate w n = w.take n := rfl

@[simp, grind =] lemma wordTruncate_zero (w : Word Sigma) : wordTruncate w 0 = [] := rfl

@[simp, grind =] lemma length_wordTruncate (w : Word Sigma) (n : ℕ) :
    (wordTruncate w n).length = min n w.length := List.length_take

lemma wordTruncate_eq_self {w : Word Sigma} {n : ℕ} (h : w.length ≤ n) :
    wordTruncate w n = w := List.take_of_length_le h

/-- The unilateral left shift $\sigma(\omega)_n = \omega_{n + 1}$ on infinite symbolic sequences
$\mathbb{N} \to \Sigma$. -/
def seqShift (ω : ℕ → Sigma) : ℕ → Sigma := fun n ↦ ω (n + 1)

lemma seqShift_def (ω : ℕ → Sigma) : seqShift ω = fun n ↦ ω (n + 1) := rfl

@[simp, grind =] lemma seqShift_apply (ω : ℕ → Sigma) (n : ℕ) : seqShift ω n = ω (n + 1) := rfl

@[simp, grind =] lemma seqShift_iterate (k : ℕ) (ω : ℕ → Sigma) (n : ℕ) :
    seqShift^[k] ω n = ω (n + k) := by
  induction k generalizing ω with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, seqShift_apply]; congr 1

/-- The length-$n$ prefix $[\omega]_n = \omega_0 \cdots \omega_{n - 1} \in \Sigma^n$ of an infinite
sequence $\omega : \mathbb{N} \to \Sigma$. -/
def seqRestrict (ω : ℕ → Sigma) : ℕ → Word Sigma
  | 0 => []
  | n + 1 => ω 0 :: seqRestrict (seqShift ω) n

@[simp, grind =] lemma seqRestrict_zero (ω : ℕ → Sigma) : seqRestrict ω 0 = [] := rfl

@[simp, grind =] lemma seqRestrict_succ (ω : ℕ → Sigma) (n : ℕ) :
    seqRestrict ω (n + 1) = ω 0 :: seqRestrict (seqShift ω) n := rfl

@[simp, grind =] lemma length_seqRestrict (ω : ℕ → Sigma) (n : ℕ) :
    (seqRestrict ω n).length = n := by
  induction n generalizing ω with | zero => rfl | succ n ih => simp [ih]

lemma seqRestrict_mem_wordsOfLength (ω : ℕ → Sigma) (n : ℕ) :
    seqRestrict ω n ∈ wordsOfLength Sigma n := length_seqRestrict ω n

lemma seqRestrict_succ_append (ω : ℕ → Sigma) (n : ℕ) :
    seqRestrict ω (n + 1) = seqRestrict ω n ++ [ω n] := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih =>
    rw [seqRestrict_succ, ih (seqShift ω), seqRestrict_succ, List.cons_append, seqShift_apply]

lemma wordTruncate_seqRestrict {ω : ℕ → Sigma} {m n : ℕ} (hmn : m ≤ n) :
    wordTruncate (seqRestrict ω n) m = seqRestrict ω m := by
  induction m generalizing n ω with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [wordTruncate_def, seqRestrict_succ, List.take_succ_cons, ← wordTruncate_def,
        ih (Nat.succ_le_succ_iff.mp hmn), seqRestrict_succ]

/-- Prepending a symbol $a \in \Sigma$ to the front of an infinite sequence $\omega : \mathbb{N}
\to \Sigma$. -/
def seqPrepend (a : Sigma) (ω : ℕ → Sigma) : ℕ → Sigma
  | 0 => a
  | n + 1 => ω n

lemma seqPrepend_def (a : Sigma) (ω : ℕ → Sigma) :
    seqPrepend a ω = fun n ↦ match n with | 0 => a | k + 1 => ω k := rfl

@[simp, grind =] lemma seqPrepend_zero (a : Sigma) (ω : ℕ → Sigma) : seqPrepend a ω 0 = a := rfl

@[simp, grind =] lemma seqPrepend_succ (a : Sigma) (ω : ℕ → Sigma) (n : ℕ) :
    seqPrepend a ω (n + 1) = ω n := rfl

@[simp, grind =] lemma seqShift_seqPrepend (a : Sigma) (ω : ℕ → Sigma) :
    seqShift (seqPrepend a ω) = ω := rfl

@[simp, grind =] lemma seqPrepend_zero_seqShift (ω : ℕ → Sigma) :
    seqPrepend (ω 0) (seqShift ω) = ω := by funext n; cases n <;> rfl

@[simp, grind =] lemma seqRestrict_seqPrepend_succ (a : Sigma) (ω : ℕ → Sigma) (n : ℕ) :
    seqRestrict (seqPrepend a ω) (n + 1) = a :: seqRestrict ω n := rfl

/-- Prepending a finite word $w \in \Sigma^*$ to an infinite sequence $\omega : \mathbb{N} \to
\Sigma$. -/
def seqAppendWord : Word Sigma → (ℕ → Sigma) → (ℕ → Sigma)
  | [], ω => ω
  | a :: w, ω => seqPrepend a (seqAppendWord w ω)

@[simp, grind =] lemma seqAppendWord_nil (ω : ℕ → Sigma) : seqAppendWord [] ω = ω := rfl

@[simp, grind =] lemma seqAppendWord_cons (a : Sigma) (w : Word Sigma) (ω : ℕ → Sigma) :
    seqAppendWord (a :: w) ω = seqPrepend a (seqAppendWord w ω) := rfl

@[simp, grind =] lemma seqAppendWord_append (w₁ w₂ : Word Sigma) (ω : ℕ → Sigma) :
    seqAppendWord (w₁ ++ w₂) ω = seqAppendWord w₁ (seqAppendWord w₂ ω) := by
  induction w₁ with | nil => rfl | cons a w₁ ih => simp [ih]

@[simp, grind =] lemma seqShift_iterate_seqAppendWord (w : Word Sigma) (ω : ℕ → Sigma) :
    seqShift^[w.length] (seqAppendWord w ω) = ω := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons, Function.iterate_succ_apply, seqAppendWord_cons, seqShift_seqPrepend, ih]

@[simp, grind =] lemma seqRestrict_seqAppendWord (w : Word Sigma) (ω : ℕ → Sigma) :
    seqRestrict (seqAppendWord w ω) w.length = w := by
  induction w with | nil => rfl | cons a w ih => simp [ih]

lemma seqAppendWord_seqRestrict_seqShift (ω : ℕ → Sigma) (n : ℕ) :
    seqAppendWord (seqRestrict ω n) (seqShift^[n] ω) = ω := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih =>
    rw [seqRestrict_succ, seqAppendWord_cons, Function.iterate_succ_apply, ih (seqShift ω),
      seqPrepend_zero_seqShift]

/-- The composite map $F_w = F_{w_1} \circ \cdots \circ F_{w_n}$ associated with a finite word
$w \in \Sigma^*$ and an indexed family $F : \Sigma \to X \to X$ ($F_{\emptyset} = \mathrm{id}$). -/
def wordMap (F : Sigma → X → X) (w : Word Sigma) : X → X := w.foldr (fun i g ↦ F i ∘ g) id

lemma wordMap_def (F : Sigma → X → X) (w : Word Sigma) :
    wordMap F w = w.foldr (fun i g ↦ F i ∘ g) id := rfl

@[simp, grind =] lemma wordMap_nil (F : Sigma → X → X) : wordMap F [] = id := rfl

@[simp, grind =] lemma wordMap_cons (F : Sigma → X → X) (i : Sigma) (w : Word Sigma) :
    wordMap F (i :: w) = F i ∘ wordMap F w := rfl

@[simp, grind =] lemma wordMap_singleton (F : Sigma → X → X) (i : Sigma) : wordMap F [i] = F i :=
  rfl

@[simp, grind =] lemma wordMap_append (F : Sigma → X → X) (w₁ w₂ : Word Sigma) :
    wordMap F (w₁ ++ w₂) = wordMap F w₁ ∘ wordMap F w₂ := by
  induction w₁ with
  | nil => rfl
  | cons i w₁ ih => rw [List.cons_append, wordMap_cons, wordMap_cons, ih]; rfl

lemma continuous_wordMap [TopologicalSpace X] {F : Sigma → X → X}
    (hF : ∀ i : Sigma, Continuous (F i)) (w : Word Sigma) : Continuous (wordMap F w) := by
  induction w with | nil => exact continuous_id | cons i w ih => exact (hF i).comp ih

lemma lipschitzWith_wordMap [PseudoEMetricSpace X] {r : ℝ≥0} {F : Sigma → X → X}
    (hF : ∀ i : Sigma, LipschitzWith r (F i)) (w : Word Sigma) :
    LipschitzWith (r ^ w.length) (wordMap F w) := by
  induction w with
  | nil => simpa using LipschitzWith.id
  | cons i w ih => rw [List.length_cons, pow_succ', wordMap_cons]; exact (hF i).comp ih

lemma injective_wordMap {F : Sigma → X → X} (hF : ∀ i : Sigma, Function.Injective (F i))
    (w : Word Sigma) : Function.Injective (wordMap F w) := by
  induction w with | nil => exact Function.injective_id | cons i w ih => exact (hF i).comp ih

/-- The symbolic $n$-cell $K_w = F_w(K)$ determined by a finite word $w \in \Sigma^*$ and a set
$K \subseteq X$. -/
def ifsCell (F : Sigma → X → X) (K : Set X) (w : Word Sigma) : Set X := wordMap F w '' K

lemma ifsCell_def (F : Sigma → X → X) (K : Set X) (w : Word Sigma) :
    ifsCell F K w = wordMap F w '' K := rfl

@[simp, grind =] lemma ifsCell_nil (F : Sigma → X → X) (K : Set X) : ifsCell F K [] = K := by
  simp [ifsCell]

@[simp, grind =] lemma ifsCell_cons (F : Sigma → X → X) (K : Set X) (i : Sigma) (w : Word Sigma) :
    ifsCell F K (i :: w) = F i '' ifsCell F K w := by simp [ifsCell, image_comp]

@[grind =] lemma ifsCell_singleton (F : Sigma → X → X) (K : Set X) (i : Sigma) :
    ifsCell F K [i] = F i '' K := by simp [ifsCell]

lemma ifsCell_append (F : Sigma → X → X) (K : Set X) (w₁ w₂ : Word Sigma) :
    ifsCell F K (w₁ ++ w₂) = wordMap F w₁ '' ifsCell F K w₂ := by
  rw [ifsCell_def, ifsCell_def, wordMap_append, image_comp]

lemma ifsCell_subset_of_mapsTo {F : Sigma → X → X} {K : Set X}
    (hK : ∀ i : Sigma, F i '' K ⊆ K) (w : Word Sigma) : ifsCell F K w ⊆ K := by
  induction w with
  | nil => simp
  | cons i w ih => rw [ifsCell_cons]; exact (image_mono ih).trans (hK i)

lemma ifsCell_seqRestrict_antitone {F : Sigma → X → X} {K : Set X}
    (hK : ∀ i : Sigma, F i '' K ⊆ K) (ω : ℕ → Sigma) :
    Antitone (fun n : ℕ ↦ ifsCell F K (seqRestrict ω n)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [seqRestrict_succ_append, ifsCell_append, ifsCell_singleton]; exact image_mono (hK (ω n))

lemma isCompact_ifsCell [TopologicalSpace X] {F : Sigma → X → X} {K : Set X}
    (hF : ∀ i : Sigma, Continuous (F i)) (hK : IsCompact K) (w : Word Sigma) :
    IsCompact (ifsCell F K w) := hK.image (continuous_wordMap hF w)

lemma ifsCell_nonempty {F : Sigma → X → X} {K : Set X} (hK : K.Nonempty) (w : Word Sigma) :
    (ifsCell F K w).Nonempty := hK.image (wordMap F w)

/-- Diameter contraction bound $\mathrm{diam}(K_w) \le r^{|w|} \mathrm{diam}(K)$ for an IFS
hyperbolic with contraction factor $r < 1$ on a bounded set $K$. -/
theorem diam_ifsCell_le [MetricSpace X] {r : ℝ≥0} {F : Sigma → X → X}
    (hr : IsHyperbolicIFSWith r F) {K : Set X} (hK : Bornology.IsBounded K) (w : Word Sigma) :
    Metric.diam (ifsCell F K w) ≤ (r : ℝ) ^ w.length * Metric.diam K := by
  have hlip := lipschitzWith_wordMap hr.lipschitzWith w
  simpa [ifsCell, NNReal.coe_pow] using hlip.diam_image_le K hK

/-- The multiplicative word product $r_w = \prod_{k = 1}^{|w|} r_{w_k}$ in a commutative monoid
$M$ (with $r_{\emptyset} = 1$). -/
def wordProd {M : Type*} [CommMonoid M] (r : Sigma → M) (w : Word Sigma) : M := (w.map r).prod

lemma wordProd_def {M : Type*} [CommMonoid M] (r : Sigma → M) (w : Word Sigma) :
    wordProd r w = (w.map r).prod := rfl

@[simp, grind =] lemma wordProd_nil {M : Type*} [CommMonoid M] (r : Sigma → M) :
    wordProd r [] = 1 := rfl

@[simp, grind =] lemma wordProd_cons {M : Type*} [CommMonoid M] (r : Sigma → M) (i : Sigma)
    (w : Word Sigma) : wordProd r (i :: w) = r i * wordProd r w := rfl

@[grind =] lemma wordProd_singleton {M : Type*} [CommMonoid M] (r : Sigma → M) (i : Sigma) :
    wordProd r [i] = r i := by simp [wordProd]

@[simp, grind =] lemma wordProd_append {M : Type*} [CommMonoid M] (r : Sigma → M)
    (w₁ w₂ : Word Sigma) : wordProd r (w₁ ++ w₂) = wordProd r w₁ * wordProd r w₂ := by
  simp [wordProd]

lemma wordProd_const {M : Type*} [CommMonoid M] (c : M) (w : Word Sigma) :
    wordProd (fun _ : Sigma ↦ c) w = c ^ w.length := by
  induction w with | nil => simp | cons _ w ih => simp [ih, pow_succ']

lemma wordProd_pos {r : Sigma → ℝ} (hr : ∀ i : Sigma, 0 < r i) (w : Word Sigma) :
    0 < wordProd r w := by
  induction w with | nil => simp | cons i w ih => exact mul_pos (hr i) ih

lemma wordProd_nonneg {r : Sigma → ℝ} (hr : ∀ i : Sigma, 0 ≤ r i) (w : Word Sigma) :
    0 ≤ wordProd r w := by
  induction w with | nil => simp | cons i w ih => exact mul_nonneg (hr i) ih

/-- Multinomial identity over finite length-$n$ words:
$\sum_{w \in \Sigma^n} r_w = (\sum_{i \in \Sigma} r_i)^n$. -/
theorem sum_wordsOfLengthFinset_wordProd {R : Type*} [CommSemiring R] [Fintype Sigma]
    (r : Sigma → R) (n : ℕ) :
    ∑ w ∈ wordsOfLengthFinset Sigma n, wordProd r w = (∑ i : Sigma, r i) ^ n := by
  induction n with
  | zero => simp [wordsOfLengthFinset]
  | succ n ih =>
    rw [wordsOfLengthFinset, Finset.sum_disjiUnion]
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk, wordProd_cons,
      ← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ']

end SymbolicWords

section CodingMapAndPcf

open Set Filter TopologicalSpace Metric
open scoped NNReal Topology

variable {Sigma X : Type*}

/-- A map $\pi : (\mathbb{N} \to \Sigma) \to X$ is a symbolic coding map for $(F, K)$ if its range
is $K$, it intertwines prepending with branch application $\pi(i\omega) = F_i(\pi(\omega))$, and
every nested cylinder intersection $\bigcap_{n \in \mathbb{N}} F_{[\omega]_n}(K)$ equals the
singleton $\{\pi(\omega)\}$. -/
def IsCodingMap (F : Sigma → X → X) (K : Set X) (π : (ℕ → Sigma) → X) : Prop :=
  Set.range π = K ∧
    (∀ (i : Sigma) (ω : ℕ → Sigma), π (seqPrepend i ω) = F i (π ω)) ∧
    (∀ ω : ℕ → Sigma, (⋂ n : ℕ, ifsCell F K (seqRestrict ω n)) = {π ω})

lemma isCodingMap_def (F : Sigma → X → X) (K : Set X) (π : (ℕ → Sigma) → X) :
    IsCodingMap F K π = (Set.range π = K ∧
      (∀ (i : Sigma) (ω : ℕ → Sigma), π (seqPrepend i ω) = F i (π ω)) ∧
      (∀ ω : ℕ → Sigma, (⋂ n : ℕ, ifsCell F K (seqRestrict ω n)) = {π ω})) := rfl

@[simp, grind =] lemma isCodingMap_iff {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X} :
    IsCodingMap F K π ↔ Set.range π = K ∧
      (∀ (i : Sigma) (ω : ℕ → Sigma), π (seqPrepend i ω) = F i (π ω)) ∧
      (∀ ω : ℕ → Sigma, (⋂ n : ℕ, ifsCell F K (seqRestrict ω n)) = {π ω}) := Iff.rfl

lemma IsCodingMap.range_eq {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    (hπ : IsCodingMap F K π) : Set.range π = K := hπ.1

lemma IsCodingMap.map_seqPrepend {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    (hπ : IsCodingMap F K π) (i : Sigma) (ω : ℕ → Sigma) :
    π (seqPrepend i ω) = F i (π ω) := hπ.2.1 i ω

lemma IsCodingMap.iInter_ifsCell_eq {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    (hπ : IsCodingMap F K π) (ω : ℕ → Sigma) :
    (⋂ n : ℕ, ifsCell F K (seqRestrict ω n)) = {π ω} := hπ.2.2 ω

lemma IsCodingMap.mem_attractor {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    (hπ : IsCodingMap F K π) (ω : ℕ → Sigma) : π ω ∈ K := hπ.range_eq ▸ mem_range_self ω

lemma IsCodingMap.map_seqAppendWord {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    (hπ : IsCodingMap F K π) (w : Word Sigma) (ω : ℕ → Sigma) :
    π (seqAppendWord w ω) = wordMap F w (π ω) := by
  induction w with | nil => rfl | cons i w ih => simp [hπ.map_seqPrepend, ih]

lemma IsCodingMap.mem_ifsCell_seqRestrict {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    (hπ : IsCodingMap F K π) (ω : ℕ → Sigma) (n : ℕ) :
    π ω ∈ ifsCell F K (seqRestrict ω n) := by
  have hmem : π ω ∈ ⋂ k : ℕ, ifsCell F K (seqRestrict ω k) := by
    rw [hπ.iInter_ifsCell_eq ω]; exact mem_singleton _
  exact mem_iInter.mp hmem n

/-- Any symbolic coding map forces self-similarity $K = \bigcup_{i \in \Sigma} F_i(K)$. -/
theorem IsCodingMap.attractor_eq_iUnion {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    (hπ : IsCodingMap F K π) : K = ⋃ i : Sigma, F i '' K := by
  ext x; simp only [mem_iUnion, mem_image]
  constructor
  · intro hx; rw [← hπ.range_eq] at hx; rcases hx with ⟨ω, rfl⟩
    refine ⟨ω 0, π (seqShift ω), hπ.mem_attractor _, ?_⟩
    rw [← hπ.map_seqPrepend, seqPrepend_zero_seqShift]
  · rintro ⟨i, y, hy, rfl⟩; rw [← hπ.range_eq] at hy; rcases hy with ⟨ω, rfl⟩
    rw [← hπ.map_seqPrepend]; exact hπ.mem_attractor _

lemma IsCodingMap.image_subset {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    (hπ : IsCodingMap F K π) (i : Sigma) : F i '' K ⊆ K :=
  (subset_iUnion (fun j ↦ F j '' K) i).trans hπ.attractor_eq_iUnion.symm.subset

/-- Uniqueness of the symbolic coding map for a given IFS $(F, K)$. -/
theorem IsCodingMap.eq_of_isCodingMap {F : Sigma → X → X} {K : Set X} {π₁ π₂ : (ℕ → Sigma) → X}
    (h₁ : IsCodingMap F K π₁) (h₂ : IsCodingMap F K π₂) : π₁ = π₂ := by
  funext ω
  exact singleton_eq_singleton_iff.mp ((h₁.iInter_ifsCell_eq ω).symm.trans (h₂.iInter_ifsCell_eq ω))

/-- Existence and uniqueness of the symbolic coding map $\pi : (\mathbb{N} \to \Sigma) \to K$ for
a finite nonempty hyperbolic IFS on a nonempty complete metric space. -/
theorem existsUnique_codingMap [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite Sigma] [Nonempty Sigma] {r : ℝ≥0} {F : Sigma → X → X}
    (hr : IsHyperbolicIFSWith r F) :
    ∃! π : (ℕ → Sigma) → X, IsCodingMap F (hr.attractor : Set X) π := by
  set K : Set X := (hr.attractor : Set X)
  have hK_ne : K.Nonempty := hr.attractor.nonempty
  have hK_comp : IsCompact K := hr.attractor.isCompact
  have hK_bdd : Bornology.IsBounded K := hK_comp.isBounded
  have hK_fix : (⋃ i : Sigma, F i '' K) = K := by simp [K]
  have hK_sub : ∀ i : Sigma, F i '' K ⊆ K :=
    fun i ↦ (subset_iUnion (fun j ↦ F j '' K) i).trans hK_fix.subset
  have hne_iInter : ∀ ω : ℕ → Sigma, (⋂ n : ℕ, ifsCell F K (seqRestrict ω n)).Nonempty :=
    fun ω ↦ IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ ifsCell F K (seqRestrict ω n))
      (fun n ↦ ifsCell_seqRestrict_antitone hK_sub ω (Nat.le_succ n))
      (fun n ↦ ifsCell_nonempty hK_ne _)
      (isCompact_ifsCell hr.continuous hK_comp _)
      (fun n ↦ (isCompact_ifsCell hr.continuous hK_comp _).isClosed)
  have hsubsing : ∀ ω : ℕ → Sigma, (⋂ n : ℕ, ifsCell F K (seqRestrict ω n)).Subsingleton := by
    intro ω x hx y hy
    have hdist0 : dist x y ≤ 0 := by
      have htend : Tendsto (fun n : ℕ ↦ (r : ℝ) ^ n * Metric.diam K) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
          (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const (Metric.diam K)
      refine ge_of_tendsto' htend fun n ↦ ?_
      calc dist x y
          ≤ Metric.diam (ifsCell F K (seqRestrict ω n)) :=
            Metric.dist_le_diam_of_mem (isCompact_ifsCell hr.continuous hK_comp _).isBounded
              (mem_iInter.mp hx n) (mem_iInter.mp hy n)
        _ ≤ (r : ℝ) ^ (seqRestrict ω n).length * Metric.diam K := diam_ifsCell_le hr hK_bdd _
        _ = (r : ℝ) ^ n * Metric.diam K := by rw [length_seqRestrict]
    exact dist_le_zero.mp hdist0
  let π : (ℕ → Sigma) → X := fun ω ↦ (hne_iInter ω).choose
  have hπ_iInter : ∀ ω : ℕ → Sigma, (⋂ n : ℕ, ifsCell F K (seqRestrict ω n)) = {π ω} :=
    fun ω ↦ Set.Subsingleton.eq_singleton_of_mem (hsubsing ω) (hne_iInter ω).choose_spec
  have hπ_mem : ∀ ω : ℕ → Sigma, π ω ∈ K := fun ω ↦ by
    simpa using mem_iInter.mp (hne_iInter ω).choose_spec 0
  have hπ_prep : ∀ (i : Sigma) (ω : ℕ → Sigma), π (seqPrepend i ω) = F i (π ω) := by
    intro i ω
    have hmem : F i (π ω) ∈ ⋂ n : ℕ, ifsCell F K (seqRestrict (seqPrepend i ω) n) := by
      refine mem_iInter.mpr fun n ↦ ?_
      cases n with
      | zero => rw [seqRestrict_zero, ifsCell_nil]; exact hK_sub i ⟨π ω, hπ_mem ω, rfl⟩
      | succ n =>
        rw [seqRestrict_seqPrepend_succ, ifsCell_cons]
        exact mem_image_of_mem (F i) (mem_iInter.mp (hne_iInter ω).choose_spec n)
    rw [hπ_iInter (seqPrepend i ω)] at hmem
    exact (mem_singleton_iff.mp hmem).symm
  have hπ_range : Set.range π = K := by
    refine Subset.antisymm (range_subset_iff.mpr hπ_mem) fun x hx ↦ ?_
    have hstep : ∀ y : K, ∃ p : Sigma × K, F p.1 p.2 = y := by
      rintro ⟨y, hy⟩
      rcases mem_iUnion.mp (hK_fix.symm ▸ hy) with ⟨i, z, hz, hzy⟩
      exact ⟨(i, ⟨z, hz⟩), hzy⟩
    choose step hstep_eq using hstep
    let states : ℕ → K := fun n ↦ (fun y ↦ (step y).2)^[n] ⟨x, hx⟩
    let ω : ℕ → Sigma := fun n ↦ (step (states n)).1
    have hiter : ∀ n : ℕ, x = wordMap F (seqRestrict ω n) (states n) := fun n ↦ by
      induction n with
      | zero => simp [states]
      | succ n ih =>
        rw [seqRestrict_succ_append, wordMap_append, Function.comp_apply, wordMap_singleton]
        have hst : F (ω n) (states (n + 1)) = (states n : X) := by
          rw [show states (n + 1) = (step (states n)).2 from
            Function.iterate_succ_apply' (fun y ↦ (step y).2) n ⟨x, hx⟩]
          exact hstep_eq (states n)
        rw [hst, ← ih]
    have hx_iInter : x ∈ ⋂ n : ℕ, ifsCell F K (seqRestrict ω n) :=
      mem_iInter.mpr fun n ↦ ⟨(states n : X), (states n).property, (hiter n).symm⟩
    rw [hπ_iInter ω] at hx_iInter
    exact ⟨ω, (mem_singleton_iff.mp hx_iInter).symm⟩
  exact ⟨π, ⟨hπ_range, hπ_prep, hπ_iInter⟩,
    fun π' hπ' ↦ hπ'.eq_of_isCodingMap ⟨hπ_range, hπ_prep, hπ_iInter⟩⟩

/-- The overlap set $\bigcup_{i \ne j} (F_i(K) \cap F_j(K))$ of an IFS $(F, K)$. -/
def criticalOverlap (F : Sigma → X → X) (K : Set X) : Set X :=
  ⋃ (i : Sigma) (j : Sigma) (_ : i ≠ j), F i '' K ∩ F j '' K

lemma criticalOverlap_def (F : Sigma → X → X) (K : Set X) :
    criticalOverlap F K = ⋃ (i : Sigma) (j : Sigma) (_ : i ≠ j), F i '' K ∩ F j '' K := rfl

@[simp, grind =] lemma mem_criticalOverlap_iff {F : Sigma → X → X} {K : Set X} {x : X} :
    x ∈ criticalOverlap F K ↔ ∃ i j : Sigma, i ≠ j ∧ x ∈ F i '' K ∧ x ∈ F j '' K := by
  simp only [criticalOverlap, mem_iUnion, mem_inter_iff, exists_prop]

/-- Kigami's critical set $\mathcal{C} = \pi^{-1}(\bigcup_{i \ne j} (F_i(K) \cap F_j(K)))$. -/
def criticalSet (F : Sigma → X → X) (K : Set X) (π : (ℕ → Sigma) → X) : Set (ℕ → Sigma) :=
  π ⁻¹' criticalOverlap F K

lemma criticalSet_def (F : Sigma → X → X) (K : Set X) (π : (ℕ → Sigma) → X) :
    criticalSet F K π = π ⁻¹' criticalOverlap F K := rfl

@[simp, grind =] lemma mem_criticalSet_iff {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    {ω : ℕ → Sigma} : ω ∈ criticalSet F K π ↔ π ω ∈ criticalOverlap F K := Iff.rfl

/-- Kigami's post-critical set $\mathcal{P} = \bigcup_{m \ge 1} \sigma^m(\mathcal{C})$. -/
def postCriticalSet (F : Sigma → X → X) (K : Set X) (π : (ℕ → Sigma) → X) : Set (ℕ → Sigma) :=
  ⋃ m : ℕ, seqShift^[m + 1] '' criticalSet F K π

lemma postCriticalSet_def (F : Sigma → X → X) (K : Set X) (π : (ℕ → Sigma) → X) :
    postCriticalSet F K π = ⋃ m : ℕ, seqShift^[m + 1] '' criticalSet F K π := rfl

@[simp, grind =] lemma mem_postCriticalSet_iff {F : Sigma → X → X} {K : Set X}
    {π : (ℕ → Sigma) → X} {ω : ℕ → Sigma} :
    ω ∈ postCriticalSet F K π ↔
      ∃ (m : ℕ) (τ : ℕ → Sigma), τ ∈ criticalSet F K π ∧ seqShift^[m + 1] τ = ω := by
  simp [postCriticalSet]

lemma seqShift_mem_postCriticalSet {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    {ω : ℕ → Sigma} (hω : ω ∈ postCriticalSet F K π) : seqShift ω ∈ postCriticalSet F K π := by
  rcases mem_postCriticalSet_iff.mp hω with ⟨m, τ, hτ, rfl⟩
  exact mem_postCriticalSet_iff.mpr ⟨m + 1, τ, hτ, by rw [Function.iterate_succ_apply']⟩

/-- The symbolic boundary $V_0 = \pi(\mathcal{P})$ of $(F, K, \pi)$. -/
def ifsBoundary (F : Sigma → X → X) (K : Set X) (π : (ℕ → Sigma) → X) : Set X :=
  π '' postCriticalSet F K π

lemma ifsBoundary_def (F : Sigma → X → X) (K : Set X) (π : (ℕ → Sigma) → X) :
    ifsBoundary F K π = π '' postCriticalSet F K π := rfl

@[simp, grind =] lemma mem_ifsBoundary_iff {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    {x : X} : x ∈ ifsBoundary F K π ↔ ∃ ω ∈ postCriticalSet F K π, π ω = x := Iff.rfl

lemma ifsBoundary_subset {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    (hπ : IsCodingMap F K π) : ifsBoundary F K π ⊆ K := by
  rintro _ ⟨ω, _, rfl⟩; exact hπ.mem_attractor ω

/-- The level-$n$ vertex set $V_n$, defined recursively by $V_0 = \pi(\mathcal{P})$ and
$V_{n + 1} = \bigcup_{i \in \Sigma} F_i(V_n)$. -/
def ifsVertexSet (F : Sigma → X → X) (K : Set X) (π : (ℕ → Sigma) → X) : ℕ → Set X
  | 0 => ifsBoundary F K π
  | n + 1 => ⋃ i : Sigma, F i '' ifsVertexSet F K π n

@[simp, grind =] lemma ifsVertexSet_zero (F : Sigma → X → X) (K : Set X) (π : (ℕ → Sigma) → X) :
    ifsVertexSet F K π 0 = ifsBoundary F K π := rfl

@[simp, grind =] lemma ifsVertexSet_succ (F : Sigma → X → X) (K : Set X) (π : (ℕ → Sigma) → X)
    (n : ℕ) : ifsVertexSet F K π (n + 1) = ⋃ i : Sigma, F i '' ifsVertexSet F K π n := rfl

lemma ifsVertexSet_subset {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    (hπ : IsCodingMap F K π) (n : ℕ) : ifsVertexSet F K π n ⊆ K := by
  induction n with
  | zero => exact ifsBoundary_subset hπ
  | succ n ih =>
    rw [ifsVertexSet_succ]
    exact iUnion_subset fun i ↦ (image_mono ih).trans (hπ.image_subset i)

/-- The union $V_* = \bigcup_{n \ge 0} V_n$ of all finite-level vertices. -/
def allVertices (F : Sigma → X → X) (K : Set X) (π : (ℕ → Sigma) → X) : Set X :=
  ⋃ n : ℕ, ifsVertexSet F K π n

lemma allVertices_def (F : Sigma → X → X) (K : Set X) (π : (ℕ → Sigma) → X) :
    allVertices F K π = ⋃ n : ℕ, ifsVertexSet F K π n := rfl

@[simp, grind =] lemma mem_allVertices_iff {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    {x : X} : x ∈ allVertices F K π ↔ ∃ n : ℕ, x ∈ ifsVertexSet F K π n := by simp [allVertices]

lemma allVertices_subset {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    (hπ : IsCodingMap F K π) : allVertices F K π ⊆ K :=
  iUnion_subset fun n ↦ ifsVertexSet_subset hπ n

/-- The level-$n$ cell neighborhood $K_{n, x} = \bigcup_{|w| = n,\, x \in K_w} K_w$ of a point
$x \in X$. -/
def pointNbhd (F : Sigma → X → X) (K : Set X) (n : ℕ) (x : X) : Set X :=
  ⋃ (w ∈ wordsOfLength Sigma n) (_ : x ∈ ifsCell F K w), ifsCell F K w

lemma pointNbhd_def (F : Sigma → X → X) (K : Set X) (n : ℕ) (x : X) :
    pointNbhd F K n x = ⋃ (w ∈ wordsOfLength Sigma n) (_ : x ∈ ifsCell F K w), ifsCell F K w :=
  rfl

@[simp, grind =] lemma mem_pointNbhd_iff {F : Sigma → X → X} {K : Set X} {n : ℕ} {x y : X} :
    y ∈ pointNbhd F K n x ↔
      ∃ w : Word Sigma, w.length = n ∧ x ∈ ifsCell F K w ∧ y ∈ ifsCell F K w := by
  simp only [pointNbhd, mem_iUnion, mem_wordsOfLength_iff, exists_prop]

/-- An IFS $F : \Sigma \to X \to X$ is injective if every branch map $F_i$ is injective. -/
def IsInjectiveIFS (F : Sigma → X → X) : Prop := ∀ i : Sigma, Function.Injective (F i)

lemma isInjectiveIFS_def (F : Sigma → X → X) :
    IsInjectiveIFS F = ∀ i : Sigma, Function.Injective (F i) := rfl

@[simp, grind =] lemma isInjectiveIFS_iff {F : Sigma → X → X} :
    IsInjectiveIFS F ↔ ∀ i : Sigma, Function.Injective (F i) := Iff.rfl

/-- An unbundled post-critically finite (p.c.f.) self-similar structure with contraction factor
$r < 1$: $F$ is hyperbolic with factor $r$, every branch $F_i$ is injective, $\pi$ is a symbolic
coding map onto $K$, and the post-critical set $\mathcal{P}$ is finite. -/
def IsPcfIFS [PseudoEMetricSpace X] (r : ℝ≥0) (F : Sigma → X → X) (K : Set X)
    (π : (ℕ → Sigma) → X) : Prop :=
  IsHyperbolicIFSWith r F ∧ IsInjectiveIFS F ∧ IsCodingMap F K π ∧ (postCriticalSet F K π).Finite

lemma isPcfIFS_def [PseudoEMetricSpace X] (r : ℝ≥0) (F : Sigma → X → X) (K : Set X)
    (π : (ℕ → Sigma) → X) :
    IsPcfIFS r F K π = (IsHyperbolicIFSWith r F ∧ IsInjectiveIFS F ∧ IsCodingMap F K π ∧
      (postCriticalSet F K π).Finite) := rfl

@[simp, grind =] lemma isPcfIFS_iff [PseudoEMetricSpace X] {r : ℝ≥0} {F : Sigma → X → X}
    {K : Set X} {π : (ℕ → Sigma) → X} :
    IsPcfIFS r F K π ↔ IsHyperbolicIFSWith r F ∧ IsInjectiveIFS F ∧ IsCodingMap F K π ∧
      (postCriticalSet F K π).Finite := Iff.rfl

lemma IsPcfIFS.isHyperbolicIFSWith [PseudoEMetricSpace X] {r : ℝ≥0} {F : Sigma → X → X} {K : Set X}
    {π : (ℕ → Sigma) → X} (h : IsPcfIFS r F K π) : IsHyperbolicIFSWith r F := h.1

lemma IsPcfIFS.isInjectiveIFS [PseudoEMetricSpace X] {r : ℝ≥0} {F : Sigma → X → X} {K : Set X}
    {π : (ℕ → Sigma) → X} (h : IsPcfIFS r F K π) : IsInjectiveIFS F := h.2.1

lemma IsPcfIFS.isCodingMap [PseudoEMetricSpace X] {r : ℝ≥0} {F : Sigma → X → X} {K : Set X}
    {π : (ℕ → Sigma) → X} (h : IsPcfIFS r F K π) : IsCodingMap F K π := h.2.2.1

lemma IsPcfIFS.finite_postCriticalSet [PseudoEMetricSpace X] {r : ℝ≥0} {F : Sigma → X → X}
    {K : Set X} {π : (ℕ → Sigma) → X} (h : IsPcfIFS r F K π) :
    (postCriticalSet F K π).Finite := h.2.2.2

lemma IsPcfIFS.finite_ifsBoundary [PseudoEMetricSpace X] {r : ℝ≥0} {F : Sigma → X → X} {K : Set X}
    {π : (ℕ → Sigma) → X} (h : IsPcfIFS r F K π) : (ifsBoundary F K π).Finite :=
  h.finite_postCriticalSet.image π

/-- Every level-$n$ vertex set $V_n$ equals the union of boundary images $\bigcup_{|w| = n}
F_w(V_0)$. -/
theorem ifsVertexSet_eq_iUnion_ifsBoundary (F : Sigma → X → X) (K : Set X) (π : (ℕ → Sigma) → X)
    (n : ℕ) :
    ifsVertexSet F K π n = ⋃ w ∈ wordsOfLength Sigma n, wordMap F w '' ifsBoundary F K π := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ifsVertexSet_succ, ih]; ext x; simp only [mem_iUnion, mem_image, mem_wordsOfLength_iff]
    constructor
    · rintro ⟨i, _, ⟨w, hw, y, hy, rfl⟩, rfl⟩; exact ⟨i :: w, by simp [hw], y, hy, rfl⟩
    · rintro ⟨w, hw, y, hy, rfl⟩
      cases w with
      | nil => simp at hw
      | cons i u => exact ⟨i, wordMap F u y, ⟨u, Nat.succ.inj hw, y, hy, rfl⟩, rfl⟩

lemma IsPcfIFS.finite_ifsVertexSet [PseudoEMetricSpace X] [Finite Sigma] {r : ℝ≥0}
    {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X} (h : IsPcfIFS r F K π) (n : ℕ) :
    (ifsVertexSet F K π n).Finite := by
  induction n with
  | zero => exact h.finite_ifsBoundary
  | succ n ih => rw [ifsVertexSet_succ]; exact finite_iUnion fun i ↦ ih.image (F i)

/-- For any self-similar set $K = \bigcup_{i \in \Sigma} F_i(K)$ and level $n \in \mathbb{N}$,
$K$ decomposes into $n$-cells as $K = \bigcup_{|w| = n} K_w$. -/
theorem attractor_eq_iUnion_ifsCell {F : Sigma → X → X} {K : Set X}
    (hK : K = ⋃ i : Sigma, F i '' K) (n : ℕ) :
    K = ⋃ w ∈ wordsOfLength Sigma n, ifsCell F K w := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext x; simp only [mem_iUnion, mem_wordsOfLength_iff]
    constructor
    · intro hx
      rcases mem_iUnion.mp (hK ▸ hx) with ⟨i, y, hy, rfl⟩
      rcases mem_iUnion₂.mp (ih ▸ hy) with ⟨w, hw, hyw⟩
      exact ⟨i :: w, by simp [mem_wordsOfLength_iff.mp hw],
        by rw [ifsCell_cons]; exact mem_image_of_mem (F i) hyw⟩
    · rintro ⟨w, hw, hxw⟩
      cases w with
      | nil => simp at hw
      | cons i u =>
        rw [ifsCell_cons] at hxw; rcases hxw with ⟨y, hy, rfl⟩
        have hyK : y ∈ K := ih.symm ▸ mem_iUnion₂.mpr ⟨u, Nat.succ.inj hw, hy⟩
        exact hK.symm ▸ mem_iUnion.mpr ⟨i, y, hyK, rfl⟩

/-- Every branch map preserves the total vertex set $V_*$: $F_i(V_*) \subseteq V_*$. -/
theorem image_allVertices_subset (F : Sigma → X → X) (K : Set X) (π : (ℕ → Sigma) → X)
    (i : Sigma) : F i '' allVertices F K π ⊆ allVertices F K π := by
  rintro _ ⟨x, hx, rfl⟩
  rcases mem_allVertices_iff.mp hx with ⟨n, hxn⟩
  exact mem_allVertices_iff.mpr ⟨n + 1, mem_iUnion.mpr ⟨i, x, hxn, rfl⟩⟩

/-- If $V_0 \subseteq V_1$, then the vertex hierarchy $(V_n)_{n \in \mathbb{N}}$ is monotone
increasing. -/
theorem monotone_ifsVertexSet_of_boundary_subset {F : Sigma → X → X} {K : Set X}
    {π : (ℕ → Sigma) → X} (h01 : ifsBoundary F K π ⊆ ifsVertexSet F K π 1) :
    Monotone (ifsVertexSet F K π) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => exact h01
  | succ n ih => rw [ifsVertexSet_succ, ifsVertexSet_succ]; exact iUnion_mono fun _ ↦ image_mono ih

/-- Under any symbolic coding map, $V_0 \subseteq V_1$. -/
theorem ifsBoundary_subset_ifsVertexSet_one {F : Sigma → X → X} {K : Set X}
    {π : (ℕ → Sigma) → X} (hπ : IsCodingMap F K π) :
    ifsBoundary F K π ⊆ ifsVertexSet F K π 1 := by
  rintro _ ⟨ω, hω, rfl⟩
  rw [ifsVertexSet_succ]
  refine mem_iUnion.mpr
    ⟨ω 0, π (seqShift ω), ⟨seqShift ω, seqShift_mem_postCriticalSet hω, rfl⟩, ?_⟩
  rw [← hπ.map_seqPrepend, seqPrepend_zero_seqShift]

/-- Under any symbolic coding map, the vertex sets $(V_n)_{n \in \mathbb{N}}$ form an increasing
sequence. -/
theorem monotone_ifsVertexSet {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    (hπ : IsCodingMap F K π) : Monotone (ifsVertexSet F K π) :=
  monotone_ifsVertexSet_of_boundary_subset (ifsBoundary_subset_ifsVertexSet_one hπ)

/-- If $K$ is preconnected, $\Sigma$ is finite and nontrivial, and each $1$-cell $F_i(K)$ is closed,
then the symbolic boundary $V_0 = \pi(\mathcal{P})$ is nonempty. -/
theorem ifsBoundary_nonempty_of_isPreconnected [TopologicalSpace X] [Finite Sigma]
    [Nontrivial Sigma] {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    (hπ : IsCodingMap F K π) (hclosed : ∀ i : Sigma, IsClosed (F i '' K))
    (hconn : IsPreconnected K) : (ifsBoundary F K π).Nonempty := by
  rcases exists_pair_ne Sigma with ⟨i₀, i₁, hne⟩
  have hx₀ : π (fun _ ↦ i₀) ∈ K := hπ.mem_attractor _
  set x₀ := π (fun _ ↦ i₀)
  let U : Set X := F i₀ '' K
  let V : Set X := ⋃ (j : Sigma) (_ : j ≠ i₀), F j '' K
  have hU_closed : IsClosed U := hclosed i₀
  have hV_closed : IsClosed V :=
    isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ hclosed j
  have hcover : K ⊆ U ∪ V := fun x hx ↦ by
    rcases mem_iUnion.mp (hπ.attractor_eq_iUnion ▸ hx) with ⟨j, hj⟩
    by_cases hji : j = i₀
    · subst hji; exact Or.inl hj
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, hji, hj⟩)
  have hKU : (K ∩ U).Nonempty := ⟨F i₀ x₀, hπ.image_subset i₀ ⟨x₀, hx₀, rfl⟩, ⟨x₀, hx₀, rfl⟩⟩
  have hKV : (K ∩ V).Nonempty :=
    ⟨F i₁ x₀, hπ.image_subset i₁ ⟨x₀, hx₀, rfl⟩, mem_iUnion₂.mpr ⟨i₁, hne.symm, ⟨x₀, hx₀, rfl⟩⟩⟩
  rcases isPreconnected_closed_iff.mp hconn U V hU_closed hV_closed hcover hKU hKV with
    ⟨y, hyK, hyU, hyV⟩
  rcases mem_iUnion₂.mp hyV with ⟨j, hji, hyj⟩
  have hy_crit : y ∈ criticalOverlap F K := mem_criticalOverlap_iff.mpr ⟨i₀, j, hji.symm, hyU, hyj⟩
  rw [← hπ.range_eq] at hyK; rcases hyK with ⟨τ, rfl⟩
  exact ⟨π (seqShift τ), seqShift τ, mem_postCriticalSet_iff.mpr ⟨0, τ, hy_crit, rfl⟩, rfl⟩

/-- Kigami's cell intersection formula: for an injective IFS with coding map $\pi$ and any two
distinct words $w_1 \ne w_2$ of the same length,
$K_{w_1} \cap K_{w_2} = F_{w_1}(V_0) \cap F_{w_2}(V_0)$. -/
theorem ifsCell_inter_ifsCell_eq_of_ne {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    (hπ : IsCodingMap F K π) (hinj : IsInjectiveIFS F)
    {w₁ w₂ : Word Sigma} (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    ifsCell F K w₁ ∩ ifsCell F K w₂ =
      wordMap F w₁ '' ifsBoundary F K π ∩ wordMap F w₂ '' ifsBoundary F K π := by
  refine Subset.antisymm ?_
    (inter_subset_inter (image_mono (ifsBoundary_subset hπ)) (image_mono (ifsBoundary_subset hπ)))
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with | nil => exact (hne rfl).elim | cons _ _ => simp at hlen
  | cons a u₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons b u₂ =>
      have hulen : u₁.length = u₂.length := Nat.succ.inj hlen
      by_cases hab : a = b
      · subst hab
        rintro x ⟨hx₁, hx₂⟩
        rw [ifsCell_cons] at hx₁ hx₂
        rcases hx₁ with ⟨z₁, hz₁, rfl⟩; rcases hx₂ with ⟨z₂, hz₂, hz_eq⟩
        have hz12 : z₂ = z₁ := hinj a hz_eq; subst hz12
        have hmem := ih hulen (fun h ↦ hne (congr_arg (a :: ·) h)) ⟨hz₁, hz₂⟩
        rw [wordMap_cons, wordMap_cons, image_comp, image_comp]
        exact ⟨mem_image_of_mem (F a) hmem.1, mem_image_of_mem (F a) hmem.2⟩
      · rintro x ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, hy_eq⟩⟩
        rw [← hπ.range_eq] at hy₁ hy₂; rcases hy₁ with ⟨ω₁, rfl⟩; rcases hy₂ with ⟨ω₂, rfl⟩
        let τ₁ := seqAppendWord (a :: u₁) ω₁
        let τ₂ := seqAppendWord (b :: u₂) ω₂
        have hτ₁ : π τ₁ = wordMap F (a :: u₁) (π ω₁) := hπ.map_seqAppendWord (a :: u₁) ω₁
        have hτ₂ : π τ₂ = wordMap F (a :: u₁) (π ω₁) :=
          (hπ.map_seqAppendWord (b :: u₂) ω₂).trans hy_eq
        have hx_crit : wordMap F (a :: u₁) (π ω₁) ∈ criticalOverlap F K := by
          refine mem_criticalOverlap_iff.mpr ⟨a, b, hab, ?_, ?_⟩
          · rw [wordMap_cons, Function.comp_apply]
            exact ⟨wordMap F u₁ (π ω₁),
              ifsCell_subset_of_mapsTo hπ.image_subset u₁ ⟨π ω₁, hπ.mem_attractor _, rfl⟩, rfl⟩
          · rw [← hy_eq, wordMap_cons, Function.comp_apply]
            exact ⟨wordMap F u₂ (π ω₂),
              ifsCell_subset_of_mapsTo hπ.image_subset u₂ ⟨π ω₂, hπ.mem_attractor _, rfl⟩, rfl⟩
        have hω₁ : ω₁ ∈ postCriticalSet F K π :=
          mem_postCriticalSet_iff.mpr ⟨u₁.length, τ₁,
            by rw [mem_criticalSet_iff, hτ₁]; exact hx_crit, by simp [τ₁]⟩
        have hω₂ : ω₂ ∈ postCriticalSet F K π :=
          mem_postCriticalSet_iff.mpr ⟨u₂.length, τ₂,
            by rw [mem_criticalSet_iff, hτ₂]; exact hx_crit, by simp [τ₂]⟩
        exact ⟨⟨π ω₁, ⟨ω₁, hω₁, rfl⟩, rfl⟩, ⟨π ω₂, ⟨ω₂, hω₂, rfl⟩, hy_eq⟩⟩

/-- Distinct equal-length cells intersect inside the corresponding vertex set $V_{|w_1|}$. -/
theorem ifsCell_inter_ifsCell_subset_ifsVertexSet {F : Sigma → X → X} {K : Set X}
    {π : (ℕ → Sigma) → X} (hπ : IsCodingMap F K π) (hinj : IsInjectiveIFS F)
    {w₁ w₂ : Word Sigma} (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    ifsCell F K w₁ ∩ ifsCell F K w₂ ⊆ ifsVertexSet F K π w₁.length := by
  rw [ifsCell_inter_ifsCell_eq_of_ne hπ hinj hlen hne, ifsVertexSet_eq_iUnion_ifsBoundary]
  exact inter_subset_left.trans
    (subset_biUnion_of_mem (u := fun w ↦ wordMap F w '' ifsBoundary F K π)
      (mem_wordsOfLength_iff.mpr rfl))

/-- Every point $x \in K \setminus V_1$ lies in $F_k(K \setminus V_0)$ for a unique symbol
$k \in \Sigma$. -/
theorem existsUnique_mem_ifsCell_of_notMem_ifsVertexSet_one {F : Sigma → X → X} {K : Set X}
    {π : (ℕ → Sigma) → X} (hπ : IsCodingMap F K π) (hinj : IsInjectiveIFS F)
    {x : X} (hxK : x ∈ K) (hxV1 : x ∉ ifsVertexSet F K π 1) :
    ∃! k : Sigma, x ∈ F k '' (K \ ifsBoundary F K π) := by
  rcases mem_iUnion.mp (hπ.attractor_eq_iUnion ▸ hxK) with ⟨k, y, hyK, rfl⟩
  have hyV0 : y ∉ ifsBoundary F K π := fun hy ↦
    hxV1 (by rw [ifsVertexSet_succ]; exact mem_iUnion.mpr ⟨k, y, hy, rfl⟩)
  refine ⟨k, ⟨y, ⟨hyK, hyV0⟩, rfl⟩, fun j ⟨z, ⟨hzK, _⟩, hzj⟩ ↦ ?_⟩
  by_contra hjk
  have hinter : F k y ∈ ifsCell F K [k] ∩ ifsCell F K [j] := by
    rw [ifsCell_singleton, ifsCell_singleton]; exact ⟨⟨y, hyK, rfl⟩, ⟨z, hzK, hzj⟩⟩
  exact hxV1 (ifsCell_inter_ifsCell_subset_ifsVertexSet hπ hinj (w₁ := [k]) (w₂ := [j]) rfl
    (fun h ↦ hjk (List.cons.inj h).1.symm) hinter)

/-- The relative topological boundary $(\overline{\Omega} \cap K) \setminus \Omega$ of a subset
$\Omega \subseteq K$ inside $K$. -/
def relBoundary [TopologicalSpace X] (K Ω : Set X) : Set X := (closure Ω ∩ K) \ Ω

lemma relBoundary_def [TopologicalSpace X] (K Ω : Set X) :
    relBoundary K Ω = (closure Ω ∩ K) \ Ω := rfl

@[simp, grind =] lemma mem_relBoundary_iff [TopologicalSpace X] {K Ω : Set X} {x : X} :
    x ∈ relBoundary K Ω ↔ x ∈ closure Ω ∧ x ∈ K ∧ x ∉ Ω := by simp [relBoundary, and_assoc]

lemma relBoundary_subset [TopologicalSpace X] (K Ω : Set X) : relBoundary K Ω ⊆ K :=
  fun _ hx ↦ hx.1.2

lemma isClosed_relBoundary [TopologicalSpace X] {K Ω : Set X} (hK : IsClosed K)
    (hΩ : ∃ U : Set X, IsOpen U ∧ Ω = U ∩ K) : IsClosed (relBoundary K Ω) := by
  rcases hΩ with ⟨U, hU, rfl⟩
  have heq : relBoundary K (U ∩ K) = (closure (U ∩ K) ∩ K) ∩ Uᶜ := by
    ext x; simp [relBoundary]; tauto
  rw [heq]; exact (isClosed_closure.inter hK).inter hU.isClosed_compl

/-- Connectedness dichotomy for relative boundaries: if $S \subseteq K$ is preconnected,
$\Omega \subseteq K$ is relatively open in $K$, and $\Omega \cap S \ne \emptyset$, then either
$S \subseteq \Omega$ or $\partial_K \Omega \cap S \ne \emptyset$. -/
theorem subset_or_relBoundary_inter_nonempty_of_isPreconnected [TopologicalSpace X]
    {K Ω S : Set X} (hSK : S ⊆ K) (hΩ_open : ∃ U : Set X, IsOpen U ∧ Ω = U ∩ K)
    (hS_conn : IsPreconnected S) (hinter : (Ω ∩ S).Nonempty) :
    S ⊆ Ω ∨ (relBoundary K Ω ∩ S).Nonempty := by
  by_cases hsub : S ⊆ Ω
  · exact Or.inl hsub
  · right; by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
    rcases hΩ_open with ⟨U, hU, hΩ_eq⟩
    have hS_U : (S ∩ U).Nonempty := by
      rcases hinter with ⟨x, hxΩ, hxS⟩; exact ⟨x, hxS, (hΩ_eq ▸ hxΩ).1⟩
    have hS_not_cl : (S ∩ (closure Ω)ᶜ).Nonempty := by
      rcases not_subset.mp hsub with ⟨x, hxS, hxΩ⟩
      refine ⟨x, hxS, fun hxcl ↦ ?_⟩
      have hmem : x ∈ relBoundary K Ω ∩ S := ⟨⟨⟨hxcl, hSK hxS⟩, hxΩ⟩, hxS⟩
      rw [hempty] at hmem; exact hmem
    have hcover : S ⊆ U ∪ (closure Ω)ᶜ := fun x hxS ↦ by
      by_cases hxΩ : x ∈ Ω
      · exact Or.inl (hΩ_eq ▸ hxΩ).1
      · refine Or.inr fun hxcl ↦ ?_
        have hmem : x ∈ relBoundary K Ω ∩ S := ⟨⟨⟨hxcl, hSK hxS⟩, hxΩ⟩, hxS⟩
        rw [hempty] at hmem; exact hmem
    rcases hS_conn U (closure Ω)ᶜ hU isClosed_closure.isOpen_compl hcover hS_U hS_not_cl with
      ⟨y, hyS, hyU, hyNotCl⟩
    exact hyNotCl (subset_closure (hΩ_eq.symm ▸ ⟨hyU, hSK hyS⟩))

/-- Forward inclusion for relative boundaries under continuous injective branch maps: if
$f(K) \subseteq K$ and $\Omega_i \cap f(K) = f(\Omega_j)$, then
$f(\partial_K \Omega_j) \subseteq \partial_K \Omega_i$. -/
theorem image_relBoundary_subset_of_inter_eq [TopologicalSpace X] {f : X → X}
    {K Ω₁ Ω₂ : Set X} (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    (hfK : f '' K ⊆ K) (hinter : Ω₁ ∩ f '' K = f '' Ω₂) :
    f '' relBoundary K Ω₂ ⊆ relBoundary K Ω₁ := by
  rintro _ ⟨y, ⟨⟨hy_cl, hyK⟩, hyΩ₂⟩, rfl⟩
  refine mem_relBoundary_iff.mpr ⟨?_, hfK ⟨y, hyK, rfl⟩, ?_⟩
  · have hmem : f y ∈ closure (f '' Ω₂) :=
      image_closure_subset_closure_image hf_cont ⟨y, hy_cl, rfl⟩
    rw [← hinter] at hmem; exact closure_mono inter_subset_left hmem
  · intro hfy
    rcases (hinter ▸ ⟨hfy, ⟨y, hyK, rfl⟩⟩ : f y ∈ f '' Ω₂) with ⟨z, hz, hfz⟩
    exact hyΩ₂ (hf_inj hfz ▸ hz)

/-- Localization of relative boundary points to a $1$-cell: for finite $\Sigma$ and
$K = \bigcup_{k \in \Sigma} F_k(K)$ with closed $1$-cells, every $x \in \partial_K \Omega$
($\Omega \subseteq K$) admits a branch $k \in \Sigma$ such that
$x \in \overline{\Omega \cap F_k(K)}$, hence $x \in F_k(K)$, $\Omega \cap F_k(K) \ne \emptyset$,
and $\partial_K \Omega \cap F_k(K) \ne \emptyset$. -/
theorem exists_ifsCell_inter_nonempty_of_mem_relBoundary [TopologicalSpace X] [Finite Sigma]
    {F : Sigma → X → X} {K Ω : Set X} (hK : K = ⋃ k : Sigma, F k '' K)
    (hΩK : Ω ⊆ K) (hclosed : ∀ k : Sigma, IsClosed (F k '' K))
    {x : X} (hx : x ∈ relBoundary K Ω) :
    ∃ k : Sigma, x ∈ closure (Ω ∩ F k '' K) ∧ x ∈ F k '' K ∧
      (Ω ∩ F k '' K).Nonempty ∧ (relBoundary K Ω ∩ F k '' K).Nonempty := by
  have hΩ_union : Ω = ⋃ k : Sigma, Ω ∩ F k '' K := by
    rw [← inter_iUnion, ← hK, inter_eq_left.mpr hΩK]
  have hxcl : x ∈ closure (⋃ k : Sigma, Ω ∩ F k '' K) := hΩ_union ▸ hx.1.1
  rw [closure_iUnion_of_finite] at hxcl
  rcases mem_iUnion.mp hxcl with ⟨k, hxk⟩
  have hxk_cell : x ∈ F k '' K :=
    ((closure_mono inter_subset_right).trans (hclosed k).closure_eq.subset) hxk
  have hΩ_ne : (Ω ∩ F k '' K).Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, closure_empty] at hxk; exact hxk
  exact ⟨k, hxk, hxk_cell, hΩ_ne, ⟨x, hx, hxk_cell⟩⟩

/-- Lifting a localized boundary point across a continuous branch map on a compact Hausdorff set:
if $x \in \partial_K \Omega_1$ lies in $\overline{\Omega_1 \cap f(K)}$ and
$\Omega_1 \cap f(K) = f(\Omega_2)$ with $\Omega_2 \subseteq K$, then
$x \in f(\partial_K \Omega_2)$. -/
theorem mem_image_relBoundary_of_inter_eq [TopologicalSpace X] [T2Space X]
    {f : X → X} {K Ω₁ Ω₂ : Set X} (hK_comp : IsCompact K) (hf_cont : Continuous f)
    (hΩ₂K : Ω₂ ⊆ K) (hinter : Ω₁ ∩ f '' K = f '' Ω₂)
    {x : X} (hx : x ∈ relBoundary K Ω₁) (hxcl : x ∈ closure (Ω₁ ∩ f '' K)) :
    x ∈ f '' relBoundary K Ω₂ := by
  have hcl_closed : IsClosed (f '' (closure Ω₂ ∩ K)) :=
    ((hK_comp.of_isClosed_subset (isClosed_closure.inter hK_comp.isClosed)
      inter_subset_right).image hf_cont).isClosed
  have hx_img : x ∈ f '' (closure Ω₂ ∩ K) :=
    (closure_minimal (image_mono (subset_inter subset_closure hΩ₂K)) hcl_closed) (hinter ▸ hxcl)
  rcases hx_img with ⟨y, ⟨hy_cl, hyK⟩, rfl⟩
  refine ⟨y, mem_relBoundary_iff.mpr ⟨hy_cl, hyK, fun hyΩ₂ ↦ hx.2 ?_⟩, rfl⟩
  have hmem : f y ∈ Ω₁ ∩ f '' K := hinter.symm ▸ (⟨y, hyΩ₂, rfl⟩ : f y ∈ f '' Ω₂)
  exact hmem.1

/-- Uniform shrinking of cell neighborhoods: for a hyperbolic IFS with contraction factor $r < 1$
and bounded $K$, for every $\varepsilon > 0$ there exists $N$ such that $K_{n, x} \subseteq
B(x, \varepsilon)$ for all $n \ge N$ and all $x \in X$. -/
theorem eventually_pointNbhd_subset_ball [MetricSpace X] {r : ℝ≥0} {F : Sigma → X → X}
    (hr : IsHyperbolicIFSWith r F) {K : Set X} (hK_bdd : Bornology.IsBounded K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : X, pointNbhd F K n x ⊆ Metric.ball x ε := by
  have htend : Tendsto (fun n : ℕ ↦ (r : ℝ) ^ n * Metric.diam K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
      (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const (Metric.diam K)
  rcases (Metric.tendsto_atTop.mp htend ε hε) with ⟨N, hN⟩
  refine ⟨N, fun n hn x y hy ↦ ?_⟩
  rcases mem_pointNbhd_iff.mp hy with ⟨w, hw, hxw, hyw⟩
  rw [Metric.mem_ball]
  have hbdd_w : Bornology.IsBounded (ifsCell F K w) :=
    (lipschitzWith_wordMap hr.lipschitzWith w).isBounded_image hK_bdd
  have hlt : (r : ℝ) ^ n * Metric.diam K < ε := by
    have hdist := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg r.coe_nonneg n)
      Metric.diam_nonneg)] at hdist
  calc dist y x
      ≤ Metric.diam (ifsCell F K w) := Metric.dist_le_diam_of_mem hbdd_w hyw hxw
    _ ≤ (r : ℝ) ^ w.length * Metric.diam K := diam_ifsCell_le hr hK_bdd w
    _ = (r : ℝ) ^ n * Metric.diam K := by rw [hw]
    _ < ε := hlt

/-- Density of finite-level vertices: for a hyperbolic IFS with coding map $\pi$ onto a closed
bounded set $K$ and nonempty boundary $V_0$, the closure of $V_*$ equals $K$. -/
theorem closure_allVertices_eq [MetricSpace X] {r : ℝ≥0} {F : Sigma → X → X} {K : Set X}
    {π : (ℕ → Sigma) → X} (hr : IsHyperbolicIFSWith r F) (hπ : IsCodingMap F K π)
    (hK_closed : IsClosed K) (hK_bdd : Bornology.IsBounded K)
    (hV0 : (ifsBoundary F K π).Nonempty) : closure (allVertices F K π) = K := by
  refine Subset.antisymm (closure_minimal (allVertices_subset hπ) hK_closed) fun x hxK ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases eventually_pointNbhd_subset_ball hr hK_bdd hε with ⟨N, hN⟩
  rcases mem_iUnion₂.mp (attractor_eq_iUnion_ifsCell hπ.attractor_eq_iUnion N ▸ hxK) with
    ⟨w, hw, hxw⟩
  rcases hV0 with ⟨v₀, hv₀⟩
  let y : X := wordMap F w v₀
  have hy_all : y ∈ allVertices F K π := mem_allVertices_iff.mpr ⟨N, by
    rw [ifsVertexSet_eq_iUnion_ifsBoundary]; exact mem_iUnion₂.mpr ⟨w, hw, ⟨v₀, hv₀, rfl⟩⟩⟩
  have hball := hN N le_rfl x (mem_pointNbhd_iff.mpr
    ⟨w, mem_wordsOfLength_iff.mp hw, hxw, ⟨v₀, ifsBoundary_subset hπ hv₀, rfl⟩⟩)
  rw [Metric.mem_ball, dist_comm] at hball
  exact ⟨y, hy_all, hball⟩

end CodingMapAndPcf

section SelfSimilarMeasures

open Set MeasureTheory
open scoped ENNReal

variable {Sigma X : Type*}

/-- A probability measure $\mu$ on $X$ is self-similar with respect to an IFS $(F, K)$, boundary
$V_0$, and positive probability weights $(w_i)_{i \in \Sigma}$ if $\mu(K^c) = 0$, $\mu(V_0) = 0$,
$\sum_i w_i = 1$, and $\mu(s) = \sum_{i \in \Sigma} w_i \mu(F_i^{-1}(s))$ for every measurable set
$s \subseteq X$. -/
def IsSelfSimilarMeasure [MeasurableSpace X] [Fintype Sigma] (F : Sigma → X → X)
    (K V₀ : Set X) (weights : Sigma → ℝ) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ μ V₀ = 0 ∧
    (∀ i : Sigma, 0 < weights i) ∧ (∑ i : Sigma, weights i = 1) ∧
    (∀ {s : Set X}, MeasurableSet s →
      μ s = ∑ i : Sigma, ENNReal.ofReal (weights i) * μ (F i ⁻¹' s))

lemma isSelfSimilarMeasure_def [MeasurableSpace X] [Fintype Sigma] (F : Sigma → X → X)
    (K V₀ : Set X) (weights : Sigma → ℝ) (μ : Measure X) :
    IsSelfSimilarMeasure F K V₀ weights μ = (IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ μ V₀ = 0 ∧
      (∀ i : Sigma, 0 < weights i) ∧ (∑ i : Sigma, weights i = 1) ∧
      (∀ {s : Set X}, MeasurableSet s →
        μ s = ∑ i : Sigma, ENNReal.ofReal (weights i) * μ (F i ⁻¹' s))) := rfl

@[simp, grind =] lemma isSelfSimilarMeasure_iff [MeasurableSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K V₀ : Set X} {weights : Sigma → ℝ} {μ : Measure X} :
    IsSelfSimilarMeasure F K V₀ weights μ ↔ IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ μ V₀ = 0 ∧
      (∀ i : Sigma, 0 < weights i) ∧ (∑ i : Sigma, weights i = 1) ∧
      (∀ {s : Set X}, MeasurableSet s →
        μ s = ∑ i : Sigma, ENNReal.ofReal (weights i) * μ (F i ⁻¹' s)) := Iff.rfl

lemma IsSelfSimilarMeasure.isProbabilityMeasure [MeasurableSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K V₀ : Set X} {weights : Sigma → ℝ} {μ : Measure X}
    (hμ : IsSelfSimilarMeasure F K V₀ weights μ) : IsProbabilityMeasure μ := hμ.1

lemma IsSelfSimilarMeasure.measure_compl [MeasurableSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K V₀ : Set X} {weights : Sigma → ℝ} {μ : Measure X}
    (hμ : IsSelfSimilarMeasure F K V₀ weights μ) : μ Kᶜ = 0 := hμ.2.1

lemma IsSelfSimilarMeasure.measure_boundary [MeasurableSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K V₀ : Set X} {weights : Sigma → ℝ} {μ : Measure X}
    (hμ : IsSelfSimilarMeasure F K V₀ weights μ) : μ V₀ = 0 := hμ.2.2.1

lemma IsSelfSimilarMeasure.weight_pos [MeasurableSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K V₀ : Set X} {weights : Sigma → ℝ} {μ : Measure X}
    (hμ : IsSelfSimilarMeasure F K V₀ weights μ) (i : Sigma) : 0 < weights i := hμ.2.2.2.1 i

lemma IsSelfSimilarMeasure.sum_weights [MeasurableSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K V₀ : Set X} {weights : Sigma → ℝ} {μ : Measure X}
    (hμ : IsSelfSimilarMeasure F K V₀ weights μ) : ∑ i : Sigma, weights i = 1 := hμ.2.2.2.2.1

lemma IsSelfSimilarMeasure.measure_eq_sum [MeasurableSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K V₀ : Set X} {weights : Sigma → ℝ} {μ : Measure X}
    (hμ : IsSelfSimilarMeasure F K V₀ weights μ) {s : Set X} (hs : MeasurableSet s) :
    μ s = ∑ i : Sigma, ENNReal.ofReal (weights i) * μ (F i ⁻¹' s) := hμ.2.2.2.2.2 hs

/-- Single-branch measure scaling $\mu(F_i(s)) = w_i \mu(s)$ for measurable images $F_i(s)$ of
subsets $s \subseteq K$ under an injective coding map. -/
theorem IsSelfSimilarMeasure.measure_image_eq [MeasurableSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    {weights : Sigma → ℝ} {μ : Measure X}
    (hπ : IsCodingMap F K π) (hinj : IsInjectiveIFS F)
    (hμ : IsSelfSimilarMeasure F K (ifsBoundary F K π) weights μ)
    (i : Sigma) {s : Set X} (hsK : s ⊆ K) (hmeas : MeasurableSet (F i '' s)) :
    μ (F i '' s) = ENNReal.ofReal (weights i) * μ s := by
  classical
  rw [hμ.measure_eq_sum hmeas, Finset.sum_eq_single i]
  · rw [preimage_image_eq s (hinj i)]
  · intro j _ hji
    have hsub : F j ⁻¹' (F i '' s) ⊆ Kᶜ ∪ ifsBoundary F K π := fun y hy ↦ by
      by_cases hyK : y ∈ K
      · right; rcases hy with ⟨z, hzs, hfz⟩
        have hinter : F j y ∈ ifsCell F K [j] ∩ ifsCell F K [i] := by
          rw [ifsCell_singleton, ifsCell_singleton]; exact ⟨⟨y, hyK, rfl⟩, ⟨z, hsK hzs, hfz⟩⟩
        rw [ifsCell_inter_ifsCell_eq_of_ne hπ hinj (w₁ := [j]) (w₂ := [i]) rfl
          (fun h ↦ hji (List.cons.inj h).1)] at hinter
        rcases hinter.1 with ⟨v, hv, hfv⟩; exact hinj j hfv ▸ hv
      · exact Or.inl hyK
    have hzero : μ (F j ⁻¹' (F i '' s)) = 0 :=
      le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans
        (by rw [hμ.measure_compl, hμ.measure_boundary, add_zero]))) zero_le
    rw [hzero, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Iterated extended measure formula $\mu(F_w(s)) = w_w \mu(s)$ for compact subsets
$s \subseteq K$ in a compact Hausdorff Borel space. -/
theorem IsSelfSimilarMeasure.measure_image_wordMap [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    {weights : Sigma → ℝ} {μ : Measure X}
    (hF_cont : ∀ i : Sigma, Continuous (F i))
    (hπ : IsCodingMap F K π) (hinj : IsInjectiveIFS F)
    (hμ : IsSelfSimilarMeasure F K (ifsBoundary F K π) weights μ)
    (w : Word Sigma) {s : Set X} (hs_comp : IsCompact s) (hsK : s ⊆ K) :
    μ (wordMap F w '' s) = ENNReal.ofReal (wordProd weights w) * μ s := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hws_sub : wordMap F w '' s ⊆ K :=
      (image_mono hsK).trans (ifsCell_subset_of_mapsTo hπ.image_subset w)
    have hi_meas : MeasurableSet (F i '' (wordMap F w '' s)) :=
      ((hs_comp.image (continuous_wordMap hF_cont w)).image (hF_cont i)).isClosed.measurableSet
    rw [wordMap_cons, image_comp, hμ.measure_image_eq hπ hinj i hws_sub hi_meas, ih,
      wordProd_cons, ENNReal.ofReal_mul (hμ.weight_pos i).le, mul_assoc]

/-- Real-valued measure scaling identity $\mu(F_w(s)) = w_w \mu(s)$ for compact subsets
$s \subseteq K$. -/
theorem IsSelfSimilarMeasure.measureReal_image_wordMap [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    {weights : Sigma → ℝ} {μ : Measure X}
    (hF_cont : ∀ i : Sigma, Continuous (F i))
    (hπ : IsCodingMap F K π) (hinj : IsInjectiveIFS F)
    (hμ : IsSelfSimilarMeasure F K (ifsBoundary F K π) weights μ)
    (w : Word Sigma) {s : Set X} (hs_comp : IsCompact s) (hsK : s ⊆ K) :
    μ.real (wordMap F w '' s) = wordProd weights w * μ.real s := by
  have := hμ.isProbabilityMeasure
  rw [Measure.real, hμ.measure_image_wordMap hF_cont hπ hinj w hs_comp hsK,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (wordProd_nonneg (fun i ↦ (hμ.weight_pos i).le) w),
    Measure.real]

/-- Exact self-similar measure of an $n$-cell: $\mu(K_w) = \prod_{k = 1}^{|w|} w_{w_k}$. -/
theorem IsSelfSimilarMeasure.measureReal_ifsCell [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    {weights : Sigma → ℝ} {μ : Measure X}
    (hF_cont : ∀ i : Sigma, Continuous (F i))
    (hK_comp : IsCompact K) (hπ : IsCodingMap F K π) (hinj : IsInjectiveIFS F)
    (hμ : IsSelfSimilarMeasure F K (ifsBoundary F K π) weights μ) (w : Word Sigma) :
    μ.real (ifsCell F K w) = wordProd weights w := by
  have := hμ.isProbabilityMeasure
  have hμK : μ K = 1 := by
    have hadd := measure_add_measure_compl (μ := μ) hK_comp.isClosed.measurableSet
    rw [hμ.measure_compl, add_zero, measure_univ] at hadd; exact hadd
  rw [ifsCell_def, hμ.measureReal_image_wordMap hF_cont hπ hinj w hK_comp Subset.rfl,
    Measure.real, hμK, ENNReal.toReal_one, mul_one]

/-- Uniform self-similar measure of an $n$-cell: when $w_i = |\Sigma|^{-1}$ for every
$i \in \Sigma$, $\mu(K_w) = |\Sigma|^{-|w|}$. -/
theorem IsSelfSimilarMeasure.measureReal_ifsCell_of_uniform [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    {weights : Sigma → ℝ} {μ : Measure X}
    (hF_cont : ∀ i : Sigma, Continuous (F i))
    (hK_comp : IsCompact K) (hπ : IsCodingMap F K π) (hinj : IsInjectiveIFS F)
    (hμ : IsSelfSimilarMeasure F K (ifsBoundary F K π) weights μ)
    (hunif : ∀ i : Sigma, weights i = (Fintype.card Sigma : ℝ)⁻¹) (w : Word Sigma) :
    μ.real (ifsCell F K w) = ((Fintype.card Sigma : ℝ)⁻¹) ^ w.length := by
  rw [hμ.measureReal_ifsCell hF_cont hK_comp hπ hinj w,
    show weights = fun _ : Sigma ↦ (Fintype.card Sigma : ℝ)⁻¹ from funext hunif, wordProd_const]

end SelfSimilarMeasures

section DyadicWitnesses

open Set MeasureTheory TopologicalSpace
open scoped NNReal ENNReal

/-- The standard dyadic IFS on $[0, 1] \subseteq \mathbb{R}$, defined by
$F_0(x) = x / 2$ and $F_1(x) = (x + 1) / 2$. -/
noncomputable def dyadicIFS (i : Fin 2) (x : ℝ) : ℝ := (x + (i : ℝ)) / 2

lemma dyadicIFS_def : dyadicIFS = fun (i : Fin 2) (x : ℝ) ↦ (x + (i : ℝ)) / 2 := rfl

@[simp, grind =] lemma dyadicIFS_apply (i : Fin 2) (x : ℝ) :
    dyadicIFS i x = (x + (i : ℝ)) / 2 := rfl

/-- Binary expansion coding map $\pi(\omega) = \sum_{n = 0}^{\infty} \omega_n / 2^{n + 1}$ for
`Dynamics.dyadicIFS`. -/
noncomputable def dyadicCodingMap (ω : ℕ → Fin 2) : ℝ :=
  ∑' n : ℕ, ((ω n : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)

lemma dyadicCodingMap_def (ω : ℕ → Fin 2) :
    dyadicCodingMap ω = ∑' n : ℕ, ((ω n : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := rfl

private lemma half_pow_eq (n : ℕ) : ((1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) = 1 / (2 : ℝ) ^ (n + 1) := by
  rw [one_div, one_div, inv_pow, ← mul_inv, ← pow_succ]

private lemma summable_dyadicTerm (ω : ℕ → Fin 2) :
    Summable (fun n : ℕ ↦ ((ω n : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) := by
  have hgeom : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
  rw [half_pow_eq]
  have hle : ((ω n : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (ω n).isLt
  exact div_le_div_of_nonneg_right hle (by positivity)

private lemma dyadicCodingMap_mem_Icc (ω : ℕ → Fin 2) : dyadicCodingMap ω ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun n ↦ by positivity, ?_⟩
  have hgeom : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hle : dyadicCodingMap ω ≤ ∑' n : ℕ, ((1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) :=
    (summable_dyadicTerm ω).tsum_le_tsum (fun n ↦ by
      rw [half_pow_eq]
      have h1 : ((ω n : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (ω n).isLt
      exact div_le_div_of_nonneg_right h1 (by positivity)) hgeom
  have hsum : (∑' n : ℕ, ((1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ)) = 1 := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  linarith

private lemma dyadicCodingMap_seqPrepend (i : Fin 2) (ω : ℕ → Fin 2) :
    dyadicCodingMap (seqPrepend i ω) = dyadicIFS i (dyadicCodingMap ω) := by
  rw [dyadicCodingMap_def, (summable_dyadicTerm (seqPrepend i ω)).tsum_eq_zero_add]
  simp only [seqPrepend_zero, seqPrepend_succ, zero_add, pow_one]
  have hdiv : (∑' n : ℕ, ((ω n : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1 + 1)) = dyadicCodingMap ω / 2 := by
    rw [dyadicCodingMap_def, ← tsum_div_const]
    congr 1; ext n; rw [pow_succ, div_div]
  rw [hdiv, dyadicIFS_apply]; ring

private lemma dyadicIFS_hyperbolic : IsHyperbolicIFSWith (1 / 2) dyadicIFS := by
  refine ⟨by norm_num, fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [dyadicIFS_apply, Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have hsub : (x + (i : ℝ)) / 2 - (y + (i : ℝ)) / 2 = (1 / 2 : ℝ) * (x - y) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (by positivity)]

private lemma dyadicIFS_injective : IsInjectiveIFS dyadicIFS := fun i x y hxy ↦ by
  simp only [dyadicIFS_apply] at hxy; linarith

private lemma dyadicIFS_iUnion_Icc :
    (⋃ i : Fin 2, dyadicIFS i '' Icc (0 : ℝ) 1) = Icc (0 : ℝ) 1 := by
  ext x; simp only [mem_iUnion, mem_image, mem_Icc, dyadicIFS_apply]
  constructor
  · rintro ⟨i, y, ⟨hy0, hy1⟩, rfl⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num <;> constructor <;> linarith
  · rintro ⟨hx0, hx1⟩
    by_cases hx : x ≤ 1 / 2
    · exact ⟨0, 2 * x, ⟨by linarith, by linarith⟩, by norm_num⟩
    · exact ⟨1, 2 * x - 1, ⟨by linarith, by linarith⟩, by norm_num⟩

private lemma dyadicCodingMap_eq_zero_iff (ω : ℕ → Fin 2) :
    dyadicCodingMap ω = 0 ↔ ∀ n : ℕ, ω n = 0 := by
  constructor
  · intro h n
    have hterm : ((ω n : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = 0 :=
      le_antisymm (((summable_dyadicTerm ω).le_tsum n fun k _ ↦ by positivity).trans h.le)
        (by positivity)
    have hval : ((ω n : ℕ) : ℝ) = 0 :=
      (div_eq_zero_iff.mp hterm).resolve_right (by positivity)
    exact Fin.ext (Nat.cast_eq_zero.mp hval)
  · intro h; simp [dyadicCodingMap, h]

private lemma dyadicCodingMap_eq_one_iff (ω : ℕ → Fin 2) :
    dyadicCodingMap ω = 1 ↔ ∀ n : ℕ, ω n = 1 := by
  have hgeom : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hsum1 : (∑' n : ℕ, ((1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ)) = 1 := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  constructor
  · intro h n
    have hdiff :
        (∑' k : ℕ, (((1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) -
          ((ω k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1))) = 0 := by
      rw [hgeom.tsum_sub (summable_dyadicTerm ω), hsum1, ← dyadicCodingMap_def, h, sub_self]
    have hnn : ∀ k : ℕ, 0 ≤ ((1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) -
        ((ω k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := fun k ↦ by
      rw [half_pow_eq, sub_nonneg]
      have h1 : ((ω k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (ω k).isLt
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have hterm : ((1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) - ((ω n : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = 0 :=
      le_antisymm (((hgeom.sub (summable_dyadicTerm ω)).le_tsum n fun k _ ↦ hnn k).trans hdiff.le)
        (hnn n)
    rw [half_pow_eq, sub_eq_zero] at hterm
    have hpos : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have hval : ((ω n : ℕ) : ℝ) = 1 := by
      have := congr_arg (· * (2 : ℝ) ^ (n + 1)) hterm
      simpa [div_mul_cancel₀ _ hpos] using this.symm
    exact Fin.ext (by exact_mod_cast hval)
  · intro h
    rw [dyadicCodingMap_def]
    have heq : (fun n : ℕ ↦ ((ω n : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) =
        fun n ↦ ((1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) := by
      ext n; rw [h n, half_pow_eq]; norm_num
    rw [heq, hsum1]

/-- Positive witness: `Dynamics.dyadicCodingMap` is a symbolic coding map for `Dynamics.dyadicIFS`
onto $[0, 1] \subseteq \mathbb{R}$. -/
theorem isCodingMap_dyadicIFS : IsCodingMap dyadicIFS (Icc (0 : ℝ) 1) dyadicCodingMap := by
  let B : NonemptyCompacts ℝ := ⟨⟨Icc 0 1, isCompact_Icc⟩, nonempty_Icc.mpr zero_le_one⟩
  have hB_eq : B = dyadicIFS_hyperbolic.attractor := by
    rw [dyadicIFS_hyperbolic.attractor_eq]
    exact eq_attractor_of_iUnion_image_eq dyadicIFS_hyperbolic.isHyperbolicIFS dyadicIFS_iUnion_Icc
  rcases existsUnique_codingMap dyadicIFS_hyperbolic with ⟨π, hπ, _⟩
  have hKeq : (dyadicIFS_hyperbolic.attractor : Set ℝ) = Icc 0 1 := congr_arg SetLike.coe hB_eq.symm
  rw [hKeq] at hπ
  have hmap_word : ∀ (w : Word (Fin 2)) (ω : ℕ → Fin 2),
      dyadicCodingMap (seqAppendWord w ω) = wordMap dyadicIFS w (dyadicCodingMap ω) := by
    intro w ω
    induction w with | nil => rfl | cons i w ih => simp [dyadicCodingMap_seqPrepend, ih]
  have hEq : dyadicCodingMap = π := by
    funext ω
    have hmem : dyadicCodingMap ω ∈ ⋂ n : ℕ, ifsCell dyadicIFS (Icc (0 : ℝ) 1) (seqRestrict ω n) :=
      mem_iInter.mpr fun n ↦ ⟨dyadicCodingMap (seqShift^[n] ω), dyadicCodingMap_mem_Icc _,
        by rw [← hmap_word, seqAppendWord_seqRestrict_seqShift]⟩
    rw [hπ.iInter_ifsCell_eq ω] at hmem
    exact mem_singleton_iff.mp hmem
  exact hEq ▸ hπ

private lemma postCriticalSet_dyadicIFS_subset :
    postCriticalSet dyadicIFS (Icc (0 : ℝ) 1) dyadicCodingMap ⊆
      ({fun _ : ℕ ↦ (0 : Fin 2), fun _ : ℕ ↦ (1 : Fin 2)} : Set (ℕ → Fin 2)) := by
  rintro ω hω
  rcases mem_postCriticalSet_iff.mp hω with ⟨m, τ, hτ, rfl⟩
  rcases mem_criticalOverlap_iff.mp hτ with ⟨i, j, hij, ⟨x, hx, hix⟩, ⟨y, hy, hjy⟩⟩
  have hhalf : dyadicCodingMap τ = 1 / 2 := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact (hij rfl).elim
    · simp only [dyadicIFS_apply, Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one,
        Nat.cast_one] at hix hjy; linarith [hx.2, hy.1]
    · simp only [dyadicIFS_apply, Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one,
        Nat.cast_one] at hix hjy; linarith [hx.1, hy.2]
    · exact (hij rfl).elim
  have hstep : dyadicCodingMap τ = dyadicIFS (τ 0) (dyadicCodingMap (seqShift τ)) := by
    rw [← dyadicCodingMap_seqPrepend, seqPrepend_zero_seqShift]
  rcases Fin.exists_fin_two.mp ⟨τ 0, rfl⟩ with h0 | h1
  · right
    rw [h0, dyadicIFS_apply, Fin.val_zero, Nat.cast_zero, add_zero] at hstep
    have hall := (dyadicCodingMap_eq_one_iff _).mp (by linarith : dyadicCodingMap (seqShift τ) = 1)
    funext n; rw [seqShift_iterate]; simpa [seqShift_apply, Nat.add_assoc] using hall (n + m)
  · left
    rw [h1, dyadicIFS_apply, Fin.val_one, Nat.cast_one] at hstep
    have hall := (dyadicCodingMap_eq_zero_iff _).mp (by linarith : dyadicCodingMap (seqShift τ) = 0)
    funext n; rw [seqShift_iterate]; simpa [seqShift_apply, Nat.add_assoc] using hall (n + m)

/-- Positive witness: `Dynamics.dyadicIFS` on $[0, 1] \subseteq \mathbb{R}$ is a post-critically
finite self-similar system with contraction factor $1/2$. -/
theorem isPcfIFS_dyadicIFS : IsPcfIFS (1 / 2) dyadicIFS (Icc (0 : ℝ) 1) dyadicCodingMap :=
  ⟨dyadicIFS_hyperbolic, dyadicIFS_injective, isCodingMap_dyadicIFS,
    (Set.toFinite _).subset postCriticalSet_dyadicIFS_subset⟩

/-- Positive witness: restricted Lebesgue measure on $[0, 1] \subseteq \mathbb{R}$ is a
self-similar measure for `Dynamics.dyadicIFS` with uniform weights $(1/2, 1/2)$ and boundary
$\{0, 1\}$. -/
theorem isSelfSimilarMeasure_dyadic_volume :
    IsSelfSimilarMeasure dyadicIFS (Icc (0 : ℝ) 1) ({0, 1} : Set ℝ)
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (Measure.restrict volume (Icc (0 : ℝ) 1)) := by
  have hprob : IsProbabilityMeasure (Measure.restrict volume (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  refine ⟨hprob, ?_, ?_, fun _ ↦ by norm_num, by norm_num, fun {s} hs ↦ ?_⟩
  · rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  · rw [Measure.restrict_apply (Set.toFinite ({0, 1} : Set ℝ)).measurableSet]
    exact measure_mono_null inter_subset_left
      ((Set.toFinite ({0, 1} : Set ℝ)).countable.measure_zero volume)
  · rw [Fin.sum_univ_two]
    have hmul : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal |(1 / 2 : ℝ)⁻¹| = 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have h0 : ENNReal.ofReal (1 / 2 : ℝ) *
        (Measure.restrict volume (Icc (0 : ℝ) 1)) (dyadicIFS 0 ⁻¹' s) =
        volume (s ∩ Icc (0 : ℝ) (1 / 2)) := by
      rw [Measure.restrict_apply (hs.preimage (dyadicIFS_hyperbolic.continuous 0).measurable)]
      have hpre : (dyadicIFS 0 ⁻¹' s) ∩ Icc (0 : ℝ) 1 =
          (fun x : ℝ ↦ (1 / 2 : ℝ) * x) ⁻¹' (s ∩ Icc (0 : ℝ) (1 / 2)) := by
        ext x; simp only [mem_inter_iff, mem_preimage, dyadicIFS_apply, Fin.val_zero,
          Nat.cast_zero, add_zero, mem_Icc]
        have hlin : x / 2 = (1 / 2 : ℝ) * x := by ring
        rw [hlin]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
      rw [hpre, Real.volume_preimage_mul_left (by norm_num : (1 / 2 : ℝ) ≠ 0), ← mul_assoc, hmul,
        one_mul]
    have h1 : ENNReal.ofReal (1 / 2 : ℝ) *
        (Measure.restrict volume (Icc (0 : ℝ) 1)) (dyadicIFS 1 ⁻¹' s) =
        volume (s ∩ Icc (1 / 2 : ℝ) 1) := by
      rw [Measure.restrict_apply (hs.preimage (dyadicIFS_hyperbolic.continuous 1).measurable)]
      have hpre : (dyadicIFS 1 ⁻¹' s) ∩ Icc (0 : ℝ) 1 =
          (fun x : ℝ ↦ (1 / 2 : ℝ) * x) ⁻¹'
            ((fun y : ℝ ↦ y + 1 / 2) ⁻¹' (s ∩ Icc (1 / 2 : ℝ) 1)) := by
        ext x; simp only [mem_inter_iff, mem_preimage, dyadicIFS_apply, Fin.val_one, Nat.cast_one,
          mem_Icc]
        have hlin : (x + 1) / 2 = (1 / 2 : ℝ) * x + 1 / 2 := by ring
        rw [hlin]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
      rw [hpre, Real.volume_preimage_mul_left (by norm_num : (1 / 2 : ℝ) ≠ 0),
        measure_preimage_add_right, ← mul_assoc, hmul, one_mul]
    rw [h0, h1, Measure.restrict_apply hs]
    have hunion : s ∩ Icc (0 : ℝ) 1 = (s ∩ Icc 0 (1 / 2)) ∪ (s ∩ Icc (1 / 2) 1) := by
      ext x; simp only [mem_inter_iff, mem_union, mem_Icc]
      constructor
      · rintro ⟨hxs, hx0, hx1⟩
        by_cases hx : x ≤ 1 / 2
        · exact Or.inl ⟨hxs, hx0, hx⟩
        · exact Or.inr ⟨hxs, by linarith, hx1⟩
      · rintro (⟨hxs, hx0, hx1⟩ | ⟨hxs, hx0, hx1⟩) <;> exact ⟨hxs, by linarith, by linarith⟩
    have hinter_zero : volume ((s ∩ Icc (0 : ℝ) (1 / 2)) ∩ (s ∩ Icc (1 / 2) 1)) = 0 :=
      measure_mono_null (t := {(1 / 2 : ℝ)})
        (fun x ⟨⟨_, _, hx1⟩, ⟨_, hx2, _⟩⟩ ↦ mem_singleton_iff.mpr (le_antisymm hx1 hx2)) (by simp)
    have hadd := measure_union_add_inter (μ := volume) (s := s ∩ Icc (0 : ℝ) (1 / 2))
      (t := s ∩ Icc (1 / 2 : ℝ) 1) (hs.inter measurableSet_Icc)
    rw [hinter_zero, add_zero, ← hunion] at hadd; exact hadd

/-- Positive existential witness for `Dynamics.IsInjectiveIFS` on $\mathbb{R}$. -/
theorem exists_isInjectiveIFS : ∃ F : Fin 2 → ℝ → ℝ, IsInjectiveIFS F :=
  ⟨dyadicIFS, dyadicIFS_injective⟩

/-- Negative existential witness for `Dynamics.IsInjectiveIFS` on $\mathbb{R}$. -/
theorem exists_not_isInjectiveIFS : ∃ F : Fin 2 → ℝ → ℝ, ¬ IsInjectiveIFS F :=
  ⟨fun _ _ ↦ 0, fun h ↦ by have h01 : (0 : ℝ) = 1 := h 0 rfl; norm_num at h01⟩

/-- Positive existential witness for `Dynamics.IsCodingMap` on $\mathbb{R}$. -/
theorem exists_isCodingMap :
    ∃ (F : Fin 2 → ℝ → ℝ) (K : Set ℝ) (π : (ℕ → Fin 2) → ℝ), IsCodingMap F K π :=
  ⟨dyadicIFS, Icc 0 1, dyadicCodingMap, isCodingMap_dyadicIFS⟩

/-- Negative existential witness for `Dynamics.IsCodingMap` on $\mathbb{R}$. -/
theorem exists_not_isCodingMap :
    ∃ (F : Fin 2 → ℝ → ℝ) (K : Set ℝ) (π : (ℕ → Fin 2) → ℝ), ¬ IsCodingMap F K π := by
  refine ⟨dyadicIFS, Icc 0 1, fun _ ↦ 0, fun h ↦ ?_⟩
  rcases (h.range_eq.symm ▸ right_mem_Icc.mpr zero_le_one :
    (1 : ℝ) ∈ Set.range (fun _ : ℕ → Fin 2 ↦ (0 : ℝ))) with ⟨_, h01⟩
  norm_num at h01

/-- Positive existential witness for `Dynamics.IsPcfIFS` on $\mathbb{R}$. -/
theorem exists_isPcfIFS :
    ∃ (r : ℝ≥0) (F : Fin 2 → ℝ → ℝ) (K : Set ℝ) (π : (ℕ → Fin 2) → ℝ), IsPcfIFS r F K π :=
  ⟨1 / 2, dyadicIFS, Icc 0 1, dyadicCodingMap, isPcfIFS_dyadicIFS⟩

/-- Negative existential witness for `Dynamics.IsPcfIFS` on $\mathbb{R}$. -/
theorem exists_not_isPcfIFS :
    ∃ (r : ℝ≥0) (F : Fin 2 → ℝ → ℝ) (K : Set ℝ) (π : (ℕ → Fin 2) → ℝ), ¬ IsPcfIFS r F K π :=
  ⟨1 / 2, fun _ _ ↦ 0, Icc 0 1, fun _ ↦ 0, fun h ↦ by
    have h01 : (0 : ℝ) = 1 := h.isInjectiveIFS 0 rfl; norm_num at h01⟩

/-- Positive existential witness for `Dynamics.IsSelfSimilarMeasure` on $\mathbb{R}$. -/
theorem exists_isSelfSimilarMeasure :
    ∃ (F : Fin 2 → ℝ → ℝ) (K V₀ : Set ℝ) (weights : Fin 2 → ℝ) (μ : Measure ℝ),
      IsSelfSimilarMeasure F K V₀ weights μ :=
  ⟨dyadicIFS, Icc 0 1, {0, 1}, fun _ ↦ 1 / 2, Measure.restrict volume (Icc 0 1),
    isSelfSimilarMeasure_dyadic_volume⟩

/-- Negative existential witness for `Dynamics.IsSelfSimilarMeasure` on $\mathbb{R}$. -/
theorem exists_not_isSelfSimilarMeasure :
    ∃ (F : Fin 2 → ℝ → ℝ) (K V₀ : Set ℝ) (weights : Fin 2 → ℝ) (μ : Measure ℝ),
      ¬ IsSelfSimilarMeasure F K V₀ weights μ := by
  refine ⟨dyadicIFS, Icc 0 1, {0, 1}, fun _ ↦ 1 / 2, Measure.dirac 0, fun h ↦ ?_⟩
  have hzero := h.measure_boundary
  rw [Measure.dirac_apply' _ (Set.toFinite ({0, 1} : Set ℝ)).measurableSet,
    Set.indicator_of_mem (by simp : (0 : ℝ) ∈ ({0, 1} : Set ℝ))] at hzero
  exact one_ne_zero hzero

end DyadicWitnesses

end Dynamics
