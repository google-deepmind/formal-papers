module

public import PaperLib.Combinatorics.Words.EditDistance
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# The Ulam Metric and Isometric Hamming Embeddings

Following Charikar, Geri, Kim and Kuszmaul, the distance on duplicate-free words (`UlamString`)
is Levenshtein distance: an insertion, deletion, or substitution costs one.
The one-line representation gives the same metric on permutations (`PermUlam`). This module also
gives explicit maps that multiply Hamming distances by two and proves that length at most
$n$ is impossible for $n \ge 1$.

For permutations of the same $n$ symbols, Devlin and Douhovnikoff instead count the fewest
distinct symbols deleted from both words to make them agree. Their distance is
$n-\mathrm{LCS}$, formalized as `Equiv.Perm.delDist` in
`PaperLib.Combinatorics.Words.DeletionDistance`. Counting insertions and deletions separately,
without substitutions, would give $2(n-\mathrm{LCS})$. Neither convention defines this metric.

## Main declarations

- `UlamString`, `UlamString.ulamDist`, `Equiv.Perm.toUlamString`, `Equiv.Perm.ulamDist`,
  `PermUlam`: Ulam and permutation Ulam metric spaces and their isometric embeddings into
  `WithEditDist`.
- `UlamString.block`, `UlamString.hammingToList`, `UlamString.ofHamming`,
  `UlamString.ofBinaryVec`, `UlamString.editDist_hammingToList`,
  `UlamString.ulamDist_ofHamming`, `UlamString.dist_ofHamming_hamming`,
  `UlamString.ulamDist_ofHamming_perm`,
  `UlamString.ulamDist_ofBinaryVec_eq_two_mul_hammingDist`,
  `UlamString.not_exists_length_n_scale_two_editDist_hammingDist`: factor-$2$ Ulam embeddings of
  Hamming spaces and permutations, together with the length-$n$ impossibility theorem.

## References

* M. Charikar, O. Geri, M. P. Kim and W. Kuszmaul, *On Estimating Edit Distance: Alignment,
  Dimension Reduction, and Embeddings*, ICALP 2018, §2, p. 34:4 and §4.1, p. 34:10.
  DOI: 10.4230/LIPIcs.ICALP.2018.34 (CC BY 3.0).
* For the different symbol-deletion convention: Pat Devlin and Leo Douhovnikoff,
  *Diametric problem for permutations with the Ulam metric
  (optimal anticodes)*, arXiv:2403.02276 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section UlamStringCarrier

/-- The Ulam space $\mathcal{U}(\alpha)$ of duplicate-free finite words over $\alpha$ (words
satisfying `List.Nodup`), forming the domain of the Ulam metric. -/
def UlamString (α : Type*) : Type _ := {s : List α // s.Nodup}

namespace UlamString

variable {α : Type*}

/-- Construct a duplicate-free word in `UlamString` from a list $s$ and a proof of `List.Nodup`. -/
def mk (s : List α) (hs : s.Nodup) : UlamString α := ⟨s, hs⟩

/-- Underlying duplicate-free `List` of a `UlamString`. -/
def toList (u : UlamString α) : List α := Subtype.val u

/-- The underlying list of any `UlamString` satisfies `List.Nodup`. -/
theorem nodup (u : UlamString α) : u.toList.Nodup := Subtype.property u

/-- Underlying list of `UlamString.mk`. -/
@[simp, grind =] theorem toList_mk (s : List α) (hs : s.Nodup) : (mk s hs).toList = s := rfl

/-- Reconstructing a `UlamString` from its underlying list is the identity. -/
@[simp, grind =] theorem mk_toList (u : UlamString α) : mk u.toList u.nodup = u := rfl

@[ext] lemma ext {u v : UlamString α} (h : u.toList = v.toList) : u = v := Subtype.ext h

lemma toList_injective : Function.Injective (@toList α) := fun _ _ ↦ ext

/-- The empty word is duplicate-free and inhabits `UlamString`. -/
instance instInhabited : Inhabited (UlamString α) := ⟨mk [] List.nodup_nil⟩

/-- Over any nonempty alphabet $\alpha$, `UlamString` is nontrivial. -/
instance instNontrivial [Nonempty α] : Nontrivial (UlamString α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨mk [] List.nodup_nil, mk [a] (List.nodup_singleton a), fun h ↦ ?_⟩
  exact List.cons_ne_nil a [] (congrArg toList h).symm

/-- Canonical inclusion of `UlamString` into `WithEditDist`. -/
def toWithEditDist (u : UlamString α) : WithEditDist α := WithEditDist.toWithEditDist u.toList

/-- Definitional unfolding of `UlamString.toWithEditDist`. -/
lemma toWithEditDist_def (u : UlamString α) :
    u.toWithEditDist = WithEditDist.toWithEditDist u.toList := rfl

/-- Unwrapping `UlamString.toWithEditDist` returns the underlying list. -/
@[simp, grind =] theorem ofWithEditDist_toWithEditDist (u : UlamString α) :
    WithEditDist.ofWithEditDist u.toWithEditDist = u.toList :=
  WithEditDist.ofWithEditDist_toWithEditDist u.toList

end UlamString

end UlamStringCarrier

section UlamMetricSpace

namespace UlamString

variable {α : Type*} [DecidableEq α]

/-- The Ulam distance $\mathrm{UD}(u, v) \in \mathbb{R}$ on duplicate-free words over $\alpha$,
the restriction of unit-cost Levenshtein distance `List.editDistReal` to `UlamString`. -/
def ulamDist (u v : UlamString α) : ℝ := List.editDistReal u.toList v.toList

/-- Definitional unfolding of `UlamString.ulamDist`. -/
lemma ulamDist_def (u v : UlamString α) : ulamDist u v = List.editDistReal u.toList v.toList := rfl

/-- Unfolding formula for `UlamString.ulamDist` in terms of `List.editDist`. -/
@[grind =] lemma ulamDist_apply (u v : UlamString α) :
    ulamDist u v = (List.editDist u.toList v.toList : ℝ) :=
  List.editDistReal_def u.toList v.toList

/-- The Ulam distance is nonnegative. -/
theorem ulamDist_nonneg (u v : UlamString α) : 0 ≤ ulamDist u v :=
  List.editDistReal_nonneg u.toList v.toList

/-- The Ulam distance from a duplicate-free word to itself is $0$. -/
@[simp, grind =] theorem ulamDist_self (u : UlamString α) : ulamDist u u = 0 :=
  List.editDistReal_self u.toList

/-- The Ulam distance vanishes if and only if the two duplicate-free words are equal. -/
@[simp, grind =] theorem ulamDist_eq_zero {u v : UlamString α} : ulamDist u v = 0 ↔ u = v :=
  List.editDistReal_eq_zero.trans toList_injective.eq_iff

/-- The Ulam distance is strictly positive if and only if the two duplicate-free words are
distinct. -/
theorem ulamDist_pos {u v : UlamString α} : 0 < ulamDist u v ↔ u ≠ v :=
  List.editDistReal_pos.trans (not_congr toList_injective.eq_iff)

/-- Any two distinct duplicate-free words have Ulam distance at least $1$. -/
theorem one_le_ulamDist_of_ne {u v : UlamString α} (h : u ≠ v) : 1 ≤ ulamDist u v :=
  List.one_le_editDistReal_of_ne (toList_injective.ne h)

/-- The Ulam distance is symmetric. -/
theorem ulamDist_comm (u v : UlamString α) : ulamDist u v = ulamDist v u :=
  List.editDistReal_comm u.toList v.toList

/-- The Ulam distance satisfies the triangle inequality. -/
theorem ulamDist_triangle (u v w : UlamString α) : ulamDist u w ≤ ulamDist u v + ulamDist v w :=
  List.editDistReal_triangle u.toList v.toList w.toList

/-- Decidable equality on `UlamString` via underlying duplicate-free lists. -/
instance instDecidableEq : DecidableEq (UlamString α) :=
  fun u v ↦ decidable_of_iff (u.toList = v.toList) toList_injective.eq_iff

/-- Distance on `UlamString` given by `UlamString.ulamDist`. -/
instance instDist : Dist (UlamString α) where dist := ulamDist

/-- Distance on `UlamString` unfolds to `UlamString.ulamDist`. -/
@[simp, grind =] lemma dist_eq (u v : UlamString α) : dist u v = ulamDist u v := rfl

/-- Pseudo-metric space structure on `UlamString`. -/
instance instPseudoMetricSpace : PseudoMetricSpace (UlamString α) where
  dist_self := ulamDist_self
  dist_comm := ulamDist_comm
  dist_triangle := ulamDist_triangle

/-- Metric space structure on `UlamString` equipped with the Ulam metric. -/
instance instMetricSpace : MetricSpace (UlamString α) where
  eq_of_dist_eq_zero := ulamDist_eq_zero.mp

/-- The canonical inclusion `UlamString.toWithEditDist` of duplicate-free words into
`WithEditDist` is an isometry. -/
theorem isometry_toWithEditDist : Isometry (@toWithEditDist α) :=
  Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq, WithEditDist.dist_eq, ofWithEditDist_toWithEditDist,
      ofWithEditDist_toWithEditDist, ulamDist_def]

end UlamString

end UlamMetricSpace

section PermUlamMetricSpace

/-- The canonical duplicate-free one-line word $[\sigma(0), \dots, \sigma(n - 1)]$ (obtained by
mapping $\sigma$ over `List.finRange`) associated to a permutation $\sigma \in
\mathrm{Perm}(\mathrm{Fin}\,n)$. -/
def Equiv.Perm.toUlamString (n : ℕ) (σ : Equiv.Perm (Fin n)) : UlamString (Fin n) :=
  UlamString.mk ((List.finRange n).map σ) ((List.nodup_finRange n).map σ.injective)

/-- Definitional unfolding of `Equiv.Perm.toUlamString`. -/
lemma Equiv.Perm.toUlamString_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ.toUlamString n =
      UlamString.mk ((List.finRange n).map σ) ((List.nodup_finRange n).map σ.injective) := rfl

/-- Underlying list of `Equiv.Perm.toUlamString`. -/
@[simp, grind =] lemma Equiv.Perm.toList_toUlamString (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (σ.toUlamString n).toList = (List.finRange n).map σ := rfl

/-- Every duplicate-free word produced by `Equiv.Perm.toUlamString` at degree $n$ has length $n$. -/
theorem Equiv.Perm.length_toUlamString (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (σ.toUlamString n).toList.length = n := by
  rw [Equiv.Perm.toList_toUlamString, List.length_map, List.length_finRange]

/-- For every $n$, `Equiv.Perm.toUlamString` is injective. -/
theorem Equiv.Perm.toUlamString_injective (n : ℕ) :
    Function.Injective (Equiv.Perm.toUlamString n) := by
  intro σ τ hστ
  have hmap : (List.finRange n).map σ = (List.finRange n).map τ := by
    rw [← Equiv.Perm.toList_toUlamString, ← Equiv.Perm.toList_toUlamString, hστ]
  exact Equiv.ext fun i ↦ List.map_eq_map_iff.mp hmap i (List.mem_finRange i)

/-- The Ulam distance on permutations $\sigma, \tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$, defined
as `UlamString.ulamDist` between their one-line duplicate-free words under
`Equiv.Perm.toUlamString`. -/
def Equiv.Perm.ulamDist (n : ℕ) (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  UlamString.ulamDist (σ.toUlamString n) (τ.toUlamString n)

/-- Definitional unfolding of `Equiv.Perm.ulamDist`. -/
@[grind =] lemma Equiv.Perm.ulamDist_def (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.ulamDist n σ τ = UlamString.ulamDist (σ.toUlamString n) (τ.toUlamString n) := rfl

/-- The permutation Ulam distance is nonnegative. -/
theorem Equiv.Perm.ulamDist_nonneg (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    0 ≤ Equiv.Perm.ulamDist n σ τ :=
  UlamString.ulamDist_nonneg (σ.toUlamString n) (τ.toUlamString n)

/-- The permutation Ulam distance from $\sigma$ to itself is $0$. -/
@[simp, grind =] theorem Equiv.Perm.ulamDist_self (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.ulamDist n σ σ = 0 :=
  UlamString.ulamDist_self (σ.toUlamString n)

/-- The permutation Ulam distance vanishes if and only if the two permutations are equal. -/
@[simp, grind =] theorem Equiv.Perm.ulamDist_eq_zero {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    Equiv.Perm.ulamDist n σ τ = 0 ↔ σ = τ :=
  UlamString.ulamDist_eq_zero.trans (Equiv.Perm.toUlamString_injective n).eq_iff

/-- The permutation Ulam distance is strictly positive if and only if the two permutations are
distinct. -/
theorem Equiv.Perm.ulamDist_pos {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    0 < Equiv.Perm.ulamDist n σ τ ↔ σ ≠ τ :=
  UlamString.ulamDist_pos.trans (not_congr (Equiv.Perm.toUlamString_injective n).eq_iff)

/-- Any two distinct permutations have permutation Ulam distance at least $1$. -/
theorem Equiv.Perm.one_le_ulamDist_of_ne {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : σ ≠ τ) :
    1 ≤ Equiv.Perm.ulamDist n σ τ :=
  UlamString.one_le_ulamDist_of_ne ((Equiv.Perm.toUlamString_injective n).ne h)

/-- The permutation Ulam distance is symmetric. -/
theorem Equiv.Perm.ulamDist_comm (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.ulamDist n σ τ = Equiv.Perm.ulamDist n τ σ :=
  UlamString.ulamDist_comm (σ.toUlamString n) (τ.toUlamString n)

/-- The permutation Ulam distance satisfies the triangle inequality. -/
theorem Equiv.Perm.ulamDist_triangle (n : ℕ) (σ τ ρ : Equiv.Perm (Fin n)) :
    Equiv.Perm.ulamDist n σ ρ ≤ Equiv.Perm.ulamDist n σ τ + Equiv.Perm.ulamDist n τ ρ :=
  UlamString.ulamDist_triangle (σ.toUlamString n) (τ.toUlamString n) (ρ.toUlamString n)

/-- Type synonym around `Equiv.Perm` on `Fin` $n$ equipping the symmetric group $\mathfrak{S}_n$
with the permutation Ulam metric (`MetricSpace`). -/
def PermUlam (n : ℕ) : Type := Equiv.Perm (Fin n)

namespace PermUlam

variable {n : ℕ}

/-- The identity permutation inhabits `PermUlam`. -/
instance instInhabited : Inhabited (PermUlam n) := ⟨(1 : Equiv.Perm (Fin n))⟩

/-- Nontriviality of `PermUlam` whenever `Equiv.Perm` on `Fin` $n$ is nontrivial ($n \ge 2$). -/
instance instNontrivial [Nontrivial (Equiv.Perm (Fin n))] : Nontrivial (PermUlam n) :=
  inferInstanceAs <| Nontrivial (Equiv.Perm (Fin n))

/-- Equivalence wrapping a permutation in `Equiv.Perm` on `Fin` $n$ into `PermUlam`. -/
@[match_pattern] def toPermUlam : Equiv.Perm (Fin n) ≃ PermUlam n := Equiv.refl _

/-- Equivalence unwrapping an element of `PermUlam` back to `Equiv.Perm` on `Fin` $n$. -/
@[match_pattern] def ofPermUlam : PermUlam n ≃ Equiv.Perm (Fin n) := Equiv.refl _

/-- Inverse of `PermUlam.toPermUlam`. -/
@[simp, grind =] theorem toPermUlam_symm_eq : (@toPermUlam n).symm = ofPermUlam := rfl

/-- Inverse of `PermUlam.ofPermUlam`. -/
@[simp, grind =] theorem ofPermUlam_symm_eq : (@ofPermUlam n).symm = toPermUlam := rfl

/-- Wrapping after unwrapping on `PermUlam` is the identity. -/
@[simp, grind =] theorem toPermUlam_ofPermUlam (σ : PermUlam n) : toPermUlam (ofPermUlam σ) = σ :=
  rfl

/-- Unwrapping after wrapping on `PermUlam` is the identity. -/
@[simp, grind =] theorem ofPermUlam_toPermUlam (σ : Equiv.Perm (Fin n)) :
    ofPermUlam (toPermUlam σ) = σ := rfl

/-- Injectivity equivalence for `PermUlam.toPermUlam`. -/
theorem toPermUlam_inj {σ τ : Equiv.Perm (Fin n)} : toPermUlam σ = toPermUlam τ ↔ σ = τ := Iff.rfl

/-- Injectivity equivalence for `PermUlam.ofPermUlam`. -/
theorem ofPermUlam_inj {σ τ : PermUlam n} : ofPermUlam σ = ofPermUlam τ ↔ σ = τ := Iff.rfl

/-- Decidable equality on `PermUlam` via underlying permutations. -/
instance instDecidableEq : DecidableEq (PermUlam n) :=
  fun σ τ ↦ decidable_of_iff (ofPermUlam σ = ofPermUlam τ) ofPermUlam_inj

/-- Canonical one-line word map from `PermUlam` into `UlamString` over `Fin` $n$. -/
def toUlamString (σ : PermUlam n) : UlamString (Fin n) := (ofPermUlam σ).toUlamString n

/-- Unfolding formula for `PermUlam.toUlamString`. -/
@[simp, grind =] theorem toUlamString_apply (σ : PermUlam n) :
    σ.toUlamString = (ofPermUlam σ).toUlamString n := rfl

/-- Evaluation of `PermUlam.toUlamString` on wrapped permutations. -/
@[grind =] theorem toUlamString_toPermUlam (σ : Equiv.Perm (Fin n)) :
    (toPermUlam σ).toUlamString = σ.toUlamString n := rfl

/-- Distance on `PermUlam` given by `Equiv.Perm.ulamDist`. -/
instance instDist : Dist (PermUlam n) where
  dist σ τ := Equiv.Perm.ulamDist n (ofPermUlam σ) (ofPermUlam τ)

/-- Distance on `PermUlam` unfolds to `Equiv.Perm.ulamDist` on underlying permutations. -/
@[simp, grind =] lemma dist_eq (σ τ : PermUlam n) :
    dist σ τ = Equiv.Perm.ulamDist n (ofPermUlam σ) (ofPermUlam τ) := rfl

/-- Pseudo-metric space structure on `PermUlam`. -/
instance instPseudoMetricSpace : PseudoMetricSpace (PermUlam n) where
  dist_self σ := Equiv.Perm.ulamDist_self n (ofPermUlam σ)
  dist_comm σ τ := Equiv.Perm.ulamDist_comm n (ofPermUlam σ) (ofPermUlam τ)
  dist_triangle σ τ ρ :=
    Equiv.Perm.ulamDist_triangle n (ofPermUlam σ) (ofPermUlam τ) (ofPermUlam ρ)

/-- Metric space structure on `PermUlam`. -/
instance instMetricSpace : MetricSpace (PermUlam n) where
  eq_of_dist_eq_zero h := ofPermUlam_inj.mp (Equiv.Perm.ulamDist_eq_zero.mp h)

/-- The canonical one-line word map `PermUlam.toUlamString` from `PermUlam` into `UlamString`
over `Fin` $n$ is an isometry. -/
theorem isometry_toUlamString : Isometry (@toUlamString n) := Isometry.of_dist_eq fun _ _ ↦ rfl

end PermUlam

end PermUlamMetricSpace

section BinaryIndicatorHelpers

namespace UlamString

private lemma decide_ne_zero_eq_iff_of_eq_zero_or_one {ι R : Type*} [Zero R] [One R] [DecidableEq R]
    {x y : ι → R} (hx : ∀ i, x i = 0 ∨ x i = 1) (hy : ∀ i, y i = 0 ∨ y i = 1) (i : ι) :
    decide (x i ≠ 0) = decide (y i ≠ 0) ↔ x i = y i := by
  by_cases h10 : (1 : R) = 0
  · rcases hx i with hx0 | hx1 <;> rcases hy i with hy0 | hy1 <;> simp_all
  · have h01 : (0 : R) ≠ 1 := Ne.symm h10
    rcases hx i with hx0 | hx1 <;> rcases hy i with hy0 | hy1 <;> simp_all

private lemma hammingDist_decide_ne_zero_of_eq_zero_or_one {ι R : Type*} [Fintype ι] [Zero R]
    [One R] [DecidableEq R] {x y : ι → R} (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hy : ∀ i, y i = 0 ∨ y i = 1) :
    hammingDist (fun i ↦ decide (x i ≠ 0)) (fun i ↦ decide (y i ≠ 0)) = hammingDist x y := by
  by_cases h10 : (1 : R) = 0
  · have hxy : x = y := funext fun i ↦ by
      rcases hx i with hx0 | hx1 <;> rcases hy i with hy0 | hy1 <;> simp_all
    subst hxy
    simp
  · apply le_antisymm
    · exact hammingDist_comp_le_hammingDist (fun _ (r : R) ↦ decide (r ≠ 0))
    · have hite {z : ι → R} (hz : ∀ i, z i = 0 ∨ z i = 1) :
          z = fun i ↦ if decide (z i ≠ 0) then (1 : R) else 0 := funext fun i ↦ by
        rcases hz i with hz0 | hz1
        · simp [hz0]
        · simp [hz1, h10]
      conv_lhs => rw [hite hx, hite hy]
      exact hammingDist_comp_le_hammingDist (fun _ (b : Bool) ↦ if b then (1 : R) else 0)

end UlamString

end BinaryIndicatorHelpers

section UlamEmbedding

namespace UlamString

variable {α : Type*}

/-- Two-character coordinate block $[(i, \mathrm{false}, a), (i, \mathrm{true}, a)]$ used at
coordinate $i$ in the Ulam embedding. -/
def block {n : ℕ} (i : Fin n) (a : α) : List (Fin n × Bool × α) :=
  [(i, false, a), (i, true, a)]

/-- Definitional unfolding of `UlamString.block`. -/
lemma block_def {n : ℕ} (i : Fin n) (a : α) :
    block i a = [(i, false, a), (i, true, a)] := rfl

@[simp, grind =]
lemma length_block {n : ℕ} (i : Fin n) (a : α) : (block i a).length = 2 := rfl

@[simp, grind =]
lemma mem_block {n : ℕ} {i : Fin n} {a : α} {p : Fin n × Bool × α} :
    p ∈ block i a ↔ p = (i, false, a) ∨ p = (i, true, a) := by
  simp [block_def]

private lemma fst_of_mem_block {n : ℕ} {i : Fin n} {a : α} {p : Fin n × Bool × α}
    (hp : p ∈ block i a) : p.1 = i := by
  rcases mem_block.mp hp with rfl | rfl <;> rfl

lemma nodup_block {n : ℕ} (i : Fin n) (a : α) : (block i a).Nodup := by
  simp [block_def]

private lemma editDist_block_le [DecidableEq α] {n : ℕ} (i : Fin n) (a b : α) :
    List.editDist (block i a) (block i b) ≤ if a ≠ b then 2 else 0 := by
  split_ifs with hab
  · simpa [block_def] using List.editDist_le_max_length (block i a) (block i b)
  · push Not at hab
    subst hab
    simp

/-- Auxiliary `List.flatMap` construction for the Ulam embedding over an arbitrary coordinate
list $l$ in $\mathrm{Fin}\,n$. -/
def hammingToListAux {n : ℕ} (l : List (Fin n)) (x : Fin n → α) : List (Fin n × Bool × α) :=
  l.flatMap (fun i ↦ block i (x i))

/-- Definitional unfolding of `UlamString.hammingToListAux`. -/
lemma hammingToListAux_def {n : ℕ} (l : List (Fin n)) (x : Fin n → α) :
    hammingToListAux l x = l.flatMap (fun i ↦ block i (x i)) := rfl

@[simp, grind =]
lemma hammingToListAux_nil {n : ℕ} (x : Fin n → α) : hammingToListAux [] x = [] := rfl

@[simp, grind =]
lemma hammingToListAux_cons {n : ℕ} (i : Fin n) (l : List (Fin n)) (x : Fin n → α) :
    hammingToListAux (i :: l) x = block i (x i) ++ hammingToListAux l x := rfl

private lemma fst_mem_of_mem_hammingToListAux {n : ℕ} {l : List (Fin n)} {x : Fin n → α}
    {p : Fin n × Bool × α} (hp : p ∈ hammingToListAux l x) : p.1 ∈ l := by
  rw [hammingToListAux_def, List.mem_flatMap] at hp
  rcases hp with ⟨i, hi, hp⟩
  exact fst_of_mem_block hp ▸ hi

@[simp, grind =]
lemma length_hammingToListAux {n : ℕ} (l : List (Fin n)) (x : Fin n → α) :
    (hammingToListAux l x).length = 2 * l.length := by
  simp [hammingToListAux_def, List.length_flatMap, Nat.mul_comm]

private lemma nodup_hammingToListAux {n : ℕ} {l : List (Fin n)} (hl : l.Nodup) (x : Fin n → α) :
    (hammingToListAux l x).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rcases List.nodup_cons.mp hl with ⟨hi, hl'⟩
    rw [hammingToListAux_cons, List.nodup_append]
    refine ⟨nodup_block i (x i), ih hl', fun p hp1 q hp2 hpq ↦ hi ?_⟩
    subst hpq
    rw [← fst_of_mem_block hp1]
    exact fst_mem_of_mem_hammingToListAux hp2

private lemma editDist_hammingToListAux_le [DecidableEq α] {n : ℕ} (l : List (Fin n))
    (x y : Fin n → α) :
    List.editDist (hammingToListAux l x) (hammingToListAux l y) ≤
      2 * (l.filter (fun i ↦ decide (x i ≠ y i))).length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [hammingToListAux_cons, hammingToListAux_cons]
    have Happ := List.editDist_append_le (block i (x i)) (hammingToListAux l x)
      (block i (y i)) (hammingToListAux l y)
    have hblk := editDist_block_le i (x i) (y i)
    by_cases hxy : x i ≠ y i
    · have hflt : ((i :: l).filter (fun j ↦ decide (x j ≠ y j))).length =
          (l.filter (fun j ↦ decide (x j ≠ y j))).length + 1 := by simp [hxy]
      have hblk' : List.editDist (block i (x i)) (block i (y i)) ≤ 2 := by simpa [hxy] using hblk
      omega
    · have hflt : ((i :: l).filter (fun j ↦ decide (x j ≠ y j))).length =
          (l.filter (fun j ↦ decide (x j ≠ y j))).length := by simp [hxy]
      have hblk' : List.editDist (block i (x i)) (block i (y i)) ≤ 0 := by simpa [hxy] using hblk
      omega

/-- Explicit embedding $\eta: (\mathrm{Fin}\,n \to \alpha) \to \mathrm{List}\,(\mathrm{Fin}\,n
\times \mathrm{Bool} \times \alpha)$ sending each vector $x$ to the duplicate-free word of
length $2n$ obtained by concatenating $[(i, \mathrm{false}, x_i), (i, \mathrm{true}, x_i)]$ over
$i \in \mathrm{Fin}\,n$. -/
def hammingToList (n : ℕ) (x : Fin n → α) : List (Fin n × Bool × α) :=
  hammingToListAux (List.finRange n) x

/-- Definitional unfolding of `UlamString.hammingToList`. -/
lemma hammingToList_def (n : ℕ) (x : Fin n → α) :
    hammingToList n x = hammingToListAux (List.finRange n) x := rfl

/-- Every word produced by `UlamString.hammingToList` at dimension $n$ has length $2n$. -/
@[simp, grind =]
lemma length_hammingToList (n : ℕ) (x : Fin n → α) :
    (hammingToList n x).length = 2 * n := by
  rw [hammingToList_def, length_hammingToListAux, List.length_finRange]

/-- Every word produced by `UlamString.hammingToList` is duplicate-free (`List.Nodup`). -/
lemma nodup_hammingToList (n : ℕ) (x : Fin n → α) : (hammingToList n x).Nodup :=
  nodup_hammingToListAux (List.nodup_finRange n) x

@[simp, grind =]
lemma mem_hammingToList {n : ℕ} {x : Fin n → α} {p : Fin n × Bool × α} :
    p ∈ hammingToList n x ↔ p.2.2 = x p.1 := by
  rcases p with ⟨i, b, a⟩
  simp only [hammingToList_def, hammingToListAux_def, List.mem_flatMap, List.mem_finRange, true_and,
    mem_block, Prod.mk.injEq]
  refine ⟨?_, fun ha ↦ ⟨i, ?_⟩⟩
  · rintro ⟨j, ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩⟩ <;> rfl
  · cases b <;> simp [ha]

/-- For every $n$, the map `UlamString.hammingToList` at dimension $n$ is injective. -/
lemma hammingToList_injective (n : ℕ) :
    Function.Injective (hammingToList n : (Fin n → α) → List (Fin n × Bool × α)) := by
  intro x y hxy
  ext i
  have hmem : (i, false, x i) ∈ hammingToList n x := by simp
  rw [hxy, mem_hammingToList] at hmem
  exact hmem

private lemma length_filter_finRange_ne [DecidableEq α] (n : ℕ) (x y : Fin n → α) :
    ((List.finRange n).filter (fun i ↦ decide (x i ≠ y i))).length = hammingDist x y := by
  have hnodup : ((List.finRange n).filter (fun i ↦ decide (x i ≠ y i))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  have hset : ((List.finRange n).filter (fun i ↦ decide (x i ≠ y i))).toFinset =
      Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i) := by
    ext i
    simp
  rw [hset]
  rfl

private lemma editDist_hammingToList_le [DecidableEq α] (n : ℕ) (x y : Fin n → α) :
    List.editDist (hammingToList n x) (hammingToList n y) ≤ 2 * hammingDist x y := by
  rw [← length_filter_finRange_ne n x y]
  exact editDist_hammingToListAux_le (List.finRange n) x y

private lemma two_mul_hammingDist_le_editDist_hammingToList [DecidableEq α] (n : ℕ)
    (x y : Fin n → α) :
    2 * hammingDist x y ≤ List.editDist (hammingToList n x) (hammingToList n y) := by
  let D : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i ≠ y i)
  let B : Finset Bool := Finset.univ
  let g : Fin n × Bool → Fin n × Bool × α := fun p ↦ (p.1, p.2, x p.1)
  have hg_inj : Function.Injective g := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  have hsub : (D ×ˢ B).image g ⊆
      (hammingToList n x).toFinset \ (hammingToList n y).toFinset := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨i, b⟩, hib, rfl⟩
    have hi : x i ≠ y i := (Finset.mem_filter.mp (Finset.mem_product.mp hib).1).2
    simp [g, hi]
  have hD : D.card = hammingDist x y := rfl
  have hB : B.card = Fintype.card Bool := rfl
  have hcard : ((D ×ˢ B).image g).card = 2 * hammingDist x y := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_product, hD, hB, Fintype.card_bool,
      mul_comm]
  calc 2 * hammingDist x y
      = ((D ×ˢ B).image g).card := hcard.symm
    _ ≤ ((hammingToList n x).toFinset \ (hammingToList n y).toFinset).card :=
        Finset.card_le_card hsub
    _ ≤ List.editDist (hammingToList n x) (hammingToList n y) :=
        List.card_toFinset_sdiff_le_editDist _ _

/-- Exact scaling formula for `UlamString.hammingToList`: for all $x, y \in
\alpha^{\mathrm{Fin}\,n}$, $\mathrm{ED}(\eta(x), \eta(y)) = 2 \cdot d_H(x, y)$. -/
@[simp, grind =]
theorem editDist_hammingToList [DecidableEq α] (n : ℕ) (x y : Fin n → α) :
    List.editDist (hammingToList n x) (hammingToList n y) = 2 * hammingDist x y :=
  le_antisymm (editDist_hammingToList_le n x y)
    (two_mul_hammingDist_le_editDist_hammingToList n x y)

/-- Bundled Ulam-metric embedding $\eta$ (`UlamString.ofHamming`) mapping vectors in
$\mathrm{Fin}\,n \to \alpha$ into duplicate-free words (`UlamString`) of length $2n$ over
$\mathrm{Fin}\,n \times \mathrm{Bool} \times \alpha$. -/
def ofHamming (n : ℕ) (x : Fin n → α) : UlamString (Fin n × Bool × α) :=
  mk (hammingToList n x) (nodup_hammingToList n x)

/-- Definitional unfolding of `UlamString.ofHamming`. -/
lemma ofHamming_def (n : ℕ) (x : Fin n → α) :
    ofHamming n x = mk (hammingToList n x) (nodup_hammingToList n x) := rfl

@[simp, grind =]
lemma toList_ofHamming (n : ℕ) (x : Fin n → α) :
    (ofHamming n x).toList = hammingToList n x := rfl

/-- For every $n$, the bundled Ulam embedding `UlamString.ofHamming` is injective. -/
lemma ofHamming_injective (n : ℕ) :
    Function.Injective (ofHamming n : (Fin n → α) → UlamString (Fin n × Bool × α)) :=
  fun _ _ hxy ↦ hammingToList_injective n (congrArg toList hxy)

/-- For all vectors $x, y: \mathrm{Fin}\,n \to \alpha$, the Ulam distance `UlamString.ulamDist`
between their images under `UlamString.ofHamming` is twice their Hamming distance `hammingDist`. -/
@[simp, grind =]
theorem ulamDist_ofHamming [DecidableEq α] (n : ℕ) (x y : Fin n → α) :
    ulamDist (ofHamming n x) (ofHamming n y) = 2 * (hammingDist x y : ℝ) := by
  rw [ulamDist_apply, toList_ofHamming, toList_ofHamming, editDist_hammingToList,
    Nat.cast_mul, Nat.cast_ofNat]

/-- Metric-space scaling formula between `Hamming` and `UlamString`: `UlamString.ofHamming` scales
the metric-space distance `dist` on `Hamming` over `Fin` $n$ by an exact factor of $2$. -/
theorem dist_ofHamming_hamming [DecidableEq α] (n : ℕ)
    (x y : Hamming (fun _ : Fin n ↦ α)) :
    dist (ofHamming n (Hamming.ofHamming x))
      (ofHamming n (Hamming.ofHamming y)) = 2 * dist x y := by
  rw [dist_eq, ulamDist_ofHamming, Hamming.dist_eq_hammingDist]

end UlamString

end UlamEmbedding

section UlamBinaryAndPermEmbedding

namespace UlamString

/-- For any two permutations $\sigma, \tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$, the Ulam distance
`UlamString.ulamDist` between their images under `UlamString.ofHamming` is twice their permutation
Hamming distance `hammingDist ⇑σ ⇑τ`. -/
theorem ulamDist_ofHamming_perm (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    ulamDist (ofHamming n ⇑σ) (ofHamming n ⇑τ) = 2 * (hammingDist ⇑σ ⇑τ : ℝ) :=
  ulamDist_ofHamming n ⇑σ ⇑τ

/-- Finite-alphabet Ulam-metric embedding $\eta_{\mathrm{bin}}$ (`UlamString.ofBinaryVec`) mapping
vectors in $R^n$ over any type $R$ with `Zero` and `DecidableEq` into duplicate-free words
(`UlamString`) of length $2n$ over $\mathrm{Fin}\,n \times \mathrm{Bool} \times \mathrm{Bool}$ of
cardinality $4n$. -/
def ofBinaryVec {R : Type*} [Zero R] [DecidableEq R] (n : ℕ) (x : Fin n → R) :
    UlamString (Fin n × Bool × Bool) :=
  ofHamming n (fun i ↦ decide (x i ≠ 0))

/-- Definitional unfolding of `UlamString.ofBinaryVec`. -/
lemma ofBinaryVec_def {R : Type*} [Zero R] [DecidableEq R] (n : ℕ) (x : Fin n → R) :
    ofBinaryVec n x = ofHamming n (fun i ↦ decide (x i ≠ 0)) := rfl

@[simp, grind =]
lemma toList_ofBinaryVec {R : Type*} [Zero R] [DecidableEq R] (n : ℕ) (x : Fin n → R) :
    (ofBinaryVec n x).toList = hammingToList n (fun i ↦ decide (x i ≠ 0)) := rfl

/-- Every word produced by `UlamString.ofBinaryVec` at dimension $n$ has length $2n$. -/
theorem length_ofBinaryVec {R : Type*} [Zero R] [DecidableEq R] (n : ℕ) (x : Fin n → R) :
    (ofBinaryVec n x).toList.length = 2 * n := by
  simp

/-- Over any type $R$ with `Zero`, `One`, and `DecidableEq`, for all $\{0, 1\}$-valued vectors
$x, y: \mathrm{Fin}\,n \to R$, the Ulam distance `UlamString.ulamDist` between their images under
`UlamString.ofBinaryVec` equals twice their `hammingDist`. -/
theorem ulamDist_ofBinaryVec_eq_two_mul_hammingDist {R : Type*} [Zero R] [One R]
    [DecidableEq R] {n : ℕ} {x y : Fin n → R} (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hy : ∀ i, y i = 0 ∨ y i = 1) :
    ulamDist (ofBinaryVec n x) (ofBinaryVec n y) = 2 * (hammingDist x y : ℝ) := by
  rw [ofBinaryVec_def, ofBinaryVec_def, ulamDist_ofHamming,
    hammingDist_decide_ne_zero_of_eq_zero_or_one hx hy]

/-- Over any type $R$ with `Zero`, `One`, and `DecidableEq`, for all $\{0, 1\}$-valued vectors
$x, y: \mathrm{Fin}\,n \to R$, the metric-space distance `dist` in `UlamString` between their
images under `UlamString.ofBinaryVec` equals twice their `hammingDist`. -/
theorem dist_ofBinaryVec_eq_two_mul_hammingDist {R : Type*} [Zero R] [One R]
    [DecidableEq R] {n : ℕ} {x y : Fin n → R} (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hy : ∀ i, y i = 0 ∨ y i = 1) :
    dist (ofBinaryVec n x) (ofBinaryVec n y) = 2 * (hammingDist x y : ℝ) :=
  ulamDist_ofBinaryVec_eq_two_mul_hammingDist hx hy

/-- Over any type $R$ with `Zero`, `One`, and `DecidableEq`, `UlamString.ofBinaryVec` is injective
on the binary hypercube $\{x: \mathrm{Fin}\,n \to R \mid \forall i,\; x_i = 0 \lor x_i = 1\}$. -/
theorem injOn_ofBinaryVec {R : Type*} [Zero R] [One R] [DecidableEq R] (n : ℕ) :
    Set.InjOn (ofBinaryVec n) {x : Fin n → R | ∀ i, x i = 0 ∨ x i = 1} := by
  intro x hx y hy hxy
  have hdec := ofHamming_injective n hxy
  ext i
  exact (decide_ne_zero_eq_iff_of_eq_zero_or_one hx hy i).mp (congrFun hdec i)

/-- Impossibility theorem showing that words of length at most $n$ cannot scale Hamming distance
by a factor of $2$: over any type $R$ with `Zero`, `One`, `NeZero`, and `DecidableEq`, for every
$n \ge 1$ and every alphabet $\alpha$ with decidable equality, there is no map $\eta:
(\mathrm{Fin}\,n \to R) \to \mathrm{List}\,\alpha$ mapping $\{0, 1\}$-valued vectors to words of
length at most $n$ such that $\mathrm{ED}_{\mathbb{R}}(\eta(x), \eta(y)) = 2\,d_H(x, y)$ for all
$x, y \in \{0, 1\}^n$. -/
theorem not_exists_length_n_scale_two_editDist_hammingDist {R : Type*} [Zero R] [One R]
    [NeZero (1 : R)] [DecidableEq R] {α : Type*} [DecidableEq α] {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ η : (Fin n → R) → List α,
      (∀ x, (∀ i, x i = 0 ∨ x i = 1) → (η x).length ≤ n) ∧
      (∀ x y, (∀ i, x i = 0 ∨ x i = 1) → (∀ i, y i = 0 ∨ y i = 1) →
        List.editDistReal (η x) (η y) = 2 * (hammingDist x y : ℝ)) := by
  rintro ⟨η, hlen, hscale⟩
  let x₀ : Fin n → R := fun _ ↦ 0
  let x₁ : Fin n → R := fun _ ↦ 1
  have hx₀ : ∀ i, x₀ i = 0 ∨ x₀ i = 1 := fun _ ↦ Or.inl rfl
  have hx₁ : ∀ i, x₁ i = 0 ∨ x₁ i = 1 := fun _ ↦ Or.inr rfl
  have hham : (hammingDist x₀ x₁ : ℝ) = (n : ℝ) := by
    have hnat : hammingDist x₀ x₁ = n := by simp [hammingDist, x₀, x₁, zero_ne_one]
    exact_mod_cast hnat
  have hed : List.editDist (η x₀) (η x₁) ≤ n :=
    (List.editDist_le_max_length (η x₀) (η x₁)).trans (max_le (hlen x₀ hx₀) (hlen x₁ hx₁))
  have hedR : List.editDistReal (η x₀) (η x₁) ≤ (n : ℝ) := by
    rw [List.editDistReal_def]
    exact_mod_cast hed
  have hsc := hscale x₀ x₁ hx₀ hx₁
  rw [hham] at hsc
  have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  linarith

end UlamString

end UlamBinaryAndPermEmbedding
