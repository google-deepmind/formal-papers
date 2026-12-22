module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Rooted Ulam–Harris Tree Graphs, Truncation, and Vertex Immunization

This module develops the combinatorial and graph-theoretic foundations of Galton–Watson
genealogical trees on the canonical Ulam–Harris word space `List ℕ`:

1. **Ulam–Harris configurations, subtree shifts, aliveness, subtrees, and truncations**:
   subtree shift `ProbabilityTheory.ulamHarrisShift`, recursive aliveness predicate
   `ProbabilityTheory.ulamHarrisAlive` and vertex set `ProbabilityTheory.ulamHarrisAliveSet`,
   concatenation and snoc characterizations, prefix closure, strict-prefix locality, rooted subtree
   inclusion `ProbabilityTheory.IsRootedUlamHarrisSubtree`, indicator degree truncation
   `ProbabilityTheory.truncOffspringConfig`, and additive degree shift
   `ProbabilityTheory.shiftOffspringConfig`.
2. **Rooted Ulam–Harris `SimpleGraph` trees and vertex immunization**:
   ambient genealogical graph `ProbabilityTheory.ulamHarrisGraph`, configuration graph
   `ProbabilityTheory.configTreeGraph`, induced alive tree `ProbabilityTheory.aliveTreeGraph`
   rooted at `ProbabilityTheory.aliveRoot`, computable local finiteness, exact vertex degrees,
   acyclicity and tree structure (`SimpleGraph.IsTree`), exact geodesic distances $|u|$ from the
   root, monotone and subtree graph embeddings (`ProbabilityTheory.aliveTreeGraphMonoEmb`,
   `ProbabilityTheory.subtreeAliveEmb`), and high-degree vertex immunization
   (`ProbabilityTheory.immunizedAliveSet`, `ProbabilityTheory.immunizedTreeGraph`).

## Main declarations

- `ProbabilityTheory.ulamHarrisShift`, `ProbabilityTheory.ulamHarrisAlive`,
  `ProbabilityTheory.ulamHarrisAliveSet`: subtree shift and recursive aliveness on `List ℕ → ℕ`.
- `ProbabilityTheory.IsRootedUlamHarrisSubtree`, `ProbabilityTheory.truncOffspringConfig`,
  `ProbabilityTheory.shiftOffspringConfig`: rooted Ulam–Harris subtrees, indicator degree
  truncation, and additive degree shift.
- `ProbabilityTheory.ulamHarrisGraph`, `ProbabilityTheory.configTreeGraph`,
  `ProbabilityTheory.configTreeNeighborFinset_def`, `ProbabilityTheory.aliveRoot`,
  `ProbabilityTheory.aliveTreeGraph`, `ProbabilityTheory.aliveTreeGraphMonoEmb`,
  `ProbabilityTheory.subtreeAliveEmb`: ambient and alive Ulam–Harris tree graphs and canonical
  graph embeddings.
- `ProbabilityTheory.immunizedAliveSet`, `ProbabilityTheory.immunizedTreeGraph`,
  `ProbabilityTheory.immunizedToTruncEmb`, `ProbabilityTheory.immunizedToAliveEmb`: vertex
  immunization at degree cutoff $t$ and bounded-degree tree structure.

## References

* Moumanti Podder, Dhruv Bhasin, *Combinatorial games on Galton-Watson trees involving
  several-generation-jump moves*, arXiv:2205.02124 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Finset MeasureTheory

/-! ### 1. Ulam–Harris configurations, shifts, aliveness, subtrees, and truncations -/

section UlamHarrisConfigs

/-- Subtree shift $\theta_v \omega$ of $\omega : \mathrm{List}\;\mathbb{N} \to \mathbb{N}$
at a word $v \in \mathrm{List}\;\mathbb{N}$, defined by
$(\theta_v \omega)(u) = \omega(v \mathbin{++} u)$. -/
def ulamHarrisShift (v : List ℕ) (ω : List ℕ → ℕ) : List ℕ → ℕ :=
  fun u ↦ ω (v ++ u)

/-- Definitional unfolding of `ProbabilityTheory.ulamHarrisShift`. -/
theorem ulamHarrisShift_def (v : List ℕ) (ω : List ℕ → ℕ) :
    ulamHarrisShift v ω = fun u ↦ ω (v ++ u) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ulamHarrisShift`. -/
@[simp, grind =]
theorem ulamHarrisShift_apply (v : List ℕ) (ω : List ℕ → ℕ) (u : List ℕ) :
    ulamHarrisShift v ω u = ω (v ++ u) := rfl

/-- Shifting a reproduction configuration at the root $[]$ is the identity. -/
@[simp, grind =]
theorem ulamHarrisShift_nil (ω : List ℕ → ℕ) :
    ulamHarrisShift [] ω = ω := rfl

/-- Composition law for `ProbabilityTheory.ulamHarrisShift`:
$\theta_{v \mathbin{++} w} \omega = \theta_w (\theta_v \omega)$. -/
@[simp, grind =]
theorem ulamHarrisShift_append (v w : List ℕ) (ω : List ℕ → ℕ) :
    ulamHarrisShift (v ++ w) ω = ulamHarrisShift w (ulamHarrisShift v ω) := by
  ext; simp [List.append_assoc]

/-- Measurability of `ProbabilityTheory.ulamHarrisShift` with respect to the product
$\sigma$-algebra on $\mathrm{List}\;\mathbb{N} \to \mathbb{N}$. -/
@[fun_prop]
theorem measurable_ulamHarrisShift (v : List ℕ) : Measurable (ulamHarrisShift v) :=
  measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (v ++ u)

/-- Recursive aliveness predicate for Ulam–Harris words under a reproduction configuration
$\omega : \mathrm{List}\;\mathbb{N} \to \mathbb{N}$: the root $[]$ is always alive, and $i :: u$ is
alive if and only if $i < \omega([])$ and $u$ is alive under $\theta_{[i]} \omega$. -/
def ulamHarrisAlive (ω : List ℕ → ℕ) : List ℕ → Bool
  | [] => true
  | i :: u => decide (i < ω []) && ulamHarrisAlive (ulamHarrisShift [i] ω) u

/-- The root word $[]$ is always alive under `ProbabilityTheory.ulamHarrisAlive`. -/
@[simp, grind =]
theorem ulamHarrisAlive_nil (ω : List ℕ → ℕ) : ulamHarrisAlive ω [] = true := rfl

/-- Recursive step of `ProbabilityTheory.ulamHarrisAlive` on a nonempty word $i :: u$. -/
@[simp, grind =]
theorem ulamHarrisAlive_cons (ω : List ℕ → ℕ) (i : ℕ) (u : List ℕ) :
    ulamHarrisAlive ω (i :: u) =
      (decide (i < ω []) && ulamHarrisAlive (ulamHarrisShift [i] ω) u) := rfl

/-- The set $\mathcal{T}(\omega) = \{u \in \mathrm{List}\;\mathbb{N} \mid
\mathrm{ulamHarrisAlive}\;\omega\;u = \mathrm{true}\}$ of alive Ulam–Harris words under $\omega$. -/
def ulamHarrisAliveSet (ω : List ℕ → ℕ) : Set (List ℕ) :=
  {u | ulamHarrisAlive ω u = true}

/-- Definitional unfolding of `ProbabilityTheory.ulamHarrisAliveSet`. -/
theorem ulamHarrisAliveSet_def (ω : List ℕ → ℕ) :
    ulamHarrisAliveSet ω = {u | ulamHarrisAlive ω u = true} := rfl

/-- Membership characterization for `ProbabilityTheory.ulamHarrisAliveSet`. -/
@[simp, grind =]
theorem mem_ulamHarrisAliveSet_iff {ω : List ℕ → ℕ} {u : List ℕ} :
    u ∈ ulamHarrisAliveSet ω ↔ ulamHarrisAlive ω u = true := Iff.rfl

/-- The root $[]$ is always alive in $\mathcal{T}(\omega)$. -/
theorem nil_mem_ulamHarrisAliveSet (ω : List ℕ → ℕ) : [] ∈ ulamHarrisAliveSet ω := rfl

/-- Concatenation decomposition of `ProbabilityTheory.ulamHarrisAlive`: $v \mathbin{++} u$ is alive
under $\omega$ if and only if $v$ is alive under $\omega$ and $u$ is alive under
$\theta_v \omega$. -/
@[simp, grind =]
theorem ulamHarrisAlive_append (ω : List ℕ → ℕ) (v u : List ℕ) :
    ulamHarrisAlive ω (v ++ u) =
      (ulamHarrisAlive ω v && ulamHarrisAlive (ulamHarrisShift v ω) u) := by
  induction v generalizing ω with
  | nil => simp
  | cons i w ih =>
    simp only [List.cons_append, ulamHarrisAlive_cons, Bool.and_assoc]
    rw [ih (ulamHarrisShift [i] ω), ← ulamHarrisShift_append, List.singleton_append]

/-- Snoc (child) characterization of `ProbabilityTheory.ulamHarrisAlive`: the $i$-th child
$u \mathbin{++} [i]$ of $u$ is alive under $\omega$ if and only if $u$ is alive under $\omega$ and
$i < \omega(u)$. -/
@[grind =]
theorem ulamHarrisAlive_snoc (ω : List ℕ → ℕ) (u : List ℕ) (i : ℕ) :
    ulamHarrisAlive ω (u ++ [i]) = (ulamHarrisAlive ω u && decide (i < ω u)) := by
  rw [ulamHarrisAlive_append, ulamHarrisAlive_cons, ulamHarrisAlive_nil, Bool.and_true,
    ulamHarrisShift_apply, List.append_nil]

/-- Concatenation characterization of membership in $\mathcal{T}(\omega)$. -/
theorem mem_ulamHarrisAliveSet_append_iff {ω : List ℕ → ℕ} {v u : List ℕ} :
    v ++ u ∈ ulamHarrisAliveSet ω ↔
      v ∈ ulamHarrisAliveSet ω ∧ u ∈ ulamHarrisAliveSet (ulamHarrisShift v ω) := by
  rw [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_append, Bool.and_eq_true]; rfl

/-- Child characterization of membership in $\mathcal{T}(\omega)$. -/
theorem mem_ulamHarrisAliveSet_snoc_iff {ω : List ℕ → ℕ} {u : List ℕ} {i : ℕ} :
    u ++ [i] ∈ ulamHarrisAliveSet ω ↔ u ∈ ulamHarrisAliveSet ω ∧ i < ω u := by
  rw [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_snoc, Bool.and_eq_true, decide_eq_true_eq]; rfl

/-- Prefix closure of `ProbabilityTheory.ulamHarrisAlive`: any prefix of an alive word is alive. -/
theorem ulamHarrisAlive_of_prefix {ω : List ℕ → ℕ} {u v : List ℕ} (huv : u <+: v)
    (hv : ulamHarrisAlive ω v = true) : ulamHarrisAlive ω u = true := by
  rcases huv with ⟨w, rfl⟩
  rw [ulamHarrisAlive_append, Bool.and_eq_true] at hv
  exact hv.1

/-- Prefix closure of `ProbabilityTheory.ulamHarrisAliveSet`: any prefix of a word in
$\mathcal{T}(\omega)$ lies in $\mathcal{T}(\omega)$. -/
theorem mem_ulamHarrisAliveSet_of_prefix {ω : List ℕ → ℕ} {u v : List ℕ} (huv : u <+: v)
    (hv : v ∈ ulamHarrisAliveSet ω) : u ∈ ulamHarrisAliveSet ω :=
  ulamHarrisAlive_of_prefix huv hv

/-- Strict-prefix locality of `ProbabilityTheory.ulamHarrisAlive`: whether $u$ is alive depends
only on $\omega(w)$ for words $w$ of length strictly less than $|u|$. -/
theorem ulamHarrisAlive_congr_of_length_lt {ω₁ ω₂ : List ℕ → ℕ} {u : List ℕ}
    (h : ∀ w : List ℕ, w.length < u.length → ω₁ w = ω₂ w) :
    ulamHarrisAlive ω₁ u = ulamHarrisAlive ω₂ u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton v i ih =>
    rw [ulamHarrisAlive_snoc, ulamHarrisAlive_snoc,
      ih (fun w hw ↦ h w (hw.trans (by simp))), h v (by simp)]

/-- Monotonicity of `ProbabilityTheory.ulamHarrisAlive` under coordinatewise domination
$\omega_1 \le \omega_2$. -/
theorem ulamHarrisAlive_mono {ω₁ ω₂ : List ℕ → ℕ} (hle : ω₁ ≤ ω₂) {u : List ℕ}
    (hu : ulamHarrisAlive ω₁ u = true) : ulamHarrisAlive ω₂ u = true := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton v i ih =>
    rw [ulamHarrisAlive_snoc, Bool.and_eq_true, decide_eq_true_eq] at hu ⊢
    exact ⟨ih hu.1, lt_of_lt_of_le hu.2 (hle v)⟩

/-- Monotonicity of `ProbabilityTheory.ulamHarrisAliveSet` under coordinatewise domination. -/
theorem ulamHarrisAliveSet_mono {ω₁ ω₂ : List ℕ → ℕ} (hle : ω₁ ≤ ω₂) :
    ulamHarrisAliveSet ω₁ ⊆ ulamHarrisAliveSet ω₂ :=
  fun _ hu ↦ ulamHarrisAlive_mono hle hu

/-- A subset $S \subseteq \mathrm{List}\;\mathbb{N}$ is a rooted Ulam–Harris subtree of
$S' \subseteq \mathrm{List}\;\mathbb{N}$ if $[] \in S$, $S \subseteq S'$, and $S$ is closed under
prefixes. -/
def IsRootedUlamHarrisSubtree (S S' : Set (List ℕ)) : Prop :=
  [] ∈ S ∧ S ⊆ S' ∧ ∀ ⦃u v : List ℕ⦄, u <+: v → v ∈ S → u ∈ S

/-- Characterization of `ProbabilityTheory.IsRootedUlamHarrisSubtree`. -/
@[simp, grind =]
theorem isRootedUlamHarrisSubtree_iff {S S' : Set (List ℕ)} :
    IsRootedUlamHarrisSubtree S S' ↔
      [] ∈ S ∧ S ⊆ S' ∧ ∀ ⦃u v : List ℕ⦄, u <+: v → v ∈ S → u ∈ S := Iff.rfl

/-- Indicator-truncated reproduction configuration $\omega^{\le t}(u) =
\omega(u)\,\mathbf{1}_{\{\omega(u) \le t\}}$. -/
def truncOffspringConfig (t : ℕ) (ω : List ℕ → ℕ) : List ℕ → ℕ :=
  fun u ↦ if ω u ≤ t then ω u else 0

/-- Definitional unfolding of `ProbabilityTheory.truncOffspringConfig`. -/
theorem truncOffspringConfig_def (t : ℕ) (ω : List ℕ → ℕ) :
    truncOffspringConfig t ω = fun u ↦ if ω u ≤ t then ω u else 0 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.truncOffspringConfig`. -/
@[simp, grind =]
theorem truncOffspringConfig_apply (t : ℕ) (ω : List ℕ → ℕ) (u : List ℕ) :
    truncOffspringConfig t ω u = if ω u ≤ t then ω u else 0 := rfl

/-- Indicator truncation $\omega^{\le t}$ is coordinatewise bounded above by $\omega$. -/
theorem truncOffspringConfig_le (t : ℕ) (ω : List ℕ → ℕ) :
    truncOffspringConfig t ω ≤ ω := fun u ↦ by
  rw [truncOffspringConfig_apply]; split_ifs; exacts [le_rfl, Nat.zero_le _]

private lemma truncOffspringConfig_le_cutoff (t : ℕ) (ω : List ℕ → ℕ) (u : List ℕ) :
    truncOffspringConfig t ω u ≤ t := by
  rw [truncOffspringConfig_apply]; split_ifs with h; exacts [h, Nat.zero_le t]

/-- Subtree shifts commute with `ProbabilityTheory.truncOffspringConfig`:
$\theta_v(\omega^{\le t}) = (\theta_v \omega)^{\le t}$. -/
@[simp, grind =]
theorem ulamHarrisShift_truncOffspringConfig (v : List ℕ) (t : ℕ) (ω : List ℕ → ℕ) :
    ulamHarrisShift v (truncOffspringConfig t ω) =
      truncOffspringConfig t (ulamHarrisShift v ω) := rfl

/-- Degree-shifted reproduction configuration $\omega^{+m}(u) = \omega(u) + m$. -/
def shiftOffspringConfig (m : ℕ) (ω : List ℕ → ℕ) : List ℕ → ℕ :=
  fun u ↦ ω u + m

/-- Definitional unfolding of `ProbabilityTheory.shiftOffspringConfig`. -/
theorem shiftOffspringConfig_def (m : ℕ) (ω : List ℕ → ℕ) :
    shiftOffspringConfig m ω = fun u ↦ ω u + m := rfl

/-- Pointwise evaluation of `ProbabilityTheory.shiftOffspringConfig`. -/
@[simp, grind =]
theorem shiftOffspringConfig_apply (m : ℕ) (ω : List ℕ → ℕ) (u : List ℕ) :
    shiftOffspringConfig m ω u = ω u + m := rfl

/-- The degree-shifted configuration $\omega^{+m}$ dominates $\omega$ coordinatewise. -/
theorem le_shiftOffspringConfig (m : ℕ) (ω : List ℕ → ℕ) :
    ω ≤ shiftOffspringConfig m ω := fun u ↦ Nat.le_add_right (ω u) m

/-- Subtree shifts commute with `ProbabilityTheory.shiftOffspringConfig`:
$\theta_v(\omega^{+m}) = (\theta_v \omega)^{+m}$. -/
@[simp, grind =]
theorem ulamHarrisShift_shiftOffspringConfig (v : List ℕ) (m : ℕ) (ω : List ℕ → ℕ) :
    ulamHarrisShift v (shiftOffspringConfig m ω) =
      shiftOffspringConfig m (ulamHarrisShift v ω) := rfl

/-- The alive set of $\omega^{\le t}$ is a subset of $\mathcal{T}(\omega)$. -/
theorem ulamHarrisAliveSet_truncOffspringConfig_subset (t : ℕ) (ω : List ℕ → ℕ) :
    ulamHarrisAliveSet (truncOffspringConfig t ω) ⊆ ulamHarrisAliveSet ω :=
  ulamHarrisAliveSet_mono (truncOffspringConfig_le t ω)

/-- For every cutoff $t \in \mathbb{N}$ and configuration $\omega$, the truncated alive set
$\mathcal{T}(\omega^{\le t})$ is a rooted Ulam–Harris subtree of $\mathcal{T}(\omega)$. -/
theorem isRootedUlamHarrisSubtree_truncOffspringConfig (t : ℕ) (ω : List ℕ → ℕ) :
    IsRootedUlamHarrisSubtree
      (ulamHarrisAliveSet (truncOffspringConfig t ω)) (ulamHarrisAliveSet ω) :=
  ⟨nil_mem_ulamHarrisAliveSet _, ulamHarrisAliveSet_truncOffspringConfig_subset t ω,
    fun _ _ huv hv ↦ mem_ulamHarrisAliveSet_of_prefix huv hv⟩

/-- Non-vacuity witness for `ProbabilityTheory.IsRootedUlamHarrisSubtree`. -/
theorem exists_isRootedUlamHarrisSubtree :
    ∃ S S' : Set (List ℕ), IsRootedUlamHarrisSubtree S S' :=
  ⟨ulamHarrisAliveSet (truncOffspringConfig 1 (fun _ ↦ 2)), ulamHarrisAliveSet (fun _ ↦ 2),
    isRootedUlamHarrisSubtree_truncOffspringConfig 1 (fun _ ↦ 2)⟩

/-- Non-tautology witness for `ProbabilityTheory.IsRootedUlamHarrisSubtree`. -/
theorem exists_not_isRootedUlamHarrisSubtree :
    ∃ S S' : Set (List ℕ), ¬ IsRootedUlamHarrisSubtree S S' :=
  ⟨∅, {[]}, fun h ↦ h.1⟩

end UlamHarrisConfigs

/-! ### 2. Rooted Ulam–Harris `SimpleGraph` trees and vertex immunization -/

section UlamHarrisTreeGraphs

private lemma exists_eq_append_singleton_iff {u v : List ℕ} :
    (∃ i : ℕ, v = u ++ [i]) ↔ v ≠ [] ∧ v.dropLast = u := by
  refine ⟨fun ⟨i, hv⟩ ↦ hv ▸ ⟨by simp, by simp⟩, ?_⟩
  rintro ⟨hv, rfl⟩
  exact ⟨v.getLast hv, (List.dropLast_append_getLast hv).symm⟩

/-- The ambient Ulam–Harris simple graph $G_{\mathcal{U}}$ on $\mathrm{List}\;\mathbb{N}$, in which
two words are adjacent if and only if one is a child $w \mathbin{++} [i]$ of the other. -/
def ulamHarrisGraph : SimpleGraph (List ℕ) where
  Adj u v := (∃ i : ℕ, v = u ++ [i]) ∨ (∃ i : ℕ, u = v ++ [i])
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
      { have hlen := congrArg List.length hi; simp at hlen }⟩

/-- Adjacency characterization for `ProbabilityTheory.ulamHarrisGraph`: two words are adjacent iff
one is obtained from the other by appending a single child index. -/
@[simp, grind =]
theorem ulamHarrisGraph_adj {u v : List ℕ} :
    ulamHarrisGraph.Adj u v ↔ (∃ i : ℕ, v = u ++ [i]) ∨ (∃ i : ℕ, u = v ++ [i]) := Iff.rfl

/-- Parent-based adjacency characterization for `ProbabilityTheory.ulamHarrisGraph` using
`List.dropLast`. -/
theorem ulamHarrisGraph_adj_iff_dropLast {u v : List ℕ} :
    ulamHarrisGraph.Adj u v ↔
      (v ≠ [] ∧ v.dropLast = u) ∨ (u ≠ [] ∧ u.dropLast = v) := by
  rw [ulamHarrisGraph_adj, exists_eq_append_singleton_iff, exists_eq_append_singleton_iff]

/-- Computable decidability of adjacency in `ProbabilityTheory.ulamHarrisGraph`. -/
@[instance_reducible]
def instDecidableRelUlamHarrisGraphAdj : DecidableRel ulamHarrisGraph.Adj :=
  fun _ _ ↦ decidable_of_iff _ ulamHarrisGraph_adj_iff_dropLast.symm

attribute [instance] instDecidableRelUlamHarrisGraphAdj

/-- Every word $u$ is adjacent to its $i$-th child $u \mathbin{++} [i]$ in $G_{\mathcal{U}}$. -/
theorem ulamHarrisGraph_adj_snoc (u : List ℕ) (i : ℕ) :
    ulamHarrisGraph.Adj u (u ++ [i]) :=
  Or.inl ⟨i, rfl⟩

private lemma ulamHarrisGraph_adj_dropLast {u : List ℕ} (hu : u ≠ []) :
    ulamHarrisGraph.Adj u.dropLast u :=
  ulamHarrisGraph_adj_iff_dropLast.mpr (Or.inl ⟨hu, rfl⟩)

/-- Left-prefix invariance of adjacency in $G_{\mathcal{U}}$. -/
@[grind =]
theorem ulamHarrisGraph_adj_append_iff (v u₁ u₂ : List ℕ) :
    ulamHarrisGraph.Adj (v ++ u₁) (v ++ u₂) ↔ ulamHarrisGraph.Adj u₁ u₂ := by
  simp only [ulamHarrisGraph_adj, List.append_assoc, List.append_cancel_left_eq]

private lemma length_lt_of_dropLast_eq {u v : List ℕ} (hv : v ≠ []) (hpar : v.dropLast = u) :
    u.length < v.length := by
  have hpos : 0 < v.length := List.length_pos_iff.mpr hv
  rw [← hpar, List.length_dropLast]
  omega

private lemma length_le_succ_of_ulamHarrisGraph_adj {u v : List ℕ}
    (hadj : ulamHarrisGraph.Adj u v) : v.length ≤ u.length + 1 := by
  rcases hadj with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp
  · simp; omega

private lemma length_le_add_walk_length {G : SimpleGraph (List ℕ)}
    (hle : G ≤ ulamHarrisGraph) {u v : List ℕ} (p : G.Walk u v) :
    v.length ≤ u.length + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj rest ih =>
    have hstep := length_le_succ_of_ulamHarrisGraph_adj (hle hadj)
    rw [SimpleGraph.Walk.length_cons]
    omega

private lemma walk_length_ge_of_edges_nodup_of_notMem_parentEdge {z v : List ℕ}
    (p : ulamHarrisGraph.Walk z v) (hnodup : p.edges.Nodup)
    (hnot : s(z, z.dropLast) ∉ p.edges) : z.length ≤ v.length := by
  induction p with
  | nil => exact le_rfl
  | @cons z y v hadj rest ih =>
    rcases List.nodup_cons.mp hnodup with ⟨_, hnodup_rest⟩
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    rcases ulamHarrisGraph_adj_iff_dropLast.mp hadj with ⟨hy, hpar⟩ | ⟨_, hpar⟩
    · exact (length_lt_of_dropLast_eq hy hpar).le.trans
        (ih hnodup_rest (by rwa [hpar, Sym2.eq_swap]))
    · exact (hnot.1 (by rw [hpar])).elim

private lemma walk_length_ge_of_notMem_parentEdge {z v : List ℕ}
    (p : ulamHarrisGraph.Walk z v) (hnot : s(z, z.dropLast) ∉ p.edges) :
    z.length ≤ v.length :=
  walk_length_ge_of_edges_nodup_of_notMem_parentEdge p.bypass p.bypass_isPath.edges_nodup
    fun h ↦ hnot (p.edges_bypass_subset_edges h)

/-- The ambient Ulam–Harris simple graph `ProbabilityTheory.ulamHarrisGraph` is acyclic. -/
theorem isAcyclic_ulamHarrisGraph : ulamHarrisGraph.IsAcyclic := by
  intro u p hp
  cases p with
  | nil => exact hp.not_nil SimpleGraph.Walk.Nil.nil
  | @cons u y _ hadj rest =>
    have hnot_rest := (List.nodup_cons.mp hp.edges_nodup).1
    rcases ulamHarrisGraph_adj_iff_dropLast.mp hadj with ⟨hy, hpar⟩ | ⟨hu, hpar⟩
    · exact (not_le_of_gt (length_lt_of_dropLast_eq hy hpar))
        (walk_length_ge_of_notMem_parentEdge rest (by rwa [hpar, Sym2.eq_swap]))
    · have hrev_not : s(u, u.dropLast) ∉ rest.reverse.edges := by
        rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse, hpar]
      exact (not_le_of_gt (length_lt_of_dropLast_eq hu hpar))
        (walk_length_ge_of_notMem_parentEdge rest.reverse hrev_not)

/-- The configuration simple graph $G(\omega)$ on $\mathrm{List}\;\mathbb{N}$, restricting
adjacency in `ProbabilityTheory.ulamHarrisGraph` to alive words in $\mathcal{T}(\omega)$. -/
def configTreeGraph (ω : List ℕ → ℕ) : SimpleGraph (List ℕ) where
  Adj u v := ulamHarrisAlive ω u = true ∧ ulamHarrisAlive ω v = true ∧ ulamHarrisGraph.Adj u v
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ ulamHarrisGraph.ne_of_adj hadj rfl⟩

/-- Adjacency characterization for `ProbabilityTheory.configTreeGraph`. -/
@[simp, grind =]
theorem configTreeGraph_adj {ω : List ℕ → ℕ} {u v : List ℕ} :
    (configTreeGraph ω).Adj u v ↔
      ulamHarrisAlive ω u = true ∧ ulamHarrisAlive ω v = true ∧ ulamHarrisGraph.Adj u v := Iff.rfl

/-- Computable decidability of adjacency in `ProbabilityTheory.configTreeGraph`. -/
@[instance_reducible]
def instDecidableRelConfigTreeGraphAdj (ω : List ℕ → ℕ) :
    DecidableRel (configTreeGraph ω).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

attribute [instance] instDecidableRelConfigTreeGraphAdj

/-- The configuration graph $G(\omega)$ is a subgraph of $G_{\mathcal{U}}$. -/
theorem configTreeGraph_le_ulamHarrisGraph (ω : List ℕ → ℕ) :
    configTreeGraph ω ≤ ulamHarrisGraph := fun _ _ h ↦ h.2.2

/-- Monotonicity of $G(\omega)$ under coordinatewise domination $\omega_1 \le \omega_2$. -/
theorem configTreeGraph_mono {ω₁ ω₂ : List ℕ → ℕ} (hle : ω₁ ≤ ω₂) :
    configTreeGraph ω₁ ≤ configTreeGraph ω₂ :=
  fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨ulamHarrisAlive_mono hle hu, ulamHarrisAlive_mono hle hv, hadj⟩

/-- The configuration simple graph `ProbabilityTheory.configTreeGraph` $\omega$ is acyclic. -/
theorem isAcyclic_configTreeGraph (ω : List ℕ → ℕ) : (configTreeGraph ω).IsAcyclic :=
  isAcyclic_ulamHarrisGraph.anti (configTreeGraph_le_ulamHarrisGraph ω)

/-- Child-index adjacency characterization for `ProbabilityTheory.configTreeGraph`: $u$ and $v$ are
adjacent in $G(\omega)$ iff one is alive and the other is its $i$-th child with $i$ below its
offspring count. -/
theorem configTreeGraph_adj_iff_snoc {ω : List ℕ → ℕ} {u v : List ℕ} :
    (configTreeGraph ω).Adj u v ↔
      (ulamHarrisAlive ω u = true ∧ ∃ i < ω u, v = u ++ [i]) ∨
        (ulamHarrisAlive ω v = true ∧ ∃ i < ω v, u = v ++ [i]) := by
  rw [configTreeGraph_adj, ulamHarrisGraph_adj]
  refine ⟨?_, ?_⟩
  · rintro ⟨hu, hv, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
    · rw [ulamHarrisAlive_snoc, hu, Bool.true_and, decide_eq_true_eq] at hv
      exact Or.inl ⟨hu, i, hv, rfl⟩
    · rw [ulamHarrisAlive_snoc, hv, Bool.true_and, decide_eq_true_eq] at hu
      exact Or.inr ⟨hv, i, hu, rfl⟩
  · rintro (⟨hu, i, hi, rfl⟩ | ⟨hv, i, hi, rfl⟩)
    · refine ⟨hu, ?_, Or.inl ⟨i, rfl⟩⟩
      rwa [ulamHarrisAlive_snoc, hu, Bool.true_and, decide_eq_true_eq]
    · refine ⟨?_, hv, Or.inr ⟨i, rfl⟩⟩
      rwa [ulamHarrisAlive_snoc, hv, Bool.true_and, decide_eq_true_eq]

private lemma configTreeGraph_adj_snoc {ω : List ℕ → ℕ} {u : List ℕ} {i : ℕ}
    (hu : ulamHarrisAlive ω u = true) (hi : i < ω u) :
    (configTreeGraph ω).Adj u (u ++ [i]) :=
  configTreeGraph_adj_iff_snoc.mpr (Or.inl ⟨hu, i, hi, rfl⟩)

private lemma configTreeGraph_adj_dropLast {ω : List ℕ → ℕ} {u : List ℕ}
    (hu : ulamHarrisAlive ω u = true) (hne : u ≠ []) :
    (configTreeGraph ω).Adj u.dropLast u := by
  obtain ⟨i, hi⟩ := exists_eq_append_singleton_iff.mpr ⟨hne, rfl⟩
  have hpar_alive : ulamHarrisAlive ω u.dropLast = true := by
    rw [hi, ulamHarrisAlive_snoc, Bool.and_eq_true] at hu; exact hu.1
  exact ⟨hpar_alive, hu, ulamHarrisGraph_adj_dropLast hne⟩

/-- Computable finite neighbor set of $u$ in `ProbabilityTheory.configTreeGraph` $\omega$. -/
def configTreeNeighborFinset (ω : List ℕ → ℕ) (u : List ℕ) : Finset (List ℕ) :=
  if ulamHarrisAlive ω u = true then
    let children := (range (ω u)).image (fun i ↦ u ++ [i])
    if u = [] then children else insert u.dropLast children
  else ∅

/-- Definitional unfolding of `ProbabilityTheory.configTreeNeighborFinset`. -/
theorem configTreeNeighborFinset_def (ω : List ℕ → ℕ) (u : List ℕ) :
    configTreeNeighborFinset ω u =
      if ulamHarrisAlive ω u = true then
        let children := (range (ω u)).image (fun i ↦ u ++ [i])
        if u = [] then children else insert u.dropLast children
      else ∅ := rfl

/-- `ProbabilityTheory.configTreeNeighborFinset` characterizes adjacency in $G(\omega)$. -/
theorem mem_configTreeNeighborFinset {ω : List ℕ → ℕ} {u v : List ℕ} :
    v ∈ configTreeNeighborFinset ω u ↔ (configTreeGraph ω).Adj u v := by
  rw [configTreeNeighborFinset_def]
  split_ifs with hu hroot
  · subst hroot
    simp only [mem_image, mem_range, List.nil_append, configTreeGraph_adj_iff_snoc,
      ulamHarrisAlive_nil, true_and]
    refine ⟨fun ⟨i, hi, hv⟩ ↦ Or.inl ⟨i, hi, hv.symm⟩, ?_⟩
    rintro (⟨i, hi, rfl⟩ | ⟨_, i, _, hcontr⟩)
    · exact ⟨i, hi, rfl⟩
    · simp at hcontr
  · simp only [mem_insert, mem_image, mem_range]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact (configTreeGraph_adj_dropLast hu hroot).symm
      · exact configTreeGraph_adj_snoc hu hi
    · rw [configTreeGraph_adj_iff_snoc]
      rintro (⟨_, i, hi, rfl⟩ | ⟨_, i, _, rfl⟩)
      · exact Or.inr ⟨i, hi, rfl⟩
      · exact Or.inl (by simp)
  · simp [configTreeGraph_adj, hu]

/-- Computable `SimpleGraph.LocallyFinite` instance on $G(\omega)$. -/
@[instance_reducible]
def instLocallyFiniteConfigTreeGraph (ω : List ℕ → ℕ) :
    (configTreeGraph ω).LocallyFinite :=
  fun u ↦ Fintype.ofFinset (configTreeNeighborFinset ω u) fun _ ↦ mem_configTreeNeighborFinset

attribute [instance] instLocallyFiniteConfigTreeGraph

/-- The neighbor finset of $u$ in `ProbabilityTheory.configTreeGraph` $\omega$ equals
`ProbabilityTheory.configTreeNeighborFinset` $\omega\;u$. -/
@[simp]
theorem neighborFinset_configTreeGraph (ω : List ℕ → ℕ) (u : List ℕ) :
    (configTreeGraph ω).neighborFinset u = configTreeNeighborFinset ω u := by
  ext v; rw [SimpleGraph.mem_neighborFinset, mem_configTreeNeighborFinset]

/-- The degree of the root $[]$ in `ProbabilityTheory.configTreeGraph` $\omega$ equals
$\omega([])$. -/
@[simp, grind =]
theorem degree_configTreeGraph_nil (ω : List ℕ → ℕ) :
    (configTreeGraph ω).degree [] = ω [] := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_configTreeGraph]
  simp only [configTreeNeighborFinset_def, ulamHarrisAlive_nil, ↓reduceIte, List.nil_append]
  rw [card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).1, card_range]

/-- Degree of any alive non-root word $u \ne []$ in $G(\omega)$ equals $\omega(u) + 1$. -/
theorem degree_configTreeGraph_of_alive_ne_nil {ω : List ℕ → ℕ} {u : List ℕ}
    (hu : ulamHarrisAlive ω u = true) (hne : u ≠ []) :
    (configTreeGraph ω).degree u = ω u + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_configTreeGraph]
  simp only [configTreeNeighborFinset_def, hu, hne, ↓reduceIte]
  have hnotMem : u.dropLast ∉ (range (ω u)).image (fun i ↦ u ++ [i]) := by
    simp only [mem_image, mem_range, not_exists, not_and]
    intro i _ heq
    have hlt := length_lt_of_dropLast_eq hne rfl
    have hlen := congrArg List.length heq
    simp at hlen; omega
  rw [card_insert_of_notMem hnotMem,
    card_image_of_injective _ fun _ _ h ↦ List.singleton_inj.mp (List.append_cancel_left h),
    card_range, add_comm]

private lemma degree_configTreeGraph_of_alive_eq_false {ω : List ℕ → ℕ} {u : List ℕ}
    (hu : ulamHarrisAlive ω u = false) :
    (configTreeGraph ω).degree u = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_configTreeGraph]
  simp [configTreeNeighborFinset_def, hu]

/-- The root vertex $o_\omega = \langle [], \dots \rangle$ of `ProbabilityTheory.ulamHarrisAliveSet`
$\omega$. -/
def aliveRoot (ω : List ℕ → ℕ) : ulamHarrisAliveSet ω :=
  ⟨[], nil_mem_ulamHarrisAliveSet ω⟩

/-- The underlying word of `ProbabilityTheory.aliveRoot` $\omega$ is $[]$. -/
@[simp, grind =]
theorem aliveRoot_coe (ω : List ℕ → ℕ) : (aliveRoot ω : List ℕ) = [] := rfl

/-- Induced Galton–Watson tree $T(\omega)$ on `ProbabilityTheory.ulamHarrisAliveSet` $\omega$. -/
def aliveTreeGraph (ω : List ℕ → ℕ) : SimpleGraph (ulamHarrisAliveSet ω) :=
  (configTreeGraph ω).induce (ulamHarrisAliveSet ω)

/-- Adjacency in `ProbabilityTheory.aliveTreeGraph` $\omega$ agrees with adjacency of underlying
words in `ProbabilityTheory.ulamHarrisGraph`. -/
@[simp, grind =]
theorem aliveTreeGraph_adj {ω : List ℕ → ℕ} {u v : ulamHarrisAliveSet ω} :
    (aliveTreeGraph ω).Adj u v ↔ ulamHarrisGraph.Adj u.val v.val := by
  rw [aliveTreeGraph, SimpleGraph.induce_adj, configTreeGraph_adj]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨u.property, v.property, h⟩⟩

/-- Computable decidability of adjacency in `ProbabilityTheory.aliveTreeGraph`. -/
@[instance_reducible]
def instDecidableRelAliveTreeGraphAdj (ω : List ℕ → ℕ) :
    DecidableRel (aliveTreeGraph ω).Adj :=
  fun u v ↦ decidable_of_iff (ulamHarrisGraph.Adj u.val v.val) aliveTreeGraph_adj.symm

attribute [instance] instDecidableRelAliveTreeGraphAdj

private def rootedSubtreeWalkAux {ω : List ℕ → ℕ} {S : Set (List ℕ)}
    (hS : IsRootedUlamHarrisSubtree S (ulamHarrisAliveSet ω)) :
    ∀ u : S, {p : ((configTreeGraph ω).induce S).Walk ⟨[], hS.1⟩ u // p.length = u.val.length}
  | ⟨w, hw⟩ =>
    List.reverseRecOn w
      (motive := fun x ↦ ∀ hx : x ∈ S,
        {p : ((configTreeGraph ω).induce S).Walk ⟨[], hS.1⟩ ⟨x, hx⟩ // p.length = x.length})
      (fun _ ↦ ⟨SimpleGraph.Walk.nil, rfl⟩)
      (fun v i ih hvi ↦ by
        have hv : v ∈ S := hS.2.2 ⟨[i], rfl⟩ hvi
        have hadj : ((configTreeGraph ω).induce S).Adj ⟨v, hv⟩ ⟨v ++ [i], hvi⟩ :=
          ⟨hS.2.1 hv, hS.2.1 hvi, ulamHarrisGraph_adj_snoc v i⟩
        exact ⟨(ih hv).val.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil),
          by simp [(ih hv).property]⟩)
      hw

private lemma length_rootedSubtreeWalkAux {ω : List ℕ → ℕ} {S : Set (List ℕ)}
    (hS : IsRootedUlamHarrisSubtree S (ulamHarrisAliveSet ω)) (u : S) :
    (rootedSubtreeWalkAux hS u).val.length = u.val.length :=
  (rootedSubtreeWalkAux hS u).property

private lemma edist_induce_root {ω : List ℕ → ℕ} {S : Set (List ℕ)}
    (hS : IsRootedUlamHarrisSubtree S (ulamHarrisAliveSet ω)) (u : S) :
    ((configTreeGraph ω).induce S).edist ⟨[], hS.1⟩ u = u.val.length := by
  refine le_antisymm ?_ (le_iInf fun p ↦ ?_)
  · simpa only [length_rootedSubtreeWalkAux] using
      SimpleGraph.edist_le (rootedSubtreeWalkAux hS u).val
  · let q : (configTreeGraph ω).Walk [] u.val := p.map (SimpleGraph.Embedding.induce S).toHom
    have hwalk := length_le_add_walk_length (configTreeGraph_le_ulamHarrisGraph ω) q
    have hlen : q.length = p.length := SimpleGraph.Walk.length_map _ _
    rw [List.length_nil, zero_add, hlen] at hwalk
    exact Nat.cast_le.mpr hwalk

private lemma isRootedUlamHarrisSubtree_alive (ω : List ℕ → ℕ) :
    IsRootedUlamHarrisSubtree (ulamHarrisAliveSet ω) (ulamHarrisAliveSet ω) :=
  ⟨nil_mem_ulamHarrisAliveSet ω, Set.Subset.rfl,
    fun _ _ huv hv ↦ mem_ulamHarrisAliveSet_of_prefix huv hv⟩

/-- Canonical ancestral walk from `ProbabilityTheory.aliveRoot` $\omega$ to $u$ in
`ProbabilityTheory.aliveTreeGraph` $\omega$. -/
@[no_expose] def aliveRootWalk (ω : List ℕ → ℕ) (u : ulamHarrisAliveSet ω) :
    (aliveTreeGraph ω).Walk (aliveRoot ω) u :=
  (rootedSubtreeWalkAux (isRootedUlamHarrisSubtree_alive ω) u).val

/-- The canonical ancestral walk `ProbabilityTheory.aliveRootWalk` $\omega\;u$ has length $|u|$. -/
@[simp, grind =]
theorem length_aliveRootWalk (ω : List ℕ → ℕ) (u : ulamHarrisAliveSet ω) :
    (aliveRootWalk ω u).length = u.val.length :=
  length_rootedSubtreeWalkAux (isRootedUlamHarrisSubtree_alive ω) u

/-- `ProbabilityTheory.aliveTreeGraph` $\omega$ is connected. -/
theorem connected_aliveTreeGraph (ω : List ℕ → ℕ) : (aliveTreeGraph ω).Connected where
  preconnected u v := ((aliveRootWalk ω u).reverse.append (aliveRootWalk ω v)).reachable
  nonempty := ⟨aliveRoot ω⟩

/-- `ProbabilityTheory.aliveTreeGraph` $\omega$ is acyclic. -/
theorem isAcyclic_aliveTreeGraph (ω : List ℕ → ℕ) : (aliveTreeGraph ω).IsAcyclic :=
  (isAcyclic_configTreeGraph ω).induce _

/-- `ProbabilityTheory.aliveTreeGraph` $\omega$ is a tree (`SimpleGraph.IsTree`). -/
theorem isTree_aliveTreeGraph (ω : List ℕ → ℕ) : (aliveTreeGraph ω).IsTree :=
  ⟨connected_aliveTreeGraph ω, isAcyclic_aliveTreeGraph ω⟩

/-- Exact extended geodesic distance $\mathrm{edist}(o_\omega, u) = |u|$ in
`ProbabilityTheory.aliveTreeGraph` $\omega$. -/
@[simp, grind =]
theorem edist_aliveRoot (ω : List ℕ → ℕ) (u : ulamHarrisAliveSet ω) :
    (aliveTreeGraph ω).edist (aliveRoot ω) u = u.val.length :=
  edist_induce_root (isRootedUlamHarrisSubtree_alive ω) u

/-- Exact geodesic distance $\mathrm{dist}(o_\omega, u) = |u|$ in `ProbabilityTheory.aliveTreeGraph`
$\omega$. -/
@[simp, grind =]
theorem dist_aliveRoot (ω : List ℕ → ℕ) (u : ulamHarrisAliveSet ω) :
    (aliveTreeGraph ω).dist (aliveRoot ω) u = u.val.length := by
  rw [SimpleGraph.dist, edist_aliveRoot, ENat.toNat_natCast]

/-- Equivalence between the neighbor set of $u$ in `ProbabilityTheory.aliveTreeGraph` $\omega$ and
that of $u.1$ in `ProbabilityTheory.configTreeGraph` $\omega$. -/
def aliveTreeNeighborSetEquiv (ω : List ℕ → ℕ) (u : ulamHarrisAliveSet ω) :
    (aliveTreeGraph ω).neighborSet u ≃ (configTreeGraph ω).neighborSet u.val where
  toFun v := ⟨v.val.val, v.property⟩
  invFun w := ⟨⟨w.val, w.property.2.1⟩, w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `SimpleGraph.LocallyFinite` instance on $T(\omega)$. -/
@[instance_reducible]
def instLocallyFiniteAliveTreeGraph (ω : List ℕ → ℕ) :
    (aliveTreeGraph ω).LocallyFinite :=
  fun u ↦ Fintype.ofEquiv _ (aliveTreeNeighborSetEquiv ω u).symm

attribute [instance] instLocallyFiniteAliveTreeGraph

/-- The degree of an alive vertex $u$ in `ProbabilityTheory.aliveTreeGraph` $\omega$ equals the
degree of its underlying word in `ProbabilityTheory.configTreeGraph` $\omega$. -/
@[simp, grind =]
theorem degree_aliveTreeGraph_eq (ω : List ℕ → ℕ) (u : ulamHarrisAliveSet ω) :
    (aliveTreeGraph ω).degree u = (configTreeGraph ω).degree u.val := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (aliveTreeNeighborSetEquiv ω u)

/-- Root degree $\deg_{T(\omega)}(o_\omega) = \omega([])$ in $T(\omega)$. -/
@[grind =]
theorem degree_aliveTreeGraph_root (ω : List ℕ → ℕ) :
    (aliveTreeGraph ω).degree (aliveRoot ω) = ω [] := by
  rw [degree_aliveTreeGraph_eq, aliveRoot_coe, degree_configTreeGraph_nil]

/-- Non-root degree $\deg_{T(\omega)}(u) = \omega(u) + 1$ in $T(\omega)$. -/
theorem degree_aliveTreeGraph_of_ne_root {ω : List ℕ → ℕ} {u : ulamHarrisAliveSet ω}
    (hne : u.val ≠ []) : (aliveTreeGraph ω).degree u = ω u.val + 1 :=
  (degree_aliveTreeGraph_eq ω u).trans (degree_configTreeGraph_of_alive_ne_nil u.property hne)

/-- Coordinatewise domination $\omega_1 \le \omega_2$ induces a root-preserving induced graph
embedding `ProbabilityTheory.aliveTreeGraph` $\omega_1 \hookrightarrow_g$
`ProbabilityTheory.aliveTreeGraph` $\omega_2$. -/
def aliveTreeGraphMonoEmb {ω₁ ω₂ : List ℕ → ℕ} (hle : ω₁ ≤ ω₂) :
    aliveTreeGraph ω₁ ↪g aliveTreeGraph ω₂ where
  toFun u := ⟨u.val, ulamHarrisAliveSet_mono hle u.property⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)
  map_rel_iff' {a b} :=
    aliveTreeGraph_adj.trans (aliveTreeGraph_adj (ω := ω₁) (u := a) (v := b)).symm

/-- `ProbabilityTheory.aliveTreeGraphMonoEmb` preserves the underlying Ulam–Harris word. -/
@[simp, grind =]
theorem aliveTreeGraphMonoEmb_apply_coe {ω₁ ω₂ : List ℕ → ℕ} (hle : ω₁ ≤ ω₂)
    (u : ulamHarrisAliveSet ω₁) :
    ((aliveTreeGraphMonoEmb hle u : ulamHarrisAliveSet ω₂) : List ℕ) = u.val := rfl

/-- `ProbabilityTheory.aliveTreeGraphMonoEmb` maps the root of $T(\omega_1)$ to the root of
$T(\omega_2)$. -/
@[simp, grind =]
theorem aliveTreeGraphMonoEmb_root {ω₁ ω₂ : List ℕ → ℕ} (hle : ω₁ ≤ ω₂) :
    aliveTreeGraphMonoEmb hle (aliveRoot ω₁) = aliveRoot ω₂ := rfl

/-- Canonical induced graph embedding from the shifted subtree
`ProbabilityTheory.aliveTreeGraph` $(\theta_v \omega)$ into `ProbabilityTheory.aliveTreeGraph`
$\omega$ at any alive vertex $v \in \mathcal{T}(\omega)$. -/
def subtreeAliveEmb {ω : List ℕ → ℕ} {v : List ℕ} (hv : v ∈ ulamHarrisAliveSet ω) :
    aliveTreeGraph (ulamHarrisShift v ω) ↪g aliveTreeGraph ω where
  toFun u := ⟨v ++ u.val, mem_ulamHarrisAliveSet_append_iff.mpr ⟨hv, u.property⟩⟩
  inj' _ _ h := Subtype.ext (List.append_cancel_left (Subtype.mk.inj h))
  map_rel_iff' {a b} := by
    rw [aliveTreeGraph_adj, aliveTreeGraph_adj]
    exact ulamHarrisGraph_adj_append_iff v a.val b.val

/-- `ProbabilityTheory.subtreeAliveEmb` acts on underlying Ulam–Harris words by left concatenation
with $v$. -/
@[simp, grind =]
theorem subtreeAliveEmb_apply_coe {ω : List ℕ → ℕ} {v : List ℕ}
    (hv : v ∈ ulamHarrisAliveSet ω) (u : ulamHarrisAliveSet (ulamHarrisShift v ω)) :
    (subtreeAliveEmb hv u : List ℕ) = v ++ u.val := rfl

/-- `ProbabilityTheory.subtreeAliveEmb` sends the shifted root $o_{\theta_v \omega}$ to
$\langle v, hv \rangle$. -/
@[simp, grind =]
theorem subtreeAliveEmb_root {ω : List ℕ → ℕ} {v : List ℕ} (hv : v ∈ ulamHarrisAliveSet ω) :
    subtreeAliveEmb hv (aliveRoot (ulamHarrisShift v ω)) = ⟨v, hv⟩ := by ext; simp

/-- Canonical graph embedding from the truncated alive tree
`ProbabilityTheory.aliveTreeGraph` $(\omega^{\le t})$ into `ProbabilityTheory.aliveTreeGraph`
$\omega$. -/
def truncToAliveEmb (ω : List ℕ → ℕ) (t : ℕ) :
    aliveTreeGraph (truncOffspringConfig t ω) ↪g aliveTreeGraph ω :=
  aliveTreeGraphMonoEmb (truncOffspringConfig_le t ω)

/-- `ProbabilityTheory.truncToAliveEmb` preserves the underlying Ulam–Harris word. -/
@[simp, grind =]
theorem truncToAliveEmb_apply_coe (ω : List ℕ → ℕ) (t : ℕ)
    (u : ulamHarrisAliveSet (truncOffspringConfig t ω)) :
    (truncToAliveEmb ω t u : List ℕ) = u.val := rfl

/-- `ProbabilityTheory.truncToAliveEmb` maps the root of $T(\omega^{\le t})$ to the root of
$T(\omega)$. -/
@[simp, grind =]
theorem truncToAliveEmb_root (ω : List ℕ → ℕ) (t : ℕ) :
    truncToAliveEmb ω t (aliveRoot (truncOffspringConfig t ω)) = aliveRoot ω := rfl

private lemma degree_configTreeGraph_truncOffspringConfig_nil_le (ω : List ℕ → ℕ) (t : ℕ) :
    (configTreeGraph (truncOffspringConfig t ω)).degree [] ≤ t := by
  rw [degree_configTreeGraph_nil]; exact truncOffspringConfig_le_cutoff t ω []

private lemma degree_configTreeGraph_truncOffspringConfig_le (ω : List ℕ → ℕ) (t : ℕ) (u : List ℕ) :
    (configTreeGraph (truncOffspringConfig t ω)).degree u ≤ t + 1 := by
  cases halive : ulamHarrisAlive (truncOffspringConfig t ω) u with
  | false =>
    rw [degree_configTreeGraph_of_alive_eq_false halive]; exact Nat.zero_le _
  | true =>
    by_cases hroot : u = []
    · subst hroot
      exact (degree_configTreeGraph_truncOffspringConfig_nil_le ω t).trans (Nat.le_succ t)
    · rw [degree_configTreeGraph_of_alive_ne_nil halive hroot]
      exact Nat.add_le_add_right (truncOffspringConfig_le_cutoff t ω u) 1

/-- Every vertex of $T(\omega^{\le t})$ has degree at most $t + 1$. -/
theorem degree_aliveTreeGraph_truncOffspringConfig_le (ω : List ℕ → ℕ) (t : ℕ)
    (u : ulamHarrisAliveSet (truncOffspringConfig t ω)) :
    (aliveTreeGraph (truncOffspringConfig t ω)).degree u ≤ t + 1 := by
  rw [degree_aliveTreeGraph_eq]; exact degree_configTreeGraph_truncOffspringConfig_le ω t u.val

/-- Characterization of aliveness under indicator truncation: $u \in \mathcal{T}(\omega^{\le t})$
if and only if $u \in \mathcal{T}(\omega)$ and every strict prefix $v \prec u$ satisfies
$\omega(v) \le t$. -/
theorem ulamHarrisAlive_truncOffspringConfig_iff (ω : List ℕ → ℕ) (t : ℕ) (u : List ℕ) :
    ulamHarrisAlive (truncOffspringConfig t ω) u = true ↔
      ulamHarrisAlive ω u = true ∧ ∀ v : List ℕ, v <+: u → v ≠ u → ω v ≤ t := by
  induction u using List.reverseRecOn with
  | nil =>
    simp only [ulamHarrisAlive_nil, true_and]
    exact ⟨fun _ v hv hne ↦ (hne (List.prefix_nil.mp hv)).elim, fun _ ↦ trivial⟩
  | append_singleton w i ih =>
    rw [ulamHarrisAlive_snoc, ulamHarrisAlive_snoc, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq, ih, truncOffspringConfig_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hw_alive, hw_anc⟩, hi_trunc⟩
      have hwt : ω w ≤ t := by
        split_ifs at hi_trunc with hle
        · exact hle
        · exact (Nat.not_lt_zero i hi_trunc).elim
      have hi : i < ω w := by simpa [hwt] using hi_trunc
      refine ⟨⟨hw_alive, hi⟩, fun v hv hne ↦ ?_⟩
      rcases hv with ⟨s, hs⟩
      cases s using List.reverseRecOn with
      | nil => rw [List.append_nil] at hs; exact (hne hs).elim
      | append_singleton r j =>
        have h_par : ((v ++ r) ++ [j]).dropLast = (w ++ [i]).dropLast :=
          congrArg List.dropLast (by simpa only [List.append_assoc] using hs)
        simp only [List.dropLast_concat] at h_par
        have hvw : v <+: w := ⟨r, h_par⟩
        by_cases h_eq_w : v = w
        · exact h_eq_w ▸ hwt
        · exact hw_anc v hvw h_eq_w
    · rintro ⟨⟨hw_alive, hi⟩, hanc⟩
      have hwt : ω w ≤ t := hanc w ⟨[i], rfl⟩ (by simp)
      refine ⟨⟨hw_alive, fun v hvw hne ↦ hanc v (hvw.trans ⟨[i], rfl⟩) ?_⟩,
        by simpa [hwt] using hi⟩
      intro hv_child
      have hlen := congrArg List.length hv_child
      have hle := hvw.length_le
      simp at hlen; omega

/-- Immunized surviving set $V_{\mathrm{imm}}(\omega, t)$ of alive words $u \in \mathcal{T}(\omega)$
satisfying $\omega(v) \le t$ for every prefix $v \preceq u$. -/
def immunizedAliveSet (ω : List ℕ → ℕ) (t : ℕ) : Set (List ℕ) :=
  {u : List ℕ | ulamHarrisAlive ω u = true ∧ ∀ v : List ℕ, v <+: u → ω v ≤ t}

/-- Definitional unfolding of `ProbabilityTheory.immunizedAliveSet`. -/
theorem immunizedAliveSet_def (ω : List ℕ → ℕ) (t : ℕ) :
    immunizedAliveSet ω t =
      {u : List ℕ | ulamHarrisAlive ω u = true ∧ ∀ v : List ℕ, v <+: u → ω v ≤ t} := rfl

/-- Membership characterization for `ProbabilityTheory.immunizedAliveSet`. -/
@[simp, grind =]
theorem mem_immunizedAliveSet_iff {ω : List ℕ → ℕ} {t : ℕ} {u : List ℕ} :
    u ∈ immunizedAliveSet ω t ↔
      ulamHarrisAlive ω u = true ∧ ∀ v : List ℕ, v <+: u → ω v ≤ t := Iff.rfl

/-- Characterization of `ProbabilityTheory.immunizedAliveSet` via indicator truncation:
$u \in V_{\mathrm{imm}}(\omega, t)$ if and only if $u \in \mathcal{T}(\omega^{\le t})$ and
$\omega(u) \le t$. -/
theorem mem_immunizedAliveSet_iff_truncOffspringConfig {ω : List ℕ → ℕ} {t : ℕ} {u : List ℕ} :
    u ∈ immunizedAliveSet ω t ↔
      u ∈ ulamHarrisAliveSet (truncOffspringConfig t ω) ∧ ω u ≤ t := by
  rw [mem_immunizedAliveSet_iff, mem_ulamHarrisAliveSet_iff,
    ulamHarrisAlive_truncOffspringConfig_iff]
  refine ⟨fun ⟨halive, hanc⟩ ↦ ⟨⟨halive, fun v hv _ ↦ hanc v hv⟩, hanc u (List.prefix_refl u)⟩,
    fun ⟨⟨halive, hstrict⟩, hu⟩ ↦
      ⟨halive, fun v hv ↦ if hvu : v = u then hvu ▸ hu else hstrict v hv hvu⟩⟩

/-- Immunized set identity $V_{\mathrm{imm}}(\omega, t) =
\{u \in \mathcal{T}(\omega^{\le t}) : \omega(u) \le t\}$. -/
theorem immunizedAliveSet_eq (ω : List ℕ → ℕ) (t : ℕ) :
    immunizedAliveSet ω t = {u ∈ ulamHarrisAliveSet (truncOffspringConfig t ω) | ω u ≤ t} :=
  Set.ext fun _ ↦ mem_immunizedAliveSet_iff_truncOffspringConfig

/-- Inclusion $V_{\mathrm{imm}}(\omega, t) \subseteq \mathcal{T}(\omega^{\le t})$. -/
theorem immunizedAliveSet_subset_truncOffspringConfig (ω : List ℕ → ℕ) (t : ℕ) :
    immunizedAliveSet ω t ⊆ ulamHarrisAliveSet (truncOffspringConfig t ω) :=
  fun _ hu ↦ (mem_immunizedAliveSet_iff_truncOffspringConfig.mp hu).1

/-- Root membership $[] \in V_{\mathrm{imm}}(\omega, t)$ holds iff $\omega([]) \le t$. -/
@[grind =]
theorem nil_mem_immunizedAliveSet_iff {ω : List ℕ → ℕ} {t : ℕ} :
    [] ∈ immunizedAliveSet ω t ↔ ω [] ≤ t := by simp

/-- Computable decidability of membership in `ProbabilityTheory.immunizedAliveSet`. -/
@[instance_reducible]
def instDecidablePredMemImmunizedAliveSet (ω : List ℕ → ℕ) (t : ℕ) :
    DecidablePred (· ∈ immunizedAliveSet ω t) :=
  fun u ↦ decidable_of_iff
    (ulamHarrisAlive (truncOffspringConfig t ω) u = true ∧ ω u ≤ t)
    mem_immunizedAliveSet_iff_truncOffspringConfig.symm

attribute [instance] instDecidablePredMemImmunizedAliveSet

/-- The induced immunized simple graph $T_{\mathrm{imm}}(\omega, t)$ on
`ProbabilityTheory.immunizedAliveSet` $\omega\;t$. -/
def immunizedTreeGraph (ω : List ℕ → ℕ) (t : ℕ) : SimpleGraph (immunizedAliveSet ω t) :=
  (configTreeGraph ω).induce (immunizedAliveSet ω t)

/-- Adjacency in `ProbabilityTheory.immunizedTreeGraph` $\omega\;t$ agrees with adjacency of
underlying words in `ProbabilityTheory.ulamHarrisGraph`. -/
@[simp, grind =]
theorem immunizedTreeGraph_adj {ω : List ℕ → ℕ} {t : ℕ} {u v : immunizedAliveSet ω t} :
    (immunizedTreeGraph ω t).Adj u v ↔ ulamHarrisGraph.Adj u.val v.val := by
  rw [immunizedTreeGraph, SimpleGraph.induce_adj, configTreeGraph_adj]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨u.property.1, v.property.1, h⟩⟩

/-- Computable decidability of adjacency in `ProbabilityTheory.immunizedTreeGraph`. -/
@[instance_reducible]
def instDecidableRelImmunizedTreeGraphAdj (ω : List ℕ → ℕ) (t : ℕ) :
    DecidableRel (immunizedTreeGraph ω t).Adj :=
  fun u v ↦ decidable_of_iff (ulamHarrisGraph.Adj u.val v.val) immunizedTreeGraph_adj.symm

attribute [instance] instDecidableRelImmunizedTreeGraphAdj

/-- Canonical root of `ProbabilityTheory.immunizedAliveSet` $\omega\;t$ when $\omega([]) \le t$. -/
def immunizedRoot {ω : List ℕ → ℕ} {t : ℕ} (hroot : ω [] ≤ t) : immunizedAliveSet ω t :=
  ⟨[], nil_mem_immunizedAliveSet_iff.mpr hroot⟩

/-- The underlying word of `ProbabilityTheory.immunizedRoot` is $[]$. -/
@[simp, grind =]
theorem immunizedRoot_coe {ω : List ℕ → ℕ} {t : ℕ} (hroot : ω [] ≤ t) :
    (immunizedRoot hroot : List ℕ) = [] := rfl

/-- Canonical induced graph embedding from `ProbabilityTheory.immunizedTreeGraph` $\omega\;t$ into
`ProbabilityTheory.aliveTreeGraph` $(\omega^{\le t})$. -/
def immunizedToTruncEmb (ω : List ℕ → ℕ) (t : ℕ) :
    immunizedTreeGraph ω t ↪g aliveTreeGraph (truncOffspringConfig t ω) where
  toFun u := ⟨u.val, immunizedAliveSet_subset_truncOffspringConfig ω t u.property⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)
  map_rel_iff' := aliveTreeGraph_adj.trans immunizedTreeGraph_adj.symm

/-- Canonical induced graph embedding from `ProbabilityTheory.immunizedTreeGraph` $\omega\;t$ into
`ProbabilityTheory.aliveTreeGraph` $\omega$. -/
def immunizedToAliveEmb (ω : List ℕ → ℕ) (t : ℕ) :
    immunizedTreeGraph ω t ↪g aliveTreeGraph ω :=
  (truncToAliveEmb ω t).comp (immunizedToTruncEmb ω t)

/-- `ProbabilityTheory.immunizedToTruncEmb` preserves the underlying Ulam–Harris word. -/
@[simp, grind =]
theorem immunizedToTruncEmb_apply_coe (ω : List ℕ → ℕ) (t : ℕ) (u : immunizedAliveSet ω t) :
    (immunizedToTruncEmb ω t u : List ℕ) = u.val := rfl

/-- `ProbabilityTheory.immunizedToAliveEmb` preserves the underlying Ulam–Harris word. -/
@[simp, grind =]
theorem immunizedToAliveEmb_apply_coe (ω : List ℕ → ℕ) (t : ℕ) (u : immunizedAliveSet ω t) :
    (immunizedToAliveEmb ω t u : List ℕ) = u.val := rfl

/-- `ProbabilityTheory.immunizedToTruncEmb` maps `ProbabilityTheory.immunizedRoot` to
`ProbabilityTheory.aliveRoot` $(\omega^{\le t})$. -/
@[simp, grind =]
theorem immunizedToTruncEmb_root {ω : List ℕ → ℕ} {t : ℕ} (hroot : ω [] ≤ t) :
    immunizedToTruncEmb ω t (immunizedRoot hroot) = aliveRoot (truncOffspringConfig t ω) := rfl

/-- `ProbabilityTheory.immunizedToAliveEmb` maps `ProbabilityTheory.immunizedRoot` to
`ProbabilityTheory.aliveRoot` $\omega$. -/
@[simp, grind =]
theorem immunizedToAliveEmb_root {ω : List ℕ → ℕ} {t : ℕ} (hroot : ω [] ≤ t) :
    immunizedToAliveEmb ω t (immunizedRoot hroot) = aliveRoot ω := rfl

/-- `ProbabilityTheory.immunizedTreeGraph` $\omega\;t$ is acyclic for all $\omega$ and $t$. -/
theorem isAcyclic_immunizedTreeGraph (ω : List ℕ → ℕ) (t : ℕ) :
    (immunizedTreeGraph ω t).IsAcyclic :=
  (isAcyclic_configTreeGraph ω).induce _

private lemma isRootedUlamHarrisSubtree_immunized {ω : List ℕ → ℕ} {t : ℕ} (hroot : ω [] ≤ t) :
    IsRootedUlamHarrisSubtree (immunizedAliveSet ω t) (ulamHarrisAliveSet ω) :=
  ⟨nil_mem_immunizedAliveSet_iff.mpr hroot, fun _ hu ↦ hu.1,
    fun _ _ huv hv ↦ ⟨mem_ulamHarrisAliveSet_of_prefix huv hv.1,
      fun w hwu ↦ hv.2 w (hwu.trans huv)⟩⟩

/-- Canonical ancestral walk from `ProbabilityTheory.immunizedRoot` to $u$ in
`ProbabilityTheory.immunizedTreeGraph` $\omega\;t$. -/
@[no_expose] def immunizedRootWalk {ω : List ℕ → ℕ} {t : ℕ} (hroot : ω [] ≤ t)
    (u : immunizedAliveSet ω t) :
    (immunizedTreeGraph ω t).Walk (immunizedRoot hroot) u :=
  (rootedSubtreeWalkAux (isRootedUlamHarrisSubtree_immunized hroot) u).val

/-- The canonical ancestral walk `ProbabilityTheory.immunizedRootWalk` to $u$ has length $|u|$. -/
@[simp, grind =]
theorem length_immunizedRootWalk {ω : List ℕ → ℕ} {t : ℕ} (hroot : ω [] ≤ t)
    (u : immunizedAliveSet ω t) :
    (immunizedRootWalk hroot u).length = u.val.length :=
  length_rootedSubtreeWalkAux (isRootedUlamHarrisSubtree_immunized hroot) u

/-- When $\omega([]) \le t$, `ProbabilityTheory.immunizedTreeGraph` $\omega\;t$ is connected. -/
theorem connected_immunizedTreeGraph {ω : List ℕ → ℕ} {t : ℕ} (hroot : ω [] ≤ t) :
    (immunizedTreeGraph ω t).Connected where
  preconnected u v :=
    ((immunizedRootWalk hroot u).reverse.append (immunizedRootWalk hroot v)).reachable
  nonempty := ⟨immunizedRoot hroot⟩

/-- When $\omega([]) \le t$, `ProbabilityTheory.immunizedTreeGraph` $\omega\;t$ is a tree
(`SimpleGraph.IsTree`). -/
theorem isTree_immunizedTreeGraph {ω : List ℕ → ℕ} {t : ℕ} (hroot : ω [] ≤ t) :
    (immunizedTreeGraph ω t).IsTree :=
  ⟨connected_immunizedTreeGraph hroot, isAcyclic_immunizedTreeGraph ω t⟩

/-- Exact extended geodesic distance $\mathrm{edist}(o_\omega, u) = |u|$ in
`ProbabilityTheory.immunizedTreeGraph` $\omega\;t$ when $\omega([]) \le t$. -/
@[simp, grind =]
theorem edist_immunizedRoot {ω : List ℕ → ℕ} {t : ℕ} (hroot : ω [] ≤ t)
    (u : immunizedAliveSet ω t) :
    (immunizedTreeGraph ω t).edist (immunizedRoot hroot) u = u.val.length :=
  edist_induce_root (isRootedUlamHarrisSubtree_immunized hroot) u

/-- Exact geodesic distance $\mathrm{dist}(o_\omega, u) = |u|$ in
`ProbabilityTheory.immunizedTreeGraph` $\omega\;t$ when $\omega([]) \le t$. -/
@[simp, grind =]
theorem dist_immunizedRoot {ω : List ℕ → ℕ} {t : ℕ} (hroot : ω [] ≤ t)
    (u : immunizedAliveSet ω t) :
    (immunizedTreeGraph ω t).dist (immunizedRoot hroot) u = u.val.length := by
  rw [SimpleGraph.dist, edist_immunizedRoot hroot, ENat.toNat_natCast]

/-- `SimpleGraph.LocallyFinite` instance on `ProbabilityTheory.immunizedTreeGraph` $\omega\;t$. -/
@[instance_reducible]
noncomputable def instLocallyFiniteImmunizedTreeGraph (ω : List ℕ → ℕ) (t : ℕ) :
    (immunizedTreeGraph ω t).LocallyFinite :=
  fun u ↦
    Fintype.ofInjective ((immunizedToTruncEmb ω t).mapNeighborSet u)
      ((immunizedToTruncEmb ω t).mapNeighborSet u).injective

attribute [instance] instLocallyFiniteImmunizedTreeGraph

/-- Every vertex of $T_{\mathrm{imm}}(\omega, t)$ has degree at most $t + 1$. -/
theorem degree_immunizedTreeGraph_le (ω : List ℕ → ℕ) (t : ℕ) (u : immunizedAliveSet ω t) :
    (immunizedTreeGraph ω t).degree u ≤ t + 1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_le_of_embedding ((immunizedToTruncEmb ω t).mapNeighborSet u)).trans
    ((SimpleGraph.card_neighborSet_eq_degree (G := aliveTreeGraph (truncOffspringConfig t ω))
      (v := immunizedToTruncEmb ω t u)).trans_le
      (degree_aliveTreeGraph_truncOffspringConfig_le ω t (immunizedToTruncEmb ω t u)))

end UlamHarrisTreeGraphs

end ProbabilityTheory
