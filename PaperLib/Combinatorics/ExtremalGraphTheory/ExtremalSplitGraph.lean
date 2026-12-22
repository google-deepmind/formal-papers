module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Extremal Split Graphs for Connected $P_k$-Free Clique Bounds

This module constructs the Kopylov–Balister–Győri–Lehel–Schelp extremal split graphs
$H_{n,k,a}$ on `Fin n` and establishes their connectivity, $P_k$-freeness, and exact
$s$-clique counts $f_s(n, k, a)$.

For parameters $n, k, a \in \mathbb{N}$ with $2a \le k$ and $k - a \le n$, the vertex set
`Fin n` partitions into three pairwise disjoint parts
- $A = \{v \in \mathrm{Fin}\,n \mid v < a\}$ of size $a$,
- $C = \{v \in \mathrm{Fin}\,n \mid a \le v < k - a\}$ of size $k - 2a$,
- $B = \{v \in \mathrm{Fin}\,n \mid k - a \le v\}$ of size $n - (k - a) = n - k + a$,
where $A \cup C$ induces a clique, every vertex of $A$ is adjacent to every vertex of $B$,
and $B$ is an independent set with no edges to $C$.

Whenever $a \ge 1$, the graph $H_{n,k,a}$ is connected; whenever $2a + 1 \le k$, every simple
path in $H_{n,k,a}$ has length strictly less than $k$; and for every $s \ge 1$, the number of
$s$-cliques equals
$$f_s(n, k, a) = \binom{k - a}{s} + (n - (k - a))\binom{a}{s - 1}.$$
Specializing to $s = 2$ and $a \in \{1, \lfloor (k - 1)/2 \rfloor\}$ recovers the
Kopylov–Balister–Győri–Lehel–Schelp bound on edges in connected $P_k$-free graphs.

## Main declarations

- `SimpleGraph.extremalCliqueCount`: the clique-count formula
  `f_s(n, k, a) = (k - a).choose s + (n - (k - a)) * a.choose (s - 1)`.
- `SimpleGraph.extremalCliqueCount_def`, `SimpleGraph.extremalCliqueCount_eq_of_le`,
  `SimpleGraph.extremalCliqueCount_two`, `SimpleGraph.max_extremalCliqueCount_two_eq`:
  definitional expansion, subtraction rewrite, edge specialization, and recovery of the
  Kopylov–Balister–Győri–Lehel–Schelp edge bound.
- `SimpleGraph.extremalSplitGraph`: the extremal split graph $H_{n,k,a}$ on `Fin n`, with
  decidable adjacency `SimpleGraph.instDecidableRelExtremalSplitGraphAdj` and
  `SimpleGraph.extremalSplitGraph_def` / `SimpleGraph.extremalSplitGraph_adj`.
- `SimpleGraph.extremalSplitGraphPartA`, `SimpleGraph.extremalSplitGraphPartC`,
  `SimpleGraph.extremalSplitGraphPartB`: the canonical three-part vertex partition, with
  membership, pairwise disjointness, covering, exact cardinality, clique, and independent-set
  lemmas.
- `SimpleGraph.connected_extremalSplitGraph`: $H_{n,k,a}$ is connected for $1 \le a$,
  $2a \le k$, $k - a \le n$.
- `SimpleGraph.length_lt_of_isPath_extremalSplitGraph`: every path in $H_{n,k,a}$ has length
  strictly less than $k$ whenever $2a + 1 \le k$.
- `SimpleGraph.card_cliqueFinset_extremalSplitGraph`,
  `SimpleGraph.card_edgeFinset_extremalSplitGraph`: exact $s$-clique and edge counts of
  $H_{n,k,a}$.
- `SimpleGraph.extremalSplitGraph_five_four_one_witness`: explicit non-vacuity and sharpness
  witness on `Fin 5` for $H_{5,4,1}$.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Extremal clique-count function -/

/-- The number of $s$-cliques in the extremal split graph $H_{n,k,a}$ (for $s \ge 1$,
$2a \le k$, $k - a \le n$), given by $\binom{k - a}{s} + (n - (k - a))\binom{a}{s - 1}$. -/
def extremalCliqueCount (n k a s : ℕ) : ℕ :=
  (k - a).choose s + (n - (k - a)) * a.choose (s - 1)

/-- Definitional expansion of `SimpleGraph.extremalCliqueCount`. -/
theorem extremalCliqueCount_def (n k a s : ℕ) :
    extremalCliqueCount n k a s = (k - a).choose s + (n - (k - a)) * a.choose (s - 1) :=
  rfl

/-- When $a \le k \le n$, `extremalCliqueCount n k a s` equals
$\binom{k - a}{s} + (n - k + a)\binom{a}{s - 1}$. -/
theorem extremalCliqueCount_eq_of_le {n k a s : ℕ} (hak : a ≤ k) (hkn : k ≤ n) :
    extremalCliqueCount n k a s = (k - a).choose s + (n - k + a) * a.choose (s - 1) := by
  have hsub : n - (k - a) = n - k + a := by omega
  rw [extremalCliqueCount_def, hsub]

/-- Specialization of `SimpleGraph.extremalCliqueCount` to edges ($s = 2$). -/
@[simp, grind =]
theorem extremalCliqueCount_two (n k a : ℕ) :
    extremalCliqueCount n k a 2 = (k - a).choose 2 + (n - (k - a)) * a := by
  simp [extremalCliqueCount_def]

/-- For $3 \le k \le n$, the maximum of `extremalCliqueCount n k a 2` over
$a \in \{1, \lfloor (k - 1)/2 \rfloor\}$ coincides with the
Kopylov–Balister–Győri–Lehel–Schelp bound
$\max\bigl\{\binom{k - 1}{2} + n - k + 1,\; \binom{\lceil (k + 1)/2 \rceil}{2}
  + \lfloor (k - 1)/2 \rfloor (n - \lceil (k + 1)/2 \rceil)\bigr\}$
(writing $\lceil (k + 1)/2 \rceil = (k + 2)/2$ in natural-number division). -/
theorem max_extremalCliqueCount_two_eq {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    max (extremalCliqueCount n k 1 2) (extremalCliqueCount n k ((k - 1) / 2) 2) =
      max ((k - 1).choose 2 + (n - k + 1))
        (((k + 2) / 2).choose 2 + ((k - 1) / 2) * (n - (k + 2) / 2)) := by
  have h1 : n - (k - 1) = n - k + 1 := by omega
  have h2 : k - (k - 1) / 2 = (k + 2) / 2 := by omega
  rw [extremalCliqueCount_two, extremalCliqueCount_two, h1, h2, Nat.mul_one, Nat.mul_comm]

/-! ### Extremal split graph and vertex partition -/

/-- The extremal split graph $H_{n,k,a}$ on `Fin n` with parts
$A = \{v \mid v < a\}$, $C = \{v \mid a \le v < k - a\}$, and $B = \{v \mid k - a \le v\}$.
Distinct vertices are adjacent iff at least one lies in $A$ or both lie in $A \cup C$. -/
def extremalSplitGraph (n k a : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.val < a ∨ v.val < a ∨ (u.val < k - a ∧ v.val < k - a))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit decidability of adjacency in `SimpleGraph.extremalSplitGraph`. -/
instance instDecidableRelExtremalSplitGraphAdj (n k a : ℕ) :
    DecidableRel (extremalSplitGraph n k a).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (u.val < a ∨ v.val < a ∨ (u.val < k - a ∧ v.val < k - a))))

/-- Definitional expansion of adjacency in `SimpleGraph.extremalSplitGraph`. -/
theorem extremalSplitGraph_def (n k a : ℕ) (u v : Fin n) :
    (extremalSplitGraph n k a).Adj u v ↔
      u ≠ v ∧ (u.val < a ∨ v.val < a ∨ (u.val < k - a ∧ v.val < k - a)) :=
  Iff.rfl

/-- Characterization of adjacency in `SimpleGraph.extremalSplitGraph`. -/
@[simp, grind =]
theorem extremalSplitGraph_adj {n k a : ℕ} {u v : Fin n} :
    (extremalSplitGraph n k a).Adj u v ↔
      u ≠ v ∧ (u.val < a ∨ v.val < a ∨ (u.val < k - a ∧ v.val < k - a)) :=
  Iff.rfl

/-- The hub part $A = \{v \in \mathrm{Fin}\,n \mid v < a\}$ of `SimpleGraph.extremalSplitGraph`. -/
def extremalSplitGraphPartA (n a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v ↦ v.val < a)

/-- The clique-remainder part $C = \{v \in \mathrm{Fin}\,n \mid a \le v < k - a\}$ of
`SimpleGraph.extremalSplitGraph`. -/
def extremalSplitGraphPartC (n k a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v ↦ a ≤ v.val ∧ v.val < k - a)

/-- The independent part $B = \{v \in \mathrm{Fin}\,n \mid k - a \le v\}$ of
`SimpleGraph.extremalSplitGraph`. -/
def extremalSplitGraphPartB (n k a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v ↦ k - a ≤ v.val)

/-- Definitional expansion of `SimpleGraph.extremalSplitGraphPartA`. -/
theorem extremalSplitGraphPartA_def (n a : ℕ) :
    extremalSplitGraphPartA n a = Finset.univ.filter (fun v : Fin n ↦ v.val < a) :=
  rfl

/-- Definitional expansion of `SimpleGraph.extremalSplitGraphPartC`. -/
theorem extremalSplitGraphPartC_def (n k a : ℕ) :
    extremalSplitGraphPartC n k a =
      Finset.univ.filter (fun v : Fin n ↦ a ≤ v.val ∧ v.val < k - a) :=
  rfl

/-- Definitional expansion of `SimpleGraph.extremalSplitGraphPartB`. -/
theorem extremalSplitGraphPartB_def (n k a : ℕ) :
    extremalSplitGraphPartB n k a = Finset.univ.filter (fun v : Fin n ↦ k - a ≤ v.val) :=
  rfl

@[simp, grind =]
theorem mem_extremalSplitGraphPartA {n a : ℕ} {v : Fin n} :
    v ∈ extremalSplitGraphPartA n a ↔ v.val < a := by
  simp [extremalSplitGraphPartA_def]

@[simp, grind =]
theorem mem_extremalSplitGraphPartC {n k a : ℕ} {v : Fin n} :
    v ∈ extremalSplitGraphPartC n k a ↔ a ≤ v.val ∧ v.val < k - a := by
  simp [extremalSplitGraphPartC_def]

@[simp, grind =]
theorem mem_extremalSplitGraphPartB {n k a : ℕ} {v : Fin n} :
    v ∈ extremalSplitGraphPartB n k a ↔ k - a ≤ v.val := by
  simp [extremalSplitGraphPartB_def]

/-- The parts $A$ and $C$ are disjoint. -/
theorem disjoint_extremalSplitGraphPartA_partC (n k a : ℕ) :
    Disjoint (extremalSplitGraphPartA n a) (extremalSplitGraphPartC n k a) :=
  Finset.disjoint_left.mpr fun _ hvA hvC ↦ by
    rw [mem_extremalSplitGraphPartA] at hvA; rw [mem_extremalSplitGraphPartC] at hvC; omega

/-- The parts $C$ and $B$ are disjoint. -/
theorem disjoint_extremalSplitGraphPartC_partB (n k a : ℕ) :
    Disjoint (extremalSplitGraphPartC n k a) (extremalSplitGraphPartB n k a) :=
  Finset.disjoint_left.mpr fun _ hvC hvB ↦ by
    rw [mem_extremalSplitGraphPartC] at hvC; rw [mem_extremalSplitGraphPartB] at hvB; omega

/-- When $2a \le k$, the parts $A$ and $B$ are disjoint. -/
theorem disjoint_extremalSplitGraphPartA_partB {n k a : ℕ} (hka : 2 * a ≤ k) :
    Disjoint (extremalSplitGraphPartA n a) (extremalSplitGraphPartB n k a) :=
  Finset.disjoint_left.mpr fun _ hvA hvB ↦ by
    rw [mem_extremalSplitGraphPartA] at hvA; rw [mem_extremalSplitGraphPartB] at hvB; omega

/-- The three parts $A, C, B$ cover `Fin n`. -/
theorem extremalSplitGraphPartA_union_partC_union_partB (n k a : ℕ) :
    (extremalSplitGraphPartA n a ∪ extremalSplitGraphPartC n k a) ∪
      extremalSplitGraphPartB n k a = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_extremalSplitGraphPartA, mem_extremalSplitGraphPartC,
    mem_extremalSplitGraphPartB, Finset.mem_univ, iff_true]
  omega

private lemma card_filter_ico_fin {n l r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter (fun v : Fin n ↦ l ≤ v.val ∧ v.val < r)).card = r - l := by
  rw [← Nat.card_Ico l r]
  refine Finset.card_bij (fun v _ ↦ v.val) ?_ (fun _ _ _ _ huv ↦ Fin.ext huv) ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact Finset.mem_Ico.mpr hv
  · intro i hi
    rw [Finset.mem_Ico] at hi
    exact ⟨⟨i, lt_of_lt_of_le hi.2 hr⟩, by simp [hi.1, hi.2], rfl⟩

/-- The cardinality of $A$ is $a$ whenever $a \le n$. -/
theorem card_extremalSplitGraphPartA {n a : ℕ} (ha : a ≤ n) :
    (extremalSplitGraphPartA n a).card = a := by
  have h : extremalSplitGraphPartA n a =
      Finset.univ.filter (fun v : Fin n ↦ 0 ≤ v.val ∧ v.val < a) := by ext v; simp
  rw [h, card_filter_ico_fin ha, Nat.sub_zero]

/-- The cardinality of $C$ is $k - 2a$ whenever $k - a \le n$. -/
theorem card_extremalSplitGraphPartC {n k a : ℕ} (hn : k - a ≤ n) :
    (extremalSplitGraphPartC n k a).card = k - 2 * a := by
  rw [extremalSplitGraphPartC_def, card_filter_ico_fin hn]; omega

/-- The cardinality of $B$ is $n - (k - a)$. -/
theorem card_extremalSplitGraphPartB (n k a : ℕ) :
    (extremalSplitGraphPartB n k a).card = n - (k - a) := by
  have h : extremalSplitGraphPartB n k a =
      Finset.univ.filter (fun v : Fin n ↦ k - a ≤ v.val ∧ v.val < n) := by ext v; simp
  rw [h, card_filter_ico_fin le_rfl]

/-- When $2a \le k$, the union $A \cup C$ is a clique in $H_{n,k,a}$. -/
theorem isClique_extremalSplitGraph_partA_union_partC {n k a : ℕ} (hka : 2 * a ≤ k) :
    (extremalSplitGraph n k a).IsClique
      (extremalSplitGraphPartA n a ∪ extremalSplitGraphPartC n k a : Finset (Fin n)) := by
  intro u hu v hv huv
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, mem_extremalSplitGraphPartA,
    mem_extremalSplitGraphPartC] at hu hv
  rw [extremalSplitGraph_adj]
  exact ⟨huv, by omega⟩

/-- When $2a \le k$, the part $B$ is an independent set in $H_{n,k,a}$. -/
theorem isIndepSet_extremalSplitGraph_partB {n k a : ℕ} (hka : 2 * a ≤ k) :
    (extremalSplitGraph n k a).IsIndepSet (extremalSplitGraphPartB n k a : Set (Fin n)) := by
  intro u hu v hv _ hadj
  rw [Finset.mem_coe, mem_extremalSplitGraphPartB] at hu hv
  rw [extremalSplitGraph_adj] at hadj
  omega

/-! ### Connectivity -/

/-- The extremal split graph $H_{n,k,a}$ is connected whenever $1 \le a$, $2a \le k$, and
$k - a \le n$. -/
theorem connected_extremalSplitGraph {n k a : ℕ} (ha : 1 ≤ a) (hka : 2 * a ≤ k)
    (hn : k - a ≤ n) : (extremalSplitGraph n k a).Connected := by
  have hn0 : 0 < n := by omega
  let v₀ : Fin n := ⟨0, hn0⟩
  have hreach : ∀ v : Fin n, (extremalSplitGraph n k a).Reachable v₀ v := by
    intro v
    by_cases hv : v = v₀
    · rw [hv]
    · refine Adj.reachable ?_
      rw [extremalSplitGraph_adj]
      exact ⟨Ne.symm hv, Or.inl (show (0 : ℕ) < a by omega)⟩
  have : Nonempty (Fin n) := ⟨v₀⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-! ### Path length bound ($P_k$-freeness) -/

private lemma countP_add_countP_add_countP_eq_length {n k a : ℕ} (hka : 2 * a + 1 ≤ k)
    (l : List (Fin n)) :
    l.countP (fun x ↦ decide (x.val < a)) +
      l.countP (fun x ↦ decide (a ≤ x.val ∧ x.val < k - a)) +
      l.countP (fun x ↦ decide (k - a ≤ x.val)) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons, decide_eq_true_eq]
    split_ifs <;> omega

private lemma countB_support_le_countA_support_add {n k a : ℕ} (hka : 2 * a + 1 ≤ k)
    {u v : Fin n} (p : (extremalSplitGraph n k a).Walk u v) :
    p.support.countP (fun x ↦ decide (k - a ≤ x.val)) ≤
      p.support.countP (fun x ↦ decide (x.val < a)) + (if k - a ≤ u.val then 1 else 0) := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.countP_cons, List.countP_nil, decide_eq_true_eq]
    split_ifs <;> omega
  | @cons u w v h q ih =>
    rw [extremalSplitGraph_adj] at h
    simp only [Walk.support_cons, List.countP_cons, decide_eq_true_eq]
    by_cases huB : k - a ≤ u.val
    · have huA : ¬ (u.val < a) := by omega
      have hwB : ¬ (k - a ≤ w.val) := by omega
      simp only [huB, huA, hwB, ↓reduceIte] at ih ⊢
      omega
    · by_cases huA : u.val < a
      · simp only [huB, huA, ↓reduceIte] at ih ⊢
        split_ifs at ih <;> omega
      · have hwB : ¬ (k - a ≤ w.val) := by omega
        simp only [huB, huA, hwB, ↓reduceIte] at ih ⊢
        omega

private lemma countB_support_le_countA_support_of_exists_partC {n k a : ℕ} (hka : 2 * a + 1 ≤ k)
    {u v : Fin n} (p : (extremalSplitGraph n k a).Walk u v)
    (hC : ∃ z ∈ p.support, a ≤ z.val ∧ z.val < k - a) :
    p.support.countP (fun x ↦ decide (k - a ≤ x.val)) ≤
        p.support.countP (fun x ↦ decide (x.val < a)) ∧
      (u.val < a →
        p.support.countP (fun x ↦ decide (k - a ≤ x.val)) + 1 ≤
          p.support.countP (fun x ↦ decide (x.val < a))) := by
  induction p with
  | nil =>
    obtain ⟨z, hz, hzC⟩ := hC
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    simp only [Walk.support_nil, List.countP_cons, List.countP_nil, decide_eq_true_eq]
    have huB : ¬ (k - a ≤ z.val) := by omega
    have huA : ¬ (z.val < a) := by omega
    simp only [huB, huA, ↓reduceIte]
    exact ⟨le_rfl, False.elim⟩
  | @cons u w v h q ih =>
    rw [extremalSplitGraph_adj] at h
    simp only [Walk.support_cons, List.countP_cons, decide_eq_true_eq]
    by_cases huC : a ≤ u.val ∧ u.val < k - a
    · have huB : ¬ (k - a ≤ u.val) := by omega
      have huA : ¬ (u.val < a) := by omega
      have hwB : ¬ (k - a ≤ w.val) := by omega
      have hq := countB_support_le_countA_support_add hka q
      simp only [hwB, ↓reduceIte] at hq
      simp only [huB, huA, ↓reduceIte]
      exact ⟨by omega, False.elim⟩
    · have hCq : ∃ z ∈ q.support, a ≤ z.val ∧ z.val < k - a := by
        obtain ⟨z, hz, hzC⟩ := hC
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hzq
        · exact False.elim (huC hzC)
        · exact ⟨z, hzq, hzC⟩
      obtain ⟨ih1, ih2⟩ := ih hCq
      by_cases huB : k - a ≤ u.val
      · have huA : ¬ (u.val < a) := by omega
        have hwA : w.val < a := by omega
        have hstep := ih2 hwA
        simp only [huB, huA, ↓reduceIte]
        exact ⟨by omega, False.elim⟩
      · have huA : u.val < a := by omega
        simp only [huB, huA, ↓reduceIte]
        exact ⟨by omega, fun _ ↦ by omega⟩

private lemma countP_le_card_filter_of_nodup {n : ℕ} {l : List (Fin n)} (hl : l.Nodup)
    (P : Fin n → Prop) [DecidablePred P] :
    l.countP (fun x ↦ decide (P x)) ≤ (Finset.univ.filter P).card := by
  rw [List.countP_eq_length_filter]
  have hnd : (l.filter (fun x ↦ decide (P x))).Nodup := hl.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun x hx ↦ ?_
  rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.2⟩

private lemma card_partA_le (n a : ℕ) : (extremalSplitGraphPartA n a).card ≤ a := by
  calc (extremalSplitGraphPartA n a).card
      ≤ (Finset.range a).card := by
        refine Finset.card_le_card_of_injOn (fun v : Fin n ↦ v.val) ?_ ?_
        · intro v hv
          rw [Finset.mem_coe, mem_extremalSplitGraphPartA] at hv
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr hv)
        · intro u _ v _ huv
          exact Fin.ext huv
    _ = a := Finset.card_range a

private lemma card_partC_le (n k a : ℕ) : (extremalSplitGraphPartC n k a).card ≤ k - 2 * a := by
  calc (extremalSplitGraphPartC n k a).card
      ≤ (Finset.Ico a (k - a)).card := by
        refine Finset.card_le_card_of_injOn (fun v : Fin n ↦ v.val) ?_ ?_
        · intro v hv
          rw [Finset.mem_coe, mem_extremalSplitGraphPartC] at hv
          exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr hv)
        · intro u _ v _ huv
          exact Fin.ext huv
    _ = k - 2 * a := by rw [Nat.card_Ico]; omega

/-- Every simple path in $H_{n,k,a}$ has length strictly less than $k$ whenever
$2a + 1 \le k$. -/
theorem length_lt_of_isPath_extremalSplitGraph {n k a : ℕ} (hka : 2 * a + 1 ≤ k)
    {u v : Fin n} {p : (extremalSplitGraph n k a).Walk u v} (hp : p.IsPath) :
    p.length < k := by
  have hsum := countP_add_countP_add_countP_eq_length hka p.support
  have hA : p.support.countP (fun x ↦ decide (x.val < a)) ≤ a :=
    (countP_le_card_filter_of_nodup hp.support_nodup (fun x : Fin n ↦ x.val < a)).trans
      (card_partA_le n a)
  have hC : p.support.countP (fun x ↦ decide (a ≤ x.val ∧ x.val < k - a)) ≤ k - 2 * a :=
    (countP_le_card_filter_of_nodup hp.support_nodup
      (fun x : Fin n ↦ a ≤ x.val ∧ x.val < k - a)).trans (card_partC_le n k a)
  have hsup : p.support.length ≤ k := by
    by_cases hC0 : p.support.countP (fun x ↦ decide (a ≤ x.val ∧ x.val < k - a)) = 0
    · have hB := countB_support_le_countA_support_add hka p
      split_ifs at hB <;> omega
    · have hCpos : 0 < p.support.countP (fun x ↦ decide (a ≤ x.val ∧ x.val < k - a)) := by omega
      rw [List.countP_pos_iff] at hCpos
      have hex : ∃ z ∈ p.support, a ≤ z.val ∧ z.val < k - a := by
        obtain ⟨z, hz, hzC⟩ := hCpos
        exact ⟨z, hz, of_decide_eq_true hzC⟩
      have hB := (countB_support_le_countA_support_of_exists_partC hka p hex).1
      omega
  have hlen : p.support.length = p.length + 1 := Walk.length_support p
  omega

/-! ### Exact clique and edge counts -/

/-- For $2a \le k$, $k - a \le n$, and $1 \le s$, the number of $s$-cliques in $H_{n,k,a}$
equals `extremalCliqueCount n k a s`. -/
theorem card_cliqueFinset_extremalSplitGraph {n k a s : ℕ} (hka : 2 * a ≤ k) (hn : k - a ≤ n)
    (hs : 1 ≤ s) :
    ((extremalSplitGraph n k a).cliqueFinset s).card = extremalCliqueCount n k a s := by
  let A := extremalSplitGraphPartA n a
  let B := extremalSplitGraphPartB n k a
  let AC : Finset (Fin n) := Finset.univ.filter (fun v ↦ v.val < k - a)
  let cliquesAC : Finset (Finset (Fin n)) := AC.powersetCard s
  let cliquesB : Finset (Finset (Fin n)) :=
    (B ×ˢ A.powersetCard (s - 1)).image (fun p ↦ insert p.1 p.2)
  have hAC_card : AC.card = k - a := by
    have hAC_eq : AC = Finset.univ.filter (fun v : Fin n ↦ 0 ≤ v.val ∧ v.val < k - a) := by
      ext v
      simp [AC]
    rw [hAC_eq, card_filter_ico_fin hn, Nat.sub_zero]
  have hunion : (extremalSplitGraph n k a).cliqueFinset s = cliquesAC ∪ cliquesB := by
    ext t
    simp only [mem_cliqueFinset_iff, isNClique_iff, Finset.mem_union, cliquesAC, cliquesB,
      Finset.mem_powersetCard, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨htcl, htcard⟩
      by_cases hsub : t ⊆ AC
      · exact Or.inl ⟨hsub, htcard⟩
      · right
        rw [Finset.not_subset] at hsub
        obtain ⟨b, hbt, hbAC⟩ := hsub
        simp only [AC, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hbAC
        refine ⟨(b, t.erase b), ⟨?_, ?_, ?_⟩, Finset.insert_erase hbt⟩
        · exact mem_extremalSplitGraphPartB.mpr hbAC
        · intro x hx
          have hxb : x ≠ b := Finset.ne_of_mem_erase hx
          have hxt : x ∈ t := Finset.mem_of_mem_erase hx
          have hadj : (extremalSplitGraph n k a).Adj b x := htcl hbt hxt hxb.symm
          rw [extremalSplitGraph_adj] at hadj
          exact mem_extremalSplitGraphPartA.mpr (by omega)
        · rw [Finset.card_erase_of_mem hbt, htcard]
    · rintro (⟨hsub, htcard⟩ | ⟨⟨b, t'⟩, ⟨hbB, ht'A, ht'card⟩, rfl⟩)
      · refine ⟨fun u hu v hv huv ↦ ?_, htcard⟩
        have hu' := Finset.mem_filter.mp (hsub hu)
        have hv' := Finset.mem_filter.mp (hsub hv)
        rw [extremalSplitGraph_adj]
        exact ⟨huv, Or.inr (Or.inr ⟨hu'.2, hv'.2⟩)⟩
      · dsimp only at hbB ht'A ht'card ⊢
        rw [mem_extremalSplitGraphPartB] at hbB
        have hbnot : b ∉ t' := by
          intro hbt'
          have := mem_extremalSplitGraphPartA.mp (ht'A hbt')
          omega
        refine ⟨fun u hu v hv huv ↦ ?_, ?_⟩
        · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
          rw [extremalSplitGraph_adj]
          rcases hu with rfl | hut'
          · rcases hv with rfl | hvt'
            · exact False.elim (huv rfl)
            · exact ⟨huv, Or.inr (Or.inl (mem_extremalSplitGraphPartA.mp (ht'A hvt')))⟩
          · exact ⟨huv, Or.inl (mem_extremalSplitGraphPartA.mp (ht'A hut'))⟩
        · rw [Finset.card_insert_of_notMem hbnot, ht'card]
          omega
  have hdisj : Disjoint cliquesAC cliquesB := by
    rw [Finset.disjoint_left]
    intro t htAC htB
    simp only [cliquesAC, Finset.mem_powersetCard] at htAC
    simp only [cliquesB, Finset.mem_image, Finset.mem_product] at htB
    obtain ⟨⟨b, t'⟩, ⟨hbB, -⟩, rfl⟩ := htB
    dsimp only at hbB htAC
    have hbAC := Finset.mem_filter.mp (htAC.1 (Finset.mem_insert_self b t'))
    rw [mem_extremalSplitGraphPartB] at hbB
    omega
  have hinj : Set.InjOn (fun p : Fin n × Finset (Fin n) ↦ insert p.1 p.2)
      ↑(B ×ˢ A.powersetCard (s - 1)) := by
    rintro ⟨b₁, t₁⟩ h₁ ⟨b₂, t₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at h₁ h₂
    dsimp only at heq
    have hb1B := mem_extremalSplitGraphPartB.mp h₁.1
    have hb1not1 : b₁ ∉ t₁ := fun h ↦ by
      have := mem_extremalSplitGraphPartA.mp (h₁.2.1 h); omega
    have hb1not2 : b₁ ∉ t₂ := fun h ↦ by
      have := mem_extremalSplitGraphPartA.mp (h₂.2.1 h); omega
    have hb12 : b₁ = b₂ := by
      have hmem : b₁ ∈ insert b₂ t₂ := heq ▸ Finset.mem_insert_self b₁ t₁
      rcases Finset.mem_insert.mp hmem with h | hbt2
      · exact h
      · exact False.elim (hb1not2 hbt2)
    subst hb12
    have ht12 : t₁ = t₂ := by
      have her := congrArg (fun u ↦ u.erase b₁) heq
      simpa [Finset.erase_insert hb1not1, Finset.erase_insert hb1not2] using her
    exact Prod.ext rfl ht12
  rw [hunion, Finset.card_union_of_disjoint hdisj, extremalCliqueCount_def]
  congr 1
  · rw [Finset.card_powersetCard, hAC_card]
  · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_powersetCard,
      card_extremalSplitGraphPartB, card_extremalSplitGraphPartA (by omega)]

private lemma card_edgeFinset_eq_card_cliqueFinset_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card = (G.cliqueFinset 2).card := by
  refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he
      rw [mem_cliqueFinset_iff, isNClique_iff, Sym2.toFinset_mk_eq]
      refine ⟨?_, Finset.card_pair hadj.ne⟩
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · exact hadj
      · exact hadj.symm
      · exact False.elim (hxy rfl)
  · intro e₁ _ e₂ _ heq
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        simp only [Sym2.toFinset_mk_eq] at heq
        have hu1 : u₁ ∈ ({u₂, v₂} : Finset V) := heq ▸ Finset.mem_insert_self u₁ {v₁}
        have hv1 : v₁ ∈ ({u₂, v₂} : Finset V) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
        have hu2 : u₂ ∈ ({u₁, v₁} : Finset V) :=
          heq.symm ▸ Finset.mem_insert_self u₂ {v₂}
        have hv2 : v₂ ∈ ({u₁, v₁} : Finset V) :=
          heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1 hu2 hv2
        rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl <;> simp_all [Sym2.eq_swap]
  · intro t ht
    rw [mem_cliqueFinset_iff, isNClique_iff, Finset.card_eq_two] at ht
    obtain ⟨hcl, u, v, huv, rfl⟩ := ht
    refine ⟨s(u, v), ?_, Sym2.toFinset_mk_eq⟩
    rw [mem_edgeFinset]
    exact hcl (Finset.mem_insert_self u {v})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv

/-- For $2a \le k$ and $k - a \le n$, the number of edges in $H_{n,k,a}$ equals
`extremalCliqueCount n k a 2`. -/
theorem card_edgeFinset_extremalSplitGraph {n k a : ℕ} (hka : 2 * a ≤ k) (hn : k - a ≤ n) :
    (extremalSplitGraph n k a).edgeFinset.card = extremalCliqueCount n k a 2 := by
  rw [card_edgeFinset_eq_card_cliqueFinset_two,
    card_cliqueFinset_extremalSplitGraph hka hn (by omega)]

/-! ### Non-vacuity and sharpness witness -/

/-- Non-vacuity and sharpness witness on `Fin 5`: the extremal split graph $H_{5,4,1}$ is
connected, has no path of length $4$ (while containing a path of length $3$), has $5$ edges
(equivalently, $5$ two-cliques), and is non-complete. -/
theorem extremalSplitGraph_five_four_one_witness :
    (extremalSplitGraph 5 4 1).Connected ∧
      (∀ ⦃u v : Fin 5⦄ (p : (extremalSplitGraph 5 4 1).Walk u v),
        p.IsPath → p.length < 4) ∧
      (extremalSplitGraph 5 4 1).edgeFinset.card = 5 ∧
      ((extremalSplitGraph 5 4 1).cliqueFinset 2).card = 5 ∧
      ¬ (extremalSplitGraph 5 4 1).Adj ⟨3, by omega⟩ ⟨4, by omega⟩ ∧
      ∃ (u v : Fin 5) (p : (extremalSplitGraph 5 4 1).Walk u v), p.IsPath ∧ p.length = 3 := by
  refine ⟨connected_extremalSplitGraph (by omega) (by omega) (by omega),
    fun _ _ _ hp ↦ length_lt_of_isPath_extremalSplitGraph (by omega) hp, ?_, ?_, ?_, ?_⟩
  · rw [card_edgeFinset_extremalSplitGraph (by omega) (by omega)]
    decide
  · rw [card_cliqueFinset_extremalSplitGraph (by omega) (by omega) (by omega)]
    decide
  · simp [extremalSplitGraph_adj]
  · let G := extremalSplitGraph 5 4 1
    have h30 : G.Adj ⟨3, by omega⟩ ⟨0, by omega⟩ := by decide
    have h01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by decide
    have h12 : G.Adj ⟨1, by omega⟩ ⟨2, by omega⟩ := by decide
    refine ⟨⟨3, by omega⟩, ⟨2, by omega⟩,
      Walk.cons h30 (Walk.cons h01 (Walk.cons h12 Walk.nil)), ?_, rfl⟩
    simp [Walk.isPath_def]

end SimpleGraph
