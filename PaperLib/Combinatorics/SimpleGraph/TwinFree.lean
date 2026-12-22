module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

/-!
# Twins and Twin-Free Simple Graphs

Reusable foundations for open and closed twin pairs, twin-free graphs, modular and neighborhood
characterizations, complementation and isomorphism invariance, extremal degree bounds, small-order
obstructions on `2`, `3`, and `4` vertices, path-graph twin-freeness, and single-vertex disjoint
sum and join extensions on canonical Mathlib `SimpleGraph` carriers under standard Lean axioms.

## Main declarations

- **Twin pairs**: `SimpleGraph.IsTwinPair`, `SimpleGraph.isTwinPair_def`,
  `SimpleGraph.isTwinPair_iff`,
  `SimpleGraph.isTwinPair_iff_neighborSet_eq_or_closedNeighborSet_eq`,
  `SimpleGraph.isTwinPair_iff_isModule_pair`, `SimpleGraph.isTwinPair_compl_iff`,
  `SimpleGraph.Iso.isTwinPair_iff`, `SimpleGraph.instDecidableIsTwinPair`.
- **Twin-free graphs**: `SimpleGraph.IsTwinFreeGraph`, `SimpleGraph.isTwinFreeGraph_def`,
  `SimpleGraph.isTwinFreeGraph_iff`, `SimpleGraph.isTwinFreeGraph_iff_forall_not_isTwinPair`,
  `SimpleGraph.isTwinFreeGraph_iff_neighborSet_and_closedNeighborSet`,
  `SimpleGraph.isTwinFreeGraph_of_subsingleton`, `SimpleGraph.isTwinFreeGraph_compl_iff`,
  `SimpleGraph.Iso.isTwinFreeGraph_iff`, `SimpleGraph.instDecidableIsTwinFreeGraph`.
- **Small-order obstructions and extremal degree bounds**:
  `SimpleGraph.not_isTwinFreeGraph_of_card_eq_two`,
  `SimpleGraph.not_isTwinFreeGraph_of_card_eq_three`,
  `SimpleGraph.IsTwinFreeGraph.subsingleton_neighborSet_eq_empty`,
  `SimpleGraph.IsTwinFreeGraph.subsingleton_closedNeighborSet_eq_univ`,
  `SimpleGraph.IsTwinFreeGraph.card_filter_degree_zero_or_pred_le_one`,
  `SimpleGraph.IsTwinFreeGraph.degree_ne_zero_and_ne_three_of_card_eq_four`,
  `SimpleGraph.IsTwinFreeGraph.card_filter_degree_zero_or_pred_eq_zero_of_card_eq_four`.
- **Path graphs and single-vertex extensions**:
  `SimpleGraph.neighborSet_pathGraph_nonempty`, `SimpleGraph.isTwinFreeGraph_pathGraph`,
  `SimpleGraph.isTwinFreeGraph_sum_bot_of_subsingleton`,
  `SimpleGraph.isTwinFreeGraph_join_top_of_subsingleton`.
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Twin Pairs and Modular Characterizations -/

section Twins

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Two vertices `u` and `v` form a **twin pair** (false/open or true/closed twins) in `G` if they
are distinct and $N_G(u) \setminus \{v\} = N_G(v) \setminus \{u\}$. -/
def IsTwinPair (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ G.neighborSet u \ {v} = G.neighborSet v \ {u}

theorem isTwinPair_def (G : SimpleGraph V) (u v : V) :
    G.IsTwinPair u v = (u ≠ v ∧ G.neighborSet u \ {v} = G.neighborSet v \ {u}) := by rfl

@[grind =]
theorem isTwinPair_iff {u v : V} :
    G.IsTwinPair u v ↔ u ≠ v ∧ G.neighborSet u \ {v} = G.neighborSet v \ {u} := Iff.rfl

/-- Distinctness projection from `SimpleGraph.IsTwinPair`. -/
theorem IsTwinPair.ne {u v : V} (h : G.IsTwinPair u v) : u ≠ v := h.1

/-- Symmetry of `SimpleGraph.IsTwinPair`. -/
@[symm]
theorem IsTwinPair.symm {u v : V} (h : G.IsTwinPair u v) : G.IsTwinPair v u :=
  ⟨h.1.symm, h.2.symm⟩

/-- Commutativity of `SimpleGraph.IsTwinPair`. -/
theorem isTwinPair_comm {u v : V} : G.IsTwinPair u v ↔ G.IsTwinPair v u :=
  ⟨IsTwinPair.symm, IsTwinPair.symm⟩

/-- Irreflexivity of `SimpleGraph.IsTwinPair`. -/
@[simp]
theorem not_isTwinPair_self (G : SimpleGraph V) (u : V) : ¬ G.IsTwinPair u u :=
  fun h ↦ h.ne rfl

/-- Distinct vertices `u` and `v` form a twin pair iff $N_G(u) = N_G(v)$ or $N_G[u] = N_G[v]$. -/
theorem isTwinPair_iff_neighborSet_eq_or_closedNeighborSet_eq {u v : V} :
    G.IsTwinPair u v ↔ u ≠ v ∧
      (G.neighborSet u = G.neighborSet v ∨ G.closedNeighborSet u = G.closedNeighborSet v) := by
  rw [isTwinPair_iff]
  refine and_congr_right fun _ ↦ ⟨fun hdiff ↦ ?_, ?_⟩
  · by_cases hadj : G.Adj u v
    · refine Or.inr (Set.ext fun w ↦ ?_)
      rcases eq_or_ne w u with rfl | hwu; · simp [hadj.symm]
      rcases eq_or_ne w v with rfl | hwv; · simp [hadj]
      simpa [mem_closedNeighborSet, hwu, hwv] using Set.ext_iff.mp hdiff w
    · refine Or.inl (Set.ext fun w ↦ ?_)
      rcases eq_or_ne w u with rfl | hwu; · simp [G.adj_comm v w, hadj]
      rcases eq_or_ne w v with rfl | hwv; · simp [hadj]
      simpa [hwu, hwv] using Set.ext_iff.mp hdiff w
  · rintro (hopen | hclosed)
    · ext w
      rcases eq_or_ne w u with rfl | hwu; · simp
      rcases eq_or_ne w v with rfl | hwv; · simp
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, hopen, hwu, hwv, not_false_eq_true]
    · ext w
      rcases eq_or_ne w u with rfl | hwu; · simp
      rcases eq_or_ne w v with rfl | hwv; · simp
      simpa [mem_closedNeighborSet, hwu, hwv] using Set.ext_iff.mp hclosed w

/-- `u` and `v` form a twin pair in `G` iff `u ≠ v` and `{u, v}` is a graph module of `G`. -/
theorem isTwinPair_iff_isModule_pair {u v : V} :
    G.IsTwinPair u v ↔ u ≠ v ∧ G.IsModule {u, v} := by
  rw [isTwinPair_iff, isModule_iff]
  refine and_congr_right fun _ ↦ ⟨fun hdiff x hx a b ha hb ↦ ?_, fun hmod ↦ Set.ext fun x ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx ha hb
    have hm := Set.ext_iff.mp hdiff x
    simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff, hx.1, hx.2,
      not_false_eq_true, and_true] at hm
    rw [G.adj_comm u x, G.adj_comm v x] at hm
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact Iff.rfl | exact hm | exact hm.symm
  · rcases eq_or_ne x u with rfl | hxu; · simp
    rcases eq_or_ne x v with rfl | hxv; · simp
    have hx : x ∉ ({u, v} : Set V) := by simp [hxu, hxv]
    have hm := hmod hx (Or.inl rfl) (Or.inr rfl)
    rw [G.adj_comm x u, G.adj_comm x v] at hm
    simpa [Set.mem_sdiff, hxu, hxv] using hm

/-- Twin pairs are invariant under graph complementation. -/
@[simp]
theorem isTwinPair_compl_iff {u v : V} : Gᶜ.IsTwinPair u v ↔ G.IsTwinPair u v := by
  rw [isTwinPair_iff_isModule_pair, isTwinPair_iff_isModule_pair, isModule_compl]

/-- Graph isomorphisms preserve and reflect twin pairs. -/
theorem Iso.isTwinPair_iff (e : G ≃g H) {u v : V} :
    H.IsTwinPair (e u) (e v) ↔ G.IsTwinPair u v := by
  rw [isTwinPair_iff_isModule_pair, isTwinPair_iff_isModule_pair, e.injective.ne_iff]
  have himg : e '' ({u, v} : Set V) = {e u, e v} := by simp
  rw [← himg, e.isModule_image_iff]

/-- Decidability of `SimpleGraph.IsTwinPair` on finite decidable graphs. -/
instance instDecidableIsTwinPair [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : Decidable (G.IsTwinPair u v) :=
  decidable_of_iff' (u ≠ v ∧ ∀ x : V, x ≠ u → x ≠ v → (G.Adj x u ↔ G.Adj x v)) <| by
    rw [isTwinPair_iff_isModule_pair, isModule_iff]
    refine and_congr_right fun _ ↦ ⟨fun h x hxu hxv ↦ h (by simp [hxu, hxv]) (Or.inl rfl)
      (Or.inr rfl), fun h x hx a b ha hb ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact Iff.rfl | exact h x hx.1 hx.2 | exact (h x hx.1 hx.2).symm

/-! ### 2. Twin-Free Graphs, Extremal Degrees, and Constructions -/

/-- A graph `G` is **twin-free** (with respect to both open and closed twins) if
$N_G(u) \setminus \{v\} = N_G(v) \setminus \{u\}$ forces $u = v$. -/
def IsTwinFreeGraph (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, G.neighborSet u \ {v} = G.neighborSet v \ {u} → u = v

theorem isTwinFreeGraph_def (G : SimpleGraph V) :
    G.IsTwinFreeGraph =
      ∀ ⦃u v : V⦄, G.neighborSet u \ {v} = G.neighborSet v \ {u} → u = v := by rfl

@[grind =]
theorem isTwinFreeGraph_iff :
    G.IsTwinFreeGraph ↔ ∀ ⦃u v : V⦄, G.neighborSet u \ {v} = G.neighborSet v \ {u} → u = v :=
  Iff.rfl

/-- A graph is twin-free iff no pair of vertices is a twin pair. -/
theorem isTwinFreeGraph_iff_forall_not_isTwinPair :
    G.IsTwinFreeGraph ↔ ∀ u v, ¬ G.IsTwinPair u v := by
  simp only [isTwinFreeGraph_iff, isTwinPair_iff, not_and]
  exact ⟨fun h u v huv hdiff ↦ huv (h hdiff),
    fun h u v hdiff ↦ by_contra fun huv ↦ h u v huv hdiff⟩

/-- A graph is twin-free iff both $v \mapsto N_G(v)$ and $v \mapsto N_G[v]$ are injective. -/
theorem isTwinFreeGraph_iff_neighborSet_and_closedNeighborSet :
    G.IsTwinFreeGraph ↔
      (∀ ⦃u v : V⦄, G.neighborSet u = G.neighborSet v → u = v) ∧
      (∀ ⦃u v : V⦄, G.closedNeighborSet u = G.closedNeighborSet v → u = v) := by
  simp only [isTwinFreeGraph_iff_forall_not_isTwinPair,
    isTwinPair_iff_neighborSet_eq_or_closedNeighborSet_eq, not_and, not_or]
  refine ⟨fun h ↦ ⟨fun u v ho ↦ by_contra fun huv ↦ (h u v huv).1 ho,
    fun u v hc ↦ by_contra fun huv ↦ (h u v huv).2 hc⟩,
    fun ⟨ho, hc⟩ u v huv ↦ ⟨fun h ↦ huv (ho h), fun h ↦ huv (hc h)⟩⟩

/-- Every graph on a subsingleton vertex type is twin-free. -/
theorem isTwinFreeGraph_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.IsTwinFreeGraph := fun _ _ _ ↦ Subsingleton.elim _ _

/-- Being twin-free is invariant under graph complementation. -/
@[simp]
theorem isTwinFreeGraph_compl_iff : Gᶜ.IsTwinFreeGraph ↔ G.IsTwinFreeGraph := by
  simp only [isTwinFreeGraph_iff_forall_not_isTwinPair, isTwinPair_compl_iff]

/-- Being twin-free is invariant under graph isomorphism. -/
theorem Iso.isTwinFreeGraph_iff (e : G ≃g H) : G.IsTwinFreeGraph ↔ H.IsTwinFreeGraph := by
  simp only [isTwinFreeGraph_iff_forall_not_isTwinPair]
  exact ⟨fun h x y hxy ↦ h (e.symm x) (e.symm y) (e.symm.isTwinPair_iff.mpr hxy),
    fun h u v huv ↦ h (e u) (e v) (e.isTwinPair_iff.mpr huv)⟩

/-- Decidability of `SimpleGraph.IsTwinFreeGraph` on finite decidable graphs. -/
instance instDecidableIsTwinFreeGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Decidable G.IsTwinFreeGraph :=
  decidable_of_iff' (∀ u v : V, ¬ G.IsTwinPair u v) isTwinFreeGraph_iff_forall_not_isTwinPair

/-- No `2`-vertex simple graph is twin-free. -/
theorem not_isTwinFreeGraph_of_card_eq_two [Fintype V] {G : SimpleGraph V}
    (h : Fintype.card V = 2) : ¬ G.IsTwinFreeGraph := by
  classical
  obtain ⟨u, v, huv, huniv⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans h)
  intro hG
  refine isTwinFreeGraph_iff_forall_not_isTwinPair.mp hG u v
    (isTwinPair_iff_isModule_pair.mpr ⟨huv, isModule_iff.mpr fun x hx ↦ ?_⟩)
  have hxmem : x ∈ (Finset.univ : Finset V) := Finset.mem_univ x
  rw [huniv, Finset.mem_insert, Finset.mem_singleton] at hxmem
  exact absurd hxmem (by simpa using hx)

/-- No `3`-vertex simple graph is twin-free. -/
theorem not_isTwinFreeGraph_of_card_eq_three [Fintype V] {G : SimpleGraph V}
    (h : Fintype.card V = 3) : ¬ G.IsTwinFreeGraph := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, huniv⟩ := Finset.card_eq_three.mp (Finset.card_univ.trans h)
  intro hG
  have hmem : ∀ x : V, x = a ∨ x = b ∨ x = c := fun x ↦ by
    simpa [huniv] using Finset.mem_univ x
  have hpair : ∀ x y z : V, x ≠ y → (∀ w : V, w = x ∨ w = y ∨ w = z) →
      ¬ (G.Adj z x ↔ G.Adj z y) := fun x y z hxy hall hiff ↦ by
    refine isTwinFreeGraph_iff_forall_not_isTwinPair.mp hG x y
      (isTwinPair_iff_isModule_pair.mpr ⟨hxy, isModule_iff.mpr fun w hw p q hp hq ↦ ?_⟩)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw hp hq
    have hwz : w = z := by rcases hall w with rfl | rfl | rfl <;> simp_all
    subst hwz
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      first | exact Iff.rfl | exact hiff | exact hiff.symm
  have h1 := hpair a b c hab hmem
  have h2 := hpair b c a hbc fun w ↦ by rcases hmem w with rfl | rfl | rfl <;> tauto
  have h3 := hpair a c b hac fun w ↦ by rcases hmem w with rfl | rfl | rfl <;> tauto
  rw [G.adj_comm c a, G.adj_comm c b] at h1
  rw [G.adj_comm b a] at h3
  tauto

/-- A twin-free graph has at most one isolated vertex ($N_G(v) = \emptyset$). -/
theorem IsTwinFreeGraph.subsingleton_neighborSet_eq_empty (hG : G.IsTwinFreeGraph) :
    {v : V | G.neighborSet v = ∅}.Subsingleton :=
  fun _ hu _ hv ↦
    (isTwinFreeGraph_iff_neighborSet_and_closedNeighborSet.mp hG).1 (hu.trans hv.symm)

/-- A twin-free graph has at most one universal vertex ($N_G[v] = V$). -/
theorem IsTwinFreeGraph.subsingleton_closedNeighborSet_eq_univ (hG : G.IsTwinFreeGraph) :
    {v : V | G.closedNeighborSet v = Set.univ}.Subsingleton :=
  fun _ hu _ hv ↦
    (isTwinFreeGraph_iff_neighborSet_and_closedNeighborSet.mp hG).2 (hu.trans hv.symm)

/-- In a twin-free graph of order $|V| \ge 2$, at most one vertex has extremal degree `0` or
`|V| - 1`. -/
theorem IsTwinFreeGraph.card_filter_degree_zero_or_pred_le_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTwinFreeGraph) (hn : 2 ≤ Fintype.card V) :
    #(Finset.univ.filter fun v : V ↦ G.degree v = 0 ∨ G.degree v = Fintype.card V - 1) ≤ 1 := by
  have hdeg0 : ∀ v : V, G.degree v = 0 ↔ G.neighborSet v = ∅ := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero, ← Finset.coe_eq_empty,
      coe_neighborFinset]
  have hdeg_pred :
      ∀ v : V, G.degree v = Fintype.card V - 1 ↔ G.closedNeighborSet v = Set.univ := by
    intro v; classical
    have hcard : #(insert v (G.neighborFinset v)) = G.degree v + 1 := by
      rw [Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree]
    have heq : G.degree v = Fintype.card V - 1 ↔
        #(insert v (G.neighborFinset v)) = Fintype.card V := by omega
    rw [heq, Finset.card_eq_iff_eq_univ, ← Finset.coe_inj]
    simp [closedNeighborSet_def]
  refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg0, hdeg_pred] at hu hv
  rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
  · exact hG.subsingleton_neighborSet_eq_empty hu0 hv0
  · rcases eq_or_ne u v with rfl | huv
    · rfl
    · have hadj : v ∈ G.neighborSet u :=
        (by simpa [mem_closedNeighborSet, huv] using
          Set.eq_univ_iff_forall.mp hv1 u : G.Adj v u).symm
      rw [hu0] at hadj; exact hadj.elim
  · rcases eq_or_ne u v with rfl | huv
    · rfl
    · have hadj : u ∈ G.neighborSet v :=
        (by simpa [mem_closedNeighborSet, huv.symm] using
          Set.eq_univ_iff_forall.mp hu1 v : G.Adj u v).symm
      rw [hv0] at hadj; exact hadj.elim
  · exact hG.subsingleton_closedNeighborSet_eq_univ hu1 hv1

/-- Every vertex of `pathGraph n` for `2 ≤ n` has at least one neighbor. -/
theorem neighborSet_pathGraph_nonempty {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    ((pathGraph n).neighborSet v).Nonempty := by
  by_cases hv : v.val = 0
  · exact ⟨⟨1, by omega⟩, pathGraph_adj.mpr (Or.inl (by simp [hv]))⟩
  · exact ⟨⟨v.val - 1, by omega⟩, pathGraph_adj.mpr (Or.inr (by dsimp; omega))⟩

private lemma pathGraph_twin_aux {n : ℕ} (hn : 4 ≤ n) {u v : Fin n} (huv : u.val < v.val)
    (hdiff : (pathGraph n).neighborSet u \ {v} = (pathGraph n).neighborSet v \ {u}) : False := by
  by_cases hu : 0 < u.val
  · let w : Fin n := ⟨u.val - 1, by omega⟩
    have hw_u : w ∈ (pathGraph n).neighborSet u \ {v} :=
      ⟨pathGraph_adj.mpr (Or.inr (by dsimp [w]; omega)),
        fun h ↦ by have := congrArg Fin.val h; dsimp [w] at this; omega⟩
    rcases pathGraph_adj.mp (hdiff ▸ hw_u).1 with h1 | h2
    · dsimp [w] at h1; omega
    · dsimp [w] at h2; omega
  · by_cases hv : v.val + 1 < n
    · let w : Fin n := ⟨v.val + 1, hv⟩
      have hw_v : w ∈ (pathGraph n).neighborSet v \ {u} :=
        ⟨pathGraph_adj.mpr (Or.inl rfl),
          fun h ↦ by have := congrArg Fin.val h; dsimp [w] at this; omega⟩
      rcases pathGraph_adj.mp (hdiff.symm ▸ hw_v).1 with h1 | h2
      · dsimp [w] at h1; omega
      · dsimp [w] at h2; omega
    · let w : Fin n := ⟨1, by omega⟩
      have hw_u : w ∈ (pathGraph n).neighborSet u \ {v} :=
        ⟨pathGraph_adj.mpr (Or.inl (by dsimp [w]; omega)),
          fun h ↦ by have := congrArg Fin.val h; dsimp [w] at this; omega⟩
      rcases pathGraph_adj.mp (hdiff ▸ hw_u).1 with h1 | h2
      · dsimp [w] at h1; omega
      · dsimp [w] at h2; omega

/-- The path graph `pathGraph n` on `n ≥ 4` vertices is twin-free. -/
theorem isTwinFreeGraph_pathGraph {n : ℕ} (hn : 4 ≤ n) : (pathGraph n).IsTwinFreeGraph := by
  intro u v hdiff
  rcases lt_trichotomy u.val v.val with hlt | heq | hgt
  · exact (pathGraph_twin_aux hn hlt hdiff).elim
  · exact Fin.ext heq
  · exact (pathGraph_twin_aux hn hgt hdiff.symm).elim

/-- Adding at most one isolated vertex to an isolate-free twin-free graph `H` preserves the
twin-free property. -/
theorem isTwinFreeGraph_sum_bot_of_subsingleton {U W : Type*} [Subsingleton U] {H : SimpleGraph W}
    (hH : H.IsTwinFreeGraph) (hiso : ∀ w : W, (H.neighborSet w).Nonempty) :
    ((⊥ : SimpleGraph U) ⊕g H).IsTwinFreeGraph := by
  rintro (u₁ | w₁) (u₂ | w₂) hdiff
  · exact congrArg Sum.inl (Subsingleton.elim u₁ u₂)
  · obtain ⟨z, hz⟩ := hiso w₂
    have hmem := (Set.ext_iff.mp hdiff (Sum.inr z)).mpr ⟨by simpa using hz, by simp⟩
    simp at hmem
  · obtain ⟨z, hz⟩ := hiso w₁
    have hmem := (Set.ext_iff.mp hdiff (Sum.inr z)).mp ⟨by simpa using hz, by simp⟩
    simp at hmem
  · refine congrArg Sum.inr (hH (Set.ext fun z ↦ ?_))
    simpa using Set.ext_iff.mp hdiff (.inr z)

/-- Joining at most one universal apex vertex to a twin-free graph `H` without universal vertices
preserves the twin-free property. -/
theorem isTwinFreeGraph_join_top_of_subsingleton {U W : Type*} [Subsingleton U] {H : SimpleGraph W}
    (hH : H.IsTwinFreeGraph) (huniv : ∀ w : W, H.closedNeighborSet w ≠ Set.univ) :
    ((⊤ : SimpleGraph U).join H).IsTwinFreeGraph := by
  rw [← isTwinFreeGraph_compl_iff, compl_join_eq_sum_compl, compl_top]
  refine isTwinFreeGraph_sum_bot_of_subsingleton (isTwinFreeGraph_compl_iff.mpr hH) fun w ↦ ?_
  have hex : ∃ z, z ∉ H.closedNeighborSet w := by
    by_contra hall; push Not at hall; exact huniv w (Set.eq_univ_of_forall hall)
  obtain ⟨z, hz⟩ := hex
  rw [mem_closedNeighborSet, not_or] at hz
  exact ⟨z, by simp [compl_adj, Ne.symm hz.1, hz.2]⟩

private lemma not_neighborSet_eq_empty_of_isTwinFreeGraph_card_four [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTwinFreeGraph) (hcard : Fintype.card V = 4) (v : V) :
    G.neighborSet v ≠ ∅ := by
  classical
  intro hv
  have hWcard : Fintype.card {w : V // w ≠ v} = 3 := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hcard]
  have htf : (G.comap (Subtype.val : {w : V // w ≠ v} → V)).IsTwinFreeGraph := by
    intro w₁ w₂ hdiff
    refine Subtype.ext (hG (Set.ext fun x ↦ ?_))
    by_cases hx : x = v
    · subst hx
      have hn₁ : x ∉ G.neighborSet w₁.val := fun hadj ↦
        Set.eq_empty_iff_forall_notMem.mp hv w₁.val hadj.symm
      have hn₂ : x ∉ G.neighborSet w₂.val := fun hadj ↦
        Set.eq_empty_iff_forall_notMem.mp hv w₂.val hadj.symm
      simp [hn₁, hn₂]
    · simpa [Subtype.ext_iff] using Set.ext_iff.mp hdiff ⟨x, hx⟩
  exact not_isTwinFreeGraph_of_card_eq_three hWcard htf

/-- In a `4`-vertex twin-free graph, no vertex is isolated (`degree = 0`) or universal
(`degree = 3`). -/
theorem IsTwinFreeGraph.degree_ne_zero_and_ne_three_of_card_eq_four [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTwinFreeGraph)
    (hcard : Fintype.card V = 4) (v : V) :
    G.degree v ≠ 0 ∧ G.degree v ≠ 3 := by
  refine ⟨fun h0 ↦ ?_, fun h3 ↦ ?_⟩
  · refine not_neighborSet_eq_empty_of_isTwinFreeGraph_card_four hG hcard v ?_
    rwa [← G.coe_neighborFinset v, Finset.coe_eq_empty, ← Finset.card_eq_zero,
      G.card_neighborFinset_eq_degree]
  · refine not_neighborSet_eq_empty_of_isTwinFreeGraph_card_four
      (isTwinFreeGraph_compl_iff.mpr hG) hcard v ?_
    classical
    have huniv : insert v (G.neighborFinset v) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree, h3, hcard]
    ext w
    simp only [mem_neighborSet, compl_adj, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro hvw
    have hw : w ∈ insert v (G.neighborFinset v) := huniv.symm ▸ Finset.mem_univ w
    simpa [hvw.symm] using hw

/-- Every `4`-vertex twin-free graph has zero vertices of extremal degree `0` or `|V| - 1`. -/
theorem IsTwinFreeGraph.card_filter_degree_zero_or_pred_eq_zero_of_card_eq_four [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTwinFreeGraph)
    (hcard : Fintype.card V = 4) :
    #(Finset.univ.filter fun v : V ↦ G.degree v = 0 ∨ G.degree v = Fintype.card V - 1) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _
  have ⟨h0, h3⟩ := hG.degree_ne_zero_and_ne_three_of_card_eq_four hcard v
  omega

end Twins

end SimpleGraph
