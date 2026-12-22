module

public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Probability.Independence.DependencyGraph

/-!
# `k`-Strong Matchings and Line-Graph Distance-Power Duality

Foundational definitions, basic structural properties, and line-graph distance-power duality for
$k$-strong matchings in simple graphs:

1. **$k$-strong matchings and the $k$-strong matching number (`def:sm_defs_strong_matching`)**:
   `SimpleGraph.IsStrongMatching` (edges in $G$ whose pairwise endpoints lie at extended distance
   $> k$ in $G$), `SimpleGraph.strongMatchingNum` ($\nu_k(G)$), and attainment by a maximum finite
   $k$-strong matching on finite vertex types.
2. **Basic monotonicity, isomorphism invariance, and extremal evaluations
   (`prop:sm_defs_basic_properties`)**:
   subset and $k$-monotonicity, characterization of $\nu_k(G) = 0$ and $\nu_k(G) > 0$, isomorphism
   invariance, monotonicity under $G_1 \le G_2$ at $k = 0$, exact evaluation $\nu_k(K_n) = 1$ for
   $n \ge 2$ and $k \ge 1$, and explicit non-monotonicity for $k \ge 1$ via $2K_2 \le K_4$ on
   `Fin 4`.
3. **Line-graph distance-power bridge (`thm:sm_defs_line_graph_bridge`)**:
   equivalence of $0$-strong matchings with ordinary matchings and of $1$-strong matchings with
   induced matchings, the $1$-regularity characterization of finite induced matchings on $G[V(M)]$,
   the exact line-graph distance formula
   $\mathrm{edist}_{L(G)}(e_1, e_2) = \mathrm{edistSets}_G(e_1, e_2) + 1$ for $e_1 \ne e_2$, the
   equivalence of $k$-strong matchings with independent sets in $L(G)^{(k+1)}$, and the duality
   $\nu_k(G) = \alpha\bigl(L(G)^{(k+1)}\bigr)$.

## Main declarations

- **Strong matchings and $\nu_k(G)$**:
  `SimpleGraph.IsStrongMatching`, `SimpleGraph.isStrongMatching_def`,
  `SimpleGraph.isStrongMatching_iff`, `SimpleGraph.isStrongMatching_empty`,
  `SimpleGraph.isStrongMatching_singleton_iff`, `SimpleGraph.IsStrongMatching.subset_edgeSet`,
  `SimpleGraph.IsStrongMatching.lt_edist`, `SimpleGraph.IsStrongMatching.disjoint_edges`,
  `SimpleGraph.strongMatchingNum`, `SimpleGraph.strongMatchingNum_def`,
  `SimpleGraph.IsStrongMatching.card_le_strongMatchingNum`,
  `SimpleGraph.IsStrongMatching.ncard_le_strongMatchingNum`,
  `SimpleGraph.exists_finset_isStrongMatching_card_eq_strongMatchingNum`.
- **Basic properties and non-monotonicity**:
  `SimpleGraph.IsStrongMatching.mono_subset`, `SimpleGraph.IsStrongMatching.mono_k`,
  `SimpleGraph.strongMatchingNum_bot`, `SimpleGraph.strongMatchingNum_eq_zero_iff`,
  `SimpleGraph.strongMatchingNum_pos_iff`, `SimpleGraph.strongMatchingNum_anti_k`,
  `SimpleGraph.IsStrongMatching.of_iso`, `SimpleGraph.Iso.isStrongMatching_iff`,
  `SimpleGraph.Iso.strongMatchingNum_eq`, `SimpleGraph.IsStrongMatching.mono_zero_of_le`,
  `SimpleGraph.strongMatchingNum_zero_mono`, `SimpleGraph.strongMatchingNum_top_eq_one`,
  `SimpleGraph.twoK2_strongMatchingNum_fin_four`,
  `SimpleGraph.exists_le_and_strongMatchingNum_lt_of_one_le`.
- **Line-graph distance-power bridge**:
  `SimpleGraph.isStrongMatching_zero_iff`,
  `SimpleGraph.isStrongMatching_one_iff_isInducedMatching`,
  `SimpleGraph.isInducedMatching_iff_forall_induce_degree_eq_one`,
  `SimpleGraph.lineGraph_edist_le_one_iff`, `SimpleGraph.lineGraph_edist_eq_add_one`,
  `SimpleGraph.lineGraph_edist_le_iff`, `SimpleGraph.lineGraph_graphPower_adj_iff`,
  `SimpleGraph.isIndepSet_lineGraph_graphPower_iff`,
  `SimpleGraph.strongMatchingNum_eq_indepNum_lineGraph_graphPower`.

## References

* Ghurumuruhan Ganesan, *Strong and Weighted Matchings in Inhomogenous Random Graphs*,
  arXiv:2108.07650 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. `k`-Strong Matchings and the `k`-Strong Matching Number -/

section StrongMatchingDefs

variable {V W : Type*}

/-- A subset `M : Set (Sym2 V)` is a **`k`-strong matching** in `G` if every `e ∈ M` belongs to
`G.edgeSet` and any two distinct edges `e₁ ≠ e₂` in `M` satisfy `k < G.edist u v` for all
endpoints `u ∈ e₁` and `v ∈ e₂`. -/
@[expose]
def IsStrongMatching (G : SimpleGraph V) (k : ℕ) (M : Set (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ →
      ∀ ⦃u⦄, u ∈ e₁ → ∀ ⦃v⦄, v ∈ e₂ → (k : ℕ∞) < G.edist u v

/-- Definitional expansion of `SimpleGraph.IsStrongMatching`. -/
theorem isStrongMatching_def (G : SimpleGraph V) (k : ℕ) (M : Set (Sym2 V)) :
    G.IsStrongMatching k M =
      ((∀ e ∈ M, e ∈ G.edgeSet) ∧
        ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ →
          ∀ ⦃u⦄, u ∈ e₁ → ∀ ⦃v⦄, v ∈ e₂ → (k : ℕ∞) < G.edist u v) :=
  rfl

-- `@[simp]` omitted so `isStrongMatching_empty` and `isStrongMatching_singleton_iff` stay in
-- `simpNF`.
/-- Logical characterization of `SimpleGraph.IsStrongMatching`. -/
@[grind =]
theorem isStrongMatching_iff {G : SimpleGraph V} {k : ℕ} {M : Set (Sym2 V)} :
    G.IsStrongMatching k M ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧
        ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ →
          ∀ ⦃u⦄, u ∈ e₁ → ∀ ⦃v⦄, v ∈ e₂ → (k : ℕ∞) < G.edist u v :=
  Iff.rfl

/-- The empty edge set is always a `k`-strong matching. -/
@[simp]
theorem isStrongMatching_empty {G : SimpleGraph V} {k : ℕ} :
    G.IsStrongMatching k ∅ :=
  ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩

/-- A singleton edge set `{e}` is a `k`-strong matching in `G` if and only if `e ∈ G.edgeSet`. -/
@[simp]
theorem isStrongMatching_singleton_iff {G : SimpleGraph V} {k : ℕ} {e : Sym2 V} :
    G.IsStrongMatching k {e} ↔ e ∈ G.edgeSet := by
  rw [isStrongMatching_iff]
  refine ⟨fun h ↦ h.1 e (Set.mem_singleton e), fun he ↦ ?_⟩
  refine ⟨fun e' he' ↦ (Set.mem_singleton_iff.mp he') ▸ he, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  exact absurd ((Set.mem_singleton_iff.mp he₁).trans (Set.mem_singleton_iff.mp he₂).symm) hne

/-- Every `k`-strong matching in `G` is contained in `G.edgeSet`. -/
theorem IsStrongMatching.subset_edgeSet {G : SimpleGraph V} {k : ℕ} {M : Set (Sym2 V)}
    (h : G.IsStrongMatching k M) : M ⊆ G.edgeSet :=
  h.1

/-- Distinct edges in a `k`-strong matching have all endpoint pairs at extended distance `> k`. -/
theorem IsStrongMatching.lt_edist {G : SimpleGraph V} {k : ℕ} {M : Set (Sym2 V)}
    (h : G.IsStrongMatching k M) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M) (hne : e₁ ≠ e₂)
    {u v : V} (hu : u ∈ e₁) (hv : v ∈ e₂) : (k : ℕ∞) < G.edist u v :=
  h.2 he₁ he₂ hne hu hv

/-- Distinct edges in a `k`-strong matching are vertex-disjoint. -/
theorem IsStrongMatching.disjoint_edges {G : SimpleGraph V} {k : ℕ} {M : Set (Sym2 V)}
    (h : G.IsStrongMatching k M) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M)
    (hne : e₁ ≠ e₂) : Disjoint (e₁ : Set V) e₂ := by
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  have hlt := h.lt_edist he₁ he₂ hne hu₁ hu₂
  simp at hlt

/-- The **`k`-strong matching number** `ν_k(G)` of a simple graph `G`, defined as the supremum of
cardinalities of finite `k`-strong matchings in `G`. -/
@[expose]
noncomputable def strongMatchingNum (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ M : Finset (Sym2 V), G.IsStrongMatching k (M : Set (Sym2 V)) ∧ M.card = n}

/-- Definitional expansion of `SimpleGraph.strongMatchingNum`. -/
theorem strongMatchingNum_def (G : SimpleGraph V) (k : ℕ) :
    G.strongMatchingNum k =
      sSup {n : ℕ | ∃ M : Finset (Sym2 V), G.IsStrongMatching k (M : Set (Sym2 V)) ∧ M.card = n} :=
  rfl

private lemma finite_strongMatchingNum_bddAbove [Finite V] (G : SimpleGraph V) (k : ℕ) :
    BddAbove
      {n : ℕ | ∃ M : Finset (Sym2 V), G.IsStrongMatching k (M : Set (Sym2 V)) ∧ M.card = n} := by
  classical
  have hfin : Fintype (Sym2 V) := Fintype.ofFinite (Sym2 V)
  refine ⟨Fintype.card (Sym2 V), ?_⟩
  rintro n ⟨M, _, rfl⟩
  exact Finset.card_le_univ M

/-- Every finite `k`-strong matching in a finite graph has cardinality at most
`G.strongMatchingNum k`. -/
theorem IsStrongMatching.card_le_strongMatchingNum [Finite V] {G : SimpleGraph V} {k : ℕ}
    {M : Finset (Sym2 V)} (hM : G.IsStrongMatching k (M : Set (Sym2 V))) :
    M.card ≤ G.strongMatchingNum k :=
  le_csSup (finite_strongMatchingNum_bddAbove G k) ⟨M, hM, rfl⟩

/-- Every `k`-strong matching in a finite graph has set cardinality at most
`G.strongMatchingNum k`. -/
theorem IsStrongMatching.ncard_le_strongMatchingNum [Finite V] {G : SimpleGraph V} {k : ℕ}
    {M : Set (Sym2 V)} (hM : G.IsStrongMatching k M) :
    M.ncard ≤ G.strongMatchingNum k := by
  obtain ⟨M₀, rfl⟩ := M.toFinite.exists_finset_coe
  rw [Set.ncard_coe_finset]
  exact hM.card_le_strongMatchingNum

/-- In a finite graph, there exists a finite `k`-strong matching attaining
`G.strongMatchingNum k`. -/
theorem exists_finset_isStrongMatching_card_eq_strongMatchingNum [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    ∃ M : Finset (Sym2 V),
      G.IsStrongMatching k (M : Set (Sym2 V)) ∧ M.card = G.strongMatchingNum k := by
  have hne :
      {n : ℕ | ∃ M : Finset (Sym2 V),
          G.IsStrongMatching k (M : Set (Sym2 V)) ∧ M.card = n}.Nonempty :=
    ⟨0, ∅, by simp, rfl⟩
  exact Nat.sSup_mem hne (finite_strongMatchingNum_bddAbove G k)

end StrongMatchingDefs

/-! ### 2. Basic Properties, Isomorphism Invariance, and Non-Monotonicity -/

section BasicProperties

variable {V W : Type*}

/-- Every subset of a `k`-strong matching is a `k`-strong matching. -/
theorem IsStrongMatching.mono_subset {G : SimpleGraph V} {k : ℕ} {M₁ M₂ : Set (Sym2 V)}
    (h : G.IsStrongMatching k M₂) (hsub : M₁ ⊆ M₂) : G.IsStrongMatching k M₁ :=
  ⟨fun e he ↦ h.1 e (hsub he), fun _ he₁ _ he₂ hne _ hu _ hv ↦ h.2 (hsub he₁) (hsub he₂) hne hu hv⟩

/-- If `k₁ ≤ k₂`, every `k₂`-strong matching in `G` is also a `k₁`-strong matching in `G`. -/
theorem IsStrongMatching.mono_k {G : SimpleGraph V} {k₁ k₂ : ℕ} {M : Set (Sym2 V)}
    (h : G.IsStrongMatching k₂ M) (hk : k₁ ≤ k₂) : G.IsStrongMatching k₁ M :=
  ⟨h.1, fun _ he₁ _ he₂ hne _ hu _ hv ↦
    lt_of_le_of_lt (Nat.cast_le.mpr hk) (h.2 he₁ he₂ hne hu hv)⟩

/-- Every `k`-strong matching number of the edgeless graph `⊥` is `0`. -/
@[simp]
theorem strongMatchingNum_bot (k : ℕ) : (⊥ : SimpleGraph V).strongMatchingNum k = 0 := by
  rw [strongMatchingNum_def]
  have hsub :
      {n : ℕ | ∃ M : Finset (Sym2 V),
          (⊥ : SimpleGraph V).IsStrongMatching k (M : Set (Sym2 V)) ∧ M.card = n} = {0} := by
    ext n
    refine ⟨?_, ?_⟩
    · rintro ⟨M, hM, rfl⟩
      have hM0 : M = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by
        have hmem := hM.subset_edgeSet he
        simp at hmem
      simp [hM0]
    · rintro rfl
      exact ⟨∅, by simp, rfl⟩
  rw [hsub, csSup_singleton]

/-- On a finite vertex type, `G.strongMatchingNum k = 0` if and only if `G` has no edges. -/
theorem strongMatchingNum_eq_zero_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.strongMatchingNum k = 0 ↔ G.edgeSet = ∅ := by
  constructor
  · intro h
    rw [Set.eq_empty_iff_forall_notMem]
    intro e he
    have hsm : G.IsStrongMatching k (({e} : Finset (Sym2 V)) : Set (Sym2 V)) := by
      simpa using isStrongMatching_singleton_iff (k := k).mpr he
    have hle : ({e} : Finset (Sym2 V)).card ≤ G.strongMatchingNum k :=
      hsm.card_le_strongMatchingNum
    rw [Finset.card_singleton, h] at hle
    exact Nat.not_succ_le_zero 0 hle
  · intro h
    obtain ⟨M, hM, hcard⟩ := G.exists_finset_isStrongMatching_card_eq_strongMatchingNum k
    have hM0 : M = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by
      have hmem : e ∈ G.edgeSet := hM.subset_edgeSet he
      rw [h] at hmem
      exact hmem
    rw [← hcard, hM0, Finset.card_empty]

/-- On a finite vertex type, `0 < G.strongMatchingNum k` if and only if `G.edgeSet` is nonempty. -/
theorem strongMatchingNum_pos_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    0 < G.strongMatchingNum k ↔ G.edgeSet.Nonempty := by
  rw [Nat.pos_iff_ne_zero, ne_eq, strongMatchingNum_eq_zero_iff, ← ne_eq, Set.ne_empty_iff_nonempty]

/-- Antitonicity in `k`: on a finite vertex type, `k₁ ≤ k₂` implies
`G.strongMatchingNum k₂ ≤ G.strongMatchingNum k₁`. -/
theorem strongMatchingNum_anti_k [Finite V] (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    G.strongMatchingNum k₂ ≤ G.strongMatchingNum k₁ := by
  obtain ⟨M, hM, hcard⟩ := G.exists_finset_isStrongMatching_card_eq_strongMatchingNum k₂
  exact hcard ▸ (hM.mono_k hk).card_le_strongMatchingNum

/-- Graph isomorphisms send `k`-strong matchings to `k`-strong matchings. -/
theorem IsStrongMatching.of_iso {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    {M : Set (Sym2 V)} (h : G.IsStrongMatching k M) (e : G ≃g H) :
    H.IsStrongMatching k (Sym2.map e '' M) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact e.toHom.map_mem_edgeSet (h.subset_edgeSet hx)
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne x hx y hy
    have hne' : e₁ ≠ e₂ := fun heq ↦ hne (congrArg (Sym2.map e) heq)
    rw [Sym2.mem_map] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    rw [e.edist_eq u v]
    exact h.lt_edist he₁ he₂ hne' hu hv

/-- Graph isomorphisms preserve the `k`-strong matching property. -/
theorem Iso.isStrongMatching_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} {M : Set (Sym2 V)} :
    G.IsStrongMatching k M ↔ H.IsStrongMatching k (Sym2.map e '' M) := by
  refine ⟨fun h ↦ h.of_iso e, fun h ↦ ?_⟩
  have hback := h.of_iso e.symm
  have hEq : Sym2.map e.symm '' (Sym2.map e '' M) = M := by
    ext x
    simp only [Set.mem_image]
    refine ⟨?_, fun hx ↦ ⟨Sym2.map e x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [Sym2.map_map]
    have hid : (⇑e.symm ∘ ⇑e) = id := funext fun v ↦ e.symm_apply_apply v
    simpa [hid] using hy
  rwa [hEq] at hback

/-- Isomorphic graphs have identical `k`-strong matching numbers. -/
theorem Iso.strongMatchingNum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.strongMatchingNum k = H.strongMatchingNum k := by
  rw [strongMatchingNum_def, strongMatchingNum_def]
  congr 1
  ext n
  constructor
  · rintro ⟨M, hM, rfl⟩
    refine ⟨M.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩, ?_, by simp⟩
    rw [Finset.coe_map]
    exact hM.of_iso e
  · rintro ⟨N, hN, rfl⟩
    refine ⟨N.map ⟨Sym2.map e.symm, Sym2.map.injective e.symm.injective⟩, ?_, by simp⟩
    rw [Finset.coe_map]
    exact hN.of_iso e.symm

/-- At `k = 0`, every `0`-strong matching in `G₁` remains a `0`-strong matching in any supergraph
`G₂ ≥ G₁`. -/
theorem IsStrongMatching.mono_zero_of_le {G₁ G₂ : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G₁.IsStrongMatching 0 M) (hle : G₁ ≤ G₂) : G₂.IsStrongMatching 0 M := by
  refine ⟨fun e he ↦ edgeSet_mono hle (hM.subset_edgeSet he), ?_⟩
  intro e₁ he₁ e₂ he₂ hne u hu v hv
  have hne_uv : u ≠ v := fun heq ↦
    Set.disjoint_left.mp (hM.disjoint_edges he₁ he₂ hne) hu (heq ▸ hv)
  simpa using edist_pos_of_ne (G := G₂) hne_uv

/-- On a finite vertex type, `G ↦ G.strongMatchingNum 0` is monotone in `G`. -/
theorem strongMatchingNum_zero_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    G₁.strongMatchingNum 0 ≤ G₂.strongMatchingNum 0 := by
  obtain ⟨M, hM, hcard⟩ := G₁.exists_finset_isStrongMatching_card_eq_strongMatchingNum 0
  exact hcard ▸ (hM.mono_zero_of_le hle).card_le_strongMatchingNum

/-- For any finite complete graph `K_n` with `n ≥ 2` and any `k ≥ 1`,
`(⊤ : SimpleGraph V).strongMatchingNum k = 1`. -/
theorem strongMatchingNum_top_eq_one [Finite V] (hcard : 2 ≤ Nat.card V) {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph V).strongMatchingNum k = 1 := by
  have hft : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hcard
  have hup : (⊤ : SimpleGraph V).strongMatchingNum k ≤ 1 := by
    obtain ⟨M, hM, hMcard⟩ :=
      (⊤ : SimpleGraph V).exists_finset_isStrongMatching_card_eq_strongMatchingNum k
    rw [← hMcard, Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    by_contra hne
    have hne_uv : e₁.out.1 ≠ e₂.out.1 := fun heq ↦
      Set.disjoint_left.mp (hM.disjoint_edges he₁ he₂ hne)
        (Sym2.out_fst_mem e₁) (heq ▸ Sym2.out_fst_mem e₂)
    have hlt := hM.lt_edist he₁ he₂ hne (Sym2.out_fst_mem e₁) (Sym2.out_fst_mem e₂)
    rw [edist_top_of_ne hne_uv] at hlt
    have hk1 : (1 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hk
    exact not_lt_of_ge hk1 hlt
  have hlo : 1 ≤ (⊤ : SimpleGraph V).strongMatchingNum k := by
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    have hadj : s(a, b) ∈ (⊤ : SimpleGraph V).edgeSet := (top_adj a b).mpr hab
    have hsm : (⊤ : SimpleGraph V).IsStrongMatching k (({s(a, b)} : Finset (Sym2 V)) : Set _) :=
      by simpa using isStrongMatching_singleton_iff (k := k).mpr hadj
    simpa using hsm.card_le_strongMatchingNum
  exact le_antisymm hup hlo

/-- On `Fin 4`, the disjoint-edge graph `2K₂ = fromEdgeSet {s(0, 1), s(2, 3)}` has
`strongMatchingNum k = 2` for every `k : ℕ`. -/
theorem twoK2_strongMatchingNum_fin_four (k : ℕ) :
    (fromEdgeSet ({s((0 : Fin 4), 1), s((2 : Fin 4), 3)} : Set (Sym2 (Fin 4)))).strongMatchingNum
      k = 2 := by
  let G' : SimpleGraph (Fin 4) := fromEdgeSet {s((0 : Fin 4), 1), s((2 : Fin 4), 3)}
  let M₀ : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
  have h01 : G'.Adj 0 1 := by simp [G']
  have h23 : G'.Adj 2 3 := by simp [G']
  have hne0123 : s((0 : Fin 4), 1) ≠ s((2 : Fin 4), 3) := by decide
  have hwalk_stay : ∀ {u v : Fin 4}, G'.Walk u v →
      (u = 0 ∨ u = 1) → (v = 0 ∨ v = 1) := by
    intro u v p hu
    induction p with
    | nil => exact hu
    | @cons x y z hxy q ih =>
      have hy : y = 0 ∨ y = 1 := by
        have hmem : s(x, y) ∈ ({s((0 : Fin 4), 1), s((2 : Fin 4), 3)} : Set (Sym2 (Fin 4))) :=
          (fromEdgeSet_adj ..).mp hxy |>.1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hmem
        rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inr rfl
        · exact Or.inl rfl
        · simp at hu
        · simp at hu
      exact ih hy
  have hnot_reach : ∀ u ∈ s((0 : Fin 4), 1), ∀ v ∈ s((2 : Fin 4), 3), ¬ G'.Reachable u v := by
    intro u hu v hv ⟨p⟩
    have hu' : u = 0 ∨ u = 1 := by simpa [Sym2.mem_iff] using hu
    have hv' : v = 0 ∨ v = 1 := hwalk_stay p hu'
    have hv23 : v = 2 ∨ v = 3 := by simpa [Sym2.mem_iff] using hv
    rcases hv' with rfl | rfl <;> rcases hv23 with h | h <;> simp at h
  have hM₀ : G'.IsStrongMatching k (M₀ : Set (Sym2 (Fin 4))) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact h01
      · rw [Finset.mem_singleton.mp he]
        exact h23
    · intro e₁ he₁ e₂ he₂ hne u hu v hv
      simp only [M₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact absurd rfl hne
      · rw [edist_eq_top_of_not_reachable (hnot_reach u hu v hv)]
        exact ENat.natCast_lt_top k
      · rw [edist_comm, edist_eq_top_of_not_reachable (hnot_reach v hv u hu)]
        exact ENat.natCast_lt_top k
      · exact absurd rfl hne
  have hcardM₀ : M₀.card = 2 := Finset.card_pair hne0123
  have hlo : 2 ≤ G'.strongMatchingNum k := hcardM₀ ▸ hM₀.card_le_strongMatchingNum
  have hup : G'.strongMatchingNum k ≤ 2 := by
    obtain ⟨M, hM, hMcard⟩ := G'.exists_finset_isStrongMatching_card_eq_strongMatchingNum k
    have hsub : M ⊆ M₀ := by
      intro e he
      have heG : e ∈ G'.edgeSet := hM.subset_edgeSet he
      rw [show G' = fromEdgeSet {s((0 : Fin 4), 1), s((2 : Fin 4), 3)} from rfl,
        edgeSet_fromEdgeSet] at heG
      simpa [M₀] using heG.1
    calc G'.strongMatchingNum k = M.card := hMcard.symm
      _ ≤ M₀.card := Finset.card_le_card hsub
      _ = 2 := hcardM₀
  exact le_antisymm hup hlo

/-- For every `k ≥ 1`, `strongMatchingNum · k` fails to be monotone under subgraph inclusion,
witnessed by `2K₂ ≤ K₄` on `Fin 4`. -/
theorem exists_le_and_strongMatchingNum_lt_of_one_le :
    ∀ {k : ℕ}, 1 ≤ k →
      ∃ (G' G : SimpleGraph (Fin 4)), G' ≤ G ∧ G.strongMatchingNum k < G'.strongMatchingNum k := by
  intro k hk
  refine ⟨fromEdgeSet {s((0 : Fin 4), 1), s((2 : Fin 4), 3)}, ⊤, le_top, ?_⟩
  rw [twoK2_strongMatchingNum_fin_four, strongMatchingNum_top_eq_one (by simp) hk]
  omega

end BasicProperties

/-! ### 3. Line-Graph Distance-Power Bridge -/

section LineGraphBridge

variable {V : Type*}

/-- `0`-strong matchings coincide with ordinary pairwise vertex-disjoint matchings. -/
theorem isStrongMatching_zero_iff {G : SimpleGraph V} {M : Set (Sym2 V)} :
    G.IsStrongMatching 0 M ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧
        ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → Disjoint (e₁ : Set V) e₂ := by
  rw [isStrongMatching_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h e₁ he₁ e₂ he₂ hne
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    have hlt := h he₁ he₂ hne hu₁ hu₂
    simp at hlt
  · intro h e₁ he₁ e₂ he₂ hne u hu v hv
    have hne_uv : u ≠ v := fun heq ↦
      Set.disjoint_left.mp (h he₁ he₂ hne) hu (heq ▸ hv)
    simpa using edist_pos_of_ne (G := G) hne_uv

/-- `1`-strong matchings coincide with induced matchings `SimpleGraph.IsInducedMatching`. -/
@[simp, grind =]
theorem isStrongMatching_one_iff_isInducedMatching {G : SimpleGraph V} {M : Set (Sym2 V)} :
    G.IsStrongMatching 1 M ↔ G.IsInducedMatching M := by
  rw [isStrongMatching_iff, isInducedMatching_iff]
  refine and_congr_right fun _ ↦ ?_
  refine forall₅_congr fun _ _ _ _ _ ↦ forall₄_congr fun u _ v _ ↦ ?_
  rw [Nat.cast_one, ← not_le, edist_le_one_iff_adj_or_eq, not_or, and_comm, ne_eq]

/-- On a finite graph, an edge subset `M ⊆ E(G)` is an induced matching if and only if the
induced subgraph `G[V(M)]` on the covered vertices is `1`-regular. -/
theorem isInducedMatching_iff_forall_induce_degree_eq_one [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    (hM : ∀ e ∈ M, e ∈ G.edgeSet) :
    G.IsInducedMatching (M : Set (Sym2 V)) ↔
      ∀ w : (M.biUnion Sym2.toFinset : Set V),
        (G.induce (M.biUnion Sym2.toFinset : Set V)).degree w = 1 := by
  let S : Set V := (M.biUnion Sym2.toFinset : Set V)
  have hmemS : ∀ {x : V}, x ∈ S ↔ ∃ e ∈ M, x ∈ e := by
    intro x
    simp [S, Sym2.mem_toFinset]
  constructor
  · intro hind w
    obtain ⟨e, heM, hwe⟩ := hmemS.mp w.property
    have heG : e ∈ G.edgeSet := hM e heM
    obtain ⟨z, hzw_eq⟩ := Sym2.mem_iff_exists.mp hwe
    have hadj_wz : G.Adj w.val z := by
      rw [hzw_eq] at heG
      exact heG
    have hzS : z ∈ S := hmemS.mpr ⟨e, heM, hzw_eq ▸ Sym2.mem_mk_right w.val z⟩
    have huniq : ∀ y : S, (G.induce S).Adj w y ↔ y = ⟨z, hzS⟩ := by
      intro y
      constructor
      · intro hwy
        have hy_adj : G.Adj w.val y.val := hwy
        obtain ⟨e', he'M, hye'⟩ := hmemS.mp y.property
        by_cases heq : e' = e
        · subst heq
          rw [hzw_eq, Sym2.mem_iff] at hye'
          rcases hye' with h | h
          · exact absurd (h ▸ hy_adj) G.irrefl
          · exact Subtype.ext h
        · exact False.elim (hind.not_adj heM he'M (Ne.symm heq) hwe hye' hy_adj)
      · rintro rfl
        exact hadj_wz
    rw [degree, Finset.card_eq_one]
    refine ⟨⟨z, hzS⟩, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun y hy ↦ ?_⟩⟩
    · exact (mem_neighborFinset _ _ _).mpr ((huniq ⟨z, hzS⟩).mpr rfl)
    · exact (huniq y).mp ((mem_neighborFinset _ _ _).mp hy)
  · intro hdeg
    refine ⟨fun e he ↦ hM e he, fun e₁ he₁ e₂ he₂ hne u hu₁ v hv₂ ↦ ?_⟩
    have huS : u ∈ S := hmemS.mpr ⟨e₁, he₁, hu₁⟩
    have hvS : v ∈ S := hmemS.mpr ⟨e₂, he₂, hv₂⟩
    have h1 := degree_eq_one_iff_existsUnique_adj.mp (hdeg ⟨u, huS⟩)
    obtain ⟨a, ha_eq⟩ := Sym2.mem_iff_exists.mp hu₁
    have haG : G.Adj u a := by
      have htmp := hM e₁ he₁
      rwa [ha_eq] at htmp
    have haS : a ∈ S := hmemS.mpr ⟨e₁, he₁, ha_eq ▸ Sym2.mem_mk_right u a⟩
    have h_ind_ua : (G.induce S).Adj ⟨u, huS⟩ ⟨a, haS⟩ := haG
    refine ⟨?_, ?_⟩
    · rintro rfl
      obtain ⟨b, hb_eq⟩ := Sym2.mem_iff_exists.mp hv₂
      have hbG : G.Adj u b := by
        have htmp := hM e₂ he₂
        rwa [hb_eq] at htmp
      have hbS : b ∈ S := hmemS.mpr ⟨e₂, he₂, hb_eq ▸ Sym2.mem_mk_right u b⟩
      have h_ind_ub : (G.induce S).Adj ⟨u, huS⟩ ⟨b, hbS⟩ := hbG
      have hab : a = b := congrArg Subtype.val (h1.unique h_ind_ua h_ind_ub)
      exact hne (ha_eq.trans (hab ▸ hb_eq.symm))
    · intro huv
      have h_ind_uv : (G.induce S).Adj ⟨u, huS⟩ ⟨v, hvS⟩ := huv
      have hav : a = v := congrArg Subtype.val (h1.unique h_ind_ua h_ind_uv)
      obtain ⟨b, hb_eq⟩ := Sym2.mem_iff_exists.mp hv₂
      have hbG : G.Adj v b := by
        have htmp := hM e₂ he₂
        rwa [hb_eq] at htmp
      have hbS : b ∈ S := hmemS.mpr ⟨e₂, he₂, hb_eq ▸ Sym2.mem_mk_right v b⟩
      have h2 := degree_eq_one_iff_existsUnique_adj.mp (hdeg ⟨v, hvS⟩)
      have h_ind_vu : (G.induce S).Adj ⟨v, hvS⟩ ⟨u, huS⟩ := huv.symm
      have h_ind_vb : (G.induce S).Adj ⟨v, hvS⟩ ⟨b, hbS⟩ := hbG
      have hub : u = b := congrArg Subtype.val (h2.unique h_ind_vu h_ind_vb)
      exact hne (ha_eq.trans (hav ▸ hub ▸ Sym2.eq_swap.trans hb_eq.symm))

/-- Two edges `e₁, e₂` of `G` are at extended distance `≤ 1` in `G.lineGraph` if and only if they
share at least one vertex. -/
theorem lineGraph_edist_le_one_iff {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    G.lineGraph.edist e₁ e₂ ≤ 1 ↔ ∃ v, v ∈ e₁.val ∧ v ∈ e₂.val := by
  rw [edist_le_one_iff_adj_or_eq, lineGraph_adj_iff_exists]
  by_cases hne : e₁ = e₂
  · subst hne
    simp only [ne_eq, not_true_eq_false, false_and, or_true, true_iff]
    exact ⟨e₁.val.out.1, Sym2.out_fst_mem _, Sym2.out_fst_mem _⟩
  · simp [hne]

private lemma exists_edist_le_edistSets_sym2 {G : SimpleGraph V} (e₁ e₂ : Sym2 V) :
    ∃ u ∈ e₁, ∃ v ∈ e₂, G.edist u v ≤ G.edistSets e₁ e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have h_eq : G.edistSets s(a, b) s(c, d) =
          min (min (G.edist a c) (G.edist a d)) (min (G.edist b c) (G.edist b d)) := by
        apply le_antisymm
        · rw [edistSets_def]
          refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
          · exact (iInf₂_le a (Sym2.mem_mk_left a b)).trans
              (iInf₂_le c (Sym2.mem_mk_left c d))
          · exact (iInf₂_le a (Sym2.mem_mk_left a b)).trans
              (iInf₂_le d (Sym2.mem_mk_right c d))
          · exact (iInf₂_le b (Sym2.mem_mk_right a b)).trans
              (iInf₂_le c (Sym2.mem_mk_left c d))
          · exact (iInf₂_le b (Sym2.mem_mk_right a b)).trans
              (iInf₂_le d (Sym2.mem_mk_right c d))
        · rw [le_edistSets_iff]
          intro x hx y hy
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hy with rfl | rfl
          · exact (min_le_left _ _).trans (min_le_left _ _)
          · exact (min_le_left _ _).trans (min_le_right _ _)
          · exact (min_le_right _ _).trans (min_le_left _ _)
          · exact (min_le_right _ _).trans (min_le_right _ _)
      rw [h_eq]
      rcases le_total (min (G.edist a c) (G.edist a d)) (min (G.edist b c) (G.edist b d)) with
        h1 | h1
      · rw [min_eq_left h1]
        rcases le_total (G.edist a c) (G.edist a d) with h2 | h2
        · exact ⟨a, Sym2.mem_mk_left a b, c, Sym2.mem_mk_left c d, by rw [min_eq_left h2]⟩
        · exact ⟨a, Sym2.mem_mk_left a b, d, Sym2.mem_mk_right c d, by rw [min_eq_right h2]⟩
      · rw [min_eq_right h1]
        rcases le_total (G.edist b c) (G.edist b d) with h2 | h2
        · exact ⟨b, Sym2.mem_mk_right a b, c, Sym2.mem_mk_left c d, by rw [min_eq_left h2]⟩
        · exact ⟨b, Sym2.mem_mk_right a b, d, Sym2.mem_mk_right c d, by rw [min_eq_right h2]⟩

private lemma lineGraph_edist_le_walk_length_add_one {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    ∀ {e₁ e₂ : G.edgeSet}, u ∈ e₁.val → v ∈ e₂.val →
      G.lineGraph.edist e₁ e₂ ≤ (p.length : ℕ∞) + 1 := by
  induction p with
  | nil =>
    intro e₁ e₂ hu hv
    simpa using lineGraph_edist_le_one_iff.mpr ⟨_, hu, hv⟩
  | @cons x y z hxy q ih =>
    intro e₁ e₂ hx hz
    let e' : G.edgeSet := ⟨s(x, y), hxy⟩
    have h1 : G.lineGraph.edist e₁ e' ≤ 1 :=
      lineGraph_edist_le_one_iff.mpr ⟨x, hx, Sym2.mem_mk_left x y⟩
    have h2 : G.lineGraph.edist e' e₂ ≤ (q.length : ℕ∞) + 1 :=
      ih (Sym2.mem_mk_right x y) hz
    calc G.lineGraph.edist e₁ e₂
        ≤ G.lineGraph.edist e₁ e' + G.lineGraph.edist e' e₂ := G.lineGraph.edist_triangle
      _ ≤ 1 + ((q.length : ℕ∞) + 1) := add_le_add h1 h2
      _ = ((Walk.cons hxy q).length : ℕ∞) + 1 := by
        simp [Walk.length_cons]
        abel

private lemma exists_walk_of_lineGraph_walk {G : SimpleGraph V} :
    ∀ {e₁ e₂ : G.edgeSet} (w : G.lineGraph.Walk e₁ e₂), ¬ w.Nil →
      ∃ u ∈ e₁.val, ∃ v ∈ e₂.val, ∃ p : G.Walk u v, p.length + 1 ≤ w.length
  | _, _, .nil, hnil => absurd .nil hnil
  | e₁, e₂, .cons hadj .nil, _ => by
    obtain ⟨_, x, hx₁, hx₂⟩ := lineGraph_adj_iff_exists.mp hadj
    exact ⟨x, hx₁, x, hx₂, .nil, by simp⟩
  | e₁, e₂, .cons (v := e') hadj (.cons hadj' q'), _ => by
    obtain ⟨u', hu', v, hv, p', hp'⟩ :=
      exists_walk_of_lineGraph_walk (.cons hadj' q') Walk.not_nil_cons
    obtain ⟨_, x, hx₁, hx'⟩ := lineGraph_adj_iff_exists.mp hadj
    by_cases hxu' : x = u'
    · subst hxu'
      refine ⟨x, hx₁, v, hv, p', ?_⟩
      simp only [Walk.length_cons] at hp' ⊢
      omega
    · have hadj_xu' : G.Adj x u' := by
        rcases e' with ⟨e'_val, he'G⟩
        induction e'_val using Sym2.ind with
        | _ a b =>
          change x ∈ s(a, b) at hx'
          change u' ∈ s(a, b) at hu'
          rw [Sym2.mem_iff] at hx' hu'
          rcases hx' with rfl | rfl <;> rcases hu' with rfl | rfl
          · exact absurd rfl hxu'
          · exact he'G
          · exact he'G.symm
          · exact absurd rfl hxu'
      refine ⟨x, hx₁, v, hv, .cons hadj_xu' p', ?_⟩
      simp only [Walk.length_cons] at hp' ⊢
      omega

/-- Exact line-graph extended distance formula: for distinct edges `e₁ ≠ e₂` of `G`,
`G.lineGraph.edist e₁ e₂ = G.edistSets e₁.1 e₂.1 + 1`. -/
theorem lineGraph_edist_eq_add_one {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂) :
    G.lineGraph.edist e₁ e₂ = G.edistSets e₁.val e₂.val + 1 := by
  apply le_antisymm
  · obtain ⟨u, hu, v, hv, huv⟩ := exists_edist_le_edistSets_sym2 (G := G) e₁.val e₂.val
    by_cases htop : G.edist u v = ⊤
    · have htop_inf : G.edistSets e₁.val e₂.val = ⊤ := top_unique (htop ▸ huv)
      rw [htop_inf]
      simp
    · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop
      have hwalk := lineGraph_edist_le_walk_length_add_one p hu hv
      rw [hp] at hwalk
      exact hwalk.trans (add_le_add huv le_rfl)
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨u, hu, v, hv, p, hp⟩ :=
      exists_walk_of_lineGraph_walk w (Walk.not_nil_of_ne hne)
    have hinf : G.edistSets e₁.val e₂.val ≤ G.edist u v :=
      le_edistSets_iff.mp le_rfl u hu v hv
    calc G.edistSets e₁.val e₂.val + 1
        ≤ G.edist u v + 1 := add_le_add hinf le_rfl
      _ ≤ (p.length : ℕ∞) + 1 := add_le_add p.edist_le le_rfl
      _ = ((p.length + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ (w.length : ℕ∞) := Nat.cast_le.mpr hp

/-- Characterization of `G.lineGraph.edist e₁ e₂ ≤ k + 1` for distinct edges `e₁ ≠ e₂` in terms of
endpoint distances in `G`. -/
theorem lineGraph_edist_le_iff {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂) {k : ℕ} :
    G.lineGraph.edist e₁ e₂ ≤ ((k + 1 : ℕ) : ℕ∞) ↔
      ∃ u ∈ e₁.val, ∃ v ∈ e₂.val, G.edist u v ≤ k := by
  rw [lineGraph_edist_eq_add_one hne]
  have hcast : ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by push_cast; rfl
  rw [hcast, ENat.add_le_add_iff_right (by simp)]
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, huv⟩ := exists_edist_le_edistSets_sym2 (G := G) e₁.val e₂.val
    exact ⟨u, hu, v, hv, huv.trans h⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    exact (le_edistSets_iff.mp le_rfl u hu v hv).trans huv

/-- Exact adjacency characterization of the `(k + 1)`-th distance power of `G.lineGraph`. -/
theorem lineGraph_graphPower_adj_iff {G : SimpleGraph V} {k : ℕ} {e₁ e₂ : G.edgeSet} :
    (G.lineGraph.graphPower (k + 1)).Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ u ∈ e₁.val, ∃ v ∈ e₂.val, G.edist u v ≤ k := by
  rw [graphPower_adj]
  exact and_congr_right fun hne ↦ lineGraph_edist_le_iff hne

/-- An edge subset `S : Set G.edgeSet` is independent in `G.lineGraph.graphPower (k + 1)` if and
only if its image `Subtype.val '' S` is a `k`-strong matching in `G`. -/
theorem isIndepSet_lineGraph_graphPower_iff {G : SimpleGraph V} {k : ℕ} {S : Set G.edgeSet} :
    (G.lineGraph.graphPower (k + 1)).IsIndepSet S ↔ G.IsStrongMatching k (Subtype.val '' S) := by
  rw [isIndepSet_iff, isStrongMatching_iff]
  constructor
  · intro hS
    refine ⟨?_, ?_⟩
    · rintro _ ⟨e, _, rfl⟩
      exact e.property
    · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne u hu v hv
      have hne' : e₁ ≠ e₂ := fun heq ↦ hne (congrArg Subtype.val heq)
      have hnadj := hS he₁ he₂ hne'
      dsimp only at hnadj
      rw [lineGraph_graphPower_adj_iff] at hnadj
      by_contra hle
      push Not at hle
      exact hnadj ⟨hne', u, hu, v, hv, hle⟩
  · rintro ⟨_, hdist⟩ e₁ he₁ e₂ he₂ hne hadj
    rw [lineGraph_graphPower_adj_iff] at hadj
    obtain ⟨_, u, hu, v, hv, huv⟩ := hadj
    have hlt := hdist ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩ (Subtype.coe_ne_coe.mpr hne) hu hv
    exact (not_lt_of_ge huv) hlt

/-- **Line-graph distance-power duality**: on any finite graph `G`, the `k`-strong matching number
equals the independence number of the `(k + 1)`-th distance power of the line graph `L(G)`:
`G.strongMatchingNum k = (G.lineGraph.graphPower (k + 1)).indepNum`. -/
theorem strongMatchingNum_eq_indepNum_lineGraph_graphPower
    (G : SimpleGraph V) (k : ℕ) :
    G.strongMatchingNum k = (G.lineGraph.graphPower (k + 1)).indepNum := by
  classical
  rw [strongMatchingNum_def, indepNum]
  congr 1
  ext n
  constructor
  · rintro ⟨M, hM, rfl⟩
    let S : Finset G.edgeSet := M.subtype (· ∈ G.edgeSet)
    have hSmap : S.map (Function.Embedding.subtype _) = M := by
      ext e
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, Finset.mem_subtype, S]
      exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun he ↦ ⟨⟨e, hM.subset_edgeSet he⟩, he, rfl⟩⟩
    have hScoe : Subtype.val '' (S : Set G.edgeSet) = (M : Set (Sym2 V)) := by
      have hcoe : ((S.map (Function.Embedding.subtype _) : Finset (Sym2 V)) : Set (Sym2 V)) =
          (M : Set (Sym2 V)) := congrArg ((↑) : Finset (Sym2 V) → Set (Sym2 V)) hSmap
      simpa [Finset.coe_map] using hcoe
    refine ⟨S, ?_, ?_⟩
    · rw [isIndepSet_lineGraph_graphPower_iff, hScoe]
      exact hM
    · rw [← Finset.card_map (Function.Embedding.subtype _), hSmap]
  · rintro ⟨S, hS⟩
    refine ⟨S.map (Function.Embedding.subtype _), ?_, by simp [hS.card_eq]⟩
    rw [Finset.coe_map]
    exact isIndepSet_lineGraph_graphPower_iff.mp hS.isIndepSet

end LineGraphBridge

end SimpleGraph
