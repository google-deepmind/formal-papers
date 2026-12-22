module

public import PaperLib.Combinatorics.Hypergraph.BrokenCycle

/-!
# Improper Colorings, Defective List Colorings, and Star-Obstruction Hypergraphs

This module develops $d$-improper (defective) vertex colorings, $d$-improper list colorings and
counting functions ($P^d(G, k)$, $P^d(G, L)$, $P_\ell^d(G, k)$), Lovász's defective coloring and
list-coloring bound for $\Delta(G) < k(d + 1)$, and the $(d + 2)$-uniform star-obstruction
hypergraph $G^{*, d}$ bridging improper graph colorings with proper hypergraph colorings.

## Main declarations

- `SimpleGraph.monoNeighborSet`, `SimpleGraph.IsImproperColoring`,
  `SimpleGraph.isImproperColoring_iff_forall_maxDegree_induce_le`,
  `SimpleGraph.improperColoringZeroEquivColoring`
- `SimpleGraph.IsImproperListColoring`, `SimpleGraph.improperChromCount`,
  `SimpleGraph.improperListColoringCount`, `SimpleGraph.improperListChromFunc`,
  `SimpleGraph.IsImproperChoosable`, `SimpleGraph.exists_isImproperListColoring_of_maxDegree_lt`,
  `SimpleGraph.exists_isImproperColoring_of_maxDegree_lt`
- `SimpleGraph.improperObstructionHypergraph`, `SimpleGraph.improperObstructionHypergraph_size`,
  `SimpleGraph.isImproperColoring_iff_isProperColoring_improperObstructionHypergraph`,
  `SimpleGraph.improperChromCount_eq_chromaticCount_improperObstructionHypergraph`
-/

@[expose] public section

open scoped Finset Hypergraph

namespace SimpleGraph

section ImproperColoring

variable {V W α β : Type*}

/-- The *monochromatic neighborhood* `{w : V | G.Adj v w ∧ c w = c v}` of `v` in `G` under `c`. -/
def monoNeighborSet (G : SimpleGraph V) (c : V → α) (v : V) : Set V :=
  {w : V | G.Adj v w ∧ c w = c v}

/-- Definitional expansion of `SimpleGraph.monoNeighborSet`. -/
lemma monoNeighborSet_def (G : SimpleGraph V) (c : V → α) (v : V) :
    G.monoNeighborSet c v = {w : V | G.Adj v w ∧ c w = c v} := rfl

/-- Membership characterization of `SimpleGraph.monoNeighborSet`: `w ∈ G.monoNeighborSet c v`
holds if and only if `G.Adj v w` and `c w = c v`. -/
@[simp, grind =] theorem mem_monoNeighborSet_iff {G : SimpleGraph V} {c : V → α} {v w : V} :
    w ∈ G.monoNeighborSet c v ↔ G.Adj v w ∧ c w = c v := Iff.rfl

/-- Every monochromatic neighbor of `v` belongs to `G.neighborSet v`. -/
theorem monoNeighborSet_subset_neighborSet (G : SimpleGraph V) (c : V → α) (v : V) :
    G.monoNeighborSet c v ⊆ G.neighborSet v := fun _ hw ↦ hw.1

/-- No vertex lies in its own monochromatic neighborhood. -/
theorem notMem_monoNeighborSet_self (G : SimpleGraph V) (c : V → α) (v : V) :
    v ∉ G.monoNeighborSet c v := fun h ↦ G.loopless.irrefl v h.1

/-- On the edgeless graph `⊥`, every monochromatic neighborhood is empty. -/
@[simp] theorem bot_monoNeighborSet (c : V → α) (v : V) :
    (⊥ : SimpleGraph V).monoNeighborSet c v = ∅ := by ext; simp

/-- Post-composing a coloring with an injective map leaves monochromatic neighborhoods
unchanged. -/
@[simp] theorem monoNeighborSet_comp_of_injective (G : SimpleGraph V) (c : V → α) {f : α → β}
    (hf : Function.Injective f) (v : V) :
    G.monoNeighborSet (f ∘ c) v = G.monoNeighborSet c v := by ext w; simp [hf.eq_iff]

/-- Graph isomorphisms transport monochromatic neighborhoods onto monochromatic neighborhoods. -/
theorem Iso.image_monoNeighborSet {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (c' : W → α) (v : V) : φ '' G.monoNeighborSet (c' ∘ φ) v = G'.monoNeighborSet c' (φ v) := by
  ext y; simp only [Set.mem_image, mem_monoNeighborSet_iff, Function.comp_apply]
  refine ⟨fun ⟨w, ⟨hadj, hcw⟩, hwy⟩ ↦ hwy ▸ ⟨φ.map_adj_iff.mpr hadj, hcw⟩, fun ⟨hadj, hcy⟩ ↦ ?_⟩
  obtain ⟨w, rfl⟩ := φ.surjective y; exact ⟨w, ⟨φ.map_adj_iff.mp hadj, hcy⟩, rfl⟩

/-- A map `c : V → α` is a *`d`-improper* (*`d`-defective*) *coloring* of `G` if every
`G.monoNeighborSet c v` is finite of `ncard` at most `d`. -/
def IsImproperColoring (G : SimpleGraph V) (d : ℕ) (c : V → α) : Prop :=
  ∀ v : V, (G.monoNeighborSet c v).Finite ∧ (G.monoNeighborSet c v).ncard ≤ d

/-- Definitional expansion of `SimpleGraph.IsImproperColoring`. -/
lemma isImproperColoring_def (G : SimpleGraph V) (d : ℕ) (c : V → α) :
    G.IsImproperColoring d c ↔
      ∀ v : V, (G.monoNeighborSet c v).Finite ∧ (G.monoNeighborSet c v).ncard ≤ d := Iff.rfl

/-- Logical characterization of `SimpleGraph.IsImproperColoring`. -/
@[simp, grind =] theorem isImproperColoring_iff {G : SimpleGraph V} {d : ℕ} {c : V → α} :
    G.IsImproperColoring d c ↔
      ∀ v : V, (G.monoNeighborSet c v).Finite ∧ (G.monoNeighborSet c v).ncard ≤ d := Iff.rfl

/-- Every vertex map is a `d`-improper coloring of `⊥`. -/
theorem bot_isImproperColoring (d : ℕ) (c : V → α) :
    (⊥ : SimpleGraph V).IsImproperColoring d c := by simp

/-- Relaxing the defect bound (`d₁ ≤ d₂`) preserves `d`-improper colorings. -/
theorem IsImproperColoring.mono_defect {G : SimpleGraph V} {d₁ d₂ : ℕ} {c : V → α}
    (hc : G.IsImproperColoring d₁ c) (hd : d₁ ≤ d₂) : G.IsImproperColoring d₂ c :=
  fun v ↦ ⟨(hc v).1, (hc v).2.trans hd⟩

/-- Restricting to a spanning subgraph `G₁ ≤ G₂` preserves `d`-improper colorings. -/
theorem IsImproperColoring.anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {d : ℕ} {c : V → α}
    (hc : G₂.IsImproperColoring d c) : G₁.IsImproperColoring d c := fun v ↦
  have hsub : G₁.monoNeighborSet c v ⊆ G₂.monoNeighborSet c v := fun _ hw ↦ ⟨hG hw.1, hw.2⟩
  ⟨(hc v).1.subset hsub, (Set.ncard_le_ncard hsub (hc v).1).trans (hc v).2⟩

/-- Post-composing a `d`-improper coloring with an injective map preserves `d`-improperness. -/
theorem IsImproperColoring.comp_of_injective {G : SimpleGraph V} {d : ℕ} {c : V → α}
    (hc : G.IsImproperColoring d c) {f : α → β} (hf : Function.Injective f) :
    G.IsImproperColoring d (f ∘ c) := fun v ↦ by
  rw [monoNeighborSet_comp_of_injective G c hf]; exact hc v

/-- For injective `f`, `f ∘ c` is `d`-improper if and only if `c` is `d`-improper. -/
theorem isImproperColoring_comp_iff_of_injective {G : SimpleGraph V} {d : ℕ} {c : V → α}
    {f : α → β} (hf : Function.Injective f) :
    G.IsImproperColoring d (f ∘ c) ↔ G.IsImproperColoring d c := by
  simp [monoNeighborSet_comp_of_injective G c hf]

/-- Graph isomorphisms preserve and reflect `d`-improper colorings under precomposition. -/
theorem Iso.isImproperColoring_comp_iff {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    {d : ℕ} {c' : W → α} : G.IsImproperColoring d (c' ∘ φ) ↔ G'.IsImproperColoring d c' := by
  rw [isImproperColoring_def, isImproperColoring_def]
  refine ⟨fun h y ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective y
    rw [← φ.image_monoNeighborSet c' v, Set.ncard_image_of_injective _ φ.injective]
    exact ⟨(h v).1.image φ, (h v).2⟩
  · have hy := h (φ v)
    rw [← φ.image_monoNeighborSet c' v, Set.ncard_image_of_injective _ φ.injective] at hy
    exact ⟨(Set.finite_image_iff φ.injective.injOn).mp hy.1, hy.2⟩

/-- On finite `V`, `G.IsImproperColoring d c ↔ ∀ v, (G.monoNeighborSet c v).ncard ≤ d`. -/
theorem isImproperColoring_iff_ncard_le [Finite V] {G : SimpleGraph V} {d : ℕ} {c : V → α} :
    G.IsImproperColoring d c ↔ ∀ v : V, (G.monoNeighborSet c v).ncard ≤ d := by simp [Set.toFinite]

private lemma degree_induce_colorClass_eq_ncard [Fintype V] [DecidableEq α] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → α) {a : α} (u : {v : V | c v = a}) :
    (G.induce {v : V | c v = a}).degree u = (G.monoNeighborSet c u.val).ncard := by
  have himg : Subtype.val '' (G.induce {v : V | c v = a}).neighborSet u =
      G.monoNeighborSet c u.val := by
    ext w; simp only [Set.mem_image, mem_neighborSet, induce_adj, Subtype.exists, Set.mem_ofPred_eq,
      mem_monoNeighborSet_iff]
    exact ⟨fun ⟨_, hw, hadj, rfl⟩ ↦ ⟨hadj, hw.trans u.property.symm⟩,
      fun ⟨hadj, hcw⟩ ↦ ⟨w, hcw.trans u.property, hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective,
    ← (G.induce {v : V | c v = a}).card_neighborFinset_eq_degree u, ← Set.ncard_coe_finset,
    coe_neighborFinset]

/-- On finite `V`, `c` is `d`-improper iff `∀ a, (G.induce {v | c v = a}).maxDegree ≤ d`. -/
theorem isImproperColoring_iff_forall_maxDegree_induce_le [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {c : V → α} :
    G.IsImproperColoring d c ↔ ∀ a : α, (G.induce {v : V | c v = a}).maxDegree ≤ d := by
  rw [isImproperColoring_iff_ncard_le]
  refine ⟨fun h a ↦ (G.induce {v : V | c v = a}).maxDegree_le_of_forall_degree_le d fun u ↦ ?_,
    fun h v ↦ ?_⟩
  · rw [degree_induce_colorClass_eq_ncard]; exact h u.val
  · have hu := ((G.induce {x : V | c x = c v}).degree_le_maxDegree ⟨v, rfl⟩).trans (h (c v))
    rwa [degree_induce_colorClass_eq_ncard] at hu

/-- On `(⊤ : SimpleGraph V)`, `c` is `d`-improper iff every color fiber has card `≤ d + 1`. -/
theorem top_isImproperColoring_iff_card_fiber_le [Fintype V] [DecidableEq α] {d : ℕ} {c : V → α} :
    (⊤ : SimpleGraph V).IsImproperColoring d c ↔
      ∀ a : α, #(Finset.univ.filter fun v : V ↦ c v = a) ≤ d + 1 := by
  classical
  rw [isImproperColoring_iff_ncard_le]
  have hfiber : ∀ v : V, ((⊤ : SimpleGraph V).monoNeighborSet c v).ncard =
      #(Finset.univ.filter fun w : V ↦ c w = c v) - 1 := fun v ↦ by
    have heq : (⊤ : SimpleGraph V).monoNeighborSet c v =
        (((Finset.univ.filter fun w : V ↦ c w = c v).erase v : Finset V) : Set V) := by
      ext w; simp [top_adj, eq_comm, and_comm]
    rw [heq, Set.ncard_coe_finset, Finset.card_erase_of_mem (by simp)]
  refine ⟨fun h a ↦ ?_, fun h v ↦ ?_⟩
  · by_cases hne : (Finset.univ.filter fun w : V ↦ c w = a).Nonempty
    · obtain ⟨v, hv⟩ := hne
      have hvle := h v; rw [hfiber v, (Finset.mem_filter.mp hv).2] at hvle; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  · have hv := h (c v); rw [hfiber v]; omega

/-- `c` is `0`-improper on `G` iff adjacent vertices receive distinct colors. -/
theorem isImproperColoring_zero_iff {G : SimpleGraph V} {c : V → α} :
    G.IsImproperColoring 0 c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  rw [isImproperColoring_def]
  refine ⟨fun hc u v hadj heq ↦ ?_, fun h v ↦ ?_⟩
  · have hemp := (Set.ncard_eq_zero (hc u).1).mp (Nat.le_zero.mp (hc u).2)
    have hmem : v ∈ G.monoNeighborSet c u := ⟨hadj, heq.symm⟩
    rw [hemp] at hmem; exact hmem
  · have hemp : G.monoNeighborSet c v = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hadj, heq⟩ ↦ h hadj heq.symm
    rw [hemp]; exact ⟨Set.finite_empty, by simp⟩

/-- Canonical equivalence between `0`-improper colorings and proper colorings `G.Coloring α`. -/
def improperColoringZeroEquivColoring (G : SimpleGraph V) (α : Type*) :
    {c : V → α // G.IsImproperColoring 0 c} ≃ G.Coloring α where
  toFun c := Coloring.mk c.val fun {_ _} hadj ↦ isImproperColoring_zero_iff.mp c.property hadj
  invFun c := ⟨c, isImproperColoring_zero_iff.mpr fun {_ _} hadj ↦ c.valid hadj⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := RelHom.ext fun _ ↦ rfl

/-- Forward vertex evaluation of `SimpleGraph.improperColoringZeroEquivColoring`. -/
@[simp, grind =] theorem improperColoringZeroEquivColoring_apply (G : SimpleGraph V) (α : Type*)
    (c : {c : V → α // G.IsImproperColoring 0 c}) (v : V) :
    improperColoringZeroEquivColoring G α c v = c.val v := rfl

/-- Inverse vertex evaluation of `SimpleGraph.improperColoringZeroEquivColoring`. -/
@[simp, grind =] theorem improperColoringZeroEquivColoring_symm_apply (G : SimpleGraph V)
    (α : Type*) (c : G.Coloring α) (v : V) :
    ((improperColoringZeroEquivColoring G α).symm c : V → α) v = c v := rfl

end ImproperColoring

section ImproperListColoring

variable {V W γ : Type*}

/-- `c` is a *`d`-improper `L`-list coloring* if `∀ v, c v ∈ L v` and `c` is `d`-improper. -/
def IsImproperListColoring (G : SimpleGraph V) (d : ℕ) (L : V → Finset γ) (c : V → γ) : Prop :=
  (∀ v : V, c v ∈ L v) ∧ G.IsImproperColoring d c

/-- Definitional expansion of `SimpleGraph.IsImproperListColoring`. -/
lemma isImproperListColoring_def (G : SimpleGraph V) (d : ℕ) (L : V → Finset γ) (c : V → γ) :
    G.IsImproperListColoring d L c ↔ (∀ v : V, c v ∈ L v) ∧ G.IsImproperColoring d c := Iff.rfl

/-- Logical characterization of `SimpleGraph.IsImproperListColoring`. -/
@[simp, grind =] theorem isImproperListColoring_iff {G : SimpleGraph V} {d : ℕ}
    {L : V → Finset γ} {c : V → γ} :
    G.IsImproperListColoring d L c ↔ (∀ v : V, c v ∈ L v) ∧ G.IsImproperColoring d c := Iff.rfl

/-- Relaxing the defect bound (`d₁ ≤ d₂`) preserves `d`-improper `L`-list colorings. -/
theorem IsImproperListColoring.mono_defect {G : SimpleGraph V} {d₁ d₂ : ℕ} {L : V → Finset γ}
    {c : V → γ} (hc : G.IsImproperListColoring d₁ L c) (hd : d₁ ≤ d₂) :
    G.IsImproperListColoring d₂ L c := ⟨hc.1, hc.2.mono_defect hd⟩

/-- Enlarging lists (`L₁ v ⊆ L₂ v`) preserves `d`-improper list colorings. -/
theorem IsImproperListColoring.mono_list {G : SimpleGraph V} {d : ℕ} {L₁ L₂ : V → Finset γ}
    {c : V → γ} (hc : G.IsImproperListColoring d L₁ c) (hL : ∀ v : V, L₁ v ⊆ L₂ v) :
    G.IsImproperListColoring d L₂ c := ⟨fun v ↦ hL v (hc.1 v), hc.2⟩

/-- On finite `V`, `{c : V → γ // G.IsImproperListColoring d L c}` is finite. -/
instance instFiniteSubtypeIsImproperListColoring [Finite V] (G : SimpleGraph V) (d : ℕ)
    (L : V → Finset γ) : Finite {c : V → γ // G.IsImproperListColoring d L c} :=
  Finite.of_injective (fun c v ↦ (⟨c.val v, c.property.1 v⟩ : {x : γ // x ∈ L v}))
    fun _ _ heq ↦ Subtype.ext (funext fun v ↦ congrArg Subtype.val (congrFun heq v))

/-- The *`d`-improper chromatic counting function* `G.improperChromCount d k` ($P^d(G, k)$). -/
noncomputable def improperChromCount (G : SimpleGraph V) (d k : ℕ) : ℕ :=
  Nat.card {c : V → Fin k // G.IsImproperColoring d c}

/-- Definitional expansion of `SimpleGraph.improperChromCount`. -/
lemma improperChromCount_def (G : SimpleGraph V) (d k : ℕ) :
    G.improperChromCount d k = Nat.card {c : V → Fin k // G.IsImproperColoring d c} := rfl

private lemma improperChromCount_of_forall [Fintype V] {G : SimpleGraph V} {d k : ℕ}
    (h : ∀ c : V → Fin k, G.IsImproperColoring d c) :
    G.improperChromCount d k = k ^ Fintype.card V := by
  have heq : {c : V → Fin k // G.IsImproperColoring d c} ≃ (V → Fin k) :=
    ⟨Subtype.val, fun c ↦ ⟨c, h c⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [improperChromCount_def, Nat.card_congr heq, Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.card_eq_fintype_card]

/-- On finite `V`, `(⊥ : SimpleGraph V).improperChromCount d k = k ^ Fintype.card V`. -/
@[simp] theorem bot_improperChromCount [Fintype V] (d k : ℕ) :
    (⊥ : SimpleGraph V).improperChromCount d k = k ^ Fintype.card V :=
  improperChromCount_of_forall (bot_isImproperColoring d)

/-- At defect `0`, `G.improperChromCount 0 k` equals `Nat.card (G.Coloring (Fin k))`. -/
theorem improperChromCount_zero_left (G : SimpleGraph V) (k : ℕ) :
    G.improperChromCount 0 k = Nat.card (G.Coloring (Fin k)) :=
  Nat.card_congr (G.improperColoringZeroEquivColoring (Fin k))

/-- Graph isomorphisms preserve `improperChromCount`. -/
theorem Iso.improperChromCount_eq {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (d k : ℕ) : G.improperChromCount d k = G'.improperChromCount d k :=
  Nat.card_congr ⟨fun c ↦ ⟨c.val ∘ φ.symm, φ.symm.isImproperColoring_comp_iff.mpr c.property⟩,
    fun c' ↦ ⟨c'.val ∘ φ, φ.isImproperColoring_comp_iff.mpr c'.property⟩,
    fun _ ↦ Subtype.ext (funext fun _ ↦ by simp), fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)⟩

/-- The *`d`-improper list-coloring count* `G.improperListColoringCount d L` ($P^d(G, L)$). -/
noncomputable def improperListColoringCount (G : SimpleGraph V) (d : ℕ) (L : V → Finset γ) : ℕ :=
  Nat.card {c : V → γ // G.IsImproperListColoring d L c}

/-- Definitional expansion of `SimpleGraph.improperListColoringCount`. -/
lemma improperListColoringCount_def (G : SimpleGraph V) (d : ℕ) (L : V → Finset γ) :
    G.improperListColoringCount d L = Nat.card {c : V → γ // G.IsImproperListColoring d L c} := rfl

private lemma improperListColoringCount_of_forall [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : ∀ c : V → γ, G.IsImproperColoring d c) (L : V → Finset γ) :
    G.improperListColoringCount d L = ∏ v : V, #(L v) := by
  have heq : {c : V → γ // G.IsImproperListColoring d L c} ≃ (∀ v : V, {x : γ // x ∈ L v}) :=
    ⟨fun c v ↦ ⟨c.val v, c.property.1 v⟩, fun f ↦ ⟨fun v ↦ (f v).val, fun v ↦ (f v).property, h _⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [improperListColoringCount_def, Nat.card_congr heq, Nat.card_pi]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **Constant list-assignment bridge.** When `L` assigns the same `k`-element list to every vertex,
`G.improperListColoringCount d L = G.improperChromCount d k`. -/
theorem improperListColoringCount_eq_improperChromCount_of_const (G : SimpleGraph V) (d k : ℕ)
    {L : V → Finset γ} (hcard : ∀ v : V, #(L v) = k) (hconst : ∀ u v : V, L u = L v) :
    G.improperListColoringCount d L = G.improperChromCount d k := by
  rw [improperListColoringCount_def, improperChromCount_def]
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    let ψ : {x : γ // x ∈ L v₀} ≃ Fin k := (L v₀).equivFinOfCardEq (hcard v₀)
    have hmem : ∀ {c : V → γ} (hc : ∀ v, c v ∈ L v) (v : V), c v ∈ L v₀ :=
      fun hc v ↦ hconst v v₀ ▸ hc v
    have hmem' : ∀ (a : {x : γ // x ∈ L v₀}) (v : V), a.val ∈ L v :=
        fun a v ↦ hconst v₀ v ▸ a.property
    refine Nat.card_congr
      ⟨fun c ↦ ⟨fun v ↦ ψ ⟨c.val v, hmem c.property.1 v⟩, fun v ↦ ?_⟩,
        fun c' ↦ ⟨fun v ↦ (ψ.symm (c'.val v)).val, fun v ↦ hmem' (ψ.symm (c'.val v)) v, fun v ↦ ?_⟩,
        fun _ ↦ Subtype.ext (funext fun _ ↦ by simp), fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)⟩
    · have hset : G.monoNeighborSet (fun w ↦ ψ ⟨c.val w, hmem c.property.1 w⟩) v =
          G.monoNeighborSet c.val v := by ext w; simp [ψ.injective.eq_iff, Subtype.ext_iff]
      rw [hset]; exact c.property.2 v
    · have hset : G.monoNeighborSet (fun w ↦ (ψ.symm (c'.val w)).val) v =
        G.monoNeighborSet c'.val v := by
        ext w; simp [Subtype.ext_iff.symm, ψ.symm.injective.eq_iff]
      rw [hset]; exact c'.property v
  · rw [not_nonempty_iff] at hV
    exact Nat.card_congr ⟨fun _ ↦ ⟨isEmptyElim, isEmptyElim⟩,
      fun _ ↦ ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩,
      fun _ ↦ Subtype.ext (funext isEmptyElim), fun _ ↦ Subtype.ext (funext isEmptyElim)⟩

/-- **Palette reduction to `ℕ`.** On finite `V`, for any palette `γ` and `L : V → Finset γ`, some
`L' : V → Finset ℕ` has `#(L' v) = #(L v)` and equal `d`-improper list-coloring count. -/
theorem exists_nat_improperListColoringCount_eq [Finite V] (G : SimpleGraph V) (d : ℕ)
    (L : V → Finset γ) : ∃ L' : V → Finset ℕ, (∀ v : V, #(L' v) = #(L v)) ∧
      G.improperListColoringCount d L' = G.improperListColoringCount d L := by
  classical
  cases nonempty_fintype V
  let U : Finset γ := Finset.univ.biUnion L
  have hmemU : ∀ {x : γ} (v : V), x ∈ L v → x ∈ U :=
    fun v hx ↦ Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hx⟩
  let f : γ → ℕ := fun x ↦ if hx : x ∈ U then (U.equivFin ⟨x, hx⟩).val else 0
  have hf_eq : ∀ {x : γ} (hx : x ∈ U), f x = (U.equivFin ⟨x, hx⟩).val := fun hx ↦ by simp [f, hx]
  have hfU : Set.InjOn f U := fun _ hx _ hy hxy ↦ by
    rw [hf_eq (Finset.mem_coe.mp hx), hf_eq (Finset.mem_coe.mp hy)] at hxy
    exact Subtype.ext_iff.mp (U.equivFin.injective (Fin.ext hxy))
  have hmono : ∀ {g : V → γ}, (∀ v, g v ∈ L v) → ∀ v,
      G.monoNeighborSet (f ∘ g) v = G.monoNeighborSet g v := fun hg v ↦ by
    ext w; exact and_congr_right fun _ ↦ hfU.eq_iff (hmemU w (hg w)) (hmemU v (hg v))
  let L' : V → Finset ℕ := fun v ↦ (L v).image f
  refine ⟨L', fun v ↦ Finset.card_image_of_injOn (hfU.mono fun _ hx ↦ hmemU v hx), ?_⟩
  let F : {c : V → γ // G.IsImproperListColoring d L c} →
      {c' : V → ℕ // G.IsImproperListColoring d L' c'} :=
    fun c ↦ ⟨f ∘ c.val, fun v ↦ Finset.mem_image_of_mem f (c.property.1 v),
      fun v ↦ by rw [hmono c.property.1 v]; exact c.property.2 v⟩
  refine (Nat.card_congr (Equiv.ofBijective F ⟨fun c₁ c₂ h ↦ Subtype.ext (funext fun v ↦
    hfU (hmemU v (c₁.property.1 v)) (hmemU v (c₂.property.1 v)) (congrFun
        (congrArg Subtype.val h) v)), ?_⟩)).symm
  intro c'
  choose g hg hfg using fun v ↦ Finset.mem_image.mp (c'.property.1 v)
  have hfc : f ∘ g = c'.val := funext hfg
  exact ⟨⟨g, hg, fun v ↦ by rw [← hmono hg v, hfc]; exact c'.property.2 v⟩, Subtype.ext hfc⟩

/-- The *`d`-improper list-chromatic counting function* `G.improperListChromFunc d k`
($P_\ell^d(G, k)$): minimum of `G.improperListColoringCount d L` over `k`-uniform `ℕ`-lists `L`. -/
noncomputable def improperListChromFunc (G : SimpleGraph V) (d k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ L : V → Finset ℕ, (∀ v : V, #(L v) = k) ∧ G.improperListColoringCount d L = m}

/-- Definitional expansion of `SimpleGraph.improperListChromFunc`. -/
lemma improperListChromFunc_def (G : SimpleGraph V) (d k : ℕ) :
    G.improperListChromFunc d k = sInf {m : ℕ |
      ∃ L : V → Finset ℕ, (∀ v : V, #(L v) = k) ∧ G.improperListColoringCount d L = m} := rfl

/-- Some `k`-uniform `L : V → Finset ℕ` attains `G.improperListChromFunc d k`. -/
theorem exists_improperListColoringCount_eq_improperListChromFunc (G : SimpleGraph V) (d k : ℕ) :
    ∃ L : V → Finset ℕ,
      (∀ v : V, #(L v) = k) ∧ G.improperListColoringCount d L = G.improperListChromFunc d k :=
  have hne : {m : ℕ | ∃ L : V → Finset ℕ,
      (∀ v : V, #(L v) = k) ∧ G.improperListColoringCount d L = m}.Nonempty :=
    ⟨_, fun _ ↦ Finset.range k, fun _ ↦ Finset.card_range k, rfl⟩
  Nat.sInf_mem hne

/-- Every `k`-uniform `ℕ`-list count bounds `G.improperListChromFunc d k` from above. -/
theorem improperListChromFunc_le_improperListColoringCount_nat (G : SimpleGraph V) (d k : ℕ)
    {L : V → Finset ℕ} (hL : ∀ v : V, #(L v) = k) :
    G.improperListChromFunc d k ≤ G.improperListColoringCount d L := Nat.sInf_le ⟨L, hL, rfl⟩

/-- On finite `V`, any `k`-uniform `L : V → Finset γ` bounds `improperListChromFunc` from above. -/
theorem improperListChromFunc_le_improperListColoringCount [Finite V] (G : SimpleGraph V)
    (d k : ℕ) {L : V → Finset γ} (hL : ∀ v : V, #(L v) = k) :
    G.improperListChromFunc d k ≤ G.improperListColoringCount d L := by
  obtain ⟨L', hcard', heq⟩ := G.exists_nat_improperListColoringCount_eq d L
  exact heq ▸ G.improperListChromFunc_le_improperListColoringCount_nat d k
    fun v ↦ (hcard' v).trans (hL v)

/-- `G.improperListChromFunc d k ≤ G.improperChromCount d k`. -/
theorem improperListChromFunc_le_improperChromCount (G : SimpleGraph V) (d k : ℕ) :
    G.improperListChromFunc d k ≤ G.improperChromCount d k := by
  rw [← G.improperListColoringCount_eq_improperChromCount_of_const d k
    (L := fun _ ↦ Finset.range k) (fun _ ↦ Finset.card_range k) (fun _ _ ↦ rfl)]
  exact G.improperListChromFunc_le_improperListColoringCount_nat d k fun _ ↦ Finset.card_range k

/-- `G` is *`k`-choosable with defect `d`* if all `k`-uniform `ℕ`-lists admit `d`-improper maps. -/
def IsImproperChoosable (G : SimpleGraph V) (d k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v : V, #(L v) = k) → ∃ c : V → ℕ, G.IsImproperListColoring d L c

/-- Definitional expansion of `SimpleGraph.IsImproperChoosable`. -/
lemma isImproperChoosable_def (G : SimpleGraph V) (d k : ℕ) :
    G.IsImproperChoosable d k ↔
      ∀ L : V → Finset ℕ, (∀ v : V, #(L v) = k) → ∃ c : V → ℕ, G.IsImproperListColoring d L c :=
  Iff.rfl

/-- Logical characterization of `SimpleGraph.IsImproperChoosable`. -/
@[simp, grind =] theorem isImproperChoosable_iff {G : SimpleGraph V} {d k : ℕ} :
    G.IsImproperChoosable d k ↔
      ∀ L : V → Finset ℕ, (∀ v : V, #(L v) = k) → ∃ c : V → ℕ, G.IsImproperListColoring d L c :=
  Iff.rfl

/-- Increasing the defect `d₁ ≤ d₂` preserves `IsImproperChoosable`. -/
theorem IsImproperChoosable.mono_defect {G : SimpleGraph V} {d₁ d₂ k : ℕ}
    (h : G.IsImproperChoosable d₁ k) (hd : d₁ ≤ d₂) : G.IsImproperChoosable d₂ k :=
  fun L hL ↦ let ⟨c, hc⟩ := h L hL; ⟨c, hc.mono_defect hd⟩

/-- Increasing the list size `k₁ ≤ k₂` preserves `IsImproperChoosable`. -/
theorem IsImproperChoosable.mono_colors {G : SimpleGraph V} {d k₁ k₂ : ℕ}
    (h : G.IsImproperChoosable d k₁) (hk : k₁ ≤ k₂) : G.IsImproperChoosable d k₂ := fun L hL ↦ by
  have hex : ∀ v : V, ∃ S ⊆ L v, #S = k₁ := fun v ↦ Finset.exists_subset_card_eq (hL v ▸ hk)
  obtain ⟨c, hc⟩ := h (fun v ↦ (hex v).choose) fun v ↦ (hex v).choose_spec.2
  exact ⟨c, hc.mono_list fun v ↦ (hex v).choose_spec.1⟩

/-- On finite `V`, `G.IsImproperChoosable d k ↔ 0 < G.improperListChromFunc d k`. -/
theorem isImproperChoosable_iff_improperListChromFunc_pos [Finite V] {G : SimpleGraph V}
    {d k : ℕ} : G.IsImproperChoosable d k ↔ 0 < G.improperListChromFunc d k := by
  refine ⟨fun h ↦ ?_, fun hpos L hL ↦ ?_⟩
  · obtain ⟨L, hL, heq⟩ := G.exists_improperListColoringCount_eq_improperListChromFunc d k
    obtain ⟨c, hc⟩ := h L hL
    rw [← heq, improperListColoringCount_def]; exact @Nat.card_pos _ ⟨⟨c, hc⟩⟩ _
  · have hposL := hpos.trans_le (G.improperListChromFunc_le_improperListColoringCount_nat d k hL)
    obtain ⟨⟨c, hc⟩⟩ := (Nat.card_pos_iff.mp (improperListColoringCount_def G d L ▸ hposL)).1
    exact ⟨c, hc⟩

private lemma orderedMonoSum_split [Fintype V] [DecidableEq V] [DecidableEq γ] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → γ) (v : V) :
    (∑ u : V, #((G.neighborFinset u).filter fun w ↦ f w = f u)) =
      (∑ u ∈ Finset.univ.erase v, #(((G.neighborFinset u).erase v).filter fun w ↦ f w = f u)) +
        2 * #((G.neighborFinset v).filter fun w ↦ f w = f v) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
  have hsplit : ∀ u ∈ Finset.univ.erase v, #((G.neighborFinset u).filter fun w ↦ f w = f u) =
      #(((G.neighborFinset u).erase v).filter fun w ↦ f w = f u) +
        if v ∈ G.neighborFinset u ∧ f v = f u then 1 else 0 := fun u _ ↦ by
    rw [Finset.filter_erase]; split_ifs with hv'
    · exact (Finset.card_erase_add_one (Finset.mem_filter.mpr hv')).symm
    · rw [Finset.erase_eq_of_notMem (by simpa using hv'), add_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.card_filter]
  have hfilt : (Finset.univ.erase v).filter (fun u ↦ v ∈ G.neighborFinset u ∧ f v = f u) =
      (G.neighborFinset v).filter fun u ↦ f u = f v := by
    ext u; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_neighborFinset]
    exact ⟨fun ⟨_, hadj, hfeq⟩ ↦ ⟨hadj.symm, hfeq.symm⟩,
      fun ⟨hadj, hfeq⟩ ↦ ⟨hadj.ne.symm, hadj.symm, hfeq.symm⟩⟩
  rw [hfilt]; omega

/-- **Lovász's defective list-coloring theorem (Eaton–Hull–Škrekovski).** On finite `V`, if `1 ≤ k`,
`G.maxDegree < k * (d + 1)`, and `∀ v, k ≤ #(L v)`, then `G` has a `d`-improper `L`-coloring. -/
theorem exists_isImproperListColoring_of_maxDegree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k : ℕ} {L : V → Finset γ} (hk : 1 ≤ k)
    (hdeg : G.maxDegree < k * (d + 1)) (hL : ∀ v : V, k ≤ #(L v)) :
    ∃ c : V → γ, G.IsImproperListColoring d L c := by
  classical
  have hne : ∀ v : V, Nonempty {x : γ // x ∈ L v} := fun v ↦
    let ⟨a, ha⟩ := Finset.card_pos.mp (hk.trans (hL v)); ⟨⟨a, ha⟩⟩
  let Sel := ∀ v : V, {x : γ // x ∈ L v}
  have : Nonempty Sel := ⟨fun v ↦ Classical.choice (hne v)⟩
  let Φ : Sel → ℕ := fun s ↦ ∑ u : V, #((G.neighborFinset u).filter fun w ↦ (s w).val = (s u).val)
  obtain ⟨s₀, hs₀⟩ := Nat.sInf_mem (Set.range_nonempty Φ)
  have hmin : ∀ s : Sel, Φ s₀ ≤ Φ s := fun s ↦ hs₀ ▸ Nat.sInf_le ⟨s, rfl⟩
  let c : V → γ := fun v ↦ (s₀ v).val
  refine ⟨c, fun v ↦ (s₀ v).property, isImproperColoring_iff_ncard_le.mpr fun v ↦ ?_⟩
  have hset : G.monoNeighborSet c v =
      (((G.neighborFinset v).filter fun w ↦ c w = c v : Finset V) : Set V) := by
    ext w; simp [mem_neighborFinset]
  rw [hset, Set.ncard_coe_finset]; by_contra! hlt
  have hle_a : ∀ a ∈ L v, d + 1 ≤ #((G.neighborFinset v).filter fun w ↦ c w = a) := fun a ha ↦ by
    let s' : Sel := Function.update s₀ v ⟨a, ha⟩
    have hR : (∑ u ∈ Finset.univ.erase v,
          #(((G.neighborFinset u).erase v).filter fun w ↦ (s' w).val = (s' u).val)) =
        ∑ u ∈ Finset.univ.erase v,
          #(((G.neighborFinset u).erase v).filter fun w ↦ c w = c u) :=
      Finset.sum_congr rfl fun u hu ↦ congrArg Finset.card (Finset.filter_congr fun w hw ↦ by
        simp [s', c, (Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp hw).1])
    have hv' : ((G.neighborFinset v).filter fun w ↦ (s' w).val = (s' v).val) =
        (G.neighborFinset v).filter fun w ↦ c w = a := Finset.filter_congr fun w hw ↦ by
      simp [s', c, (G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm]
    have hle : (∑ u : V, #((G.neighborFinset u).filter fun w ↦ c w = c u)) ≤
        ∑ u : V, #((G.neighborFinset u).filter fun w ↦ (s' w).val = (s' u).val) := hmin s'
    rw [orderedMonoSum_split G c v, orderedMonoSum_split G (fun w ↦ (s' w).val) v, hR, hv'] at hle
    omega
  have hdisj : (L v : Set γ).PairwiseDisjoint
      fun a ↦ (G.neighborFinset v).filter fun w ↦ c w = a :=
    fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hsum : k * (d + 1) ≤ G.maxDegree := calc
    k * (d + 1) ≤ #(L v) * (d + 1) := Nat.mul_le_mul_right (d + 1) (hL v)
    _ = ∑ _a ∈ L v, (d + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ L v, #((G.neighborFinset v).filter fun w ↦ c w = a) := Finset.sum_le_sum hle_a
    _ = #((L v).biUnion fun a ↦ (G.neighborFinset v).filter fun w ↦ c w = a) :=
      (Finset.card_biUnion hdisj).symm
    _ ≤ #(G.neighborFinset v) :=
      Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
    _ ≤ G.maxDegree := (G.card_neighborFinset_eq_degree v).trans_le (G.degree_le_maxDegree v)
  omega

/-- On finite `V`, `1 ≤ k` and `G.maxDegree < k * (d + 1)` imply `G.IsImproperChoosable d k`. -/
theorem isImproperChoosable_of_maxDegree_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d k : ℕ} (hk : 1 ≤ k) (hdeg : G.maxDegree < k * (d + 1)) : G.IsImproperChoosable d k :=
  fun _ hL ↦ exists_isImproperListColoring_of_maxDegree_lt hk hdeg fun v ↦ (hL v).ge

/-- If `1 ≤ k` and `G.maxDegree < k * (d + 1)` on finite `V`, `0 < G.improperListChromFunc d k`. -/
theorem improperListChromFunc_pos_of_maxDegree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k : ℕ} (hk : 1 ≤ k) (hdeg : G.maxDegree < k * (d + 1)) :
    0 < G.improperListChromFunc d k :=
  isImproperChoosable_iff_improperListChromFunc_pos.mp (isImproperChoosable_of_maxDegree_lt hk hdeg)

/-- **Lovász's defective coloring theorem (1966).** On finite `V`, `1 ≤ k` and
`G.maxDegree < k * (d + 1)` imply the existence of a `d`-improper `Fin k`-coloring of `G`. -/
theorem exists_isImproperColoring_of_maxDegree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k : ℕ} (hk : 1 ≤ k) (hdeg : G.maxDegree < k * (d + 1)) :
    ∃ c : V → Fin k, G.IsImproperColoring d c :=
  let ⟨c, _, hc⟩ := exists_isImproperListColoring_of_maxDegree_lt
    (L := fun _ : V ↦ (Finset.univ : Finset (Fin k))) hk hdeg fun _ ↦ by simp
  ⟨c, hc⟩

/-- On finite `V`, `1 ≤ k` and `G.maxDegree < k * (d + 1)` imply `0 < G.improperChromCount d k`. -/
theorem improperChromCount_pos_of_maxDegree_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d k : ℕ} (hk : 1 ≤ k) (hdeg : G.maxDegree < k * (d + 1)) : 0 < G.improperChromCount d k :=
  (improperListChromFunc_pos_of_maxDegree_lt hk hdeg).trans_le
    (G.improperListChromFunc_le_improperChromCount d k)

/-- When `k * (d + 1) < Fintype.card V`, `(⊤ : SimpleGraph V).improperChromCount d k = 0`. -/
theorem top_improperChromCount_eq_zero_of_mul_lt_card [Fintype V] {d k : ℕ}
    (hlt : k * (d + 1) < Fintype.card V) : (⊤ : SimpleGraph V).improperChromCount d k = 0 := by
  rw [improperChromCount_def]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨c, hc⟩ ↦ ?_⟩)
  rw [top_isImproperColoring_iff_card_fiber_le] at hc
  have hcard : Fintype.card V ≤ k * (d + 1) := calc
    Fintype.card V = ∑ a : Fin k, #(Finset.univ.filter fun v : V ↦ c v = a) := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise fun v _ ↦ Finset.mem_univ (c v)
    _ ≤ ∑ _a : Fin k, (d + 1) := Finset.sum_le_sum fun a _ ↦ hc a
    _ = k * (d + 1) := by simp
  omega

end ImproperListColoring

section ImproperObstructionHypergraph

variable {V α γ : Type*}

/-- The *star-obstruction hypergraph* `G.improperObstructionHypergraph d` ($G^{*, d}$): spanning
hypergraph on `Set.univ` whose hyperedges are finite `(d + 2)`-subsets `e ⊆ V` containing a center
`v ∈ e` adjacent in `G` to all `w ∈ e` with `w ≠ v`. -/
def improperObstructionHypergraph (G : SimpleGraph V) (d : ℕ) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e : Set V | e.Finite ∧ e.ncard = d + 2 ∧ ∃ v ∈ e, ∀ w ∈ e, w ≠ v → G.Adj v w}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Definitional expansion of `SimpleGraph.improperObstructionHypergraph`. -/
lemma improperObstructionHypergraph_def (G : SimpleGraph V) (d : ℕ) :
    G.improperObstructionHypergraph d =
      ⟨Set.univ, {e : Set V | e.Finite ∧ e.ncard = d + 2 ∧ ∃ v ∈ e, ∀ w ∈ e, w ≠ v → G.Adj v w},
        fun _ _ ↦ Set.subset_univ _⟩ := rfl

/-- The vertex set of `G.improperObstructionHypergraph d` is `Set.univ`. -/
@[simp] theorem improperObstructionHypergraph_vertexSet (G : SimpleGraph V) (d : ℕ) :
    V(G.improperObstructionHypergraph d) = Set.univ := rfl

/-- Explicit hyperedge set of `G.improperObstructionHypergraph d`. -/
theorem improperObstructionHypergraph_edgeSet (G : SimpleGraph V) (d : ℕ) :
    E(G.improperObstructionHypergraph d) =
      {e : Set V | e.Finite ∧ e.ncard = d + 2 ∧ ∃ v ∈ e, ∀ w ∈ e, w ≠ v → G.Adj v w} := rfl

/-- Membership characterization of hyperedges in `G.improperObstructionHypergraph d`: `e` is a
hyperedge iff `e` is finite of cardinality `d + 2` and contains a vertex adjacent in `G` to all
other vertices of `e`. -/
@[simp, grind =] theorem mem_improperObstructionHypergraph_edgeSet_iff {G : SimpleGraph V}
    {d : ℕ} {e : Set V} : e ∈ E(G.improperObstructionHypergraph d) ↔
      e.Finite ∧ e.ncard = d + 2 ∧ ∃ v ∈ e, ∀ w ∈ e, w ≠ v → G.Adj v w := Iff.rfl

/-- The order of `G.improperObstructionHypergraph d` equals `Nat.card V`. -/
@[simp] theorem improperObstructionHypergraph_order (G : SimpleGraph V) (d : ℕ) :
    (G.improperObstructionHypergraph d).order = Nat.card V := by
  rw [Hypergraph.order_def, improperObstructionHypergraph_vertexSet, Set.ncard_univ]

/-- The star-obstruction hypergraph of the edgeless graph `⊥` has empty hyperedge set. -/
@[simp] theorem bot_improperObstructionHypergraph_edgeSet (d : ℕ) :
    E((⊥ : SimpleGraph V).improperObstructionHypergraph d) = ∅ := by
  ext e; simp only [mem_improperObstructionHypergraph_edgeSet_iff, bot_adj, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hfin _ ⟨v, hv, hstar⟩
  obtain ⟨w, hw, hwv⟩ := (Set.ncard_pos hfin.sdiff).mp
    (by rw [Set.ncard_sdiff_singleton_of_mem hv]; omega)
  exact hstar w hw (Set.notMem_singleton_iff.mp hwv)

/-- `G.improperObstructionHypergraph d` is `(d + 2)`-uniform. -/
theorem isUniform_improperObstructionHypergraph (G : SimpleGraph V) (d : ℕ) :
    (G.improperObstructionHypergraph d).IsUniform (d + 2) :=
  (Hypergraph.isUniform_def _ _).mpr fun _ he ↦ ⟨he.1, he.2.1⟩

/-- Every hyperedge of `G.improperObstructionHypergraph d` is nonempty. -/
theorem hasNonemptyEdges_improperObstructionHypergraph (G : SimpleGraph V) (d : ℕ) :
    (G.improperObstructionHypergraph d).HasNonemptyEdges :=
  (G.isUniform_improperObstructionHypergraph d).hasNonemptyEdges (by omega)

/-- **Induced maximum-degree characterization.** For `s : Finset V`, `(s : Set V)` lies in
`E(G.improperObstructionHypergraph d)` iff `#s = d + 2` and `(G.induce ↑s).maxDegree = d + 1`. -/
theorem coe_mem_improperObstructionHypergraph_edgeSet_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {s : Finset V} : (s : Set V) ∈ E(G.improperObstructionHypergraph d) ↔
      #s = d + 2 ∧ (G.induce (s : Set V)).maxDegree = d + 1 := by
  classical
  let H := G.induce (s : Set V)
  have hcard : Fintype.card (s : Set V) = #s := Fintype.card_coe s
  have hdeg_iff : #s = d + 2 → ∀ u : (s : Set V),
      H.degree u = d + 1 ↔ ∀ w ∈ (s : Set V), w ≠ (u : V) → G.Adj (u : V) w := fun hs u ↦ by
    have hsub : H.neighborFinset u ⊆ Finset.univ.erase u := fun w hw ↦
      Finset.mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset u w).mp hw)).symm,
        Finset.mem_univ w⟩
    have herase : #(Finset.univ.erase u) = d + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard, hs]; omega
    rw [← H.card_neighborFinset_eq_degree u, ← herase]
    refine ⟨fun hce w hw hne ↦ ?_, fun hall ↦ ?_⟩
    · have heq := Finset.eq_of_subset_of_card_le hsub hce.ge
      have hmem : (⟨w, hw⟩ : (s : Set V)) ∈ Finset.univ.erase u :=
        Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mp hne, Finset.mem_univ _⟩
      exact induce_adj.mp ((H.mem_neighborFinset u ⟨w, hw⟩).mp (heq ▸ hmem))
    · refine congrArg Finset.card (Finset.Subset.antisymm hsub fun w hw ↦ ?_)
      exact (H.mem_neighborFinset u w).mpr (induce_adj.mpr
        (hall w.val w.property (Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hw).1)))
  rw [mem_improperObstructionHypergraph_edgeSet_iff, Set.ncard_coe_finset]
  refine ⟨fun ⟨_, hs, v, hv, hstar⟩ ↦ ⟨hs, le_antisymm
      (H.maxDegree_le_of_forall_degree_le (d + 1) fun u ↦ ?_)
      (((hdeg_iff hs ⟨v, hv⟩).mpr hstar) ▸ H.degree_le_maxDegree ⟨v, hv⟩)⟩,
    fun ⟨hs, hmax⟩ ↦ ?_⟩
  · have hlt := H.degree_lt_card_verts u; rw [hcard, hs] at hlt; omega
  · have : Nonempty (s : Set V) :=
      let ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #s); ⟨⟨v, hv⟩⟩
    obtain ⟨u, hu⟩ := H.exists_maximal_degree_vertex
    exact ⟨s.finite_toSet, hs, u.val, u.property, (hdeg_iff hs u).mp (hu.symm.trans hmax)⟩

/-- On finite `V`, `(G.improperObstructionHypergraph d).size` counts `(d + 2)`-subsets of `V`
inducing a subgraph of maximum degree `d + 1`. -/
theorem improperObstructionHypergraph_size [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) : (G.improperObstructionHypergraph d).size =
      #(Finset.univ.powersetCard (d + 2) |>.filter
        fun s : Finset V ↦ (G.induce (s : Set V)).maxDegree = d + 1) := by
  let F := Finset.univ.powersetCard (d + 2) |>.filter
    fun s : Finset V ↦ (G.induce (s : Set V)).maxDegree = d + 1
  have heq : E(G.improperObstructionHypergraph d) =
      (fun s : Finset V ↦ (s : Set V)) '' (F : Set (Finset V)) := by
    ext e; simp only [Set.mem_image, Finset.mem_coe, F, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    refine ⟨fun he ↦ ?_, fun ⟨s, hs, hse⟩ ↦
      hse ▸ coe_mem_improperObstructionHypergraph_edgeSet_iff.mpr hs⟩
    have hef : e.Finite := Set.toFinite e
    exact ⟨hef.toFinset, coe_mem_improperObstructionHypergraph_edgeSet_iff.mp
      ((Set.Finite.coe_toFinset hef).symm ▸ he), Set.Finite.coe_toFinset hef⟩
  rw [Hypergraph.size_def, heq, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset]

/-- **Unconditional improper–proper coloring equivalence.** On any (possibly infinite) `V` and `α`,
`G.IsImproperColoring d c ↔ (G.improperObstructionHypergraph d).IsProperColoring c`. -/
theorem isImproperColoring_iff_isProperColoring_improperObstructionHypergraph
    {G : SimpleGraph V} {d : ℕ} {c : V → α} :
    G.IsImproperColoring d c ↔ (G.improperObstructionHypergraph d).IsProperColoring c := by
  rw [isImproperColoring_def, Hypergraph.isProperColoring_def]
  refine ⟨fun hc e he ↦ ?_, fun hp v ↦ ?_⟩
  · rcases mem_improperObstructionHypergraph_edgeSet_iff.mp he with ⟨_, he_card, v, hv, hstar⟩
    by_contra! hmono
    have hsub : e \ {v} ⊆ G.monoNeighborSet c v :=
      fun w ⟨hw, hwv⟩ ↦ ⟨hstar w hw (Set.notMem_singleton_iff.mp hwv), hmono w hw v hv⟩
    have hle := (Set.ncard_le_ncard hsub (hc v).1).trans (hc v).2
    rw [Set.ncard_sdiff_singleton_of_mem hv, he_card] at hle; omega
  · by_contra hnot
    have hex : ∃ t ⊆ G.monoNeighborSet c v, t.Finite ∧ t.ncard = d + 1 := by
      by_cases hfin : (G.monoNeighborSet c v).Finite
      · have hgt : d + 1 ≤ #hfin.toFinset := by
          rw [← Set.ncard_eq_toFinset_card _ hfin]
          exact Nat.lt_iff_add_one_le.mp (not_le.mp fun hle ↦ hnot ⟨hfin, hle⟩)
        obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq hgt
        exact ⟨s, fun w hw ↦ hfin.mem_toFinset.mp (hs hw), s.finite_toSet,
          by rw [Set.ncard_coe_finset, hscard]⟩
      · exact Set.Infinite.exists_subset_ncard_eq hfin (d + 1)
    obtain ⟨t, ht_sub, ht_fin, ht_card⟩ := hex
    have hvt : v ∉ t := fun hv ↦ G.notMem_monoNeighborSet_self c v (ht_sub hv)
    obtain ⟨u, hu, w, hw, hne⟩ := hp (insert v t)
      ⟨ht_fin.insert v, by rw [Set.ncard_insert_of_notMem hvt ht_fin, ht_card], v,
        Set.mem_insert v t, fun w hw hwv ↦ (ht_sub (Set.mem_of_mem_insert_of_ne hw hwv)).1⟩
    have hcol : ∀ x ∈ insert v t, c x = c v :=
      fun _ hx ↦ hx.elim (fun h ↦ h ▸ rfl) fun h ↦ (ht_sub h).2
    exact hne ((hcol u hu).trans (hcol w hw).symm)

/-- `G.improperChromCount d k = (G.improperObstructionHypergraph d).chromaticCount k`. -/
theorem improperChromCount_eq_chromaticCount_improperObstructionHypergraph (G : SimpleGraph V)
    (d k : ℕ) :
    G.improperChromCount d k = (G.improperObstructionHypergraph d).chromaticCount k := by
  rw [improperChromCount_def,
    (G.improperObstructionHypergraph d).chromaticCount_eq_card_isProperColoring
      (G.improperObstructionHypergraph_vertexSet d) k]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
    isImproperColoring_iff_isProperColoring_improperObstructionHypergraph)

/-- When `E(G.improperObstructionHypergraph d) = ∅`, every vertex map is `d`-improper on `G`. -/
theorem isImproperColoring_of_improperObstructionHypergraph_empty
    {G : SimpleGraph V} {d : ℕ} (hE : E(G.improperObstructionHypergraph d) = ∅) (c : V → α) :
    G.IsImproperColoring d c := by
  rw [isImproperColoring_iff_isProperColoring_improperObstructionHypergraph,
    Hypergraph.isProperColoring_def, hE]; simp

/-- When `E(G.improperObstructionHypergraph d) = ∅` on finite `V`,
`G.improperListColoringCount d L = ∏ v : V, #(L v)`. -/
theorem improperListColoringCount_of_improperObstructionHypergraph_empty [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hE : E(G.improperObstructionHypergraph d) = ∅)
    (L : V → Finset γ) : G.improperListColoringCount d L = ∏ v : V, #(L v) :=
  improperListColoringCount_of_forall
    (isImproperColoring_of_improperObstructionHypergraph_empty hE) L

/-- When `E(G.improperObstructionHypergraph d) = ∅` on finite `V`,
`G.improperChromCount d k = k ^ Fintype.card V`. -/
theorem improperChromCount_of_improperObstructionHypergraph_empty [Fintype V] {G : SimpleGraph V}
    {d : ℕ} (hE : E(G.improperObstructionHypergraph d) = ∅) (k : ℕ) :
    G.improperChromCount d k = k ^ Fintype.card V :=
  improperChromCount_of_forall (isImproperColoring_of_improperObstructionHypergraph_empty hE)

/-- When `E(G.improperObstructionHypergraph d) = ∅` on finite `V`,
`G.improperListChromFunc d k = k ^ Fintype.card V`. -/
theorem improperListChromFunc_of_improperObstructionHypergraph_empty [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hE : E(G.improperObstructionHypergraph d) = ∅) (k : ℕ) :
    G.improperListChromFunc d k = k ^ Fintype.card V := by
  obtain ⟨L, hL, heq⟩ := G.exists_improperListColoringCount_eq_improperListChromFunc d k
  rw [← heq, improperListColoringCount_of_improperObstructionHypergraph_empty hE,
    Finset.prod_congr rfl fun v _ ↦ hL v, Finset.prod_const, Finset.card_univ]

/-- On finite `V`, `E(G.improperObstructionHypergraph d) = ∅ ↔ G.maxDegree ≤ d`. -/
theorem improperObstructionHypergraph_edgeSet_eq_empty_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} :
    E(G.improperObstructionHypergraph d) = ∅ ↔ G.maxDegree ≤ d := by
  classical
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun hemp ↦ G.maxDegree_le_of_forall_degree_le d fun v ↦ ?_, fun hdeg e he ↦ ?_⟩
  · by_contra! hgt
    obtain ⟨t, ht_sub, ht_card⟩ :=
      Finset.exists_subset_card_eq ((G.card_neighborFinset_eq_degree v).symm ▸ hgt)
    have hvt : v ∉ t := fun hv ↦ G.notMem_neighborFinset_self v (ht_sub hv)
    let s : Finset V := insert v t
    refine hemp (s : Set V) ⟨s.finite_toSet, ?_, v, by simp [s], fun w hw hwv ↦ ?_⟩
    · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hvt, ht_card]
    · exact (Finset.mem_insert.mp (Finset.mem_coe.mp hw)).elim (fun h ↦ (hwv h).elim)
        fun h ↦ (G.mem_neighborFinset v w).mp (ht_sub h)
  · rcases mem_improperObstructionHypergraph_edgeSet_iff.mp he with ⟨_, he_card, v, hv, hstar⟩
    have hle : (e \ {v}).ncard ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree v, ← Set.ncard_coe_finset, coe_neighborFinset]
      exact Set.ncard_le_ncard
        (fun w ⟨hw, hwv⟩ ↦ hstar w hw (Set.notMem_singleton_iff.mp hwv)) (Set.toFinite _)
    have hvd := (G.degree_le_maxDegree v).trans hdeg
    rw [Set.ncard_sdiff_singleton_of_mem hv, he_card] at hle; omega

/-- `e ∈ E(G.improperObstructionHypergraph 0) ↔ ∃ u v, G.Adj u v ∧ e = {u, v}`. -/
theorem mem_improperObstructionHypergraph_zero_iff {G : SimpleGraph V} {e : Set V} :
    e ∈ E(G.improperObstructionHypergraph 0) ↔ ∃ u v : V, G.Adj u v ∧ e = {u, v} := by
  rw [mem_improperObstructionHypergraph_edgeSet_iff]
  refine ⟨fun ⟨_, hcard, w, hw, hstar⟩ ↦ ?_, fun ⟨u, v, hadj, he⟩ ↦ ?_⟩
  · obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp hcard
    rcases hw with rfl | hwy
    · exact ⟨w, y, hstar y (by simp) hxy.symm, rfl⟩
    · rw [Set.mem_singleton_iff] at hwy; subst hwy
      exact ⟨x, w, (hstar x (by simp) hxy).symm, rfl⟩
  · subst he
    refine ⟨(Set.finite_singleton v).insert u, Set.ncard_pair hadj.ne, u, by simp, ?_⟩
    exact fun w hw hwu ↦ hw.elim (fun h ↦ (hwu h).elim)
      fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hadj

/-- On finite `V`, `G.improperObstructionHypergraph 0 = G.toUniformHypergraph.toHypergraph`. -/
theorem improperObstructionHypergraph_zero_eq_toUniformHypergraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.improperObstructionHypergraph 0 = G.toUniformHypergraph.toHypergraph := by
  ext x; · simp
  rw [mem_improperObstructionHypergraph_zero_iff, TauCeti.UniformHypergraph.toHypergraph_edgeSet]
  refine ⟨fun ⟨u, v, hadj, h⟩ ↦
      ⟨{u, v}, insert_mem_toUniformHypergraph_edges.mpr hadj, by simpa using h.symm⟩,
    fun ⟨f, hf, h⟩ ↦ ?_⟩
  obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp (G.toUniformHypergraph.edge_card f hf)
  exact ⟨u, v, insert_mem_toUniformHypergraph_edges.mp hf, by simpa using h.symm⟩

/-- Vertex reachability in `G.improperObstructionHypergraph 0` coincides with `G.Reachable`. -/
@[simp] theorem vertReachable_improperObstructionHypergraph_zero_iff {G : SimpleGraph V}
    {u v : V} : (G.improperObstructionHypergraph 0).VertReachable u v ↔ G.Reachable u v := by
  rw [Hypergraph.vertReachable_def, improperObstructionHypergraph_vertexSet,
    reachable_iff_reflTransGen]
  simp only [Set.mem_univ, true_and]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact .refl
    | @tail x y _ hadj ih =>
      obtain ⟨_, e, he, hx, hy⟩ := hadj
      obtain ⟨a, b, hab, rfl⟩ := mem_improperObstructionHypergraph_zero_iff.mp he
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact ih | exact ih.tail hab | exact ih.tail hab.symm
  · induction h with
    | refl => exact .refl
    | @tail x y _ hadj ih =>
      exact ih.tail ⟨hadj.ne, {x, y},
        mem_improperObstructionHypergraph_zero_iff.mpr ⟨x, y, hadj, rfl⟩, by simp, by simp⟩

/-- `(G.improperObstructionHypergraph 0).IsConnected ↔ G.Connected`. -/
@[simp] theorem isConnected_improperObstructionHypergraph_zero_iff {G : SimpleGraph V} :
    (G.improperObstructionHypergraph 0).IsConnected ↔ G.Connected := by
  rw [Hypergraph.isConnected_def, improperObstructionHypergraph_vertexSet, G.connected_iff]
  exact ⟨fun ⟨⟨v₀, _⟩, h⟩ ↦ ⟨fun u v ↦ vertReachable_improperObstructionHypergraph_zero_iff.mp
      (h (Set.mem_univ u) (Set.mem_univ v)), ⟨v₀⟩⟩,
    fun ⟨h, ⟨v₀⟩⟩ ↦ ⟨⟨v₀, Set.mem_univ v₀⟩,
      fun u _ v _ ↦ vertReachable_improperObstructionHypergraph_zero_iff.mpr (h u v)⟩⟩

end ImproperObstructionHypergraph

section Witnesses

private lemma improperChromCount_top_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (d k : ℕ) : (⊤ : SimpleGraph V).improperChromCount d k =
      #(Finset.univ.filter fun c : V → Fin k ↦
        ∀ a : Fin k, #(Finset.univ.filter fun v : V ↦ c v = a) ≤ d + 1) := by
  let S := Finset.univ.filter fun c : V → Fin k ↦
    ∀ a : Fin k, #(Finset.univ.filter fun v : V ↦ c v = a) ≤ d + 1
  have heq : {c : V → Fin k // (⊤ : SimpleGraph V).IsImproperColoring d c} ≃ {c // c ∈ S} :=
    Equiv.subtypeEquivRight fun c ↦ by rw [top_isImproperColoring_iff_card_fiber_le]; simp [S]
  rw [improperChromCount_def, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- On $K_3$ (`Fin 3`), `improperChromCount 0 2 = 0`. -/
theorem top_fin_three_improperChromCount_zero_two :
    (⊤ : SimpleGraph (Fin 3)).improperChromCount 0 2 = 0 :=
  top_improperChromCount_eq_zero_of_mul_lt_card (by decide)

/-- `E((⊤ : SimpleGraph (Fin 3)).improperObstructionHypergraph 1) = {Set.univ}`. -/
theorem improperObstructionHypergraph_top_fin_three_one_edgeSet :
    E((⊤ : SimpleGraph (Fin 3)).improperObstructionHypergraph 1) = {Set.univ} := by
  ext e; simp only [mem_improperObstructionHypergraph_edgeSet_iff, top_adj, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hcard, _⟩ ↦ Set.eq_of_subset_of_ncard_le (Set.subset_univ e)
      (by simp [hcard]) Set.finite_univ,
    fun h ↦ h ▸ ⟨Set.finite_univ, by simp, 0, Set.mem_univ 0, fun _ _ hne ↦ hne.symm⟩⟩

/-- `((⊤ : SimpleGraph (Fin 3)).improperObstructionHypergraph 1).size = 1`. -/
theorem improperObstructionHypergraph_top_fin_three_one_size :
    ((⊤ : SimpleGraph (Fin 3)).improperObstructionHypergraph 1).size = 1 := by
  rw [Hypergraph.size_def, improperObstructionHypergraph_top_fin_three_one_edgeSet,
    Set.ncard_singleton]

/-- On $K_3$ (`Fin 3`), `improperChromCount 1 2 = 6` ($2^3 - 2$ non-constant $2$-colorings). -/
theorem top_fin_three_improperChromCount_one_two :
    (⊤ : SimpleGraph (Fin 3)).improperChromCount 1 2 = 6 := by
  rw [improperChromCount_top_eq_card_filter]; decide

/-- On $K_4$ (`Fin 4`), `improperChromCount 0 3 = 0`. -/
theorem top_fin_four_improperChromCount_zero_three :
    (⊤ : SimpleGraph (Fin 4)).improperChromCount 0 3 = 0 :=
  top_improperChromCount_eq_zero_of_mul_lt_card (by decide)

/-- On $K_4$ (`Fin 4`), `improperChromCount 1 2 = 6` (balanced $(2, 2)$-partitions). -/
theorem top_fin_four_improperChromCount_one_two :
    (⊤ : SimpleGraph (Fin 4)).improperChromCount 1 2 = 6 := by
  rw [improperChromCount_top_eq_card_filter]; decide

/-- On $K_4$ (`Fin 4`), `0 < improperChromCount 2 2` by Lovász's bound `3 < 2 * (2 + 1)`. -/
theorem top_fin_four_improperChromCount_two_two_pos :
    0 < (⊤ : SimpleGraph (Fin 4)).improperChromCount 2 2 :=
  improperChromCount_pos_of_maxDegree_lt (by decide) (by rw [maxDegree_top]; decide)

/-- On $K_5$ (`Fin 5`), `improperChromCount 1 2 = 0` at `maxDegree = 4 = 2 * (1 + 1)`. -/
theorem top_fin_five_improperChromCount_one_two :
    (⊤ : SimpleGraph (Fin 5)).improperChromCount 1 2 = 0 :=
  top_improperChromCount_eq_zero_of_mul_lt_card (by decide)

/-- Negative choosability witness on `Fin 5`: $K_5$ is not $2$-choosable with defect $1$. -/
theorem not_isImproperChoosable_top_fin_five_one_two :
    ¬ (⊤ : SimpleGraph (Fin 5)).IsImproperChoosable 1 2 := by
  rw [isImproperChoosable_iff_improperListChromFunc_pos]
  have hle := (⊤ : SimpleGraph (Fin 5)).improperListChromFunc_le_improperChromCount 1 2
  rw [top_fin_five_improperChromCount_one_two] at hle; omega

/-- Positive choosability witness on `Fin 5`: $K_5$ is $2$-choosable with defect $2$. -/
theorem isImproperChoosable_top_fin_five_two_two :
    (⊤ : SimpleGraph (Fin 5)).IsImproperChoosable 2 2 :=
  isImproperChoosable_of_maxDegree_lt (by decide) (by rw [maxDegree_top]; decide)

/-- On $K_5$ (`Fin 5`), `0 < improperChromCount 2 2` by Lovász's bound `4 < 2 * (2 + 1)`. -/
theorem top_fin_five_improperChromCount_two_two_pos :
    0 < (⊤ : SimpleGraph (Fin 5)).improperChromCount 2 2 :=
  improperChromCount_pos_of_maxDegree_lt (by decide) (by rw [maxDegree_top]; decide)

/-- `[Nontrivial]` positive and negative witnesses on `Fin 3` at defect `d = 1`. -/
theorem exists_isImproperListColoring_and_not_fin_three :
    (∃ c : Fin 3 → Fin 2, (⊤ : SimpleGraph (Fin 3)).IsImproperListColoring 1 (fun _ ↦ {0, 1}) c) ∧
    ∃ c : Fin 3 → Fin 2, (∀ v : Fin 3, c v ∈ ({0, 1} : Finset (Fin 2))) ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsImproperColoring 1 c := by
  refine ⟨⟨fun i ↦ if i = 2 then 1 else 0, ?_⟩, ⟨fun _ ↦ 0, ?_⟩⟩ <;>
    simp only [isImproperListColoring_iff, top_isImproperColoring_iff_card_fiber_le] <;> decide

end Witnesses

end SimpleGraph
