module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows

/-!
# Uniform Hypergraph Ramsey Numbers and the Erdős–Rado Recurrence

This module develops finite $r$-uniform hypergraph Ramsey theory without requiring `DecidableEq`
or `Fintype` on host vertex types, establishes functoriality under embeddings, equivalences, and
color bijections, proves exact boundary, arity-$0$, and arity-$1$ pigeonhole formulas, bridges
arity $r = 2$ unconditionally to `SimpleGraph.IsEdgeRamsey` and `SimpleGraph.edgeRamseyNumber`,
and proves multicolor finiteness and the Erdős–Rado vertex-link step-down recurrence together with
exact $3$-uniform small Ramsey values.

## Main declarations

- `Finset.IsUniformMono`: monochromaticity of a finite vertex subset `S : Finset V` under an
  $r$-uniform hyperedge coloring `c : {e : Finset V // e.card = r} → κ`.
- `Finset.IsHypergraphRamsey`, `Finset.IsHypergraphRamsey₂`: multicolor and two-color $r$-uniform
  hypergraph Ramsey predicates on arbitrary host types `V`.
- `Finset.hypergraphRamsey`, `Finset.hypergraphRamsey₂`: multicolor and two-color $r$-uniform
  hypergraph Ramsey numbers realized as `sInf` over `Fin N`.
- `Finset.linkColoring`: vertex-link $r$-uniform coloring induced on `{u : V // u ≠ v}` by an
  $(r + 1)$-uniform coloring of `V`.
- `Finset.exists_isHypergraphRamsey`, `Finset.exists_isHypergraphRamsey₂`,
  `Finset.hypergraphRamsey_le_iff`, `Finset.hypergraphRamsey₂_le_iff`: finiteness and threshold
  characterizations of multicolor and two-color uniform hypergraph Ramsey numbers.
- `Finset.hypergraphRamsey_succ_le`, `Finset.hypergraphRamsey₂_succ_le`: multicolor and two-color
  Erdős–Rado vertex-link step-down recurrences.
- `Finset.hypergraphRamsey_eq_inf'_of_exists_lt`, `Finset.hypergraphRamsey_zero`,
  `Finset.hypergraphRamsey_one`: exact degenerate, arity-$0$, and arity-$1$ formulas.
- `Finset.isHypergraphRamsey_two_iff_isEdgeRamsey_top`,
  `Finset.hypergraphRamsey_two_eq_edgeRamseyNumber`,
  `Finset.hypergraphRamsey₂_two_eq_edgeRamseyNumber₂`: unconditional $r = 2$ equivalence with
  graph edge-Ramsey arrows and numbers.
-/

public section

namespace Finset

/-! ### 1. Uniform Monochromaticity and Hypergraph Ramsey Definitions -/

section Defs

/-- A finite subset `S : Finset V` is monochromatic of color `i : κ` under an `r`-uniform
hyperedge coloring `c : {e : Finset V // e.card = r} → κ` if every `r`-element subset `e ⊆ S`
has color `c ⟨e, he⟩ = i`. -/
def IsUniformMono {V κ : Type*} (r : ℕ) (c : {e : Finset V // e.card = r} → κ)
    (i : κ) (S : Finset V) : Prop :=
  ∀ (e : Finset V) (he : e.card = r), e ⊆ S → c ⟨e, he⟩ = i

/-- Definitional equality for `Finset.IsUniformMono`. -/
lemma isUniformMono_def {V κ : Type*} (r : ℕ) (c : {e : Finset V // e.card = r} → κ)
    (i : κ) (S : Finset V) :
    IsUniformMono r c i S = (∀ (e : Finset V) (he : e.card = r), e ⊆ S → c ⟨e, he⟩ = i) := by rfl

/-- Characterization of `Finset.IsUniformMono`: every `r`-element subset of `S` has color `i`. -/
@[simp, grind =]
lemma isUniformMono_iff {V κ : Type*} {r : ℕ} {c : {e : Finset V // e.card = r} → κ}
    {i : κ} {S : Finset V} :
    IsUniformMono r c i S ↔ ∀ (e : Finset V) (he : e.card = r), e ⊆ S → c ⟨e, he⟩ = i := by rfl

/-- Downward subset closure of `Finset.IsUniformMono`. -/
theorem IsUniformMono.subset {V κ : Type*} {r : ℕ} {c : {e : Finset V // e.card = r} → κ}
    {i : κ} {S T : Finset V} (hS : IsUniformMono r c i S) (hTS : T ⊆ S) :
    IsUniformMono r c i T :=
  fun e he heT ↦ hS e he (heT.trans hTS)

/-- Pullback of `Finset.IsUniformMono` along an injective embedding `f : V' ↪ V`: if `S.map f` is
monochromatic of color `i` under `c`, then `S` is monochromatic of color `i` under the pulled-back
coloring `fun e ↦ c ⟨e.1.map f, ...⟩`. -/
theorem IsUniformMono.map {V V' κ : Type*} {r : ℕ} {c : {e : Finset V // e.card = r} → κ}
    {i : κ} {S : Finset V'} (f : V' ↪ V) (hS : IsUniformMono r c i (S.map f)) :
    IsUniformMono r (fun e ↦ c ⟨e.val.map f, (card_map f).trans e.property⟩) i S :=
  fun e he heS ↦ hS (e.map f) ((card_map f).trans he) (map_subset_map.mpr heS)

/-- Pushforward of `Finset.IsUniformMono` along an injective embedding `f : V' ↪ V`: if `S` is
monochromatic of color `i` under the pulled-back coloring along `f`, then `S.map f` is
monochromatic of color `i` under `c`. -/
theorem IsUniformMono.of_map {V V' κ : Type*} {r : ℕ} {c : {e : Finset V // e.card = r} → κ}
    {i : κ} {S : Finset V'} (f : V' ↪ V)
    (hS : IsUniformMono r (fun e ↦ c ⟨e.val.map f, (card_map f).trans e.property⟩) i S) :
    IsUniformMono r c i (S.map f) := by
  classical
  intro e he heS
  let e' : Finset V' := S.filter (fun x ↦ f x ∈ e)
  have hmap : e'.map f = e := by
    ext y
    simp only [e', mem_map, mem_filter]
    refine ⟨fun ⟨x, ⟨_, hfx⟩, hy⟩ ↦ hy ▸ hfx, fun hye ↦ ?_⟩
    obtain ⟨x, hxS, rfl⟩ := mem_map.mp (heS hye)
    exact ⟨x, ⟨hxS, hye⟩, rfl⟩
  have hcard' : e'.card = r := by
    rw [← card_map f, hmap, he]
  have hci : c ⟨e'.map f, (card_map f).trans hcard'⟩ = i :=
    hS e' hcard' (filter_subset _ S)
  exact (congrArg c (Subtype.ext hmap.symm)).trans hci

/-- Equivalence between monochromaticity of `S.map f` under `c` and monochromaticity of `S` under
the pulled-back coloring along `f : V' ↪ V`. -/
theorem isUniformMono_map_iff {V V' κ : Type*} {r : ℕ} {c : {e : Finset V // e.card = r} → κ}
    {i : κ} {S : Finset V'} (f : V' ↪ V) :
    IsUniformMono r c i (S.map f) ↔
      IsUniformMono r (fun e ↦ c ⟨e.val.map f, (card_map f).trans e.property⟩) i S :=
  ⟨IsUniformMono.map f, IsUniformMono.of_map f⟩

/-- Any finite subset of cardinality strictly less than `r` is vacuously `r`-uniformly
monochromatic in every color. -/
theorem isUniformMono_of_card_lt {V κ : Type*} {r : ℕ} {c : {e : Finset V // e.card = r} → κ}
    {i : κ} {S : Finset V} (hS : S.card < r) : IsUniformMono r c i S :=
  fun _ he hsub ↦ absurd (he ▸ card_le_card hsub) (not_le_of_gt hS)

/-- For positive arity `0 < r`, the empty subset is `r`-uniformly monochromatic in every color. -/
theorem isUniformMono_empty {V κ : Type*} {r : ℕ} (hr : 0 < r)
    (c : {e : Finset V // e.card = r} → κ) (i : κ) :
    IsUniformMono r c i (∅ : Finset V) :=
  isUniformMono_of_card_lt (by simpa using hr)

/-- Multicolor `r`-uniform hypergraph Ramsey predicate: `V` arrows the target cardinalities
`k : κ → ℕ` in arity `r` if every `κ`-coloring of the `r`-element subsets of `V` admits a color
`i : κ` and an `i`-monochromatic subset `S : Finset V` of cardinality `k i`. -/
def IsHypergraphRamsey (r : ℕ) (V : Type*) {κ : Type*} (k : κ → ℕ) : Prop :=
  ∀ c : {e : Finset V // e.card = r} → κ,
    ∃ (i : κ) (S : Finset V), S.card = k i ∧ IsUniformMono r c i S

/-- Definitional equality for `Finset.IsHypergraphRamsey`. -/
lemma isHypergraphRamsey_def (r : ℕ) (V : Type*) {κ : Type*} (k : κ → ℕ) :
    IsHypergraphRamsey r V k =
      (∀ c : {e : Finset V // e.card = r} → κ,
        ∃ (i : κ) (S : Finset V), S.card = k i ∧ IsUniformMono r c i S) := by rfl

/-- Unfolding equivalence for `Finset.IsHypergraphRamsey`. -/
@[simp, grind =]
lemma isHypergraphRamsey_iff {r : ℕ} {V : Type*} {κ : Type*} {k : κ → ℕ} :
    IsHypergraphRamsey r V k ↔
      ∀ c : {e : Finset V // e.card = r} → κ,
        ∃ (i : κ) (S : Finset V), S.card = k i ∧ IsUniformMono r c i S := by rfl

/-- Two-color `r`-uniform hypergraph Ramsey predicate: every `Fin 2`-coloring of the `r`-element
subsets of `V` admits either a `0`-monochromatic subset of size `s` or a `1`-monochromatic subset
of size `t`. -/
def IsHypergraphRamsey₂ (r : ℕ) (V : Type*) (s t : ℕ) : Prop :=
  ∀ c : {e : Finset V // e.card = r} → Fin 2,
    (∃ S : Finset V, S.card = s ∧ IsUniformMono r c 0 S) ∨
    (∃ T : Finset V, T.card = t ∧ IsUniformMono r c 1 T)

/-- Definitional equality for `Finset.IsHypergraphRamsey₂`. -/
lemma isHypergraphRamsey₂_def (r : ℕ) (V : Type*) (s t : ℕ) :
    IsHypergraphRamsey₂ r V s t =
      (∀ c : {e : Finset V // e.card = r} → Fin 2,
        (∃ S : Finset V, S.card = s ∧ IsUniformMono r c 0 S) ∨
        (∃ T : Finset V, T.card = t ∧ IsUniformMono r c 1 T)) := by rfl

/-- Unfolding equivalence for `Finset.IsHypergraphRamsey₂`. -/
@[simp, grind =]
lemma isHypergraphRamsey₂_iff {r : ℕ} {V : Type*} {s t : ℕ} :
    IsHypergraphRamsey₂ r V s t ↔
      ∀ c : {e : Finset V // e.card = r} → Fin 2,
        (∃ S : Finset V, S.card = s ∧ IsUniformMono r c 0 S) ∨
        (∃ T : Finset V, T.card = t ∧ IsUniformMono r c 1 T) := by rfl

/-- Equivalence between `Finset.IsHypergraphRamsey` over `Fin 2` via `Fin.cases` and
`Finset.IsHypergraphRamsey₂`. -/
theorem isHypergraphRamsey_fin_two_iff {r : ℕ} {V : Type*} {s t : ℕ} :
    IsHypergraphRamsey r V (Fin.cases s (fun _ : Fin 1 ↦ t)) ↔
      IsHypergraphRamsey₂ r V s t := by
  rw [isHypergraphRamsey_iff, isHypergraphRamsey₂_iff]
  refine forall_congr' fun c ↦ ⟨?_, ?_⟩
  · rintro ⟨i, S, hS⟩
    refine Fin.cases (fun h ↦ Or.inl ⟨S, h⟩) (fun j h ↦ ?_) i hS
    rw [Subsingleton.elim j 0] at h
    exact Or.inr ⟨S, h⟩
  · rintro (⟨S, hS⟩ | ⟨T, hT⟩)
    exacts [⟨0, S, hS⟩, ⟨1, T, hT⟩]

/-- Multicolor `r`-uniform hypergraph Ramsey number of `k : κ → ℕ`, defined as the least `N : ℕ`
for which `Fin N` satisfies `IsHypergraphRamsey r (Fin N) k`. -/
noncomputable def hypergraphRamsey (r : ℕ) {κ : Type*} (k : κ → ℕ) : ℕ :=
  sInf {N : ℕ | IsHypergraphRamsey r (Fin N) k}

/-- Definitional equality for `Finset.hypergraphRamsey`. -/
lemma hypergraphRamsey_def (r : ℕ) {κ : Type*} (k : κ → ℕ) :
    hypergraphRamsey r k = sInf {N : ℕ | IsHypergraphRamsey r (Fin N) k} := by rfl

/-- Two-color `r`-uniform hypergraph Ramsey number `R^{(r)}(s, t)`, defined as the least `N : ℕ`
for which `Fin N` satisfies `IsHypergraphRamsey₂ r (Fin N) s t`. -/
noncomputable def hypergraphRamsey₂ (r s t : ℕ) : ℕ :=
  sInf {N : ℕ | IsHypergraphRamsey₂ r (Fin N) s t}

/-- Definitional equality for `Finset.hypergraphRamsey₂`. -/
lemma hypergraphRamsey₂_def (r s t : ℕ) :
    hypergraphRamsey₂ r s t = sInf {N : ℕ | IsHypergraphRamsey₂ r (Fin N) s t} := by rfl

end Defs

/-! ### 2. Functoriality and Unconditional Arity-2 Graph Bridge -/

section FunctorialityAndBridge

/-- Upward functoriality of `Finset.IsHypergraphRamsey` along an embedding `f : V ↪ V'`. -/
theorem IsHypergraphRamsey.of_embedding {r : ℕ} {V V' κ : Type*} {k : κ → ℕ}
    (f : V ↪ V') (h : IsHypergraphRamsey r V k) : IsHypergraphRamsey r V' k := by
  rw [isHypergraphRamsey_iff] at h ⊢
  intro c
  obtain ⟨i, S, hScard, hSmono⟩ := h (fun e ↦ c ⟨e.val.map f, (card_map f).trans e.property⟩)
  exact ⟨i, S.map f, (card_map f).trans hScard, hSmono.of_map f⟩

/-- Upward functoriality of `Finset.IsHypergraphRamsey₂` along an embedding `f : V ↪ V'`. -/
theorem IsHypergraphRamsey₂.of_embedding {r s t : ℕ} {V V' : Type*}
    (f : V ↪ V') (h : IsHypergraphRamsey₂ r V s t) : IsHypergraphRamsey₂ r V' s t := by
  rw [← isHypergraphRamsey_fin_two_iff] at h ⊢
  exact h.of_embedding f

/-- Invariance of `Finset.IsHypergraphRamsey` under bijections of the host vertex type. -/
theorem Equiv.isHypergraphRamsey_iff {r : ℕ} {V V' κ : Type*} {k : κ → ℕ}
    (e : V ≃ V') : IsHypergraphRamsey r V k ↔ IsHypergraphRamsey r V' k :=
  ⟨IsHypergraphRamsey.of_embedding e.toEmbedding,
    IsHypergraphRamsey.of_embedding e.symm.toEmbedding⟩

/-- Invariance of `Finset.IsHypergraphRamsey₂` under bijections of the host vertex type. -/
theorem Equiv.isHypergraphRamsey₂_iff {r s t : ℕ} {V V' : Type*}
    (e : V ≃ V') : IsHypergraphRamsey₂ r V s t ↔ IsHypergraphRamsey₂ r V' s t :=
  ⟨IsHypergraphRamsey₂.of_embedding e.toEmbedding,
    IsHypergraphRamsey₂.of_embedding e.symm.toEmbedding⟩

/-- Invariance of `Finset.IsHypergraphRamsey` under reindexing the color type along `σ : κ' ≃ κ`. -/
theorem isHypergraphRamsey_comp_equiv {r : ℕ} {V κ κ' : Type*} {k : κ → ℕ} (σ : κ' ≃ κ) :
    IsHypergraphRamsey r V (k ∘ σ) ↔ IsHypergraphRamsey r V k := by
  rw [isHypergraphRamsey_iff, isHypergraphRamsey_iff]
  refine ⟨fun h c ↦ ?_, fun h c' ↦ ?_⟩
  · obtain ⟨j, S, hScard, hSmono⟩ := h (σ.symm ∘ c)
    refine ⟨σ j, S, hScard, fun e he heS ↦ ?_⟩
    simpa using congrArg σ (hSmono e he heS)
  · obtain ⟨i, S, hScard, hSmono⟩ := h (σ ∘ c')
    refine ⟨σ.symm i, S, by simpa using hScard, fun e he heS ↦ ?_⟩
    simpa using congrArg σ.symm (hSmono e he heS)

/-- Downward monotonicity of `Finset.IsHypergraphRamsey` in the target sizes: if `k' i ≤ k i`
for all `i`, then `IsHypergraphRamsey r V k` implies `IsHypergraphRamsey r V k'`. -/
theorem IsHypergraphRamsey.mono {r : ℕ} {V κ : Type*} {k k' : κ → ℕ}
    (h : IsHypergraphRamsey r V k) (hle : ∀ i, k' i ≤ k i) : IsHypergraphRamsey r V k' := by
  rw [isHypergraphRamsey_iff] at h ⊢
  intro c
  obtain ⟨i, S, hScard, hSmono⟩ := h c
  obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq ((hle i).trans_eq hScard.symm)
  exact ⟨i, T, hTcard, hSmono.subset hTS⟩

/-- Downward monotonicity of `Finset.IsHypergraphRamsey₂` in both target sizes. -/
theorem IsHypergraphRamsey₂.mono {r s s' t t' : ℕ} {V : Type*}
    (h : IsHypergraphRamsey₂ r V s t) (hs : s' ≤ s) (ht : t' ≤ t) :
    IsHypergraphRamsey₂ r V s' t' := by
  rw [← isHypergraphRamsey_fin_two_iff] at h ⊢
  exact h.mono (Fin.cases hs (fun _ ↦ ht))

/-- Symmetry of `Finset.IsHypergraphRamsey₂` under swapping the two target cardinalities. -/
theorem IsHypergraphRamsey₂.symm {r s t : ℕ} {V : Type*}
    (h : IsHypergraphRamsey₂ r V s t) : IsHypergraphRamsey₂ r V t s := by
  rw [isHypergraphRamsey₂_iff] at h ⊢
  intro c
  let σ : Fin 2 ≃ Fin 2 := _root_.Equiv.swap 0 1
  rcases h (σ ∘ c) with ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · refine Or.inr ⟨S, hScard, fun e he heS ↦ ?_⟩
    simpa [σ] using congrArg σ (hSmono e he heS)
  · refine Or.inl ⟨T, hTcard, fun e he heT ↦ ?_⟩
    simpa [σ] using congrArg σ (hTmono e he heT)

private def pairFinset {V : Type*} (x y : V) (hxy : x ≠ y) : {e : Finset V // e.card = 2} :=
  ⟨cons x {y} (by rw [mem_singleton]; exact hxy), by simp⟩

private lemma pairFinset_symm {V : Type*} (x y : V) (hxy : x ≠ y) :
    pairFinset y x hxy.symm = pairFinset x y hxy := by
  ext z
  simp [pairFinset, or_comm]

private lemma sym2_eq_of_pair_eq {V : Type*} [DecidableEq V] {u v x y : V}
    (hxy : x ≠ y) (heq : ({u, v} : Finset V) = {x, y}) : s(u, v) = s(x, y) := by
  have hx : x ∈ ({u, v} : Finset V) := by rw [heq]; simp
  have hy : y ∈ ({u, v} : Finset V) := by rw [heq]; simp
  simp only [mem_insert, mem_singleton] at hx hy
  rw [Sym2.eq_iff]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hxy rfl).elim

/-- Unconditional equivalence at arity `r = 2` between `Finset.IsHypergraphRamsey` and
`SimpleGraph.IsEdgeRamsey` on the complete graph `⊤ : SimpleGraph V` for complete target graphs. -/
theorem isHypergraphRamsey_two_iff_isEdgeRamsey_top {V κ : Type*} {k : κ → ℕ} :
    IsHypergraphRamsey 2 V k ↔
      (⊤ : SimpleGraph V).IsEdgeRamsey (fun i ↦ (⊤ : SimpleGraph (Fin (k i)))) := by
  rw [isHypergraphRamsey_iff, SimpleGraph.isEdgeRamsey_iff]
  refine ⟨fun hR C ↦ ?_, fun hE c ↦ ?_⟩
  · classical
    let c : {e : Finset V // e.card = 2} → κ := fun e ↦
      let h := card_eq_two.mp e.property
      C ⟨s(h.choose, h.choose_spec.choose), by simpa using h.choose_spec.choose_spec.1⟩
    obtain ⟨i, S, hScard, hSmono⟩ := hR c
    refine ⟨i, ?_⟩
    have hcl : (C.labelGraph i).IsNClique (k i) S := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨fun u hu v hv huv ↦ ?_, hScard⟩
      rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
      refine ⟨by simpa using huv, ?_⟩
      have he : ({u, v} : Finset V).card = 2 := card_pair huv
      have hsub : ({u, v} : Finset V) ⊆ S :=
        insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩
      have hci : c ⟨{u, v}, he⟩ = i := hSmono {u, v} he hsub
      have h2 := (card_eq_two.mp he).choose_spec.choose_spec
      have hsym := sym2_eq_of_pair_eq h2.1 h2.2
      exact (congrArg C (Subtype.ext hsym)).trans hci
    exact (SimpleGraph.not_cliqueFree_iff_top_isContained (k i)).mp hcl.not_cliqueFree
  · let C : (⊤ : SimpleGraph V).EdgeLabeling κ :=
      SimpleGraph.EdgeLabeling.mk (fun x y hxy ↦ c (pairFinset x y (by simpa using hxy)))
        (fun x y hxy ↦ congrArg c (pairFinset_symm x y (by simpa using hxy)))
    obtain ⟨i, ⟨g⟩⟩ := hE C
    classical
    let S : Finset V := univ.map ⟨g, g.injective⟩
    refine ⟨i, S, by simp [S], fun e he hsub ↦ ?_⟩
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he
    obtain ⟨a, -, ha⟩ := mem_map.mp (hsub (mem_insert_self u {v}))
    obtain ⟨b, -, hb⟩ := mem_map.mp (hsub (mem_insert_of_mem (mem_singleton_self v)))
    dsimp only [Function.Embedding.coeFn_mk] at ha hb
    subst ha; subst hb
    have hab : a ≠ b := fun h ↦ huv (congrArg g h)
    have hadj : (C.labelGraph i).Adj (g a) (g b) := g.toHom.map_adj (by simpa using hab)
    obtain ⟨_, hC⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj (g a) (g b)).mp hadj
    rw [SimpleGraph.EdgeLabeling.get_mk] at hC
    exact (congrArg c (by ext z; simp [pairFinset])).trans hC

/-- Unconditional equivalence at arity `r = 2` between `Finset.IsHypergraphRamsey₂` and
`SimpleGraph.IsEdgeRamsey₂` on the complete graph `⊤ : SimpleGraph V`. -/
theorem isHypergraphRamsey₂_two_iff_isEdgeRamsey₂_top {V : Type*} {s t : ℕ} :
    IsHypergraphRamsey₂ 2 V s t ↔
      (⊤ : SimpleGraph V).IsEdgeRamsey₂
        (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) := by
  rw [← isHypergraphRamsey_fin_two_iff, isHypergraphRamsey_two_iff_isEdgeRamsey_top,
    ← SimpleGraph.isEdgeRamsey_fin_two_iff]
  refine ⟨fun h ↦ h.mono_target fun i ↦ ?_, fun h ↦ h.mono_target fun i ↦ ?_⟩
  · refine Fin.cases SimpleGraph.Iso.refl.isContained (fun j ↦ ?_) i
    rw [Subsingleton.elim j 0]; exact SimpleGraph.Iso.refl.isContained
  · refine Fin.cases SimpleGraph.Iso.refl.isContained (fun j ↦ ?_) i
    rw [Subsingleton.elim j 0]; exact SimpleGraph.Iso.refl.isContained

/-- Unconditional identity `hypergraphRamsey 2 k = SimpleGraph.edgeRamseyNumber ...` for arbitrary
index types `κ` and target functions `k : κ → ℕ`. -/
theorem hypergraphRamsey_two_eq_edgeRamseyNumber {κ : Type*} (k : κ → ℕ) :
    hypergraphRamsey 2 k =
      SimpleGraph.edgeRamseyNumber (fun i ↦ (⊤ : SimpleGraph (Fin (k i)))) := by
  rw [hypergraphRamsey_def, SimpleGraph.edgeRamseyNumber_def]
  congr 1
  ext N
  exact isHypergraphRamsey_two_iff_isEdgeRamsey_top

/-- Unconditional identity `hypergraphRamsey₂ 2 s t = SimpleGraph.edgeRamseyNumber₂ ...`. -/
theorem hypergraphRamsey₂_two_eq_edgeRamseyNumber₂ (s t : ℕ) :
    hypergraphRamsey₂ 2 s t =
      SimpleGraph.edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) := by
  rw [hypergraphRamsey₂_def, SimpleGraph.edgeRamseyNumber₂_def]
  congr 1
  ext N
  exact isHypergraphRamsey₂_two_iff_isEdgeRamsey₂_top

end FunctorialityAndBridge

/-! ### 3. Vertex-Link Coloring, Multicolor Finiteness, and Erdős–Rado Recurrence -/

section ErdosRado

/-- The vertex-link `r`-uniform coloring induced on `{u : V // u ≠ v}` by an `(r + 1)`-uniform
coloring `c` on `V`, assigning to each `r`-subset `f` of `{u : V // u ≠ v}` the color of
`(f.map (.subtype _)).cons v _`. Requires neither `DecidableEq V` nor `Fintype V`. -/
def linkColoring {V κ : Type*} {r : ℕ} (v : V) (c : {e : Finset V // e.card = r + 1} → κ) :
    {f : Finset {u : V // u ≠ v} // f.card = r} → κ :=
  fun f ↦
    c ⟨(f.val.map (.subtype _)).cons v (by
        intro hv
        obtain ⟨u, -, huv⟩ := mem_map.mp hv
        exact u.property huv),
      by rw [card_cons, card_map, f.property]⟩

/-- Definitional equality for `Finset.linkColoring`. -/
lemma linkColoring_def {V κ : Type*} {r : ℕ} (v : V)
    (c : {e : Finset V // e.card = r + 1} → κ) :
    linkColoring v c = fun f ↦
      c ⟨(f.val.map (.subtype _)).cons v (by
          intro hv
          obtain ⟨u, -, huv⟩ := mem_map.mp hv
          exact u.property huv),
        by rw [card_cons, card_map, f.property]⟩ := by rfl

/-- Evaluation of `Finset.linkColoring v c` on an `r`-element subset `f` of `{u : V // u ≠ v}`. -/
@[simp, grind =]
lemma linkColoring_apply {V κ : Type*} {r : ℕ} (v : V)
    (c : {e : Finset V // e.card = r + 1} → κ)
    (f : Finset {u : V // u ≠ v}) (hf : f.card = r) (hv : v ∉ f.map (.subtype _))
    (hcard : ((f.map (.subtype _)).cons v hv).card = r + 1) :
    linkColoring v c ⟨f, hf⟩ = c ⟨(f.map (.subtype _)).cons v hv, hcard⟩ := by rfl

/-- Vertex-link monochromaticity augmentation: if `A` is `r`-uniform monochromatic of color `i`
under `Finset.linkColoring v c`, `T ⊆ A.map (.subtype _)`, and `T` is `(r + 1)`-uniform
monochromatic of color `i` under `c`, then `T.cons v hv` is `(r + 1)`-uniform monochromatic of
color `i` under `c`. -/
theorem IsUniformMono.cons_of_linkColoring {V κ : Type*} {r : ℕ} {v : V}
    {c : {e : Finset V // e.card = r + 1} → κ} {i : κ}
    {A : Finset {u : V // u ≠ v}} {T : Finset V}
    (hmono : IsUniformMono r (linkColoring v c) i A)
    (hTA : T ⊆ A.map (.subtype _))
    (hTmono : IsUniformMono (r + 1) c i T)
    (hv : v ∉ T) :
    IsUniformMono (r + 1) c i (T.cons v hv) := by
  classical
  intro e he hsub
  by_cases hve : v ∈ e
  · have herase_card : (e.erase v).card = r := by
      have h1 := card_erase_add_one hve
      omega
    have herase_subT : e.erase v ⊆ T := by
      intro x hx
      obtain ⟨hxne, hxe⟩ := mem_erase.mp hx
      rcases mem_cons.mp (hsub hxe) with rfl | hxT
      · exact (hxne rfl).elim
      · exact hxT
    have herase_subA : e.erase v ⊆ A.map (.subtype _) := herase_subT.trans hTA
    let f : Finset {u : V // u ≠ v} := A.filter (fun u ↦ u.val ∈ e.erase v)
    have hfmap : f.map (.subtype _) = e.erase v := by
      ext x
      simp only [f, mem_map, mem_filter, Function.Embedding.coe_subtype, Subtype.exists]
      refine ⟨fun ⟨u, _, ⟨_, hue'⟩, hux⟩ ↦ hux ▸ hue', fun hxe' ↦ ?_⟩
      obtain ⟨u, huA, rfl⟩ := mem_map.mp (herase_subA hxe')
      exact ⟨u.val, u.property, ⟨huA, hxe'⟩, rfl⟩
    have hfcard : f.card = r := by
      rw [← card_map (.subtype _), hfmap, herase_card]
    have hlink := hmono f hfcard (filter_subset _ A)
    have hve' : v ∉ f.map (.subtype _) := by
      rw [hfmap]; exact notMem_erase v e
    have hcons : (f.map (.subtype _)).cons v hve' = e := by
      rw [cons_eq_insert, hfmap, insert_erase hve]
    rw [linkColoring_apply v c f hfcard hve' (by rw [hcons, he])] at hlink
    exact (congrArg c (Subtype.ext hcons.symm)).trans hlink
  · refine hTmono e he (fun x hx ↦ ?_)
    rcases mem_cons.mp (hsub hx) with rfl | hxT
    · exact (hve hx).elim
    · exact hxT

/-- Vertex-link step-down arrowing principle: if for some pivot `v : V` the complement
`{u : V // u ≠ v}` arrows `M : κ → ℕ` in arity `r`, where each `Fin (M i)` arrows
`Function.update k i (k i - 1)` in arity `r + 1`, and `1 ≤ k i` for every `i`, then `V` arrows `k`
in arity `r + 1`. -/
theorem isHypergraphRamsey_succ_of_link {r : ℕ} {V κ : Type*} [DecidableEq κ]
    {k M : κ → ℕ} (v : V) (hk : ∀ i, 1 ≤ k i)
    (hlink : IsHypergraphRamsey r {u : V // u ≠ v} M)
    (hstep : ∀ i, IsHypergraphRamsey (r + 1) (Fin (M i)) (Function.update k i (k i - 1))) :
    IsHypergraphRamsey (r + 1) V k := by
  rw [isHypergraphRamsey_iff]
  intro c
  obtain ⟨i, A, hAcard, hAmono⟩ := isHypergraphRamsey_iff.mp hlink (linkColoring v c)
  classical
  let eA : Fin (M i) ≃ A := (Fintype.equivFinOfCardEq (by simp [hAcard])).symm
  have hMi : IsHypergraphRamsey (r + 1) A (Function.update k i (k i - 1)) :=
    (Equiv.isHypergraphRamsey_iff eA).mp (hstep i)
  have hV : IsHypergraphRamsey (r + 1) {x : V // x ∈ A.map (.subtype _)}
      (Function.update k i (k i - 1)) := by
    refine IsHypergraphRamsey.of_embedding
      ⟨fun u ↦ ⟨u.val.val, mem_map.mpr ⟨u.val, u.property, rfl⟩⟩, fun a b hab ↦ ?_⟩ hMi
    exact Subtype.ext (Subtype.ext (Subtype.mk.inj hab))
  obtain ⟨j, B, hBcard, hBmono⟩ := isHypergraphRamsey_iff.mp hV
    (fun e ↦ c ⟨e.val.map (.subtype _), (card_map _).trans e.property⟩)
  let T : Finset V := B.map (.subtype _)
  have hTsub : T ⊆ A.map (.subtype _) := by
    intro x hx
    obtain ⟨u, -, rfl⟩ := mem_map.mp hx
    exact u.property
  have hTmono : IsUniformMono (r + 1) c j T := hBmono.of_map (.subtype _)
  have hTcard : T.card = Function.update k i (k i - 1) j := (card_map _).trans hBcard
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self] at hTcard
    have hvT : v ∉ T := by
      intro hv
      obtain ⟨u, -, huv⟩ := mem_map.mp (hTsub hv)
      exact u.property huv
    refine ⟨j, T.cons v hvT, ?_, hAmono.cons_of_linkColoring hTsub hTmono hvT⟩
    rw [card_cons, hTcard]
    exact Nat.sub_add_cancel (hk j)
  · rw [Function.update_of_ne hji] at hTcard
    exact ⟨j, T, hTcard, hTmono⟩

/-- Degenerate boundary arrowing: if `k i < r` and `k i ≤ N`, then `Fin N` arrows `k` in arity
`r` because any `k i`-element subset contains no `r`-element subsets. -/
theorem isHypergraphRamsey_of_lt {r N : ℕ} {κ : Type*} {k : κ → ℕ} {i : κ}
    (hlt : k i < r) (hle : k i ≤ N) : IsHypergraphRamsey r (Fin N) k := by
  rw [isHypergraphRamsey_iff]
  intro c
  obtain ⟨S, -, hScard⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N)))
    (by simpa using hle)
  exact ⟨i, S, hScard, isUniformMono_of_card_lt (hScard.trans_lt hlt)⟩

/-- Arity-`0` arrowing criterion: `Fin N` arrows `k` in arity `0` if and only if `k i ≤ N` for
every color `i : κ`. -/
theorem isHypergraphRamsey_zero_iff {N : ℕ} {κ : Type*} {k : κ → ℕ} :
    IsHypergraphRamsey 0 (Fin N) k ↔ ∀ i, k i ≤ N := by
  rw [isHypergraphRamsey_iff]
  refine ⟨fun h i ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨j, S, hScard, hSmono⟩ := h (fun _ ↦ i)
    obtain rfl : i = j := hSmono ∅ card_empty (empty_subset S)
    simpa [← hScard] using card_le_univ S
  · let i := c ⟨∅, card_empty⟩
    obtain ⟨S, -, hScard⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N)))
      (by simpa using h i)
    refine ⟨i, S, hScard, fun e he _ ↦ ?_⟩
    obtain rfl : e = ∅ := card_eq_zero.mp he
    rfl

private def finComplZeroEquiv (L : ℕ) : {u : Fin (L + 1) // u ≠ 0} ≃ Fin L where
  toFun u := u.val.pred u.property
  invFun x := ⟨x.succ, Fin.succ_ne_zero x⟩
  left_inv u := Subtype.ext (Fin.succ_pred u.val u.property)
  right_inv x := Fin.pred_succ x

private lemma exists_isHypergraphRamsey_aux :
    ∀ (r : ℕ) {κ : Type*} [Finite κ] (k : κ → ℕ),
      ∃ N : ℕ, IsHypergraphRamsey r (Fin N) k
  | 0, κ, _, k => by
    cases nonempty_fintype κ
    exact ⟨univ.sup k, isHypergraphRamsey_zero_iff.mpr fun i ↦ le_sup (mem_univ i)⟩
  | r + 1, κ, _, k => by
    classical
    cases isEmpty_or_nonempty κ
    · refine ⟨r + 1, isHypergraphRamsey_iff.mpr fun c ↦ ?_⟩
      exact (IsEmpty.false (c ⟨univ, by simp⟩)).elim
    · cases nonempty_fintype κ
      suffices hmain : ∀ (S : ℕ) (k : κ → ℕ), ∑ i : κ, (k i - r) = S →
          ∃ N : ℕ, IsHypergraphRamsey (r + 1) (Fin N) k from
        hmain (∑ i : κ, (k i - r)) k rfl
      intro S
      induction S using Nat.strong_induction_on with
      | ind S ih =>
        intro k hS
        by_cases hex : ∃ i : κ, k i < r + 1
        · obtain ⟨i, hi⟩ := hex
          exact ⟨k i, isHypergraphRamsey_of_lt hi le_rfl⟩
        · push Not at hex
          have hstep : ∀ i : κ, ∃ M : ℕ,
              IsHypergraphRamsey (r + 1) (Fin M) (Function.update k i (k i - 1)) := by
            intro i
            have hlt : ∑ j : κ, (Function.update k i (k i - 1) j - r) < S := by
              rw [← hS]
              refine sum_lt_sum (fun j _ ↦ ?_) ⟨i, mem_univ i, ?_⟩
              · by_cases hji : j = i
                · subst hji; rw [Function.update_self]; omega
                · rw [Function.update_of_ne hji]
              · rw [Function.update_self]
                have hki := hex i
                omega
            exact ih _ hlt _ rfl
          choose M hM using hstep
          obtain ⟨L, hL⟩ := exists_isHypergraphRamsey_aux r M
          refine ⟨L + 1, ?_⟩
          exact isHypergraphRamsey_succ_of_link (0 : Fin (L + 1))
            (fun i ↦ by have := hex i; omega)
            ((Equiv.isHypergraphRamsey_iff (finComplZeroEquiv L).symm).mp hL) hM

/-- Multicolor uniform hypergraph Ramsey theorem: for every arity `r : ℕ`, finite color type `κ`,
and target family `k : κ → ℕ`, there exists `N : ℕ` such that `Fin N` arrows `k` in arity `r`. -/
theorem exists_isHypergraphRamsey (r : ℕ) {κ : Type*} [Finite κ] (k : κ → ℕ) :
    ∃ N : ℕ, IsHypergraphRamsey r (Fin N) k :=
  exists_isHypergraphRamsey_aux r k

/-- Two-color uniform hypergraph Ramsey theorem: for all `r s t : ℕ`, there exists `N : ℕ` such
that `IsHypergraphRamsey₂ r (Fin N) s t` holds. -/
theorem exists_isHypergraphRamsey₂ (r s t : ℕ) :
    ∃ N : ℕ, IsHypergraphRamsey₂ r (Fin N) s t := by
  obtain ⟨N, hN⟩ := exists_isHypergraphRamsey r (Fin.cases s (fun _ : Fin 1 ↦ t))
  exact ⟨N, isHypergraphRamsey_fin_two_iff.mp hN⟩

/-- Attainment of the multicolor uniform hypergraph Ramsey number on
`Fin (hypergraphRamsey r k)`. -/
theorem isHypergraphRamsey_hypergraphRamsey (r : ℕ) {κ : Type*} [Finite κ] (k : κ → ℕ) :
    IsHypergraphRamsey r (Fin (hypergraphRamsey r k)) k := by
  rw [hypergraphRamsey_def]
  exact Nat.sInf_mem (s := {N : ℕ | IsHypergraphRamsey r (Fin N) k})
    (exists_isHypergraphRamsey r k)

/-- Attainment of the two-color uniform hypergraph Ramsey number on
`Fin (hypergraphRamsey₂ r s t)`. -/
theorem isHypergraphRamsey₂_hypergraphRamsey₂ (r s t : ℕ) :
    IsHypergraphRamsey₂ r (Fin (hypergraphRamsey₂ r s t)) s t := by
  rw [hypergraphRamsey₂_def]
  exact Nat.sInf_mem (s := {N : ℕ | IsHypergraphRamsey₂ r (Fin N) s t})
    (exists_isHypergraphRamsey₂ r s t)

/-- Threshold characterization of `Finset.hypergraphRamsey`: for finite `κ`,
`hypergraphRamsey r k ≤ N` if and only if `IsHypergraphRamsey r (Fin N) k`. -/
@[simp, grind =]
theorem hypergraphRamsey_le_iff {r N : ℕ} {κ : Type*} [Finite κ] {k : κ → ℕ} :
    hypergraphRamsey r k ≤ N ↔ IsHypergraphRamsey r (Fin N) k := by
  refine ⟨fun hle ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  exact IsHypergraphRamsey.of_embedding (Fin.castLEEmb hle)
    (isHypergraphRamsey_hypergraphRamsey r k)

/-- Threshold characterization of `Finset.hypergraphRamsey₂`:
`hypergraphRamsey₂ r s t ≤ N` if and only if `IsHypergraphRamsey₂ r (Fin N) s t`. -/
@[simp, grind =]
theorem hypergraphRamsey₂_le_iff {r s t N : ℕ} :
    hypergraphRamsey₂ r s t ≤ N ↔ IsHypergraphRamsey₂ r (Fin N) s t := by
  refine ⟨fun hle ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  exact IsHypergraphRamsey₂.of_embedding (Fin.castLEEmb hle)
    (isHypergraphRamsey₂_hypergraphRamsey₂ r s t)

/-- Consistency between `Finset.hypergraphRamsey` over `Fin 2` via `Fin.cases` and
`Finset.hypergraphRamsey₂`. -/
theorem hypergraphRamsey_fin_two (r s t : ℕ) :
    hypergraphRamsey r (Fin.cases s (fun _ : Fin 1 ↦ t)) = hypergraphRamsey₂ r s t := by
  apply le_antisymm
  · rw [hypergraphRamsey_le_iff, isHypergraphRamsey_fin_two_iff]
    exact isHypergraphRamsey₂_hypergraphRamsey₂ r s t
  · rw [hypergraphRamsey₂_le_iff, ← isHypergraphRamsey_fin_two_iff]
    exact isHypergraphRamsey_hypergraphRamsey r _

/-- Symmetry of the two-color uniform hypergraph Ramsey number `Finset.hypergraphRamsey₂`. -/
theorem hypergraphRamsey₂_comm (r s t : ℕ) :
    hypergraphRamsey₂ r s t = hypergraphRamsey₂ r t s := by
  apply le_antisymm
  · exact hypergraphRamsey₂_le_iff.mpr (isHypergraphRamsey₂_hypergraphRamsey₂ r t s).symm
  · exact hypergraphRamsey₂_le_iff.mpr (isHypergraphRamsey₂_hypergraphRamsey₂ r s t).symm

/-- Monotonicity of `Finset.hypergraphRamsey` in the target function `k`. -/
theorem hypergraphRamsey_mono {r : ℕ} {κ : Type*} [Finite κ] {k k' : κ → ℕ}
    (h : ∀ i, k i ≤ k' i) :
    hypergraphRamsey r k ≤ hypergraphRamsey r k' :=
  hypergraphRamsey_le_iff.mpr ((isHypergraphRamsey_hypergraphRamsey r k').mono h)

/-- Monotonicity of `Finset.hypergraphRamsey₂` in both target arguments. -/
theorem hypergraphRamsey₂_mono {r s s' t t' : ℕ} (hs : s ≤ s') (ht : t ≤ t') :
    hypergraphRamsey₂ r s t ≤ hypergraphRamsey₂ r s' t' :=
  hypergraphRamsey₂_le_iff.mpr ((isHypergraphRamsey₂_hypergraphRamsey₂ r s' t').mono hs ht)

/-- Invariance of `Finset.hypergraphRamsey` under reindexing the color type along `σ : κ' ≃ κ`. -/
theorem hypergraphRamsey_comp_equiv {r : ℕ} {κ κ' : Type*} (k : κ → ℕ) (σ : κ' ≃ κ) :
    hypergraphRamsey r (k ∘ σ) = hypergraphRamsey r k := by
  rw [hypergraphRamsey_def, hypergraphRamsey_def]
  congr 1
  ext N
  exact isHypergraphRamsey_comp_equiv σ

/-- Multicolor Erdős–Rado vertex-link step-down recurrence: if `r + 1 ≤ k i` for every color
`i : κ`, then `hypergraphRamsey (r + 1) k` is at most
`1 + hypergraphRamsey r (fun i ↦ hypergraphRamsey (r + 1) (Function.update k i (k i - 1)))`. -/
theorem hypergraphRamsey_succ_le {r : ℕ} {κ : Type*} [Finite κ] [DecidableEq κ]
    (k : κ → ℕ) (hk : ∀ i, r + 1 ≤ k i) :
    hypergraphRamsey (r + 1) k ≤
      1 + hypergraphRamsey r
        (fun i ↦ hypergraphRamsey (r + 1) (Function.update k i (k i - 1))) := by
  set L := hypergraphRamsey r (fun i ↦ hypergraphRamsey (r + 1) (Function.update k i (k i - 1)))
  rw [Nat.add_comm 1 L, hypergraphRamsey_le_iff]
  exact isHypergraphRamsey_succ_of_link (0 : Fin (L + 1))
    (fun i ↦ by have := hk i; omega)
    ((Equiv.isHypergraphRamsey_iff (finComplZeroEquiv L).symm).mp
      (isHypergraphRamsey_hypergraphRamsey r _))
    (fun i ↦ isHypergraphRamsey_hypergraphRamsey (r + 1) _)

/-- Two-color Erdős–Rado vertex-link step-down recurrence: for `r + 1 ≤ s` and `r + 1 ≤ t`,
`R^{(r+1)}(s, t) ≤ 1 + R^{(r)}(R^{(r+1)}(s - 1, t), R^{(r+1)}(s, t - 1))`. -/
theorem hypergraphRamsey₂_succ_le {r s t : ℕ} (hs : r + 1 ≤ s) (ht : r + 1 ≤ t) :
    hypergraphRamsey₂ (r + 1) s t ≤
      1 + hypergraphRamsey₂ r
        (hypergraphRamsey₂ (r + 1) (s - 1) t)
        (hypergraphRamsey₂ (r + 1) s (t - 1)) := by
  let k : Fin 2 → ℕ := Fin.cases s (fun _ ↦ t)
  have hrec := hypergraphRamsey_succ_le k (Fin.cases hs (fun _ ↦ ht))
  rw [hypergraphRamsey_fin_two] at hrec
  refine hrec.trans (Nat.add_le_add_left ?_ 1)
  rw [← hypergraphRamsey_fin_two]
  refine hypergraphRamsey_mono fun i ↦ ?_
  fin_cases i
  · change hypergraphRamsey (r + 1) (Function.update k 0 (k 0 - 1)) ≤
      hypergraphRamsey₂ (r + 1) (s - 1) t
    rw [← hypergraphRamsey_fin_two]
    refine hypergraphRamsey_mono fun j ↦ ?_
    fin_cases j <;> rfl
  · change hypergraphRamsey (r + 1) (Function.update k 1 (k 1 - 1)) ≤
      hypergraphRamsey₂ (r + 1) s (t - 1)
    rw [← hypergraphRamsey_fin_two]
    refine hypergraphRamsey_mono fun j ↦ ?_
    fin_cases j <;> rfl

end ErdosRado

/-! ### 4. Exact Boundary, Arity-0, Arity-1, and 3-Uniform Formulas -/

section ExactFormulas

/-- Empty-palette formula: when the color palette `κ` is empty, `hypergraphRamsey r k = r` for
every arity `r : ℕ`. -/
theorem hypergraphRamsey_isEmpty (r : ℕ) {κ : Type*} [IsEmpty κ] (k : κ → ℕ) :
    hypergraphRamsey r k = r := by
  apply le_antisymm
  · rw [hypergraphRamsey_le_iff, isHypergraphRamsey_iff]
    exact fun c ↦ (IsEmpty.false (c ⟨univ, card_fin r⟩)).elim
  · by_contra! hlt
    have hR := isHypergraphRamsey_hypergraphRamsey r k
    have hc : {e : Finset (Fin (hypergraphRamsey r k)) // e.card = r} → κ := fun e ↦ by
      have hle : e.val.card ≤ hypergraphRamsey r k := by simpa using card_le_univ e.val
      omega
    obtain ⟨i, -⟩ := isHypergraphRamsey_iff.mp hR hc
    exact IsEmpty.false i

/-- Trivial lower bound: if `κ` is nonempty and `Fin N` arrows `k` in arity `r`, then there exists
a color `i : κ` with `k i ≤ N`. -/
theorem exists_le_of_isHypergraphRamsey {r N : ℕ} {κ : Type*} [Nonempty κ] {k : κ → ℕ}
    (h : IsHypergraphRamsey r (Fin N) k) : ∃ i : κ, k i ≤ N := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  obtain ⟨i, S, hScard, -⟩ := isHypergraphRamsey_iff.mp h (fun _ ↦ i₀)
  exact ⟨i, by simpa [← hScard] using card_le_univ S⟩

/-- Exact degenerate formula when some target cardinality is strictly below the arity `r`:
`hypergraphRamsey r k = Finset.univ.inf' Finset.univ_nonempty k`. -/
theorem hypergraphRamsey_eq_inf'_of_exists_lt {r : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    {k : κ → ℕ} (h : ∃ i : κ, k i < r) :
    hypergraphRamsey r k = univ.inf' univ_nonempty k := by
  apply le_antisymm
  · obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_inf' univ_nonempty k
    obtain ⟨j, hj⟩ := h
    have hi₀_lt : k i₀ < r := by
      have hle : univ.inf' univ_nonempty k ≤ k j := inf'_le k (mem_univ j)
      omega
    rw [hypergraphRamsey_le_iff, hi₀]
    exact isHypergraphRamsey_of_lt hi₀_lt le_rfl
  · obtain ⟨i, hi⟩ := exists_le_of_isHypergraphRamsey (isHypergraphRamsey_hypergraphRamsey r k)
    exact (inf'_le k (mem_univ i)).trans hi

/-- Two-color degenerate formula: when `s < r` or `t < r`, `hypergraphRamsey₂ r s t = min s t`. -/
theorem hypergraphRamsey₂_eq_min_of_lt {r s t : ℕ} (h : s < r ∨ t < r) :
    hypergraphRamsey₂ r s t = min s t := by
  rw [← hypergraphRamsey_fin_two]
  have hex : ∃ i : Fin 2, Fin.cases s (fun _ : Fin 1 ↦ t) i < r := by
    rcases h with hs | ht
    exacts [⟨0, hs⟩, ⟨1, ht⟩]
  rw [hypergraphRamsey_eq_inf'_of_exists_lt hex]
  apply le_antisymm
  · exact le_min (inf'_le _ (mem_univ 0)) (inf'_le _ (mem_univ 1))
  · refine (le_inf'_iff univ_nonempty _).mpr fun i _ ↦ ?_
    fin_cases i
    exacts [min_le_left s t, min_le_right s t]

/-- Exact diagonal-boundary formula: when `k i = r` for every color `i` on a finite nonempty color
set `κ`, `hypergraphRamsey r k = r`. -/
theorem hypergraphRamsey_eq_self_of_forall_eq {r : ℕ} {κ : Type*} [Finite κ] [Nonempty κ]
    {k : κ → ℕ} (hk : ∀ i, k i = r) : hypergraphRamsey r k = r := by
  apply le_antisymm
  · rw [hypergraphRamsey_le_iff, isHypergraphRamsey_iff]
    intro c
    let i := c ⟨univ, by simp⟩
    refine ⟨i, univ, by simp [hk i], fun e he _ ↦ ?_⟩
    have heq : e = univ := eq_of_subset_of_card_le (subset_univ e) (by simp [he])
    exact congrArg c (Subtype.ext heq)
  · obtain ⟨i, hi⟩ := exists_le_of_isHypergraphRamsey (isHypergraphRamsey_hypergraphRamsey r k)
    rwa [hk i] at hi

/-- Unconditional left boundary value `R^{(r)}(r, t) = t` for all `r, t : ℕ`: when `t < r`,
every `r`-subset of `Fin t` is empty of witnesses so `Finset.univ` is `1`-monochromatic of size `t`,
whereas no smaller host type can contain a `t`-subset or a `0`-monochromatic `r`-subset under the
constant coloring `1`. -/
@[simp]
theorem hypergraphRamsey₂_self_left (r t : ℕ) :
    hypergraphRamsey₂ r r t = t := by
  apply le_antisymm
  · rw [hypergraphRamsey₂_le_iff, isHypergraphRamsey₂_iff]
    intro c
    by_cases h0 : ∃ e : {e : Finset (Fin t) // e.card = r}, c e = 0
    · obtain ⟨⟨e, he⟩, hce⟩ := h0
      refine Or.inl ⟨e, he, fun e' he' hsub ↦ ?_⟩
      have heq : e' = e := eq_of_subset_of_card_le hsub (by omega)
      exact (congrArg c (Subtype.ext heq)).trans hce
    · push Not at h0
      refine Or.inr ⟨univ, by simp, fun e he _ ↦ ?_⟩
      have hne : c ⟨e, he⟩ ≠ 0 := h0 ⟨e, he⟩
      omega
  · by_contra! hlt
    rcases isHypergraphRamsey₂_iff.mp (isHypergraphRamsey₂_hypergraphRamsey₂ r r t) (fun _ ↦ 1) with
      ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, _⟩
    · have h10 : (1 : Fin 2) = 0 := hSmono S hScard Subset.rfl
      exact absurd h10 (by decide)
    · have hle : T.card ≤ hypergraphRamsey₂ r r t := by simpa using card_le_univ T
      omega

/-- Unconditional right boundary value `R^{(r)}(s, r) = s` for all `r, s : ℕ`. -/
@[simp]
theorem hypergraphRamsey₂_self_right (r s : ℕ) :
    hypergraphRamsey₂ r s r = s := by
  rw [hypergraphRamsey₂_comm, hypergraphRamsey₂_self_left]

/-- Exact arity-`0` formula: for any finite color type `κ`,
`hypergraphRamsey 0 k = Finset.univ.sup k`. -/
theorem hypergraphRamsey_zero {κ : Type*} [Fintype κ] (k : κ → ℕ) :
    hypergraphRamsey 0 k = univ.sup k := by
  apply le_antisymm
  · rw [hypergraphRamsey_le_iff, isHypergraphRamsey_zero_iff]
    exact fun i ↦ le_sup (mem_univ i)
  · have h := isHypergraphRamsey_zero_iff.mp (isHypergraphRamsey_hypergraphRamsey 0 k)
    exact Finset.sup_le fun i _ ↦ h i

/-- Exact two-color arity-`0` formula: `hypergraphRamsey₂ 0 s t = max s t`. -/
@[simp]
theorem hypergraphRamsey₂_zero (s t : ℕ) : hypergraphRamsey₂ 0 s t = max s t := by
  rw [← hypergraphRamsey_fin_two, hypergraphRamsey_zero]
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    fin_cases i
    exacts [le_max_left s t, le_max_right s t]
  · exact max_le (le_sup (f := Fin.cases s (fun _ : Fin 1 ↦ t)) (mem_univ 0))
      (le_sup (f := Fin.cases s (fun _ : Fin 1 ↦ t)) (mem_univ 1))

private lemma choose_card_singleton {α : Type*} (x : α) :
    (card_eq_one.mp (card_singleton x)).choose = x := by
  have hspec := (card_eq_one.mp (card_singleton x)).choose_spec
  exact (mem_singleton.mp (by rw [← hspec]; exact mem_singleton_self x)).symm

/-- Exact arity-`1` pigeonhole formula: for any finite color type `κ` and `1 ≤ k i` for all `i`,
`hypergraphRamsey 1 k = 1 + ∑ i : κ, (k i - 1)`. -/
theorem hypergraphRamsey_one {κ : Type*} [Fintype κ] {k : κ → ℕ}
    (hk : ∀ i, 1 ≤ k i) : hypergraphRamsey 1 k = 1 + ∑ i : κ, (k i - 1) := by
  classical
  apply le_antisymm
  · set N := 1 + ∑ i : κ, (k i - 1)
    rw [hypergraphRamsey_le_iff, isHypergraphRamsey_iff]
    intro c
    let f : Fin N → κ := fun x ↦ c ⟨{x}, card_singleton x⟩
    have hcardN : ∑ i : κ, Fintype.card {x : Fin N // f x = i} = N := by
      rw [← Fintype.card_sigma, Fintype.card_congr (_root_.Equiv.sigmaFiberEquiv f),
        Fintype.card_fin]
    have hsum : ∑ i : κ, (k i - 1) < ∑ i : κ, (univ.filter (fun x : Fin N ↦ f x = i)).card := by
      have hconv : ∀ i : κ, (univ.filter (fun x : Fin N ↦ f x = i)).card =
          Fintype.card {x : Fin N // f x = i} := fun i ↦ (Fintype.card_subtype _).symm
      simp_rw [hconv]
      omega
    obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt hsum
    have hki_le : k i ≤ (univ.filter (fun x : Fin N ↦ f x = i)).card := by
      have := hk i
      omega
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hki_le
    refine ⟨i, S, hScard, fun e he heS ↦ ?_⟩
    obtain ⟨x, rfl⟩ := card_eq_one.mp he
    exact (mem_filter.mp (hSsub (heS (mem_singleton_self x)))).2
  · set M := ∑ i : κ, (k i - 1)
    by_contra! hlt
    have hR : IsHypergraphRamsey 1 (Fin M) k := hypergraphRamsey_le_iff.mp (by omega)
    let X := Σ i : κ, Fin (k i - 1)
    have hcardX : Fintype.card X = M := by simp [X, M]
    let eX : Fin M ≃ X := (Fintype.equivFinOfCardEq hcardX).symm
    let c : {e : Finset (Fin M) // e.card = 1} → κ := fun e ↦
      (eX (card_eq_one.mp e.property).choose).1
    obtain ⟨i, S, hScard, hSmono⟩ := isHypergraphRamsey_iff.mp hR c
    have hcol : ∀ x ∈ S, (eX x).1 = i := by
      intro x hx
      have h1 : c ⟨{x}, card_singleton x⟩ = i :=
        hSmono {x} (card_singleton x) (singleton_subset_iff.mpr hx)
      dsimp only [c] at h1
      rwa [choose_card_singleton x] at h1
    let ψ : Fin (k i - 1) → X := fun y ↦ ⟨i, y⟩
    have hsub : S.map eX.toEmbedding ⊆ univ.image ψ := by
      intro p hp
      obtain ⟨x, hxS, rfl⟩ := mem_map.mp hp
      rcases hx : eX x with ⟨j, y⟩
      have hj : j = i := by have := hcol x hxS; rwa [hx] at this
      subst hj
      exact mem_image.mpr ⟨y, mem_univ y, rfl⟩
    have hle_card : S.card ≤ k i - 1 := by
      calc S.card = (S.map eX.toEmbedding).card := (card_map _).symm
        _ ≤ (univ.image ψ).card := card_le_card hsub
        _ ≤ (univ : Finset (Fin (k i - 1))).card := card_image_le
        _ = k i - 1 := card_fin _
    have hki := hk i
    omega

/-- Exact two-color arity-`1` pigeonhole formula: for `1 ≤ s` and `1 ≤ t`,
`hypergraphRamsey₂ 1 s t = s + t - 1`. -/
theorem hypergraphRamsey₂_one {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    hypergraphRamsey₂ 1 s t = s + t - 1 := by
  rw [← hypergraphRamsey_fin_two, hypergraphRamsey_one (Fin.cases hs (fun _ ↦ ht))]
  have huniv : (univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, sum_pair (by decide)]
  change 1 + ((s - 1) + (t - 1)) = s + t - 1
  omega

/-- Exact value `R^{(3)}(4, 3) = 4`. -/
theorem hypergraphRamsey₂_three_four_three : hypergraphRamsey₂ 3 4 3 = 4 :=
  hypergraphRamsey₂_self_right 3 4

/-- Exact value `R^{(3)}(3, 4) = 4`. -/
theorem hypergraphRamsey₂_three_three_four : hypergraphRamsey₂ 3 3 4 = 4 :=
  hypergraphRamsey₂_self_left 3 4

/-- Strict lower bound `4 < R^{(3)}(4, 4)`: coloring the four `3`-subsets of `Fin 4` so that one
has color `0` and three have color `1` avoids any monochromatic `4`-subset. -/
theorem four_lt_hypergraphRamsey₂_three_four_four : 4 < hypergraphRamsey₂ 3 4 4 := by
  by_contra! hle
  have hR := hypergraphRamsey₂_le_iff.mp hle
  let e₀ : Finset (Fin 4) := {0, 1, 2}
  let c : {e : Finset (Fin 4) // e.card = 3} → Fin 2 :=
    fun e ↦ if e.val = e₀ then 0 else 1
  have he₀ : e₀.card = 3 := by decide
  let e₁ : Finset (Fin 4) := {0, 1, 3}
  have he₁ : e₁.card = 3 := by decide
  have hne : e₁ ≠ e₀ := by decide
  rcases isHypergraphRamsey₂_iff.mp hR c with ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · have hSuniv : S = univ := eq_of_subset_of_card_le (subset_univ S) (by simp [hScard])
    have hc1 : c ⟨e₁, he₁⟩ = 0 := hSmono e₁ he₁ (hSuniv ▸ subset_univ e₁)
    simp [c, hne] at hc1
  · have hTuniv : T = univ := eq_of_subset_of_card_le (subset_univ T) (by simp [hTcard])
    have hc0 : c ⟨e₀, he₀⟩ = 1 := hTmono e₀ he₀ (hTuniv ▸ subset_univ e₀)
    simp [c] at hc0

/-- Concrete Erdős–Rado upper bound `R^{(3)}(4, 4) ≤ 21`: stepping down to `1 + R(4, 4)` and
applying the Erdős–Szekeres bound `R(4, 4) ≤ Nat.choose 6 3 = 20` gives `R^{(3)}(4, 4) ≤ 21`. -/
theorem hypergraphRamsey₂_three_four_four_le : hypergraphRamsey₂ 3 4 4 ≤ 21 := by
  have hstep : hypergraphRamsey₂ 3 4 4 ≤
      1 + hypergraphRamsey₂ 2 (hypergraphRamsey₂ 3 3 4) (hypergraphRamsey₂ 3 4 3) :=
    hypergraphRamsey₂_succ_le (r := 2) (s := 4) (t := 4) (by omega) (by omega)
  rw [hypergraphRamsey₂_three_three_four, hypergraphRamsey₂_three_four_three,
    hypergraphRamsey₂_two_eq_edgeRamseyNumber₂] at hstep
  have h20 : SimpleGraph.edgeRamseyNumber₂
      (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 4)) ≤ 20 := by
    have hch := SimpleGraph.edgeRamseyNumber₂_completeGraph_le_choose
      (s := 4) (t := 4) (by omega) (by omega)
    have hval : (4 + 4 - 2).choose (4 - 1) = 20 := by decide
    omega
  omega

/-- Positive and negative separation witnesses for `Finset.IsUniformMono` on `Fin 4`. -/
theorem exists_nontrivial_isUniformMono_separation :
    Nontrivial (Fin 4) ∧
      (∃ (c : {e : Finset (Fin 4) // e.card = 2} → Fin 2) (S : Finset (Fin 4)),
        S.card = 3 ∧ IsUniformMono 2 c 0 S) ∧
      (∃ (c : {e : Finset (Fin 4) // e.card = 2} → Fin 2) (S : Finset (Fin 4)),
        S.card = 3 ∧ ¬ IsUniformMono 2 c 0 S) := by
  refine ⟨inferInstance, ⟨fun _ ↦ 0, {0, 1, 2}, by decide, fun _ _ _ ↦ rfl⟩,
    ⟨fun _ ↦ 1, {0, 1, 2}, by decide, fun h ↦ ?_⟩⟩
  have h01 : (1 : Fin 2) = 0 := h {0, 1} (by decide) (by decide)
  exact absurd h01 (by decide)

/-- Positive and negative separation witnesses for `Finset.IsHypergraphRamsey₂` on nontrivial host
types (`Fin 21` vs `Fin 4` for `3`-uniform `(4, 4)`). -/
theorem exists_nontrivial_isHypergraphRamsey_separation :
    Nontrivial (Fin 4) ∧ Nontrivial (Fin 21) ∧
      IsHypergraphRamsey₂ 3 (Fin 21) 4 4 ∧
      ¬ IsHypergraphRamsey₂ 3 (Fin 4) 4 4 := by
  refine ⟨inferInstance, inferInstance,
    hypergraphRamsey₂_le_iff.mp hypergraphRamsey₂_three_four_four_le, ?_⟩
  rw [← hypergraphRamsey₂_le_iff, not_le]
  exact four_lt_hypergraphRamsey₂_three_four_four

/-- Positive and negative separation witnesses for multicolor `Finset.IsHypergraphRamsey` on
nontrivial host types (`Fin 21` vs `Fin 4`) over the nontrivial color palette `Fin 2`. -/
theorem exists_nontrivial_multicolor_isHypergraphRamsey_separation :
    Nontrivial (Fin 2) ∧ Nontrivial (Fin 4) ∧ Nontrivial (Fin 21) ∧
      IsHypergraphRamsey 3 (Fin 21) (fun _ : Fin 2 ↦ 4) ∧
      ¬ IsHypergraphRamsey 3 (Fin 4) (fun _ : Fin 2 ↦ 4) := by
  have hk : (fun _ : Fin 2 ↦ 4) = Fin.cases 4 (fun _ : Fin 1 ↦ 4) := by
    ext i; fin_cases i <;> rfl
  rw [hk, isHypergraphRamsey_fin_two_iff, isHypergraphRamsey_fin_two_iff]
  refine ⟨inferInstance, inferInstance, inferInstance,
    hypergraphRamsey₂_le_iff.mp hypergraphRamsey₂_three_four_four_le, ?_⟩
  rw [← hypergraphRamsey₂_le_iff, not_le]
  exact four_lt_hypergraphRamsey₂_three_four_four

end ExactFormulas

end Finset
