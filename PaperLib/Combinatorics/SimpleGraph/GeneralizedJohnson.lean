module

public import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# Generalized Johnson Graphs

This module develops generalized Johnson graphs `SimpleGraph.generalizedJohnsonGraph V k i` on
`{s : Finset V // s.card = k}`, where two distinct `k`-subsets are adjacent precisely when their
intersection has cardinality `i` (requiring `s ≠ t` for looplessness when `k = i`):

1. **Core definition and adjacency API**: `SimpleGraph.generalizedJohnsonGraph`,
   `SimpleGraph.generalizedJohnsonGraph_def`, `SimpleGraph.generalizedJohnsonGraph_adj`,
   `SimpleGraph.generalizedJohnsonGraph_adj_iff_of_ne`,
   `SimpleGraph.instDecidableRelGeneralizedJohnsonGraphAdj`, and union-cardinality characterization
   `SimpleGraph.generalizedJohnsonGraph_adj_iff_card_union_add`.
2. **Boundary cases and `(2k, k, 0)` matching**: identifications with `kneserGraph V k` (`i = 0`)
   and `johnsonGraph V k` (`i = k - 1`, `1 ≤ k`), edgelessness regimes (`k ≤ i`,
   `Fintype.card V ≤ k`, `Fintype.card V + i < 2 * k`), and the `1`-regular perfect-matching
   decomposition of `generalizedJohnsonGraph V k 0` when `Fintype.card V = 2 * k` and `0 < k`.
3. **Functoriality, complement duality, and pair transitivity**: induced embeddings
   `SimpleGraph.generalizedJohnsonGraphMap`, functorial isomorphisms
   `SimpleGraph.generalizedJohnsonGraphIso`, complement duality
   `SimpleGraph.generalizedJohnsonGraphComplIso` into parameters
   `(Fintype.card V - k, Fintype.card V + i - 2 * k)` guarded by `k ≤ Fintype.card V` and
   `2 * k ≤ Fintype.card V + i`, and pair transitivity
   `SimpleGraph.exists_iso_generalizedJohnsonGraph_pair`.
4. **Finite subset overlap construction toolkit**: `SimpleGraph.card_union_add_card_compl`,
   `SimpleGraph.exists_finset_card_inter_eq`, and `SimpleGraph.exists_finset_card_inter_triple`.
5. **Concrete `[Nontrivial]` witnesses**: Kneser identification on `Fin 5`, complement duality
   between `(5, 3, 2)` and `(5, 2, 1)`, `1`-regularity of `(4, 2, 0)`, and edgelessness of
   `(3, 2, 2)`.

## Main declarations

- `SimpleGraph.generalizedJohnsonGraph`, `SimpleGraph.generalizedJohnsonGraph_def`,
  `SimpleGraph.generalizedJohnsonGraph_adj`,
  `SimpleGraph.generalizedJohnsonGraph_adj_iff_of_ne`,
  `SimpleGraph.instDecidableRelGeneralizedJohnsonGraphAdj`,
  `SimpleGraph.generalizedJohnsonGraph_adj_iff_card_union_add`
- `SimpleGraph.generalizedJohnsonGraph_zero_right`,
  `SimpleGraph.generalizedJohnsonGraph_add_one_left`,
  `SimpleGraph.generalizedJohnsonGraph_eq_johnsonGraph`,
  `SimpleGraph.generalizedJohnsonGraph_eq_bot_of_le`,
  `SimpleGraph.generalizedJohnsonGraph_self`,
  `SimpleGraph.generalizedJohnsonGraph_eq_bot_of_card_le`,
  `SimpleGraph.generalizedJohnsonGraph_eq_bot_of_two_mul_gt_add`,
  `SimpleGraph.generalizedJohnsonGraph_adj_iff_compl_of_card_eq_two_mul`,
  `SimpleGraph.isRegularOfDegree_generalizedJohnsonGraph_two_mul_zero`,
  `SimpleGraph.exists_iso_disjointUnion_top_fin_two_of_two_mul_zero`
- `SimpleGraph.generalizedJohnsonGraphMap`, `SimpleGraph.generalizedJohnsonGraphMap_apply_val`,
  `SimpleGraph.generalizedJohnsonGraphMap_id`, `SimpleGraph.generalizedJohnsonGraphMap_comp`,
  `SimpleGraph.generalizedJohnsonGraphIso`, `SimpleGraph.generalizedJohnsonGraphIso_apply_val`,
  `SimpleGraph.generalizedJohnsonGraphIso_symm_apply_val`,
  `SimpleGraph.generalizedJohnsonGraphIso_refl`,
  `SimpleGraph.generalizedJohnsonGraphIso_trans`, `SimpleGraph.generalizedJohnsonGraphComplIso`,
  `SimpleGraph.generalizedJohnsonGraphComplIso_apply_val`,
  `SimpleGraph.generalizedJohnsonGraphComplIso_symm_apply_val`,
  `SimpleGraph.exists_iso_generalizedJohnsonGraph_pair`
- `SimpleGraph.card_union_add_card_compl`, `SimpleGraph.exists_finset_card_inter_eq`,
  `SimpleGraph.exists_finset_card_inter_triple`
- `SimpleGraph.generalizedJohnsonGraph_fin_five_two_zero_eq_kneserGraph`,
  `SimpleGraph.nonempty_iso_generalizedJohnsonGraph_fin_five_three_two`,
  `SimpleGraph.isRegularOfDegree_generalizedJohnsonGraph_fin_four_two_zero`,
  `SimpleGraph.generalizedJohnsonGraph_fin_three_two_two_eq_bot`

## References

* John S. Caughman, Ari J. Herman, Taiyo S. Terada, *The girth, odd girth, distance function,
  and diameter of generalized Johnson graphs*, arXiv:2304.02864 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Core Definition and Basic Adjacency API -/

section Core

variable {V : Type*}

/-- The **generalized Johnson graph** `J(V, k, i)` on `{s : Finset V // s.card = k}`: two
distinct `k`-subsets `s` and `t` are adjacent if and only if `(s.1 ∩ t.1).card = i`. Requiring
`s ≠ t` ensures looplessness when `k = i`. -/
def generalizedJohnsonGraph (V : Type*) [DecidableEq V] (k i : ℕ) :
    SimpleGraph {s : Finset V // s.card = k} where
  Adj s t := s ≠ t ∧ (s.val ∩ t.val).card = i
  symm.symm _ _ h := ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.generalizedJohnsonGraph` adjacency. -/
theorem generalizedJohnsonGraph_def (V : Type*) [DecidableEq V] (k i : ℕ) :
    (generalizedJohnsonGraph V k i).Adj = fun s t ↦ s ≠ t ∧ (s.val ∩ t.val).card = i := rfl

/-- Adjacency characterization for `SimpleGraph.generalizedJohnsonGraph`. -/
@[simp, grind =] theorem generalizedJohnsonGraph_adj [DecidableEq V] (k i : ℕ)
    (s t : {s : Finset V // s.card = k}) :
    (generalizedJohnsonGraph V k i).Adj s t ↔ s ≠ t ∧ (s.val ∩ t.val).card = i := Iff.rfl

/-- When `k ≠ i`, adjacency in `generalizedJohnsonGraph V k i` reduces to `(s.1 ∩ t.1).card = i`
without an explicit inequality side condition. -/
theorem generalizedJohnsonGraph_adj_iff_of_ne [DecidableEq V] {k i : ℕ} (hne : k ≠ i)
    (s t : {s : Finset V // s.card = k}) :
    (generalizedJohnsonGraph V k i).Adj s t ↔ (s.val ∩ t.val).card = i := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ hne ?_, h⟩⟩
  subst heq
  rw [Finset.inter_self, s.property] at h
  exact h

/-- Decidable adjacency for `SimpleGraph.generalizedJohnsonGraph`. -/
instance instDecidableRelGeneralizedJohnsonGraphAdj [DecidableEq V] (k i : ℕ) :
    DecidableRel (generalizedJohnsonGraph V k i).Adj :=
  fun s t ↦ inferInstanceAs (Decidable (s ≠ t ∧ (s.val ∩ t.val).card = i))

/-- When `k ≠ i`, two `k`-subsets are adjacent in `generalizedJohnsonGraph V k i` if and only if
`(s.1 ∪ t.1).card + i = 2 * k`. -/
theorem generalizedJohnsonGraph_adj_iff_card_union_add [DecidableEq V] {k i : ℕ} (hne : k ≠ i)
    (s t : {s : Finset V // s.card = k}) :
    (generalizedJohnsonGraph V k i).Adj s t ↔ (s.val ∪ t.val).card + i = 2 * k := by
  rw [generalizedJohnsonGraph_adj_iff_of_ne hne]
  have h := Finset.card_union_add_card_inter s.val t.val
  rw [s.property, t.property] at h
  omega

end Core

/-! ### 2. Boundary Cases, Degenerate Regimes, and `(2k, k, 0)` Matchings -/

section BoundaryCases

variable {V : Type*}

/-- At `i = 0`, `generalizedJohnsonGraph V k 0` equals the Kneser graph `kneserGraph V k`. -/
@[simp, grind =] theorem generalizedJohnsonGraph_zero_right (V : Type*) [DecidableEq V] (k : ℕ) :
    generalizedJohnsonGraph V k 0 = kneserGraph V k := by
  ext s t
  rw [generalizedJohnsonGraph_adj, kneserGraph_adj, Finset.card_eq_zero,
    Finset.disjoint_iff_inter_eq_empty]

/-- At `k = i + 1`, `generalizedJohnsonGraph V (i + 1) i` equals the Johnson graph
`johnsonGraph V (i + 1)`. -/
@[simp, grind =] theorem generalizedJohnsonGraph_add_one_left (V : Type*) [DecidableEq V]
    (i : ℕ) : generalizedJohnsonGraph V (i + 1) i = johnsonGraph V (i + 1) := by
  ext s t
  rw [generalizedJohnsonGraph_adj_iff_of_ne (by omega), johnsonGraph_adj]
  omega

/-- For `1 ≤ k`, `generalizedJohnsonGraph V k (k - 1)` equals `johnsonGraph V k`. -/
theorem generalizedJohnsonGraph_eq_johnsonGraph (V : Type*) [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) : generalizedJohnsonGraph V k (k - 1) = johnsonGraph V k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact generalizedJohnsonGraph_add_one_left V i

/-- Whenever `k ≤ i`, `generalizedJohnsonGraph V k i` is edgeless. -/
theorem generalizedJohnsonGraph_eq_bot_of_le (V : Type*) [DecidableEq V] {k i : ℕ}
    (hle : k ≤ i) : generalizedJohnsonGraph V k i = ⊥ := by
  ext s t
  simp only [generalizedJohnsonGraph_adj, bot_adj, iff_false, not_and]
  intro hne hcard
  have hsub : (s.val ∩ t.val).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq s.property
  have hkeq : (s.val ∩ t.val).card = k := by omega
  have hs : s.val ∩ t.val = s.val :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hkeq, s.property])
  have ht : s.val ∩ t.val = t.val :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hkeq, t.property])
  exact hne (Subtype.ext (hs.symm.trans ht))

/-- Whenever `i = k`, `generalizedJohnsonGraph V k k` is edgeless. -/
@[simp, grind =] theorem generalizedJohnsonGraph_self (V : Type*) [DecidableEq V] (k : ℕ) :
    generalizedJohnsonGraph V k k = ⊥ :=
  generalizedJohnsonGraph_eq_bot_of_le V le_rfl

/-- Whenever `Fintype.card V ≤ k`, `generalizedJohnsonGraph V k i` is edgeless. -/
theorem generalizedJohnsonGraph_eq_bot_of_card_le [Fintype V] [DecidableEq V] {k i : ℕ}
    (hle : Fintype.card V ≤ k) : generalizedJohnsonGraph V k i = ⊥ := by
  ext s t
  simp only [generalizedJohnsonGraph_adj, bot_adj, iff_false, not_and]
  intro hne _
  have hs : s.val = Finset.univ :=
    Finset.eq_univ_of_card s.val (by have := s.val.card_le_univ; have := s.property; omega)
  have ht : t.val = Finset.univ :=
    Finset.eq_univ_of_card t.val (by have := t.val.card_le_univ; have := t.property; omega)
  exact hne (Subtype.ext (hs.trans ht.symm))

/-- Whenever `Fintype.card V + i < 2 * k`, `generalizedJohnsonGraph V k i` is edgeless. -/
theorem generalizedJohnsonGraph_eq_bot_of_two_mul_gt_add [Fintype V] [DecidableEq V] {k i : ℕ}
    (hgt : Fintype.card V + i < 2 * k) : generalizedJohnsonGraph V k i = ⊥ := by
  ext s t
  simp only [generalizedJohnsonGraph_adj, bot_adj, iff_false, not_and]
  intro _ hcard
  have hu := Finset.card_union_add_card_inter s.val t.val
  have huniv : (s.val ∪ t.val).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [s.property, t.property, hcard] at hu
  omega

/-- When `Fintype.card V = 2 * k` and `0 < k`, two `k`-subsets are adjacent in
`generalizedJohnsonGraph V k 0` if and only if they are complements in `V`. -/
theorem generalizedJohnsonGraph_adj_iff_compl_of_card_eq_two_mul [Fintype V] [DecidableEq V]
    {k : ℕ} (hcard : Fintype.card V = 2 * k) (hk : 0 < k)
    (s t : {s : Finset V // s.card = k}) :
    (generalizedJohnsonGraph V k 0).Adj s t ↔ t.val = s.valᶜ := by
  rw [generalizedJohnsonGraph_adj_iff_of_ne (by omega)]
  refine ⟨fun hzero ↦ ?_, fun ht ↦ ?_⟩
  · have hdisj : Disjoint s.val t.val :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hzero)
    have hsub : t.val ⊆ s.valᶜ := Finset.subset_compl_iff_disjoint_left.mpr hdisj
    have hcc : (s.valᶜ).card ≤ t.val.card := by
        rw [Finset.card_compl, hcard, s.property, t.property]; omega
    exact Finset.eq_of_subset_of_card_le hsub hcc
  · rw [ht, Finset.disjoint_iff_inter_eq_empty.mp disjoint_compl_right, Finset.card_empty]

/-- When `Fintype.card V = 2 * k` and `0 < k`, `generalizedJohnsonGraph V k 0` is `1`-regular.
-/
theorem isRegularOfDegree_generalizedJohnsonGraph_two_mul_zero [Fintype V] [DecidableEq V]
    {k : ℕ} (hcard : Fintype.card V = 2 * k) (hk : 0 < k) :
    (generalizedJohnsonGraph V k 0).IsRegularOfDegree 1 := by
  intro s
  let sc : {u : Finset V // u.card = k} :=
    ⟨s.valᶜ, by rw [Finset.card_compl, s.property, hcard]; omega⟩
  have hnf : (generalizedJohnsonGraph V k 0).neighborFinset s = {sc} := by
    ext t
    rw [mem_neighborFinset, Finset.mem_singleton, Subtype.ext_iff]
    exact generalizedJohnsonGraph_adj_iff_compl_of_card_eq_two_mul hcard hk s t
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

/-- When `Fintype.card V = 2 * k` and `0 < k`, `generalizedJohnsonGraph V k 0` is isomorphic to
the disjoint union of `n` copies of `K₂`, where `2 * n = (Fintype.card V).choose k`. -/
theorem exists_iso_disjointUnion_top_fin_two_of_two_mul_zero [Fintype V] [DecidableEq V]
    {k : ℕ} (hcard : Fintype.card V = 2 * k) (hk : 0 < k) :
    ∃ n : ℕ, 2 * n = (Fintype.card V).choose k ∧
      Nonempty (generalizedJohnsonGraph V k 0 ≃g
        disjointUnion (fun _ : Fin n ↦ (⊤ : SimpleGraph (Fin 2)))) := by
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
  let U := {s : Finset V // s.card = k}
  let comp (s : U) : U := ⟨s.valᶜ, by rw [Finset.card_compl, s.property, hcard]; omega⟩
  have hcomp_inv (s : U) : comp (comp s) = s := Subtype.ext (compl_compl s.val)
  let A := {s : U // v₀ ∈ s.val}
  let n := Fintype.card A
  let eA : A ≃ Fin n := Fintype.equivFin A
  let φ_to (p : Σ _ : Fin n, Fin 2) : U :=
    match p.2 with
    | 0 => (eA.symm p.1).val
    | 1 => comp (eA.symm p.1).val
  let φ_inv (s : U) : Σ _ : Fin n, Fin 2 :=
    if hs : v₀ ∈ s.val then ⟨eA ⟨s, hs⟩, 0⟩
    else ⟨eA ⟨comp s, Finset.mem_compl.mpr hs⟩, 1⟩
  have hleft : ∀ p : Σ _ : Fin n, Fin 2, φ_inv (φ_to p) = p := by
    rintro ⟨i, x⟩
    fin_cases x
    · have hv : v₀ ∈ (eA.symm i).val.val := (eA.symm i).property
      simp [φ_to, φ_inv, hv]
    · have hv : v₀ ∉ (comp (eA.symm i).val).val := by
        simpa [comp, Finset.mem_compl] using (eA.symm i).property
      simp [φ_to, φ_inv, hv, hcomp_inv]
  have hright : ∀ s : U, φ_to (φ_inv s) = s := by
    intro s
    by_cases hs : v₀ ∈ s.val
    · simp [φ_inv, φ_to, hs]
    · simp [φ_inv, φ_to, hs, hcomp_inv]
  let φ : (Σ _ : Fin n, Fin 2) ≃ U := ⟨φ_to, φ_inv, hleft, hright⟩
  have hcard_n : 2 * n = (Fintype.card V).choose k := by
    have h1 := Fintype.card_congr φ
    rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin, smul_eq_mul, mul_comm, card_finset_card_eq] at h1
    exact h1
  let iso : disjointUnion (fun _ : Fin n ↦ (⊤ : SimpleGraph (Fin 2))) ≃g
      generalizedJohnsonGraph V k 0 :=
    { toEquiv := φ
      map_rel_iff' := by
        rintro ⟨i, x⟩ ⟨j, y⟩
        change (generalizedJohnsonGraph V k 0).Adj (φ ⟨i, x⟩) (φ ⟨j, y⟩) ↔
          (disjointUnion (fun _ : Fin n ↦ (⊤ : SimpleGraph (Fin 2)))).Adj ⟨i, x⟩ ⟨j, y⟩
        rw [generalizedJohnsonGraph_adj_iff_compl_of_card_eq_two_mul hcard hk]
        simp only [disjointUnion_adj, top_adj, ne_eq]
        fin_cases x <;> fin_cases y <;> dsimp only
        · refine ⟨fun heq ↦ ?_, fun ⟨h, hne⟩ ↦ by subst h; exact (hne rfl).elim⟩
          have hval : (eA.symm j).val.val = (eA.symm i).val.valᶜ := by simpa [φ, φ_to] using heq
          have hmem : v₀ ∈ (eA.symm i).val.valᶜ := hval ▸ (eA.symm j).property
          exact (Finset.mem_compl.mp hmem (eA.symm i).property).elim
        · refine ⟨fun heq ↦ ?_, fun ⟨hij, _⟩ ↦ by subst hij; rfl⟩
          have hval : (eA.symm j).val.val = (eA.symm i).val.val :=
            compl_inj_iff.mp (by simpa [φ, φ_to, comp] using heq)
          obtain rfl : i = j := (eA.symm.injective (Subtype.ext (Subtype.ext hval))).symm
          exact ⟨rfl, by simp⟩
        · refine ⟨fun heq ↦ ?_, fun ⟨hij, _⟩ ↦ by subst hij; simp [φ, φ_to, comp]⟩
          have hval : (eA.symm j).val.val = (eA.symm i).val.val := by
            simpa [φ, φ_to, comp] using heq
          obtain rfl : i = j := (eA.symm.injective (Subtype.ext (Subtype.ext hval))).symm
          exact ⟨rfl, by simp⟩
        · refine ⟨fun heq ↦ ?_, fun ⟨h, hne⟩ ↦ by subst h; exact (hne rfl).elim⟩
          have hval : (eA.symm j).val.valᶜ = (eA.symm i).val.val := by
            simpa [φ, φ_to, comp] using heq
          have hmem : v₀ ∈ (eA.symm j).val.valᶜ := hval ▸ (eA.symm i).property
          exact (Finset.mem_compl.mp hmem (eA.symm j).property).elim }
  exact ⟨n, hcard_n, ⟨iso.symm⟩⟩

end BoundaryCases

/-! ### 3. Functoriality, Complement Duality, and Pair Transitivity -/

section SymmetryAndFunctoriality

variable {V W U : Type*}

/-- Functorial induced embedding
`generalizedJohnsonGraph V k i ↪g generalizedJohnsonGraph W k i` from `f : V ↪ W`. -/
def generalizedJohnsonGraphMap [DecidableEq V] [DecidableEq W] (f : V ↪ W) (k i : ℕ) :
    generalizedJohnsonGraph V k i ↪g generalizedJohnsonGraph W k i where
  toFun s := ⟨s.val.map f, by simp [s.property]⟩
  inj' _ _ h := Subtype.ext (Finset.map_injective f (congrArg Subtype.val h))
  map_rel_iff' {s t} := by
    change (⟨s.val.map f, _⟩ : {u : Finset W // u.card = k}) ≠ ⟨t.val.map f, _⟩ ∧
        (s.val.map f ∩ t.val.map f).card = i ↔ s ≠ t ∧ (s.val ∩ t.val).card = i
    rw [← Finset.map_inter, Finset.card_map]
    simp [Subtype.ext_iff, Finset.map_inj]

/-- Underlying finset of `generalizedJohnsonGraphMap f k i s`. -/
@[simp, grind =] theorem generalizedJohnsonGraphMap_apply_val [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (k i : ℕ) (s : {s : Finset V // s.card = k}) :
    (generalizedJohnsonGraphMap f k i s).val = s.val.map f := rfl

/-- Identity functoriality for `generalizedJohnsonGraphMap`. -/
theorem generalizedJohnsonGraphMap_id [DecidableEq V] (k i : ℕ) :
    generalizedJohnsonGraphMap (Function.Embedding.refl V) k i = Embedding.refl := by
  ext s; simp

/-- Composition functoriality for `generalizedJohnsonGraphMap`. -/
theorem generalizedJohnsonGraphMap_comp [DecidableEq V] [DecidableEq W] [DecidableEq U]
    (g : W ↪ U) (f : V ↪ W) (k i : ℕ) :
    generalizedJohnsonGraphMap (f.trans g) k i =
      (generalizedJohnsonGraphMap g k i).comp (generalizedJohnsonGraphMap f k i) := by
  ext s; simp [Finset.map_map]

/-- Functorial graph isomorphism
`generalizedJohnsonGraph V k i ≃g generalizedJohnsonGraph W k i` from `e : V ≃ W`. -/
def generalizedJohnsonGraphIso [DecidableEq V] [DecidableEq W] (e : V ≃ W) (k i : ℕ) :
    generalizedJohnsonGraph V k i ≃g generalizedJohnsonGraph W k i where
  toFun s := ⟨s.val.map e.toEmbedding, by simp [s.property]⟩
  invFun t := ⟨t.val.map e.symm.toEmbedding, by simp [t.property]⟩
  left_inv _ := by ext x; simp
  right_inv _ := by ext y; simp
  map_rel_iff' := (generalizedJohnsonGraphMap e.toEmbedding k i).map_rel_iff'

/-- Underlying finset of `generalizedJohnsonGraphIso e k i s`. -/
@[simp, grind =] theorem generalizedJohnsonGraphIso_apply_val [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (k i : ℕ) (s : {s : Finset V // s.card = k}) :
    (generalizedJohnsonGraphIso e k i s).val = s.val.map e.toEmbedding := rfl

/-- Underlying finset of `(generalizedJohnsonGraphIso e k i).symm t`. -/
@[simp, grind =] theorem generalizedJohnsonGraphIso_symm_apply_val [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (k i : ℕ) (t : {t : Finset W // t.card = k}) :
    ((generalizedJohnsonGraphIso e k i).symm t).val = t.val.map e.symm.toEmbedding := rfl

/-- Identity functoriality for `generalizedJohnsonGraphIso`. -/
theorem generalizedJohnsonGraphIso_refl [DecidableEq V] (k i : ℕ) :
    generalizedJohnsonGraphIso (Equiv.refl V) k i = Iso.refl := by
  ext s; simp

/-- Composition functoriality for `generalizedJohnsonGraphIso`. -/
theorem generalizedJohnsonGraphIso_trans [DecidableEq V] [DecidableEq W] [DecidableEq U]
    (e₁ : V ≃ W) (e₂ : W ≃ U) (k i : ℕ) :
    generalizedJohnsonGraphIso (e₁.trans e₂) k i =
      (generalizedJohnsonGraphIso e₁ k i).trans (generalizedJohnsonGraphIso e₂ k i) := by
  ext s x
  simp only [generalizedJohnsonGraphIso_apply_val, RelIso.trans_apply, Finset.mem_map,
    Equiv.coe_toEmbedding, Equiv.trans_apply]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨e₁ a, ⟨a, ha, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩

/-- Canonical complement isomorphism
`generalizedJohnsonGraph V k i ≃g generalizedJohnsonGraph V (n - k) (n + i - 2 * k)` where
`n = Fintype.card V`, guarded by `k ≤ n` and `2 * k ≤ n + i` to prevent `ℕ`-subtraction
truncation. -/
def generalizedJohnsonGraphComplIso [Fintype V] [DecidableEq V] {k i : ℕ}
    (hk : k ≤ Fintype.card V) (hi : 2 * k ≤ Fintype.card V + i) :
    generalizedJohnsonGraph V k i ≃g
      generalizedJohnsonGraph V (Fintype.card V - k) (Fintype.card V + i - 2 * k) where
  toFun s := ⟨s.valᶜ, by rw [Finset.card_compl, s.property]⟩
  invFun t := ⟨t.valᶜ, by rw [Finset.card_compl, t.property]; omega⟩
  left_inv s := Subtype.ext (compl_compl s.val)
  right_inv t := Subtype.ext (compl_compl t.val)
  map_rel_iff' {s t} := by
    change (⟨s.valᶜ, _⟩ : {u : Finset V // u.card = Fintype.card V - k}) ≠ ⟨t.valᶜ, _⟩ ∧
        (s.valᶜ ∩ t.valᶜ).card = Fintype.card V + i - 2 * k ↔ s ≠ t ∧ (s.val ∩ t.val).card = i
    have hne_iff : (⟨s.valᶜ, by rw [Finset.card_compl, s.property]⟩ :
        {u : Finset V // u.card = Fintype.card V - k}) ≠
        ⟨t.valᶜ, by rw [Finset.card_compl, t.property]⟩ ↔ s ≠ t := by
      simp [Subtype.ext_iff]
    have hcomp : s.valᶜ ∩ t.valᶜ = (s.val ∪ t.val)ᶜ := (Finset.compl_union s.val t.val).symm
    have hcard_c : (s.valᶜ ∩ t.valᶜ).card = Fintype.card V - (s.val ∪ t.val).card := by
      rw [hcomp, Finset.card_compl]
    have hcard_ui := Finset.card_union_add_card_inter s.val t.val
    rw [s.property, t.property] at hcard_ui
    have huniv : (s.val ∪ t.val).card ≤ Fintype.card V := Finset.card_le_univ _
    have hcard_iff : (s.valᶜ ∩ t.valᶜ).card = Fintype.card V + i - 2 * k ↔
        (s.val ∩ t.val).card = i := by
      omega
    exact and_congr hne_iff hcard_iff

/-- Underlying finset of `generalizedJohnsonGraphComplIso hk hi s`. -/
@[simp, grind =] theorem generalizedJohnsonGraphComplIso_apply_val [Fintype V] [DecidableEq V]
    {k i : ℕ} (hk : k ≤ Fintype.card V) (hi : 2 * k ≤ Fintype.card V + i)
    (s : {s : Finset V // s.card = k}) : (generalizedJohnsonGraphComplIso hk hi s).val =
        s.valᶜ := rfl

/-- Underlying finset of `(generalizedJohnsonGraphComplIso hk hi).symm t`. -/
@[simp, grind =] theorem generalizedJohnsonGraphComplIso_symm_apply_val [Fintype V] [DecidableEq V]
    {k i : ℕ} (hk : k ≤ Fintype.card V) (hi : 2 * k ≤ Fintype.card V + i)
    (t : {t : Finset V // t.card = Fintype.card V - k}) :
    ((generalizedJohnsonGraphComplIso hk hi).symm t).val = t.valᶜ := rfl

private def equivOfFourPart [Fintype V] [DecidableEq V] {A₁ A₂ A₃ A₄ : Finset V}
    (h12 : Disjoint A₁ A₂) (h13 : Disjoint A₁ A₃) (h14 : Disjoint A₁ A₄)
    (h23 : Disjoint A₂ A₃) (h24 : Disjoint A₂ A₄) (h34 : Disjoint A₃ A₄)
    (hU : A₁ ∪ A₂ ∪ A₃ ∪ A₄ = Finset.univ) :
    V ≃ ({x // x ∈ A₁} ⊕ {x // x ∈ A₂}) ⊕ ({x // x ∈ A₃} ⊕ {x // x ∈ A₄}) where
  toFun x :=
    if h1 : x ∈ A₁ then .inl (.inl ⟨x, h1⟩)
    else if h2 : x ∈ A₂ then .inl (.inr ⟨x, h2⟩)
    else if h3 : x ∈ A₃ then .inr (.inl ⟨x, h3⟩)
    else .inr (.inr ⟨x, by
      have hx := hU ▸ Finset.mem_univ x
      simp only [Finset.mem_union] at hx
      rcases hx with ((h | h) | h) | h
      · exact (h1 h).elim
      · exact (h2 h).elim
      · exact (h3 h).elim
      · exact h⟩)
  invFun := Sum.elim (Sum.elim Subtype.val Subtype.val) (Sum.elim Subtype.val Subtype.val)
  left_inv x := by
    by_cases h1 : x ∈ A₁
    · simp [h1]
    · by_cases h2 : x ∈ A₂
      · simp [h1, h2]
      · by_cases h3 : x ∈ A₃ <;> simp [h1, h2, h3]
  right_inv := by
    rintro ((⟨x, hx⟩ | ⟨x, hx⟩) | (⟨x, hx⟩ | ⟨x, hx⟩))
    · simp [hx]
    · simp [hx, Finset.disjoint_left.mp h12.symm hx]
    · simp [hx, Finset.disjoint_left.mp h13.symm hx, Finset.disjoint_left.mp h23.symm hx]
    · simp [Finset.disjoint_left.mp h14.symm hx, Finset.disjoint_left.mp h24.symm hx,
        Finset.disjoint_left.mp h34.symm hx]

private lemma card_sdiff_eq_sub_inter [DecidableEq V] {a b : Finset V} :
    (a \ b).card = a.card - (a ∩ b).card := by
  have h := Finset.card_sdiff_add_card_inter a b
  omega

private lemma exists_perm_map_pair_finset [Finite V] [DecidableEq V] {s t s' t' : Finset V}
    (hs : s.card = s'.card) (ht : t.card = t'.card) (hst : (s ∩ t).card = (s' ∩ t').card) :
    ∃ π : Equiv.Perm V, s.map π.toEmbedding = s' ∧ t.map π.toEmbedding = t' := by
  have : Fintype V := Fintype.ofFinite V
  let A₁ := s ∩ t
  let A₂ := s \ t
  let A₃ := t \ s
  let A₄ := (s ∪ t)ᶜ
  let B₁ := s' ∩ t'
  let B₂ := s' \ t'
  let B₃ := t' \ s'
  let B₄ := (s' ∪ t')ᶜ
  have hdisjA : Disjoint A₁ A₂ ∧ Disjoint A₁ A₃ ∧ Disjoint A₁ A₄ ∧
      Disjoint A₂ A₃ ∧ Disjoint A₂ A₄ ∧ Disjoint A₃ A₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro x hx hy <;>
      simp only [A₁, A₂, A₃, A₄, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl,
        Finset.mem_union] at hx hy <;> tauto
  have hdisjB : Disjoint B₁ B₂ ∧ Disjoint B₁ B₃ ∧ Disjoint B₁ B₄ ∧
      Disjoint B₂ B₃ ∧ Disjoint B₂ B₄ ∧ Disjoint B₃ B₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro x hx hy <;>
      simp only [B₁, B₂, B₃, B₄, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl,
        Finset.mem_union] at hx hy <;> tauto
  have hUA : A₁ ∪ A₂ ∪ A₃ ∪ A₄ = Finset.univ := by
    ext x
    simp only [A₁, A₂, A₃, A₄, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_compl, Finset.mem_univ, iff_true]
    tauto
  have hUB : B₁ ∪ B₂ ∪ B₃ ∪ B₄ = Finset.univ := by
    ext x
    simp only [B₁, B₂, B₃, B₄, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_compl, Finset.mem_univ, iff_true]
    tauto
  have hcard1 : Fintype.card {x // x ∈ A₁} = Fintype.card {x // x ∈ B₁} := by
    simpa [Fintype.card_coe] using hst
  have hcard2 : Fintype.card {x // x ∈ A₂} = Fintype.card {x // x ∈ B₂} := by
    simp only [Fintype.card_coe, A₂, B₂, card_sdiff_eq_sub_inter]
    rw [hs, hst]
  have hcard3 : Fintype.card {x // x ∈ A₃} = Fintype.card {x // x ∈ B₃} := by
    simp only [Fintype.card_coe, A₃, B₃, card_sdiff_eq_sub_inter, Finset.inter_comm t s,
      Finset.inter_comm t' s']
    rw [ht, hst]
  have hcard4 : Fintype.card {x // x ∈ A₄} = Fintype.card {x // x ∈ B₄} := by
    simp only [Fintype.card_coe, A₄, B₄, Finset.card_compl]
    have hA := Finset.card_union_add_card_inter s t
    have hB := Finset.card_union_add_card_inter s' t'
    omega
  let eA := equivOfFourPart hdisjA.1 hdisjA.2.1 hdisjA.2.2.1 hdisjA.2.2.2.1
    hdisjA.2.2.2.2.1 hdisjA.2.2.2.2.2 hUA
  let eB := equivOfFourPart hdisjB.1 hdisjB.2.1 hdisjB.2.2.1 hdisjB.2.2.2.1
    hdisjB.2.2.2.2.1 hdisjB.2.2.2.2.2 hUB
  let e1 := Fintype.equivOfCardEq hcard1
  let e2 := Fintype.equivOfCardEq hcard2
  let e3 := Fintype.equivOfCardEq hcard3
  let e4 := Fintype.equivOfCardEq hcard4
  let e1234 := (e1.sumCongr e2).sumCongr (e3.sumCongr e4)
  let π : Equiv.Perm V := eA.trans (e1234.trans eB.symm)
  have hπ₁ (x : V) (h1 : x ∈ A₁) : π x ∈ B₁ := by
    have he : eA x = .inl (.inl ⟨x, h1⟩) := by simp [eA, equivOfFourPart, h1]
    have hval : π x = (e1 ⟨x, h1⟩).val := by simp [π, he, e1234, eB, equivOfFourPart]
    exact hval ▸ (e1 ⟨x, h1⟩).property
  have hπ₂ (x : V) (h1 : x ∉ A₁) (h2 : x ∈ A₂) : π x ∈ B₂ := by
    have he : eA x = .inl (.inr ⟨x, h2⟩) := by simp [eA, equivOfFourPart, h1, h2]
    have hval : π x = (e2 ⟨x, h2⟩).val := by simp [π, he, e1234, eB, equivOfFourPart]
    exact hval ▸ (e2 ⟨x, h2⟩).property
  have hπ₃ (x : V) (h1 : x ∉ A₁) (h2 : x ∉ A₂) (h3 : x ∈ A₃) : π x ∈ B₃ := by
    have he : eA x = .inr (.inl ⟨x, h3⟩) := by simp [eA, equivOfFourPart, h1, h2, h3]
    have hval : π x = (e3 ⟨x, h3⟩).val := by simp [π, he, e1234, eB, equivOfFourPart]
    exact hval ▸ (e3 ⟨x, h3⟩).property
  have hπ₄ (x : V) (h1 : x ∉ A₁) (h2 : x ∉ A₂) (h3 : x ∉ A₃) : π x ∈ B₄ := by
    have h4 : x ∈ A₄ := by
      have hx := hUA ▸ Finset.mem_univ x
      simp only [Finset.mem_union] at hx
      tauto
    have he : eA x = .inr (.inr ⟨x, h4⟩) := by simp [eA, equivOfFourPart, h1, h2, h3]
    have hval : π x = (e4 ⟨x, h4⟩).val := by simp [π, he, e1234, eB, equivOfFourPart]
    exact hval ▸ (e4 ⟨x, h4⟩).property
  have hmem_s (x : V) : π x ∈ s' ↔ x ∈ s := by
    by_cases h1 : x ∈ A₁
    · exact ⟨fun _ ↦ (Finset.mem_inter.mp h1).1, fun _ ↦ (Finset.mem_inter.mp (hπ₁ x h1)).1⟩
    · by_cases h2 : x ∈ A₂
      · exact ⟨fun _ ↦ (Finset.mem_sdiff.mp h2).1,
          fun _ ↦ (Finset.mem_sdiff.mp (hπ₂ x h1 h2)).1⟩
      · have hnxs : x ∉ s := fun hxs ↦ by
          by_cases hxt : x ∈ t
          · exact h1 (Finset.mem_inter.mpr ⟨hxs, hxt⟩)
          · exact h2 (Finset.mem_sdiff.mpr ⟨hxs, hxt⟩)
        have hns : π x ∉ s' := fun hxs' ↦ by
          by_cases h3 : x ∈ A₃
          · exact (Finset.mem_sdiff.mp (hπ₃ x h1 h2 h3)).2 hxs'
          · exact (Finset.mem_compl.mp (hπ₄ x h1 h2 h3)) (Finset.mem_union.mpr (Or.inl hxs'))
        exact ⟨fun h ↦ (hns h).elim, fun h ↦ (hnxs h).elim⟩
  have hmem_t (x : V) : π x ∈ t' ↔ x ∈ t := by
    by_cases h1 : x ∈ A₁
    · exact ⟨fun _ ↦ (Finset.mem_inter.mp h1).2, fun _ ↦ (Finset.mem_inter.mp (hπ₁ x h1)).2⟩
    · by_cases h3 : x ∈ A₃
      · by_cases h2 : x ∈ A₂
        · exact (Finset.disjoint_left.mp hdisjA.2.2.2.1 h2 h3).elim
        · exact ⟨fun _ ↦ (Finset.mem_sdiff.mp h3).1,
            fun _ ↦ (Finset.mem_sdiff.mp (hπ₃ x h1 h2 h3)).1⟩
      · have hnxt : x ∉ t := fun hxt ↦ by
          by_cases hxs : x ∈ s
          · exact h1 (Finset.mem_inter.mpr ⟨hxs, hxt⟩)
          · exact h3 (Finset.mem_sdiff.mpr ⟨hxt, hxs⟩)
        have hnt : π x ∉ t' := fun hxt' ↦ by
          by_cases h2 : x ∈ A₂
          · exact (Finset.mem_sdiff.mp (hπ₂ x h1 h2)).2 hxt'
          · exact (Finset.mem_compl.mp (hπ₄ x h1 h2 h3)) (Finset.mem_union.mpr (Or.inr hxt'))
        exact ⟨fun h ↦ (hnt h).elim, fun h ↦ (hnxt h).elim⟩
  refine ⟨π, ?_, ?_⟩
  · ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (hmem_s x).mpr hx,
      fun hy ↦ ⟨π.symm y, (hmem_s (π.symm y)).mp (by simpa using hy), by simp⟩⟩
  · ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (hmem_t x).mpr hx,
      fun hy ↦ ⟨π.symm y, (hmem_t (π.symm y)).mp (by simpa using hy), by simp⟩⟩

/-- **Pair transitivity of finite generalized Johnson graphs**: whenever two pairs `(s, t)` and
`(s', t')` of `k`-subsets of a finite type `V` have equal intersection cardinality, there is an
automorphism of `generalizedJohnsonGraph V k i` sending `s` to `s'` and `t` to `t'`. -/
theorem exists_iso_generalizedJohnsonGraph_pair [Finite V] [DecidableEq V] (k i : ℕ)
    {s t s' t' : {s : Finset V // s.card = k}} (h : (s.val ∩ t.val).card = (s'.val ∩ t'.val).card) :
    ∃ e : generalizedJohnsonGraph V k i ≃g generalizedJohnsonGraph V k i,
      e s = s' ∧ e t = t' := by
  obtain ⟨π, hπs, hπt⟩ := exists_perm_map_pair_finset (s.property.trans s'.property.symm)
    (t.property.trans t'.property.symm) h
  refine ⟨generalizedJohnsonGraphIso π k i, Subtype.ext ?_, Subtype.ext ?_⟩
  · simpa using hπs
  · simpa using hπt

end SymmetryAndFunctoriality

/-! ### 4. Finite Subset Overlap Construction Toolkit -/

section SubsetOverlapToolkit

variable {V : Type*}

/-- Venn cardinality identity relating `A`, `B`, `A ∩ B`, and `(A ∪ B)ᶜ` in a finite type `V`. -/
theorem card_union_add_card_compl [Fintype V] [DecidableEq V] (A B : Finset V) :
    A.card + B.card + (A ∪ B)ᶜ.card = Fintype.card V + (A ∩ B).card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_compl (A ∪ B)
  have h3 : (A ∪ B).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- Existence of a `k`-subset `t` meeting a given `k`-subset `s` in exactly `x` elements under
the feasibility bounds `x ≤ k` and `2 * k ≤ Fintype.card V + x`. -/
theorem exists_finset_card_inter_eq [Fintype V] [DecidableEq V] {k x : ℕ} (hxk : x ≤ k)
    (hvx : 2 * k ≤ Fintype.card V + x) (s : {s : Finset V // s.card = k}) :
    ∃ t : {s : Finset V // s.card = k}, (s.val ∩ t.val).card = x := by
  obtain ⟨I, hIsub, hIcard⟩ := s.val.exists_subset_card_eq (n := x) (by rw [s.property]; exact hxk)
  have hcc : k - x ≤ (s.valᶜ).card := by rw [Finset.card_compl, s.property]; omega
  obtain ⟨O, hOsub, hOcard⟩ := (s.valᶜ).exists_subset_card_eq (n := k - x) hcc
  have hdisj : Disjoint I O := Finset.disjoint_left.mpr fun z hzI hzO ↦
    Finset.mem_compl.mp (hOsub hzO) (hIsub hzI)
  have hcard_t : (I ∪ O).card = k := by
    rw [Finset.card_union_of_disjoint hdisj, hIcard, hOcard]
    omega
  refine ⟨⟨I ∪ O, hcard_t⟩, ?_⟩
  have hinter : s.val ∩ (I ∪ O) = I := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_union]
    refine ⟨?_, fun hzI ↦ ⟨hIsub hzI, Or.inl hzI⟩⟩
    rintro ⟨hzs, hzI | hzO⟩
    · exact hzI
    · exact (Finset.mem_compl.mp (hOsub hzO) hzs).elim
  rw [hinter, hIcard]

/-- Four-region subset construction relative to two subsets `A, B : Finset V`: given counts `p`,
`q`, `r`, `t` bounded by the four Venn regions `A \ B`, `B \ A`, `A ∩ B`, and `(A ∪ B)ᶜ`, there
exists `C : Finset V` realizing exact intersection cardinalities with `A`, `B`, and `A ∩ B`. -/
theorem exists_finset_card_inter_triple [Fintype V] [DecidableEq V] (A B : Finset V)
    {p q r t : ℕ} (hp : p ≤ (A \ B).card) (hq : q ≤ (B \ A).card)
    (hr : r ≤ (A ∩ B).card) (ht : t ≤ (A ∪ B)ᶜ.card) :
    ∃ C : Finset V, C.card = p + q + r + t ∧
      (A ∩ C).card = p + r ∧ (B ∩ C).card = q + r ∧ (A ∩ B ∩ C).card = r := by
  obtain ⟨P, hPsub, hPcard⟩ := (A \ B).exists_subset_card_eq hp
  obtain ⟨Q, hQsub, hQcard⟩ := (B \ A).exists_subset_card_eq hq
  obtain ⟨R, hRsub, hRcard⟩ := (A ∩ B).exists_subset_card_eq hr
  obtain ⟨T, hTsub, hTcard⟩ := ((A ∪ B)ᶜ).exists_subset_card_eq ht
  have hPQ : Disjoint P Q := Finset.disjoint_left.mpr fun z hzP hzQ ↦
    (Finset.mem_sdiff.mp (hQsub hzQ)).2 (Finset.mem_sdiff.mp (hPsub hzP)).1
  have hPR : Disjoint P R := Finset.disjoint_left.mpr fun z hzP hzR ↦
    (Finset.mem_sdiff.mp (hPsub hzP)).2 (Finset.mem_inter.mp (hRsub hzR)).2
  have hPT : Disjoint P T := Finset.disjoint_left.mpr fun z hzP hzT ↦
    Finset.mem_compl.mp (hTsub hzT)
      (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp (hPsub hzP)).1))
  have hQR : Disjoint Q R := Finset.disjoint_left.mpr fun z hzQ hzR ↦
    (Finset.mem_sdiff.mp (hQsub hzQ)).2 (Finset.mem_inter.mp (hRsub hzR)).1
  have hQT : Disjoint Q T := Finset.disjoint_left.mpr fun z hzQ hzT ↦
    Finset.mem_compl.mp (hTsub hzT)
      (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp (hQsub hzQ)).1))
  have hRT : Disjoint R T := Finset.disjoint_left.mpr fun z hzR hzT ↦
    Finset.mem_compl.mp (hTsub hzT)
      (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp (hRsub hzR)).1))
  let C : Finset V := P ∪ Q ∪ R ∪ T
  have hPQR : Disjoint (P ∪ Q) R := Finset.disjoint_union_left.mpr ⟨hPR, hQR⟩
  have hPQRT : Disjoint (P ∪ Q ∪ R) T :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hPT, hQT⟩, hRT⟩
  have hCcard : C.card = p + q + r + t := by
    dsimp only [C]
    rw [Finset.card_union_of_disjoint hPQRT, Finset.card_union_of_disjoint hPQR,
      Finset.card_union_of_disjoint hPQ, hPcard, hQcard, hRcard, hTcard]
  have hAC : A ∩ C = P ∪ R := by
    ext z
    simp only [C, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hzA, ((hzP | hzQ) | hzR) | hzT⟩
      · exact Or.inl hzP
      · exact ((Finset.mem_sdiff.mp (hQsub hzQ)).2 hzA).elim
      · exact Or.inr hzR
      · exact (Finset.mem_compl.mp (hTsub hzT) (Finset.mem_union.mpr (Or.inl hzA))).elim
    · rintro (hzP | hzR)
      · exact ⟨(Finset.mem_sdiff.mp (hPsub hzP)).1, Or.inl (Or.inl (Or.inl hzP))⟩
      · exact ⟨(Finset.mem_inter.mp (hRsub hzR)).1, Or.inl (Or.inr hzR)⟩
  have hBC : B ∩ C = Q ∪ R := by
    ext z
    simp only [C, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hzB, ((hzP | hzQ) | hzR) | hzT⟩
      · exact ((Finset.mem_sdiff.mp (hPsub hzP)).2 hzB).elim
      · exact Or.inl hzQ
      · exact Or.inr hzR
      · exact (Finset.mem_compl.mp (hTsub hzT) (Finset.mem_union.mpr (Or.inr hzB))).elim
    · rintro (hzQ | hzR)
      · exact ⟨(Finset.mem_sdiff.mp (hQsub hzQ)).1, Or.inl (Or.inl (Or.inr hzQ))⟩
      · exact ⟨(Finset.mem_inter.mp (hRsub hzR)).2, Or.inl (Or.inr hzR)⟩
  have hABC : A ∩ B ∩ C = R := by
    ext z
    simp only [C, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨⟨hzA, hzB⟩, ((hzP | hzQ) | hzR) | hzT⟩
      · exact ((Finset.mem_sdiff.mp (hPsub hzP)).2 hzB).elim
      · exact ((Finset.mem_sdiff.mp (hQsub hzQ)).2 hzA).elim
      · exact hzR
      · exact (Finset.mem_compl.mp (hTsub hzT) (Finset.mem_union.mpr (Or.inl hzA))).elim
    · intro hzR
      exact ⟨Finset.mem_inter.mp (hRsub hzR), Or.inl (Or.inr hzR)⟩
  refine ⟨C, hCcard, ?_, ?_, ?_⟩
  · rw [hAC, Finset.card_union_of_disjoint hPR, hPcard, hRcard]
  · rw [hBC, Finset.card_union_of_disjoint hQR, hQcard, hRcard]
  · rw [hABC, hRcard]

end SubsetOverlapToolkit

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness: `generalizedJohnsonGraph (Fin 5) 2 0` equals the Petersen
graph `kneserGraph (Fin 5) 2`. -/
theorem generalizedJohnsonGraph_fin_five_two_zero_eq_kneserGraph :
    generalizedJohnsonGraph (Fin 5) 2 0 = kneserGraph (Fin 5) 2 :=
  generalizedJohnsonGraph_zero_right (Fin 5) 2

/-- Concrete `[Nontrivial]` witness: complement duality gives
`generalizedJohnsonGraph (Fin 5) 3 2 ≃g generalizedJohnsonGraph (Fin 5) 2 1`. -/
theorem nonempty_iso_generalizedJohnsonGraph_fin_five_three_two :
    Nonempty (generalizedJohnsonGraph (Fin 5) 3 2 ≃g generalizedJohnsonGraph (Fin 5) 2 1) :=
  ⟨generalizedJohnsonGraphComplIso (V := Fin 5) (k := 3) (i := 2) (by decide) (by decide)⟩

/-- Concrete `[Nontrivial]` witness: `generalizedJohnsonGraph (Fin 4) 2 0` is `1`-regular. -/
theorem isRegularOfDegree_generalizedJohnsonGraph_fin_four_two_zero :
    (generalizedJohnsonGraph (Fin 4) 2 0).IsRegularOfDegree 1 :=
  isRegularOfDegree_generalizedJohnsonGraph_two_mul_zero (by decide) (by decide)

/-- Concrete `[Nontrivial]` witness: `generalizedJohnsonGraph (Fin 3) 2 2` is edgeless on a
`3`-vertex carrier. -/
theorem generalizedJohnsonGraph_fin_three_two_two_eq_bot :
    generalizedJohnsonGraph (Fin 3) 2 2 = ⊥ :=
  generalizedJohnsonGraph_self (Fin 3) 2

end Witnesses

end SimpleGraph
