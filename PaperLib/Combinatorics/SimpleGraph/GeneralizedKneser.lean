module

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedJohnson

/-!
# Generalized Kneser Graphs

This module develops generalized Kneser graphs `SimpleGraph.generalizedKneserGraph V k a` on
`{s : Finset V // s.card = k}`, where two distinct `k`-subsets are adjacent precisely when their
intersection has cardinality at most `a` (requiring `s ≠ t` for looplessness when `k ≤ a`):

1. **Core definition and adjacency API**: `SimpleGraph.generalizedKneserGraph`,
   `SimpleGraph.generalizedKneserGraph_def`, `SimpleGraph.generalizedKneserGraph_adj`,
   `SimpleGraph.generalizedKneserGraph_adj_iff_of_lt`,
   `SimpleGraph.instDecidableRelGeneralizedKneserGraphAdj`, and the union-cardinality
   characterization `SimpleGraph.generalizedKneserGraph_adj_iff_card_union_ge`.
2. **Boundary regimes, comparisons, and neighbor existence**: identification with
   `kneserGraph V k` (`a = 0`), completeness (`k ≤ a` and `a = k - 1` for `1 ≤ k`),
   monotonicity in `a`, inclusion of `generalizedJohnsonGraph V k a`, edgelessness
   (`Fintype.card V ≤ k` and `Fintype.card V + a < 2 * k`), equality with
   `generalizedJohnsonGraph V k a` at the threshold `Fintype.card V + a = 2 * k`, and neighbor
   existence `SimpleGraph.exists_finset_card_inter_le_of_le` for `a < k` and
   `2 * k ≤ Fintype.card V + a`.
3. **Functoriality and complement duality**: induced embeddings
   `SimpleGraph.generalizedKneserGraphMap`, functorial isomorphisms
   `SimpleGraph.generalizedKneserGraphIso`, and complement duality
   `SimpleGraph.generalizedKneserGraphComplIso` into parameters
   `(Fintype.card V - k, Fintype.card V + a - 2 * k)` guarded by `k ≤ Fintype.card V` and
   `2 * k ≤ Fintype.card V + a`.
4. **Concrete examples**: identifications and adjacency examples on `Fin 4` and `Fin 5`.

All declarations are proved under standard Lean axioms.

## Main declarations

- `SimpleGraph.generalizedKneserGraph`, `SimpleGraph.generalizedKneserGraph_def`,
  `SimpleGraph.generalizedKneserGraph_adj`, `SimpleGraph.generalizedKneserGraph_adj_iff_of_lt`,
  `SimpleGraph.instDecidableRelGeneralizedKneserGraphAdj`,
  `SimpleGraph.generalizedKneserGraph_adj_iff_card_union_ge`
- `SimpleGraph.generalizedKneserGraph_zero_right`,
  `SimpleGraph.generalizedKneserGraph_add_one_left`,
  `SimpleGraph.generalizedKneserGraph_eq_top_of_le`, `SimpleGraph.generalizedKneserGraph_pred`,
  `SimpleGraph.generalizedKneserGraph_mono`,
  `SimpleGraph.generalizedJohnsonGraph_le_generalizedKneserGraph`,
  `SimpleGraph.generalizedKneserGraph_eq_bot_of_card_le`,
  `SimpleGraph.generalizedKneserGraph_eq_bot_of_two_mul_gt_add`,
  `SimpleGraph.generalizedKneserGraph_eq_generalizedJohnsonGraph_of_card_eq`,
  `SimpleGraph.exists_finset_card_inter_le_of_le`
- `SimpleGraph.generalizedKneserGraphMap`, `SimpleGraph.generalizedKneserGraphMap_apply_val`,
  `SimpleGraph.generalizedKneserGraphMap_id`, `SimpleGraph.generalizedKneserGraphMap_comp`,
  `SimpleGraph.generalizedKneserGraphIso`, `SimpleGraph.generalizedKneserGraphIso_apply_val`,
  `SimpleGraph.generalizedKneserGraphIso_symm_apply_val`,
  `SimpleGraph.generalizedKneserGraphIso_refl`, `SimpleGraph.generalizedKneserGraphIso_trans`,
  `SimpleGraph.generalizedKneserGraphComplIso`,
  `SimpleGraph.generalizedKneserGraphComplIso_apply_val`,
  `SimpleGraph.generalizedKneserGraphComplIso_symm_apply_val`
- `SimpleGraph.generalizedKneserGraph_fin_five_two_zero_eq_kneserGraph`,
  `SimpleGraph.generalizedKneserGraph_fin_four_two_one_eq_top`,
  `SimpleGraph.generalizedKneserGraph_fin_four_three_one_eq_bot`,
  `SimpleGraph.generalizedKneserGraph_fin_five_three_one_eq_generalizedJohnsonGraph`,
  `SimpleGraph.nonempty_iso_generalizedKneserGraph_fin_five_three_one`,
  `SimpleGraph.exists_generalizedKneserGraph_adj_nontrivial`,
  `SimpleGraph.exists_not_generalizedKneserGraph_adj_nontrivial`

## References

* Hau-Yi Lin, Wu-Hsiung Lin, Gerard Jennhwa Chang, *The zero blocking numbers of generalized
  Kneser graphs and generalized Johnson graphs*, arXiv:2508.02125 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Core Definition and Basic Adjacency API -/

section Core

variable {V : Type*}

/-- The **generalized Kneser graph** `KG(V, k, a)` on `{s : Finset V // s.card = k}`: two
distinct `k`-subsets `s` and `t` are adjacent if and only if `(s.1 ∩ t.1).card ≤ a`. Requiring
`s ≠ t` ensures looplessness when `k ≤ a`. -/
def generalizedKneserGraph (V : Type*) [DecidableEq V] (k a : ℕ) :
    SimpleGraph {s : Finset V // s.card = k} where
  Adj s t := s ≠ t ∧ (s.val ∩ t.val).card ≤ a
  symm.symm _ _ h := ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.generalizedKneserGraph` adjacency. -/
theorem generalizedKneserGraph_def (V : Type*) [DecidableEq V] (k a : ℕ) :
    (generalizedKneserGraph V k a).Adj = fun s t ↦ s ≠ t ∧ (s.val ∩ t.val).card ≤ a := by rfl

/-- Adjacency characterization for `SimpleGraph.generalizedKneserGraph`. -/
@[simp, grind =] theorem generalizedKneserGraph_adj [DecidableEq V] (k a : ℕ)
    (s t : {s : Finset V // s.card = k}) :
    (generalizedKneserGraph V k a).Adj s t ↔ s ≠ t ∧ (s.val ∩ t.val).card ≤ a := by rfl

/-- Decidable adjacency for `SimpleGraph.generalizedKneserGraph`. -/
instance instDecidableRelGeneralizedKneserGraphAdj [DecidableEq V] (k a : ℕ) :
    DecidableRel (generalizedKneserGraph V k a).Adj :=
  fun s t ↦ inferInstanceAs (Decidable (s ≠ t ∧ (s.val ∩ t.val).card ≤ a))

/-- When `a < k`, adjacency in `generalizedKneserGraph V k a` reduces to `(s.1 ∩ t.1).card ≤ a`
without an explicit inequality side condition. -/
theorem generalizedKneserGraph_adj_iff_of_lt [DecidableEq V] {k a : ℕ} (hlt : a < k)
    (s t : {s : Finset V // s.card = k}) :
    (generalizedKneserGraph V k a).Adj s t ↔ (s.val ∩ t.val).card ≤ a := by
  rw [generalizedKneserGraph_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  subst heq
  rw [Finset.inter_self, s.property] at h
  omega

/-- When `a < k`, two `k`-subsets are adjacent in `generalizedKneserGraph V k a` if and only if
`2 * k ≤ (s.1 ∪ t.1).card + a`. -/
theorem generalizedKneserGraph_adj_iff_card_union_ge [DecidableEq V] {k a : ℕ} (hlt : a < k)
    (s t : {s : Finset V // s.card = k}) :
    (generalizedKneserGraph V k a).Adj s t ↔ 2 * k ≤ (s.val ∪ t.val).card + a := by
  rw [generalizedKneserGraph_adj_iff_of_lt hlt]
  have h := Finset.card_union_add_card_inter s.val t.val
  rw [s.property, t.property] at h
  omega

end Core

/-! ### 2. Boundary Regimes, Comparisons, and Neighbor Existence -/

section BoundaryCases

variable {V : Type*}

/-- At `a = 0`, `generalizedKneserGraph V k 0` equals the Kneser graph `kneserGraph V k`. -/
@[simp, grind =] theorem generalizedKneserGraph_zero_right (V : Type*) [DecidableEq V] (k : ℕ) :
    generalizedKneserGraph V k 0 = kneserGraph V k := by
  ext s t
  rw [generalizedKneserGraph_adj, kneserGraph_adj, Nat.le_zero, Finset.card_eq_zero,
    Finset.disjoint_iff_inter_eq_empty]

/-- At `k = a + 1`, `generalizedKneserGraph V (a + 1) a` is complete (`⊤`). -/
@[simp, grind =] theorem generalizedKneserGraph_add_one_left (V : Type*) [DecidableEq V] (a : ℕ) :
    generalizedKneserGraph V (a + 1) a = ⊤ := by
  ext s t
  simp only [generalizedKneserGraph_adj, top_adj, and_iff_left_iff_imp]
  intro hne
  by_contra! hgt
  have hle : (s.val ∩ t.val).card ≤ a + 1 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq s.property
  have heq : (s.val ∩ t.val).card = a + 1 := by omega
  have hs : s.val ∩ t.val = s.val :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [heq, s.property])
  have ht : s.val ∩ t.val = t.val :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [heq, t.property])
  exact hne (Subtype.ext (hs.symm.trans ht))

/-- Whenever `k ≤ a`, `generalizedKneserGraph V k a` is complete (`⊤`). -/
theorem generalizedKneserGraph_eq_top_of_le (V : Type*) [DecidableEq V] {k a : ℕ} (hle : k ≤ a) :
    generalizedKneserGraph V k a = ⊤ := by
  ext s t
  simp only [generalizedKneserGraph_adj, top_adj, and_iff_left_iff_imp]
  intro _
  exact ((Finset.card_le_card Finset.inter_subset_left).trans_eq s.property).trans hle

/-- For `1 ≤ k`, `generalizedKneserGraph V k (k - 1)` is complete (`⊤`). -/
theorem generalizedKneserGraph_pred (V : Type*) [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) :
    generalizedKneserGraph V k (k - 1) = ⊤ := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact generalizedKneserGraph_add_one_left V a

/-- Monotonicity in the threshold parameter `a`: if `a ≤ b`, then
`generalizedKneserGraph V k a ≤ generalizedKneserGraph V k b`. -/
theorem generalizedKneserGraph_mono (V : Type*) [DecidableEq V] (k : ℕ) {a b : ℕ}
    (hab : a ≤ b) : generalizedKneserGraph V k a ≤ generalizedKneserGraph V k b := by
  intro s t h
  rw [generalizedKneserGraph_adj] at h ⊢
  exact ⟨h.1, h.2.trans hab⟩

/-- Every generalized Johnson graph `generalizedJohnsonGraph V k a` is a spanning subgraph of
`generalizedKneserGraph V k a`. -/
theorem generalizedJohnsonGraph_le_generalizedKneserGraph (V : Type*) [DecidableEq V] (k a : ℕ) :
    generalizedJohnsonGraph V k a ≤ generalizedKneserGraph V k a := by
  intro s t h
  rw [generalizedJohnsonGraph_adj] at h
  rw [generalizedKneserGraph_adj]
  exact ⟨h.1, h.2.le⟩

/-- Whenever `Fintype.card V ≤ k`, `generalizedKneserGraph V k a` is edgeless (`⊥`). -/
theorem generalizedKneserGraph_eq_bot_of_card_le [Fintype V] [DecidableEq V] {k a : ℕ}
    (hle : Fintype.card V ≤ k) : generalizedKneserGraph V k a = ⊥ := by
  ext s t
  simp only [generalizedKneserGraph_adj, bot_adj, iff_false, not_and]
  intro hne _
  have hs : s.val = Finset.univ :=
    Finset.eq_univ_of_card s.val (by have := s.val.card_le_univ; have := s.property; omega)
  have ht : t.val = Finset.univ :=
    Finset.eq_univ_of_card t.val (by have := t.val.card_le_univ; have := t.property; omega)
  exact hne (Subtype.ext (hs.trans ht.symm))

/-- Whenever `Fintype.card V + a < 2 * k`, `generalizedKneserGraph V k a` is edgeless (`⊥`). -/
theorem generalizedKneserGraph_eq_bot_of_two_mul_gt_add [Fintype V] [DecidableEq V] {k a : ℕ}
    (hgt : Fintype.card V + a < 2 * k) : generalizedKneserGraph V k a = ⊥ := by
  ext s t
  simp only [generalizedKneserGraph_adj, bot_adj, iff_false, not_and]
  intro _ hcard
  have hu := Finset.card_union_add_card_inter s.val t.val
  have huniv : (s.val ∪ t.val).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [s.property, t.property] at hu
  omega

/-- At the threshold `Fintype.card V + a = 2 * k`, `generalizedKneserGraph V k a` coincides with
`generalizedJohnsonGraph V k a`. -/
theorem generalizedKneserGraph_eq_generalizedJohnsonGraph_of_card_eq [Fintype V] [DecidableEq V]
    {k a : ℕ} (heq : Fintype.card V + a = 2 * k) :
    generalizedKneserGraph V k a = generalizedJohnsonGraph V k a := by
  ext s t
  rw [generalizedKneserGraph_adj, generalizedJohnsonGraph_adj]
  refine ⟨fun ⟨hne, hle⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, hcard⟩ ↦ ⟨hne, hcard.le⟩⟩
  have hu := Finset.card_union_add_card_inter s.val t.val
  have huniv : (s.val ∪ t.val).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [s.property, t.property] at hu
  omega

/-- Under the sharp feasibility bounds `a < k` and `2 * k ≤ Fintype.card V + a`, every `k`-subset
`s` has at least one neighbor `t` in `generalizedKneserGraph V k a`. -/
theorem exists_finset_card_inter_le_of_le [Fintype V] [DecidableEq V] {k a : ℕ} (hlt : a < k)
    (hle : 2 * k ≤ Fintype.card V + a) (s : {s : Finset V // s.card = k}) :
    ∃ t : {s : Finset V // s.card = k}, (generalizedKneserGraph V k a).Adj s t := by
  obtain ⟨t, ht⟩ := exists_finset_card_inter_eq hlt.le hle s
  exact ⟨t, (generalizedKneserGraph_adj_iff_of_lt hlt s t).mpr ht.le⟩

end BoundaryCases

/-! ### 3. Functoriality and Complement Duality -/

section SymmetryAndFunctoriality

variable {V W U : Type*}

/-- Functorial induced embedding
`generalizedKneserGraph V k a ↪g generalizedKneserGraph W k a` from `f : V ↪ W`. -/
def generalizedKneserGraphMap [DecidableEq V] [DecidableEq W] (f : V ↪ W) (k a : ℕ) :
    generalizedKneserGraph V k a ↪g generalizedKneserGraph W k a where
  toFun s := ⟨s.val.map f, by simp [s.property]⟩
  inj' _ _ h := Subtype.ext (Finset.map_injective f (congrArg Subtype.val h))
  map_rel_iff' {s t} := by
    change (generalizedKneserGraph W k a).Adj ⟨s.val.map f, _⟩ ⟨t.val.map f, _⟩ ↔
      (generalizedKneserGraph V k a).Adj s t
    rw [generalizedKneserGraph_adj, generalizedKneserGraph_adj]
    have hcard : (s.val.map f ∩ t.val.map f).card = (s.val ∩ t.val).card := by
      rw [← Finset.map_inter, Finset.card_map]
    rw [hcard]
    simp [Subtype.ext_iff, Finset.map_inj]

/-- Underlying finset of `generalizedKneserGraphMap f k a s`. -/
@[simp, grind =] theorem generalizedKneserGraphMap_apply_val [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (k a : ℕ) (s : {s : Finset V // s.card = k}) :
    (generalizedKneserGraphMap f k a s).val = s.val.map f := by rfl

/-- Identity functoriality for `generalizedKneserGraphMap`. -/
@[simp] theorem generalizedKneserGraphMap_id [DecidableEq V] (k a : ℕ) :
    generalizedKneserGraphMap (Function.Embedding.refl V) k a = Embedding.refl := by
  ext s
  simp

/-- Composition functoriality for `generalizedKneserGraphMap`. -/
@[simp] theorem generalizedKneserGraphMap_comp [DecidableEq V] [DecidableEq W] [DecidableEq U]
    (g : W ↪ U) (f : V ↪ W) (k a : ℕ) :
    generalizedKneserGraphMap (f.trans g) k a =
      (generalizedKneserGraphMap g k a).comp (generalizedKneserGraphMap f k a) := by
  ext s
  simp [Finset.map_map]

/-- Functorial graph isomorphism
`generalizedKneserGraph V k a ≃g generalizedKneserGraph W k a` from `e : V ≃ W`. -/
def generalizedKneserGraphIso [DecidableEq V] [DecidableEq W] (e : V ≃ W) (k a : ℕ) :
    generalizedKneserGraph V k a ≃g generalizedKneserGraph W k a where
  toFun s := ⟨s.val.map e.toEmbedding, by simp [s.property]⟩
  invFun t := ⟨t.val.map e.symm.toEmbedding, by simp [t.property]⟩
  left_inv _ := by ext x; simp
  right_inv _ := by ext y; simp
  map_rel_iff' := (generalizedKneserGraphMap e.toEmbedding k a).map_rel_iff'

/-- Underlying finset of `generalizedKneserGraphIso e k a s`. -/
@[simp, grind =] theorem generalizedKneserGraphIso_apply_val [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (k a : ℕ) (s : {s : Finset V // s.card = k}) :
    (generalizedKneserGraphIso e k a s).val = s.val.map e.toEmbedding := by rfl

/-- Underlying finset of `(generalizedKneserGraphIso e k a).symm t`. -/
@[simp, grind =] theorem generalizedKneserGraphIso_symm_apply_val [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (k a : ℕ) (t : {t : Finset W // t.card = k}) :
    ((generalizedKneserGraphIso e k a).symm t).val = t.val.map e.symm.toEmbedding := by rfl

/-- Identity functoriality for `generalizedKneserGraphIso`. -/
@[simp] theorem generalizedKneserGraphIso_refl [DecidableEq V] (k a : ℕ) :
    generalizedKneserGraphIso (Equiv.refl V) k a = Iso.refl := by
  ext s
  simp

/-- Composition functoriality for `generalizedKneserGraphIso`. -/
@[simp] theorem generalizedKneserGraphIso_trans [DecidableEq V] [DecidableEq W] [DecidableEq U]
    (e₁ : V ≃ W) (e₂ : W ≃ U) (k a : ℕ) :
    generalizedKneserGraphIso (e₁.trans e₂) k a =
      (generalizedKneserGraphIso e₁ k a).trans (generalizedKneserGraphIso e₂ k a) := by
  ext s x
  simp only [generalizedKneserGraphIso_apply_val, RelIso.trans_apply, Finset.mem_map,
    Equiv.coe_toEmbedding, Equiv.trans_apply]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨e₁ a, ⟨a, ha, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩

/-- Canonical complement isomorphism
`generalizedKneserGraph V k a ≃g generalizedKneserGraph V (n - k) (n + a - 2 * k)` where
`n = Fintype.card V`, guarded by `k ≤ n` and `2 * k ≤ n + a` to prevent `ℕ`-subtraction
truncation. -/
def generalizedKneserGraphComplIso [Fintype V] [DecidableEq V] {k a : ℕ}
    (hk : k ≤ Fintype.card V) (ha : 2 * k ≤ Fintype.card V + a) :
    generalizedKneserGraph V k a ≃g
      generalizedKneserGraph V (Fintype.card V - k) (Fintype.card V + a - 2 * k) where
  toFun s := ⟨s.valᶜ, by rw [Finset.card_compl, s.property]⟩
  invFun t := ⟨t.valᶜ, by rw [Finset.card_compl, t.property]; omega⟩
  left_inv s := Subtype.ext (compl_compl s.val)
  right_inv t := Subtype.ext (compl_compl t.val)
  map_rel_iff' {s t} := by
    change (generalizedKneserGraph V (Fintype.card V - k) (Fintype.card V + a - 2 * k)).Adj
        ⟨s.valᶜ, _⟩ ⟨t.valᶜ, _⟩ ↔ (generalizedKneserGraph V k a).Adj s t
    rw [generalizedKneserGraph_adj, generalizedKneserGraph_adj]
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
    have hcard_iff : (s.valᶜ ∩ t.valᶜ).card ≤ Fintype.card V + a - 2 * k ↔
        (s.val ∩ t.val).card ≤ a := by
      omega
    exact and_congr hne_iff hcard_iff

/-- Underlying finset of `generalizedKneserGraphComplIso hk ha s`. -/
@[simp, grind =] theorem generalizedKneserGraphComplIso_apply_val [Fintype V] [DecidableEq V]
    {k a : ℕ} (hk : k ≤ Fintype.card V) (ha : 2 * k ≤ Fintype.card V + a)
    (s : {s : Finset V // s.card = k}) : (generalizedKneserGraphComplIso hk ha s).val = s.valᶜ := by
  rfl

/-- Underlying finset of `(generalizedKneserGraphComplIso hk ha).symm t`. -/
@[simp, grind =] theorem generalizedKneserGraphComplIso_symm_apply_val [Fintype V] [DecidableEq V]
    {k a : ℕ} (hk : k ≤ Fintype.card V) (ha : 2 * k ≤ Fintype.card V + a)
    (t : {t : Finset V // t.card = Fintype.card V - k}) :
    ((generalizedKneserGraphComplIso hk ha).symm t).val = t.valᶜ := by rfl

end SymmetryAndFunctoriality

/-! ### 4. Concrete Examples -/

section Examples

/-- `generalizedKneserGraph (Fin 5) 2 0` equals the Petersen graph `kneserGraph (Fin 5) 2`
on `10` vertices. -/
theorem generalizedKneserGraph_fin_five_two_zero_eq_kneserGraph :
    generalizedKneserGraph (Fin 5) 2 0 = kneserGraph (Fin 5) 2 :=
  generalizedKneserGraph_zero_right (Fin 5) 2

/-- `generalizedKneserGraph (Fin 4) 2 1` is complete (`⊤`) on a `6`-vertex carrier. -/
theorem generalizedKneserGraph_fin_four_two_one_eq_top :
    generalizedKneserGraph (Fin 4) 2 1 = ⊤ :=
  generalizedKneserGraph_pred (Fin 4) (by decide)

/-- `generalizedKneserGraph (Fin 4) 3 1` is edgeless (`⊥`) on a `4`-vertex carrier
(`4 + 1 < 2 * 3`). -/
theorem generalizedKneserGraph_fin_four_three_one_eq_bot :
    generalizedKneserGraph (Fin 4) 3 1 = ⊥ :=
  generalizedKneserGraph_eq_bot_of_two_mul_gt_add (by decide)

/-- At the threshold `5 + 1 = 2 * 3`, `generalizedKneserGraph (Fin 5) 3 1` equals
`generalizedJohnsonGraph (Fin 5) 3 1`. -/
theorem generalizedKneserGraph_fin_five_three_one_eq_generalizedJohnsonGraph :
    generalizedKneserGraph (Fin 5) 3 1 = generalizedJohnsonGraph (Fin 5) 3 1 :=
  generalizedKneserGraph_eq_generalizedJohnsonGraph_of_card_eq (by decide)

/-- Complement duality gives
`generalizedKneserGraph (Fin 5) 3 1 ≃g generalizedKneserGraph (Fin 5) 2 0` (the Petersen graph).
-/
theorem nonempty_iso_generalizedKneserGraph_fin_five_three_one :
    Nonempty (generalizedKneserGraph (Fin 5) 3 1 ≃g generalizedKneserGraph (Fin 5) 2 0) :=
  ⟨generalizedKneserGraphComplIso (V := Fin 5) (k := 3) (a := 1) (by decide) (by decide)⟩

/-- In the non-complete, non-edgeless graph `generalizedKneserGraph (Fin 5) 3 1`, the subsets
`{0, 1, 2}` and `{0, 3, 4}` are adjacent. -/
theorem exists_generalizedKneserGraph_adj_nontrivial :
    ∃ s t : {s : Finset (Fin 5) // s.card = 3}, (generalizedKneserGraph (Fin 5) 3 1).Adj s t := by
  refine ⟨⟨{0, 1, 2}, by decide⟩, ⟨{0, 3, 4}, by decide⟩, ?_⟩
  rw [generalizedKneserGraph_adj]
  exact ⟨by decide, by decide⟩

/-- In the non-complete, non-edgeless graph `generalizedKneserGraph (Fin 5) 3 1`, the subsets
`{0, 1, 2}` and `{0, 1, 3}` are distinct and non-adjacent. -/
theorem exists_not_generalizedKneserGraph_adj_nontrivial :
    ∃ s t : {s : Finset (Fin 5) // s.card = 3},
      s ≠ t ∧ ¬ (generalizedKneserGraph (Fin 5) 3 1).Adj s t := by
  refine ⟨⟨{0, 1, 2}, by decide⟩, ⟨{0, 1, 3}, by decide⟩, by decide, ?_⟩
  rw [generalizedKneserGraph_adj]
  decide

end Examples

end SimpleGraph
