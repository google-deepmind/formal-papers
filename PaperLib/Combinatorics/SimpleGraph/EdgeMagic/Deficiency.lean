module

public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Extremal
public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Perfect
public import Mathlib.Data.ENat.Lattice

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Edge-Magic and Super Edge-Magic Deficiencies of Simple Graphs

Edge-magic deficiency $\mu(G) \in \mathbb{N}$ of Kotzig and Rosa (1970) and super edge-magic
deficiency $\mu_s(G) \in \mathbb{N} \cup \{\infty\}$ of Figueroa-Centeno, Ichishima, and
Muntaner-Batle (2002), together with isomorphism invariance, upward closure under adjoining
isolated vertices, zero characterizations, comparison and quantitative Kotzig--Rosa upper bounds,
and complete valence-set, perfection, and deficiency evaluations on the small complete graphs
$K_2$, $K_3$, and $K_4$ following López, Muntaner-Batle, and Rius-Font (2012, 2014), proved under
standard Lean axioms.

All definitions and theorems are formulated universe-polymorphically on canonical Mathlib
`SimpleGraph V` carriers with `[Fintype V]` and no extra decidability typeclasses on public
signatures.

## Main declarations

- **Deficiency invariants and basic API**:
  `SimpleGraph.edgeMagicDeficiency` ($\mu(G) \in \mathbb{N}$),
  `SimpleGraph.edgeMagicDeficiency_def`,
  `SimpleGraph.isEdgeMagic_addIsolated_edgeMagicDeficiency`,
  `SimpleGraph.edgeMagicDeficiency_le_of_isEdgeMagic`,
  `SimpleGraph.superEdgeMagicDeficiency` ($\mu_s(G) \in \mathbb{N} \cup \{\infty\}$),
  `SimpleGraph.superEdgeMagicDeficiency_def`,
  `SimpleGraph.superEdgeMagicDeficiency_le_of_isSuperEdgeMagic`,
  `SimpleGraph.le_superEdgeMagicDeficiency_iff`.
- **Isomorphism invariance, upward closure, zero characterizations, and bounds**:
  `SimpleGraph.Iso.sumBot`,
  `SimpleGraph.Iso.edgeMagicDeficiency_eq`,
  `SimpleGraph.Iso.superEdgeMagicDeficiency_eq`,
  `SimpleGraph.IsEdgeMagic.sum_bot`,
  `SimpleGraph.IsSuperEdgeMagic.sum_bot`,
  `SimpleGraph.isEdgeMagic_sum_bot_iff`,
  `SimpleGraph.isSuperEdgeMagic_sum_bot_iff`,
  `SimpleGraph.edgeMagicDeficiency_eq_zero_iff`,
  `SimpleGraph.superEdgeMagicDeficiency_eq_zero_iff`,
  `SimpleGraph.edgeMagicDeficiency_le_superEdgeMagicDeficiency`,
  `SimpleGraph.isSuperEdgeMagic_of_edgeSet_eq_empty`,
  `SimpleGraph.edgeMagicDeficiency_of_edgeSet_eq_empty`,
  `SimpleGraph.superEdgeMagicDeficiency_of_edgeSet_eq_empty`,
  `SimpleGraph.edgeMagicDeficiency_le_two_pow`.
- **Small complete graph evaluations**:
  `SimpleGraph.top_fin2_edgeMagic_witness` ($K_2$),
  `SimpleGraph.top_fin3_edgeMagic_witness` ($K_3$),
  `SimpleGraph.top_fin4_edgeMagic_witness` ($K_4$).

## References

* Yukio Takahashi, Francesc A. Muntaner-Batle, Rikio Ichishima, *Some results concerning the
  valences of (super) edge-magic graphs*, arXiv:2306.15986 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Edge-Magic and Super Edge-Magic Deficiencies -/

section Deficiencies

variable {V : Type*}

/-- The **edge-magic deficiency** $\mu(G) \in \mathbb{N}$ of a finite simple graph `G`: the
smallest `n : ℕ` such that `G ⊕g (⊥ : SimpleGraph (Fin n))` is edge-magic. -/
noncomputable def edgeMagicDeficiency (G : SimpleGraph V) [Fintype V] : ℕ :=
  sInf {n : ℕ | (G ⊕g (⊥ : SimpleGraph (Fin n))).IsEdgeMagic}

/-- The **super edge-magic deficiency** $\mu_s(G) \in \mathbb{N} \cup \{\infty\}$ of a finite
simple graph `G`: the infimum in `ℕ∞` of `n : ℕ` such that `G ⊕g (⊥ : SimpleGraph (Fin n))` is
super edge-magic (`⊤` when no such `n` exists). -/
noncomputable def superEdgeMagicDeficiency (G : SimpleGraph V) [Fintype V] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : (G ⊕g (⊥ : SimpleGraph (Fin n))).IsSuperEdgeMagic), (n : ℕ∞)

lemma edgeMagicDeficiency_def (G : SimpleGraph V) [Fintype V] :
    G.edgeMagicDeficiency = sInf {n : ℕ | (G ⊕g (⊥ : SimpleGraph (Fin n))).IsEdgeMagic} := by
  rfl

lemma superEdgeMagicDeficiency_def (G : SimpleGraph V) [Fintype V] :
    G.superEdgeMagicDeficiency =
      ⨅ (n : ℕ) (_ : (G ⊕g (⊥ : SimpleGraph (Fin n))).IsSuperEdgeMagic), (n : ℕ∞) := by
  rfl

/-- Adjoining `G.edgeMagicDeficiency` isolated vertices to any finite simple graph `G` yields an
edge-magic graph. -/
theorem isEdgeMagic_addIsolated_edgeMagicDeficiency (G : SimpleGraph V) [Fintype V] :
    (G ⊕g (⊥ : SimpleGraph (Fin G.edgeMagicDeficiency))).IsEdgeMagic :=
  Nat.sInf_mem (s := {n : ℕ | (G ⊕g (⊥ : SimpleGraph (Fin n))).IsEdgeMagic})
    G.exists_isEdgeMagic_addIsolated

/-- If adjoining `n` isolated vertices to `G` yields an edge-magic graph, then
`G.edgeMagicDeficiency ≤ n`. -/
lemma edgeMagicDeficiency_le_of_isEdgeMagic {G : SimpleGraph V} [Fintype V] {n : ℕ}
    (hn : (G ⊕g (⊥ : SimpleGraph (Fin n))).IsEdgeMagic) : G.edgeMagicDeficiency ≤ n :=
  Nat.sInf_le hn

/-- If adjoining `n` isolated vertices to `G` yields a super edge-magic graph, then
`G.superEdgeMagicDeficiency ≤ n`. -/
lemma superEdgeMagicDeficiency_le_of_isSuperEdgeMagic {G : SimpleGraph V} [Fintype V] {n : ℕ}
    (hn : (G ⊕g (⊥ : SimpleGraph (Fin n))).IsSuperEdgeMagic) :
    G.superEdgeMagicDeficiency ≤ n :=
  iInf₂_le n hn

/-- Lower-bound characterization of `G.superEdgeMagicDeficiency` in `ℕ∞`. -/
theorem le_superEdgeMagicDeficiency_iff {G : SimpleGraph V} [Fintype V] {c : ℕ∞} :
    c ≤ G.superEdgeMagicDeficiency ↔
      ∀ n : ℕ, (G ⊕g (⊥ : SimpleGraph (Fin n))).IsSuperEdgeMagic → c ≤ (n : ℕ∞) := by
  rw [superEdgeMagicDeficiency_def, le_iInf₂_iff]

end Deficiencies

/-! ### 2. Isomorphism Invariance, Upward Closure, Zero Characterizations, and Bounds -/

section DeficiencyProps

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private def isoSumLeftEmpty (G : SimpleGraph V) (W : Type*) [IsEmpty W] :
    (G ⊕g (⊥ : SimpleGraph W)) ≃g G where
  toEquiv := Equiv.sumEmpty V W
  map_rel_iff' := by
    rintro (u | u) (v | v)
    · exact Iff.rfl
    · exact isEmptyElim v
    · exact isEmptyElim u
    · exact isEmptyElim u

/-- A graph isomorphism `G ≃g H` extends to an isomorphism `G ⊕g ⊥ ≃g H ⊕g ⊥` after adjoining
`n` isolated vertices. -/
def Iso.sumBot (φ : G ≃g H) (n : ℕ) :
    (G ⊕g (⊥ : SimpleGraph (Fin n))) ≃g (H ⊕g (⊥ : SimpleGraph (Fin n))) where
  toEquiv := φ.toEquiv.sumCongr (Equiv.refl (Fin n))
  map_rel_iff' := by
    rintro (u | i) (v | j) <;> simp [φ.map_rel_iff]

@[simp, grind =]
lemma Iso.sumBot_apply_inl (φ : G ≃g H) (n : ℕ) (u : V) :
    φ.sumBot n (.inl u) = .inl (φ u) := by
  rfl

@[simp, grind =]
lemma Iso.sumBot_apply_inr (φ : G ≃g H) (n : ℕ) (i : Fin n) :
    φ.sumBot n (.inr i) = .inr i := by
  rfl

@[simp, grind =]
lemma Iso.sumBot_symm (φ : G ≃g H) (n : ℕ) :
    (φ.sumBot n).symm = φ.symm.sumBot n := by
  ext x
  cases x <;> rfl

private def isoSumBotAssoc (G : SimpleGraph V) (a b : ℕ) :
    ((G ⊕g (⊥ : SimpleGraph (Fin a))) ⊕g (⊥ : SimpleGraph (Fin b))) ≃g
      (G ⊕g (⊥ : SimpleGraph (Fin (a + b)))) where
  toEquiv := (Equiv.sumAssoc V (Fin a) (Fin b)).trans ((Equiv.refl V).sumCongr finSumFinEquiv)
  map_rel_iff' := by
    rintro ((u | i) | i) ((v | j) | j) <;> simp

private lemma ncard_edgeSet_sum_bot (G : SimpleGraph V) (W : Type*) :
    (G ⊕g (⊥ : SimpleGraph W)).edgeSet.ncard = G.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  have : IsEmpty (⊥ : SimpleGraph W).edgeSet :=
    ⟨fun ⟨e, he⟩ ↦ by induction e using Sym2.ind with | _ _ _ => exact he⟩
  exact Nat.card_congr (edgeSetSumEquiv.trans (Equiv.sumEmpty _ _))

/-- Graph isomorphisms preserve `edgeMagicDeficiency`. -/
theorem Iso.edgeMagicDeficiency_eq [Fintype V] [Fintype W] (φ : G ≃g H) :
    G.edgeMagicDeficiency = H.edgeMagicDeficiency := by
  simp only [edgeMagicDeficiency_def]
  congr 1; ext n
  exact (φ.sumBot n).isEdgeMagic_iff

/-- Graph isomorphisms preserve `superEdgeMagicDeficiency`. -/
theorem Iso.superEdgeMagicDeficiency_eq [Fintype V] [Fintype W] (φ : G ≃g H) :
    G.superEdgeMagicDeficiency = H.superEdgeMagicDeficiency := by
  simp only [superEdgeMagicDeficiency_def]
  refine iInf_congr fun n ↦ ?_
  rw [(φ.sumBot n).isSuperEdgeMagic_iff]

/-- Upward closure for edge-magic graphs: adjoining isolated vertices preserves `IsEdgeMagic`. -/
theorem IsEdgeMagic.sum_bot [Fintype V] (hG : G.IsEdgeMagic) (m : ℕ) :
    (G ⊕g (⊥ : SimpleGraph (Fin m))).IsEdgeMagic := by
  obtain ⟨f, k, hf⟩ := isEdgeMagic_iff.mp hG
  let eEdge : (G ⊕g (⊥ : SimpleGraph (Fin m))).edgeSet ≃ G.edgeSet :=
    have : IsEmpty (⊥ : SimpleGraph (Fin m)).edgeSet :=
      ⟨fun ⟨e, he⟩ ↦ by induction e using Sym2.ind with | _ _ _ => exact he⟩
    edgeSetSumEquiv.trans (Equiv.sumEmpty _ _)
  let f' : (V ⊕ Fin m) ⊕ (G ⊕g (⊥ : SimpleGraph (Fin m))).edgeSet → ℕ :=
    Sum.elim
      (Sum.elim (fun v ↦ f (.inl v)) (fun i ↦ Fintype.card V + G.edgeSet.ncard + i.val + 1))
      (fun e ↦ f (.inr (eEdge e)))
  refine isEdgeMagic_iff.mpr ⟨f', k, isEdgeMagicLabeling_iff.mpr ⟨?_, ?_⟩⟩
  · rw [Fintype.card_sum, Fintype.card_fin, ncard_edgeSet_sum_bot]
    set p := Fintype.card V
    set q := G.edgeSet.ncard
    refine ⟨?_, ?_, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    · rintro ((v | i) | e) _
      · have := hf.one_le (.inl v); have := hf.le_card_add_ncard (.inl v)
        change 1 ≤ f (.inl v) ∧ f (.inl v) ≤ p + m + q; omega
      · have := i.isLt
        change 1 ≤ p + q + i.val + 1 ∧ p + q + i.val + 1 ≤ p + m + q; omega
      · have := hf.one_le (.inr (eEdge e)); have := hf.le_card_add_ncard (.inr (eEdge e))
        change 1 ≤ f (.inr (eEdge e)) ∧ f (.inr (eEdge e)) ≤ p + m + q; omega
    · rintro ((v₁ | i₁) | e₁) _ ((v₂ | i₂) | e₂) _ hxy
      · exact congrArg (Sum.inl ∘ Sum.inl) (Sum.inl_injective (hf.injective hxy))
      · have := hf.le_card_add_ncard (.inl v₁)
        change f (.inl v₁) = p + q + i₂.val + 1 at hxy; omega
      · exact (Sum.inl_ne_inr (hf.injective hxy)).elim
      · have := hf.le_card_add_ncard (.inl v₂)
        change p + q + i₁.val + 1 = f (.inl v₂) at hxy; omega
      · change p + q + i₁.val + 1 = p + q + i₂.val + 1 at hxy
        exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by omega))
      · have := hf.le_card_add_ncard (.inr (eEdge e₂))
        change p + q + i₁.val + 1 = f (.inr (eEdge e₂)) at hxy; omega
      · exact (Sum.inr_ne_inl (hf.injective hxy)).elim
      · have := hf.le_card_add_ncard (.inr (eEdge e₁))
        change f (.inr (eEdge e₁)) = p + q + i₂.val + 1 at hxy; omega
      · exact congrArg Sum.inr (eEdge.injective (Sum.inr_injective (hf.injective hxy)))
    · by_cases hle : y ≤ p + q
      · obtain ⟨x, _, hx⟩ := hf.surjOn ⟨hy1, hle⟩
        cases x with
        | inl v => exact ⟨.inl (.inl v), trivial, hx⟩
        | inr e => exact ⟨.inr (eEdge.symm e), trivial, by
            change f (.inr (eEdge (eEdge.symm e))) = y; rw [eEdge.apply_symm_apply]; exact hx⟩
      · refine ⟨.inl (.inr ⟨y - (p + q + 1), by omega⟩), trivial, ?_⟩
        change p + q + (y - (p + q + 1)) + 1 = y; omega
  · rintro (u | i) (v | j) huv
    · have heq : eEdge ⟨s(.inl u, .inl v), huv⟩ = ⟨s(u, v), huv⟩ := Subtype.ext rfl
      change f (.inl u) + f (.inl v) + f (.inr (eEdge ⟨s(.inl u, .inl v), huv⟩)) = k
      rw [heq]; exact hf.edge_sum huv
    · exact absurd huv (by simp)
    · exact absurd huv (by simp)
    · exact absurd huv (by simp)

/-- Upward closure for super edge-magic graphs: adjoining `m` isolated vertices preserves
`IsSuperEdgeMagic` (shifting edge labels and the valence upward by `m`). -/
theorem IsSuperEdgeMagic.sum_bot [Fintype V] (hG : G.IsSuperEdgeMagic) (m : ℕ) :
    (G ⊕g (⊥ : SimpleGraph (Fin m))).IsSuperEdgeMagic := by
  obtain ⟨f, k, hf⟩ := isSuperEdgeMagic_iff.mp hG
  have hfe := hf.toIsEdgeMagicLabeling
  let eEdge : (G ⊕g (⊥ : SimpleGraph (Fin m))).edgeSet ≃ G.edgeSet :=
    have : IsEmpty (⊥ : SimpleGraph (Fin m)).edgeSet :=
      ⟨fun ⟨e, he⟩ ↦ by induction e using Sym2.ind with | _ _ _ => exact he⟩
    edgeSetSumEquiv.trans (Equiv.sumEmpty _ _)
  let f' : (V ⊕ Fin m) ⊕ (G ⊕g (⊥ : SimpleGraph (Fin m))).edgeSet → ℕ :=
    Sum.elim
      (Sum.elim (fun v ↦ f (.inl v)) (fun i ↦ Fintype.card V + i.val + 1))
      (fun e ↦ f (.inr (eEdge e)) + m)
  refine isSuperEdgeMagic_iff.mpr
    ⟨f', k + m, isSuperEdgeMagicLabeling_iff.mpr ⟨isEdgeMagicLabeling_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · rw [Fintype.card_sum, Fintype.card_fin, ncard_edgeSet_sum_bot]
    set p := Fintype.card V
    set q := G.edgeSet.ncard
    refine ⟨?_, ?_, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    · rintro ((v | i) | e) _
      · have := hf.one_le_vertex v; have := hf.vertex_le_card v
        change 1 ≤ f (.inl v) ∧ f (.inl v) ≤ p + m + q; omega
      · have := i.isLt
        change 1 ≤ p + i.val + 1 ∧ p + i.val + 1 ≤ p + m + q; omega
      · have := hf.card_lt_edge (eEdge e); have := hfe.le_card_add_ncard (.inr (eEdge e))
        change 1 ≤ f (.inr (eEdge e)) + m ∧ f (.inr (eEdge e)) + m ≤ p + m + q; omega
    · rintro ((v₁ | i₁) | e₁) _ ((v₂ | i₂) | e₂) _ hxy
      · exact congrArg (Sum.inl ∘ Sum.inl) (Sum.inl_injective (hfe.injective hxy))
      · have := hf.vertex_le_card v₁
        change f (.inl v₁) = p + i₂.val + 1 at hxy; omega
      · have := hf.vertex_le_card v₁; have := hf.card_lt_edge (eEdge e₂)
        change f (.inl v₁) = f (.inr (eEdge e₂)) + m at hxy; omega
      · have := hf.vertex_le_card v₂
        change p + i₁.val + 1 = f (.inl v₂) at hxy; omega
      · change p + i₁.val + 1 = p + i₂.val + 1 at hxy
        exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by omega))
      · have := hf.card_lt_edge (eEdge e₂); have := i₁.isLt
        change p + i₁.val + 1 = f (.inr (eEdge e₂)) + m at hxy; omega
      · have := hf.vertex_le_card v₂; have := hf.card_lt_edge (eEdge e₁)
        change f (.inr (eEdge e₁)) + m = f (.inl v₂) at hxy; omega
      · have := hf.card_lt_edge (eEdge e₁); have := i₂.isLt
        change f (.inr (eEdge e₁)) + m = p + i₂.val + 1 at hxy; omega
      · change f (.inr (eEdge e₁)) + m = f (.inr (eEdge e₂)) + m at hxy
        exact congrArg Sum.inr (eEdge.injective (Sum.inr_injective (hfe.injective (by omega))))
    · by_cases h1 : y ≤ p
      · obtain ⟨v, _, hv⟩ := hf.bijOn_vertex.2.2 ⟨hy1, h1⟩
        exact ⟨.inl (.inl v), trivial, hv⟩
      · by_cases h2 : y ≤ p + m
        · refine ⟨.inl (.inr ⟨y - (p + 1), by omega⟩), trivial, ?_⟩
          change p + (y - (p + 1)) + 1 = y; omega
        · obtain ⟨e, _, he⟩ := hf.bijOn_edge.2.2
            (show y - m ∈ Set.Icc (p + 1) (p + q) from ⟨by omega, by omega⟩)
          exact ⟨.inr (eEdge.symm e), trivial, by
            change f (.inr (eEdge (eEdge.symm e))) + m = y
            rw [eEdge.apply_symm_apply]; change f (.inr e) = y - m at he; omega⟩
  · rintro (u | i) (v | j) huv
    · have heq : eEdge ⟨s(.inl u, .inl v), huv⟩ = ⟨s(u, v), huv⟩ := Subtype.ext rfl
      change f (.inl u) + f (.inl v) + (f (.inr (eEdge ⟨s(.inl u, .inl v), huv⟩)) + m) = k + m
      rw [heq]; have := hfe.edge_sum huv; omega
    · exact absurd huv (by simp)
    · exact absurd huv (by simp)
    · exact absurd huv (by simp)
  · rintro (v | i)
    · rw [Fintype.card_sum, Fintype.card_fin]
      have := hf.vertex_le_card v; change f (.inl v) ≤ Fintype.card V + m; omega
    · rw [Fintype.card_sum, Fintype.card_fin]
      have := i.isLt; change Fintype.card V + i.val + 1 ≤ Fintype.card V + m; omega

/-- Adjoining `n` isolated vertices to `G` yields an edge-magic graph if and only if
`G.edgeMagicDeficiency ≤ n`. -/
theorem isEdgeMagic_sum_bot_iff [Fintype V] (n : ℕ) :
    (G ⊕g (⊥ : SimpleGraph (Fin n))).IsEdgeMagic ↔ G.edgeMagicDeficiency ≤ n := by
  refine ⟨G.edgeMagicDeficiency_le_of_isEdgeMagic, fun hle ↦ ?_⟩
  have hmem := G.isEdgeMagic_addIsolated_edgeMagicDeficiency
  have hsum := hmem.sum_bot (n - G.edgeMagicDeficiency)
  have hiso := isoSumBotAssoc G G.edgeMagicDeficiency (n - G.edgeMagicDeficiency)
  rw [Nat.add_sub_cancel' hle] at hiso
  exact hiso.isEdgeMagic_iff.mp hsum

/-- Adjoining `n` isolated vertices to `G` yields a super edge-magic graph if and only if
`G.superEdgeMagicDeficiency ≤ (n : ℕ∞)`. -/
theorem isSuperEdgeMagic_sum_bot_iff [Fintype V] (n : ℕ) :
    (G ⊕g (⊥ : SimpleGraph (Fin n))).IsSuperEdgeMagic ↔ G.superEdgeMagicDeficiency ≤ n := by
  refine ⟨G.superEdgeMagicDeficiency_le_of_isSuperEdgeMagic, fun hle ↦ ?_⟩
  by_contra hnot
  have hlt : ∀ m : ℕ, (G ⊕g (⊥ : SimpleGraph (Fin m))).IsSuperEdgeMagic → n < m := fun m hm ↦ by
    by_contra hmn
    have hmn' : m ≤ n := not_lt.mp hmn
    have hsum := hm.sum_bot (n - m)
    have hiso := isoSumBotAssoc G m (n - m)
    rw [Nat.add_sub_cancel' hmn'] at hiso
    exact hnot (hiso.isSuperEdgeMagic_iff.mp hsum)
  have hbound : ((n + 1 : ℕ) : ℕ∞) ≤ G.superEdgeMagicDeficiency :=
    G.le_superEdgeMagicDeficiency_iff.mpr fun m hm ↦ Nat.cast_le.mpr (hlt m hm)
  have hbad := hbound.trans hle
  norm_cast at hbad
  omega

/-- A finite simple graph `G` has edge-magic deficiency `0` if and only if `G` is edge-magic. -/
@[simp, grind =]
theorem edgeMagicDeficiency_eq_zero_iff [Fintype V] :
    G.edgeMagicDeficiency = 0 ↔ G.IsEdgeMagic := by
  rw [← (isoSumLeftEmpty G (Fin 0)).isEdgeMagic_iff, isEdgeMagic_sum_bot_iff, Nat.le_zero]

/-- A finite simple graph `G` has super edge-magic deficiency `0` if and only if `G` is super
edge-magic. -/
@[simp, grind =]
theorem superEdgeMagicDeficiency_eq_zero_iff [Fintype V] :
    G.superEdgeMagicDeficiency = 0 ↔ G.IsSuperEdgeMagic := by
  rw [← (isoSumLeftEmpty G (Fin 0)).isSuperEdgeMagic_iff, isSuperEdgeMagic_sum_bot_iff]
  simp

/-- The edge-magic deficiency never exceeds the super edge-magic deficiency in `ℕ∞`. -/
theorem edgeMagicDeficiency_le_superEdgeMagicDeficiency [Fintype V] :
    (G.edgeMagicDeficiency : ℕ∞) ≤ G.superEdgeMagicDeficiency :=
  G.le_superEdgeMagicDeficiency_iff.mpr fun _n hn ↦
    Nat.cast_le.mpr (G.edgeMagicDeficiency_le_of_isEdgeMagic hn.isEdgeMagic)

/-- Every edgeless finite simple graph is super edge-magic. -/
theorem isSuperEdgeMagic_of_edgeSet_eq_empty [Fintype V] (he : G.edgeSet = ∅) :
    G.IsSuperEdgeMagic := by
  have he' : ∀ u v, ¬ G.Adj u v := fun u v huv ↦ by
    have : s(u, v) ∈ G.edgeSet := huv
    rw [he] at this; exact this
  let eV := Fintype.equivFin V
  have hq : G.edgeSet.ncard = 0 := by rw [he, Set.ncard_empty]
  let f : V ⊕ G.edgeSet → ℕ := Sum.elim (fun v ↦ (eV v).val + 1)
    (fun ⟨e, h⟩ ↦ by exfalso; rw [he] at h; exact h)
  refine isSuperEdgeMagic_iff.mpr ⟨f, 0, isSuperEdgeMagicLabeling_iff.mpr
    ⟨isEdgeMagicLabeling_iff.mpr ⟨?_, fun u v huv ↦ (he' u v huv).elim⟩, ?_⟩⟩
  · rw [hq, add_zero]
    refine ⟨?_, ?_, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    · rintro (v | ⟨e, h⟩) _
      · exact ⟨Nat.succ_pos _, (eV v).isLt⟩
      · rw [he] at h; exact h.elim
    · rintro (u | ⟨e₁, h₁⟩) _ (v | ⟨e₂, h₂⟩) _ huv
      · exact congrArg Sum.inl (eV.injective (Fin.ext (by
          change (eV u).val + 1 = (eV v).val + 1 at huv; omega)))
      · rw [he] at h₂; exact h₂.elim
      · rw [he] at h₁; exact h₁.elim
      · rw [he] at h₁; exact h₁.elim
    · refine ⟨.inl (eV.symm ⟨y - 1, by omega⟩), trivial, ?_⟩
      change (eV (eV.symm ⟨y - 1, _⟩)).val + 1 = y
      rw [Equiv.apply_symm_apply]; dsimp only; omega
  · intro v; have := (eV v).isLt; change (eV v).val + 1 ≤ Fintype.card V; omega

/-- Every edgeless finite simple graph has edge-magic deficiency `0`. -/
theorem edgeMagicDeficiency_of_edgeSet_eq_empty [Fintype V] (he : G.edgeSet = ∅) :
    G.edgeMagicDeficiency = 0 :=
  G.edgeMagicDeficiency_eq_zero_iff.mpr (G.isSuperEdgeMagic_of_edgeSet_eq_empty he).isEdgeMagic

/-- Every edgeless finite simple graph has super edge-magic deficiency `0`. -/
theorem superEdgeMagicDeficiency_of_edgeSet_eq_empty [Fintype V] (he : G.edgeSet = ∅) :
    G.superEdgeMagicDeficiency = 0 :=
  G.superEdgeMagicDeficiency_eq_zero_iff.mpr (G.isSuperEdgeMagic_of_edgeSet_eq_empty he)

/-- **Kotzig--Rosa (1970)** (quantitative deficiency bound): every finite simple graph `G` with at
least one edge satisfies `G.edgeMagicDeficiency ≤ 2 ^ (|V| + 1) - 3 - |V| - |E|`. -/
theorem edgeMagicDeficiency_le_two_pow [Fintype V] (hne : G.edgeSet.Nonempty) :
    G.edgeMagicDeficiency ≤ 2 ^ (Fintype.card V + 1) - 3 - Fintype.card V - G.edgeSet.ncard := by
  obtain ⟨n, hn, hem⟩ := G.exists_isEdgeMagic_addIsolated_le_two_pow hne
  exact (G.edgeMagicDeficiency_le_of_isEdgeMagic hem).trans hn

end DeficiencyProps

/-! ### 3. Concrete Evaluations on Small Complete Graphs: K₂, K₃, and K₄ -/

section Witnesses

private lemma edgeSet_ncard_top_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset]

private lemma bijOn_of_inj_mapsTo {α : Type*} [Fintype α] {m : ℕ} (hcard : Fintype.card α = m)
    {h : α → ℕ} (hinj : Function.Injective h) (hmem : ∀ x, h x ∈ Set.Icc 1 m) :
    Set.BijOn h Set.univ (Set.Icc 1 m) := by
  have hmaps : Set.MapsTo h Set.univ (Set.Icc 1 m) := fun x _ ↦ hmem x
  have hinjOn : Set.InjOn h Set.univ := Set.injOn_univ.mpr hinj
  have hc : (Set.Icc 1 m).ncard ≤ (h '' Set.univ).ncard := by
    rw [hinjOn.ncard_image, Set.ncard_univ, Nat.card_eq_fintype_card, hcard, Set.ncard_Icc_nat]
    omega
  exact ⟨hmaps, hinjOn,
    (Set.eq_of_subset_of_ncard_le hmaps.image_subset hc (Set.finite_Icc _ _)).symm.subset⟩

private lemma bijOn_fin_succ {n : ℕ} (h : Fin n → ℕ) (hinj : Function.Injective h)
    (hmem : ∀ i, h i ∈ Set.Icc 1 n) : Set.BijOn h Set.univ (Set.Icc 1 n) :=
  bijOn_of_inj_mapsTo (Fintype.card_fin n) hinj hmem

private lemma sum_univ_eq_sum_Icc_of_bijOn {α : Type*} [Fintype α] {m : ℕ} {g : α → ℕ}
    (hg : Set.BijOn g Set.univ (Set.Icc 1 m)) :
    ∑ x : α, g x = ∑ i ∈ Finset.Icc 1 m, i :=
  Finset.sum_bij (fun x _ ↦ g x) (fun _ _ ↦ Finset.mem_Icc.mpr (hg.mapsTo trivial))
    (fun _ _ _ _ h ↦ hg.injOn trivial trivial h)
    (fun _ hy ↦ let ⟨x, _, hx⟩ := hg.2.2 (Finset.mem_Icc.mp hy); ⟨x, Finset.mem_univ x, hx⟩)
    (fun _ _ ↦ rfl)

private lemma superEdgeMagicValenceCandidates_eq_singleton_of_deg {n d : ℕ}
    {G : SimpleGraph (Fin n)} (hne : G.edgeSet.Nonempty)
    (hdeg : ∀ u : Fin n, (G.neighborSet u).ncard = d) :
    G.superEdgeMagicValenceCandidates =
      {((d * ∑ i ∈ Finset.Icc 1 n, i +
          ∑ i ∈ Finset.Icc (n + 1) (n + G.edgeSet.ncard), i : ℕ) : ℚ) / G.edgeSet.ncard} := by
  ext r
  simp only [mem_superEdgeMagicValenceCandidates_iff, Fintype.card_fin, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, g, hg, rfl⟩
    have hs : ∑ u : Fin n, (G.neighborSet u).ncard * g u = d * ∑ i ∈ Finset.Icc 1 n, i := by
      calc ∑ u : Fin n, (G.neighborSet u).ncard * g u
          = ∑ u : Fin n, d * g u := Finset.sum_congr rfl fun u _ ↦ by rw [hdeg u]
        _ = d * ∑ u : Fin n, g u := (Finset.mul_sum _ _ _).symm
        _ = d * ∑ i ∈ Finset.Icc 1 n, i := by rw [sum_univ_eq_sum_Icc_of_bijOn hg]
    rw [hs]
  · rintro rfl
    have hv0 : Set.BijOn (fun i : Fin n ↦ i.val + 1) Set.univ (Set.Icc 1 n) :=
      bijOn_fin_succ _ (fun a b h ↦ Fin.ext (by omega)) fun i ↦ ⟨Nat.succ_pos _, i.isLt⟩
    refine ⟨hne, fun i ↦ i.val + 1, hv0, ?_⟩
    have hs : ∑ u : Fin n, (G.neighborSet u).ncard * (u.val + 1) =
        d * ∑ i ∈ Finset.Icc 1 n, i := by
      calc ∑ u : Fin n, (G.neighborSet u).ncard * (u.val + 1)
          = ∑ u : Fin n, d * (u.val + 1) := Finset.sum_congr rfl fun u _ ↦ by rw [hdeg u]
        _ = d * ∑ u : Fin n, (u.val + 1) := (Finset.mul_sum _ _ _).symm
        _ = d * ∑ i ∈ Finset.Icc 1 n, i := by rw [sum_univ_eq_sum_Icc_of_bijOn hv0]
    rw [hs]

private lemma sum_adj_of_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {u v : V}
    (h : G.Adj u v) : (G ⊕g H).Adj (.inl u) (.inl v) := by
  simpa using h

/-- Complete evaluation for **$K_2$** (`⊤` on `Fin 2`): all six candidate, interval, and realized
valence sets equal `{6}`, and $K_2$ is both perfect super edge-magic and perfect edge-magic with
`edgeMagicDeficiency = 0` and `superEdgeMagicDeficiency = 0`. -/
theorem top_fin2_edgeMagic_witness :
    let K2 : SimpleGraph (Fin 2) := ⊤
    K2.superEdgeMagicValenceCandidates = {6} ∧
    K2.superEdgeMagicInterval = {6} ∧
    K2.superEdgeMagicValences = {6} ∧
    K2.edgeMagicValenceCandidates = {6} ∧
    K2.edgeMagicInterval = {6} ∧
    K2.edgeMagicValences = {6} ∧
    K2.IsPerfectSuperEdgeMagic ∧
    K2.IsPerfectEdgeMagic ∧
    K2.edgeMagicDeficiency = 0 ∧
    K2.superEdgeMagicDeficiency = 0 := by
  intro K2
  have hne : K2.edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  have hq : K2.edgeSet.ncard = 1 := by rw [edgeSet_ncard_top_fin]; decide
  have hdeg : ∀ u : Fin 2, (K2.neighborSet u).ncard = 1 := fun u ↦ by
    rw [K2.ncard_neighborSet]; fin_cases u <;> decide
  have hS : K2.superEdgeMagicValenceCandidates = {6} := by
    rw [superEdgeMagicValenceCandidates_eq_singleton_of_deg hne hdeg, hq]
    have h1 : ∑ i ∈ Finset.Icc 1 2, i = 3 := by decide
    have h2 : ∑ i ∈ Finset.Icc (2 + 1) (2 + 1), i = 3 := by decide
    rw [h1, h2]; norm_num
  have hI : K2.superEdgeMagicInterval = {6} := by
    ext k
    simp only [mem_superEdgeMagicInterval_iff, hS, Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun ⟨h1, h2⟩ ↦ by exact_mod_cast le_antisymm h2 h1, fun hk ↦ by subst hk; norm_num⟩
  have hT : K2.edgeMagicValenceCandidates = {6} := by
    ext r; simp only [mem_edgeMagicValenceCandidates_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, g, hg, rfl⟩
      have : Fintype K2.edgeSet := inferInstance
      rw [Fintype.card_fin, hq] at hg
      have hs : ∑ u : Fin 2, (K2.neighborSet u).ncard * g (.inl u) + K2.edgeLabelSum g = 6 := by
        have h1 : ∑ u : Fin 2, (K2.neighborSet u).ncard * g (.inl u) = ∑ u : Fin 2, g (.inl u) :=
          Finset.sum_congr rfl fun u _ ↦ by rw [hdeg u, one_mul]
        rw [h1, K2.edgeLabelSum_eq_sum, ← Fintype.sum_sum_type, sum_univ_eq_sum_Icc_of_bijOn hg]
        decide
      rw [hq, hs]; norm_num
    · rintro rfl
      exact (K2.mem_edgeMagicValenceCandidates_iff 6).mp
        (K2.superEdgeMagicValenceCandidates_subset_edgeMagicValenceCandidates
          (by rw [hS]; exact Set.mem_singleton 6))
  have hLam : K2.edgeMagicInterval = {6} := by
    ext k
    simp only [mem_edgeMagicInterval_iff, hT, Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun ⟨h1, h2⟩ ↦ by exact_mod_cast le_antisymm h2 h1, fun hk ↦ by subst hk; norm_num⟩
  let v0 : Fin 2 → ℕ := fun i ↦ i.val + 1
  have hv0 : Set.BijOn v0 Set.univ (Set.Icc 1 (Fintype.card (Fin 2))) :=
    bijOn_fin_succ v0 (fun a b h ↦ Fin.ext (by dsimp [v0] at h; omega))
      fun i ↦ ⟨Nat.succ_pos _, i.isLt⟩
  have hsums0 : K2.inducedEdgeSums v0 = Set.Icc 3 (3 + K2.edgeSet.ncard - 1) := by
    rw [hq]; ext s; simp only [mem_inducedEdgeSums_iff, Set.mem_Icc]
    constructor
    · rintro ⟨u, w, huw, rfl⟩; fin_cases u <;> fin_cases w <;> simp_all [K2, v0]
    · rintro ⟨hs1, hs2⟩; refine ⟨0, 1, by decide, ?_⟩; dsimp [v0]; omega
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    K2.exists_isSuperEdgeMagicLabeling_of_inducedEdgeSums_eq_Icc hne hv0 hsums0
  rw [Fintype.card_fin, hq] at hF
  have h6s : 6 ∈ K2.superEdgeMagicValences := hF.valence_mem_valences hne
  have hsig : K2.superEdgeMagicValences = {6} :=
    Set.Subset.antisymm (hI ▸ K2.superEdgeMagicValences_subset_superEdgeMagicInterval)
      (Set.singleton_subset_iff.mpr h6s)
  have htau : K2.edgeMagicValences = {6} :=
    Set.Subset.antisymm (hLam ▸ K2.edgeMagicValences_subset_edgeMagicInterval)
      (Set.singleton_subset_iff.mpr (K2.superEdgeMagicValences_subset_edgeMagicValences h6s))
  have hpsem : K2.IsPerfectSuperEdgeMagic :=
    isPerfectSuperEdgeMagic_iff.mpr
      ⟨hne, isSuperEdgeMagic_iff.mpr ⟨F, 6, hF⟩, hsig.trans hI.symm⟩
  have hpem : K2.IsPerfectEdgeMagic :=
    isPerfectEdgeMagic_iff.mpr
      ⟨hne, isEdgeMagic_iff.mpr ⟨F, 6, hF.toIsEdgeMagicLabeling⟩, htau.trans hLam.symm⟩
  exact ⟨hS, hI, hsig, hT, hLam, htau, hpsem, hpem,
    K2.edgeMagicDeficiency_eq_zero_iff.mpr hpem.isEdgeMagic,
    K2.superEdgeMagicDeficiency_eq_zero_iff.mpr hpsem.isSuperEdgeMagic⟩

private lemma exists_top_fin3_isEdgeMagicLabeling_ten :
    ∃ f, (⊤ : SimpleGraph (Fin 3)).IsEdgeMagicLabeling f 10 := by
  let K3 : SimpleGraph (Fin 3) := ⊤
  have hq : K3.edgeSet.ncard = 3 := by rw [edgeSet_ncard_top_fin]; decide
  let eSum : K3.edgeSet → ℕ := fun e ↦
    Sym2.lift ⟨fun u v ↦ (2 * u.val + 1) + (2 * v.val + 1), fun _ _ ↦ Nat.add_comm _ _⟩ e.val
  let edgeVal : Fin 3 ⊕ K3.edgeSet → ℕ :=
    Sum.elim (fun u ↦ 2 * u.val + 1) (fun e ↦ 10 - eSum e)
  have hedge_even : ∀ e : K3.edgeSet, ∃ m ∈ ({1, 2, 3} : Set ℕ), edgeVal (.inr e) = 2 * m := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := he
      fin_cases a <;> fin_cases b <;>
        first | exact (hab rfl).elim |
          (dsimp [edgeVal, eSum]; first
            | exact ⟨3, by simp, rfl⟩
            | exact ⟨2, by simp, rfl⟩
            | exact ⟨1, by simp, rfl⟩)
  have hedgeVal_bij : Set.BijOn edgeVal Set.univ
      (Set.Icc 1 (Fintype.card (Fin 3) + K3.edgeSet.ncard)) := by
    refine bijOn_of_inj_mapsTo ?_ ?_ ?_
    · rw [Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hq]
    · rintro (u | e₁) (v | e₂) hxy
      · apply congrArg Sum.inl; dsimp [edgeVal] at hxy; exact Fin.ext (by omega)
      · obtain ⟨m, -, hm⟩ := hedge_even e₂; rw [hm] at hxy; dsimp [edgeVal] at hxy; omega
      · obtain ⟨m, -, hm⟩ := hedge_even e₁; rw [hm] at hxy; dsimp [edgeVal] at hxy; omega
      · apply congrArg Sum.inr; rcases e₁ with ⟨e₁, h₁⟩; rcases e₂ with ⟨e₂, h₂⟩; apply Subtype.ext
        induction e₁ using Sym2.ind with | _ a b =>
          induction e₂ using Sym2.ind with | _ c d =>
            have hab : a.val ≠ b.val := fun h ↦ h₁ (Fin.ext h)
            have hcd : c.val ≠ d.val := fun h ↦ h₂ (Fin.ext h)
            have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
            dsimp [edgeVal, eSum] at hxy
            change s(a, b) = s(c, d)
            rcases (by omega : (a.val = c.val ∧ b.val = d.val) ∨
                (a.val = d.val ∧ b.val = c.val)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [Fin.ext h1, Fin.ext h2]
            · rw [Fin.ext h1, Fin.ext h2]; exact Sym2.eq_swap
    · rintro (u | e)
      · rw [Fintype.card_fin, hq]; fin_cases u <;> decide
      · rw [Fintype.card_fin, hq]
        obtain ⟨m, hm, heq⟩ := hedge_even e; rw [heq]; rcases hm with rfl | rfl | rfl <;> decide
  refine ⟨edgeVal, isEdgeMagicLabeling_iff.mpr ⟨hedgeVal_bij, fun u v huv ↦ ?_⟩⟩
  have huv_ne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  have hu := u.isLt; have hv := v.isLt
  change (2 * u.val + 1) + (2 * v.val + 1) + (10 - ((2 * u.val + 1) + (2 * v.val + 1))) = 10
  omega

/-- Complete evaluation for **$K_3$** (`⊤` on `Fin 3`): `S_{K_3} = I_{K_3} = σ_{K_3} = {9}`,
`λ_{K_3} = τ_{K_3} = Set.Icc 9 12`, and $K_3$ is both perfect super edge-magic and perfect
edge-magic with `edgeMagicDeficiency = 0` and `superEdgeMagicDeficiency = 0`. -/
theorem top_fin3_edgeMagic_witness :
    let K3 : SimpleGraph (Fin 3) := ⊤
    K3.superEdgeMagicValenceCandidates = {9} ∧
    K3.superEdgeMagicInterval = {9} ∧
    K3.superEdgeMagicValences = {9} ∧
    K3.edgeMagicInterval = Set.Icc 9 12 ∧
    K3.edgeMagicValences = Set.Icc 9 12 ∧
    K3.IsPerfectSuperEdgeMagic ∧
    K3.IsPerfectEdgeMagic ∧
    K3.edgeMagicDeficiency = 0 ∧
    K3.superEdgeMagicDeficiency = 0 := by
  intro K3
  have hne : K3.edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  have hq : K3.edgeSet.ncard = 3 := by rw [edgeSet_ncard_top_fin]; decide
  have hdeg : ∀ u : Fin 3, (K3.neighborSet u).ncard = 2 := fun u ↦ by
    rw [K3.ncard_neighborSet]; fin_cases u <;> decide
  have hS : K3.superEdgeMagicValenceCandidates = {9} := by
    rw [superEdgeMagicValenceCandidates_eq_singleton_of_deg hne hdeg, hq]
    have h1 : ∑ i ∈ Finset.Icc 1 3, i = 6 := by decide
    have h2 : ∑ i ∈ Finset.Icc (3 + 1) (3 + 3), i = 15 := by decide
    rw [h1, h2]; norm_num
  have hI : K3.superEdgeMagicInterval = {9} := by
    ext k
    simp only [mem_superEdgeMagicInterval_iff, hS, Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun ⟨h1, h2⟩ ↦ by exact_mod_cast le_antisymm h2 h1, fun hk ↦ by subst hk; norm_num⟩
  let v0 : Fin 3 → ℕ := fun i ↦ i.val + 1
  have hv0 : Set.BijOn v0 Set.univ (Set.Icc 1 (Fintype.card (Fin 3))) :=
    bijOn_fin_succ v0 (fun a b h ↦ Fin.ext (by dsimp [v0] at h; omega))
      fun i ↦ ⟨Nat.succ_pos _, i.isLt⟩
  have hsums0 : K3.inducedEdgeSums v0 = Set.Icc 3 (3 + K3.edgeSet.ncard - 1) := by
    rw [hq]; ext s; simp only [mem_inducedEdgeSums_iff, Set.mem_Icc]
    constructor
    · rintro ⟨u, w, huw, rfl⟩; fin_cases u <;> fin_cases w <;> simp_all [K3, v0]
    · rintro ⟨hs1, hs2⟩
      interval_cases s
      · exact ⟨0, 1, by decide, rfl⟩
      · exact ⟨0, 2, by decide, rfl⟩
      · exact ⟨1, 2, by decide, rfl⟩
  obtain ⟨F9, ⟨-, hF9⟩, -⟩ :=
    K3.exists_isSuperEdgeMagicLabeling_of_inducedEdgeSums_eq_Icc hne hv0 hsums0
  rw [Fintype.card_fin, hq] at hF9
  have h9s : 9 ∈ K3.superEdgeMagicValences := hF9.valence_mem_valences hne
  have hsig : K3.superEdgeMagicValences = {9} :=
    Set.Subset.antisymm (hI ▸ K3.superEdgeMagicValences_subset_superEdgeMagicInterval)
      (Set.singleton_subset_iff.mpr h9s)
  have hT_bounds : ∀ r ∈ K3.edgeMagicValenceCandidates, (9 : ℚ) ≤ r ∧ r ≤ 12 := by
    intro r hr
    rcases (K3.mem_edgeMagicValenceCandidates_iff r).mp hr with ⟨-, g, hg, rfl⟩
    rw [Fintype.card_fin, hq] at hg
    have hsum_all : ∑ u : Fin 3, g (.inl u) + K3.edgeLabelSum g = 21 := by
      have : Fintype K3.edgeSet := inferInstance
      rw [K3.edgeLabelSum_eq_sum, ← Fintype.sum_sum_type, sum_univ_eq_sum_Icc_of_bijOn hg]; decide
    have hw : ∑ u : Fin 3, (K3.neighborSet u).ncard * g (.inl u) + K3.edgeLabelSum g =
        ∑ u : Fin 3, g (.inl u) + 21 := by
      have hdeg2 : ∑ u : Fin 3, (K3.neighborSet u).ncard * g (.inl u) =
          2 * ∑ u : Fin 3, g (.inl u) := by
        rw [Fin.sum_univ_three, Fin.sum_univ_three, hdeg 0, hdeg 1, hdeg 2]; ring
      omega
    have h01 : g (.inl 0) ≠ g (.inl 1) := fun h ↦ absurd (hg.injOn trivial trivial h) (by decide)
    have h02 : g (.inl 0) ≠ g (.inl 2) := fun h ↦ absurd (hg.injOn trivial trivial h) (by decide)
    have h12 : g (.inl 1) ≠ g (.inl 2) := fun h ↦ absurd (hg.injOn trivial trivial h) (by decide)
    obtain ⟨h0a, h0b⟩ := hg.mapsTo (x := .inl (0 : Fin 3)) trivial
    obtain ⟨h1a, h1b⟩ := hg.mapsTo (x := .inl (1 : Fin 3)) trivial
    obtain ⟨h2a, h2b⟩ := hg.mapsTo (x := .inl (2 : Fin 3)) trivial
    have hlo : 6 ≤ ∑ u : Fin 3, g (.inl u) := by rw [Fin.sum_univ_three]; omega
    have hhi : ∑ u : Fin 3, g (.inl u) ≤ 15 := by rw [Fin.sum_univ_three]; omega
    rw [hw, hq]
    constructor <;> [exact (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : 27 ≤ _));
      exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : _ ≤ 36))]
  obtain ⟨F10, hF10⟩ := exists_top_fin3_isEdgeMagicLabeling_ten
  have hF11 : K3.IsEdgeMagicLabeling (K3.complEdgeMagicLabeling F10) 11 := by
    have := hF10.compl hne; rwa [Fintype.card_fin, hq] at this
  have hF12 : K3.IsEdgeMagicLabeling (K3.complEdgeMagicLabeling F9) 12 := by
    have := hF9.toIsEdgeMagicLabeling.compl hne; rwa [Fintype.card_fin, hq] at this
  have htau_sub : Set.Icc 9 12 ⊆ K3.edgeMagicValences := fun k ⟨hk1, hk2⟩ ↦ by
    interval_cases k
    · exact K3.superEdgeMagicValences_subset_edgeMagicValences h9s
    · exact hF10.valence_mem_valences hne
    · exact hF11.valence_mem_valences hne
    · exact hF12.valence_mem_valences hne
  have hI_sub : K3.edgeMagicInterval ⊆ Set.Icc 9 12 := fun k hk ↦ by
    rcases (K3.mem_edgeMagicInterval_iff k).mp hk with ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩
    exact ⟨by exact_mod_cast (hT_bounds r₁ hr₁).1.trans h₁,
      by exact_mod_cast h₂.trans (hT_bounds r₂ hr₂).2⟩
  have hLam : K3.edgeMagicInterval = Set.Icc 9 12 :=
    Set.Subset.antisymm hI_sub (htau_sub.trans K3.edgeMagicValences_subset_edgeMagicInterval)
  have htau : K3.edgeMagicValences = Set.Icc 9 12 :=
    Set.Subset.antisymm (hLam ▸ K3.edgeMagicValences_subset_edgeMagicInterval) htau_sub
  have hpsem : K3.IsPerfectSuperEdgeMagic :=
    isPerfectSuperEdgeMagic_iff.mpr
      ⟨hne, isSuperEdgeMagic_iff.mpr ⟨F9, 9, hF9⟩, hsig.trans hI.symm⟩
  have hpem : K3.IsPerfectEdgeMagic :=
    isPerfectEdgeMagic_iff.mpr
      ⟨hne, isEdgeMagic_iff.mpr ⟨F9, 9, hF9.toIsEdgeMagicLabeling⟩, htau.trans hLam.symm⟩
  exact ⟨hS, hI, hsig, hLam, htau, hpsem, hpem,
    K3.edgeMagicDeficiency_eq_zero_iff.mpr hpem.isEdgeMagic,
    K3.superEdgeMagicDeficiency_eq_zero_iff.mpr hpsem.isSuperEdgeMagic⟩

/-- Evaluation for **$K_4$** (`⊤` on `Fin 4`): `S_{K_4} = {25 / 2}`, `I_{K_4} = σ_{K_4} = ∅`,
$K_4$ is neither super edge-magic nor perfect super edge-magic, and
`K4.superEdgeMagicDeficiency = 1`. -/
theorem top_fin4_edgeMagic_witness :
    let K4 : SimpleGraph (Fin 4) := ⊤
    K4.superEdgeMagicValenceCandidates = {25 / 2} ∧
    K4.superEdgeMagicInterval = ∅ ∧
    K4.superEdgeMagicValences = ∅ ∧
    ¬ K4.IsSuperEdgeMagic ∧
    ¬ K4.IsPerfectSuperEdgeMagic ∧
    K4.superEdgeMagicDeficiency = 1 := by
  intro K4
  have hne : K4.edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  have hq : K4.edgeSet.ncard = 6 := by rw [edgeSet_ncard_top_fin]; decide
  have hdeg : ∀ u : Fin 4, (K4.neighborSet u).ncard = 3 := fun u ↦ by
    rw [K4.ncard_neighborSet]; fin_cases u <;> decide
  have hS : K4.superEdgeMagicValenceCandidates = {25 / 2} := by
    rw [superEdgeMagicValenceCandidates_eq_singleton_of_deg hne hdeg, hq]
    have h1 : ∑ i ∈ Finset.Icc 1 4, i = 10 := by decide
    have h2 : ∑ i ∈ Finset.Icc (4 + 1) (4 + 6), i = 45 := by decide
    rw [h1, h2]; norm_num
  have hI : K4.superEdgeMagicInterval = ∅ := by
    ext k; simp only [mem_superEdgeMagicInterval_iff, hS, Set.mem_singleton_iff,
      exists_eq_left, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    have h1' : (25 : ℚ) ≤ 2 * k := by linarith
    have h2' : (2 * k : ℚ) ≤ 25 := by linarith
    norm_cast at h1' h2'; omega
  have hsig : K4.superEdgeMagicValences = ∅ :=
    Set.eq_empty_of_subset K4.superEdgeMagicValences_subset_superEdgeMagicInterval hI
  have hnot_sem : ¬ K4.IsSuperEdgeMagic := fun h ↦ by
    have hle := h.ncard_edgeSet_le (by rw [Fintype.card_fin]; omega)
    rw [hq, Fintype.card_fin] at hle; omega
  have hnot_perf : ¬ K4.IsPerfectSuperEdgeMagic := fun h ↦ hnot_sem h.isSuperEdgeMagic
  have h1_sem : (K4 ⊕g (⊥ : SimpleGraph (Fin 1))).IsSuperEdgeMagic := by
    let H := K4 ⊕g (⊥ : SimpleGraph (Fin 1))
    have hneH : H.edgeSet.Nonempty := ⟨s(.inl 0, .inl 1), by simp [H, K4]⟩
    have hqH : H.edgeSet.ncard = 6 := by rw [ncard_edgeSet_sum_bot, hq]
    let v0 : Fin 4 ⊕ Fin 1 → ℕ :=
      Sum.elim (fun i ↦ if i.val = 0 then 1 else i.val + 2) (fun _ ↦ 2)
    have hv0 : Set.BijOn v0 Set.univ (Set.Icc 1 (Fintype.card (Fin 4 ⊕ Fin 1))) := by
      refine bijOn_of_inj_mapsTo rfl ?_ ?_
      · rintro (i | j) (i' | j') h
        · apply congrArg Sum.inl
          fin_cases i <;> fin_cases i' <;> dsimp [v0] at h <;> first | rfl | omega
        · fin_cases i <;> dsimp [v0] at h <;> omega
        · fin_cases i' <;> dsimp [v0] at h <;> omega
        · exact congrArg Sum.inr (Subsingleton.elim j j')
      · rintro (i | j) <;>
          (rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; first
            | (fin_cases i <;> decide) | (fin_cases j; decide))
    have hsums : H.inducedEdgeSums v0 = Set.Icc 4 (4 + H.edgeSet.ncard - 1) := by
      rw [hqH]; ext s; simp only [mem_inducedEdgeSums_iff, Set.mem_Icc]
      constructor
      · rintro ⟨a, b, hab, rfl⟩
        rcases a with i | j <;> rcases b with i' | j'
        · have hij : i ≠ i' := by simpa [H, K4] using hab
          fin_cases i <;> fin_cases i' <;>
            first | exact (hij rfl).elim | (dsimp [v0]; omega)
        · simp [H] at hab
        · simp [H] at hab
        · simp [H] at hab
      · rintro ⟨hs1, hs2⟩
        interval_cases s
        · exact ⟨.inl 0, .inl 1, sum_adj_of_inl (by decide), rfl⟩
        · exact ⟨.inl 0, .inl 2, sum_adj_of_inl (by decide), rfl⟩
        · exact ⟨.inl 0, .inl 3, sum_adj_of_inl (by decide), rfl⟩
        · exact ⟨.inl 1, .inl 2, sum_adj_of_inl (by decide), rfl⟩
        · exact ⟨.inl 1, .inl 3, sum_adj_of_inl (by decide), rfl⟩
        · exact ⟨.inl 2, .inl 3, sum_adj_of_inl (by decide), rfl⟩
    exact (H.isSuperEdgeMagic_iff_exists_consecutive hneH).mpr ⟨v0, 4, hv0, hsums⟩
  have hmus : K4.superEdgeMagicDeficiency = 1 := by
    refine le_antisymm (K4.superEdgeMagicDeficiency_le_of_isSuperEdgeMagic h1_sem) ?_
    refine K4.le_superEdgeMagicDeficiency_iff.mpr fun n hn ↦ ?_
    by_contra hlt
    have hn0 : n = 0 := by
      have : n < 1 := Nat.cast_lt.mp (not_le.mp hlt)
      omega
    subst hn0
    exact hnot_sem ((isoSumLeftEmpty K4 (Fin 0)).isSuperEdgeMagic_iff.mp hn)
  exact ⟨hS, hI, hsig, hnot_sem, hnot_perf, hmus⟩

end Witnesses

end SimpleGraph
