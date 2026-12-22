module

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree

/-!
# Global Edge Density, Set Discrepancy, and Positive Discrepancy

Foundational theory of the global edge density $p(G) = |E(G)| / \binom{|V|}{2}$, the one-sided
induced-subgraph set discrepancy $\mathrm{disc}_G(U) = |E(G[U])| - p(G)\binom{|U|}{2}$, and the
positive discrepancy $\mathrm{disc}^+(G) = \max_{U \subseteq V} \mathrm{disc}_G(U)$ on finite
simple graphs, proved under standard Lean axioms.

## Main declarations

- **Global edge density**: `SimpleGraph.globalEdgeDensity`, `SimpleGraph.globalEdgeDensity_def`,
  `SimpleGraph.globalEdgeDensity_congr_decidable`, `SimpleGraph.globalEdgeDensity_nonneg`,
  `SimpleGraph.globalEdgeDensity_le_one`,
  `SimpleGraph.globalEdgeDensity_eq_zero_of_card_lt_two`,
  `SimpleGraph.globalEdgeDensity_mul_choose_two`,
  `SimpleGraph.averageDegree_eq_globalEdgeDensity_mul_sub_one`,
  `SimpleGraph.globalEdgeDensity_compl`, `SimpleGraph.Iso.globalEdgeDensity_eq`,
  `SimpleGraph.globalEdgeDensity_bot`, `SimpleGraph.globalEdgeDensity_top`.
- **Set discrepancy**: `SimpleGraph.setDiscrepancy`, `SimpleGraph.setDiscrepancy_def`,
  `SimpleGraph.setDiscrepancy_empty`, `SimpleGraph.setDiscrepancy_singleton`,
  `SimpleGraph.setDiscrepancy_univ`, `SimpleGraph.setDiscrepancy_pair_of_adj`,
  `SimpleGraph.Iso.setDiscrepancy_map`.
- **Positive discrepancy**: `SimpleGraph.positiveDiscrepancy`,
  `SimpleGraph.positiveDiscrepancy_def`, `SimpleGraph.positiveDiscrepancy_congr_decidable`,
  `SimpleGraph.setDiscrepancy_le_positiveDiscrepancy`,
  `SimpleGraph.positiveDiscrepancy_le_iff`, `SimpleGraph.lt_positiveDiscrepancy_iff`,
  `SimpleGraph.positiveDiscrepancy_nonneg`,
  `SimpleGraph.exists_setDiscrepancy_eq_positiveDiscrepancy`,
  `SimpleGraph.positiveDiscrepancy_bot`, `SimpleGraph.positiveDiscrepancy_top`,
  `SimpleGraph.Iso.positiveDiscrepancy_eq`,
  `SimpleGraph.one_sub_globalEdgeDensity_le_positiveDiscrepancy_of_adj`,
  `SimpleGraph.positiveDiscrepancy_le_card_edgeFinset`,
  `SimpleGraph.positiveDiscrepancy_eq_of_card_edgeFinset_eq_one`.

## Formalization notes

None.

## References

* Leyou Xu, Bo Zhou, *Positive discrepancy of graphs far from Turán graphs*, arXiv:2610.02681
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

variable {V W : Type*}

/-! ### Private Helpers -/

private lemma two_mul_choose_two_real (n : ℕ) :
    (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    have hnat : 2 * (k + 1).choose 2 = (k + 1) * k := by
      rw [Nat.choose_two_right]
      simpa using Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
    have hcast : ((2 * (k + 1).choose 2 : ℕ) : ℝ) = ((k + 1) * k : ℕ) := by exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith

private lemma card_edgeFinset_induce_le_choose_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : #(G.induce (U : Set V)).edgeFinset ≤ (#U).choose 2 := by
  simpa [Fintype.card_coe] using (G.induce (U : Set V)).card_edgeFinset_le_card_choose_two

private lemma card_edgeFinset_induce_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : #(G.induce (U : Set V)).edgeFinset ≤ #G.edgeFinset := by
  let emb : Sym2 (U : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hsub : (G.induce (U : Set V)).edgeFinset.map emb ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    induction e' using Sym2.ind with
    | _ a b => exact G.mem_edgeFinset.mpr ((G.induce (U : Set V)).mem_edgeFinset.mp he')
  simpa using Finset.card_le_card hsub

private lemma card_edgeFinset_induce_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset = #G.edgeFinset := by
  have hiso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G := by
    rw [Finset.coe_univ]
    exact G.induceUnivIso
  exact hiso.card_edgeFinset_eq

/-! ### 1. Global Edge Density -/

/-- The *global edge density* $p(G) = |E(G)| / \binom{|V|}{2}$ of a finite simple graph `G` on `V`
(defaulting to `0` when `Fintype.card V < 2` since `(Fintype.card V).choose 2 = 0`). -/
noncomputable def globalEdgeDensity [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (#G.edgeFinset : ℝ) / ((Fintype.card V).choose 2 : ℝ)

/-- Definitional expansion of `SimpleGraph.globalEdgeDensity`. -/
theorem globalEdgeDensity_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.globalEdgeDensity = (#G.edgeFinset : ℝ) / ((Fintype.card V).choose 2 : ℝ) := by
  rfl

/-- `SimpleGraph.globalEdgeDensity` is independent of the `DecidableRel G.Adj` instance. -/
theorem globalEdgeDensity_congr_decidable [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @globalEdgeDensity V _ G d₁ = @globalEdgeDensity V _ G d₂ := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- The global edge density of any finite simple graph is nonnegative. -/
theorem globalEdgeDensity_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.globalEdgeDensity := by
  rw [globalEdgeDensity_def]
  positivity

/-- The global edge density of any finite simple graph is at most `1`. -/
theorem globalEdgeDensity_le_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.globalEdgeDensity ≤ 1 := by
  rw [globalEdgeDensity_def]
  exact div_le_one_of_le₀
    (Nat.cast_le.mpr G.card_edgeFinset_le_card_choose_two) (Nat.cast_nonneg _)

/-- On a vertex type with fewer than `2` vertices, `G.globalEdgeDensity = 0`. -/
theorem globalEdgeDensity_eq_zero_of_card_lt_two [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : Fintype.card V < 2) : G.globalEdgeDensity = 0 := by
  rw [globalEdgeDensity_def, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, div_zero]

/-- When `2 ≤ Fintype.card V`,
`G.globalEdgeDensity * (Fintype.card V).choose 2 = #G.edgeFinset`. -/
theorem globalEdgeDensity_mul_choose_two [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 2 ≤ Fintype.card V) :
    G.globalEdgeDensity * ((Fintype.card V).choose 2 : ℝ) = (#G.edgeFinset : ℝ) := by
  rw [globalEdgeDensity_def]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne')

/-- When `2 ≤ Fintype.card V`, the average degree satisfies
`G.averageDegree = G.globalEdgeDensity * (Fintype.card V - 1)`. -/
theorem averageDegree_eq_globalEdgeDensity_mul_sub_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : 2 ≤ Fintype.card V) :
    G.averageDegree = G.globalEdgeDensity * ((Fintype.card V : ℝ) - 1) := by
  rw [averageDegree_def, ← G.globalEdgeDensity_mul_choose_two h]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : 2 * (G.globalEdgeDensity * ((Fintype.card V).choose 2 : ℝ)) =
      G.globalEdgeDensity * ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) := by
    linarith [congrArg (G.globalEdgeDensity * ·) (two_mul_choose_two_real (Fintype.card V))]
  rw [hmul, mul_div_cancel_right₀ _ hcard]

/-- When `2 ≤ Fintype.card V`, the global edge density of the complement graph `Gᶜ` satisfies
`Gᶜ.globalEdgeDensity = 1 - G.globalEdgeDensity`. -/
theorem globalEdgeDensity_compl [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] (h : 2 ≤ Fintype.card V) :
    Gᶜ.globalEdgeDensity = 1 - G.globalEdgeDensity := by
  let _ : DecidableEq V := Classical.decEq V
  have hdisj : Disjoint Gᶜ.edgeFinset G.edgeFinset := by
    refine Finset.disjoint_left.mpr fun e hec heg ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      exact (Gᶜ.mem_edgeFinset.mp hec).2 (G.mem_edgeFinset.mp heg)
  have hunion : Gᶜ.edgeFinset ∪ G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
      by_cases hadj : G.Adj u v
      · simp [hadj, hadj.ne]
      · simp [hadj]
  have hsum : #Gᶜ.edgeFinset + #G.edgeFinset = (Fintype.card V).choose 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two]
  have hpos : ((Fintype.card V).choose 2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne'
  have hsum_real : (#Gᶜ.edgeFinset : ℝ) + (#G.edgeFinset : ℝ) =
      ((Fintype.card V).choose 2 : ℝ) := by exact_mod_cast hsum
  rw [globalEdgeDensity_def, globalEdgeDensity_def, eq_sub_iff_add_eq, ← add_div, hsum_real,
    div_self hpos]

/-- Graph isomorphisms preserve `SimpleGraph.globalEdgeDensity`. -/
theorem Iso.globalEdgeDensity_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.globalEdgeDensity = H.globalEdgeDensity := by
  rw [globalEdgeDensity_def, globalEdgeDensity_def, e.card_edgeFinset_eq,
    Fintype.card_congr e.toEquiv]

/-- The edgeless graph `⊥` has global edge density `0`. -/
@[simp]
theorem globalEdgeDensity_bot [Fintype V] : (⊥ : SimpleGraph V).globalEdgeDensity = 0 := by
  simp [globalEdgeDensity_def]

/-- When `2 ≤ Fintype.card V`, the complete graph `⊤` has global edge density `1`. -/
theorem globalEdgeDensity_top [Fintype V] [DecidableEq V] (h : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).globalEdgeDensity = 1 := by
  rw [globalEdgeDensity_def, card_edgeFinset_top_eq_card_choose_two]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne')

/-! ### 2. Set Discrepancy -/

/-- The one-sided *set discrepancy* $\mathrm{disc}_G(U) = |E(G[U])| - p(G)\binom{|U|}{2}$ of a
finite vertex subset `U : Finset V` in `G`. -/
noncomputable def setDiscrepancy [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : ℝ :=
  (#(G.induce (U : Set V)).edgeFinset : ℝ) - G.globalEdgeDensity * ((#U).choose 2 : ℝ)

/-- Definitional expansion of `SimpleGraph.setDiscrepancy`. -/
theorem setDiscrepancy_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    G.setDiscrepancy U =
      (#(G.induce (U : Set V)).edgeFinset : ℝ) - G.globalEdgeDensity * ((#U).choose 2 : ℝ) := by
  rfl

/-- The set discrepancy of the empty vertex subset is `0`. -/
@[simp]
theorem setDiscrepancy_empty [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.setDiscrepancy ∅ = 0 := by
  have h0 : #(G.induce ((∅ : Finset V) : Set V)).edgeFinset = 0 := by
    have hle := card_edgeFinset_induce_le_choose_two G ∅
    simpa using hle
  simp [setDiscrepancy_def, h0]

/-- The set discrepancy of any singleton vertex subset `{v}` is `0`. -/
@[simp]
theorem setDiscrepancy_singleton [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.setDiscrepancy {v} = 0 := by
  have h0 : #(G.induce (({v} : Finset V) : Set V)).edgeFinset = 0 := by
    have hle := card_edgeFinset_induce_le_choose_two G {v}
    simpa using hle
  simp [setDiscrepancy_def, h0]

/-- The set discrepancy of the full vertex set `Finset.univ` is `0` unconditionally. -/
@[simp]
theorem setDiscrepancy_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.setDiscrepancy Finset.univ = 0 := by
  rw [setDiscrepancy_def, card_edgeFinset_induce_univ, Finset.card_univ]
  rcases lt_or_ge (Fintype.card V) 2 with h | h
  · have hch : (Fintype.card V).choose 2 = 0 := Nat.choose_eq_zero_of_lt h
    have he : #G.edgeFinset = 0 :=
      Nat.eq_zero_of_le_zero (hch ▸ G.card_edgeFinset_le_card_choose_two)
    simp [hch, he]
  · rw [G.globalEdgeDensity_mul_choose_two h, sub_self]

/-- For an edge `G.Adj u v`, the pair `{u, v}` has set discrepancy `1 - G.globalEdgeDensity`. -/
theorem setDiscrepancy_pair_of_adj [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    G.setDiscrepancy {u, v} = 1 - G.globalEdgeDensity := by
  have hcard : #({u, v} : Finset V) = 2 := Finset.card_pair hadj.ne
  have hle : #(G.induce (({u, v} : Finset V) : Set V)).edgeFinset ≤ 1 := by
    simpa [hcard] using card_edgeFinset_induce_le_choose_two G {u, v}
  have hpos : 1 ≤ #(G.induce (({u, v} : Finset V) : Set V)).edgeFinset := by
    refine Finset.card_pos.mpr ⟨s(⟨u, by simp⟩, ⟨v, by simp⟩), ?_⟩
    exact (G.induce (({u, v} : Finset V) : Set V)).mem_edgeFinset.mpr hadj
  have hedge : #(G.induce (({u, v} : Finset V) : Set V)).edgeFinset = 1 :=
    le_antisymm hle hpos
  simp [setDiscrepancy_def, hcard, hedge]

/-- Graph isomorphisms preserve `SimpleGraph.setDiscrepancy` along mapped vertex subsets. -/
theorem Iso.setDiscrepancy_map [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (U : Finset V) :
    H.setDiscrepancy (U.map e.toEquiv.toEmbedding) = G.setDiscrepancy U := by
  let isoU : G.induce (U : Set V) ≃g
      H.induce ((U.map e.toEquiv.toEmbedding : Finset W) : Set W) :=
    { toEquiv :=
        { toFun := fun x ↦
            ⟨e x.val, Finset.mem_coe.mpr (Finset.mem_map_of_mem e.toEquiv.toEmbedding x.property)⟩
          invFun := fun y ↦ ⟨e.symm y.val, by
            obtain ⟨u, hu, heu⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.property)
            change e u = y.val at heu
            rw [← heu, e.symm_apply_apply]
            exact hu⟩
          left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
      map_rel_iff' := e.map_rel_iff }
  rw [setDiscrepancy_def, setDiscrepancy_def, ← isoU.card_edgeFinset_eq, ← e.globalEdgeDensity_eq,
    Finset.card_map]

/-! ### 3. Positive Discrepancy -/

/-- The *positive discrepancy* $\mathrm{disc}^+(G) = \max_{U \subseteq V} \mathrm{disc}_G(U)$ of a
finite simple graph `G`. -/
noncomputable def positiveDiscrepancy [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (Finset.univ : Finset (Finset V)).sup' ⟨∅, Finset.mem_univ _⟩ G.setDiscrepancy

/-- Definitional expansion of `SimpleGraph.positiveDiscrepancy`. -/
theorem positiveDiscrepancy_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.positiveDiscrepancy =
      (Finset.univ : Finset (Finset V)).sup' ⟨∅, Finset.mem_univ _⟩ G.setDiscrepancy := by
  rfl

/-- `SimpleGraph.positiveDiscrepancy` is independent of the `DecidableRel G.Adj` instance. -/
theorem positiveDiscrepancy_congr_decidable [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @positiveDiscrepancy V _ G d₁ = @positiveDiscrepancy V _ G d₂ := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- Every vertex subset `U : Finset V` has set discrepancy at most `G.positiveDiscrepancy`. -/
theorem setDiscrepancy_le_positiveDiscrepancy [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    G.setDiscrepancy U ≤ G.positiveDiscrepancy := by
  rw [positiveDiscrepancy_def]
  exact Finset.le_sup' G.setDiscrepancy (Finset.mem_univ U)

/-- Upper-bound characterization of `SimpleGraph.positiveDiscrepancy`. -/
theorem positiveDiscrepancy_le_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B : ℝ} :
    G.positiveDiscrepancy ≤ B ↔ ∀ U : Finset V, G.setDiscrepancy U ≤ B := by
  refine ⟨fun h U ↦ (G.setDiscrepancy_le_positiveDiscrepancy U).trans h, fun h ↦ ?_⟩
  rw [positiveDiscrepancy_def]
  exact Finset.sup'_le _ _ fun U _ ↦ h U

/-- Strict lower-bound characterization of `SimpleGraph.positiveDiscrepancy`. -/
theorem lt_positiveDiscrepancy_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B : ℝ} :
    B < G.positiveDiscrepancy ↔ ∃ U : Finset V, B < G.setDiscrepancy U := by
  refine ⟨fun h ↦ ?_, fun ⟨U, hU⟩ ↦ lt_of_lt_of_le hU (G.setDiscrepancy_le_positiveDiscrepancy U)⟩
  rw [positiveDiscrepancy_def] at h
  obtain ⟨U, _, hU⟩ := (Finset.lt_sup'_iff _).mp h
  exact ⟨U, hU⟩

/-- The positive discrepancy of any finite simple graph is nonnegative. -/
theorem positiveDiscrepancy_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.positiveDiscrepancy := by
  simpa using G.setDiscrepancy_le_positiveDiscrepancy ∅

/-- There exists a vertex subset `U : Finset V` attaining `G.positiveDiscrepancy`. -/
theorem exists_setDiscrepancy_eq_positiveDiscrepancy [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ U : Finset V, G.setDiscrepancy U = G.positiveDiscrepancy := by
  rw [positiveDiscrepancy_def]
  obtain ⟨U, _, hU⟩ :=
    Finset.exists_mem_eq_sup' ⟨∅, Finset.mem_univ _⟩ G.setDiscrepancy
  exact ⟨U, hU.symm⟩

/-- The edgeless graph `⊥` has positive discrepancy `0`. -/
@[simp]
theorem positiveDiscrepancy_bot [Fintype V] :
    (⊥ : SimpleGraph V).positiveDiscrepancy = 0 := by
  refine le_antisymm (positiveDiscrepancy_le_iff.mpr fun U ↦ ?_) (positiveDiscrepancy_nonneg ⊥)
  rw [setDiscrepancy_def, globalEdgeDensity_bot, zero_mul, sub_zero]
  norm_cast
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ a b => exact he

/-- The complete graph `⊤` has positive discrepancy `0`. -/
@[simp]
theorem positiveDiscrepancy_top [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).positiveDiscrepancy = 0 := by
  refine le_antisymm (positiveDiscrepancy_le_iff.mpr fun U ↦ ?_) (positiveDiscrepancy_nonneg ⊤)
  rcases lt_or_ge (Fintype.card V) 2 with h | h
  · have hU : #U < 2 := (Finset.card_le_univ U).trans_lt h
    have hch : (#U).choose 2 = 0 := Nat.choose_eq_zero_of_lt hU
    have he : #((⊤ : SimpleGraph V).induce (U : Set V)).edgeFinset = 0 :=
      Nat.eq_zero_of_le_zero (hch ▸ card_edgeFinset_induce_le_choose_two ⊤ U)
    simp [setDiscrepancy_def, hch, he]
  · let isoTop : (⊤ : SimpleGraph V).induce (U : Set V) ≃g (⊤ : SimpleGraph (U : Set V)) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := Subtype.ext_iff.not }
    have hedge : #((⊤ : SimpleGraph V).induce (U : Set V)).edgeFinset = (#U).choose 2 := by
      rw [isoTop.card_edgeFinset_eq, card_edgeFinset_top_eq_card_choose_two]
      simp
    rw [setDiscrepancy_def, hedge, globalEdgeDensity_top h, one_mul, sub_self]

private lemma Iso.positiveDiscrepancy_le [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.positiveDiscrepancy ≤ H.positiveDiscrepancy :=
  positiveDiscrepancy_le_iff.mpr fun U ↦ by
    rw [← e.setDiscrepancy_map U]
    exact H.setDiscrepancy_le_positiveDiscrepancy _

/-- Graph isomorphisms preserve `SimpleGraph.positiveDiscrepancy`. -/
theorem Iso.positiveDiscrepancy_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.positiveDiscrepancy = H.positiveDiscrepancy :=
  le_antisymm (Iso.positiveDiscrepancy_le e) (Iso.positiveDiscrepancy_le e.symm)

/-- Any edge `G.Adj u v` witnesses `1 - G.globalEdgeDensity ≤ G.positiveDiscrepancy`. -/
theorem one_sub_globalEdgeDensity_le_positiveDiscrepancy_of_adj [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    1 - G.globalEdgeDensity ≤ G.positiveDiscrepancy := by
  let _ : DecidableEq V := Classical.decEq V
  rw [← G.setDiscrepancy_pair_of_adj hadj]
  exact G.setDiscrepancy_le_positiveDiscrepancy {u, v}

/-- The positive discrepancy of `G` never exceeds its total edge count `#G.edgeFinset`. -/
theorem positiveDiscrepancy_le_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.positiveDiscrepancy ≤ (#G.edgeFinset : ℝ) := by
  refine positiveDiscrepancy_le_iff.mpr fun U ↦ ?_
  rw [setDiscrepancy_def]
  have hsub : (#(G.induce (U : Set V)).edgeFinset : ℝ) ≤ (#G.edgeFinset : ℝ) :=
    Nat.cast_le.mpr (card_edgeFinset_induce_le G U)
  have hnonneg : 0 ≤ G.globalEdgeDensity * ((#U).choose 2 : ℝ) :=
    mul_nonneg G.globalEdgeDensity_nonneg (Nat.cast_nonneg _)
  linarith

/-- Every single-edge finite simple graph (`#G.edgeFinset = 1`) has positive discrepancy equal to
`1 - G.globalEdgeDensity`. -/
theorem positiveDiscrepancy_eq_of_card_edgeFinset_eq_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (he : #G.edgeFinset = 1) :
    G.positiveDiscrepancy = 1 - G.globalEdgeDensity := by
  refine le_antisymm (positiveDiscrepancy_le_iff.mpr fun U ↦ ?_) ?_
  · rcases lt_or_ge #U 2 with hU | hU
    · have hch : (#U).choose 2 = 0 := Nat.choose_eq_zero_of_lt hU
      have h0 : #(G.induce (U : Set V)).edgeFinset = 0 :=
        Nat.eq_zero_of_le_zero (hch ▸ card_edgeFinset_induce_le_choose_two G U)
      simp only [setDiscrepancy_def, hch, h0, Nat.cast_zero, mul_zero, sub_zero]
      linarith [G.globalEdgeDensity_le_one]
    · rw [setDiscrepancy_def]
      have hed : (#(G.induce (U : Set V)).edgeFinset : ℝ) ≤ 1 := by
        have hle := (card_edgeFinset_induce_le G U).trans he.le
        exact_mod_cast hle
      have hch : (1 : ℝ) ≤ ((#U).choose 2 : ℝ) := by
        exact_mod_cast Nat.choose_pos hU
      have hmul : G.globalEdgeDensity ≤ G.globalEdgeDensity * ((#U).choose 2 : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hch G.globalEdgeDensity_nonneg
      linarith
  · obtain ⟨e, he_mem⟩ := Finset.card_pos.mp (by omega : 0 < #G.edgeFinset)
    induction e using Sym2.ind with
    | _ u v =>
      exact one_sub_globalEdgeDensity_le_positiveDiscrepancy_of_adj (G.mem_edgeFinset.mp he_mem)

end SimpleGraph
