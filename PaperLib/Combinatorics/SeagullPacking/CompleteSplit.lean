module

public import PaperLib.Combinatorics.GraphImmersion.Conjectures

import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
import PaperLib.Combinatorics.SimpleGraph.Degeneracy

/-!
# Complete Split Graphs, Seymour–Woodall, and Small-Order Independence-Two Clique Minors

Foundational layer for seagull-packing and independence-two minor problems on `SimpleGraph`:

1. **Complete split graphs**: `SimpleGraph.completeSplitGraph`,
   with `_def`, `@[simp, grind =] completeSplitGraph_adj`, `@[simp]` summand adjacency API, and
   decidable adjacency `SimpleGraph.instDecidableRelCompleteSplitGraphAdj`.
2. **Spanning bridges, parameter monotonicity, star minors, and complete-join gluing
**:
   - `SimpleGraph.completeBipartiteGraph_le_completeSplitGraph`,
     `SimpleGraph.completeSplitGraph_le_top`,
     `SimpleGraph.isMinor_completeBipartiteGraph_completeSplitGraph_min`.
   - `SimpleGraph.isMinor_completeSplitGraph_of_le`,
     `SimpleGraph.HasCliqueMinor.isMinor_completeSplitGraph`.
   - `SimpleGraph.isMinor_completeSplitGraph_zero`,
     `SimpleGraph.isMinor_completeSplitGraph_one_chromaticNumber_sub_one`.
   - `SimpleGraph.isMinor_completeSplitGraph_of_isCompleteBetween`,
     `SimpleGraph.isMinor_completeBipartiteGraph_of_isCompleteBetween`,
     `SimpleGraph.hasCliqueMinor_add_of_isCompleteBetween`.
3. **Canonical open conjectures**:
   `SimpleGraph.SeymourWoodallConjecture`, `SimpleGraph.IndepTwoHadwigerConjecture`, and
   `SimpleGraph.IndepTwoHalfOrderMinorConjecture`, each following the `RiemannHypothesis` pattern
   with `_def`, `_iff_fin`, universe-polymorphic `_iff`, and `.isMinor` / `.hasCliqueMinor`
   elimination theorems.
4. **Conditional implications, small-order $n \le 6$ theorem, and sharpness witnesses
**:
   - `SimpleGraph.natCard_le_two_mul_toNat_chromaticNumber_of_indepNum_le_two`,
     `SimpleGraph.ceilDiv_two_le_toNat_chromaticNumber_of_indepNum_le_two`.
   - `SimpleGraph.HadwigerConjecture.seymourWoodallConjecture`,
     `SimpleGraph.HadwigerConjecture.indepTwoHadwigerConjecture`,
     `SimpleGraph.IndepTwoHadwigerConjecture.indepTwoHalfOrderMinorConjecture`.
   - `SimpleGraph.hasCliqueMinor_half_of_indepNum_le_two_of_card_le_six`.
   - `SimpleGraph.not_hasCliqueMinor_bot_fin_three_two`, `SimpleGraph.indepNum_bot_fin_three`,
     `SimpleGraph.not_isMinor_completeSplitGraph_two_two_cycleGraph_five`, and
     `SimpleGraph.cycleGraph_five_completeSplit_witness`.

## Main declarations

- `SimpleGraph.completeSplitGraph`, `SimpleGraph.completeSplitGraph_def`,
  `SimpleGraph.completeSplitGraph_adj`, `SimpleGraph.completeSplitGraph_adj_inl_inl`,
  `SimpleGraph.completeSplitGraph_adj_inl_inr`, `SimpleGraph.completeSplitGraph_adj_inr_inl`,
  `SimpleGraph.completeSplitGraph_adj_inr_inr`,
  `SimpleGraph.instDecidableRelCompleteSplitGraphAdj`.
- `SimpleGraph.completeBipartiteGraph_le_completeSplitGraph`,
  `SimpleGraph.completeSplitGraph_le_top`,
  `SimpleGraph.isMinor_completeBipartiteGraph_completeSplitGraph_min`,
  `SimpleGraph.isMinor_completeSplitGraph_of_le`,
  `SimpleGraph.HasCliqueMinor.isMinor_completeSplitGraph`,
  `SimpleGraph.isMinor_completeSplitGraph_zero`,
  `SimpleGraph.isMinor_completeSplitGraph_one_chromaticNumber_sub_one`,
  `SimpleGraph.isMinor_completeSplitGraph_of_isCompleteBetween`,
  `SimpleGraph.isMinor_completeBipartiteGraph_of_isCompleteBetween`,
  `SimpleGraph.hasCliqueMinor_add_of_isCompleteBetween`.
- `SimpleGraph.SeymourWoodallConjecture`, `SimpleGraph.IndepTwoHadwigerConjecture`,
  `SimpleGraph.IndepTwoHalfOrderMinorConjecture`.
- `SimpleGraph.natCard_le_two_mul_toNat_chromaticNumber_of_indepNum_le_two`,
  `SimpleGraph.ceilDiv_two_le_toNat_chromaticNumber_of_indepNum_le_two`,
  `SimpleGraph.HadwigerConjecture.seymourWoodallConjecture`,
  `SimpleGraph.HadwigerConjecture.indepTwoHadwigerConjecture`,
  `SimpleGraph.IndepTwoHadwigerConjecture.indepTwoHalfOrderMinorConjecture`,
  `SimpleGraph.hasCliqueMinor_half_of_indepNum_le_two_of_card_le_six`,
  `SimpleGraph.not_hasCliqueMinor_bot_fin_three_two`, `SimpleGraph.indepNum_bot_fin_three`,
  `SimpleGraph.not_isMinor_completeSplitGraph_two_two_cycleGraph_five`,
  `SimpleGraph.cycleGraph_five_completeSplit_witness`.

## References

* Rong Chen, Zijian Deng, *Seymour and Woodall's conjecture holds for graphs with independence
  number two*, arXiv:2406.02643 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section CompleteSplitDefs

/-- The complete split graph $K^m_{m, n}$ on `Fin m ⊕ Fin n`: a clique of order $m$ on the
left summand `Fin m`, an independent set of order $n$ on the right summand `Fin n`, and all
edges between them. -/
def completeSplitGraph (m n : ℕ) : SimpleGraph (Fin m ⊕ Fin n) where
  Adj x y := x ≠ y ∧ (x.isLeft ∨ y.isLeft)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of adjacency in `SimpleGraph.completeSplitGraph`. -/
lemma completeSplitGraph_def (m n : ℕ) (x y : Fin m ⊕ Fin n) :
    (completeSplitGraph m n).Adj x y = (x ≠ y ∧ (x.isLeft ∨ y.isLeft)) := rfl

@[simp low, grind =]
lemma completeSplitGraph_adj (m n : ℕ) (x y : Fin m ⊕ Fin n) :
    (completeSplitGraph m n).Adj x y ↔ x ≠ y ∧ (x.isLeft ∨ y.isLeft) := Iff.rfl

@[simp]
lemma completeSplitGraph_adj_inl_inl (m n : ℕ) (i₁ i₂ : Fin m) :
    (completeSplitGraph m n).Adj (Sum.inl i₁) (Sum.inl i₂) ↔ i₁ ≠ i₂ := by
  simp

@[simp]
lemma completeSplitGraph_adj_inl_inr (m n : ℕ) (i : Fin m) (j : Fin n) :
    (completeSplitGraph m n).Adj (Sum.inl i) (Sum.inr j) := by
  simp

@[simp]
lemma completeSplitGraph_adj_inr_inl (m n : ℕ) (j : Fin n) (i : Fin m) :
    (completeSplitGraph m n).Adj (Sum.inr j) (Sum.inl i) := by
  simp

@[simp]
lemma completeSplitGraph_adj_inr_inr (m n : ℕ) (j₁ j₂ : Fin n) :
    ¬ (completeSplitGraph m n).Adj (Sum.inr j₁) (Sum.inr j₂) := by
  simp

/-- Decidable adjacency instance for `SimpleGraph.completeSplitGraph`. -/
instance instDecidableRelCompleteSplitGraphAdj (m n : ℕ) :
    DecidableRel (completeSplitGraph m n).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ (x.isLeft ∨ y.isLeft)))

end CompleteSplitDefs

section CompleteSplitMinors

/-- Every complete bipartite graph `K_{m, n}` is a spanning subgraph of the complete split graph
`completeSplitGraph m n`. -/
theorem completeBipartiteGraph_le_completeSplitGraph (m n : ℕ) :
    completeBipartiteGraph (Fin m) (Fin n) ≤ completeSplitGraph m n := by
  rintro (i | j) (i' | j') h <;> simp_all

/-- Every complete split graph `completeSplitGraph m n` is a spanning subgraph of the complete
graph `⊤`. -/
theorem completeSplitGraph_le_top (m n : ℕ) : completeSplitGraph m n ≤ ⊤ := le_top

/-- Whenever `0 < ℓ < k`, the balanced complete split graph with left part `min ℓ (k - ℓ)` and
total order `k` satisfies `0 < min ℓ (k - ℓ)`, `2 * min ℓ (k - ℓ) ≤ k`, and contains
`K_{ℓ, k - ℓ}` as a minor. -/
theorem isMinor_completeBipartiteGraph_completeSplitGraph_min {k ℓ : ℕ}
    (hℓ : 0 < ℓ) (hlt : ℓ < k) :
    0 < min ℓ (k - ℓ) ∧ 2 * min ℓ (k - ℓ) ≤ k ∧
      (completeBipartiteGraph (Fin ℓ) (Fin (k - ℓ))).IsMinor
        (completeSplitGraph (min ℓ (k - ℓ)) (k - min ℓ (k - ℓ))) := by
  refine ⟨lt_min hℓ (Nat.sub_pos_of_lt hlt), by omega, ?_⟩
  by_cases hle : ℓ ≤ k - ℓ
  · rw [min_eq_left hle]
    exact IsMinor.of_injective_of_adj Function.injective_id
      (completeBipartiteGraph_le_completeSplitGraph ℓ (k - ℓ))
  · have hlt' : k - ℓ < ℓ := Nat.lt_of_not_ge hle
    rw [min_eq_right hlt'.le, Nat.sub_sub_self hlt.le]
    refine IsMinor.of_injective_of_adj (Equiv.sumComm _ _).injective fun x y hxy ↦ ?_
    rcases x with i | j <;> rcases y with i' | j'
    · simp at hxy
    · simp
    · simp
    · simp at hxy

/-- Parameter monotonicity for complete split graphs: `completeSplitGraph m₁ n₁` is a minor of
`completeSplitGraph m₂ n₂` whenever `m₁ ≤ m₂` and `m₁ + n₁ ≤ m₂ + n₂`. -/
theorem isMinor_completeSplitGraph_of_le {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂)
    (hmn : m₁ + n₁ ≤ m₂ + n₂) :
    (completeSplitGraph m₁ n₁).IsMinor (completeSplitGraph m₂ n₂) := by
  let f : Fin m₁ ⊕ Fin n₁ → Fin m₂ ⊕ Fin n₂
    | .inl i => .inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
    | .inr j =>
      if h : m₁ + j.val < m₂ then .inl ⟨m₁ + j.val, h⟩
      else .inr ⟨m₁ + j.val - m₂, by omega⟩
  have hf : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) heq
    · simp only [f, Sum.inl.injEq, Fin.mk.injEq] at heq
      exact congrArg Sum.inl (Fin.ext heq)
    · dsimp only [f] at heq
      split_ifs at heq
      simp only [Sum.inl.injEq, Fin.mk.injEq] at heq; omega
    · dsimp only [f] at heq
      split_ifs at heq
      simp only [Sum.inl.injEq, Fin.mk.injEq] at heq; omega
    · dsimp only [f] at heq
      split_ifs at heq with h₁ h₂ h₂
      · simp only [Sum.inl.injEq, Fin.mk.injEq] at heq
        exact congrArg Sum.inr (Fin.ext (by omega))
      · simp only [Sum.inr.injEq, Fin.mk.injEq] at heq
        exact congrArg Sum.inr (Fin.ext (by omega))
  refine IsMinor.of_injective_of_adj hf fun x y hxy ↦ ⟨hf.ne hxy.1, ?_⟩
  rcases hxy.2 with hx | hy
  · rcases x with i | j
    · exact Or.inl rfl
    · simp at hx
  · rcases y with i | j
    · exact Or.inr rfl
    · simp at hy

/-- Every graph containing a $K_k$-minor contains `completeSplitGraph m n` as a minor whenever
`m + n ≤ k`. -/
theorem HasCliqueMinor.isMinor_completeSplitGraph {V : Type*} {G : SimpleGraph V} {k m n : ℕ}
    (h : G.HasCliqueMinor k) (hmn : m + n ≤ k) : (completeSplitGraph m n).IsMinor G := by
  let f : Fin m ⊕ Fin n → Fin k := Fin.castLE hmn ∘ finSumFinEquiv
  have hf : Function.Injective f := (Fin.castLE_injective hmn).comp finSumFinEquiv.injective
  have hm_k : (completeSplitGraph m n).IsMinor (completeGraph (Fin k)) :=
    IsMinor.of_injective_of_adj hf fun _ _ hxy ↦ hf.ne hxy.1
  exact hm_k.trans ((hasCliqueMinor_iff G k).mp h)

/-- Every finite graph on at least `n` vertices contains the edgeless graph
`completeSplitGraph 0 n` as a minor. -/
theorem isMinor_completeSplitGraph_zero {V : Type*} [Finite V] (G : SimpleGraph V) {n : ℕ}
    (hn : n ≤ Nat.card V) : (completeSplitGraph 0 n).IsMinor G := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card] at hn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hn : Fintype.card (Fin 0 ⊕ Fin n) ≤ Fintype.card V)
  refine IsMinor.of_injective_of_adj f.injective fun x y hxy ↦ ?_
  rcases x with i | _ <;> rcases y with j | _
  · exact i.elim0
  · exact i.elim0
  · exact j.elim0
  · exact ((completeSplitGraph_adj_inr_inr 0 n _ _) hxy).elim

/-- Every finite graph with `2 ≤ G.chromaticNumber.toNat` contains the star
`completeSplitGraph 1 (G.chromaticNumber.toNat - 1)` as a minor (via `χ ≤ Δ + 1`). -/
theorem isMinor_completeSplitGraph_one_chromaticNumber_sub_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (hχ : 2 ≤ G.chromaticNumber.toNat) :
    (completeSplitGraph 1 (G.chromaticNumber.toNat - 1)).IsMinor G := by
  classical
  cases nonempty_fintype V
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    simp [chromaticNumber_eq_zero_of_isEmpty] at hχ
  have hfin_χ : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
  have hχ_le_deg : G.chromaticNumber ≤ (G.maxDegree + 1 : ℕ) := by
    have hd := G.chromaticNumber_le_degeneracy_add_one
    have hmax := G.degeneracy_le_maxDegree
    exact hd.trans (by exact_mod_cast Nat.add_le_add_right hmax 1)
  have hχ_toNat : G.chromaticNumber.toNat ≤ G.maxDegree + 1 := by
    rw [← ENat.natCast_toNat hfin_χ] at hχ_le_deg
    exact Nat.cast_le.mp hχ_le_deg
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hsub_le : G.chromaticNumber.toNat - 1 ≤ (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree, ← hv]
    omega
  have hcard_le : Fintype.card (Fin (G.chromaticNumber.toNat - 1)) ≤
      Fintype.card (G.neighborFinset v) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hsub_le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  let f : Fin 1 ⊕ Fin (G.chromaticNumber.toNat - 1) → V
    | .inl _ => v
    | .inr j => (e j).val
  have hf : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) heq
    · exact congrArg Sum.inl (Subsingleton.elim i₁ i₂)
    · have hadj : G.Adj v (e j₂).val := (mem_neighborFinset G v (e j₂).val).mp (e j₂).property
      exact absurd heq hadj.ne
    · have hadj : G.Adj v (e j₁).val := (mem_neighborFinset G v (e j₁).val).mp (e j₁).property
      exact absurd heq.symm hadj.ne
    · exact congrArg Sum.inr (e.injective (Subtype.ext heq))
  refine IsMinor.of_injective_of_adj hf fun x y hxy ↦ ?_
  rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
  · exact absurd (Subsingleton.elim i₁ i₂) (by simpa using hxy)
  · exact (mem_neighborFinset G v (e j₂).val).mp (e j₂).property
  · exact ((mem_neighborFinset G v (e j₁).val).mp (e j₁).property).symm
  · exact ((completeSplitGraph_adj_inr_inr _ _ j₁ j₂) hxy).elim

private def completeJoinGraph {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    SimpleGraph (W₁ ⊕ W₂) where
  Adj
    | .inl u₁, .inl v₁ => H₁.Adj u₁ v₁
    | .inr u₂, .inr v₂ => H₂.Adj u₂ v₂
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
  symm := ⟨by rintro (u | u) (v | v) h <;> first | exact h.symm | exact trivial⟩
  loopless := ⟨by rintro (u | u) h <;> exact SimpleGraph.irrefl _ h⟩

private noncomputable def induceImageSubtypeIso {V : Type*} (G : SimpleGraph V) {A : Set V}
    (S : Set A) : (G.induce A).induce S ≃g G.induce (Subtype.val '' S) where
  toFun x := ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
  invFun y :=
    let a := y.property.choose
    ⟨⟨y.val, y.property.choose_spec.2 ▸ a.property⟩, by
      have heq : (⟨y.val, y.property.choose_spec.2 ▸ a.property⟩ : A) = a :=
          Subtype.ext y.property.choose_spec.2.symm
      exact heq.symm ▸ y.property.choose_spec.1⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

private lemma isMinor_completeJoinGraph_of_isCompleteBetween {V W₁ W₂ : Type*}
    {G : SimpleGraph V} {A B : Set V} (hdisj : Disjoint A B) (hcomp : G.IsCompleteBetween A B)
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hA : H₁.IsMinor (G.induce A)) (hB : H₂.IsMinor (G.induce B)) :
    (completeJoinGraph H₁ H₂).IsMinor G := by
  obtain ⟨B₁, hB₁⟩ := isMinor_iff H₁ (G.induce A) |>.mp hA
  obtain ⟨B₂, hB₂⟩ := isMinor_iff H₂ (G.induce B) |>.mp hB
  let B' : W₁ ⊕ W₂ → Set V
    | .inl w₁ => Subtype.val '' B₁ w₁
    | .inr w₂ => Subtype.val '' B₂ w₂
  refine isMinor_iff _ _ |>.mpr ⟨B', isMinorModel_iff _ _ _ |>.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (w₁ | w₂)
    · exact (hB₁.nonempty w₁).image Subtype.val
    · exact (hB₂.nonempty w₂).image Subtype.val
  · rintro (w₁ | w₂)
    · exact (induceImageSubtypeIso G (B₁ w₁)).connected_iff.mp (hB₁.connected w₁)
    · exact (induceImageSubtypeIso G (B₂ w₂)).connected_iff.mp (hB₂.connected w₂)
  · rintro (u₁ | u₂) (v₁ | v₂) huv
    · exact Set.disjoint_image_of_injective Subtype.val_injective
        (hB₁.disjoint fun h ↦ huv (congrArg Sum.inl h))
    · refine hdisj.mono ?_ ?_
      · rintro _ ⟨a, _, rfl⟩; exact a.property
      · rintro _ ⟨b, _, rfl⟩; exact b.property
    · refine hdisj.symm.mono ?_ ?_
      · rintro _ ⟨b, _, rfl⟩; exact b.property
      · rintro _ ⟨a, _, rfl⟩; exact a.property
    · exact Set.disjoint_image_of_injective Subtype.val_injective
        (hB₂.disjoint fun h ↦ huv (congrArg Sum.inr h))
  · rintro (u₁ | u₂) (v₁ | v₂) hadj
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB₁.exists_adj hadj
      exact ⟨x.val, ⟨x, hx, rfl⟩, y.val, ⟨y, hy, rfl⟩, hxy⟩
    · obtain ⟨x, hx⟩ := hB₁.nonempty u₁
      obtain ⟨y, hy⟩ := hB₂.nonempty v₂
      exact ⟨x.val, ⟨x, hx, rfl⟩, y.val, ⟨y, hy, rfl⟩, hcomp x.property y.property⟩
    · obtain ⟨x, hx⟩ := hB₂.nonempty u₂
      obtain ⟨y, hy⟩ := hB₁.nonempty v₁
      exact ⟨x.val, ⟨x, hx, rfl⟩, y.val, ⟨y, hy, rfl⟩, (hcomp y.property x.property).symm⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB₂.exists_adj hadj
      exact ⟨x.val, ⟨x, hx, rfl⟩, y.val, ⟨y, hy, rfl⟩, hxy⟩

/-- Complete-join gluing for complete split graph minors across completely joined disjoint vertex
subsets `A` and `B`. -/
theorem isMinor_completeSplitGraph_of_isCompleteBetween {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hdisj : Disjoint A B) (hcomp : G.IsCompleteBetween A B) {m₁ n₁ m₂ n₂ : ℕ}
    (hA : (completeSplitGraph m₁ n₁).IsMinor (G.induce A))
    (hB : (completeSplitGraph m₂ n₂).IsMinor (G.induce B)) :
    (completeSplitGraph (m₁ + m₂) (n₁ + n₂)).IsMinor G := by
  let e : Fin (m₁ + m₂) ⊕ Fin (n₁ + n₂) ≃ (Fin m₁ ⊕ Fin n₁) ⊕ (Fin m₂ ⊕ Fin n₂) :=
    (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
  have hsub : (completeSplitGraph (m₁ + m₂) (n₁ + n₂)).IsMinor
      (completeJoinGraph (completeSplitGraph m₁ n₁) (completeSplitGraph m₂ n₂)) := by
    refine IsMinor.of_injective_of_adj e.injective fun x y hxy ↦ ?_
    rcases x with i | j <;> rcases y with i' | j'
    · have hij : i ≠ i' := (completeSplitGraph_adj_inl_inl _ _ _ _).mp hxy
      rcases hi : finSumFinEquiv.symm i with a | a <;>
        rcases hi' : finSumFinEquiv.symm i' with b | b
      · have hab : a ≠ b := fun h ↦ hij (finSumFinEquiv.symm.injective
          (hi.trans ((congrArg Sum.inl h).trans hi'.symm)))
        simpa [e, Equiv.sumSumSumComm, hi, hi', completeJoinGraph] using hab
      · simp [e, Equiv.sumSumSumComm, hi, hi', completeJoinGraph]
      · simp [e, Equiv.sumSumSumComm, hi, hi', completeJoinGraph]
      · have hab : a ≠ b := fun h ↦ hij (finSumFinEquiv.symm.injective
          (hi.trans ((congrArg Sum.inr h).trans hi'.symm)))
        simpa [e, Equiv.sumSumSumComm, hi, hi', completeJoinGraph] using hab
    · rcases hi : finSumFinEquiv.symm i with a | a <;>
        rcases hj' : finSumFinEquiv.symm j' with b | b <;>
        simp [e, Equiv.sumSumSumComm, hi, hj', completeJoinGraph]
    · rcases hj : finSumFinEquiv.symm j with a | a <;>
        rcases hi' : finSumFinEquiv.symm i' with b | b <;>
        simp [e, Equiv.sumSumSumComm, hj, hi', completeJoinGraph]
    · exact ((completeSplitGraph_adj_inr_inr _ _ j j') hxy).elim
  exact hsub.trans (isMinor_completeJoinGraph_of_isCompleteBetween hdisj hcomp hA hB)

/-- Complete-join gluing for complete bipartite graph minors across completely joined disjoint
vertex subsets `A` and `B`. -/
theorem isMinor_completeBipartiteGraph_of_isCompleteBetween {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hdisj : Disjoint A B) (hcomp : G.IsCompleteBetween A B) {a₁ b₁ a₂ b₂ : ℕ}
    (hA : (completeBipartiteGraph (Fin a₁) (Fin b₁)).IsMinor (G.induce A))
    (hB : (completeBipartiteGraph (Fin a₂) (Fin b₂)).IsMinor (G.induce B)) :
    (completeBipartiteGraph (Fin (a₁ + a₂)) (Fin (b₁ + b₂))).IsMinor G := by
  let e : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ≃ (Fin a₁ ⊕ Fin b₁) ⊕ (Fin a₂ ⊕ Fin b₂) :=
    (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
  have hsub : (completeBipartiteGraph (Fin (a₁ + a₂)) (Fin (b₁ + b₂))).IsMinor
      (completeJoinGraph (completeBipartiteGraph (Fin a₁) (Fin b₁))
        (completeBipartiteGraph (Fin a₂) (Fin b₂))) := by
    refine IsMinor.of_injective_of_adj e.injective fun x y hxy ↦ ?_
    rcases x with i | j <;> rcases y with i' | j'
    · simp at hxy
    · rcases hi : finSumFinEquiv.symm i with a | a <;>
        rcases hj' : finSumFinEquiv.symm j' with b | b <;>
        simp [e, Equiv.sumSumSumComm, hi, hj', completeJoinGraph]
    · rcases hj : finSumFinEquiv.symm j with a | a <;>
        rcases hi' : finSumFinEquiv.symm i' with b | b <;>
        simp [e, Equiv.sumSumSumComm, hj, hi', completeJoinGraph]
    · simp at hxy
  exact hsub.trans (isMinor_completeJoinGraph_of_isCompleteBetween hdisj hcomp hA hB)

/-- Complete-join gluing for clique minors across completely joined disjoint vertex subsets `A` and
`B`. -/
theorem hasCliqueMinor_add_of_isCompleteBetween {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hdisj : Disjoint A B) (hcomp : G.IsCompleteBetween A B) {k₁ k₂ : ℕ}
    (hA : (G.induce A).HasCliqueMinor k₁) (hB : (G.induce B).HasCliqueMinor k₂) :
    G.HasCliqueMinor (k₁ + k₂) := by
  rw [hasCliqueMinor_iff] at hA hB ⊢
  have hsub : (⊤ : SimpleGraph (Fin (k₁ + k₂))).IsMinor
      (completeJoinGraph (⊤ : SimpleGraph (Fin k₁)) (⊤ : SimpleGraph (Fin k₂))) := by
    refine IsMinor.of_injective_of_adj finSumFinEquiv.symm.injective fun i j hij ↦ ?_
    have hne : finSumFinEquiv.symm i ≠ finSumFinEquiv.symm j :=
      finSumFinEquiv.symm.injective.ne hij
    rcases hi : finSumFinEquiv.symm i with a | a <;>
      rcases hj : finSumFinEquiv.symm j with b | b
    · have hab : a ≠ b := fun h ↦ hne (hi.trans ((congrArg Sum.inl h).trans hj.symm))
      simpa [completeJoinGraph] using hab
    · simp [completeJoinGraph]
    · simp [completeJoinGraph]
    · have hab : a ≠ b := fun h ↦ hne (hi.trans ((congrArg Sum.inr h).trans hj.symm))
      simpa [completeJoinGraph] using hab
  exact hsub.trans (isMinor_completeJoinGraph_of_isCompleteBetween hdisj hcomp hA hB)

end CompleteSplitMinors

section ConjectureDefs

/-- **Seymour–Woodall Conjecture**: for every finite simple graph $G$ and every integer $\ell$ with
$0 < \ell < \chi(G)$, $G$ contains the complete bipartite graph $K_{\ell, \chi(G) - \ell}$ as a
minor. -/
def SeymourWoodallConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ℓ : ℕ),
    0 < ℓ → ℓ < G.chromaticNumber.toNat →
    (completeBipartiteGraph (Fin ℓ) (Fin (G.chromaticNumber.toNat - ℓ))).IsMinor G

lemma seymourWoodallConjecture_def :
    SeymourWoodallConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ℓ : ℕ),
        0 < ℓ → ℓ < G.chromaticNumber.toNat →
        (completeBipartiteGraph (Fin ℓ) (Fin (G.chromaticNumber.toNat - ℓ))).IsMinor G := rfl

@[simp, grind =]
lemma seymourWoodallConjecture_iff_fin :
    SeymourWoodallConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ℓ : ℕ),
        0 < ℓ → ℓ < G.chromaticNumber.toNat →
        (completeBipartiteGraph (Fin ℓ) (Fin (G.chromaticNumber.toNat - ℓ))).IsMinor G := Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.SeymourWoodallConjecture` over arbitrary
`Fintype` vertex types. -/
theorem seymourWoodallConjecture_iff.{u} :
    SeymourWoodallConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (ℓ : ℕ),
        0 < ℓ → ℓ < G.chromaticNumber.toNat →
        (completeBipartiteGraph (Fin ℓ) (Fin (G.chromaticNumber.toNat - ℓ))).IsMinor G := by
  constructor
  · intro h V _ G ℓ hℓ hlt
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e
    let iso : G' ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hch : G'.chromaticNumber = G.chromaticNumber := chromaticNumber_congr iso
    have hlt' : ℓ < G'.chromaticNumber.toNat := hch ▸ hlt
    have hm := h (Fintype.card V) G' ℓ hℓ hlt'
    rw [hch] at hm
    exact iso.isMinor_congr_right.mp hm
  · intro h n G ℓ hℓ hlt
    let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hch : (G.comap Equiv.ulift.{u}).chromaticNumber = G.chromaticNumber :=
      chromaticNumber_congr iso
    have hm := h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u}) ℓ hℓ (hch ▸ hlt)
    rw [hch] at hm
    exact iso.isMinor_congr_right.mp hm

/-- Universe-polymorphic elimination of `SimpleGraph.SeymourWoodallConjecture` over arbitrary
`[Finite V]` vertex types. -/
theorem SeymourWoodallConjecture.isMinor.{u} (h : SeymourWoodallConjecture) {V : Type u}
    [Finite V] (G : SimpleGraph V) {ℓ : ℕ} (hℓ : 0 < ℓ) (hlt : ℓ < G.chromaticNumber.toNat) :
    (completeBipartiteGraph (Fin ℓ) (Fin (G.chromaticNumber.toNat - ℓ))).IsMinor G := by
  obtain ⟨hfin⟩ := nonempty_fintype V
  exact seymourWoodallConjecture_iff.{u}.mp h V G ℓ hℓ hlt

/-- **Independence-two Hadwiger Conjecture**: every finite simple graph $G$ with $\alpha(G) \le 2$
contains a $K_{\chi(G)}$-minor. -/
def IndepTwoHadwigerConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.indepNum ≤ 2 → G.HasCliqueMinor G.chromaticNumber.toNat

lemma indepTwoHadwigerConjecture_def :
    IndepTwoHadwigerConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.indepNum ≤ 2 → G.HasCliqueMinor G.chromaticNumber.toNat := rfl

@[simp, grind =]
lemma indepTwoHadwigerConjecture_iff_fin :
    IndepTwoHadwigerConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.indepNum ≤ 2 → G.HasCliqueMinor G.chromaticNumber.toNat := Iff.rfl

private lemma indepNum_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.indepNum = H.indepNum := by
  have hmem : ∀ n : ℕ, (∃ s : Finset V, G.IsNIndepSet n s) ↔ (∃ t : Finset W, H.IsNIndepSet n t) :=
    fun n ↦ ⟨fun ⟨s, hs⟩ ↦ ⟨s.map e.toEquiv.toEmbedding,
      ⟨fun x hx y hy hne hadj ↦ by
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
        rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
        exact hs.isIndepSet ha hb (fun hab ↦ hne (congrArg e hab)) (e.map_rel_iff.mp hadj),
        by simp [hs.card_eq]⟩⟩,
      fun ⟨t, ht⟩ ↦ ⟨t.map e.symm.toEquiv.toEmbedding,
      ⟨fun x hx y hy hne hadj ↦ by
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
        rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
        exact ht.isIndepSet ha hb (fun hab ↦ hne (congrArg e.symm hab))
          (e.symm.map_rel_iff.mp hadj),
        by simp [ht.card_eq]⟩⟩⟩
  simp only [indepNum, hmem]

private lemma iso_hasCliqueMinor_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (iso : G ≃g H) : G.HasCliqueMinor k ↔ H.HasCliqueMinor k := by
  simp_rw [hasCliqueMinor_iff]
  exact iso.isMinor_congr_right

/-- Universe-polymorphic characterization of `SimpleGraph.IndepTwoHadwigerConjecture`. -/
theorem indepTwoHadwigerConjecture_iff.{u} :
    IndepTwoHadwigerConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.indepNum ≤ 2 → G.HasCliqueMinor G.chromaticNumber.toNat := by
  constructor
  · intro h V _ G hα
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let iso : G.comap e ≃g G := Iso.comap e G
    have hch : (G.comap e).chromaticNumber = G.chromaticNumber := chromaticNumber_congr iso
    have hind : (G.comap e).indepNum = G.indepNum := indepNum_eq_of_iso iso
    have hm := h (Fintype.card V) (G.comap e) (hind ▸ hα)
    rw [hch] at hm
    exact (iso_hasCliqueMinor_iff iso).mp hm
  · intro h n G hα
    let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hch : (G.comap Equiv.ulift.{u}).chromaticNumber = G.chromaticNumber :=
      chromaticNumber_congr iso
    have hind : (G.comap Equiv.ulift.{u}).indepNum = G.indepNum := indepNum_eq_of_iso iso
    have hm := h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u}) (hind ▸ hα)
    rw [hch] at hm
    exact (iso_hasCliqueMinor_iff iso).mp hm

/-- Universe-polymorphic elimination of `SimpleGraph.IndepTwoHadwigerConjecture`. -/
theorem IndepTwoHadwigerConjecture.hasCliqueMinor.{u} (h : IndepTwoHadwigerConjecture)
    {V : Type u} [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2) :
    G.HasCliqueMinor G.chromaticNumber.toNat := by
  obtain ⟨hfin⟩ := nonempty_fintype V
  exact indepTwoHadwigerConjecture_iff.{u}.mp h V G hα

/-- **Independence-two half-order minor conjecture** (Duchet–Meyniel): every finite simple graph $G$
on $n$ vertices with $\alpha(G) \le 2$ contains a $K_{\lceil n/2 \rceil}$-minor. -/
def IndepTwoHalfOrderMinorConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.indepNum ≤ 2 → G.HasCliqueMinor ((n + 1) / 2)

lemma indepTwoHalfOrderMinorConjecture_def :
    IndepTwoHalfOrderMinorConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.indepNum ≤ 2 → G.HasCliqueMinor ((n + 1) / 2) := rfl

@[simp, grind =]
lemma indepTwoHalfOrderMinorConjecture_iff_fin :
    IndepTwoHalfOrderMinorConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.indepNum ≤ 2 → G.HasCliqueMinor ((n + 1) / 2) :=
  Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.IndepTwoHalfOrderMinorConjecture`. -/
theorem indepTwoHalfOrderMinorConjecture_iff.{u} :
    IndepTwoHalfOrderMinorConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.indepNum ≤ 2 → G.HasCliqueMinor ((Fintype.card V + 1) / 2) := by
  constructor
  · intro h V _ G hα
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let iso : G.comap e ≃g G := Iso.comap e G
    have hind : (G.comap e).indepNum = G.indepNum := indepNum_eq_of_iso iso
    exact (iso_hasCliqueMinor_iff iso).mp (h (Fintype.card V) (G.comap e) (hind ▸ hα))
  · intro h n G hα
    let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hind : (G.comap Equiv.ulift.{u}).indepNum = G.indepNum := indepNum_eq_of_iso iso
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hm := h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u}) (hind ▸ hα)
    rw [hcard] at hm
    exact (iso_hasCliqueMinor_iff iso).mp hm

/-- Universe-polymorphic elimination of `SimpleGraph.IndepTwoHalfOrderMinorConjecture`. -/
theorem IndepTwoHalfOrderMinorConjecture.hasCliqueMinor.{u} (h : IndepTwoHalfOrderMinorConjecture)
    {V : Type u} [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2) :
    G.HasCliqueMinor ((Nat.card V + 1) / 2) := by
  obtain ⟨hfin⟩ := nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  exact indepTwoHalfOrderMinorConjecture_iff.{u}.mp h V G hα

end ConjectureDefs

section ImplicationsAndSmallOrder

/-- Every finite simple graph with $\alpha(G) \le 2$ satisfies $|V| \le 2\,\chi(G)$. -/
theorem natCard_le_two_mul_toNat_chromaticNumber_of_indepNum_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hα : G.indepNum ≤ 2) :
    Nat.card V ≤ 2 * G.chromaticNumber.toNat := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  exact (card_le_indepNum_mul_toNat_chromaticNumber G).trans (Nat.mul_le_mul_right _ hα)

/-- Every finite simple graph with $\alpha(G) \le 2$ satisfies $\lceil |V| / 2 \rceil \le \chi(G)$.
-/
theorem ceilDiv_two_le_toNat_chromaticNumber_of_indepNum_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hα : G.indepNum ≤ 2) :
    (Nat.card V + 1) / 2 ≤ G.chromaticNumber.toNat := by
  have h := natCard_le_two_mul_toNat_chromaticNumber_of_indepNum_le_two hα
  omega

/-- Hadwiger's Conjecture implies the Seymour–Woodall Conjecture. -/
theorem HadwigerConjecture.seymourWoodallConjecture (h : HadwigerConjecture) :
    SeymourWoodallConjecture := by
  intro n G ℓ hℓ hlt
  have hm : G.HasCliqueMinor G.chromaticNumber.toNat := h n G
  let f : Fin ℓ ⊕ Fin (G.chromaticNumber.toNat - ℓ) → Fin G.chromaticNumber.toNat :=
    Fin.castLE (by omega) ∘ finSumFinEquiv
  have hf : Function.Injective f := (Fin.castLE_injective _).comp finSumFinEquiv.injective
  have hsub : (completeBipartiteGraph (Fin ℓ) (Fin (G.chromaticNumber.toNat - ℓ))).IsMinor
      (completeGraph (Fin G.chromaticNumber.toNat)) :=
    IsMinor.of_injective_of_adj hf fun _ _ huv ↦ hf.ne huv.ne
  exact hsub.trans ((hasCliqueMinor_iff G G.chromaticNumber.toNat).mp hm)

/-- Hadwiger's Conjecture implies the independence-two Hadwiger Conjecture. -/
theorem HadwigerConjecture.indepTwoHadwigerConjecture (h : HadwigerConjecture) :
    IndepTwoHadwigerConjecture :=
  fun n G _ ↦ h n G

private lemma hasCliqueMinor_anti_le {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : G.HasCliqueMinor k₂) : G.HasCliqueMinor k₁ := by
  rw [hasCliqueMinor_iff] at h ⊢
  exact (IsMinor.of_injective_of_adj (Fin.castLE_injective hle)
    fun _ _ hab ↦ (Fin.castLE_injective hle).ne hab).trans h

/-- The independence-two Hadwiger Conjecture implies the independence-two half-order minor
conjecture. -/
theorem IndepTwoHadwigerConjecture.indepTwoHalfOrderMinorConjecture
    (h : IndepTwoHadwigerConjecture) : IndepTwoHalfOrderMinorConjecture := by
  intro n G hα
  have hle : (n + 1) / 2 ≤ G.chromaticNumber.toNat := by
    simpa using ceilDiv_two_le_toNat_chromaticNumber_of_indepNum_le_two hα
  exact hasCliqueMinor_anti_le hle (h n G hα)

/-- Unconditional small-order theorem: every finite simple graph $G$ on at most $6$ vertices with
$\alpha(G) \le 2$ contains a $K_{\lceil |V| / 2 \rceil}$-minor. -/
theorem hasCliqueMinor_half_of_indepNum_le_two_of_card_le_six {V : Type*} [Finite V]
    {G : SimpleGraph V} (hcard : Nat.card V ≤ 6) (hα : G.indepNum ≤ 2) :
    G.HasCliqueMinor ((Nat.card V + 1) / 2) := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card] at hcard ⊢
  set n := Fintype.card V
  have hzero : n = 0 → G.HasCliqueMinor ((n + 1) / 2) := fun hn ↦ by
    have hdiv : (n + 1) / 2 = 0 := by omega
    rw [hdiv, hasCliqueMinor_iff]
    exact IsMinor.of_injective_of_adj (f := Fin.elim0) (fun i ↦ i.elim0) fun i ↦ i.elim0
  have hone : (n = 1 ∨ n = 2) → G.HasCliqueMinor ((n + 1) / 2) := fun hn ↦ by
    have hdiv : (n + 1) / 2 = 1 := by omega
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hne
    rw [hdiv, hasCliqueMinor_iff]
    exact IsMinor.of_injective_of_adj (f := fun _ : Fin 1 ↦ v)
      (Function.injective_of_subsingleton _) fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  have htwo : (n = 3 ∨ n = 4) → G.HasCliqueMinor ((n + 1) / 2) := fun hn ↦ by
    have hdiv : (n + 1) / 2 = 2 := by omega
    have hadj : ∃ u v : V, G.Adj u v := by
      by_contra hno
      push Not at hno
      have hind : G.IsIndepSet (Finset.univ : Finset V) := fun u _ v _ _ hadj ↦ hno u v hadj
      have hle : n ≤ G.indepNum := by simpa [n] using hind.card_le_indepNum
      omega
    obtain ⟨u, v, huv⟩ := hadj
    let f : Fin 2 → V | 0 => u | 1 => v
    have hf : Function.Injective f := by
      intro i j heq
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd heq huv.ne | exact absurd heq.symm huv.ne
    rw [hdiv, hasCliqueMinor_iff]
    refine IsMinor.of_injective_of_adj hf fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact huv | exact huv.symm
  have hthree : (n = 5 ∨ n = 6) → G.HasCliqueMinor ((n + 1) / 2) := fun hn ↦ by
    have hdiv : (n + 1) / 2 = 3 := by omega
    have hnc : ¬ G.Colorable 2 := by
      intro hc
      have hχ : G.chromaticNumber.toNat ≤ 2 := by
        have hle := hc.chromaticNumber_le
        have hfin : G.chromaticNumber ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
        rw [← ENat.natCast_toNat hfin] at hle
        exact Nat.cast_le.mp hle
      have hle := natCard_le_two_mul_toNat_chromaticNumber_of_indepNum_le_two hα
      rw [Nat.card_eq_fintype_card] at hle
      omega
    have hnotacyc : ¬ G.IsAcyclic := fun hacyc ↦ hnc hacyc.colorable_two
    obtain ⟨u, p, hp⟩ := not_isAcyclic_iff_exists_isCycle.mp hnotacyc
    have hm3 : 3 ≤ p.length := hp.three_le_length
    let B : Fin 3 → Set V
      | 0 => {p.getVert 0}
      | 1 => {p.getVert 1}
      | 2 => {x : V | ∃ i : ℕ, 2 ≤ i ∧ i < p.length ∧ x = p.getVert i}
    rw [hdiv, hasCliqueMinor_iff, isMinor_iff]
    refine ⟨B, isMinorModel_iff _ _ _ |>.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro k; fin_cases k
      · exact ⟨p.getVert 0, rfl⟩
      · exact ⟨p.getVert 1, rfl⟩
      · exact ⟨p.getVert 2, 2, le_rfl, by omega, rfl⟩
    · intro k; fin_cases k
      · rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨p.getVert 0, rfl⟩⟩⟩
      · rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨p.getVert 1, rfl⟩⟩⟩
      · have hreach : ∀ i : ℕ, ∀ (hi2 : 2 ≤ i) (hil : i < p.length),
            (G.induce (B 2)).Reachable
              ⟨p.getVert 2, 2, le_rfl, by omega, rfl⟩
              ⟨p.getVert i, i, hi2, hil, rfl⟩ := by
          intro i
          induction i with
          | zero => intro h2; omega
          | succ j ih =>
            intro hj2 hjl
            by_cases hj : j = 1
            · subst hj; exact .refl _
            · have hj2' : 2 ≤ j := by omega
              have hstep : (G.induce (B 2)).Adj
                  ⟨p.getVert j, j, hj2', by omega, rfl⟩
                  ⟨p.getVert (j + 1), j + 1, hj2, hjl, rfl⟩ :=
                p.adj_getVert_succ (by omega)
              exact (ih hj2' (by omega)).trans hstep.reachable
        rw [connected_iff]
        refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨p.getVert 2, 2, le_rfl, by omega, rfl⟩⟩⟩
        rcases hx with ⟨i, hi2, hil, rfl⟩
        rcases hy with ⟨j, hj2, hjl, rfl⟩
        exact (hreach i hi2 hil).symm.trans (hreach j hj2 hjl)
    · have hinj := hp.getVert_injOn'
      intro k₁ k₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      fin_cases k₁ <;> fin_cases k₂
      · exact hne rfl
      · rcases hx₁ with rfl; rcases hx₂ with hx₂
        exact absurd (hinj (by simp; omega) (by simp; omega) hx₂) (by decide)
      · rcases hx₁ with rfl; rcases hx₂ with ⟨i, hi2, hil, hxi⟩
        have h0i : 0 = i := hinj (by simp; omega) (by simp; omega) hxi
        omega
      · rcases hx₁ with rfl; rcases hx₂ with hx₂
        exact absurd (hinj (by simp; omega) (by simp; omega) hx₂) (by decide)
      · exact hne rfl
      · rcases hx₁ with rfl; rcases hx₂ with ⟨i, hi2, hil, hxi⟩
        have h1i : 1 = i := hinj (by simp; omega) (by simp; omega) hxi
        omega
      · rcases hx₁ with ⟨i, hi2, hil, rfl⟩; rcases hx₂ with hx₂
        have hi0 : i = 0 := hinj (by simp; omega) (by simp; omega) hx₂
        omega
      · rcases hx₁ with ⟨i, hi2, hil, rfl⟩; rcases hx₂ with hx₂
        have hi1 : i = 1 := hinj (by simp; omega) (by simp; omega) hx₂
        omega
      · exact hne rfl
    · intro k₁ k₂ hne
      have h01 : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      have h12 : G.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
      have hlast : G.Adj (p.getVert (p.length - 1)) (p.getVert 0) := by
        have hadj := p.adj_getVert_succ (show p.length - 1 < p.length by omega)
        rw [Nat.sub_add_cancel (by omega), p.getVert_length] at hadj
        rwa [p.getVert_zero]
      fin_cases k₁ <;> fin_cases k₂
      · exact absurd rfl hne
      · exact ⟨p.getVert 0, rfl, p.getVert 1, rfl, h01⟩
      · exact ⟨p.getVert 0, rfl, p.getVert (p.length - 1),
          ⟨p.length - 1, by omega, by omega, rfl⟩, hlast.symm⟩
      · exact ⟨p.getVert 1, rfl, p.getVert 0, rfl, h01.symm⟩
      · exact absurd rfl hne
      · exact ⟨p.getVert 1, rfl, p.getVert 2, ⟨2, le_rfl, by omega, rfl⟩, h12⟩
      · exact ⟨p.getVert (p.length - 1), ⟨p.length - 1, by omega, by omega, rfl⟩,
          p.getVert 0, rfl, hlast⟩
      · exact ⟨p.getVert 2, ⟨2, le_rfl, by omega, rfl⟩, p.getVert 1, rfl, h12.symm⟩
      · exact absurd rfl hne
  rcases (by omega : n = 0 ∨ (n = 1 ∨ n = 2) ∨ (n = 3 ∨ n = 4) ∨ (n = 5 ∨ n = 6)) with
    h0 | h12 | h34 | h56
  · exact hzero h0
  · exact hone h12
  · exact htwo h34
  · exact hthree h56

/-- Sharpness witness for `hasCliqueMinor_half_of_indepNum_le_two_of_card_le_six`: the edgeless
graph on `Fin 3` contains no $K_2$-minor. -/
theorem not_hasCliqueMinor_bot_fin_three_two : ¬ (⊥ : SimpleGraph (Fin 3)).HasCliqueMinor 2 := by
  intro h
  rw [hasCliqueMinor_iff, isMinor_iff] at h
  obtain ⟨B, hB⟩ := h
  obtain ⟨x, _, y, _, hxy⟩ := hB.exists_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
  exact hxy

/-- Sharpness witness complement: the edgeless graph on `Fin 3` has independence number `3`. -/
theorem indepNum_bot_fin_three : (⊥ : SimpleGraph (Fin 3)).indepNum = 3 := by
  rw [← cliqueNum_compl, compl_bot, cliqueNum_top, Nat.card_fin]

/-- Sharpness witness for `C_5`: `completeSplitGraph 2 2` is not a minor of `cycleGraph 5`. -/
theorem not_isMinor_completeSplitGraph_two_two_cycleGraph_five :
    ¬ (completeSplitGraph 2 2).IsMinor (cycleGraph 5) := by
  classical
  intro h
  rw [isMinor_iff] at h
  obtain ⟨B, hB⟩ := h
  let S : Fin 2 ⊕ Fin 2 → Finset (Fin 5) := fun w ↦ (B w).toFinset
  have hcard_pos : ∀ w, 1 ≤ (S w).card := fun w ↦ by
    obtain ⟨v, hv⟩ := hB.nonempty w
    exact Finset.card_pos.mpr ⟨v, Set.mem_toFinset.mpr hv⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 2 ⊕ Fin 2)) S :=
    fun u _ v _ huv ↦ Finset.disjoint_left.mpr fun x hxu hxv ↦
      Set.disjoint_left.mp (hB.disjoint huv)
        (Set.mem_toFinset.mp hxu) (Set.mem_toFinset.mp hxv)
  have hsum : ∑ w : Fin 2 ⊕ Fin 2, (S w).card ≤ 5 := by
    calc ∑ w : Fin 2 ⊕ Fin 2, (S w).card
        = ((Finset.univ : Finset (Fin 2 ⊕ Fin 2)).biUnion S).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_univ _
      _ = 5 := Fintype.card_fin 5
  have hsingle : (S (.inl 0)).card = 1 ∨ (S (.inl 1)).card = 1 := by
    have h0 := hcard_pos (.inl 0)
    have h1 := hcard_pos (.inl 1)
    have h2 := hcard_pos (.inr 0)
    have h3 := hcard_pos (.inr 1)
    have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hsplit : ∑ w : Fin 2 ⊕ Fin 2, (S w).card =
        (S (.inl 0)).card + (S (.inl 1)).card + (S (.inr 0)).card + (S (.inr 1)).card := by
      rw [Fintype.sum_sum_type, huniv2, Finset.sum_pair (by decide),
        Finset.sum_pair (by decide)]
      omega
    omega
  have hdeg_le : ∀ u : Fin 2 ⊕ Fin 2, u.isLeft → (S u).card = 1 → False := by
    intro u hu hcard1
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
    have hBu : B u = {v} := by
      ext x
      rw [← Set.mem_toFinset, show (B u).toFinset = S u from rfl, hv,
        Finset.mem_singleton, Set.mem_singleton_iff]
    have hex : ∀ w : Fin 2 ⊕ Fin 2, w ≠ u → ∃ y ∈ S w, (cycleGraph 5).Adj v y := by
      intro w hwu
      have hadj : (completeSplitGraph 2 2).Adj u w := ⟨hwu.symm, Or.inl hu⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
      rw [hBu, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨y, Set.mem_toFinset.mpr hy, hxy⟩
    choose g hgS hgadj using hex
    let g₀ : Fin 2 ⊕ Fin 2 → Fin 5 := fun w ↦ if h : w = u then v else g w h
    have hmaps : Set.MapsTo g₀ (Finset.univ.erase u : Finset (Fin 2 ⊕ Fin 2))
        ((cycleGraph 5).neighborFinset v) := by
      intro w hw
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_coe.mp hw)).1
      simp only [g₀, hwu, ↓reduceDIte, Finset.mem_coe, mem_neighborFinset]
      exact hgadj w hwu
    have hinj : Set.InjOn g₀ (Finset.univ.erase u : Finset (Fin 2 ⊕ Fin 2)) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have hwu₁ : w₁ ≠ u := (Finset.mem_erase.mp (Finset.mem_coe.mp hw₁)).1
      have hwu₂ : w₂ ≠ u := (Finset.mem_erase.mp (Finset.mem_coe.mp hw₂)).1
      by_contra hne
      simp only [g₀, hwu₁, hwu₂, ↓reduceDIte] at heq
      exact Finset.disjoint_left.mp (hdisj (Finset.mem_univ _) (Finset.mem_univ _) hne)
        (hgS w₁ hwu₁) (heq ▸ hgS w₂ hwu₂)
    have hle := Finset.card_le_card_of_injOn g₀ hmaps hinj
    have hcard_erase : (Finset.univ.erase u : Finset (Fin 2 ⊕ Fin 2)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u)]
      rfl
    have hcard_nbr : ((cycleGraph 5).neighborFinset v).card = 2 := by
      rw [card_neighborFinset_eq_degree, cycleGraph_degree_three_le]
    omega
  rcases hsingle with h0 | h1
  · exact hdeg_le (.inl 0) rfl h0
  · exact hdeg_le (.inl 1) rfl h1

/-- Combined sharpness witness on `cycleGraph 5`: $\alpha(C_5) = 2$ and $\chi(C_5) = 3$, yet
`completeSplitGraph 2 2` is not a minor of `cycleGraph 5`. -/
theorem cycleGraph_five_completeSplit_witness :
    (cycleGraph 5).indepNum = 2 ∧ (cycleGraph 5).chromaticNumber = 3 ∧
      ¬ (completeSplitGraph 2 2).IsMinor (cycleGraph 5) :=
  ⟨indepNum_cycleGraph_five, chromaticNumber_cycleGraph_five,
    not_isMinor_completeSplitGraph_two_two_cycleGraph_five⟩

end ImplicationsAndSmallOrder

end SimpleGraph
