module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Chromatic Polynomials of Finite Simple Graphs

This module develops the foundational theory of chromatic polynomials on finite simple graphs
under `[Finite V]` and `Nat.card V`:

1. **Independent-set partitions (`SimpleGraph.IsIndepPartition`,
   `SimpleGraph.indepPartitionCount`)**: partitions of the vertex set into nonempty independent
   sets (color classes), their count $a_k(G)$ by block size, vanishing above `Nat.card V`, and
   isomorphism invariance.
2. **Proper coloring counts (`SimpleGraph.coloringCount`)**: the number $P(G, \lambda)$ of proper
   $\lambda$-colorings `G.Coloring (Fin λ)`, isomorphism invariance, the falling-factorial
   expansion $P(G, \lambda) = \sum_{k=0}^{|V|} a_k(G) (\lambda)_k$, the lower bound
   $(\lambda)_{|V|} \le P(G, \lambda)$, positivity for $\lambda \ge |V|$, and explicit counts for
   edgeless graphs, complete graphs, and disjoint sums.
3. **Chromatic polynomial (`SimpleGraph.chromaticPoly`)**: the integer polynomial
   $\chi_G(X) = \sum_{k=0}^{|V|} a_k(G) (X)_k \in \mathbb{Z}[X]$ in the descending Pochhammer
   basis, evaluation at natural numbers $\chi_G(\lambda) = P(G, \lambda)$, polynomial uniqueness
   from coloring counts, isomorphism invariance, explicit formulas for $\perp$, $\top$, disjoint
   sums $G \oplus_g H$, and sums with a singleton vertex, and positivity for $\lambda \ge |V|$.
4. **Deletion-contraction and simplicial clique attachment**: the deletion-contraction recurrence
   $\chi_G = \chi_{G - e} - \chi_{G / e}$ using `SimpleGraph.deleteEdges` and
   `SimpleGraph.contractEdge`, together with the clique-attachment formula
   $\chi_G = (X - |N_G(v)|) \chi_{G - v}$ whenever $N_G(v)$ is a clique, plus isolated-vertex and
   leaf corollaries, all under `[Finite V]` with zero auxiliary subtype or quotient `Fintype`
   binders.
5. **Concrete witnesses**: explicit chromatic polynomials and coloring counts for $K_3$ and $P_3$
   proved under standard Lean axioms.

## Main declarations

* `SimpleGraph.IsIndepPartition`, `SimpleGraph.isIndepPartition_def`,
  `SimpleGraph.isIndepPartition_iff`, `SimpleGraph.Iso.isIndepPartition_image_iff`,
  `SimpleGraph.indepPartitionCount`, `SimpleGraph.indepPartitionCount_def`,
  `SimpleGraph.indepPartitionCount_eq_zero_of_natCard_lt`,
  `SimpleGraph.indepPartitionCount_eq_zero_of_card_lt`, `SimpleGraph.Iso.indepPartitionCount_eq`.
* `SimpleGraph.coloringCount`, `SimpleGraph.coloringCount_def`,
  `SimpleGraph.Iso.coloringCount_eq`, `SimpleGraph.coloringCount_eq_sum_indepPartitionCount`,
  `SimpleGraph.descFactorial_le_coloringCount`, `SimpleGraph.coloringCount_pos_of_natCard_le`,
  `SimpleGraph.coloringCount_pos_of_card_le`, `SimpleGraph.coloringCount_bot`,
  `SimpleGraph.coloringCount_top`, `SimpleGraph.coloringCount_sum`.
* `SimpleGraph.chromaticPoly`, `SimpleGraph.chromaticPoly_def`,
  `SimpleGraph.chromaticPoly_eval_natCast`,
  `SimpleGraph.chromaticPoly_eq_of_forall_ge_eval_natCast_eq`,
  `SimpleGraph.chromaticPoly_eq_of_coloringCount_eq`, `SimpleGraph.Iso.chromaticPoly_eq`,
  `SimpleGraph.chromaticPoly_bot`, `SimpleGraph.chromaticPoly_top`,
  `SimpleGraph.chromaticPoly_sum`, `SimpleGraph.chromaticPoly_of_unique`,
  `SimpleGraph.chromaticPoly_sum_of_unique`, `SimpleGraph.chromaticPoly_sum_bot_of_unique`,
  `SimpleGraph.chromaticPoly_eval_pos_of_natCard_le`,
  `SimpleGraph.chromaticPoly_eval_pos_of_card_le`.
* `SimpleGraph.coloringCount_add_contractEdge_eq_deleteEdges`,
  `SimpleGraph.chromaticPoly_eq_deleteEdges_sub_contractEdge`,
  `SimpleGraph.coloringCount_eq_mul_of_isClique_neighborSet`,
  `SimpleGraph.chromaticPoly_eq_X_sub_ncard_mul_induce`,
  `SimpleGraph.chromaticPoly_eq_X_mul_induce_of_neighborSet_empty`,
  `SimpleGraph.chromaticPoly_eq_X_sub_one_mul_induce_of_ncard_eq_one`.
* `SimpleGraph.chromaticPoly_completeGraph_fin3`, `SimpleGraph.chromaticPoly_pathGraph_three`.

## References

* Wushuang Zhai, Yan Yang, *Counterexamples to two conjectures on mean color numbers of graphs*,
  arXiv:2405.01890 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section IndepPartitions

variable {V W : Type*}

/-- A collection `P : Set (Set V)` is an *independent-set partition* of `G` if `P` is a partition
of `V` (`Setoid.IsPartition P`) whose blocks are all independent sets of `G`. -/
@[expose] def IsIndepPartition (G : SimpleGraph V) (P : Set (Set V)) : Prop :=
  Setoid.IsPartition P ∧ ∀ B ∈ P, G.IsIndepSet B

/-- Definitional expansion of `SimpleGraph.IsIndepPartition`. -/
lemma isIndepPartition_def (G : SimpleGraph V) (P : Set (Set V)) :
    G.IsIndepPartition P = (Setoid.IsPartition P ∧ ∀ B ∈ P, G.IsIndepSet B) := rfl

/-- Characterization of `SimpleGraph.IsIndepPartition`. -/
@[simp, grind =]
lemma isIndepPartition_iff {G : SimpleGraph V} {P : Set (Set V)} :
    G.IsIndepPartition P ↔ Setoid.IsPartition P ∧ ∀ B ∈ P, G.IsIndepSet B := Iff.rfl

private lemma image_symm_image_blocks (e : V ≃ W) (P : Set (Set V)) :
    (fun B ↦ e.symm '' B) '' ((fun B ↦ e '' B) '' P) = P := by
  ext B
  simp only [Set.mem_image, exists_exists_and_eq_and]
  refine ⟨?_, fun hB ↦ ⟨B, hB, by ext x; simp⟩⟩
  rintro ⟨B', hB', rfl⟩
  convert hB' using 1
  ext x
  simp

private lemma isPartition_image_equiv {e : V ≃ W} {P : Set (Set V)} (hP : Setoid.IsPartition P) :
    Setoid.IsPartition ((fun B ↦ e '' B) '' P) := by
  refine ⟨?_, fun w ↦ ?_⟩
  · rintro ⟨B, hB, hBe⟩
    exact hP.1 (by rwa [Set.image_eq_empty.mp hBe] at hB)
  · obtain ⟨B, ⟨hBP, hmem⟩, huniq⟩ := hP.2 (e.symm w)
    refine ⟨e '' B, ⟨⟨B, hBP, rfl⟩, ⟨e.symm w, hmem, e.apply_symm_apply w⟩⟩, ?_⟩
    rintro _ ⟨⟨B', hB', rfl⟩, ⟨v, hv, hvw⟩⟩
    have hv' : v = e.symm w := e.injective (by simpa using hvw)
    rw [huniq B' ⟨hB', hv' ▸ hv⟩]

/-- Graph isomorphisms preserve independent-set partitions by pushing blocks forward along the
underlying bijection. -/
lemma Iso.isIndepPartition_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {P : Set (Set V)} :
    H.IsIndepPartition ((fun B ↦ e '' B) '' P) ↔ G.IsIndepPartition P := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← image_symm_image_blocks e.toEquiv P]
    refine ⟨isPartition_image_equiv h.1, ?_⟩
    rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩ x hx y hy hne hadj
    rcases hx with ⟨_, ⟨x', hx', rfl⟩, rfl⟩
    rcases hy with ⟨_, ⟨y', hy', rfl⟩, rfl⟩
    change e.symm (e x') ≠ e.symm (e y') at hne
    change G.Adj (e.symm (e x')) (e.symm (e y')) at hadj
    rw [e.symm_apply_apply, e.symm_apply_apply] at hne hadj
    exact h.2 (e '' B) ⟨B, hB, rfl⟩ ⟨x', hx', rfl⟩ ⟨y', hy', rfl⟩ (e.injective.ne hne)
      (e.map_rel_iff.mpr hadj)
  · refine ⟨isPartition_image_equiv h.1, ?_⟩
    rintro _ ⟨B, hB, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
    exact h.2 B hB hx hy (fun hxy ↦ hne (congrArg e hxy)) (e.map_rel_iff.mp hadj)

/-- The number of partitions of the vertex set of `G` into `k` nonempty independent sets. -/
@[expose] noncomputable def indepPartitionCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card {P : Set (Set V) // G.IsIndepPartition P ∧ P.ncard = k}

/-- Definitional expansion of `SimpleGraph.indepPartitionCount`. -/
lemma indepPartitionCount_def (G : SimpleGraph V) (k : ℕ) :
    G.indepPartitionCount k =
      Nat.card {P : Set (Set V) // G.IsIndepPartition P ∧ P.ncard = k} := rfl

private lemma ncard_le_natCard_of_isPartition [Finite V] {P : Set (Set V)}
    (hP : Setoid.IsPartition P) : P.ncard ≤ Nat.card V := by
  let f : P → V := fun B ↦ (Setoid.nonempty_of_mem_partition hP B.property).some
  have hf : Function.Injective f := by
    intro B₁ B₂ hEq
    have h₁ : f B₁ ∈ B₁.val := (Setoid.nonempty_of_mem_partition hP B₁.property).some_mem
    have h₂ : f B₁ ∈ B₂.val := hEq ▸ (Setoid.nonempty_of_mem_partition hP B₂.property).some_mem
    exact Subtype.ext (Setoid.eq_of_mem_eqv_class hP.2 B₁.property h₁ B₂.property h₂)
  rw [← Nat.card_coe_set_eq P]
  exact Nat.card_le_card_of_injective f hf

/-- A finite graph on `Nat.card V` vertices has no partition into more than `Nat.card V` nonempty
independent sets. -/
theorem indepPartitionCount_eq_zero_of_natCard_lt [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : Nat.card V < k) : G.indepPartitionCount k = 0 := by
  rw [indepPartitionCount_def, Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨P, hP, hcard⟩ ↦
    (not_le_of_gt hk) (hcard ▸ ncard_le_natCard_of_isPartition hP.1)⟩

/-- `Fintype.card` form of `SimpleGraph.indepPartitionCount_eq_zero_of_natCard_lt`. -/
theorem indepPartitionCount_eq_zero_of_card_lt [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : Fintype.card V < k) : G.indepPartitionCount k = 0 :=
  G.indepPartitionCount_eq_zero_of_natCard_lt (by rwa [Nat.card_eq_fintype_card])

/-- Isomorphic graphs have the same number of independent-set partitions into `k` blocks. -/
theorem Iso.indepPartitionCount_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.indepPartitionCount k = H.indepPartitionCount k := by
  rw [indepPartitionCount_def, indepPartitionCount_def]
  have hinj : Function.Injective (fun B : Set V ↦ e '' B) := Set.image_injective.mpr e.injective
  have hinjSymm : Function.Injective (fun B : Set W ↦ e.symm '' B) :=
    Set.image_injective.mpr e.symm.injective
  refine Nat.card_congr
    { toFun := fun ⟨P, hP, hcard⟩ ↦
        ⟨(fun B ↦ e '' B) '' P, e.isIndepPartition_image_iff.mpr hP,
          by rw [Set.ncard_image_of_injective P hinj, hcard]⟩
      invFun := fun ⟨Q, hQ, hcard⟩ ↦
        ⟨(fun B ↦ e.symm '' B) '' Q, e.symm.isIndepPartition_image_iff.mpr hQ,
          by rw [Set.ncard_image_of_injective Q hinjSymm, hcard]⟩
      left_inv := fun ⟨P, _, _⟩ ↦ Subtype.ext (image_symm_image_blocks e.toEquiv P)
      right_inv := fun ⟨Q, _, _⟩ ↦ Subtype.ext (image_symm_image_blocks e.symm.toEquiv Q) }

end IndepPartitions

section ColoringCount

variable {V W : Type*}

/-- The number of proper `k`-colorings `G.Coloring (Fin k)` of a simple graph `G`. -/
@[expose] noncomputable def coloringCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card (G.Coloring (Fin k))

/-- Definitional expansion of `SimpleGraph.coloringCount`. -/
lemma coloringCount_def (G : SimpleGraph V) (k : ℕ) :
    G.coloringCount k = Nat.card (G.Coloring (Fin k)) := rfl

/-- Isomorphic graphs have the same number of proper `k`-colorings. -/
theorem Iso.coloringCount_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.coloringCount k = H.coloringCount k := by
  rw [coloringCount_def, coloringCount_def]
  exact Nat.card_congr
    { toFun := fun C ↦ C.comap e.symm.toHom
      invFun := fun D ↦ D.comap e.toHom
      left_inv := fun C ↦ by ext v; simp
      right_inv := fun D ↦ by ext w; simp }

private lemma isIndepPartition_colorClasses {G : SimpleGraph V} {lam : ℕ}
    (C : G.Coloring (Fin lam)) : G.IsIndepPartition C.colorClasses := by
  refine ⟨C.colorClasses_isPartition, ?_⟩
  rintro B ⟨v, rfl⟩
  exact C.isIndepSet_colorClass (C v)

private noncomputable def blockOfPartition {P : Set (Set V)}
    (hP : Setoid.IsPartition P) (v : V) : P :=
  ⟨(hP.2 v).choose, (hP.2 v).choose_spec.1.1⟩

private lemma mem_blockOfPartition {P : Set (Set V)}
    (hP : Setoid.IsPartition P) (v : V) : v ∈ (blockOfPartition hP v).val :=
  (hP.2 v).choose_spec.1.2

private lemma eq_blockOfPartition_of_mem {P : Set (Set V)}
    (hP : Setoid.IsPartition P) {v : V} {B : P} (hv : v ∈ B.val) :
    B = blockOfPartition hP v :=
  Subtype.ext ((hP.2 v).choose_spec.2 B.val ⟨B.property, hv⟩)

private noncomputable def colorClassesFiberEquiv (G : SimpleGraph V) (lam : ℕ)
    (P : {P : Set (Set V) // G.IsIndepPartition P}) :
    {C : G.Coloring (Fin lam) // C.colorClasses = P.val} ≃ (P.val ↪ Fin lam) where
  toFun C :=
    { toFun := fun B ↦ C.val (Setoid.nonempty_of_mem_partition P.property.1 B.property).some
      inj' := fun B₁ B₂ hEq ↦ by
        have h₁ : (Setoid.nonempty_of_mem_partition P.property.1 B₁.property).some ∈ B₁.val :=
          (Setoid.nonempty_of_mem_partition P.property.1 B₁.property).some_mem
        have h₂ : (Setoid.nonempty_of_mem_partition P.property.1 B₂.property).some ∈ B₂.val :=
          (Setoid.nonempty_of_mem_partition P.property.1 B₂.property).some_mem
        have hB₁ : B₁.val ∈ C.val.colorClasses := C.property.symm ▸ B₁.property
        rcases hB₁ with ⟨y, hy⟩
        have hcy : C.val (Setoid.nonempty_of_mem_partition P.property.1 B₁.property).some =
            C.val y := by
          simpa [hy] using h₁
        have h₂_in_B₁ :
            (Setoid.nonempty_of_mem_partition P.property.1 B₂.property).some ∈ B₁.val := by
          rw [hy]
          exact hEq.symm.trans hcy
        exact Subtype.ext (Setoid.eq_of_mem_eqv_class P.property.1.2 B₁.property h₂_in_B₁
            B₂.property h₂) }
  invFun f :=
    ⟨Coloring.mk (fun v ↦ f (blockOfPartition P.property.1 v)) fun {u v} hadj hEq ↦ by
        have hblk : blockOfPartition P.property.1 u = blockOfPartition P.property.1 v :=
            f.injective hEq
        have hu : u ∈ (blockOfPartition P.property.1 u).val := mem_blockOfPartition P.property.1 u
        have hv : v ∈ (blockOfPartition P.property.1 u).val :=
            hblk ▸ mem_blockOfPartition P.property.1 v
        exact P.property.2 _ (blockOfPartition P.property.1 u).property hu hv hadj.ne hadj,
      by
        ext B
        constructor
        · rintro ⟨y, rfl⟩
          have heq : {x : V | f (blockOfPartition P.property.1 x) =
              f (blockOfPartition P.property.1 y)} =
              (blockOfPartition P.property.1 y).val := by
            ext x
            simp only [Set.mem_ofPred_eq, f.injective.eq_iff]
            exact ⟨fun h ↦ h ▸ mem_blockOfPartition P.property.1 x,
              fun hx ↦ (eq_blockOfPartition_of_mem P.property.1 hx).symm⟩
          change {x : V | f (blockOfPartition P.property.1 x) =
              f (blockOfPartition P.property.1 y)} ∈ P.val
          rw [heq]
          exact (blockOfPartition P.property.1 y).property
        · intro hB
          obtain ⟨y, hy⟩ := Setoid.nonempty_of_mem_partition P.property.1 hB
          have hby : blockOfPartition P.property.1 y = ⟨B, hB⟩ :=
            (eq_blockOfPartition_of_mem P.property.1 (B := ⟨B, hB⟩) hy).symm
          refine ⟨y, ?_⟩
          change B = {x : V | f (blockOfPartition P.property.1 x) =
              f (blockOfPartition P.property.1 y)}
          ext x
          simp only [Set.mem_ofPred_eq, f.injective.eq_iff, hby]
          exact ⟨fun hx ↦ (eq_blockOfPartition_of_mem P.property.1 (B := ⟨B, hB⟩) hx).symm,
            fun hx ↦ by
              have hmem : x ∈ (blockOfPartition P.property.1 x).val :=
                  mem_blockOfPartition P.property.1 x
              rwa [hx] at hmem⟩⟩
  left_inv := fun ⟨C, hC⟩ ↦ by
    apply Subtype.ext
    ext v
    apply congrArg Fin.val
    change C (Setoid.nonempty_of_mem_partition P.property.1
        (blockOfPartition P.property.1 v).property).some = C v
    have hB : (blockOfPartition P.property.1 v).val ∈ C.colorClasses :=
      hC.symm ▸ (blockOfPartition P.property.1 v).property
    rcases hB with ⟨y, hy⟩
    have hv : v ∈ (blockOfPartition P.property.1 v).val := mem_blockOfPartition P.property.1 v
    have hs : (Setoid.nonempty_of_mem_partition P.property.1
        (blockOfPartition P.property.1 v).property).some ∈
        (blockOfPartition P.property.1 v).val :=
      (Setoid.nonempty_of_mem_partition P.property.1
          (blockOfPartition P.property.1 v).property).some_mem
    have hcv : C v = C y := by simpa [hy] using hv
    have hcs : C (Setoid.nonempty_of_mem_partition P.property.1
        (blockOfPartition P.property.1 v).property).some =
        C y := by simpa [hy] using hs
    exact hcs.trans hcv.symm
  right_inv f := by
    ext B
    apply congrArg Fin.val
    change f (blockOfPartition P.property.1
        (Setoid.nonempty_of_mem_partition P.property.1 B.property).some) = f B
    rw [← eq_blockOfPartition_of_mem P.property.1
      (Setoid.nonempty_of_mem_partition P.property.1 B.property).some_mem]

/-- Falling-factorial expansion of the proper coloring count: grouping proper `lam`-colorings of a
finite graph `G` by their partition into color classes expresses `G.coloringCount lam` as a sum of
`G.indepPartitionCount k * lam.descFactorial k` over `k ≤ Nat.card V`. -/
theorem coloringCount_eq_sum_indepPartitionCount [Finite V] (G : SimpleGraph V) (lam : ℕ) :
    G.coloringCount lam =
      ∑ k ∈ Finset.range (Nat.card V + 1), G.indepPartitionCount k * lam.descFactorial k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let IP := {P : Set (Set V) // G.IsIndepPartition P}
  let φ : G.Coloring (Fin lam) → IP := fun C ↦ ⟨C.colorClasses, isIndepPartition_colorClasses C⟩
  have hcard : G.coloringCount lam = ∑ P : IP, lam.descFactorial P.val.ncard := by
    rw [coloringCount_def, Nat.card_eq_fintype_card,
      Fintype.card_congr (Equiv.sigmaFiberEquiv φ).symm, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hfib : {C : G.Coloring (Fin lam) // φ C = P} ≃
        {C : G.Coloring (Fin lam) // C.colorClasses = P.val} :=
      Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff
    rw [Fintype.card_congr (hfib.trans (colorClassesFiberEquiv G lam P)),
      Fintype.card_embedding_eq, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  rw [hcard]
  have hmaps : ∀ P ∈ (Finset.univ : Finset IP), P.val.ncard ∈ Finset.range (Nat.card V + 1) :=
    fun P _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        (ncard_le_natCard_of_isPartition P.property.1))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    ∑ P ∈ Finset.univ.filter (fun P : IP ↦ P.val.ncard = k), lam.descFactorial P.val.ncard
      = ∑ _P ∈ Finset.univ.filter (fun P : IP ↦ P.val.ncard = k), lam.descFactorial k :=
        Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
    _ = (Finset.univ.filter (fun P : IP ↦ P.val.ncard = k)).card * lam.descFactorial k := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = G.indepPartitionCount k * lam.descFactorial k := by
        congr 1
        rw [indepPartitionCount_def, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
        refine Fintype.card_congr
          { toFun := fun ⟨⟨P, hP⟩, hcard⟩ ↦ ⟨P, hP, hcard⟩
            invFun := fun ⟨P, hP, hcard⟩ ↦ ⟨⟨P, hP⟩, hcard⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }

/-- Every injective coloring `V ↪ Fin lam` is proper, so `lam.descFactorial (Nat.card V)` is a
lower bound on `G.coloringCount lam`. -/
theorem descFactorial_le_coloringCount [Finite V] (G : SimpleGraph V) (lam : ℕ) :
    lam.descFactorial (Nat.card V) ≤ G.coloringCount lam := by
  have : Fintype V := Fintype.ofFinite V
  let emb : (V ↪ Fin lam) → G.Coloring (Fin lam) :=
    fun f ↦ Coloring.mk f fun hadj ↦ f.injective.ne hadj.ne
  have hemb : Function.Injective emb := fun f g h ↦ by
    ext v
    exact congrArg Fin.val (DFunLike.congr_fun h v)
  calc
    lam.descFactorial (Nat.card V)
      = Fintype.card (V ↪ Fin lam) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin]
    _ = Nat.card (V ↪ Fin lam) := Nat.card_eq_fintype_card.symm
    _ ≤ Nat.card (G.Coloring (Fin lam)) := Nat.card_le_card_of_injective emb hemb
    _ = G.coloringCount lam := rfl

/-- Any finite graph `G` admits at least one proper `lam`-coloring whenever
`Nat.card V ≤ lam`. -/
theorem coloringCount_pos_of_natCard_le [Finite V] (G : SimpleGraph V) {lam : ℕ}
    (h : Nat.card V ≤ lam) : 0 < G.coloringCount lam :=
  lt_of_lt_of_le (Nat.descFactorial_pos.mpr h) (G.descFactorial_le_coloringCount lam)

/-- `Fintype.card` form of `SimpleGraph.coloringCount_pos_of_natCard_le`. -/
theorem coloringCount_pos_of_card_le [Fintype V] (G : SimpleGraph V) {lam : ℕ}
    (h : Fintype.card V ≤ lam) : 0 < G.coloringCount lam :=
  G.coloringCount_pos_of_natCard_le (by rwa [Nat.card_eq_fintype_card])

/-- The edgeless graph on `V` has `lam ^ Nat.card V` proper `lam`-colorings. -/
@[simp]
theorem coloringCount_bot [Finite V] (lam : ℕ) :
    (⊥ : SimpleGraph V).coloringCount lam = lam ^ Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [coloringCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have e : (⊥ : SimpleGraph V).Coloring (Fin lam) ≃ (V → Fin lam) :=
    { toFun := fun C ↦ C
      invFun := fun f ↦ Coloring.mk f fun hadj ↦ False.elim hadj
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

/-- The complete graph on `V` has `lam.descFactorial (Nat.card V)` proper `lam`-colorings. -/
@[simp]
theorem coloringCount_top [Finite V] (lam : ℕ) :
    (⊤ : SimpleGraph V).coloringCount lam = lam.descFactorial (Nat.card V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [coloringCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have e : (⊤ : SimpleGraph V).Coloring (Fin lam) ≃ (V ↪ Fin lam) :=
    { toFun := fun C ↦ ⟨C, fun u v h ↦ by by_contra hne; exact C.valid hne h⟩
      invFun := fun f ↦ Coloring.mk f fun hadj ↦ f.injective.ne hadj
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin]

/-- The number of proper `lam`-colorings of a disjoint graph sum `G ⊕g H` is the product of the
coloring counts of `G` and `H`. -/
@[simp]
theorem coloringCount_sum (G : SimpleGraph V) (H : SimpleGraph W) (lam : ℕ) :
    (G ⊕g H).coloringCount lam = G.coloringCount lam * H.coloringCount lam := by
  rw [coloringCount_def, coloringCount_def, coloringCount_def, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun C ↦ (C.comap Embedding.sumInl.toHom, C.comap Embedding.sumInr.toHom)
      invFun := fun p ↦ Coloring.mk (Sum.elim p.1 p.2) fun {u v} hadj ↦ by
        cases u with
        | inl u =>
          cases v with
          | inl v => exact p.1.valid hadj
          | inr v => exact False.elim (not_adj_sum_inl_inr u v hadj)
        | inr u =>
          cases v with
          | inl v => exact False.elim (not_adj_sum_inl_inr v u hadj.symm)
          | inr v => exact p.2.valid hadj
      left_inv := fun C ↦ by ext x; cases x <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ by ext x <;> rfl }

end ColoringCount

section ChromaticPoly

variable {V W : Type*}

/-- The chromatic polynomial $\chi_G(X) \in \mathbb{Z}[X]$ of a finite simple graph `G`, defined in
the descending Pochhammer basis by
`∑ k ∈ Finset.range (Nat.card V + 1), G.indepPartitionCount k * descPochhammer ℤ k`. -/
noncomputable def chromaticPoly [Finite V] (G : SimpleGraph V) : Polynomial ℤ :=
  let _ : Fintype V := Fintype.ofFinite V
  ∑ k ∈ Finset.range (Fintype.card V + 1),
    (G.indepPartitionCount k : Polynomial ℤ) * descPochhammer ℤ k

/-- Definitional expansion of `SimpleGraph.chromaticPoly`. -/
lemma chromaticPoly_def [Finite V] (G : SimpleGraph V) :
    G.chromaticPoly =
      ∑ k ∈ Finset.range (Nat.card V + 1),
        (G.indepPartitionCount k : Polynomial ℤ) * descPochhammer ℤ k := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [chromaticPoly, Nat.card_eq_fintype_card]

/-- Evaluating the chromatic polynomial `G.chromaticPoly` at a natural number `lam` recovers the
number `G.coloringCount lam` of proper `lam`-colorings of `G`. -/
theorem chromaticPoly_eval_natCast [Finite V] (G : SimpleGraph V) (lam : ℕ) :
    G.chromaticPoly.eval (lam : ℤ) = (G.coloringCount lam : ℤ) := by
  rw [chromaticPoly_def, ← Polynomial.coe_evalRingHom, map_sum,
    G.coloringCount_eq_sum_indepPartitionCount lam, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_natCast,
    descPochhammer_eval_eq_descFactorial, Nat.cast_mul]

private lemma poly_eq_of_forall_ge_eval_natCast_eq {p q : Polynomial ℤ} {N : ℕ}
    (h : ∀ n ≥ N, p.eval (n : ℤ) = q.eval (n : ℤ)) : p = q := by
  refine Polynomial.eq_of_infinite_eval_eq p q ?_
  have hinj : Function.Injective (fun m : ℕ ↦ ((N + m : ℕ) : ℤ)) := fun a b hab ↦
    Nat.add_left_cancel (Int.ofNat.inj hab)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  exact h (N + m) (Nat.le_add_right N m)

/-- A polynomial `p : Polynomial ℤ` that agrees with `(G.coloringCount lam : ℤ)` at all sufficiently
large natural numbers `lam ≥ N` equals `G.chromaticPoly`. -/
theorem chromaticPoly_eq_of_forall_ge_eval_natCast_eq [Finite V] {G : SimpleGraph V}
    {p : Polynomial ℤ} {N : ℕ}
    (h : ∀ lam ≥ N, (G.coloringCount lam : ℤ) = p.eval (lam : ℤ)) :
    G.chromaticPoly = p :=
  poly_eq_of_forall_ge_eval_natCast_eq (N := N) fun lam hlam ↦ by
    rw [chromaticPoly_eval_natCast, h lam hlam]

/-- Two finite simple graphs with the same proper coloring counts for all `lam : ℕ` have equal
chromatic polynomials. -/
theorem chromaticPoly_eq_of_coloringCount_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (h : ∀ lam : ℕ, G.coloringCount lam = H.coloringCount lam) :
    G.chromaticPoly = H.chromaticPoly :=
  poly_eq_of_forall_ge_eval_natCast_eq (N := 0) fun lam _ ↦ by
    rw [chromaticPoly_eval_natCast, chromaticPoly_eval_natCast, h lam]

/-- Isomorphic finite simple graphs have equal chromatic polynomials. -/
theorem Iso.chromaticPoly_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.chromaticPoly = H.chromaticPoly :=
  chromaticPoly_eq_of_coloringCount_eq e.coloringCount_eq

/-- The chromatic polynomial of the edgeless graph on `V` is `X ^ Nat.card V`. -/
@[simp]
theorem chromaticPoly_bot [Finite V] :
    (⊥ : SimpleGraph V).chromaticPoly = Polynomial.X ^ Nat.card V :=
  chromaticPoly_eq_of_forall_ge_eval_natCast_eq (N := 0) fun lam _ ↦ by
    rw [coloringCount_bot, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_pow]

/-- The chromatic polynomial of the complete graph on `V` is
`descPochhammer ℤ (Nat.card V)`. -/
@[simp]
theorem chromaticPoly_top [Finite V] :
    (⊤ : SimpleGraph V).chromaticPoly = descPochhammer ℤ (Nat.card V) :=
  chromaticPoly_eq_of_forall_ge_eval_natCast_eq (N := 0) fun lam _ ↦ by
    rw [coloringCount_top, descPochhammer_eval_eq_descFactorial]

/-- The chromatic polynomial is multiplicative on disjoint graph sums `G ⊕g H`. -/
@[simp]
theorem chromaticPoly_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).chromaticPoly = G.chromaticPoly * H.chromaticPoly :=
  chromaticPoly_eq_of_forall_ge_eval_natCast_eq (N := 0) fun lam _ ↦ by
    rw [coloringCount_sum, Nat.cast_mul, Polynomial.eval_mul, chromaticPoly_eval_natCast,
      chromaticPoly_eval_natCast]

/-- Every simple graph on a one-element vertex type has chromatic polynomial `X`. -/
theorem chromaticPoly_of_unique [Unique W] (H : SimpleGraph W) :
    H.chromaticPoly = Polynomial.X := by
  have : Finite W := Finite.of_subsingleton
  have hbot : H = ⊥ :=
    eq_bot_iff_forall_not_adj.mpr fun a b hadj ↦ hadj.ne (Subsingleton.elim a b)
  rw [hbot, chromaticPoly_bot, Nat.card_unique, pow_one]

/-- Adding a disjoint one-vertex graph multiplies the chromatic polynomial by `X`. -/
theorem chromaticPoly_sum_of_unique [Finite V] [Unique W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).chromaticPoly = Polynomial.X * G.chromaticPoly := by
  have : Finite W := Finite.of_subsingleton
  rw [chromaticPoly_sum, H.chromaticPoly_of_unique, mul_comm]

/-- Adding a disjoint isolated vertex `⊥ : SimpleGraph W` with `[Unique W]` multiplies the
chromatic polynomial by `X`. -/
theorem chromaticPoly_sum_bot_of_unique [Finite V] [Unique W] (G : SimpleGraph V) :
    (G ⊕g (⊥ : SimpleGraph W)).chromaticPoly = Polynomial.X * G.chromaticPoly :=
  chromaticPoly_sum_of_unique G ⊥

/-- The chromatic polynomial `G.chromaticPoly` is strictly positive at every natural number
`lam ≥ Nat.card V`. -/
theorem chromaticPoly_eval_pos_of_natCard_le [Finite V] (G : SimpleGraph V) {lam : ℕ}
    (h : Nat.card V ≤ lam) : 0 < G.chromaticPoly.eval (lam : ℤ) := by
  rw [chromaticPoly_eval_natCast]
  exact_mod_cast G.coloringCount_pos_of_natCard_le h

/-- `Fintype.card` form of `SimpleGraph.chromaticPoly_eval_pos_of_natCard_le`. -/
theorem chromaticPoly_eval_pos_of_card_le [Fintype V] (G : SimpleGraph V) {lam : ℕ}
    (h : Fintype.card V ≤ lam) : 0 < G.chromaticPoly.eval (lam : ℤ) :=
  G.chromaticPoly_eval_pos_of_natCard_le (by rwa [Nat.card_eq_fintype_card])

end ChromaticPoly

section DeletionContractionAndCliqueAttachment

variable {V : Type*}

private def deleteEdgesColoringEquiv {G : SimpleGraph V} {u v : V} (h : G.Adj u v) (lam : ℕ) :
    G.Coloring (Fin lam) ⊕ (G.contractEdge s(u, v)).Coloring (Fin lam) ≃
      (G.deleteEdges {s(u, v)}).Coloring (Fin lam) where
  toFun
    | Sum.inl C => C.comap (Hom.ofLE (G.deleteEdges_le {s(u, v)}))
    | Sum.inr D => Coloring.mk (fun x ↦ D (contractProj s(u, v) x)) fun {x y} hadj ↦ by
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
        refine D.valid ((contractEdge_adj_iff).mpr ⟨?_, x, y, hadj.1, rfl, rfl⟩)
        intro hproj
        rcases contractProj_eq_iff.mp hproj with rfl | hpair
        · exact hadj.1.ne rfl
        · exact hadj.2 hpair
  invFun C :=
    if huv : C u = C v then
      Sum.inr <| Coloring.mk
        (Quotient.lift C fun x y hrel ↦ by
          rcases edgeSetoid_rel_iff.mp hrel with rfl | hpair
          · rfl
          · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact huv
            · exact huv.symm)
        fun {c₁ c₂} hadj ↦ by
          rcases contractEdge_adj_iff.mp hadj with ⟨hne, x, y, hxy, rfl, rfl⟩
          change C x ≠ C y
          refine C.valid (deleteEdges_adj.mpr ⟨hxy, ?_⟩)
          intro hmem
          exact hne (contractProj_eq_iff.mpr (Or.inr hmem))
    else
      Sum.inl <| Coloring.mk C fun {x y} hxy ↦ by
        by_cases hpair : s(x, y) = s(u, v)
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact Ne.symm huv
        · exact C.valid (deleteEdges_adj.mpr ⟨hxy, hpair⟩)
  left_inv
    | Sum.inl C => by
        have hne : C u ≠ C v := C.valid h
        change (if huv : C u = C v then _ else _) = Sum.inl C
        simp only [hne, ↓reduceDIte]
        rfl
    | Sum.inr D => by
        have huv : D (contractProj s(u, v) u) = D (contractProj s(u, v) v) :=
          congrArg D (contractProj_eq_iff.mpr (Or.inr rfl))
        change (if huv' : D (contractProj s(u, v) u) = D (contractProj s(u, v) v) then _ else _) =
          Sum.inr D
        simp only [huv, ↓reduceDIte]
        congr 1
        ext c
        induction c using Quotient.ind with
        | _ x => rfl
  right_inv C := by
    by_cases huv : C u = C v <;> simp only [huv, ↓reduceDIte] <;> ext x <;> rfl

/-- Deletion-contraction identity for proper coloring counts: for any edge `G.Adj u v`,
`G.coloringCount lam + (G.contractEdge s(u, v)).coloringCount lam` equals
`(G.deleteEdges {s(u, v)}).coloringCount lam`. -/
theorem coloringCount_add_contractEdge_eq_deleteEdges [Finite V] {G : SimpleGraph V}
    {u v : V} (h : G.Adj u v) (lam : ℕ) :
    G.coloringCount lam + (G.contractEdge s(u, v)).coloringCount lam =
      (G.deleteEdges {s(u, v)}).coloringCount lam := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (Quotient (edgeSetoid s(u, v))) := Fintype.ofFinite _
  rw [coloringCount_def, coloringCount_def, coloringCount_def, ← Nat.card_sum]
  exact Nat.card_congr (deleteEdgesColoringEquiv h lam)

/-- Deletion-contraction recurrence for the chromatic polynomial: for any edge `G.Adj u v`,
`G.chromaticPoly` equals `(G.deleteEdges {s(u, v)}).chromaticPoly` minus
`(G.contractEdge s(u, v)).chromaticPoly`. -/
theorem chromaticPoly_eq_deleteEdges_sub_contractEdge [Finite V] {G : SimpleGraph V}
    {u v : V} (h : G.Adj u v) :
    G.chromaticPoly =
      (G.deleteEdges {s(u, v)}).chromaticPoly - (G.contractEdge s(u, v)).chromaticPoly :=
  poly_eq_of_forall_ge_eval_natCast_eq (N := 0) fun lam _ ↦ by
    rw [Polynomial.eval_sub, chromaticPoly_eval_natCast, chromaticPoly_eval_natCast,
      chromaticPoly_eval_natCast]
    have hcnt := coloringCount_add_contractEdge_eq_deleteEdges h lam
    omega

private noncomputable def restrictColoringFiberEquiv (G : SimpleGraph V) (v : V) (lam : ℕ)
    (D : (G.induce ({v}ᶜ : Set V)).Coloring (Fin lam)) :
    {C : G.Coloring (Fin lam) // C.comap (Embedding.induce ({v}ᶜ : Set V)).toHom = D} ≃
      {c : Fin lam // ∀ w (hw : w ∈ G.neighborSet v), c ≠ D ⟨w, (G.ne_of_adj hw).symm⟩} := by
  classical
  exact
    { toFun := fun ⟨C, hC⟩ ↦
        ⟨C v, fun w hw ↦ by
          have hvw : C v ≠ C w := C.valid hw
          have hCw : D ⟨w, (G.ne_of_adj hw).symm⟩ = C w := by rw [← hC]; rfl
          simpa [hCw] using hvw⟩
      invFun := fun ⟨c, hc⟩ ↦
        ⟨Coloring.mk (fun x ↦ if hx : x = v then c else D ⟨x, hx⟩) fun {x y} hadj ↦ by
            by_cases hx : x = v
            · subst hx
              have hy : y ≠ x := (G.ne_of_adj hadj).symm
              simpa [hy] using hc y hadj
            · by_cases hy : y = v
              · subst hy
                simpa [hx] using (hc x hadj.symm).symm
              · have hadj' : (G.induce ({v}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
                simpa [hx, hy] using D.valid hadj',
          by
            ext ⟨x, hx⟩
            have hne : x ≠ v := hx
            change ((if hx' : x = v then c else D ⟨x, hx'⟩) : Fin lam).val = (D ⟨x, hx⟩).val
            simp [hne]⟩
      left_inv := fun ⟨C, hC⟩ ↦ by
        apply Subtype.ext
        ext x
        change ((if hx' : x = v then C v else D ⟨x, hx'⟩) : Fin lam).val = (C x).val
        by_cases hx : x = v
        · subst hx; simp
        · have hCx : D ⟨x, hx⟩ = C x := by rw [← hC]; rfl
          simp [hx, hCx]
      right_inv := fun ⟨c, _⟩ ↦ by
        apply Subtype.ext
        change (if hx' : v = v then c else D ⟨v, hx'⟩) = c
        simp }

/-- Clique-attachment (simplicial vertex) formula for proper coloring counts: if the neighborhood
`G.neighborSet v` is a clique in `G`, then `G.coloringCount lam` equals
`(lam - (G.neighborSet v).ncard) * (G.induce ({v}ᶜ : Set V)).coloringCount lam`. -/
theorem coloringCount_eq_mul_of_isClique_neighborSet [Finite V] (G : SimpleGraph V) (v : V)
    (hclique : G.IsClique (G.neighborSet v)) (lam : ℕ) :
    G.coloringCount lam =
      (lam - (G.neighborSet v).ncard) * (G.induce ({v}ᶜ : Set V)).coloringCount lam := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let res : G.Coloring (Fin lam) → (G.induce ({v}ᶜ : Set V)).Coloring (Fin lam) :=
    fun C ↦ C.comap (Embedding.induce ({v}ᶜ : Set V)).toHom
  rw [coloringCount_def, coloringCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.sigmaFiberEquiv res).symm, Fintype.card_sigma]
  have hfib : ∀ D : (G.induce ({v}ᶜ : Set V)).Coloring (Fin lam),
      Fintype.card {C : G.Coloring (Fin lam) // res C = D} = lam - (G.neighborSet v).ncard := by
    intro D
    rw [Fintype.card_congr (restrictColoringFiberEquiv G v lam D)]
    let g : G.neighborSet v → Fin lam := fun w ↦ D ⟨w.val, (G.ne_of_adj w.property).symm⟩
    have hg : Function.Injective g := by
      intro w₁ w₂ hEq
      by_contra hne
      have hne' : w₁.val ≠ w₂.val := fun h ↦ hne (Subtype.ext h)
      have hadj : (G.induce ({v}ᶜ : Set V)).Adj
          ⟨w₁.val, (G.ne_of_adj w₁.property).symm⟩ ⟨w₂.val, (G.ne_of_adj w₂.property).symm⟩ :=
        hclique w₁.property w₂.property hne'
      exact D.valid hadj hEq
    let img : Finset (Fin lam) := Finset.univ.image g
    have himg : img.card = (G.neighborSet v).ncard := by
      rw [Finset.card_image_of_injective _ hg, Finset.card_univ, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq]
    have heq :
        {c : Fin lam // ∀ w (hw : w ∈ G.neighborSet v), c ≠ D ⟨w, (G.ne_of_adj hw).symm⟩} ≃
          {c : Fin lam // c ∈ (Finset.univ \ img)} :=
      Equiv.subtypeEquivRight fun c ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, img, Finset.mem_image,
          not_exists, Subtype.forall, g]
        exact ⟨fun h w hw hEq ↦ h w hw hEq.symm, fun h w hw hEq ↦ h w hw hEq.symm⟩
    rw [Fintype.card_congr heq, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, himg]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Clique-attachment (simplicial vertex) formula for the chromatic polynomial: if `G.neighborSet v`
is a clique in `G`, then
`G.chromaticPoly = (X - (G.neighborSet v).ncard) * (G.induce ({v}ᶜ : Set V)).chromaticPoly`. -/
theorem chromaticPoly_eq_X_sub_ncard_mul_induce [Finite V] (G : SimpleGraph V) (v : V)
    (hclique : G.IsClique (G.neighborSet v)) :
    G.chromaticPoly =
      (Polynomial.X - ((G.neighborSet v).ncard : Polynomial ℤ)) *
        (G.induce ({v}ᶜ : Set V)).chromaticPoly :=
  poly_eq_of_forall_ge_eval_natCast_eq (N := (G.neighborSet v).ncard) fun lam hlam ↦ by
    rw [chromaticPoly_eval_natCast, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, chromaticPoly_eval_natCast,
      G.coloringCount_eq_mul_of_isClique_neighborSet v hclique lam, Nat.cast_mul,
      Nat.cast_sub hlam]

/-- Isolated-vertex corollary of clique attachment: if `G.neighborSet v = ∅`, then
`G.chromaticPoly = X * (G.induce ({v}ᶜ : Set V)).chromaticPoly`. -/
theorem chromaticPoly_eq_X_mul_induce_of_neighborSet_empty [Finite V] (G : SimpleGraph V) (v : V)
    (h : G.neighborSet v = ∅) :
    G.chromaticPoly = Polynomial.X * (G.induce ({v}ᶜ : Set V)).chromaticPoly := by
  have hclique : G.IsClique (G.neighborSet v) := h ▸ isClique_empty
  have hcard : (G.neighborSet v).ncard = 0 := by rw [h, Set.ncard_empty]
  simpa [hcard] using G.chromaticPoly_eq_X_sub_ncard_mul_induce v hclique

/-- Leaf-vertex corollary of clique attachment: if `(G.neighborSet v).ncard = 1`, then
`G.chromaticPoly = (X - 1) * (G.induce ({v}ᶜ : Set V)).chromaticPoly`. -/
theorem chromaticPoly_eq_X_sub_one_mul_induce_of_ncard_eq_one [Finite V] (G : SimpleGraph V)
    (v : V) (h : (G.neighborSet v).ncard = 1) :
    G.chromaticPoly = (Polynomial.X - 1) * (G.induce ({v}ᶜ : Set V)).chromaticPoly := by
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp h
  have hclique : G.IsClique (G.neighborSet v) := hw ▸ isClique_singleton w
  simpa [h] using G.chromaticPoly_eq_X_sub_ncard_mul_induce v hclique

end DeletionContractionAndCliqueAttachment

section Witnesses

/-- Concrete witness for the triangle `K_3`: its chromatic polynomial is `X * (X - 1) * (X - 2)`,
with `6` proper `3`-colorings and `0` proper `2`-colorings. -/
theorem chromaticPoly_completeGraph_fin3 :
    (⊤ : SimpleGraph (Fin 3)).chromaticPoly =
        Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) ∧
      (⊤ : SimpleGraph (Fin 3)).coloringCount 3 = 6 ∧
      (⊤ : SimpleGraph (Fin 3)).coloringCount 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [chromaticPoly_top, Nat.card_fin, descPochhammer_succ_right, descPochhammer_succ_right,
      descPochhammer_one]
    simp
  · rw [coloringCount_top, Nat.card_fin]
    decide
  · rw [coloringCount_top, Nat.card_fin]
    decide

/-- Concrete witness for the three-vertex path `P_3`: its chromatic polynomial is
`X * (X - 1) ^ 2`, with `12` proper `3`-colorings. -/
theorem chromaticPoly_pathGraph_three :
    (pathGraph 3).chromaticPoly = Polynomial.X * (Polynomial.X - 1) ^ 2 ∧
      (pathGraph 3).coloringCount 3 = 12 := by
  have hpoly : (pathGraph 3).chromaticPoly = Polynomial.X * (Polynomial.X - 1) ^ 2 := by
    have hnb : (pathGraph 3).neighborSet (2 : Fin 3) = {(1 : Fin 3)} := by
      ext x
      fin_cases x <;> simp [mem_neighborSet, pathGraph_adj]
    have hcard : ((pathGraph 3).neighborSet (2 : Fin 3)).ncard = 1 := by
      rw [hnb, Set.ncard_singleton]
    have hiso : (pathGraph 3).induce ({(2 : Fin 3)}ᶜ : Set (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 2)) :=
      { toFun := fun x ↦ if x.val = 0 then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          fin_cases x
          · rfl
          · rfl
          · exact False.elim (hx rfl)
        right_inv := fun i ↦ by fin_cases i <;> rfl
        map_rel_iff' := fun {a b} ↦ by
          rcases a with ⟨a, ha⟩
          rcases b with ⟨b, hb⟩
          fin_cases a <;> fin_cases b <;>
            first
            | exact False.elim (ha rfl)
            | exact False.elim (hb rfl)
            | simp [pathGraph_adj] }
    rw [(pathGraph 3).chromaticPoly_eq_X_sub_one_mul_induce_of_ncard_eq_one 2 hcard,
      hiso.chromaticPoly_eq, chromaticPoly_top, Nat.card_fin, descPochhammer_succ_right,
      descPochhammer_one]
    simp only [Nat.cast_one]
    ring
  refine ⟨hpoly, ?_⟩
  have heval := (pathGraph 3).chromaticPoly_eval_natCast 3
  rw [hpoly] at heval
  have hval : (Polynomial.X * (Polynomial.X - 1) ^ 2 : Polynomial ℤ).eval ((3 : ℕ) : ℤ) = 12 := by
    simp
  rw [hval] at heval
  exact_mod_cast heval.symm

end Witnesses

end SimpleGraph
