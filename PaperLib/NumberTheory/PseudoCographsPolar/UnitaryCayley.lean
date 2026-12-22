module

public import PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph

import PaperLib.Data.ZMod.LocalStructure
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Tensor Products, Integral Circulant GCD-Graphs, and Unitary Cayley Classifications

This module completes the strict incomparability between pseudo-cographs and polar graphs, defines
the tensor (direct) product of simple graphs, unitary Cayley graphs `X_n` on `ZMod n` for all
`n : ℕ`, and integral circulant gcd-graphs `ICG_n(D)` on `ZMod n` for `n ≠ 0` and `D : Set ℕ`,
establishes tensor-product cograph and polarity obstructions together with Chinese Remainder
factorizations of unitary Cayley graphs, proves that every prime-power integral circulant gcd-graph
`ICG_{p^k}(D)` is a cograph via Euclidean-division modular substitution, and derives the complete
arithmetic classifications of cograph, pseudo-cograph, and polar unitary Cayley graphs.

## Main declarations

* `SimpleGraph.tensorProd`, `SimpleGraph.unitaryCayleyGraph`, `SimpleGraph.icgGraph`: tensor
  product of simple graphs, unitary Cayley graphs `X_n`, and integral circulant gcd-graphs
  `ICG_n(D)`.
* `SimpleGraph.not_tensorProd_isCograph_of_adj_of_triangle`,
  `SimpleGraph.not_top_tensorProd_fin_three_isPolar`,
  `SimpleGraph.not_tensorProd_isPolar_of_triangle_of_triangle`,
  `SimpleGraph.unitaryCayleyGraphMulIso`: tensor obstructions and Chinese Remainder factorization.
* `SimpleGraph.icgGraph_prime_pow_isCograph`, `SimpleGraph.icgGraph_isCograph_of_eq_prime_pow`,
  `SimpleGraph.unitaryCayleyGraph_prime_pow_isCompleteMultipartite`: prime-power integral circulant
  cograph theorem and complete-multipartite structure of `X_{p^k}`.
* `SimpleGraph.unitaryCayleyGraph_isCograph_iff`,
  `SimpleGraph.unitaryCayleyGraph_isPseudoCograph_iff`,
  `SimpleGraph.unitaryCayleyGraph_isBipartite_of_even`,
  `SimpleGraph.unitaryCayleyGraph_isPolar_iff`: complete arithmetic classifications.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 0. Strict Incomparability of Pseudo-Cographs and Polar Graphs -/

section PolarPseudoCographBridge

/-- The eight-vertex disjoint sum `wheelFour ⊕g pathGraph 3` is a pseudo-cograph. -/
theorem wheelFour_sum_pathGraph_three_isPseudoCograph :
    (wheelFour ⊕g pathGraph 3).IsPseudoCograph :=
  wheelFour_sum_pathGraph_three_isCograph.isPseudoCograph

/-- The five-cycle `cycleGraph 5` is polar but not a pseudo-cograph. -/
theorem cycleGraph_five_isPolar_and_not_isPseudoCograph :
    (cycleGraph 5).IsPolar ∧ ¬ (cycleGraph 5).IsPseudoCograph :=
  ⟨cycleGraph_five_isPolar, not_cycleGraph_five_isPseudoCograph⟩

/-- The eight-vertex disjoint sum `wheelFour ⊕g pathGraph 3` is a pseudo-cograph that is not
polar; together with `cycleGraph_five_isPolar_and_not_isPseudoCograph`, this witnesses strict
incomparability of pseudo-cographs and polar graphs. -/
theorem wheelFour_sum_pathGraph_three_isPseudoCograph_and_not_isPolar :
    (wheelFour ⊕g pathGraph 3).IsPseudoCograph ∧ ¬ (wheelFour ⊕g pathGraph 3).IsPolar :=
  ⟨wheelFour_sum_pathGraph_three_isPseudoCograph, not_wheelFour_sum_pathGraph_three_isPolar⟩

end PolarPseudoCographBridge

/-! ### 1. Tensor Products, Unitary Cayley Graphs, and Integral Circulant GCD-Graphs -/

section TensorProd

variable {U V V' V'' W W' W'' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
  {G'' : SimpleGraph V''} {H : SimpleGraph W} {H' : SimpleGraph W'} {H'' : SimpleGraph W''}
  {I : SimpleGraph U}

/-- Tensor (direct) product of simple graphs `G` on `V` and `H` on `W`: two pairs `(u₁, w₁)` and
`(u₂, w₂)` in `V × W` are adjacent if and only if `G.Adj u₁ u₂` and `H.Adj w₁ w₂`. -/
def tensorProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ ↦ G.loopless.irrefl _ h1⟩

/-- Definitional equality for adjacency in `SimpleGraph.tensorProd`. -/
theorem tensorProd_def (G : SimpleGraph V) (H : SimpleGraph W) (x y : V × W) :
    (G.tensorProd H).Adj x y = (G.Adj x.1 y.1 ∧ H.Adj x.2 y.2) := rfl

/-- Logical characterization of adjacency in `G.tensorProd H`. -/
@[simp, grind =] theorem tensorProd_adj {x y : V × W} :
    (G.tensorProd H).Adj x y ↔ G.Adj x.1 y.1 ∧ H.Adj x.2 y.2 := Iff.rfl

/-- Adjacency in `G.tensorProd H` is decidable whenever adjacency in `G` and `H` is decidable. -/
instance instDecidableRelTensorProdAdj (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G.tensorProd H).Adj :=
  fun x y ↦ inferInstanceAs <| Decidable (G.Adj x.1 y.1 ∧ H.Adj x.2 y.2)

/-- Tensoring on the left with the edgeless graph `⊥` yields `⊥`. -/
@[simp] theorem bot_tensorProd (H : SimpleGraph W) : (⊥ : SimpleGraph V).tensorProd H = ⊥ := by
  ext; simp

/-- Tensoring on the right with the edgeless graph `⊥` yields `⊥`. -/
@[simp] theorem tensorProd_bot (G : SimpleGraph V) : G.tensorProd (⊥ : SimpleGraph W) = ⊥ := by
  ext; simp

/-- Commutativity isomorphism for the tensor product of simple graphs. -/
@[simps!] def Iso.tensorProdComm : G.tensorProd H ≃g H.tensorProd G where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := and_comm

/-- Associativity isomorphism for the tensor product of simple graphs. -/
@[simps!]
def Iso.tensorProdAssoc : (G.tensorProd H).tensorProd I ≃g G.tensorProd (H.tensorProd I) where
  toEquiv := Equiv.prodAssoc V W U
  map_rel_iff' := and_assoc.symm

/-- Congruence isomorphism for the tensor product of simple graphs. -/
@[simps!, simps toEquiv]
def Iso.tensorProdCongr (f : G ≃g G') (g : H ≃g H') : G.tensorProd H ≃g G'.tensorProd H' where
  toEquiv := f.toEquiv.prodCongr g.toEquiv
  map_rel_iff' := by simp [f.map_rel_iff, g.map_rel_iff]

/-- Tensor product of identity graph isomorphisms is the identity isomorphism. -/
@[simp] theorem Iso.tensorProdCongr_refl :
    Iso.tensorProdCongr (Iso.refl : G ≃g G) (Iso.refl : H ≃g H) = Iso.refl := by ext <;> rfl

/-- Tensor product of graph isomorphisms respects composition. -/
theorem Iso.tensorProdCongr_trans (f₁ : G ≃g G') (f₂ : G' ≃g G'') (g₁ : H ≃g H') (g₂ : H' ≃g H'') :
    (Iso.tensorProdCongr f₁ g₁).trans (Iso.tensorProdCongr f₂ g₂) =
      Iso.tensorProdCongr (f₁.trans f₂) (g₁.trans g₂) := by ext <;> rfl

/-- Product of two induced graph embeddings as an induced embedding on tensor products. -/
@[simps!]
def Embedding.tensorProdMap (f : G ↪g G') (g : H ↪g H') : G.tensorProd H ↪g G'.tensorProd H' where
  toEmbedding := f.toEmbedding.prodMap g.toEmbedding
  map_rel_iff' := by simp [f.map_rel_iff, g.map_rel_iff]

/-- Tensor product of identity graph embeddings is the identity embedding. -/
@[simp] theorem Embedding.tensorProdMap_refl :
    Embedding.tensorProdMap (Embedding.refl : G ↪g G) (Embedding.refl : H ↪g H) =
      Embedding.refl := by ext <;> rfl

/-- Tensor product of graph embeddings respects composition. -/
theorem Embedding.tensorProdMap_trans (f₁ : G ↪g G') (f₂ : G' ↪g G'') (g₁ : H ↪g H')
    (g₂ : H' ↪g H'') :
    (Embedding.tensorProdMap f₁ g₁).trans (Embedding.tensorProdMap f₂ g₂) =
      Embedding.tensorProdMap (f₁.trans f₂) (g₁.trans g₂) := by ext <;> rfl

end TensorProd

section UnitaryAndIcgDefs

/-- Unitary Cayley graph `X_n` on `ZMod n` (`n : ℕ`): two residues `x` and `y` are adjacent iff
`x ≠ y` and `x - y` is a unit in `ZMod n`. -/
def unitaryCayleyGraph (n : ℕ) : SimpleGraph (ZMod n) where
  Adj x y := x ≠ y ∧ IsUnit (x - y)
  symm := ⟨fun x y ⟨hne, hu⟩ ↦ ⟨hne.symm, by simpa only [neg_sub] using hu.neg⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional equality for adjacency in `SimpleGraph.unitaryCayleyGraph`. -/
theorem unitaryCayleyGraph_def (n : ℕ) (x y : ZMod n) :
    (unitaryCayleyGraph n).Adj x y = (x ≠ y ∧ IsUnit (x - y)) := rfl

/-- Logical characterization of adjacency in `unitaryCayleyGraph n`. -/
@[simp, grind =] theorem unitaryCayleyGraph_adj {n : ℕ} {x y : ZMod n} :
    (unitaryCayleyGraph n).Adj x y ↔ x ≠ y ∧ IsUnit (x - y) := Iff.rfl

/-- Whenever `n ≠ 1` (including `n = 0` and all `n ≥ 2`), `0` is not a unit in `ZMod n`, so
`x ≠ y` is automatic from `IsUnit (x - y)`. -/
theorem unitaryCayleyGraph_adj_of_ne_one {n : ℕ} (hn : n ≠ 1) {x y : ZMod n} :
    (unitaryCayleyGraph n).Adj x y ↔ IsUnit (x - y) := by
  have : Nontrivial (ZMod n) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact inferInstanceAs (Nontrivial ℤ)
    · exact ZMod.nontrivial_of_two_le (by omega)
  exact ⟨fun h ↦ h.2, fun hu ↦ ⟨fun hxy ↦ not_isUnit_zero (sub_eq_zero.mpr hxy ▸ hu), hu⟩⟩

/-- Adjacency in `unitaryCayleyGraph n` is decidable for every `n : ℕ`. -/
instance instDecidableRelUnitaryCayleyGraphAdj :
    ∀ (n : ℕ), DecidableRel (unitaryCayleyGraph n).Adj
  | 0, x, y =>
    let _ : Decidable (IsUnit (x - y)) :=
      decidable_of_iff (x - y = 1 ∨ x - y = -1) Int.isUnit_iff.symm
    inferInstanceAs <| Decidable (x ≠ y ∧ IsUnit (x - y))
  | k + 1, x, y =>
    let _ : Decidable (IsUnit (x - y)) :=
      decidable_of_iff ((x - y).val.Coprime (k + 1))
        (by rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val])
    inferInstanceAs <| Decidable (x ≠ y ∧ IsUnit (x - y))

/-- At modulus `n = 1`, `unitaryCayleyGraph 1` on the singleton `ZMod 1` is edgeless (`⊥`). -/
@[simp] theorem unitaryCayleyGraph_one : unitaryCayleyGraph 1 = ⊥ := by
  ext x y; simp [Subsingleton.elim x y]

/-- `unitaryCayleyGraph n` is the circulant graph on `ZMod n` with connection set
`{u : ZMod n | IsUnit u}`. -/
theorem unitaryCayleyGraph_eq_circulantGraph (n : ℕ) :
    unitaryCayleyGraph n = circulantGraph {u : ZMod n | IsUnit u} := by
  ext x y
  simp only [unitaryCayleyGraph_adj, circulantGraph_adj, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨Or.inl, ?_⟩
  rintro (hu | hu)
  · exact hu
  · simpa only [neg_sub] using hu.neg

/-- For every `n : ℕ`, `unitaryCayleyGraph n` is vertex-transitive. -/
theorem unitaryCayleyGraph_isVertexTransitive (n : ℕ) :
    (unitaryCayleyGraph n).IsVertexTransitive := by
  rw [unitaryCayleyGraph_eq_circulantGraph]; exact circulantGraph_isVertexTransitive _

private lemma gcd_neg_val_eq {n : ℕ} [NeZero n] (z : ZMod n) :
    Nat.gcd (-z).val n = Nat.gcd z.val n := by
  rw [ZMod.neg_val]
  split_ifs with hz
  · subst hz; simp
  · have hle : z.val ≤ n := (ZMod.val_lt z).le
    have hsub := Nat.gcd_sub_self_right (m := n - z.val) (n := n) (Nat.sub_le n z.val)
    rw [Nat.sub_sub_self hle] at hsub
    rw [← hsub, Nat.gcd_sub_self_left hle, Nat.gcd_comm]

/-- Integral circulant gcd-graph `ICG_n(D)` on `ZMod n` (`n ≠ 0`, `D : Set ℕ`): two residues `x`
and `y` are adjacent iff `x ≠ y` and `Nat.gcd (x - y).val n ∈ D`. -/
def icgGraph (n : ℕ) [NeZero n] (D : Set ℕ) : SimpleGraph (ZMod n) where
  Adj x y := x ≠ y ∧ Nat.gcd (x - y).val n ∈ D
  symm := ⟨fun x y ⟨hne, hmem⟩ ↦ ⟨hne.symm, by
    have hneg : y - x = -(x - y) := (neg_sub x y).symm
    rwa [hneg, gcd_neg_val_eq]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional equality for adjacency in `SimpleGraph.icgGraph`. -/
theorem icgGraph_def (n : ℕ) [NeZero n] (D : Set ℕ) (x y : ZMod n) :
    (icgGraph n D).Adj x y = (x ≠ y ∧ Nat.gcd (x - y).val n ∈ D) := rfl

/-- Logical characterization of adjacency in `icgGraph n D`. -/
@[simp, grind =] theorem icgGraph_adj {n : ℕ} [NeZero n] {D : Set ℕ} {x y : ZMod n} :
    (icgGraph n D).Adj x y ↔ x ≠ y ∧ Nat.gcd (x - y).val n ∈ D := Iff.rfl

/-- Adjacency in `icgGraph n D` is decidable when membership in `D` is decidable. -/
instance instDecidableRelIcgGraphAdj (n : ℕ) [NeZero n] (D : Set ℕ) [DecidablePred (· ∈ D)] :
    DecidableRel (icgGraph n D).Adj :=
  fun x y ↦ inferInstanceAs <| Decidable (x ≠ y ∧ Nat.gcd (x - y).val n ∈ D)

/-- `icgGraph n D` is the circulant graph on `ZMod n` with connection set
`{z : ZMod n | Nat.gcd z.val n ∈ D}`. -/
theorem icgGraph_eq_circulantGraph (n : ℕ) [NeZero n] (D : Set ℕ) :
    icgGraph n D = circulantGraph {z : ZMod n | Nat.gcd z.val n ∈ D} := by
  ext x y
  simp only [icgGraph_adj, circulantGraph_adj, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨Or.inl, ?_⟩
  rintro (h | h); · exact h
  have hneg : y - x = -(x - y) := (neg_sub x y).symm
  rwa [hneg, gcd_neg_val_eq] at h

/-- Every integral circulant gcd-graph `icgGraph n D` (`n ≠ 0`) is vertex-transitive. -/
theorem icgGraph_isVertexTransitive (n : ℕ) [NeZero n] (D : Set ℕ) :
    (icgGraph n D).IsVertexTransitive := by
  rw [icgGraph_eq_circulantGraph]; exact circulantGraph_isVertexTransitive _

/-- By vertex-transitive rigidity, `icgGraph n D` (`n ≠ 0`) is a pseudo-cograph iff it is a
cograph. -/
theorem icgGraph_isPseudoCograph_iff_isCograph (n : ℕ) [NeZero n] (D : Set ℕ) :
    (icgGraph n D).IsPseudoCograph ↔ (icgGraph n D).IsCograph :=
  (icgGraph_isVertexTransitive n D).isPseudoCograph_iff_isCograph

/-- For every `n ≠ 0`, `icgGraph n {1}` coincides with `unitaryCayleyGraph n`. -/
@[simp] theorem icgGraph_singleton_one (n : ℕ) [NeZero n] :
    icgGraph n {1} = unitaryCayleyGraph n := by
  ext x y
  simp only [icgGraph_adj, unitaryCayleyGraph_adj, Set.mem_singleton_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← Nat.coprime_iff_gcd_eq_one, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

end UnitaryAndIcgDefs

/-! ### 2. Tensor-Product Obstructions and Chinese Remainder Factorization -/

section TensorObstructions

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- If `G` contains an edge `u₀ ~ u₁` and `H` contains a triangle `w₀ ~ w₁ ~ w₂ ~ w₀`, then
`((u₀, w₀), (u₁, w₁), (u₀, w₂), (u₁, w₀))` forms an induced `P₄` in `G.tensorProd H`. -/
theorem IsInducedP4.tensorProd_of_adj_of_triangle {u₀ u₁ : V} {w₀ w₁ w₂ : W}
    (hu : G.Adj u₀ u₁) (hw₀₁ : H.Adj w₀ w₁) (hw₁₂ : H.Adj w₁ w₂) (hw₂₀ : H.Adj w₂ w₀) :
    (G.tensorProd H).IsInducedP4 (u₀, w₀) (u₁, w₁) (u₀, w₂) (u₁, w₀) :=
  isInducedP4_iff.mpr ⟨⟨hu, hw₀₁⟩, ⟨hu.symm, hw₁₂⟩, ⟨hu, hw₂₀⟩,
    fun h ↦ G.loopless.irrefl u₀ h.1,
    fun h ↦ G.loopless.irrefl u₁ h.1,
    fun h ↦ H.loopless.irrefl w₀ h.2⟩

/-- If `G` contains an edge and `H` contains a triangle, then `G.tensorProd H` is not a cograph. -/
theorem not_tensorProd_isCograph_of_adj_of_triangle {u₀ u₁ : V} {w₀ w₁ w₂ : W}
    (hu : G.Adj u₀ u₁) (hw₀₁ : H.Adj w₀ w₁) (hw₁₂ : H.Adj w₁ w₂) (hw₂₀ : H.Adj w₂ w₀) :
    ¬ (G.tensorProd H).IsCograph :=
  not_isCograph_iff_exists_isInducedP4.mpr
    ⟨_, _, _, _, IsInducedP4.tensorProd_of_adj_of_triangle hu hw₀₁ hw₁₂ hw₂₀⟩

private lemma fin_three_add_sub_adj_iff (dx dy : Fin 3) :
    (dx + dy ≠ 0 ∧ dx - dy ≠ 0) ↔ ((dx ≠ 0 ∨ dy ≠ 0) ∧ ¬ (dx ≠ 0 ∧ dy ≠ 0)) := by
  fin_cases dx <;> fin_cases dy <;> decide

/-- Explicit self-complementarity isomorphism `(K₃ × K₃)ᶜ ≃g K₃ × K₃` on `Fin 3 × Fin 3` given by
`(x, y) ↦ (x + y, x - y)` with inverse `(u, v) ↦ (2 * (u + v), 2 * (u - v))`. -/
@[simps!]
def topTensorProdFinThreeComplIso :
    ((⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 3)))ᶜ ≃g
      (⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 3)) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun q := (2 * (q.1 + q.2), 2 * (q.1 - q.2))
  left_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
  right_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
  map_rel_iff' {p q} := by
    have h := fin_three_add_sub_adj_iff (p.1 - q.1) (p.2 - q.2)
    rw [sub_add_sub_comm, sub_sub_sub_comm, sub_ne_zero, sub_ne_zero, sub_ne_zero,
      sub_ne_zero] at h
    have hpq : p ≠ q ↔ p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by rw [ne_eq, Prod.ext_iff, not_and_or]
    simp only [compl_adj, tensorProd_adj, top_adj, hpq]
    exact h

private lemma forall_of_card_filter_fin_three {P : Fin 3 → Prop} [DecidablePred P]
    (h : (Finset.univ.filter P).card = 3) (i : Fin 3) : P i := by
  have hall : Finset.univ.filter P = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [h])
  exact (Finset.mem_filter.mp (by rw [hall]; exact Finset.mem_univ i)).2

private lemma cluster_row_excl {s : Set (Fin 3 × Fin 3)}
    (hs : (((⊤ : SimpleGraph (Fin 3)).tensorProd
      (⊤ : SimpleGraph (Fin 3))).induce s).IsClusterGraph)
    {r r' c₁ c₂ c₃ : Fin 3} (hr : r' ≠ r) (hc₁₂ : c₁ ≠ c₂) (hc₃₁ : c₃ ≠ c₁) (hc₃₂ : c₃ ≠ c₂)
    (h1 : (r, c₁) ∈ s) (h2 : (r, c₂) ∈ s) (h3 : (r', c₃) ∈ s) : False :=
  (isClusterGraph_iff.mp hs (u := ⟨(r, c₁), h1⟩) (v := ⟨(r', c₃), h3⟩) (w := ⟨(r, c₂), h2⟩)
    ⟨hr.symm, hc₃₁.symm⟩ ⟨hr, hc₃₂⟩ (fun h ↦ hc₁₂ (congrArg (Prod.snd ∘ Subtype.val) h))).1 rfl

private lemma cluster_col_excl {s : Set (Fin 3 × Fin 3)}
    (hs : (((⊤ : SimpleGraph (Fin 3)).tensorProd
      (⊤ : SimpleGraph (Fin 3))).induce s).IsClusterGraph)
    {c c' r₁ r₂ r₃ : Fin 3} (hc : c' ≠ c) (hr₁₂ : r₁ ≠ r₂) (hr₃₁ : r₃ ≠ r₁) (hr₃₂ : r₃ ≠ r₂)
    (h1 : (r₁, c) ∈ s) (h2 : (r₂, c) ∈ s) (h3 : (r₃, c') ∈ s) : False :=
  (isClusterGraph_iff.mp hs (u := ⟨(r₁, c), h1⟩) (v := ⟨(r₃, c'), h3⟩) (w := ⟨(r₂, c), h2⟩)
    ⟨hr₃₁.symm, hc.symm⟩ ⟨hr₃₂, hc⟩ (fun h ↦ hr₁₂ (congrArg (Prod.fst ∘ Subtype.val) h))).2 rfl

/-- Every cluster induced subgraph of `K₃ × K₃` on `Fin 3 × Fin 3` has at most `4` vertices. -/
theorem card_le_four_of_isClusterGraph_induce_top_tensorProd_fin_three
    {s : Set (Fin 3 × Fin 3)} [Fintype s]
    (hs : (((⊤ : SimpleGraph (Fin 3)).tensorProd
      (⊤ : SimpleGraph (Fin 3))).induce s).IsClusterGraph) :
    Fintype.card s ≤ 4 := by
  classical
  let row (r : Fin 3) : ℕ := (Finset.univ.filter fun c : Fin 3 ↦ (r, c) ∈ s).card
  let col (c : Fin 3) : ℕ := (Finset.univ.filter fun r : Fin 3 ↦ (r, c) ∈ s).card
  have hrow_le : ∀ r : Fin 3, row r ≤ 3 := fun r ↦ (Finset.card_filter_le _ _).trans (by simp)
  have hcol_le : ∀ c : Fin 3, col c ≤ 3 := fun c ↦ (Finset.card_filter_le _ _).trans (by simp)
  have hcard_eq : Fintype.card s = ∑ p : Fin 3 × Fin 3, if p ∈ s then 1 else 0 := by
    rw [← s.toFinset_card, ← Finset.card_filter (p := (· ∈ s)) Finset.univ]
    congr 1; ext p; simp
  have hsum_row : Fintype.card s = row 0 + row 1 + row 2 := by
    rw [hcard_eq, Fintype.sum_prod_type, Fin.sum_univ_three]; simp only [row, Finset.card_filter]
  have hsum_col : Fintype.card s = col 0 + col 1 + col 2 := by
    rw [hcard_eq, Fintype.sum_prod_type_right, Fin.sum_univ_three]
    simp only [col, Finset.card_filter]
  have hrow3 : ∀ r : Fin 3, row r = 3 → ∀ r' ≠ r, row r' = 0 := fun r hr3 r' hr' ↦ by
    have hmem := forall_of_card_filter_fin_three hr3
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro c _ hrc
    exact cluster_row_excl hs hr' (c₁ := c + 1) (c₂ := c + 2)
      (by fin_cases c <;> decide) (by fin_cases c <;> decide) (by fin_cases c <;> decide)
      (hmem (c + 1)) (hmem (c + 2)) hrc
  have hcol3 : ∀ c : Fin 3, col c = 3 → ∀ c' ≠ c, col c' = 0 := fun c hc3 c' hc' ↦ by
    have hmem := forall_of_card_filter_fin_three hc3
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro r _ hrc
    exact cluster_col_excl hs hc' (r₁ := r + 1) (r₂ := r + 2)
      (by fin_cases r <;> decide) (by fin_cases r <;> decide) (by fin_cases r <;> decide)
      (hmem (r + 1)) (hmem (r + 2)) hrc
  by_cases hr0 : row 0 = 3
  · have := hrow3 0 hr0 1 (by decide); have := hrow3 0 hr0 2 (by decide); omega
  by_cases hr1 : row 1 = 3
  · have := hrow3 1 hr1 0 (by decide); have := hrow3 1 hr1 2 (by decide); omega
  by_cases hr2 : row 2 = 3
  · have := hrow3 2 hr2 0 (by decide); have := hrow3 2 hr2 1 (by decide); omega
  by_cases hc0 : col 0 = 3
  · have := hcol3 0 hc0 1 (by decide); have := hcol3 0 hc0 2 (by decide); omega
  by_cases hc1 : col 1 = 3
  · have := hcol3 1 hc1 0 (by decide); have := hcol3 1 hc1 2 (by decide); omega
  by_cases hc2 : col 2 = 3
  · have := hcol3 2 hc2 0 (by decide); have := hcol3 2 hc2 1 (by decide); omega
  have hr0_le := hrow_le 0; have hr1_le := hrow_le 1; have hr2_le := hrow_le 2
  have hc0_le := hcol_le 0; have hc1_le := hcol_le 1; have hc2_le := hcol_le 2
  by_cases hall1 : row 0 ≤ 1 ∧ row 1 ≤ 1 ∧ row 2 ≤ 1
  · omega
  · have hex2 : ∃ r : Fin 3, row r = 2 := by
      by_cases h0 : row 0 = 2; · exact ⟨0, h0⟩
      by_cases h1 : row 1 = 2; · exact ⟨1, h1⟩
      exact ⟨2, by omega⟩
    obtain ⟨r, hr_two⟩ := hex2
    have hcomp1 : (Finset.univ \ Finset.univ.filter (fun c : Fin 3 ↦ (r, c) ∈ s)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      dsimp only [row] at hr_two; omega
    obtain ⟨c₃, hc₃_eq⟩ := Finset.card_eq_one.mp hcomp1
    have hc₃_not : (r, c₃) ∉ s := by
      have hm : c₃ ∈ Finset.univ \ Finset.univ.filter (fun c : Fin 3 ↦ (r, c) ∈ s) := by
        simp [hc₃_eq]
      simpa using hm
    have hc_other : ∀ c ≠ c₃, (r, c) ∈ s := fun c hne ↦ by
      by_contra hnot
      have hm : c ∈ Finset.univ \ Finset.univ.filter (fun c : Fin 3 ↦ (r, c) ∈ s) := by
        simp [hnot]
      rw [hc₃_eq, Finset.mem_singleton] at hm; exact hne hm
    have hcol_c3 : col c₃ = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro r' _ hr'
      by_cases hrr : r' = r
      · subst hrr; exact hc₃_not hr'
      · exact cluster_row_excl hs hrr (c₁ := c₃ + 1) (c₂ := c₃ + 2)
          (by fin_cases c₃ <;> decide) (by fin_cases c₃ <;> decide) (by fin_cases c₃ <;> decide)
          (hc_other (c₃ + 1) (by fin_cases c₃ <;> decide))
          (hc_other (c₃ + 2) (by fin_cases c₃ <;> decide)) hr'
    fin_cases c₃ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hcol_c3 <;> omega

/-- Every complete multipartite induced subgraph of `K₃ × K₃` on `Fin 3 × Fin 3` has at most `4`
vertices. -/
theorem card_le_four_of_isCompleteMultipartite_induce_top_tensorProd_fin_three
    {s : Set (Fin 3 × Fin 3)} [Fintype s]
    (hs : (((⊤ : SimpleGraph (Fin 3)).tensorProd
      (⊤ : SimpleGraph (Fin 3))).induce s).IsCompleteMultipartite) :
    Fintype.card s ≤ 4 := by
  classical
  let L : SimpleGraph (Fin 3 × Fin 3) :=
    (⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 3))
  let t : Set (Fin 3 × Fin 3) := topTensorProdFinThreeComplIso.symm ⁻¹' s
  have hs_cl : (Lᶜ.induce s).IsClusterGraph := by
    rw [induce_compl, compl_isClusterGraph_iff]; exact hs
  let iso : Lᶜ.induce s ≃g L.induce t :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨topTensorProdFinThreeComplIso p, by
        rw [Set.mem_preimage, topTensorProdFinThreeComplIso.symm_apply_apply]; exact hp⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨topTensorProdFinThreeComplIso.symm q, hq⟩
      left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (topTensorProdFinThreeComplIso.symm_apply_apply p)
      right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (topTensorProdFinThreeComplIso.apply_symm_apply q)
      map_rel_iff' := topTensorProdFinThreeComplIso.map_rel_iff }
  rw [Fintype.card_congr iso.toEquiv]
  exact card_le_four_of_isClusterGraph_induce_top_tensorProd_fin_three
    (iso.isClusterGraph_iff.mp hs_cl)

/-- The nine-vertex tensor square `K₃ × K₃` on `Fin 3 × Fin 3` is not polar. -/
theorem not_top_tensorProd_fin_three_isPolar :
    ¬ ((⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 3))).IsPolar := by
  classical
  intro hpol
  obtain ⟨A, hA, hAc⟩ := isPolar_iff.mp hpol
  have h1 := card_le_four_of_isCompleteMultipartite_induce_top_tensorProd_fin_three hA
  have h2 := card_le_four_of_isClusterGraph_induce_top_tensorProd_fin_three hAc
  have hsum : Fintype.card A + Fintype.card (↑Aᶜ) = 9 := by
    simpa [Fintype.card_sum] using Fintype.card_congr (Equiv.Set.sumCompl A)
  omega

private def triangleTopEmbedding {U : Type*} {K : SimpleGraph U} {x₀ x₁ x₂ : U}
    (h01 : K.Adj x₀ x₁) (h12 : K.Adj x₁ x₂) (h20 : K.Adj x₂ x₀) :
    (⊤ : SimpleGraph (Fin 3)) ↪g K where
  toFun := ![x₀, x₁, x₂]
  inj' i j hij := by
    have hne01 := h01.ne; have hne12 := h12.ne; have hne20 := h20.ne
    fin_cases i <;> fin_cases j <;> simp_all
  map_rel_iff' {i j} := by
    change K.Adj (![x₀, x₁, x₂] i) (![x₀, x₁, x₂] j) ↔ (⊤ : SimpleGraph (Fin 3)).Adj i j
    have h10 := h01.symm; have h21 := h12.symm; have h02 := h20.symm
    fin_cases i <;> fin_cases j <;> simp [h01, h12, h20, h10, h21, h02]

/-- If both `G` and `H` contain a triangle, then `G.tensorProd H` contains `K₃ × K₃` as an induced
subgraph and is therefore not polar. -/
theorem not_tensorProd_isPolar_of_triangle_of_triangle {u₀ u₁ u₂ : V} {w₀ w₁ w₂ : W}
    (hu₀₁ : G.Adj u₀ u₁) (hu₁₂ : G.Adj u₁ u₂) (hu₂₀ : G.Adj u₂ u₀)
    (hw₀₁ : H.Adj w₀ w₁) (hw₁₂ : H.Adj w₁ w₂) (hw₂₀ : H.Adj w₂ w₀) :
    ¬ (G.tensorProd H).IsPolar := fun hpol ↦
  not_top_tensorProd_fin_three_isPolar
    (hpol.comap (Embedding.tensorProdMap
      (triangleTopEmbedding hu₀₁ hu₁₂ hu₂₀) (triangleTopEmbedding hw₀₁ hw₁₂ hw₂₀)))

end TensorObstructions

section ChineseRemainder

/-- Chinese Remainder graph isomorphism `X_{m * n} ≃g X_m × X_n` for coprime `m ≥ 2` and `n ≥ 2`,
induced by `ZMod.chineseRemainder`. -/
def unitaryCayleyGraphMulIso {m n : ℕ} (hcop : m.Coprime n) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    unitaryCayleyGraph (m * n) ≃g (unitaryCayleyGraph m).tensorProd (unitaryCayleyGraph n) where
  toEquiv := (ZMod.chineseRemainder hcop).toEquiv
  map_rel_iff' {x y} := by
    have hmn1 : m * n ≠ 1 := by nlinarith
    rw [tensorProd_adj, unitaryCayleyGraph_adj_of_ne_one (by omega),
      unitaryCayleyGraph_adj_of_ne_one (by omega), unitaryCayleyGraph_adj_of_ne_one hmn1]
    let e := ZMod.chineseRemainder hcop
    have hsub1 : (e x).1 - (e y).1 = (e (x - y)).1 := by rw [map_sub]; rfl
    have hsub2 : (e x).2 - (e y).2 = (e (x - y)).2 := by rw [map_sub]; rfl
    change IsUnit ((e x).1 - (e y).1) ∧ IsUnit ((e x).2 - (e y).2) ↔ IsUnit (x - y)
    rw [hsub1, hsub2, ← Prod.isUnit_iff]
    exact ⟨fun hu ↦ by simpa using hu.map e.symm, fun hu ↦ hu.map e⟩

/-- Evaluation of `unitaryCayleyGraphMulIso` agrees with `ZMod.chineseRemainder`. -/
@[simp] theorem unitaryCayleyGraphMulIso_apply {m n : ℕ} (hcop : m.Coprime n) (hm : 2 ≤ m)
    (hn : 2 ≤ n) (z : ZMod (m * n)) :
    unitaryCayleyGraphMulIso hcop hm hn z = ZMod.chineseRemainder hcop z := rfl

/-- Inverse evaluation of `unitaryCayleyGraphMulIso` agrees with `(ZMod.chineseRemainder _).symm`.
-/
@[simp] theorem unitaryCayleyGraphMulIso_symm_apply {m n : ℕ} (hcop : m.Coprime n) (hm : 2 ≤ m)
    (hn : 2 ≤ n) (p : ZMod m × ZMod n) :
    (unitaryCayleyGraphMulIso hcop hm hn).symm p = (ZMod.chineseRemainder hcop).symm p := rfl

/-- Trivial Chinese Remainder graph isomorphism `X_{1 * 1} ≃g X_1 × X_1` on singletons. -/
def unitaryCayleyGraphOneMulOneIso :
    unitaryCayleyGraph (1 * 1) ≃g (unitaryCayleyGraph 1).tensorProd (unitaryCayleyGraph 1) where
  toEquiv := (ZMod.chineseRemainder (Nat.coprime_one_left 1)).toEquiv
  map_rel_iff' {x y} := by
    have : Subsingleton (ZMod (1 * 1)) := inferInstanceAs (Subsingleton (ZMod 1))
    simp [Subsingleton.elim x y]

/-- Evaluation of `unitaryCayleyGraphOneMulOneIso` agrees with `ZMod.chineseRemainder`. -/
@[simp] theorem unitaryCayleyGraphOneMulOneIso_apply (z : ZMod (1 * 1)) :
    unitaryCayleyGraphOneMulOneIso z = ZMod.chineseRemainder (Nat.coprime_one_left 1) z := rfl

/-- Inverse evaluation of `unitaryCayleyGraphOneMulOneIso` agrees with
`(ZMod.chineseRemainder _).symm`. -/
@[simp] theorem unitaryCayleyGraphOneMulOneIso_symm_apply (p : ZMod 1 × ZMod 1) :
    unitaryCayleyGraphOneMulOneIso.symm p =
      (ZMod.chineseRemainder (Nat.coprime_one_left 1)).symm p := rfl

/-- Because `unitaryCayleyGraph 1 = ⊥`, `(unitaryCayleyGraph 1).tensorProd (unitaryCayleyGraph n)`
is edgeless for every `n : ℕ`. -/
theorem unitaryCayleyGraph_one_tensorProd_eq_bot (n : ℕ) :
    (unitaryCayleyGraph 1).tensorProd (unitaryCayleyGraph n) = ⊥ := by simp

/-- Whenever `n ≠ 1`, `0` and `1` are adjacent in `unitaryCayleyGraph n`. -/
theorem unitaryCayleyGraph_adj_zero_one_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    (unitaryCayleyGraph n).Adj 0 1 := by
  rw [unitaryCayleyGraph_adj_of_ne_one hn, zero_sub]; exact isUnit_one.neg

/-- For `n ≠ 1`, `unitaryCayleyGraph (1 * n)` has the edge `0 ~ 1` whereas
`(unitaryCayleyGraph 1).tensorProd (unitaryCayleyGraph n) = ⊥`, so no graph isomorphism exists
between them. -/
theorem isEmpty_unitaryCayleyGraph_one_mul_iso_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    IsEmpty (unitaryCayleyGraph (1 * n) ≃g
      (unitaryCayleyGraph 1).tensorProd (unitaryCayleyGraph n)) :=
  ⟨fun e ↦ by
    have hbot := e.map_adj_iff.mpr (unitaryCayleyGraph_adj_zero_one_of_ne_one (by simpa using hn))
    simp at hbot⟩

end ChineseRemainder

/-! ### 3. Prime-Power Integral Circulant Cograph Theorem -/

section PrimePowerIcg

private def zmodPrimePowSuccEquiv {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (Σ _ : ZMod p, ZMod (p ^ k)) ≃ ZMod (p ^ (k + 1)) :=
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
  { toFun := fun ⟨i, u⟩ ↦ ((i.val + p * u.val : ℕ) : ZMod (p ^ (k + 1)))
    invFun := fun x ↦ ⟨((x.val % p : ℕ) : ZMod p), ((x.val / p : ℕ) : ZMod (p ^ k))⟩
    left_inv := fun ⟨i, u⟩ ↦ by
      dsimp only
      have hi : i.val < p := ZMod.val_lt i
      have hu : u.val + 1 ≤ p ^ k := ZMod.val_lt u
      have hlt : i.val + p * u.val < p ^ (k + 1) := by
        rw [pow_succ']
        calc i.val + p * u.val < p + p * u.val := by omega
          _ = p * (u.val + 1) := by rw [mul_add, mul_one, add_comm]
          _ ≤ p * p ^ k := Nat.mul_le_mul_left p hu
      rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
        Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hi, zero_add,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    right_inv := fun x ↦ by
      dsimp only
      have hr : x.val % p < p := Nat.mod_lt _ hp.pos
      have hq : x.val / p < p ^ k := by
        rw [Nat.div_lt_iff_lt_mul hp.pos, mul_comm, ← pow_succ']; exact ZMod.val_lt x
      rw [ZMod.val_natCast_of_lt hr, ZMod.val_natCast_of_lt hq, Nat.mod_add_div,
        ZMod.natCast_zmod_val] }

private lemma zmodPrimePowSuccEquiv_gcd_of_ne {p : ℕ} (hp : p.Prime) {k : ℕ}
    {i j : ZMod p} (hij : i ≠ j) (u v : ZMod (p ^ k)) :
    Nat.gcd (zmodPrimePowSuccEquiv hp k ⟨i, u⟩ - zmodPrimePowSuccEquiv hp k ⟨j, v⟩).val
      (p ^ (k + 1)) = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
  set z := zmodPrimePowSuccEquiv hp k ⟨i, u⟩ - zmodPrimePowSuccEquiv hp k ⟨j, v⟩
  let π : ZMod (p ^ (k + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p k.succ_ne_zero) (ZMod p)
  have hπz : π z = i - j := by simp [z, zmodPrimePowSuccEquiv, π, map_sub, map_add, map_mul]
  have hndvd : ¬ p ∣ z.val := fun hdvd ↦ by
    have h0 : ((z.val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff z.val p).mpr hdvd
    have hπ0 : π z = 0 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      simpa [π] using h0
    exact sub_ne_zero_of_ne hij (hπz.symm.trans hπ0)
  exact ((hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right (k + 1)).gcd_eq_one

private lemma zmodPrimePowSuccEquiv_gcd_same {p : ℕ} (hp : p.Prime) {k : ℕ}
    (i : ZMod p) (u v : ZMod (p ^ k)) :
    Nat.gcd (zmodPrimePowSuccEquiv hp k ⟨i, u⟩ - zmodPrimePowSuccEquiv hp k ⟨i, v⟩).val
      (p ^ (k + 1)) = p * Nat.gcd (u - v).val (p ^ k) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
  have huv_eq : (u.val : ZMod (p ^ k)) - (v.val : ZMod (p ^ k)) = ((u - v).val : ZMod (p ^ k)) := by
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hdvd : ((p ^ k : ℕ) : ℤ) ∣ (((u - v).val : ℕ) : ℤ) - ((u.val : ℤ) - (v.val : ℤ)) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast; exact huv_eq
  have hdvd' : ((p ^ (k + 1) : ℕ) : ℤ) ∣
      ((p * (u - v).val : ℕ) : ℤ) -
        (((i.val + p * u.val : ℕ) : ℤ) - ((i.val + p * v.val : ℕ) : ℤ)) := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, ?_⟩
    push_cast [pow_succ'] at hq ⊢
    have hsub : (p : ℤ) * (u - v).val - ((i.val + p * u.val) - (i.val + p * v.val)) =
        (p : ℤ) * ((u - v).val - (u.val - v.val)) := by ring
    rw [hsub, hq, mul_assoc]
  have hz_eq : zmodPrimePowSuccEquiv hp k ⟨i, u⟩ - zmodPrimePowSuccEquiv hp k ⟨i, v⟩ =
      ((p * (u - v).val : ℕ) : ZMod (p ^ (k + 1))) := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (p ^ (k + 1))).mpr hdvd'
    simpa [zmodPrimePowSuccEquiv] using this
  have hlt : p * (u - v).val < p ^ (k + 1) := by
    rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (u - v)) hp.pos
  rw [hz_eq, ZMod.val_natCast_of_lt hlt, pow_succ', Nat.gcd_mul_left]

/-- **Prime-power integral circulant cograph theorem**: for every prime `p`, exponent `k : ℕ`, and
divisor subset `D : Set ℕ`, `icgGraph (p ^ k) D` is a cograph. -/
theorem icgGraph_prime_pow_isCograph {p : ℕ} [Fact p.Prime] :
    ∀ (k : ℕ) (D : Set ℕ), (icgGraph (p ^ k) D).IsCograph
  | 0, D => by
    let iso : icgGraph (p ^ 0) D ≃g icgGraph 1 D :=
      { toEquiv := ZMod.ringEquivCongr (pow_zero p)
        map_rel_iff' := by intro x y; cases pow_zero p; rfl }
    exact iso.isCograph_iff.mpr isCograph_of_subsingleton
  | k + 1, D => by
    have hp : p.Prime := Fact.out
    let D' : Set ℕ := {d : ℕ | p * d ∈ D}
    have ih : (icgGraph (p ^ k) D').IsCograph := icgGraph_prime_pow_isCograph k D'
    by_cases h1 : (1 : ℕ) ∈ D
    · let iso : sigmaJoin (fun _ : ZMod p ↦ icgGraph (p ^ k) D') ≃g icgGraph (p ^ (k + 1)) D :=
        { toEquiv := zmodPrimePowSuccEquiv hp k
          map_rel_iff' := fun {x y} ↦ by
            rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
            by_cases hij : i = j
            · subst hij
              rw [sigmaJoin_adj_mk_same, icgGraph_adj, icgGraph_adj,
                (zmodPrimePowSuccEquiv hp k).injective.ne_iff,
                zmodPrimePowSuccEquiv_gcd_same hp i u v]
              exact ⟨fun ⟨hne, hm⟩ ↦ ⟨fun huv ↦ hne (congrArg (Sigma.mk i) huv), hm⟩,
                fun ⟨huv, hm⟩ ↦ ⟨fun h ↦ huv (eq_of_heq (Sigma.mk.inj_iff.mp h).2), hm⟩⟩
            · have hne : (⟨i, u⟩ : Σ _ : ZMod p, ZMod (p ^ k)) ≠ ⟨j, v⟩ :=
                fun h ↦ hij (Sigma.mk.inj_iff.mp h).1
              simp only [sigmaJoin_adj, hij, ne_eq, not_false_eq_true, true_or, iff_true,
                icgGraph_adj, (zmodPrimePowSuccEquiv hp k).injective.ne_iff]
              exact ⟨hne, by rw [zmodPrimePowSuccEquiv_gcd_of_ne hp hij u v]; exact h1⟩ }
      exact iso.isCograph_iff.mp (sigmaJoin_isCograph_iff.mpr fun _ ↦ ih)
    · let iso : sigmaSum (fun _ : ZMod p ↦ icgGraph (p ^ k) D') ≃g icgGraph (p ^ (k + 1)) D :=
        { toEquiv := zmodPrimePowSuccEquiv hp k
          map_rel_iff' := fun {x y} ↦ by
            rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
            by_cases hij : i = j
            · subst hij
              rw [sigmaSum_adj_mk_same, icgGraph_adj, icgGraph_adj,
                (zmodPrimePowSuccEquiv hp k).injective.ne_iff,
                zmodPrimePowSuccEquiv_gcd_same hp i u v]
              exact ⟨fun ⟨hne, hm⟩ ↦ ⟨fun huv ↦ hne (congrArg (Sigma.mk i) huv), hm⟩,
                fun ⟨huv, hm⟩ ↦ ⟨fun h ↦ huv (eq_of_heq (Sigma.mk.inj_iff.mp h).2), hm⟩⟩
            · simp only [sigmaSum_adj, hij, IsEmpty.exists_iff, iff_false, icgGraph_adj, not_and]
              intro _
              rw [zmodPrimePowSuccEquiv_gcd_of_ne hp hij u v]
              exact h1 }
      exact iso.isCograph_iff.mp (sigmaSum_isCograph_iff.mpr fun _ ↦ ih)

/-- Equality-modulus form of `icgGraph_prime_pow_isCograph`: if `n = p ^ k` for a prime `p` and
`k : ℕ`, then `icgGraph n D` is a cograph for every `D : Set ℕ`. -/
theorem icgGraph_isCograph_of_eq_prime_pow {n p k : ℕ} [NeZero n] (hp : p.Prime) (hn : n = p ^ k)
    (D : Set ℕ) : (icgGraph n D).IsCograph := by
  have : Fact p.Prime := ⟨hp⟩; subst hn; exact icgGraph_prime_pow_isCograph k D

/-- For every prime `p` and `k : ℕ`, `unitaryCayleyGraph (p ^ k)` is complete multipartite. -/
theorem unitaryCayleyGraph_prime_pow_isCompleteMultipartite {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (unitaryCayleyGraph (p ^ k)).IsCompleteMultipartite := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [pow_zero, unitaryCayleyGraph_one]; exact IsCompleteMultipartite.bot
  · have : Fact p.Prime := ⟨hp⟩
    have hpk1 : p ^ k ≠ 1 := (one_lt_pow₀ hp.one_lt hk0).ne'
    let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hk0) (ZMod p)
    have hnot_unit : ∀ z : ZMod (p ^ k), ¬ IsUnit z ↔ π z = 0 := fun z ↦ by
      refine ⟨fun hnu ↦ ?_, fun h0 hu ↦ not_isUnit_zero (h0 ▸ hu.map π)⟩
      rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime] at hnu
      have hndvd : p ∣ z.val := by
        by_contra hnp; exact hnu ((hp.coprime_iff_not_dvd.mpr hnp).symm.pow_right k)
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      simpa [π] using (ZMod.natCast_eq_zero_iff z.val p).mpr hndvd
    refine ⟨fun u v w huv hvw ↦ ?_⟩
    rw [unitaryCayleyGraph_adj_of_ne_one hpk1, hnot_unit, map_sub, sub_eq_zero] at huv hvw ⊢
    exact huv.trans hvw

/-- For every prime `p` and `k : ℕ`, `unitaryCayleyGraph (p ^ k)` is a cograph. -/
theorem unitaryCayleyGraph_prime_pow_isCograph {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (unitaryCayleyGraph (p ^ k)).IsCograph :=
  (unitaryCayleyGraph_prime_pow_isCompleteMultipartite hp k).isCograph

/-- For every prime `p` and `k : ℕ`, `unitaryCayleyGraph (p ^ k)` is polar. -/
theorem unitaryCayleyGraph_prime_pow_isPolar {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (unitaryCayleyGraph (p ^ k)).IsPolar :=
  (unitaryCayleyGraph_prime_pow_isCompleteMultipartite hp k).isPolar

end PrimePowerIcg

/-! ### 4. Complete Arithmetic Classifications of Unitary Cayley Graphs -/

section Classifications

private lemma unitaryCayleyGraph_zero_one_two_triangle_of_odd {m : ℕ} (hm : m ≠ 1) (hodd : Odd m) :
    (unitaryCayleyGraph m).Adj 0 1 ∧
      (unitaryCayleyGraph m).Adj 1 2 ∧
      (unitaryCayleyGraph m).Adj 2 0 := by
  rw [unitaryCayleyGraph_adj_of_ne_one hm, unitaryCayleyGraph_adj_of_ne_one hm,
    unitaryCayleyGraph_adj_of_ne_one hm]
  refine ⟨by simp, ?_, by simpa using ZMod.isUnit_two_of_odd hodd⟩
  have h12 : (1 : ZMod m) - 2 = -1 := by ring
  exact h12 ▸ isUnit_one.neg

private lemma not_unitaryCayleyGraph_zero_isCograph : ¬ (unitaryCayleyGraph 0).IsCograph := by
  rw [not_isCograph_iff_exists_isInducedP4]
  refine ⟨0, 1, 2, 3, isInducedP4_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨by decide, by simp⟩
  · exact ⟨by decide, Int.isUnit_iff.mpr (Or.inr (by decide))⟩
  · exact ⟨by decide, Int.isUnit_iff.mpr (Or.inr (by decide))⟩
  · rintro ⟨_, hu⟩; exact absurd (Int.isUnit_iff.mp hu) (by decide)
  · rintro ⟨_, hu⟩; exact absurd (Int.isUnit_iff.mp hu) (by decide)
  · rintro ⟨_, hu⟩; exact absurd (Int.isUnit_iff.mp hu) (by decide)

private def unitaryCayleyGraphCongr {m n : ℕ} (h : m = n) :
    unitaryCayleyGraph m ≃g unitaryCayleyGraph n where
  toEquiv := ZMod.ringEquivCongr h
  map_rel_iff' := by subst h; simp

/-- **Arithmetic classification of unitary Cayley cographs**: for every `n : ℕ`,
`unitaryCayleyGraph n` is a cograph if and only if `n = 1` or `n` is a prime power. -/
theorem unitaryCayleyGraph_isCograph_iff {n : ℕ} :
    (unitaryCayleyGraph n).IsCograph ↔ n = 1 ∨ IsPrimePow n := by
  refine ⟨fun hcog ↦ ?_, ?_⟩
  · by_contra! hnot
    rcases hnot with ⟨hn1, hnp⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · exact not_unitaryCayleyGraph_zero_isCograph hcog
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      set a := ordProj[p] n
      set m := ordCompl[p] n
      have ham : a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have ha2 : 2 ≤ a := hp.two_le.trans
        (Nat.le_self_pow (hp.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n)).ne' p)
      have hm_pos : 0 < m := Nat.ordCompl_pos p hn0
      have hm_ne1 : m ≠ 1 := fun hm1 ↦
        hnp (isPrimePow_of_minFac_pow_factorization_eq (by simpa [hm1] using ham) hn1)
      have hm2 : 2 ≤ m := by omega
      have hcop : a.Coprime m := (Nat.coprime_ordCompl hp hn0).pow_left _
      have hoddm : Odd m := Nat.not_even_iff_odd.mp fun hevm ↦ by
        have h2m : 2 ∣ m := even_iff_two_dvd.mp hevm
        have h2n : 2 ∣ n := h2m.trans ⟨a, by rw [mul_comm, ham]⟩
        have hp2 : p = 2 := le_antisymm (Nat.minFac_le_of_dvd (by omega) h2n) hp.two_le
        have hpm : p ∣ m := hp2.symm ▸ h2m
        exact Nat.not_dvd_ordCompl hp hn0 hpm
      obtain ⟨ht01, ht12, ht20⟩ := unitaryCayleyGraph_zero_one_two_triangle_of_odd hm_ne1 hoddm
      have hprod_cog : ((unitaryCayleyGraph a).tensorProd (unitaryCayleyGraph m)).IsCograph :=
        (unitaryCayleyGraphMulIso hcop ha2 hm2).isCograph_iff.mp
          ((unitaryCayleyGraphCongr ham.symm).isCograph_iff.mp hcog)
      exact not_tensorProd_isCograph_of_adj_of_triangle
        (unitaryCayleyGraph_adj_zero_one_of_ne_one (by omega)) ht01 ht12 ht20 hprod_cog
  · rintro (rfl | hpp)
    · rw [unitaryCayleyGraph_one]; exact isCograph_bot
    · obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      exact unitaryCayleyGraph_prime_pow_isCograph hp k

/-- **Arithmetic classification of unitary Cayley pseudo-cographs**: for every `n : ℕ`,
`unitaryCayleyGraph n` is a pseudo-cograph if and only if `n = 1` or `n` is a prime power. -/
theorem unitaryCayleyGraph_isPseudoCograph_iff {n : ℕ} :
    (unitaryCayleyGraph n).IsPseudoCograph ↔ n = 1 ∨ IsPrimePow n :=
  (unitaryCayleyGraph_isVertexTransitive n).isPseudoCograph_iff_isCograph.trans
    unitaryCayleyGraph_isCograph_iff

/-- For every even natural number `n` (including `n = 0`), `unitaryCayleyGraph n` is bipartite via
residue parity modulo `2`. -/
theorem unitaryCayleyGraph_isBipartite_of_even {n : ℕ} (hn : Even n) :
    (unitaryCayleyGraph n).IsBipartite := by
  let π₂ : ZMod n →+* ZMod 2 := ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2)
  refine isBipartite_iff_exists_isBipartiteWith.mpr
    ⟨{x | π₂ x = 0}, {x | π₂ x = 1},
      Set.disjoint_left.mpr fun x hx0 hx1 ↦ zero_ne_one (hx0.symm.trans hx1), ?_⟩
  intro x y hadj
  have hu : IsUnit (π₂ x - π₂ y) := by rw [← map_sub]; exact hadj.2.map π₂
  simp only [Set.mem_ofPred_eq]
  by_cases hx : π₂ x = 0 <;> by_cases hy : π₂ y = 0
  · exfalso; rw [hx, hy, sub_self] at hu; exact not_isUnit_zero hu
  · exact Or.inl ⟨hx, Fin.eq_one_of_ne_zero _ hy⟩
  · exact Or.inr ⟨Fin.eq_one_of_ne_zero _ hx, hy⟩
  · exfalso
    have hx1 : π₂ x = 1 := Fin.eq_one_of_ne_zero _ hx
    have hy1 : π₂ y = 1 := Fin.eq_one_of_ne_zero _ hy
    rw [hx1, hy1, sub_self] at hu; exact not_isUnit_zero hu

/-- For every even natural number `n` (including `n = 0`), `unitaryCayleyGraph n` is monopolar. -/
theorem unitaryCayleyGraph_isMonopolar_of_even {n : ℕ} (hn : Even n) :
    (unitaryCayleyGraph n).IsMonopolar :=
  (unitaryCayleyGraph_isBipartite_of_even hn).isMonopolar

/-- **Arithmetic classification of polar unitary Cayley graphs**: for every `n : ℕ`,
`unitaryCayleyGraph n` is polar if and only if `n` is even, `n = 1`, or `n` is a prime power. -/
theorem unitaryCayleyGraph_isPolar_iff {n : ℕ} :
    (unitaryCayleyGraph n).IsPolar ↔ Even n ∨ n = 1 ∨ IsPrimePow n := by
  refine ⟨fun hpol ↦ ?_, ?_⟩
  · by_contra! hnot
    rcases hnot with ⟨hodd, hn1, hnp⟩
    have hn0 : n ≠ 0 := fun h0 ↦ Nat.not_even_iff_odd.mpr hodd (h0 ▸ Even.zero)
    obtain ⟨a, b, hab, ha2, hb2, hcop, hodda, hoddb⟩ :=
      Nat.exists_coprime_odd_mul_of_odd_not_isPrimePow (by omega) hodd hnp
    obtain ⟨ha01, ha12, ha20⟩ := unitaryCayleyGraph_zero_one_two_triangle_of_odd (by omega) hodda
    obtain ⟨hb01, hb12, hb20⟩ := unitaryCayleyGraph_zero_one_two_triangle_of_odd (by omega) hoddb
    have hprod_pol : ((unitaryCayleyGraph a).tensorProd (unitaryCayleyGraph b)).IsPolar :=
      (unitaryCayleyGraphMulIso hcop ha2 hb2).isPolar_iff.mp
        ((unitaryCayleyGraphCongr hab.symm).isPolar_iff.mp hpol)
    exact not_tensorProd_isPolar_of_triangle_of_triangle ha01 ha12 ha20 hb01 hb12 hb20 hprod_pol
  · rintro (heven | rfl | hpp)
    · exact (unitaryCayleyGraph_isBipartite_of_even heven).isPolar
    · rw [unitaryCayleyGraph_one]; exact isPolar_bot
    · obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      exact unitaryCayleyGraph_prime_pow_isPolar hp k

private lemma not_isPrimePow_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ IsPrimePow (p * q) := by
  intro hpp
  have hcop : p.Coprime q := (hp.coprime_iff_not_dvd).mpr fun hdvd ↦
    hne (((Nat.dvd_prime hq).mp hdvd).resolve_left hp.ne_one)
  have hcard := isPrimePow_iff_card_primeFactors_eq_one.mp hpp
  rw [hcop.primeFactors_mul, hp.primeFactors, hq.primeFactors, Finset.singleton_union,
    Finset.card_pair hne] at hcard
  omega

/-- Concrete witness at modulus `6 = 2 * 3`: `unitaryCayleyGraph 6` is polar (in fact bipartite)
and is not a cograph (hence not a pseudo-cograph). -/
theorem unitaryCayleyGraph_six_isPolar_and_not_isCograph :
    (unitaryCayleyGraph 6).IsPolar ∧ ¬ (unitaryCayleyGraph 6).IsCograph := by
  refine ⟨(unitaryCayleyGraph_isBipartite_of_even ⟨3, rfl⟩).isPolar, ?_⟩
  rw [unitaryCayleyGraph_isCograph_iff]
  rintro (h1 | hpp); · omega
  exact not_isPrimePow_mul_primes Nat.prime_two Nat.prime_three (by decide) hpp

/-- Concrete witness at prime-power modulus `9 = 3 ^ 2`: `unitaryCayleyGraph 9` is a cograph. -/
theorem unitaryCayleyGraph_nine_isCograph : (unitaryCayleyGraph 9).IsCograph :=
  unitaryCayleyGraph_prime_pow_isCograph Nat.prime_three 2

/-- Concrete witness at odd composite modulus `15 = 3 * 5`: `unitaryCayleyGraph 15` is not polar. -/
theorem not_unitaryCayleyGraph_fifteen_isPolar : ¬ (unitaryCayleyGraph 15).IsPolar := by
  rw [unitaryCayleyGraph_isPolar_iff]
  rintro (⟨m, hm⟩ | h1 | hpp) <;> try omega
  exact not_isPrimePow_mul_primes Nat.prime_three (by decide : Nat.Prime 5) (by decide) hpp

end Classifications

end SimpleGraph
