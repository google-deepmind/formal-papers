module

public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.SimpleGraph.ChordalBipartite
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy

import PaperLib.Combinatorics.SimpleGraph.Chordal.GammaFreeEmbedding
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Speed of Forest-Free Chordal Bipartite and Degenerate Graph Classes

Foundations for the labeled speed of growth of degenerate graph classes, acyclic graph classes,
and forest-free chordal bipartite graph classes.

Under standard Lean axioms, this module establishes:
1. **Hereditary closure**: hereditary-class closure for induced-subgraph-free classes, chordal
   bipartite graphs, `F`-free chordal bipartite graphs, subgraph-degenerate classes, and acyclic
   simple graphs, together with isomorphism invariance of `d`-degenerate graphs.
2. **Unconditional factorial-speed base cases**: an explicit injective `(ord, earlier_nbrs)`
   encoding proving that for every `d : ℕ`, the classes of `d`-degenerate graphs and
   `d`-subgraph-degenerate graphs have at most factorial speed of growth, whence the class of
   acyclic simple graphs (forests) and the coinciding class of `C₄`-free chordal bipartite graphs
   have at most factorial speed.
3. **Lozin–Zamaraev forest-free chordal bipartite speed theorem**: via the $\Gamma$-free
   biadjacency characterization of finite chordal bipartite graphs, free-entry reconstruction, and
   the linear free-entry upper bound for tree-free $\Gamma$-free matrices
   (`PaperLib.Combinatorics.SimpleGraph.Chordal.GammaFreeEmbedding`), every finite `F`-free
   chordal bipartite graph (for any finite forest `F`) admits an explicit injective encoding into
   `(Fin n → Bool × Fin n) × (Fin (2 * k ^ 2 * n) → Option (Fin n × Fin n))`, proving
   unconditionally that the hereditary class of `F`-free chordal bipartite graphs has at most
   factorial speed of growth (Lozin and Zamaraev, *Journal of Graph Theory* 78 (2015), 207–218,
   Theorem 3), together with its path-free and subclass corollaries.
4. **Hypothesis-sharpness counterexamples**: boolean biadjacency encodings on balanced bipartite
   graphs and balanced split graphs showing that
   - dropping acyclicity of `F` fails even within bipartite graphs (`F = cycleGraph 3` is cyclic,
     every bipartite graph is `C₃`-free, and bipartite graphs have superfactorial speed
     `≥ 2 ^ (⌊n/2⌋ ^ 2)`), and
   - dropping chordal bipartiteness fails for the `5`-vertex path forest `F = pathGraph 5`
     (`pathGraph 5` is acyclic, yet all split graphs are `P₅`-free and have superfactorial speed
     `≥ 2 ^ (⌊n/2⌋ ^ 2)`).

## Main declarations

- **Hereditary & isomorphism closure** (standard Lean axioms):
  `SimpleGraph.isHereditaryGraphClass_isInducedSubgraphFree`,
  `SimpleGraph.isHereditaryGraphClass_chordalBipartite`,
  `SimpleGraph.isHereditaryGraphClass_chordalBipartite_isInducedSubgraphFree`,
  `SimpleGraph.isGraphClass_isDegenerate`,
  `SimpleGraph.isHereditaryGraphClass_isSubgraphDegenerate`,
  `SimpleGraph.isHereditaryGraphClass_acyclicClass`.
- **Degenerate & acyclic speed bounds** (standard Lean axioms):
  `SimpleGraph.hasAtMostFactorialSpeed_isDegenerate`,
  `SimpleGraph.hasAtMostFactorialSpeed_isSubgraphDegenerate`,
  `SimpleGraph.hasAtMostFactorialSpeed_acyclicClass`,
  `SimpleGraph.hasAtMostFactorialSpeed_cycleFourFreeChordalBipartite`.
- **Forest-free chordal bipartite speed theorem & corollaries** (standard Lean axioms):
  `SimpleGraph.hasAtMostFactorialSpeed_forestFreeChordalBipartite`,
  `SimpleGraph.hasAtMostFactorialSpeed_pathFreeChordalBipartite`,
  `SimpleGraph.hasAtMostFactorialSpeed_of_subset_forestFreeChordalBipartite`.
- **Sharpness counterexamples** (standard Lean axioms):
  `SimpleGraph.not_isAcyclic_cycleGraph_three`,
  `SimpleGraph.IsBipartite.isInducedSubgraphFree_cycleGraph_three`,
  `SimpleGraph.not_hasAtMostFactorialSpeed_bipartiteClass`,
  `SimpleGraph.not_hasAtMostFactorialSpeed_cycleThreeFreeBipartite`,
  `SimpleGraph.exists_nonAcyclic_not_hasAtMostFactorialSpeed_bipartiteFree`,
  `SimpleGraph.not_hasAtMostFactorialSpeed_pathFiveFreeClass`,
  `SimpleGraph.exists_acyclic_not_hasAtMostFactorialSpeed_free`.

## References

* V. Lozin and V. Zamaraev, *Boundary properties of factorial classes of graphs*, J. Graph Theory
  78 (2015), 207–218, Theorem 3. doi:10.1002/jgt.21802
* J. P. Spinrad, *Nonredundant 1's in $\Gamma$-free matrices*, SIAM J. Discrete Math. 8 (1995),
  251–257. doi:10.1137/S0895480193251289
* Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, *Graph
  parameters, implicit representations and factorial properties*, arXiv:2303.04453 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Hereditary Closure and Speed of Degenerate and Acyclic Graph Classes -/

section DegenerateAndAcyclicSpeed

/-- For any graph `F`, the class of `F`-free simple graphs is hereditary. -/
theorem isHereditaryGraphClass_isInducedSubgraphFree {W : Type*} (F : SimpleGraph W) :
    IsHereditaryGraphClass (fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree F) := by
  rw [isHereditaryGraphClass_def, isGraphClass_def]
  refine ⟨fun _ _ _ _ e hG ↦ (e.isInducedSubgraphFree_iff_left F).mp hG, fun _ G s hG ↦ ?_⟩
  rw [isInducedSubgraphFree_iff] at hG ⊢
  exact ⟨fun f ↦ hG.false ((Embedding.induce s).comp f)⟩

/-- The class of chordal bipartite simple graphs is hereditary. -/
theorem isHereditaryGraphClass_chordalBipartite :
    IsHereditaryGraphClass (fun ⦃_⦄ G ↦ G.IsChordalBipartite) := by
  rw [isHereditaryGraphClass_def, isGraphClass_def]
  exact ⟨fun _ _ _ _ e hG ↦ e.isChordalBipartite_iff.mp hG, fun _ _ s hG ↦ hG.induce s⟩

/-- For any graph `F`, the class of `F`-free chordal bipartite simple graphs is hereditary. -/
theorem isHereditaryGraphClass_chordalBipartite_isInducedSubgraphFree {W : Type*}
    (F : SimpleGraph W) :
    IsHereditaryGraphClass (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree F) :=
  isHereditaryGraphClass_chordalBipartite.inter (isHereditaryGraphClass_isInducedSubgraphFree F)

/-- For every `d : ℕ`, the class of `d`-degenerate simple graphs is closed under isomorphism. -/
theorem isGraphClass_isDegenerate (d : ℕ) :
    IsGraphClass (fun ⦃_⦄ G ↦ G.IsDegenerate d) :=
  (isGraphClass_def _).mpr fun _ _ _ _ e hG ↦ e.isDegenerate_iff.mp hG

/-- For every `d : ℕ`, the class of `d`-subgraph-degenerate simple graphs is hereditary. -/
theorem isHereditaryGraphClass_isSubgraphDegenerate (d : ℕ) :
    IsHereditaryGraphClass (fun ⦃_⦄ G ↦ G.IsSubgraphDegenerate d) := by
  rw [isHereditaryGraphClass_def, isGraphClass_def]
  exact ⟨fun _ _ _ _ e hG ↦ e.isSubgraphDegenerate_iff.mp hG, fun _ _ s hG ↦ hG.induce s⟩

/-- The class of acyclic simple graphs (forests) is hereditary. -/
theorem isHereditaryGraphClass_acyclicClass :
    IsHereditaryGraphClass (fun ⦃_⦄ G ↦ G.IsAcyclic) := by
  have h : (fun ⦃V : Type⦄ (G : SimpleGraph V) ↦ G.IsAcyclic) =
      (fun ⦃V : Type⦄ (G : SimpleGraph V) ↦ G.IsSubgraphDegenerate 1) := by
    ext V G
    exact isSubgraphDegenerate_one_iff_isAcyclic.symm
  rw [h]
  exact isHereditaryGraphClass_isSubgraphDegenerate 1

private noncomputable def encodeBoundedFinset {n d : ℕ} (S : Finset (Fin n))
    (t : Fin d) : Option (Fin n) :=
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  if ht : t.val < Fintype.card S then some (e.symm ⟨t.val, ht⟩).val else none

private lemma mem_iff_exists_encodeBoundedFinset_eq_some {n d : ℕ} (S : Finset (Fin n))
    (hS : S.card ≤ d) (j : Fin n) :
    j ∈ S ↔ ∃ t : Fin d, encodeBoundedFinset S t = some j := by
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  have hcard : Fintype.card S ≤ d := by simpa using hS
  constructor
  · intro hj
    let k := e ⟨j, hj⟩
    refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hcard⟩, ?_⟩
    have hk : k.val < Fintype.card S := k.isLt
    simp only [encodeBoundedFinset, hk, ↓reduceDIte]
    exact congrArg some (congrArg Subtype.val (e.symm_apply_apply ⟨j, hj⟩))
  · rintro ⟨t, ht_eq⟩
    simp only [encodeBoundedFinset] at ht_eq
    split_ifs at ht_eq with ht
    · obtain ⟨rfl⟩ := Option.some.inj ht_eq
      exact ((Fintype.equivFin S).symm ⟨t.val, ht⟩).property

private lemma exists_fin_degeneracyOrdering {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsDegenerate d) :
    ∃ ord : Fin n ≃ Fin n, G.IsDegeneracyOrdering d ord := by
  rw [isDegenerate_iff] at hG
  obtain ⟨ord₀, hord₀⟩ := hG
  let c : Fin n ≃ Fin (Nat.card (Fin n)) := finCongr (Nat.card_fin n).symm
  refine ⟨c.trans ord₀, isDegeneracyOrdering_iff.mpr fun i ↦ ?_⟩
  have hi := isDegeneracyOrdering_iff.mp hord₀ (c i)
  have hset : ({j : Fin n | j < i ∧ G.Adj (ord₀ (c j)) (ord₀ (c i))} : Set (Fin n)).ncard =
      ({j' : Fin (Nat.card (Fin n)) | j' < c i ∧ G.Adj (ord₀ j') (ord₀ (c i))} :
        Set _).ncard := by
    rw [← Set.ncard_image_of_injective _ c.injective]
    congr 1
    ext j'
    refine ⟨?_, fun ⟨hlt, hadj⟩ ↦ ⟨c.symm j', ⟨?_, ?_⟩, c.apply_symm_apply j'⟩⟩
    · rintro ⟨j, ⟨hlt, hadj⟩, rfl⟩
      exact ⟨hlt, hadj⟩
    · exact Fin.lt_def.mpr (Fin.lt_def.mp hlt)
    · rwa [c.apply_symm_apply]
  exact hset.trans_le hi

private lemma eq_of_earlierNeighborFinset_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (ord : Fin n ≃ Fin n)
    (heq : ∀ i : Fin n, G₁.earlierNeighborFinset ord i = G₂.earlierNeighborFinset ord i) :
    G₁ = G₂ := by
  ext u v
  let a := ord.symm u
  let b := ord.symm v
  have ha : ord a = u := ord.apply_symm_apply u
  have hb : ord b = v := ord.apply_symm_apply v
  rcases lt_trichotomy a b with hab | hab | hba
  · have hmem : a ∈ G₁.earlierNeighborFinset ord b ↔ a ∈ G₂.earlierNeighborFinset ord b := by
      rw [heq b]
    simpa [mem_earlierNeighborFinset, hab, ha, hb] using hmem
  · have huv : u = v := by rw [← ha, ← hb, hab]
    subst huv
    simp
  · have hmem : b ∈ G₁.earlierNeighborFinset ord a ↔ b ∈ G₂.earlierNeighborFinset ord a := by
      rw [heq a]
    rw [G₁.adj_comm, G₂.adj_comm]
    simpa [mem_earlierNeighborFinset, hba, ha, hb] using hmem

/-- For every `d : ℕ`, the class of `d`-degenerate simple graphs has at most factorial speed of
growth: on `Fin n`, each `d`-degenerate graph is uniquely determined by a `d`-degeneracy ordering
`Fin n → Fin n` together with at most `d` earlier neighbors in `Option (Fin n)` per vertex. -/
theorem hasAtMostFactorialSpeed_isDegenerate (d : ℕ) :
    HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsDegenerate d) := by
  classical
  refine hasAtMostFactorialSpeed_of_injective_encoding.{0} 2 (d + 1) fun n hn ↦ ?_
  let X : GraphClass := fun ⦃_⦄ G ↦ G.IsDegenerate d
  let α := (Fin n → Fin n) × (Fin n → Fin d → Option (Fin n))
  let pickOrd (G : labeledGraphsInClass X n) : Fin n ≃ Fin n :=
    (exists_fin_degeneracyOrdering (mem_labeledGraphsInClass.mp G.property)).choose
  have hpick (G : labeledGraphsInClass X n) :
      ∀ i : Fin n, (G.val.earlierNeighborFinset (pickOrd G) i).card ≤ d :=
    isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp
      (exists_fin_degeneracyOrdering (mem_labeledGraphsInClass.mp G.property)).choose_spec
  let enc : labeledGraphsInClass X n → α := fun G ↦
    (⇑(pickOrd G), fun i ↦ encodeBoundedFinset (G.val.earlierNeighborFinset (pickOrd G) i))
  have henc_inj : Function.Injective enc := by
    intro G₁ G₂ hEq
    have hord_fun : (⇑(pickOrd G₁) : Fin n → Fin n) = ⇑(pickOrd G₂) := congrArg Prod.fst hEq
    have hord : pickOrd G₁ = pickOrd G₂ := Equiv.ext (congrFun hord_fun)
    have hcode : ∀ (i : Fin n) (t : Fin d),
        encodeBoundedFinset (G₁.val.earlierNeighborFinset (pickOrd G₁) i) t =
          encodeBoundedFinset (G₂.val.earlierNeighborFinset (pickOrd G₂) i) t :=
      fun i t ↦ congrFun (congrFun (congrArg Prod.snd hEq) i) t
    refine Subtype.ext (eq_of_earlierNeighborFinset_eq (pickOrd G₁) fun i ↦ ?_)
    ext j
    have hj₂ : j ∈ G₂.val.earlierNeighborFinset (pickOrd G₁) i ↔
        j ∈ G₂.val.earlierNeighborFinset (pickOrd G₂) i := by rw [hord]
    rw [hj₂, mem_iff_exists_encodeBoundedFinset_eq_some _ (hpick G₁ i),
      mem_iff_exists_encodeBoundedFinset_eq_some _ (hpick G₂ i)]
    exact exists_congr fun t ↦ by rw [hcode i t]
  have hcard : Nat.card α ≤ (2 * n) ^ ((d + 1) * n) := by
    have hcard_eq : Nat.card α = n ^ n * (n + 1) ^ (d * n) := by
      rw [Nat.card_eq_fintype_card]
      simp [α, ← Nat.pow_mul, Nat.mul_comm d n]
    rw [hcard_eq]
    calc n ^ n * (n + 1) ^ (d * n)
        ≤ (2 * n) ^ n * (2 * n) ^ (d * n) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n)
            (Nat.pow_le_pow_left (by omega) (d * n))
      _ = (2 * n) ^ (n + d * n) := (Nat.pow_add (2 * n) n (d * n)).symm
      _ = (2 * n) ^ ((d + 1) * n) := by rw [show n + d * n = (d + 1) * n by ring]
  exact ⟨α, inferInstance, enc, henc_inj, hcard⟩

/-- For every `d : ℕ`, the hereditary class of `d`-subgraph-degenerate simple graphs has at most
factorial speed of growth. -/
theorem hasAtMostFactorialSpeed_isSubgraphDegenerate (d : ℕ) :
    HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsSubgraphDegenerate d) := by
  have hspeed : ∀ n : ℕ,
      classSpeed (fun ⦃_⦄ G ↦ G.IsSubgraphDegenerate d) n =
        classSpeed (fun ⦃_⦄ G ↦ G.IsDegenerate d) n := fun n ↦ by
    simp only [classSpeed_def, labeledGraphsInClass_def, isSubgraphDegenerate_iff_isDegenerate]
  rw [hasAtMostFactorialSpeed_iff_exists_nat_pow_bound]
  obtain ⟨C, hC, hbound⟩ := (hasAtMostFactorialSpeed_iff_exists_nat_pow_bound _).mp
    (hasAtMostFactorialSpeed_isDegenerate d)
  exact ⟨C, hC, fun n hn ↦ (hspeed n).trans_le (hbound n hn)⟩

/-- The hereditary class of acyclic simple graphs (forests) has at most factorial speed of
growth. -/
theorem hasAtMostFactorialSpeed_acyclicClass :
    HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsAcyclic) :=
  (hasAtMostFactorialSpeed_isSubgraphDegenerate 1).mono fun _ _ hG ↦ hG.isSubgraphDegenerate_one

/-- The hereditary class of `C₄`-free chordal bipartite simple graphs coincides with the class of
forests and therefore has at most factorial speed of growth under standard Lean axioms. -/
theorem hasAtMostFactorialSpeed_cycleFourFreeChordalBipartite :
    HasAtMostFactorialSpeed
      (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree (cycleGraph 4)) :=
  hasAtMostFactorialSpeed_acyclicClass.mono fun _ _ hG ↦
    isAcyclic_iff_isChordalBipartite_and_cycleGraph_four_free.mpr hG

end DegenerateAndAcyclicSpeed

/-! ### 2. Speed of Forest-Free Chordal Bipartite Graphs -/

section ForestFreeChordalBipartite

open PaperLib.SimpleGraph

private noncomputable def encodeBoundedFinsetGen {α : Type*} {d : ℕ}
    (S : Finset α) (t : Fin d) : Option α :=
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  if ht : t.val < Fintype.card S then some (e.symm ⟨t.val, ht⟩).val else none

private lemma mem_iff_exists_encodeBoundedFinsetGen_eq_some {α : Type*} {d : ℕ}
    (S : Finset α) (hS : S.card ≤ d) (x : α) :
    x ∈ S ↔ ∃ t : Fin d, encodeBoundedFinsetGen S t = some x := by
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  have hcard : Fintype.card S ≤ d := by simpa using hS
  constructor
  · intro hx
    let k := e ⟨x, hx⟩
    refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hcard⟩, ?_⟩
    have hk : k.val < Fintype.card S := k.isLt
    simp only [encodeBoundedFinsetGen, hk, ↓reduceDIte]
    exact congrArg some (congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩))
  · rintro ⟨t, ht_eq⟩
    simp only [encodeBoundedFinsetGen] at ht_eq
    split_ifs at ht_eq with ht
    · obtain ⟨rfl⟩ := Option.some.inj ht_eq
      exact ((Fintype.equivFin S).symm ⟨t.val, ht⟩).property

private structure GammaFreeRep (N B : ℕ) (G : SimpleGraph (Fin N)) where
  S : Set (Fin N)
  U : Set (Fin N)
  hbip : G.IsBipartiteWith S U
  hcov : S ∪ U = Set.univ
  m : ℕ
  n : ℕ
  eR : Fin m ≃ S
  eC : Fin n ≃ U
  M : Fin m → Fin n → Bool
  hM : ∀ i j, M i j = true ↔ G.Adj (eR i).val (eC j).val
  hnoΓ : ¬ HasGammaSubmatrix M
  hmn : m + n = N
  hcard : ∀ [DecidablePred fun p : Fin m × Fin n ↦ IsFreeGammaEntry M p.1 p.2],
    (Finset.univ.filter fun p : Fin m × Fin n ↦ IsFreeGammaEntry M p.1 p.2).card ≤ B

private noncomputable def GammaFreeRep.sideRank {N B : ℕ} {G : SimpleGraph (Fin N)}
    (R : GammaFreeRep N B G) (v : Fin N) : Bool × Fin N := by
  classical
  exact if hv : v ∈ R.S then
    (false, ⟨(R.eR.symm ⟨v, hv⟩).val, by have := R.hmn; omega⟩)
  else
    have hvU : v ∈ R.U := by
      have : v ∈ R.S ∪ R.U := by rw [R.hcov]; trivial
      exact this.resolve_left hv
    (true, ⟨(R.eC.symm ⟨v, hvU⟩).val, by have := R.hmn; omega⟩)

private noncomputable def GammaFreeRep.freeSet {N B : ℕ} {G : SimpleGraph (Fin N)}
    (R : GammaFreeRep N B G) : Finset (Fin N × Fin N) := by
  classical
  exact (Finset.univ.filter fun p : Fin R.m × Fin R.n ↦ IsFreeGammaEntry R.M p.1 p.2).image
    fun p ↦ (⟨p.1.val, by have := R.hmn; omega⟩, ⟨p.2.val, by have := R.hmn; omega⟩)

private lemma GammaFreeRep.card_freeSet_le {N B : ℕ} {G : SimpleGraph (Fin N)}
    (R : GammaFreeRep N B G) : R.freeSet.card ≤ B := by
  classical
  simpa only [GammaFreeRep.freeSet] using Finset.card_image_le.trans R.hcard

private lemma GammaFreeRep.mem_freeSet_iff {N B : ℕ} {G : SimpleGraph (Fin N)}
    (R : GammaFreeRep N B G) (i : Fin R.m) (j : Fin R.n) :
    (⟨i.val, by have := R.hmn; omega⟩, ⟨j.val, by have := R.hmn; omega⟩) ∈ R.freeSet ↔
      IsFreeGammaEntry R.M i j := by
  classical
  simp only [GammaFreeRep.freeSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i', j'⟩, hf, hpeq⟩
    have hi : i' = i := Fin.ext (congrArg (fun x : Fin N ↦ x.val) (congrArg Prod.fst hpeq))
    have hj : j' = j := Fin.ext (congrArg (fun x : Fin N ↦ x.val) (congrArg Prod.snd hpeq))
    subst hi; subst hj; exact hf
  · intro hf
    exact ⟨(i, j), hf, rfl⟩

private lemma eq_of_gammaFreeRep_eq {N B : ℕ} {G₁ G₂ : SimpleGraph (Fin N)}
    (R₁ : GammaFreeRep N B G₁) (R₂ : GammaFreeRep N B G₂)
    (hside : R₁.sideRank = R₂.sideRank)
    (hfree : encodeBoundedFinsetGen (d := B) R₁.freeSet =
      encodeBoundedFinsetGen (d := B) R₂.freeSet) :
    G₁ = G₂ := by
  classical
  have hS_eq : R₁.S = R₂.S := by
    ext v
    have hv := congrArg Prod.fst (congrFun hside v)
    simp only [GammaFreeRep.sideRank] at hv
    by_cases h1 : v ∈ R₁.S <;> by_cases h2 : v ∈ R₂.S <;> simp [h1, h2] at hv ⊢
  have hU_eq : R₁.U = R₂.U := by
    ext v
    constructor
    · intro hv
      have hnotS₁ : v ∉ R₁.S := Set.disjoint_right.mp R₁.hbip.disjoint hv
      have hnotS₂ : v ∉ R₂.S := hS_eq ▸ hnotS₁
      have hcovv : v ∈ R₂.S ∪ R₂.U := by rw [R₂.hcov]; trivial
      exact hcovv.resolve_left hnotS₂
    · intro hv
      have hnotS₂ : v ∉ R₂.S := Set.disjoint_right.mp R₂.hbip.disjoint hv
      have hnotS₁ : v ∉ R₁.S := hS_eq.symm ▸ hnotS₂
      have hcovv : v ∈ R₁.S ∪ R₁.U := by rw [R₁.hcov]; trivial
      exact hcovv.resolve_left hnotS₁
  have hm_eq : R₁.m = R₂.m := by
    have c1 : Fintype.card R₁.S = R₁.m := by simpa using Fintype.card_congr R₁.eR.symm
    have c2 : Fintype.card R₂.S = R₂.m := by simpa using Fintype.card_congr R₂.eR.symm
    rw [← c1, ← c2, hS_eq]
  have hn_eq : R₁.n = R₂.n := by have h1 := R₁.hmn; have h2 := R₂.hmn; omega
  let M₂' : Fin R₁.m → Fin R₁.n → Bool := fun i j ↦ R₂.M (i.cast hm_eq) (j.cast hn_eq)
  have hnoΓ₂' : ¬ HasGammaSubmatrix M₂' := by
    intro hΓ
    obtain ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩ := hasGammaSubmatrix_iff.mp hΓ
    exact R₂.hnoΓ (hasGammaSubmatrix_iff.mpr
      ⟨i₁.cast hm_eq, i₂.cast hm_eq, j₁.cast hn_eq, j₂.cast hn_eq, hi, hj, h11, h12, h21, h22⟩)
  have hfree_eq : ∀ i j, IsFreeGammaEntry R₁.M i j ↔ IsFreeGammaEntry M₂' i j := by
    intro i j
    let q : Fin N × Fin N := (⟨i.val, by have := R₁.hmn; omega⟩, ⟨j.val, by have := R₁.hmn; omega⟩)
    have hmem_iff : q ∈ R₁.freeSet ↔ q ∈ R₂.freeSet := by
      rw [mem_iff_exists_encodeBoundedFinsetGen_eq_some R₁.freeSet R₁.card_freeSet_le q,
          mem_iff_exists_encodeBoundedFinsetGen_eq_some R₂.freeSet R₂.card_freeSet_le q]
      exact exists_congr fun t ↦ by rw [congrFun hfree t]
    have hcast_iff : IsFreeGammaEntry M₂' i j ↔
        IsFreeGammaEntry R₂.M (i.cast hm_eq) (j.cast hn_eq) := by
      rw [isFreeGammaEntry_iff, isFreeGammaEntry_iff, isForcedGammaEntry_iff,
        isForcedGammaEntry_iff]
      constructor
      · rintro ⟨htrue, hnf⟩
        refine ⟨htrue, fun ⟨i', j', hi', hj', h11, h12, h21⟩ ↦
          hnf ⟨i'.cast hm_eq.symm, j'.cast hn_eq.symm, hi', hj',
            by simpa [M₂'] using h11, by simpa [M₂'] using h12, by simpa [M₂'] using h21⟩⟩
      · rintro ⟨htrue, hnf⟩
        refine ⟨htrue, fun ⟨i', j', hi', hj', h11, h12, h21⟩ ↦
          hnf ⟨i'.cast hm_eq, j'.cast hn_eq, hi', hj', h11, h12, h21⟩⟩
    exact (R₁.mem_freeSet_iff i j).symm.trans
      (hmem_iff.trans ((R₂.mem_freeSet_iff (i.cast hm_eq) (j.cast hn_eq)).trans hcast_iff.symm))
  have hM_eq : R₁.M = M₂' := eq_of_isFreeGammaEntry_iff R₁.hnoΓ hnoΓ₂' hfree_eq
  have heR_eq : ∀ i : Fin R₁.m, (R₁.eR i).val = (R₂.eR (i.cast hm_eq)).val := by
    intro i
    let v : Fin N := (R₁.eR i).val
    have hv1 : v ∈ R₁.S := (R₁.eR i).property
    have hv2 : v ∈ R₂.S := hS_eq ▸ hv1
    have hpair := congrArg Prod.snd (congrFun hside v)
    simp only [GammaFreeRep.sideRank, hv1, hv2, ↓reduceDIte] at hpair
    have hval : (R₁.eR.symm ⟨v, hv1⟩).val = (R₂.eR.symm ⟨v, hv2⟩).val := congrArg Fin.val hpair
    rw [R₁.eR.symm_apply_apply i] at hval
    have hsym2 : R₂.eR.symm ⟨v, hv2⟩ = i.cast hm_eq := Fin.ext hval.symm
    have hback := congrArg Subtype.val (R₂.eR.apply_symm_apply ⟨v, hv2⟩)
    rw [hsym2] at hback
    exact hback.symm
  have heC_eq : ∀ j : Fin R₁.n, (R₁.eC j).val = (R₂.eC (j.cast hn_eq)).val := by
    intro j
    let v : Fin N := (R₁.eC j).val
    have hv1 : v ∈ R₁.U := (R₁.eC j).property
    have hv2 : v ∈ R₂.U := hU_eq ▸ hv1
    have hnotS₁ : v ∉ R₁.S := Set.disjoint_right.mp R₁.hbip.disjoint hv1
    have hnotS₂ : v ∉ R₂.S := Set.disjoint_right.mp R₂.hbip.disjoint hv2
    have hpair := congrArg Prod.snd (congrFun hside v)
    simp only [GammaFreeRep.sideRank, hnotS₁, hnotS₂, ↓reduceDIte] at hpair
    have hval : (R₁.eC.symm ⟨v, hv1⟩).val = (R₂.eC.symm ⟨v, hv2⟩).val := congrArg Fin.val hpair
    rw [R₁.eC.symm_apply_apply j] at hval
    have hsym2 : R₂.eC.symm ⟨v, hv2⟩ = j.cast hn_eq := Fin.ext hval.symm
    have hback := congrArg Subtype.val (R₂.eC.apply_symm_apply ⟨v, hv2⟩)
    rw [hsym2] at hback
    exact hback.symm
  ext u v
  have hu : u ∈ R₁.S ∪ R₁.U := by rw [R₁.hcov]; trivial
  have hv : v ∈ R₁.S ∪ R₁.U := by rw [R₁.hcov]; trivial
  rcases hu with huS | huU <;> rcases hv with hvS | hvU
  · refine iff_of_false (fun h ↦ ?_) (fun h ↦ ?_)
    · exact Set.disjoint_left.mp R₁.hbip.disjoint hvS (R₁.hbip.mem_of_mem_adj huS h)
    · exact Set.disjoint_left.mp R₂.hbip.disjoint (hS_eq ▸ hvS)
        (R₂.hbip.mem_of_mem_adj (hS_eq ▸ huS) h)
  · let i := R₁.eR.symm ⟨u, huS⟩
    let j := R₁.eC.symm ⟨v, hvU⟩
    have hui : (R₁.eR i).val = u := congrArg Subtype.val (R₁.eR.apply_symm_apply ⟨u, huS⟩)
    have hvj : (R₁.eC j).val = v := congrArg Subtype.val (R₁.eC.apply_symm_apply ⟨v, hvU⟩)
    rw [← hui, ← hvj, ← R₁.hM i j, hM_eq, heR_eq i, heC_eq j]
    exact R₂.hM (i.cast hm_eq) (j.cast hn_eq)
  · let j := R₁.eC.symm ⟨u, huU⟩
    let i := R₁.eR.symm ⟨v, hvS⟩
    have huj : (R₁.eC j).val = u := congrArg Subtype.val (R₁.eC.apply_symm_apply ⟨u, huU⟩)
    have hvi : (R₁.eR i).val = v := congrArg Subtype.val (R₁.eR.apply_symm_apply ⟨v, hvS⟩)
    rw [G₁.adj_comm, G₂.adj_comm, ← hvi, ← huj, ← R₁.hM i j, hM_eq, heR_eq i, heC_eq j]
    exact R₂.hM (i.cast hm_eq) (j.cast hn_eq)
  · refine iff_of_false (fun h ↦ ?_) (fun h ↦ ?_)
    · exact Set.disjoint_left.mp R₁.hbip.disjoint (R₁.hbip.symm.mem_of_mem_adj huU h) hvU
    · exact Set.disjoint_left.mp R₂.hbip.disjoint
        (R₂.hbip.symm.mem_of_mem_adj (hU_eq ▸ huU) h) (hU_eq ▸ hvU)

private lemma exists_gammaFreeRep_of_isTree_free {N k : ℕ} (hk : 1 ≤ k)
    (T : SimpleGraph (Fin k)) (hT : T.IsTree) {G : SimpleGraph (Fin N)}
    (hcb : G.IsChordalBipartite) (hfree : G.IsInducedSubgraphFree T) :
    Nonempty (GammaFreeRep N (2 * k ^ 2 * N) G) := by
  classical
  obtain ⟨S, U, hbip, hcov, m, n, eR, eC, M, hM, hnoΓ⟩ :=
    isChordalBipartite_iff_exists_not_hasGammaSubmatrix.mp hcb
  have hmn : m + n = N := by
    have hcardS : Fintype.card S = m := by simpa using Fintype.card_congr eR.symm
    have hcardU : Fintype.card U = n := by simpa using Fintype.card_congr eC.symm
    have htot : Fintype.card (S ⊕ U) = Fintype.card (Fin N) := by
      refine Fintype.card_congr (Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) ⟨?_, ?_⟩)
      · intro x y hxy
        cases x with
        | inl x =>
            cases y with
            | inl y => exact congrArg Sum.inl (Subtype.ext hxy)
            | inr y =>
                have hval : x.val = y.val := hxy
                exact absurd (Set.disjoint_left.mp hbip.disjoint x.property (hval ▸ y.property)) id
        | inr x =>
            cases y with
            | inl y =>
                have hval : y.val = x.val := hxy.symm
                exact absurd (Set.disjoint_left.mp hbip.disjoint y.property (hval ▸ x.property)) id
            | inr y => exact congrArg Sum.inr (Subtype.ext hxy)
      · intro v
        have hv : v ∈ S ∪ U := by rw [hcov]; trivial
        rcases hv with hS | hU
        · exact ⟨.inl ⟨v, hS⟩, rfl⟩
        · exact ⟨.inr ⟨v, hU⟩, rfl⟩
    simp only [Fintype.card_sum, Fintype.card_fin, hcardS, hcardU] at htot
    exact htot
  refine ⟨⟨S, U, hbip, hcov, m, n, eR, eC, M, hM, hnoΓ, hmn, ?_⟩⟩
  intro _
  rw [← hmn]
  exact card_isFreeGammaEntry_le_of_isTree_free hbip eR eC hM hnoΓ hk T hT hfree

private lemma hasAtMostFactorialSpeed_treeFreeChordalBipartite {k : ℕ} (hk : 1 ≤ k)
    (T : SimpleGraph (Fin k)) (hT : T.IsTree) :
    HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree T) := by
  classical
  let X : GraphClass := fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree T
  refine hasAtMostFactorialSpeed_of_injective_encoding.{0} 2 (4 * k ^ 2 + 1) fun N hN ↦ ?_
  let Code := (Fin N → Bool × Fin N) × (Fin (2 * k ^ 2 * N) → Option (Fin N × Fin N))
  let rep (G : labeledGraphsInClass X N) : GammaFreeRep N (2 * k ^ 2 * N) G.val :=
    Classical.choice (exists_gammaFreeRep_of_isTree_free hk T hT
      (mem_labeledGraphsInClass.mp G.property).1 (mem_labeledGraphsInClass.mp G.property).2)
  let enc (G : labeledGraphsInClass X N) : Code :=
    ((rep G).sideRank, encodeBoundedFinsetGen (d := 2 * k ^ 2 * N) (rep G).freeSet)
  have henc_inj : Function.Injective enc := fun G₁ G₂ hEq ↦
    Subtype.ext (eq_of_gammaFreeRep_eq (rep G₁) (rep G₂)
      (congrArg Prod.fst hEq) (congrArg Prod.snd hEq))
  have hcard : Nat.card Code ≤ (2 * N) ^ ((4 * k ^ 2 + 1) * N) := by
    have hcard_eq : Nat.card Code = (2 * N) ^ N * (N * N + 1) ^ (2 * k ^ 2 * N) := by
      rw [Nat.card_eq_fintype_card]
      simp [Code]
    rw [hcard_eq]
    have hsq : N * N + 1 ≤ (2 * N) ^ 2 := by nlinarith
    calc (2 * N) ^ N * (N * N + 1) ^ (2 * k ^ 2 * N)
        ≤ (2 * N) ^ N * ((2 * N) ^ 2) ^ (2 * k ^ 2 * N) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsq _)
      _ = (2 * N) ^ N * (2 * N) ^ (2 * (2 * k ^ 2 * N)) := by rw [← Nat.pow_mul]
      _ = (2 * N) ^ (N + 2 * (2 * k ^ 2 * N)) := (Nat.pow_add _ _ _).symm
      _ = (2 * N) ^ ((4 * k ^ 2 + 1) * N) := by congr 1; ring
  exact ⟨Code, inferInstance, enc, henc_inj, hcard⟩

/-- For every finite acyclic graph (forest) `F`, the hereditary class of `F`-free chordal
bipartite graphs has at most factorial speed of growth (Lozin and Zamaraev, *Journal of Graph
Theory* 78 (2015), 207–218, Theorem 3). -/
theorem hasAtMostFactorialSpeed_forestFreeChordalBipartite {W : Type*} [Finite W]
    (F : SimpleGraph W) (hF : F.IsAcyclic) :
    HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree F) := by
  obtain ⟨k, hk, T, hT, ⟨hEmb⟩⟩ := exists_isTree_embedding_of_isAcyclic F hF
  refine (hasAtMostFactorialSpeed_treeFreeChordalBipartite hk T hT).mono fun _ G ⟨hcb, hfree⟩ ↦ ?_
  refine ⟨hcb, (isInducedSubgraphFree_iff G T).mpr ⟨fun f ↦ ?_⟩⟩
  exact ((isInducedSubgraphFree_iff G F).mp hfree).false (f.comp hEmb)

/-- For every `k : ℕ`, the hereditary class of `P_k`-free chordal bipartite graphs has at most
factorial speed of growth. -/
theorem hasAtMostFactorialSpeed_pathFreeChordalBipartite (k : ℕ) :
    HasAtMostFactorialSpeed
      (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree (pathGraph k)) :=
  hasAtMostFactorialSpeed_forestFreeChordalBipartite (pathGraph k) (isAcyclic_pathGraph k)

/-- Every graph class contained in the class of `F`-free chordal bipartite graphs for some finite
forest `F` has at most factorial speed of growth. -/
theorem hasAtMostFactorialSpeed_of_subset_forestFreeChordalBipartite {X : GraphClass} {W : Type*}
    [Finite W] (F : SimpleGraph W) (hF : F.IsAcyclic)
    (hsub : ∀ ⦃V : Type⦄ (G : SimpleGraph V),
      X G → G.IsChordalBipartite ∧ G.IsInducedSubgraphFree F) :
    HasAtMostFactorialSpeed X :=
  (hasAtMostFactorialSpeed_forestFreeChordalBipartite F hF).mono hsub

end ForestFreeChordalBipartite

/-! ### 3. Hypothesis-Sharpness Counterexamples -/

section Sharpness

private lemma sq_lt_two_pow_of_five_le : ∀ t : ℕ, 5 ≤ t → t * t < 2 ^ t := fun t ht ↦ by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc (k + 1) * (k + 1) < 2 * (k * k) := by nlinarith
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private lemma not_hasAtMostFactorialSpeed_of_boolMatrix_injection {X : GraphClass}
    (hinj : ∀ k : ℕ, ∃ f : (Fin k → Fin k → Bool) → labeledGraphsInClass X (2 * k),
      Function.Injective f) :
    ¬ HasAtMostFactorialSpeed X := by
  rw [hasAtMostFactorialSpeed_iff_exists_nat_pow_bound]
  rintro ⟨C, _, hbound⟩
  let m : ℕ := 4 * C + 5
  let k : ℕ := 2 ^ m
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (by positivity)
  obtain ⟨f, hf⟩ := hinj k
  have hlow : 2 ^ (k * k) ≤ classSpeed X (2 * k) := by
    rw [classSpeed_eq_natCard]
    have : Finite (labeledGraphsInClass X (2 * k)) :=
      (finite_labeledGraphsInClass X (2 * k)).to_subtype
    simpa [Nat.card_fun, Nat.card_fin, Nat.pow_mul, Nat.mul_comm] using
      Nat.card_le_card_of_injective f hf
  have hbase : C * (2 * k) ≤ 2 ^ (2 * C + m) :=
    (show C * (2 * k) = (2 * C) * 2 ^ m by ring).trans_le <|
      (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := 2 * C)).le).trans_eq
        (Nat.pow_add 2 (2 * C) m).symm
  have hexp_lt : (2 * C + m) * (C * (2 * k)) < k * k :=
    (show (2 * C + m) * (C * (2 * k)) = (2 * C + m) * (2 * C) * k by ring).trans_lt <|
      Nat.mul_lt_mul_of_pos_right
        (lt_trans (by dsimp [m]; nlinarith) (sq_lt_two_pow_of_five_le m (by omega))) hk_pos
  have hstrict : (C * (2 * k)) ^ (C * (2 * k)) < 2 ^ (k * k) :=
    (Nat.pow_le_pow_left hbase _).trans_lt <|
      (Nat.pow_mul 2 _ _).symm.trans_lt (Nat.pow_lt_pow_right (by omega) hexp_lt)
  exact not_lt_of_ge (hlow.trans (hbound (2 * k) (by omega))) hstrict

/-- The triangle `cycleGraph 3` is not acyclic. -/
theorem not_isAcyclic_cycleGraph_three : ¬ (cycleGraph 3).IsAcyclic := by
  intro h
  exact isAcyclic_iff_free_cycleGraph.mp h 3 le_rfl (IsContained.refl (cycleGraph 3))

/-- Every bipartite simple graph is `C₃`-free as an induced subgraph. -/
theorem IsBipartite.isInducedSubgraphFree_cycleGraph_three {V : Type*} {G : SimpleGraph V}
    (hG : G.IsBipartite) : G.IsInducedSubgraphFree (cycleGraph 3) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨c⟩ := hG
  have h01 : c (f 0) ≠ c (f 1) := c.valid (f.map_adj_iff.mpr (by decide))
  have h12 : c (f 1) ≠ c (f 2) := c.valid (f.map_adj_iff.mpr (by decide))
  have h02 : c (f 0) ≠ c (f 2) := c.valid (f.map_adj_iff.mpr (by decide))
  omega

private def bipMatrixGraph {k : ℕ} (M : Fin k → Fin k → Bool) : SimpleGraph (Fin (2 * k)) where
  Adj u v :=
    (∃ (hu : u.val < k) (hv : k ≤ v.val), M ⟨u.val, hu⟩ ⟨v.val - k, by omega⟩ = true) ∨
    (∃ (hv : v.val < k) (hu : k ≤ u.val), M ⟨v.val, hv⟩ ⟨u.val - k, by omega⟩ = true)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩

private lemma bipMatrixGraph_adj_iff {k : ℕ} (M : Fin k → Fin k → Bool) (i j : Fin k) :
    (bipMatrixGraph M).Adj ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ ↔ M i j = true := by
  simp only [bipMatrixGraph]
  refine ⟨?_, fun h ↦
    Or.inl ⟨i.isLt, Nat.le_add_right k j.val, by simpa [Nat.add_sub_cancel_left] using h⟩⟩
  rintro (⟨_, _, h⟩ | ⟨hlt, _, _⟩)
  · simpa [Nat.add_sub_cancel_left] using h
  · omega

private lemma isBipartite_bipMatrixGraph {k : ℕ} (M : Fin k → Fin k → Bool) :
    (bipMatrixGraph M).IsBipartite := by
  refine ⟨Coloring.mk (fun u : Fin (2 * k) ↦ if u.val < k then (0 : Fin 2) else 1) ?_⟩
  intro u v hadj
  rcases hadj with ⟨hu, hv, _⟩ | ⟨hv, hu, _⟩
  · simp [hu, Nat.not_lt.mpr hv]
  · simp [hv, Nat.not_lt.mpr hu]

/-- The hereditary class of bipartite simple graphs does not have at most factorial speed of
growth: on `Fin (2 * k)`, arbitrary `k × k` biadjacency matrices yield `2 ^ (k ^ 2)` distinct
labeled bipartite graphs. -/
theorem not_hasAtMostFactorialSpeed_bipartiteClass :
    ¬ HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsBipartite) := by
  refine not_hasAtMostFactorialSpeed_of_boolMatrix_injection fun k ↦ ?_
  refine ⟨fun M ↦ ⟨bipMatrixGraph M, isBipartite_bipMatrixGraph M⟩, fun M₁ M₂ hM ↦ ?_⟩
  ext i j
  have hg : bipMatrixGraph M₁ = bipMatrixGraph M₂ := congrArg Subtype.val hM
  have hadj : (bipMatrixGraph M₁).Adj ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ ↔
      (bipMatrixGraph M₂).Adj ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ := by rw [hg]
  exact Bool.eq_iff_iff.mpr
    ((bipMatrixGraph_adj_iff M₁ i j).symm.trans (hadj.trans (bipMatrixGraph_adj_iff M₂ i j)))

/-- Even within bipartite graphs, forbidding the cyclic graph `cycleGraph 3` fails to yield
at-most-factorial speed. -/
theorem not_hasAtMostFactorialSpeed_cycleThreeFreeBipartite :
    ¬ HasAtMostFactorialSpeed
      (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree (cycleGraph 3)) := by
  intro h
  exact not_hasAtMostFactorialSpeed_bipartiteClass
    (h.mono fun _ _ hG ↦ ⟨hG, hG.isInducedSubgraphFree_cycleGraph_three⟩)

/-- **Sharpness of acyclicity of `F` among bipartite graphs.** There exists a finite non-acyclic
graph `F` (`F = cycleGraph 3`) such that the hereditary class of `F`-free bipartite graphs does
not have at most factorial speed of growth. -/
theorem exists_nonAcyclic_not_hasAtMostFactorialSpeed_bipartiteFree :
    ∃ F : SimpleGraph (Fin 3), ¬ F.IsAcyclic ∧
      ¬ HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree F) :=
  ⟨cycleGraph 3, not_isAcyclic_cycleGraph_three,
    not_hasAtMostFactorialSpeed_cycleThreeFreeBipartite⟩

private def splitMatrixGraph {k : ℕ} (M : Fin k → Fin k → Bool) : SimpleGraph (Fin (2 * k)) where
  Adj u v :=
    (u ≠ v ∧ u.val < k ∧ v.val < k) ∨
    (∃ (hu : u.val < k) (hv : k ≤ v.val), M ⟨u.val, hu⟩ ⟨v.val - k, by omega⟩ = true) ∨
    (∃ (hv : v.val < k) (hu : k ≤ u.val), M ⟨v.val, hv⟩ ⟨u.val - k, by omega⟩ = true)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, hu, hv⟩ | h1 | h2
    · exact Or.inl ⟨hne.symm, hv, hu⟩
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨hne, _, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact hne rfl
    · omega
    · omega⟩

private lemma splitMatrixGraph_adj_iff {k : ℕ} (M : Fin k → Fin k → Bool) (i j : Fin k) :
    (splitMatrixGraph M).Adj ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ ↔ M i j = true := by
  simp only [splitMatrixGraph]
  refine ⟨?_, fun h ↦ Or.inr <| Or.inl
    ⟨i.isLt, Nat.le_add_right k j.val, by simpa [Nat.add_sub_cancel_left] using h⟩⟩
  rintro (⟨_, _, hlt⟩ | ⟨_, _, h⟩ | ⟨hlt, _, _⟩)
  · omega
  · simpa [Nat.add_sub_cancel_left] using h
  · omega

private lemma splitMatrixGraph_lt_or_lt_of_adj {k : ℕ} {M : Fin k → Fin k → Bool}
    {u v : Fin (2 * k)} (h : (splitMatrixGraph M).Adj u v) : u.val < k ∨ v.val < k := by
  rcases h with ⟨_, hu, _⟩ | ⟨hu, _, _⟩ | ⟨hv, _, _⟩
  · exact Or.inl hu
  · exact Or.inl hu
  · exact Or.inr hv

private lemma isInducedSubgraphFree_pathGraph_five_splitMatrixGraph {k : ℕ}
    (M : Fin k → Fin k → Bool) :
    (splitMatrixGraph M).IsInducedSubgraphFree (pathGraph 5) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have h01 : (f 0).val < k ∨ (f 1).val < k :=
    splitMatrixGraph_lt_or_lt_of_adj (f.map_adj_iff.mpr (by decide))
  have h34 : (f 3).val < k ∨ (f 4).val < k :=
    splitMatrixGraph_lt_or_lt_of_adj (f.map_adj_iff.mpr (by decide))
  obtain ⟨a, ha, hfa⟩ : ∃ a : Fin 5, (a = 0 ∨ a = 1) ∧ (f a).val < k :=
    h01.elim (fun h ↦ ⟨0, Or.inl rfl, h⟩) (fun h ↦ ⟨1, Or.inr rfl, h⟩)
  obtain ⟨b, hb, hfb⟩ : ∃ b : Fin 5, (b = 3 ∨ b = 4) ∧ (f b).val < k :=
    h34.elim (fun h ↦ ⟨3, Or.inl rfl, h⟩) (fun h ↦ ⟨4, Or.inr rfl, h⟩)
  have hab_ne : a ≠ b := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  have hadj_ab : (pathGraph 5).Adj a b :=
    f.map_adj_iff.mp (Or.inl ⟨f.injective.ne hab_ne, hfa, hfb⟩)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    exact absurd hadj_ab (by decide)

/-- The hereditary class of `P₅`-free simple graphs does not have at most factorial speed of
growth: every balanced split graph on `Fin (2 * k)` is `P₅`-free, yielding at least `2 ^ (k ^ 2)`
labeled `P₅`-free graphs on `2 * k` vertices. -/
theorem not_hasAtMostFactorialSpeed_pathFiveFreeClass :
    ¬ HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree (pathGraph 5)) := by
  refine not_hasAtMostFactorialSpeed_of_boolMatrix_injection fun k ↦ ?_
  refine ⟨fun M ↦ ⟨splitMatrixGraph M, isInducedSubgraphFree_pathGraph_five_splitMatrixGraph M⟩,
    fun M₁ M₂ hM ↦ ?_⟩
  ext i j
  have hg : splitMatrixGraph M₁ = splitMatrixGraph M₂ := congrArg Subtype.val hM
  have hadj : (splitMatrixGraph M₁).Adj ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ ↔
      (splitMatrixGraph M₂).Adj ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ := by rw [hg]
  exact Bool.eq_iff_iff.mpr
    ((splitMatrixGraph_adj_iff M₁ i j).symm.trans (hadj.trans (splitMatrixGraph_adj_iff M₂ i j)))

/-- **Sharpness of chordal bipartiteness in the Lozin–Zamaraev theorem.** For the `5`-vertex path
forest `F = pathGraph 5`, `F` is acyclic yet the class of `F`-free simple graphs (dropping
`IsChordalBipartite`) does not have at most factorial speed of growth. -/
theorem exists_acyclic_not_hasAtMostFactorialSpeed_free :
    ∃ F : SimpleGraph (Fin 5), F.IsAcyclic ∧
      ¬ HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsInducedSubgraphFree F) :=
  ⟨pathGraph 5, isAcyclic_pathGraph 5, not_hasAtMostFactorialSpeed_pathFiveFreeClass⟩

end Sharpness

end SimpleGraph
