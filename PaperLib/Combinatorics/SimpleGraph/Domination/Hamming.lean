module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic

/-!
# Complement Domination in Regular Graphs and Rodemich's Rook-Domain Bound

Reusable theory of induced subgraph degrees, domination numbers and complement domination in
regular graphs, sphere-covering bounds, exact independence numbers of Hamming and hypercube graphs,
and Rodemich's (1970) rook-domain lower bound on the domination number of uniform Hamming graphs
$H(n, m)$, proved under standard Lean axioms on top of `SimpleGraph.IsDominatingSet` and
`SimpleGraph.uniformHammingGraph`.

## Main definitions

- `PaperLib.SimpleGraph.dominationNumber`: the domination number $\gamma(G)$ of a finite simple
  graph $G$, defined as the minimum cardinality of a finite dominating set.

## Main results

- `PaperLib.SimpleGraph.degree_induce_eq_card_neighborFinset_inter`,
  `PaperLib.SimpleGraph.maxDegree_induce_le_iff`,
  `PaperLib.SimpleGraph.card_neighborFinset_inter_le_maxDegree_induce`: induced subgraph degree and
  maximum-degree characterizations.
- `PaperLib.SimpleGraph.exists_isDominatingSet_card_eq_dominationNumber`,
  `PaperLib.SimpleGraph.dominationNumber_le_of_isDominatingSet`,
  `PaperLib.SimpleGraph.dominationNumber_le_card`,
  `PaperLib.SimpleGraph.one_le_dominationNumber_of_nonempty`,
  `PaperLib.SimpleGraph.isDominatingSet_compl_iff_of_isRegularOfDegree`,
  `PaperLib.SimpleGraph.maxDegree_induce_eq_of_sub_dominationNumber_lt_card`,
  `PaperLib.SimpleGraph.card_le_succ_maxDegree_mul_dominationNumber`,
  `PaperLib.SimpleGraph.card_le_succ_mul_dominationNumber_of_isRegularOfDegree`,
  `PaperLib.SimpleGraph.pow_le_mul_dominationNumber_uniformHammingGraph`,
  `PaperLib.SimpleGraph.div_degree_succ_le_dominationNumber_uniformHammingGraph`: domination-number
  basics, regular complement domination threshold, and sphere-covering bounds.
- `PaperLib.SimpleGraph.indepNum_uniformHammingGraph`,
  `PaperLib.SimpleGraph.indepNum_hypercubeGraph`: exact independence numbers
  $\alpha(H(n, m)) = m^{n - 1}$ and $\alpha(Q_n) = 2^{n - 1}$.
- `PaperLib.SimpleGraph.dominationNumber_uniformHammingGraph_one`,
  `PaperLib.SimpleGraph.dominationNumber_uniformHammingGraph_two`,
  `PaperLib.SimpleGraph.pow_le_pred_mul_dominationNumber_uniformHammingGraph`,
  `PaperLib.SimpleGraph.div_pred_le_dominationNumber_uniformHammingGraph`,
  `PaperLib.SimpleGraph.max_rodemich_sphere_le_dominationNumber_uniformHammingGraph`,
  `PaperLib.SimpleGraph.maxDegree_induce_uniformHammingGraph_eq_of_sub_max_lt_card`,
  `PaperLib.SimpleGraph.dominationNumber_uniformHammingGraph_three_three`,
  `PaperLib.SimpleGraph.dominationNumber_uniformHammingGraph_four_two`: Rodemich's rook-domain
  domination lower bound, its induced maximum-degree corollary, and exact values
  $\gamma(H(3, 3)) = 5$ and $\gamma(H(4, 2)) = 4$.

## References

* E. R. Rodemich, *Coverings by rook domains*, J. Combin. Theory 9 (1970), 117–128,
  doi:10.1016/S0021-9800(70)80018-7.
* G. Cohen, I. Honkala, S. Litsyn, and A. Lobstein, *Covering Codes*, North-Holland Mathematical
  Library 54, Elsevier, Amsterdam, 1997, ISBN 978-0-444-82511-7.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Induced Subgraph Degree and `maxDegree` Finset Bridges -/

section InducedDegree

variable {V : Type*}

/-- The degree of a vertex `v : (S : Set V)` in the induced subgraph `G.induce (S : Set V)` equals
the cardinality of `G.neighborFinset v.1 ∩ S`. -/
theorem degree_induce_eq_card_neighborFinset_inter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = (G.neighborFinset v.val ∩ S).card := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (w : (S : Set V)) _ ↦ w.val) ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G v.val w.val).mpr ((mem_neighborFinset _ v w).mp hw), w.property⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro u hu
    obtain ⟨hadj, huS⟩ := Finset.mem_inter.mp hu
    exact ⟨⟨u, huS⟩, (mem_neighborFinset _ v ⟨u, huS⟩).mpr ((mem_neighborFinset G v.val u).mp hadj),
      rfl⟩

/-- The induced subgraph `G.induce (S : Set V)` has maximum degree at most `d` if and only if
every vertex `v ∈ S` has at most `d` neighbors in `S`. -/
theorem maxDegree_induce_le_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) [DecidableRel (G.induce (S : Set V)).Adj] {d : ℕ} :
    (G.induce (S : Set V)).maxDegree ≤ d ↔ ∀ v ∈ S, (G.neighborFinset v ∩ S).card ≤ d := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ ?_⟩
  · rw [← degree_induce_eq_card_neighborFinset_inter G S ⟨v, hv⟩]
    exact ((G.induce (S : Set V)).degree_le_maxDegree ⟨v, hv⟩).trans h
  · refine (G.induce (S : Set V)).maxDegree_le_of_forall_degree_le d fun v ↦ ?_
    rw [degree_induce_eq_card_neighborFinset_inter G S v]
    exact h v.val v.property

/-- For every vertex `v ∈ S`, the number of neighbors of `v` inside `S` is at most
`(G.induce (S : Set V)).maxDegree`. -/
theorem card_neighborFinset_inter_le_maxDegree_induce [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    [DecidableRel (G.induce (S : Set V)).Adj] {v : V} (hv : v ∈ S) :
    (G.neighborFinset v ∩ S).card ≤ (G.induce (S : Set V)).maxDegree :=
  (maxDegree_induce_le_iff G S).mp le_rfl v hv

private lemma maxDegree_induce_finset_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) [DecidableRel (G.induce (S : Set V)).Adj] :
    (G.induce (S : Set V)).maxDegree ≤ G.maxDegree := by
  classical
  rw [maxDegree_induce_le_iff G S]
  intro v _
  exact (Finset.card_le_card Finset.inter_subset_left).trans
    ((G.card_neighborFinset_eq_degree v).trans_le (G.degree_le_maxDegree v))

end InducedDegree

/-! ### 2. Domination Number, Complement Domination, and Sphere-Covering Bounds -/

section RegularComplementDomination

variable {V : Type*}

/-- The finite domination number $\gamma(G)$ of a simple graph `G`: the minimum cardinality among
all finite subsets `S : Finset V` satisfying `G.IsDominatingSet (S : Set V)` (defaulting to `0` if
no finite dominating set exists). -/
noncomputable def dominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧ S.card = k}

/-- Every finite simple graph `G` admits a finite dominating set of cardinality
`dominationNumber G`. -/
theorem exists_isDominatingSet_card_eq_dominationNumber [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧ S.card = dominationNumber G := by
  cases nonempty_fintype V
  have hne : ({k : ℕ | ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧ S.card = k}).Nonempty :=
    ⟨Finset.univ.card, Finset.univ, by simp [G.isDominatingSet_univ], rfl⟩
  exact Nat.sInf_mem hne

/-- Every finite dominating set `S` of `G` satisfies `dominationNumber G ≤ S.card`. -/
theorem dominationNumber_le_of_isDominatingSet (G : SimpleGraph V) {S : Finset V}
    (hS : G.IsDominatingSet (S : Set V)) : dominationNumber G ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- The domination number of a finite simple graph is at most `Fintype.card V`. -/
theorem dominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    dominationNumber G ≤ Fintype.card V :=
  (dominationNumber_le_of_isDominatingSet G (S := Finset.univ)
    (by simp [G.isDominatingSet_univ])).trans_eq Finset.card_univ

/-- Every nonempty finite simple graph has domination number at least `1`. -/
theorem one_le_dominationNumber_of_nonempty [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ dominationNumber G := by
  obtain ⟨S, hS, hcard⟩ := exists_isDominatingSet_card_eq_dominationNumber G
  have hne : S.Nonempty := Finset.coe_nonempty.mp hS.nonempty
  exact hcard ▸ Finset.card_pos.mpr hne

/-- In a finite `d`-regular graph `G`, the complement `Sᶜ` of a vertex finset `S` dominates `G`
if and only if every vertex `v ∈ S` has strictly fewer than `d` neighbors inside `S`. -/
theorem isDominatingSet_compl_iff_of_isRegularOfDegree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (S : Finset V) :
    G.IsDominatingSet ((Sᶜ : Finset V) : Set V) ↔
      ∀ v ∈ S, (G.neighborFinset v ∩ S).card < d := by
  rw [isDominatingSet_iff]
  refine ⟨fun hdom v hv ↦ ?_, fun hlt u ↦ ?_⟩
  · rcases hdom v with hvc | ⟨w, hw, hadj⟩
    · exact absurd hv (by simpa using hvc)
    · have hwS : w ∉ S := by simpa using hw
      have hwN : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hadj
      have hssub : G.neighborFinset v ∩ S ⊂ G.neighborFinset v :=
        ⟨Finset.inter_subset_left, fun hsub ↦ hwS (Finset.mem_inter.mp (hsub hwN)).2⟩
      exact (Finset.card_lt_card hssub).trans_eq
        ((G.card_neighborFinset_eq_degree v).trans (hreg v))
  · by_cases huS : u ∈ S
    · right
      have hcard : (G.neighborFinset u ∩ S).card < (G.neighborFinset u).card :=
        (hlt u huS).trans_eq ((G.card_neighborFinset_eq_degree u).trans (hreg u)).symm
      have hnot_sub : ¬ G.neighborFinset u ⊆ G.neighborFinset u ∩ S :=
        fun hsub ↦ hcard.not_ge (Finset.card_le_card hsub)
      obtain ⟨w, hwN, hw_not⟩ := Finset.not_subset.mp hnot_sub
      have hwS : w ∉ S := fun hS ↦ hw_not (Finset.mem_inter.mpr ⟨hwN, hS⟩)
      exact ⟨w, by simpa using hwS, (mem_neighborFinset G u w).mp hwN⟩
    · exact Or.inl (by simpa using huS)

/-- In a nonempty finite `d`-regular graph `G`, any vertex subset `S` of cardinality strictly
exceeding `Fintype.card V - dominationNumber G` induces a subgraph of maximum degree `d`. -/
theorem maxDegree_induce_eq_of_sub_dominationNumber_lt_card [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {S : Finset V}
    [DecidableRel (G.induce (S : Set V)).Adj]
    (hS : Fintype.card V - dominationNumber G < S.card) :
    (G.induce (S : Set V)).maxDegree = d := by
  classical
  refine le_antisymm ((maxDegree_induce_finset_le G S).trans hreg.maxDegree_eq.le) ?_
  have hdom_le : dominationNumber G ≤ Fintype.card V := dominationNumber_le_card G
  have hS_le : S.card ≤ Fintype.card V := S.card_le_univ
  have hcompl_lt : (Sᶜ : Finset V).card < dominationNumber G := by
    rw [Finset.card_compl]; omega
  have hnot_dom : ¬ G.IsDominatingSet ((Sᶜ : Finset V) : Set V) :=
    fun hdom ↦ hcompl_lt.not_ge (dominationNumber_le_of_isDominatingSet G hdom)
  rw [isDominatingSet_compl_iff_of_isRegularOfDegree G hreg S] at hnot_dom
  push Not at hnot_dom
  obtain ⟨u, huS, hdu⟩ := hnot_dom
  exact hdu.trans (card_neighborFinset_inter_le_maxDegree_induce G huS)

private lemma biUnion_insert_neighborFinset_eq_univ [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] {S : Finset V} (hS : G.IsDominatingSet (S : Set V)) :
    S.biUnion (fun v ↦ insert v (G.neighborFinset v)) = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun u ↦ Finset.mem_biUnion.mpr ?_
  rcases isDominatingSet_iff.mp hS u with huS | ⟨v, hvS, hadj⟩
  · exact ⟨u, huS, Finset.mem_insert_self u _⟩
  · exact ⟨v, hvS, Finset.mem_insert_of_mem ((mem_neighborFinset G v u).mpr hadj.symm)⟩

/-- **Maximum-degree sphere-covering bound**: every finite simple graph `G` satisfies
`Fintype.card V ≤ (G.maxDegree + 1) * dominationNumber G`. -/
theorem card_le_succ_maxDegree_mul_dominationNumber [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card V ≤ (G.maxDegree + 1) * dominationNumber G := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isDominatingSet_card_eq_dominationNumber G
  have huniv := biUnion_insert_neighborFinset_eq_univ G hS
  have hcl : ∀ v : V, (insert v (G.neighborFinset v)).card ≤ G.maxDegree + 1 := fun v ↦ by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree v]
    exact Nat.add_le_add_right (G.degree_le_maxDegree v) 1
  calc Fintype.card V
      = (S.biUnion fun v ↦ insert v (G.neighborFinset v)).card := by rw [huniv, Finset.card_univ]
    _ ≤ ∑ v ∈ S, (insert v (G.neighborFinset v)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S, (G.maxDegree + 1) := Finset.sum_le_sum fun v _ ↦ hcl v
    _ = (G.maxDegree + 1) * dominationNumber G := by
      rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]

/-- **Regular-graph sphere-covering bound**: every finite `d`-regular simple graph `G` satisfies
`Fintype.card V ≤ (d + 1) * dominationNumber G`. -/
theorem card_le_succ_mul_dominationNumber_of_isRegularOfDegree [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    Fintype.card V ≤ (d + 1) * dominationNumber G := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isDominatingSet_card_eq_dominationNumber G
  have huniv := biUnion_insert_neighborFinset_eq_univ G hS
  have hcl : ∀ v : V, (insert v (G.neighborFinset v)).card = d + 1 := fun v ↦ by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree v, hreg v]
  calc Fintype.card V
      = (S.biUnion fun v ↦ insert v (G.neighborFinset v)).card := by rw [huniv, Finset.card_univ]
    _ ≤ ∑ v ∈ S, (insert v (G.neighborFinset v)).card := Finset.card_biUnion_le
    _ = ∑ _ ∈ S, (d + 1) := Finset.sum_congr rfl fun v _ ↦ hcl v
    _ = (d + 1) * dominationNumber G := by
      rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]

/-- **Sphere-covering bound for uniform Hamming graphs** (`ℕ` form): for `1 ≤ m`,
`m ^ n ≤ ((m - 1) * n + 1) * dominationNumber (uniformHammingGraph n m)`. -/
theorem pow_le_mul_dominationNumber_uniformHammingGraph {n m : ℕ} (hm : 1 ≤ m) :
    m ^ n ≤ ((m - 1) * n + 1) * dominationNumber (uniformHammingGraph n m) := by
  have h := card_le_succ_maxDegree_mul_dominationNumber (uniformHammingGraph n m)
  simpa [Fintype.card_pi, maxDegree_uniformHammingGraph n hm] using h

/-- **Sphere-covering bound for uniform Hamming graphs** (`ℝ` division form): for `1 ≤ m`,
`m ^ n / ((m - 1) * n + 1) ≤ dominationNumber (uniformHammingGraph n m)`. -/
theorem div_degree_succ_le_dominationNumber_uniformHammingGraph {n m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ n / (((m - 1) * n + 1 : ℕ) : ℝ) ≤
      (dominationNumber (uniformHammingGraph n m) : ℝ) := by
  have hpos : (0 : ℝ) < (((m - 1) * n + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos, mul_comm]
  exact_mod_cast pow_le_mul_dominationNumber_uniformHammingGraph hm

end RegularComplementDomination

/-! ### 3. Exact Independence Number of Hamming and Hypercube Graphs -/

section IndependenceNumber

/-- For `1 ≤ n` and `1 ≤ m`, the uniform Hamming graph `uniformHammingGraph n m` has exact
independence number `m ^ (n - 1)`. -/
theorem indepNum_uniformHammingGraph {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (uniformHammingGraph n m).indepNum = m ^ (n - 1) := by
  rcases n with _ | k
  · omega
  · simp only [Nat.add_sub_cancel]
    refine le_antisymm ?_ ?_
    · obtain ⟨I, hI⟩ := (uniformHammingGraph (k + 1) m).exists_isNIndepSet_indepNum
      have hinj : Set.InjOn (Fin.tail : (Fin (k + 1) → Fin m) → (Fin k → Fin m))
          (I : Set (Fin (k + 1) → Fin m)) := by
        intro x hx y hy htail
        by_contra hxy
        have hx0 : x 0 ≠ y 0 := fun h0 ↦ hxy (funext fun j ↦
          Fin.cases h0 (fun i ↦ congr_fun htail i) j)
        have hadj : (uniformHammingGraph (k + 1) m).Adj x y :=
          ⟨0, hx0, fun j hj ↦ by
            obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj
            exact congr_fun htail i⟩
        exact hI.isIndepSet hx hy hxy hadj
      rw [← hI.card_eq, ← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_pi])
    · have : NeZero m := ⟨by omega⟩
      let extTail : (Fin k → Fin m) ↪ (Fin (k + 1) → Fin m) :=
        ⟨fun t ↦ Fin.cons (-∑ i : Fin k, t i) t, fun t₁ t₂ h ↦ by
          simpa using congrArg Fin.tail h⟩
      have hsum_zero : ∀ t : Fin k → Fin m, ∑ j : Fin (k + 1), extTail t j = 0 := fun t ↦ by
        change ∑ j : Fin (k + 1), Fin.cons (-∑ i : Fin k, t i) t j = 0
        rw [Fin.sum_univ_succ]; simp
      let Z : Finset (Fin (k + 1) → Fin m) := Finset.univ.map extTail
      have hind : (uniformHammingGraph (k + 1) m).IsIndepSet
          (Z : Set (Fin (k + 1) → Fin m)) := by
        intro x hx y hy _ ⟨i, hne, heq⟩
        obtain ⟨tx, -, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨ty, -, rfl⟩ := Finset.mem_map.mp hy
        have hx_sum : extTail tx i + ∑ j ∈ Finset.univ.erase i, extTail tx j = 0 := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hsum_zero]
        have hy_sum : extTail ty i + ∑ j ∈ Finset.univ.erase i, extTail ty j = 0 := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hsum_zero]
        have herase : ∑ j ∈ Finset.univ.erase i, extTail tx j =
            ∑ j ∈ Finset.univ.erase i, extTail ty j :=
          Finset.sum_congr rfl fun j hj ↦ heq j (Finset.ne_of_mem_erase hj)
        exact hne (add_right_cancel (hx_sum.trans (hy_sum.symm.trans (by rw [herase]))))
      have hcardZ : Z.card = m ^ k := by simp [Z, Fintype.card_pi]
      simpa [hcardZ] using hind.card_le_indepNum

private lemma indepNum_le_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : G.indepNum ≤ H.indepNum := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hind : H.IsIndepSet ((I.image e : Finset W) : Set W) := by
    rintro _ hx _ hy hne hadj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hI.isIndepSet ha hb (fun h ↦ hne (congrArg e h)) (e.map_rel_iff.mp hadj)
  have hcard : (I.image e).card = G.indepNum := by
    rw [Finset.card_image_of_injective _ e.injective, hI.card_eq]
  exact hcard ▸ hind.card_le_indepNum

private lemma indepNum_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : G.indepNum = H.indepNum :=
  le_antisymm (indepNum_le_of_iso e) (indepNum_le_of_iso e.symm)

/-- For `1 ≤ n`, the `n`-dimensional hypercube graph `hypercubeGraph n` has exact independence
number `2 ^ (n - 1)`. -/
theorem indepNum_hypercubeGraph {n : ℕ} (hn : 1 ≤ n) :
    (hypercubeGraph n).indepNum = 2 ^ (n - 1) := by
  rw [← indepNum_eq_of_iso (uniformHammingGraphTwoIsoHypercubeGraph n),
    indepNum_uniformHammingGraph hn (by decide)]

end IndependenceNumber

/-! ### 4. Rodemich's (1970) Rook-Domain Domination Lower Bound -/

section RodemichBound

/-- For `1 ≤ m`, the one-dimensional Hamming graph `uniformHammingGraph 1 m` ($K_m$) has
domination number `1`. -/
theorem dominationNumber_uniformHammingGraph_one {m : ℕ} (hm : 1 ≤ m) :
    dominationNumber (uniformHammingGraph 1 m) = 1 := by
  let x₀ : Fin 1 → Fin m := fun _ ↦ ⟨0, hm⟩
  have : Nonempty (Fin 1 → Fin m) := ⟨x₀⟩
  refine le_antisymm ?_ (one_le_dominationNumber_of_nonempty (uniformHammingGraph 1 m))
  refine (dominationNumber_le_of_isDominatingSet (uniformHammingGraph 1 m) (S := {x₀}) ?_).trans_eq
    (Finset.card_singleton x₀)
  rw [isDominatingSet_iff]
  intro u
  by_cases hu : u = x₀
  · exact Or.inl (by simp [hu])
  · right
    have hne : u 0 ≠ x₀ 0 := fun h0 ↦ hu (funext fun i ↦ by
      rw [Subsingleton.elim i 0]; exact h0)
    exact ⟨x₀, Finset.mem_singleton_self x₀, 0, hne,
      fun j hj ↦ absurd (Subsingleton.elim j 0) hj⟩

/-- For `1 ≤ m`, the two-dimensional Hamming (rook's) graph `uniformHammingGraph 2 m`
($K_m \square K_m$) has domination number `m`. -/
theorem dominationNumber_uniformHammingGraph_two {m : ℕ} (hm : 1 ≤ m) :
    dominationNumber (uniformHammingGraph 2 m) = m := by
  refine le_antisymm ?_ ?_
  · let z₀ : Fin m := ⟨0, hm⟩
    let col : Finset (Fin 2 → Fin m) := Finset.univ.image fun a : Fin m ↦ ![a, z₀]
    have hdom : (uniformHammingGraph 2 m).IsDominatingSet (col : Set (Fin 2 → Fin m)) := by
      rw [isDominatingSet_iff]
      intro u
      have hmem : ![u 0, z₀] ∈ col := Finset.mem_image_of_mem _ (Finset.mem_univ (u 0))
      by_cases h1 : u 1 = z₀
      · left
        have heq : u = ![u 0, z₀] := funext fun j ↦ by fin_cases j <;> simp [h1]
        exact heq ▸ hmem
      · right
        refine ⟨![u 0, z₀], hmem, 1, by simpa using h1, fun j hj ↦ ?_⟩
        fin_cases j
        · rfl
        · exact absurd rfl hj
    have hcard : col.card = m := by
      rw [Finset.card_image_of_injective _ fun a b h ↦ by simpa using congr_fun h 0]
      simp
    exact (dominationNumber_le_of_isDominatingSet (uniformHammingGraph 2 m) hdom).trans_eq hcard
  · obtain ⟨C, hC, hcard⟩ :=
      exists_isDominatingSet_card_eq_dominationNumber (uniformHammingGraph 2 m)
    rw [← hcard]
    by_contra hlt
    push Not at hlt
    have h0 : (C.image (· 0)).card < (Finset.univ : Finset (Fin m)).card := by
      simpa using Finset.card_image_le.trans_lt hlt
    have h1 : (C.image (· 1)).card < (Finset.univ : Finset (Fin m)).card := by
      simpa using Finset.card_image_le.trans_lt hlt
    obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_notMem_of_card_lt_card h0
    obtain ⟨a₁, -, ha₁⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
    let u : Fin 2 → Fin m := ![a₀, a₁]
    have hu_not : u ∉ C := fun huC ↦ ha₀ (Finset.mem_image_of_mem (· 0) huC)
    obtain ⟨v, hvC, i, _, heq⟩ := (isDominatingSet_iff.mp hC u).resolve_left hu_not
    fin_cases i
    · have hv1 : v 1 = a₁ := (heq 1 (by decide)).symm
      exact ha₁ (hv1 ▸ Finset.mem_image_of_mem (· 1) hvC)
    · have hv0 : v 0 = a₀ := (heq 0 (by decide)).symm
      exact ha₀ (hv0 ▸ Finset.mem_image_of_mem (· 0) hvC)

private lemma rodemich_plane_ineq_aux {d m r c W : ℤ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hr1 : 1 ≤ r) (hrc : r ≤ c) (hcm : c ≤ m) (hcW : c ≤ W) :
    d * ((d + 1) * m * (r + c) - 2 * d * r * c) ≤
      2 * m ^ 2 + 2 * d * (d - 1) * m * W := by
  let L : ℤ → ℤ → ℤ := fun x y ↦
    d * ((d + 1) * m * (x + y) - 2 * d * x * y) - (2 * m ^ 2 + 2 * d * (d - 1) * m * y)
  have hd0 : 0 ≤ d := by omega
  have hd1 : 0 ≤ d - 1 := by omega
  have hd2 : 0 ≤ d - 2 := by omega
  have hm0 : 0 ≤ m := by omega
  have hW : 2 * m ^ 2 + 2 * d * (d - 1) * m * c ≤ 2 * m ^ 2 + 2 * d * (d - 1) * m * W := by
    have hcoeff : 0 ≤ 2 * d * (d - 1) * m := by positivity
    linarith [mul_le_mul_of_nonneg_left hcW hcoeff]
  suffices hL : L r c ≤ 0 by linarith
  have hL_cc : L c c ≤ 0 := by
    have hsq : L c c = -2 * (m - d * c) ^ 2 := by dsimp [L]; ring
    nlinarith
  rcases eq_or_lt_of_le (hr1.trans hrc) with hc1 | hc1
  · have hrc_eq : r = c := by omega
    rwa [hrc_eq]
  · have hL_11 : L 1 1 ≤ 0 := by
      have hsq : L 1 1 = -2 * (m - d) ^ 2 := by dsimp [L]; ring
      nlinarith
    have hL_1m : L 1 m ≤ 0 := by
      have hid : L 1 m = -(d - 1) * (d - 2) * m ^ 2 - d * (d - 1) * m := by dsimp [L]; ring
      have h1 : 0 ≤ (d - 1) * (d - 2) * m ^ 2 := by positivity
      have h2 : 0 ≤ d * (d - 1) * m := by positivity
      linarith
    have hL_1c : L 1 c ≤ 0 := by
      rcases eq_or_lt_of_le (hc1.le.trans hcm) with hm1 | hm1
      · omega
      · have hlin_c : (m - 1) * L 1 c = (m - c) * L 1 1 + (c - 1) * L 1 m := by
          dsimp [L]; ring
        nlinarith
    have hlin_r : (c - 1) * L r c = (c - r) * L 1 c + (r - 1) * L c c := by
      dsimp [L]; ring
    nlinarith

private lemma rodemich_plane_ineq {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (S : Finset (Fin m × Fin m)) :
    (d : ℤ) * (((d : ℤ) + 1) * m *
        (((S.image Prod.fst).card : ℤ) + ((S.image Prod.snd).card : ℤ)) -
      2 * d * ((S.image Prod.fst).card : ℤ) * ((S.image Prod.snd).card : ℤ)) ≤
      2 * (m : ℤ) ^ 2 + 2 * d * ((d : ℤ) - 1) * m * (S.card : ℤ) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · set r : ℤ := ((S.image Prod.fst).card : ℤ)
    set c : ℤ := ((S.image Prod.snd).card : ℤ)
    set W : ℤ := (S.card : ℤ)
    have hr1 : 1 ≤ r := by have := Finset.card_pos.mpr (hne.image Prod.fst); omega
    have hc1 : 1 ≤ c := by have := Finset.card_pos.mpr (hne.image Prod.snd); omega
    have hrm : r ≤ m :=
      Nat.cast_le.mpr ((Finset.card_le_univ (S.image Prod.fst)).trans_eq (Fintype.card_fin m))
    have hcm : c ≤ m :=
      Nat.cast_le.mpr ((Finset.card_le_univ (S.image Prod.snd)).trans_eq (Fintype.card_fin m))
    have hrW : r ≤ W := Nat.cast_le.mpr Finset.card_image_le
    have hcW : c ≤ W := Nat.cast_le.mpr Finset.card_image_le
    have hd' : (2 : ℤ) ≤ d := by omega
    have hm' : (1 : ℤ) ≤ m := by omega
    rcases le_total r c with hrc | hcr
    · exact rodemich_plane_ineq_aux hd' hm' hr1 hrc hcm hcW
    · linarith [rodemich_plane_ineq_aux hd' hm' hc1 hcr hrm hrW]

private def rodemichSlice {n m : ℕ} (C : Finset (Fin n → Fin m)) (j ℓ : Fin n)
    (z : Fin n → Fin m) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p : Fin m × Fin m ↦
    Function.update (Function.update z j p.1) ℓ p.2 ∈ C

private lemma rodemichSlice_update {n m : ℕ} (C : Finset (Fin n → Fin m)) (j ℓ : Fin n)
    (z : Fin n → Fin m) (a b : Fin m) :
    rodemichSlice C j ℓ (Function.update (Function.update z j a) ℓ b) = rodemichSlice C j ℓ z := by
  ext ⟨u, v⟩
  simp only [rodemichSlice, Finset.mem_filter, Finset.mem_univ, true_and]
  have heq :
      Function.update (Function.update (Function.update (Function.update z j a) ℓ b) j u) ℓ v =
        Function.update (Function.update z j u) ℓ v := by
    ext k
    by_cases hkℓ : k = ℓ
    · subst hkℓ; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hkℓ]
      · simp [hkℓ, hkj]
  rw [heq]

private lemma image_fst_rodemichSlice_swap {n m : ℕ} (C : Finset (Fin n → Fin m)) {j ℓ : Fin n}
    (hjl : j ≠ ℓ) (z : Fin n → Fin m) :
    ((rodemichSlice C ℓ j z).image Prod.fst).card =
      ((rodemichSlice C j ℓ z).image Prod.snd).card := by
  congr 1
  ext b
  simp only [rodemichSlice, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, exists_and_right, exists_eq_right]
  exact exists_congr fun a ↦ by rw [Function.update_comm hjl.symm b a z]

private def rodemichPairEquiv {n m : ℕ} {j ℓ : Fin n} (hjl : j ≠ ℓ) :
    ((Fin n → Fin m) × (Fin m × Fin m)) ≃ ((Fin n → Fin m) × (Fin m × Fin m)) :=
  Function.Involutive.toPerm (fun ⟨z, a, b⟩ ↦
    (Function.update (Function.update z j a) ℓ b, (z j, z ℓ))) fun ⟨z, a, b⟩ ↦ by
    refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (by simp [hjl]) (by simp))
    by_cases hkℓ : k = ℓ
    · subst hkℓ; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hkℓ]
      · simp [hkℓ, hkj]

private lemma sum_card_rodemichSlice {n m : ℕ} (C : Finset (Fin n → Fin m)) {j ℓ : Fin n}
    (hjl : j ≠ ℓ) :
    ∑ z : Fin n → Fin m, (rodemichSlice C j ℓ z).card = C.card * m ^ 2 := by
  have hsum : ∑ z : Fin n → Fin m, (rodemichSlice C j ℓ z).card =
      ((Finset.univ : Finset ((Fin n → Fin m) × (Fin m × Fin m))).filter fun q ↦
        (rodemichPairEquiv hjl q).1 ∈ C).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun ⟨z, p⟩ _ ↦ (z, p)) ?_ ?_ ?_
    · rintro ⟨z, a, b⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, rodemichSlice,
        Finset.mem_filter] at hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
    · rintro ⟨z₁, p₁⟩ _ ⟨z₂, p₂⟩ _ h
      exact Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)
    · rintro ⟨z, a, b⟩ hmem
      exact ⟨⟨z, a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ z,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩⟩, rfl⟩
  have hbij : ((Finset.univ : Finset ((Fin n → Fin m) × (Fin m × Fin m))).filter fun q ↦
        (rodemichPairEquiv hjl q).1 ∈ C).card =
      (C ×ˢ (Finset.univ : Finset (Fin m × Fin m))).card := by
    refine Finset.card_bij (fun q _ ↦ rodemichPairEquiv hjl q) ?_ ?_ ?_
    · intro q hq
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hq).2, Finset.mem_univ _⟩
    · intro _ _ _ _ h
      exact (rodemichPairEquiv hjl).injective h
    · intro r hr
      exact ⟨(rodemichPairEquiv hjl).symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_product.mp hr).1⟩, (rodemichPairEquiv hjl).apply_symm_apply r⟩
  rw [hsum, hbij, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

private lemma sum_card_fst_rodemichSlice {n m : ℕ} (C : Finset (Fin n → Fin m)) (j ℓ : Fin n) :
    ∑ z : Fin n → Fin m, ((rodemichSlice C j ℓ z).image Prod.fst).card =
      m * (Finset.univ.filter fun z : Fin n → Fin m ↦
        ∃ b : Fin m, Function.update z ℓ b ∈ C).card := by
  classical
  let Pℓ : Finset (Fin n → Fin m) :=
    Finset.univ.filter fun z : Fin n → Fin m ↦ ∃ b : Fin m, Function.update z ℓ b ∈ C
  let e : ((Fin n → Fin m) × Fin m) ≃ ((Fin n → Fin m) × Fin m) :=
    Function.Involutive.toPerm (fun ⟨z, a⟩ ↦ (Function.update z j a, z j)) fun ⟨z, a⟩ ↦ by
      refine Prod.ext (funext fun k ↦ ?_) (by simp)
      by_cases hkj : k = j <;> simp [hkj]
  have hmem_fst : ∀ (z : Fin n → Fin m) (a : Fin m),
      a ∈ (rodemichSlice C j ℓ z).image Prod.fst ↔ Function.update z j a ∈ Pℓ := fun z a ↦ by
    simp [Pℓ, rodemichSlice]
  have hsum : ∑ z : Fin n → Fin m, ((rodemichSlice C j ℓ z).image Prod.fst).card =
      ((Finset.univ : Finset ((Fin n → Fin m) × Fin m)).filter fun q ↦ (e q).1 ∈ Pℓ).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun ⟨z, a⟩ _ ↦ (z, a)) ?_ ?_ ?_
    · rintro ⟨z, a⟩ ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_fst z a).mp (Finset.mem_sigma.mp ha).2⟩
    · rintro ⟨z₁, a₁⟩ _ ⟨z₂, a₂⟩ _ h
      exact Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)
    · rintro ⟨z, a⟩ hmem
      exact ⟨⟨z, a⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_univ z, (hmem_fst z a).mpr (Finset.mem_filter.mp hmem).2⟩, rfl⟩
  have hbij : ((Finset.univ : Finset ((Fin n → Fin m) × Fin m)).filter fun q ↦ (e q).1 ∈ Pℓ).card =
      ((Finset.univ : Finset (Fin m)) ×ˢ Pℓ).card := by
    refine Finset.card_bij (fun q _ ↦ ((e q).2, (e q).1)) ?_ ?_ ?_
    · intro q hq
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
    · intro q₁ _ q₂ _ h
      exact e.injective (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    · rintro ⟨a, z⟩ hz
      exact ⟨e.symm (z, a), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_product.mp hz).2⟩, by simp⟩
  rw [hsum, hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private lemma card_unoccupied_mul_sq_le {n m : ℕ} {C : Finset (Fin n → Fin m)}
    (hC : (uniformHammingGraph n m).IsDominatingSet (C : Set (Fin n → Fin m))) (ℓ : Fin n) :
    m ^ 2 * (Finset.univ.filter fun z : Fin n → Fin m ↦
        ∀ b : Fin m, Function.update z ℓ b ∉ C).card ≤
      ∑ j ∈ Finset.univ.erase ℓ, ∑ z : Fin n → Fin m,
        ((rodemichSlice C j ℓ z).image Prod.snd).card *
          (m - ((rodemichSlice C j ℓ z).image Prod.fst).card) := by
  classical
  let Qℓ : Finset (Fin n → Fin m) :=
    Finset.univ.filter fun z : Fin n → Fin m ↦ ∀ b : Fin m, Function.update z ℓ b ∉ C
  let Bad : Fin n → Finset (Fin n → Fin m) := fun j ↦
    Finset.univ.filter fun z : Fin n → Fin m ↦
      z j ∉ (rodemichSlice C j ℓ z).image Prod.fst ∧
        z ℓ ∈ (rodemichSlice C j ℓ z).image Prod.snd
  have hsub : Qℓ ⊆ (Finset.univ.erase ℓ).biUnion Bad := by
    intro z hz
    have hzQ : ∀ b : Fin m, Function.update z ℓ b ∉ C := (Finset.mem_filter.mp hz).2
    have hz_notC : z ∉ C := by simpa using hzQ (z ℓ)
    obtain ⟨c, hcC, hadj⟩ := (isDominatingSet_iff.mp hC z).resolve_left hz_notC
    rw [uniformHammingGraph_eq_hammingGraph, hammingGraph_eq_piHammingGraph,
      piHammingGraph_adj_iff_exists_update] at hadj
    obtain ⟨j, a, _, rfl⟩ := hadj
    have hjℓ : j ≠ ℓ := fun h ↦ hzQ a (h ▸ hcC)
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hjℓ, Finset.mem_univ j⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_, ?_⟩⟩
    · simp only [rodemichSlice, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.exists, exists_and_right, exists_eq_right, Function.update_eq_self, not_exists]
      exact hzQ
    · refine Finset.mem_image.mpr ⟨(a, z ℓ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have heq : Function.update (Function.update z j a) ℓ (z ℓ) = Function.update z j a := by
        ext k
        by_cases hkℓ : k = ℓ
        · subst hkℓ; simp [hjℓ.symm]
        · simp [hkℓ]
      simpa [rodemichSlice, heq] using hcC
  have hQ_le : m ^ 2 * Qℓ.card ≤ ∑ j ∈ Finset.univ.erase ℓ, m ^ 2 * (Bad j).card := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
  refine hQ_le.trans (le_of_eq (Finset.sum_congr rfl fun j hj ↦ ?_))
  have hjℓ : j ≠ ℓ := Finset.ne_of_mem_erase hj
  have hprod : m ^ 2 * (Bad j).card =
      ((Bad j) ×ˢ (Finset.univ : Finset (Fin m × Fin m))).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq, mul_comm]
  let T : (Fin n → Fin m) → Finset (Fin m × Fin m) := fun z ↦
    ((rodemichSlice C j ℓ z).image Prod.fst)ᶜ ×ˢ ((rodemichSlice C j ℓ z).image Prod.snd)
  have hbij : ((Bad j) ×ˢ (Finset.univ : Finset (Fin m × Fin m))).card =
      ((Finset.univ : Finset (Fin n → Fin m)).sigma T).card := by
    refine Finset.card_bij (fun q _ ↦ ⟨(rodemichPairEquiv hjℓ q).1, (rodemichPairEquiv hjℓ q).2⟩)
      ?_ ?_ ?_
    · rintro ⟨z, u, v⟩ hmem
      have hzBad := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
      have hslice := rodemichSlice_update C j ℓ z u v
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
        ⟨Finset.mem_compl.mpr (hslice ▸ hzBad.1), hslice ▸ hzBad.2⟩⟩
    · rintro q₁ _ q₂ _ h
      exact (rodemichPairEquiv hjℓ).injective
        (Prod.ext (Sigma.mk.inj h).1 (eq_of_heq (Sigma.mk.inj h).2))
    · rintro ⟨z', a, b⟩ hmem
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp hmem).2
      let q := (rodemichPairEquiv hjℓ).symm (z', (a, b))
      have hq_eq : rodemichPairEquiv hjℓ q = (z', (a, b)) :=
        (rodemichPairEquiv hjℓ).apply_symm_apply _
      have hz' : Function.update (Function.update q.1 j q.2.1) ℓ q.2.2 = z' :=
        (Prod.mk.inj hq_eq).1
      have hz_slice : rodemichSlice C j ℓ q.1 = rodemichSlice C j ℓ z' := by
        rw [← hz', rodemichSlice_update C j ℓ]
      have hqj : q.1 j = a := (Prod.mk.inj (Prod.mk.inj hq_eq).2).1
      have hqℓ : q.1 ℓ = b := (Prod.mk.inj (Prod.mk.inj hq_eq).2).2
      have hqBad : q.1 ∈ Bad j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨by rw [hqj, hz_slice]; exact Finset.mem_compl.mp ha,
            by rw [hqℓ, hz_slice]; exact hb⟩⟩
      exact ⟨q, Finset.mem_product.mpr ⟨hqBad, Finset.mem_univ _⟩, by rw [hq_eq]⟩
  rw [hprod, hbij, Finset.card_sigma]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.card_product, Finset.card_compl, Fintype.card_fin, mul_comm]

private lemma sum_erase_comm {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (f : α → α → β) :
    ∑ a : α, ∑ b ∈ Finset.univ.erase a, f b a =
      ∑ b : α, ∑ a ∈ Finset.univ.erase b, f b a := by
  have heq : ∀ x : α, ∀ g : α → β,
      ∑ y ∈ Finset.univ.erase x, g y = ∑ y : α, if y ≠ x then g y else 0 := fun x g ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext y; simp) fun _ _ ↦ rfl
  simp_rw [heq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rcases eq_or_ne a b with rfl | h
  · simp
  · simp [h, h.symm]

/-- **Rodemich's Rook-Domain Domination Lower Bound** (1970): for all `2 ≤ n` and `1 ≤ m`,
`m ^ (n - 1) ≤ (n - 1) * dominationNumber (uniformHammingGraph n m)`. -/
theorem pow_le_pred_mul_dominationNumber_uniformHammingGraph {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    m ^ (n - 1) ≤ (n - 1) * dominationNumber (uniformHammingGraph n m) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp [dominationNumber_uniformHammingGraph_two hm]
  · obtain ⟨C, hC, hcardC⟩ :=
      exists_isDominatingSet_card_eq_dominationNumber (uniformHammingGraph n m)
    rw [← hcardC]
    set d : ℕ := n - 1
    have hd2 : 2 ≤ d := by omega
    have hnd : n = d + 1 := by omega
    let rNat (j ℓ : Fin n) (z : Fin n → Fin m) : ℕ :=
      ((rodemichSlice C j ℓ z).image Prod.fst).card
    let cNat (j ℓ : Fin n) (z : Fin n → Fin m) : ℕ :=
      ((rodemichSlice C j ℓ z).image Prod.snd).card
    -- Step 1: bound occupied + unoccupied `ℓ`-lines via 2-plane slice projections.
    have hline : ∀ ℓ : Fin n,
        d * m ^ 2 * m ^ n ≤
          ∑ j ∈ Finset.univ.erase ℓ, ∑ z : Fin n → Fin m,
            (m * rNat j ℓ z + d * (cNat j ℓ z * (m - rNat j ℓ z))) := fun ℓ ↦ by
      classical
      let p : (Fin n → Fin m) → Prop := fun z ↦ ∃ b : Fin m, Function.update z ℓ b ∈ C
      have hPQ : (Finset.univ.filter p).card + (Finset.univ.filter fun z ↦ ¬ p z).card = m ^ n := by
        simpa [Fintype.card_pi] using Finset.card_filter_add_card_filter_not p (s := Finset.univ)
      have hP : d * m ^ 2 * (Finset.univ.filter p).card =
          ∑ j ∈ Finset.univ.erase ℓ, ∑ z : Fin n → Fin m, m * rNat j ℓ z := by
        have herase_card : (Finset.univ.erase ℓ : Finset (Fin n)).card = d := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_univ, Fintype.card_fin]
        have hj_eq : ∀ j : Fin n, ∑ z : Fin n → Fin m, m * rNat j ℓ z =
            m ^ 2 * (Finset.univ.filter p).card := fun j ↦ by
          rw [← Finset.mul_sum, sum_card_fst_rodemichSlice C j ℓ]
          dsimp [p]; ring
        rw [Finset.sum_congr rfl fun j _ ↦ hj_eq j, Finset.sum_const, herase_card, smul_eq_mul]
        ring
      have hQ : d * (m ^ 2 * (Finset.univ.filter fun z ↦ ¬ p z).card) ≤
          d * ∑ j ∈ Finset.univ.erase ℓ, ∑ z : Fin n → Fin m,
            cNat j ℓ z * (m - rNat j ℓ z) :=
        Nat.mul_le_mul_left d (by simpa [p, not_exists] using card_unoccupied_mul_sq_le hC ℓ)
      calc d * m ^ 2 * m ^ n
          = d * m ^ 2 * (Finset.univ.filter p).card +
              d * (m ^ 2 * (Finset.univ.filter fun z ↦ ¬ p z).card) := by rw [← hPQ]; ring
        _ ≤ (∑ j ∈ Finset.univ.erase ℓ, ∑ z : Fin n → Fin m, m * rNat j ℓ z) +
              d * ∑ j ∈ Finset.univ.erase ℓ, ∑ z : Fin n → Fin m,
                cNat j ℓ z * (m - rNat j ℓ z) := Nat.add_le_add hP.le hQ
        _ = ∑ j ∈ Finset.univ.erase ℓ, ∑ z : Fin n → Fin m,
              (m * rNat j ℓ z + d * (cNat j ℓ z * (m - rNat j ℓ z))) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsum_nat : n * (d * m ^ 2 * m ^ n) ≤
        ∑ ℓ : Fin n, ∑ j ∈ Finset.univ.erase ℓ, ∑ z : Fin n → Fin m,
          (m * rNat j ℓ z + d * (cNat j ℓ z * (m - rNat j ℓ z))) := by
      calc n * (d * m ^ 2 * m ^ n) = ∑ _ℓ : Fin n, (d * m ^ 2 * m ^ n) := by simp
        _ ≤ _ := Finset.sum_le_sum fun ℓ _ ↦ hline ℓ
    have hsum_int : ((d : ℤ) + 1) * d * m ^ 2 * m ^ n ≤
        ∑ j : Fin n, ∑ ℓ ∈ Finset.univ.erase j, ∑ z : Fin n → Fin m,
          ((m : ℤ) * rNat j ℓ z + d * cNat j ℓ z * ((m : ℤ) - rNat j ℓ z)) := by
      have hcast : (n : ℤ) * (d * m ^ 2 * m ^ n) ≤
          ∑ ℓ : Fin n, ∑ j ∈ Finset.univ.erase ℓ, ∑ z : Fin n → Fin m,
            ((m : ℤ) * rNat j ℓ z + d * (cNat j ℓ z * ((m - rNat j ℓ z : ℕ) : ℤ))) := by
        exact_mod_cast hsum_nat
      rw [sum_erase_comm] at hcast
      refine (le_of_eq (by rw [hnd]; push_cast; ring)).trans (hcast.trans (le_of_eq ?_))
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦
        Finset.sum_congr rfl fun z _ ↦ ?_
      have hrm : rNat j ℓ z ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
      rw [Nat.cast_sub hrm]; ring
    -- Step 2: symmetrize over `(j, ℓ)` and apply `rodemich_plane_ineq` to every slice.
    have hsum_swap : ∑ j : Fin n, ∑ ℓ ∈ Finset.univ.erase j, ∑ z : Fin n → Fin m,
          ((m : ℤ) * rNat j ℓ z + d * cNat j ℓ z * ((m : ℤ) - rNat j ℓ z)) =
        ∑ j : Fin n, ∑ ℓ ∈ Finset.univ.erase j, ∑ z : Fin n → Fin m,
          ((m : ℤ) * cNat j ℓ z + d * rNat j ℓ z * ((m : ℤ) - cNat j ℓ z)) := by
      conv_lhs => rw [← sum_erase_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ hℓ ↦
        Finset.sum_congr rfl fun z _ ↦ ?_
      have hjℓ : j ≠ ℓ := (Finset.ne_of_mem_erase hℓ).symm
      have hr : (rNat ℓ j z : ℤ) = cNat j ℓ z := by
        exact_mod_cast image_fst_rodemichSlice_swap C hjℓ z
      have hc : (cNat ℓ j z : ℤ) = rNat j ℓ z := by
        exact_mod_cast (image_fst_rodemichSlice_swap C hjℓ.symm z).symm
      rw [hr, hc]
    have hdouble : 2 * (((d : ℤ) + 1) * d ^ 2 * m ^ 2 * m ^ n) ≤
        ∑ j : Fin n, ∑ ℓ ∈ Finset.univ.erase j, ∑ z : Fin n → Fin m,
          (2 * (m : ℤ) ^ 2 + 2 * d * ((d : ℤ) - 1) * m * (rodemichSlice C j ℓ z).card) := by
      have hd_nonneg : (0 : ℤ) ≤ d := by positivity
      have h2sum : 2 * (((d : ℤ) + 1) * d * m ^ 2 * m ^ n) ≤
          ∑ j : Fin n, ∑ ℓ ∈ Finset.univ.erase j, ∑ z : Fin n → Fin m,
            (((d : ℤ) + 1) * m * (rNat j ℓ z + cNat j ℓ z) - 2 * d * rNat j ℓ z * cNat j ℓ z) := by
        have hadd := add_le_add hsum_int (hsum_int.trans_eq hsum_swap)
        refine (le_of_eq (by ring)).trans (hadd.trans (le_of_eq ?_))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ ↦ by ring
      have hmul := mul_le_mul_of_nonneg_left h2sum hd_nonneg
      refine (le_of_eq (by ring)).trans (hmul.trans ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ ↦ rodemich_plane_ineq hd2 hm (rodemichSlice C j ℓ z)
    -- Step 3: evaluate the total slice sum and cancel the strictly positive factor.
    have hrhs_eval : (∑ j : Fin n, ∑ ℓ ∈ Finset.univ.erase j, ∑ z : Fin n → Fin m,
          (2 * (m : ℤ) ^ 2 + 2 * d * ((d : ℤ) - 1) * m * (rodemichSlice C j ℓ z).card)) =
        2 * ((d : ℤ) + 1) * d * m ^ 2 * m ^ n +
          2 * ((d : ℤ) + 1) * d ^ 2 * ((d : ℤ) - 1) * m ^ 3 * C.card := by
      have inner_eq : ∀ j : Fin n, ∀ ℓ ∈ Finset.univ.erase j,
          (∑ z : Fin n → Fin m,
            (2 * (m : ℤ) ^ 2 + 2 * d * ((d : ℤ) - 1) * m * (rodemichSlice C j ℓ z).card)) =
          2 * (m : ℤ) ^ 2 * m ^ n + 2 * d * ((d : ℤ) - 1) * m ^ 3 * C.card := fun j ℓ hℓ ↦ by
        have hjℓ : j ≠ ℓ := (Finset.ne_of_mem_erase hℓ).symm
        have hslice_sum : (∑ z : Fin n → Fin m, ((rodemichSlice C j ℓ z).card : ℤ)) =
            (C.card : ℤ) * m ^ 2 := by exact_mod_cast sum_card_rodemichSlice C hjℓ
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, hslice_sum]
        push_cast; ring
      have mid_eq : ∀ j : Fin n,
          (∑ ℓ ∈ Finset.univ.erase j, ∑ z : Fin n → Fin m,
            (2 * (m : ℤ) ^ 2 + 2 * d * ((d : ℤ) - 1) * m * (rodemichSlice C j ℓ z).card)) =
          d * (2 * (m : ℤ) ^ 2 * m ^ n + 2 * d * ((d : ℤ) - 1) * m ^ 3 * C.card) := fun j ↦ by
        rw [Finset.sum_congr rfl (inner_eq j), Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
          show n - 1 = d from rfl, nsmul_eq_mul]
      have hn_cast : (n : ℤ) = d + 1 := by omega
      rw [Finset.sum_congr rfl fun j _ ↦ mid_eq j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hn_cast]
      ring
    rw [hrhs_eval] at hdouble
    have hpow : (m : ℤ) ^ n = m * m ^ d := by rw [hnd, pow_succ']
    have hfactor_le : (2 * ((d : ℤ) + 1) * d * ((d : ℤ) - 1) * m ^ 3) * (m : ℤ) ^ d ≤
        (2 * ((d : ℤ) + 1) * d * ((d : ℤ) - 1) * m ^ 3) * (d * C.card) := by
      rw [hpow] at hdouble; linarith
    have hK_pos : (0 : ℤ) < 2 * ((d : ℤ) + 1) * d * ((d : ℤ) - 1) * m ^ 3 := by
      have hd_sub : (0 : ℤ) < (d : ℤ) - 1 := by omega
      have hm_pos : (0 : ℤ) < m := by omega
      positivity
    exact_mod_cast le_of_mul_le_mul_left hfactor_le hK_pos

/-- Real-division form of Rodemich's rook-domain bound: for `2 ≤ n` and `1 ≤ m`,
`m ^ (n - 1) / (n - 1) ≤ dominationNumber (uniformHammingGraph n m)`. -/
theorem div_pred_le_dominationNumber_uniformHammingGraph {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (m : ℝ) ^ (n - 1) / ((n - 1 : ℕ) : ℝ) ≤
      (dominationNumber (uniformHammingGraph n m) : ℝ) := by
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  rw [div_le_iff₀ hpos, mul_comm]
  exact_mod_cast pow_le_pred_mul_dominationNumber_uniformHammingGraph hn hm

/-- Combined Rodemich and sphere-covering lower bound on the domination number of $H(n, m)$: for
`2 ≤ n` and `1 ≤ m`,
`max (m ^ (n - 1) / (n - 1)) (m ^ n / ((m - 1) * n + 1)) ≤ γ(H(n, m))`. -/
theorem max_rodemich_sphere_le_dominationNumber_uniformHammingGraph {n m : ℕ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) :
    max ((m : ℝ) ^ (n - 1) / ((n - 1 : ℕ) : ℝ))
      ((m : ℝ) ^ n / (((m - 1) * n + 1 : ℕ) : ℝ)) ≤
      (dominationNumber (uniformHammingGraph n m) : ℝ) :=
  max_le (div_pred_le_dominationNumber_uniformHammingGraph hn hm)
    (div_degree_succ_le_dominationNumber_uniformHammingGraph hm)

/-- Any vertex subset `S` of `uniformHammingGraph n m` (`2 ≤ n`, `1 ≤ m`) whose cardinality
strictly exceeds `m ^ n - max (m ^ (n - 1) / (n - 1)) (m ^ n / ((m - 1) * n + 1))` induces a
subgraph of full maximum degree `(m - 1) * n`. -/
theorem maxDegree_induce_uniformHammingGraph_eq_of_sub_max_lt_card {n m : ℕ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) {S : Finset (Fin n → Fin m)}
    [DecidableRel ((uniformHammingGraph n m).induce (S : Set (Fin n → Fin m))).Adj]
    (hS : (m : ℝ) ^ n -
      max ((m : ℝ) ^ (n - 1) / (n - 1 : ℝ))
        ((m : ℝ) ^ n / (((m - 1) * n + 1 : ℕ) : ℝ)) < (S.card : ℝ)) :
    ((uniformHammingGraph n m).induce (S : Set (Fin n → Fin m))).maxDegree = (m - 1) * n := by
  have : Nonempty (Fin n → Fin m) := ⟨fun _ ↦ ⟨0, hm⟩⟩
  have hn_cast : (n - 1 : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hn_cast] at hS
  have hmax := max_rodemich_sphere_le_dominationNumber_uniformHammingGraph hn hm
  have hcard_univ : Fintype.card (Fin n → Fin m) = m ^ n := by simp [Fintype.card_pi]
  have hdom_le : dominationNumber (uniformHammingGraph n m) ≤ m ^ n :=
    (dominationNumber_le_card (uniformHammingGraph n m)).trans_eq hcard_univ
  have hreal :
      (((m ^ n - dominationNumber (uniformHammingGraph n m) : ℕ) : ℝ)) < (S.card : ℝ) := by
    rw [Nat.cast_sub hdom_le, Nat.cast_pow]; linarith
  have hnat :
      Fintype.card (Fin n → Fin m) - dominationNumber (uniformHammingGraph n m) < S.card := by
    rw [hcard_univ]; exact_mod_cast hreal
  exact maxDegree_induce_eq_of_sub_dominationNumber_lt_card (uniformHammingGraph n m)
    (isRegularOfDegree_uniformHammingGraph n m) hnat

end RodemichBound

/-! ### 5. Exact Domination Numbers Comparing Rook-Domain and Sphere-Covering Bounds -/

section SmallHammingDomination

/-- Exact domination number `γ(H(3, 3)) = 5`: Rodemich's rook-domain bound gives `9 ≤ 2 * γ`
(`5 ≤ γ`, strictly sharper than the sphere-covering bound `27 ≤ 7 * γ`), matched by the explicit
`5`-word ternary covering code `{![0,0,0], ![1,1,1], ![1,2,2], ![2,1,2], ![2,2,1]}`. -/
theorem dominationNumber_uniformHammingGraph_three_three :
    dominationNumber (uniformHammingGraph 3 3) = 5 := by
  refine le_antisymm ?_ ?_
  · let C : Finset (Fin 3 → Fin 3) :=
      {![0, 0, 0], ![1, 1, 1], ![1, 2, 2], ![2, 1, 2], ![2, 2, 1]}
    have hdom : (uniformHammingGraph 3 3).IsDominatingSet (C : Set (Fin 3 → Fin 3)) := by
      rw [isDominatingSet_iff]
      intro u
      change u ∈ C ∨ ∃ v ∈ C, (uniformHammingGraph 3 3).Adj u v
      revert u
      decide
    have hcard : C.card = 5 := by decide
    exact (dominationNumber_le_of_isDominatingSet (uniformHammingGraph 3 3) hdom).trans_eq hcard
  · have hrod := pow_le_pred_mul_dominationNumber_uniformHammingGraph (n := 3) (m := 3)
      (by decide) (by decide)
    omega

/-- Exact domination number `γ(H(4, 2)) = 4`: the sphere-covering bound gives `16 ≤ 5 * γ`
(`4 ≤ γ`, strictly sharper than Rodemich's bound `8 ≤ 3 * γ`), matched by the `4`-word binary
covering code `{![0,0,0,0], ![0,0,0,1], ![1,1,1,0], ![1,1,1,1]}`. -/
theorem dominationNumber_uniformHammingGraph_four_two :
    dominationNumber (uniformHammingGraph 4 2) = 4 := by
  refine le_antisymm ?_ ?_
  · let C : Finset (Fin 4 → Fin 2) :=
      {![0, 0, 0, 0], ![0, 0, 0, 1], ![1, 1, 1, 0], ![1, 1, 1, 1]}
    have hdom : (uniformHammingGraph 4 2).IsDominatingSet (C : Set (Fin 4 → Fin 2)) := by
      rw [isDominatingSet_iff]
      intro u
      change u ∈ C ∨ ∃ v ∈ C, (uniformHammingGraph 4 2).Adj u v
      revert u
      decide
    have hcard : C.card = 4 := by decide
    exact (dominationNumber_le_of_isDominatingSet (uniformHammingGraph 4 2) hdom).trans_eq hcard
  · have hsph := pow_le_mul_dominationNumber_uniformHammingGraph (n := 4) (m := 2) (by decide)
    omega

end SmallHammingDomination

end PaperLib.SimpleGraph
