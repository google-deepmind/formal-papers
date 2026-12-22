/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Nordhaus–Gaddum Inequalities for Graph Coloring, Cliques, and Independence

This module formalizes, under standard Lean axioms, the classical Nordhaus–Gaddum (1956)
inequalities bounding the sum and product of the chromatic numbers of a simple graph `G` and its
complement `Gᶜ`, together with complementary degree identities, derived quadratic inequalities,
clique and independence number corollaries, the simultaneous-equality characterization, and
explicit sharpness witnesses on `⊤`, `⊥`, `cycleGraph 4`, and the self-complementary `5`-cycle
`cycleGraph 5`.

## Main definitions

* `SimpleGraph.cycleGraphFiveComplIso`: explicit self-complementarity graph isomorphism
  `(cycleGraph 5)ᶜ ≃g cycleGraph 5` given by multiplication by `2` in `Fin 5`.

## Main results

* **Complementary degree and extremal degree identities**:
  `SimpleGraph.degree_add_degree_compl_add_one`, `SimpleGraph.degree_add_degree_compl`,
  `SimpleGraph.maxDegree_add_minDegree_compl_add_one`,
  `SimpleGraph.minDegree_add_maxDegree_compl_add_one`.
* **Color-class clique bounds and Nordhaus–Gaddum product lower bounds**:
  `SimpleGraph.Coloring.isClique_compl_colorClass`,
  `SimpleGraph.Coloring.card_colorClass_le_toNat_chromaticNumber_compl`,
  `SimpleGraph.Coloring.injective_prod_compl`,
  `SimpleGraph.card_le_toNat_chromaticNumber_mul_toNat_chromaticNumber_compl`,
  `SimpleGraph.card_le_chromaticNumber_mul_chromaticNumber_compl`,
  `SimpleGraph.natCard_le_toNat_chromaticNumber_mul_toNat_chromaticNumber_compl`,
  `SimpleGraph.enatCard_le_chromaticNumber_mul_chromaticNumber_compl`,
  `SimpleGraph.card_le_sq_toNat_chromaticNumber_of_iso_compl`.
* **Critical neighbor-color degree counting and Nordhaus–Gaddum sum upper bounds**:
  `SimpleGraph.le_degree_of_not_colorable_of_colorable_induce_compl_singleton`,
  `SimpleGraph.toNat_chromaticNumber_add_toNat_chromaticNumber_compl_le_card_add_one`,
  `SimpleGraph.chromaticNumber_add_chromaticNumber_compl_le_card_add_one`,
  `SimpleGraph.toNat_chromaticNumber_add_toNat_chromaticNumber_compl_le_natCard_add_one`,
  `SimpleGraph.chromaticNumber_add_chromaticNumber_compl_le_enatCard_add_one`,
  `SimpleGraph.two_mul_toNat_chromaticNumber_le_card_add_one_of_iso_compl`.
* **Derived quadratic bounds and clique/independence corollaries**:
  `SimpleGraph.four_mul_card_le_sq_toNat_chromaticNumber_add_compl`,
  `SimpleGraph.four_mul_natCard_le_sq_toNat_chromaticNumber_add_compl`,
  `SimpleGraph.four_mul_toNat_chromaticNumber_mul_compl_le_sq_card_add_one`,
  `SimpleGraph.toNat_chromaticNumber_mul_compl_le_div_four_sq_card_add_one`,
  `SimpleGraph.cliqueNum_add_cliqueNum_compl_le_card_add_one`,
  `SimpleGraph.cliqueNum_add_cliqueNum_compl_le_natCard_add_one`,
  `SimpleGraph.cliqueNum_add_indepNum_le_card_add_one`,
  `SimpleGraph.cliqueNum_add_indepNum_le_natCard_add_one`.
* **Simultaneous equality characterization and sharpness witnesses**:
  `SimpleGraph.nordhaus_gaddum_sum_and_mul_eq_iff`, `SimpleGraph.nordhaus_gaddum_sharp_top`,
  `SimpleGraph.nordhaus_gaddum_sharp_bot`, `SimpleGraph.chromaticNumber_compl_cycleGraph_four`,
  `SimpleGraph.nordhaus_gaddum_product_sharp_cycleGraph_four`,
  `SimpleGraph.chromaticNumber_compl_cycleGraph_five`,
  `SimpleGraph.nordhaus_gaddum_sum_sharp_cycleGraph_five`,
  `SimpleGraph.nordhaus_gaddum_product_upper_sharp_cycleGraph_five`,
  `SimpleGraph.cliqueNum_mul_indepNum_lt_card_cycleGraph_five`.

## References

* E. A. Nordhaus and J. W. Gaddum, *On Complementary Graphs*,
  The American Mathematical Monthly **63**(3) (1956), 175–177.
  DOI: `10.2307/2306658`.
* R. C. Brigham and R. D. Dutton, *On clique covers and independence numbers of graphs*,
  Discrete Mathematics **44**(2) (1983), 139–144.
  DOI: `10.1016/0012-365x(83)90054-7`.
* G. Chartrand and P. Zhang, *Chromatic Graph Theory*,
  Chapman and Hall/CRC, 2008. ISBN `9780429438868`.
  DOI: `10.1201/9780429438868`.
* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017. ISBN `9783662536216`.
  DOI: `10.1007/978-3-662-53622-3`.
* Saieed Akbari, Arash Beikmohammadi, Sandi Klavžar, Nazanin Movarraei, *On the Chromatic Vertex
  Stability Number of Graphs*, arXiv:2108.12994 (2021) (source licensed under CC BY 4.0).

## Tags

simple graph, chromatic number, graph complement, Nordhaus–Gaddum inequality, clique number,
independence number, self-complementary graph
-/

public section

namespace SimpleGraph

/-! ### 1. Complement Degree and Extremal Degree Identities -/

section ComplementDegrees

variable {V : Type*}

/-- For every vertex `v` of a finite simple graph `G`, the degrees of `v` in `G` and in the
complement `Gᶜ` satisfy `G.degree v + Gᶜ.degree v + 1 = Fintype.card V`. -/
theorem degree_add_degree_compl_add_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (v : V) :
    G.degree v + Gᶜ.degree v + 1 = Fintype.card V := by
  have hlt := G.degree_lt_card_verts v
  have hc := G.degree_compl v
  omega

/-- For every vertex `v` of a finite simple graph `G`, the degrees of `v` in `G` and in `Gᶜ`
sum to `Fintype.card V - 1`. -/
theorem degree_add_degree_compl [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (v : V) :
    G.degree v + Gᶜ.degree v = Fintype.card V - 1 := by
  have h := G.degree_add_degree_compl_add_one v
  omega

/-- On a nonempty finite vertex type `V`, the maximum degree of `G` and the minimum degree of `Gᶜ`
satisfy `G.maxDegree + Gᶜ.minDegree + 1 = Fintype.card V`. -/
theorem maxDegree_add_minDegree_compl_add_one [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    G.maxDegree + Gᶜ.minDegree + 1 = Fintype.card V := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hmin := Gᶜ.minDegree_le_degree v
    have hsum := G.degree_add_degree_compl_add_one v
    omega
  · obtain ⟨w, hw⟩ := Gᶜ.exists_minimal_degree_vertex
    have hmax := G.degree_le_maxDegree w
    have hsum := G.degree_add_degree_compl_add_one w
    omega

/-- On a nonempty finite vertex type `V`, the minimum degree of `G` and the maximum degree of `Gᶜ`
satisfy `G.minDegree + Gᶜ.maxDegree + 1 = Fintype.card V`. -/
theorem minDegree_add_maxDegree_compl_add_one [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    G.minDegree + Gᶜ.maxDegree + 1 = Fintype.card V := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := Gᶜ.exists_maximal_degree_vertex
    have hmin := G.minDegree_le_degree v
    have hsum := G.degree_add_degree_compl_add_one v
    omega
  · obtain ⟨w, hw⟩ := G.exists_minimal_degree_vertex
    have hmax := Gᶜ.degree_le_maxDegree w
    have hsum := G.degree_add_degree_compl_add_one w
    omega

end ComplementDegrees

/-! ### 2. Color-Class Clique Bounds and Nordhaus–Gaddum Product Lower Bounds -/

section ProductLowerBounds

variable {V : Type*}

private lemma chromaticNumber_ne_top_of_finite [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≠ ⊤ := by
  have : Fintype V := Fintype.ofFinite V
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card

private lemma natCast_toNat_chromaticNumber_of_finite [Finite V] (G : SimpleGraph V) :
    (G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber :=
  ENat.natCast_toNat (chromaticNumber_ne_top_of_finite G)

/-- Every color class `C.colorClass c` of a proper coloring `C` of `G` is a clique in the
complement graph `Gᶜ`. -/
theorem Coloring.isClique_compl_colorClass {G : SimpleGraph V} {α : Type*}
    (C : G.Coloring α) (c : α) : Gᶜ.IsClique (C.colorClass c) :=
  (G.isClique_compl).mpr (C.isIndepSet_colorClass c)

/-- In a proper coloring `C` of a finite simple graph `G`, the cardinality of each color class is
at most `Gᶜ.chromaticNumber.toNat`. -/
theorem Coloring.card_colorClass_le_toNat_chromaticNumber_compl [Fintype V] {G : SimpleGraph V}
    {α : Type*} [DecidableEq α] (C : G.Coloring α) (c : α) :
    (C.colorClass c).toFinset.card ≤ Gᶜ.chromaticNumber.toNat := by
  have hcl : Gᶜ.IsClique ((C.colorClass c).toFinset : Set V) := by
    simpa [Set.coe_toFinset] using C.isClique_compl_colorClass c
  have hle : ((C.colorClass c).toFinset.card : ℕ∞) ≤ Gᶜ.chromaticNumber :=
    IsClique.card_le_chromaticNumber hcl
  rwa [← natCast_toNat_chromaticNumber_of_finite Gᶜ, Nat.cast_le] at hle

/-- Given a proper coloring `c₁` of `G` and a proper coloring `c₂` of `Gᶜ`, the product map
`v ↦ (c₁ v, c₂ v)` is injective. -/
theorem Coloring.injective_prod_compl {G : SimpleGraph V} {α β : Type*}
    (c₁ : G.Coloring α) (c₂ : Gᶜ.Coloring β) :
    Function.Injective (fun v : V ↦ (c₁ v, c₂ v)) := by
  intro u w heq
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq
  by_contra hne
  by_cases hadj : G.Adj u w
  · exact c₁.valid hadj h₁
  · exact c₂.valid ⟨hne, hadj⟩ h₂

/-- **Nordhaus–Gaddum product lower bound (`ℕ` form on `Fintype`)**: every finite simple graph `G`
satisfies `Fintype.card V ≤ G.chromaticNumber.toNat * Gᶜ.chromaticNumber.toNat`. -/
theorem card_le_toNat_chromaticNumber_mul_toNat_chromaticNumber_compl [Fintype V]
    (G : SimpleGraph V) :
    Fintype.card V ≤ G.chromaticNumber.toNat * Gᶜ.chromaticNumber.toNat := by
  classical
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := C) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  calc ∑ i : Fin G.chromaticNumber.toNat, (Finset.univ.filter fun v : V ↦ C v = i).card
      ≤ ∑ _i : Fin G.chromaticNumber.toNat, Gᶜ.chromaticNumber.toNat := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hset : (Finset.univ.filter fun v : V ↦ C v = i) = (C.colorClass i).toFinset := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]; rfl
        rw [hset]
        exact C.card_colorClass_le_toNat_chromaticNumber_compl i
    _ = G.chromaticNumber.toNat * Gᶜ.chromaticNumber.toNat := by simp

/-- **Nordhaus–Gaddum product lower bound (`ℕ∞` form on `Fintype`)**: every finite simple graph `G`
satisfies `(Fintype.card V : ℕ∞) ≤ G.chromaticNumber * Gᶜ.chromaticNumber`. -/
theorem card_le_chromaticNumber_mul_chromaticNumber_compl [Fintype V] (G : SimpleGraph V) :
    (Fintype.card V : ℕ∞) ≤ G.chromaticNumber * Gᶜ.chromaticNumber := by
  rw [← natCast_toNat_chromaticNumber_of_finite G,
    ← natCast_toNat_chromaticNumber_of_finite Gᶜ, ← Nat.cast_mul, Nat.cast_le]
  exact G.card_le_toNat_chromaticNumber_mul_toNat_chromaticNumber_compl

/-- **Nordhaus–Gaddum product lower bound (`Nat.card` form on `Finite`)**: every simple graph `G`
on a finite vertex type `V` satisfies
`Nat.card V ≤ G.chromaticNumber.toNat * Gᶜ.chromaticNumber.toNat`. -/
theorem natCard_le_toNat_chromaticNumber_mul_toNat_chromaticNumber_compl [Finite V]
    (G : SimpleGraph V) :
    Nat.card V ≤ G.chromaticNumber.toNat * Gᶜ.chromaticNumber.toNat := by
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact G.card_le_toNat_chromaticNumber_mul_toNat_chromaticNumber_compl

/-- **Nordhaus–Gaddum product lower bound on arbitrary vertex types**: for any simple graph `G` on
a (possibly infinite) vertex type `V`, `ENat.card V ≤ G.chromaticNumber * Gᶜ.chromaticNumber`. -/
theorem enatCard_le_chromaticNumber_mul_chromaticNumber_compl (G : SimpleGraph V) :
    ENat.card V ≤ G.chromaticNumber * Gᶜ.chromaticNumber := by
  by_cases hfin : Finite V
  · have : Fintype V := Fintype.ofFinite V
    simpa [ENat.card_eq_coe_fintype_card] using G.card_le_chromaticNumber_mul_chromaticNumber_compl
  · have hinf : Infinite V := not_finite_iff_infinite.mp hfin
    have hne : ¬ IsEmpty V := not_isEmpty_iff.mpr hinf.nonempty
    have h0G : G.chromaticNumber ≠ 0 := mt chromaticNumber_eq_zero_iff.mp hne
    have h0Gc : Gᶜ.chromaticNumber ≠ 0 := mt chromaticNumber_eq_zero_iff.mp hne
    by_cases htopG : G.chromaticNumber = ⊤
    · simp [htopG, ENat.top_mul h0Gc]
    · by_cases htopGc : Gᶜ.chromaticNumber = ⊤
      · simp [htopGc, ENat.mul_top h0G]
      · obtain ⟨c₁⟩ := G.colorable_of_chromaticNumber_ne_top htopG
        obtain ⟨c₂⟩ := Gᶜ.colorable_of_chromaticNumber_ne_top htopGc
        exact (hinf.not_finite
          (Finite.of_injective _ (Coloring.injective_prod_compl c₁ c₂))).elim

/-- For any finite self-complementary simple graph (`Gᶜ ≃g G`),
`Fintype.card V ≤ G.chromaticNumber.toNat ^ 2`. -/
theorem card_le_sq_toNat_chromaticNumber_of_iso_compl [Fintype V] {G : SimpleGraph V}
    (e : Gᶜ ≃g G) : Fintype.card V ≤ G.chromaticNumber.toNat ^ 2 := by
  have h := G.card_le_toNat_chromaticNumber_mul_toNat_chromaticNumber_compl
  rwa [chromaticNumber_congr e, ← sq] at h

end ProductLowerBounds

/-! ### 3. Critical Neighbor-Color Counting and Nordhaus–Gaddum Sum Upper Bounds -/

section SumUpperBounds

variable {V : Type*}

private lemma compl_induce_set (G : SimpleGraph V) (S : Set V) :
    (G.induce S)ᶜ = Gᶜ.induce S := by
  ext x y; simp [compl_adj, Subtype.ext_iff]

private lemma colorable_add_one_of_colorable_induce_compl_singleton {G : SimpleGraph V} {v : V}
    {k : ℕ} (hc : (G.induce ({v}ᶜ : Set V)).Colorable k) : G.Colorable (k + 1) := by
  classical
  obtain ⟨C⟩ := hc
  refine ⟨Coloring.mk
    (fun x ↦ if hx : x = v then Fin.last k else (C ⟨x, hx⟩).castSucc) ?_⟩
  intro x y hxy
  split_ifs with hx hy hy
  · exact absurd (hx.trans hy.symm) (G.ne_of_adj hxy)
  · exact (Fin.castSucc_lt_last _).ne'
  · exact (Fin.castSucc_lt_last _).ne
  · exact (Fin.castSucc_injective k).ne (C.valid hxy)

private lemma toNat_chromaticNumber_le_of_colorable [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Colorable k) : G.chromaticNumber.toNat ≤ k := by
  have hle : G.chromaticNumber ≤ (k : ℕ∞) := hc.chromaticNumber_le
  rwa [← natCast_toNat_chromaticNumber_of_finite G, Nat.cast_le] at hle

/-- **Critical neighbor-color degree lower bound**: if deleting a vertex `v` from a finite simple
graph `G` leaves a `k`-colorable induced subgraph while `G` itself is not `k`-colorable, then `v`
has at least `k` neighbors in `G` (`k ≤ G.degree v`). -/
theorem le_degree_of_not_colorable_of_colorable_induce_compl_singleton [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {k : ℕ}
    (hnc : ¬ G.Colorable k) (hc : (G.induce ({v}ᶜ : Set V)).Colorable k) :
    k ≤ G.degree v := by
  classical
  obtain ⟨C⟩ := hc
  let ψ : G.neighborFinset v → Fin k := fun w ↦
    C ⟨w.val, (G.ne_of_adj ((mem_neighborFinset G v w.val).mp w.property)).symm⟩
  have hsurj : Function.Surjective ψ := fun i₀ ↦ by
    by_contra hmiss
    push Not at hmiss
    refine hnc ⟨Coloring.mk (fun x ↦ if hx : x = v then i₀ else C ⟨x, hx⟩) ?_⟩
    intro x y hxy
    split_ifs with hx hy hy
    · exact absurd (hx.trans hy.symm) (G.ne_of_adj hxy)
    · exact fun heq ↦ hmiss ⟨y, (mem_neighborFinset G v y).mpr (hx ▸ hxy)⟩ heq.symm
    · exact fun heq ↦ hmiss ⟨x, (mem_neighborFinset G v x).mpr (hy ▸ hxy.symm)⟩ heq
    · exact C.valid hxy
  have hcard := Fintype.card_le_of_surjective ψ hsurj
  rwa [Fintype.card_fin, Fintype.card_coe, G.card_neighborFinset_eq_degree v] at hcard

private lemma sum_upper_ind :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (G : SimpleGraph W),
      Fintype.card W = n → G.chromaticNumber.toNat + Gᶜ.chromaticNumber.toNat ≤ n + 1
  | 0, W, _, G, hcard => by
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    simp [chromaticNumber_eq_zero_of_isEmpty]
  | n + 1, W, _, G, hcard => by
    classical
    -- Step 1: delete an arbitrary vertex `v` and apply the induction hypothesis to `G - v`.
    obtain ⟨v⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    let S : Set W := {v}ᶜ
    have hcardS : Fintype.card S = n := by
      have hc : Fintype.card S = Fintype.card W - 1 := by
        rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton, Finset.card_compl,
          Finset.card_singleton]
      omega
    have hih := sum_upper_ind n (G.induce S) hcardS
    rw [compl_induce_set] at hih
    set k := (G.induce S).chromaticNumber.toNat
    set l := (Gᶜ.induce S).chromaticNumber.toNat
    have hck : (G.induce S).Colorable k := (G.induce S).colorable_chromaticNumber_of_fintype
    have hcl : (Gᶜ.induce S).Colorable l := (Gᶜ.induce S).colorable_chromaticNumber_of_fintype
    -- Step 2: reinserting `v` increases each chromatic number by at most `1`.
    have hGk1 : G.chromaticNumber.toNat ≤ k + 1 :=
      toNat_chromaticNumber_le_of_colorable
        (colorable_add_one_of_colorable_induce_compl_singleton hck)
    have hGcl1 : Gᶜ.chromaticNumber.toNat ≤ l + 1 :=
      toNat_chromaticNumber_le_of_colorable
        (colorable_add_one_of_colorable_induce_compl_singleton hcl)
    -- Step 3: if both chromatic numbers increase, critical degree bounds force `k + l ≤ n`.
    by_cases hGk : G.Colorable k
    · have hle := toNat_chromaticNumber_le_of_colorable hGk; omega
    · by_cases hGcl : Gᶜ.Colorable l
      · have hle := toNat_chromaticNumber_le_of_colorable hGcl; omega
      · have hdegG := le_degree_of_not_colorable_of_colorable_induce_compl_singleton hGk hck
        have hdegGc := le_degree_of_not_colorable_of_colorable_induce_compl_singleton hGcl hcl
        have hdegSum := G.degree_add_degree_compl_add_one v
        omega

/-- **Nordhaus–Gaddum sum upper bound (`ℕ` form on `Fintype`)**: every finite simple graph `G`
satisfies `G.chromaticNumber.toNat + Gᶜ.chromaticNumber.toNat ≤ Fintype.card V + 1`. -/
theorem toNat_chromaticNumber_add_toNat_chromaticNumber_compl_le_card_add_one [Fintype V]
    (G : SimpleGraph V) :
    G.chromaticNumber.toNat + Gᶜ.chromaticNumber.toNat ≤ Fintype.card V + 1 :=
  sum_upper_ind (Fintype.card V) G rfl

/-- **Nordhaus–Gaddum sum upper bound (`ℕ∞` form on `Fintype`)**: every finite simple graph `G`
satisfies `G.chromaticNumber + Gᶜ.chromaticNumber ≤ (Fintype.card V : ℕ∞) + 1`. -/
theorem chromaticNumber_add_chromaticNumber_compl_le_card_add_one [Fintype V]
    (G : SimpleGraph V) :
    G.chromaticNumber + Gᶜ.chromaticNumber ≤ (Fintype.card V : ℕ∞) + 1 := by
  rw [← natCast_toNat_chromaticNumber_of_finite G,
    ← natCast_toNat_chromaticNumber_of_finite Gᶜ]
  exact_mod_cast G.toNat_chromaticNumber_add_toNat_chromaticNumber_compl_le_card_add_one

/-- **Nordhaus–Gaddum sum upper bound (`Nat.card` form on `Finite`)**: every simple graph `G` on a
finite vertex type `V` satisfies
`G.chromaticNumber.toNat + Gᶜ.chromaticNumber.toNat ≤ Nat.card V + 1`. -/
theorem toNat_chromaticNumber_add_toNat_chromaticNumber_compl_le_natCard_add_one [Finite V]
    (G : SimpleGraph V) :
    G.chromaticNumber.toNat + Gᶜ.chromaticNumber.toNat ≤ Nat.card V + 1 := by
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact G.toNat_chromaticNumber_add_toNat_chromaticNumber_compl_le_card_add_one

/-- **Nordhaus–Gaddum sum upper bound on arbitrary vertex types**: for any simple graph `G` on a
(possibly infinite) vertex type `V`, `G.chromaticNumber + Gᶜ.chromaticNumber ≤ ENat.card V + 1`. -/
theorem chromaticNumber_add_chromaticNumber_compl_le_enatCard_add_one (G : SimpleGraph V) :
    G.chromaticNumber + Gᶜ.chromaticNumber ≤ ENat.card V + 1 := by
  by_cases hfin : Finite V
  · have : Fintype V := Fintype.ofFinite V
    simpa [ENat.card_eq_coe_fintype_card] using
      G.chromaticNumber_add_chromaticNumber_compl_le_card_add_one
  · have : Infinite V := not_finite_iff_infinite.mp hfin
    simp

/-- For any finite self-complementary simple graph (`Gᶜ ≃g G`),
`2 * G.chromaticNumber.toNat ≤ Fintype.card V + 1`. -/
theorem two_mul_toNat_chromaticNumber_le_card_add_one_of_iso_compl [Fintype V]
    {G : SimpleGraph V} (e : Gᶜ ≃g G) :
    2 * G.chromaticNumber.toNat ≤ Fintype.card V + 1 := by
  have h := G.toNat_chromaticNumber_add_toNat_chromaticNumber_compl_le_card_add_one
  rwa [chromaticNumber_congr e, ← two_mul] at h

end SumUpperBounds

/-! ### 4. Derived Quadratic Bounds and Clique / Independence Corollaries -/

section QuadraticAndCliqueBounds

variable {V : Type*}

private lemma four_mul_le_sq_add (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  have haux : ∀ x d : ℕ, 4 * (x * (x + d)) ≤ (x + (x + d)) ^ 2 := fun x d ↦ by
    have hsq : (x + (x + d)) ^ 2 = 4 * (x * (x + d)) + d * d := by grind
    omega
  rcases le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; exact haux a d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    rw [Nat.mul_comm (b + d) b, Nat.add_comm (b + d) b]; exact haux b d

/-- **Nordhaus–Gaddum quadratic sum lower bound (`Fintype` form)**: every finite simple graph `G`
satisfies `4 * Fintype.card V ≤ (G.chromaticNumber.toNat + Gᶜ.chromaticNumber.toNat) ^ 2`. -/
theorem four_mul_card_le_sq_toNat_chromaticNumber_add_compl [Fintype V] (G : SimpleGraph V) :
    4 * Fintype.card V ≤ (G.chromaticNumber.toNat + Gᶜ.chromaticNumber.toNat) ^ 2 :=
  (Nat.mul_le_mul_left 4 G.card_le_toNat_chromaticNumber_mul_toNat_chromaticNumber_compl).trans
    (four_mul_le_sq_add G.chromaticNumber.toNat Gᶜ.chromaticNumber.toNat)

/-- **Nordhaus–Gaddum quadratic sum lower bound (`Nat.card` form)**: every simple graph `G` on a
finite vertex type `V` satisfies
`4 * Nat.card V ≤ (G.chromaticNumber.toNat + Gᶜ.chromaticNumber.toNat) ^ 2`. -/
theorem four_mul_natCard_le_sq_toNat_chromaticNumber_add_compl [Finite V] (G : SimpleGraph V) :
    4 * Nat.card V ≤ (G.chromaticNumber.toNat + Gᶜ.chromaticNumber.toNat) ^ 2 := by
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact G.four_mul_card_le_sq_toNat_chromaticNumber_add_compl

/-- **Nordhaus–Gaddum quadratic product upper bound**: every finite simple graph `G` satisfies
`4 * (G.chromaticNumber.toNat * Gᶜ.chromaticNumber.toNat) ≤ (Fintype.card V + 1) ^ 2`. -/
theorem four_mul_toNat_chromaticNumber_mul_compl_le_sq_card_add_one [Fintype V]
    (G : SimpleGraph V) :
    4 * (G.chromaticNumber.toNat * Gᶜ.chromaticNumber.toNat) ≤ (Fintype.card V + 1) ^ 2 :=
  (four_mul_le_sq_add G.chromaticNumber.toNat Gᶜ.chromaticNumber.toNat).trans
    (Nat.pow_le_pow_left G.toNat_chromaticNumber_add_toNat_chromaticNumber_compl_le_card_add_one 2)

/-- **Nordhaus–Gaddum floor product upper bound**: every finite simple graph `G` satisfies
`G.chromaticNumber.toNat * Gᶜ.chromaticNumber.toNat ≤ (Fintype.card V + 1) ^ 2 / 4`. -/
theorem toNat_chromaticNumber_mul_compl_le_div_four_sq_card_add_one [Fintype V]
    (G : SimpleGraph V) :
    G.chromaticNumber.toNat * Gᶜ.chromaticNumber.toNat ≤ (Fintype.card V + 1) ^ 2 / 4 := by
  have h := G.four_mul_toNat_chromaticNumber_mul_compl_le_sq_card_add_one; omega

/-- **Complementary clique-number sum upper bound (`Fintype` form)**: every finite simple graph `G`
satisfies `G.cliqueNum + Gᶜ.cliqueNum ≤ Fintype.card V + 1`. -/
theorem cliqueNum_add_cliqueNum_compl_le_card_add_one [Fintype V] (G : SimpleGraph V) :
    G.cliqueNum + Gᶜ.cliqueNum ≤ Fintype.card V + 1 := by
  have h : ((G.cliqueNum + Gᶜ.cliqueNum : ℕ) : ℕ∞) ≤ ((Fintype.card V + 1 : ℕ) : ℕ∞) :=
    calc ((G.cliqueNum + Gᶜ.cliqueNum : ℕ) : ℕ∞)
        = (G.cliqueNum : ℕ∞) + (Gᶜ.cliqueNum : ℕ∞) := Nat.cast_add _ _
      _ ≤ G.chromaticNumber + Gᶜ.chromaticNumber :=
          add_le_add G.cliqueNum_le_chromaticNumber Gᶜ.cliqueNum_le_chromaticNumber
      _ ≤ (Fintype.card V : ℕ∞) + 1 := G.chromaticNumber_add_chromaticNumber_compl_le_card_add_one
      _ = ((Fintype.card V + 1 : ℕ) : ℕ∞) := rfl
  exact Nat.cast_le.mp h

/-- **Complementary clique-number sum upper bound (`Nat.card` form)**: every simple graph `G` on a
finite vertex type `V` satisfies `G.cliqueNum + Gᶜ.cliqueNum ≤ Nat.card V + 1`. -/
theorem cliqueNum_add_cliqueNum_compl_le_natCard_add_one [Finite V] (G : SimpleGraph V) :
    G.cliqueNum + Gᶜ.cliqueNum ≤ Nat.card V + 1 := by
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]; exact G.cliqueNum_add_cliqueNum_compl_le_card_add_one

/-- **Clique-plus-independence sum upper bound (`Fintype` form)**: every finite simple graph `G`
satisfies `G.cliqueNum + G.indepNum ≤ Fintype.card V + 1`. -/
theorem cliqueNum_add_indepNum_le_card_add_one [Fintype V] (G : SimpleGraph V) :
    G.cliqueNum + G.indepNum ≤ Fintype.card V + 1 := by
  rw [← G.cliqueNum_compl]; exact G.cliqueNum_add_cliqueNum_compl_le_card_add_one

/-- **Clique-plus-independence sum upper bound (`Nat.card` form)**: every simple graph `G` on a
finite vertex type `V` satisfies `G.cliqueNum + G.indepNum ≤ Nat.card V + 1`. -/
theorem cliqueNum_add_indepNum_le_natCard_add_one [Finite V] (G : SimpleGraph V) :
    G.cliqueNum + G.indepNum ≤ Nat.card V + 1 := by
  rw [← G.cliqueNum_compl]; exact G.cliqueNum_add_cliqueNum_compl_le_natCard_add_one

end QuadraticAndCliqueBounds

/-! ### 5. Simultaneous Equality Characterization, Self-Complementary `C₅`, and Sharpness -/

section SharpnessAndCycleWitnesses

variable {V : Type*}

/-- **Simultaneous Nordhaus–Gaddum equality characterization**: on a nonempty finite vertex type
`V`, a simple graph `G` simultaneously attains both `χ(G) + χ(Gᶜ) = |V| + 1` and
`χ(G) * χ(Gᶜ) = |V|` if and only if `G = ⊤` or `G = ⊥`. -/
theorem nordhaus_gaddum_sum_and_mul_eq_iff [Fintype V] [Nonempty V] {G : SimpleGraph V} :
    (G.chromaticNumber.toNat + Gᶜ.chromaticNumber.toNat = Fintype.card V + 1 ∧
      G.chromaticNumber.toNat * Gᶜ.chromaticNumber.toNat = Fintype.card V) ↔
      (G = ⊤ ∨ G = ⊥) := by
  constructor
  · rintro ⟨hsum, hmul⟩
    have hne : ¬ IsEmpty V := not_isEmpty_iff.mpr ‹Nonempty V›
    have hne0 (H : SimpleGraph V) : H.chromaticNumber.toNat ≠ 0 := fun h0 ↦
      hne (chromaticNumber_eq_zero_iff.mp
        (by rw [← natCast_toNat_chromaticNumber_of_finite H, h0, Nat.cast_zero]))
    have ha0 := hne0 G
    have hb0 := hne0 Gᶜ
    obtain ⟨a', ha'⟩ : ∃ a', G.chromaticNumber.toNat = a' + 1 :=
      ⟨G.chromaticNumber.toNat - 1, by omega⟩
    obtain ⟨b', hb'⟩ : ∃ b', Gᶜ.chromaticNumber.toNat = b' + 1 :=
      ⟨Gᶜ.chromaticNumber.toNat - 1, by omega⟩
    rw [ha', hb'] at hsum hmul
    have hexp : (a' + 1) * (b' + 1) = a' * b' + a' + b' + 1 := by grind
    have hprod0 : a' * b' = 0 := by omega
    rcases mul_eq_zero.mp hprod0 with rfl | rfl
    · right
      exact (chromaticNumber_eq_one_iff.mp
        (by rw [← natCast_toNat_chromaticNumber_of_finite G, ha']; rfl)).1
    · left
      have hGc : Gᶜ = ⊥ := (chromaticNumber_eq_one_iff.mp
        (by rw [← natCast_toNat_chromaticNumber_of_finite Gᶜ, hb']; rfl)).1
      rw [← compl_compl G, hGc, compl_bot]
  · rintro (rfl | rfl)
    · simp [chromaticNumber_top, compl_top, chromaticNumber_bot]
    · simp [chromaticNumber_bot, compl_bot, chromaticNumber_top, add_comm]

/-- For every nonzero `n : ℕ`, the complete graph `(⊤ : SimpleGraph (Fin n))` simultaneously
attains both the Nordhaus–Gaddum sum upper bound `n + 1` and product lower bound `n`. -/
theorem nordhaus_gaddum_sharp_top (n : ℕ) [NeZero n] :
    (⊤ : SimpleGraph (Fin n)).chromaticNumber.toNat +
        (⊤ : SimpleGraph (Fin n))ᶜ.chromaticNumber.toNat = n + 1 ∧
      (⊤ : SimpleGraph (Fin n)).chromaticNumber.toNat *
        (⊤ : SimpleGraph (Fin n))ᶜ.chromaticNumber.toNat = n := by
  simpa [Fintype.card_fin] using
    (nordhaus_gaddum_sum_and_mul_eq_iff (G := (⊤ : SimpleGraph (Fin n)))).mpr (Or.inl rfl)

/-- For every nonzero `n : ℕ`, the edgeless graph `(⊥ : SimpleGraph (Fin n))` simultaneously
attains both the Nordhaus–Gaddum sum upper bound `n + 1` and product lower bound `n`. -/
theorem nordhaus_gaddum_sharp_bot (n : ℕ) [NeZero n] :
    (⊥ : SimpleGraph (Fin n)).chromaticNumber.toNat +
        (⊥ : SimpleGraph (Fin n))ᶜ.chromaticNumber.toNat = n + 1 ∧
      (⊥ : SimpleGraph (Fin n)).chromaticNumber.toNat *
        (⊥ : SimpleGraph (Fin n))ᶜ.chromaticNumber.toNat = n := by
  simpa [Fintype.card_fin] using
    (nordhaus_gaddum_sum_and_mul_eq_iff (G := (⊥ : SimpleGraph (Fin n)))).mpr (Or.inr rfl)

/-- The complement of the `4`-cycle `cycleGraph 4` has chromatic number `2`. -/
theorem chromaticNumber_compl_cycleGraph_four : (cycleGraph 4)ᶜ.chromaticNumber = 2 := by
  refine le_antisymm ?_ (two_le_chromaticNumber_of_adj (by decide : (cycleGraph 4)ᶜ.Adj 0 2))
  have hvalid : ∀ u v : Fin 4, (cycleGraph 4)ᶜ.Adj u v → u.val / 2 ≠ v.val / 2 := by decide
  exact Colorable.chromaticNumber_le (n := 2)
    ⟨Coloring.mk (fun u : Fin 4 ↦ ⟨u.val / 2, by omega⟩) fun {u v} huv heq ↦
      hvalid u v huv (congrArg Fin.val heq)⟩

/-- **Non-complete, non-edgeless product-bound sharpness witness (`C₄`)**: `cycleGraph 4` is
neither `⊥` nor `⊤` and attains equality in the Nordhaus–Gaddum product lower bound
`(cycleGraph 4).chromaticNumber.toNat * (cycleGraph 4)ᶜ.chromaticNumber.toNat = 4`. -/
theorem nordhaus_gaddum_product_sharp_cycleGraph_four :
    (cycleGraph 4) ≠ ⊥ ∧ (cycleGraph 4) ≠ ⊤ ∧
      (cycleGraph 4).chromaticNumber.toNat * (cycleGraph 4)ᶜ.chromaticNumber.toNat = 4 := by
  refine ⟨fun h ↦ by simpa [h] using (by decide : (cycleGraph 4).Adj 0 1),
    fun h ↦ (by decide : ¬ (cycleGraph 4).Adj 0 2) (by rw [h]; decide), ?_⟩
  rw [chromaticNumber_cycleGraph_of_even 4 (by decide) (by decide),
    chromaticNumber_compl_cycleGraph_four]
  rfl

/-- Explicit self-complementarity isomorphism `(cycleGraph 5)ᶜ ≃g cycleGraph 5` given by
multiplication by `2` in `Fin 5` (with inverse multiplication by `3`). -/
@[expose]
def cycleGraphFiveComplIso : (cycleGraph 5)ᶜ ≃g cycleGraph 5 where
  toFun i := 2 * i
  invFun i := 3 * i
  left_inv i := (by decide : ∀ x : Fin 5, 3 * (2 * x) = x) i
  right_inv i := (by decide : ∀ x : Fin 5, 2 * (3 * x) = x) i
  map_rel_iff' {i j} :=
    (by decide : ∀ a b : Fin 5, (cycleGraph 5).Adj (2 * a) (2 * b) ↔ (cycleGraph 5)ᶜ.Adj a b) i j

/-- Definitional expansion of the underlying function of `SimpleGraph.cycleGraphFiveComplIso`. -/
lemma cycleGraphFiveComplIso_def :
    (cycleGraphFiveComplIso : Fin 5 → Fin 5) = fun i ↦ 2 * i := rfl

/-- Evaluation of `SimpleGraph.cycleGraphFiveComplIso` on a vertex `i : Fin 5`. -/
@[simp, grind =]
theorem cycleGraphFiveComplIso_apply (i : Fin 5) :
    cycleGraphFiveComplIso i = 2 * i := rfl

/-- Evaluation of `SimpleGraph.cycleGraphFiveComplIso.symm` on a vertex `i : Fin 5`. -/
@[simp, grind =]
theorem cycleGraphFiveComplIso_symm_apply (i : Fin 5) :
    cycleGraphFiveComplIso.symm i = 3 * i := rfl

/-- By self-complementarity (`cycleGraphFiveComplIso`), `(cycleGraph 5)ᶜ` has chromatic number
`3`. -/
theorem chromaticNumber_compl_cycleGraph_five : (cycleGraph 5)ᶜ.chromaticNumber = 3 :=
  (chromaticNumber_congr cycleGraphFiveComplIso).trans
    (chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide))

/-- **Non-complete, non-edgeless sum-bound sharpness witness (`C₅`)**: the self-complementary
`5`-cycle `cycleGraph 5` is neither `⊥` nor `⊤` and attains equality in the Nordhaus–Gaddum sum
upper bound `(cycleGraph 5).chromaticNumber.toNat + (cycleGraph 5)ᶜ.chromaticNumber.toNat = 6`. -/
theorem nordhaus_gaddum_sum_sharp_cycleGraph_five :
    (cycleGraph 5) ≠ ⊥ ∧ (cycleGraph 5) ≠ ⊤ ∧
      (cycleGraph 5).chromaticNumber.toNat + (cycleGraph 5)ᶜ.chromaticNumber.toNat = 6 := by
  refine ⟨fun h ↦ by simpa [h] using (by decide : (cycleGraph 5).Adj 0 1),
    fun h ↦ (by decide : ¬ (cycleGraph 5).Adj 0 2) (by rw [h]; decide), ?_⟩
  rw [chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide),
    chromaticNumber_compl_cycleGraph_five]
  rfl

/-- `cycleGraph 5` also attains equality in the Nordhaus–Gaddum quadratic product upper bound
`4 * (χ(C₅) * χ(C₅ᶜ)) = (|V(C₅)| + 1) ^ 2 = 36`. -/
theorem nordhaus_gaddum_product_upper_sharp_cycleGraph_five :
    4 * ((cycleGraph 5).chromaticNumber.toNat * (cycleGraph 5)ᶜ.chromaticNumber.toNat) =
      (Fintype.card (Fin 5) + 1) ^ 2 := by
  rw [chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide),
    chromaticNumber_compl_cycleGraph_five, Fintype.card_fin]
  rfl

/-- Concrete separation witness on `cycleGraph 5`: replacing `χ(G)` and `χ(Gᶜ)` by `ω(G)` and
`ω(Gᶜ) = α(G)` violates the Nordhaus–Gaddum product lower bound
(`ω(C₅) * α(C₅) = 4 < 5 = Fintype.card (Fin 5)`). -/
theorem cliqueNum_mul_indepNum_lt_card_cycleGraph_five :
    (cycleGraph 5).cliqueNum * (cycleGraph 5).indepNum < Fintype.card (Fin 5) := by
  have hcl_le : ∀ G : SimpleGraph (Fin 5),
      (∀ x y z : Fin 5, G.Adj x y → G.Adj x z → ¬ G.Adj y z) → G.cliqueNum ≤ 2 :=
    fun G hnotri ↦ by
      obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
      by_contra hlt
      obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq (n := 3) (by rw [hs.card_eq]; omega)
      have hcl : G.IsClique t := hs.isClique.subset hts
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht3
      exact hnotri a b c (hcl (by simp) (by simp) hab) (hcl (by simp) (by simp) hac)
        (hcl (by simp) (by simp) hbc)
  have hmul : (cycleGraph 5).cliqueNum * (cycleGraph 5).indepNum ≤ 2 * 2 :=
    Nat.mul_le_mul (hcl_le _ (by decide)) (by rw [← cliqueNum_compl]; exact hcl_le _ (by decide))
  rw [Fintype.card_fin]; omega

end SharpnessAndCycleWitnesses

end SimpleGraph
