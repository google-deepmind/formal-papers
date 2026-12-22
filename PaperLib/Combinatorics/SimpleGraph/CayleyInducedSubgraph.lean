module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Cayley

import PaperLib.Combinatorics.BooleanFunction.HypercubeSubgraph

/-!
# Induced Subgraphs of Hypercubes, Abelian Cayley Graphs, and Uniform Hamming Graphs

This module proves induced subgraph maximum-degree lower bounds for the Boolean hypercube $Q_n$,
symmetric finite abelian Cayley graphs, and uniform $m$-ary Hamming graphs $H(n, m)$ under
standard Lean axioms:

1. **Huang's (2019) hypercube induced subgraph bounds**: building on
   `PaperLib.SimpleGraph.sqrt_le_maxDegree_induce_hypercubeGraph_finset_of_card_gt`, every subset
   $S \subseteq \Omega_n$ with $2 |S| > 2^n$ contains a vertex with at least $\sqrt{n}$ hypercube
   neighbors in $S$, forcing
   `Nat.ceil (Real.sqrt (n : ℝ)) ≤ ((hypercubeGraph n).induce S).maxDegree`.
2. **Potechin–Tsang (2020) abelian Cayley and uniform Hamming induced subgraph bounds**: for any
   finite additive commutative group $G$, symmetric loop-free generating finset $s \subseteq G$,
   and vertex subset $U \subseteq G$ with $|G| < 2 |U|$, the induced subgraph of
   `SimpleGraph.addCayley` on $U$ has maximum degree at least $\sqrt{|s| / 2}$. Identifying
   `SimpleGraph.uniformHammingGraph` for $m \ge 1$ with an additive Cayley graph on
   `Fin n → Fin m` yields the uniform Hamming bound
   $\sqrt{(m - 1) n / 2} \le \Delta(H(n, m)[U])$ whenever $m^n < 2 |U|$.

## Main results

- `PaperLib.SimpleGraph.exists_mem_sqrt_le_card_neighborFinset_inter_hypercubeGraph`,
  `PaperLib.SimpleGraph.ceil_sqrt_le_maxDegree_induce_hypercubeGraph`: Huang's induced hypercube
  subgraph vertex-witness and ceiling maximum-degree theorems.
- `PaperLib.SimpleGraph.sqrt_div_two_le_maxDegree_induce_addCayley`: Potechin–Tsang induced
  subgraph maximum-degree lower bound for symmetric finite abelian Cayley graphs.
- `PaperLib.SimpleGraph.uniformHammingGraph_eq_addCayley`,
  `PaperLib.SimpleGraph.sqrt_le_maxDegree_induce_uniformHammingGraph_of_half_lt`: additive Cayley
  realization and density-$1/2$ induced subgraph maximum-degree bound for uniform Hamming graphs.

## References

* H. Huang, *Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture*,
  Ann. of Math. (2) 190 (2019), no. 3, 949–955.
* N. Alon and K. Zheng, *Unitary signings and induced subgraphs of Cayley graphs of
  $\mathbb{Z}_2^n$*, Adv. Comb. (2020), Paper No. 9.
* A. Potechin and H. Y. Tsang, *A conjecture on induced subgraphs of Cayley graphs*,
  arXiv:2003.13166 (2020).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Huang's Induced Hypercube Subgraph Bounds -/

section HypercubeSubgraph

private lemma degree_induce_finset_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) [DecidableRel (G.induce (S : Set V)).Adj]
    (u : (S : Set V)) :
    (G.induce (S : Set V)).degree u = (G.neighborFinset u.val ∩ S).card := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (w : (S : Set V)) _ ↦ w.val) ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G u.val w.val).mpr ((mem_neighborFinset _ u w).mp hw), w.property⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro x hx
    obtain ⟨hadj, hxS⟩ := Finset.mem_inter.mp hx
    exact ⟨⟨x, hxS⟩, (mem_neighborFinset _ u ⟨x, hxS⟩).mpr ((mem_neighborFinset G u.val x).mp hadj),
      rfl⟩

/-- **Huang's Induced Hypercube Subgraph Theorem (Vertex Form)**: every subset `S` of
`Fin n → Bool` with `2 ^ n < 2 * S.card` contains a vertex `u ∈ S` with at least `√n` hypercube
neighbors inside `S`. -/
theorem exists_mem_sqrt_le_card_neighborFinset_inter_hypercubeGraph {n : ℕ}
    {S : Finset (Fin n → Bool)} (hS : 2 ^ n < 2 * S.card) :
    ∃ u ∈ S, Real.sqrt (n : ℝ) ≤ (((hypercubeGraph n).neighborFinset u ∩ S).card : ℝ) := by
  have hne : S.Nonempty := Finset.card_pos.mp (by have : 0 < 2 ^ n := Nat.two_pow_pos n; omega)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨u, hu⟩ := hne
    exact ⟨u, hu, by simp⟩
  · have hS' : 2 ^ (n - 1) < S.card := by
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      omega
    have hmax := sqrt_le_maxDegree_induce_hypercubeGraph_finset_of_card_gt hn S hS'
    have : Nonempty (S : Set (Fin n → Bool)) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    obtain ⟨u, hu⟩ :=
      ((hypercubeGraph n).induce (S : Set (Fin n → Bool))).exists_maximal_degree_vertex
    refine ⟨u.val, u.property, ?_⟩
    rw [← degree_induce_finset_eq (hypercubeGraph n) S u, ← hu]
    exact hmax

private theorem sqrt_le_maxDegree_induce_hypercubeGraph_aux {n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : 2 ^ n < 2 * S.card) :
    Real.sqrt (n : ℝ) ≤ (((hypercubeGraph n).induce (S : Set (Fin n → Bool))).maxDegree : ℝ) := by
  obtain ⟨u, hu, hdeg⟩ := exists_mem_sqrt_le_card_neighborFinset_inter_hypercubeGraph hS
  refine hdeg.trans ?_
  rw [← degree_induce_finset_eq (hypercubeGraph n) S ⟨u, hu⟩]
  exact_mod_cast ((hypercubeGraph n).induce (S : Set (Fin n → Bool))).degree_le_maxDegree ⟨u, hu⟩

/-- **Huang's Induced Hypercube Subgraph Theorem (Ceiling Form)**: every induced subgraph of
`hypercubeGraph n` on a subset `S` with `2 ^ n < 2 * S.card` has maximum degree at least `⌈√n⌉`. -/
theorem ceil_sqrt_le_maxDegree_induce_hypercubeGraph {n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : 2 ^ n < 2 * S.card) :
    Nat.ceil (Real.sqrt (n : ℝ)) ≤
      ((hypercubeGraph n).induce (S : Set (Fin n → Bool))).maxDegree :=
  Nat.ceil_le.mpr (sqrt_le_maxDegree_induce_hypercubeGraph_aux hS)

end HypercubeSubgraph

/-! ### 2. Potechin–Tsang (2020) Abelian Cayley and Uniform Hamming Induced Subgraph Bounds -/

section PotechinTsangAbelianCayley

private lemma exists_negClass_reps {G : Type*} [AddCommGroup G] (s : Finset G) :
    ∃ (D : ℕ) (g : Fin D → G),
      s.card ≤ 2 * D ∧
      (∀ r : Fin D, g r ∈ s) ∧
      (∀ r₁ r₂ : Fin D, r₁ ≠ r₂ → g r₁ ≠ g r₂ ∧ g r₁ ≠ -g r₂) := by
  classical
  let pairs : Finset (Finset G) := s.image (fun x ↦ ({x, -x} : Finset G))
  have hsub : s ⊆ pairs.biUnion id := fun x hx ↦
    Finset.mem_biUnion.mpr ⟨{x, -x}, Finset.mem_image_of_mem _ hx, by simp⟩
  have hcard_le : s.card ≤ 2 * pairs.card := by
    calc
      s.card ≤ (pairs.biUnion id).card := Finset.card_le_card hsub
      _ ≤ ∑ P ∈ pairs, P.card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ pairs, 2 := Finset.sum_le_sum fun P hP ↦ by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hP
        exact Finset.card_le_two
      _ = 2 * pairs.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
  let D := pairs.card
  let eP : Fin D ≃ pairs := pairs.equivFin.symm
  have hex : ∀ r : Fin D, ∃ x ∈ s, (eP r).val = ({x, -x} : Finset G) := fun r ↦ by
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (eP r).property
    exact ⟨x, hx, heq.symm⟩
  choose g hg_mem hg_pair using hex
  refine ⟨D, g, hcard_le, hg_mem, fun r₁ r₂ hne ↦ ⟨fun heq ↦ hne ?_, fun hneg ↦ hne ?_⟩⟩
  · exact eP.injective (Subtype.ext (by rw [hg_pair r₁, hg_pair r₂, heq]))
  · exact eP.injective
      (Subtype.ext (by rw [hg_pair r₁, hg_pair r₂, hneg, neg_neg, Finset.pair_comm]))

private lemma cosetPhi_update_not_eq {G : Type*} [AddCommGroup G] {D : ℕ} (g : Fin D → G)
    (x₀ : G) (z : Fin D → Bool) (r : Fin D) :
    (x₀ + ∑ k : Fin D, if Function.update z r (!z r) k then g k else 0) =
      (x₀ + ∑ k : Fin D, if z k then g k else 0) + if z r then -g r else g r := by
  have hsum_z : (∑ k : Fin D, if z k then g k else 0) =
      (if z r then g r else 0) + ∑ k ∈ Finset.univ.erase r, if z k then g k else 0 :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)).symm
  have hsum_flip : (∑ k : Fin D, if Function.update z r (!z r) k then g k else 0) =
      (if Function.update z r (!z r) r then g r else 0) +
        ∑ k ∈ Finset.univ.erase r, if z k then g k else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hsum_flip, hsum_z, Function.update_self]
  cases z r <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    zero_add] <;> abel_nf

/-- **Potechin–Tsang (2020) Abelian Cayley Graph Induced Subgraph Bound**: for any finite additive
commutative group `G`, symmetric loop-free generating finset `s ⊆ G` (`0 ∉ s` and `-g ∈ s` for all
`g ∈ s`), and vertex subset `U ⊆ G` with `Fintype.card G < 2 * U.card`, the induced subgraph
`(addCayley (s : Set G)).induce (U : Set G)` has maximum degree at least `√(s.card / 2)`. -/
theorem sqrt_div_two_le_maxDegree_induce_addCayley
    {G : Type*} [AddCommGroup G] [Fintype G] {s : Finset G}
    (hs0 : (0 : G) ∉ s) (hsinv : ∀ g ∈ s, -g ∈ s) {U : Finset G}
    [DecidableRel ((addCayley (s : Set G)).induce (U : Set G)).Adj]
    (hU : Fintype.card G < 2 * U.card) :
    Real.sqrt ((s.card : ℝ) / 2) ≤
      (((addCayley (s : Set G)).induce (U : Set G)).maxDegree : ℝ) := by
  classical
  -- Step 1: pick representatives of unordered `{x, -x}` pairs and average over hypercube cosets.
  obtain ⟨D, g, hs_card, hg_mem, hg_disj⟩ := exists_negClass_reps s
  let φ : G → (Fin D → Bool) → G := fun x₀ z ↦ x₀ + ∑ r : Fin D, if z r then g r else 0
  let W : G → Finset (Fin D → Bool) := fun x₀ ↦ Finset.univ.filter fun z ↦ φ x₀ z ∈ U
  have hsum_W : (∑ x₀ : G, (W x₀).card) = 2 ^ D * U.card := by
    simp_rw [W, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ z : Fin D → Bool,
        (∑ x₀ : G, if φ x₀ z ∈ U then 1 else 0) = U.card := fun z ↦ by
      set cz := ∑ r : Fin D, if z r then g r else 0
      have heq : (∑ x₀ : G, if x₀ + cz ∈ U then 1 else 0) =
          ∑ y : G, if y ∈ U then 1 else 0 :=
        Equiv.sum_comp (Equiv.addRight cz) fun y : G ↦ if y ∈ U then 1 else 0
      change (∑ x₀ : G, if x₀ + cz ∈ U then 1 else 0) = U.card
      rw [heq, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      smul_eq_mul]
  have hsum_lt : (∑ _x₀ : G, 2 ^ D) < ∑ x₀ : G, 2 * (W x₀).card := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum, hsum_W]
    have hpow_pos : 0 < 2 ^ D := by positivity
    nlinarith
  obtain ⟨x₀, -, hx₀_gt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  obtain ⟨z, hzW, hz_deg⟩ := exists_mem_sqrt_le_card_neighborFinset_inter_hypercubeGraph hx₀_gt
  have hzU : φ x₀ z ∈ U := (Finset.mem_filter.mp hzW).2
  -- Step 2: inject hypercube neighbors of `z` in `W x₀` into Cayley neighbors of `φ x₀ z` in `U`.
  set N := (hypercubeGraph D).neighborFinset z ∩ W x₀
  let u₀ : (U : Set G) := ⟨φ x₀ z, hzU⟩
  have hadj_flip : ∀ r : Fin D,
      (addCayley (s : Set G)).Adj (φ x₀ z) (φ x₀ (Function.update z r (!z r))) := fun r ↦ by
    have hstep := cosetPhi_update_not_eq g x₀ z r
    set d := if z r then -g r else g r
    have hd_mem : d ∈ s := by
      dsimp only [d]; split_ifs
      · exact hsinv (g r) (hg_mem r)
      · exact hg_mem r
    have hd_ne0 : d ≠ 0 := fun h0 ↦ hs0 (h0 ▸ hd_mem)
    rw [addCayley_adj]
    refine ⟨fun heq ↦ hd_ne0 ?_, Or.inl ?_⟩
    · have hzero : φ x₀ z + 0 = φ x₀ z + d := by
        rw [add_zero]; conv_lhs => rw [heq]
        exact hstep
      exact (add_left_cancel hzero).symm
    · have hsub : -(φ x₀ z) + φ x₀ (Function.update z r (!z r)) = d := by
        dsimp only [φ]; rw [hstep, neg_add_cancel_left]
      exact hsub ▸ hd_mem
  let toNbr : {z' : Fin D → Bool // z' ∈ N} →
      ((addCayley (s : Set G)).induce (U : Set G)).neighborFinset u₀ := fun z' ↦ by
    refine ⟨⟨φ x₀ z'.val, (Finset.mem_filter.mp (Finset.mem_inter.mp z'.property).2).2⟩, ?_⟩
    rw [mem_neighborFinset, induce_adj]
    obtain ⟨r, hr⟩ := hypercubeGraph_adj_iff_exists_update_not.mp
      ((mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp z'.property).1)
    change (addCayley (s : Set G)).Adj (φ x₀ z) (φ x₀ z'.val)
    rw [hr]
    exact hadj_flip r
  have htoNbr_inj : Function.Injective toNbr := by
    intro z₁ z₂ h
    have hφ : φ x₀ z₁.val = φ x₀ z₂.val := congrArg (fun w ↦ w.val.val) h
    obtain ⟨r₁, hr₁⟩ := hypercubeGraph_adj_iff_exists_update_not.mp
      ((mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp z₁.property).1)
    obtain ⟨r₂, hr₂⟩ := hypercubeGraph_adj_iff_exists_update_not.mp
      ((mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp z₂.property).1)
    have hr_eq : r₁ = r₂ := by
      by_contra hne
      have hd_eq : (if z r₁ then -g r₁ else g r₁) = (if z r₂ then -g r₂ else g r₂) := by
        have h₁ := cosetPhi_update_not_eq g x₀ z r₁
        have h₂ := cosetPhi_update_not_eq g x₀ z r₂
        exact add_left_cancel (h₁.symm.trans ((hr₁ ▸ hr₂ ▸ hφ).trans h₂))
      obtain ⟨hne_pos, hne_neg⟩ := hg_disj r₁ r₂ hne
      cases hz₁ : z r₁ <;> cases hz₂ : z r₂ <;>
        simp only [hz₁, hz₂, ↓reduceIte, Bool.false_eq_true] at hd_eq
      · exact hne_pos hd_eq
      · exact hne_neg hd_eq
      · exact hne_neg (by rw [← neg_neg (g r₁), hd_eq])
      · exact hne_pos (neg_inj.mp hd_eq)
    exact Subtype.ext (by rw [hr₁, hr₂, hr_eq])
  have hN_le_max : N.card ≤ ((addCayley (s : Set G)).induce (U : Set G)).maxDegree := by
    refine (?_ : N.card ≤ ((addCayley (s : Set G)).induce (U : Set G)).degree u₀).trans
      (((addCayley (s : Set G)).induce (U : Set G)).degree_le_maxDegree u₀)
    rw [← card_neighborFinset_eq_degree, ← Fintype.card_coe N,
      ← Fintype.card_coe (((addCayley (s : Set G)).induce (U : Set G)).neighborFinset u₀)]
    exact Fintype.card_le_of_injective toNbr htoNbr_inj
  have hsqrt_le : Real.sqrt ((s.card : ℝ) / 2) ≤ Real.sqrt (D : ℝ) := by
    refine Real.sqrt_le_sqrt ?_
    have hcast : (s.card : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hs_card
    linarith
  exact (hsqrt_le.trans hz_deg).trans (Nat.cast_le.mpr hN_le_max)

/-- For `m ≥ 1` (`[NeZero m]`), `uniformHammingGraph n m` coincides with the additive Cayley graph
on `Fin n → Fin m` generated by all nonzero single-coordinate vectors `Pi.single i a`
(`i : Fin n`, `a ≠ 0`). -/
theorem uniformHammingGraph_eq_addCayley (n m : ℕ) [NeZero m] :
    uniformHammingGraph n m =
      addCayley ((Finset.univ.biUnion fun i : Fin n ↦
        ((Finset.univ : Finset (Fin m)).erase 0).image (Pi.single i) :
          Finset (Fin n → Fin m)) : Set (Fin n → Fin m)) := by
  set s : Finset (Fin n → Fin m) := Finset.univ.biUnion fun i : Fin n ↦
    ((Finset.univ : Finset (Fin m)).erase 0).image (Pi.single i)
  have hmem_s : ∀ v : Fin n → Fin m,
      v ∈ s ↔ ∃ (i : Fin n) (a : Fin m), a ≠ 0 ∧ Pi.single i a = v :=
    fun v ↦ by simp [s]
  ext x y
  rw [uniformHammingGraph_adj, addCayley_adj]
  refine ⟨fun ⟨i, hne, heq⟩ ↦ ⟨fun hxy ↦ hne (congrFun hxy i), Or.inl ?_⟩,
    fun ⟨_, hor⟩ ↦ ?_⟩
  · rw [Finset.mem_coe, hmem_s]
    refine ⟨i, y i - x i, sub_ne_zero.mpr hne.symm, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simp [sub_eq_neg_add]
    · simp [Pi.single_eq_of_ne hji, heq j hji]
  · rcases hor with hxy | hyx
    · obtain ⟨i, a, ha, hsingle⟩ := (hmem_s (-x + y)).mp hxy
      refine ⟨i, fun hxi ↦ ha (by simpa [hxi] using congrFun hsingle i), fun j hj ↦ ?_⟩
      have hval := congrFun hsingle j
      simp only [Pi.single_eq_of_ne hj, Pi.add_apply, Pi.neg_apply] at hval
      exact neg_add_eq_zero.mp hval.symm
    · obtain ⟨i, a, ha, hsingle⟩ := (hmem_s (-y + x)).mp hyx
      refine ⟨i, fun hxi ↦ ha (by simpa [hxi] using congrFun hsingle i), fun j hj ↦ ?_⟩
      have hval := congrFun hsingle j
      simp only [Pi.single_eq_of_ne hj, Pi.add_apply, Pi.neg_apply] at hval
      exact (neg_add_eq_zero.mp hval.symm).symm

/-- **Induced Subgraph Maximum-Degree Bound for Uniform Hamming Graphs**: for `1 ≤ m` and any
vertex subset `U ⊆ Fin n → Fin m` with `m ^ n < 2 * U.card`, the induced subgraph
`(uniformHammingGraph n m).induce (U : Set (Fin n → Fin m))` has maximum degree at least
`√((m - 1) * n / 2)`. -/
theorem sqrt_le_maxDegree_induce_uniformHammingGraph_of_half_lt {n m : ℕ} (hm : 1 ≤ m)
    {U : Finset (Fin n → Fin m)}
    [DecidableRel ((uniformHammingGraph n m).induce (U : Set (Fin n → Fin m))).Adj]
    (hU : m ^ n < 2 * U.card) :
    Real.sqrt ((((m - 1) * n : ℕ) : ℝ) / 2) ≤
      (((uniformHammingGraph n m).induce (U : Set (Fin n → Fin m))).maxDegree : ℝ) := by
  let _ : NeZero m := ⟨by omega⟩
  set s : Finset (Fin n → Fin m) := Finset.univ.biUnion fun i : Fin n ↦
    ((Finset.univ : Finset (Fin m)).erase 0).image (Pi.single i)
  have hs0 : (0 : Fin n → Fin m) ∉ s := by
    intro hmem
    obtain ⟨i, -, himg⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨a, ha, hsingle⟩ := Finset.mem_image.mp himg
    exact (Finset.mem_erase.mp ha).1 (by simpa using congrFun hsingle i)
  have hsinv : ∀ g ∈ s, -g ∈ s := by
    intro g hg
    obtain ⟨i, -, hg_img⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg_img
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr
      ⟨-a, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr ha0, Finset.mem_univ (-a)⟩, ?_⟩⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  have hs_card : s.card = (m - 1) * n := by
    have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun i : Fin n ↦ ((Finset.univ : Finset (Fin m)).erase 0).image (Pi.single i)) :=
      fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
        obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hv₁
        obtain ⟨a₂, -, hv₂_eq⟩ := Finset.mem_image.mp hv₂
        have hval := congrFun hv₂_eq i₁
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
        exact (Finset.mem_erase.mp ha₁).1 hval.symm
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ i : Fin n,
        (((Finset.univ : Finset (Fin m)).erase 0).image
          (Pi.single (M := fun _ : Fin n ↦ Fin m) i)).card = m - 1 := fun i ↦ by
      rw [Finset.card_image_of_injective _
          (Pi.single_injective (M := fun _ : Fin n ↦ Fin m) i),
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hcardG : Fintype.card (Fin n → Fin m) < 2 * U.card := by
    simpa [Fintype.card_pi] using hU
  have hGeq : uniformHammingGraph n m = addCayley (s : Set (Fin n → Fin m)) :=
    uniformHammingGraph_eq_addCayley n m
  let instDecCayley : DecidableRel ((addCayley (s : Set (Fin n → Fin m))).induce
      (U : Set (Fin n → Fin m))).Adj := hGeq ▸ ‹_›
  have hbound := @sqrt_div_two_le_maxDegree_induce_addCayley
    (Fin n → Fin m) _ _ s hs0 hsinv U instDecCayley hcardG
  have hcongr : ∀ (H : SimpleGraph (Fin n → Fin m))
      (_ : H = addCayley (s : Set (Fin n → Fin m)))
      [DecidableRel (H.induce (U : Set (Fin n → Fin m))).Adj],
      (H.induce (U : Set (Fin n → Fin m))).maxDegree =
        @maxDegree (U : Set (Fin n → Fin m))
          ((addCayley (s : Set (Fin n → Fin m))).induce (U : Set (Fin n → Fin m))) _
          instDecCayley := by
    rintro H rfl _
    congr
  rw [← hs_card, hcongr (uniformHammingGraph n m) hGeq]
  exact hbound

private theorem uniformHammingGraph_two_three_induce_witness :
    ∃ U : Finset (Fin 2 → Fin 3),
      U.card = 5 ∧ 3 ^ 2 < 2 * U.card ∧ U ≠ Finset.univ ∧
      ((uniformHammingGraph 2 3).induce (U : Set (Fin 2 → Fin 3))).maxDegree = 2 ∧
      Real.sqrt ((((3 - 1) * 2 : ℕ) : ℝ) / 2) ≤
        (((uniformHammingGraph 2 3).induce (U : Set (Fin 2 → Fin 3))).maxDegree : ℝ) := by
  let mk23 : Fin 3 → Fin 3 → (Fin 2 → Fin 3) := fun a b i ↦ if i = 0 then a else b
  let U : Finset (Fin 2 → Fin 3) :=
    {mk23 0 0, mk23 0 1, mk23 1 1, mk23 1 2, mk23 2 2}
  have hcard : U.card = 5 := by decide
  have hgt : 3 ^ 2 < 2 * U.card := by omega
  have hne_univ : U ≠ Finset.univ := fun h ↦ by
    have : U.card = (Finset.univ : Finset (Fin 2 → Fin 3)).card := congrArg Finset.card h
    simp [hcard, Fintype.card_pi] at this
  have hmax : ((uniformHammingGraph 2 3).induce (U : Set (Fin 2 → Fin 3))).maxDegree = 2 := by
    apply le_antisymm
    · refine maxDegree_le_of_forall_degree_le _ 2 fun v ↦ ?_
      rw [degree_induce_finset_eq]
      revert v
      decide
    · have hmem : mk23 1 1 ∈ U := by decide
      have hdeg2 : ((uniformHammingGraph 2 3).neighborFinset (mk23 1 1) ∩ U).card = 2 := by decide
      refine hdeg2.symm.le.trans ?_
      rw [← degree_induce_finset_eq (uniformHammingGraph 2 3) U ⟨mk23 1 1, hmem⟩]
      exact ((uniformHammingGraph 2 3).induce (U : Set (Fin 2 → Fin 3))).degree_le_maxDegree
        ⟨mk23 1 1, hmem⟩
  exact ⟨U, hcard, hgt, hne_univ, hmax,
    sqrt_le_maxDegree_induce_uniformHammingGraph_of_half_lt (by decide) hgt⟩

end PotechinTsangAbelianCayley

end PaperLib.SimpleGraph
