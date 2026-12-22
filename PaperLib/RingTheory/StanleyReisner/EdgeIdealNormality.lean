module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import PaperLib.Combinatorics.Hypergraph.Transversal
public import PaperLib.RingTheory.Filtration.IntegralClosure
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import PaperLib.RingTheory.StanleyReisner.HochsterConfig
public import PaperLib.RingTheory.StanleyReisner.HypergraphEdgeIdeal

import PaperLib.Combinatorics.Hypergraph.TreeLike
import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
import PaperLib.RingTheory.MvPolynomial.MonomialIntegralClosure

/-!
# Normality of Edge Ideals, Vertex-Cover Ideals, and Associated Primes

This module develops the combinatorial commutative algebra of normal edge ideals, normal
vertex-cover ideals, and associated primes of hypergraph and graph edge ideals over fields:

1. **Simis–Vasconcelos–Villarreal / Gitler–Villarreal normality criterion for edge ideals**:
   `(G.edgeIdeal K).IsNormalIdeal ↔ ¬ G.HasHochsterConfig` over a field `K` and finite `G`,
   proved via LP integral closure and Gallai–Edmonds blowups.
2. **Villarreal bipartite cover-ideal normality and Dupont–Muñoz George–Villarreal duality**:
   every bipartite graph has normal vertex-cover ideal
   (`PaperLib.SimpleGraph.IsBipartite.isNormalIdeal_coverIdeal`), and when `G.indepNum ≤ 2`,
   normality of `G.coverIdeal K` is equivalent to normality of `Gᶜ.edgeIdeal K` and to
   `¬ Gᶜ.HasHochsterConfig`.
3. **Minimal vertex covers and associated primes**:
   `PaperLib.Hypergraph.isMinimalVertexCover_iff_mem_associatedPrimes` and
   `PaperLib.SimpleGraph.isMinimalVertexCover_iff_mem_associatedPrimes`.
4. **Concrete normality and non-normality examples over `ℚ`**:
   `K₃ ⊔ K₃` on `Fin 6`, `C₅` on `Fin 5`, `K₂,₂` on `Fin 4`, and `(C₅ ⊔ C₅)ᶜ` on `Fin 10`
   (`indepNum = 2`).

## Main definitions

- `PaperLib.SimpleGraph.k3DisjUnion`: disjoint union `K₃ ⊔ K₃` on `Fin 6`.
- `PaperLib.SimpleGraph.k22Fin4`: complete bipartite graph `K₂,₂` on `Fin 4`.
- `PaperLib.SimpleGraph.c5DisjUnion`: disjoint union `C₅ ⊔ C₅` on `Fin 10`.

## Main results

- `PaperLib.SimpleGraph.isNormalIdeal_edgeIdeal_iff`,
  `PaperLib.SimpleGraph.not_isNormalIdeal_edgeIdeal_iff`.
- `PaperLib.SimpleGraph.IsBipartite.isNormalIdeal_coverIdeal`,
  `PaperLib.SimpleGraph.isNormalIdeal_coverIdeal_iff_compl_edgeIdeal`,
  `PaperLib.SimpleGraph.isNormalIdeal_coverIdeal_iff_not_compl_hasHochsterConfig`,
  `PaperLib.SimpleGraph.not_isNormalIdeal_coverIdeal_and_indepNum_le_two_imp`.
- `PaperLib.Hypergraph.isMinimalVertexCover_iff_mem_associatedPrimes`,
  `PaperLib.SimpleGraph.isMinimalVertexCover_iff_mem_associatedPrimes`.
- `PaperLib.SimpleGraph.hasHochsterConfig_k3DisjUnion`,
  `PaperLib.SimpleGraph.not_isNormalIdeal_edgeIdeal_k3DisjUnion`,
  `PaperLib.SimpleGraph.not_hasHochsterConfig_cycleGraph_five`,
  `PaperLib.SimpleGraph.isNormalIdeal_edgeIdeal_cycleGraph_five`,
  `PaperLib.SimpleGraph.isBipartite_k22Fin4`,
  `PaperLib.SimpleGraph.isNormalIdeal_coverIdeal_k22Fin4`,
  `PaperLib.SimpleGraph.hasHochsterConfig_c5DisjUnion`,
  `PaperLib.SimpleGraph.indepNum_c5DisjUnion_compl`,
  `PaperLib.SimpleGraph.not_isNormalIdeal_coverIdeal_c5DisjUnion_compl`.

## References

* Aron Simis, Wolmer V. Vasconcelos, and Rafael H. Villarreal, *On the Ideal Theory of Graphs*,
  J. Algebra **167** (1994), 389–416, `doi:10.1006/jabr.1994.1192`.
* Aron Simis, Wolmer V. Vasconcelos, and Rafael H. Villarreal, *The Integral Closure of Subrings
  Associated to Graphs*, J. Algebra **199** (1998), 281–289, `doi:10.1006/jabr.1997.7171`.
* Rafael H. Villarreal, *Monomial Algebras*, Pure and Applied Mathematics, vol. 238,
  Marcel Dekker, New York, 2001, `doi:10.1201/9780824746193`.
* Isidoro Gitler, Enrique Reyes, and Rafael H. Villarreal, *Blowup algebras of ideals of vertex
  covers of bipartite graphs*, Contemp. Math. **376** (2005), 273–279,
  `doi:10.1090/conm/376/06963`.
* Huy Tài Hà and Adam Van Tuyl, *Monomial ideals, edge ideals of hypergraphs, and their graded
  Betti numbers*, J. Algebraic Combin. **27** (2008), 215–245, `doi:10.1007/s10801-007-0079-y`.
* Jürgen Herzog and Takayuki Hibi, *Monomial Ideals*, Graduate Texts in Mathematics, vol. 260,
  Springer, London, 2011, `doi:10.1007/978-0-85729-106-6`.
* Luis A. Dupont, Humberto Muñoz George, and Rafael H. Villarreal, *Normality criteria for
  monomial ideals*, Results Math. **78** (2023).
* Daniel Munoz George, Humberto Muñoz-George, Kevin Muñoz George, *Probabilities of random
  monomial ideals associated to large graphs*, arXiv:2601.06739 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Shared Monomial and Edge-Ideal Helpers -/

section Helpers

private lemma prod_mem_ideal_pow {R ι : Type*} [CommSemiring R] (I : Ideal R)
    (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ∈ I) : (∏ i ∈ s, f i) ∈ I ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s' hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact Ideal.mul_mem_mul (hf i (Finset.mem_insert_self i s'))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma prod_monomial_one_eq {V K ι : Type*} [CommRing K] (s : Finset ι)
    (f : ι → V →₀ ℕ) :
    (∏ i ∈ s, MvPolynomial.monomial (f i) (1 : K)) =
      MvPolynomial.monomial (∑ i ∈ s, f i) (1 : K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s' hi ih =>
    rw [Finset.prod_insert hi, ih, MvPolynomial.monomial_mul_monomial, mul_one,
      Finset.sum_insert hi]

private lemma sum_single_one_apply {V : Type*} [DecidableEq V] (S : Finset V) (v : V) :
    (∑ w ∈ S, (Finsupp.single w 1 : V →₀ ℕ)) v = if v ∈ S then 1 else 0 := by
  rw [sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq S v]

private lemma sum_sigma_ite_eq {V : Type*} [Fintype V] [DecidableEq V] (b : V → ℕ) (v : V) :
    (∑ w : Σ u : V, Fin (b u), if w.1 = v then 1 else 0) = b v := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single v (fun u _ huv ↦ by simp [huv])
    (fun hnot ↦ False.elim (hnot (Finset.mem_univ v)))]
  simp

private lemma isNormalIdeal_of_monomial_pow_mem {V K : Type*} [Finite V] [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hmem : ∀ k : ℕ, 1 ≤ k → ∀ a : V →₀ ℕ,
      MvPolynomial.monomial a (1 : K) ∈ (I ^ k).integralClosureIdeal →
      MvPolynomial.monomial a (1 : K) ∈ I ^ k) : I.IsNormalIdeal := by
  rw [Ideal.isNormalIdeal_iff]
  intro k hk
  rw [Ideal.isIntegrallyClosedIdeal_iff_le,
    ← (hI.pow k).isMonomialIdeal_integralClosureIdeal.monomialUpperSet_subset_iff]
  intro a ha
  rw [SetLike.mem_coe, MvPolynomial.mem_monomialUpperSet_iff] at ha ⊢
  exact hmem k hk a ha

private lemma isMonomialIdeal_edgeIdeal {V K : Type*} [CommSemiring K]
    (G : SimpleGraph V) : MvPolynomial.IsMonomialIdeal (G.edgeIdeal K) :=
  (G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet K ▸
    MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal (ι := V) K
      G.indepLowerSet).isMonomialIdeal

private lemma exists_adj_single_add_eq_of_mem_minimalMonomialExponents {V K : Type*} [Field K]
    {G : SimpleGraph V} {α : V →₀ ℕ}
    (hα : α ∈ MvPolynomial.minimalMonomialExponents (G.edgeIdeal K)) :
    ∃ u v : V, G.Adj u v ∧ α = Finsupp.single u 1 + Finsupp.single v 1 := by
  classical
  have hmem : MvPolynomial.monomial α (1 : K) ∈ G.edgeIdeal K := hα.prop
  rw [mem_edgeIdeal_iff] at hmem
  have hnot_ind := hmem α (by
    rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton])
  rw [isIndepSet_iff, Set.Pairwise] at hnot_ind
  push Not at hnot_ind
  obtain ⟨u, hu, v, hv, hne, hadj⟩ := hnot_ind
  have hu_pos : 1 ≤ α u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hu))
  have hv_pos : 1 ≤ α v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hv))
  have hle : Finsupp.single u 1 + Finsupp.single v 1 ≤ α := fun w ↦ by
    rw [add_apply]
    by_cases hwu : w = u
    · subst hwu; simp [hne, hu_pos]
    · by_cases hwv : w = v
      · subst hwv; simp [Ne.symm hne, hv_pos]
      · simp [hwu, hwv]
  have hmul : MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) (1 : K) =
      MvPolynomial.X u * MvPolynomial.X v := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  exact ⟨u, v, hadj, (hα.eq_of_le (by
    rw [MvPolynomial.mem_monomialUpperSet_iff, hmul]
    exact mul_X_mem_edgeIdeal_of_adj K hadj) hle).symm⟩

private lemma prod_cycle_edges_mem_pow {V K : Type*} [CommRing K] [DecidableEq V]
    {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m) (γ : cycleGraph m ↪g G) :
    (MvPolynomial.squarefreeMonomial K (Finset.univ.image γ)) ^ 2 ∈ (G.edgeIdeal K) ^ m := by
  have hshift : (∏ i : Fin m, (MvPolynomial.X (γ (finSucc hm i)) : MvPolynomial V K)) =
      ∏ i : Fin m, MvPolynomial.X (γ i) := Fintype.prod_equiv (finSuccEquiv hm) _ _ fun _ ↦ rfl
  have himg : (∏ i : Fin m, (MvPolynomial.X (γ i) : MvPolynomial V K)) =
      MvPolynomial.squarefreeMonomial K (Finset.univ.image γ) := by
    rw [MvPolynomial.squarefreeMonomial_def,
      Finset.prod_image (fun a _ b _ hab ↦ γ.injective hab)]
  have hprod_eq : (∏ i : Fin m,
      (MvPolynomial.X (γ i) * MvPolynomial.X (γ (finSucc hm i)) : MvPolynomial V K)) =
      (MvPolynomial.squarefreeMonomial K (Finset.univ.image γ)) ^ 2 := by
    rw [Finset.prod_mul_distrib, hshift, himg, sq]
  rw [← hprod_eq]
  simpa using prod_mem_ideal_pow (G.edgeIdeal K) (Finset.univ : Finset (Fin m))
    (fun i ↦ (MvPolynomial.X (γ i) * MvPolynomial.X (γ (finSucc hm i)) : MvPolynomial V K))
    fun i _ ↦ mul_X_mem_edgeIdeal_of_adj K (γ.map_adj_iff.mpr (cycleGraph_adj_finSucc hm i))

private lemma hochsterConfig_cycle_finsets {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} (c : H.HochsterConfig) :
    Disjoint (Finset.univ.image c.cycle₁) (Finset.univ.image c.cycle₂) ∧
      (Finset.univ.image c.cycle₁).card = c.k₁ ∧ (Finset.univ.image c.cycle₂).card = c.k₂ ∧
      2 * ((c.k₁ + c.k₂) / 2) = c.k₁ + c.k₂ := by
  refine ⟨Finset.disjoint_coe.mp (by
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact c.disjoint), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ c.cycle₁.injective, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ c.cycle₂.injective, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨r, hr⟩ := c.odd_k₁.add_odd c.odd_k₂; omega

end Helpers

/-! ### 2. Gitler–Villarreal Normality Criterion for Edge Ideals -/

section EdgeIdealNormality

private lemma not_isNormalIdeal_edgeIdeal_of_hasHochsterConfig {V K : Type*} [Finite V]
    [Field K] {G : SimpleGraph V} (hc : G.HasHochsterConfig) :
    ¬ (G.edgeIdeal K).IsNormalIdeal := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨c⟩ := hc
  intro hnorm
  -- Step 1: Place `squarefreeMonomial K S` inside `(G.edgeIdeal K ^ k).integralClosureIdeal`.
  let k : ℕ := (c.k₁ + c.k₂) / 2
  have hk_pos : 1 ≤ k := by have h1 := c.three_le_k₁; omega
  let S₁ := Finset.univ.image c.cycle₁
  let S₂ := Finset.univ.image c.cycle₂
  obtain ⟨hdisjS, hS₁_card, hS₂_card, hk2⟩ := hochsterConfig_cycle_finsets c
  let S := S₁ ∪ S₂
  have hmem_pow2 : (MvPolynomial.squarefreeMonomial K S) ^ 2 ∈ ((G.edgeIdeal K) ^ k) ^ 2 := by
    have hun : MvPolynomial.squarefreeMonomial K S =
        MvPolynomial.squarefreeMonomial K S₁ * MvPolynomial.squarefreeMonomial K S₂ := by
      rw [MvPolynomial.squarefreeMonomial_def, MvPolynomial.squarefreeMonomial_def,
        MvPolynomial.squarefreeMonomial_def, Finset.prod_union hdisjS]
    rw [hun, mul_pow, ← pow_mul, show k * 2 = c.k₁ + c.k₂ by omega, pow_add]
    exact Ideal.mul_mem_mul (prod_cycle_edges_mem_pow c.three_le_k₁ c.cycle₁)
      (prod_cycle_edges_mem_pow c.three_le_k₂ c.cycle₂)
  have hmem_pow : MvPolynomial.squarefreeMonomial K S ∈ (G.edgeIdeal K) ^ k :=
    (hnorm.pow_isIntegrallyClosedIdeal k hk_pos).integralClosureIdeal_eq ▸
      Ideal.pow_mem_pow_imp_mem_integralClosureIdeal (by decide : 0 < 2) hmem_pow2
  -- Step 2: Decompose into `k` minimal edge generators with exact total degree `2 * k`.
  let a : V →₀ ℕ := S.sum fun v ↦ Finsupp.single v 1
  have ha_app := sum_single_one_apply S
  rw [MvPolynomial.squarefreeMonomial_eq_monomial K S] at hmem_pow
  obtain ⟨z, hz_le, hz_sum⟩ :=
    ((isMonomialIdeal_edgeIdeal G (K := K)).monomial_mem_pow_iff k a).mp hmem_pow
  choose u_g v_g hadj_g hg_eq using fun g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal K) ↦
    exists_adj_single_add_eq_of_mem_minimalMonomialExponents
      (MvPolynomial.mem_minimalMonomialFinset_iff.mp g.property)
  have hg_sum2 : ∀ g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal K),
      (∑ v : V, g.val v) = 2 := fun g ↦ by
    rw [hg_eq g]
    simp only [add_apply, Finset.sum_add_distrib]
    have h1 : ∀ w : V, (∑ v : V, (Finsupp.single w 1 : V →₀ ℕ) v) = 1 := fun w ↦ by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finsupp.single_apply, Finset.sum_ite_eq' Finset.univ w,
        ite_eq_left (Finset.mem_univ w)]
    rw [h1 (u_g g), h1 (v_g g)]
  have ha_sum : ∑ v : V, a v = 2 * k := by
    have hcongr : ∀ v ∈ (Finset.univ : Finset V), a v = if v ∈ S then 1 else 0 :=
      fun v _ ↦ ha_app v
    have hboole : (∑ v : V, if v ∈ S then 1 else 0) = S.card := by simp
    rw [Finset.sum_congr rfl hcongr, hboole, Finset.card_union_of_disjoint hdisjS,
      hS₁_card, hS₂_card, hk2]
  have hsum_all_eq : ∑ v : V, ∑ g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal K),
      g.val v * z g = 2 * k := by
    have hle : (∑ v : V, ∑ g, g.val v * z g) ≤ 2 * k := ha_sum ▸ Finset.sum_le_sum fun v _ ↦ hz_le v
    have hge : 2 * k ≤ ∑ v : V, ∑ g, g.val v * z g := by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun g _ ↦ by rw [← Finset.sum_mul, hg_sum2 g],
        ← Finset.mul_sum]
      exact Nat.mul_le_mul_left 2 hz_sum
    omega
  have hv_eq : ∀ v : V, ∑ g, g.val v * z g = a v := fun v ↦ by_contra fun hne_v ↦ by
    have hlt := Finset.sum_lt_sum (fun w _ ↦ hz_le w)
      ⟨v, Finset.mem_univ v, lt_of_le_of_ne (hz_le v) hne_v⟩
    omega
  -- Step 3: Every chosen edge lies entirely in `S₁` or entirely in `S₂`, forcing `c.k₁` even.
  have hpos_same : ∀ g, 0 < z g →
      (u_g g ∈ S₁ ∧ v_g g ∈ S₁) ∨ (u_g g ∈ S₂ ∧ v_g g ∈ S₂) := fun g hzg ↦ by
    have hin : ∀ w : V, (u_g g = w ∨ v_g g = w) → w ∈ S := fun w hw ↦ by_contra fun hwS ↦ by
      have hvw0 : ∑ g', g'.val w * z g' = 0 := by rw [hv_eq w, ha_app w, ite_eq_right hwS]
      have hterm0 : g.val w * z g = 0 := Nat.eq_zero_of_le_zero
        (hvw0 ▸ Finset.single_le_sum (fun g' _ ↦ Nat.zero_le (g'.val w * z g')) (Finset.mem_univ g))
      have hgw_pos : 0 < g.val w := by
        rw [hg_eq g, add_apply]
        rcases hw with rfl | rfl <;> simp
      have hmul_pos := Nat.mul_pos hgw_pos hzg
      omega
    rcases Finset.mem_union.mp (hin (u_g g) (Or.inl rfl)) with hu1 | hu2 <;>
      rcases Finset.mem_union.mp (hin (v_g g) (Or.inr rfl)) with hv1 | hv2
    · exact Or.inl ⟨hu1, hv1⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv2
      exact False.elim (c.no_adj i j (hi ▸ hj ▸ hadj_g g))
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu2
      exact False.elim (c.no_adj i j (hi ▸ hj ▸ (hadj_g g).symm))
    · exact Or.inr ⟨hu2, hv2⟩
  have hk₁_even : Even c.k₁ := by
    have hk₁_sum : c.k₁ = ∑ v ∈ S₁, ∑ g, g.val v * z g := by
      rw [Finset.sum_congr rfl fun v hv ↦ by
        rw [hv_eq v, ha_app v, ite_eq_left (Finset.mem_union_left S₂ hv)],
        Finset.sum_const, smul_eq_mul, mul_one, hS₁_card]
    rw [Finset.sum_comm] at hk₁_sum
    have hsplit : ∀ g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal K),
        (∑ v ∈ S₁, g.val v * z g) = if u_g g ∈ S₁ then 2 * z g else 0 := fun g ↦ by
      by_cases hzg : z g = 0
      · simp [hzg]
      · rcases hpos_same g (Nat.pos_of_ne_zero hzg) with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
        · rw [ite_eq_left hu1, ← Finset.sum_mul, hg_eq g]
          simp only [add_apply, Finset.sum_add_distrib]
          have h1 : ∀ w ∈ S₁, (∑ v ∈ S₁, (Finsupp.single w 1 : V →₀ ℕ) v) = 1 := fun w hw ↦ by
            rw [Finset.sum_congr rfl fun _ _ ↦ Finsupp.single_apply, Finset.sum_ite_eq' S₁ w,
              ite_eq_left hw]
          rw [h1 (u_g g) hu1, h1 (v_g g) hv1]
        · have hu1 := Finset.disjoint_right.mp hdisjS hu2
          have hv1 := Finset.disjoint_right.mp hdisjS hv2
          rw [ite_eq_right hu1]
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          rw [hg_eq g, add_apply]
          simp [show u_g g ≠ v from fun h ↦ hu1 (h ▸ hv),
            show v_g g ≠ v from fun h ↦ hv1 (h ▸ hv)]
    rw [Finset.sum_congr rfl fun g _ ↦ hsplit g] at hk₁_sum
    rw [hk₁_sum]
    exact Finset.even_sum (fun g ↦ if u_g g ∈ S₁ then 2 * z g else 0) fun g _ ↦ by
      split_ifs <;> [exact ⟨z g, by omega⟩; exact ⟨0, rfl⟩]
  exact (Nat.not_even_iff_odd.mpr c.odd_k₁) hk₁_even

private lemma isNormalIdeal_edgeIdeal_of_not_hasHochsterConfig {V K : Type*} [Finite V]
    [Field K] {G : SimpleGraph V} (hno : ¬ G.HasHochsterConfig) :
    (G.edgeIdeal K).IsNormalIdeal := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hI := isMonomialIdeal_edgeIdeal G (K := K)
  refine isNormalIdeal_of_monomial_pow_mem hI fun k _hk a ha ↦ ?_
  -- Step 1: Extract a fractional edge cover `y` of total weight ≥ `k` dominated by `a`.
  obtain ⟨y, hy0, hyle, hysum⟩ := (hI.monomial_mem_integralClosureIdeal_pow_iff k a).mp ha
  choose u_g v_g hadj_g hg_eq using fun g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal K) ↦
    exists_adj_single_add_eq_of_mem_minimalMonomialExponents
      (MvPolynomial.mem_minimalMonomialFinset_iff.mp g.property)
  -- Step 2: Bound `2 * k ≤ 2 * t + 1` via Gallai–Edmonds blowup weights `w'` on `blowupGraph G a`.
  let w' : V → ℕ := blowupWeightV G a
  obtain ⟨t, Mlt, y_match, _, hmax_eq, hMlt_card, _, hadj_match, hpart⟩ :=
    exists_matching_partition (blowupGraph G a)
  have hw'_sum : ∑ v : V, w' v * a v ≤ 2 * t + 1 := hmax_eq ▸ sum_blowupWeightV_mul_le hno a
  have hreal_ineq : 2 * (k : ℝ) ≤ 2 * (t : ℝ) + 1 := by
    have h1 : 2 * (k : ℝ) ≤ ∑ g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal K),
        ((w' (u_g g) : ℝ) + (w' (v_g g) : ℝ)) * y g := by
      calc 2 * (k : ℝ) ≤ 2 * ∑ g, y g := mul_le_mul_of_nonneg_left hysum (by norm_num)
        _ = ∑ g, (2 : ℝ) * y g := by rw [Finset.mul_sum]
        _ ≤ ∑ g, ((w' (u_g g) : ℝ) + (w' (v_g g) : ℝ)) * y g := by
          refine Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right ?_ (hy0 g)
          exact_mod_cast two_le_blowupWeightV_add_of_adj G a (hadj_g g)
    have h2 : (∑ g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal K),
        ((w' (u_g g) : ℝ) + (w' (v_g g) : ℝ)) * y g) =
        ∑ v : V, (w' v : ℝ) * (∑ g, (g.val v : ℝ) * y g) := by
      have hinner : ∀ g : MvPolynomial.minimalMonomialFinset (G.edgeIdeal K),
          ((w' (u_g g) : ℝ) + (w' (v_g g) : ℝ)) * y g =
            ∑ v : V, (w' v : ℝ) * ((g.val v : ℝ) * y g) := fun g ↦ by
        rw [hg_eq g]
        simp only [add_apply, Nat.cast_add, add_mul]
        have hsing : ∀ z : V, (∑ v : V, ((w' v : ℝ) *
            ((Finsupp.single z 1 : V →₀ ℕ) v : ℝ)) * y g) = (w' z : ℝ) * y g := fun z ↦ by
          rw [Finset.sum_eq_single z (fun v _ hvz ↦ by simp [hvz.symm])
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ z)))]
          simp
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
        rw [hsing (u_g g), hsing (v_g g)]
      rw [Finset.sum_congr rfl fun g _ ↦ hinner g, Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.mul_sum]
    have h3 : (∑ v : V, (w' v : ℝ) * (∑ g, (g.val v : ℝ) * y g)) ≤
        ∑ v : V, (w' v : ℝ) * (a v : ℝ) :=
      Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hyle v) (Nat.cast_nonneg _)
    exact h1.trans (h2.le.trans (h3.trans (by exact_mod_cast hw'_sum)))
  have hkt : k ≤ t := by
    have hnat : 2 * k ≤ 2 * t + 1 := by exact_mod_cast hreal_ineq
    omega
  -- Step 3: Project `Mlt` back to `G` to realize a product of `k` edges dividing `X^a`.
  let β : V →₀ ℕ := ∑ x ∈ Mlt, (Finsupp.single x.1 1 + Finsupp.single (y_match x).1 1)
  have hβ_le : β ≤ a := fun v ↦ by
    have happ : β v =
        ∑ x ∈ Mlt, ((if x.1 = v then 1 else 0) + (if (y_match x).1 = v then 1 else 0)) := by
      dsimp only [β]
      rw [sum_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [add_apply]
      congr 1 <;> [by_cases h : x.1 = v; by_cases h : (y_match x).1 = v] <;> simp [h]
    have hp := hpart (fun w : Σ u : V, Fin (a u) ↦ if w.1 = v then 1 else 0)
    have hW_sum := sum_sigma_ite_eq a v
    rw [happ]
    omega
  have hβ_mem : MvPolynomial.monomial β (1 : K) ∈ (G.edgeIdeal K) ^ k := by
    have hterm : ∀ x : Σ v : V, Fin (a v),
        (MvPolynomial.X x.1 * MvPolynomial.X (y_match x).1 : MvPolynomial V K) =
          MvPolynomial.monomial (Finsupp.single x.1 1 + Finsupp.single (y_match x).1 1) 1 :=
      fun x ↦ by rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    have hprod_eq : (∏ x ∈ Mlt, (MvPolynomial.X x.1 * MvPolynomial.X (y_match x).1 :
        MvPolynomial V K)) = MvPolynomial.monomial β (1 : K) := by
      rw [Finset.prod_congr rfl fun x _ ↦ hterm x, prod_monomial_one_eq]
    have hprod_mem := prod_mem_ideal_pow (G.edgeIdeal K) Mlt
      (fun x ↦ (MvPolynomial.X x.1 * MvPolynomial.X (y_match x).1 : MvPolynomial V K))
      fun x hx ↦ mul_X_mem_edgeIdeal_of_adj K (hadj_match x hx)
    rw [hprod_eq, hMlt_card] at hprod_mem
    exact Ideal.pow_le_pow_right hkt hprod_mem
  exact MvPolynomial.monomial_one_mem_of_le hβ_le hβ_mem

/-- **Gitler–Villarreal / Simis–Vasconcelos–Villarreal normality criterion**: over a field `K`
and a finite simple graph `G`, the edge ideal `G.edgeIdeal K` is normal if and only if `G` admits
no Hochster configuration. -/
theorem isNormalIdeal_edgeIdeal_iff {V K : Type*} [Finite V] [Field K] (G : SimpleGraph V) :
    (G.edgeIdeal K).IsNormalIdeal ↔ ¬ G.HasHochsterConfig :=
  ⟨fun hnorm hc ↦ not_isNormalIdeal_edgeIdeal_of_hasHochsterConfig hc hnorm,
    isNormalIdeal_edgeIdeal_of_not_hasHochsterConfig⟩

/-- Over a field `K` and a finite simple graph `G`, `G.edgeIdeal K` fails to be normal if and only
if `G` admits a Hochster configuration. -/
theorem not_isNormalIdeal_edgeIdeal_iff {V K : Type*} [Finite V] [Field K] (G : SimpleGraph V) :
    ¬ (G.edgeIdeal K).IsNormalIdeal ↔ G.HasHochsterConfig := by
  rw [isNormalIdeal_edgeIdeal_iff, not_not]

end EdgeIdealNormality

/-! ### 3. Bipartite Cover-Ideal Normality and Complement Duality -/

section CoverIdealNormality

private lemma isSquarefreeMonomialIdeal_coverIdeal {V K : Type*} [CommSemiring K]
    (G : SimpleGraph V) : MvPolynomial.IsSquarefreeMonomialIdeal (G.coverIdeal K) :=
  G.coverIdeal_def K ▸ MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal
    (ι := V) K G.indepLowerSet.alexanderDual

private lemma isVertexCover_support_of_mem_minimalMonomialExponents {V K : Type*} [Field K]
    {G : SimpleGraph V} {α : V →₀ ℕ}
    (hα : α ∈ MvPolynomial.minimalMonomialExponents (G.coverIdeal K)) :
    G.IsVertexCover (α.support : Set V) := by
  classical
  have hmem : MvPolynomial.monomial α (1 : K) ∈ G.coverIdeal K := hα.prop
  rw [mem_coverIdeal_iff] at hmem
  exact hmem α (by
    rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton])

private lemma prod_squarefreeMonomial_eq_monomial {V K : Type*} [CommRing K] {ι : Type*}
    (s : Finset ι) (D : ι → Finset V) :
    (∏ j ∈ s, MvPolynomial.squarefreeMonomial K (D j)) =
      MvPolynomial.monomial (∑ j ∈ s, ∑ v ∈ D j, Finsupp.single v 1) (1 : K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s' hj ih =>
    rw [Finset.prod_insert hj, ih, MvPolynomial.squarefreeMonomial_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, Finset.sum_insert hj]

private lemma sum_sum_single_one_apply {V : Type*} [DecidableEq V] {ι : Type*}
    (s : Finset ι) (D : ι → Finset V) (v : V) :
    (∑ j ∈ s, ∑ w ∈ D j, (Finsupp.single w 1 : V →₀ ℕ)) v = (s.filter fun j ↦ v ∈ D j).card := by
  rw [sum_apply]
  simp_rw [sum_single_one_apply, Finset.sum_boole]
  rfl

private lemma isVertexCover_of_real_sum_ge {V K : Type*} [Finite V] [Field K] {G : SimpleGraph V}
    {y : MvPolynomial.minimalMonomialFinset (G.coverIdeal K) → ℝ}
    (hy0 : ∀ g, 0 ≤ y g) {s : V → ℝ} (hs : ∀ v, s v = ∑ g, (g.val v : ℝ) * y g)
    {k : ℕ} (hysum : (k : ℝ) ≤ ∑ g, y g) {u v : V} (hadj : G.Adj u v) :
    (k : ℝ) ≤ s u + s v := by
  have hge : ∑ g : MvPolynomial.minimalMonomialFinset (G.coverIdeal K), y g ≤
      ∑ g, ((g.val u : ℝ) + (g.val v : ℝ)) * y g := by
    refine Finset.sum_le_sum fun g _ ↦ ?_
    have hvc := isVertexCover_support_of_mem_minimalMonomialExponents
      (MvPolynomial.mem_minimalMonomialFinset_iff.mp g.property)
    have huv1 : (1 : ℝ) ≤ (g.val u : ℝ) + (g.val v : ℝ) := by
      rcases hvc hadj with hu | hv
      · have hu1 : (1 : ℝ) ≤ (g.val u : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hu))
        linarith [(Nat.cast_nonneg (g.val v) : (0 : ℝ) ≤ (g.val v : ℝ))]
      · have hv1 : (1 : ℝ) ≤ (g.val v : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hv))
        linarith [(Nat.cast_nonneg (g.val u) : (0 : ℝ) ≤ (g.val u : ℝ))]
    simpa using mul_le_mul_of_nonneg_right huv1 (hy0 g)
  have hsum_eq : (∑ g : MvPolynomial.minimalMonomialFinset (G.coverIdeal K),
      ((g.val u : ℝ) + (g.val v : ℝ)) * y g) = s u + s v := by
    simp_rw [add_mul, Finset.sum_add_distrib, hs]
  exact hysum.trans (hge.trans_eq hsum_eq)

/-- **Villarreal's bipartite cover-ideal normality theorem**: over a field `K`, the vertex-cover
ideal `G.coverIdeal K` of every finite bipartite simple graph `G` is a normal ideal. -/
theorem IsBipartite.isNormalIdeal_coverIdeal {V K : Type*} [Finite V] [Field K]
    {G : SimpleGraph V} (hG : G.IsBipartite) : (G.coverIdeal K).IsNormalIdeal := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hfin2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  have hJ := (isSquarefreeMonomialIdeal_coverIdeal G (K := K)).isMonomialIdeal
  refine isNormalIdeal_of_monomial_pow_mem hJ fun k hk a ha ↦ ?_
  -- Step 1: Extract fractional vertex-cover weights and edge inequalities `k ≤ s u + s v`.
  obtain ⟨y, hy0, hyle, hysum⟩ := (hJ.monomial_mem_integralClosureIdeal_pow_iff k a).mp ha
  let s : V → ℝ :=
    fun v ↦ ∑ g : MvPolynomial.minimalMonomialFinset (G.coverIdeal K), (g.val v : ℝ) * y g
  have hadj_sum : ∀ u v : V, G.Adj u v → (k : ℝ) ≤ s u + s v :=
    fun _ _ hadj ↦ isVertexCover_of_real_sum_ge hy0 (fun _ ↦ rfl) hysum hadj
  -- Step 2: Threshold-round `s` along the 2-coloring into `k` vertex covers `D 0, ..., D (k - 1)`.
  obtain ⟨col⟩ := hG
  let D : Fin k → Finset V := fun j ↦ Finset.univ.filter fun v : V ↦
    if col v = 0 then ((j : ℕ) : ℝ) < s v else ((k - 1 - (j : ℕ) : ℕ) : ℝ) < s v
  have hD_vc : ∀ j : Fin k, G.IsVertexCover (D j : Set V) := fun j u v hadj ↦ by
    have hne : col u ≠ col v := col.valid hadj
    wlog hu0 : col u = 0 generalizing u v
    · have hv0 : col v = 0 := by
        rcases hfin2 (col u) with h | h <;> rcases hfin2 (col v) with h' | h' <;> simp_all
      exact (this v u hadj.symm hne.symm hv0).symm
    have hv1 : col v = 1 := by rcases hfin2 (col v) with h | h <;> simp_all
    by_contra hnot
    push Not at hnot
    simp only [Finset.mem_coe, D, Finset.mem_filter, Finset.mem_univ, hu0, hv1, true_and] at hnot
    have hsu : s u ≤ ((j : ℕ) : ℝ) := not_lt.mp hnot.1
    have hsv : s v ≤ ((k - 1 - (j : ℕ) : ℕ) : ℝ) := not_lt.mp (by simpa using hnot.2)
    have hsum_j : ((j : ℕ) : ℝ) + ((k - 1 - (j : ℕ) : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' (by omega : (j : ℕ) ≤ k - 1)
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have h1R : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
      linarith
    exact not_lt_of_ge (hadj_sum u v hadj) (by linarith)
  -- Step 3: Verify each vertex appears in at most `a v` covers `D j`.
  have hprod_mem := prod_mem_ideal_pow (G.coverIdeal K) (Finset.univ : Finset (Fin k))
    (fun j ↦ MvPolynomial.squarefreeMonomial K (D j))
    fun j _ ↦ (squarefreeMonomial_mem_coverIdeal_iff K).mpr (hD_vc j)
  rw [Finset.card_fin, prod_squarefreeMonomial_eq_monomial] at hprod_mem
  refine MvPolynomial.monomial_one_mem_of_le (fun v ↦ ?_) hprod_mem
  rw [sum_sum_single_one_apply]
  let f : Fin k → ℕ := fun j ↦ if col v = 0 then (j : ℕ) else k - 1 - (j : ℕ)
  have hinj : Set.InjOn f ((Finset.univ.filter fun j : Fin k ↦ v ∈ D j) : Set (Fin k)) :=
    fun j₁ _ j₂ _ h ↦ by
      simp only [f] at h
      split_ifs at h
      · exact Fin.ext h
      · have hj₁ : (j₁ : ℕ) ≤ k - 1 := by omega
        have _hj₂ : (j₂ : ℕ) ≤ k - 1 := by omega
        exact Fin.ext (by omega)
  have hmaps : Set.MapsTo f ((Finset.univ.filter fun j : Fin k ↦ v ∈ D j) : Set (Fin k))
      (Finset.range (a v) : Set ℕ) := fun j hj ↦ by
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      D, Finset.mem_filter] at hj
    have hltR : (f j : ℝ) < (a v : ℝ) := by
      dsimp [f]
      split_ifs with hv0
      · exact (by simpa [hv0] using hj : ((j : ℕ) : ℝ) < s v).trans_le (hyle v)
      · exact (by simpa [hv0] using hj : ((k - 1 - (j : ℕ) : ℕ) : ℝ) < s v).trans_le (hyle v)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.cast_lt.mp hltR))
  simpa using Finset.card_le_card_of_injOn f hmaps hinj

private lemma isVertexCover_sdiff_pair_of_compl_adj {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {u v : V} (hadj : Gᶜ.Adj u v) :
    G.IsVertexCover ((Finset.univ \ {u, v} : Finset V) : Set V) := by
  rw [isVertexCover_iff_isIndepSet_compl]
  intro x hx y hy hne hxy
  simp only [Finset.coe_sdiff, Finset.coe_univ, Set.compl_sdiff, Set.compl_univ, Set.union_empty,
    Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hne rfl
  · exact hadj.2 hxy
  · exact hadj.2 hxy.symm
  · exact hne rfl

private lemma isIndepSet_filter_zero_of_mem_minimalMonomialFinset {V K : Type*} [Fintype V]
    [Field K] {G : SimpleGraph V}
    (g : MvPolynomial.minimalMonomialFinset (G.coverIdeal K)) :
    G.IsIndepSet ((Finset.univ.filter fun v ↦ g.val v = 0 : Finset V) : Set V) := by
  classical
  rw [← isVertexCover_compl]
  refine (isVertexCover_support_of_mem_minimalMonomialExponents
    (MvPolynomial.mem_minimalMonomialFinset_iff.mp g.property)).subset fun v hv ↦ ?_
  simp [Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hv)]

private lemma exists_normalized_cover_pack {V K : Type*} [Finite V] [Field K]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) {a : V →₀ ℕ}
    (ha : MvPolynomial.monomial a (1 : K) ∈ ((G.coverIdeal K) ^ k).integralClosureIdeal) :
    ∃ y : MvPolynomial.minimalMonomialFinset (G.coverIdeal K) → ℝ,
      (∀ g, 0 ≤ y g) ∧ (∑ g, y g = (k : ℝ)) ∧
        (∀ v : V, ∑ g, (g.val v : ℝ) * y g ≤ (a v : ℝ)) ∧ G.IsVertexCover (a.support : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hJ := (isSquarefreeMonomialIdeal_coverIdeal G (K := K)).isMonomialIdeal
  obtain ⟨y0, hy0_nn, hy0_le, hy0_sum⟩ :=
    (hJ.monomial_mem_integralClosureIdeal_pow_iff k a).mp ha
  let S_y : ℝ := ∑ g : MvPolynomial.minimalMonomialFinset (G.coverIdeal K), y0 g
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hSy_pos : 0 < S_y := hk_posR.trans_le hy0_sum
  have hscale_le : (k : ℝ) / S_y ≤ 1 := div_le_one_of_le₀ hy0_sum hSy_pos.le
  have hscale_nn : 0 ≤ (k : ℝ) / S_y := div_nonneg hk_posR.le hSy_pos.le
  let y : MvPolynomial.minimalMonomialFinset (G.coverIdeal K) → ℝ :=
    fun g ↦ ((k : ℝ) / S_y) * y0 g
  have hy_nn : ∀ g, 0 ≤ y g := fun g ↦ mul_nonneg hscale_nn (hy0_nn g)
  have hy_sum : ∑ g, y g = (k : ℝ) := by
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hSy_pos.ne'
  have hy_le : ∀ v : V, ∑ g, (g.val v : ℝ) * y g ≤ (a v : ℝ) := fun v ↦ by
    have hsum_nn : 0 ≤ ∑ g : MvPolynomial.minimalMonomialFinset (G.coverIdeal K),
        (g.val v : ℝ) * y0 g :=
            Finset.sum_nonneg fun g _ ↦ mul_nonneg (Nat.cast_nonneg _) (hy0_nn g)
    calc ∑ g, (g.val v : ℝ) * y g = ((k : ℝ) / S_y) * ∑ g, (g.val v : ℝ) * y0 g := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun g _ ↦ by ring
      _ ≤ 1 * ∑ g, (g.val v : ℝ) * y0 g := mul_le_mul_of_nonneg_right hscale_le hsum_nn
      _ ≤ (a v : ℝ) := by simpa using hy0_le v
  have ha_vc : G.IsVertexCover (a.support : Set V) := fun u v hadj ↦ by
    have hsum_uv : (k : ℝ) ≤ (a u : ℝ) + (a v : ℝ) := by
      have h1 := isVertexCover_of_real_sum_ge hy_nn (fun _ ↦ rfl) hy_sum.ge hadj
      linarith [hy_le u, hy_le v]
    have hsum_nat : 1 ≤ a u + a v := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact_mod_cast (by push_cast; exact hk1.trans hsum_uv : (1 : ℝ) ≤ ((a u + a v : ℕ) : ℝ))
    by_cases hau : a u = 0
    · exact Or.inr (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by omega)))
    · exact Or.inl (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hau))
  exact ⟨y, hy_nn, hy_sum, hy_le, ha_vc⟩

private lemma sum_dual_blowupWeight_indep_le {V K : Type*} [Fintype V] [Field K]
    {G : SimpleGraph V} (hG : G.indepNum ≤ 2) {k : ℕ} {a : V →₀ ℕ}
    {y : MvPolynomial.minimalMonomialFinset (G.coverIdeal K) → ℝ}
    (hy_nn : ∀ g, 0 ≤ y g) (hy_sum : ∑ g, y g = (k : ℝ))
    (hy_le : ∀ v : V, ∑ g, (g.val v : ℝ) * y g ≤ (a v : ℝ)) :
    let b : V → ℕ := fun v ↦ k - a v
    let w : V → ℕ := fun v ↦ if b v = 0 then 0 else 2 - blowupWeightV Gᶜ b v
    ∑ v : V, w v * b v ≤ 2 * k := by
  classical
  intro b w
  have hJsq := isSquarefreeMonomialIdeal_coverIdeal G (K := K)
  have hw_le2 : ∀ v : V, w v ≤ 2 := fun v ↦ by simp only [w]; split_ifs <;> omega
  have hw_adj : ∀ u v : V, Gᶜ.Adj u v → w u + w v ≤ 2 := fun u v hadj ↦ by
    have h2 : 2 ≤ blowupWeightV Gᶜ b u + blowupWeightV Gᶜ b v :=
      two_le_blowupWeightV_add_of_adj Gᶜ b hadj
    have hu2 := blowupWeightV_le_two Gᶜ b u
    have hv2 := blowupWeightV_le_two Gᶜ b v
    dsimp only [w]
    split_ifs <;> omega
  have hw_indep_sum : ∀ S : Finset V, G.IsIndepSet (S : Set V) → ∑ v ∈ S, w v ≤ 2 := fun S hS ↦ by
    have hcard := hS.card_le_indepNum.trans hG
    rcases Nat.lt_trichotomy S.card 1 with h0 | h1 | _
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [hS0]
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      simpa using hw_le2 v
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
      rw [Finset.sum_pair huv]
      exact hw_adj u v ((compl_adj G u v).mpr ⟨huv, fun hadj ↦
        hS (Finset.mem_coe.mpr (Finset.mem_insert_self u {v}))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))) huv hadj⟩)
  have hreal : ((∑ v : V, w v * b v : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    have hb_le_z : ∀ v : V, (b v : ℝ) ≤ (k : ℝ) - ∑ g, (g.val v : ℝ) * y g := fun v ↦ by
      by_cases hav : a v ≤ k
      · dsimp only [b]; rw [Nat.cast_sub hav]; linarith [hy_le v]
      · dsimp only [b]
        rw [Nat.sub_eq_zero_of_le (not_le.mp hav).le, Nat.cast_zero]
        have hle_k : ∑ g : MvPolynomial.minimalMonomialFinset (G.coverIdeal K),
            (g.val v : ℝ) * y g ≤ (k : ℝ) := by
          rw [← hy_sum]
          refine Finset.sum_le_sum fun g _ ↦ ?_
          have hg1R : (g.val v : ℝ) ≤ 1 := by
            exact_mod_cast hJsq.le_one_of_mem_minimalMonomialExponents
              (MvPolynomial.mem_minimalMonomialFinset_iff.mp g.property) v
          simpa using mul_le_mul_of_nonneg_right hg1R (hy_nn g)
        linarith
    have h1 : ((∑ v : V, w v * b v : ℕ) : ℝ) ≤
        ∑ v : V, (w v : ℝ) * ((k : ℝ) - ∑ g, (g.val v : ℝ) * y g) := by
      push_cast
      exact Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hb_le_z v) (Nat.cast_nonneg _)
    have h2 : (∑ v : V, (w v : ℝ) * ((k : ℝ) - ∑ g, (g.val v : ℝ) * y g)) =
        ∑ g : MvPolynomial.minimalMonomialFinset (G.coverIdeal K),
          (∑ v : V, (w v : ℝ) * (1 - (g.val v : ℝ))) * y g := by
      have hinner : ∀ v : V, (w v : ℝ) * ((k : ℝ) - ∑ g, (g.val v : ℝ) * y g) =
          ∑ g : MvPolynomial.minimalMonomialFinset (G.coverIdeal K),
            ((w v : ℝ) * (1 - (g.val v : ℝ))) * y g := fun v ↦ by
        rw [← hy_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ ↦ by ring
      rw [Finset.sum_congr rfl fun v _ ↦ hinner v, Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ ↦ by rw [← Finset.sum_mul]
    have h3 : (∑ g : MvPolynomial.minimalMonomialFinset (G.coverIdeal K),
        (∑ v : V, (w v : ℝ) * (1 - (g.val v : ℝ))) * y g) ≤ 2 * (k : ℝ) := by
      have hle_2y : (∑ g : MvPolynomial.minimalMonomialFinset (G.coverIdeal K),
          (∑ v : V, (w v : ℝ) * (1 - (g.val v : ℝ))) * y g) ≤ ∑ g, (2 : ℝ) * y g := by
        refine Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right ?_ (hy_nn g)
        let Ig := Finset.univ.filter fun v ↦ g.val v = 0
        have hsum_Ig : (∑ v : V, (w v : ℝ) * (1 - (g.val v : ℝ))) = ((∑ v ∈ Ig, w v : ℕ) : ℝ) := by
          have hcongr2 : ∀ v ∈ (Finset.univ : Finset V),
              (w v : ℝ) * (1 - (g.val v : ℝ)) = if v ∈ Ig then (w v : ℝ) else 0 := fun v _ ↦ by
            by_cases hv : v ∈ Ig
            · simp [hv, (Finset.mem_filter.mp hv).2]
            · have hgv1 := hJsq.le_one_of_mem_minimalMonomialExponents
                (MvPolynomial.mem_minimalMonomialFinset_iff.mp g.property) v
              have hgv0 : g.val v ≠ 0 := fun h0 ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h0⟩)
              simp [hv, show g.val v = 1 by omega]
          rw [Finset.sum_congr rfl hcongr2, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.univ_inter, Nat.cast_sum]
        rw [hsum_Ig]
        exact_mod_cast hw_indep_sum Ig (isIndepSet_filter_zero_of_mem_minimalMonomialFinset g)
      exact hle_2y.trans_eq (by rw [← Finset.mul_sum, hy_sum])
    exact h1.trans (h2.le.trans h3)
  exact_mod_cast hreal

private lemma mem_pow_of_matching_partition_cover {V K : Type*} [Fintype V] [Field K]
    {G : SimpleGraph V} {k : ℕ} {a : V →₀ ℕ} (ha_vc : G.IsVertexCover (a.support : Set V))
    {Mlt U : Finset (Σ v : V, Fin (k - a v))} {y_match : (Σ v : V, Fin (k - a v)) → _}
    (hr_le : Mlt.card + U.card ≤ k)
    (hadj_match : ∀ x ∈ Mlt, Gᶜ.Adj x.1 (y_match x).1)
    (hpart : ∀ φ : (Σ v : V, Fin (k - a v)) → ℕ,
      (∑ x ∈ Mlt, (φ x + φ (y_match x))) + (∑ u ∈ U, φ u) = ∑ w, φ w) :
    MvPolynomial.monomial a (1 : K) ∈ (G.coverIdeal K) ^ k := by
  classical
  let b : V → ℕ := fun v ↦ k - a v
  let r : ℕ := Mlt.card + U.card
  let D₁ : (Σ v : V, Fin (b v)) → Finset V := fun x ↦ Finset.univ \ {x.1, (y_match x).1}
  let D₂ : (Σ v : V, Fin (b v)) → Finset V := fun u ↦ Finset.univ \ {u.1}
  let D_pad : Finset V := a.support
  have hD₁_vc : ∀ x ∈ Mlt, G.IsVertexCover (D₁ x : Set V) :=
    fun x hx ↦ isVertexCover_sdiff_pair_of_compl_adj (hadj_match x hx)
  have hD₂_vc : ∀ u : Σ v : V, Fin (b v), G.IsVertexCover (D₂ u : Set V) := fun u ↦ by
    rw [isVertexCover_iff_isIndepSet_compl]
    have hcompl : ((D₂ u : Finset V) : Set V)ᶜ = {u.1} := by ext v; simp [D₂]
    rw [hcompl]
    exact Set.pairwise_singleton _ _
  let P : MvPolynomial V K := (∏ x ∈ Mlt, MvPolynomial.squarefreeMonomial K (D₁ x)) *
    (∏ u ∈ U, MvPolynomial.squarefreeMonomial K (D₂ u)) *
    (MvPolynomial.squarefreeMonomial K D_pad) ^ (k - r)
  have hP_mem : P ∈ (G.coverIdeal K) ^ k := by
    have h1 := prod_mem_ideal_pow (G.coverIdeal K) Mlt
      (fun x ↦ MvPolynomial.squarefreeMonomial K (D₁ x))
      fun x hx ↦ (squarefreeMonomial_mem_coverIdeal_iff K).mpr (hD₁_vc x hx)
    have h2 := prod_mem_ideal_pow (G.coverIdeal K) U
      (fun u ↦ MvPolynomial.squarefreeMonomial K (D₂ u))
      fun u _ ↦ (squarefreeMonomial_mem_coverIdeal_iff K).mpr (hD₂_vc u)
    have h3 := Ideal.pow_mem_pow ((squarefreeMonomial_mem_coverIdeal_iff K).mpr ha_vc) (k - r)
    have hmul := Ideal.mul_mem_mul (Ideal.mul_mem_mul h1 h2) h3
    rwa [← pow_add, ← pow_add, show Mlt.card + U.card + (k - r) = k by omega] at hmul
  let expP : V →₀ ℕ := (∑ x ∈ Mlt, ∑ v ∈ D₁ x, Finsupp.single v 1) +
    (∑ u ∈ U, ∑ v ∈ D₂ u, Finsupp.single v 1) + (k - r) • (∑ v ∈ D_pad, Finsupp.single v 1)
  have hP_eq : P = MvPolynomial.monomial expP (1 : K) := by
    have hpow_eq : (MvPolynomial.squarefreeMonomial K D_pad) ^ (k - r) =
        MvPolynomial.monomial ((k - r) • (∑ v ∈ D_pad, Finsupp.single v 1)) (1 : K) := by
      rw [MvPolynomial.squarefreeMonomial_eq_monomial]
      induction (k - r) with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, ihm, MvPolynomial.monomial_mul_monomial, mul_one, succ_nsmul, add_comm]
    dsimp only [P]
    rw [prod_squarefreeMonomial_eq_monomial Mlt D₁, prod_squarefreeMonomial_eq_monomial U D₂,
      hpow_eq, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      mul_one, mul_one]
  rw [hP_eq] at hP_mem
  refine MvPolynomial.monomial_one_mem_of_le (fun v ↦ ?_) hP_mem
  have hexp_app : expP v = (Mlt.filter fun x ↦ v ∈ D₁ x).card + (U.filter fun u ↦ v ∈ D₂ u).card +
      (k - r) * (if v ∈ D_pad then 1 else 0) := by
    simp only [expP, add_apply, smul_apply, smul_eq_mul]
    rw [sum_sum_single_one_apply, sum_sum_single_one_apply, sum_single_one_apply]
  have hp := hpart (fun w : Σ u : V, Fin (k - a u) ↦ if w.1 = v then 1 else 0)
  have hW_sum := sum_sigma_ite_eq (fun u ↦ k - a u) v
  have hMlt_split : (Mlt.filter fun x ↦ v ∈ D₁ x).card +
      ∑ x ∈ Mlt, ((if x.1 = v then 1 else 0) + (if (y_match x).1 = v then 1 else 0)) =
      Mlt.card := by
    have hboole : (Mlt.filter fun x ↦ v ∈ D₁ x).card = ∑ x ∈ Mlt, if v ∈ D₁ x then 1 else 0 :=
      (Finset.sum_boole _ _).symm
    have hcard_sum : (∑ _ ∈ Mlt, 1) = Mlt.card := by simp
    rw [hboole, ← Finset.sum_add_distrib, ← hcard_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hne_xy : x.1 ≠ (y_match x).1 := Gᶜ.ne_of_adj (hadj_match x hx)
    by_cases h1v : x.1 = v
    · have h2 : (y_match x).1 ≠ v := fun h ↦ hne_xy (h1v.trans h.symm)
      have hvD : v ∉ D₁ x := by simp [D₁, h1v]
      simp [hvD, h1v, h2]
    · by_cases h2v : (y_match x).1 = v
      · have hvD : v ∉ D₁ x := by simp [D₁, h2v]
        simp [hvD, h1v, h2v]
      · have hvD : v ∈ D₁ x := by simp [D₁, Ne.symm h1v, Ne.symm h2v]
        simp [hvD, h1v, h2v]
  have hU_split : (U.filter fun u ↦ v ∈ D₂ u).card +
      ∑ u ∈ U, (if u.1 = v then 1 else 0) = U.card := by
    have hboole : (U.filter fun u ↦ v ∈ D₂ u).card = ∑ u ∈ U, if v ∈ D₂ u then 1 else 0 :=
      (Finset.sum_boole _ _).symm
    have hcard_sum : (∑ _ ∈ U, 1) = U.card := by simp
    rw [hboole, ← Finset.sum_add_distrib, ← hcard_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h1u : u.1 = v
    · have hvD : v ∉ D₂ u := by simp [D₂, h1u]
      simp [hvD, h1u]
    · have hvD : v ∈ D₂ u := by simp [D₂, Ne.symm h1u]
      simp [hvD, h1u]
  have _hmain_eq : (Mlt.filter fun x ↦ v ∈ D₁ x).card + (U.filter fun u ↦ v ∈ D₂ u).card +
      (k - a v) = Mlt.card + U.card := by omega
  have _hr_eq : r = Mlt.card + U.card := rfl
  rw [hexp_app]
  by_cases hav0 : a v = 0
  · have hv_not : v ∉ D_pad := by simp [D_pad, hav0]
    rw [ite_eq_right hv_not, mul_zero, add_zero]
    omega
  · have hv_in : v ∈ D_pad := Finsupp.mem_support_iff.mpr hav0
    rw [ite_eq_left hv_in, mul_one]
    omega

private lemma isNormalIdeal_coverIdeal_of_not_compl_hasHochsterConfig {V K : Type*} [Finite V]
    [Field K] {G : SimpleGraph V} (hG : G.indepNum ≤ 2) (hno : ¬ Gᶜ.HasHochsterConfig) :
    (G.coverIdeal K).IsNormalIdeal := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hJsq := isSquarefreeMonomialIdeal_coverIdeal G (K := K)
  refine isNormalIdeal_of_monomial_pow_mem hJsq.isMonomialIdeal fun k hk a ha ↦ ?_
  -- Step 1: Normalize the fractional cover packing so `∑ g, y g = k` and `a.support` is a cover.
  obtain ⟨y, hy_nn, hy_sum, hy_le, ha_vc⟩ := exists_normalized_cover_pack hk ha
  -- Step 2: Apply Gallai–Edmonds weights on `(Gᶜ).blowupGraph b` (`b v = k - a v`) to get `r ≤ k`.
  let b : V → ℕ := fun v ↦ k - a v
  let w' : V → ℕ := blowupWeightV Gᶜ b
  let w : V → ℕ := fun v ↦ if b v = 0 then 0 else 2 - w' v
  obtain ⟨t, Mlt, y_match, U, hmax_eq, hMlt_card, hU_card, hadj_match, hpart⟩ :=
    exists_matching_partition (blowupGraph Gᶜ b)
  have hw'_sum : ∑ v : V, w' v * b v ≤ 2 * t + 1 := hmax_eq ▸ sum_blowupWeightV_mul_le hno b
  have hwb_le_2k : ∑ v : V, w v * b v ≤ 2 * k :=
    sum_dual_blowupWeight_indep_le hG hy_nn hy_sum hy_le
  have hsum_ww' : (∑ v : V, w v * b v) + ∑ v : V, w' v * b v =
      2 * Fintype.card (Σ v : V, Fin (b v)) := by
    rw [← Finset.sum_add_distrib, Fintype.card_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Fintype.card_fin]
    have hwv2 := blowupWeightV_le_two Gᶜ b v
    simp only [w]
    split_ifs with h0
    · simp [h0]
    · have h2 : (2 - w' v) * b v + w' v * b v = 2 * b v := by
        rw [← add_mul, Nat.sub_add_cancel hwv2]
      rw [h2, mul_comm]
  have hW_le : Fintype.card (Σ v : V, Fin (b v)) ≤ k + t := by omega
  have h2t_le : 2 * t ≤ Fintype.card (Σ v : V, Fin (b v)) := by
    have hle := (blowupGraph Gᶜ b).maxMatchedOn_le_card Finset.univ
    rwa [hmax_eq, Finset.card_univ] at hle
  have hr_le : Mlt.card + U.card ≤ k := by omega
  -- Step 3: Assemble `k` vertex covers from `Mlt`, `U`, and padding `a.support`.
  exact mem_pow_of_matching_partition_cover ha_vc hr_le
    (fun x hx ↦ hadj_match x hx) hpart

private lemma card_filter_mem_compl_pair_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 3 ≤ m) (γ : Fin m → V) (hγ : Function.Injective γ) (v : V) :
    (Finset.univ.filter fun i : Fin m ↦
        v ∈ (Finset.univ \ {γ i, γ (finSucc hm i)} : Finset V)).card =
      if v ∈ Finset.univ.image γ then m - 2 else m := by
  have hcomp : (Finset.univ.filter fun i : Fin m ↦
        v ∈ (Finset.univ \ {γ i, γ (finSucc hm i)} : Finset V)).card +
      (Finset.univ.filter fun i : Fin m ↦
        v ∉ (Finset.univ \ {γ i, γ (finSucc hm i)} : Finset V)).card =
      (Finset.univ : Finset (Fin m)).card := Finset.card_filter_add_card_filter_not _
  rw [Finset.card_univ, Fintype.card_fin] at hcomp
  by_cases hv : v ∈ Finset.univ.image γ
  · obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hv
    have hfilt : (Finset.univ.filter fun i : Fin m ↦
        γ i₀ ∉ (Finset.univ \ {γ i, γ (finSucc hm i)} : Finset V)) = {i₀, finPred hm i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_not, hγ.eq_iff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) fun hs ↦ Or.inr (by rw [hs, finPred_finSucc]),
        fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) fun hs ↦ Or.inr (by rw [hs, finSucc_finPred])⟩
    have hnot_card : (Finset.univ.filter fun i : Fin m ↦
        γ i₀ ∉ (Finset.univ \ {γ i, γ (finSucc hm i)} : Finset V)).card = 2 := by
      rw [hfilt, Finset.card_pair (ne_finPred hm i₀)]
    rw [ite_eq_left (Finset.mem_image_of_mem γ (Finset.mem_univ i₀))]
    omega
  · have hfilt : (Finset.univ.filter fun i : Fin m ↦
        v ∉ (Finset.univ \ {γ i, γ (finSucc hm i)} : Finset V)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hnot
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_not] at hnot
      rcases hnot with rfl | rfl <;> exact hv (Finset.mem_image_of_mem γ (Finset.mem_univ _))
    rw [hfilt, Finset.card_empty] at hcomp
    rw [ite_eq_right hv]
    omega

private lemma card_inter_mul_sum_eq {α V : Type*} [Fintype α] [DecidableEq V]
    (I : α → Finset V) (S : Finset V) (z : α → ℕ) :
    (∑ v ∈ S, ∑ g : α, (if v ∈ I g then 1 else 0) * z g) = ∑ g : α, (I g ∩ S).card * z g := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Finset.sum_mul, Finset.sum_boole]
  exact congrArg (· * z g) (congrArg Finset.card (by ext v; simp [and_comm]))

private lemma not_isNormalIdeal_coverIdeal_of_compl_hasHochsterConfig {V K : Type*} [Finite V]
    [Field K] {G : SimpleGraph V} (hG : G.indepNum ≤ 2) (hc : Gᶜ.HasHochsterConfig) :
    ¬ (G.coverIdeal K).IsNormalIdeal := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨c⟩ := hc
  intro hnorm
  -- Step 1: Define the witness exponent `a` (`k - 1` on `S₁ ∪ S₂`, `k` outside).
  let k : ℕ := (c.k₁ + c.k₂) / 2
  have hk_ge3 : 3 ≤ k := by have h1 := c.three_le_k₁; have h2 := c.three_le_k₂; omega
  have hk_pos : 1 ≤ k := by omega
  let S₁ := Finset.univ.image c.cycle₁
  let S₂ := Finset.univ.image c.cycle₂
  obtain ⟨hdisjS, hS₁_card, hS₂_card, hk2⟩ := hochsterConfig_cycle_finsets c
  let S := S₁ ∪ S₂
  let a : V →₀ ℕ := Finset.univ.sum fun v ↦ Finsupp.single v (if v ∈ S then k - 1 else k)
  have ha_app : ∀ v : V, a v = if v ∈ S then k - 1 else k := fun v ↦ by
    dsimp only [a]
    rw [sum_apply, Finset.sum_eq_single v (fun _ _ hjv ↦ Finsupp.single_eq_of_ne hjv.symm)
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ v))), Finsupp.single_eq_same]
  -- Step 2: Show `(X^a)^2 ∈ (G.coverIdeal K)^(2*k)` using complements of edges of `C₁` and `C₂`.
  let C₁ : Fin c.k₁ → Finset V :=
    fun i ↦ Finset.univ \ {c.cycle₁ i, c.cycle₁ (finSucc c.three_le_k₁ i)}
  let C₂ : Fin c.k₂ → Finset V :=
    fun j ↦ Finset.univ \ {c.cycle₂ j, c.cycle₂ (finSucc c.three_le_k₂ j)}
  let Q : MvPolynomial V K := (∏ i : Fin c.k₁, MvPolynomial.squarefreeMonomial K (C₁ i)) *
    (∏ j : Fin c.k₂, MvPolynomial.squarefreeMonomial K (C₂ j))
  have hQ_mem : Q ∈ ((G.coverIdeal K) ^ k) ^ 2 := by
    have h1 := prod_mem_ideal_pow (G.coverIdeal K) (Finset.univ : Finset (Fin c.k₁))
      (fun i ↦ MvPolynomial.squarefreeMonomial K (C₁ i)) fun i _ ↦
        (squarefreeMonomial_mem_coverIdeal_iff K).mpr (isVertexCover_sdiff_pair_of_compl_adj
          (c.cycle₁.map_adj_iff.mpr (cycleGraph_adj_finSucc c.three_le_k₁ i)))
    have h2 := prod_mem_ideal_pow (G.coverIdeal K) (Finset.univ : Finset (Fin c.k₂))
      (fun j ↦ MvPolynomial.squarefreeMonomial K (C₂ j)) fun j _ ↦
        (squarefreeMonomial_mem_coverIdeal_iff K).mpr (isVertexCover_sdiff_pair_of_compl_adj
          (c.cycle₂.map_adj_iff.mpr (cycleGraph_adj_finSucc c.three_le_k₂ j)))
    rw [Finset.card_fin] at h1 h2
    rw [← pow_mul, show k * 2 = c.k₁ + c.k₂ by omega, pow_add]
    exact Ideal.mul_mem_mul h1 h2
  have hQ_eq : Q = MvPolynomial.monomial a (1 : K) ^ 2 := by
    have hsq : MvPolynomial.monomial a (1 : K) ^ 2 = MvPolynomial.monomial (2 • a) (1 : K) := by
      rw [sq, MvPolynomial.monomial_mul_monomial, mul_one, two_nsmul]
    dsimp only [Q]
    rw [prod_squarefreeMonomial_eq_monomial, prod_squarefreeMonomial_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, hsq]
    refine congrArg (MvPolynomial.monomial · (1 : K)) (Finsupp.ext fun v ↦ ?_)
    dsimp only [C₁, C₂]
    rw [add_apply, sum_sum_single_one_apply, sum_sum_single_one_apply,
      smul_apply, smul_eq_mul, ha_app v,
      card_filter_mem_compl_pair_cycle c.three_le_k₁ c.cycle₁ c.cycle₁.injective v,
      card_filter_mem_compl_pair_cycle c.three_le_k₂ c.cycle₂ c.cycle₂.injective v]
    dsimp only [S, S₁, S₂]
    have hk₁_ge3 := c.three_le_k₁
    have hk₂_ge3 := c.three_le_k₂
    have hk_sub : k - 1 + 1 = k := by omega
    have hk₁_sub : c.k₁ - 2 + 2 = c.k₁ := by omega
    have hk₂_sub : c.k₂ - 2 + 2 = c.k₂ := by omega
    by_cases hv1 : v ∈ Finset.univ.image c.cycle₁ <;>
      by_cases hv2 : v ∈ Finset.univ.image c.cycle₂
    · exact False.elim (Finset.disjoint_left.mp hdisjS hv1 hv2)
    · simp only [hv1, hv2, Finset.mem_union, or_false, ↓reduceIte]; omega
    · simp only [hv1, hv2, Finset.mem_union, false_or, ↓reduceIte]; omega
    · simp only [hv1, hv2, Finset.mem_union, or_self, ↓reduceIte]; omega
  -- Step 3: Deduce `X^a ∈ (G.coverIdeal K)^k`, forcing `M = k` covers whose complements
  -- are independent sets of size `2` inside either `S₁` or `S₂`.
  rw [hQ_eq] at hQ_mem
  have hJsq := isSquarefreeMonomialIdeal_coverIdeal G (K := K)
  have hmem_pow : MvPolynomial.monomial a (1 : K) ∈ (G.coverIdeal K) ^ k :=
    (hnorm.pow_isIntegrallyClosedIdeal k hk_pos).integralClosureIdeal_eq ▸
      Ideal.pow_mem_pow_imp_mem_integralClosureIdeal (by decide : 0 < 2) hQ_mem
  obtain ⟨z, hz_le, hz_sum⟩ := (hJsq.isMonomialIdeal.monomial_mem_pow_iff k a).mp hmem_pow
  let M : ℕ := ∑ g, z g
  have hMk : k ≤ M := hz_sum
  let Ig : MvPolynomial.minimalMonomialFinset (G.coverIdeal K) → Finset V :=
    fun g ↦ Finset.univ.filter fun v ↦ g.val v = 0
  have hIg_ind := isIndepSet_filter_zero_of_mem_minimalMonomialFinset (K := K) (G := G)
  have hIg_card : ∀ g, (Ig g).card ≤ 2 := fun g ↦ (hIg_ind g).card_le_indepNum.trans hG
  have hIg_disj : ∀ g, ¬ ((Ig g ∩ S₁).Nonempty ∧ (Ig g ∩ S₂).Nonempty) := by
    rintro g ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    obtain ⟨hxI, hx1⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyI, hy2⟩ := Finset.mem_inter.mp hy
    have hne_xy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisjS hx1 (h ▸ hy2)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy2
    exact c.no_adj i j ((compl_adj G _ _).mpr ⟨hne_xy, fun hadj ↦
      hIg_ind g (Finset.mem_coe.mpr hxI) (Finset.mem_coe.mpr hyI) hne_xy hadj⟩)
  have hIg_sum_le : ∀ g, (Ig g ∩ S₁).card + (Ig g ∩ S₂).card ≤ 2 := fun g ↦ by
    by_cases h1 : (Ig g ∩ S₁).Nonempty
    · rw [Finset.not_nonempty_iff_eq_empty.mp fun h2 ↦ hIg_disj g ⟨h1, h2⟩,
        Finset.card_empty, add_zero]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (hIg_card g)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.card_empty, zero_add]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (hIg_card g)
  have hv_cov_count : ∀ v ∈ S, (M - k) + 1 ≤ ∑ g, (if v ∈ Ig g then 1 else 0) * z g :=
    fun v hvS ↦ by
      have hle_v : ∑ g, g.val v * z g ≤ k - 1 := by
        have h := hz_le v
        rwa [ha_app v, ite_eq_left hvS] at h
      have hsplit_v : (∑ g, g.val v * z g) + ∑ g, (if v ∈ Ig g then 1 else 0) * z g = M := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hg1 := hJsq.le_one_of_mem_minimalMonomialExponents
          (MvPolynomial.mem_minimalMonomialFinset_iff.mp g.property) v
        by_cases hvI : v ∈ Ig g
        · simp [hvI, (Finset.mem_filter.mp hvI).2]
        · have hgv0 : g.val v ≠ 0 := fun h0 ↦ hvI (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h0⟩)
          simp [hvI, show g.val v = 1 by omega]
      omega
  have hsum_S1 : c.k₁ * ((M - k) + 1) ≤ ∑ g, (Ig g ∩ S₁).card * z g :=
    (show c.k₁ * ((M - k) + 1) ≤ ∑ v ∈ S₁, ∑ g, (if v ∈ Ig g then 1 else 0) * z g by
      rw [show c.k₁ * ((M - k) + 1) = ∑ _ ∈ S₁, ((M - k) + 1) by
        rw [Finset.sum_const, smul_eq_mul, hS₁_card]]
      exact Finset.sum_le_sum fun v hv ↦ hv_cov_count v (Finset.mem_union_left S₂ hv)).trans_eq
      (card_inter_mul_sum_eq Ig S₁ z)
  have hsum_S2 : c.k₂ * ((M - k) + 1) ≤ ∑ g, (Ig g ∩ S₂).card * z g :=
    (show c.k₂ * ((M - k) + 1) ≤ ∑ v ∈ S₂, ∑ g, (if v ∈ Ig g then 1 else 0) * z g by
      rw [show c.k₂ * ((M - k) + 1) = ∑ _ ∈ S₂, ((M - k) + 1) by
        rw [Finset.sum_const, smul_eq_mul, hS₂_card]]
      exact Finset.sum_le_sum fun v hv ↦ hv_cov_count v (Finset.mem_union_right S₁ hv)).trans_eq
      (card_inter_mul_sum_eq Ig S₂ z)
  have hsum_both : 2 * k * ((M - k) + 1) ≤ 2 * M := by
    calc 2 * k * ((M - k) + 1) = c.k₁ * ((M - k) + 1) + c.k₂ * ((M - k) + 1) := by
          rw [← add_mul, hk2]
      _ ≤ (∑ g, (Ig g ∩ S₁).card * z g) + ∑ g, (Ig g ∩ S₂).card * z g := add_le_add hsum_S1 hsum_S2
      _ = ∑ g, ((Ig g ∩ S₁).card + (Ig g ∩ S₂).card) * z g := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun g _ ↦ by ring
      _ ≤ ∑ g, 2 * z g := Finset.sum_le_sum fun g _ ↦ Nat.mul_le_mul_right (z g) (hIg_sum_le g)
      _ = 2 * M := by rw [← Finset.mul_sum]
  -- Step 4: Equality forces `c.k₁ = ∑ g, (Ig g ∩ S₁).card * z g` with even summands,
  -- contradicting `Odd c.k₁`.
  have hM_eq_k : M = k := by_contra fun hne ↦ by
    have hlt := lt_of_le_of_ne hMk (Ne.symm hne)
    have hsub := Nat.add_sub_of_le hMk
    nlinarith
  have hsum_2M : ∑ g, 2 * z g = 2 * k := by rw [← Finset.mul_sum]; exact congrArg (2 * ·) hM_eq_k
  have h1' : c.k₁ ≤ ∑ g, (Ig g ∩ S₁).card * z g := by simpa [hM_eq_k] using hsum_S1
  have h2' : c.k₂ ≤ ∑ g, (Ig g ∩ S₂).card * z g := by simpa [hM_eq_k] using hsum_S2
  have hsum_all2 : ∑ g, ((Ig g ∩ S₁).card + (Ig g ∩ S₂).card) * z g = ∑ g, 2 * z g := by
    refine le_antisymm (Finset.sum_le_sum fun g _ ↦ Nat.mul_le_mul_right (z g) (hIg_sum_le g)) ?_
    have hadd := add_le_add h1' h2'
    rw [← Finset.sum_add_distrib] at hadd
    have hrw : (∑ g, ((Ig g ∩ S₁).card * z g + (Ig g ∩ S₂).card * z g)) =
        ∑ g, ((Ig g ∩ S₁).card + (Ig g ∩ S₂).card) * z g := Finset.sum_congr rfl fun g _ ↦ by ring
    omega
  have hS1_eq_sum : c.k₁ = ∑ g, (Ig g ∩ S₁).card * z g := by
    have hadd_eq : (∑ g, (Ig g ∩ S₁).card * z g) + ∑ g, (Ig g ∩ S₂).card * z g = c.k₁ + c.k₂ := by
      rw [← Finset.sum_add_distrib]
      have hrw : (∑ g, ((Ig g ∩ S₁).card * z g + (Ig g ∩ S₂).card * z g)) =
          ∑ g, ((Ig g ∩ S₁).card + (Ig g ∩ S₂).card) * z g :=
        Finset.sum_congr rfl fun g _ ↦ by ring
      rw [hrw, hsum_all2, hsum_2M, hk2]
    omega
  have hk₁_even : Even c.k₁ := by
    rw [hS1_eq_sum]
    exact Finset.even_sum (fun g ↦ (Ig g ∩ S₁).card * z g) fun g _ ↦ by
      by_cases hzg : z g = 0
      · simp [hzg]
      · have hzg_pos := Nat.pos_of_ne_zero hzg
        have hsum2 : (Ig g ∩ S₁).card + (Ig g ∩ S₂).card = 2 := by_contra fun hne2 ↦ by
          have hsum_lt := Finset.sum_lt_sum
            (fun g' _ ↦ Nat.mul_le_mul_right (z g') (hIg_sum_le g')) ⟨g, Finset.mem_univ g,
              Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne (hIg_sum_le g) hne2) hzg_pos⟩
          omega
        by_cases h1 : (Ig g ∩ S₁).Nonempty
        · rw [Finset.not_nonempty_iff_eq_empty.mp fun h2 ↦ hIg_disj g ⟨h1, h2⟩,
            Finset.card_empty, add_zero] at hsum2
          rw [hsum2]
          exact ⟨z g, by omega⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.card_empty, zero_mul]
          exact ⟨0, rfl⟩
  exact (Nat.not_even_iff_odd.mpr c.odd_k₁) hk₁_even

/-- **Dupont–Muñoz George–Villarreal cover-ideal duality**: for a finite simple graph `G` with
`G.indepNum ≤ 2` and a field `K`, `G.coverIdeal K` is normal if and only if `Gᶜ.edgeIdeal K` is
normal. -/
theorem isNormalIdeal_coverIdeal_iff_compl_edgeIdeal {V K : Type*} [Finite V] [Field K]
    {G : SimpleGraph V} (hG : G.indepNum ≤ 2) :
    (G.coverIdeal K).IsNormalIdeal ↔ (Gᶜ.edgeIdeal K).IsNormalIdeal := by
  rw [PaperLib.SimpleGraph.isNormalIdeal_edgeIdeal_iff]
  exact ⟨fun hnorm hc ↦ not_isNormalIdeal_coverIdeal_of_compl_hasHochsterConfig hG hc hnorm,
    isNormalIdeal_coverIdeal_of_not_compl_hasHochsterConfig hG⟩

/-- For a finite simple graph `G` with `G.indepNum ≤ 2` and a field `K`, `G.coverIdeal K` is
normal if and only if `Gᶜ` admits no Hochster configuration. -/
theorem isNormalIdeal_coverIdeal_iff_not_compl_hasHochsterConfig {V K : Type*} [Finite V]
    [Field K] {G : SimpleGraph V} (hG : G.indepNum ≤ 2) :
    (G.coverIdeal K).IsNormalIdeal ↔ ¬ Gᶜ.HasHochsterConfig := by
  rw [isNormalIdeal_coverIdeal_iff_compl_edgeIdeal hG,
    PaperLib.SimpleGraph.isNormalIdeal_edgeIdeal_iff]

/-- If `G.coverIdeal K` is not normal and `G.indepNum ≤ 2`, then `Gᶜ` admits a Hochster
configuration. -/
theorem not_isNormalIdeal_coverIdeal_and_indepNum_le_two_imp {V K : Type*} [Finite V]
    [Field K] {G : SimpleGraph V} (h : ¬ (G.coverIdeal K).IsNormalIdeal ∧ G.indepNum ≤ 2) :
    Gᶜ.HasHochsterConfig := by
  by_contra hno
  exact h.1 ((isNormalIdeal_coverIdeal_iff_not_compl_hasHochsterConfig h.2).mpr hno)

end CoverIdealNormality

end SimpleGraph

/-! ### 4. Minimal Vertex Covers and Associated Primes -/

section MinimalVertexCoversAndAssociatedPrimes

private lemma colon_compl_indicator_eq_coordVarIdeal {V K : Type*} [Field K] [Finite V]
    (H : Hypergraph V) (C : Set V) (hC : H.IsMinimalVertexCover C) :
    ∃ α : V →₀ ℕ, (∀ v ∈ C, α v = 0) ∧
      (H.edgeIdeal K).colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) =
        MvPolynomial.coordVarIdeal K C := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hsq := H.isSquarefreeMonomialIdeal_edgeIdeal K
  let Cfin := C.toFinite.toFinset
  let compFin := Finset.univ \ Cfin
  let α : V →₀ ℕ := compFin.sum fun v ↦ Finsupp.single v 1
  have hα_app := SimpleGraph.sum_single_one_apply compFin
  refine ⟨α, fun v hv ↦ by
    have hvCfin : v ∈ Cfin := (Set.Finite.mem_toFinset C.toFinite).mpr hv
    rw [hα_app v, ite_eq_right (by simp [compFin, hvCfin])], ?_⟩
  rw [(hsq.isMonomialIdeal.isMonomialIdeal_colon_singleton_monomial α).ext_iff
    (MvPolynomial.isMonomialIdeal_coordVarIdeal K C)]
  intro β
  rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial, mul_one,
    H.monomial_mem_edgeIdeal_iff, MvPolynomial.mem_coordVarIdeal_iff,
    show (MvPolynomial.monomial β (1 : K)).support = {β} by
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨s, hsE, hs_sub⟩
    obtain ⟨v, hvs, hvC⟩ := hC.isVertexCover (s : Set V) hsE
    refine ⟨v, hvC, ?_⟩
    have hv_ba := hs_sub hvs
    have hvCfin : v ∈ Cfin := (Set.Finite.mem_toFinset C.toFinite).mpr hvC
    rw [Finsupp.mem_support_iff, add_apply,
      show α v = 0 by rw [hα_app v, ite_eq_right (by simp [compFin, hvCfin])], add_zero] at hv_ba
    omega
  · rintro ⟨v, hvC, hvβ⟩
    have hnot_vc : ¬ H.IsVertexCover (C \ {v}) := fun hsub ↦
      ((_root_.Hypergraph.isMinimalVertexCover_iff.mp hC).2 hsub Set.sdiff_subset ▸ hvC).2 rfl
    rw [_root_.Hypergraph.isVertexCover_iff] at hnot_vc
    push Not at hnot_vc
    obtain ⟨e, heE, hemp⟩ := hnot_vc
    let s := e.toFinite.toFinset
    have hs_coe : (s : Set V) = e := Set.Finite.coe_toFinset _
    refine ⟨s, hs_coe ▸ heE, fun w hws ↦ ?_⟩
    have hwe : w ∈ e := hs_coe ▸ Finset.mem_coe.mpr hws
    rw [Finsupp.mem_support_iff, add_apply]
    by_cases hwv : w = v
    · subst hwv; omega
    · have hw_not_C : w ∉ C := fun hwC ↦ by
        have hmem : w ∈ e ∩ (C \ {v}) := ⟨hwe, hwC, hwv⟩
        rw [hemp] at hmem
        exact hmem
      have hwCfin : w ∉ Cfin := fun hw' ↦ hw_not_C ((Set.Finite.mem_toFinset C.toFinite).mp hw')
      have hαw : α w = 1 := by
        rw [hα_app w, ite_eq_left (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwCfin⟩)]
      omega

private lemma isMinimalVertexCover_of_colon_monomial_eq {V K : Type*} [Field K] [Finite V]
    (H : Hypergraph V) (C : Set V) (α : V →₀ ℕ) (hα0 : ∀ v ∈ C, α v = 0)
    (hcol : (H.edgeIdeal K).colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) =
      MvPolynomial.coordVarIdeal K C) : H.IsMinimalVertexCover C := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hvc : H.IsVertexCover C := by
    rw [_root_.Hypergraph.isVertexCover_iff]
    intro e heE
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    let s := e.toFinite.toFinset
    have hs_coe : (s : Set V) = e := Set.Finite.coe_toFinset _
    have hs_mem : MvPolynomial.squarefreeMonomial K s ∈ MvPolynomial.coordVarIdeal K C := by
      rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul,
        MvPolynomial.squarefreeMonomial_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
        H.monomial_mem_edgeIdeal_iff]
      refine ⟨s, hs_coe ▸ heE, fun w hws ↦ ?_⟩
      rw [Finsupp.mem_support_iff, add_apply, SimpleGraph.sum_single_one_apply s w,
        ite_eq_left hws]
      omega
    rw [MvPolynomial.squarefreeMonomial_eq_monomial, MvPolynomial.mem_coordVarIdeal_iff,
      show (MvPolynomial.monomial (∑ u ∈ s, Finsupp.single u 1) (1 : K)).support =
        {∑ u ∈ s, Finsupp.single u 1} by
        rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]] at hs_mem
    obtain ⟨v, hvC, hv_supp⟩ := hs_mem _ (Finset.mem_singleton_self _)
    rw [SimpleGraph.sum_single_one_apply s v] at hv_supp
    have hvs : v ∈ s := by by_contra hnot; simp [hnot] at hv_supp
    have hmem : v ∈ e ∩ C := ⟨hs_coe ▸ Finset.mem_coe.mpr hvs, hvC⟩
    rw [hemp] at hmem
    exact hmem
  rw [_root_.Hypergraph.isMinimalVertexCover_iff_isVertexCover_and_satisfiesMurakamiUno,
    _root_.Hypergraph.satisfiesMurakamiUno_iff]
  refine ⟨hvc, fun v hvC ↦ ?_⟩
  have hv_col : MvPolynomial.X v ∈
      (H.edgeIdeal K).colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) := by
    rw [hcol, MvPolynomial.coordVarIdeal_def]
    exact Ideal.subset_span ⟨v, hvC, rfl⟩
  rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul, H.monomial_mem_edgeIdeal_iff] at hv_col
  obtain ⟨s, hsE, hs_sub⟩ := hv_col
  refine ⟨(s : Set V), hsE, Set.Subset.antisymm (fun w hw ↦ by_contra fun hwv ↦ by
    have hw_supp := hs_sub (Finset.mem_coe.mp hw.1)
    have hwv' : v ≠ w := fun h ↦ hwv (Set.mem_singleton_iff.mpr h.symm)
    simp only [Finsupp.mem_support_iff, add_apply, Finsupp.single_apply] at hw_supp
    rw [ite_eq_right hwv'.symm, zero_add] at hw_supp
    exact hw_supp (hα0 w hw.2)) (Set.singleton_subset_iff.mpr ⟨by_contra fun hvs ↦ by
      have hemp : (s : Set V) ∩ C = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hws hwC
        have hw_supp := hs_sub hws
        have hvw : v ≠ w := fun h ↦ hvs (h ▸ hws)
        simp only [Finsupp.mem_support_iff, add_apply, Finsupp.single_apply] at hw_supp
        rw [ite_eq_right hvw.symm, zero_add] at hw_supp
        exact hw_supp (hα0 w hwC)
      obtain ⟨w, hw⟩ := hvc (s : Set V) hsE
      rw [hemp] at hw
      exact hw, hvC⟩)⟩

/-- Over a field `K` and a finite vertex type `V`, a vertex subset `C : Set V` is an
inclusion-minimal vertex cover of a hypergraph `H` if and only if the coordinate-variable prime
ideal `MvPolynomial.coordVarIdeal K C` belongs to `(H.edgeIdeal K).associatedPrimes`. -/
theorem Hypergraph.isMinimalVertexCover_iff_mem_associatedPrimes {V K : Type*} [Field K]
    [Finite V] (H : Hypergraph V) (C : Set V) :
    H.IsMinimalVertexCover C ↔
      MvPolynomial.coordVarIdeal K C ∈ (H.edgeIdeal K).associatedPrimes := by
  have : Fintype V := Fintype.ofFinite V
  have hsq : MvPolynomial.IsSquarefreeMonomialIdeal (H.edgeIdeal K) :=
    H.isSquarefreeMonomialIdeal_edgeIdeal K
  have hpow := hsq.mem_associatedPrimes_coordVarIdeal_pow_iff 1 C
  simp only [pow_one, Nat.lt_one_iff] at hpow
  rw [hpow]
  exact ⟨colon_compl_indicator_eq_coordVarIdeal H C,
    fun ⟨α, hα0, hcol⟩ ↦ isMinimalVertexCover_of_colon_monomial_eq H C α hα0 hcol⟩

private lemma toHypergraph_edgeIdeal {V K : Type*} [CommSemiring K] (G : SimpleGraph V) :
    G.toHypergraph.edgeIdeal K = G.edgeIdeal K := by
  classical
  rw [_root_.Hypergraph.edgeIdeal_def, _root_.SimpleGraph.edgeIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_image, _root_.SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, ⟨u, v, hadj, hs_eq⟩, rfl⟩
    rw [show s = {u, v} from Finset.coe_injective (by simpa using hs_eq),
      MvPolynomial.squarefreeMonomial_def, Finset.prod_pair hadj.ne]
    exact ⟨u, v, hadj, rfl⟩
  · rintro ⟨u, v, hadj, rfl⟩
    exact ⟨{u, v}, ⟨u, v, hadj, Finset.coe_pair⟩,
      by rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_pair hadj.ne]⟩

private lemma toHypergraph_isVertexCover_iff {V : Type*} (G : SimpleGraph V) (C : Set V) :
    G.toHypergraph.IsVertexCover C ↔ G.IsVertexCover C := by
  rw [_root_.Hypergraph.isVertexCover_iff]
  simp only [_root_.SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq]
  refine ⟨fun h u v hadj ↦ ?_, fun h x ⟨u, v, hadj, hxe⟩ ↦ hxe ▸
    (h hadj).elim (fun hu ↦ ⟨u, Or.inl rfl, hu⟩) (fun hv ↦ ⟨v, Or.inr rfl, hv⟩)⟩
  obtain ⟨w, hw_pair, hwC⟩ := h {u, v} ⟨u, v, hadj, rfl⟩
  exact hw_pair.elim (fun hwu ↦ Or.inl (hwu ▸ hwC)) (fun hwv ↦ Or.inr (hwv ▸ hwC))

/-- Over a field `K` and a finite vertex type `V`, a vertex subset `C : Set V` is an
inclusion-minimal vertex cover of a simple graph `G` if and only if the coordinate-variable prime
ideal `MvPolynomial.coordVarIdeal K C` belongs to `(G.edgeIdeal K).associatedPrimes`. -/
theorem SimpleGraph.isMinimalVertexCover_iff_mem_associatedPrimes {V K : Type*} [Field K]
    [Finite V] (G : SimpleGraph V) (C : Set V) :
    G.IsMinimalVertexCover C ↔
      MvPolynomial.coordVarIdeal K C ∈ (G.edgeIdeal K).associatedPrimes := by
  have hmin : G.toHypergraph.IsMinimalVertexCover C ↔ G.IsMinimalVertexCover C := by
    rw [_root_.Hypergraph.isMinimalVertexCover_def, _root_.SimpleGraph.isMinimalVertexCover_def,
      show G.toHypergraph.IsVertexCover = G.IsVertexCover from
        funext fun S ↦ propext (toHypergraph_isVertexCover_iff G S)]
  rw [← hmin, ← toHypergraph_edgeIdeal (K := K) G]
  exact PaperLib.Hypergraph.isMinimalVertexCover_iff_mem_associatedPrimes G.toHypergraph C

end MinimalVertexCoversAndAssociatedPrimes

/-! ### 5. Concrete Examples on `Fin 6`, `Fin 5`, `Fin 4`, and `Fin 10` over `ℚ` -/

namespace SimpleGraph

open _root_.SimpleGraph

section Examples

/-- Disjoint union `K₃ ⊔ K₃` of two triangles on `Fin 6` (`{0, 1, 2}` and `{3, 4, 5}`). -/
@[expose] def k3DisjUnion : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨ (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v)
  symm.symm u v h := h.elim (fun ⟨hu, hv, hne⟩ ↦ Or.inl ⟨hv, hu, hne.symm⟩)
    (fun ⟨hu, hv, hne⟩ ↦ Or.inr ⟨hv, hu, hne.symm⟩)
  loopless.irrefl u h := by rcases h with ⟨_, _, hne⟩ | ⟨_, _, hne⟩ <;> exact hne rfl

/-- Decidability of adjacency for `k3DisjUnion`. -/
instance decidableRelK3DisjUnionAdj : DecidableRel k3DisjUnion.Adj :=
  fun u v ↦ decidable_of_iff
    ((u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨ (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v)) Iff.rfl

/-- Adjacency characterization for `k3DisjUnion`. -/
@[simp, grind =]
theorem k3DisjUnion_adj (u v : Fin 6) :
    k3DisjUnion.Adj u v ↔
      (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨ (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) := Iff.rfl

/-- `k3DisjUnion` (`K₃ ⊔ K₃` on `Fin 6`) admits a Hochster configuration. -/
theorem hasHochsterConfig_k3DisjUnion : k3DisjUnion.HasHochsterConfig := by
  let c₁ : cycleGraph 3 ↪g k3DisjUnion :=
    { toFun := fun i ↦ ⟨i.val, by omega⟩, inj' := fun i j h ↦ Fin.ext (Fin.mk.inj h),
      map_rel_iff' := by decide }
  let c₂ : cycleGraph 3 ↪g k3DisjUnion :=
    { toFun := fun j ↦ ⟨j.val + 3, by omega⟩,
      inj' := fun i j h ↦ Fin.ext (by { have := Fin.mk.inj h; omega }),
      map_rel_iff' := by decide }
  exact ⟨⟨3, 3, le_rfl, le_rfl, by decide, by decide, c₁, c₂, by decide⟩⟩

/-- Negative witness on `Fin 6`: `(k3DisjUnion.edgeIdeal ℚ)` is not a normal ideal. -/
theorem not_isNormalIdeal_edgeIdeal_k3DisjUnion : ¬ (k3DisjUnion.edgeIdeal ℚ).IsNormalIdeal :=
  (not_isNormalIdeal_edgeIdeal_iff k3DisjUnion).mpr hasHochsterConfig_k3DisjUnion

/-- The 5-cycle `cycleGraph 5` on `Fin 5` admits no Hochster configuration. -/
theorem not_hasHochsterConfig_cycleGraph_five : ¬ (cycleGraph 5).HasHochsterConfig := by
  rintro ⟨c⟩
  have hdisj : Disjoint (Finset.univ.image c.cycle₁) (Finset.univ.image c.cycle₂) :=
    Finset.disjoint_coe.mp (by
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact c.disjoint)
  have hcard1 : (Finset.univ.image c.cycle₁).card = c.k₁ := by
    rw [Finset.card_image_of_injective _ c.cycle₁.injective, Finset.card_univ, Fintype.card_fin]
  have hcard2 : (Finset.univ.image c.cycle₂).card = c.k₂ := by
    rw [Finset.card_image_of_injective _ c.cycle₂.injective, Finset.card_univ, Fintype.card_fin]
  have hle : (Finset.univ.image c.cycle₁ ∪ Finset.univ.image c.cycle₂).card ≤ 5 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
  rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2] at hle
  have hk1 := c.three_le_k₁
  have hk2 := c.three_le_k₂
  omega

/-- Positive witness on `Fin 5`: `((cycleGraph 5).edgeIdeal ℚ)` is a normal ideal. -/
theorem isNormalIdeal_edgeIdeal_cycleGraph_five : ((cycleGraph 5).edgeIdeal ℚ).IsNormalIdeal :=
  (isNormalIdeal_edgeIdeal_iff (cycleGraph 5)).mpr not_hasHochsterConfig_cycleGraph_five

/-- Complete bipartite graph `K_{2,2}` on `Fin 4` with parts `{0, 1}` and `{2, 3}`. -/
@[expose] def k22Fin4 : SimpleGraph (Fin 4) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
  symm.symm u v h := h.elim (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩) (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩)
  loopless.irrefl u h := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Decidability of adjacency for `k22Fin4`. -/
instance decidableRelK22Fin4Adj : DecidableRel k22Fin4.Adj :=
  fun u v ↦ decidable_of_iff ((u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)) Iff.rfl

/-- Adjacency characterization for `k22Fin4`. -/
@[simp, grind =]
theorem k22Fin4_adj (u v : Fin 4) :
    k22Fin4.Adj u v ↔ (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2) := Iff.rfl

/-- `k22Fin4` is bipartite. -/
theorem isBipartite_k22Fin4 : k22Fin4.IsBipartite :=
  ⟨Coloring.mk (fun u : Fin 4 ↦ if u.val < 2 then 0 else 1) (by decide)⟩

/-- Positive witness on `Fin 4`: the vertex-cover ideal `(k22Fin4.coverIdeal ℚ)` is normal. -/
theorem isNormalIdeal_coverIdeal_k22Fin4 : (k22Fin4.coverIdeal ℚ).IsNormalIdeal :=
  IsBipartite.isNormalIdeal_coverIdeal isBipartite_k22Fin4

/-- Disjoint union `C₅ ⊔ C₅` of two 5-cycles on `Fin 10` (`{0..4}` and `{5..9}`). -/
@[expose] def c5DisjUnion : SimpleGraph (Fin 10) where
  Adj u v := (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
    (5 ≤ u.val ∧ 5 ≤ v.val ∧ ((u.val - 5 + 1) % 5 = v.val - 5 ∨ (v.val - 5 + 1) % 5 = u.val - 5))
  symm.symm u v h := h.elim (fun ⟨hu, hv, huv⟩ ↦ Or.inl ⟨hv, hu, huv.symm⟩)
    (fun ⟨hu, hv, huv⟩ ↦ Or.inr ⟨hv, hu, huv.symm⟩)
  loopless.irrefl u h := by rcases h with ⟨_, _, huv⟩ | ⟨_, _, huv⟩ <;> omega

/-- Decidability of adjacency for `c5DisjUnion`. -/
instance decidableRelC5DisjUnionAdj : DecidableRel c5DisjUnion.Adj :=
  fun u v ↦ decidable_of_iff
    ((u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
    (5 ≤ u.val ∧ 5 ≤ v.val ∧
      ((u.val - 5 + 1) % 5 = v.val - 5 ∨ (v.val - 5 + 1) % 5 = u.val - 5))) Iff.rfl

/-- Adjacency characterization for `c5DisjUnion`. -/
@[simp, grind =]
theorem c5DisjUnion_adj (u v : Fin 10) :
    c5DisjUnion.Adj u v ↔
      (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
      (5 ≤ u.val ∧ 5 ≤ v.val ∧
        ((u.val - 5 + 1) % 5 = v.val - 5 ∨ (v.val - 5 + 1) % 5 = u.val - 5)) := Iff.rfl

/-- `c5DisjUnion` (`C₅ ⊔ C₅` on `Fin 10`) admits a Hochster configuration. -/
theorem hasHochsterConfig_c5DisjUnion : c5DisjUnion.HasHochsterConfig := by
  let c₁ : cycleGraph 5 ↪g c5DisjUnion :=
    { toFun := fun i ↦ ⟨i.val, by omega⟩, inj' := fun i j h ↦ Fin.ext (Fin.mk.inj h),
      map_rel_iff' := by decide }
  let c₂ : cycleGraph 5 ↪g c5DisjUnion :=
    { toFun := fun j ↦ ⟨j.val + 5, by omega⟩,
      inj' := fun i j h ↦ Fin.ext (by { have := Fin.mk.inj h; omega }),
      map_rel_iff' := by decide }
  exact ⟨⟨5, 5, by decide, by decide, by decide, by decide, c₁, c₂, by decide⟩⟩

private lemma c5_not_triangle (p q r : ℕ) (_hp : p < 5) (_hq : q < 5) (_hr : r < 5)
    (_hpq : p ≠ q) (_hpr : p ≠ r) (_hqr : q ≠ r) :
    ¬ (((p + 1) % 5 = q ∨ (q + 1) % 5 = p) ∧ ((p + 1) % 5 = r ∨ (r + 1) % 5 = p) ∧
      ((q + 1) % 5 = r ∨ (r + 1) % 5 = q)) := by
  omega

/-- The complement `(c5DisjUnion)ᶜ` on `Fin 10` has independence number `2`. -/
theorem indepNum_c5DisjUnion_compl : c5DisjUnionᶜ.indepNum = 2 := by
  have hle : c5DisjUnionᶜ.indepNum ≤ 2 := by
    obtain ⟨S, hS⟩ := c5DisjUnionᶜ.exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    by_contra hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < S.card)
    have hpair_lt : ∀ x y : Fin 10, x ≠ y → (x.val < 5 ↔ ¬ y.val < 5) → c5DisjUnionᶜ.Adj x y := by
      intro x y hxy hdiff
      rw [compl_adj, c5DisjUnion_adj]
      exact ⟨hxy, fun h ↦ by rcases h with ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩ <;> omega⟩
    have hadj : c5DisjUnionᶜ.Adj a b ∨ c5DisjUnionᶜ.Adj a c ∨ c5DisjUnionᶜ.Adj b c := by
      by_cases ha5 : a.val < 5 <;> by_cases hb5 : b.val < 5 <;> by_cases hc5 : c.val < 5
      · have htri := c5_not_triangle a.val b.val c.val ha5 hb5 hc5
          (Fin.val_ne_of_ne hab) (Fin.val_ne_of_ne hac) (Fin.val_ne_of_ne hbc)
        by_contra hnone
        push Not at hnone
        simp only [compl_adj, c5DisjUnion_adj, not_and, not_not] at hnone
        have h1 : (a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val := by
          rcases hnone.1 hab with ⟨_, _, h⟩ | ⟨h, _⟩
          · exact h
          · omega
        have h2 : (a.val + 1) % 5 = c.val ∨ (c.val + 1) % 5 = a.val := by
          rcases hnone.2.1 hac with ⟨_, _, h⟩ | ⟨h, _⟩
          · exact h
          · omega
        have h3 : (b.val + 1) % 5 = c.val ∨ (c.val + 1) % 5 = b.val := by
          rcases hnone.2.2 hbc with ⟨_, _, h⟩ | ⟨h, _⟩
          · exact h
          · omega
        exact htri ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl (hpair_lt a c hac (by simp [ha5, hc5])))
      · exact Or.inl (hpair_lt a b hab (by simp [ha5, hb5]))
      · exact Or.inl (hpair_lt a b hab (by simp [ha5, hb5]))
      · exact Or.inl (hpair_lt a b hab (by simp [ha5, hb5]))
      · exact Or.inr (Or.inr (hpair_lt b c hbc (by simp [hb5, hc5])))
      · exact Or.inr (Or.inr (hpair_lt b c hbc (by simp [hb5, hc5])))
      · have htri := c5_not_triangle (a.val - 5) (b.val - 5) (c.val - 5) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        by_contra hnone
        push Not at hnone
        simp only [compl_adj, c5DisjUnion_adj, not_and, not_not] at hnone
        have h1 : (a.val - 5 + 1) % 5 = b.val - 5 ∨ (b.val - 5 + 1) % 5 = a.val - 5 := by
          rcases hnone.1 hab with ⟨h, _⟩ | ⟨_, _, h⟩
          · omega
          · exact h
        have h2 : (a.val - 5 + 1) % 5 = c.val - 5 ∨ (c.val - 5 + 1) % 5 = a.val - 5 := by
          rcases hnone.2.1 hac with ⟨h, _⟩ | ⟨_, _, h⟩
          · omega
          · exact h
        have h3 : (b.val - 5 + 1) % 5 = c.val - 5 ∨ (c.val - 5 + 1) % 5 = b.val - 5 := by
          rcases hnone.2.2 hbc with ⟨h, _⟩ | ⟨_, _, h⟩
          · omega
          · exact h
        exact htri ⟨h1, h2, h3⟩
    rcases hadj with h | h | h
    · exact hS.isIndepSet ha hb hab h
    · exact hS.isIndepSet ha hc hac h
    · exact hS.isIndepSet hb hc hbc h
  have hge : 2 ≤ c5DisjUnionᶜ.indepNum := by
    have hind : c5DisjUnionᶜ.IsIndepSet (({0, 1} : Finset (Fin 10)) : Set (Fin 10)) := by
      intro x hx y hy hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hne
      · decide
      · decide
      · exact absurd rfl hne
    simpa using hind.card_le_indepNum
  omega

/-- Negative witness on `Fin 10`: the vertex-cover ideal `((c5DisjUnionᶜ).coverIdeal ℚ)` is not
normal, with `c5DisjUnionᶜ.indepNum = 2`. -/
theorem not_isNormalIdeal_coverIdeal_c5DisjUnion_compl :
    ¬ (c5DisjUnionᶜ.coverIdeal ℚ).IsNormalIdeal := by
  have hcompl : (c5DisjUnionᶜ)ᶜ.HasHochsterConfig := by
    rw [compl_compl]
    exact hasHochsterConfig_c5DisjUnion
  have hiff := isNormalIdeal_coverIdeal_iff_not_compl_hasHochsterConfig (K := ℚ)
    (G := c5DisjUnionᶜ) (le_of_eq indepNum_c5DisjUnion_compl)
  exact hiff.not.mpr fun hnn ↦ hnn hcompl

end Examples

end SimpleGraph

end PaperLib

end
