module

public import PaperLib.Combinatorics.EnhancedHypercube.InitialSegment

import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.SpecialBijection

/-!
# Edge Isoperimetry and $h$-Extra Edge-Connectivity of Enhanced Hypercubes

This module proves the edge-isoperimetric theorems and exact $h$-extra edge-connectivity formulas
for hypercubes $Q_n$, folded hypercubes $Q_{d, 1}$, and general $(n, k)$-enhanced hypercubes
$Q_{n, k}$ ($1 \le k \le n - 1$):

1. **Hypercube edge isoperimetry, profiles, and superadditivity**:
   `SimpleGraph.card_internalEdgeFinset_hypercubeGraph_le`, exact profiles
   `SimpleGraph.maxTwoMulInternalEdges_hypercubeGraph`,
   `SimpleGraph.minEdgeBoundaryCard_hypercubeGraph`, and
   `SimpleGraph.biconnectedMinEdgeBoundaryCard_hypercubeGraph`, binary-expansion evaluation
   `SimpleGraph.maxTwoMulInternalEdges_hypercubeGraph_sum_pow`, and superadditivity
   `SimpleGraph.maxTwoMulInternalEdges_hypercubeGraph_superadditive`.
2. **Folded hypercube edge isoperimetry ($Q_{d, 1}$)**:
   `SimpleGraph.card_internalEdgeFinset_enhancedHypercubeGraph_one_le`, proved by induction on
   $d \ge 2$ via complement duality, matching decomposition into the $d$ coordinate matchings and
   the antipodal matching, matching-transitive automorphisms of $Q_{d, 1}$, and slicing into
   union/intersection subsets $A_0 \cup A_1$ and $A_0 \cap A_1$.
3. **Enhanced hypercube edge isoperimetry and exact profiles ($Q_{n, k}$)**:
   `SimpleGraph.card_internalEdgeFinset_enhancedHypercubeGraph_le` (by induction on $k \ge 1$ via
   `enhancedHypercubeGraphSuccIsoBoxProd`), together with exact formulas for
   `maxTwoMulInternalEdges`, `minEdgeBoundaryCard`, and `biconnectedMinEdgeBoundaryCard`.
4. **Dyadic linear upper bounds and $h$-extra edge-connectivity**:
   `SimpleGraph.two_mul_digitSumPrefix_two_le_mul`, strict inequality
   `SimpleGraph.two_mul_digitSumPrefix_two_lt_mul`,
   `SimpleGraph.maxTwoMulInternalEdges_hypercubeGraph_le_mul`,
   `SimpleGraph.maxTwoMulInternalEdges_enhancedHypercubeGraph_le_succ_mul`,
   `SimpleGraph.extraEdgeConnectivity_enhancedHypercubeGraph`,
   `SimpleGraph.extraEdgeConnectivity_enhancedHypercubeGraph_ne_top`, half-cube evaluations at
   $m = 2^{n - 1}$, and concrete witnesses on $Q_{4, 2}$ and $Q_{3, 1}$.

## Main declarations

- **Hypercube isoperimetry and profiles**:
  `SimpleGraph.card_internalEdgeFinset_hypercubeGraph_le`,
  `SimpleGraph.maxTwoMulInternalEdges_hypercubeGraph`,
  `SimpleGraph.maxTwoMulInternalEdges_hypercubeGraph_eq_initialBinFinset`,
  `SimpleGraph.maxTwoMulInternalEdges_hypercubeGraph_sum_pow`,
  `SimpleGraph.minEdgeBoundaryCard_hypercubeGraph`,
  `SimpleGraph.biconnectedMinEdgeBoundaryCard_hypercubeGraph`,
  `SimpleGraph.biconnectedMinEdgeBoundaryCard_hypercubeGraph_eq_sub_maxTwoMulInternalEdges`,
  `SimpleGraph.maxTwoMulInternalEdges_hypercubeGraph_superadditive`.
- **Folded hypercube edge isoperimetry**:
  `SimpleGraph.card_internalEdgeFinset_enhancedHypercubeGraph_one_le`.
- **Enhanced hypercube edge isoperimetry and profiles**:
  `SimpleGraph.card_internalEdgeFinset_enhancedHypercubeGraph_le`,
  `SimpleGraph.maxTwoMulInternalEdges_enhancedHypercubeGraph`,
  `SimpleGraph.maxTwoMulInternalEdges_enhancedHypercubeGraph_eq_initialBinFinset`,
  `SimpleGraph.minEdgeBoundaryCard_enhancedHypercubeGraph`,
  `SimpleGraph.biconnectedMinEdgeBoundaryCard_enhancedHypercubeGraph`,
  `SimpleGraph.biconnectedMinEdgeBoundaryCard_enhancedHypercubeGraph_eq_sub_maxTwoMulInternalEdges`.
- **Dyadic linear bounds and $h$-extra edge-connectivity**:
  `SimpleGraph.two_mul_digitSumPrefix_two_le_mul`,
  `SimpleGraph.two_mul_digitSumPrefix_two_lt_mul`,
  `SimpleGraph.maxTwoMulInternalEdges_hypercubeGraph_le_mul`,
  `SimpleGraph.maxTwoMulInternalEdges_enhancedHypercubeGraph_le_succ_mul`,
  `SimpleGraph.extraEdgeConnectivity_enhancedHypercubeGraph_eq_iInf_biconnectedMinEdgeBoundaryCard`,
  `SimpleGraph.extraEdgeConnectivity_enhancedHypercubeGraph`,
  `SimpleGraph.extraEdgeConnectivity_enhancedHypercubeGraph_ne_top`,
  `SimpleGraph.biconnectedMinEdgeBoundaryCard_enhancedHypercubeGraph_one_half`,
  `SimpleGraph.biconnectedMinEdgeBoundaryCard_enhancedHypercubeGraph_half`.
- **Concrete witnesses**:
  `SimpleGraph.extraEdgeConnectivity_enhancedHypercubeGraph_four_two_four`,
  `SimpleGraph.extraEdgeConnectivity_enhancedHypercubeGraph_three_one_four`.

## References

* Yali Sun, Mingzu Zhang, Xing Feng, Xing Yang, *A concentration phenomenon for $h$-extra
  edge-connectivity reliability analysis of enhanced hypercubes $Q_{n,2}$ with exponentially
  many faulty links*, arXiv:2404.17150 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Hypercube Edge Isoperimetry, Exact Profiles, and Superadditivity -/

section HypercubeIsoperimetry

/-- Edge-isoperimetric upper bound on `hypercubeGraph n`: every vertex subset `A` spans at most
`Nat.digitSumPrefix 2 A.card` internal edges. -/
theorem card_internalEdgeFinset_hypercubeGraph_le (n : ℕ) (A : Finset (Fin n → Bool)) :
    #((hypercubeGraph n).internalEdgeFinset A) ≤ Nat.digitSumPrefix 2 A.card := by
  have hm : A.card ≤ 2 ^ n := by simpa using Finset.card_le_univ A
  calc
    #((hypercubeGraph n).internalEdgeFinset A)
        = ((hypercubeGraph n).edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ A)).card := by
          rw [internalEdgeFinset_def]
    _ ≤ ((hypercubeGraph n).edgeFinset.filter
          (fun e ↦ ∀ x ∈ e, x ∈ PaperLib.Subcube.initialBinFinset A.card n)).card :=
          PaperLib.Subcube.card_edgeFinset_filter_le_initialBinFinset rfl
    _ = #((hypercubeGraph n).internalEdgeFinset (PaperLib.Subcube.initialBinFinset A.card n)) := by
          rw [internalEdgeFinset_def]
    _ = Nat.digitSumPrefix 2 A.card := card_internalEdgeFinset_hypercubeGraph_initialBinFinset hm

/-- For `m ≤ 2 ^ n`, `maxTwoMulInternalEdges (hypercubeGraph n) m = 2 * Nat.digitSumPrefix 2 m`. -/
theorem maxTwoMulInternalEdges_hypercubeGraph {n m : ℕ} (hm : m ≤ 2 ^ n) :
    (hypercubeGraph n).maxTwoMulInternalEdges m = 2 * Nat.digitSumPrefix 2 m := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA_card, hA_eq⟩ :=
      (hypercubeGraph n).exists_card_eq_and_two_mul_card_internalEdgeFinset_eq_max
        (by simpa using hm)
    rw [← hA_eq, ← hA_card]
    exact Nat.mul_le_mul_left 2 (card_internalEdgeFinset_hypercubeGraph_le n A)
  · rw [← card_internalEdgeFinset_hypercubeGraph_initialBinFinset hm]
    exact (hypercubeGraph n).two_mul_card_internalEdgeFinset_le_maxTwoMulInternalEdges
      (PaperLib.Subcube.card_initialBinFinset hm)

/-- For `m ≤ 2 ^ n`, `maxTwoMulInternalEdges (hypercubeGraph n) m` is attained by the initial
binary segment `PaperLib.Subcube.initialBinFinset m n`. -/
theorem maxTwoMulInternalEdges_hypercubeGraph_eq_initialBinFinset {n m : ℕ} (hm : m ≤ 2 ^ n) :
    (hypercubeGraph n).maxTwoMulInternalEdges m =
      2 * #((hypercubeGraph n).internalEdgeFinset (PaperLib.Subcube.initialBinFinset m n)) := by
  rw [maxTwoMulInternalEdges_hypercubeGraph hm,
    card_internalEdgeFinset_hypercubeGraph_initialBinFinset hm]

/-- Binary-expansion evaluation of `maxTwoMulInternalEdges (hypercubeGraph n)` at a sum of strictly
decreasing powers of `2` not exceeding `2 ^ n`. -/
theorem maxTwoMulInternalEdges_hypercubeGraph_sum_pow {n r : ℕ} {t : Fin r → ℕ} (ht : StrictAnti t)
    (hm : ∑ i : Fin r, 2 ^ t i ≤ 2 ^ n) :
    (hypercubeGraph n).maxTwoMulInternalEdges (∑ i : Fin r, 2 ^ t i) =
      (∑ i : Fin r, t i * 2 ^ t i) + ∑ i : Fin r, 2 * (i : ℕ) * 2 ^ t i := by
  rw [maxTwoMulInternalEdges_hypercubeGraph hm, Nat.two_mul_digitSumPrefix_two_sum_pow ht]

/-- Exact minimum edge-boundary cardinality in `hypercubeGraph n` for `m ≤ 2 ^ n`. -/
theorem minEdgeBoundaryCard_hypercubeGraph {n m : ℕ} (hm : m ≤ 2 ^ n) :
    (hypercubeGraph n).minEdgeBoundaryCard m = n * m - 2 * Nat.digitSumPrefix 2 m := by
  rw [(isRegularOfDegree_hypercubeGraph n).minEdgeBoundaryCard_eq_mul_sub_maxTwoMulInternalEdges
      (by simpa using hm), maxTwoMulInternalEdges_hypercubeGraph hm]

/-- Exact biconnected edge-boundary profile in `hypercubeGraph n` for `1 ≤ m < 2 ^ n`. -/
theorem biconnectedMinEdgeBoundaryCard_hypercubeGraph {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < 2 ^ n) :
    (hypercubeGraph n).biconnectedMinEdgeBoundaryCard m =
      ((n * m - 2 * Nat.digitSumPrefix 2 m : ℕ) : ℕ∞) := by
  have hm : m ≤ 2 ^ n := hmn.le
  rw [← minEdgeBoundaryCard_hypercubeGraph hm]
  refine (hypercubeGraph n).biconnectedMinEdgeBoundaryCard_eq_minEdgeBoundaryCard_of_exists
    ⟨PaperLib.Subcube.initialBinFinset m n, PaperLib.Subcube.card_initialBinFinset hm,
      isBiconnectedSubset_hypercubeGraph_initialBinFinset hm1 hmn, ?_⟩
  have hsum :=
    (isRegularOfDegree_hypercubeGraph n).two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset
      (PaperLib.Subcube.initialBinFinset m n)
  rw [PaperLib.Subcube.card_initialBinFinset hm,
    card_internalEdgeFinset_hypercubeGraph_initialBinFinset hm] at hsum
  rw [minEdgeBoundaryCard_hypercubeGraph hm]; omega

/-- Biconnected edge-boundary profile of `hypercubeGraph n` in terms of `maxTwoMulInternalEdges`
for `1 ≤ m < 2 ^ n`. -/
theorem biconnectedMinEdgeBoundaryCard_hypercubeGraph_eq_sub_maxTwoMulInternalEdges
    {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < 2 ^ n) :
    (hypercubeGraph n).biconnectedMinEdgeBoundaryCard m =
      ((n * m - (hypercubeGraph n).maxTwoMulInternalEdges m : ℕ) : ℕ∞) := by
  rw [biconnectedMinEdgeBoundaryCard_hypercubeGraph hm1 hmn,
    maxTwoMulInternalEdges_hypercubeGraph hmn.le]

/-- Superadditivity of `maxTwoMulInternalEdges` on `hypercubeGraph n`: whenever `m₀ ≤ m₁` and
`m₀ + m₁ ≤ 2 ^ n`,
`ex_{m₀}(Q_n) + ex_{m₁}(Q_n) + 2 * m₀ ≤ ex_{m₀ + m₁}(Q_n)`. -/
theorem maxTwoMulInternalEdges_hypercubeGraph_superadditive {n m₀ m₁ : ℕ} (hle : m₀ ≤ m₁)
    (hsum : m₀ + m₁ ≤ 2 ^ n) :
    (hypercubeGraph n).maxTwoMulInternalEdges m₀ + (hypercubeGraph n).maxTwoMulInternalEdges m₁ +
        2 * m₀ ≤
      (hypercubeGraph n).maxTwoMulInternalEdges (m₀ + m₁) := by
  rw [maxTwoMulInternalEdges_hypercubeGraph (by omega),
    maxTwoMulInternalEdges_hypercubeGraph (by omega),
    maxTwoMulInternalEdges_hypercubeGraph hsum]
  exact Nat.two_mul_digitSumPrefix_two_superadditive hle

end HypercubeIsoperimetry

/-! ### 2. Edge-Isoperimetric Theorem for Folded Hypercubes $Q_{d, 1}$ -/

section FoldedHypercubeIsoperimetry

private lemma card_internalEdgeFinset_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (e : G ≃g H) (A : Finset V) :
    #(H.internalEdgeFinset (A.map e.toEquiv.toEmbedding)) = #(G.internalEdgeFinset A) := by
  refine Finset.card_bij (fun s _ ↦ s.map e.symm) (fun s hs ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective e.symm.injective h) (fun s hs ↦ ?_)
  · induction s using Sym2.ind with | _ u v =>
    obtain ⟨hadj, hu, hv⟩ := (mk_mem_internalEdgeFinset H).mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
    change s(e.symm (e x), e.symm (e y)) ∈ G.internalEdgeFinset A
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact (mk_mem_internalEdgeFinset G).mpr ⟨e.map_rel_iff.mp hadj, hx, hy⟩
  · induction s using Sym2.ind with | _ x y =>
    obtain ⟨hadj, hx, hy⟩ := (mk_mem_internalEdgeFinset G).mp hs
    refine ⟨s(e x, e y), (mk_mem_internalEdgeFinset H).mpr ⟨e.map_rel_iff.mpr hadj,
      Finset.mem_map.mpr ⟨x, hx, rfl⟩, Finset.mem_map.mpr ⟨y, hy, rfl⟩⟩, ?_⟩
    change s(e.symm (e x), e.symm (e y)) = s(x, y)
    rw [e.symm_apply_apply, e.symm_apply_apply]

private lemma folded_base_two (A : Finset (Fin 2 → Bool)) :
    #((enhancedHypercubeGraph 2 1).internalEdgeFinset A) ≤
      Nat.digitSumPrefix 2 A.card + (A.card - 2 ^ (2 - 1)) := by
  have hdeg : ∀ v ∈ A, #(A.filter ((enhancedHypercubeGraph 2 1).Adj v ·)) ≤ A.card - 1 :=
    fun v hv ↦ (Finset.card_le_card fun w hw ↦
      Finset.mem_erase.mpr ⟨((Finset.mem_filter.mp hw).2.ne).symm,
        (Finset.mem_filter.mp hw).1⟩).trans (by rw [Finset.card_erase_of_mem hv])
  have h2e : 2 * #((enhancedHypercubeGraph 2 1).internalEdgeFinset A) ≤ A.card * (A.card - 1) := by
    let S := (A ×ˢ A).filter fun p ↦ (enhancedHypercubeGraph 2 1).Adj p.1 p.2
    have hS_le : #S ≤ A.card * (A.card - 1) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
        fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1]
      calc
        ∑ v ∈ A, #(S.filter fun p ↦ p.1 = v)
            ≤ ∑ v ∈ A, #(A.filter ((enhancedHypercubeGraph 2 1).Adj v ·)) := by
              refine Finset.sum_le_sum fun v _ ↦ Finset.card_le_card_of_injOn Prod.snd
                (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext
                  ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h)
              obtain ⟨hpS, rfl⟩ := Finset.mem_filter.mp hp
              exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hpS).1).2,
                (Finset.mem_filter.mp hpS).2⟩
        _ ≤ ∑ _v ∈ A, (A.card - 1) := Finset.sum_le_sum hdeg
        _ = A.card * (A.card - 1) := by simp
    have hS_eq : #S = 2 * #((enhancedHypercubeGraph 2 1).internalEdgeFinset A) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p ↦ s(p.1, p.2))
        (t := (enhancedHypercubeGraph 2 1).internalEdgeFinset A) fun p hp ↦
          (mk_mem_internalEdgeFinset _).mpr ⟨(Finset.mem_filter.mp hp).2,
            (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1,
            (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩]
      have htwo : ∀ e ∈ (enhancedHypercubeGraph 2 1).internalEdgeFinset A,
          #(S.filter fun p ↦ s(p.1, p.2) = e) = 2 := fun e he ↦ by
        induction e using Sym2.ind with | _ u v =>
        obtain ⟨hadj, hu, hv⟩ := (mk_mem_internalEdgeFinset _).mp he
        have hset : S.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨x, y⟩
          simp only [S, Finset.mem_filter, Finset.mem_product, Sym2.eq_iff, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ h.elim
            (fun ⟨rfl, rfl⟩ ↦ ⟨⟨⟨hu, hv⟩, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩)
            (fun ⟨rfl, rfl⟩ ↦ ⟨⟨⟨hv, hu⟩, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩)⟩
        rw [hset, Finset.card_pair (fun h ↦ hadj.ne (Prod.mk.inj h).1)]
      rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hle4 : A.card ≤ 4 := by simpa using Finset.card_le_univ A
  have hcheck : ∀ m ≤ 4, m * (m - 1) ≤ 2 * (Nat.digitSumPrefix 2 m + (m - 2)) := by decide
  have := hcheck A.card hle4
  omega

private lemma folded_complement_duality {d : ℕ} (hd : 2 ≤ d)
    (hsmall : ∀ B : Finset (Fin d → Bool), B.card ≤ 2 ^ (d - 1) →
      #((enhancedHypercubeGraph d 1).internalEdgeFinset B) ≤ Nat.digitSumPrefix 2 B.card)
    (A : Finset (Fin d → Bool)) :
    #((enhancedHypercubeGraph d 1).internalEdgeFinset A) ≤
      Nat.digitSumPrefix 2 A.card + (A.card - 2 ^ (d - 1)) := by
  by_cases hle : A.card ≤ 2 ^ (d - 1)
  · exact (hsmall A hle).trans (Nat.le_add_right _ _)
  · have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
    have hcard_le : A.card ≤ 2 ^ d := by simpa using Finset.card_le_univ A
    have hAc_card : Aᶜ.card = 2 ^ d - A.card := by simp [Finset.card_compl]
    have hAc_bound := hsmall Aᶜ (by omega)
    rw [hAc_card] at hAc_bound
    have hreg := isRegularOfDegree_enhancedHypercubeGraph (n := d) (k := 1) (by omega) (by omega)
    have hA_sum := hreg.two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset A
    have hAc_sum := hreg.two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset Aᶜ
    rw [cutEdgeFinset_compl, hAc_card] at hAc_sum
    have hdual := Nat.two_mul_digitSumPrefix_two_add_mul_two_pow hcard_le
    have hmul : (d + 1) * (2 ^ d - A.card) + (d + 1) * A.card = (d + 1) * 2 ^ d := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hcard_le]
    have hlin1 : (d + 1) * A.card = d * A.card + A.card := by ring
    have hlin2 : (d + 1) * 2 ^ d = d * 2 ^ d + 2 ^ d := by ring
    have h2sub : 2 * (A.card - 2 ^ (d - 1)) + 2 ^ d = 2 * A.card := by omega
    have hA_eq : 2 * #((enhancedHypercubeGraph d 1).internalEdgeFinset A) +
        (d + 1) * (2 ^ d - A.card) =
        2 * #((enhancedHypercubeGraph d 1).internalEdgeFinset Aᶜ) + (d + 1) * A.card := by omega
    have hstep1 : 2 * #((enhancedHypercubeGraph d 1).internalEdgeFinset A) + (d + 1) * 2 ^ d =
        2 * #((enhancedHypercubeGraph d 1).internalEdgeFinset Aᶜ) + 2 * ((d + 1) * A.card) := by
      linarith
    have hstep2 : 2 * #((enhancedHypercubeGraph d 1).internalEdgeFinset A) + d * 2 ^ d + 2 ^ d ≤
        2 * Nat.digitSumPrefix 2 (2 ^ d - A.card) + 2 * d * A.card + 2 * A.card := by linarith
    omega

private lemma folded_matching_involution_card {d : ℕ} (A : Finset (Fin d → Bool))
    (f : (Fin d → Bool) → (Fin d → Bool)) (hinv : Function.Involutive f)
    (hadj : ∀ x, (enhancedHypercubeGraph d 1).Adj x (f x)) :
    2 * #((A.filter (fun x ↦ f x ∈ A)).image (fun x ↦ s(x, f x))) ≤ A.card := by
  let S := A.filter (fun x ↦ f x ∈ A)
  let M := S.image (fun x ↦ s(x, f x))
  have hS_le : #S ≤ A.card := Finset.card_filter_le _ _
  have hS_eq : #S = 2 * #M := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x ↦ s(x, f x)) (t := M)
      (fun x hx ↦ Finset.mem_image_of_mem _ hx)]
    have htwo : ∀ e ∈ M, #(S.filter (fun x ↦ s(x, f x) = e)) = 2 := fun e he ↦ by
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hxA, hfxA⟩ := Finset.mem_filter.mp hxS
      have hset : S.filter (fun y ↦ s(y, f y) = s(x, f x)) = {x, f x} := by
        ext y
        simp only [S, Finset.mem_filter, Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1),
          fun h ↦ h.elim (fun h1 ↦ ⟨⟨h1 ▸ hxA, h1 ▸ hfxA⟩, Or.inl ⟨h1, h1 ▸ rfl⟩⟩)
            (fun h2 ↦ ⟨⟨h2 ▸ hfxA, by rw [h2, hinv x]; exact hxA⟩,
              Or.inr ⟨h2, by rw [h2, hinv x]⟩⟩)⟩
      rw [hset, Finset.card_pair (hadj x).ne]
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  change 2 * #M ≤ A.card; omega

private lemma card_matching_iso {d : ℕ} (A : Finset (Fin d → Bool))
    (f g : (Fin d → Bool) → (Fin d → Bool))
    (α : enhancedHypercubeGraph d 1 ≃g enhancedHypercubeGraph d 1)
    (hcomm : ∀ x, α (f x) = g (α x)) :
    #(((A.map α.toEquiv.toEmbedding).filter (fun y ↦ g y ∈ A.map α.toEquiv.toEmbedding)).image
        (fun y ↦ s(y, g y))) =
      #((A.filter (fun x ↦ f x ∈ A)).image (fun x ↦ s(x, f x))) := by
  refine Finset.card_bij (fun s _ ↦ s.map α.symm) (fun s hs ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective α.symm.injective h) (fun s hs ↦ ?_)
  · obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hyA', hgyA'⟩ := Finset.mem_filter.mp hyF
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp hyA'
    obtain ⟨z, hzA, hz_eq⟩ := Finset.mem_map.mp hgyA'
    have hfx_eq : f x = z := α.injective ((hcomm x).trans hz_eq.symm)
    have hmap : s(α x, g (α x)).map α.symm = s(x, f x) := by
      change s(α.symm (α x), α.symm (g (α x))) = s(x, f x)
      rw [← hcomm x, α.symm_apply_apply, α.symm_apply_apply]
    exact hmap ▸ Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, hfx_eq ▸ hzA⟩, rfl⟩
  · obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hxA, hfxA⟩ := Finset.mem_filter.mp hxF
    refine ⟨s(α x, g (α x)), Finset.mem_image.mpr ⟨α x, Finset.mem_filter.mpr
      ⟨Finset.mem_map.mpr ⟨x, hxA, rfl⟩, hcomm x ▸ Finset.mem_map.mpr ⟨f x, hfxA, rfl⟩⟩, rfl⟩, ?_⟩
    change s(α.symm (α x), α.symm (g (α x))) = s(x, f x)
    rw [← hcomm x, α.symm_apply_apply, α.symm_apply_apply]

private lemma folded_matching_decomp {d : ℕ} (hd : 2 ≤ d) (A : Finset (Fin d → Bool)) :
    ∃ (e : ℕ), #((enhancedHypercubeGraph d 1).internalEdgeFinset A) ≤ (d + 1) * e ∧
      2 * e ≤ A.card ∧
      (∃ α : enhancedHypercubeGraph d 1 ≃g enhancedHypercubeGraph d 1,
        #(((A.map α.toEquiv.toEmbedding).filter (fun x ↦
          Function.update x ⟨d - 1, by omega⟩ (!x ⟨d - 1, by omega⟩) ∈
            A.map α.toEquiv.toEmbedding)).image
          (fun x ↦ s(x, Function.update x ⟨d - 1, by omega⟩ (!x ⟨d - 1, by omega⟩)))) = e) := by
  let fl : Fin d → (Fin d → Bool) → (Fin d → Bool) := fun j x ↦ Function.update x j (!x j)
  have hfl_inv : ∀ j, Function.Involutive (fl j) := fun j x ↦
    funext fun i ↦ by by_cases hij : i = j <;> simp [fl, hij]
  have hfl_adj : ∀ j x, (enhancedHypercubeGraph d 1).Adj x (fl j x) := fun j x ↦
    Or.inl (adj_hypercubeGraph_update x j (Bool.not_ne_self _))
  have hfc_adj : ∀ x, (enhancedHypercubeGraph d 1).Adj x (kComplementaryFlip d 1 x) := fun x ↦
    Or.inr ⟨(kComplementaryFlip_ne (by omega) (by omega) x).symm, rfl⟩
  let M : Option (Fin d) → Finset (Sym2 (Fin d → Bool)) := fun o ↦
    match o with
    | some j => (A.filter (fun x ↦ fl j x ∈ A)).image (fun x ↦ s(x, fl j x))
    | none => (A.filter (fun x ↦ kComplementaryFlip d 1 x ∈ A)).image
        (fun x ↦ s(x, kComplementaryFlip d 1 x))
  have hcov : (enhancedHypercubeGraph d 1).internalEdgeFinset A ⊆
      (Finset.univ : Finset (Option (Fin d))).biUnion M := fun s hs ↦ by
    induction s using Sym2.ind with | _ x y =>
    obtain ⟨hadj, hxA, hyA⟩ := (mk_mem_internalEdgeFinset _).mp hs
    rw [Finset.mem_biUnion]
    rcases hadj with hq | ⟨-, rfl⟩
    · obtain ⟨j, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hq
      exact ⟨some j, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, hyA⟩, rfl⟩⟩
    · exact ⟨none, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, hyA⟩, rfl⟩⟩
  obtain ⟨o₀, -, ho₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Option (Fin d)))
    (fun o ↦ #(M o)) ⟨none, Finset.mem_univ none⟩
  let e := #(M o₀)
  have hE_le : #((enhancedHypercubeGraph d 1).internalEdgeFinset A) ≤ (d + 1) * e :=
    (Finset.card_le_card hcov).trans <| Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun o _ ↦ ho₀_max o (Finset.mem_univ o)).trans_eq (by
        simp [Fintype.card_option, e])
  have h2e_le : 2 * e ≤ A.card := by
    cases o₀ with
    | some j => exact folded_matching_involution_card A (fl j) (hfl_inv j) (hfl_adj j)
    | none =>
      exact folded_matching_involution_card A (kComplementaryFlip d 1)
        (kComplementaryFlip_involutive d 1) hfc_adj
  refine ⟨e, hE_le, h2e_le, ?_⟩
  let last : Fin d := ⟨d - 1, by omega⟩
  cases o₀ with
  | some j =>
    let α := foldedHypercubeCoordPermIso d (Equiv.swap j last)
    refine ⟨α, card_matching_iso A (fl j) (fl last) α fun x ↦ funext fun i ↦ ?_⟩
    simp only [α, fl, foldedHypercubeCoordPermIso_apply, Equiv.symm_swap]
    by_cases hil : i = last
    · subst hil; simp [Equiv.swap_apply_right]
    · have hne : Equiv.swap j last i ≠ j := fun h ↦ hil (by
        simpa [Equiv.swap_apply_left] using congrArg (Equiv.swap j last) h)
      simp [Function.update_of_ne hil, Function.update_of_ne hne]
  | none =>
    exact ⟨foldedHypercubeFlipLastAut d hd, card_matching_iso A (kComplementaryFlip d 1) (fl last)
      (foldedHypercubeFlipLastAut d hd) (foldedHypercubeFlipLastAut_kComplementaryFlip d hd)⟩

private lemma folded_case1_arith {d m e : ℕ} (hd : 3 ≤ d) (hm : m ≤ 2 ^ (d - 1))
    (hlt : 2 * e + 2 ^ (d - 2) < m) :
    (d + 1) * e ≤ Nat.digitSumPrefix 2 m := by
  have hpow : 2 ^ (d - 1) = 2 ^ (d - 2) + 2 ^ (d - 2) := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
    ring
  let k := m - 2 ^ (d - 2)
  have hk_le : k ≤ 2 ^ (d - 2) := by omega
  have hsplit := Nat.digitSumPrefix_two_two_pow_add hk_le
  have hpowS := Nat.two_mul_digitSumPrefix_two_pow (d - 2)
  have hdual := Nat.two_mul_digitSumPrefix_two_add_mul_two_pow hk_le
  have hS_ge : 2 * (d - 1) * k ≤ 2 * Nat.digitSumPrefix 2 m := by
    rw [show m = 2 ^ (d - 2) + k by omega, hsplit]
    have hmul : 2 * (d - 1) * k = 2 * (d - 2) * k + 2 * k := by
      rw [show d - 1 = (d - 2) + 1 by omega]; ring
    omega
  have hlin : (d + 2) * k - 2 ≤ 2 * (d - 1) * k := by
    by_cases hd4 : 4 ≤ d
    · have := Nat.mul_le_mul_right k (show d + 2 ≤ 2 * (d - 1) by omega); omega
    · obtain rfl : d = 3 := by omega
      have hk2 : k ≤ 2 := by simpa using hk_le
      omega
  have hstep1 : (d + 1) * (2 * e) ≤ (d + 1) * (k - 1) := Nat.mul_le_mul_left (d + 1) (by omega)
  have hstep2 : (d + 1) * (k - 1) ≤ (d + 2) * k - 2 := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk1]
    have hexp : (d + 2) * ((k - 1) + 1) = (d + 1) * (k - 1) + (k - 1) + d + 2 := by ring
    omega
  have : 2 * ((d + 1) * e) = (d + 1) * (2 * e) := by ring
  omega

private def snocBool {d : ℕ} (u : Fin d → Bool) (b : Bool) : Fin (d + 1) → Bool :=
  Fin.lastCases b u

private lemma snocBool_injective {d : ℕ} (b : Bool) :
    Function.Injective (fun u : Fin d → Bool ↦ snocBool u b) := fun _ _ h ↦
  funext fun i ↦ by simpa [snocBool] using congrFun h i.castSucc

private lemma snocBool_eta {d : ℕ} (x : Fin (d + 1) → Bool) :
    snocBool (fun i : Fin d ↦ x i.castSucc) (x (Fin.last d)) = x :=
  funext fun i ↦ Fin.lastCases (by simp [snocBool]) (fun _ ↦ by simp [snocBool]) i

private lemma slice_card_eq {d : ℕ} (A : Finset (Fin (d + 1) → Bool)) (b : Bool) :
    #(Finset.univ.filter (fun u : Fin d → Bool ↦ snocBool u b ∈ A)) =
      #(A.filter (fun x ↦ x (Fin.last d) = b)) := by
  refine Finset.card_bij (fun u _ ↦ snocBool u b)
    (fun u hu ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, by simp [snocBool]⟩)
    (fun _ _ _ _ h ↦ snocBool_injective b h) (fun x hx ↦ ?_)
  obtain ⟨hxA, hxl⟩ := Finset.mem_filter.mp hx
  exact ⟨fun i ↦ x i.castSucc,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hxl, snocBool_eta]⟩,
    by rw [← hxl, snocBool_eta]⟩

private lemma folded_slice_last_card {d : ℕ} (A : Finset (Fin (d + 1) → Bool)) :
    let A₀ : Finset (Fin d → Bool) := Finset.univ.filter (fun u ↦ snocBool u false ∈ A)
    let A₁ : Finset (Fin d → Bool) := Finset.univ.filter (fun u ↦ snocBool u true ∈ A)
    (#(A₀ ∩ A₁) =
      #((A.filter (fun x ↦ Function.update x (Fin.last d) (!x (Fin.last d)) ∈ A)).image
        (fun x ↦ s(x, Function.update x (Fin.last d) (!x (Fin.last d)))))) := by
  intro A₀ A₁
  refine Finset.card_bij (fun u _ ↦ s(snocBool u false, snocBool u true)) (fun u hu ↦ ?_)
    (fun _ _ _ _ heq ↦ ?_) (fun s hs ↦ ?_)
  · obtain ⟨hu0, hu1⟩ := Finset.mem_inter.mp hu
    have hupd : Function.update (snocBool u false) (Fin.last d)
        (!(snocBool u false (Fin.last d))) = snocBool u true :=
      funext fun i ↦ Fin.lastCases (by simp [snocBool]) (fun _ ↦ by simp [snocBool]) i
    exact Finset.mem_image.mpr ⟨snocBool u false,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu0).2, hupd ▸ (Finset.mem_filter.mp hu1).2⟩,
      by rw [hupd]⟩
  · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact snocBool_injective false h1
    · have := congrFun h1 (Fin.last d); simp [snocBool] at this
  · obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hxA, hfxA⟩ := Finset.mem_filter.mp hxF
    let u : Fin d → Bool := fun i ↦ x i.castSucc
    have hupd_eq : ∀ b : Bool, x (Fin.last d) = b →
        x = snocBool u b ∧ Function.update x (Fin.last d) (!b) = snocBool u (!b) := fun b hxl ↦
      ⟨by rw [← hxl]; exact (snocBool_eta x).symm,
        funext fun i ↦ Fin.lastCases (by simp [snocBool]) (fun _ ↦ by simp [snocBool, u]) i⟩
    cases hxl : x (Fin.last d)
    · obtain ⟨hx0, hfx1⟩ := hupd_eq false hxl
      exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0 ▸ hxA⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx1 ▸ (hxl ▸ hfxA)⟩⟩,
        by rw [hfx1, hx0]; rfl⟩
    · obtain ⟨hx1, hfx0⟩ := hupd_eq true hxl
      exact ⟨u, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx0 ▸ (hxl ▸ hfxA)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1 ▸ hxA⟩⟩,
        by rw [hfx0, hx1, Sym2.eq_swap]; rfl⟩

private lemma folded_slice_fiber_bound {d : ℕ} (hd : 2 ≤ d) (A : Finset (Fin (d + 1) → Bool))
    (u v : Fin d → Bool) (huv : (enhancedHypercubeGraph d 1).Adj u v) :
    let E_last := (A.filter (fun x ↦ Function.update x (Fin.last d) (!x (Fin.last d)) ∈ A)).image
      (fun x ↦ s(x, Function.update x (Fin.last d) (!x (Fin.last d))))
    let E_rest := (enhancedHypercubeGraph (d + 1) 1).internalEdgeFinset A \ E_last
    let A₀ : Finset (Fin d → Bool) := Finset.univ.filter (fun w ↦ snocBool w false ∈ A)
    let A₁ : Finset (Fin d → Bool) := Finset.univ.filter (fun w ↦ snocBool w true ∈ A)
    (#(E_rest.filter (fun s ↦ s.map (fun x i ↦ x i.castSucc) = s(u, v))) ≤
      1 + if s(u, v) ∈ (enhancedHypercubeGraph d 1).internalEdgeFinset (A₀ ∩ A₁)
          then 1 else 0) := by
  intro E_last E_rest A₀ A₁
  have hdisj := not_adj_hypercubeGraph_and_isKComplementaryEdge (n := d) (k := 1)
    (by omega) (by omega) u v
  have hnot_last : ∀ {x y : Fin (d + 1) → Bool}, s(x, y) ∈ E_rest →
      ∀ j : Fin (d + 1), y = Function.update x j (!x j) → j ≠ Fin.last d := by
    intro x y hs j hy hj; subst hy; subst hj
    obtain ⟨hs_int, hs_not⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨-, hxA, hyA⟩ := (mk_mem_internalEdgeFinset _).mp hs_int
    exact hs_not (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, hyA⟩, rfl⟩)
  have htwo_case : ∀ (b₀ b₁ : Bool) (hsub : E_rest.filter
      (fun s ↦ s.map (fun x i ↦ x i.castSucc) = s(u, v)) ⊆
        {s(snocBool u false, snocBool v b₀), s(snocBool u true, snocBool v b₁)})
      (hpair : b₀ = false ∧ b₁ = true ∨ b₀ = true ∧ b₁ = false),
      #(E_rest.filter (fun s ↦ s.map (fun x i ↦ x i.castSucc) = s(u, v))) ≤
        1 + if s(u, v) ∈ (enhancedHypercubeGraph d 1).internalEdgeFinset (A₀ ∩ A₁)
            then 1 else 0 := fun b₀ b₁ hsub hpair ↦ by
    by_cases ht2 : s(u, v) ∈ (enhancedHypercubeGraph d 1).internalEdgeFinset (A₀ ∩ A₁)
    · simp only [ht2, ↓reduceIte]; exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · simp only [ht2, ↓reduceIte, add_zero]
      by_contra hgt
      have heq_set := Finset.eq_of_subset_of_card_le hsub (Finset.card_le_two.trans (by omega))
      obtain ⟨-, hu0, hv0⟩ := (mk_mem_internalEdgeFinset _).mp
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (heq_set ▸ Finset.mem_insert_self _ _)).1).1
      obtain ⟨-, hu1, hv1⟩ := (mk_mem_internalEdgeFinset _).mp (Finset.mem_sdiff.mp
        (Finset.mem_filter.mp (heq_set ▸ Finset.mem_insert_of_mem (mem_singleton_self _))).1).1
      have hu_in : u ∈ A₀ ∩ A₁ := Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩⟩
      have hv_in : v ∈ A₀ ∩ A₁ := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩⟩
      exact ht2 ((mk_mem_internalEdgeFinset _).mpr ⟨huv, hu_in, hv_in⟩)
  have hpair_mem : ∀ {x y : Fin (d + 1) → Bool} (c : Bool),
      y (Fin.last d) = xor (x (Fin.last d)) c →
      s(x, y).map (fun z i ↦ z i.castSucc) = s(u, v) →
      s(x, y) ∈ ({s(snocBool u false, snocBool v (xor false c)),
        s(snocBool u true, snocBool v (xor true c))} : Finset _) := by
    intro x y c hyl hproj
    rcases Sym2.eq_iff.mp hproj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases hxl : x (Fin.last d)
      · have hx : x = snocBool u false := by rw [← h1, ← hxl, snocBool_eta]
        have hy : y = snocBool v (xor false c) := by rw [← h2, ← hxl, ← hyl, snocBool_eta]
        simp [hx, hy]
      · have hx : x = snocBool u true := by rw [← h1, ← hxl, snocBool_eta]
        have hy : y = snocBool v (xor true c) := by rw [← h2, ← hxl, ← hyl, snocBool_eta]
        simp [hx, hy]
    · cases hxl : x (Fin.last d) <;> cases c
      · have hx : x = snocBool v false := by rw [← h1, ← hxl, snocBool_eta]
        have hy : y = snocBool u false := by
          rw [← h2, show false = y (Fin.last d) by simp [hyl, hxl], snocBool_eta]
        simp [hx, hy, Sym2.eq_swap]
      · have hx : x = snocBool v false := by rw [← h1, ← hxl, snocBool_eta]
        have hy : y = snocBool u true := by
          rw [← h2, show true = y (Fin.last d) by simp [hyl, hxl], snocBool_eta]
        simp [hx, hy, Sym2.eq_swap]
      · have hx : x = snocBool v true := by rw [← h1, ← hxl, snocBool_eta]
        have hy : y = snocBool u true := by
          rw [← h2, show true = y (Fin.last d) by simp [hyl, hxl], snocBool_eta]
        simp [hx, hy, Sym2.eq_swap]
      · have hx : x = snocBool v true := by rw [← h1, ← hxl, snocBool_eta]
        have hy : y = snocBool u false := by
          rw [← h2, show false = y (Fin.last d) by simp [hyl, hxl], snocBool_eta]
        simp [hx, hy, Sym2.eq_swap]
  rcases huv with hq | ⟨-, rfl⟩
  · refine htwo_case false true (fun s hs ↦ ?_) (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨hs_rest, hproj⟩ := Finset.mem_filter.mp hs
    induction s using Sym2.ind with | _ x y =>
    obtain ⟨hadj, -, -⟩ := (mk_mem_internalEdgeFinset _).mp (Finset.mem_sdiff.mp hs_rest).1
    have hyl : y (Fin.last d) = xor (x (Fin.last d)) false := by
      rcases hadj with hq' | ⟨-, rfl⟩
      · obtain ⟨j, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hq'
        simp [Function.update_of_ne (hnot_last hs_rest j rfl).symm]
      · exfalso
        have heq : (fun i : Fin d ↦ kComplementaryFlip (d + 1) 1 x i.castSucc) =
            kComplementaryFlip d 1 (fun i : Fin d ↦ x i.castSucc) := funext fun i ↦ by simp
        have hcomp : IsKComplementaryEdge d 1 (fun i ↦ x i.castSucc)
            (fun i ↦ kComplementaryFlip (d + 1) 1 x i.castSucc) :=
          ⟨heq ▸ (kComplementaryFlip_ne (by omega) (by omega) _).symm, heq⟩
        rcases Sym2.eq_iff.mp hproj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hdisj ⟨hq, h1 ▸ h2 ▸ hcomp⟩
        · exact hdisj ⟨hq, isKComplementaryEdge_symm (h1 ▸ h2 ▸ hcomp)⟩
    exact hpair_mem false hyl hproj
  · refine htwo_case true false (fun s hs ↦ ?_) (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨hs_rest, hproj⟩ := Finset.mem_filter.mp hs
    induction s using Sym2.ind with | _ x y =>
    obtain ⟨hadj, -, -⟩ := (mk_mem_internalEdgeFinset _).mp (Finset.mem_sdiff.mp hs_rest).1
    have hyl : y (Fin.last d) = xor (x (Fin.last d)) true := by
      rcases hadj with hq' | ⟨-, rfl⟩
      · exfalso
        obtain ⟨j, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hq'
        refine Fin.lastCases (fun h _ ↦ (h rfl).elim) (fun i _ hproj' ↦ ?_) j
          (hnot_last hs_rest j rfl) hproj
        have hq_xy : (hypercubeGraph d).Adj (fun r ↦ x r.castSucc)
            (fun r ↦ Function.update x i.castSucc (!x i.castSucc) r.castSucc) :=
          hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, funext fun r ↦ by
            by_cases hri : r = i
            · subst hri; simp
            · simp [Function.update_of_ne hri,
                Function.update_of_ne (fun h ↦ hri (Fin.castSucc_injective d h))]⟩
        have hcomp : IsKComplementaryEdge d 1 u (kComplementaryFlip d 1 u) :=
          ⟨(kComplementaryFlip_ne (by omega) (by omega) u).symm, rfl⟩
        rcases Sym2.eq_iff.mp hproj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only at h1 h2; rw [h1, h2] at hq_xy; exact hdisj ⟨hq_xy, hcomp⟩
        · dsimp only at h1 h2; rw [h1, h2] at hq_xy; exact hdisj ⟨hq_xy.symm, hcomp⟩
      · simp
    exact hpair_mem true hyl hproj

private lemma folded_slice_edge_bound {d : ℕ} (hd : 2 ≤ d) (A : Finset (Fin (d + 1) → Bool)) :
    let A₀ : Finset (Fin d → Bool) := Finset.univ.filter (fun u ↦ snocBool u false ∈ A)
    let A₁ : Finset (Fin d → Bool) := Finset.univ.filter (fun u ↦ snocBool u true ∈ A)
    (#(A₀ ∪ A₁) + #(A₀ ∩ A₁) = A.card ∧
      #((enhancedHypercubeGraph (d + 1) 1).internalEdgeFinset A) ≤
        #((enhancedHypercubeGraph d 1).internalEdgeFinset (A₀ ∪ A₁)) +
          #((enhancedHypercubeGraph d 1).internalEdgeFinset (A₀ ∩ A₁)) + #(A₀ ∩ A₁)) := by
  intro A₀ A₁
  have hsum_card : #(A₀ ∪ A₁) + #(A₀ ∩ A₁) = A.card := by
    rw [Finset.card_union_add_card_inter, slice_card_eq A false, slice_card_eq A true]
    have hdisj_ft : Disjoint (A.filter (fun x ↦ x (Fin.last d) = false))
        (A.filter (fun x ↦ x (Fin.last d) = true)) := Finset.disjoint_left.mpr fun x h0 h1 ↦ by
      have h0' := (Finset.mem_filter.mp h0).2; have h1' := (Finset.mem_filter.mp h1).2
      rw [h0'] at h1'; cases h1'
    rw [← Finset.card_union_of_disjoint hdisj_ft]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; cases x (Fin.last d) <;> simp
  let E := (enhancedHypercubeGraph (d + 1) 1).internalEdgeFinset A
  let E_last := (A.filter (fun x ↦ Function.update x (Fin.last d) (!x (Fin.last d)) ∈ A)).image
    (fun x ↦ s(x, Function.update x (Fin.last d) (!x (Fin.last d))))
  have hsub : E_last ⊆ E := fun s hs ↦ by
    obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hs
    exact (mk_mem_internalEdgeFinset _).mpr
      ⟨Or.inl (adj_hypercubeGraph_update x (Fin.last d) (Bool.not_ne_self _)),
        (Finset.mem_filter.mp hxF).1, (Finset.mem_filter.mp hxF).2⟩
  have hE_split : #E = #(E \ E_last) + #E_last := (Finset.card_sdiff_add_card_eq_card hsub).symm
  have hB2_eq : #(A₀ ∩ A₁) = #E_last := folded_slice_last_card A
  let G1 := (enhancedHypercubeGraph d 1).internalEdgeFinset (A₀ ∪ A₁)
  let G2 := (enhancedHypercubeGraph d 1).internalEdgeFinset (A₀ ∩ A₁)
  have hproj_mem : ∀ s ∈ E \ E_last, s.map (fun x i ↦ x i.castSucc) ∈ G1 := fun s hs ↦ by
    obtain ⟨hs_int, hs_not_last⟩ := Finset.mem_sdiff.mp hs
    induction s using Sym2.ind with | _ x y =>
    obtain ⟨hadj, hxA, hyA⟩ := (mk_mem_internalEdgeFinset _).mp hs_int
    have hmem_u : ∀ z ∈ A, (fun i : Fin d ↦ z i.castSucc) ∈ A₀ ∪ A₁ := fun z hzA ↦ by
      cases hzl : z (Fin.last d)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rwa [← hzl, snocBool_eta]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rwa [← hzl, snocBool_eta]⟩)
    have huv_adj : (enhancedHypercubeGraph d 1).Adj
        (fun i : Fin d ↦ x i.castSucc) (fun i : Fin d ↦ y i.castSucc) := by
      rcases hadj with hq | ⟨-, rfl⟩
      · obtain ⟨j, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hq
        refine Fin.lastCases (fun hyA' hs_not' ↦ (hs_not' (Finset.mem_image.mpr
          ⟨x, Finset.mem_filter.mpr ⟨hxA, hyA'⟩, rfl⟩)).elim) (fun i _ _ ↦ ?_) j hyA hs_not_last
        exact Or.inl (hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, funext fun r ↦ by
          by_cases hri : r = i
          · subst hri; simp
          · simp [Function.update_of_ne hri,
              Function.update_of_ne (fun h ↦ hri (Fin.castSucc_injective d h))]⟩)
      · have hv_eq : (fun i : Fin d ↦ kComplementaryFlip (d + 1) 1 x i.castSucc) =
            kComplementaryFlip d 1 (fun i : Fin d ↦ x i.castSucc) := funext fun i ↦ by simp
        exact Or.inr ⟨hv_eq ▸ (kComplementaryFlip_ne (by omega) (by omega) _).symm, hv_eq⟩
    exact (mk_mem_internalEdgeFinset _).mpr ⟨huv_adj, hmem_u x hxA, hmem_u y hyA⟩
  have hG2_sub : G2 ⊆ G1 :=
    internalEdgeFinset_mono _ (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hrest_le : #(E \ E_last) ≤ #G1 + #G2 := by
    calc
      #(E \ E_last) = ∑ t ∈ G1, #((E \ E_last).filter
          (fun s ↦ s.map (fun x i ↦ x i.castSucc) = t)) :=
        Finset.card_eq_sum_card_fiberwise hproj_mem
      _ ≤ ∑ t ∈ G1, (1 + if t ∈ G2 then 1 else 0) := Finset.sum_le_sum fun t ht ↦ by
        induction t using Sym2.ind with | _ u v =>
        exact folded_slice_fiber_bound hd A u v ((mk_mem_internalEdgeFinset _).mp ht).1
      _ = #G1 + #(G1.filter (· ∈ G2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole,
          Nat.cast_id]
      _ = #G1 + #G2 := by rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hG2_sub]
  refine ⟨hsum_card, ?_⟩
  change #E ≤ #G1 + #G2 + #(A₀ ∩ A₁); omega

private lemma folded_case2_arith {d m e : ℕ} (hm : m ≤ 2 ^ (d - 1)) (h2e : 2 * e ≤ m)
    (hge : m ≤ 2 * e + 2 ^ (d - 2)) (hd : 3 ≤ d) :
    Nat.digitSumPrefix 2 (m - e) + Nat.digitSumPrefix 2 e + e + (m - e - 2 ^ (d - 2)) ≤
      Nat.digitSumPrefix 2 m := by
  by_cases hle : m - e ≤ 2 ^ (d - 2)
  · rw [show m - e - 2 ^ (d - 2) = 0 by omega, add_zero]
    have hsup := Nat.digitSumPrefix_two_superadditive (a := e) (b := m - e) (by omega)
    rw [Nat.add_sub_of_le (by omega : e ≤ m)] at hsup; omega
  · have hpow : 2 ^ (d - 1) = 2 ^ (d - 2) + 2 ^ (d - 2) := by
      conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
      ring
    let r₀ := m - e - 2 ^ (d - 2)
    have hS_m : Nat.digitSumPrefix 2 m =
        Nat.digitSumPrefix 2 (2 ^ (d - 2)) + Nat.digitSumPrefix 2 (r₀ + e) + (r₀ + e) := by
      rw [show m = 2 ^ (d - 2) + (r₀ + e) by omega, Nat.digitSumPrefix_two_two_pow_add (by omega)]
    have hS_me : Nat.digitSumPrefix 2 (m - e) =
        Nat.digitSumPrefix 2 (2 ^ (d - 2)) + Nat.digitSumPrefix 2 r₀ + r₀ := by
      rw [show m - e = 2 ^ (d - 2) + r₀ by omega, Nat.digitSumPrefix_two_two_pow_add (by omega)]
    have hsup := Nat.digitSumPrefix_two_superadditive (a := r₀) (b := e) (by omega)
    omega

/-- Edge-isoperimetric theorem for folded hypercubes $Q_{d, 1}$: for every `2 ≤ d` and every
vertex subset `A ⊆ Fin d → Bool`, the number of internal edges of `A` in
`enhancedHypercubeGraph d 1` is at most `Nat.digitSumPrefix 2 A.card + (A.card - 2 ^ (d - 1))`. -/
theorem card_internalEdgeFinset_enhancedHypercubeGraph_one_le {d : ℕ} (hd : 2 ≤ d)
    (A : Finset (Fin d → Bool)) :
    #((enhancedHypercubeGraph d 1).internalEdgeFinset A) ≤
      Nat.digitSumPrefix 2 A.card + (A.card - 2 ^ (d - 1)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_lt_of_le hd with heq | hlt
    · obtain rfl : d = 1 := by omega
      exact folded_base_two A
    · have hd2 : 2 ≤ d := by omega
      have ih' := ih hd2
      refine folded_complement_duality hd (fun B hB ↦ ?_) A
      obtain ⟨e, hE_le, h2e_le, α, hα_eq⟩ := folded_matching_decomp hd B
      by_cases hcase : 2 * e + 2 ^ (d + 1 - 2) < B.card
      · exact hE_le.trans (folded_case1_arith (by omega) hB hcase)
      · let B' := B.map α.toEquiv.toEmbedding
        have hB'_card : B'.card = B.card := Finset.card_map _
        have hB'_int : #((enhancedHypercubeGraph (d + 1) 1).internalEdgeFinset B') =
            #((enhancedHypercubeGraph (d + 1) 1).internalEdgeFinset B) :=
          card_internalEdgeFinset_iso α B
        have hslice := folded_slice_edge_bound hd2 B'
        dsimp only at hslice
        obtain ⟨hsum_card, hedge_le⟩ := hslice
        let A₀ : Finset (Fin d → Bool) := Finset.univ.filter (fun u ↦ snocBool u false ∈ B')
        let A₁ : Finset (Fin d → Bool) := Finset.univ.filter (fun u ↦ snocBool u true ∈ B')
        have hsum_card' : #(A₀ ∪ A₁) + #(A₀ ∩ A₁) = B'.card := hsum_card
        have hedge_le' : #((enhancedHypercubeGraph (d + 1) 1).internalEdgeFinset B') ≤
            #((enhancedHypercubeGraph d 1).internalEdgeFinset (A₀ ∪ A₁)) +
              #((enhancedHypercubeGraph d 1).internalEdgeFinset (A₀ ∩ A₁)) + #(A₀ ∩ A₁) :=
          hedge_le
        have hlast_eq : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp)
        have hB2_card : #(A₀ ∩ A₁) = e := by rw [folded_slice_last_card B', ← hlast_eq]; exact hα_eq
        have hB1_card : #(A₀ ∪ A₁) = B.card - e := by omega
        have hih1 := ih' (A₀ ∪ A₁); have hih2 := ih' (A₀ ∩ A₁)
        have he_le : e ≤ 2 ^ (d - 1) := by
          have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
          have hB' : B.card ≤ 2 ^ d := by simpa using hB
          omega
        have hzero2 : e - 2 ^ (d - 1) = 0 := by omega
        rw [hB1_card] at hih1; rw [hB2_card, hzero2, add_zero] at hih2
        have harith := folded_case2_arith (d := d + 1) (m := B.card) (e := e)
          hB h2e_le (by omega) (by omega)
        rw [show d + 1 - 2 = d - 1 by omega] at harith; omega

end FoldedHypercubeIsoperimetry

/-! ### 3. Edge-Isoperimetric Theorem and Exact Profiles for $Q_{n, k}$ -/

section EnhancedHypercubeIsoperimetry

private lemma card_internalEdgeFinset_boxProd_hypercube1 {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel (G □ hypercubeGraph 1).Adj]
    (S : Finset (V × (Fin 1 → Bool))) :
    let S₀ : Finset V := Finset.univ.filter (fun u ↦ (u, fun _ ↦ false) ∈ S)
    let S₁ : Finset V := Finset.univ.filter (fun u ↦ (u, fun _ ↦ true) ∈ S)
    (#S₀ + #S₁ = #S ∧
      #((G □ hypercubeGraph 1).internalEdgeFinset S) ≤
        #(G.internalEdgeFinset S₀) + #(G.internalEdgeFinset S₁) + min #S₀ #S₁) := by
  intro S₀ S₁
  have hbool_eq : ∀ b : Fin 1 → Bool, b = (fun _ ↦ false) ∨ b = (fun _ ↦ true) := fun b ↦ by
    cases hb : b 0
    · exact Or.inl (funext fun i ↦ by fin_cases i; exact hb)
    · exact Or.inr (funext fun i ↦ by fin_cases i; exact hb)
  have hSb_card : ∀ c : Bool,
      #(Finset.univ.filter (fun u : V ↦ (u, fun _ : Fin 1 ↦ c) ∈ S)) =
        #(S.filter (fun p ↦ p.2 0 = c)) := fun c ↦
    Finset.card_bij (fun u _ ↦ (u, fun _ ↦ c))
      (fun _ hu ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) (fun p hp ↦ by
        obtain ⟨hpS, hp0⟩ := Finset.mem_filter.mp hp
        have hp2 : p.2 = fun _ ↦ c := funext fun i ↦ by fin_cases i; exact hp0
        exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2 ▸ hpS⟩, Prod.ext rfl hp2.symm⟩)
  have hsum : #S₀ + #S₁ = #S := by
    rw [hSb_card false, hSb_card true]
    have hdisj_ft : Disjoint (S.filter (fun p ↦ p.2 0 = false))
        (S.filter (fun p ↦ p.2 0 = true)) := Finset.disjoint_left.mpr fun p h0 h1 ↦ by
      have h0' := (Finset.mem_filter.mp h0).2; have h1' := (Finset.mem_filter.mp h1).2
      rw [h0'] at h1'; cases h1'
    rw [← Finset.card_union_of_disjoint hdisj_ft]
    congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; cases p.2 0 <;> simp
  let E := (G □ hypercubeGraph 1).internalEdgeFinset S
  let E₀ := (G.internalEdgeFinset S₀).image (Sym2.map fun u ↦ (u, fun _ : Fin 1 ↦ false))
  let E₁ := (G.internalEdgeFinset S₁).image (Sym2.map fun u ↦ (u, fun _ : Fin 1 ↦ true))
  let E_cross := (S₀ ∩ S₁).image (fun u ↦ s((u, fun _ : Fin 1 ↦ false), (u, fun _ : Fin 1 ↦ true)))
  have hcov : E ⊆ E₀ ∪ E₁ ∪ E_cross := fun e he ↦ by
    induction e using Sym2.ind with | _ p q =>
    obtain ⟨hadj, hpS, hqS⟩ := (mk_mem_internalEdgeFinset _).mp he
    rcases hadj with ⟨hGadj, hpq2⟩ | ⟨hHadj, hpq1⟩
    · rcases hbool_eq p.2 with hp2 | hp2
      · have hq2 : q.2 = fun _ ↦ false := hpq2.symm.trans hp2
        have hp_eq : (p.1, fun _ : Fin 1 ↦ false) = p := Prod.ext rfl hp2.symm
        have hq_eq : (q.1, fun _ : Fin 1 ↦ false) = q := Prod.ext rfl hq2.symm
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨s(p.1, q.1), (mk_mem_internalEdgeFinset G).mpr ⟨hGadj,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_eq.symm ▸ hpS⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_eq.symm ▸ hqS⟩⟩, ?_⟩))
        change s((p.1, fun _ ↦ false), (q.1, fun _ ↦ false)) = s(p, q); rw [hp_eq, hq_eq]
      · have hq2 : q.2 = fun _ ↦ true := hpq2.symm.trans hp2
        have hp_eq : (p.1, fun _ : Fin 1 ↦ true) = p := Prod.ext rfl hp2.symm
        have hq_eq : (q.1, fun _ : Fin 1 ↦ true) = q := Prod.ext rfl hq2.symm
        refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨s(p.1, q.1), (mk_mem_internalEdgeFinset G).mpr ⟨hGadj,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_eq.symm ▸ hpS⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_eq.symm ▸ hqS⟩⟩, ?_⟩))
        change s((p.1, fun _ ↦ true), (q.1, fun _ ↦ true)) = s(p, q); rw [hp_eq, hq_eq]
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
      rcases hbool_eq p.2 with hp2 | hp2 <;> rcases hbool_eq q.2 with hq2 | hq2
      · exact (hHadj.ne (hp2.trans hq2.symm)).elim
      · have hp_eq : (p.1, fun _ : Fin 1 ↦ false) = p := Prod.ext rfl hp2.symm
        have hq_eq : (p.1, fun _ : Fin 1 ↦ true) = q := Prod.ext hpq1 hq2.symm
        exact ⟨p.1, Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_eq.symm ▸ hpS⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_eq.symm ▸ hqS⟩⟩, by rw [hp_eq, hq_eq]⟩
      · have hp_eq : (p.1, fun _ : Fin 1 ↦ true) = p := Prod.ext rfl hp2.symm
        have hq_eq : (p.1, fun _ : Fin 1 ↦ false) = q := Prod.ext hpq1 hq2.symm
        exact ⟨p.1, Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_eq.symm ▸ hqS⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_eq.symm ▸ hpS⟩⟩,
          by rw [Sym2.eq_swap, hp_eq, hq_eq]⟩
      · exact (hHadj.ne (hp2.trans hq2.symm)).elim
  exact ⟨hsum, (Finset.card_le_card hcov).trans <| (Finset.card_union_le _ _).trans <|
    (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans <|
      (Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
        Finset.card_image_le).trans <| Nat.add_le_add_left
          (le_min (Finset.card_le_card Finset.inter_subset_left)
            (Finset.card_le_card Finset.inter_subset_right)) _⟩

/-- Edge-isoperimetric theorem for enhanced hypercubes $Q_{n, k}$: for `1 ≤ k ≤ n - 1` and every
vertex subset `A ⊆ Fin n → Bool`, the number of internal edges of `A` in
`enhancedHypercubeGraph n k` is at most
`Nat.digitSumPrefix 2 A.card + Nat.compEdgeCount (2 ^ (n - k + 1)) A.card`. -/
theorem card_internalEdgeFinset_enhancedHypercubeGraph_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (A : Finset (Fin n → Bool)) :
    #((enhancedHypercubeGraph n k).internalEdgeFinset A) ≤
      Nat.digitSumPrefix 2 A.card + Nat.compEdgeCount (2 ^ (n - k + 1)) A.card := by
  classical
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hcard_le : A.card ≤ 2 ^ n := by simpa using Finset.card_le_univ A
      rw [show n - 1 + 1 = n by omega, Nat.compEdgeCount_two_pow_of_le (by omega) hcard_le]
      exact card_internalEdgeFinset_enhancedHypercubeGraph_one_le (by omega) A
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      have hkn' : k ≤ n' - 1 := by omega
      let iso := enhancedHypercubeGraphSuccIsoBoxProd n' k hk_pos (by omega)
      let S := A.map iso.toEquiv.toEmbedding
      have hS_card : #S = A.card := Finset.card_map _
      have hS_int' :
          #((enhancedHypercubeGraph n' k □ hypercubeGraph 1).internalEdgeFinset S) =
            #((enhancedHypercubeGraph (n' + 1) (k + 1)).internalEdgeFinset A) :=
        card_internalEdgeFinset_iso iso A
      have hbox := card_internalEdgeFinset_boxProd_hypercube1 (G := enhancedHypercubeGraph n' k) S
      dsimp only at hbox
      obtain ⟨hsum, hbox_le⟩ := hbox
      let S₀ := Finset.univ.filter (fun u : Fin n' → Bool ↦ (u, fun _ ↦ false) ∈ S)
      let S₁ := Finset.univ.filter (fun u : Fin n' → Bool ↦ (u, fun _ ↦ true) ∈ S)
      have hsum' : #S₀ + #S₁ = #S := hsum
      have hbox_le' :
          #((enhancedHypercubeGraph n' k □ hypercubeGraph 1).internalEdgeFinset S) ≤
            #((enhancedHypercubeGraph n' k).internalEdgeFinset S₀) +
              #((enhancedHypercubeGraph n' k).internalEdgeFinset S₁) + min #S₀ #S₁ := hbox_le
      have hih0 := ih hk_pos hkn' S₀; have hih1 := ih hk_pos hkn' S₁
      have heven : Even (2 ^ (n' - k + 1)) := ⟨2 ^ (n' - k), by rw [pow_succ']; ring⟩
      have hp2 : 2 ≤ 2 ^ (n' - k + 1) :=
        (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hcomp_sup := Nat.compEdgeCount_superadditive heven hp2 #S₀ #S₁
      have hS2_sup : Nat.digitSumPrefix 2 #S₀ + Nat.digitSumPrefix 2 #S₁ + min #S₀ #S₁ ≤
          Nat.digitSumPrefix 2 (#S₀ + #S₁) := by
        rcases le_total #S₀ #S₁ with hle | hle
        · rw [min_eq_left hle]; exact Nat.digitSumPrefix_two_superadditive hle
        · rw [min_eq_right hle, Nat.add_comm #S₀ #S₁]
          have := Nat.digitSumPrefix_two_superadditive hle; omega
      rw [show n' + 1 - (k + 1) + 1 = n' - k + 1 by omega, ← hS_int', ← hS_card, ← hsum']; omega

/-- Exact maximal doubled internal edge count of `enhancedHypercubeGraph n k` for
`1 ≤ k ≤ n - 1` and `m ≤ 2 ^ n`. -/
theorem maxTwoMulInternalEdges_enhancedHypercubeGraph {n k m : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hm : m ≤ 2 ^ n) :
    (enhancedHypercubeGraph n k).maxTwoMulInternalEdges m =
      2 * Nat.digitSumPrefix 2 m + 2 * Nat.compEdgeCount (2 ^ (n - k + 1)) m := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA_card, hA_eq⟩ :=
      (enhancedHypercubeGraph n k).exists_card_eq_and_two_mul_card_internalEdgeFinset_eq_max
        (by simpa using hm)
    rw [← hA_eq, ← hA_card]
    have := card_internalEdgeFinset_enhancedHypercubeGraph_le hk1 hkn A; omega
  · have hinit := card_internalEdgeFinset_enhancedHypercubeGraph_initialBinFinset hk1 hkn hm
    have hle :=
      (enhancedHypercubeGraph n k).two_mul_card_internalEdgeFinset_le_maxTwoMulInternalEdges
        (PaperLib.Subcube.card_initialBinFinset hm)
    rw [hinit] at hle; omega

/-- Attainment of `maxTwoMulInternalEdges (enhancedHypercubeGraph n k) m` by
`PaperLib.Subcube.initialBinFinset m n` for `1 ≤ k ≤ n - 1` and `m ≤ 2 ^ n`. -/
theorem maxTwoMulInternalEdges_enhancedHypercubeGraph_eq_initialBinFinset {n k m : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (hm : m ≤ 2 ^ n) :
    (enhancedHypercubeGraph n k).maxTwoMulInternalEdges m =
      2 * #((enhancedHypercubeGraph n k).internalEdgeFinset
        (PaperLib.Subcube.initialBinFinset m n)) := by
  rw [maxTwoMulInternalEdges_enhancedHypercubeGraph hk1 hkn hm,
    card_internalEdgeFinset_enhancedHypercubeGraph_initialBinFinset hk1 hkn hm]; ring

/-- Exact minimum edge-boundary cardinality of `enhancedHypercubeGraph n k` for `1 ≤ k ≤ n - 1`
and `m ≤ 2 ^ n`. -/
theorem minEdgeBoundaryCard_enhancedHypercubeGraph {n k m : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hm : m ≤ 2 ^ n) :
    (enhancedHypercubeGraph n k).minEdgeBoundaryCard m =
      (n + 1) * m - 2 * Nat.digitSumPrefix 2 m - 2 * Nat.compEdgeCount (2 ^ (n - k + 1)) m := by
  have hreg := isRegularOfDegree_enhancedHypercubeGraph hk1 hkn
  rw [hreg.minEdgeBoundaryCard_eq_mul_sub_maxTwoMulInternalEdges (by simpa using hm),
    maxTwoMulInternalEdges_enhancedHypercubeGraph hk1 hkn hm, Nat.sub_sub]

/-- Exact biconnected edge-boundary profile of `enhancedHypercubeGraph n k` for `1 ≤ k ≤ n - 1`
and `1 ≤ m < 2 ^ n`. -/
theorem biconnectedMinEdgeBoundaryCard_enhancedHypercubeGraph {n k m : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) (hm1 : 1 ≤ m) (hmn : m < 2 ^ n) :
    (enhancedHypercubeGraph n k).biconnectedMinEdgeBoundaryCard m =
      (((n + 1) * m - 2 * Nat.digitSumPrefix 2 m -
        2 * Nat.compEdgeCount (2 ^ (n - k + 1)) m : ℕ) : ℕ∞) := by
  have hm : m ≤ 2 ^ n := hmn.le
  rw [← minEdgeBoundaryCard_enhancedHypercubeGraph hk1 hkn hm]
  refine biconnectedMinEdgeBoundaryCard_eq_minEdgeBoundaryCard_of_exists
    (G := enhancedHypercubeGraph n k)
    ⟨PaperLib.Subcube.initialBinFinset m n, PaperLib.Subcube.card_initialBinFinset hm,
      isBiconnectedSubset_enhancedHypercubeGraph_initialBinFinset hm1 hmn, ?_⟩
  have hreg := isRegularOfDegree_enhancedHypercubeGraph hk1 hkn
  have hsum := hreg.two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset
    (PaperLib.Subcube.initialBinFinset m n)
  rw [PaperLib.Subcube.card_initialBinFinset hm,
    card_internalEdgeFinset_enhancedHypercubeGraph_initialBinFinset hk1 hkn hm] at hsum
  rw [minEdgeBoundaryCard_enhancedHypercubeGraph hk1 hkn hm]; omega

/-- Biconnected edge-boundary profile of `enhancedHypercubeGraph n k` expressed via
`maxTwoMulInternalEdges` for `1 ≤ k ≤ n - 1` and `1 ≤ m < 2 ^ n`. -/
theorem biconnectedMinEdgeBoundaryCard_enhancedHypercubeGraph_eq_sub_maxTwoMulInternalEdges
    {n k m : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (hm1 : 1 ≤ m) (hmn : m < 2 ^ n) :
    (enhancedHypercubeGraph n k).biconnectedMinEdgeBoundaryCard m =
      (((n + 1) * m - (enhancedHypercubeGraph n k).maxTwoMulInternalEdges m : ℕ) : ℕ∞) := by
  rw [biconnectedMinEdgeBoundaryCard_enhancedHypercubeGraph hk1 hkn hm1 hmn,
    maxTwoMulInternalEdges_enhancedHypercubeGraph hk1 hkn hmn.le, Nat.sub_sub]

end EnhancedHypercubeIsoperimetry

/-! ### 4. Dyadic Linear Upper Bounds and $h$-Extra Edge-Connectivity of $Q_{n, k}$ -/

section DyadicBoundsAndExtraConnectivity

/-- Dyadic linear upper bound on `2 * Nat.digitSumPrefix 2`: for `m ≤ 2 ^ t`,
`2 * Nat.digitSumPrefix 2 m ≤ t * m`. -/
theorem two_mul_digitSumPrefix_two_le_mul {t m : ℕ} (hm : m ≤ 2 ^ t) :
    2 * Nat.digitSumPrefix 2 m ≤ t * m := by
  have hsum :=
    (isRegularOfDegree_hypercubeGraph t).two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset
      (PaperLib.Subcube.initialBinFinset m t)
  rw [PaperLib.Subcube.card_initialBinFinset hm,
    card_internalEdgeFinset_hypercubeGraph_initialBinFinset hm] at hsum
  omega

/-- Strict dyadic linear upper bound on `2 * Nat.digitSumPrefix 2`: for `1 ≤ m < 2 ^ t`,
`2 * Nat.digitSumPrefix 2 m < t * m`. -/
theorem two_mul_digitSumPrefix_two_lt_mul {t m : ℕ} (hm1 : 1 ≤ m) (hmt : m < 2 ^ t) :
    2 * Nat.digitSumPrefix 2 m < t * m := by
  have hsum :=
    (isRegularOfDegree_hypercubeGraph t).two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset
      (PaperLib.Subcube.initialBinFinset m t)
  rw [PaperLib.Subcube.card_initialBinFinset hmt.le,
    card_internalEdgeFinset_hypercubeGraph_initialBinFinset hmt.le] at hsum
  let A := PaperLib.Subcube.initialBinFinset m t
  have h0 : (fun _ : Fin t ↦ false) ∈ A := by
    rw [PaperLib.Subcube.mem_initialBinFinset_iff_ofBoolVec_lt hmt.le,
      PaperLib.Nat.ofBoolVec_const_false]
    omega
  have h1 : (fun _ : Fin t ↦ true) ∉ A := by
    rw [PaperLib.Subcube.mem_initialBinFinset_iff_ofBoolVec_lt hmt.le]
    have hcard : PaperLib.Nat.ofBoolVec (fun _ : Fin t ↦ true) < 2 ^ t :=
      PaperLib.Nat.ofBoolVec_lt_two_pow _
    have hbin := PaperLib.Nat.ofBoolVec_binVec (n := t) (i := 2 ^ t - 1) (by
      have : 0 < 2 ^ t := by positivity
      omega)
    have hle : PaperLib.Nat.ofBoolVec (PaperLib.Nat.binVec t (2 ^ t - 1)) ≤
        PaperLib.Nat.ofBoolVec (fun _ : Fin t ↦ true) := by
      rw [PaperLib.Nat.ofBoolVec_def, PaperLib.Nat.ofBoolVec_def]
      exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (Bool.toNat_le _)
    omega
  obtain ⟨w⟩ := (connected_hypercubeGraph t).preconnected
    (fun _ : Fin t ↦ false) (fun _ : Fin t ↦ true)
  have hstep : ∀ {a b : Fin t → Bool} (p : (hypercubeGraph t).Walk a b),
      a ∈ A → b ∉ A → ∃ e, e ∈ (hypercubeGraph t).cutEdgeFinset A := by
    intro a b p
    induction p with
    | nil => intro ha hb; exact (hb ha).elim
    | @cons a c b hac _ ih =>
      intro ha hb
      by_cases hc : c ∈ A
      · exact ih hc hb
      · exact ⟨s(a, c), (mk_mem_edgeBoundaryFinset _).mpr ⟨hac, Or.inl ⟨ha, hc⟩⟩⟩
  have hbd_pos : 0 < #((hypercubeGraph t).cutEdgeFinset (PaperLib.Subcube.initialBinFinset m t)) :=
    Finset.card_pos.mpr (hstep w h0 h1)
  omega

/-- Dyadic linear upper bound on `maxTwoMulInternalEdges (hypercubeGraph n)`: for `t ≤ n` and
`m ≤ 2 ^ t`, `(hypercubeGraph n).maxTwoMulInternalEdges m ≤ t * m`. -/
theorem maxTwoMulInternalEdges_hypercubeGraph_le_mul {n t m : ℕ} (ht : t ≤ n) (hmt : m ≤ 2 ^ t) :
    (hypercubeGraph n).maxTwoMulInternalEdges m ≤ t * m := by
  rw [maxTwoMulInternalEdges_hypercubeGraph (hmt.trans (Nat.pow_le_pow_right (by decide) ht))]
  exact two_mul_digitSumPrefix_two_le_mul hmt

/-- Dyadic linear upper bound on `maxTwoMulInternalEdges (enhancedHypercubeGraph n k)`: for
`1 ≤ k ≤ n - 1`, `t ≤ n`, and `m ≤ 2 ^ t`,
`(enhancedHypercubeGraph n k).maxTwoMulInternalEdges m ≤ (t + 1) * m`. -/
theorem maxTwoMulInternalEdges_enhancedHypercubeGraph_le_succ_mul {n k t m : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) (ht : t ≤ n) (hmt : m ≤ 2 ^ t) :
    (enhancedHypercubeGraph n k).maxTwoMulInternalEdges m ≤ (t + 1) * m := by
  rw [maxTwoMulInternalEdges_enhancedHypercubeGraph hk1 hkn
      (hmt.trans (Nat.pow_le_pow_right (by decide) ht))]
  have h1 := two_mul_digitSumPrefix_two_le_mul hmt
  have h2 := Nat.two_mul_compEdgeCount_two_pow_le (n - k + 1) m
  have : (t + 1) * m = t * m + m := by ring
  omega

/-- Characterization of `extraEdgeConnectivity` on `enhancedHypercubeGraph n k` for
`1 ≤ k ≤ n - 1` and `1 ≤ h` as the infimum of `biconnectedMinEdgeBoundaryCard m` over
`m ∈ Finset.Icc h (2 ^ (n - 1))`. -/
theorem extraEdgeConnectivity_enhancedHypercubeGraph_eq_iInf_biconnectedMinEdgeBoundaryCard
    {n k h : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (hh1 : 1 ≤ h) :
    (enhancedHypercubeGraph n k).extraEdgeConnectivity h =
      ⨅ m ∈ Finset.Icc h (2 ^ (n - 1)),
        (enhancedHypercubeGraph n k).biconnectedMinEdgeBoundaryCard m := by
  have hcard_half : Fintype.card (Fin n → Bool) / 2 = 2 ^ (n - 1) := by
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
    simp [Fintype.card_pi, hpow]
  rw [extraEdgeConnectivity_eq_iInf_biconnectedMinEdgeBoundaryCard
      (connected_enhancedHypercubeGraph n k) hh1, hcard_half]

/-- Exact formula for the `h`-extra edge-connectivity of `enhancedHypercubeGraph n k` for
`1 ≤ k ≤ n - 1` and `1 ≤ h`. -/
theorem extraEdgeConnectivity_enhancedHypercubeGraph {n k h : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hh1 : 1 ≤ h) :
    (enhancedHypercubeGraph n k).extraEdgeConnectivity h =
      ⨅ m ∈ Finset.Icc h (2 ^ (n - 1)),
        (((n + 1) * m - 2 * Nat.digitSumPrefix 2 m -
          2 * Nat.compEdgeCount (2 ^ (n - k + 1)) m : ℕ) : ℕ∞) := by
  rw [extraEdgeConnectivity_enhancedHypercubeGraph_eq_iInf_biconnectedMinEdgeBoundaryCard
      hk1 hkn hh1]
  have hpow : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
  refine iInf_congr fun m ↦ iInf_congr fun hm ↦ ?_
  obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
  exact biconnectedMinEdgeBoundaryCard_enhancedHypercubeGraph hk1 hkn (by omega)
    (lt_of_le_of_lt hm_hi hpow)

/-- For `1 ≤ k ≤ n - 1` and `1 ≤ h ≤ 2 ^ (n - 1)`, the `h`-extra edge-connectivity of
`enhancedHypercubeGraph n k` is finite. -/
theorem extraEdgeConnectivity_enhancedHypercubeGraph_ne_top {n k h : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) (hh1 : 1 ≤ h) (hhn : h ≤ 2 ^ (n - 1)) :
    (enhancedHypercubeGraph n k).extraEdgeConnectivity h ≠ ⊤ := by
  rw [extraEdgeConnectivity_enhancedHypercubeGraph hk1 hkn hh1]
  exact ne_top_of_le_ne_top
    (ENat.natCast_ne_top ((n + 1) * h - 2 * Nat.digitSumPrefix 2 h -
      2 * Nat.compEdgeCount (2 ^ (n - k + 1)) h))
    (iInf₂_le h (Finset.mem_Icc.mpr ⟨le_rfl, hhn⟩))

/-- Half-cube biconnected edge-boundary evaluation for folded hypercubes:
`biconnectedMinEdgeBoundaryCard (enhancedHypercubeGraph n 1) (2 ^ (n - 1)) = 2 ^ n` for `2 ≤ n`. -/
theorem biconnectedMinEdgeBoundaryCard_enhancedHypercubeGraph_one_half {n : ℕ} (hn : 2 ≤ n) :
    (enhancedHypercubeGraph n 1).biconnectedMinEdgeBoundaryCard (2 ^ (n - 1)) =
      ((2 ^ n : ℕ) : ℕ∞) := by
  have hpow_lt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [biconnectedMinEdgeBoundaryCard_enhancedHypercubeGraph (by omega) (by omega)
      Nat.one_le_two_pow hpow_lt, Nat.two_mul_digitSumPrefix_two_pow,
    show n - 1 + 1 = n by omega, Nat.compEdgeCount_two_pow_eq_zero (by omega) le_rfl,
    mul_zero, Nat.sub_zero]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
  have hdiff : (n + 1) * 2 ^ (n - 1) = (n - 1) * 2 ^ (n - 1) + 2 * 2 ^ (n - 1) := by
    rw [show n + 1 = (n - 1) + 2 by omega, Nat.add_mul]
  rw [show (n + 1) * 2 ^ (n - 1) - (n - 1) * 2 ^ (n - 1) = 2 ^ n by omega]

/-- Half-cube biconnected edge-boundary evaluation for enhanced hypercubes with `2 ≤ k ≤ n - 1`:
`biconnectedMinEdgeBoundaryCard (enhancedHypercubeGraph n k) (2 ^ (n - 1)) = 2 ^ (n - 1)`. -/
theorem biconnectedMinEdgeBoundaryCard_enhancedHypercubeGraph_half {n k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ n - 1) :
    (enhancedHypercubeGraph n k).biconnectedMinEdgeBoundaryCard (2 ^ (n - 1)) =
      ((2 ^ (n - 1) : ℕ) : ℕ∞) := by
  have hpow_lt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [biconnectedMinEdgeBoundaryCard_enhancedHypercubeGraph (by omega) hkn
      Nat.one_le_two_pow hpow_lt, Nat.two_mul_digitSumPrefix_two_pow]
  obtain ⟨q, hq⟩ : 2 ^ (n - k + 1) ∣ 2 ^ (n - 1) := Nat.pow_dvd_pow 2 (by omega)
  have hdiv2 : 2 * (2 ^ (n - k + 1) / 2) = 2 ^ (n - k + 1) := by rw [pow_succ']; omega
  have hcomp : 2 * Nat.compEdgeCount (2 ^ (n - k + 1)) (2 ^ (n - 1)) = 2 ^ (n - 1) := by
    rw [Nat.compEdgeCount_def, hq, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_right,
      Nat.zero_sub, add_zero]
    calc 2 * (q * (2 ^ (n - k + 1) / 2)) = (2 * (2 ^ (n - k + 1) / 2)) * q := by ring
      _ = 2 ^ (n - k + 1) * q := by rw [hdiv2]
  have hdiff : (n + 1) * 2 ^ (n - 1) = (n - 1) * 2 ^ (n - 1) + 2 * 2 ^ (n - 1) := by
    rw [show n + 1 = (n - 1) + 2 by omega, Nat.add_mul]
  rw [hcomp,
    show (n + 1) * 2 ^ (n - 1) - (n - 1) * 2 ^ (n - 1) - 2 ^ (n - 1) = 2 ^ (n - 1) by omega]

end DyadicBoundsAndExtraConnectivity

/-! ### 5. Concrete Witnesses on $Q_{4, 2}$ and $Q_{3, 1}$ -/

section Witnesses

/-- Concrete witness on $Q_{4, 2}$: the `4`-extra edge-connectivity of `enhancedHypercubeGraph 4 2`
equals `8`. -/
theorem extraEdgeConnectivity_enhancedHypercubeGraph_four_two_four :
    (enhancedHypercubeGraph 4 2).extraEdgeConnectivity 4 = 8 := by
  rw [extraEdgeConnectivity_enhancedHypercubeGraph (by omega) (by omega) (by omega),
    show Finset.Icc 4 (2 ^ (4 - 1)) = {4, 5, 6, 7, 8} by decide]
  refine le_antisymm ?_ (le_iInf₂ fun m hm ↦ ?_)
  · have hval : ((4 + 1) * 8 - 2 * Nat.digitSumPrefix 2 8 -
        2 * Nat.compEdgeCount (2 ^ (4 - 2 + 1)) 8 : ℕ) = 8 := by decide
    exact (iInf₂_le 8 (by decide)).trans_eq (by rw [hval]; rfl)
  · have hnat : 8 ≤ (4 + 1) * m - 2 * Nat.digitSumPrefix 2 m -
        2 * Nat.compEdgeCount (2 ^ (4 - 2 + 1)) m := by fin_cases hm <;> decide
    exact_mod_cast hnat

/-- Concrete half-cube witness on the folded hypercube $Q_{3, 1}$:
`extraEdgeConnectivity (enhancedHypercubeGraph 3 1) 4 = 8`. -/
theorem extraEdgeConnectivity_enhancedHypercubeGraph_three_one_four :
    (enhancedHypercubeGraph 3 1).extraEdgeConnectivity 4 = 8 := by
  rw [extraEdgeConnectivity_enhancedHypercubeGraph_eq_iInf_biconnectedMinEdgeBoundaryCard
      (by omega) (by omega) (by omega),
    show Finset.Icc 4 (2 ^ (3 - 1)) = {4} by decide, Finset.iInf_singleton]
  simpa using biconnectedMinEdgeBoundaryCard_enhancedHypercubeGraph_one_half (n := 3) (by omega)

end Witnesses

end SimpleGraph
