module

public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import PaperLib.RingTheory.ReesAlgebra.EdgeIdealRees
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal

import Mathlib.Data.ENat.Basic
import Mathlib.Data.Set.Card
/-!
# Powers of Edge Ideals, One-Dimensional Simplicial Complexes, and Zero-Critical Exponents
Combinatorial commutative algebra of powers of edge ideals and one-dimensional simplicial
complexes of simple graphs `G : SimpleGraph V`: one-dimensional complexes and the Minh–Vu degree-3
power lemma, generator degrees, `0`-th critical exponents, variable restriction, monomial order,
good decompositions, powers of edge ideals, Banerjee / Chu–Herzog–Lu odd-walk augmentation,
squarefree remainders, bipartite vanishing, and the Herzog–Hibi dominating-triangle equivalence.

## Main declarations
- `SimpleGraph.oneDimLowerSet`, `SimpleGraph.oneDimComplex`,
  `SimpleGraph.isMinimalNonFace_oneDimLowerSet_iff`,
  `SimpleGraph.stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_cliqueFree`,
  `SimpleGraph.monomial_mem_oneDimStanleyReisnerIdeal_pow_of_deg_ge`.
- `MvPolynomial.maxGeneratorDeg`, `MvPolynomial.IsZeroCriticalExponent`,
  `MvPolynomial.isZeroCriticalExponent_iff`,
  `MvPolynomial.lt_maxGeneratorDeg_of_isZeroCriticalExponent`,
  `MvPolynomial.finite_isZeroCriticalExponent`, `MvPolynomial.restrictMonomialIdeal`,
  `MvPolynomial.monomialOrder`, `MvPolynomial.IsGoodDecomposition`,
  `MvPolynomial.exists_isGoodDecomposition`.
- `SimpleGraph.edgeMultisetExponent`, `SimpleGraph.monomial_mem_edgeIdeal_pow_iff`,
  `SimpleGraph.mem_minimalMonomialExponents_edgeIdeal_pow_iff`,
  `SimpleGraph.Walk.evenEdges`, `SimpleGraph.Walk.oddEdges`,
  `SimpleGraph.edge_mul_add_mem_edgeIdeal_pow_of_odd_walk`,
  `SimpleGraph.exists_odd_walk_of_edge_mul_mem_edgeIdeal_pow`.
- `SimpleGraph.isSquarefree_of_isGoodDecomposition_isZeroCriticalExponent`,
  `SimpleGraph.not_isZeroCriticalExponent_edgeIdeal_pow_of_isBipartite`,
  `SimpleGraph.HasDominatingTriangle`,
  `SimpleGraph.exists_isZeroCriticalExponent_edgeIdeal_pow_of_hasDominatingTriangle`,
  `SimpleGraph.exists_isZeroCriticalExponent_edgeIdeal_sq_iff_hasDominatingTriangle`.

## References

* Lizhong Chu, Dancheng Lu, *The $a_0$-invariants of powers of a two-dimensional squarefree
  monomial ideal*, arXiv:2112.04844 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

private lemma finsupp_sum_add {V : Type*} (a b : V →₀ ℕ) :
    (a + b).sum (fun _ k ↦ k) = a.sum (fun _ k ↦ k) + b.sum (fun _ k ↦ k) :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
private lemma finsupp_sum_mono {V : Type*} {a b : V →₀ ℕ} (h : a ≤ b) :
    a.sum (fun _ k ↦ k) ≤ b.sum (fun _ k ↦ k) :=
  let ⟨_, hd⟩ := exists_add_of_le h; hd ▸ (finsupp_sum_add _ _ ▸ Nat.le_add_right _ _)
private lemma finsupp_apply_le_sum {V : Type*} (a : V →₀ ℕ) (v : V) :
    a v ≤ a.sum (fun _ k ↦ k) := by
  by_cases h : v ∈ a.support
  · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h
  · rw [Finsupp.notMem_support_iff.mp h]; exact Nat.zero_le _
/-! ### 1. One-dimensional simplicial complex of a simple graph and Minh–Vu degree-3 lemma -/

namespace SimpleGraph
section OneDimComplex
variable {V : Type*}
/-- Lower set `{S : Set V | G.IsClique S ∧ S.encard ≤ 2}` of faces of `G` of size at most `2`. -/
def oneDimLowerSet (G : SimpleGraph V) : LowerSet (Set V) :=
  ⟨{S : Set V | G.IsClique S ∧ S.encard ≤ 2},
    fun _ _ hTS ⟨hcl, hcard⟩ ↦ ⟨hcl.subset hTS, (Set.encard_le_encard hTS).trans hcard⟩⟩
/-- Definitional formula for `SimpleGraph.oneDimLowerSet`. -/
lemma oneDimLowerSet_def (G : SimpleGraph V) :
    G.oneDimLowerSet = ⟨{S : Set V | G.IsClique S ∧ S.encard ≤ 2},
      fun _ _ hTS ⟨hcl, hcard⟩ ↦ ⟨hcl.subset hTS, (Set.encard_le_encard hTS).trans hcard⟩⟩ := rfl
@[simp] lemma coe_oneDimLowerSet (G : SimpleGraph V) :
    (G.oneDimLowerSet : Set (Set V)) = {S : Set V | G.IsClique S ∧ S.encard ≤ 2} := rfl
@[simp, grind =] lemma mem_oneDimLowerSet_iff {G : SimpleGraph V} {S : Set V} :
    S ∈ G.oneDimLowerSet ↔ G.IsClique S ∧ S.encard ≤ 2 := Iff.rfl
/-- The `1`-dimensional abstract simplicial complex of `G` (cliques of size at most `2`). -/
def oneDimComplex (G : SimpleGraph V) : AbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ G.IsClique (σ : Set V) ∧ σ.card ≤ 2}
  isRelLowerSet_faces := fun {_} ⟨hσ, hcl, hcard⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦
      ⟨hτ, hcl.subset (Finset.coe_subset.mpr hτσ), (Finset.card_le_card hτσ).trans hcard⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp, by simp⟩
/-- Definitional formula for `SimpleGraph.oneDimComplex`. -/
lemma oneDimComplex_def (G : SimpleGraph V) :
    G.oneDimComplex =
      { faces := {σ : Finset V | σ.Nonempty ∧ G.IsClique (σ : Set V) ∧ σ.card ≤ 2}
        isRelLowerSet_faces := fun {_} ⟨hσ, hcl, hcard⟩ ↦
          ⟨hσ, fun _ hτσ hτ ↦
            ⟨hτ, hcl.subset (Finset.coe_subset.mpr hτσ), (Finset.card_le_card hτσ).trans hcard⟩⟩
        singleton_mem := fun v ↦ ⟨Finset.singleton_nonempty v, by simp, by simp⟩ } := rfl
@[simp, grind =] lemma mem_oneDimComplex_iff {G : SimpleGraph V} {σ : Finset V} :
    σ ∈ G.oneDimComplex ↔ σ.Nonempty ∧ G.IsClique (σ : Set V) ∧ σ.card ≤ 2 := Iff.rfl
/-- The face ideal of `G.oneDimComplex` is `G.oneDimLowerSet`. -/
@[simp, grind =] theorem faceIdeal_oneDimComplex (G : SimpleGraph V) :
    G.oneDimComplex.faceIdeal = G.oneDimLowerSet := by
  classical
  refine SetLike.ext fun S ↦ ?_
  rw [AbstractSimplicialComplex.mem_faceIdeal_iff, mem_oneDimLowerSet_iff]
  refine ⟨fun h ↦ ⟨fun u hu v hv hne ↦ ?_, ?_⟩, fun ⟨hcl, hcard⟩ σ hσ hsub ↦ ?_⟩
  · have hmem := mem_oneDimComplex_iff.mp <| h (Finset.insert_nonempty u {v}) (by
      rw [Finset.coe_insert, Finset.coe_singleton]
      exact Set.insert_subset_iff.mpr ⟨hu, Set.singleton_subset_iff.mpr hv⟩)
    exact hmem.2.1 (by simp) (by simp) hne
  · by_contra hgt
    have h3 : (3 : ℕ∞) ≤ S.encard := by
      cases h : S.encard with
      | top => exact le_top
      | coe k =>
        have h2 : ¬ (k ≤ 2) := by simpa [h] using hgt
        exact_mod_cast (show 3 ≤ k by omega)
    obtain ⟨σ, hσsub, hσcard⟩ := Set.exists_subset_encard_eq h3
    let τ : Finset V := (Set.finite_of_encard_eq_coe hσcard).toFinset
    have hτcard : τ.card = 3 := ENat.natCast_inj.mp
      ((Set.encard_coe_eq_coe_finsetCard τ).symm.trans (by simpa [τ] using hσcard))
    have hτne : τ.Nonempty := Finset.card_pos.mp (by omega)
    have hmem := mem_oneDimComplex_iff.mp (h hτne (by simpa [τ] using hσsub)); omega
  · refine mem_oneDimComplex_iff.mpr ⟨hσ, hcl.subset hsub, ENat.natCast_le_natCast.mp ?_⟩
    rw [← Set.encard_coe_eq_coe_finsetCard]; exact (Set.encard_le_encard hsub).trans hcard
/-- Minimal finite non-faces of `G.oneDimLowerSet`: non-edges `{u, v}` and triangles `{u, v, w}`. -/
theorem isMinimalNonFace_oneDimLowerSet_iff [DecidableEq V] {G : SimpleGraph V} {τ : Finset V} :
    G.oneDimLowerSet.IsMinimalNonFace τ ↔
      (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ τ = {u, v}) ∨
        (∃ u v w, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w ∧ τ = {u, v, w}) := by
  rw [← faceIdeal_oneDimComplex, ← AbstractSimplicialComplex.isMinimalNonFace_def,
    AbstractSimplicialComplex.isMinimalNonFace_iff]
  constructor
  · rintro ⟨hτne, hnot, hmin⟩
    by_cases hcl : G.IsClique (τ : Set V)
    · have hgt : 2 < τ.card := by_contra fun hle ↦
        hnot (mem_oneDimComplex_iff.mpr ⟨hτne, hcl, le_of_not_gt hle⟩)
      obtain ⟨σ, hστ, hσcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ τ.card)
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hσcard
      refine Or.inr ⟨u, v, w, hcl (hστ (by simp)) (hστ (by simp)) huv,
        hcl (hστ (by simp)) (hστ (by simp)) hvw, hcl (hστ (by simp)) (hστ (by simp)) huw, ?_⟩
      by_contra hne
      have hmem := mem_oneDimComplex_iff.mp (hmin (by simp) (lt_of_le_of_ne hστ (Ne.symm hne)))
      have h3 : ({u, v, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
      omega
    · rw [isClique_iff, Set.Pairwise] at hcl; push Not at hcl
      obtain ⟨u, hu, v, hv, hne, hnadj⟩ := hcl
      refine Or.inl ⟨u, v, hne, hnadj, by_contra fun hne_set ↦ ?_⟩
      have hsub : ({u, v} : Finset V) ⊆ τ :=
        Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
      exact hnadj ((mem_oneDimComplex_iff.mp (hmin (by simp)
        (lt_of_le_of_ne hsub (Ne.symm hne_set)))).2.1 (by simp) (by simp) hne)
  · rintro (⟨u, v, hne, hnadj, rfl⟩ | ⟨u, v, w, huv, hvw, huw, rfl⟩)
    · refine ⟨by simp, fun hmem ↦ hnadj (hmem.2.1 (by simp) (by simp) hne), fun σ hσne hσsub ↦ ?_⟩
      have hlt : σ.card < 2 := (Finset.card_pair hne) ▸ Finset.card_lt_card hσsub
      have hpos : 0 < σ.card := Finset.card_pos.mpr hσne
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : σ.card = 1)
      exact G.oneDimComplex.singleton_mem x
    · have h3 : ({u, v, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv.ne, huw.ne]), Finset.card_pair hvw.ne]
      have hcl3 : G.IsClique (({u, v, w} : Finset V) : Set V) := fun x hx y hy hxy ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact huv
        · exact huw
        · exact huv.symm
        · exact absurd rfl hxy
        · exact hvw
        · exact huw.symm
        · exact hvw.symm
        · exact absurd rfl hxy
      refine ⟨by simp, fun hmem ↦ by have := (mem_oneDimComplex_iff.mp hmem).2.2; omega,
        fun σ hσne hσsub ↦ mem_oneDimComplex_iff.mpr
          ⟨hσne, hcl3.subset (Finset.coe_subset.mpr hσsub.subset), by
            have := h3 ▸ Finset.card_lt_card hσsub; omega⟩⟩
variable {R : Type*} [CommSemiring R]
/-- For distinct `u, v, w : V`, `X u * X v * X w ∈ G.oneDimComplex.stanleyReisnerIdeal R`. -/
theorem mul_X_mul_X_mem_stanleyReisnerIdeal_oneDimComplex (G : SimpleGraph V) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    MvPolynomial.X u * MvPolynomial.X v * MvPolynomial.X w ∈
      G.oneDimComplex.stanleyReisnerIdeal R := by
  classical
  rw [show (MvPolynomial.X u * MvPolynomial.X v * MvPolynomial.X w : MvPolynomial V R) =
      MvPolynomial.squarefreeMonomial R ({u, v, w} : Finset V) by
        rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_insert (by simp [huv, huw]),
          Finset.prod_pair hvw, mul_assoc],
    AbstractSimplicialComplex.stanleyReisnerIdeal_def, faceIdeal_oneDimComplex]
  refine MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal R fun h ↦ ?_
  have hle : ({u, v, w} : Finset V).card ≤ 2 :=
    ENat.natCast_le_natCast.mp (Set.encard_coe_eq_coe_finsetCard _ ▸ h.2)
  rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw] at hle; omega
/-- For distinct non-adjacent `u, v : V`, `X u * X v ∈ G.oneDimComplex.stanleyReisnerIdeal R`. -/
theorem mul_X_mem_stanleyReisnerIdeal_oneDimComplex_of_not_adj {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    MvPolynomial.X u * MvPolynomial.X v ∈ G.oneDimComplex.stanleyReisnerIdeal R := by
  classical
  rw [show (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial V R) =
      MvPolynomial.squarefreeMonomial R ({u, v} : Finset V) by
        rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_pair hne],
    AbstractSimplicialComplex.stanleyReisnerIdeal_def, faceIdeal_oneDimComplex]
  exact MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal R fun h ↦
    hnadj (h.1 (by simp) (by simp) hne)
/-- If `G` is triangle-free (`G.CliqueFree 3`), then `G.oneDimComplex = G.cliqueComplex`. -/
theorem oneDimComplex_eq_cliqueComplex_of_cliqueFree {G : SimpleGraph V} (hcf : G.CliqueFree 3) :
    G.oneDimComplex = G.cliqueComplex := SetLike.ext fun σ ↦ by
  rw [mem_oneDimComplex_iff, mem_cliqueComplex_iff]
  refine ⟨fun ⟨hσ, hcl, _⟩ ↦ ⟨hσ, hcl⟩, fun ⟨hσ, hcl⟩ ↦ ⟨hσ, hcl, by_contra fun hgt ↦ ?_⟩⟩
  obtain ⟨τ, hτσ, hτcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ σ.card)
  exact hcf τ ⟨hcl.subset (Finset.coe_subset.mpr hτσ), hτcard⟩
variable (R) in
/-- If `G.CliqueFree 3`, then `G.oneDimComplex.stanleyReisnerIdeal R = Gᶜ.edgeIdeal R`. -/
theorem stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_cliqueFree {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) : G.oneDimComplex.stanleyReisnerIdeal R = Gᶜ.edgeIdeal R := by
  rw [oneDimComplex_eq_cliqueComplex_of_cliqueFree hcf, stanleyReisnerIdeal_cliqueComplex]
variable (R) in
/-- If `4 ≤ G.egirth`, then `G.oneDimComplex.stanleyReisnerIdeal R = Gᶜ.edgeIdeal R`. -/
theorem stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth {G : SimpleGraph V}
    (hg : 4 ≤ G.egirth) : G.oneDimComplex.stanleyReisnerIdeal R = Gᶜ.edgeIdeal R := by
  refine stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_cliqueFree R fun s hs ↦ ?_
  obtain ⟨_, w, hw, hlen⟩ := is3Clique_iff_exists_cycle_length_three.mp ⟨s, hs⟩
  have hle : G.egirth ≤ 3 := by simpa [hlen] using hw.egirth_le_length
  exact absurd (ENat.natCast_le_natCast.mp (hg.trans hle)) (by decide)
private lemma exists_le_finsupp_sum_eq {a : V →₀ ℕ} {k : ℕ} (hk : k ≤ a.sum (fun _ m ↦ m)) :
    ∃ a' : V →₀ ℕ, a' ≤ a ∧ a'.sum (fun _ m ↦ m) = k := by
  classical
  have hsub : ∀ d : ℕ, ∀ a : V →₀ ℕ, a.sum (fun _ m ↦ m) = k + d →
      ∃ a' : V →₀ ℕ, a' ≤ a ∧ a'.sum (fun _ m ↦ m) = k := fun d ↦ by
    induction d with
    | zero => intro a ha; exact ⟨a, le_rfl, by simpa using ha⟩
    | succ d ih =>
      intro a ha
      have hne : a.support.Nonempty := by_contra fun h ↦ by
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [Finsupp.sum, h, Finset.sum_empty] at ha; omega
      obtain ⟨v, hv⟩ := hne
      have hab : a = (a - Finsupp.single v 1) + Finsupp.single v 1 :=
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
          (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)))).symm
      have hbsum : (a - Finsupp.single v 1).sum (fun _ m ↦ m) = k + d := by
        have h := congrArg (fun f : V →₀ ℕ ↦ f.sum (fun _ m ↦ m)) hab
        rw [finsupp_sum_add, Finsupp.sum_single_index rfl] at h; omega
      obtain ⟨a', ha'b, ha'sum⟩ := ih (a - Finsupp.single v 1) hbsum
      exact ⟨a', ha'b.trans tsub_le_self, ha'sum⟩
  exact hsub (a.sum (fun _ m ↦ m) - k) a (by omega)
/-- **Minh–Vu degree-3 power lemma**: if `3 * n ≤ a.sum (fun _ k ↦ k)` and `∀ v, a v ≤ n`, then
`monomial a 1 ∈ (G.oneDimComplex.stanleyReisnerIdeal R) ^ n`. -/
theorem monomial_mem_oneDimStanleyReisnerIdeal_pow_of_deg_ge (G : SimpleGraph V) (a : V →₀ ℕ)
    (n : ℕ) (hdeg : 3 * n ≤ a.sum (fun _ k ↦ k)) (hmax : ∀ v, a v ≤ n) :
    MvPolynomial.monomial a (1 : R) ∈ (G.oneDimComplex.stanleyReisnerIdeal R) ^ n := by
  classical
  induction n generalizing a with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    obtain ⟨a', ha'a, ha'deg⟩ := exists_le_finsupp_sum_eq hdeg
    refine MvPolynomial.monomial_one_mem_of_le ha'a ?_
    have ha'max : ∀ v, a' v ≤ n + 1 := fun v ↦ (ha'a v).trans (hmax v)
    let M : Finset V := a'.support.filter (fun v ↦ a' v = n + 1)
    have hMsub : M ⊆ a'.support := Finset.filter_subset _ _
    have hMcard : M.card ≤ 3 := Nat.le_of_mul_le_mul_right (by
      rw [← ha'deg, Finsupp.sum]
      calc M.card * (n + 1) = ∑ _v ∈ M, (n + 1) := by simp
        _ = ∑ v ∈ M, a' v := Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2.symm
        _ ≤ ∑ v ∈ a'.support, a' v :=
            Finset.sum_le_sum_of_subset_of_nonneg hMsub (fun _ _ _ ↦ Nat.zero_le _))
      (Nat.succ_pos n)
    have hScard : 3 ≤ a'.support.card := Nat.le_of_mul_le_mul_right (by
      rw [← ha'deg, Finsupp.sum]
      exact (Finset.sum_le_sum fun v _ ↦ ha'max v).trans_eq (by simp)) (Nat.succ_pos n)
    obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq
      (by rw [Finset.card_sdiff_of_subset hMsub]; omega : 3 - M.card ≤ (a'.support \ M).card)
    let T : Finset V := M ∪ D
    have hTsub : T ⊆ a'.support := Finset.union_subset hMsub (hDsub.trans Finset.sdiff_subset)
    have hTcard : T.card = 3 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hDsub), hDcard]; omega
    let e : V →₀ ℕ := T.sum fun x ↦ Finsupp.single x 1
    have he_apply : ∀ x : V, e x = if x ∈ T then 1 else 0 := fun x ↦ by
      rw [show e x = ∑ y ∈ T, (Finsupp.single y 1 : V →₀ ℕ) x from
        map_sum (FunLike.evalLinearMap ℕ (V →₀ ℕ) x) _ T]
      split_ifs with hx
      · rw [Finset.sum_eq_single x (fun _ _ h ↦ Finsupp.single_eq_of_ne h.symm)
          (fun h ↦ absurd hx h), Finsupp.single_eq_same]
      · exact Finset.sum_eq_zero fun _ hy ↦ Finsupp.single_eq_of_ne (fun h : x = _ ↦ hx (h ▸ hy))
    have hea' : e ≤ a' := fun x ↦ by
      rw [he_apply]; split_ifs with hx
      · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hTsub hx))
      · exact Nat.zero_le _
    have hedeg : e.sum (fun _ k ↦ k) = 3 := by
      have hsupp : e.support = T := Finset.ext fun x ↦ by
        rw [Finsupp.mem_support_iff, he_apply]; split_ifs with hx <;> simp [hx]
      rw [Finsupp.sum, hsupp]
      calc ∑ x ∈ T, e x = ∑ _x ∈ T, 1 := Finset.sum_congr rfl fun _ hx ↦ by
            rw [he_apply, ite_eq_left hx]
        _ = 3 := by simp [hTcard]
    let b : V →₀ ℕ := a' - e
    have ha'_eq : a' = b + e := (tsub_add_cancel_of_le hea').symm
    have hbdeg : 3 * n ≤ b.sum (fun _ k ↦ k) := by
      have h := congrArg (fun f : V →₀ ℕ ↦ f.sum (fun _ k ↦ k)) ha'_eq
      rw [finsupp_sum_add] at h; omega
    have hbmax : ∀ x, b x ≤ n := fun x ↦ by
      simp only [b, Finsupp.tsub_apply, he_apply]; have := ha'max x
      by_cases hxM : x ∈ M
      · rw [ite_eq_left (Finset.mem_union_left D hxM)]; omega
      · have hne : a' x ≠ n + 1 := fun heq ↦
          hxM (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), heq⟩); omega
    have hem : MvPolynomial.monomial e (1 : R) ∈ G.oneDimComplex.stanleyReisnerIdeal R := by
      rw [← MvPolynomial.squarefreeMonomial_eq_monomial,
        AbstractSimplicialComplex.stanleyReisnerIdeal_def, faceIdeal_oneDimComplex]
      refine MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal R fun h ↦ ?_
      have hle : T.card ≤ 2 := ENat.natCast_le_natCast.mp (Set.encard_coe_eq_coe_finsetCard T ▸ h.2)
      omega
    rw [ha'_eq, pow_succ, show MvPolynomial.monomial (b + e) (1 : R) =
      MvPolynomial.monomial b 1 * MvPolynomial.monomial e 1 by
        rw [MvPolynomial.monomial_mul_monomial, mul_one]]
    exact Ideal.mul_mem_mul (ih b hbdeg hbmax) hem

end OneDimComplex
end SimpleGraph

/-! ### 2. Generator degrees, `0`-th critical exponents, restriction, and monomial order -/

namespace MvPolynomial
private lemma support_monomial_one' {V R : Type*} [CommSemiring R] [Nontrivial R] (α : V →₀ ℕ) :
    (monomial α (1 : R)).support = {α} := by
  classical rw [support_monomial, ite_eq_right one_ne_zero]
private lemma monomial_list_sum_mem_pow {V R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} :
    ∀ (l : List (V →₀ ℕ)), (∀ m ∈ l, monomial m (1 : R) ∈ I) →
      monomial l.sum (1 : R) ∈ I ^ l.length
  | [], _ => by simp [Ideal.one_eq_top]
  | x :: xs, hl => by
    rw [List.length_cons, pow_succ, List.sum_cons, add_comm,
      show monomial (xs.sum + x) (1 : R) = monomial xs.sum 1 * monomial x 1 by
        rw [monomial_mul_monomial, mul_one]]
    exact Ideal.mul_mem_mul
      (monomial_list_sum_mem_pow xs fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
      (hl x List.mem_cons_self)
private lemma list_le_sum {V : Type*} : ∀ {l : List (V →₀ ℕ)} {m : V →₀ ℕ}, m ∈ l → m ≤ l.sum
  | [], _, hm => by simp at hm
  | _ :: _, _, hm => (List.mem_cons.mp hm).elim (fun h ↦ h ▸ le_add_right le_rfl)
      (fun h ↦ (list_le_sum h).trans (le_add_left le_rfl))
section MaxGeneratorDeg
variable {V R : Type*} [CommSemiring R]
/-- Maximum degree in variable `v` among minimal monomial generators of `I`. -/
noncomputable def maxGeneratorDeg (I : Ideal (MvPolynomial V R)) (v : V) : ℕ :=
  sSup ((fun m : V →₀ ℕ ↦ m v) '' minimalMonomialExponents I)
/-- Definitional formula for `MvPolynomial.maxGeneratorDeg`. -/
lemma maxGeneratorDeg_def (I : Ideal (MvPolynomial V R)) (v : V) :
    maxGeneratorDeg I v = sSup ((fun m : V →₀ ℕ ↦ m v) '' minimalMonomialExponents I) := rfl
/-- Over `[Finite V]`, `m ∈ minimalMonomialExponents I` implies `m v ≤ maxGeneratorDeg I v`. -/
theorem le_maxGeneratorDeg_of_mem_minimalMonomialExponents [Finite V]
    {I : Ideal (MvPolynomial V R)} {m : V →₀ ℕ} (hm : m ∈ minimalMonomialExponents I) (v : V) :
    m v ≤ maxGeneratorDeg I v :=
  le_csSup ((finite_minimalMonomialExponents I).image _).bddAbove ⟨m, hm, rfl⟩
private lemma exists_sum_minimal_le_of_mem_pow [Nontrivial R] {I : Ideal (MvPolynomial V R)}
    (hI : IsMonomialIdeal I) :
    ∀ {n : ℕ} {a : V →₀ ℕ}, a ∈ monomialUpperSet (I ^ n) →
      ∃ l : List (V →₀ ℕ), l.length = n ∧ (∀ m ∈ l, m ∈ minimalMonomialExponents I) ∧ l.sum ≤ a
  | 0, _, _ => ⟨[], rfl, by simp, bot_le⟩
  | n + 1, a, ha => by
    rw [pow_succ] at ha
    obtain ⟨α, hα, β, hβ, hle⟩ := (hI.pow n).mem_monomialUpperSet_mul_iff hI |>.mp ha
    obtain ⟨l, hlen, hlmin, hlsum⟩ := exists_sum_minimal_le_of_mem_pow hI hα
    obtain ⟨m, hm, hmβ⟩ := exists_minimalMonomialExponents_le hβ
    refine ⟨m :: l, by simp [hlen], fun x hx ↦
      (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hm) (hlmin x), ?_⟩
    rw [List.sum_cons, add_comm]; exact (add_le_add hlsum hmβ).trans hle
private lemma minimalMonomialExponent_le_one_of_isSquarefree [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : IsSquarefreeMonomialIdeal I)
    {m : V →₀ ℕ} (hm : m ∈ minimalMonomialExponents I) (v : V) : m v ≤ 1 := by
  obtain ⟨s, rfl⟩ := isSquarefreeMonomialIdeal_iff.mp hI
  have hspan : Ideal.span ((squarefreeMonomial R) '' s) =
      Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : R)) ''
        ((fun S : Finset V ↦ S.sum fun i ↦ Finsupp.single i 1) '' s)) := by
    congr 1; ext p; simp [Set.mem_image, squarefreeMonomial_eq_monomial]
  obtain ⟨S, _, rfl⟩ := IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hspan hm
  classical
  dsimp only
  rw [show (S.sum fun i ↦ (Finsupp.single i 1 : V →₀ ℕ)) v =
      ∑ i ∈ S, (Finsupp.single i 1 : V →₀ ℕ) v from
    map_sum (FunLike.evalLinearMap ℕ (V →₀ ℕ) v) _ S]
  by_cases hv : v ∈ S
  · rw [Finset.sum_eq_single v (fun _ _ hne ↦ Finsupp.single_eq_of_ne hne.symm)
      (fun h ↦ absurd hv h), Finsupp.single_eq_same]
  · rw [Finset.sum_eq_zero fun _ hi ↦ Finsupp.single_eq_of_ne (fun h : v = _ ↦ hv (h ▸ hi))]
    exact Nat.zero_le 1
/-- Over `[Nontrivial R]`, every minimal monomial exponent `m` of `I ^ n` for a squarefree monomial
ideal `I` satisfies `m v ≤ n` for all `v : V`. -/
theorem minimalMonomialExponent_pow_le_of_isSquarefreeMonomialIdeal [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : IsSquarefreeMonomialIdeal I) {n : ℕ} {m : V →₀ ℕ}
    (hm : m ∈ minimalMonomialExponents (I ^ n)) (v : V) : m v ≤ n := by
  obtain ⟨l, hlen, hlmin, hlsum⟩ := exists_sum_minimal_le_of_mem_pow hI.isMonomialIdeal hm.prop
  have hlmem : l.sum ∈ monomialUpperSet (I ^ n) :=
    hlen ▸ monomial_list_sum_mem_pow l fun x hx ↦ (hlmin x hx).prop
  rw [(hm.eq_of_le hlmem hlsum).symm, ← hlen]
  clear hlen hlsum hlmem hm
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, add_apply, List.length_cons]
    have := minimalMonomialExponent_le_one_of_isSquarefree hI (hlmin x List.mem_cons_self) v
    have := ih fun y hy ↦ hlmin y (List.mem_cons_of_mem _ hy)
    omega
/-- Over `[Nontrivial R]`, for a squarefree monomial ideal `I`, `maxGeneratorDeg (I ^ n) v ≤ n`. -/
theorem maxGeneratorDeg_pow_le_of_isSquarefreeMonomialIdeal [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : IsSquarefreeMonomialIdeal I) (n : ℕ) (v : V) :
    maxGeneratorDeg (I ^ n) v ≤ n :=
  csSup_le' fun _ ⟨_, hm, hr⟩ ↦
    hr ▸ minimalMonomialExponent_pow_le_of_isSquarefreeMonomialIdeal hI hm v

end MaxGeneratorDeg

section ZeroCriticalExponent
variable {V K : Type*} [CommRing K]
/-- `a` is `0`-th critical of `I` if `(I.colon {monomial a 1}).radical = idealOfVars V K`. -/
def IsZeroCriticalExponent (I : Ideal (MvPolynomial V K)) (a : V →₀ ℕ) : Prop :=
  (I.colon ({monomial a (1 : K)} : Set (MvPolynomial V K))).radical = idealOfVars V K
/-- Definitional formula for `MvPolynomial.IsZeroCriticalExponent`. -/
lemma isZeroCriticalExponent_def (I : Ideal (MvPolynomial V K)) (a : V →₀ ℕ) :
    IsZeroCriticalExponent I a =
      ((I.colon ({monomial a (1 : K)} : Set (MvPolynomial V K))).radical = idealOfVars V K) := rfl
/-- Colon-free characterization of `0`-th critical exponents of a monomial ideal. -/
theorem isZeroCriticalExponent_iff [IsReduced K] [Nontrivial K] {I : Ideal (MvPolynomial V K)}
    (hI : IsMonomialIdeal I) {a : V →₀ ℕ} :
    IsZeroCriticalExponent I a ↔
      monomial a (1 : K) ∉ I ∧ ∀ v : V, ∃ k : ℕ, monomial (a + Finsupp.single v k) (1 : K) ∈ I := by
  rw [isZeroCriticalExponent_def]
  set J := I.colon ({monomial a (1 : K)} : Set (MvPolynomial V K))
  have hJ : IsMonomialIdeal J := hI.isMonomialIdeal_colon_singleton_monomial a
  constructor
  · intro hrad
    refine ⟨fun haI ↦ ?_, fun v ↦ ?_⟩
    · have h1m : (1 : MvPolynomial V K) ∈ idealOfVars V K := hrad ▸ Ideal.le_radical
        (by rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul]; exact haI)
      rw [← coordVarIdeal_univ, mem_coordVarIdeal_iff] at h1m
      obtain ⟨_, _, hv⟩ := h1m 0 (by rw [one_def, support_monomial_one']; simp); exact hv rfl
    · have hXv : (X v : MvPolynomial V K) ∈ J.radical := by
        rw [hrad, ← coordVarIdeal_univ, coordVarIdeal_def]
        exact Ideal.subset_span ⟨v, Set.mem_univ v, rfl⟩
      obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hXv
      refine ⟨k, ?_⟩
      change (X v : MvPolynomial V K) ^ k ∈ J at hk
      rwa [Submodule.mem_colon_singleton, smul_eq_mul, X_pow_eq_monomial,
        monomial_mul_monomial, mul_one, add_comm] at hk
  · rintro ⟨hna, hall⟩
    have hJle : J ≤ idealOfVars V K := by
      rw [hJ.eq_span_monomial, Ideal.span_le]; rintro _ ⟨m, hm, rfl⟩
      rw [SetLike.mem_coe, ← coordVarIdeal_univ, mem_coordVarIdeal_iff]; intro d hd
      obtain rfl : d = m := Finset.mem_singleton.mp (support_monomial_one' (R := K) m ▸ hd)
      have hmne : d ≠ 0 := fun h0 ↦ hna (by
        rw [h0, Set.mem_ofPred_eq, Submodule.mem_colon_singleton, smul_eq_mul, ← one_def,
          one_mul] at hm; exact hm)
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hmne
      exact ⟨v, Set.mem_univ v, Finsupp.mem_support_iff.mp hv⟩
    have hrad_vars : (idealOfVars V K).IsRadical :=
      coordVarIdeal_univ (R := K) (ι := V) ▸
        (isSquarefreeMonomialIdeal_coordVarIdeal K Set.univ).isRadical
    refine le_antisymm ((Ideal.radical_mono hJle).trans hrad_vars.radical.le) ?_
    rw [← coordVarIdeal_univ, coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨v, _, rfl⟩
    obtain ⟨k, hk⟩ := hall v
    refine Ideal.mem_radical_iff.mpr ⟨k, ?_⟩
    change (X v : MvPolynomial V K) ^ k ∈ J
    rwa [Submodule.mem_colon_singleton, smul_eq_mul, X_pow_eq_monomial,
      monomial_mul_monomial, mul_one, add_comm]
private lemma exists_minimalMonomialExponent_lt_of_isZeroCriticalExponent [IsReduced K]
    [Nontrivial K] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) {a : V →₀ ℕ}
    (ha : IsZeroCriticalExponent I a) (v : V) :
    ∃ m ∈ minimalMonomialExponents I, a v < m v := by
  obtain ⟨hna, hall⟩ := (isZeroCriticalExponent_iff hI).mp ha
  obtain ⟨k, hk⟩ := hall v
  obtain ⟨m, hm, hmle⟩ := exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hk)
  refine ⟨m, hm, by_contra fun hle ↦ hna (monomial_one_mem_of_le (fun w ↦ ?_) hm.prop)⟩
  by_cases hwv : w = v
  · subst hwv; omega
  · have h := hmle w; simp only [add_apply, Finsupp.single_eq_of_ne hwv, add_zero] at h
    exact h
/-- **Exponent upper bound**: `IsZeroCriticalExponent I a` implies `a v < maxGeneratorDeg I v`. -/
theorem lt_maxGeneratorDeg_of_isZeroCriticalExponent [Finite V] [IsReduced K] [Nontrivial K]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) {a : V →₀ ℕ}
    (ha : IsZeroCriticalExponent I a) (v : V) : a v < maxGeneratorDeg I v := by
  obtain ⟨m, hm, hlt⟩ := exists_minimalMonomialExponent_lt_of_isZeroCriticalExponent hI ha v
  exact lt_of_lt_of_le hlt (le_maxGeneratorDeg_of_mem_minimalMonomialExponents hm v)
/-- For a squarefree monomial ideal `I`, `IsZeroCriticalExponent (I ^ n) a` implies `a v < n`. -/
theorem lt_of_isZeroCriticalExponent_pow_of_isSquarefreeMonomialIdeal [IsReduced K] [Nontrivial K]
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I) {n : ℕ} {a : V →₀ ℕ}
    (ha : IsZeroCriticalExponent (I ^ n) a) (v : V) : a v < n := by
  obtain ⟨m, hm, hlt⟩ :=
    exists_minimalMonomialExponent_lt_of_isZeroCriticalExponent (hI.isMonomialIdeal.pow n) ha v
  exact lt_of_lt_of_le hlt (minimalMonomialExponent_pow_le_of_isSquarefreeMonomialIdeal hI hm v)
/-- Over `[Finite V]`, `{a | IsZeroCriticalExponent I a}` is finite for any monomial ideal `I`. -/
theorem finite_isZeroCriticalExponent [Finite V] [IsReduced K] [Nontrivial K]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) :
    {a : V →₀ ℕ | IsZeroCriticalExponent I a}.Finite := by
  let f : {a : V →₀ ℕ | IsZeroCriticalExponent I a} → ∀ v : V, Fin (maxGeneratorDeg I v) :=
    fun a v ↦ ⟨a.val v, lt_maxGeneratorDeg_of_isZeroCriticalExponent hI a.property v⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective f fun _ _ hab ↦
    Subtype.ext (Finsupp.ext fun v ↦ congrArg Fin.val (congrFun hab v)))

end ZeroCriticalExponent

section Restriction
variable {V R : Type*} [CommSemiring R]
/-- Restriction of a monomial ideal `I` to variables in `W : Set V`. -/
noncomputable def restrictMonomialIdeal (I : Ideal (MvPolynomial V R)) (W : Set V) :
    Ideal (MvPolynomial V R) :=
  Ideal.span ((fun m : V →₀ ℕ ↦ monomial m (1 : R)) ''
    {m ∈ minimalMonomialExponents I | (m.support : Set V) ⊆ W})
/-- Definitional formula for `MvPolynomial.restrictMonomialIdeal`. -/
lemma restrictMonomialIdeal_def (I : Ideal (MvPolynomial V R)) (W : Set V) :
    restrictMonomialIdeal I W =
      Ideal.span ((fun m : V →₀ ℕ ↦ monomial m (1 : R)) ''
        {m ∈ minimalMonomialExponents I | (m.support : Set V) ⊆ W}) := rfl
theorem isMonomialIdeal_restrictMonomialIdeal (I : Ideal (MvPolynomial V R)) (W : Set V) :
    IsMonomialIdeal (restrictMonomialIdeal I W) := isMonomialIdeal_span_monomial_image _
theorem restrictMonomialIdeal_le (I : Ideal (MvPolynomial V R)) (W : Set V) :
    restrictMonomialIdeal I W ≤ I := by
  rw [restrictMonomialIdeal_def, Ideal.span_le]; rintro _ ⟨_, ⟨hm, _⟩, rfl⟩; exact hm.prop
/-- For a monomial ideal `I` over `[Nontrivial R]` and `a` supported in `W`,
`monomial a 1 ∈ I ^ n ↔ monomial a 1 ∈ (restrictMonomialIdeal I W) ^ n`. -/
theorem monomial_mem_pow_iff_mem_restrictMonomialIdeal_pow [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : IsMonomialIdeal I) {W : Set V} {a : V →₀ ℕ}
    (haW : (a.support : Set V) ⊆ W) (n : ℕ) :
    monomial a (1 : R) ∈ I ^ n ↔ monomial a (1 : R) ∈ (restrictMonomialIdeal I W) ^ n := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ Ideal.pow_right_mono (restrictMonomialIdeal_le I W) n ha⟩
  obtain ⟨l, hlen, hlmin, hlsum⟩ := exists_sum_minimal_le_of_mem_pow hI ha
  refine monomial_one_mem_of_le hlsum (hlen ▸ monomial_list_sum_mem_pow l fun x hx ↦ ?_)
  rw [restrictMonomialIdeal_def]
  refine Ideal.subset_span ⟨x, ⟨hlmin x hx, fun v hv ↦ haW ?_⟩, rfl⟩
  exact Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_lt_of_le
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)) (((list_le_sum hx).trans hlsum) v)))
/-- Pulling back a monomial ideal along `rename (Subtype.val : W → V)` yields a monomial ideal. -/
theorem isMonomialIdeal_comap_rename_subtype {I : Ideal (MvPolynomial V R)}
    (hI : IsMonomialIdeal I) (W : Set V) :
    IsMonomialIdeal
      (Ideal.comap (R := MvPolynomial W R) (rename (R := R) (Subtype.val : W → V)) I) := by
  rw [isMonomialIdeal_iff]; intro f hf m hm
  rw [Ideal.mem_comap, RingHom.coe_coe, rename_monomial]
  exact (isMonomialIdeal_iff.mp hI)
    (by simpa only [Ideal.mem_comap, RingHom.coe_coe] using hf) _ (by
      rw [mem_support_iff, coeff_rename_mapDomain _ Subtype.val_injective]
      exact mem_support_iff.mp hm)
private lemma mapDomain_comapDomain_subtype_eq {W : Set V} {a : V →₀ ℕ}
    (haW : (a.support : Set V) ⊆ W) :
    (a.comapDomain (Subtype.val : W → V) Subtype.val_injective.injOn).mapDomain
      Subtype.val = a := Finsupp.ext fun v ↦ by
  by_cases hv : v ∈ W
  · rw [show v = (⟨v, hv⟩ : W).val from rfl,
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective, Finsupp.comapDomain_apply]
  · rw [Finsupp.notMem_support_iff.mp (fun h ↦ hv (haW h))]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hv)
/-- Over `[Nontrivial R]`, `Ideal.comap (rename (Subtype.val : W → V))` commutes with powers of
monomial ideals. -/
theorem comap_rename_subtype_pow [Nontrivial R] {I : Ideal (MvPolynomial V R)}
    (hI : IsMonomialIdeal I) (W : Set V) (n : ℕ) :
    Ideal.comap (R := MvPolynomial W R) (rename (R := R) (Subtype.val : W → V)) (I ^ n) =
      (Ideal.comap (R := MvPolynomial W R) (rename (R := R) (Subtype.val : W → V)) I) ^ n := by
  classical
  have h1 := isMonomialIdeal_comap_rename_subtype (hI.pow n) W
  refine (h1.ext_iff ((isMonomialIdeal_comap_rename_subtype hI W).pow n)).mpr fun b ↦ ?_
  rw [Ideal.mem_comap, RingHom.coe_coe, rename_monomial]
  constructor
  · intro hb
    obtain ⟨l, hlen, hlmin, hlsum⟩ := exists_sum_minimal_le_of_mem_pow hI hb
    have hmap_supp : ∀ m ∈ l, (m.support : Set V) ⊆ W := fun m hm v hv ↦ by
      have hv_in : v ∈ (b.mapDomain (Subtype.val : W → V)).support :=
        Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_lt_of_le
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)) (((list_le_sum hm).trans hlsum) v)))
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv_in); exact w.property
    let lW : List (W →₀ ℕ) := l.map (fun m ↦ m.comapDomain Subtype.val Subtype.val_injective.injOn)
    have hlW_le : lW.sum ≤ b := fun w ↦ by
      have hsum_apply : ∀ (xs : List (V →₀ ℕ)),
          (xs.map (fun m ↦ m.comapDomain Subtype.val Subtype.val_injective.injOn)).sum w =
            xs.sum w.val := fun xs ↦ by induction xs with | nil => simp | cons _ _ ih => simp [ih]
      rw [hsum_apply]
      have h := hlsum w.val
      rwa [Finsupp.mapDomain_apply_of_injective Subtype.val_injective] at h
    refine monomial_one_mem_of_le hlW_le ((show lW.length = n by simp [lW, hlen]) ▸
      monomial_list_sum_mem_pow lW fun y hy ↦ ?_)
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hy
    rw [Ideal.mem_comap, RingHom.coe_coe, rename_monomial,
      mapDomain_comapDomain_subtype_eq (hmap_supp m hm)]
    exact (hlmin m hm).prop
  · intro hb
    have hle :
        (Ideal.comap (R := MvPolynomial W R) (rename (R := R) (Subtype.val : W → V)) I) ^ n ≤
          Ideal.comap (R := MvPolynomial W R) (rename (R := R) (Subtype.val : W → V)) (I ^ n) := by
      clear h1 hb
      induction n with
      | zero => simp [Ideal.one_eq_top]
      | succ _ ih =>
        rw [pow_succ, pow_succ]
        refine Ideal.mul_le.mpr fun _ hx _ hy ↦ ?_
        rw [Ideal.mem_comap, map_mul]; exact Ideal.mul_mem_mul (ih hx) (Ideal.mem_comap.mp hy)
    have hmem := hle hb; rwa [Ideal.mem_comap, RingHom.coe_coe, rename_monomial] at hmem
/-- Restricting a `0`-th critical exponent `a` of `I` supported in `W` yields a `0`-th critical
exponent of `Ideal.comap (rename Subtype.val) I`. -/
theorem isZeroCriticalExponent_comap_rename_subtype {K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) {W : Set V}
    {a : V →₀ ℕ} (ha : IsZeroCriticalExponent I a) (haW : (a.support : Set V) ⊆ W) :
    IsZeroCriticalExponent
      (Ideal.comap (R := MvPolynomial W K) (rename (R := K) (Subtype.val : W → V)) I)
      (a.comapDomain Subtype.val Subtype.val_injective.injOn) := by
  rw [isZeroCriticalExponent_iff (isMonomialIdeal_comap_rename_subtype hI W)]
  obtain ⟨hna, hall⟩ := (isZeroCriticalExponent_iff hI).mp ha
  have hmap_a := mapDomain_comapDomain_subtype_eq haW
  refine ⟨fun hmem ↦ hna (by
    rwa [Ideal.mem_comap, RingHom.coe_coe, rename_monomial, hmap_a] at hmem), fun w ↦ ?_⟩
  obtain ⟨k, hk⟩ := hall w.val
  exact ⟨k, by rwa [Ideal.mem_comap, RingHom.coe_coe, rename_monomial, Finsupp.mapDomain_add,
    hmap_a, Finsupp.mapDomain_single]⟩

end Restriction

section MonomialOrderAndGoodDecomposition
variable {V R : Type*} [CommSemiring R]
/-- The `I`-adic monomial order of `a`: `sSup {n : ℕ | monomial a 1 ∈ I ^ n}`. -/
noncomputable def monomialOrder (I : Ideal (MvPolynomial V R)) (a : V →₀ ℕ) : ℕ :=
  sSup {n : ℕ | monomial a (1 : R) ∈ I ^ n}
/-- Definitional formula for `MvPolynomial.monomialOrder`. -/
lemma monomialOrder_def (I : Ideal (MvPolynomial V R)) (a : V →₀ ℕ) :
    monomialOrder I a = sSup {n : ℕ | monomial a (1 : R) ∈ I ^ n} := rfl
/-- If `I ≤ idealOfVars V R` and `[Nontrivial R]`, `monomial a 1 ∈ I ^ n → n ≤ ∑ a`. -/
theorem le_deg_of_monomial_mem_pow [Nontrivial R] {I : Ideal (MvPolynomial V R)}
    (hI_le : I ≤ idealOfVars V R) {a : V →₀ ℕ} {n : ℕ} (ha : monomial a (1 : R) ∈ I ^ n) :
    n ≤ a.sum (fun _ k ↦ k) := by
  have hmon : IsMonomialIdeal (idealOfVars V R) :=
    coordVarIdeal_univ (R := R) (ι := V) ▸ isMonomialIdeal_coordVarIdeal R Set.univ
  obtain ⟨l, hlen, hlmin, hlsum⟩ :=
    exists_sum_minimal_le_of_mem_pow hmon (Ideal.pow_right_mono hI_le n ha)
  refine (le_trans ?_ (finsupp_sum_mono hlsum))
  rw [← hlen]; clear hlen hlsum ha
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, List.sum_cons, finsupp_sum_add]
    have hx_mem : monomial x (1 : R) ∈ coordVarIdeal R (Set.univ : Set V) := by
      rw [coordVarIdeal_univ]; exact (hlmin x List.mem_cons_self).prop
    obtain ⟨v, _, hv⟩ := ((mem_coordVarIdeal_iff R).mp hx_mem) x
      (by rw [support_monomial_one']; simp)
    have hx1 : 1 ≤ x.sum (fun _ k ↦ k) :=
      (Nat.one_le_iff_ne_zero.mpr hv).trans (finsupp_apply_le_sum x v)
    have hxs := ih fun y hy ↦ hlmin y (List.mem_cons_of_mem _ hy)
    omega
/-- If `I ≤ idealOfVars V R` and `[Nontrivial R]`, `{n | monomial a 1 ∈ I ^ n}` is bounded above. -/
theorem bddAbove_monomialOrder_set [Nontrivial R] {I : Ideal (MvPolynomial V R)}
    (hI_le : I ≤ idealOfVars V R) (a : V →₀ ℕ) :
    BddAbove {n : ℕ | monomial a (1 : R) ∈ I ^ n} :=
  ⟨a.sum (fun _ k ↦ k), fun _ hn ↦ le_deg_of_monomial_mem_pow hI_le hn⟩
/-- For `I ≤ idealOfVars V R`, `monomial a 1 ∈ I ^ n ↔ n ≤ monomialOrder I a`. -/
theorem monomial_mem_pow_iff_le_monomialOrder [Nontrivial R] {I : Ideal (MvPolynomial V R)}
    (hI_le : I ≤ idealOfVars V R) {a : V →₀ ℕ} {n : ℕ} :
    monomial a (1 : R) ∈ I ^ n ↔ n ≤ monomialOrder I a := by
  have hne : {m : ℕ | monomial a (1 : R) ∈ I ^ m}.Nonempty := ⟨0, by
    change monomial a (1 : R) ∈ I ^ 0; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
  have hbdd := bddAbove_monomialOrder_set hI_le a
  exact ⟨fun hn ↦ le_csSup hbdd hn, fun hle ↦ Ideal.pow_le_pow_right hle (Nat.sSup_mem hne hbdd)⟩
/-- Superadditivity: `monomialOrder I a + monomialOrder I b ≤ monomialOrder I (a + b)`. -/
theorem monomialOrder_add_ge [Nontrivial R] {I : Ideal (MvPolynomial V R)}
    (hI_le : I ≤ idealOfVars V R) (a b : V →₀ ℕ) :
    monomialOrder I a + monomialOrder I b ≤ monomialOrder I (a + b) := by
  rw [← monomial_mem_pow_iff_le_monomialOrder hI_le, pow_add,
    show monomial (a + b) (1 : R) = monomial a 1 * monomial b 1 by
      rw [monomial_mul_monomial, mul_one]]
  exact Ideal.mul_mem_mul ((monomial_mem_pow_iff_le_monomialOrder hI_le).mpr le_rfl)
    ((monomial_mem_pow_iff_le_monomialOrder hI_le).mpr le_rfl)
/-- If `a` is a `0`-th critical exponent of `I ^ n`, then `monomialOrder I a < n`. -/
theorem monomialOrder_lt_of_isZeroCriticalExponent {K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    (hI_le : I ≤ idealOfVars V K) {n : ℕ} {a : V →₀ ℕ} (ha : IsZeroCriticalExponent (I ^ n) a) :
    monomialOrder I a < n := by
  have hna := ((isZeroCriticalExponent_iff (hI.pow n)).mp ha).1
  rw [monomial_mem_pow_iff_le_monomialOrder hI_le] at hna; exact lt_of_not_ge hna
/-- A good decomposition of `a` with respect to `I` splits `a = b + c` with
`b ∈ minimalMonomialExponents (I ^ monomialOrder I a)`. -/
def IsGoodDecomposition (I : Ideal (MvPolynomial V R)) (a b c : V →₀ ℕ) : Prop :=
  a = b + c ∧ b ∈ minimalMonomialExponents (I ^ monomialOrder I a)
/-- Definitional formula for `MvPolynomial.IsGoodDecomposition`. -/
lemma isGoodDecomposition_def (I : Ideal (MvPolynomial V R)) (a b c : V →₀ ℕ) :
    IsGoodDecomposition I a b c =
      (a = b + c ∧ b ∈ minimalMonomialExponents (I ^ monomialOrder I a)) := rfl
@[simp, grind =] lemma isGoodDecomposition_iff {I : Ideal (MvPolynomial V R)} {a b c : V →₀ ℕ} :
    IsGoodDecomposition I a b c ↔
      a = b + c ∧ b ∈ minimalMonomialExponents (I ^ monomialOrder I a) := Iff.rfl
/-- Every exponent `a` admits a good decomposition with respect to `I ≤ idealOfVars V R`. -/
theorem exists_isGoodDecomposition [Nontrivial R] {I : Ideal (MvPolynomial V R)}
    (hI_le : I ≤ idealOfVars V R) (a : V →₀ ℕ) :
    ∃ b c : V →₀ ℕ, IsGoodDecomposition I a b c := by
  obtain ⟨b, hbmin, hba⟩ := exists_minimalMonomialExponents_le
    ((monomial_mem_pow_iff_le_monomialOrder hI_le).mpr le_rfl)
  exact ⟨b, a - b, (add_tsub_cancel_of_le hba).symm, hbmin⟩

end MonomialOrderAndGoodDecomposition
end MvPolynomial

/-! ### 3. Induced-subgraph restrictions, powers of edge ideals, and odd-walk augmentation -/

namespace SimpleGraph
private lemma single_add_single_le_of_ne {V : Type*} {c : V →₀ ℕ} {u v : V}
    (hne : u ≠ v) (hu : 1 ≤ c u) (hv : 1 ≤ c v) :
    Finsupp.single u 1 + Finsupp.single v 1 ≤ c := fun z ↦ by
  rw [add_apply]
  by_cases hzu : z = u
  · rw [hzu, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]; exact hu
  · by_cases hzv : z = v
    · rw [hzv, Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same, zero_add]; exact hv
    · simp [Finsupp.single_eq_of_ne hzu, Finsupp.single_eq_of_ne hzv]
private lemma single_add_single_le_of_add_single_le {V : Type*} {c : V →₀ ℕ} {x y v : V} {k : ℕ}
    (hne : x ≠ y) (hv : 1 ≤ c v)
    (hle : Finsupp.single x 1 + Finsupp.single y 1 ≤ c + Finsupp.single v k) :
    Finsupp.single x 1 + Finsupp.single y 1 ≤ c := fun z ↦ by
  by_cases hzv : z = v
  · subst hzv
    have h1 : (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ) z ≤ 1 := by
      rw [add_apply]
      by_cases hzx : z = x
      · rw [hzx, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]
      · by_cases hzy : z = y
        · rw [hzy, Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_same, zero_add]
        · simp [Finsupp.single_eq_of_ne hzx, Finsupp.single_eq_of_ne hzy]
    exact h1.trans hv
  · have hz := hle z
    simp only [add_apply, Finsupp.single_eq_of_ne hzv, add_zero] at hz ⊢; exact hz
private lemma eq_of_single_add_single_le_single {V : Type*} {x y v : V} {k : ℕ}
    (hle : Finsupp.single x 1 + Finsupp.single y 1 ≤ Finsupp.single v k) : x = v ∧ y = v := by
  refine ⟨by_contra fun h ↦ ?_, by_contra fun h ↦ ?_⟩
  · have := hle x
    simp only [add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h] at this; omega
  · have := hle y
    simp only [add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h] at this; omega
section InducedRestriction
variable {V R : Type*} [CommSemiring R]
/-- The edge ideal of `G` is a squarefree monomial ideal. -/
theorem edgeIdeal_isSquarefreeMonomialIdeal (G : SimpleGraph V) :
    MvPolynomial.IsSquarefreeMonomialIdeal (G.edgeIdeal R) := by
  rw [edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet]
  exact MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal R G.indepLowerSet
/-- The edge ideal of `G` is a monomial ideal. -/
theorem edgeIdeal_isMonomialIdeal (G : SimpleGraph V) :
    MvPolynomial.IsMonomialIdeal (G.edgeIdeal R) :=
  (G.edgeIdeal_isSquarefreeMonomialIdeal (R := R)).isMonomialIdeal
/-- Every edge ideal `G.edgeIdeal R` is contained in `MvPolynomial.idealOfVars V R`. -/
theorem edgeIdeal_le_idealOfVars_self (G : SimpleGraph V) :
    G.edgeIdeal R ≤ MvPolynomial.idealOfVars V R := by
  rw [edgeIdeal_def, Ideal.span_le]; rintro _ ⟨u, _, _, rfl⟩
  rw [SetLike.mem_coe, ← MvPolynomial.coordVarIdeal_univ, MvPolynomial.coordVarIdeal_def]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨u, Set.mem_univ u, rfl⟩)
private lemma isMonomialIdeal_stanleyReisnerIdeal_complex (K : AbstractSimplicialComplex V) :
    MvPolynomial.IsMonomialIdeal (K.stanleyReisnerIdeal R) := by
  rw [AbstractSimplicialComplex.stanleyReisnerIdeal_def]
  exact MvPolynomial.isMonomialIdeal_stanleyReisnerIdeal R K.faceIdeal
private lemma support_mapDomain_subtype {W : Set V} (b : W →₀ ℕ) :
    ((b.mapDomain (Subtype.val : W → V)).support : Set V) = Subtype.val '' (b.support : Set W) := by
  ext v; simp only [Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_image]
  refine ⟨fun hv ↦ ?_, fun ⟨w, hw, hrfl⟩ ↦ hrfl ▸ by
    rwa [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]⟩
  by_cases hvW : v ∈ W
  · refine ⟨⟨v, hvW⟩, ?_, rfl⟩
    rwa [show v = (⟨v, hvW⟩ : W).val from rfl,
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective] at hv
  · exact (hv (Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hvW))).elim
variable (R) in
/-- Over `[Nontrivial R]`, pulling back `G.oneDimComplex.stanleyReisnerIdeal R` along
`rename (Subtype.val : W → V)` yields `(G.induce W).oneDimComplex.stanleyReisnerIdeal R`. -/
theorem comap_rename_subtype_stanleyReisnerIdeal_oneDimComplex [Nontrivial R]
    (G : SimpleGraph V) (W : Set V) :
    Ideal.comap (MvPolynomial.rename (R := R) (Subtype.val : W → V))
        (G.oneDimComplex.stanleyReisnerIdeal R) =
      (G.induce W).oneDimComplex.stanleyReisnerIdeal R := by
  have h1 := MvPolynomial.isMonomialIdeal_comap_rename_subtype
    (isMonomialIdeal_stanleyReisnerIdeal_complex (R := R) G.oneDimComplex) W
  refine (h1.ext_iff (isMonomialIdeal_stanleyReisnerIdeal_complex (R := R) _)).mpr fun b ↦ ?_
  classical
  rw [Ideal.mem_comap, RingHom.coe_coe, MvPolynomial.rename_monomial,
    AbstractSimplicialComplex.stanleyReisnerIdeal_def,
    AbstractSimplicialComplex.stanleyReisnerIdeal_def, faceIdeal_oneDimComplex,
    faceIdeal_oneDimComplex, MvPolynomial.mem_stanleyReisnerIdeal_iff,
    MvPolynomial.mem_stanleyReisnerIdeal_iff]
  simp only [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton,
    forall_eq, mem_oneDimLowerSet_iff, support_mapDomain_subtype,
    Subtype.val_injective.encard_image]
  refine not_congr (and_congr_left fun _ ↦ ⟨fun hcl x hx y hy hne ↦
    hcl (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy) (fun h ↦ hne (Subtype.ext h)), ?_⟩)
  rintro hcl _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  exact hcl hx hy (fun h ↦ hne (congrArg Subtype.val h))
variable (R) in
/-- Over `[Nontrivial R]`, pulling back `(G.oneDimComplex.stanleyReisnerIdeal R) ^ n` along
`rename (Subtype.val : W → V)` yields `((G.induce W).oneDimComplex.stanleyReisnerIdeal R) ^ n`. -/
theorem comap_rename_subtype_stanleyReisnerIdeal_oneDimComplex_pow [Nontrivial R]
    (G : SimpleGraph V) (W : Set V) (n : ℕ) :
    Ideal.comap (MvPolynomial.rename (R := R) (Subtype.val : W → V))
        ((G.oneDimComplex.stanleyReisnerIdeal R) ^ n) =
      ((G.induce W).oneDimComplex.stanleyReisnerIdeal R) ^ n := by
  rw [MvPolynomial.comap_rename_subtype_pow
      (isMonomialIdeal_stanleyReisnerIdeal_complex (R := R) G.oneDimComplex) W n,
    comap_rename_subtype_stanleyReisnerIdeal_oneDimComplex]

end InducedRestriction

section EdgeIdealPowers
variable {V : Type*}
/-- Sum of `edgeSym2Exponent e` over a multiset `es : Multiset (Sym2 V)`. -/
noncomputable def edgeMultisetExponent (es : Multiset (Sym2 V)) : V →₀ ℕ :=
  (es.map edgeSym2Exponent).sum
/-- Definitional formula for `SimpleGraph.edgeMultisetExponent`. -/
lemma edgeMultisetExponent_def (es : Multiset (Sym2 V)) :
    edgeMultisetExponent es = (es.map edgeSym2Exponent).sum := rfl
@[simp, grind =] lemma edgeMultisetExponent_zero :
    edgeMultisetExponent (0 : Multiset (Sym2 V)) = 0 := rfl
@[simp, grind =] lemma edgeMultisetExponent_cons (e : Sym2 V) (es : Multiset (Sym2 V)) :
    edgeMultisetExponent (e ::ₘ es) = edgeSym2Exponent e + edgeMultisetExponent es := by
  simp [edgeMultisetExponent]
@[simp, grind =] lemma edgeMultisetExponent_singleton (e : Sym2 V) :
    edgeMultisetExponent ({e} : Multiset (Sym2 V)) = edgeSym2Exponent e := by
  simp [edgeMultisetExponent]
@[simp, grind =] lemma edgeMultisetExponent_add (es₁ es₂ : Multiset (Sym2 V)) :
    edgeMultisetExponent (es₁ + es₂) = edgeMultisetExponent es₁ + edgeMultisetExponent es₂ := by
  simp [edgeMultisetExponent]
/-- Total degree of `edgeMultisetExponent es` equals `2 * es.card`. -/
@[simp, grind =] theorem edgeMultisetExponent_sum_deg (es : Multiset (Sym2 V)) :
    (edgeMultisetExponent es).sum (fun _ k ↦ k) = 2 * es.card := by
  induction es using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => rw [edgeMultisetExponent_cons, finsupp_sum_add, sum_edgeSym2Exponent, ih,
      Multiset.card_cons]; omega
/-- If every `e ∈ es` lies in `G.edgeSet`, then `monomial (edgeMultisetExponent es) 1` lies in
`(G.edgeIdeal R) ^ es.card`. -/
theorem monomial_edgeMultisetExponent_mem_edgeIdeal_pow {R : Type*} [CommSemiring R]
    {G : SimpleGraph V} {es : Multiset (Sym2 V)} (hes : ∀ e ∈ es, e ∈ G.edgeSet) :
    MvPolynomial.monomial (edgeMultisetExponent es) (1 : R) ∈ (G.edgeIdeal R) ^ es.card := by
  induction es using Multiset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | cons e es ih =>
    rw [Multiset.card_cons, pow_succ, edgeMultisetExponent_cons, add_comm,
      show MvPolynomial.monomial (edgeMultisetExponent es + edgeSym2Exponent e) (1 : R) =
        MvPolynomial.monomial (edgeMultisetExponent es) 1 *
          MvPolynomial.monomial (edgeSym2Exponent e) 1 by
            rw [MvPolynomial.monomial_mul_monomial, mul_one]]
    refine Ideal.mul_mem_mul (ih fun x hx ↦ hes x (Multiset.mem_cons_of_mem hx)) ?_
    refine Sym2.ind (fun u v hadj ↦ ?_) e (hes e (Multiset.mem_cons_self e es))
    rw [show MvPolynomial.monomial (edgeSym2Exponent s(u, v)) (1 : R) =
      MvPolynomial.X u * MvPolynomial.X v by
        rw [edgeSym2Exponent_mk, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          mul_one]]
    exact mul_X_mem_edgeIdeal_of_adj R hadj
/-- **Monomial membership in powers of edge ideals**: over `[CommSemiring R] [Nontrivial R]`,
`monomial a 1 ∈ (G.edgeIdeal R) ^ n` iff `edgeMultisetExponent es ≤ a` for an `n`-element multiset
`es` of edges of `G`. -/
theorem monomial_mem_edgeIdeal_pow_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    {G : SimpleGraph V} {a : V →₀ ℕ} {n : ℕ} :
    MvPolynomial.monomial a (1 : R) ∈ (G.edgeIdeal R) ^ n ↔
      ∃ es : Multiset (Sym2 V), es.card = n ∧ (∀ e ∈ es, e ∈ G.edgeSet) ∧
        edgeMultisetExponent es ≤ a := by
  refine ⟨?_, fun ⟨es, hr, hes, hle⟩ ↦ hr ▸ MvPolynomial.monomial_one_mem_of_le hle
    (monomial_edgeMultisetExponent_mem_edgeIdeal_pow hes)⟩
  induction n generalizing a with
  | zero => intro _; exact ⟨0, rfl, by simp, bot_le⟩
  | succ n ih =>
    intro ha; rw [pow_succ] at ha
    have hmon := G.edgeIdeal_isMonomialIdeal (R := R)
    obtain ⟨α, hα, β, hβ, hle⟩ := ((hmon.pow n).mem_monomialUpperSet_mul_iff hmon).mp ha
    obtain ⟨es, hcard, hes, hesα⟩ := ih hα
    have hnot_ind : ¬ G.IsIndepSet (β.support : Set V) := by
      classical
      exact (mem_edgeIdeal_iff.mp hβ) β
        (by rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp)
    rw [isIndepSet_iff, Set.Pairwise] at hnot_ind; push Not at hnot_ind
    obtain ⟨u, hu, v, hv, hne, hadj⟩ := hnot_ind
    have huv_le : edgeSym2Exponent s(u, v) ≤ β := single_add_single_le_of_ne hne
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu))
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv))
    refine ⟨s(u, v) ::ₘ es, by simp [hcard], fun e he ↦
      (Multiset.mem_cons.mp he).elim (fun h ↦ h ▸ hadj) (hes e), ?_⟩
    rw [edgeMultisetExponent_cons, add_comm]; exact (add_le_add hesα huv_le).trans hle
/-- Minimal monomial exponents of `(G.edgeIdeal R) ^ n` are `edgeMultisetExponent es`
(`es.card = n`). -/
theorem mem_minimalMonomialExponents_edgeIdeal_pow_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    {G : SimpleGraph V} {n : ℕ} {b : V →₀ ℕ} :
    b ∈ MvPolynomial.minimalMonomialExponents ((G.edgeIdeal R) ^ n) ↔
      ∃ es : Multiset (Sym2 V), es.card = n ∧ (∀ e ∈ es, e ∈ G.edgeSet) ∧
        b = edgeMultisetExponent es := by
  constructor
  · intro hb
    obtain ⟨es, hcard, hes, hle⟩ := (monomial_mem_edgeIdeal_pow_iff (R := R)).mp hb.prop
    exact ⟨es, hcard, hes, (hb.eq_of_le
      (hcard ▸ monomial_edgeMultisetExponent_mem_edgeIdeal_pow hes) hle).symm⟩
  · rintro ⟨es, rfl, hes, rfl⟩
    refine ⟨monomial_edgeMultisetExponent_mem_edgeIdeal_pow hes, fun c hc hcle ↦ ?_⟩
    obtain ⟨es', hcard', _, hle'⟩ := (monomial_mem_edgeIdeal_pow_iff (R := R)).mp hc
    have hdeg1 : 2 * es.card ≤ c.sum (fun _ k ↦ k) := by simpa [hcard'] using finsupp_sum_mono hle'
    obtain ⟨d, hd⟩ := exists_add_of_le hcle
    have hds : d.sum (fun _ k ↦ k) = 0 := by
      have hsum := congrArg (fun f : V →₀ ℕ ↦ f.sum (fun _ k ↦ k)) hd
      rw [edgeMultisetExponent_sum_deg, finsupp_sum_add] at hsum; omega
    have hd0 : d = 0 := Finsupp.ext fun v ↦ by
      have := finsupp_apply_le_sum d v; simp only [zero_apply]; omega
    rw [hd, hd0, add_zero]

/-! #### Even/odd-indexed edges of walks and odd-walk augmentation -/
/-- Multiset of even-indexed (`1, 3, ...`, 0-based) edges along a walk `p`. -/
def Walk.evenEdges {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → Multiset (Sym2 V)
  | _, _, .nil => 0
  | _, _, .cons _ .nil => 0
  | _, _, .cons _ (.cons (u := x) (v := y) _ p) => s(x, y) ::ₘ p.evenEdges
/-- Multiset of odd-indexed (`0, 2, ...`, 0-based) edges along a walk `p`. -/
def Walk.oddEdges {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → Multiset (Sym2 V)
  | _, _, .nil => 0
  | _, _, .cons (u := u) (v := v) _ .nil => {s(u, v)}
  | _, _, .cons (u := u) (v := x) _ (.cons _ p) => s(u, x) ::ₘ p.oddEdges
@[simp] lemma Walk.evenEdges_nil {G : SimpleGraph V} (u : V) :
    (Walk.nil : G.Walk u u).evenEdges = 0 := rfl
@[simp] lemma Walk.evenEdges_cons_nil {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (Walk.cons h .nil).evenEdges = 0 := rfl
@[simp] lemma Walk.evenEdges_cons_cons {G : SimpleGraph V} {u x y v : V}
    (h₁ : G.Adj u x) (h₂ : G.Adj x y) (p : G.Walk y v) :
    (Walk.cons h₁ (.cons h₂ p)).evenEdges = s(x, y) ::ₘ p.evenEdges := rfl
@[simp] lemma Walk.oddEdges_nil {G : SimpleGraph V} (u : V) :
    (Walk.nil : G.Walk u u).oddEdges = 0 := rfl
@[simp] lemma Walk.oddEdges_cons_nil {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (Walk.cons h .nil).oddEdges = {s(u, v)} := rfl
@[simp] lemma Walk.oddEdges_cons_cons {G : SimpleGraph V} {u x y v : V}
    (h₁ : G.Adj u x) (h₂ : G.Adj x y) (p : G.Walk y v) :
    (Walk.cons h₁ (.cons h₂ p)).oddEdges = s(u, x) ::ₘ p.oddEdges := rfl
/-- Every edge in `p.oddEdges` belongs to `G.edgeSet`. -/
theorem Walk.oddEdges_subset_edgeSet {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {e : Sym2 V}, e ∈ p.oddEdges → e ∈ G.edgeSet
  | _, _, .nil, _, he => by simp at he
  | _, _, .cons h .nil, _, he => by simpa [mem_edgeSet] using (Multiset.mem_singleton.mp he) ▸ h
  | _, _, .cons h₁ (.cons _ p), _, he =>
    (Multiset.mem_cons.mp he).elim (fun h ↦ h ▸ h₁) (oddEdges_subset_edgeSet p)
/-- For an odd-length walk `p`, `p.oddEdges.card = p.evenEdges.card + 1`. -/
theorem Walk.oddEdges_card_of_odd {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), Odd p.length → p.oddEdges.card = p.evenEdges.card + 1
  | _, _, .nil, hodd => by simp at hodd
  | _, _, .cons _ .nil, _ => by simp
  | _, _, .cons _ (.cons _ p), hodd => by
    simp only [Walk.length_cons] at hodd; obtain ⟨k, hk⟩ := hodd
    simp [oddEdges_card_of_odd p ⟨k - 1, by omega⟩]
/-- For an odd-length walk `p : G.Walk u v`,
`edgeMultisetExponent p.oddEdges = edgeMultisetExponent p.evenEdges + single u 1 + single v 1`. -/
theorem Walk.edgeMultisetExponent_oddEdges_of_odd {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), Odd p.length →
      edgeMultisetExponent p.oddEdges =
        edgeMultisetExponent p.evenEdges + Finsupp.single u 1 + Finsupp.single v 1
  | _, _, .nil, hodd => by simp at hodd
  | _, _, .cons _ .nil, _ => by simp
  | _, _, .cons _ (.cons _ p), hodd => by
    simp only [Walk.length_cons] at hodd; obtain ⟨k, hk⟩ := hodd
    rw [oddEdges_cons_cons, evenEdges_cons_cons, edgeMultisetExponent_cons,
      edgeMultisetExponent_cons, edgeMultisetExponent_oddEdges_of_odd p ⟨k - 1, by omega⟩,
      edgeSym2Exponent_mk, edgeSym2Exponent_mk]
    ext z; simp only [add_apply]; omega
private lemma Walk.evenEdges_concat {G : SimpleGraph V} :
    ∀ {u v w : V} (p : G.Walk u v) (h : G.Adj v w),
      (Even p.length → (p.concat h).evenEdges = p.evenEdges) ∧
        (Odd p.length → (p.concat h).evenEdges = s(v, w) ::ₘ p.evenEdges)
  | _, _, _, .nil, _ => ⟨fun _ ↦ rfl, fun hodd ↦ by simp at hodd⟩
  | _, _, _, .cons _ .nil, _ => ⟨fun heven ↦ by simp at heven, fun _ ↦ rfl⟩
  | _, _, _, .cons _ (.cons _ p), h => by
    have ih := Walk.evenEdges_concat p h
    refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
    · simp only [Walk.length_cons] at heven; obtain ⟨k, hk⟩ := heven; simp [ih.1 ⟨k - 1, by omega⟩]
    · simp only [Walk.length_cons] at hodd; obtain ⟨k, hk⟩ := hodd
      simp [ih.2 ⟨k - 1, by omega⟩, Multiset.cons_swap]
/-- Reversing an odd-length walk preserves `Walk.evenEdges`. -/
theorem Walk.reverse_evenEdges_of_odd {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), Odd p.length → p.reverse.evenEdges = p.evenEdges
  | _, _, .nil, hodd => by simp at hodd
  | _, _, .cons _ .nil, _ => by simp
  | _, _, .cons h₁ (.cons h₂ p), hodd => by
    simp only [Walk.length_cons] at hodd; obtain ⟨k, hk⟩ := hodd
    have hp : Odd p.length := ⟨k - 1, by omega⟩
    have hprev : Odd p.reverse.length := by simpa using hp
    have heven : Even (p.reverse.concat h₂.symm).length := by
      rw [Walk.length_concat]; obtain ⟨j, hj⟩ := hprev; exact ⟨j + 1, by omega⟩
    rw [Walk.reverse_cons, Walk.reverse_cons, ← Walk.concat_eq_append, ← Walk.concat_eq_append,
      (Walk.evenEdges_concat _ h₁.symm).1 heven, (Walk.evenEdges_concat _ h₂.symm).2 hprev,
      reverse_evenEdges_of_odd p hp, evenEdges_cons_cons, Sym2.eq_swap]
/-- **Converse odd-walk augmentation**: an odd walk `p` with `p.evenEdges ≤ es` augments `es`. -/
theorem edge_mul_add_mem_edgeIdeal_pow_of_odd_walk {R : Type*} [CommSemiring R]
    {G : SimpleGraph V} {es : Multiset (Sym2 V)} (hes : ∀ e ∈ es, e ∈ G.edgeSet)
    {w y : V} (p : G.Walk w y) (hodd : Odd p.length) (hsub : p.evenEdges ≤ es) :
    MvPolynomial.monomial (edgeMultisetExponent es + Finsupp.single w 1 + Finsupp.single y 1)
        (1 : R) ∈ (G.edgeIdeal R) ^ (es.card + 1) := by
  classical
  let es' : Multiset (Sym2 V) := (es - p.evenEdges) + p.oddEdges
  have hcard : es'.card = es.card + 1 := by
    have := Multiset.card_le_card hsub
    rw [Multiset.card_add, Multiset.card_sub hsub, p.oddEdges_card_of_odd hodd]; omega
  have hexp : edgeMultisetExponent es' =
      edgeMultisetExponent es + Finsupp.single w 1 + Finsupp.single y 1 := by
    simp only [es', edgeMultisetExponent_add, p.edgeMultisetExponent_oddEdges_of_odd hodd]
    rw [← add_assoc, ← add_assoc, ← edgeMultisetExponent_add, Multiset.sub_add_cancel hsub]
  rw [← hexp, ← hcard]
  exact monomial_edgeMultisetExponent_mem_edgeIdeal_pow fun e he ↦ (Multiset.mem_add.mp he).elim
    (fun h ↦ hes e (Multiset.mem_of_le (Multiset.sub_le_self es p.evenEdges) h))
    (fun h ↦ p.oddEdges_subset_edgeSet h)
private lemma exists_mem_of_edgeMultisetExponent_pos {es : Multiset (Sym2 V)} {x : V}
    (hx : 0 < edgeMultisetExponent es x) : ∃ y : V, s(x, y) ∈ es := by
  induction es using Multiset.induction_on with
  | empty => simp at hx
  | cons e es ih =>
    rw [edgeMultisetExponent_cons, add_apply] at hx
    by_cases h1 : 0 < edgeSym2Exponent e x
    · refine Sym2.ind (fun u v h1 ↦ ?_) e h1
      rw [edgeSym2Exponent_mk, add_apply] at h1
      by_cases hxu : x = u
      · subst hxu; exact ⟨v, Multiset.mem_cons_self _ _⟩
      · by_cases hxv : x = v
        · subst hxv; exact ⟨u, by rw [Sym2.eq_swap]; exact Multiset.mem_cons_self _ _⟩
        · simp [Finsupp.single_eq_of_ne hxu, Finsupp.single_eq_of_ne hxv] at h1
    · obtain ⟨y, hy⟩ := ih (by omega); exact ⟨y, Multiset.mem_cons_of_mem hy⟩
private lemma exists_odd_walk_of_edge_multiset_le {G : SimpleGraph V} :
    ∀ (m : ℕ) (red blue : Multiset (Sym2 V)), red.card = m → red.card < blue.card →
      (∀ e ∈ red, e ∈ G.edgeSet) → (∀ e ∈ blue, e ∈ G.edgeSet) →
      ∀ (v : V →₀ ℕ), edgeMultisetExponent blue ≤ edgeMultisetExponent red + v →
        ∃ (w y : V) (p : G.Walk w y),
          Finsupp.single w 1 + Finsupp.single y 1 ≤ v ∧ Odd p.length ∧ p.evenEdges ≤ red := by
  classical
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro red blue hrcard hlt hred hblue v hle
    have hgt : ∃ w : V, edgeMultisetExponent red w < edgeMultisetExponent blue w := by
      by_contra hnot; push Not at hnot
      have hrb : edgeMultisetExponent blue ≤ edgeMultisetExponent red := hnot
      have := finsupp_sum_mono hrb; simp only [edgeMultisetExponent_sum_deg] at this; omega
    obtain ⟨w, hwgt⟩ := hgt
    have hvw : 1 ≤ v w := by have := hle w; rw [add_apply] at this; omega
    obtain ⟨x₁, hx₁_mem⟩ :=
      exists_mem_of_edgeMultisetExponent_pos (by omega : 0 < edgeMultisetExponent blue w)
    have hadj₁ : G.Adj w x₁ := hblue s(w, x₁) hx₁_mem
    by_cases hvx₁ : 1 ≤ v x₁
    · exact ⟨w, x₁, Walk.cons hadj₁ .nil, single_add_single_le_of_ne hadj₁.ne hvw hvx₁,
        ⟨0, rfl⟩, by simp⟩
    · have hbx₁ : 1 ≤ edgeMultisetExponent blue x₁ := by
        rw [(Multiset.cons_erase hx₁_mem).symm, edgeMultisetExponent_cons, edgeSym2Exponent_mk,
          add_apply, add_apply, Finsupp.single_eq_same]; omega
      obtain ⟨x₂, hx₂_mem⟩ := exists_mem_of_edgeMultisetExponent_pos
        (by have := hle x₁; rw [add_apply] at this; omega : 0 < edgeMultisetExponent red x₁)
      have hadj₂ : G.Adj x₁ x₂ := hred s(x₁, x₂) hx₂_mem
      let red' := red.erase s(x₁, x₂); let blue' := blue.erase s(w, x₁)
      have hred_eq : s(x₁, x₂) ::ₘ red' = red := Multiset.cons_erase hx₂_mem
      have hblue_eq : s(w, x₁) ::ₘ blue' = blue := Multiset.cons_erase hx₁_mem
      have hrcard' : red'.card < m := by
        have := congrArg Multiset.card hred_eq; rw [Multiset.card_cons, hrcard] at this; omega
      have hlt' : red'.card < blue'.card := by
        have h1 := congrArg Multiset.card hred_eq; have h2 := congrArg Multiset.card hblue_eq
        rw [Multiset.card_cons] at h1 h2; omega
      let v' : V →₀ ℕ := (v - Finsupp.single w 1) + Finsupp.single x₂ 1
      have hle' : edgeMultisetExponent blue' ≤ edgeMultisetExponent red' + v' := fun z ↦ by
        have h1 := congrArg (fun f : V →₀ ℕ ↦ f z)
          (by rw [← hblue_eq, edgeMultisetExponent_cons, edgeSym2Exponent_mk] :
            edgeMultisetExponent blue =
              Finsupp.single w 1 + Finsupp.single x₁ 1 + edgeMultisetExponent blue')
        have h2 := congrArg (fun f : V →₀ ℕ ↦ f z)
          (by rw [← hred_eq, edgeMultisetExponent_cons, edgeSym2Exponent_mk] :
            edgeMultisetExponent red =
              Finsupp.single x₁ 1 + Finsupp.single x₂ 1 + edgeMultisetExponent red')
        have hv_eq := congrArg (fun f : V →₀ ℕ ↦ f z)
          (add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hvw))
        have hle_z := hle z
        simp only [v', add_apply] at h1 h2 hv_eq hle_z ⊢; omega
      obtain ⟨u₁, u₂, q, huq, hqodd, hqeven⟩ := ih red'.card hrcard' red' blue' rfl hlt'
        (fun e he ↦ hred e (Multiset.mem_of_mem_erase he))
        (fun e he ↦ hblue e (Multiset.mem_of_mem_erase he)) v' hle'
      by_cases hsub : Finsupp.single u₁ 1 + Finsupp.single u₂ 1 ≤ v - Finsupp.single w 1
      · exact ⟨u₁, u₂, q, hsub.trans tsub_le_self, hqodd, hqeven.trans (Multiset.erase_le _ _)⟩
      · have hx₂_eq : u₁ = x₂ ∨ u₂ = x₂ := by
          have hnot : ¬ ∀ z : V, (Finsupp.single u₁ 1 + Finsupp.single u₂ 1 : V →₀ ℕ) z ≤
              (v - Finsupp.single w 1 : V →₀ ℕ) z := hsub
          push Not at hnot; obtain ⟨z, hz⟩ := hnot
          have hzx₂ : z = x₂ := by_contra fun hne ↦ by
            have h1 := huq z
            simp only [v', add_apply, Finsupp.single_eq_of_ne hne, add_zero] at h1
            simp only [add_apply] at hz; omega
          subst hzx₂; by_contra hne; push Not at hne
          simp only [add_apply, Finsupp.single_eq_of_ne (Ne.symm hne.1),
            Finsupp.single_eq_of_ne (Ne.symm hne.2), add_zero] at hz; omega
        have hprep : ∀ (u : V) (r : G.Walk x₂ u), Odd r.length → r.evenEdges ≤ red' →
            Finsupp.single u 1 ≤ v - Finsupp.single w 1 →
            ∃ (w' y' : V) (p : G.Walk w' y'),
              Finsupp.single w' 1 + Finsupp.single y' 1 ≤ v ∧ Odd p.length ∧ p.evenEdges ≤ red :=
          fun u r hrodd hreven hule ↦ ⟨w, u, Walk.cons hadj₁ (.cons hadj₂ r),
            (add_le_add_right hule _).trans_eq
              (add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hvw)),
            let ⟨k, hk⟩ := hrodd; ⟨k + 1, by simp [hk]; omega⟩,
            by rw [Walk.evenEdges_cons_cons, ← hred_eq]; exact Multiset.cons_le_cons _ hreven⟩
        rcases hx₂_eq with rfl | rfl
        · exact hprep u₂ q hqodd hqeven fun z ↦ by
            have h1 := huq z; simp only [v', add_apply] at h1 ⊢; omega
        · exact hprep u₁ q.reverse (by simpa using hqodd)
            (q.reverse_evenEdges_of_odd hqodd ▸ hqeven) fun z ↦ by
              have h1 := huq z; simp only [v', add_apply] at h1 ⊢; omega
/-- **Banerjee / Chu–Herzog–Lu odd-walk augmentation lemma**: membership of
`monomial (edgeMultisetExponent es + v) 1` in `(G.edgeIdeal R) ^ (es.card + 1)` yields an odd walk
between two vertices of `v` whose even-indexed edges lie in `es`. -/
theorem exists_odd_walk_of_edge_mul_mem_edgeIdeal_pow {R : Type*} [CommSemiring R] [Nontrivial R]
    {G : SimpleGraph V} {es : Multiset (Sym2 V)} (hes : ∀ e ∈ es, e ∈ G.edgeSet) {v : V →₀ ℕ}
    (hmem : MvPolynomial.monomial (edgeMultisetExponent es + v) (1 : R) ∈
      (G.edgeIdeal R) ^ (es.card + 1)) :
    ∃ (w y : V) (p : G.Walk w y),
      Finsupp.single w 1 + Finsupp.single y 1 ≤ v ∧ Odd p.length ∧ p.evenEdges ≤ es := by
  obtain ⟨blue, hcard, hblue, hle⟩ := (monomial_mem_edgeIdeal_pow_iff (R := R)).mp hmem
  exact exists_odd_walk_of_edge_multiset_le es.card es blue rfl (by omega) hes hblue v hle

end EdgeIdealPowers

/-! ### 4. Squarefree remainder, bipartite vanishing, and Herzog–Hibi equivalence -/

section CriticalExponentsEdgeIdealPowers
variable {V K : Type*} [CommRing K]
/-- **Squarefree remainder theorem**: any good decomposition `a = b + c` of a `0`-th critical
exponent of `(G.edgeIdeal K) ^ n` has `monomialOrder < n`, `c` squarefree, and `c.support` indep. -/
theorem isSquarefree_of_isGoodDecomposition_isZeroCriticalExponent [IsReduced K] [Nontrivial K]
    {G : SimpleGraph V} {n : ℕ} {a b c : V →₀ ℕ}
    (ha : MvPolynomial.IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a)
    (hgood : MvPolynomial.IsGoodDecomposition (G.edgeIdeal K) a b c) :
    MvPolynomial.monomialOrder (G.edgeIdeal K) a < n ∧
      (∀ v : V, c v ≤ 1) ∧ G.IsIndepSet (c.support : Set V) := by
  have hI_mon := G.edgeIdeal_isMonomialIdeal (R := K)
  have hI_le := G.edgeIdeal_le_idealOfVars_self (R := K)
  have hm_lt := MvPolynomial.monomialOrder_lt_of_isZeroCriticalExponent hI_mon hI_le ha
  set m := MvPolynomial.monomialOrder (G.edgeIdeal K) a
  obtain ⟨rfl, hbmin⟩ := hgood
  obtain ⟨es, hcard, hes, rfl⟩ := (mem_minimalMonomialExponents_edgeIdeal_pow_iff (R := K)).mp hbmin
  have hnot_succ : MvPolynomial.monomial (edgeMultisetExponent es + c) (1 : K) ∉
      (G.edgeIdeal K) ^ (m + 1) := by
    rw [MvPolynomial.monomial_mem_pow_iff_le_monomialOrder hI_le]; omega
  refine ⟨hm_lt, fun v ↦ ?_, fun u hu w hw hne hadj ↦ ?_⟩
  · by_contra hgt
    obtain ⟨k, hk⟩ := ((MvPolynomial.isZeroCriticalExponent_iff (hI_mon.pow n)).mp ha).2 v
    have hmem_m1 : MvPolynomial.monomial (edgeMultisetExponent es + (c + Finsupp.single v k))
        (1 : K) ∈ (G.edgeIdeal K) ^ (es.card + 1) := by
      rw [hcard, ← add_assoc]; exact Ideal.pow_le_pow_right (by omega : m + 1 ≤ n) hk
    obtain ⟨w, y, p, hwy, hodd, heven⟩ := exists_odd_walk_of_edge_mul_mem_edgeIdeal_pow hes hmem_m1
    have hwy_c : Finsupp.single w 1 + Finsupp.single y 1 ≤ c := fun z ↦ by
      by_cases hzv : z = v
      · subst hzv
        have h1 : (Finsupp.single w 1 : V →₀ ℕ) z ≤ 1 := by by_cases h : w = z <;> simp [h]
        have h2 : (Finsupp.single y 1 : V →₀ ℕ) z ≤ 1 := by by_cases h : y = z <;> simp [h]
        rw [add_apply]; omega
      · have hz := hwy z
        simp only [add_apply, Finsupp.single_eq_of_ne hzv, add_zero] at hz ⊢; exact hz
    have haug := edge_mul_add_mem_edgeIdeal_pow_of_odd_walk (R := K) hes p hodd heven
    rw [hcard, add_assoc] at haug
    exact hnot_succ (MvPolynomial.monomial_one_mem_of_le (add_le_add_right hwy_c _) haug)
  · have huv_le := single_add_single_le_of_ne hne
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu))
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hw))
    have haug := edge_mul_add_mem_edgeIdeal_pow_of_odd_walk (R := K) hes
      (Walk.cons hadj .nil) ⟨0, rfl⟩ (by simp)
    rw [hcard, add_assoc] at haug
    exact hnot_succ (MvPolynomial.monomial_one_mem_of_le (add_le_add_right huv_le _) haug)
/-- **Bipartite vanishing theorem**: if `G` is bipartite, `(G.edgeIdeal K) ^ n` has no
`0`-th critical exponents for any `n : ℕ`. -/
theorem not_isZeroCriticalExponent_edgeIdeal_pow_of_isBipartite [Nonempty V] [IsReduced K]
    [Nontrivial K] {G : SimpleGraph V} (hbip : G.IsBipartite) {n : ℕ}
    (a : V →₀ ℕ) : ¬ MvPolynomial.IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a := by
  intro ha
  have hI_mon := G.edgeIdeal_isMonomialIdeal (R := K)
  have hI_le := G.edgeIdeal_le_idealOfVars_self (R := K)
  obtain ⟨b, c, hgood⟩ := MvPolynomial.exists_isGoodDecomposition hI_le a
  have ⟨hm_lt, _, _⟩ := isSquarefree_of_isGoodDecomposition_isZeroCriticalExponent ha hgood
  set m := MvPolynomial.monomialOrder (G.edgeIdeal K) a
  obtain ⟨rfl, hbmin⟩ := hgood
  obtain ⟨es, hcard, hes, rfl⟩ := (mem_minimalMonomialExponents_edgeIdeal_pow_iff (R := K)).mp hbmin
  have hnot_succ : MvPolynomial.monomial (edgeMultisetExponent es + c) (1 : K) ∉
      (G.edgeIdeal K) ^ (m + 1) := by
    rw [MvPolynomial.monomial_mem_pow_iff_le_monomialOrder hI_le]; omega
  obtain ⟨_, hall⟩ := (MvPolynomial.isZeroCriticalExponent_iff (hI_mon.pow n)).mp ha
  by_cases hc0 : c = 0
  · subst hc0; obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨k, hk⟩ := hall v₀; rw [add_zero] at hk
    have hmem_m1 : MvPolynomial.monomial (edgeMultisetExponent es + Finsupp.single v₀ k) (1 : K) ∈
        (G.edgeIdeal K) ^ (es.card + 1) :=
      hcard.symm ▸ Ideal.pow_le_pow_right (by omega : m + 1 ≤ n) hk
    obtain ⟨_, _, p, hwy, hodd, _⟩ := exists_odd_walk_of_edge_mul_mem_edgeIdeal_pow hes hmem_m1
    obtain ⟨rfl, rfl⟩ := eq_of_single_add_single_le_single hwy
    exact (Nat.not_even_iff_odd.mpr hodd) (isBipartite_iff_forall_walk_even.mp hbip _ p)
  · obtain ⟨v₀, hv₀⟩ := Finsupp.support_nonempty_iff.mpr hc0; obtain ⟨k, hk⟩ := hall v₀
    have hmem_m1 : MvPolynomial.monomial (edgeMultisetExponent es + (c + Finsupp.single v₀ k))
        (1 : K) ∈ (G.edgeIdeal K) ^ (es.card + 1) := by
      rw [hcard, ← add_assoc]; exact Ideal.pow_le_pow_right (by omega : m + 1 ≤ n) hk
    obtain ⟨w, y, p, hwy, hodd, heven⟩ := exists_odd_walk_of_edge_mul_mem_edgeIdeal_pow hes hmem_m1
    have hwne : w ≠ y := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (isBipartite_iff_forall_walk_even.mp hbip w p)
    have hwy_c := single_add_single_le_of_add_single_le hwne
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv₀)) hwy
    have haug := edge_mul_add_mem_edgeIdeal_pow_of_odd_walk (R := K) hes p hodd heven
    rw [hcard, add_assoc] at haug
    exact hnot_succ (MvPolynomial.monomial_one_mem_of_le (add_le_add_right hwy_c _) haug)
/-- A simple graph `G` has a dominating triangle if some triangle `{a, b, c}` dominates `V`. -/
def HasDominatingTriangle (G : SimpleGraph V) : Prop :=
  ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧
    ∀ v : V, G.Adj v a ∨ G.Adj v b ∨ G.Adj v c
/-- Definitional formula for `SimpleGraph.HasDominatingTriangle`. -/
lemma hasDominatingTriangle_def (G : SimpleGraph V) :
    G.HasDominatingTriangle =
      (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧
        ∀ v : V, G.Adj v a ∨ G.Adj v b ∨ G.Adj v c) := rfl
@[simp, grind =] lemma hasDominatingTriangle_iff {G : SimpleGraph V} :
    G.HasDominatingTriangle ↔
      ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧
        ∀ v : V, G.Adj v a ∨ G.Adj v b ∨ G.Adj v c := Iff.rfl
private lemma edgeMultisetExponent_replicate (k : ℕ) (e : Sym2 V) :
    edgeMultisetExponent (Multiset.replicate k e) = k • edgeSym2Exponent e := by
  induction k with | zero => simp | succ _ ih =>
    rw [Multiset.replicate_succ, edgeMultisetExponent_cons, ih, succ_nsmul']
private lemma nsmul_single_one_apply (k : ℕ) (t z : V) :
    k * (Finsupp.single t 1 : V →₀ ℕ) z = (Finsupp.single t k) z := by
  by_cases hzt : z = t
  · subst hzt; simp
  · simp [Finsupp.single_eq_of_ne hzt]
/-- **Herzog–Hibi sufficiency**: if `G.HasDominatingTriangle` and `2 ≤ n`, `(G.edgeIdeal K) ^ n`
has a `0`-th critical exponent of degree `2 * n - 1`. -/
theorem exists_isZeroCriticalExponent_edgeIdeal_pow_of_hasDominatingTriangle [IsReduced K]
    [Nontrivial K] {G : SimpleGraph V} (htri : G.HasDominatingTriangle) {n : ℕ} (hn : 2 ≤ n) :
    ∃ a : V →₀ ℕ,
      MvPolynomial.IsZeroCriticalExponent ((G.edgeIdeal K) ^ n) a ∧
        a.sum (fun _ k ↦ k) = 2 * n - 1 := by
  obtain ⟨u, v, w, huv, hvw, huw, hdom⟩ := htri
  let a : V →₀ ℕ := Finsupp.single u (n - 1) + Finsupp.single v (n - 1) + Finsupp.single w 1
  have hadeg : a.sum (fun _ k ↦ k) = 2 * n - 1 := by
    simp only [a, finsupp_sum_add]
    rw [Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    omega
  refine ⟨a, (MvPolynomial.isZeroCriticalExponent_iff
    ((G.edgeIdeal_isMonomialIdeal (R := K)).pow n)).mpr ⟨fun ha_mem ↦ ?_, fun x ↦ ⟨1, ?_⟩⟩, hadeg⟩
  · obtain ⟨es, hcard, _, hle⟩ := (monomial_mem_edgeIdeal_pow_iff (R := K)).mp ha_mem
    have := finsupp_sum_mono hle; rw [edgeMultisetExponent_sum_deg, hcard, hadeg] at this; omega
  · have hstep : ∀ {p q : V}, G.Adj x p → G.Adj q w → (p = u ∧ q = v ∨ p = v ∧ q = u) →
        MvPolynomial.monomial (a + Finsupp.single x 1) (1 : K) ∈ (G.edgeIdeal K) ^ n := by
      intro p q hxp hqw hpq
      let es : Multiset (Sym2 V) := s(x, p) ::ₘ s(q, w) ::ₘ Multiset.replicate (n - 2) s(u, v)
      have hcard : es.card = n := by simp [es]; omega
      have hes : ∀ e ∈ es, e ∈ G.edgeSet := fun e he ↦ by
        simp only [es, Multiset.mem_cons, Multiset.mem_replicate] at he
        rcases he with rfl | rfl | ⟨_, rfl⟩ <;> assumption
      have hexp : edgeMultisetExponent es = a + Finsupp.single x 1 := by
        simp only [es, edgeMultisetExponent_cons, edgeMultisetExponent_replicate,
          edgeSym2Exponent_mk, a]
        ext z; simp only [add_apply, smul_apply, smul_eq_mul, mul_add,
          nsmul_single_one_apply]
        have hadd : ∀ t : V, (Finsupp.single t (n - 2) : V →₀ ℕ) z + (Finsupp.single t 1) z =
            (Finsupp.single t (n - 1)) z := fun t ↦ by
          by_cases hzt : z = t
          · subst hzt; simp; omega
          · simp [Finsupp.single_eq_of_ne hzt]
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (have := hadd p; have := hadd q; omega)
      rw [← hexp, ← hcard]; exact monomial_edgeMultisetExponent_mem_edgeIdeal_pow hes
    rcases hdom x with hxu | hxv | hxw
    · exact hstep hxu hvw (Or.inl ⟨rfl, rfl⟩)
    · exact hstep hxv huw (Or.inr ⟨rfl, rfl⟩)
    · let es : Multiset (Sym2 V) := s(x, w) ::ₘ Multiset.replicate (n - 1) s(u, v)
      have hcard : es.card = n := by simp [es]; omega
      have hes : ∀ e ∈ es, e ∈ G.edgeSet := fun e he ↦ by
        simp only [es, Multiset.mem_cons, Multiset.mem_replicate] at he
        rcases he with rfl | ⟨_, rfl⟩ <;> assumption
      have hexp : edgeMultisetExponent es = a + Finsupp.single x 1 := by
        simp only [es, edgeMultisetExponent_cons, edgeMultisetExponent_replicate,
          edgeSym2Exponent_mk, a]
        ext z; simp only [add_apply, smul_apply, smul_eq_mul, mul_add,
          nsmul_single_one_apply]; omega
      rw [← hexp, ← hcard]; exact monomial_edgeMultisetExponent_mem_edgeIdeal_pow hes
private lemma odd_walk_evenEdges_le_singleton {G : SimpleGraph V} {u v x y : V}
    {p : G.Walk x y} (hodd : Odd p.length) (hsub : p.evenEdges ≤ {s(u, v)}) :
    G.Adj x y ∨ (G.Adj x u ∧ G.Adj v y) ∨ (G.Adj x v ∧ G.Adj u y) := by
  cases p with
  | nil => simp at hodd
  | @cons _ a _ h₁ q =>
    cases q with
    | nil => exact Or.inl h₁
    | @cons _ b _ h₂ r =>
      cases r with
      | nil => simp only [Walk.length_cons, Walk.length_nil] at hodd; exact absurd hodd (by decide)
      | @cons _ c _ h₃ s =>
        cases s with
        | nil =>
          rw [Walk.evenEdges_cons_cons, Walk.evenEdges_cons_nil] at hsub
          rcases Sym2.eq_iff.mp (Multiset.mem_singleton.mp
            (Multiset.mem_of_le hsub (Multiset.mem_cons_self _ _))) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨h₁, h₃⟩)
          · exact Or.inr (Or.inr ⟨h₁, h₃⟩)
        | cons _ _ =>
          have hcard := Multiset.card_le_card hsub
          simp only [Walk.evenEdges_cons_cons, Multiset.card_cons, Multiset.card_singleton] at hcard
          omega
private lemma edgeIdeal_sq_order_ne_zero [Nonempty V] [Nontrivial K]
    {G : SimpleGraph V} {c : V →₀ ℕ} (hcind : G.IsIndepSet (c.support : Set V))
    (hall : ∀ v : V, ∃ k : ℕ, MvPolynomial.monomial (c + Finsupp.single v k) (1 : K) ∈
      (G.edgeIdeal K) ^ 2) : False := by
  have h1 : ∀ {v : V} {k : ℕ}, MvPolynomial.monomial (c + Finsupp.single v k) (1 : K) ∈
      (G.edgeIdeal K) ^ 2 → ∃ x y, G.Adj x y ∧
        Finsupp.single x 1 + Finsupp.single y 1 ≤ c + Finsupp.single v k := fun hk ↦ by
    obtain ⟨es₁, hc₁, hes₁, hle₁⟩ := (monomial_mem_edgeIdeal_pow_iff (R := K)).mp
      (Ideal.pow_le_pow_right (by decide : 1 ≤ 2) hk)
    obtain ⟨e, rfl⟩ := Multiset.card_eq_one.mp hc₁
    refine Sym2.ind (fun x y hadj hle₁ ↦ ⟨x, y, hadj, ?_⟩) e
      (hes₁ e (Multiset.mem_singleton_self e)) hle₁
    simpa [edgeMultisetExponent_singleton, edgeSym2Exponent_mk] using hle₁
  by_cases hc0 : c = 0
  · subst hc0; obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨_, hk⟩ := hall v₀
    obtain ⟨x, y, hadj, hle⟩ := h1 hk; rw [zero_add] at hle
    obtain ⟨rfl, rfl⟩ := eq_of_single_add_single_le_single hle; exact G.irrefl hadj
  · obtain ⟨v₀, hv₀⟩ := Finsupp.support_nonempty_iff.mpr hc0; obtain ⟨_, hk⟩ := hall v₀
    obtain ⟨x, y, hadj, hle⟩ := h1 hk
    have hxy := single_add_single_le_of_add_single_le hadj.ne
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv₀)) hle
    have hpos : ∀ t : V, (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ) t ≥ 1 →
        t ∈ (c.support : Set V) := fun t ht ↦
      Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_lt_of_le ht (hxy t))))
    exact hcind (hpos x (by simp)) (hpos y (by simp)) hadj.ne hadj
/-- **Herzog–Hibi dominating-triangle equivalence**: `(G.edgeIdeal K) ^ 2` admits a `0`-th critical
exponent if and only if `G.HasDominatingTriangle`. -/
theorem exists_isZeroCriticalExponent_edgeIdeal_sq_iff_hasDominatingTriangle [Nonempty V]
    [IsReduced K] [Nontrivial K] {G : SimpleGraph V} :
    (∃ a : V →₀ ℕ, MvPolynomial.IsZeroCriticalExponent ((G.edgeIdeal K) ^ 2) a) ↔
      G.HasDominatingTriangle := by
  refine ⟨?_, fun h ↦ let ⟨a, ha, _⟩ :=
    exists_isZeroCriticalExponent_edgeIdeal_pow_of_hasDominatingTriangle (K := K) h (le_refl 2)
    ⟨a, ha⟩⟩
  rintro ⟨a, ha⟩
  have hI_mon := G.edgeIdeal_isMonomialIdeal (R := K)
  have hI_le := G.edgeIdeal_le_idealOfVars_self (R := K)
  obtain ⟨b, c, hgood⟩ := MvPolynomial.exists_isGoodDecomposition hI_le a
  have ⟨hm_lt, hcsqf, hcind⟩ := isSquarefree_of_isGoodDecomposition_isZeroCriticalExponent ha hgood
  set m := MvPolynomial.monomialOrder (G.edgeIdeal K) a
  obtain ⟨rfl, hbmin⟩ := hgood
  obtain ⟨es, hcard, hes, rfl⟩ := (mem_minimalMonomialExponents_edgeIdeal_pow_iff (R := K)).mp hbmin
  obtain ⟨_, hall⟩ := (MvPolynomial.isZeroCriticalExponent_iff (hI_mon.pow 2)).mp ha
  have hnot_succ : MvPolynomial.monomial (edgeMultisetExponent es + c) (1 : K) ∉
      (G.edgeIdeal K) ^ (m + 1) := by
    rw [MvPolynomial.monomial_mem_pow_iff_le_monomialOrder hI_le]; omega
  have hm_eq1 : m = 1 := by_contra fun hne1 ↦ by
    have hes0 : es = 0 := Multiset.card_eq_zero.mp (hcard.trans (by omega : m = 0))
    subst hes0; rw [edgeMultisetExponent_zero, zero_add] at hall
    exact edgeIdeal_sq_order_ne_zero hcind hall
  obtain ⟨e, rfl⟩ := Multiset.card_eq_one.mp (hcard.trans hm_eq1)
  refine Sym2.ind (fun u v huv ha hnot_succ hall hes hcard ↦ ?_) e
    (hes e (Multiset.mem_singleton_self e)) ha hnot_succ hall hes hcard
  have hmem_c_adj : ∀ w ∈ c.support, G.Adj w u ∧ G.Adj w v := fun w hw ↦ by
    obtain ⟨k, hk⟩ := hall w
    obtain ⟨x, y, p, hxy, hodd, heven⟩ := exists_odd_walk_of_edge_mul_mem_edgeIdeal_pow hes
      (by simpa [add_assoc] using hk : MvPolynomial.monomial
        (edgeMultisetExponent {s(u, v)} + (c + Finsupp.single w k)) (1 : K) ∈
        (G.edgeIdeal K) ^ (({s(u, v)} : Multiset (Sym2 V)).card + 1))
    have hxy_eq : x = y := by_contra fun hne ↦ by
      have hle_c := single_add_single_le_of_add_single_le hne
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hw)) hxy
      have haug := edge_mul_add_mem_edgeIdeal_pow_of_odd_walk (R := K) hes p hodd heven
      rw [Multiset.card_singleton, add_assoc] at haug; rw [hm_eq1] at hnot_succ
      exact hnot_succ (MvPolynomial.monomial_one_mem_of_le (add_le_add_right hle_c _) haug)
    subst hxy_eq
    have hxw : x = w := by_contra fun hne ↦ by
      have h1 := hxy x; have := hcsqf x
      simp only [add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
        add_zero] at h1; omega
    subst hxw
    rcases odd_walk_evenEdges_le_singleton hodd heven with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (G.irrefl h).elim
    · exact ⟨h1, h2.symm⟩
    · exact ⟨h2.symm, h1⟩
  have hc_ne : c ≠ 0 := by
    rintro rfl; obtain ⟨k, hk⟩ := hall u; rw [add_zero] at hk
    obtain ⟨_, _, _, hxy, hodd, heven⟩ := exists_odd_walk_of_edge_mul_mem_edgeIdeal_pow hes
      (by simpa using hk : MvPolynomial.monomial
        (edgeMultisetExponent {s(u, v)} + Finsupp.single u k) (1 : K) ∈
        (G.edgeIdeal K) ^ (({s(u, v)} : Multiset (Sym2 V)).card + 1))
    obtain ⟨rfl, rfl⟩ := eq_of_single_add_single_le_single hxy
    rcases odd_walk_evenEdges_le_singleton hodd heven with h | ⟨h, _⟩ | ⟨_, h⟩ <;> exact G.irrefl h
  obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hc_ne
  have ⟨hwu, hwv⟩ := hmem_c_adj w hw
  have hc_eq : c = Finsupp.single w 1 := Finsupp.ext fun z ↦ by
    by_cases hzw : z = w
    · subst hzw
      have := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hw)
      have := hcsqf z; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hzw]; by_contra hne0
      have ⟨_, hzv⟩ := hmem_c_adj z (Finsupp.mem_support_iff.mpr hne0)
      have hle2 : edgeMultisetExponent (s(w, u) ::ₘ {s(z, v)}) ≤
          edgeMultisetExponent {s(u, v)} + c := fun t ↦ by
        simp only [edgeMultisetExponent_cons, edgeMultisetExponent_singleton, edgeSym2Exponent_mk,
          add_apply]
        have h1 := single_add_single_le_of_ne (Ne.symm hzw)
          (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hw))
          (Nat.one_le_iff_ne_zero.mpr hne0) t
        rw [add_apply] at h1; omega
      rw [hm_eq1] at hnot_succ
      exact hnot_succ ((monomial_mem_edgeIdeal_pow_iff (R := K)).mpr ⟨s(w, u) ::ₘ {s(z, v)},
        by simp, fun _ he' ↦ (Multiset.mem_cons.mp he').elim (fun h ↦ h ▸ hwu)
          (fun h ↦ (Multiset.mem_singleton.mp h) ▸ hzv), hle2⟩)
  refine ⟨u, v, w, huv, hwv.symm, hwu.symm, fun z ↦ ?_⟩
  by_cases hzu : z = u
  · exact Or.inr (Or.inl (hzu ▸ huv))
  · by_cases hzv : z = v
    · exact Or.inl (hzv ▸ huv.symm)
    · by_cases hzw : z = w
      · exact Or.inl (hzw ▸ hwu)
      · obtain ⟨k, hk⟩ := hall z; rw [hc_eq] at hk
        obtain ⟨x, y, _, hxy, hodd, heven⟩ := exists_odd_walk_of_edge_mul_mem_edgeIdeal_pow hes
          (by simpa [add_assoc] using hk : MvPolynomial.monomial
            (edgeMultisetExponent {s(u, v)} + (Finsupp.single w 1 + Finsupp.single z k)) (1 : K) ∈
            (G.edgeIdeal K) ^ (({s(u, v)} : Multiset (Sym2 V)).card + 1))
        have hmem_pair : ∀ t : V, (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ) t ≠ 0 →
            t = w ∨ t = z := fun t ht ↦ by_contra fun hnot ↦ by
          push Not at hnot; have h := hxy t
          simp only [add_apply, Finsupp.single_eq_of_ne hnot.1,
            Finsupp.single_eq_of_ne hnot.2, add_zero] at h
          exact ht (Nat.le_zero.mp h)
        have hnot_ww : ¬ (x = w ∧ y = w) := fun ⟨hxw, hyw⟩ ↦ by
          have h := hxy w
          simp only [hxw, hyw, add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (Ne.symm hzw), add_zero] at h; omega
        rcases hmem_pair x (by simp) with rfl | rfl <;>
          rcases hmem_pair y (by simp) with rfl | rfl
        · exact (hnot_ww ⟨rfl, rfl⟩).elim
        · rcases odd_walk_evenEdges_le_singleton hodd heven with h | ⟨_, h⟩ | ⟨_, h⟩
          · exact Or.inr (Or.inr h.symm)
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inl h.symm
        · rcases odd_walk_evenEdges_le_singleton hodd heven with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases odd_walk_evenEdges_le_singleton hodd heven with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact (G.irrefl h).elim
          · exact Or.inl h
          · exact Or.inr (Or.inl h)

end CriticalExponentsEdgeIdealPowers
/-! ### 5. Concrete witnesses on `Fin 3` (`⊤`) and `Fin 2` (`⊤`) -/
section Witnesses
/-- The complete graph `K_3 = (⊤ : SimpleGraph (Fin 3))` has a dominating triangle. -/
theorem hasDominatingTriangle_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).HasDominatingTriangle := by
  refine ⟨0, 1, 2, by decide, by decide, by decide, fun v ↦ ?_⟩; fin_cases v <;> simp
/-- `((⊤ : SimpleGraph (Fin 3)).edgeIdeal K) ^ 2` admits a `0`-th critical exponent. -/
theorem exists_isZeroCriticalExponent_edgeIdeal_sq_top_fin_three {K : Type*} [CommRing K]
    [IsReduced K] [Nontrivial K] : ∃ a : Fin 3 →₀ ℕ,
      MvPolynomial.IsZeroCriticalExponent (((⊤ : SimpleGraph (Fin 3)).edgeIdeal K) ^ 2) a :=
  exists_isZeroCriticalExponent_edgeIdeal_sq_iff_hasDominatingTriangle.mpr
    hasDominatingTriangle_top_fin_three
/-- The complete graph `K_2 = (⊤ : SimpleGraph (Fin 2))` is bipartite. -/
theorem isBipartite_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsBipartite :=
  ⟨Coloring.mk id fun h ↦ h⟩
/-- For every `n : ℕ`, `((⊤ : SimpleGraph (Fin 2)).edgeIdeal K) ^ n` has no `0`-th critical
exponents. -/
theorem not_isZeroCriticalExponent_edgeIdeal_pow_top_fin_two {K : Type*} [CommRing K]
    [IsReduced K] [Nontrivial K] (n : ℕ) (a : Fin 2 →₀ ℕ) :
    ¬ MvPolynomial.IsZeroCriticalExponent (((⊤ : SimpleGraph (Fin 2)).edgeIdeal K) ^ n) a :=
  not_isZeroCriticalExponent_edgeIdeal_pow_of_isBipartite isBipartite_top_fin_two a
/-- The complete graph `K_2 = (⊤ : SimpleGraph (Fin 2))` has no dominating triangle. -/
theorem not_hasDominatingTriangle_top_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).HasDominatingTriangle := by
  rintro ⟨a, b, c, hab, hbc, hac, -⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
end Witnesses
end SimpleGraph
