module

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.FailedZeroForcing.Basic
public import PaperLib.Combinatorics.GrundyDomination.ZeroForcingComponents

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Minimal Zero Forcing, Polynomials, Forcing Reversals, and Neighbor Trading

Reusable foundations for inclusion-minimal zero forcing sets, the upper zero forcing number
$\overline{Z}(G)$, disjoint-union and connected-component decompositions of zero forcing, zero
forcing counts and the zero forcing polynomial $Z(G; x)$, nonforcing vertex deletion and
re-insertion, sequential forcing-chain reversal, first-step neighbor trading, and the Barioli et al.
theorem that no vertex of an isolate-free finite graph belongs to every minimum zero forcing set.

## Main declarations

- **Minimal zero forcing sets & upper zero forcing number**:
  `SimpleGraph.IsMinimumZeroForcingSet.isMinimalZeroForcingSet`,
  `SimpleGraph.IsZeroForcingSet.exists_subset_isMinimalZeroForcingSet`,
  `SimpleGraph.upperZeroForcingNumber`,
  `SimpleGraph.bddAbove_minimalZeroForcing_ncard`,
  `SimpleGraph.IsMinimalZeroForcingSet.ncard_le_upperZeroForcingNumber`,
  `SimpleGraph.upperZeroForcingNumber_le_iff`,
  `SimpleGraph.exists_isMinimalZeroForcingSet_ncard_eq`,
  `SimpleGraph.zeroForcingNumber_le_upperZeroForcingNumber`,
  `SimpleGraph.upperZeroForcingNumber_le_natCard`, `SimpleGraph.Iso.upperZeroForcingNumber_eq`,
  `SimpleGraph.upperZeroForcingNumber_bot`, `SimpleGraph.isMinimalZeroForcingSet_top_iff`,
  `SimpleGraph.upperZeroForcingNumber_top`.
- **Disjoint unions & connected components**: `SimpleGraph.preimage_sigmaMk_zeroForcingStep`,
  `SimpleGraph.preimage_sigmaMk_zeroForcingClosure`, `SimpleGraph.isZeroForcingSet_sigmaGraph_iff`,
  `SimpleGraph.isZeroForcingSet_connectedComponents_iff`.
- **Zero forcing finsets, counts & polynomial**: `SimpleGraph.zeroForcingFinsets`,
  `SimpleGraph.mem_zeroForcingFinsets`, `SimpleGraph.zeroForcingSetsOfCard`,
  `SimpleGraph.mem_zeroForcingSetsOfCard`, `SimpleGraph.zeroForcingCount`,
  `SimpleGraph.zeroForcingCount_eq_zero_of_lt_zeroForcingNumber`,
  `SimpleGraph.zeroForcingCount_eq_zero_of_card_lt`, `SimpleGraph.zeroForcingCount_card_univ`,
  `SimpleGraph.zeroForcingPolynomial`, `SimpleGraph.zeroForcingPolynomial_eq_sum_range`,
  `SimpleGraph.zeroForcingPolynomial_eq_sum_zeroForcingFinsets`,
  `SimpleGraph.coeff_zeroForcingPolynomial`, `SimpleGraph.Iso.zeroForcingCount_eq`,
  `SimpleGraph.Iso.zeroForcingPolynomial_eq`, `SimpleGraph.zeroForcingPolynomial_sum`.
- **Nonforcing vertex deletion**: `SimpleGraph.isZeroForcingSet_insert_image_of_deleteVertex`,
  `SimpleGraph.IsForcingSeq.isZeroForcingSet_deleteVertex_of_notMem_map_fst`.
- **Forcing reversal, neighbor trading & minimum zero forcing avoidance**:
  `SimpleGraph.forcingReversalSet`, `SimpleGraph.forcingReversalSeq`,
  `SimpleGraph.IsForcingSeq.isForcingSeq_forcingReversal`,
  `SimpleGraph.forcingReversalSet_union_map_snd`,
  `SimpleGraph.IsForcingSeq.isZeroForcingSet_forcingReversalSet`,
  `SimpleGraph.IsForcingSeq.ncard_forcingReversalSet_eq`,
  `SimpleGraph.IsForcingSeq.isMinimumZeroForcingSet_forcingReversalSet`,
  `SimpleGraph.IsForcingSeq.mem_of_adj_fst_head_ne`, `SimpleGraph.IsForcingSeq.neighbor_trade`,
  `SimpleGraph.IsForcingSeq.neighbor_trade_union_map_snd_eq`,
  `SimpleGraph.neighbor_trade_union_map_snd_eq_univ`,
  `SimpleGraph.IsForcingSeq.isZeroForcingSet_neighbor_trade`,
  `SimpleGraph.IsForcingSeq.ncard_neighbor_trade_eq`,
  `SimpleGraph.IsForcingSeq.isMinimumZeroForcingSet_neighbor_trade`,
  `SimpleGraph.exists_isMinimumZeroForcingSet_notMem`,
  `SimpleGraph.exists_ne_isMinimumZeroForcingSet`.

## References

* Novi H. Bong, Joshua Carlson, Bryan Curtis, Ruth Haas, Leslie Hogben, *Isomorphisms and
  properties of TAR reconfiguration graphs for zero forcing and other $X$-set parameters*,
  arXiv:2205.09668 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Minimal Zero Forcing Sets and Upper Zero Forcing Number -/

section MinimalAndUpper

variable {V W : Type*}

/-- Every minimum zero forcing set in a finite graph is an inclusion-minimal zero forcing set. -/
theorem IsMinimumZeroForcingSet.isMinimalZeroForcingSet [Finite V] {G : SimpleGraph V}
    {B : Set V} (hB : G.IsMinimumZeroForcingSet B) : G.IsMinimalZeroForcingSet B :=
  let ⟨hzf, hmin⟩ := (G.isMinimumZeroForcingSet_iff B).mp hB
  ⟨hzf, fun C hCB hC ↦ absurd (hmin C hC) (not_le_of_gt (Set.ncard_lt_ncard hCB (Set.toFinite B)))⟩

/-- Every zero forcing set in a finite graph contains a minimal zero forcing subset. -/
theorem IsZeroForcingSet.exists_subset_isMinimalZeroForcingSet [Finite V] {G : SimpleGraph V}
    {B : Set V} (hB : G.IsZeroForcingSet B) : ∃ C, C ⊆ B ∧ G.IsMinimalZeroForcingSet C := by
  generalize hn : B.ncard = n
  induction n using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    by_cases hmin : G.IsMinimalZeroForcingSet B
    · exact ⟨B, Set.Subset.rfl, hmin⟩
    · rw [isMinimalZeroForcingSet_iff, not_and, not_forall] at hmin
      obtain ⟨C, hCB⟩ := hmin hB; rw [not_imp, not_not] at hCB
      obtain ⟨D, hDC, hD⟩ := ih C.ncard (hn ▸ Set.ncard_lt_ncard hCB.1 (Set.toFinite B)) hCB.2 rfl
      exact ⟨D, hDC.trans hCB.1.subset, hD⟩

/-- The **upper zero forcing number** $\overline{Z}(G)$ of a graph `G`: the maximum cardinality of
a minimal zero forcing set of `G` (meaningful for `[Finite V]`). -/
noncomputable def upperZeroForcingNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ B : Set V, G.IsMinimalZeroForcingSet B ∧ B.ncard = k}

lemma upperZeroForcingNumber_def (G : SimpleGraph V) :
    G.upperZeroForcingNumber =
      sSup {k : ℕ | ∃ B : Set V, G.IsMinimalZeroForcingSet B ∧ B.ncard = k} := rfl

lemma bddAbove_minimalZeroForcing_ncard [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ B : Set V, G.IsMinimalZeroForcingSet B ∧ B.ncard = k} :=
  ⟨Nat.card V, fun _ ⟨B, _, hk⟩ ↦
    hk ▸ (Set.ncard_le_ncard (Set.subset_univ B) (Set.toFinite _)).trans_eq (Set.ncard_univ V)⟩

/-- Every minimal zero forcing set in a finite graph has cardinality at most
`SimpleGraph.upperZeroForcingNumber`. -/
lemma IsMinimalZeroForcingSet.ncard_le_upperZeroForcingNumber [Finite V] {G : SimpleGraph V}
    {B : Set V} (hB : G.IsMinimalZeroForcingSet B) : B.ncard ≤ G.upperZeroForcingNumber :=
  le_csSup G.bddAbove_minimalZeroForcing_ncard ⟨B, hB, rfl⟩

/-- Every finite graph admits a minimal zero forcing set attaining
`SimpleGraph.upperZeroForcingNumber`. -/
theorem exists_isMinimalZeroForcingSet_ncard_eq [Finite V] (G : SimpleGraph V) :
    ∃ B : Set V, G.IsMinimalZeroForcingSet B ∧ B.ncard = G.upperZeroForcingNumber :=
  let ⟨B₀, _, hB₀⟩ := G.isZeroForcingSet_univ.exists_subset_isMinimalZeroForcingSet
  Nat.sSup_mem (s := {k : ℕ | ∃ B : Set V, G.IsMinimalZeroForcingSet B ∧ B.ncard = k})
    ⟨B₀.ncard, B₀, hB₀, rfl⟩ G.bddAbove_minimalZeroForcing_ncard

/-- Upper-bound characterization of `SimpleGraph.upperZeroForcingNumber` on finite graphs. -/
lemma upperZeroForcingNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.upperZeroForcingNumber ≤ k ↔ ∀ B : Set V, G.IsMinimalZeroForcingSet B → B.ncard ≤ k :=
  ⟨fun hk _ hB ↦ hB.ncard_le_upperZeroForcingNumber.trans hk, fun h ↦
    let ⟨B₀, _, hB₀⟩ := G.isZeroForcingSet_univ.exists_subset_isMinimalZeroForcingSet
    csSup_le ⟨B₀.ncard, B₀, hB₀, rfl⟩ fun _ ⟨B, hB, hm⟩ ↦ hm ▸ h B hB⟩

/-- On any finite graph, $Z(G) \le \overline{Z}(G)$. -/
theorem zeroForcingNumber_le_upperZeroForcingNumber [Finite V] (G : SimpleGraph V) :
    G.zeroForcingNumber ≤ G.upperZeroForcingNumber := by
  obtain ⟨B, hB⟩ := G.exists_isMinimumZeroForcingSet
  exact (isMinimumZeroForcingSet_iff_ncard_eq.mp hB).2 ▸
    hB.isMinimalZeroForcingSet.ncard_le_upperZeroForcingNumber

/-- On any finite graph, $\overline{Z}(G) \le |V(G)|$. -/
lemma upperZeroForcingNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    G.upperZeroForcingNumber ≤ Nat.card V :=
  G.upperZeroForcingNumber_le_iff.mpr fun B _ ↦
    (Set.ncard_le_ncard (Set.subset_univ B) (Set.toFinite _)).trans_eq (Set.ncard_univ V)

/-- Graph isomorphisms preserve `SimpleGraph.upperZeroForcingNumber`. -/
lemma Iso.upperZeroForcingNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.upperZeroForcingNumber = H.upperZeroForcingNumber := by
  rw [upperZeroForcingNumber_def, upperZeroForcingNumber_def]; congr 1; ext k
  exact ⟨fun ⟨B, hB, hk⟩ ↦ ⟨e '' B, (e.isMinimalZeroForcingSet_image_iff B).mpr hB,
      (Set.ncard_image_of_injective B e.injective).trans hk⟩,
    fun ⟨C, hC, hk⟩ ↦ ⟨e.symm '' C, (e.symm.isMinimalZeroForcingSet_image_iff C).mpr hC,
      (Set.ncard_image_of_injective C e.symm.injective).trans hk⟩⟩

/-- The edgeless graph on a finite vertex type `V` has upper zero forcing number `Nat.card V`. -/
theorem upperZeroForcingNumber_bot [Finite V] :
    (⊥ : SimpleGraph V).upperZeroForcingNumber = Nat.card V :=
  le_antisymm (⊥ : SimpleGraph V).upperZeroForcingNumber_le_natCard
    ((zeroForcingNumber_bot (V := V)).symm.trans_le
      (⊥ : SimpleGraph V).zeroForcingNumber_le_upperZeroForcingNumber)

/-- On a nontrivial finite complete graph `⊤`, a subset `B` is a minimal zero forcing set if and
only if `B` is the complement of a singleton `{v}ᶜ`. -/
theorem isMinimalZeroForcingSet_top_iff [Finite V] [Nontrivial V] (B : Set V) :
    (⊤ : SimpleGraph V).IsMinimalZeroForcingSet B ↔ ∃ v : V, B = {v}ᶜ := by
  have hcompl_min : ∀ v : V, (⊤ : SimpleGraph V).IsMinimalZeroForcingSet ({v}ᶜ : Set V) := by
    intro v; obtain ⟨u, huv⟩ := exists_ne v
    have hzf : (⊤ : SimpleGraph V).IsZeroForcingSet ({v}ᶜ : Set V) :=
      not_not.mp ((isFailedZeroForcingSet_iff _ _).mp.mt <|
        ((⊤ : SimpleGraph V).isFailedZeroForcingSet_compl_singleton_iff_isIsolated v).not.mpr
          fun hiso ↦ hiso u huv.symm)
    have hsum := Set.ncard_add_ncard_compl ({v} : Set V)
    rw [Set.ncard_singleton] at hsum
    exact (isMinimumZeroForcingSet_iff_ncard_eq.mpr
      ⟨hzf, by rw [zeroForcingNumber_top]; omega⟩).isMinimalZeroForcingSet
  refine ⟨fun hB ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ hcompl_min v⟩
  have hne_univ : B ≠ Set.univ := fun h_univ ↦ let ⟨v⟩ := (inferInstance : Nonempty V)
    hB.2 ({v}ᶜ) (h_univ ▸ Set.ssubset_univ_iff.mpr fun h ↦ (h ▸ Set.mem_univ v) rfl)
      (hcompl_min v).1
  obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr hne_univ
  have hsub : B ⊆ {v}ᶜ := fun x hx hxv ↦ hv ((Set.mem_singleton_iff.mp hxv) ▸ hx)
  exact ⟨v, hsub.eq_of_not_ssubset fun hssub ↦ (hcompl_min v).2 B hssub hB.1⟩

/-- Every nontrivial finite complete graph has upper zero forcing number `Nat.card V - 1`. -/
theorem upperZeroForcingNumber_top [Finite V] [Nontrivial V] :
    (⊤ : SimpleGraph V).upperZeroForcingNumber = Nat.card V - 1 := by
  refine le_antisymm ((⊤ : SimpleGraph V).upperZeroForcingNumber_le_iff.mpr fun B hB ↦ ?_)
    ((zeroForcingNumber_top (V := V)).symm.trans_le
      (⊤ : SimpleGraph V).zeroForcingNumber_le_upperZeroForcingNumber)
  obtain ⟨v, rfl⟩ := (isMinimalZeroForcingSet_top_iff B).mp hB
  have hsum := Set.ncard_add_ncard_compl ({v} : Set V)
  rw [Set.ncard_singleton] at hsum; omega

end MinimalAndUpper

/-! ### 2. Disjoint Unions and Connected Components -/

section DisjointUnions

/-- One synchronous zero forcing step on an indexed disjoint union `sigmaGraph G` commutes with
taking fibers `Sigma.mk i ⁻¹' ·`. -/
theorem preimage_sigmaMk_zeroForcingStep {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) (i : ι) :
    Sigma.mk i ⁻¹' (sigmaGraph G).zeroForcingStep S = (G i).zeroForcingStep (Sigma.mk i ⁻¹' S) := by
  ext v; simp only [Set.mem_preimage, mem_zeroForcingStep]
  refine or_congr_right ⟨fun ⟨⟨j, u⟩, hzf⟩ ↦ ?_, fun ⟨u, hzf⟩ ↦ ?_⟩
  · rw [zeroForces_iff] at hzf
    obtain ⟨rfl, hadj⟩ := (sigmaGraph_adj_mk G u v).mp hzf.2.2.1
    exact ⟨u, (zeroForces_iff _ _ _ _).mpr ⟨hzf.1, hzf.2.1, hadj, fun w haw hwS ↦
      sigma_mk_injective (hzf.2.2.2 ⟨j, w⟩ ((sigmaGraph_adj_mk_mk G u w).mpr haw) hwS)⟩⟩
  · rw [zeroForces_iff] at hzf
    refine ⟨⟨i, u⟩, (zeroForces_iff _ _ _ _).mpr
      ⟨hzf.1, hzf.2.1, (sigmaGraph_adj_mk_mk G u v).mpr hzf.2.2.1, fun ⟨j, w⟩ haw hwS ↦ ?_⟩⟩
    obtain ⟨rfl, hadj⟩ := (sigmaGraph_adj_mk G u w).mp haw
    exact congrArg (Sigma.mk i) (hzf.2.2.2 w hadj hwS)

/-- The zero forcing closure on an indexed disjoint union `sigmaGraph G` commutes with taking
fibers `Sigma.mk i ⁻¹' ·`. -/
theorem preimage_sigmaMk_zeroForcingClosure {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) (i : ι) :
    Sigma.mk i ⁻¹' (sigmaGraph G).zeroForcingClosure S =
      (G i).zeroForcingClosure (Sigma.mk i ⁻¹' S) := by
  have hiter : ∀ n : ℕ, Sigma.mk i ⁻¹' (((sigmaGraph G).zeroForcingStep)^[n] S) =
      ((G i).zeroForcingStep)^[n] (Sigma.mk i ⁻¹' S) := fun n ↦
    Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      preimage_sigmaMk_zeroForcingStep, ih]) n
  ext v; simp only [Set.mem_preimage, mem_zeroForcingClosure]
  exact exists_congr fun n ↦ by rw [← hiter n, Set.mem_preimage]

/-- A subset `S` is a zero forcing set of `sigmaGraph G` if and only if each fiber
`Sigma.mk i ⁻¹' S` is a zero forcing set of `G i`. -/
@[simp high, grind =]
theorem isZeroForcingSet_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) :
    (sigmaGraph G).IsZeroForcingSet S ↔ ∀ i, (G i).IsZeroForcingSet (Sigma.mk i ⁻¹' S) := by
  simp only [isZeroForcingSet_iff, Set.eq_univ_iff_forall, Sigma.forall]
  refine ⟨fun h i v ↦ ?_, fun h i v ↦ ?_⟩
  · rw [← preimage_sigmaMk_zeroForcingClosure]; exact h i v
  · have hv := h i v; rwa [← preimage_sigmaMk_zeroForcingClosure] at hv

/-- A subset `S` is a zero forcing set of `G` if and only if its intersection with every connected
component `c` is a zero forcing set of the induced component subgraph `c.toSimpleGraph`. -/
theorem isZeroForcingSet_connectedComponents_iff {V : Type*} (G : SimpleGraph V) (S : Set V) :
    G.IsZeroForcingSet S ↔ ∀ c : G.ConnectedComponent,
      c.toSimpleGraph.IsZeroForcingSet ((Subtype.val : c → V) ⁻¹' S) := by
  rw [← G.connectedComponentSigmaIso.isZeroForcingSet_image_iff S, isZeroForcingSet_sigmaGraph_iff]
  refine forall_congr' fun c ↦ ?_
  suffices Sigma.mk c ⁻¹' (G.connectedComponentSigmaIso '' S) = (Subtype.val : c → V) ⁻¹' S by
    rw [this]
  ext x; refine ⟨fun ⟨v, hv, heq⟩ ↦ ?_, fun hx ↦ ⟨x.val, hx, ?_⟩⟩
  · have hsymm := congrArg G.connectedComponentSigmaIso.symm heq
    simp only [RelIso.symm_apply_apply, connectedComponentSigmaIso_symm_apply] at hsymm
    change x.val ∈ S; exact hsymm ▸ hv
  · exact G.connectedComponentSigmaIso.symm.injective (by simp)

end DisjointUnions

/-! ### 3. Zero Forcing Finsets, Counts, and Polynomial -/

section ZeroForcingPolynomial

variable {V W : Type*}

private lemma sum_X_pow_card_eq_sum_range_zf {α : Type*} [Fintype α] (ℱ : Finset (Finset α)) :
    ∑ S ∈ ℱ, (Polynomial.X : Polynomial ℤ) ^ S.card = ∑ k ∈ Finset.range (Fintype.card α + 1),
        Polynomial.C ((ℱ.filter fun S ↦ S.card = k).card : ℤ) * Polynomial.X ^ k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to fun S (_ : S ∈ ℱ) ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le S.card_le_univ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2],
    Finset.sum_const, nsmul_eq_mul, ← Polynomial.C_eq_natCast]

/-- The finset of all zero forcing subsets of a finite graph `G`. -/
noncomputable def zeroForcingFinsets [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun S : Finset V ↦ G.IsZeroForcingSet (S : Set V)

@[simp, grind =]
lemma mem_zeroForcingFinsets [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    S ∈ G.zeroForcingFinsets ↔ G.IsZeroForcingSet (S : Set V) := by
  classical simp [zeroForcingFinsets]

lemma univ_mem_zeroForcingFinsets [Fintype V] (G : SimpleGraph V) :
    Finset.univ ∈ G.zeroForcingFinsets := by simp

/-- The family of zero forcing finsets of cardinality `k` in `G`. -/
noncomputable def zeroForcingSetsOfCard [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (Finset V) := by classical exact G.zeroForcingFinsets.filter fun S ↦ S.card = k

@[simp, grind =]
lemma mem_zeroForcingSetsOfCard [Fintype V] (G : SimpleGraph V) (k : ℕ) (S : Finset V) :
    S ∈ G.zeroForcingSetsOfCard k ↔ G.IsZeroForcingSet (S : Set V) ∧ S.card = k := by
  classical simp [zeroForcingSetsOfCard]

/-- The number $z(G; k)$ of zero forcing sets of cardinality `k` in `G`. -/
noncomputable def zeroForcingCount [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (G.zeroForcingSetsOfCard k).card

lemma zeroForcingCount_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.zeroForcingCount k = (G.zeroForcingSetsOfCard k).card := rfl

/-- Below `G.zeroForcingNumber`, there are no zero forcing sets of cardinality `k`. -/
lemma zeroForcingCount_eq_zero_of_lt_zeroForcingNumber [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : k < G.zeroForcingNumber) : G.zeroForcingCount k = 0 := by
  rw [zeroForcingCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro S hS
  obtain ⟨hzf, hc⟩ := (G.mem_zeroForcingSetsOfCard k S).mp hS
  exact Nat.not_lt_of_ge ((G.zeroForcingNumber_le_of_isZeroForcingSet hzf).trans_eq
    ((Set.ncard_coe_finset S).trans hc)) hk

/-- Above `Fintype.card V`, there are no zero forcing sets of cardinality `k`. -/
lemma zeroForcingCount_eq_zero_of_card_lt [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V < k) : G.zeroForcingCount k = 0 := by
  rw [zeroForcingCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun S hS ↦ Nat.not_lt_of_ge S.card_le_univ
    (((G.mem_zeroForcingSetsOfCard k S).mp hS).2 ▸ hk)

@[simp]
lemma zeroForcingCount_card_univ [Fintype V] (G : SimpleGraph V) :
    G.zeroForcingCount (Fintype.card V) = 1 :=
  Finset.card_eq_one.mpr ⟨Finset.univ, Finset.ext fun S ↦ by
    simp only [mem_zeroForcingSetsOfCard, Finset.mem_singleton, Finset.card_eq_iff_eq_univ]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [h], h⟩⟩⟩

/-- The **zero forcing polynomial** $Z(G; x) = \sum_{k = Z(G)}^{|V(G)|} z(G; k)\, x^k$. -/
noncomputable def zeroForcingPolynomial [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  ∑ k ∈ Finset.Icc G.zeroForcingNumber (Fintype.card V),
    Polynomial.C (G.zeroForcingCount k : ℤ) * Polynomial.X ^ k

lemma zeroForcingPolynomial_def [Fintype V] (G : SimpleGraph V) :
    G.zeroForcingPolynomial = ∑ k ∈ Finset.Icc G.zeroForcingNumber (Fintype.card V),
      Polynomial.C (G.zeroForcingCount k : ℤ) * Polynomial.X ^ k := rfl

/-- Expanding the zero forcing polynomial over all cardinalities `0 .. |V|`. -/
theorem zeroForcingPolynomial_eq_sum_range [Fintype V] (G : SimpleGraph V) :
    G.zeroForcingPolynomial = ∑ k ∈ Finset.range (Fintype.card V + 1),
      Polynomial.C (G.zeroForcingCount k : ℤ) * Polynomial.X ^ k := by
  refine Finset.sum_subset (fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)) fun k hk hnot ↦ ?_
  rw [Finset.mem_Icc, not_and] at hnot
  simp [G.zeroForcingCount_eq_zero_of_lt_zeroForcingNumber
    (Nat.lt_of_not_ge fun hge ↦ hnot hge (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))]

/-- Summing `x^|S|` over all zero forcing finsets yields the zero forcing polynomial. -/
theorem zeroForcingPolynomial_eq_sum_zeroForcingFinsets [Fintype V] (G : SimpleGraph V) :
    G.zeroForcingPolynomial = ∑ S ∈ G.zeroForcingFinsets, Polynomial.X ^ S.card := by
  rw [zeroForcingPolynomial_eq_sum_range, sum_X_pow_card_eq_sum_range_zf]; rfl

@[simp]
lemma coeff_zeroForcingPolynomial [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.zeroForcingPolynomial.coeff k = (G.zeroForcingCount k : ℤ) := by
  rw [zeroForcingPolynomial_eq_sum_range, Polynomial.finsetSum_coeff]
  by_cases hk : k < Fintype.card V + 1
  · simp [Finset.mem_range.mpr hk]
  · rw [G.zeroForcingCount_eq_zero_of_card_lt (by omega), Nat.cast_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
      exact fun hkj ↦ absurd (hkj ▸ Finset.mem_range.mp hj) (by omega)

private def zeroForcingSetsOfCardEquiv [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.zeroForcingSetsOfCard k ≃ H.zeroForcingSetsOfCard k where
  toFun S := ⟨S.val.map e.toEquiv.toEmbedding, by
    have hS := (G.mem_zeroForcingSetsOfCard k S.val).mp S.property
    simpa [Finset.coe_map, hS.2] using (e.isZeroForcingSet_image_iff (S.val : Set V)).mpr hS.1⟩
  invFun T := ⟨T.val.map e.symm.toEquiv.toEmbedding, by
    have hT := (H.mem_zeroForcingSetsOfCard k T.val).mp T.property
    simpa [Finset.coe_map, hT.2] using (e.symm.isZeroForcingSet_image_iff (T.val : Set W)).mpr hT.1⟩
  left_inv S := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext x; simp
  right_inv T := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext y; simp

lemma Iso.zeroForcingCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.zeroForcingCount k = H.zeroForcingCount k := by
  rw [zeroForcingCount_def, zeroForcingCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (zeroForcingSetsOfCardEquiv e k)

/-- Graph isomorphism preserves the zero forcing polynomial. -/
theorem Iso.zeroForcingPolynomial_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.zeroForcingPolynomial = H.zeroForcingPolynomial := by
  rw [zeroForcingPolynomial_def, zeroForcingPolynomial_def, e.zeroForcingNumber_eq,
    Fintype.card_congr e.toEquiv]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [e.zeroForcingCount_eq k]

private def zeroForcingFinsetsSumEquiv [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).zeroForcingFinsets ≃ G.zeroForcingFinsets × H.zeroForcingFinsets where
  toFun S :=
    (⟨S.val.toLeft, (G.mem_zeroForcingFinsets _).mpr <| by
        have h := ((isZeroForcingSet_sum_iff G H (S.val : Set (V ⊕ W))).mp
          (((G ⊕g H).mem_zeroForcingFinsets _).mp S.property)).1
        rwa [show Sum.inl ⁻¹' (S.val : Set (V ⊕ W)) = (S.val.toLeft : Set V) by ext; simp] at h⟩,
     ⟨S.val.toRight, (H.mem_zeroForcingFinsets _).mpr <| by
        have h := ((isZeroForcingSet_sum_iff G H (S.val : Set (V ⊕ W))).mp
          (((G ⊕g H).mem_zeroForcingFinsets _).mp S.property)).2
        rwa [show Sum.inr ⁻¹' (S.val : Set (V ⊕ W)) = (S.val.toRight : Set W) by ext; simp] at h⟩)
  invFun p :=
    ⟨p.1.val.disjSum p.2.val, ((G ⊕g H).mem_zeroForcingFinsets _).mpr <| by
      rw [isZeroForcingSet_sum_iff,
        show Sum.inl ⁻¹' ((p.1.val.disjSum p.2.val : Finset (V ⊕ W)) : Set (V ⊕ W)) =
          (p.1.val : Set V) by ext; simp,
        show Sum.inr ⁻¹' ((p.1.val.disjSum p.2.val : Finset (V ⊕ W)) : Set (V ⊕ W)) =
          (p.2.val : Set W) by ext; simp]
      exact ⟨(G.mem_zeroForcingFinsets _).mp p.1.property,
          (H.mem_zeroForcingFinsets _).mp p.2.property⟩⟩
  left_inv S := Subtype.ext Finset.toLeft_disjSum_toRight
  right_inv p := Prod.ext (Subtype.ext Finset.toLeft_disjSum) (Subtype.ext Finset.toRight_disjSum)

/-- The zero forcing polynomial is multiplicative over binary disjoint sums of finite graphs:
$Z(G \oplus H; x) = Z(G; x) \cdot Z(H; x)$. -/
theorem zeroForcingPolynomial_sum [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).zeroForcingPolynomial = G.zeroForcingPolynomial * H.zeroForcingPolynomial := by
  rw [(G ⊕g H).zeroForcingPolynomial_eq_sum_zeroForcingFinsets,
    G.zeroForcingPolynomial_eq_sum_zeroForcingFinsets,
    H.zeroForcingPolynomial_eq_sum_zeroForcingFinsets,
    ← Finset.sum_coe_sort (G ⊕g H).zeroForcingFinsets, ← Finset.sum_coe_sort G.zeroForcingFinsets,
    ← Finset.sum_coe_sort H.zeroForcingFinsets, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (zeroForcingFinsetsSumEquiv G H) _ _ fun S ↦ by
    dsimp [zeroForcingFinsetsSumEquiv]; rw [← pow_add, Finset.card_toLeft_add_card_toRight]

end ZeroForcingPolynomial

/-! ### 4. Nonforcing Vertex Deletion and Re-Insertion -/

section VertexDeletion

variable {V : Type*}

/-- Re-inserting a deleted vertex `u` into any zero forcing set `S'` of `G.deleteVertex u` yields
a zero forcing set of `G`. -/
theorem isZeroForcingSet_insert_image_of_deleteVertex {G : SimpleGraph V} {u : V}
    {S' : Set {v : V // v ≠ u}} (hS' : (G.deleteVertex u).IsZeroForcingSet S') :
    G.IsZeroForcingSet (insert u (Subtype.val '' S')) := by
  refine isZeroForcingSet_of_zeroForcingStep_subset
    (Φ := fun A : Set {v : V // v ≠ u} ↦ insert u (Subtype.val '' A)) (fun A z hz ↦ ?_) hS'
    fun y ↦ (eq_or_ne y u).imp (fun hyu ↦ Set.mem_insert_iff.mpr (Or.inl hyu))
      fun hyu ↦ ⟨⟨y, hyu⟩, fun A hx ↦ Set.mem_insert_of_mem u ⟨⟨y, hyu⟩, hx, rfl⟩⟩
  rcases Set.mem_insert_iff.mp hz with hzu | ⟨y, hy, rfl⟩
  · exact G.subset_zeroForcingStep _ (Set.mem_insert_iff.mpr (Or.inl hzu))
  · rcases ((G.deleteVertex u).mem_zeroForcingStep A y).mp hy with hyA | ⟨x, hzf⟩
    · exact G.subset_zeroForcingStep _ (Set.mem_insert_of_mem u ⟨y, hyA, rfl⟩)
    · rw [zeroForces_iff] at hzf
      refine (G.mem_zeroForcingStep _ y.val).mpr (Or.inr ⟨x.val, (G.zeroForces_iff _ _ _).mpr
        ⟨Set.mem_insert_of_mem u ⟨x, hzf.1, rfl⟩,
          fun hm ↦ (Set.mem_insert_iff.mp hm).elim y.property fun ⟨y', hy'A, hy'eq⟩ ↦
            hzf.2.1 ((Subtype.ext hy'eq) ▸ hy'A),
          (G.deleteVertex_adj u x y).mp hzf.2.2.1, fun w haw hwA ↦ ?_⟩⟩)
      have hwu : w ≠ u := fun heq ↦ hwA (Set.mem_insert_iff.mpr (Or.inl heq))
      exact congrArg Subtype.val (hzf.2.2.2 ⟨w, hwu⟩ ((G.deleteVertex_adj u x _).mpr haw)
        fun hmem ↦ hwA (Set.mem_insert_of_mem u ⟨⟨w, hwu⟩, hmem, rfl⟩))

/-- **Nonforcing vertex deletion**: if `L` is a forcing chain from `B` in `G` covering `Set.univ`
and `u ∈ B` performs no force in `L` (`u ∉ L.map Prod.fst`), then restricting `B` to `V \ {u}`
yields a zero forcing set of `G.deleteVertex u`. -/
theorem IsForcingSeq.isZeroForcingSet_deleteVertex_of_notMem_map_fst {G : SimpleGraph V}
    {B : Set V} {L : List (V × V)} {u : V} (hL : G.IsForcingSeq B L)
    (huniv : B ∪ {v | v ∈ L.map Prod.snd} = Set.univ) (huB : u ∈ B) (huF : u ∉ L.map Prod.fst) :
    (G.deleteVertex u).IsZeroForcingSet (Subtype.val ⁻¹' B) := by
  have ha_ne : ∀ i : Fin L.length, L[i].1 ≠ u := fun i heq ↦
    huF (List.mem_map.mpr ⟨L[i], List.getElem_mem i.isLt, heq⟩)
  have hb_ne : ∀ i : Fin L.length, L[i].2 ≠ u := fun i heq ↦ ((G.isForcingSeq_iff B L).mp hL i).2.1
    ((mem_forcingPrefix B L i L[i].2).mpr (Or.inl (heq ▸ huB)))
  let L' : List ({v : V // v ≠ u} × {v : V // v ≠ u}) :=
    List.ofFn fun i : Fin L.length ↦ (⟨L[i].1, ha_ne i⟩, ⟨L[i].2, hb_ne i⟩)
  have hmap_snd : (L'.map Prod.snd).map Subtype.val = L.map Prod.snd :=
    List.ext_getElem (by simp [L']) fun _ _ _ ↦ by simp [L']
  have hmem_val : ∀ {l : List {v : V // v ≠ u}} {x : {v : V // v ≠ u}},
      x ∈ l ↔ x.val ∈ l.map Subtype.val := ⟨fun h ↦ List.mem_map_of_mem h,
    fun h ↦ let ⟨y, hy, heq⟩ := List.mem_map.mp h; Subtype.ext heq ▸ hy⟩
  have hpref : ∀ (k : ℕ) (x : {v : V // v ≠ u}),
      x ∈ forcingPrefix (Subtype.val ⁻¹' B) L' k ↔ x.val ∈ forcingPrefix B L k := fun k x ↦ by
    simp only [mem_forcingPrefix, Set.mem_preimage]
    rw [hmem_val, List.map_take, List.map_take, hmap_snd, ← List.map_take]
  refine isZeroForcingSet_of_isForcingSeq ((isForcingSeq_iff _ _ _).mpr fun i ↦ ?_)
    (Set.eq_univ_iff_forall.mpr fun x ↦ (huniv ▸ Set.mem_univ x.val : x.val ∈ B ∪ _).imp_right
      fun hxL ↦ hmem_val.mpr (hmap_snd.symm ▸ hxL))
  let i₀ : Fin L.length := ⟨i.val, by simpa [L'] using i.isLt⟩
  have hfi := (G.zeroForces_iff _ _ _).mp ((G.isForcingSeq_iff B L).mp hL i₀)
  rw [show L'[i] = (⟨L[i₀].1, ha_ne i₀⟩, ⟨L[i₀].2, hb_ne i₀⟩) by simp [L', i₀], zeroForces_iff]
  exact ⟨(hpref i.val _).mpr hfi.1, fun hm ↦ hfi.2.1 ((hpref i.val _).mp hm),
    (G.deleteVertex_adj u _ _).mpr hfi.2.2.1, fun w haw hwP ↦ Subtype.ext <|
      hfi.2.2.2 w.val ((G.deleteVertex_adj u _ _).mp haw) fun hm ↦ hwP ((hpref i.val w).mpr hm)⟩

end VertexDeletion

/-! ### 5. Forcing Reversal, Neighbor Trading, and Minimum Zero Forcing Avoidance -/

section ReversalAndTrading

variable {V : Type*}

/-- The **reversal set** $B^{\mathrm{rev}}(L) = V \setminus \{a_0, \dots, a_{m-1}\}$ of a forcing
sequence `L`: the complement of the set of vertices that perform a force in `L`. -/
def forcingReversalSet (L : List (V × V)) : Set V := {v | v ∈ L.map Prod.fst}ᶜ

lemma forcingReversalSet_def (L : List (V × V)) :
    forcingReversalSet L = {v | v ∈ L.map Prod.fst}ᶜ := rfl

@[simp, grind =]
lemma mem_forcingReversalSet (L : List (V × V)) (v : V) :
    v ∈ forcingReversalSet L ↔ v ∉ L.map Prod.fst := Iff.rfl

/-- The **reversed forcing chain** $L^{\mathrm{rev}} = ((b_{m-1}, a_{m-1}), \dots, (b_0, a_0))$
obtained by reversing `L` and swapping each pair. -/
def forcingReversalSeq (L : List (V × V)) : List (V × V) := (L.map Prod.swap).reverse

lemma forcingReversalSeq_def (L : List (V × V)) :
    forcingReversalSeq L = (L.map Prod.swap).reverse := rfl

@[simp]
lemma length_forcingReversalSeq (L : List (V × V)) :
    (forcingReversalSeq L).length = L.length := by simp [forcingReversalSeq_def]

/-- The reversal set together with the targets of `forcingReversalSeq L` covers `Set.univ`. -/
theorem forcingReversalSet_union_map_snd (L : List (V × V)) :
    forcingReversalSet L ∪ {v | v ∈ (forcingReversalSeq L).map Prod.snd} = Set.univ := by
  ext v; simp [forcingReversalSet_def, forcingReversalSeq_def, Function.comp_def]

/-- **Forcing-chain reversal**: for any forcing sequence `L` from `B` in `G`, the reversed chain
`forcingReversalSeq L` is a valid forcing sequence from `forcingReversalSet L` in `G`. -/
theorem IsForcingSeq.isForcingSeq_forcingReversal {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq B L) :
    G.IsForcingSeq (forcingReversalSet L) (forcingReversalSeq L) := by
  have hnodup_fst : (L.map Prod.fst).Nodup := hL.isZGrundySeq_map_fst.nodup
  have hnodup_snd : (L.map Prod.snd).Nodup := hL.nodup_map_snd
  rw [isForcingSeq_iff]; intro k
  have hk : k.val < L.length := by simpa using k.isLt
  let j : Fin L.length := ⟨L.length - 1 - k.val, by omega⟩
  have hj_val : j.val = L.length - 1 - k.val := rfl
  have hget : (forcingReversalSeq L)[k] = (L[j].2, L[j].1) := by
    change (forcingReversalSeq L)[k.val] = (L[j.val].2, L[j.val].1)
    simp [forcingReversalSeq_def, Prod.swap, hj_val]
  have hpref : forcingPrefix (forcingReversalSet L) (forcingReversalSeq L) k.val =
      {v : V | ∀ i : Fin L.length, i.val ≤ j.val → v ≠ L[i].1} := by
    ext v; simp only [mem_forcingPrefix, mem_forcingReversalSet, Set.mem_ofPred_eq]
    have htake : v ∈ ((forcingReversalSeq L).take k.val).map Prod.snd ↔
        ∃ i : Fin L.length, j.val < i.val ∧ L[i].1 = v := by
      simp only [List.mem_map, List.mem_take_iff_getElem, length_forcingReversalSeq]
      refine ⟨fun ⟨p, ⟨r, hr, hp⟩, hv⟩ ↦ ?_, fun ⟨i, hij, hiv⟩ ↦ ?_⟩
      · have hrk : r < k.val := (lt_min_iff.mp hr).1
        refine ⟨⟨L.length - 1 - r, by omega⟩, by simp only [hj_val]; omega, ?_⟩
        simpa [forcingReversalSeq_def, Prod.swap, ← hp] using hv
      · have hi_lt : i.val < L.length := i.isLt
        refine ⟨(L[i].2, L[i].1), ⟨L.length - 1 - i.val, lt_min (by omega) (by omega), ?_⟩, hiv⟩
        have hidx : L.length - 1 - (L.length - 1 - i.val) = i.val := by omega
        simp [forcingReversalSeq_def, Prod.swap, hidx]
    rw [htake]; refine ⟨fun h i hij hvi ↦ ?_, fun h ↦ ?_⟩
    · rcases h with hnot | ⟨i', hlt, hi'⟩
      · exact hnot (List.mem_map.mpr ⟨L[i], List.getElem_mem i.isLt, hvi.symm⟩)
      · have heq : (L.map Prod.fst)[i.val]'(by simp) = (L.map Prod.fst)[i'.val]'(by simp) := by
          simp only [List.getElem_map]; simp only [Fin.getElem_fin] at hvi hi'
          exact hvi.symm.trans hi'.symm
        have hinj : i.val = i'.val := Fin.mk.inj <|
          (List.nodup_iff_injective_getElem.mp hnodup_fst) (a₁ := ⟨i.val, by simp⟩)
            (a₂ := ⟨i'.val, by simp⟩) heq
        omega
    · by_cases hmem : v ∈ L.map Prod.fst
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem; obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hp
        exact Or.inr ⟨⟨r, hr⟩, Nat.lt_of_not_ge fun hle ↦ h ⟨r, hr⟩ hle rfl, rfl⟩
      · exact Or.inl hmem
  rw [hget, hpref, zeroForces_iff]; simp only [Set.mem_ofPred_eq]
  have hfj := (G.zeroForces_iff _ _ _).mp ((G.isForcingSeq_iff B L).mp hL j)
  refine ⟨fun i hij heq ↦ ?_, fun hP ↦ hP j le_rfl rfl, hfj.2.2.1.symm, fun w hadj hwP ↦ ?_⟩
  · rcases eq_or_lt_of_le hij with heq_ij | hlt_ij
    · obtain rfl : i = j := Fin.ext heq_ij; exact (G.ne_of_adj hfj.2.2.1) heq.symm
    · have hfi := (G.zeroForces_iff _ _ _).mp ((G.isForcingSeq_iff B L).mp hL i)
      exact hfj.2.1 (heq.symm ▸ forcingPrefix_mono B L hlt_ij.le hfi.1)
  · push Not at hwP; obtain ⟨i, hij, rfl⟩ := hwP
    rcases eq_or_lt_of_le hij with heq_ij | hlt_ij
    · exact congrArg (fun idx : Fin L.length ↦ L[idx].1) (Fin.ext heq_ij)
    · have hfi := (G.zeroForces_iff _ _ _).mp ((G.isForcingSeq_iff B L).mp hL i)
      have hjeq : L[j].2 = L[i].2 :=
        hfi.2.2.2 L[j].2 hadj.symm fun hm ↦ hfj.2.1 (forcingPrefix_mono B L hlt_ij.le hm)
      have heq : (L.map Prod.snd)[j.val]'(by simp) = (L.map Prod.snd)[i.val]'(by simp) := by
        simp only [Fin.getElem_fin] at hjeq; simpa only [List.getElem_map] using hjeq
      have hinj : j.val = i.val := Fin.mk.inj <|
        (List.nodup_iff_injective_getElem.mp hnodup_snd) (a₁ := ⟨j.val, by simp⟩)
          (a₂ := ⟨i.val, by simp⟩) heq
      omega

/-- For any forcing sequence `L` in `G`, `forcingReversalSet L` is a zero forcing set of `G`. -/
theorem IsForcingSeq.isZeroForcingSet_forcingReversalSet {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq B L) :
    G.IsZeroForcingSet (forcingReversalSet L) :=
  isZeroForcingSet_of_isForcingSeq hL.isForcingSeq_forcingReversal
    (forcingReversalSet_union_map_snd L)

/-- On a finite graph, if a forcing sequence `L` from `B` covers `Set.univ`, then
`(forcingReversalSet L).ncard = B.ncard`. -/
theorem IsForcingSeq.ncard_forcingReversalSet_eq [Finite V] {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq B L)
    (huniv : B ∪ {v | v ∈ L.map Prod.snd} = Set.univ) :
    (forcingReversalSet L).ncard = B.ncard := by
  classical
  have hcard_nodup : ∀ {l : List V}, l.Nodup → ({v | v ∈ l} : Set V).ncard = l.length :=
    fun {l} hnd ↦ by
      rw [show ({v | v ∈ l} : Set V) = (l.toFinset : Set V) by ext; simp,
        Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
  have hsumB : B.ncard + L.length = Nat.card V := by
    rw [← List.length_map (f := Prod.snd), ← hcard_nodup hL.nodup_map_snd,
      ← Set.ncard_union_eq hL.disjoint_targets (Set.toFinite _) (Set.toFinite _),
      huniv, Set.ncard_univ]
  have hsumR := Set.ncard_add_ncard_compl ({v | v ∈ L.map Prod.fst} : Set V)
  rw [hcard_nodup hL.isZGrundySeq_map_fst.nodup, List.length_map, ← forcingReversalSet_def] at hsumR
  omega

/-- Reversing a full forcing chain from a minimum zero forcing set in a finite graph yields another
minimum zero forcing set. -/
theorem IsForcingSeq.isMinimumZeroForcingSet_forcingReversalSet [Finite V] {G : SimpleGraph V}
    {B : Set V} {L : List (V × V)} (hL : G.IsForcingSeq B L)
    (huniv : B ∪ {v | v ∈ L.map Prod.snd} = Set.univ) (hB : G.IsMinimumZeroForcingSet B) :
    G.IsMinimumZeroForcingSet (forcingReversalSet L) :=
  isMinimumZeroForcingSet_iff_ncard_eq.mpr ⟨hL.isZeroForcingSet_forcingReversalSet,
    (hL.ncard_forcingReversalSet_eq huniv).trans (isMinimumZeroForcingSet_iff_ncard_eq.mp hB).2⟩

/-- In a nonempty forcing sequence `(v, w) :: tail` from `B`, every neighbor `u ≠ w` of `v` already
belongs to `B`. -/
lemma IsForcingSeq.mem_of_adj_fst_head_ne {G : SimpleGraph V} {B : Set V} {v w u : V}
    {tail : List (V × V)} (hL : G.IsForcingSeq B ((v, w) :: tail))
    (hadj : G.Adj v u) (huw : u ≠ w) : u ∈ B := by
  have hzf₀ := (G.zeroForces_iff _ _ _).mp
    (by simpa using (G.isForcingSeq_iff B ((v, w) :: tail)).mp hL ⟨0, by simp⟩)
  exact by_contra fun huB ↦ huw (hzf₀.2.2.2 u hadj huB)

private lemma insert_sdiff_union_cons_eq {B T : Set V} {w u : V} (huB : u ∈ B) :
    insert w (B \ {u}) ∪ insert u T = B ∪ insert w T := by
  ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun hw ↦ hw.elim (Or.inr ∘ Or.inl) fun ⟨hzB, _⟩ ↦ Or.inl hzB)
      fun ht ↦ ht.elim (fun hzu ↦ Or.inl (hzu ▸ huB)) (Or.inr ∘ Or.inr),
    fun h ↦ h.elim (fun hzB ↦ (em (z = u)).elim (Or.inr ∘ Or.inl)
        fun hzu ↦ Or.inl (Or.inr ⟨hzB, hzu⟩))
      fun ht ↦ ht.elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inr)⟩

/-- **First-step neighbor trading**: if `(v, w) :: tail` is a forcing sequence from `B` in `G` and
`u` is a neighbor of `v` distinct from `w`, then `(v, u) :: tail` is a forcing sequence from the
traded set `insert w (B \ {u})`. -/
theorem IsForcingSeq.neighbor_trade {G : SimpleGraph V} {B : Set V} {v w u : V}
    {tail : List (V × V)} (hL : G.IsForcingSeq B ((v, w) :: tail))
    (hadj : G.Adj v u) (huw : u ≠ w) :
    G.IsForcingSeq (insert w (B \ {u})) ((v, u) :: tail) := by
  have huB : u ∈ B := hL.mem_of_adj_fst_head_ne hadj huw
  have hzf₀ := (G.zeroForces_iff _ _ _).mp
    (by simpa using (G.isForcingSeq_iff B ((v, w) :: tail)).mp hL ⟨0, by simp⟩)
  rw [isForcingSeq_iff]; intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.val_zero, forcingPrefix_zero, zeroForces_iff]
    refine ⟨Set.mem_insert_of_mem w
        ⟨hzf₀.1, fun hvu ↦ (G.ne_of_adj hadj) (Set.mem_singleton_iff.mp hvu)⟩,
      fun hm ↦ (Set.mem_insert_iff.mp hm).elim huw fun ⟨_, h_not⟩ ↦ h_not rfl,
      hadj, fun z hvz hz ↦ ?_⟩
    have hzB : z ∈ B := by_contra fun hnB ↦
      hz (Set.mem_insert_iff.mpr (Or.inl (hzf₀.2.2.2 z hvz hnB)))
    exact by_contra fun hzu ↦ hz (Set.mem_insert_of_mem w ⟨hzB, hzu⟩)
  | succ k =>
    have hpref_eq : forcingPrefix (insert w (B \ {u})) ((v, u) :: tail) (k.val + 1) =
        forcingPrefix B ((v, w) :: tail) (k.val + 1) := by
      simpa only [forcingPrefix_def, List.take_succ_cons, List.map_cons,
        show ∀ (a : V) (l : List V), ({z | z ∈ a :: l} : Set V) = insert a {z | z ∈ l} by
          intro a l; ext; simp] using
        insert_sdiff_union_cons_eq (T := {z | z ∈ (tail.take k.val).map Prod.snd}) (w := w) huB
    simpa [hpref_eq] using (G.isForcingSeq_iff B ((v, w) :: tail)).mp hL ⟨k.val + 1, by simp⟩

/-- Neighbor trading preserves the terminal set of colored vertices. -/
lemma IsForcingSeq.neighbor_trade_union_map_snd_eq {G : SimpleGraph V} {B : Set V} {v w u : V}
    {tail : List (V × V)} (hL : G.IsForcingSeq B ((v, w) :: tail))
    (hadj : G.Adj v u) (huw : u ≠ w) :
    insert w (B \ {u}) ∪ {z | z ∈ ((v, u) :: tail).map Prod.snd} =
      B ∪ {z | z ∈ ((v, w) :: tail).map Prod.snd} := by
  simpa only [List.map_cons,
    show ∀ (a : V) (l : List V), ({z | z ∈ a :: l} : Set V) = insert a {z | z ∈ l} by
      intro a l; ext; simp] using
    insert_sdiff_union_cons_eq (T := {z | z ∈ tail.map Prod.snd}) (w := w)
      (hL.mem_of_adj_fst_head_ne hadj huw)

/-- If `(v, w) :: tail` from `B` covers `Set.univ`, then `(v, u) :: tail` from `insert w (B \ {u})`
also covers `Set.univ`. -/
lemma neighbor_trade_union_map_snd_eq_univ {B : Set V} {v w u : V} {tail : List (V × V)}
    (huniv : B ∪ {z | z ∈ ((v, w) :: tail).map Prod.snd} = Set.univ) :
    insert w (B \ {u}) ∪ {z | z ∈ ((v, u) :: tail).map Prod.snd} = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
  have hz : z ∈ B ∪ {z | z ∈ ((v, w) :: tail).map Prod.snd} := huniv ▸ Set.mem_univ z
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, List.map_cons, List.mem_cons] at hz ⊢
  exact hz.elim (fun hzB ↦ (em (z = u)).elim (Or.inr ∘ Or.inl) fun hzu ↦ Or.inl (Or.inr ⟨hzB, hzu⟩))
    fun ht ↦ ht.elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inr)

/-- Neighbor trading on a full forcing sequence from `B` produces a zero forcing set
`insert w (B \ {u})`. -/
theorem IsForcingSeq.isZeroForcingSet_neighbor_trade {G : SimpleGraph V} {B : Set V} {v w u : V}
    {tail : List (V × V)} (hL : G.IsForcingSeq B ((v, w) :: tail))
    (huniv : B ∪ {z | z ∈ ((v, w) :: tail).map Prod.snd} = Set.univ)
    (hadj : G.Adj v u) (huw : u ≠ w) :
    G.IsZeroForcingSet (insert w (B \ {u})) :=
  isZeroForcingSet_of_isForcingSeq (hL.neighbor_trade hadj huw)
    (neighbor_trade_union_map_snd_eq_univ huniv)

/-- On a finite graph, first-step neighbor trading preserves set cardinality. -/
theorem IsForcingSeq.ncard_neighbor_trade_eq [Finite V] {G : SimpleGraph V} {B : Set V}
    {v w u : V} {tail : List (V × V)} (hL : G.IsForcingSeq B ((v, w) :: tail))
    (hadj : G.Adj v u) (huw : u ≠ w) : (insert w (B \ {u})).ncard = B.ncard := by
  have hwB : w ∉ B := ((G.zeroForces_iff _ _ _).mp
    (by simpa using (G.isForcingSeq_iff B ((v, w) :: tail)).mp hL ⟨0, by simp⟩)).2.1
  rw [Set.ncard_insert_of_notMem (fun h : w ∈ B \ {u} ↦ hwB h.1) (Set.toFinite _),
    Set.ncard_sdiff_singleton_add_one (hL.mem_of_adj_fst_head_ne hadj huw) (Set.toFinite B)]

/-- First-step neighbor trading on a full forcing sequence from a minimum zero forcing set in a
finite graph produces another minimum zero forcing set. -/
theorem IsForcingSeq.isMinimumZeroForcingSet_neighbor_trade [Finite V] {G : SimpleGraph V}
    {B : Set V} {v w u : V} {tail : List (V × V)} (hL : G.IsForcingSeq B ((v, w) :: tail))
    (huniv : B ∪ {z | z ∈ ((v, w) :: tail).map Prod.snd} = Set.univ)
    (hadj : G.Adj v u) (huw : u ≠ w) (hB : G.IsMinimumZeroForcingSet B) :
    G.IsMinimumZeroForcingSet (insert w (B \ {u})) :=
  isMinimumZeroForcingSet_iff_ncard_eq.mpr ⟨hL.isZeroForcingSet_neighbor_trade huniv hadj huw,
    (hL.ncard_neighbor_trade_eq hadj huw).trans (isMinimumZeroForcingSet_iff_ncard_eq.mp hB).2⟩

private lemma isForcingSeq_append_local {G : SimpleGraph V} {B : Set V} {L₁ L₂ : List (V × V)}
    (h₁ : G.IsForcingSeq B L₁) (h₂ : G.IsForcingSeq (B ∪ {v | v ∈ L₁.map Prod.snd}) L₂) :
    G.IsForcingSeq B (L₁ ++ L₂) := by
  rw [isForcingSeq_iff] at h₁ h₂ ⊢; intro i; by_cases hi : i.val < L₁.length
  · rw [show forcingPrefix B (L₁ ++ L₂) i.val = forcingPrefix B L₁ i.val by
      simp [forcingPrefix_def, List.take_append_of_le_length hi.le]]
    simpa [List.getElem_append_left hi] using h₁ ⟨i.val, hi⟩
  · have hlen : i.val < L₁.length + L₂.length := List.length_append ▸ i.isLt
    rw [show forcingPrefix B (L₁ ++ L₂) i.val =
        forcingPrefix (B ∪ {v | v ∈ L₁.map Prod.snd}) L₂ (i.val - L₁.length) by
      ext v; simp only [mem_forcingPrefix, List.take_append,
        List.take_of_length_le (Nat.le_of_not_lt hi), List.map_append, List.mem_append,
        Set.mem_union, Set.mem_ofPred_eq]; tauto]
    simpa [List.getElem_append_right (Nat.le_of_not_lt hi)] using h₂ ⟨i.val - L₁.length, by omega⟩

private lemma isForcingSeq_right_of_append {G : SimpleGraph V} {B : Set V} {L₁ L₂ : List (V × V)}
    (h : G.IsForcingSeq B (L₁ ++ L₂)) : G.IsForcingSeq (B ∪ {v | v ∈ L₁.map Prod.snd}) L₂ := by
  rw [isForcingSeq_iff] at h ⊢; intro j
  have hpref : forcingPrefix B (L₁ ++ L₂) (L₁.length + j.val) =
      forcingPrefix (B ∪ {v | v ∈ L₁.map Prod.snd}) L₂ j.val := by
    ext v; simp only [mem_forcingPrefix, List.take_append,
      List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.map_append,
      List.mem_append, Set.mem_union, Set.mem_ofPred_eq]; tauto
  simpa [hpref, List.getElem_append_right (Nat.le_add_right L₁.length j.val)] using
    h ⟨L₁.length + j.val, by simp⟩

private lemma exists_split_first_adj {G : SimpleGraph V} {L : List (V × V)} {x : V}
    (hex : ∃ p ∈ L, G.Adj p.1 x) : ∃ (L₁ : List (V × V)) (a b : V) (L₂ : List (V × V)),
      L = L₁ ++ (a, b) :: L₂ ∧ G.Adj a x ∧ ∀ p ∈ L₁, ¬ G.Adj p.1 x := by
  induction L with
  | nil => obtain ⟨_, hp, _⟩ := hex; cases hp
  | cons hd tl ih =>
    by_cases hadj : G.Adj hd.1 x
    · exact ⟨[], hd.1, hd.2, tl, rfl, hadj, by simp⟩
    · obtain ⟨p, hp, hp_adj⟩ := hex
      obtain ⟨L₁, a, b, L₂, rfl, hax, hno⟩ :=
        ih ⟨p, (List.mem_cons.mp hp).resolve_left fun h ↦ hadj (h ▸ hp_adj), hp_adj⟩
      exact ⟨hd :: L₁, a, b, L₂, rfl, hax,
        fun q hq ↦ (List.mem_cons.mp hq).elim (fun h ↦ h ▸ hadj) (hno q)⟩

private lemma isForcingSeq_sdiff_of_forall_not_adj {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} {x : V} (hL : G.IsForcingSeq B L) (hxF : x ∉ L.map Prod.fst)
    (hxSnd : x ∉ L.map Prod.snd) (hno : ∀ p ∈ L, ¬ G.Adj p.1 x) : G.IsForcingSeq (B \ {x}) L := by
  rw [isForcingSeq_iff]; intro i
  have hfi := (G.zeroForces_iff _ _ _).mp ((G.isForcingSeq_iff B L).mp hL i)
  have hmem_i : L[i] ∈ L := List.getElem_mem i.isLt
  have hpref : ∀ z : V, z ∈ forcingPrefix (B \ {x}) L i.val ↔
      z ∈ forcingPrefix B L i.val ∧ z ≠ x := fun z ↦ by
    simp only [mem_forcingPrefix, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨hz, hzx⟩ ↦ ⟨Or.inl hz, hzx⟩) fun htake ↦
        ⟨Or.inr htake, fun hzx ↦ hxSnd (List.take_subset i.val (L.map Prod.snd)
          (by rwa [List.map_take, hzx] at htake))⟩,
      fun ⟨hz, hzx⟩ ↦ hz.elim (fun hzB ↦ Or.inl ⟨hzB, hzx⟩) Or.inr⟩
  exact (zeroForces_iff _ _ _ _).mpr
    ⟨(hpref _).mpr ⟨hfi.1, fun heq ↦ hxF (List.mem_map.mpr ⟨L[i], hmem_i, heq⟩)⟩,
      fun hm ↦ hfi.2.1 ((hpref _).mp hm).1, hfi.2.2.1, fun w haw hwP ↦ hfi.2.2.2 w haw fun hm ↦
        hwP ((hpref w).mpr ⟨hm, fun hwx ↦ hno L[i] hmem_i (hwx ▸ haw)⟩)⟩

/-- **Minimum zero forcing set avoidance (Barioli et al., 2010)**: in any finite graph `G` with no
isolated vertices, for every vertex `x` there exists a minimum zero forcing set `B` of `G` with
`x ∉ B`. -/
theorem exists_isMinimumZeroForcingSet_notMem [Finite V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) (x : V) :
    ∃ B : Set V, G.IsMinimumZeroForcingSet B ∧ x ∉ B := by
  obtain ⟨B₀, hB₀⟩ := G.exists_isMinimumZeroForcingSet
  by_cases hxB₀ : x ∈ B₀
  · obtain ⟨L, hL, hnodup, hdisj, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hB₀.1
    by_cases hxF : x ∈ L.map Prod.fst
    · exact ⟨forcingReversalSet L, hL.isMinimumZeroForcingSet_forcingReversalSet huniv hB₀,
        by simpa using hxF⟩
    · by_cases hex : ∃ p ∈ L, G.Adj p.1 x
      · obtain ⟨L₁, a, b, L₂, rfl, hax, hno⟩ := exists_split_first_adj hex
        let C : Set V := B₀ ∪ {v | v ∈ L₁.map Prod.snd}
        have htail : G.IsForcingSeq C ((a, b) :: L₂) := isForcingSeq_right_of_append hL
        have hbC : b ∉ C := ((G.zeroForces_iff _ _ _).mp
          (by simpa using (G.isForcingSeq_iff C ((a, b) :: L₂)).mp htail ⟨0, by simp⟩)).2.1
        have hxb : x ≠ b := fun heq ↦ hbC (Or.inl (heq ▸ hxB₀))
        have hxSnd : x ∉ L₁.map Prod.snd := fun hm ↦ Set.disjoint_left.mp hdisj hxB₀
          (by simp only [Set.mem_ofPred_eq, List.map_append, List.mem_append]; exact Or.inl hm)
        let B : Set V := insert b (B₀ \ {x})
        have hL₁_B : G.IsForcingSeq B L₁ := by
          have hL₁₀ : G.IsForcingSeq B₀ L₁ := (isForcingSeq_iff _ _ _).mpr fun j ↦ by
            have hstep := (G.isForcingSeq_iff B₀ (L₁ ++ (a, b) :: L₂)).mp hL ⟨j.val, by simp; omega⟩
            simp only [Fin.getElem_fin, List.getElem_append_left j.isLt] at hstep
            simpa [forcingPrefix_def, List.take_append_of_le_length j.isLt.le] using hstep
          have hL₁_diff := isForcingSeq_sdiff_of_forall_not_adj hL₁₀
            (fun hm ↦ hxF (by simp [hm])) hxSnd hno
          rw [isForcingSeq_iff] at hL₁_diff ⊢; intro j
          have hstep := (G.zeroForces_iff _ _ _).mp (hL₁_diff j)
          have hwb : L₁[j].2 ≠ b := fun heq ↦ (List.disjoint_of_nodup_append
            (by simpa using hnodup : (L₁.map Prod.snd ++ b :: L₂.map Prod.snd).Nodup))
            (List.mem_map.mpr ⟨L₁[j], List.getElem_mem j.isLt, heq⟩) List.mem_cons_self
          have hsub : forcingPrefix (B₀ \ {x}) L₁ j.val ⊆ forcingPrefix B L₁ j.val :=
            fun z hz ↦ hz.imp_left (Set.mem_insert_of_mem b)
          exact (G.zeroForces_iff _ _ _).mpr ⟨hsub hstep.1,
            fun hm ↦ hm.elim (fun hmB ↦ (Set.mem_insert_iff.mp hmB).elim hwb
              fun hd ↦ hstep.2.1 (Or.inl hd)) fun ht ↦ hstep.2.1 (Or.inr ht),
            hstep.2.2.1, fun w haw hwP ↦ hstep.2.2.2 w haw fun hm ↦ hwP (hsub hm)⟩
        have hB_union : B ∪ {v | v ∈ L₁.map Prod.snd} = insert b (C \ {x}) := by
          ext z; simp only [B, C, Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff,
            Set.mem_singleton_iff, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ h.elim (fun hb ↦ hb.elim Or.inl fun ⟨hz, hzx⟩ ↦ Or.inr ⟨Or.inl hz, hzx⟩)
              fun hzL₁ ↦ Or.inr ⟨Or.inr hzL₁, fun hzx ↦ hxSnd (hzx ▸ hzL₁)⟩,
            fun h ↦ h.elim (Or.inl ∘ Or.inl) fun ⟨hc, hzx⟩ ↦
              hc.elim (fun hz ↦ Or.inl (Or.inr ⟨hz, hzx⟩)) Or.inr⟩
        have htraded_univ : B ∪ {v | v ∈ (L₁ ++ (a, x) :: L₂).map Prod.snd} = Set.univ := by
          refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
          have hz : z ∈ B₀ ∪ {v | v ∈ (L₁ ++ (a, b) :: L₂).map Prod.snd} := huniv ▸ Set.mem_univ z
          simp only [B, Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
            Set.mem_ofPred_eq, List.map_append, List.map_cons, List.mem_append,
            List.mem_cons] at hz ⊢
          exact hz.elim (fun hzB₀ ↦ (em (z = x)).elim (Or.inr ∘ Or.inr ∘ Or.inl)
              fun hzx ↦ Or.inl (Or.inr ⟨hzB₀, hzx⟩))
            fun hr ↦ hr.elim (Or.inr ∘ Or.inl) fun hrb ↦
              hrb.elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)
        have hcardB : B.ncard = B₀.ncard := by
          rw [Set.ncard_insert_of_notMem (fun hm : b ∈ B₀ \ {x} ↦ hbC (Or.inl hm.1))
              (Set.toFinite _), Set.ncard_sdiff_singleton_add_one hxB₀ (Set.toFinite B₀)]
        exact ⟨B, isMinimumZeroForcingSet_iff_ncard_eq.mpr
          ⟨isZeroForcingSet_of_isForcingSeq
              (isForcingSeq_append_local hL₁_B (hB_union.symm ▸ htail.neighbor_trade hax hxb))
              htraded_univ, hcardB.trans (isMinimumZeroForcingSet_iff_ncard_eq.mp hB₀).2⟩,
          fun hm ↦ (Set.mem_insert_iff.mp hm).elim hxb fun ⟨_, h_not⟩ ↦ h_not rfl⟩
      · push Not at hex
        have hxSnd : x ∉ L.map Prod.snd := Set.disjoint_left.mp hdisj hxB₀
        have hsub_compl : ({x}ᶜ : Set V) ⊆ G.zeroForcingClosure (B₀ \ {x}) := by
          have heq : (B₀ \ {x}) ∪ {v | v ∈ L.map Prod.snd} = ({x}ᶜ : Set V) := by
            ext z; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
              Set.mem_ofPred_eq, Set.mem_compl_iff]
            exact ⟨fun h hzx ↦ h.elim (fun ⟨_, hne⟩ ↦ hne hzx) fun hm ↦ hxSnd (hzx ▸ hm),
              fun hzx ↦ (huniv ▸ Set.mem_univ z : z ∈ B₀ ∪ _).elim
                (fun hz ↦ Or.inl ⟨hz, hzx⟩) Or.inr⟩
          exact heq ▸ ((isForcingSeq_sdiff_of_forall_not_adj hL hxF hxSnd hex)
            |>.subset_zeroForcingClosure)
        have hzf_compl : G.zeroForcingClosure ({x}ᶜ : Set V) = Set.univ :=
          (G.isZeroForcingSet_iff _).mp (not_not.mp ((G.isFailedZeroForcingSet_iff _).mp.mt
            ((G.isFailedZeroForcingSet_compl_singleton_iff_isIsolated x).not.mpr (hiso x))))
        exact (((G.isMinimalZeroForcingSet_iff_sdiff_singleton B₀).mp
          hB₀.isMinimalZeroForcingSet).2 x hxB₀ (Set.eq_univ_of_univ_subset <| by
            rw [← hzf_compl, ← G.zeroForcingClosure_idem (B₀ \ {x})]
            exact zeroForcingClosure_mono hsub_compl)).elim
  · exact ⟨B₀, hB₀, hxB₀⟩

/-- Every nonempty finite graph with no isolated vertices admits at least two distinct minimum zero
forcing sets. -/
theorem exists_ne_isMinimumZeroForcingSet [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    ∃ B₁ B₂ : Set V, B₁ ≠ B₂ ∧ G.IsMinimumZeroForcingSet B₁ ∧ G.IsMinimumZeroForcingSet B₂ := by
  obtain ⟨B₁, hB₁⟩ := G.exists_isMinimumZeroForcingSet
  obtain ⟨x, hx⟩ : B₁.Nonempty := Set.ne_empty_iff_nonempty.mp fun h ↦ not_isEmpty_of_nonempty V
    (G.isZeroForcingSet_empty_iff.mp (h ▸ ((G.isMinimumZeroForcingSet_iff B₁).mp hB₁).1))
  obtain ⟨B₂, hB₂, hx₂⟩ := exists_isMinimumZeroForcingSet_notMem hiso x
  exact ⟨B₁, B₂, fun heq ↦ hx₂ (heq ▸ hx), hB₁, hB₂⟩

end ReversalAndTrading

end SimpleGraph
