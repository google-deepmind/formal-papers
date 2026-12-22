module

public import PaperLib.Combinatorics.Digraph.MajorityTournament.Domination

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# $k$-Majority Tournaments, VC-Dimension, and Extremal Domination

This module develops the theory of **$k$-majority tournaments** on arbitrary and finite vertex
types, proving their fundamental structural properties, the ABKKW (Alon–Brightwell–Kierstead–
Kostochka–Winkler) $O(k \log k)$ upper bound on domination numbers via VC-dimension and
$\varepsilon$-nets, and the well-definedness and monotonicity of the extremal maximum domination
function $F(k)$:

1. **Majority adjacency and $k$-majority tournaments (`PaperLib.Digraph.majorityAdj`,
   `PaperLib.Digraph.IsKMajorityTournament`)**: given a profile `P : Fin m → LinearOrder V`,
   `majorityAdj P k` places an arc $u \to v$ whenever $u$ lies above $v$ ($v < u$) in at least
   $k$ orders of $P$. A digraph `D` is a $k$-majority tournament if $1 \le k$ and
   $D = \mathrm{majorityAdj}\;P\;k$ for some profile $P$ of $2k - 1$ linear orders. Every
   $k$-majority tournament is a tournament on an arbitrary (even infinite) vertex type, invariant
   under digraph isomorphism, monotone in $k$ via padding with reversed pairs `(L, dualL)`, and
   at $k = 1$ coincides with transitive tournaments
   (`PaperLib.Digraph.isKMajorityTournament_one_iff`).
2. **VC-dimension and the ABKKW $O(k \log k)$ domination bound**: the closed in-neighborhood
   family `inClosedNeighborFamily D` of a finite $k$-majority tournament satisfies the trace bound
   `#((inClosedNeighborFamily D).trace S) ≤ (#S + 1) ^ (2 * k - 1) + #S`, yielding
   `(inClosedNeighborFamily D).vcDim ≤ 5 + ⌊4(2k - 1) log(4(2k - 1))⌋₊` and hence
   `dominationNumber D ≤ C * k * log k` uniformly across vertex universes.
3. **Extremal maximum domination number $F(k)$ (`PaperLib.Digraph.majorityDominationSet`,
   `PaperLib.Digraph.majorityDominationMax`)**: `PaperLib.Digraph.bddAbove_majorityDominationSet`
   establishes boundedness of domination numbers over all finite $k$-majority tournaments
   unconditionally in standard Lean axioms, yielding `F(k) = sSup (majorityDominationSet k)`
   together with realization on `Fin n`, `F(0) = 0`, `F(1) = 1`, monotonicity `F(k₁) ≤ F(k₂)`,
   and the asymptotic upper bound `F(k) ≤ C * k * log k` for `2 ≤ k`.
4. **Concrete witnesses (`Digraph.cycTournamentFinThree`)**: `cycTournamentFinThree` on `Fin 3`
   is a `2`-majority tournament (witnessed by three cyclic linear orders) but not a `1`-majority
   tournament, giving `2 ≤ majorityDominationMax 2`.

## Main declarations

- `PaperLib.Digraph.majorityAdj`, `PaperLib.Digraph.majorityAdj_def`,
  `PaperLib.Digraph.majorityAdj_adj`, `PaperLib.Digraph.majorityAdj_adj_iff_card_filter`,
  `PaperLib.Digraph.majorityAdj_irrefl`
- `PaperLib.Digraph.IsKMajorityTournament`, `PaperLib.Digraph.isKMajorityTournament_def`,
  `PaperLib.Digraph.isKMajorityTournament_iff`, `PaperLib.Digraph.IsKMajorityTournament.pos`,
  `PaperLib.Digraph.IsKMajorityTournament.isTournament`,
  `PaperLib.Digraph.Iso.isKMajorityTournament_iff`,
  `PaperLib.Digraph.IsKMajorityTournament.mono`,
  `PaperLib.Digraph.isKMajorityTournament_one_iff`
- `PaperLib.Digraph.IsKMajorityTournament.card_trace_inClosedNeighborFamily_le`,
  `PaperLib.Digraph.IsKMajorityTournament.vcDim_inClosedNeighborFamily_le`,
  `PaperLib.Digraph.IsKMajorityTournament.dominationNumber_le`,
  `PaperLib.Digraph.exists_abkkw_const_dominationNumber_le`
- `PaperLib.Digraph.majorityDominationSet`, `PaperLib.Digraph.bddAbove_majorityDominationSet`,
  `PaperLib.Digraph.majorityDominationMax`,
  `PaperLib.Digraph.IsKMajorityTournament.dominationNumber_le_majorityDominationMax`,
  `PaperLib.Digraph.exists_isKMajorityTournament_dominationNumber_eq_majorityDominationMax`,
  `PaperLib.Digraph.majorityDominationMax_zero`, `PaperLib.Digraph.majorityDominationMax_one`,
  `PaperLib.Digraph.majorityDominationMax_mono`,
  `PaperLib.Digraph.majorityDominationMax_le_mul_log`
- `PaperLib.Digraph.isKMajorityTournament_two_cycTournamentFinThree`,
  `PaperLib.Digraph.not_isKMajorityTournament_one_cycTournamentFinThree`,
  `PaperLib.Digraph.two_le_majorityDominationMax_two`

## References

- N. Alon, G. Brightwell, H. A. Kierstead, A. V. Kostochka, and P. Winkler, *Dominating sets in
  $k$-majority tournaments*, Journal of Combinatorial Theory, Series B (2005),
  https://doi.org/10.1016/j.jctb.2005.09.003.
- D. Haussler and E. Welzl, *Epsilon-nets and simplex range queries*, Discrete & Computational
  Geometry (1987), https://doi.org/10.1007/bf02187876.
- N. Sauer, *On the density of families of sets*, Journal of Combinatorial Theory, Series A (1972),
  https://doi.org/10.1016/0097-3165(72)90019-2.
- J. W. Moon, *Topics on Tournaments*, Holt, Rinehart and Winston (1968).
- N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley (2008),
  https://doi.org/10.1002/9780470277331.
* Jiangdong Ai, Xiangjie Yi, *The maximum domination number of $k$-majority tournaments*,
  arXiv:2607.23148 (2026) (source licensed under CC BY 4.0).
-/

open Digraph
open scoped Finset

public section

namespace PaperLib.Digraph

/-! ### 1. Majority adjacency and $k$-majority tournaments -/

section MajorityTournaments

/-- The reversed linear order on `V` obtained from `OrderDual.instLinearOrder` along
`OrderDual.toDual`. -/
@[instance_reducible]
private def dualLinearOrder {V : Type*} (L : LinearOrder V) : LinearOrder V :=
  @LinearOrder.lift' V Vᵒᵈ (@OrderDual.instLinearOrder V L) OrderDual.toDual
    (fun _ _ h ↦ OrderDual.toDual_inj.mp h)

private lemma dualLinearOrder_lt_iff {V : Type*} (L : LinearOrder V) (u v : V) :
    @LT.lt V (dualLinearOrder L).toLT u v ↔ @LT.lt V L.toLT v u := by
  let inst : LinearOrder V := L
  exact OrderDual.toDual_lt_toDual

/-- The `k`-threshold majority digraph of an `m`-tuple of linear orders `P : Fin m → LinearOrder V`,
having a directed arc `u → v` whenever `u` lies above `v` (`v < u`) in at least `k` orders. -/
@[expose] def majorityAdj {V : Type*} {m : ℕ} (P : Fin m → LinearOrder V) (k : ℕ) :
    Digraph V where
  Adj u v := k ≤ Nat.card {j : Fin m // @LT.lt V (P j).toLT v u}

/-- Definitional unfolding of `PaperLib.Digraph.majorityAdj`. -/
theorem majorityAdj_def {V : Type*} {m : ℕ} (P : Fin m → LinearOrder V) (k : ℕ) :
    majorityAdj P k =
      ⟨fun u v ↦ k ≤ Nat.card {j : Fin m // @LT.lt V (P j).toLT v u}⟩ :=
  rfl

/-- Adjacency characterization for `PaperLib.Digraph.majorityAdj`. -/
@[simp, grind =]
theorem majorityAdj_adj {V : Type*} {m : ℕ} (P : Fin m → LinearOrder V) (k : ℕ) (u v : V) :
    (majorityAdj P k).Adj u v ↔ k ≤ Nat.card {j : Fin m // @LT.lt V (P j).toLT v u} :=
  Iff.rfl

/-- Finset-filter cardinality characterization of adjacency in `PaperLib.Digraph.majorityAdj`. -/
theorem majorityAdj_adj_iff_card_filter {V : Type*} {m : ℕ} (P : Fin m → LinearOrder V) (k : ℕ)
    (u v : V) [DecidablePred fun j : Fin m ↦ @LT.lt V (P j).toLT v u] :
    (majorityAdj P k).Adj u v ↔
      k ≤ (Finset.univ.filter fun j : Fin m ↦ @LT.lt V (P j).toLT v u).card := by
  rw [majorityAdj_adj, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- For `1 ≤ k`, `majorityAdj P k` is irreflexive (loopless). -/
theorem majorityAdj_irrefl {V : Type*} {m : ℕ} (P : Fin m → LinearOrder V) {k : ℕ}
    (hk : 1 ≤ k) (u : V) : ¬ (majorityAdj P k).Adj u u := by
  classical
  rw [majorityAdj_adj_iff_card_filter]
  have hempty : (Finset.univ.filter fun j : Fin m ↦ @LT.lt V (P j).toLT u u) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ @lt_irrefl V (P j).toPreorder u
  rw [hempty, Finset.card_empty]
  omega

/-- A digraph `D` on `V` is a **`k`-majority tournament** if `1 ≤ k` and `D` arises as
`majorityAdj P k` for some profile `P` of `2 * k - 1` linear orders on `V`. -/
@[expose] def IsKMajorityTournament {V : Type*} (D : Digraph V) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ P : Fin (2 * k - 1) → LinearOrder V, D = majorityAdj P k

/-- Definitional unfolding of `PaperLib.Digraph.IsKMajorityTournament`. -/
theorem isKMajorityTournament_def {V : Type*} (D : Digraph V) (k : ℕ) :
    IsKMajorityTournament D k =
      (1 ≤ k ∧ ∃ P : Fin (2 * k - 1) → LinearOrder V, D = majorityAdj P k) :=
  rfl

/-- Characterization of `PaperLib.Digraph.IsKMajorityTournament`. -/
@[grind =]
theorem isKMajorityTournament_iff {V : Type*} {D : Digraph V} {k : ℕ} :
    IsKMajorityTournament D k ↔
      1 ≤ k ∧ ∃ P : Fin (2 * k - 1) → LinearOrder V, D = majorityAdj P k :=
  Iff.rfl

/-- Every `k`-majority tournament parameter satisfies `1 ≤ k`. -/
theorem IsKMajorityTournament.pos {V : Type*} {D : Digraph V} {k : ℕ}
    (hD : IsKMajorityTournament D k) : 1 ≤ k :=
  hD.1

/-- Every `k`-majority tournament on an arbitrary (finite or infinite) vertex type `V` is a
tournament. -/
theorem IsKMajorityTournament.isTournament {V : Type*} {D : Digraph V} {k : ℕ}
    (hD : IsKMajorityTournament D k) : D.IsTournament := by
  classical
  obtain ⟨hk, P, rfl⟩ := hD
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨majorityAdj_irrefl P hk, fun u v hne ↦ ?_⟩
  rw [majorityAdj_adj_iff_card_filter, majorityAdj_adj_iff_card_filter]
  have hnot : ∀ j : Fin (2 * k - 1),
      (@LT.lt V (P j).toLT u v) ↔ ¬ (@LT.lt V (P j).toLT v u) := fun j ↦
    ⟨@lt_asymm V (P j).toPreorder u v,
      fun h ↦ (@lt_or_gt_of_ne V (P j) u v hne).resolve_right h⟩
  have hsum :
      (Finset.univ.filter fun j : Fin (2 * k - 1) ↦ @LT.lt V (P j).toLT v u).card +
        (Finset.univ.filter fun j : Fin (2 * k - 1) ↦ @LT.lt V (P j).toLT u v).card =
        2 * k - 1 := by
    have hfilt :
        (Finset.univ.filter fun j : Fin (2 * k - 1) ↦ @LT.lt V (P j).toLT u v) =
          Finset.univ.filter fun j : Fin (2 * k - 1) ↦ ¬ @LT.lt V (P j).toLT v u := by
      ext j
      simp [hnot j]
    rw [hfilt, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  omega

private lemma iso_isKMajorityTournament {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {k : ℕ} (hD : IsKMajorityTournament D k) : IsKMajorityTournament E k := by
  obtain ⟨hk, P, hDA⟩ := hD
  refine ⟨hk, fun j ↦ @LinearOrder.lift' W V (P j) φ.symm φ.symm.injective, ?_⟩
  ext x y
  have hadj : E.Adj x y ↔ D.Adj (φ.symm x) (φ.symm y) := by
    conv_lhs => rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y]
    exact φ.map_rel_iff
  rw [hadj]
  simp only [hDA, majorityAdj_adj]
  rfl

/-- Digraph isomorphisms preserve and reflect the `k`-majority tournament property. -/
theorem Iso.isKMajorityTournament_iff {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {k : ℕ} :
    IsKMajorityTournament D k ↔ IsKMajorityTournament E k :=
  ⟨iso_isKMajorityTournament φ, iso_isKMajorityTournament φ.symm⟩

/-- Monotonicity of `k`-majority realizability: every `k₁`-majority tournament is also a
`k₂`-majority tournament for `k₁ ≤ k₂`, obtained by padding with `(L, dualL)` pairs. -/
theorem IsKMajorityTournament.mono {V : Type*} {D : Digraph V} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hD : IsKMajorityTournament D k₁) : IsKMajorityTournament D k₂ := by
  classical
  obtain ⟨hk₁, P, rfl⟩ := hD
  have hk₂ : 1 ≤ k₂ := hk₁.trans hk
  let d : ℕ := k₂ - k₁
  have hlen : 2 * k₁ - 1 + (d + d) = 2 * k₂ - 1 := by omega
  let L₀ : LinearOrder V := P ⟨0, by omega⟩
  let e : Fin (2 * k₁ - 1) ⊕ (Fin d ⊕ Fin d) ≃ Fin (2 * k₂ - 1) :=
    ((Equiv.sumCongr (Equiv.refl (Fin (2 * k₁ - 1))) finSumFinEquiv).trans
      finSumFinEquiv).trans (finCongr hlen)
  let Q : Fin (2 * k₂ - 1) → LinearOrder V :=
    Sum.elim P (Sum.elim (fun _ ↦ L₀) (fun _ ↦ dualLinearOrder L₀)) ∘ e.symm
  refine ⟨hk₂, Q, ?_⟩
  ext u v
  rw [majorityAdj_adj_iff_card_filter, majorityAdj_adj_iff_card_filter,
    Finset.card_filter, Finset.card_filter]
  have hsum_Q :
      (∑ j : Fin (2 * k₂ - 1), if @LT.lt V (Q j).toLT v u then 1 else 0) =
        (∑ j : Fin (2 * k₁ - 1), if @LT.lt V (P j).toLT v u then 1 else 0) +
          ((∑ _t : Fin d, if @LT.lt V L₀.toLT v u then 1 else 0) +
            (∑ _t : Fin d, if @LT.lt V L₀.toLT u v then 1 else 0)) := by
    refine (Fintype.sum_equiv e.symm _
      (fun x ↦ if @LT.lt V (Sum.elim P
        (Sum.elim (fun _ ↦ L₀) (fun _ ↦ dualLinearOrder L₀)) x).toLT v u
        then 1 else 0)
      fun _ ↦ rfl).trans ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ if_congr Iff.rfl rfl rfl)
      (congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ if_congr Iff.rfl rfl rfl)
        (Finset.sum_congr rfl fun _ _ ↦ if_congr (dualLinearOrder_lt_iff L₀ v u) rfl rfl))
  rw [hsum_Q]
  by_cases huv : u = v
  · subst huv
    have hsum0 :
        (∑ j : Fin (2 * k₁ - 1), if @LT.lt V (P j).toLT u u then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (@lt_irrefl V (P j).toPreorder u)
    have hsum1 : (∑ _t : Fin d, if @LT.lt V L₀.toLT u u then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (@lt_irrefl V L₀.toPreorder u)
    rw [hsum0, hsum1]
    omega
  · have hpair :
        (if @LT.lt V L₀.toLT v u then 1 else 0) +
          (if @LT.lt V L₀.toLT u v then 1 else 0) = 1 := by
      rcases @lt_or_gt_of_ne V L₀ u v huv with hlt | hgt
      · have hnot : ¬ @LT.lt V L₀.toLT v u := @lt_asymm V L₀.toPreorder u v hlt
        simp [hlt, hnot]
      · have hnot : ¬ @LT.lt V L₀.toLT u v := @lt_asymm V L₀.toPreorder v u hgt
        simp [hgt, hnot]
    have hpad :
        (∑ _t : Fin d, if @LT.lt V L₀.toLT v u then 1 else 0) +
          (∑ _t : Fin d, if @LT.lt V L₀.toLT u v then 1 else 0) = d := by
      rw [← Finset.sum_add_distrib]
      simp [hpair]
    rw [hpad]
    omega

/-- A digraph is a `1`-majority tournament if and only if it is a transitive tournament. -/
theorem isKMajorityTournament_one_iff {V : Type*} {D : Digraph V} :
    IsKMajorityTournament D 1 ↔ D.IsTournament ∧ IsTrans V D.Adj := by
  classical
  refine ⟨fun hD ↦ ⟨hD.isTournament, ?_⟩, fun ⟨hD, htrans⟩ ↦ ?_⟩
  · obtain ⟨-, P, rfl⟩ := hD
    refine ⟨fun u v w huv hvw ↦ ?_⟩
    rw [majorityAdj_adj_iff_card_filter] at huv hvw ⊢
    have h0_uv : @LT.lt V (P 0).toLT v u := by
      by_contra hnot
      have hempty :
          (Finset.univ.filter fun j : Fin (2 * 1 - 1) ↦ @LT.lt V (P j).toLT v u) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _
        have hj : j = 0 := Fin.ext (by omega)
        exact hj ▸ hnot
      rw [hempty, Finset.card_empty] at huv
      omega
    have h0_vw : @LT.lt V (P 0).toLT w v := by
      by_contra hnot
      have hempty :
          (Finset.univ.filter fun j : Fin (2 * 1 - 1) ↦ @LT.lt V (P j).toLT w v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _
        have hj : j = 0 := Fin.ext (by omega)
        exact hj ▸ hnot
      rw [hempty, Finset.card_empty] at hvw
      omega
    have h0_uw : @LT.lt V (P 0).toLT w u := @lt_trans V (P 0).toPreorder w v u h0_vw h0_uv
    have hmem :
        (0 : Fin (2 * 1 - 1)) ∈
          Finset.univ.filter fun j : Fin (2 * 1 - 1) ↦ @LT.lt V (P j).toLT w u := by
      simp [h0_uw]
    exact Finset.card_pos.mpr ⟨0, hmem⟩
  · refine ⟨le_rfl, fun _ ↦ dualLinearOrder (hD.toLinearOrder htrans), ?_⟩
    ext u v
    rw [majorityAdj_adj_iff_card_filter]
    simp only [dualLinearOrder_lt_iff, IsTournament.toLinearOrder_lt]
    by_cases hadj : D.Adj u v
    · simp [hadj]
    · simp [hadj]

end MajorityTournaments

/-! ### 2. VC-dimension and ABKKW $O(k \log k)$ domination bound -/

section VCAndABKKW

/-- **Trace polynomial bound**: for any finite `k`-majority tournament `D` and vertex subset
`S : Finset V`, the trace of `inClosedNeighborFamily D` onto `S` has size at most
`(#S + 1) ^ (2 * k - 1) + #S`. -/
theorem IsKMajorityTournament.card_trace_inClosedNeighborFamily_le {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} {k : ℕ} (hD : IsKMajorityTournament D k) (S : Finset V) :
    #((inClosedNeighborFamily D).trace S) ≤ (#S + 1) ^ (2 * k - 1) + #S := by
  classical
  obtain ⟨hk, P, rfl⟩ := hD
  let f : V → Finset V := fun v ↦ S ∩ inClosedNeighborFinset (majorityAdj P k) v
  have htrace_eq :
      (inClosedNeighborFamily (majorityAdj P k)).trace S = Finset.univ.image f := by
    ext T
    simp only [Finset.mem_trace, mem_inClosedNeighborFamily, Finset.mem_image, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨A, ⟨v, hv⟩, hAT⟩ ↦ ⟨v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨_, ⟨v, rfl⟩, hv⟩⟩
    dsimp only [f]
    rw [hv, hAT]
  have htrace_sub :
      (Finset.univ.image f) ⊆ (Sᶜ.image f) ∪ (S.image f) := by
    intro T hT
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hT
    by_cases hv : v ∈ S
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem f hv)
    · exact Finset.mem_union_left _
        (Finset.mem_image_of_mem f (Finset.mem_compl.mpr hv))
  let φ : V → (Fin (2 * k - 1) → Finset V) := fun v j ↦
    S.filter fun u ↦ @LT.lt V (P j).toLT v u
  let g : (Fin (2 * k - 1) → Finset V) → Finset V := fun t ↦
    S.filter fun u ↦ k ≤ (Finset.univ.filter fun j : Fin (2 * k - 1) ↦ u ∈ t j).card
  have hcomp : ∀ v ∈ Sᶜ, f v = g (φ v) := by
    intro v hv
    have hv_not : v ∉ S := Finset.mem_compl.mp hv
    ext u
    simp only [f, g, φ, Finset.mem_inter, mem_inClosedNeighborFinset, Finset.mem_filter,
      majorityAdj_adj_iff_card_filter]
    refine ⟨fun ⟨huS, huv⟩ ↦ ⟨huS, ?_⟩, fun ⟨huS, hcard⟩ ↦ ⟨huS, Or.inr ?_⟩⟩
    · have hne : u ≠ v := fun heq ↦ hv_not (heq ▸ huS)
      have hadj := huv.resolve_left hne
      refine le_trans hadj (le_of_eq (congrArg Finset.card ?_))
      ext j
      simp [huS]
    · refine le_trans hcard (le_of_eq (congrArg Finset.card ?_))
      ext j
      simp [huS]
  have hSc_eq : Sᶜ.image f = (Sᶜ.image φ).image g := by
    rw [Finset.image_image]
    exact Finset.image_congr hcomp
  let 𝒜 : Fin (2 * k - 1) → Finset (Finset V) := fun j ↦
    Finset.univ.image fun v : V ↦ φ v j
  have h𝒜_card : ∀ j : Fin (2 * k - 1), #(𝒜 j) ≤ #S + 1 := fun j ↦ by
    refine (Finset.card_le_card_of_injOn (f := Finset.card) (t := Finset.range (#S + 1))
      ?_ ?_).trans (Finset.card_range (#S + 1)).le
    · intro A hA
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
      exact Finset.card_le_card (Finset.filter_subset _ S)
    · intro A₁ hA₁ A₂ hA₂ heq
      obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA₁)
      obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA₂)
      rcases @lt_trichotomy V (P j) v₁ v₂ with hlt | rfl | hgt
      · have hsub : φ v₂ j ⊆ φ v₁ j := fun u hu ↦ by
          rw [Finset.mem_filter] at hu ⊢
          exact ⟨hu.1, @lt_trans V (P j).toPreorder v₁ v₂ u hlt hu.2⟩
        exact (Finset.eq_of_subset_of_card_le hsub heq.le).symm
      · rfl
      · have hsub : φ v₁ j ⊆ φ v₂ j := fun u hu ↦ by
          rw [Finset.mem_filter] at hu ⊢
          exact ⟨hu.1, @lt_trans V (P j).toPreorder v₂ v₁ u hgt hu.2⟩
        exact Finset.eq_of_subset_of_card_le hsub heq.symm.le
  have hpi_sub : Sᶜ.image φ ⊆ Fintype.piFinset 𝒜 := by
    intro t ht
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp ht
    rw [Fintype.mem_piFinset]
    intro j
    exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have hSc_le : #(Sᶜ.image f) ≤ (#S + 1) ^ (2 * k - 1) := by
    rw [hSc_eq]
    calc
      #((Sᶜ.image φ).image g) ≤ #(Sᶜ.image φ) := Finset.card_image_le
      _ ≤ #(Fintype.piFinset 𝒜) := Finset.card_le_card hpi_sub
      _ = ∏ j : Fin (2 * k - 1), #(𝒜 j) := Fintype.card_piFinset 𝒜
      _ ≤ ∏ _j : Fin (2 * k - 1), (#S + 1) := Finset.prod_le_prod fun j _ ↦ h𝒜_card j
      _ = (#S + 1) ^ (2 * k - 1) := by simp
  calc
    #((inClosedNeighborFamily (majorityAdj P k)).trace S)
        = #(Finset.univ.image f) := congrArg Finset.card htrace_eq
    _ ≤ #(Sᶜ.image f ∪ S.image f) := Finset.card_le_card htrace_sub
    _ ≤ #(Sᶜ.image f) + #(S.image f) := Finset.card_union_le _ _
    _ ≤ (#S + 1) ^ (2 * k - 1) + #S := Nat.add_le_add hSc_le Finset.card_image_le

/-- **VC-dimension bound for $k$-majority tournaments**: if `D` is a finite `k`-majority
tournament, then `(inClosedNeighborFamily D).vcDim` is at most
`5 + Nat.floor (4 * (2 * (k : ℝ) - 1) * Real.log (4 * (2 * (k : ℝ) - 1)))`. -/
theorem IsKMajorityTournament.vcDim_inClosedNeighborFamily_le {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} {k : ℕ} (hD : IsKMajorityTournament D k) :
    (inClosedNeighborFamily D).vcDim ≤
      5 + Nat.floor (4 * (2 * (k : ℝ) - 1) * Real.log (4 * (2 * (k : ℝ) - 1))) := by
  by_cases hne : (inClosedNeighborFamily D).Nonempty
  · obtain ⟨S, hScard, hS⟩ := Finset.exists_shatters_card_eq_vcDim hne
    have hpow : 2 ^ #S ≤ (#S + 1) ^ (2 * k - 1) + #S := by
      rw [← Finset.shatters_iff_card_trace_eq.mp hS]
      exact hD.card_trace_inClosedNeighborFamily_le S
    rw [← hScard]
    set n : ℕ := #S
    set m : ℕ := 2 * k - 1
    have hk : 1 ≤ k := hD.pos
    have hm1 : 1 ≤ m := by omega
    have hm_real : (m : ℝ) = 2 * (k : ℝ) - 1 := by
      simp only [m]
      rw [Nat.cast_sub (by omega), Nat.cast_mul]
      norm_num
    rw [← hm_real]
    by_contra hlt
    push Not at hlt
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hm1_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have h4m_ge1 : (1 : ℝ) ≤ 4 * (m : ℝ) := by linarith
    have hlog_nonneg : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg h4m_ge1
    have hfloor_lt : (5 : ℝ) + 4 * (m : ℝ) * Real.log (4 * (m : ℝ)) < (n : ℝ) := by
      have h1 : 5 + Nat.floor (4 * (m : ℝ) * Real.log (4 * (m : ℝ))) + 1 ≤ n := hlt
      have h2 : (5 : ℝ) + (Nat.floor (4 * (m : ℝ) * Real.log (4 * (m : ℝ))) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast h1
      linarith [Nat.lt_floor_add_one (4 * (m : ℝ) * Real.log (4 * (m : ℝ)))]
    have hn6 : 6 ≤ n := by
      have hprod_nn : 0 ≤ 4 * (m : ℝ) * Real.log (4 * (m : ℝ)) := by positivity
      have h5lt : (5 : ℝ) < (n : ℝ) := by linarith
      have h5nat : 5 < n := by exact_mod_cast h5lt
      omega
    have hle_pow : n ≤ (n + 1) ^ m :=
      le_trans (Nat.le_succ n) (Nat.le_self_pow (by omega) (n + 1))
    have h2n_le : 2 ^ (n - 1) ≤ (n + 1) ^ m := by
      have hpow2 : 2 * 2 ^ (n - 1) = 2 ^ n := by
        rw [← @Nat.pow_succ' 2 (n - 1), Nat.succ_eq_add_one, show n - 1 + 1 = n by omega]
      omega
    have hreal_pow : (2 : ℝ) ^ (n - 1) ≤ ((n : ℝ) + 1) ^ m := by
      exact_mod_cast h2n_le
    let t : ℝ := ((n : ℝ) + 1) / (4 * (m : ℝ))
    have h4m_pos : 0 < 4 * (m : ℝ) := by positivity
    have ht_exp : ((n : ℝ) + 1) ≤ (4 * (m : ℝ)) * Real.exp t := by
      have hexp : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      calc
        ((n : ℝ) + 1) = (4 * (m : ℝ)) * t := by
            simp only [t]
            field_simp
        _ ≤ (4 * (m : ℝ)) * Real.exp t :=
            mul_le_mul_of_nonneg_left hexp h4m_pos.le
    have hrhs_exp :
        ((n : ℝ) + 1) ^ m ≤
          Real.exp ((m : ℝ) * Real.log (4 * (m : ℝ)) + ((n : ℝ) + 1) / 4) := by
      calc
        ((n : ℝ) + 1) ^ m ≤ ((4 * (m : ℝ)) * Real.exp t) ^ m :=
            pow_le_pow_left₀ (by positivity) ht_exp m
        _ = (4 * (m : ℝ)) ^ m * (Real.exp t) ^ m := mul_pow _ _ _
        _ = (Real.exp (Real.log (4 * (m : ℝ)))) ^ m * Real.exp ((m : ℝ) * t) := by
            rw [Real.exp_log h4m_pos, ← Real.exp_natCast_mul]
        _ = Real.exp ((m : ℝ) * Real.log (4 * (m : ℝ))) * Real.exp (((n : ℝ) + 1) / 4) := by
            rw [← Real.exp_natCast_mul]
            congr 2
            simp only [t]
            field_simp
        _ = Real.exp ((m : ℝ) * Real.log (4 * (m : ℝ)) + ((n : ℝ) + 1) / 4) :=
            (Real.exp_add _ _).symm
    have hlhs_exp : (2 : ℝ) ^ (n - 1) = Real.exp (((n : ℝ) - 1) * Real.log 2) := by
      conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_natCast_mul,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hlhs_exp] at hreal_pow
    have hexp_cmp := Real.exp_le_exp.mp (hreal_pow.trans hrhs_exp)
    have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
      linarith
    have hhalf_lt : ((n : ℝ) - 1) * (1 / 2 : ℝ) < ((n : ℝ) - 1) * Real.log 2 :=
      mul_lt_mul_of_pos_left hlog2_half hn1_pos
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.vcDim_empty]
    exact Nat.zero_le _

/-- **Explicit ABKKW domination bound**: every finite `k`-majority tournament `D` has domination
number at most
`64 * max (5 + Nat.floor (4 * (2 * (k : ℝ) - 1) * Real.log (4 * (2 * (k : ℝ) - 1)))) 1`. -/
theorem IsKMajorityTournament.dominationNumber_le {V : Type*} [Fintype V] {D : Digraph V}
    {k : ℕ} (hD : IsKMajorityTournament D k) :
    dominationNumber D ≤
      64 * max (5 + Nat.floor (4 * (2 * (k : ℝ) - 1) * Real.log (4 * (2 * (k : ℝ) - 1)))) 1 := by
  classical
  exact IsTournament.dominationNumber_le_of_vcDim_le hD.isTournament
    hD.vcDim_inClosedNeighborFamily_le

/-- **ABKKW $O(k \log k)$ domination upper bound**: there exists an absolute constant `C > 0`
(uniform across all vertex universes) such that every finite `k`-majority tournament (`2 ≤ k`)
satisfies `(dominationNumber D : ℝ) ≤ C * (k : ℝ) * Real.log (k : ℝ)`. -/
theorem exists_abkkw_const_dominationNumber_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] {D : Digraph V} {k : ℕ},
      2 ≤ k → IsKMajorityTournament D k →
        (dominationNumber D : ℝ) ≤ C * (k : ℝ) * Real.log (k : ℝ) := by
  refine ⟨2368, by norm_num, fun {V} _ {D} {k} hk hD ↦ ?_⟩
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have h4_ge1 : (1 : ℝ) ≤ 4 * (2 * (k : ℝ) - 1) := by linarith
  have hlog_nn : 0 ≤ Real.log (4 * (2 * (k : ℝ) - 1)) := Real.log_nonneg h4_ge1
  have hprod_nn : 0 ≤ 4 * (2 * (k : ℝ) - 1) * Real.log (4 * (2 * (k : ℝ) - 1)) := by positivity
  set d : ℕ := Nat.floor (4 * (2 * (k : ℝ) - 1) * Real.log (4 * (2 * (k : ℝ) - 1)))
  have hmax : max (5 + d) 1 = 5 + d := max_eq_left (by omega)
  have hdom : dominationNumber D ≤ 64 * (5 + d) := by
    have hdom0 := hD.dominationNumber_le
    change dominationNumber D ≤ 64 * max (5 + d) 1 at hdom0
    rwa [hmax] at hdom0
  have hdom_real : (dominationNumber D : ℝ) ≤ 64 * (5 + (d : ℝ)) := by exact_mod_cast hdom
  have hd_le : (d : ℝ) ≤ 4 * (2 * (k : ℝ) - 1) * Real.log (4 * (2 * (k : ℝ) - 1)) :=
    Nat.floor_le hprod_nn
  have hlog_le : Real.log (4 * (2 * (k : ℝ) - 1)) ≤ 4 * Real.log (k : ℝ) := by
    have h1 : Real.log (4 * (2 * (k : ℝ) - 1)) ≤ Real.log ((2 : ℝ) ^ 3 * (k : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log ((2 : ℝ) ^ 3 * (k : ℝ)) = 3 * Real.log 2 + Real.log (k : ℝ) := by
      rw [Real.log_mul (by positivity) hk_pos.ne', Real.log_pow]
      norm_num
    have h3 : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_real
    linarith
  have hlogk_ge : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := by
    have h2k : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_real
    linarith [Real.log_two_gt_d9]
  have hklogk_ge1 : (1 : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) := by nlinarith
  have hprod_le :
      4 * (2 * (k : ℝ) - 1) * Real.log (4 * (2 * (k : ℝ) - 1)) ≤
        32 * (k : ℝ) * Real.log (k : ℝ) := by
    have h1 : 4 * (2 * (k : ℝ) - 1) ≤ 8 * (k : ℝ) := by linarith
    have h2 :
        4 * (2 * (k : ℝ) - 1) * Real.log (4 * (2 * (k : ℝ) - 1)) ≤
          (8 * (k : ℝ)) * (4 * Real.log (k : ℝ)) :=
      mul_le_mul h1 hlog_le hlog_nn (by positivity)
    linarith
  nlinarith

end VCAndABKKW

/-! ### 3. Extremal maximum domination number $F(k)$ -/

section ExtremalDomination

/-- The set of domination numbers achieved by finite `k`-majority tournaments on `Fin n`. -/
@[expose] def majorityDominationSet (k : ℕ) : Set ℕ :=
  {m : ℕ | ∃ (n : ℕ) (T : Digraph (Fin n)), IsKMajorityTournament T k ∧ dominationNumber T = m}

/-- Definitional unfolding of `PaperLib.Digraph.majorityDominationSet`. -/
theorem majorityDominationSet_def (k : ℕ) :
    majorityDominationSet k =
      {m : ℕ | ∃ (n : ℕ) (T : Digraph (Fin n)),
        IsKMajorityTournament T k ∧ dominationNumber T = m} :=
  rfl

/-- Membership characterization for `PaperLib.Digraph.majorityDominationSet`. -/
@[simp, grind =]
theorem mem_majorityDominationSet {k m : ℕ} :
    m ∈ majorityDominationSet k ↔
      ∃ (n : ℕ) (T : Digraph (Fin n)), IsKMajorityTournament T k ∧ dominationNumber T = m :=
  Iff.rfl

/-- Unconditional upper boundedness of `PaperLib.Digraph.majorityDominationSet k` (proved in Lean
with standard axioms via `IsKMajorityTournament.dominationNumber_le`). -/
theorem bddAbove_majorityDominationSet (k : ℕ) : BddAbove (majorityDominationSet k) := by
  refine ⟨64 * max (5 + Nat.floor (4 * (2 * (k : ℝ) - 1) * Real.log (4 * (2 * (k : ℝ) - 1)))) 1,
    fun m hm ↦ ?_⟩
  obtain ⟨n, T, hT, rfl⟩ := mem_majorityDominationSet.mp hm
  exact hT.dominationNumber_le

/-- The extremal maximum domination number
$F(k) = \max\{\gamma(T) : T \text{ is a } k\text{-majority tournament}\}$. -/
noncomputable def majorityDominationMax (k : ℕ) : ℕ :=
  sSup (majorityDominationSet k)

/-- Definitional unfolding of `PaperLib.Digraph.majorityDominationMax`. -/
theorem majorityDominationMax_def (k : ℕ) :
    majorityDominationMax k = sSup (majorityDominationSet k) := by
  rfl

/-- Every finite `k`-majority tournament on an arbitrary vertex type `V` has domination number at
most `majorityDominationMax k`. -/
theorem IsKMajorityTournament.dominationNumber_le_majorityDominationMax {V : Type*} [Fintype V]
    {D : Digraph V} {k : ℕ} (hD : IsKMajorityTournament D k) :
    dominationNumber D ≤ majorityDominationMax k := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let T : Digraph (Fin (Fintype.card V)) := ⟨fun i j ↦ D.Adj (e.symm i) (e.symm j)⟩
  let φ : D.Iso T :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by simp [T] }
  have hT : IsKMajorityTournament T k := (Iso.isKMajorityTournament_iff φ).mp hD
  have hmem : dominationNumber D ∈ majorityDominationSet k :=
    ⟨Fintype.card V, T, hT, (Iso.dominationNumber_eq φ).symm⟩
  rw [majorityDominationMax_def]
  exact le_csSup (bddAbove_majorityDominationSet k) hmem

/-- For every `1 ≤ k`, there exists a finite `k`-majority tournament on `Fin n` attaining the
extremal domination number `majorityDominationMax k`. -/
theorem exists_isKMajorityTournament_dominationNumber_eq_majorityDominationMax {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ (n : ℕ) (T : Digraph (Fin n)),
      IsKMajorityTournament T k ∧ dominationNumber T = majorityDominationMax k := by
  let T₁ : Digraph (Fin 1) := ofLinearOrder inferInstance
  have hT₁ : IsKMajorityTournament T₁ 1 :=
    isKMajorityTournament_one_iff.mpr ⟨isTournament_ofLinearOrder _, isTrans_ofLinearOrder _⟩
  have hne : (majorityDominationSet k).Nonempty :=
    ⟨dominationNumber T₁, 1, T₁, hT₁.mono hk, rfl⟩
  rw [majorityDominationMax_def]
  exact mem_majorityDominationSet.mp (Nat.sSup_mem hne (bddAbove_majorityDominationSet k))

/-- At `k = 0`, `majorityDominationMax 0 = 0`. -/
@[simp]
theorem majorityDominationMax_zero : majorityDominationMax 0 = 0 := by
  have hempty : majorityDominationSet 0 = ∅ := by
    ext m
    simp only [mem_majorityDominationSet, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro n T hT _
    exact absurd hT.pos (by omega)
  rw [majorityDominationMax_def, hempty, sSup_empty, Nat.bot_eq_zero]

/-- At `k = 1`, `majorityDominationMax 1 = 1` (since `1`-majority tournaments are transitive). -/
@[simp]
theorem majorityDominationMax_one : majorityDominationMax 1 = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨n, T, hT, hdom⟩ :=
      exists_isKMajorityTournament_dominationNumber_eq_majorityDominationMax le_rfl
    rw [← hdom]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [dominationNumber_of_isEmpty T]
      exact Nat.zero_le 1
    · have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      obtain ⟨hT_tourn, hT_trans⟩ := isKMajorityTournament_one_iff.mp hT
      have hTeq : T = ofLinearOrder (hT_tourn.toLinearOrder hT_trans) := by
        ext u v
        rw [ofLinearOrder_adj, hT_tourn.toLinearOrder_lt hT_trans]
      rw [hTeq, dominationNumber_ofLinearOrder]
  · let T₁ : Digraph (Fin 1) := ofLinearOrder inferInstance
    have hT₁ : IsKMajorityTournament T₁ 1 :=
      isKMajorityTournament_one_iff.mpr ⟨isTournament_ofLinearOrder _, isTrans_ofLinearOrder _⟩
    have hdom₁ : dominationNumber T₁ = 1 := dominationNumber_ofLinearOrder _
    calc
      1 = dominationNumber T₁ := hdom₁.symm
      _ ≤ majorityDominationMax 1 := hT₁.dominationNumber_le_majorityDominationMax

/-- Monotonicity of `majorityDominationMax` for `1 ≤ k₁ ≤ k₂`. -/
theorem majorityDominationMax_mono {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    majorityDominationMax k₁ ≤ majorityDominationMax k₂ := by
  obtain ⟨n, T, hT, hdom⟩ :=
    exists_isKMajorityTournament_dominationNumber_eq_majorityDominationMax hk₁
  exact hdom ▸ (hT.mono hk).dominationNumber_le_majorityDominationMax

/-- Asymptotic ABKKW upper bound for `F(k)`: there exists `C > 0` such that
`(majorityDominationMax k : ℝ) ≤ C * (k : ℝ) * Real.log (k : ℝ)` for all `2 ≤ k`. -/
theorem majorityDominationMax_le_mul_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ}, 2 ≤ k →
      (majorityDominationMax k : ℝ) ≤ C * (k : ℝ) * Real.log (k : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abkkw_const_dominationNumber_le.{0}
  refine ⟨C, hC_pos, fun {k} hk ↦ ?_⟩
  obtain ⟨n, T, hT, hdom⟩ :=
    exists_isKMajorityTournament_dominationNumber_eq_majorityDominationMax (by omega : 1 ≤ k)
  rw [← hdom]
  exact hC hk hT

end ExtremalDomination

/-! ### 4. Concrete witnesses on `Fin 3` -/

section Witnesses

private def cycFinThreePerm : Fin 3 → Fin 3 → Fin 3
  | 0 => ![2, 1, 0]
  | 1 => ![0, 2, 1]
  | 2 => ![1, 0, 2]

private lemma cycFinThreePerm_injective (j : Fin 3) :
    Function.Injective (cycFinThreePerm j) := by
  fin_cases j <;> intro a b h <;> fin_cases a <;> fin_cases b <;> revert h <;> decide

/-- The cyclic `3`-tournament `cycTournamentFinThree` (`0 → 1 → 2 → 0`) is a `2`-majority
tournament. -/
theorem isKMajorityTournament_two_cycTournamentFinThree :
    IsKMajorityTournament cycTournamentFinThree 2 := by
  refine ⟨by norm_num, fun j ↦ LinearOrder.lift' (cycFinThreePerm j)
    (cycFinThreePerm_injective j), ?_⟩
  ext u v
  rw [@majorityAdj_adj_iff_card_filter (Fin 3) (2 * 2 - 1) _ 2 u v
    (fun j ↦ inferInstanceAs (Decidable (cycFinThreePerm j v < cycFinThreePerm j u)))]
  rw [cycTournamentFinThree_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- `cycTournamentFinThree` is not a `1`-majority tournament (as it is not transitive). -/
theorem not_isKMajorityTournament_one_cycTournamentFinThree :
    ¬ IsKMajorityTournament cycTournamentFinThree 1 := by
  rw [isKMajorityTournament_one_iff]
  exact fun h ↦ not_isTrans_cycTournamentFinThree h.2

/-- Concrete lower bound `2 ≤ majorityDominationMax 2`, witnessed by `cycTournamentFinThree`. -/
theorem two_le_majorityDominationMax_two : 2 ≤ majorityDominationMax 2 :=
  dominationNumber_cycTournamentFinThree ▸
    isKMajorityTournament_two_cycTournamentFinThree.dominationNumber_le_majorityDominationMax

end Witnesses

end PaperLib.Digraph
