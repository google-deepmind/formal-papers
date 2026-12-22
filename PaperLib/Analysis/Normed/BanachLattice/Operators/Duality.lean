module

public import PaperLib.Analysis.Normed.BanachLattice.Operators.LozanovskyModulus

import PaperLib.Analysis.Normed.BanachLattice.BandProjection
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint
import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

/-!
# Meyer-Nieberg's Lwc–Mwc Duality, Collective Semi-Compactness, and `aLwc` / `l-Lwc` Criteria

This module establishes the Meyer-Nieberg–Aliprantis–Burkinshaw disjointness duality principle and
the duality, coincidence, collective semi-compactness, sequential characterization, and positive
domination theorems for operator classes on real Banach lattices (`thm:blo-du-disjoint-duality`,
`thm:blo-du-lwc-mwc`, `thm:blo-du-alwc-llwc`, and `prop:blo-du-domination-alam`):

## Main declarations
- `BanachLattice.disjoint_duality_iff`, `OrderedDual.norm_dualMap`
- `ContinuousLinearMap.isCompactOperator_dualMap_iff`,
  `ContinuousLinearMap.isWeaklyCompact_dualMap_iff`
- `ContinuousLinearMap.isLWeaklyCompactOperator_iff_isMWeaklyCompactOperator_dualMap`,
  `ContinuousLinearMap.isMWeaklyCompactOperator_iff_isLWeaklyCompactOperator_dualMap`,
  `ContinuousLinearMap.IsMWeaklyCompactOperator.isWeaklyCompact`
- `ContinuousLinearMap.isSemiCompactOperator_iff_isLWeaklyCompactOperator`,
  `ContinuousLinearMap.isAlmostLimitedOperator_iff_isLWeaklyCompactOperator`,
  `ContinuousLinearMap.tfae_isLWeaklyCompactOperator_of_hasOrderContinuousNorm`,
  `ContinuousLinearMap.IsCollectivelyMWeaklyCompact.isCollectivelySemiCompact`
- `ContinuousLinearMap.isAlmostLWeaklyCompactOperator_iff_weakNull_disjoint`,
  `ContinuousLinearMap.tfae_isLimitedlyLWeaklyCompactOperator`,
  `ContinuousLinearMap.IsAlmostLWeaklyCompactOperator.isLimitedlyLWeaklyCompactOperator`
- `ContinuousLinearMap.IsLWeaklyCompactOperator.of_nonneg_le`,
  `ContinuousLinearMap.IsMWeaklyCompactOperator.of_nonneg_le`,
  `ContinuousLinearMap.IsSemiCompactOperator.of_nonneg_le`,
  `ContinuousLinearMap.HasOrderContinuousOpNorm.of_nonneg_le`
- `BanachLattice.isKBSpace_of_hasALNorm`, `OrderedDual.hasALNorm_of_hasAMNorm`,
  `OrderedDual.hasAMNorm_of_hasALNorm`, `OrderedDual.isKBSpace_of_hasAMNorm`,
  `OrderedDual.hasOrderContinuousNorm_of_hasAMNorm`,
  `ContinuousLinearMap.IsMWeaklyCompactOperator.exists_modulus_dualMap_of_hasAMNorm`,
  `IsCompactOperator.hasOrderContinuousOpNorm_of_nonneg_le`

## References
* Safak Alpay, Svetlana Gorokhova, *On limited and almost limited operators between Banach
  lattices*, arXiv:2402.09123 (2024) (CC BY 4.0). -/

@[expose] public section

open Bornology Filter Function Metric Set Topology
open scoped Pointwise

/-! ### 1. Carrier Functionals, Bidual Lattice Embedding, and Disjointness Duality -/

namespace BanachLattice

section BidualBasic

private lemma sub_posPart_sub_eq_inf {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (a b : G) : a - (a - b)⁺ = a ⊓ b := by
  rw [posPart_def, sub_eq_add_neg, neg_sup, neg_sub, neg_zero, add_inf, add_zero,
    show a + (b - a) = b by abel, inf_comm]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private noncomputable def evalOrderedBidual (x : Z) : OrderedDual (OrderedDual Z) :=
  OrderedDual.toOrderedDual <| LinearMap.mkContinuous
    { toFun := fun φ ↦ OrderedDual.ofOrderedDual φ x, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl } ‖x‖ fun φ ↦ by
      change ‖OrderedDual.ofOrderedDual φ x‖ ≤ ‖x‖ * ‖φ‖
      rw [mul_comm, ← OrderedDual.norm_ofOrderedDual]
      exact (OrderedDual.ofOrderedDual φ).le_opNorm x

private lemma evalOrderedBidual_apply (x : Z) (φ : OrderedDual Z) :
    OrderedDual.ofOrderedDual (evalOrderedBidual x) φ = OrderedDual.ofOrderedDual φ x := rfl

private lemma evalOrderedBidual_add (x y : Z) :
    evalOrderedBidual (x + y) = evalOrderedBidual x + evalOrderedBidual y := by
  ext φ; exact map_add (OrderedDual.ofOrderedDual φ) x y

private lemma evalOrderedBidual_neg (x : Z) : evalOrderedBidual (-x) = -evalOrderedBidual x := by
  ext φ; exact map_neg (OrderedDual.ofOrderedDual φ) x

private lemma evalOrderedBidual_sub (x y : Z) :
    evalOrderedBidual (x - y) = evalOrderedBidual x - evalOrderedBidual y := by
  ext φ; exact map_sub (OrderedDual.ofOrderedDual φ) x y

private lemma norm_evalOrderedBidual_le (x : Z) : ‖evalOrderedBidual x‖ ≤ ‖x‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg x) fun φ ↦ by
    change ‖OrderedDual.ofOrderedDual φ x‖ ≤ ‖x‖ * ‖φ‖
    rw [mul_comm, ← OrderedDual.norm_ofOrderedDual]; exact (OrderedDual.ofOrderedDual φ).le_opNorm x
end BidualBasic

section CarrierAndBidualLattice
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z]
  [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]

omit [PosSMulMono ℝ Z] [HasSolidNorm Z] in
private lemma monotone_of_nonneg_orderedDual {φ : OrderedDual Z} (hφ : 0 ≤ φ) :
    Monotone (OrderedDual.ofOrderedDual φ) := fun a b hab ↦ by
  have h := OrderedDual.nonneg_iff.mp hφ (b - a) (sub_nonneg.mpr hab)
  rwa [map_sub, sub_nonneg] at h

private lemma abs_apply_le_apply_abs (φ : OrderedDual Z) (x : Z) :
    |OrderedDual.ofOrderedDual φ x| ≤ OrderedDual.ofOrderedDual |φ| |x| := by
  have hpos : ∀ z : Z, OrderedDual.ofOrderedDual φ z ≤ OrderedDual.ofOrderedDual |φ| |z| :=
    fun z ↦ by
      have h1 := le_abs_self φ z⁺ (posPart_nonneg z)
      have h2 : -(OrderedDual.ofOrderedDual φ z⁻) ≤ OrderedDual.ofOrderedDual |φ| z⁻ := by
        simpa using neg_le_abs φ z⁻ (negPart_nonneg z)
      have h3 : OrderedDual.ofOrderedDual φ z = OrderedDual.ofOrderedDual φ z⁺ -
          OrderedDual.ofOrderedDual φ z⁻ := by rw [← map_sub, posPart_sub_negPart]
      have h4 : OrderedDual.ofOrderedDual |φ| |z| = OrderedDual.ofOrderedDual |φ| z⁺ +
          OrderedDual.ofOrderedDual |φ| z⁻ := by rw [← map_add, posPart_add_negPart]
      linarith
  refine abs_le.mpr ⟨?_, hpos x⟩
  have hn := hpos (-x); rw [map_neg, abs_neg] at hn; linarith

/-- Carrier functional `P_w φ : OrderedDual Z` of `0 ≤ φ` at `0 ≤ w`. -/
private lemma exists_carrierFunctional (φ : OrderedDual Z) (hφ : 0 ≤ φ) {w : Z} (hw : 0 ≤ w) :
    ∃ ψ : OrderedDual Z, 0 ≤ ψ ∧ ψ ≤ φ ∧
      OrderedDual.ofOrderedDual ψ w = OrderedDual.ofOrderedDual φ w ∧
      (∀ ⦃v : Z⦄, 0 ≤ v → v ⊓ w = 0 → OrderedDual.ofOrderedDual ψ v = 0) ∧
      ∀ ⦃x : Z⦄, 0 ≤ x → Tendsto (fun m : ℕ ↦ OrderedDual.ofOrderedDual φ (x ⊓ m • w))
        atTop (𝓝 (OrderedDual.ofOrderedDual ψ x)) := by
  have : HasOrderContinuousNorm ℝ := hasOrderContinuousNorm_of_forall_monotone_bddAbove
    fun u hu _ hb ↦ ⟨_, tendsto_atTop_ciSup hu hb⟩
  obtain ⟨P, hP⟩ := (OrderedDual.ofOrderedDual φ).exists_domainCarrierOp
    (fun x hx ↦ OrderedDual.nonneg_iff.mp hφ x hx) hw
  refine ⟨OrderedDual.toOrderedDual P,
    OrderedDual.nonneg_iff.mpr fun x hx ↦ ge_of_tendsto' (hP hx)
      fun m ↦ OrderedDual.nonneg_iff.mp hφ _ (le_inf hx (nsmul_nonneg hw m)),
    fun x hx ↦ le_of_tendsto' (hP hx) fun _ ↦ monotone_of_nonneg_orderedDual hφ inf_le_left,
    tendsto_nhds_unique (hP hw) (tendsto_const_nhds.congr' <| eventually_atTop.mpr ⟨1, fun m hm ↦ by
      dsimp only; rw [inf_eq_left.mpr (by simpa using nsmul_le_nsmul_left hw hm)]⟩),
    fun v hv hvw ↦ tendsto_nhds_unique (hP hv) (tendsto_const_nhds.congr fun m ↦ by
      rw [inf_nsmul_eq_zero hv hw hvw m, map_zero]), hP⟩

private lemma carrierFunctional_disjoint {φ₁ φ₂ ψ₁ ψ₂ : OrderedDual Z}
    (hψ₁ : 0 ≤ ψ₁) (hψ₂ : 0 ≤ ψ₂) {w₁ w₂ : Z} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hdisj : w₁ ⊓ w₂ = 0)
    (hlim₁ : ∀ ⦃x : Z⦄, 0 ≤ x → Tendsto (fun m : ℕ ↦ OrderedDual.ofOrderedDual φ₁ (x ⊓ m • w₁))
      atTop (𝓝 (OrderedDual.ofOrderedDual ψ₁ x)))
    (hvan₂ : ∀ ⦃v : Z⦄, 0 ≤ v → v ⊓ w₂ = 0 → OrderedDual.ofOrderedDual ψ₂ v = 0) :
    ψ₁ ⊓ ψ₂ = 0 := by
  have _ := φ₂
  refine OrderedDual.le_antisymm_of_isGeneratingCone (IsGeneratingCone.of_lattice Z) ?_
    (le_inf hψ₁ hψ₂)
  intro u hu; have h0 : OrderedDual.ofOrderedDual (0 : OrderedDual Z) u = 0 := rfl; rw [h0]
  have hψ₂_van : ∀ k : ℕ, OrderedDual.ofOrderedDual ψ₂ (u ⊓ k • w₁) = 0 := fun k ↦
    hvan₂ (le_inf hu (nsmul_nonneg hw₁ k)) <| le_antisymm
      ((inf_le_inf_right _ inf_le_right).trans_eq
        (inf_comm w₂ (k • w₁) ▸ inf_nsmul_eq_zero hw₂ hw₁ (inf_comm w₁ w₂ ▸ hdisj) k))
      (le_inf (le_inf hu (nsmul_nonneg hw₁ k)) hw₂)
  have hψ₁_id : ∀ k : ℕ, OrderedDual.ofOrderedDual ψ₁ (u ⊓ k • w₁) =
      OrderedDual.ofOrderedDual φ₁ (u ⊓ k • w₁) := fun k ↦
    tendsto_nhds_unique (hlim₁ (le_inf hu (nsmul_nonneg hw₁ k)))
      (tendsto_const_nhds.congr' <| eventually_atTop.mpr ⟨k, fun m hm ↦ by
        dsimp only; rw [inf_eq_left.mpr (inf_le_right.trans (nsmul_le_nsmul_left hw₁ hm))]⟩)
  have hstep : ∀ k : ℕ, OrderedDual.ofOrderedDual (ψ₁ ⊓ ψ₂) u ≤
      OrderedDual.ofOrderedDual ψ₁ u - OrderedDual.ofOrderedDual φ₁ (u ⊓ k • w₁) := fun k ↦ by
    have hsplit : u = (u - u ⊓ k • w₁) + (u ⊓ k • w₁) := (sub_add_cancel _ _).symm
    have h1 := OrderedDual.le_iff.mp (inf_le_left (a := ψ₁) (b := ψ₂))
      (u - u ⊓ k • w₁) (sub_nonneg.mpr inf_le_left)
    have h2 := OrderedDual.le_iff.mp (inf_le_right (a := ψ₁) (b := ψ₂))
      (u ⊓ k • w₁) (le_inf hu (nsmul_nonneg hw₁ k))
    have hadd_eval : OrderedDual.ofOrderedDual (ψ₁ ⊓ ψ₂) u = OrderedDual.ofOrderedDual (ψ₁ ⊓ ψ₂)
        (u - u ⊓ k • w₁) + OrderedDual.ofOrderedDual (ψ₁ ⊓ ψ₂) (u ⊓ k • w₁) := by
      conv_lhs => rw [hsplit, map_add]
    have hsub_eval : OrderedDual.ofOrderedDual ψ₁ (u - u ⊓ k • w₁) =
        OrderedDual.ofOrderedDual ψ₁ u - OrderedDual.ofOrderedDual φ₁ (u ⊓ k • w₁) := by
      rw [map_sub, hψ₁_id k]
    linarith [hψ₂_van k]
  exact ge_of_tendsto' (by simpa [sub_self] using
    (tendsto_const_nhds (x := OrderedDual.ofOrderedDual ψ₁ u)).sub (hlim₁ hu)) hstep

private lemma evalOrderedBidual_posPart (x : Z) :
    evalOrderedBidual x⁺ = (evalOrderedBidual x)⁺ := by
  refine OrderedDual.le_antisymm_of_isGeneratingCone
    (IsGeneratingCone.of_lattice (OrderedDual Z)) ?_ ?_
  · intro φ hφ
    obtain ⟨ψ, hψ0, hψφ, hψ_pos, hψ_van, _⟩ := exists_carrierFunctional φ hφ (posPart_nonneg x)
    have hψ_neg : OrderedDual.ofOrderedDual ψ x⁻ = 0 :=
      hψ_van (negPart_nonneg x) (inf_comm x⁺ x⁻ ▸ _root_.posPart_inf_negPart_eq_zero x)
    have hψ_x : OrderedDual.ofOrderedDual ψ x = OrderedDual.ofOrderedDual φ x⁺ := by
      conv_lhs => rw [← posPart_sub_negPart x, map_sub, hψ_pos, hψ_neg, sub_zero]
    have h1 := OrderedDual.le_iff.mp (le_posPart (evalOrderedBidual x)) ψ hψ0
    have h2 := monotone_of_nonneg_orderedDual (posPart_nonneg (evalOrderedBidual x)) hψφ
    exact hψ_x ▸ h1.trans h2
  · refine sup_le (fun φ hφ ↦ monotone_of_nonneg_orderedDual hφ (le_posPart x))
      (OrderedDual.nonneg_iff.mpr fun φ hφ ↦ OrderedDual.nonneg_iff.mp hφ x⁺ (posPart_nonneg x))

private lemma evalOrderedBidual_abs (x : Z) : evalOrderedBidual |x| = |evalOrderedBidual x| := by
  have hneg : evalOrderedBidual x⁻ = (evalOrderedBidual x)⁻ := by
    rw [← posPart_neg, evalOrderedBidual_posPart, evalOrderedBidual_neg, posPart_neg]
  rw [← posPart_add_negPart x, evalOrderedBidual_add, evalOrderedBidual_posPart, hneg,
    posPart_add_negPart]

private lemma evalOrderedBidual_inf (x y : Z) :
    evalOrderedBidual (x ⊓ y) = evalOrderedBidual x ⊓ evalOrderedBidual y := by
  rw [← sub_posPart_sub_eq_inf x y, ← sub_posPart_sub_eq_inf (evalOrderedBidual x),
    evalOrderedBidual_sub, evalOrderedBidual_posPart, evalOrderedBidual_sub]

omit [PosSMulMono ℝ Z] [HasSolidNorm Z] in
private lemma evalOrderedBidual_mono {x y : Z} (hxy : x ≤ y) :
    evalOrderedBidual x ≤ evalOrderedBidual y :=
  OrderedDual.le_iff.mpr fun _ hφ ↦ monotone_of_nonneg_orderedDual hφ hxy
end CarrierAndBidualLattice

/-! #### Aliprantis–Burkinshaw Disjoint Functional Decomposition & Disjointness Duality -/
section DisjointDualDecomposition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

private lemma sum_le_of_disjoint_nonneg_le {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {f : ℕ → G} (hf0 : ∀ n, 0 ≤ f n) (hdisj : IsDisjointSeq f)
    {b : G} (hb : 0 ≤ b) (hfb : ∀ n, f n ≤ b) (s : Finset ℕ) : ∑ n ∈ s, f n ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    have hdisj_sum : f a ⊓ ∑ n ∈ s, f n = 0 :=
      inf_finset_sum_eq_zero_of_disj s (hf0 a) (fun n _ ↦ hf0 n) fun n hn ↦ by
        have hne : a ≠ n := fun h ↦ has (h ▸ hn)
        simpa only [abs_of_nonneg (hf0 a), abs_of_nonneg (hf0 n)] using hdisj hne
    rw [← inf_add_sup (f a) (∑ n ∈ s, f n), hdisj_sum, zero_add]; exact sup_le (hfb a) ih

private lemma exists_decomp_of_inf_eq_zero_orderedDual (g h : OrderedDual E)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hdisj : g ⊓ h = 0) {w : E} (hw : 0 ≤ w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u v : E, 0 ≤ u ∧ 0 ≤ v ∧ u + v = w ∧
      OrderedDual.ofOrderedDual g v < δ ∧ OrderedDual.ofOrderedDual h u < δ := by
  have hsum_eq : g + h = g ⊔ h := by rw [← inf_add_sup g h, hdisj, zero_add]
  have heval : OrderedDual.ofOrderedDual (g ⊔ h) w =
      OrderedDual.ofOrderedDual g w + OrderedDual.ofOrderedDual h w := by rw [← hsum_eq]; rfl
  rw [OrderedDual.sup_eq_rieszKantorovichSup hg hh, OrderedDual.ofOrderedDual_toOrderedDual,
    StrongDual.rieszKantorovichSup_apply,
    PositiveLinearMap.rieszKantorovichSup_apply_of_nonneg _ _ hw] at heval
  let fₚ : E →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (OrderedDual.ofOrderedDual g).toLinearMap
    fun _ hx ↦ OrderedDual.nonneg_iff.mp hg _ hx
  let gₚ : E →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (OrderedDual.ofOrderedDual h).toLinearMap
    fun _ hx ↦ OrderedDual.nonneg_iff.mp hh _ hx
  have hlt : OrderedDual.ofOrderedDual g w + OrderedDual.ofOrderedDual h w - δ <
      sSup (PositiveLinearMap.rieszKantorovichSupSet fₚ gₚ w) := by
    change OrderedDual.ofOrderedDual g w + OrderedDual.ofOrderedDual h w - δ <
      sSup ((PositiveLinearMap.mk₀ ↑(OrderedDual.ofOrderedDual g) _).rieszKantorovichSupSet
        (PositiveLinearMap.mk₀ ↑(OrderedDual.ofOrderedDual h) _) w)
    linarith
  obtain ⟨_, ⟨u, hu0, huw, rfl⟩, hu_gt⟩ := exists_lt_of_lt_csSup
    (PositiveLinearMap.rieszKantorovichSupSet_nonempty fₚ gₚ hw) hlt
  have h1 : OrderedDual.ofOrderedDual g w - fₚ u = OrderedDual.ofOrderedDual g (w - u) := by
    change OrderedDual.ofOrderedDual g w - OrderedDual.ofOrderedDual g u = _; rw [← map_sub]
  have h2 : OrderedDual.ofOrderedDual h w - gₚ (w - u) = OrderedDual.ofOrderedDual h u := by
    change OrderedDual.ofOrderedDual h w - OrderedDual.ofOrderedDual h (w - u) = _
    rw [← map_sub, sub_sub_cancel]
  exact ⟨u, w - u, hu0, sub_nonneg.mpr huw, add_sub_cancel u w,
    by linarith [OrderedDual.nonneg_iff.mp hh u hu0],
    by linarith [OrderedDual.nonneg_iff.mp hg (w - u) (sub_nonneg.mpr huw)]⟩

omit [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] in
private lemma le_of_mapClusterPt_weakDual {ι : Type*} {F : Filter ι} {f : ι → OrderedDual E}
    {ψ_w : WeakDual ℝ E}
    (hcl : MapClusterPt ψ_w F (fun i ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual (f i))))
    (x : E) {c : ℝ} (hev : ∀ᶠ i in F, c ≤ OrderedDual.ofOrderedDual (f i) x) : c ≤ ψ_w x := by
  let S_cl : Set (WeakDual ℝ E) := {w | c ≤ w x}
  have hclosed : IsClosed S_cl := isClosed_Ici.preimage (WeakDual.continuous_eval continuous_id x)
  have hmem : ψ_w ∈ closure S_cl := mem_closure_iff_clusterPt.mpr
    (ClusterPt.mono hcl (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hev)))
  rwa [hclosed.closure_eq] at hmem

/-- Single recursive step of Aliprantis–Burkinshaw's disjoint functional decomposition. -/
private lemma exists_disjoint_step_orderedDual {φ : ℕ → OrderedDual E}
    (hφ0 : ∀ n, 0 ≤ φ n) (hdisj : IsDisjointSeq φ) {C : ℝ} (hC : 0 < C)
    (hnorm : ∀ n, ‖φ n‖ ≤ C) {w₀ : E} (hw₀ : 0 ≤ w₀) {S : Set ℕ} (hS : S.Infinite)
    {η δ : ℝ} (hδ : 0 < δ) (hge : ∀ m ∈ S, η ≤ OrderedDual.ofOrderedDual (φ m) w₀) :
    ∃ (n₀ : ℕ) (d₀ w₁ : E) (S' : Set ℕ),
      n₀ ∈ S ∧ 0 ≤ d₀ ∧ d₀ ≤ w₀ ∧ 0 ≤ w₁ ∧ w₁ ≤ w₀ ∧ d₀ ⊓ w₁ = 0 ∧
      S'.Infinite ∧ (∀ m ∈ S', m ∈ S ∧ n₀ < m) ∧
      η - 4 * δ ≤ OrderedDual.ofOrderedDual (φ n₀) d₀ ∧
      ∀ m ∈ S', η - 4 * δ ≤ OrderedDual.ofOrderedDual (φ m) w₁ := by
  have : Infinite S := hS.to_subtype
  let K : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) C
  have hmap : Filter.map (fun a : S ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual (φ a.val)))
      atTop ≤ Filter.principal K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Eventually.of_forall fun a ↦ mem_closedBall_zero_iff.mpr (hnorm a.val)
  obtain ⟨ψ_w, _, hcl⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) C).exists_mapClusterPt
    hmap
  let ψ : OrderedDual E := OrderedDual.toOrderedDual (WeakDual.toStrongDual ψ_w)
  have hψ0 : 0 ≤ ψ := OrderedDual.nonneg_iff.mpr fun x hx ↦ le_of_mapClusterPt_weakDual hcl x
    (Eventually.of_forall fun a : S ↦ OrderedDual.nonneg_iff.mp (hφ0 a.val) x hx)
  let R : ℝ := (δ / 2 + C * ‖w₀‖ + 1) / δ
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let θ : ℕ → OrderedDual E := fun n ↦ φ n ⊓ (R • ψ)
  have hθ0 : ∀ n, 0 ≤ θ n := fun n ↦ le_inf (hφ0 n) (smul_nonneg hR_pos.le hψ0)
  have hθ_disj : IsDisjointSeq θ := hdisj.mono_abs fun n ↦ by
    rw [abs_of_nonneg (hθ0 n), abs_of_nonneg (hφ0 n)]; exact inf_le_left
  have hfin_bad : {n : ℕ | δ / 2 ≤ OrderedDual.ofOrderedDual (θ n) w₀}.Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    let M : ℕ := Nat.ceil ((R * OrderedDual.ofOrderedDual ψ w₀ + 1) / (δ / 2)) + 1
    obtain ⟨t, ht_sub, ht_card⟩ := hinf.exists_subset_card_eq M
    have hsum_le : ∑ n ∈ t, OrderedDual.ofOrderedDual (θ n) w₀ ≤
        R * OrderedDual.ofOrderedDual ψ w₀ := by
      have hle_dual := sum_le_of_disjoint_nonneg_le hθ0 hθ_disj (smul_nonneg hR_pos.le hψ0)
        (fun _ ↦ inf_le_right) t
      simpa only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply,
        smul_eq_mul] using OrderedDual.le_iff.mp hle_dual w₀ hw₀
    have hsum_ge : (M : ℝ) * (δ / 2) ≤ ∑ n ∈ t, OrderedDual.ofOrderedDual (θ n) w₀ := by
      calc (M : ℝ) * (δ / 2) = ∑ _n ∈ t, (δ / 2) := by rw [Finset.sum_const, ht_card, nsmul_eq_mul]
        _ ≤ ∑ n ∈ t, OrderedDual.ofOrderedDual (θ n) w₀ := Finset.sum_le_sum fun n hn ↦ ht_sub hn
    have h1 := Nat.le_ceil ((R * OrderedDual.ofOrderedDual ψ w₀ + 1) / (δ / 2))
    have h2 : ((Nat.ceil ((R * OrderedDual.ofOrderedDual ψ w₀ + 1) / (δ / 2)) : ℝ) < M) := by
      dsimp [M]; exact_mod_cast Nat.lt_succ_self _
    have hM_gt := ((div_le_iff₀ (half_pos hδ)).mp h1).trans_lt
      (mul_lt_mul_of_pos_right h2 (half_pos hδ))
    linarith
  obtain ⟨n₀, hn₀S, hn₀_not_bad⟩ := (hS.sdiff hfin_bad).nonempty
  have hn₀_lt : OrderedDual.ofOrderedDual (θ n₀) w₀ < δ / 2 := lt_of_not_ge hn₀_not_bad
  let g : OrderedDual E := (φ n₀ - R • ψ)⁺
  let h : OrderedDual E := (φ n₀ - R • ψ)⁻
  obtain ⟨u₀, v₀, hu₀, hv₀, huv, hgv, hhu⟩ := exists_decomp_of_inf_eq_zero_orderedDual g h
    (posPart_nonneg _) (negPart_nonneg _) (_root_.posPart_inf_negPart_eq_zero _) hw₀ (half_pos hδ)
  have hu₀_le : u₀ ≤ w₀ := huv ▸ le_add_of_nonneg_right hv₀
  have hv₀_le : v₀ ≤ w₀ := huv ▸ le_add_of_nonneg_left hu₀
  have hφ_v₀ : OrderedDual.ofOrderedDual (φ n₀) v₀ < δ := by
    have hid : φ n₀ = g + θ n₀ := by
      have hsub : θ n₀ = φ n₀ - g := (sub_posPart_sub_eq_inf (φ n₀) (R • ψ)).symm
      rw [hsub, add_sub_cancel]
    have hθv := monotone_of_nonneg_orderedDual (hθ0 n₀) hv₀_le
    have heval : OrderedDual.ofOrderedDual (φ n₀) v₀ =
        OrderedDual.ofOrderedDual g v₀ + OrderedDual.ofOrderedDual (θ n₀) v₀ := by
      conv_lhs => rw [hid, map_add, add_apply]
    linarith
  have hψ_u₀ : OrderedDual.ofOrderedDual ψ u₀ < δ := by
    have hle_Rψ : R • ψ ≤ h + φ n₀ := by
      have hneg_eq : h = (R • ψ - φ n₀)⁺ := by dsimp [h]; rw [← posPart_neg, neg_sub]
      rw [hneg_eq]
      have h1 := add_le_add_left (le_posPart (R • ψ - φ n₀)) (φ n₀)
      rwa [sub_add_cancel] at h1
    have heval := OrderedDual.le_iff.mp hle_Rψ u₀ hu₀
    simp only [map_smul, map_add, smul_apply, add_apply, smul_eq_mul] at heval
    have hφu_le : OrderedDual.ofOrderedDual (φ n₀) u₀ ≤ C * ‖w₀‖ :=
      (monotone_of_nonneg_orderedDual (hφ0 n₀) hu₀_le).trans <| (Real.le_norm_self _).trans <|
        ((OrderedDual.ofOrderedDual (φ n₀)).le_opNorm w₀).trans
          (mul_le_mul_of_nonneg_right (hnorm n₀) (norm_nonneg w₀))
    exact ((lt_div_iff₀' hR_pos).mpr (by linarith :
      R * OrderedDual.ofOrderedDual ψ u₀ < δ / 2 + C * ‖w₀‖ + 1)).trans_eq
      (by dsimp [R]; rw [div_div_cancel₀]; positivity)
  let S' : Set ℕ := {m ∈ S | n₀ < m ∧ OrderedDual.ofOrderedDual (φ m) u₀ < 2 * δ}
  have hS'_inf : S'.Infinite := by
    by_contra hnot_inf
    have hfin : S'.Finite := Set.not_infinite.mp hnot_inf
    classical
    let N_max : ℕ := n₀ + 1 + hfin.toFinset.sup id
    obtain ⟨m₁, hm₁S, hm₁_not⟩ :=
      (hS.sdiff (Finset.finite_toSet (Finset.range (N_max + 1)))).nonempty
    have hm₁_ge : N_max + 1 ≤ m₁ := by simpa [Finset.mem_range] using hm₁_not
    have hev : ∀ᶠ a : S in atTop, 2 * δ ≤ OrderedDual.ofOrderedDual (φ a.val) u₀ := by
      refine eventually_atTop.mpr ⟨⟨m₁, hm₁S⟩, fun a ha ↦ ?_⟩
      have ha_ge : N_max + 1 ≤ (a : ℕ) := hm₁_ge.trans (Subtype.coe_le_coe.mpr ha)
      have ha_gt : n₀ < (a : ℕ) := by dsimp [N_max] at ha_ge; omega
      have ha_not_S' : (a : ℕ) ∉ S' := fun hmem ↦ by
        have hle_sup := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem)
        dsimp [id] at hle_sup; dsimp [N_max] at ha_ge; omega
      by_contra hlt; push Not at hlt; exact ha_not_S' ⟨a.property, ha_gt, hlt⟩
    have hle_lim : 2 * δ ≤ ψ_w u₀ := le_of_mapClusterPt_weakDual hcl u₀ hev
    change 2 * δ ≤ OrderedDual.ofOrderedDual ψ u₀ at hle_lim
    linarith [hψ_u₀, hδ]
  let d₀ : E := (u₀ - v₀)⁺
  let w₁ : E := (u₀ - v₀)⁻
  have hd₀_le : d₀ ≤ w₀ := (sup_le (sub_le_self u₀ hv₀) hu₀).trans hu₀_le
  have hw₁_le : w₁ ≤ w₀ := by
    change (-(u₀ - v₀))⁺ ≤ w₀; rw [neg_sub]
    exact (sup_le (sub_le_self v₀ hu₀) hv₀).trans hv₀_le
  refine ⟨n₀, d₀, w₁, S', hn₀S, posPart_nonneg _, hd₀_le, negPart_nonneg _, hw₁_le,
    _root_.posPart_inf_negPart_eq_zero _, hS'_inf, fun m hm ↦ ⟨hm.1, hm.2.1⟩, ?_, fun m hm ↦ ?_⟩
  · have hm := monotone_of_nonneg_orderedDual (hφ0 n₀)
      ((show w₀ - (v₀ + v₀) = u₀ - v₀ by rw [← huv]; abel).trans_le (le_posPart _))
    rw [map_sub, map_add] at hm; linarith [hge n₀ hn₀S]
  · have hm_mono := monotone_of_nonneg_orderedDual (hφ0 m)
      (show w₀ - (u₀ + u₀) ≤ w₁ from
        (show w₀ - (u₀ + u₀) = -(u₀ - v₀) by rw [← huv]; abel).trans_le (le_posPart _))
    rw [map_sub, map_add] at hm_mono; linarith [hge m hm.1, hm.2.2]

private structure DisjIterState (φ : ℕ → OrderedDual E) (w : E) (ε : ℝ) (k : ℕ) where
  w_cur : E
  S_cur : Set ℕ
  hw0 : 0 ≤ w_cur
  hww : w_cur ≤ w
  hS_inf : S_cur.Infinite
  hge : ∀ m ∈ S_cur, ε / 2 + (ε / 2) * (2 : ℝ)⁻¹ ^ k ≤ OrderedDual.ofOrderedDual (φ m) w_cur

/-- **Aliprantis–Burkinshaw disjoint functional decomposition**. -/
private lemma exists_disjoint_subseq_of_disjoint_orderedDual_ge {φ : ℕ → OrderedDual E}
    (hφ0 : ∀ n, 0 ≤ φ n) (hdisj : IsDisjointSeq φ) (hbdd : Bornology.IsBounded (range φ))
    {w : E} (hw : 0 ≤ w) {ε : ℝ} (hε : 0 < ε)
    (hge : ∀ n, ε ≤ OrderedDual.ofOrderedDual (φ n) w) :
    ∃ (idx : ℕ → ℕ) (d : ℕ → E), StrictMono idx ∧ (∀ k, d k ∈ Set.Icc 0 w) ∧
      IsDisjointSeq d ∧ ∀ k, ε / 2 ≤ OrderedDual.ofOrderedDual (φ (idx k)) (d k) := by
  classical
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_right C₀ 1)
  have hnorm : ∀ n, ‖φ n‖ ≤ C := fun n ↦ (hC₀ _ (mem_range_self n)).trans (le_max_left C₀ 1)
  have hη_step : ∀ k : ℕ, (ε / 2 + (ε / 2) * (2 : ℝ)⁻¹ ^ k) - 4 * ((ε / 16) * (2 : ℝ)⁻¹ ^ k) =
      ε / 2 + (ε / 2) * (2 : ℝ)⁻¹ ^ (k + 1) := fun k ↦ by rw [pow_succ]; ring
  have hnext : ∀ (k : ℕ) (st : DisjIterState φ w ε k),
      ∃ (st' : DisjIterState φ w ε (k + 1)) (n₀ : ℕ) (d₀ : E),
        n₀ ∈ st.S_cur ∧ 0 ≤ d₀ ∧ d₀ ≤ st.w_cur ∧ st'.w_cur ≤ st.w_cur ∧
        d₀ ⊓ st'.w_cur = 0 ∧ (∀ m ∈ st'.S_cur, m ∈ st.S_cur ∧ n₀ < m) ∧
        ε / 2 ≤ OrderedDual.ofOrderedDual (φ n₀) d₀ := fun k st ↦ by
    obtain ⟨n₀, d₀, w₁, S', hn₀, hd₀0, hd₀w, hw₁0, hw₁w, hdisj₀, hS'_inf, hS'_sub, hd₀_ge,
      hw₁_ge⟩ := exists_disjoint_step_orderedDual hφ0 hdisj hC_pos hnorm st.hw0 st.hS_inf
        (by positivity : 0 < (ε / 16) * (2 : ℝ)⁻¹ ^ k) st.hge
    rw [hη_step k] at hd₀_ge hw₁_ge
    exact ⟨⟨w₁, S', hw₁0, hw₁w.trans st.hww, hS'_inf, hw₁_ge⟩, n₀, d₀,
      hn₀, hd₀0, hd₀w, hw₁w, hdisj₀, hS'_sub, (le_add_of_nonneg_right (by positivity)).trans hd₀_ge⟩
  let init : DisjIterState φ w ε 0 :=
    ⟨w, univ, hw, le_rfl, infinite_univ, fun m _ ↦ by simpa using hge m⟩
  let states : ∀ k, DisjIterState φ w ε k := fun k ↦
    Nat.rec init (fun j st ↦ Classical.choose (hnext j st)) k
  let idx : ℕ → ℕ := fun k ↦ Classical.choose (Classical.choose_spec (hnext k (states k)))
  let d : ℕ → E := fun k ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hnext k (states k))))
  have hprops : ∀ k, idx k ∈ (states k).S_cur ∧ 0 ≤ d k ∧ d k ≤ (states k).w_cur ∧
      (states (k + 1)).w_cur ≤ (states k).w_cur ∧ d k ⊓ (states (k + 1)).w_cur = 0 ∧
      (∀ m ∈ (states (k + 1)).S_cur, m ∈ (states k).S_cur ∧ idx k < m) ∧
      ε / 2 ≤ OrderedDual.ofOrderedDual (φ (idx k)) (d k) := fun k ↦
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hnext k (states k))))
  have hw_anti : Antitone (fun k ↦ (states k).w_cur) :=
    antitone_nat_of_succ_le fun k ↦ (hprops k).2.2.2.1
  have hS_anti : Antitone (fun k ↦ (states k).S_cur) :=
    antitone_nat_of_succ_le fun k m hm ↦ ((hprops k).2.2.2.2.2.1 m hm).1
  have hidx_strict : StrictMono idx := fun j k hjk ↦
    ((hprops j).2.2.2.2.2.1 (idx k) (hS_anti (Nat.succ_le_of_lt hjk) (hprops k).1)).2
  have hd_Icc : ∀ k, d k ∈ Set.Icc 0 w := fun k ↦
    ⟨(hprops k).2.1, (hprops k).2.2.1.trans (states k).hww⟩
  have hd_disj : IsDisjointSeq d := by
    have hlt_disj : ∀ {j k : ℕ}, j < k → |d j| ⊓ |d k| = 0 := fun {j k} hjk ↦ by
      rw [abs_of_nonneg (hd_Icc j).1, abs_of_nonneg (hd_Icc k).1]
      exact le_antisymm
        ((inf_le_inf_left (d j) ((hprops k).2.2.1.trans (hw_anti (Nat.succ_le_of_lt hjk)))).trans_eq
          (hprops j).2.2.2.2.1) (le_inf (hd_Icc j).1 (hd_Icc k).1)
    intro j k hjk
    exact (lt_or_gt_of_ne hjk).elim hlt_disj fun h ↦ inf_comm |d k| |d j| ▸ hlt_disj h
  exact ⟨idx, d, hidx_strict, hd_Icc, hd_disj, fun k ↦ (hprops k).2.2.2.2.2.2⟩

private lemma exists_abs_le_and_ge_abs_apply (g : OrderedDual E) {u : E} (hu : 0 ≤ u)
    {c : ℝ} (hc : 0 < c) (hge : c ≤ OrderedDual.ofOrderedDual |g| u) :
    ∃ y : E, |y| ≤ u ∧ c / 2 ≤ |OrderedDual.ofOrderedDual g y| := by
  have habs_eq : |g| = OrderedDual.toOrderedDual
      (StrongDual.posPart (OrderedDual.ofOrderedDual (g + g))) - g := by
    refine le_antisymm (sup_le (le_sub_iff_add_le.mpr ?_) (neg_le_sub_iff_le_add.mpr ?_))
      (sub_le_iff_le_add.mpr ?_)
    · intro v hv
      have hle := StrongDual.le_posPart_of_nonneg (OrderedDual.ofOrderedDual (g + g)) hv
      simp only [map_add, OrderedDual.ofOrderedDual_toOrderedDual, add_apply] at hle ⊢
      exact hle
    · intro v hv
      have h0 := StrongDual.posPart_nonneg (OrderedDual.ofOrderedDual (g + g)) hv
      simp only [map_add, OrderedDual.ofOrderedDual_toOrderedDual, add_apply] at h0 ⊢
      linarith
    · intro v hv
      rw [OrderedDual.ofOrderedDual_toOrderedDual]
      have hnonneg_sum : 0 ≤ |g| + g := by
        simpa [sub_eq_add_neg] using sub_nonneg.mpr (neg_le_abs g)
      have hsum_nonneg : ∀ w : E, 0 ≤ w → 0 ≤ OrderedDual.ofOrderedDual (|g| + g) w :=
        fun w hw ↦ OrderedDual.nonneg_iff.mp hnonneg_sum w hw
      have hsum_le : ∀ w : E, 0 ≤ w →
          OrderedDual.ofOrderedDual (g + g) w ≤ OrderedDual.ofOrderedDual (|g| + g) w :=
        fun w hw ↦ OrderedDual.le_iff.mp (add_le_add_left (le_abs_self g) g) w hw
      exact StrongDual.posPart_le_of_nonneg_of_le (OrderedDual.ofOrderedDual (g + g))
        (OrderedDual.ofOrderedDual (|g| + g)) hsum_nonneg hsum_le hv
  have h1 := hge
  rw [habs_eq, map_sub, OrderedDual.ofOrderedDual_toOrderedDual, sub_apply,
    StrongDual.posPart_apply_of_nonneg _ hu] at h1
  have hne : {r : ℝ | ∃ z : E, 0 ≤ z ∧ z ≤ u ∧ r = OrderedDual.ofOrderedDual (g + g) z}.Nonempty :=
    ⟨0, 0, le_rfl, hu, (map_zero _).symm⟩
  have hlt_sup : OrderedDual.ofOrderedDual g u + c / 2 <
      sSup {r : ℝ | ∃ z : E, 0 ≤ z ∧ z ≤ u ∧ r = OrderedDual.ofOrderedDual (g + g) z} := by
    change OrderedDual.ofOrderedDual g u + c / 2 <
      StrongDual.posPartCone (OrderedDual.ofOrderedDual (g + g)) u; linarith
  obtain ⟨_, ⟨z, hz0, hzu, rfl⟩, hz_gt⟩ := exists_lt_of_lt_csSup hne hlt_sup
  let y : E := z + z - u
  have hy_abs : |y| ≤ u := sup_le (sub_le_iff_le_add.mpr (add_le_add hzu hzu)) <| by
    dsimp [y]; rw [neg_sub]; exact sub_le_self _ (add_nonneg hz0 hz0)
  have h2z : OrderedDual.ofOrderedDual (g + g) z - OrderedDual.ofOrderedDual g u =
      OrderedDual.ofOrderedDual g y := by dsimp [y]; simp only [map_add, map_sub, add_apply]
  exact ⟨y, hy_abs, (by linarith : c / 2 ≤ OrderedDual.ofOrderedDual g y).trans (le_abs_self _)⟩

/-- If `[0, w]` admits no non-null disjoint sequence against `sol(B)`, then `|h_n| w → 0` for
every disjoint sequence `(h_n)` in `sol(B)`. -/
private lemma tendsto_abs_apply_zero_of_forall_disjoint_Icc {B : Set (OrderedDual E)}
    (hB : Bornology.IsBounded B) {w : E} (hw : 0 ≤ w)
    (hIcc : ∀ d : ℕ → E, (∀ n, d n ∈ Set.Icc 0 w) → IsDisjointSeq d →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ g ∈ B, |OrderedDual.ofOrderedDual g (d n)| ≤ ε)
    {h : ℕ → OrderedDual E} (hh : ∀ n, h n ∈ solidHull B) (hdisj : IsDisjointSeq h) :
    Tendsto (fun n ↦ OrderedDual.ofOrderedDual |h n| w) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n in atTop, ε ≤ OrderedDual.ofOrderedDual |h n| w :=
    hfreq.mono fun n hn ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (OrderedDual.nonneg_iff.mp (abs_nonneg (h n)) w hw)] at hn; exact hn
  obtain ⟨sub, hsub_mono, hsub_ge⟩ := extraction_of_frequently_atTop hfreq'
  let φ : ℕ → OrderedDual E := fun m ↦ |h (sub m)|
  have hφ_disj : IsDisjointSeq φ := fun i j hij ↦ by
    dsimp [φ]; rw [abs_abs, abs_abs]; exact hdisj (hsub_mono.injective.ne hij)
  have hφ_bdd : Bornology.IsBounded (range φ) := (isBounded_solidHull_iff.mpr hB).subset <| by
    rintro _ ⟨m, rfl⟩; obtain ⟨g, hgB, hhg⟩ := hh (sub m); exact ⟨g, hgB, (abs_abs _).trans_le hhg⟩
  obtain ⟨idx, d, _, hd_Icc, hd_disj, hd_ge⟩ :=
    exists_disjoint_subseq_of_disjoint_orderedDual_ge (fun _ ↦ abs_nonneg _) hφ_disj hφ_bdd
      hw hε hsub_ge
  have hsol_eval : ∀ k, ∃ g ∈ B, ∃ y : E, |y| ≤ d k ∧
      ε / 4 ≤ |OrderedDual.ofOrderedDual g y| := fun k ↦ by
    obtain ⟨g, hgB, hle_g⟩ := hh (sub (idx k))
    obtain ⟨y, hy_abs, hy_ge⟩ := exists_abs_le_and_ge_abs_apply g (hd_Icc k).1 (half_pos hε)
      ((hd_ge k).trans (OrderedDual.le_iff.mp hle_g (d k) (hd_Icc k).1))
    exact ⟨g, hgB, y, hy_abs, by linarith⟩
  choose g_k hg_k y_k hy_k hge_k using hsol_eval
  have hy_pos_neg : ∀ k, ε / 8 ≤ |OrderedDual.ofOrderedDual (g_k k) (y_k k)⁺| ∨
      ε / 8 ≤ |OrderedDual.ofOrderedDual (g_k k) (y_k k)⁻| := fun k ↦ by
    by_contra hboth; push Not at hboth
    have hsplit : OrderedDual.ofOrderedDual (g_k k) (y_k k) =
        OrderedDual.ofOrderedDual (g_k k) (y_k k)⁺ -
          OrderedDual.ofOrderedDual (g_k k) (y_k k)⁻ := by rw [← map_sub, posPart_sub_negPart]
    linarith [hge_k k, hboth.1, hboth.2, hsplit ▸ abs_sub
      (OrderedDual.ofOrderedDual (g_k k) (y_k k)⁺) (OrderedDual.ofOrderedDual (g_k k) (y_k k)⁻)]
  let d' : ℕ → E := fun k ↦
    if ε / 8 ≤ |OrderedDual.ofOrderedDual (g_k k) (y_k k)⁺| then (y_k k)⁺ else (y_k k)⁻
  have hd'_le : ∀ k, d' k ≤ d k := fun k ↦ by
    dsimp [d']; split_ifs
    · exact (sup_le (le_abs_self _) (abs_nonneg _)).trans (hy_k k)
    · exact (sup_le (neg_le_abs _) (abs_nonneg _)).trans (hy_k k)
  have hd'_Icc : ∀ k, d' k ∈ Set.Icc 0 w := fun k ↦ ⟨by
    dsimp [d']; split_ifs <;> [exact posPart_nonneg _; exact negPart_nonneg _],
    (hd'_le k).trans (hd_Icc k).2⟩
  have hd'_disj : IsDisjointSeq d' := hd_disj.mono_abs fun k ↦ by
    rw [abs_of_nonneg (hd'_Icc k).1, abs_of_nonneg (hd_Icc k).1]; exact hd'_le k
  have hd'_ge : ∀ k, ε / 8 ≤ |OrderedDual.ofOrderedDual (g_k k) (d' k)| := fun k ↦ by
    dsimp [d']; split_ifs with hk
    · exact hk
    · exact (hy_pos_neg k).resolve_left hk
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hIcc d' hd'_Icc hd'_disj (ε / 16) (by positivity))
  linarith [hd'_ge K₀, hK₀ K₀ le_rfl (g_k K₀) (hg_k K₀)]

private lemma disjoint_duality_forward [CompleteSpace E] {A : Set E} {B : Set (OrderedDual E)}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (h1 : ∀ d : ℕ → E, (∀ n, d n ∈ solidHull A) → IsDisjointSeq d →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ g ∈ B, |OrderedDual.ofOrderedDual g (d n)| ≤ ε) :
    ∀ h : ℕ → OrderedDual E, (∀ n, h n ∈ solidHull B) → IsDisjointSeq h →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |OrderedDual.ofOrderedDual (h n) x| ≤ ε := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · intro _ _ _ _ _; exact Eventually.of_forall fun _ _ hx ↦ hx.elim
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · intro h hh; exfalso; simpa using hh 0
  obtain ⟨C_B, hC_B⟩ := isBounded_iff_forall_norm_le.mp hB
  let K_B : ℝ := max C_B 0
  have hKB0 : 0 ≤ K_B := le_max_right C_B 0
  have hpt_bound : ∀ g ∈ B, ∀ x : E, OrderedDual.ofOrderedDual |g| |x| ≤ K_B * ‖x‖ :=
    fun g hg x ↦ (OrderedDual.abs_apply_le_norm_mul g (abs_nonneg x)).trans
      ((mul_le_mul_of_nonneg_right ((hC_B g hg).trans (le_max_left C_B 0))
        (norm_nonneg _)).trans_eq (by rw [norm_abs_eq_norm]))
  let ρ : E → ℝ := fun x ↦ sSup ((fun g : OrderedDual E ↦ OrderedDual.ofOrderedDual |g| |x|) '' B)
  have hρ_bdd_set : ∀ x : E,
      BddAbove ((fun g : OrderedDual E ↦ OrderedDual.ofOrderedDual |g| |x|) '' B) :=
    fun x ↦ ⟨K_B * ‖x‖, by rintro _ ⟨g, hg, rfl⟩; exact hpt_bound g hg x⟩
  have hρ_sub : ∀ x y : E, ρ (x + y) ≤ ρ x + ρ y := fun x y ↦
    csSup_le (hBne.image _) <| by
      rintro _ ⟨g, hg, rfl⟩
      exact ((monotone_of_nonneg_orderedDual (abs_nonneg g) (abs_add_le x y)).trans_eq
        (map_add _ _ _)).trans (add_le_add (le_csSup (hρ_bdd_set x) ⟨g, hg, rfl⟩)
          (le_csSup (hρ_bdd_set y) ⟨g, hg, rfl⟩))
  have hρ_mono : ∀ x y : E, |x| ≤ |y| → ρ x ≤ ρ y := fun x y hxy ↦
    csSup_le (hBne.image _) <| by
      rintro _ ⟨g, hg, rfl⟩
      exact (monotone_of_nonneg_orderedDual (abs_nonneg g) hxy).trans
        (le_csSup (hρ_bdd_set y) ⟨g, hg, rfl⟩)
  have hρ_norm : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : E, ρ x ≤ K * ‖x‖ :=
    ⟨K_B, hKB0, fun x ↦ csSup_le (hBne.image _) <| by rintro _ ⟨g, hg, rfl⟩; exact hpt_bound g hg x⟩
  have hρ_disj : ∀ d : ℕ → E, (∀ n, d n ∈ solidHull A) → IsDisjointSeq d →
      Tendsto (fun n ↦ ρ (d n)) atTop (𝓝 0) := fun d hd hdisj ↦ by
    have hρ0 : ∀ n, 0 ≤ ρ (d n) := fun n ↦ by
      obtain ⟨g₀, hg₀⟩ := hBne
      exact (OrderedDual.nonneg_iff.mp (abs_nonneg g₀) _ (abs_nonneg _)).trans
        (le_csSup (hρ_bdd_set (d n)) ⟨g₀, hg₀, rfl⟩)
    rw [Metric.tendsto_nhds]; intro δ hδ
    by_contra hnot; rw [Filter.not_eventually] at hnot
    obtain ⟨sub, hsub_mono, hsub_ge⟩ := extraction_of_frequently_atTop hnot
    have hex_y : ∀ k, ∃ g ∈ B, ∃ y : E, |y| ≤ |d (sub k)| ∧
        δ / 4 ≤ |OrderedDual.ofOrderedDual g y| := fun k ↦ by
      have hk := hsub_ge k; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ0 (sub k)), not_lt] at hk
      obtain ⟨_, ⟨g, hgB, rfl⟩, hg_gt⟩ := exists_lt_of_lt_csSup (hBne.image _)
        (lt_of_lt_of_le (half_lt_self hδ) hk)
      obtain ⟨y, hy_abs, hy_ge⟩ :=
        exists_abs_le_and_ge_abs_apply g (abs_nonneg _) (half_pos hδ) hg_gt.le
      exact ⟨g, hgB, y, hy_abs, by linarith⟩
    choose g_k hg_k y_k hy_k hge_k using hex_y
    have hy_sol : ∀ k, y_k k ∈ solidHull A := fun k ↦ by
      obtain ⟨a, haA, hda⟩ := hd (sub k); exact ⟨a, haA, (hy_k k).trans hda⟩
    have hy_disj : IsDisjointSeq y_k := fun i j hij ↦ le_antisymm
      ((inf_le_inf (hy_k i) (hy_k j)).trans_eq (hdisj (hsub_mono.injective.ne hij)))
      (le_inf (abs_nonneg _) (abs_nonneg _))
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (h1 y_k hy_sol hy_disj (δ / 8) (by positivity))
    linarith [hge_k K₀, hK₀ K₀ le_rfl (g_k K₀) (hg_k K₀)]
  intro h hh hdisj ε hε
  obtain ⟨r, a_fin, ha_fin, happrox⟩ :=
    exists_le_solidSeminorm_sub_posPart hA hρ_sub hρ_mono hρ_norm hρ_disj (half_pos hε)
  let u : E := (4 : ℝ) ^ r • ∑ j : Fin r, |a_fin j|
  have hu0 : 0 ≤ u := smul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hlim_j : ∀ j : Fin r,
      Tendsto (fun n ↦ OrderedDual.ofOrderedDual |h n| |a_fin j|) atTop (𝓝 0) := fun j ↦
    tendsto_abs_apply_zero_of_forall_disjoint_Icc hB (abs_nonneg _)
      (fun d hd hd_disj ↦ h1 d
        (fun n ↦ ⟨a_fin j, ha_fin j, (abs_of_nonneg (hd n).1).trans_le (hd n).2⟩) hd_disj)
      hh hdisj
  have hlim_u : Tendsto (fun n ↦ OrderedDual.ofOrderedDual |h n| u) atTop (𝓝 0) := by
    have hsum_lim : ∀ s : Finset (Fin r),
        Tendsto (fun n ↦ ∑ j ∈ s, OrderedDual.ofOrderedDual |h n| |a_fin j|) atTop (𝓝 0) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        simpa [Finset.sum_insert has] using (hlim_j a).add ih
    have hmul_lim := (hsum_lim Finset.univ).const_mul ((4 : ℝ) ^ r)
    rw [mul_zero] at hmul_lim
    exact hmul_lim.congr fun n ↦ by dsimp [u]; rw [map_smul, map_sum, smul_eq_mul]
  filter_upwards [(Metric.tendsto_nhds.mp hlim_u) (ε / 2) (half_pos hε)] with n hn x hxA
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (OrderedDual.nonneg_iff.mp (abs_nonneg _) u hu0)] at hn
  obtain ⟨hx_u_Icc, hx_rem⟩ := abs_sub_inf_sup_neg hu0 x
  let x_u : E := (x ⊓ u) ⊔ (-u)
  obtain ⟨g_n, hg_n, hhn_le⟩ := hh n
  have hrem_le : OrderedDual.ofOrderedDual |h n| |x - x_u| ≤ ρ ((|x| - u)⁺) := by
    rw [hx_rem]
    exact (OrderedDual.le_iff.mp hhn_le _ (posPart_nonneg _)).trans
      ((monotone_of_nonneg_orderedDual (abs_nonneg g_n) (le_abs_self _)).trans
        (le_csSup (hρ_bdd_set _) ⟨g_n, hg_n, rfl⟩))
  have hsplit : OrderedDual.ofOrderedDual (h n) x =
      OrderedDual.ofOrderedDual (h n) x_u + OrderedDual.ofOrderedDual (h n) (x - x_u) := by
    rw [← map_add, add_sub_cancel]
  calc |OrderedDual.ofOrderedDual (h n) x|
      ≤ |OrderedDual.ofOrderedDual (h n) x_u| + |OrderedDual.ofOrderedDual (h n) (x - x_u)| :=
        hsplit ▸ abs_add_le _ _
    _ ≤ OrderedDual.ofOrderedDual |h n| |x_u| + OrderedDual.ofOrderedDual |h n| |x - x_u| :=
        add_le_add (abs_apply_le_apply_abs _ _) (abs_apply_le_apply_abs _ _)
    _ ≤ OrderedDual.ofOrderedDual |h n| u + ρ ((|x| - u)⁺) := add_le_add
        (monotone_of_nonneg_orderedDual (abs_nonneg _) (sup_le hx_u_Icc.2 (neg_le.mp hx_u_Icc.1)))
        hrem_le
    _ ≤ ε := by linarith [happrox x hxA]

/-- **Meyer-Nieberg–Aliprantis–Burkinshaw disjointness duality principle**: for norm-bounded subsets
`A ⊆ E` and `B ⊆ OrderedDual E` of a real Banach lattice `E`, every disjoint sequence in
`solidHull A` converges uniformly to `0` on `B` if and only if every disjoint sequence in
`solidHull B` converges uniformly to `0` on `A`. -/
theorem disjoint_duality_iff [CompleteSpace E] {A : Set E} {B : Set (OrderedDual E)}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    (∀ d : ℕ → E, (∀ n, d n ∈ solidHull A) → IsDisjointSeq d →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ g ∈ B, |OrderedDual.ofOrderedDual g (d n)| ≤ ε) ↔
      (∀ h : ℕ → OrderedDual E, (∀ n, h n ∈ solidHull B) → IsDisjointSeq h →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |OrderedDual.ofOrderedDual (h n) x| ≤ ε) := by
  refine ⟨disjoint_duality_forward hA hB, fun h2 d hd hdisj ε hε ↦ ?_⟩
  let J_A : Set (OrderedDual (OrderedDual E)) := evalOrderedBidual '' A
  have hJA_bdd : Bornology.IsBounded J_A := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA
    exact isBounded_iff_forall_norm_le.mpr ⟨C, by
      rintro _ ⟨x, hx, rfl⟩; exact (norm_evalOrderedBidual_le x).trans (hC x hx)⟩
  have hB_to_JA : ∀ h : ℕ → OrderedDual E, (∀ n, h n ∈ solidHull B) → IsDisjointSeq h →
      ∀ δ > 0, ∀ᶠ n in atTop, ∀ Ψ ∈ J_A, |OrderedDual.ofOrderedDual Ψ (h n)| ≤ δ := by
    intro h hh hdisj' δ hδ
    filter_upwards [h2 h hh hdisj' δ hδ] with n hn; rintro _ ⟨x, hxA, rfl⟩; exact hn x hxA
  have hforward := disjoint_duality_forward (E := OrderedDual E) hB hJA_bdd hB_to_JA
  let D : ℕ → OrderedDual (OrderedDual E) := fun n ↦ evalOrderedBidual (d n)
  have hD_sol : ∀ n, D n ∈ solidHull J_A := fun n ↦ by
    obtain ⟨a, haA, hda⟩ := hd n; refine ⟨evalOrderedBidual a, ⟨a, haA, rfl⟩, ?_⟩
    rw [← evalOrderedBidual_abs, ← evalOrderedBidual_abs]; exact evalOrderedBidual_mono hda
  have hD_disj : IsDisjointSeq D := fun m n hmn ↦ by
    dsimp [D]; rw [← evalOrderedBidual_abs, ← evalOrderedBidual_abs, ← evalOrderedBidual_inf,
      hdisj hmn]; ext φ; exact map_zero (OrderedDual.ofOrderedDual φ)
  exact hforward D hD_sol hD_disj ε hε

private lemma tendsto_apply_zero_of_disjoint_Icc_norm_zero
    {f : ℕ → OrderedDual E} (hdisj : IsDisjointSeq f) (hbdd : Bornology.IsBounded (range f))
    {x : E} (hd_zero : ∀ d : ℕ → E, (∀ n, d n ∈ Set.Icc 0 |x|) → IsDisjointSeq d →
      Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ OrderedDual.ofOrderedDual (f n) x) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let K : ℝ := max C 0
  have hIcc : ∀ d : ℕ → E, (∀ n, d n ∈ Set.Icc 0 |x|) → IsDisjointSeq d →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ g ∈ range f, |OrderedDual.ofOrderedDual g (d n)| ≤ ε := by
    intro d hd hd_disj ε hε
    filter_upwards [(Metric.tendsto_nhds.mp (hd_zero d hd hd_disj))
      (ε / (K + 1)) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn; rintro _ ⟨m, rfl⟩
    have hm_le : ‖f m‖ ≤ K := (hC _ (mem_range_self m)).trans (le_max_left C 0)
    exact ((OrderedDual.ofOrderedDual (f m)).le_opNorm (d n)).trans
      ((mul_le_mul (hm_le.trans (by linarith)) hn.le (norm_nonneg _) (by positivity)).trans_eq
        (mul_div_cancel₀ ε (by positivity)))
  have hlim_abs := tendsto_abs_apply_zero_of_forall_disjoint_Icc hbdd (abs_nonneg x) hIcc
    (fun n ↦ subset_solidHull _ (mem_range_self n)) hdisj
  exact squeeze_zero_norm' (Eventually.of_forall fun n ↦ by
    rw [Real.norm_eq_abs]; exact abs_apply_le_apply_abs (f n) x) hlim_abs

private lemma isWeakStarNullSeq_of_isDisjointSeq_of_hasOrderContinuousNorm
    [CompleteSpace E] [HasOrderContinuousNorm E] {f : ℕ → OrderedDual E}
    (hdisj : IsDisjointSeq f) (hbdd : Bornology.IsBounded (range f)) :
    OrderedDual.IsWeakStarNullSeq f := fun x ↦
  tendsto_apply_zero_of_disjoint_Icc_norm_zero hdisj hbdd <|
    (forall_antitone_le_tendsto_iff_disjoint_tendsto_zero (abs_nonneg x)).mp
      fun y hy_anti hy0 _ ↦ by
        obtain ⟨w, hw⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm
          (x := fun n ↦ y 0 - y n) (fun _ _ hmn ↦ sub_le_sub_left (hy_anti hmn) (y 0))
          ⟨y 0, by rintro _ ⟨n, rfl⟩; exact sub_le_self _ (hy0 n)⟩
        exact ⟨y 0 - w, by simpa [sub_sub_cancel] using (tendsto_const_nhds (x := y 0)).sub hw⟩

private lemma tendsto_apply_zero_of_mem_orderContinuousPart [CompleteSpace E]
    {f : ℕ → OrderedDual E} (hdisj : IsDisjointSeq f) (hbdd : Bornology.IsBounded (range f))
    {x : E} (hx : x ∈ orderContinuousPart E) :
    Tendsto (fun n ↦ OrderedDual.ofOrderedDual (f n) x) atTop (𝓝 0) :=
  tendsto_apply_zero_of_disjoint_Icc_norm_zero hdisj hbdd
    (mem_orderContinuousPart_iff_disjoint_tendsto_zero.mp hx)

private lemma norm_le_of_forall_closedBall_orderedDual {Z : Type*} [SeminormedAddCommGroup Z]
    [NormedSpace ℝ Z] {z : Z} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ g ∈ Metric.closedBall (0 : OrderedDual Z) 1, |OrderedDual.ofOrderedDual g z| ≤ ε) :
    ‖z‖ ≤ ε := by
  rcases eq_or_ne ‖z‖ 0 with hz0 | hz0
  · rw [hz0]; exact hε
  · obtain ⟨f, hf_norm, hf_eval⟩ := exists_dual_vector ℝ z hz0
    simpa [hf_eval, abs_of_nonneg (norm_nonneg z)] using h (OrderedDual.toOrderedDual f)
      (mem_closedBall_zero_iff.mpr (by simp [hf_norm]))

private lemma exists_scaled_closedBall_of_isDisjointSeq {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] {f : ℕ → Z}
    (hf_disj : IsDisjointSeq f) (hf_bdd : Bornology.IsBounded (range f)) :
    ∃ (R : ℝ) (h : ℕ → Z), 0 < R ∧ (∀ n, f n = R • h n) ∧ IsDisjointSeq h ∧
      ∀ n, h n ∈ Metric.closedBall (0 : Z) 1 := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hf_bdd
  let R : ℝ := max C 1; have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right C 1)
  refine ⟨R, fun n ↦ R⁻¹ • f n, hR, fun n ↦ (smul_inv_smul₀ hR.ne' (f n)).symm, fun i j hij ↦ ?_,
    fun n ↦ mem_closedBall_zero_iff.mpr ?_⟩
  · change |R⁻¹ • f i| ⊓ |R⁻¹ • f j| = 0
    rw [abs_smul_real, abs_smul_real, abs_of_pos (inv_pos.mpr hR)]
    simpa [hf_disj hij] using
      ((OrderIso.smulRight (β := Z) (inv_pos.mpr hR)).map_inf |f i| |f j|).symm
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (inv_mul_le_iff₀ hR).mpr ((mul_one R).symm ▸ (hC _ (mem_range_self n)).trans
      (le_max_left C 1))

private lemma isLWeaklyCompactSet_iff_forall_disjoint_orderedDual [CompleteSpace E] {A : Set E}
    (hA : Bornology.IsBounded A) :
    IsLWeaklyCompactSet A ↔
      ∀ f : ℕ → OrderedDual E, IsDisjointSeq f → Bornology.IsBounded (range f) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |OrderedDual.ofOrderedDual (f n) x| ≤ ε := by
  let B : Set (OrderedDual E) := Metric.closedBall (0 : OrderedDual E) 1
  have hB : Bornology.IsBounded B := isBounded_closedBall
  have hduality := disjoint_duality_iff hA hB
  rw [isLWeaklyCompactSet_iff]
  refine ⟨fun ⟨_, hL⟩ f hf_disj hf_bdd ε hε ↦ ?_, fun h2 ↦ ⟨hA, fun d hd hd_disj ↦ ?_⟩⟩
  · obtain ⟨R, h, hR, hfh, hh_disj, hh_ball⟩ :=
      exists_scaled_closedBall_of_isDisjointSeq hf_disj hf_bdd
    have h1 : ∀ d : ℕ → E, (∀ n, d n ∈ solidHull A) → IsDisjointSeq d →
        ∀ δ > 0, ∀ᶠ n in atTop, ∀ g ∈ B, |OrderedDual.ofOrderedDual g (d n)| ≤ δ := by
      intro d hd hd_disj δ hδ
      filter_upwards [(Metric.tendsto_nhds.mp (hL d hd hd_disj)) δ hδ] with n hn g hgB
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
      exact ((OrderedDual.ofOrderedDual g).le_opNorm (d n)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp hgB)).trans hn.le)
    filter_upwards [hduality.mp h1 h (fun n ↦ subset_solidHull B (hh_ball n)) hh_disj
      (ε / R) (by positivity)] with n hn x hxA
    rw [hfh n, map_smul, smul_apply, smul_eq_mul, abs_mul, abs_of_pos hR]
    exact (mul_le_mul_of_nonneg_left (hn x hxA) hR.le).trans_eq (mul_div_cancel₀ ε hR.ne')
  · have h2' : ∀ h : ℕ → OrderedDual E, (∀ n, h n ∈ solidHull B) → IsDisjointSeq h →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |OrderedDual.ofOrderedDual (h n) x| ≤ ε :=
      fun h hh hd' ↦ h2 h hd' ((isBounded_solidHull_iff.mpr hB).subset <|
        by rintro _ ⟨n, rfl⟩; exact hh n)
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hduality.mpr h2' d hd hd_disj (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (norm_le_of_forall_closedBall_orderedDual (half_pos hε).le hn).trans_lt (half_lt_self hε)

private lemma isAlmostLimitedSet_of_isLWeaklyCompactSet [CompleteSpace E] {A : Set E}
    (hA : IsLWeaklyCompactSet A) : IsAlmostLimitedSet A := by
  refine ⟨hA.1, fun f hdisj hf_ws ε hε ↦ ?_⟩; obtain ⟨M, _, hM⟩ := hf_ws.exists_norm_le
  exact (isLWeaklyCompactSet_iff_forall_disjoint_orderedDual hA.1).mp hA f hdisj
    (isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩) ε hε

end DisjointDualDecomposition
end BanachLattice

/-! ### 2. Meyer-Nieberg's Lwc–Mwc Duality, Schauder, Gantmacher (`thm:blo-du-lwc-mwc`(i)) -/

section DualNormAndAdjoint
namespace OrderedDual

/-- `OrderedDual.dualMap` preserves the operator norm (`‖dualMap T‖ = ‖T‖`). -/
@[simp]
theorem norm_dualMap {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) : ‖dualMap T‖ = ‖T‖ := by
  refine le_antisymm (norm_dualMap_le T) ?_
  rw [← ContinuousLinearMap.norm_precomp (𝕜 := ℝ) (E := X) (F := Y) T]
  refine (ContinuousLinearMap.precomp ℝ T :
      StrongDual ℝ Y →L[ℝ] StrongDual ℝ X).opNorm_le_bound (norm_nonneg _) fun f ↦ ?_
  have heq : (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X) f =
      ofOrderedDual (dualMap T (toOrderedDual f)) := rfl
  rw [heq, norm_ofOrderedDual]
  exact ((dualMap T).le_opNorm (toOrderedDual f)).trans_eq (by rw [norm_toOrderedDual])

end OrderedDual

namespace ContinuousLinearMap
open BanachLattice OrderedDual
section SchauderAndGantmacher
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma dualMap_eq_precomp_comp (T : X →L[ℝ] Y) :
    dualMap T = (toOrderedDual (X := X).toLinearIsometry.toContinuousLinearMap).comp
      ((precomp ℝ T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X).comp
        (ofOrderedDual (X := Y).toLinearIsometry.toContinuousLinearMap)) ∧
    (precomp ℝ T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X) =
      (ofOrderedDual (X := X).toLinearIsometry.toContinuousLinearMap).comp
        ((dualMap T).comp (toOrderedDual (X := Y).toLinearIsometry.toContinuousLinearMap)) :=
  ⟨by ext ψ x; rfl, by ext f x; rfl⟩

variable [CompleteSpace Y] {T : X →L[ℝ] Y}

/-- **Schauder's theorem** for `OrderedDual.dualMap`: `T : X →L[ℝ] Y` into a Banach space `Y` is
compact if and only if `OrderedDual.dualMap T` is compact. -/
theorem isCompactOperator_dualMap_iff : IsCompactOperator (dualMap T) ↔ IsCompactOperator T := by
  obtain ⟨heq, hcomp⟩ := dualMap_eq_precomp_comp T
  let eX := toOrderedDual (X := X).toLinearIsometry.toContinuousLinearMap
  let eX' := ofOrderedDual (X := X).toLinearIsometry.toContinuousLinearMap
  let eY := toOrderedDual (X := Y).toLinearIsometry.toContinuousLinearMap
  let eY' := ofOrderedDual (X := Y).toLinearIsometry.toContinuousLinearMap
  refine ⟨fun h ↦ (isCompactOperator_precomp_iff (T := T)).mp ?_, fun h ↦ ?_⟩
  · change IsCompactOperator (precomp ℝ T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X)
    rw [hcomp]; exact (h.comp_clm eY).clm_comp eX'
  · rw [heq]; exact (((isCompactOperator_precomp_iff (T := T)).mpr h).comp_clm eY').clm_comp eX

/-- **Gantmacher's theorem** for `OrderedDual.dualMap`: `T : X →L[ℝ] Y` into a Banach space `Y` is
weakly compact if and only if `OrderedDual.dualMap T` is weakly compact. -/
theorem isWeaklyCompact_dualMap_iff : (dualMap T).IsWeaklyCompact ↔ T.IsWeaklyCompact := by
  obtain ⟨heq, hcomp⟩ := dualMap_eq_precomp_comp T
  let eX := toOrderedDual (X := X).toLinearIsometry.toContinuousLinearMap
  let eX' := ofOrderedDual (X := X).toLinearIsometry.toContinuousLinearMap
  let eY := toOrderedDual (X := Y).toLinearIsometry.toContinuousLinearMap
  let eY' := ofOrderedDual (X := Y).toLinearIsometry.toContinuousLinearMap
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpre : (precomp ℝ T : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X).IsWeaklyCompact := by
      rw [hcomp]; exact (h.comp_clm eY).clm_comp eX'
    exact hpre.of_precomp
  · rw [heq]; exact (h.precomp.comp_clm eY').clm_comp eX

end SchauderAndGantmacher
section MeyerNiebergDuality

private lemma norm_orderedDual_le_of_closedBall {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {φ : OrderedDual X} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x ∈ Metric.closedBall (0 : X) 1, |ofOrderedDual φ x| ≤ ε) : ‖φ‖ ≤ ε :=
  (ofOrderedDual φ).opNorm_le_bound hε fun x ↦ by
    rcases eq_or_ne ‖x‖ 0 with hx0 | hx0
    · exact ((ofOrderedDual φ).le_opNorm x).trans (by rw [hx0, mul_zero, mul_zero])
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hz_mem : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr <| by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hx0]
      have hval := h _ hz_mem
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hxpos),
        inv_mul_le_iff₀ hxpos, mul_comm] at hval
      simpa [Real.norm_eq_abs] using hval

section BanachToLattice
variable {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
  [CompleteSpace F]

/-- **Meyer-Nieberg's Lwc–Mwc duality** (`thm:blo-du-lwc-mwc`(i), first equivalence): for any
real normed space `X` and real Banach lattice `F`, `T : X →L[ℝ] F` is L-weakly compact if and only
if its adjoint `OrderedDual.dualMap T : OrderedDual F →L[ℝ] OrderedDual X` is M-weakly compact. -/
theorem isLWeaklyCompactOperator_iff_isMWeaklyCompactOperator_dualMap {T : X →L[ℝ] F} :
    T.IsLWeaklyCompactOperator ↔ (dualMap T).IsMWeaklyCompactOperator := by
  have hA_bdd : Bornology.IsBounded (T '' Metric.closedBall (0 : X) 1) :=
    T.lipschitzWith.isBounded_image isBounded_closedBall
  rw [isLWeaklyCompactOperator_iff,
    isLWeaklyCompactSet_iff_forall_disjoint_orderedDual hA_bdd, isMWeaklyCompactOperator_iff]
  refine ⟨fun hL f hf_disj hf_bdd ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    fun hM f hf_disj hf_bdd ε hε ↦ ?_⟩
  · filter_upwards [hL f hf_disj hf_bdd (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (norm_orderedDual_le_of_closedBall (half_pos hε).le
      fun x hx ↦ hn (T x) ⟨x, hx, rfl⟩).trans_lt (half_lt_self hε)
  · filter_upwards [(Metric.tendsto_nhds.mp (hM hf_disj hf_bdd)) ε hε] with n hn
    rintro _ ⟨x, hx, rfl⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
    exact ((ofOrderedDual (dualMap T (f n))).le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hx)).trans hn.le)

theorem IsLWeaklyCompactOperator.isMWeaklyCompactOperator_dualMap {T : X →L[ℝ] F}
    (hT : T.IsLWeaklyCompactOperator) : (dualMap T).IsMWeaklyCompactOperator :=
  isLWeaklyCompactOperator_iff_isMWeaklyCompactOperator_dualMap.mp hT

/-- Every L-weakly compact operator into a complete Banach lattice is weakly compact. -/
theorem IsLWeaklyCompactOperator.isWeaklyCompact {T : X →L[ℝ] F}
    (hT : T.IsLWeaklyCompactOperator) : T.IsWeaklyCompact :=
  isWeaklyCompact_def.mpr hT.isCompact_closure_toWeakSpace

/-- Every L-weakly compact operator into a complete Banach lattice is semi-compact. -/
theorem IsLWeaklyCompactOperator.isSemiCompactOperator {T : X →L[ℝ] F}
    (hT : T.IsLWeaklyCompactOperator) : T.IsSemiCompactOperator := hT.isAlmostOrderBoundedSet

/-- Every L-weakly compact operator into a complete Banach lattice is almost limited. -/
theorem IsLWeaklyCompactOperator.isAlmostLimitedOperator {T : X →L[ℝ] F}
    (hT : T.IsLWeaklyCompactOperator) : T.IsAlmostLimitedOperator :=
  isAlmostLimitedSet_of_isLWeaklyCompactSet hT

/-- When `F` has order-continuous norm, `T : X →L[ℝ] F` is semi-compact iff it is L-weakly
compact. -/
theorem isSemiCompactOperator_iff_isLWeaklyCompactOperator [HasOrderContinuousNorm F]
    {T : X →L[ℝ] F} : T.IsSemiCompactOperator ↔ T.IsLWeaklyCompactOperator :=
  isLWeaklyCompactSet_iff_isAlmostOrderBoundedSet.symm

/-- When `F` has order-continuous norm, `T : X →L[ℝ] F` is almost limited iff it is L-weakly
compact (`thm:blo-du-lwc-mwc`(ii)). -/
theorem isAlmostLimitedOperator_iff_isLWeaklyCompactOperator [HasOrderContinuousNorm F]
    {T : X →L[ℝ] F} : T.IsAlmostLimitedOperator ↔ T.IsLWeaklyCompactOperator :=
  ⟨fun hAL ↦ (isLWeaklyCompactSet_iff_forall_disjoint_orderedDual hAL.1).mpr
      fun f hf_disj hf_bdd ε hε ↦ hAL.2 f hf_disj
        (isWeakStarNullSeq_of_isDisjointSeq_of_hasOrderContinuousNorm hf_disj hf_bdd) ε hε,
    IsLWeaklyCompactOperator.isAlmostLimitedOperator⟩

/-- Threefold equivalence `Lwc = SemiCompact = AlmostLimited` for operators into a real Banach
lattice `F` with order-continuous norm (`thm:blo-du-lwc-mwc`(ii)). -/
theorem tfae_isLWeaklyCompactOperator_of_hasOrderContinuousNorm [HasOrderContinuousNorm F]
    (T : X →L[ℝ] F) :
    List.TFAE [T.IsLWeaklyCompactOperator, T.IsSemiCompactOperator, T.IsAlmostLimitedOperator] := by
  tfae_have 1 ↔ 2 := isSemiCompactOperator_iff_isLWeaklyCompactOperator.symm
  tfae_have 3 ↔ 1 := isAlmostLimitedOperator_iff_isLWeaklyCompactOperator; tfae_finish
end BanachToLattice

section LatticeToBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]

/-- **Meyer-Nieberg's Lwc–Mwc duality** (`thm:blo-du-lwc-mwc`(i), second equivalence): for any
real Banach lattice `E` and real normed space `Y`, `S : E →L[ℝ] Y` is M-weakly compact if and only
if its adjoint `OrderedDual.dualMap S : OrderedDual Y →L[ℝ] OrderedDual E` is L-weakly compact. -/
theorem isMWeaklyCompactOperator_iff_isLWeaklyCompactOperator_dualMap
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {S : E →L[ℝ] Y} :
    S.IsMWeaklyCompactOperator ↔ (dualMap S).IsLWeaklyCompactOperator := by
  let A : Set E := Metric.closedBall (0 : E) 1
  let B : Set (OrderedDual E) := dualMap S '' Metric.closedBall (0 : OrderedDual Y) 1
  have hA_bdd : Bornology.IsBounded A := isBounded_closedBall
  have hB_bdd : Bornology.IsBounded B :=
    (dualMap S).lipschitzWith.isBounded_image isBounded_closedBall
  have hduality := disjoint_duality_iff hA_bdd hB_bdd
  rw [isMWeaklyCompactOperator_iff, isLWeaklyCompactOperator_iff, isLWeaklyCompactSet_iff]
  refine ⟨fun hM ↦ ⟨hB_bdd, fun h hh hh_disj ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩,
    fun ⟨_, hL⟩ d hd_disj hd_bdd ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  · have h1 : ∀ d : ℕ → E, (∀ n, d n ∈ solidHull A) → IsDisjointSeq d →
        ∀ δ > 0, ∀ᶠ n in atTop, ∀ g ∈ B, |ofOrderedDual g (d n)| ≤ δ :=
      fun d hd hd_disj δ hδ ↦ by
        have hd_bdd : Bornology.IsBounded (range d) :=
          (isBounded_solidHull_iff.mpr hA_bdd).subset <| by rintro _ ⟨n, rfl⟩; exact hd n
        filter_upwards [(Metric.tendsto_nhds.mp (hM hd_disj hd_bdd)) δ hδ] with n hn
        rintro _ ⟨ψ, hψ, rfl⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
        exact ((ofOrderedDual ψ).le_opNorm (S (d n))).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp hψ)).trans hn.le)
    filter_upwards [hduality.mp h1 h hh hh_disj (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (norm_orderedDual_le_of_closedBall (half_pos hε).le hn).trans_lt (half_lt_self hε)
  · obtain ⟨R, d', hR, hdd', hd'_disj, hd'_ball⟩ :=
      exists_scaled_closedBall_of_isDisjointSeq hd_disj hd_bdd
    have h2 : ∀ h : ℕ → OrderedDual E, (∀ n, h n ∈ solidHull B) → IsDisjointSeq h →
        ∀ δ > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |ofOrderedDual (h n) x| ≤ δ :=
      fun h hh hh_disj δ hδ ↦ by
        filter_upwards [(Metric.tendsto_nhds.mp (hL h hh hh_disj)) δ hδ] with n hn x hxA
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
        exact ((ofOrderedDual (h n)).le_opNorm x).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hxA)).trans hn.le)
    filter_upwards [hduality.mpr h2 d' (fun n ↦ subset_solidHull A (hd'_ball n)) hd'_disj
      (ε / (2 * R)) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hSd' : ‖S (d' n)‖ ≤ ε / (2 * R) :=
      norm_le_of_forall_closedBall_orderedDual (by positivity) fun ψ hψ ↦ hn _ ⟨ψ, hψ, rfl⟩
    have hSd : ‖S (d n)‖ ≤ ε / 2 := by
      rw [hdd' n, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      exact (mul_le_mul_of_nonneg_left hSd' hR.le).trans_eq (by field_simp)
    linarith

theorem IsMWeaklyCompactOperator.isLWeaklyCompactOperator_dualMap
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {S : E →L[ℝ] Y}
    (hS : S.IsMWeaklyCompactOperator) : (dualMap S).IsLWeaklyCompactOperator :=
  isMWeaklyCompactOperator_iff_isLWeaklyCompactOperator_dualMap.mp hS

/-- Every M-weakly compact operator `S : E →L[ℝ] Y` from a real Banach lattice `E` into a complete
real normed space `Y` is weakly compact (by Meyer-Nieberg's duality and Gantmacher's theorem). -/
theorem IsMWeaklyCompactOperator.isWeaklyCompact {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {S : E →L[ℝ] Y} (hS : S.IsMWeaklyCompactOperator) :
    S.IsWeaklyCompact :=
  isWeaklyCompact_dualMap_iff.mp hS.isLWeaklyCompactOperator_dualMap.isWeaklyCompact

end LatticeToBanach
end MeyerNiebergDuality

/-! ### 3. Collective Semi-Compactness (`thm:blo-du-lwc-mwc`(iii)) -/

section CollectiveSemiCompact

/-- **Collective semi-compactness of collectively M-weakly compact order-bounded families**: every
collectively order-bounded and collectively M-weakly compact family `𝒯 ⊆ E →L[ℝ] F` between real
Banach lattices (`[CompleteSpace E]`) is collectively semi-compact. -/
theorem IsCollectivelyMWeaklyCompact.isCollectivelySemiCompact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F] {𝒯 : Set (E →L[ℝ] F)}
    (hOB : IsCollectivelyOrderBounded 𝒯) (hMwc : IsCollectivelyMWeaklyCompact 𝒯) :
    IsCollectivelySemiCompact 𝒯 := by
  classical
  rw [isCollectivelySemiCompact_iff]
  rcases 𝒯.eq_empty_or_nonempty with rfl | h𝒯ne
  · intro _ _; exact ⟨0, le_rfl, by simp⟩
  obtain ⟨K₀, hK₀⟩ := isBounded_iff_forall_norm_le.mp hOB.uniformBounded
  let K : ℝ := max K₀ 0; have hK0 : 0 ≤ K := le_max_right K₀ 0
  have hpt : ∀ {S : E →L[ℝ] F} {x y : E}, S ∈ 𝒯 → y ∈ Set.Icc (-|x|) |x| → ‖S y‖ ≤ K * ‖x‖ :=
    fun {S x y} hS hy ↦ (S.le_opNorm y).trans <| mul_le_mul ((hK₀ S hS).trans (le_max_left K₀ 0))
      ((HasSolidNorm.solid ((sup_le hy.2 (neg_le.mp hy.1)).trans (le_abs_self _))).trans_eq
        (norm_abs_eq_norm x)) (norm_nonneg y) hK0
  let ρ : E → ℝ := fun x ↦
    sSup ((fun p : (E →L[ℝ] F) × E ↦ ‖p.1 p.2‖) '' (𝒯 ×ˢ Set.Icc (-|x|) |x|))
  have hprod_ne : ∀ x : E, (𝒯 ×ˢ Set.Icc (-|x|) |x|).Nonempty :=
    fun x ↦ h𝒯ne.prod ⟨0, neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩
  have hρ_bdd_set : ∀ x : E,
      BddAbove ((fun p : (E →L[ℝ] F) × E ↦ ‖p.1 p.2‖) '' (𝒯 ×ˢ Set.Icc (-|x|) |x|)) :=
    fun x ↦ ⟨K * ‖x‖, by rintro _ ⟨⟨S, y⟩, ⟨hS, hy⟩, rfl⟩; exact hpt hS hy⟩
  have hρ_sub : ∀ x₁ x₂ : E, ρ (x₁ + x₂) ≤ ρ x₁ + ρ x₂ := fun x₁ x₂ ↦
    csSup_le ((hprod_ne _).image _) <| by
      rintro _ ⟨⟨S, y⟩, ⟨hS, hy⟩, rfl⟩
      obtain ⟨hy₁_Icc, habs_rem⟩ := abs_sub_inf_sup_neg (abs_nonneg x₁) y
      let y₁ : E := (y ⊓ |x₁|) ⊔ (-|x₁|); let y₂ : E := y - y₁
      have hy_abs : |y| ≤ |x₁| + |x₂| := (sup_le hy.2 (neg_le.mp hy.1)).trans (abs_add_le x₁ x₂)
      have hy₂_abs : |y₂| ≤ |x₂| := by
        dsimp [y₂]; rw [habs_rem]; exact sup_le (sub_le_iff_le_add'.mpr hy_abs) (abs_nonneg x₂)
      have hy₂_Icc : y₂ ∈ Set.Icc (-|x₂|) |x₂| :=
        ⟨neg_le.mp ((neg_le_abs y₂).trans hy₂_abs), (le_abs_self y₂).trans hy₂_abs⟩
      have hsplit : S y = S y₁ + S y₂ := by rw [← map_add]; congr 1; dsimp [y₂]; abel
      exact (hsplit ▸ norm_add_le (S y₁) (S y₂)).trans (add_le_add
        (le_csSup (hρ_bdd_set x₁) ⟨(S, y₁), ⟨hS, hy₁_Icc⟩, rfl⟩)
        (le_csSup (hρ_bdd_set x₂) ⟨(S, y₂), ⟨hS, hy₂_Icc⟩, rfl⟩))
  have hρ_mono : ∀ x₁ x₂ : E, |x₁| ≤ |x₂| → ρ x₁ ≤ ρ x₂ := fun x₁ x₂ h12 ↦
    csSup_le ((hprod_ne _).image _) <| by
      rintro _ ⟨⟨S, y⟩, ⟨hS, hy⟩, rfl⟩
      exact le_csSup (hρ_bdd_set x₂)
        ⟨(S, y), ⟨hS, ⟨(neg_le_neg h12).trans hy.1, hy.2.trans h12⟩⟩, rfl⟩
  have hρ_norm : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ρ x ≤ C * ‖x‖ :=
    ⟨K, hK0, fun x ↦ csSup_le ((hprod_ne _).image _) <| by
      rintro _ ⟨⟨S, y⟩, ⟨hS, hy⟩, rfl⟩; exact hpt hS hy⟩
  have hρ_disj : ∀ d : ℕ → E, (∀ n, d n ∈ solidHull (Metric.closedBall (0 : E) 1)) →
      IsDisjointSeq d → Tendsto (fun n ↦ ρ (d n)) atTop (𝓝 0) := fun d hd hdisj ↦ by
    have hρ0 : ∀ n, 0 ≤ ρ (d n) := fun n ↦ by
      obtain ⟨S₀, hS₀⟩ := h𝒯ne
      exact (norm_nonneg (S₀ 0)).trans (le_csSup (hρ_bdd_set (d n))
        ⟨(S₀, 0), ⟨hS₀, neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩, rfl⟩)
    rw [Metric.tendsto_nhds]; intro δ hδ
    by_contra hnot; rw [Filter.not_eventually] at hnot
    obtain ⟨sub, hsub_mono, hsub_ge⟩ := extraction_of_frequently_atTop hnot
    have hex_pair : ∀ k, ∃ S ∈ 𝒯, ∃ y ∈ Set.Icc (-|d (sub k)|) |d (sub k)|,
        δ / 2 ≤ ‖S y‖ := fun k ↦ by
      have hk := hsub_ge k; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ0 (sub k)), not_lt] at hk
      obtain ⟨_, ⟨⟨S, y⟩, ⟨hS, hy⟩, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup ((hprod_ne _).image _)
        (lt_of_lt_of_le (half_lt_self hδ) hk)
      exact ⟨S, hS, y, hy, hy_gt.le⟩
    choose S_k hS_k y_k hy_k hge_k using hex_pair
    have hy_disj : IsDisjointSeq y_k := fun i j hij ↦ le_antisymm
      ((inf_le_inf (sup_le (hy_k i).2 (neg_le.mp (hy_k i).1))
        (sup_le (hy_k j).2 (neg_le.mp (hy_k j).1))).trans_eq (hdisj (hsub_mono.injective.ne hij)))
      (le_inf (abs_nonneg _) (abs_nonneg _))
    have hy_bdd : Bornology.IsBounded (range y_k) := isBounded_iff_forall_norm_le.mpr ⟨1, by
      rintro _ ⟨k, rfl⟩; obtain ⟨a, ha, hda⟩ := hd (sub k)
      exact (HasSolidNorm.solid ((sup_le (hy_k k).2 (neg_le.mp (hy_k k).1)).trans hda)).trans
        (mem_closedBall_zero_iff.mp ha)⟩
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hMwc hy_disj hy_bdd (δ / 4) (by positivity))
    linarith [hge_k K₁, hK₁ K₁ le_rfl (S_k K₁) (hS_k K₁)]
  intro ε hε
  obtain ⟨r, x_fin, _, happrox⟩ := exists_le_solidSeminorm_sub_posPart isBounded_closedBall
    hρ_sub hρ_mono hρ_norm hρ_disj (half_pos hε)
  let u : E := (4 : ℝ) ^ r • ∑ j : Fin r, |x_fin j|
  have hu0 : 0 ≤ u := smul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  obtain ⟨⟨a, ha_low⟩, ⟨b, hb_up⟩⟩ := hOB (-u) u
  let v : F := |a| ⊔ |b|; refine ⟨v, (abs_nonneg a).trans le_sup_left, ?_⟩
  rintro _ ⟨_, ⟨S, rfl⟩, _, ⟨hS, rfl⟩, x, hx_ball, rfl⟩
  obtain ⟨hx_u_Icc, hx_rem⟩ := abs_sub_inf_sup_neg hu0 x
  let x_u : E := (x ⊓ u) ⊔ (-u)
  have hmem_union : S x_u ∈ ⋃ T ∈ 𝒯, (T : E → F) '' Set.Icc (-u) u :=
    mem_iUnion₂.mpr ⟨S, hS, ⟨x_u, hx_u_Icc, rfl⟩⟩
  have hSx_u : S x_u ∈ Set.Icc (-v) v :=
    ⟨((neg_le_neg le_sup_left).trans (neg_le.mp (neg_le_abs a))).trans (ha_low hmem_union),
      (hb_up hmem_union).trans ((le_abs_self b).trans le_sup_right)⟩
  have habs_eq : |x - x_u| = |(|x| - u)⁺| := by rw [hx_rem, abs_of_nonneg (posPart_nonneg _)]
  have hrem_mem : x - x_u ∈ Set.Icc (-|(|x| - u)⁺|) |(|x| - u)⁺| :=
    ⟨neg_le.mp ((neg_le_abs (x - x_u)).trans_eq habs_eq),
      (le_abs_self (x - x_u)).trans_eq habs_eq⟩
  have hrem_norm : ‖S (x - x_u)‖ ≤ ε :=
    ((le_csSup (hρ_bdd_set ((|x| - u)⁺)) ⟨(S, x - x_u), ⟨hS, hrem_mem⟩, rfl⟩).trans
      (happrox x hx_ball)).trans (half_le_self hε.le)
  exact ⟨S x_u, hSx_u, S (x - x_u), mem_closedBall_zero_iff.mpr hrem_norm,
    show S x_u + S (x - x_u) = S x by rw [← map_add, add_sub_cancel]⟩

end CollectiveSemiCompact

/-! ### 4. Characterizations of `aLwc` and `l-Lwc` Operators (`thm:blo-du-alwc-llwc`) -/

section WeakAndLimitedToLwc

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
  [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]

/-- **Sequential characterization of `aLwc` operators** (`thm:blo-du-alwc-llwc`(i)):
`T : X →L[ℝ] F` is almost L-weakly compact if and only if `range T ⊆ orderContinuousPart F` and
`f_n (T x_n) → 0` for every weakly null sequence `(x_n)` in `X` and every disjoint norm-bounded
sequence `(f_n)` in `OrderedDual F`. -/
theorem isAlmostLWeaklyCompactOperator_iff_weakNull_disjoint {T : X →L[ℝ] F} :
    T.IsAlmostLWeaklyCompactOperator ↔ (∀ x : X, T x ∈ orderContinuousPart F) ∧
      ∀ (x : ℕ → X) (f : ℕ → OrderedDual F),
        Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 0) →
        IsDisjointSeq f → Bornology.IsBounded (range f) →
        Tendsto (fun n ↦ ofOrderedDual (f n) (T (x n))) atTop (𝓝 0) := by
  refine ⟨fun hT ↦ ⟨fun x ↦ ?_, fun x f hx_wn hf_disj hf_bdd ↦ ?_⟩, fun ⟨hrange, hseq⟩ W hW ↦ ?_⟩
  · have hW : IsCompact (closure (toWeakSpace ℝ X '' ({x} : Set X))) := by
      rw [image_singleton, closure_singleton]; exact isCompact_singleton
    exact (hT hW).subset_orderContinuousPart ⟨x, rfl, rfl⟩
  · let W : Set X := insert 0 (range x)
    have hW_cpt : IsCompact (toWeakSpace ℝ X '' W) := by
      rw [image_insert_eq, ← range_comp]
      have hx0 : Tendsto (toWeakSpace ℝ X ∘ x) atTop (𝓝 (toWeakSpace ℝ X 0)) := by
        change Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (0 : WeakSpace ℝ X)); exact hx_wn
      exact hx0.isCompact_insert_range
    have hTW_lwc : IsLWeaklyCompactSet (T '' W) := hT (by rwa [hW_cpt.isClosed.closure_eq])
    have hunif := (isLWeaklyCompactSet_iff_forall_disjoint_orderedDual hTW_lwc.1).mp hTW_lwc
      f hf_disj hf_bdd
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hunif (ε / 2) (half_pos hε)] with n hn; rw [Real.dist_eq, sub_zero]
    exact (hn (T (x n)) ⟨x n, mem_insert_of_mem _ (mem_range_self n), rfl⟩).trans_lt
      (half_lt_self hε)
  · have hW_bdd : Bornology.IsBounded W := hW.isBounded_toWeakSpace_preimage.subset
      ((subset_preimage_image (toWeakSpace ℝ X) W).trans (preimage_mono subset_closure))
    rw [isLWeaklyCompactSet_iff_forall_disjoint_orderedDual
      (T.lipschitzWith.isBounded_image hW_bdd)]
    intro f hf_disj hf_bdd ε hε
    by_contra hnot; rw [Filter.not_eventually] at hnot
    obtain ⟨sub, hsub_mono, hsub_bad⟩ := extraction_of_frequently_atTop hnot
    have hex_w : ∀ k, ∃ w ∈ W, ε < |ofOrderedDual (f (sub k)) (T w)| := fun k ↦ by
      have hk := hsub_bad k; push Not at hk
      obtain ⟨_, ⟨w, hwW, rfl⟩, hgt⟩ := hk; exact ⟨w, hwW, hgt⟩
    choose w hwW hw_gt using hex_w
    obtain ⟨w₀, φ, hφ_mono, hφ_lim⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hW hwW
    let f' : ℕ → OrderedDual F := fun j ↦ f (sub (φ j))
    have hf'_disj : IsDisjointSeq f' := fun i j hij ↦
      hf_disj (hsub_mono.injective.ne (hφ_mono.injective.ne hij))
    have hf'_bdd : Bornology.IsBounded (range f') :=
      hf_bdd.subset (range_subset_iff.mpr fun _ ↦ mem_range_self _)
    have hwn_diff : Tendsto (fun j ↦ toWeakSpace ℝ X (w (φ j) - w₀)) atTop (𝓝 0) := by
      simpa [map_sub, sub_self] using hφ_lim.sub (tendsto_const_nhds (x := toWeakSpace ℝ X w₀))
    have hlim_sum : Tendsto (fun j ↦ ofOrderedDual (f' j) (T (w (φ j)))) atTop (𝓝 0) := by
      simpa [map_sub, sub_add_cancel] using
        (hseq (fun j ↦ w (φ j) - w₀) f' hwn_diff hf'_disj hf'_bdd).add
          (tendsto_apply_zero_of_mem_orderContinuousPart hf'_disj hf'_bdd (hrange w₀))
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim_sum) ε hε)
    have hlt := hJ₀ J₀ le_rfl; rw [Real.dist_eq, sub_zero] at hlt; linarith [hw_gt (φ J₀)]

private lemma mem_orderContinuousPart_of_forall_disjoint_dualMap_weakStarNull {T : X →L[ℝ] F}
    (hws : ∀ f : ℕ → OrderedDual F, IsDisjointSeq f → Bornology.IsBounded (range f) →
      IsWeakStarNullSeq (fun n ↦ dualMap T (f n))) (x : X) :
    T x ∈ orderContinuousPart F := by
  rw [mem_orderContinuousPart_iff_disjoint_tendsto_zero]; intro d hd hd_disj
  choose g₀ hg₀_norm hg₀_eval using fun n ↦ exists_dual_vector'' ℝ (d n)
  let g : ℕ → OrderedDual F := fun n ↦ |toOrderedDual (g₀ n)|
  have hg_dn : ∀ n, ‖d n‖ ≤ ofOrderedDual (g n) (d n) := fun n ↦
    (by simpa using hg₀_eval n : g₀ n (d n) = ‖d n‖).symm.trans_le
      (le_abs_self (toOrderedDual (g₀ n)) (d n) (hd n).1)
  choose p hp0 hp_le_g hp_id hp_van hp_lim using fun n ↦
    exists_carrierFunctional (g n) (abs_nonneg _) (hd n).1
  have hp_norm : ∀ n, ‖p n‖ ≤ 1 := fun n ↦
    (norm_le_norm_of_nonneg_of_le (hp0 n) (hp_le_g n)).trans
      ((norm_abs_eq_norm _).trans_le (hg₀_norm n))
  have hp_disj : IsDisjointSeq p := fun i j hij ↦ by
    change |p i| ⊓ |p j| = 0; rw [abs_of_nonneg (hp0 i), abs_of_nonneg (hp0 j)]
    have hd_ij : d i ⊓ d j = 0 := by
      simpa only [abs_of_nonneg (hd i).1, abs_of_nonneg (hd j).1] using hd_disj hij
    exact carrierFunctional_disjoint (φ₂ := g j) (hp0 i) (hp0 j) (hd i).1 (hd j).1 hd_ij
      (hp_lim i) (hp_van j)
  have hp_dn : ∀ n, ‖d n‖ ≤ ofOrderedDual (p n) |T x| := fun n ↦
    (hg_dn n).trans ((hp_id n) ▸ monotone_of_nonneg_orderedDual (hp0 n) (hd n).2)
  choose q hq0 hq_le_p hq_pos hq_van _ using fun n ↦
    exists_carrierFunctional (p n) (hp0 n) (posPart_nonneg (T x))
  let h : ℕ → OrderedDual F := fun n ↦ (2 : ℝ) • q n - p n
  have hh_abs_le : ∀ n, |h n| ≤ p n := fun n ↦ sup_le
    (by dsimp [h]; rw [two_smul, add_sub_assoc]
        exact (add_le_of_nonpos_right (sub_nonpos.mpr (hq_le_p n))).trans (hq_le_p n))
    (by dsimp [h]; rw [neg_sub]; exact sub_le_self (p n) (smul_nonneg (by positivity) (hq0 n)))
  have hh_disj : IsDisjointSeq h := hp_disj.mono_abs fun n ↦
    (hh_abs_le n).trans_eq (abs_of_nonneg (hp0 n)).symm
  have hh_bdd : Bornology.IsBounded (range h) := isBounded_iff_forall_norm_le.mpr ⟨1, by
    rintro _ ⟨n, rfl⟩
    exact (HasSolidNorm.solid ((hh_abs_le n).trans (le_abs_self _))).trans (hp_norm n)⟩
  have hh_eval : ∀ n, ofOrderedDual (h n) (T x) = ofOrderedDual (p n) |T x| := fun n ↦ by
    have hq_neg : ofOrderedDual (q n) (T x)⁻ = 0 := hq_van n (negPart_nonneg (T x))
      (inf_comm (T x)⁺ (T x)⁻ ▸ _root_.posPart_inf_negPart_eq_zero (T x))
    dsimp [h]; conv_lhs => rw [← posPart_sub_negPart (T x)]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hq_pos n, hq_neg,
      mul_zero, zero_sub, sub_neg_eq_add]
    have hsum : ofOrderedDual (p n) (T x)⁺ + ofOrderedDual (p n) (T x)⁻ =
        ofOrderedDual (p n) |T x| := by rw [← map_add, posPart_add_negPart]
    linarith
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hp_dn n).trans_eq (hh_eval n).symm)
    (hws h hh_disj hh_bdd x)

/-- **Threefold characterization of `l-Lwc` operators** (`thm:blo-du-alwc-llwc`(ii)). -/
theorem tfae_isLimitedlyLWeaklyCompactOperator [CompleteSpace X] (T : X →L[ℝ] F) :
    List.TFAE
      [T.IsLimitedlyLWeaklyCompactOperator,
       ∀ f : ℕ → OrderedDual F, IsDisjointSeq f → Bornology.IsBounded (range f) →
         IsWeakStarNullSeq (fun n ↦ dualMap T (f n)),
       (∀ x : X, T x ∈ orderContinuousPart F) ∧
         ∀ (x : ℕ → X) (f : ℕ → OrderedDual F),
           IsLimitedSet (range x) → IsDisjointSeq f → Bornology.IsBounded (range f) →
           Tendsto (fun n ↦ ofOrderedDual (f n) (T (x n))) atTop (𝓝 0)] := by
  tfae_have 1 → 2 := fun hT f hf_disj hf_bdd x ↦
    tendsto_apply_zero_of_mem_orderContinuousPart hf_disj hf_bdd
      ((hT (isCompact_singleton (x := x)).isLimitedSet).subset_orderContinuousPart ⟨x, rfl, rfl⟩)
  tfae_have 2 → 3 := fun hws ↦ ⟨mem_orderContinuousPart_of_forall_disjoint_dualMap_weakStarNull hws,
    fun x f hx_lim hf_disj hf_bdd ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [hx_lim.2 (fun n ↦ ofOrderedDual (dualMap T (f n))) (hws f hf_disj hf_bdd)
        (ε / 2) (half_pos hε)] with n hn
      rw [Real.dist_eq, sub_zero]; exact (hn (x n) (mem_range_self n)).trans_lt (half_lt_self hε)⟩
  tfae_have 3 → 1 := fun ⟨_, hseq⟩ A hA ↦ by
    rw [isLWeaklyCompactSet_iff_forall_disjoint_orderedDual (T.lipschitzWith.isBounded_image hA.1)]
    intro f hf_disj hf_bdd ε hε
    by_contra hnot; rw [Filter.not_eventually] at hnot
    obtain ⟨sub, hsub_mono, hsub_bad⟩ := extraction_of_frequently_atTop hnot
    have hex_a : ∀ k, ∃ a ∈ A, ε < |ofOrderedDual (f (sub k)) (T a)| := fun k ↦ by
      have hk := hsub_bad k; push Not at hk
      obtain ⟨_, ⟨a, haA, rfl⟩, hgt⟩ := hk; exact ⟨a, haA, hgt⟩
    choose a haA ha_gt using hex_a
    have ha_lim : IsLimitedSet (range a) := ⟨hA.1.subset (range_subset_iff.mpr haA),
      fun g hg δ hδ ↦ (hA.2 g hg δ hδ).mono fun _ hn z hz ↦ by
        obtain ⟨k, rfl⟩ := hz; exact hn (a k) (haA k)⟩
    let f' : ℕ → OrderedDual F := fun k ↦ f (sub k)
    have hf'_disj : IsDisjointSeq f' := fun i j hij ↦ hf_disj (hsub_mono.injective.ne hij)
    have hf'_bdd : Bornology.IsBounded (range f') :=
      hf_bdd.subset (range_subset_iff.mpr fun _ ↦ mem_range_self _)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp (hseq a f' ha_lim hf'_disj hf'_bdd)) ε hε)
    have hlt := hK₀ K₀ le_rfl; rw [Real.dist_eq, sub_zero] at hlt; linarith [ha_gt K₀]
  tfae_finish

theorem isLimitedlyLWeaklyCompactOperator_iff_dualMap_weakStarNull [CompleteSpace X]
    {T : X →L[ℝ] F} : T.IsLimitedlyLWeaklyCompactOperator ↔
      ∀ f : ℕ → OrderedDual F, IsDisjointSeq f → Bornology.IsBounded (range f) →
        IsWeakStarNullSeq (fun n ↦ dualMap T (f n)) :=
  (tfae_isLimitedlyLWeaklyCompactOperator T).out 1 2

theorem isLimitedlyLWeaklyCompactOperator_iff_range_isLimitedSet [CompleteSpace X] {T : X →L[ℝ] F} :
    T.IsLimitedlyLWeaklyCompactOperator ↔ (∀ x : X, T x ∈ orderContinuousPart F) ∧
      ∀ (x : ℕ → X) (f : ℕ → OrderedDual F), IsLimitedSet (range x) → IsDisjointSeq f →
        Bornology.IsBounded (range f) →
          Tendsto (fun n ↦ ofOrderedDual (f n) (T (x n))) atTop (𝓝 0) :=
  (tfae_isLimitedlyLWeaklyCompactOperator T).out 1 3

/-- Every almost L-weakly compact operator is limitedly L-weakly compact
(`aLwc(X, F) ⊆ l-Lwc(X, F)`, `thm:blo-du-alwc-llwc`(ii)). -/
theorem IsAlmostLWeaklyCompactOperator.isLimitedlyLWeaklyCompactOperator [CompleteSpace X]
    {T : X →L[ℝ] F} (hT : T.IsAlmostLWeaklyCompactOperator) :
    T.IsLimitedlyLWeaklyCompactOperator := by
  have hrange := (isAlmostLWeaklyCompactOperator_iff_weakNull_disjoint.mp hT).1
  exact isLimitedlyLWeaklyCompactOperator_iff_dualMap_weakStarNull.mpr fun f hf_disj hf_bdd x ↦
    tendsto_apply_zero_of_mem_orderContinuousPart hf_disj hf_bdd (hrange x)

end WeakAndLimitedToLwc
/-! ### 5. Positive Domination and Dual AM–AL–KB Consequences -/
section PositiveDomination
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

omit [PosSMulMono ℝ E] [HasSolidNorm E] [PosSMulMono ℝ F] [HasSolidNorm F] in
private lemma abs_apply_le_of_nonneg_op (S : E →L[ℝ] F) (hS0 : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x)
    (x : E) : |S x| ≤ S |x| := by
  have hm : Monotone S := fun a b hab ↦ by
    have := hS0 (sub_nonneg.mpr hab); rwa [map_sub, sub_nonneg] at this
  exact sup_le (hm (le_abs_self x)) (map_neg S x ▸ hm (neg_le_abs x))

omit [PosSMulMono ℝ E] [PosSMulMono ℝ F] in
/-- Positive domination of L-weakly compact operators (`0 ≤ S ≤ T` and `T ∈ Lwc` implies
`S ∈ Lwc`). -/
theorem IsLWeaklyCompactOperator.of_nonneg_le {S T : E →L[ℝ] F}
    (hS0 : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x) (hST : ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x)
    (hT : T.IsLWeaklyCompactOperator) : S.IsLWeaklyCompactOperator := by
  refine (isLWeaklyCompactSet_solidHull_iff.mpr hT).subset ?_; rintro _ ⟨x, hx, rfl⟩
  have hx_abs : |x| ∈ Metric.closedBall (0 : E) 1 :=
    mem_closedBall_zero_iff.mpr ((norm_abs_eq_norm x).trans_le (mem_closedBall_zero_iff.mp hx))
  exact ⟨T |x|, ⟨|x|, hx_abs, rfl⟩,
    ((abs_apply_le_of_nonneg_op S hS0 x).trans (hST (abs_nonneg x))).trans (le_abs_self _)⟩

omit [PosSMulMono ℝ E] [PosSMulMono ℝ F] in
/-- Positive domination of M-weakly compact operators (`0 ≤ S ≤ T` and `T ∈ Mwc` implies
`S ∈ Mwc`). -/
theorem IsMWeaklyCompactOperator.of_nonneg_le {S T : E →L[ℝ] F}
    (hS0 : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x) (hST : ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x)
    (hT : T.IsMWeaklyCompactOperator) : S.IsMWeaklyCompactOperator := by
  rw [isMWeaklyCompactOperator_iff] at hT ⊢; intro x hx_disj hx_bdd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  have hx_abs_bdd : Bornology.IsBounded (range fun n ↦ |x n|) :=
    isBounded_iff_forall_norm_le.mpr ⟨C, by
      rintro _ ⟨n, rfl⟩; exact (norm_abs_eq_norm _).trans_le (hC _ (mem_range_self n))⟩
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ HasSolidNorm.solid
    (((abs_apply_le_of_nonneg_op S hS0 (x n)).trans (hST (abs_nonneg _))).trans (le_abs_self _)))
    (hT hx_disj.abs hx_abs_bdd)

omit [PosSMulMono ℝ E] [PosSMulMono ℝ F] in
/-- Positive domination of semi-compact operators (`0 ≤ S ≤ T` and `T` semi-compact implies `S`
semi-compact). -/
theorem IsSemiCompactOperator.of_nonneg_le {S T : E →L[ℝ] F}
    (hS0 : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x) (hST : ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x)
    (hT : T.IsSemiCompactOperator) : S.IsSemiCompactOperator := by
  rw [isSemiCompactOperator_iff, isAlmostOrderBoundedSet_iff_norm_sub_posPart] at hT ⊢
  intro ε hε; obtain ⟨u, hu0, huT⟩ := hT ε hε; refine ⟨u, hu0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx_abs : |x| ∈ Metric.closedBall (0 : E) 1 :=
    mem_closedBall_zero_iff.mpr ((norm_abs_eq_norm x).trans_le (mem_closedBall_zero_iff.mp hx))
  have hle_pos : (|S x| - u)⁺ ≤ (|T (|x|)| - u)⁺ := sup_le
    ((sub_le_sub_right (((abs_apply_le_of_nonneg_op S hS0 x).trans (hST (abs_nonneg x))).trans
      (le_abs_self _)) u).trans (le_posPart _)) (posPart_nonneg _)
  exact (norm_le_norm_of_nonneg_of_le (posPart_nonneg _) hle_pos).trans
    (huT (T (|x|)) ⟨|x|, hx_abs, rfl⟩)

/-- Positive domination of operators with order-continuous operator norm. -/
theorem HasOrderContinuousOpNorm.of_nonneg_le [CompleteSpace E] [HasOrderContinuousNorm F]
    [CompleteSpace F] {S T : E →L[ℝ] F}
    (hS0 : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x) (hST : ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x)
    (hT : T.HasOrderContinuousOpNorm) : S.HasOrderContinuousOpNorm := by
  obtain ⟨M, hMod, _⟩ := id hT
  have hSM : ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ M x := fun x hx ↦ (hST hx).trans (hMod.2.1 hx)
  obtain ⟨hML, hMM⟩ := (hasOrderContinuousOpNorm_iff_modulusOfRegular
    hMod.isRegularOperator).mp hT
  rw [modulusOfRegular_eq_of_isOperatorModulus _ hMod] at hML hMM
  exact (hasOrderContinuousOpNorm_iff_of_nonneg hS0).mpr
    ⟨hML.of_nonneg_le hS0 hSM, hMM.of_nonneg_le hS0 hSM⟩

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] in
/-- The adjoint `OrderedDual.dualMap T` of any regular operator `T : E →L[ℝ] F` is regular. -/
theorem IsRegularOperator.isRegularOperator_dualMap {T : E →L[ℝ] F} (hT : T.IsRegularOperator) :
    (dualMap T).IsRegularOperator := by
  obtain ⟨T₁, T₂, hT₁, hT₂, rfl⟩ := hT
  exact ⟨dualMap T₁, dualMap T₂, fun _ hψ ↦ isPositiveLinearMap_dualMap_of_isPositive hT₁ hψ,
    fun _ hψ ↦ isPositiveLinearMap_dualMap_of_isPositive hT₂ hψ, by ext ψ x; simp⟩

/-- Modulus domination in the ordered dual: `|dualMap T ψ| ≤ dualMap M |ψ|` whenever
`IsOperatorModulus T M`. -/
theorem IsOperatorModulus.abs_dualMap_le {T M : E →L[ℝ] F} (hMod : IsOperatorModulus T M)
    (ψ : OrderedDual F) : |dualMap T ψ| ≤ dualMap M |ψ| :=
  sup_le (fun _ hx ↦ ((le_abs_self _).trans (abs_apply_le_apply_abs ψ (T _))).trans
      (monotone_of_nonneg_orderedDual (abs_nonneg ψ) ((hMod.abs_apply_le _).trans_eq
        (congrArg M (abs_of_nonneg hx)))))
    (fun _ hx ↦ ((neg_le_abs (ofOrderedDual ψ (T _))).trans (abs_apply_le_apply_abs ψ (T _))).trans
      (monotone_of_nonneg_orderedDual (abs_nonneg ψ) ((hMod.abs_apply_le _).trans_eq
        (congrArg M (abs_of_nonneg hx)))))
end PositiveDomination
end ContinuousLinearMap

/-! #### Dual AM–AL–KB Consequences and Dual Chen–Wickstead -/
section DualAMALKB
namespace BanachLattice
/-- Every complete normed lattice with an AL-norm (`HasALNorm E`) is a KB-space. -/
theorem isKBSpace_of_hasALNorm {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] [HasALNorm E] [CompleteSpace E] : IsKBSpace E := by
  refine isKBSpace_of_forall_monotone_norm_bdd fun x hx_mono hx0 hbdd ↦ ?_
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hL_val := tendsto_atTop_ciSup
    (fun m n hmn ↦ norm_le_norm_of_nonneg_of_le (hx0 m) (hx_mono hmn))
    ⟨C, by rintro _ ⟨n, rfl⟩; exact hC _ (mem_range_self n)⟩
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hL_val) (ε / 2) (half_pos hε))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hdiff : ∀ {a b : ℕ}, a ≤ b → ‖x b - x a‖ = ‖x b‖ - ‖x a‖ := fun {a b} hab ↦ by
    have hadd := HasALNorm.norm_add_eq_add (hx0 a) (sub_nonneg.mpr (hx_mono hab))
    rw [add_sub_cancel] at hadd; linarith
  have hm_dist := hN m hm; have hn_dist := hN n hn; rw [Real.dist_eq] at hm_dist hn_dist
  rcases le_total m n with hmn | hnm
  · rw [dist_comm, dist_eq_norm, hdiff hmn]; linarith [abs_lt.mp hm_dist, abs_lt.mp hn_dist]
  · rw [dist_eq_norm, hdiff hnm]; linarith [abs_lt.mp hm_dist, abs_lt.mp hn_dist]
end BanachLattice

namespace OrderedDual
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
/-- Kakutani AM-to-AL duality on `OrderedDual E`: the ordered dual of an AM-space carries an
AL-norm. -/
theorem hasALNorm_of_hasAMNorm [HasAMNorm E] : HasALNorm (OrderedDual E) where
  norm_add_eq_add φ ψ hφ hψ := StrongDual.norm_add_eq_add_of_hasAMNorm (ofOrderedDual φ)
    (ofOrderedDual ψ) (fun _ hx ↦ nonneg_iff.mp hφ _ hx) (fun _ hx ↦ nonneg_iff.mp hψ _ hx)

/-- Kakutani AL-to-AM duality on `OrderedDual E`: the ordered dual of an AL-space carries an
AM-norm. -/
theorem hasAMNorm_of_hasALNorm [HasALNorm E] : HasAMNorm (OrderedDual E) where
  norm_sup_eq_max φ ψ hφ hψ := by
    rw [sup_eq_rieszKantorovichSup hφ hψ, norm_toOrderedDual]
    exact StrongDual.norm_rieszKantorovichSup_eq_max_of_hasALNorm (ofOrderedDual φ)
      (ofOrderedDual ψ) (fun _ hx ↦ nonneg_iff.mp hφ _ hx) (fun _ hx ↦ nonneg_iff.mp hψ _ hx)

/-- The ordered dual of any AM-space is a KB-space. -/
theorem isKBSpace_of_hasAMNorm [HasAMNorm E] : IsKBSpace (OrderedDual E) := by
  have : HasALNorm (OrderedDual E) := hasALNorm_of_hasAMNorm
  exact BanachLattice.isKBSpace_of_hasALNorm

/-- The ordered dual of any AM-space has order-continuous norm. -/
theorem hasOrderContinuousNorm_of_hasAMNorm [HasAMNorm E] :
    HasOrderContinuousNorm (OrderedDual E) :=
  (isKBSpace_of_hasAMNorm (E := E)).hasOrderContinuousNorm
end OrderedDual

namespace IsCompactOperator
open BanachLattice OrderedDual ContinuousLinearMap
/-- Every compact operator into a Banach lattice `F` with order-continuous norm is L-weakly
compact. -/
theorem isLWeaklyCompactOperator_of_hasOrderContinuousNorm
    {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    [HasOrderContinuousNorm F] [CompleteSpace F] {T : X →L[ℝ] F} (hT : IsCompactOperator T) :
    T.IsLWeaklyCompactOperator := by
  rw [← isAlmostLimitedOperator_iff_isLWeaklyCompactOperator, isAlmostLimitedOperator_iff]
  exact ((hT.isCompact_closure_image_of_bounded isBounded_closedBall).isLimitedSet.subset
    subset_closure).isAlmostLimitedSet
end IsCompactOperator

namespace ContinuousLinearMap
open BanachLattice OrderedDual
section DualChenWicksteadAndCompact
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
  [HasOrderContinuousNorm (OrderedDual E)] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
/-- **Dual Chen–Wickstead regularity theorem**: if `F` is an AM-space and `OrderedDual E` has
order-continuous norm, then every M-weakly compact operator `S : E →L[ℝ] F` has a regular adjoint
`OrderedDual.dualMap S` whose Riesz–Kantorovich modulus is L-weakly compact and has operator norm
`‖S‖`. -/
theorem IsMWeaklyCompactOperator.exists_modulus_dualMap_of_hasAMNorm [HasAMNorm F]
    {S : E →L[ℝ] F} (hS : S.IsMWeaklyCompactOperator) :
    (dualMap S).IsRegularOperator ∧ ∃ M : OrderedDual F →L[ℝ] OrderedDual E,
      IsOperatorModulus (dualMap S) M ∧ ‖M‖ = ‖S‖ ∧ M.IsLWeaklyCompactOperator := by
  have : HasALNorm (OrderedDual F) := OrderedDual.hasALNorm_of_hasAMNorm
  obtain ⟨hreg, M, hMod, hnorm, hMlwc⟩ :=
    exists_modulus_norm_eq_isLWeaklyCompactOperator_of_hasALNorm hS.isLWeaklyCompactOperator_dualMap
  exact ⟨hreg, M, hMod, hnorm.trans (OrderedDual.norm_dualMap S), hMlwc⟩

theorem IsMWeaklyCompactOperator.isRegularOperator_dualMap_of_hasAMNorm [HasAMNorm F]
    {S : E →L[ℝ] F} (hS : S.IsMWeaklyCompactOperator) : (dualMap S).IsRegularOperator :=
  (hS.exists_modulus_dualMap_of_hasAMNorm).1
end DualChenWicksteadAndCompact
end ContinuousLinearMap

namespace IsCompactOperator
open BanachLattice OrderedDual ContinuousLinearMap
section DualChenWicksteadAndCompact
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
  [HasOrderContinuousNorm (OrderedDual E)] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
/-- Every compact operator from a Banach lattice `E` whose dual `OrderedDual E` has
order-continuous norm into a Banach space `Y` is M-weakly compact. -/
theorem isMWeaklyCompactOperator_of_hasOrderContinuousNorm_dual
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : E →L[ℝ] Y} (hT : IsCompactOperator T) : T.IsMWeaklyCompactOperator :=
  isMWeaklyCompactOperator_iff_isLWeaklyCompactOperator_dualMap.mpr
    ((isCompactOperator_dualMap_iff.mpr hT).isLWeaklyCompactOperator_of_hasOrderContinuousNorm)

/-- Any positive operator `S` dominated by a compact operator `T` between Banach lattices with
`HasOrderContinuousNorm (OrderedDual E)` and `HasOrderContinuousNorm F` has order-continuous
operator norm (`HasOrderContinuousOpNorm S`). -/
theorem hasOrderContinuousOpNorm_of_nonneg_le
    [HasOrderContinuousNorm F] [CompleteSpace F] {S T : E →L[ℝ] F}
    (hS0 : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x) (hST : ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x)
    (hT : IsCompactOperator T) : S.HasOrderContinuousOpNorm :=
  (hasOrderContinuousOpNorm_iff_of_nonneg hS0).mpr
    ⟨hT.isLWeaklyCompactOperator_of_hasOrderContinuousNorm.of_nonneg_le hS0 hST,
      hT.isMWeaklyCompactOperator_of_hasOrderContinuousNorm_dual.of_nonneg_le hS0 hST⟩
end DualChenWicksteadAndCompact
end IsCompactOperator
end DualAMALKB
end DualNormAndAdjoint
end
