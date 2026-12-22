/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.LocallyCompactGroupLie.SolvableRadical
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.AlgebraicTopology.FundamentalGroup.TopologicalMonoid
public import TauCeti.AlgebraicTopology.UniversalCover.Group

import PaperLib.Dynamics.TopologicalAnosovRigidity.DeckRank
import PaperLib.Topology.TopologicalGroup.CartanSecondHomotopy
import PaperLib.Topology.TopologicalGroup.MalcevIwasawaStructure
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Path
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.SerreFibration.Exact
import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

/-! # Malcev--Iwasawa Structure Theory, Fundamental Group Exactness, and Maximal-Compact Dimension

This module develops the induced homomorphism on fundamental groups of topological groups at the
identity, proves under standard Lean axioms unconditional base cases, sharpness counterexamples,
free-rank additivity, nilpotent compact centrality, and the Serre fibration exactness of
`π₁(H, 1) → π₁(G, 1) → π₁(G ⧸ H, 1)` at `π₁(G, 1)` and `π₁(G ⧸ H, 1)` for closed normal Lie
quotients, deduces Iwasawa's closed real subgroup theorem, the Lie-group Malcev--Iwasawa
extension, Euclidean decomposition, and conjugacy theorems, the Hilgert--Neeb maximal-compact
quotient image theorem, and Cartan's vanishing theorem `π₂(G, 1) = 0` from
`PaperLib.TopologicalGroup.malcev_iwasawa_connected_locallyCompact` and
`PaperLib.Topology.TopologicalGroup.CartanSecondHomotopy`, states the remaining atomic published
structure pillar of Knapp, and derives maximal-compact subgroup intersection, finite generation
and injectivity of `π₁`, maximal-compact dimension additivity, and the identity
`maxCompactDim G = CommGroup.freeRank (FundamentalGroup G 1)` for connected solvable Lie groups.

## Main declarations

* `TopologicalGroup.fundamentalGroupHom`, `TopologicalGroup.fundamentalGroupMulEquiv`,
  `TopologicalGroup.not_exists_closed_real_multiplicative_int`,
  `TopologicalGroup.exists_conjugate_maxCompact_of_compactSpace`,
  `TopologicalGroup.freeRank_eq_add_of_shortExact`,
  `TopologicalGroup.le_center_of_isCompact_of_isNilpotent`,
  `TopologicalGroup.surjective_and_exact_fundamentalGroup_normal_quotient`.
* `TopologicalGroup.iwasawa_noncompact_connected_exists_closed_real`,
  `TopologicalGroup.malcev_iwasawa_exists_maxCompact_prod_euclidean`,
  `TopologicalGroup.malcev_iwasawa_conjugate_maxCompact`,
  `TopologicalGroup.hilgert_neeb_maxCompact_map_quotient`,
  `TopologicalGroup.cartan_subsingleton_secondHomotopyGroup` (derived from
  `PaperLib.TopologicalGroup.malcev_iwasawa_connected_locallyCompact` and
  `PaperLib.Topology.TopologicalGroup.CartanSecondHomotopy`).
* `TopologicalGroup.knapp_iwasawa_semisimple_finite_center`.
* `TopologicalGroup.malcev_iwasawa_exists_conjugate_maxCompact`,
  `TopologicalGroup.maxCompact_subgroupOf_normal`,
  `TopologicalGroup.hilgert_neeb_maxCompact_connected_normal_quotient`,
  `TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient`,
  `TopologicalGroup.maxCompactDim_eq_add_quotient`,
  `TopologicalGroup.freeRank_fundamentalGroup_eq_add_quotient`,
  `TopologicalGroup.maxCompactDim_eq_freeRank_fundamentalGroup_of_isSolvable`,
  `TopologicalGroup.maxCompactDim_eq_zero_of_simplyConnected_isSolvable`,
  `TopologicalGroup.isCentral_of_isCompact_of_isNilpotent`.

## References

* Takashi Satomi, *Inequality on the optimal constant of Young's convolution inequality for
  locally compact groups and their closed subgroups*, arXiv:2302.01084 (2023) (CC BY 4.0). -/

public section

open Bundle CategoryTheory Filter Function Set TopologicalSpace Topology Topology.Homotopy
open scoped commutatorElement ContDiff Manifold TensorProduct Topology Topology.Homotopy

universe u

namespace TopologicalGroup

/-! ### 1. Induced homomorphism on `FundamentalGroup · 1` under standard Lean axioms -/

/-- The group homomorphism `π₁(G, 1) →* π₁(H, 1)` induced by a continuous group homomorphism. -/
noncomputable def fundamentalGroupHom {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (f : G →* H) (hf : Continuous f) :
    FundamentalGroup G 1 →* FundamentalGroup H 1 :=
  FundamentalGroup.mapOfEq ⟨f, hf⟩ f.map_one
/-- Definitional equation for `TopologicalGroup.fundamentalGroupHom`. -/
theorem fundamentalGroupHom_def {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (f : G →* H) (hf : Continuous f) :
    fundamentalGroupHom f hf = FundamentalGroup.mapOfEq ⟨f, hf⟩ f.map_one := by
  unfold fundamentalGroupHom; rfl
/-- Evaluation formula for `TopologicalGroup.fundamentalGroupHom`. -/
@[simp, grind =] theorem fundamentalGroupHom_apply {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (f : G →* H) (hf : Continuous f) (p : FundamentalGroup G 1) :
    fundamentalGroupHom f hf p = FundamentalGroup.mapOfEq ⟨f, hf⟩ f.map_one p := by
  unfold fundamentalGroupHom; rfl
/-- The identity homomorphism induces the identity on `FundamentalGroup G 1`. -/
@[simp] theorem fundamentalGroupHom_id (G : Type*) [Group G] [TopologicalSpace G] :
    fundamentalGroupHom (MonoidHom.id G) continuous_id = MonoidHom.id (FundamentalGroup G 1) :=
  MonoidHom.ext fun p ↦ (FundamentalGroup.mapOfEq_congr rfl _ rfl p).trans
    (FundamentalGroup.mapOfEq_id rfl p)
/-- Functoriality of `TopologicalGroup.fundamentalGroupHom` under composition. -/
theorem fundamentalGroupHom_comp {G H K : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] [Group K] [TopologicalSpace K] (g : H →* K) (hg : Continuous g)
    (f : G →* H) (hf : Continuous f) :
    (fundamentalGroupHom g hg).comp (fundamentalGroupHom f hf) =
      fundamentalGroupHom (g.comp f) (hg.comp hf) :=
  MonoidHom.ext fun p ↦ by
    simp only [MonoidHom.comp_apply, fundamentalGroupHom_apply, FundamentalGroup.mapOfEq_comp]
    exact FundamentalGroup.mapOfEq_congr rfl _ _ p
/-- Group isomorphism `π₁(G, 1) ≃* π₁(H, 1)` induced by `e : G ≃ₜ* H`. -/
noncomputable def fundamentalGroupMulEquiv {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (e : G ≃ₜ* H) : FundamentalGroup G 1 ≃* FundamentalGroup H 1 :=
  FundamentalGroup.homeomorphMulEquivOfEq e.toHomeomorph (map_one e)
/-- Evaluation formula for `TopologicalGroup.fundamentalGroupMulEquiv`. -/
@[simp] theorem fundamentalGroupMulEquiv_apply {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) (p : FundamentalGroup G 1) :
    fundamentalGroupMulEquiv e p =
      fundamentalGroupHom e.toMulEquiv.toMonoidHom e.continuous p := by
  unfold fundamentalGroupMulEquiv fundamentalGroupHom
  rw [FundamentalGroup.homeomorphMulEquivOfEq_apply]
  exact FundamentalGroup.mapOfEq_congr rfl _ _ p

/-! ### 2. Unmarked base cases, sharpness, free-rank additivity, nilpotent centrality, and Serre
fibration `π₁` exactness -/

/-- **Sharpness of connectedness in Iwasawa's closed-`ℝ` subgroup theorem**: discrete
`Multiplicative ℤ` is noncompact yet has no subgroup isomorphic to `Multiplicative ℝ`. -/
theorem not_exists_closed_real_multiplicative_int :
    ¬ CompactSpace (Multiplicative ℤ) ∧
      ¬ ∃ H : Subgroup (Multiplicative ℤ), Nonempty (H ≃ₜ* Multiplicative ℝ) := by
  refine ⟨fun hc ↦ ?_, fun ⟨H, ⟨e⟩⟩ ↦ ?_⟩
  · have _ : Finite (Multiplicative ℤ) := finite_univ_iff.mp hc.isCompact_univ.finite_of_discrete
    exact not_finite (Multiplicative ℤ)
  · have _ : DiscreteTopology (Multiplicative ℝ) :=
      discreteTopology_iff_isOpen_singleton_one.mpr (by
        have heq : ({(1 : Multiplicative ℝ)} : Set (Multiplicative ℝ)) = e '' {(1 : H)} := by
          ext y; simp
        rw [heq]; exact e.toHomeomorph.isOpenMap _ (isOpen_discrete _))
    have h0 := lieDim_of_discreteTopology (G := Multiplicative ℝ)
    have h1 := lieDim_multiplicative_real; omega

/-- **Compact base case of the Malcev--Iwasawa theorem** under standard Lean axioms. -/
theorem exists_conjugate_maxCompact_of_compactSpace (G : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] [ConnectedSpace G] :
    (∃ K : Subgroup G, K.IsMaximalCompact) ∧
    (∀ K : Subgroup G, K.IsMaximalCompact → ConnectedSpace K) ∧
    (∀ K₁ K₂ : Subgroup G, K₁.IsMaximalCompact → K₂.IsMaximalCompact →
      ∃ g : G, K₂ = K₁.map (MulAut.conj g).toMonoidHom) := by
  refine ⟨⟨⊤, Subgroup.isMaximalCompact_top_of_compactSpace⟩, fun K hK ↦ ?_,
    fun K₁ K₂ h₁ h₂ ↦ ⟨1, ?_⟩⟩
  · obtain rfl := Subgroup.isMaximalCompact_iff_eq_top_of_compactSpace.mp hK
    exact (Homeomorph.Set.univ G).symm.surjective.connectedSpace
      (Homeomorph.Set.univ G).symm.continuous
  · obtain rfl := Subgroup.isMaximalCompact_iff_eq_top_of_compactSpace.mp h₁
    obtain rfl := Subgroup.isMaximalCompact_iff_eq_top_of_compactSpace.mp h₂; ext x; simp

private theorem finite_and_finrank_rat_tensor_eq_freeRank (G : Type*) [CommGroup G] [Group.FG G] :
    Module.Finite ℚ (ℚ ⊗[ℤ] Additive G) ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] Additive G) = CommGroup.freeRank G := by
  classical
  let T := CommGroup.torsion G; let Q := G ⧸ T
  have _ : Group.FG Q := Group.fg_of_surjective (QuotientGroup.mk'_surjective T)
  have _ : Module.Finite ℤ (Additive Q) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Additive Q)
  have hrank_le : Group.rank Q ≤ n := by
    let S : Finset Q := Finset.univ.image fun i : Fin n ↦ Additive.toMul (b i)
    have htop : Subgroup.closure (S : Set Q) = ⊤ := top_unique fun q _ ↦ by
      change Additive.ofMul q ∈ (Subgroup.closure (S : Set Q)).toAddSubgroup
      rw [← b.sum_repr (Additive.ofMul q)]; refine sum_mem fun i _ ↦ zsmul_mem ?_ _
      change Additive.toMul (b i) ∈ Subgroup.closure (S : Set Q)
      exact Subgroup.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    exact (Group.rank_le htop).trans (Finset.card_image_le.trans (by simp))
  have hle_rank : n ≤ Group.rank Q := by
    obtain ⟨S, hScard, hScl⟩ := Group.rank_spec (G := Q)
    let f : Additive Q →ₗ[ℤ] (Fin n → ℚ) :=
      { toFun := fun x i ↦ (b.repr x i : ℚ), map_add' := fun x y ↦ funext fun i ↦ by simp,
        map_smul' := fun r x ↦ funext fun i ↦ by simp }
    let Sq : Finset (Fin n → ℚ) := S.image fun q ↦ f (Additive.ofMul q)
    let W : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Sq : Set (Fin n → ℚ))
    let H : Subgroup Q :=
      { carrier := { q : Q | f (Additive.ofMul q) ∈ W }, one_mem' := by simp [W],
        mul_mem' := fun hx hy ↦ by change f _ ∈ W; rw [ofMul_mul, map_add]; exact add_mem hx hy,
        inv_mem' := fun hx ↦ by change f _ ∈ W; rw [ofMul_inv, map_neg]; exact neg_mem hx }
    have hH_top : H = ⊤ := top_unique (hScl ▸ (Subgroup.closure_le H).mpr fun q hq ↦
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq)))
    have hspan : W = ⊤ := top_unique fun v _ ↦ by
      have hv : v = ∑ i : Fin n, v i • f (b i) := by
        ext j; simp [f, Module.Basis.repr_self, Finsupp.single_apply]
      rw [hv]; refine sum_mem fun i _ ↦ Submodule.smul_mem _ _ ?_
      have hmem : Additive.toMul (b i) ∈ H := hH_top ▸ Subgroup.mem_top _
      exact hmem
    have hcard : n ≤ Sq.card := by
      have h1 := finrank_span_le_card (R := ℚ) (Sq : Set (Fin n → ℚ))
      rw [show Submodule.span ℚ (Sq : Set (Fin n → ℚ)) = W from rfl, hspan, finrank_top,
        Module.finrank_pi, Fintype.card_fin, Finset.toFinset_coe] at h1; exact h1
    exact hcard.trans (Finset.card_image_le.trans hScard.le)
  have hrank_Q : CommGroup.freeRank G = n :=
    (CommGroup.freeRank_def G).trans (le_antisymm hrank_le hle_rank)
  let πZ : Additive G →ₗ[ℤ] Additive Q := (QuotientGroup.mk' T).toAdditive.toIntLinearMap
  let ιZ : Additive T →ₗ[ℤ] Additive G := T.subtype.toAdditive.toIntLinearMap
  have hex : Function.Exact ιZ πZ := fun x ↦ by
    change QuotientGroup.mk' T (Additive.toMul x) = 1 ↔ x ∈ Set.range ιZ
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact ⟨fun hx ↦ ⟨Additive.ofMul ⟨Additive.toMul x, hx⟩, rfl⟩,
      fun ⟨y, hy⟩ ↦ hy ▸ (Additive.toMul y).property⟩
  have hsurj_l : Function.Surjective (πZ.lTensor ℚ) :=
    LinearMap.lTensor_surjective ℚ (QuotientGroup.mk'_surjective T)
  have hex_l : Function.Exact (ιZ.lTensor ℚ) (πZ.lTensor ℚ) :=
    lTensor_exact ℚ hex (QuotientGroup.mk'_surjective T)
  have hsub_T : Subsingleton (ℚ ⊗[ℤ] Additive T) := ⟨fun u v ↦ by
    have hz : ∀ w : ℚ ⊗[ℤ] Additive T, w = 0 := fun w ↦
      TensorProduct.inductionOn (motive := fun z ↦ z = 0) w (fun q t ↦ by
        obtain ⟨m, hm_pos, htm⟩ := isOfFinOrder_iff_pow_eq_one.mp
          ((CommGroup.mem_torsion (G := G) (Additive.toMul t).val).mp (Additive.toMul t).property)
        have hmt : (m : ℤ) • t = 0 := by
          rw [natCast_zsmul]
          exact Additive.toMul.injective (by rw [toMul_nsmul, toMul_zero]; exact Subtype.ext htm)
        have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        have hq : q = (m : ℤ) • (q / m) := by
          rw [zsmul_eq_mul]; push_cast; exact (mul_div_cancel₀ q hm0).symm
        rw [hq, TensorProduct.smul_tmul, hmt, TensorProduct.tmul_zero])
        fun _ _ hx hy ↦ by rw [hx, hy, add_zero]
    rw [hz u, hz v]⟩
  have hinj_l : Function.Injective (πZ.lTensor ℚ) :=
    LinearMap.ker_eq_bot.mp (le_bot_iff.mp fun x hx ↦ by
      obtain ⟨y, rfl⟩ := (hex_l x).mp hx; rw [Subsingleton.elim y 0, map_zero]; rfl)
  let πQ : (ℚ ⊗[ℤ] Additive G) →ₗ[ℚ] (ℚ ⊗[ℤ] Additive Q) := LinearMap.baseChange ℚ πZ
  have hπQ_bij : Function.Bijective πQ := by
    change Function.Bijective ⇑(LinearMap.baseChange ℚ πZ)
    rw [LinearMap.baseChange_eq_lTensor]; exact ⟨hinj_l, hsurj_l⟩
  let eQ : (ℚ ⊗[ℤ] Additive G) ≃ₗ[ℚ] (ℚ ⊗[ℤ] Additive Q) := LinearEquiv.ofBijective πQ hπQ_bij
  let bQ : Module.Basis (Fin n) ℚ (ℚ ⊗[ℤ] Additive G) := (b.baseChange ℚ).map eQ.symm
  exact ⟨Module.Finite.of_basis bQ,
    by rw [Module.finrank_eq_card_basis bQ, Fintype.card_fin, hrank_Q]⟩

/-- **Additivity of `CommGroup.freeRank` on short exact sequences** of finitely generated
commutative groups, proved under standard Lean axioms. -/
theorem freeRank_eq_add_of_shortExact {A B C : Type*} [CommGroup A] [Group.FG A] [CommGroup B]
    [Group.FG B] [CommGroup C] [Group.FG C] (f : A →* B) (g : B →* C) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : f.range = g.ker) :
    CommGroup.freeRank B = CommGroup.freeRank A + CommGroup.freeRank C := by
  let fZ : Additive A →ₗ[ℤ] Additive B := f.toAdditive.toIntLinearMap
  let gZ : Additive B →ₗ[ℤ] Additive C := g.toAdditive.toIntLinearMap
  have hexZ : Function.Exact fZ gZ := fun x ↦ by
    change g (Additive.toMul x) = 1 ↔ ∃ a : Additive A, f (Additive.toMul a) = Additive.toMul x
    rw [← MonoidHom.mem_ker, ← hex]; rfl
  obtain ⟨hfinB, hdimB⟩ := finite_and_finrank_rat_tensor_eq_freeRank B
  have _ := hfinB
  have _ : Module.Flat ℤ ℚ := IsLocalization.flat (R := ℤ) (p := nonZeroDivisors ℤ) ℚ
  let fQ : (ℚ ⊗[ℤ] Additive A) →ₗ[ℚ] (ℚ ⊗[ℤ] Additive B) := LinearMap.baseChange ℚ fZ
  let gQ : (ℚ ⊗[ℤ] Additive B) →ₗ[ℚ] (ℚ ⊗[ℤ] Additive C) := LinearMap.baseChange ℚ gZ
  have hinj : Function.Injective fQ := by
    change Function.Injective ⇑(LinearMap.baseChange ℚ fZ)
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap fZ hf
  have hsurj : Function.Surjective gQ := by
    change Function.Surjective ⇑(LinearMap.baseChange ℚ gZ)
    rw [LinearMap.baseChange_eq_lTensor]; exact LinearMap.lTensor_surjective ℚ hg
  have hexl : Function.Exact fQ gQ := by
    change Function.Exact ⇑(LinearMap.baseChange ℚ fZ) ⇑(LinearMap.baseChange ℚ gZ)
    rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
    exact lTensor_exact ℚ hexZ hg
  have hker : LinearMap.ker gQ = LinearMap.range fQ := by ext x; exact hexl x
  have hrng_C : Module.finrank ℚ (LinearMap.range gQ) = Module.finrank ℚ (ℚ ⊗[ℤ] Additive C) :=
    (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hsurj)).finrank_eq
  have hrng_A : Module.finrank ℚ (LinearMap.range fQ) = Module.finrank ℚ (ℚ ⊗[ℤ] Additive A) :=
    (LinearEquiv.ofInjective fQ hinj).symm.finrank_eq
  have hadd := LinearMap.finrank_range_add_finrank_ker gQ
  rw [hker, hrng_C, hrng_A, hdimB, (finite_and_finrank_rat_tensor_eq_freeRank A).2,
    (finite_and_finrank_rat_tensor_eq_freeRank C).2] at hadd; omega

private theorem le_center_of_isCompact_of_nilpotencyClass :
    ∀ (c : ℕ) {G : Type*} [Group G] [TopologicalSpace G], IsFiniteDimRealLieGroup G →
      ∀ [ConnectedSpace G] [Group.IsNilpotent G], Group.nilpotencyClass G ≤ c →
      ∀ {K : Subgroup G}, IsCompact (K : Set G) → K ≤ Subgroup.center G
  | 0, G, _, _, _, _, _, hc, _, _ => by
      have _ : IsMulCommutative G := Group.IsNilpotent.nilpotencyClass_le_one_iff.mp (by omega)
      exact fun k _ ↦ Subgroup.mem_center_iff.mpr fun g ↦ mul_comm' g k
  | c + 1, G, _, _, hG, _, _, hc, K, hK => by
      by_cases hc1 : Group.nilpotencyClass G ≤ 1
      · have _ : IsMulCommutative G := Group.IsNilpotent.nilpotencyClass_le_one_iff.mp hc1
        exact fun k _ ↦ Subgroup.mem_center_iff.mpr fun g ↦ mul_comm' g k
      · let Z := Subgroup.center G
        obtain ⟨csG, hLieG⟩ := hG.exists_hasSmoothRealLieStructure_lieDim
        let _ := csG; have _ : T2Space G := hG.1; let d := lieDim G
        have _ : LieGroup (𝓡 d) ∞ G := (hasSmoothRealLieStructure_iff d G csG).mp hLieG
        have _ : IsTopologicalGroup G := hLieG.isTopologicalGroup
        have hZ_closed : IsClosed (Z : Set G) := by
          have heq : (Z : Set G) = ⋂ g : G, { x : G | g * x = x * g } := by
            ext x; simp [Z, Subgroup.mem_center_iff]
          rw [heq]; exact isClosed_iInter fun g ↦
            isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
        have hQ_lie := IsFiniteDimRealLieGroup.quotient_normal hG Z hZ_closed
        let qHom := QuotientGroup.mk' Z
        have _ : ConnectedSpace (G ⧸ Z) :=
          (QuotientGroup.mk'_surjective Z).connectedSpace continuous_quotient_mk'
        have hcQ : Group.nilpotencyClass (G ⧸ Z) ≤ c := by
          rw [Group.nilpotencyClass_quotient_center]; omega
        have hK_map : K.map qHom ≤ Subgroup.center (G ⧸ Z) :=
          le_center_of_isCompact_of_nilpotencyClass c hQ_lie hcQ
            (by rw [Subgroup.coe_map]; exact hK.image continuous_quotient_mk')
        have hcomm_Z : ∀ k ∈ K, ∀ g : G, ⁅k, g⁆ ∈ Z := fun k hk g ↦ by
          have h1 : qHom ⁅k, g⁆ = 1 := by
            rw [map_commutatorElement]; exact commutatorElement_eq_one_iff_mul_comm.mpr
              (Subgroup.mem_center_iff.mp (hK_map ⟨k, hk, rfl⟩) (qHom g)).symm
          rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1
        let 𝔤 := LeftInvariantDerivation (𝓡 d) G
        have _ : FiniteDimensional ℝ 𝔤 := finiteDimensional_leftInvariantDerivation
          (ContMDiffMul.isInteriorPoint (I := 𝓡 d) (n := ∞) (by simp) (1 : G))
        intro k hk; rw [TauCeti.Lie.mem_center_iff_forall_Ad_apply_eq_self (I := 𝓡 d)]; intro X
        let Y : 𝔤 := TauCeti.Lie.Ad (I := 𝓡 d) k X - X
        have hY_Z : ∀ t : ℝ, lieExp (I := 𝓡 d) (t • Y) ∈ Z := fun t ↦ by
          have heq : t • Y = t • (TauCeti.Lie.Ad (I := 𝓡 d) k X + -X) := by
            change t • (TauCeti.Lie.Ad (I := 𝓡 d) k X - X) = _; rw [sub_eq_add_neg]
          rw [heq]; refine hZ_closed.mem_of_tendsto (tendsto_lieExp_smul_mul_lieExp_smul_pow
            (I := 𝓡 d) (G := G) (TauCeti.Lie.Ad (I := 𝓡 d) k X) (-X) t) ?_
          filter_upwards with n; refine Z.pow_mem ?_ n
          have hconj : lieExp (I := 𝓡 d) ((t / n) • TauCeti.Lie.Ad (I := 𝓡 d) k X) =
              k * lieExp (I := 𝓡 d) ((t / n) • X) * k⁻¹ := by
            rw [← map_smul, TauCeti.Lie.conj_lieExp (I := 𝓡 d) k ((t / n) • X)]
          rw [hconj, smul_neg, lieExp_neg]; exact hcomm_Z k hk _
        have hAdY : TauCeti.Lie.Ad (I := 𝓡 d) k Y = Y :=
          TauCeti.Lie.Ad_apply_eq_self_of_forall_commute (I := 𝓡 d) fun t ↦
            Subgroup.mem_center_iff.mp (hY_Z t) k
        have hpow : ∀ m : ℕ, TauCeti.Lie.Ad (I := 𝓡 d) (k ^ m) X = X + (m : ℝ) • Y := fun m ↦ by
          induction m with
          | zero =>
              rw [pow_zero, map_one, LieEquiv.one_eq_refl, LieEquiv.refl_apply, Nat.cast_zero,
                zero_smul, add_zero]
          | succ m ih =>
              rw [pow_succ', map_mul, LieEquiv.mul_eq_trans, LieEquiv.trans_apply, ih, map_add,
                map_smul, hAdY]
              have hX : TauCeti.Lie.Ad (I := 𝓡 d) k X = X + Y := (add_sub_cancel X _).symm
              rw [hX, Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
        let fX : G → 𝔤 := fun g ↦ TauCeti.Lie.continuousAdjointRepresentation (I := 𝓡 d) g X
        have hfX_cont : Continuous fX :=
          ((TauCeti.Lie.contMDiff_continuousAdjointRepresentation
            (I := 𝓡 d) (G := G)).continuous).clm_apply continuous_const
        obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : 𝔤)).mp
          (hK.image hfX_cont).isBounded
        have hY0 : Y = 0 := by
          by_contra hYne
          have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hYne
          obtain ⟨m, hm⟩ := exists_nat_gt ((R + ‖X‖) / ‖Y‖)
          have hmem : fX (k ^ m) ∈ fX '' (K : Set G) := ⟨k ^ m, K.pow_mem hk m, rfl⟩
          have hfm : fX (k ^ m) = X + (m : ℝ) • Y := by
            change TauCeti.Lie.continuousAdjointRepresentation (I := 𝓡 d) (k ^ m) X = _
            rw [TauCeti.Lie.continuousAdjointRepresentation_apply, hpow m]
          have hle : ‖X + (m : ℝ) • Y‖ ≤ R := by
            have h1 := hR hmem; rw [Metric.mem_closedBall, dist_zero_right, hfm] at h1; exact h1
          have htri : (m : ℝ) * ‖Y‖ ≤ R + ‖X‖ := by
            calc (m : ℝ) * ‖Y‖ = ‖(m : ℝ) • Y‖ := by rw [norm_smul, Real.norm_natCast]
              _ = ‖(X + (m : ℝ) • Y) - X‖ := by rw [add_sub_cancel_left]
              _ ≤ ‖X + (m : ℝ) • Y‖ + ‖X‖ := norm_sub_le _ _
              _ ≤ R + ‖X‖ := add_le_add hle le_rfl
          linarith [(div_lt_iff₀ hYpos).mp hm]
        exact sub_eq_zero.mp hY0

/-- **Centrality of compact subgroups in connected nilpotent Lie groups** under standard Lean
axioms. -/
theorem le_center_of_isCompact_of_isNilpotent {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G] [Group.IsNilpotent G] {K : Subgroup G}
    (hK : IsCompact (K : Set G)) : K ≤ Subgroup.center G :=
  le_center_of_isCompact_of_nilpotencyClass (Group.nilpotencyClass G) hG le_rfl hK

private theorem serreFibration_quotient_mk {G : Type u} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G)) :
    TauCeti.TopCat.serreFibrations
      (TopCat.ofHom (⟨QuotientGroup.mk' H, continuous_quotient_mk'⟩ : C(G, G ⧸ H))) := by
  classical
  have _ : IsTopologicalGroup G := hG.2.choose_spec.choose_spec.isTopologicalGroup
  obtain ⟨V, h1V, hV_open, s, hs_cont, _, hs_sec⟩ :=
    exists_continuous_localSection_quotient hG H hH
  let p : TopCat.of G ⟶ TopCat.of (G ⧸ H) :=
    TopCat.ofHom ⟨QuotientGroup.mk' H, continuous_quotient_mk'⟩
  refine TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization (F := H) (p := p) fun b ↦ ?_
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective b
  let B : Set (G ⧸ H) := { y : G ⧸ H | b⁻¹ * y ∈ V }
  have hB_open : IsOpen B := hV_open.preimage (continuous_const.mul continuous_id)
  have hb_mem : b ∈ B := by change b⁻¹ * b ∈ V; rwa [inv_mul_cancel]
  let sec : B → G := fun y ↦ g₀ * s ⟨b⁻¹ * y.val, y.property⟩
  have hsec_cont : Continuous sec :=
    continuous_const.mul (hs_cont.comp ((continuous_const.mul continuous_subtypeVal).subtype_mk _))
  have hsec_proj : ∀ y : B, QuotientGroup.mk' H (sec y) = y.val := fun y ↦ by
    change QuotientGroup.mk' H (g₀ * s ⟨b⁻¹ * y.val, y.property⟩) = y.val
    rw [map_mul, hs_sec]; change (g₀ : G ⧸ H) * (b⁻¹ * y.val) = y.val
    rw [hg₀, mul_inv_cancel_left]
  have hmemH : ∀ (x : G) (hx : QuotientGroup.mk' H x ∈ B),
      (sec ⟨QuotientGroup.mk' H x, hx⟩)⁻¹ * x ∈ H := fun x hx ↦ by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    change (QuotientGroup.mk' H (sec ⟨QuotientGroup.mk' H x, hx⟩))⁻¹ * QuotientGroup.mk' H x = 1
    rw [hsec_proj]; exact inv_mul_cancel _
  let toF : G → (G ⧸ H) × H := fun x ↦
    (QuotientGroup.mk' H x,
      if hx : QuotientGroup.mk' H x ∈ B then ⟨(sec ⟨QuotientGroup.mk' H x, hx⟩)⁻¹ * x, hmemH x hx⟩
      else 1)
  let invF : (G ⧸ H) × H → G := fun q ↦ if hq : q.1 ∈ B then sec ⟨q.1, hq⟩ * q.2.val else 1
  have hto_cont : ContinuousOn toF (QuotientGroup.mk' H ⁻¹' B) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Set.domRestrict (QuotientGroup.mk' H ⁻¹' B) toF = fun x ↦
        (QuotientGroup.mk' H x.val,
          ⟨(sec ⟨QuotientGroup.mk' H x.val, x.property⟩)⁻¹ * x.val, hmemH x.val x.property⟩) :=
      funext fun x ↦ Prod.ext rfl (dite_eq_left x.property)
    rw [heq]
    exact (continuous_quotient_mk'.comp continuous_subtypeVal).prodMk
      (((hsec_cont.comp ((continuous_quotient_mk'.comp continuous_subtypeVal).subtype_mk
        _)).inv.mul continuous_subtypeVal).subtype_mk _)
  have hinv_cont : ContinuousOn invF (B ×ˢ Set.univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Set.domRestrict (B ×ˢ Set.univ) invF =
        fun q ↦ sec ⟨q.val.1, q.property.1⟩ * q.val.2.val :=
      funext fun q ↦ dite_eq_left q.property.1
    rw [heq]
    exact (hsec_cont.comp ((continuous_fst.comp continuous_subtypeVal).subtype_mk _)).mul
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal))
  refine ⟨{
    toFun := toF
    invFun := invF
    source := QuotientGroup.mk' H ⁻¹' B
    target := B ×ˢ Set.univ
    baseSet := B
    open_source := hB_open.preimage continuous_quotient_mk'
    open_target := hB_open.prod isOpen_univ
    open_baseSet := hB_open
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ ↦ rfl
    map_source' := fun x hx ↦ ⟨hx, trivial⟩
    map_target' := fun q hq ↦ by
      change QuotientGroup.mk' H (invF q) ∈ B
      have hq1 : q.1 ∈ B := hq.1
      have hmk : QuotientGroup.mk' H q.2.val = 1 := (QuotientGroup.eq_one_iff _).mpr q.2.property
      simp only [invF, hq1, ↓reduceDIte, map_mul, hsec_proj, hmk, mul_one]
    left_inv' := fun x hx ↦ by
      have hx' : QuotientGroup.mk' H x ∈ B := hx
      change invF (toF x) = x
      dsimp only [toF, invF]
      rw [dite_eq_left hx', dite_eq_left hx', mul_inv_cancel_left]
    right_inv' := fun q hq ↦ by
      have hq1 : q.1 ∈ B := hq.1
      have hmk : QuotientGroup.mk' H q.2.val = 1 := (QuotientGroup.eq_one_iff _).mpr q.2.property
      have hprod : QuotientGroup.mk' H (sec ⟨q.1, hq1⟩ * q.2.val) = q.1 := by
        rw [map_mul, hsec_proj, hmk, mul_one]
      have hprodB : QuotientGroup.mk' H (sec ⟨q.1, hq1⟩ * q.2.val) ∈ B := by rwa [hprod]
      have hinv_eq : invF q = sec ⟨q.1, hq1⟩ * q.2.val := dite_eq_left hq1
      change toF (invF q) = q
      rw [hinv_eq]
      dsimp only [toF]
      apply Prod.ext
      · exact hprod
      · rw [dite_eq_left hprodB]
        apply Subtype.ext
        dsimp only
        have hsec_eq : sec ⟨QuotientGroup.mk' H (sec ⟨q.1, hq1⟩ * q.2.val), hprodB⟩ =
            sec ⟨q.1, hq1⟩ := congrArg sec (Subtype.ext hprod)
        rw [hsec_eq, inv_mul_cancel_left]
    continuousOn_toFun := hto_cont
    continuousOn_invFun := hinv_cont }, hb_mem⟩

/-- **Surjectivity and middle exactness of `π₁` on connected closed normal Lie quotients**, proved
under standard Lean axioms via the local slice Serre fibration `H → G → G ⧸ H`. -/
theorem surjective_and_exact_fundamentalGroup_normal_quotient {G : Type u} [Group G]
    [TopologicalSpace G] (hG : IsFiniteDimRealLieGroup G) (H : Subgroup G) [H.Normal]
    (hH : IsClosed (H : Set G)) [ConnectedSpace H] :
    Function.Surjective (fundamentalGroupHom (QuotientGroup.mk' H) continuous_quotient_mk') ∧
      (fundamentalGroupHom H.subtype continuous_subtypeVal).range =
        (fundamentalGroupHom (QuotientGroup.mk' H) continuous_quotient_mk').ker := by
  let qHom : G →* G ⧸ H := QuotientGroup.mk' H
  let p : TopCat.of G ⟶ TopCat.of (G ⧸ H) := TopCat.ofHom ⟨qHom, continuous_quotient_mk'⟩
  have hp : TauCeti.TopCat.serreFibrations p := serreFibration_quotient_mk hG H hH
  let e : p.fiber (1 : G ⧸ H) := ⟨1, map_one qHom⟩
  let φ : p.fiber (1 : G ⧸ H) ≃ₜ H :=
    Homeomorph.setCongr (Set.ext fun x ↦ by
      change p.hom x = (1 : G ⧸ H) ↔ x ∈ (H : Set G)
      change qHom x = 1 ↔ x ∈ H
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk'])
  have hφ : φ e = (1 : H) := rfl
  let i : C(H, G) := ⟨H.subtype, continuous_subtypeVal⟩
  have hi : ∀ y : H, i y = (φ.symm y).val := fun _ ↦ rfl
  have hi₀ : i 1 = e.val := rfl
  have hH_lie := hG.isClosed_subgroup hH
  obtain ⟨_, dH, csH, hLieH⟩ := hH_lie
  let _ := csH
  have _ : LieGroup (𝓡 dH) ∞ H := (hasSmoothRealLieStructure_iff dH H csH).mp hLieH
  have _ : LocallyPathConnectedSpace H :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin dH)) H
  have _ : PathConnectedSpace H := PathConnectedSpace.of_locallyPathConnectedSpace
  have hsub0 : Subsingleton (HomotopyGroup (Fin 0) H (1 : H)) :=
    (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (1 : H)).mp inferInstance
  let ePiG := HomotopyGroup.pi1EquivFundamentalGroup (X := G) (x := 1)
  let ePiH := HomotopyGroup.pi1EquivFundamentalGroup (X := H) (x := 1)
  let ePiQ := HomotopyGroup.pi1EquivFundamentalGroup (X := G ⧸ H) (x := 1)
  refine ⟨fun γ ↦ ?_, ?_⟩
  · let a1 : π_ 1 (G ⧸ H) 1 := ePiQ.symm γ
    let eqOpt : Option (Fin 0) ≃ Fin 1 := (finSuccEquiv 0).symm
    let a0 : HomotopyGroup (Option (Fin 0)) (G ⧸ H) 1 := (HomotopyGroup.congrEquiv eqOpt).symm a1
    have hmem : a0 ∈ Set.range (HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property)) :=
      (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundaryOfHomeomorph_eq
        (N := Fin 0) hp hφ).mpr (Subsingleton.elim _ _)
    obtain ⟨b0, hb0⟩ := hmem
    let b1 : π_ 1 G 1 := HomotopyGroup.congrEquiv eqOpt b0
    refine ⟨ePiG b1, ?_⟩
    change FundamentalGroup.mapOfEq p.hom (Set.mem_singleton_iff.1 e.property) (ePiG b1) = γ
    rw [← HomotopyGroup.pi1EquivFundamentalGroup_map]
    apply ePiQ.symm.injective
    change ePiQ.symm (ePiQ (HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property) b1)) =
        ePiQ.symm γ
    rw [ePiQ.symm_apply_apply]
    change HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property)
        (HomotopyGroup.congrEquiv eqOpt b0) = a1
    rw [HomotopyGroup.map_congrEquiv p.hom (Set.mem_singleton_iff.1 e.property) eqOpt b0, hb0]
    exact Equiv.apply_symm_apply _ a1
  · ext γ
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    let d1 : π_ 1 G 1 := ePiG.symm γ
    have hex := TauCeti.TopCat.mem_range_homotopyGroupMap_of_homeomorph_iff
      (N := Fin 1) hp hφ hi hi₀ (d := d1)
    have hrhs : (HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property) d1 =
        (⟦GenLoop.const⟧ : π_ 1 (G ⧸ H) 1)) ↔
        fundamentalGroupHom (QuotientGroup.mk' H) continuous_quotient_mk' γ = 1 := by
      rw [HomotopyGroup.mk_const_eq_one]
      change HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property) d1 = 1 ↔
        FundamentalGroup.mapOfEq p.hom (Set.mem_singleton_iff.1 e.property) γ = 1
      have hmap := HomotopyGroup.pi1EquivFundamentalGroup_map p.hom
        (Set.mem_singleton_iff.1 e.property) d1
      change ePiQ (HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.property) d1) =
        FundamentalGroup.mapOfEq p.hom (Set.mem_singleton_iff.1 e.property) (ePiG
            (ePiG.symm γ)) at hmap
      rw [ePiG.apply_symm_apply] at hmap
      have h1 : ePiQ (1 : π_ 1 (G ⧸ H) 1) = 1 := by
        rw [← HomotopyGroup.mk_const_eq_one]; rfl
      exact ⟨fun h ↦ by rw [← hmap, h, h1], fun h ↦ ePiQ.injective (by rw [hmap, h, h1])⟩
    rw [← hrhs, ← hex]
    refine ⟨fun ⟨δ, hδ⟩ ↦ ⟨ePiH.symm δ, ?_⟩, fun ⟨c1, hc1⟩ ↦ ⟨ePiH c1, ?_⟩⟩
    · apply ePiG.injective
      change ePiG (HomotopyGroup.map i hi₀ (ePiH.symm δ)) = ePiG (ePiG.symm γ)
      rw [HomotopyGroup.pi1EquivFundamentalGroup_map]
      change FundamentalGroup.mapOfEq i hi₀ (ePiH (ePiH.symm δ)) = ePiG (ePiG.symm γ)
      rw [ePiH.apply_symm_apply, ePiG.apply_symm_apply]
      exact hδ
    · change FundamentalGroup.mapOfEq i hi₀ (ePiH c1) = γ
      rw [← HomotopyGroup.pi1EquivFundamentalGroup_map, hc1]
      exact ePiG.apply_symm_apply γ

/-! ### 3. Consequences of the locally compact Malcev--Iwasawa theorem and remaining pillars -/

/-- **Iwasawa's Closed Real Subgroup Theorem**
(Iwasawa 1949, *On some types of topological groups*, Ann. of Math. (2) 50, 507--558, Theorem 13):
every noncompact connected locally compact Hausdorff topological group `G` contains a closed
subgroup isomorphic as a topological group to `Multiplicative ℝ`. -/
@[megatheorem_corollary]
theorem iwasawa_noncompact_connected_exists_closed_real
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [ConnectedSpace G]
    (hnc : ¬ CompactSpace G) :
    ∃ H : Subgroup G, IsClosed (H : Set G) ∧ Nonempty (H ≃ₜ* Multiplicative ℝ) := by
  obtain ⟨K, r, H, hK, hH, hPhi, _⟩ :=
    PaperLib.TopologicalGroup.malcev_iwasawa_connected_locallyCompact G
  cases r with
  | zero =>
    have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    exact False.elim (hnc hPhi.homeomorph.compactSpace)
  | succ r' =>
    refine ⟨H 0, ?_, hH 0⟩
    let S : Set (K × ((i : Fin (r' + 1)) → H i)) :=
      { p | p.1 = 1 ∧ ∀ j : Fin (r' + 1), j ≠ 0 → p.2 j = 1 }
    have hS_closed : IsClosed S := by
      have h1 : IsClosed { p : K × ((i : Fin (r' + 1)) → H i) | p.1 = 1 } :=
        isClosed_singleton.preimage continuous_fst
      have h2 : IsClosed { p : K × ((i : Fin (r' + 1)) → H i) |
          ∀ j : Fin (r' + 1), j ≠ 0 → p.2 j = 1 } := by
        have heq : { p : K × ((i : Fin (r' + 1)) → H i) |
            ∀ j : Fin (r' + 1), j ≠ 0 → p.2 j = 1 } =
            ⋂ j : { j : Fin (r' + 1) // j ≠ 0 },
              { p : K × ((i : Fin (r' + 1)) → H i) | p.2 j.val = 1 } := by ext p; simp
        rw [heq]
        exact isClosed_iInter fun j ↦
          isClosed_singleton.preimage ((continuous_apply j.val).comp continuous_snd)
      exact h1.inter h2
    have hImg : hPhi.homeomorph '' S = (H 0 : Set G) := by
      ext g; constructor
      · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
        change (p.1 : G) * (List.ofFn fun i : Fin (r' + 1) ↦ (p.2 i : G)).prod ∈ H 0
        rw [hp1, Subgroup.coe_one, one_mul, List.ofFn_succ, List.prod_cons]
        have htail : (List.ofFn fun i : Fin r' ↦ (p.2 i.succ : G)).prod = 1 := by
          refine List.prod_eq_one fun x hx ↦ ?_
          rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
          rw [hp2 i.succ (Fin.succ_ne_zero i)]; rfl
        rw [htail, mul_one]; exact (p.2 0).property
      · intro hg
        let q : (i : Fin (r' + 1)) → H i := fun i ↦ if hi : i = 0 then hi ▸ ⟨g, hg⟩ else 1
        refine ⟨(1, q), ⟨rfl, fun j hj ↦ by simp [q, hj]⟩, ?_⟩
        change (1 : G) * (List.ofFn fun i : Fin (r' + 1) ↦ (q i : G)).prod = g
        rw [one_mul, List.ofFn_succ, List.prod_cons]
        have hhead : (q 0 : G) = g := by simp [q]
        have htail : (List.ofFn fun i : Fin r' ↦ (q i.succ : G)).prod = 1 := by
          refine List.prod_eq_one fun x hx ↦ ?_
          rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; simp [q, Fin.succ_ne_zero i]
        rw [hhead, htail, mul_one]
    rw [← hImg]; exact hPhi.homeomorph.isClosedMap S hS_closed

/-- **Malcev--Iwasawa Maximal Compact Extension and Topological Decomposition Theorem**
(Malcev 1945, *Mat. Sb.* 16(58), 163--190; Iwasawa 1949, *Ann. of Math.* (2) 50, 507--558,
Theorem 6; Hilgert--Neeb 2012, *Structure and Geometry of Lie Groups*, Springer,
Theorem 14.1.3(i),(iv)): in a connected finite-dimensional real Lie group `G`, every compact
subgroup `C ≤ G` is contained in a maximal compact subgroup `K ≤ G` admitting a pointed
homeomorphism `K × EuclideanSpace ℝ (Fin (lieDim G - lieDim K)) ≃ₜ G` sending `(1, 0)` to `1`. -/
@[megatheorem_corollary]
theorem malcev_iwasawa_exists_maxCompact_prod_euclidean
    {G : Type u} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    {C : Subgroup G} (hC : IsCompact (C : Set G)) :
    ∃ K : Subgroup G, C ≤ K ∧ K.IsMaximalCompact ∧
      ∃ e : K × EuclideanSpace ℝ (Fin (lieDim G - lieDim K)) ≃ₜ G, e (1, 0) = 1 := by
  obtain ⟨K, hCK, hK, e, he⟩ :=
    PaperLib.TopologicalGroup.exists_maxCompact_prod_euclidean_fixing_subgroup hG hC
  exact ⟨K, hCK, hK, e, he 1⟩

/-- **Malcev--Iwasawa Maximal Compact Conjugacy Theorem**
(Malcev 1945, *Mat. Sb.* 16(58), 163--190; Iwasawa 1949, *Ann. of Math.* (2) 50, 507--558,
Theorem 6; Hilgert--Neeb 2012, *Structure and Geometry of Lie Groups*, Springer,
Theorem 14.1.3(ii)): any two maximal compact subgroups of a connected finite-dimensional real Lie
group `G` are conjugate in `G`. -/
@[megatheorem_corollary]
theorem malcev_iwasawa_conjugate_maxCompact
    {G : Type u} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    {K₁ K₂ : Subgroup G} (hK₁ : K₁.IsMaximalCompact) (hK₂ : K₂.IsMaximalCompact) :
    ∃ g : G, K₂ = K₁.map (MulAut.conj g).toMonoidHom := by
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : T2Space G := hG.t2Space
  have _ : LocallyCompactSpace G := hG.locallyCompactSpace
  obtain ⟨K, _, _, hK, _, _, hConj⟩ :=
    PaperLib.TopologicalGroup.malcev_iwasawa_connected_locallyCompact G
  obtain ⟨g₁, hg₁⟩ := hConj K₁ hK₁.isCompact
  obtain ⟨g₂, hg₂⟩ := hConj K₂ hK₂.isCompact
  have hconj_comp : ∀ g : G, IsCompact ((K.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) :=
    fun g ↦ by
      rw [Subgroup.coe_map]
      exact hK.isCompact.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hEq₁ : K₁ = K.map (MulAut.conj g₁).toMonoidHom :=
    (Subgroup.isMaximalCompact_iff.mp hK₁).2 _ (hconj_comp g₁) hg₁
  have hEq₂ : K₂ = K.map (MulAut.conj g₂).toMonoidHom :=
    (Subgroup.isMaximalCompact_iff.mp hK₂).2 _ (hconj_comp g₂) hg₂
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  rw [hEq₁, hEq₂, Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply, mul_assoc]

/-- **Global Iwasawa Decomposition for Connected Semisimple Lie Groups with Finite Center**
(Iwasawa 1949, *Ann. of Math.* (2) 50, 507--558; Knapp 2002, *Lie Groups Beyond an Introduction*,
2nd ed., Birkhäuser, Theorem 6.46 & Theorem 6.31(g)): if `G` is a connected finite-dimensional
real Lie group with `lieRadical G = ⊥` and finite center, then `G` admits a maximal compact
subgroup `K` and a closed simply connected solvable subgroup `S` such that `(k, s) ↦ k * s` is a
homeomorphism `K × S → G` and `lieDim G = lieDim K + lieDim S`. -/
megatheorem knapp_iwasawa_semisimple_finite_center
    (G : Type u) [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    (hss : lieRadical G = ⊥) (hZ : Finite (Subgroup.center G)) :
    ∃ K S : Subgroup G,
      IsClosed (S : Set G) ∧
      K.IsMaximalCompact ∧
      Group.IsSolvable S ∧
      SimplyConnectedSpace S ∧
      IsHomeomorph (fun p : K × S ↦ (p.1 : G) * (p.2 : G)) ∧
      lieDim G = lieDim K + lieDim S

/-- **Cartan's Vanishing of `π₂` of a Real Lie Group**
(É. Cartan 1936, *La topologie des espaces représentatifs des groupes de Lie*, Actualités Sci.
Ind. 358, Hermann, Paris; Hilgert--Neeb 2012, *Structure and Geometry of Lie Groups*, Springer,
Remark 11.1.17): for every finite-dimensional smooth real Lie group `G`, the second homotopy group
`π_ 2 G (1 : G)` is trivial. -/
@[megatheorem_corollary]
theorem cartan_subsingleton_secondHomotopyGroup
    (G : Type u) [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) :
    Subsingleton (π_ 2 G (1 : G)) := by
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have hG0 := hG.connectedComponentOfOne
  have _ : T2Space (Subgroup.connectedComponentOfOne G) := hG0.t2Space
  have _ : ConnectedSpace (Subgroup.connectedComponentOfOne G) :=
    isConnected_iff_connectedSpace.mp
      (by rw [Subgroup.coe_connectedComponentOfOne]; exact isConnected_connectedComponent)
  have hbot : IsCompact
      ((⊥ : Subgroup (Subgroup.connectedComponentOfOne G)) :
        Set (Subgroup.connectedComponentOfOne G)) := by
    rw [Subgroup.coe_bot]; exact isCompact_singleton
  obtain ⟨K, _, hK, e, _⟩ := malcev_iwasawa_exists_maxCompact_prod_euclidean hG0 hbot
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have _ : ConnectedSpace K :=
    (Prod.fst_surjective.comp e.symm.surjective).connectedSpace
      (continuous_fst.comp e.symm.continuous)
  exact
    PaperLib.TopologicalGroup.subsingleton_secondHomotopyGroup_of_homeomorph_compact_prod_euclidean
      G K (hG0.isClosed_subgroup hK.isCompact.isClosed) _ e

/-! ### 4. Derived maximal-compact and `π₁` structure, dimension additivity, and solvable groups -/

private def conjSubgroupContinuousMulEquiv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) (g : G) :
    K ≃ₜ* K.map (MulAut.conj g).toMonoidHom where
  toFun x := ⟨MulAut.conj g x.val, x.val, x.property, rfl⟩
  invFun y := ⟨(MulAut.conj g).symm y.val, by
    rcases y.property with ⟨x, hx, hxy⟩; rw [← hxy]
    exact ((MulAut.conj g).symm_apply_apply x).symm ▸ hx⟩
  left_inv _ := Subtype.ext ((MulAut.conj g).symm_apply_apply _)
  right_inv _ := Subtype.ext ((MulAut.conj g).apply_symm_apply _)
  map_mul' a b := Subtype.ext (map_mul (MulAut.conj g) a.val b.val)
  continuous_toFun := ((continuous_const.mul continuous_subtypeVal).mul
    continuous_const).subtype_mk _
  continuous_invFun := ((continuous_const.mul continuous_subtypeVal).mul
    continuous_const).subtype_mk _

/-- **Malcev--Iwasawa existence, connectedness, and conjugacy of maximal compact subgroups**,
derived from `malcev_iwasawa_exists_maxCompact_prod_euclidean` and
`malcev_iwasawa_conjugate_maxCompact`. -/
@[megatheorem_corollary]
theorem malcev_iwasawa_exists_conjugate_maxCompact
    (G : Type u) [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G] :
    (∃ K : Subgroup G, K.IsMaximalCompact) ∧
    (∀ K : Subgroup G, K.IsMaximalCompact → ConnectedSpace K) ∧
    (∀ K₁ K₂ : Subgroup G, K₁.IsMaximalCompact → K₂.IsMaximalCompact →
      ∃ g : G, K₂ = K₁.map (MulAut.conj g).toMonoidHom) := by
  have _ : IsTopologicalGroup G := hG.2.choose_spec.choose_spec.isTopologicalGroup
  have hbot : IsCompact ((⊥ : Subgroup G) : Set G) := by
    rw [Subgroup.coe_bot]; exact isCompact_singleton
  obtain ⟨K₀, _, hK₀, e₀, _⟩ := malcev_iwasawa_exists_maxCompact_prod_euclidean hG hbot
  have hconn₀ : ConnectedSpace K₀ :=
    (Prod.fst_surjective.comp e₀.symm.surjective).connectedSpace
      (continuous_fst.comp e₀.symm.continuous)
  refine ⟨⟨K₀, hK₀⟩, fun K hK ↦ ?_, fun K₁ K₂ h₁ h₂ ↦ malcev_iwasawa_conjugate_maxCompact hG h₁ h₂⟩
  obtain ⟨g, rfl⟩ := malcev_iwasawa_conjugate_maxCompact hG hK₀ hK
  let _ := hconn₀
  exact (conjSubgroupContinuousMulEquiv K₀ g).toHomeomorph.surjective.connectedSpace
    (conjSubgroupContinuousMulEquiv K₀ g).continuous

private theorem eq_top_of_isClosed_compact_continuousMulEquiv {M : Type*} [Group M]
    [TopologicalSpace M] (hM : IsFiniteDimRealLieGroup M) [CompactSpace M]
    (N : Subgroup M) (hN : IsClosed (N : Set M)) (e : N ≃ₜ* M) : N = ⊤ := by
  have _ : T2Space M := hM.1
  have _ : IsTopologicalGroup M := hM.2.choose_spec.choose_spec.isTopologicalGroup
  have hN_lie := hM.isClosed_subgroup hN
  let M₀ := Subgroup.connectedComponentOfOne M
  let N₀ := Subgroup.connectedComponentOfOne N
  have hM₀_open : IsOpen (M₀ : Set M) := by
    rw [Subgroup.coe_connectedComponentOfOne]; exact hM.isOpen_connectedComponent 1
  have hN₀_open : IsOpen (N₀ : Set N) := by
    rw [Subgroup.coe_connectedComponentOfOne]; exact hN_lie.isOpen_connectedComponent 1
  have hN₀_le_M₀ : N₀.map N.subtype ≤ M₀ := by
    intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    change (y : M) ∈ connectedComponent (1 : M)
    have hconn : IsConnected (N.subtype '' (connectedComponent (1 : N))) :=
      isConnected_connectedComponent.image N.subtype continuous_subtypeVal.continuousOn
    exact hconn.subset_connectedComponent ⟨1, mem_connectedComponent, rfl⟩ ⟨y, hy, rfl⟩
  let P : Subgroup M₀ := (N₀.map N.subtype).subgroupOf M₀
  have hN_comp : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  have hN₀_comp : IsCompact (N₀ : Set N) := Subgroup.isClosed_connectedComponentOfOne.isCompact
  have hP_comp : IsCompact (P : Set M₀) := by
    have himg : ((↑) : M₀ → M) '' (P : Set M₀) = ((↑) : N → M) '' (N₀ : Set N) := by
      ext x
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ⟨y, hy, hay⟩, rfl⟩; exact ⟨y, hy, hay⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨(y : M), hN₀_le_M₀ ⟨y, hy, rfl⟩⟩, ⟨y, hy, rfl⟩, rfl⟩
    exact Subgroup.isClosed_connectedComponentOfOne.isClosedEmbedding_subtypeVal.isCompact_iff.mpr
      (himg ▸ hN₀_comp.image continuous_subtypeVal)
  have hP_closed : IsClosed (P : Set M₀) := hP_comp.isClosed
  let eqNP : N₀ ≃ₜ* P :=
    { toFun := fun y ↦ ⟨⟨y.val.val, hN₀_le_M₀ ⟨y.val, y.property, rfl⟩⟩, ⟨y.val, y.property, rfl⟩⟩
      invFun := fun z ↦ ⟨⟨z.val.val, by
        rcases z.property with ⟨y, _, hyz⟩; change (y : M) =
            z.val.val at hyz; rw [← hyz]; exact y.property⟩, by
        rcases z.property with ⟨y, hy, hyz⟩
        change (y : M) = z.val.val at hyz
        have hy_eq : (⟨z.val.val, by rw [← hyz]; exact y.property⟩ : N) = y := Subtype.ext hyz.symm
        rw [hy_eq]; exact hy⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      continuous_toFun :=
        (((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _)
      continuous_invFun := by
        rw [Topology.IsInducing.subtypeVal.continuous_iff,
          Topology.IsInducing.subtypeVal.continuous_iff]
        exact continuous_id.subtypeVal.subtypeVal }
  have _ : ConnectedSpace N₀ := Subtype.connectedSpace (by
    rw [Subgroup.coe_connectedComponentOfOne]; exact isConnected_connectedComponent)
  have _ : ConnectedSpace P :=
    eqNP.toHomeomorph.surjective.connectedSpace eqNP.continuous
  have _ : ConnectedSpace M₀ := Subtype.connectedSpace (by
    rw [Subgroup.coe_connectedComponentOfOne]; exact isConnected_connectedComponent)
  have hM₀_lie := hM.connectedComponentOfOne
  have hP_dim : lieDim P = lieDim M₀ := by
    rw [← lieDim_congr eqNP, lieDim_connectedComponentOfOne hN_lie, lieDim_congr e,
      lieDim_connectedComponentOfOne hM]
  have hP_top : P = ⊤ := eq_top_of_isClosed_connected_lieDim_eq hM₀_lie hP_closed hP_dim
  have hM₀_le_N : M₀ ≤ N := fun m hm ↦ by
    have hmP : (⟨m, hm⟩ : M₀) ∈ P := hP_top ▸ Subgroup.mem_top _
    rcases hmP with ⟨y, _, hy⟩; change (y : M) = m at hy; exact hy ▸ y.property
  have hmem_N₀ : ∀ x : N, x ∈ N₀ ↔ (x : M) ∈ M₀ := fun x ↦
    ⟨fun hx ↦ hN₀_le_M₀ ⟨x, hx, rfl⟩, fun hx ↦ by
      have hmP : (⟨(x : M), hx⟩ : M₀) ∈ P := hP_top ▸ Subgroup.mem_top _
      rcases hmP with ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx : y = x) ▸ hy⟩
  have he_conn : N₀.map e.toMulEquiv.toMonoidHom = M₀ := by
    ext m; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    refine ⟨?_, fun hm ↦ ⟨e.symm m, ?_, e.apply_symm_apply m⟩⟩
    · rintro ⟨x, hx, rfl⟩
      have hconn : IsConnected (e '' (connectedComponent (1 : N))) :=
        isConnected_connectedComponent.image e e.continuous.continuousOn
      exact hconn.subset_connectedComponent ⟨1, mem_connectedComponent, map_one e⟩ ⟨x, hx, rfl⟩
    · have hconn : IsConnected (e.symm '' (connectedComponent (1 : M))) :=
        isConnected_connectedComponent.image e.symm e.symm.continuous.continuousOn
      exact hconn.subset_connectedComponent ⟨1, mem_connectedComponent, map_one e.symm⟩
        ⟨m, hm, rfl⟩
  let eqQuot : (N ⧸ N₀) ≃* (M ⧸ M₀) :=
    QuotientGroup.congr N₀ M₀ e.toMulEquiv he_conn
  let _ : DiscreteTopology (M ⧸ M₀) :=
    discreteTopology_iff_isOpen_singleton_one.mpr (by
      have heq : ({(1 : M ⧸ M₀)} : Set (M ⧸ M₀)) = QuotientGroup.mk '' (M₀ : Set M) := by
        ext q; obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective q
        simp only [Set.mem_singleton_iff, QuotientGroup.eq_one_iff, Set.mem_image]
        exact ⟨fun hm ↦ ⟨m, hm, rfl⟩, fun ⟨m', hm', hq⟩ ↦ by
          have hrel : (m')⁻¹ * m ∈ M₀ := QuotientGroup.eq.mp hq
          simpa using M₀.mul_mem hm' hrel⟩
      rw [heq]; exact (QuotientGroup.isOpenQuotientMap_mk (N := M₀)).isOpenMap _ hM₀_open)
  have _ : CompactSpace (M ⧸ M₀) :=
    (QuotientGroup.mk'_surjective M₀).compactSpace continuous_quotient_mk'
  have _ : Finite (M ⧸ M₀) := finite_of_compact_of_discrete
  have _ : Finite (N ⧸ N₀) := Finite.of_equiv (M ⧸ M₀) eqQuot.symm.toEquiv
  let f : (N ⧸ N₀) →* (M ⧸ M₀) := QuotientGroup.map N₀ M₀ N.subtype (fun x hx ↦ (hmem_N₀ x).mp hx)
  have hf_inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; rw [MonoidHom.mem_ker] at hq
    have hf_mk : f (QuotientGroup.mk x) = QuotientGroup.mk (N.subtype x) := rfl
    rw [hf_mk, QuotientGroup.eq_one_iff] at hq
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr ((hmem_N₀ x).mpr hq))
  have hf_surj : Function.Surjective f := by
    have hbij : Function.Bijective (eqQuot.symm ∘ f) :=
      Finite.injective_iff_bijective.mp (eqQuot.symm.injective.comp hf_inj)
    intro q; obtain ⟨z, hz⟩ := hbij.2 (eqQuot.symm q); exact ⟨z, eqQuot.symm.injective hz⟩
  refine top_unique fun m _ ↦ ?_
  obtain ⟨q, hq⟩ := hf_surj (QuotientGroup.mk m)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hrel : (x : M)⁻¹ * m ∈ M₀ := QuotientGroup.eq.mp hq
  have hm_eq : m = (x : M) * ((x : M)⁻¹ * m) := (mul_inv_cancel_left (x : M) m).symm
  rw [hm_eq]; exact N.mul_mem x.property (hM₀_le_N hrel)

/-- **Maximal compact intersection with any closed normal subgroup**: for a connected
finite-dimensional real Lie group `G`, any closed normal subgroup `H ◁ G` (connected or not), and
any maximal compact subgroup `K ≤ G`, `K.subgroupOf H` is maximal compact in `H`. -/
@[megatheorem_corollary]
theorem maxCompact_subgroupOf_normal {G : Type u} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G))
    (K : Subgroup G) (hK : K.IsMaximalCompact) :
    (K.subgroupOf H).IsMaximalCompact := by
  have _ : T2Space G := hG.1
  have _ : IsTopologicalGroup G := hG.2.choose_spec.choose_spec.isTopologicalGroup
  have hKH_comp : IsCompact ((K.subgroupOf H : Subgroup H) : Set H) := by
    rw [hH.isClosedEmbedding_subtypeVal.isCompact_iff]
    have himg : ((↑) : H → G) '' ((K.subgroupOf H : Subgroup H) : Set H) =
        (K : Set G) ∩ (H : Set G) := by
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨hy, y.property⟩, fun ⟨hxK, hxH⟩ ↦ ⟨⟨x, hxH⟩, hxK, rfl⟩⟩
    exact himg ▸ hK.isCompact.inter_right hH
  refine Subgroup.isMaximalCompact_iff.mpr ⟨hKH_comp, fun C' hC' hle ↦ ?_⟩
  let C : Subgroup G := C'.map H.subtype
  have hC_comp : IsCompact (C : Set G) := by
    rw [Subgroup.coe_map]; exact hC'.image continuous_subtypeVal
  obtain ⟨L, hCL, hL, _⟩ := malcev_iwasawa_exists_maxCompact_prod_euclidean hG hC_comp
  obtain ⟨g, hgL⟩ := malcev_iwasawa_conjugate_maxCompact hG hK hL
  let M : Subgroup G := L ⊓ H
  let N : Subgroup G := K ⊓ H
  have hNM : N ≤ M := fun x hx ↦ ⟨hCL ⟨⟨x, hx.2⟩, hle hx.1, rfl⟩, hx.2⟩
  have hCM : C ≤ M := fun x hx ↦ by
    rcases hx with ⟨y, hy, rfl⟩; exact ⟨hCL ⟨y, hy, rfl⟩, y.property⟩
  have hmap_NM : N.map (MulAut.conj g).toMonoidHom = M := by
    ext x; simp only [N, M, Subgroup.mem_map, Subgroup.mem_inf, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    refine ⟨?_, fun ⟨hxL, hxH⟩ ↦ ?_⟩
    · rintro ⟨y, ⟨hyK, hyH⟩, rfl⟩
      refine ⟨?_, ‹H.Normal›.conj_mem y hyH g⟩; rw [hgL]; exact ⟨y, hyK, rfl⟩
    · rw [hgL] at hxL; rcases hxL with ⟨y, hyK, rfl⟩; refine ⟨y, ⟨hyK, ?_⟩, rfl⟩
      simpa [mul_assoc] using ‹H.Normal›.conj_mem (g * y * g⁻¹) hxH g⁻¹
  have hM_comp : IsCompact (M : Set G) := hL.isCompact.inter_right hH
  have hM_closed : IsClosed (M : Set G) := hM_comp.isClosed
  have _ : CompactSpace M := isCompact_iff_compactSpace.mp hM_comp
  have hM_lie := hG.isClosed_subgroup hM_closed
  let N' : Subgroup M := N.subgroupOf M
  have hN_closed : IsClosed (N : Set G) := (hK.isCompact.inter_right hH).isClosed
  have hN'_closed : IsClosed (N' : Set M) := hN_closed.preimage continuous_subtypeVal
  let eqNN' : N' ≃ₜ* N :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun y ↦ ⟨⟨y.val, hNM y.property⟩, y.property⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  let eqMapM : N.map (MulAut.conj g).toMonoidHom ≃ₜ* M :=
    { MulEquiv.subgroupCongr hmap_NM with
      continuous_toFun := continuous_subtypeVal.subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtype_mk _ }
  let eqN'M : N' ≃ₜ* M := eqNN'.trans ((conjSubgroupContinuousMulEquiv N g).trans eqMapM)
  have hN'_top : N' = ⊤ := eq_top_of_isClosed_compact_continuousMulEquiv hM_lie N' hN'_closed eqN'M
  refine le_antisymm hle fun y hy ↦ ?_; have hyM : (y : G) ∈ M := hCM ⟨y, hy, rfl⟩
  have hyN' : (⟨(y : G), hyM⟩ : M) ∈ N' := hN'_top ▸ Subgroup.mem_top _; exact hyN'.1

private theorem pathConnectedSpace_of_lieGroup {X : Type*} [Group X] [TopologicalSpace X]
    (hX : IsFiniteDimRealLieGroup X) [ConnectedSpace X] : PathConnectedSpace X := by
  obtain ⟨_, d, cs, _⟩ := hX; let _ := cs
  have _ : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) X
  exact PathConnectedSpace.of_locallyPathConnectedSpace

/-- **Hilgert--Neeb Maximal Compact Quotient Image Theorem**
(Hilgert--Neeb 2012, *Structure and Geometry of Lie Groups*, Springer, Theorem 14.3.13(i)(a)),
derived from `PaperLib.TopologicalGroup.malcev_iwasawa_connected_locallyCompact` via the
Serre fibration five-lemma for bases and mod-2 top-homology dimension monotonicity. -/
@[megatheorem_corollary]
theorem hilgert_neeb_maxCompact_map_quotient
    {G : Type u} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G)) [ConnectedSpace H]
    (K : Subgroup G) (hK : K.IsMaximalCompact) :
    (K.map (QuotientGroup.mk' H)).IsMaximalCompact := by
  have _ : T2Space G := hG.1
  have _ : IsTopologicalGroup G := hG.2.choose_spec.choose_spec.isTopologicalGroup
  let qHom : G →* G ⧸ H := QuotientGroup.mk' H
  let Q := G ⧸ H
  have hQ_lie : IsFiniteDimRealLieGroup Q := hG.quotient_normal H hH
  have _ : T2Space Q := hQ_lie.1
  have _ : IsTopologicalGroup Q := hQ_lie.2.choose_spec.choose_spec.isTopologicalGroup
  have _ : ConnectedSpace Q :=
    (QuotientGroup.mk'_surjective H).connectedSpace continuous_quotient_mk'
  let KQ : Subgroup Q := K.map qHom
  have hKQ_comp : IsCompact (KQ : Set Q) := by
    rw [Subgroup.coe_map]; exact hK.isCompact.image continuous_quotient_mk'
  obtain ⟨M', hKQM', hM'_max, _⟩ := malcev_iwasawa_exists_maxCompact_prod_euclidean hQ_lie hKQ_comp
  have _ : ConnectedSpace M' := (malcev_iwasawa_exists_conjugate_maxCompact Q hQ_lie).2.1 M' hM'_max
  have _ : CompactSpace M' := hM'_max.compactSpace
  have hM'_lie : IsFiniteDimRealLieGroup M' := hQ_lie.isClosed_subgroup hM'_max.isClosed
  let M : Subgroup G := M'.comap qHom
  have hM_closed : IsClosed (M : Set G) := hM'_max.isClosed.preimage continuous_quotient_mk'
  have hM_lie : IsFiniteDimRealLieGroup M := hG.isClosed_subgroup hM_closed
  have hH_le_M : H ≤ M := fun h hh ↦ by
    change (QuotientGroup.mk h : G ⧸ H) ∈ M'
    rw [(QuotientGroup.eq_one_iff h).mpr hh]; exact M'.one_mem
  have hK_le_M : K ≤ M := fun k hk ↦ hKQM' ⟨k, hk, rfl⟩
  let qM : M →* M' :=
    { toFun := fun m ↦ ⟨qHom m.val, m.property⟩
      map_one' := Subtype.ext (map_one qHom)
      map_mul' := fun a b ↦ Subtype.ext (map_mul qHom a.val b.val) }
  have hqM_cont : Continuous qM :=
    (continuous_quotient_mk'.comp continuous_subtypeVal).subtype_mk _
  have hqM_surj : Function.Surjective qM := fun y ↦ by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective H y.val
    exact ⟨⟨g, by change qHom g ∈ M'; rw [hg]; exact y.property⟩, Subtype.ext hg⟩
  have hqM_open : IsOpenMap qM := fun U hU ↦ by
    rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
    rw [isOpen_induced_iff]
    refine ⟨qHom '' V, (QuotientGroup.isOpenQuotientMap_mk (N := H)).isOpenMap V hV, ?_⟩
    ext y; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨g, hgV, hgy⟩ ↦ ⟨⟨g, by change qHom g ∈ M'; rw [hgy]; exact y.property⟩, hgV,
      Subtype.ext hgy⟩, fun ⟨m, hmV, hmy⟩ ↦ ⟨m.val, hmV, congrArg Subtype.val hmy⟩⟩
  have _ : ConnectedSpace M :=
    PaperLib.TopologicalGroup.connectedSpace_of_open_surjective_connected_fibers
      hqM_open hqM_surj fun y ↦ by
      obtain ⟨m₀, rfl⟩ := hqM_surj y
      have hfib : qM ⁻¹' {qM m₀} = (fun h : H ↦ (⟨m₀.val * h.val,
          M.mul_mem m₀.property (hH_le_M h.property)⟩ : M)) '' Set.univ := by
        ext m; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, Set.mem_univ,
          true_and]
        refine ⟨fun hm ↦ ⟨⟨m₀.val⁻¹ * m.val, QuotientGroup.eq.mp (congrArg Subtype.val hm).symm⟩,
          Subtype.ext (mul_inv_cancel_left m₀.val m.val)⟩, fun ⟨h, hh⟩ ↦ by
            rw [← hh]; apply Subtype.ext
            change (QuotientGroup.mk (m₀.val * h.val) : G ⧸ H) = QuotientGroup.mk m₀.val
            rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h.val).mpr h.property, mul_one]⟩
      rw [hfib]
      exact isConnected_univ.image _
        ((continuous_const.mul continuous_subtypeVal).subtype_mk _).continuousOn
  let KM : Subgroup M := K.subgroupOf M
  let HM : Subgroup M := H.subgroupOf M
  have _ : HM.Normal := Subgroup.normal_subgroupOf
  have hHM_closed : IsClosed (HM : Set M) := hH.preimage continuous_subtypeVal
  have hKM_max : KM.IsMaximalCompact := by
    rw [Subgroup.isMaximalCompact_iff]
    refine ⟨?_, fun C hC hKMC ↦ ?_⟩
    · have himg : ((↑) : M → G) '' (KM : Set M) = (K : Set G) := by
        ext g; simp only [Set.mem_image, SetLike.mem_coe, KM]
        exact ⟨fun ⟨m, hm, hmg⟩ ↦ hmg ▸ hm, fun hk ↦ ⟨⟨g, hK_le_M hk⟩, hk, rfl⟩⟩
      exact hM_closed.isClosedEmbedding_subtypeVal.isCompact_iff.mpr (himg ▸ hK.isCompact)
    · have hCM_comp : IsCompact ((C.map M.subtype : Subgroup G) : Set G) := by
        rw [Subgroup.coe_map]; exact hC.image continuous_subtypeVal
      have hEq := (Subgroup.isMaximalCompact_iff.mp hK).2 _ hCM_comp
        (fun k hk ↦ ⟨⟨k, hK_le_M hk⟩, hKMC hk, rfl⟩)
      exact le_antisymm hKMC fun m hm ↦ by have : (m : G) ∈ K := hEq ▸ ⟨m, hm, rfl⟩; exact this
  have _ : ConnectedSpace KM := (malcev_iwasawa_exists_conjugate_maxCompact M hM_lie).2.1 KM hKM_max
  have _ : CompactSpace KM := hKM_max.compactSpace
  have hKM_lie : IsFiniteDimRealLieGroup KM := hM_lie.isClosed_subgroup hKM_max.isClosed
  let KH : Subgroup H := K.subgroupOf H
  have hKH_max : KH.IsMaximalCompact := maxCompact_subgroupOf_normal hG H hH K hK
  have hH_lie : IsFiniteDimRealLieGroup H := hG.isClosed_subgroup hH
  have _ : ConnectedSpace KH := (malcev_iwasawa_exists_conjugate_maxCompact H hH_lie).2.1 KH hKH_max
  let KHM : Subgroup KM := HM.subgroupOf KM
  have _ : KHM.Normal := Subgroup.normal_subgroupOf
  have hKHM_closed : IsClosed (KHM : Set KM) := hHM_closed.preimage continuous_subtypeVal
  let p₁ : TopCat.of KM ⟶ TopCat.of (KM ⧸ KHM) :=
    TopCat.ofHom ⟨QuotientGroup.mk' KHM, continuous_quotient_mk'⟩
  let p₂ : TopCat.of M ⟶ TopCat.of (M ⧸ HM) :=
    TopCat.ofHom ⟨QuotientGroup.mk' HM, continuous_quotient_mk'⟩
  let fE : TopCat.of KM ⟶ TopCat.of M := TopCat.ofHom ⟨KM.subtype, continuous_subtypeVal⟩
  let fB : TopCat.of (KM ⧸ KHM) ⟶ TopCat.of (M ⧸ HM) :=
    TopCat.ofHom ⟨QuotientGroup.map KHM HM KM.subtype (fun _ hx ↦ hx),
      (QuotientGroup.isOpenQuotientMap_mk (N := KHM)).isQuotientMap.continuous_iff.mpr
        (continuous_quotient_mk'.comp continuous_subtypeVal)⟩
  have hsq : CategoryTheory.CommSq fE p₁ p₂ fB := ⟨by ext x; rfl⟩
  have hKM_quot_lie := hKM_lie.quotient_normal KHM hKHM_closed
  have hM_quot_lie := hM_lie.quotient_normal HM hHM_closed
  have _ : ConnectedSpace (KM ⧸ KHM) :=
    (QuotientGroup.mk'_surjective KHM).connectedSpace continuous_quotient_mk'
  have _ : ConnectedSpace (M ⧸ HM) :=
    (QuotientGroup.mk'_surjective HM).connectedSpace continuous_quotient_mk'
  have _ : PathConnectedSpace (KM ⧸ KHM) := pathConnectedSpace_of_lieGroup hKM_quot_lie
  have _ : PathConnectedSpace (M ⧸ HM) := pathConnectedSpace_of_lieGroup hM_quot_lie
  let eF₁ : KH ≃ₜ p₁.fiber (1 : KM ⧸ KHM) :=
    { toFun := fun x ↦
        ⟨⟨⟨x.val.val, hK_le_M x.property⟩, x.property⟩, (QuotientGroup.eq_one_iff (N :=
            KHM) _).mpr x.val.property⟩
      invFun := fun y ↦ ⟨⟨y.val.val.val, (QuotientGroup.eq_one_iff (N :=
          KHM) y.val).mp y.property⟩, y.val.property⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl))
      continuous_toFun :=
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ |>.subtype_mk _
          |>.subtype_mk _)
      continuous_invFun :=
        (((continuous_subtypeVal.comp continuous_subtypeVal).comp continuous_subtypeVal
          |>.subtype_mk _).subtype_mk _) }
  let eF₂ : H ≃ₜ p₂.fiber (fB (1 : KM ⧸ KHM)) :=
    { toFun := fun x ↦ ⟨⟨x.val, hH_le_M x.property⟩, (QuotientGroup.eq_one_iff (N :=
        HM) _).mpr x.property⟩
      invFun := fun y ↦ ⟨y.val.val, (QuotientGroup.eq_one_iff (N := HM) y.val).mp y.property⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
  have _ : PathConnectedSpace KH :=
    pathConnectedSpace_of_lieGroup (hH_lie.isClosed_subgroup hKH_max.isClosed)
  have _ : PathConnectedSpace H := pathConnectedSpace_of_lieGroup hH_lie
  have _ : PathConnectedSpace (p₁.fiber (1 : KM ⧸ KHM)) :=
    eF₁.surjective.pathConnectedSpace eF₁.continuous
  have _ : PathConnectedSpace (p₂.fiber (fB (1 : KM ⧸ KHM))) :=
    eF₂.surjective.pathConnectedSpace eF₂.continuous
  have hfF_whe : (hsq.fiberMap (1 : KM ⧸ KHM)).hom.IsWeakHomotopyEquivalence := by
    have hcomp : (hsq.fiberMap (1 : KM ⧸ KHM)).hom.comp eF₁.toHomotopyEquiv.toFun =
        eF₂.toHomotopyEquiv.toFun.comp ⟨KH.subtype, continuous_subtypeVal⟩ := by
      ext x
      have hval := hsq.fiberMap_apply_coe (1 : KM ⧸ KHM) (eF₁ x)
      exact congrArg Subtype.val hval
    exact ContinuousMap.IsWeakHomotopyEquivalence.of_precomp
      eF₁.toHomotopyEquiv.isWeakHomotopyEquivalence (hcomp ▸
        eF₂.toHomotopyEquiv.isWeakHomotopyEquivalence.comp
          (PaperLib.TopologicalGroup.isWeakHomotopyEquivalence_subtype_of_isMaximalCompact
            hH_lie hKH_max))
  have hfE_whe : fE.hom.IsWeakHomotopyEquivalence :=
    PaperLib.TopologicalGroup.isWeakHomotopyEquivalence_subtype_of_isMaximalCompact hM_lie hKM_max
  have hfB_whe : fB.hom.IsWeakHomotopyEquivalence :=
    PaperLib.TopologicalGroup.isWeakHomotopyEquivalence_base_of_commSq
      (serreFibration_quotient_mk hKM_lie KHM hKHM_closed)
      (serreFibration_quotient_mk hM_lie HM hHM_closed)
      hsq ⟨1, map_one (QuotientGroup.mk' KHM)⟩ hfE_whe hfF_whe
  have _ : CompactSpace (KM ⧸ KHM) :=
    (QuotientGroup.mk'_surjective KHM).compactSpace continuous_quotient_mk'
  have hker_qM : qM.ker = HM := by
    ext m; rw [MonoidHom.mem_ker, Subtype.ext_iff]; exact QuotientGroup.eq_one_iff m.val
  let eMAlg : (M ⧸ HM) ≃* M' := (QuotientGroup.quotientMulEquivOfEq hker_qM.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective qM hqM_surj)
  let eqMQuot : (M ⧸ HM) ≃ₜ* M' :=
    { eMAlg with
      continuous_toFun :=
        (QuotientGroup.isOpenQuotientMap_mk (N := HM)).isQuotientMap.continuous_iff.mpr hqM_cont
      continuous_invFun := continuous_def.mpr fun U hU ↦ by
        have hpre : eMAlg.symm ⁻¹' U = qM '' (QuotientGroup.mk' HM ⁻¹' U) := by
          ext y; simp only [Set.mem_preimage, Set.mem_image]
          refine ⟨fun hy ↦ ?_, fun ⟨m, hm, hmy⟩ ↦ by
            have : eMAlg (QuotientGroup.mk' HM m) = y := hmy
            rw [← this, eMAlg.symm_apply_apply]; exact hm⟩
          obtain ⟨m, hm⟩ := hqM_surj y
          have : eMAlg (QuotientGroup.mk' HM m) = y := hm
          exact ⟨m, by rwa [← this, eMAlg.symm_apply_apply] at hy, hm⟩
        change IsOpen (eMAlg.symm ⁻¹' U)
        rw [hpre]; exact hqM_open _ (hU.preimage continuous_quotient_mk') }
  have _ : CompactSpace (M ⧸ HM) :=
    eqMQuot.symm.toHomeomorph.surjective.compactSpace eqMQuot.symm.continuous
  have _ : T2Space (KM ⧸ KHM) := hKM_quot_lie.1
  have _ : T2Space (M ⧸ HM) := hM_quot_lie.1
  obtain ⟨cs₁, _⟩ := hKM_quot_lie.exists_hasSmoothRealLieStructure_lieDim
  obtain ⟨cs₂, _⟩ := hM_quot_lie.exists_hasSmoothRealLieStructure_lieDim
  let _ := cs₁; let _ := cs₂
  have hdim_le : lieDim (M ⧸ HM) ≤ lieDim (KM ⧸ KHM) :=
    PaperLib.TopologicalGroup.finrank_le_of_isWeakHomotopyEquivalence_compact_connected hfB_whe
  let KQ' : Subgroup M' := KQ.subgroupOf M'
  have hKQ'_closed : IsClosed (KQ' : Set M') := hKQ_comp.isClosed.preimage continuous_subtypeVal
  let qK : KM →* KQ' :=
    { toFun := fun k ↦ ⟨⟨qHom k.val.val, hKQM' ⟨k.val.val, k.property, rfl⟩⟩, ⟨k.val.val,
        k.property, rfl⟩⟩
      map_one' := Subtype.ext (Subtype.ext (map_one qHom))
      map_mul' := fun a b ↦ Subtype.ext (Subtype.ext (map_mul qHom a.val.val b.val.val)) }
  have hqK_cont : Continuous qK := ((continuous_quotient_mk'.comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _).subtype_mk _
  have hqK_surj : Function.Surjective qK := fun ⟨_, ⟨k, hk, hky⟩⟩ ↦
    ⟨⟨⟨k, hK_le_M hk⟩, hk⟩, Subtype.ext (Subtype.ext hky)⟩
  have hker_qK : qK.ker = KHM := by
    ext k; rw [MonoidHom.mem_ker, Subtype.ext_iff, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff k.val.val
  let eKAlg : (KM ⧸ KHM) ≃* KQ' := (QuotientGroup.quotientMulEquivOfEq hker_qK.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective qK hqK_surj)
  have heK_cont : Continuous eKAlg :=
    (QuotientGroup.isOpenQuotientMap_mk (N := KHM)).isQuotientMap.continuous_iff.mpr hqK_cont
  let eqKQuot : (KM ⧸ KHM) ≃ₜ* KQ' :=
    { eKAlg with
      continuous_toFun := heK_cont
      continuous_invFun :=
        (heK_cont.homeoOfEquivCompactToT2 (f := eKAlg.toEquiv)).continuous_invFun }
  have hdim_eq : lieDim KQ' = lieDim M' := le_antisymm (lieDim_subgroup_le hM'_lie hKQ'_closed)
    (by rw [← lieDim_congr eqMQuot, ← lieDim_congr eqKQuot]; exact hdim_le)
  have hKQ'_top : KQ' = ⊤ := eq_top_of_isClosed_connected_lieDim_eq hM'_lie hKQ'_closed hdim_eq
  have hKQ_eq_M' : KQ = M' := le_antisymm hKQM' fun y hy ↦ by
    have : (⟨y, hy⟩ : M') ∈ KQ' := hKQ'_top ▸ Subgroup.mem_top _
    exact this
  change KQ.IsMaximalCompact; rw [hKQ_eq_M']; exact hM'_max

/-- **Hilgert--Neeb Maximal Compact Intersection and Quotient Theorem**
(Hilgert--Neeb 2012, *Structure and Geometry of Lie Groups*, Springer, Theorem 14.3.13(i)(a)),
combining `maxCompact_subgroupOf_normal` with `hilgert_neeb_maxCompact_map_quotient`. -/
@[megatheorem_corollary]
theorem hilgert_neeb_maxCompact_connected_normal_quotient
    {G : Type u} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G)) [ConnectedSpace H]
    (K : Subgroup G) (hK : K.IsMaximalCompact) :
    (K.subgroupOf H).IsMaximalCompact ∧ (K.map (QuotientGroup.mk' H)).IsMaximalCompact :=
  ⟨maxCompact_subgroupOf_normal hG H hH K hK, hilgert_neeb_maxCompact_map_quotient hG H hH K hK⟩

/-- **Finite generation of `π₁(G, 1)` and exactness of `1 → π₁(H, 1) → π₁(G, 1) → π₁(G ⧸ H, 1) → 1`
on connected closed normal subgroups**, derived from
`malcev_iwasawa_exists_maxCompact_prod_euclidean`,
`Dynamics.group_fg_fundamentalGroup_of_compactManifold`, `cartan_subsingleton_secondHomotopyGroup`,
and `surjective_and_exact_fundamentalGroup_normal_quotient`. -/
@[megatheorem_corollary]
theorem cartan_exact_fundamentalGroup_normal_quotient
    (G : Type u) [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G] :
    Group.FG (FundamentalGroup G 1) ∧
    ∀ (H : Subgroup G) [H.Normal], IsClosed (H : Set G) → ConnectedSpace H →
      Function.Injective (fundamentalGroupHom H.subtype continuous_subtypeVal) ∧
      Function.Surjective (fundamentalGroupHom (QuotientGroup.mk' H) continuous_quotient_mk') ∧
      (fundamentalGroupHom H.subtype continuous_subtypeVal).range =
        (fundamentalGroupHom (QuotientGroup.mk' H) continuous_quotient_mk').ker := by
  have _ : T2Space G := hG.1
  have _ : IsTopologicalGroup G := hG.2.choose_spec.choose_spec.isTopologicalGroup
  refine ⟨?_, fun H _ hH hconnH ↦ ?_⟩
  · have hbot : IsCompact ((⊥ : Subgroup G) : Set G) := by
      rw [Subgroup.coe_bot]; exact isCompact_singleton
    obtain ⟨K, _, hK, e, he1⟩ := malcev_iwasawa_exists_maxCompact_prod_euclidean hG hbot
    have _ : ConnectedSpace K :=
      (Prod.fst_surjective.comp e.symm.surjective).connectedSpace
        (continuous_fst.comp e.symm.continuous)
    have _ : CompactSpace K := hK.compactSpace
    have hK_lie := hG.isClosed_subgroup hK.isClosed
    have _ : T2Space K := hK_lie.1
    have _ : SecondCountableTopology K := hK_lie.secondCountableTopology_of_connected
    obtain ⟨csK, _⟩ := hK_lie.exists_hasSmoothRealLieStructure_lieDim
    let _ := csK
    let _ : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
    have _ : Group.FG (FundamentalGroup K (1 : K)) :=
      Dynamics.group_fg_fundamentalGroup_of_compactManifold (n := lieDim K) (1 : K)
    let m := lieDim G - lieDim K
    have _ : ContractibleSpace (EuclideanSpace ℝ (Fin m)) := inferInstance
    have _ : SimplyConnectedSpace (EuclideanSpace ℝ (Fin m)) := inferInstance
    have _ : Subsingleton (FundamentalGroup (EuclideanSpace ℝ (Fin m)) 0) := inferInstance
    let eqProd : FundamentalGroup K 1 × FundamentalGroup (EuclideanSpace ℝ (Fin m)) 0 ≃*
        FundamentalGroup G 1 :=
      (FundamentalGroup.prodMulEquiv (1 : K) (0 : EuclideanSpace ℝ (Fin m))).symm.trans
        (FundamentalGroup.homeomorphMulEquivOfEq e he1)
    let fK : FundamentalGroup K 1 →* FundamentalGroup G 1 :=
      eqProd.toMonoidHom.comp (MonoidHom.inl _ _)
    have hfK_surj : Function.Surjective fK := fun γ ↦ by
      obtain ⟨⟨α, β⟩, hγ⟩ := eqProd.surjective γ
      exact ⟨α, by simpa [fK, Subsingleton.elim β 1] using hγ⟩
    exact Group.fg_of_surjective hfK_surj
  · let _ := hconnH
    obtain ⟨hsurj, hex⟩ := surjective_and_exact_fundamentalGroup_normal_quotient hG H hH
    refine ⟨?_, hsurj, hex⟩
    let qHom : G →* G ⧸ H := QuotientGroup.mk' H
    let p : TopCat.of G ⟶ TopCat.of (G ⧸ H) := TopCat.ofHom ⟨qHom, continuous_quotient_mk'⟩
    have hp : TauCeti.TopCat.serreFibrations p := serreFibration_quotient_mk hG H hH
    let e : p.fiber (1 : G ⧸ H) := ⟨1, map_one qHom⟩
    let φ : p.fiber (1 : G ⧸ H) ≃ₜ H :=
      Homeomorph.setCongr (Set.ext fun x ↦ by
        change p.hom x = (1 : G ⧸ H) ↔ x ∈ (H : Set G)
        change qHom x = 1 ↔ x ∈ H
        rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk'])
    have hφ : φ e = (1 : H) := rfl
    let i : C(H, G) := ⟨H.subtype, continuous_subtypeVal⟩
    have hi : ∀ y : H, i y = (φ.symm y).val := fun _ ↦ rfl
    have hi₀ : i 1 = e.val := rfl
    have hQ_lie := IsFiniteDimRealLieGroup.quotient_normal hG H hH
    have _ : Subsingleton (π_ 2 (G ⧸ H) (1 : G ⧸ H)) :=
      cartan_subsingleton_secondHomotopyGroup (G ⧸ H) hQ_lie
    have _ : Subsingleton (HomotopyGroup (Option (Fin 1)) (G ⧸ H) (1 : G ⧸ H)) :=
      (HomotopyGroup.congrEquiv (finSuccEquiv 1).symm).subsingleton
    let ePiG := HomotopyGroup.pi1EquivFundamentalGroup (X := G) (x := 1)
    let ePiH := HomotopyGroup.pi1EquivFundamentalGroup (X := H) (x := 1)
    intro γ₁ γ₂ hγ_eq
    have hγ : FundamentalGroup.mapOfEq i hi₀ (γ₁ * γ₂⁻¹) = 1 := by
      change fundamentalGroupHom H.subtype continuous_subtypeVal (γ₁ * γ₂⁻¹) = 1
      rw [map_mul, map_inv, hγ_eq, mul_inv_cancel]
    let c1 : π_ 1 H 1 := ePiH.symm (γ₁ * γ₂⁻¹)
    have hc_triv : HomotopyGroup.map i hi₀ c1 = (⟦GenLoop.const⟧ : π_ 1 G 1) := by
      rw [HomotopyGroup.mk_const_eq_one]
      apply ePiG.injective
      have h1G : ePiG (1 : π_ 1 G 1) = 1 := by rw [← HomotopyGroup.mk_const_eq_one]; rfl
      change ePiG (HomotopyGroup.map i hi₀ (ePiH.symm (γ₁ * γ₂⁻¹))) = ePiG 1
      rw [HomotopyGroup.pi1EquivFundamentalGroup_map]
      change FundamentalGroup.mapOfEq i hi₀ (ePiH (ePiH.symm (γ₁ * γ₂⁻¹))) = ePiG 1
      rw [ePiH.apply_symm_apply, hγ, h1G]
    obtain ⟨a, ha⟩ := (TauCeti.TopCat.mem_range_fibrationBoundaryOfHomeomorph_iff
      (N := Fin 1) hp hφ hi hi₀).mpr hc_triv
    have hc1_const : c1 = (⟦GenLoop.const⟧ : π_ 1 H 1) := by
      rw [← ha, Subsingleton.elim a ⟦GenLoop.const⟧,
        TauCeti.TopCat.fibrationBoundaryOfHomeomorph_const]
    have hmul_one : γ₁ * γ₂⁻¹ = 1 := by
      rw [← ePiH.apply_symm_apply (γ₁ * γ₂⁻¹)]; change ePiH c1 = 1; rw [hc1_const]; rfl
    exact mul_inv_eq_one.mp hmul_one

/-- Every maximal compact subgroup `K` of a connected real Lie group `G` has `lieDim K =
maxCompactDim G`. -/
@[megatheorem_corollary]
theorem maxCompactDim_eq_lieDim_of_isMaximalCompact {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G] {K : Subgroup G}
    (hK : K.IsMaximalCompact) : maxCompactDim G = lieDim K := by
  have _ : IsTopologicalGroup G := hG.2.choose_spec.choose_spec.isTopologicalGroup
  have hconj := (malcev_iwasawa_exists_conjugate_maxCompact G hG).2.2; rw [maxCompactDim_def]
  have hset : { d : ℕ | ∃ L : Subgroup G, L.IsMaximalCompact ∧ d = lieDim L } = {lieDim K} := by
    ext d; refine ⟨?_, fun hd ↦ ⟨K, hK, hd⟩⟩
    rintro ⟨L, hL, rfl⟩; obtain ⟨g, rfl⟩ := hconj K L hK hL
    exact (lieDim_congr (conjSubgroupContinuousMulEquiv K g)).symm
  rw [hset, csSup_singleton]
/-- In any connected finite-dimensional real Lie group `G`, `maxCompactDim G ≤ lieDim G`. -/
@[megatheorem_corollary]
theorem maxCompactDim_le_lieDim {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G] : maxCompactDim G ≤ lieDim G := by
  have _ : T2Space G := hG.1
  obtain ⟨K, hK⟩ := (malcev_iwasawa_exists_conjugate_maxCompact G hG).1
  rw [maxCompactDim_eq_lieDim_of_isMaximalCompact hG hK]; exact lieDim_subgroup_le hG hK.isClosed
/-- A connected finite-dimensional real Lie group `G` has `maxCompactDim G = lieDim G` iff
compact. -/
@[megatheorem_corollary]
theorem maxCompactDim_eq_lieDim_iff_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G] :
    maxCompactDim G = lieDim G ↔ CompactSpace G := by
  refine ⟨fun hdim ↦ ?_, fun _ ↦ maxCompactDim_of_compactSpace G⟩
  have _ : T2Space G := hG.1
  obtain ⟨⟨K, hK⟩, hconn, _⟩ := malcev_iwasawa_exists_conjugate_maxCompact G hG
  have _ : ConnectedSpace K := hconn K hK
  have htop : K = ⊤ := eq_top_of_isClosed_connected_lieDim_eq hG hK.isClosed
    ((maxCompactDim_eq_lieDim_of_isMaximalCompact hG hK).symm.trans hdim)
  exact isCompact_univ_iff.mp (by simpa [htop] using hK.isCompact)

/-- **Additivity of `maxCompactDim` over connected closed normal subgroups**. -/
@[megatheorem_corollary]
theorem maxCompactDim_eq_add_quotient {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G] (H : Subgroup G) [H.Normal]
    (hH : IsClosed (H : Set G)) [ConnectedSpace H] :
    maxCompactDim G = maxCompactDim H + maxCompactDim (G ⧸ H) := by
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  have _ := hT2; let _ := cs; have _ : IsTopologicalGroup G := hLie.isTopologicalGroup
  have hG' : IsFiniteDimRealLieGroup G := ⟨hT2, d, cs, hLie⟩
  have hH_lie := hG'.isClosed_subgroup hH
  have hQ_lie := IsFiniteDimRealLieGroup.quotient_normal hG' H hH
  have _ : T2Space (G ⧸ H) := hQ_lie.1
  have _ : ConnectedSpace (G ⧸ H) :=
    (QuotientGroup.mk'_surjective H).connectedSpace continuous_quotient_mk'
  obtain ⟨K, hK⟩ := (malcev_iwasawa_exists_conjugate_maxCompact G hG').1
  obtain ⟨hKH, hKQ⟩ := hilgert_neeb_maxCompact_connected_normal_quotient hG' H hH K hK
  rw [maxCompactDim_eq_lieDim_of_isMaximalCompact hG' hK,
    maxCompactDim_eq_lieDim_of_isMaximalCompact hH_lie hKH,
    maxCompactDim_eq_lieDim_of_isMaximalCompact hQ_lie hKQ]
  let qHom := QuotientGroup.mk' H
  let φ : K →* K.map qHom :=
    { toFun := fun k ↦ ⟨qHom k.val, k.val, k.property, rfl⟩, map_one' := Subtype.ext (map_one qHom),
      map_mul' := fun a b ↦ Subtype.ext (map_mul qHom a.val b.val) }
  have hφ_cont : Continuous φ :=
    (continuous_quotient_mk'.comp continuous_subtypeVal).subtype_mk _
  have hφ_surj : Function.Surjective φ := fun ⟨_, k, hk, rfl⟩ ↦ ⟨⟨k, hk⟩, rfl⟩
  have _ : CompactSpace K := hK.compactSpace
  have hφ_quot : IsQuotientMap φ := (hφ_cont.isClosedMap).isQuotientMap hφ_cont hφ_surj
  let eqQuot : (K ⧸ φ.ker) ≃ₜ* K.map qHom :=
    { QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj with
      continuous_toFun := QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
        hφ_cont
      continuous_invFun := hφ_quot.continuous_iff.mpr ((show
        (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm ∘ φ = QuotientGroup.mk' φ.ker
          from funext fun _ ↦ (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).injective
            ((MulEquiv.apply_symm_apply _ _).trans rfl)) ▸ continuous_quotient_mk') }
  have hker_eq : ∀ k : K, k ∈ φ.ker ↔ k.val ∈ H := fun k ↦ by
    change Subtype.mk (qHom k.val) _ = 1 ↔ k.val ∈ H
    rw [Subtype.ext_iff, Subgroup.coe_one, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  let eqKer : φ.ker ≃ₜ* K.subgroupOf H :=
    { toFun := fun x ↦ ⟨⟨x.val.val, (hker_eq x.val).mp x.property⟩, x.val.property⟩
      invFun := fun y ↦ ⟨⟨y.val.val, y.property⟩,
          (hker_eq ⟨y.val.val, y.property⟩).mpr y.val.property⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      continuous_toFun :=
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _ }
  have hK_lie := hG'.isClosed_subgroup hK.isClosed
  have hker_closed : IsClosed (φ.ker : Set K) := isClosed_singleton.preimage hφ_cont
  rw [lieDim_eq_add_quotient hK_lie φ.ker hker_closed, lieDim_congr eqKer, lieDim_congr eqQuot]

/-- **Additivity of `CommGroup.freeRank (FundamentalGroup · 1)` over connected closed normal
subgroups**. -/
@[megatheorem_corollary]
theorem freeRank_fundamentalGroup_eq_add_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G] (H : Subgroup G)
    [H.Normal] (hH : IsClosed (H : Set G)) [hpH : ConnectedSpace H] :
    let _ : Group.FG (FundamentalGroup G 1) :=
      (cartan_exact_fundamentalGroup_normal_quotient G hG).1
    let _ : Group.FG (FundamentalGroup H 1) :=
      (cartan_exact_fundamentalGroup_normal_quotient H (hG.isClosed_subgroup hH)).1
    let _ : ConnectedSpace (G ⧸ H) :=
      (QuotientGroup.mk'_surjective H).connectedSpace continuous_quotient_mk'
    let _ : Group.FG (FundamentalGroup (G ⧸ H) 1) :=
      (cartan_exact_fundamentalGroup_normal_quotient (G ⧸ H)
        (IsFiniteDimRealLieGroup.quotient_normal hG H hH)).1
    CommGroup.freeRank (FundamentalGroup G 1) =
      CommGroup.freeRank (FundamentalGroup H 1) +
        CommGroup.freeRank (FundamentalGroup (G ⧸ H) 1) := by
  intro _ _ _ _
  obtain ⟨hinj, hsurj, hex⟩ := (cartan_exact_fundamentalGroup_normal_quotient G hG).2 H hH hpH
  exact freeRank_eq_add_of_shortExact (fundamentalGroupHom H.subtype continuous_subtypeVal)
    (fundamentalGroupHom (QuotientGroup.mk' H) continuous_quotient_mk') hinj hsurj hex

private theorem freeRank_fundamentalGroup_multiplicative_real
    (hFG : Group.FG (FundamentalGroup (Multiplicative ℝ) 1)) :
    @CommGroup.freeRank (FundamentalGroup (Multiplicative ℝ) 1) _ hFG = 0 := by
  let _ := hFG
  let e : Multiplicative ℝ ≃ₜ ℝ :=
    { Multiplicative.toAdd with
      continuous_toFun := continuous_toAdd, continuous_invFun := continuous_ofAdd }
  let eq1 : FundamentalGroup (Multiplicative ℝ) 1 ≃* FundamentalGroup ℝ 0 :=
    FundamentalGroup.homeomorphMulEquivOfEq e rfl
  have _ : Subsingleton (FundamentalGroup (Multiplicative ℝ) 1) := eq1.toEquiv.subsingleton
  exact @CommGroup.freeRank_eq_zero_of_finite (FundamentalGroup (Multiplicative ℝ) 1) _ _
private theorem freeRank_fundamentalGroup_circle (hFG : Group.FG (FundamentalGroup Circle 1)) :
    @CommGroup.freeRank (FundamentalGroup Circle 1) _ hFG = 1 := by
  let _ := hFG
  have _ : Group.FG (Multiplicative ℤ) := Group.fg_of_surjective
    (f := (Circle.fundamentalGroupMulEquiv 1).toMonoidHom)
    (Circle.fundamentalGroupMulEquiv 1).surjective
  rw [CommGroup.freeRank_congr (Circle.fundamentalGroupMulEquiv 1),
    ← (finite_and_finrank_rat_tensor_eq_freeRank (Multiplicative ℤ)).2]
  let b1 : Module.Basis (Fin 1) ℤ (Additive (Multiplicative ℤ)) :=
    Module.Basis.singleton (Fin 1) ℤ
  rw [Module.finrank_eq_card_basis (b1.baseChange ℚ), Fintype.card_fin]

@[megatheorem_corollary]
private theorem maxCompactDim_eq_freeRank_of_lieDim (d : ℕ) :
    ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      IsFiniteDimRealLieGroup G → ∀ [ConnectedSpace G] [Group.IsSolvable G], lieDim G = d →
      ∀ [Group.FG (FundamentalGroup G 1)],
        maxCompactDim G = CommGroup.freeRank (FundamentalGroup G 1) := by
  induction d with
  | zero =>
      intro G _ _ _ hG _ _ hd _
      have _ : Subsingleton G := subsingleton_of_lieDim_eq_zero_of_connected hG hd
      have _ : Subsingleton (FundamentalGroup G 1) := inferInstance
      rw [maxCompactDim_subsingleton,
        @CommGroup.freeRank_eq_zero_of_finite (FundamentalGroup G 1) _ _]
  | succ d ih =>
      intro G _ _ _ hG _ _ hd _
      obtain ⟨H, hHn, hHcl, hHconn, hHsolv, _, hdimQ, hdimG⟩ :=
        exists_closed_normal_connected_codim_one_of_isSolvable hG (by omega)
      let _ := hHn; let _ := hHconn; let _ := hHsolv
      have hH_lie := hG.isClosed_subgroup hHcl
      have hQ_lie := IsFiniteDimRealLieGroup.quotient_normal hG H hHcl
      have _ : ConnectedSpace (G ⧸ H) :=
        (QuotientGroup.mk'_surjective H).connectedSpace continuous_quotient_mk'
      have _ : Group.FG (FundamentalGroup H 1) :=
        (cartan_exact_fundamentalGroup_normal_quotient H hH_lie).1
      have _ : Group.FG (FundamentalGroup (G ⧸ H) 1) :=
        (cartan_exact_fundamentalGroup_normal_quotient (G ⧸ H) hQ_lie).1
      have hadd_pi1 : CommGroup.freeRank (FundamentalGroup G 1) =
          CommGroup.freeRank (FundamentalGroup H 1) +
            CommGroup.freeRank (FundamentalGroup (G ⧸ H) 1) := by
        obtain ⟨hinj, hsurj, hex⟩ :=
          (cartan_exact_fundamentalGroup_normal_quotient G hG).2 H hHcl inferInstance
        exact freeRank_eq_add_of_shortExact (fundamentalGroupHom H.subtype continuous_subtypeVal)
          (fundamentalGroupHom (QuotientGroup.mk' H) continuous_quotient_mk') hinj hsurj hex
      have hIH := ih hH_lie (by omega)
      have hQ_eq : maxCompactDim (G ⧸ H) = CommGroup.freeRank (FundamentalGroup (G ⧸ H) 1) := by
        rcases nonempty_continuousMulEquiv_real_or_circle_of_lieDim_eq_one hQ_lie hdimQ with
          hR | hC
        · obtain ⟨eR⟩ := hR
          have hFG_R : Group.FG (FundamentalGroup (Multiplicative ℝ) 1) :=
            Group.fg_of_surjective (f := (fundamentalGroupMulEquiv eR).toMonoidHom)
              (fundamentalGroupMulEquiv eR).surjective
          let _ := hFG_R
          rw [maxCompactDim_congr eR, maxCompactDim_multiplicative_real,
            CommGroup.freeRank_congr (fundamentalGroupMulEquiv eR),
            freeRank_fundamentalGroup_multiplicative_real hFG_R]
        · obtain ⟨eC⟩ := hC
          have hFG_C : Group.FG (FundamentalGroup Circle 1) :=
            Group.fg_of_surjective (f := (fundamentalGroupMulEquiv eC).toMonoidHom)
              (fundamentalGroupMulEquiv eC).surjective
          let _ := hFG_C
          rw [maxCompactDim_congr eC, maxCompactDim_circle,
            CommGroup.freeRank_congr (fundamentalGroupMulEquiv eC),
            freeRank_fundamentalGroup_circle hFG_C]
      rw [maxCompactDim_eq_add_quotient hG H hHcl, hadd_pi1, hIH, hQ_eq]

/-- **Maximal-compact dimension of a connected solvable Lie group equals the free rank of
`π₁`**. -/
@[megatheorem_corollary]
theorem maxCompactDim_eq_freeRank_fundamentalGroup_of_isSolvable {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hG : IsFiniteDimRealLieGroup G)
    [ConnectedSpace G] [Group.IsSolvable G] :
    let _ : Group.FG (FundamentalGroup G 1) :=
      (cartan_exact_fundamentalGroup_normal_quotient G hG).1
    maxCompactDim G = CommGroup.freeRank (FundamentalGroup G 1) := by
  intro _; exact maxCompactDim_eq_freeRank_of_lieDim (lieDim G) hG rfl

/-- Every simply connected solvable finite-dimensional real Lie group `G` has
`maxCompactDim G = 0`. -/
@[megatheorem_corollary]
theorem maxCompactDim_eq_zero_of_simplyConnected_isSolvable {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hG : IsFiniteDimRealLieGroup G)
    [SimplyConnectedSpace G] [Group.IsSolvable G] : maxCompactDim G = 0 := by
  have _ : Group.FG (FundamentalGroup G 1) :=
    (cartan_exact_fundamentalGroup_normal_quotient G hG).1
  rw [maxCompactDim_eq_freeRank_of_lieDim (lieDim G) hG rfl]
  exact @CommGroup.freeRank_eq_zero_of_finite (FundamentalGroup G 1) _ _

/-- **Maximal compact structure of connected nilpotent Lie groups**: every compact subgroup is
central, `G` has a unique maximal compact subgroup `K`, and `lieDim (G ⧸ K) = lieDim G -
maxCompactDim G`. -/
@[megatheorem_corollary]
theorem isCentral_of_isCompact_of_isNilpotent {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsFiniteDimRealLieGroup G) [ConnectedSpace G] [Group.IsNilpotent G] :
    (∀ K : Subgroup G, IsCompact (K : Set G) → K ≤ Subgroup.center G) ∧
    (∃ K : Subgroup G, K.IsMaximalCompact ∧ K ≤ Subgroup.center G ∧
      ∀ L : Subgroup G, L.IsMaximalCompact → L = K) ∧
    (∀ (K : Subgroup G) [K.Normal], K.IsMaximalCompact →
      lieDim (G ⧸ K) = lieDim G - maxCompactDim G) := by
  have _ : T2Space G := hG.1
  obtain ⟨⟨K₀, hK₀⟩, _, hconj⟩ := malcev_iwasawa_exists_conjugate_maxCompact G hG
  have hK₀_cent : K₀ ≤ Subgroup.center G := le_center_of_isCompact_of_isNilpotent hG hK₀.isCompact
  refine ⟨fun _ hK ↦ le_center_of_isCompact_of_isNilpotent hG hK,
    ⟨K₀, hK₀, hK₀_cent, fun L hL ↦ ?_⟩, fun K _ hK ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := hconj K₀ L hK₀ hL
    ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine ⟨?_, fun hx ↦ ⟨x, hx, ?_⟩⟩
    · rintro ⟨k, hk, rfl⟩
      rwa [Subgroup.mem_center_iff.mp (hK₀_cent hk) g, mul_inv_cancel_right]
    · rw [Subgroup.mem_center_iff.mp (hK₀_cent hx) g, mul_inv_cancel_right]
  · have hdim := lieDim_eq_add_quotient hG K hK.isClosed
    have hm := maxCompactDim_eq_lieDim_of_isMaximalCompact hG hK; omega

end TopologicalGroup
