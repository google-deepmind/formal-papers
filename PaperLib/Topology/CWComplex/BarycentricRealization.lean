module

public import PaperLib.Topology.CWComplex.RegularCW
public import Mathlib.Topology.CWComplex.Classical.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import PaperLib.Topology.CWComplex.SubcomplexLattice
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex

/-!
# Barycentric Realization of Finite Regular CW Complexes

Pure-proof under standard Lean axioms that every finite regular CW complex `C` in a Hausdorff
space is homeomorphic to the
geometric realization of the order complex of its face poset `FacePoset C`, together with the order
isomorphism and order-complex realization bridge identifying `Set.Ioo (⊥ : WithTop (WithBot P)) ⊤`
with `P`, and domain-authentic `[Nontrivial]` positive and negative sharpness witnesses.

## Main declarations

- `Order.iooWithTopWithBotOrderIso`: canonical order isomorphism
  `Set.Ioo (⊥ : WithTop (WithBot P)) ⊤ ≃o P` for any partial order `P`.
- `Order.orderComplexHomeomorphOfOrderIso`: canonical homeomorphism
  `(orderComplex P).Realization ≃ₜ (orderComplex Q).Realization` induced by `P ≃o Q`.
- `Order.orderComplexIooWithTopWithBotHomeomorph`: canonical homeomorphism
  `(orderComplex (Set.Ioo (⊥ : WithTop (WithBot P)) ⊤)).Realization ≃ₜ`
  `(orderComplex P).Realization`.
- `Topology.CWComplex.nonempty_homeomorph_realization_orderComplex`: every finite Hausdorff regular
  CW complex `C` is homeomorphic to `(orderComplex (FacePoset C)).Realization`, proved by induction
  on finite lower sets of `FacePoset C` using quotient-cone radial extension.
- `Topology.CWComplex.nonempty_homeomorph_realization_orderComplex_iooWithTopWithBot`: bridge
  identifying `C` with the realization of the order complex of the proper part
  `Set.Ioo (⊥ : WithTop (WithBot (FacePoset C))) ⊤`.
- `Topology.CWComplex.nonempty_homeomorph_realization_orderComplex_unitInterval`: domain-authentic
  `[Nontrivial]` positive witness on `Icc (0 : ℝ) 1`.
- `Topology.CWComplex.not_nonempty_homeomorph_realization_orderComplex_unitCircle`: domain-authentic
  `[Nontrivial]` negative sharpness witness showing regularity cannot be dropped on `S¹` with its
  minimal CW decomposition (`TauCeti.sphereCWComplex`), even when `HasCellClosureProperty` holds.

## References

* Huanchen Bao, Xuhua He, *Product structure and regularity theorem for totally nonnegative flag
  varieties*, arXiv:2203.02137 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open AbstractSimplicialComplex Function Metric Set TauCeti.AbstractSimplicialComplex

/-! ### 1. Proper-Part Bridge for `WithTop (WithBot P)` and Order-Complex Realizations -/

namespace Order

section WithTopWithBotBridge

variable (P : Type*) [PartialOrder P]

/-- Canonical order isomorphism identifying the open interval
`Set.Ioo (⊥ : WithTop (WithBot P)) ⊤` of proper elements in `WithTop (WithBot P)` with `P`. -/
def iooWithTopWithBotOrderIso : Set.Ioo (⊥ : WithTop (WithBot P)) ⊤ ≃o P where
  toFun x :=
    WithBot.unbot (WithTop.untop x.val x.property.2.ne) fun h ↦
      x.property.1.ne' (by rw [← WithTop.coe_untop x.val x.property.2.ne, h]; exact WithTop.coe_bot)
  invFun p :=
    ⟨((p : WithBot P) : WithTop (WithBot P)),
      by rw [← WithTop.coe_bot]; exact WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe p),
      WithTop.coe_lt_top _⟩
  left_inv x := by
    ext
    dsimp only
    rw [WithBot.coe_unbot, WithTop.coe_untop]
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    change WithBot.unbot (WithTop.untop x.val x.property.2.ne) _ ≤
        WithBot.unbot (WithTop.untop y.val y.property.2.ne) _ ↔ x.val ≤ y.val
    rw [← WithBot.coe_le_coe, WithBot.coe_unbot, WithBot.coe_unbot,
      ← WithTop.coe_le_coe, WithTop.coe_untop, WithTop.coe_untop]

@[simp, grind =]
theorem iooWithTopWithBotOrderIso_apply_coe (p : P)
    (hp : ((p : WithBot P) : WithTop (WithBot P)) ∈ Set.Ioo (⊥ : WithTop (WithBot P)) ⊤) :
    iooWithTopWithBotOrderIso P ⟨((p : WithBot P) : WithTop (WithBot P)), hp⟩ = p := by
  rfl

@[simp, grind =]
theorem coe_iooWithTopWithBotOrderIso_symm_apply (p : P) :
    ((iooWithTopWithBotOrderIso P).symm p : WithTop (WithBot P)) =
      ((p : WithBot P) : WithTop (WithBot P)) := by
  rfl

@[simp, grind =]
theorem coe_iooWithTopWithBotOrderIso_apply (x : Set.Ioo (⊥ : WithTop (WithBot P)) ⊤) :
    (((iooWithTopWithBotOrderIso P x : P) : WithBot P) : WithTop (WithBot P)) = x.val :=
  congrArg Subtype.val ((iooWithTopWithBotOrderIso P).symm_apply_apply x)

end WithTopWithBotBridge

section OrderComplexFunctoriality

variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]

/-- An order isomorphism `e : P ≃o Q` induces a canonical homeomorphism between the geometric
realizations of `orderComplex P` and `orderComplex Q`. -/
def orderComplexHomeomorphOfOrderIso (e : P ≃o Q) :
    (orderComplex P).Realization ≃ₜ (orderComplex Q).Realization := by
  classical
  let f : P →o Q := ⟨e, e.monotone⟩
  let g : Q →o P := ⟨e.symm, e.symm.monotone⟩
  have hgf :
      (orderComplexMap g).comp (orderComplexMap f) =
        PreAbstractSimplicialComplex.SimplicialMap.id
          (orderComplex P).toPreAbstractSimplicialComplex := by
    rw [← orderComplexMap_comp]
    have hcomp : g.comp f = OrderHom.id := by
      ext p; exact e.symm_apply_apply p
    rw [hcomp, orderComplexMap_id]
  have hfg :
      (orderComplexMap f).comp (orderComplexMap g) =
        PreAbstractSimplicialComplex.SimplicialMap.id
          (orderComplex Q).toPreAbstractSimplicialComplex := by
    rw [← orderComplexMap_comp]
    have hcomp : f.comp g = OrderHom.id := by
      ext q; exact e.apply_symm_apply q
    rw [hcomp, orderComplexMap_id]
  exact (orderComplexMap f).realizationHomeomorph (orderComplexMap g) hgf hfg

@[simp, grind =]
theorem orderComplexHomeomorphOfOrderIso_val (e : P ≃o Q) (x : (orderComplex P).Realization) :
    (orderComplexHomeomorphOfOrderIso e x : Q →₀ ℝ) = Finsupp.mapDomain e x.val := by
  classical
  simp only [orderComplexHomeomorphOfOrderIso,
    PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap]
  rfl

@[simp, grind =]
theorem orderComplexHomeomorphOfOrderIso_symm_val (e : P ≃o Q) (y : (orderComplex Q).Realization) :
    ((orderComplexHomeomorphOfOrderIso e).symm y : P →₀ ℝ) = Finsupp.mapDomain e.symm y.val := by
  classical
  simp only [orderComplexHomeomorphOfOrderIso,
    PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_symm_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap]
  rfl

@[simp, grind =]
theorem orderComplexHomeomorphOfOrderIso_vertex (e : P ≃o Q) (p : P) :
    orderComplexHomeomorphOfOrderIso e (vertex (orderComplex P) p) =
      vertex (orderComplex Q) (e p) := by
  apply Subtype.ext
  rw [orderComplexHomeomorphOfOrderIso_val, vertex_val, vertex_val, Finsupp.mapDomain_single]

@[simp]
theorem orderComplexHomeomorphOfOrderIso_refl :
    orderComplexHomeomorphOfOrderIso (OrderIso.refl P) =
      Homeomorph.refl (orderComplex P).Realization := by
  ext x p
  simp [Finsupp.mapDomain_id]

@[simp]
theorem orderComplexHomeomorphOfOrderIso_trans (e₁ : P ≃o Q) (e₂ : Q ≃o R) :
    orderComplexHomeomorphOfOrderIso (e₁.trans e₂) =
      (orderComplexHomeomorphOfOrderIso e₁).trans (orderComplexHomeomorphOfOrderIso e₂) := by
  ext x r
  simp only [Homeomorph.trans_apply, orderComplexHomeomorphOfOrderIso_val, OrderIso.coe_trans,
    Finsupp.mapDomain_comp]

end OrderComplexFunctoriality

section WithTopWithBotRealization

/-- Canonical homeomorphism between the geometric realizations of the order complex of the proper
part `Set.Ioo (⊥ : WithTop (WithBot P)) ⊤` and the order complex of `P`. -/
def orderComplexIooWithTopWithBotHomeomorph (P : Type*) [PartialOrder P] :
    (orderComplex (Set.Ioo (⊥ : WithTop (WithBot P)) ⊤)).Realization ≃ₜ
      (orderComplex P).Realization :=
  orderComplexHomeomorphOfOrderIso (iooWithTopWithBotOrderIso P)

@[simp, grind =]
theorem orderComplexIooWithTopWithBotHomeomorph_val (P : Type*) [PartialOrder P]
    (x : (orderComplex (Set.Ioo (⊥ : WithTop (WithBot P)) ⊤)).Realization) :
    (orderComplexIooWithTopWithBotHomeomorph P x : P →₀ ℝ) =
      Finsupp.mapDomain (iooWithTopWithBotOrderIso P) x.val :=
  orderComplexHomeomorphOfOrderIso_val (iooWithTopWithBotOrderIso P) x

@[simp, grind =]
theorem orderComplexIooWithTopWithBotHomeomorph_symm_val (P : Type*) [PartialOrder P]
    (y : (orderComplex P).Realization) :
    ((orderComplexIooWithTopWithBotHomeomorph P).symm y :
        Set.Ioo (⊥ : WithTop (WithBot P)) ⊤ →₀ ℝ) =
      Finsupp.mapDomain (iooWithTopWithBotOrderIso P).symm y.val :=
  orderComplexHomeomorphOfOrderIso_symm_val (iooWithTopWithBotOrderIso P) y

@[simp, grind =]
theorem orderComplexIooWithTopWithBotHomeomorph_vertex (P : Type*) [PartialOrder P]
    (x : Set.Ioo (⊥ : WithTop (WithBot P)) ⊤) :
    orderComplexIooWithTopWithBotHomeomorph P (vertex _ x) =
      vertex (orderComplex P) (iooWithTopWithBotOrderIso P x) :=
  orderComplexHomeomorphOfOrderIso_vertex (iooWithTopWithBotOrderIso P) x

end WithTopWithBotRealization

end Order

/-! ### 2. Barycentric Realization of Finite Hausdorff Regular CW Complexes -/

namespace Topology.CWComplex

section SubcomplexHelpers

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- The subcomplex of `orderComplex (FacePoset C)` spanned by a finite set of faces `S`. -/
private def subPrecomplex (S : Finset (FacePoset C)) :
    PreAbstractSimplicialComplex (FacePoset C) where
  faces := {σ | σ ∈ orderComplex (FacePoset C) ∧ σ ⊆ S}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨(orderComplex (FacePoset C)).isRelLowerSet_faces.prop_of_mem hσ.1,
      fun _ hsub hne ↦
        ⟨(orderComplex (FacePoset C)).isRelLowerSet_faces.mem_of_le hσ.1 hsub hne,
          hsub.trans hσ.2⟩⟩

private lemma subPrecomplex_le (S : Finset (FacePoset C)) :
    subPrecomplex S ≤ (orderComplex (FacePoset C)).toPreAbstractSimplicialComplex :=
  fun _ h ↦ h.1

private lemma finite_faces_subPrecomplex (S : Finset (FacePoset C)) :
    (subPrecomplex S).faces.Finite :=
  S.powerset.finite_toSet.subset fun _ h ↦ Finset.mem_powerset.mpr h.2

/-- Points of `|Δ(FacePoset C)|` whose barycentric support is contained in `S`. -/
private def subK (S : Finset (FacePoset C)) : Set (orderComplex (FacePoset C)).Realization :=
  {y | y.val.support ⊆ S}

/-- Union of closed cells indexed by `S`. -/
private def subC (S : Finset (FacePoset C)) : Set X :=
  ⋃ e ∈ S, e.closedCell

private lemma subK_eq_setOf_mem_subPrecomplex (S : Finset (FacePoset C)) :
    subK S = {y : (orderComplex (FacePoset C)).Realization | y.val.support ∈ subPrecomplex S} := by
  ext y
  exact ⟨fun h ↦ ⟨support_mem _ y, h⟩, fun h ↦ h.2⟩

private lemma isClosed_subK (S : Finset (FacePoset C)) : IsClosed (subK S) := by
  rw [subK_eq_setOf_mem_subPrecomplex]
  exact isClosed_setOf_support_mem (subPrecomplex_le S)

private lemma isCompact_subK (S : Finset (FacePoset C)) : IsCompact (subK S) := by
  rw [subK_eq_setOf_mem_subPrecomplex]
  exact (orderComplex (FacePoset C)).isCompact_setOf_support_mem (subPrecomplex_le S)
    (finite_faces_subPrecomplex S)

private lemma subK_mono {S T : Finset (FacePoset C)} (h : S ⊆ T) : subK S ⊆ subK T :=
  fun _ hy ↦ hy.trans h

private lemma subC_mono {S T : Finset (FacePoset C)} (h : S ⊆ T) : subC S ⊆ subC T :=
  biUnion_subset_biUnion_left (Finset.coe_subset.mpr h)

/-- Principal lower ideal `Iic e` as a `Finset`. -/
private def iicFinset (e : FacePoset C) : Finset (FacePoset C) :=
  (RelCWComplex.FacePoset.finite_Iic e).toFinset

/-- Strict principal lower ideal `Iio e` as a `Finset`. -/
private def iioFinset (e : FacePoset C) : Finset (FacePoset C) :=
  (RelCWComplex.FacePoset.finite_Iio e).toFinset

private lemma mem_iicFinset {a e : FacePoset C} : a ∈ iicFinset e ↔ a ≤ e :=
  Finite.mem_toFinset _

private lemma mem_iioFinset {a e : FacePoset C} : a ∈ iioFinset e ↔ a < e :=
  Finite.mem_toFinset _

private lemma iioFinset_subset_iicFinset (e : FacePoset C) : iioFinset e ⊆ iicFinset e :=
  fun _ h ↦ mem_iicFinset.mpr (mem_iioFinset.mp h).le

private lemma notMem_iioFinset_self (e : FacePoset C) : e ∉ iioFinset e :=
  fun h ↦ (mem_iioFinset.mp h).ne rfl

private lemma mem_iicFinset_self (e : FacePoset C) : e ∈ iicFinset e :=
  mem_iicFinset.mpr le_rfl

private lemma exists_max_of_mem_orderComplex {σ : Finset (FacePoset C)}
    (hσ : σ ∈ orderComplex (FacePoset C)) :
    ∃ m ∈ σ, ∀ b ∈ σ, b ≤ m := by
  obtain ⟨hne, hchain⟩ := mem_orderComplex_iff.mp hσ
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image σ (fun a ↦ a.dim) hne
  refine ⟨m, hm, fun b hb ↦ ?_⟩
  rcases hchain.total (Finset.mem_coe.mpr hb) (Finset.mem_coe.mpr hm) with hbm | hmb
  · exact hbm
  · have hdim : m.dim = b.dim := le_antisymm (RelCWComplex.FacePoset.dim_le_of_le hmb) (hmax b hb)
    exact (RelCWComplex.FacePoset.eq_of_le_of_dim_eq hmb hdim).symm.le

/-- Cone map `unitInterval × subK (iioFinset e) → subK (iicFinset e)` sending `(t, z)` to
`(1 - t) • vertex e + t • z`. At `t = 0` this is the cone apex `vertex e`; at `t = 1` it is `z`. -/
private def coneMap (e : FacePoset C) (p : unitInterval × subK (iioFinset e)) :
    subK (iicFinset e) := by
  classical
  let w : FacePoset C →₀ ℝ :=
    (1 - (p.1 : ℝ)) • Finsupp.single e 1 + (p.1 : ℝ) • p.2.val.val
  have hnn : ∀ a, 0 ≤ w a := fun a ↦ by
    simp only [w, add_apply, smul_apply, smul_eq_mul]
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.property.2) ?_)
      (mul_nonneg p.1.property.1 (Realization.nonneg _ p.2.val a))
    by_cases h : e = a <;> simp [h]
  have hsum : w.sum (fun _ r ↦ r) = 1 := by
    have h1 : ((1 - (p.1 : ℝ)) • Finsupp.single e (1 : ℝ)).sum (fun _ r ↦ r) = 1 - (p.1 : ℝ) := by
      rw [Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_single_index (by simp)]
      simp
    have h2 : ((p.1 : ℝ) • p.2.val.val).sum (fun _ r ↦ r) = (p.1 : ℝ) := by
      rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
      simp only [smul_eq_mul, Finsupp.sum, ← Finset.mul_sum]
      rw [show ∑ a ∈ p.2.val.val.support, p.2.val.val a = p.2.val.val.sum (fun _ r ↦ r) from rfl,
        Realization.sum_eq_one, mul_one]
    rw [show w.sum (fun _ r ↦ r) =
        ((1 - (p.1 : ℝ)) • Finsupp.single e (1 : ℝ)).sum (fun _ r ↦ r) +
          ((p.1 : ℝ) • p.2.val.val).sum (fun _ r ↦ r) from
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), h1, h2]
    ring
  have hsupp_sub : w.support ⊆ insert e p.2.val.val.support := fun a ha ↦ by
    rw [Finsupp.mem_support_iff] at ha
    by_contra hnot
    simp only [Finset.mem_insert, not_or, Finsupp.mem_support_iff, not_not] at hnot
    apply ha
    simp only [w, add_apply, smul_apply, smul_eq_mul,
      Finsupp.single_eq_of_ne hnot.1, hnot.2, mul_zero, add_zero]
  have hsupp_ne : w.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
    rw [h0] at hsum; simp at hsum
  have hchain_ins : IsChain (· ≤ ·) ((insert e p.2.val.val.support : Finset (FacePoset C)) :
      Set (FacePoset C)) := by
    intro a ha b hb _
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact Or.inl le_rfl
    · exact Or.inr (mem_iioFinset.mp (p.2.property hb)).le
    · exact Or.inl (mem_iioFinset.mp (p.2.property ha)).le
    · exact (mem_orderComplex_iff.mp (support_mem _ p.2.val)).2.total
        (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
  have hmem_space : w ∈ (standardGeometricComplex (orderComplex (FacePoset C))).space :=
    TauCeti.mem_standardGeometricComplex_space_iff.mpr
      ⟨hnn, hsum, mem_orderComplex_iff.mpr
        ⟨hsupp_ne, hchain_ins.mono (Finset.coe_subset.mpr hsupp_sub)⟩⟩
  have hsupp_iic : w.support ⊆ iicFinset e :=
    hsupp_sub.trans (Finset.insert_subset_iff.mpr
      ⟨mem_iicFinset_self e, p.2.property.trans (iioFinset_subset_iicFinset e)⟩)
  exact ⟨⟨w, hmem_space⟩, hsupp_iic⟩

private lemma coneMap_val (e : FacePoset C) (p : unitInterval × subK (iioFinset e)) :
    (coneMap e p).val.val = (1 - (p.1 : ℝ)) • Finsupp.single e 1 + (p.1 : ℝ) • p.2.val.val :=
  rfl

private lemma coneMap_zero (e : FacePoset C) (z : subK (iioFinset e)) :
    (coneMap e (0, z)).val = vertex (orderComplex (FacePoset C)) e := by
  apply Subtype.ext
  simp [coneMap_val]

private lemma coneMap_one (e : FacePoset C) (z : subK (iioFinset e)) :
    (coneMap e (1, z)).val = z.val := by
  apply Subtype.ext
  simp [coneMap_val]

private lemma coneMap_apply_self (e : FacePoset C) (p : unitInterval × subK (iioFinset e)) :
    (coneMap e p).val.val e = 1 - (p.1 : ℝ) := by
  have hz : p.2.val.val e = 0 :=
    Finsupp.notMem_support_iff.mp fun h ↦ notMem_iioFinset_self e (p.2.property h)
  simp [coneMap_val, hz]

private lemma continuous_coneMap (e : FacePoset C) : Continuous (coneMap e) := by
  rw [((orderComplex (FacePoset C)).isClosedEmbedding_realization_coe_restrict
    (isCompact_subK (iicFinset e))).isInducing.continuous_iff]
  refine continuous_pi fun a ↦ ?_
  have hcoord : Continuous (fun p : unitInterval × subK (iioFinset e) ↦ p.2.val.val a) :=
    ((continuous_apply a).comp (continuous_realization_coe (orderComplex (FacePoset C)))).comp
      (continuous_subtypeVal.comp continuous_snd)
  have ht : Continuous (fun p : unitInterval × subK (iioFinset e) ↦ (p.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  have hcont : Continuous (fun p : unitInterval × subK (iioFinset e) ↦
      (1 - (p.1 : ℝ)) * Finsupp.single e (1 : ℝ) a + (p.1 : ℝ) * p.2.val.val a) :=
    ((continuous_const.sub ht).mul continuous_const).add (ht.mul hcoord)
  exact hcont.congr fun p ↦ by
    simp only [Function.comp_apply, coneMap_val, add_apply, smul_apply, smul_eq_mul]

private lemma coneMap_eq_iff (e : FacePoset C) (p₁ p₂ : unitInterval × subK (iioFinset e)) :
    coneMap e p₁ = coneMap e p₂ ↔ (p₁.1 = 0 ∧ p₂.1 = 0) ∨ p₁ = p₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hval : (coneMap e p₁).val.val = (coneMap e p₂).val.val := congrArg (fun x ↦ x.val.val) h
    have ht_eq : p₁.1 = p₂.1 := Subtype.ext <| by
      have he := congrArg (fun f : FacePoset C →₀ ℝ ↦ f e) hval
      rw [coneMap_apply_self, coneMap_apply_self] at he
      linarith
    by_cases ht0 : p₁.1 = 0
    · exact Or.inl ⟨ht0, ht_eq.symm.trans ht0⟩
    · refine Or.inr (Prod.ext ht_eq (Subtype.ext (Subtype.ext (Finsupp.ext fun a ↦ ?_))))
      by_cases hae : a = e
      · subst hae
        have h1 : p₁.2.val.val a = 0 :=
          Finsupp.notMem_support_iff.mp fun hm ↦ notMem_iioFinset_self a (p₁.2.property hm)
        have h2 : p₂.2.val.val a = 0 :=
          Finsupp.notMem_support_iff.mp fun hm ↦ notMem_iioFinset_self a (p₂.2.property hm)
        rw [h1, h2]
      · have ha := congrArg (fun f : FacePoset C →₀ ℝ ↦ f a) hval
        simp only [coneMap_val, add_apply, smul_apply, smul_eq_mul, ht_eq] at ha
        rw [Finsupp.single_eq_of_ne hae, mul_zero, zero_add, zero_add] at ha
        have htne : (p₂.1 : ℝ) ≠ 0 := fun h0 ↦ ht0 (ht_eq.trans (Subtype.ext h0))
        exact mul_left_cancel₀ htne ha
  · rcases h with ⟨h1, h2⟩ | rfl
    · apply Subtype.ext
      rw [show p₁ = (0, p₁.2) from Prod.ext h1 rfl, show p₂ = (0, p₂.2) from Prod.ext h2 rfl,
        coneMap_zero, coneMap_zero]
    · rfl

private lemma surjective_coneMap (e : FacePoset C) (hne : (subK (iioFinset e)).Nonempty) :
    Surjective (coneMap e) := by
  classical
  intro y
  set c : ℝ := y.val.val e
  have hc0 : 0 ≤ c := Realization.nonneg _ y.val e
  have hc1 : c ≤ 1 := Realization.le_one _ y.val e
  by_cases hce : c = 1
  · obtain ⟨z₀, hz₀⟩ := hne
    refine ⟨(0, ⟨z₀, hz₀⟩), Subtype.ext ?_⟩
    rw [coneMap_zero]
    exact ((Realization.eq_vertex_iff _ y.val e).mpr hce).symm
  · have hclt : c < 1 := lt_of_le_of_ne hc1 hce
    set t : ℝ := 1 - c
    have htpos : 0 < t := sub_pos.mpr hclt
    have htle : t ≤ 1 := by linarith
    let tI : unitInterval := ⟨t, htpos.le, htle⟩
    let u : FacePoset C →₀ ℝ := t⁻¹ • y.val.val.erase e
    have hunn : ∀ a, 0 ≤ u a := fun a ↦ by
      simp only [u, smul_apply, smul_eq_mul]
      refine mul_nonneg (inv_nonneg.mpr htpos.le) ?_
      by_cases ha : a = e
      · simp [ha]
      · simpa [Finsupp.erase_ne ha] using Realization.nonneg _ y.val a
    have husum : u.sum (fun _ r ↦ r) = 1 := by
      have herase := Finsupp.add_sum_erase' y.val.val e (fun _ r ↦ r) (fun _ ↦ rfl)
      rw [Realization.sum_eq_one] at herase
      have hsub : (y.val.val.erase e).sum (fun _ r ↦ r) = t := by
        change y.val.val e + (y.val.val.erase e).sum (fun _ r ↦ r) = 1 at herase
        linarith
      have hmul : u.sum (fun _ r ↦ r) = t⁻¹ * (y.val.val.erase e).sum (fun _ r ↦ r) := by
        dsimp only [u]
        rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
        simp only [smul_eq_mul, Finsupp.sum, ← Finset.mul_sum]
      rw [hmul, hsub, inv_mul_cancel₀ htpos.ne']
    have husupp_sub : u.support ⊆ y.val.val.support.erase e := fun a ha ↦ by
      rw [Finsupp.mem_support_iff] at ha
      rw [Finset.mem_erase]
      refine ⟨fun hae ↦ ha (by simp [u, hae]), Finsupp.mem_support_iff.mpr fun h0 ↦ ha ?_⟩
      by_cases hae : a = e
      · simp [u, hae]
      · simp [u, Finsupp.erase_ne hae, h0]
    have husupp_ne : u.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
      rw [h0] at husum; simp at husum
    have husupp_iio : u.support ⊆ iioFinset e := fun a ha ↦ by
      obtain ⟨hne', hmem⟩ := Finset.mem_erase.mp (husupp_sub ha)
      exact mem_iioFinset.mpr (lt_of_le_of_ne (mem_iicFinset.mp (y.property hmem)) hne')
    have hu_space : u ∈ (standardGeometricComplex (orderComplex (FacePoset C))).space :=
      TauCeti.mem_standardGeometricComplex_space_iff.mpr
        ⟨hunn, husum, mem_orderComplex_iff.mpr
          ⟨husupp_ne, (mem_orderComplex_iff.mp (support_mem _ y.val)).2.mono
            (Finset.coe_subset.mpr (husupp_sub.trans (Finset.erase_subset e _)))⟩⟩
    refine ⟨(tI, ⟨⟨u, hu_space⟩, husupp_iio⟩), Subtype.ext (Subtype.ext (Finsupp.ext fun a ↦ ?_))⟩
    by_cases hae : a = e
    · subst hae
      simp [coneMap_val, tI, t, c, u]
    · simp only [coneMap_val, add_apply, smul_apply, smul_eq_mul, tI, u,
        Finsupp.erase_ne hae]
      rw [Finsupp.single_eq_of_ne hae, mul_zero, zero_add, ← mul_assoc,
        mul_inv_cancel₀ htpos.ne', one_mul]

/-- Continuity of a map on a space covered by two closed subsets when its restrictions to both
subsets are continuous. -/
private lemma continuous_of_isClosed_union {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    {f : Y → Z} (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) : Continuous f := by
  rw [← continuousOn_univ, ← hAB]
  exact hfA.union_of_isClosed hfB hA hB

end SubcomplexHelpers

section LowerSetInduction

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

private lemma cellFrontier_eq_subC_iio [CWComplex.IsRegular C] (e : FacePoset C) :
    e.cellFrontier = subC (iioFinset e) := by
  refine subset_antisymm ?_ (iUnion₂_subset fun a ha ↦
    RelCWComplex.FacePoset.lt_iff_closedCell_subset_cellFrontier.mp (mem_iioFinset.mp ha))
  rw [IsRegular.cellFrontier_eq_iUnion_openCell]
  refine iUnion₂_subset fun a ha ↦ ?_
  rw [RelCWComplex.FacePoset.openCell_def]
  exact (RelCWComplex.openCell_subset_closedCell a.dim a.index).trans
    (by
      rw [← RelCWComplex.FacePoset.closedCell_def]
      exact subset_biUnion_of_mem (u := fun b : FacePoset C ↦ b.closedCell) (mem_iioFinset.mpr ha))

omit [T2Space X] in
/-- Extension of a boundary homeomorphism `φ_bd : subK (iioFinset e) ≃ₜ e.cellFrontier` to the
closed cell `e.closedCell`, agreeing with `φ_bd` on `subK (iioFinset e)`. -/
private lemma exists_cell_extension [CWComplex.IsRegular C] (e : FacePoset C)
    (φ_bd : subK (iioFinset e) ≃ₜ e.cellFrontier) :
    ∃ ψ : subK (iicFinset e) ≃ₜ e.closedCell,
      (∀ z : subK (iioFinset e),
        (ψ ⟨z.val, subK_mono (iioFinset_subset_iicFinset e) z.property⟩ : X) = (φ_bd z : X)) ∧
      (∀ y : subK (iicFinset e), (ψ y : X) ∈ e.cellFrontier ↔ y.val ∈ subK (iioFinset e)) := by
  classical
  rcases e with ⟨n, i⟩
  cases n with
  | zero =>
    let e : FacePoset C := ⟨0, i⟩
    have he_dim : e.dim = 0 := rfl
    have hiio_empty : iioFinset e = ∅ := by
      ext a
      simp only [mem_iioFinset, Finset.notMem_empty, iff_false]
      intro hlt
      have := RelCWComplex.FacePoset.dim_lt_of_lt hlt
      omega
    have hsubK_iio_empty : subK (iioFinset e) = ∅ := by
      ext y
      simp only [subK, hiio_empty, mem_ofPred_eq, Finset.subset_empty, mem_empty_iff_false,
        iff_false]
      exact (mem_orderComplex_iff.mp (support_mem _ y)).1.ne_empty
    have hfront_empty : e.cellFrontier = ∅ := by
      rw [RelCWComplex.FacePoset.cellFrontier_def]
      exact RelCWComplex.cellFrontier_zero_eq_empty
    have hsubK_eq : ∀ y : subK (iicFinset e), y.val = vertex (orderComplex (FacePoset C)) e := by
      intro y
      apply Realization.eq_vertex_of_support_eq
      refine Finset.Subset.antisymm (fun a ha ↦ Finset.mem_singleton.mpr ?_) ?_
      · have hle : a ≤ e := mem_iicFinset.mp (y.property ha)
        have ha_dim : a.dim = e.dim := by
          have := RelCWComplex.FacePoset.dim_le_of_le hle; omega
        exact RelCWComplex.FacePoset.eq_of_le_of_dim_eq hle ha_dim
      · obtain ⟨a, ha⟩ := (mem_orderComplex_iff.mp (support_mem _ y.val)).1
        have hle : a ≤ e := mem_iicFinset.mp (y.property ha)
        have ha_dim : a.dim = e.dim := by
          have := RelCWComplex.FacePoset.dim_le_of_le hle; omega
        rw [RelCWComplex.FacePoset.eq_of_le_of_dim_eq hle ha_dim] at ha
        exact Finset.singleton_subset_iff.mpr ha
    have hv_mem : vertex (orderComplex (FacePoset C)) e ∈ subK (iicFinset e) := by
      simp [subK, mem_iicFinset_self]
    have hK_sub : Subsingleton (subK (iicFinset e)) :=
      ⟨fun y₁ y₂ ↦ Subtype.ext ((hsubK_eq y₁).trans (hsubK_eq y₂).symm)⟩
    have hcl_sub : Subsingleton e.closedCell := by
      constructor
      rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
      rw [RelCWComplex.FacePoset.closedCell_def] at hx₁ hx₂
      rcases hx₁ with ⟨u₁, _, rfl⟩
      rcases hx₂ with ⟨u₂, _, rfl⟩
      exact Subtype.ext (congrArg (RelCWComplex.map (C := C) 0 i) (Subsingleton.elim u₁ u₂))
    obtain ⟨x₀, hx₀⟩ := RelCWComplex.openCell_nonempty (C := C) 0 i
    have hx₀_cl : x₀ ∈ e.closedCell := by
      rw [RelCWComplex.FacePoset.closedCell_def]
      exact RelCWComplex.openCell_subset_closedCell 0 i hx₀
    refine ⟨{ toFun := fun _ ↦ ⟨x₀, hx₀_cl⟩
              invFun := fun _ ↦ ⟨vertex _ e, hv_mem⟩
              left_inv := fun _ ↦ hK_sub.elim _ _
              right_inv := fun _ ↦ hcl_sub.elim _ _
              continuous_toFun := continuous_const
              continuous_invFun := continuous_const }, ?_, ?_⟩
    · intro z; exact (hsubK_iio_empty.subset z.property).elim
    · intro y
      change x₀ ∈ e.cellFrontier ↔ y.val ∈ subK (iioFinset e)
      have hnot : x₀ ∉ cellFrontier e.dim e.index :=
        (RelCWComplex.disjoint_openCell_cellFrontier 0 i).notMem_of_mem_left hx₀
      simp [hnot, hsubK_iio_empty]
  | succ k =>
    let e : FacePoset C := ⟨k + 1, i⟩
    have _ : Nontrivial (EuclideanSpace ℝ (Fin (k + 1))) := by
      refine ⟨⟨0, EuclideanSpace.single 0 1, fun h ↦ ?_⟩⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) ↦ v 0) h
      simp at h0
    have _ : CompactSpace (subK (iioFinset e)) :=
      isCompact_iff_compactSpace.mp (isCompact_subK (iioFinset e))
    let e_sph : subK (iioFinset e) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
      (φ_bd.trans (Homeomorph.setCongr (RelCWComplex.FacePoset.cellFrontier_def e))).trans
        (cellFrontierHomeomorphEuclidean (C := C) (k + 1) i).symm
    have hsubK_iio_ne : (subK (iioFinset e)).Nonempty := by
      let u : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single 0 1
      have hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by simp [u]
      exact ⟨(e_sph.symm ⟨u, hu⟩).val, (e_sph.symm ⟨u, hu⟩).property⟩
    let hcone : subK (iicFinset e) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
      homeomorphClosedBallOfQuotientCone e_sph (coneMap e) (continuous_coneMap e)
        (surjective_coneMap e hsubK_iio_ne) (coneMap_eq_iff e)
    let ψ : subK (iicFinset e) ≃ₜ e.closedCell :=
      (hcone.trans (closedCellHomeomorphEuclidean (C := C) (k + 1) i)).trans
        (Homeomorph.setCongr (RelCWComplex.FacePoset.closedCell_def e).symm)
    refine ⟨ψ, ?_, ?_⟩
    · intro z
      have hq1 : coneMap e (1, z) = ⟨z.val, subK_mono (iioFinset_subset_iicFinset e) z.property⟩ :=
        Subtype.ext (coneMap_one e z)
      have hcone_z : hcone ⟨z.val, subK_mono (iioFinset_subset_iicFinset e) z.property⟩ =
          ⟨(e_sph z : EuclideanSpace ℝ (Fin (k +
              1))), sphere_subset_closedBall (e_sph z).property⟩ := by
        apply Subtype.ext
        rw [← hq1, homeomorphClosedBallOfQuotientCone_apply]
        simp
      have hψ_val : (ψ ⟨z.val, subK_mono (iioFinset_subset_iicFinset e) z.property⟩ : X) =
          (closedCellHomeomorphEuclidean (C := C) (k + 1) i
            (hcone ⟨z.val, subK_mono (iioFinset_subset_iicFinset e) z.property⟩) : X) := rfl
      rw [hψ_val, hcone_z, RelCWComplex.coe_closedCellHomeomorphEuclidean_apply,
        RelCWComplex.coe_euclideanClosedBallHomeomorphClosedBall_apply,
        ← RelCWComplex.coe_euclideanSphereHomeomorphSphere_apply,
        ← RelCWComplex.coe_cellFrontierHomeomorphEuclidean_apply]
      simp only [e_sph, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
      rfl
    · intro y
      have hψ_val : (ψ y : X) = (closedCellHomeomorphEuclidean (C := C) (k + 1) i (hcone y) : X) :=
        rfl
      rw [hψ_val, RelCWComplex.FacePoset.cellFrontier_def,
        RelCWComplex.closedCellHomeomorphEuclidean_mem_cellFrontier_iff]
      obtain ⟨⟨t, z⟩, hy⟩ := surjective_coneMap e hsubK_iio_ne y
      rw [← hy, mem_sphere_zero_iff_norm, homeomorphClosedBallOfQuotientCone_apply,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1, norm_eq_of_mem_sphere, mul_one]
      refine ⟨fun ht1 ↦ ?_, fun hy_iio ↦ ?_⟩
      · have ht : t = 1 := Subtype.ext ht1
        rw [ht, coneMap_one]
        exact z.property
      · have he0 : (coneMap e (t, z)).val.val e = 0 :=
          Finsupp.notMem_support_iff.mp fun h ↦ notMem_iioFinset_self e (hy_iio h)
        rw [coneMap_apply_self] at he0
        linarith

/-- Inductive construction of a cell-closure-respecting homeomorphism `subK S ≃ₜ subC S` for every
finite lower set `S` in `FacePoset C`. -/
private lemma exists_homeomorph_subK_subC [CWComplex.IsRegular C] (n : ℕ) :
    ∀ (S : Finset (FacePoset C)), S.card = n → IsLowerSet (S : Set (FacePoset C)) →
      ∃ φ : subK S ≃ₜ subC S,
        ∀ a ∈ S, ∀ y : subK S, (φ y : X) ∈ a.closedCell ↔ ∀ b ∈ y.val.val.support, b ≤ a := by
  classical
  induction n with
  | zero =>
    intro S hcard _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    have _ : IsEmpty (subK (∅ : Finset (FacePoset C))) :=
      ⟨fun y ↦ (mem_orderComplex_iff.mp (support_mem _ y.val)).1.ne_empty
        (Finset.subset_empty.mp y.property)⟩
    have _ : IsEmpty (subC (∅ : Finset (FacePoset C))) :=
      ⟨fun x ↦ by simpa [subC] using x.property⟩
    refine ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
              continuous_toFun := continuous_of_discreteTopology
              continuous_invFun := continuous_of_discreteTopology },
      fun a ha ↦ (Finset.notMem_empty a ha).elim⟩
  | succ m ih =>
    intro S hcard hlow
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, heS, hemax⟩ := Finset.exists_max_image S (fun a ↦ a.dim) hSne
    have he_max_le : ∀ a ∈ S, e ≤ a → a = e := fun a ha hle ↦
      (RelCWComplex.FacePoset.eq_of_le_of_dim_eq hle
        (le_antisymm (RelCWComplex.FacePoset.dim_le_of_le hle) (hemax a ha))).symm
    let S' : Finset (FacePoset C) := S.erase e
    have hS'_sub : S' ⊆ S := Finset.erase_subset e S
    have hS'_card : S'.card = m := by
      change (S.erase e).card = m
      rw [Finset.card_erase_of_mem heS, hcard]
      rfl
    have hS'_low : IsLowerSet (S' : Set (FacePoset C)) := by
      intro a b hba ha
      have haS : a ∈ S := hS'_sub (Finset.mem_coe.mp ha)
      have hae : a ≠ e := (Finset.mem_erase.mp (Finset.mem_coe.mp ha)).1
      refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hbe ↦ hae (he_max_le a haS (hbe ▸ hba)),
        Finset.mem_coe.mp (hlow hba haS)⟩)
    have hiic_sub_S : iicFinset e ⊆ S := fun a ha ↦
      Finset.mem_coe.mp (hlow (mem_iicFinset.mp ha) heS)
    have hiio_sub_S' : iioFinset e ⊆ S' := fun a ha ↦
      Finset.mem_erase.mpr ⟨(mem_iioFinset.mp ha).ne,
        hiic_sub_S (iioFinset_subset_iicFinset e ha)⟩
    obtain ⟨φ', hinv'⟩ := ih S' hS'_card hS'_low
    have hK_cov : ∀ y : subK S, y.val ∈ subK S' ∨ y.val ∈ subK (iicFinset e) := by
      intro y
      by_cases he : e ∈ y.val.val.support
      · refine Or.inr fun b hb ↦ mem_iicFinset.mpr ?_
        rcases le_or_le_of_mem_orderComplex (support_mem _ y.val) hb he with hbe | heb
        · exact hbe
        · exact (he_max_le b (y.property hb) heb).le
      · exact Or.inl fun b hb ↦ Finset.mem_erase.mpr ⟨fun hbe ↦ he (hbe ▸ hb), y.property hb⟩
    have hK_inter : ∀ y : (orderComplex (FacePoset C)).Realization,
        y ∈ subK S' ∧ y ∈ subK (iicFinset e) ↔ y ∈ subK (iioFinset e) := by
      intro y
      refine ⟨fun ⟨h1, h2⟩ b hb ↦ mem_iioFinset.mpr
        (lt_of_le_of_ne (mem_iicFinset.mp (h2 hb)) (Finset.mem_erase.mp (h1 hb)).1),
        fun h ↦ ⟨h.trans hiio_sub_S', h.trans (iioFinset_subset_iicFinset e)⟩⟩
    have hC_inter : ∀ x : X, x ∈ subC S' ∧ x ∈ e.closedCell ↔ x ∈ e.cellFrontier := by
      intro x
      refine ⟨fun ⟨hxS', hxcl⟩ ↦ ?_, fun hxF ↦
        ⟨subC_mono hiio_sub_S' ((cellFrontier_eq_subC_iio e).subset hxF), by
          rw [RelCWComplex.FacePoset.closedCell_def]
          exact RelCWComplex.cellFrontier_subset_closedCell e.dim e.index
            (by rwa [← RelCWComplex.FacePoset.cellFrontier_def])⟩⟩
      rw [RelCWComplex.FacePoset.closedCell_def,
        ← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hxcl
      rw [RelCWComplex.FacePoset.cellFrontier_def]
      refine hxcl.resolve_right fun hxO ↦ ?_
      obtain ⟨a, haS', hxa⟩ := mem_iUnion₂.mp hxS'
      have hlea : e ≤ a := (hasCellClosureProperty_iff_facePoset C).mp
        IsRegular.instHasCellClosureProperty e a
        ⟨x, by rwa [RelCWComplex.FacePoset.openCell_def], hxa⟩
      exact (Finset.mem_erase.mp haS').1 (he_max_le a (hS'_sub haS') hlea)
    have hbd_iff : ∀ y : subK S', (φ' y : X) ∈ e.cellFrontier ↔ y.val ∈ subK (iioFinset e) := by
      intro y
      rw [cellFrontier_eq_subC_iio e]
      simp only [subC, mem_iUnion]
      refine ⟨fun ⟨a, ha, hxa⟩ ↦ ?_, fun hy ↦ ?_⟩
      · have hle := (hinv' a (hiio_sub_S' ha) y).mp hxa
        exact fun b hb ↦ mem_iioFinset.mpr (lt_of_le_of_lt (hle b hb) (mem_iioFinset.mp ha))
      · obtain ⟨m, hm, hmax⟩ := exists_max_of_mem_orderComplex (support_mem _ y.val)
        have hm_iio : m ∈ iioFinset e := hy hm
        exact ⟨m, hm_iio, (hinv' m (hiio_sub_S' hm_iio) y).mpr hmax⟩
    let φ_bd : subK (iioFinset e) ≃ₜ e.cellFrontier :=
      { toFun := fun z ↦
          ⟨(φ' ⟨z.val, subK_mono hiio_sub_S' z.property⟩ : X), (hbd_iff _).mpr z.property⟩
        invFun := fun x ↦
          ⟨(φ'.symm ⟨x.val, ((hC_inter x.val).mpr x.property).1⟩).val,
            (hbd_iff _).mp (by simpa using x.property)⟩
        left_inv := fun z ↦ by
          apply Subtype.ext
          have := congrArg (fun p : subK S' ↦ p.val)
            (φ'.symm_apply_apply ⟨z.val, subK_mono hiio_sub_S' z.property⟩)
          exact this
        right_inv := fun x ↦ by
          apply Subtype.ext
          have := congrArg (fun p : subC S' ↦ (p : X))
            (φ'.apply_symm_apply ⟨x.val, ((hC_inter x.val).mpr x.property).1⟩)
          exact this
        continuous_toFun :=
          (continuous_subtypeVal.comp
            (φ'.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk _
        continuous_invFun :=
          (continuous_subtypeVal.comp
            (φ'.symm.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk _ }
    obtain ⟨ψ, hψ_ext, hψ_front⟩ := exists_cell_extension e φ_bd
    let f : subK S → subC S := fun y ↦
      if hy : y.val ∈ subK S' then
        ⟨(φ' ⟨y.val, hy⟩ : X), subC_mono hS'_sub (φ' ⟨y.val, hy⟩).property⟩
      else
        ⟨(ψ ⟨y.val, (hK_cov y).resolve_left hy⟩ : X),
          subset_biUnion_of_mem (u := fun a : FacePoset C ↦ a.closedCell) heS (ψ _).property⟩
    have hf_S' : ∀ (y : subK S) (hy : y.val ∈ subK S'), (f y : X) = (φ' ⟨y.val, hy⟩ : X) :=
      fun y hy ↦ by simp only [f, dite_eq_left hy]
    have hf_iic : ∀ (y : subK S) (hy : y.val ∈ subK (iicFinset e)),
        (f y : X) = (ψ ⟨y.val, hy⟩ : X) := fun y hy ↦ by
      by_cases hy' : y.val ∈ subK S'
      · have hy_iio : y.val ∈ subK (iioFinset e) := (hK_inter y.val).mp ⟨hy', hy⟩
        rw [hf_S' y hy']
        exact (hψ_ext ⟨y.val, hy_iio⟩).symm
      · simp only [f, dite_eq_right hy']
    have hf_open_of_not_S' : ∀ (y : subK S) (hy : y.val ∉ subK S'),
        (f y : X) ∈ e.openCell := fun y hy ↦ by
      have hy_iic : y.val ∈ subK (iicFinset e) := (hK_cov y).resolve_left hy
      rw [hf_iic y hy_iic, RelCWComplex.FacePoset.openCell_def,
        ← RelCWComplex.closedCell_diff_cellFrontier]
      refine ⟨by rw [← RelCWComplex.FacePoset.closedCell_def]; exact
          (ψ ⟨y.val, hy_iic⟩).property, fun hF ↦
        hy (subK_mono hiio_sub_S'
          ((hψ_front ⟨y.val, hy_iic⟩).mp (by rwa [RelCWComplex.FacePoset.cellFrontier_def])))⟩
    have hf_cont : Continuous f := by
      let A₁ : Set (subK S) := Subtype.val ⁻¹' subK S'
      let A₂ : Set (subK S) := Subtype.val ⁻¹' subK (iicFinset e)
      have hA₁ : IsClosed A₁ := (isClosed_subK S').preimage continuous_subtypeVal
      have hA₂ : IsClosed A₂ := (isClosed_subK (iicFinset e)).preimage continuous_subtypeVal
      have hcov : A₁ ∪ A₂ = univ := eq_univ_of_forall hK_cov
      have hfA₁ : ContinuousOn f A₁ := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hg : Continuous (fun y : A₁ ↦
            (⟨(φ' ⟨y.val.val, y.property⟩ : X), subC_mono hS'_sub
                (φ' ⟨y.val.val, y.property⟩).property⟩ : subC S)) :=
          (continuous_subtypeVal.comp
            (φ'.continuous.comp
              ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _))).subtype_mk _
        exact hg.congr fun y ↦ Subtype.ext (hf_S' y.val y.property).symm
      have hfA₂ : ContinuousOn f A₂ := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hg : Continuous (fun y : A₂ ↦
            (⟨(ψ ⟨y.val.val, y.property⟩ : X),
              subset_biUnion_of_mem (u := fun a : FacePoset C ↦ a.closedCell) heS
                (ψ ⟨y.val.val, y.property⟩).property⟩ : subC S)) :=
          (continuous_subtypeVal.comp
            (ψ.continuous.comp
              ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _))).subtype_mk _
        exact hg.congr fun y ↦ Subtype.ext (hf_iic y.val y.property).symm
      exact continuous_of_isClosed_union hA₁ hA₂ hcov hfA₁ hfA₂
    have hf_bij : Bijective f := by
      refine ⟨fun y₁ y₂ hEq ↦ ?_, fun x ↦ ?_⟩
      · have hval : (f y₁ : X) = (f y₂ : X) := congrArg Subtype.val hEq
        by_cases h1 : y₁.val ∈ subK S' <;> by_cases h2 : y₂.val ∈ subK S'
        · rw [hf_S' y₁ h1, hf_S' y₂ h2] at hval
          exact Subtype.ext (congrArg (fun p : subK S' ↦ p.val) (φ'.injective (Subtype.ext hval)))
        · have ho := hf_open_of_not_S' y₂ h2
          rw [← hval, hf_S' y₁ h1, RelCWComplex.FacePoset.openCell_def] at ho
          have hF : (φ' ⟨y₁.val, h1⟩ : X) ∈ e.cellFrontier :=
            (hC_inter _).mp ⟨(φ' ⟨y₁.val, h1⟩).property, by
              rw [RelCWComplex.FacePoset.closedCell_def]
              exact RelCWComplex.openCell_subset_closedCell e.dim e.index ho⟩
          rw [RelCWComplex.FacePoset.cellFrontier_def] at hF
          exact ((RelCWComplex.disjoint_openCell_cellFrontier e.dim e.index).notMem_of_mem_left
            ho hF).elim
        · have ho := hf_open_of_not_S' y₁ h1
          rw [hval, hf_S' y₂ h2, RelCWComplex.FacePoset.openCell_def] at ho
          have hF : (φ' ⟨y₂.val, h2⟩ : X) ∈ e.cellFrontier :=
            (hC_inter _).mp ⟨(φ' ⟨y₂.val, h2⟩).property, by
              rw [RelCWComplex.FacePoset.closedCell_def]
              exact RelCWComplex.openCell_subset_closedCell e.dim e.index ho⟩
          rw [RelCWComplex.FacePoset.cellFrontier_def] at hF
          exact ((RelCWComplex.disjoint_openCell_cellFrontier e.dim e.index).notMem_of_mem_left
            ho hF).elim
        · have hi1 := (hK_cov y₁).resolve_left h1
          have hi2 := (hK_cov y₂).resolve_left h2
          rw [hf_iic y₁ hi1, hf_iic y₂ hi2] at hval
          exact Subtype.ext
            (congrArg (fun p : subK (iicFinset e) ↦ p.val) (ψ.injective (Subtype.ext hval)))
      · obtain ⟨a, haS, hxa⟩ := mem_iUnion₂.mp x.property
        by_cases hae : a = e
        · subst hae
          let y' := ψ.symm ⟨x.val, hxa⟩
          refine ⟨⟨y'.val, subK_mono hiic_sub_S y'.property⟩, Subtype.ext ?_⟩
          rw [hf_iic _ y'.property]
          exact congrArg Subtype.val (ψ.apply_symm_apply ⟨x.val, hxa⟩)
        · have hxS' : x.val ∈ subC S' :=
            subset_biUnion_of_mem (u := fun b : FacePoset C ↦ b.closedCell)
              (Finset.mem_erase.mpr ⟨hae, haS⟩) hxa
          let y' := φ'.symm ⟨x.val, hxS'⟩
          refine ⟨⟨y'.val, subK_mono hS'_sub y'.property⟩, Subtype.ext ?_⟩
          rw [hf_S' _ y'.property]
          exact congrArg Subtype.val (φ'.apply_symm_apply ⟨x.val, hxS'⟩)
    have _ : CompactSpace (subK S) := isCompact_iff_compactSpace.mp (isCompact_subK S)
    let φ : subK S ≃ₜ subC S := hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
    refine ⟨φ, fun a haS y ↦ ?_⟩
    change (f y : X) ∈ a.closedCell ↔ ∀ b ∈ y.val.val.support, b ≤ a
    by_cases hae : a = e
    · subst hae
      refine ⟨fun hcl ↦ ?_, fun hle ↦ ?_⟩
      · by_cases hy_iic : y.val ∈ subK (iicFinset a)
        · exact fun b hb ↦ mem_iicFinset.mp (hy_iic hb)
        · have hy' : y.val ∈ subK S' := (hK_cov y).resolve_right hy_iic
          rw [hf_S' y hy'] at hcl
          have hF : (φ' ⟨y.val, hy'⟩ : X) ∈ a.cellFrontier :=
            (hC_inter _).mp ⟨(φ' ⟨y.val, hy'⟩).property, hcl⟩
          have hy_iio := (hbd_iff ⟨y.val, hy'⟩).mp hF
          exact fun b hb ↦ (mem_iioFinset.mp (hy_iio hb)).le
      · have hy_iic : y.val ∈ subK (iicFinset a) := fun b hb ↦ mem_iicFinset.mpr (hle b hb)
        rw [hf_iic y hy_iic]
        exact (ψ ⟨y.val, hy_iic⟩).property
    · have haS' : a ∈ S' := Finset.mem_erase.mpr ⟨hae, haS⟩
      refine ⟨fun hcl ↦ ?_, fun hle ↦ ?_⟩
      · have hy' : y.val ∈ subK S' := by
          by_contra hnot
          have ho := hf_open_of_not_S' y hnot
          rw [RelCWComplex.FacePoset.openCell_def] at ho
          have hF : (f y : X) ∈ e.cellFrontier := (hC_inter _).mp
            ⟨subset_biUnion_of_mem (u := fun b : FacePoset C ↦ b.closedCell) haS' hcl, by
              rw [RelCWComplex.FacePoset.closedCell_def]
              exact RelCWComplex.openCell_subset_closedCell e.dim e.index ho⟩
          rw [RelCWComplex.FacePoset.cellFrontier_def] at hF
          exact (RelCWComplex.disjoint_openCell_cellFrontier e.dim e.index).notMem_of_mem_left ho hF
        rw [hf_S' y hy'] at hcl
        exact (hinv' a haS' ⟨y.val, hy'⟩).mp hcl
      · have hy' : y.val ∈ subK S' := fun b hb ↦
          Finset.mem_coe.mp (hS'_low (hle b hb) haS')
        rw [hf_S' y hy']
        exact (hinv' a haS' ⟨y.val, hy'⟩).mpr hle

end LowerSetInduction

/-- **Barycentric Realization Theorem**: every finite regular CW complex `C` in a Hausdorff space
is homeomorphic to the geometric realization of the order complex of its face poset `FacePoset C`.
-/
theorem nonempty_homeomorph_realization_orderComplex
    {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X)
    [CWComplex C] [CWComplex.Finite C] [CWComplex.IsRegular C] :
    Nonempty (C ≃ₜ (TauCeti.AbstractSimplicialComplex.orderComplex (FacePoset C)).Realization) := by
  have _ : _root_.Finite (Σ n, RelCWComplex.cell C n) :=
    RelCWComplex.finite_cells_of_finite (C := C)
  have _ : _root_.Finite (FacePoset C) :=
    _root_.Finite.of_equiv _ RelCWComplex.FacePoset.toSigma.symm
  let _ : Fintype (FacePoset C) := Fintype.ofFinite (FacePoset C)
  have huniv_low : IsLowerSet ((Finset.univ : Finset (FacePoset C)) : Set (FacePoset C)) := by
    rw [Finset.coe_univ]
    exact isLowerSet_univ
  obtain ⟨φ, _⟩ := exists_homeomorph_subK_subC (C := C) (Finset.univ : Finset (FacePoset C)).card
    Finset.univ rfl huniv_low
  have hK_univ : subK (Finset.univ : Finset (FacePoset C)) = univ :=
    eq_univ_of_forall fun _ ↦ Finset.subset_univ _
  have hC_eq : subC (Finset.univ : Finset (FacePoset C)) = C := by
    refine subset_antisymm
      (iUnion₂_subset fun e _ ↦ by
        rw [RelCWComplex.FacePoset.closedCell_def]
        exact RelCWComplex.closedCell_subset_complex e.dim e.index) fun x hx ↦ ?_
    rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hx
    obtain ⟨n, i, hni⟩ := by simpa [mem_iUnion] using hx
    refine mem_iUnion₂.mpr ⟨⟨n, i⟩, Finset.mem_univ _, ?_⟩
    rw [RelCWComplex.FacePoset.closedCell_def]
    exact RelCWComplex.openCell_subset_closedCell n i hni
  exact ⟨((Homeomorph.setCongr hC_eq.symm).trans φ.symm).trans
    ((Homeomorph.setCongr hK_univ).trans (Homeomorph.Set.univ _))⟩

/-- Every finite Hausdorff regular CW complex `C` is homeomorphic to the geometric realization of
the order complex of the proper part `Set.Ioo (⊥ : WithTop (WithBot (FacePoset C))) ⊤`. -/
theorem nonempty_homeomorph_realization_orderComplex_iooWithTopWithBot
    {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X)
    [CWComplex C] [CWComplex.Finite C] [CWComplex.IsRegular C] :
    Nonempty (C ≃ₜ (TauCeti.AbstractSimplicialComplex.orderComplex
      (Set.Ioo (⊥ : WithTop (WithBot (FacePoset C))) ⊤)).Realization) := by
  obtain ⟨h⟩ := nonempty_homeomorph_realization_orderComplex C
  exact ⟨h.trans (Order.orderComplexIooWithTopWithBotHomeomorph (FacePoset C)).symm⟩

/-! ### 3. Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

/-- **Positive `[Nontrivial]` witness**: the unit interval `Icc (0 : ℝ) 1` equipped with its
canonical finite regular CW structure (`unitIntervalCWComplex`) is nontrivial and homeomorphic to
`(orderComplex (FacePoset (Icc (0 : ℝ) 1))).Realization`. -/
theorem nonempty_homeomorph_realization_orderComplex_unitInterval :
    let _ : CWComplex (Icc (0 : ℝ) 1) := unitIntervalCWComplex
    Nontrivial (Icc (0 : ℝ) 1) ∧
      Nonempty (Icc (0 : ℝ) 1 ≃ₜ
        (TauCeti.AbstractSimplicialComplex.orderComplex
          (FacePoset (Icc (0 : ℝ) 1))).Realization) := by
  let _ : CWComplex (Icc (0 : ℝ) 1) := unitIntervalCWComplex
  have hreg := isRegular_unitInterval
  have _ : CWComplex.IsRegular (Icc (0 : ℝ) 1) := hreg.2.1
  have _ : CWComplex.Finite (Icc (0 : ℝ) 1) :=
    CWComplex.isCompact_iff_finite.mp isCompact_Icc
  exact ⟨hreg.1, nonempty_homeomorph_realization_orderComplex (Icc (0 : ℝ) 1)⟩

/-- **Negative `[Nontrivial]` sharpness witness**: the regularity hypothesis in
`nonempty_homeomorph_realization_orderComplex` cannot be dropped, even for a finite Hausdorff CW
complex satisfying `HasCellClosureProperty`. The unit circle
`S¹ = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` equipped with its minimal CW structure
`TauCeti.sphereCWComplex` (one `0`-cell and one `1`-cell) is nontrivial, finite, satisfies
`HasCellClosureProperty`, is not regular, and is not homeomorphic to the geometric realization
`(orderComplex (FacePoset S¹)).Realization`. -/
theorem not_nonempty_homeomorph_realization_orderComplex_unitCircle :
    let hcard : Fintype.card (Fin 2) = 1 + 1 := rfl
    let _ : CWComplex (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      TauCeti.sphereCWComplex hcard
    Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      CWComplex.Finite (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      HasCellClosureProperty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ¬ CWComplex.IsRegular (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ¬ Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
        (TauCeti.AbstractSimplicialComplex.orderComplex
          (FacePoset (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).Realization) := by
  classical
  intro hcard
  let _ : CWComplex (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    TauCeti.sphereCWComplex hcard
  let S : Set (EuclideanSpace ℝ (Fin 2)) := sphere 0 1
  have hbase := hasCellClosureProperty_sphereCWComplex_not_isRegular 0
  have hfin : CWComplex.Finite S := TauCeti.finite_sphereCWComplex hcard
  refine ⟨hbase.1, hfin, hbase.2.1, hbase.2.2, ?_⟩
  rintro ⟨h⟩
  have hcard0 : Nat.card (RelCWComplex.cell S 0) = 1 := by
    simpa using TauCeti.nat_card_cell_sphereCWComplex hcard 0
  have hcard1 : Nat.card (RelCWComplex.cell S 1) = 1 := by
    simpa using TauCeti.nat_card_cell_sphereCWComplex hcard 1
  have _ : _root_.Finite (RelCWComplex.cell S 0) := hfin.finite_cell 0
  have _ : _root_.Finite (RelCWComplex.cell S 1) := hfin.finite_cell 1
  obtain ⟨c₀⟩ : Nonempty (RelCWComplex.cell S 0) := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨c₁⟩ : Nonempty (RelCWComplex.cell S 1) := (Nat.card_pos_iff.mp (by omega)).1
  have _ : Subsingleton (RelCWComplex.cell S 0) := (Nat.card_eq_one_iff_unique.mp hcard0).1
  have _ : Subsingleton (RelCWComplex.cell S 1) := (Nat.card_eq_one_iff_unique.mp hcard1).1
  let e₀ : FacePoset S := ⟨0, c₀⟩
  let e₁ : FacePoset S := ⟨1, c₁⟩
  have he₀₁ : e₀ ≠ e₁ := fun heq ↦ by
    have := congrArg RelCWComplex.FacePoset.dim heq
    norm_num [e₀, e₁] at this
  have hface_eq : ∀ a : FacePoset S, a = e₀ ∨ a = e₁ := by
    rintro ⟨k, c⟩
    by_cases hk0 : k = 0
    · subst hk0; exact Or.inl (congrArg (RelCWComplex.FacePoset.mk 0) (Subsingleton.elim c c₀))
    · by_cases hk1 : k = 1
      · subst hk1; exact Or.inr (congrArg (RelCWComplex.FacePoset.mk 1) (Subsingleton.elim c c₁))
      · exfalso
        have h0 : Nat.card (RelCWComplex.cell S k) = 0 := by
          simpa [hk0, hk1] using TauCeti.nat_card_cell_sphereCWComplex hcard k
        have _ : _root_.Finite (RelCWComplex.cell S k) := hfin.finite_cell k
        exact (Nat.card_pos_iff.mpr ⟨⟨c⟩, inferInstance⟩).ne' h0
  let K := (orderComplex (FacePoset S)).Realization
  have hsum_two : ∀ y : K, y.val e₀ + y.val e₁ = 1 := fun y ↦ by
    have hsub : y.val.support ⊆ {e₀, e₁} := fun a _ ↦ by
      rcases hface_eq a with rfl | rfl <;> simp
    have hsum := Realization.sum_eq_one (orderComplex (FacePoset S)) y
    rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ rfl), Finset.sum_pair he₀₁] at hsum
    exact hsum
  have huniq : ∀ y₁ y₂ : K, y₁.val e₁ = 1 / 2 → y₂.val e₁ = 1 / 2 → y₁ = y₂ := fun y₁ y₂ h₁ h₂ ↦ by
    apply Subtype.ext
    apply Finsupp.ext
    intro a
    rcases hface_eq a with rfl | rfl
    · linarith [hsum_two y₁, hsum_two y₂]
    · exact h₁.trans h₂.symm
  have hp_conn : ∀ p : S, IsConnected ({p}ᶜ : Set S) := fun p ↦ by
    have hv : ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    have himg : (stereographic hv).symm '' univ = ({p}ᶜ : Set S) := by
      ext q
      refine ⟨?_, fun hq ↦ ⟨stereographic hv q, mem_univ _, (stereographic hv).left_inv hq⟩⟩
      rintro ⟨w, -, rfl⟩
      exact (stereographic hv).map_target (mem_univ w)
    rw [← himg]
    exact isConnected_univ.image _ (stereographic hv).continuousOn_invFun
  let f : K → ℝ := fun y ↦ y.val e₁
  have hf : Continuous f :=
    (continuous_apply e₁).comp (continuous_realization_coe (orderComplex (FacePoset S)))
  let U : Set K := f ⁻¹' Iio (1 / 2)
  let V : Set K := f ⁻¹' Ioi (1 / 2)
  have hU : IsOpen U := isOpen_Iio.preimage hf
  have hV : IsOpen V := isOpen_Ioi.preimage hf
  let v₀ : K := vertex (orderComplex (FacePoset S)) e₀
  let v₁ : K := vertex (orderComplex (FacePoset S)) e₁
  have hv₀ : f v₀ = 0 := by simp [f, v₀, he₀₁.symm]
  have hv₁ : f v₁ = 1 := by simp [f, v₁]
  by_cases hm : ∃ m : K, f m = 1 / 2
  · obtain ⟨m, hm⟩ := hm
    let p : S := h.symm m
    have himg : h '' ({p}ᶜ : Set S) = ({m}ᶜ : Set K) := by
      ext y
      simp only [mem_image, mem_compl_iff, mem_singleton_iff]
      refine ⟨?_, fun hy ↦ ⟨h.symm y,
        fun hp ↦ hy (by rw [← h.apply_symm_apply y, hp, h.apply_symm_apply]),
        h.apply_symm_apply y⟩⟩
      rintro ⟨q, hq, rfl⟩ hqm
      exact hq (by rw [← h.symm_apply_apply q, hqm])
    have hpre : IsPreconnected ({m}ᶜ : Set K) := by
      rw [← himg]
      exact (hp_conn p).isPreconnected.image h h.continuous.continuousOn
    obtain ⟨y, -, hyU, hyV⟩ := hpre U V hU hV
      (fun y hy ↦ lt_or_gt_of_ne fun hfy ↦ hy (huniq y m hfy hm))
      ⟨v₀, fun hvm ↦ by rw [hvm] at hv₀; linarith, by change f v₀ < 1 / 2; linarith⟩
      ⟨v₁, fun hvm ↦ by rw [hvm] at hv₁; linarith, by change 1 / 2 < f v₁; linarith⟩
    change f y < 1 / 2 at hyU
    change 1 / 2 < f y at hyV
    linarith
  · push Not at hm
    let p₁ : S := ⟨EuclideanSpace.single 0 1, by simp [S]⟩
    let p₂ : S := ⟨-EuclideanSpace.single 0 1, by simp [S]⟩
    let p₃ : S := ⟨EuclideanSpace.single 1 1, by simp [S]⟩
    have hp₁₂ : p₁ ≠ p₂ := fun heq ↦ by
      have h0 := congrArg (fun q : S ↦ (q.val : EuclideanSpace ℝ (Fin 2)) 0) heq
      simp [p₁, p₂] at h0; norm_num at h0
    have hp₃₁ : p₃ ≠ p₁ := fun heq ↦ by
      have h0 := congrArg (fun q : S ↦ (q.val : EuclideanSpace ℝ (Fin 2)) 0) heq
      simp [p₃, p₁] at h0
    have hp₃₂ : p₃ ≠ p₂ := fun heq ↦ by
      have h0 := congrArg (fun q : S ↦ (q.val : EuclideanSpace ℝ (Fin 2)) 0) heq
      simp [p₃, p₂] at h0
    have huniv_pre : IsPreconnected (univ : Set S) := by
      have hu : ({p₁}ᶜ : Set S) ∪ ({p₂}ᶜ : Set S) = univ := by
        ext q
        simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
        by_cases hq : q = p₁
        · exact Or.inr (hq ▸ hp₁₂)
        · exact Or.inl hq
      rw [← hu]
      exact (hp_conn p₁).isPreconnected.union p₃ hp₃₁ hp₃₂ (hp_conn p₂).isPreconnected
    have hpre : IsPreconnected (univ : Set K) := by
      have himg : h '' (univ : Set S) = univ := image_univ.trans h.range_coe
      rw [← himg]
      exact huniv_pre.image h h.continuous.continuousOn
    obtain ⟨y, -, hyU, hyV⟩ := hpre U V hU hV
      (fun y _ ↦ lt_or_gt_of_ne (hm y))
      ⟨v₀, trivial, by change f v₀ < 1 / 2; linarith⟩
      ⟨v₁, trivial, by change 1 / 2 < f v₁; linarith⟩
    change f y < 1 / 2 at hyU
    change 1 / 2 < f y at hyV
    linarith

end Topology.CWComplex
