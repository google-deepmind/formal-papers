module

public import PaperLib.AlgebraicTopology.FundamentalGroup.Cone
public import PaperLib.AlgebraicTopology.SingularHomology.MappingCone
public import Mathlib.Analysis.Complex.Circle

import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Presentation.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Topology.Homotopy.Quotient

/-!
# Topological Mapping Cones and Fundamental-Group Presentations

This module equips the topological mapping cone `TauCeti.MappingCone f` of a continuous map
`f : C(X, Y)` with its canonical cone map `MappingCone.fromTopCone` and pushout universal property
`MappingCone.pushoutEquiv` over `TopCone X`, and proves its fundamental-group presentation via the
based Seifert--van Kampen theorem:

1. For every `f : C(X, Y)` and `x₀ : X`, the normal closure of
   `Set.range (FundamentalGroup.map f x₀)` lies in
   `(FundamentalGroup.map (mkBase f) (f x₀)).ker` (`MappingCone.normalClosure_range_le_ker`).
2. When `X` and `Y` are path-connected, `(mkBase f)_*` is surjective
   (`MappingCone.surjective_map_mkBase`) with kernel equal to that normal closure
   (`MappingCone.ker_map_mkBase`), giving `MappingCone.fundamentalGroupQuotientEquiv` and
   `MappingCone.simplyConnectedSpace_iff`.

## Main declarations

- `TauCeti.MappingCone.instInhabited`, `TauCeti.MappingCone.instNontrivial`,
  `TauCeti.MappingCone.fromTopCone`, `TauCeti.MappingCone.fromTopCone_def`,
  `TauCeti.MappingCone.fromTopCone_apex`, `TauCeti.MappingCone.fromTopCone_mkCone`,
  `TauCeti.MappingCone.fromTopCone_incl`, `TauCeti.MappingCone.fromTopCone_comp_incl`
- `TauCeti.MappingCone.descPushout`, `TauCeti.MappingCone.descPushout_def`,
  `TauCeti.MappingCone.descPushout_apex`, `TauCeti.MappingCone.descPushout_mkCyl`,
  `TauCeti.MappingCone.descPushout_mkBase`, `TauCeti.MappingCone.descPushout_fromTopCone`,
  `TauCeti.MappingCone.descPushout_comp_mkBase`,
  `TauCeti.MappingCone.descPushout_comp_fromTopCone`, `TauCeti.MappingCone.descPushout_unique`,
  `TauCeti.MappingCone.pushoutEquiv`, `TauCeti.MappingCone.pushoutEquiv_def`,
  `TauCeti.MappingCone.pushoutEquiv_apply`,
  `TauCeti.MappingCone.pushoutEquiv_symm_apply_coe_fst`,
  `TauCeti.MappingCone.pushoutEquiv_symm_apply_coe_snd`
- `TauCeti.MappingCone.normalClosure_range_le_ker`, `TauCeti.MappingCone.instPathConnectedSpace`,
  `TauCeti.MappingCone.surjective_map_mkBase`, `TauCeti.MappingCone.ker_map_mkBase`,
  `TauCeti.MappingCone.fundamentalGroupQuotientEquiv`,
  `TauCeti.MappingCone.fundamentalGroupQuotientEquiv_def`,
  `TauCeti.MappingCone.fundamentalGroupQuotientEquiv_mk`,
  `TauCeti.MappingCone.fundamentalGroupQuotientEquiv_symm_map_mkBase`,
  `TauCeti.MappingCone.simplyConnectedSpace_iff`,
  `TauCeti.MappingCone.simplyConnectedSpace_of_surjective_map`,
  `TauCeti.MappingCone.simplyConnectedSpace_id_circle`,
  `TauCeti.MappingCone.not_simplyConnectedSpace_const_circle`
-/

public section

noncomputable section

namespace TauCeti

open Set Topology unitInterval

universe u v w

/-! ### Part 2: Topological Mapping Cones -/

namespace MappingCone

section Basic

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}

/-- `MappingCone f` is pointed by `MappingCone.apex f`. -/
instance instInhabited (f : C(X, Y)) : Inhabited (MappingCone f) := ⟨apex f⟩

/-- For any continuous map `f : C(X, Y)` with nonempty codomain `Y`, `MappingCone f` is
nontrivial because every base point `MappingCone.mkBase f y` is distinct from
`MappingCone.apex f`. -/
instance instNontrivial [Nonempty Y] : Nontrivial (MappingCone f) :=
  let ⟨y⟩ := ‹Nonempty Y›
  ⟨⟨mkBase f y, apex f, mkBase_ne_apex y⟩⟩

/-- The canonical cone map `TopCone X → MappingCone f` sending `TopCone.apex X` to `apex f` and
gluing the cone base `TopCone.incl X` along `f` to `mkBase f`. -/
def fromTopCone (f : C(X, Y)) : C(TopCone X, MappingCone f) :=
  TopCone.lift (apex f) (mkCyl f) mkCyl_zero

/-- Definitional expansion of `MappingCone.fromTopCone f` via `TopCone.lift`. -/
lemma fromTopCone_def (f : C(X, Y)) :
    fromTopCone f = TopCone.lift (apex f) (mkCyl f) mkCyl_zero := (rfl)

/-- `MappingCone.fromTopCone f` sends `TopCone.apex X` to `MappingCone.apex f`. -/
@[simp, grind =] lemma fromTopCone_apex (f : C(X, Y)) :
    fromTopCone f (TopCone.apex X) = apex f :=
  TopCone.lift_apex (apex f) (mkCyl f) mkCyl_zero

/-- `MappingCone.fromTopCone f` sends a cone point `TopCone.mkCone X p` to
`MappingCone.mkCyl f p`. -/
@[simp, grind =] lemma fromTopCone_mkCone (f : C(X, Y)) (p : I × X) :
    fromTopCone f (TopCone.mkCone X p) = mkCyl f p :=
  TopCone.lift_mkCone (apex f) (mkCyl f) mkCyl_zero p

/-- `MappingCone.fromTopCone f` sends a base point `TopCone.incl X x` to
`MappingCone.mkBase f (f x)`. -/
@[simp, grind =] lemma fromTopCone_incl (f : C(X, Y)) (x : X) :
    fromTopCone f (TopCone.incl X x) = mkBase f (f x) :=
  (TopCone.lift_incl (apex f) (mkCyl f) mkCyl_zero x).trans (mkCyl_one x)

/-- The canonical pushout square `(fromTopCone f).comp (TopCone.incl X) = (mkBase f).comp f`
relating the cone map and target inclusion of `MappingCone f`. -/
theorem fromTopCone_comp_incl (f : C(X, Y)) :
    (fromTopCone f).comp (TopCone.incl X) = (mkBase f).comp f :=
  ContinuousMap.ext (fromTopCone_incl f)

section Pushout

variable {W : Type w} [TopologicalSpace W]

/-- Pushout descent out of `MappingCone f`: a continuous map `h : C(Y, W)` and a cone map
`H : C(TopCone X, W)` satisfying `H.comp (TopCone.incl X) = h.comp f` descend to a continuous map
`C(MappingCone f, W)`. -/
def descPushout (h : C(Y, W)) (H : C(TopCone X, W))
    (hcomm : H.comp (TopCone.incl X) = h.comp f) : C(MappingCone f, W) :=
  lift (H (TopCone.apex X)) (H.comp (TopCone.mkCone X)) h (fun x ↦ by simp)
    fun x ↦ by have hx := DFunLike.congr_fun hcomm x; simpa [TopCone.incl_apply] using hx

/-- Definitional expansion of `MappingCone.descPushout h H hcomm` via `MappingCone.lift`. -/
lemma descPushout_def (h : C(Y, W)) (H : C(TopCone X, W))
    (hcomm : H.comp (TopCone.incl X) = h.comp f) :
    descPushout h H hcomm =
      lift (H (TopCone.apex X)) (H.comp (TopCone.mkCone X)) h (fun x ↦ by simp)
        (fun x ↦ by have hx := DFunLike.congr_fun hcomm x; simpa [TopCone.incl_apply] using hx) :=
  (rfl)

/-- `MappingCone.descPushout h H hcomm` maps `MappingCone.apex f` to `H (TopCone.apex X)`. -/
@[simp, grind =] lemma descPushout_apex (h : C(Y, W)) (H : C(TopCone X, W))
    (hcomm : H.comp (TopCone.incl X) = h.comp f) :
    descPushout h H hcomm (apex f) = H (TopCone.apex X) :=
  lift_apex _ _

/-- `MappingCone.descPushout h H hcomm` maps a cylinder point `MappingCone.mkCyl f p` to
`H (TopCone.mkCone X p)`. -/
@[simp, grind =] lemma descPushout_mkCyl (h : C(Y, W)) (H : C(TopCone X, W))
    (hcomm : H.comp (TopCone.incl X) = h.comp f) (p : I × X) :
    descPushout h H hcomm (mkCyl f p) = H (TopCone.mkCone X p) :=
  lift_mkCyl _ _ p

/-- `MappingCone.descPushout h H hcomm` maps a base point `MappingCone.mkBase f y` to `h y`. -/
@[simp, grind =] lemma descPushout_mkBase (h : C(Y, W)) (H : C(TopCone X, W))
    (hcomm : H.comp (TopCone.incl X) = h.comp f) (y : Y) :
    descPushout h H hcomm (mkBase f y) = h y :=
  lift_mkBase _ _ y

/-- `MappingCone.descPushout h H hcomm` maps `MappingCone.fromTopCone f z` to `H z`. -/
@[simp, grind =] lemma descPushout_fromTopCone (h : C(Y, W)) (H : C(TopCone X, W))
    (hcomm : H.comp (TopCone.incl X) = h.comp f) (z : TopCone X) :
    descPushout h H hcomm (fromTopCone f z) = H z :=
  TopCone.ind (by rw [fromTopCone_apex, descPushout_apex])
    (fun p ↦ by rw [fromTopCone_mkCone, descPushout_mkCyl]) z

/-- Composing `MappingCone.descPushout h H hcomm` with `MappingCone.mkBase f` recovers `h`. -/
@[simp, grind =] lemma descPushout_comp_mkBase (h : C(Y, W)) (H : C(TopCone X, W))
    (hcomm : H.comp (TopCone.incl X) = h.comp f) :
    (descPushout h H hcomm).comp (mkBase f) = h :=
  ContinuousMap.ext (descPushout_mkBase h H hcomm)

/-- Composing `MappingCone.descPushout h H hcomm` with `MappingCone.fromTopCone f` recovers
`H`. -/
@[simp, grind =] lemma descPushout_comp_fromTopCone (h : C(Y, W)) (H : C(TopCone X, W))
    (hcomm : H.comp (TopCone.incl X) = h.comp f) :
    (descPushout h H hcomm).comp (fromTopCone f) = H :=
  ContinuousMap.ext (descPushout_fromTopCone h H hcomm)

/-- Uniqueness of the pushout descent `MappingCone.descPushout`. -/
theorem descPushout_unique {h : C(Y, W)} {H : C(TopCone X, W)}
    (hcomm : H.comp (TopCone.incl X) = h.comp f) {Φ : C(MappingCone f, W)}
    (hbase : Φ.comp (mkBase f) = h) (hcone : Φ.comp (fromTopCone f) = H) :
    Φ = descPushout h H hcomm :=
  lift_unique _ _ ((congrArg Φ (fromTopCone_apex f)).symm.trans
      (DFunLike.congr_fun hcone (TopCone.apex X)))
    (fun p ↦ (congrArg Φ (fromTopCone_mkCone f p)).symm.trans
      (DFunLike.congr_fun hcone (TopCone.mkCone X p)))
    (DFunLike.congr_fun hbase)

end Pushout

/-- Pushout universal property of `MappingCone f`: pairs `(h, H)` of continuous maps `h : C(Y, W)`
and `H : C(TopCone X, W)` satisfying `H.comp (TopCone.incl X) = h.comp f` correspond bijectively
to continuous maps `C(MappingCone f, W)`. -/
def pushoutEquiv (f : C(X, Y)) (W : Type w) [TopologicalSpace W] :
    {p : C(Y, W) × C(TopCone X, W) // p.2.comp (TopCone.incl X) = p.1.comp f} ≃
      C(MappingCone f, W) where
  toFun p := descPushout p.val.1 p.val.2 p.property
  invFun Φ := ⟨(Φ.comp (mkBase f), Φ.comp (fromTopCone f)), by
    rw [ContinuousMap.comp_assoc, fromTopCone_comp_incl, ← ContinuousMap.comp_assoc]⟩
  left_inv p := Subtype.ext <| Prod.ext
    (descPushout_comp_mkBase p.val.1 p.val.2 p.property)
    (descPushout_comp_fromTopCone p.val.1 p.val.2 p.property)
  right_inv Φ := (descPushout_unique _ rfl rfl).symm

/-- Definitional expansion of the pushout equivalence `MappingCone.pushoutEquiv f W`. -/
lemma pushoutEquiv_def (f : C(X, Y)) (W : Type w) [TopologicalSpace W] :
    pushoutEquiv f W =
      { toFun := fun p ↦ descPushout p.val.1 p.val.2 p.property
        invFun := fun Φ ↦ ⟨(Φ.comp (mkBase f), Φ.comp (fromTopCone f)), by
          rw [ContinuousMap.comp_assoc, fromTopCone_comp_incl, ← ContinuousMap.comp_assoc]⟩
        left_inv := fun p ↦ Subtype.ext <| Prod.ext
          (descPushout_comp_mkBase p.val.1 p.val.2 p.property)
          (descPushout_comp_fromTopCone p.val.1 p.val.2 p.property)
        right_inv := fun Φ ↦ (descPushout_unique _ rfl rfl).symm } := (rfl)

/-- Applying `MappingCone.pushoutEquiv f W` to a compatible pair `p` yields
`MappingCone.descPushout p.1.1 p.1.2 p.2`. -/
@[simp, grind =] lemma pushoutEquiv_apply (f : C(X, Y)) {W : Type w} [TopologicalSpace W]
    (p : {p : C(Y, W) × C(TopCone X, W) // p.2.comp (TopCone.incl X) = p.1.comp f}) :
    pushoutEquiv f W p = descPushout p.val.1 p.val.2 p.property := (rfl)

/-- The first component of `(MappingCone.pushoutEquiv f W).symm Φ` is
`Φ.comp (MappingCone.mkBase f)`. -/
@[simp, grind =] lemma pushoutEquiv_symm_apply_coe_fst (f : C(X, Y)) {W : Type w}
    [TopologicalSpace W] (Φ : C(MappingCone f, W)) :
    ((pushoutEquiv f W).symm Φ : C(Y, W) × C(TopCone X, W)).1 = Φ.comp (mkBase f) := (rfl)

/-- The second component of `(MappingCone.pushoutEquiv f W).symm Φ` is
`Φ.comp (MappingCone.fromTopCone f)`. -/
@[simp, grind =] lemma pushoutEquiv_symm_apply_coe_snd (f : C(X, Y)) {W : Type w}
    [TopologicalSpace W] (Φ : C(MappingCone f, W)) :
    ((pushoutEquiv f W).symm Φ : C(Y, W) × C(TopCone X, W)).2 = Φ.comp (fromTopCone f) := (rfl)

/-- For every continuous map `f : C(X, Y)` and basepoint `x₀ : X`, the normal closure of
`Set.range (FundamentalGroup.map f x₀)` lies in the kernel of
`FundamentalGroup.map (mkBase f) (f x₀)`. -/
theorem normalClosure_range_le_ker (f : C(X, Y)) (x₀ : X) :
    Subgroup.normalClosure (Set.range (FundamentalGroup.map f x₀)) ≤
      (FundamentalGroup.map (mkBase f) (f x₀)).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨g, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, ← MonoidHom.comp_apply, ← FundamentalGroup.map_comp,
    ← FundamentalGroup.mapOfEq_rfl ((mkBase f).comp f)]
  have hjx : fromTopCone f (TopCone.incl X x₀) = mkBase f (f x₀) := fromTopCone_incl f x₀
  have h1 : FundamentalGroup.mapOfEq ((mkBase f).comp f) rfl g =
      FundamentalGroup.mapOfEq (fromTopCone f) hjx
        (FundamentalGroup.mapOfEq (TopCone.incl X) rfl g) :=
    (FundamentalGroup.mapOfEq_congr (fromTopCone_comp_incl f).symm _ _ g).trans
      (FundamentalGroup.mapOfEq_comp (fromTopCone f) (TopCone.incl X) rfl hjx g).symm
  rw [h1, Subsingleton.elim (FundamentalGroup.mapOfEq (TopCone.incl X) rfl g) 1, map_one]

/-- When `X` is nonempty and `Y` is path-connected, `MappingCone f` is path-connected. -/
instance instPathConnectedSpace [Nonempty X] [PathConnectedSpace Y] :
    PathConnectedSpace (MappingCone f) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have join_apex (z : MappingCone f) : Joined (apex f) z := by
    have hapex_base : Joined (apex f) (mkBase f (f x₀)) :=
      ⟨⟨⟨fun t ↦ mkCyl f (t, x₀), by fun_prop⟩, mkCyl_zero x₀, mkCyl_one x₀⟩⟩
    exact ind (Joined.refl _)
      (fun q ↦ ⟨⟨⟨fun t ↦ mkCyl f (t * q.1, q.2), by fun_prop⟩, by simp, by simp⟩⟩)
      (fun y ↦ hapex_base.trans ((PathConnectedSpace.joined (f x₀) y).map (mkBase f).continuous)) z
  exact { nonempty := ⟨apex f⟩, joined := fun z₁ z₂ ↦ (join_apex z₁).symm.trans (join_apex z₂) }

/-! #### Open Cover & Van Kampen Presentation of `MappingCone f` -/

private def oneHalf : I := ⟨1 / 2, by norm_num, by norm_num⟩

private def oneQuarter : I := ⟨1 / 4, by norm_num, by norm_num⟩

private def puncturedCone (f : C(X, Y)) : Set (MappingCone f) := ({apex f} : Set (MappingCone f))ᶜ

private lemma isOpen_puncturedCone : IsOpen (puncturedCone f) :=
  isClosed_singleton_apex.isOpen_compl

private lemma interior_upperConeSet_union_puncturedCone :
    interior (upperConeSet f) ∪ interior (puncturedCone f) = univ := by
  rw [(isOpen_upperConeSet f).interior_eq, isOpen_puncturedCone.interior_eq]
  ext z; simp only [mem_univ, iff_true, mem_union, puncturedCone, mem_compl_iff, mem_singleton_iff]
  by_cases hz : z = apex f; exacts [Or.inl (hz ▸ apex_mem_upperConeSet f), Or.inr hz]

private lemma isSimplyConnected_upperConeSet : IsSimplyConnected (upperConeSet f) := by
  obtain ⟨r, -, ⟨H⟩⟩ := exists_strong_deformation_retraction_upperConeSet f
  let a₀ : upperConeSet f := ⟨apex f, apex_mem_upperConeSet f⟩
  have hr : (ContinuousMap.subtypeVal _).comp r = ContinuousMap.const (upperConeSet f) a₀ :=
    ContinuousMap.ext fun z ↦ Set.mem_singleton_iff.mp (r z).property
  let _ : ContractibleSpace (upperConeSet f) :=
    (contractible_iff_id_nullhomotopic _).mpr ⟨a₀, ⟨hr ▸ H.toHomotopy⟩⟩
  exact SimplyConnectedSpace.ofContractible (upperConeSet f)

private abbrev posInterval : Set I := {s : I | s ≠ 0}

private def puncturedQuotMap (f : C(X, Y)) : C(posInterval × X ⊕ Y, puncturedCone f) where
  toFun := Sum.elim (fun q ↦ ⟨mkCyl f (q.1.val, q.2), mkCyl_eq_apex_iff.not.mpr q.1.property⟩)
    (fun y ↦ ⟨mkBase f y, mkBase_ne_apex y⟩)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_sum_dom.mpr ⟨?_, (mkBase f).continuous⟩
    exact (mkCyl f).continuous.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)

private lemma isQuotientMap_puncturedQuotMap : IsQuotientMap (puncturedQuotMap f) := by
  let Q : Unit ⊕ (I × X ⊕ Y) → MappingCone f :=
    Sum.elim (fun _ ↦ apex f) (Sum.elim (⇑(mkCyl f)) (⇑(mkBase f)))
  have hQ : IsQuotientMap ((puncturedCone f).restrictPreimage Q) :=
    isQuotientMap_sumElim.restrictPreimage_isOpen isOpen_puncturedCone
  let j0 : posInterval × X → I × X := fun q ↦ (q.1.val, q.2)
  have hj0 : IsOpenEmbedding j0 :=
    isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  let j : posInterval × X ⊕ Y → Unit ⊕ (I × X ⊕ Y) := Sum.inr ∘ Sum.map j0 id
  have hj_open : IsOpenEmbedding j := IsOpenEmbedding.inr.comp (.of_continuous_injective_isOpenMap
    (hj0.continuous.sumMap continuous_id) (hj0.injective.sumMap Function.injective_id)
    (hj0.isOpenMap.sumMap IsOpenMap.id))
  have hj_range : Set.range j = Q ⁻¹' puncturedCone f := by
    ext a; rcases a with _ | (⟨s, x⟩ | y)
    · refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ha ↦ (ha rfl).elim⟩; nomatch h
    · change (∃ w, j w = .inr (.inl (s, x))) ↔ mkCyl f (s, x) ≠ apex f
      rw [ne_eq, mkCyl_eq_apex_iff]; refine ⟨?_, fun hs ↦ ⟨.inl (⟨s, hs⟩, x), rfl⟩⟩
      rintro ⟨⟨⟨s', hs'⟩, _⟩ | _, h⟩
      · injection h with h'; injection h' with h''; exact (Prod.mk.inj h'').1 ▸ hs'
      · nomatch h
    · exact iff_of_true ⟨.inr y, rfl⟩ (mkBase_ne_apex y)
  let e : (posInterval × X ⊕ Y) ≃ₜ Q ⁻¹' puncturedCone f :=
    hj_open.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hj_range)
  have hcomp : ⇑(puncturedQuotMap f) = ((puncturedCone f).restrictPreimage Q) ∘ e := by
    funext w; rcases w with ⟨⟨s, hs⟩, x⟩ | y <;> rfl
  exact hcomp ▸ hQ.comp e.isQuotientMap

private def baseToPunctured (f : C(X, Y)) : C(Y, puncturedCone f) :=
  ⟨fun y ↦ ⟨mkBase f y, mkBase_ne_apex y⟩, (mkBase f).continuous.subtype_mk _⟩

private lemma convexComb_ne_zero_of_ne_zero {s : I} (hs : s ≠ 0) (t : I) :
    Set.Icc.convexComb s 1 t ≠ 0 := by
  have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm (Subtype.ext_iff.not.mp hs))
  have hle : (s : ℝ) ≤ (Set.Icc.convexComb s 1 t : ℝ) :=
    Subtype.coe_le_coe.mpr (Set.Icc.le_convexComb s.property.2 t)
  exact Subtype.ext_iff.not.mpr (ne_of_gt (lt_of_lt_of_le hspos hle))

private def puncturedToBase (f : C(X, Y)) : C(puncturedCone f, Y) :=
  isQuotientMap_puncturedQuotMap.lift
    ⟨Sum.elim (fun q : posInterval × X ↦ f q.2) id,
      continuous_sum_dom.mpr ⟨f.continuous.comp continuous_snd, continuous_id⟩⟩
    fun a b hab ↦ by
      have hab1 : (puncturedQuotMap f a).val = (puncturedQuotMap f b).val :=
          congrArg Subtype.val hab
      rcases a with ⟨⟨s, hs⟩, x⟩ | y <;> rcases b with ⟨⟨_, _⟩, x'⟩ | y'
      · rcases mkCyl_eq_mkCyl_iff.mp hab1 with ⟨-, rfl⟩ | ⟨rfl, -⟩ | ⟨-, -, hfx⟩
        exacts [rfl, (hs rfl).elim, hfx]
      · exact (mkCyl_eq_mkBase_iff.mp hab1).2
      · exact (mkBase_eq_mkCyl_iff.mp hab1).2.symm
      · exact mkBase_inj.mp hab1

private lemma puncturedToBase_comp :
    (puncturedToBase f).comp (puncturedQuotMap f) =
      ⟨Sum.elim (fun q : posInterval × X ↦ f q.2) id,
        continuous_sum_dom.mpr ⟨f.continuous.comp continuous_snd, continuous_id⟩⟩ :=
  isQuotientMap_puncturedQuotMap.lift_comp _ _

private lemma puncturedToBase_mkBase (y : Y) : puncturedToBase f (baseToPunctured f y) = y :=
  DFunLike.congr_fun (puncturedToBase_comp (f := f)) (Sum.inr y)

private def baseHomotopyEquivPunctured (f : C(X, Y)) :
    ContinuousMap.HomotopyEquiv Y (puncturedCone f) := by
  let raw : I × (posInterval × X ⊕ Y) → puncturedCone f := fun p ↦
    match p.2 with
    | .inl q => ⟨mkCyl f (Set.Icc.convexComb q.1.val 1 p.1, q.2),
        mkCyl_eq_apex_iff.not.mpr (convexComb_ne_zero_of_ne_zero q.1.property p.1)⟩
    | .inr y => baseToPunctured f y
  have hraw_cont : Continuous raw := by
    rw [← Homeomorph.prodSumDistrib.symm.comp_continuous_iff', continuous_sum_dom]
    refine ⟨Continuous.subtype_mk ?_ _, (baseToPunctured f).continuous.comp continuous_snd⟩
    exact (mkCyl f).continuous.comp ((Set.Icc.continuous_convexComb_prod.comp
      ((continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_const.prodMk continuous_fst))).prodMk (continuous_snd.comp continuous_snd))
  have hraw_eq (t : I) (a b : posInterval × X ⊕ Y)
      (hab : puncturedQuotMap f a = puncturedQuotMap f b) : raw (t, a) = raw (t, b) := by
    have hab1 : (puncturedQuotMap f a).val = (puncturedQuotMap f b).val := congrArg Subtype.val hab
    apply Subtype.ext
    rcases a with ⟨⟨s, hs⟩, x⟩ | y <;> rcases b with ⟨⟨s', _⟩, x'⟩ | y'
    · rcases mkCyl_eq_mkCyl_iff.mp hab1 with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl, hfx⟩
      · rfl
      · exact (hs rfl).elim
      · change mkCyl f (Set.Icc.convexComb 1 1 t, x) = mkCyl f (Set.Icc.convexComb 1 1 t, x')
        rw [Set.Icc.convexComb_eq, mkCyl_one, mkCyl_one, hfx]
    · obtain ⟨rfl, rfl⟩ := mkCyl_eq_mkBase_iff.mp hab1
      change mkCyl f (Set.Icc.convexComb 1 1 t, x) = mkBase f (f x)
      rw [Set.Icc.convexComb_eq, mkCyl_one]
    · obtain ⟨rfl, rfl⟩ := mkBase_eq_mkCyl_iff.mp hab1
      change mkBase f (f x') = mkCyl f (Set.Icc.convexComb 1 1 t, x')
      rw [Set.Icc.convexComb_eq, mkCyl_one]
    · exact hab1
  let f₀ : C(posInterval × X ⊕ Y, puncturedCone f) := puncturedQuotMap f
  let F : f₀.Homotopy (((baseToPunctured f).comp (puncturedToBase f)).comp f₀) :=
    { toFun := raw
      continuous_toFun := hraw_cont
      map_zero_left := fun w ↦ by
        rcases w with ⟨⟨s, hs⟩, x⟩ | y
        · apply Subtype.ext; change mkCyl f (Set.Icc.convexComb s 1 0, x) = mkCyl f (s, x)
          rw [Set.Icc.convexComb_zero]
        · rfl
      map_one_left := fun w ↦ by
        rcases w with ⟨⟨s, hs⟩, x⟩ | y
        · apply Subtype.ext
          let q0 : posInterval × X := (⟨s, hs⟩, x)
          have hproj : puncturedToBase f (puncturedQuotMap f (Sum.inl q0)) = f x :=
            DFunLike.congr_fun (puncturedToBase_comp (f := f)) (Sum.inl q0)
          change mkCyl f (Set.Icc.convexComb s 1 1, x) =
            mkBase f (puncturedToBase f (puncturedQuotMap f (Sum.inl q0)))
          rw [Set.Icc.convexComb_one, mkCyl_one, hproj]
        · apply Subtype.ext
          change mkBase f y = mkBase f (puncturedToBase f (baseToPunctured f y))
          rw [puncturedToBase_mkBase] }
  exact
    { toFun := baseToPunctured f
      invFun := puncturedToBase f
      left_inv := by
        rw [show (puncturedToBase f).comp (baseToPunctured f) = .id Y from
          ContinuousMap.ext puncturedToBase_mkBase]
      right_inv :=
        ⟨(isQuotientMap_puncturedQuotMap.liftHomotopy F hraw_eq (fun _ ↦ rfl) (fun _ ↦ rfl)).symm⟩ }

private abbrev openCollarInterval : Set I := Set.Ioo (0 : I) oneHalf

private lemma oneQuarter_mem_openCollarInterval : oneQuarter ∈ openCollarInterval := by
  constructor <;> change (_ : ℝ) < (_ : ℝ) <;> norm_num [oneQuarter, oneHalf]

private def collarMap (f : C(X, Y)) : openCollarInterval × X → MappingCone f :=
  fun q ↦ mkCyl f (q.1.val, q.2)

private lemma isOpenEmbedding_collarMap : IsOpenEmbedding (collarMap f) := by
  have hsub : IsOpenEmbedding (fun q : openCollarInterval × X ↦ (q.1.val, q.2)) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  refine .of_continuous_injective_isOpenMap ((mkCyl f).continuous.comp hsub.continuous)
    (fun ⟨⟨s, hs0, hs1⟩, x⟩ ⟨⟨t, _, _⟩, x'⟩ heq ↦ ?_) (fun O hO ↦ ?_)
  · have hs1' : s ≠ 1 := fun h1 ↦ by
      have hlt : (s : ℝ) < 1 / 2 := hs1; rw [h1] at hlt; norm_num at hlt
    rcases mkCyl_eq_mkCyl_iff.mp heq with ⟨hst, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Prod.ext (Subtype.ext hst) rfl
    · exact (ne_of_gt hs0 rfl).elim
    · exact (hs1' rfl).elim
  · refine isOpen_iff_preimages.mpr ⟨?_, ?_⟩
    · have hpre : mkCyl f ⁻¹' (collarMap f '' O) =
          (fun q : openCollarInterval × X ↦ (q.1.val, q.2)) '' O := by
        ext ⟨s, x⟩
        refine ⟨?_, fun ⟨w, hw, hw_eq⟩ ↦ ⟨w, hw, congrArg (mkCyl f) hw_eq⟩⟩
        rintro ⟨⟨⟨t, ht0, ht1⟩, x'⟩, hO', heq⟩
        have ht1' : t ≠ 1 := fun h1 ↦ by
          have hlt : (t : ℝ) < 1 / 2 := ht1; rw [h1] at hlt; norm_num at hlt
        rcases mkCyl_eq_mkCyl_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact ⟨(⟨t, ht0, ht1⟩, x'), hO', rfl⟩
        · exact (ne_of_gt ht0 rfl).elim
        · exact (ht1' rfl).elim
      exact hpre ▸ hsub.isOpenMap O hO
    · convert isOpen_empty using 1; ext y; constructor
      · rintro ⟨w, -, hw⟩
        have hlt : (w.1.val : ℝ) < 1 / 2 := w.1.property.2
        rw [(mkCyl_eq_mkBase_iff.mp hw).1] at hlt; norm_num at hlt
      · exact False.elim

private lemma range_collarMap : Set.range (collarMap f) = upperConeSet f ∩ puncturedCone f := by
  ext z; refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨s, hs0, hs1⟩, x⟩, rfl⟩
    exact ⟨(mkCyl_mem_upperConeSet_iff f).mpr hs1, mkCyl_eq_apex_iff.not.mpr (ne_of_gt hs0)⟩
  · rintro ⟨hcap, hpunc⟩
    induction z using MappingCone.ind with
    | hapex => exact (hpunc rfl).elim
    | hcyl q =>
      rcases q with ⟨s, x⟩
      have hs0 : s ≠ 0 := mkCyl_eq_apex_iff.not.mp hpunc
      have hs1 : (s : ℝ) < 1 / 2 := (mkCyl_mem_upperConeSet_iff f).mp hcap
      exact ⟨(⟨s, lt_of_le_of_ne s.property.1 (Ne.symm hs0), hs1⟩, x), rfl⟩
    | hbase y => exact (mkBase_notMem_upperConeSet f y hcap).elim

private def midSliceEquivOverlap (f : C(X, Y)) :
    ContinuousMap.HomotopyEquiv X ↥(upperConeSet f ∩ puncturedCone f) :=
  have hmem (q : I × (openCollarInterval × X)) :
      Set.Icc.convexComb oneQuarter q.2.1.val q.1 ∈ openCollarInterval := by
    have hs0 : 0 < (q.2.1.val : ℝ) := q.2.1.property.1
    have hs1 : (q.2.1.val : ℝ) < 1 / 2 := q.2.1.property.2
    constructor <;> change (_ : ℝ) < (_ : ℝ) <;>
      simp only [Set.Icc.coe_convexComb, Set.Icc.coe_zero, oneQuarter, oneHalf] <;>
      nlinarith [q.1.property.1, q.1.property.2, hs0, hs1]
  ({ toFun := ⟨fun x ↦ (⟨oneQuarter, oneQuarter_mem_openCollarInterval⟩, x),
        continuous_const.prodMk continuous_id⟩
     invFun := ContinuousMap.snd
     left_inv := ContinuousMap.Homotopic.refl _
     right_inv := ⟨{
       toFun := fun q ↦ (⟨Set.Icc.convexComb oneQuarter q.2.1.val q.1, hmem q⟩, q.2.2)
       continuous_toFun := ((Set.Icc.continuous_convexComb_prod.comp
         (continuous_const.prodMk ((continuous_subtypeVal.comp
           (continuous_fst.comp continuous_snd)).prodMk continuous_fst))).subtype_mk hmem).prodMk
         (continuous_snd.comp continuous_snd)
       map_zero_left := fun p ↦ Prod.ext (Subtype.ext (Set.Icc.convexComb_zero _ _)) rfl
       map_one_left := fun p ↦ Prod.ext (Subtype.ext (Set.Icc.convexComb_one _ _)) rfl }⟩ } :
    ContinuousMap.HomotopyEquiv X (openCollarInterval × X)).trans
    (isOpenEmbedding_collarMap.isEmbedding.toHomeomorph.trans
      (.setCongr range_collarMap)).toHomotopyEquiv

private lemma isPathConnected_upperConeSet_inter_puncturedCone [PathConnectedSpace X] :
    IsPathConnected (upperConeSet f ∩ puncturedCone f) := by
  let _ : PathConnectedSpace ↥(upperConeSet f ∩ puncturedCone f) :=
    (midSliceEquivOverlap f).pathConnectedSpace
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

private lemma isPathConnected_puncturedCone [PathConnectedSpace Y] :
    IsPathConnected (puncturedCone f) := by
  let _ : PathConnectedSpace (puncturedCone f) :=
    (baseHomotopyEquivPunctured f).pathConnectedSpace
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

private def meridianPathInPunctured (f : C(X, Y)) (x₀ : X) :
    Path (⟨mkCyl f (oneQuarter, x₀),
      mkCyl_eq_apex_iff.not.mpr (ne_of_gt oneQuarter_mem_openCollarInterval.1)⟩ : puncturedCone f)
      (baseToPunctured f (f x₀)) where
  toFun t := ⟨mkCyl f (Set.Icc.convexComb oneQuarter 1 t, x₀),
    mkCyl_eq_apex_iff.not.mpr
      (convexComb_ne_zero_of_ne_zero (ne_of_gt oneQuarter_mem_openCollarInterval.1) t)⟩
  continuous_toFun := Continuous.subtype_mk
    ((mkCyl f).continuous.comp
      ((Set.Icc.continuous_convexComb oneQuarter 1).prodMk continuous_const)) _
  source' := Subtype.ext (congrArg (fun s ↦ mkCyl f (s, x₀)) (Set.Icc.convexComb_zero oneQuarter 1))
  target' := Subtype.ext ((congrArg (fun s ↦ mkCyl f (s, x₀))
    (Set.Icc.convexComb_one oneQuarter 1)).trans (mkCyl_one x₀))

/-- When `X` and `Y` are path-connected, the base inclusion `mkBase f : Y → MappingCone f`
induces a surjective homomorphism on fundamental groups at `f x₀`. -/
theorem surjective_map_mkBase [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y)) (x₀ : X) :
    Function.Surjective (FundamentalGroup.map (mkBase f) (f x₀)) := by
  let z₀ : MappingCone f := mkCyl f (oneQuarter, x₀)
  have hzA : z₀ ∈ upperConeSet f :=
    (mkCyl_mem_upperConeSet_iff f).mpr oneQuarter_mem_openCollarInterval.2
  have hzB : z₀ ∈ puncturedCone f :=
    mkCyl_eq_apex_iff.not.mpr (ne_of_gt oneQuarter_mem_openCollarInterval.1)
  have hAsimple : IsSimplyConnected (upperConeSet f) := isSimplyConnected_upperConeSet
  have hsurj_lift := vanKampenLift_surjective hzA hzB interior_upperConeSet_union_puncturedCone
    hAsimple.isPathConnected isPathConnected_puncturedCone
    isPathConnected_upperConeSet_inter_puncturedCone
  have hsurj_subB : Function.Surjective
      (FundamentalGroup.map (ContinuousMap.subtypeVal (puncturedCone f)) ⟨z₀, hzB⟩) := by
    intro g; obtain ⟨w, rfl⟩ := hsurj_lift g
    let _ : SimplyConnectedSpace (upperConeSet f) := hAsimple.simplyConnectedSpace
    refine ⟨Monoid.Coprod.lift 1 (MonoidHom.id _) w, ?_⟩
    induction w using Monoid.Coprod.induction_on with
    | inl a => rw [Subsingleton.elim a 1, map_one, map_one, map_one, map_one]; rfl
    | inr b =>
      exact (vanKampenLift_apply_inr (upperConeSet f) (puncturedCone f) z₀ hzA hzB).symm
    | mul u v hu hv => rw [map_mul, map_mul, map_mul, hu, hv]; rfl
  have hsurj_subB_base := FundamentalGroup.map_surjective_of_path
    (ContinuousMap.subtypeVal (puncturedCone f)) (meridianPathInPunctured f x₀) hsurj_subB
  have hmkBase_eq : mkBase f =
      (ContinuousMap.subtypeVal (puncturedCone f)).comp (baseToPunctured f) := rfl
  rw [hmkBase_eq, FundamentalGroup.map_comp]
  exact hsurj_subB_base.comp
    ((baseHomotopyEquivPunctured f).fundamentalGroup_map_bijective (f x₀)).surjective

/-- When `X` and `Y` are path-connected, the kernel of
`(mkBase f)_* : π₁(Y, f x₀) →* π₁(MappingCone f, mkBase f (f x₀))` equals the normal closure of
`Set.range (FundamentalGroup.map f x₀)`. -/
theorem ker_map_mkBase [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y)) (x₀ : X) :
    (FundamentalGroup.map (mkBase f) (f x₀)).ker =
      Subgroup.normalClosure (Set.range (FundamentalGroup.map f x₀)) := by
  refine le_antisymm ?_ (normalClosure_range_le_ker f x₀)
  let N := Subgroup.normalClosure (Set.range (FundamentalGroup.map f x₀))
  let q : FundamentalGroup Y (f x₀) →* FundamentalGroup Y (f x₀) ⧸ N := QuotientGroup.mk' N
  let z₀ : MappingCone f := mkCyl f (oneQuarter, x₀)
  have hzA : z₀ ∈ upperConeSet f :=
    (mkCyl_mem_upperConeSet_iff f).mpr oneQuarter_mem_openCollarInterval.2
  have hzB : z₀ ∈ puncturedCone f :=
    mkCyl_eq_apex_iff.not.mpr (ne_of_gt oneQuarter_mem_openCollarInterval.1)
  have hzAB : z₀ ∈ upperConeSet f ∩ puncturedCone f := Set.mem_inter hzA hzB
  let γV := meridianPathInPunctured f x₀
  let eV : FundamentalGroup Y (f x₀) ≃*
      FundamentalGroup (puncturedCone f) (baseToPunctured f (f x₀)) :=
    MulEquiv.ofBijective (FundamentalGroup.map (baseToPunctured f) (f x₀))
      ((baseHomotopyEquivPunctured f).fundamentalGroup_map_bijective (f x₀))
  let φB : FundamentalGroup (puncturedCone f) ⟨z₀, hzB⟩ →* FundamentalGroup Y (f x₀) :=
    eV.symm.toMonoidHom.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath γV).toMonoidHom
  have hφB_slice (g : FundamentalGroup X x₀) :
      φB (FundamentalGroup.map (ContinuousMap.inclusion Set.inter_subset_right) ⟨z₀, hzAB⟩
        (FundamentalGroup.map (midSliceEquivOverlap f).toFun x₀ g)) =
        FundamentalGroup.map f x₀ g := by
    apply eV.injective
    have lhs_eq :
        eV (φB (FundamentalGroup.map (ContinuousMap.inclusion Set.inter_subset_right) ⟨z₀, hzAB⟩
          (FundamentalGroup.map (midSliceEquivOverlap f).toFun x₀ g))) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath γV
          (FundamentalGroup.map ((ContinuousMap.inclusion Set.inter_subset_right).comp
            (midSliceEquivOverlap f).toFun) x₀ g) := by
      refine (eV.apply_symm_apply _).trans ?_
      rw [FundamentalGroup.map_comp, MonoidHom.comp_apply]; rfl
    have rhs_eq : eV (FundamentalGroup.map f x₀ g) =
        FundamentalGroup.map ((baseToPunctured f).comp f) x₀ g := by
      rw [FundamentalGroup.map_comp, MonoidHom.comp_apply]; rfl
    rw [lhs_eq, rhs_eq]
    let Hmer : ((ContinuousMap.inclusion Set.inter_subset_right).comp
        (midSliceEquivOverlap f).toFun).Homotopy ((baseToPunctured f).comp f) :=
      { toFun := fun p ↦ ⟨mkCyl f (Set.Icc.convexComb oneQuarter 1 p.1, p.2),
          mkCyl_eq_apex_iff.not.mpr
            (convexComb_ne_zero_of_ne_zero (ne_of_gt oneQuarter_mem_openCollarInterval.1) p.1)⟩
        continuous_toFun := Continuous.subtype_mk ((mkCyl f).continuous.comp
          (((Set.Icc.continuous_convexComb oneQuarter 1).comp continuous_fst).prodMk
            continuous_snd)) _
        map_zero_left := fun x ↦ Subtype.ext
          (congrArg (fun s ↦ mkCyl f (s, x)) (Set.Icc.convexComb_zero oneQuarter 1))
        map_one_left := fun x ↦ Subtype.ext ((congrArg (fun s ↦ mkCyl f (s, x))
          (Set.Icc.convexComb_one oneQuarter 1)).trans (mkCyl_one x)) }
    have heval : Hmer.evalAt x₀ = γV := by ext t; rfl
    exact heval ▸ Hmer.fundamentalGroupMulEquivOfPath_evalAt_map x₀ g
  let fA : FundamentalGroup (upperConeSet f) ⟨z₀, hzA⟩ →* FundamentalGroup Y (f x₀) ⧸ N := 1
  let fB : FundamentalGroup (puncturedCone f) ⟨z₀, hzB⟩ →* FundamentalGroup Y (f x₀) ⧸ N :=
    q.comp φB
  have hcompat : fA.comp (FundamentalGroup.map (ContinuousMap.inclusion Set.inter_subset_left)
      ⟨z₀, hzAB⟩) =
      fB.comp (FundamentalGroup.map (ContinuousMap.inclusion Set.inter_subset_right)
        ⟨z₀, hzAB⟩) := by
    refine MonoidHom.ext fun w ↦ ?_
    obtain ⟨g, rfl⟩ := ((midSliceEquivOverlap f).fundamentalGroup_map_bijective x₀).surjective w
    have hq0 : q (FundamentalGroup.map f x₀ g) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨g, rfl⟩)
    exact ((congrArg q (hφB_slice g)).trans hq0).symm
  have hAsimple : IsSimplyConnected (upperConeSet f) := isSimplyConnected_upperConeSet
  let desc := vanKampenDesc interior_upperConeSet_union_puncturedCone hAsimple.isPathConnected
    isPathConnected_puncturedCone isPathConnected_upperConeSet_inter_puncturedCone hzA hzB fA fB
    hcompat
  intro y hy
  refine (QuotientGroup.eq_one_iff y).mp ?_
  let b₀ := (FundamentalGroup.fundamentalGroupMulEquivOfPath γV).symm (eV y)
  have h1 : fB b₀ = q y := by
    change q (eV.symm (FundamentalGroup.fundamentalGroupMulEquivOfPath γV b₀)) = q y
    rw [MulEquiv.apply_symm_apply, eV.symm_apply_apply]
  have hdesc := vanKampenDesc_map_right interior_upperConeSet_union_puncturedCone
    hAsimple.isPathConnected isPathConnected_puncturedCone
    isPathConnected_upperConeSet_inter_puncturedCone hzA hzB fA fB hcompat b₀
  have hmap_zero :
      (FundamentalGroup.map (ContinuousMap.subtypeVal (puncturedCone f)) ⟨z₀, hzB⟩ b₀ :
        FundamentalGroup (MappingCone f) z₀) = 1 := by
    apply (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (γV.map (ContinuousMap.subtypeVal (puncturedCone f)).continuous)).injective
    refine (FundamentalGroup.map_fundamentalGroupMulEquivOfPath
      (ContinuousMap.subtypeVal (puncturedCone f)) γV b₀).symm.trans ?_
    rw [MulEquiv.apply_symm_apply, map_one]
    exact (DFunLike.congr_fun (FundamentalGroup.map_comp
      (ContinuousMap.subtypeVal (puncturedCone f)) (baseToPunctured f) (f x₀)) y).symm.trans
      (MonoidHom.mem_ker.mp hy)
  exact h1.symm.trans (hdesc.symm.trans ((congrArg desc hmap_zero).trans (map_one desc)))

/-- Canonical fundamental-group presentation isomorphism for the mapping cone `MappingCone f` of
`f : C(X, Y)` between path-connected spaces:
`π₁(Y, f x₀) ⧸ normalClosure (Set.range (f_*)) ≃* π₁(MappingCone f, mkBase f (f x₀))`. -/
def fundamentalGroupQuotientEquiv [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y)) (x₀ : X) :
    FundamentalGroup Y (f x₀) ⧸
        Subgroup.normalClosure (Set.range (FundamentalGroup.map f x₀)) ≃*
      FundamentalGroup (MappingCone f) (mkBase f (f x₀)) :=
  QuotientGroup.liftEquiv _ (surjective_map_mkBase f x₀) (ker_map_mkBase f x₀).symm

/-- Definitional expansion of `MappingCone.fundamentalGroupQuotientEquiv f x₀` via
`QuotientGroup.liftEquiv`. -/
lemma fundamentalGroupQuotientEquiv_def [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y)) (x₀ : X) :
    fundamentalGroupQuotientEquiv f x₀ =
      QuotientGroup.liftEquiv _ (surjective_map_mkBase f x₀) (ker_map_mkBase f x₀).symm := (rfl)

/-- On a coset `QuotientGroup.mk g`, `MappingCone.fundamentalGroupQuotientEquiv f x₀` evaluates
to `FundamentalGroup.map (MappingCone.mkBase f) (f x₀) g`. -/
@[simp, grind =]
lemma fundamentalGroupQuotientEquiv_mk [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y)) (x₀ : X) (g : FundamentalGroup Y (f x₀)) :
    fundamentalGroupQuotientEquiv f x₀ (QuotientGroup.mk g) =
      FundamentalGroup.map (mkBase f) (f x₀) g :=
  QuotientGroup.liftEquiv_mk _ (surjective_map_mkBase f x₀) (ker_map_mkBase f x₀).symm g

/-- The inverse `(MappingCone.fundamentalGroupQuotientEquiv f x₀).symm` sends
`FundamentalGroup.map (MappingCone.mkBase f) (f x₀) g` back to `QuotientGroup.mk g`. -/
@[simp, grind =]
lemma fundamentalGroupQuotientEquiv_symm_map_mkBase [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y)) (x₀ : X) (g : FundamentalGroup Y (f x₀)) :
    (fundamentalGroupQuotientEquiv f x₀).symm (FundamentalGroup.map (mkBase f) (f x₀) g) =
      QuotientGroup.mk g :=
  (fundamentalGroupQuotientEquiv f x₀).symm_apply_eq.mpr
    (fundamentalGroupQuotientEquiv_mk f x₀ g).symm

/-- For a continuous map `f : C(X, Y)` between path-connected spaces and any basepoint `x₀ : X`,
`MappingCone f` is simply connected if and only if
`Subgroup.normalClosure (Set.range (FundamentalGroup.map f x₀)) = ⊤`. -/
theorem simplyConnectedSpace_iff [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y)) (x₀ : X) :
    SimplyConnectedSpace (MappingCone f) ↔
      Subgroup.normalClosure (Set.range (FundamentalGroup.map f x₀)) = ⊤ := by
  refine ⟨fun _ ↦ eq_top_iff.mpr fun g _ ↦ ?_, fun htop ↦ ?_⟩
  · rw [← ker_map_mkBase f x₀, MonoidHom.mem_ker]; exact Subsingleton.elim _ 1
  · let N := Subgroup.normalClosure (Set.range (FundamentalGroup.map f x₀))
    have _ : Subsingleton (FundamentalGroup Y (f x₀) ⧸ N) := ⟨fun a b ↦ by
      induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
      have hN : N = ⊤ := htop
      exact ((QuotientGroup.eq_one_iff a).mpr (hN.symm ▸ Subgroup.mem_top a)).trans
        ((QuotientGroup.eq_one_iff b).mpr (hN.symm ▸ Subgroup.mem_top b)).symm⟩
    have _ : Subsingleton (FundamentalGroup (MappingCone f) (mkBase f (f x₀))) :=
      (fundamentalGroupQuotientEquiv f x₀).symm.injective.subsingleton
    exact simplyConnectedSpace_of_subsingleton_fundamentalGroup (mkBase f (f x₀))

/-- If `X` and `Y` are path-connected and `FundamentalGroup.map f x₀` is surjective for some
`x₀ : X`, then `MappingCone f` is simply connected. -/
theorem simplyConnectedSpace_of_surjective_map [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y)) {x₀ : X} (hsurj : Function.Surjective (FundamentalGroup.map f x₀)) :
    SimplyConnectedSpace (MappingCone f) := by
  rw [simplyConnectedSpace_iff f x₀, eq_top_iff]
  intro g _; obtain ⟨h, rfl⟩ := hsurj g; exact Subgroup.subset_normalClosure ⟨h, rfl⟩

end Basic

/-- Positive `[Nontrivial]` witness: the mapping cone of the identity map on `Circle` is simply
connected. -/
theorem simplyConnectedSpace_id_circle :
    SimplyConnectedSpace (MappingCone (ContinuousMap.id Circle)) :=
  simplyConnectedSpace_of_surjective_map (ContinuousMap.id Circle) (x₀ := (1 : Circle))
    fun g ↦ ⟨g, DFunLike.congr_fun (FundamentalGroup.map_id (1 : Circle)) g⟩

/-- Negative `[Nontrivial]` witness: the mapping cone of the constant map on `Circle` at `1` has
fundamental group isomorphic to `π₁(Circle, 1) ≃* Multiplicative ℤ` and is not simply connected. -/
theorem not_simplyConnectedSpace_const_circle :
    ¬ SimplyConnectedSpace (MappingCone (ContinuousMap.const Circle (1 : Circle))) := by
  rw [simplyConnectedSpace_iff (ContinuousMap.const Circle (1 : Circle)) (1 : Circle)]
  intro htop
  have hle : Subgroup.normalClosure
      (Set.range (FundamentalGroup.map (ContinuousMap.const Circle (1 : Circle)) 1)) ≤ ⊥ := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨g, rfl⟩
    rw [Subgroup.coe_bot, Set.mem_singleton_iff]
    obtain ⟨q⟩ := g
    induction q using Path.Homotopic.Quotient.ind with
    | mk γ =>
      change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (γ.map (ContinuousMap.const Circle (1 : Circle)).continuous)) = 1
      have hconst : γ.map (ContinuousMap.const Circle (1 : Circle)).continuous = Path.refl 1 := by
        ext t; rfl
      rw [hconst]; rfl
  have hbot : (⊤ : Subgroup (FundamentalGroup Circle 1)) ≤ ⊥ := htop ▸ hle
  have hsub : Subsingleton (FundamentalGroup Circle 1) :=
    ⟨fun a b ↦ (Subgroup.mem_bot.mp (hbot (Subgroup.mem_top a))).trans
      (Subgroup.mem_bot.mp (hbot (Subgroup.mem_top b))).symm⟩
  have _ : Nontrivial (FundamentalGroup Circle 1) := Circle.nontrivial_fundamentalGroup 1
  exact not_subsingleton (FundamentalGroup Circle 1) hsub

end MappingCone

end TauCeti

end
