module

public import PaperLib.RepresentationTheory.HallAlgebra.FramedQuiver
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RepresentationTheory.Quiver.Preprojective.MomentMap

/-!
# Nakajima's Framed Moment Map and Crawley-Boevey's Augmentation Quiver

For a field `k` and a finite quiver `Q` with doubled quiver `Quiver.Symmetrify Q`, a doubled framed
representation `F : Quiver.FramedQuiverRep k (Symmetrify Q) W` equips `F.rep` with incoming framing
maps `I_v : W_v →ₗ[k] M_v` and outgoing co-framing maps `J_v : M_v →ₗ[k] W_v`. This module defines
Nakajima's framed moment map `TauCeti.QuiverRep.framedMomentMap`, proves commutator trace-sum
identities and deformed preprojective fiber weight obstructions, constructs Crawley-Boevey's
augmentation quiver `TauCeti.AugmentedQuiver Q wVec` and augmented doubled representation
`TauCeti.QuiverRep.augmentedDoubledRep` on `TauCeti.QuiverRep.stdFramingSpace`, establishes the
vertex and `∞`-vertex moment-map dictionary, the zero-fiber equivalence, and Crawley-Boevey's Tits
quadratic form identity `TauCeti.titsForm_augmentedQuiver`, and exhibits `[Nontrivial]` witnesses
over `ℚ`.

## Main declarations

- `TauCeti.AugmentedQuiver`, `TauCeti.AugmentedQuiver.ofVertex`, `TauCeti.AugmentedQuiver.infty`,
  `TauCeti.AugmentedQuiver.optionEquiv`, `TauCeti.AugmentedQuiver.casesOn`,
  `TauCeti.AugmentedQuiver.instQuiver`, `TauCeti.AugmentedQuiver.framingArrowEquiv`,
  `TauCeti.AugmentedQuiver.baseArrowEquiv`, `TauCeti.AugmentedQuiver.sum_univ`,
  `TauCeti.AugmentedQuiver.card_hom_ofVertex_ofVertex`,
  `TauCeti.AugmentedQuiver.card_hom_infty_ofVertex`,
  `TauCeti.AugmentedQuiver.card_hom_ofVertex_infty`,
  `TauCeti.AugmentedQuiver.card_hom_infty_infty`, `TauCeti.titsForm_augmentedQuiver`:
  Crawley-Boevey's augmentation quiver $Q^{\mathbf{w}}$ and its augmented Tits quadratic form.
- `TauCeti.QuiverRep.framedMomentMap`, `TauCeti.QuiverRep.sum_trace_momentMap`,
  `TauCeti.QuiverRep.sum_trace_inMap_comp_outMap_eq_sum_trace_outMap_comp_inMap`,
  `TauCeti.QuiverRep.sum_trace_framedMomentMap_eq_sum_trace_inMap_comp_outMap`,
  `TauCeti.QuiverRep.sum_trace_framedMomentMap_eq_sum_trace_outMap_comp_inMap`,
  `TauCeti.QuiverRep.sum_dimVector_mul_eq_zero_of_momentMap_eq_smul_id`,
  `TauCeti.QuiverRep.sum_mul_dimVector_eq_zero_of_momentMap_eq_intCast_smul_id`: Nakajima's framed
  moment map, trace-sum identities, and deformed preprojective fiber weight obstructions.
- `TauCeti.QuiverRep.stdFramingSpace`, `TauCeti.QuiverRep.stdFramingSpaceEquiv`,
  `TauCeti.QuiverRep.augmentedDoubledPrefunctor`, `TauCeti.QuiverRep.augmentedDoubledRep`,
  `TauCeti.QuiverRep.augVertexSomeEquiv`, `TauCeti.QuiverRep.augVertexInftyEquiv`,
  `TauCeti.QuiverRep.momentMap_augmentedDoubledRep_ofVertex`,
  `TauCeti.QuiverRep.momentMap_augmentedDoubledRep_infty`,
  `TauCeti.QuiverRep.forall_momentMap_augmentedDoubledRep_eq_zero_iff`: Crawley-Boevey's augmented
  doubled representation, moment-map dictionary, and zero-fiber equivalence.
- `TauCeti.QuiverRep.exists_nontrivial_framedMomentMap_eq_zero`,
  `TauCeti.QuiverRep.exists_framedMomentMap_ne_zero`: positive and negative witnesses over `ℚ`.
-/

public section

namespace TauCeti

open scoped BigOperators ZeroObject
open CategoryTheory CategoryTheory.Limits _root_.Quiver

universe u v w t m

/-! ### Crawley-Boevey's Augmentation Quiver and Tits Quadratic Form -/

/-- Crawley-Boevey's augmentation quiver $Q^{\mathbf{w}}$ on `Option Q` adjoining `none` (`∞`) with
`wVec i` incoming framing arrows `∞ ⟶ i` at each vertex `i : Q`. -/
@[expose, nolint unusedArguments]
def AugmentedQuiver (Q : Type v) (_wVec : Q → ℕ) : Type v := Option Q

namespace AugmentedQuiver

/-- Inclusion of an original vertex `i : Q` into `AugmentedQuiver Q wVec`. -/
@[expose] def ofVertex {Q : Type v} (wVec : Q → ℕ) (i : Q) : AugmentedQuiver Q wVec := some i

/-- The adjoined framing vertex `∞` of `AugmentedQuiver Q wVec`. -/
@[expose] def infty {Q : Type v} (wVec : Q → ℕ) : AugmentedQuiver Q wVec := none

/-- Canonical bijection between `AugmentedQuiver Q wVec` and `Option Q`. -/
@[expose] def optionEquiv {Q : Type v} (wVec : Q → ℕ) : AugmentedQuiver Q wVec ≃ Option Q :=
  Equiv.refl (Option Q)

/-- Case analysis principle splitting `AugmentedQuiver Q wVec` into `infty` and `ofVertex`. -/
@[expose, elab_as_elim]
def casesOn {Q : Type v} {wVec : Q → ℕ} {motive : AugmentedQuiver Q wVec → Sort*}
    (x : AugmentedQuiver Q wVec) (hInfty : motive (infty wVec))
    (hVertex : ∀ v : Q, motive (ofVertex wVec v)) : motive x := Option.casesOn x hInfty hVertex

/-- `optionEquiv` sends an original vertex `ofVertex wVec i` to `some i`. -/
@[simp, grind =] theorem optionEquiv_ofVertex {Q : Type v} (wVec : Q → ℕ) (i : Q) :
    optionEquiv wVec (ofVertex wVec i) = some i := rfl

/-- `optionEquiv` sends the adjoined vertex `infty wVec` to `none`. -/
@[simp, grind =] theorem optionEquiv_infty {Q : Type v} (wVec : Q → ℕ) :
    optionEquiv wVec (infty wVec) = none := rfl

/-- `(optionEquiv wVec).symm` sends `some i` to `ofVertex wVec i`. -/
@[simp, grind =] theorem optionEquiv_symm_some {Q : Type v} (wVec : Q → ℕ) (i : Q) :
    (optionEquiv wVec).symm (some i) = ofVertex wVec i := rfl

/-- `(optionEquiv wVec).symm` sends `none` to `infty wVec`. -/
@[simp, grind =] theorem optionEquiv_symm_none {Q : Type v} (wVec : Q → ℕ) :
    (optionEquiv wVec).symm none = infty wVec := rfl

/-- Quiver structure on `AugmentedQuiver Q wVec` with `ULift.{w} (Fin (wVec i))` framing arrows
`infty ⟶ ofVertex i`, original arrows `i ⟶ j` between base vertices, and no arrows into `infty`. -/
instance instQuiver {Q : Type v} [_root_.Quiver.{w} Q] (wVec : Q → ℕ) :
    _root_.Quiver.{w} (AugmentedQuiver Q wVec) where
  Hom | some i, some j => i ⟶ j | none, some i => ULift.{w} (Fin (wVec i))
      | some _, none => PEmpty.{w + 1} | none, none => PEmpty.{w + 1}

/-- Equivalence indexing the `wVec i` incoming framing arrows `infty ⟶ ofVertex i`. -/
@[expose] def framingArrowEquiv {Q : Type v} [_root_.Quiver.{w} Q] (wVec : Q → ℕ) (i : Q) :
    Fin (wVec i) ≃ (infty wVec ⟶ ofVertex wVec i) := Equiv.ulift.symm

/-- Forward evaluation of `framingArrowEquiv` on an index `r : Fin (wVec i)`. -/
@[simp, grind =] theorem framingArrowEquiv_apply {Q : Type v} [_root_.Quiver.{w} Q] (wVec : Q → ℕ)
    (i : Q) (r : Fin (wVec i)) : framingArrowEquiv wVec i r = ULift.up r := rfl

/-- Inverse evaluation of `framingArrowEquiv` on a framing arrow `infty ⟶ ofVertex i`. -/
@[simp, grind =] theorem framingArrowEquiv_symm_apply {Q : Type v} [_root_.Quiver.{w} Q]
    (wVec : Q → ℕ) (i : Q) (a : infty wVec ⟶ ofVertex wVec i) :
    (framingArrowEquiv wVec i).symm a = ULift.down a := rfl

/-- Equivalence identifying arrows `ofVertex i ⟶ ofVertex j` with original arrows `i ⟶ j`. -/
@[expose] def baseArrowEquiv {Q : Type v} [_root_.Quiver.{w} Q] (wVec : Q → ℕ) (i j : Q) :
    (i ⟶ j) ≃ (ofVertex wVec i ⟶ ofVertex wVec j) := Equiv.refl (i ⟶ j)

/-- Forward evaluation of `baseArrowEquiv` on an arrow `a : i ⟶ j`. -/
@[simp, grind =] theorem baseArrowEquiv_apply {Q : Type v} [_root_.Quiver.{w} Q] (wVec : Q → ℕ)
    (i j : Q) (a : i ⟶ j) : baseArrowEquiv wVec i j a = a := rfl

/-- Inverse evaluation of `baseArrowEquiv` on a base arrow `ofVertex i ⟶ ofVertex j`. -/
@[simp, grind =] theorem baseArrowEquiv_symm_apply {Q : Type v} [_root_.Quiver.{w} Q]
    (wVec : Q → ℕ) (i j : Q) (a : ofVertex wVec i ⟶ ofVertex wVec j) :
    (baseArrowEquiv wVec i j).symm a = a := rfl

/-- Decidable vertex equality on `AugmentedQuiver Q wVec` inherited from `Option Q`. -/
instance instDecidableEq {Q : Type v} [DecidableEq Q] (wVec : Q → ℕ) :
    DecidableEq (AugmentedQuiver Q wVec) := inferInstanceAs (DecidableEq (Option Q))

/-- Finite vertex type instance on `AugmentedQuiver Q wVec` when `Q` is finite. -/
instance instFinite {Q : Type v} [Finite Q] (wVec : Q → ℕ) :
    Finite (AugmentedQuiver Q wVec) := inferInstanceAs (Finite (Option Q))

/-- `Fintype` instance on `AugmentedQuiver Q wVec` inherited from `Option Q`. -/
instance instFintype {Q : Type v} [Fintype Q] (wVec : Q → ℕ) :
    Fintype (AugmentedQuiver Q wVec) := inferInstanceAs (Fintype (Option Q))

/-- Finite arrow types on `AugmentedQuiver Q wVec` when `Q` has finite arrow types. -/
instance instFintypeHom {Q : Type v} [_root_.Quiver.{w} Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (wVec : Q → ℕ) : ∀ x y : AugmentedQuiver Q wVec, Fintype (x ⟶ y)
  | some i, some j => inferInstanceAs (Fintype (i ⟶ j))
  | none, some i => Fintype.ofEquiv (Fin (wVec i)) Equiv.ulift.symm
  | some _, none => inferInstanceAs (Fintype PEmpty.{w + 1})
  | none, none => inferInstanceAs (Fintype PEmpty.{w + 1})

/-- No outgoing arrows from an original vertex to `infty`. -/
instance instIsEmptyHomOfVertexInfty {Q : Type v} [_root_.Quiver.{w} Q] (wVec : Q → ℕ) (i : Q) :
    IsEmpty (ofVertex wVec i ⟶ infty wVec) := inferInstanceAs (IsEmpty PEmpty.{w + 1})

/-- No loop arrows at `infty`. -/
instance instIsEmptyHomInftyInfty {Q : Type v} [_root_.Quiver.{w} Q] (wVec : Q → ℕ) :
    IsEmpty (infty wVec ⟶ infty wVec) := inferInstanceAs (IsEmpty PEmpty.{w + 1})

/-- Summation over `AugmentedQuiver Q wVec` splits into `infty` plus original vertices. -/
theorem sum_univ {Q : Type v} [Fintype Q] (wVec : Q → ℕ) {M : Type*} [AddCommMonoid M]
    (f : AugmentedQuiver Q wVec → M) :
    ∑ x : AugmentedQuiver Q wVec, f x = f (infty wVec) + ∑ i : Q, f (ofVertex wVec i) := by
  rw [← (optionEquiv wVec).symm.sum_comp, Fintype.sum_option]; rfl

/-- Arrow count between base vertices in `AugmentedQuiver Q wVec` equals that in `Q`. -/
@[simp] theorem card_hom_ofVertex_ofVertex {Q : Type v} [_root_.Quiver.{w} Q] (wVec : Q → ℕ)
    (i j : Q) [Fintype (ofVertex wVec i ⟶ ofVertex wVec j)] [Fintype (i ⟶ j)] :
    Fintype.card (ofVertex wVec i ⟶ ofVertex wVec j) = Fintype.card (i ⟶ j) :=
  Fintype.card_congr (baseArrowEquiv wVec i j).symm

/-- Number of incoming framing arrows `infty ⟶ ofVertex i` equals `wVec i`. -/
@[simp] theorem card_hom_infty_ofVertex {Q : Type v} [_root_.Quiver.{w} Q] (wVec : Q → ℕ) (i : Q)
    [Fintype (infty wVec ⟶ ofVertex wVec i)] :
    Fintype.card (infty wVec ⟶ ofVertex wVec i) = wVec i := by
  rw [← Fintype.card_congr (framingArrowEquiv wVec i), Fintype.card_fin]

/-- Zero outgoing arrows `ofVertex i ⟶ infty` in `AugmentedQuiver Q wVec`. -/
theorem card_hom_ofVertex_infty {Q : Type v} [_root_.Quiver.{w} Q] (wVec : Q → ℕ) (i : Q)
    [Fintype (ofVertex wVec i ⟶ infty wVec)] :
    Fintype.card (ofVertex wVec i ⟶ infty wVec) = 0 := Fintype.card_eq_zero

/-- Zero loop arrows `infty ⟶ infty` in `AugmentedQuiver Q wVec`. -/
theorem card_hom_infty_infty {Q : Type v} [_root_.Quiver.{w} Q] (wVec : Q → ℕ)
    [Fintype (infty wVec ⟶ infty wVec)] :
    Fintype.card (infty wVec ⟶ infty wVec) = 0 := Fintype.card_eq_zero

end AugmentedQuiver

/-- Crawley-Boevey's augmented Tits quadratic form identity: on `(d, 1)` assigning `1` to `∞` and
`d i` to `i : Q`, `titsForm` on `AugmentedQuiver Q wVec` equals `1 + titsForm Q d - d · wVec`. -/
theorem titsForm_augmentedQuiver {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (wVec : Q → ℕ) (d : Q → ℤ) :
    titsForm (AugmentedQuiver Q wVec)
      (fun x ↦ Option.elim (AugmentedQuiver.optionEquiv wVec x) 1 d) =
      1 + titsForm Q d - _root_.Quiver.framingPairing Q d (fun i ↦ (wVec i : ℤ)) := by
  rw [titsForm_def, titsForm_def, eulerForm_eq_sum_card, eulerForm_eq_sum_card,
    _root_.Quiver.framingPairing_apply, AugmentedQuiver.sum_univ wVec,
    AugmentedQuiver.sum_univ wVec]
  simp_rw [AugmentedQuiver.sum_univ wVec]
  simp only [AugmentedQuiver.optionEquiv_infty, AugmentedQuiver.optionEquiv_ofVertex,
    Option.elim_none, Option.elim_some, AugmentedQuiver.card_hom_infty_infty,
    AugmentedQuiver.card_hom_ofVertex_infty, AugmentedQuiver.card_hom_infty_ofVertex,
    AugmentedQuiver.card_hom_ofVertex_ofVertex, Nat.cast_zero, zero_mul, zero_add, mul_one, one_mul]
  rw [show ∑ i : Q, (wVec i : ℤ) * d i = ∑ i : Q, d i * (wVec i : ℤ) from
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring

namespace QuiverRep

/-! ### Nakajima's Framed Moment Map, Trace Identities, and Weight Obstructions -/

section FramedMomentMap

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w + 1} Q] [Fintype Q]

/-- Cyclic trace symmetry on framing maps when both `W_v` and `M_v` are finite-dimensional. -/
theorem sum_trace_inMap_comp_outMap_eq_sum_trace_outMap_comp_inMap
    {W : Symmetrify Q → Type m} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    [∀ v : Q, FiniteDimensional k (W (Symmetrify.of.obj v))]
    (F : _root_.Quiver.FramedQuiverRep.{u, v, w + 1, t, m} k (Symmetrify Q) W)
    [∀ v : Q, FiniteDimensional k (vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj v))] :
    ∑ v : Q, LinearMap.trace k (vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj v))
      ((F.inMap (Symmetrify.of.obj v)).comp (F.outMap (Symmetrify.of.obj v))) =
    ∑ v : Q, LinearMap.trace k (W (Symmetrify.of.obj v))
      ((F.outMap (Symmetrify.of.obj v)).comp (F.inMap (Symmetrify.of.obj v))) :=
  Finset.sum_congr rfl fun v _ ↦ LinearMap.trace_comp_comm'
    (F.outMap (Symmetrify.of.obj v)) (F.inMap (Symmetrify.of.obj v))

variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- Nakajima's framed moment map $\mu^{\mathrm{fr}}_v(\mathcal{F}) = \mu_v(M) + I_v \circ J_v$ of a
doubled framed representation `F : FramedQuiverRep k (Symmetrify Q) W` at `v : Q`. -/
@[expose] noncomputable def framedMomentMap
    {W : Symmetrify Q → Type m} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (F : _root_.Quiver.FramedQuiverRep.{u, v, w + 1, t, m} k (Symmetrify Q) W) (v : Q) :
    Module.End k (vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj v)) :=
  momentMap k F.rep v + (F.inMap (Symmetrify.of.obj v)).comp (F.outMap (Symmetrify.of.obj v))

/-- Definitional unfolding of `TauCeti.QuiverRep.framedMomentMap`. -/
theorem framedMomentMap_def
    {W : Symmetrify Q → Type m} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (F : _root_.Quiver.FramedQuiverRep.{u, v, w + 1, t, m} k (Symmetrify Q) W) (v : Q) :
    framedMomentMap F v = momentMap k F.rep v +
      (F.inMap (Symmetrify.of.obj v)).comp (F.outMap (Symmetrify.of.obj v)) := rfl

/-- Pointwise evaluation of Nakajima's framed moment map at a vertex `v`. -/
@[simp, grind =] theorem framedMomentMap_apply
    {W : Symmetrify Q → Type m} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (F : _root_.Quiver.FramedQuiverRep.{u, v, w + 1, t, m} k (Symmetrify Q) W) (v : Q)
    (x : vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj v)) :
    framedMomentMap F v x =
      momentMap k F.rep v x + F.inMap (Symmetrify.of.obj v) (F.outMap (Symmetrify.of.obj v) x) :=
  rfl

/-- On the zero framed representation, `framedMomentMap` vanishes at every vertex. -/
@[simp, grind =] theorem framedMomentMap_zero
    {W : Symmetrify Q → Type m} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] (v : Q) :
    framedMomentMap (_root_.Quiver.FramedQuiverRep.zero k (Symmetrify Q) W) v = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  have hzero : IsZero ((_root_.Quiver.FramedQuiverRep.zero k (Symmetrify Q) W).rep.obj
      ((Paths.of (Symmetrify Q)).obj (Symmetrify.of.obj v))) :=
    ((evaluation (Paths (Symmetrify Q)) (ModuleCat.{u} k)).obj _).map_isZero (Limits.isZero_zero _)
  let y := framedMomentMap (_root_.Quiver.FramedQuiverRep.zero k (Symmetrify Q) W) v x
  exact congrArg (fun g ↦ ModuleCat.Hom.hom g y) (hzero.eq_of_src (𝟙 _) 0)

/-- Unframed moment-map trace identity `∑ v, trace (momentMap k M v) = 0` for pointwise
finite-dimensional `M`. -/
theorem sum_trace_momentMap (M : QuiverRep.{u, v, w + 1, t} k (Symmetrify Q))
    [∀ v : Q, FiniteDimensional k (vertexSpace k (Symmetrify Q) M (Symmetrify.of.obj v))] :
    ∑ v : Q, LinearMap.trace k (vertexSpace k (Symmetrify Q) M (Symmetrify.of.obj v))
      (momentMap k M v) = 0 := by
  have hexp : ∀ v : Q,
      LinearMap.trace k (vertexSpace k (Symmetrify Q) M (Symmetrify.of.obj v)) (momentMap k M v) =
      (∑ i : Q, ∑ a : (i ⟶ v),
        LinearMap.trace k (vertexSpace k (Symmetrify Q) M (Symmetrify.of.obj v))
          (mapₗ k (Symmetrify Q) M (Symmetrify.of.map a).toPath ∘ₗ
            mapₗ k (Symmetrify Q) M (Quiver.reverse (Symmetrify.of.map a)).toPath)) -
      (∑ j : Q, ∑ a : (v ⟶ j),
        LinearMap.trace k (vertexSpace k (Symmetrify Q) M (Symmetrify.of.obj v))
          (mapₗ k (Symmetrify Q) M (Quiver.reverse (Symmetrify.of.map a)).toPath ∘ₗ
            mapₗ k (Symmetrify Q) M (Symmetrify.of.map a).toPath)) := fun v ↦ by
    rw [momentMap_def, map_sub, map_sum, map_sum]; simp_rw [map_sum]
  simp_rw [hexp, Finset.sum_sub_distrib]; rw [Finset.sum_comm]
  exact sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun a _ ↦ LinearMap.trace_comp_comm'
      (mapₗ k (Symmetrify Q) M (Quiver.reverse (Symmetrify.of.map a)).toPath)
      (mapₗ k (Symmetrify Q) M (Symmetrify.of.map a).toPath))

/-- Framed moment-map trace identity `∑ v, trace (framedMomentMap F v) = ∑ v, trace (I_v ∘ J_v)`. -/
theorem sum_trace_framedMomentMap_eq_sum_trace_inMap_comp_outMap
    {W : Symmetrify Q → Type m} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (F : _root_.Quiver.FramedQuiverRep.{u, v, w + 1, t, m} k (Symmetrify Q) W)
    [∀ v : Q, FiniteDimensional k (vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj v))] :
    ∑ v : Q, LinearMap.trace k (vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj v))
      (framedMomentMap F v) =
    ∑ v : Q, LinearMap.trace k (vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj v))
      ((F.inMap (Symmetrify.of.obj v)).comp (F.outMap (Symmetrify.of.obj v))) := by
  simp_rw [framedMomentMap_def, map_add]
  rw [Finset.sum_add_distrib, sum_trace_momentMap, zero_add]

/-- Framed moment-map trace identity `∑ v, trace (framedMomentMap F v) = ∑ v, trace (J_v ∘ I_v)`. -/
theorem sum_trace_framedMomentMap_eq_sum_trace_outMap_comp_inMap
    {W : Symmetrify Q → Type m} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    [∀ v : Q, FiniteDimensional k (W (Symmetrify.of.obj v))]
    (F : _root_.Quiver.FramedQuiverRep.{u, v, w + 1, t, m} k (Symmetrify Q) W)
    [∀ v : Q, FiniteDimensional k (vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj v))] :
    ∑ v : Q, LinearMap.trace k (vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj v))
      (framedMomentMap F v) =
    ∑ v : Q, LinearMap.trace k (W (Symmetrify.of.obj v))
      ((F.outMap (Symmetrify.of.obj v)).comp (F.inMap (Symmetrify.of.obj v))) :=
  (sum_trace_framedMomentMap_eq_sum_trace_inMap_comp_outMap F).trans
    (sum_trace_inMap_comp_outMap_eq_sum_trace_outMap_comp_inMap F)

/-- Deformed preprojective scalar fiber obstruction over `k`: if `momentMap k M v = μ v • id` on
pointwise finite-dimensional `M`, then `∑ v, (dimVector M v : k) * μ v = 0`. -/
theorem sum_dimVector_mul_eq_zero_of_momentMap_eq_smul_id
    (M : QuiverRep.{u, v, w + 1, t} k (Symmetrify Q))
    [∀ v : Q, FiniteDimensional k (vertexSpace k (Symmetrify Q) M (Symmetrify.of.obj v))]
    (μ : Q → k) (hμ : ∀ v : Q, momentMap k M v = μ v • LinearMap.id) :
    ∑ v : Q, (dimVector M (Symmetrify.of.obj v) : k) * μ v = 0 := by
  have hterm : ∀ v : Q,
      LinearMap.trace k (vertexSpace k (Symmetrify Q) M (Symmetrify.of.obj v)) (momentMap k M v) =
        (dimVector M (Symmetrify.of.obj v) : k) * μ v := fun v ↦ by
    rw [hμ v, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm, dimVector_apply]; rfl
  simpa only [hterm] using sum_trace_momentMap M

/-- Integer deformed preprojective weight obstruction under `[CharZero k]`. -/
theorem sum_mul_dimVector_eq_zero_of_momentMap_eq_intCast_smul_id [CharZero k]
    (M : QuiverRep.{u, v, w + 1, t} k (Symmetrify Q))
    [∀ v : Q, FiniteDimensional k (vertexSpace k (Symmetrify Q) M (Symmetrify.of.obj v))]
    (θ : Q → ℤ) (hθ : ∀ v : Q, momentMap k M v = (θ v : k) • LinearMap.id) :
    ∑ v : Q, θ v * (dimVector M (Symmetrify.of.obj v) : ℤ) = 0 := by
  have hk := sum_dimVector_mul_eq_zero_of_momentMap_eq_smul_id M (fun v ↦ (θ v : k)) hθ
  apply Int.cast_injective (α := k); rw [Int.cast_zero, Int.cast_sum]
  exact (Finset.sum_congr rfl fun v _ ↦ by rw [Int.cast_mul, Int.cast_natCast, mul_comm]).trans hk

end FramedMomentMap

/-! ### Crawley-Boevey's Augmentation Dictionary for Doubled Framed Representations -/

section AugmentationDictionary

/-- Standard coordinate framing space $W^{\mathbf{w}}_i = k^{\mathbf{w}(i)}$ on `Symmetrify Q`. -/
@[expose]
def stdFramingSpace (k : Type u) {Q : Type v} (wVec : Q → ℕ) (i : Symmetrify Q) : Type u :=
  Fin (wVec i) → k

/-- Additive monoid structure on `stdFramingSpace k wVec i`. -/
instance instAddCommMonoidStdFramingSpace (k : Type u) [AddCommMonoid k] {Q : Type v}
    (wVec : Q → ℕ) (i : Symmetrify Q) : AddCommMonoid (stdFramingSpace k wVec i) :=
  inferInstanceAs (AddCommMonoid (Fin (wVec i) → k))

/-- Additive group structure on `stdFramingSpace k wVec i`. -/
instance instAddCommGroupStdFramingSpace (k : Type u) [AddCommGroup k] {Q : Type v} (wVec : Q → ℕ)
    (i : Symmetrify Q) : AddCommGroup (stdFramingSpace k wVec i) :=
  inferInstanceAs (AddCommGroup (Fin (wVec i) → k))

/-- `k`-module structure on `stdFramingSpace k wVec i`. -/
instance instModuleStdFramingSpace (k : Type u) [Semiring k] {Q : Type v} (wVec : Q → ℕ)
    (i : Symmetrify Q) : Module k (stdFramingSpace k wVec i) :=
  inferInstanceAs (Module k (Fin (wVec i) → k))

/-- Finite-dimensionality of `stdFramingSpace k wVec i` over a field `k`. -/
instance instFiniteDimensionalStdFramingSpace (k : Type u) [Field k] {Q : Type v} (wVec : Q → ℕ)
    (i : Symmetrify Q) : FiniteDimensional k (stdFramingSpace k wVec i) :=
  inferInstanceAs (FiniteDimensional k (Fin (wVec i) → k))

/-- Canonical `k`-linear equivalence between `stdFramingSpace k wVec (Symmetrify.of.obj v)` and
`Fin (wVec v) → k`. -/
@[expose] noncomputable def stdFramingSpaceEquiv (k : Type u) [Semiring k] {Q : Type v}
    [_root_.Quiver.{w} Q] (wVec : Q → ℕ) (v : Q) :
    stdFramingSpace k wVec (Symmetrify.of.obj v) ≃ₗ[k] (Fin (wVec v) → k) :=
  LinearEquiv.refl k (Fin (wVec v) → k)

/-- Forward evaluation of `stdFramingSpaceEquiv k wVec v`. -/
@[simp, grind =] theorem stdFramingSpaceEquiv_apply {k : Type u} [Semiring k] {Q : Type v}
    [_root_.Quiver.{w} Q] (wVec : Q → ℕ) (v : Q)
    (x : stdFramingSpace k wVec (Symmetrify.of.obj v)) :
    stdFramingSpaceEquiv k wVec v x = x := rfl

/-- Inverse evaluation of `stdFramingSpaceEquiv k wVec v`. -/
@[simp, grind =] theorem stdFramingSpaceEquiv_symm_apply {k : Type u} [Semiring k] {Q : Type v}
    [_root_.Quiver.{w} Q] (wVec : Q → ℕ) (v : Q) (x : Fin (wVec v) → k) :
    (stdFramingSpaceEquiv k wVec v).symm x = x := rfl

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w + 1} Q] (wVec : Q → ℕ)
  (F : _root_.Quiver.FramedQuiverRep.{u, v, w + 1, u, u} k (Symmetrify Q) (stdFramingSpace k wVec))

/-- Underlying prefunctor of Crawley-Boevey's augmented doubled representation $\mathrm{aug}(F)$. -/
@[expose] noncomputable def augmentedDoubledPrefunctor :
    Symmetrify (AugmentedQuiver Q wVec) ⥤q ModuleCat.{u} k where
  obj x := match (x : Option Q) with
    | some i => F.rep.obj ((Paths.of (Symmetrify Q)).obj (Symmetrify.of.obj i))
    | none => ModuleCat.of k k
  map {x y} f := match (x : Option Q), (y : Option Q), f with
    | some i, some j, Sum.inl (a : _ ⟶ _) => ModuleCat.ofHom
        (mapₗ k (Symmetrify Q) F.rep (@Symmetrify.of Q _ |>.map (show i ⟶ j from a)).toPath)
    | some i, some j, Sum.inr (b : _ ⟶ _) => ModuleCat.ofHom (mapₗ k (Symmetrify Q) F.rep
        (Quiver.reverse (@Symmetrify.of Q _ |>.map (show j ⟶ i from b))).toPath)
    | none, some j, Sum.inl r => ModuleCat.ofHom ((LinearMap.ringLmapEquivSelf k k _).symm
        (F.inMap (Symmetrify.of.obj j) ((stdFramingSpaceEquiv k wVec j).symm (Pi.single r.down 1))))
    | some _, none, Sum.inl e => PEmpty.elim e | none, none, Sum.inl e => PEmpty.elim e
    | some i, none, Sum.inr r => ModuleCat.ofHom ((LinearMap.proj r.down).comp
        ((stdFramingSpaceEquiv k wVec i).toLinearMap.comp (F.outMap (Symmetrify.of.obj i))))
    | none, some _, Sum.inr e => PEmpty.elim e | none, none, Sum.inr e => PEmpty.elim e

/-- Crawley-Boevey's unframed representation $\mathrm{aug}(\mathcal{F})$ on
`Symmetrify (AugmentedQuiver Q wVec)`. -/
@[expose] noncomputable def augmentedDoubledRep :
    QuiverRep.{u, v, w + 1, u} k (Symmetrify (AugmentedQuiver Q wVec)) :=
  Paths.lift (augmentedDoubledPrefunctor wVec F)

/-- Definitional unfolding of `TauCeti.QuiverRep.augmentedDoubledRep`. -/
theorem augmentedDoubledRep_def :
    augmentedDoubledRep wVec F = Paths.lift (augmentedDoubledPrefunctor wVec F) := rfl

private noncomputable abbrev augV (x : Symmetrify (AugmentedQuiver Q wVec)) :=
  vertexSpace k (Symmetrify (AugmentedQuiver Q wVec)) (augmentedDoubledRep wVec F) x

private noncomputable abbrev augPathMap {x y : Symmetrify (AugmentedQuiver Q wVec)}
    (p : _root_.Quiver.Path x y) :=
  mapₗ k (Symmetrify (AugmentedQuiver Q wVec)) (augmentedDoubledRep wVec F) p

/-- Identification of the vertex space of `augmentedDoubledRep wVec F` at `ofVertex wVec v`. -/
@[expose] noncomputable def augVertexSomeEquiv (v : Q) :
    vertexSpace k (Symmetrify (AugmentedQuiver Q wVec)) (augmentedDoubledRep wVec F)
      (Symmetrify.of.obj (AugmentedQuiver.ofVertex wVec v)) ≃ₗ[k]
    vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj v) :=
  LinearEquiv.refl k (vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj v))

/-- Forward evaluation of `augVertexSomeEquiv wVec F v`. -/
@[simp, grind =] theorem augVertexSomeEquiv_apply (v : Q)
    (x : vertexSpace k (Symmetrify (AugmentedQuiver Q wVec)) (augmentedDoubledRep wVec F)
      (Symmetrify.of.obj (AugmentedQuiver.ofVertex wVec v))) :
    augVertexSomeEquiv wVec F v x = x := rfl

/-- Inverse evaluation of `augVertexSomeEquiv wVec F v`. -/
@[simp, grind =] theorem augVertexSomeEquiv_symm_apply (v : Q)
    (x : vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj v)) :
    (augVertexSomeEquiv wVec F v).symm x = x := rfl

/-- Identification of the vertex space of `augmentedDoubledRep wVec F` at `infty wVec` with `k`. -/
@[expose] noncomputable def augVertexInftyEquiv :
    vertexSpace k (Symmetrify (AugmentedQuiver Q wVec)) (augmentedDoubledRep wVec F)
      (Symmetrify.of.obj (AugmentedQuiver.infty wVec)) ≃ₗ[k] k := LinearEquiv.refl k k

/-- Forward evaluation of `augVertexInftyEquiv wVec F`. -/
@[simp, grind =] theorem augVertexInftyEquiv_apply
    (c : vertexSpace k (Symmetrify (AugmentedQuiver Q wVec)) (augmentedDoubledRep wVec F)
      (Symmetrify.of.obj (AugmentedQuiver.infty wVec))) :
    augVertexInftyEquiv wVec F c = c := rfl

/-- Inverse evaluation of `augVertexInftyEquiv wVec F`. -/
@[simp, grind =] theorem augVertexInftyEquiv_symm_apply (c : k) :
    (augVertexInftyEquiv wVec F).symm c = c := rfl

private theorem augMap_base_inl {i j : Q} (a : i ⟶ j)
    (x : augV wVec F (Symmetrify.of.obj (AugmentedQuiver.ofVertex wVec i))) :
    augVertexSomeEquiv wVec F j
      (augPathMap wVec F (Symmetrify.of.map (AugmentedQuiver.baseArrowEquiv wVec i j a)).toPath x) =
    mapₗ k (Symmetrify Q) F.rep (Symmetrify.of.map a).toPath (augVertexSomeEquiv wVec F i x) :=
  congrArg (fun φ ↦ augVertexSomeEquiv wVec F j (ModuleCat.Hom.hom φ x))
    (Paths.lift_toPath (augmentedDoubledPrefunctor wVec F)
      (Symmetrify.of.map (AugmentedQuiver.baseArrowEquiv wVec i j a)))

private theorem augMap_base_inr {i j : Q} (a : i ⟶ j)
    (y : augV wVec F (Symmetrify.of.obj (AugmentedQuiver.ofVertex wVec j))) :
    augVertexSomeEquiv wVec F i (augPathMap wVec F
      (Quiver.reverse (Symmetrify.of.map (AugmentedQuiver.baseArrowEquiv wVec i j a))).toPath y) =
    mapₗ k (Symmetrify Q) F.rep (Quiver.reverse (Symmetrify.of.map a)).toPath
      (augVertexSomeEquiv wVec F j y) :=
  congrArg (fun φ ↦ augVertexSomeEquiv wVec F i (ModuleCat.Hom.hom φ y))
    (Paths.lift_toPath (augmentedDoubledPrefunctor wVec F)
      (Quiver.reverse (Symmetrify.of.map (AugmentedQuiver.baseArrowEquiv wVec i j a))))

private theorem augMap_framing_inl (v : Q) (r : Fin (wVec v))
    (c : augV wVec F (Symmetrify.of.obj (AugmentedQuiver.infty wVec))) :
    augVertexSomeEquiv wVec F v (augPathMap wVec F
      (Symmetrify.of.map (AugmentedQuiver.framingArrowEquiv wVec v r)).toPath c) =
    augVertexInftyEquiv wVec F c •
      F.inMap (Symmetrify.of.obj v) ((stdFramingSpaceEquiv k wVec v).symm (Pi.single r 1)) :=
  congrArg (fun φ ↦ augVertexSomeEquiv wVec F v (ModuleCat.Hom.hom φ c))
    (Paths.lift_toPath (augmentedDoubledPrefunctor wVec F)
      (Symmetrify.of.map (AugmentedQuiver.framingArrowEquiv wVec v r)))

private theorem augMap_framing_inr (v : Q) (r : Fin (wVec v))
    (x : augV wVec F (Symmetrify.of.obj (AugmentedQuiver.ofVertex wVec v))) :
    augVertexInftyEquiv wVec F (augPathMap wVec F
      (Quiver.reverse (Symmetrify.of.map (AugmentedQuiver.framingArrowEquiv wVec v r))).toPath x) =
    stdFramingSpaceEquiv k wVec v
      (F.outMap (Symmetrify.of.obj v) (augVertexSomeEquiv wVec F v x)) r :=
  congrArg (fun φ ↦ augVertexInftyEquiv wVec F (ModuleCat.Hom.hom φ x))
    (Paths.lift_toPath (augmentedDoubledPrefunctor wVec F)
      (Quiver.reverse (Symmetrify.of.map (AugmentedQuiver.framingArrowEquiv wVec v r))))

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Vertex moment-map dictionary: at `ofVertex wVec v`, `momentMap` of `augmentedDoubledRep wVec F`
equals `framedMomentMap F v` under `augVertexSomeEquiv`. -/
@[simp, grind =] theorem momentMap_augmentedDoubledRep_ofVertex (v : Q) :
    (augVertexSomeEquiv wVec F v).conj
      (momentMap k (augmentedDoubledRep wVec F) (AugmentedQuiver.ofVertex wVec v)) =
      framedMomentMap F v := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearEquiv.conj_apply, momentMap_def]
  simp only [LinearMap.comp_apply, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
  rw [AugmentedQuiver.sum_univ wVec, AugmentedQuiver.sum_univ wVec]
  have htail_none : (∑ a : (AugmentedQuiver.ofVertex wVec v ⟶ AugmentedQuiver.infty wVec),
      (augVertexSomeEquiv wVec F v).toLinearMap (augPathMap wVec F
        (Quiver.reverse (Symmetrify.of.map a)).toPath
        (augPathMap wVec F (Symmetrify.of.map a).toPath
          ((augVertexSomeEquiv wVec F v).symm.toLinearMap x)))) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ isEmptyElim a
  have hhead_none : (∑ a : (AugmentedQuiver.infty wVec ⟶ AugmentedQuiver.ofVertex wVec v),
      (augVertexSomeEquiv wVec F v).toLinearMap (augPathMap wVec F (Symmetrify.of.map a).toPath
        (augPathMap wVec F (Quiver.reverse (Symmetrify.of.map a)).toPath
          ((augVertexSomeEquiv wVec F v).symm.toLinearMap x)))) =
      F.inMap (Symmetrify.of.obj v) (F.outMap (Symmetrify.of.obj v) x) := by
    simp only [LinearEquiv.coe_toLinearMap]; rw [←
      (AugmentedQuiver.framingArrowEquiv wVec v).sum_comp]
    have hterm : ∀ r : Fin (wVec v), augVertexSomeEquiv wVec F v (augPathMap wVec F
        (Symmetrify.of.map (AugmentedQuiver.framingArrowEquiv wVec v r)).toPath (augPathMap wVec F
          (Quiver.reverse (Symmetrify.of.map (AugmentedQuiver.framingArrowEquiv wVec v r))).toPath
          ((augVertexSomeEquiv wVec F v).symm x))) =
        F.inMap (Symmetrify.of.obj v) ((stdFramingSpaceEquiv k wVec v).symm
          (Pi.single r (stdFramingSpaceEquiv k wVec v (F.outMap (Symmetrify.of.obj v) x) r))) := by
      intro r
      have hsingle : ∀ c' : k, c' • (Pi.single r (1 : k) : Fin (wVec v) → k) = Pi.single r c' :=
        fun c' ↦ funext fun s ↦ by by_cases hsr : s = r <;> simp [hsr]
      rw [augMap_framing_inl, augMap_framing_inr, LinearEquiv.apply_symm_apply,
        ← map_smul, ← map_smul, hsingle]
    simp_rw [hterm, ← map_sum, Finset.univ_sum_single, LinearEquiv.symm_apply_apply]
  have hhead_some : ∀ i : Q,
      (∑ a : (AugmentedQuiver.ofVertex wVec i ⟶ AugmentedQuiver.ofVertex wVec v),
        (augVertexSomeEquiv wVec F v).toLinearMap (augPathMap wVec F (Symmetrify.of.map a).toPath
          (augPathMap wVec F (Quiver.reverse (Symmetrify.of.map a)).toPath
            ((augVertexSomeEquiv wVec F v).symm.toLinearMap x)))) =
      ∑ a : (i ⟶ v), mapₗ k (Symmetrify Q) F.rep (Symmetrify.of.map a).toPath
        (mapₗ k (Symmetrify Q) F.rep (Quiver.reverse (Symmetrify.of.map a)).toPath x) := fun i ↦ by
    simp only [LinearEquiv.coe_toLinearMap]; rw [←
      (AugmentedQuiver.baseArrowEquiv wVec i v).sum_comp]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [augMap_base_inl, augMap_base_inr, LinearEquiv.apply_symm_apply]
  have htail_some : ∀ j : Q,
      (∑ a : (AugmentedQuiver.ofVertex wVec v ⟶ AugmentedQuiver.ofVertex wVec j),
        (augVertexSomeEquiv wVec F v).toLinearMap (augPathMap wVec F
          (Quiver.reverse (Symmetrify.of.map a)).toPath (augPathMap wVec F
            (Symmetrify.of.map a).toPath ((augVertexSomeEquiv wVec F v).symm.toLinearMap x)))) =
      ∑ a : (v ⟶ j), mapₗ k (Symmetrify Q) F.rep (Quiver.reverse (Symmetrify.of.map a)).toPath
        (mapₗ k (Symmetrify Q) F.rep (Symmetrify.of.map a).toPath x) := fun j ↦ by
    simp only [LinearEquiv.coe_toLinearMap]; rw [←
      (AugmentedQuiver.baseArrowEquiv wVec v j).sum_comp]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [augMap_base_inr, augMap_base_inl, LinearEquiv.apply_symm_apply]
  rw [hhead_none, htail_none, zero_add]; simp_rw [hhead_some, htail_some]
  rw [framedMomentMap_apply, momentMap_def]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply]; abel

/-- Framing-vertex moment-map dictionary: at `infty wVec`, `momentMap` of `augmentedDoubledRep`
acts on `k` via `-(∑ i, trace (J_i ∘ I_i)) • id`. -/
@[simp, grind =] theorem momentMap_augmentedDoubledRep_infty :
    (augVertexInftyEquiv wVec F).conj
      (momentMap k (augmentedDoubledRep wVec F) (AugmentedQuiver.infty wVec)) =
      -(∑ i : Q, LinearMap.trace k (stdFramingSpace k wVec (Symmetrify.of.obj i))
        ((F.outMap (Symmetrify.of.obj i)).comp (F.inMap (Symmetrify.of.obj i)))) •
        LinearMap.id := by
  refine LinearMap.ext fun c ↦ ?_
  rw [LinearEquiv.conj_apply, momentMap_def]
  simp only [LinearMap.comp_apply, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
  rw [AugmentedQuiver.sum_univ wVec, AugmentedQuiver.sum_univ wVec]
  have hhead_none : (∑ a : (AugmentedQuiver.infty wVec ⟶ AugmentedQuiver.infty wVec),
      (augVertexInftyEquiv wVec F).toLinearMap (augPathMap wVec F (Symmetrify.of.map a).toPath
        (augPathMap wVec F (Quiver.reverse (Symmetrify.of.map a)).toPath
          ((augVertexInftyEquiv wVec F).symm.toLinearMap c)))) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ isEmptyElim a
  have hhead_some : ∀ i : Q,
      (∑ a : (AugmentedQuiver.ofVertex wVec i ⟶ AugmentedQuiver.infty wVec),
        (augVertexInftyEquiv wVec F).toLinearMap (augPathMap wVec F (Symmetrify.of.map a).toPath
          (augPathMap wVec F (Quiver.reverse (Symmetrify.of.map a)).toPath
            ((augVertexInftyEquiv wVec F).symm.toLinearMap c)))) = 0 :=
    fun _ ↦ Finset.sum_eq_zero fun a _ ↦ isEmptyElim a
  have htail_none : (∑ a : (AugmentedQuiver.infty wVec ⟶ AugmentedQuiver.infty wVec),
      (augVertexInftyEquiv wVec F).toLinearMap (augPathMap wVec F
        (Quiver.reverse (Symmetrify.of.map a)).toPath (augPathMap wVec F
          (Symmetrify.of.map a).toPath ((augVertexInftyEquiv wVec F).symm.toLinearMap c)))) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ isEmptyElim a
  have htail_some : ∀ i : Q,
      (∑ a : (AugmentedQuiver.infty wVec ⟶ AugmentedQuiver.ofVertex wVec i),
        (augVertexInftyEquiv wVec F).toLinearMap (augPathMap wVec F
          (Quiver.reverse (Symmetrify.of.map a)).toPath (augPathMap wVec F
            (Symmetrify.of.map a).toPath ((augVertexInftyEquiv wVec F).symm.toLinearMap c)))) =
      c * LinearMap.trace k (stdFramingSpace k wVec (Symmetrify.of.obj i))
        ((F.outMap (Symmetrify.of.obj i)).comp (F.inMap (Symmetrify.of.obj i))) := fun i ↦ by
    simp only [LinearEquiv.coe_toLinearMap]; rw [←
      (AugmentedQuiver.framingArrowEquiv wVec i).sum_comp]
    have htr : LinearMap.trace k (stdFramingSpace k wVec (Symmetrify.of.obj i))
        ((F.outMap (Symmetrify.of.obj i)).comp (F.inMap (Symmetrify.of.obj i))) =
        ∑ r : Fin (wVec i), stdFramingSpaceEquiv k wVec i (F.outMap (Symmetrify.of.obj i)
          (F.inMap (Symmetrify.of.obj i)
            ((stdFramingSpaceEquiv k wVec i).symm (Pi.single r 1)))) r := by
      rw [← LinearMap.trace_conj' _ (stdFramingSpaceEquiv k wVec i),
        LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin (wVec i))), Matrix.trace]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
        LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [htr, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [augMap_framing_inr, augMap_framing_inl wVec F i r ((augVertexInftyEquiv wVec F).symm c),
      LinearEquiv.apply_symm_apply, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hhead_none, htail_none, zero_add, zero_add]
  simp_rw [hhead_some, htail_some, Finset.sum_const_zero, zero_sub, ← Finset.mul_sum]
  simp [mul_comm]

/-- Zero-fiber equivalence for Crawley-Boevey's augmentation on pointwise finite-dimensional `F`. -/
theorem forall_momentMap_augmentedDoubledRep_eq_zero_iff
    [∀ v : Q, FiniteDimensional k (vertexSpace k (Symmetrify Q) F.rep (Symmetrify.of.obj v))] :
    (∀ x : AugmentedQuiver Q wVec, momentMap k (augmentedDoubledRep wVec F) x = 0) ↔
      ∀ v : Q, framedMomentMap F v = 0 := by
  refine ⟨fun h v ↦ by rw [← momentMap_augmentedDoubledRep_ofVertex wVec F v, h, map_zero],
    fun h x ↦ AugmentedQuiver.casesOn x ?_ (fun v ↦ ?_)⟩
  · apply (augVertexInftyEquiv wVec F).conj.injective
    rw [momentMap_augmentedDoubledRep_infty wVec F, map_zero,
      ← sum_trace_framedMomentMap_eq_sum_trace_outMap_comp_inMap F]; simp [h]
  · exact (augVertexSomeEquiv wVec F v).conj.injective
      ((momentMap_augmentedDoubledRep_ofVertex wVec F v).trans ((h v).trans (map_zero _).symm))

end AugmentationDictionary

/-! ### Non-Vacuity Witnesses over `ℚ` -/

section Witnesses

private abbrev A2Quiv := TauCeti.Quiver.Kronecker (ULift.{1} Unit)

private noncomputable def a2DoubledPrefunctor : Symmetrify A2Quiv ⥤q ModuleCat.{0} ℚ where
  obj _ := ModuleCat.of ℚ ℚ
  map {x y} f := match (x : A2Quiv), (y : A2Quiv), f with
    | .src, .tgt, Sum.inl _ => 𝟙 (ModuleCat.of ℚ ℚ) | .tgt, .src, Sum.inr _ => 𝟙 (ModuleCat.of ℚ ℚ)
    | .src, .src, Sum.inl e => PEmpty.elim e | .src, .src, Sum.inr e => PEmpty.elim e
    | .tgt, .tgt, Sum.inl e => PEmpty.elim e | .tgt, .tgt, Sum.inr e => PEmpty.elim e
    | .tgt, .src, Sum.inl e => PEmpty.elim e | .src, .tgt, Sum.inr e => PEmpty.elim e

private noncomputable abbrev a2DoubledRep : QuiverRep.{0, 0, 1, 0} ℚ (Symmetrify A2Quiv) :=
  Paths.lift a2DoubledPrefunctor

private noncomputable abbrev a2VertexEquiv (v : Symmetrify A2Quiv) :
    vertexSpace ℚ (Symmetrify A2Quiv) a2DoubledRep v ≃ₗ[ℚ] ℚ := LinearEquiv.refl ℚ ℚ

private noncomputable abbrev a2FramingEquiv (v : Symmetrify A2Quiv) :
    stdFramingSpace ℚ (fun _ : A2Quiv ↦ 1) v ≃ₗ[ℚ] (Fin 1 → ℚ) := LinearEquiv.refl ℚ (Fin 1 → ℚ)

private def a2Sign : Symmetrify A2Quiv → ℚ := fun v ↦
  match (v : A2Quiv) with | .src => 1 | .tgt => -1

private noncomputable abbrev a2Framed (s : Symmetrify A2Quiv → ℚ) :
    _root_.Quiver.FramedQuiverRep.{0, 0, 1, 0, 0} ℚ (Symmetrify A2Quiv)
      (stdFramingSpace ℚ (fun _ : A2Quiv ↦ 1)) where
  rep := a2DoubledRep
  inMap v := s v • ((a2VertexEquiv v).symm.toLinearMap.comp
    ((LinearMap.proj (0 : Fin 1)).comp (a2FramingEquiv v).toLinearMap))
  outMap v := (a2FramingEquiv v).symm.toLinearMap.comp
    ((LinearMap.pi fun _ ↦ LinearMap.id).comp (a2VertexEquiv v).toLinearMap)

private theorem a2ArrowAct_id (u : (TauCeti.Quiver.Kronecker.src : A2Quiv) ⟶ .tgt) (x : ℚ) :
    mapₗ ℚ _ a2DoubledRep (Symmetrify.of.map u).toPath x = x ∧
      mapₗ ℚ _ a2DoubledRep (Quiver.reverse (Symmetrify.of.map u)).toPath x = x :=
  ⟨congrArg (fun φ ↦ ModuleCat.Hom.hom φ x)
    (Paths.lift_toPath a2DoubledPrefunctor (Symmetrify.of.map u)),
    congrArg (fun φ ↦ ModuleCat.Hom.hom φ x)
      (Paths.lift_toPath a2DoubledPrefunctor (Quiver.reverse (Symmetrify.of.map u)))⟩

private theorem momentMap_a2DoubledRep :
    momentMap ℚ a2DoubledRep .src = -LinearMap.id ∧
      momentMap ℚ a2DoubledRep .tgt = LinearMap.id := by
  let u : (TauCeti.Quiver.Kronecker.src : A2Quiv) ⟶ .tgt := ULift.up ()
  refine ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun x ↦ ?_⟩
  · rw [momentMap_def, LinearMap.neg_apply, LinearMap.id_apply]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    have h0 : (∑ i : A2Quiv, ∑ a : (i ⟶ .src), mapₗ ℚ _ a2DoubledRep (Symmetrify.of.map a).toPath
        (mapₗ ℚ _ a2DoubledRep (Quiver.reverse (Symmetrify.of.map a)).toPath x)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by cases i <;> exact Finset.sum_eq_zero fun a _ ↦ PEmpty.elim a
    rw [h0, zero_sub, Fintype.sum_eq_single .tgt (fun j hj ↦ by
      cases j
      · exact Finset.sum_eq_zero fun a _ ↦ PEmpty.elim a
      · exact (hj rfl).elim),
      Fintype.sum_eq_single u (fun a ha ↦ (ha (by cases a; rfl)).elim),
      (a2ArrowAct_id u x).1, (a2ArrowAct_id u x).2]
  · rw [momentMap_def, LinearMap.id_apply]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    have h0 : (∑ j : A2Quiv, ∑ a : (.tgt ⟶ j),
        mapₗ ℚ _ a2DoubledRep (Quiver.reverse (Symmetrify.of.map a)).toPath
          (mapₗ ℚ _ a2DoubledRep (Symmetrify.of.map a).toPath x)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by cases j <;> exact Finset.sum_eq_zero fun a _ ↦ PEmpty.elim a
    rw [h0, sub_zero, Fintype.sum_eq_single .src (fun i hi ↦ by
      cases i
      · exact (hi rfl).elim
      · exact Finset.sum_eq_zero fun a _ ↦ PEmpty.elim a),
      Fintype.sum_eq_single u (fun a ha ↦ (ha (by cases a; rfl)).elim),
      (a2ArrowAct_id u x).2, (a2ArrowAct_id u x).1]

private theorem base_in_comp_out (v : Symmetrify A2Quiv) :
    ((a2VertexEquiv v).symm.toLinearMap.comp
      ((LinearMap.proj (0 : Fin 1)).comp (a2FramingEquiv v).toLinearMap)).comp
      ((a2FramingEquiv v).symm.toLinearMap.comp
        ((LinearMap.pi fun _ ↦ LinearMap.id).comp (a2VertexEquiv v).toLinearMap)) =
    LinearMap.id := LinearMap.ext fun _ ↦ rfl

/-- Positive non-vacuity witness for `framedMomentMap` and `augmentedDoubledRep` over `ℚ`. -/
theorem exists_nontrivial_framedMomentMap_eq_zero :
    ∃ F : _root_.Quiver.FramedQuiverRep.{0, 0, 1, 0, 0} ℚ
        (Symmetrify (TauCeti.Quiver.Kronecker (ULift.{1} Unit)))
        (stdFramingSpace ℚ (fun _ : TauCeti.Quiver.Kronecker (ULift.{1} Unit) ↦ 1)),
      ¬ IsZero F.rep ∧ F.inMap ≠ 0 ∧ F.outMap ≠ 0 ∧
        (∀ v : TauCeti.Quiver.Kronecker (ULift.{1} Unit), framedMomentMap F v = 0) ∧
        (∀ x : AugmentedQuiver (TauCeti.Quiver.Kronecker (ULift.{1} Unit)) (fun _ ↦ 1),
          momentMap ℚ (augmentedDoubledRep (fun _ ↦ 1) F) x = 0) := by
  let FB := a2Framed a2Sign
  have : ∀ v : A2Quiv, FiniteDimensional ℚ
      (vertexSpace ℚ (Symmetrify A2Quiv) FB.rep (Symmetrify.of.obj v)) :=
    fun _ ↦ inferInstanceAs (FiniteDimensional ℚ ℚ)
  have hsrc : (FB.inMap (Symmetrify.of.obj .src)).comp (FB.outMap (Symmetrify.of.obj .src)) =
      LinearMap.id := by
    change (a2Sign (Symmetrify.of.obj .src) • _) ∘ₗ _ = LinearMap.id
    have hs : a2Sign (Symmetrify.of.obj .src) = 1 := rfl
    rw [LinearMap.smul_comp, base_in_comp_out, hs, one_smul]
  have hfr : ∀ v : A2Quiv, framedMomentMap FB v = 0 := fun v ↦ by
    cases v
    · rw [framedMomentMap_def, hsrc, momentMap_a2DoubledRep.1, neg_add_cancel]
    · rw [framedMomentMap_def]
      change momentMap ℚ a2DoubledRep .tgt + (a2Sign (Symmetrify.of.obj .tgt) • _) ∘ₗ _ = 0
      have ht : a2Sign (Symmetrify.of.obj .tgt) = -1 := rfl
      rw [LinearMap.smul_comp, base_in_comp_out, momentMap_a2DoubledRep.2, ht, neg_one_smul,
        add_neg_cancel]
  have hid_ne : (LinearMap.id : vertexSpace ℚ (Symmetrify A2Quiv) FB.rep
      (Symmetrify.of.obj .src) →ₗ[ℚ] _) ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℚ) ≠ 0) <|
    congrArg (fun φ ↦ a2VertexEquiv _ (φ ((a2VertexEquiv _).symm 1))) h0
  refine ⟨FB, fun hzero ↦ (one_ne_zero : (1 : ℚ) ≠ 0) <| congrArg (fun φ : FB.rep ⟶ FB.rep ↦
    a2VertexEquiv (Symmetrify.of.obj .src)
      (ModuleCat.Hom.hom (φ.app ((Paths.of (Symmetrify A2Quiv)).obj (Symmetrify.of.obj .src)))
        ((a2VertexEquiv (Symmetrify.of.obj .src)).symm (1 : ℚ))))
    (hzero.eq_of_src (𝟙 FB.rep) 0),
    fun hin ↦ hid_ne (by rw [← hsrc, hin, Pi.zero_apply, LinearMap.zero_comp]),
    fun hout ↦ hid_ne (by rw [← hsrc, hout, Pi.zero_apply, LinearMap.comp_zero]),
    hfr, (forall_momentMap_augmentedDoubledRep_eq_zero_iff _ FB).mpr hfr⟩

/-- Negative non-vacuity witness for `framedMomentMap` over `ℚ`. -/
theorem exists_framedMomentMap_ne_zero :
    ∃ F : _root_.Quiver.FramedQuiverRep.{0, 0, 1, 0, 0} ℚ
        (Symmetrify (TauCeti.Quiver.Kronecker (ULift.{1} Unit)))
        (stdFramingSpace ℚ (fun _ : TauCeti.Quiver.Kronecker (ULift.{1} Unit) ↦ 1)),
      ∃ v : TauCeti.Quiver.Kronecker (ULift.{1} Unit), framedMomentMap F v ≠ 0 := by
  refine ⟨a2Framed (fun _ ↦ 1), .tgt, fun h ↦ ?_⟩
  rw [framedMomentMap_def] at h
  change momentMap ℚ a2DoubledRep .tgt + ((1 : ℚ) • _) ∘ₗ _ = 0 at h
  rw [LinearMap.smul_comp, one_smul, momentMap_a2DoubledRep.2, base_in_comp_out] at h
  have hval := congrArg (fun φ ↦ a2VertexEquiv (Symmetrify.of.obj .tgt)
    (φ ((a2VertexEquiv (Symmetrify.of.obj .tgt)).symm 1))) h
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.zero_apply, map_add, map_zero]
    at hval
  norm_num at hval

end Witnesses

end QuiverRep

end TauCeti
