module

public import PaperLib.Geometry.Incidence.CircleGeometry.Basic
public import PaperLib.Combinatorics.Configuration.AffinePlane

import PaperLib.Geometry.Incidence.CircleGeometry.Counting

/-!
# Derived Affine Planes, Automorphism Groups, Kernels, and Elation Laguerre Planes

This module develops automorphism groups (`LaguerrePlane.Aut`, `LaguerrePlane.autSubgroup`) and
derived combinatorial affine planes (`Configuration.AffinePlane`) of Laguerre planes
(`PaperLib.Geometry.Incidence.CircleGeometry.Defs`) by factoring derived-plane and counting
theorems through the unified circle-geometry residue construction (`CircleGeometry.Basic`,
`CircleGeometry.Counting`), together with canonical circle-line bijections, kernel subgroups and
elation Laguerre planes, the order-$2$ Laguerre plane model `LaguerrePlane.orderTwoLaguerrePlane`,
its counting and elation properties, and non-tautology counterexamples.

## Main declarations

* `LaguerrePlane.Aut`, `LaguerrePlane.Iso.autMulEquiv`, `LaguerrePlane.autSubgroup`,
  `LaguerrePlane.Iso.autSubgroupMulEquiv`: carrier automorphisms and automorphism subgroups.
* `LaguerrePlane.DerivedPoint`, `LaguerrePlane.DerivedLine`, `LaguerrePlane.derivedLineSet`,
  `LaguerrePlane.instMembershipDerived`, `LaguerrePlane.existsUnique_derivedLine`,
  `LaguerrePlane.existsUnique_parallel_derivedLine`,
  `LaguerrePlane.exists_three_noncollinear_derived`, `LaguerrePlane.affinePlane_derived`,
  `LaguerrePlane.IsIso.derivedIso`: derived affine planes at a point (`Configuration.AffinePlane`)
  and induced incidence isomorphisms (`Configuration.Iso`).
* `LaguerrePlane.circleEquivLine`, `LaguerrePlane.HasOrder.card_line`,
  `LaguerrePlane.HasOrder.three_le_card_line`: circle-line bijections and finite-order line
  cardinality.
* `LaguerrePlane.kernel`, `LaguerrePlane.IsElationLaguerrePlane`,
  `LaguerrePlane.Iso.kernelMulEquiv`, `LaguerrePlane.Iso.isElationLaguerrePlane_iff`: kernel
  subgroups, elation Laguerre planes, and isomorphism invariance.
* `LaguerrePlane.orderTwoLaguerrePlane`, `LaguerrePlane.isLaguerrePlane_orderTwoLaguerrePlane`,
  `LaguerrePlane.orderTwoLaguerrePlane_hasOrder`,
  `LaguerrePlane.orderTwoLaguerrePlane_isElationLaguerrePlane`,
  `LaguerrePlane.constantCircleLaguerrePlane`: concrete order-$2$ model, elation properties, and
  non-tautology witnesses.
-/

public section

section DerivedAffinePlanesAndOrder
namespace LaguerrePlane
variable {P L C : Type*} (LP : LaguerrePlane P L C)
/-- Points of the derived affine plane at $p$: points not collinear with $p$. -/
@[expose] def DerivedPoint (p : P) : Type _ := { q : P // ¬ LP.Collinear p q }

/-- Lines of the derived affine plane at $p$: lines not through $p$ or circles through $p$. -/
@[expose] def DerivedLine (p : P) : Type _ :=
  { l : L // p ∉ LP.lineSet l } ⊕ { c : C // p ∈ LP.circleSet c }

/-- Inherited incidence in the derived affine plane at $p$. -/
@[expose] def derivedLineSet (p : P) : LP.DerivedLine p → Set (LP.DerivedPoint p)
  | Sum.inl l => { q | q.val ∈ LP.lineSet l.val }
  | Sum.inr c => { q | q.val ∈ LP.circleSet c.val }

lemma derivedLineSet_def (p : P) (m : LP.DerivedLine p) : LP.derivedLineSet p m = match m with
    | Sum.inl l => { q | q.val ∈ LP.lineSet l.val }
    | Sum.inr c => { q | q.val ∈ LP.circleSet c.val } := rfl

@[simp, grind =] lemma mem_derivedLineSet_inl {p : P} {l : { l : L // p ∉ LP.lineSet l }}
    {q : LP.DerivedPoint p} :
    q ∈ LP.derivedLineSet p (Sum.inl l) ↔ q.val ∈ LP.lineSet l.val := Iff.rfl

@[simp, grind =] lemma mem_derivedLineSet_inr {p : P} {c : { c : C // p ∈ LP.circleSet c }}
    {q : LP.DerivedPoint p} :
    q ∈ LP.derivedLineSet p (Sum.inr c) ↔ q.val ∈ LP.circleSet c.val := Iff.rfl

/-- Canonical incidence membership on the derived affine plane of a Laguerre plane at $p$. -/
instance instMembershipDerived (p : P) :
    Membership (LP.DerivedPoint p) (LP.DerivedLine p) where
  mem m q := q ∈ LP.derivedLineSet p m

@[simp, grind =] lemma mem_derivedLine_iff {p : P} {q : LP.DerivedPoint p}
    {m : LP.DerivedLine p} : q ∈ m ↔ q ∈ LP.derivedLineSet p m := Iff.rfl

private noncomputable def derivedToCircleIso (hLP : LP.IsLaguerrePlane) (p : P) :
    Configuration.Iso (LP.DerivedPoint p) (LP.DerivedLine p)
      (LP.toCircleGeometry.DerivedPoint p) (LP.toCircleGeometry.DerivedLine p) where
  pointEquiv :=
    Equiv.subtypeEquivRight fun _ ↦ not_congr (LP.toCircleGeometry_parallel_iff hLP).symm
  lineEquiv := Equiv.sumCongr
    { toFun := fun l ↦ ⟨0, ⟨LP.lineEquivParallelClass hLP l.val, l.property⟩⟩
      invFun := fun ⟨_, s⟩ ↦ ⟨(LP.lineEquivParallelClass hLP).symm s.val, by
        have hs : LP.lineSet ((LP.lineEquivParallelClass hLP).symm s.val) = s.val.val :=
          (coe_lineEquivParallelClass_apply hLP _).symm.trans
            (congrArg Subtype.val ((LP.lineEquivParallelClass hLP).apply_symm_apply s.val))
        simpa [hs] using s.property⟩
      left_inv := fun l ↦ Subtype.ext ((LP.lineEquivParallelClass hLP).symm_apply_apply l.val)
      right_inv := fun ⟨i, s⟩ ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext
          ((LP.lineEquivParallelClass hLP).apply_symm_apply s.val))) }
    (Equiv.refl { c : C // p ∈ LP.circleSet c })
  mem_iff' {q m} := by rcases m with l | c <;> rfl

/-- Two distinct collinear derived points at $p$ lie on a unique derived line. -/
lemma existsUnique_derivedLine_of_collinear (hLP : LP.IsLaguerrePlane) {p : P}
    {q₁ q₂ : LP.DerivedPoint p} (hne : q₁ ≠ q₂) (hcol : LP.Collinear q₁.val q₂.val) :
    ∃! m : LP.DerivedLine p, q₁ ∈ LP.derivedLineSet p m ∧ q₂ ∈ LP.derivedLineSet p m := by
  let e := LP.derivedToCircleIso hLP p
  exact (e.lineEquiv.existsUnique_congr' fun m' ↦
      and_congr (e.pointEquiv_mem_iff (p := q₁) (l := m')).symm
        (e.pointEquiv_mem_iff (p := q₂) (l := m')).symm).mpr
    (CircleGeometry.existsUnique_derivedLine_of_parallel (LP.isCircleGeometry_toCircleGeometry hLP)
      (e.pointEquiv.injective.ne hne) ((LP.toCircleGeometry_parallel_iff hLP).mpr hcol))

/-- Two non-collinear derived points at $p$ lie on a unique derived line. -/
lemma existsUnique_derivedLine_of_not_collinear (hLP : LP.IsLaguerrePlane) {p : P}
    {q₁ q₂ : LP.DerivedPoint p} (hnc : ¬ LP.Collinear q₁.val q₂.val) :
    ∃! m : LP.DerivedLine p, q₁ ∈ LP.derivedLineSet p m ∧ q₂ ∈ LP.derivedLineSet p m := by
  let e := LP.derivedToCircleIso hLP p
  have hnp : ¬ LP.toCircleGeometry.Parallel (e.pointEquiv q₁).val (e.pointEquiv q₂).val :=
    (LP.toCircleGeometry_parallel_iff hLP).not.mpr hnc
  exact (e.lineEquiv.existsUnique_congr' fun m' ↦
      and_congr (e.pointEquiv_mem_iff (p := q₁) (l := m')).symm
        (e.pointEquiv_mem_iff (p := q₂) (l := m')).symm).mpr
    (CircleGeometry.existsUnique_derivedLine_of_not_parallel
      (LP.isCircleGeometry_toCircleGeometry hLP) hnp)

/-- Any two distinct points of `LaguerrePlane.DerivedPoint` lie on a unique derived line. -/
theorem existsUnique_derivedLine (hLP : LP.IsLaguerrePlane) {p : P} {q₁ q₂ : LP.DerivedPoint p}
    (hne : q₁ ≠ q₂) :
    ∃! m : LP.DerivedLine p, q₁ ∈ LP.derivedLineSet p m ∧ q₂ ∈ LP.derivedLineSet p m := by
  let e := LP.derivedToCircleIso hLP p
  exact (e.lineEquiv.existsUnique_congr' fun m' ↦
      and_congr (e.pointEquiv_mem_iff (p := q₁) (l := m')).symm
        (e.pointEquiv_mem_iff (p := q₂) (l := m')).symm).mpr
    (CircleGeometry.existsUnique_derivedLine (LP.isCircleGeometry_toCircleGeometry hLP)
      (e.pointEquiv.injective.ne hne))

/-- Every circle-type derived line meets every generator-type derived line at $p$. -/
lemma derivedLineSet_inr_inter_inl_nonempty (hLP : LP.IsLaguerrePlane) {p : P}
    (c : { c : C // p ∈ LP.circleSet c }) (l : { l : L // p ∉ LP.lineSet l }) :
    (LP.derivedLineSet p (Sum.inr c) ∩ LP.derivedLineSet p (Sum.inl l)).Nonempty := by
  let e := LP.derivedToCircleIso hLP p
  obtain ⟨r, hrc, hrs⟩ := CircleGeometry.derivedLineSet_inr_inter_inl_nonempty
    (LP.isCircleGeometry_toCircleGeometry hLP) c 0 ⟨LP.lineEquivParallelClass hLP l.val, l.property⟩
  exact ⟨e.pointEquiv.symm r, hrc, hrs⟩

/-- Two circle-type derived lines at $p$ are disjoint iff the underlying circles meet only at
$p$. -/
lemma derivedLineSet_inr_inter_inr_eq_empty_iff (hLP : LP.IsLaguerrePlane) {p : P}
    (c₁ c₂ : { c : C // p ∈ LP.circleSet c }) :
    LP.derivedLineSet p (Sum.inr c₁) ∩ LP.derivedLineSet p (Sum.inr c₂) = ∅ ↔
      LP.circleSet c₁.val ∩ LP.circleSet c₂.val = {p} := by
  let e := LP.derivedToCircleIso hLP p
  have hdisj : LP.derivedLineSet p (Sum.inr c₁) ∩ LP.derivedLineSet p (Sum.inr c₂) = ∅ ↔
      LP.toCircleGeometry.derivedLineSet p (Sum.inr c₁) ∩
        LP.toCircleGeometry.derivedLineSet p (Sum.inr c₂) = ∅ := by
    simp only [Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff]
    exact e.pointEquiv.forall_congr fun _ ↦ Iff.rfl
  exact hdisj.trans (CircleGeometry.derivedLineSet_inr_inter_inr_eq_empty_iff
    (LP.isCircleGeometry_toCircleGeometry hLP) c₁ c₂)

/-- Playfair's parallel postulate in the derived affine plane at a point. -/
theorem existsUnique_parallel_derivedLine (hLP : LP.IsLaguerrePlane) {p : P}
    (m : LP.DerivedLine p) (q : LP.DerivedPoint p) (hq : q ∉ LP.derivedLineSet p m) :
    ∃! m' : LP.DerivedLine p, q ∈ LP.derivedLineSet p m' ∧
      LP.derivedLineSet p m' ∩ LP.derivedLineSet p m = ∅ := by
  let e := LP.derivedToCircleIso hLP p
  have hdisj (m' : LP.toCircleGeometry.DerivedLine p) :
      LP.derivedLineSet p (e.lineEquiv.symm m') ∩ LP.derivedLineSet p m = ∅ ↔
        LP.toCircleGeometry.derivedLineSet p m' ∩
          LP.toCircleGeometry.derivedLineSet p (e.lineEquiv m) = ∅ := by
    simp only [Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff]
    exact e.pointEquiv.forall_congr fun x ↦ not_congr (and_congr
      (e.pointEquiv_mem_iff (p := x) (l := m')).symm (e.mem_iff (p := x) (l := m)).symm)
  exact (e.lineEquiv.existsUnique_congr' fun m' ↦
      and_congr (e.pointEquiv_mem_iff (p := q) (l := m')).symm (hdisj m')).mpr
    (CircleGeometry.existsUnique_parallel_derivedLine (LP.isCircleGeometry_toCircleGeometry hLP)
      (e.lineEquiv m) (e.pointEquiv q) (mt (e.mem_iff (p := q) (l := m)).mp hq))

/-- Playfair's parallel postulate in the derived plane at $p$ for generator-type derived lines. -/
lemma existsUnique_parallel_derivedLine_inl (hLP : LP.IsLaguerrePlane) {p : P}
    (l : { l : L // p ∉ LP.lineSet l }) (q : LP.DerivedPoint p)
    (hq : q ∉ LP.derivedLineSet p (Sum.inl l)) : ∃! m', q ∈ LP.derivedLineSet p m' ∧
      LP.derivedLineSet p m' ∩ LP.derivedLineSet p (Sum.inl l) = ∅ :=
  LP.existsUnique_parallel_derivedLine hLP (Sum.inl l) q hq

/-- Playfair's parallel postulate in the derived plane at $p$ for circle-type derived lines. -/
lemma existsUnique_parallel_derivedLine_inr (hLP : LP.IsLaguerrePlane) {p : P}
    (c : { c : C // p ∈ LP.circleSet c }) (q : LP.DerivedPoint p)
    (hq : q ∉ LP.derivedLineSet p (Sum.inr c)) : ∃! m', q ∈ LP.derivedLineSet p m' ∧
      LP.derivedLineSet p m' ∩ LP.derivedLineSet p (Sum.inr c) = ∅ :=
  LP.existsUnique_parallel_derivedLine hLP (Sum.inr c) q hq

/-- The derived incidence structure at any point has three pairwise distinct non-collinear
points. -/
theorem exists_three_noncollinear_derived (hLP : LP.IsLaguerrePlane) (p : P) :
    ∃ q₁ q₂ q₃ : LP.DerivedPoint p, q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧
      ¬ ∃ m : LP.DerivedLine p, q₁ ∈ m ∧ q₂ ∈ m ∧ q₃ ∈ m := by
  let e := LP.derivedToCircleIso hLP p
  obtain ⟨r₁, r₂, r₃, h₁₂, h₁₃, h₂₃, hnc⟩ :=
    CircleGeometry.exists_three_noncollinear_derived (LP.isCircleGeometry_toCircleGeometry hLP) p
  refine ⟨e.pointEquiv.symm r₁, e.pointEquiv.symm r₂, e.pointEquiv.symm r₃,
    e.pointEquiv.symm.injective.ne h₁₂, e.pointEquiv.symm.injective.ne h₁₃,
    e.pointEquiv.symm.injective.ne h₂₃, fun ⟨m, hm₁, hm₂, hm₃⟩ ↦ hnc ⟨e.lineEquiv m, ?_, ?_, ?_⟩⟩
  · simpa using (e.mem_iff (p := e.pointEquiv.symm r₁) (l := m)).mpr hm₁
  · simpa using (e.mem_iff (p := e.pointEquiv.symm r₂) (l := m)).mpr hm₂
  · simpa using (e.mem_iff (p := e.pointEquiv.symm r₃) (l := m)).mpr hm₃

/-- The derived incidence structure of a Laguerre plane at any point $p$ is a combinatorial
affine plane (`Configuration.AffinePlane`). -/
theorem affinePlane_derived (hLP : LP.IsLaguerrePlane) (p : P) :
    Configuration.AffinePlane (LP.DerivedPoint p) (LP.DerivedLine p) := by
  let _ := CircleGeometry.affinePlane_derived (LP.isCircleGeometry_toCircleGeometry hLP) p
  exact (LP.derivedToCircleIso hLP p).symm.affinePlane

/-- Canonical bijection between the points of a circle $c$ and the generator line set $L$. -/
@[expose] noncomputable def circleEquivLine (hLP : LP.IsLaguerrePlane) (c : C) :
    LP.circleSet c ≃ L :=
  ⟨fun p ↦ LP.lineOf hLP p.val,
    fun l ↦ ⟨LP.circleLineInter hLP c l, LP.circleLineInter_mem_circleSet hLP c l⟩,
    fun p ↦ Subtype.ext (LP.circleLineInter_lineOf_eq_of_mem hLP p.property),
    LP.lineOf_circleLineInter hLP c⟩

lemma circleEquivLine_def (hLP : LP.IsLaguerrePlane) (c : C) :
    (LP.circleEquivLine hLP c : LP.circleSet c → L) = fun p ↦ LP.lineOf hLP p.val := rfl

/-- Applying `LaguerrePlane.circleEquivLine` returns `LaguerrePlane.lineOf` on the point. -/
@[simp, grind =] lemma circleEquivLine_apply (hLP : LP.IsLaguerrePlane) (c : C)
    (p : LP.circleSet c) : LP.circleEquivLine hLP c p = LP.lineOf hLP p.val := rfl

/-- Inverse of `LaguerrePlane.circleEquivLine` equals `LaguerrePlane.circleLineInter`. -/
@[simp, grind =] lemma circleEquivLine_symm_apply (hLP : LP.IsLaguerrePlane) (c : C) (l : L) :
    ((LP.circleEquivLine hLP c).symm l : P) = LP.circleLineInter hLP c l := rfl
variable {LP}

section DerivedIso
variable {P₂ L₂ C₂ : Type*} {LP₂ : LaguerrePlane P₂ L₂ C₂} {f : LP.Iso LP₂}
/-- Incidence isomorphism between derived affine planes induced by a Laguerre plane isomorphism. -/
@[expose] def IsIso.derivedIso (hf : LP.IsIso LP₂ f) (p : P) :
    Configuration.Iso (LP.DerivedPoint p) (LP.DerivedLine p)
      (LP₂.DerivedPoint (f.pointEquiv p)) (LP₂.DerivedLine (f.pointEquiv p)) where
  pointEquiv := f.pointEquiv.subtypeEquiv fun _ ↦ not_congr hf.collinear_pointEquiv_iff.symm
  lineEquiv := Equiv.sumCongr
    (f.lineEquiv.subtypeEquiv fun l ↦ not_congr (hf.mem_lineSet_iff p l).symm)
    (f.circleEquiv.subtypeEquiv fun c ↦ (hf.mem_circleSet_iff p c).symm)
  mem_iff' {q m} := m.casesOn (fun l ↦ hf.mem_lineSet_iff q.val l.val)
    (fun c ↦ hf.mem_circleSet_iff q.val c.val)

lemma IsIso.derivedIso_def (hf : LP.IsIso LP₂ f) (p : P) : hf.derivedIso p =
    ⟨f.pointEquiv.subtypeEquiv fun _ ↦ not_congr hf.collinear_pointEquiv_iff.symm,
      Equiv.sumCongr (f.lineEquiv.subtypeEquiv fun l ↦ not_congr (hf.mem_lineSet_iff p l).symm)
        (f.circleEquiv.subtypeEquiv fun c ↦ (hf.mem_circleSet_iff p c).symm),
      (hf.derivedIso p).mem_iff'⟩ := rfl

@[simp, grind =] lemma IsIso.derivedIso_pointEquiv_apply (hf : LP.IsIso LP₂ f) (p : P)
    (q : LP.DerivedPoint p) : ((hf.derivedIso p).pointEquiv q).val = f.pointEquiv q.val := rfl

@[simp, grind =] lemma IsIso.derivedIso_lineEquiv_inl_apply (hf : LP.IsIso LP₂ f) (p : P)
    (l : { l : L // p ∉ LP.lineSet l }) : (hf.derivedIso p).lineEquiv (Sum.inl l) =
      Sum.inl ⟨f.lineEquiv l.val, (not_congr (hf.mem_lineSet_iff p l.val).symm).mp l.property⟩ :=
  rfl

@[simp, grind =] lemma IsIso.derivedIso_lineEquiv_inr_apply (hf : LP.IsIso LP₂ f) (p : P)
    (c : { c : C // p ∈ LP.circleSet c }) : (hf.derivedIso p).lineEquiv (Sum.inr c) =
      Sum.inr ⟨f.circleEquiv c.val, (hf.mem_circleSet_iff p c.val).mpr c.property⟩ := rfl
end DerivedIso

/-- In a Laguerre plane of order $s$, the set of generator lines has cardinality $s + 1$. -/
theorem HasOrder.card_line {s : ℕ} (hs : LP.HasOrder s) (hLP : LP.IsLaguerrePlane) :
    Nat.card L = s + 1 :=
  (Nat.card_congr (LP.lineEquivParallelClass hLP)).trans
    (CircleGeometry.HasOrder.card_parallelClass_type
      (LP.toCircleGeometry_hasOrder_iff.mpr hs) (LP.isCircleGeometry_toCircleGeometry hLP) 0)

/-- A Laguerre plane of finite order has finitely many generator lines. -/
lemma HasOrder.finite_line {s : ℕ} (hs : LP.HasOrder s) (hLP : LP.IsLaguerrePlane) : Finite L :=
  Nat.finite_of_card_ne_zero (by rw [hs.card_line hLP]; omega)

/-- In a Laguerre plane of finite order $s$, the generator line set has cardinality at least $3$. -/
theorem HasOrder.three_le_card_line {s : ℕ} (hs : LP.HasOrder s) (hLP : LP.IsLaguerrePlane) :
    3 ≤ Nat.card L := by have := hs.2; rw [hs.card_line hLP]; omega
end LaguerrePlane
end DerivedAffinePlanesAndOrder

section KernelAndElationLaguerrePlanes
namespace LaguerrePlane
section Automorphisms
variable {P₁ L₁ C₁ P₂ L₂ C₂ : Type*} (LP₁ : LaguerrePlane P₁ L₁ C₁)
  (LP₂ : LaguerrePlane P₂ L₂ C₂)
/-- A carrier automorphism of a Laguerre plane incidence structure is a self-equivalence. -/
@[ext] structure Aut extends LP₁.Iso LP₁

namespace Aut
variable {LP₁}
/-- Group structure on `LaguerrePlane.Aut`, where $g \cdot h$ acts as $g$ after $h$. -/
instance instGroup : Group LP₁.Aut where
  one := ⟨Iso.refl LP₁⟩; mul g h := ⟨h.toIso.trans g.toIso⟩; inv g := ⟨g.toIso.symm⟩
  mul_assoc _ _ _ := rfl; one_mul _ := rfl; mul_one _ := rfl
  inv_mul_cancel g := Aut.ext (Equiv.ext g.pointEquiv.symm_apply_apply)
    (Equiv.ext g.lineEquiv.symm_apply_apply) (Equiv.ext g.circleEquiv.symm_apply_apply)

@[simp, grind =] lemma mul_pointEquiv_apply (g h : LP₁.Aut) (p : P₁) :
    (g * h).pointEquiv p = g.pointEquiv (h.pointEquiv p) := rfl

@[simp, grind =] lemma mul_lineEquiv_apply (g h : LP₁.Aut) (l : L₁) :
    (g * h).lineEquiv l = g.lineEquiv (h.lineEquiv l) := rfl

@[simp, grind =] lemma mul_circleEquiv_apply (g h : LP₁.Aut) (c : C₁) :
    (g * h).circleEquiv c = g.circleEquiv (h.circleEquiv c) := rfl
end Aut

variable {LP₁ LP₂}
/-- Conjugation by `LaguerrePlane.Iso` induces a group isomorphism on `LaguerrePlane.Aut`. -/
@[expose] def Iso.autMulEquiv (f : LP₁.Iso LP₂) : LP₁.Aut ≃* LP₂.Aut :=
  ⟨⟨fun g ↦ ⟨(f.symm.trans g.toIso).trans f⟩, fun h ↦ ⟨(f.trans h.toIso).trans f.symm⟩,
    fun g ↦ by ext x <;> simp, fun h ↦ by ext x <;> simp⟩, fun g₁ g₂ ↦ by ext x <;> simp⟩

lemma Iso.autMulEquiv_def (f : LP₁.Iso LP₂) :
    (f.autMulEquiv : LP₁.Aut → LP₂.Aut) = fun g ↦ ⟨(f.symm.trans g.toIso).trans f⟩ := rfl

@[simp, grind =] lemma Iso.autMulEquiv_pointEquiv_apply (f : LP₁.Iso LP₂) (g : LP₁.Aut) (p : P₂) :
    (f.autMulEquiv g).pointEquiv p = f.pointEquiv (g.pointEquiv (f.pointEquiv.symm p)) := rfl

@[simp, grind =] lemma Iso.autMulEquiv_lineEquiv_apply (f : LP₁.Iso LP₂) (g : LP₁.Aut) (l : L₂) :
    (f.autMulEquiv g).lineEquiv l = f.lineEquiv (g.lineEquiv (f.lineEquiv.symm l)) := rfl

@[simp, grind =] lemma Iso.autMulEquiv_circleEquiv_apply (f : LP₁.Iso LP₂) (g : LP₁.Aut) (c : C₂) :
    (f.autMulEquiv g).circleEquiv c = f.circleEquiv (g.circleEquiv (f.circleEquiv.symm c)) := rfl

@[simp, grind =] lemma Iso.autMulEquiv_symm_apply (f : LP₁.Iso LP₂) (h : LP₂.Aut) :
    f.autMulEquiv.symm h = f.symm.autMulEquiv h := rfl

variable (LP₁) in
/-- Subgroup of incidence-preserving automorphisms inside `LaguerrePlane.Aut`. -/
@[expose] def autSubgroup : Subgroup LP₁.Aut :=
  ⟨⟨⟨{ g : LP₁.Aut | LP₁.IsIso LP₁ g.toIso }, fun {_ _} hg hh ↦ hh.trans hg⟩, IsIso.refl LP₁⟩,
    fun {_} hg ↦ hg.symm⟩

variable (LP₁) in
lemma autSubgroup_def : (LP₁.autSubgroup : Set LP₁.Aut) = { g | LP₁.IsIso LP₁ g.toIso } := rfl

/-- Membership in `LaguerrePlane.autSubgroup` holds iff `LaguerrePlane.IsIso` holds. -/
@[simp, grind =] lemma mem_autSubgroup_iff {g : LP₁.Aut} :
    g ∈ LP₁.autSubgroup ↔ LP₁.IsIso LP₁ g.toIso := Iff.rfl

/-- Conjugation by an isomorphism induces a group isomorphism on `LaguerrePlane.autSubgroup`. -/
@[expose] def Iso.autSubgroupMulEquiv {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) :
    LP₁.autSubgroup ≃* LP₂.autSubgroup :=
  ⟨⟨fun g ↦ ⟨f.autMulEquiv g.val, (hf.symm.trans g.property).trans hf⟩,
    fun h ↦ ⟨f.symm.autMulEquiv h.val, (hf.trans h.property).trans hf.symm⟩,
    fun g ↦ Subtype.ext (f.autMulEquiv.symm_apply_apply g.val),
    fun h ↦ Subtype.ext (f.autMulEquiv.apply_symm_apply h.val)⟩,
   fun g₁ g₂ ↦ Subtype.ext (f.autMulEquiv.map_mul g₁.val g₂.val)⟩

lemma Iso.autSubgroupMulEquiv_def {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) :
    (f.autSubgroupMulEquiv hf : LP₁.autSubgroup → LP₂.autSubgroup) =
      fun g ↦ ⟨f.autMulEquiv g.val, (hf.symm.trans g.property).trans hf⟩ := rfl

/-- Coercion of `Iso.autSubgroupMulEquiv` agrees with `Iso.autMulEquiv`. -/
@[simp, grind =] lemma Iso.autSubgroupMulEquiv_coe_apply {f : LP₁.Iso LP₂}
    (hf : LP₁.IsIso LP₂ f) (g : LP₁.autSubgroup) :
    (f.autSubgroupMulEquiv hf g : LP₂.Aut) = f.autMulEquiv g.val := rfl

/-- Inverse coercion of `Iso.autSubgroupMulEquiv` agrees with `Iso.symm`. -/
@[simp, grind =] lemma Iso.autSubgroupMulEquiv_symm_coe_apply {f : LP₁.Iso LP₂}
    (hf : LP₁.IsIso LP₂ f) (h : LP₂.autSubgroup) :
    ((f.autSubgroupMulEquiv hf).symm h : LP₁.Aut) = f.symm.autMulEquiv h.val := rfl
end Automorphisms

variable {P L C : Type*} (LP : LaguerrePlane P L C)
/-- Kernel subgroup of carrier automorphisms that are isomorphisms fixing every generator line. -/
@[expose] def kernel : Subgroup LP.Aut :=
  ⟨⟨⟨{ g : LP.Aut | LP.IsIso LP g.toIso ∧ ∀ l : L, g.lineEquiv l = l },
    fun {_ _} hg hh ↦ ⟨hh.1.trans hg.1, fun l ↦ by rw [Aut.mul_lineEquiv_apply, hh.2 l, hg.2 l]⟩⟩,
      IsIso.refl LP, fun _ ↦ rfl⟩,
    fun {g} hg ↦ ⟨hg.1.symm, fun l ↦ g.lineEquiv.symm_apply_eq.mpr (hg.2 l).symm⟩⟩

lemma kernel_def :
    (LP.kernel : Set LP.Aut) = { g | LP.IsIso LP g.toIso ∧ ∀ l : L, g.lineEquiv l = l } := rfl

/-- Membership in `LaguerrePlane.kernel`. -/
@[grind =] lemma mem_kernel_iff {g : LP.Aut} :
    g ∈ LP.kernel ↔ LP.IsIso LP g.toIso ∧ ∀ l : L, g.lineEquiv l = l := Iff.rfl

/-- Every element of `LaguerrePlane.kernel` lies in `LaguerrePlane.autSubgroup`. -/
theorem kernel_le_autSubgroup : LP.kernel ≤ LP.autSubgroup := fun _ hg ↦ hg.1

/-- A Laguerre plane is an elation Laguerre plane if its kernel contains a subgroup acting
regularly (sharply transitively) on circles. -/
@[expose] def IsElationLaguerrePlane : Prop :=
  ∃ E : Subgroup LP.Aut, E ≤ LP.kernel ∧
    ∀ c₁ c₂ : C, ∃! g : LP.Aut, g ∈ E ∧ g.circleEquiv c₁ = c₂

lemma isElationLaguerrePlane_def :
    LP.IsElationLaguerrePlane = (∃ E : Subgroup LP.Aut, E ≤ LP.kernel ∧
      ∀ c₁ c₂ : C, ∃! g : LP.Aut, g ∈ E ∧ g.circleEquiv c₁ = c₂) := rfl

/-- Characterization of `LaguerrePlane.IsElationLaguerrePlane` by existence of a kernel subgroup
acting regularly on circles. -/
@[grind =] lemma isElationLaguerrePlane_iff :
    LP.IsElationLaguerrePlane ↔ ∃ E : Subgroup LP.Aut, E ≤ LP.kernel ∧
      ∀ c₁ c₂ : C, ∃! g : LP.Aut, g ∈ E ∧ g.circleEquiv c₁ = c₂ := Iff.rfl
variable {LP}
/-- Membership in `LaguerrePlane.kernel` via `LaguerrePlane.lineOf` preservation. -/
lemma mem_kernel_iff_lineOf_eq (hLP : LP.IsLaguerrePlane) {g : LP.Aut} : g ∈ LP.kernel ↔
    LP.IsIso LP g.toIso ∧ ∀ p : P, LP.lineOf hLP (g.pointEquiv p) = LP.lineOf hLP p := by
  refine LP.mem_kernel_iff.trans (and_congr_right fun hg ↦
    ⟨fun hl p ↦ by rw [hg.lineOf_pointEquiv hLP hLP, hl], fun hp l ↦ ?_⟩)
  obtain ⟨c⟩ := LP.nonempty_circle hLP; have h := hp (LP.circleLineInter hLP c l)
  rwa [hg.lineOf_pointEquiv hLP hLP, LP.lineOf_circleLineInter hLP] at h

/-- Membership in `LaguerrePlane.kernel` via point-image collinearity. -/
theorem mem_kernel_iff_collinear (hLP : LP.IsLaguerrePlane) {g : LP.Aut} :
    g ∈ LP.kernel ↔ LP.IsIso LP g.toIso ∧ ∀ p : P, LP.Collinear p (g.pointEquiv p) :=
  (LP.mem_kernel_iff_lineOf_eq hLP).trans <| and_congr_right fun _ ↦ forall_congr' fun _ ↦ by
    rw [LP.collinear_iff_lineOf_eq hLP, eq_comm]

section KernelIso
variable {P₂ L₂ C₂ : Type*} {LP₂ : LaguerrePlane P₂ L₂ C₂} {f : LP.Iso LP₂}
/-- Conjugation by a Laguerre plane isomorphism maps `LaguerrePlane.kernel` into the target
kernel. -/
lemma Iso.autMulEquiv_mem_kernel (hf : LP.IsIso LP₂ f) {g : LP.Aut} (hg : g ∈ LP.kernel) :
    f.autMulEquiv g ∈ LP₂.kernel := ⟨(hf.symm.trans hg.1).trans hf, fun l ↦ by simp [hg.2]⟩

/-- Conjugation by a Laguerre plane isomorphism induces an isomorphism on `LaguerrePlane.kernel`. -/
@[expose] def Iso.kernelMulEquiv (hf : LP.IsIso LP₂ f) : LP.kernel ≃* LP₂.kernel :=
  ⟨⟨fun g ↦ ⟨f.autMulEquiv g.val, f.autMulEquiv_mem_kernel hf g.property⟩,
    fun h ↦ ⟨f.symm.autMulEquiv h.val, f.symm.autMulEquiv_mem_kernel hf.symm h.property⟩,
    fun g ↦ Subtype.ext (f.autMulEquiv.symm_apply_apply g.val),
    fun h ↦ Subtype.ext (f.autMulEquiv.apply_symm_apply h.val)⟩,
   fun g₁ g₂ ↦ Subtype.ext (f.autMulEquiv.map_mul g₁.val g₂.val)⟩

lemma Iso.kernelMulEquiv_def (hf : LP.IsIso LP₂ f) :
    (f.kernelMulEquiv hf : LP.kernel → LP₂.kernel) =
      fun g ↦ ⟨f.autMulEquiv g.val, f.autMulEquiv_mem_kernel hf g.property⟩ := rfl

/-- Coercion of `LaguerrePlane.Iso.kernelMulEquiv` agrees with `LaguerrePlane.Iso.autMulEquiv`. -/
@[simp, grind =] lemma Iso.kernelMulEquiv_coe_apply (hf : LP.IsIso LP₂ f) (g : LP.kernel) :
    (f.kernelMulEquiv hf g : LP₂.Aut) = f.autMulEquiv g.val := rfl

/-- Inverse coercion of `LaguerrePlane.Iso.kernelMulEquiv` agrees with `LaguerrePlane.Iso.symm`. -/
@[simp, grind =] lemma Iso.kernelMulEquiv_symm_coe_apply (hf : LP.IsIso LP₂ f) (h : LP₂.kernel) :
    ((f.kernelMulEquiv hf).symm h : LP.Aut) = f.symm.autMulEquiv h.val := rfl

/-- Being an elation Laguerre plane is invariant under Laguerre plane isomorphisms. -/
theorem Iso.isElationLaguerrePlane_iff (hf : LP.IsIso LP₂ f) :
    LP.IsElationLaguerrePlane ↔ LP₂.IsElationLaguerrePlane := by
  refine ⟨?_, ?_⟩
  · rintro ⟨E, hE, hreg⟩
    refine ⟨E.map f.autMulEquiv.toMonoidHom, ?_, fun c₁ c₂ ↦ ?_⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact f.autMulEquiv_mem_kernel hf (hE hg)
    · obtain ⟨g, ⟨hgE, hgc⟩, huniq⟩ := hreg (f.circleEquiv.symm c₁) (f.circleEquiv.symm c₂)
      refine ⟨f.autMulEquiv g, ⟨⟨g, hgE, rfl⟩, by simp [hgc]⟩, ?_⟩
      rintro _ ⟨⟨g', hg'E, rfl⟩, hg'c⟩
      exact congrArg f.autMulEquiv
        (huniq g' ⟨hg'E, by simpa using congrArg f.circleEquiv.symm hg'c⟩)
  · rintro ⟨E, hE, hreg⟩
    refine ⟨E.map f.symm.autMulEquiv.toMonoidHom, ?_, fun c₁ c₂ ↦ ?_⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact f.symm.autMulEquiv_mem_kernel hf.symm (hE hg)
    · obtain ⟨g, ⟨hgE, hgc⟩, huniq⟩ := hreg (f.circleEquiv c₁) (f.circleEquiv c₂)
      refine ⟨f.symm.autMulEquiv g, ⟨⟨g, hgE, rfl⟩, by simpa using congrArg f.circleEquiv.symm hgc⟩,
        ?_⟩
      rintro _ ⟨⟨g', hg'E, rfl⟩, hg'c⟩
      exact congrArg f.symm.autMulEquiv
        (huniq g' ⟨hg'E, by simpa using congrArg f.circleEquiv hg'c⟩)
end KernelIso

/-- Circle constructor for `LaguerrePlane.orderTwoLaguerrePlane` through three points. -/
@[expose] def orderTwoCircleOfThree (p₁ p₂ p₃ : Fin 3 × Bool) (i : Fin 3) : Bool :=
  if i = p₁.1 then p₁.2 else if i = p₂.1 then p₂.2 else p₃.2

lemma orderTwoCircleOfThree_def (p₁ p₂ p₃ : Fin 3 × Bool) : orderTwoCircleOfThree p₁ p₂ p₃ =
    fun i ↦ if i = p₁.1 then p₁.2 else if i = p₂.1 then p₂.2 else p₃.2 := rfl

@[simp, grind =] lemma orderTwoCircleOfThree_apply (p₁ p₂ p₃ : Fin 3 × Bool) (i : Fin 3) :
    orderTwoCircleOfThree p₁ p₂ p₃ i =
      if i = p₁.1 then p₁.2 else if i = p₂.1 then p₂.2 else p₃.2 := rfl

/-- Tangent circle constructor for `LaguerrePlane.orderTwoLaguerrePlane` at line $i_0$. -/
@[expose] def orderTwoTangentCircle (c : Fin 3 → Bool) (i₀ : Fin 3) (i : Fin 3) : Bool :=
  if i = i₀ then c i else !(c i)

lemma orderTwoTangentCircle_def (c : Fin 3 → Bool) (i₀ : Fin 3) :
    orderTwoTangentCircle c i₀ = fun i ↦ if i = i₀ then c i else !(c i) := rfl

@[simp, grind =] lemma orderTwoTangentCircle_apply (c : Fin 3 → Bool) (i₀ i : Fin 3) :
    orderTwoTangentCircle c i₀ i = if i = i₀ then c i else !(c i) := rfl

/-- Converting `LaguerrePlane.orderTwoLaguerrePlane` recovers `CircleGeometry.laguerreOrderTwo`. -/
lemma toCircleGeometry_orderTwoLaguerrePlane :
    orderTwoLaguerrePlane.toCircleGeometry = CircleGeometry.laguerreOrderTwo := rfl

/-- Existence and uniqueness of a circle through three pairwise non-collinear points in
`LaguerrePlane.orderTwoLaguerrePlane`, factored through `CircleGeometry.laguerreOrderTwo`. -/
lemma orderTwoLaguerrePlane_existsUnique_circle {p₁ p₂ p₃ : Fin 3 × Bool}
    (h₁₂ : ∀ l : Fin 3, ¬ (p₁.1 = l ∧ p₂.1 = l)) (h₁₃ : ∀ l : Fin 3, ¬ (p₁.1 = l ∧ p₃.1 = l))
    (h₂₃ : ∀ l : Fin 3, ¬ (p₂.1 = l ∧ p₃.1 = l)) :
    ∃! c : Fin 3 → Bool, p₁.2 = c p₁.1 ∧ p₂.2 = c p₂.1 ∧ p₃.2 = c p₃.1 :=
  CircleGeometry.isLaguerrePlane_laguerreOrderTwo.1.existsUnique_circle
    (fun | Or.inl h => h₁₂ p₁.1 ⟨rfl, h ▸ rfl⟩ | Or.inr ⟨_, l, hl⟩ => h₁₂ l hl)
    (fun | Or.inl h => h₁₃ p₁.1 ⟨rfl, h ▸ rfl⟩ | Or.inr ⟨_, l, hl⟩ => h₁₃ l hl)
    (fun | Or.inl h => h₂₃ p₂.1 ⟨rfl, h ▸ rfl⟩ | Or.inr ⟨_, l, hl⟩ => h₂₃ l hl)

/-- Existence and uniqueness of a tangent circle in `LaguerrePlane.orderTwoLaguerrePlane`,
factored through `CircleGeometry.laguerreOrderTwo`. -/
lemma orderTwoLaguerrePlane_existsUnique_tangentCircle {c : Fin 3 → Bool} {p q : Fin 3 × Bool}
    (hpc : p.2 = c p.1) (hpq : ∀ l : Fin 3, ¬ (p.1 = l ∧ q.1 = l)) (hqc : q.2 ≠ c q.1) :
    ∃! c' : Fin 3 → Bool, p.2 = c' p.1 ∧ q.2 = c' q.1 ∧
      { r : Fin 3 × Bool | r.2 = c' r.1 } ∩ { r : Fin 3 × Bool | r.2 = c r.1 } = {p} :=
  CircleGeometry.isLaguerrePlane_laguerreOrderTwo.1.existsUnique_tangentCircle hpc
    (fun | Or.inl h => hpq p.1 ⟨rfl, h ▸ rfl⟩ | Or.inr ⟨_, l, hl⟩ => hpq l hl) hqc

/-- `LaguerrePlane.orderTwoLaguerrePlane` satisfies `LaguerrePlane.IsLaguerrePlane`. -/
theorem isLaguerrePlane_orderTwoLaguerrePlane : orderTwoLaguerrePlane.IsLaguerrePlane :=
  ⟨fun p ↦ ⟨p.1, rfl, fun _ hl ↦ hl.symm⟩, fun c l ↦ ⟨(l, c l), ⟨rfl, rfl⟩,
    fun _ ⟨hc, hl⟩ ↦ Prod.ext hl (hc.trans (congrArg c hl))⟩,
   fun {_ _ _} ↦ orderTwoLaguerrePlane_existsUnique_circle,
   fun {_ _ _} ↦ orderTwoLaguerrePlane_existsUnique_tangentCircle,
   ⟨fun _ ↦ false, (0, true), by simp⟩, 0, 1, 2, by decide⟩

/-- `LaguerrePlane.orderTwoLaguerrePlane` has order $2$. -/
theorem orderTwoLaguerrePlane_hasOrder : orderTwoLaguerrePlane.HasOrder 2 :=
  orderTwoLaguerrePlane.toCircleGeometry_hasOrder_iff.mp CircleGeometry.laguerreOrderTwo_hasOrder

/-- Non-tautology witness: `LaguerrePlane.orderTwoLaguerrePlane` does not have order $3$. -/
theorem not_orderTwoLaguerrePlane_hasOrder_three : ¬ orderTwoLaguerrePlane.HasOrder 3 := fun h ↦ by
  have := orderTwoLaguerrePlane_hasOrder.card_line isLaguerrePlane_orderTwoLaguerrePlane
  have := h.card_line isLaguerrePlane_orderTwoLaguerrePlane; omega

/-- Distinct-point positive witness for `LaguerrePlane.Collinear`. -/
theorem orderTwoLaguerrePlane_collinear_distinct :
    orderTwoLaguerrePlane.Collinear (0, false) (0, true) := ⟨0, rfl, rfl⟩

/-- Distinct-point negative witness for `LaguerrePlane.Collinear`. -/
theorem not_orderTwoLaguerrePlane_collinear :
    ¬ orderTwoLaguerrePlane.Collinear (0, false) (1, false) := by
  rintro ⟨_, rfl, h₁⟩; exact Fin.zero_ne_one h₁.symm

/-- Positive witness for `LaguerrePlane.TangentAt` on `LaguerrePlane.orderTwoLaguerrePlane`. -/
theorem orderTwoLaguerrePlane_tangentAt : orderTwoLaguerrePlane.TangentAt
    (orderTwoLaguerrePlane.tangentCircle isLaguerrePlane_orderTwoLaguerrePlane
      (c := fun i ↦ decide (i ≠ 0)) (p := (0, false)) (q := (1, false)) rfl
      not_orderTwoLaguerrePlane_collinear (by simp)) (fun i ↦ decide (i ≠ 0)) (0, false) :=
  orderTwoLaguerrePlane.tangentAt_tangentCircle isLaguerrePlane_orderTwoLaguerrePlane rfl
    not_orderTwoLaguerrePlane_collinear (by simp)

/-- Non-tautology witness for `LaguerrePlane.TangentAt` on `LaguerrePlane.orderTwoLaguerrePlane`. -/
theorem not_orderTwoLaguerrePlane_tangentAt :
    ¬ orderTwoLaguerrePlane.TangentAt (fun _ ↦ false) (fun _ ↦ false) (0, false) := fun ⟨_, _, h⟩ ↦
  by simpa using (h ▸ ⟨rfl, rfl⟩ : ((1 : Fin 3), false) ∈ ({((0 : Fin 3), false)} : Set _))

/-- Degenerate incidence structure on $\{0, 1, 2\} \times \{0, 1\}$ with constant circles. -/
@[expose] def constantCircleLaguerrePlane : LaguerrePlane (Fin 3 × Bool) (Fin 3) (Fin 3 → Bool) :=
  ⟨fun l ↦ { p | p.1 = l }, fun c ↦ { p | p.2 = c 0 }⟩

lemma constantCircleLaguerrePlane_def : constantCircleLaguerrePlane =
    ⟨fun l : Fin 3 ↦ { p | p.1 = l }, fun c : Fin 3 → Bool ↦ { p | p.2 = c 0 }⟩ := rfl

@[simp, grind =] lemma mem_constantCircleLaguerrePlane_lineSet {l : Fin 3} {p : Fin 3 × Bool} :
    p ∈ constantCircleLaguerrePlane.lineSet l ↔ p.1 = l := Iff.rfl

@[simp, grind =] lemma mem_constantCircleLaguerrePlane_circleSet {c : Fin 3 → Bool}
    {p : Fin 3 × Bool} : p ∈ constantCircleLaguerrePlane.circleSet c ↔ p.2 = c 0 := Iff.rfl

/-- Non-tautology witness for `LaguerrePlane.IsLaguerrePlane`. -/
theorem not_isLaguerrePlane_constantCircleLaguerrePlane :
    ¬ constantCircleLaguerrePlane.IsLaguerrePlane := fun hLP ↦ by
  obtain ⟨c, ⟨hc₀, _, hc₂⟩, _⟩ := constantCircleLaguerrePlane.existsUnique_circle
    (p₁ := (0, false)) (p₂ := (1, false)) (p₃ := (2, true)) hLP
    (by rintro l ⟨rfl, h⟩; exact Fin.zero_ne_one h.symm)
    (by rintro l ⟨rfl, h⟩; exact absurd h (by simp))
    (by rintro l ⟨rfl, h⟩; exact absurd h (by simp))
  exact Bool.false_ne_true (hc₀.trans hc₂.symm)

/-- Carrier equivalence on `LaguerrePlane.orderTwoLaguerrePlane` swapping lines $0$ and $1$. -/
@[expose] def orderTwoLineSwapIso : orderTwoLaguerrePlane.Iso orderTwoLaguerrePlane :=
  ⟨Equiv.refl (Fin 3 × Bool), Equiv.swap 0 1, Equiv.refl (Fin 3 → Bool)⟩

lemma orderTwoLineSwapIso_def : orderTwoLineSwapIso =
    ⟨Equiv.refl (Fin 3 × Bool), Equiv.swap 0 1, Equiv.refl (Fin 3 → Bool)⟩ := rfl

/-- Non-tautology witness for `LaguerrePlane.IsIso` via `LaguerrePlane.orderTwoLineSwapIso`. -/
theorem not_isIso_orderTwoLineSwapIso :
    ¬ orderTwoLaguerrePlane.IsIso orderTwoLaguerrePlane orderTwoLineSwapIso := fun hf ↦ by
  have h := (hf.mem_lineSet_iff (0, false) 0).mpr rfl; simp [orderTwoLineSwapIso] at h

/-- Fiber translation automorphism of `LaguerrePlane.orderTwoLaguerrePlane` by a shift vector. -/
@[expose] def orderTwoTransAut (v : Fin 3 → Bool) : orderTwoLaguerrePlane.Aut :=
  ⟨⟨fun p ↦ (p.1, bne p.2 (v p.1)), fun p ↦ (p.1, bne p.2 (v p.1)),
      fun ⟨i, b⟩ ↦ by dsimp; cases b <;> cases v i <;> rfl,
      fun ⟨i, b⟩ ↦ by dsimp; cases b <;> cases v i <;> rfl⟩,
    Equiv.refl (Fin 3), ⟨fun c i ↦ bne (c i) (v i), fun c i ↦ bne (c i) (v i),
      fun c ↦ funext fun i ↦ by dsimp; cases c i <;> cases v i <;> rfl,
      fun c ↦ funext fun i ↦ by dsimp; cases c i <;> cases v i <;> rfl⟩⟩

lemma orderTwoTransAut_def (v : Fin 3 → Bool) :
    ((orderTwoTransAut v).pointEquiv : Fin 3 × Bool → Fin 3 × Bool) =
      fun p ↦ (p.1, bne p.2 (v p.1)) := rfl

/-- Every fiber translation `LaguerrePlane.orderTwoTransAut` is an isomorphism. -/
theorem isIso_orderTwoTransAut (v : Fin 3 → Bool) :
    orderTwoLaguerrePlane.IsIso orderTwoLaguerrePlane (orderTwoTransAut v).toIso :=
  ⟨fun _ _ ↦ Iff.rfl, fun p c ↦ by
    simp only [mem_orderTwoLaguerrePlane_circleSet, orderTwoTransAut, Equiv.coe_fn_mk]
    cases p.2 <;> cases c p.1 <;> cases v p.1 <;> decide⟩

/-- `LaguerrePlane.orderTwoLaguerrePlane` is an elation Laguerre plane. -/
theorem orderTwoLaguerrePlane_isElationLaguerrePlane :
    orderTwoLaguerrePlane.IsElationLaguerrePlane := by
  have hone : (1 : orderTwoLaguerrePlane.Aut) = orderTwoTransAut (fun _ ↦ false) :=
    Aut.ext (Equiv.ext fun ⟨i, b⟩ ↦ by change (i, b) = (i, bne b false); cases b <;> rfl) rfl
      (Equiv.ext fun c ↦ funext fun i ↦ by change c i = bne (c i) false; cases c i <;> rfl)
  have hmul (v₁ v₂ : Fin 3 → Bool) :
      orderTwoTransAut v₁ * orderTwoTransAut v₂ =
        orderTwoTransAut (fun i ↦ bne (v₁ i) (v₂ i)) :=
    Aut.ext (Equiv.ext fun ⟨i, b⟩ ↦ by
        dsimp [orderTwoTransAut]; cases b <;> cases v₁ i <;> cases v₂ i <;> rfl) rfl
      (Equiv.ext fun c ↦ funext fun i ↦ by
        dsimp [orderTwoTransAut]; cases c i <;> cases v₁ i <;> cases v₂ i <;> rfl)
  refine ⟨⟨⟨⟨{ g | ∃ v, g = orderTwoTransAut v }, ?_⟩, ⟨fun _ ↦ false, hone⟩⟩, ?_⟩, ?_, ?_⟩
  · rintro _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
    exact ⟨fun i ↦ bne (v₁ i) (v₂ i), hmul v₁ v₂⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨isIso_orderTwoTransAut v, fun _ ↦ rfl⟩
  · intro c₁ c₂
    refine ⟨orderTwoTransAut (fun i ↦ bne (c₁ i) (c₂ i)),
      ⟨⟨_, rfl⟩, funext fun i ↦ by
        dsimp [orderTwoTransAut]; cases c₁ i <;> cases c₂ i <;> decide⟩, ?_⟩
    rintro _ ⟨⟨w, rfl⟩, hw⟩
    congr 1; funext i
    have hi := congrFun hw i
    dsimp [orderTwoTransAut] at hi
    revert hi; cases c₁ i <;> cases c₂ i <;> cases w i <;> decide

/-- Derived point carrier nontriviality for `LaguerrePlane.orderTwoLaguerrePlane` at $(0, 0)$. -/
theorem nontrivial_orderTwoDerivedPoint :
    Nontrivial (orderTwoLaguerrePlane.DerivedPoint (0, false)) :=
  ⟨⟨(1, false), not_orderTwoLaguerrePlane_collinear⟩,
    ⟨(1, true), by rw [not_collinear_iff_forall]; rintro l ⟨rfl, h⟩; exact Fin.zero_ne_one h.symm⟩,
    fun h ↦ Bool.false_ne_true (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).2⟩

/-- Concrete positive witness: the derived plane of `LaguerrePlane.orderTwoLaguerrePlane` at
$(0, 0)$ is a combinatorial affine plane (`Configuration.AffinePlane`). -/
theorem affinePlane_orderTwoDerived :
    Configuration.AffinePlane (orderTwoLaguerrePlane.DerivedPoint (0, false))
      (orderTwoLaguerrePlane.DerivedLine (0, false)) :=
  orderTwoLaguerrePlane.affinePlane_derived isLaguerrePlane_orderTwoLaguerrePlane (0, false)

/-- Non-identity incidence automorphism on the derived plane of
`LaguerrePlane.orderTwoLaguerrePlane` at $(0, 0)$. -/
@[expose] def orderTwoDerivedTransIso :
    Configuration.Iso (orderTwoLaguerrePlane.DerivedPoint (0, false))
      (orderTwoLaguerrePlane.DerivedLine (0, false))
      (orderTwoLaguerrePlane.DerivedPoint (0, false))
      (orderTwoLaguerrePlane.DerivedLine (0, false)) :=
  (isIso_orderTwoTransAut (fun i ↦ decide (i = 1))).derivedIso (0, false)

lemma orderTwoDerivedTransIso_def : orderTwoDerivedTransIso =
    (isIso_orderTwoTransAut (fun i ↦ decide (i = 1))).derivedIso (0, false) := rfl

/-- The point bijection of `LaguerrePlane.orderTwoDerivedTransIso` is not the identity. -/
theorem orderTwoDerivedTransIso_pointEquiv_ne_refl :
    orderTwoDerivedTransIso.pointEquiv ≠ Equiv.refl _ := fun h ↦ by
  have h1 := congrArg (fun e ↦ (e ⟨(1, false), not_orderTwoLaguerrePlane_collinear⟩).val.2) h
  dsimp [orderTwoDerivedTransIso, IsIso.derivedIso, orderTwoTransAut] at h1
  exact Bool.false_ne_true h1.symm

/-- Non-tautology witness: swapping $(1, 0)$ and $(2, 0)$ while fixing derived lines does not
extend to a `Configuration.Iso` on the derived plane of `LaguerrePlane.orderTwoLaguerrePlane`. -/
theorem not_exists_derivedIso_pointSwap :
    ¬ ∃ e : Configuration.Iso (orderTwoLaguerrePlane.DerivedPoint (0, false))
        (orderTwoLaguerrePlane.DerivedLine (0, false))
        (orderTwoLaguerrePlane.DerivedPoint (0, false))
        (orderTwoLaguerrePlane.DerivedLine (0, false)),
      e.pointEquiv = @Equiv.swap _ (@Subtype.instDecidableEq (Fin 3 × Bool) _ inferInstance)
        ⟨(1, false), not_orderTwoLaguerrePlane_collinear⟩
        ⟨(2, false), by
          rw [not_collinear_iff_forall]; rintro l ⟨rfl, h⟩; exact absurd h (by simp)⟩ ∧
      e.lineEquiv = Equiv.refl _ := by
  rintro ⟨e, hp, hl⟩
  have hmem := (e.mem_iff
    (p := ⟨(1, false), not_orderTwoLaguerrePlane_collinear⟩)
    (l := Sum.inl ⟨1, mt mem_orderTwoLaguerrePlane_lineSet.mp Fin.zero_ne_one⟩)).mpr rfl
  rw [hp, hl] at hmem
  exact absurd (mem_orderTwoLaguerrePlane_lineSet.mp hmem) (by decide)
end LaguerrePlane
end KernelAndElationLaguerrePlanes
