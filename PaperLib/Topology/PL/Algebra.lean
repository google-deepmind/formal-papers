module

public import TauCeti.Topology.PL.Product

import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Vector-Space Calculus and Finite Coordinate Products of Piecewise-Linear Maps

Because continuous affine maps into a topological additive group form an additive group (and an
`ℝ`-vector space under continuous constant scalar multiplication), refining finite polyhedral covers
by pairwise intersections closes piecewise-affine maps (`TauCeti.IsPiecewiseAffineOn`),
piecewise-linear maps (`TauCeti.IsPLOn`), and piecewise-linear germs (`TauCeti.IsPLWithinAt`) under
pointwise addition, negation, subtraction, finite sums, and constant real scalar multiplication.
Intersecting covers across a finite coordinate index type likewise characterizes piecewise-affine
maps, piecewise-linear maps, and piecewise-linear germs into dependent finite products `∀ i, F i`
componentwise.

## Main declarations

* `TauCeti.isPiecewiseAffineOn_empty`, `TauCeti.isPLOn_empty`, `TauCeti.isPLWithinAt_empty`,
  `TauCeti.isPiecewiseAffineOn_singleton`, `TauCeti.isPLOn_singleton`: every map is piecewise affine
  and piecewise linear on `∅` and on `{x}`, and piecewise linear within `∅` at `x`.
* `TauCeti.isPiecewiseAffineOn_const`, `TauCeti.isPLOn_const`, `TauCeti.isPLWithinAt_const`,
  `TauCeti.isPiecewiseAffineOn_zero`, `TauCeti.isPLOn_zero`, `TauCeti.isPLWithinAt_zero`: constant
  and zero maps are piecewise affine, piecewise linear, and piecewise linear at a point.
* `ContinuousLinearMap.isPiecewiseAffineOn`, `ContinuousLinearMap.isPLOn`,
  `ContinuousLinearMap.isPLWithinAt`: continuous linear maps are piecewise affine, piecewise linear,
  and piecewise linear at a point.
* `TauCeti.IsPLWithinAt.prodMk`, `TauCeti.isPLWithinAt_prod_iff`, `TauCeti.IsPLWithinAt.prodMap`:
  pairing, product characterization, and Cartesian products of piecewise-linear germs, complementing
  `TauCeti.Topology.PL.Product`.
* `TauCeti.IsPiecewiseAffineOn.add`, `TauCeti.IsPiecewiseAffineOn.neg`,
  `TauCeti.IsPiecewiseAffineOn.sub`, `TauCeti.IsPiecewiseAffineOn.const_smul`,
  `TauCeti.IsPiecewiseAffineOn.sum`, `TauCeti.IsPLOn.add`, `TauCeti.IsPLOn.neg`,
  `TauCeti.IsPLOn.sub`, `TauCeti.IsPLOn.const_smul`, `TauCeti.IsPLOn.sum`,
  `TauCeti.IsPLWithinAt.add`, `TauCeti.IsPLWithinAt.neg`, `TauCeti.IsPLWithinAt.sub`,
  `TauCeti.IsPLWithinAt.const_smul`, `TauCeti.IsPLWithinAt.sum`: pointwise group and scalar
  operations on piecewise-affine maps, piecewise-linear maps, and piecewise-linear germs.
* `TauCeti.piecewiseAffineOnAddSubgroup`, `TauCeti.piecewiseAffineOnSubmodule`,
  `TauCeti.plOnAddSubgroup`, `TauCeti.plOnSubmodule`,
  `TauCeti.plWithinAtAddSubgroup`, `TauCeti.plWithinAtSubmodule`: bundled additive subgroups and
  `ℝ`-submodules of `E → F`.
* `TauCeti.IsPiecewiseAffineOn.eval`, `TauCeti.IsPLOn.eval`, `TauCeti.IsPLWithinAt.eval`,
  `TauCeti.isPiecewiseAffineOn_pi_iff`, `TauCeti.isPLOn_pi_iff`, `TauCeti.isPLWithinAt_pi_iff`:
  coordinate projections and componentwise characterizations into dependent finite products.

## References

* Gerlind Plonka, Yannick Riebe, Yurii Kolomoitsev, *Spline Representation and Redundancies of
  One-Dimensional ReLU Neural Network Models*, arXiv:2207.14609 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Set Topology

namespace TauCeti

section BasicDomainsAndConst

variable {E F G D : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [AddCommGroup D] [Module ℝ D] [TopologicalSpace D]

/-- Every map `f : E → F` is piecewise affine on the empty set `∅`. -/
@[simp]
theorem isPiecewiseAffineOn_empty (f : E → F) : IsPiecewiseAffineOn f ∅ :=
  isPiecewiseAffineOn_iff.mpr
    ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, empty_subset _, fun i ↦ i.elim0⟩

/-- Every map `f : E → F` is piecewise linear on the empty set `∅`. -/
@[simp]
theorem isPLOn_empty (f : E → F) : IsPLOn f ∅ :=
  (isPiecewiseAffineOn_empty f).isPLOn

/-- Every map `f : E → F` is piecewise affine on any singleton `{x}`. -/
@[simp]
theorem isPiecewiseAffineOn_singleton (f : E → F) (x : E) : IsPiecewiseAffineOn f {x} :=
  (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (f x)) {x}).congr
    fun _ hy ↦ congrArg f hy

/-- Every map `f : E → F` is piecewise linear on any singleton `{x}`. -/
@[simp]
theorem isPLOn_singleton (f : E → F) (x : E) : IsPLOn f {x} :=
  (isPiecewiseAffineOn_singleton f x).isPLOn

/-- Every map `f : E → F` is piecewise linear within the empty set `∅` at any point `x`. -/
@[simp]
theorem isPLWithinAt_empty (f : E → F) (x : E) : IsPLWithinAt f ∅ x :=
  isPLWithinAt_iff.mpr ⟨{x}, mem_singleton x, mem_of_superset self_mem_nhdsWithin (empty_subset _),
    isPiecewiseAffineOn_singleton f x⟩

/-- Every constant map `fun _ : E ↦ c` is piecewise affine on any subset `V : Set E`. -/
theorem isPiecewiseAffineOn_const {c : F} {V : Set E} :
    IsPiecewiseAffineOn (fun _ : E ↦ c) V :=
  isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E c) V

/-- Every constant map `fun _ : E ↦ c` is piecewise linear on any subset `s : Set E`. -/
theorem isPLOn_const {c : F} {s : Set E} : IsPLOn (fun _ : E ↦ c) s :=
  isPiecewiseAffineOn_const.isPLOn

/-- Every constant map `fun _ : E ↦ c` is piecewise linear within any subset `s : Set E` at any
point `x : E`. -/
theorem isPLWithinAt_const {c : F} {s : Set E} {x : E} :
    IsPLWithinAt (fun _ : E ↦ c) s x :=
  (ContinuousAffineMap.const ℝ E c).isPLWithinAt s x

/-- The zero map `0 : E → F` is piecewise affine on any subset `V : Set E`. -/
theorem isPiecewiseAffineOn_zero (V : Set E) : IsPiecewiseAffineOn (0 : E → F) V :=
  isPiecewiseAffineOn_const

/-- The zero map `0 : E → F` is piecewise linear on any subset `s : Set E`. -/
theorem isPLOn_zero (s : Set E) : IsPLOn (0 : E → F) s :=
  isPLOn_const

/-- The zero map `0 : E → F` is piecewise linear within any subset `s : Set E` at any point
`x : E`. -/
theorem isPLWithinAt_zero (s : Set E) (x : E) : IsPLWithinAt (0 : E → F) s x :=
  isPLWithinAt_const

/-- Every continuous linear map `L : E →L[ℝ] F` is piecewise affine on any subset `V : Set E`. -/
theorem _root_.ContinuousLinearMap.isPiecewiseAffineOn (L : E →L[ℝ] F) (V : Set E) :
    IsPiecewiseAffineOn (⇑L) V :=
  isPiecewiseAffineOn_continuousAffineMap L.toContinuousAffineMap V

/-- Every continuous linear map `L : E →L[ℝ] F` is piecewise linear on any subset `s : Set E`. -/
theorem _root_.ContinuousLinearMap.isPLOn (L : E →L[ℝ] F) (s : Set E) :
    IsPLOn (⇑L) s :=
  isPLOn_continuousAffineMap L.toContinuousAffineMap s

/-- Every continuous linear map `L : E →L[ℝ] F` is piecewise linear within any subset `s : Set E`
at any point `x : E`. -/
theorem _root_.ContinuousLinearMap.isPLWithinAt (L : E →L[ℝ] F) (s : Set E) (x : E) :
    IsPLWithinAt (⇑L) s x :=
  L.toContinuousAffineMap.isPLWithinAt s x

/-- Pairing two maps that are piecewise linear within `s` at `x` yields a map that is piecewise
linear within `s` at `x`. -/
theorem IsPLWithinAt.prodMk {f : E → F} {g : E → G} {s : Set E} {x : E}
    (hf : IsPLWithinAt f s x) (hg : IsPLWithinAt g s x) :
    IsPLWithinAt (fun z ↦ (f z, g z)) s x := by
  obtain ⟨U, hxU, hU, hfU⟩ := isPLWithinAt_iff.mp hf
  obtain ⟨V, hxV, hV, hgV⟩ := isPLWithinAt_iff.mp hg
  exact isPLWithinAt_iff.mpr ⟨U ∩ V, ⟨hxU, hxV⟩, inter_mem hU hV,
    (hfU.mono inter_subset_left).prodMk (hgV.mono inter_subset_right)⟩

/-- A map into a binary product `F × G` is piecewise linear within `s` at `x` if and only if both
components are piecewise linear within `s` at `x`. -/
@[simp]
theorem isPLWithinAt_prod_iff {f : E → F × G} {s : Set E} {x : E} :
    IsPLWithinAt f s x ↔
      IsPLWithinAt (fun z ↦ (f z).1) s x ∧ IsPLWithinAt (fun z ↦ (f z).2) s x :=
  ⟨fun hf ↦
    ⟨((ContinuousLinearMap.fst ℝ F G).isPLWithinAt univ (f x)).comp hf (mapsTo_univ _ _),
      ((ContinuousLinearMap.snd ℝ F G).isPLWithinAt univ (f x)).comp hf (mapsTo_univ _ _)⟩,
    fun ⟨hf, hg⟩ ↦ hf.prodMk hg⟩

/-- The Cartesian product map `Prod.map f g` of two maps piecewise linear within `s` at `x` and
within `t` at `y` is piecewise linear within `s ×ˢ t` at `(x, y)`. -/
theorem IsPLWithinAt.prodMap {f : E → F} {g : G → D} {s : Set E} {t : Set G} {x : E} {y : G}
    (hf : IsPLWithinAt f s x) (hg : IsPLWithinAt g t y) :
    IsPLWithinAt (Prod.map f g) (s ×ˢ t) (x, y) :=
  (hf.comp ((ContinuousLinearMap.fst ℝ E G).isPLWithinAt (s ×ˢ t) (x, y))
    mapsTo_fst_prod).prodMk
    (hg.comp ((ContinuousLinearMap.snd ℝ E G).isPLWithinAt (s ×ˢ t) (x, y))
      mapsTo_snd_prod)

end BasicDomainsAndConst

section VectorSpaceOperations

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

section AddGroupOp

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F]

/-- Pointwise sum of two maps piecewise affine on `V` into a topological additive group `F`. -/
theorem IsPiecewiseAffineOn.add {f g : E → F} {V : Set E}
    (hf : IsPiecewiseAffineOn f V) (hg : IsPiecewiseAffineOn g V) :
    IsPiecewiseAffineOn (f + g) V :=
  ((ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F).isPiecewiseAffineOn univ).comp
    (hf.prodMk hg) (mapsTo_univ _ _)

/-- Pointwise negation of a map piecewise affine on `V` into a topological additive group `F`. -/
theorem IsPiecewiseAffineOn.neg {f : E → F} {V : Set E} (hf : IsPiecewiseAffineOn f V) :
    IsPiecewiseAffineOn (-f) V :=
  ((-ContinuousLinearMap.id ℝ F).isPiecewiseAffineOn univ).comp hf (mapsTo_univ _ _)

/-- Pointwise difference of two maps piecewise affine on `V` into a topological additive group
`F`. -/
theorem IsPiecewiseAffineOn.sub {f g : E → F} {V : Set E}
    (hf : IsPiecewiseAffineOn f V) (hg : IsPiecewiseAffineOn g V) :
    IsPiecewiseAffineOn (f - g) V :=
  ((ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F).isPiecewiseAffineOn univ).comp
    (hf.prodMk hg) (mapsTo_univ _ _)

/-- Finite pointwise sum of maps piecewise affine on `V` into a topological additive group `F`. -/
theorem IsPiecewiseAffineOn.sum {ι : Type*} {I : Finset ι} {f : ι → E → F} {V : Set E}
    (hf : ∀ i ∈ I, IsPiecewiseAffineOn (f i) V) :
    IsPiecewiseAffineOn (fun x ↦ ∑ i ∈ I, f i x) V := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using isPiecewiseAffineOn_const (c := (0 : F)) (V := V)
  | @insert a J ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a J)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hadd.congr fun x _ ↦ Finset.sum_insert ha

/-- Pointwise sum of two maps piecewise linear on `s` into a topological additive group `F`. -/
theorem IsPLOn.add {f g : E → F} {s : Set E} (hf : IsPLOn f s) (hg : IsPLOn g s) :
    IsPLOn (f + g) s :=
  ((ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F).isPLOn univ).comp
    (hf.prodMk hg) (mapsTo_univ _ _)

/-- Pointwise negation of a map piecewise linear on `s` into a topological additive group `F`. -/
theorem IsPLOn.neg {f : E → F} {s : Set E} (hf : IsPLOn f s) : IsPLOn (-f) s :=
  ((-ContinuousLinearMap.id ℝ F).isPLOn univ).comp hf (mapsTo_univ _ _)

/-- Pointwise difference of two maps piecewise linear on `s` into a topological additive group
`F`. -/
theorem IsPLOn.sub {f g : E → F} {s : Set E} (hf : IsPLOn f s) (hg : IsPLOn g s) :
    IsPLOn (f - g) s :=
  ((ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F).isPLOn univ).comp
    (hf.prodMk hg) (mapsTo_univ _ _)

/-- Finite pointwise sum of maps piecewise linear on `s` into a topological additive group `F`. -/
theorem IsPLOn.sum {ι : Type*} {I : Finset ι} {f : ι → E → F} {s : Set E}
    (hf : ∀ i ∈ I, IsPLOn (f i) s) :
    IsPLOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using isPLOn_const (c := (0 : F)) (s := s)
  | @insert a J ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a J)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hadd.congr fun x _ ↦ Finset.sum_insert ha

/-- Pointwise sum of two germs piecewise linear within `s` at `x` into a topological additive group
`F`. -/
theorem IsPLWithinAt.add {f g : E → F} {s : Set E} {x : E}
    (hf : IsPLWithinAt f s x) (hg : IsPLWithinAt g s x) :
    IsPLWithinAt (f + g) s x :=
  IsPLWithinAt.comp (f := fun z ↦ (f z, g z))
    ((ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F).isPLWithinAt univ
      (f x, g x))
    (hf.prodMk hg) (mapsTo_univ _ _)

/-- Pointwise negation of a germ piecewise linear within `s` at `x` into a topological additive
group `F`. -/
theorem IsPLWithinAt.neg {f : E → F} {s : Set E} {x : E} (hf : IsPLWithinAt f s x) :
    IsPLWithinAt (-f) s x :=
  ((-ContinuousLinearMap.id ℝ F).isPLWithinAt univ (f x)).comp hf (mapsTo_univ _ _)

/-- Pointwise difference of two germs piecewise linear within `s` at `x` into a topological
additive group `F`. -/
theorem IsPLWithinAt.sub {f g : E → F} {s : Set E} {x : E}
    (hf : IsPLWithinAt f s x) (hg : IsPLWithinAt g s x) :
    IsPLWithinAt (f - g) s x :=
  IsPLWithinAt.comp (f := fun z ↦ (f z, g z))
    ((ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F).isPLWithinAt univ
      (f x, g x))
    (hf.prodMk hg) (mapsTo_univ _ _)

/-- Finite pointwise sum of germs piecewise linear within `s` at `x` into a topological additive
group `F`. -/
theorem IsPLWithinAt.sum {ι : Type*} {I : Finset ι} {f : ι → E → F} {s : Set E} {x : E}
    (hf : ∀ i ∈ I, IsPLWithinAt (f i) s x) :
    IsPLWithinAt (fun z ↦ ∑ i ∈ I, f i z) s x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using isPLWithinAt_const (c := (0 : F)) (s := s) (x := x)
  | @insert a J ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a J)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hadd.congr (fun z _ ↦ Finset.sum_insert ha) (Finset.sum_insert ha)

end AddGroupOp

section BundledAddSubgroup

variable (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F]

/-- The additive subgroup of maps `E → F` that are piecewise affine on `V`. -/
def piecewiseAffineOnAddSubgroup (V : Set E) : AddSubgroup (E → F) where
  carrier := {f | IsPiecewiseAffineOn f V}
  zero_mem' := isPiecewiseAffineOn_zero V
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.neg

/-- The underlying set of `piecewiseAffineOnAddSubgroup F V` consists of all maps `E → F` that are
piecewise affine on `V`. -/
theorem piecewiseAffineOnAddSubgroup_def (V : Set E) :
    (piecewiseAffineOnAddSubgroup F V : Set (E → F)) = {f | IsPiecewiseAffineOn f V} := by
  ext f
  exact Iff.rfl

/-- The additive subgroup of maps `E → F` that are piecewise linear on `s`. -/
def plOnAddSubgroup (s : Set E) : AddSubgroup (E → F) where
  carrier := {f | IsPLOn f s}
  zero_mem' := isPLOn_zero s
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.neg

/-- The underlying set of `plOnAddSubgroup F s` consists of all maps `E → F` that are piecewise
linear on `s`. -/
theorem plOnAddSubgroup_def (s : Set E) :
    (plOnAddSubgroup F s : Set (E → F)) = {f | IsPLOn f s} := by
  ext f
  exact Iff.rfl

/-- The additive subgroup of maps `E → F` that are piecewise linear within `s` at `x`. -/
def plWithinAtAddSubgroup (s : Set E) (x : E) : AddSubgroup (E → F) where
  carrier := {f | IsPLWithinAt f s x}
  zero_mem' := isPLWithinAt_zero s x
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.neg

/-- The underlying set of `plWithinAtAddSubgroup F s x` consists of all maps `E → F` that are
piecewise linear within `s` at `x`. -/
theorem plWithinAtAddSubgroup_def (s : Set E) (x : E) :
    (plWithinAtAddSubgroup F s x : Set (E → F)) = {f | IsPLWithinAt f s x} := by
  ext f
  exact Iff.rfl

end BundledAddSubgroup

section BundledAddSubgroupMemIff

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F]

/-- Membership in `piecewiseAffineOnAddSubgroup F V` is equivalent to `IsPiecewiseAffineOn f V`. -/
@[simp, grind =]
theorem mem_piecewiseAffineOnAddSubgroup_iff {V : Set E} {f : E → F} :
    f ∈ piecewiseAffineOnAddSubgroup F V ↔ IsPiecewiseAffineOn f V :=
  Iff.rfl

/-- Membership in `plOnAddSubgroup F s` is equivalent to `IsPLOn f s`. -/
@[simp, grind =]
theorem mem_plOnAddSubgroup_iff {s : Set E} {f : E → F} :
    f ∈ plOnAddSubgroup F s ↔ IsPLOn f s :=
  Iff.rfl

/-- Membership in `plWithinAtAddSubgroup F s x` is equivalent to `IsPLWithinAt f s x`. -/
@[simp, grind =]
theorem mem_plWithinAtAddSubgroup_iff {s : Set E} {x : E} {f : E → F} :
    f ∈ plWithinAtAddSubgroup F s x ↔ IsPLWithinAt f s x :=
  Iff.rfl

end BundledAddSubgroupMemIff

section ConstSMul

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [ContinuousConstSMul ℝ F]

/-- Constant real scalar multiple `c • f` of a map `f` piecewise affine on `V`. -/
theorem IsPiecewiseAffineOn.const_smul {f : E → F} {V : Set E} (hf : IsPiecewiseAffineOn f V)
    (c : ℝ) : IsPiecewiseAffineOn (c • f) V :=
  ((c • ContinuousLinearMap.id ℝ F).isPiecewiseAffineOn univ).comp hf (mapsTo_univ _ _)

/-- Constant real scalar multiple `c • f` of a map `f` piecewise linear on `s`. -/
theorem IsPLOn.const_smul {f : E → F} {s : Set E} (hf : IsPLOn f s) (c : ℝ) :
    IsPLOn (c • f) s :=
  ((c • ContinuousLinearMap.id ℝ F).isPLOn univ).comp hf (mapsTo_univ _ _)

/-- Constant real scalar multiple `c • f` of a germ `f` piecewise linear within `s` at `x`. -/
theorem IsPLWithinAt.const_smul {f : E → F} {s : Set E} {x : E} (hf : IsPLWithinAt f s x)
    (c : ℝ) : IsPLWithinAt (c • f) s x :=
  ((c • ContinuousLinearMap.id ℝ F).isPLWithinAt univ (f x)).comp hf (mapsTo_univ _ _)

end ConstSMul

section BundledSubmodule

variable (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul ℝ F]

/-- The `ℝ`-submodule of maps `E → F` that are piecewise affine on `V`. -/
def piecewiseAffineOnSubmodule (V : Set E) : Submodule ℝ (E → F) where
  carrier := {f | IsPiecewiseAffineOn f V}
  zero_mem' := isPiecewiseAffineOn_zero V
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

/-- The underlying set of `piecewiseAffineOnSubmodule F V` consists of all maps `E → F` that are
piecewise affine on `V`. -/
theorem piecewiseAffineOnSubmodule_def (V : Set E) :
    (piecewiseAffineOnSubmodule F V : Set (E → F)) = {f | IsPiecewiseAffineOn f V} := by
  ext f
  exact Iff.rfl

/-- The `ℝ`-submodule of maps `E → F` that are piecewise linear on `s`. -/
def plOnSubmodule (s : Set E) : Submodule ℝ (E → F) where
  carrier := {f | IsPLOn f s}
  zero_mem' := isPLOn_zero s
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

/-- The underlying set of `plOnSubmodule F s` consists of all maps `E → F` that are piecewise
linear on `s`. -/
theorem plOnSubmodule_def (s : Set E) :
    (plOnSubmodule F s : Set (E → F)) = {f | IsPLOn f s} := by
  ext f
  exact Iff.rfl

/-- The `ℝ`-submodule of maps `E → F` that are piecewise linear within `s` at `x`. -/
def plWithinAtSubmodule (s : Set E) (x : E) : Submodule ℝ (E → F) where
  carrier := {f | IsPLWithinAt f s x}
  zero_mem' := isPLWithinAt_zero s x
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

/-- The underlying set of `plWithinAtSubmodule F s x` consists of all maps `E → F` that are
piecewise linear within `s` at `x`. -/
theorem plWithinAtSubmodule_def (s : Set E) (x : E) :
    (plWithinAtSubmodule F s x : Set (E → F)) = {f | IsPLWithinAt f s x} := by
  ext f
  exact Iff.rfl

end BundledSubmodule

section BundledMemIff

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F]

/-- Membership in `piecewiseAffineOnSubmodule F V` is equivalent to `IsPiecewiseAffineOn f V`. -/
@[simp, grind =]
theorem mem_piecewiseAffineOnSubmodule_iff [ContinuousConstSMul ℝ F] {V : Set E} {f : E → F} :
    f ∈ piecewiseAffineOnSubmodule F V ↔ IsPiecewiseAffineOn f V :=
  Iff.rfl

/-- Membership in `plOnSubmodule F s` is equivalent to `IsPLOn f s`. -/
@[simp, grind =]
theorem mem_plOnSubmodule_iff [ContinuousConstSMul ℝ F] {s : Set E} {f : E → F} :
    f ∈ plOnSubmodule F s ↔ IsPLOn f s :=
  Iff.rfl

/-- Membership in `plWithinAtSubmodule F s x` is equivalent to `IsPLWithinAt f s x`. -/
@[simp, grind =]
theorem mem_plWithinAtSubmodule_iff [ContinuousConstSMul ℝ F] {s : Set E} {x : E} {f : E → F} :
    f ∈ plWithinAtSubmodule F s x ↔ IsPLWithinAt f s x :=
  Iff.rfl

end BundledMemIff

end VectorSpaceOperations

section Pi

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {ι : Type*} {F : ι → Type*}
  [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)] [∀ i, TopologicalSpace (F i)]

/-- Evaluating a piecewise-affine map `f : E → ∀ i, F i` at any coordinate `i : ι` yields a
piecewise-affine map (without any finiteness assumption on `ι`). -/
theorem IsPiecewiseAffineOn.eval {f : E → ∀ i, F i} {V : Set E}
    (hf : IsPiecewiseAffineOn f V) (i : ι) :
    IsPiecewiseAffineOn (fun x ↦ f x i) V :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := F) i).isPiecewiseAffineOn univ).comp hf
    (mapsTo_univ _ _)

/-- Evaluating a piecewise-linear map `f : E → ∀ i, F i` at any coordinate `i : ι` yields a
piecewise-linear map (without any finiteness assumption on `ι`). -/
theorem IsPLOn.eval {f : E → ∀ i, F i} {s : Set E} (hf : IsPLOn f s) (i : ι) :
    IsPLOn (fun x ↦ f x i) s :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := F) i).isPLOn univ).comp hf (mapsTo_univ _ _)

/-- Evaluating a germ `f : E → ∀ i, F i` piecewise linear within `s` at `x` at any coordinate
`i : ι` yields a germ piecewise linear within `s` at `x` (without any finiteness assumption on
`ι`). -/
theorem IsPLWithinAt.eval {f : E → ∀ i, F i} {s : Set E} {x : E}
    (hf : IsPLWithinAt f s x) (i : ι) :
    IsPLWithinAt (fun z ↦ f z i) s x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := F) i).isPLWithinAt univ (f x)).comp hf
    (mapsTo_univ _ _)

private theorem isPiecewiseAffineOn_of_forall_fin :
    ∀ (n : ℕ) {G : Fin n → Type*} [∀ i, AddCommGroup (G i)]
      [∀ i, Module ℝ (G i)] [∀ i, TopologicalSpace (G i)] {g : E → ∀ i, G i} {W : Set E},
      (∀ i, IsPiecewiseAffineOn (fun x ↦ g x i) W) → IsPiecewiseAffineOn g W
  | 0, G, _, _, _, _, W, _ =>
    (isPiecewiseAffineOn_zero (F := ∀ i : Fin 0, G i) W).congr
      fun _ _ ↦ funext fun i ↦ Fin.elim0 i
  | n + 1, G, _, _, _, g, W, hg => by
    have h0 : IsPiecewiseAffineOn (fun x ↦ g x 0) W := hg 0
    have hsucc : IsPiecewiseAffineOn (fun x (i : Fin n) ↦ g x (Fin.succ i)) W :=
      isPiecewiseAffineOn_of_forall_fin n fun i ↦ hg (Fin.succ i)
    exact (((Fin.consEquivL ℝ G).toContinuousLinearMap.isPiecewiseAffineOn univ).comp
      (h0.prodMk hsucc) (mapsTo_univ _ _)).congr fun _ _ ↦
        funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

/-- For a finite coordinate index type `ι`, a map `f : E → ∀ i, F i` is piecewise affine on `V`
if and only if every coordinate map `fun x ↦ f x i` is piecewise affine on `V`. -/
@[simp]
theorem isPiecewiseAffineOn_pi_iff [Finite ι] {f : E → ∀ i, F i} {V : Set E} :
    IsPiecewiseAffineOn f V ↔ ∀ i, IsPiecewiseAffineOn (fun x ↦ f x i) V := by
  refine ⟨fun hf i ↦ hf.eval i, fun h ↦ ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hfin : IsPiecewiseAffineOn (fun x (k : Fin n) ↦ f x (e.symm k)) V :=
    isPiecewiseAffineOn_of_forall_fin n fun k ↦ h (e.symm k)
  exact (((ContinuousLinearEquiv.piCongrLeft ℝ F e.symm).toContinuousLinearMap.isPiecewiseAffineOn
    univ).comp hfin (mapsTo_univ _ _)).congr fun x _ ↦ by
      funext i
      obtain ⟨k, rfl⟩ := e.symm.surjective i
      exact (Equiv.piCongrLeft_apply_apply F e.symm (fun k' ↦ f x (e.symm k')) k).symm

/-- For a finite coordinate index type `ι`, a map `f : E → ∀ i, F i` is piecewise linear on `s`
if and only if every coordinate map `fun x ↦ f x i` is piecewise linear on `s`. -/
@[simp]
theorem isPLOn_pi_iff [Finite ι] {f : E → ∀ i, F i} {s : Set E} :
    IsPLOn f s ↔ ∀ i, IsPLOn (fun x ↦ f x i) s := by
  refine ⟨fun hf i ↦ hf.eval i, fun h ↦ isPLOn_iff.mpr fun x hx ↦ ?_⟩
  choose W hW hPA using fun i ↦ isPLOn_iff.mp (h i) x hx
  exact ⟨⋂ i, W i, Filter.iInter_mem.mpr hW,
    isPiecewiseAffineOn_pi_iff.mpr fun i ↦ (hPA i).mono (iInter_subset W i)⟩

/-- For a finite coordinate index type `ι`, a map `f : E → ∀ i, F i` is piecewise linear within
`s` at `x` if and only if every coordinate map `fun z ↦ f z i` is piecewise linear within `s` at
`x`. -/
@[simp]
theorem isPLWithinAt_pi_iff [Finite ι] {f : E → ∀ i, F i} {s : Set E} {x : E} :
    IsPLWithinAt f s x ↔ ∀ i, IsPLWithinAt (fun z ↦ f z i) s x := by
  refine ⟨fun hf i ↦ hf.eval i, fun h ↦ ?_⟩
  choose W hxW hW hPA using fun i ↦ isPLWithinAt_iff.mp (h i)
  exact isPLWithinAt_iff.mpr ⟨⋂ i, W i, mem_iInter.mpr hxW, Filter.iInter_mem.mpr hW,
    isPiecewiseAffineOn_pi_iff.mpr fun i ↦ (hPA i).mono (iInter_subset W i)⟩

end Pi

end TauCeti
