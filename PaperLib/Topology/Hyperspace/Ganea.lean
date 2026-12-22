module

public import PaperLib.Topology.Hyperspace.ExactFiniteSubset
public import PaperLib.Topology.Hyperspace.FiniteSubset
public import PaperLib.Topology.Constructions.Sym.Sym2
public import Mathlib.Topology.MetricSpace.Polish

import PaperLib.Topology.Hyperspace.Polish

/-!
# Coordinate-Set Quotients, Symmetric Powers, and Ganea's Homeomorphism

This module develops the coordinate-set quotient $\widetilde{F}_n(X)$
(`TopologicalSpace.CoordSetQuotient X n`) of ordered $n$-tuples $X^n = (\mathrm{Fin}\,n \to X)$ by
equality of coordinate sets, its symmetric-power factor map
$q_n \colon \mathrm{Sym}^n(X) \to \widetilde{F}_n(X)$ (`Sym.toCoordSetQuotient`), positive-degree
coordinate-range and comparison maps $r_n \colon X^n \to \mathrm{Exp}_n(X)$
(`TopologicalSpace.FiniteSubsets.ofFn`), $\Phi_n \colon \widetilde{F}_n(X) \to \mathrm{Exp}_n(X)$
(`TopologicalSpace.CoordSetQuotient.ganeaMap`, with compatibility alias
`TopologicalSpace.CoordSetQuotient.toFiniteSubsets`), and
$\Psi_n \colon \mathrm{Sym}^n(X) \to \mathrm{Exp}_n(X)$ (`Sym.toFiniteSubsets`), Ganea's
homeomorphism $\widetilde{F}_n(X) \simeq_t \mathrm{Exp}_n(X)$ over Hausdorff spaces, global
compactness, connectedness, path-connectedness, separability, and Polishness invariants of
`TopologicalSpace.FiniteSubsets X n`, low-degree identifications at $n = 2$, multiplicity
collapse for $n \ge 3$, and the factorization bridge distinguishing `CoordSetQuotient.ganeaMap`
(a bijection $\widetilde{F}_n(X) \xrightarrow{\sim} \mathrm{Exp}_n(X)$) from the exact-cardinality
subspace embedding `TopologicalSpace.ExactFiniteSubsets.toFiniteSubsets`
($\mathcal{F}_n(X) \hookrightarrow \mathrm{Exp}_n(X)$, which is not surjective for $n \ge 2$).

## Main declarations

- `TopologicalSpace.coordSetSetoid`, `TopologicalSpace.CoordSetQuotient`,
  `TopologicalSpace.CoordSetQuotient.mk`, `Sym.toCoordSetQuotient`,
  `TopologicalSpace.FiniteSubsets.ofFn`, `TopologicalSpace.CoordSetQuotient.ganeaMap`,
  `TopologicalSpace.CoordSetQuotient.toFiniteSubsets`,
  `TopologicalSpace.CoordSetQuotient.equivFiniteSubsets`, `Sym.toFiniteSubsets`:
  coordinate-set equivalence relation and quotient $\widetilde{F}_n(X)$, symmetric-power factor map,
  coordinate-range map, descended Ganea comparison bijection (and compatibility alias), and
  symmetric-power-to-hyperspace map.
- `Sym.isQuotientMap_toCoordSetQuotient`, `TopologicalSpace.FiniteSubsets.continuous_ofFn`,
  `TopologicalSpace.CoordSetQuotient.continuous_ganeaMap`,
  `TopologicalSpace.CoordSetQuotient.isOpenMap_ganeaMap`,
  `TopologicalSpace.CoordSetQuotient.ganeaHomeomorph`,
  `TopologicalSpace.FiniteSubsets.isQuotientMap_ofFn`, `Sym.isQuotientMap_toFiniteSubsets`:
  unconditional continuity and quotient properties, Ganea's openness theorem and homeomorphism
  $\widetilde{F}_n(X) \simeq_t \mathrm{Exp}_n(X)$ over Hausdorff spaces, and quotient presentations
  of $\mathrm{Exp}_n(X)$.
- `TopologicalSpace.FiniteSubsets.instCompactSpace`,
  `TopologicalSpace.FiniteSubsets.instPreconnectedSpace`,
  `TopologicalSpace.FiniteSubsets.instConnectedSpace`,
  `TopologicalSpace.FiniteSubsets.instPathConnectedSpace`,
  `TopologicalSpace.FiniteSubsets.instSeparableSpace`,
  `TopologicalSpace.FiniteSubsets.instPolishSpace`:
  lifting instances and $1 \le n$ equivalences (`compactSpace_iff`, `preconnectedSpace_iff`,
  `connectedSpace_iff`, `separableSpace_iff`, `polishSpace_iff`).
- `Sym.toCoordSetQuotient_two_bijective`, `Sym.homeomorphCoordSetQuotientTwo`,
  `Sym.homeomorphFiniteSubsetsTwo`, `Sym2.homeomorphFiniteSubsetsTwo`,
  `Sym.not_injective_toCoordSetQuotient`, `Sym.not_injective_toFiniteSubsets`:
  degree-$2$ homeomorphisms $\mathrm{Sym}^2(X) \simeq_t \widetilde{F}_2(X)$ and (over Hausdorff $X$)
  $\mathrm{Sym}^2(X) \simeq_t \mathrm{Exp}_2(X) \simeq_t \mathrm{Sym}_2(X)$, contrasted with
  non-injectivity in degrees $n \ge 3$ over nontrivial carriers.
- `TopologicalSpace.ExactFiniteSubsets.toCoordSetQuotient`,
  `TopologicalSpace.ExactFiniteSubsets.ganeaMap_toCoordSetQuotient`,
  `TopologicalSpace.ExactFiniteSubsets.isEmbedding_toCoordSetQuotient`,
  `TopologicalSpace.ExactFiniteSubsets.not_surjective_toFiniteSubsets`,
  `TopologicalSpace.ExactFiniteSubsets.not_surjective_toCoordSetQuotient`:
  factorization of the exact-cardinality embedding `ExactFiniteSubsets.toFiniteSubsets` through
  `CoordSetQuotient.ganeaMap` and non-surjectivity distinction for $n \ge 2$.

## References

* Sebastián Barría, *Hyperspaces of the double arrow*, arXiv:2404.13741 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Function Set Topology TopologicalSpace

/-! ### Part 1: Coordinate-Set Quotient, Coordinate-Range Map, and Symmetric-Power Factor Maps -/

namespace TopologicalSpace

/-- The coordinate-set equivalence relation $\sim_{\mathrm{set}}$ on ordered $n$-tuples
$X^n = (\mathrm{Fin}\,n \to X)$, relating $x$ and $y$ iff `Set.range x = Set.range y`. -/
def coordSetSetoid (X : Type*) (n : ℕ) : Setoid (Fin n → X) where
  r x y := Set.range x = Set.range y
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

/-- Definitional unfolding of the relation of `TopologicalSpace.coordSetSetoid`. -/
lemma coordSetSetoid_def (X : Type*) (n : ℕ) (x y : Fin n → X) :
    (coordSetSetoid X n).r x y = (Set.range x = Set.range y) := rfl

/-- Two $n$-tuples are equivalent under `coordSetSetoid` iff they have the same range. -/
@[simp, grind =] lemma coordSetSetoid_rel_iff {X : Type*} {n : ℕ} {x y : Fin n → X} :
    coordSetSetoid X n x y ↔ Set.range x = Set.range y := Iff.rfl

/-- The coordinate-set quotient $\widetilde{F}_n(X) = X^n / {\sim_{\mathrm{set}}}$ of ordered
$n$-tuples modulo equality of coordinate sets. -/
def CoordSetQuotient (X : Type*) (n : ℕ) : Type _ := Quotient (coordSetSetoid X n)

namespace CoordSetQuotient

section SetTheory
variable {X : Type*} {n : ℕ}

/-- Canonical projection $\phi_n \colon X^n \to \widetilde{F}_n(X)$ sending an ordered $n$-tuple to
its coordinate-set equivalence class. -/
def mk (x : Fin n → X) : CoordSetQuotient X n := Quotient.mk (coordSetSetoid X n) x

/-- Definitional unfolding of `CoordSetQuotient.mk`. -/
lemma mk_def (x : Fin n → X) : mk x = Quotient.mk (coordSetSetoid X n) x := rfl

/-- The canonical projection `CoordSetQuotient.mk` is surjective for every $X$ and $n$. -/
theorem mk_surjective : Function.Surjective (mk : (Fin n → X) → CoordSetQuotient X n) :=
  Quotient.mk_surjective

/-- Two $n$-tuples project to the same class in `CoordSetQuotient` iff their ranges coincide. -/
@[simp, grind =] theorem mk_eq_mk_iff {x y : Fin n → X} :
    mk x = mk y ↔ Set.range x = Set.range y := Quotient.eq

end SetTheory

section QuotientTopology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- When $X$ is a topological space, `CoordSetQuotient X n` carries the quotient topology coinduced
along `CoordSetQuotient.mk` from the product topology on `Fin n → X`. -/
instance instTopologicalSpaceQuotient : TopologicalSpace (CoordSetQuotient X n) :=
  _root_.instTopologicalSpaceQuotient

/-- The canonical projection `CoordSetQuotient.mk` is a topological quotient map. -/
theorem isQuotientMap_mk : Topology.IsQuotientMap (mk : (Fin n → X) → CoordSetQuotient X n) :=
  isQuotientMap_quot_mk

/-- The canonical projection `CoordSetQuotient.mk` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk : Continuous (mk : (Fin n → X) → CoordSetQuotient X n) := continuous_quot_mk

/-- Universal continuity characterization of the quotient topology on `CoordSetQuotient X n`. -/
theorem continuous_iff_comp_mk {g : CoordSetQuotient X n → Y} :
    Continuous g ↔ Continuous (g ∘ mk) := isQuotientMap_mk.continuous_iff

end QuotientTopology

end CoordSetQuotient

end TopologicalSpace

namespace Sym

section ToCoordSetQuotient
variable {X : Type*} {n : ℕ}

/-- The symmetric-power factor map $q_n \colon \mathrm{Sym}^n(X) \to \widetilde{F}_n(X)$ obtained
by descending $\phi_n \colon X^n \to \widetilde{F}_n(X)$ along permutation-invariant coordinate
sets. -/
noncomputable def toCoordSetQuotient (s : Sym X n) : CoordSetQuotient X n :=
  CoordSetQuotient.mk (Sym.ofFn_surjective s).choose

/-- Definitional unfolding of `Sym.toCoordSetQuotient`. -/
lemma toCoordSetQuotient_def (s : Sym X n) :
    toCoordSetQuotient s = CoordSetQuotient.mk (Sym.ofFn_surjective s).choose := rfl

/-- Evaluating `Sym.toCoordSetQuotient` on `Sym.ofFn x` yields `CoordSetQuotient.mk x`. -/
@[simp, grind =] theorem toCoordSetQuotient_ofFn (x : Fin n → X) :
    toCoordSetQuotient (Sym.ofFn x) = CoordSetQuotient.mk x := by
  rw [toCoordSetQuotient_def, CoordSetQuotient.mk_eq_mk_iff]
  have hy := (Sym.ofFn_surjective (Sym.ofFn x)).choose_spec
  set y := (Sym.ofFn_surjective (Sym.ofFn x)).choose
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hy
  rw [← hσ]
  exact (σ.surjective.range_comp y).symm

/-- Factorization identity $q_n \circ \pi_n = \phi_n$ on ordered $n$-tuples. -/
theorem toCoordSetQuotient_comp_ofFn :
    (toCoordSetQuotient : Sym X n → CoordSetQuotient X n) ∘ Sym.ofFn = CoordSetQuotient.mk :=
  funext toCoordSetQuotient_ofFn

/-- For every set $X$ and $n \in \mathbb{N}$, `Sym.toCoordSetQuotient` is surjective. -/
theorem toCoordSetQuotient_surjective :
    Function.Surjective (toCoordSetQuotient : Sym X n → CoordSetQuotient X n) :=
  Function.Surjective.of_comp (g := Sym.ofFn)
    (toCoordSetQuotient_comp_ofFn ▸ CoordSetQuotient.mk_surjective)

end ToCoordSetQuotient

end Sym

namespace TopologicalSpace

section PositiveDegreeMaps
variable {X : Type*} {n : ℕ}

/-- For $1 \le n$, the coordinate-range map $r_n \colon X^n \to \mathrm{Exp}_n(X)$ sends an ordered
$n$-tuple $x \in (\mathrm{Fin}\,n \to X)$ to its nonempty finite range `Set.range x`. -/
def FiniteSubsets.ofFn (hn : 1 ≤ n) (x : Fin n → X) : FiniteSubsets X n :=
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  ⟨Set.range x, Set.finite_range x, Set.range_nonempty x,
    by rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans (by simp)⟩

/-- Definitional unfolding of `FiniteSubsets.ofFn`. -/
lemma FiniteSubsets.ofFn_def (hn : 1 ≤ n) (x : Fin n → X) :
    FiniteSubsets.ofFn hn x =
      ⟨Set.range x, Set.finite_range x, (FiniteSubsets.ofFn hn x).nonempty,
        (FiniteSubsets.ofFn hn x).ncard_le⟩ := rfl

/-- The underlying set of `FiniteSubsets.ofFn hn x` is `Set.range x`. -/
@[simp, grind =] lemma FiniteSubsets.coe_ofFn (hn : 1 ≤ n) (x : Fin n → X) :
    (FiniteSubsets.ofFn hn x : Set X) = Set.range x := rfl

/-- Membership in `FiniteSubsets.ofFn hn x` is equivalent to membership in `Set.range x`. -/
@[simp, grind =] lemma FiniteSubsets.mem_ofFn_iff {hn : 1 ≤ n} {x : Fin n → X} {a : X} :
    a ∈ FiniteSubsets.ofFn hn x ↔ a ∈ Set.range x := Iff.rfl

/-- Two ordered $n$-tuples have equal image under `FiniteSubsets.ofFn hn` iff their coordinate
ranges are equal. -/
theorem FiniteSubsets.ofFn_eq_ofFn_iff {hn : 1 ≤ n} {x y : Fin n → X} :
    FiniteSubsets.ofFn hn x = FiniteSubsets.ofFn hn y ↔ Set.range x = Set.range y :=
  FiniteSubsets.coe_inj.symm

/-- For $1 \le n$, `FiniteSubsets.ofFn hn` is surjective onto `FiniteSubsets X n`. -/
theorem FiniteSubsets.ofFn_surjective (hn : 1 ≤ n) :
    Function.Surjective (FiniteSubsets.ofFn (X := X) hn) := by
  intro A
  obtain ⟨r, a, ha_inj, ha_range⟩ := A.finite.fin_param
  have hr_card : (A : Set X).ncard = r := by
    rw [← ha_range, Set.ncard_range_of_injective ha_inj, Nat.card_fin]
  have hr1 : 1 ≤ r := hr_card ▸ A.one_le_ncard
  have hrn : r ≤ n := hr_card ▸ A.ncard_le
  let x : Fin n → X := fun i ↦ if hi : (i : ℕ) < r then a ⟨i, hi⟩ else a ⟨0, hr1⟩
  refine ⟨x, FiniteSubsets.coe_injective ?_⟩
  rw [FiniteSubsets.coe_ofFn, ← ha_range]
  ext z
  simp only [Set.mem_range]
  refine ⟨?_, fun ⟨j, hj⟩ ↦ ⟨⟨j.val, j.isLt.trans_le hrn⟩, by simp [x, j.isLt, hj]⟩⟩
  rintro ⟨i, rfl⟩
  by_cases hi : (i : ℕ) < r
  · exact ⟨⟨i, hi⟩, by simp [x, hi]⟩
  · exact ⟨⟨0, hr1⟩, by simp [x, hi]⟩

/-- For $1 \le n$, the Ganea comparison map
$\Phi_n \colon \widetilde{F}_n(X) \to \mathrm{Exp}_n(X)$ descended from `FiniteSubsets.ofFn hn`
along `CoordSetQuotient.mk`.

Unlike the exact-cardinality subspace embedding
`TopologicalSpace.ExactFiniteSubsets.toFiniteSubsets` ($\mathcal{F}_n(X) \hookrightarrow
\mathrm{Exp}_n(X)$), which is not surjective for $n \ge 2$ on nonempty $X$,
`CoordSetQuotient.ganeaMap` is bijective for every $X$ and $1 \le n$ and is Ganea's homeomorphism
over Hausdorff $X$. -/
def CoordSetQuotient.ganeaMap (hn : 1 ≤ n) (q : CoordSetQuotient X n) :
    FiniteSubsets X n :=
  Quotient.lift (FiniteSubsets.ofFn hn) (fun _ _ h ↦ FiniteSubsets.coe_injective h) q

/-- Definitional unfolding of `CoordSetQuotient.ganeaMap`. -/
lemma CoordSetQuotient.ganeaMap_def (hn : 1 ≤ n) (q : CoordSetQuotient X n) :
    CoordSetQuotient.ganeaMap hn q =
      Quotient.lift (FiniteSubsets.ofFn hn) (fun _ _ h ↦ FiniteSubsets.coe_injective h) q := rfl

/-- Evaluating `CoordSetQuotient.ganeaMap` on `CoordSetQuotient.mk x` yields
`FiniteSubsets.ofFn hn x`. -/
@[simp, grind =] lemma CoordSetQuotient.ganeaMap_mk (hn : 1 ≤ n) (x : Fin n → X) :
    CoordSetQuotient.ganeaMap hn (CoordSetQuotient.mk x) = FiniteSubsets.ofFn hn x := rfl

/-- Factorization identity $\Phi_n \circ \phi_n = r_n$. -/
theorem CoordSetQuotient.ganeaMap_comp_mk (hn : 1 ≤ n) :
    CoordSetQuotient.ganeaMap (X := X) hn ∘ CoordSetQuotient.mk = FiniteSubsets.ofFn hn :=
  rfl

/-- For every set $X$ and $1 \le n$, `CoordSetQuotient.ganeaMap hn` is bijective. -/
theorem CoordSetQuotient.ganeaMap_bijective (hn : 1 ≤ n) :
    Function.Bijective (CoordSetQuotient.ganeaMap (X := X) hn) := by
  refine ⟨fun q₁ q₂ h ↦ ?_, fun A ↦ ?_⟩
  · obtain ⟨x₁, rfl⟩ := CoordSetQuotient.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := CoordSetQuotient.mk_surjective q₂
    exact CoordSetQuotient.mk_eq_mk_iff.mpr ((FiniteSubsets.ofFn_eq_ofFn_iff (hn := hn)).mp h)
  · obtain ⟨x, rfl⟩ := FiniteSubsets.ofFn_surjective hn A
    exact ⟨CoordSetQuotient.mk x, rfl⟩

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `TopologicalSpace.CoordSetQuotient.ganeaMap`.
Mathematically distinct from `TopologicalSpace.ExactFiniteSubsets.toFiniteSubsets`, which
embeds exact-$n$-element subsets $\mathcal{F}_n(X) \hookrightarrow \mathrm{Exp}_n(X)$. -/
abbrev CoordSetQuotient.toFiniteSubsets (hn : 1 ≤ n) (q : CoordSetQuotient X n) :
    FiniteSubsets X n :=
  CoordSetQuotient.ganeaMap hn q

/-- Definitional unfolding of `CoordSetQuotient.toFiniteSubsets`. -/
lemma CoordSetQuotient.toFiniteSubsets_def (hn : 1 ≤ n) (q : CoordSetQuotient X n) :
    CoordSetQuotient.toFiniteSubsets hn q =
      Quotient.lift (FiniteSubsets.ofFn hn) (fun _ _ h ↦ FiniteSubsets.coe_injective h) q := rfl

/-- Evaluating `CoordSetQuotient.toFiniteSubsets` on `CoordSetQuotient.mk x` yields
`FiniteSubsets.ofFn hn x`. -/
lemma CoordSetQuotient.toFiniteSubsets_mk (hn : 1 ≤ n) (x : Fin n → X) :
    CoordSetQuotient.toFiniteSubsets hn (CoordSetQuotient.mk x) = FiniteSubsets.ofFn hn x := rfl

/-- Factorization identity $\Phi_n \circ \phi_n = r_n$ via the compatibility alias. -/
theorem CoordSetQuotient.toFiniteSubsets_comp_mk (hn : 1 ≤ n) :
    CoordSetQuotient.toFiniteSubsets (X := X) hn ∘ CoordSetQuotient.mk = FiniteSubsets.ofFn hn :=
  rfl

/-- For every set $X$ and $1 \le n$, `CoordSetQuotient.toFiniteSubsets hn` is bijective. -/
theorem CoordSetQuotient.toFiniteSubsets_bijective (hn : 1 ≤ n) :
    Function.Bijective (CoordSetQuotient.toFiniteSubsets (X := X) hn) :=
  CoordSetQuotient.ganeaMap_bijective hn

/-- Set-level bijection $\widetilde{F}_n(X) \simeq \mathrm{Exp}_n(X)$ for $1 \le n$. -/
noncomputable def CoordSetQuotient.equivFiniteSubsets (hn : 1 ≤ n) :
    CoordSetQuotient X n ≃ FiniteSubsets X n :=
  Equiv.ofBijective (CoordSetQuotient.ganeaMap hn)
    (CoordSetQuotient.ganeaMap_bijective hn)

/-- Definitional unfolding of the forward map of `CoordSetQuotient.equivFiniteSubsets`. -/
lemma CoordSetQuotient.equivFiniteSubsets_def (hn : 1 ≤ n) :
    (CoordSetQuotient.equivFiniteSubsets hn : CoordSetQuotient X n → FiniteSubsets X n) =
      CoordSetQuotient.ganeaMap hn := rfl

/-- Evaluating `CoordSetQuotient.equivFiniteSubsets hn` equals
`CoordSetQuotient.ganeaMap hn`. -/
@[simp, grind =]
lemma CoordSetQuotient.equivFiniteSubsets_apply (hn : 1 ≤ n) (q : CoordSetQuotient X n) :
    CoordSetQuotient.equivFiniteSubsets hn q = CoordSetQuotient.ganeaMap hn q := rfl

/-- Evaluating `CoordSetQuotient.equivFiniteSubsets hn` on `CoordSetQuotient.mk x` yields
`FiniteSubsets.ofFn hn x`. -/
lemma CoordSetQuotient.equivFiniteSubsets_mk (hn : 1 ≤ n) (x : Fin n → X) :
    CoordSetQuotient.equivFiniteSubsets hn (CoordSetQuotient.mk x) = FiniteSubsets.ofFn hn x := rfl

/-- The inverse of `CoordSetQuotient.equivFiniteSubsets hn` maps `FiniteSubsets.ofFn hn x` back
to `CoordSetQuotient.mk x`. -/
@[simp, grind =]
lemma CoordSetQuotient.equivFiniteSubsets_symm_ofFn (hn : 1 ≤ n) (x : Fin n → X) :
    (CoordSetQuotient.equivFiniteSubsets hn).symm (FiniteSubsets.ofFn hn x) =
      CoordSetQuotient.mk x :=
  (CoordSetQuotient.equivFiniteSubsets hn).injective (by simp)

end PositiveDegreeMaps

end TopologicalSpace

namespace Sym

section ToFiniteSubsets
variable {X : Type*} {n : ℕ}

/-- For $1 \le n$, the composite symmetric-power-to-hyperspace map
$\Psi_n = \Phi_n \circ q_n \colon \mathrm{Sym}^n(X) \to \mathrm{Exp}_n(X)$ sending an unordered
$n$-tuple to its underlying finite nonempty set of elements. -/
noncomputable def toFiniteSubsets (hn : 1 ≤ n) (s : Sym X n) : FiniteSubsets X n :=
  CoordSetQuotient.ganeaMap hn (Sym.toCoordSetQuotient s)

/-- Definitional unfolding of `Sym.toFiniteSubsets`. -/
lemma toFiniteSubsets_def (hn : 1 ≤ n) (s : Sym X n) :
    toFiniteSubsets hn s = CoordSetQuotient.ganeaMap hn (Sym.toCoordSetQuotient s) := rfl

/-- Evaluating `Sym.toFiniteSubsets hn` on `Sym.ofFn x` yields `FiniteSubsets.ofFn hn x`. -/
@[simp, grind =] lemma toFiniteSubsets_ofFn (hn : 1 ≤ n) (x : Fin n → X) :
    toFiniteSubsets hn (Sym.ofFn x) = FiniteSubsets.ofFn hn x := by simp [toFiniteSubsets_def]

/-- Factorization identity $\Psi_n \circ \pi_n = r_n$. -/
theorem toFiniteSubsets_comp_ofFn (hn : 1 ≤ n) :
    toFiniteSubsets (X := X) hn ∘ Sym.ofFn = FiniteSubsets.ofFn hn :=
  funext (toFiniteSubsets_ofFn hn)

/-- The underlying set of `Sym.toFiniteSubsets hn s` is `{a : X | a ∈ s}`. -/
@[simp, grind =] lemma coe_toFiniteSubsets (hn : 1 ≤ n) (s : Sym X n) :
    (toFiniteSubsets hn s : Set X) = {a : X | a ∈ s} := by
  obtain ⟨x, rfl⟩ := Sym.ofFn_surjective s; ext a; simp

/-- Membership in `Sym.toFiniteSubsets hn s` coincides with membership in `s`. -/
@[simp, grind =] lemma mem_toFiniteSubsets_iff {hn : 1 ≤ n} {s : Sym X n} {a : X} :
    a ∈ toFiniteSubsets hn s ↔ a ∈ s := by
  change a ∈ (toFiniteSubsets hn s : Set X) ↔ a ∈ s; simp

/-- For every set $X$ and $1 \le n$, `Sym.toFiniteSubsets hn` is surjective. -/
theorem toFiniteSubsets_surjective (hn : 1 ≤ n) :
    Function.Surjective (toFiniteSubsets (X := X) hn) :=
  (CoordSetQuotient.toFiniteSubsets_bijective hn).2.comp toCoordSetQuotient_surjective

end ToFiniteSubsets

end Sym

/-! ### Part 2: Ganea's Homeomorphism, Quotient Presentations, and Global Invariants -/

section UnconditionalContinuity
variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- For every topological space $X$ and $n \in \mathbb{N}$, the factor map
$q_n \colon \mathrm{Sym}^n(X) \to \widetilde{F}_n(X)$ is a topological quotient map. -/
theorem Sym.isQuotientMap_toCoordSetQuotient :
    Topology.IsQuotientMap (Sym.toCoordSetQuotient : Sym X n → CoordSetQuotient X n) := by
  refine ⟨⟨TopologicalSpace.ext_iff.mpr fun W ↦ ?_⟩, Sym.toCoordSetQuotient_surjective⟩
  rw [isOpen_coinduced, ← CoordSetQuotient.isQuotientMap_mk.isCoinducing.isOpen_preimage,
    ← Sym.toCoordSetQuotient_comp_ofFn, Set.preimage_comp,
    Sym.isQuotientMap_ofFn.isCoinducing.isOpen_preimage]

/-- For every topological space $X$ and $n \in \mathbb{N}$, `Sym.toCoordSetQuotient` is
continuous. -/
@[continuity, fun_prop]
theorem Sym.continuous_toCoordSetQuotient :
    Continuous (Sym.toCoordSetQuotient : Sym X n → CoordSetQuotient X n) :=
  Sym.isQuotientMap_toCoordSetQuotient.continuous

/-- For every topological space $X$ and $1 \le n$, the coordinate-range map
$r_n \colon X^n \to \mathrm{Exp}_n(X)$ is continuous. -/
@[continuity, fun_prop]
theorem TopologicalSpace.FiniteSubsets.continuous_ofFn (hn : 1 ≤ n) :
    Continuous (FiniteSubsets.ofFn (X := X) hn) := by
  rw [(FiniteSubsets.isTopologicalBasis_vietorisBasis (X := X) hn).continuous_iff]
  rintro _ ⟨k, -, -, U, hU, rfl⟩
  have hpre : FiniteSubsets.ofFn (X := X) hn ⁻¹' FiniteSubsets.vietorisBasic U =
      (⋂ i : Fin n, (fun x : Fin n → X ↦ x i) ⁻¹' (⋃ j, U j)) ∩
        ⋂ j : Fin k, ⋃ i : Fin n, (fun x : Fin n → X ↦ x i) ⁻¹' U j := by
    ext x
    simp only [Set.mem_preimage, FiniteSubsets.mem_vietorisBasic_iff, FiniteSubsets.coe_ofFn,
      Set.range_subset_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_range, exists_exists_eq_and,
      Set.mem_iInter, Set.mem_iUnion]
  rw [hpre]
  exact (isOpen_iInter_of_finite fun i ↦ (isOpen_iUnion hU).preimage (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun j ↦ isOpen_iUnion fun i ↦ (hU j).preimage (continuous_apply i))

/-- For every topological space $X$ and $1 \le n$, the Ganea comparison map
$\Phi_n \colon \widetilde{F}_n(X) \to \mathrm{Exp}_n(X)$ is continuous. -/
@[continuity, fun_prop]
theorem TopologicalSpace.CoordSetQuotient.continuous_ganeaMap (hn : 1 ≤ n) :
    Continuous (CoordSetQuotient.ganeaMap (X := X) hn) :=
  CoordSetQuotient.continuous_iff_comp_mk.mpr (FiniteSubsets.continuous_ofFn hn)

/-- Compatibility alias for `TopologicalSpace.CoordSetQuotient.continuous_ganeaMap`. -/
theorem TopologicalSpace.CoordSetQuotient.continuous_toFiniteSubsets (hn : 1 ≤ n) :
    Continuous (CoordSetQuotient.toFiniteSubsets (X := X) hn) :=
  CoordSetQuotient.continuous_ganeaMap hn

/-- For every topological space $X$ and $1 \le n$, the composite map
$\Psi_n \colon \mathrm{Sym}^n(X) \to \mathrm{Exp}_n(X)$ is continuous. -/
@[continuity, fun_prop]
theorem Sym.continuous_toFiniteSubsets (hn : 1 ≤ n) :
    Continuous (Sym.toFiniteSubsets (X := X) hn) :=
  (CoordSetQuotient.continuous_ganeaMap hn).comp Sym.continuous_toCoordSetQuotient

end UnconditionalContinuity

namespace TopologicalSpace

section GaneaHomeomorphism
variable {X : Type*} [TopologicalSpace X] {n : ℕ}

private lemma exists_univ_pi_subset_of_isOpen {Ω : Set (Fin n → X)} (hΩ : IsOpen Ω)
    {f : Fin n → X} (hf : f ∈ Ω) :
    ∃ V : Fin n → Set X, (∀ i, IsOpen (V i) ∧ f i ∈ V i) ∧ Set.pi Set.univ V ⊆ Ω := by
  classical
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.mp hΩ f hf
  refine ⟨fun i ↦ if i ∈ I then u i else Set.univ, fun i ↦ ?_, fun g hg ↦ hI fun i hi ↦ ?_⟩
  · by_cases hi : i ∈ I
    · simp [hi, (hu i hi).1, (hu i hi).2]
    · simp [hi, isOpen_univ]
  · have hi' : i ∈ I := Finset.mem_coe.mp hi
    have hgi : g i ∈ if i ∈ I then u i else Set.univ := hg i (Set.mem_univ i)
    simpa [hi'] using hgi

/-- **Ganea's openness theorem**: over a Hausdorff space $X$, for every $1 \le n$, the Ganea
comparison map $\Phi_n \colon \widetilde{F}_n(X) \to \mathrm{Exp}_n(X)$ is an open map. -/
theorem CoordSetQuotient.isOpenMap_ganeaMap [T2Space X] (hn : 1 ≤ n) :
    IsOpenMap (CoordSetQuotient.ganeaMap (X := X) hn) := by
  intro W hW
  let Ω : Set (Fin n → X) := CoordSetQuotient.mk ⁻¹' W
  have hΩ_open : IsOpen Ω := hW.preimage CoordSetQuotient.continuous_mk
  rw [isOpen_iff_forall_mem_open]
  rintro A ⟨q, hqW, rfl⟩
  obtain ⟨x₀, rfl⟩ := CoordSetQuotient.mk_surjective q
  obtain ⟨r, a, ha_inj, ha_range⟩ := (FiniteSubsets.ofFn hn x₀).finite.fin_param
  obtain ⟨D₀, hD₀, hdisj₀⟩ := (Set.finite_range a).t2_separation
  let D : Fin r → Set X := fun j ↦ D₀ (a j)
  have hD_mem : ∀ j, a j ∈ D j ∧ IsOpen (D j) := fun j ↦ hD₀ (a j)
  have hD_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (D j₁) (D j₂) := fun j₁ j₂ hne ↦
    hdisj₀ (Set.mem_range_self j₁) (Set.mem_range_self j₂) (ha_inj.ne hne)
  let S := {ρ : Fin n → Fin r // Function.Surjective ρ}
  have h_sat : ∀ ρ : S, a ∘ ρ.val ∈ Ω := fun ρ ↦ by
    change CoordSetQuotient.mk (a ∘ ρ.val) ∈ W
    have h_rng : Set.range (a ∘ ρ.val) = Set.range x₀ := by
      rw [ρ.property.range_comp a, ha_range, FiniteSubsets.coe_ofFn]
    rwa [CoordSetQuotient.mk_eq_mk_iff.mpr h_rng]
  choose V hV_mem hV_sub using fun ρ : S ↦ exists_univ_pi_subset_of_isOpen hΩ_open (h_sat ρ)
  let U : Fin r → Set X := fun j ↦ D j ∩ ⋂ (ρ : S) (i : Fin n) (_ : ρ.val i = j), V ρ i
  have hU_open : ∀ j, IsOpen (U j) := fun j ↦
    (hD_mem j).2.inter
      (isOpen_iInter_of_finite fun ρ ↦
        isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦ (hV_mem ρ i).1)
  have haU : ∀ j, a j ∈ U j := fun j ↦
    ⟨(hD_mem j).1,
      Set.mem_iInter.mpr fun ρ ↦
        Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun hij ↦ hij ▸ (hV_mem ρ i).2⟩
  refine ⟨FiniteSubsets.vietorisBasic (n := n) U, ?_, FiniteSubsets.isOpen_vietorisBasic hU_open,
    ?_⟩
  · intro B hB
    obtain ⟨y, rfl⟩ := FiniteSubsets.ofFn_surjective hn B
    rw [FiniteSubsets.mem_vietorisBasic_iff, FiniteSubsets.coe_ofFn] at hB
    have hy_ex : ∀ i : Fin n, ∃ j : Fin r, y i ∈ U j := fun i ↦
      Set.mem_iUnion.mp (hB.1 (Set.mem_range_self i))
    choose ρ₀ hρ₀ using hy_ex
    have hρ₀_surj : Function.Surjective ρ₀ := fun j ↦ by
      obtain ⟨z, ⟨i, rfl⟩, hyUj⟩ := hB.2 j
      refine ⟨i, ?_⟩
      by_contra hne
      exact Set.disjoint_left.mp (hD_disj (ρ₀ i) j hne) (hρ₀ i).1 hyUj.1
    let ρ : S := ⟨ρ₀, hρ₀_surj⟩
    have hy_pi : y ∈ Set.pi Set.univ (V ρ) := fun i _ ↦
      Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp (hρ₀ i).2 ρ) i) rfl
    exact ⟨CoordSetQuotient.mk y, hV_sub ρ hy_pi, rfl⟩
  · rw [FiniteSubsets.mem_vietorisBasic_iff, CoordSetQuotient.ganeaMap_mk]
    refine ⟨?_, fun j ↦ ⟨a j, ha_range ▸ Set.mem_range_self j, haU j⟩⟩
    rw [← ha_range, Set.range_subset_iff]
    exact fun j ↦ Set.mem_iUnion_of_mem j (haU j)

/-- Compatibility alias for `TopologicalSpace.CoordSetQuotient.isOpenMap_ganeaMap`. -/
theorem CoordSetQuotient.isOpenMap_toFiniteSubsets [T2Space X] (hn : 1 ≤ n) :
    IsOpenMap (CoordSetQuotient.toFiniteSubsets (X := X) hn) :=
  CoordSetQuotient.isOpenMap_ganeaMap hn

/-- **Ganea's homeomorphism**: over a Hausdorff space $X$, for every $1 \le n$, $\Phi_n$ is a
homeomorphism $\widetilde{F}_n(X) \simeq_t \mathrm{Exp}_n(X)$ between the coordinate-set quotient
and the Vietoris finite subset hyperspace. -/
noncomputable def CoordSetQuotient.ganeaHomeomorph [T2Space X] (hn : 1 ≤ n) :
    CoordSetQuotient X n ≃ₜ FiniteSubsets X n :=
  Equiv.toHomeomorphOfContinuousOpen
    (CoordSetQuotient.equivFiniteSubsets hn)
    (CoordSetQuotient.continuous_ganeaMap hn)
    (CoordSetQuotient.isOpenMap_ganeaMap hn)

/-- Definitional unfolding of the forward map of `CoordSetQuotient.ganeaHomeomorph`. -/
lemma CoordSetQuotient.ganeaHomeomorph_def [T2Space X] (hn : 1 ≤ n) :
    (CoordSetQuotient.ganeaHomeomorph hn : CoordSetQuotient X n → FiniteSubsets X n) =
      CoordSetQuotient.ganeaMap hn := rfl

/-- Evaluating `CoordSetQuotient.ganeaHomeomorph hn` equals
`CoordSetQuotient.ganeaMap hn`. -/
@[simp, grind =]
lemma CoordSetQuotient.ganeaHomeomorph_apply [T2Space X] (hn : 1 ≤ n) (q : CoordSetQuotient X n) :
    CoordSetQuotient.ganeaHomeomorph hn q = CoordSetQuotient.ganeaMap hn q := rfl

/-- Evaluating `CoordSetQuotient.ganeaHomeomorph hn` on `CoordSetQuotient.mk x` yields
`FiniteSubsets.ofFn hn x`. -/
lemma CoordSetQuotient.ganeaHomeomorph_mk [T2Space X] (hn : 1 ≤ n) (x : Fin n → X) :
    CoordSetQuotient.ganeaHomeomorph hn (CoordSetQuotient.mk x) = FiniteSubsets.ofFn hn x := rfl

/-- The inverse of `CoordSetQuotient.ganeaHomeomorph hn` maps `FiniteSubsets.ofFn hn x` back
to `CoordSetQuotient.mk x`. -/
@[simp, grind =]
lemma CoordSetQuotient.ganeaHomeomorph_symm_ofFn [T2Space X] (hn : 1 ≤ n) (x : Fin n → X) :
    (CoordSetQuotient.ganeaHomeomorph hn).symm (FiniteSubsets.ofFn hn x) =
      CoordSetQuotient.mk x :=
  (CoordSetQuotient.ganeaHomeomorph hn).injective (by simp)

/-- The underlying equivalence of `CoordSetQuotient.ganeaHomeomorph hn` is
`CoordSetQuotient.equivFiniteSubsets hn`. -/
@[simp, grind =]
lemma CoordSetQuotient.toEquiv_ganeaHomeomorph [T2Space X] (hn : 1 ≤ n) :
    (CoordSetQuotient.ganeaHomeomorph (X := X) hn).toEquiv =
      CoordSetQuotient.equivFiniteSubsets hn := rfl

/-- Over a Hausdorff space $X$, for every $1 \le n$, the coordinate-range map
$r_n \colon X^n \to \mathrm{Exp}_n(X)$ is a surjective topological quotient map. -/
theorem FiniteSubsets.isQuotientMap_ofFn [T2Space X] (hn : 1 ≤ n) :
    Topology.IsQuotientMap (FiniteSubsets.ofFn (X := X) hn) :=
  (CoordSetQuotient.ganeaHomeomorph (X := X) hn).isQuotientMap.comp
    CoordSetQuotient.isQuotientMap_mk

end GaneaHomeomorphism

end TopologicalSpace

namespace Sym

/-- Over a Hausdorff space $X$, for every $1 \le n$, the symmetric-power-to-hyperspace map
$\Psi_n \colon \mathrm{Sym}^n(X) \to \mathrm{Exp}_n(X)$ is a surjective topological quotient map. -/
theorem isQuotientMap_toFiniteSubsets {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (hn : 1 ≤ n) :
    Topology.IsQuotientMap (Sym.toFiniteSubsets (X := X) hn) :=
  (CoordSetQuotient.ganeaHomeomorph (X := X) hn).isQuotientMap.comp
    Sym.isQuotientMap_toCoordSetQuotient

end Sym

namespace TopologicalSpace

/-! ### Global Topological and Polishness Invariants of `FiniteSubsets X n` -/

namespace FiniteSubsets

section GlobalInvariants
variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- Compactness lifts from $X$ to `FiniteSubsets X n` for every $n \in \mathbb{N}$. -/
instance instCompactSpace [CompactSpace X] : CompactSpace (FiniteSubsets X n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · infer_instance
  · exact (ofFn_surjective hn).compactSpace (continuous_ofFn hn)

/-- For $1 \le n$, `FiniteSubsets X n` is compact if and only if $X$ is compact. -/
theorem compactSpace_iff (hn : 1 ≤ n) : CompactSpace (FiniteSubsets X n) ↔ CompactSpace X := by
  refine ⟨fun _ ↦ ⟨?_⟩, fun _ ↦ inferInstance⟩
  have hU := Compacts.isCompact_biUnion_coe_of_isCompact
    (isCompact_range (continuous_toCompacts (X := X) (n := n)))
  have heq : (⋃ K ∈ Set.range (toCompacts (X := X) (n := n)), (K : Set X)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨(singleton hn x).toCompacts, ⟨singleton hn x, rfl⟩, rfl⟩
  rwa [heq] at hU

/-- Preconnectedness lifts from $X$ to `FiniteSubsets X n` for every $n \in \mathbb{N}$. -/
instance instPreconnectedSpace [PreconnectedSpace X] : PreconnectedSpace (FiniteSubsets X n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · infer_instance
  · refine ⟨?_⟩
    rw [← Set.range_eq_univ.mpr (ofFn_surjective (X := X) hn)]
    exact isPreconnected_range (continuous_ofFn hn)

/-- For $1 \le n$, `FiniteSubsets X n` is preconnected if and only if $X$ is preconnected. -/
theorem preconnectedSpace_iff (hn : 1 ≤ n) :
    PreconnectedSpace (FiniteSubsets X n) ↔ PreconnectedSpace X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  rw [preconnectedSpace_iff_clopen] at h ⊢
  intro S hS
  by_contra! hne
  obtain ⟨u, huS⟩ := hne.1
  obtain ⟨v, hvS⟩ : Sᶜ.Nonempty := Set.nonempty_compl.mpr hne.2
  let U₁ : Set (FiniteSubsets X n) := vietorisBasic (n := n) ![S]
  let U₂ : Set (FiniteSubsets X n) := vietorisBasic (n := n) ![Set.univ, Sᶜ]
  have hU₁_open : IsOpen U₁ := isOpen_vietorisBasic (Fin.forall_fin_one.mpr hS.isOpen)
  have hU₂_open : IsOpen U₂ :=
    isOpen_vietorisBasic (Fin.forall_fin_two.mpr ⟨isOpen_univ, hS.compl.isOpen⟩)
  have hmem₁ : ∀ A : FiniteSubsets X n, A ∈ U₁ ↔ (A : Set X) ⊆ S := fun A ↦ by
    rw [mem_vietorisBasic_iff, Fin.forall_fin_one]
    simp only [Matrix.cons_val_zero]
    refine ⟨fun hA x hx ↦ ?_, fun hA ↦ ⟨fun x hx ↦ Set.mem_iUnion.mpr ⟨0, hA hx⟩, ?_⟩⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hA.1 hx)
      rcases Fin.eq_zero i with rfl
      exact hi
    · obtain ⟨x, hx⟩ := A.nonempty
      exact ⟨x, hx, hA hx⟩
  have hmem₂ : ∀ A : FiniteSubsets X n, A ∈ U₂ ↔ ((A : Set X) ∩ Sᶜ).Nonempty := fun A ↦ by
    rw [mem_vietorisBasic_iff, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨fun hA ↦ hA.2.2, fun hA ↦ ⟨fun _ _ ↦ Set.mem_iUnion.mpr ⟨0, trivial⟩,
      by simpa using A.nonempty, hA⟩⟩
  have hU₁_compl : U₁ᶜ = U₂ := by
    ext A; simp [hmem₁, hmem₂, Set.not_subset, Set.Nonempty]
  have hU₁_clopen : IsClopen U₁ := ⟨isOpen_compl_iff.mp (hU₁_compl.symm ▸ hU₂_open), hU₁_open⟩
  rcases h U₁ hU₁_clopen with h_emp | h_univ
  · have hu_mem : singleton hn u ∈ U₁ := (hmem₁ _).mpr (Set.singleton_subset_iff.mpr huS)
    exact Set.notMem_empty _ (h_emp ▸ hu_mem)
  · have hv_mem : singleton hn v ∈ U₁ := h_univ ▸ Set.mem_univ _
    exact hvS ((hmem₁ _).mp hv_mem rfl)

/-- Connectedness lifts from $X$ to `FiniteSubsets X n` whenever $n \neq 0$. -/
instance instConnectedSpace [NeZero n] [ConnectedSpace X] :
    ConnectedSpace (FiniteSubsets X n) where
  toNonempty := inferInstance

/-- For $1 \le n$, `FiniteSubsets X n` is connected if and only if $X$ is connected. -/
theorem connectedSpace_iff (hn : 1 ≤ n) :
    ConnectedSpace (FiniteSubsets X n) ↔ ConnectedSpace X := by
  rw [_root_.connectedSpace_iff, _root_.connectedSpace_iff, preconnectedSpace_iff hn]
  exact and_congr_right' ⟨fun ⟨A⟩ ↦ ⟨A.nonempty.some⟩, fun ⟨x⟩ ↦ ⟨singleton hn x⟩⟩

/-- For $1 \le n$, path-connectedness lifts from $X$ to `FiniteSubsets X n`. -/
theorem pathConnectedSpace_of_pos (hn : 1 ≤ n) [PathConnectedSpace X] :
    PathConnectedSpace (FiniteSubsets X n) :=
  (ofFn_surjective hn).pathConnectedSpace (continuous_ofFn hn)

/-- Path-connectedness lifts from $X$ to `FiniteSubsets X n` whenever $n \neq 0$. -/
instance instPathConnectedSpace [NeZero n] [PathConnectedSpace X] :
    PathConnectedSpace (FiniteSubsets X n) :=
  pathConnectedSpace_of_pos (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))

/-- Separability lifts from $X$ to `FiniteSubsets X n` for every $n \in \mathbb{N}$. -/
instance instSeparableSpace [SeparableSpace X] : SeparableSpace (FiniteSubsets X n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · infer_instance
  · exact (ofFn_surjective hn).denseRange.separableSpace (continuous_ofFn hn)

/-- For $1 \le n$, `FiniteSubsets X n` is separable if and only if $X$ is separable. -/
theorem separableSpace_iff (hn : 1 ≤ n) :
    SeparableSpace (FiniteSubsets X n) ↔ SeparableSpace X := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨S, hS_cnt, hS_dense⟩ := exists_countable_dense (FiniteSubsets X n)
  refine ⟨⟨⋃ A ∈ S, (A : Set X), hS_cnt.biUnion fun A _ ↦ A.finite.countable,
    dense_iff_inter_open.mpr fun U hU ⟨x, hxU⟩ ↦ ?_⟩⟩
  let W : Set (FiniteSubsets X n) := vietorisBasic (n := n) ![Set.univ, U]
  have hW_open : IsOpen W := isOpen_vietorisBasic (Fin.forall_fin_two.mpr ⟨isOpen_univ, hU⟩)
  have hxW : singleton hn x ∈ W := by
    rw [mem_vietorisBasic_iff]
    refine ⟨fun _ _ ↦ Set.mem_iUnion.mpr ⟨0, trivial⟩,
      Fin.forall_fin_two.mpr ⟨⟨x, rfl, trivial⟩, ⟨x, rfl, hxU⟩⟩⟩
  obtain ⟨A, hAW, hAS⟩ := hS_dense.inter_open_nonempty W hW_open ⟨singleton hn x, hxW⟩
  obtain ⟨y, hyA, hyU⟩ := (mem_vietorisBasic_iff.mp hAW).2 1
  exact ⟨y, hyU, Set.mem_biUnion hAS hyA⟩

/-- Polishness lifts from $X$ to `FiniteSubsets X n` for every $n \in \mathbb{N}$. -/
instance instPolishSpace [PolishSpace X] : PolishSpace (FiniteSubsets X n) :=
  (isClosedEmbedding_toNonemptyCompacts (X := X) (n := n)).polishSpace

/-- For $1 \le n$, `FiniteSubsets X n` is a Polish space if and only if $X$ is a Polish space. -/
theorem polishSpace_iff (hn : 1 ≤ n) :
    PolishSpace (FiniteSubsets X n) ↔ PolishSpace X :=
  ⟨fun _ ↦
    have : T2Space X := (t2Space_iff hn).mp inferInstance
    (isClosedEmbedding_singleton hn).polishSpace,
    fun _ ↦ inferInstance⟩

end GlobalInvariants

end FiniteSubsets

end TopologicalSpace

/-! ### Part 3: Low-Degree Identifications ($n = 2$) and Multiplicity Collapse ($n \ge 3$) -/

section DegreeTwoAndHigher

/-- For every set $X$ (without any topology or separation axiom), the degree-$2$ factor map
$q_2 \colon \mathrm{Sym}^2(X) \to \widetilde{F}_2(X)$ is bijective. -/
theorem Sym.toCoordSetQuotient_two_bijective (X : Type*) :
    Function.Bijective (Sym.toCoordSetQuotient : Sym X 2 → CoordSetQuotient X 2) := by
  refine ⟨?_, Sym.toCoordSetQuotient_surjective⟩
  intro s₁ s₂ h
  obtain ⟨x, rfl⟩ := Sym.ofFn_surjective s₁
  obtain ⟨y, rfl⟩ := Sym.ofFn_surjective s₂
  rw [Sym.toCoordSetQuotient_ofFn, Sym.toCoordSetQuotient_ofFn,
    CoordSetQuotient.mk_eq_mk_iff] at h
  have hpair : ∀ f : Fin 2 → X, Set.range f = {f 0, f 1} := fun f ↦ by
    ext z; simp [Fin.exists_fin_two, eq_comm]
  rw [hpair x, hpair y] at h
  have hy0 : y 0 = x 0 ∨ y 0 = x 1 := by simpa using (Set.ext_iff.mp h (y 0)).mpr (Or.inl rfl)
  have hy1 : y 1 = x 0 ∨ y 1 = x 1 := by simpa using (Set.ext_iff.mp h (y 1)).mpr (Or.inr rfl)
  have hx0 : x 0 = y 0 ∨ x 0 = y 1 := by simpa using (Set.ext_iff.mp h (x 0)).mp (Or.inl rfl)
  have hx1 : x 1 = y 0 ∨ x 1 = y 1 := by simpa using (Set.ext_iff.mp h (x 1)).mp (Or.inr rfl)
  rcases hy0 with hy0 | hy0 <;> rcases hy1 with hy1 | hy1
  · have hx1_eq : x 1 = x 0 := by simp_all
    exact congrArg Sym.ofFn (funext (Fin.forall_fin_two.mpr ⟨hy0.symm, by simp [hy1, hx1_eq]⟩))
  · exact congrArg Sym.ofFn (funext (Fin.forall_fin_two.mpr ⟨hy0.symm, hy1.symm⟩))
  · rw [← Sym.ofFn_comp_perm (Equiv.swap (0 : Fin 2) 1) x]
    exact congrArg Sym.ofFn (funext (Fin.forall_fin_two.mpr ⟨by simp [hy0], by simp [hy1]⟩))
  · have hx0_eq : x 0 = x 1 := by simp_all
    exact congrArg Sym.ofFn (funext (Fin.forall_fin_two.mpr ⟨by simp [hy0, hx0_eq], hy1.symm⟩))

/-- For every topological space $X$ (without any separation axiom), the factor map $q_2$ upgrades to
a homeomorphism $\mathrm{Sym}^2(X) \simeq_t \widetilde{F}_2(X)$. -/
noncomputable def Sym.homeomorphCoordSetQuotientTwo (X : Type*) [TopologicalSpace X] :
    Sym X 2 ≃ₜ CoordSetQuotient X 2 :=
  let e := Equiv.ofBijective (Sym.toCoordSetQuotient : Sym X 2 → CoordSetQuotient X 2)
    (Sym.toCoordSetQuotient_two_bijective X)
  { toEquiv := e
    continuous_toFun := Sym.continuous_toCoordSetQuotient
    continuous_invFun := by
      change Continuous ⇑e.symm
      rw [Sym.isQuotientMap_toCoordSetQuotient.continuous_iff]
      have hcomp : ⇑e.symm ∘ Sym.toCoordSetQuotient = id := funext e.left_inv
      rw [hcomp]
      exact continuous_id }

/-- Definitional unfolding of the forward map of `Sym.homeomorphCoordSetQuotientTwo`. -/
lemma Sym.homeomorphCoordSetQuotientTwo_def (X : Type*) [TopologicalSpace X] :
    (Sym.homeomorphCoordSetQuotientTwo X : Sym X 2 → CoordSetQuotient X 2) =
      Sym.toCoordSetQuotient := rfl

/-- Evaluating `Sym.homeomorphCoordSetQuotientTwo X` equals `Sym.toCoordSetQuotient`. -/
@[simp, grind =]
lemma Sym.homeomorphCoordSetQuotientTwo_apply {X : Type*} [TopologicalSpace X] (s : Sym X 2) :
    Sym.homeomorphCoordSetQuotientTwo X s = Sym.toCoordSetQuotient s := rfl

/-- Evaluating `Sym.homeomorphCoordSetQuotientTwo X` on `Sym.ofFn x` yields
`CoordSetQuotient.mk x`. -/
lemma Sym.homeomorphCoordSetQuotientTwo_ofFn {X : Type*} [TopologicalSpace X] (x : Fin 2 → X) :
    Sym.homeomorphCoordSetQuotientTwo X (Sym.ofFn x) = CoordSetQuotient.mk x :=
  Sym.toCoordSetQuotient_ofFn x

/-- Over a Hausdorff space $X$, $\Psi_2 \colon \mathrm{Sym}^2(X) \simeq_t \mathrm{Exp}_2(X)$ is a
homeomorphism. -/
noncomputable def Sym.homeomorphFiniteSubsetsTwo (X : Type*) [TopologicalSpace X] [T2Space X] :
    Sym X 2 ≃ₜ FiniteSubsets X 2 :=
  (Sym.homeomorphCoordSetQuotientTwo X).trans
    (CoordSetQuotient.ganeaHomeomorph (X := X) (by decide : 1 ≤ 2))

/-- Definitional unfolding of the forward map of `Sym.homeomorphFiniteSubsetsTwo`. -/
lemma Sym.homeomorphFiniteSubsetsTwo_def (X : Type*) [TopologicalSpace X] [T2Space X] :
    (Sym.homeomorphFiniteSubsetsTwo X : Sym X 2 → FiniteSubsets X 2) =
      Sym.toFiniteSubsets (by decide : 1 ≤ 2) := rfl

/-- Evaluating `Sym.homeomorphFiniteSubsetsTwo X` equals `Sym.toFiniteSubsets`. -/
@[simp, grind =]
lemma Sym.homeomorphFiniteSubsetsTwo_apply {X : Type*} [TopologicalSpace X] [T2Space X]
    (s : Sym X 2) :
    Sym.homeomorphFiniteSubsetsTwo X s = Sym.toFiniteSubsets (by decide : 1 ≤ 2) s := rfl

/-- Evaluating `Sym.homeomorphFiniteSubsetsTwo X` on `Sym.ofFn x` yields
`FiniteSubsets.ofFn _ x`. -/
lemma Sym.homeomorphFiniteSubsetsTwo_ofFn {X : Type*} [TopologicalSpace X] [T2Space X]
    (x : Fin 2 → X) :
    Sym.homeomorphFiniteSubsetsTwo X (Sym.ofFn x) =
      FiniteSubsets.ofFn (by decide : 1 ≤ 2) x :=
  Sym.toFiniteSubsets_ofFn (by decide : 1 ≤ 2) x

/-- Over a Hausdorff space $X$, the symmetric square $\mathrm{Sym}_2(X)$ (`Sym2 X`) is canonically
homeomorphic to $\mathrm{Exp}_2(X)$ (`FiniteSubsets X 2`) via $s(a, b) \mapsto \{a, b\}$. -/
noncomputable def Sym2.homeomorphFiniteSubsetsTwo (X : Type*) [TopologicalSpace X] [T2Space X] :
    Sym2 X ≃ₜ FiniteSubsets X 2 :=
  (PaperLib.Sym2.equivSymHomeomorph X).trans (Sym.homeomorphFiniteSubsetsTwo X)

/-- Definitional unfolding of the forward map of `Sym2.homeomorphFiniteSubsetsTwo`. -/
lemma Sym2.homeomorphFiniteSubsetsTwo_def (X : Type*) [TopologicalSpace X] [T2Space X] :
    (Sym2.homeomorphFiniteSubsetsTwo X : Sym2 X → FiniteSubsets X 2) =
      Sym.toFiniteSubsets (by decide : 1 ≤ 2) ∘ PaperLib.Sym2.equivSymHomeomorph X := rfl

/-- Evaluating `Sym2.homeomorphFiniteSubsetsTwo X` equals `Sym.toFiniteSubsets` composed with
`PaperLib.Sym2.equivSymHomeomorph X`. -/
lemma Sym2.homeomorphFiniteSubsetsTwo_apply {X : Type*} [TopologicalSpace X] [T2Space X]
    (p : Sym2 X) :
    Sym2.homeomorphFiniteSubsetsTwo X p =
      Sym.toFiniteSubsets (by decide : 1 ≤ 2) (PaperLib.Sym2.equivSymHomeomorph X p) := rfl

/-- The underlying set of `Sym2.homeomorphFiniteSubsetsTwo X s(a, b)` is `{a, b}`. -/
@[simp, grind =]
theorem Sym2.coe_homeomorphFiniteSubsetsTwo_mk {X : Type*} [TopologicalSpace X] [T2Space X]
    (a b : X) :
    (Sym2.homeomorphFiniteSubsetsTwo X s(a, b) : Set X) = {a, b} := by
  rw [Sym2.homeomorphFiniteSubsetsTwo_apply, Sym.coe_toFiniteSubsets]
  ext z
  simp [eq_comm]

/-- For every integer $n \ge 3$ and every nontrivial carrier $X$, the factor map
$q_n \colon \mathrm{Sym}^n(X) \to \widetilde{F}_n(X)$ is not injective because distinct
multiplicities of a two-point set collapse to the same coordinate set. -/
theorem Sym.not_injective_toCoordSetQuotient {X : Type*} [Nontrivial X] {n : ℕ} (hn : 3 ≤ n) :
    ¬ Function.Injective (Sym.toCoordSetQuotient : Sym X n → CoordSetQuotient X n) := by
  intro hinj
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  let x : Fin n → X := fun i ↦ if (i : ℕ) = 0 then a else b
  let y : Fin n → X := fun i ↦ if (i : ℕ) ≤ 1 then a else b
  have hx_rng : Set.range x = {a, b} := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨i, rfl⟩; by_cases hi : (i : ℕ) = 0 <;> simp [x, hi]
    · rcases h with rfl | rfl
      · exact ⟨⟨0, by omega⟩, by simp [x]⟩
      · exact ⟨⟨2, by omega⟩, by simp [x]⟩
  have hy_rng : Set.range y = {a, b} := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨i, rfl⟩; by_cases hi : (i : ℕ) ≤ 1 <;> simp [y, hi]
    · rcases h with rfl | rfl
      · exact ⟨⟨0, by omega⟩, by simp [y]⟩
      · exact ⟨⟨2, by omega⟩, by simp [y]⟩
  have hq : Sym.toCoordSetQuotient (Sym.ofFn x) = Sym.toCoordSetQuotient (Sym.ofFn y) := by
    rw [Sym.toCoordSetQuotient_ofFn, Sym.toCoordSetQuotient_ofFn, CoordSetQuotient.mk_eq_mk_iff,
      hx_rng, hy_rng]
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp (hinj hq)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h0 : x (σ i₀) = a := by simpa [y, i₀] using congrFun hσ i₀
  have h1 : x (σ i₁) = a := by simpa [y, i₁] using congrFun hσ i₁
  have hσ0 : (σ i₀ : ℕ) = 0 := by by_contra hne0; exact hab (by simpa [x, hne0] using h0.symm)
  have hσ1 : (σ i₁ : ℕ) = 0 := by by_contra hne0; exact hab (by simpa [x, hne0] using h1.symm)
  have hi_eq : i₀ = i₁ := σ.injective (Fin.ext (hσ0.trans hσ1.symm))
  have h01 : (i₀ : ℕ) = (i₁ : ℕ) := congrArg Fin.val hi_eq
  simp [i₀, i₁] at h01

/-- For every integer $n \ge 3$ and every nontrivial carrier $X$, the symmetric-power-to-hyperspace
map $\Psi_n \colon \mathrm{Sym}^n(X) \to \mathrm{Exp}_n(X)$ is not injective. -/
theorem Sym.not_injective_toFiniteSubsets {X : Type*} [Nontrivial X] {n : ℕ} (hn : 3 ≤ n) :
    ¬ Function.Injective (Sym.toFiniteSubsets (X := X) (by omega : 1 ≤ n)) :=
  fun hinj ↦ Sym.not_injective_toCoordSetQuotient hn fun _ _ h ↦
    hinj (congrArg (CoordSetQuotient.ganeaMap (by omega : 1 ≤ n)) h)

end DegreeTwoAndHigher

/-! ### Part 4: Factorization Bridge and Distinction from `ExactFiniteSubsets.toFiniteSubsets` -/

namespace TopologicalSpace

namespace ExactFiniteSubsets

section GaneaComparison
variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- For $1 \le n$, the canonical lift $\mathcal{F}_n(X) \to \widetilde{F}_n(X)$ of the
exact-cardinality subspace inclusion `ExactFiniteSubsets.toFiniteSubsets` through the Ganea
bijection `CoordSetQuotient.equivFiniteSubsets`. -/
noncomputable def toCoordSetQuotient (hn : 1 ≤ n) (A : ExactFiniteSubsets X n) :
    CoordSetQuotient X n :=
  (CoordSetQuotient.equivFiniteSubsets hn).symm (A.toFiniteSubsets hn)

/-- Definitional unfolding of `ExactFiniteSubsets.toCoordSetQuotient`. -/
lemma toCoordSetQuotient_def (hn : 1 ≤ n) (A : ExactFiniteSubsets X n) :
    A.toCoordSetQuotient hn =
      (CoordSetQuotient.equivFiniteSubsets hn).symm (A.toFiniteSubsets hn) := rfl

/-- Factorization bridge: composing `ExactFiniteSubsets.toCoordSetQuotient hn` with
`CoordSetQuotient.ganeaMap hn` recovers `ExactFiniteSubsets.toFiniteSubsets hn`. -/
@[simp, grind =]
theorem ganeaMap_toCoordSetQuotient (hn : 1 ≤ n) (A : ExactFiniteSubsets X n) :
    CoordSetQuotient.ganeaMap hn (A.toCoordSetQuotient hn) = A.toFiniteSubsets hn := by
  rw [toCoordSetQuotient_def, ← CoordSetQuotient.equivFiniteSubsets_apply, Equiv.apply_symm_apply]

/-- Function-level factorization
`CoordSetQuotient.ganeaMap hn ∘ ExactFiniteSubsets.toCoordSetQuotient hn =
ExactFiniteSubsets.toFiniteSubsets hn`. -/
theorem ganeaMap_comp_toCoordSetQuotient (hn : 1 ≤ n) :
    CoordSetQuotient.ganeaMap hn ∘ toCoordSetQuotient (X := X) hn =
      toFiniteSubsets (X := X) hn :=
  funext (ganeaMap_toCoordSetQuotient hn)

/-- For $1 \le n$, `ExactFiniteSubsets.toCoordSetQuotient hn` is injective. -/
theorem toCoordSetQuotient_injective (hn : 1 ≤ n) :
    Function.Injective (toCoordSetQuotient (X := X) hn) :=
  (CoordSetQuotient.equivFiniteSubsets hn).symm.injective.comp (toFiniteSubsets_injective hn)

/-- Over a Hausdorff space $X$, for every $1 \le n$, `ExactFiniteSubsets.toCoordSetQuotient hn` is
a topological embedding $\mathcal{F}_n(X) \hookrightarrow \widetilde{F}_n(X)$. -/
theorem isEmbedding_toCoordSetQuotient [T2Space X] (hn : 1 ≤ n) :
    Topology.IsEmbedding (toCoordSetQuotient (X := X) hn) := by
  have hcomp :
      toCoordSetQuotient (X := X) hn =
        (CoordSetQuotient.ganeaHomeomorph (X := X) hn).symm ∘ toFiniteSubsets (X := X) hn := by
    ext A
    apply (CoordSetQuotient.ganeaHomeomorph (X := X) hn).injective
    simp
  rw [hcomp]
  exact (CoordSetQuotient.ganeaHomeomorph (X := X) hn).symm.isEmbedding.comp
    (isEmbedding_toFiniteSubsets hn)

/-- Over a Hausdorff space $X$, for every $1 \le n$, `ExactFiniteSubsets.toCoordSetQuotient hn` is
continuous. -/
@[continuity, fun_prop]
theorem continuous_toCoordSetQuotient [T2Space X] (hn : 1 ≤ n) :
    Continuous (toCoordSetQuotient (X := X) hn) :=
  (isEmbedding_toCoordSetQuotient hn).continuous

/-- Whenever an ordered $n$-tuple $x \in X^n$ has coordinate range equal to an exact-$n$ finite
subset $A \in \mathcal{F}_n(X)$, `CoordSetQuotient.ganeaMap hn (CoordSetQuotient.mk x)` agrees
with `A.toFiniteSubsets hn`. -/
theorem ganeaMap_mk_eq_toFiniteSubsets (hn : 1 ≤ n) {A : ExactFiniteSubsets X n} {x : Fin n → X}
    (hx : Set.range x = (A : Set X)) :
    CoordSetQuotient.ganeaMap hn (CoordSetQuotient.mk x) = A.toFiniteSubsets hn :=
  FiniteSubsets.coe_injective hx

/-- Whenever an ordered $n$-tuple $x \in X^n$ has coordinate range equal to
$A \in \mathcal{F}_n(X)$, `A.toCoordSetQuotient hn` equals `CoordSetQuotient.mk x`. -/
theorem toCoordSetQuotient_eq_mk (hn : 1 ≤ n) {A : ExactFiniteSubsets X n} {x : Fin n → X}
    (hx : Set.range x = (A : Set X)) :
    A.toCoordSetQuotient hn = CoordSetQuotient.mk x :=
  (CoordSetQuotient.ganeaMap_bijective hn).1
    (by rw [ganeaMap_toCoordSetQuotient, ganeaMap_mk_eq_toFiniteSubsets hn hx])

/-- Mathematical distinction from `CoordSetQuotient.ganeaMap`: for every nonempty space $X$ and
every $n \ge 2$, the exact-cardinality embedding `ExactFiniteSubsets.toFiniteSubsets` is not
surjective onto `FiniteSubsets X n` (it misses all singletons), whereas `CoordSetQuotient.ganeaMap`
is always bijective. -/
theorem not_surjective_toFiniteSubsets [Nonempty X] (hn : 2 ≤ n) :
    ¬ Function.Surjective (toFiniteSubsets (X := X) (by omega : 1 ≤ n)) := by
  intro hsurj
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨A, hA⟩ := hsurj (FiniteSubsets.singleton (by omega : 1 ≤ n) x)
  have hcard : (A : Set X).ncard = 1 := by
    have hcoe : (A : Set X) = {x} := by
      simpa using congrArg (SetLike.coe : FiniteSubsets X n → Set X) hA
    rw [hcoe, Set.ncard_singleton]
  have hAn : (A : Set X).ncard = n := A.ncard_eq
  omega

/-- Equivalently, for every nonempty space $X$ and every $n \ge 2$,
`ExactFiniteSubsets.toCoordSetQuotient` is not surjective onto `CoordSetQuotient X n`. -/
theorem not_surjective_toCoordSetQuotient [Nonempty X] (hn : 2 ≤ n) :
    ¬ Function.Surjective (toCoordSetQuotient (X := X) (by omega : 1 ≤ n)) := by
  intro hsurj
  apply not_surjective_toFiniteSubsets (X := X) hn
  rw [← ganeaMap_comp_toCoordSetQuotient (X := X) (by omega : 1 ≤ n)]
  exact (CoordSetQuotient.ganeaMap_bijective (by omega : 1 ≤ n)).2.comp hsurj

end GaneaComparison

end ExactFiniteSubsets

end TopologicalSpace

/-! ### Part 5: Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

section GaneaWitnesses

private lemma range_rat_011 : Set.range ![(0 : ℚ), 1, 1] = {0, 1} := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private lemma range_rat_001 : Set.range ![(0 : ℚ), 0, 1] = {0, 1} := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

/-- Positive and negative coordinate-set equivalence witnesses on $\mathbb{Q}^3$: the triples
$(0, 1, 1)$ and $(0, 0, 1)$ are equivalent under `coordSetSetoid ℚ 3`, whereas $(0, 0, 1)$ and
$(0, 0, 2)$ are not equivalent. -/
theorem TopologicalSpace.coordSetSetoid_rat_three_witnesses :
    coordSetSetoid ℚ 3 ![(0 : ℚ), 1, 1] ![(0 : ℚ), 0, 1] ∧
      ¬ coordSetSetoid ℚ 3 ![(0 : ℚ), 0, 1] ![(0 : ℚ), 0, 2] := by
  rw [coordSetSetoid_rel_iff, coordSetSetoid_rel_iff]
  refine ⟨range_rat_011.trans range_rat_001.symm, fun h ↦ ?_⟩
  have h2 : (2 : ℚ) ∈ Set.range ![(0 : ℚ), 0, 2] := ⟨2, rfl⟩
  rw [← h, range_rat_001] at h2
  norm_num at h2

/-- Concrete multiplicity-collapse witness in `Sym ℚ 3`: `Sym.ofFn ![0, 1, 1]` and
`Sym.ofFn ![0, 0, 1]` are distinct points of `Sym ℚ 3` whose images under `Sym.toFiniteSubsets`
both equal $\{0, 1\} \subseteq \mathbb{Q}$. -/
theorem Sym.exists_rat_three_ne_and_toFiniteSubsets_eq :
    Sym.ofFn ![(0 : ℚ), 1, 1] ≠ Sym.ofFn ![(0 : ℚ), 0, 1] ∧
      Sym.toFiniteSubsets (by decide : 1 ≤ 3) (Sym.ofFn ![(0 : ℚ), 1, 1]) =
        Sym.toFiniteSubsets (by decide : 1 ≤ 3) (Sym.ofFn ![(0 : ℚ), 0, 1]) ∧
      (Sym.toFiniteSubsets (by decide : 1 ≤ 3) (Sym.ofFn ![(0 : ℚ), 1, 1]) : Set ℚ) = {0, 1} := by
  refine ⟨fun h ↦ ?_, ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp h
    have h0 : (![(0 : ℚ), 1, 1] : Fin 3 → ℚ) (σ 0) = 0 := by simpa using congrFun hσ 0
    have h1 : (![(0 : ℚ), 1, 1] : Fin 3 → ℚ) (σ 1) = 0 := by simpa using congrFun hσ 1
    have hσ0 : σ 0 = 0 := by
      generalize hk : σ 0 = k at h0 ⊢
      fin_cases k
      · rfl
      · norm_num at h0
      · norm_num at h0
    have hσ1 : σ 1 = 0 := by
      generalize hk : σ 1 = k at h1 ⊢
      fin_cases k
      · rfl
      · norm_num at h1
      · norm_num at h1
    exact absurd (σ.injective (hσ0.trans hσ1.symm)) (by decide)
  · rw [Sym.toFiniteSubsets_ofFn, Sym.toFiniteSubsets_ofFn, FiniteSubsets.ofFn_eq_ofFn_iff]
    exact TopologicalSpace.coordSetSetoid_rat_three_witnesses.1
  · rw [Sym.toFiniteSubsets_ofFn, FiniteSubsets.coe_ofFn, range_rat_011]

/-- Concrete witness over $\mathbb{Q}$ in degree $2$ separating `CoordSetQuotient.ganeaMap` from
`ExactFiniteSubsets.toFiniteSubsets`: $\{0, 1\}$ lies in the range of both maps and lifts to
`CoordSetQuotient.mk ![0, 1]`, whereas the singleton $\{0\} \in \mathrm{Exp}_2(\mathbb{Q})$ lies
in the range of `CoordSetQuotient.ganeaMap` (via $(0, 0)$) but outside the range of
`ExactFiniteSubsets.toFiniteSubsets`. -/
theorem TopologicalSpace.ExactFiniteSubsets.rat_two_ganeaMap_vs_toFiniteSubsets_witness :
    ∃ A : ExactFiniteSubsets ℚ 2,
      A.toCoordSetQuotient (by decide : 1 ≤ 2) = CoordSetQuotient.mk ![(0 : ℚ), 1] ∧
      CoordSetQuotient.ganeaMap (by decide : 1 ≤ 2) (CoordSetQuotient.mk ![(0 : ℚ), 0]) =
        FiniteSubsets.singleton (by decide : 1 ≤ 2) (0 : ℚ) ∧
      FiniteSubsets.singleton (by decide : 1 ≤ 2) (0 : ℚ) ∉
        Set.range (ExactFiniteSubsets.toFiniteSubsets (X := ℚ) (by decide : 1 ≤ 2)) := by
  have hrange01 : Set.range ![(0 : ℚ), 1] = {0, 1} := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hfin01 : ({(0 : ℚ), 1} : Set ℚ).Finite := (Set.finite_singleton (1 : ℚ)).insert 0
  let A : ExactFiniteSubsets ℚ 2 :=
    ⟨⟨{0, 1}, hfin01.isCompact⟩, hfin01, Set.ncard_pair (by norm_num : (0 : ℚ) ≠ 1)⟩
  refine ⟨A, toCoordSetQuotient_eq_mk (by decide : 1 ≤ 2) hrange01, ?_, ?_⟩
  · apply FiniteSubsets.coe_injective
    rw [CoordSetQuotient.ganeaMap_mk, FiniteSubsets.coe_ofFn, FiniteSubsets.coe_singleton]
    ext z
    simp only [Set.mem_range, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨0, h.symm⟩⟩
    rintro ⟨i, rfl⟩
    fin_cases i <;> rfl
  · rintro ⟨B, hB⟩
    have hcard : (B : Set ℚ).ncard = 1 := by
      have hcoe : (B : Set ℚ) = {0} := by
        simpa using congrArg (SetLike.coe : FiniteSubsets ℚ 2 → Set ℚ) hB
      rw [hcoe, Set.ncard_singleton]
    have hB2 : (B : Set ℚ).ncard = 2 := B.ncard_eq
    omega

/-- Positive non-vacuity witness for `PolishSpace (FiniteSubsets X n)`: `FiniteSubsets ℝ 2` is a
nontrivial Polish space. -/
theorem TopologicalSpace.FiniteSubsets.polishSpace_real_two :
    Nontrivial (FiniteSubsets ℝ 2) ∧ PolishSpace (FiniteSubsets ℝ 2) :=
  ⟨inferInstance, inferInstance⟩

/-- Negative non-tautology witness for `PolishSpace (FiniteSubsets X n)`: on the nontrivial
indiscrete space `(Bool, ⊤)`, `FiniteSubsets Bool 2` is not a Polish space because it is not
Hausdorff. -/
theorem TopologicalSpace.FiniteSubsets.not_polishSpace_bool_top_two :
    ¬ @PolishSpace (@FiniteSubsets Bool 2) (@FiniteSubsets.instTopologicalSpace Bool ⊤ 2) := by
  let _ : TopologicalSpace Bool := ⊤
  change ¬ PolishSpace (FiniteSubsets Bool 2)
  rw [FiniteSubsets.polishSpace_iff (by decide : 1 ≤ 2)]
  intro hP
  have hT2 : T2Space Bool := inferInstance
  obtain ⟨U, V, hU, -, htU, hfV, hdisj⟩ := t2_separation (by decide : true ≠ false)
  have hU_top : IsOpen[⊤] U := hU
  rw [TopologicalSpace.isOpen_top_iff] at hU_top
  rcases hU_top with rfl | rfl
  · exact htU
  · exact Set.disjoint_left.mp hdisj (Set.mem_univ false) hfV

end GaneaWitnesses
