module

public import PaperLib.Dynamics.AverageShadowing.ChainMixing
public import Mathlib.Data.PNat.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Topology.Baire.Lemmas

/-!
# Inverse Shadowing, Continuous Method Classes, and Bi-Shadowing: Definitions

Core definitions and characterizations for $\delta$-methods, complete method classes,
$\mathcal{T}$-inverse shadowing, $\mathcal{T}$-bi-shadowing, the continuous-step method class
$\mathcal{T}_S$, shadowing and inverse-shadowing loci in $C(X, X)$, and generic subsets, all
proved under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.IsDeltaMethod`, `PaperLib.Dynamics.IsCompleteMethodClass`: $\delta$-methods
  and complete method classes on a pseudometric space.
- `PaperLib.Dynamics.HasInverseShadowingWith`, `PaperLib.Dynamics.HasInverseShadowing`,
  `PaperLib.Dynamics.HasBiShadowing`, `PaperLib.Dynamics.HasShadowingWith`: scale-$\varepsilon$
  and full shadowing, $\mathcal{T}$-inverse shadowing, and $\mathcal{T}$-bi-shadowing predicates.
- `PaperLib.Dynamics.tSClass`: the continuous-step method class $\mathcal{T}_S$.
- `PaperLib.Dynamics.shadowingWithSet`, `PaperLib.Dynamics.shadowingSet`,
  `PaperLib.Dynamics.inverseShadowingWithSet`, `PaperLib.Dynamics.inverseShadowingSet`,
  `PaperLib.Dynamics.biShadowingSet`: shadowing, inverse-shadowing, and bi-shadowing loci in
  $C(X, X)$.
- `PaperLib.Dynamics.IsGenericSubset`: generic (comeagre) subsets of a topological space.

## Main results

- `PaperLib.Dynamics.isDeltaMethod_def`, `PaperLib.Dynamics.isDeltaMethod_iff`,
  `PaperLib.Dynamics.isCompleteMethodClass_def`, `PaperLib.Dynamics.isCompleteMethodClass_iff`,
  `PaperLib.Dynamics.hasInverseShadowingWith_def`,
  `PaperLib.Dynamics.hasInverseShadowingWith_iff`,
  `PaperLib.Dynamics.hasInverseShadowing_def`, `PaperLib.Dynamics.hasInverseShadowing_iff`,
  `PaperLib.Dynamics.hasBiShadowing_def`, `PaperLib.Dynamics.hasBiShadowing_iff`,
  `PaperLib.Dynamics.tSClass_def`, `PaperLib.Dynamics.mem_tSClass_iff`,
  `PaperLib.Dynamics.hasShadowingWith_def`, `PaperLib.Dynamics.hasShadowingWith_iff`:
  definitional and logical characterizations of method classes and shadowing properties.
- `PaperLib.Dynamics.shadowingWithSet_def`, `PaperLib.Dynamics.mem_shadowingWithSet_iff`,
  `PaperLib.Dynamics.shadowingSet_def`, `PaperLib.Dynamics.mem_shadowingSet_iff`,
  `PaperLib.Dynamics.inverseShadowingWithSet_def`,
  `PaperLib.Dynamics.mem_inverseShadowingWithSet_iff`,
  `PaperLib.Dynamics.inverseShadowingSet_def`, `PaperLib.Dynamics.mem_inverseShadowingSet_iff`,
  `PaperLib.Dynamics.biShadowingSet_def`, `PaperLib.Dynamics.mem_biShadowingSet_iff`:
  membership characterizations for mapping-space shadowing loci.
- `PaperLib.Dynamics.isGenericSubset_def`,
  `PaperLib.Dynamics.isGenericSubset_iff_mem_residual`: equivalence of genericity with
  membership in the residual filter on a Baire space.

## References

- R. M. Corless and S. Yu. Pilyugin, *Approximate and Real Trajectories for Generic Dynamical
  Systems*, J. Math. Anal. Appl. **189** (1995), 409–423, `doi:10.1006/jmaa.1995.1027`.
- P. E. Kloeden and J. Ombach, *Hyperbolic homeomorphisms and bishadowing*, Ann. Polon. Math.
  **65** (1997), 171–177, `doi:10.4064/ap-65-2-171-177`.
- S. Yu. Pilyugin, *Shadowing in Dynamical Systems*, Lecture Notes in Math. **1706**,
  Springer-Verlag, Berlin, 1999, `doi:10.1007/bfb0093184`.
- S. Yu. Pilyugin, *Inverse shadowing by continuous methods*, Discrete Contin. Dyn. Syst. **8**
  (2002), 29–38, `doi:10.3934/dcds.2002.8.29`.
- K. Lee, *Continuous inverse shadowing and hyperbolicity*, Bull. Austral. Math. Soc. **67**
  (2003), 15–26, `doi:10.1017/s0004972700033487`.
* Jonathan Meddaugh, Elyssa Stephens, *Shadowing and inverse shadowing in spaces retractable
  onto graphs*, arXiv:2608.28845 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

section MethodClasses

variable {X : Type*} [PseudoMetricSpace X]

/-- A map `χ : X → ℕ → X` is a `δ`-method for `f : X → X` if for every `x : X`, the sequence
`χ x` is a `δ`-pseudo-orbit for `f` starting at `χ x 0 = x`. -/
def IsDeltaMethod (f : X → X) (δ : ℝ) (χ : X → ℕ → X) : Prop :=
  ∀ x : X, IsDeltaPseudoOrbit f δ (χ x) ∧ χ x 0 = x

/-- Definitional unfolding of `PaperLib.Dynamics.IsDeltaMethod`. -/
lemma isDeltaMethod_def (f : X → X) (δ : ℝ) (χ : X → ℕ → X) :
    IsDeltaMethod f δ χ = (∀ x : X, IsDeltaPseudoOrbit f δ (χ x) ∧ χ x 0 = x) := by rfl

/-- Characterization of `PaperLib.Dynamics.IsDeltaMethod`. -/
@[grind =]
lemma isDeltaMethod_iff {f : X → X} {δ : ℝ} {χ : X → ℕ → X} :
    IsDeltaMethod f δ χ ↔ ∀ x : X, IsDeltaPseudoOrbit f δ (χ x) ∧ χ x 0 = x := Iff.rfl

/-- A method class `T` is complete on `X` if for every continuous self-map `f : C(X, X)` and
every `δ > 0`, every member of `T f δ` is a `δ`-method for `f` and `T f δ` is nonempty. -/
def IsCompleteMethodClass (T : (X → X) → ℝ → Set (X → ℕ → X)) : Prop :=
  ∀ (f : C(X, X)) (δ : ℝ), 0 < δ →
    (∀ χ ∈ T f δ, IsDeltaMethod f δ χ) ∧ (T f δ).Nonempty

/-- Definitional unfolding of `PaperLib.Dynamics.IsCompleteMethodClass`. -/
lemma isCompleteMethodClass_def (T : (X → X) → ℝ → Set (X → ℕ → X)) :
    IsCompleteMethodClass T = (∀ (f : C(X, X)) (δ : ℝ), 0 < δ →
      (∀ χ ∈ T f δ, IsDeltaMethod f δ χ) ∧ (T f δ).Nonempty) := by rfl

/-- Characterization of `PaperLib.Dynamics.IsCompleteMethodClass`. -/
@[grind =]
lemma isCompleteMethodClass_iff {T : (X → X) → ℝ → Set (X → ℕ → X)} :
    IsCompleteMethodClass T ↔ ∀ (f : C(X, X)) (δ : ℝ), 0 < δ →
      (∀ χ ∈ T f δ, IsDeltaMethod f δ χ) ∧ (T f δ).Nonempty := Iff.rfl

/-- A map `f : X → X` has `T`-inverse shadowing at scale `ε` if there exists `δ > 0` such that
every `δ`-method `χ ∈ T f δ` traces every true orbit of `f` within `ε`. -/
def HasInverseShadowingWith (T : (X → X) → ℝ → Set (X → ℕ → X)) (f : X → X) (ε : ℝ) : Prop :=
  ∃ δ > 0, ∀ χ ∈ T f δ, ∀ x : X, ∃ y : X, ∀ i : ℕ, dist (χ y i) (f^[i] x) < ε

/-- Definitional unfolding of `PaperLib.Dynamics.HasInverseShadowingWith`. -/
lemma hasInverseShadowingWith_def (T : (X → X) → ℝ → Set (X → ℕ → X)) (f : X → X) (ε : ℝ) :
    HasInverseShadowingWith T f ε =
      (∃ δ > 0, ∀ χ ∈ T f δ, ∀ x : X, ∃ y : X, ∀ i : ℕ, dist (χ y i) (f^[i] x) < ε) := by rfl

/-- Characterization of `PaperLib.Dynamics.HasInverseShadowingWith`. -/
@[grind =]
lemma hasInverseShadowingWith_iff {T : (X → X) → ℝ → Set (X → ℕ → X)} {f : X → X} {ε : ℝ} :
    HasInverseShadowingWith T f ε ↔
      ∃ δ > 0, ∀ χ ∈ T f δ, ∀ x : X, ∃ y : X, ∀ i : ℕ, dist (χ y i) (f^[i] x) < ε := Iff.rfl

/-- A map `f : X → X` has `T`-inverse shadowing if it has `T`-inverse shadowing at every scale
`ε > 0`. -/
def HasInverseShadowing (T : (X → X) → ℝ → Set (X → ℕ → X)) (f : X → X) : Prop :=
  ∀ ε > 0, HasInverseShadowingWith T f ε

/-- Definitional unfolding of `PaperLib.Dynamics.HasInverseShadowing`. -/
lemma hasInverseShadowing_def (T : (X → X) → ℝ → Set (X → ℕ → X)) (f : X → X) :
    HasInverseShadowing T f = (∀ ε > 0, HasInverseShadowingWith T f ε) := by rfl

/-- Characterization of `PaperLib.Dynamics.HasInverseShadowing`. -/
@[grind =]
lemma hasInverseShadowing_iff {T : (X → X) → ℝ → Set (X → ℕ → X)} {f : X → X} :
    HasInverseShadowing T f ↔ ∀ ε > 0, HasInverseShadowingWith T f ε := Iff.rfl

/-- A map `f : X → X` has `T`-bi-shadowing if it satisfies both ordinary shadowing and
`T`-inverse shadowing. -/
def HasBiShadowing (T : (X → X) → ℝ → Set (X → ℕ → X)) (f : X → X) : Prop :=
  HasShadowing f ∧ HasInverseShadowing T f

/-- Definitional unfolding of `PaperLib.Dynamics.HasBiShadowing`. -/
lemma hasBiShadowing_def (T : (X → X) → ℝ → Set (X → ℕ → X)) (f : X → X) :
    HasBiShadowing T f = (HasShadowing f ∧ HasInverseShadowing T f) := by rfl

/-- Characterization of `PaperLib.Dynamics.HasBiShadowing`. -/
@[grind =]
lemma hasBiShadowing_iff {T : (X → X) → ℝ → Set (X → ℕ → X)} {f : X → X} :
    HasBiShadowing T f ↔ HasShadowing f ∧ HasInverseShadowing T f := Iff.rfl

/-- The continuous-step method class `tSClass f δ` consists of all `δ`-methods `χ` for `f`
generated by a sequence of continuous maps `ψ : ℕ → C(X, X)` via `χ x (n + 1) = ψ n (χ x n)`. -/
def tSClass (f : X → X) (δ : ℝ) : Set (X → ℕ → X) :=
  {χ | IsDeltaMethod f δ χ ∧
    ∃ ψ : ℕ → C(X, X), ∀ (x : X) (n : ℕ), χ x (n + 1) = ψ n (χ x n)}

/-- Definitional unfolding of `PaperLib.Dynamics.tSClass`. -/
lemma tSClass_def (f : X → X) (δ : ℝ) :
    tSClass f δ = {χ | IsDeltaMethod f δ χ ∧
      ∃ ψ : ℕ → C(X, X), ∀ (x : X) (n : ℕ), χ x (n + 1) = ψ n (χ x n)} := by rfl

/-- Membership characterization for `PaperLib.Dynamics.tSClass`. -/
@[grind =]
lemma mem_tSClass_iff {f : X → X} {δ : ℝ} {χ : X → ℕ → X} :
    χ ∈ tSClass f δ ↔ IsDeltaMethod f δ χ ∧
      ∃ ψ : ℕ → C(X, X), ∀ (x : X) (n : ℕ), χ x (n + 1) = ψ n (χ x n) := Iff.rfl

/-- A map `f : X → X` has shadowing at scale `ε` if there exists `δ > 0` such that every
`δ`-pseudo-orbit for `f` is `ε`-shadowed by a true orbit of `f`. -/
def HasShadowingWith (f : X → X) (ε : ℝ) : Prop :=
  ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit f δ x → ∃ z : X, ∀ j : ℕ, dist (f^[j] z) (x j) < ε

/-- Definitional unfolding of `PaperLib.Dynamics.HasShadowingWith`. -/
lemma hasShadowingWith_def (f : X → X) (ε : ℝ) :
    HasShadowingWith f ε = (∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit f δ x →
      ∃ z : X, ∀ j : ℕ, dist (f^[j] z) (x j) < ε) := by rfl

/-- Characterization of `PaperLib.Dynamics.HasShadowingWith`. -/
@[grind =]
lemma hasShadowingWith_iff {f : X → X} {ε : ℝ} :
    HasShadowingWith f ε ↔ ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit f δ x →
      ∃ z : X, ∀ j : ℕ, dist (f^[j] z) (x j) < ε := Iff.rfl

end MethodClasses

section MappingSpaceLoci

/-- The subset of `C(X, X)` consisting of continuous self-maps with shadowing at scale `1 / n`. -/
def shadowingWithSet (X : Type*) [MetricSpace X] (n : ℕ+) : Set C(X, X) :=
  {f : C(X, X) | HasShadowingWith f (1 / (n : ℝ))}

/-- Definitional unfolding of `PaperLib.Dynamics.shadowingWithSet`. -/
lemma shadowingWithSet_def (X : Type*) [MetricSpace X] (n : ℕ+) :
    shadowingWithSet X n = {f : C(X, X) | HasShadowingWith f (1 / (n : ℝ))} := by rfl

/-- Membership characterization for `PaperLib.Dynamics.shadowingWithSet`. -/
@[simp, grind =]
lemma mem_shadowingWithSet_iff {X : Type*} [MetricSpace X] {n : ℕ+} {f : C(X, X)} :
    f ∈ shadowingWithSet X n ↔ HasShadowingWith f (1 / (n : ℝ)) := Iff.rfl

/-- The subset of `C(X, X)` consisting of continuous self-maps with the shadowing property. -/
def shadowingSet (X : Type*) [MetricSpace X] : Set C(X, X) :=
  {f : C(X, X) | HasShadowing f}

/-- Definitional unfolding of `PaperLib.Dynamics.shadowingSet`. -/
lemma shadowingSet_def (X : Type*) [MetricSpace X] :
    shadowingSet X = {f : C(X, X) | HasShadowing f} := by rfl

/-- Membership characterization for `PaperLib.Dynamics.shadowingSet`. -/
@[simp, grind =]
lemma mem_shadowingSet_iff {X : Type*} [MetricSpace X] {f : C(X, X)} :
    f ∈ shadowingSet X ↔ HasShadowing f := Iff.rfl

/-- The subset of `C(X, X)` consisting of continuous self-maps with `T`-inverse shadowing at scale
`1 / n`. -/
def inverseShadowingWithSet (X : Type*) [MetricSpace X]
    (T : (X → X) → ℝ → Set (X → ℕ → X)) (n : ℕ+) : Set C(X, X) :=
  {f : C(X, X) | HasInverseShadowingWith T f (1 / (n : ℝ))}

/-- Definitional unfolding of `PaperLib.Dynamics.inverseShadowingWithSet`. -/
lemma inverseShadowingWithSet_def (X : Type*) [MetricSpace X]
    (T : (X → X) → ℝ → Set (X → ℕ → X)) (n : ℕ+) :
    inverseShadowingWithSet X T n =
      {f : C(X, X) | HasInverseShadowingWith T f (1 / (n : ℝ))} := by rfl

/-- Membership characterization for `PaperLib.Dynamics.inverseShadowingWithSet`. -/
@[simp, grind =]
lemma mem_inverseShadowingWithSet_iff {X : Type*} [MetricSpace X]
    {T : (X → X) → ℝ → Set (X → ℕ → X)} {n : ℕ+} {f : C(X, X)} :
    f ∈ inverseShadowingWithSet X T n ↔ HasInverseShadowingWith T f (1 / (n : ℝ)) := Iff.rfl

/-- The subset of `C(X, X)` consisting of continuous self-maps with `T`-inverse shadowing. -/
def inverseShadowingSet (X : Type*) [MetricSpace X]
    (T : (X → X) → ℝ → Set (X → ℕ → X)) : Set C(X, X) :=
  {f : C(X, X) | HasInverseShadowing T f}

/-- Definitional unfolding of `PaperLib.Dynamics.inverseShadowingSet`. -/
lemma inverseShadowingSet_def (X : Type*) [MetricSpace X]
    (T : (X → X) → ℝ → Set (X → ℕ → X)) :
    inverseShadowingSet X T = {f : C(X, X) | HasInverseShadowing T f} := by rfl

/-- Membership characterization for `PaperLib.Dynamics.inverseShadowingSet`. -/
@[simp, grind =]
lemma mem_inverseShadowingSet_iff {X : Type*} [MetricSpace X]
    {T : (X → X) → ℝ → Set (X → ℕ → X)} {f : C(X, X)} :
    f ∈ inverseShadowingSet X T ↔ HasInverseShadowing T f := Iff.rfl

/-- The subset of `C(X, X)` consisting of continuous self-maps with `T`-bi-shadowing. -/
def biShadowingSet (X : Type*) [MetricSpace X]
    (T : (X → X) → ℝ → Set (X → ℕ → X)) : Set C(X, X) :=
  {f : C(X, X) | HasBiShadowing T f}

/-- Definitional unfolding of `PaperLib.Dynamics.biShadowingSet`. -/
lemma biShadowingSet_def (X : Type*) [MetricSpace X]
    (T : (X → X) → ℝ → Set (X → ℕ → X)) :
    biShadowingSet X T = {f : C(X, X) | HasBiShadowing T f} := by rfl

/-- Membership characterization for `PaperLib.Dynamics.biShadowingSet`. -/
@[simp, grind =]
lemma mem_biShadowingSet_iff {X : Type*} [MetricSpace X]
    {T : (X → X) → ℝ → Set (X → ℕ → X)} {f : C(X, X)} :
    f ∈ biShadowingSet X T ↔ HasBiShadowing T f := Iff.rfl

end MappingSpaceLoci

section GenericSubsets

/-- A subset `P : Set Y` of a topological space `Y` is generic (comeagre) if it contains a dense
`Gδ` subset of `Y`. -/
def IsGenericSubset {Y : Type*} [TopologicalSpace Y] (P : Set Y) : Prop :=
  ∃ S ⊆ P, IsGδ S ∧ Dense S

/-- Definitional unfolding of `PaperLib.Dynamics.IsGenericSubset`. -/
lemma isGenericSubset_def {Y : Type*} [TopologicalSpace Y] (P : Set Y) :
    IsGenericSubset P = (∃ S ⊆ P, IsGδ S ∧ Dense S) := by rfl

/-- On a Baire space, a subset is generic if and only if it belongs to the `residual` filter. -/
@[simp, grind =]
lemma isGenericSubset_iff_mem_residual {Y : Type*} [TopologicalSpace Y] [BaireSpace Y]
    {P : Set Y} :
    IsGenericSubset P ↔ P ∈ residual Y :=
  mem_residual.symm

end GenericSubsets

end PaperLib.Dynamics

end
