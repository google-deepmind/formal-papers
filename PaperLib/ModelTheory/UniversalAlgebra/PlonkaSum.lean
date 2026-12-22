module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.ZMod.Defs
public import Mathlib.ModelTheory.Substructures
public import Mathlib.Order.DirectedInverseSystem

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.ModelTheory.Algebra.Ring.Basic

/-!
# Płonka Sums of Direct Systems and Partition Functions

This module develops Płonka sums of direct systems of first-order structures over join-semilattices
(`FirstOrder.Language.PlonkaSum`), their canonical component and downward-cone substructures
(`PlonkaSum.component`, `PlonkaSum.coneSubstructure`), internal Płonka sum decompositions
(`FirstOrder.Language.IsInternalPlonkaSum`, `IsPlonkaSum`, `IsNontrivialPlonkaSum`), partition
functions (`FirstOrder.Language.IsPartitionFunction`, `IsNontrivialPartitionFunction`), and
Płonka's 1967 characterization theorem (`isPlonkaSum_iff_exists_isPartitionFunction` and
`isNontrivialPlonkaSum_iff_exists_nontrivial_isPartitionFunction`).

## Main declarations

- `FirstOrder.Language.PlonkaSum`: carrier `Σ i : ι, G i` wrapped for a direct system
  `f : ∀ i j, i ≤ j → G i →[L] G j` over a join-semilattice `ι`.
- `FirstOrder.Language.PlonkaSum.instStructure`: canonical `L.Structure (PlonkaSum G f)` for
  algebraic languages with positive-arity operations (`[L.IsAlgebraic]`, `[IsEmpty L.Constants]`).
- `FirstOrder.Language.PlonkaSum.incl`, `FirstOrder.Language.PlonkaSum.component`,
  `FirstOrder.Language.PlonkaSum.componentEquiv`, `FirstOrder.Language.PlonkaSum.coneSubstructure`:
  component embeddings, component substructures, and downward-cone substructures
  `Aᵢ⁺ = ⋃_{j ≤ i} Aⱼ`.
- `FirstOrder.Language.IsInternalPlonkaSum`, `FirstOrder.Language.IsPlonkaSum`,
  `FirstOrder.Language.IsNontrivialPlonkaSum`: internal Płonka sum decompositions of an existing
  `L`-structure and isomorphism invariance across carrier universes.
- `FirstOrder.Language.IsPartitionFunction`, `FirstOrder.Language.IsNontrivialPartitionFunction`,
  `FirstOrder.Language.plonkaPartitionFn`: Płonka partition functions satisfying axioms P1–P7.
- `FirstOrder.Language.isPlonkaSum_iff_exists_isPartitionFunction`,
  `FirstOrder.Language.isNontrivialPlonkaSum_iff_exists_nontrivial_isPartitionFunction`: Płonka's
  characterization equating Płonka sums with structures admitting a partition function, plus
  explicit base-case and sharpness witnesses.

## References

* Krystyna Mruczek-Nasieniewska, Mateusz Klonowski, *Decomposition of P{\l}onka sums into direct
  systems*, arXiv:2402.14681 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v u₁ w w'

namespace FirstOrder.Language

open Structure

/-! ### External Płonka Sum of a Direct System -/

/-- Wrapper type around `Σ i : ι, G i` carrying the Płonka sum `L`-structure of a direct system
`f : ∀ i j, i ≤ j → G i →[L] G j` indexed by a join-semilattice `ι`. -/
@[ext]
structure PlonkaSum {L : Language.{u, v}} {ι : Type u₁} [SemilatticeSup ι]
    (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i →[L] G j) where
  /-- Underlying sigma pair `(i, x)` with `i : ι` and `x : G i`. -/
  toSigma : Σ i : ι, G i

namespace PlonkaSum

section Basic
variable {L : Language.{u, v}} {ι : Type u₁} [SemilatticeSup ι]
  {G : ι → Type w} [∀ i, L.Structure (G i)]
  {f : ∀ i j, i ≤ j → G i →[L] G j}

/-- Constructor for `PlonkaSum G f` from an index `i : ι` and element `x : G i`. -/
@[expose] def mk' (i : ι) (x : G i) : PlonkaSum G f := ⟨⟨i, x⟩⟩

/-- Component index of an element of `PlonkaSum G f`. -/
@[expose] def fst (x : PlonkaSum G f) : ι := x.toSigma.1

/-- Element inside the component `G x.fst`. -/
@[expose] def snd (x : PlonkaSum G f) : G x.fst := x.toSigma.2

/-- Definitional equality for `PlonkaSum.mk'`. -/
theorem mk'_def (i : ι) (x : G i) : (mk' (f := f) i x : PlonkaSum G f) = ⟨⟨i, x⟩⟩ := rfl

@[simp, grind =] theorem fst_mk' (i : ι) (x : G i) : (mk' (f := f) i x).fst = i := rfl

@[simp, grind =] theorem snd_mk' (i : ι) (x : G i) : (mk' (f := f) i x).snd = x := rfl

@[simp] theorem mk'_fst_snd (x : PlonkaSum G f) : mk' x.fst x.snd = x := rfl

/-- Extensionality for `PlonkaSum G f` with an explicit index equality and transported value. -/
theorem eq_of_fst_eq {x y : PlonkaSum G f} (h1 : x.fst = y.fst)
    (h2 : cast (congrArg G h1) x.snd = y.snd) : x = y := by
  rcases x with ⟨⟨i, a⟩⟩
  rcases y with ⟨⟨j, b⟩⟩
  change i = j at h1
  subst h1
  change a = b at h2
  subst h2
  rfl

/-- Equality criterion between two `PlonkaSum.mk'` terms from an index equality. -/
theorem mk'_eq_mk' {i j : ι} (hij : i = j) {a : G i} {b : G j}
    (h : cast (congrArg G hij) a = b) :
    mk' (f := f) i a = mk' (f := f) j b := by
  subst hij; subst h; rfl

/-- Equality criterion between `PlonkaSum.mk' i a` and an arbitrary `x : PlonkaSum G f`. -/
theorem mk'_eq {i : ι} {a : G i} {x : PlonkaSum G f}
    (hi : i = x.fst) (h : cast (congrArg G hi) a = x.snd) :
    mk' (f := f) i a = x := by
  rcases x with ⟨⟨j, b⟩⟩
  exact mk'_eq_mk' hi h

/-- Injective equality criterion for `PlonkaSum.mk'` when indices coincide. -/
theorem mk'_inj {i : ι} {x y : G i} : mk' (f := f) i x = mk' i y ↔ x = y := by
  constructor
  · intro h
    have hs : (⟨i, x⟩ : Σ k, G k) = ⟨i, y⟩ := congrArg PlonkaSum.toSigma h
    exact eq_of_heq (Sigma.mk.inj hs).2
  · intro h; subst h; rfl

/-- Equivalence between `PlonkaSum G f` and `Σ i : ι, G i`. -/
@[expose] def equivSigma : PlonkaSum G f ≃ Σ i : ι, G i where
  toFun x := x.toSigma
  invFun s := ⟨s⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivSigma_apply (x : PlonkaSum G f) :
    (equivSigma (f := f) x) = x.toSigma := rfl

@[simp, grind =] theorem equivSigma_symm_apply (s : Σ i : ι, G i) :
    (equivSigma (f := f)).symm s = ⟨s⟩ := rfl

instance instNonempty [Nonempty ι] [∀ i, Nonempty (G i)] : Nonempty (PlonkaSum G f) :=
  let ⟨i⟩ := ‹Nonempty ι›
  let ⟨x⟩ := ‹∀ i, Nonempty (G i)› i
  ⟨mk' i x⟩

instance instFinite [Finite ι] [∀ i, Finite (G i)] : Finite (PlonkaSum G f) :=
  Finite.of_equiv (Σ i : ι, G i) equivSigma.symm

end Basic

section Structure
variable {L : Language.{u, v}} [L.IsAlgebraic] [IsEmpty L.Constants]
  {ι : Type u₁} [SemilatticeSup ι]
  {G : ι → Type w} [∀ i, L.Structure (G i)]
  {f : ∀ i j, i ≤ j → G i →[L] G j}

omit [L.IsAlgebraic] [IsEmpty L.Constants] in
private lemma cast_hom_apply {i j k : ι} (hij : i ≤ j) (hjk : j = k) (x : G i) :
    cast (congrArg G hjk) (f i j hij x) = f i k (hij.trans (le_of_eq hjk)) x := by
  subst hjk; rfl

omit [L.IsAlgebraic] [IsEmpty L.Constants] [SemilatticeSup ι] in
private lemma cast_funMap {n : ℕ} (fn : L.Functions n) {i j : ι} (hij : i = j)
    (x : Fin n → G i) :
    cast (congrArg G hij) (funMap fn x) =
      funMap fn (fun r ↦ cast (congrArg G hij) (x r)) := by
  subst hij; rfl

/-- Canonical `L`-structure on `PlonkaSum G f` for an algebraic language with positive-arity
function symbols. -/
noncomputable instance instStructure : L.Structure (PlonkaSum G f) where
  funMap {n} fn x :=
    match n with
    | 0 => isEmptyElim fn
    | _ + 1 =>
      let m : ι := Finset.sup' Finset.univ Finset.univ_nonempty (fun r ↦ (x r).fst)
      mk' m (funMap fn (fun r ↦
        f (x r).fst m (Finset.le_sup' (fun r ↦ (x r).fst) (Finset.mem_univ r)) (x r).snd))
  RelMap {_} r _ := isEmptyElim r

/-- Evaluation formula for positive-arity function symbols in `PlonkaSum G f`. -/
@[simp] theorem funMap_eq {k : ℕ} (fn : L.Functions (k + 1)) (x : Fin (k + 1) → PlonkaSum G f) :
    funMap fn x =
      mk' (Finset.sup' Finset.univ Finset.univ_nonempty (fun r ↦ (x r).fst))
        (funMap fn (fun r ↦
          f (x r).fst (Finset.sup' Finset.univ Finset.univ_nonempty (fun r ↦ (x r).fst))
            (Finset.le_sup' (fun r ↦ (x r).fst) (Finset.mem_univ r)) (x r).snd)) :=
  rfl

/-- Component index of `funMap fn x` is the join of the component indices of the arguments. -/
@[simp] theorem funMap_fst {k : ℕ} (fn : L.Functions (k + 1)) (x : Fin (k + 1) → PlonkaSum G f) :
    (funMap fn x).fst = Finset.sup' Finset.univ Finset.univ_nonempty (fun r ↦ (x r).fst) :=
  rfl

/-- The `i`-th component substructure `{x : PlonkaSum G f | x.fst = i}` inside `PlonkaSum G f`. -/
@[expose] def component (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i →[L] G j) (i : ι) : L.Substructure (PlonkaSum G f) where
  carrier := {x : PlonkaSum G f | x.fst = i}
  fun_mem {n} fn x hx := by
    cases n with
    | zero => exact isEmptyElim fn
    | succ k =>
      change (funMap fn x).fst = i
      rw [funMap_fst]
      exact le_antisymm
        (Finset.sup'_le _ _ fun r _ ↦ le_of_eq (hx r))
        (le_trans (le_of_eq (hx 0).symm)
          (Finset.le_sup' (fun r ↦ (x r).fst) (Finset.mem_univ 0)))

@[simp, grind =] theorem mem_component_iff (i : ι) (x : PlonkaSum G f) :
    x ∈ component G f i ↔ x.fst = i := Iff.rfl

section Directed
variable [DirectedSystem G (fun _ _ h ↦ f _ _ h)]

/-- Function evaluation inside a single component agrees with the component's own `L`-structure. -/
@[simp] theorem funMap_mk' {n : ℕ} (fn : L.Functions n) (i : ι) (y : Fin n → G i) :
    funMap fn (fun r ↦ mk' (f := f) i (y r)) = mk' (f := f) i (funMap fn y) := by
  cases n with
  | zero => exact isEmptyElim fn
  | succ k =>
    let m : ι := Finset.sup' Finset.univ Finset.univ_nonempty (fun _ : Fin (k + 1) ↦ i)
    change mk' m (funMap fn (fun r ↦ f i m
      (Finset.le_sup' (fun _ : Fin (k + 1) ↦ i) (Finset.mem_univ r)) (y r))) =
      mk' i (funMap fn y)
    have hsup : m = i :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun _ : Fin (k + 1) ↦ i) (Finset.mem_univ 0))
    refine mk'_eq_mk' hsup ?_
    rw [cast_funMap fn hsup]
    congr 1
    funext r
    rw [cast_hom_apply _ hsup]
    exact DirectedSystem.map_self' (fun _ _ h ↦ f _ _ h) (y r)

/-- Natural `L`-embedding of the `i`-th component `G i` into `PlonkaSum G f`. -/
@[expose] noncomputable def incl (i : ι) : G i ↪[L] PlonkaSum G f where
  toFun := mk' i
  inj' _ _ h := mk'_inj.mp h
  map_fun' fn y := (funMap_mk' fn i y).symm
  map_rel' r _ := isEmptyElim r

@[simp, grind =] theorem incl_apply (i : ι) (x : G i) :
    incl (f := f) i x = mk' i x := rfl

/-- Isomorphism between `G i` and the component substructure `PlonkaSum.component G f i`. -/
@[expose] noncomputable def componentEquiv (i : ι) : G i ≃[L] component G f i where
  toFun x := ⟨mk' i x, rfl⟩
  invFun y := cast (congrArg G y.property) y.val.snd
  left_inv x := rfl
  right_inv y := by
    rcases y with ⟨⟨⟨j, y⟩⟩, hj⟩
    change j = i at hj
    subst hj
    rfl
  map_fun' fn y := by
    apply Subtype.ext
    change mk' i (funMap fn y) = funMap fn (fun r ↦ mk' i (y r))
    exact (funMap_mk' fn i y).symm
  map_rel' r _ := isEmptyElim r

@[simp, grind =] theorem coe_componentEquiv_apply (i : ι) (x : G i) :
    ((componentEquiv (f := f) i x : component G f i) : PlonkaSum G f) = mk' i x := rfl

@[simp] theorem componentEquiv_symm_mk' (i : ι) (x : G i) (hx : (mk' i x).fst = i := rfl) :
    (componentEquiv (f := f) i).symm ⟨mk' i x, hx⟩ = x :=
  (componentEquiv (f := f) i).left_inv x

/-- Transported transition homomorphism between component substructures for `i ≤ j`. -/
@[expose] noncomputable def componentMap {i j : ι} (h : i ≤ j) :
    component G f i →[L] component G f j :=
  ((componentEquiv j).toHom.comp (f i j h)).comp (componentEquiv i).symm.toHom

@[simp, grind =] theorem componentMap_apply {i j : ι} (h : i ≤ j) (x : component G f i) :
    ((componentMap (f := f) h x : component G f j) : PlonkaSum G f) =
      mk' j (f i j h ((componentEquiv i).symm x)) := rfl

theorem componentMap_directedSystem :
    DirectedSystem (fun i ↦ component G f i) (fun _ _ h ↦ componentMap (f := f) h) where
  map_self i x := by
    apply (componentEquiv i).symm.injective
    have h1 : componentMap (f := f) (le_refl i) x =
        componentEquiv i (f i i le_rfl ((componentEquiv i).symm x)) := rfl
    rw [h1, (componentEquiv i).symm_apply_apply, DirectedSystem.map_self' (fun _ _ h ↦ f _ _ h)]
  map_map k j i hij hjk x := by
    apply Subtype.ext
    simp only [componentMap_apply]
    have hx : (componentEquiv (f := f) j).symm (componentMap (f := f) hij x) =
        f i j hij ((componentEquiv (f := f) i).symm x) := by
      apply (componentEquiv (f := f) j).injective
      apply Subtype.ext
      rfl
    rw [hx, DirectedSystem.map_map' (fun _ _ h ↦ f _ _ h)]

end Directed

/-- Each component `PlonkaSum.component G f i` is nonempty when `G i` is nonempty. -/
theorem component_nonempty [hG : ∀ i, Nonempty (G i)] (i : ι) :
    (component G f i : Set (PlonkaSum G f)).Nonempty :=
  let ⟨x⟩ := hG i
  ⟨mk' i x, rfl⟩

/-- Distinct components of `PlonkaSum G f` are pairwise disjoint. -/
theorem pairwise_disjoint_component :
    Pairwise fun i j ↦ Disjoint (component G f i : Set (PlonkaSum G f))
      (component G f j : Set (PlonkaSum G f)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact hij ((hxi.symm).trans hxj)

/-- The union of all component substructures covers `PlonkaSum G f`. -/
theorem iUnion_component_eq_univ :
    (⋃ i : ι, (component G f i : Set (PlonkaSum G f))) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, SetLike.mem_coe, mem_component_iff, Set.mem_univ, iff_true]
  exact ⟨x.fst, rfl⟩

/-- Downward-cone substructure `Aᵢ⁺ = ⋃_{j ≤ i} Aⱼ` inside `PlonkaSum G f`. -/
@[expose] def coneSubstructure (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i →[L] G j) (i : ι) : L.Substructure (PlonkaSum G f) where
  carrier := {x : PlonkaSum G f | x.fst ≤ i}
  fun_mem {n} fn x hx := by
    cases n with
    | zero => exact isEmptyElim fn
    | succ k =>
      change (funMap fn x).fst ≤ i
      rw [funMap_fst]
      exact Finset.sup'_le _ _ fun r _ ↦ hx r

@[simp, grind =] theorem mem_coneSubstructure_iff (i : ι) (x : PlonkaSum G f) :
    x ∈ coneSubstructure G f i ↔ x.fst ≤ i := Iff.rfl

/-- Each downward cone `Aᵢ⁺` is nonempty when every component `G j` is nonempty. -/
theorem coneSubstructure_nonempty [hG : ∀ i, Nonempty (G i)] (i : ι) :
    (coneSubstructure G f i : Set (PlonkaSum G f)).Nonempty :=
  let ⟨x⟩ := hG i
  ⟨mk' i x, le_rfl⟩

/-- Every component `Aᵢ` is contained in its own downward cone `Aᵢ⁺`. -/
theorem component_le_coneSubstructure (i : ι) :
    component G f i ≤ coneSubstructure G f i :=
  fun _ hx ↦ le_of_eq hx

/-- Inclusion of downward cones characterizes the semilattice order: `Aᵢ⁺ ≤ Aⱼ⁺ ↔ i ≤ j`. -/
theorem coneSubstructure_le_iff [hG : ∀ i, Nonempty (G i)] {i j : ι} :
    coneSubstructure G f i ≤ coneSubstructure G f j ↔ i ≤ j := by
  constructor
  · intro h
    let ⟨x⟩ := hG i
    exact h (show mk' i x ∈ coneSubstructure G f i from le_rfl)
  · intro hij x hx
    exact le_trans hx hij

/-- `Aᵢ` meets `Aⱼ⁺` if and only if `i ≤ j`. -/
theorem not_disjoint_component_coneSubstructure_iff [hG : ∀ i, Nonempty (G i)] {i j : ι} :
    ¬Disjoint (component G f i : Set (PlonkaSum G f))
      (coneSubstructure G f j : Set (PlonkaSum G f)) ↔ i ≤ j := by
  rw [Set.not_disjoint_iff]
  constructor
  · rintro ⟨x, hxi, hxj⟩
    change x.fst = i at hxi
    change x.fst ≤ j at hxj
    rwa [← hxi]
  · intro hij
    let ⟨x⟩ := hG i
    exact ⟨mk' i x, rfl, hij⟩

/-- Equality of downward cones is injective in the index: `Aᵢ⁺ = Aⱼ⁺ ↔ i = j`. -/
theorem coneSubstructure_eq_iff [∀ i, Nonempty (G i)] {i j : ι} :
    coneSubstructure G f i = coneSubstructure G f j ↔ i = j := by
  constructor
  · intro h
    exact le_antisymm (coneSubstructure_le_iff.mp (le_of_eq h))
      (coneSubstructure_le_iff.mp (le_of_eq h.symm))
  · intro h; subst h; rfl

/-- Injectivity of `coneSubstructure` as a function `ι → L.Substructure (PlonkaSum G f)`. -/
theorem coneSubstructure_injective [∀ i, Nonempty (G i)] :
    Function.Injective (coneSubstructure G f) :=
  fun _ _ h ↦ coneSubstructure_eq_iff.mp h

/-- If `i` is a top element of `ι`, then `Aᵢ⁺ = ⊤`. -/
theorem coneSubstructure_eq_top_of_isTop {i : ι} (hi : IsTop i) :
    coneSubstructure G f i = ⊤ := by
  ext x
  simp [hi x.fst]

/-- When `ι` is finite and nonempty, some downward cone `Aᵢ⁺` equals the whole algebra `⊤`. -/
theorem exists_coneSubstructure_eq_top_of_finite [Finite ι] [Nonempty ι] :
    ∃ i : ι, coneSubstructure G f i = ⊤ := by
  let _ := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup' Finset.univ_nonempty id, coneSubstructure_eq_top_of_isTop ?_⟩
  intro j
  exact Finset.le_sup' id (Finset.mem_univ j)

/-- In a finite index semilattice, any nonempty finite intersection of downward cones `A_{idx r}⁺`
is itself a downward cone `Aᵢ⁺`. -/
theorem coneSubstructure_iInf_eq_of_finite [Finite ι]
    {κ : Type*} (idx : κ → ι)
    (hne : (⋂ r : κ, (coneSubstructure G f (idx r) : Set (PlonkaSum G f))).Nonempty) :
    ∃ i : ι, (⨅ r : κ, coneSubstructure G f (idx r)) = coneSubstructure G f i := by
  classical
  let _ := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ.filter fun j ↦ ∀ r : κ, j ≤ idx r
  have hS : S.Nonempty := by
    rcases hne with ⟨x, hx⟩
    rw [Set.mem_iInter] at hx
    exact ⟨x.fst, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ hx r⟩⟩
  refine ⟨S.sup' hS id, ?_⟩
  ext x
  simp only [Substructure.mem_iInf, mem_coneSubstructure_iff]
  constructor
  · intro hx
    have hmem : x.fst ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    exact Finset.le_sup' id hmem
  · intro hx r
    refine le_trans hx (Finset.sup'_le _ _ fun j hj ↦ ?_)
    exact (Finset.mem_filter.mp hj).2 r

end Structure
end PlonkaSum

/-! ### Internal Płonka Sum Decompositions -/

section Internal
variable {L : Language.{u, v}} [L.IsAlgebraic] [IsEmpty L.Constants]

/-- An internal Płonka sum decomposition of an `L`-structure `M` consists of a nonempty
join-semilattice `ι`, a family of pairwise disjoint nonempty substructures `S i ≤ M` covering `M`,
and a directed system of homomorphisms `φ h : S i →[L] S j` computing every positive-arity
operation via the join component. -/
structure IsInternalPlonkaSum {M : Type w} [L.Structure M]
    {ι : Type u₁} [SemilatticeSup ι] (S : ι → L.Substructure M)
    (φ : ∀ ⦃i j : ι⦄, i ≤ j → S i →[L] S j) : Prop where
  /-- Index join-semilattice is nonempty. -/
  nonempty_idx : Nonempty ι
  /-- Every component substructure has a nonempty carrier. -/
  nonempty_comp : ∀ i : ι, Nonempty (S i)
  /-- Distinct components are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (S i : Set M) (S j : Set M)
  /-- Components cover the carrier of `M`. -/
  iUnion_eq_univ : (⋃ i : ι, (S i : Set M)) = Set.univ
  /-- Connecting homomorphisms satisfy functoriality on `ι`. -/
  directed : DirectedSystem (fun i ↦ S i) (fun _ _ h ↦ φ h)
  /-- Operations on `M` agree with the Płonka sum formula. -/
  funMap_eq : ∀ {k : ℕ} (fn : L.Functions (k + 1)) (a : Fin (k + 1) → M)
    (idx : Fin (k + 1) → ι) (ha : ∀ r, a r ∈ S (idx r)),
    funMap fn a =
      (funMap fn (fun r ↦
        φ (Finset.le_sup' idx (Finset.mem_univ r)) ⟨a r, ha r⟩) : M)

/-- Canonical `L`-isomorphism from `PlonkaSum (fun i ↦ S i) φ` to `M` induced by an internal
Płonka sum decomposition. -/
@[expose] noncomputable def IsInternalPlonkaSum.plonkaSumEquiv {M : Type w} [L.Structure M]
    {ι : Type u₁} [SemilatticeSup ι] {S : ι → L.Substructure M}
    {φ : ∀ ⦃i j : ι⦄, i ≤ j → S i →[L] S j}
    (h : IsInternalPlonkaSum S φ) :
    PlonkaSum (fun i ↦ S i) (fun _ _ hij ↦ φ hij) ≃[L] M := by
  classical
  have := h.directed
  let idxOf : M → ι := fun a ↦
    Classical.choose (Set.mem_iUnion.mp (h.iUnion_eq_univ.symm ▸ Set.mem_univ a))
  have hidxOf : ∀ a : M, a ∈ S (idxOf a) := fun a ↦
    Classical.choose_spec (Set.mem_iUnion.mp (h.iUnion_eq_univ.symm ▸ Set.mem_univ a))
  refine
    { toFun := fun x ↦ (x.snd : M)
      invFun := fun a ↦ PlonkaSum.mk' (idxOf a) ⟨a, hidxOf a⟩
      left_inv := fun x ↦ by
        rcases x with ⟨⟨i, ⟨a, ha⟩⟩⟩
        have hia : idxOf a = i := by
          by_contra hne
          exact (Set.disjoint_left.mp (h.pairwise_disjoint hne)) (hidxOf a) ha
        exact PlonkaSum.eq_of_fst_eq hia (by
          change cast (congrArg (fun k ↦ ↥(S k)) hia) ⟨a, hidxOf a⟩ = ⟨a, ha⟩
          cases hia
          rfl)
      right_inv := fun _ ↦ rfl
      map_fun' := fun {n} fn x ↦ by
        cases n with
        | zero => exact isEmptyElim fn
        | succ k =>
          rw [PlonkaSum.funMap_eq]
          change (funMap fn (fun r ↦
            φ (Finset.le_sup' (fun r ↦ (x r).fst) (Finset.mem_univ r))
              (x r).snd) : M) =
            funMap fn (fun r ↦ ((x r).snd : M))
          exact (h.funMap_eq fn (fun r ↦ ((x r).snd : M)) (fun r ↦ (x r).fst)
            (fun r ↦ (x r).snd.property)).symm
      map_rel' := fun r _ ↦ isEmptyElim r }

@[simp, grind =] theorem IsInternalPlonkaSum.plonkaSumEquiv_apply {M : Type w} [L.Structure M]
    {ι : Type u₁} [SemilatticeSup ι] {S : ι → L.Substructure M}
    {φ : ∀ ⦃i j : ι⦄, i ≤ j → S i →[L] S j}
    (h : IsInternalPlonkaSum S φ)
    (x : PlonkaSum (fun i ↦ S i) (fun _ _ hij ↦ φ hij)) :
    h.plonkaSumEquiv x = (x.snd : M) := rfl

/-- Every `PlonkaSum G f` with nonempty components and nonempty index set admits a canonical
internal Płonka sum decomposition via `PlonkaSum.component`. -/
theorem PlonkaSum.isInternalPlonkaSum {ι : Type u₁} [SemilatticeSup ι] [Nonempty ι]
    {G : ι → Type w} [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
    {f : ∀ i j, i ≤ j → G i →[L] G j} [DirectedSystem G (fun _ _ h ↦ f _ _ h)] :
    IsInternalPlonkaSum (PlonkaSum.component G f)
      (fun _ _ hij ↦ PlonkaSum.componentMap (f := f) hij) where
  nonempty_idx := ‹Nonempty ι›
  nonempty_comp i :=
    let ⟨x, hx⟩ := PlonkaSum.component_nonempty (f := f) i
    ⟨⟨x, hx⟩⟩
  pairwise_disjoint := PlonkaSum.pairwise_disjoint_component
  iUnion_eq_univ := PlonkaSum.iUnion_component_eq_univ
  directed := PlonkaSum.componentMap_directedSystem
  funMap_eq {k} fn a idx ha := by
    have hidx : (fun r ↦ (a r).fst) = idx := funext fun r ↦ ha r
    cases hidx
    rw [PlonkaSum.funMap_eq]
    have hrhs_eq : (funMap fn (fun r ↦
        (PlonkaSum.componentMap (f := f)
          (Finset.le_sup' (fun r ↦ (a r).fst) (Finset.mem_univ r))
          ⟨a r, ha r⟩ : PlonkaSum G f))) =
        PlonkaSum.mk' (Finset.sup' Finset.univ Finset.univ_nonempty (fun r ↦ (a r).fst))
          (funMap fn (fun r ↦ f (a r).fst
            (Finset.sup' Finset.univ Finset.univ_nonempty (fun r ↦ (a r).fst))
            (Finset.le_sup' (fun r ↦ (a r).fst) (Finset.mem_univ r))
            ((PlonkaSum.componentEquiv (f := f) (a r).fst).symm ⟨a r, ha r⟩))) := by
      rw [← PlonkaSum.funMap_mk']
      congr 1
    rw [hrhs_eq]
    exact PlonkaSum.mk'_eq_mk' rfl rfl

end Internal

/-! ### Predicate `IsPlonkaSum` and Isomorphism Transfer -/

section IsPlonkaSumPred
variable (L : Language.{u, v}) [L.IsAlgebraic] [IsEmpty L.Constants]

/-- An `L`-structure `M` is a Płonka sum if it admits an internal Płonka sum decomposition
indexed by a nonempty join-semilattice in the universe of `M`. -/
@[expose] def IsPlonkaSum (M : Type w) [L.Structure M] : Prop :=
  ∃ (ι : Type w) (_ : SemilatticeSup ι) (S : ι → L.Substructure M)
    (φ : ∀ ⦃i j : ι⦄, i ≤ j → S i →[L] S j), IsInternalPlonkaSum S φ

/-- An `L`-structure `M` is a non-trivial Płonka sum if it admits an internal Płonka sum
decomposition over a join-semilattice with at least two distinct indices. -/
@[expose] def IsNontrivialPlonkaSum (M : Type w) [L.Structure M] : Prop :=
  ∃ (ι : Type w) (_ : SemilatticeSup ι) (_ : Nontrivial ι)
    (S : ι → L.Substructure M)
    (φ : ∀ ⦃i j : ι⦄, i ≤ j → S i →[L] S j), IsInternalPlonkaSum S φ

variable {L}

omit [L.IsAlgebraic] [IsEmpty L.Constants] in
/-- Every non-trivial Płonka sum is a Płonka sum. -/
theorem IsNontrivialPlonkaSum.isPlonkaSum {M : Type w} [L.Structure M]
    (h : IsNontrivialPlonkaSum L M) : IsPlonkaSum L M :=
  let ⟨ι, hsem, _, S, φ, hdec⟩ := h
  ⟨ι, hsem, S, φ, hdec⟩

@[instance_reducible]
private def transferSemilatticeSup {α : Type*} {β : Type*} [SemilatticeSup β]
    (e : α ≃ β) : SemilatticeSup α where
  le a b := e a ≤ e b
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := e.injective (le_antisymm h1 h2)
  sup a b := e.symm (e a ⊔ e b)
  le_sup_left _ _ := by simp
  le_sup_right _ _ := by simp
  sup_le _ _ _ h1 h2 := by simpa using sup_le h1 h2

private lemma isInternalPlonkaSum_of_equiv_plonkaSum_aux
    {ι : Type u₁} [SemilatticeSup ι] [Nonempty ι]
    {G : ι → Type w'} [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
    {f : ∀ i j, i ≤ j → G i →[L] G j} [DirectedSystem G (fun _ _ h ↦ f _ _ h)]
    {M : Type w} [L.Structure M] (e : PlonkaSum G f ≃[L] M) :
    ∃ (ι' : Type w) (_ : SemilatticeSup ι') (_ : ι' ≃ ι)
      (S : ι' → L.Substructure M)
      (φ : ∀ ⦃i j : ι'⦄, i ≤ j → S i →[L] S j), IsInternalPlonkaSum S φ := by
  let p : M → ι := fun a ↦ (e.symm a).fst
  have hp_surj : Function.Surjective p := fun i ↦ by
    let ⟨g⟩ := ‹∀ i, Nonempty (G i)› i
    exact ⟨e (PlonkaSum.mk' i g), by simp [p]⟩
  let qSetoid : Setoid M := Setoid.ker p
  let ι' : Type w := Quotient qSetoid
  let qMap : ι' → ι := Quotient.lift p fun _ _ h ↦ h
  have hqBij : Function.Bijective qMap := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      induction x using Quotient.ind with
      | _ a =>
        induction y using Quotient.ind with
        | _ b => exact Quotient.sound hxy
    · intro i
      obtain ⟨a, rfl⟩ := hp_surj i
      exact ⟨⟦a⟧, rfl⟩
  let eι : ι' ≃ ι := Equiv.ofBijective qMap hqBij
  let instSem : SemilatticeSup ι' := transferSemilatticeSup eι
  let _ := instSem
  let S : ι' → L.Substructure M := fun i' ↦
    (PlonkaSum.component G f (eι i')).map e.toHom
  have hmemS : ∀ i' (a : M), a ∈ S i' ↔ p a = eι i' := fun i' a ↦ by
    simp only [S, Substructure.mem_map, Equiv.coe_toHom, PlonkaSum.mem_component_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [p] using hx
    · intro ha
      exact ⟨e.symm a, ha, e.apply_symm_apply a⟩
  let eqvComp : ∀ i', G (eι i') ≃[L] S i' := fun i' ↦
    (e.toEmbedding.substructureEquivMap (PlonkaSum.component G f (eι i'))).comp
      (PlonkaSum.componentEquiv (f := f) (eι i'))
  let φ : ∀ ⦃i' j' : ι'⦄, i' ≤ j' → S i' →[L] S j' := fun i' j' h ↦
    ((eqvComp j').toHom.comp (f (eι i') (eι j') h)).comp (eqvComp i').symm.toHom
  have hS_fst : ∀ i' (x : S i'), (e.symm x).fst = eι i' := fun i' x ↦
    (hmemS i' x.val).mp x.property
  have heqv_symm : ∀ i' (x : S i'),
      (eqvComp i').symm x = cast (congrArg G (hS_fst i' x)) (e.symm x).snd := by
    intro i' x
    apply (eqvComp i').injective
    rw [(eqvComp i').apply_symm_apply]
    apply Subtype.ext
    have hmk : PlonkaSum.mk' (f := f) (eι i')
        (cast (congrArg G (hS_fst i' x)) (e.symm x).snd) = e.symm x.val := by
      apply PlonkaSum.mk'_eq (hS_fst i' x).symm
      have hcast_id : ∀ {a b : ι} (h : a = b) (y : G a),
          cast (congrArg G h.symm) (cast (congrArg G h) y) = y := fun h _ ↦ by subst h; rfl
      exact hcast_id (hS_fst i' x) (e.symm x).snd
    have hval : (eqvComp i' (cast (congrArg G (hS_fst i' x)) (e.symm x).snd) : M) =
        e (PlonkaSum.mk' (eι i') (cast (congrArg G (hS_fst i' x)) (e.symm x).snd)) := rfl
    rw [hval, hmk, e.apply_symm_apply]
  have hφ_apply : ∀ {i' j'} (hij : i' ≤ j') (x : S i'),
      (φ hij x : M) = e (PlonkaSum.mk' (eι j')
        (f (eι i') (eι j') hij ((eqvComp i').symm x))) :=
    fun _ _ ↦ rfl
  refine ⟨ι', instSem, eι, S, φ, ?_⟩
  refine
    { nonempty_idx := ⟨eι.symm (Classical.arbitrary ι)⟩
      nonempty_comp := fun i' ↦
        let ⟨g⟩ := ‹∀ i, Nonempty (G i)› (eι i')
        ⟨eqvComp i' g⟩
      pairwise_disjoint := fun i' j' hij ↦ by
        dsimp only
        rw [Set.disjoint_left]
        intro a hai haj
        rw [SetLike.mem_coe, hmemS] at hai haj
        exact hij (eι.injective ((hai.symm).trans haj))
      iUnion_eq_univ := by
        ext a
        simp only [Set.mem_iUnion, SetLike.mem_coe, hmemS, Set.mem_univ, iff_true]
        exact ⟨eι.symm (p a), by simp⟩
      directed :=
        { map_self := fun i' x ↦ by
            apply (eqvComp i').symm.injective
            have h1 : φ (le_refl i') x =
                eqvComp i' (f (eι i') (eι i') le_rfl ((eqvComp i').symm x)) := rfl
            rw [h1, (eqvComp i').symm_apply_apply,
              DirectedSystem.map_self' (fun _ _ h ↦ f _ _ h)]
          map_map := fun k' j' i' hij hjk x ↦ by
            apply Subtype.ext
            rw [hφ_apply hjk, hφ_apply (hij.trans hjk)]
            have hx : (eqvComp j').symm (φ hij x) =
                f (eι i') (eι j') hij ((eqvComp i').symm x) := by
              apply (eqvComp j').injective
              rw [(eqvComp j').apply_symm_apply]
              rfl
            rw [hx, DirectedSystem.map_map' (fun _ _ h ↦ f _ _ h)] }
      funMap_eq := fun {k} fn a idx ha ↦ by
        have hsup_eq : eι (Finset.sup' Finset.univ Finset.univ_nonempty idx) =
            Finset.sup' Finset.univ Finset.univ_nonempty (fun r ↦ (e.symm (a r)).fst) := by
          apply le_antisymm
          · have hle : Finset.sup' Finset.univ Finset.univ_nonempty idx ≤
                eι.symm (Finset.sup' Finset.univ Finset.univ_nonempty
                  (fun r ↦ (e.symm (a r)).fst)) := by
              refine Finset.sup'_le _ _ fun r _ ↦ ?_
              change eι (idx r) ≤ eι (eι.symm _)
              rw [eι.apply_symm_apply, ← (hmemS (idx r) (a r)).mp (ha r)]
              exact Finset.le_sup' (fun r ↦ (e.symm (a r)).fst) (Finset.mem_univ r)
            simpa using (show eι (Finset.sup' Finset.univ Finset.univ_nonempty idx) ≤
              eι (eι.symm (Finset.sup' Finset.univ Finset.univ_nonempty
                (fun r ↦ (e.symm (a r)).fst))) from hle)
          · refine Finset.sup'_le _ _ fun r _ ↦ ?_
            have hr : (e.symm (a r)).fst = eι (idx r) := (hmemS (idx r) (a r)).mp (ha r)
            rw [hr]
            exact Finset.le_sup' idx (Finset.mem_univ r)
        have hlhs : funMap fn a = e (funMap fn (fun r ↦ e.symm (a r))) := by
          rw [e.map_fun]
          congr 1
          funext r
          exact (e.apply_symm_apply (a r)).symm
        rw [hlhs, PlonkaSum.funMap_eq]
        have hrhs : (funMap fn (fun r ↦ φ (Finset.le_sup' idx (Finset.mem_univ r))
            ⟨a r, ha r⟩) : M) =
            e (funMap fn (fun r ↦
              (PlonkaSum.mk' (f := f) (eι (Finset.sup' Finset.univ Finset.univ_nonempty idx))
                (f (eι (idx r)) (eι (Finset.sup' Finset.univ Finset.univ_nonempty idx))
                  (Finset.le_sup' idx (Finset.mem_univ r))
                  ((eqvComp (idx r)).symm ⟨a r, ha r⟩))))) := by
          rw [e.map_fun]
          congr 1
        rw [hrhs, PlonkaSum.funMap_mk']
        congr 1
        refine PlonkaSum.mk'_eq_mk' hsup_eq.symm ?_
        have hcast : ∀ i j (h : i = j) x,
            cast (congrArg G h) (funMap fn x) =
              funMap fn (fun r ↦ cast (congrArg G h) (x r)) := fun _ _ h _ ↦ by subst h; rfl
        rw [hcast _ _ hsup_eq.symm]
        congr 1
        funext r
        have hcastf : ∀ a0 b0 c0 (h1 : a0 ≤ b0) (h2 : b0 = c0) y,
            cast (congrArg G h2) (f a0 b0 h1 y) =
              f a0 c0 (h1.trans (le_of_eq h2)) y := fun _ _ _ _ h2 _ ↦ by subst h2; rfl
        rw [hcastf _ _ _ _ hsup_eq.symm, heqv_symm (idx r) ⟨a r, ha r⟩]
        have hr : (e.symm (a r)).fst = eι (idx r) := (hmemS (idx r) (a r)).mp (ha r)
        have hcast_eq : ∀ {i₁ i₂ j : ι} (h : i₁ = i₂) (hij₁ : i₁ ≤ j) (hij₂ : i₂ ≤ j)
            (x₁ : G i₁), f i₁ j hij₁ x₁ = f i₂ j hij₂ (cast (congrArg G h) x₁) :=
          fun h _ _ _ ↦ by subst h; rfl
        exact hcast_eq hr _ _ (e.symm (a r)).snd }

/-- An `L`-structure isomorphic to an arbitrary-universe `PlonkaSum G f` satisfies
`IsPlonkaSum L M`. -/
theorem isPlonkaSum_of_equiv_plonkaSum {ι : Type u₁} [SemilatticeSup ι] [Nonempty ι]
    {G : ι → Type w'} [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
    {f : ∀ i j, i ≤ j → G i →[L] G j} [DirectedSystem G (fun _ _ h ↦ f _ _ h)]
    {M : Type w} [L.Structure M] (e : PlonkaSum G f ≃[L] M) :
    IsPlonkaSum L M :=
  let ⟨ι', hsem, _, S, φ, hdec⟩ := isInternalPlonkaSum_of_equiv_plonkaSum_aux e
  ⟨ι', hsem, S, φ, hdec⟩

/-- An `L`-structure isomorphic to a non-trivial `PlonkaSum G f` satisfies
`IsNontrivialPlonkaSum L M`. -/
theorem isNontrivialPlonkaSum_of_equiv_plonkaSum {ι : Type u₁} [SemilatticeSup ι] [Nontrivial ι]
    {G : ι → Type w'} [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
    {f : ∀ i j, i ≤ j → G i →[L] G j} [DirectedSystem G (fun _ _ h ↦ f _ _ h)]
    {M : Type w} [L.Structure M] (e : PlonkaSum G f ≃[L] M) :
    IsNontrivialPlonkaSum L M :=
  let ⟨ι', hsem, eι, S, φ, hdec⟩ := isInternalPlonkaSum_of_equiv_plonkaSum_aux e
  ⟨ι', hsem, eι.nontrivial, S, φ, hdec⟩

/-- `IsPlonkaSum` is preserved along `L`-isomorphisms. -/
theorem IsPlonkaSum.of_equiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (h : IsPlonkaSum L M) (e : M ≃[L] N) : IsPlonkaSum L N := by
  rcases h with ⟨ι, _, S, φ, hdec⟩
  let _ := hdec.nonempty_idx
  let _ := hdec.nonempty_comp
  let _ := hdec.directed
  exact isPlonkaSum_of_equiv_plonkaSum (e.comp hdec.plonkaSumEquiv)

/-- `IsNontrivialPlonkaSum` is preserved along `L`-isomorphisms. -/
theorem IsNontrivialPlonkaSum.of_equiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (h : IsNontrivialPlonkaSum L M) (e : M ≃[L] N) : IsNontrivialPlonkaSum L N := by
  rcases h with ⟨ι, _, _, S, φ, hdec⟩
  let _ := hdec.nonempty_idx
  let _ := hdec.nonempty_comp
  let _ := hdec.directed
  exact isNontrivialPlonkaSum_of_equiv_plonkaSum (e.comp hdec.plonkaSumEquiv)

/-- Equivalence invariance of `IsPlonkaSum`. -/
theorem isPlonkaSum_iff_of_equiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) : IsPlonkaSum L M ↔ IsPlonkaSum L N :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Equivalence invariance of `IsNontrivialPlonkaSum`. -/
theorem isNontrivialPlonkaSum_iff_of_equiv {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    IsNontrivialPlonkaSum L M ↔ IsNontrivialPlonkaSum L N :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

omit [L.IsAlgebraic] [IsEmpty L.Constants] in
/-- Every nonempty algebraic `L`-structure with positive-arity operations is trivially a Płonka
sum over a one-element join-semilattice. -/
theorem IsPlonkaSum.of_nonempty {M : Type w} [L.Structure M] [Nonempty M] :
    IsPlonkaSum L M := by
  refine ⟨PUnit.{w + 1}, inferInstance, fun _ ↦ ⊤, fun _ _ _ ↦ Hom.id L _, ?_⟩
  exact
    { nonempty_idx := ⟨PUnit.unit⟩
      nonempty_comp := fun _ ↦
        let ⟨m⟩ := ‹Nonempty M›
        ⟨⟨m, trivial⟩⟩
      pairwise_disjoint := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
      iUnion_eq_univ := by ext; simp
      directed := ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩
      funMap_eq := fun fn a _ _ ↦ rfl }

end IsPlonkaSumPred

/-! ### Partition Functions and Płonka's Characterization Theorem -/

section PartitionFunction
variable {L : Language.{u, v}}

/-- A binary function `f : M → M → M` is a partition function on an `L`-structure `M` if it
satisfies Płonka's axioms P1–P7: associativity, idempotence, right-commutativity, left/right
compatibility with every fundamental operation, absorption of arguments, and diagonal stability. -/
structure IsPartitionFunction (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (f : M → M → M) : Prop where
  /-- P1: `f (f a b) c = f a (f b c)`. -/
  assoc : ∀ a b c : M, f (f a b) c = f a (f b c)
  /-- P2: `f a a = a`. -/
  idem : ∀ a : M, f a a = a
  /-- P3: `f a (f b c) = f a (f c b)`. -/
  comm_right : ∀ a b c : M, f a (f b c) = f a (f c b)
  /-- P4: `f (funMap g a) b = funMap g (fun i ↦ f (a i) b)`. -/
  map_fun_left : ∀ {n : ℕ} (g : L.Functions n) (a : Fin n → M) (b : M),
    f (funMap g a) b = funMap g (fun i ↦ f (a i) b)
  /-- P5: `f b (funMap g a) = f b (funMap g (fun i ↦ f b (a i)))`. -/
  map_fun_right : ∀ {n : ℕ} (g : L.Functions n) (b : M) (a : Fin n → M),
    f b (funMap g a) = f b (funMap g (fun i ↦ f b (a i)))
  /-- P6: `f (funMap g a) (a l) = funMap g a`. -/
  absorb : ∀ {n : ℕ} (g : L.Functions n) (a : Fin n → M) (l : Fin n),
    f (funMap g a) (a l) = funMap g a
  /-- P7: `f a (funMap g (fun _ ↦ a)) = a`. -/
  diag_right : ∀ {n : ℕ} (g : L.Functions n) (a : M),
    f a (funMap g (fun _ ↦ a)) = a

/-- A partition function `f : M → M → M` is non-trivial if it differs from first projection. -/
@[expose] def IsNontrivialPartitionFunction {M : Type w} (f : M → M → M) : Prop :=
  ∃ a b : M, f a b ≠ a

/-- Definitional equality for `IsNontrivialPartitionFunction`. -/
theorem isNontrivialPartitionFunction_def {M : Type w} (f : M → M → M) :
    IsNontrivialPartitionFunction f = (∃ a b : M, f a b ≠ a) := rfl

@[simp, grind =] theorem isNontrivialPartitionFunction_iff {M : Type w} (f : M → M → M) :
    IsNontrivialPartitionFunction f ↔ ∃ a b : M, f a b ≠ a := Iff.rfl

section OfPlonkaSum
variable {ι : Type u₁} [SemilatticeSup ι]
  {G : ι → Type w} [∀ i, L.Structure (G i)]
  {f : ∀ i j, i ≤ j → G i →[L] G j}

/-- Canonical partition function `⟨i, a⟩ ↦ ⟨i ⊔ j, f i (i ⊔ j) _ a⟩` on `PlonkaSum G f`. -/
@[expose] noncomputable def plonkaPartitionFn (a b : PlonkaSum G f) : PlonkaSum G f :=
  PlonkaSum.mk' (a.fst ⊔ b.fst) (f a.fst (a.fst ⊔ b.fst) le_sup_left a.snd)

/-- Definitional equality for `plonkaPartitionFn`. -/
theorem plonkaPartitionFn_def (a b : PlonkaSum G f) :
    plonkaPartitionFn (f := f) a b =
      PlonkaSum.mk' (a.fst ⊔ b.fst) (f a.fst (a.fst ⊔ b.fst) le_sup_left a.snd) := rfl

@[simp, grind =] theorem plonkaPartitionFn_fst (a b : PlonkaSum G f) :
    (plonkaPartitionFn (f := f) a b).fst = a.fst ⊔ b.fst := rfl

private lemma cast_hom_plonka {i j k : ι} (hij : i ≤ j) (hjk : j = k) (x : G i) :
    cast (congrArg G hjk) (f i j hij x) = f i k (hij.trans (le_of_eq hjk)) x := by
  subst hjk; rfl

/-- `plonkaPartitionFn` satisfies Płonka's partition function axioms P1–P7. -/
theorem plonkaPartitionFn_isPartitionFunction [L.IsAlgebraic] [IsEmpty L.Constants]
    [DirectedSystem G (fun _ _ h ↦ f _ _ h)] :
    IsPartitionFunction L (PlonkaSum G f) (plonkaPartitionFn (f := f)) where
  assoc a b c := by
    change PlonkaSum.mk' (f := f) ((a.fst ⊔ b.fst) ⊔ c.fst)
        (f (a.fst ⊔ b.fst) ((a.fst ⊔ b.fst) ⊔ c.fst) le_sup_left
          (f a.fst (a.fst ⊔ b.fst) le_sup_left a.snd)) =
      PlonkaSum.mk' (f := f) (a.fst ⊔ (b.fst ⊔ c.fst))
        (f a.fst (a.fst ⊔ (b.fst ⊔ c.fst)) le_sup_left a.snd)
    refine PlonkaSum.mk'_eq_mk' (sup_assoc a.fst b.fst c.fst) ?_
    rw [cast_hom_plonka _ (sup_assoc a.fst b.fst c.fst)]
    exact DirectedSystem.map_map' (fun _ _ h ↦ f _ _ h) le_sup_left _ a.snd
  idem a := by
    rw [plonkaPartitionFn_def]
    refine PlonkaSum.mk'_eq (sup_idem a.fst) ?_
    rw [cast_hom_plonka _ (sup_idem a.fst)]
    exact DirectedSystem.map_self' (fun _ _ h ↦ f _ _ h) a.snd
  comm_right a b c := by
    change PlonkaSum.mk' (f := f) (a.fst ⊔ (b.fst ⊔ c.fst))
        (f a.fst (a.fst ⊔ (b.fst ⊔ c.fst)) le_sup_left a.snd) =
      PlonkaSum.mk' (f := f) (a.fst ⊔ (c.fst ⊔ b.fst))
        (f a.fst (a.fst ⊔ (c.fst ⊔ b.fst)) le_sup_left a.snd)
    have hsup : a.fst ⊔ (b.fst ⊔ c.fst) = a.fst ⊔ (c.fst ⊔ b.fst) := by rw [sup_comm b.fst c.fst]
    refine PlonkaSum.mk'_eq_mk' hsup ?_
    rw [cast_hom_plonka _ hsup]
  map_fun_left {n} g a b := by
    cases n with
    | zero => exact isEmptyElim g
    | succ k =>
      let m := Finset.sup' Finset.univ Finset.univ_nonempty (fun r ↦ (a r).fst)
      let m' := Finset.sup' Finset.univ Finset.univ_nonempty (fun r ↦ (a r).fst ⊔ b.fst)
      change PlonkaSum.mk' (f := f) (m ⊔ b.fst)
          (f m (m ⊔ b.fst) le_sup_left
            (funMap g (fun r ↦ f (a r).fst m
              (Finset.le_sup' (fun r ↦ (a r).fst) (Finset.mem_univ r)) (a r).snd))) =
        PlonkaSum.mk' (f := f) m'
          (funMap g (fun r ↦ f ((a r).fst ⊔ b.fst) m'
            (Finset.le_sup' (fun r ↦ (a r).fst ⊔ b.fst) (Finset.mem_univ r))
            (f (a r).fst ((a r).fst ⊔ b.fst) le_sup_left (a r).snd)))
      have hsup : m ⊔ b.fst = m' := by
        apply le_antisymm
        · refine sup_le (Finset.sup'_le _ _ fun r _ ↦ le_trans le_sup_left
              (Finset.le_sup' (fun r ↦ (a r).fst ⊔ b.fst) (Finset.mem_univ r)))
            (le_trans le_sup_right
              (Finset.le_sup' (fun r ↦ (a r).fst ⊔ b.fst) (Finset.mem_univ 0)))
        · exact Finset.sup'_le _ _ fun r _ ↦ sup_le
            (le_trans (Finset.le_sup' (fun r ↦ (a r).fst) (Finset.mem_univ r)) le_sup_left)
            le_sup_right
      refine PlonkaSum.mk'_eq_mk' hsup ?_
      rw [(f m (m ⊔ b.fst) le_sup_left).map_fun]
      have hcast : ∀ i j (h : i = j) (y : Fin (k + 1) → G i),
          cast (congrArg G h) (funMap g y) =
            funMap g (fun r ↦ cast (congrArg G h) (y r)) := fun _ _ h _ ↦ by subst h; rfl
      rw [hcast _ _ hsup]
      congr 1
      funext r
      dsimp only [Function.comp_apply]
      rw [cast_hom_plonka _ hsup]
      rw [DirectedSystem.map_map' (fun _ _ h ↦ f _ _ h),
        DirectedSystem.map_map' (fun _ _ h ↦ f _ _ h)]
  map_fun_right {n} g b a := by
    cases n with
    | zero => exact isEmptyElim g
    | succ k =>
      change PlonkaSum.mk' (f := f) (b.fst ⊔ (funMap g a).fst)
          (f b.fst (b.fst ⊔ (funMap g a).fst) le_sup_left b.snd) =
        PlonkaSum.mk' (f := f) (b.fst ⊔ (funMap g (fun r ↦ PlonkaSum.mk' (f := f)
            (b.fst ⊔ (a r).fst) (f b.fst (b.fst ⊔ (a r).fst) le_sup_left b.snd))).fst)
          (f b.fst (b.fst ⊔ (funMap g (fun r ↦ PlonkaSum.mk' (f := f)
            (b.fst ⊔ (a r).fst) (f b.fst (b.fst ⊔ (a r).fst) le_sup_left b.snd))).fst)
            le_sup_left b.snd)
      have hsup : b.fst ⊔ (funMap g a).fst =
          b.fst ⊔ (funMap g (fun r ↦ PlonkaSum.mk' (f := f) (b.fst ⊔ (a r).fst)
            (f b.fst (b.fst ⊔ (a r).fst) le_sup_left b.snd))).fst := by
        rw [PlonkaSum.funMap_fst, PlonkaSum.funMap_fst]
        simp only [PlonkaSum.fst_mk']
        apply le_antisymm
        · exact sup_le le_sup_left (Finset.sup'_le _ _ fun r _ ↦ le_trans le_sup_right
            (le_trans (Finset.le_sup' (fun r ↦ b.fst ⊔ (a r).fst) (Finset.mem_univ r))
              le_sup_right))
        · refine sup_le le_sup_left (Finset.sup'_le _ _ fun r _ ↦ sup_le le_sup_left ?_)
          exact le_trans (Finset.le_sup' (fun r ↦ (a r).fst) (Finset.mem_univ r)) le_sup_right
      refine PlonkaSum.mk'_eq_mk' hsup ?_
      rw [cast_hom_plonka _ hsup]
  absorb {n} g a l := by
    cases n with
    | zero => exact isEmptyElim g
    | succ k =>
      rw [plonkaPartitionFn_def]
      have hsup : (funMap g a).fst ⊔ (a l).fst = (funMap g a).fst :=
        sup_eq_left.mpr (by rw [PlonkaSum.funMap_fst]
                            exact Finset.le_sup' (fun r ↦ (a r).fst) (Finset.mem_univ l))
      refine PlonkaSum.mk'_eq hsup ?_
      rw [cast_hom_plonka _ hsup]
      exact DirectedSystem.map_self' (fun _ _ h ↦ f _ _ h) (funMap g a).snd
  diag_right {n} g a := by
    cases n with
    | zero => exact isEmptyElim g
    | succ k =>
      rw [plonkaPartitionFn_def]
      have hsup : a.fst ⊔ (funMap g (fun _ : Fin (k + 1) ↦ a)).fst = a.fst := by
        rw [PlonkaSum.funMap_fst]
        have h1 : Finset.sup' Finset.univ Finset.univ_nonempty (fun _ : Fin (k + 1) ↦ a.fst) =
            a.fst :=
          le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
            (Finset.le_sup' (fun _ : Fin (k + 1) ↦ a.fst) (Finset.mem_univ 0))
        rw [h1, sup_idem]
      refine PlonkaSum.mk'_eq hsup ?_
      rw [cast_hom_plonka _ hsup]
      exact DirectedSystem.map_self' (fun _ _ h ↦ f _ _ h) a.snd

/-- On a `PlonkaSum G f` with `[Nontrivial ι]` and nonempty components, `plonkaPartitionFn` is
non-trivial. -/
theorem plonkaPartitionFn_nontrivial [Nontrivial ι] [hG : ∀ i, Nonempty (G i)] :
    IsNontrivialPartitionFunction (plonkaPartitionFn (f := f)) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  by_cases hji : j ≤ i
  · have hneq : j ≠ j ⊔ i := by
      intro heq
      rw [sup_eq_right.mpr hji] at heq
      exact hij heq.symm
    let ⟨a⟩ := hG j
    let ⟨b⟩ := hG i
    refine ⟨PlonkaSum.mk' j a, PlonkaSum.mk' i b, fun h ↦ ?_⟩
    exact hneq (congrArg PlonkaSum.fst h).symm
  · have hneq : i ≠ i ⊔ j := by
      intro heq
      have : j ≤ i := heq ▸ le_sup_right
      exact hji this
    let ⟨a⟩ := hG i
    let ⟨b⟩ := hG j
    refine ⟨PlonkaSum.mk' i a, PlonkaSum.mk' j b, fun h ↦ ?_⟩
    exact hneq (congrArg PlonkaSum.fst h).symm

end OfPlonkaSum

section Characterization
variable {M : Type w} [L.Structure M]

private def partitionSetoid (f : M → M → M) (hf : IsPartitionFunction L M f) : Setoid M where
  r a b := f a b = a ∧ f b a = b
  iseqv :=
    ⟨fun a ↦ ⟨hf.idem a, hf.idem a⟩,
     fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩,
     fun {a b c} ⟨hab, hba⟩ ⟨hbc, hcb⟩ ↦
       ⟨calc f a c = f (f a b) c := by rw [hab]
           _ = f a (f b c) := hf.assoc a b c
           _ = f a b := by rw [hbc]
           _ = a := hab,
        calc f c a = f (f c b) a := by rw [hcb]
           _ = f c (f b a) := hf.assoc c b a
           _ = f c b := by rw [hba]
           _ = c := hcb⟩⟩

private lemma partitionSetoid_le_congr {f : M → M → M} (hf : IsPartitionFunction L M f)
    {a a' b b' : M} (ha : (partitionSetoid f hf).r a a') (hb : (partitionSetoid f hf).r b b') :
    f b a = b → f b' a' = b' := by
  intro hba
  have h1 : f b a' = b := by
    calc f b a' = f (f b a) a' := by rw [hba]
      _ = f b (f a a') := hf.assoc b a a'
      _ = f b a := by rw [ha.1]
      _ = b := hba
  calc f b' a' = f (f b' b) a' := by rw [hb.2]
    _ = f b' (f b a') := hf.assoc b' b a'
    _ = f b' b := by rw [h1]
    _ = b' := hb.2

private lemma partitionSetoid_sup_right_eq {f : M → M → M} (hf : IsPartitionFunction L M f)
    (a b : M) : f (f a b) a = f a b := by
  calc f (f a b) a = f a (f b a) := hf.assoc a b a
    _ = f a (f a b) := hf.comm_right a b a
    _ = f (f a a) b := (hf.assoc a a b).symm
    _ = f a b := by rw [hf.idem a]

private lemma partitionSetoid_sup_congr {f : M → M → M} (hf : IsPartitionFunction L M f)
    {a a' b b' : M} (ha : (partitionSetoid f hf).r a a') (hb : (partitionSetoid f hf).r b b') :
    (partitionSetoid f hf).r (f a b) (f a' b') := by
  have step : ∀ u u' v v' : M, (partitionSetoid f hf).r u u' →
      (partitionSetoid f hf).r v v' → f (f u v) (f u' v') = f u v := by
    intro u u' v v' hu hv
    have hu' : f (f u v) u' = f u v := by
      calc f (f u v) u' = f u (f v u') := hf.assoc u v u'
        _ = f u (f u' v) := hf.comm_right u v u'
        _ = f (f u u') v := (hf.assoc u u' v).symm
        _ = f u v := by rw [hu.1]
    have hv' : f (f u v) v' = f u v := by
      calc f (f u v) v' = f u (f v v') := hf.assoc u v v'
        _ = f u v := by rw [hv.1]
    calc f (f u v) (f u' v') = f (f (f u v) u') v' := (hf.assoc _ u' v').symm
      _ = f (f u v) v' := by rw [hu']
      _ = f u v := hv'
  exact ⟨step a a' b b' ha hb, step a' a b' b ⟨ha.2, ha.1⟩ ⟨hb.2, hb.1⟩⟩

@[instance_reducible]
private def partitionSemilattice (f : M → M → M) (hf : IsPartitionFunction L M f) :
    SemilatticeSup (Quotient (partitionSetoid f hf)) :=
  let _ := partitionSetoid f hf
  { le := Quotient.lift₂ (fun a b ↦ f b a = b) fun _ _ _ _ ha hb ↦
      propext ⟨partitionSetoid_le_congr hf ha hb,
        partitionSetoid_le_congr hf ⟨ha.2, ha.1⟩ ⟨hb.2, hb.1⟩⟩
    le_refl := fun q ↦ by
      induction q using Quotient.ind with
      | _ a => exact hf.idem a
    le_trans := fun q₁ q₂ q₃ h12 h23 ↦ by
      induction q₁ using Quotient.ind with
      | _ a =>
        induction q₂ using Quotient.ind with
        | _ b =>
          induction q₃ using Quotient.ind with
          | _ c =>
            change f b a = b at h12
            change f c b = c at h23
            change f c a = c
            calc f c a = f (f c b) a := by rw [h23]
              _ = f c (f b a) := hf.assoc c b a
              _ = f c b := by rw [h12]
              _ = c := h23
    le_antisymm := fun q₁ q₂ h12 h21 ↦ by
      induction q₁ using Quotient.ind with
      | _ a =>
        induction q₂ using Quotient.ind with
        | _ b => exact Quotient.sound ⟨h21, h12⟩
    sup := Quotient.lift₂ (fun a b ↦ Quotient.mk (partitionSetoid f hf) (f a b))
      fun _ _ _ _ ha hb ↦ Quotient.sound (partitionSetoid_sup_congr hf ha hb)
    le_sup_left := fun q₁ q₂ ↦ by
      induction q₁ using Quotient.ind with
      | _ a =>
        induction q₂ using Quotient.ind with
        | _ b => exact partitionSetoid_sup_right_eq hf a b
    le_sup_right := fun q₁ q₂ ↦ by
      induction q₁ using Quotient.ind with
      | _ a =>
        induction q₂ using Quotient.ind with
        | _ b =>
          change f (f a b) b = f a b
          rw [hf.assoc a b b, hf.idem b]
    sup_le := fun q₁ q₂ q₃ h13 h23 ↦ by
      induction q₁ using Quotient.ind with
      | _ a =>
        induction q₂ using Quotient.ind with
        | _ b =>
          induction q₃ using Quotient.ind with
          | _ c =>
            change f c a = c at h13
            change f c b = c at h23
            change f c (f a b) = c
            calc f c (f a b) = f (f c a) b := (hf.assoc c a b).symm
              _ = f c b := by rw [h13]
              _ = c := h23 }

private lemma partitionMap_wellDefined {f : M → M → M} (hf : IsPartitionFunction L M f)
    {x b b' : M} (hx : f b x = b) (hb : (partitionSetoid f hf).r b b') :
    f x b = f x b' := by
  have hxb' : (partitionSetoid f hf).r (f x b') b' := by
    have hb'x : f b' x = b' := by
      calc f b' x = f (f b' b) x := by rw [hb.2]
        _ = f b' (f b x) := hf.assoc b' b x
        _ = f b' b := by rw [hx]
        _ = b' := hb.2
    refine ⟨by rw [hf.assoc x b' b', hf.idem b'], ?_⟩
    calc f b' (f x b') = f b' (f b' x) := hf.comm_right b' x b'
      _ = f (f b' b') x := (hf.assoc b' b' x).symm
      _ = f b' x := by rw [hf.idem b']
      _ = b' := hb'x
  have hxb : f (f x b') b = f x b' := by
    calc f (f x b') b = f (f (f x b') b') b := by rw [hxb'.1]
      _ = f (f x b') (f b' b) := hf.assoc _ b' b
      _ = f (f x b') b' := by rw [hb.2]
      _ = f x b' := hxb'.1
  calc f x b = f x (f b b') := by rw [hb.1]
    _ = f x (f b' b) := hf.comm_right x b b'
    _ = f (f x b') b := (hf.assoc x b' b).symm
    _ = f x b' := hxb

private def partitionSubstructure [IsEmpty L.Constants]
    (f : M → M → M) (hf : IsPartitionFunction L M f)
    (q : Quotient (partitionSetoid f hf)) : L.Substructure M where
  carrier := {a : M | Quotient.mk (partitionSetoid f hf) a = q}
  fun_mem {n} g x hx := by
    cases n with
    | zero => exact isEmptyElim g
    | succ k =>
      change Quotient.mk (partitionSetoid f hf) (funMap g x) = q
      rw [← hx 0]
      apply Quotient.sound
      have hrel : ∀ r : Fin (k + 1), (partitionSetoid f hf).r (x r) (x 0) := fun r ↦
        Quotient.exact ((hx r).trans (hx 0).symm)
      refine ⟨?_, ?_⟩
      · rw [hf.map_fun_left g x (x 0)]
        congr 1
        funext r
        exact (hrel r).1
      · rw [hf.map_fun_right g (x 0) x]
        have harg : (fun r ↦ f (x 0) (x r)) = fun _ ↦ x 0 :=
          funext fun r ↦ (hrel r).2
        rw [harg, hf.diag_right g (x 0)]

private noncomputable def partitionHom [L.IsAlgebraic] [IsEmpty L.Constants]
    (f : M → M → M) (hf : IsPartitionFunction L M f)
    {i j : Quotient (partitionSetoid f hf)}
    (hij : (partitionSemilattice f hf).le i j) :
    partitionSubstructure f hf i →[L] partitionSubstructure f hf j where
  toFun x := ⟨f x.val (Quotient.out j), by
    change Quotient.mk (partitionSetoid f hf) (f x.val (Quotient.out j)) = j
    trans Quotient.mk (partitionSetoid f hf) (Quotient.out j)
    · apply Quotient.sound
      have hxj : f (Quotient.out j) x.val = Quotient.out j := by
        have hi : Quotient.mk (partitionSetoid f hf) x.val = i := x.property
        have h1 : (partitionSemilattice f hf).le
            (Quotient.mk (partitionSetoid f hf) x.val)
            (Quotient.mk (partitionSetoid f hf) (Quotient.out j)) := by
          rw [hi, Quotient.out_eq]
          exact hij
        exact h1
      refine ⟨by rw [hf.assoc x.val (Quotient.out j) (Quotient.out j), hf.idem (Quotient.out j)],
        ?_⟩
      calc f (Quotient.out j) (f x.val (Quotient.out j))
          = f (Quotient.out j) (f (Quotient.out j) x.val) := hf.comm_right _ x.val _
        _ = f (f (Quotient.out j) (Quotient.out j)) x.val := (hf.assoc _ _ x.val).symm
        _ = f (Quotient.out j) x.val := by rw [hf.idem]
        _ = Quotient.out j := hxj
    · exact Quotient.out_eq j⟩
  map_fun' {n} g y := by
    apply Subtype.ext
    change f (funMap g fun r ↦ (y r : M)) (Quotient.out j) =
      funMap g fun r ↦ f (y r : M) (Quotient.out j)
    exact hf.map_fun_left g (fun r ↦ (y r : M)) (Quotient.out j)
  map_rel' r _ := isEmptyElim r

private lemma partitionInternalPlonkaSum [L.IsAlgebraic] [IsEmpty L.Constants]
    (hm : Nonempty M) (f : M → M → M) (hf : IsPartitionFunction L M f) :
    @IsInternalPlonkaSum L M _ (Quotient (partitionSetoid f hf)) (partitionSemilattice f hf)
      (partitionSubstructure f hf) (fun _ _ hij ↦ partitionHom f hf hij) := by
  let _ := partitionSemilattice f hf
  let ⟨m₀⟩ := hm
  refine
    { nonempty_idx := ⟨Quotient.mk (partitionSetoid f hf) m₀⟩
      nonempty_comp := fun q ↦ by
        induction q using Quotient.ind with
        | _ a => exact ⟨⟨a, rfl⟩⟩
      pairwise_disjoint := fun i j hij ↦ by
        intro s hs1 hs2 x hxs
        have hxi : x ∈ partitionSubstructure f hf i := hs1 hxs
        have hxj : x ∈ partitionSubstructure f hf j := hs2 hxs
        exact False.elim (hij ((hxi.symm).trans hxj))
      iUnion_eq_univ := by
        ext a
        simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
        exact ⟨Quotient.mk (partitionSetoid f hf) a, rfl⟩
      directed :=
        { map_self := fun i x ↦ by
            apply Subtype.ext
            change f x.val (Quotient.out i) = x.val
            have hrel : (partitionSetoid f hf).r x.val (Quotient.out i) :=
              Quotient.exact (x.property.trans (Quotient.out_eq i).symm)
            exact hrel.1
          map_map := fun k j i hij hjk x ↦ by
            apply Subtype.ext
            change f (f x.val (Quotient.out j)) (Quotient.out k) = f x.val (Quotient.out k)
            have hcb : f (Quotient.out k) (Quotient.out j) = Quotient.out k := by
              have hle : (partitionSemilattice f hf).le
                  (Quotient.mk (partitionSetoid f hf) (Quotient.out j))
                  (Quotient.mk (partitionSetoid f hf) (Quotient.out k)) := by
                rw [Quotient.out_eq, Quotient.out_eq]
                exact hjk
              exact hle
            have hxc : f (Quotient.out k) x.val = Quotient.out k := by
              have hx : Quotient.mk (partitionSetoid f hf) x.val = i := x.property
              have hle : (partitionSemilattice f hf).le
                  (Quotient.mk (partitionSetoid f hf) x.val)
                  (Quotient.mk (partitionSetoid f hf) (Quotient.out k)) := by
                rw [hx, Quotient.out_eq]
                exact hij.trans hjk
              exact hle
            have hfxc : f (f x.val (Quotient.out k)) (Quotient.out j) =
              f x.val (Quotient.out k) := by
              have hrel : (partitionSetoid f hf).r (f x.val (Quotient.out k)) (Quotient.out k) :=
                ⟨by rw [hf.assoc x.val (Quotient.out k) (Quotient.out k), hf.idem], by
                  calc f (Quotient.out k) (f x.val (Quotient.out k))
                      = f (Quotient.out k) (f (Quotient.out k) x.val) := hf.comm_right _ x.val _
                    _ = f (f (Quotient.out k) (Quotient.out k)) x.val := (hf.assoc _ _ x.val).symm
                    _ = f (Quotient.out k) x.val := by rw [hf.idem]
                    _ = Quotient.out k := hxc⟩
              calc f (f x.val (Quotient.out k)) (Quotient.out j)
                  = f (f (f x.val (Quotient.out k)) (Quotient.out k)) (Quotient.out j) := by
                    rw [hrel.1]
                _ = f (f x.val (Quotient.out k)) (f (Quotient.out k) (Quotient.out j)) :=
                    hf.assoc _ _ _
                _ = f (f x.val (Quotient.out k)) (Quotient.out k) := by rw [hcb]
                _ = f x.val (Quotient.out k) := hrel.1
            calc f (f x.val (Quotient.out j)) (Quotient.out k)
                = f x.val (f (Quotient.out j) (Quotient.out k)) := hf.assoc x.val _ _
              _ = f x.val (f (Quotient.out k) (Quotient.out j)) := hf.comm_right x.val _ _
              _ = f (f x.val (Quotient.out k)) (Quotient.out j) := (hf.assoc x.val _ _).symm
              _ = f x.val (Quotient.out k) := hfxc }
      funMap_eq := fun {k} fn a idx ha ↦ by
        have hidx : ∀ r, Quotient.mk (partitionSetoid f hf) (a r) = idx r := ha
        have hsup_eq : Finset.sup' Finset.univ Finset.univ_nonempty idx =
            Quotient.mk (partitionSetoid f hf) (funMap fn a) := by
          apply le_antisymm
          · refine Finset.sup'_le _ _ fun r _ ↦ ?_
            rw [← hidx r]
            exact hf.absorb fn a r
          · let z : M := Quotient.out (Finset.sup' Finset.univ Finset.univ_nonempty idx)
            have hz : Quotient.mk (partitionSetoid f hf) z =
                Finset.sup' Finset.univ Finset.univ_nonempty idx := Quotient.out_eq _
            rw [← hz]
            change f z (funMap fn a) = z
            rw [hf.map_fun_right fn z a]
            have hfa : (fun r ↦ f z (a r)) = fun _ ↦ z := by
              funext r
              have hr : (partitionSemilattice f hf).le
                  (Quotient.mk (partitionSetoid f hf) (a r))
                  (Quotient.mk (partitionSetoid f hf) z) := by
                rw [hidx r, hz]
                exact Finset.le_sup' idx (Finset.mem_univ r)
              exact hr
            rw [hfa, hf.diag_right fn z]
        have hrhs : (funMap fn (fun r ↦
            partitionHom f hf (Finset.le_sup' idx (Finset.mem_univ r)) ⟨a r, ha r⟩) : M) =
            funMap fn (fun r ↦ f (a r) (funMap fn a)) := by
          congr 1
          funext r
          change f (a r) (Quotient.out (Finset.sup' Finset.univ Finset.univ_nonempty idx)) =
            f (a r) (funMap fn a)
          let z := Quotient.out (Finset.sup' Finset.univ Finset.univ_nonempty idx)
          have hzb : (partitionSetoid f hf).r z (funMap fn a) :=
            Quotient.exact ((Quotient.out_eq _).trans hsup_eq)
          have haz : f z (a r) = z := by
            have hr : (partitionSemilattice f hf).le
                (Quotient.mk (partitionSetoid f hf) (a r))
                (Quotient.mk (partitionSetoid f hf) z) := by
              rw [hidx r, Quotient.out_eq]
              exact Finset.le_sup' idx (Finset.mem_univ r)
            exact hr
          exact partitionMap_wellDefined hf haz hzb
        rw [hrhs, ← hf.map_fun_left fn a (funMap fn a), hf.idem (funMap fn a)] }

private lemma transportedPartitionFn_isPartitionFunction [L.IsAlgebraic] [IsEmpty L.Constants]
    {ι : Type w} [SemilatticeSup ι] {S : ι → L.Substructure M}
    {φ : ∀ ⦃i j : ι⦄, i ≤ j → S i →[L] S j} (hdec : IsInternalPlonkaSum S φ) :
    let _ := hdec.nonempty_idx
    let _ := hdec.nonempty_comp
    let _ := hdec.directed
    IsPartitionFunction L M
      (fun a b ↦ hdec.plonkaSumEquiv (plonkaPartitionFn
        (hdec.plonkaSumEquiv.symm a) (hdec.plonkaSumEquiv.symm b))) := by
  let _ := hdec.nonempty_idx
  let _ := hdec.nonempty_comp
  let _ := hdec.directed
  set e := hdec.plonkaSumEquiv
  have hps := plonkaPartitionFn_isPartitionFunction
    (G := fun i ↦ S i) (f := fun _ _ hij ↦ φ hij)
  exact
    { assoc := fun a b c ↦ by rw [e.symm_apply_apply, e.symm_apply_apply, hps.assoc]
      idem := fun a ↦ by rw [hps.idem, e.apply_symm_apply]
      comm_right := fun a b c ↦ by rw [e.symm_apply_apply, e.symm_apply_apply, hps.comm_right]
      map_fun_left := fun g a b ↦ by rw [e.symm.map_fun, hps.map_fun_left, e.map_fun]; rfl
      map_fun_right := fun g b a ↦ by
        rw [e.symm.map_fun, e.symm.map_fun]
        congr 1
        have h1 : (fun i ↦ e.symm (e (plonkaPartitionFn (e.symm b) (e.symm (a i))))) =
            fun i ↦ plonkaPartitionFn (e.symm b) (e.symm (a i)) :=
          funext fun _ ↦ e.symm_apply_apply _
        change plonkaPartitionFn (e.symm b) (funMap g (fun i ↦ e.symm (a i))) =
          plonkaPartitionFn (e.symm b) (funMap g (fun i ↦ e.symm (e (plonkaPartitionFn
            (e.symm b) (e.symm (a i))))))
        rw [h1]
        exact hps.map_fun_right g (e.symm b) (fun i ↦ e.symm (a i))
      absorb := fun g a l ↦ by
        calc e (plonkaPartitionFn (e.symm (funMap g a)) (e.symm (a l)))
            = e (plonkaPartitionFn (funMap g (fun r ↦ e.symm (a r))) (e.symm (a l))) := by
              rw [e.symm.map_fun]; rfl
          _ = e (funMap g (fun r ↦ e.symm (a r))) :=
              congrArg e (hps.absorb g (fun r ↦ e.symm (a r)) l)
          _ = funMap g a := by rw [e.map_fun]; congr 1
      diag_right := fun g a ↦ by
        calc e (plonkaPartitionFn (e.symm a) (e.symm (funMap g (fun _ ↦ a))))
            = e (plonkaPartitionFn (e.symm a) (funMap g (fun _ ↦ e.symm a))) := by
              rw [e.symm.map_fun]; rfl
          _ = e (e.symm a) := congrArg e (hps.diag_right g (e.symm a))
          _ = a := e.apply_symm_apply a }

/-- Płonka's characterization theorem (1967): an algebraic structure with positive-arity operations
is a Płonka sum if and only if it admits a partition function. -/
theorem isPlonkaSum_iff_exists_isPartitionFunction [L.IsAlgebraic] [IsEmpty L.Constants]
    [Nonempty M] :
    IsPlonkaSum L M ↔ ∃ f : M → M → M, IsPartitionFunction L M f := by
  constructor
  · rintro ⟨ι, _, S, φ, hdec⟩
    let _ := hdec.nonempty_idx
    let _ := hdec.nonempty_comp
    let _ := hdec.directed
    let e := hdec.plonkaSumEquiv
    exact ⟨fun a b ↦ e (plonkaPartitionFn (e.symm a) (e.symm b)),
      transportedPartitionFn_isPartitionFunction hdec⟩
  · rintro ⟨f, hf⟩
    exact ⟨Quotient (partitionSetoid f hf), partitionSemilattice f hf,
      partitionSubstructure f hf, fun _ _ hij ↦ partitionHom f hf hij,
      partitionInternalPlonkaSum ‹Nonempty M› f hf⟩

/-- Non-trivial version of Płonka's characterization theorem: an algebraic structure with
positive-arity operations is a non-trivial Płonka sum if and only if it admits a non-trivial
partition function. -/
theorem isNontrivialPlonkaSum_iff_exists_nontrivial_isPartitionFunction
    [L.IsAlgebraic] [IsEmpty L.Constants] :
    IsNontrivialPlonkaSum L M ↔
      ∃ f : M → M → M, IsPartitionFunction L M f ∧ IsNontrivialPartitionFunction f := by
  constructor
  · rintro ⟨ι, _, _, S, φ, hdec⟩
    let _ := hdec.nonempty_idx
    let _ := hdec.nonempty_comp
    let _ := hdec.directed
    let e := hdec.plonkaSumEquiv
    refine ⟨fun a b ↦ e (plonkaPartitionFn (e.symm a) (e.symm b)),
      transportedPartitionFn_isPartitionFunction hdec, ?_⟩
    obtain ⟨a, b, hab⟩ := plonkaPartitionFn_nontrivial
      (G := fun i ↦ S i) (f := fun _ _ hij ↦ φ hij)
    refine ⟨e a, e b, fun h ↦ hab (e.injective ?_)⟩
    simpa using h
  · rintro ⟨f, hf, a, b, hab⟩
    refine ⟨Quotient (partitionSetoid f hf), partitionSemilattice f hf, ?_,
      partitionSubstructure f hf, fun _ _ hij ↦ partitionHom f hf hij,
      partitionInternalPlonkaSum ⟨a⟩ f hf⟩
    refine ⟨⟨Quotient.mk (partitionSetoid f hf) a,
      Quotient.mk (partitionSetoid f hf) (f a b), fun heq ↦ hab ?_⟩⟩
    have hrel : (partitionSetoid f hf).r a (f a b) := Quotient.exact heq
    have haab : f a (f a b) = f a b := by
      calc f a (f a b) = f (f a a) b := (hf.assoc a a b).symm
        _ = f a b := by rw [hf.idem a]
    exact haab.symm.trans hrel.1

end Characterization

end PartitionFunction

/-! ### Base-Case and Sharpness Witnesses -/

section Witnesses

/-- Binary algebraic language with a single binary operation symbol and no constants or
relations. -/
@[expose] def zmod2AddLanguage : Language.{0, 0} where
  Functions n := if n = 2 then PUnit else Empty
  Relations _ := Empty

instance : zmod2AddLanguage.IsAlgebraic := fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance : IsEmpty zmod2AddLanguage.Constants := inferInstanceAs (IsEmpty Empty)

/-- Binary addition structure on `ZMod 2` in `zmod2AddLanguage`. -/
local instance instZMod2AddStructure : zmod2AddLanguage.Structure (ZMod 2) where
  funMap {n} _ x :=
    match n with
    | 2 => x 0 + x 1
    | _ => 0

private lemma zmod2_funMap_apply (x y : ZMod 2) :
    funMap (M := ZMod 2) (L := zmod2AddLanguage) (n := 2) PUnit.unit ![x, y] = x + y := rfl

private lemma zmod2_funMap_const (x : ZMod 2) :
    funMap (M := ZMod 2) (L := zmod2AddLanguage) (n := 2) PUnit.unit (fun _ ↦ x) = 0 := by
  change x + x = 0
  fin_cases x <;> decide

/-- `(ZMod 2, +)` is a trivial Płonka sum over a one-element join-semilattice. -/
theorem zmod2Add_isPlonkaSum : IsPlonkaSum zmod2AddLanguage (ZMod 2) :=
  IsPlonkaSum.of_nonempty

/-- `(ZMod 2, +)` has no non-trivial Płonka sum decomposition (witnessing that non-triviality is
strictly stronger than `IsPlonkaSum`). -/
theorem not_zmod2Add_isNontrivialPlonkaSum : ¬IsNontrivialPlonkaSum zmod2AddLanguage (ZMod 2) := by
  rw [isNontrivialPlonkaSum_iff_exists_nontrivial_isPartitionFunction]
  rintro ⟨f, hf, a, b, hab⟩
  have hfa0 : ∀ x : ZMod 2, f x 0 = x := fun x ↦ by
    have h := hf.diag_right (n := 2) PUnit.unit x
    rwa [zmod2_funMap_const] at h
  have h01 : f (0 : ZMod 2) 1 = 0 := by
    have h := hf.absorb (n := 2) PUnit.unit ![1, 1] 0
    rw [zmod2_funMap_apply] at h
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    simpa [h11] using h
  have hfb : f a b = a := by
    fin_cases a <;> fin_cases b
    · exact hf.idem 0
    · exact h01
    · exact hfa0 1
    · exact hf.idem 1
  exact hab hfb

/-- Two-component Płonka sum over `Fin 2` (with `0 ≤ 1`) of two copies of `(ZMod 2, +)` connected
by the identity homomorphism, witnessing `IsNontrivialPlonkaSum`. -/
theorem boolTwoPlonkaSum_isNontrivialPlonkaSum :
    IsNontrivialPlonkaSum zmod2AddLanguage
      (PlonkaSum (L := zmod2AddLanguage) (ι := Fin 2)
        (fun _ ↦ ZMod 2) (fun _ _ _ ↦ Hom.id zmod2AddLanguage (ZMod 2))) := by
  let _ : DirectedSystem (fun _ : Fin 2 ↦ ZMod 2)
      (fun (_ _ : Fin 2) (_ : _) ↦ Hom.id zmod2AddLanguage (ZMod 2)) :=
    ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩
  exact isNontrivialPlonkaSum_of_equiv_plonkaSum (Equiv.refl _ _)

end Witnesses

end FirstOrder.Language
