module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.LinearAlgebra.Projectivization.AffineChart
public import TauCeti.RingTheory.GradedAlgebra.Quotient

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Reindex
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Graph-Parameterized Projective Toric Evaluation Codes

Develops the projective torus $\mathbb{T}^\iota \subseteq \mathbb{P}(F^\iota)$,
graph-parameterized projective toric subsets $X_G \subseteq \mathbb{T}^{E_G}$, projective
evaluation codes of homogeneous degree-$d$ polynomials on subsets $X \subseteq U_{i_0}$, coordinate
and ordering invariance, the homogeneous vanishing ideal and Hilbert function dimension formula, the
exact cardinality formula for $X_G$ over $\mathbb{F}_q$ in terms of vertex count $n$, connected
component count $b_0(G)$, non-bipartite component count $\gamma$, and the parity of $q$, together
with concrete examples.

## Main declarations

* **Projective torus**: `InformationTheory.projectiveTorus`,
  `InformationTheory.projectiveTorus_def`, `InformationTheory.mem_projectiveTorus_iff`,
  `InformationTheory.mk_mem_projectiveTorus_iff`,
  `InformationTheory.projectiveTorus_eq_iInter_affineOpen`,
  `InformationTheory.projectiveTorusOfUnits`, `InformationTheory.projectiveTorusOfUnits_def`,
  `InformationTheory.projectiveTorusOfUnits_mem`,
  `InformationTheory.projectiveTorusOfUnits_surjective`,
  `InformationTheory.projectiveTorusOfUnits_eq_iff`, `InformationTheory.natCard_projectiveTorus`.
* **Graph-parameterized toric subset**: `InformationTheory.edgeMonomialValue`,
  `InformationTheory.edgeMonomialValue_def`, `InformationTheory.edgeMonomialValue_mk`,
  `InformationTheory.graphToricPoint`, `InformationTheory.graphToricPoint_def`,
  `InformationTheory.graphToricPoint_mem_projectiveTorus`,
  `InformationTheory.graphToricPoint_eq_iff`,
  `InformationTheory.graphToricSubset`, `InformationTheory.graphToricSubset_def`,
  `InformationTheory.mem_graphToricSubset_iff`,
  `InformationTheory.graphToricPoint_mem_graphToricSubset`,
  `InformationTheory.graphToricSubset_subset_projectiveTorus`,
  `InformationTheory.graphToricSubset_eq_empty_of_isEmpty`.
* **Projective evaluation codes**: `InformationTheory.projHomogEval`,
  `InformationTheory.projHomogEval_def`, `InformationTheory.projHomogEval_mk`,
  `InformationTheory.projHomogEval_eq_zero_iff`, `InformationTheory.projEvalLinearMap`,
  `InformationTheory.projEvalLinearMap_def`, `InformationTheory.projEvalLinearMap_apply`,
  `InformationTheory.projEvalCode`, `InformationTheory.projEvalCode_def`,
  `InformationTheory.mem_projEvalCode_iff`.
* **Order and reference-coordinate invariance**:
  `InformationTheory.isPermutationEquivalent_projEvalCode_equiv`,
  `InformationTheory.isMonomialEquivalent_projEvalCode_ref`,
  `InformationTheory.isPermutationEquivalent_projEvalCode_relabel`,
  `InformationTheory.isMonomialEquivalent_projEvalCode_relabel`,
  `InformationTheory.finrank_projEvalCode_eq_of_ref`,
  `InformationTheory.hammingMinDist_projEvalCode_eq_of_ref`.
* **Projective vanishing ideal and Hilbert function dimension**:
  `InformationTheory.projectiveVanishingIdeal`, `InformationTheory.projectiveVanishingIdeal_def`,
  `InformationTheory.projectiveVanishingIdeal_isHomogeneous`,
  `InformationTheory.mem_ker_projEvalLinearMap_iff`, `InformationTheory.projEvalCodeQuotientEquiv`,
  `InformationTheory.finrank_projEvalCode_eq_finrank_quotientPiece`.
* **Graph toric cardinality formula**: `InformationTheory.nonBipartiteComponentCount`,
  `InformationTheory.nonBipartiteComponentCount_def`,
  `InformationTheory.natCard_graphToricSubset_of_nonBipartiteCount_eq_zero`,
  `InformationTheory.natCard_graphToricSubset_of_even`,
  `InformationTheory.natCard_graphToricSubset_of_odd`,
  `InformationTheory.natCard_graphToricSubset_eq_div_of_odd`.
* **Concrete examples**:
  `InformationTheory.natCard_projectiveTorus_fin_three_zmod_three`,
  `InformationTheory.natCard_graphToricSubset_cycleGraph_four_zmod_three`,
  `InformationTheory.natCard_graphToricSubset_cycleGraph_three_zmod_three`,
  `InformationTheory.finrank_projEvalCode_projectiveTorus_fin_three_zmod_three`.

## References

* Eduardo Camps-Moreno, Jorge Neves, Eliseo Sarmiento, *The minimum distance of a parameterized
  code over an even cycle*, arXiv:2403.05445 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace InformationTheory

open TauCeti

/-! ### 1. Projective torus -/

section ProjectiveTorus

/-- The projective torus $\mathbb{T}^\iota \subseteq \mathbb{P}(F^\iota)$, consisting of all
projective points whose homogeneous coordinates are all nonzero. -/
def projectiveTorus (F ι : Type*) [Field F] : Set (ℙ F (ι → F)) :=
  ⋂ i, Projectivization.affineOpen i

/-- Definitional formula for `InformationTheory.projectiveTorus`. -/
theorem projectiveTorus_def (F ι : Type*) [Field F] :
    projectiveTorus F ι = ⋂ i, Projectivization.affineOpen i :=
  (rfl)

/-- Intersection-of-charts characterization of `InformationTheory.projectiveTorus`. -/
theorem projectiveTorus_eq_iInter_affineOpen (F ι : Type*) [Field F] :
    projectiveTorus F ι = ⋂ i, Projectivization.affineOpen i :=
  (rfl)

/-- A projective point lies in the projective torus iff every entry of its chosen representative
is nonzero. -/
theorem mem_projectiveTorus_iff {F ι : Type*} [Field F] {P : ℙ F (ι → F)} :
    P ∈ projectiveTorus F ι ↔ ∀ i, P.rep i ≠ 0 := by
  simp [projectiveTorus_def, Projectivization.mem_affineOpen_iff]

/-- A projective point `[v]` lies in the projective torus iff every coordinate of `v` is nonzero. -/
theorem mk_mem_projectiveTorus_iff {F ι : Type*} [Field F] (v : ι → F) (hv : v ≠ 0) :
    Projectivization.mk F v hv ∈ projectiveTorus F ι ↔ ∀ i, v i ≠ 0 := by
  simp [projectiveTorus_def]

/-- The projective torus is contained in every standard affine open. -/
theorem projectiveTorus_subset_affineOpen {F ι : Type*} [Field F] (i : ι) :
    projectiveTorus F ι ⊆ Projectivization.affineOpen i :=
  Set.iInter_subset _ i

/-- The point of `ℙ F (ι → F)` defined by a tuple of nonzero scalars `u : ι → Fˣ`, when `ι` is
nonempty. -/
def projectiveTorusOfUnits (F ι : Type*) [Field F] [Nonempty ι] (u : ι → Fˣ) : ℙ F (ι → F) :=
  Projectivization.mk F (fun i ↦ (u i : F))
    (Function.ne_iff.mpr ⟨Classical.arbitrary ι, (u _).ne_zero⟩)

/-- Definitional formula for `InformationTheory.projectiveTorusOfUnits`. -/
theorem projectiveTorusOfUnits_def (F ι : Type*) [Field F] [Nonempty ι] (u : ι → Fˣ) :
    projectiveTorusOfUnits F ι u =
      Projectivization.mk F (fun i ↦ (u i : F))
        (Function.ne_iff.mpr ⟨Classical.arbitrary ι, (u _).ne_zero⟩) :=
  (rfl)

/-- Every point parameterized by `InformationTheory.projectiveTorusOfUnits` lies in
`InformationTheory.projectiveTorus F ι`. -/
theorem projectiveTorusOfUnits_mem {F ι : Type*} [Field F] [Nonempty ι] (u : ι → Fˣ) :
    projectiveTorusOfUnits F ι u ∈ projectiveTorus F ι :=
  (mk_mem_projectiveTorus_iff _ _).mpr fun i ↦ (u i).ne_zero

/-- The unit parameterization `InformationTheory.projectiveTorusOfUnits` surjects onto
`InformationTheory.projectiveTorus F ι`. -/
theorem projectiveTorusOfUnits_surjective {F ι : Type*} [Field F] [Nonempty ι]
    {P : ℙ F (ι → F)} (hP : P ∈ projectiveTorus F ι) :
    ∃ u : ι → Fˣ, projectiveTorusOfUnits F ι u = P := by
  have hrep : ∀ i, P.rep i ≠ 0 := mem_projectiveTorus_iff.mp hP
  refine ⟨fun i ↦ Units.mk0 (P.rep i) (hrep i), ?_⟩
  rw [projectiveTorusOfUnits_def]
  have hfn : (fun i ↦ (Units.mk0 (P.rep i) (hrep i) : F)) = P.rep := rfl
  simp only [hfn, P.mk_rep]

/-- Two unit tuples yield the same point in the projective torus iff they differ by a common
unit scalar factor. -/
theorem projectiveTorusOfUnits_eq_iff {F ι : Type*} [Field F] [Nonempty ι] (u v : ι → Fˣ) :
    projectiveTorusOfUnits F ι u = projectiveTorusOfUnits F ι v ↔ ∃ c : Fˣ, ∀ i, u i = c * v i := by
  rw [projectiveTorusOfUnits_def, projectiveTorusOfUnits_def, Projectivization.mk_eq_mk_iff]
  refine exists_congr fun c ↦ ?_
  simp only [funext_iff, Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.ext_iff, Units.val_mul]
  exact forall_congr' fun _ ↦ eq_comm

/-- The cardinality of the projective torus $\mathbb{T}^\iota$ over a finite field $\mathbb{F}_q$
on a finite nonempty index set $\iota$ is $(q - 1)^{\lvert\iota\rvert - 1}$. -/
theorem natCard_projectiveTorus (F ι : Type*) [Field F] [Fintype F] [Fintype ι] [Nonempty ι] :
    Nat.card ↥(projectiveTorus F ι) = (Fintype.card F - 1) ^ (Fintype.card ι - 1) := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let e : ↥(projectiveTorus F ι) ≃ ({i : ι // i ≠ i₀} → Fˣ) :=
    { toFun := fun P j ↦
        Units.mk0 (P.val.rep j.val / P.val.rep i₀)
          (div_ne_zero (mem_projectiveTorus_iff.mp P.property j.val)
            (mem_projectiveTorus_iff.mp P.property i₀))
      invFun := fun v ↦
        ⟨projectiveTorusOfUnits F ι (fun i ↦ if h : i = i₀ then 1 else v ⟨i, h⟩),
          projectiveTorusOfUnits_mem _⟩
      left_inv := fun P ↦ Subtype.ext <| by
        have hP : ∀ i, P.val.rep i ≠ 0 := mem_projectiveTorus_iff.mp P.property
        have hmk : (fun i ↦ ((if h : i = i₀ then (1 : Fˣ) else
            Units.mk0 (P.val.rep i / P.val.rep i₀) (div_ne_zero (hP i) (hP i₀)) : Fˣ) : F)) =
            (P.val.rep i₀)⁻¹ • P.val.rep := by
          ext i
          split_ifs with hi
          · subst hi
            simp [inv_mul_cancel₀ (hP i₀)]
          · simp [div_eq_inv_mul]
        dsimp only
        rw [projectiveTorusOfUnits_def]
        conv_rhs => rw [← P.val.mk_rep]
        exact (Projectivization.mk_eq_mk_iff' F _ _ _ P.val.rep_ne_zero).mpr
          ⟨(P.val.rep i₀)⁻¹, hmk.symm⟩
      right_inv := fun v ↦ funext fun j ↦ Units.ext <| by
        let w : ι → Fˣ := fun i ↦ if h : i = i₀ then 1 else v ⟨i, h⟩
        obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F (fun i ↦ (w i : F))
          (Function.ne_iff.mpr ⟨i₀, (w i₀).ne_zero⟩)
        have hrep (i : ι) :
            (projectiveTorusOfUnits F ι w).rep i = (c : F) * (w i : F) := by
          simpa [projectiveTorusOfUnits_def, Units.smul_def] using (congrFun hc i).symm
        dsimp only
        rw [Units.val_mk0]
        change (projectiveTorusOfUnits F ι w).rep j.val / (projectiveTorusOfUnits F ι w).rep i₀ =
          (v j : F)
        rw [hrep j.val, hrep i₀]
        have hj : w j.val = v j := by simp [w, j.property]
        have hi₀ : w i₀ = 1 := by simp [w]
        rw [hj, hi₀, Units.val_one, mul_one, mul_div_cancel_left₀ _ c.ne_zero] }
  have hcard : Fintype.card {i : ι // i ≠ i₀} = Fintype.card ι - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase i₀) (fun x ↦ by simp),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_units, hcard]

end ProjectiveTorus

/-! ### 2. Graph-parameterized toric subset -/

section GraphToricSubset

/-- Value of the edge monomial $x_u x_v$ at an unordered pair $s(u, v) \in \mathrm{Sym}^2(V)$
over a commutative monoid. -/
def edgeMonomialValue {V F : Type*} [CommMonoid F] (x : V → F) (e : Sym2 V) : F :=
  Sym2.lift ⟨fun u v ↦ x u * x v, fun _ _ ↦ mul_comm _ _⟩ e

/-- Definitional formula for `InformationTheory.edgeMonomialValue`. -/
theorem edgeMonomialValue_def {V F : Type*} [CommMonoid F] (x : V → F) (e : Sym2 V) :
    edgeMonomialValue x e = Sym2.lift ⟨fun u v ↦ x u * x v, fun _ _ ↦ mul_comm _ _⟩ e :=
  (rfl)

/-- Evaluation of `InformationTheory.edgeMonomialValue` on `s(u, v)`. -/
@[simp, grind =]
theorem edgeMonomialValue_mk {V F : Type*} [CommMonoid F] (x : V → F) (u v : V) :
    edgeMonomialValue x s(u, v) = x u * x v :=
  (rfl)

/-- The projective torus point in `ℙ F (G.edgeSet → F)` associated to vertex parameters
`x : V → Fˣ` via edge monomials `x u * x v`. -/
def graphToricPoint {F V : Type*} [Field F] (G : SimpleGraph V) [Nonempty G.edgeSet]
    (x : V → Fˣ) : ℙ F (G.edgeSet → F) :=
  projectiveTorusOfUnits F G.edgeSet fun e ↦ edgeMonomialValue x e.val

/-- Definitional formula for `InformationTheory.graphToricPoint`. -/
theorem graphToricPoint_def {F V : Type*} [Field F] (G : SimpleGraph V) [Nonempty G.edgeSet]
    (x : V → Fˣ) :
    graphToricPoint G x = projectiveTorusOfUnits F G.edgeSet fun e ↦ edgeMonomialValue x e.val :=
  (rfl)

/-- Every graph-parameterized toric point lies in the projective torus. -/
theorem graphToricPoint_mem_projectiveTorus {F V : Type*} [Field F] (G : SimpleGraph V)
    [Nonempty G.edgeSet] (x : V → Fˣ) :
    graphToricPoint G x ∈ projectiveTorus F G.edgeSet :=
  projectiveTorusOfUnits_mem _

/-- Two vertex parameter tuples yield the same toric point iff their edge monomials differ by a
common unit scalar factor. -/
theorem graphToricPoint_eq_iff {F V : Type*} [Field F] (G : SimpleGraph V) [Nonempty G.edgeSet]
    (x y : V → Fˣ) :
    graphToricPoint G x = graphToricPoint G y ↔
      ∃ c : Fˣ, ∀ e : G.edgeSet, edgeMonomialValue x e.val = c * edgeMonomialValue y e.val :=
  projectiveTorusOfUnits_eq_iff _ _

/-- The graph-parameterized projective toric subset $X_G \subseteq \mathbb{P}(F^{E_G})$
spanned by edge monomial points `graphToricPoint G x` for `x : V → Fˣ` (empty when `G` has no
edges). -/
def graphToricSubset (F : Type*) [Field F] {V : Type*} (G : SimpleGraph V) :
    Set (ℙ F (G.edgeSet → F)) :=
  {P | ∃ (_ : Nonempty G.edgeSet) (x : V → Fˣ), P = graphToricPoint G x}

/-- Definitional formula for `InformationTheory.graphToricSubset`. -/
theorem graphToricSubset_def (F : Type*) [Field F] {V : Type*} (G : SimpleGraph V) :
    graphToricSubset F G =
      {P | ∃ (_ : Nonempty G.edgeSet) (x : V → Fˣ), P = graphToricPoint G x} :=
  (rfl)

/-- Membership characterization for `InformationTheory.graphToricSubset`. -/
theorem mem_graphToricSubset_iff {F V : Type*} [Field F] {G : SimpleGraph V}
    {P : ℙ F (G.edgeSet → F)} :
    P ∈ graphToricSubset F G ↔
      ∃ (_ : Nonempty G.edgeSet) (x : V → Fˣ), P = graphToricPoint G x :=
  Iff.rfl

/-- Membership in `graphToricSubset F G` when `G.edgeSet` is nonempty. -/
theorem mem_graphToricSubset_iff_of_nonempty {F V : Type*} [Field F] {G : SimpleGraph V}
    [hE : Nonempty G.edgeSet] {P : ℙ F (G.edgeSet → F)} :
    P ∈ graphToricSubset F G ↔ ∃ x : V → Fˣ, P = graphToricPoint G x :=
  ⟨fun ⟨_, x, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨hE, x, hx⟩⟩

/-- Every `graphToricPoint G x` belongs to `graphToricSubset F G`. -/
theorem graphToricPoint_mem_graphToricSubset {F V : Type*} [Field F] (G : SimpleGraph V)
    [hE : Nonempty G.edgeSet] (x : V → Fˣ) :
    graphToricPoint G x ∈ graphToricSubset F G :=
  ⟨hE, x, rfl⟩

/-- The graph-parameterized toric subset is contained in the projective torus. -/
theorem graphToricSubset_subset_projectiveTorus (F : Type*) [Field F] {V : Type*}
    (G : SimpleGraph V) :
    graphToricSubset F G ⊆ projectiveTorus F G.edgeSet := by
  rintro P ⟨_, x, rfl⟩
  exact graphToricPoint_mem_projectiveTorus G x

/-- For a graph with no edges, `graphToricSubset F G` is empty. -/
@[simp]
theorem graphToricSubset_eq_empty_of_isEmpty (F : Type*) [Field F] {V : Type*}
    (G : SimpleGraph V) [hE : IsEmpty G.edgeSet] :
    graphToricSubset F G = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨h, _⟩ ↦ absurd h (not_nonempty_iff.mpr hE)

end GraphToricSubset

/-! ### 3. Projective evaluation map and parameterized codes -/

section ProjEvalCode

/-- Normalized projective evaluation `f(P.rep) / P.rep i₀ ^ d` of a homogeneous degree-`d`
polynomial `f` at a point `P : ℙ F (ι → F)` with respect to reference coordinate `i₀`. -/
noncomputable def projHomogEval (F : Type*) [Field F] {ι : Type*} (i₀ : ι) (d : ℕ)
    (f : MvPolynomial.homogeneousSubmodule ι F d) (P : ℙ F (ι → F)) : F :=
  MvPolynomial.eval P.rep f.val / P.rep i₀ ^ d

/-- Definitional formula for `InformationTheory.projHomogEval`. -/
theorem projHomogEval_def (F : Type*) [Field F] {ι : Type*} (i₀ : ι) (d : ℕ)
    (f : MvPolynomial.homogeneousSubmodule ι F d) (P : ℙ F (ι → F)) :
    projHomogEval F i₀ d f P = MvPolynomial.eval P.rep f.val / P.rep i₀ ^ d :=
  (rfl)

/-- Evaluation of `InformationTheory.projHomogEval` on homogeneous coordinates `[v]` with
`v i₀ ≠ 0` is independent of the chosen representative. -/
theorem projHomogEval_mk (F : Type*) [Field F] {ι : Type*} (i₀ : ι) (d : ℕ)
    (f : MvPolynomial.homogeneousSubmodule ι F d) (v : ι → F) (hv : v ≠ 0) (hi : v i₀ ≠ 0) :
    projHomogEval F i₀ d f (Projectivization.mk F v hv) = MvPolynomial.eval v f.val / v i₀ ^ d := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  have hf : f.val.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d f.val).mp f.property
  rw [projHomogEval_def, ← ha, Units.smul_def, hf.eval_smul, Pi.smul_apply, smul_eq_mul]
  field_simp [pow_ne_zero d a.ne_zero, pow_ne_zero d hi]
  ring

/-- At a point in the standard affine open `Projectivization.affineOpen i₀`, `projHomogEval`
vanishes iff `f` vanishes on `P.rep`. -/
theorem projHomogEval_eq_zero_iff (F : Type*) [Field F] {ι : Type*} (i₀ : ι) (d : ℕ)
    (f : MvPolynomial.homogeneousSubmodule ι F d) {P : ℙ F (ι → F)}
    (hP : P ∈ Projectivization.affineOpen i₀) :
    projHomogEval F i₀ d f P = 0 ↔ MvPolynomial.eval P.rep f.val = 0 := by
  rw [projHomogEval_def, div_eq_zero_iff,
    or_iff_left (pow_ne_zero d ((Projectivization.mem_affineOpen_iff i₀ P).mp hP))]

/-- The $F$-linear projective evaluation map sending a homogeneous degree-`d` polynomial `f` to
its normalized evaluations `projHomogEval F i₀ d f` on `X`. -/
noncomputable def projEvalLinearMap (F : Type*) [Field F] {ι : Type*} (X : Set (ℙ F (ι → F)))
    (i₀ : ι) (d : ℕ) : MvPolynomial.homogeneousSubmodule ι F d →ₗ[F] (↥X → F) where
  toFun f P := projHomogEval F i₀ d f P.val
  map_add' f g := funext fun P ↦ by
    simp [projHomogEval_def, add_div]
  map_smul' r f := funext fun P ↦ by
    simp [projHomogEval_def, MvPolynomial.smul_eval, mul_div_assoc]

/-- Definitional formula for `InformationTheory.projEvalLinearMap`. -/
theorem projEvalLinearMap_def (F : Type*) [Field F] {ι : Type*} (X : Set (ℙ F (ι → F)))
    (i₀ : ι) (d : ℕ) :
    projEvalLinearMap F X i₀ d =
      { toFun := fun f P ↦ projHomogEval F i₀ d f P.val
        map_add' := fun f g ↦ funext fun P ↦ by simp [projHomogEval_def, add_div]
        map_smul' := fun r f ↦ funext fun P ↦ by
          simp [projHomogEval_def, MvPolynomial.smul_eval, mul_div_assoc] } :=
  (rfl)

/-- Coordinatewise application of `InformationTheory.projEvalLinearMap`. -/
@[simp, grind =]
theorem projEvalLinearMap_apply (F : Type*) [Field F] {ι : Type*} (X : Set (ℙ F (ι → F)))
    (i₀ : ι) (d : ℕ) (f : MvPolynomial.homogeneousSubmodule ι F d) (P : ↥X) :
    projEvalLinearMap F X i₀ d f P = projHomogEval F i₀ d f P.val :=
  (rfl)

/-- The projective evaluation linear code `projEvalCode F X i₀ d` of degree `d` on `X` relative
to reference coordinate `i₀`, defined as the range of `projEvalLinearMap F X i₀ d`. -/
noncomputable def projEvalCode (F : Type*) [Field F] {ι : Type*} (X : Set (ℙ F (ι → F)))
    (i₀ : ι) (d : ℕ) : LinearCode F ↥X :=
  LinearMap.range (projEvalLinearMap F X i₀ d)

/-- Definitional formula for `InformationTheory.projEvalCode`. -/
theorem projEvalCode_def (F : Type*) [Field F] {ι : Type*} (X : Set (ℙ F (ι → F))) (i₀ : ι)
    (d : ℕ) :
    projEvalCode F X i₀ d = LinearMap.range (projEvalLinearMap F X i₀ d) :=
  (rfl)

/-- Membership characterization for `InformationTheory.projEvalCode`. -/
theorem mem_projEvalCode_iff {F ι : Type*} [Field F] {X : Set (ℙ F (ι → F))} {i₀ : ι} {d : ℕ}
    {w : ↥X → F} :
    w ∈ projEvalCode F X i₀ d ↔
      ∃ f : MvPolynomial.homogeneousSubmodule ι F d, projEvalLinearMap F X i₀ d f = w :=
  LinearMap.mem_range

end ProjEvalCode

/-! ### 4. Order and reference-coordinate invariance -/

section Invariance

/-- Reindexing the evaluation points of `projEvalCode F X i₀ d` along an equivalence `e : κ ≃ ↥X`
yields a permutation-equivalent linear code. -/
theorem isPermutationEquivalent_projEvalCode_equiv {F ι κ : Type*} [Field F]
    (X : Set (ℙ F (ι → F))) (i₀ : ι) (d : ℕ) (e : κ ≃ ↥X) :
    IsPermutationEquivalent (projEvalCode F X i₀ d)
      ((projEvalCode F X i₀ d).map
        (LinearEquiv.funCongrLeft F F e : (↥X → F) →ₗ[F] (κ → F))) := by
  rw [isPermutationEquivalent_iff]
  exact ⟨e.symm, by simp⟩

/-- Variant of `InformationTheory.isPermutationEquivalent_projEvalCode_equiv` expressed via
`Submodule.comap` for an equivalence `e : ↥X ≃ κ`. -/
theorem isPermutationEquivalent_projEvalCode_equiv_comap {F ι κ : Type*} [Field F]
    (X : Set (ℙ F (ι → F))) (i₀ : ι) (d : ℕ) (e : ↥X ≃ κ) :
    IsPermutationEquivalent (projEvalCode F X i₀ d)
      ((projEvalCode F X i₀ d).comap
        (LinearEquiv.funCongrLeft F F e : (κ → F) →ₗ[F] (↥X → F))) := by
  have hmap :
      ((projEvalCode F X i₀ d).map
        (LinearEquiv.funCongrLeft F F e.symm : (↥X → F) →ₗ[F] (κ → F))) =
      (projEvalCode F X i₀ d).comap
        (LinearEquiv.funCongrLeft F F e : (κ → F) →ₗ[F] (↥X → F)) := by
    ext w
    rw [Submodule.mem_map_equiv]
    simp [LinearEquiv.funCongrLeft_symm]
  rw [← hmap]
  exact isPermutationEquivalent_projEvalCode_equiv X i₀ d e.symm

/-- Changing the reference coordinate from `i₀` to `i₁` on a set `X` lying in both standard
affine opens yields a monomially equivalent projective evaluation code. -/
theorem isMonomialEquivalent_projEvalCode_ref {F ι : Type*} [Field F] {X : Set (ℙ F (ι → F))}
    {i₀ i₁ : ι} (d : ℕ) (h₀ : X ⊆ Projectivization.affineOpen i₀)
    (h₁ : X ⊆ Projectivization.affineOpen i₁) :
    IsMonomialEquivalent (projEvalCode F X i₀ d) (projEvalCode F X i₁ d) := by
  let u : ↥X → Fˣ := fun P ↦
    Units.mk0 ((P.val.rep i₀ / P.val.rep i₁) ^ d)
      (pow_ne_zero d (div_ne_zero
        ((Projectivization.mem_affineOpen_iff i₀ P.val).mp (h₀ P.property))
        ((Projectivization.mem_affineOpen_iff i₁ P.val).mp (h₁ P.property))))
  rw [isMonomialEquivalent_iff]
  refine ⟨u, Equiv.refl ↥X, ?_⟩
  ext w
  rw [Submodule.mem_map_equiv, mem_projEvalCode_iff, mem_projEvalCode_iff]
  refine exists_congr fun f ↦ ?_
  have hmon :
      monomialEquiv u (Equiv.refl ↥X) (projEvalLinearMap F X i₀ d f) =
        projEvalLinearMap F X i₁ d f := by
    ext P
    have hP₀ : P.val.rep i₀ ≠ 0 := (Projectivization.mem_affineOpen_iff i₀ P.val).mp (h₀ P.property)
    have hP₁ : P.val.rep i₁ ≠ 0 := (Projectivization.mem_affineOpen_iff i₁ P.val).mp (h₁ P.property)
    simp only [monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply,
      projEvalLinearMap_apply, projHomogEval_def, u, Units.val_mk0, div_pow]
    field_simp [pow_ne_zero d hP₀, pow_ne_zero d hP₁]
  rw [LinearEquiv.eq_symm_apply, hmon]

private lemma projHomogEval_relabel_map {F ι ι' : Type*} [Field F] (σ : ι ≃ ι') (i₀ : ι)
    (d : ℕ) (f : MvPolynomial.homogeneousSubmodule ι F d) (P : ℙ F (ι → F)) :
    let eσ : (ι → F) ≃ₗ[F] (ι' → F) := LinearEquiv.funCongrLeft F F σ.symm
    let g : MvPolynomial.homogeneousSubmodule ι' F d :=
      ⟨MvPolynomial.rename σ f.val,
        (MvPolynomial.mem_homogeneousSubmodule d _).mpr
          (((MvPolynomial.mem_homogeneousSubmodule d f.val).mp f.property).rename_isHomogeneous)⟩
    projHomogEval F (σ i₀) d g (Projectivization.map eσ.toLinearMap eσ.injective P) =
      projHomogEval F i₀ d f P := by
  intro eσ g
  let P' := Projectivization.map eσ.toLinearMap eσ.injective P
  have hmk :
      P' = Projectivization.mk F (eσ.toLinearMap P.rep)
        (eσ.map_ne_zero_iff.mpr P.rep_ne_zero) := by
    dsimp only [P']
    conv_lhs => rw [← P.mk_rep, Projectivization.map_mk]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (eσ.toLinearMap P.rep)
    (eσ.map_ne_zero_iff.mpr P.rep_ne_zero)
  have hrep : P'.rep = (a : F) • eσ P.rep := by
    rw [hmk, ← ha, Units.smul_def]
    rfl
  have hg : g.val.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d g.val).mp g.property
  have heval : MvPolynomial.eval (eσ P.rep) g.val = MvPolynomial.eval P.rep f.val := by
    change MvPolynomial.eval (fun j ↦ P.rep (σ.symm j)) (MvPolynomial.rename σ f.val) =
      MvPolynomial.eval P.rep f.val
    rw [MvPolynomial.eval_rename]
    exact congrArg (fun v ↦ MvPolynomial.eval v f.val) (funext fun i ↦ by simp)
  have hcoord : eσ P.rep (σ i₀) = P.rep i₀ := by
    change P.rep (σ.symm (σ i₀)) = P.rep i₀
    simp
  rw [projHomogEval_def, hrep, hg.eval_smul, Pi.smul_apply, smul_eq_mul,
    mul_pow, heval, hcoord, projHomogEval_def]
  by_cases hd0 : P.rep i₀ ^ d = 0
  · simp [hd0]
  · rw [mul_div_mul_left _ _ (pow_ne_zero d a.ne_zero)]

/-- Relabeling ambient coordinates along `σ : ι ≃ ι'` while transporting the reference coordinate
to `σ i₀` yields a permutation-equivalent projective evaluation code. -/
theorem isPermutationEquivalent_projEvalCode_relabel {F ι ι' : Type*} [Field F]
    (X : Set (ℙ F (ι → F))) (σ : ι ≃ ι') (i₀ : ι) (d : ℕ) :
    let eσ : (ι → F) ≃ₗ[F] (ι' → F) := LinearEquiv.funCongrLeft F F σ.symm
    let X' : Set (ℙ F (ι' → F)) := Projectivization.map eσ.toLinearMap eσ.injective '' X
    IsPermutationEquivalent (projEvalCode F X i₀ d) (projEvalCode F X' (σ i₀) d) := by
  intro eσ X'
  let mapP : ℙ F (ι → F) → ℙ F (ι' → F) := Projectivization.map eσ.toLinearMap eσ.injective
  let mapPInv : ℙ F (ι' → F) → ℙ F (ι → F) :=
    Projectivization.map eσ.symm.toLinearMap eσ.symm.injective
  have hleft : ∀ P, mapPInv (mapP P) = P := fun P ↦ by
    induction P using Projectivization.ind with | h v hv =>
    simp [mapP, mapPInv, Projectivization.map_mk]
  have hright : ∀ Q, mapP (mapPInv Q) = Q := fun Q ↦ by
    induction Q using Projectivization.ind with | h v hv =>
    simp [mapP, mapPInv, Projectivization.map_mk]
  let eX : ↥X ≃ ↥X' :=
    { toFun := fun P ↦ ⟨mapP P.val, Set.mem_image_of_mem mapP P.property⟩
      invFun := fun Q ↦ ⟨mapPInv Q.val, by
        rcases Q.property with ⟨P, hP, hPQ⟩
        rw [← hPQ, hleft P]
        exact hP⟩
      left_inv := fun P ↦ Subtype.ext (hleft P.val)
      right_inv := fun Q ↦ Subtype.ext (hright Q.val) }
  rw [isPermutationEquivalent_iff]
  refine ⟨eX, ?_⟩
  ext w
  rw [Submodule.mem_map_equiv, mem_projEvalCode_iff, mem_projEvalCode_iff]
  constructor
  · rintro ⟨f, hf⟩
    let g : MvPolynomial.homogeneousSubmodule ι' F d :=
      ⟨MvPolynomial.rename σ f.val,
        (MvPolynomial.mem_homogeneousSubmodule d _).mpr
          (((MvPolynomial.mem_homogeneousSubmodule d f.val).mp f.property).rename_isHomogeneous)⟩
    refine ⟨g, funext fun Q ↦ ?_⟩
    have hq : projHomogEval F i₀ d f (eX.symm Q).val = w Q := by
      simpa [projEvalLinearMap_apply] using congrFun hf (eX.symm Q)
    have hPQ : mapP (eX.symm Q).val = Q.val := by
      simpa [eX] using congrArg Subtype.val (eX.apply_symm_apply Q)
    rw [projEvalLinearMap_apply, ← hPQ]
    exact (projHomogEval_relabel_map σ i₀ d f (eX.symm Q).val).trans hq
  · rintro ⟨g, hg⟩
    let f : MvPolynomial.homogeneousSubmodule ι F d :=
      ⟨MvPolynomial.rename σ.symm g.val,
        (MvPolynomial.mem_homogeneousSubmodule d _).mpr
          (((MvPolynomial.mem_homogeneousSubmodule d g.val).mp g.property).rename_isHomogeneous)⟩
    refine ⟨f, funext fun P ↦ ?_⟩
    have hfg : MvPolynomial.rename σ f.val = g.val := by
      simp [f, MvPolynomial.rename_rename]
    have hP := congrFun hg (eX P)
    have heq := projHomogEval_relabel_map σ i₀ d f P.val
    dsimp only [eσ] at heq
    have hg_eq :
        (⟨MvPolynomial.rename σ f.val,
          (MvPolynomial.mem_homogeneousSubmodule d _).mpr
            (((MvPolynomial.mem_homogeneousSubmodule d f.val).mp f.property).rename_isHomogeneous)⟩
              :
          MvPolynomial.homogeneousSubmodule ι' F d) = g := Subtype.ext hfg
    rw [hg_eq] at heq
    have hw : (LinearEquiv.funCongrLeft F F eX.symm).symm w P = w (eX P) := by simp
    rw [hw, projEvalLinearMap_apply]
    exact heq.symm.trans hP

/-- Relabeling ambient coordinates along `σ : ι ≃ ι'` on a subset of the projective torus yields
a monomially equivalent projective evaluation code for any choice of reference coordinates `i₀`
and `i₁`. -/
theorem isMonomialEquivalent_projEvalCode_relabel {F ι ι' : Type*} [Field F]
    {X : Set (ℙ F (ι → F))} (hX : X ⊆ projectiveTorus F ι) (σ : ι ≃ ι') (i₀ : ι) (i₁ : ι')
    (d : ℕ) :
    let eσ : (ι → F) ≃ₗ[F] (ι' → F) := LinearEquiv.funCongrLeft F F σ.symm
    let X' : Set (ℙ F (ι' → F)) := Projectivization.map eσ.toLinearMap eσ.injective '' X
    IsMonomialEquivalent (projEvalCode F X i₀ d) (projEvalCode F X' i₁ d) := by
  intro eσ X'
  have hperm := isPermutationEquivalent_projEvalCode_relabel X σ i₀ d
  have hX' : X' ⊆ projectiveTorus F ι' := by
    rintro _ ⟨P, hP, rfl⟩
    have hmk :
        Projectivization.map eσ.toLinearMap eσ.injective P =
          Projectivization.mk F (eσ.toLinearMap P.rep)
            (eσ.map_ne_zero_iff.mpr P.rep_ne_zero) := by
      nth_rw 1 [← P.mk_rep]
      rw [Projectivization.map_mk]
    rw [hmk, mk_mem_projectiveTorus_iff]
    intro j
    exact mem_projectiveTorus_iff.mp (hX hP) (σ.symm j)
  exact hperm.isMonomialEquivalent.trans
    (isMonomialEquivalent_projEvalCode_ref d
      (hX'.trans (projectiveTorus_subset_affineOpen (σ i₀)))
      (hX'.trans (projectiveTorus_subset_affineOpen i₁)))

/-- Changing the reference coordinate preserves the `F`-dimension of `projEvalCode`. -/
theorem finrank_projEvalCode_eq_of_ref {F ι : Type*} [Field F] {X : Set (ℙ F (ι → F))}
    {i₀ i₁ : ι} (d : ℕ) (h₀ : X ⊆ Projectivization.affineOpen i₀)
    (h₁ : X ⊆ Projectivization.affineOpen i₁) :
    Module.finrank F (projEvalCode F X i₀ d) = Module.finrank F (projEvalCode F X i₁ d) :=
  (isMonomialEquivalent_projEvalCode_ref d h₀ h₁).finrank_eq

/-- Changing the reference coordinate preserves the minimum Hamming distance of `projEvalCode`
when `X` is finite. -/
theorem hammingMinDist_projEvalCode_eq_of_ref {F ι : Type*} [Field F] [DecidableEq F]
    {X : Set (ℙ F (ι → F))} [Fintype ↥X] {i₀ i₁ : ι} (d : ℕ)
    (h₀ : X ⊆ Projectivization.affineOpen i₀) (h₁ : X ⊆ Projectivization.affineOpen i₁) :
    (projEvalCode F X i₀ d : Set (↥X → F)).hammingMinDist =
      (projEvalCode F X i₁ d : Set (↥X → F)).hammingMinDist :=
  (isMonomialEquivalent_projEvalCode_ref d h₀ h₁).hammingMinDist_eq

end Invariance

/-! ### 5. Projective vanishing ideal and Hilbert function dimension formula -/

section VanishingIdeal

/-- The homogeneous vanishing ideal $I(X) \subseteq F[x_i : i \in \iota]$ generated by all
homogeneous polynomials vanishing on every point of `X`. -/
noncomputable def projectiveVanishingIdeal (F : Type*) [Field F] {ι : Type*}
    (X : Set (ℙ F (ι → F))) : Ideal (MvPolynomial ι F) :=
  Ideal.span {f | ∃ d, f.IsHomogeneous d ∧ ∀ P ∈ X, MvPolynomial.eval P.rep f = 0}

/-- Definitional formula for `InformationTheory.projectiveVanishingIdeal`. -/
theorem projectiveVanishingIdeal_def (F : Type*) [Field F] {ι : Type*} (X : Set (ℙ F (ι → F))) :
    projectiveVanishingIdeal F X =
      Ideal.span {f | ∃ d, f.IsHomogeneous d ∧ ∀ P ∈ X, MvPolynomial.eval P.rep f = 0} :=
  (rfl)

section GradedIdeal

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective vanishing ideal `projectiveVanishingIdeal F X` is homogeneous with respect to
total degree. -/
theorem projectiveVanishingIdeal_isHomogeneous (F : Type*) [Field F] {ι : Type*}
    (X : Set (ℙ F (ι → F))) :
    (projectiveVanishingIdeal F X).IsHomogeneous (MvPolynomial.homogeneousSubmodule ι F) :=
  Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule ι F) _
    fun _ ⟨d, hd, _⟩ ↦ ⟨d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr hd⟩

end GradedIdeal

/-- A polynomial in `projectiveVanishingIdeal F X` vanishes on `P.rep` for every `P ∈ X`. -/
theorem eval_eq_zero_of_mem_projectiveVanishingIdeal {F ι : Type*} [Field F]
    {X : Set (ℙ F (ι → F))} {f : MvPolynomial ι F} (hf : f ∈ projectiveVanishingIdeal F X)
    {P : ℙ F (ι → F)} (hP : P ∈ X) :
    MvPolynomial.eval P.rep f = 0 := by
  have hle : projectiveVanishingIdeal F X ≤ RingHom.ker (MvPolynomial.eval P.rep) :=
    Ideal.span_le.mpr fun g ⟨_, _, hg⟩ ↦ hg P hP
  exact RingHom.mem_ker.mp (hle hf)

/-- A homogeneous polynomial of degree `d` belongs to `projectiveVanishingIdeal F X` iff it
vanishes on `P.rep` for every `P ∈ X`. -/
theorem mem_projectiveVanishingIdeal_iff_of_isHomogeneous {F ι : Type*} [Field F]
    {X : Set (ℙ F (ι → F))} {d : ℕ} {f : MvPolynomial ι F} (hf : f.IsHomogeneous d) :
    f ∈ projectiveVanishingIdeal F X ↔ ∀ P ∈ X, MvPolynomial.eval P.rep f = 0 :=
  ⟨fun hfI _ hP ↦ eval_eq_zero_of_mem_projectiveVanishingIdeal hfI hP,
    fun hvan ↦ Ideal.subset_span ⟨d, hf, hvan⟩⟩

/-- When `X ⊆ Projectivization.affineOpen i₀`, the kernel of `projEvalLinearMap F X i₀ d`
consists precisely of the homogeneous degree-`d` polynomials in `projectiveVanishingIdeal F X`. -/
theorem mem_ker_projEvalLinearMap_iff {F ι : Type*} [Field F] {X : Set (ℙ F (ι → F))} {i₀ : ι}
    {d : ℕ} (hX : X ⊆ Projectivization.affineOpen i₀)
    (f : MvPolynomial.homogeneousSubmodule ι F d) :
    f ∈ LinearMap.ker (projEvalLinearMap F X i₀ d) ↔
      f.val ∈ projectiveVanishingIdeal F X := by
  rw [LinearMap.mem_ker, funext_iff]
  simp only [Pi.zero_apply]
  have hmem : (∀ P : ↥X, projEvalLinearMap F X i₀ d f P = 0) ↔
      ∀ P ∈ X, MvPolynomial.eval P.rep f.val = 0 := by
    constructor
    · intro h P hP
      exact (projHomogEval_eq_zero_iff F i₀ d f (hX hP)).mp (h ⟨P, hP⟩)
    · intro h P
      exact (projHomogEval_eq_zero_iff F i₀ d f (hX P.property)).mpr (h P.val P.property)
  rw [hmem, mem_projectiveVanishingIdeal_iff_of_isHomogeneous
    ((MvPolynomial.mem_homogeneousSubmodule d f.val).mp f.property)]

private noncomputable def projEvalQuotHom (F : Type*) [Field F] {ι : Type*}
    (X : Set (ℙ F (ι → F))) (d : ℕ) :
    MvPolynomial.homogeneousSubmodule ι F d →ₗ[F]
      (MvPolynomial ι F ⧸ projectiveVanishingIdeal F X) :=
  (Ideal.Quotient.mkₐ F (projectiveVanishingIdeal F X)).toLinearMap.comp
    (MvPolynomial.homogeneousSubmodule ι F d).subtype

private lemma projEvalQuotHom_range (F : Type*) [Field F] {ι : Type*}
    (X : Set (ℙ F (ι → F))) (d : ℕ) :
    LinearMap.range (projEvalQuotHom F X d) =
      TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι F)
        (projectiveVanishingIdeal F X) d := by
  rw [TauCeti.GradedAlgebra.quotientPiece_def]
  ext x
  simp [projEvalQuotHom, Submodule.mem_map]

private lemma projEvalQuotHom_ker {F ι : Type*} [Field F] {X : Set (ℙ F (ι → F))} {i₀ : ι}
    {d : ℕ} (hX : X ⊆ Projectivization.affineOpen i₀) :
    LinearMap.ker (projEvalQuotHom F X d) = LinearMap.ker (projEvalLinearMap F X i₀ d) := by
  ext f
  rw [LinearMap.mem_ker, mem_ker_projEvalLinearMap_iff hX]
  simp [projEvalQuotHom, Ideal.Quotient.eq_zero_iff_mem]

/-- When `X ⊆ Projectivization.affineOpen i₀`, `projEvalCode F X i₀ d` is canonically linearly
equivalent to the degree-`d` quotient piece `(S / I(X))_d`. -/
noncomputable def projEvalCodeQuotientEquiv (F : Type*) [Field F] {ι : Type*}
    (X : Set (ℙ F (ι → F))) (i₀ : ι) (d : ℕ) (hX : X ⊆ Projectivization.affineOpen i₀) :
    TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι F)
      (projectiveVanishingIdeal F X) d ≃ₗ[F] projEvalCode F X i₀ d :=
  (LinearEquiv.ofEq _ _ (projEvalQuotHom_range F X d).symm).trans
    ((projEvalQuotHom F X d).quotKerEquivRange.symm.trans
      ((Submodule.quotEquivOfEq _ _ (projEvalQuotHom_ker hX)).trans
        ((projEvalLinearMap F X i₀ d).quotKerEquivRange.trans
          (LinearEquiv.ofEq _ _ (projEvalCode_def F X i₀ d).symm))))

/-- Formula relating `projEvalCodeQuotientEquiv` on classes of homogeneous polynomials to
`projEvalLinearMap`. -/
@[simp]
theorem projEvalCodeQuotientEquiv_mk {F ι : Type*} [Field F] (X : Set (ℙ F (ι → F))) (i₀ : ι)
    (d : ℕ) (hX : X ⊆ Projectivization.affineOpen i₀)
    (f : MvPolynomial.homogeneousSubmodule ι F d) :
    (projEvalCodeQuotientEquiv F X i₀ d hX
      ⟨Ideal.Quotient.mk (projectiveVanishingIdeal F X) f.val,
        TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ f.property⟩ : ↥X → F) =
      projEvalLinearMap F X i₀ d f := by
  suffices h : projEvalCodeQuotientEquiv F X i₀ d hX
      ⟨Ideal.Quotient.mk (projectiveVanishingIdeal F X) f.val,
        TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ f.property⟩ =
      ⟨projEvalLinearMap F X i₀ d f, mem_projEvalCode_iff.mpr ⟨f, rfl⟩⟩ from
    congrArg Subtype.val h
  rw [← LinearEquiv.eq_symm_apply]
  dsimp only [projEvalCodeQuotientEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
  have h5 :
      (LinearEquiv.ofEq _ _ (projEvalCode_def F X i₀ d).symm).symm
          ⟨projEvalLinearMap F X i₀ d f, mem_projEvalCode_iff.mpr ⟨f, rfl⟩⟩ =
        ⟨projEvalLinearMap F X i₀ d f, ⟨f, rfl⟩⟩ := Subtype.ext rfl
  have h1 :
      (projEvalLinearMap F X i₀ d).quotKerEquivRange.symm
          ⟨projEvalLinearMap F X i₀ d f, ⟨f, rfl⟩⟩ = Submodule.Quotient.mk f := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk (projEvalLinearMap F X i₀ d) f).symm
  have h2 :
      (Submodule.quotEquivOfEq _ _ (projEvalQuotHom_ker hX)).symm (Submodule.Quotient.mk f) =
        Submodule.Quotient.mk f := by
    rw [LinearEquiv.symm_apply_eq, Submodule.quotEquivOfEq_mk]
  rw [h5, h1, h2]
  apply Subtype.ext
  change Ideal.Quotient.mk (projectiveVanishingIdeal F X) f.val =
    ((projEvalQuotHom F X d).quotKerEquivRange (Submodule.Quotient.mk f) :
      MvPolynomial ι F ⧸ projectiveVanishingIdeal F X)
  rw [LinearMap.quotKerEquivRange_apply_mk]
  rfl

/-- Hilbert function dimension formula: when `X ⊆ Projectivization.affineOpen i₀`, the dimension
of `projEvalCode F X i₀ d` equals `Module.finrank F` of `(S / I(X))_d`. -/
theorem finrank_projEvalCode_eq_finrank_quotientPiece {F ι : Type*} [Field F]
    (X : Set (ℙ F (ι → F))) (i₀ : ι) (d : ℕ) (hX : X ⊆ Projectivization.affineOpen i₀) :
    Module.finrank F (projEvalCode F X i₀ d) =
      Module.finrank F
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι F)
          (projectiveVanishingIdeal F X) d) :=
  (projEvalCodeQuotientEquiv F X i₀ d hX).finrank_eq.symm

end VanishingIdeal

/-! ### 6. General graph toric cardinality formula -/

section GraphToricCardinality

/-- The number of non-bipartite connected components of a simple graph `G`. -/
noncomputable def nonBipartiteComponentCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {c : G.ConnectedComponent // ¬ (G.induce c.supp).IsBipartite}

/-- Definitional formula for `InformationTheory.nonBipartiteComponentCount`. -/
theorem nonBipartiteComponentCount_def {V : Type*} (G : SimpleGraph V) :
    nonBipartiteComponentCount G =
      Nat.card {c : G.ConnectedComponent // ¬ (G.induce c.supp).IsBipartite} :=
  (rfl)

private def edgeMonomialHom {V : Type*} (G : SimpleGraph V) (A : Type*) [CommGroup A] :
    (V → A) →* (G.edgeSet → A) where
  toFun x e := edgeMonomialValue x e.val
  map_one' := funext fun e ↦ by obtain ⟨⟨u, v⟩, _⟩ := e; simp [edgeMonomialValue_mk]
  map_mul' x y := funext fun e ↦ by
    obtain ⟨⟨u, v⟩, _⟩ := e; simp [edgeMonomialValue_mk, mul_mul_mul_comm]

private def constMonoidHom (ι A : Type*) [CommGroup A] : A →* (ι → A) where
  toFun c _ := c
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma walk_parity_units {V A : Type*} {G : SimpleGraph V} [CommGroup A]
    (y : V → A) (c : A) (hy : ∀ u v, G.Adj u v → y u * y v = c) {r w : V}
    (p : G.Walk r w) :
    y w = y r ∨ y w = c * (y r)⁻¹ := by
  induction p with
  | nil => exact Or.inl rfl
  | @cons u v w huv p ih =>
    have hstep : y v = c * (y u)⁻¹ :=
      eq_mul_inv_of_mul_eq (mul_comm (y u) (y v) ▸ hy u v huv)
    rcases ih with ih | ih
    · rw [ih, hstep]; exact Or.inr rfl
    · rw [ih, hstep, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]; exact Or.inl rfl

private lemma comp_solution_of_nonBipartite {V A : Type*} {G : SimpleGraph V} [CommGroup A]
    (hG : G.Connected) (hnb : ¬ G.IsBipartite) {y : V → A} {c : A}
    (hy : ∀ u v, G.Adj u v → y u * y v = c) (r : V) :
    (y r) ^ 2 = c ∧ ∀ w, y w = y r := by
  classical
  have hval : ∀ w, y w = y r ∨ y w = c * (y r)⁻¹ := fun w ↦
    walk_parity_units y c hy (hG r w).some
  have heq : y r = c * (y r)⁻¹ := by
    by_contra hne
    refine hnb ⟨SimpleGraph.Coloring.mk (fun w ↦ if y w = y r then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    have huv_val := hy u v huv
    split_ifs with hu hv hv
    · have h1 : y r * y r = c := by simpa [hu, hv] using huv_val
      exact absurd (eq_mul_inv_of_mul_eq h1) hne
    · decide
    · decide
    · have hu' : y u = c * (y r)⁻¹ := (hval u).resolve_left hu
      have hv' : y v = c * (y r)⁻¹ := (hval v).resolve_left hv
      have hmul : y v = c * (y u)⁻¹ :=
        eq_mul_inv_of_mul_eq (mul_comm (y u) (y v) ▸ huv_val)
      rw [hu', mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] at hmul
      exact absurd hmul hv
  have hsq : (y r) ^ 2 = c := by rw [sq]; exact eq_mul_inv_iff_mul_eq.mp heq
  refine ⟨hsq, fun w ↦ ?_⟩
  rcases hval w with hw | hw
  · exact hw
  · rw [hw, ← heq]

private lemma comp_ker_natCard_of_isBipartite {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hb : G.IsBipartite) (A : Type*) [CommGroup A] :
    Nat.card {y : V → A // ∀ u v, G.Adj u v → y u * y v = 1} = Nat.card A := by
  obtain ⟨col⟩ := hb
  obtain ⟨r⟩ := hG.nonempty
  have hcol_iff : ∀ {u v : V}, G.Adj u v → (col v = col r ↔ col u ≠ col r) := by
    intro u v huv
    have h01 : col u ≠ col v := col.valid huv
    have _ := (col u).isLt; have _ := (col v).isLt; have _ := (col r).isLt
    simp only [ne_eq, Fin.ext_iff] at h01 ⊢
    omega
  refine Nat.card_congr
    { toFun := fun y ↦ y.val r
      invFun := fun a ↦ ⟨fun w ↦ if col w = col r then a else a⁻¹, fun u v huv ↦ by
        by_cases hu : col u = col r
        · have hv : col v ≠ col r := fun hv ↦ (hcol_iff huv).mp hv hu
          simp [hu, hv]
        · have hv : col v = col r := (hcol_iff huv).mpr hu
          simp [hu, hv]⟩
      left_inv := fun y ↦ Subtype.ext <| funext fun w ↦ by
        obtain ⟨p⟩ := hG r w
        let f : V → A := fun z ↦ if col z = col r then y.val r else (y.val r)⁻¹
        have hf : ∀ u v, G.Adj u v → f v = (f u)⁻¹ := fun u v huv ↦ by
          dsimp only [f]
          by_cases hu : col u = col r
          · have hv : col v ≠ col r := fun hv ↦ (hcol_iff huv).mp hv hu
            simp [hu, hv]
          · have hv : col v = col r := (hcol_iff huv).mpr hu
            simp [hu, hv]
        have hwalk : ∀ {a b : V} (q : G.Walk a b), y.val a = f a → y.val b = f b := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons u v w huv q ih =>
            intro hu
            exact ih (by rw [eq_inv_of_mul_eq_one_right (y.property u v huv), hu, hf u v huv])
        exact (hwalk p (by simp [f])).symm
      right_inv := fun a ↦ by simp }

private lemma comp_ker_natCard_of_not_isBipartite {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hnb : ¬ G.IsBipartite) (A : Type*) [CommGroup A] :
    Nat.card {y : V → A // ∀ u v, G.Adj u v → y u * y v = 1} =
      Nat.card {a : A // a ^ 2 = 1} := by
  obtain ⟨r⟩ := hG.nonempty
  refine Nat.card_congr
    { toFun := fun y ↦ ⟨y.val r, (comp_solution_of_nonBipartite hG hnb y.property r).1⟩
      invFun := fun a ↦ ⟨fun _ ↦ a.val, fun _ _ _ ↦ by simpa [sq] using a.property⟩
      left_inv := fun y ↦ Subtype.ext <| funext fun w ↦
        ((comp_solution_of_nonBipartite hG hnb y.property r).2 w).symm
      right_inv := fun _ ↦ rfl }

private lemma sq_ker_natCard_even_or_odd (F : Type*) [Field F] [Fintype F] :
    let sqHom : Fˣ →* Fˣ :=
      { toFun := (· ^ 2), map_one' := one_pow 2, map_mul' := fun _ _ ↦ mul_pow _ _ 2 }
    (Even (Fintype.card F) → Nat.card sqHom.ker = 1) ∧
    (Odd (Fintype.card F) → Nat.card sqHom.ker = 2) := by
  classical
  intro sqHom
  have hker_mem (a : Fˣ) : a ∈ sqHom.ker ↔ a = 1 ∨ a = -1 := by
    rw [MonoidHom.mem_ker]
    change a ^ 2 = 1 ↔ a = 1 ∨ a = -1
    simp only [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, Units.val_neg]
    exact sq_eq_one_iff
  have hcard_one : (-1 : Fˣ) = 1 → Nat.card sqHom.ker = 1 := fun h1 ↦ by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩, ⟨1, one_mem _⟩⟩
    have ha := (hker_mem a.val).mp a.property
    have hb := (hker_mem b.val).mp b.property
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, h1]
  have hcard_two : (-1 : Fˣ) ≠ 1 → Nat.card sqHom.ker = 2 := fun hne ↦ by
    let e : sqHom.ker ≃ Bool :=
      { toFun := fun a ↦ decide (a.val = 1)
        invFun := fun b ↦ if b then ⟨1, one_mem _⟩ else
          ⟨-1, (hker_mem (-1)).mpr (Or.inr rfl)⟩
        left_inv := fun a ↦ Subtype.ext <| by
          rcases (hker_mem a.val).mp a.property with ha | ha
          · simp [ha]
          · simp [ha, hne]
        right_inv := fun b ↦ by
          cases b
          · simp [hne]
          · simp }
    simpa using Nat.card_congr e
  have hneg_even : Even (Fintype.card F) → (-1 : Fˣ) = 1 := fun heven ↦ by
    by_contra hne
    have hdvd : 2 ∣ Fintype.card Fˣ := by
      have hcard := Subgroup.card_subgroup_dvd_card sqHom.ker
      rw [hcard_two hne, Nat.card_eq_fintype_card] at hcard
      exact hcard
    rw [Fintype.card_units] at hdvd
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    obtain ⟨k, hk⟩ := heven
    obtain ⟨m, hm⟩ := hdvd
    omega
  have hneg_odd : Odd (Fintype.card F) → (-1 : Fˣ) ≠ 1 := fun hodd h1 ↦ by
    have h2zero : (1 : F) + 1 = 0 := by
      have := congrArg (fun u : Fˣ ↦ (u : F)) h1
      simpa [eq_neg_iff_add_eq_zero] using this.symm
    have hord : addOrderOf (1 : F) = 2 := by
      rw [addOrderOf_eq_iff (by omega)]
      refine ⟨by rw [two_nsmul]; exact h2zero, fun m hm hmpos ↦ ?_⟩
      interval_cases m
      simp
    have hdvd : 2 ∣ Fintype.card F := hord ▸ addOrderOf_dvd_card
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := hdvd
    omega
  exact ⟨fun he ↦ hcard_one (hneg_even he), fun ho ↦ hcard_two (hneg_odd ho)⟩

private lemma b0_add_one_le_card_vert {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hE : Nonempty G.edgeSet) :
    Nat.card G.ConnectedComponent + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := G.mem_edgeSet.mp he
  have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk u⟩
  let c₀ : G.ConnectedComponent := G.connectedComponentMk u
  have hu : u ∈ c₀.supp := rfl
  have hv : v ∈ c₀.supp := SimpleGraph.ConnectedComponent.sound huv.reachable.symm
  have h2 : 2 ≤ c₀.supp.ncard := by
    have hsub : ({u, v} : Set V) ⊆ c₀.supp := fun x hx ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Set.ncard_le_ncard hsub c₀.supp.toFinite
    rw [← Finset.coe_singleton v, ← Finset.coe_insert u, Set.ncard_coe_finset,
      Finset.card_pair (G.ne_of_adj huv)] at hle
    exact hle
  have h1 (c : G.ConnectedComponent) : 1 ≤ c.supp.ncard := by
    obtain ⟨w, hw⟩ := c.nonempty_supp
    simpa using Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hw) c.supp.toFinite
  have hsum := G.sum_connectedComponent_ncard_supp
  rw [Nat.card_eq_fintype_card, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)] at hsum
  have hrest :
      Fintype.card G.ConnectedComponent - 1 ≤ ∑ c ∈ Finset.univ.erase c₀, c.supp.ncard := by
    calc Fintype.card G.ConnectedComponent - 1
        = (Finset.univ.erase c₀).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ]
      _ = ∑ _c ∈ Finset.univ.erase c₀, 1 := by simp
      _ ≤ ∑ c ∈ Finset.univ.erase c₀, c.supp.ncard := Finset.sum_le_sum fun c _ ↦ h1 c
  have hpos : 1 ≤ Fintype.card G.ConnectedComponent := Fintype.card_pos
  rw [Nat.card_eq_fintype_card]
  omega

private lemma graphToricSubset_master_card {F V : Type*} [Field F] [Fintype F] [Fintype V]
    (G : SimpleGraph V) (hE : Nonempty G.edgeSet) :
    let q := Fintype.card F
    let n := Fintype.card V
    let b₀ := Nat.card G.ConnectedComponent
    let γ := nonBipartiteComponentCount G
    let sqHom : Fˣ →* Fˣ :=
      { toFun := (· ^ 2), map_one' := one_pow 2, map_mul' := fun _ _ ↦ mul_pow _ _ 2 }
    (γ = 0 → Nat.card ↥(graphToricSubset F G) = (q - 1) ^ (n - b₀ - 1)) ∧
    (0 < γ →
      Nat.card sqHom.ker ^ (γ - 1) * Nat.card ↥(graphToricSubset F G) =
        (q - 1) ^ (n - b₀ + γ - 1)) := by
  classical
  intro q n b₀ γ sqHom
  let Φ : (V → Fˣ) →* (G.edgeSet → Fˣ) := edgeMonomialHom G Fˣ
  let constH : Fˣ →* (G.edgeSet → Fˣ) := constMonoidHom G.edgeSet Fˣ
  let Δ : Subgroup (G.edgeSet → Fˣ) := constH.range
  let qMap : (G.edgeSet → Fˣ) →* ((G.edgeSet → Fˣ) ⧸ Δ) := QuotientGroup.mk' Δ
  let Ψ : (V → Fˣ) →* ((G.edgeSet → Fˣ) ⧸ Δ) := qMap.comp Φ
  -- Step 1: `↥(graphToricSubset F G) ≃ Ψ.range`.
  have htoric_equiv : ↥(graphToricSubset F G) ≃ Ψ.range :=
    { toFun := fun P ↦
        let x := (mem_graphToricSubset_iff_of_nonempty.mp P.property).choose
        ⟨Ψ x, ⟨x, rfl⟩⟩
      invFun := fun y ↦
        let x := y.property.choose
        ⟨graphToricPoint G x, graphToricPoint_mem_graphToricSubset G x⟩
      left_inv := fun P ↦ Subtype.ext <| by
        let x := (mem_graphToricSubset_iff_of_nonempty.mp P.property).choose
        have hx : P.val = graphToricPoint G x :=
          (mem_graphToricSubset_iff_of_nonempty.mp P.property).choose_spec
        let y : Ψ.range := ⟨Ψ x, ⟨x, rfl⟩⟩
        let x' := y.property.choose
        have hx' : Ψ x' = Ψ x := y.property.choose_spec
        have hq : qMap (Φ x') = qMap (Φ x) := hx'
        have hmem : Φ x' * (Φ x)⁻¹ ∈ Δ := by
          rw [← QuotientGroup.ker_mk' Δ, MonoidHom.mem_ker, map_mul, map_inv]
          change qMap (Φ x') * (qMap (Φ x))⁻¹ = 1
          rw [hq, mul_inv_cancel]
        obtain ⟨c, hc⟩ := hmem
        rw [hx, graphToricPoint_eq_iff]
        refine ⟨c, fun e ↦ ?_⟩
        have he := congrFun hc e
        change c = edgeMonomialValue x' e.val * (edgeMonomialValue x e.val)⁻¹ at he
        exact eq_mul_of_mul_inv_eq he.symm
      right_inv := fun y ↦ Subtype.ext <| by
        let x := y.property.choose
        have hx : Ψ x = y.val := y.property.choose_spec
        have hmem : graphToricPoint G x ∈ graphToricSubset F G :=
          graphToricPoint_mem_graphToricSubset G x
        let x' := (mem_graphToricSubset_iff_of_nonempty.mp hmem).choose
        have hx' : graphToricPoint G x = graphToricPoint G x' :=
          (mem_graphToricSubset_iff_of_nonempty.mp hmem).choose_spec
        obtain ⟨c, hc⟩ := (graphToricPoint_eq_iff G x x').mp hx'
        have hdiv : Φ x * (Φ x')⁻¹ = constH c := funext fun e ↦ by
          change edgeMonomialValue x e.val * (edgeMonomialValue x' e.val)⁻¹ = c
          rw [hc e, mul_inv_cancel_right]
        have hker : Φ x * (Φ x')⁻¹ ∈ qMap.ker := by
          rw [QuotientGroup.ker_mk' Δ, hdiv]
          exact ⟨c, rfl⟩
        rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hker
        change Ψ x' = y.val
        change qMap (Φ x') = y.val
        rw [← hker]
        exact hx }
  have hT_card : Nat.card ↥(graphToricSubset F G) = Nat.card Ψ.range :=
    Nat.card_congr htoric_equiv
  -- Step 2: Exact sequence product formula
  -- `Nat.card Ψ.range * Nat.card (Φ.range ⊓ Δ) * Nat.card Φ.ker = (q - 1) ^ n`.
  have hΦ_prod : Nat.card Φ.range * Nat.card Φ.ker = (q - 1) ^ n := by
    have h := Nat.card_congr (QuotientGroup.quotientKerEquivRange Φ).toEquiv
    have hlag := Subgroup.card_mul_index Φ.ker
    rw [Subgroup.index_eq_card, h, mul_comm] at hlag
    simpa [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_units, q, n] using hlag
  let qRestr : Φ.range →* ((G.edgeSet → Fˣ) ⧸ Δ) := qMap.comp Φ.range.subtype
  have hqRestr_range : qRestr.range = Ψ.range := by
    ext z
    simp only [MonoidHom.mem_range, MonoidHom.comp_apply, Subtype.exists, Φ, Ψ, qMap]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨Φ x, ⟨x, rfl⟩, rfl⟩
  have hqRestr_ker :
      Nat.card qRestr.ker = Nat.card ↥(Φ.range ⊓ Δ : Subgroup (G.edgeSet → Fˣ)) := by
    refine Nat.card_congr
      { toFun := fun u ↦ ⟨u.val.val, u.val.property, by
          have hu := u.property
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
            ← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hu
          exact hu⟩
        invFun := fun u ↦ ⟨⟨u.val, u.property.1⟩, by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
            ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
          exact u.property.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hqRestr_prod :
      Nat.card Ψ.range * Nat.card ↥(Φ.range ⊓ Δ : Subgroup (G.edgeSet → Fˣ)) =
        Nat.card Φ.range := by
    have h := Nat.card_congr (QuotientGroup.quotientKerEquivRange qRestr).toEquiv
    have hlag := Subgroup.card_mul_index qRestr.ker
    rw [Subgroup.index_eq_card, h, hqRestr_range, hqRestr_ker, mul_comm] at hlag
    exact hlag
  have hmaster :
      Nat.card ↥(graphToricSubset F G) *
          Nat.card ↥(Φ.range ⊓ Δ : Subgroup (G.edgeSet → Fˣ)) * Nat.card Φ.ker =
        (q - 1) ^ n := by
    rw [hT_card, hqRestr_prod, hΦ_prod]
  -- Step 3: Compute `Nat.card Φ.ker`.
  let compKer (c : G.ConnectedComponent) :=
    {y : c.supp → Fˣ // ∀ u v, (G.induce c.supp).Adj u v → y u * y v = 1}
  have hker_equiv : Φ.ker ≃ ((c : G.ConnectedComponent) → compKer c) :=
    { toFun := fun x c ↦ ⟨fun u ↦ x.val u.val, fun u v huv ↦ by
        have hx := congrFun x.property ⟨s(u.val, v.val), G.mem_edgeSet.mpr huv⟩
        simpa [Φ, edgeMonomialHom, edgeMonomialValue_mk] using hx⟩
      invFun := fun y ↦ ⟨fun v ↦ (y (G.connectedComponentMk v)).val ⟨v, rfl⟩,
        funext fun ⟨e, he⟩ ↦ by
          induction e using Sym2.ind with | _ u v =>
          have huv : G.Adj u v := G.mem_edgeSet.mp he
          have hcomp : G.connectedComponentMk v = G.connectedComponentMk u :=
            SimpleGraph.ConnectedComponent.sound huv.reachable.symm
          have hv : v ∈ (G.connectedComponentMk u).supp := hcomp
          have htr : ∀ {c' : G.ConnectedComponent} (hc : c' = G.connectedComponentMk u)
              (hv' : v ∈ c'.supp),
              (y c').val ⟨v, hv'⟩ = (y (G.connectedComponentMk u)).val ⟨v, hv⟩ := by
            rintro _ rfl _
            rfl
          have heq : (y (G.connectedComponentMk v)).val ⟨v, rfl⟩ =
              (y (G.connectedComponentMk u)).val ⟨v, hv⟩ := htr hcomp rfl
          have hcomp_adj : (G.induce (G.connectedComponentMk u).supp).Adj ⟨u, rfl⟩ ⟨v, hv⟩ := huv
          change edgeMonomialValue (fun w ↦ (y (G.connectedComponentMk w)).val ⟨w, rfl⟩) s(u, v) =
            1
          rw [edgeMonomialValue_mk, heq]
          exact (y (G.connectedComponentMk u)).property ⟨u, rfl⟩ ⟨v, hv⟩ hcomp_adj⟩
      left_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ rfl
      right_inv := fun y ↦ funext fun c ↦ Subtype.ext <| funext fun u ↦ by
        obtain ⟨u, hu⟩ := u
        have huc : G.connectedComponentMk u = c := hu
        cases huc
        rfl }
  have hker_prod : Nat.card Φ.ker = ∏ c : G.ConnectedComponent, Nat.card (compKer c) := by
    rw [Nat.card_congr hker_equiv, Nat.card_pi]
  have hcomp_card (c : G.ConnectedComponent) :
      Nat.card (compKer c) =
        if (G.induce c.supp).IsBipartite then q - 1 else Nat.card sqHom.ker := by
    split_ifs with hb
    · have h := comp_ker_natCard_of_isBipartite c.connected_toSimpleGraph hb Fˣ
      rwa [Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units] at h
    · exact comp_ker_natCard_of_not_isBipartite c.connected_toSimpleGraph hb Fˣ
  have hnb_card :
      (Finset.univ.filter fun c : G.ConnectedComponent ↦ ¬ (G.induce c.supp).IsBipartite).card =
        γ := by
    dsimp only [γ]
    rw [nonBipartiteComponentCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hb_card :
      (Finset.univ.filter fun c : G.ConnectedComponent ↦ (G.induce c.supp).IsBipartite).card =
        b₀ - γ := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset G.ConnectedComponent))
      (p := fun c ↦ (G.induce c.supp).IsBipartite)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hnb_card] at hsplit
    change (Finset.univ.filter fun c : G.ConnectedComponent ↦
        (G.induce c.supp).IsBipartite).card + γ = b₀ at hsplit
    omega
  have hΦ_ker_card : Nat.card Φ.ker = (q - 1) ^ (b₀ - γ) * Nat.card sqHom.ker ^ γ := by
    rw [hker_prod]
    have hprod_split := Finset.prod_filter_mul_prod_filter_not
      (s := (Finset.univ : Finset G.ConnectedComponent))
      (f := fun c ↦ Nat.card (compKer c))
      (p := fun c ↦ (G.induce c.supp).IsBipartite)
    rw [← hprod_split]
    have h1 :
        ∏ c ∈ Finset.univ.filter (fun c : G.ConnectedComponent ↦ (G.induce c.supp).IsBipartite),
            Nat.card (compKer c) = (q - 1) ^ (b₀ - γ) := by
      refine (Finset.prod_congr (g := fun _ ↦ q - 1) rfl fun c hc ↦ ?_).trans ?_
      · rw [hcomp_card]; split_ifs with hbp; exacts [rfl, absurd (Finset.mem_filter.mp hc).2 hbp]
      · rw [Finset.prod_const, hb_card]
    have h2 :
        ∏ c ∈ Finset.univ.filter
            (fun c : G.ConnectedComponent ↦ ¬ (G.induce c.supp).IsBipartite),
            Nat.card (compKer c) = Nat.card sqHom.ker ^ γ := by
      refine (Finset.prod_congr (g := fun _ ↦ Nat.card sqHom.ker) rfl fun c hc ↦ ?_).trans ?_
      · rw [hcomp_card]; split_ifs with hbp; exacts [absurd hbp (Finset.mem_filter.mp hc).2, rfl]
      · rw [Finset.prod_const, hnb_card]
    rw [h1, h2]
  -- Step 4: Relate `Φ.range ⊓ Δ` to `{c : Fˣ // constH c ∈ Φ.range}`.
  have hinter_equiv :
      ↥(Φ.range ⊓ Δ : Subgroup (G.edgeSet → Fˣ)) ≃ {c : Fˣ // constH c ∈ Φ.range} :=
    { toFun := fun u ↦ ⟨u.val (Classical.arbitrary G.edgeSet), by
        obtain ⟨c, hc⟩ := u.property.2
        have hc' : c = u.val (Classical.arbitrary G.edgeSet) := congrFun hc _
        simpa [← hc', ← hc] using u.property.1⟩
      invFun := fun c ↦ ⟨constH c.val, c.property, ⟨c.val, rfl⟩⟩
      left_inv := fun u ↦ Subtype.ext <| by
        obtain ⟨c, hc⟩ := u.property.2
        have hc' : c = u.val (Classical.arbitrary G.edgeSet) := congrFun hc _
        change constH (u.val (Classical.arbitrary G.edgeSet)) = u.val
        rw [← hc', hc]
      right_inv := fun _ ↦ rfl }
  have hinter_card :
      Nat.card ↥(Φ.range ⊓ Δ : Subgroup (G.edgeSet → Fˣ)) =
        Nat.card {c : Fˣ // constH c ∈ Φ.range} :=
    Nat.card_congr hinter_equiv
  have hq_pos : 0 < q - 1 := by
    have : 1 < q := Fintype.one_lt_card
    omega
  have hb0_le : b₀ + 1 ≤ n := b0_add_one_le_card_vert G hE
  have hγ_le : γ ≤ b₀ := by
    dsimp only [γ, b₀]
    rw [nonBipartiteComponentCount_def]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
  refine ⟨fun hγ0 ↦ ?_, fun hγ_pos ↦ ?_⟩
  · -- Case `γ = 0`: every component is bipartite, hence `G` is bipartite, so every `c` works.
    have hall_bip : ∀ c : G.ConnectedComponent, (G.induce c.supp).IsBipartite := by
      intro c
      by_contra hnc
      have : 0 < γ := by
        dsimp only [γ]
        rw [nonBipartiteComponentCount_def, Nat.card_pos_iff]
        exact ⟨⟨⟨c, hnc⟩⟩, Finite.of_fintype _⟩
      omega
    have hGbip : G.IsBipartite := by
      have hcol (c : G.ConnectedComponent) :
          ∃ col : c.toSimpleGraph →g (⊤ : SimpleGraph (Fin 2)), True :=
        let ⟨col⟩ := hall_bip c
        ⟨col, trivial⟩
      choose col _ using hcol
      exact ⟨G.homOfConnectedComponents col⟩
    obtain ⟨colG⟩ := hGbip
    have hall_c (c : Fˣ) : constH c ∈ Φ.range := by
      refine ⟨fun v ↦ if colG v = 0 then c else 1, funext fun ⟨e, he⟩ ↦ ?_⟩
      induction e using Sym2.ind with | _ u v =>
      have hcol : colG u ≠ colG v := colG.valid (G.mem_edgeSet.mp he)
      change edgeMonomialValue (fun w ↦ if colG w = 0 then c else 1) s(u, v) = c
      rw [edgeMonomialValue_mk]
      have _ := (colG u).isLt; have _ := (colG v).isLt
      have hne_val : (colG u).val ≠ (colG v).val := fun h ↦ hcol (Fin.ext h)
      by_cases hu : colG u = 0
      · have hv : colG v ≠ 0 := fun hv ↦ hne_val (by rw [hu, hv])
        simp [hu, hv]
      · have hv : colG v = 0 := Fin.ext (by
          have : (colG u).val ≠ 0 := fun h ↦ hu (Fin.ext h)
          omega)
        simp [hu, hv]
    have hinter_eq : Nat.card ↥(Φ.range ⊓ Δ : Subgroup (G.edgeSet → Fˣ)) = q - 1 := by
      rw [hinter_card, Nat.card_congr (Equiv.subtypeUnivEquiv hall_c), Nat.card_eq_fintype_card,
        Fintype.card_units]
    rw [hΦ_ker_card, hγ0, Nat.sub_zero, pow_zero, mul_one, hinter_eq] at hmaster
    have hexp : n = (n - b₀ - 1) + 1 + b₀ := by omega
    have hpow : (q - 1) ^ n = (q - 1) ^ (n - b₀ - 1) * (q - 1) * (q - 1) ^ b₀ := by
      conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
    rw [hpow] at hmaster
    exact Nat.mul_right_cancel hq_pos (Nat.mul_right_cancel (pow_pos hq_pos _) hmaster)
  · -- Case `0 < γ`: `constH c ∈ Φ.range` iff `c ∈ sqHom.range`.
    obtain ⟨⟨c₀, hc₀⟩⟩ := (Nat.card_pos_iff.mp hγ_pos).1
    have hconst_mem_iff (c : Fˣ) : constH c ∈ Φ.range ↔ c ∈ sqHom.range := by
      constructor
      · rintro ⟨x, hx⟩
        have hy : ∀ u v : c₀.supp, (G.induce c₀.supp).Adj u v → x u.val * x v.val = c := by
          intro u v huv
          have h := congrFun hx ⟨s(u.val, v.val), G.mem_edgeSet.mpr huv⟩
          simpa [Φ, edgeMonomialHom, edgeMonomialValue_mk, constH, constMonoidHom] using h
        obtain ⟨r⟩ := c₀.connected_toSimpleGraph.nonempty
        exact ⟨x r.val, (comp_solution_of_nonBipartite c₀.connected_toSimpleGraph hc₀ hy r).1⟩
      · rintro ⟨a, rfl⟩
        refine ⟨fun _ ↦ a, funext fun ⟨e, _⟩ ↦ ?_⟩
        induction e using Sym2.ind with | _ u v =>
        simp [Φ, edgeMonomialHom, edgeMonomialValue_mk, constH, constMonoidHom, sqHom, sq]
    have hinter_eq :
        Nat.card ↥(Φ.range ⊓ Δ : Subgroup (G.edgeSet → Fˣ)) = Nat.card sqHom.range := by
      rw [hinter_card]
      exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun c ↦ hconst_mem_iff c)
    have hsq_prod : Nat.card sqHom.range * Nat.card sqHom.ker = q - 1 := by
      have h := Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
      have hlag := Subgroup.card_mul_index sqHom.ker
      rw [Subgroup.index_eq_card, h, mul_comm] at hlag
      simpa [Nat.card_eq_fintype_card, Fintype.card_units, q] using hlag
    have hker_split :
        Nat.card sqHom.ker ^ γ = Nat.card sqHom.ker * Nat.card sqHom.ker ^ (γ - 1) := by
      conv_lhs => rw [show γ = 1 + (γ - 1) by omega, pow_add, pow_one]
    have hlhs :
        Nat.card ↥(graphToricSubset F G) *
            Nat.card ↥(Φ.range ⊓ Δ : Subgroup (G.edgeSet → Fˣ)) * Nat.card Φ.ker =
          (Nat.card sqHom.ker ^ (γ - 1) * Nat.card ↥(graphToricSubset F G)) *
            (q - 1) * (q - 1) ^ (b₀ - γ) := by
      rw [hinter_eq, hΦ_ker_card, hker_split]
      calc Nat.card ↥(graphToricSubset F G) * Nat.card sqHom.range *
              ((q - 1) ^ (b₀ - γ) * (Nat.card sqHom.ker * Nat.card sqHom.ker ^ (γ - 1)))
          = (Nat.card sqHom.ker ^ (γ - 1) * Nat.card ↥(graphToricSubset F G)) *
              (Nat.card sqHom.range * Nat.card sqHom.ker) * (q - 1) ^ (b₀ - γ) := by ring
        _ = (Nat.card sqHom.ker ^ (γ - 1) * Nat.card ↥(graphToricSubset F G)) *
              (q - 1) * (q - 1) ^ (b₀ - γ) := by rw [hsq_prod]
    have hexp : n = (n - b₀ + γ - 1) + 1 + (b₀ - γ) := by omega
    have hrhs : (q - 1) ^ n = (q - 1) ^ (n - b₀ + γ - 1) * (q - 1) * (q - 1) ^ (b₀ - γ) := by
      conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
    rw [hlhs, hrhs] at hmaster
    exact Nat.mul_right_cancel hq_pos (Nat.mul_right_cancel (pow_pos hq_pos _) hmaster)

/-- Cardinality of `graphToricSubset F G` over $\mathbb{F}_q$ when every connected component of
`G` is bipartite ($\gamma = 0$): $(q - 1)^{n - b_0(G) - 1}$. -/
theorem natCard_graphToricSubset_of_nonBipartiteCount_eq_zero {F V : Type*} [Field F] [Fintype F]
    [Fintype V] (G : SimpleGraph V) (hE : Nonempty G.edgeSet)
    (hγ : nonBipartiteComponentCount G = 0) :
    Nat.card ↥(graphToricSubset F G) =
      (Fintype.card F - 1) ^ (Fintype.card V - Nat.card G.ConnectedComponent - 1) :=
  (graphToricSubset_master_card (F := F) G hE).1 hγ

/-- Cardinality of `graphToricSubset F G` over $\mathbb{F}_q$ when $\gamma > 0$ and $q$ is even:
$(q - 1)^{n - b_0(G) + \gamma - 1}$. -/
theorem natCard_graphToricSubset_of_even {F V : Type*} [Field F] [Fintype F] [Fintype V]
    (G : SimpleGraph V) (hE : Nonempty G.edgeSet) (hγ : 0 < nonBipartiteComponentCount G)
    (hq : Even (Fintype.card F)) :
    Nat.card ↥(graphToricSubset F G) =
      (Fintype.card F - 1) ^
        (Fintype.card V - Nat.card G.ConnectedComponent + nonBipartiteComponentCount G - 1) := by
  have h := (graphToricSubset_master_card (F := F) G hE).2 hγ
  rw [(sq_ker_natCard_even_or_odd F).1 hq, one_pow, one_mul] at h
  exact h

/-- Multiplicative cardinality formula for `graphToricSubset F G` over $\mathbb{F}_q$ when
$\gamma > 0$ and $q$ is odd: $2^{\gamma - 1} \lvert X_G\rvert =
(q - 1)^{n - b_0(G) + \gamma - 1}$. -/
theorem natCard_graphToricSubset_of_odd {F V : Type*} [Field F] [Fintype F] [Fintype V]
    (G : SimpleGraph V) (hE : Nonempty G.edgeSet) (hγ : 0 < nonBipartiteComponentCount G)
    (hq : Odd (Fintype.card F)) :
    2 ^ (nonBipartiteComponentCount G - 1) * Nat.card ↥(graphToricSubset F G) =
      (Fintype.card F - 1) ^
        (Fintype.card V - Nat.card G.ConnectedComponent + nonBipartiteComponentCount G - 1) := by
  have h := (graphToricSubset_master_card (F := F) G hE).2 hγ
  rw [(sq_ker_natCard_even_or_odd F).2 hq] at h
  exact h

/-- Exact division formula for `Nat.card ↥(graphToricSubset F G)` over $\mathbb{F}_q$ when
$\gamma > 0$ and $q$ is odd. -/
theorem natCard_graphToricSubset_eq_div_of_odd {F V : Type*} [Field F] [Fintype F] [Fintype V]
    (G : SimpleGraph V) (hE : Nonempty G.edgeSet) (hγ : 0 < nonBipartiteComponentCount G)
    (hq : Odd (Fintype.card F)) :
    Nat.card ↥(graphToricSubset F G) =
      (Fintype.card F - 1) ^
        (Fintype.card V - Nat.card G.ConnectedComponent + nonBipartiteComponentCount G - 1) /
          2 ^ (nonBipartiteComponentCount G - 1) := by
  rw [← natCard_graphToricSubset_of_odd G hE hγ hq, mul_comm,
    Nat.mul_div_cancel _ (pow_pos (by omega) _)]

end GraphToricCardinality

/-! ### 7. Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete projective torus witness: $\lvert \mathbb{T}^{\mathrm{Fin}\, 3}(\mathbb{F}_3)\rvert
= (3 - 1)^{3 - 1} = 4$. -/
theorem natCard_projectiveTorus_fin_three_zmod_three :
    Nat.card ↥(projectiveTorus (ZMod 3) (Fin 3)) = 4 := by
  rw [natCard_projectiveTorus, ZMod.card, Fintype.card_fin]
  norm_num

/-- Concrete bipartite graph-toric witness: for the 4-cycle $C_4$ over $\mathbb{F}_3$,
$\lvert X_{C_4}\rvert = (3 - 1)^{4 - 1 - 1} = 4$. -/
theorem natCard_graphToricSubset_cycleGraph_four_zmod_three :
    Nat.card ↥(graphToricSubset (ZMod 3) (SimpleGraph.cycleGraph 4)) = 4 := by
  have hE : Nonempty (SimpleGraph.cycleGraph 4).edgeSet :=
    ⟨⟨s(0, 1), by decide⟩⟩
  have hbip : (SimpleGraph.cycleGraph 4).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun v : Fin 4 ↦ ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
    intro u v huv
    revert u v huv
    decide
  have hγ : nonBipartiteComponentCount (SimpleGraph.cycleGraph 4) = 0 := by
    rw [nonBipartiteComponentCount_def, Nat.card_eq_zero]
    left
    refine ⟨fun ⟨c, hc⟩ ↦ hc ?_⟩
    obtain ⟨col⟩ := hbip
    exact ⟨col.comp c.toSimpleGraph_hom⟩
  have hb₀ : Nat.card (SimpleGraph.cycleGraph 4).ConnectedComponent = 1 :=
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr (SimpleGraph.connected_cycleGraph_add_one)
  rw [natCard_graphToricSubset_of_nonBipartiteCount_eq_zero _ hE hγ, ZMod.card, Fintype.card_fin,
    hb₀]
  norm_num

/-- Concrete non-bipartite graph-toric witness: for the triangle $C_3$ over $\mathbb{F}_3$,
$\lvert X_{C_3}\rvert = (3 - 1)^{3 - 1 + 1 - 1} = 4$. -/
theorem natCard_graphToricSubset_cycleGraph_three_zmod_three :
    Nat.card ↥(graphToricSubset (ZMod 3) (SimpleGraph.cycleGraph 3)) = 4 := by
  have hE : Nonempty (SimpleGraph.cycleGraph 3).edgeSet :=
    ⟨⟨s(0, 1), by decide⟩⟩
  have hconn : (SimpleGraph.cycleGraph 3).Connected :=
    SimpleGraph.connected_cycleGraph_add_one
  have hb₀ : Nat.card (SimpleGraph.cycleGraph 3).ConnectedComponent = 1 :=
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
  have hnb : ¬ (SimpleGraph.cycleGraph 3).IsBipartite := by
    rintro ⟨col⟩
    have h01 : (col 0).val ≠ (col 1).val := fun h ↦ col.valid (by decide) (Fin.ext h)
    have h12 : (col 1).val ≠ (col 2).val := fun h ↦ col.valid (by decide) (Fin.ext h)
    have h20 : (col 2).val ≠ (col 0).val := fun h ↦ col.valid (by decide) (Fin.ext h)
    have _ := (col 0).isLt; have _ := (col 1).isLt; have _ := (col 2).isLt
    omega
  have hγ : nonBipartiteComponentCount (SimpleGraph.cycleGraph 3) = 1 := by
    rw [nonBipartiteComponentCount_def, Nat.card_eq_one_iff_unique]
    let c₀ : (SimpleGraph.cycleGraph 3).ConnectedComponent :=
      (SimpleGraph.cycleGraph 3).connectedComponentMk 0
    have hsub : Subsingleton (SimpleGraph.cycleGraph 3).ConnectedComponent :=
      hconn.preconnected.subsingleton_connectedComponent
    have hc₀ : ¬ ((SimpleGraph.cycleGraph 3).induce c₀.supp).IsBipartite := by
      rintro ⟨col⟩
      have hmem (v : Fin 3) : v ∈ c₀.supp :=
        SimpleGraph.ConnectedComponent.sound (hconn 0 v).symm
      exact hnb ⟨SimpleGraph.Coloring.mk (fun v ↦ col ⟨v, hmem v⟩) fun huv ↦ col.valid huv⟩
    refine ⟨⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩, ⟨c₀, hc₀⟩⟩
  have hodd : Odd (Fintype.card (ZMod 3)) := by rw [ZMod.card]; exact ⟨1, rfl⟩
  rw [natCard_graphToricSubset_eq_div_of_odd _ hE
    (by omega : 0 < nonBipartiteComponentCount (SimpleGraph.cycleGraph 3)) hodd,
    ZMod.card, Fintype.card_fin, hb₀, hγ]
  norm_num

/-- Concrete projective evaluation code witness: the degree-`1` projective evaluation code on
`projectiveTorus (ZMod 3) (Fin 3)` relative to coordinate `0` has dimension `3`. -/
theorem finrank_projEvalCode_projectiveTorus_fin_three_zmod_three :
    Module.finrank (ZMod 3)
      (projEvalCode (ZMod 3) (projectiveTorus (ZMod 3) (Fin 3)) 0 1) = 3 := by
  have hinj :
      Function.Injective
        (projEvalLinearMap (ZMod 3) (projectiveTorus (ZMod 3) (Fin 3)) 0 1) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hf_mem :
        f.val ∈ Submodule.span (ZMod 3)
          (Set.range (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) (ZMod 3))) := by
      rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
      exact f.property
    rw [Submodule.mem_span_range_iff_exists_fun] at hf_mem
    obtain ⟨c, hc⟩ := hf_mem
    have hf_eval (x : Fin 3 → ZMod 3) (hx : ∀ i, x i ≠ 0) :
        ∑ i : Fin 3, c i * x i = 0 := by
      have hne : x ≠ 0 := Function.ne_iff.mpr ⟨0, hx 0⟩
      let P : ℙ (ZMod 3) (Fin 3 → ZMod 3) := Projectivization.mk (ZMod 3) x hne
      have h0 := congrFun hf ⟨P, (mk_mem_projectiveTorus_iff x hne).mpr hx⟩
      simp only [Pi.zero_apply, projEvalLinearMap_apply] at h0
      rw [projHomogEval_mk (ZMod 3) 0 1 f x hne (hx 0),
        div_eq_zero_iff, or_iff_left (pow_ne_zero 1 (hx 0)), ← hc] at h0
      simpa [smul_eq_mul, mul_comm] using h0
    have h111 := hf_eval ![1, 1, 1] (by decide)
    have h112 := hf_eval ![1, 1, 2] (by decide)
    have h121 := hf_eval ![1, 2, 1] (by decide)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h111 h112 h121
    have hc2 : c 2 = 0 := by
      calc c 2 = (c 0 * 1 + c 1 * 1 + c 2 * 2) - (c 0 * 1 + c 1 * 1 + c 2 * 1) := by ring
        _ = 0 := by rw [h112, h111, sub_self]
    have hc1 : c 1 = 0 := by
      calc c 1 = (c 0 * 1 + c 1 * 2 + c 2 * 1) - (c 0 * 1 + c 1 * 1 + c 2 * 1) := by ring
        _ = 0 := by rw [h121, h111, sub_self]
    have hc0 : c 0 = 0 := by simpa [hc1, hc2] using h111
    apply Subtype.ext
    rw [← hc]
    simp [Fin.sum_univ_three, hc0, hc1, hc2]
  have hlin : LinearIndependent (ZMod 3) (fun i : Fin 3 ↦ (MvPolynomial.X i :
      MvPolynomial (Fin 3) (ZMod 3))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (MvPolynomial.eval (Pi.single i (1 : ZMod 3))) hg
    simp only [map_sum, map_zero, MvPolynomial.smul_eval, MvPolynomial.eval_X] at this
    rw [Finset.sum_eq_single i] at this
    · simpa using this
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have heq : Module.finrank (ZMod 3)
      (projEvalCode (ZMod 3) (projectiveTorus (ZMod 3) (Fin 3)) 0 1) =
      Module.finrank (ZMod 3) (MvPolynomial.homogeneousSubmodule (Fin 3) (ZMod 3) 1) :=
    (LinearEquiv.ofInjective _ hinj).finrank_eq.symm
  rw [heq, MvPolynomial.homogeneousSubmodule_one_eq_span_X, finrank_span_eq_card hlin,
    Fintype.card_fin]

end Witnesses

end InformationTheory
