module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import TauCeti.GroupTheory.Coxeter.Graph

import Mathlib.LinearAlgebra.Finsupp.LSum
import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Right-Angled Artin and Coxeter Groups: Definitions, Abelianization, and Retractions

Given a simple graph `Γ : SimpleGraph V`, this file constructs its right-angled Coxeter matrix
`Γ.rightAngledCoxeterMatrix` (`1` on the diagonal, `2` on adjacent vertices, and `0`, encoding `∞`,
on distinct nonadjacent vertices), its Right-Angled Artin Group `Γ.RightAngledArtinGroup`
(`TauCeti.ArtinGroup Γ.rightAngledCoxeterMatrix`), and its Right-Angled Coxeter Group
`Γ.RightAngledCoxeterGroup` (`Γ.rightAngledCoxeterMatrix.Group`).

We prove the abelianization isomorphism `A(Γ)/[A(Γ), A(Γ)] ≃* Multiplicative (V →₀ ℤ)` (and
`Multiplicative (V → ℤ)` when `V` is finite), infinite order and distinctness of standard
generators, and split retractions onto full induced subgraphs (`Γ.induce U`), yielding free abelian
retracts `ℤ^k` on `k`-cliques and free retracts `F_k` on `k`-anticliques.

## Main declarations

* `SimpleGraph.rightAngledCoxeterMatrix`: right-angled Coxeter matrix of a simple graph, satisfying
  `Γ.rightAngledCoxeterMatrix.graph = Γᶜ`.
* `SimpleGraph.RightAngledArtinGroup`, `SimpleGraph.raagGen`, `SimpleGraph.raagLift`,
  `SimpleGraph.RightAngledCoxeterGroup`, `SimpleGraph.rightAngledCoxeterSystem`,
  `SimpleGraph.racgSimple`, `SimpleGraph.racgLift`, `SimpleGraph.toRightAngledCoxeterGroup`:
  Right-Angled Artin Group `A(Γ)`, Right-Angled Coxeter Group `W(Γ)`, universal lifts, and
  canonical quotient epimorphism `A(Γ) →* W(Γ)`.
* `SimpleGraph.toFinsuppInt`, `SimpleGraph.abelianizationEquiv`,
  `SimpleGraph.abelianizationEquivPi`: abelianization isomorphisms
  `Abelianization A(Γ) ≃* Multiplicative (V →₀ ℤ)` and `Multiplicative (V → ℤ)`.
* `SimpleGraph.orderOf_raagGen`, `SimpleGraph.raagGen_injective`: infinite order and injectivity
  of standard Artin generators.
* `SimpleGraph.RightAngledArtinGroup.induceHom`, `SimpleGraph.RightAngledArtinGroup.retractHom`,
  `SimpleGraph.RightAngledArtinGroup.retractHom_comp_induceHom`: split injection and retraction
  onto full induced subgraphs `Γ.induce U`.
* `SimpleGraph.freeGroupEquivRightAngledArtinBot`, `SimpleGraph.completeRightAngledArtinEquiv`,
  `SimpleGraph.cliqueArtinEquiv`, `SimpleGraph.indepSetArtinEquiv`: specializations to edgeless
  and complete graphs, `k`-cliques, and `k`-anticliques.
-/

public section

noncomputable section

open TauCeti

namespace SimpleGraph

/-! ### Right-angled Coxeter matrices, Artin groups, and Coxeter groups -/

section Basic

variable {V : Type*} (Γ : SimpleGraph V)

/-- The right-angled Coxeter matrix associated to a simple graph `Γ`: diagonal entries are `1`,
entries on adjacent vertices are `2` (encoding commuting reflections or generators), and entries on
distinct nonadjacent vertices are `0` (encoding `∞`, i.e. no braid or torsion relation). -/
def rightAngledCoxeterMatrix : CoxeterMatrix V := by
  classical
  exact
    { M := fun u v ↦ if u = v then 1 else if Γ.Adj u v then 2 else 0
      isSymm := Matrix.IsSymm.ext fun u v ↦ by
        by_cases huv : u = v
        · subst v; simp
        · by_cases h : Γ.Adj u v
          · simp [huv, Ne.symm huv, h, h.symm]
          · have hvu : ¬ Γ.Adj v u := fun h' ↦ h h'.symm
            simp [huv, Ne.symm huv, h, hvu]
      diagonal := by simp
      off_diagonal := by
        intro u v huv
        simp only [ite_eq_right huv]
        split_ifs <;> decide }

/-- Definitional entry formula for `Γ.rightAngledCoxeterMatrix`. -/
theorem rightAngledCoxeterMatrix_def (u v : V) :
    Γ.rightAngledCoxeterMatrix u v =
      by classical exact if u = v then 1 else if Γ.Adj u v then 2 else 0 := by
  classical
  change (if u = v then 1 else if Γ.Adj u v then 2 else 0) = _
  congr

/-- Diagonal entries of `Γ.rightAngledCoxeterMatrix` equal `1`. -/
@[grind =]
theorem rightAngledCoxeterMatrix_apply_self (v : V) :
    Γ.rightAngledCoxeterMatrix v v = 1 :=
  Γ.rightAngledCoxeterMatrix.diagonal v

/-- Entries of `Γ.rightAngledCoxeterMatrix` on adjacent vertices equal `2`. -/
@[simp, grind =]
theorem rightAngledCoxeterMatrix_apply_of_adj {u v : V} (h : Γ.Adj u v) :
    Γ.rightAngledCoxeterMatrix u v = 2 := by
  classical
  simp [rightAngledCoxeterMatrix, h.ne, h]

/-- Entries of `Γ.rightAngledCoxeterMatrix` on distinct nonadjacent vertices equal `0`
(encoding `∞`). -/
@[simp, grind =]
theorem rightAngledCoxeterMatrix_apply_of_not_adj {u v : V} (huv : u ≠ v) (h : ¬ Γ.Adj u v) :
    Γ.rightAngledCoxeterMatrix u v = 0 := by
  classical
  simp [rightAngledCoxeterMatrix, huv, h]

/-- The Coxeter graph of the right-angled Coxeter matrix of `Γ` (which joins distinct vertices
whose entry is not `2`) is the complement simple graph `Γᶜ`. -/
@[simp, grind =]
theorem graph_rightAngledCoxeterMatrix : Γ.rightAngledCoxeterMatrix.graph = Γᶜ := by
  ext u v
  rw [CoxeterMatrix.graph_adj, compl_adj]
  by_cases huv : u = v
  · simp [huv]
  · by_cases h : Γ.Adj u v <;> simp [huv, h]

/-- The Right-Angled Artin Group `A(Γ)` associated to a simple graph `Γ`, realized as the
Artin--Tits group `TauCeti.ArtinGroup Γ.rightAngledCoxeterMatrix`. -/
abbrev RightAngledArtinGroup : Type _ := ArtinGroup Γ.rightAngledCoxeterMatrix

/-- The standard generator of the Right-Angled Artin Group `A(Γ)` corresponding to vertex `v`. -/
def raagGen (v : V) : Γ.RightAngledArtinGroup :=
  ArtinGroup.gen Γ.rightAngledCoxeterMatrix v

/-- Definitional equation for `Γ.raagGen v`. -/
theorem raagGen_def (v : V) :
    Γ.raagGen v = ArtinGroup.gen Γ.rightAngledCoxeterMatrix v := by
  rfl

/-- Adjacent vertices in `Γ` give commuting standard generators in `A(Γ)`. -/
theorem commute_raagGen_of_adj {u v : V} (h : Γ.Adj u v) :
    Commute (Γ.raagGen u) (Γ.raagGen v) :=
  ArtinGroup.gen_mul_gen_comm Γ.rightAngledCoxeterMatrix (Γ.rightAngledCoxeterMatrix_apply_of_adj h)

/-- Universal property of the Right-Angled Artin Group `A(Γ)`: any map `f : V → G` into a group
sending adjacent vertices to commuting elements extends to a homomorphism `A(Γ) →* G`. -/
def raagLift {G : Type*} [Group G] (f : V → G)
    (hcomm : ∀ {u v : V}, Γ.Adj u v → Commute (f u) (f v)) :
    Γ.RightAngledArtinGroup →* G :=
  ArtinGroup.lift Γ.rightAngledCoxeterMatrix ⟨f, (ArtinGroup.isLiftable_iff _ _).2 fun u v ↦ by
    by_cases huv : u = v
    · subst v; rfl
    · by_cases h : Γ.Adj u v
      · simpa only [CoxeterSystem.braidWord, Γ.rightAngledCoxeterMatrix_apply_of_adj h,
          Γ.rightAngledCoxeterMatrix_apply_of_adj h.symm, prod_map_alternatingWord_two] using
          (hcomm h).eq
      · have hvu : ¬ Γ.Adj v u := fun h' ↦ h h'.symm
        simp [CoxeterSystem.braidWord, Γ.rightAngledCoxeterMatrix_apply_of_not_adj huv h,
          Γ.rightAngledCoxeterMatrix_apply_of_not_adj (Ne.symm huv) hvu,
          CoxeterSystem.alternatingWord]⟩

/-- Definitional equation for `Γ.raagLift f hcomm`. -/
theorem raagLift_def {G : Type*} [Group G] (f : V → G)
    (hcomm : ∀ {u v : V}, Γ.Adj u v → Commute (f u) (f v)) :
    Γ.raagLift f hcomm =
      ArtinGroup.lift Γ.rightAngledCoxeterMatrix ⟨f, (ArtinGroup.isLiftable_iff _ _).2 fun u v ↦ by
        by_cases huv : u = v
        · subst v; rfl
        · by_cases h : Γ.Adj u v
          · simpa only [CoxeterSystem.braidWord, Γ.rightAngledCoxeterMatrix_apply_of_adj h,
              Γ.rightAngledCoxeterMatrix_apply_of_adj h.symm, prod_map_alternatingWord_two] using
              (hcomm h).eq
          · have hvu : ¬ Γ.Adj v u := fun h' ↦ h h'.symm
            simp [CoxeterSystem.braidWord, Γ.rightAngledCoxeterMatrix_apply_of_not_adj huv h,
              Γ.rightAngledCoxeterMatrix_apply_of_not_adj (Ne.symm huv) hvu,
              CoxeterSystem.alternatingWord]⟩ := by
  rfl

/-- `Γ.raagLift f hcomm` sends each standard Artin generator `Γ.raagGen v` to `f v`. -/
@[simp, grind =]
theorem raagLift_raagGen {G : Type*} [Group G] (f : V → G)
    (hcomm : ∀ {u v : V}, Γ.Adj u v → Commute (f u) (f v)) (v : V) :
    Γ.raagLift f hcomm (Γ.raagGen v) = f v :=
  ArtinGroup.lift_apply_gen _ _ v

/-- Homomorphisms out of `A(Γ)` are uniquely determined by their values on standard generators. -/
theorem raag_hom_ext {G : Type*} [Group G] {φ ψ : Γ.RightAngledArtinGroup →* G}
    (h : ∀ v : V, φ (Γ.raagGen v) = ψ (Γ.raagGen v)) : φ = ψ :=
  ArtinGroup.hom_ext Γ.rightAngledCoxeterMatrix h

/-- The Right-Angled Coxeter Group `W(Γ)` associated to a simple graph `Γ`, realized as the
Coxeter group `Γ.rightAngledCoxeterMatrix.Group`. -/
abbrev RightAngledCoxeterGroup : Type _ := Γ.rightAngledCoxeterMatrix.Group

/-- The canonical Coxeter system on `W(Γ)` with matrix `Γ.rightAngledCoxeterMatrix`. -/
def rightAngledCoxeterSystem : CoxeterSystem Γ.rightAngledCoxeterMatrix Γ.RightAngledCoxeterGroup :=
  Γ.rightAngledCoxeterMatrix.toCoxeterSystem

/-- Definitional equation for `Γ.rightAngledCoxeterSystem`. -/
theorem rightAngledCoxeterSystem_def :
    Γ.rightAngledCoxeterSystem = Γ.rightAngledCoxeterMatrix.toCoxeterSystem := by
  rfl

/-- The simple reflection generator of `W(Γ)` corresponding to vertex `v`. -/
def racgSimple (v : V) : Γ.RightAngledCoxeterGroup :=
  Γ.rightAngledCoxeterSystem.simple v

/-- Definitional equation for `Γ.racgSimple v`. -/
theorem racgSimple_def (v : V) :
    Γ.racgSimple v = Γ.rightAngledCoxeterSystem.simple v := by
  rfl

/-- Each simple reflection `Γ.racgSimple v` is an involution (`s * s = 1`). -/
@[simp, grind =]
theorem racgSimple_mul_self (v : V) : Γ.racgSimple v * Γ.racgSimple v = 1 :=
  Γ.rightAngledCoxeterSystem.simple_mul_simple_self v

/-- Each simple reflection `Γ.racgSimple v` satisfies `s ^ 2 = 1`. -/
@[simp, grind =]
theorem racgSimple_sq (v : V) : Γ.racgSimple v ^ 2 = 1 :=
  Γ.rightAngledCoxeterSystem.simple_sq v

/-- Each simple reflection `Γ.racgSimple v` equals its own inverse. -/
@[simp, grind =]
theorem racgSimple_inv (v : V) : (Γ.racgSimple v)⁻¹ = Γ.racgSimple v :=
  Γ.rightAngledCoxeterSystem.inv_simple v

/-- Adjacent vertices in `Γ` give commuting simple reflections in `W(Γ)`. -/
theorem commute_racgSimple_of_adj {u v : V} (h : Γ.Adj u v) :
    Commute (Γ.racgSimple u) (Γ.racgSimple v) :=
  Γ.rightAngledCoxeterSystem.commute_simple_of_eq_two (Γ.rightAngledCoxeterMatrix_apply_of_adj h)

/-- Universal property of the Right-Angled Coxeter Group `W(Γ)`: any map `f : V → M` into a monoid
sending every vertex to an involution and adjacent vertices to commuting elements extends to a
monoid homomorphism `W(Γ) →* M`. -/
def racgLift {M : Type*} [Monoid M] (f : V → M) (hsq : ∀ v : V, f v * f v = 1)
    (hcomm : ∀ {u v : V}, Γ.Adj u v → Commute (f u) (f v)) :
    Γ.RightAngledCoxeterGroup →* M :=
  Γ.rightAngledCoxeterSystem.lift ⟨f, fun u v ↦ by
    by_cases huv : u = v
    · subst v; simp [hsq u]
    · by_cases h : Γ.Adj u v
      · rw [Γ.rightAngledCoxeterMatrix_apply_of_adj h, pow_two, mul_assoc, ← mul_assoc (f v),
          (hcomm h.symm).eq, mul_assoc, hsq v, mul_one, hsq u]
      · simp [Γ.rightAngledCoxeterMatrix_apply_of_not_adj huv h]⟩

/-- Definitional equation for `Γ.racgLift f hsq hcomm`. -/
theorem racgLift_def {M : Type*} [Monoid M] (f : V → M) (hsq : ∀ v : V, f v * f v = 1)
    (hcomm : ∀ {u v : V}, Γ.Adj u v → Commute (f u) (f v)) :
    Γ.racgLift f hsq hcomm =
      Γ.rightAngledCoxeterSystem.lift ⟨f, fun u v ↦ by
        by_cases huv : u = v
        · subst v; simp [hsq u]
        · by_cases h : Γ.Adj u v
          · rw [Γ.rightAngledCoxeterMatrix_apply_of_adj h, pow_two, mul_assoc, ← mul_assoc (f v),
              (hcomm h.symm).eq, mul_assoc, hsq v, mul_one, hsq u]
          · simp [Γ.rightAngledCoxeterMatrix_apply_of_not_adj huv h]⟩ := by
  rfl

/-- `Γ.racgLift f hsq hcomm` sends each simple reflection `Γ.racgSimple v` to `f v`. -/
@[simp, grind =]
theorem racgLift_racgSimple {M : Type*} [Monoid M] (f : V → M) (hsq : ∀ v : V, f v * f v = 1)
    (hcomm : ∀ {u v : V}, Γ.Adj u v → Commute (f u) (f v)) (v : V) :
    Γ.racgLift f hsq hcomm (Γ.racgSimple v) = f v :=
  Γ.rightAngledCoxeterSystem.lift_apply_simple _ v

/-- Distinct simple reflections in `W(Γ)` are distinct group elements. -/
theorem racgSimple_injective : Function.Injective Γ.racgSimple := by
  classical
  intro u v huv
  by_contra hne
  let φ : Γ.RightAngledCoxeterGroup →* ℤˣ :=
    Γ.racgLift (fun w ↦ if w = u then -1 else 1)
      (fun w ↦ by split_ifs <;> decide)
      (fun _ ↦ Commute.all _ _)
  have h := congrArg φ huv
  simp [φ] at h
  exact hne h.symm

/-- Homomorphisms out of `W(Γ)` are uniquely determined by their values on simple reflections. -/
theorem racg_hom_ext {M : Type*} [MulOneClass M] {φ ψ : Γ.RightAngledCoxeterGroup →* M}
    (h : ∀ v : V, φ (Γ.racgSimple v) = ψ (Γ.racgSimple v)) : φ = ψ :=
  Γ.rightAngledCoxeterSystem.ext_simple h

/-- The canonical quotient epimorphism `A(Γ) →* W(Γ)` sending each standard Artin generator to the
corresponding simple reflection. -/
def toRightAngledCoxeterGroup : Γ.RightAngledArtinGroup →* Γ.RightAngledCoxeterGroup :=
  ArtinGroup.toCoxeterGroup Γ.rightAngledCoxeterSystem

/-- Definitional equation for `Γ.toRightAngledCoxeterGroup`. -/
theorem toRightAngledCoxeterGroup_def :
    Γ.toRightAngledCoxeterGroup = ArtinGroup.toCoxeterGroup Γ.rightAngledCoxeterSystem := by
  rfl

/-- The quotient map `A(Γ) →* W(Γ)` sends `Γ.raagGen v` to `Γ.racgSimple v`. -/
@[simp, grind =]
theorem toRightAngledCoxeterGroup_raagGen (v : V) :
    Γ.toRightAngledCoxeterGroup (Γ.raagGen v) = Γ.racgSimple v :=
  ArtinGroup.toCoxeterGroup_gen Γ.rightAngledCoxeterSystem v

/-- The canonical quotient homomorphism `A(Γ) →* W(Γ)` is surjective. -/
theorem toRightAngledCoxeterGroup_surjective :
    Function.Surjective Γ.toRightAngledCoxeterGroup :=
  ArtinGroup.toCoxeterGroup_surjective Γ.rightAngledCoxeterSystem

/-! ### Abelianization, generator order, and induced-subgraph retractions -/

/-- Canonical homomorphism from `A(Γ)` to the free abelian group `Multiplicative (V →₀ ℤ)` sending
vertex `v` to the `v`-th standard basis vector. -/
def toFinsuppInt : Γ.RightAngledArtinGroup →* Multiplicative (V →₀ ℤ) :=
  Γ.raagLift (fun v ↦ Multiplicative.ofAdd (Finsupp.single v (1 : ℤ))) (fun _ ↦ Commute.all _ _)

/-- Definitional equation for `Γ.toFinsuppInt`. -/
theorem toFinsuppInt_def :
    Γ.toFinsuppInt =
      Γ.raagLift (fun v ↦ Multiplicative.ofAdd (Finsupp.single v (1 : ℤ)))
        (fun _ ↦ Commute.all _ _) := by
  rfl

/-- `Γ.toFinsuppInt` maps `Γ.raagGen v` to the `v`-th basis vector in `Multiplicative (V →₀ ℤ)`.
-/
@[simp, grind =]
theorem toFinsuppInt_raagGen (v : V) :
    Γ.toFinsuppInt (Γ.raagGen v) = Multiplicative.ofAdd (Finsupp.single v (1 : ℤ)) := by
  rw [toFinsuppInt_def, raagLift_raagGen]

/-- The abelianization of the Right-Angled Artin Group `A(Γ)` is canonically isomorphic to the free
abelian group `Multiplicative (V →₀ ℤ)` on `V`. -/
def abelianizationEquiv :
    Group.Abelianization Γ.RightAngledArtinGroup ≃* Multiplicative (V →₀ ℤ) :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift Γ.toFinsuppInt)
    (AddMonoidHom.toMultiplicativeLeft (Finsupp.liftAddHom fun v ↦
      zmultiplesHom (Additive (Group.Abelianization Γ.RightAngledArtinGroup))
        (Additive.ofMul (Group.Abelianization.of (Γ.raagGen v)))))
    (by apply Group.Abelianization.hom_ext; apply Γ.raag_hom_ext; intro v; simp)
    (by apply MonoidHom.toAdditive.injective; ext v; simp)

/-- Definitional equation for `Γ.abelianizationEquiv`. -/
theorem abelianizationEquiv_def :
    Γ.abelianizationEquiv =
      MonoidHom.toMulEquiv
        (Group.Abelianization.lift Γ.toFinsuppInt)
        (AddMonoidHom.toMultiplicativeLeft (Finsupp.liftAddHom fun v ↦
          zmultiplesHom (Additive (Group.Abelianization Γ.RightAngledArtinGroup))
            (Additive.ofMul (Group.Abelianization.of (Γ.raagGen v)))))
        (by apply Group.Abelianization.hom_ext; apply Γ.raag_hom_ext; intro v; simp)
        (by apply MonoidHom.toAdditive.injective; ext v; simp) := by
  rfl

/-- `Γ.abelianizationEquiv` sends the abelianization class of `Γ.raagGen v` to `Finsupp.single v 1`.
-/
@[simp, grind =]
theorem abelianizationEquiv_of_raagGen (v : V) :
    Γ.abelianizationEquiv (Group.Abelianization.of (Γ.raagGen v)) =
      Multiplicative.ofAdd (Finsupp.single v (1 : ℤ)) := by
  simp [abelianizationEquiv]

/-- Inverse of `Γ.abelianizationEquiv` on scaled basis elements `Finsupp.single v n`. -/
@[simp, grind =]
theorem abelianizationEquiv_symm_single (v : V) (n : ℤ) :
    Γ.abelianizationEquiv.symm (Multiplicative.ofAdd (Finsupp.single v n)) =
      Group.Abelianization.of (Γ.raagGen v) ^ n := by
  simp [abelianizationEquiv]

/-- For a finite vertex type `V`, the abelianization of `A(Γ)` is canonically isomorphic to
`Multiplicative (V → ℤ)`. -/
def abelianizationEquivPi [Fintype V] :
    Group.Abelianization Γ.RightAngledArtinGroup ≃* Multiplicative (V → ℤ) :=
  Γ.abelianizationEquiv.trans
    (AddEquiv.toMultiplicative (Finsupp.linearEquivFunOnFinite ℤ ℤ V).toAddEquiv)

/-- Definitional factorization of `Γ.abelianizationEquivPi`. -/
theorem abelianizationEquivPi_def [Fintype V] :
    Γ.abelianizationEquivPi =
      Γ.abelianizationEquiv.trans
        (AddEquiv.toMultiplicative (Finsupp.linearEquivFunOnFinite ℤ ℤ V).toAddEquiv) := by
  rfl

/-- `Γ.abelianizationEquivPi` sends the abelianization class of `Γ.raagGen v` to `Pi.single v 1`. -/
@[simp, grind =]
theorem toAdd_abelianizationEquivPi_of_raagGen [Fintype V] [DecidableEq V] (v : V) :
    (Γ.abelianizationEquivPi (Group.Abelianization.of (Γ.raagGen v))).toAdd = Pi.single v 1 := by
  ext u; simp [abelianizationEquivPi]

/-- Every standard generator of `A(Γ)` has infinite order (`orderOf = 0`). -/
@[simp, grind =]
theorem orderOf_raagGen (v : V) : orderOf (Γ.raagGen v) = 0 :=
  ArtinGroup.orderOf_gen Γ.rightAngledCoxeterMatrix v

/-- Distinct vertices of `Γ` represent distinct standard generators of `A(Γ)`. -/
theorem raagGen_injective : Function.Injective Γ.raagGen := by
  intro u v huv
  have h := congrArg (Multiplicative.toAdd ∘ Γ.toFinsuppInt) huv
  simp only [Function.comp_apply, toFinsuppInt_raagGen, toAdd_ofAdd] at h
  by_contra hne
  have hu := Finsupp.ext_iff.mp h u
  simp [hne] at hu

/-- Canonical homomorphism `(Γ.induce U).RightAngledArtinGroup →* Γ.RightAngledArtinGroup` induced
by a vertex subset `U : Set V`. -/
def RightAngledArtinGroup.induceHom (U : Set V) :
    (Γ.induce U).RightAngledArtinGroup →* Γ.RightAngledArtinGroup :=
  (Γ.induce U).raagLift (fun u ↦ Γ.raagGen u.val) (fun h ↦ Γ.commute_raagGen_of_adj h)

/-- Definitional equation for `RightAngledArtinGroup.induceHom Γ U`. -/
theorem RightAngledArtinGroup.induceHom_def (U : Set V) :
    RightAngledArtinGroup.induceHom Γ U =
      (Γ.induce U).raagLift (fun u ↦ Γ.raagGen u.val) (fun h ↦ Γ.commute_raagGen_of_adj h) := by
  rfl

/-- Evaluation of `RightAngledArtinGroup.induceHom Γ U` on a generator of `A(Γ[U])`. -/
@[simp, grind =]
theorem RightAngledArtinGroup.induceHom_raagGen (U : Set V) (u : U) :
    RightAngledArtinGroup.induceHom Γ U ((Γ.induce U).raagGen u) = Γ.raagGen u.val := by
  rw [RightAngledArtinGroup.induceHom_def, raagLift_raagGen]

private lemma retractGen_comm (U : Set V) {u v : V} (h : Γ.Adj u v) :
    Commute (by classical exact if hu : u ∈ U then (Γ.induce U).raagGen ⟨u, hu⟩ else 1)
      (by classical exact if hv : v ∈ U then (Γ.induce U).raagGen ⟨v, hv⟩ else 1) := by
  classical
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
  · simp only [hu, hv, ↓reduceDIte]
    exact (Γ.induce U).commute_raagGen_of_adj h
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

/-- Canonical retraction `Γ.RightAngledArtinGroup →* (Γ.induce U).RightAngledArtinGroup` sending
generators in `U` to themselves and generators outside `U` to `1`. -/
def RightAngledArtinGroup.retractHom (U : Set V) :
    Γ.RightAngledArtinGroup →* (Γ.induce U).RightAngledArtinGroup :=
  Γ.raagLift (fun v ↦ by classical exact if hv : v ∈ U then (Γ.induce U).raagGen ⟨v, hv⟩ else 1)
    fun h ↦ Γ.retractGen_comm U h

/-- Generator evaluation formula for `RightAngledArtinGroup.retractHom Γ U`. -/
theorem RightAngledArtinGroup.retractHom_def (U : Set V) (v : V) :
    RightAngledArtinGroup.retractHom Γ U (Γ.raagGen v) =
      by classical exact if hv : v ∈ U then (Γ.induce U).raagGen ⟨v, hv⟩ else 1 :=
  Γ.raagLift_raagGen _ (fun h ↦ Γ.retractGen_comm U h) v

/-- `RightAngledArtinGroup.retractHom Γ U` maps generators in `U` to themselves. -/
@[simp, grind =]
theorem RightAngledArtinGroup.retractHom_raagGen_of_mem (U : Set V) {v : V} (hv : v ∈ U) :
    RightAngledArtinGroup.retractHom Γ U (Γ.raagGen v) = (Γ.induce U).raagGen ⟨v, hv⟩ := by
  classical
  rw [RightAngledArtinGroup.retractHom_def, dite_eq_left hv]

/-- `RightAngledArtinGroup.retractHom Γ U` kills generators outside `U`. -/
@[simp, grind =]
theorem RightAngledArtinGroup.retractHom_raagGen_of_notMem (U : Set V) {v : V} (hv : v ∉ U) :
    RightAngledArtinGroup.retractHom Γ U (Γ.raagGen v) = 1 := by
  classical
  rw [RightAngledArtinGroup.retractHom_def, dite_eq_right hv]

/-- The retraction `RightAngledArtinGroup.retractHom Γ U` is a left inverse to
`RightAngledArtinGroup.induceHom Γ U`. -/
@[simp, grind =]
theorem RightAngledArtinGroup.retractHom_comp_induceHom (U : Set V) :
    (RightAngledArtinGroup.retractHom Γ U).comp (RightAngledArtinGroup.induceHom Γ U) =
      MonoidHom.id _ := by
  apply (Γ.induce U).raag_hom_ext; intro u; simp [u.property]

/-- Pointwise left-inverse identity for `RightAngledArtinGroup.retractHom Γ U` and `induceHom`. -/
@[simp, grind =]
theorem RightAngledArtinGroup.retractHom_induceHom_apply (U : Set V)
    (x : (Γ.induce U).RightAngledArtinGroup) :
    RightAngledArtinGroup.retractHom Γ U (RightAngledArtinGroup.induceHom Γ U x) = x :=
  DFunLike.congr_fun (RightAngledArtinGroup.retractHom_comp_induceHom Γ U) x

/-- For every subset `U ⊆ V`, the induced homomorphism `A(Γ[U]) →* A(Γ)` is injective. -/
theorem RightAngledArtinGroup.induceHom_injective (U : Set V) :
    Function.Injective (RightAngledArtinGroup.induceHom Γ U) :=
  Function.LeftInverse.injective (RightAngledArtinGroup.retractHom_induceHom_apply Γ U)

/-- For every subset `U ⊆ V`, the retraction `A(Γ) →* A(Γ[U])` is surjective. -/
theorem RightAngledArtinGroup.retractHom_surjective (U : Set V) :
    Function.Surjective (RightAngledArtinGroup.retractHom Γ U) :=
  Function.RightInverse.surjective (RightAngledArtinGroup.retractHom_induceHom_apply Γ U)

/-- On an edgeless graph `⊥`, the Right-Angled Artin Group is canonically isomorphic to
`FreeGroup V`. -/
def freeGroupEquivRightAngledArtinBot :
    FreeGroup V ≃* (⊥ : SimpleGraph V).RightAngledArtinGroup :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift (⊥ : SimpleGraph V).raagGen)
    ((⊥ : SimpleGraph V).raagLift FreeGroup.of (fun h ↦ False.elim h))
    (by ext v; simp)
    (by apply (⊥ : SimpleGraph V).raag_hom_ext; intro v; simp)

/-- `freeGroupEquivRightAngledArtinBot` maps free generators `FreeGroup.of v` to standard Artin
generators. -/
@[simp, grind =]
theorem freeGroupEquivRightAngledArtinBot_of (v : V) :
    freeGroupEquivRightAngledArtinBot (FreeGroup.of v) = (⊥ : SimpleGraph V).raagGen v := by
  simp [freeGroupEquivRightAngledArtinBot]

/-- The inverse of `freeGroupEquivRightAngledArtinBot` sends standard Artin generators to
`FreeGroup.of v`. -/
@[simp, grind =]
theorem freeGroupEquivRightAngledArtinBot_symm_raagGen (v : V) :
    freeGroupEquivRightAngledArtinBot.symm ((⊥ : SimpleGraph V).raagGen v) = FreeGroup.of v := by
  simp [freeGroupEquivRightAngledArtinBot]

/-- On a complete graph `⊤`, the Right-Angled Artin Group is canonically isomorphic to the free
abelian group `Multiplicative (V →₀ ℤ)`. -/
def completeRightAngledArtinEquiv :
    (⊤ : SimpleGraph V).RightAngledArtinGroup ≃* Multiplicative (V →₀ ℤ) := by
  have hcomm_all : ∀ u v : V,
      Commute ((⊤ : SimpleGraph V).raagGen u) ((⊤ : SimpleGraph V).raagGen v) := by
    intro u v
    rcases eq_or_ne u v with rfl | huv
    · exact Commute.refl _
    · exact (⊤ : SimpleGraph V).commute_raagGen_of_adj huv
  have hcomm_grp : IsMulCommutative (⊤ : SimpleGraph V).RightAngledArtinGroup := by
    have htop := Subgroup.isMulCommutative_closure
      (k := Set.range (⊤ : SimpleGraph V).raagGen)
      (by rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _; exact hcomm_all u v)
    have hrange : Set.range (⊤ : SimpleGraph V).raagGen =
        Set.range (ArtinGroup.gen (⊤ : SimpleGraph V).rightAngledCoxeterMatrix) := rfl
    rw [hrange, ArtinGroup.closure_range_gen] at htop
    exact ⟨⟨fun a b ↦
      congrArg Subtype.val (mul_comm' (⟨a, Subgroup.mem_top a⟩ : (⊤ : Subgroup _))
        ⟨b, Subgroup.mem_top b⟩)⟩⟩
  have hbij : Function.Bijective
      (Group.Abelianization.of : (⊤ : SimpleGraph V).RightAngledArtinGroup →
        Group.Abelianization (⊤ : SimpleGraph V).RightAngledArtinGroup) :=
    ⟨Group.Abelianization.of_injective, QuotientGroup.mk_surjective⟩
  exact (MulEquiv.ofBijective Group.Abelianization.of hbij).trans
    (⊤ : SimpleGraph V).abelianizationEquiv

/-- `completeRightAngledArtinEquiv` maps `raagGen v` to the `v`-th standard basis vector. -/
@[simp, grind =]
theorem completeRightAngledArtinEquiv_raagGen (v : V) :
    completeRightAngledArtinEquiv ((⊤ : SimpleGraph V).raagGen v) =
      Multiplicative.ofAdd (Finsupp.single v (1 : ℤ)) := by
  change (⊤ : SimpleGraph V).abelianizationEquiv
      (Group.Abelianization.of ((⊤ : SimpleGraph V).raagGen v)) = _
  exact (⊤ : SimpleGraph V).abelianizationEquiv_of_raagGen v

private lemma induce_eq_bot_of_isIndepSet {U : Set V} (hU : Γ.IsIndepSet U) :
    Γ.induce U = ⊥ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [induce_adj, bot_adj, iff_false]
  exact fun hadj ↦ hU hu hv hadj.ne hadj

private def raagCongr {Γ₁ Γ₂ : SimpleGraph V} (h : Γ₁ = Γ₂) :
    Γ₁.RightAngledArtinGroup ≃* Γ₂.RightAngledArtinGroup :=
  h ▸ MulEquiv.refl _

/-- Every `k`-clique `C : Finset V` in `Γ` generates an induced retract `A(Γ[C])` isomorphic to
`Multiplicative (Fin k → ℤ)`. -/
def cliqueArtinEquiv {k : ℕ} {C : Finset V} (hC : Γ.IsNClique k C) :
    (Γ.induce (C : Set V)).RightAngledArtinGroup ≃* Multiplicative (Fin k → ℤ) := by
  have htop : Γ.induce (C : Set V) = ⊤ := induce_eq_top.mpr hC.isClique
  have eFin : (C : Set V) ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hC.card_eq])
  exact (raagCongr htop).trans <|
    completeRightAngledArtinEquiv.trans <|
      (AddEquiv.toMultiplicative (Finsupp.domLCongr (R := ℤ) (M := ℤ) eFin).toAddEquiv).trans
        (AddEquiv.toMultiplicative (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin k)).toAddEquiv)

/-- Every `k`-independent set (`k`-anticlique) `I : Finset V` in `Γ` generates an induced retract
`A(Γ[I])` isomorphic to the free group `FreeGroup (Fin k)`. -/
def indepSetArtinEquiv {k : ℕ} {I : Finset V} (hI : Γ.IsNIndepSet k I) :
    (Γ.induce (I : Set V)).RightAngledArtinGroup ≃* FreeGroup (Fin k) := by
  have hbot : Γ.induce (I : Set V) = ⊥ := Γ.induce_eq_bot_of_isIndepSet hI.isIndepSet
  have eFin : (I : Set V) ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hI.card_eq])
  exact (raagCongr hbot).trans <|
    freeGroupEquivRightAngledArtinBot.symm.trans (FreeGroup.freeGroupCongr eFin)

end Basic

end SimpleGraph

end
