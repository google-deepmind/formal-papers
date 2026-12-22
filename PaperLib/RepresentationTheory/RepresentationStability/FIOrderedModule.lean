module

public import PaperLib.RepresentationTheory.RepresentationStability.FIOrdered
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Finiteness.Prod

/-!
# $\mathrm{FB}$-Modules, $\mathrm{FI}_{d,o}$-Modules, Singular Homology, and Free Modules

Representation theory of the category $\mathrm{FI}_{d,o}$: $\mathrm{FB}$-modules,
$\mathrm{FI}_{d,o}$-modules, submodules, quotients, singular homology functors from
$\mathrm{FI}_{d,o}$-spaces, representable free modules $M^{\mathrm{FI}_{d,o}}(n)$ with
their exact rank formula, and the left adjoint free-module functor $M^{\mathrm{FI}_{d,o}}(W)$.

## Main declarations

* `FBModule`, `FBModule.Hom`, `FBModule.IsGeneratedInDegreeLE`, `FBModule.IsFinitelyGenerated`,
  `FBModule.singleReg`, `FBModule.truncate`, `FBModule.freeOnFinset`:
  $\mathrm{FB}$-modules (sequences of $\mathfrak{S}_n$-representations) and finiteness
  predicates.
* `FIOrderedModule`, `FIOrderedModule.Hom`, `FIOrderedModule.Iso`, `FIOrderedModule.toFBModule`,
  `FIOrderedSubmodule`, `FIOrderedModule.Hom.ker`, `FIOrderedModule.Hom.range`:
  $\mathrm{FI}_{d,o}$-modules, morphisms, submodules, kernels, and ranges.
* `FIOrderedSpace.singularHomologyModule`: singular homology $\mathrm{FI}_{d,o}$-module
  associated to a topological $\mathrm{FI}_{d,o}$-space.
* `FIOrderedModule.freeMod`, `FIOrderedModule.finrank_freeMod`, `FIOrderedModule.freeModOfFB`,
  `FIOrderedModule.freeModOfFBHomEquiv`, `FIOrderedModule.freeModOfFB_isFiniteDegree`,
  `FIOrderedModule.freeModOfFBSingleRegIso`: representable free modules, rank formula
  $m! \binom{m - n + d - 1}{d - 1}$, and the left adjoint free-module functor
  $M^{\mathrm{FI}_{d,o}}(W)$ via right-$\mathfrak{S}_n$ orbit representatives.

## References

* Nicholas Wawrykow, *Homology Generators and Relations for the Ordered Configuration Space of a
  Star Graph*, arXiv:2401.13821 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum

universe u v w z

namespace RepresentationStability

/-! ### $\mathrm{FB}$-Modules -/

/-- An $\mathrm{FB}$-module over a commutative ring $R$: a sequence of $R$-modules equipped with
$R$-linear actions of the symmetric groups $\mathfrak{S}_n$. -/
structure FBModule (R : Type u) [CommRing R] : Type (max u (v + 1)) where
  /-- The underlying $R$-module carrier at degree $n$. -/
  obj : ℕ → Type v
  [instAddCommGroup : ∀ n, AddCommGroup (obj n)]
  [instModule : ∀ n, Module R (obj n)]
  [instDistribMulAction : ∀ n, DistribMulAction (Equiv.Perm (Fin n)) (obj n)]
  [instSMulCommClass : ∀ n, SMulCommClass (Equiv.Perm (Fin n)) R (obj n)]

attribute [instance] FBModule.instAddCommGroup FBModule.instModule
  FBModule.instDistribMulAction FBModule.instSMulCommClass

namespace FBModule
variable {R : Type u} [CommRing R]

/-- A morphism of $\mathrm{FB}$-modules: a degreewise $\mathfrak{S}_n$-equivariant $R$-linear
map. -/
@[ext] structure Hom (V : FBModule.{u, v} R) (W : FBModule.{u, w} R) : Type (max u v w) where
  /-- Degree-$n$ $R$-linear map. -/
  app : ∀ n, V.obj n →ₗ[R] W.obj n
  /-- $\mathfrak{S}_n$-equivariance at each degree. -/
  map_smul' : ∀ n (σ : Equiv.Perm (Fin n)) (x : V.obj n), app n (σ • x) = σ • app n x

/-- An $\mathrm{FB}$-module $W$ is generated in degree $\le N$ if $W_n$ is subsingleton for all
$n > N$. -/
def IsGeneratedInDegreeLE (W : FBModule.{u, v} R) (N : ℕ) : Prop :=
  ∀ n, N < n → Subsingleton (W.obj n)

/-- An $\mathrm{FB}$-module $W$ is finitely generated if it is supported in bounded degree and
every $W_n$ is finitely generated over $R$. -/
def IsFinitelyGenerated (W : FBModule.{u, v} R) : Prop :=
  (∃ N, W.IsGeneratedInDegreeLE N) ∧ ∀ n, Module.Finite R (W.obj n)

lemma IsGeneratedInDegreeLE.mono {W : FBModule.{u, v} R} {N₁ N₂ : ℕ}
    (h : W.IsGeneratedInDegreeLE N₁) (hle : N₁ ≤ N₂) : W.IsGeneratedInDegreeLE N₂ :=
  fun n hn ↦ h n (lt_of_le_of_lt hle hn)

lemma IsGeneratedInDegreeLE.eq_zero {W : FBModule.{u, v} R} {N n : ℕ}
    (h : W.IsGeneratedInDegreeLE N) (hn : N < n) (x : W.obj n) : x = 0 :=
  @Subsingleton.elim _ (h n hn) x 0

variable (R) in
/-- Left regular $\mathfrak{S}_k$-action on `ι → (Equiv.Perm (Fin k) →₀ R)`. -/
@[instance_reducible]
noncomputable def piRegAction (k : ℕ) (ι : Type*) :
    DistribMulAction (Equiv.Perm (Fin k)) (ι → (Equiv.Perm (Fin k) →₀ R)) where
  smul σ f i := (f i).mapDomain (fun τ ↦ σ * τ)
  one_smul f := funext fun i ↦ by
    change (f i).mapDomain (fun τ ↦ (1 : Equiv.Perm (Fin k)) * τ) = f i; simp
  mul_smul σ τ f := funext fun i ↦ by
    change (f i).mapDomain (fun ρ ↦ (σ * τ) * ρ) =
      ((f i).mapDomain (fun ρ ↦ τ * ρ)).mapDomain (fun ρ ↦ σ * ρ)
    rw [← Finsupp.mapDomain_comp]; rfl
  smul_zero _ := funext fun _ ↦ Finsupp.mapDomain_zero
  smul_add _ _ _ := funext fun _ ↦ Finsupp.mapDomain_add

variable (R) in
/-- Commutativity of the left regular $\mathfrak{S}_k$-action with $R$-scalar multiplication. -/
lemma piRegSMulComm (k : ℕ) (ι : Type*) :
    let _ := piRegAction R k ι
    SMulCommClass (Equiv.Perm (Fin k)) R (ι → (Equiv.Perm (Fin k) →₀ R)) :=
  let _ := piRegAction R k ι
  { smul_comm := fun σ r f ↦ funext fun i ↦ by
      change (r • f i).mapDomain (fun τ ↦ σ * τ) = r • (f i).mapDomain (fun τ ↦ σ * τ)
      exact Finsupp.mapDomain_smul r (f i) }

variable (R) in
/-- Regular $\mathrm{FB}$-module supported in degree `n`. -/
noncomputable def singleReg (n : ℕ) : FBModule.{u, u} R where
  obj k := PLift (k = n) → (Equiv.Perm (Fin k) →₀ R)
  instDistribMulAction k := piRegAction R k _
  instSMulCommClass k := piRegSMulComm R k _

/-- Truncating an $\mathrm{FB}$-module $W$ to degrees $\le N$. -/
def truncate (W : FBModule.{u, v} R) (N : ℕ) : FBModule.{u, v} R where
  obj k := PLift (k ≤ N) → W.obj k
  instDistribMulAction _ :=
    { smul := fun σ f h ↦ σ • f h
      one_smul := fun _ ↦ funext fun _ ↦ one_smul _ _
      mul_smul := fun _ _ _ ↦ funext fun _ ↦ mul_smul _ _ _
      smul_zero := fun _ ↦ funext fun _ ↦ smul_zero _
      smul_add := fun _ _ _ ↦ funext fun _ ↦ smul_add _ _ _ }
  instSMulCommClass _ := { smul_comm := fun σ r f ↦ funext fun h ↦ smul_comm σ r (f h) }

lemma truncate_isGeneratedInDegreeLE (W : FBModule.{u, v} R) (N : ℕ) :
    (W.truncate N).IsGeneratedInDegreeLE N := fun _ hn ↦
  ⟨fun _ _ ↦ funext fun h ↦ (not_le_of_gt hn h.down).elim⟩

lemma truncate_isFinitelyGenerated (W : FBModule.{u, v} R) (N : ℕ)
    (hfin : ∀ n ≤ N, Module.Finite R (W.obj n)) : (W.truncate N).IsFinitelyGenerated := by
  refine ⟨⟨N, W.truncate_isGeneratedInDegreeLE N⟩, fun n ↦ ?_⟩
  by_cases h : n ≤ N
  · have := hfin n h; exact (inferInstance : Module.Finite R (PLift (n ≤ N) → W.obj n))
  · have hsub : Subsingleton ((W.truncate N).obj n) :=
      W.truncate_isGeneratedInDegreeLE N n (Nat.lt_of_not_ge h)
    exact ⟨⟨∅, eq_top_iff.mpr fun x _ ↦ (@Subsingleton.elim _ hsub x 0) ▸ Submodule.zero_mem _⟩⟩

/-- Canonical inclusion `W.truncate N → W`. -/
def truncateIncl (W : FBModule.{u, v} R) (N : ℕ) : Hom (W.truncate N) W where
  app n :=
    if h : n ≤ N then
      { toFun := fun f ↦ f ⟨h⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    else 0
  map_smul' n _ _ := by
    by_cases h : n ≤ N
    · simp only [h, ↓reduceDIte]; rfl
    · simp [h]

lemma truncateIncl_surjective_of_le (W : FBModule.{u, v} R) (N : ℕ) {n : ℕ} (hn : n ≤ N) :
    Function.Surjective ((W.truncateIncl N).app n) := fun w ↦
  ⟨fun _ ↦ w, by simp only [truncateIncl, hn, ↓reduceDIte]; rfl⟩

/-- Free $\mathrm{FB}$-module on a finite indexed family `S : Finset (Σ n, α n)`. -/
noncomputable def freeOnFinset {α : ℕ → Type v} (S : Finset (Σ n, α n)) :
    FBModule.{u, max u v} R where
  obj k := { p : S // p.val.1 = k } → (Equiv.Perm (Fin k) →₀ R)
  instDistribMulAction k := piRegAction R k _
  instSMulCommClass k := piRegSMulComm R k _

lemma freeOnFinset_isGeneratedInDegreeLE {α : ℕ → Type v} (S : Finset (Σ n, α n)) :
    (freeOnFinset (R := R) S).IsGeneratedInDegreeLE (S.sup Sigma.fst) := fun k hk ↦
  ⟨fun _ _ ↦ funext fun ⟨⟨p, hp⟩, hpk⟩ ↦ by
    have hle : p.1 ≤ S.sup Sigma.fst := Finset.le_sup (f := Sigma.fst) hp
    change p.1 = k at hpk; omega⟩

lemma freeOnFinset_isFinitelyGenerated {α : ℕ → Type v} (S : Finset (Σ n, α n)) :
    (freeOnFinset (R := R) S).IsFinitelyGenerated :=
  ⟨⟨S.sup Sigma.fst, freeOnFinset_isGeneratedInDegreeLE S⟩, fun k ↦
    (inferInstance : Module.Finite R ({ p : S // p.val.1 = k } → (Equiv.Perm (Fin k) →₀ R)))⟩

/-- Universal morphism `freeOnFinset S → W` determined on generators `p ∈ S`. -/
noncomputable def freeOnFinset.lift {α : ℕ → Type v} (S : Finset (Σ n, α n))
    (W : FBModule.{u, w} R) (g : ∀ p : S, W.obj p.val.1) : Hom (freeOnFinset (R := R) S) W where
  app k :=
    { toFun := fun (f : { p : S // p.val.1 = k } → (Equiv.Perm (Fin k) →₀ R)) ↦
        ∑ q : { p : S // p.val.1 = k }, (f q).sum fun τ r ↦ r • (τ • (q.property ▸ g q.val))
      map_add' := fun f₁ f₂ ↦ by
        change ∑ q : { p : S // p.val.1 = k }, (f₁ q + f₂ q).sum _ = _
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦
          Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)
      map_smul' := fun c f ↦ by
        change ∑ q : { p : S // p.val.1 = k }, (c • f q).sum _ = c • ∑ q, _
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have h1 : (c • f q).sum (fun τ r ↦ r • (τ • (q.property ▸ g q.val))) =
            (f q).sum (fun τ r ↦ (c • r) • (τ • (q.property ▸ g q.val))) :=
          Finsupp.sum_smul_index' (fun _ ↦ zero_smul R _)
        rw [h1, Finsupp.smul_sum]
        exact Finsupp.sum_congr fun _ _ ↦ mul_smul _ _ _ }
  map_smul' k σ (f : { p : S // p.val.1 = k } → (Equiv.Perm (Fin k) →₀ R)) := by
    change ∑ q : { p : S // p.val.1 = k }, ((f q).mapDomain (fun τ ↦ σ * τ)).sum _ = σ • ∑ q, _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have h1 : ((f q).mapDomain (fun τ ↦ σ * τ)).sum (fun τ r ↦ r • (τ • (q.property ▸ g q.val))) =
        (f q).sum (fun τ r ↦ r • ((σ * τ) • (q.property ▸ g q.val))) :=
      Finsupp.sum_mapDomain_index (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)
    rw [h1, Finsupp.smul_sum]
    exact Finsupp.sum_congr fun τ _ ↦ by
      rw [mul_smul]
      exact (smul_comm σ ((f q) τ) (τ • (q.property ▸ g q.val))).symm

/-- Basis element of `(freeOnFinset S).obj p.1.1` at coordinate `p`. -/
noncomputable def freeOnFinset.basisElem {α : ℕ → Type v} (S : Finset (Σ n, α n)) (p : S) :
    (freeOnFinset (R := R) S).obj p.val.1 := by
  classical exact fun q ↦ if q.val = p then Finsupp.single 1 1 else 0

@[simp, grind =] lemma freeOnFinset_basisElem_self {α : ℕ → Type v} (S : Finset (Σ n, α n))
    (p : S) : freeOnFinset.basisElem (R := R) S p ⟨p, rfl⟩ = Finsupp.single 1 1 := by
  classical simp [freeOnFinset.basisElem]

lemma freeOnFinset_basisElem_ne {α : ℕ → Type v} (S : Finset (Σ n, α n)) (p : S)
    (q : { r : S // r.val.1 = p.val.1 }) (hne : q.val ≠ p) :
    freeOnFinset.basisElem (R := R) S p q = 0 := by
  classical simp [freeOnFinset.basisElem, hne]

lemma freeOnFinset_lift_basisElem {α : ℕ → Type v} (S : Finset (Σ n, α n))
    (W : FBModule.{u, w} R) (g : ∀ p : S, W.obj p.val.1) (p : S) :
    (freeOnFinset.lift S W g).app p.val.1 (freeOnFinset.basisElem S p) = g p := by
  classical
  change ∑ q : { q : S // q.val.1 = p.val.1 },
    ((freeOnFinset.basisElem (R := R) S p) q).sum (fun τ r ↦ r • (τ • (q.property ▸ g q.val))) = g p
  rw [Finset.sum_eq_single ⟨p, rfl⟩]
  · simp [freeOnFinset_basisElem_self]
  · intro q _ hne
    rw [freeOnFinset_basisElem_ne S p q (fun h ↦ hne (Subtype.ext h))]; simp
  · intro h; exact (h (Finset.mem_univ _)).elim

end FBModule

/-! ### $\mathrm{FI}_{d,o}$-Modules, Morphisms, Submodules, and Singular Homology -/

/-- An $\mathrm{FI}_{d,o}$-module over a commutative ring $R$. -/
structure FIOrderedModule (R : Type u) [CommRing R] (d : ℕ) : Type (max u (v + 1)) where
  /-- The underlying $R$-module carrier at degree $n$. -/
  obj : ℕ → Type v
  [instAddCommGroup : ∀ n, AddCommGroup (obj n)]
  [instModule : ∀ n, Module R (obj n)]
  /-- The $R$-linear transition map induced by an $\mathrm{FI}_{d,o}$-morphism. -/
  map : ∀ {m n : ℕ}, FIOrderedHom d m n → (obj m →ₗ[R] obj n)
  /-- Functoriality on identity morphisms. -/
  map_id : ∀ n (x : obj n), map (FIOrderedHom.id d n) x = x
  /-- Functoriality on composition of morphisms. -/
  map_comp : ∀ {k m n : ℕ} (g : FIOrderedHom d m n) (f : FIOrderedHom d k m) (x : obj k),
    map (g.comp f) x = map g (map f x)

attribute [instance] FIOrderedModule.instAddCommGroup FIOrderedModule.instModule
attribute [simp, grind =] FIOrderedModule.map_id FIOrderedModule.map_comp

namespace FIOrderedModule
section Basic
variable {R : Type u} [CommRing R] {d : ℕ}

/-- The $\mathfrak{S}_n$-action on degree $n$ of an $\mathrm{FI}_{d,o}$-module via `ofPerm`. -/
instance instDistribMulActionPerm (U : FIOrderedModule.{u, v} R d) (n : ℕ) :
    DistribMulAction (Equiv.Perm (Fin n)) (U.obj n) where
  smul σ x := U.map (FIOrderedHom.ofPerm d σ) x
  one_smul x := by
    change U.map (FIOrderedHom.ofPerm d 1) x = x; rw [FIOrderedHom.ofPerm_one, U.map_id]
  mul_smul σ τ x := by
    change U.map (FIOrderedHom.ofPerm d (σ * τ)) x =
      U.map (FIOrderedHom.ofPerm d σ) (U.map (FIOrderedHom.ofPerm d τ) x)
    rw [FIOrderedHom.ofPerm_mul, U.map_comp]
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _

instance instSMulCommClassPerm (U : FIOrderedModule.{u, v} R d) (n : ℕ) :
    SMulCommClass (Equiv.Perm (Fin n)) R (U.obj n) where
  smul_comm σ r x := map_smul (U.map (FIOrderedHom.ofPerm d σ)) r x

@[simp, grind =] lemma perm_smul_def (U : FIOrderedModule.{u, v} R d) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : U.obj n) : σ • x = U.map (FIOrderedHom.ofPerm d σ) x := rfl

/-- Underlying $\mathrm{FB}$-module obtained by restricting to permutations. -/
def toFBModule (U : FIOrderedModule.{u, v} R d) : FBModule.{u, v} R where obj := U.obj

@[simp, grind =] lemma toFBModule_obj (U : FIOrderedModule.{u, v} R d) (n : ℕ) :
    U.toFBModule.obj n = U.obj n := rfl

/-- A morphism of $\mathrm{FI}_{d,o}$-modules: a natural family of $R$-linear maps. -/
@[ext] structure Hom (U : FIOrderedModule.{u, v} R d) (V : FIOrderedModule.{u, w} R d) :
    Type (max u v w) where
  /-- Degree-$n$ $R$-linear map. -/
  app : ∀ n, U.obj n →ₗ[R] V.obj n
  /-- Naturality with respect to all $\mathrm{FI}_{d,o}$-morphisms. -/
  naturality : ∀ {m n : ℕ} (f : FIOrderedHom d m n) (x : U.obj m),
    app n (U.map f x) = V.map f (app m x)

/-- Identity morphism on an $\mathrm{FI}_{d,o}$-module. -/
def Hom.id (U : FIOrderedModule.{u, v} R d) : Hom U U where
  app _ := LinearMap.id
  naturality _ _ := rfl

/-- Composition of $\mathrm{FI}_{d,o}$-module morphisms. -/
def Hom.comp {U : FIOrderedModule.{u, v} R d} {V : FIOrderedModule.{u, w} R d}
    {W : FIOrderedModule.{u, z} R d} (ψ : Hom V W) (φ : Hom U V) : Hom U W where
  app n := (ψ.app n).comp (φ.app n)
  naturality f x := by simp [φ.naturality, ψ.naturality]

@[simp, grind =] lemma Hom.id_app (U : FIOrderedModule.{u, v} R d) (n : ℕ) (x : U.obj n) :
    (Hom.id U).app n x = x := rfl

@[simp, grind =] lemma Hom.comp_app {U : FIOrderedModule.{u, v} R d}
    {V : FIOrderedModule.{u, w} R d} {W : FIOrderedModule.{u, z} R d} (ψ : Hom V W)
    (φ : Hom U V) (n : ℕ) (x : U.obj n) :
    (ψ.comp φ).app n x = ψ.app n (φ.app n x) := rfl

/-- Restrict an $\mathrm{FI}_{d,o}$-module morphism to a morphism of $\mathrm{FB}$-modules. -/
def Hom.toFBHom {U : FIOrderedModule.{u, v} R d} {V : FIOrderedModule.{u, w} R d}
    (φ : Hom U V) : FBModule.Hom U.toFBModule V.toFBModule where
  app := φ.app
  map_smul' _ σ x := φ.naturality (FIOrderedHom.ofPerm d σ) x

/-- An isomorphism of $\mathrm{FI}_{d,o}$-modules: a natural family of $R$-linear equivalences. -/
structure Iso (U : FIOrderedModule.{u, v} R d) (V : FIOrderedModule.{u, w} R d) :
    Type (max u v w) where
  /-- Degree-$n$ $R$-linear equivalence. -/
  appEquiv : ∀ n, U.obj n ≃ₗ[R] V.obj n
  /-- Naturality with respect to all $\mathrm{FI}_{d,o}$-morphisms. -/
  naturality : ∀ {m n : ℕ} (f : FIOrderedHom d m n) (x : U.obj m),
    appEquiv n (U.map f x) = V.map f (appEquiv m x)

/-- Underlying morphism of an $\mathrm{FI}_{d,o}$-module isomorphism. -/
def Iso.toHom {U : FIOrderedModule.{u, v} R d} {V : FIOrderedModule.{u, w} R d}
    (e : Iso U V) : Hom U V where
  app n := (e.appEquiv n).toLinearMap
  naturality := e.naturality

/-- Inverse of an $\mathrm{FI}_{d,o}$-module isomorphism. -/
def Iso.symm {U : FIOrderedModule.{u, v} R d} {V : FIOrderedModule.{u, w} R d}
    (e : Iso U V) : Iso V U where
  appEquiv n := (e.appEquiv n).symm
  naturality {m n} f y := by
    apply (e.appEquiv n).injective
    rw [LinearEquiv.apply_symm_apply, e.naturality, LinearEquiv.apply_symm_apply]

end Basic
end FIOrderedModule

/-- An $\mathrm{FI}_{d,o}$-submodule of $U$: a sequence of $R$-submodules closed under all
$\mathrm{FI}_{d,o}$-transition maps. -/
@[ext] structure FIOrderedSubmodule {R : Type u} [CommRing R] {d : ℕ}
    (U : FIOrderedModule.{u, v} R d) : Type (max u v) where
  /-- Underlying $R$-submodule at degree $n$. -/
  carrier : ∀ n, Submodule R (U.obj n)
  /-- Closure under all $\mathrm{FI}_{d,o}$-transition maps. -/
  map_mem : ∀ {m n : ℕ} (f : FIOrderedHom d m n) {x : U.obj m},
    x ∈ carrier m → U.map f x ∈ carrier n

namespace FIOrderedSubmodule
variable {R : Type u} [CommRing R] {d : ℕ} {U : FIOrderedModule.{u, v} R d}

/-- View an $\mathrm{FI}_{d,o}$-submodule as an $\mathrm{FI}_{d,o}$-module. -/
def toFIOrderedModule (S : FIOrderedSubmodule U) : FIOrderedModule.{u, v} R d where
  obj n := S.carrier n
  map f := (U.map f).restrict fun _ hx ↦ S.map_mem f hx
  map_id n x := Subtype.ext (U.map_id n x.val)
  map_comp g f x := Subtype.ext (U.map_comp g f x.val)

lemma toFIOrderedModule_obj (S : FIOrderedSubmodule U) (n : ℕ) :
    S.toFIOrderedModule.obj n = S.carrier n := rfl

@[simp, grind =] lemma toFIOrderedModule_map_val (S : FIOrderedSubmodule U) {m n : ℕ}
    (f : FIOrderedHom d m n) (x : S.toFIOrderedModule.obj m) :
    (S.toFIOrderedModule.map f x).val = U.map f x.val := rfl

/-- Canonical inclusion morphism $S \hookrightarrow U$. -/
def inclusionHom (S : FIOrderedSubmodule U) : FIOrderedModule.Hom S.toFIOrderedModule U where
  app n := (S.carrier n).subtype
  naturality _ _ := rfl

/-- Quotient $\mathrm{FI}_{d,o}$-module $U / S$. -/
def quotient (S : FIOrderedSubmodule U) : FIOrderedModule.{u, v} R d where
  obj n := U.obj n ⧸ S.carrier n
  map f := Submodule.mapQ (S.carrier _) (S.carrier _) (U.map f) (fun _ hx ↦ S.map_mem f hx)
  map_id n x := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk (U.map_id n y)
  map_comp g f x := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk (U.map_comp g f y)

/-- Canonical quotient projection $U \twoheadrightarrow U / S$. -/
def quotientMkHom (S : FIOrderedSubmodule U) : FIOrderedModule.Hom U S.quotient where
  app n := (S.carrier n).mkQ
  naturality _ _ := rfl

end FIOrderedSubmodule

namespace FIOrderedModule.Hom
variable {R : Type u} [CommRing R] {d : ℕ}
  {U : FIOrderedModule.{u, v} R d} {V : FIOrderedModule.{u, w} R d}

/-- Kernel of an $\mathrm{FI}_{d,o}$-module morphism as an $\mathrm{FI}_{d,o}$-submodule. -/
def ker (φ : Hom U V) : FIOrderedSubmodule U where
  carrier n := LinearMap.ker (φ.app n)
  map_mem {m n} f {x} hx := by
    change φ.app n (U.map f x) = 0
    rw [φ.naturality, LinearMap.mem_ker.mp hx, map_zero]

@[simp, grind =] lemma ker_carrier (φ : Hom U V) (n : ℕ) :
    φ.ker.carrier n = LinearMap.ker (φ.app n) := rfl

/-- Range of an $\mathrm{FI}_{d,o}$-module morphism as an $\mathrm{FI}_{d,o}$-submodule. -/
def range (φ : Hom U V) : FIOrderedSubmodule V where
  carrier n := LinearMap.range (φ.app n)
  map_mem {m n} f {y} hy := by
    obtain ⟨x, hx⟩ := hy; exact ⟨U.map f x, by rw [φ.naturality, hx]⟩

@[simp, grind =] lemma range_carrier (φ : Hom U V) (n : ℕ) :
    φ.range.carrier n = LinearMap.range (φ.app n) := rfl

end FIOrderedModule.Hom

/-! ### Singular Homology of $\mathrm{FI}_{d,o}$-Spaces -/

namespace FIOrderedSpace
open CategoryTheory AlgebraicTopology

/-- The $q$-th singular homology $\mathrm{FI}_{d,o}$-module $H_q(X_\bullet; R)$ of a topological
$\mathrm{FI}_{d,o}$-space $X$ over a commutative ring $R$. -/
noncomputable def singularHomologyModule {d : ℕ} (X : FIOrderedSpace.{v} d)
    (R : Type v) [CommRing R] (q : ℕ) : FIOrderedModule.{v, v} R d where
  obj n := ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
    (TopCat.of (X.obj n))
  map {m n} f := (((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).map
    (TopCat.ofHom (X.map f))).hom
  map_id n x := by
    have hid : TopCat.ofHom (X.map (FIOrderedHom.id d n)) = 𝟙 (TopCat.of (X.obj n)) := by
      ext y; exact X.map_id n y
    rw [hid, CategoryTheory.Functor.map_id]; rfl
  map_comp {k m n} g f x := by
    have hcomp : TopCat.ofHom (X.map (g.comp f)) =
        TopCat.ofHom (X.map f) ≫ TopCat.ofHom (X.map g) := by
      ext y; exact X.map_comp g f y
    rw [hcomp, CategoryTheory.Functor.map_comp]; rfl

@[simp, grind =] lemma singularHomologyModule_obj {d : ℕ} (X : FIOrderedSpace.{v} d)
    (R : Type v) [CommRing R] (q n : ℕ) :
    (X.singularHomologyModule R q).obj n =
      ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
        (TopCat.of (X.obj n)) := rfl

@[simp, grind =] lemma singularHomologyModule_map {d : ℕ} (X : FIOrderedSpace.{v} d)
    (R : Type v) [CommRing R] (q : ℕ) {m n : ℕ} (f : FIOrderedHom d m n) :
    (X.singularHomologyModule R q).map f =
      (((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).map
        (TopCat.ofHom (X.map f))).hom := rfl

end FIOrderedSpace

/-! ### Free $\mathrm{FI}_{d,o}$-Modules -/

namespace FIOrderedModule
section FreeMod
variable (R : Type u) [CommRing R] (d : ℕ)

/-- The representable free $\mathrm{FI}_{d,o}$-module $M^{\mathrm{FI}_{d,o}}(n)$. -/
noncomputable def freeMod (n : ℕ) : FIOrderedModule.{u, u} R d where
  obj m := FIOrderedHom d n m →₀ R
  map f := Finsupp.lmapDomain R R (fun g ↦ f.comp g)
  map_id _ _ := by simp [Finsupp.lmapDomain_apply, FIOrderedHom.id_comp]
  map_comp _ _ _ := by simp [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]

lemma freeMod_obj (n m : ℕ) : (freeMod R d n).obj m = (FIOrderedHom d n m →₀ R) := rfl

@[simp, grind =] lemma freeMod_map_single (n : ℕ) {m l : ℕ} (f : FIOrderedHom d m l)
    (g : FIOrderedHom d n m) (r : R) :
    (freeMod R d n).map f (Finsupp.single g r) = Finsupp.single (f.comp g) r :=
  Finsupp.mapDomain_single

/-- Rank formula: $\mathrm{rank}_R\bigl(M^{\mathrm{FI}_{d,o}}(n)_m\bigr) =
m! \binom{m - n + d - 1}{d - 1}$ for $1 \le d$, $n \le m$, and nontrivial $R$. -/
theorem finrank_freeMod [Nontrivial R] {d n m : ℕ} (hd : 1 ≤ d) (hnm : n ≤ m) :
    Module.finrank R ((freeMod R d n).obj m) =
      m.factorial * Nat.choose (m - n + d - 1) (d - 1) := by
  change Module.finrank R (FIOrderedHom d n m →₀ R) = _
  rw [Module.finrank_finsupp_self, FIOrderedHom.card_fiOrderedHom hd hnm]

/-- Carrier at degree $m$ of `freeModOfFB R d W`. -/
abbrev FreeModOfFBObj (W : FBModule.{u, v} R) (m : ℕ) : Type v :=
  ⨁ n : ℕ, (FIOrderedHom.MonoFIOrderedHom d n m →₀ W.obj n)

/-- Linear map on `FreeModOfFBObj R d W` induced by an $\mathrm{FI}_{d,o}$-morphism `h`. -/
noncomputable def freeModOfFBMap (W : FBModule.{u, v} R) {m l : ℕ} (h : FIOrderedHom d m l) :
    FreeModOfFBObj R d W m →ₗ[R] FreeModOfFBObj R d W l :=
  DirectSum.toModule R ℕ (FreeModOfFBObj R d W l) fun n ↦
    (DirectSum.lof R ℕ (fun k ↦ FIOrderedHom.MonoFIOrderedHom d k l →₀ W.obj k) n).comp <|
      Finsupp.lsum R fun f : FIOrderedHom.MonoFIOrderedHom d n m ↦
        let p := (h.comp f.val).factorMonoRight
        let act : W.obj n →ₗ[R] W.obj n :=
          { toFun := fun w ↦ p.2 • w
            map_add' := fun w₁ w₂ ↦ smul_add p.2 w₁ w₂
            map_smul' := fun r w ↦ smul_comm p.2 r w }
        (Finsupp.lsingle p.1).comp act

private lemma freeModOfFBMap_of_single (W : FBModule.{u, v} R) {n m l : ℕ}
    (h : FIOrderedHom d m l) (f : FIOrderedHom.MonoFIOrderedHom d n m) (w : W.obj n) :
    freeModOfFBMap R d W h (DirectSum.of _ n (Finsupp.single f w)) =
      DirectSum.of (fun k ↦ FIOrderedHom.MonoFIOrderedHom d k l →₀ W.obj k) n
        (Finsupp.single (h.comp f.val).factorMonoRight.1
          ((h.comp f.val).factorMonoRight.2 • w)) := by
  rw [freeModOfFBMap, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  simp only [LinearMap.comp_apply, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk,
    Finsupp.lsingle_apply, DirectSum.lof_eq_of]

/-- Free $\mathrm{FI}_{d,o}$-module $M^{\mathrm{FI}_{d,o}}(W)$ induced from an
$\mathrm{FB}$-module $W$ via canonical right-$\mathfrak{S}_n$ orbit representatives. -/
noncomputable def freeModOfFB (W : FBModule.{u, v} R) : FIOrderedModule.{u, v} R d where
  obj m := FreeModOfFBObj R d W m
  map {m l} h := freeModOfFBMap R d W h
  map_id m x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n g =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      | single f w =>
        rw [freeModOfFBMap_of_single]
        have hfac : ((FIOrderedHom.id d m).comp f.val).factorMonoRight = (f, 1) := by
          rw [FIOrderedHom.id_comp, ← FIOrderedHom.comp_id f.val, ← FIOrderedHom.ofPerm_one]
          exact FIOrderedHom.factorMonoRight_comp_ofPerm f 1
        rw [hfac]; simp
    | add _ _ hx hy => simp [map_add, hx, hy]
  map_comp {k m l} h₂ h₁ x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n g =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | single f w =>
        rw [freeModOfFBMap_of_single, freeModOfFBMap_of_single, freeModOfFBMap_of_single]
        set p₁ := (h₁.comp f.val).factorMonoRight
        set p₂ := (h₂.comp p₁.1.val).factorMonoRight
        have hcomp : (h₂.comp h₁).comp f.val =
            p₂.1.val.comp (FIOrderedHom.ofPerm d (p₂.2 * p₁.2)) := by
          calc (h₂.comp h₁).comp f.val
              = h₂.comp (h₁.comp f.val) := FIOrderedHom.comp_assoc h₂ h₁ f.val
            _ = h₂.comp (p₁.1.val.comp (FIOrderedHom.ofPerm d p₁.2)) := by
                rw [FIOrderedHom.factorMonoRight_comp]
            _ = (h₂.comp p₁.1.val).comp (FIOrderedHom.ofPerm d p₁.2) :=
                (FIOrderedHom.comp_assoc _ _ _).symm
            _ = (p₂.1.val.comp (FIOrderedHom.ofPerm d p₂.2)).comp (FIOrderedHom.ofPerm d p₁.2) := by
                rw [FIOrderedHom.factorMonoRight_comp]
            _ = p₂.1.val.comp ((FIOrderedHom.ofPerm d p₂.2).comp (FIOrderedHom.ofPerm d p₁.2)) :=
                FIOrderedHom.comp_assoc _ _ _
            _ = p₂.1.val.comp (FIOrderedHom.ofPerm d (p₂.2 * p₁.2)) := by
                rw [← FIOrderedHom.ofPerm_mul]
        have hfac : ((h₂.comp h₁).comp f.val).factorMonoRight = (p₂.1, p₂.2 * p₁.2) := by
          rw [hcomp]; exact FIOrderedHom.factorMonoRight_comp_ofPerm p₂.1 (p₂.2 * p₁.2)
        have hsmul : ((h₂.comp h₁).comp f.val).factorMonoRight.2 • w = p₂.2 • (p₁.2 • w) := by
          rw [hfac, mul_smul]
        have hmono : ((h₂.comp h₁).comp f.val).factorMonoRight.1 = p₂.1 := by rw [hfac]
        rw [hmono, hsmul]
    | add _ _ hx hy => simp [map_add, hx, hy]

section FreeModImplicit
variable {R} {d}

/-- Canonical basis element in `(freeModOfFB R d W).obj m` indexed by `(n, f, w)`. -/
noncomputable def freeModOfFB.ofSingle (W : FBModule.{u, v} R) {n m : ℕ}
    (f : FIOrderedHom.MonoFIOrderedHom d n m) (w : W.obj n) : (freeModOfFB R d W).obj m :=
  DirectSum.of (fun k ↦ FIOrderedHom.MonoFIOrderedHom d k m →₀ W.obj k) n (Finsupp.single f w)

lemma freeModOfFB.ofSingle_def (W : FBModule.{u, v} R) {n m : ℕ}
    (f : FIOrderedHom.MonoFIOrderedHom d n m) (w : W.obj n) :
    freeModOfFB.ofSingle (d := d) W f w =
      DirectSum.of (fun k ↦ FIOrderedHom.MonoFIOrderedHom d k m →₀ W.obj k) n
        (Finsupp.single f w) := rfl

@[simp] lemma freeModOfFB.ofSingle_zero (W : FBModule.{u, v} R) {n m : ℕ}
    (f : FIOrderedHom.MonoFIOrderedHom d n m) :
    freeModOfFB.ofSingle (d := d) W f (0 : W.obj n) = (0 : (freeModOfFB R d W).obj m) := by
  change (DirectSum.of (fun k ↦ FIOrderedHom.MonoFIOrderedHom d k m →₀ W.obj k) n)
    (Finsupp.single f (0 : W.obj n)) = 0
  rw [Finsupp.single_zero, map_zero]

lemma freeModOfFB_map_ofSingle (W : FBModule.{u, v} R) {n m l : ℕ} (h : FIOrderedHom d m l)
    (f : FIOrderedHom.MonoFIOrderedHom d n m) (w : W.obj n) :
    (freeModOfFB R d W).map h (freeModOfFB.ofSingle W f w) =
      freeModOfFB.ofSingle W (h.comp f.val).factorMonoRight.1
        ((h.comp f.val).factorMonoRight.2 • w) :=
  freeModOfFBMap_of_single R d W h f w

/-- Additive induction principle on `(freeModOfFB R d W).obj m`. -/
lemma freeModOfFB_induction (W : FBModule.{u, v} R) {m : ℕ}
    {P : (freeModOfFB R d W).obj m → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsingle : ∀ (n : ℕ) (f : FIOrderedHom.MonoFIOrderedHom d n m) (w : W.obj n),
      P (freeModOfFB.ofSingle W f w)) (x : (freeModOfFB R d W).obj m) : P x := by
  induction x using DirectSum.induction_on with
  | zero => exact h0
  | of n g =>
    induction g using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact h0
    | add _ _ h₁ h₂ => rw [map_add]; exact hadd _ _ h₁ h₂
    | single f w => exact hsingle n f w
  | add x y hx hy => exact hadd x y hx hy

/-- Canonical identity monotone morphism `id d n` as a `MonoFIOrderedHom d n n`. -/
def monoId (d n : ℕ) : FIOrderedHom.MonoFIOrderedHom d n n :=
  ⟨FIOrderedHom.id d n, fun _ _ h ↦ h⟩

lemma factorMonoRight_comp_monoId {d n m : ℕ} (f : FIOrderedHom.MonoFIOrderedHom d n m) :
    (f.val.comp (monoId d n).val).factorMonoRight = (f, 1) := by
  have h : f.val.comp (monoId d n).val = f.val.comp (FIOrderedHom.ofPerm d 1) := by simp [monoId]
  rw [h]; exact FIOrderedHom.factorMonoRight_comp_ofPerm f 1

/-- Universal linear map out of `(freeModOfFB R d W).obj m`. -/
noncomputable def freeModOfFB.desc {m : ℕ} (W : FBModule.{u, v} R)
    {M : Type w} [AddCommGroup M] [Module R M]
    (g : ∀ n, FIOrderedHom.MonoFIOrderedHom d n m → (W.obj n →ₗ[R] M)) :
    (freeModOfFB R d W).obj m →ₗ[R] M :=
  DirectSum.toModule R ℕ M fun n ↦ Finsupp.lsum R (g n)

@[simp] lemma freeModOfFB.desc_ofSingle {m : ℕ} (W : FBModule.{u, v} R)
    {M : Type w} [AddCommGroup M] [Module R M]
    (g : ∀ n, FIOrderedHom.MonoFIOrderedHom d n m → (W.obj n →ₗ[R] M))
    {n : ℕ} (f : FIOrderedHom.MonoFIOrderedHom d n m) (w : W.obj n) :
    freeModOfFB.desc W g (freeModOfFB.ofSingle W f w) = g n f w := by
  change (DirectSum.toModule R ℕ M fun k ↦ Finsupp.lsum R (g k))
    ((DirectSum.lof R ℕ (fun k ↦ FIOrderedHom.MonoFIOrderedHom d k m →₀ W.obj k) n)
      (Finsupp.single f w)) = g n f w
  rw [DirectSum.toModule_lof, Finsupp.lsum_single]

variable (R d) in
/-- Canonical insertion of `W.obj n` into `(freeModOfFB R d W).obj n` via `monoId d n`. -/
noncomputable def freeModOfFB.unit (W : FBModule.{u, v} R) :
    FBModule.Hom W (freeModOfFB R d W).toFBModule where
  app n :=
    (DirectSum.lof R ℕ (fun k ↦ FIOrderedHom.MonoFIOrderedHom d k n →₀ W.obj k) n).comp
      (Finsupp.lsingle (monoId d n))
  map_smul' n σ w := by
    change freeModOfFB.ofSingle W (monoId d n) (σ • w) =
      (freeModOfFB R d W).map (FIOrderedHom.ofPerm d σ) (freeModOfFB.ofSingle W (monoId d n) w)
    rw [freeModOfFB_map_ofSingle]
    have hfac : ((FIOrderedHom.ofPerm d σ).comp (monoId d n).val).factorMonoRight =
        (monoId d n, σ) := by
      have : (FIOrderedHom.ofPerm d σ).comp (monoId d n).val =
          (monoId d n).val.comp (FIOrderedHom.ofPerm d σ) := by simp [monoId]
      rw [this]; exact FIOrderedHom.factorMonoRight_comp_ofPerm (monoId d n) σ
    rw [hfac]

/-- Adjunction equivalence `Hom (freeModOfFB R d W) U ≃ FBModule.Hom W U.toFBModule`. -/
noncomputable def freeModOfFBHomEquiv (W : FBModule.{u, v} R) (U : FIOrderedModule.{u, w} R d) :
    Hom (freeModOfFB R d W) U ≃ FBModule.Hom W U.toFBModule where
  toFun φ :=
    { app := fun n ↦ (φ.app n).comp ((freeModOfFB.unit R d W).app n)
      map_smul' := fun n σ w ↦ by
        change φ.app n ((freeModOfFB.unit R d W).app n (σ • w)) =
          U.map (FIOrderedHom.ofPerm d σ) (φ.app n ((freeModOfFB.unit R d W).app n w))
        rw [(freeModOfFB.unit R d W).map_smul' n σ w]
        exact φ.naturality (FIOrderedHom.ofPerm d σ) _ }
  invFun ψ :=
    { app := fun m ↦ freeModOfFB.desc W fun n f ↦ (U.map f.val).comp (ψ.app n)
      naturality := fun {m l} h x ↦
        freeModOfFB_induction (P := fun y ↦
          freeModOfFB.desc W (fun n f ↦ (U.map f.val).comp (ψ.app n))
              ((freeModOfFB R d W).map h y) =
            U.map h (freeModOfFB.desc W (fun n f ↦ (U.map f.val).comp (ψ.app n)) y))
          W (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, h₁, h₂])
          (fun n f w ↦ by
            rw [freeModOfFB_map_ofSingle, freeModOfFB.desc_ofSingle, freeModOfFB.desc_ofSingle]
            change U.map (h.comp f.val).factorMonoRight.1
                (ψ.app n ((h.comp f.val).factorMonoRight.2 • w)) =
              U.map h (U.map f.val (ψ.app n w))
            rw [ψ.map_smul']
            let y : U.obj n := ψ.app n w
            change U.map (h.comp f.val).factorMonoRight.1
                (U.map (FIOrderedHom.ofPerm d (h.comp f.val).factorMonoRight.2) y) =
              U.map h (U.map f.val y)
            rw [← U.map_comp, FIOrderedHom.factorMonoRight_comp, U.map_comp]) x }
  left_inv φ := by
    ext m x
    refine freeModOfFB_induction (P := fun y ↦
      freeModOfFB.desc W (fun n f ↦ (U.map f.val).comp ((φ.app n).comp
        ((freeModOfFB.unit R d W).app n))) y = φ.app m y)
      W (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂]) (fun n f w ↦ ?_) x
    rw [freeModOfFB.desc_ofSingle]
    change U.map f.val (φ.app n (freeModOfFB.ofSingle W (monoId d n) w)) =
      φ.app m (freeModOfFB.ofSingle W f w)
    rw [← φ.naturality f.val, freeModOfFB_map_ofSingle, factorMonoRight_comp_monoId, one_smul]
  right_inv ψ := by
    ext n w
    change freeModOfFB.desc W (fun k f ↦ (U.map f.val).comp (ψ.app k))
      (freeModOfFB.ofSingle W (monoId d n) w) = ψ.app n w
    rw [freeModOfFB.desc_ofSingle]; exact U.map_id n (ψ.app n w)

@[simp, grind =] lemma freeModOfFBHomEquiv_symm_ofSingle (W : FBModule.{u, v} R)
    (U : FIOrderedModule.{u, w} R d) (ψ : FBModule.Hom W U.toFBModule) {n m : ℕ}
    (f : FIOrderedHom.MonoFIOrderedHom d n m) (w : W.obj n) :
    ((freeModOfFBHomEquiv W U).symm ψ).app m (freeModOfFB.ofSingle W f w) =
      U.map f.val (ψ.app n w) :=
  freeModOfFB.desc_ofSingle W (fun k g ↦ (U.map g.val).comp (ψ.app k)) f w

/-- Degreewise finite generation of `freeModOfFB R d W` whenever each `W.obj n` is finite. -/
lemma freeModOfFB_isFiniteDegree (W : FBModule.{u, v} R)
    (hW : ∀ n, Module.Finite R (W.obj n)) (m : ℕ) :
    Module.Finite R ((freeModOfFB R d W).obj m) := by
  classical
  let e : (⨁ n : Fin (m + 1), (FIOrderedHom.MonoFIOrderedHom d n.val m →₀ W.obj n.val)) →ₗ[R]
      FreeModOfFBObj R d W m :=
    DirectSum.toModule R (Fin (m + 1)) (FreeModOfFBObj R d W m) fun n ↦
      DirectSum.lof R ℕ (fun k ↦ FIOrderedHom.MonoFIOrderedHom d k m →₀ W.obj k) n.val
  have hsurj : Function.Surjective e := fun x ↦
    freeModOfFB_induction (P := fun y ↦ ∃ a, e a = y) W ⟨0, map_zero e⟩
      (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb]; rfl⟩) (fun k f w ↦ by
        refine ⟨DirectSum.of _ ⟨k, Nat.lt_succ_of_le f.val.le_of_hom⟩ (Finsupp.single f w), ?_⟩
        change (DirectSum.toModule R (Fin (m + 1)) (FreeModOfFBObj R d W m) fun n ↦
          DirectSum.lof R ℕ (fun r ↦ FIOrderedHom.MonoFIOrderedHom d r m →₀ W.obj r) n.val)
          ((DirectSum.lof R (Fin (m + 1)) _ ⟨k, Nat.lt_succ_of_le f.val.le_of_hom⟩)
            (Finsupp.single f w)) = _
        rw [DirectSum.toModule_lof]; rfl) x
  have : ∀ n : Fin (m + 1), Module.Finite R
      (FIOrderedHom.MonoFIOrderedHom d n.val m →₀ W.obj n.val) := fun n ↦ by
    have := hW n.val; exact inferInstance
  exact Module.Finite.of_surjective e hsurj

end FreeModImplicit

/-- Canonical isomorphism `freeModOfFB R d (FBModule.singleReg R n) ≅ freeMod R d n`. -/
noncomputable def freeModOfFBSingleRegIso (n : ℕ) :
    Iso (freeModOfFB R d (FBModule.singleReg R n)) (freeMod R d n) := by
  let S := FBModule.singleReg R n
  let mkS {k : ℕ} (hk : k = n) (u : Equiv.Perm (Fin k) →₀ R) : S.obj k := fun _ ↦ u
  let toF (m : ℕ) : (freeModOfFB R d S).obj m →ₗ[R] (freeMod R d n).obj m :=
    freeModOfFB.desc S fun k f ↦
      if h : k = n then
        let ev : S.obj k →ₗ[R] (Equiv.Perm (Fin k) →₀ R) :=
          { toFun := fun (w : PLift (k = n) → (Equiv.Perm (Fin k) →₀ R)) ↦ w ⟨h⟩
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        (Finsupp.lsum R fun σ : Equiv.Perm (Fin k) ↦
          Finsupp.lsingle (h ▸ (f.val.comp (FIOrderedHom.ofPerm d σ)))).comp ev
      else 0
  let invF (m : ℕ) : (freeMod R d n).obj m →ₗ[R] (freeModOfFB R d S).obj m :=
    Finsupp.lsum R (fun g : FIOrderedHom d n m ↦
      ((DirectSum.lof R ℕ (fun k ↦ FIOrderedHom.MonoFIOrderedHom d k m →₀ S.obj k) n).comp
        (Finsupp.lsingle g.factorMonoRight.1)).comp
        ((LinearMap.pi fun _ : PLift (n = n) ↦ Finsupp.lsingle g.factorMonoRight.2 :
          R →ₗ[R] S.obj n)))
  have hto_single : ∀ {m : ℕ} (f : FIOrderedHom.MonoFIOrderedHom d n m) (σ : Equiv.Perm (Fin n))
      (r : R), toF m (freeModOfFB.ofSingle S f (mkS rfl (Finsupp.single σ r))) =
        Finsupp.single (f.val.comp (FIOrderedHom.ofPerm d σ)) r := fun f σ r ↦ by
    dsimp only [toF]
    rw [freeModOfFB.desc_ofSingle]
    simp only [↓reduceDIte]
    change (Finsupp.lsum R fun τ : Equiv.Perm (Fin n) ↦
      Finsupp.lsingle (f.val.comp (FIOrderedHom.ofPerm d τ))) (Finsupp.single σ r) = _
    rw [Finsupp.lsum_single, Finsupp.lsingle_apply]
  have hinv_single : ∀ {m : ℕ} (g : FIOrderedHom d n m) (r : R),
      invF m (Finsupp.single g r) =
        freeModOfFB.ofSingle S g.factorMonoRight.1
          (mkS rfl (Finsupp.single g.factorMonoRight.2 r)) :=
    fun {m} g r ↦ Finsupp.lsum_single R (fun g' : FIOrderedHom d n m ↦
      ((DirectSum.lof R ℕ (fun k ↦ FIOrderedHom.MonoFIOrderedHom d k m →₀ S.obj k) n).comp
        (Finsupp.lsingle g'.factorMonoRight.1)).comp
        ((LinearMap.pi fun _ : PLift (n = n) ↦ Finsupp.lsingle g'.factorMonoRight.2 :
          R →ₗ[R] S.obj n))) g r
  have hof_add : ∀ {m k : ℕ} (f : FIOrderedHom.MonoFIOrderedHom d k m) (w₁ w₂ : S.obj k),
      freeModOfFB.ofSingle S f (w₁ + w₂) =
        freeModOfFB.ofSingle S f w₁ + freeModOfFB.ofSingle S f w₂ := fun {m k} f w₁ w₂ ↦ by
    let emb : S.obj k →ₗ[R] (freeModOfFB R d S).obj m :=
      (DirectSum.lof R ℕ (fun r ↦ FIOrderedHom.MonoFIOrderedHom d r m →₀ S.obj r) k).comp
        (Finsupp.lsingle f)
    exact map_add emb w₁ w₂
  refine ⟨fun m ↦ LinearEquiv.ofLinearMap (toF m) (invF m) ?_ ?_, fun {m l} h x ↦ ?_⟩
  · apply Finsupp.lhom_ext' fun g ↦ LinearMap.ext fun r ↦ ?_
    change toF m (invF m (Finsupp.single g r)) = Finsupp.single g r
    rw [hinv_single, hto_single, FIOrderedHom.factorMonoRight_comp]
  · refine LinearMap.ext fun x ↦ freeModOfFB_induction
      (P := fun y ↦ (invF m).comp (toF m) y = y) S (by simp)
      (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂]) (fun k f w ↦ ?_) x
    change invF m (toF m (freeModOfFB.ofSingle S f w)) = freeModOfFB.ofSingle S f w
    by_cases hk : k = n
    · subst hk
      have hw : w = mkS rfl (w ⟨rfl⟩) := funext fun ⟨_⟩ ↦ rfl
      rw [hw]; generalize w ⟨rfl⟩ = u
      induction u using Finsupp.induction_linear with
      | zero =>
        have h0 : mkS rfl (0 : Equiv.Perm (Fin k) →₀ R) = (0 : S.obj k) := rfl
        rw [h0, freeModOfFB.ofSingle_zero, map_zero, map_zero]
      | add u₁ u₂ h₁ h₂ =>
        have h1 : mkS rfl (u₁ + u₂) = mkS rfl u₁ + mkS rfl u₂ := rfl
        rw [h1, hof_add, map_add, map_add, h₁, h₂]
      | single σ r =>
        rw [hto_single, hinv_single, FIOrderedHom.factorMonoRight_comp_ofPerm]
    · have hw : w = 0 := funext fun h ↦ (hk h.down).elim
      rw [hw, freeModOfFB.ofSingle_zero, map_zero, map_zero]
  · refine freeModOfFB_induction
      (P := fun y ↦ toF l ((freeModOfFB R d S).map h y) = (freeMod R d n).map h (toF m y)) S
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, h₁, h₂])
      (fun k f w ↦ ?_) x
    by_cases hk : k = n
    · subst hk
      have hw : w = mkS rfl (w ⟨rfl⟩) := funext fun ⟨_⟩ ↦ rfl
      rw [hw]; generalize w ⟨rfl⟩ = u
      induction u using Finsupp.induction_linear with
      | zero =>
        have h0 : mkS rfl (0 : Equiv.Perm (Fin k) →₀ R) = (0 : S.obj k) := rfl
        rw [h0, freeModOfFB.ofSingle_zero, map_zero, map_zero, map_zero, map_zero]
      | add u₁ u₂ h₁ h₂ =>
        have h1 : mkS rfl (u₁ + u₂) = mkS rfl u₁ + mkS rfl u₂ := rfl
        rw [h1, hof_add, map_add, map_add, map_add, map_add, h₁, h₂]
      | single σ r =>
        rw [freeModOfFB_map_ofSingle]
        have hsmul : ∀ τ : Equiv.Perm (Fin k),
            τ • mkS rfl (Finsupp.single σ r) = mkS rfl (Finsupp.single (τ * σ) r) :=
          fun _ ↦ funext fun _ ↦ Finsupp.mapDomain_single
        rw [hsmul, hto_single, hto_single, freeMod_map_single]
        congr 1
        rw [FIOrderedHom.ofPerm_mul, ← FIOrderedHom.comp_assoc,
          FIOrderedHom.factorMonoRight_comp, FIOrderedHom.comp_assoc]
    · have hw : w = 0 := funext fun h ↦ (hk h.down).elim
      rw [hw, freeModOfFB.ofSingle_zero, map_zero, map_zero, map_zero, map_zero]

end FreeMod

end FIOrderedModule

end RepresentationStability
