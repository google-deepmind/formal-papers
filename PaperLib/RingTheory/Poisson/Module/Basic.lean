module

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra

/-!
# Poisson Modules, Submodules, Morphisms, and Contragredient Duals

Building on `PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra`, this module develops the
representation theory of commutative Poisson `R`-algebras `(P, B)` over an arbitrary commutative
ring `R`: left Poisson modules (`LinearMap.IsPoissonModule`), the regular module
(`IsPoissonBracket.isPoissonModule_self`), Poisson submodules (`LinearMap.IsPoissonSubmodule`) and
their equivalence on `P` with Poisson ideals, restricted and quotient actions
(`IsPoissonSubmodule.restrict` and `IsPoissonSubmodule.quotient`), Poisson module morphisms
(`LinearMap.IsPoissonModuleHom`) with the first isomorphism theorem, the contragredient dual
(`LinearMap.dualPoissonAction`) on `M →ₗ[P] P`, and `[Nontrivial R]` separation witnesses.

## Main declarations

- `LinearMap.IsPoissonModule`, `LinearMap.IsPoissonSubmodule`, `LinearMap.IsPoissonModuleHom`,
  `LinearMap.IsPoissonSubmodule.restrict`, `LinearMap.IsPoissonSubmodule.quotient`,
  `LinearMap.IsPoissonModule.restrictSubmodule`, `LinearMap.IsPoissonModule.quotient`,
  `LinearMap.dualPoissonAction`, `LinearMap.IsPoissonModule.dual`.
-/

public section

/-! ### Poisson modules, submodules, morphisms, and contragredient duals -/

namespace LinearMap

section PoissonModuleDefs
variable {R P M : Type*} [CommRing R] [CommRing P] [AddCommGroup M] [Module R M] [Module P M]

/-- A left Poisson module structure on a `P`-module `M` for `B : P →ₗ[R] P →ₗ[R] P` is an
`R`-linear map `conn : P →ₗ[R] Module.End R M` satisfying the flat Lie representation identity,
the module Leibniz rule, and the function Leibniz rule. -/
def IsPoissonModule [Module R P] (B : P →ₗ[R] P →ₗ[R] P) (conn : P →ₗ[R] Module.End R M) : Prop :=
  (∀ (f g : P) (m : M), ⁅conn f, conn g⁆ m = conn (B f g) m) ∧
    (∀ (f g : P) (m : M), conn f (g • m) = B f g • m + g • conn f m) ∧
    (∀ (f g : P) (m : M), conn (f * g) m = f • conn g m + g • conn f m)

/-- Characterizes a left Poisson module structure by its flat Lie representation, module Leibniz,
and function Leibniz axioms. -/
@[grind =]
theorem isPoissonModule_iff [Module R P] (B : P →ₗ[R] P →ₗ[R] P) (conn : P →ₗ[R] Module.End R M) :
    B.IsPoissonModule conn ↔ (∀ (f g : P) (m : M), ⁅conn f, conn g⁆ m = conn (B f g) m) ∧
      (∀ (f g : P) (m : M), conn f (g • m) = B f g • m + g • conn f m) ∧
      (∀ (f g : P) (m : M), conn (f * g) m = f • conn g m + g • conn f m) := Iff.rfl

/-- Pointwise flat Lie representation identity `⁅conn f, conn g⁆ m = conn (B f g) m`. -/
theorem IsPoissonModule.commutator_apply [Module R P] {B : P →ₗ[R] P →ₗ[R] P}
    {conn : P →ₗ[R] Module.End R M} (hconn : B.IsPoissonModule conn) (f g : P) (m : M) :
    ⁅conn f, conn g⁆ m = conn (B f g) m := hconn.1 f g m

/-- Operator flat Lie representation identity `⁅conn f, conn g⁆ = conn (B f g)`. -/
theorem IsPoissonModule.commutator [Module R P] {B : P →ₗ[R] P →ₗ[R] P}
    {conn : P →ₗ[R] Module.End R M} (hconn : B.IsPoissonModule conn) (f g : P) :
    ⁅conn f, conn g⁆ = conn (B f g) := LinearMap.ext (hconn.commutator_apply f g)

/-- Module Leibniz rule `conn f (g • m) = B f g • m + g • conn f m` for a Poisson module. -/
theorem IsPoissonModule.leibniz_smul [Module R P] {B : P →ₗ[R] P →ₗ[R] P}
    {conn : P →ₗ[R] Module.End R M} (hconn : B.IsPoissonModule conn) (f g : P) (m : M) :
    conn f (g • m) = B f g • m + g • conn f m := hconn.2.1 f g m

/-- Pointwise function Leibniz rule `conn (f * g) m = f • conn g m + g • conn f m`. -/
theorem IsPoissonModule.map_mul_apply [Module R P] {B : P →ₗ[R] P →ₗ[R] P}
    {conn : P →ₗ[R] Module.End R M} (hconn : B.IsPoissonModule conn) (f g : P) (m : M) :
    conn (f * g) m = f • conn g m + g • conn f m := hconn.2.2 f g m

/-- Every Poisson module action vanishes at `1 : P`. -/
theorem IsPoissonModule.map_one [Module R P] {B : P →ₗ[R] P →ₗ[R] P}
    {conn : P →ₗ[R] Module.End R M} (hconn : B.IsPoissonModule conn) : conn 1 = 0 := by
  ext m; have h := hconn.map_mul_apply 1 1 m; simp only [mul_one, one_smul] at h
  calc conn 1 m = (conn 1 m + conn 1 m) - conn 1 m := by abel
    _ = 0 := by rw [← h, sub_self]

/-- Every Poisson module action over an `R`-algebra `P` vanishes on scalars `algebraMap R P r`. -/
theorem IsPoissonModule.map_algebraMap [Algebra R P] {B : P →ₗ[R] P →ₗ[R] P}
    {conn : P →ₗ[R] Module.End R M} (hconn : B.IsPoissonModule conn) (r : R) :
    conn (algebraMap R P r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hconn.map_one, smul_zero]

/-- Over `(P, 0)`, the zero action `0 : P →ₗ[R] Module.End R M` is a Poisson module structure. -/
theorem isPoissonModule_zero [Module R P] :
    (0 : P →ₗ[R] P →ₗ[R] P).IsPoissonModule (0 : P →ₗ[R] Module.End R M) :=
  ⟨fun _ _ _ ↦ by rw [Ring.lie_def]; simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
end PoissonModuleDefs

section RegularAndSubmodules
variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- Operator function Leibniz rule `conn (f * g) = f • conn g + g • conn f`. -/
theorem IsPoissonModule.map_mul {M : Type*} [AddCommGroup M] [Module R M] [Module P M]
    [IsScalarTower R P M] {B : P →ₗ[R] P →ₗ[R] P} {conn : P →ₗ[R] Module.End R M}
    (hconn : B.IsPoissonModule conn) (f g : P) : conn (f * g) = f • conn g + g • conn f :=
  LinearMap.ext (hconn.map_mul_apply f g)

/-- For any Poisson bracket `B` on `P`, the regular `P`-module `P` with action `f ↦ B f` is a
Poisson module over `(P, B)`. -/
theorem IsPoissonBracket.isPoissonModule_self {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) :
    B.IsPoissonModule B := by
  refine ⟨fun f g m ↦ ?_, fun f g m ↦ ?_, fun f g m ↦ ?_⟩
  · change B f (B g m) - B g (B f m) = B (B f g) m; rw [hB.leibniz_bracket f g m]; abel
  · simp only [smul_eq_mul, hB.leibniz_right]
  · simp only [smul_eq_mul, hB.leibniz_left, mul_comm (B f m) g]

section SubmoduleBasic
variable {M : Type*} [AddCommGroup M] [Module R M] [Module P M]

/-- A `P`-submodule `N : Submodule P M` is a Poisson submodule for `conn : P →ₗ[R] Module.End R M`
if `N` is invariant under `conn f` for every `f : P`. -/
def IsPoissonSubmodule (conn : P →ₗ[R] Module.End R M) (N : Submodule P M) : Prop :=
  ∀ (f : P), ∀ m ∈ N, conn f m ∈ N

/-- Characterizes a Poisson submodule `N : Submodule P M` by invariance under every `conn f`. -/
@[grind =]
theorem isPoissonSubmodule_iff (conn : P →ₗ[R] Module.End R M) (N : Submodule P M) :
    IsPoissonSubmodule conn N ↔ ∀ (f : P), ∀ m ∈ N, conn f m ∈ N := Iff.rfl

/-- The bottom submodule `⊥` is a Poisson submodule for any `conn`. -/
theorem isPoissonSubmodule_bot (conn : P →ₗ[R] Module.End R M) : IsPoissonSubmodule conn ⊥ := by
  simp [isPoissonSubmodule_iff]

/-- The top submodule `⊤` is a Poisson submodule for any `conn`. -/
theorem isPoissonSubmodule_top (conn : P →ₗ[R] Module.End R M) : IsPoissonSubmodule conn ⊤ :=
  fun _ _ _ ↦ Submodule.mem_top

/-- Intersection `N₁ ⊓ N₂` of two Poisson submodules is a Poisson submodule. -/
theorem IsPoissonSubmodule.inf {conn : P →ₗ[R] Module.End R M} {N₁ N₂ : Submodule P M}
    (h₁ : IsPoissonSubmodule conn N₁) (h₂ : IsPoissonSubmodule conn N₂) :
    IsPoissonSubmodule conn (N₁ ⊓ N₂) := fun f m hm ↦ ⟨h₁ f m hm.1, h₂ f m hm.2⟩

/-- Sum `N₁ ⊔ N₂` of two Poisson submodules is a Poisson submodule. -/
theorem IsPoissonSubmodule.sup {conn : P →ₗ[R] Module.End R M} {N₁ N₂ : Submodule P M}
    (h₁ : IsPoissonSubmodule conn N₁) (h₂ : IsPoissonSubmodule conn N₂) :
    IsPoissonSubmodule conn (N₁ ⊔ N₂) := fun f m hm ↦ by
  rcases Submodule.mem_sup.mp hm with ⟨x, hx, y, hy, rfl⟩
  rw [map_add]; exact Submodule.add_mem_sup (h₁ f x hx) (h₂ f y hy)
end SubmoduleBasic

/-- Poisson submodules of the regular module `P` under `B` coincide with Poisson ideals of `P`. -/
theorem isPoissonSubmodule_ideal_iff (B : P →ₗ[R] P →ₗ[R] P) (I : Ideal P) :
    IsPoissonSubmodule B I ↔ B.IsPoissonIdeal I := by
  rw [isPoissonSubmodule_iff, isPoissonIdeal_iff]

section SubmoduleRestrictQuotient
variable {B : P →ₗ[R] P →ₗ[R] P} {M : Type*}
  [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower R P M]

/-- Restricted `R`-linear endomorphism action on a Poisson submodule `N : Submodule P M`. -/
def IsPoissonSubmodule.restrict {conn : P →ₗ[R] Module.End R M}
    {N : Submodule P M} (hN : IsPoissonSubmodule conn N) :
    P →ₗ[R] Module.End R N where
  toFun f := (conn f).restrict (p := N.restrictScalars R) (q := N.restrictScalars R)
    fun m hm ↦ hN f m hm
  map_add' f₁ f₂ := by ext m; change conn (f₁ + f₂) m.val = conn f₁ m.val + conn f₂ m.val; simp
  map_smul' r f := by ext m; change conn (r • f) m.val = r • conn f m.val; simp

/-- Definitional characterization of `IsPoissonSubmodule.restrict`. -/
theorem IsPoissonSubmodule.restrict_def {conn : P →ₗ[R] Module.End R M}
    {N : Submodule P M} (hN : IsPoissonSubmodule conn N)
    (f : P) (m : N) :
    hN.restrict f m =
      ⟨conn f m.val, (isPoissonSubmodule_iff conn N).mp hN f m.val m.property⟩ := by rfl

/-- Coercion of `hN.restrict f m` to `M` equals `conn f m`. -/
@[simp, grind =]
theorem IsPoissonSubmodule.coe_restrict_apply {conn : P →ₗ[R] Module.End R M}
    {N : Submodule P M} (hN : IsPoissonSubmodule conn N)
    (f : P) (m : N) : ((hN.restrict f m : N) : M) = conn f m.val := by rfl

/-- The restricted action on a Poisson submodule `N` is a Poisson module structure. -/
theorem IsPoissonModule.restrictSubmodule {conn : P →ₗ[R] Module.End R M}
    (hconn : B.IsPoissonModule conn) {N : Submodule P M} (hN : IsPoissonSubmodule conn N) :
    B.IsPoissonModule hN.restrict := by
  refine ⟨fun f g m ↦ Subtype.ext ?_, fun f g m ↦ Subtype.ext ?_, fun f g m ↦ Subtype.ext ?_⟩
  · simpa only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, Function.comp_apply,
      IsPoissonSubmodule.coe_restrict_apply, Submodule.coe_sub] using
        hconn.commutator_apply f g m.val
  · simpa only [IsPoissonSubmodule.coe_restrict_apply, SetLike.val_smul, Submodule.coe_add] using
      hconn.leibniz_smul f g m.val
  · simpa only [IsPoissonSubmodule.coe_restrict_apply, SetLike.val_smul, Submodule.coe_add] using
      hconn.map_mul_apply f g m.val

/-- Quotient `R`-linear endomorphism action on `M ⧸ N` induced by a Poisson submodule `N`. -/
def IsPoissonSubmodule.quotient {conn : P →ₗ[R] Module.End R M}
    {N : Submodule P M} (hN : IsPoissonSubmodule conn N) :
    P →ₗ[R] Module.End R (M ⧸ N) where
  toFun f :=
    ((N.restrictScalars R).liftQ (((N.mkQ : M →ₗ[P] M ⧸ N).restrictScalars R) ∘ₗ conn f)
      fun m hm ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hN f m hm) ∘ₗ (Submodule.Quotient.restrictScalarsEquiv R N).symm.toLinearMap
  map_add' f₁ f₂ := DFunLike.ext _ _ fun x ↦ by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N x; simp only [LinearMap.add_apply]
    change Submodule.Quotient.mk (conn (f₁ + f₂) m) =
      Submodule.Quotient.mk (conn f₁ m) + Submodule.Quotient.mk (conn f₂ m)
    rw [map_add, LinearMap.add_apply, Submodule.Quotient.mk_add]
  map_smul' r f := DFunLike.ext _ _ fun x ↦ by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N x
    simp only [LinearMap.smul_apply, RingHom.id_apply]
    change Submodule.Quotient.mk (conn (r • f) m) = r • Submodule.Quotient.mk (conn f m)
    rw [map_smul, LinearMap.smul_apply, Submodule.Quotient.mk_smul]

/-- Evaluation of the quotient Poisson module action `hN.quotient` on a coset representative. -/
@[simp, grind =]
theorem IsPoissonSubmodule.quotient_mk {conn : P →ₗ[R] Module.End R M}
    {N : Submodule P M} (hN : IsPoissonSubmodule conn N)
    (f : P) (m : M) :
    hN.quotient f (Submodule.Quotient.mk m) = Submodule.Quotient.mk (conn f m) := by rfl

/-- The quotient action on `M ⧸ N` modulo a Poisson submodule `N` is a Poisson module structure. -/
theorem IsPoissonModule.quotient {conn : P →ₗ[R] Module.End R M}
    (hconn : B.IsPoissonModule conn) {N : Submodule P M} (hN : IsPoissonSubmodule conn N) :
    B.IsPoissonModule hN.quotient := by
  refine ⟨fun f g x ↦ ?_, fun f g x ↦ ?_, fun f g x ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N x
    change hN.quotient f (hN.quotient g (Submodule.Quotient.mk m)) -
        hN.quotient g (hN.quotient f (Submodule.Quotient.mk m)) =
      hN.quotient (B f g) (Submodule.Quotient.mk m)
    simp only [IsPoissonSubmodule.quotient_mk, ← Submodule.Quotient.mk_sub,
      ← hconn.commutator_apply f g m]; rfl
  · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N x
    rw [← Submodule.Quotient.mk_smul, IsPoissonSubmodule.quotient_mk, hconn.leibniz_smul,
      Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
      IsPoissonSubmodule.quotient_mk]
  · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N x
    rw [IsPoissonSubmodule.quotient_mk, hconn.map_mul_apply, Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, IsPoissonSubmodule.quotient_mk,
      IsPoissonSubmodule.quotient_mk]

/-- Contragredient dual Poisson action on `M →ₗ[P] P`, sending `(f, α)` to
`m ↦ B f (α m) - α (conn f m)`. -/
def dualPoissonAction (hB : B.IsPoissonBracket) {conn : P →ₗ[R] Module.End R M}
    (hconn : B.IsPoissonModule conn) : P →ₗ[R] Module.End R (M →ₗ[P] P) where
  toFun f :=
    { toFun := fun α ↦
        { toFun := fun m ↦ B f (α m) - α (conn f m)
          map_add' := fun _ _ ↦ by simp only [map_add]; abel
          map_smul' := fun g m ↦ by
            simp only [LinearMap.map_smul, smul_eq_mul, hB.leibniz_right, hconn.leibniz_smul,
              map_add, RingHom.id_apply]; ring }
      map_add' := fun α₁ α₂ ↦ DFunLike.ext _ _ fun m ↦ by
        change B f ((α₁ + α₂) m) - (α₁ + α₂) (conn f m) =
          (B f (α₁ m) - α₁ (conn f m)) + (B f (α₂ m) - α₂ (conn f m))
        simp only [LinearMap.add_apply, map_add]; abel
      map_smul' := fun r α ↦ DFunLike.ext _ _ fun m ↦ by
        change B f ((r • α) m) - (r • α) (conn f m) = r • (B f (α m) - α (conn f m))
        simp only [LinearMap.smul_apply, map_smul, smul_sub] }
  map_add' f₁ f₂ := DFunLike.ext _ _ fun α ↦ DFunLike.ext _ _ fun m ↦ by
    change B (f₁ + f₂) (α m) - α (conn (f₁ + f₂) m) =
      (B f₁ (α m) - α (conn f₁ m)) + (B f₂ (α m) - α (conn f₂ m))
    simp only [map_add, LinearMap.add_apply]; abel
  map_smul' r f := DFunLike.ext _ _ fun α ↦ DFunLike.ext _ _ fun m ↦ by
    change B (r • f) (α m) - α (conn (r • f) m) = r • (B f (α m) - α (conn f m))
    rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
      LinearMap.map_smul_of_tower, smul_sub]

/-- Pointwise formula for the contragredient dual Poisson action `dualPoissonAction hB hconn`. -/
@[simp, grind =]
theorem dualPoissonAction_apply (hB : B.IsPoissonBracket) {conn : P →ₗ[R] Module.End R M}
    (hconn : B.IsPoissonModule conn) (f : P) (α : M →ₗ[P] P) (m : M) :
    dualPoissonAction hB hconn f α m = B f (α m) - α (conn f m) := by rfl

/-- The contragredient dual `M →ₗ[P] P` equipped with `dualPoissonAction hB hconn` is a Poisson
module over `(P, B)`. -/
theorem IsPoissonModule.dual (hB : B.IsPoissonBracket) {conn : P →ₗ[R] Module.End R M}
    (hconn : B.IsPoissonModule conn) : B.IsPoissonModule (dualPoissonAction hB hconn) := by
  refine ⟨fun f g α ↦ ?_, fun f g α ↦ ?_, fun f g α ↦ ?_⟩
  · ext m
    change dualPoissonAction hB hconn f (dualPoissonAction hB hconn g α) m -
        dualPoissonAction hB hconn g (dualPoissonAction hB hconn f α) m =
      dualPoissonAction hB hconn (B f g) α m
    have hcomm : α (conn f (conn g m)) - α (conn g (conn f m)) = α (conn (B f g) m) := by
      rw [← map_sub, ← hconn.commutator_apply f g m]; rfl
    have hjac : B f (B g (α m)) - B g (B f (α m)) = B (B f g) (α m) := by
      rw [hB.leibniz_bracket f g (α m)]; abel
    simp only [dualPoissonAction_apply, map_sub, ← hjac, ← hcomm]; abel
  · ext m; simp only [dualPoissonAction_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hB.leibniz_right]; ring
  · ext m; simp only [dualPoissonAction_apply, LinearMap.add_apply, LinearMap.smul_apply,
      hB.leibniz_left, hconn.map_mul_apply, map_add, LinearMap.map_smul, smul_eq_mul]; ring
end SubmoduleRestrictQuotient

section PoissonModuleHomBasic
variable {M M' M'' : Type*}
  [AddCommGroup M] [Module R M] [Module P M]
  [AddCommGroup M'] [Module R M'] [Module P M']
  [AddCommGroup M''] [Module R M''] [Module P M'']

/-- A `P`-linear map `ψ : M →ₗ[P] M'` is a Poisson module morphism if `ψ (conn f m) = conn' f (ψ m)`
for all `f : P` and `m : M`. -/
def IsPoissonModuleHom (conn : P →ₗ[R] Module.End R M) (conn' : P →ₗ[R] Module.End R M')
    (ψ : M →ₗ[P] M') : Prop := ∀ (f : P) (m : M), ψ (conn f m) = conn' f (ψ m)

/-- Characterizes a Poisson module morphism `ψ : M →ₗ[P] M'` by equivariance with `conn` and
`conn'`. -/
@[grind =]
theorem isPoissonModuleHom_iff (conn : P →ₗ[R] Module.End R M) (conn' : P →ₗ[R] Module.End R M')
    (ψ : M →ₗ[P] M') :
    IsPoissonModuleHom conn conn' ψ ↔ ∀ (f : P) (m : M), ψ (conn f m) = conn' f (ψ m) := Iff.rfl

/-- The identity `P`-linear map on `M` is a Poisson module morphism. -/
theorem isPoissonModuleHom_id (conn : P →ₗ[R] Module.End R M) :
    IsPoissonModuleHom conn conn (LinearMap.id : M →ₗ[P] M) := fun _ _ ↦ rfl

/-- Composition of Poisson module morphisms is a Poisson module morphism. -/
theorem IsPoissonModuleHom.comp {conn : P →ₗ[R] Module.End R M}
    {conn' : P →ₗ[R] Module.End R M'} {conn'' : P →ₗ[R] Module.End R M''}
    {φ : M' →ₗ[P] M''} {ψ : M →ₗ[P] M'}
    (hφ : IsPoissonModuleHom conn' conn'' φ) (hψ : IsPoissonModuleHom conn conn' ψ) :
    IsPoissonModuleHom conn conn'' (φ ∘ₗ ψ) :=
  fun f m ↦ by simp only [LinearMap.comp_apply, hψ f m, hφ f (ψ m)]

/-- Inverse of a `P`-linear equivalence that is a Poisson module morphism. -/
theorem IsPoissonModuleHom.symm {conn : P →ₗ[R] Module.End R M}
    {conn' : P →ₗ[R] Module.End R M'} {e : M ≃ₗ[P] M'}
    (he : IsPoissonModuleHom conn conn' e.toLinearMap) :
    IsPoissonModuleHom conn' conn e.symm.toLinearMap := fun f m' ↦ e.injective <| by
  rw [LinearEquiv.coe_toLinearMap, e.apply_symm_apply, ← LinearEquiv.coe_toLinearMap,
    he f (e.symm m'), LinearEquiv.coe_toLinearMap, e.apply_symm_apply]

/-- The kernel `LinearMap.ker ψ` of a Poisson module morphism `ψ` is a Poisson submodule. -/
theorem IsPoissonModuleHom.isPoissonSubmodule_ker {conn : P →ₗ[R] Module.End R M}
    {conn' : P →ₗ[R] Module.End R M'} {ψ : M →ₗ[P] M'} (hψ : IsPoissonModuleHom conn conn' ψ) :
    IsPoissonSubmodule conn (LinearMap.ker ψ) := fun f m hm ↦ by
  rw [LinearMap.mem_ker] at hm ⊢; rw [hψ f m, hm, map_zero]

/-- The image `LinearMap.range ψ` of a Poisson module morphism `ψ` is a Poisson submodule. -/
theorem IsPoissonModuleHom.isPoissonSubmodule_range {conn : P →ₗ[R] Module.End R M}
    {conn' : P →ₗ[R] Module.End R M'} {ψ : M →ₗ[P] M'} (hψ : IsPoissonModuleHom conn conn' ψ) :
    IsPoissonSubmodule conn' (LinearMap.range ψ) := by
  rintro f _ ⟨m, rfl⟩; exact ⟨conn f m, hψ f m⟩
end PoissonModuleHomBasic

section PoissonModuleHomIso
variable {M M' : Type*}
  [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower R P M]
  [AddCommGroup M'] [Module R M'] [Module P M'] [IsScalarTower R P M']

/-- Submodule inclusion `N.subtype` is a Poisson module morphism. -/
theorem IsPoissonSubmodule.isPoissonModuleHom_subtype {conn : P →ₗ[R] Module.End R M}
    {N : Submodule P M} (hN : IsPoissonSubmodule conn N) :
    IsPoissonModuleHom hN.restrict conn N.subtype := fun _ _ ↦ rfl

/-- Canonical quotient projection `N.mkQ` is a Poisson module morphism. -/
theorem IsPoissonSubmodule.isPoissonModuleHom_mkQ {conn : P →ₗ[R] Module.End R M}
    {N : Submodule P M} (hN : IsPoissonSubmodule conn N) :
    IsPoissonModuleHom conn hN.quotient N.mkQ := fun _ _ ↦ rfl

/-- First isomorphism theorem for Poisson modules: `ψ.quotKerEquivRange` is a Poisson module
morphism from `M ⧸ LinearMap.ker ψ` onto `LinearMap.range ψ`. -/
theorem IsPoissonModuleHom.quotKerEquivRange {conn : P →ₗ[R] Module.End R M}
    {conn' : P →ₗ[R] Module.End R M'} {ψ : M →ₗ[P] M'} (hψ : IsPoissonModuleHom conn conn' ψ) :
    IsPoissonModuleHom hψ.isPoissonSubmodule_ker.quotient
      hψ.isPoissonSubmodule_range.restrict
      ψ.quotKerEquivRange.toLinearMap := fun f x ↦ by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.ker ψ) x
  exact Subtype.ext (hψ f m)

/-- Inverse direction of the first isomorphism theorem for Poisson modules. -/
theorem IsPoissonModuleHom.quotKerEquivRange_symm {conn : P →ₗ[R] Module.End R M}
    {conn' : P →ₗ[R] Module.End R M'} {ψ : M →ₗ[P] M'} (hψ : IsPoissonModuleHom conn conn' ψ) :
    IsPoissonModuleHom
      hψ.isPoissonSubmodule_range.restrict
      hψ.isPoissonSubmodule_ker.quotient
      ψ.quotKerEquivRange.symm.toLinearMap :=
  hψ.quotKerEquivRange.symm
end PoissonModuleHomIso

end RegularAndSubmodules

/-! ### `[Nontrivial R]` non-vacuity and separation witnesses -/

section Witnesses

/-- In `SymmetricAlgebra R (TauCeti.heisenberg R)`, the principal ideal generated by `ι Z` is a
Poisson submodule of the regular Poisson module. -/
theorem isPoissonSubmodule_span_heisenbergZ (R : Type*) [CommRing R] :
    IsPoissonSubmodule (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R))
      (Ideal.span {SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergZ R)}) := by
  rw [isPoissonSubmodule_ideal_iff, isPoissonIdeal_iff]; intro f g hg
  rw [SymmetricAlgebra.isPoissonBracket_liePoissonBracket.skew f g]
  refine Submodule.neg_mem _ ?_
  have hz : ∀ k : SymmetricAlgebra R (TauCeti.heisenberg R),
      SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)
        (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergZ R)) k = 0 := fun k ↦ by
    induction k using SymmetricAlgebra.induction with
    | algebraMap r =>
      exact SymmetricAlgebra.isPoissonBracket_liePoissonBracket.apply_algebraMap_right _ r
    | ι _ => rw [SymmetricAlgebra.liePoissonBracket_ι_ι, TauCeti.heisenbergZ_lie, map_zero]
    | add _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | mul _ _ ih₁ ih₂ =>
      rw [SymmetricAlgebra.isPoissonBracket_liePoissonBracket.leibniz_right, ih₁, ih₂,
        zero_mul, mul_zero, add_zero]
  refine Submodule.span_induction (fun _ hx ↦ ?_) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add, LinearMap.add_apply]; exact add_mem ih₁ ih₂)
    (fun p _ hx ih ↦ ?_) hg
  · rcases Set.mem_singleton_iff.mp hx with rfl; rw [hz f]; exact zero_mem _
  · rw [smul_eq_mul, SymmetricAlgebra.isPoissonBracket_liePoissonBracket.leibniz_left]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ p ih) (Ideal.mul_mem_left _ _ hx)

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Over `[Nontrivial R]`, the zero action `0` on `SymmetricAlgebra R (TauCeti.heisenberg R)` is
not a Poisson module structure for the Heisenberg Lie–Poisson bracket. -/
theorem not_isPoissonModule_heisenberg_zero :
    ¬ (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)).IsPoissonModule
      (0 : SymmetricAlgebra R (TauCeti.heisenberg R) →ₗ[R]
        Module.End R (SymmetricAlgebra R (TauCeti.heisenberg R))) := fun h ↦ by
  have hleib := h.leibniz_smul
    (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R))
    (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R)) 1
  simp only [LinearMap.zero_apply, smul_eq_mul, mul_one, mul_zero, add_zero] at hleib
  exact SymmetricAlgebra.liePoissonBracket_heisenbergX_heisenbergY_ne_zero R hleib.symm

/-- Positive and negative `[Nontrivial R]` witnesses for `LinearMap.IsPoissonModule`. -/
theorem exists_isPoissonModule_and_exists_not_isPoissonModule :
    (∃ conn : SymmetricAlgebra R (TauCeti.heisenberg R) →ₗ[R]
        Module.End R (SymmetricAlgebra R (TauCeti.heisenberg R)),
        conn ≠ 0 ∧
          (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)).IsPoissonModule conn) ∧
      ∃ conn : SymmetricAlgebra R (TauCeti.heisenberg R) →ₗ[R]
        Module.End R (SymmetricAlgebra R (TauCeti.heisenberg R)),
        ¬ (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)).IsPoissonModule conn :=
  ⟨⟨SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R),
      SymmetricAlgebra.liePoissonBracket_heisenberg_ne_zero R,
      SymmetricAlgebra.isPoissonBracket_liePoissonBracket.isPoissonModule_self⟩,
    ⟨0, not_isPoissonModule_heisenberg_zero R⟩⟩

/-- Negative `[Nontrivial R]` witness for `LinearMap.IsPoissonSubmodule`: `Ideal.span {ι X}` is not
a Poisson submodule of the regular Heisenberg Poisson module. -/
theorem not_isPoissonSubmodule_span_heisenbergX :
    ¬ IsPoissonSubmodule (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R))
      (Ideal.span {SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)}) := by
  rw [isPoissonSubmodule_ideal_iff]; exact SymmetricAlgebra.not_isPoissonIdeal_span_ι_heisenbergX R

/-- Negative `[Nontrivial R]` witness for `LinearMap.IsPoissonModuleHom`: left multiplication by
`ι X` on `SymmetricAlgebra R (TauCeti.heisenberg R)` is `P`-linear but not a Poisson module
morphism. -/
theorem not_isPoissonModuleHom_lsmul_heisenbergX :
    ¬ IsPoissonModuleHom
      (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R))
      (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R))
      (LinearMap.lsmul (SymmetricAlgebra R (TauCeti.heisenberg R))
        (SymmetricAlgebra R (TauCeti.heisenberg R))
        (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R))) := by
  intro hψ
  let x := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)
  let y := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R)
  have hxy := hψ y 1
  simp only [LinearMap.lsmul_apply, smul_eq_mul, mul_one,
    SymmetricAlgebra.isPoissonBracket_liePoissonBracket.apply_one_right, map_zero] at hxy
  rw [SymmetricAlgebra.isPoissonBracket_liePoissonBracket.skew y x] at hxy
  exact SymmetricAlgebra.liePoissonBracket_heisenbergX_heisenbergY_ne_zero R
    (neg_eq_zero.mp hxy.symm)

end Witnesses

end LinearMap
