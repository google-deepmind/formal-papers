module

public import PaperLib.Algebra.Lie.RelRotaBaxter

/-!
# Coefficient Module Wrappers for Relative Rota–Baxter Lie Algebra Cohomology

Over an arbitrary commutative ring `R`, this module defines the Lie module wrappers supporting the
relative Rota–Baxter cochain complex of `(A, V, T)` with coefficients in a representation
`rep : LieAlgebra.RelRotaBaxter.Rep T S` on a `2`-term complex `S : M →ₗ[R] B`:

* `LieAlgebra.RelRotaBaxter.Cohomology.RepB`: `B` equipped with the `A`-Lie-module action
  `x ⬝ b = rep.rhoB x b`.
* `LieAlgebra.RelRotaBaxter.Cohomology.HomMod`: `V →ₗ[R] M` equipped with the `A`-Lie-module action
  `(x ⬝ g) v = rep.rhoM x (g v) - g ⁅x, v⁆`.
* `LieAlgebra.RelRotaBaxter.Cohomology.muHom`: the `A`-module homomorphism `RepB rep →ₗ⁅R, A⁆
  HomMod rep` sending `b` to `v ↦ rep.mu v b`.
* `LieAlgebra.RelRotaBaxter.Cohomology.InducedRepB`: `B` equipped with the `InducedLie T`-module
  action `u ⬝_T b = rep.rhoB (T u) b - S (rep.mu u b)`.

## References

* Qinxiu Sun, Qianwen Zhu, *Non-abelian extensions of relative Rota-Baxter Lie algebras and
  Wells type exact sequences*, arXiv:2404.02752 (2024) (source licensed under CC BY 4.0).
-/

public section

universe uR uA uV uB uM

namespace LieAlgebra.RelRotaBaxter.Cohomology

section ModuleWrappers

variable {R : Type uR} {A : Type uA} {V : Type uV} {B : Type uB} {M : Type uM}
  [CommRing R] [LieRing A] [LieAlgebra R A]
  [AddCommGroup V] [Module R V] [LieRingModule A V]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

/-- Wrapper around `B` equipping it with the `A`-Lie-module structure `x ⬝ b = rep.rhoB x b`. -/
@[ext]
structure RepB (_rep : Rep T S) where
  /-- The underlying element of `B`. -/
  val : B

namespace RepB

variable {rep : Rep T S}

/-- Equivalence between `RepB rep` and `B`. -/
@[expose] def toEquiv (rep : Rep T S) : RepB rep ≃ B where
  toFun b := b.val
  invFun b := ⟨b⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (RepB rep) := (toEquiv rep).addCommGroup

instance instModule : Module R (RepB rep) :=
  { toEquiv rep with map_add' := fun _ _ ↦ rfl : RepB rep ≃+ B }.module R

/-- Linear equivalence identifying `RepB rep` with `B`. -/
def equiv : RepB rep ≃ₗ[R] B where
  __ := toEquiv rep
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem val_zero : (0 : RepB rep).val = 0 := by rfl

@[simp, grind =] theorem val_add (a b : RepB rep) : (a + b).val = a.val + b.val := by rfl

@[simp, grind =] theorem val_neg (a : RepB rep) : (-a).val = -a.val := by rfl

@[simp, grind =] theorem val_sub (a b : RepB rep) : (a - b).val = a.val - b.val := by rfl

@[simp, grind =] theorem val_smul (c : R) (a : RepB rep) : (c • a).val = c • a.val := by rfl

@[simp] theorem equiv_apply (a : RepB rep) : equiv a = a.val := by rfl

@[simp] theorem equiv_symm_apply (b : B) : (equiv (rep := rep)).symm b = ⟨b⟩ := by rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
instance instBracket : Bracket A (RepB rep) where
  bracket x b := ⟨rep.rhoB x b.val⟩

@[simp, grind =]
theorem val_lie (x : A) (b : RepB rep) : ⁅x, b⁆.val = rep.rhoB x b.val := by rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
instance instLieRingModule : LieRingModule A (RepB rep) where
  add_lie x y b := RepB.ext <| by simp
  lie_add x a b := RepB.ext <| by simp
  leibniz_lie x y b := RepB.ext <| by
    simp only [val_add, val_lie, LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply,
      mul_apply_eq_comp]
    abel

instance instLieModule : LieModule R A (RepB rep) where
  smul_lie c x b := RepB.ext <| by simp [val_lie]
  lie_smul c x b := RepB.ext <| by simp [val_lie]

end RepB

/-- Wrapper around `V →ₗ[R] M` carrying the `A`-module action
`⁅x, g⁆ v = rep.rhoM x (g v) - g ⁅x, v⁆`. -/
@[ext]
structure HomMod (_rep : Rep T S) where
  /-- The underlying linear map `V →ₗ[R] M`. -/
  toLinearMap : V →ₗ[R] M

namespace HomMod

variable {rep : Rep T S}

/-- Equivalence between `HomMod rep` and `V →ₗ[R] M`. -/
@[expose] def toEquiv (rep : Rep T S) : HomMod rep ≃ (V →ₗ[R] M) where
  toFun g := g.toLinearMap
  invFun g := ⟨g⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (HomMod rep) := (toEquiv rep).addCommGroup

instance instModule : Module R (HomMod rep) :=
  { toEquiv rep with map_add' := fun _ _ ↦ rfl : HomMod rep ≃+ (V →ₗ[R] M) }.module R

/-- Linear equivalence identifying `HomMod rep` with `V →ₗ[R] M`. -/
def equiv : HomMod rep ≃ₗ[R] (V →ₗ[R] M) where
  __ := toEquiv rep
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toLinearMap_zero : (0 : HomMod rep).toLinearMap = 0 := by rfl

@[simp, grind =]
theorem toLinearMap_add (f g : HomMod rep) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := by rfl

@[simp, grind =]
theorem toLinearMap_neg (f : HomMod rep) : (-f).toLinearMap = -f.toLinearMap := by rfl

@[simp, grind =]
theorem toLinearMap_sub (f g : HomMod rep) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := by rfl

@[simp, grind =]
theorem toLinearMap_smul (c : R) (f : HomMod rep) :
    (c • f).toLinearMap = c • f.toLinearMap := by rfl

@[simp]
theorem equiv_apply (f : HomMod rep) : equiv f = f.toLinearMap := by rfl

@[simp]
theorem equiv_symm_apply (f : V →ₗ[R] M) : (equiv (rep := rep)).symm f = ⟨f⟩ := by rfl

section HomModLie

attribute [local instance 100] LieRing.ofAssociativeRing

instance instBracket [LieModule R A V] : Bracket A (HomMod rep) where
  bracket x g :=
    ⟨{ toFun := fun v ↦ rep.rhoM x (g.toLinearMap v) - g.toLinearMap ⁅x, v⁆
       map_add' := fun u v ↦ by simp only [map_add, lie_add]; abel
       map_smul' := fun c v ↦ by simp only [map_smul, lie_smul, smul_sub, RingHom.id_apply] }⟩

@[simp, grind =]
theorem toLinearMap_lie_apply [LieModule R A V] (x : A) (g : HomMod rep) (v : V) :
    ⁅x, g⁆.toLinearMap v = rep.rhoM x (g.toLinearMap v) - g.toLinearMap ⁅x, v⁆ := by rfl

instance instLieRingModule [LieModule R A V] : LieRingModule A (HomMod rep) where
  add_lie x y g := HomMod.ext <| LinearMap.ext fun v ↦ by
    simp only [toLinearMap_add, LinearMap.add_apply, toLinearMap_lie_apply, map_add, add_lie]
    abel
  lie_add x f g := HomMod.ext <| LinearMap.ext fun v ↦ by
    simp only [toLinearMap_add, LinearMap.add_apply, toLinearMap_lie_apply, map_add]
    abel
  leibniz_lie x y g := HomMod.ext <| LinearMap.ext fun v ↦ by
    have hm : rep.rhoM ⁅x, y⁆ = rep.rhoM x ∘ₗ rep.rhoM y - rep.rhoM y ∘ₗ rep.rhoM x := by
      ext m
      simp [LieHom.map_lie, Ring.lie_def, mul_apply_eq_comp]
    have hv : g.toLinearMap ⁅x, ⁅y, v⁆⁆ =
        g.toLinearMap ⁅⁅x, y⁆, v⁆ + g.toLinearMap ⁅y, ⁅x, v⁆⁆ := by
      rw [leibniz_lie, map_add]
    simp only [toLinearMap_add, LinearMap.add_apply, toLinearMap_lie_apply, hm,
      LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hv]
    abel

instance instLieModule [LieModule R A V] : LieModule R A (HomMod rep) where
  smul_lie c x g := HomMod.ext <| LinearMap.ext fun v ↦ by
    simp only [toLinearMap_smul, LinearMap.smul_apply, toLinearMap_lie_apply, map_smul,
      smul_lie, smul_sub]
  lie_smul c x g := HomMod.ext <| LinearMap.ext fun v ↦ by
    simp only [toLinearMap_smul, LinearMap.smul_apply, toLinearMap_lie_apply, map_smul,
      smul_sub]

end HomModLie

end HomMod

/-- The `A`-module homomorphism `RepB rep →ₗ⁅R, A⁆ HomMod rep` sending `b` to `v ↦ rep.mu v b`. -/
def muHom [LieModule R A V] (rep : Rep T S) : RepB rep →ₗ⁅R, A⁆ HomMod rep where
  toFun b := ⟨rep.mu.flip b.val⟩
  map_add' a b := HomMod.ext <| LinearMap.ext fun v ↦ by simp
  map_smul' c b := HomMod.ext <| LinearMap.ext fun v ↦ by simp
  map_lie' {x b} := HomMod.ext <| LinearMap.ext fun v ↦ by
    simp only [RepB.val_lie, HomMod.toLinearMap_lie_apply, LinearMap.flip_apply,
      rep.mu_lie x v b.val]
    abel

@[simp, grind =]
theorem muHom_apply [LieModule R A V] (rep : Rep T S) (b : RepB rep) (v : V) :
    (muHom rep b).toLinearMap v = rep.mu v b.val := by rfl

/-- Wrapper around `B` carrying the `InducedLie T`-module action
`u ⬝_T b = rep.rhoB (T u) b - S (rep.mu u b)`. -/
@[ext]
structure InducedRepB (_rep : Rep T S) where
  /-- The underlying element of `B`. -/
  val : B

namespace InducedRepB

variable {rep : Rep T S}

/-- Equivalence between `InducedRepB rep` and `B`. -/
@[expose] def toEquiv (rep : Rep T S) : InducedRepB rep ≃ B where
  toFun b := b.val
  invFun b := ⟨b⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (InducedRepB rep) := (toEquiv rep).addCommGroup

instance instModule : Module R (InducedRepB rep) :=
  { toEquiv rep with map_add' := fun _ _ ↦ rfl : InducedRepB rep ≃+ B }.module R

/-- Linear equivalence identifying `InducedRepB rep` with `B`. -/
def equiv : InducedRepB rep ≃ₗ[R] B where
  __ := toEquiv rep
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem val_zero : (0 : InducedRepB rep).val = 0 := by rfl

@[simp, grind =] theorem val_add (a b : InducedRepB rep) : (a + b).val = a.val + b.val := by rfl

@[simp, grind =] theorem val_neg (a : InducedRepB rep) : (-a).val = -a.val := by rfl

@[simp, grind =] theorem val_sub (a b : InducedRepB rep) : (a - b).val = a.val - b.val := by rfl

@[simp, grind =] theorem val_smul (c : R) (a : InducedRepB rep) :
    (c • a).val = c • a.val := by rfl

@[simp] theorem equiv_apply (a : InducedRepB rep) : equiv a = a.val := by rfl

@[simp] theorem equiv_symm_apply (b : B) : (equiv (rep := rep)).symm b = ⟨b⟩ := by rfl

instance instBracket : Bracket (InducedLie T) (InducedRepB rep) where
  bracket u b := ⟨rep.rhoB (T u.val) b.val - S (rep.mu u.val b.val)⟩

@[simp, grind =]
theorem val_lie (u : InducedLie T) (b : InducedRepB rep) :
    ⁅u, b⁆.val = rep.rhoB (T u.val) b.val - S (rep.mu u.val b.val) := by rfl

section InducedLieMod

attribute [local instance 100] LieRing.ofAssociativeRing

instance instLieRingModule [hT : LieModule.IsRelRotaBaxterOp T] :
    LieRingModule (InducedLie T) (InducedRepB rep) where
  add_lie u v b := InducedRepB.ext <| by
    simp only [val_add, val_lie, InducedLie.val_add, map_add, LinearMap.add_apply]
    abel
  lie_add u a b := InducedRepB.ext <| by
    simp only [val_add, val_lie, map_add]
    abel
  leibniz_lie u v b := InducedRepB.ext <| by
    have hcomm (x y : A) (z : B) :
        rep.rhoB ⁅x, y⁆ z = rep.rhoB x (rep.rhoB y z) - rep.rhoB y (rep.rhoB x z) := by
      simp [LieHom.map_lie, Ring.lie_def, mul_apply_eq_comp]
    have hTuv : T (⁅T u.val, v.val⁆ - ⁅T v.val, u.val⁆) = ⁅T u.val, T v.val⁆ :=
      (hT.map_lie_relRotaBaxter u.val v.val).symm
    simp only [val_add, val_lie, InducedLie.val_lie, hTuv, hcomm, map_sub,
      rep.mu_lie (T u.val) v.val b.val, rep.mu_lie (T v.val) u.val b.val, LinearMap.sub_apply,
      rep.rhoB_op u.val (rep.mu v.val b.val), rep.rhoB_op v.val (rep.mu u.val b.val)]
    abel

instance instLieModule [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] :
    LieModule R (InducedLie T) (InducedRepB rep) where
  smul_lie c u b := InducedRepB.ext <| by
    simp only [val_smul, val_lie, InducedLie.val_smul, map_smul, LinearMap.smul_apply, smul_sub]
  lie_smul c u b := InducedRepB.ext <| by
    simp only [val_smul, val_lie, map_smul, smul_sub]

end InducedLieMod

end InducedRepB

end ModuleWrappers

end LieAlgebra.RelRotaBaxter.Cohomology
