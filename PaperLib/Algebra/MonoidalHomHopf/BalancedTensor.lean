module

public import PaperLib.Algebra.MonoidalHomHopf.HomModule

/-!
# Balanced Tensor Products over Monoidal Hom-Algebras

Coequalizer construction of the relative tensor product `M ⊗_A N` (`BalancedTensor R A M N`) in the
symmetric monoidal category of Hom-modules over a commutative ring `R`, following
Caenepeel–Goyvaerts ("Monoidal Hom-Hopf algebras", 2011):

1. **Balanced tensor product (`BalancedTensor`)**: the quotient `(M ⊗[R] N) ⧸ balancedRel R A M N`
   modulo `(m · a) ⊗ n - μ(m) ⊗ (a · ν⁻¹(n))`, universal property `lift`, and functoriality `map`.
2. **Induced Hom-bimodule structures**: left `B`-Hom-module and right `C`-Hom-module actions on
   `BalancedTensor R A M N` via the twisted monoidal associator.
3. **Coherence equivalences**: Hom-bilinear left unitor `BalancedTensor.lid`, right unitor
   `BalancedTensor.rid`, and twisted associator `BalancedTensor.assoc`.

## Main declarations

- `MonoidalHom.balancedRel`, `MonoidalHom.BalancedTensor`, `MonoidalHom.BalancedTensor.tmul`,
  `MonoidalHom.BalancedTensor.mkBilin`, `MonoidalHom.BalancedTensor.lift`,
  `MonoidalHom.BalancedTensor.map`.
- `MonoidalHom.instHomLeftModuleBalancedTensor`, `MonoidalHom.instHomRightModuleBalancedTensor`,
  `MonoidalHom.instHomBimoduleBalancedTensor`.
- `MonoidalHom.BalancedTensor.lid`, `MonoidalHom.BalancedTensor.rid`,
  `MonoidalHom.BalancedTensor.assoc`.

## References

* Serkan Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras*,
  arXiv:1905.10639 (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace MonoidalHom

/-! ### 1. Balanced tensor product over a monoidal Hom-algebra -/

section BalancedTensorDef

variable (R A M N : Type*) [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]
  [AddCommGroup N] [Module R N] [HomModule R N] [HomLeftModule R A N]

/-- The `R`-submodule of `M ⊗[R] N` spanned by the Hom-balancing relations
`(m · a) ⊗ₜ n - twist m ⊗ₜ (a · twistInv n)` defining the coequalizer `M ⊗_A N` in the monoidal
category of Hom-modules. -/
def balancedRel : Submodule R (M ⊗[R] N) :=
  Submodule.span R
    {x | ∃ (m : M) (a : A) (n : N),
      x = hsmulRight R m a ⊗ₜ[R] n - twist (R := R) m ⊗ₜ[R] hsmulLeft R a (twistInv (R := R) n)}

/-- The Hom-balancing submodule `balancedRel R A M N` is invariant under `twist` and `twistInv`,
hence is a `HomSubmodule` of `M ⊗[R] N`. -/
instance instIsHomSubmoduleBalancedRel : IsHomSubmodule R (balancedRel R A M N) where
  twist_mem' x hx := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨m, a, n, rfl⟩
      rw [map_sub, twist_tmul, twist_tmul, ← twist_hsmulRight, ← twist_hsmulLeft, twist_twistInv]
      exact Submodule.subset_span ⟨twist (R := R) m, twist (R := R) a, twist (R := R) n, by simp⟩
    · simp
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [map_smul]; exact Submodule.smul_mem _ r hu
  twistInv_mem' x hx := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨m, a, n, rfl⟩
      rw [map_sub, twistInv_tmul, twistInv_tmul, ← twistInv_hsmulRight, ← twistInv_hsmulLeft,
        twistInv_twist]
      exact Submodule.subset_span
        ⟨twistInv (R := R) m, twistInv (R := R) a, twistInv (R := R) n, by simp⟩
    · simp
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [map_smul]; exact Submodule.smul_mem _ r hu

/-- The balanced tensor product `M ⊗_A N` of a right `A`-Hom-module `M` and a left `A`-Hom-module
`N` in the monoidal category of Hom-modules, defined as `(M ⊗[R] N) ⧸ balancedRel R A M N`. -/
def BalancedTensor : Type _ :=
  (M ⊗[R] N) ⧸ balancedRel R A M N

end BalancedTensorDef

section BalancedTensorInstances

variable {R A M N : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]
  [AddCommGroup N] [Module R N] [HomModule R N] [HomLeftModule R A N]

/-- Additive commutative group structure on `BalancedTensor R A M N`. -/
instance instAddCommGroupBalancedTensor : AddCommGroup (BalancedTensor R A M N) :=
  inferInstanceAs (AddCommGroup ((M ⊗[R] N) ⧸ balancedRel R A M N))

/-- `R`-module structure on `BalancedTensor R A M N`. -/
instance instModuleBalancedTensor : Module R (BalancedTensor R A M N) :=
  inferInstanceAs (Module R ((M ⊗[R] N) ⧸ balancedRel R A M N))

/-- Canonical `HomModule` structure on `BalancedTensor R A M N` with `twist (m ⊗_A n) =
twist m ⊗_A twist n`. -/
instance instHomModuleBalancedTensor : HomModule R (BalancedTensor R A M N) :=
  inferInstanceAs (HomModule R ((M ⊗[R] N) ⧸ balancedRel R A M N))

end BalancedTensorInstances

namespace BalancedTensor

/-- The canonical `R`-bilinear map `M →ₗ[R] N →ₗ[R] BalancedTensor R A M N`. -/
def mkBilin (R A M N : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]
    [AddCommGroup N] [Module R N] [HomModule R N] [HomLeftModule R A N] :
    M →ₗ[R] N →ₗ[R] BalancedTensor R A M N :=
  TensorProduct.curry (balancedRel R A M N).mkQ

/-- Pure balanced tensor `m ⊗_A n` in `BalancedTensor R A M N`. -/
def tmul (R A : Type*) {M N : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]
    [AddCommGroup N] [Module R N] [HomModule R N] [HomLeftModule R A N] (m : M) (n : N) :
    BalancedTensor R A M N :=
  mkBilin R A M N m n

section Basic

variable {R A M N : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]
  [AddCommGroup N] [Module R N] [HomModule R N] [HomLeftModule R A N]

@[simp] theorem mkBilin_apply (m : M) (n : N) : mkBilin R A M N m n = tmul R A m n := by rfl

@[simp] theorem tmul_zero (m : M) : tmul R A m (0 : N) = 0 := map_zero (mkBilin R A M N m)

@[simp] theorem zero_tmul (n : N) : tmul R A (0 : M) n = 0 := by
  change mkBilin R A M N 0 n = 0; simp

@[simp] theorem tmul_add (m : M) (n₁ n₂ : N) :
    tmul R A m (n₁ + n₂) = tmul R A m n₁ + tmul R A m n₂ :=
  map_add (mkBilin R A M N m) n₁ n₂

@[simp] theorem add_tmul (m₁ m₂ : M) (n : N) :
    tmul R A (m₁ + m₂) n = tmul R A m₁ n + tmul R A m₂ n := by
  change mkBilin R A M N (m₁ + m₂) n = mkBilin R A M N m₁ n + mkBilin R A M N m₂ n; simp

@[simp] theorem tmul_neg (m : M) (n : N) : tmul R A m (-n) = -tmul R A m n :=
  map_neg (mkBilin R A M N m) n

@[simp] theorem neg_tmul (m : M) (n : N) : tmul R A (-m) n = -tmul R A m n := by
  change mkBilin R A M N (-m) n = -mkBilin R A M N m n; simp

@[simp] theorem tmul_sub (m : M) (n₁ n₂ : N) :
    tmul R A m (n₁ - n₂) = tmul R A m n₁ - tmul R A m n₂ :=
  map_sub (mkBilin R A M N m) n₁ n₂

@[simp] theorem sub_tmul (m₁ m₂ : M) (n : N) :
    tmul R A (m₁ - m₂) n = tmul R A m₁ n - tmul R A m₂ n := by
  change mkBilin R A M N (m₁ - m₂) n = mkBilin R A M N m₁ n - mkBilin R A M N m₂ n; simp

@[simp] theorem tmul_smul (r : R) (m : M) (n : N) : tmul R A m (r • n) = r • tmul R A m n :=
  map_smul (mkBilin R A M N m) r n

@[simp] theorem smul_tmul (r : R) (m : M) (n : N) : tmul R A (r • m) n = r • tmul R A m n := by
  change mkBilin R A M N (r • m) n = r • mkBilin R A M N m n; simp

@[simp] theorem twist_tmul (m : M) (n : N) :
    twist (R := R) (tmul R A m n) = tmul R A (twist (R := R) m) (twist (R := R) n) := by rfl

@[simp] theorem twistInv_tmul (m : M) (n : N) :
    twistInv (R := R) (tmul R A m n) = tmul R A (twistInv (R := R) m) (twistInv (R := R) n) := by
  rfl

/-- Right-to-left Hom-balancing relation in `BalancedTensor R A M N`:
`(m · a) ⊗_A n = twist m ⊗_A (a · twistInv n)`. -/
theorem tmul_hsmulRight (m : M) (a : A) (n : N) :
    tmul R A (hsmulRight R m a) n =
      tmul R A (twist (R := R) m) (hsmulLeft R a (twistInv (R := R) n)) :=
  Submodule.Quotient.eq (balancedRel R A M N) |>.mpr (Submodule.subset_span ⟨m, a, n, rfl⟩)

/-- Left-to-right Hom-balancing relation in `BalancedTensor R A M N`:
`m ⊗_A (a · n) = (twistInv m · a) ⊗_A twist n`. -/
theorem tmul_hsmulLeft (m : M) (a : A) (n : N) :
    tmul R A m (hsmulLeft R a n) =
      tmul R A (hsmulRight R (twistInv (R := R) m) a) (twist (R := R) n) := by
  simpa using (tmul_hsmulRight (R := R) (A := A) (twistInv (R := R) m) a (twist (R := R) n)).symm

/-- Induction principle for `BalancedTensor R A M N`. -/
@[elab_as_elim]
theorem induction_on {motive : BalancedTensor R A M N → Prop} (z : BalancedTensor R A M N)
    (tmul : ∀ (m : M) (n : N), motive (tmul R A m n))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  Submodule.Quotient.induction_on (balancedRel R A M N) z fun t ↦
    TensorProduct.inductionOn t tmul fun _ _ hx hy ↦ add _ _ hx hy

/-- Universal property of `BalancedTensor R A M N`: any `R`-bilinear map `f : M →ₗ[R] N →ₗ[R] P`
satisfying `f (m · a) n = f (twist m) (a · twistInv n)` factors uniquely through an `R`-linear map
`BalancedTensor R A M N →ₗ[R] P`. -/
def lift {P : Type*} [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] N →ₗ[R] P)
    (hf : ∀ (m : M) (a : A) (n : N),
      f (hsmulRight R m a) n = f (twist (R := R) m) (hsmulLeft R a (twistInv (R := R) n))) :
    BalancedTensor R A M N →ₗ[R] P :=
  (balancedRel R A M N).liftQ (TensorProduct.lift f) <|
    Submodule.span_le.mpr <| by rintro _ ⟨m, a, n, rfl⟩; simp [LinearMap.mem_ker, hf m a n]

@[simp] theorem lift_tmul {P : Type*} [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] N →ₗ[R] P)
    (hf : ∀ (m : M) (a : A) (n : N),
      f (hsmulRight R m a) n = f (twist (R := R) m) (hsmulLeft R a (twistInv (R := R) n)))
    (m : M) (n : N) :
    lift f hf (tmul R A m n) = f m n := by rfl

/-- Two `R`-linear maps out of `BalancedTensor R A M N` agreeing on all pure balanced tensors
`tmul R A m n` are equal. -/
theorem ext {P : Type*} [AddCommGroup P] [Module R P]
    {g₁ g₂ : BalancedTensor R A M N →ₗ[R] P}
    (h : ∀ (m : M) (n : N), g₁ (tmul R A m n) = g₂ (tmul R A m n)) :
    g₁ = g₂ := by
  apply LinearMap.ext; intro z
  induction z using BalancedTensor.induction_on with
  | tmul m n => exact h m n
  | add x y hx hy => simp [hx, hy]

/-- If `f : M →ₗ[R] N →ₗ[R] P` intertwines `twist`, then `BalancedTensor.lift f hf` is a
Hom-linear map. -/
theorem isHomMap_lift {P : Type*} [AddCommGroup P] [Module R P] [HomModule R P]
    (f : M →ₗ[R] N →ₗ[R] P)
    (hf : ∀ (m : M) (a : A) (n : N),
      f (hsmulRight R m a) n = f (twist (R := R) m) (hsmulLeft R a (twistInv (R := R) n)))
    (htwist : ∀ (m : M) (n : N),
      f (twist (R := R) m) (twist (R := R) n) = twist (R := R) (f m n)) :
    IsHomMap (lift f hf) := by
  rw [isHomMap_def]; apply BalancedTensor.ext; intro m n; simp [htwist]

end Basic

section Map

variable {R A M M' N N' : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]
  [AddCommGroup M'] [Module R M'] [HomModule R M'] [HomRightModule R A M']
  [AddCommGroup N] [Module R N] [HomModule R N] [HomLeftModule R A N]
  [AddCommGroup N'] [Module R N'] [HomModule R N'] [HomLeftModule R A N']

/-- Functoriality of `BalancedTensor` on right `A`-Hom-linear `f : M →ₗ[R] M'` and left
`A`-Hom-linear `g : N →ₗ[R] N'`. -/
def map (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    (hf : IsHomRightLinear R A f) (hg : IsHomLeftLinear R A g) :
    BalancedTensor R A M N →ₗ[R] BalancedTensor R A M' N' :=
  lift
    (LinearMap.mk₂ R (fun m n ↦ tmul R A (f m) (g n))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
    fun m a n ↦ by
      simp only [LinearMap.mk₂_apply]
      rw [hf.map_hsmulRight, tmul_hsmulRight, hf.isHomMap.map_twist, hg.map_hsmulLeft,
        hg.isHomMap.map_twistInv]

@[simp] theorem map_tmul (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    (hf : IsHomRightLinear R A f) (hg : IsHomLeftLinear R A g) (m : M) (n : N) :
    map f g hf hg (tmul R A m n) = tmul R A (f m) (g n) := by rfl

/-- `BalancedTensor.map` preserves Hom-linearity (`IsHomMap`). -/
theorem isHomMap_map (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    (hf : IsHomRightLinear R A f) (hg : IsHomLeftLinear R A g) :
    IsHomMap (map f g hf hg) :=
  isHomMap_lift _ _ fun m n ↦ by simp [hf.isHomMap.map_twist, hg.isHomMap.map_twist]

end Map

end BalancedTensor

/-! ### 2. Induced Hom-bimodule structures on `BalancedTensor` -/

section BalancedBimodule

/-- Induced left `B`-Hom-module structure on `BalancedTensor R A M N` when `M` is a
`(B, A)`-Hom-bimodule, defined categorically via `(hlact ⊗ id_N) ∘ assoc⁻¹` so that
`b · (m ⊗_A n) = (twistInv b · m) ⊗_A twist n`. -/
instance instHomLeftModuleBalancedTensor {R B A M N : Type*} [CommRing R]
    [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R B A M]
    [AddCommGroup N] [Module R N] [HomModule R N] [HomLeftModule R A N] :
    HomLeftModule R B (BalancedTensor R A M N) where
  hlact := TensorProduct.lift
    { toFun := fun b ↦ BalancedTensor.lift
        (LinearMap.mk₂ R
          (fun (m : M) (n : N) ↦
            BalancedTensor.tmul R A (hsmulLeft R (twistInv (R := R) b) m) (twist (R := R) n))
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
        fun m a n ↦ by
          simp only [LinearMap.mk₂_apply]
          rw [hsmulLeft_hsmulRight, BalancedTensor.tmul_hsmulRight, ← twist_hsmulLeft,
            ← twist_hsmulLeft, twist_twistInv, twistInv_twist, twist_twistInv]
      map_add' := fun _ _ ↦ by apply BalancedTensor.ext; intro m n; simp
      map_smul' := fun _ _ ↦ by apply BalancedTensor.ext; intro m n; simp }
  hlact_twist b z := by
    induction z using BalancedTensor.induction_on with
    | tmul m n =>
      change BalancedTensor.tmul R A
          (hsmulLeft R (twistInv (R := R) (twist (R := R) b)) (twist (R := R) m))
          (twist (R := R) (twist (R := R) n)) =
        twist (R := R)
          (BalancedTensor.tmul R A (hsmulLeft R (twistInv (R := R) b) m) (twist (R := R) n))
      rw [BalancedTensor.twist_tmul, ← twist_hsmulLeft, twist_twistInv, twistInv_twist]
    | add x y hx hy =>
      rw [map_add, TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add, map_add,
        hx, hy]
  hom_mul_hlact b₁ b₂ z := by
    induction z using BalancedTensor.induction_on with
    | tmul m n =>
      change BalancedTensor.tmul R A
          (hsmulLeft R (twistInv (R := R) (hmul R b₁ b₂)) (twist (R := R) m))
          (twist (R := R) (twist (R := R) n)) =
        BalancedTensor.tmul R A
          (hsmulLeft R (twistInv (R := R) (twist (R := R) b₁))
            (hsmulLeft R (twistInv (R := R) b₂) m))
          (twist (R := R) (twist (R := R) n))
      rw [← hmul_twistInv, hmul_hsmulLeft_twist, twist_twistInv, twistInv_twist]
    | add x y hx hy =>
      rw [map_add, TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add,
        TensorProduct.tmul_add, map_add, hx, hy]
  one_hlact z := by
    induction z using BalancedTensor.induction_on with
    | tmul m n =>
      change BalancedTensor.tmul R A
          (hsmulLeft R (twistInv (R := R) (one (R := R) (A := B))) m) (twist (R := R) n) =
        twist (R := R) (BalancedTensor.tmul R A m n)
      simp
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

@[simp] theorem BalancedTensor.hsmulLeft_tmul {R B A M N : Type*} [CommRing R]
    [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R B A M]
    [AddCommGroup N] [Module R N] [HomModule R N] [HomLeftModule R A N]
    (b : B) (m : M) (n : N) :
    hsmulLeft R b (BalancedTensor.tmul R A m n) =
      BalancedTensor.tmul R A (hsmulLeft R (twistInv (R := R) b) m) (twist (R := R) n) := by
  rw [hsmulLeft_def]; rfl

/-- Induced right `C`-Hom-module structure on `BalancedTensor R A M N` when `N` is an
`(A, C)`-Hom-bimodule, defined categorically via `(id_M ⊗ hract) ∘ assoc` so that
`(m ⊗_A n) · c = twist m ⊗_A (n · twistInv c)`. -/
instance instHomRightModuleBalancedTensor {R A C M N : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup C] [Module R C] [MonoidalHomAlgebra R C]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]
    [AddCommGroup N] [Module R N] [HomModule R N] [HomBimodule R A C N] :
    HomRightModule R C (BalancedTensor R A M N) where
  hract := TensorProduct.lift <| BalancedTensor.lift
    (LinearMap.mk₂ R
      (fun (m : M) (n : N) ↦
        { toFun := fun (c : C) ↦
            BalancedTensor.tmul R A (twist (R := R) m) (hsmulRight R n (twistInv (R := R) c))
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp })
      (fun _ _ _ ↦ by ext c; simp) (fun _ _ _ ↦ by ext c; simp)
      (fun _ _ _ ↦ by ext c; simp) (fun _ _ _ ↦ by ext c; simp))
    fun m a n ↦ by
      ext c; simp only [LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← twist_hsmulRight, BalancedTensor.tmul_hsmulRight, hsmulRight_hsmulLeft]; simp
  hract_twist z c := by
    induction z using BalancedTensor.induction_on with
    | tmul m n =>
      change BalancedTensor.tmul R A (twist (R := R) (twist (R := R) m))
          (hsmulRight R (twist (R := R) n) (twistInv (R := R) (twist (R := R) c))) =
        twist (R := R)
          (BalancedTensor.tmul R A (twist (R := R) m) (hsmulRight R n (twistInv (R := R) c)))
      rw [BalancedTensor.twist_tmul, ← twist_hsmulRight, twist_twistInv, twistInv_twist]
    | add x y hx hy =>
      rw [map_add, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, map_add, map_add,
        hx, hy]
  hom_hract_mul z c₁ c₂ := by
    induction z using BalancedTensor.induction_on with
    | tmul m n =>
      change BalancedTensor.tmul R A (twist (R := R) (twist (R := R) m))
          (hsmulRight R (twist (R := R) n) (twistInv (R := R) (hmul R c₁ c₂))) =
        BalancedTensor.tmul R A (twist (R := R) (twist (R := R) m))
          (hsmulRight R (hsmulRight R n (twistInv (R := R) c₁))
            (twistInv (R := R) (twist (R := R) c₂)))
      rw [← hmul_twistInv, twist_hsmulRight_hmul, twist_twistInv, twistInv_twist]
    | add x y hx hy =>
      rw [map_add, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, map_add,
        TensorProduct.add_tmul, map_add, hx, hy]
  hract_one z := by
    induction z using BalancedTensor.induction_on with
    | tmul m n =>
      change BalancedTensor.tmul R A (twist (R := R) m)
          (hsmulRight R n (twistInv (R := R) (one (R := R) (A := C)))) =
        twist (R := R) (BalancedTensor.tmul R A m n)
      simp
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]

@[simp] theorem BalancedTensor.hsmulRight_tmul {R A C M N : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup C] [Module R C] [MonoidalHomAlgebra R C]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]
    [AddCommGroup N] [Module R N] [HomModule R N] [HomBimodule R A C N]
    (m : M) (n : N) (c : C) :
    hsmulRight R (BalancedTensor.tmul R A m n) c =
      BalancedTensor.tmul R A (twist (R := R) m) (hsmulRight R n (twistInv (R := R) c)) := by
  rw [hsmulRight_def]; rfl

/-- Induced `(B, C)`-Hom-bimodule structure on `BalancedTensor R A M N` when `M` is a
`(B, A)`-Hom-bimodule and `N` is an `(A, C)`-Hom-bimodule. -/
instance instHomBimoduleBalancedTensor {R B A C M N : Type*} [CommRing R]
    [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup C] [Module R C] [MonoidalHomAlgebra R C]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R B A M]
    [AddCommGroup N] [Module R N] [HomModule R N] [HomBimodule R A C N] :
    HomBimodule R B C (BalancedTensor R A M N) where
  hsmul_assoc b z c := by
    induction z using BalancedTensor.induction_on with
    | tmul m n =>
      simp only [BalancedTensor.hsmulRight_tmul, BalancedTensor.hsmulLeft_tmul,
        twistInv_twist, ← twist_hsmulLeft, ← twist_hsmulRight, twist_twistInv]
    | add x y hx hy =>
      rw [add_hsmulRight, hsmulLeft_add, hsmulLeft_add, add_hsmulRight, hx, hy]

end BalancedBimodule

/-! ### 3. Canonical Hom-unitor and Hom-associator equivalences for `BalancedTensor` -/

namespace BalancedTensor

private def lidFwd (R A N : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup N] [Module R N] [HomModule R N] [HomLeftModule R A N] :
    BalancedTensor R A A N →ₗ[R] N :=
  lift
    (LinearMap.mk₂ R (fun (a : A) (n : N) ↦ hsmulLeft R a n)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
    fun a₁ a₂ n ↦ by simp [hmul_hsmulLeft]

/-- Left Hom-unitor `A ⊗_A N ≃ₗ[R] N` sending `a ⊗_A n ↦ a · n` with inverse
`n ↦ 1_A ⊗_A twistInv n`. -/
def lid (R A N : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup N] [Module R N] [HomModule R N] [HomLeftModule R A N] :
    BalancedTensor R A A N ≃ₗ[R] N :=
  LinearEquiv.ofLinearMap (lidFwd R A N)
    { toFun := fun n ↦ tmul R A (one (R := R) (A := A)) (twistInv (R := R) n)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    (LinearMap.ext fun n ↦ by
      change lidFwd R A N (tmul R A (one (R := R) (A := A)) (twistInv (R := R) n)) = n
      change hsmulLeft R (one (R := R) (A := A)) (twistInv (R := R) n) = n
      simp)
    (BalancedTensor.ext fun a n ↦ by
      change tmul R A (one (R := R) (A := A)) (twistInv (R := R) (hsmulLeft R a n)) = tmul R A a n
      rw [← twistInv_hsmulLeft, tmul_hsmulLeft]; simp)

section Lid

variable {R A N : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup N] [Module R N] [HomModule R N] [HomLeftModule R A N]

@[simp] theorem lid_tmul (a : A) (n : N) : lid R A N (tmul R A a n) = hsmulLeft R a n := by rfl

@[simp] theorem lid_symm_apply (n : N) :
    (lid R A N).symm n = tmul R A (one (R := R) (A := A)) (twistInv (R := R) n) := by rfl

/-- The left Hom-unitor `BalancedTensor.lid R A N` is a Hom-linear map. -/
theorem isHomMap_lid : IsHomMap (lid R A N).toLinearMap := by
  rw [isHomMap_def]; apply BalancedTensor.ext; intro a n; simp

/-- The inverse left Hom-unitor `(BalancedTensor.lid R A N).symm` is a Hom-linear map. -/
theorem isHomMap_lid_symm : IsHomMap (lid R A N).symm.toLinearMap :=
  (isHomMap_iff _).mpr fun n ↦ by simp

/-- The left Hom-unitor `BalancedTensor.lid R A N` is left `A`-Hom-linear. -/
theorem isHomLeftLinear_lid : IsHomLeftLinear R A (lid R A N).toLinearMap := by
  refine (isHomLeftLinear_iff _).mpr ⟨isHomMap_lid, fun b z ↦ ?_⟩
  induction z using BalancedTensor.induction_on with
  | tmul a n => simp [hsmulLeft_hsmulLeft]
  | add x y hx hy => rw [hsmulLeft_add, map_add, map_add, hsmulLeft_add, hx, hy]

/-- The inverse left Hom-unitor `(BalancedTensor.lid R A N).symm` is left `A`-Hom-linear. -/
theorem isHomLeftLinear_lid_symm : IsHomLeftLinear R A (lid R A N).symm.toLinearMap := by
  refine (isHomLeftLinear_iff _).mpr ⟨isHomMap_lid_symm, fun b n ↦ ?_⟩
  simp only [LinearEquiv.coe_toLinearMap, lid_symm_apply, hsmulLeft_tmul, ← twistInv_hsmulLeft]
  rw [tmul_hsmulLeft]; simp

end Lid

section LidBilinear

variable {R A C N : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup C] [Module R C] [MonoidalHomAlgebra R C]
  [AddCommGroup N] [Module R N] [HomModule R N] [HomBimodule R A C N]

/-- When `N` is an `(A, C)`-Hom-bimodule, `BalancedTensor.lid R A N` is `(A, C)`-Hom-bilinear. -/
theorem isHomBilinear_lid : IsHomBilinear R A C (lid R A N).toLinearMap := by
  refine (isHomBilinear_iff _).mpr ⟨isHomMap_lid, isHomLeftLinear_lid.map_hsmulLeft, fun z c ↦ ?_⟩
  induction z using BalancedTensor.induction_on with
  | tmul a n => simp [hsmulRight_hsmulLeft]
  | add x y hx hy => rw [add_hsmulRight, map_add, map_add, add_hsmulRight, hx, hy]

/-- When `N` is an `(A, C)`-Hom-bimodule, `(BalancedTensor.lid R A N).symm` is
`(A, C)`-Hom-bilinear. -/
theorem isHomBilinear_lid_symm : IsHomBilinear R A C (lid R A N).symm.toLinearMap :=
  (isHomBilinear_iff _).mpr ⟨isHomMap_lid_symm, isHomLeftLinear_lid_symm.map_hsmulLeft,
    fun n c ↦ by simp [← twistInv_hsmulRight]⟩

end LidBilinear

private def ridFwd (R A M : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M] :
    BalancedTensor R A M A →ₗ[R] M :=
  lift
    (LinearMap.mk₂ R (fun (m : M) (a : A) ↦ hsmulRight R m a)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
    fun m a₁ a₂ ↦ by simp [hsmulRight_hsmulRight]

/-- Right Hom-unitor `M ⊗_A A ≃ₗ[R] M` sending `m ⊗_A a ↦ m · a` with inverse
`m ↦ twistInv m ⊗_A 1_A`. -/
def rid (R A M : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M] :
    BalancedTensor R A M A ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap (ridFwd R A M)
    { toFun := fun m ↦ tmul R A (twistInv (R := R) m) (one (R := R) (A := A))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    (LinearMap.ext fun m ↦ by
      change hsmulRight R (twistInv (R := R) m) (one (R := R) (A := A)) = m
      simp)
    (BalancedTensor.ext fun m a ↦ by
      change tmul R A (twistInv (R := R) (hsmulRight R m a)) (one (R := R) (A := A)) = tmul R A m a
      rw [← twistInv_hsmulRight, tmul_hsmulRight]; simp)

section Rid

variable {R A M : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]

@[simp] theorem rid_tmul (m : M) (a : A) : rid R A M (tmul R A m a) = hsmulRight R m a := by rfl

@[simp] theorem rid_symm_apply (m : M) :
    (rid R A M).symm m = tmul R A (twistInv (R := R) m) (one (R := R) (A := A)) := by rfl

/-- The right Hom-unitor `BalancedTensor.rid R A M` is a Hom-linear map. -/
theorem isHomMap_rid : IsHomMap (rid R A M).toLinearMap := by
  rw [isHomMap_def]; apply BalancedTensor.ext; intro m a; simp

/-- The inverse right Hom-unitor `(BalancedTensor.rid R A M).symm` is a Hom-linear map. -/
theorem isHomMap_rid_symm : IsHomMap (rid R A M).symm.toLinearMap :=
  (isHomMap_iff _).mpr fun m ↦ by simp

/-- The right Hom-unitor `BalancedTensor.rid R A M` is right `A`-Hom-linear. -/
theorem isHomRightLinear_rid : IsHomRightLinear R A (rid R A M).toLinearMap := by
  refine (isHomRightLinear_iff _).mpr ⟨isHomMap_rid, fun z c ↦ ?_⟩
  induction z using BalancedTensor.induction_on with
  | tmul m a => simp [hsmulRight_hsmulRight]
  | add x y hx hy => rw [add_hsmulRight, map_add, map_add, add_hsmulRight, hx, hy]

/-- The inverse right Hom-unitor `(BalancedTensor.rid R A M).symm` is right `A`-Hom-linear. -/
theorem isHomRightLinear_rid_symm : IsHomRightLinear R A (rid R A M).symm.toLinearMap := by
  refine (isHomRightLinear_iff _).mpr ⟨isHomMap_rid_symm, fun m c ↦ ?_⟩
  simp only [LinearEquiv.coe_toLinearMap, rid_symm_apply, hsmulRight_tmul, ← twistInv_hsmulRight]
  rw [tmul_hsmulRight]; simp

end Rid

section RidBilinear

variable {R B A M : Type*} [CommRing R]
  [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R B A M]

/-- When `M` is a `(B, A)`-Hom-bimodule, `BalancedTensor.rid R A M` is `(B, A)`-Hom-bilinear. -/
theorem isHomBilinear_rid : IsHomBilinear R B A (rid R A M).toLinearMap := by
  refine (isHomBilinear_iff _).mpr ⟨isHomMap_rid, fun b z ↦ ?_,
    isHomRightLinear_rid.map_hsmulRight⟩
  induction z using BalancedTensor.induction_on with
  | tmul m a => simp [hsmulLeft_hsmulRight]
  | add x y hx hy => rw [hsmulLeft_add, map_add, map_add, hsmulLeft_add, hx, hy]

/-- When `M` is a `(B, A)`-Hom-bimodule, `(BalancedTensor.rid R A M).symm` is
`(B, A)`-Hom-bilinear. -/
theorem isHomBilinear_rid_symm : IsHomBilinear R B A (rid R A M).symm.toLinearMap :=
  (isHomBilinear_iff _).mpr ⟨isHomMap_rid_symm, fun b m ↦ by simp [← twistInv_hsmulLeft],
    isHomRightLinear_rid_symm.map_hsmulRight⟩

end RidBilinear

section AssocDefs

variable (R A B M N P : Type*) [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]
  [AddCommGroup N] [Module R N] [HomModule R N] [HomBimodule R A B N]
  [AddCommGroup P] [Module R P] [HomModule R P] [HomLeftModule R B P]

private def assocFwdInner :
    BalancedTensor R A M N →ₗ[R] P →ₗ[R] BalancedTensor R A M (BalancedTensor R B N P) :=
  lift
    (LinearMap.mk₂ R
      (fun (m : M) (n : N) ↦
        { toFun := fun (p : P) ↦
            tmul R A (twist (R := R) m) (tmul R B n (twistInv (R := R) p))
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp })
      (fun _ _ _ ↦ by ext p; simp) (fun _ _ _ ↦ by ext p; simp)
      (fun _ _ _ ↦ by ext p; simp) (fun _ _ _ ↦ by ext p; simp))
    fun m a n ↦ by
      ext p; simp only [LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← twist_hsmulRight, tmul_hsmulRight]; simp

private def assocFwd :
    BalancedTensor R B (BalancedTensor R A M N) P →ₗ[R]
      BalancedTensor R A M (BalancedTensor R B N P) :=
  lift (assocFwdInner R A B M N P) fun z b p ↦ by
    induction z using BalancedTensor.induction_on with
    | tmul m n =>
      simp only [assocFwdInner, hsmulRight_tmul, twist_tmul, lift_tmul, LinearMap.mk₂_apply,
        LinearMap.coe_mk, AddHom.coe_mk, ← twistInv_hsmulLeft]
      rw [tmul_hsmulLeft]; simp
    | add x y hx hy =>
      rw [add_hsmulRight, map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply,
        hx, hy]

private def assocBwdInner (m : M) :
    BalancedTensor R B N P →ₗ[R] BalancedTensor R B (BalancedTensor R A M N) P :=
  lift
    (LinearMap.mk₂ R
      (fun (n : N) (p : P) ↦ tmul R B (tmul R A (twistInv (R := R) m) n) (twist (R := R) p))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
    fun n b p ↦ by
      simp only [LinearMap.mk₂_apply]
      have h :
          tmul R A (twistInv (R := R) m) (hsmulRight R n b) =
            hsmulRight R
              (tmul R A (twistInv (R := R) (twistInv (R := R) m)) n) (twist (R := R) b) := by simp
      rw [h, tmul_hsmulRight, ← twist_hsmulLeft]; simp

private def assocBwd :
    BalancedTensor R A M (BalancedTensor R B N P) →ₗ[R]
      BalancedTensor R B (BalancedTensor R A M N) P :=
  lift
    { toFun := assocBwdInner R A B M N P
      map_add' := fun _ _ ↦ by apply BalancedTensor.ext; intro n p; simp [assocBwdInner]
      map_smul' := fun _ _ ↦ by apply BalancedTensor.ext; intro n p; simp [assocBwdInner] }
    fun m a w ↦ by
      induction w using BalancedTensor.induction_on with
      | tmul n p =>
        simp only [assocBwdInner, LinearMap.coe_mk, AddHom.coe_mk, hsmulLeft_tmul, twistInv_tmul,
          lift_tmul, LinearMap.mk₂_apply, ← twistInv_hsmulRight]
        rw [tmul_hsmulRight]; simp
      | add x y hx hy =>
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, hsmulLeft_add] at hx hy ⊢
        rw [hx, hy]

/-- Twisted balanced tensor associator `(M ⊗_A N) ⊗_B P ≃ₗ[R] M ⊗_A (N ⊗_B P)` sending
`(m ⊗_A n) ⊗_B p ↦ twist m ⊗_A (n ⊗_B twistInv p)` with inverse
`m ⊗_A (n ⊗_B p) ↦ (twistInv m ⊗_A n) ⊗_B twist p`. -/
def assoc :
    BalancedTensor R B (BalancedTensor R A M N) P ≃ₗ[R]
      BalancedTensor R A M (BalancedTensor R B N P) :=
  LinearEquiv.ofLinearMap (assocFwd R A B M N P) (assocBwd R A B M N P)
    (BalancedTensor.ext fun m w ↦ by
      induction w using BalancedTensor.induction_on with
      | tmul n p =>
        change assocFwd R A B M N P (assocBwd R A B M N P (tmul R A m (tmul R B n p))) =
          tmul R A m (tmul R B n p)
        simp [assocFwd, assocBwd, assocFwdInner, assocBwdInner]
      | add x y hx hy =>
        simp only [tmul_add, LinearMap.comp_apply, map_add, LinearMap.id_apply] at hx hy ⊢
        rw [hx, hy])
    (BalancedTensor.ext fun z p ↦ by
      induction z using BalancedTensor.induction_on with
      | tmul m n =>
        change assocBwd R A B M N P (assocFwd R A B M N P (tmul R B (tmul R A m n) p)) =
          tmul R B (tmul R A m n) p
        simp [assocFwd, assocBwd, assocFwdInner, assocBwdInner]
      | add x y hx hy =>
        simp only [add_tmul, LinearMap.comp_apply, map_add, LinearMap.id_apply] at hx hy ⊢
        rw [hx, hy])

end AssocDefs

section Assoc

variable {R A B M N P : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]
  [AddCommGroup N] [Module R N] [HomModule R N] [HomBimodule R A B N]
  [AddCommGroup P] [Module R P] [HomModule R P] [HomLeftModule R B P]

@[simp] theorem assoc_tmul (m : M) (n : N) (p : P) :
    assoc R A B M N P (tmul R B (tmul R A m n) p) =
      tmul R A (twist (R := R) m) (tmul R B n (twistInv (R := R) p)) := by rfl

@[simp] theorem assoc_symm_tmul (m : M) (n : N) (p : P) :
    (assoc R A B M N P).symm (tmul R A m (tmul R B n p)) =
      tmul R B (tmul R A (twistInv (R := R) m) n) (twist (R := R) p) := by rfl

/-- The balanced tensor associator `BalancedTensor.assoc R A B M N P` is a Hom-linear map. -/
theorem isHomMap_assoc : IsHomMap (assoc R A B M N P).toLinearMap := by
  rw [isHomMap_def]
  apply BalancedTensor.ext; intro z p
  induction z using BalancedTensor.induction_on with
  | tmul m n => simp
  | add x y hx hy =>
    simp only [add_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_add] at hx hy ⊢
    rw [hx, hy]

/-- The inverse balanced tensor associator `(BalancedTensor.assoc R A B M N P).symm` is a
Hom-linear map. -/
theorem isHomMap_assoc_symm : IsHomMap (assoc R A B M N P).symm.toLinearMap := by
  rw [isHomMap_def]
  apply BalancedTensor.ext; intro m w
  induction w using BalancedTensor.induction_on with
  | tmul n p => simp
  | add x y hx hy =>
    simp only [tmul_add, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_add] at hx hy ⊢
    rw [hx, hy]

end Assoc

section AssocLeftLinear

variable {R C A B M N P : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [MonoidalHomAlgebra R C]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R C A M]
  [AddCommGroup N] [Module R N] [HomModule R N] [HomBimodule R A B N]
  [AddCommGroup P] [Module R P] [HomModule R P] [HomLeftModule R B P]

/-- When `M` is a `(C, A)`-Hom-bimodule, `BalancedTensor.assoc R A B M N P` is left
`C`-Hom-linear. -/
theorem isHomLeftLinear_assoc : IsHomLeftLinear R C (assoc R A B M N P).toLinearMap := by
  refine (isHomLeftLinear_iff _).mpr ⟨isHomMap_assoc, fun c w ↦ ?_⟩
  induction w using BalancedTensor.induction_on with
  | tmul z p =>
    induction z using BalancedTensor.induction_on with
    | tmul m n => simp [← twist_hsmulLeft]
    | add x y hx hy => rw [add_tmul, hsmulLeft_add, map_add, map_add, hsmulLeft_add, hx, hy]
  | add x y hx hy => rw [hsmulLeft_add, map_add, map_add, hsmulLeft_add, hx, hy]

/-- When `M` is a `(C, A)`-Hom-bimodule, `(BalancedTensor.assoc R A B M N P).symm` is left
`C`-Hom-linear. -/
theorem isHomLeftLinear_assoc_symm :
    IsHomLeftLinear R C (assoc R A B M N P).symm.toLinearMap := by
  refine (isHomLeftLinear_iff _).mpr ⟨isHomMap_assoc_symm, fun c u ↦ ?_⟩
  induction u using BalancedTensor.induction_on with
  | tmul m w =>
    induction w using BalancedTensor.induction_on with
    | tmul n p => simp [← twistInv_hsmulLeft]
    | add x y hx hy => rw [tmul_add, hsmulLeft_add, map_add, map_add, hsmulLeft_add, hx, hy]
  | add x y hx hy => rw [hsmulLeft_add, map_add, map_add, hsmulLeft_add, hx, hy]

end AssocLeftLinear

section AssocRightLinear

variable {R A B D M N P : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]
  [AddCommGroup D] [Module R D] [MonoidalHomAlgebra R D]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]
  [AddCommGroup N] [Module R N] [HomModule R N] [HomBimodule R A B N]
  [AddCommGroup P] [Module R P] [HomModule R P] [HomBimodule R B D P]

/-- When `P` is a `(B, D)`-Hom-bimodule, `BalancedTensor.assoc R A B M N P` is right
`D`-Hom-linear. -/
theorem isHomRightLinear_assoc : IsHomRightLinear R D (assoc R A B M N P).toLinearMap := by
  refine (isHomRightLinear_iff _).mpr ⟨isHomMap_assoc, fun w d ↦ ?_⟩
  induction w using BalancedTensor.induction_on with
  | tmul z p =>
    induction z using BalancedTensor.induction_on with
    | tmul m n => simp [← twistInv_hsmulRight]
    | add x y hx hy => rw [add_tmul, add_hsmulRight, map_add, map_add, add_hsmulRight, hx, hy]
  | add x y hx hy => rw [add_hsmulRight, map_add, map_add, add_hsmulRight, hx, hy]

/-- When `P` is a `(B, D)`-Hom-bimodule, `(BalancedTensor.assoc R A B M N P).symm` is right
`D`-Hom-linear. -/
theorem isHomRightLinear_assoc_symm :
    IsHomRightLinear R D (assoc R A B M N P).symm.toLinearMap := by
  refine (isHomRightLinear_iff _).mpr ⟨isHomMap_assoc_symm, fun u d ↦ ?_⟩
  induction u using BalancedTensor.induction_on with
  | tmul m w =>
    induction w using BalancedTensor.induction_on with
    | tmul n p => simp [← twist_hsmulRight]
    | add x y hx hy => rw [tmul_add, add_hsmulRight, map_add, map_add, add_hsmulRight, hx, hy]
  | add x y hx hy => rw [add_hsmulRight, map_add, map_add, add_hsmulRight, hx, hy]

end AssocRightLinear

section AssocBilinear

variable {R C A B D M N P : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [MonoidalHomAlgebra R C]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]
  [AddCommGroup D] [Module R D] [MonoidalHomAlgebra R D]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R C A M]
  [AddCommGroup N] [Module R N] [HomModule R N] [HomBimodule R A B N]
  [AddCommGroup P] [Module R P] [HomModule R P] [HomBimodule R B D P]

/-- When `M` is a `(C, A)`-Hom-bimodule and `P` is a `(B, D)`-Hom-bimodule,
`BalancedTensor.assoc R A B M N P` is `(C, D)`-Hom-bilinear. -/
theorem isHomBilinear_assoc : IsHomBilinear R C D (assoc R A B M N P).toLinearMap :=
  (isHomBilinear_iff_left_and_right _).mpr ⟨isHomLeftLinear_assoc, isHomRightLinear_assoc⟩

/-- When `M` is a `(C, A)`-Hom-bimodule and `P` is a `(B, D)`-Hom-bimodule,
`(BalancedTensor.assoc R A B M N P).symm` is `(C, D)`-Hom-bilinear. -/
theorem isHomBilinear_assoc_symm : IsHomBilinear R C D (assoc R A B M N P).symm.toLinearMap :=
  (isHomBilinear_iff_left_and_right _).mpr ⟨isHomLeftLinear_assoc_symm, isHomRightLinear_assoc_symm⟩

end AssocBilinear

end BalancedTensor

end MonoidalHom
