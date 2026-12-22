module

public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Associator
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit
public import TauCeti.RingTheory.Derivation.Bimodule

/-!
# Bimodule Maps, Surjective First-Order Calculi, and Bimodule Connections

Over a commutative ring `k` and an associative unital `k`-algebra `A` (without commutativity or
flatness hypotheses), this module defines `A`-bimodule linear maps (`BimoduleLinearMap`),
surjective first-order calculi (`BimoduleDerivation.IsSurjective`), left and bimodule connections
(`LeftConnection`, `BimoduleConnection`), their tensor products (`LeftConnection.tensor`,
`BimoduleConnection.tensor`), the canonical regular connection `BimoduleConnection.regular`, and
`[Nontrivial]` witnesses on `Polynomial k`.

## Main declarations

- `TauCeti.BimoduleLinearMap`, `TauCeti.centralSubmodule`, `TauCeti.BimoduleLinearMap.centralEquiv`
- `TauCeti.BimoduleDerivation.IsSurjective` (`mem_span`, `induction_on`, `ext_leftLinear`,
  `ext_bimodule`, `ext_balancedTensor_right`)
- `TauCeti.IsLeftConnection`, `TauCeti.LeftConnection`, `TauCeti.IsBimoduleConnection`,
  `TauCeti.BimoduleConnection`, `TauCeti.BimoduleConnection.braiding_unique`
- `TauCeti.LeftConnection.tensor`, `TauCeti.BimoduleConnection.tensor`,
  `TauCeti.BimoduleConnection.bijective_tensor_braiding`, `TauCeti.BimoduleConnection.regular`
- `TauCeti.polynomialDerivativeBimoduleDerivation` and `[Nontrivial]` witnesses
-/

public section
namespace TauCeti
open MulOpposite BalancedTensorProduct
universe u v w w'

/-! ### Bimodule linear maps -/
/-- A `k`-linear homomorphism of `A`-bimodules intertwining both left and right `A`-actions. -/
structure BimoduleLinearMap (k : Type u) (A : Type v) (M : Type w) (N : Type w')
    [CommSemiring k] [Semiring A] [AddCommMonoid M] [AddCommMonoid N]
    [Module k M] [Module k N] [Module A M] [Module A N]
    [Module Aᵐᵒᵖ M] [Module Aᵐᵒᵖ N] extends M →ₗ[k] N where
  /-- Compatibility with the left `A`-action. -/
  protected map_smul_left' (a : A) (m : M) : toLinearMap (a • m) = a • toLinearMap m
  /-- Compatibility with the right `A`-action. -/
  protected map_smul_right' (a : A) (m : M) : toLinearMap (op a • m) = op a • toLinearMap m

namespace BimoduleLinearMap
section Basic

variable {k : Type u} {A : Type v} {M : Type w} {N : Type w'}
  [CommSemiring k] [Semiring A] [AddCommMonoid M] [AddCommMonoid N]
  [Module k M] [Module k N] [Module A M] [Module A N]
  [Module Aᵐᵒᵖ M] [Module Aᵐᵒᵖ N]

instance instFunLike : FunLike (BimoduleLinearMap k A M N) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext fun m ↦ congrFun h m

instance instLinearMapClass : LinearMapClass (BimoduleLinearMap k A M N) k M N where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

instance instCoeLinearMap : CoeOut (BimoduleLinearMap k A M N) (M →ₗ[k] N) := ⟨(·.toLinearMap)⟩

@[simp] theorem coe_toLinearMap (f : BimoduleLinearMap k A M N) : ⇑f.toLinearMap = f := by rfl

/-- Two bimodule linear maps are equal if they agree on all elements. -/
@[ext] theorem ext {f g : BimoduleLinearMap k A M N} (h : ∀ m, f m = g m) : f = g :=
  DFunLike.ext f g h

@[simp] theorem map_smul_left (f : BimoduleLinearMap k A M N) (a : A) (m : M) :
    f (a • m) = a • f m := f.map_smul_left' a m

@[simp] theorem map_smul_right (f : BimoduleLinearMap k A M N) (a : A) (m : M) :
    f (op a • m) = op a • f m := f.map_smul_right' a m

/-- The underlying left `A`-linear map of a bimodule linear map. -/
def toLeftLinearMap (f : BimoduleLinearMap k A M N) : M →ₗ[A] N :=
  { toFun := f, map_add' := map_add f, map_smul' := fun a m ↦ f.map_smul_left a m }

@[simp] theorem toLeftLinearMap_apply (f : BimoduleLinearMap k A M N) (m : M) :
    f.toLeftLinearMap m = f m := by rfl

/-- The underlying right `A`-linear map (as an `Aᵐᵒᵖ`-linear map) of a bimodule linear map. -/
def toRightLinearMap (f : BimoduleLinearMap k A M N) : M →ₗ[Aᵐᵒᵖ] N :=
  { toFun := f, map_add' := map_add f,
    map_smul' := fun a m ↦ by
      simp only [RingHom.id_apply]; simpa only [op_unop] using f.map_smul_right a.unop m }

@[simp] theorem toRightLinearMap_apply (f : BimoduleLinearMap k A M N) (m : M) :
    f.toRightLinearMap m = f m := by rfl

/-- The identity bimodule linear map on `M`. -/
def id : BimoduleLinearMap k A M M := ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp] theorem id_apply (m : M) : (id : BimoduleLinearMap k A M M) m = m := by rfl

/-- Composition of two bimodule linear maps. -/
def comp {P : Type*} [AddCommMonoid P] [Module k P] [Module A P] [Module Aᵐᵒᵖ P]
    (g : BimoduleLinearMap k A N P) (f : BimoduleLinearMap k A M N) :
    BimoduleLinearMap k A M P :=
  ⟨g.toLinearMap.comp f.toLinearMap, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

@[simp] theorem comp_apply {P : Type*} [AddCommMonoid P] [Module k P] [Module A P] [Module Aᵐᵒᵖ P]
    (g : BimoduleLinearMap k A N P) (f : BimoduleLinearMap k A M N) (m : M) :
    (g.comp f) m = g (f m) := by rfl

instance instZero : Zero (BimoduleLinearMap k A M N) :=
  ⟨⟨0, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩

@[simp] theorem zero_apply (m : M) : (0 : BimoduleLinearMap k A M N) m = 0 := by rfl

instance instAdd : Add (BimoduleLinearMap k A M N) :=
  ⟨fun f g ↦ ⟨f.toLinearMap + g.toLinearMap, fun _ _ ↦ by simp [smul_add],
    fun _ _ ↦ by simp [smul_add]⟩⟩

@[simp] theorem add_apply (f g : BimoduleLinearMap k A M N) (m : M) :
    (f + g) m = f m + g m := by rfl

instance instSMul [SMulCommClass k A N] [SMulCommClass k Aᵐᵒᵖ N] :
    SMul k (BimoduleLinearMap k A M N) :=
  ⟨fun r f ↦ ⟨r • f.toLinearMap, fun _ _ ↦ by simp [smul_comm], fun _ _ ↦ by simp [smul_comm]⟩⟩

@[simp] theorem smul_apply [SMulCommClass k A N] [SMulCommClass k Aᵐᵒᵖ N]
    (r : k) (f : BimoduleLinearMap k A M N) (m : M) : (r • f) m = r • f m := by rfl

end Basic

section Group

variable {k : Type u} {A : Type v} {M : Type w} {N : Type w'}
  [CommSemiring k] [Semiring A] [AddCommMonoid M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module A N]
  [Module Aᵐᵒᵖ M] [Module Aᵐᵒᵖ N]

instance instNeg : Neg (BimoduleLinearMap k A M N) :=
  ⟨fun f ↦ ⟨-f.toLinearMap, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩

@[simp] theorem neg_apply (f : BimoduleLinearMap k A M N) (m : M) : (-f) m = -f m := by rfl

instance instSub : Sub (BimoduleLinearMap k A M N) :=
  ⟨fun f g ↦ ⟨f.toLinearMap - g.toLinearMap, fun _ _ ↦ by simp [smul_sub],
    fun _ _ ↦ by simp [smul_sub]⟩⟩

@[simp] theorem sub_apply (f g : BimoduleLinearMap k A M N) (m : M) :
    (f - g) m = f m - g m := by rfl

instance instAddCommGroup : AddCommGroup (BimoduleLinearMap k A M N) where
  add_assoc f g h := ext fun m ↦ add_assoc (f m) (g m) (h m)
  zero_add f := ext fun m ↦ zero_add (f m)
  add_zero f := ext fun m ↦ add_zero (f m)
  add_comm f g := ext fun m ↦ add_comm (f m) (g m)
  neg_add_cancel f := ext fun m ↦ neg_add_cancel (f m)
  sub_eq_add_neg f g := ext fun m ↦ sub_eq_add_neg (f m) (g m)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule [SMulCommClass k A N] [SMulCommClass k Aᵐᵒᵖ N] :
    Module k (BimoduleLinearMap k A M N) where
  one_smul f := ext fun m ↦ one_smul k (f m)
  mul_smul r s f := ext fun m ↦ mul_smul r s (f m)
  smul_zero r := ext fun _ ↦ smul_zero r
  smul_add r f g := ext fun m ↦ smul_add r (f m) (g m)
  add_smul r s f := ext fun m ↦ add_smul r s (f m)
  zero_smul f := ext fun m ↦ zero_smul k (f m)

end Group

end BimoduleLinearMap

section Central

variable (k : Type u) (A : Type v) (M : Type w)
  [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]

/-- The `k`-submodule of central elements `m : M` satisfying `a • m = op a • m` for all `a : A`. -/
def centralSubmodule : Submodule k M where
  carrier := {m : M | ∀ a : A, a • m = op a • m}
  zero_mem' a := by simp
  add_mem' hm hn a := by simp [smul_add, hm a, hn a]
  smul_mem' r m hm a := by
    have hL : a • (r • m) = r • (a • m) := by
      rw [← IsScalarTower.algebraMap_smul A r m, ← smul_assoc, smul_eq_mul, ← Algebra.commutes,
        ← smul_eq_mul, smul_assoc, IsScalarTower.algebraMap_smul]
    have hR : op a • (r • m) = r • (op a • m) := by
      rw [← IsScalarTower.algebraMap_smul Aᵐᵒᵖ r m, ← smul_assoc, smul_eq_mul,
        MulOpposite.algebraMap_apply, ← op_mul, Algebra.commutes, op_mul, ← smul_eq_mul,
        smul_assoc, ← MulOpposite.algebraMap_apply, IsScalarTower.algebraMap_smul]
    rw [hL, hR, hm a]

@[simp] theorem mem_centralSubmodule_iff {m : M} :
    m ∈ centralSubmodule k A M ↔ ∀ a : A, a • m = op a • m := by rfl

/-- Evaluation at `1 : A` identifies `A`-bimodule maps `A → M` with `centralSubmodule k A M`. -/
def BimoduleLinearMap.centralEquiv
    [SMulCommClass A Aᵐᵒᵖ M] [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M] :
    BimoduleLinearMap k A A M ≃ₗ[k] centralSubmodule k A M where
  toFun f := ⟨f 1, fun a ↦ by
    have h1 := f.map_smul_left a 1; have h2 := f.map_smul_right a 1
    have heq : a • (1 : A) = op a • (1 : A) := by simp [MulOpposite.smul_eq_mul_unop]
    rw [← h1, ← h2, heq]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m :=
    { toLinearMap := { toFun := fun a ↦ a • (m : M), map_add' := fun a b ↦ add_smul a b (m : M),
                       map_smul' := fun r a ↦ by simp [smul_assoc] }
      map_smul_left' := fun a b ↦ by simp [mul_smul]
      map_smul_right' := fun a b ↦ by
        change (b * a) • (m : M) = op a • (b • (m : M)); rw [mul_smul, m.property a, smul_comm] }
  left_inv f := by ext a; change a • f 1 = f a; simpa using (f.map_smul_left a 1).symm
  right_inv m := by ext; change (1 : A) • (m : M) = m; simp

@[simp] theorem BimoduleLinearMap.centralEquiv_apply
    [SMulCommClass A Aᵐᵒᵖ M] [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
    (f : BimoduleLinearMap k A A M) : ((BimoduleLinearMap.centralEquiv k A M f) : M) = f 1 := by rfl

@[simp] theorem BimoduleLinearMap.centralEquiv_symm_apply
    [SMulCommClass A Aᵐᵒᵖ M] [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
    (m : centralSubmodule k A M) (a : A) :
    (BimoduleLinearMap.centralEquiv k A M).symm m a = a • (m : M) := by rfl

end Central

/-! ### Surjective first-order differential calculi -/

namespace BimoduleDerivation

section Surjective

variable {k : Type u} {A : Type v} {Ω : Type w}
  [CommSemiring k] [Semiring A] [Algebra k A]
  [AddCommMonoid Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]

/-- Surjectivity of a differential calculus: `Ω` is spanned over `A` by `Set.range d`. -/
def IsSurjective (d : BimoduleDerivation k A Ω) : Prop := Submodule.span A (Set.range d) = ⊤

theorem isSurjective_def (d : BimoduleDerivation k A Ω) :
    d.IsSurjective ↔ Submodule.span A (Set.range d) = ⊤ := by rfl

theorem isSurjective_iff (d : BimoduleDerivation k A Ω) :
    d.IsSurjective ↔ ∀ ω : Ω, ω ∈ Submodule.span A (Set.range d) := Submodule.eq_top_iff'

/-- In a surjective differential calculus, every 1-form lies in `Submodule.span A (Set.range d)`. -/
theorem IsSurjective.mem_span {d : BimoduleDerivation k A Ω} (hd : d.IsSurjective) (ω : Ω) :
    ω ∈ Submodule.span A (Set.range d) := (isSurjective_iff d).mp hd ω

/-- Induction principle for elements of a surjective differential calculus `Ω = A • d(A)`. -/
@[elab_as_elim]
theorem IsSurjective.induction_on {d : BimoduleDerivation k A Ω} (hd : d.IsSurjective)
    {P : Ω → Prop} (ω : Ω) (h0 : P 0) (hd_mem : ∀ a : A, P (d a))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (a : A) x, P x → P (a • x)) : P ω := by
  refine Submodule.span_induction ?_ h0 (fun x y _ _ hx hy ↦ hadd x y hx hy)
    (fun a x _ hx ↦ hsmul a x hx) (hd.mem_span ω)
  rintro _ ⟨a, rfl⟩; exact hd_mem a

/-- Two left `A`-linear maps out of a surjective calculus agree if they agree on `Set.range d`. -/
theorem IsSurjective.ext_leftLinear {d : BimoduleDerivation k A Ω} (hd : d.IsSurjective)
    {M : Type*} [AddCommMonoid M] [Module A M] {f g : Ω →ₗ[A] M}
    (h : ∀ a : A, f (d a) = g (d a)) : f = g := by
  ext ω
  induction ω using hd.induction_on with
  | h0 => simp
  | hd_mem a => exact h a
  | hadd x y hx hy => simp [hx, hy]
  | hsmul a x hx => simp [hx]

/-- Two `A`-bimodule maps out of a surjective calculus agree if they agree on `Set.range d`. -/
theorem IsSurjective.ext_bimodule {d : BimoduleDerivation k A Ω} (hd : d.IsSurjective)
    {M : Type*} [AddCommMonoid M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    {f g : BimoduleLinearMap k A Ω M} (h : ∀ a : A, f (d a) = g (d a)) : f = g := by
  ext ω
  exact LinearMap.congr_fun
    (hd.ext_leftLinear (f := f.toLeftLinearMap) (g := g.toLeftLinearMap) h) ω

end Surjective

section BalancedExt
variable {k : Type u} {A : Type v} {Ω : Type w} {V P : Type*}
  [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [AddCommGroup V] [Module k V] [Module Aᵐᵒᵖ V] [AddCommGroup P] [Module k P]

/-- Two `k`-linear maps out of `V ⊗_A Ω` for a surjective calculus agree if they agree on
`v ⊗_A d a`. -/
theorem IsSurjective.ext_balancedTensor_right {d : BimoduleDerivation k A Ω} (hd : d.IsSurjective)
    {f g : BalancedTensorProduct k A V Ω →ₗ[k] P}
    (h : ∀ (v : V) (a : A), f (tmul k A v (d a)) = g (tmul k A v (d a))) : f = g := by
  apply hom_ext; intro v ω; revert v
  induction ω using hd.induction_on with
  | h0 => intro v; simp
  | hd_mem a => intro v; exact h v a
  | hadd x y hx hy => intro v; simp only [tmul_add, map_add, hx v, hy v]
  | hsmul a x hx => intro v; rw [← balance k A a v x]; exact hx (op a • v)
end BalancedExt
end BimoduleDerivation

/-! ### Left connections -/
section LeftConnection
variable {k : Type u} {A : Type v} {Ω : Type w}
  [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [SMulCommClass A k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]

/-- Predicate asserting that `nabla : E → Ω ⊗_A E` satisfies the left Leibniz rule
`nabla (a • e) = d a ⊗_A e + a • nabla e`. -/
def IsLeftConnection {E : Type w'} [AddCommGroup E] [Module k E] [Module A E]
    (d : BimoduleDerivation k A Ω) (nabla : E →ₗ[k] BalancedTensorProduct k A Ω E) : Prop :=
  ∀ (a : A) (e : E),
    nabla (a • e) = tmul k A (d a) e +
      (let _ := leftModule (k := k) (A := A) (M := Ω) (N := E) A; a • nabla e)

theorem isLeftConnection_def {E : Type w'} [AddCommGroup E] [Module k E] [Module A E]
    (d : BimoduleDerivation k A Ω) (nabla : E →ₗ[k] BalancedTensorProduct k A Ω E) :
    IsLeftConnection d nabla ↔
      ∀ (a : A) (e : E),
        nabla (a • e) = tmul k A (d a) e +
          (let _ := leftModule (k := k) (A := A) (M := Ω) (N := E) A; a • nabla e) := by rfl

/-- A left connection on a left `A`-module `E` with respect to `d : BimoduleDerivation k A Ω`. -/
structure LeftConnection (d : BimoduleDerivation k A Ω) (E : Type w')
    [AddCommGroup E] [Module k E] [Module A E]
    extends E →ₗ[k] BalancedTensorProduct k A Ω E where
  /-- The left Leibniz rule `nabla (a • e) = d a ⊗_A e + a • nabla e`. -/
  protected leibniz_left' (a : A) (e : E) :
    toLinearMap (a • e) = tmul k A (d a) e +
      (let _ := leftModule (k := k) (A := A) (M := Ω) (N := E) A; a • toLinearMap e)

namespace LeftConnection
variable {E : Type w'} [AddCommGroup E] [Module k E] [Module A E]
  {d : BimoduleDerivation k A Ω}

instance instFunLike : FunLike (LeftConnection d E) E (BalancedTensorProduct k A Ω E) where
  coe nabla := nabla.toLinearMap
  coe_injective nabla₁ nabla₂ h := by
    cases nabla₁; cases nabla₂; congr; exact LinearMap.ext fun e ↦ congrFun h e

instance instLinearMapClass :
    LinearMapClass (LeftConnection d E) k E (BalancedTensorProduct k A Ω E) where
  map_add nabla := nabla.toLinearMap.map_add
  map_smulₛₗ nabla := nabla.toLinearMap.map_smul

instance instCoeLinearMap :
    CoeOut (LeftConnection d E) (E →ₗ[k] BalancedTensorProduct k A Ω E) := ⟨(·.toLinearMap)⟩

@[simp] theorem coe_toLinearMap (nabla : LeftConnection d E) : ⇑nabla.toLinearMap = nabla := by rfl

/-- Two left connections are equal if they agree on all elements. -/
@[ext] theorem ext {nabla₁ nabla₂ : LeftConnection d E} (h : ∀ e, nabla₁ e = nabla₂ e) :
    nabla₁ = nabla₂ := DFunLike.ext nabla₁ nabla₂ h

/-- The left Leibniz rule for a bundled left connection. -/
theorem leibniz_left (nabla : LeftConnection d E) (a : A) (e : E) :
    nabla (a • e) = tmul k A (d a) e +
      (let _ := leftModule (k := k) (A := A) (M := Ω) (N := E) A; a • nabla e) :=
  nabla.leibniz_left' a e

/-- The underlying `k`-linear map of a `LeftConnection` satisfies `IsLeftConnection`. -/
theorem isLeftConnection (nabla : LeftConnection d E) : IsLeftConnection d nabla.toLinearMap :=
  nabla.leibniz_left'

/-- Bundle a `k`-linear map satisfying `IsLeftConnection` as a `LeftConnection`. -/
def ofIsLeftConnection (nabla : E →ₗ[k] BalancedTensorProduct k A Ω E)
    (h : IsLeftConnection d nabla) : LeftConnection d E := ⟨nabla, h⟩

@[simp] theorem ofIsLeftConnection_apply (nabla : E →ₗ[k] BalancedTensorProduct k A Ω E)
    (h : IsLeftConnection d nabla) (e : E) : ofIsLeftConnection nabla h e = nabla e := by rfl

end LeftConnection

end LeftConnection

/-! ### Bimodule connections -/

section BimoduleConnection

variable {k : Type u} {A : Type v} {Ω : Type w}
  [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [SMulCommClass A k Ω] [SMulCommClass Aᵐᵒᵖ k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]

/-- Predicate asserting that `(nabla, σ)` is a bimodule connection on an `A`-bimodule `V`:
`nabla` is a left connection, `σ : V ⊗_A Ω → Ω ⊗_A V` is an `A`-bimodule map, and the right
Leibniz rule `nabla (op a • v) = σ (v ⊗_A d a) + op a • nabla v` holds. -/
structure IsBimoduleConnection {V : Type w'} [AddCommGroup V] [Module k V] [Module A V]
    [Module Aᵐᵒᵖ V] [SMulCommClass A k V] [SMulCommClass Aᵐᵒᵖ k V] [SMulCommClass A Aᵐᵒᵖ V]
    (d : BimoduleDerivation k A Ω) (nabla : V →ₗ[k] BalancedTensorProduct k A Ω V)
    (σ : BalancedTensorProduct k A V Ω →ₗ[k] BalancedTensorProduct k A Ω V) : Prop where
  /-- The map `nabla` satisfies the left Leibniz rule. -/
  isLeftConnection : IsLeftConnection d nabla
  /-- The braiding `σ` is left `A`-linear. -/
  braiding_smul_left (a : A) (x : BalancedTensorProduct k A V Ω) :
    let _ := leftModule (k := k) (A := A) (M := V) (N := Ω) A
    let _ := leftModule (k := k) (A := A) (M := Ω) (N := V) A
    σ (a • x) = a • σ x
  /-- The braiding `σ` is right `A`-linear. -/
  braiding_smul_right (a : A) (x : BalancedTensorProduct k A V Ω) :
    let _ := rightModule (k := k) (A := A) (M := V) (N := Ω) Aᵐᵒᵖ
    let _ := rightModule (k := k) (A := A) (M := Ω) (N := V) Aᵐᵒᵖ
    σ (op a • x) = op a • σ x
  /-- The right Leibniz rule `nabla (op a • v) = σ (v ⊗_A d a) + op a • nabla v`. -/
  leibniz_right (a : A) (v : V) :
    nabla (op a • v) = σ (tmul k A v (d a)) +
      (let _ := rightModule (k := k) (A := A) (M := Ω) (N := V) Aᵐᵒᵖ; op a • nabla v)

/-- A bimodule connection on an `A`-bimodule `V` with respect to `d : BimoduleDerivation k A Ω`,
consisting of a left connection and a generalized braiding `braiding : V ⊗_A Ω → Ω ⊗_A V`. -/
structure BimoduleConnection (d : BimoduleDerivation k A Ω) (V : Type w')
    [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
    [SMulCommClass A k V] [SMulCommClass Aᵐᵒᵖ k V] [SMulCommClass A Aᵐᵒᵖ V]
    extends LeftConnection d V where
  /-- The generalized braiding `σ : V ⊗_A Ω → Ω ⊗_A V`. -/
  braiding : BalancedTensorProduct k A V Ω →ₗ[k] BalancedTensorProduct k A Ω V
  /-- The braiding is left `A`-linear. -/
  protected braiding_smul_left' (a : A) (x : BalancedTensorProduct k A V Ω) :
    let _ := leftModule (k := k) (A := A) (M := V) (N := Ω) A
    let _ := leftModule (k := k) (A := A) (M := Ω) (N := V) A
    braiding (a • x) = a • braiding x
  /-- The braiding is right `A`-linear. -/
  protected braiding_smul_right' (a : A) (x : BalancedTensorProduct k A V Ω) :
    let _ := rightModule (k := k) (A := A) (M := V) (N := Ω) Aᵐᵒᵖ
    let _ := rightModule (k := k) (A := A) (M := Ω) (N := V) Aᵐᵒᵖ
    braiding (op a • x) = op a • braiding x
  /-- The right Leibniz rule `nabla (op a • v) = braiding (v ⊗_A d a) + op a • nabla v`. -/
  protected leibniz_right' (a : A) (v : V) :
    toLeftConnection (op a • v) = braiding (tmul k A v (d a)) +
      (let _ := rightModule (k := k) (A := A) (M := Ω) (N := V) Aᵐᵒᵖ; op a • toLeftConnection v)

namespace BimoduleConnection

variable {V : Type w'} [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [SMulCommClass A k V] [SMulCommClass Aᵐᵒᵖ k V] [SMulCommClass A Aᵐᵒᵖ V]
  {d : BimoduleDerivation k A Ω}

instance instCoeFun :
    CoeFun (BimoduleConnection d V) (fun _ ↦ V → BalancedTensorProduct k A Ω V) :=
  ⟨fun nabla v ↦ nabla.toLeftConnection v⟩

instance instCoeLeftConnection : CoeOut (BimoduleConnection d V) (LeftConnection d V) :=
  ⟨(·.toLeftConnection)⟩

/-- Coercing `nabla.toLeftConnection` to a function agrees with coercing `nabla`. -/
theorem coe_toLeftConnection (nabla : BimoduleConnection d V) :
    ⇑nabla.toLeftConnection = nabla := by rfl

/-- Coercing `nabla.toLinearMap` to a function agrees with coercing `nabla`. -/
theorem coe_toLinearMap (nabla : BimoduleConnection d V) :
    ⇑nabla.toLinearMap = nabla := by rfl

@[simp] theorem map_add (nabla : BimoduleConnection d V) (v w : V) :
    nabla (v + w) = nabla v + nabla w := nabla.toLinearMap.map_add v w

@[simp] theorem map_zero (nabla : BimoduleConnection d V) : nabla 0 = 0 :=
  nabla.toLinearMap.map_zero

/-- A bimodule connection is `k`-homogeneous. -/
theorem map_smul (nabla : BimoduleConnection d V) (r : k) (v : V) :
    nabla (r • v) = r • nabla v := nabla.toLinearMap.map_smul r v

/-- Two bimodule connections are equal when their left connections and braidings agree. -/
@[ext] theorem ext {nabla₁ nabla₂ : BimoduleConnection d V}
    (h_conn : nabla₁.toLeftConnection = nabla₂.toLeftConnection)
    (h_braid : nabla₁.braiding = nabla₂.braiding) : nabla₁ = nabla₂ := by
  cases nabla₁; cases nabla₂; cases h_conn; cases h_braid; rfl

@[simp] theorem braiding_smul_left (nabla : BimoduleConnection d V) (a : A)
    (x : BalancedTensorProduct k A V Ω) :
    let _ := leftModule (k := k) (A := A) (M := V) (N := Ω) A
    let _ := leftModule (k := k) (A := A) (M := Ω) (N := V) A
    nabla.braiding (a • x) = a • nabla.braiding x := nabla.braiding_smul_left' a x

@[simp] theorem braiding_smul_right (nabla : BimoduleConnection d V) (a : A)
    (x : BalancedTensorProduct k A V Ω) :
    let _ := rightModule (k := k) (A := A) (M := V) (N := Ω) Aᵐᵒᵖ
    let _ := rightModule (k := k) (A := A) (M := Ω) (N := V) Aᵐᵒᵖ
    nabla.braiding (op a • x) = op a • nabla.braiding x := nabla.braiding_smul_right' a x

@[simp] theorem leibniz_right (nabla : BimoduleConnection d V) (a : A) (v : V) :
    nabla (op a • v) = nabla.braiding (tmul k A v (d a)) +
      (let _ := rightModule (k := k) (A := A) (M := Ω) (N := V) Aᵐᵒᵖ; op a • nabla v) :=
  nabla.leibniz_right' a v

/-- The underlying linear map and braiding of a `BimoduleConnection` satisfy
`IsBimoduleConnection`. -/
theorem isBimoduleConnection (nabla : BimoduleConnection d V) :
    IsBimoduleConnection d nabla.toLinearMap nabla.braiding :=
  ⟨nabla.toLeftConnection.isLeftConnection, nabla.braiding_smul_left',
    nabla.braiding_smul_right', nabla.leibniz_right'⟩

/-- For a surjective differential calculus `d`, the braiding of a bimodule connection is uniquely
determined by its underlying linear map. -/
theorem braiding_unique (hd : d.IsSurjective) {nabla₁ nabla₂ : BimoduleConnection d V}
    (h : nabla₁.toLinearMap = nabla₂.toLinearMap) : nabla₁.braiding = nabla₂.braiding := by
  apply hd.ext_balancedTensor_right; intro v a
  let _ := rightModule (k := k) (A := A) (M := Ω) (N := V) Aᵐᵒᵖ
  have h1 := nabla₁.leibniz_right a v; have h2 := nabla₂.leibniz_right a v
  have hv : nabla₁ v = nabla₂ v := LinearMap.congr_fun h v
  have hav : nabla₁ (op a • v) = nabla₂ (op a • v) := LinearMap.congr_fun h (op a • v)
  rw [hav, hv] at h1; exact add_right_cancel (h1.symm.trans h2)

/-- For a surjective differential calculus `d`, two bimodule connections with the same underlying
map are equal. -/
theorem ext_of_isSurjective (hd : d.IsSurjective) {nabla₁ nabla₂ : BimoduleConnection d V}
    (h : ∀ v, nabla₁ v = nabla₂ v) : nabla₁ = nabla₂ :=
  ext (LeftConnection.ext h) (braiding_unique hd (LinearMap.ext h))

end BimoduleConnection

end BimoduleConnection

/-! ### Tensor product connections -/

section TensorConnection

attribute [local instance 100]
  leftModule rightModule leftSMulCommClass rightSMulCommClass outerSMulCommClass

variable {k : Type u} {A : Type v} {Ω : Type w} {V : Type*}
  [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [SMulCommClass A k Ω] [SMulCommClass Aᵐᵒᵖ k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]
  [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [SMulCommClass A k V] [SMulCommClass Aᵐᵒᵖ k V] [SMulCommClass A Aᵐᵒᵖ V]

/-- Reassociated braiding `σ_V ⊗_A id_E : V ⊗_A (Ω ⊗_A E) → Ω ⊗_A (V ⊗_A E)`. -/
def BimoduleConnection.braidingRight {d : BimoduleDerivation k A Ω}
    (nablaV : BimoduleConnection d V) (E : Type*) [AddCommGroup E] [Module k E] [Module A E] :
    BalancedTensorProduct k A V (BalancedTensorProduct k A Ω E) →ₗ[k]
      BalancedTensorProduct k A Ω (BalancedTensorProduct k A V E) :=
  assoc.toLinearMap ∘ₗ
    map nablaV.braiding LinearMap.id (fun a x ↦ nablaV.braiding_smul_right a x) (fun _ _ ↦ rfl) ∘ₗ
    assoc.symm.toLinearMap

section LeftTensor
variable {E : Type*} [AddCommGroup E] [Module k E] [Module A E]

@[simp] theorem BimoduleConnection.braidingRight_tmul {d : BimoduleDerivation k A Ω}
    (nablaV : BimoduleConnection d V) (v : V) (ω : Ω) (e : E) :
    nablaV.braidingRight E (tmul k A v (tmul k A ω e)) =
      assoc (tmul k A (nablaV.braiding (tmul k A v ω)) e) := by
  simp [BimoduleConnection.braidingRight]

/-- `BimoduleConnection.braidingRight` commutes with the outer left `A`-action. -/
theorem BimoduleConnection.braidingRight_smul_left {d : BimoduleDerivation k A Ω}
    (nablaV : BimoduleConnection d V) (a : A)
    (x : BalancedTensorProduct k A V (BalancedTensorProduct k A Ω E)) :
    nablaV.braidingRight E (a • x) = a • nablaV.braidingRight E x := by
  have hassoc : assoc.symm (a • x) = a • assoc.symm x := by
    apply assoc.injective
    rw [LinearEquiv.apply_symm_apply, assoc_smul_left A, LinearEquiv.apply_symm_apply]
  simp only [BimoduleConnection.braidingRight, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hassoc, map_smul_left A nablaV.braiding LinearMap.id
    (fun b y ↦ nablaV.braiding_smul_right b y) (fun _ _ ↦ rfl)
    (fun b y ↦ nablaV.braiding_smul_left b y), assoc_smul_left A]

private def tensorConnectionBilinear {d : BimoduleDerivation k A Ω}
    (nablaV : BimoduleConnection d V) (nablaE : LeftConnection d E) :
    V →ₗ[k] E →ₗ[k] BalancedTensorProduct k A Ω (BalancedTensorProduct k A V E) :=
  ((mk k A).comp nablaV.toLinearMap).compr₂ assoc.toLinearMap +
    ((mk k A).compl₂ nablaE.toLinearMap).compr₂ (nablaV.braidingRight E)

private theorem tensorConnectionBilinear_balanced {d : BimoduleDerivation k A Ω}
    (nablaV : BimoduleConnection d V) (nablaE : LeftConnection d E) (a : A) (v : V) (e : E) :
    tensorConnectionBilinear nablaV nablaE (op a • v) e =
      tensorConnectionBilinear nablaV nablaE v (a • e) := by
  simp only [tensorConnectionBilinear, LinearMap.add_apply, LinearMap.compr₂_apply,
    LinearMap.comp_apply, LinearMap.compl₂_apply, mk_apply, LinearEquiv.coe_toLinearMap,
    LeftConnection.coe_toLinearMap, BimoduleConnection.leibniz_right, LeftConnection.leibniz_left,
    map_add, BimoduleConnection.braidingRight_tmul]
  rw [balance k A a (nablaV v) e, ← balance k A a v (nablaE e)]; abel

/-- The tensor-product left connection on `V ⊗_A E` induced by a bimodule connection `nablaV` on
`V` and a left connection `nablaE` on `E`. -/
def LeftConnection.tensor {d : BimoduleDerivation k A Ω}
    (nablaV : BimoduleConnection d V) (nablaE : LeftConnection d E) :
    LeftConnection d (BalancedTensorProduct k A V E) := by
  refine { toLinearMap := lift (tensorConnectionBilinear nablaV nablaE)
             (tensorConnectionBilinear_balanced nablaV nablaE)
           leibniz_left' := fun a x ↦ ?_ }
  induction x using induction_on with
  | ht v e =>
    rw [smul_tmul_left, lift_tmul, lift_tmul]
    simp only [tensorConnectionBilinear, LinearMap.add_apply, LinearMap.compr₂_apply,
      LinearMap.comp_apply, LinearMap.compl₂_apply, mk_apply, LinearEquiv.coe_toLinearMap,
      LeftConnection.coe_toLinearMap, LeftConnection.leibniz_left, map_add, assoc_tmul]
    rw [← smul_tmul_left A a (nablaV.toLeftConnection v) e, assoc_smul_left A,
      ← smul_tmul_left A a v (nablaE e), nablaV.braidingRight_smul_left a, smul_add, add_assoc]
  | ha x y hx hy => simp only [smul_add, map_add, tmul_add, hx, hy]; abel

@[simp] theorem LeftConnection.tensor_tmul {d : BimoduleDerivation k A Ω}
    (nablaV : BimoduleConnection d V) (nablaE : LeftConnection d E) (v : V) (e : E) :
    (LeftConnection.tensor nablaV nablaE) (tmul k A v e) =
      assoc (tmul k A (nablaV v) e) + nablaV.braidingRight E (tmul k A v (nablaE e)) := by
  change lift (tensorConnectionBilinear nablaV nablaE)
    (tensorConnectionBilinear_balanced nablaV nablaE) (tmul k A v e) = _
  rw [lift_tmul]
  simp only [tensorConnectionBilinear, LinearMap.add_apply, LinearMap.compr₂_apply,
    LinearMap.comp_apply, LinearMap.compl₂_apply, mk_apply, LinearEquiv.coe_toLinearMap,
    LeftConnection.coe_toLinearMap]
end LeftTensor

section BimoduleTensor
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [Module Aᵐᵒᵖ W]
  [SMulCommClass Aᵐᵒᵖ k W] [SMulCommClass A Aᵐᵒᵖ W]

/-- `BimoduleConnection.braidingRight` commutes with an outer right `A`-action on the third
factor. -/
theorem BimoduleConnection.braidingRight_smul_right {d : BimoduleDerivation k A Ω}
    (nablaV : BimoduleConnection d V) (a : A)
    (x : BalancedTensorProduct k A V (BalancedTensorProduct k A Ω W)) :
    nablaV.braidingRight W (op a • x) = op a • nablaV.braidingRight W x := by
  have hassoc : assoc.symm (op a • x) = op a • assoc.symm x := by
    apply assoc.injective
    rw [LinearEquiv.apply_symm_apply, assoc_smul_right Aᵐᵒᵖ, LinearEquiv.apply_symm_apply]
  simp only [BimoduleConnection.braidingRight, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hassoc, map_smul_right Aᵐᵒᵖ nablaV.braiding LinearMap.id
    (fun b y ↦ nablaV.braiding_smul_right b y) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
    assoc_smul_right Aᵐᵒᵖ]

variable [SMulCommClass A k W]

/-- The tensor-product braiding `(V ⊗_A W) ⊗_A Ω → Ω ⊗_A (V ⊗_A W)` formed by applying
`id_V ⊗_A σ_W` followed by `σ_V ⊗_A id_W`. -/
def BimoduleConnection.tensorBraiding {d : BimoduleDerivation k A Ω}
    (nablaV : BimoduleConnection d V) (nablaW : BimoduleConnection d W) :
    BalancedTensorProduct k A (BalancedTensorProduct k A V W) Ω →ₗ[k]
      BalancedTensorProduct k A Ω (BalancedTensorProduct k A V W) :=
  nablaV.braidingRight W ∘ₗ
    map LinearMap.id nablaW.braiding (fun _ _ ↦ rfl) (fun a x ↦ nablaW.braiding_smul_left a x) ∘ₗ
    assoc.toLinearMap

@[simp] theorem BimoduleConnection.tensorBraiding_tmul {d : BimoduleDerivation k A Ω}
    (nablaV : BimoduleConnection d V) (nablaW : BimoduleConnection d W) (v : V) (w : W) (ω : Ω) :
    (nablaV.tensorBraiding nablaW) (tmul k A (tmul k A v w) ω) =
      nablaV.braidingRight W (tmul k A v (nablaW.braiding (tmul k A w ω))) := by
  simp [BimoduleConnection.tensorBraiding]

/-- The tensor-product bimodule connection on `V ⊗_A W` induced by bimodule connections `nablaV`
on `V` and `nablaW` on `W`. -/
def BimoduleConnection.tensor {d : BimoduleDerivation k A Ω}
    (nablaV : BimoduleConnection d V) (nablaW : BimoduleConnection d W) :
    BimoduleConnection d (BalancedTensorProduct k A V W) := by
  refine { toLeftConnection := LeftConnection.tensor nablaV nablaW.toLeftConnection
           braiding := nablaV.tensorBraiding nablaW
           braiding_smul_left' := fun a x ↦ ?_
           braiding_smul_right' := fun a x ↦ ?_
           leibniz_right' := fun a x ↦ ?_ }
  · simp only [BimoduleConnection.tensorBraiding, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [assoc_smul_left A, map_smul_left A LinearMap.id nablaW.braiding (fun _ _ ↦ rfl)
      (fun b y ↦ nablaW.braiding_smul_left b y) (fun _ _ ↦ rfl), nablaV.braidingRight_smul_left a]
  · simp only [BimoduleConnection.tensorBraiding, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [assoc_smul_right Aᵐᵒᵖ, map_smul_right Aᵐᵒᵖ LinearMap.id nablaW.braiding (fun _ _ ↦ rfl)
      (fun b y ↦ nablaW.braiding_smul_left b y)
      (fun b y ↦ by simpa only [op_unop] using nablaW.braiding_smul_right b.unop y),
      nablaV.braidingRight_smul_right a]
  · induction x using induction_on with
    | ht v w =>
      dsimp only
      have hW : nablaW.toLeftConnection (op a • w) =
          nablaW.braiding (tmul k A w (d a)) + op a • nablaW.toLeftConnection w :=
        nablaW.leibniz_right a w
      rw [smul_tmul_right, LeftConnection.tensor_tmul, LeftConnection.tensor_tmul,
        BimoduleConnection.tensorBraiding_tmul, hW, tmul_add, _root_.map_add, smul_add,
        ← smul_tmul_right Aᵐᵒᵖ (op a) (nablaV v) w, assoc_smul_right Aᵐᵒᵖ,
        ← smul_tmul_right Aᵐᵒᵖ (op a) v (nablaW.toLeftConnection w),
        nablaV.braidingRight_smul_right a]
      abel
    | ha x y hx hy =>
      dsimp only at hx hy ⊢
      rw [smul_add, add_tmul, _root_.map_add, _root_.map_add, _root_.map_add, smul_add, hx, hy]
      abel

@[simp] theorem BimoduleConnection.tensor_tmul {d : BimoduleDerivation k A Ω}
    (nablaV : BimoduleConnection d V) (nablaW : BimoduleConnection d W) (v : V) (w : W) :
    (nablaV.tensor nablaW) (tmul k A v w) =
      assoc (tmul k A (nablaV v) w) + nablaV.braidingRight W (tmul k A v (nablaW w)) :=
  LeftConnection.tensor_tmul nablaV nablaW.toLeftConnection v w

@[simp] theorem BimoduleConnection.tensor_braiding_tmul {d : BimoduleDerivation k A Ω}
    (nablaV : BimoduleConnection d V) (nablaW : BimoduleConnection d W) (v : V) (w : W) (ω : Ω) :
    (nablaV.tensor nablaW).braiding (tmul k A (tmul k A v w) ω) =
      nablaV.braidingRight W (tmul k A v (nablaW.braiding (tmul k A w ω))) :=
  nablaV.tensorBraiding_tmul nablaW v w ω

/-- If the braidings of `nablaV` and `nablaW` are bijective, then so is the braiding of their
tensor product `nablaV.tensor nablaW`. -/
theorem BimoduleConnection.bijective_tensor_braiding {d : BimoduleDerivation k A Ω}
    (nablaV : BimoduleConnection d V) (nablaW : BimoduleConnection d W)
    (hV : Function.Bijective nablaV.braiding) (hW : Function.Bijective nablaW.braiding) :
    Function.Bijective (nablaV.tensor nablaW).braiding := by
  let eV := congr (LinearEquiv.ofBijective nablaV.braiding hV) (LinearEquiv.refl k W)
    (fun a x ↦ nablaV.braiding_smul_right a x) (fun _ _ ↦ rfl)
  let eW := congr (LinearEquiv.refl k V) (LinearEquiv.ofBijective nablaW.braiding hW)
    (fun _ _ ↦ rfl) (fun a x ↦ nablaW.braiding_smul_left a x)
  have hEqV : map nablaV.braiding (LinearMap.id : W →ₗ[k] W)
      (fun a x ↦ nablaV.braiding_smul_right a x) (fun _ _ ↦ rfl) = eV.toLinearMap :=
    hom_ext fun x w ↦ by
      rw [map_tmul, LinearEquiv.coe_toLinearMap]
      exact (congr_tmul (LinearEquiv.ofBijective nablaV.braiding hV) (LinearEquiv.refl k W)
        (fun a y ↦ nablaV.braiding_smul_right a y) (fun _ _ ↦ rfl) x w).symm
  have hEqW : map (LinearMap.id : V →ₗ[k] V) nablaW.braiding
      (fun _ _ ↦ rfl) (fun a x ↦ nablaW.braiding_smul_left a x) = eW.toLinearMap :=
    hom_ext fun v x ↦ by
      rw [map_tmul, LinearEquiv.coe_toLinearMap]
      exact (congr_tmul (LinearEquiv.refl k V) (LinearEquiv.ofBijective nablaW.braiding hW)
        (fun _ _ ↦ rfl) (fun a y ↦ nablaW.braiding_smul_left a y) v x).symm
  have hmapV : Function.Bijective (map nablaV.braiding (LinearMap.id : W →ₗ[k] W)
      (fun a x ↦ nablaV.braiding_smul_right a x) (fun _ _ ↦ rfl)) := by
    rw [hEqV]; exact eV.bijective
  have hmapW : Function.Bijective (map (LinearMap.id : V →ₗ[k] V) nablaW.braiding
      (fun _ _ ↦ rfl) (fun a x ↦ nablaW.braiding_smul_left a x)) := by
    rw [hEqW]; exact eW.bijective
  exact assoc.bijective.comp
    (hmapV.comp (assoc.symm.bijective.comp (hmapW.comp assoc.bijective)))
end BimoduleTensor
end TensorConnection

/-! ### Canonical connection on the regular bimodule and nontrivial witnesses -/
section Regular
variable {k : Type u} {A : Type v} {Ω : Type w}
  [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [IsScalarTower k A Ω] [IsScalarTower k Aᵐᵒᵖ Ω]
  [SMulCommClass A k Ω] [SMulCommClass Aᵐᵒᵖ k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]

/-- The canonical exterior-derivative bimodule connection on the regular `A`-bimodule `A`, sending
`a ↦ d a ⊗_A 1` with braiding `a ⊗_A ω ↦ (a • ω) ⊗_A 1` (`rid.symm ∘ lid`). -/
noncomputable def BimoduleConnection.regular (d : BimoduleDerivation k A Ω) :
    BimoduleConnection d A where
  toLinearMap := (rid k A Ω).symm.toLinearMap ∘ₗ d.toLinearMap
  leibniz_left' a b := by
    let _ := leftModule (k := k) (A := A) (M := Ω) (N := A) A
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      BimoduleDerivation.coe_toLinearMap, rid_symm_apply, smul_eq_mul,
      BimoduleDerivation.leibniz, add_tmul, smul_tmul_left]
    rw [balance k A b (d a) (1 : A), smul_eq_mul, mul_one, add_comm]
  braiding := (rid k A Ω).symm.toLinearMap ∘ₗ (lid k A Ω).toLinearMap
  braiding_smul_left' a x := by
    let _ := leftModule (k := k) (A := A) (M := A) (N := Ω) A
    let _ := leftModule (k := k) (A := A) (M := Ω) (N := A) A
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, lid_smul_left]
    apply (rid k A Ω).injective
    rw [LinearEquiv.apply_symm_apply, rid_smul_left k A Ω A, LinearEquiv.apply_symm_apply]
  braiding_smul_right' a x := by
    let _ := rightModule (k := k) (A := A) (M := A) (N := Ω) Aᵐᵒᵖ
    let _ := rightModule (k := k) (A := A) (M := Ω) (N := A) Aᵐᵒᵖ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [lid_smul_right k A Ω Aᵐᵒᵖ]
    apply (rid k A Ω).injective
    rw [LinearEquiv.apply_symm_apply, rid_smul_right k A Ω, LinearEquiv.apply_symm_apply]
  leibniz_right' a b := by
    let _ := rightModule (k := k) (A := A) (M := Ω) (N := A) Aᵐᵒᵖ
    change ((rid k A Ω).symm.toLinearMap ∘ₗ d.toLinearMap) (op a • b) =
      ((rid k A Ω).symm.toLinearMap ∘ₗ (lid k A Ω).toLinearMap) (tmul k A b (d a)) +
        op a • ((rid k A Ω).symm.toLinearMap ∘ₗ d.toLinearMap) b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      BimoduleDerivation.coe_toLinearMap, rid_symm_apply, lid_tmul, MulOpposite.smul_eq_mul_unop,
      unop_op, BimoduleDerivation.leibniz, add_tmul, smul_tmul_right]
    rw [balance k A a (d b) (1 : A), smul_eq_mul, mul_one, one_mul]

@[simp] theorem BimoduleConnection.regular_apply (d : BimoduleDerivation k A Ω) (a : A) :
    BimoduleConnection.regular d a = tmul k A (d a) 1 := by
  change (rid k A Ω).symm (d a) = tmul k A (d a) 1; exact rid_symm_apply k A Ω (d a)

@[simp] theorem BimoduleConnection.regular_braiding_tmul (d : BimoduleDerivation k A Ω)
    (a : A) (ω : Ω) :
    (BimoduleConnection.regular d).braiding (tmul k A a ω) = tmul k A (a • ω) 1 := by
  change (rid k A Ω).symm (lid k A Ω (tmul k A a ω)) = tmul k A (a • ω) 1; simp

end Regular

section Witnesses

variable (k : Type u) [CommRing k]

/-- The formal polynomial derivative `Polynomial.derivative` as a `BimoduleDerivation`. -/
noncomputable def polynomialDerivativeBimoduleDerivation :
    BimoduleDerivation k (Polynomial k) (Polynomial k) where
  toLinearMap := Polynomial.derivative
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' p q := by
    simp only [Polynomial.derivative_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, unop_op,
      add_comm]

@[simp] theorem polynomialDerivativeBimoduleDerivation_apply (p : Polynomial k) :
    polynomialDerivativeBimoduleDerivation k p = Polynomial.derivative p := by rfl

/-- The polynomial derivative calculus on `Polynomial k` is surjective (`p = p • d X`). -/
theorem isSurjective_polynomialDerivativeBimoduleDerivation :
    (polynomialDerivativeBimoduleDerivation k).IsSurjective := by
  rw [BimoduleDerivation.isSurjective_iff]; intro p
  have h1 : (1 : Polynomial k) ∈
      Submodule.span (Polynomial k) (Set.range (polynomialDerivativeBimoduleDerivation k)) := by
    refine Submodule.subset_span ⟨Polynomial.X, ?_⟩; simp
  simpa using Submodule.smul_mem _ p h1

/-- Positive `[Nontrivial]` witness: `BimoduleConnection.regular` for `Polynomial.derivative`
evaluates nontrivially on `Polynomial.X`. -/
theorem regular_polynomialDerivative_X_ne_zero [Nontrivial k] :
    BimoduleConnection.regular (polynomialDerivativeBimoduleDerivation k) Polynomial.X ≠ 0 := by
  intro h; have hrid := congrArg (rid k (Polynomial k) (Polynomial k)) h; simp at hrid

/-- Negative `[Nontrivial]` witness: `0` is not a left connection for `Polynomial.derivative`
when `k` is nontrivial. -/
theorem not_isLeftConnection_zero_polynomialDerivative [Nontrivial k] :
    ¬ IsLeftConnection (polynomialDerivativeBimoduleDerivation k)
      (0 : Polynomial k →ₗ[k]
        BalancedTensorProduct k (Polynomial k) (Polynomial k) (Polynomial k)) := by
  intro h; have hX := h Polynomial.X 1
  simp only [LinearMap.zero_apply, smul_zero, add_zero,
    polynomialDerivativeBimoduleDerivation_apply, Polynomial.derivative_X] at hX
  have hrid := congrArg (rid k (Polynomial k) (Polynomial k)) hX; simp at hrid

/-- Negative `[Nontrivial]` witness: the zero derivation on a nontrivial algebra is not
surjective. -/
theorem not_isSurjective_zero_derivation (A : Type v) [Ring A] [Algebra k A] [Nontrivial A] :
    ¬ ({ toLinearMap := (0 : A →ₗ[k] A), map_one_eq_zero' := rfl,
         leibniz' := fun _ _ ↦ by simp } : BimoduleDerivation k A A).IsSurjective := by
  intro h; have h1 := h.mem_span (1 : A)
  have hrange : Set.range
      ({ toLinearMap := (0 : A →ₗ[k] A), map_one_eq_zero' := rfl,
         leibniz' := fun _ _ ↦ by simp } : BimoduleDerivation k A A) ⊆ {(0 : A)} := by
    rintro _ ⟨a, rfl⟩; rfl
  have hmem : (1 : A) ∈ Submodule.span A ({(0 : A)} : Set A) := Submodule.span_mono hrange h1
  simp at hmem

end Witnesses
end TauCeti
