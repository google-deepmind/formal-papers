module

public import PaperLib.Algebra.Lie.NambuPoisson.Lie3
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Algebra.Lie.ExteriorPower
public import TauCeti.LinearAlgebra.Alternating.Derivation
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Filippov $n$-Lie Algebras: Foundations, Morphisms, Derivations, Base Change, and Determinants

Foundational theory of Filippov ($n$-Lie) algebras over a commutative ring `R`. A
`FilippovAlgebra R n L` structure equips an `R`-module `L` with an alternating `R`-multilinear
`n`-ary bracket `bracket : L [⋀^Fin n]→ₗ[R] L` satisfying the fundamental Filippov identity in
every slot `k : Fin n`.

## Main declarations
- `FilippovAlgebra`, `FilippovAlgebra.bracket`, `FilippovAlgebra.filippov`,
  `FilippovAlgebra.bracket_snoc_bracket`, `FilippovAlgebra.snocRemoveNth`,
  `FilippovAlgebra.bracket_snocRemoveNth_bracket`, `FilippovAlgebra.exteriorBracket`
- `AlternatingMap.zsmul_map_snoc_removeNth`, `AlternatingMap.smul_map_snoc_removeNth`,
  `AlternatingMap.map_snoc_removeNth`, `AlternatingMap.zsmul_map_snocRemoveNth`,
  `AlternatingMap.smul_map_snocRemoveNth`, `AlternatingMap.map_snocRemoveNth`
- `AbelianFilippov`, `FilippovAlgebra.instProd`, `FilippovHom`, `FilippovEquiv`,
  `FilippovAlgebra.ofLinearEquiv`, `FilippovAlgebra.IsDerivation`,
  `FilippovAlgebra.derivationSubmodule`, `FilippovAlgebra.adAlternating`,
  `FilippovAlgebra.adExterior`, `FilippovAlgebra.isDerivation_adAlternating`,
  `FilippovAlgebra.isDerivation_adExterior`, `FilippovAlgebra.commutator_adExterior_eq`,
  `FilippovAlgebra.adExterior_commutator_eq`
- `FilippovAlgebra.instTensorProduct`, `FilippovAlgebra.bracket_tmul`,
  `FilippovAlgebra.baseChangeHom`, `FilippovHom.baseChange`, `FilippovAlgebra.ofLieAlgebra`,
  `ToLieAlgebra`, `FilippovAlgebra.ofIsLie3Algebra`, `FilippovAlgebra.toIsLie3Algebra`,
  `ToLie3Algebra`, `FilippovAlgebra.detBracket`, `DetFilippov`, `DetFilippov.exists_bracket_ne_zero`

## References

* Shuai Hou, Yunhe Sheng, *Reynolds $n$-Lie algebras and NS-$n$-Lie algebras*, arXiv:2108.04407
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct Matrix

/-! ### 1. Signed Omitted-Slot Moves, Core `FilippovAlgebra` Class, Abelian & Product Algebras -/

/-- Delete slot `i` from `u : Fin n → α` and append `v` in the final slot, returning `Fin n → α`
without requiring `n = m + 1` at the type level (`0 < n` is witnessed by `i : Fin n`). -/
def Algebra.FilippovAlgebra.snocRemoveNth {n : ℕ} {α : Type*} (i : Fin n) (u : Fin n → α)
    (v : α) : Fin n → α :=
  let h : (n - 1) + 1 = n := Nat.sub_add_cancel i.pos
  Fin.snoc ((Fin.cast h.symm i).removeNth (u ∘ Fin.cast h)) v ∘ Fin.cast h.symm

namespace AlternatingMap
section SnocRemoveNth
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
/-- Moving `v` from the final slot of `Fin.snoc (i.removeNth u) v` into slot `i` of `u` multiplies
any alternating map `ω` by `(-1 : ℤ) ^ (m - i.val)`. -/
theorem zsmul_map_snoc_removeNth {m : ℕ} (ω : M [⋀^Fin (m + 1)]→ₗ[R] N)
    (i : Fin (m + 1)) (u : Fin (m + 1) → M) (v : M) :
    (-1 : ℤ) ^ (m - i.val) • ω (Fin.snoc (i.removeNth u) v) = ω (Function.update u i v) := by
  have hexp : m - i.val + m = 2 * (m - i.val) + i.val := by omega
  rw [← Fin.insertNth_last', ω.map_insertNth, Fin.val_last, smul_smul, ← pow_add, hexp,
    pow_add, pow_mul, neg_one_sq, one_pow, one_mul, ← ω.map_insertNth, Fin.insertNth_removeNth]

/-- `R`-scalar version of `AlternatingMap.zsmul_map_snoc_removeNth`. -/
theorem smul_map_snoc_removeNth {m : ℕ} (ω : M [⋀^Fin (m + 1)]→ₗ[R] N)
    (i : Fin (m + 1)) (u : Fin (m + 1) → M) (v : M) :
    (-1 : R) ^ (m - i.val) • ω (Fin.snoc (i.removeNth u) v) = ω (Function.update u i v) := by
  rw [← Int.cast_one, ← Int.cast_neg, ← Int.cast_pow, Int.cast_smul_eq_zsmul]
  exact ω.zsmul_map_snoc_removeNth i u v

/-- Evaluating `ω` on `Fin.snoc (i.removeNth u) v` as a signed `Function.update`. -/
theorem map_snoc_removeNth {m : ℕ} (ω : M [⋀^Fin (m + 1)]→ₗ[R] N)
    (i : Fin (m + 1)) (u : Fin (m + 1) → M) (v : M) :
    ω (Fin.snoc (i.removeNth u) v) = (-1 : R) ^ (m - i.val) • ω (Function.update u i v) := by
  rw [← ω.smul_map_snoc_removeNth i u v, smul_smul, ← pow_add, ← two_mul,
    Even.neg_one_pow (even_two_mul _), one_smul]

/-- General-`n` integer-power omitted-slot move identity for `FilippovAlgebra.snocRemoveNth`. -/
theorem zsmul_map_snocRemoveNth {n : ℕ} (ω : M [⋀^Fin n]→ₗ[R] N) (i : Fin n) (u : Fin n → M)
    (v : M) : (-1 : ℤ) ^ (n - 1 - i.val) • ω (Algebra.FilippovAlgebra.snocRemoveNth i u v) =
      ω (Function.update u i v) := by
  rcases n with _ | m; · exact i.elim0
  exact ω.zsmul_map_snoc_removeNth i u v

/-- General-`n` `R`-scalar omitted-slot move identity for `FilippovAlgebra.snocRemoveNth`. -/
theorem smul_map_snocRemoveNth {n : ℕ} (ω : M [⋀^Fin n]→ₗ[R] N) (i : Fin n) (u : Fin n → M)
    (v : M) : (-1 : R) ^ (n - 1 - i.val) • ω (Algebra.FilippovAlgebra.snocRemoveNth i u v) =
      ω (Function.update u i v) := by
  rcases n with _ | m; · exact i.elim0
  exact ω.smul_map_snoc_removeNth i u v

/-- Evaluating `ω` on `FilippovAlgebra.snocRemoveNth i u v` as a signed `Function.update`. -/
theorem map_snocRemoveNth {n : ℕ} (ω : M [⋀^Fin n]→ₗ[R] N) (i : Fin n) (u : Fin n → M) (v : M) :
    ω (Algebra.FilippovAlgebra.snocRemoveNth i u v) =
      (-1 : R) ^ (n - 1 - i.val) • ω (Function.update u i v) := by
  rcases n with _ | m; · exact i.elim0
  exact ω.map_snoc_removeNth i u v
end SnocRemoveNth
end AlternatingMap

namespace Algebra

/-- A Filippov ($n$-Lie) algebra over a commutative ring `R` is an `R`-module `L` equipped with an
alternating `R`-multilinear `n`-ary bracket satisfying the fundamental Filippov identity in every
slot `k : Fin n`. -/
class FilippovAlgebra (R : Type*) (n : ℕ) (L : Type*)
    [CommRing R] [AddCommGroup L] [Module R L] where
  /-- Alternating `R`-multilinear `n`-ary Filippov bracket `[x₁, …, xₙ]` on `L`. -/
  bracket (R) {n L} : L [⋀^Fin n]→ₗ[R] L
  /-- Fundamental $n$-ary Filippov identity in slot `k : Fin n`. -/
  filippov_top (x y : Fin n → L) (k : Fin n) :
    bracket (Function.update x k (bracket y)) =
      ∑ i : Fin n, bracket (Function.update y i (bracket (Function.update x k (y i))))

namespace FilippovAlgebra
/-- Definitional unfolding of `FilippovAlgebra.snocRemoveNth`. -/
theorem snocRemoveNth_def {n : ℕ} {α : Type*} (i : Fin n) (u : Fin n → α) (v : α) :
    snocRemoveNth i u v =
      Fin.snoc ((Fin.cast (Nat.sub_add_cancel i.pos).symm i).removeNth
        (u ∘ Fin.cast (Nat.sub_add_cancel i.pos))) v ∘
          Fin.cast (Nat.sub_add_cancel i.pos).symm := rfl

@[simp, grind =] theorem snocRemoveNth_succ {m : ℕ} {α : Type*} (i : Fin (m + 1))
    (u : Fin (m + 1) → α) (v : α) : snocRemoveNth i u v = Fin.snoc (i.removeNth u) v := rfl

section Basic
variable (R : Type*) {n : ℕ} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [FilippovAlgebra R n L]

/-- Fundamental $n$-ary Filippov identity in slot `k : Fin n`. -/
theorem filippov (x y : Fin n → L) (k : Fin n) :
    bracket R (Function.update x k (bracket R y)) =
      ∑ i : Fin n, bracket R (Function.update y i (bracket R (Function.update x k (y i)))) :=
  FilippovAlgebra.filippov_top x y k

/-- The Filippov bracket vanishes whenever two distinct slots hold equal elements. -/
theorem bracket_eq_zero_of_eq (x : Fin n → L) {i j : Fin n} (h : x i = x j) (hij : i ≠ j) :
    bracket R x = 0 := (bracket R).map_eq_zero_of_eq x h hij

/-- Transposing two distinct slots negates the Filippov bracket. -/
theorem bracket_swap (x : Fin n → L) {i j : Fin n} (hij : i ≠ j) :
    bracket R (x ∘ Equiv.swap i j) = -bracket R x := (bracket R).map_swap x hij

/-- Permuting the arguments of the Filippov bracket acts by the sign of the permutation. -/
theorem bracket_perm (x : Fin n → L) (σ : Equiv.Perm (Fin n)) :
    bracket R (x ∘ σ) = Equiv.Perm.sign σ • bracket R x := (bracket R).map_perm x σ

@[simp] theorem bracket_subsingleton [Subsingleton L] : bracket R (n := n) (L := L) = 0 := by
  ext x; exact Subsingleton.elim _ _

/-- General-`n` `ℤ`-action omitted-slot move identity for `bracket R` and `snocRemoveNth`. -/
theorem zsmul_bracket_snocRemoveNth (i : Fin n) (u : Fin n → L) (v : L) :
    (-1 : ℤ) ^ (n - 1 - i.val) • bracket R (snocRemoveNth i u v) =
      bracket R (Function.update u i v) := (bracket R).zsmul_map_snocRemoveNth i u v

/-- General-`n` `R`-action omitted-slot move identity for `bracket R` and `snocRemoveNth`. -/
theorem smul_bracket_snocRemoveNth (i : Fin n) (u : Fin n → L) (v : L) :
    (-1 : R) ^ (n - 1 - i.val) • bracket R (snocRemoveNth i u v) =
      bracket R (Function.update u i v) := (bracket R).smul_map_snocRemoveNth i u v

/-- Expressing `bracket R (snocRemoveNth i u v)` as a signed `Function.update` for arbitrary `n`. -/
theorem bracket_snocRemoveNth (i : Fin n) (u : Fin n → L) (v : L) :
    bracket R (snocRemoveNth i u v) =
      (-1 : R) ^ (n - 1 - i.val) • bracket R (Function.update u i v) :=
  (bracket R).map_snocRemoveNth i u v

/-- Fundamental Filippov identity for `snocRemoveNth k x` at arbitrary arity `n : ℕ`. -/
theorem bracket_snocRemoveNth_bracket (k : Fin n) (x y : Fin n → L) :
    bracket R (snocRemoveNth k x (bracket R y)) =
      ∑ i : Fin n, bracket R (Function.update y i (bracket R (snocRemoveNth k x (y i)))) := by
  rw [bracket_snocRemoveNth, filippov, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (bracket R).map_update_smul, ← bracket_snocRemoveNth]

variable (n L) in
/-- Universal lift of the `n`-ary Filippov bracket to an `R`-linear map `⋀[R]^n L →ₗ[R] L`. -/
noncomputable def exteriorBracket : ⋀[R]^n L →ₗ[R] L :=
  exteriorPower.alternatingMapLinearEquiv (bracket R)

variable (n L) in
/-- Definitional unfolding of `FilippovAlgebra.exteriorBracket`. -/
theorem exteriorBracket_def :
    exteriorBracket R n L = exteriorPower.alternatingMapLinearEquiv (bracket R) := rfl

variable (n L) in
@[simp, grind =] theorem exteriorBracket_ιMulti (x : Fin n → L) :
    exteriorBracket R n L (exteriorPower.ιMulti R n x) = bracket R x :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (bracket R) x

variable (n L) in
@[simp] theorem compAlternatingMap_exteriorBracket :
    (exteriorBracket R n L).compAlternatingMap (exteriorPower.ιMulti R n) = bracket R :=
  exteriorPower.alternatingMapLinearEquiv_comp_ιMulti (bracket R)
end Basic
section SuccBasic
variable (R : Type*) {m : ℕ} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [FilippovAlgebra R (m + 1) L]
/-- Standard last-slot form of the Filippov identity on `(m + 1)`-ary Filippov algebras. -/
theorem bracket_snoc_bracket (x : Fin m → L) (y : Fin (m + 1) → L) :
    bracket R (Fin.snoc x (bracket R y)) =
      ∑ i : Fin (m + 1), bracket R (Function.update y i (bracket R (Fin.snoc x (y i)))) := by
  simpa only [Fin.update_snoc_last] using filippov R (Fin.snoc x 0) y (Fin.last m)

/-- Moving the final slot of `Fin.snoc (i.removeNth u) v` into slot `i` in `bracket R` (`ℤ`). -/
theorem zsmul_bracket_snoc_removeNth (i : Fin (m + 1)) (u : Fin (m + 1) → L) (v : L) :
    (-1 : ℤ) ^ (m - i.val) • bracket R (Fin.snoc (i.removeNth u) v) =
      bracket R (Function.update u i v) := (bracket R).zsmul_map_snoc_removeNth i u v

/-- Moving the final slot of `Fin.snoc (i.removeNth u) v` into slot `i` in `bracket R` (`R`). -/
theorem smul_bracket_snoc_removeNth (i : Fin (m + 1)) (u : Fin (m + 1) → L) (v : L) :
    (-1 : R) ^ (m - i.val) • bracket R (Fin.snoc (i.removeNth u) v) =
      bracket R (Function.update u i v) := (bracket R).smul_map_snoc_removeNth i u v

/-- Expressing `bracket R (Fin.snoc (i.removeNth u) v)` as a signed `Function.update`. -/
theorem bracket_snoc_removeNth (i : Fin (m + 1)) (u : Fin (m + 1) → L) (v : L) :
    bracket R (Fin.snoc (i.removeNth u) v) =
      (-1 : R) ^ (m - i.val) • bracket R (Function.update u i v) :=
  (bracket R).map_snoc_removeNth i u v
end SuccBasic
end FilippovAlgebra

/-- Wrapper equipping an `R`-module `M` with the abelian (identically zero) `n`-ary Filippov
bracket. -/
structure AbelianFilippov (n : ℕ) (M : Type*) where
  /-- Wrap an element of `M` in `AbelianFilippov n M`. -/
  ofModule ::
  /-- Underlying element of `M`. -/
  val : M

namespace AbelianFilippov
section Basic
variable {R : Type*} {n : ℕ} {M : Type*}
@[ext] theorem ext {a b : AbelianFilippov n M} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg _ h

/-- Additive commutative group structure on `AbelianFilippov n M`. -/
instance [AddCommGroup M] : AddCommGroup (AbelianFilippov n M) :=
  { add := fun a b ↦ ⟨a.val + b.val⟩, zero := ⟨0⟩, neg := fun a ↦ ⟨-a.val⟩,
    sub := fun a b ↦ ⟨a.val - b.val⟩, nsmul := fun k a ↦ ⟨k • a.val⟩,
    zsmul := fun k a ↦ ⟨k • a.val⟩, add_assoc := fun _ _ _ ↦ ext (add_assoc _ _ _),
    zero_add := fun _ ↦ ext (zero_add _), add_zero := fun _ ↦ ext (add_zero _),
    nsmul_zero := fun _ ↦ ext (zero_smul ℕ _), nsmul_succ := fun _ _ ↦ ext (succ_nsmul _ _),
    zsmul_zero' := fun _ ↦ ext (zero_smul ℤ _),
    zsmul_succ' := fun _ _ ↦ ext (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' := fun _ _ ↦ ext (SubNegMonoid.zsmul_neg' _ _),
    neg_add_cancel := fun _ ↦ ext (neg_add_cancel _),
    sub_eq_add_neg := fun _ _ ↦ ext (sub_eq_add_neg _ _), add_comm := fun _ _ ↦ ext (add_comm _ _) }

/-- `R`-module structure on `AbelianFilippov n M`. -/
instance [Semiring R] [AddCommGroup M] [Module R M] : Module R (AbelianFilippov n M) :=
  { smul := fun c a ↦ ⟨c • a.val⟩, one_smul := fun _ ↦ ext (one_smul R _),
    mul_smul := fun _ _ _ ↦ ext (mul_smul _ _ _), smul_zero := fun _ ↦ ext (smul_zero _),
    smul_add := fun _ _ _ ↦ ext (smul_add _ _ _), add_smul := fun _ _ _ ↦ ext (add_smul _ _ _),
    zero_smul := fun _ ↦ ext (zero_smul R _) }

variable (R n M) in
/-- Canonical `R`-linear equivalence identifying `M` with `AbelianFilippov n M`. -/
def linearEquiv [Semiring R] [AddCommGroup M] [Module R M] : M ≃ₗ[R] AbelianFilippov n M :=
  { toFun := ofModule, invFun := val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Abelian `FilippovAlgebra` instance with identically zero `n`-ary bracket. -/
instance instFilippovAlgebra [CommRing R] [AddCommGroup M] [Module R M] :
    FilippovAlgebra R n (AbelianFilippov n M) :=
  { bracket := 0, filippov_top := fun _ _ _ ↦ by simp }
end Basic
end AbelianFilippov
namespace FilippovAlgebra
@[simp] theorem bracket_abelianFilippov (R : Type*) (n : ℕ) (M : Type*)
    [CommRing R] [AddCommGroup M] [Module R M] :
    bracket R (n := n) (L := AbelianFilippov n M) = 0 := rfl

/-- Pointwise evaluation of the zero bracket on `AbelianFilippov n M`. -/
@[grind =] theorem bracket_abelianFilippov_apply (R : Type*) {n : ℕ} {M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] (x : Fin n → AbelianFilippov n M) :
    bracket R x = 0 := rfl

private theorem comp_update {α β : Type*} {n : ℕ} (p : α → β) (u : Fin n → α) (j : Fin n)
    (a : α) : (fun m ↦ p (Function.update u j a m)) = Function.update (p ∘ u) j (p a) := by
  ext m; rcases eq_or_ne m j with rfl | hmj <;> simp [*]
section Prod
variable {R : Type*} {n : ℕ} {L₁ L₂ : Type*} [CommRing R]
  [AddCommGroup L₁] [Module R L₁] [FilippovAlgebra R n L₁]
  [AddCommGroup L₂] [Module R L₂] [FilippovAlgebra R n L₂]
/-- Direct product of two `n`-ary Filippov algebras over `R`, with componentwise bracket. -/
instance instProd : FilippovAlgebra R n (L₁ × L₂) where
  bracket :=
    (LinearMap.inl R L₁ L₂).compAlternatingMap ((bracket R).compLinearMap (LinearMap.fst R L₁ L₂)) +
      (LinearMap.inr R L₁ L₂).compAlternatingMap ((bracket R).compLinearMap (LinearMap.snd R L₁ L₂))
  filippov_top x y k := Prod.ext
    (by simp only [add_apply, LinearMap.compAlternatingMap_apply,
          AlternatingMap.compLinearMap_apply, LinearMap.coe_inl, LinearMap.coe_inr, Prod.fst_add,
          add_zero, Prod.fst_sum, LinearMap.fst_apply, comp_update Prod.fst]
        exact filippov R (Prod.fst ∘ x) (Prod.fst ∘ y) k)
    (by simp only [add_apply, LinearMap.compAlternatingMap_apply,
          AlternatingMap.compLinearMap_apply, LinearMap.coe_inl, LinearMap.coe_inr, Prod.snd_add,
          zero_add, Prod.snd_sum, LinearMap.snd_apply, comp_update Prod.snd]
        exact filippov R (Prod.snd ∘ x) (Prod.snd ∘ y) k)

@[simp, grind =] theorem fst_bracket (x : Fin n → L₁ × L₂) :
    (bracket R x).1 = bracket R (Prod.fst ∘ x) := add_zero _

@[simp, grind =] theorem snd_bracket (x : Fin n → L₁ × L₂) :
    (bracket R x).2 = bracket R (Prod.snd ∘ x) := zero_add _

/-- Explicit pair formula for the componentwise Filippov bracket on `L₁ × L₂`. -/
theorem prod_bracket_def (x : Fin n → L₁ × L₂) :
    bracket R x = (bracket R (Prod.fst ∘ x), bracket R (Prod.snd ∘ x)) :=
  Prod.ext (fst_bracket x) (snd_bracket x)
end Prod
end FilippovAlgebra

/-! ### 2. Morphisms (`FilippovHom`), Equivalences (`FilippovEquiv`), and Transport -/

/-- An `R`-linear homomorphism of `n`-ary Filippov algebras preserving the `n`-ary bracket. -/
structure FilippovHom (R : Type*) (n : ℕ) (L₁ L₂ : Type*)
    [CommRing R] [AddCommGroup L₁] [Module R L₁] [FilippovAlgebra R n L₁]
    [AddCommGroup L₂] [Module R L₂] [FilippovAlgebra R n L₂] extends L₁ →ₗ[R] L₂ where
  /-- Preservation of the `n`-ary Filippov bracket. -/
  map_bracket' (x : Fin n → L₁) :
    toFun (FilippovAlgebra.bracket R x) = FilippovAlgebra.bracket R (toFun ∘ x)

namespace FilippovHom
section Basic
variable {R : Type*} {n : ℕ} {L₁ L₂ L₃ L₄ : Type*} [CommRing R]
  [AddCommGroup L₁] [Module R L₁] [FilippovAlgebra R n L₁]
  [AddCommGroup L₂] [Module R L₂] [FilippovAlgebra R n L₂]
  [AddCommGroup L₃] [Module R L₃] [FilippovAlgebra R n L₃]
  [AddCommGroup L₄] [Module R L₄] [FilippovAlgebra R n L₄]

/-- Coercion of a `FilippovHom` to a function. -/
instance : FunLike (FilippovHom R n L₁ L₂) L₁ L₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `R`-linear map class instance for `FilippovHom`. -/
instance : LinearMapClass (FilippovHom R n L₁ L₂) R L₁ L₂ :=
  { map_add := fun f ↦ f.map_add', map_smulₛₗ := fun f ↦ f.map_smul' }

@[simp] theorem coe_toLinearMap (f : FilippovHom R n L₁ L₂) : ⇑f.toLinearMap = f := rfl

@[simp] theorem toLinearMap_apply (f : FilippovHom R n L₁ L₂) (a : L₁) :
    f.toLinearMap a = f a := rfl

@[simp] theorem coe_mk (f : L₁ →ₗ[R] L₂)
    (hf : ∀ x : Fin n → L₁, f (FilippovAlgebra.bracket R x) = FilippovAlgebra.bracket R (f ∘ x)) :
    ⇑(mk f hf) = f := rfl

@[ext] theorem ext {f g : FilippovHom R n L₁ L₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem map_bracket (f : FilippovHom R n L₁ L₂) (x : Fin n → L₁) :
    f (FilippovAlgebra.bracket R x) = FilippovAlgebra.bracket R (f ∘ x) := f.map_bracket' x

variable (R n L₁) in
/-- Identity morphism on an `n`-ary Filippov algebra. -/
protected def id : FilippovHom R n L₁ L₁ :=
  { toLinearMap := LinearMap.id, map_bracket' := fun _ ↦ rfl }

@[simp] theorem coe_id : ⇑(FilippovHom.id R n L₁) = _root_.id := rfl

@[simp, grind =] theorem id_apply (x : L₁) : FilippovHom.id R n L₁ x = x := rfl

@[simp] theorem toLinearMap_id : (FilippovHom.id R n L₁).toLinearMap = LinearMap.id := rfl

/-- Composition of morphisms of `n`-ary Filippov algebras. -/
def comp (g : FilippovHom R n L₂ L₃) (f : FilippovHom R n L₁ L₂) : FilippovHom R n L₁ L₃ :=
  { toLinearMap := g.toLinearMap.comp f.toLinearMap
    map_bracket' := fun x ↦ by simp [Function.comp_assoc] }

@[simp] theorem coe_comp (g : FilippovHom R n L₂ L₃) (f : FilippovHom R n L₁ L₂) :
    ⇑(g.comp f) = g ∘ f := rfl

@[simp, grind =] theorem comp_apply (g : FilippovHom R n L₂ L₃) (f : FilippovHom R n L₁ L₂)
    (x : L₁) : g.comp f x = g (f x) := rfl

@[simp] theorem toLinearMap_comp (g : FilippovHom R n L₂ L₃) (f : FilippovHom R n L₁ L₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl

@[simp] theorem comp_id (f : FilippovHom R n L₁ L₂) : f.comp (FilippovHom.id R n L₁) = f := rfl

@[simp] theorem id_comp (f : FilippovHom R n L₁ L₂) : (FilippovHom.id R n L₂).comp f = f := rfl

/-- Associativity of composition of `FilippovHom`s. -/
theorem comp_assoc (h : FilippovHom R n L₃ L₄) (g : FilippovHom R n L₂ L₃)
    (f : FilippovHom R n L₁ L₂) : (h.comp g).comp f = h.comp (g.comp f) := rfl
end Basic
end FilippovHom

/-- An `R`-linear isomorphism of `n`-ary Filippov algebras preserving the `n`-ary bracket. -/
structure FilippovEquiv (R : Type*) (n : ℕ) (L₁ L₂ : Type*)
    [CommRing R] [AddCommGroup L₁] [Module R L₁] [FilippovAlgebra R n L₁]
    [AddCommGroup L₂] [Module R L₂] [FilippovAlgebra R n L₂]
    extends L₁ ≃ₗ[R] L₂ where
  /-- Compatibility of the linear isomorphism with the `n`-ary Filippov bracket. -/
  map_bracket' (x : Fin n → L₁) :
    toFun (FilippovAlgebra.bracket R x) = FilippovAlgebra.bracket R (toFun ∘ x)

namespace FilippovEquiv
section Basic
variable {R : Type*} {n : ℕ} {L₁ L₂ L₃ : Type*} [CommRing R]
  [AddCommGroup L₁] [Module R L₁] [FilippovAlgebra R n L₁]
  [AddCommGroup L₂] [Module R L₂] [FilippovAlgebra R n L₂]
  [AddCommGroup L₃] [Module R L₃] [FilippovAlgebra R n L₃]

/-- Underlying `FilippovHom` of a `FilippovEquiv`. -/
def toFilippovHom (e : FilippovEquiv R n L₁ L₂) : FilippovHom R n L₁ L₂ :=
  { e.toLinearEquiv.toLinearMap with map_bracket' := e.map_bracket' }

/-- `EquivLike` instance on `FilippovEquiv`. -/
instance : EquivLike (FilippovEquiv R n L₁ L₂) L₁ L₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- `LinearEquivClass` instance on `FilippovEquiv`. -/
instance : LinearEquivClass (FilippovEquiv R n L₁ L₂) R L₁ L₂ :=
  { map_add := fun e ↦ e.map_add', map_smulₛₗ := fun e ↦ e.map_smul' }

@[simp] theorem coe_toLinearEquiv (e : FilippovEquiv R n L₁ L₂) : ⇑e.toLinearEquiv = e := rfl

@[simp] theorem coe_toFilippovHom (e : FilippovEquiv R n L₁ L₂) : ⇑e.toFilippovHom = e := rfl

@[simp] theorem toLinearEquiv_apply (e : FilippovEquiv R n L₁ L₂) (x : L₁) :
    e.toLinearEquiv x = e x := rfl

@[simp] theorem toFilippovHom_apply (e : FilippovEquiv R n L₁ L₂) (x : L₁) :
    e.toFilippovHom x = e x := rfl

@[ext] theorem ext {e₁ e₂ : FilippovEquiv R n L₁ L₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem map_bracket (e : FilippovEquiv R n L₁ L₂) (x : Fin n → L₁) :
    e (FilippovAlgebra.bracket R x) = FilippovAlgebra.bracket R (e ∘ x) := e.map_bracket' x

variable (R n L₁) in
/-- Identity `FilippovEquiv` on an `n`-ary Filippov algebra. -/
def refl : FilippovEquiv R n L₁ L₁ :=
  { LinearEquiv.refl R L₁ with map_bracket' := fun _ ↦ rfl }

@[simp, grind =] theorem refl_apply (x : L₁) : refl R n L₁ x = x := rfl

@[simp] theorem toLinearEquiv_refl : (refl R n L₁).toLinearEquiv = LinearEquiv.refl R L₁ := rfl

/-- Inverse of a `FilippovEquiv`. -/
def symm (e : FilippovEquiv R n L₁ L₂) : FilippovEquiv R n L₂ L₁ :=
  { e.toLinearEquiv.symm with
    map_bracket' := fun y ↦ e.toLinearEquiv.injective <| by
      have h1 : e (e.toLinearEquiv.symm (FilippovAlgebra.bracket R y)) =
          FilippovAlgebra.bracket R y := e.toLinearEquiv.apply_symm_apply _
      have he : e ∘ (e.toLinearEquiv.symm ∘ y) = y :=
        funext fun i ↦ e.toLinearEquiv.apply_symm_apply (y i)
      change e (e.toLinearEquiv.symm (FilippovAlgebra.bracket R y)) =
        e (FilippovAlgebra.bracket R (e.toLinearEquiv.symm ∘ y))
      rw [h1, e.map_bracket, he] }

@[simp, grind =] theorem symm_apply_apply (e : FilippovEquiv R n L₁ L₂) (x : L₁) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : FilippovEquiv R n L₁ L₂) (y : L₂) :
    e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y

@[simp] theorem symm_symm (e : FilippovEquiv R n L₁ L₂) : e.symm.symm = e := rfl

@[simp] theorem symm_refl : (refl R n L₁).symm = refl R n L₁ := rfl

@[simp] theorem toLinearEquiv_symm (e : FilippovEquiv R n L₁ L₂) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := rfl

/-- Composition of `FilippovEquiv`s. -/
def trans (e₁ : FilippovEquiv R n L₁ L₂) (e₂ : FilippovEquiv R n L₂ L₃) :
    FilippovEquiv R n L₁ L₃ :=
  { e₁.toLinearEquiv.trans e₂.toLinearEquiv with
    map_bracket' := (e₂.toFilippovHom.comp e₁.toFilippovHom).map_bracket' }

@[simp, grind =] theorem trans_apply (e₁ : FilippovEquiv R n L₁ L₂) (e₂ : FilippovEquiv R n L₂ L₃)
    (x : L₁) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp] theorem toLinearEquiv_trans (e₁ : FilippovEquiv R n L₁ L₂) (e₂ : FilippovEquiv R n L₂ L₃) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := rfl
end Basic
end FilippovEquiv

namespace FilippovAlgebra
/-- Transport an `n`-ary `FilippovAlgebra` structure along `e : L₁ ≃ₗ[R] L₂`. -/
@[instance_reducible]
def ofLinearEquiv {R : Type*} {n : ℕ} {L₁ L₂ : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [FilippovAlgebra R n L₁]
    [AddCommGroup L₂] [Module R L₂] (e : L₁ ≃ₗ[R] L₂) : FilippovAlgebra R n L₂ where
  bracket := e.toLinearMap.compAlternatingMap ((bracket R).compLinearMap e.symm.toLinearMap)
  filippov_top x y k := by
    simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply,
      LinearEquiv.coe_toLinearMap, comp_update ⇑e.symm, e.symm_apply_apply]
    have hy : (fun i ↦ e.symm (y i)) = e.symm ∘ y := rfl
    rw [hy, filippov R (e.symm ∘ x) (e.symm ∘ y) k, map_sum]; rfl

/-- Evaluation formula for the bracket of `FilippovAlgebra.ofLinearEquiv e`. -/
theorem ofLinearEquiv_bracket_apply {R : Type*} {n : ℕ} {L₁ L₂ : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [FilippovAlgebra R n L₁]
    [AddCommGroup L₂] [Module R L₂] (e : L₁ ≃ₗ[R] L₂) (y : Fin n → L₂) :
    @bracket R n L₂ _ _ _ (ofLinearEquiv e) y = e (bracket R (e.symm ∘ y)) := rfl
end FilippovAlgebra

/-- Upgrade `e : L₁ ≃ₗ[R] L₂` to a `FilippovEquiv` onto `FilippovAlgebra.ofLinearEquiv e`. -/
def FilippovEquiv.ofLinearEquiv {R : Type*} {n : ℕ} {L₁ L₂ : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [FilippovAlgebra R n L₁]
    [AddCommGroup L₂] [Module R L₂] (e : L₁ ≃ₗ[R] L₂) :
    @FilippovEquiv R n L₁ L₂ _ _ _ _ _ _ (FilippovAlgebra.ofLinearEquiv e) :=
  let _ : FilippovAlgebra R n L₂ := FilippovAlgebra.ofLinearEquiv e
  { e with
    map_bracket' := fun x ↦ by
      rw [FilippovAlgebra.ofLinearEquiv_bracket_apply]
      congr 2; ext i; exact (e.symm_apply_apply _).symm }

/-! ### 3. Derivations (`IsDerivation`) and Fundamental Adjoint Action (`adExterior`) -/

namespace FilippovAlgebra
section Derivations
variable (R : Type*) (n : ℕ) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [FilippovAlgebra R n L]
/-- An `R`-linear endomorphism `D : L →ₗ[R] L` is a derivation of `L` if
`D [x₁, …, xₙ] = ∑ i, [x₁, …, D xᵢ, …, xₙ]`. -/
def IsDerivation (D : L →ₗ[R] L) : Prop :=
  ∀ x : Fin n → L, D (bracket R x) = ∑ i : Fin n, bracket R (Function.update x i (D (x i)))

/-- Definitional unfolding of `FilippovAlgebra.IsDerivation`. -/
theorem isDerivation_def (D : L →ₗ[R] L) : IsDerivation R n D =
    ∀ x : Fin n → L, D (bracket R x) = ∑ i : Fin n, bracket R (Function.update x i (D (x i))) := rfl

@[simp, grind =] theorem isDerivation_iff {D : L →ₗ[R] L} : IsDerivation R n D ↔
    ∀ x : Fin n → L, D (bracket R x) = ∑ i : Fin n, bracket R (Function.update x i (D (x i))) :=
  Iff.rfl

variable {R n}

/-- `D` is a Filippov derivation iff `D.compAlternatingMap (bracket R)` equals
`D.alternatingDerivation (bracket R)`. -/
theorem isDerivation_iff_compAlternatingMap_eq {D : L →ₗ[R] L} :
    IsDerivation R n D ↔
      D.compAlternatingMap (bracket R (n := n)) = D.alternatingDerivation (bracket R (n := n)) := by
  rw [AlternatingMap.ext_iff]
  exact forall_congr' fun x ↦ by
    rw [LinearMap.compAlternatingMap_apply, LinearMap.alternatingDerivation_apply]

/-- The zero endomorphism is a derivation of every `n`-ary Filippov algebra. -/
theorem isDerivation_zero : IsDerivation R n (0 : L →ₗ[R] L) := fun _ ↦ by simp

/-- Derivations of an `n`-ary Filippov algebra are closed under addition. -/
theorem IsDerivation.add {D₁ D₂ : L →ₗ[R] L}
    (h₁ : IsDerivation R n D₁) (h₂ : IsDerivation R n D₂) : IsDerivation R n (D₁ + D₂) := by
  rw [isDerivation_iff_compAlternatingMap_eq] at h₁ h₂ ⊢
  rw [LinearMap.add_compAlternatingMap, h₁, h₂, LinearMap.alternatingDerivation_add,
    LinearMap.add_apply]

/-- Derivations of an `n`-ary Filippov algebra are closed under negation. -/
theorem IsDerivation.neg {D : L →ₗ[R] L} (hD : IsDerivation R n D) : IsDerivation R n (-D) :=
  fun x ↦ by simp [hD x, Finset.sum_neg_distrib]

/-- Derivations of an `n`-ary Filippov algebra are closed under subtraction. -/
theorem IsDerivation.sub {D₁ D₂ : L →ₗ[R] L}
    (h₁ : IsDerivation R n D₁) (h₂ : IsDerivation R n D₂) : IsDerivation R n (D₁ - D₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Derivations of an `n`-ary Filippov algebra are closed under `R`-scalar multiplication. -/
theorem IsDerivation.smul (c : R) {D : L →ₗ[R] L} (hD : IsDerivation R n D) :
    IsDerivation R n (c • D) := fun x ↦ by simp [hD x, Finset.smul_sum]

/-- The commutator `D₁ ∘ₗ D₂ - D₂ ∘ₗ D₁` of two Filippov derivations is again a derivation. -/
theorem IsDerivation.commutator {D₁ D₂ : L →ₗ[R] L}
    (h₁ : IsDerivation R n D₁) (h₂ : IsDerivation R n D₂) :
    IsDerivation R n (D₁ ∘ₗ D₂ - D₂ ∘ₗ D₁) := by
  rw [isDerivation_iff_compAlternatingMap_eq] at h₁ h₂ ⊢
  let ω := bracket R (n := n) (L := L)
  have hsub : (D₁ ∘ₗ D₂ - D₂ ∘ₗ D₁).compAlternatingMap ω =
      D₁.compAlternatingMap (D₂.compAlternatingMap ω) -
        D₂.compAlternatingMap (D₁.compAlternatingMap ω) := by ext x; simp
  rw [hsub, h₂, h₁, ← D₂.alternatingDerivation_compAlternatingMap D₁ ω,
    ← D₁.alternatingDerivation_compAlternatingMap D₂ ω, h₁, h₂,
    D₂.alternatingDerivation_alternatingDerivation_sub D₁ ω,
    LinearMap.alternatingDerivation_sub, LinearMap.sub_apply]

/-- Lie bracket closure `⁅D₁, D₂⁆` of Filippov derivations inside `Module.End R L`. -/
theorem IsDerivation.lie {D₁ D₂ : Module.End R L}
    (h₁ : IsDerivation R n D₁) (h₂ : IsDerivation R n D₂) : IsDerivation R n ⁅D₁, D₂⁆ := by
  rw [Ring.lie_def]; exact h₁.commutator h₂

variable (R n L) in
/-- Submodule of `Module.End R L` consisting of all `R`-linear derivations of `L`. -/
def derivationSubmodule : Submodule R (Module.End R L) :=
  { carrier := {D | IsDerivation R n D}, zero_mem' := isDerivation_zero,
    add_mem' := fun h₁ h₂ ↦ h₁.add h₂, smul_mem' := fun c _ hD ↦ hD.smul c }

@[simp, grind =] theorem mem_derivationSubmodule {D : Module.End R L} :
    D ∈ derivationSubmodule R n L ↔ IsDerivation R n D := Iff.rfl
end Derivations
section Adjoint
/-- Alternating `(n - 1)`-multilinear fundamental adjoint map sending `x : Fin (n - 1) → L` to the
inner derivation `y ↦ [x₁, …, x_{n-1}, y]` when `n ≥ 1`, and `0` when `n = 0`. -/
def adAlternating (R : Type*) :
    (n : ℕ) → (L : Type*) → [CommRing R] → [AddCommGroup L] → [Module R L] →
      [FilippovAlgebra R n L] → L [⋀^Fin (n - 1)]→ₗ[R] Module.End R L
  | 0, _, _, _, _, _ => 0
  | m + 1, L, _, _, _, _ =>
    { toMultilinearMap := (bracket R (n := m + 1) (L := L)).toMultilinearMap.curryRight
      map_eq_zero_of_eq' := fun x i j hv hij ↦ LinearMap.ext fun y ↦
        (bracket R (n := m + 1)).map_eq_zero_of_eq (Fin.snoc x y)
          (by simpa only [Fin.snoc_castSucc] using hv) ((Fin.castSucc_injective m).ne hij) }

@[simp, grind =] theorem adAlternating_zero (R L : Type*) [CommRing R] [AddCommGroup L]
    [Module R L] [FilippovAlgebra R 0 L] : adAlternating R 0 L = 0 := rfl

/-- Evaluation of `adAlternating R (m + 1) L x y` as `bracket R (Fin.snoc x y)`. -/
@[grind =] theorem adAlternating_apply (R : Type*) {m : ℕ} (L : Type*) [CommRing R]
    [AddCommGroup L] [Module R L] [FilippovAlgebra R (m + 1) L] (x : Fin m → L) (y : L) :
    adAlternating R (m + 1) L x y = bracket R (Fin.snoc x y) := rfl

/-- Evaluation of `adAlternating R n L x y` for arbitrary `n` satisfying `1 ≤ n`. -/
theorem adAlternating_apply_of_one_le (R : Type*) {n : ℕ} (hn : 1 ≤ n) (L : Type*) [CommRing R]
    [AddCommGroup L] [Module R L] [FilippovAlgebra R n L] (x : Fin (n - 1) → L) (y : L) :
    adAlternating R n L x y = bracket R (Fin.snoc x y ∘ Fin.cast (Nat.sub_add_cancel hn).symm) := by
  rcases n with _ | m; · omega
  rfl

/-- Every inner endomorphism `adAlternating R n L x` is a derivation of `L`. -/
theorem isDerivation_adAlternating (R : Type*) :
    ∀ (n : ℕ) (L : Type*) [CommRing R] [AddCommGroup L] [Module R L] [FilippovAlgebra R n L]
      (x : Fin (n - 1) → L), IsDerivation R n (adAlternating R n L x)
  | 0, _, _, _, _, _, _ => isDerivation_zero
  | m + 1, _, _, _, _, _, x => fun y ↦ bracket_snoc_bracket R (m := m) x y
section GeneralAdjoint
variable (R : Type*) (n : ℕ) (L : Type*) [CommRing R] [AddCommGroup L] [Module R L]
  [FilippovAlgebra R n L]
/-- Universal lift of `adAlternating R n L` to `⋀[R]^(n - 1) L →ₗ[R] Module.End R L`. -/
noncomputable def adExterior : ⋀[R]^(n - 1) L →ₗ[R] Module.End R L :=
  exteriorPower.alternatingMapLinearEquiv (adAlternating R n L)

/-- Definitional unfolding of `FilippovAlgebra.adExterior`. -/
theorem adExterior_def :
    adExterior R n L = exteriorPower.alternatingMapLinearEquiv (adAlternating R n L) := rfl

@[simp, grind =] theorem adExterior_ιMulti (x : Fin (n - 1) → L) :
    adExterior R n L (exteriorPower.ιMulti R (n - 1) x) = adAlternating R n L x :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (adAlternating R n L) x

/-- Every element `X : ⋀[R]^(n - 1) L` acts on `L` as a Filippov derivation via `adExterior`. -/
theorem isDerivation_adExterior (X : ⋀[R]^(n - 1) L) :
    IsDerivation R n (adExterior R n L X) := by
  have htop : (⊤ : Submodule R (⋀[R]^(n - 1) L)) ≤
      (derivationSubmodule R n L).comap (adExterior R n L) := by
    rw [← exteriorPower.ιMulti_span R (n - 1) L, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    simpa only [SetLike.mem_coe, Submodule.mem_comap, mem_derivationSubmodule, adExterior_ιMulti]
      using isDerivation_adAlternating R n L x
  exact htop Submodule.mem_top

variable {L} in
/-- Any derivation `D` of `L` intertwines `adExterior R n L` via the commutator:
`D ∘ₗ adExterior X - adExterior X ∘ₗ D = adExterior (exteriorPower.lieMap (n - 1) D X)`. -/
theorem commutator_adExterior_eq {D : Module.End R L} (hD : IsDerivation R n D)
    (X : ⋀[R]^(n - 1) L) :
    D ∘ₗ adExterior R n L X - adExterior R n L X ∘ₗ D =
      adExterior R n L (exteriorPower.lieMap (n - 1) D X) := by
  rcases n with _ | m
  · simp [show adExterior R 0 L = 0 by simp [adExterior]]
  · have hlin : (LinearMap.mulLeft R D - LinearMap.mulRight R D).comp (adExterior R (m + 1) L) =
        (adExterior R (m + 1) L).comp (exteriorPower.lieMap (m + 1 - 1) D) := by
      ext x y
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_apply_eq_comp]
      rw [adExterior_ιMulti R (m + 1) L x, adAlternating_apply, adAlternating_apply,
        exteriorPower.lieMap_apply_ιMulti, map_sum, LinearMap.sum_apply]
      simp only [adExterior_ιMulti R (m + 1) L, adAlternating_apply]
      have hsnoc := hD (Fin.snoc x y)
      rw [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.update_snoc_last] at hsnoc
      have hcast (i : Fin m) : Function.update (Fin.snoc (α := fun _ ↦ L) x y) i.castSucc
          (D (Fin.snoc (α := fun _ ↦ L) x y i.castSucc)) =
            Fin.snoc (α := fun _ ↦ L) (Function.update x i (D (x i))) y := by
        ext j; refine Fin.lastCases (by simp [(Fin.castSucc_lt_last i).ne.symm])
          (fun k ↦ by rcases eq_or_ne k i with rfl | hki <;> simp [*]) j
      simp_rw [hcast] at hsnoc; exact sub_eq_of_eq_add hsnoc
    exact congr($hlin X)

/-- Operator form of the fundamental adjoint commutator identity on `⋀[R]^(n - 1) L`. -/
theorem adExterior_commutator_eq (X Y : ⋀[R]^(n - 1) L) :
    adExterior R n L X ∘ₗ adExterior R n L Y - adExterior R n L Y ∘ₗ adExterior R n L X =
      adExterior R n L (exteriorPower.lieMap (n - 1) (adExterior R n L X) Y) :=
  commutator_adExterior_eq R n (isDerivation_adExterior R n L X) Y
end GeneralAdjoint
end Adjoint

/-! ### 4. Scalar Extension (`S ⊗[R] L`) -/

section BaseChange
variable {R S L : Type*} {n : ℕ} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup L] [Module R L]

private theorem multilinearMap_ext_one_tmul {M : Type*} [AddCommGroup M] [Module S M] {m : ℕ}
    {F G : (Fin m → S ⊗[R] L) →ₘₗ[S] M}
    (h : ∀ x : Fin m → L, F (fun i ↦ (1 : S) ⊗ₜ[R] x i) = G (fun i ↦ (1 : S) ⊗ₜ[R] x i)) :
    F = G := by
  induction m with
  | zero => ext u; rw [Subsingleton.elim u fun i ↦ (1 : S) ⊗ₜ[R] Fin.elim0 i, h]
  | succ m ih =>
    have hcurry : ∀ z : S ⊗[R] L, F.curryLeft z = G.curryLeft z := fun z ↦
      z.inductionOn
        (fun s x ↦ by
          have hs : s ⊗ₜ[R] x = s • ((1 : S) ⊗ₜ[R] x) := by simp [TensorProduct.smul_tmul']
          rw [hs, map_smul, map_smul]; congr 1
          exact ih fun y ↦ by
            have hcons : Fin.cons ((1 : S) ⊗ₜ[R] x) (fun i ↦ (1 : S) ⊗ₜ[R] y i) =
                fun i ↦ (1 : S) ⊗ₜ[R] Fin.cons (α := fun _ ↦ L) x y i := by
              ext i; cases i using Fin.cases <;> rfl
            simpa [hcons] using h (Fin.cons x y))
        (fun u v hu hv ↦ by rw [map_add, map_add, hu, hv])
    ext u; rw [← Fin.cons_self_tail u, ← MultilinearMap.curryLeft_apply,
      ← MultilinearMap.curryLeft_apply, hcurry]

/-- Extension of scalars equips `S ⊗[R] L` with an `S`-linear `n`-ary Filippov algebra structure. -/
noncomputable instance instTensorProduct [FilippovAlgebra R n L] :
    FilippovAlgebra S n (S ⊗[R] L) where
  bracket :=
    exteriorPower.alternatingMapLinearEquiv.symm
      (((exteriorBracket R n L).baseChange S).comp
        (exteriorPower.baseChangeEquiv R L S n).symm.toLinearMap)
  filippov_top x y k := by
    rcases n with _ | m; · exact k.elim0
    set ω : (S ⊗[R] L) [⋀^Fin (m + 1)]→ₗ[S] (S ⊗[R] L) :=
      exteriorPower.alternatingMapLinearEquiv.symm
        (((exteriorBracket R (m + 1) L).baseChange S).comp
          (exteriorPower.baseChangeEquiv R L S (m + 1)).symm.toLinearMap)
    have hω (z : Fin (m + 1) → L) :
        ω (fun j ↦ (1 : S) ⊗ₜ[R] z j) = (1 : S) ⊗ₜ[R] bracket R z := by simp [ω]
    suffices hsnoc : ∀ x' : Fin m → S ⊗[R] L, ω (Fin.snoc x' (ω y)) =
        ∑ i : Fin (m + 1), ω (Function.update y i (ω (Fin.snoc x' (y i)))) by
      rw [← ω.smul_map_snoc_removeNth k x (ω y), hsnoc (k.removeNth x), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ω.map_update_smul, ω.smul_map_snoc_removeNth]
    let L₁ : Module.End S (S ⊗[R] L) →ₗ[S]
        ((Fin (m + 1) → S ⊗[R] L) →ₘₗ[S] (S ⊗[R] L)) :=
      { toFun := fun f ↦ (f.compAlternatingMap ω).toMultilinearMap,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let L₂ : Module.End S (S ⊗[R] L) →ₗ[S]
        ((Fin (m + 1) → S ⊗[R] L) →ₘₗ[S] (S ⊗[R] L)) :=
      { toFun := fun f ↦ (f.alternatingDerivation ω).toMultilinearMap,
        map_add' := fun _ _ ↦ by ext v; simp,
        map_smul' := fun _ _ ↦ by ext v; simp [Finset.smul_sum] }
    have hFG : L₁.compMultilinearMap ω.toMultilinearMap.curryRight =
        L₂.compMultilinearMap ω.toMultilinearMap.curryRight := by
      refine multilinearMap_ext_one_tmul fun x₀ ↦ multilinearMap_ext_one_tmul fun y₀ ↦ ?_
      simp only [LinearMap.compMultilinearMap_apply, L₁, L₂, LinearMap.coe_mk, AddHom.coe_mk,
        AlternatingMap.coe_multilinearMap, LinearMap.alternatingDerivation_apply,
        MultilinearMap.curryRight_apply]
      change ω (Fin.snoc (fun j ↦ (1 : S) ⊗ₜ[R] x₀ j) (ω fun i ↦ (1 : S) ⊗ₜ[R] y₀ i)) = _
      have hsnoc_tmul (v : L) : Fin.snoc (fun j ↦ (1 : S) ⊗ₜ[R] x₀ j) ((1 : S) ⊗ₜ[R] v) =
          fun j ↦ (1 : S) ⊗ₜ[R] Fin.snoc (α := fun _ ↦ L) x₀ v j := by
        ext j; refine Fin.lastCases (by simp) (fun l ↦ by simp) j
      have hupd_tmul (i : Fin (m + 1)) (v : L) :
          Function.update (fun j ↦ (1 : S) ⊗ₜ[R] y₀ j) i ((1 : S) ⊗ₜ[R] v) =
            fun j ↦ (1 : S) ⊗ₜ[R] Function.update y₀ i v j := by
        ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
      rw [hω y₀, hsnoc_tmul, hω, bracket_snoc_bracket R x₀ y₀, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsnoc_tmul, hω, hupd_tmul, hω]
    intro x'
    have hxy : ω (Fin.snoc x' (ω y)) =
        ((ω.toMultilinearMap.curryRight x').alternatingDerivation ω) y :=
      DFunLike.congr_fun (DFunLike.congr_fun hFG x') y
    simpa only [LinearMap.alternatingDerivation_apply, MultilinearMap.curryRight_apply,
      AlternatingMap.coe_multilinearMap] using hxy

@[simp] theorem bracket_tmul [FilippovAlgebra R n L] (s : Fin n → S) (x : Fin n → L) :
    bracket S (fun i ↦ s i ⊗ₜ[R] x i) = (∏ i : Fin n, s i) ⊗ₜ[R] bracket R x := by
  change (exteriorPower.alternatingMapLinearEquiv.symm (((exteriorBracket R n L).baseChange S).comp
    (exteriorPower.baseChangeEquiv R L S n).symm.toLinearMap)) (fun i ↦ s i ⊗ₜ[R] x i) = _
  simp

/-- Evaluating the scalar-extended bracket on pure unit-scalar tensors `1 ⊗ₜ x i`. -/
theorem bracket_one_tmul [FilippovAlgebra R n L] (x : Fin n → L) :
    bracket S (fun i ↦ (1 : S) ⊗ₜ[R] x i) = (1 : S) ⊗ₜ[R] bracket R x := by simp

variable (R S L) in
/-- Canonical `R`-linear base-change map `L →ₗ[R] S ⊗[R] L` sending `x ↦ 1 ⊗ₜ[R] x`. -/
def baseChangeHom : L →ₗ[R] S ⊗[R] L := TensorProduct.mk R S L 1

variable (R S L) in
/-- Definitional unfolding of `FilippovAlgebra.baseChangeHom`. -/
theorem baseChangeHom_def : baseChangeHom R S L = TensorProduct.mk R S L 1 := rfl

@[simp, grind =] theorem baseChangeHom_apply (a : L) :
    baseChangeHom R S L a = (1 : S) ⊗ₜ[R] a := rfl

/-- Compatibility of `baseChangeHom` with the `n`-ary Filippov bracket. -/
@[grind =] theorem baseChangeHom_bracket [FilippovAlgebra R n L] (x : Fin n → L) :
    baseChangeHom R S L (bracket R x) = bracket S (baseChangeHom R S L ∘ x) := by
  simp [Function.comp_def]
end BaseChange
end FilippovAlgebra

namespace FilippovHom
section BaseChange
variable {R : Type*} (S : Type*) {n : ℕ} {L₁ L₂ : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup L₁] [Module R L₁] [FilippovAlgebra R n L₁]
  [AddCommGroup L₂] [Module R L₂] [FilippovAlgebra R n L₂]

/-- Base change of an `R`-Filippov homomorphism `f` to `S ⊗[R] L₁ → S ⊗[R] L₂`. -/
noncomputable def baseChange (f : FilippovHom R n L₁ L₂) :
    FilippovHom S n (S ⊗[R] L₁) (S ⊗[R] L₂) where
  toLinearMap := f.toLinearMap.baseChange S
  map_bracket' x := by
    have heq : ((f.toLinearMap.baseChange S).compAlternatingMap
        (FilippovAlgebra.bracket S (n := n))).toMultilinearMap =
      ((FilippovAlgebra.bracket S (n := n)).compLinearMap
        (f.toLinearMap.baseChange S)).toMultilinearMap :=
      FilippovAlgebra.multilinearMap_ext_one_tmul fun _ ↦ by simp [Function.comp_def]
    exact DFunLike.congr_fun heq x

@[simp, grind =] theorem baseChange_tmul (f : FilippovHom R n L₁ L₂) (s : S) (x : L₁) :
    f.baseChange S (s ⊗ₜ[R] x) = s ⊗ₜ[R] f x := rfl
end BaseChange
end FilippovHom

/-! ### 5. Equivalence with `LieAlgebra R L` at `n = 2` and Determinant `FilippovAlgebra` -/

namespace FilippovAlgebra
/-- Construct a binary (`n = 2`) `FilippovAlgebra R 2 L` from `LieAlgebra R L` with
`bracket ![x, y] = ⁅x, y⁆`. -/
@[instance_reducible]
def ofLieAlgebra (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    FilippovAlgebra R 2 L where
  bracket :=
    { toMultilinearMap := LinearMap.uncurryLeft
        { toFun := fun x ↦ (AlternatingMap.ofSubsingleton R L L (0 : Fin 1)
            (LieAlgebra.ad R L x)).toMultilinearMap,
          map_add' := fun _ _ ↦ by ext v; simp, map_smul' := fun _ _ ↦ by ext v; simp }
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        change ⁅v 0, v 1⁆ = 0
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (dsimp at hv; simp [hv]) }
  filippov_top x y k := by
    change ⁅Function.update x k ⁅y 0, y 1⁆ 0, Function.update x k ⁅y 0, y 1⁆ 1⁆ = ∑ i : Fin 2,
      ⁅Function.update y i ⁅Function.update x k (y i) 0, Function.update x k (y i) 1⁆ 0,
        Function.update y i ⁅Function.update x k (y i) 0, Function.update x k (y i) 1⁆ 1⁆
    rw [Fin.sum_univ_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    fin_cases k
    · simp only [Fin.isValue, Fin.zero_eta, Function.update_self, Function.update_of_ne h01,
        Function.update_of_ne h10]
      rw [← lie_skew ⁅y 0, y 1⁆ (x 1), leibniz_lie (x 1) (y 0) (y 1), neg_add,
        ← lie_skew (y 0) (x 1), ← lie_skew (y 1) (x 1), neg_lie, lie_neg]
    · simp only [Fin.isValue, Fin.mk_one, Function.update_self, Function.update_of_ne h01,
        Function.update_of_ne h10]
      exact leibniz_lie (x 0) (y 0) (y 1)

/-- Evaluating `ofLieAlgebra R L` on `v : Fin 2 → L` gives `⁅v 0, v 1⁆`. -/
theorem ofLieAlgebra_bracket_apply (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (v : Fin 2 → L) : @bracket R 2 L _ _ _ (ofLieAlgebra R L) v = ⁅v 0, v 1⁆ := rfl

/-- Evaluating `ofLieAlgebra R L` on `![x, y]` gives `⁅x, y⁆`. -/
theorem ofLieAlgebra_bracket_pair (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y : L) : @bracket R 2 L _ _ _ (ofLieAlgebra R L) ![x, y] = ⁅x, y⁆ := rfl

/-- Wrapper equipping a binary Filippov algebra `[FilippovAlgebra R 2 L]` with its induced
`LieRing` and `LieAlgebra R` instances. -/
structure ToLieAlgebra (R : Type*) (L : Type*) where
  /-- Wrap an element of `L` in `ToLieAlgebra R L`. -/
  ofFilippov ::
  /-- Underlying element of `L`. -/
  val : L

namespace ToLieAlgebra
@[ext] theorem ext {R L : Type*} {a b : ToLieAlgebra R L} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg _ h

private theorem pair_upd0 {L : Type*} (b a w : L) : Function.update ![b, a] 0 w = ![w, a] := by
  ext i; fin_cases i <;> rfl

private theorem pair_upd1 {L : Type*} (a b w : L) : Function.update ![a, b] 1 w = ![a, w] := by
  ext i; fin_cases i <;> rfl
section AddGroup
variable {R L : Type*} [AddCommGroup L]
/-- Additive commutative group structure on `ToLieAlgebra R L`. -/
instance : AddCommGroup (ToLieAlgebra R L) :=
  { add := fun a b ↦ ⟨a.val + b.val⟩, zero := ⟨0⟩, neg := fun a ↦ ⟨-a.val⟩,
    sub := fun a b ↦ ⟨a.val - b.val⟩, nsmul := fun k a ↦ ⟨k • a.val⟩,
    zsmul := fun k a ↦ ⟨k • a.val⟩, add_assoc := fun _ _ _ ↦ ext (add_assoc _ _ _),
    zero_add := fun _ ↦ ext (zero_add _), add_zero := fun _ ↦ ext (add_zero _),
    nsmul_zero := fun _ ↦ ext (zero_smul ℕ _), nsmul_succ := fun _ _ ↦ ext (succ_nsmul _ _),
    zsmul_zero' := fun _ ↦ ext (zero_smul ℤ _),
    zsmul_succ' := fun _ _ ↦ ext (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' := fun _ _ ↦ ext (SubNegMonoid.zsmul_neg' _ _),
    neg_add_cancel := fun _ ↦ ext (neg_add_cancel _),
    sub_eq_add_neg := fun _ _ ↦ ext (sub_eq_add_neg _ _), add_comm := fun _ _ ↦ ext (add_comm _ _) }

@[simp] theorem val_add (a b : ToLieAlgebra R L) : (a + b).val = a.val + b.val := rfl
end AddGroup
section LieStructure
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
/-- `R`-module structure on `ToLieAlgebra R L`. -/
instance : Module R (ToLieAlgebra R L) :=
  { smul := fun c a ↦ ⟨c • a.val⟩, one_smul := fun _ ↦ ext (one_smul R _),
    mul_smul := fun _ _ _ ↦ ext (mul_smul _ _ _), smul_zero := fun _ ↦ ext (smul_zero _),
    smul_add := fun _ _ _ ↦ ext (smul_add _ _ _), add_smul := fun _ _ _ ↦ ext (add_smul _ _ _),
    zero_smul := fun _ ↦ ext (zero_smul R _) }

variable (R L) in
/-- Canonical `R`-linear equivalence identifying `L` with `ToLieAlgebra R L`. -/
def linearEquiv : L ≃ₗ[R] ToLieAlgebra R L :=
  { toFun := ofFilippov, invFun := val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
variable [FilippovAlgebra R 2 L]
/-- Lie bracket `⁅x, y⁆ := ⟨FilippovAlgebra.bracket R ![x.val, y.val]⟩` on `ToLieAlgebra R L`. -/
instance : Bracket (ToLieAlgebra R L) (ToLieAlgebra R L) :=
  ⟨fun x y ↦ ⟨FilippovAlgebra.bracket R ![x.val, y.val]⟩⟩

/-- Unfolding of the Lie bracket on `ToLieAlgebra R L`. -/
theorem lie_def (x y : ToLieAlgebra R L) :
    ⁅x, y⁆ = ⟨FilippovAlgebra.bracket R ![x.val, y.val]⟩ := rfl

@[simp, grind =] theorem val_lie (x y : ToLieAlgebra R L) :
    ⁅x, y⁆.val = FilippovAlgebra.bracket R ![x.val, y.val] := rfl

@[simp, grind =] theorem linearEquiv_bracket_pair (x y : L) :
    linearEquiv R L (FilippovAlgebra.bracket R ![x, y]) =
      ⁅linearEquiv R L x, linearEquiv R L y⁆ := rfl

/-- `LieRing` instance on `ToLieAlgebra R L` induced by `FilippovAlgebra R 2 L`. -/
instance instLieRing : LieRing (ToLieAlgebra R L) where
  add_lie x y z := ext <| by
    change FilippovAlgebra.bracket R ![x.val + y.val, z.val] =
      FilippovAlgebra.bracket R ![x.val, z.val] + FilippovAlgebra.bracket R ![y.val, z.val]
    rw [← pair_upd0 0 z.val (x.val + y.val), ← pair_upd0 0 z.val x.val,
      ← pair_upd0 0 z.val y.val, (FilippovAlgebra.bracket R).map_update_add]
  lie_add x y z := ext <| by
    change FilippovAlgebra.bracket R ![x.val, y.val + z.val] =
      FilippovAlgebra.bracket R ![x.val, y.val] + FilippovAlgebra.bracket R ![x.val, z.val]
    rw [← pair_upd1 x.val 0 (y.val + z.val), ← pair_upd1 x.val 0 y.val,
      ← pair_upd1 x.val 0 z.val, (FilippovAlgebra.bracket R).map_update_add]
  lie_self x := ext <|
    FilippovAlgebra.bracket_eq_zero_of_eq R ![x.val, x.val] (i := 0) (j := 1) rfl (by decide)
  leibniz_lie x y z := ext <| by
    have h := FilippovAlgebra.filippov R ![x.val, 0] ![y.val, z.val] 1
    rw [Fin.sum_univ_two] at h
    simpa only [val_add, val_lie, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pair_upd1, pair_upd0] using h

/-- `LieAlgebra R` instance on `ToLieAlgebra R L` induced by `FilippovAlgebra R 2 L`. -/
instance instLieAlgebra : LieAlgebra R (ToLieAlgebra R L) where
  lie_smul c x y := ext <| by
    change FilippovAlgebra.bracket R ![x.val, c • y.val] =
      c • FilippovAlgebra.bracket R ![x.val, y.val]
    rw [← pair_upd1 x.val 0 (c • y.val), ← pair_upd1 x.val 0 y.val,
      (FilippovAlgebra.bracket R).map_update_smul]
end LieStructure
end ToLieAlgebra

section Lie3Bridge
open PaperLib
open scoped PaperLib.TernaryBracket

private theorem triple_upd0 {L : Type*} (a b c w : L) :
    Function.update ![a, b, c] 0 w = ![w, b, c] := by ext i; fin_cases i <;> rfl

private theorem triple_upd1 {L : Type*} (a b c w : L) :
    Function.update ![a, b, c] 1 w = ![a, w, c] := by ext i; fin_cases i <;> rfl

private theorem triple_upd2 {L : Type*} (a b c w : L) :
    Function.update ![a, b, c] 2 w = ![a, b, w] := by ext i; fin_cases i <;> rfl

/-- Construct a ternary (`n = 3`) `FilippovAlgebra R 3 L` from `IsLie3Algebra R L` with
`bracket ![x, y, z] = ⁅x, y, z⁆`. -/
@[instance_reducible]
def ofIsLie3Algebra (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] [IsLie3Algebra R L] : FilippovAlgebra R 3 L where
  bracket := Lie3Algebra.alternatingMap R L
  filippov_top x y k := by
    rw [Fin.sum_univ_three]
    fin_cases k
    · change ⁅⁅y 0, y 1, y 2⁆, x 1, x 2⁆ =
        ⁅⁅y 0, x 1, x 2⁆, y 1, y 2⁆ + ⁅y 0, ⁅y 1, x 1, x 2⁆, y 2⁆ +
          ⁅y 0, y 1, ⁅y 2, x 1, x 2⁆⁆
      exact filippov_lie3 (y 0) (y 1) (y 2) (x 1) (x 2)
    · change ⁅x 0, ⁅y 0, y 1, y 2⁆, x 2⁆ =
        ⁅⁅x 0, y 0, x 2⁆, y 1, y 2⁆ + ⁅y 0, ⁅x 0, y 1, x 2⁆, y 2⁆ +
          ⁅y 0, y 1, ⁅x 0, y 2, x 2⁆⁆
      rw [lie3_swap_left_mid ⁅y 0, y 1, y 2⁆ (x 0) (x 2),
        lie3_swap_left_mid (y 0) (x 0) (x 2), lie3_swap_left_mid (y 1) (x 0) (x 2),
        lie3_swap_left_mid (y 2) (x 0) (x 2), neg_lie3, lie3_neg_mid, lie3_neg,
        filippov_lie3 (y 0) (y 1) (y 2) (x 0) (x 2)]
      abel
    · change ⁅x 0, x 1, ⁅y 0, y 1, y 2⁆⁆ =
        ⁅⁅x 0, x 1, y 0⁆, y 1, y 2⁆ + ⁅y 0, ⁅x 0, x 1, y 1⁆, y 2⁆ +
          ⁅y 0, y 1, ⁅x 0, x 1, y 2⁆⁆
      rw [← lie3_cyclic_twice (x 0) (x 1) ⁅y 0, y 1, y 2⁆,
        ← lie3_cyclic_twice (x 0) (x 1) (y 0), ← lie3_cyclic_twice (x 0) (x 1) (y 1),
        ← lie3_cyclic_twice (x 0) (x 1) (y 2), filippov_lie3 (y 0) (y 1) (y 2) (x 0) (x 1)]

/-- Evaluating `ofIsLie3Algebra R L` on `v : Fin 3 → L` gives `⁅v 0, v 1, v 2⁆`. -/
@[simp, grind =]
theorem ofIsLie3Algebra_bracket_apply (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] [IsLie3Algebra R L] (v : Fin 3 → L) :
    @bracket R 3 L _ _ _ (ofIsLie3Algebra R L) v = ⁅v 0, v 1, v 2⁆ := rfl

/-- Evaluating `ofIsLie3Algebra R L` on `![x, y, z]` gives `⁅x, y, z⁆`. -/
theorem ofIsLie3Algebra_bracket_triple (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] [IsLie3Algebra R L] (x y z : L) :
    @bracket R 3 L _ _ _ (ofIsLie3Algebra R L) ![x, y, z] = ⁅x, y, z⁆ := rfl

/-- Recover `IsLie3Algebra R L` from `FilippovAlgebra R 3 L` when `TernaryBracket L` agrees with
`bracket R ![·, ·, ·]`. -/
theorem toIsLie3Algebra (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L]
    [FilippovAlgebra R 3 L] [TernaryBracket L]
    (hbr : ∀ a b c : L, ⁅a, b, c⁆ = bracket R ![a, b, c]) : IsLie3Algebra R L where
  add_lie3 a₁ a₂ b c := by
    simp only [hbr]
    rw [← triple_upd0 a₁ b c (a₁ + a₂), (bracket R).map_update_add, triple_upd0, triple_upd0]
  lie3_add_mid a b₁ b₂ c := by
    simp only [hbr]
    rw [← triple_upd1 a b₁ c (b₁ + b₂), (bracket R).map_update_add, triple_upd1, triple_upd1]
  lie3_add a b c₁ c₂ := by
    simp only [hbr]
    rw [← triple_upd2 a b c₁ (c₁ + c₂), (bracket R).map_update_add, triple_upd2, triple_upd2]
  lie3_self_left_mid a c := by
    rw [hbr]
    exact bracket_eq_zero_of_eq R ![a, a, c] (i := 0) (j := 1) rfl (by decide)
  lie3_self_left_right a b := by
    rw [hbr]
    exact bracket_eq_zero_of_eq R ![a, b, a] (i := 0) (j := 2) rfl (by decide)
  lie3_self_mid_right a b := by
    rw [hbr]
    exact bracket_eq_zero_of_eq R ![a, b, b] (i := 1) (j := 2) rfl (by decide)
  filippov_lie3 a₁ a₂ a₃ b c := by
    have h := filippov R ![a₁, b, c] ![a₁, a₂, a₃] 0
    rw [Fin.sum_univ_three, triple_upd0, triple_upd0, triple_upd0, triple_upd0,
      triple_upd0, triple_upd1, triple_upd2] at h
    simpa only [hbr, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_fin_one, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply] using h
  smul_lie3 r a b c := by
    simp only [hbr]
    rw [← triple_upd0 a b c (r • a), (bracket R).map_update_smul, triple_upd0]
  lie3_smul_mid r a b c := by
    simp only [hbr]
    rw [← triple_upd1 a b c (r • b), (bracket R).map_update_smul, triple_upd1]
  lie3_smul r a b c := by
    simp only [hbr]
    rw [← triple_upd2 a b c (r • c), (bracket R).map_update_smul, triple_upd2]

/-- Wrapper equipping a ternary Filippov algebra `[FilippovAlgebra R 3 L]` with its induced
`TernaryBracket`, `IsLie3Ring`, and `IsLie3Algebra R` instances. -/
structure ToLie3Algebra (R : Type*) (L : Type*) where
  /-- Wrap an element of `L` in `ToLie3Algebra R L`. -/
  ofFilippov ::
  /-- Underlying element of `L`. -/
  val : L

namespace ToLie3Algebra
@[ext] theorem ext {R L : Type*} {a b : ToLie3Algebra R L} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg _ h
section AddGroup
variable {R L : Type*} [AddCommGroup L]
/-- Additive commutative group structure on `ToLie3Algebra R L`. -/
instance : AddCommGroup (ToLie3Algebra R L) :=
  { add := fun a b ↦ ⟨a.val + b.val⟩, zero := ⟨0⟩, neg := fun a ↦ ⟨-a.val⟩,
    sub := fun a b ↦ ⟨a.val - b.val⟩, nsmul := fun k a ↦ ⟨k • a.val⟩,
    zsmul := fun k a ↦ ⟨k • a.val⟩, add_assoc := fun _ _ _ ↦ ext (add_assoc _ _ _),
    zero_add := fun _ ↦ ext (zero_add _), add_zero := fun _ ↦ ext (add_zero _),
    nsmul_zero := fun _ ↦ ext (zero_smul ℕ _), nsmul_succ := fun _ _ ↦ ext (succ_nsmul _ _),
    zsmul_zero' := fun _ ↦ ext (zero_smul ℤ _),
    zsmul_succ' := fun _ _ ↦ ext (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' := fun _ _ ↦ ext (SubNegMonoid.zsmul_neg' _ _),
    neg_add_cancel := fun _ ↦ ext (neg_add_cancel _),
    sub_eq_add_neg := fun _ _ ↦ ext (sub_eq_add_neg _ _), add_comm := fun _ _ ↦ ext (add_comm _ _) }

@[simp] theorem val_add (a b : ToLie3Algebra R L) : (a + b).val = a.val + b.val := rfl
end AddGroup
section Lie3Structure
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
/-- `R`-module structure on `ToLie3Algebra R L`. -/
instance : Module R (ToLie3Algebra R L) :=
  { smul := fun c a ↦ ⟨c • a.val⟩, one_smul := fun _ ↦ ext (one_smul R _),
    mul_smul := fun _ _ _ ↦ ext (mul_smul _ _ _), smul_zero := fun _ ↦ ext (smul_zero _),
    smul_add := fun _ _ _ ↦ ext (smul_add _ _ _), add_smul := fun _ _ _ ↦ ext (add_smul _ _ _),
    zero_smul := fun _ ↦ ext (zero_smul R _) }

variable (R L) in
/-- Canonical `R`-linear equivalence identifying `L` with `ToLie3Algebra R L`. -/
def linearEquiv : L ≃ₗ[R] ToLie3Algebra R L :=
  { toFun := ofFilippov, invFun := val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
variable [FilippovAlgebra R 3 L]
/-- Ternary bracket `⁅x, y, z⁆ := ⟨FilippovAlgebra.bracket R ![x.val, y.val, z.val]⟩` on
`ToLie3Algebra R L`. -/
instance : TernaryBracket (ToLie3Algebra R L) :=
  ⟨fun x y z ↦ ⟨FilippovAlgebra.bracket R ![x.val, y.val, z.val]⟩⟩

/-- Unfolding of the ternary bracket on `ToLie3Algebra R L`. -/
theorem lie3_def (x y z : ToLie3Algebra R L) :
    ⁅x, y, z⁆ = ⟨FilippovAlgebra.bracket R ![x.val, y.val, z.val]⟩ := rfl

@[simp, grind =] theorem val_lie3 (x y z : ToLie3Algebra R L) :
    ⁅x, y, z⁆.val = FilippovAlgebra.bracket R ![x.val, y.val, z.val] := rfl

@[simp, grind =] theorem linearEquiv_bracket_triple (x y z : L) :
    linearEquiv R L (FilippovAlgebra.bracket R ![x, y, z]) =
      ⁅linearEquiv R L x, linearEquiv R L y, linearEquiv R L z⁆ := rfl

private theorem instLie3Helper : IsLie3Algebra R (ToLie3Algebra R L) :=
  let _ : FilippovAlgebra R 3 (ToLie3Algebra R L) := ofLinearEquiv (linearEquiv R L)
  toIsLie3Algebra R (ToLie3Algebra R L) fun a b c ↦ ext <|
    congrArg (FilippovAlgebra.bracket R) (by ext i; fin_cases i <;> rfl)

/-- `IsLie3Ring` instance on `ToLie3Algebra R L` induced by `FilippovAlgebra R 3 L`. -/
instance instIsLie3Ring : IsLie3Ring (ToLie3Algebra R L) := instLie3Helper.toIsLie3Ring

/-- `IsLie3Algebra R` instance on `ToLie3Algebra R L` induced by `FilippovAlgebra R 3 L`. -/
instance instIsLie3Algebra : IsLie3Algebra R (ToLie3Algebra R L) := instLie3Helper

/-- `Lie3Algebra.alternatingMap` on `ToLie3Algebra R L` matches `FilippovAlgebra.bracket R`. -/
theorem alternatingMap_apply (x : Fin 3 → L) :
    Lie3Algebra.alternatingMap R (ToLie3Algebra R L) (linearEquiv R L ∘ x) =
      linearEquiv R L (FilippovAlgebra.bracket R x) := by
  apply ext
  rw [Lie3Algebra.alternatingMap_apply, val_lie3]
  change FilippovAlgebra.bracket R ![x 0, x 1, x 2] = FilippovAlgebra.bracket R x
  congr 1; ext i; fin_cases i <;> rfl
end Lie3Structure
end ToLie3Algebra
end Lie3Bridge
section DeterminantBracket
variable (R : Type*) (n : ℕ) [CommRing R]
/-- Filippov's canonical `n`-ary determinant bracket on `Fin (n + 1) → R`, whose `k`-th coordinate
is `(-1)^k` times the `n × n` minor obtained by omitting column `k`. -/
def detBracket : (Fin (n + 1) → R) [⋀^Fin n]→ₗ[R] (Fin (n + 1) → R) :=
  ∑ k : Fin (n + 1),
    ((-1 : R) ^ k.val • LinearMap.single R (fun _ : Fin (n + 1) ↦ R) k).compAlternatingMap
      (Matrix.detRowAlternating.compLinearMap (LinearMap.funLeft R R k.succAbove))

/-- Definitional unfolding of `FilippovAlgebra.detBracket`. -/
theorem detBracket_def : detBracket R n = ∑ k : Fin (n + 1),
    ((-1 : R) ^ k.val • LinearMap.single R (fun _ : Fin (n + 1) ↦ R) k).compAlternatingMap
      (Matrix.detRowAlternating.compLinearMap (LinearMap.funLeft R R k.succAbove)) := rfl

@[simp, grind =] theorem detBracket_apply (x : Fin n → Fin (n + 1) → R) (k : Fin (n + 1)) :
    detBracket R n x k =
      (-1 : R) ^ k.val * Matrix.det (Matrix.of fun i j ↦ x i (k.succAbove j)) := by
  rw [detBracket, sum_apply, Finset.sum_apply, Fintype.sum_eq_single k]
  · simp only [LinearMap.compAlternatingMap_apply, LinearMap.smul_apply, LinearMap.single_apply,
      AlternatingMap.compLinearMap_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]; rfl
  · intro m hm; simp [Pi.single_eq_of_ne hm.symm]

/-- Laplace row-expansion characterization: `w ⬝ᵥ detBracket R n x = det (Fin.cons w x)`. -/
@[simp, grind =] theorem dotProduct_detBracket (w : Fin (n + 1) → R) (x : Fin n → Fin (n + 1) → R) :
    w ⬝ᵥ detBracket R n x = Matrix.det (Matrix.of (Fin.cons w x)) := by
  rw [Matrix.det_succ_row_zero, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : (Matrix.of (Fin.cons w x)).submatrix Fin.succ k.succAbove =
      Matrix.of (fun (i : Fin n) (j : Fin n) ↦ x i (k.succAbove j)) := rfl
  rw [detBracket_apply, hsub, Matrix.of_apply, Fin.cons_zero]; ring

/-- At `n = 2`, `detBracket R 2 ![u, v]` recovers the three-dimensional cross product on `R³`. -/
theorem detBracket_two_apply (u v : Fin 3 → R) :
    detBracket R 2 ![u, v] =
      ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := by
  ext k; rw [detBracket_apply, Matrix.det_fin_two]; fin_cases k <;> simp [Fin.succAbove]

/-- `detBracket R n` satisfies the fundamental `n`-ary Filippov identity on `Fin (n + 1) → R`. -/
theorem detBracket_filippov (x y : Fin n → Fin (n + 1) → R) (k : Fin n) :
    detBracket R n (Function.update x k (detBracket R n y)) =
      ∑ i : Fin n,
        detBracket R n (Function.update y i (detBracket R n (Function.update x k (y i)))) := by
  let f : (Fin (n + 1) → R) →ₗ[R] (Fin (n + 1) → R) :=
    (detBracket R n).toMultilinearMap.toLinearMap x k
  have hf_apply (v : Fin (n + 1) → R) : f v = detBracket R n (Function.update x k v) :=
    MultilinearMap.toLinearMap_apply _ x k v
  have hf_self (v : Fin (n + 1) → R) : v ⬝ᵥ f v = 0 := by
    rw [hf_apply, dotProduct_detBracket]
    refine Matrix.det_zero_of_row_eq (i := 0) (j := k.succ) (Fin.succ_ne_zero k).symm ?_
    ext j; rw [Matrix.of_apply, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Function.update_self]
  have hf_skew (u v : Fin (n + 1) → R) : f u ⬝ᵥ v = -(u ⬝ᵥ f v) := by
    have h := hf_self (u + v)
    simp only [map_add, add_dotProduct, dotProduct_add, hf_self, zero_add, add_zero] at h
    rw [dotProduct_comm (f u) v]; exact eq_neg_of_add_eq_zero_left h
  have hder : f.alternatingDerivation (Matrix.detRowAlternating :
      (Fin (n + 1) → R) [⋀^Fin (n + 1)]→ₗ[R] R) = 0 := by
    rw [← AlternatingMap.map_basis_eq_zero_iff (Pi.basisFun R (Fin (n + 1))),
      LinearMap.alternatingDerivation_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have heq : Matrix.of (Function.update (⇑(Pi.basisFun R (Fin (n + 1)))) j
        (f (Pi.basisFun R (Fin (n + 1)) j))) =
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R).updateRow j (f (Pi.single j 1)) := by
      ext a b; rcases eq_or_ne a j with rfl | haj
      · simp [Pi.basisFun_apply]
      · simp [Function.update_of_ne haj, Matrix.updateRow_ne haj, Pi.basisFun_apply,
          Matrix.one_apply, Pi.single_apply, eq_comm]
    change (Matrix.of (Function.update (⇑(Pi.basisFun R (Fin (n + 1)))) j
      (f (Pi.basisFun R (Fin (n + 1)) j)))).det = 0
    rw [heq, ← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one,
      one_apply_eq_self]
    have hdot := hf_self (Pi.single j 1); rwa [single_dotProduct, one_mul] at hdot
  ext m
  have hw := congr($(hder) (Fin.cons (Pi.single m 1) y))
  simp only [LinearMap.alternatingDerivation_apply, zero_apply, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update] at hw
  change Matrix.det (Matrix.of (Fin.cons (f (Pi.single m 1)) y)) +
    ∑ i : Fin n, Matrix.det (Matrix.of (Fin.cons (Pi.single m 1) (Function.update y i (f (y i))))) =
      0 at hw
  simp_rw [← dotProduct_detBracket, hf_skew, ← dotProduct_sum, single_dotProduct, one_mul,
    hf_apply] at hw
  exact eq_of_neg_add_eq_zero hw
end DeterminantBracket
end FilippovAlgebra

/-- Type synonym for `Fin (n + 1) → R` carrying Filippov's canonical `(n + 1)`-dimensional
determinant `n`-Lie algebra structure. -/
def DetFilippov (R : Type*) (n : ℕ) : Type _ := Fin (n + 1) → R

namespace DetFilippov
section Structure
variable (R : Type*) (n : ℕ) [CommRing R]

/-- Additive group structure on `DetFilippov R n`. -/
instance : AddCommGroup (DetFilippov R n) := inferInstanceAs (AddCommGroup (Fin (n + 1) → R))

/-- `R`-module structure on `DetFilippov R n`. -/
instance : Module R (DetFilippov R n) := inferInstanceAs (Module R (Fin (n + 1) → R))

/-- `DetFilippov R n` is a free `R`-module. -/
instance : Module.Free R (DetFilippov R n) := inferInstanceAs (Module.Free R (Fin (n + 1) → R))

/-- `DetFilippov R n` is a finitely generated `R`-module. -/
instance : Module.Finite R (DetFilippov R n) := inferInstanceAs (Module.Finite R (Fin (n + 1) → R))

/-- Nontriviality of `DetFilippov R n` over a nontrivial base ring `R`. -/
instance [Nontrivial R] : Nontrivial (DetFilippov R n) :=
  inferInstanceAs (Nontrivial (Fin (n + 1) → R))

/-- Canonical `R`-linear equivalence from `Fin (n + 1) → R` to `DetFilippov R n`. -/
def ofPi : (Fin (n + 1) → R) ≃ₗ[R] DetFilippov R n := LinearEquiv.refl R (Fin (n + 1) → R)

/-- Canonical `R`-linear coordinate equivalence from `DetFilippov R n` to `Fin (n + 1) → R`. -/
def toPi : DetFilippov R n ≃ₗ[R] (Fin (n + 1) → R) := LinearEquiv.refl R (Fin (n + 1) → R)

@[simp, grind =] theorem toPi_ofPi (v : Fin (n + 1) → R) : toPi R n (ofPi R n v) = v := rfl

@[simp, grind =] theorem ofPi_toPi (v : DetFilippov R n) : ofPi R n (toPi R n v) = v := rfl

/-- Standard coordinate basis of `DetFilippov R n` of rank `n + 1`. -/
noncomputable def basis : Module.Basis (Fin (n + 1)) R (DetFilippov R n) :=
  (Pi.basisFun R (Fin (n + 1))).map (ofPi R n)

@[simp] theorem finrank [StrongRankCondition R] : Module.finrank R (DetFilippov R n) = n + 1 := by
  rw [(toPi R n).finrank_eq, Module.finrank_fin_fun]

/-- Canonical `FilippovAlgebra R n (DetFilippov R n)` instance given by `detBracket R n`. -/
instance instFilippovAlgebra : FilippovAlgebra R n (DetFilippov R n) where
  bracket := FilippovAlgebra.detBracket R n
  filippov_top := FilippovAlgebra.detBracket_filippov R n

@[simp, grind =] theorem toPi_bracket (x : Fin n → DetFilippov R n) :
    toPi R n (FilippovAlgebra.bracket R x) = FilippovAlgebra.detBracket R n (toPi R n ∘ x) := rfl

@[simp, grind =] theorem bracket_ofPi (x : Fin n → Fin (n + 1) → R) :
    FilippovAlgebra.bracket R (ofPi R n ∘ x) = ofPi R n (FilippovAlgebra.detBracket R n x) := rfl

/-- Over any nontrivial commutative ring `R`, `DetFilippov R n` is non-abelian: its `n`-ary bracket
is non-zero (witnessed on the first `n` standard basis vectors, whose last entry is `(-1)^n`). -/
theorem exists_bracket_ne_zero [Nontrivial R] :
    ∃ x : Fin n → DetFilippov R n, FilippovAlgebra.bracket R x ≠ 0 := by
  refine ⟨fun i ↦ ofPi R n (Pi.single i.castSucc 1), fun h ↦ ?_⟩
  have hlast := congrArg (fun v ↦ toPi R n v (Fin.last n)) h
  simp only [map_zero, Pi.zero_apply, toPi_bracket, Function.comp_def, toPi_ofPi,
    FilippovAlgebra.detBracket_apply, Fin.val_last, Fin.succAbove_last] at hlast
  have hone : (Matrix.of fun (i j : Fin n) ↦ (Pi.single i.castSucc (1 : R) : Fin (n + 1) → R)
      j.castSucc) = (1 : Matrix (Fin n) (Fin n) R) := by
    ext i j; simp [Matrix.one_apply, Pi.single_apply, Fin.castSucc_inj, eq_comm]
  rw [hone, Matrix.det_one, mul_one] at hlast
  exact (isUnit_one.neg.pow n).ne_zero hlast
end Structure
end DetFilippov
end Algebra
