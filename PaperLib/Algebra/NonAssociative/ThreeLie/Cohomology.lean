module

public import PaperLib.Algebra.NonAssociative.ThreeLie.Basic
public import PaperLib.Algebra.NonAssociative.Leibniz.Bimodule
public import PaperLib.Topology.LeibnizCohomology.CochainComplex.Cohomology
public import Mathlib.LinearAlgebra.Multilinear.Curry

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Cohomology of 3-Lie Algebras

This module develops the Daletskii–Takhtajan–Loday–Pirashvili cohomology theory of Filippov 3-Lie
algebras over an arbitrary commutative ring `R`:

1. **Daletskii–Takhtajan left Leibniz algebra on `⋀[R]^2 L`**:
   wrapping `⋀[R]^2 L` as `ThreeLie.WedgeLeibniz R L`, we construct the left Leibniz `R`-algebra
   structure `⁅x ∧ y, u ∧ v⁆ = ⦃x, y, u⦄ ∧ v + u ∧ ⦃x, y, v⦄` via the universal property of the
   second exterior power (`exteriorPower.alternatingMapLinearEquiv`) and connect it to inner
   derivations via `ThreeLie.WedgeLeibniz.adLeibnizHom`.
2. **Kasymov Hom-bimodule `Rep.homLeibnizBimodule`**:
   for any Kasymov representation `ρ : ThreeLie.Rep R L V`, we equip `L →ₗ[R] V` with a
   `LeibnizBimodule R (WedgeLeibniz R L) (L →ₗ[R] V)` structure whose left action is
   `((x ∧ y) · φ)(z) = ρ.act x y (φ z) - φ ⦃x, y, z⦄` and whose right action is
   `(φ · (x ∧ y))(z) = -(ρ.act x y (φ z) + ρ.act y z (φ x) + ρ.act z x (φ y) - φ ⦃x, y, z⦄)`,
   establishing all three Leibniz bimodule axioms from Filippov's fundamental identity and
   Kasymov's two representation identities.
3. **3-Lie cochain complex and cohomology**:
   on `ThreeLie.Cochain R L V k := MultilinearMap R (fun _ : Fin k ↦ ⋀[R]^2 L) (L →ₗ[R] V)`
   (representing `(k + 1)`-cochains for `k ≥ 0`), we transport the Loday–Pirashvili coboundary to
   `ThreeLie.Cochain.d`, prove the explicit all-degree evaluation formula `d_apply_ιMulti` as well
   as degree-`0` and degree-`1` coboundary formulas and square-zero law `d ∘ₗ d = 0`, and package
   cocycles, coboundaries, concrete cohomology `ThreeLie.Cohomology R L V ρ k`, and the categorical
   complex `ThreeLie.cochainComplex`.

## Main declarations

- `ThreeLie.WedgeLeibniz`, `ThreeLie.WedgeLeibniz.toExterior`, `ThreeLie.WedgeLeibniz.ι`,
  `ThreeLie.WedgeLeibniz.ι_def`:
  exterior-square carrier with `LeftLeibnizRing` and `LeftLeibnizAlgebra R` instances.
- `ThreeLie.Rep.homLeibnizBimodule`: Leibniz bimodule structure on `L →ₗ[R] V` over
  `WedgeLeibniz R L`.
- `ThreeLie.Cochain`, `ThreeLie.Cochain.d`, `ThreeLie.Cochain.d_apply_ιMulti`,
  `ThreeLie.Cochain.d_zero_apply`, `ThreeLie.Cochain.d_one_apply`, `ThreeLie.Cochain.d_comp_d`,
  `ThreeLie.cochainComplex`, `ThreeLie.cocycles`, `ThreeLie.coboundaries`,
  `ThreeLie.Cohomology`, `ThreeLie.mkCohomology`: cochain complex and cohomology modules of a
  3-Lie algebra with coefficients in a representation.

## References

* Shuai Hou, Yunhe Sheng, *Twisted Rota-Baxter operators on 3-Lie algebras and NS-3-Lie
  algebras*, arXiv:2107.13950 (2021) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory

universe u v w

namespace ThreeLie

/-! ### 1. Daletskii–Takhtajan left Leibniz algebra on `⋀[R]^2 L` -/

section ExteriorHelpers

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

private lemma update_cons2_zero {M : Type*} (a b c : M) :
    Function.update ![a, b] 0 c = ![c, b] := by ext i; fin_cases i <;> rfl

private lemma update_cons2_one {M : Type*} (a b c : M) :
    Function.update ![a, b] 1 c = ![a, c] := by ext i; fin_cases i <;> rfl

private lemma update_cons3_zero' {M : Type*} (a b c d : M) :
    Function.update ![a, b, c] 0 d = ![d, b, c] := by ext i; fin_cases i <;> rfl

private lemma update_cons3_one' {M : Type*} (a b c d : M) :
    Function.update ![a, b, c] 1 d = ![a, d, c] := by ext i; fin_cases i <;> rfl

private lemma update_cons3_two' {M : Type*} (a b c d : M) :
    Function.update ![a, b, c] 2 d = ![a, b, d] := by ext i; fin_cases i <;> rfl

private lemma ιMulti2_self (x : L) : exteriorPower.ιMulti R 2 ![x, x] = 0 :=
  (exteriorPower.ιMulti R 2).map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

private lemma ιMulti2_add_left (x₁ x₂ y : L) :
    exteriorPower.ιMulti R 2 ![x₁ + x₂, y] =
      exteriorPower.ιMulti R 2 ![x₁, y] + exteriorPower.ιMulti R 2 ![x₂, y] := by
  have h := (exteriorPower.ιMulti R 2).map_update_add ![x₁, y] 0 x₁ x₂
  rwa [update_cons2_zero, update_cons2_zero, update_cons2_zero] at h

private lemma ιMulti2_add_right (x y₁ y₂ : L) :
    exteriorPower.ιMulti R 2 ![x, y₁ + y₂] =
      exteriorPower.ιMulti R 2 ![x, y₁] + exteriorPower.ιMulti R 2 ![x, y₂] := by
  have h := (exteriorPower.ιMulti R 2).map_update_add ![x, y₁] 1 y₁ y₂
  rwa [update_cons2_one, update_cons2_one, update_cons2_one] at h

private lemma ιMulti2_smul_left (r : R) (x y : L) :
    exteriorPower.ιMulti R 2 ![r • x, y] = r • exteriorPower.ιMulti R 2 ![x, y] := by
  have h := (exteriorPower.ιMulti R 2).map_update_smul ![x, y] 0 r x
  rwa [update_cons2_zero, update_cons2_zero] at h

private lemma ιMulti2_smul_right (r : R) (x y : L) :
    exteriorPower.ιMulti R 2 ![x, r • y] = r • exteriorPower.ιMulti R 2 ![x, y] := by
  have h := (exteriorPower.ιMulti R 2).map_update_smul ![x, y] 1 r y
  rwa [update_cons2_one, update_cons2_one] at h

private lemma ιMulti2_swap (x y : L) :
    exteriorPower.ιMulti R 2 ![x, y] = -exteriorPower.ιMulti R 2 ![y, x] := by
  have h := ιMulti2_self (R := R) (x + y)
  rw [ιMulti2_add_left, ιMulti2_add_right, ιMulti2_add_right,
    ιMulti2_self, ιMulti2_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma ιMulti2_add_swap (x y : L) :
    exteriorPower.ιMulti R 2 ![x, y] + exteriorPower.ιMulti R 2 ![y, x] = 0 := by
  rw [ιMulti2_swap x y, neg_add_cancel]

/-- Universal lift of a diagonal-vanishing `R`-bilinear map `B : L →ₗ[R] L →ₗ[R] N` to
`⋀[R]^2 L →ₗ[R] N`. -/
private noncomputable def liftExterior2 {N : Type*} [AddCommGroup N] [Module R N]
    (B : L →ₗ[R] L →ₗ[R] N) (hdiag : ∀ x : L, B x x = 0) : ⋀[R]^2 L →ₗ[R] N :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v ↦ B (v 0) (v 1)
      map_update_add' := by
        intro dec v i x y
        have hdec : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
        subst hdec
        fin_cases i <;> simp [map_add]
      map_update_smul' := by
        intro dec v i r x
        have hdec : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
        subst hdec
        fin_cases i <;> simp
      map_eq_zero_of_eq' := fun v i j h hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact (congrArg (B · (v 1)) h).trans (hdiag (v 1))
        · exact (congrArg (B (v 0) ·) h).trans (hdiag (v 0))
        · exact absurd rfl hij }

private lemma liftExterior2_ιMulti {N : Type*} [AddCommGroup N] [Module R N]
    (B : L →ₗ[R] L →ₗ[R] N) (hdiag : ∀ x : L, B x x = 0) (x y : L) :
    liftExterior2 B hdiag (exteriorPower.ιMulti R 2 ![x, y]) = B x y := by
  dsimp [liftExterior2]
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma exterior2_ext {N : Type*} [AddCommGroup N] [Module R N]
    {f g : ⋀[R]^2 L →ₗ[R] N}
    (h : ∀ x y : L, f (exteriorPower.ιMulti R 2 ![x, y]) =
      g (exteriorPower.ιMulti R 2 ![x, y])) : f = g := by
  apply exteriorPower.linearMap_ext
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply, hv]
  exact h (v 0) (v 1)

/-- Induced `R`-linear endomorphism of `⋀[R]^2 L` acting on `u ∧ v` by `D u ∧ v + u ∧ D v`. -/
private noncomputable def derivExteriorLM : (L →ₗ[R] L) →ₗ[R] (⋀[R]^2 L →ₗ[R] ⋀[R]^2 L) where
  toFun D := liftExterior2
    (LinearMap.mk₂ R
      (fun u v ↦ exteriorPower.ιMulti R 2 ![D u, v] + exteriorPower.ιMulti R 2 ![u, D v])
      (fun u₁ u₂ v ↦ by simp only [map_add, ιMulti2_add_left]; abel)
      (fun r u v ↦ by simp [map_smul, ιMulti2_smul_left, smul_add])
      (fun u v₁ v₂ ↦ by simp only [map_add, ιMulti2_add_right]; abel)
      (fun r u v ↦ by simp [map_smul, ιMulti2_smul_right, smul_add]))
    (fun x ↦ by simp [ιMulti2_add_swap])
  map_add' D₁ D₂ := exterior2_ext fun u v ↦ by
    simp only [LinearMap.add_apply, liftExterior2_ιMulti, LinearMap.mk₂_apply,
      ιMulti2_add_left, ιMulti2_add_right]
    abel
  map_smul' r D := exterior2_ext fun u v ↦ by
    simp only [RingHom.id_apply, LinearMap.smul_apply, liftExterior2_ιMulti, LinearMap.mk₂_apply,
      ιMulti2_smul_left, ιMulti2_smul_right, smul_add]

private lemma derivExteriorLM_ιMulti (D : L →ₗ[R] L) (u v : L) :
    derivExteriorLM D (exteriorPower.ιMulti R 2 ![u, v]) =
      exteriorPower.ιMulti R 2 ![D u, v] + exteriorPower.ιMulti R 2 ![u, D v] := by
  dsimp [derivExteriorLM]
  rw [liftExterior2_ιMulti, LinearMap.mk₂_apply]

private lemma derivExteriorLM_comm (D₁ D₂ : L →ₗ[R] L) :
    (derivExteriorLM D₁).comp (derivExteriorLM D₂) -
      (derivExteriorLM D₂).comp (derivExteriorLM D₁) =
      derivExteriorLM (D₁.comp D₂ - D₂.comp D₁) :=
  exterior2_ext fun u v ↦ by
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.comp_apply]
    simp only [derivExteriorLM_ιMulti, map_add, LinearMap.comp_apply]
    abel

end ExteriorHelpers

/-- Single-field wrapper around the exterior square `⋀[R]^2 L`, carrying the Daletskii–Takhtajan
left Leibniz `R`-algebra structure `⁅x ∧ y, u ∧ v⁆ = ⦃x, y, u⦄ ∧ v + u ∧ ⦃x, y, v⦄` when `L` is a
3-Lie `R`-algebra. -/
structure WedgeLeibniz (R : Type u) (L : Type v)
    [CommRing R] [AddCommGroup L] [Module R L] where
  /-- Underlying element of the second exterior power `⋀[R]^2 L`. -/
  val : ⋀[R]^2 L

namespace WedgeLeibniz

/-- Two elements of `WedgeLeibniz R L` are equal if their underlying exterior elements coincide. -/
@[ext] theorem ext {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
    {x y : WedgeLeibniz R L} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

section ModuleStructure

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

instance instZero : Zero (WedgeLeibniz R L) := ⟨⟨0⟩⟩

instance instAdd : Add (WedgeLeibniz R L) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance instNeg : Neg (WedgeLeibniz R L) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance instSub : Sub (WedgeLeibniz R L) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance instSMulNat : SMul ℕ (WedgeLeibniz R L) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance instSMulInt : SMul ℤ (WedgeLeibniz R L) := ⟨fun k x ↦ ⟨k • x.val⟩⟩

instance instSMul : SMul R (WedgeLeibniz R L) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

instance instInhabited : Inhabited (WedgeLeibniz R L) := ⟨0⟩

/-- Injectivity of `WedgeLeibniz.val`. -/
theorem val_injective : Function.Injective (val : WedgeLeibniz R L → ⋀[R]^2 L) :=
  fun _ _ h ↦ ext h

instance instAddCommGroup : AddCommGroup (WedgeLeibniz R L) :=
  val_injective.addCommGroup val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module R (WedgeLeibniz R L) :=
  val_injective.module R
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

@[simp] theorem zero_val : (0 : WedgeLeibniz R L).val = 0 := by rfl

@[simp] theorem add_val (x y : WedgeLeibniz R L) : (x + y).val = x.val + y.val := by rfl

@[simp] theorem neg_val (x : WedgeLeibniz R L) : (-x).val = -x.val := by rfl

@[simp] theorem sub_val (x y : WedgeLeibniz R L) : (x - y).val = x.val - y.val := by rfl

@[simp] theorem smul_val (r : R) (x : WedgeLeibniz R L) : (r • x).val = r • x.val := by rfl

@[simp] theorem mk_zero : (⟨0⟩ : WedgeLeibniz R L) = 0 := by rfl

@[simp] theorem mk_add (a b : ⋀[R]^2 L) : (⟨a + b⟩ : WedgeLeibniz R L) = ⟨a⟩ + ⟨b⟩ := by rfl

@[simp] theorem mk_neg (a : ⋀[R]^2 L) : (⟨-a⟩ : WedgeLeibniz R L) = -⟨a⟩ := by rfl

@[simp] theorem mk_sub (a b : ⋀[R]^2 L) : (⟨a - b⟩ : WedgeLeibniz R L) = ⟨a⟩ - ⟨b⟩ := by rfl

@[simp] theorem mk_smul (r : R) (a : ⋀[R]^2 L) : (⟨r • a⟩ : WedgeLeibniz R L) = r • ⟨a⟩ := by rfl

/-- Canonical `R`-linear equivalence identifying `WedgeLeibniz R L` with `⋀[R]^2 L`. -/
def toExterior : WedgeLeibniz R L ≃ₗ[R] ⋀[R]^2 L where
  toFun := val
  invFun := mk
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =] theorem toExterior_apply (w : WedgeLeibniz R L) : toExterior w = w.val := by rfl

@[simp, grind =] theorem toExterior_symm_val (η : ⋀[R]^2 L) :
    (toExterior.symm η : WedgeLeibniz R L).val = η := by rfl

theorem toExterior_symm_eq_mk (η : ⋀[R]^2 L) :
    (toExterior.symm η : WedgeLeibniz R L) = ⟨η⟩ := by rfl

variable (R) in
/-- Elementary wedge `x ∧ y` in `WedgeLeibniz R L`, wrapping `exteriorPower.ιMulti R 2 ![x, y]`. -/
def ι (x y : L) : WedgeLeibniz R L := ⟨exteriorPower.ιMulti R 2 ![x, y]⟩

theorem ι_def (x y : L) : ι R x y = ⟨exteriorPower.ιMulti R 2 ![x, y]⟩ := by rfl

@[simp, grind =] theorem ι_val (x y : L) :
    (ι R x y).val = exteriorPower.ιMulti R 2 ![x, y] := by rfl

theorem toExterior_ι (x y : L) :
    toExterior (ι R x y) = exteriorPower.ιMulti R 2 ![x, y] := by rfl

@[simp, grind =] theorem ι_self (x : L) : ι R x x = 0 := ext (ιMulti2_self x)

@[simp] theorem ι_add_left (x₁ x₂ y : L) : ι R (x₁ + x₂) y = ι R x₁ y + ι R x₂ y :=
  ext (ιMulti2_add_left x₁ x₂ y)

@[simp] theorem ι_add_right (x y₁ y₂ : L) : ι R x (y₁ + y₂) = ι R x y₁ + ι R x y₂ :=
  ext (ιMulti2_add_right x y₁ y₂)

@[simp] theorem ι_smul_left (r : R) (x y : L) : ι R (r • x) y = r • ι R x y :=
  ext (ιMulti2_smul_left r x y)

@[simp] theorem ι_smul_right (r : R) (x y : L) : ι R x (r • y) = r • ι R x y :=
  ext (ιMulti2_smul_right r x y)

@[simp] theorem ι_zero_left (y : L) : ι R (0 : L) y = 0 := by
  rw [← zero_smul R (0 : L), ι_smul_left, zero_smul]

@[simp] theorem ι_zero_right (x : L) : ι R x (0 : L) = 0 := by
  rw [← zero_smul R (0 : L), ι_smul_right, zero_smul]

@[simp] theorem ι_neg_left (x y : L) : ι R (-x) y = -ι R x y := by
  rw [← neg_one_smul R x, ι_smul_left, neg_one_smul]

@[simp] theorem ι_neg_right (x y : L) : ι R x (-y) = -ι R x y := by
  rw [← neg_one_smul R y, ι_smul_right, neg_one_smul]

theorem ι_swap (x y : L) : ι R x y = -ι R y x := ext (ιMulti2_swap x y)

/-- Two `R`-linear maps out of `WedgeLeibniz R L` coincide if they agree on all elementary wedges
`WedgeLeibniz.ι R x y`. -/
theorem linearMap_ext {N : Type w} [AddCommGroup N] [Module R N]
    {f g : WedgeLeibniz R L →ₗ[R] N}
    (h : ∀ x y : L, f (ι R x y) = g (ι R x y)) : f = g := by
  suffices f.comp toExterior.symm.toLinearMap = g.comp toExterior.symm.toLinearMap by
    ext w; exact LinearMap.congr_fun this w.val
  exact exterior2_ext h

private lemma linearMap_ext₂ {N : Type w} [AddCommGroup N] [Module R N]
    {f g : WedgeLeibniz R L →ₗ[R] WedgeLeibniz R L →ₗ[R] N}
    (h : ∀ x₁ x₂ y₁ y₂ : L,
      f (ι R x₁ x₂) (ι R y₁ y₂) = g (ι R x₁ x₂) (ι R y₁ y₂)) : f = g :=
  linearMap_ext fun x₁ x₂ ↦ linearMap_ext (h x₁ x₂)

end ModuleStructure

section LeibnizStructure

variable {R : Type u} {L : Type v} [CommRing R] [Ring L] [Algebra R L]

/-- Induced `R`-bilinear bracket on `⋀[R]^2 L` sending `(x ∧ y, u ∧ v)` to
`⦃x, y, u⦄ ∧ v + u ∧ ⦃x, y, v⦄`. -/
noncomputable def exteriorBracket : ⋀[R]^2 L →ₗ[R] ⋀[R]^2 L →ₗ[R] ⋀[R]^2 L :=
  derivExteriorLM.comp (Algebra.bracketWedge R L)

@[simp] theorem exteriorBracket_ιMulti (x y u v : L) :
    exteriorBracket (exteriorPower.ιMulti R 2 ![x, y]) (exteriorPower.ιMulti R 2 ![u, v]) =
      exteriorPower.ιMulti R 2 ![⦃x, y, u⦄, v] +
        exteriorPower.ιMulti R 2 ![u, ⦃x, y, v⦄] := by
  dsimp [exteriorBracket]
  rw [derivExteriorLM_ιMulti, Algebra.bracketWedge_ιMulti, Algebra.bracketWedge_ιMulti]

private lemma bracketWedge_exteriorBracket (α β : ⋀[R]^2 L) :
    Algebra.bracketWedge R L (exteriorBracket α β) =
      (Algebra.bracketWedge R L α).comp (Algebra.bracketWedge R L β) -
        (Algebra.bracketWedge R L β).comp (Algebra.bracketWedge R L α) := by
  let lhs : ⋀[R]^2 L →ₗ[R] ⋀[R]^2 L →ₗ[R] L →ₗ[R] L :=
    LinearMap.mk₂ R (fun a b ↦ Algebra.bracketWedge R L (exteriorBracket a b))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let rhs : ⋀[R]^2 L →ₗ[R] ⋀[R]^2 L →ₗ[R] L →ₗ[R] L :=
    LinearMap.mk₂ R
      (fun a b ↦
        (Algebra.bracketWedge R L a).comp (Algebra.bracketWedge R L b) -
          (Algebra.bracketWedge R L b).comp (Algebra.bracketWedge R L a))
      (fun _ _ _ ↦ by ext z; simp [sub_add_sub_comm])
      (fun _ _ _ ↦ by ext z; simp [smul_sub])
      (fun _ _ _ ↦ by ext z; simp [sub_add_sub_comm])
      (fun _ _ _ ↦ by ext z; simp [smul_sub])
  suffices lhs = rhs from LinearMap.congr_fun (LinearMap.congr_fun this α) β
  refine exterior2_ext fun x₁ x₂ ↦ exterior2_ext fun y₁ y₂ ↦ LinearMap.ext fun z ↦ ?_
  simp only [lhs, rhs, LinearMap.mk₂_apply, exteriorBracket_ιMulti, map_add, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, Algebra.bracketWedge_ιMulti,
    Ring.fundamental_identity x₁ x₂ y₁ y₂ z]
  abel

/-- Daletskii–Takhtajan bracket on `WedgeLeibniz R L`. -/
noncomputable instance instBracket : Bracket (WedgeLeibniz R L) (WedgeLeibniz R L) where
  bracket x y := ⟨exteriorBracket x.val y.val⟩

theorem bracket_val (x y : WedgeLeibniz R L) : ⁅x, y⁆.val = exteriorBracket x.val y.val := by rfl

/-- Left Leibniz ring structure on `WedgeLeibniz R L` induced by a 3-Lie algebra `L`. -/
noncomputable instance instLeftLeibnizRing : LeftLeibnizRing (WedgeLeibniz R L) where
  add_lie x y z := by apply ext; simp [bracket_val]
  lie_add x y z := by apply ext; simp [bracket_val]
  leibniz_lie x y z := by
    apply ext
    simp only [bracket_val, add_val]
    have hbr : exteriorBracket (exteriorBracket x.val y.val) z.val =
        derivExteriorLM
          ((Algebra.bracketWedge R L x.val).comp (Algebra.bracketWedge R L y.val) -
            (Algebra.bracketWedge R L y.val).comp (Algebra.bracketWedge R L x.val)) z.val := by
      change derivExteriorLM (Algebra.bracketWedge R L (exteriorBracket x.val y.val)) z.val = _
      rw [bracketWedge_exteriorBracket]
    have hcomm := LinearMap.congr_fun
      (derivExteriorLM_comm (Algebra.bracketWedge R L x.val) (Algebra.bracketWedge R L y.val))
      z.val
    rw [hbr, ← hcomm]
    dsimp only [exteriorBracket, LinearMap.comp_apply, LinearMap.sub_apply]
    abel

/-- Left Leibniz `R`-algebra structure on `WedgeLeibniz R L` induced by a 3-Lie `R`-algebra `L`. -/
noncomputable instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra R (WedgeLeibniz R L) where
  smul_lie r x y := by apply ext; simp [bracket_val]
  lie_smul r x y := by apply ext; simp [bracket_val]

/-- Explicit bracket formula on elementary wedges `WedgeLeibniz.ι R x y`. -/
@[simp, grind =] theorem bracket_ι (x y u v : L) :
    ⁅ι R x y, ι R u v⁆ = ι R ⦃x, y, u⦄ v + ι R u ⦃x, y, v⦄ := by
  exact ext (exteriorBracket_ιMulti x y u v)

/-- Explicit bracket formula on `WedgeLeibniz.mk (exteriorPower.ιMulti R 2 ![x, y])`. -/
@[simp, grind =] theorem bracket_mk_ιMulti (x y u v : L) :
    ⁅WedgeLeibniz.mk (exteriorPower.ιMulti R 2 ![x, y]),
      WedgeLeibniz.mk (exteriorPower.ιMulti R 2 ![u, v])⁆ =
      WedgeLeibniz.mk (exteriorPower.ιMulti R 2 ![⦃x, y, u⦄, v]) +
        WedgeLeibniz.mk (exteriorPower.ιMulti R 2 ![u, ⦃x, y, v⦄]) := by
  exact ext (exteriorBracket_ιMulti x y u v)

/-- Explicit bracket formula on `toExterior.symm (exteriorPower.ιMulti R 2 ![x, y])`. -/
@[simp, grind =] theorem bracket_symm_ιMulti (x y u v : L) :
    ⁅(toExterior.symm (exteriorPower.ιMulti R 2 ![x, y]) : WedgeLeibniz R L),
      toExterior.symm (exteriorPower.ιMulti R 2 ![u, v])⁆ =
      toExterior.symm (exteriorPower.ιMulti R 2 ![⦃x, y, u⦄, v]) +
        toExterior.symm (exteriorPower.ιMulti R 2 ![u, ⦃x, y, v⦄]) := by
  exact ext (exteriorBracket_ιMulti x y u v)

/-- Underlying exterior-square formula for the bracket of two elementary wedges. -/
theorem toExterior_bracket_symm_ιMulti (x y u v : L) :
    toExterior
      ⁅(toExterior.symm (exteriorPower.ιMulti R 2 ![x, y]) : WedgeLeibniz R L),
        toExterior.symm (exteriorPower.ιMulti R 2 ![u, v])⁆ =
      exteriorPower.ιMulti R 2 ![⦃x, y, u⦄, v] +
        exteriorPower.ιMulti R 2 ![u, ⦃x, y, v⦄] := by
  change exteriorBracket _ _ = _
  exact exteriorBracket_ιMulti x y u v

variable (R L) in
/-- Canonical left Leibniz homomorphism from `WedgeLeibniz R L` to the Lie algebra of derivations
`ThreeLie.Derivation R L`, sending `x ∧ y` to `Derivation.ad R L x y`. -/
noncomputable def adLeibnizHom : LeibnizHom R (WedgeLeibniz R L) (Derivation R L) where
  toLinearMap := (Derivation.adWedge R L).comp toExterior.toLinearMap
  map_lie' α β := by
    let lhs : WedgeLeibniz R L →ₗ[R] WedgeLeibniz R L →ₗ[R] Derivation R L :=
      LinearMap.mk₂ R (fun a b ↦ Derivation.adWedge R L ⁅a, b⁆.val)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    let rhs : WedgeLeibniz R L →ₗ[R] WedgeLeibniz R L →ₗ[R] Derivation R L :=
      LinearMap.mk₂ R
        (fun a b ↦ ⁅Derivation.adWedge R L a.val, Derivation.adWedge R L b.val⁆)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    suffices lhs = rhs from LinearMap.congr_fun (LinearMap.congr_fun this α) β
    refine linearMap_ext₂ fun x₁ x₂ y₁ y₂ ↦ Derivation.ext fun z ↦ ?_
    simp only [lhs, rhs, LinearMap.mk₂_apply, bracket_ι, add_val, map_add, Derivation.coe_add,
      Pi.add_apply, ι_val, Derivation.adWedge_ιMulti, Derivation.bracket_apply,
      Derivation.ad_apply, Ring.fundamental_identity x₁ x₂ y₁ y₂ z]
    abel

@[simp] theorem adLeibnizHom_ι (x y : L) :
    adLeibnizHom R L (ι R x y) = Derivation.ad R L x y := by
  change Derivation.adWedge R L (exteriorPower.ιMulti R 2 ![x, y]) = Derivation.ad R L x y
  exact Derivation.adWedge_ιMulti x y

end LeibnizStructure

end WedgeLeibniz

/-! ### 2. Kasymov Hom-bimodule `Rep.homLeibnizBimodule` -/

namespace Rep

section HomBimodule

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [Ring L] [Algebra R L] [AddCommGroup V] [Module R V]

private def homLactEnd (ρ : Rep R L V) (x y : L) : (L →ₗ[R] V) →ₗ[R] (L →ₗ[R] V) where
  toFun φ :=
    { toFun := fun z ↦ ρ.act x y (φ z) - φ ⦃x, y, z⦄
      map_add' := fun z₁ z₂ ↦ by simp [Ring.bracket_add_right, sub_add_sub_comm]
      map_smul' := fun r z ↦ by simp [smul_sub] }
  map_add' φ₁ φ₂ := by ext z; simp [sub_add_sub_comm]
  map_smul' r φ := by ext z; simp [smul_sub]

private def homSymEnd (ρ : Rep R L V) (x y : L) : (L →ₗ[R] V) →ₗ[R] (L →ₗ[R] V) where
  toFun φ :=
    { toFun := fun z ↦ -(ρ.act y z (φ x) + ρ.act z x (φ y))
      map_add' := fun z₁ z₂ ↦ by
        simp only [ρ.act_add_right, ρ.act_add_left, LinearMap.add_apply]; abel
      map_smul' := fun r z ↦ by simp [smul_add] }
  map_add' φ₁ φ₂ := by
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    abel
  map_smul' r φ := by ext z; simp [smul_add]

/-- Induced `R`-bilinear left action `WedgeLeibniz R L →ₗ[R] (L →ₗ[R] V) →ₗ[R] (L →ₗ[R] V)`. -/
noncomputable def homLact (ρ : Rep R L V) :
    WedgeLeibniz R L →ₗ[R] (L →ₗ[R] V) →ₗ[R] (L →ₗ[R] V) :=
  (liftExterior2
    (LinearMap.mk₂ R (homLactEnd ρ)
      (fun x₁ x₂ y ↦ by
        ext φ z; simp only [homLactEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          ρ.act_add_left, Ring.add_bracket, map_add]; abel)
      (fun r x y ↦ by ext φ z; simp [homLactEnd, smul_sub])
      (fun x y₁ y₂ ↦ by
        ext φ z; simp only [homLactEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          ρ.act_add_right, Ring.bracket_add_mid, map_add]; abel)
      (fun r x y ↦ by ext φ z; simp [homLactEnd, smul_sub]))
    (fun x ↦ by ext φ z; simp [homLactEnd, Ring.bracket_self_left])).comp
      WedgeLeibniz.toExterior.toLinearMap

/-- Symmetrized action `WedgeLeibniz R L →ₗ[R] (L →ₗ[R] V) →ₗ[R] (L →ₗ[R] V)` sending `x ∧ y` and
`φ` to `z ↦ -(ρ.act y z (φ x) + ρ.act z x (φ y))`. -/
noncomputable def homSym (ρ : Rep R L V) :
    WedgeLeibniz R L →ₗ[R] (L →ₗ[R] V) →ₗ[R] (L →ₗ[R] V) :=
  (liftExterior2
    (LinearMap.mk₂ R (homSymEnd ρ)
      (fun x₁ x₂ y ↦ by
        ext φ z; simp only [homSymEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          ρ.act_add_right, map_add]; abel)
      (fun r x y ↦ by ext φ z; simp [homSymEnd, smul_add])
      (fun x y₁ y₂ ↦ by
        ext φ z; simp only [homSymEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          ρ.act_add_left, map_add]; abel)
      (fun r x y ↦ by ext φ z; simp [homSymEnd, smul_add]))
    (fun x ↦ by
      ext φ z
      simp [homSymEnd, ρ.act_swap x z])).comp WedgeLeibniz.toExterior.toLinearMap

private lemma homLact_ι (ρ : Rep R L V) (x y : L) (φ : L →ₗ[R] V) (z : L) :
    homLact ρ (WedgeLeibniz.ι R x y) φ z = ρ.act x y (φ z) - φ ⦃x, y, z⦄ := by
  dsimp [homLact]
  rw [WedgeLeibniz.toExterior_ι, liftExterior2_ιMulti, LinearMap.mk₂_apply]
  rfl

private lemma homSym_ι (ρ : Rep R L V) (x y : L) (φ : L →ₗ[R] V) (z : L) :
    homSym ρ (WedgeLeibniz.ι R x y) φ z = -(ρ.act y z (φ x) + ρ.act z x (φ y)) := by
  dsimp [homSym]
  rw [WedgeLeibniz.toExterior_ι, liftExterior2_ιMulti, LinearMap.mk₂_apply]
  rfl

private lemma homLact_lact (ρ : Rep R L V) (α β : WedgeLeibniz R L) (φ : L →ₗ[R] V) :
    homLact ρ α (homLact ρ β φ) =
      homLact ρ ⁅α, β⁆ φ + homLact ρ β (homLact ρ α φ) := by
  let lhs : WedgeLeibniz R L →ₗ[R] WedgeLeibniz R L →ₗ[R] (L →ₗ[R] V) :=
    LinearMap.mk₂ R (fun a b ↦ homLact ρ a (homLact ρ b φ))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let rhs : WedgeLeibniz R L →ₗ[R] WedgeLeibniz R L →ₗ[R] (L →ₗ[R] V) :=
    LinearMap.mk₂ R (fun a b ↦ homLact ρ ⁅a, b⁆ φ + homLact ρ b (homLact ρ a φ))
      (fun _ _ _ ↦ by ext z; simp only [LeftLeibnizRing.add_lie, map_add,
        LinearMap.add_apply]; abel)
      (fun _ _ _ ↦ by ext z; simp [smul_add])
      (fun _ _ _ ↦ by ext z; simp only [LeftLeibnizRing.lie_add, map_add,
        LinearMap.add_apply]; abel)
      (fun _ _ _ ↦ by ext z; simp [smul_add])
  suffices lhs = rhs from LinearMap.congr_fun (LinearMap.congr_fun this α) β
  refine WedgeLeibniz.linearMap_ext₂ fun x₁ x₂ y₁ y₂ ↦ LinearMap.ext fun z ↦ ?_
  simp only [lhs, rhs, LinearMap.mk₂_apply, WedgeLeibniz.bracket_ι, map_add, LinearMap.add_apply,
    homLact_ι, map_sub]
  have hlie := eq_add_of_sub_eq (ρ.act_act_sub x₁ x₂ y₁ y₂ (φ z))
  have hfi := congrArg φ (Ring.fundamental_identity x₁ x₂ y₁ y₂ z)
  simp only [map_add] at hfi
  rw [hlie, hfi]
  abel

private lemma homLact_sym (ρ : Rep R L V) (α β : WedgeLeibniz R L) (φ : L →ₗ[R] V) :
    homLact ρ α (homSym ρ β φ) =
      homSym ρ β (homLact ρ α φ) + homSym ρ ⁅α, β⁆ φ := by
  let lhs : WedgeLeibniz R L →ₗ[R] WedgeLeibniz R L →ₗ[R] (L →ₗ[R] V) :=
    LinearMap.mk₂ R (fun a b ↦ homLact ρ a (homSym ρ b φ))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let rhs : WedgeLeibniz R L →ₗ[R] WedgeLeibniz R L →ₗ[R] (L →ₗ[R] V) :=
    LinearMap.mk₂ R (fun a b ↦ homSym ρ b (homLact ρ a φ) + homSym ρ ⁅a, b⁆ φ)
      (fun _ _ _ ↦ by ext z; simp only [LeftLeibnizRing.add_lie, map_add,
        LinearMap.add_apply]; abel)
      (fun _ _ _ ↦ by ext z; simp [smul_add])
      (fun _ _ _ ↦ by ext z; simp only [LeftLeibnizRing.lie_add, map_add,
        LinearMap.add_apply]; abel)
      (fun _ _ _ ↦ by ext z; simp [smul_add])
  suffices lhs = rhs from LinearMap.congr_fun (LinearMap.congr_fun this α) β
  refine WedgeLeibniz.linearMap_ext₂ fun x₁ x₂ y₁ y₂ ↦ LinearMap.ext fun z ↦ ?_
  simp only [lhs, rhs, LinearMap.mk₂_apply, WedgeLeibniz.bracket_ι, map_add, LinearMap.add_apply,
    homLact_ι, homSym_ι, map_neg, map_sub]
  rw [eq_add_of_sub_eq (ρ.act_act_sub x₁ x₂ y₂ z (φ y₁)),
    eq_add_of_sub_eq (ρ.act_act_sub x₁ x₂ z y₁ (φ y₂))]
  abel

/-- Kasymov Hom-bimodule structure on `L →ₗ[R] V` over `WedgeLeibniz R L`:
- left action: `((x ∧ y) · φ)(z) = ρ.act x y (φ z) - φ ⦃x, y, z⦄`,
- right action:
  `(φ · (x ∧ y))(z) = -(ρ.act x y (φ z) + ρ.act y z (φ x) + ρ.act z x (φ y) - φ ⦃x, y, z⦄)`. -/
noncomputable def homLeibnizBimodule (ρ : Rep R L V) :
    LeibnizBimodule R (WedgeLeibniz R L) (L →ₗ[R] V) where
  lact := homLact ρ
  ract := (homSym ρ - homLact ρ).flip
  lact_lact α β φ := homLact_lact ρ α β φ
  lact_ract α β φ := by
    simp only [LinearMap.flip_apply, LinearMap.sub_apply]
    rw [map_sub, homLact_sym ρ α β φ, homLact_lact ρ α β φ]
    abel
  ract_lie α β φ := by
    simp only [LinearMap.flip_apply, LinearMap.sub_apply]
    have hkill : (homSym ρ β - homLact ρ β) (homSym ρ α φ) = 0 := by
      let killMap : WedgeLeibniz R L →ₗ[R] WedgeLeibniz R L →ₗ[R] (L →ₗ[R] V) :=
        LinearMap.mk₂ R (fun a b ↦ (homSym ρ b - homLact ρ b) (homSym ρ a φ))
          (fun _ _ _ ↦ by ext z; simp [sub_add_sub_comm])
          (fun _ _ _ ↦ by ext z; simp [smul_sub])
          (fun _ _ _ ↦ by ext z; simp [sub_add_sub_comm])
          (fun _ _ _ ↦ by ext z; simp [smul_sub])
      suffices killMap = 0 from LinearMap.congr_fun (LinearMap.congr_fun this α) β
      refine WedgeLeibniz.linearMap_ext₂ fun x₁ x₂ y₁ y₂ ↦ LinearMap.ext fun z ↦ ?_
      simp only [killMap, LinearMap.mk₂_apply, LinearMap.sub_apply, LinearMap.zero_apply,
        homSym_ι, homLact_ι, map_neg, map_add]
      have hb1 := ρ.act_bracket_apply y₁ y₂ z x₂ (φ x₁)
      have hb2 := ρ.act_bracket_apply y₁ y₂ z x₁ (φ x₂)
      rw [ρ.act_swap x₂ z, ρ.act_swap x₂ y₁, ρ.act_swap x₂ y₂, ρ.act_swap x₂ ⦃y₁, y₂, z⦄]
      simp only [LinearMap.neg_apply, map_neg]
      rw [hb1, hb2]
      abel
    have hkill' : homSym ρ β (homSym ρ α φ) = homLact ρ β (homSym ρ α φ) :=
      sub_eq_zero.mp hkill
    rw [map_sub, map_sub, map_sub, hkill', homLact_sym ρ α β φ, homLact_lact ρ α β φ]
    abel

/-- Left action of `WedgeLeibniz.ι R x y` on `φ : L →ₗ[R] V` in `ρ.homLeibnizBimodule`. -/
@[simp, grind =] theorem homLeibnizBimodule_lact_ι (ρ : Rep R L V) (x y : L)
    (φ : L →ₗ[R] V) (z : L) :
    ρ.homLeibnizBimodule.lact (WedgeLeibniz.ι R x y) φ z =
      ρ.act x y (φ z) - φ ⦃x, y, z⦄ := by
  exact homLact_ι ρ x y φ z

/-- Left action of `WedgeLeibniz.mk (exteriorPower.ιMulti R 2 ![x, y])` on `φ : L →ₗ[R] V`. -/
@[simp, grind =] theorem homLeibnizBimodule_lact_mk_ιMulti (ρ : Rep R L V) (x y : L)
    (φ : L →ₗ[R] V) (z : L) :
    ρ.homLeibnizBimodule.lact (WedgeLeibniz.mk (exteriorPower.ιMulti R 2 ![x, y])) φ z =
      ρ.act x y (φ z) - φ ⦃x, y, z⦄ := by
  exact homLact_ι ρ x y φ z

/-- Left action of `toExterior.symm (exteriorPower.ιMulti R 2 ![x, y])` on `φ : L →ₗ[R] V`. -/
@[simp, grind =] theorem homLeibnizBimodule_lact_symm_ιMulti (ρ : Rep R L V) (x y : L)
    (φ : L →ₗ[R] V) (z : L) :
    ρ.homLeibnizBimodule.lact
      (WedgeLeibniz.toExterior.symm (exteriorPower.ιMulti R 2 ![x, y])) φ z =
      ρ.act x y (φ z) - φ ⦃x, y, z⦄ := by
  exact homLact_ι ρ x y φ z

/-- Right action of `WedgeLeibniz.ι R x y` on `φ : L →ₗ[R] V` in `ρ.homLeibnizBimodule`. -/
@[simp, grind =] theorem homLeibnizBimodule_ract_ι (ρ : Rep R L V) (φ : L →ₗ[R] V)
    (x y z : L) :
    ρ.homLeibnizBimodule.ract φ (WedgeLeibniz.ι R x y) z =
      -(ρ.act x y (φ z) + ρ.act y z (φ x) + ρ.act z x (φ y) - φ ⦃x, y, z⦄) := by
  change (homSym ρ (WedgeLeibniz.ι R x y) φ - homLact ρ (WedgeLeibniz.ι R x y) φ) z = _
  rw [LinearMap.sub_apply, homSym_ι, homLact_ι]
  abel

/-- Right action of `WedgeLeibniz.mk (exteriorPower.ιMulti R 2 ![x, y])` on `φ : L →ₗ[R] V`. -/
@[simp, grind =] theorem homLeibnizBimodule_ract_mk_ιMulti (ρ : Rep R L V) (φ : L →ₗ[R] V)
    (x y z : L) :
    ρ.homLeibnizBimodule.ract φ (WedgeLeibniz.mk (exteriorPower.ιMulti R 2 ![x, y])) z =
      -(ρ.act x y (φ z) + ρ.act y z (φ x) + ρ.act z x (φ y) - φ ⦃x, y, z⦄) := by
  exact ρ.homLeibnizBimodule_ract_ι φ x y z

/-- Right action of `toExterior.symm (exteriorPower.ιMulti R 2 ![x, y])` on `φ : L →ₗ[R] V`. -/
@[simp, grind =] theorem homLeibnizBimodule_ract_symm_ιMulti (ρ : Rep R L V) (φ : L →ₗ[R] V)
    (x y z : L) :
    ρ.homLeibnizBimodule.ract φ
      (WedgeLeibniz.toExterior.symm (exteriorPower.ιMulti R 2 ![x, y])) z =
      -(ρ.act x y (φ z) + ρ.act y z (φ x) + ρ.act z x (φ y) - φ ⦃x, y, z⦄) := by
  exact ρ.homLeibnizBimodule_ract_ι φ x y z

/-- Symmetrized action `((x ∧ y) · φ + φ · (x ∧ y))(z) = -(ρ.act y z (φ x) + ρ.act z x (φ y))`. -/
theorem homLeibnizBimodule_lact_add_ract_ι (ρ : Rep R L V) (x y : L)
    (φ : L →ₗ[R] V) (z : L) :
    (ρ.homLeibnizBimodule.lact (WedgeLeibniz.ι R x y) φ +
      ρ.homLeibnizBimodule.ract φ (WedgeLeibniz.ι R x y)) z =
      -(ρ.act y z (φ x) + ρ.act z x (φ y)) := by
  rw [LinearMap.add_apply, homLeibnizBimodule_lact_ι, homLeibnizBimodule_ract_ι]
  abel

end HomBimodule

end Rep

/-! ### 3. 3-Lie Cochain Complex and Cohomology -/

/-- The space of `(k + 1)`-cochains of a 3-Lie `R`-algebra `L` with coefficients in an `R`-module
`V`, modeled as `k`-multilinear maps `(⋀[R]^2 L)^k → (L →ₗ[R] V)` (`k ≥ 0`). In particular,
`k = 0` models `1`-cochains `L →ₗ[R] V` and `k = 1` models `2`-cochains
`⋀[R]^2 L →ₗ[R] (L →ₗ[R] V)`. -/
abbrev Cochain (R : Type u) (L : Type v) (V : Type w)
    [CommRing R] [Ring L] [Algebra R L] [AddCommGroup V] [Module R V] (k : ℕ) :
    Type (max u v w) :=
  MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⋀[R]^2 L) (L →ₗ[R] V)

namespace Cochain

section Differentials

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [Ring L] [Algebra R L] [AddCommGroup V] [Module R V]

variable (R L V) in
/-- Canonical `R`-linear equivalence identifying `Cochain R L V k` with degree-`k` multilinear
Leibniz cochains of `WedgeLeibniz R L` with values in `L →ₗ[R] V`. -/
def equivLeibniz (k : ℕ) :
    Cochain R L V k ≃ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ WedgeLeibniz R L) (L →ₗ[R] V) where
  toFun f := f.compLinearMap (fun _ ↦ WedgeLeibniz.toExterior.toLinearMap)
  invFun g := g.compLinearMap (fun _ ↦ WedgeLeibniz.toExterior.symm.toLinearMap)
  left_inv f := by ext v; rfl
  right_inv g := by ext v; rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp] theorem equivLeibniz_apply (k : ℕ) (f : Cochain R L V k) (w : Fin k → WedgeLeibniz R L) :
    equivLeibniz R L V k f w = f (fun i ↦ (w i).val) := by rfl

@[simp] theorem equivLeibniz_symm_apply (k : ℕ)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ WedgeLeibniz R L) (L →ₗ[R] V))
    (v : Fin k → ⋀[R]^2 L) :
    (equivLeibniz R L V k).symm g v = g (fun i ↦ WedgeLeibniz.toExterior.symm (v i)) := by rfl

variable (R L V) in
/-- Canonical identification `Cochain R L V 0 ≃ₗ[R] (L →ₗ[R] V)` of `1`-cochains. -/
def zeroEquiv : Cochain R L V 0 ≃ₗ[R] (L →ₗ[R] V) where
  toFun f := f 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ ⋀[R]^2 L) φ
  left_inv f := MultilinearMap.ext fun v ↦ congrArg f (Subsingleton.elim _ v)
  right_inv _ := rfl

@[simp] theorem zeroEquiv_apply (f : Cochain R L V 0) : zeroEquiv R L V f = f 0 := by rfl

@[simp] theorem zeroEquiv_symm_apply (φ : L →ₗ[R] V) (v : Fin 0 → ⋀[R]^2 L) :
    (zeroEquiv R L V).symm φ v = φ := by rfl

variable (R L V) in
/-- Canonical identification `Cochain R L V 1 ≃ₗ[R] (⋀[R]^2 L →ₗ[R] L →ₗ[R] V)` of `2`-cochains. -/
def oneEquiv : Cochain R L V 1 ≃ₗ[R] (⋀[R]^2 L →ₗ[R] L →ₗ[R] V) :=
  (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin 1 ↦ ⋀[R]^2 L) (L →ₗ[R] V)).trans
    (LinearEquiv.refl R (⋀[R]^2 L) |>.arrowCongr (zeroEquiv R L V))

@[simp] theorem oneEquiv_apply (f : Cochain R L V 1) (η : ⋀[R]^2 L) :
    oneEquiv R L V f η = f ![η] := by
  change f (Fin.cons η 0) = f ![η]
  congr 1; ext i; fin_cases i; rfl

@[simp] theorem oneEquiv_symm_apply (F : ⋀[R]^2 L →ₗ[R] L →ₗ[R] V) (v : Fin 1 → ⋀[R]^2 L) :
    (oneEquiv R L V).symm F v = F (v 0) := by rfl

variable (R L V) in
/-- Canonical identification `Cochain R L V 2 ≃ₗ[R] (⋀[R]^2 L →ₗ[R] ⋀[R]^2 L →ₗ[R] L →ₗ[R] V)` of
`3`-cochains. -/
def twoEquiv : Cochain R L V 2 ≃ₗ[R] (⋀[R]^2 L →ₗ[R] ⋀[R]^2 L →ₗ[R] L →ₗ[R] V) :=
  (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin 2 ↦ ⋀[R]^2 L) (L →ₗ[R] V)).trans
    (LinearEquiv.refl R (⋀[R]^2 L) |>.arrowCongr (oneEquiv R L V))

@[simp] theorem twoEquiv_apply (f : Cochain R L V 2) (η₁ η₂ : ⋀[R]^2 L) :
    twoEquiv R L V f η₁ η₂ = f ![η₁, η₂] := by
  simp only [twoEquiv, LinearEquiv.trans_apply, LinearEquiv.arrowCongr_apply,
    LinearEquiv.refl_symm, LinearEquiv.refl_apply, oneEquiv_apply,
    multilinearCurryLeftEquiv_apply, MultilinearMap.curryLeft_apply]
  rfl

@[simp] theorem twoEquiv_symm_apply
    (G : ⋀[R]^2 L →ₗ[R] ⋀[R]^2 L →ₗ[R] L →ₗ[R] V) (v : Fin 2 → ⋀[R]^2 L) :
    (twoEquiv R L V).symm G v = G (v 0) (v 1) := by rfl

variable (R L V) in
/-- Canonical `R`-linear embedding of alternating trilinear maps `L [⋀^Fin 3]→ₗ[R] V` into
`Cochain R L V 1`. -/
noncomputable def alt3ToCochain : (L [⋀^Fin 3]→ₗ[R] V) →ₗ[R] Cochain R L V 1 :=
  (oneEquiv R L V).symm.toLinearMap.comp (alt3ToWedgeLM R L V)

theorem alt3ToCochain_apply (Φ : L [⋀^Fin 3]→ₗ[R] V) :
    alt3ToCochain R L V Φ = (oneEquiv R L V).symm (alt3ToWedgeLM R L V Φ) := by rfl

@[simp, grind =] theorem alt3ToCochain_ιMulti (Φ : L [⋀^Fin 3]→ₗ[R] V) (x y z : L) :
    alt3ToCochain R L V Φ ![exteriorPower.ιMulti R 2 ![x, y]] z = Φ ![x, y, z] := by
  dsimp [alt3ToCochain]
  exact alt3ToWedgeLM_ιMulti Φ x y z

variable (R L V) in
/-- The 3-Lie coboundary operator `d^k : Cochain R L V k →ₗ[R] Cochain R L V (k + 1)`, defined by
transporting the Loday–Pirashvili coboundary of `ρ.homLeibnizBimodule` along `equivLeibniz`. -/
noncomputable def d (ρ : Rep R L V) (k : ℕ) :
    Cochain R L V k →ₗ[R] Cochain R L V (k + 1) :=
  (equivLeibniz R L V (k + 1)).symm.toLinearMap.comp
    ((ρ.homLeibnizBimodule.coboundary k).comp (equivLeibniz R L V k).toLinearMap)

variable (R L V) in
/-- `equivLeibniz` intertwines `Cochain.d R L V ρ k` with `ρ.homLeibnizBimodule.coboundary k`. -/
theorem equivLeibniz_d (ρ : Rep R L V) (k : ℕ) (f : Cochain R L V k) :
    equivLeibniz R L V (k + 1) (d R L V ρ k f) =
      ρ.homLeibnizBimodule.coboundary k (equivLeibniz R L V k f) := by
  exact (equivLeibniz R L V (k + 1)).apply_symm_apply _

variable (R L V) in
/-- Pointwise evaluation of `Cochain.d R L V ρ k` via `ρ.homLeibnizBimodule.coboundary k`. -/
theorem d_apply (ρ : Rep R L V) (k : ℕ) (f : Cochain R L V k) (v : Fin (k + 1) → ⋀[R]^2 L) :
    d R L V ρ k f v =
      ρ.homLeibnizBimodule.coboundary k (equivLeibniz R L V k f)
        (fun i ↦ WedgeLeibniz.toExterior.symm (v i)) := by rfl

variable (R L V) in
/-- Explicit Takhtajan–Daletskii four-part evaluation formula for `(Cochain.d R L V ρ k f)` in all
degrees `k : ℕ` on elementary wedges `v i = exteriorPower.ιMulti R 2 ![x i, y i]`. -/
theorem d_apply_ιMulti (ρ : Rep R L V) (k : ℕ) (f : Cochain R L V k)
    (x y : Fin (k + 1) → L) (z : L) :
    d R L V ρ k f (fun i ↦ exteriorPower.ιMulti R 2 ![x i, y i]) z =
      (∑ i : Fin k, ∑ j ∈ Finset.Ici i,
        (-1 : ℤ) ^ (i.val + 1) •
          f (Function.update (i.castSucc.removeNth fun l ↦ exteriorPower.ιMulti R 2 ![x l, y l]) j
            (exteriorPower.ιMulti R 2 ![⦃x i.castSucc, y i.castSucc, x j.succ⦄, y j.succ] +
              exteriorPower.ιMulti R 2 ![x j.succ, ⦃x i.castSucc, y i.castSucc, y j.succ⦄])) z) +
      (∑ i : Fin (k + 1), (-1 : ℤ) ^ (i.val + 1) •
        f (i.removeNth fun l ↦ exteriorPower.ιMulti R 2 ![x l, y l]) ⦃x i, y i, z⦄) +
      (∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
        ρ.act (x i) (y i) (f (i.removeNth fun l ↦ exteriorPower.ιMulti R 2 ![x l, y l]) z)) +
      (-1 : ℤ) ^ (k + 2) •
        (ρ.act (y (Fin.last k)) z
            (f (Fin.init fun l ↦ exteriorPower.ιMulti R 2 ![x l, y l]) (x (Fin.last k))) +
          ρ.act z (x (Fin.last k))
            (f (Fin.init fun l ↦ exteriorPower.ιMulti R 2 ![x l, y l]) (y (Fin.last k)))) := by
  let w : Fin (k + 1) → ⋀[R]^2 L := fun l ↦ exteriorPower.ιMulti R 2 ![x l, y l]
  let wL : Fin (k + 1) → WedgeLeibniz R L := fun l ↦ WedgeLeibniz.toExterior.symm (w l)
  have hrem (i : Fin (k + 1)) :
      equivLeibniz R L V k f (i.removeNth wL) = f (i.removeNth w) := by
    rw [equivLeibniz_apply]; congr 1
  have hinit : equivLeibniz R L V k f (Fin.init wL) = f (Fin.init w) := by
    rw [equivLeibniz_apply]; congr 1
  have hlast : (Fin.last k).removeNth w = Fin.init w :=
    funext fun j ↦ congrArg w (congrFun Fin.succAbove_last j)
  have hup (i : Fin k) (j : Fin k) :
      equivLeibniz R L V k f
          (Function.update (i.castSucc.removeNth wL) j ⁅wL i.castSucc, wL j.succ⁆) =
        f (Function.update (i.castSucc.removeNth w) j
          (exteriorPower.ιMulti R 2 ![⦃x i.castSucc, y i.castSucc, x j.succ⦄, y j.succ] +
            exteriorPower.ιMulti R 2 ![x j.succ, ⦃x i.castSucc, y i.castSucc, y j.succ⦄])) := by
    rw [equivLeibniz_apply]; congr 1; ext l
    rcases eq_or_ne l j with rfl | hne
    · simp only [Function.update_self, wL, w, WedgeLeibniz.bracket_symm_ιMulti]; rfl
    · simp [Function.update_of_ne hne, wL, Fin.removeNth]
  change d R L V ρ k f w z = _
  have hd : d R L V ρ k f w =
      ρ.homLeibnizBimodule.coboundary k (equivLeibniz R L V k f) wL := rfl
  rw [hd, ρ.homLeibnizBimodule.coboundary_apply]
  simp only [hrem, hinit, hup, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [wL, w, ρ.homLeibnizBimodule_lact_symm_ιMulti, ρ.homLeibnizBimodule_ract_symm_ιMulti]
  rw [Fin.sum_univ_castSucc (n := k)
      (fun i ↦ (-1 : ℤ) ^ (i.val + 1) • f (i.removeNth w) ⦃x i, y i, z⦄),
    Fin.sum_univ_castSucc (n := k)
      (fun i ↦ (-1 : ℤ) ^ i.val • ρ.act (x i) (y i) (f (i.removeNth w) z))]
  simp only [Fin.val_castSucc, Fin.val_last, hlast, smul_sub, smul_neg, smul_add, pow_succ,
    mul_neg, mul_one, neg_smul, neg_neg]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  abel

variable (R L V) in
/-- Explicit degree-`0` coboundary formula on `Cochain R L V 0`:
`(d⁰ f)(x ∧ y)(z) = ρ(x, y)(f(z)) + ρ(y, z)(f(x)) + ρ(z, x)(f(y)) - f ⦃x, y, z⦄`. -/
@[simp, grind =] theorem d_zero_apply (ρ : Rep R L V) (f : Cochain R L V 0) (x y z : L) :
    d R L V ρ 0 f ![exteriorPower.ιMulti R 2 ![x, y]] z =
      ρ.act x y (f 0 z) + ρ.act y z (f 0 x) + ρ.act z x (f 0 y) - f 0 ⦃x, y, z⦄ := by
  rw [d_apply, ρ.homLeibnizBimodule.coboundary_zero_apply]
  have h0 : (equivLeibniz R L V 0 f) 0 = f 0 := congrArg f (Subsingleton.elim _ _)
  simp only [Matrix.cons_val_zero, LinearMap.neg_apply, h0,
    ρ.homLeibnizBimodule_ract_symm_ιMulti, neg_neg]

variable (R L V) in
/-- Explicit degree-`0` coboundary formula on `(zeroEquiv R L V).symm φ`. -/
theorem d_zero_symm_apply (ρ : Rep R L V) (φ : L →ₗ[R] V) (x y z : L) :
    d R L V ρ 0 ((zeroEquiv R L V).symm φ) ![exteriorPower.ιMulti R 2 ![x, y]] z =
      ρ.act x y (φ z) + ρ.act y z (φ x) + ρ.act z x (φ y) - φ ⦃x, y, z⦄ := by
  rw [d_zero_apply, zeroEquiv_symm_apply]

variable (R L V) in
/-- Explicit 8-term degree-`1` coboundary formula on `Cochain R L V 1`. -/
@[simp, grind =] theorem d_one_apply (ρ : Rep R L V) (F : Cochain R L V 1)
    (x₁ x₂ x₃ x₄ x₅ : L) :
    d R L V ρ 1 F
      ![exteriorPower.ιMulti R 2 ![x₁, x₂], exteriorPower.ιMulti R 2 ![x₃, x₄]] x₅ =
      F ![exteriorPower.ιMulti R 2 ![x₁, x₂]] ⦃x₃, x₄, x₅⦄ -
        F ![exteriorPower.ιMulti R 2 ![⦃x₁, x₂, x₃⦄, x₄]] x₅ -
        F ![exteriorPower.ιMulti R 2 ![x₃, ⦃x₁, x₂, x₄⦄]] x₅ -
        F ![exteriorPower.ιMulti R 2 ![x₃, x₄]] ⦃x₁, x₂, x₅⦄ +
        ρ.act x₁ x₂ (F ![exteriorPower.ιMulti R 2 ![x₃, x₄]] x₅) -
        ρ.act x₃ x₄ (F ![exteriorPower.ιMulti R 2 ![x₁, x₂]] x₅) -
        ρ.act x₄ x₅ (F ![exteriorPower.ιMulti R 2 ![x₁, x₂]] x₃) -
        ρ.act x₅ x₃ (F ![exteriorPower.ιMulti R 2 ![x₁, x₂]] x₄) := by
  rw [d_apply, ρ.homLeibnizBimodule.coboundary_one_apply]
  have hev (η : ⋀[R]^2 L) :
      equivLeibniz R L V 1 F ![WedgeLeibniz.toExterior.symm η] = F ![η] := by
    change F (fun i ↦ (![WedgeLeibniz.toExterior.symm η] i).val) = F ![η]
    congr 1; ext i; fin_cases i; rfl
  have hbr :
      equivLeibniz R L V 1 F
        ![⁅(WedgeLeibniz.toExterior.symm (exteriorPower.ιMulti R 2 ![x₁, x₂]) : WedgeLeibniz R L),
          WedgeLeibniz.toExterior.symm (exteriorPower.ιMulti R 2 ![x₃, x₄])⁆] =
      F ![exteriorPower.ιMulti R 2 ![⦃x₁, x₂, x₃⦄, x₄]] +
        F ![exteriorPower.ιMulti R 2 ![x₃, ⦃x₁, x₂, x₄⦄]] := by
    rw [WedgeLeibniz.bracket_symm_ιMulti]
    have hadd := (equivLeibniz R L V 1 F).map_update_add
      ![WedgeLeibniz.toExterior.symm (exteriorPower.ιMulti R 2 ![⦃x₁, x₂, x₃⦄, x₄])] 0
      (WedgeLeibniz.toExterior.symm (exteriorPower.ιMulti R 2 ![⦃x₁, x₂, x₃⦄, x₄]))
      (WedgeLeibniz.toExterior.symm (exteriorPower.ιMulti R 2 ![x₃, ⦃x₁, x₂, x₄⦄]))
    have hu (a : WedgeLeibniz R L) :
        Function.update
          ![WedgeLeibniz.toExterior.symm (exteriorPower.ιMulti R 2 ![⦃x₁, x₂, x₃⦄, x₄])] 0 a =
          ![a] := by ext i; fin_cases i; rfl
    rw [hu, hu, hu, hev, hev] at hadd
    exact hadd
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hev, hbr,
    LinearMap.sub_apply, LinearMap.add_apply,
    ρ.homLeibnizBimodule_lact_symm_ιMulti, ρ.homLeibnizBimodule_ract_symm_ιMulti]
  abel

variable (R L V) in
/-- Curried degree-`0` coboundary `(L →ₗ[R] V) →ₗ[R] (⋀[R]^2 L →ₗ[R] L →ₗ[R] V)`. -/
noncomputable def d0 (ρ : Rep R L V) :
    (L →ₗ[R] V) →ₗ[R] (⋀[R]^2 L →ₗ[R] L →ₗ[R] V) :=
  (oneEquiv R L V).toLinearMap.comp ((d R L V ρ 0).comp (zeroEquiv R L V).symm.toLinearMap)

theorem d0_apply (ρ : Rep R L V) (f : L →ₗ[R] V) :
    d0 R L V ρ f = oneEquiv R L V (d R L V ρ 0 ((zeroEquiv R L V).symm f)) := by rfl

@[simp, grind =] theorem d0_ιMulti (ρ : Rep R L V) (f : L →ₗ[R] V) (x y z : L) :
    d0 R L V ρ f (exteriorPower.ιMulti R 2 ![x, y]) z =
      ρ.act x y (f z) + ρ.act y z (f x) + ρ.act z x (f y) - f ⦃x, y, z⦄ := by
  dsimp [d0]; rw [oneEquiv_apply, d_zero_symm_apply]

variable (R L V) in
/-- Curried degree-`1` coboundary
`(⋀[R]^2 L →ₗ[R] L →ₗ[R] V) →ₗ[R] (⋀[R]^2 L →ₗ[R] ⋀[R]^2 L →ₗ[R] L →ₗ[R] V)`. -/
noncomputable def d1 (ρ : Rep R L V) :
    (⋀[R]^2 L →ₗ[R] L →ₗ[R] V) →ₗ[R] (⋀[R]^2 L →ₗ[R] ⋀[R]^2 L →ₗ[R] L →ₗ[R] V) :=
  (twoEquiv R L V).toLinearMap.comp ((d R L V ρ 1).comp (oneEquiv R L V).symm.toLinearMap)

theorem d1_apply (ρ : Rep R L V) (F : ⋀[R]^2 L →ₗ[R] L →ₗ[R] V) :
    d1 R L V ρ F = twoEquiv R L V (d R L V ρ 1 ((oneEquiv R L V).symm F)) := by rfl

@[simp, grind =] theorem d1_ιMulti (ρ : Rep R L V) (F : ⋀[R]^2 L →ₗ[R] L →ₗ[R] V)
    (x₁ x₂ x₃ x₄ x₅ : L) :
    d1 R L V ρ F (exteriorPower.ιMulti R 2 ![x₁, x₂]) (exteriorPower.ιMulti R 2 ![x₃, x₄]) x₅ =
      F (exteriorPower.ιMulti R 2 ![x₁, x₂]) ⦃x₃, x₄, x₅⦄ -
        F (exteriorPower.ιMulti R 2 ![⦃x₁, x₂, x₃⦄, x₄]) x₅ -
        F (exteriorPower.ιMulti R 2 ![x₃, ⦃x₁, x₂, x₄⦄]) x₅ -
        F (exteriorPower.ιMulti R 2 ![x₃, x₄]) ⦃x₁, x₂, x₅⦄ +
        ρ.act x₁ x₂ (F (exteriorPower.ιMulti R 2 ![x₃, x₄]) x₅) -
        ρ.act x₃ x₄ (F (exteriorPower.ιMulti R 2 ![x₁, x₂]) x₅) -
        ρ.act x₄ x₅ (F (exteriorPower.ιMulti R 2 ![x₁, x₂]) x₃) -
        ρ.act x₅ x₃ (F (exteriorPower.ιMulti R 2 ![x₁, x₂]) x₄) := by
  dsimp [d1]
  rw [twoEquiv_apply, d_one_apply]
  simp only [oneEquiv_symm_apply, Matrix.cons_val_zero]

variable (R L V) in
/-- Operator square-zero law `(d^{k+1}).comp (d^k) = 0` for the 3-Lie coboundary, proved via
embedding into multilinear cochains of `WedgeLeibniz R L` and invoking
`LeibnizBimodule.coboundary_comp_coboundary`. -/
@[simp] theorem d_comp_d (ρ : Rep R L V) (k : ℕ) :
    (d R L V ρ (k + 1)).comp (d R L V ρ k) = 0 := by
  apply LinearMap.ext fun f ↦ (equivLeibniz R L V (k + 2)).injective ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, d,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (ρ.homLeibnizBimodule.coboundary_comp_coboundary k) _

variable (R L V) in
/-- Pointwise square-zero law `d^{k+1}(d^k f) = 0` for the 3-Lie coboundary. -/
@[simp] theorem d_d_apply (ρ : Rep R L V) (k : ℕ) (f : Cochain R L V k) :
    d R L V ρ (k + 1) (d R L V ρ k f) = 0 :=
  LinearMap.congr_fun (d_comp_d R L V ρ k) f

end Differentials

end Cochain

section ComplexAndCohomology

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [Ring L] [Algebra R L] [AddCommGroup V] [Module R V]

variable (R L V) in
/-- Degree-`k` 3-Lie cocycles `Z^{k+1}_{3-Lie}(L; V) := ker (Cochain.d R L V ρ k)`. -/
@[expose] noncomputable def cocycles (ρ : Rep R L V) (k : ℕ) : Submodule R (Cochain R L V k) :=
  LinearMap.ker (Cochain.d R L V ρ k)

variable (R L V) in
/-- Definitional characterization of `cocycles R L V ρ k`. -/
theorem cocycles_def (ρ : Rep R L V) (k : ℕ) :
    cocycles R L V ρ k = LinearMap.ker (Cochain.d R L V ρ k) := by rfl

@[simp, grind =] theorem mem_cocycles_iff (ρ : Rep R L V) {k : ℕ} (f : Cochain R L V k) :
    f ∈ cocycles R L V ρ k ↔ Cochain.d R L V ρ k f = 0 :=
  LinearMap.mem_ker

variable (R L V) in
/-- Degree-`k` 3-Lie coboundaries: `⊥` for `k = 0` (`1`-cochains) and `range (d^k)` for `k + 1`. -/
noncomputable def coboundaries (ρ : Rep R L V) : (k : ℕ) → Submodule R (Cochain R L V k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (Cochain.d R L V ρ k)

variable (R L V) in
@[simp] theorem coboundaries_zero (ρ : Rep R L V) : coboundaries R L V ρ 0 = ⊥ := by rfl

variable (R L V) in
@[simp] theorem coboundaries_succ (ρ : Rep R L V) (k : ℕ) :
    coboundaries R L V ρ (k + 1) = LinearMap.range (Cochain.d R L V ρ k) := by rfl

/-- Characterization of coboundaries in positive shifted degree `k + 1`. -/
theorem mem_coboundaries_succ_iff (ρ : Rep R L V) (k : ℕ) (f : Cochain R L V (k + 1)) :
    f ∈ coboundaries R L V ρ (k + 1) ↔ ∃ g : Cochain R L V k, Cochain.d R L V ρ k g = f := by
  exact LinearMap.mem_range

variable (R L V) in
/-- Every 3-Lie coboundary is a 3-Lie cocycle. -/
theorem coboundaries_le_cocycles (ρ : Rep R L V) (k : ℕ) :
    coboundaries R L V ρ k ≤ cocycles R L V ρ k := by
  cases k with
  | zero => simp
  | succ k => exact LinearMap.range_le_ker_iff.mpr (Cochain.d_comp_d R L V ρ k)

variable (R L V) in
/-- Concrete `(k + 1)`-st 3-Lie cohomology `R`-module
`H^{k+1}_{3-Lie}(L; V) := cocycles k ⧸ coboundaries k`. -/
@[expose] def Cohomology (ρ : Rep R L V) (k : ℕ) : Type (max u v w) :=
  cocycles R L V ρ k ⧸ (coboundaries R L V ρ k).comap (cocycles R L V ρ k).subtype

variable (R L V) in
/-- Additive commutative group structure on `ThreeLie.Cohomology R L V ρ k`. -/
noncomputable instance instAddCommGroupCohomology (ρ : Rep R L V) (k : ℕ) :
    AddCommGroup (Cohomology R L V ρ k) :=
  Submodule.Quotient.addCommGroup _

variable (R L V) in
/-- `R`-module structure on `ThreeLie.Cohomology R L V ρ k`. -/
noncomputable instance instModuleCohomology (ρ : Rep R L V) (k : ℕ) :
    Module R (Cohomology R L V ρ k) :=
  Submodule.Quotient.module _

variable (R L V) in
/-- Quotient projection sending a 3-Lie cocycle to its cohomology class. -/
noncomputable def mkCohomology (ρ : Rep R L V) (k : ℕ) :
    cocycles R L V ρ k →ₗ[R] Cohomology R L V ρ k :=
  Submodule.mkQ ((coboundaries R L V ρ k).comap (cocycles R L V ρ k).subtype)

variable (R L V) in
/-- Definitional characterization of `mkCohomology R L V ρ k`. -/
theorem mkCohomology_def (ρ : Rep R L V) (k : ℕ) :
    mkCohomology R L V ρ k =
      Submodule.mkQ ((coboundaries R L V ρ k).comap (cocycles R L V ρ k).subtype) := by rfl

variable (R L V) in
/-- Every 3-Lie cohomology class is represented by a cocycle. -/
theorem mkCohomology_surjective (ρ : Rep R L V) (k : ℕ) :
    Function.Surjective (mkCohomology R L V ρ k) := by
  exact Submodule.mkQ_surjective _

@[simp, grind =] theorem mkCohomology_eq_zero_iff (ρ : Rep R L V) (k : ℕ)
    (z : cocycles R L V ρ k) :
    mkCohomology R L V ρ k z = 0 ↔ z.val ∈ coboundaries R L V ρ k := by
  exact Submodule.Quotient.mk_eq_zero _

/-- Two cocycles define the same 3-Lie cohomology class if and only if their difference is a
coboundary. -/
theorem mkCohomology_eq_iff (ρ : Rep R L V) (k : ℕ) (z₁ z₂ : cocycles R L V ρ k) :
    mkCohomology R L V ρ k z₁ = mkCohomology R L V ρ k z₂ ↔
      (z₁ - z₂).val ∈ coboundaries R L V ρ k := by
  rw [← sub_eq_zero, ← map_sub, mkCohomology_eq_zero_iff]

variable (R L V) in
/-- The nonnegatively graded 3-Lie cochain complex in `ModuleCat R`. -/
noncomputable def cochainComplex (ρ : Rep R L V) :
    CochainComplex (ModuleCat.{max u v w} R) ℕ :=
  CochainComplex.of
    (fun k ↦ ModuleCat.of R (Cochain R L V k))
    (fun k ↦ ModuleCat.ofHom (Cochain.d R L V ρ k))
    (fun k ↦ ModuleCat.hom_ext (Cochain.d_comp_d R L V ρ k))

variable (R L V) in
/-- Canonical identification of the degree-`k` object of `cochainComplex R L V ρ` with
`Cochain R L V k`. -/
noncomputable def cochainComplexXIso (ρ : Rep R L V) (k : ℕ) :
    (cochainComplex R L V ρ).X k ≅ ModuleCat.of R (Cochain R L V k) := by
  unfold cochainComplex; exact Iso.refl _

variable (R L V) in
/-- Under `cochainComplexXIso`, the differential of `cochainComplex R L V ρ` is
`Cochain.d R L V ρ k`. -/
@[reassoc] theorem cochainComplex_d (ρ : Rep R L V) (k : ℕ) :
    (cochainComplex R L V ρ).d k (k + 1) ≫ (cochainComplexXIso R L V ρ (k + 1)).hom =
      (cochainComplexXIso R L V ρ k).hom ≫ ModuleCat.ofHom (Cochain.d R L V ρ k) := by
  dsimp +instances [cochainComplexXIso, cochainComplex]; simp

variable (R L V) in
/-- Canonical `R`-linear isomorphism between `ThreeLie.Cohomology R L V ρ k` and the Leibniz
cohomology `ρ.homLeibnizBimodule.cohomology k` of `WedgeLeibniz R L`. -/
noncomputable def cohomologyEquivLeibniz (ρ : Rep R L V) (k : ℕ) :
    Cohomology R L V ρ k ≃ₗ[R] ρ.homLeibnizBimodule.cohomology k :=
  LeibnizBimodule.subquotientEquivOfIntertwine
    (Cochain.equivLeibniz R L V k) (Cochain.equivLeibniz R L V (k + 1))
    (Cochain.d R L V ρ k) (ρ.homLeibnizBimodule.coboundary k)
    (Cochain.equivLeibniz_d R L V ρ k)
    (coboundaries R L V ρ k) (ρ.homLeibnizBimodule.coboundaries k)
    (by
      cases k with
      | zero => simp
      | succ k =>
        exact LeibnizBimodule.map_range_intertwine
          (Cochain.equivLeibniz R L V k) (Cochain.equivLeibniz R L V (k + 1))
          (Cochain.d R L V ρ k) (ρ.homLeibnizBimodule.coboundary k)
          (Cochain.equivLeibniz_d R L V ρ k))

variable (R L V) in
/-- Canonical `R`-linear isomorphism between concrete `ThreeLie.Cohomology R L V ρ k` and the
categorical homology `(cochainComplex R L V ρ).homology k` in `ModuleCat R`. -/
noncomputable def cohomologyEquivModuleCatHomology (ρ : Rep R L V) (k : ℕ) :
    Cohomology R L V ρ k ≃ₗ[R] (cochainComplex R L V ρ).homology k := by
  have hZ : ∀ (n : ℕ) (z : Cochain R L V n),
      z ∈ cocycles R L V ρ n ↔
        (cochainComplex R L V ρ).d n (n + 1)
          ((cochainComplexXIso R L V ρ n).inv z) = 0 := by
    intro n z
    rw [mem_cocycles_iff,
      (cochainComplex R L V ρ).moduleCat_d_inv_eq_zero_iff
        (Cochain.d R L V ρ) (cochainComplex_d R L V ρ) z]
  have hB : ∀ (n : ℕ) (z : Cochain R L V n),
      z ∈ coboundaries R L V ρ n ↔
        ∃ y : (cochainComplex R L V ρ).X ((ComplexShape.up ℕ).prev n),
          (cochainComplex R L V ρ).d ((ComplexShape.up ℕ).prev n) n y =
            (cochainComplexXIso R L V ρ n).inv z :=
    (cochainComplex R L V ρ).moduleCat_mem_iff_exists_d_eq_inv
      (coboundaries R L V ρ) (Cochain.d R L V ρ) (cochainComplex_d R L V ρ)
      (coboundaries_zero R L V ρ) (coboundaries_succ R L V ρ)
  let π := (cochainComplex R L V ρ).moduleCatCohomologyClassOfIso
    (Cochain R L V) (cocycles R L V ρ) (cochainComplexXIso R L V ρ) hZ k
  have hker : (coboundaries R L V ρ k).comap (cocycles R L V ρ k).subtype =
      LinearMap.ker π := by
    ext z
    exact ((cochainComplex R L V ρ).moduleCatCohomologyClassOfIso_eq_zero_iff
      (Cochain R L V) (cocycles R L V ρ) (coboundaries R L V ρ)
      (cochainComplexXIso R L V ρ) hZ hB k z).symm
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    (π.quotKerEquivOfSurjective
      ((cochainComplex R L V ρ).moduleCatCohomologyClassOfIso_surjective _ _ _ hZ k))

variable (R) in
/-- Over any nontrivial commutative ring `R`, the first cohomology module (`k = 0`) of the
canonical non-abelian 3-dimensional 3-Lie algebra `CanonicalThreeDim R` with trivial coefficients
`R` is nontrivial. -/
theorem nontrivial_cohomology_zero_canonicalThreeDim [Nontrivial R] :
    Nontrivial
      (Cohomology R (CanonicalThreeDim R) R (Rep.trivial R (CanonicalThreeDim R) R) 0) := by
  let φ : CanonicalThreeDim R →ₗ[R] R :=
    { toFun := fun x ↦ x.toFun 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let c : Cochain R (CanonicalThreeDim R) R 0 :=
    (Cochain.zeroEquiv R (CanonicalThreeDim R) R).symm φ
  have hc : c ∈ cocycles R (CanonicalThreeDim R) R
      (Rep.trivial R (CanonicalThreeDim R) R) 0 := by
    rw [mem_cocycles_iff]
    apply (Cochain.oneEquiv R (CanonicalThreeDim R) R).injective
    rw [map_zero]
    refine exterior2_ext fun x y ↦ LinearMap.ext fun z ↦ ?_
    rw [LinearMap.zero_apply, LinearMap.zero_apply, Cochain.oneEquiv_apply,
      Cochain.d_zero_symm_apply]
    simp [φ]
  refine ⟨0, mkCohomology R (CanonicalThreeDim R) R
    (Rep.trivial R (CanonicalThreeDim R) R) 0 ⟨c, hc⟩, fun hEq ↦ ?_⟩
  have hmem := (mkCohomology_eq_zero_iff (Rep.trivial R (CanonicalThreeDim R) R) 0 ⟨c, hc⟩).mp
    hEq.symm
  rw [coboundaries_zero, Submodule.mem_bot] at hmem
  have hc0 : c = 0 := hmem
  have hval : c 0 (CanonicalThreeDim.basisVec R 1) = 0 := by rw [hc0]; rfl
  have hval' : φ (CanonicalThreeDim.basisVec R 1) = 0 := by
    rwa [Cochain.zeroEquiv_symm_apply] at hval
  change (CanonicalThreeDim.basisVec R 1).toFun 1 = 0 at hval'
  simp only [CanonicalThreeDim.basisVec_toFun, ↓reduceIte] at hval'
  exact one_ne_zero hval'

end ComplexAndCohomology

end ThreeLie
