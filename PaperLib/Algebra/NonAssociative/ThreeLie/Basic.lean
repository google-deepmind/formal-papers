module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# 3-Lie Algebras, Morphisms, Subalgebras, Derivations, and Representations

This module introduces Filippov's 3-Lie rings and 3-Lie algebras over arbitrary commutative rings
`R`, bundled homomorphisms, equivalences, subalgebras, derivations (forming a Lie algebra under the
commutator bracket), Kasymov representations `(V; ρ)` via alternating maps `L [⋀^Fin 2]→ₗ[R]
Module.End R V` and exterior squares `⋀[R]^2 L`, and the canonical three- and four-dimensional
non-abelian 3-Lie algebras `ThreeLie.CanonicalThreeDim R` and `ThreeLie.CanonicalFourDim R`.

## Main declarations

- `ThreeLie.Ring`, `ThreeLie.Algebra`: ternary alternating algebras satisfying the Filippov
  fundamental identity, together with `ThreeLie.Algebra.bracketAlt`,
  `ThreeLie.Algebra.leftMulAlt`, and `ThreeLie.Algebra.bracketWedge`.
- `ThreeLie.alt3ToWedgeLM`: canonical `R`-linear embedding of `3`-alternating maps into
  `⋀[R]^2 L →ₗ[R] L →ₗ[R] V`.
- `ThreeLie.Hom`, `ThreeLie.Equiv`, `ThreeLie.Subalgebra`, `ThreeLie.Subalgebra.map`:
  morphisms, equivalences, and subalgebras of 3-Lie algebras.
- `ThreeLie.Derivation`, `ThreeLie.Derivation.ad`, `ThreeLie.Derivation.adWedge`: derivations of a
  3-Lie algebra with their commutator Lie algebra structure and inner derivations.
- `ThreeLie.Rep`, `ThreeLie.Rep.trivial`, `ThreeLie.Rep.adjoint`, `ThreeLie.Rep.ofHom`:
  representations of 3-Lie algebras in the sense of Kasymov.
- `ThreeLie.CanonicalThreeDim`, `ThreeLie.CanonicalFourDim`: concrete 3- and 4-dimensional
  non-abelian 3-Lie algebras over any commutative ring `R`.

## References

* Shuai Hou, Yunhe Sheng, *Twisted Rota-Baxter operators on 3-Lie algebras and NS-3-Lie
  algebras*, arXiv:2107.13950 (2021) (source licensed under CC BY 4.0). -/

public section

universe u v w w₁

namespace ThreeLie

/-! ### 3-Lie rings and algebras -/

/-- A 3-Lie ring is an additive commutative group equipped with a tri-additive, alternating
ternary bracket satisfying the Filippov fundamental identity. -/
class Ring (L : Type v) extends AddCommGroup L where
  /-- The ternary 3-Lie bracket `[x, y, z]`. -/
  bracket : L → L → L → L
  /-- Additivity of the ternary bracket in the first argument. -/
  add_bracket : ∀ x₁ x₂ y z : L, bracket (x₁ + x₂) y z = bracket x₁ y z + bracket x₂ y z
  /-- Additivity of the ternary bracket in the second argument. -/
  bracket_add_mid : ∀ x y₁ y₂ z : L, bracket x (y₁ + y₂) z = bracket x y₁ z + bracket x y₂ z
  /-- Additivity of the ternary bracket in the third argument. -/
  bracket_add_right : ∀ x y z₁ z₂ : L, bracket x y (z₁ + z₂) = bracket x y z₁ + bracket x y z₂
  /-- Diagonal vanishing in the first two arguments. -/
  bracket_self_left : ∀ x z : L, bracket x x z = 0
  /-- Diagonal vanishing in the last two arguments. -/
  bracket_self_right : ∀ x y : L, bracket x y y = 0
  /-- Filippov's fundamental identity. -/
  fundamental_identity : ∀ x₁ x₂ x₃ x₄ x₅ : L,
    bracket x₁ x₂ (bracket x₃ x₄ x₅) =
      bracket (bracket x₁ x₂ x₃) x₄ x₅ +
        bracket x₃ (bracket x₁ x₂ x₄) x₅ +
        bracket x₃ x₄ (bracket x₁ x₂ x₅)

/-- Scoped ternary bracket notation `⦃x, y, z⦄` for `ThreeLie.Ring.bracket x y z`. -/
scoped notation:max "⦃" x ", " y ", " z "⦄" => ThreeLie.Ring.bracket x y z

/-- A 3-Lie algebra over a commutative ring `R` is a 3-Lie ring carrying an `R`-module structure
for which the ternary bracket is `R`-trilinear. -/
class Algebra (R : Type u) (L : Type v) [CommRing R] [Ring L] extends Module R L where
  /-- Compatibility of the ternary bracket with scalar multiplication in the first argument. -/
  smul_bracket : ∀ (r : R) (x y z : L), ⦃r • x, y, z⦄ = r • ⦃x, y, z⦄

namespace Ring

section Basic

variable {L : Type v} [Ring L]

private def addHomLeft (y z : L) : L →+ L :=
  AddMonoidHom.mk' (fun x ↦ ⦃x, y, z⦄) fun x₁ x₂ ↦ add_bracket x₁ x₂ y z

private def addHomMid (x z : L) : L →+ L :=
  AddMonoidHom.mk' (fun y ↦ ⦃x, y, z⦄) fun y₁ y₂ ↦ bracket_add_mid x y₁ y₂ z

private def addHomRight (x y : L) : L →+ L :=
  AddMonoidHom.mk' (fun z ↦ ⦃x, y, z⦄) fun z₁ z₂ ↦ bracket_add_right x y z₁ z₂

/-- The ternary bracket vanishes when its first argument is `0`. -/
@[simp, grind =] theorem zero_bracket (y z : L) : ⦃(0 : L), y, z⦄ = 0 :=
  (addHomLeft y z).map_zero

/-- The ternary bracket vanishes when its second argument is `0`. -/
@[simp, grind =] theorem bracket_zero_mid (x z : L) : ⦃x, (0 : L), z⦄ = 0 :=
  (addHomMid x z).map_zero

/-- The ternary bracket vanishes when its third argument is `0`. -/
@[simp, grind =] theorem bracket_zero_right (x y : L) : ⦃x, y, (0 : L)⦄ = 0 :=
  (addHomRight x y).map_zero

/-- Negation pulls out of the first argument of a 3-Lie bracket. -/
@[simp, grind =] theorem neg_bracket (x y z : L) : ⦃-x, y, z⦄ = -⦃x, y, z⦄ :=
  (addHomLeft y z).map_neg x

/-- Negation pulls out of the second argument of a 3-Lie bracket. -/
@[simp, grind =] theorem bracket_neg_mid (x y z : L) : ⦃x, -y, z⦄ = -⦃x, y, z⦄ :=
  (addHomMid x z).map_neg y

/-- Negation pulls out of the third argument of a 3-Lie bracket. -/
@[simp, grind =] theorem bracket_neg_right (x y z : L) : ⦃x, y, -z⦄ = -⦃x, y, z⦄ :=
  (addHomRight x y).map_neg z

/-- Subtraction distributes over the first argument of a 3-Lie bracket. -/
@[simp] theorem sub_bracket (x₁ x₂ y z : L) : ⦃x₁ - x₂, y, z⦄ = ⦃x₁, y, z⦄ - ⦃x₂, y, z⦄ :=
  (addHomLeft y z).map_sub x₁ x₂

/-- Subtraction distributes over the second argument of a 3-Lie bracket. -/
@[simp] theorem bracket_sub_mid (x y₁ y₂ z : L) : ⦃x, y₁ - y₂, z⦄ = ⦃x, y₁, z⦄ - ⦃x, y₂, z⦄ :=
  (addHomMid x z).map_sub y₁ y₂

/-- Subtraction distributes over the third argument of a 3-Lie bracket. -/
@[simp] theorem bracket_sub_right (x y z₁ z₂ : L) :
    ⦃x, y, z₁ - z₂⦄ = ⦃x, y, z₁⦄ - ⦃x, y, z₂⦄ :=
  (addHomRight x y).map_sub z₁ z₂

/-- Natural-number scalar multiplication pulls out of the first argument of a 3-Lie bracket. -/
theorem nsmul_bracket (k : ℕ) (x y z : L) : ⦃k • x, y, z⦄ = k • ⦃x, y, z⦄ :=
  (addHomLeft y z).map_nsmul k x

/-- Natural-number scalar multiplication pulls out of the second argument of a 3-Lie bracket. -/
theorem bracket_nsmul_mid (k : ℕ) (x y z : L) : ⦃x, k • y, z⦄ = k • ⦃x, y, z⦄ :=
  (addHomMid x z).map_nsmul k y

/-- Natural-number scalar multiplication pulls out of the third argument of a 3-Lie bracket. -/
theorem bracket_nsmul_right (k : ℕ) (x y z : L) : ⦃x, y, k • z⦄ = k • ⦃x, y, z⦄ :=
  (addHomRight x y).map_nsmul k z

/-- Integer scalar multiplication pulls out of the first argument of a 3-Lie bracket. -/
theorem zsmul_bracket (k : ℤ) (x y z : L) : ⦃k • x, y, z⦄ = k • ⦃x, y, z⦄ :=
  (addHomLeft y z).map_zsmul k x

/-- Integer scalar multiplication pulls out of the second argument of a 3-Lie bracket. -/
theorem bracket_zsmul_mid (k : ℤ) (x y z : L) : ⦃x, k • y, z⦄ = k • ⦃x, y, z⦄ :=
  (addHomMid x z).map_zsmul k y

/-- Integer scalar multiplication pulls out of the third argument of a 3-Lie bracket. -/
theorem bracket_zsmul_right (k : ℤ) (x y z : L) : ⦃x, y, k • z⦄ = k • ⦃x, y, z⦄ :=
  (addHomRight x y).map_zsmul k z

/-- Swapping the first two arguments of a 3-Lie bracket negates the bracket. -/
theorem bracket_swap_left (x y z : L) : ⦃x, y, z⦄ = -⦃y, x, z⦄ := by
  have h := bracket_self_left (x + y) z
  rw [add_bracket, bracket_add_mid, bracket_add_mid,
    bracket_self_left, bracket_self_left, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Swapping the last two arguments of a 3-Lie bracket negates the bracket. -/
theorem bracket_swap_right (x y z : L) : ⦃x, y, z⦄ = -⦃x, z, y⦄ := by
  have h := bracket_self_right x (y + z)
  rw [bracket_add_mid, bracket_add_right, bracket_add_right,
    bracket_self_right, bracket_self_right, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Diagonal vanishing in the outer two arguments. -/
@[simp] theorem bracket_self_outer (x y : L) : ⦃x, y, x⦄ = 0 := by
  rw [bracket_swap_right, bracket_self_left, neg_zero]

/-- Swapping the outer two arguments of a 3-Lie bracket negates the bracket. -/
theorem bracket_swap_outer (x y z : L) : ⦃x, y, z⦄ = -⦃z, y, x⦄ := by
  rw [bracket_swap_right, bracket_swap_left x z y, bracket_swap_right z x y, neg_neg]

/-- Cyclic invariance `⦃x, y, z⦄ = ⦃y, z, x⦄` of the 3-Lie bracket. -/
theorem bracket_cycle (x y z : L) : ⦃x, y, z⦄ = ⦃y, z, x⦄ := by
  rw [bracket_swap_left, bracket_swap_right y x z, neg_neg]

/-- Full alternating property on `Fin 3 → L`: any repeated entry causes the bracket to vanish. -/
theorem bracket_eq_zero_of_eq (v : Fin 3 → L) {i j : Fin 3} (h : v i = v j) (hij : i ≠ j) :
    ⦃v 0, v 1, v 2⦄ = 0 := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j
  · exact absurd rfl hij
  · exact (congrArg (⦃·, v 1, v 2⦄) h).trans (bracket_self_left (v 1) (v 2))
  · exact (congrArg (⦃·, v 1, v 2⦄) h).trans (bracket_self_outer (v 2) (v 1))
  · exact (congrArg (⦃v 0, ·, v 2⦄) h).trans (bracket_self_left (v 0) (v 2))
  · exact absurd rfl hij
  · exact (congrArg (⦃v 0, ·, v 2⦄) h).trans (bracket_self_right (v 0) (v 2))
  · exact (congrArg (⦃v 0, v 1, ·⦄) h).trans (bracket_self_outer (v 0) (v 1))
  · exact (congrArg (⦃v 0, v 1, ·⦄) h).trans (bracket_self_right (v 0) (v 1))
  · exact absurd rfl hij

/-- Every 3-Lie ring is canonically a 3-Lie algebra over `ℤ`. -/
instance instThreeLieAlgebraInt : Algebra ℤ L where
  smul_bracket := zsmul_bracket

end Basic

/-- Transport a `ThreeLie.Ring` structure backward along an additive equivalence `e : L₁ ≃+ L₂`. -/
@[expose, instance_reducible]
def ofAddEquiv {L₁ : Type*} {L₂ : Type*} [AddCommGroup L₁] [Ring L₂] (e : L₁ ≃+ L₂) :
    Ring L₁ where
  toAddCommGroup := ‹AddCommGroup L₁›
  bracket x y z := e.symm ⦃e x, e y, e z⦄
  add_bracket x₁ x₂ y z := by simp [add_bracket]
  bracket_add_mid x y₁ y₂ z := by simp [bracket_add_mid]
  bracket_add_right x y z₁ z₂ := by simp [bracket_add_right]
  bracket_self_left x z := by simp [bracket_self_left]
  bracket_self_right x y := by simp [bracket_self_right]
  fundamental_identity x₁ x₂ x₃ x₄ x₅ := by
    simp only [AddEquiv.apply_symm_apply]
    rw [fundamental_identity]
    simp only [map_add]

/-- Evaluation of the transported bracket from `ThreeLie.Ring.ofAddEquiv`. -/
@[simp] theorem ofAddEquiv_bracket {L₁ : Type*} {L₂ : Type*} [AddCommGroup L₁] [Ring L₂]
    (e : L₁ ≃+ L₂) (x y z : L₁) :
    (ofAddEquiv e).bracket x y z = e.symm ⦃e x, e y, e z⦄ := by rfl

end Ring

namespace Algebra

section Basic

variable {R : Type u} {L : Type v} [CommRing R] [Ring L] [Algebra R L]

/-- Scalar multiplication pulls out of the first argument of a 3-Lie bracket. -/
@[simp] theorem smul_bracket_apply (r : R) (x y z : L) : ⦃r • x, y, z⦄ = r • ⦃x, y, z⦄ :=
  Algebra.smul_bracket r x y z

/-- Scalar multiplication pulls out of the second argument of a 3-Lie bracket. -/
@[simp] theorem bracket_smul_mid (r : R) (x y z : L) : ⦃x, r • y, z⦄ = r • ⦃x, y, z⦄ := by
  rw [Ring.bracket_swap_left, smul_bracket_apply, ← smul_neg, ← Ring.bracket_swap_left]

/-- Scalar multiplication pulls out of the third argument of a 3-Lie bracket. -/
@[simp] theorem bracket_smul_right (r : R) (x y z : L) : ⦃x, y, r • z⦄ = r • ⦃x, y, z⦄ := by
  rw [← Ring.bracket_cycle (r • z) x y, smul_bracket_apply, ← Ring.bracket_cycle z x y]

variable (R L) in
/-- The ternary bracket of a 3-Lie algebra bundled as an alternating map `L [⋀^Fin 3]→ₗ[R] L`. -/
def bracketAlt : L [⋀^Fin 3]→ₗ[R] L where
  toFun v := ⦃v 0, v 1, v 2⦄
  map_update_add' := by
    intro dec v i x y
    have hdec : dec = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    fin_cases i
    · simp [Ring.add_bracket]
    · simp [Ring.bracket_add_mid]
    · simp [Ring.bracket_add_right]
  map_update_smul' := by
    intro dec v i r x
    have hdec : dec = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    fin_cases i <;> simp
  map_eq_zero_of_eq' v i j h hij := Ring.bracket_eq_zero_of_eq v h hij

/-- Evaluating `bracketAlt R L` on a triple `v : Fin 3 → L` gives `⦃v 0, v 1, v 2⦄`. -/
@[simp, grind =] theorem bracketAlt_apply (v : Fin 3 → L) :
    bracketAlt R L v = ⦃v 0, v 1, v 2⦄ := by rfl

variable (R L) in
/-- Left multiplication `(x, y) ↦ ⦃x, y, ·⦄` as an alternating `R`-bilinear map
`L [⋀^Fin 2]→ₗ[R] Module.End R L`. -/
def leftMulAlt : L [⋀^Fin 2]→ₗ[R] Module.End R L where
  toFun v :=
    { toFun := fun z ↦ ⦃v 0, v 1, z⦄
      map_add' := fun z₁ z₂ ↦ Ring.bracket_add_right (v 0) (v 1) z₁ z₂
      map_smul' := fun r z ↦ by simp }
  map_update_add' := by
    intro dec v i x y
    have hdec : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst hdec
    ext z
    fin_cases i
    · simp [Ring.add_bracket]
    · simp [Ring.bracket_add_mid]
  map_update_smul' := by
    intro dec v i r x
    have hdec : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst hdec
    ext z
    fin_cases i <;> simp
  map_eq_zero_of_eq' := fun v i j h hij ↦ LinearMap.ext fun z ↦ by
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j
    · exact absurd rfl hij
    · exact (congrArg (⦃·, v 1, z⦄) h).trans (Ring.bracket_self_left (v 1) z)
    · exact (congrArg (⦃v 0, ·, z⦄) h).trans (Ring.bracket_self_left (v 0) z)
    · exact absurd rfl hij

/-- Evaluating `leftMulAlt R L` on `![x, y]` and `z` yields `⦃x, y, z⦄`. -/
@[simp, grind =] theorem leftMulAlt_apply (x y z : L) :
    leftMulAlt R L ![x, y] z = ⦃x, y, z⦄ := by rfl

variable (R L) in
/-- The ternary bracket viewed as an `R`-bilinear map `⋀[R]^2 L →ₗ[R] L →ₗ[R] L`. -/
noncomputable def bracketWedge : ⋀[R]^2 L →ₗ[R] L →ₗ[R] L :=
  exteriorPower.alternatingMapLinearEquiv (leftMulAlt R L)

/-- Definitional characterization of `ThreeLie.Algebra.bracketWedge`. -/
theorem bracketWedge_def :
    bracketWedge R L = exteriorPower.alternatingMapLinearEquiv (leftMulAlt R L) := by rfl

/-- Evaluating `bracketWedge R L` on an elementary wedge `ιMulti R 2 ![x, y]` yields
`z ↦ ⦃x, y, z⦄`. -/
@[simp, grind =] theorem bracketWedge_ιMulti (x y z : L) :
    bracketWedge R L (exteriorPower.ιMulti R 2 ![x, y]) z = ⦃x, y, z⦄ := by
  unfold bracketWedge
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- Every element `X ∈ ⋀[R]^2 L` acts via `bracketWedge R L X` as a derivation of the ternary
bracket. -/
theorem bracketWedge_bracket (X : ⋀[R]^2 L) (z₁ z₂ z₃ : L) :
    bracketWedge R L X ⦃z₁, z₂, z₃⦄ =
      ⦃bracketWedge R L X z₁, z₂, z₃⦄ +
      ⦃z₁, bracketWedge R L X z₂, z₃⦄ +
      ⦃z₁, z₂, bracketWedge R L X z₃⦄ := by
  have hmem : X ∈ Submodule.span R
      (Set.range (exteriorPower.ιMulti R 2 : (Fin 2 → L) → ⋀[R]^2 L)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨v, rfl⟩
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv]
    simp only [bracketWedge_ιMulti]
    exact Ring.fundamental_identity (v 0) (v 1) z₁ z₂ z₃
  · simp
  · intro X₁ X₂ _ _ h₁ h₂
    simp only [map_add, LinearMap.add_apply, Ring.add_bracket, Ring.bracket_add_mid,
      Ring.bracket_add_right, h₁, h₂]
    abel
  · intro r X₁ _ h₁
    simp only [map_smul, LinearMap.smul_apply, smul_bracket_apply, bracket_smul_mid,
      bracket_smul_right, h₁, smul_add]

end Basic

/-- Transport a `ThreeLie.Algebra R` structure backward along an `R`-linear equivalence
`e : L₁ ≃ₗ[R] L₂`. -/
@[expose, instance_reducible]
def ofLinearEquiv {R : Type u} {L₁ : Type*} {L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [Ring L₂] [Algebra R L₂] (e : L₁ ≃ₗ[R] L₂) :
    @Algebra R L₁ _ (Ring.ofAddEquiv e.toAddEquiv) :=
  letI : Ring L₁ := Ring.ofAddEquiv e.toAddEquiv
  { toModule := ‹Module R L₁›
    smul_bracket r x y z := by
      change e.symm ⦃e (r • x), e y, e z⦄ = r • e.symm ⦃e x, e y, e z⦄
      simp }

end Algebra

section AltWedgeBridge

variable {R : Type u} {L : Type v} {V : Type w}

private lemma update_cons3_eq (a b c : L) (i : Fin 3) (d : L) :
    Function.update ![a, b, c] i d =
      match i with | 0 => ![d, b, c] | 1 => ![a, d, c] | 2 => ![a, b, d] := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

variable [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

private def alt3CurryAlt2 (Φ : L [⋀^Fin 3]→ₗ[R] V) : L [⋀^Fin 2]→ₗ[R] (L →ₗ[R] V) where
  toFun v :=
    { toFun := fun z ↦ Φ ![v 0, v 1, z]
      map_add' := fun z₁ z₂ ↦ by
        simpa [update_cons3_eq] using Φ.map_update_add ![v 0, v 1, z₁] 2 z₁ z₂
      map_smul' := fun r z ↦ by
        simpa [update_cons3_eq] using Φ.map_update_smul ![v 0, v 1, z] 2 r z }
  map_update_add' := by
    intro dec v i x y
    obtain rfl : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
    ext z; fin_cases i
    · simpa [update_cons3_eq, Function.update_apply] using Φ.map_update_add ![x, v 1, z] 0 x y
    · simpa [update_cons3_eq, Function.update_apply] using Φ.map_update_add ![v 0, x, z] 1 x y
  map_update_smul' := by
    intro dec v i r x
    obtain rfl : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
    ext z; fin_cases i
    · simpa [update_cons3_eq, Function.update_apply] using Φ.map_update_smul ![x, v 1, z] 0 r x
    · simpa [update_cons3_eq, Function.update_apply] using Φ.map_update_smul ![v 0, x, z] 1 r x
  map_eq_zero_of_eq' v i j h hij := LinearMap.ext fun z ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Φ.map_eq_zero_of_eq ![v 0, v 1, z] (i := 0) (j := 1) h (by decide)
    · exact Φ.map_eq_zero_of_eq ![v 0, v 1, z] (i := 0) (j := 1) h.symm (by decide)
    · exact absurd rfl hij

variable (R L V) in
/-- Canonical `R`-linear map embedding 3-alternating maps `L [⋀^Fin 3]→ₗ[R] V` into
`⋀[R]^2 L →ₗ[R] L →ₗ[R] V`. -/
noncomputable def alt3ToWedgeLM : (L [⋀^Fin 3]→ₗ[R] V) →ₗ[R] (⋀[R]^2 L →ₗ[R] L →ₗ[R] V) where
  toFun Φ := exteriorPower.alternatingMapLinearEquiv (alt3CurryAlt2 Φ)
  map_add' Φ Ψ := by
    apply exteriorPower.linearMap_ext
    ext v z
    simp only [LinearMap.compAlternatingMap_apply,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, LinearMap.add_apply]
    rfl
  map_smul' r Φ := by
    apply exteriorPower.linearMap_ext
    ext v z
    simp only [LinearMap.compAlternatingMap_apply,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, RingHom.id_apply,
      LinearMap.smul_apply]
    rfl

/-- Evaluating `alt3ToWedgeLM R L V Φ` on an elementary 2-wedge `x ∧ y` and `z : L` recovers
`Φ ![x, y, z]`. -/
@[simp, grind =] theorem alt3ToWedgeLM_ιMulti (Φ : L [⋀^Fin 3]→ₗ[R] V) (x y z : L) :
    alt3ToWedgeLM R L V Φ (exteriorPower.ιMulti R 2 ![x, y]) z = Φ ![x, y, z] := by
  dsimp [alt3ToWedgeLM]
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

end AltWedgeBridge

/-! ### Homomorphisms, equivalences, and subalgebras -/

/-- An `R`-linear homomorphism of 3-Lie algebras preserving the ternary bracket. -/
structure Hom (R : Type u) (L₁ : Type v) (L₂ : Type w) [CommRing R]
    [Ring L₁] [Algebra R L₁] [Ring L₂] [Algebra R L₂] extends L₁ →ₗ[R] L₂ where
  /-- Preservation of the ternary 3-Lie bracket. -/
  map_bracket' : ∀ x y z : L₁, toFun ⦃x, y, z⦄ = ⦃toFun x, toFun y, toFun z⦄

namespace Hom

section Basic

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [Ring L₁] [Algebra R L₁] [Ring L₂] [Algebra R L₂] [Ring L₃] [Algebra R L₃]

attribute [coe] Hom.toLinearMap

/-- Coercion from a 3-Lie algebra homomorphism to its underlying `R`-linear map. -/
instance instCoeToLinearMap : CoeOut (Hom R L₁ L₂) (L₁ →ₗ[R] L₂) := ⟨Hom.toLinearMap⟩

/-- `FunLike` instance on `ThreeLie.Hom`. -/
instance instFunLike : FunLike (Hom R L₁ L₂) L₁ L₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `ThreeLie.Hom`. -/
instance instLinearMapClass : LinearMapClass (Hom R L₁ L₂) R L₁ L₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

/-- Underlying function `f.toFun` agrees with coercion `⇑f`. -/
theorem toFun_eq_coe (f : Hom R L₁ L₂) : f.toFun = ⇑f := by rfl

/-- Coercing through `L₁ →ₗ[R] L₂` agrees with `⇑f`. -/
@[simp, norm_cast] theorem coe_toLinearMap (f : Hom R L₁ L₂) : ⇑(f : L₁ →ₗ[R] L₂) = f := by rfl

/-- Applying a constructed `ThreeLie.Hom` evaluates its underlying linear map. -/
@[simp] theorem mk_apply (f : L₁ →ₗ[R] L₂) (h) (x : L₁) :
    (⟨f, h⟩ : Hom R L₁ L₂) x = f x := by rfl

/-- The underlying `R`-linear map of a constructed `ThreeLie.Hom` is the given linear map. -/
@[simp] theorem toLinearMap_mk (f : L₁ →ₗ[R] L₂) (h) :
    ((⟨f, h⟩ : Hom R L₁ L₂) : L₁ →ₗ[R] L₂) = f := by rfl

/-- A 3-Lie algebra homomorphism preserves the ternary bracket. -/
@[simp] theorem map_bracket (f : Hom R L₁ L₂) (x y z : L₁) :
    f ⦃x, y, z⦄ = ⦃f x, f y, f z⦄ := f.map_bracket' x y z

/-- Two 3-Lie algebra homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : Hom R L₁ L₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Identity 3-Lie algebra homomorphism on `L₁`. -/
def id : Hom R L₁ L₁ := ⟨LinearMap.id, fun _ _ _ ↦ rfl⟩

/-- `ThreeLie.Hom.id` coerces to `_root_.id`. -/
@[simp, norm_cast] theorem coe_id : ⇑(id : Hom R L₁ L₁) = _root_.id := by rfl

/-- Applying `ThreeLie.Hom.id` returns its input. -/
theorem id_apply (x : L₁) : (id : Hom R L₁ L₁) x = x := by rfl

/-- The underlying linear map of `ThreeLie.Hom.id` is `LinearMap.id`. -/
@[simp] theorem toLinearMap_id : ((id : Hom R L₁ L₁) : L₁ →ₗ[R] L₁) = LinearMap.id := by rfl

/-- Zero homomorphism between 3-Lie algebras. -/
instance instZero : Zero (Hom R L₁ L₂) :=
  ⟨{ toLinearMap := 0, map_bracket' := fun _ _ _ ↦ by simp }⟩

/-- Applying the zero 3-Lie homomorphism yields `0`. -/
@[simp] theorem zero_apply (x : L₁) : (0 : Hom R L₁ L₂) x = 0 := by rfl

/-- `ThreeLie.Hom R L₁ L₂` is inhabited by `0`. -/
instance instInhabited : Inhabited (Hom R L₁ L₂) := ⟨0⟩

/-- Composition of 3-Lie algebra homomorphisms. -/
def comp (f : Hom R L₂ L₃) (g : Hom R L₁ L₂) : Hom R L₁ L₃ where
  toLinearMap := f.toLinearMap.comp g.toLinearMap
  map_bracket' _ _ _ := by simp

/-- Composition coerces to function composition. -/
@[simp, norm_cast] theorem coe_comp (f : Hom R L₂ L₃) (g : Hom R L₁ L₂) :
    ⇑(f.comp g) = f ∘ g := by rfl

/-- Applying `f.comp g` evaluates `f (g x)`. -/
theorem comp_apply (f : Hom R L₂ L₃) (g : Hom R L₁ L₂) (x : L₁) :
    f.comp g x = f (g x) := by rfl

/-- Underlying linear map of `f.comp g`. -/
@[simp] theorem toLinearMap_comp (f : Hom R L₂ L₃) (g : Hom R L₁ L₂) :
    (f.comp g : L₁ →ₗ[R] L₃) = (f : L₂ →ₗ[R] L₃).comp (g : L₁ →ₗ[R] L₂) := by rfl

/-- Right identity for composition. -/
@[simp] theorem comp_id (f : Hom R L₁ L₂) : f.comp id = f := by ext; rfl

/-- Left identity for composition. -/
@[simp] theorem id_comp (f : Hom R L₁ L₂) : id.comp f = f := by ext; rfl

end Basic

end Hom

/-- An `R`-linear equivalence of 3-Lie algebras preserving the ternary bracket. -/
structure Equiv (R : Type u) (L₁ : Type v) (L₂ : Type w) [CommRing R]
    [Ring L₁] [Algebra R L₁] [Ring L₂] [Algebra R L₂] extends L₁ ≃ₗ[R] L₂ where
  /-- Preservation of the ternary 3-Lie bracket. -/
  map_bracket' : ∀ x y z : L₁, toFun ⦃x, y, z⦄ = ⦃toFun x, toFun y, toFun z⦄

namespace Equiv

section Basic

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [Ring L₁] [Algebra R L₁] [Ring L₂] [Algebra R L₂] [Ring L₃] [Algebra R L₃]

/-- Reinterpret a `ThreeLie.Equiv` as a `ThreeLie.Hom`. -/
def toHom (e : Equiv R L₁ L₂) : Hom R L₁ L₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_bracket' := e.map_bracket'

attribute [coe] Equiv.toLinearEquiv

/-- Coercion from a 3-Lie algebra equivalence to its underlying `LinearEquiv`. -/
instance instCoeToLinearEquiv : CoeOut (Equiv R L₁ L₂) (L₁ ≃ₗ[R] L₂) := ⟨Equiv.toLinearEquiv⟩

/-- `EquivLike` instance on `ThreeLie.Equiv`. -/
instance instEquivLike : EquivLike (Equiv R L₁ L₂) L₁ L₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `ThreeLie.Equiv`. -/
instance instLinearEquivClass : LinearEquivClass (Equiv R L₁ L₂) R L₁ L₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

/-- Underlying function `e.toFun` agrees with coercion `⇑e`. -/
theorem toFun_eq_coe (e : Equiv R L₁ L₂) : e.toFun = ⇑e := by rfl

/-- Coercing through `L₁ ≃ₗ[R] L₂` agrees with `⇑e`. -/
@[simp, norm_cast] theorem coe_toLinearEquiv (e : Equiv R L₁ L₂) :
    ⇑(e : L₁ ≃ₗ[R] L₂) = e := by rfl

/-- Coercing `e.toHom` agrees with `⇑e`. -/
@[simp] theorem coe_toHom (e : Equiv R L₁ L₂) : ⇑e.toHom = e := by rfl

/-- Applying `e.toHom` equals `e x`. -/
theorem toHom_apply (e : Equiv R L₁ L₂) (x : L₁) : e.toHom x = e x := by rfl

/-- Applying a constructed `ThreeLie.Equiv`. -/
@[simp] theorem mk_apply (e : L₁ ≃ₗ[R] L₂) (h) (x : L₁) :
    (⟨e, h⟩ : Equiv R L₁ L₂) x = e x := by rfl

/-- A 3-Lie algebra equivalence preserves the ternary bracket. -/
@[simp] theorem map_bracket (e : Equiv R L₁ L₂) (x y z : L₁) :
    e ⦃x, y, z⦄ = ⦃e x, e y, e z⦄ := e.map_bracket' x y z

/-- Two 3-Lie algebra equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : Equiv R L₁ L₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Identity 3-Lie algebra equivalence on `L₁`. -/
def refl : Equiv R L₁ L₁ := ⟨LinearEquiv.refl R L₁, fun _ _ _ ↦ rfl⟩

/-- Applying `ThreeLie.Equiv.refl` leaves elements unchanged. -/
@[simp] theorem refl_apply (x : L₁) : (refl : Equiv R L₁ L₁) x = x := by rfl

/-- `ThreeLie.Equiv R L₁ L₁` is inhabited by `refl`. -/
instance instInhabited : Inhabited (Equiv R L₁ L₁) := ⟨refl⟩

/-- Inverse of a 3-Lie algebra equivalence. -/
@[symm] def symm (e : Equiv R L₁ L₂) : Equiv R L₂ L₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_bracket' x y z := e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hz : e (e.toLinearEquiv.symm z) = z := e.toLinearEquiv.apply_symm_apply z
    have hxyz : e (e.toLinearEquiv.symm ⦃x, y, z⦄) = ⦃x, y, z⦄ :=
      e.toLinearEquiv.apply_symm_apply ⦃x, y, z⦄
    change e (e.toLinearEquiv.symm ⦃x, y, z⦄) =
      e ⦃e.toLinearEquiv.symm x, e.toLinearEquiv.symm y, e.toLinearEquiv.symm z⦄
    rw [hxyz, map_bracket, hx, hy, hz]

/-- Left-inverse cancellation. -/
@[simp] theorem symm_apply_apply (e : Equiv R L₁ L₂) (x : L₁) :
    Equiv.symm e (e x) = x := e.toLinearEquiv.symm_apply_apply x

/-- Right-inverse cancellation. -/
@[simp] theorem apply_symm_apply (e : Equiv R L₁ L₂) (x : L₂) :
    e (Equiv.symm e x) = x := e.toLinearEquiv.apply_symm_apply x

/-- The underlying linear equivalence of `e.symm`. -/
@[simp] theorem toLinearEquiv_symm (e : Equiv R L₁ L₂) :
    (Equiv.symm e : L₂ ≃ₗ[R] L₁) = (e : L₁ ≃ₗ[R] L₂).symm := by rfl

/-- Double inverse returns the original equivalence. -/
@[simp] theorem symm_symm (e : Equiv R L₁ L₂) : Equiv.symm (Equiv.symm e) = e := by ext; rfl

/-- Composition of 3-Lie algebra equivalences. -/
@[trans] def trans (e₁ : Equiv R L₁ L₂) (e₂ : Equiv R L₂ L₃) : Equiv R L₁ L₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_bracket' _ _ _ := by simp

/-- Applying `e₁.trans e₂`. -/
@[simp] theorem trans_apply (e₁ : Equiv R L₁ L₂) (e₂ : Equiv R L₂ L₃) (x : L₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- Promote a bijective 3-Lie algebra homomorphism to an equivalence. -/
noncomputable def ofBijective (f : Hom R L₁ L₂) (hf : Function.Bijective f) :
    Equiv R L₁ L₂ where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_bracket' := f.map_bracket

/-- Applying `ofBijective f hf`. -/
@[simp] theorem ofBijective_apply (f : Hom R L₁ L₂) (hf : Function.Bijective f) (x : L₁) :
    ofBijective f hf x = f x := by rfl

end Basic

end Equiv

/-- A 3-Lie subalgebra of `L` is an `R`-submodule closed under the ternary bracket. -/
structure Subalgebra (R : Type u) (L : Type v) [CommRing R] [Ring L] [Algebra R L]
    extends Submodule R L where
  /-- Closure under the ternary 3-Lie bracket. -/
  bracket_mem' : ∀ {x y z : L}, x ∈ carrier → y ∈ carrier → z ∈ carrier → ⦃x, y, z⦄ ∈ carrier

namespace Subalgebra

section Basic

variable {R : Type u} {L : Type v} [CommRing R] [Ring L] [Algebra R L]

/-- `SetLike` instance on `ThreeLie.Subalgebra`. -/
instance instSetLike : SetLike (Subalgebra R L) L where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by
    rcases S₁ with ⟨⟨⟩⟩; rcases S₂ with ⟨⟨⟩⟩; congr; exact SetLike.coe_injective h

/-- Coercion from a 3-Lie subalgebra to its underlying `R`-submodule. -/
instance (priority := mid) instCoeOutSubmodule : CoeOut (Subalgebra R L) (Submodule R L) :=
  ⟨Subalgebra.toSubmodule⟩

/-- `PartialOrder` on `ThreeLie.Subalgebra`. -/
instance instPartialOrder : PartialOrder (Subalgebra R L) := .ofSetLike (Subalgebra R L)

/-- `AddSubgroupClass` instance on `ThreeLie.Subalgebra`. -/
instance instAddSubgroupClass : AddSubgroupClass (Subalgebra R L) L where
  add_mem := Submodule.add_mem _
  zero_mem S := S.zero_mem'
  neg_mem {S} _ hx := show -_ ∈ S.toSubmodule from neg_mem hx

/-- `SMulMemClass` instance on `ThreeLie.Subalgebra`. -/
instance instSMulMemClass : SMulMemClass (Subalgebra R L) R L where
  smul_mem {S} := SMulMemClass.smul_mem (s := S.toSubmodule)

/-- Membership in `S.toSubmodule` agrees with membership in `S`. -/
@[simp] theorem mem_toSubmodule (S : Subalgebra R L) {x : L} : x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl

/-- Membership in a constructed subalgebra agrees with membership in the underlying submodule. -/
@[simp] theorem mem_mk_iff (p : Submodule R L) (h) {x : L} :
    x ∈ (⟨p, h⟩ : Subalgebra R L) ↔ x ∈ p := Iff.rfl

/-- Underlying submodule of a constructed subalgebra. -/
@[simp] theorem toSubmodule_mk (p : Submodule R L) (h) :
    (⟨p, h⟩ : Subalgebra R L).toSubmodule = p := rfl

/-- Two 3-Lie subalgebras are equal if they have the same elements. -/
@[ext] theorem ext {S₁ S₂ : Subalgebra R L} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

/-- A 3-Lie subalgebra is closed under the ternary bracket. -/
theorem bracket_mem (S : Subalgebra R L) {x y z : L} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    ⦃x, y, z⦄ ∈ S := S.bracket_mem' hx hy hz

/-- Induced `ThreeLie.Ring` instance on a 3-Lie subalgebra. -/
instance instThreeLieRing (S : Subalgebra R L) : Ring ↥S where
  bracket x y z := ⟨⦃x.val, y.val, z.val⦄, S.bracket_mem x.property y.property z.property⟩
  add_bracket _ _ _ _ := Subtype.ext (Ring.add_bracket _ _ _ _)
  bracket_add_mid _ _ _ _ := Subtype.ext (Ring.bracket_add_mid _ _ _ _)
  bracket_add_right _ _ _ _ := Subtype.ext (Ring.bracket_add_right _ _ _ _)
  bracket_self_left _ _ := Subtype.ext (Ring.bracket_self_left _ _)
  bracket_self_right _ _ := Subtype.ext (Ring.bracket_self_right _ _)
  fundamental_identity _ _ _ _ _ := Subtype.ext (Ring.fundamental_identity _ _ _ _ _)

/-- Induced `ThreeLie.Algebra R` instance on a 3-Lie subalgebra. -/
instance instThreeLieAlgebra (S : Subalgebra R L) : Algebra R ↥S where
  smul_bracket _ _ _ _ := Subtype.ext (Algebra.smul_bracket _ _ _ _)

/-- Coercing a bracket in `S` to `L` computes the ambient bracket. -/
@[simp, norm_cast] theorem coe_bracket (S : Subalgebra R L) (x y z : S) :
    ((⦃x, y, z⦄ : S) : L) = ⦃(x : L), (y : L), (z : L)⦄ := by rfl

/-- Inclusion of a 3-Lie subalgebra into the ambient algebra. -/
def incl (S : Subalgebra R L) : Hom R S L where
  toLinearMap := S.toSubmodule.subtype
  map_bracket' _ _ _ := rfl

/-- Applying `S.incl` returns the underlying element of `L`. -/
@[simp] theorem incl_apply (S : Subalgebra R L) (x : S) : S.incl x = (x : L) := by rfl

/-- The range of a 3-Lie algebra homomorphism as a 3-Lie subalgebra of the codomain. -/
def range {L₂ : Type w} [Ring L₂] [Algebra R L₂] (f : Hom R L L₂) : Subalgebra R L₂ where
  toSubmodule := LinearMap.range f.toLinearMap
  bracket_mem' := by
    rintro _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩
    exact ⟨⦃x, y, z⦄, by simp⟩

/-- Membership in `range f`. -/
@[simp] theorem mem_range {L₂ : Type w} [Ring L₂] [Algebra R L₂] (f : Hom R L L₂) {y : L₂} :
    y ∈ range f ↔ ∃ x : L, f x = y := by rfl

/-- Canonical `ThreeLie.Equiv` between the underlying subalgebras of two equal subalgebras. -/
def equivOfEq {S₁ S₂ : Subalgebra R L} (h : S₁ = S₂) : Equiv R S₁ S₂ where
  toLinearEquiv := LinearEquiv.ofEq _ _ (congrArg Subalgebra.toSubmodule h)
  map_bracket' _ _ _ := Subtype.ext rfl

/-- Applying `equivOfEq h` preserves underlying elements. -/
@[simp] theorem coe_equivOfEq {S₁ S₂ : Subalgebra R L} (h : S₁ = S₂) (x : S₁) :
    ((equivOfEq h x : S₂) : L) = x := by rfl

/-- The image of a 3-Lie subalgebra under a 3-Lie algebra homomorphism. -/
def map {L₂ : Type w} [Ring L₂] [Algebra R L₂] (f : Hom R L L₂) (S : Subalgebra R L) :
    Subalgebra R L₂ where
  toSubmodule := S.toSubmodule.map f.toLinearMap
  bracket_mem' := by
    rintro _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨⦃x, y, z⦄, S.bracket_mem hx hy hz, f.map_bracket x y z⟩

/-- Membership in the image subalgebra `S.map f`. -/
@[simp, grind =] theorem mem_map {L₂ : Type w} [Ring L₂] [Algebra R L₂] (f : Hom R L L₂)
    (S : Subalgebra R L) (y : L₂) : y ∈ S.map f ↔ ∃ x ∈ S, f x = y := Iff.rfl

end Basic

end Subalgebra

/-! ### Derivations and Lie algebra of derivations -/

/-- An `R`-linear derivation of a 3-Lie `R`-algebra `L`. -/
structure Derivation (R : Type u) (L : Type v) [CommRing R] [Ring L] [Algebra R L]
    extends L →ₗ[R] L where
  /-- The ternary derivation rule `D ⦃x, y, z⦄ = ⦃D x, y, z⦄ + ⦃x, D y, z⦄ + ⦃x, y, D z⦄`. -/
  map_bracket_deriv' : ∀ x y z : L,
    toFun ⦃x, y, z⦄ = ⦃toFun x, y, z⦄ + ⦃x, toFun y, z⦄ + ⦃x, y, toFun z⦄

namespace Derivation

section Basic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {L : Type v} [CommRing R] [Ring L] [Algebra R L]

attribute [coe] Derivation.toLinearMap

/-- Coercion from a 3-Lie derivation to `Module.End R L`. -/
instance instCoeToLinearMap : CoeOut (Derivation R L) (L →ₗ[R] L) := ⟨Derivation.toLinearMap⟩

/-- `FunLike` instance on `ThreeLie.Derivation`. -/
instance instFunLike : FunLike (Derivation R L) L L where
  coe D := D.toFun
  coe_injective D₁ D₂ h := by cases D₁; cases D₂; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `ThreeLie.Derivation`. -/
instance instLinearMapClass : LinearMapClass (Derivation R L) R L L where
  map_add D x y := D.toLinearMap.map_add x y
  map_smulₛₗ D r x := D.toLinearMap.map_smul r x

/-- Underlying function `D.toFun` agrees with coercion `⇑D`. -/
theorem toFun_eq_coe (D : Derivation R L) : D.toFun = ⇑D := by rfl

/-- Coercing through `L →ₗ[R] L` agrees with `⇑D`. -/
@[simp, norm_cast] theorem coe_toLinearMap (D : Derivation R L) :
    ⇑(D : L →ₗ[R] L) = D := by rfl

/-- Evaluation of a constructed derivation. -/
@[simp] theorem mk_apply (f : L →ₗ[R] L) (h) (x : L) :
    (⟨f, h⟩ : Derivation R L) x = f x := by rfl

/-- The ternary derivation identity. -/
theorem map_bracket_deriv (D : Derivation R L) (x y z : L) :
    D ⦃x, y, z⦄ = ⦃D x, y, z⦄ + ⦃x, D y, z⦄ + ⦃x, y, D z⦄ :=
  D.map_bracket_deriv' x y z

/-- Two derivations are equal if they agree pointwise. -/
@[ext] theorem ext {D₁ D₂ : Derivation R L} (h : ∀ x, D₁ x = D₂ x) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

instance instZero : Zero (Derivation R L) :=
  ⟨{ toLinearMap := 0, map_bracket_deriv' := fun _ _ _ ↦ by simp }⟩

@[simp] theorem coe_zero : ⇑(0 : Derivation R L) = 0 := by rfl
@[simp] theorem toLinearMap_zero : ((0 : Derivation R L) : L →ₗ[R] L) = 0 := by rfl
instance instInhabited : Inhabited (Derivation R L) := ⟨0⟩

instance instAdd : Add (Derivation R L) where
  add D₁ D₂ :=
    { toLinearMap := D₁.toLinearMap + D₂.toLinearMap
      map_bracket_deriv' := fun x y z ↦ by
        change D₁ ⦃x, y, z⦄ + D₂ ⦃x, y, z⦄ =
          ⦃D₁ x + D₂ x, y, z⦄ + ⦃x, D₁ y + D₂ y, z⦄ + ⦃x, y, D₁ z + D₂ z⦄
        rw [D₁.map_bracket_deriv, D₂.map_bracket_deriv,
          Ring.add_bracket, Ring.bracket_add_mid, Ring.bracket_add_right]
        abel }

@[simp] theorem coe_add (D₁ D₂ : Derivation R L) : ⇑(D₁ + D₂) = ⇑D₁ + ⇑D₂ := by rfl
@[simp] theorem toLinearMap_add (D₁ D₂ : Derivation R L) :
    ((D₁ + D₂ : Derivation R L) : L →ₗ[R] L) = (D₁ : L →ₗ[R] L) + (D₂ : L →ₗ[R] L) := by rfl

instance instNeg : Neg (Derivation R L) where
  neg D :=
    { toLinearMap := -D.toLinearMap
      map_bracket_deriv' := fun x y z ↦ by
        change -(D ⦃x, y, z⦄) = ⦃-D x, y, z⦄ + ⦃x, -D y, z⦄ + ⦃x, y, -D z⦄
        rw [D.map_bracket_deriv, Ring.neg_bracket, Ring.bracket_neg_mid, Ring.bracket_neg_right]
        abel }

@[simp] theorem coe_neg (D : Derivation R L) : ⇑(-D) = -⇑D := by rfl
@[simp] theorem toLinearMap_neg (D : Derivation R L) :
    ((-D : Derivation R L) : L →ₗ[R] L) = -(D : L →ₗ[R] L) := by rfl

instance instSub : Sub (Derivation R L) where
  sub D₁ D₂ :=
    { toLinearMap := D₁.toLinearMap - D₂.toLinearMap
      map_bracket_deriv' := fun x y z ↦ by
        change D₁ ⦃x, y, z⦄ - D₂ ⦃x, y, z⦄ =
          ⦃D₁ x - D₂ x, y, z⦄ + ⦃x, D₁ y - D₂ y, z⦄ + ⦃x, y, D₁ z - D₂ z⦄
        rw [D₁.map_bracket_deriv, D₂.map_bracket_deriv,
          Ring.sub_bracket, Ring.bracket_sub_mid, Ring.bracket_sub_right]
        abel }

@[simp] theorem coe_sub (D₁ D₂ : Derivation R L) : ⇑(D₁ - D₂) = ⇑D₁ - ⇑D₂ := by rfl
@[simp] theorem toLinearMap_sub (D₁ D₂ : Derivation R L) :
    ((D₁ - D₂ : Derivation R L) : L →ₗ[R] L) = (D₁ : L →ₗ[R] L) - (D₂ : L →ₗ[R] L) := by rfl

instance instSMulNat : SMul ℕ (Derivation R L) where
  smul n D :=
    { toLinearMap := n • D.toLinearMap
      map_bracket_deriv' := fun x y z ↦ by
        change n • D ⦃x, y, z⦄ = ⦃n • D x, y, z⦄ + ⦃x, n • D y, z⦄ + ⦃x, y, n • D z⦄
        rw [D.map_bracket_deriv, Ring.nsmul_bracket, Ring.bracket_nsmul_mid,
          Ring.bracket_nsmul_right, smul_add, smul_add] }

instance instSMulInt : SMul ℤ (Derivation R L) where
  smul k D :=
    { toLinearMap := k • D.toLinearMap
      map_bracket_deriv' := fun x y z ↦ by
        change k • D ⦃x, y, z⦄ = ⦃k • D x, y, z⦄ + ⦃x, k • D y, z⦄ + ⦃x, y, k • D z⦄
        rw [D.map_bracket_deriv, Ring.zsmul_bracket, Ring.bracket_zsmul_mid,
          Ring.bracket_zsmul_right, smul_add, smul_add] }

instance instAddCommGroup : AddCommGroup (Derivation R L) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instSMul : SMul R (Derivation R L) where
  smul r D :=
    { toLinearMap := r • D.toLinearMap
      map_bracket_deriv' := fun x y z ↦ by
        change r • D ⦃x, y, z⦄ = ⦃r • D x, y, z⦄ + ⦃x, r • D y, z⦄ + ⦃x, y, r • D z⦄
        rw [D.map_bracket_deriv, Algebra.smul_bracket_apply, Algebra.bracket_smul_mid,
          Algebra.bracket_smul_right, smul_add, smul_add] }

@[simp] theorem coe_smul (r : R) (D : Derivation R L) : ⇑(r • D) = r • ⇑D := by rfl

@[simp] theorem toLinearMap_smul (r : R) (D : Derivation R L) :
    ((r • D : Derivation R L) : L →ₗ[R] L) = r • (D : L →ₗ[R] L) := by rfl

/-- Injectivity of coercion from `ThreeLie.Derivation` to `L →ₗ[R] L`. -/
theorem toLinearMap_injective :
    Function.Injective (Derivation.toLinearMap : Derivation R L → L →ₗ[R] L) := by
  intro D₁ D₂ h; cases D₁; cases D₂; congr

instance instModule : Module R (Derivation R L) :=
  (toLinearMap_injective (R := R) (L := L)).module R
    { toFun := fun D ↦ (D : L →ₗ[R] L), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- Commutator bracket `[D₁, D₂] = D₁ ∘ D₂ - D₂ ∘ D₁` on `ThreeLie.Derivation R L`. -/
instance instBracket : Bracket (Derivation R L) (Derivation R L) where
  bracket D₁ D₂ :=
    { toLinearMap := ⁅(D₁ : L →ₗ[R] L), (D₂ : L →ₗ[R] L)⁆
      map_bracket_deriv' := fun x y z ↦ by
        change D₁ (D₂ ⦃x, y, z⦄) - D₂ (D₁ ⦃x, y, z⦄) =
          ⦃D₁ (D₂ x) - D₂ (D₁ x), y, z⦄ +
            ⦃x, D₁ (D₂ y) - D₂ (D₁ y), z⦄ +
            ⦃x, y, D₁ (D₂ z) - D₂ (D₁ z)⦄
        rw [D₂.map_bracket_deriv, D₁.map_bracket_deriv,
          map_add, map_add, map_add, map_add,
          D₁.map_bracket_deriv, D₁.map_bracket_deriv, D₁.map_bracket_deriv,
          D₂.map_bracket_deriv, D₂.map_bracket_deriv, D₂.map_bracket_deriv,
          Ring.sub_bracket, Ring.bracket_sub_mid, Ring.bracket_sub_right]
        abel }

/-- The commutator of two 3-Lie derivations evaluates as `D₁ (D₂ x) - D₂ (D₁ x)`. -/
@[simp] theorem bracket_apply (D₁ D₂ : Derivation R L) (x : L) :
    ⁅D₁, D₂⁆ x = D₁ (D₂ x) - D₂ (D₁ x) := by rfl

@[simp] theorem toLinearMap_bracket (D₁ D₂ : Derivation R L) :
    ((⁅D₁, D₂⁆ : Derivation R L) : L →ₗ[R] L) = ⁅(D₁ : L →ₗ[R] L), (D₂ : L →ₗ[R] L)⁆ := by rfl

/-- `ThreeLie.Derivation R L` forms a Lie ring under the commutator bracket. -/
instance instLieRing : LieRing (Derivation R L) where
  add_lie _ _ _ := ext fun x ↦ by simp only [bracket_apply, coe_add, Pi.add_apply, map_add]; abel
  lie_add _ _ _ := ext fun x ↦ by simp only [bracket_apply, coe_add, Pi.add_apply, map_add]; abel
  lie_self _ := ext fun x ↦ by simp only [bracket_apply, sub_self, coe_zero, Pi.zero_apply]
  leibniz_lie _ _ _ := ext fun x ↦ by
    simp only [bracket_apply, coe_add, Pi.add_apply, map_sub]
    abel

/-- `ThreeLie.Derivation R L` forms a Lie `R`-algebra under the commutator bracket. -/
instance instLieAlgebra : LieAlgebra R (Derivation R L) where
  lie_smul r D₁ D₂ := ext fun x ↦ by
    simp only [bracket_apply, coe_smul, Pi.smul_apply, map_smul, smul_sub]

variable (R L) in
/-- Inclusion of `ThreeLie.Derivation R L` into `Module.End R L` as a Lie algebra homomorphism. -/
def toLinearMapLieHom : Derivation R L →ₗ⁅R⁆ Module.End R L where
  toLinearMap :=
    { toFun := fun D ↦ D, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }
  map_lie' := by intro D₁ D₂; rfl

/-- Applying `toLinearMapLieHom R L D` returns the underlying linear map of `D`. -/
@[simp] theorem toLinearMapLieHom_apply (D : Derivation R L) :
    toLinearMapLieHom R L D = (D : L →ₗ[R] L) := by rfl

variable (R L) in
/-- Inner derivation `ad(x, y) : z ↦ ⦃x, y, z⦄` of a 3-Lie algebra. -/
def ad (x y : L) : Derivation R L where
  toLinearMap :=
    { toFun := fun z ↦ ⦃x, y, z⦄
      map_add' := fun z₁ z₂ ↦ Ring.bracket_add_right x y z₁ z₂
      map_smul' := fun r z ↦ by simp }
  map_bracket_deriv' a b c := Ring.fundamental_identity x y a b c

/-- Evaluation of the inner derivation `ad R L x y`. -/
@[simp, grind =] theorem ad_apply (x y z : L) : ad R L x y z = ⦃x, y, z⦄ := by rfl

variable (R L) in
/-- Inner derivations bundled as an `R`-linear map `⋀[R]^2 L →ₗ[R] ThreeLie.Derivation R L`. -/
noncomputable def adWedge : ⋀[R]^2 L →ₗ[R] Derivation R L :=
  let hcoe : ∀ w : Fin 2 → L, (ad R L (w 0) (w 1) : L →ₗ[R] L) = Algebra.leftMulAlt R L w :=
    fun _ ↦ LinearMap.ext fun _ ↦ rfl
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v ↦ ad R L (v 0) (v 1)
      map_update_add' := fun v i x y ↦ toLinearMap_injective <| by
        simpa only [toLinearMap_add, hcoe] using (Algebra.leftMulAlt R L).map_update_add v i x y
      map_update_smul' := fun v i r x ↦ toLinearMap_injective <| by
        simpa only [toLinearMap_smul, hcoe, RingHom.id_apply] using
          (Algebra.leftMulAlt R L).map_update_smul v i r x
      map_eq_zero_of_eq' := fun v i j h hij ↦ toLinearMap_injective <| by
        simpa only [toLinearMap_zero, hcoe] using
          (Algebra.leftMulAlt R L).map_eq_zero_of_eq v h hij }

/-- Evaluating `adWedge R L` on an elementary wedge `x ∧ y` recovers `ad R L x y`. -/
@[simp, grind =] theorem adWedge_ιMulti (x y : L) :
    adWedge R L (exteriorPower.ιMulti R 2 ![x, y]) = ad R L x y := by
  dsimp [adWedge]
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

end Basic

end Derivation

/-! ### Kasymov representations of 3-Lie algebras -/

/-- A Kasymov representation `(V; ρ)` of a 3-Lie `R`-algebra `L` consists of an `R`-module `V` and
an alternating `R`-bilinear map `ρ : ∧² L →ₗ[R] End_R(V)` satisfying Kasymov's two compatibility
identities. -/
@[ext]
structure Rep (R : Type u) (L : Type v) (V : Type w) [CommRing R] [Ring L] [Algebra R L]
    [AddCommGroup V] [Module R V] where
  /-- Alternating bilinear action `L × L → End_R(V)`. -/
  toAlt : L [⋀^Fin 2]→ₗ[R] Module.End R V
  /-- First Kasymov identity: `[ρ(x₁, x₂), ρ(x₃, x₄)] = ρ([x₁, x₂, x₃], x₄) + ρ(x₃, [x₁, x₂, x₄])`.
-/
  lie_act' : ∀ x₁ x₂ x₃ x₄ : L,
    toAlt ![x₁, x₂] ∘ₗ toAlt ![x₃, x₄] - toAlt ![x₃, x₄] ∘ₗ toAlt ![x₁, x₂] =
      toAlt ![⦃x₁, x₂, x₃⦄, x₄] + toAlt ![x₃, ⦃x₁, x₂, x₄⦄]
  /-- Second Kasymov identity:
  `ρ([x₁, x₂, x₃], x₄) = ρ(x₁, x₂) ∘ ρ(x₃, x₄) + ρ(x₂, x₃) ∘ ρ(x₁, x₄) + ρ(x₃, x₁) ∘ ρ(x₂, x₄)`. -/
  act_bracket' : ∀ x₁ x₂ x₃ x₄ : L,
    toAlt ![⦃x₁, x₂, x₃⦄, x₄] =
      toAlt ![x₁, x₂] ∘ₗ toAlt ![x₃, x₄] +
        toAlt ![x₂, x₃] ∘ₗ toAlt ![x₁, x₄] +
        toAlt ![x₃, x₁] ∘ₗ toAlt ![x₂, x₄]

namespace Rep

section Basic

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R] [Ring L] [Algebra R L]
variable [AddCommGroup V] [Module R V]

/-- The action endomorphism `ρ.act x y : V →ₗ[R] V` of a pair `(x, y)` in a 3-Lie representation.
-/
def act (ρ : Rep R L V) (x y : L) : V →ₗ[R] V := ρ.toAlt ![x, y]

/-- Definition of `Rep.act`. -/
theorem act_def (ρ : Rep R L V) (x y : L) : ρ.act x y = ρ.toAlt ![x, y] := by rfl

/-- Evaluating `ρ.toAlt` on any pair `v : Fin 2 → L` yields `ρ.act (v 0) (v 1)`. -/
@[simp] theorem toAlt_apply (ρ : Rep R L V) (v : Fin 2 → L) :
    ρ.toAlt v = ρ.act (v 0) (v 1) := by
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  rfl

/-- First Kasymov identity in terms of `Rep.act`. -/
theorem lie_act (ρ : Rep R L V) (x₁ x₂ x₃ x₄ : L) :
    ρ.act x₁ x₂ ∘ₗ ρ.act x₃ x₄ - ρ.act x₃ x₄ ∘ₗ ρ.act x₁ x₂ =
      ρ.act ⦃x₁, x₂, x₃⦄ x₄ + ρ.act x₃ ⦃x₁, x₂, x₄⦄ :=
  ρ.lie_act' x₁ x₂ x₃ x₄

/-- Second Kasymov identity in terms of `Rep.act`. -/
theorem act_bracket (ρ : Rep R L V) (x₁ x₂ x₃ x₄ : L) :
    ρ.act ⦃x₁, x₂, x₃⦄ x₄ =
      ρ.act x₁ x₂ ∘ₗ ρ.act x₃ x₄ +
        ρ.act x₂ x₃ ∘ₗ ρ.act x₁ x₄ +
        ρ.act x₃ x₁ ∘ₗ ρ.act x₂ x₄ :=
  ρ.act_bracket' x₁ x₂ x₃ x₄

/-- Pointwise form of the first Kasymov identity. -/
theorem act_act_sub (ρ : Rep R L V) (x₁ x₂ x₃ x₄ : L) (v : V) :
    ρ.act x₁ x₂ (ρ.act x₃ x₄ v) - ρ.act x₃ x₄ (ρ.act x₁ x₂ v) =
      ρ.act ⦃x₁, x₂, x₃⦄ x₄ v + ρ.act x₃ ⦃x₁, x₂, x₄⦄ v :=
  LinearMap.congr_fun (ρ.lie_act x₁ x₂ x₃ x₄) v

/-- Pointwise form of the second Kasymov identity. -/
theorem act_bracket_apply (ρ : Rep R L V) (x₁ x₂ x₃ x₄ : L) (v : V) :
    ρ.act ⦃x₁, x₂, x₃⦄ x₄ v =
      ρ.act x₁ x₂ (ρ.act x₃ x₄ v) +
        ρ.act x₂ x₃ (ρ.act x₁ x₄ v) +
        ρ.act x₃ x₁ (ρ.act x₂ x₄ v) :=
  LinearMap.congr_fun (ρ.act_bracket x₁ x₂ x₃ x₄) v

/-- Diagonal vanishing `ρ(x, x) = 0`. -/
@[simp, grind =] theorem act_self (ρ : Rep R L V) (x : L) : ρ.act x x = 0 := by
  rw [act_def]
  exact ρ.toAlt.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

/-- Additivity of `ρ.act` in the first argument. -/
@[simp] theorem act_add_left (ρ : Rep R L V) (x₁ x₂ y : L) :
    ρ.act (x₁ + x₂) y = ρ.act x₁ y + ρ.act x₂ y := by
  have h := ρ.toAlt.map_update_add ![x₁, y] 0 x₁ x₂
  simp only [toAlt_apply, Function.update_apply, Fin.isValue] at h
  exact h

/-- Additivity of `ρ.act` in the second argument. -/
@[simp] theorem act_add_right (ρ : Rep R L V) (x y₁ y₂ : L) :
    ρ.act x (y₁ + y₂) = ρ.act x y₁ + ρ.act x y₂ := by
  have h := ρ.toAlt.map_update_add ![x, y₁] 1 y₁ y₂
  simp only [toAlt_apply, Function.update_apply, Fin.isValue] at h
  exact h

/-- Scalar homogeneity of `ρ.act` in the first argument. -/
@[simp] theorem act_smul_left (ρ : Rep R L V) (r : R) (x y : L) :
    ρ.act (r • x) y = r • ρ.act x y := by
  have h := ρ.toAlt.map_update_smul ![x, y] 0 r x
  simp only [toAlt_apply, Function.update_apply, Fin.isValue] at h
  exact h

/-- Scalar homogeneity of `ρ.act` in the second argument. -/
@[simp] theorem act_smul_right (ρ : Rep R L V) (r : R) (x y : L) :
    ρ.act x (r • y) = r • ρ.act x y := by
  have h := ρ.toAlt.map_update_smul ![x, y] 1 r y
  simp only [toAlt_apply, Function.update_apply, Fin.isValue] at h
  exact h

/-- Zero on the left vanishes in `ρ.act`. -/
@[simp] theorem act_zero_left (ρ : Rep R L V) (y : L) : ρ.act 0 y = 0 := by
  rw [← zero_smul R (0 : L), ρ.act_smul_left, zero_smul]

/-- Zero on the right vanishes in `ρ.act`. -/
@[simp] theorem act_zero_right (ρ : Rep R L V) (x : L) : ρ.act x 0 = 0 := by
  rw [← zero_smul R (0 : L), ρ.act_smul_right, zero_smul]

/-- Negation pulls out of the first argument of `ρ.act`. -/
@[simp] theorem act_neg_left (ρ : Rep R L V) (x y : L) : ρ.act (-x) y = -ρ.act x y := by
  rw [← neg_one_smul R x, act_smul_left, neg_one_smul]

/-- Negation pulls out of the second argument of `ρ.act`. -/
@[simp] theorem act_neg_right (ρ : Rep R L V) (x y : L) : ρ.act x (-y) = -ρ.act x y := by
  rw [← neg_one_smul R y, act_smul_right, neg_one_smul]

/-- Subtraction distributes over the first argument of `ρ.act`. -/
@[simp] theorem act_sub_left (ρ : Rep R L V) (x₁ x₂ y : L) :
    ρ.act (x₁ - x₂) y = ρ.act x₁ y - ρ.act x₂ y := by
  rw [sub_eq_add_neg, act_add_left, act_neg_left, ← sub_eq_add_neg]

/-- Subtraction distributes over the second argument of `ρ.act`. -/
@[simp] theorem act_sub_right (ρ : Rep R L V) (x y₁ y₂ : L) :
    ρ.act x (y₁ - y₂) = ρ.act x y₁ - ρ.act x y₂ := by
  rw [sub_eq_add_neg, act_add_right, act_neg_right, ← sub_eq_add_neg]

/-- Skew-symmetry `ρ(x, y) = -ρ(y, x)` of a 3-Lie representation. -/
theorem act_swap (ρ : Rep R L V) (x y : L) : ρ.act x y = -ρ.act y x := by
  have h := ρ.act_self (x + y)
  rw [act_add_left, act_add_right, act_add_right, act_self, act_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- A representation `ρ` viewed as an `R`-linear map `⋀[R]^2 L →ₗ[R] Module.End R V`. -/
noncomputable def wedgeAct (ρ : Rep R L V) : ⋀[R]^2 L →ₗ[R] Module.End R V :=
  exteriorPower.alternatingMapLinearEquiv ρ.toAlt

/-- Definitional characterization of `ThreeLie.Rep.wedgeAct`. -/
theorem wedgeAct_def (ρ : Rep R L V) :
    ρ.wedgeAct = exteriorPower.alternatingMapLinearEquiv ρ.toAlt := by rfl

/-- Evaluating `ρ.wedgeAct` on an elementary 2-wedge `x ∧ y` gives `ρ.act x y`. -/
@[simp, grind =] theorem wedgeAct_ιMulti (ρ : Rep R L V) (x y : L) :
    ρ.wedgeAct (exteriorPower.ιMulti R 2 ![x, y]) = ρ.act x y := by
  unfold wedgeAct
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, toAlt_apply]
  rfl

/-- Commutator identity for `wedgeAct` with `Algebra.bracketWedge`. -/
theorem wedgeAct_act (ρ : Rep R L V) (X : ⋀[R]^2 L) (z₁ z₂ : L) (v : V) :
    ρ.wedgeAct X (ρ.act z₁ z₂ v) =
      ρ.act (Algebra.bracketWedge R L X z₁) z₂ v +
      ρ.act z₁ (Algebra.bracketWedge R L X z₂) v +
      ρ.act z₁ z₂ (ρ.wedgeAct X v) := by
  have hmem : X ∈ Submodule.span R
      (Set.range (exteriorPower.ιMulti R 2 : (Fin 2 → L) → ⋀[R]^2 L)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨w, rfl⟩
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [hw]
    simp only [wedgeAct_ιMulti, Algebra.bracketWedge_ιMulti]
    exact eq_add_of_sub_eq (ρ.act_act_sub (w 0) (w 1) z₁ z₂ v)
  · simp
  · intro X₁ X₂ _ _ h₁ h₂
    simp only [map_add, LinearMap.add_apply, act_add_left, act_add_right, h₁, h₂]
    abel
  · intro r X₁ _ h₁
    simp only [map_smul, LinearMap.smul_apply, act_smul_left, act_smul_right, h₁, smul_add]

variable (R L V) in
/-- Trivial representation of `L` on `V` with vanishing action. -/
def trivial : Rep R L V where
  toAlt := 0
  lie_act' _ _ _ _ := by simp
  act_bracket' _ _ _ _ := by simp

/-- The trivial representation acts by `0`. -/
@[simp] theorem trivial_act (x y : L) : (trivial R L V).act x y = 0 := by
  rw [act_def]; rfl

instance instInhabited : Inhabited (Rep R L V) := ⟨trivial R L V⟩

variable (R L) in
/-- Adjoint representation `(L; ad)` of a 3-Lie algebra `L` on itself. -/
def adjoint : Rep R L L where
  toAlt := Algebra.leftMulAlt R L
  lie_act' x₁ x₂ x₃ x₄ := LinearMap.ext fun x₅ ↦ by
    change ⦃x₁, x₂, ⦃x₃, x₄, x₅⦄⦄ - ⦃x₃, x₄, ⦃x₁, x₂, x₅⦄⦄ =
      ⦃⦃x₁, x₂, x₃⦄, x₄, x₅⦄ + ⦃x₃, ⦃x₁, x₂, x₄⦄, x₅⦄
    rw [Ring.fundamental_identity x₁ x₂ x₃ x₄ x₅]
    abel
  act_bracket' x₁ x₂ x₃ x₄ := LinearMap.ext fun x₅ ↦ by
    have h := Ring.fundamental_identity x₅ x₄ x₁ x₂ x₃
    rw [Ring.bracket_swap_outer x₅ x₄ ⦃x₁, x₂, x₃⦄,
      Ring.bracket_swap_outer x₅ x₄ x₁, Ring.neg_bracket,
      Ring.bracket_cycle ⦃x₁, x₄, x₅⦄ x₂ x₃,
      Ring.bracket_swap_outer x₅ x₄ x₂, Ring.bracket_neg_mid,
      ← Ring.bracket_cycle x₃ x₁ ⦃x₂, x₄, x₅⦄,
      Ring.bracket_swap_outer x₅ x₄ x₃, Ring.bracket_neg_right] at h
    change ⦃⦃x₁, x₂, x₃⦄, x₄, x₅⦄ =
      ⦃x₁, x₂, ⦃x₃, x₄, x₅⦄⦄ + ⦃x₂, x₃, ⦃x₁, x₄, x₅⦄⦄ + ⦃x₃, x₁, ⦃x₂, x₄, x₅⦄⦄
    rw [← neg_inj, h]
    abel

/-- Applying the adjoint representation evaluates the ternary bracket. -/
@[simp, grind =] theorem adjoint_act_apply (x y z : L) :
    (adjoint R L).act x y z = ⦃x, y, z⦄ := by
  rw [act_def]; rfl

/-- Pullback of a representation `(V; ρ)` of `L₂` along a 3-Lie algebra homomorphism
`f : Hom R L₁ L₂`. -/
def ofHom {L₁ : Type w₁} [Ring L₁] [Algebra R L₁] (f : Hom R L₁ L) (ρ : Rep R L V) :
    Rep R L₁ V where
  toAlt := ρ.toAlt.compLinearMap f.toLinearMap
  lie_act' x₁ x₂ x₃ x₄ := by
    change ρ.toAlt (f ∘ ![x₁, x₂]) ∘ₗ ρ.toAlt (f ∘ ![x₃, x₄]) -
        ρ.toAlt (f ∘ ![x₃, x₄]) ∘ₗ ρ.toAlt (f ∘ ![x₁, x₂]) =
      ρ.toAlt (f ∘ ![⦃x₁, x₂, x₃⦄, x₄]) + ρ.toAlt (f ∘ ![x₃, ⦃x₁, x₂, x₄⦄])
    simp only [toAlt_apply, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      f.map_bracket]
    exact ρ.lie_act (f x₁) (f x₂) (f x₃) (f x₄)
  act_bracket' x₁ x₂ x₃ x₄ := by
    change ρ.toAlt (f ∘ ![⦃x₁, x₂, x₃⦄, x₄]) =
      ρ.toAlt (f ∘ ![x₁, x₂]) ∘ₗ ρ.toAlt (f ∘ ![x₃, x₄]) +
        ρ.toAlt (f ∘ ![x₂, x₃]) ∘ₗ ρ.toAlt (f ∘ ![x₁, x₄]) +
        ρ.toAlt (f ∘ ![x₃, x₁]) ∘ₗ ρ.toAlt (f ∘ ![x₂, x₄])
    simp only [toAlt_apply, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      f.map_bracket]
    exact ρ.act_bracket (f x₁) (f x₂) (f x₃) (f x₄)

/-- Evaluating the pullback representation `(ρ.ofHom f).act x y` yields `ρ.act (f x) (f y)`. -/
@[simp, grind =] theorem ofHom_act {L₁ : Type w₁} [Ring L₁] [Algebra R L₁]
    (f : Hom R L₁ L) (ρ : Rep R L V) (x y : L₁) :
    (ρ.ofHom f).act x y = ρ.act (f x) (f y) := by
  rw [act_def, act_def]
  dsimp [ofHom]
  congr 1; ext i; fin_cases i <;> rfl

end Basic

end Rep

/-! ### Canonical 3-dimensional non-abelian 3-Lie algebra -/

/-- Canonical 3-dimensional 3-Lie algebra over a commutative ring `R`, with standard basis
`e₀, e₁, e₂` and bracket `[e₀, e₁, e₂] = e₀`. -/
structure CanonicalThreeDim (R : Type u) where
  /-- Coordinate tuple in `Fin 3 → R`. -/
  toFun : Fin 3 → R

namespace CanonicalThreeDim

/-- Two elements of `CanonicalThreeDim R` are equal if all coordinates coincide. -/
@[ext] theorem ext {R : Type u} {x y : CanonicalThreeDim R} (h : ∀ i, x.toFun i = y.toFun i) :
    x = y := by
  cases x; cases y; congr; exact funext h

section AlgebraStructure

variable {R : Type u} [CommRing R]

instance instZero : Zero (CanonicalThreeDim R) := ⟨⟨0⟩⟩
instance instAdd : Add (CanonicalThreeDim R) := ⟨fun x y ↦ ⟨x.toFun + y.toFun⟩⟩
instance instNeg : Neg (CanonicalThreeDim R) := ⟨fun x ↦ ⟨-x.toFun⟩⟩
instance instSub : Sub (CanonicalThreeDim R) := ⟨fun x y ↦ ⟨x.toFun - y.toFun⟩⟩
instance instSMulNat : SMul ℕ (CanonicalThreeDim R) := ⟨fun n x ↦ ⟨n • x.toFun⟩⟩
instance instSMulInt : SMul ℤ (CanonicalThreeDim R) := ⟨fun k x ↦ ⟨k • x.toFun⟩⟩
instance instSMul : SMul R (CanonicalThreeDim R) := ⟨fun r x ↦ ⟨r • x.toFun⟩⟩
instance instInhabited : Inhabited (CanonicalThreeDim R) := ⟨0⟩

omit [CommRing R] in
/-- Injectivity of `CanonicalThreeDim.toFun`. -/
theorem toFun_injective : Function.Injective (toFun : CanonicalThreeDim R → Fin 3 → R) :=
  fun _ _ h ↦ ext fun i ↦ congrFun h i

instance instAddCommGroup : AddCommGroup (CanonicalThreeDim R) :=
  (toFun_injective (R := R)).addCommGroup toFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module R (CanonicalThreeDim R) :=
  (toFun_injective (R := R)).module R
    { toFun := toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

variable (R) in
/-- `R`-linear equivalence between `CanonicalThreeDim R` and `Fin 3 → R`. -/
def toFin3 : CanonicalThreeDim R ≃ₗ[R] (Fin 3 → R) where
  toFun := toFun; invFun := mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem toFin3_apply (x : CanonicalThreeDim R) (i : Fin 3) :
    toFin3 R x i = x.toFun i := by rfl
@[simp] theorem toFin3_symm_apply (v : Fin 3 → R) (i : Fin 3) :
    ((toFin3 R).symm v).toFun i = v i := by rfl
@[simp] theorem zero_toFun (i : Fin 3) : (0 : CanonicalThreeDim R).toFun i = 0 := by rfl
@[simp] theorem add_toFun (x y : CanonicalThreeDim R) (i : Fin 3) :
    (x + y).toFun i = x.toFun i + y.toFun i := by rfl
@[simp] theorem neg_toFun (x : CanonicalThreeDim R) (i : Fin 3) :
    (-x).toFun i = -x.toFun i := by rfl
@[simp] theorem sub_toFun (x y : CanonicalThreeDim R) (i : Fin 3) :
    (x - y).toFun i = x.toFun i - y.toFun i := by rfl
@[simp] theorem smul_toFun (r : R) (x : CanonicalThreeDim R) (i : Fin 3) :
    (r • x).toFun i = r * x.toFun i := by rfl

/-- `3 × 3` determinant pairing three elements of `CanonicalThreeDim R`. -/
def det3 (x y z : CanonicalThreeDim R) : R :=
  x.toFun 0 * (y.toFun 1 * z.toFun 2 - y.toFun 2 * z.toFun 1) -
    x.toFun 1 * (y.toFun 0 * z.toFun 2 - y.toFun 2 * z.toFun 0) +
    x.toFun 2 * (y.toFun 0 * z.toFun 1 - y.toFun 1 * z.toFun 0)

private lemma det3_fi (x₁ x₂ x₃ x₄ x₅ : CanonicalThreeDim R) :
    det3 x₁ x₂ ⟨![det3 x₃ x₄ x₅, 0, 0]⟩ =
      det3 ⟨![det3 x₁ x₂ x₃, 0, 0]⟩ x₄ x₅ +
        det3 x₃ ⟨![det3 x₁ x₂ x₄, 0, 0]⟩ x₅ +
        det3 x₃ x₄ ⟨![det3 x₁ x₂ x₅, 0, 0]⟩ := by
  simp only [det3, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- `ThreeLie.Ring` instance on `CanonicalThreeDim R` via `[x, y, z] = det(x, y, z) • e₀`. -/
instance instThreeLieRing : Ring (CanonicalThreeDim R) where
  bracket x y z := ⟨![det3 x y z, 0, 0]⟩
  add_bracket _ _ _ _ := ext fun i ↦ by fin_cases i <;> first | (simp; done) | (simp [det3]; ring)
  bracket_add_mid _ _ _ _ := ext fun i ↦ by
    fin_cases i <;> first | (simp; done) | (simp [det3]; ring)
  bracket_add_right _ _ _ _ := ext fun i ↦ by
    fin_cases i <;> first | (simp; done) | (simp [det3]; ring)
  bracket_self_left _ _ := ext fun i ↦ by fin_cases i <;> first | (simp; done) | (simp [det3]; ring)
  bracket_self_right _ _ := ext fun i ↦ by
    fin_cases i <;> first | (simp; done) | (simp [det3]; ring)
  fundamental_identity x₁ x₂ x₃ x₄ x₅ := ext fun i ↦ by
    fin_cases i <;> first | (simp; done) | simpa using det3_fi x₁ x₂ x₃ x₄ x₅

/-- `ThreeLie.Algebra R` instance on `CanonicalThreeDim R`. -/
instance instThreeLieAlgebra : Algebra R (CanonicalThreeDim R) where
  smul_bracket _ _ _ _ := ext fun i ↦ by
    fin_cases i <;> dsimp [Ring.bracket] <;> first | (simp; done) | (simp [det3]; ring)

/-- Coordinate formula for the bracket on `CanonicalThreeDim R`. -/
@[simp] theorem bracket_toFun (x y z : CanonicalThreeDim R) (i : Fin 3) :
    ⦃x, y, z⦄.toFun i =
      if i = 0 then
        x.toFun 0 * (y.toFun 1 * z.toFun 2 - y.toFun 2 * z.toFun 1) -
          x.toFun 1 * (y.toFun 0 * z.toFun 2 - y.toFun 2 * z.toFun 0) +
          x.toFun 2 * (y.toFun 0 * z.toFun 1 - y.toFun 1 * z.toFun 0)
      else 0 := by fin_cases i <;> rfl

variable (R) in
/-- Standard `i`-th basis vector of `CanonicalThreeDim R`. -/
def basisVec (i : Fin 3) : CanonicalThreeDim R := ⟨Pi.single i 1⟩

/-- Coordinate evaluation of `basisVec R i`. -/
@[simp] theorem basisVec_toFun (i j : Fin 3) :
    (basisVec R i).toFun j = if j = i then 1 else 0 := by
  dsimp [basisVec]; simp [Pi.single_apply]

/-- Fundamental basis bracket `[e₀, e₁, e₂] = e₀` in `CanonicalThreeDim R`. -/
@[simp] theorem bracket_basisVec_zero_one_two :
    ⦃basisVec R 0, basisVec R 1, basisVec R 2⦄ = basisVec R 0 := by
  ext i; fin_cases i <;> simp

/-- Every element of `CanonicalThreeDim R` expands in the basis `e₀, e₁, e₂`. -/
theorem eq_sum_basisVec (x : CanonicalThreeDim R) :
    x = x.toFun 0 • basisVec R 0 + x.toFun 1 • basisVec R 1 + x.toFun 2 • basisVec R 2 := by
  ext i; fin_cases i <;> simp

/-- Over any nontrivial commutative ring `R`, `CanonicalThreeDim R` has a nonvanishing bracket,
so both the 3-Lie algebra and its adjoint representation are nontrivial. -/
theorem exists_bracket_ne_zero [Nontrivial R] :
    ∃ x y z : CanonicalThreeDim R, ⦃x, y, z⦄ ≠ 0 := by
  refine ⟨basisVec R 0, basisVec R 1, basisVec R 2, fun h ↦ one_ne_zero (α := R) ?_⟩
  simpa using congrArg (fun u : CanonicalThreeDim R ↦ u.toFun 0) h

end AlgebraStructure

end CanonicalThreeDim

/-! ### Canonical 4-dimensional simple 3-Lie algebra -/

/-- Canonical 4-dimensional simple 3-Lie algebra `A₄` over a commutative ring `R`, with standard
basis `e₀, e₁, e₂, e₃` and ternary cross-product bracket `[e_i, e_j, e_k] = ε_{ijkl} e_l`. -/
structure CanonicalFourDim (R : Type u) where
  /-- Coordinate tuple in `Fin 4 → R`. -/
  toFun : Fin 4 → R

namespace CanonicalFourDim

/-- Two elements of `CanonicalFourDim R` are equal if all coordinates coincide. -/
@[ext] theorem ext {R : Type u} {x y : CanonicalFourDim R} (h : ∀ i, x.toFun i = y.toFun i) :
    x = y := by cases x; cases y; congr; exact funext h

section AlgebraStructure

variable {R : Type u} [CommRing R]

instance instZero : Zero (CanonicalFourDim R) := ⟨⟨0⟩⟩
instance instAdd : Add (CanonicalFourDim R) := ⟨fun x y ↦ ⟨x.toFun + y.toFun⟩⟩
instance instNeg : Neg (CanonicalFourDim R) := ⟨fun x ↦ ⟨-x.toFun⟩⟩
instance instSub : Sub (CanonicalFourDim R) := ⟨fun x y ↦ ⟨x.toFun - y.toFun⟩⟩
instance instSMulNat : SMul ℕ (CanonicalFourDim R) := ⟨fun n x ↦ ⟨n • x.toFun⟩⟩
instance instSMulInt : SMul ℤ (CanonicalFourDim R) := ⟨fun k x ↦ ⟨k • x.toFun⟩⟩
instance instSMul : SMul R (CanonicalFourDim R) := ⟨fun r x ↦ ⟨r • x.toFun⟩⟩
instance instInhabited : Inhabited (CanonicalFourDim R) := ⟨0⟩

omit [CommRing R] in
/-- Injectivity of `CanonicalFourDim.toFun`. -/
theorem toFun_injective : Function.Injective (toFun : CanonicalFourDim R → Fin 4 → R) :=
  fun _ _ h ↦ ext fun i ↦ congrFun h i

instance instAddCommGroup : AddCommGroup (CanonicalFourDim R) :=
  (toFun_injective (R := R)).addCommGroup toFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module R (CanonicalFourDim R) :=
  (toFun_injective (R := R)).module R
    { toFun := toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

variable (R) in
/-- `R`-linear equivalence between `CanonicalFourDim R` and `Fin 4 → R`. -/
@[expose] def toFin4 : CanonicalFourDim R ≃ₗ[R] (Fin 4 → R) where
  toFun := toFun; invFun := mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem toFin4_apply (x : CanonicalFourDim R) (i : Fin 4) :
    toFin4 R x i = x.toFun i := by rfl
@[simp] theorem toFin4_symm_apply (v : Fin 4 → R) (i : Fin 4) :
    ((toFin4 R).symm v).toFun i = v i := by rfl
@[simp] theorem zero_toFun (i : Fin 4) : (0 : CanonicalFourDim R).toFun i = 0 := by rfl
@[simp] theorem add_toFun (x y : CanonicalFourDim R) (i : Fin 4) :
    (x + y).toFun i = x.toFun i + y.toFun i := by rfl
@[simp] theorem neg_toFun (x : CanonicalFourDim R) (i : Fin 4) :
    (-x).toFun i = -x.toFun i := by rfl
@[simp] theorem sub_toFun (x y : CanonicalFourDim R) (i : Fin 4) :
    (x - y).toFun i = x.toFun i - y.toFun i := by rfl
@[simp] theorem smul_toFun (r : R) (x : CanonicalFourDim R) (i : Fin 4) :
    (r • x).toFun i = r * x.toFun i := by rfl

/-- Coordinate-wise ternary cross product on `CanonicalFourDim R`. -/
@[expose] def cross4 (x y z : CanonicalFourDim R) (i : Fin 4) : R :=
  let f := x.toFun; let g := y.toFun; let h := z.toFun
  match i with
  | 0 => -(f 1 * (g 2 * h 3 - g 3 * h 2) - f 2 * (g 1 * h 3 - g 3 * h 1) +
      f 3 * (g 1 * h 2 - g 2 * h 1))
  | 1 => f 0 * (g 2 * h 3 - g 3 * h 2) - f 2 * (g 0 * h 3 - g 3 * h 0) +
      f 3 * (g 0 * h 2 - g 2 * h 0)
  | 2 => -(f 0 * (g 1 * h 3 - g 3 * h 1) - f 1 * (g 0 * h 3 - g 3 * h 0) +
      f 3 * (g 0 * h 1 - g 1 * h 0))
  | 3 => f 0 * (g 1 * h 2 - g 2 * h 1) - f 1 * (g 0 * h 2 - g 2 * h 0) +
      f 2 * (g 0 * h 1 - g 1 * h 0)

private lemma cross4_fi (x₁ x₂ x₃ x₄ x₅ : CanonicalFourDim R) (i : Fin 4) :
    cross4 x₁ x₂ ⟨cross4 x₃ x₄ x₅⟩ i =
      cross4 ⟨cross4 x₁ x₂ x₃⟩ x₄ x₅ i + cross4 x₃ ⟨cross4 x₁ x₂ x₄⟩ x₅ i +
        cross4 x₃ x₄ ⟨cross4 x₁ x₂ x₅⟩ i := by
  fin_cases i <;> dsimp only [cross4] <;> ring

/-- `ThreeLie.Ring` instance on `CanonicalFourDim R` via the ternary cross product. -/
instance instThreeLieRing : Ring (CanonicalFourDim R) where
  bracket x y z := ⟨cross4 x y z⟩
  add_bracket _ _ _ _ := ext fun i ↦ by fin_cases i <;> simp [cross4] <;> ring
  bracket_add_mid _ _ _ _ := ext fun i ↦ by fin_cases i <;> simp [cross4] <;> ring
  bracket_add_right _ _ _ _ := ext fun i ↦ by fin_cases i <;> simp [cross4] <;> ring
  bracket_self_left _ _ := ext fun i ↦ by fin_cases i <;> simp [cross4] <;> ring
  bracket_self_right _ _ := ext fun i ↦ by fin_cases i <;> simp [cross4] <;> ring
  fundamental_identity x₁ x₂ x₃ x₄ x₅ := by exact ext (cross4_fi x₁ x₂ x₃ x₄ x₅)

/-- `ThreeLie.Algebra R` instance on `CanonicalFourDim R`. -/
instance instThreeLieAlgebra : Algebra R (CanonicalFourDim R) where
  smul_bracket _ _ _ _ := ext fun i ↦ by
    fin_cases i <;> dsimp [Ring.bracket] <;> simp [cross4] <;> ring

/-- Coordinate formula for the bracket on `CanonicalFourDim R`. -/
@[simp] theorem bracket_toFun (x y z : CanonicalFourDim R) (i : Fin 4) :
    ⦃x, y, z⦄.toFun i = cross4 x y z i := by rfl

variable (R) in
/-- Standard `i`-th basis vector of `CanonicalFourDim R`. -/
def basisVec (i : Fin 4) : CanonicalFourDim R := ⟨Pi.single i 1⟩

/-- Coordinate evaluation of `basisVec R i`. -/
@[simp] theorem basisVec_toFun (i j : Fin 4) :
    (basisVec R i).toFun j = if j = i then 1 else 0 := by
  dsimp [basisVec]; simp [Pi.single_apply]

/-- Fundamental basis bracket `[e₀, e₁, e₂] = e₃` in `CanonicalFourDim R`. -/
@[simp] theorem bracket_basisVec_zero_one_two :
    ⦃basisVec R 0, basisVec R 1, basisVec R 2⦄ = basisVec R 3 := by
  ext i; fin_cases i <;> simp [cross4]

/-- Fundamental basis bracket `[e₁, e₂, e₃] = -e₀` in `CanonicalFourDim R`. -/
@[simp] theorem bracket_basisVec_one_two_three :
    ⦃basisVec R 1, basisVec R 2, basisVec R 3⦄ = -basisVec R 0 := by
  ext i; fin_cases i <;> simp [cross4]

/-- Over any nontrivial commutative ring `R`, `CanonicalFourDim R` has a nonvanishing bracket. -/
theorem exists_bracket_ne_zero [Nontrivial R] :
    ∃ x y z : CanonicalFourDim R, ⦃x, y, z⦄ ≠ 0 := by
  refine ⟨basisVec R 0, basisVec R 1, basisVec R 2, fun h ↦ one_ne_zero (α := R) ?_⟩
  simpa using congrArg (fun u : CanonicalFourDim R ↦ u.toFun 3) h

end AlgebraStructure

end CanonicalFourDim

end ThreeLie
