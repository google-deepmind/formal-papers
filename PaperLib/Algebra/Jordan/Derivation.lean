module

public import PaperLib.Algebra.Jordan.QuadraticOperator

import Mathlib.Algebra.Lie.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Inner Derivations, Structure Lie Algebras, and Tits–Kantor–Koecher Construction

For a commutative Jordan algebra `J` over a commutative ring `R` with `2` invertible, we develop:

1. **Inner derivations**: `CommJordan.innerDerivationBilin`, derivation calculus on `quadOp`,
   `polarizedQuadOp`, `triple`, and `tripleMulOp`, and `CommJordan.innerDerivationIdeal`.
2. **Paired structure Lie algebra**: `CommJordan.structureLieAlgebra`, swap involution
   `CommJordan.structureSwapEquiv`, embeddings, inner structure pairs, and unital rigidity.
3. **Tits–Kantor–Koecher Lie algebra**: `CommJordan.TKKLieAlgebra` on
   $J \oplus \mathfrak{str}_R(J) \oplus J$, grading, involution, triple recovery, and
   $\mathfrak{sl}_2$-triples.

## Main declarations

- `CommJordan.innerDerivationBilin`, `CommJordan.innerDerivationIdeal`,
  `CommJordan.innerDerivationIdeal_induction`, `CommJordan.lie_derivation_quadOp`,
  `CommJordan.derivation_apply_triple`, `CommJordan.lie_derivation_tripleMulOp`,
  `CommJordan.lie_derivation_jordanInnerDerivation`
- `CommJordan.structureLieAlgebra`, `CommJordan.structureSwapEquiv`,
  `CommJordan.derivationToStructureLieHom`, `CommJordan.lie_mulLeft_tripleMulOp`,
  `CommJordan.mulLeftToStructureLinearMap`, `CommJordan.lie_tripleMulOp_tripleMulOp`,
  `CommJordan.innerStructurePair`, `CommJordan.innerStructureBilin`,
  `CommJordan.structureLieAlgebra_snd_apply`, `CommJordan.structureLieAlgebra_fst_injective`
- `CommJordan.TKKLieAlgebra`, `CommJordan.TKKLieAlgebra.gradeNeg`,
  `CommJordan.TKKLieAlgebra.gradeZero`, `CommJordan.TKKLieAlgebra.gradePos`,
  `CommJordan.TKKLieAlgebra.swapEquiv`, `CommJordan.TKKLieAlgebra.lie_lie_inlNeg`,
  `CommJordan.TKKLieAlgebra.lie_lie_inlNeg_eq_invOf_two_smul_triple`,
  `CommJordan.TKKLieAlgebra.two_smul_lie_lie_inlNeg`, `CommJordan.TKKLieAlgebra.gradingElem`,
  `CommJordan.TKKLieAlgebra.sl2E`, `CommJordan.TKKLieAlgebra.sl2F`, `CommJordan.TKKLieAlgebra.sl2H`,
  `CommJordan.TKKLieAlgebra.sl2H_eq_two_smul_gradingElem`
-/

public section

namespace CommJordan

open PaperLib.CommJordan
open scoped PaperLib.CommJordan

attribute [local instance 100] LieRing.ofAssociativeRing

section PrivateHelpers

variable (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J]

private lemma tripleMulOp_sub_left (x₁ x₂ y : J) :
    tripleMulOp R (x₁ - x₂) y = tripleMulOp R x₁ y - tripleMulOp R x₂ y := by
  rw [sub_eq_add_neg, tripleMulOp_add_left, tripleMulOp_neg_left, ← sub_eq_add_neg]

private lemma tripleMulOp_sub_right (x y₁ y₂ : J) :
    tripleMulOp R x (y₁ - y₂) = tripleMulOp R x y₁ - tripleMulOp R x y₂ := by
  rw [sub_eq_add_neg, tripleMulOp_add_right, tripleMulOp_neg_right, ← sub_eq_add_neg]

end PrivateHelpers
/-! ### 1. Inner derivations, derivation calculus, and the inner derivation Lie ideal -/

section InnerDerivations

variable (R J : Type*) [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsScalarTower R J J] [IsCommJordan J] [Invertible (2 : R)]
/-- The `R`-bilinear inner derivation map $(x, y) \mapsto D_{x, y} = [L_x, L_y]$ valued in
`TauCeti.derivationLieAlgebra R J`. -/
def innerDerivationBilin : J →ₗ[R] J →ₗ[R] TauCeti.derivationLieAlgebra R J :=
  LinearMap.mk₂ R (fun x y ↦ TauCeti.jordanInnerDerivation R x y)
    (fun _ _ _ ↦ TauCeti.derivationLieAlgebra.ext fun _ ↦ by
      simp only [AddMemClass.coe_add, LinearMap.add_apply, TauCeti.jordanInnerDerivation_apply,
        add_mul, mul_add]; abel)
    (fun _ _ _ ↦ TauCeti.derivationLieAlgebra.ext fun _ ↦ by
      simp [smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun _ _ _ ↦ TauCeti.derivationLieAlgebra.ext fun _ ↦ by
      simp only [AddMemClass.coe_add, LinearMap.add_apply, TauCeti.jordanInnerDerivation_apply,
        add_mul, mul_add]; abel)
    (fun _ _ _ ↦ TauCeti.derivationLieAlgebra.ext fun _ ↦ by
      simp [smul_mul_assoc, mul_smul_comm, smul_sub])

/-- Evaluation of `CommJordan.innerDerivationBilin` recovers `TauCeti.jordanInnerDerivation`. -/
@[simp, grind =] theorem innerDerivationBilin_apply (x y : J) :
    innerDerivationBilin R J x y = TauCeti.jordanInnerDerivation R x y := by rfl
variable {J}
/-- Alternating property $D_{x, x} = 0$ of Jordan inner derivations. -/
@[simp] theorem jordanInnerDerivation_self (x : J) : TauCeti.jordanInnerDerivation R x x = 0 :=
  TauCeti.derivationLieAlgebra.ext fun _ ↦ by simp

/-- Skew-symmetry $D_{x, y} = -D_{y, x}$ of Jordan inner derivations. -/
theorem jordanInnerDerivation_skew (x y : J) :
    TauCeti.jordanInnerDerivation R x y = -TauCeti.jordanInnerDerivation R y x :=
  TauCeti.derivationLieAlgebra.ext fun _ ↦ by simp [neg_sub]

/-- Power vanishing $D_{x, x \circ x} = 0$ of Jordan inner derivations. -/
@[simp] theorem jordanInnerDerivation_mul_self_right (x : J) :
    TauCeti.jordanInnerDerivation R x (x * x) = 0 :=
  TauCeti.derivationLieAlgebra.ext fun z ↦ by
    simp only [TauCeti.jordanInnerDerivation_apply, ZeroMemClass.coe_zero, LinearMap.zero_apply]
    have h := IsCommJordan.lmul_comm_rmul_rmul x z
    rw [mul_comm (x * z) (x * x), mul_comm z (x * x)] at h; exact sub_eq_zero.mpr h.symm

/-- Left power vanishing $D_{x \circ x, x} = 0$ of Jordan inner derivations. -/
@[simp] theorem jordanInnerDerivation_mul_self_left (x : J) :
    TauCeti.jordanInnerDerivation R (x * x) x = 0 := by
  rw [jordanInnerDerivation_skew R (x * x) x, jordanInnerDerivation_mul_self_right R x, neg_zero]

/-- Cyclic identity $D_{x, y \circ z} + D_{y, z \circ x} + D_{z, x \circ y} = 0$ in
`TauCeti.derivationLieAlgebra R J`. -/
theorem jordanInnerDerivation_add_cyclic (x y z : J) :
    TauCeti.jordanInnerDerivation R x (y * z) + TauCeti.jordanInnerDerivation R y (z * x) +
      TauCeti.jordanInnerDerivation R z (x * y) = 0 :=
  TauCeti.derivationLieAlgebra.ext fun u ↦ by
    simpa only [AddMemClass.coe_add, ZeroMemClass.coe_zero, LinearMap.add_apply,
      TauCeti.jordanInnerDerivation_apply, Ring.lie_def, LinearMap.sub_apply,
      _root_.mul_apply_eq_comp, LinearMap.mulLeft_apply, LinearMap.zero_apply] using
      DFunLike.congr_fun (lie_mulLeft_add_cyclic R x y z) u

end InnerDerivations
section DerivationCalculus

variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsScalarTower R J J]
/-- Commutator $[D, L_x] = L_{D(x)}$ for any derivation `D : TauCeti.derivationLieAlgebra R J`. -/
theorem lie_derivation_mulLeft (D : TauCeti.derivationLieAlgebra R J) (x : J) :
    ⁅(D : Module.End R J), LinearMap.mulLeft R x⁆ =
      LinearMap.mulLeft R ((D : Module.End R J) x) := by
  ext y; simp [Ring.lie_def]

/-- Action of a derivation on a square: $D(x \circ x) = 2(x \circ D(x))$. -/
theorem derivation_apply_mul_self (D : TauCeti.derivationLieAlgebra R J) (x : J) :
    (D : Module.End R J) (x * x) = (2 : R) • (x * (D : Module.End R J) x) := by
  rw [TauCeti.derivationLieAlgebra.leibniz, mul_comm ((D : Module.End R J) x) x, two_smul]

/-- Commutator $[D, U_x] = U_{D(x), x}$ of a derivation with McCrimmon's quadratic operator
over any commutative ring `R`. -/
theorem lie_derivation_quadOp (D : TauCeti.derivationLieAlgebra R J) (x : J) :
    ⁅(D : Module.End R J), quadOp R x⁆ = polarizedQuadOp R ((D : Module.End R J) x) x := by
  rw [polarizedQuadOp_comm]
  ext y
  rw [polarizedQuadOp_apply, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    _root_.mul_apply_eq_comp, triple_apply, quadOp_apply, quadOp_apply, map_sub, map_smul,
    TauCeti.derivationLieAlgebra.leibniz, TauCeti.derivationLieAlgebra.leibniz,
    TauCeti.derivationLieAlgebra.leibniz, derivation_apply_mul_self]
  simp only [smul_add, mul_add, smul_mul_assoc]
  rw [mul_comm x ((D : Module.End R J) x * y), mul_comm ((D : Module.End R J) x) (x * y)]; module

/-- Leibniz rule $D(\{x, y, z\}) = \{D(x), y, z\} + \{x, D(y), z\} + \{x, y, D(z)\}$ for a
derivation acting on the Jordan triple product. -/
theorem derivation_apply_triple (D : TauCeti.derivationLieAlgebra R J) (x y z : J) :
    (D : Module.End R J) (triple R x y z) =
      triple R ((D : Module.End R J) x) y z + triple R x ((D : Module.End R J) y) z +
        triple R x y ((D : Module.End R J) z) := by
  simp only [triple_apply, map_smul, map_sub, map_add, TauCeti.derivationLieAlgebra.leibniz,
    add_mul]
  rw [mul_comm ((D : Module.End R J) x * z) y, mul_comm (x * (D : Module.End R J) z) y]; module

/-- Commutator $[D, V_{x, y}] = V_{D(x), y} + V_{x, D(y)}$ of a derivation with the triple
multiplication operator `CommJordan.tripleMulOp`. -/
theorem lie_derivation_tripleMulOp (D : TauCeti.derivationLieAlgebra R J) (x y : J) :
    ⁅(D : Module.End R J), tripleMulOp R x y⁆ =
      tripleMulOp R ((D : Module.End R J) x) y + tripleMulOp R x ((D : Module.End R J) y) := by
  ext z
  simp only [Ring.lie_def, LinearMap.add_apply, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    tripleMulOp_apply, map_add, map_sub, TauCeti.derivationLieAlgebra.leibniz, add_mul, mul_add]
  abel

end DerivationCalculus
section InnerDerivationIdeal

variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsScalarTower R J J] [IsCommJordan J] [Invertible (2 : R)]
/-- Commutator $[D, D_{x, y}] = D_{D(x), y} + D_{x, D(y)}$ in `TauCeti.derivationLieAlgebra R J`. -/
theorem lie_derivation_jordanInnerDerivation (D : TauCeti.derivationLieAlgebra R J) (x y : J) :
    ⁅D, TauCeti.jordanInnerDerivation R x y⁆ =
      TauCeti.jordanInnerDerivation R ((D : Module.End R J) x) y +
        TauCeti.jordanInnerDerivation R x ((D : Module.End R J) y) :=
  TauCeti.derivationLieAlgebra.ext fun _ ↦ by
    simp only [LieSubalgebra.coe_bracket, AddMemClass.coe_add, Ring.lie_def, LinearMap.sub_apply,
      LinearMap.add_apply, _root_.mul_apply_eq_comp, TauCeti.jordanInnerDerivation_apply, map_sub,
      TauCeti.derivationLieAlgebra.leibniz, mul_add]; abel

variable (R J) in
/-- The Lie ideal $\mathrm{IDer}_R(J) \subseteq \mathrm{Der}_R(J)$ spanned over `R` by all Jordan
inner derivations $D_{x, y} = [L_x, L_y]$. -/
def innerDerivationIdeal : LieIdeal R (TauCeti.derivationLieAlgebra R J) where
  toSubmodule := Submodule.span R {E | ∃ x y : J, TauCeti.jordanInnerDerivation R x y = E}
  lie_mem {_ _} hE := by
    induction hE using Submodule.span_induction with
    | mem _ hE =>
      obtain ⟨x, y, rfl⟩ := hE; rw [lie_derivation_jordanInnerDerivation]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨_, _, rfl⟩)
        (Submodule.subset_span ⟨_, _, rfl⟩)
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ r ih

/-- Every Jordan inner derivation belongs to `CommJordan.innerDerivationIdeal R J`. -/
theorem jordanInnerDerivation_mem_innerDerivationIdeal (x y : J) :
    TauCeti.jordanInnerDerivation R x y ∈ innerDerivationIdeal R J :=
  Submodule.subset_span ⟨x, y, rfl⟩

/-- The underlying `R`-submodule of `CommJordan.innerDerivationIdeal` is the span of all inner
derivations. -/
theorem toSubmodule_innerDerivationIdeal :
    (innerDerivationIdeal R J : Submodule R (TauCeti.derivationLieAlgebra R J)) =
      Submodule.span R {E | ∃ x y : J, TauCeti.jordanInnerDerivation R x y = E} := by rfl

/-- Span induction principle for `CommJordan.innerDerivationIdeal`. -/
@[elab_as_elim]
theorem innerDerivationIdeal_induction
    {motive : (E : TauCeti.derivationLieAlgebra R J) → E ∈ innerDerivationIdeal R J → Prop}
    (inner : ∀ x y : J, motive (TauCeti.jordanInnerDerivation R x y)
      (jordanInnerDerivation_mem_innerDerivationIdeal x y))
    (zero : motive 0 (LieSubmodule.zero_mem _))
    (add : ∀ E₁ E₂ h₁ h₂, motive E₁ h₁ → motive E₂ h₂ → motive (E₁ + E₂) (add_mem h₁ h₂))
    (smul : ∀ (r : R) E hE, motive E hE → motive (r • E) (SMulMemClass.smul_mem r hE))
    {E : TauCeti.derivationLieAlgebra R J} (hE : E ∈ innerDerivationIdeal R J) :
    motive E hE := by
  induction hE using Submodule.span_induction with
  | mem _ hE => obtain ⟨x, y, rfl⟩ := hE; exact inner x y
  | zero => exact zero
  | add E₁ E₂ _ _ ih₁ ih₂ => exact add E₁ E₂ _ _ ih₁ ih₂
  | smul r E _ ih => exact smul r E _ ih

end InnerDerivationIdeal
/-! ### 2. Paired structure Lie algebra, canonical embeddings, and unital rigidity -/

section StructureLieAlgebra

variable (R J : Type*) [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J]
/-- The paired structure Lie algebra $\mathfrak{str}_R(J) \subseteq \mathrm{End}_R(J) \times
\mathrm{End}_R(J)$ of pairs `(T, S)` satisfying $[T, V_{x, y}] = V_{T x, y} + V_{x, S y}$ and
$[S, V_{x, y}] = V_{S x, y} + V_{x, T y}$ for all `x y : J`. -/
def structureLieAlgebra : LieSubalgebra R (Module.End R J × Module.End R J) where
  carrier := {p | ∀ x y : J,
    ⁅p.1, tripleMulOp R x y⁆ = tripleMulOp R (p.1 x) y + tripleMulOp R x (p.2 y) ∧
    ⁅p.2, tripleMulOp R x y⁆ = tripleMulOp R (p.2 x) y + tripleMulOp R x (p.1 y)}
  zero_mem' x y := by
    change ⁅(0 : Module.End R J), tripleMulOp R x y⁆ =
        tripleMulOp R 0 y + tripleMulOp R x 0 ∧
      ⁅(0 : Module.End R J), tripleMulOp R x y⁆ = tripleMulOp R 0 y + tripleMulOp R x 0
    rw [zero_lie, tripleMulOp_zero_left, tripleMulOp_zero_right, add_zero]
    exact ⟨rfl, rfl⟩
  add_mem' {p q} hp hq x y := by
    change ⁅p.1 + q.1, tripleMulOp R x y⁆ =
        tripleMulOp R ((p.1 + q.1) x) y + tripleMulOp R x ((p.2 + q.2) y) ∧
      ⁅p.2 + q.2, tripleMulOp R x y⁆ =
        tripleMulOp R ((p.2 + q.2) x) y + tripleMulOp R x ((p.1 + q.1) y)
    obtain ⟨hp1, hp2⟩ := hp x y; obtain ⟨hq1, hq2⟩ := hq x y
    simp only [add_lie, LinearMap.add_apply, tripleMulOp_add_left, tripleMulOp_add_right,
      hp1, hp2, hq1, hq2]
    exact ⟨by abel, by abel⟩
  smul_mem' r {p} hp x y := by
    change ⁅r • p.1, tripleMulOp R x y⁆ =
        tripleMulOp R ((r • p.1) x) y + tripleMulOp R x ((r • p.2) y) ∧
      ⁅r • p.2, tripleMulOp R x y⁆ =
        tripleMulOp R ((r • p.2) x) y + tripleMulOp R x ((r • p.1) y)
    obtain ⟨hp1, hp2⟩ := hp x y
    simp only [smul_lie, LinearMap.smul_apply, tripleMulOp_smul_left, tripleMulOp_smul_right,
      hp1, hp2, smul_add, and_self]
  lie_mem' {p q} hp hq x y := by
    have comm_step : ∀ (T₁ S₁ T₂ S₂ : Module.End R J),
        (∀ a b : J, ⁅T₁, tripleMulOp R a b⁆ = tripleMulOp R (T₁ a) b + tripleMulOp R a (S₁ b)) →
        (∀ a b : J, ⁅T₂, tripleMulOp R a b⁆ = tripleMulOp R (T₂ a) b + tripleMulOp R a (S₂ b)) →
        ⁅⁅T₁, T₂⁆, tripleMulOp R x y⁆ =
          tripleMulOp R (⁅T₁, T₂⁆ x) y + tripleMulOp R x (⁅S₁, S₂⁆ y) :=
      fun T₁ S₁ T₂ S₂ h₁ h₂ ↦ by
        have hj : ⁅⁅T₁, T₂⁆, tripleMulOp R x y⁆ =
            ⁅T₁, ⁅T₂, tripleMulOp R x y⁆⁆ - ⁅T₂, ⁅T₁, tripleMulOp R x y⁆⁆ := by
          linear_combination (norm := abel) -leibniz_lie T₁ T₂ (tripleMulOp R x y)
        rw [hj, h₂ x y, h₁ x y, lie_add, lie_add, h₁ (T₂ x) y, h₁ x (S₂ y), h₂ (T₁ x) y,
          h₂ x (S₁ y)]
        have hT : ⁅T₁, T₂⁆ x = T₁ (T₂ x) - T₂ (T₁ x) := rfl
        have hS : ⁅S₁, S₂⁆ y = S₁ (S₂ y) - S₂ (S₁ y) := rfl
        rw [hT, hS, tripleMulOp_sub_left, tripleMulOp_sub_right]; abel
    exact ⟨comm_step p.1 p.2 q.1 q.2 (fun a b ↦ (hp a b).1) (fun a b ↦ (hq a b).1),
      comm_step p.2 p.1 q.2 q.1 (fun a b ↦ (hp a b).2) (fun a b ↦ (hq a b).2)⟩

/-- Definitional carrier of `CommJordan.structureLieAlgebra`. -/
theorem structureLieAlgebra_def :
    (structureLieAlgebra R J : Set (Module.End R J × Module.End R J)) =
      {p | ∀ x y : J,
        ⁅p.1, tripleMulOp R x y⁆ = tripleMulOp R (p.1 x) y + tripleMulOp R x (p.2 y) ∧
        ⁅p.2, tripleMulOp R x y⁆ = tripleMulOp R (p.2 x) y + tripleMulOp R x (p.1 y)} := by rfl
variable {R J}
/-- Membership characterization for `CommJordan.structureLieAlgebra`. -/
@[grind =] theorem mem_structureLieAlgebra_iff {p : Module.End R J × Module.End R J} :
    p ∈ structureLieAlgebra R J ↔
      ∀ x y : J,
        ⁅p.1, tripleMulOp R x y⁆ = tripleMulOp R (p.1 x) y + tripleMulOp R x (p.2 y) ∧
        ⁅p.2, tripleMulOp R x y⁆ = tripleMulOp R (p.2 x) y + tripleMulOp R x (p.1 y) := Iff.rfl

/-- Coordinate swap `(T, S) ↦ (S, T)` preserves `CommJordan.structureLieAlgebra`. -/
theorem swap_mem_structureLieAlgebra (p : structureLieAlgebra R J) :
    (p.val.2, p.val.1) ∈ structureLieAlgebra R J := fun x y ↦ (p.property x y).symm

/-- The canonical involutive Lie algebra automorphism $(T, S)^\star = (S, T)$ of
`CommJordan.structureLieAlgebra R J`. -/
def structureSwapEquiv : structureLieAlgebra R J ≃ₗ⁅R⁆ structureLieAlgebra R J where
  toFun p := ⟨(p.val.2, p.val.1), swap_mem_structureLieAlgebra p⟩
  invFun p := ⟨(p.val.2, p.val.1), swap_mem_structureLieAlgebra p⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; map_lie' := rfl
  left_inv _ := Subtype.ext (Prod.ext rfl rfl); right_inv _ := Subtype.ext (Prod.ext rfl rfl)

/-- Underlying endomorphism pair of `CommJordan.structureSwapEquiv p`. -/
@[simp, grind =] theorem coe_structureSwapEquiv_apply (p : structureLieAlgebra R J) :
    (structureSwapEquiv p : Module.End R J × Module.End R J) = (p.val.2, p.val.1) := (rfl)

/-- Evaluation of `CommJordan.structureSwapEquiv` as a subtype element. -/
theorem structureSwapEquiv_apply (p : structureLieAlgebra R J) :
    structureSwapEquiv p = ⟨(p.val.2, p.val.1), swap_mem_structureLieAlgebra p⟩ := (rfl)

/-- `CommJordan.structureSwapEquiv` is its own inverse. -/
@[simp] theorem structureSwapEquiv_symm :
    (structureSwapEquiv : structureLieAlgebra R J ≃ₗ⁅R⁆ structureLieAlgebra R J).symm =
      structureSwapEquiv := (rfl)

/-- Inverse evaluation of `CommJordan.structureSwapEquiv`. -/
theorem structureSwapEquiv_symm_apply (p : structureLieAlgebra R J) :
    structureSwapEquiv.symm p = ⟨(p.val.2, p.val.1), swap_mem_structureLieAlgebra p⟩ := (rfl)

/-- Involutivity of `CommJordan.structureSwapEquiv`. -/
@[simp] theorem structureSwapEquiv_apply_apply (p : structureLieAlgebra R J) :
    structureSwapEquiv (structureSwapEquiv p) = p := Subtype.ext (Prod.ext rfl rfl)

end StructureLieAlgebra
section DerivationToStructure

variable (R J : Type*) [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsScalarTower R J J]
/-- Every derivation `D` embeds diagonally as `(D, D)` in `CommJordan.structureLieAlgebra R J`. -/
theorem diag_derivation_mem_structureLieAlgebra (D : TauCeti.derivationLieAlgebra R J) :
    ((D : Module.End R J), (D : Module.End R J)) ∈ structureLieAlgebra R J :=
  fun x y ↦ ⟨lie_derivation_tripleMulOp D x y, lie_derivation_tripleMulOp D x y⟩

/-- Diagonal Lie algebra embedding $\delta \colon \mathrm{Der}_R(J) \hookrightarrow
\mathfrak{str}_R(J)$, `D ↦ (D, D)`. -/
def derivationToStructureLieHom :
    TauCeti.derivationLieAlgebra R J →ₗ⁅R⁆ structureLieAlgebra R J where
  toFun D := ⟨((D : Module.End R J), (D : Module.End R J)),
    diag_derivation_mem_structureLieAlgebra R J D⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; map_lie' := rfl
variable {R J}
/-- Underlying endomorphism pair of `CommJordan.derivationToStructureLieHom R J D`. -/
@[simp, grind =] theorem coe_derivationToStructureLieHom_apply
    (D : TauCeti.derivationLieAlgebra R J) :
    (derivationToStructureLieHom R J D : Module.End R J × Module.End R J) =
      ((D : Module.End R J), (D : Module.End R J)) := (rfl)

/-- Evaluation of `CommJordan.derivationToStructureLieHom` as a subtype element. -/
theorem derivationToStructureLieHom_apply (D : TauCeti.derivationLieAlgebra R J) :
    derivationToStructureLieHom R J D =
      ⟨((D : Module.End R J), (D : Module.End R J)),
        diag_derivation_mem_structureLieAlgebra R J D⟩ := (rfl)

/-- The diagonal Lie homomorphism `CommJordan.derivationToStructureLieHom` is injective. -/
theorem derivationToStructureLieHom_injective :
    Function.Injective (derivationToStructureLieHom R J) := fun _ _ hDE ↦
  Subtype.ext (congrArg (fun p : structureLieAlgebra R J ↦ p.val.1) hDE)

end DerivationToStructure
section StructureGenerators

variable (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]
/-- Fundamental commutator $[L_a, V_{x, y}] = V_{a \circ x, y} - V_{x, a \circ y}$ in
$\mathrm{End}_R(J)$ for a commutative Jordan `R`-algebra with `2` invertible. -/
theorem lie_mulLeft_tripleMulOp (a x y : J) :
    ⁅(LinearMap.mulLeft R a : Module.End R J), tripleMulOp R x y⁆ =
      tripleMulOp R (a * x) y - tripleMulOp R x (a * y) := by
  rw [tripleMulOp_def, tripleMulOp_def, tripleMulOp_def]
  have h1 : ⁅(LinearMap.mulLeft R a : Module.End R J),
      ⁅LinearMap.mulLeft R x, LinearMap.mulLeft R y⁆⁆ =
      -LinearMap.mulLeft R (x * (y * a) - y * (x * a)) := by rw [← lie_skew, lie_lie_mulLeft]
  have hcyc := lie_mulLeft_add_cyclic R a x y
  rw [mul_comm y a, ← lie_skew (LinearMap.mulLeft R y) (LinearMap.mulLeft R (a * x))] at hcyc
  rw [lie_add, h1]
  have hsub : -LinearMap.mulLeft R (x * (y * a) - y * (x * a)) -
      LinearMap.mulLeft R (a * x * y) + LinearMap.mulLeft R (x * (a * y)) = 0 := by
    ext z; simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.mulLeft_apply, LinearMap.zero_apply, sub_mul, neg_sub]
    rw [mul_comm x (y * a), mul_comm y a, mul_comm y (x * a), mul_comm x a, mul_comm x (a * y)]
    abel
  linear_combination (norm := abel) hcyc + hsub

/-- Skew-diagonal left multiplications `(L_a, -L_a)` belong to `structureLieAlgebra R J`. -/
theorem skew_mulLeft_mem_structureLieAlgebra (a : J) :
    (LinearMap.mulLeft R a, -LinearMap.mulLeft R a) ∈ structureLieAlgebra R J := by
  rw [mem_structureLieAlgebra_iff]; intro x y
  have h := lie_mulLeft_tripleMulOp R a x y
  refine ⟨?_, ?_⟩
  · change ⁅LinearMap.mulLeft R a, tripleMulOp R x y⁆ =
      tripleMulOp R (a * x) y + tripleMulOp R x (-(a * y))
    rw [tripleMulOp_neg_right, ← sub_eq_add_neg, h]
  · change ⁅-LinearMap.mulLeft R a, tripleMulOp R x y⁆ =
      tripleMulOp R (-(a * x)) y + tripleMulOp R x (a * y)
    rw [neg_lie, tripleMulOp_neg_left, h]; abel

variable (J) in
/-- Skew-diagonal `R`-linear map $\ell \colon J \to \mathfrak{str}_R(J)$, `a ↦ (L_a, -L_a)`. -/
def mulLeftToStructureLinearMap : J →ₗ[R] structureLieAlgebra R J where
  toFun a := ⟨(LinearMap.mulLeft R a, -LinearMap.mulLeft R a),
    skew_mulLeft_mem_structureLieAlgebra R a⟩
  map_add' a b := Subtype.ext <| Prod.ext (LinearMap.ext fun z ↦ add_mul a b z)
    (LinearMap.ext fun _ ↦ by
      simp only [AddMemClass.coe_add, Prod.snd_add, LinearMap.neg_apply, LinearMap.add_apply,
        LinearMap.mulLeft_apply, add_mul, neg_add])
  map_smul' r a := by
    have : IsScalarTower R J J := ⟨fun r x y ↦ by
      simp only [smul_eq_mul]; rw [mul_comm, mul_smul_comm, mul_comm]⟩
    exact Subtype.ext <| Prod.ext (LinearMap.ext fun z ↦ smul_mul_assoc r a z)
      (LinearMap.ext fun _ ↦ by simp [smul_mul_assoc])

/-- Underlying endomorphism pair of `CommJordan.mulLeftToStructureLinearMap R J a`. -/
@[simp, grind =] theorem coe_mulLeftToStructureLinearMap_apply (a : J) :
    (mulLeftToStructureLinearMap R J a : Module.End R J × Module.End R J) =
      (LinearMap.mulLeft R a, -LinearMap.mulLeft R a) := (rfl)

/-- Evaluation of `CommJordan.mulLeftToStructureLinearMap` as a subtype element. -/
theorem mulLeftToStructureLinearMap_apply (a : J) :
    mulLeftToStructureLinearMap R J a =
      ⟨(LinearMap.mulLeft R a, -LinearMap.mulLeft R a),
        skew_mulLeft_mem_structureLieAlgebra R a⟩ := (rfl)

/-- Jordan triple fundamental commutator $[V_{u, v}, V_{x, y}] = V_{V_{u, v}(x), y} -
V_{x, V_{v, u}(y)}$ in $\mathrm{End}_R(J)$. -/
theorem lie_tripleMulOp_tripleMulOp (u v x y : J) :
    ⁅tripleMulOp R u v, tripleMulOp R x y⁆ =
      tripleMulOp R (tripleMulOp R u v x) y - tripleMulOp R x (tripleMulOp R v u y) := by
  have huv_mem : (tripleMulOp R u v, -tripleMulOp R v u) ∈ structureLieAlgebra R J := by
    have hL := skew_mulLeft_mem_structureLieAlgebra R (u * v)
    set D : Module.End R J := ⁅LinearMap.mulLeft R u, LinearMap.mulLeft R v⁆
    have hd : ∀ z w : J, D (z * w) = D z * w + z * D w := fun z w ↦ by
      have hz := DFunLike.congr_fun (lie_lie_mulLeft R u v z) w
      have hDz : D z = u * (v * z) - v * (u * z) := rfl
      have hDzw : D (z * w) = u * (v * (z * w)) - v * (u * (z * w)) := rfl
      have hDw : D w = u * (v * w) - v * (u * w) := rfl
      simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
        LinearMap.mulLeft_apply] at hz
      rw [← hDz, ← hDw] at hz; rw [hDzw]; linear_combination (norm := abel) hz
    have hD : (D, D) ∈ structureLieAlgebra R J := by
      rw [mem_structureLieAlgebra_iff]; intro a b
      suffices h : ⁅D, tripleMulOp R a b⁆ = tripleMulOp R (D a) b + tripleMulOp R a (D b) from
        ⟨h, h⟩
      ext w; simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.add_apply,
        _root_.mul_apply_eq_comp, tripleMulOp_apply, map_add, map_sub]
      rw [hd (a * b) w, hd a b, hd a (b * w), hd b w, hd b (a * w), hd a w]
      simp only [add_mul, mul_add]; abel
    convert (structureLieAlgebra R J).add_mem hL hD using 1
    refine Prod.ext (tripleMulOp_def R u v) ?_
    simp only [tripleMulOp_def, Prod.snd_add, mul_comm v u, ← lie_skew (LinearMap.mulLeft R v), D]
    abel
  have h1 := (mem_structureLieAlgebra_iff.mp huv_mem x y).1
  change ⁅tripleMulOp R u v, tripleMulOp R x y⁆ =
    tripleMulOp R (tripleMulOp R u v x) y + tripleMulOp R x (-(tripleMulOp R v u y)) at h1
  rwa [tripleMulOp_neg_right, ← sub_eq_add_neg] at h1

/-- The pair `(V_{u, v}, -V_{v, u})` belongs to `CommJordan.structureLieAlgebra R J`. -/
theorem innerStructurePair_mem (u v : J) :
    (tripleMulOp R u v, -tripleMulOp R v u) ∈ structureLieAlgebra R J := by
  rw [mem_structureLieAlgebra_iff]; intro x y
  refine ⟨?_, ?_⟩
  · change ⁅tripleMulOp R u v, tripleMulOp R x y⁆ =
      tripleMulOp R (tripleMulOp R u v x) y + tripleMulOp R x (-(tripleMulOp R v u y))
    rw [tripleMulOp_neg_right, ← sub_eq_add_neg, lie_tripleMulOp_tripleMulOp]
  · change ⁅-tripleMulOp R v u, tripleMulOp R x y⁆ =
      tripleMulOp R (-(tripleMulOp R v u x)) y + tripleMulOp R x (tripleMulOp R u v y)
    rw [neg_lie, tripleMulOp_neg_left, lie_tripleMulOp_tripleMulOp]; abel

/-- The inner structure pair $\sigma(u, v) \coloneqq (V_{u, v}, -V_{v, u}) \in \mathfrak{str}_R(J)$
generated by `u v : J`. -/
def innerStructurePair (u v : J) : structureLieAlgebra R J :=
  ⟨(tripleMulOp R u v, -tripleMulOp R v u), innerStructurePair_mem R u v⟩

/-- Definitional unfolding of `CommJordan.innerStructurePair`. -/
theorem innerStructurePair_def (u v : J) :
    innerStructurePair R u v =
      ⟨(tripleMulOp R u v, -tripleMulOp R v u), innerStructurePair_mem R u v⟩ := by rfl

/-- Underlying endomorphism pair of `CommJordan.innerStructurePair R u v`. -/
@[simp, grind =] theorem coe_innerStructurePair (u v : J) :
    (innerStructurePair R u v : Module.End R J × Module.End R J) =
      (tripleMulOp R u v, -tripleMulOp R v u) := (rfl)

private lemma innerStructurePair_fst_tripleMulOp (u v : J) :
    (innerStructurePair R u v).val.1 = tripleMulOp R u v := rfl

/-- Action of `CommJordan.structureSwapEquiv` on an inner structure pair. -/
@[simp] theorem structureSwapEquiv_innerStructurePair (u v : J) :
    structureSwapEquiv (innerStructurePair R u v) = -innerStructurePair R v u :=
  Subtype.ext <| Prod.ext rfl <| by
    change tripleMulOp R u v = - -tripleMulOp R u v; rw [neg_neg]

variable (J) in
/-- `R`-bilinear bundled inner structure map `J →ₗ[R] J →ₗ[R] structureLieAlgebra R J` sending
`(u, v)` to `CommJordan.innerStructurePair R u v`. -/
def innerStructureBilin : J →ₗ[R] J →ₗ[R] structureLieAlgebra R J :=
  LinearMap.mk₂ R (fun u v ↦ innerStructurePair R u v)
    (fun u₁ u₂ v ↦ Subtype.ext <| Prod.ext (tripleMulOp_add_left R u₁ u₂ v)
      (by change -tripleMulOp R v (u₁ + u₂) = -tripleMulOp R v u₁ + -tripleMulOp R v u₂
          rw [tripleMulOp_add_right, neg_add]))
    (fun r u v ↦ Subtype.ext <| Prod.ext (tripleMulOp_smul_left R r u v)
      (by change -tripleMulOp R v (r • u) = r • -tripleMulOp R v u
          rw [tripleMulOp_smul_right, smul_neg]))
    (fun u v₁ v₂ ↦ Subtype.ext <| Prod.ext (tripleMulOp_add_right R u v₁ v₂)
      (by change -tripleMulOp R (v₁ + v₂) u = -tripleMulOp R v₁ u + -tripleMulOp R v₂ u
          rw [tripleMulOp_add_left, neg_add]))
    (fun r u v ↦ Subtype.ext <| Prod.ext (tripleMulOp_smul_right R r u v)
      (by change -tripleMulOp R (r • v) u = r • -tripleMulOp R v u
          rw [tripleMulOp_smul_left, smul_neg]))

/-- Evaluation of `CommJordan.innerStructureBilin` recovers `CommJordan.innerStructurePair`. -/
@[simp, grind =] theorem innerStructureBilin_apply (u v : J) :
    innerStructureBilin R J u v = innerStructurePair R u v := by rfl

/-- Decomposition $\sigma(u, v) = \ell(u \circ v) + \delta(D_{u, v})$ of an inner structure pair. -/
theorem innerStructurePair_eq_add [IsScalarTower R J J] (u v : J) :
    innerStructurePair R u v =
      mulLeftToStructureLinearMap R J (u * v) +
        derivationToStructureLieHom R J (TauCeti.jordanInnerDerivation R u v) :=
  Subtype.ext <| Prod.ext (LinearMap.ext fun _ ↦ by simp [tripleMulOp_apply])
    (LinearMap.ext fun _ ↦ by
      simp only [AddMemClass.coe_add, Prod.snd_add, coe_innerStructurePair,
        coe_mulLeftToStructureLinearMap_apply, coe_derivationToStructureLieHom_apply,
        LinearMap.add_apply, LinearMap.neg_apply, tripleMulOp_apply, LinearMap.mulLeft_apply,
        TauCeti.jordanInnerDerivation_apply, mul_comm v u]
      abel)

end StructureGenerators
section UnitalRigidity

variable {R J : Type*} [CommRing R] [NonAssocCommRing J] [Module R J] [SMulCommClass R J J]
private lemma tripleMulOp_apply_one (a b : J) : tripleMulOp R a b (1 : J) = a * b := by
  rw [tripleMulOp_apply, mul_one, mul_one, mul_one, mul_comm b a, sub_self, add_zero]

/-- In a unital commutative nonassociative `R`-algebra `J`, the second component of any structure
pair `p : structureLieAlgebra R J` is uniquely determined by the first via
$S(y) = T(y) - 2(T(1) \circ y)$. -/
theorem structureLieAlgebra_snd_apply (p : structureLieAlgebra R J) (y : J) :
    p.val.2 y = p.val.1 y - (2 : R) • (p.val.1 1 * y) := by
  have h := DFunLike.congr_fun ((mem_structureLieAlgebra_iff.mp p.property 1 y).1) 1
  simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.add_apply, _root_.mul_apply_eq_comp,
    tripleMulOp_one_left, LinearMap.mulLeft_apply, mul_one, tripleMulOp_apply_one] at h
  rw [mul_comm y (p.val.1 1)] at h; linear_combination (norm := module) -h

/-- In a unital commutative nonassociative `R`-algebra `J`, $S(1) = -T(1)$ for every
`p : structureLieAlgebra R J`. -/
theorem structureLieAlgebra_snd_one (p : structureLieAlgebra R J) : p.val.2 1 = -p.val.1 1 := by
  rw [structureLieAlgebra_snd_apply, mul_one]; module

/-- In a unital commutative nonassociative `R`-algebra `J`, the first-coordinate projection
`structureLieAlgebra R J → Module.End R J` is injective. -/
theorem structureLieAlgebra_fst_injective :
    Function.Injective (fun p : structureLieAlgebra R J ↦ p.val.1) := by
  intro p q hpq; have hpq' : p.val.1 = q.val.1 := hpq
  exact Subtype.ext <| Prod.ext hpq' <| LinearMap.ext fun y ↦ by
    rw [structureLieAlgebra_snd_apply, structureLieAlgebra_snd_apply, hpq']

end UnitalRigidity
/-! ### 3. Tits–Kantor–Koecher three-graded Lie algebra and $\mathfrak{sl}_2$-triples -/

/-- The Tits–Kantor–Koecher three-graded Lie algebra
$\mathfrak{tkk}_R(J) = J \oplus \mathfrak{str}_R(J) \oplus J$ attached to a commutative Jordan
`R`-algebra `J` over a commutative ring `R` in which `2` is invertible. -/
@[ext]
structure TKKLieAlgebra (R J : Type*) [CommRing R] [NonUnitalNonAssocCommRing J]
    [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)] where
  /-- Grade `-1` component in `J`. -/
  neg : J
  /-- Grade `0` component in `CommJordan.structureLieAlgebra R J`. -/
  zero : structureLieAlgebra R J
  /-- Grade `+1` component in `J`. -/
  pos : J

namespace TKKLieAlgebra

private lemma end_lie_apply {R J : Type*} [CommRing R] [AddCommGroup J] [Module R J]
    (f g : Module.End R J) (x : J) : ⁅f, g⁆ x = f (g x) - g (f x) := rfl

section LieAlgebraStructure

variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]
/-- Zero element `(0, 0, 0)` of `TKKLieAlgebra R J`. -/
instance instZero : Zero (TKKLieAlgebra R J) := ⟨⟨0, 0, 0⟩⟩

/-- Componentwise addition on `TKKLieAlgebra R J`. -/
instance instAdd : Add (TKKLieAlgebra R J) :=
  ⟨fun ξ η ↦ ⟨ξ.neg + η.neg, ξ.zero + η.zero, ξ.pos + η.pos⟩⟩

/-- Componentwise negation on `TKKLieAlgebra R J`. -/
instance instNeg : Neg (TKKLieAlgebra R J) := ⟨fun ξ ↦ ⟨-ξ.neg, -ξ.zero, -ξ.pos⟩⟩

/-- Componentwise subtraction on `TKKLieAlgebra R J`. -/
instance instSub : Sub (TKKLieAlgebra R J) :=
  ⟨fun ξ η ↦ ⟨ξ.neg - η.neg, ξ.zero - η.zero, ξ.pos - η.pos⟩⟩

/-- Componentwise scalar multiplication on `TKKLieAlgebra R J`. -/
instance instSMul {S : Type*} [SMul S J] [SMul S (structureLieAlgebra R J)] :
    SMul S (TKKLieAlgebra R J) := ⟨fun s ξ ↦ ⟨s • ξ.neg, s • ξ.zero, s • ξ.pos⟩⟩

/-- Grade `-1` component of `0 : TKKLieAlgebra R J`. -/
@[simp, grind =] theorem zero_neg : (0 : TKKLieAlgebra R J).neg = 0 := by rfl

/-- Grade `0` component of `0 : TKKLieAlgebra R J`. -/
@[simp, grind =] theorem zero_zero : (0 : TKKLieAlgebra R J).zero = 0 := by rfl

/-- Grade `+1` component of `0 : TKKLieAlgebra R J`. -/
@[simp, grind =] theorem zero_pos : (0 : TKKLieAlgebra R J).pos = 0 := by rfl

/-- Grade `-1` component of a sum in `TKKLieAlgebra R J`. -/
@[simp, grind =] theorem add_neg (ξ η : TKKLieAlgebra R J) : (ξ + η).neg = ξ.neg + η.neg := by rfl

/-- Grade `0` component of a sum in `TKKLieAlgebra R J`. -/
@[simp, grind =] theorem add_zero (ξ η : TKKLieAlgebra R J) :
    (ξ + η).zero = ξ.zero + η.zero := by rfl

/-- Grade `+1` component of a sum in `TKKLieAlgebra R J`. -/
@[simp, grind =] theorem add_pos (ξ η : TKKLieAlgebra R J) : (ξ + η).pos = ξ.pos + η.pos := by rfl

/-- Grade `-1` component of a negation in `TKKLieAlgebra R J`. -/
@[simp, grind =] theorem neg_neg (ξ : TKKLieAlgebra R J) : (-ξ).neg = -ξ.neg := by rfl

/-- Grade `0` component of a negation in `TKKLieAlgebra R J`. -/
@[simp, grind =] theorem neg_zero (ξ : TKKLieAlgebra R J) : (-ξ).zero = -ξ.zero := by rfl

/-- Grade `+1` component of a negation in `TKKLieAlgebra R J`. -/
@[simp, grind =] theorem neg_pos (ξ : TKKLieAlgebra R J) : (-ξ).pos = -ξ.pos := by rfl

/-- Grade `-1` component of a difference in `TKKLieAlgebra R J`. -/
@[simp, grind =] theorem sub_neg (ξ η : TKKLieAlgebra R J) : (ξ - η).neg = ξ.neg - η.neg := by rfl

/-- Grade `0` component of a difference in `TKKLieAlgebra R J`. -/
@[simp, grind =] theorem sub_zero (ξ η : TKKLieAlgebra R J) :
    (ξ - η).zero = ξ.zero - η.zero := by rfl

/-- Grade `+1` component of a difference in `TKKLieAlgebra R J`. -/
@[simp, grind =] theorem sub_pos (ξ η : TKKLieAlgebra R J) : (ξ - η).pos = ξ.pos - η.pos := by rfl

/-- Grade `-1` component of a scalar multiple in `TKKLieAlgebra R J`. -/
@[simp, grind =] theorem smul_neg {S : Type*} [SMul S J] [SMul S (structureLieAlgebra R J)]
    (s : S) (ξ : TKKLieAlgebra R J) : (s • ξ).neg = s • ξ.neg := (rfl)

/-- Grade `0` component of a scalar multiple in `TKKLieAlgebra R J`. -/
@[simp, grind =] theorem smul_zero {S : Type*} [SMul S J] [SMul S (structureLieAlgebra R J)]
    (s : S) (ξ : TKKLieAlgebra R J) : (s • ξ).zero = s • ξ.zero := (rfl)

/-- Grade `+1` component of a scalar multiple in `TKKLieAlgebra R J`. -/
@[simp, grind =] theorem smul_pos {S : Type*} [SMul S J] [SMul S (structureLieAlgebra R J)]
    (s : S) (ξ : TKKLieAlgebra R J) : (s • ξ).pos = s • ξ.pos := (rfl)

/-- Additive abelian group structure on `TKKLieAlgebra R J`. -/
instance instAddCommGroup : AddCommGroup (TKKLieAlgebra R J) where
  add_assoc _ _ _ := TKKLieAlgebra.ext (by simp [_root_.add_assoc]) (by simp [_root_.add_assoc])
    (by simp [_root_.add_assoc])
  zero_add _ := TKKLieAlgebra.ext (by simp) (by simp) (by simp)
  add_zero _ := TKKLieAlgebra.ext (by simp) (by simp) (by simp)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := TKKLieAlgebra.ext (by simp) (by simp) (by simp)
  sub_eq_add_neg _ _ := TKKLieAlgebra.ext (_root_.sub_eq_add_neg _ _) (_root_.sub_eq_add_neg _ _)
    (_root_.sub_eq_add_neg _ _)
  add_comm _ _ := TKKLieAlgebra.ext (_root_.add_comm _ _) (_root_.add_comm _ _)
    (_root_.add_comm _ _)

/-- `R`-module structure on `TKKLieAlgebra R J`. -/
instance instModule : Module R (TKKLieAlgebra R J) where
  one_smul _ := TKKLieAlgebra.ext (by simp) (by simp) (by simp)
  mul_smul _ _ _ := TKKLieAlgebra.ext (by simp [mul_smul]) (by simp [mul_smul]) (by simp [mul_smul])
  smul_zero _ := TKKLieAlgebra.ext (by simp) (by simp) (by simp)
  smul_add _ _ _ := TKKLieAlgebra.ext (by simp [_root_.smul_add]) (by simp [_root_.smul_add])
    (by simp [_root_.smul_add])
  add_smul _ _ _ := TKKLieAlgebra.ext (by simp [_root_.add_smul]) (by simp [_root_.add_smul])
    (by simp [_root_.add_smul])
  zero_smul _ := TKKLieAlgebra.ext (by simp) (by simp) (by simp)

/-- Tits–Kantor–Koecher Lie bracket on `TKKLieAlgebra R J`. -/
instance instBracket : Bracket (TKKLieAlgebra R J) (TKKLieAlgebra R J) where
  bracket x y :=
    ⟨x.zero.val.1 y.neg - y.zero.val.1 x.neg,
      ⟨(⁅x.zero.val.1, y.zero.val.1⁆ + tripleMulOp R x.neg y.pos - tripleMulOp R y.neg x.pos,
        ⁅x.zero.val.2, y.zero.val.2⁆ + tripleMulOp R x.pos y.neg - tripleMulOp R y.pos x.neg), by
        convert (structureLieAlgebra R J).sub_mem
          ((structureLieAlgebra R J).add_mem
            (LieSubalgebra.lie_mem _ x.zero.property y.zero.property)
            (innerStructurePair_mem R x.neg y.pos))
          (innerStructurePair_mem R y.neg x.pos) using 1
        exact Prod.ext rfl (by simp only [Prod.snd_sub, Prod.snd_add, LieAlgebra.Prod.bracket_apply]
                               abel)⟩,
      x.zero.val.2 y.pos - y.zero.val.2 x.pos⟩

/-- Grade `-1` component of the TKK Lie bracket. -/
@[simp, grind =] theorem bracket_neg (x y : TKKLieAlgebra R J) :
    ⁅x, y⁆.neg = x.zero.val.1 y.neg - y.zero.val.1 x.neg := by rfl

/-- Underlying endomorphism pair of the grade `0` component of the TKK Lie bracket. -/
@[simp, grind =] theorem bracket_zero (x y : TKKLieAlgebra R J) :
    (⁅x, y⁆.zero : Module.End R J × Module.End R J) =
      (⁅x.zero.val.1, y.zero.val.1⁆ + tripleMulOp R x.neg y.pos - tripleMulOp R y.neg x.pos,
        ⁅x.zero.val.2, y.zero.val.2⁆ + tripleMulOp R x.pos y.neg - tripleMulOp R y.pos x.neg) :=
          (rfl)

/-- Expression of the grade `0` component of the TKK bracket in terms of `innerStructurePair`. -/
theorem bracket_zero_eq (x y : TKKLieAlgebra R J) :
    ⁅x, y⁆.zero =
      ⁅x.zero, y.zero⁆ + innerStructurePair R x.neg y.pos - innerStructurePair R y.neg x.pos :=
  Subtype.ext <| Prod.ext rfl <| by
    simp only [bracket_zero, AddSubgroupClass.coe_sub, AddMemClass.coe_add,
      LieSubalgebra.coe_bracket, coe_innerStructurePair, Prod.snd_sub, Prod.snd_add,
      LieAlgebra.Prod.bracket_apply]
    abel

/-- Grade `+1` component of the TKK Lie bracket. -/
@[simp, grind =] theorem bracket_pos (x y : TKKLieAlgebra R J) :
    ⁅x, y⁆.pos = x.zero.val.2 y.pos - y.zero.val.2 x.pos := by rfl

/-- Lie ring structure on `TKKLieAlgebra R J`. -/
instance instLieRing : LieRing (TKKLieAlgebra R J) where
  add_lie _ _ _ := TKKLieAlgebra.ext
    (by simp only [bracket_neg, add_zero, AddMemClass.coe_add, Prod.fst_add, LinearMap.add_apply,
          add_neg, map_add]; abel)
    (Subtype.ext <| Prod.ext
      (by simp only [bracket_zero, add_zero, add_neg, add_pos, AddMemClass.coe_add, Prod.fst_add,
            add_lie, tripleMulOp_add_left, tripleMulOp_add_right]; abel)
      (by simp only [bracket_zero, add_zero, add_neg, add_pos, AddMemClass.coe_add, Prod.snd_add,
            add_lie, tripleMulOp_add_left, tripleMulOp_add_right]; abel))
    (by simp only [bracket_pos, add_zero, AddMemClass.coe_add, Prod.snd_add, LinearMap.add_apply,
          add_pos, map_add]; abel)
  lie_add _ _ _ := TKKLieAlgebra.ext
    (by simp only [bracket_neg, add_zero, AddMemClass.coe_add, Prod.fst_add, LinearMap.add_apply,
          add_neg, map_add]; abel)
    (Subtype.ext <| Prod.ext
      (by simp only [bracket_zero, add_zero, add_neg, add_pos, AddMemClass.coe_add, Prod.fst_add,
            lie_add, tripleMulOp_add_left, tripleMulOp_add_right]; abel)
      (by simp only [bracket_zero, add_zero, add_neg, add_pos, AddMemClass.coe_add, Prod.snd_add,
            lie_add, tripleMulOp_add_left, tripleMulOp_add_right]; abel))
    (by simp only [bracket_pos, add_zero, AddMemClass.coe_add, Prod.snd_add, LinearMap.add_apply,
          add_pos, map_add]; abel)
  lie_self _ := TKKLieAlgebra.ext (sub_self _)
    (Subtype.ext <| Prod.ext
      (by simp only [bracket_zero, lie_self, _root_.zero_add, sub_self, zero_zero]; rfl)
      (by simp only [bracket_zero, lie_self, _root_.zero_add, sub_self, zero_zero]; rfl))
    (sub_self _)
  leibniz_lie ξ η ζ := by
    refine TKKLieAlgebra.ext ?_ (Subtype.ext (Prod.ext ?_ ?_)) ?_
    · simp only [bracket_neg, bracket_zero, add_neg, map_sub, LinearMap.sub_apply,
        LinearMap.add_apply, end_lie_apply]
      rw [tripleMulOp_comm_apply R η.neg ζ.pos ξ.neg, tripleMulOp_comm_apply R ζ.neg η.pos ξ.neg,
        tripleMulOp_comm_apply R η.neg ξ.pos ζ.neg]; abel
    · simp only [bracket_zero, bracket_neg, bracket_pos, add_zero, AddMemClass.coe_add,
        Prod.fst_add, lie_sub, lie_add, sub_lie, add_lie, tripleMulOp_sub_left,
        tripleMulOp_sub_right]
      rw [← lie_skew (tripleMulOp R η.neg ξ.pos) ζ.zero.val.1,
        ← lie_skew (tripleMulOp R ξ.neg η.pos) ζ.zero.val.1,
        (mem_structureLieAlgebra_iff.mp ξ.zero.property η.neg ζ.pos).1,
        (mem_structureLieAlgebra_iff.mp ξ.zero.property ζ.neg η.pos).1,
        (mem_structureLieAlgebra_iff.mp η.zero.property ξ.neg ζ.pos).1,
        (mem_structureLieAlgebra_iff.mp η.zero.property ζ.neg ξ.pos).1,
        (mem_structureLieAlgebra_iff.mp ζ.zero.property ξ.neg η.pos).1,
        (mem_structureLieAlgebra_iff.mp ζ.zero.property η.neg ξ.pos).1]
      linear_combination (norm := abel) leibniz_lie ξ.zero.val.1 η.zero.val.1 ζ.zero.val.1
    · simp only [bracket_zero, bracket_neg, bracket_pos, add_zero, AddMemClass.coe_add,
        Prod.snd_add, lie_sub, lie_add, sub_lie, add_lie, tripleMulOp_sub_left,
        tripleMulOp_sub_right]
      rw [← lie_skew (tripleMulOp R η.pos ξ.neg) ζ.zero.val.2,
        ← lie_skew (tripleMulOp R ξ.pos η.neg) ζ.zero.val.2,
        (mem_structureLieAlgebra_iff.mp ξ.zero.property ζ.pos η.neg).2,
        (mem_structureLieAlgebra_iff.mp ξ.zero.property η.pos ζ.neg).2,
        (mem_structureLieAlgebra_iff.mp η.zero.property ζ.pos ξ.neg).2,
        (mem_structureLieAlgebra_iff.mp η.zero.property ξ.pos ζ.neg).2,
        (mem_structureLieAlgebra_iff.mp ζ.zero.property η.pos ξ.neg).2,
        (mem_structureLieAlgebra_iff.mp ζ.zero.property ξ.pos η.neg).2]
      linear_combination (norm := abel) leibniz_lie ξ.zero.val.2 η.zero.val.2 ζ.zero.val.2
    · simp only [bracket_pos, bracket_zero, add_pos, map_sub, LinearMap.sub_apply,
        LinearMap.add_apply, end_lie_apply]
      rw [tripleMulOp_comm_apply R ζ.pos η.neg ξ.pos, tripleMulOp_comm_apply R η.pos ζ.neg ξ.pos,
        tripleMulOp_comm_apply R η.pos ξ.neg ζ.pos]; abel

/-- Lie `R`-algebra structure on `TKKLieAlgebra R J`. -/
instance instLieAlgebra : LieAlgebra R (TKKLieAlgebra R J) where
  lie_smul _ _ _ := TKKLieAlgebra.ext
    (by simp only [bracket_neg, smul_neg, smul_zero, map_smul, SetLike.val_smul, Prod.smul_fst,
          LinearMap.smul_apply, smul_sub])
    (Subtype.ext <| Prod.ext
      (by simp only [bracket_zero, smul_zero, smul_neg, smul_pos, SetLike.val_smul, Prod.smul_fst,
            lie_smul, tripleMulOp_smul_left, tripleMulOp_smul_right, smul_sub, smul_add])
      (by simp only [bracket_zero, smul_zero, smul_neg, smul_pos, SetLike.val_smul, Prod.smul_snd,
            lie_smul, tripleMulOp_smul_left, tripleMulOp_smul_right, smul_sub, smul_add]))
    (by simp only [bracket_pos, smul_pos, smul_zero, map_smul, SetLike.val_smul, Prod.smul_snd,
          LinearMap.smul_apply, smul_sub])

end LieAlgebraStructure
section GradingAndSwap

variable (R J : Type*) [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]
/-- Grade `-1` linear embedding $x \mapsto (x, 0, 0)$ into `TKKLieAlgebra R J`. -/
def inlNeg : J →ₗ[R] TKKLieAlgebra R J where
  toFun x := ⟨x, 0, 0⟩
  map_add' _ _ := TKKLieAlgebra.ext rfl (by simp) (by simp)
  map_smul' _ _ := TKKLieAlgebra.ext rfl (by simp) (by simp)

/-- Grade `0` Lie algebra embedding $p \mapsto (0, p, 0)$ into `TKKLieAlgebra R J`. -/
def inlZero : structureLieAlgebra R J →ₗ⁅R⁆ TKKLieAlgebra R J where
  toFun p := ⟨0, p, 0⟩
  map_add' _ _ := TKKLieAlgebra.ext (by simp) rfl (by simp)
  map_smul' _ _ := TKKLieAlgebra.ext (by simp) rfl (by simp)
  map_lie' := TKKLieAlgebra.ext (by simp)
    (Subtype.ext <| Prod.ext (by simp) (by simp)) (by simp)

/-- Grade `+1` linear embedding $y \mapsto (0, 0, y)$ into `TKKLieAlgebra R J`. -/
def inlPos : J →ₗ[R] TKKLieAlgebra R J where
  toFun y := ⟨0, 0, y⟩
  map_add' _ _ := TKKLieAlgebra.ext (by simp) (by simp) rfl
  map_smul' _ _ := TKKLieAlgebra.ext (by simp) (by simp) rfl

/-- Grade `-1` submodule $\mathfrak{g}_{-1} = J \oplus 0 \oplus 0 \subseteq \mathfrak{tkk}_R(J)$. -/
def gradeNeg : Submodule R (TKKLieAlgebra R J) := LinearMap.range (inlNeg R J)

/-- Grade `0` submodule $\mathfrak{g}_0 = 0 \oplus \mathfrak{str}_R(J) \oplus 0$. -/
def gradeZero : Submodule R (TKKLieAlgebra R J) := LinearMap.range (inlZero R J).toLinearMap

/-- Grade `+1` submodule $\mathfrak{g}_1 = 0 \oplus 0 \oplus J \subseteq \mathfrak{tkk}_R(J)$. -/
def gradePos : Submodule R (TKKLieAlgebra R J) := LinearMap.range (inlPos R J)

/-- Definitional unfolding of `CommJordan.TKKLieAlgebra.gradeNeg`. -/
theorem gradeNeg_def : gradeNeg R J = LinearMap.range (inlNeg R J) := by rfl

/-- Definitional unfolding of `CommJordan.TKKLieAlgebra.gradeZero`. -/
theorem gradeZero_def : gradeZero R J = LinearMap.range (inlZero R J).toLinearMap := by rfl

/-- Definitional unfolding of `CommJordan.TKKLieAlgebra.gradePos`. -/
theorem gradePos_def : gradePos R J = LinearMap.range (inlPos R J) := by rfl
variable {R J}
/-- Evaluation of `CommJordan.TKKLieAlgebra.inlNeg`. -/
theorem inlNeg_apply (x : J) : inlNeg R J x = ⟨x, 0, 0⟩ := by rfl

/-- Evaluation of `CommJordan.TKKLieAlgebra.inlZero`. -/
theorem inlZero_apply (p : structureLieAlgebra R J) : inlZero R J p = ⟨0, p, 0⟩ := by rfl

/-- Evaluation of `CommJordan.TKKLieAlgebra.inlPos`. -/
theorem inlPos_apply (y : J) : inlPos R J y = ⟨0, 0, y⟩ := by rfl

/-- Grade `-1` component of `inlNeg R J x`. -/
@[simp, grind =] theorem inlNeg_neg (x : J) : (inlNeg R J x).neg = x := by rfl

/-- Grade `0` component of `inlNeg R J x`. -/
@[simp, grind =] theorem inlNeg_zero (x : J) : (inlNeg R J x).zero = 0 := by rfl

/-- Grade `+1` component of `inlNeg R J x`. -/
@[simp, grind =] theorem inlNeg_pos (x : J) : (inlNeg R J x).pos = 0 := by rfl

/-- Grade `-1` component of `inlZero R J p`. -/
@[simp, grind =] theorem inlZero_neg (p : structureLieAlgebra R J) :
    (inlZero R J p).neg = 0 := (rfl)

/-- Grade `0` component of `inlZero R J p`. -/
@[simp, grind =] theorem inlZero_zero (p : structureLieAlgebra R J) :
    (inlZero R J p).zero = p := (rfl)

/-- Grade `+1` component of `inlZero R J p`. -/
@[simp, grind =] theorem inlZero_pos (p : structureLieAlgebra R J) :
    (inlZero R J p).pos = 0 := (rfl)

/-- Grade `-1` component of `inlPos R J y`. -/
@[simp, grind =] theorem inlPos_neg (y : J) : (inlPos R J y).neg = 0 := by rfl

/-- Grade `0` component of `inlPos R J y`. -/
@[simp, grind =] theorem inlPos_zero (y : J) : (inlPos R J y).zero = 0 := by rfl

/-- Grade `+1` component of `inlPos R J y`. -/
@[simp, grind =] theorem inlPos_pos (y : J) : (inlPos R J y).pos = y := by rfl

/-- Membership characterization of the grade `-1` submodule `gradeNeg R J`. -/
@[simp, grind =] theorem mem_gradeNeg_iff {ξ : TKKLieAlgebra R J} :
    ξ ∈ gradeNeg R J ↔ ξ.zero = 0 ∧ ξ.pos = 0 :=
  ⟨by rintro ⟨_, rfl⟩; exact ⟨rfl, rfl⟩,
    fun ⟨hz, hp⟩ ↦ ⟨ξ.neg, TKKLieAlgebra.ext rfl hz.symm hp.symm⟩⟩

/-- Membership characterization of the grade `0` submodule `gradeZero R J`. -/
@[simp, grind =] theorem mem_gradeZero_iff {ξ : TKKLieAlgebra R J} :
    ξ ∈ gradeZero R J ↔ ξ.neg = 0 ∧ ξ.pos = 0 :=
  ⟨by rintro ⟨_, rfl⟩; exact ⟨rfl, rfl⟩,
    fun ⟨hn, hp⟩ ↦ ⟨ξ.zero, TKKLieAlgebra.ext hn.symm rfl hp.symm⟩⟩

/-- Membership characterization of the grade `+1` submodule `gradePos R J`. -/
@[simp, grind =] theorem mem_gradePos_iff {ξ : TKKLieAlgebra R J} :
    ξ ∈ gradePos R J ↔ ξ.neg = 0 ∧ ξ.zero = 0 :=
  ⟨by rintro ⟨_, rfl⟩; exact ⟨rfl, rfl⟩,
    fun ⟨hn, hz⟩ ↦ ⟨ξ.pos, TKKLieAlgebra.ext hn.symm hz.symm rfl⟩⟩

/-- The grade `-1` submodule is abelian under the TKK Lie bracket. -/
@[simp] theorem lie_inlNeg_inlNeg (x y : J) : ⁅inlNeg R J x, inlNeg R J y⁆ = 0 :=
  TKKLieAlgebra.ext (by simp) (Subtype.ext <| Prod.ext (by simp) (by simp)) (by simp)

/-- The grade `+1` submodule is abelian under the TKK Lie bracket. -/
@[simp] theorem lie_inlPos_inlPos (x y : J) : ⁅inlPos R J x, inlPos R J y⁆ = 0 :=
  TKKLieAlgebra.ext (by simp) (Subtype.ext <| Prod.ext (by simp) (by simp)) (by simp)

/-- Action of a grade `0` element on a grade `-1` element via the TKK Lie bracket. -/
@[simp] theorem lie_inlZero_inlNeg (p : structureLieAlgebra R J) (x : J) :
    ⁅inlZero R J p, inlNeg R J x⁆ = inlNeg R J (p.val.1 x) :=
  TKKLieAlgebra.ext (by simp) (Subtype.ext <| Prod.ext (by simp) (by simp)) (by simp)

/-- Action of a grade `0` element on a grade `+1` element via the TKK Lie bracket. -/
@[simp] theorem lie_inlZero_inlPos (p : structureLieAlgebra R J) (y : J) :
    ⁅inlZero R J p, inlPos R J y⁆ = inlPos R J (p.val.2 y) :=
  TKKLieAlgebra.ext (by simp) (Subtype.ext <| Prod.ext (by simp) (by simp)) (by simp)

/-- Pairing of grade `-1` and grade `+1` elements into grade `0` via `innerStructurePair`. -/
@[simp] theorem lie_inlNeg_inlPos (x y : J) :
    ⁅inlNeg R J x, inlPos R J y⁆ = inlZero R J (innerStructurePair R x y) :=
  TKKLieAlgebra.ext (by simp) (Subtype.ext <| Prod.ext (by simp) (by simp)) (by simp)

/-- Every element of `TKKLieAlgebra R J` decomposes into its three homogeneous components. -/
theorem eq_inlNeg_add_inlZero_add_inlPos (ξ : TKKLieAlgebra R J) :
    ξ = inlNeg R J ξ.neg + inlZero R J ξ.zero + inlPos R J ξ.pos :=
  TKKLieAlgebra.ext (by simp) (by simp) (by simp)

/-- Direct-sum spanning $\mathfrak{g}_{-1} \sqcup \mathfrak{g}_0 \sqcup \mathfrak{g}_1 = \top$ of
`TKKLieAlgebra R J`. -/
theorem gradeNeg_sup_gradeZero_sup_gradePos :
    gradeNeg R J ⊔ gradeZero R J ⊔ gradePos R J = ⊤ := by
  rw [eq_top_iff]; intro ξ _; rw [eq_inlNeg_add_inlZero_add_inlPos ξ]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨ξ.neg, rfl⟩ ⟨ξ.zero, rfl⟩) ⟨ξ.pos, rfl⟩

/-- Involutive grade-reversing Lie automorphism $\theta(x_-, p, x_+) = (x_+, p^\star, x_-)$. -/
def swapEquiv : TKKLieAlgebra R J ≃ₗ⁅R⁆ TKKLieAlgebra R J where
  toFun ξ := ⟨ξ.pos, structureSwapEquiv ξ.zero, ξ.neg⟩
  invFun ξ := ⟨ξ.pos, structureSwapEquiv ξ.zero, ξ.neg⟩
  map_add' ξ η := TKKLieAlgebra.ext rfl (map_add structureSwapEquiv ξ.zero η.zero) rfl
  map_smul' r ξ := TKKLieAlgebra.ext rfl (map_smul structureSwapEquiv r ξ.zero) rfl
  map_lie' := TKKLieAlgebra.ext rfl (by simp only [bracket_zero_eq, map_sub, map_add,
    LieEquiv.map_lie, structureSwapEquiv_innerStructurePair]; abel) rfl
  left_inv ξ := TKKLieAlgebra.ext rfl (structureSwapEquiv_apply_apply ξ.zero) rfl
  right_inv ξ := TKKLieAlgebra.ext rfl (structureSwapEquiv_apply_apply ξ.zero) rfl

/-- Grade `-1` component of `TKKLieAlgebra.swapEquiv ξ`. -/
@[simp, grind =] theorem swapEquiv_neg (ξ : TKKLieAlgebra R J) : (swapEquiv ξ).neg = ξ.pos := (rfl)

/-- Grade `0` component of `TKKLieAlgebra.swapEquiv ξ`. -/
@[simp, grind =] theorem swapEquiv_zero (ξ : TKKLieAlgebra R J) :
    (swapEquiv ξ).zero = structureSwapEquiv ξ.zero := (rfl)

/-- Grade `+1` component of `TKKLieAlgebra.swapEquiv ξ`. -/
@[simp, grind =] theorem swapEquiv_pos (ξ : TKKLieAlgebra R J) : (swapEquiv ξ).pos = ξ.neg := (rfl)

/-- `TKKLieAlgebra.swapEquiv` is its own inverse. -/
@[simp] theorem swapEquiv_symm :
    (swapEquiv : TKKLieAlgebra R J ≃ₗ⁅R⁆ TKKLieAlgebra R J).symm = swapEquiv := (rfl)

/-- Involutivity of `TKKLieAlgebra.swapEquiv`. -/
@[simp] theorem swapEquiv_apply_apply (ξ : TKKLieAlgebra R J) : swapEquiv (swapEquiv ξ) = ξ :=
  TKKLieAlgebra.ext rfl (structureSwapEquiv_apply_apply ξ.zero) rfl

/-- `TKKLieAlgebra.swapEquiv` maps grade `-1` into grade `+1`. -/
@[simp] theorem swapEquiv_inlNeg (x : J) : swapEquiv (inlNeg R J x) = inlPos R J x :=
  TKKLieAlgebra.ext rfl (map_zero structureSwapEquiv) rfl

/-- `TKKLieAlgebra.swapEquiv` maps grade `+1` into grade `-1`. -/
@[simp] theorem swapEquiv_inlPos (y : J) : swapEquiv (inlPos R J y) = inlNeg R J y :=
  TKKLieAlgebra.ext rfl (map_zero structureSwapEquiv) rfl

/-- Unscaled recovery of the triple multiplication operator from the double TKK commutator:
$[[(x, 0, 0), (0, 0, y)], (z, 0, 0)] = (V_{x, y}(z), 0, 0)$. -/
theorem lie_lie_inlNeg (x y z : J) :
    ⁅⁅inlNeg R J x, inlPos R J y⁆, inlNeg R J z⁆ = inlNeg R J (tripleMulOp R x y z) := by
  rw [lie_inlNeg_inlPos, lie_inlZero_inlNeg, innerStructurePair_fst_tripleMulOp]

/-- Scaled recovery of the Jordan triple product from the double TKK commutator:
$2 [[(x, 0, 0), (0, 0, y)], (z, 0, 0)] = (\{x, y, z\}, 0, 0)$. -/
theorem two_smul_lie_lie_inlNeg (x y z : J) :
    (2 : R) • ⁅⁅inlNeg R J x, inlPos R J y⁆, inlNeg R J z⁆ = inlNeg R J (triple R x y z) := by
  rw [lie_lie_inlNeg, ← map_smul, two_smul_tripleMulOp_apply]

/-- Unscaled recovery of the Jordan triple product from the double TKK commutator:
$[[(x, 0, 0), (0, 0, y)], (z, 0, 0)] = (\frac{1}{2}\{x, y, z\}, 0, 0)$. -/
theorem lie_lie_inlNeg_eq_invOf_two_smul_triple (x y z : J) :
    ⁅⁅inlNeg R J x, inlPos R J y⁆, inlNeg R J z⁆ = inlNeg R J (⅟(2 : R) • triple R x y z) := by
  rw [map_smul, ← two_smul_lie_lie_inlNeg, smul_smul, invOf_mul_self, one_smul]

end GradingAndSwap
section UnitalSl2Triple

variable (R J : Type*) [CommRing R] [NonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]
/-- Canonical grading element $h = (0, (\mathrm{id}_J, -\mathrm{id}_J), 0) \in
\mathfrak{tkk}_R(J)$ of a unital commutative Jordan algebra `J`. -/
def gradingElem : TKKLieAlgebra R J := inlZero R J (mulLeftToStructureLinearMap R J 1)

/-- Positive $\mathfrak{sl}_2$-generator $E = (1_J, 0, 0) \in \mathfrak{tkk}_R(J)$. -/
def sl2E : TKKLieAlgebra R J := inlNeg R J 1

/-- Negative $\mathfrak{sl}_2$-generator $F = (0, 0, 2 \cdot 1_J) \in \mathfrak{tkk}_R(J)$. -/
def sl2F : TKKLieAlgebra R J := inlPos R J ((2 : R) • (1 : J))

/-- Semisimple $\mathfrak{sl}_2$-generator $H = 2 h \in \mathfrak{tkk}_R(J)$. -/
def sl2H : TKKLieAlgebra R J := (2 : R) • gradingElem R J

/-- Definitional unfolding of `CommJordan.TKKLieAlgebra.gradingElem`. -/
theorem gradingElem_def :
    gradingElem R J = inlZero R J (mulLeftToStructureLinearMap R J 1) := by rfl

/-- Definitional unfolding of `CommJordan.TKKLieAlgebra.sl2E`. -/
theorem sl2E_def : sl2E R J = inlNeg R J 1 := by rfl

/-- Definitional unfolding of `CommJordan.TKKLieAlgebra.sl2F`. -/
theorem sl2F_def : sl2F R J = inlPos R J ((2 : R) • (1 : J)) := by rfl

/-- Homogeneous grade-`0` expression for `CommJordan.TKKLieAlgebra.sl2H`. -/
theorem sl2H_def :
    sl2H R J = inlZero R J ((2 : R) • mulLeftToStructureLinearMap R J 1) := by
  rw [sl2H, gradingElem_def, map_smul]

/-- Defining scaling relation $H = 2 h$ between `sl2H` and `gradingElem`. -/
theorem sl2H_eq_two_smul_gradingElem : sl2H R J = (2 : R) • gradingElem R J := by rfl

/-- Grade `-1` component of `TKKLieAlgebra.gradingElem R J`. -/
@[simp, grind =] theorem gradingElem_neg : (gradingElem R J).neg = 0 := by rfl

/-- Grade `0` component of `TKKLieAlgebra.gradingElem R J`. -/
@[simp, grind =] theorem gradingElem_zero :
    (gradingElem R J).zero = mulLeftToStructureLinearMap R J 1 := by rfl

/-- Grade `+1` component of `TKKLieAlgebra.gradingElem R J`. -/
@[simp, grind =] theorem gradingElem_pos : (gradingElem R J).pos = 0 := by rfl

/-- Grade `-1` component of `TKKLieAlgebra.sl2E R J`. -/
@[simp, grind =] theorem sl2E_neg : (sl2E R J).neg = 1 := by rfl

/-- Grade `0` component of `TKKLieAlgebra.sl2E R J`. -/
@[simp, grind =] theorem sl2E_zero : (sl2E R J).zero = 0 := by rfl

/-- Grade `+1` component of `TKKLieAlgebra.sl2E R J`. -/
@[simp, grind =] theorem sl2E_pos : (sl2E R J).pos = 0 := by rfl

/-- Grade `-1` component of `TKKLieAlgebra.sl2F R J`. -/
@[simp, grind =] theorem sl2F_neg : (sl2F R J).neg = 0 := by rfl

/-- Grade `0` component of `TKKLieAlgebra.sl2F R J`. -/
@[simp, grind =] theorem sl2F_zero : (sl2F R J).zero = 0 := by rfl

/-- Grade `+1` component of `TKKLieAlgebra.sl2F R J`. -/
@[simp, grind =] theorem sl2F_pos : (sl2F R J).pos = (2 : R) • (1 : J) := by rfl

/-- Grade `-1` component of `TKKLieAlgebra.sl2H R J`. -/
@[simp, grind =] theorem sl2H_neg : (sl2H R J).neg = 0 := by
  rw [sl2H_eq_two_smul_gradingElem, smul_neg, gradingElem_neg, _root_.smul_zero]

/-- Grade `0` component of `TKKLieAlgebra.sl2H R J`. -/
@[simp, grind =] theorem sl2H_zero :
    (sl2H R J).zero = (2 : R) • mulLeftToStructureLinearMap R J 1 := by rfl

/-- Grade `+1` component of `TKKLieAlgebra.sl2H R J`. -/
@[simp, grind =] theorem sl2H_pos : (sl2H R J).pos = 0 := by
  rw [sl2H_eq_two_smul_gradingElem, smul_pos, gradingElem_pos, _root_.smul_zero]

/-- The canonical grading element `gradingElem R J` lies in grade `0`. -/
theorem gradingElem_mem_gradeZero : gradingElem R J ∈ gradeZero R J := by simp

/-- The positive generator `sl2E R J` lies in grade `-1`. -/
theorem sl2E_mem_gradeNeg : sl2E R J ∈ gradeNeg R J := by simp

/-- The negative generator `sl2F R J` lies in grade `+1`. -/
theorem sl2F_mem_gradePos : sl2F R J ∈ gradePos R J := by simp

/-- The semisimple generator `sl2H R J` lies in grade `0`. -/
theorem sl2H_mem_gradeZero : sl2H R J ∈ gradeZero R J := by simp
variable {R J}
/-- Adjoint action of `gradingElem R J` acts as $+1$ on grade `-1`. -/
@[simp] theorem lie_gradingElem_inlNeg (x : J) :
    ⁅gradingElem R J, inlNeg R J x⁆ = inlNeg R J x := by
  rw [gradingElem_def, lie_inlZero_inlNeg]; exact TKKLieAlgebra.ext (by simp) (by simp) (by simp)

/-- Adjoint action of `gradingElem R J` acts as $-1$ on grade `+1`. -/
@[simp] theorem lie_gradingElem_inlPos (y : J) :
    ⁅gradingElem R J, inlPos R J y⁆ = -inlPos R J y := by
  rw [gradingElem_def, lie_inlZero_inlPos]; exact TKKLieAlgebra.ext (by simp) (by simp) (by simp)

private lemma innerStructurePair_one_one :
    innerStructurePair R (1 : J) 1 = mulLeftToStructureLinearMap R J 1 :=
  Subtype.ext <| Prod.ext (by simp) (by simp)

/-- Commutator relation $[H, E] = 2 E$ of the unital TKK $\mathfrak{sl}_2$-triple. -/
theorem lie_sl2H_sl2E : ⁅sl2H R J, sl2E R J⁆ = (2 : R) • sl2E R J := by
  rw [sl2H_eq_two_smul_gradingElem, sl2E_def, smul_lie, lie_gradingElem_inlNeg]

/-- Commutator relation $[H, F] = -2 F$ of the unital TKK $\mathfrak{sl}_2$-triple. -/
theorem lie_sl2H_sl2F : ⁅sl2H R J, sl2F R J⁆ = -(2 : R) • sl2F R J := by
  rw [sl2H_eq_two_smul_gradingElem, sl2F_def, smul_lie, lie_gradingElem_inlPos, _root_.smul_neg,
    _root_.neg_smul]

/-- Commutator relation $[E, F] = H$ of the unital TKK $\mathfrak{sl}_2$-triple. -/
theorem lie_sl2E_sl2F : ⁅sl2E R J, sl2F R J⁆ = sl2H R J := by
  rw [sl2E_def, sl2F_def, sl2H_def, lie_inlNeg_inlPos, ← innerStructureBilin_apply, map_smul,
    innerStructureBilin_apply, innerStructurePair_one_one]

end UnitalSl2Triple
end TKKLieAlgebra
/-! ### 4. Nontriviality and separation witnesses on quadratic spin factors -/

section SpinFactorWitnesses

variable (R : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)]
/-- Over any nontrivial commutative ring `R` with `2` invertible, `SpinFactor (dotBilin R)` admits
a nonzero Jordan inner derivation. -/
theorem exists_jordanInnerDerivation_ne_zero_spinFactor :
    ∃ x y : SpinFactor (dotBilin R), TauCeti.jordanInnerDerivation R x y ≠ 0 := by
  refine ⟨⟨0, (1, 0)⟩, ⟨0, (0, 1)⟩, fun h0 ↦ ?_⟩
  have hz := DFunLike.congr_fun (congrArg Subtype.val h0) ⟨0, (0, 1)⟩
  simp only [TauCeti.jordanInnerDerivation_apply, ZeroMemClass.coe_zero, LinearMap.zero_apply] at hz
  have hv := congrArg (fun s : SpinFactor (dotBilin R) ↦ s.vec.1) hz
  simp only [SpinFactor.sub_vec, SpinFactor.mul_vec, SpinFactor.mul_scalar, SpinFactor.zero_vec,
    dotBilin_apply, mul_zero, mul_one, _root_.add_zero, _root_.zero_add, zero_smul, one_smul,
    Prod.fst_zero, sub_zero] at hv
  exact one_ne_zero hv

/-- Over any nontrivial commutative ring `R` with `2` invertible, `(id, id)` does not belong to
`structureLieAlgebra R (SpinFactor (dotBilin R))`, separating `structureLieAlgebra` from the
ambient product Lie algebra. -/
theorem exists_not_mem_structureLieAlgebra_spinFactor :
    ∃ p : Module.End R (SpinFactor (dotBilin R)) × Module.End R (SpinFactor (dotBilin R)),
      p ∉ structureLieAlgebra R (SpinFactor (dotBilin R)) := by
  refine ⟨(1, 1), fun hp ↦ ?_⟩
  have hs := congrArg SpinFactor.scalar (structureLieAlgebra_snd_one (⟨(1, 1), hp⟩ :
    structureLieAlgebra R (SpinFactor (dotBilin R))))
  simp only [one_apply_eq_self, SpinFactor.neg_scalar, SpinFactor.one_scalar] at hs
  have h2 : (2 : R) = 0 := by linear_combination hs
  exact one_ne_zero (by linear_combination -mul_invOf_self (2 : R) + h2 * ⅟(2 : R))

/-- Over any nontrivial commutative ring `R` with `2` invertible,
`TKKLieAlgebra R (SpinFactor (dotBilin R))` has a non-abelian Lie bracket. -/
theorem exists_bracket_ne_zero_tkkLieAlgebra_spinFactor :
    ∃ ξ η : TKKLieAlgebra R (SpinFactor (dotBilin R)), ⁅ξ, η⁆ ≠ 0 := by
  refine ⟨TKKLieAlgebra.gradingElem R (SpinFactor (dotBilin R)),
    TKKLieAlgebra.inlNeg R (SpinFactor (dotBilin R)) 1, fun h0 ↦ ?_⟩
  rw [TKKLieAlgebra.lie_gradingElem_inlNeg] at h0
  exact one_ne_zero (congrArg SpinFactor.scalar (congrArg TKKLieAlgebra.neg h0))

end SpinFactorWitnesses

end CommJordan
