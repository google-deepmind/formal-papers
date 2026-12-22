module

public import PaperLib.Geometry.IndexTheory.EquivariantLocalization
public import PaperLib.Geometry.Manifold.CartanCalculus
public import TauCeti.Geometry.Lie.Subgroup.Stabilizer
public import TauCeti.Geometry.Manifold.DeRham.Map

import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Cartan Model of Circle-Equivariant de Rham Cohomology

Develops the Cartan cochain complex, square-zero differential, equivariant de Rham cohomology
groups, Euler multiplication, fiber restriction, and contravariant equivariant pullback for smooth
`Circle`-manifolds.

## Main declarations

- `PaperLib.Geometry.Symplectic.HamiltonianCircle.circleIntegralGenerator`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.circleIntegralVectorField`, and
  `closedOneParameterSubgroup_circleIntegralGenerator`:
  period-$1$ Lie algebra generator $\xi_{\mathbb{Z}} = 2\pi \xi_{\mathrm{unit}}$ of `Circle` and
  its smooth fundamental vector field.
- `TauCeti.SmoothForm.lieDeriv_interior_self`, `TauCeti.SmoothForm.lieDeriv_wedge`: dimension-free
  Cartan calculus identities $\mathcal{L}_X(\iota_X \varphi) = \iota_X(\mathcal{L}_X \varphi)$ and
  Leibniz rule $\mathcal{L}_X(\varphi \wedge \psi) = (\mathcal{L}_X \varphi) \wedge \psi +
  \varphi \wedge (\mathcal{L}_X \psi)$.
- `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanCochains`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanDiff`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanDiff_comp_cartanDiff`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanCocycles`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanCoboundaries`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanEquivCohomology`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanEquivCohomology.mk`: Cartan cochains,
  differential $d_{S^1}$ with $d_{S^1}^2 = 0$, and Cartan equivariant de Rham cohomology
  $H^k_{S^1,\mathrm{dR}}(M)$.
- `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanMulU`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanFiberRestrict`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanMapCartanCohomology`: Euler multiplication
  $L_u$, fiber restriction $f^*$, and contravariant equivariant pullback.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace PaperLib.Geometry.Symplectic.HamiltonianCircle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Integral Circle Generator and Smooth Fundamental Vector Field -/

/-- The integral period-$1$ Lie algebra generator $\xi_{\mathbb{Z}} = 2\pi \xi_{\mathrm{unit}}$ of
`Circle`, normalized so that $\exp(t \xi_{\mathbb{Z}}) = e^{2\pi i t}$. -/
def circleIntegralGenerator : GroupLieAlgebra (𝓡 1) Circle :=
  (2 * Real.pi) • leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓡 1) (G := Circle)
    BoundarylessManifold.isInteriorPoint circleExpGenerator

/-- Definitional unfolding of
`PaperLib.Geometry.Symplectic.HamiltonianCircle.circleIntegralGenerator`. -/
theorem circleIntegralGenerator_def :
    circleIntegralGenerator = (2 * Real.pi) • circleUnitGenerator := rfl

/-- Exponentiating $t \xi_{\mathbb{Z}}$ produces `Circle.exp (2 * Real.pi * t)`. -/
@[simp, grind =]
theorem mulInvariantExp_circleIntegralGenerator (t : ℝ) :
    mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circleIntegralGenerator) =
      Circle.exp (2 * Real.pi * t) := by
  have hunit (s : ℝ) :
      mulInvariantExp (I := 𝓡 1) (G := Circle) (s • circleUnitGenerator) = Circle.exp s := by
    have h := lieExp_circleExpGenerator s
    rw [lieExp_eq_mulInvariantExp, map_smul] at h
    exact h
  rw [circleIntegralGenerator_def, smul_smul, mul_comm t (2 * Real.pi), hunit]

/-- At integer times $t = 1$, `mulInvariantExp circleIntegralGenerator = 1`. -/
@[simp]
theorem mulInvariantExp_one_circleIntegralGenerator :
    mulInvariantExp (I := 𝓡 1) (G := Circle) circleIntegralGenerator = 1 := by
  simpa using mulInvariantExp_circleIntegralGenerator 1

/-- Both `circleUnitGenerator` and `circleIntegralGenerator` generate all of `Circle` as their
closed one-parameter subgroup. -/
theorem closedOneParameterSubgroup_circleIntegralGenerator :
    Lie.closedOneParameterSubgroup (I := 𝓡 1) circleIntegralGenerator = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz := Lie.mulInvariantExp_smul_mem_closedOneParameterSubgroup (I := 𝓡 1)
    circleIntegralGenerator (Complex.arg z / (2 * Real.pi))
  rwa [mulInvariantExp_circleIntegralGenerator,
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), Circle.exp_arg] at hz

/-- `circleUnitGenerator` also generates all of `Circle` as its closed one-parameter subgroup. -/
theorem closedOneParameterSubgroup_circleUnitGenerator :
    Lie.closedOneParameterSubgroup (I := 𝓡 1) circleUnitGenerator = ⊤ := by
  rw [← Lie.closedOneParameterSubgroup_smul (I := 𝓡 1)
    (mul_ne_zero two_ne_zero Real.pi_ne_zero) circleUnitGenerator,
    ← circleIntegralGenerator_def, closedOneParameterSubgroup_circleIntegralGenerator]

section FundamentalField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]

/-- Smooth fundamental vector field $X_{\mathbb{Z}}$ on `M` generated by
`circleIntegralGenerator`. -/
def circleIntegralVectorField : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨fundamentalVectorField I circleIntegralGenerator,
    contMDiff_fundamentalVectorField (I := 𝓡 1) (I' := I) (m := ∞) (n := ∞) (by simp)
      circleIntegralGenerator⟩

/-- Smooth fundamental vector field $X_{\mathrm{unit}}$ on `M` generated by
`circleUnitGenerator`. -/
def circleUnitVectorField : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨fundamentalVectorField I circleUnitGenerator,
    contMDiff_fundamentalVectorField (I := 𝓡 1) (I' := I) (m := ∞) (n := ∞) (by simp)
      circleUnitGenerator⟩

@[simp, grind =]
theorem circleIntegralVectorField_apply (x : M) :
    circleIntegralVectorField I M x = fundamentalVectorField I circleIntegralGenerator x := rfl

@[simp, grind =]
theorem circleUnitVectorField_apply (x : M) :
    circleUnitVectorField I M x = fundamentalVectorField I circleUnitGenerator x := rfl

/-- The integral vector field is $2\pi$ times the radian unit vector field. -/
theorem circleIntegralVectorField_eq_smul :
    circleIntegralVectorField I M = (2 * Real.pi) • circleUnitVectorField I M := by
  ext x
  simp [circleIntegralGenerator_def, fundamentalVectorField_smul]

end FundamentalField

section FundamentalFieldImplicit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]

/-- At any `Circle`-fixed point $p \in M^{S^1}$, $X_{\mathbb{Z}}(p) = 0$. -/
theorem circleIntegralVectorField_eq_zero_of_mem_fixedPoints
    {p : M} (hp : p ∈ MulAction.fixedPoints Circle M) :
    circleIntegralVectorField I M p = 0 :=
  fundamentalVectorField_eq_zero_of_forall_smul_eq (I := 𝓡 1) hp circleIntegralGenerator

/-- When `Circle` acts trivially on `M`, $X_{\mathbb{Z}} = 0$ identically. -/
theorem circleIntegralVectorField_eq_zero_of_trivial
    (htriv : ∀ (g : Circle) (x : M), g • x = x) :
    circleIntegralVectorField I M = 0 := by
  ext x
  simpa using circleIntegralVectorField_eq_zero_of_mem_fixedPoints I (fun g ↦ htriv g x)

end FundamentalFieldImplicit

section TrivialCircleAction

/-- Canonical trivial `Circle`-action on any type `F`, used on fixed-point submanifolds. -/
@[reducible]
def trivialCircleAction (F : Type*) : MulAction Circle F where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Smoothness of any trivial `Circle`-action on a smooth manifold `F`. -/
theorem contMDiffSMul_of_trivial {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace F] [ChartedSpace H F]
    [MulAction Circle F] (htriv : ∀ (g : Circle) (x : F), g • x = x) :
    ContMDiffSMul (𝓡 1) I ∞ Circle F :=
  ⟨by
    have hfun : (fun p : Circle × F ↦ p.1 • p.2) = Prod.snd := funext fun p ↦ htriv p.1 p.2
    rw [hfun]
    exact contMDiff_snd⟩

end TrivialCircleAction

end PaperLib.Geometry.Symplectic.HamiltonianCircle

/-! ### 2. Dimension-Free Smooth Cartan Calculus and Degree-Cast Helpers -/

namespace TauCeti.SmoothForm

open PaperLib.Geometry.Symplectic.HamiltonianCircle

section CastAndCalculus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Reindex the form degree of a smooth differential form along a propositional equality `a = b`. -/
def castDegree [IsManifold I 1 M] {a b : ℕ} (h : a = b) :
    SmoothForm I M ℝ a ≃ₗ[ℝ] SmoothForm I M ℝ b :=
  LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h

@[simp]
theorem castDegree_rfl [IsManifold I 1 M] {a : ℕ} (φ : SmoothForm I M ℝ a) :
    castDegree rfl φ = φ := rfl

/-- Pointwise evaluation of `SmoothForm.castDegree` reindexes tangent vectors via `Fin.cast`. -/
theorem castDegree_apply_eval [IsManifold I 1 M] {a b : ℕ} (h : a = b) (φ : SmoothForm I M ℝ a)
    (x : M) (v : Fin b → TangentSpace I x) :
    (castDegree h φ).val x v = φ.val x (v ∘ Fin.cast h) :=
  cast_apply h φ x v

/-- Transitivity of `SmoothForm.castDegree`. -/
theorem castDegree_castDegree [IsManifold I 1 M] {a b c : ℕ} (h₁ : a = b) (h₂ : b = c)
    (φ : SmoothForm I M ℝ a) :
    castDegree h₂ (castDegree h₁ φ) = castDegree (h₁.trans h₂) φ := by
  subst h₁; subst h₂; rfl

/-- Compatibility of `mextDerivₗ` with `SmoothForm.castDegree`. -/
theorem mextDerivₗ_castDegree [IsManifold I 2 M] {a b : ℕ} (h : a = b) (φ : SmoothForm I M ℝ a) :
    mextDerivₗ I b (castDegree h φ) = castDegree (congrArg (· + 1) h) (mextDerivₗ I a φ) := by
  subst h; rfl

/-- Compatibility of `SmoothForm.interior` with `SmoothForm.castDegree`. -/
theorem interior_castDegree [IsManifold I 1 M] {a b : ℕ} (h : a = b)
    (φ : SmoothForm I M ℝ (a + 1)) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (castDegree (congrArg (· + 1) h) φ).interior X = castDegree h (φ.interior X) := by
  subst h; rfl

/-- Compatibility of `SmoothForm.lieDeriv` with `SmoothForm.castDegree`. -/
theorem lieDeriv_castDegree [IsManifold I ∞ M] {a b : ℕ} (h : a = b) (φ : SmoothForm I M ℝ a)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    lieDeriv X (castDegree h φ) = castDegree h (lieDeriv X φ) := by
  subst h; rfl

/-- Dimension-free commutation of Lie derivative and interior product along the **same** smooth
vector field: $\mathcal{L}_X(\iota_X \varphi) = \iota_X(\mathcal{L}_X \varphi)$. -/
theorem lieDeriv_interior_self [IsManifold I ∞ M] {q : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (φ : SmoothForm I M ℝ (q + 1)) :
    lieDeriv X (φ.interior X) = (lieDeriv X φ).interior X := by
  cases q with
  | zero =>
    rw [lieDeriv_zero_eq_interior_mextDeriv, lieDeriv_eq_interior_mextDeriv_add,
      interior_add, interior_self]
    exact (zero_add _).symm
  | succ r =>
    rw [lieDeriv_eq_interior_mextDeriv_add, interior_self, map_zero, add_zero,
      lieDeriv_eq_interior_mextDeriv_add, interior_add, interior_self]
    exact (zero_add _).symm

@[simp]
theorem castDegree_self [IsManifold I 1 M] {a : ℕ} (h : a = a) (φ : SmoothForm I M ℝ a) :
    castDegree h φ = φ := rfl

/-- Identification of `LinearEquiv.cast` on `SmoothForm` with `SmoothForm.castDegree`. -/
theorem cast_eq_castDegree [IsManifold I 1 M] {a b : ℕ} (h : a = b) (φ : SmoothForm I M ℝ a) :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h φ = castDegree h φ := rfl

/-- Left summand $(\iota_X \varphi) \wedge \psi$ in the graded Leibniz rule for `interior` of a
degree-cast wedge product ($0$ when $p = 0$). -/
def interiorWedgeLeft [IsManifold I 1 M] {p q r : ℕ} (h : p + q = r + 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M ℝ p) (ψ : SmoothForm I M ℝ q) : SmoothForm I M ℝ r :=
  match p, h with
  | 0, _ => 0
  | p' + 1, h => castDegree (by omega : p' + q = r) (wedge (k := p') (l := q) (φ.interior X) ψ)

@[simp]
theorem interiorWedgeLeft_zero [IsManifold I 1 M] {q r : ℕ} (h : 0 + q = r + 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M ℝ 0) (ψ : SmoothForm I M ℝ q) :
    interiorWedgeLeft h X φ ψ = 0 := rfl

@[simp]
theorem interiorWedgeLeft_succ [IsManifold I 1 M] {p' q r : ℕ} (h : (p' + 1) + q = r + 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M ℝ (p' + 1)) (ψ : SmoothForm I M ℝ q) :
    interiorWedgeLeft h X φ ψ =
      castDegree (by omega : p' + q = r) (wedge (k := p') (l := q) (φ.interior X) ψ) := rfl

/-- Right summand $\varphi \wedge (\iota_X \psi)$ in the graded Leibniz rule for `interior` of a
degree-cast wedge product ($0$ when $q = 0$). -/
def interiorWedgeRight [IsManifold I 1 M] {p q r : ℕ} (h : p + q = r + 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M ℝ p) (ψ : SmoothForm I M ℝ q) : SmoothForm I M ℝ r :=
  match q, h with
  | 0, _ => 0
  | q' + 1, h => castDegree (by omega : p + q' = r) (wedge (k := p) (l := q') φ (ψ.interior X))

@[simp]
theorem interiorWedgeRight_zero [IsManifold I 1 M] {p r : ℕ} (h : p + 0 = r + 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M ℝ p) (ψ : SmoothForm I M ℝ 0) :
    interiorWedgeRight h X φ ψ = 0 := rfl

@[simp]
theorem interiorWedgeRight_succ [IsManifold I 1 M] {p q' r : ℕ} (h : p + (q' + 1) = r + 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M ℝ p) (ψ : SmoothForm I M ℝ (q' + 1)) :
    interiorWedgeRight h X φ ψ =
      castDegree (by omega : p + q' = r) (wedge (k := p) (l := q') φ (ψ.interior X)) := rfl

/-- Graded Leibniz rule for interior product across a degree-cast wedge product in all degrees
$p + q = r + 1$. -/
theorem interior_wedge_castDegree [IsManifold I 1 M] {p q r : ℕ} (h : p + q = r + 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M ℝ p) (ψ : SmoothForm I M ℝ q) :
    (castDegree h (wedge (k := p) (l := q) φ ψ)).interior X =
      interiorWedgeLeft h X φ ψ + (-1 : ℝ) ^ p • interiorWedgeRight h X φ ψ := by
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      have hq : r = q' := by omega
      subst hq
      have hφ_eq : φ.val = RoughForm.ofFunction I (fun y ↦ φ.val y 0) :=
          RoughForm.eq_ofFunction φ.val
      simp only [interiorWedgeLeft_zero, interiorWedgeRight_succ, pow_zero, one_smul, zero_add]
      apply Subtype.ext; funext x; ext v
      rw [interior_apply, castDegree_apply_eval, coe_wedge, castDegree_apply_eval, coe_wedge,
        hφ_eq, RoughForm.ofFunction_wedge_apply, RoughForm.ofFunction_wedge_apply, interior_apply]
      congr 2
  | succ p' =>
    cases q with
    | zero =>
      have hp : r = p' := by omega
      subst hp
      simp only [interiorWedgeLeft_succ, interiorWedgeRight_zero, smul_zero, add_zero]
      apply Subtype.ext; funext x; ext v
      rw [interior_apply, castDegree_apply_eval, wedge_apply_zero_right, castDegree_apply_eval,
        wedge_apply_zero_right, interior_apply]
      congr 2
    | succ q' =>
      have hr : r = p' + 1 + q' := by omega
      subst hr
      cases Subsingleton.elim h rfl
      simp only [interiorWedgeLeft_succ, interiorWedgeRight_succ, castDegree_rfl]
      apply Subtype.ext; funext x; ext v
      have h' := RoughForm.interior_wedge_apply X φ.val ψ.val x v
      simpa only [add_toRoughForm, smul_toRoughForm, Pi.add_apply, Pi.smul_apply,
        add_apply, smul_apply,
        castDegree_apply_eval, coe_interior, coe_wedge] using h'

private theorem lieDeriv_wedge_zero_left [IsManifold I ∞ M] {q : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M ℝ 0) (ψ : SmoothForm I M ℝ q) :
    lieDeriv X (φ.wedge ψ) = (lieDeriv X φ).wedge ψ + φ.wedge (lieDeriv X ψ) := by
  let f : C^∞⟮I, M; ℝ⟯ := ⟨fun y ↦ φ.val y 0,
    isSmoothForm_ofFunction_iff.mp (RoughForm.eq_ofFunction φ.val ▸ φ.isSmoothForm)⟩
  have hφ_eq : φ.val = RoughForm.ofFunction I f := RoughForm.eq_ofFunction φ.val
  have hw : φ.wedge ψ = castDegree (zero_add q).symm (f • ψ) := by
    apply Subtype.ext; funext x; ext v
    rw [coe_wedge, hφ_eq, RoughForm.ofFunction_wedge_apply, castDegree_apply_eval,
      smul_contMDiffMap_apply, smul_eq_mul]
    rfl
  have hLf : ∀ x, (lieDeriv X φ).val x 0 = vectorFieldDerivation X f x := fun x ↦ by
    rw [lieDeriv_zero_eq_interior_mextDeriv, interior_apply, mextDerivₗ_apply, hφ_eq,
      mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      Matrix.cons_val_zero, ContMDiffSection.vectorFieldDerivation_apply_apply]
  rw [hw, lieDeriv_castDegree, lieDeriv_smul_contMDiffMap, map_add]
  apply Subtype.ext; funext x; ext v
  have hLφ_eq : (lieDeriv X φ).val = RoughForm.ofFunction I (fun y ↦ (lieDeriv X φ).val y 0) :=
    RoughForm.eq_ofFunction (lieDeriv X φ).val
  simp only [add_toRoughForm, Pi.add_apply, add_apply,
    castDegree_apply_eval, smul_contMDiffMap_apply, smul_eq_mul, coe_wedge]
  rw [hφ_eq, hLφ_eq, RoughForm.ofFunction_wedge_apply, RoughForm.ofFunction_wedge_apply, hLf x]
  exact add_comm _ _

private theorem lieDeriv_wedge_zero_right [IsManifold I ∞ M] {p' : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M ℝ (p' + 1)) (ψ : SmoothForm I M ℝ 0) :
    lieDeriv X (φ.wedge ψ) = (lieDeriv X φ).wedge ψ + φ.wedge (lieDeriv X ψ) := by
  let g : C^∞⟮I, M; ℝ⟯ := ⟨fun y ↦ ψ.val y 0,
    isSmoothForm_ofFunction_iff.mp (RoughForm.eq_ofFunction ψ.val ▸ ψ.isSmoothForm)⟩
  have hψ_eq : ψ.val = RoughForm.ofFunction I g := RoughForm.eq_ofFunction ψ.val
  have hw : φ.wedge ψ = castDegree (Nat.add_zero (p' + 1)).symm (g • φ) := by
    apply Subtype.ext; funext x; ext v
    rw [wedge_apply_zero_right, castDegree_apply_eval, smul_contMDiffMap_apply, smul_eq_mul]
    exact mul_comm _ _
  have hLg : ∀ x, (lieDeriv X ψ).val x 0 = vectorFieldDerivation X g x := fun x ↦ by
    rw [lieDeriv_zero_eq_interior_mextDeriv, interior_apply, mextDerivₗ_apply, hψ_eq,
      mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      Matrix.cons_val_zero, ContMDiffSection.vectorFieldDerivation_apply_apply]
  rw [hw, lieDeriv_castDegree, lieDeriv_smul_contMDiffMap, map_add]
  apply Subtype.ext; funext x; ext v
  simp only [add_toRoughForm, Pi.add_apply, add_apply,
    castDegree_apply_eval, smul_contMDiffMap_apply, smul_eq_mul, wedge_apply_zero_right, hLg x]
  change g x * (lieDeriv X φ).val x v + vectorFieldDerivation X g x * φ.val x v =
    (lieDeriv X φ).val x v * g x + φ.val x v * vectorFieldDerivation X g x
  ring

private theorem mextDerivₗ_castDegree_wedge [IsManifold I 2 M] {k l r : ℕ} (h : k + l = r)
    (α : SmoothForm I M ℝ k) (β : SmoothForm I M ℝ l) :
    mextDerivₗ I r (castDegree h (wedge (k := k) (l := l) α β)) =
      castDegree (by omega : k + 1 + l = r + 1)
        (wedge (k := k + 1) (l := l) (mextDerivₗ I k α) β) +
      (-1 : ℝ) ^ k • castDegree (by omega : k + (l + 1) = r + 1)
        (wedge (k := k) (l := l + 1) α (mextDerivₗ I l β)) := by
  subst h; rw [castDegree_self, mextDerivₗ_wedge, cast_eq_castDegree, cast_eq_castDegree]

private theorem wedge_add_left_eval [IsManifold I 1 M] {k l : ℕ}
    (α₁ α₂ : SmoothForm I M ℝ k) (β : SmoothForm I M ℝ l) (x : M)
    (v : Fin (k + l) → TangentSpace I x) :
    ((α₁ + α₂).wedge β).val x v = (α₁.wedge β).val x v + (α₂.wedge β).val x v := by
  rw [coe_wedge, coe_wedge, coe_wedge, add_toRoughForm, RoughForm.wedge_add_left]; rfl

private theorem wedge_add_right_eval [IsManifold I 1 M] {k l : ℕ}
    (α : SmoothForm I M ℝ k) (β₁ β₂ : SmoothForm I M ℝ l) (x : M)
    (v : Fin (k + l) → TangentSpace I x) :
    (α.wedge (β₁ + β₂)).val x v = (α.wedge β₁).val x v + (α.wedge β₂).val x v := by
  rw [coe_wedge, coe_wedge, coe_wedge, add_toRoughForm, RoughForm.wedge_add_right]; rfl

private theorem lieDeriv_wedge_succ [IsManifold I ∞ M] {p' q' : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M ℝ (p' + 1)) (ψ : SmoothForm I M ℝ (q' + 1)) :
    lieDeriv X (φ.wedge ψ) = (lieDeriv X φ).wedge ψ + φ.wedge (lieDeriv X ψ) := by
  have hLHS_d :
      (mextDerivₗ I ((p' + 1) + (q' + 1)) (wedge (k := p' + 1) (l := q' + 1) φ ψ)).interior X =
      (castDegree (by omega : p' + 1 + (q' + 1) = (p' + 1) + (q' + 1))
        (wedge (k := p' + 1) (l := q' + 1) ((mextDerivₗ I (p' + 1) φ).interior X) ψ) +
      (-1 : ℝ) ^ (p' + 1 + 1) • castDegree (by omega : p' + 1 + 1 + q' = (p' + 1) + (q' + 1))
        (wedge (k := p' + 1 + 1) (l := q') (mextDerivₗ I (p' + 1) φ) (ψ.interior X))) +
      (-1 : ℝ) ^ (p' + 1) •
        (castDegree (by omega : p' + (q' + 1 + 1) = (p' + 1) + (q' + 1))
          (wedge (k := p') (l := q' + 1 + 1) (φ.interior X) (mextDerivₗ I (q' + 1) ψ)) +
        (-1 : ℝ) ^ (p' + 1) • castDegree (rfl : (p' + 1) + (q' + 1) = (p' + 1) + (q' + 1))
          (wedge (k := p' + 1) (l := q' + 1) φ ((mextDerivₗ I (q' + 1) ψ).interior X))) := by
    have hw := mextDerivₗ_wedge φ ψ
    rw [cast_eq_castDegree, cast_eq_castDegree] at hw
    have h1 := interior_wedge_castDegree
      (show p' + 1 + 1 + (q' + 1) = ((p' + 1) + (q' + 1)) + 1 by omega) X
      (mextDerivₗ I (p' + 1) φ) ψ
    have h2 := interior_wedge_castDegree
      (show p' + 1 + (q' + 1 + 1) = ((p' + 1) + (q' + 1)) + 1 by omega) X
      φ (mextDerivₗ I (q' + 1) ψ)
    dsimp only [interiorWedgeLeft_succ, interiorWedgeRight_succ] at h1 h2
    rw [hw, interior_add, interior_smul, h1, h2]
  have hint0 := interior_wedge_castDegree
    (rfl : (p' + 1) + (q' + 1) = (p' + 1 + q') + 1) X φ ψ
  rw [castDegree_self] at hint0
  dsimp only [interiorWedgeLeft_succ, interiorWedgeRight_succ] at hint0
  have hint : mextDerivₗ I (p' + 1 + q')
        ((wedge (k := p' + 1) (l := q' + 1) φ ψ).interior X) =
      mextDerivₗ I (p' + 1 + q')
        (castDegree (by omega : p' + (q' + 1) = p' + 1 + q')
          (wedge (k := p') (l := q' + 1) (φ.interior X) ψ)) +
      (-1 : ℝ) ^ (p' + 1) • mextDerivₗ I (p' + 1 + q')
        (castDegree (by omega : (p' + 1) + q' = p' + 1 + q')
          (wedge (k := p' + 1) (l := q') φ (ψ.interior X))) := by
    rw [hint0, LinearMap.map_add, LinearMap.map_smul]
  have hs1 := mextDerivₗ_castDegree_wedge (by omega : p' + (q' + 1) = p' + 1 + q') (φ.interior X) ψ
  have hs2 := mextDerivₗ_castDegree_wedge (by omega : (p' + 1) + q' = p' + 1 + q') φ (ψ.interior X)
  rw [lieDeriv_eq_interior_mextDeriv_add X (wedge (k := p' + 1) (l := q' + 1) φ ψ),
    lieDeriv_eq_interior_mextDeriv_add X φ, lieDeriv_eq_interior_mextDeriv_add X ψ]
  apply Subtype.ext; funext x; ext v
  have eD := congrArg (fun η ↦ η.val x v) hLHS_d
  have eI := congrArg (fun η ↦ η.val x v) hint
  have eS1 := congrArg (fun η ↦ η.val x v) hs1
  have eS2 := congrArg (fun η ↦ η.val x v) hs2
  have eR1 := wedge_add_left_eval ((mextDerivₗ I (p' + 1) φ).interior X)
    (mextDerivₗ I p' (φ.interior X)) ψ x v
  have eR2 := wedge_add_right_eval φ ((mextDerivₗ I (q' + 1) ψ).interior X)
    (mextDerivₗ I q' (ψ.interior X)) x v
  simp only [castDegree_apply_eval, add_toRoughForm, smul_toRoughForm, Pi.add_apply,
    Pi.smul_apply, add_apply, smul_apply,
    smul_eq_mul, Fin.cast_refl, Function.comp_id] at eD eI eS1 eS2 ⊢
  change ((mextDerivₗ I ((p' + 1) + (q' + 1)) (wedge φ ψ)).interior X).val x v +
      (mextDerivₗ I (p' + 1 + q') ((wedge φ ψ).interior X)).val x v = _
  rw [eD, eI, eS1, eS2, eR1, eR2]
  ring_nf
  rw [show (-1 : ℝ) ^ (p' * 2) = 1 by rw [mul_comm, pow_mul]; simp]
  ring

/-- Dimension-free derivation law $\mathcal{L}_X(\varphi \wedge \psi) =
(\mathcal{L}_X \varphi) \wedge \psi + \varphi \wedge (\mathcal{L}_X \psi)$ for smooth differential
forms, proved directly from Cartan's magic formula and `lieDeriv_smul_contMDiffMap` without
finite-dimensionality hypotheses. -/
theorem lieDeriv_wedge [IsManifold I ∞ M] {p q : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M ℝ p) (ψ : SmoothForm I M ℝ q) :
    lieDeriv X (φ.wedge ψ) = (lieDeriv X φ).wedge ψ + φ.wedge (lieDeriv X ψ) := by
  cases p with
  | zero => exact lieDeriv_wedge_zero_left X φ ψ
  | succ p' =>
    cases q with
    | zero => exact lieDeriv_wedge_zero_right X φ ψ
    | succ q' => exact lieDeriv_wedge_succ X φ ψ

/-- Equivariant smooth maps intertwine interior products along fundamental vector fields. -/
theorem mpullback_interior_circleIntegralVectorField
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I ∞ M] [IsManifold I' ∞ N]
    [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
    [MulAction Circle N] [ContMDiffSMul (𝓡 1) I' ∞ Circle N]
    {f : N → M} (hf : ContMDiff I' I ∞ f) (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x)
    {q : ℕ} (φ : SmoothForm I M ℝ (q + 1)) :
    (mpullback f hf φ).interior (circleIntegralVectorField I' N) =
      mpullback f hf (φ.interior (circleIntegralVectorField I M)) := by
  apply Subtype.ext; funext x; ext v
  have hrel : mfderiv I' I f x (circleIntegralVectorField I' N x) =
      circleIntegralVectorField I M (f x) :=
    mfderiv_fundamentalVectorField_of_map_smul (I := 𝓡 1)
      ((hf x).mdifferentiableAt (by simp))
      ((ContMDiffSMul.contMDiff_smul_const (I := 𝓡 1) (I' := I') (n := ∞) x).mdifferentiableAt
        (by simp))
      (fun g ↦ heq g x) circleIntegralGenerator
  simp only [interior_apply, coe_mpullback, TauCeti.mpullback_apply]
  refine congrArg (φ.val (f x)) (funext fun i ↦ ?_)
  cases i using Fin.cases with
  | zero => simpa using hrel
  | succ j => rfl

/-- Equivariant smooth maps intertwine Lie derivatives along fundamental vector fields. -/
theorem mpullback_lieDeriv_circleIntegralVectorField
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I ∞ M] [IsManifold I' ∞ N]
    [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
    [MulAction Circle N] [ContMDiffSMul (𝓡 1) I' ∞ Circle N]
    {f : N → M} (hf : ContMDiff I' I ∞ f) (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x)
    {q : ℕ} (φ : SmoothForm I M ℝ q) :
    mpullback f hf (lieDeriv (circleIntegralVectorField I M) φ) =
      lieDeriv (circleIntegralVectorField I' N) (mpullback f hf φ) := by
  cases q with
  | zero =>
    rw [lieDeriv_zero_eq_interior_mextDeriv, lieDeriv_zero_eq_interior_mextDeriv,
      ← mpullback_interior_circleIntegralVectorField hf heq, mextDerivₗ_mpullback]
  | succ r =>
    rw [lieDeriv_eq_interior_mextDeriv_add, lieDeriv_eq_interior_mextDeriv_add, map_add]
    congr 1
    · rw [← mpullback_interior_circleIntegralVectorField hf heq, mextDerivₗ_mpullback]
    · rw [mpullback_interior_circleIntegralVectorField hf heq, mextDerivₗ_mpullback]

end CastAndCalculus

end TauCeti.SmoothForm

namespace PaperLib.Geometry.Symplectic.HamiltonianCircle

/-! ### 3. Cartan Cochains, Cartan Differential, and Cohomology -/

section CartanComplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]

/-- The ambient graded form space $\prod_{q \in \mathbb{N}} \Omega^q(M)$ underlying Cartan
cochains. -/
abbrev CartanFormFamily : Type _ := ∀ q : ℕ, SmoothForm I M ℝ q

/-- Submodule of Cartan cochains $\Omega^k_{S^1}(M)$ of total degree $k$: families $(\eta_q)_q$
supported in degrees $q \le k$ of the same parity as $k$ (`Even (k - q)`) and invariant under
$\mathcal{L}_{X_{\mathbb{Z}}}$. -/
def cartanCochains (k : ℕ) : Submodule ℝ (CartanFormFamily I M) where
  carrier := { η | (∀ q, ¬ (q ≤ k ∧ Even (k - q)) → η q = 0) ∧
    ∀ q, mlieDerivForm (circleIntegralVectorField I M) (η q).val = 0 }
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ by simp⟩
  add_mem' {η₁ η₂} h₁ h₂ := ⟨fun q hq ↦ by simp [h₁.1 q hq, h₂.1 q hq],
    fun q ↦ funext fun x ↦ by
      have hadd := mlieDerivForm_add (V := circleIntegralVectorField I M) (x := x)
        (RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt (η₁ q).val
          ((η₁ q).mdifferentiableAt x))
        (RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt (η₂ q).val
          ((η₂ q).mdifferentiableAt x))
      have h1 : mlieDerivForm (circleIntegralVectorField I M) (η₁ q).val x = 0 :=
        congrFun (h₁.2 q) x
      have h2 : mlieDerivForm (circleIntegralVectorField I M) (η₂ q).val x = 0 :=
        congrFun (h₂.2 q) x
      change mlieDerivForm (circleIntegralVectorField I M) ((η₁ q).val + (η₂ q).val) x = 0
      rw [hadd, h1, h2, add_zero]⟩
  smul_mem' c {η} h := ⟨fun q hq ↦ by simp [h.1 q hq],
    fun q ↦ by
      change mlieDerivForm (circleIntegralVectorField I M) (c • (η q).val) = 0
      rw [mlieDerivForm_smul, h.2 q, smul_zero]⟩

@[grind =]
theorem mem_cartanCochains_iff {k : ℕ} (η : CartanFormFamily I M) :
    η ∈ cartanCochains I M k ↔
      (∀ q, ¬ (q ≤ k ∧ Even (k - q)) → η q = 0) ∧
        ∀ q, SmoothForm.lieDeriv (circleIntegralVectorField I M) (η q) = 0 :=
  and_congr_right fun _ ↦ forall_congr' fun q ↦
    ⟨fun h ↦ Subtype.ext (by rw [SmoothForm.coe_lieDeriv]; exact h),
      fun h ↦ by
        simpa only [SmoothForm.coe_lieDeriv, Submodule.coe_zero] using congrArg Subtype.val h⟩

/-- Raw Cartan differential on form families: $(d_{S^1}\eta)_0 = -\iota_{X_{\mathbb{Z}}}\eta_1$ and
$(d_{S^1}\eta)_{r+1} = d\eta_r - \iota_{X_{\mathbb{Z}}}\eta_{r+2}$. -/
def cartanDiffRaw : CartanFormFamily I M →ₗ[ℝ] CartanFormFamily I M where
  toFun η
    | 0 => -⟨RoughForm.interior (F := ℝ) (circleIntegralVectorField I M) (η 1).val,
        ((η 1).isSmoothForm.interior
          (circleIntegralVectorField I M).contMDiff).mem_smoothBundleForms⟩
    | r + 1 => mextDerivₗ I r (η r) -
        ⟨RoughForm.interior (F := ℝ) (circleIntegralVectorField I M) (η (r + 2)).val,
          ((η (r + 2)).isSmoothForm.interior
            (circleIntegralVectorField I M).contMDiff).mem_smoothBundleForms⟩
  map_add' η₁ η₂ := funext fun q ↦ by
    cases q with
    | zero =>
      apply Subtype.ext
      change -(RoughForm.interior (F := ℝ) (circleIntegralVectorField I M)
          ((η₁ 1).val + (η₂ 1).val)) =
        -(RoughForm.interior (F := ℝ) (circleIntegralVectorField I M) (η₁ 1).val) +
        -(RoughForm.interior (F := ℝ) (circleIntegralVectorField I M) (η₂ 1).val)
      rw [RoughForm.interior_add, neg_add]
    | succ r =>
      apply Subtype.ext
      change (mextDerivₗ I r (η₁ r + η₂ r)).val -
          RoughForm.interior (F := ℝ) (circleIntegralVectorField I M)
            ((η₁ (r + 2)).val + (η₂ (r + 2)).val) =
        ((mextDerivₗ I r (η₁ r)).val -
          RoughForm.interior (F := ℝ) (circleIntegralVectorField I M) (η₁ (r + 2)).val) +
        ((mextDerivₗ I r (η₂ r)).val -
          RoughForm.interior (F := ℝ) (circleIntegralVectorField I M) (η₂ (r + 2)).val)
      rw [map_add, SmoothForm.add_toRoughForm, RoughForm.interior_add]
      abel
  map_smul' c η := funext fun q ↦ by
    cases q with
    | zero =>
      apply Subtype.ext
      change -(RoughForm.interior (F := ℝ) (circleIntegralVectorField I M) (c • (η 1).val)) =
        c • -(RoughForm.interior (F := ℝ) (circleIntegralVectorField I M) (η 1).val)
      rw [RoughForm.interior_smul, smul_neg]
    | succ r =>
      apply Subtype.ext
      change (mextDerivₗ I r (c • η r)).val -
          RoughForm.interior (F := ℝ) (circleIntegralVectorField I M) (c • (η (r + 2)).val) =
        c • ((mextDerivₗ I r (η r)).val -
          RoughForm.interior (F := ℝ) (circleIntegralVectorField I M) (η (r + 2)).val)
      rw [map_smul, SmoothForm.smul_toRoughForm, RoughForm.interior_smul, smul_sub]

@[simp]
theorem cartanDiffRaw_zero (η : CartanFormFamily I M) :
    cartanDiffRaw I M η 0 = -(η 1).interior (circleIntegralVectorField I M) := by
  apply Subtype.ext
  rw [SmoothForm.neg_toRoughForm, SmoothForm.coe_interior]
  rfl

@[simp]
theorem cartanDiffRaw_succ (η : CartanFormFamily I M) (r : ℕ) :
    cartanDiffRaw I M η (r + 1) =
      mextDerivₗ I r (η r) - (η (r + 2)).interior (circleIntegralVectorField I M) := by
  apply Subtype.ext
  change (mextDerivₗ I r (η r)).val -
      RoughForm.interior (F := ℝ) (circleIntegralVectorField I M) (η (r + 2)).val =
    (mextDerivₗ I r (η r)).val - ((η (r + 2)).interior (circleIntegralVectorField I M)).val
  rw [SmoothForm.coe_interior]

/-- `cartanDiffRaw` maps degree-$k$ Cartan cochains into degree-$(k+1)$ Cartan cochains. -/
theorem cartanDiffRaw_mapsTo {k : ℕ} {η : CartanFormFamily I M}
    (hη : η ∈ cartanCochains I M k) :
    cartanDiffRaw I M η ∈ cartanCochains I M (k + 1) := by
  rw [mem_cartanCochains_iff] at hη ⊢
  refine ⟨fun q hq ↦ ?_, fun q ↦ ?_⟩
  · cases q with
    | zero =>
      have h1 : ¬ (1 ≤ k ∧ Even (k - 1)) := fun ⟨hle, hev⟩ ↦ hq ⟨by omega, by
        rcases hev with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩⟩
      simp [hη.1 1 h1]
    | succ r =>
      have hr : ¬ (r ≤ k ∧ Even (k - r)) := fun ⟨hle, hev⟩ ↦ hq ⟨by omega, by
        rcases hev with ⟨m, hm⟩; exact ⟨m, by omega⟩⟩
      have hr2 : ¬ (r + 2 ≤ k ∧ Even (k - (r + 2))) := fun ⟨hle, hev⟩ ↦ hq ⟨by omega, by
        rcases hev with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩⟩
      simp [hη.1 r hr, hη.1 (r + 2) hr2]
  · cases q with
    | zero =>
      rw [cartanDiffRaw_zero, map_neg, SmoothForm.lieDeriv_interior_self, hη.2 1,
        SmoothForm.interior_zero, neg_zero]
    | succ r =>
      rw [cartanDiffRaw_succ, map_sub, ← SmoothForm.mextDerivₗ_lieDeriv,
        SmoothForm.lieDeriv_interior_self, hη.2 r, hη.2 (r + 2), map_zero,
        SmoothForm.interior_zero, sub_self]

/-- The Cartan differential $d_{S^1} : \Omega^k_{S^1}(M) \to \Omega^{k+1}_{S^1}(M)$. -/
def cartanDiff (k : ℕ) : cartanCochains I M k →ₗ[ℝ] cartanCochains I M (k + 1) :=
  ((cartanDiffRaw I M).domRestrict (cartanCochains I M k)).codRestrict
    (cartanCochains I M (k + 1)) fun η ↦ cartanDiffRaw_mapsTo I M η.property

@[simp]
theorem coe_cartanDiff (k : ℕ) (η : cartanCochains I M k) :
    (cartanDiff I M k η : CartanFormFamily I M) = cartanDiffRaw I M η.val := rfl

/-- Square-zero law $d_{S^1} \circ d_{S^1} = 0$ on Cartan cochains, proved without any
finite-dimensionality assumptions. -/
theorem cartanDiff_comp_cartanDiff (k : ℕ) :
    (cartanDiff I M (k + 1)).comp (cartanDiff I M k) = 0 := by
  apply LinearMap.ext; intro η; apply Subtype.ext; funext q
  have hη_lie : ∀ r, SmoothForm.lieDeriv (circleIntegralVectorField I M) (η.val r) = 0 :=
    ((mem_cartanCochains_iff I M η.val).mp η.property).2
  have hd2 : ∀ (m : ℕ) (ψ : SmoothForm I M ℝ m), mextDerivₗ I (m + 1) (mextDerivₗ I m ψ) = 0 :=
    fun m ψ ↦ LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I m) ψ
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_zero, Pi.zero_apply,
    coe_cartanDiff]
  cases q with
  | zero =>
    rw [cartanDiffRaw_zero, cartanDiffRaw_succ, SmoothForm.interior_sub,
      SmoothForm.interior_self, sub_zero, ← SmoothForm.lieDeriv_zero_eq_interior_mextDeriv,
      hη_lie 0, neg_zero]
  | succ q' =>
    cases q' with
    | zero =>
      have h0 := hη_lie 1
      rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add] at h0
      rw [cartanDiffRaw_succ, cartanDiffRaw_zero, cartanDiffRaw_succ, map_neg,
        SmoothForm.interior_sub, SmoothForm.interior_self, sub_zero,
        eq_neg_of_add_eq_zero_left h0]
      abel
    | succ r =>
      have h0 := hη_lie (r + 2)
      rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add] at h0
      rw [cartanDiffRaw_succ, cartanDiffRaw_succ, cartanDiffRaw_succ, map_sub, hd2 r (η.val r),
        zero_sub, SmoothForm.interior_sub, SmoothForm.interior_self, sub_zero,
        eq_neg_of_add_eq_zero_left h0]
      abel

/-- Submodule of Cartan cocycles $\ker d_{S^1} \subseteq \Omega^k_{S^1}(M)$. -/
def cartanCocycles (k : ℕ) : Submodule ℝ (cartanCochains I M k) :=
  LinearMap.ker (cartanDiff I M k)

@[simp]
theorem mem_cartanCocycles_iff (k : ℕ) (η : cartanCochains I M k) :
    η ∈ cartanCocycles I M k ↔ cartanDiff I M k η = 0 :=
  LinearMap.mem_ker

/-- Submodule of Cartan coboundaries inside $\Omega^k_{S^1}(M)$ (`⊥` in degree `0`). -/
def cartanCoboundariesData : (k : ℕ) → Submodule ℝ (cartanCochains I M k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (cartanDiff I M k)

@[simp]
theorem cartanCoboundariesData_zero : cartanCoboundariesData I M 0 = ⊥ := rfl

@[simp]
theorem cartanCoboundariesData_succ (k : ℕ) :
    cartanCoboundariesData I M (k + 1) = LinearMap.range (cartanDiff I M k) := rfl

/-- Every Cartan coboundary is a Cartan cocycle. -/
theorem cartanCoboundariesData_le_cartanCocycles (k : ℕ) :
    cartanCoboundariesData I M k ≤ cartanCocycles I M k := by
  cases k with
  | zero => simp
  | succ k => exact LinearMap.range_le_ker_iff.mpr (cartanDiff_comp_cartanDiff I M k)

/-- Submodule of Cartan coboundaries inside `cartanCocycles I M k`. -/
def cartanCoboundaries (k : ℕ) : Submodule ℝ (cartanCocycles I M k) :=
  (cartanCoboundariesData I M k).comap (cartanCocycles I M k).subtype

@[simp]
theorem mem_cartanCoboundaries_iff (k : ℕ) (η : cartanCocycles I M k) :
    η ∈ cartanCoboundaries I M k ↔ η.val ∈ cartanCoboundariesData I M k := Iff.rfl

/-- Cartan equivariant de Rham cohomology $H^k_{S^1,\mathrm{dR}}(M)$ in degree $k$. -/
def cartanEquivCohomology (k : ℕ) : Type _ :=
  cartanCocycles I M k ⧸ cartanCoboundaries I M k

/-- Additive group structure on `cartanEquivCohomology I M k`. -/
instance instAddCommGroupCartanEquivCohomology (k : ℕ) :
    AddCommGroup (cartanEquivCohomology I M k) :=
  Submodule.Quotient.addCommGroup (cartanCoboundaries I M k)

/-- Real vector space structure on `cartanEquivCohomology I M k`. -/
instance instModuleCartanEquivCohomology (k : ℕ) :
    Module ℝ (cartanEquivCohomology I M k) :=
  Submodule.Quotient.module' (cartanCoboundaries I M k)

/-- Cohomology class projection $\ker d_{S^1} \to H^k_{S^1,\mathrm{dR}}(M)$. -/
def cartanEquivCohomology.mk (k : ℕ) :
    cartanCocycles I M k →ₗ[ℝ] cartanEquivCohomology I M k :=
  (cartanCoboundaries I M k).mkQ

/-- Surjectivity of `cartanEquivCohomology.mk`. -/
theorem cartanEquivCohomology.mk_surjective (k : ℕ) :
    Function.Surjective (cartanEquivCohomology.mk I M k) :=
  Submodule.mkQ_surjective (cartanCoboundaries I M k)

@[simp]
theorem cartanEquivCohomology.mk_eq_zero_iff (k : ℕ) (η : cartanCocycles I M k) :
    cartanEquivCohomology.mk I M k η = 0 ↔ η.val ∈ cartanCoboundariesData I M k :=
  Submodule.Quotient.mk_eq_zero (cartanCoboundaries I M k)

/-! ### 4. Euler Multiplication $L_u$, Fiber Restriction $f^*$, and Functoriality -/

/-- Cochain-level Euler shift $\Omega^k_{S^1}(M) \to \Omega^{k+2}_{S^1}(M)$ acting as the identity
on the underlying form family. -/
def cartanCochainMulU (k : ℕ) : cartanCochains I M k →ₗ[ℝ] cartanCochains I M (k + 2) where
  toFun η := ⟨η.val,
    ⟨fun q hq ↦ η.property.1 q fun ⟨hle, m, hm⟩ ↦ hq ⟨by omega, ⟨m + 1, by omega⟩⟩, η.property.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_cartanCochainMulU (k : ℕ) (η : cartanCochains I M k) :
    (cartanCochainMulU I M k η : CartanFormFamily I M) = η.val := rfl

/-- Cochain Euler multiplication preserves Cartan cocycles. -/
theorem cartanCochainMulU_mem_cocycles (k : ℕ) (η : cartanCocycles I M k) :
    cartanCochainMulU I M k η.val ∈ cartanCocycles I M (k + 2) := by
  rw [cartanCocycles, LinearMap.mem_ker]
  apply Subtype.ext; funext q
  exact congrArg (fun x : cartanCochains I M (k + 1) ↦ x.val q) (LinearMap.mem_ker.mp η.property)

/-- Euler multiplication $L_u : H^k_{S^1,\mathrm{dR}}(M) \to H^{k+2}_{S^1,\mathrm{dR}}(M)$. -/
def cartanMulU (k : ℕ) : cartanEquivCohomology I M k →ₗ[ℝ] cartanEquivCohomology I M (k + 2) :=
  Submodule.mapQ (cartanCoboundaries I M k) (cartanCoboundaries I M (k + 2))
    (((cartanCochainMulU I M k).domRestrict (cartanCocycles I M k)).codRestrict
      (cartanCocycles I M (k + 2)) fun η ↦ cartanCochainMulU_mem_cocycles I M k η)
    fun η hη ↦ by
      simp only [cartanCoboundaries, Submodule.mem_comap, Submodule.subtype_apply] at hη ⊢
      cases k with
      | zero =>
        simp only [cartanCoboundariesData, Submodule.mem_bot] at hη
        have hη0 : η = 0 := Subtype.ext hη
        rw [hη0, map_zero]; exact zero_mem _
      | succ k' =>
        obtain ⟨τ, hτ⟩ := hη
        exact ⟨cartanCochainMulU I M k' τ,
          Subtype.ext (funext fun q ↦ congrArg (fun x ↦ x.val q) hτ)⟩

@[simp]
theorem cartanMulU_mk (k : ℕ) (η : cartanCocycles I M k) :
    cartanMulU I M k (cartanEquivCohomology.mk I M k η) =
      cartanEquivCohomology.mk I M (k + 2)
        ⟨cartanCochainMulU I M k η.val, cartanCochainMulU_mem_cocycles I M k η⟩ := rfl

/-- Top-form component $\eta_k$ of a degree-$k$ Cartan cocycle is closed. -/
theorem mem_closedForms_of_mem_cartanCocycles (k : ℕ) (η : cartanCocycles I M k) :
    η.val.val k ∈ closedForms I M k := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero]
  have h0 : cartanDiffRaw I M η.val (k + 1) = 0 :=
    congrArg (fun x ↦ x.val (k + 1)) (LinearMap.mem_ker.mp η.property)
  have hvan : η.val.val (k + 2) = 0 := η.val.property.1 (k + 2) (by omega)
  rw [cartanDiffRaw_succ, hvan, SmoothForm.interior_zero, sub_zero] at h0
  exact h0

/-- Fiber restriction $f^* : H^k_{S^1,\mathrm{dR}}(M) \to H^k_{\mathrm{dR}}(M)$ sending $[\eta]$ to
the ordinary de Rham class $[\eta_k]_{\mathrm{dR}}$. -/
def cartanFiberRestrict (k : ℕ) : cartanEquivCohomology I M k →ₗ[ℝ] deRhamCohomology I M k :=
  Submodule.liftQ (cartanCoboundaries I M k)
    { toFun := fun η ↦
        deRhamCohomology.mk I k ⟨η.val.val k, mem_closedForms_of_mem_cartanCocycles I M k η⟩
      map_add' := fun η₁ η₂ ↦ by rw [← map_add]; rfl
      map_smul' := fun c η ↦ by rw [← map_smul]; rfl }
    fun η hη ↦ by
      simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk,
        deRhamCohomology.mk_eq_zero_iff]
      simp only [cartanCoboundaries, Submodule.mem_comap, Submodule.subtype_apply] at hη
      cases k with
      | zero =>
        simp only [cartanCoboundariesData, Submodule.mem_bot] at hη
        rw [hη]; exact zero_mem _
      | succ k' =>
        obtain ⟨τ, hτ⟩ := hη
        rw [exactForms_succ, LinearMap.mem_range]
        refine ⟨τ.val k', ?_⟩
        have hk : (cartanDiff I M k' τ).val (k' + 1) = η.val.val (k' + 1) :=
          congrArg (fun x ↦ x.val (k' + 1)) hτ
        have hvan : τ.val (k' + 2) = 0 := τ.property.1 (k' + 2) (by omega)
        simpa [hvan] using hk

@[simp]
theorem cartanFiberRestrict_mk (k : ℕ) (η : cartanCocycles I M k) :
    cartanFiberRestrict I M k (cartanEquivCohomology.mk I M k η) =
      deRhamCohomology.mk I k ⟨η.val.val k, mem_closedForms_of_mem_cartanCocycles I M k η⟩ := rfl

/-- Fiber restriction annihilates the image of Euler multiplication: $f^* \circ L_u = 0$. -/
@[simp]
theorem cartanFiberRestrict_cartanMulU (k : ℕ) (α : cartanEquivCohomology I M k) :
    cartanFiberRestrict I M (k + 2) (cartanMulU I M k α) = 0 := by
  obtain ⟨η, rfl⟩ := cartanEquivCohomology.mk_surjective I M k α
  rw [cartanMulU_mk, cartanFiberRestrict_mk, deRhamCohomology.mk_eq_zero_iff]
  have hvan : η.val.val (k + 2) = 0 := η.val.property.1 (k + 2) (by omega)
  change η.val.val (k + 2) ∈ exactForms I M (k + 2)
  rw [hvan]; exact zero_mem _

end CartanComplex

section EquivariantPullback

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
  [MulAction Circle N] [ContMDiffSMul (𝓡 1) I' ∞ Circle N]

/-- Equivariant pullback preserves vanishing of the Lie derivative along
`circleIntegralVectorField`. -/
theorem mlieDerivForm_mpullback_circleIntegralVectorField_eq_zero
    {f : N → M} (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) {q : ℕ} {φ : SmoothForm I M ℝ q}
    (hφ : mlieDerivForm (circleIntegralVectorField I M) φ.val = 0) :
    mlieDerivForm (circleIntegralVectorField I' N) (SmoothForm.mpullback f hf φ).val = 0 := by
  have hφ' : SmoothForm.lieDeriv (circleIntegralVectorField I M) φ = 0 :=
    Subtype.ext (by rw [SmoothForm.coe_lieDeriv]; exact hφ)
  have hres : SmoothForm.lieDeriv (circleIntegralVectorField I' N) (SmoothForm.mpullback f hf φ) =
      0 := by
    rw [← SmoothForm.mpullback_lieDeriv_circleIntegralVectorField hf heq, hφ', map_zero]
  simpa only [SmoothForm.coe_lieDeriv, Submodule.coe_zero] using congrArg Subtype.val hres

/-- Cochain-level pullback along a smooth `Circle`-equivariant map `f : N → M`. -/
def cartanCochainMap (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) (k : ℕ) :
    cartanCochains I M k →ₗ[ℝ] cartanCochains I' N k where
  toFun η := ⟨fun q ↦ SmoothForm.mpullback f hf (η.val q),
    ⟨fun q hq ↦ by simp [η.property.1 q hq],
      fun q ↦ mlieDerivForm_mpullback_circleIntegralVectorField_eq_zero hf heq (η.property.2 q)⟩⟩
  map_add' η₁ η₂ :=
    Subtype.ext (funext fun q ↦ map_add (SmoothForm.mpullback f hf) (η₁.val q) (η₂.val q))
  map_smul' c η := Subtype.ext (funext fun q ↦ by
    simpa only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply] using
      map_smul (SmoothForm.mpullback f hf) c (η.val q))

@[simp]
theorem coe_cartanCochainMap_apply (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) (k : ℕ) (η : cartanCochains I M k)
    (q : ℕ) :
    (cartanCochainMap f hf heq k η : CartanFormFamily I' N) q =
      SmoothForm.mpullback f hf (η.val q) := rfl

/-- Cochain pullback commutes with the Cartan differential $d_{S^1}$. -/
theorem cartanDiff_cartanCochainMap (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) (k : ℕ) (η : cartanCochains I M k) :
    cartanDiff I' N k (cartanCochainMap f hf heq k η) =
      cartanCochainMap f hf heq (k + 1) (cartanDiff I M k η) := by
  apply Subtype.ext; funext q
  cases q with
  | zero =>
    simp only [coe_cartanDiff, cartanDiffRaw_zero, coe_cartanCochainMap_apply,
      SmoothForm.mpullback_interior_circleIntegralVectorField hf heq, map_neg]
  | succ r =>
    simp only [coe_cartanDiff, cartanDiffRaw_succ, coe_cartanCochainMap_apply,
      SmoothForm.mextDerivₗ_mpullback,
      SmoothForm.mpullback_interior_circleIntegralVectorField hf heq, map_sub]

/-- Contravariant map $f^* : H^k_{S^1,\mathrm{dR}}(M) \to H^k_{S^1,\mathrm{dR}}(N)$ induced on
Cartan equivariant cohomology by a smooth `Circle`-equivariant map `f : N → M`. -/
def cartanMapCartanCohomology (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) (k : ℕ) :
    cartanEquivCohomology I M k →ₗ[ℝ] cartanEquivCohomology I' N k :=
  Submodule.mapQ (cartanCoboundaries I M k) (cartanCoboundaries I' N k)
    (((cartanCochainMap f hf heq k).domRestrict (cartanCocycles I M k)).codRestrict
      (cartanCocycles I' N k) fun η ↦ by
        rw [cartanCocycles, LinearMap.mem_ker]
        rw [LinearMap.domRestrict_apply, cartanDiff_cartanCochainMap,
          LinearMap.mem_ker.mp η.property, map_zero])
    fun η hη ↦ by
      simp only [cartanCoboundaries, Submodule.mem_comap, Submodule.subtype_apply] at hη ⊢
      cases k with
      | zero =>
        simp only [cartanCoboundariesData, Submodule.mem_bot] at hη
        have hη0 : η = 0 := Subtype.ext hη
        rw [hη0, map_zero]; exact zero_mem _
      | succ k' =>
        obtain ⟨τ, hτ⟩ := hη
        exact ⟨cartanCochainMap f hf heq k' τ, by rw [cartanDiff_cartanCochainMap, hτ]; rfl⟩

@[simp]
theorem cartanMap_mk (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) (k : ℕ) (η : cartanCocycles I M k) :
    cartanMapCartanCohomology f hf heq k (cartanEquivCohomology.mk I M k η) =
      cartanEquivCohomology.mk I' N k ⟨cartanCochainMap f hf heq k η.val, by
        rw [cartanCocycles, LinearMap.mem_ker, cartanDiff_cartanCochainMap,
          LinearMap.mem_ker.mp η.property, map_zero]⟩ := rfl

@[simp]
theorem cartanMap_id (k : ℕ) :
    cartanMapCartanCohomology (I := I) (I' := I) (M := M) (N := M)
      id contMDiff_id (fun _ _ ↦ rfl) k = LinearMap.id := by
  ext α
  obtain ⟨η, rfl⟩ := cartanEquivCohomology.mk_surjective I M k α
  rw [cartanMap_mk, LinearMap.id_apply]
  congr 1; apply Subtype.ext; apply Subtype.ext; funext q
  simpa only [coe_cartanCochainMap_apply, LinearMap.id_apply] using
    LinearMap.congr_fun (SmoothForm.mpullback_id (I := I) (M := M) (F := ℝ) (k := q)) (η.val.val q)

/-- Equivariant pullback commutes with Euler multiplication $L_u$. -/
theorem cartanMap_cartanMulU (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) (k : ℕ) (α : cartanEquivCohomology I M k) :
    cartanMapCartanCohomology f hf heq (k + 2) (cartanMulU I M k α) =
      cartanMulU I' N k (cartanMapCartanCohomology f hf heq k α) := by
  obtain ⟨η, rfl⟩ := cartanEquivCohomology.mk_surjective I M k α
  rw [cartanMulU_mk, cartanMap_mk, cartanMap_mk, cartanMulU_mk]
  rfl

/-- Equivariant pullback intertwines `cartanFiberRestrict` and ordinary `deRhamCohomology.map`. -/
theorem cartanFiberRestrict_cartanMap (f : N → M) (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) (k : ℕ) (α : cartanEquivCohomology I M k) :
    cartanFiberRestrict I' N k (cartanMapCartanCohomology f hf heq k α) =
      deRhamCohomology.map f hf k (cartanFiberRestrict I M k α) := by
  obtain ⟨η, rfl⟩ := cartanEquivCohomology.mk_surjective I M k α
  rw [cartanMap_mk, cartanFiberRestrict_mk, cartanFiberRestrict_mk, deRhamCohomology.map_mk]
  congr 1; apply Subtype.ext
  rw [closedForms.coe_mpullback]
  rfl

end EquivariantPullback

end PaperLib.Geometry.Symplectic.HamiltonianCircle

end
