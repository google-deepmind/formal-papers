module

public import PaperLib.Geometry.Complex.Automorphism
public import PaperLib.Geometry.MetricLieGroup.Milnor
public import PaperLib.Geometry.PseudoRiemannian.CurvatureInheritance
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Subalgebra

import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Lie Algebra of Killing Vector Fields and Bianchi III Subalgebras

This module establishes the real Lie algebra structure on the space of smooth Killing vector fields
of a smooth pseudo-Riemannian metric `g : ContMDiffNondegenerateMetric (I := I) (M := M)` and
provides canonical Bianchi type III and abelian Lie-subalgebra classification equivalences.

## Main declarations

- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsKillingField.mlieBracket`: closure of smooth
  Killing vector fields under the manifold vector-field Lie bracket `VectorField.mlieBracket`
  (complementing `IsKillingField.add`, `IsKillingField.smul_const`, and `IsKillingField.linear_comb`
  from `PaperLib.Geometry.PseudoRiemannian.CurvatureInheritance`).
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.KillingAlgebra`: bundled real Lie algebra of smooth
  Killing vector fields of `(M, g)` under `ContMDiffSection.mlieBracket`, together with pointwise
  evaluation `KillingAlgebra.evalLM` and orbit tangent submodules `KillingAlgebra.orbitSubmodule`.
- `PseudoRiemannian.bianchiIIISubalgebraEquivAffineLineProdReal`: canonical `LieEquiv ℝ` (`≃ₗ⁅ℝ⁆`)
  identifying any three-dimensional Lie subalgebra `LieSubalgebra.lieSpan ℝ L {e₁, e₂, e₃}` spanned
  by linearly independent generators `e₁, e₂, e₃` with `[e₁, e₂] = e₁`, `[e₁, e₃] = c e₁`,
  `[e₂, e₃] = 0` and `LieAlgebra.AffineLineProdReal`.
- `PseudoRiemannian.isLieAbelian_lieSpan_three_of_bracket_eq_zero`: abelianness `IsLieAbelian` of
  any Lie subalgebra `LieSubalgebra.lieSpan ℝ L {e₀, e₁, e₃}` spanned by three mutually commuting
  generators.

## References

* Konstantin Osetrin, Altair Filippov, Evgeny Osetrin, *Exact models of pure radiation in R^2
  gravity for spatially homogeneous Shapovalov spacetimes type II*, arXiv:2012.08470 (2020)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module PseudoRiemannian Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section LieBracketKilling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- **Lie bracket closure of Killing vector fields**: on a smooth pseudo-Riemannian manifold
`(M, g)`, the manifold Lie bracket `VectorField.mlieBracket I V W` of two smooth Killing vector
fields `V, W` is again a Killing vector field of `(g, g.leviCivitaConnection)`. -/
theorem IsKillingField.mlieBracket
    {V W : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W))
    (hKV : g.IsKillingField g.leviCivitaConnection V)
    (hKW : g.IsKillingField g.leviCivitaConnection W) :
    g.IsKillingField g.leviCivitaConnection (VectorField.mlieBracket I V W) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) (by simp)
  rw [g.isKillingField_iff] at hKV hKW
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have mdMetric {A B : Π y : M, TangentSpace I y}
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (x : M) :
      MDiffAt (fun y ↦ g y (A y) (B y)) x :=
    g.mdifferentiableAt_apply (by simp) (hA.mdifferentiable (by simp) x)
      (hB.mdifferentiable (by simp) x)
  have hKV_mvf : ∀ {A B : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% A) → CMDiff ∞ (T% B) → ∀ y : M,
        mvfderiv I (fun z ↦ g z (A z) (B z)) y (V y) =
          g y (VectorField.mlieBracket I V A y) (B y) +
            g y (A y) (VectorField.mlieBracket I V B y) := by
    intro A B hA hB y
    have h0 : g.lieDerivMetric g.leviCivitaConnection V y (A y) (B y) = 0 := by
      rw [hKV y]
      rfl
    have heq := hlc.lieDerivMetric_eq_mvfderiv (hV.mdifferentiable (by simp) y)
      (hA.mdifferentiable (by simp) y) (hB.mdifferentiable (by simp) y)
    linarith
  have hKW_mvf : ∀ {A B : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% A) → CMDiff ∞ (T% B) → ∀ y : M,
        mvfderiv I (fun z ↦ g z (A z) (B z)) y (W y) =
          g y (VectorField.mlieBracket I W A y) (B y) +
            g y (A y) (VectorField.mlieBracket I W B y) := by
    intro A B hA hB y
    have h0 : g.lieDerivMetric g.leviCivitaConnection W y (A y) (B y) = 0 := by
      rw [hKW y]
      rfl
    have heq := hlc.lieDerivMetric_eq_mvfderiv (hW.mdifferentiable (by simp) y)
      (hA.mdifferentiable (by simp) y) (hB.mdifferentiable (by simp) y)
    linarith
  rw [g.isKillingField_iff_apply]
  intro x u v
  obtain ⟨U, hU_cont, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY_cont, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hU : CMDiff ∞ (T% (U : Π y : M, TangentSpace I y)) := hU_cont
  have hY : CMDiff ∞ (T% (Y : Π y : M, TangentSpace I y)) := hY_cont
  have hVW : CMDiff ∞ (T% (VectorField.mlieBracket I V W)) := contMDiff_mlieBracket hV hW
  have hWU : CMDiff ∞ (T% (VectorField.mlieBracket I W U)) := contMDiff_mlieBracket hW hU
  have hWY : CMDiff ∞ (T% (VectorField.mlieBracket I W Y)) := contMDiff_mlieBracket hW hY
  have hVU : CMDiff ∞ (T% (VectorField.mlieBracket I V U)) := contMDiff_mlieBracket hV hU
  have hVY : CMDiff ∞ (T% (VectorField.mlieBracket I V Y)) := contMDiff_mlieBracket hV hY
  have hgUY2_at : ∀ y : M, ContMDiffAt I 𝓘(ℝ) 2 (fun z ↦ g z (U z) (Y z)) y := by
    have hg2 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
        (fun z ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) z (g z)) :=
      g.contMDiff.of_le (by simp)
    have hsec : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) 2
        (fun z ↦ TotalSpace.mk' ℝ (E := fun _ : M ↦ ℝ) z (g z (U z) (Y z))) :=
      hg2.clm_bundle_apply₂ (hU.of_le (by simp)) (hY.of_le (by simp))
    intro y
    exact (contMDiffAt_section_iff (E := fun _ : M ↦ ℝ) y).mp (hsec y)
  have hgUY2 : CMDiff 2 (fun y ↦ g y (U y) (Y y)) := fun y ↦ hgUY2_at y
  have hcomm := mvfderiv_mlieBracket (I := I) (𝕜 := ℝ) (F := ℝ) (n := 2)
    (hgUY2.contMDiffAt (x := x)) (by simp)
    (hV.mdifferentiable (by simp) x) (hW.mdifferentiable (by simp) x)
  have hWfun : (fun y ↦ mvfderiv I (fun z ↦ g z (U z) (Y z)) y (W y)) =
      (fun y ↦ g y (VectorField.mlieBracket I W U y) (Y y)) +
        (fun y ↦ g y (U y) (VectorField.mlieBracket I W Y y)) :=
    funext fun y ↦ hKW_mvf hU hY y
  have hVfun : (fun y ↦ mvfderiv I (fun z ↦ g z (U z) (Y z)) y (V y)) =
      (fun y ↦ g y (VectorField.mlieBracket I V U y) (Y y)) +
        (fun y ↦ g y (U y) (VectorField.mlieBracket I V Y y)) :=
    funext fun y ↦ hKV_mvf hU hY y
  have hbr_U : VectorField.mlieBracket I (VectorField.mlieBracket I V W) U x =
      VectorField.mlieBracket I V (VectorField.mlieBracket I W U) x -
        VectorField.mlieBracket I W (VectorField.mlieBracket I V U) x :=
    eq_sub_of_add_eq (VectorField.leibniz_identity_mlieBracket_apply
      ((hV.of_le (by simp)).contMDiffAt (x := x))
      ((hW.of_le (by simp)).contMDiffAt (x := x))
      ((hU.of_le (by simp)).contMDiffAt (x := x))).symm
  have hbr_Y : VectorField.mlieBracket I (VectorField.mlieBracket I V W) Y x =
      VectorField.mlieBracket I V (VectorField.mlieBracket I W Y) x -
        VectorField.mlieBracket I W (VectorField.mlieBracket I V Y) x :=
    eq_sub_of_add_eq (VectorField.leibniz_identity_mlieBracket_apply
      ((hV.of_le (by simp)).contMDiffAt (x := x))
      ((hW.of_le (by simp)).contMDiffAt (x := x))
      ((hY.of_le (by simp)).contMDiffAt (x := x))).symm
  have heq := hlc.lieDerivMetric_eq_mvfderiv (hVW.mdifferentiable (by simp) x)
    (hU.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
  rw [g.lieDerivMetric_apply] at heq
  rw [heq, hcomm, hWfun, hVfun]
  rw [mvfderiv_add (mdMetric hWU hY x) (mdMetric hU hWY x),
    mvfderiv_add (mdMetric hVU hY x) (mdMetric hU hVY x)]
  simp only [add_apply]
  rw [hKV_mvf hWU hY x, hKV_mvf hU hWY x, hKW_mvf hVU hY x, hKW_mvf hU hVY x, hbr_U, hbr_Y]
  simp only [map_sub, sub_apply]
  ring

end LieBracketKilling

section BundledKillingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The real Lie algebra of smooth Killing vector fields of a smooth pseudo-Riemannian metric
`g : ContMDiffNondegenerateMetric (I := I) (M := M)`. -/
@[ext]
structure KillingAlgebra (g : ContMDiffNondegenerateMetric (I := I) (M := M)) where
  /-- Underlying smooth vector field section `V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯`. -/
  toSection : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
  /-- Proof that `toSection` satisfies the Killing equation `𝓛_V g = 0`. -/
  isKillingField : g.IsKillingField g.leviCivitaConnection toSection

namespace KillingAlgebra

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))

theorem toSection_injective : Function.Injective (toSection (g := g)) := by
  intro V W h
  ext1
  exact h

instance instAddCommGroup : AddCommGroup (KillingAlgebra g) where
  zero := ⟨0, g.isKillingField_zero g.leviCivitaConnection⟩
  add V W := ⟨V.toSection + W.toSection,
    V.isKillingField.add W.isKillingField
      (V.toSection.contMDiff.mdifferentiable (by simp))
      (W.toSection.contMDiff.mdifferentiable (by simp))⟩
  neg V := ⟨-V.toSection, by
    have h : ⇑(-V.toSection) = (-1 : ℝ) • ⇑V.toSection := by
      funext x
      simp
    rw [h]
    exact V.isKillingField.smul_const (V.toSection.contMDiff.mdifferentiable (by simp)) (-1)⟩
  sub V W := ⟨V.toSection - W.toSection, by
    have h : ⇑(V.toSection - W.toSection) = ⇑V.toSection + (-1 : ℝ) • ⇑W.toSection := by
      funext x
      simp [sub_eq_add_neg]
    rw [h]
    have hWd := W.toSection.contMDiff.mdifferentiable (by simp)
    exact V.isKillingField.add (W.isKillingField.smul_const hWd (-1))
      (V.toSection.contMDiff.mdifferentiable (by simp))
      (fun x ↦ (mdifferentiableAt_const (I := I) (c := (-1 : ℝ))).smul_section (hWd x))⟩
  nsmul n V := ⟨(n : ℝ) • V.toSection,
    V.isKillingField.smul_const (V.toSection.contMDiff.mdifferentiable (by simp)) (n : ℝ)⟩
  nsmul_zero V := by
    ext1; ext x
    change ((0 : ℕ) : ℝ) • V.toSection x = (0 : TangentSpace I x)
    simp
  nsmul_succ n V := by
    ext1; ext x
    change ((n + 1 : ℕ) : ℝ) • V.toSection x = (n : ℝ) • V.toSection x + V.toSection x
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  zsmul z V := ⟨(z : ℝ) • V.toSection,
    V.isKillingField.smul_const (V.toSection.contMDiff.mdifferentiable (by simp)) (z : ℝ)⟩
  zsmul_zero' V := by
    ext1; ext x
    change ((0 : ℤ) : ℝ) • V.toSection x = (0 : TangentSpace I x)
    simp
  zsmul_succ' n V := by
    ext1; ext x
    change ((Int.ofNat n.succ : ℤ) : ℝ) • V.toSection x =
      ((n : ℤ) : ℝ) • V.toSection x + V.toSection x
    simp [add_smul]
  zsmul_neg' n V := by
    ext1; ext x
    change ((Int.negSucc n : ℤ) : ℝ) • V.toSection x = -(((n + 1 : ℕ) : ℝ) • V.toSection x)
    rw [Int.cast_negSucc, neg_smul, Nat.cast_add, Nat.cast_one]
  add_assoc U V W := by
    ext1; ext x
    change (U.toSection x + V.toSection x) + W.toSection x =
      U.toSection x + (V.toSection x + W.toSection x)
    exact add_assoc _ _ _
  zero_add V := by
    ext1; ext x
    change (0 : TangentSpace I x) + V.toSection x = V.toSection x
    exact zero_add _
  add_zero V := by
    ext1; ext x
    change V.toSection x + (0 : TangentSpace I x) = V.toSection x
    exact add_zero _
  neg_add_cancel V := by
    ext1; ext x
    change -V.toSection x + V.toSection x = (0 : TangentSpace I x)
    exact neg_add_cancel _
  add_comm U V := by
    ext1; ext x
    change U.toSection x + V.toSection x = V.toSection x + U.toSection x
    exact add_comm _ _
  sub_eq_add_neg U V := by
    ext1; ext x
    change U.toSection x - V.toSection x = U.toSection x + -V.toSection x
    exact sub_eq_add_neg _ _

instance instModule : Module ℝ (KillingAlgebra g) where
  smul c V := ⟨c • V.toSection,
    V.isKillingField.smul_const (V.toSection.contMDiff.mdifferentiable (by simp)) c⟩
  one_smul V := by
    ext1; ext x
    change (1 : ℝ) • V.toSection x = V.toSection x
    exact one_smul _ _
  mul_smul a b V := by
    ext1; ext x
    change (a * b) • V.toSection x = a • (b • V.toSection x)
    exact mul_smul _ _ _
  smul_zero a := by
    ext1; ext x
    change a • (0 : TangentSpace I x) = (0 : TangentSpace I x)
    exact smul_zero _
  smul_add a U V := by
    ext1; ext x
    change a • (U.toSection x + V.toSection x) = a • U.toSection x + a • V.toSection x
    exact smul_add _ _ _
  add_smul a b V := by
    ext1; ext x
    change (a + b) • V.toSection x = a • V.toSection x + b • V.toSection x
    exact add_smul _ _ _
  zero_smul V := by
    ext1; ext x
    change (0 : ℝ) • V.toSection x = (0 : TangentSpace I x)
    exact zero_smul _ _

@[simp] theorem coe_zero : ((0 : KillingAlgebra g).toSection) = 0 := rfl

@[simp] theorem coe_add (V W : KillingAlgebra g) :
    (V + W).toSection = V.toSection + W.toSection := rfl

@[simp] theorem coe_neg (V : KillingAlgebra g) :
    (-V).toSection = -V.toSection := rfl

@[simp] theorem coe_sub (V W : KillingAlgebra g) :
    (V - W).toSection = V.toSection - W.toSection := rfl

@[simp] theorem coe_smul (c : ℝ) (V : KillingAlgebra g) :
    (c • V).toSection = c • V.toSection := rfl

section LieInstance

variable [T2Space M]

instance instBracket : Bracket (KillingAlgebra g) (KillingAlgebra g) where
  bracket V W := ⟨PaperLib.ContMDiffSection.mlieBracket V.toSection W.toSection, by
    have hcoe : (⇑(PaperLib.ContMDiffSection.mlieBracket V.toSection W.toSection) :
        ∀ x : M, TangentSpace I x) = VectorField.mlieBracket I V.toSection W.toSection :=
      funext (PaperLib.ContMDiffSection.mlieBracket_apply V.toSection W.toSection)
    rw [hcoe]
    exact V.isKillingField.mlieBracket V.toSection.contMDiff W.toSection.contMDiff W.isKillingField⟩

@[simp] theorem coe_bracket (V W : KillingAlgebra g) :
    ⁅V, W⁆.toSection = PaperLib.ContMDiffSection.mlieBracket V.toSection W.toSection := rfl

theorem bracket_apply (V W : KillingAlgebra g) (x : M) :
    ⁅V, W⁆.toSection x = VectorField.mlieBracket I V.toSection W.toSection x := by
  rw [coe_bracket, PaperLib.ContMDiffSection.mlieBracket_apply]

instance instLieRing : LieRing (KillingAlgebra g) where
  toAddCommGroup := instAddCommGroup g
  toBracket := instBracket g
  add_lie U V W := by
    ext x
    rw [bracket_apply, coe_add, coe_add, ContMDiffSection.coe_add, ContMDiffSection.coe_add,
      Pi.add_apply, bracket_apply, bracket_apply]
    exact VectorField.mlieBracket_add_left
      (U.toSection.contMDiff.mdifferentiable (by simp) x)
      (V.toSection.contMDiff.mdifferentiable (by simp) x)
  lie_add U V W := by
    ext x
    rw [bracket_apply, coe_add, coe_add, ContMDiffSection.coe_add, ContMDiffSection.coe_add,
      Pi.add_apply, bracket_apply, bracket_apply]
    exact VectorField.mlieBracket_add_right
      (V.toSection.contMDiff.mdifferentiable (by simp) x)
      (W.toSection.contMDiff.mdifferentiable (by simp) x)
  lie_self V := by
    ext x
    rw [bracket_apply, coe_zero, ContMDiffSection.coe_zero, Pi.zero_apply]
    exact congrFun VectorField.mlieBracket_self x
  leibniz_lie U V W := by
    ext x
    have : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) (by simp)
    have hVW : (⇑(⁅V, W⁆.toSection) : ∀ y : M, TangentSpace I y) =
        VectorField.mlieBracket I V.toSection W.toSection := funext (bracket_apply g V W)
    have hUV : (⇑(⁅U, V⁆.toSection) : ∀ y : M, TangentSpace I y) =
        VectorField.mlieBracket I U.toSection V.toSection := funext (bracket_apply g U V)
    have hUW : (⇑(⁅U, W⁆.toSection) : ∀ y : M, TangentSpace I y) =
        VectorField.mlieBracket I U.toSection W.toSection := funext (bracket_apply g U W)
    rw [bracket_apply, coe_add, ContMDiffSection.coe_add, Pi.add_apply,
      bracket_apply, bracket_apply, hVW, hUV, hUW]
    exact VectorField.leibniz_identity_mlieBracket_apply
      ((U.toSection.contMDiff.of_le (by simp)).contMDiffAt (x := x))
      ((V.toSection.contMDiff.of_le (by simp)).contMDiffAt (x := x))
      ((W.toSection.contMDiff.of_le (by simp)).contMDiffAt (x := x))

instance instLieAlgebra : LieAlgebra ℝ (KillingAlgebra g) where
  toModule := instModule g
  lie_smul c V W := by
    ext x
    rw [bracket_apply, coe_smul, coe_smul, ContMDiffSection.coe_smul, ContMDiffSection.coe_smul,
      Pi.smul_apply, bracket_apply]
    exact VectorField.mlieBracket_const_smul_right
      (W.toSection.contMDiff.mdifferentiable (by simp) x)

end LieInstance

/-- Pointwise evaluation linear map `V ↦ V(x)` from `KillingAlgebra g` into `TangentSpace I x`. -/
@[expose] def evalLM (x : M) : KillingAlgebra g →ₗ[ℝ] TangentSpace I x where
  toFun V := V.toSection x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem evalLM_apply (x : M) (V : KillingAlgebra g) :
    evalLM g x V = V.toSection x := rfl

/-- Pointwise orbit tangent subspace `{V(x) | V ∈ S}` swept out by a Lie subalgebra
`S : LieSubalgebra ℝ (KillingAlgebra g)` at `x : M`. -/
def orbitSubmodule [T2Space M]
    (S : LieSubalgebra ℝ (KillingAlgebra g)) (x : M) : Submodule ℝ (TangentSpace I x) :=
  Submodule.map (evalLM g x) S.toSubmodule

@[simp] theorem mem_orbitSubmodule_iff [T2Space M]
    (S : LieSubalgebra ℝ (KillingAlgebra g)) (x : M) (v : TangentSpace I x) :
    v ∈ orbitSubmodule g S x ↔ ∃ V ∈ S, V.toSection x = v := by
  simp [orbitSubmodule, evalLM_apply]

/-- If three generators `V₁, V₂, V₃ ∈ S` evaluate to linearly independent vectors at `x : M`,
then the orbit tangent subspace `orbitSubmodule g S x` has dimension `3`. -/
theorem finrank_orbitSubmodule_eq_three [T2Space M]
    {S : LieSubalgebra ℝ (KillingAlgebra g)} {V₁ V₂ V₃ : KillingAlgebra g}
    (h1 : V₁ ∈ S) (h2 : V₂ ∈ S) (h3 : V₃ ∈ S)
    (hspan : S.toSubmodule ≤ Submodule.span ℝ ({V₁, V₂, V₃} : Set (KillingAlgebra g)))
    {x : M}
    (hlin : LinearIndependent ℝ ![V₁.toSection x, V₂.toSection x, V₃.toSection x]) :
    Module.finrank ℝ (orbitSubmodule g S x) = 3 := by
  have heq : orbitSubmodule g S x =
      Submodule.span ℝ (Set.range ![V₁.toSection x, V₂.toSection x, V₃.toSection x]) := by
    apply le_antisymm
    · intro v hv
      rcases (mem_orbitSubmodule_iff g S x v).mp hv with ⟨W, hWS, rfl⟩
      have hWm := hspan hWS
      rw [Submodule.mem_span_insert] at hWm
      rcases hWm with ⟨c₁, W', hW'm, rfl⟩
      rw [Submodule.mem_span_insert] at hW'm
      rcases hW'm with ⟨c₂, W'', hW''m, rfl⟩
      rw [Submodule.mem_span_singleton] at hW''m
      rcases hW''m with ⟨c₃, rfl⟩
      have hv_eq : (c₁ • V₁ + (c₂ • V₂ + c₃ • V₃)).toSection x =
          c₁ • ![V₁.toSection x, V₂.toSection x, V₃.toSection x] 0 +
          (c₂ • ![V₁.toSection x, V₂.toSection x, V₃.toSection x] 1 +
           c₃ • ![V₁.toSection x, V₂.toSection x, V₃.toSection x] 2) := by
        simp
      rw [hv_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
    · rw [Submodule.span_le]
      rintro v ⟨i, rfl⟩
      simp only [SetLike.mem_coe, mem_orbitSubmodule_iff]
      fin_cases i
      · exact ⟨V₁, h1, rfl⟩
      · exact ⟨V₂, h2, rfl⟩
      · exact ⟨V₃, h3, rfl⟩
  rw [heq, finrank_span_eq_card hlin, Fintype.card_fin]

end KillingAlgebra

end BundledKillingAlgebra

end TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace PseudoRiemannian

section BianchiIIILieSubalgebra

/-- Any Lie subalgebra `LieSubalgebra.lieSpan ℝ L {e₁, e₂, e₃}` generated by three elements
satisfying the Bianchi type III commutator relations `[e₁, e₂] = e₁`,
`[e₁, e₃] = c • e₁`, and `[e₂, e₃] = 0` equals the underlying linear span
`Submodule.span ℝ {e₁, e₂, e₃}`. -/
theorem lieSubalgebra_lieSpan_three_eq_submodule_span
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e₁ e₂ e₃ : L) (c : ℝ)
    (h12 : ⁅e₁, e₂⁆ = e₁) (h13 : ⁅e₁, e₃⁆ = c • e₁) (h23 : ⁅e₂, e₃⁆ = 0) :
    (LieSubalgebra.lieSpan ℝ L ({e₁, e₂, e₃} : Set L)).toSubmodule =
      Submodule.span ℝ ({e₁, e₂, e₃} : Set L) := by
  let M₀ : Submodule ℝ L := Submodule.span ℝ ({e₁, e₂, e₃} : Set L)
  have he1 : e₁ ∈ M₀ := Submodule.subset_span (by simp)
  have he2 : e₂ ∈ M₀ := Submodule.subset_span (by simp)
  have he3 : e₃ ∈ M₀ := Submodule.subset_span (by simp)
  have hgen_lie : ∀ g₁ ∈ ({e₁, e₂, e₃} : Set L), ∀ g₂ ∈ ({e₁, e₂, e₃} : Set L), ⁅g₁, g₂⁆ ∈ M₀ := by
    intro g₁ hg₁ g₂ hg₂
    rcases hg₁ with rfl | rfl | rfl <;> rcases hg₂ with rfl | rfl | rfl
    · simp
    · rw [h12]; exact he1
    · rw [h13]; exact M₀.smul_mem c he1
    · rw [← lie_skew, h12]; exact M₀.neg_mem he1
    · simp
    · rw [h23]; exact M₀.zero_mem
    · rw [← lie_skew, h13]; exact M₀.neg_mem (M₀.smul_mem c he1)
    · rw [← lie_skew, h23, neg_zero]; exact M₀.zero_mem
    · simp
  have hM₀_lie : ∀ x y : L, x ∈ M₀ → y ∈ M₀ → ⁅x, y⁆ ∈ M₀ := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem g₁ hg₁ =>
      induction hy using Submodule.span_induction with
      | mem g₂ hg₂ => exact hgen_lie g₁ hg₁ g₂ hg₂
      | zero => simp
      | add a b _ _ ha hb => rw [lie_add]; exact M₀.add_mem ha hb
      | smul r a _ ha => rw [lie_smul]; exact M₀.smul_mem r ha
    | zero => simp
    | add a b _ _ ha hb => rw [add_lie]; exact M₀.add_mem ha hb
    | smul r a _ ha => rw [smul_lie]; exact M₀.smul_mem r ha
  let S₀ : LieSubalgebra ℝ L :=
    { M₀ with
      lie_mem' := fun {x y} hx hy ↦ hM₀_lie x y hx hy }
  have hsub : LieSubalgebra.lieSpan ℝ L ({e₁, e₂, e₃} : Set L) ≤ S₀ :=
    LieSubalgebra.lieSpan_le.mpr (show ({e₁, e₂, e₃} : Set L) ⊆ M₀ from Submodule.subset_span)
  apply le_antisymm
  · exact hsub
  · exact Submodule.span_le.mpr LieSubalgebra.subset_lieSpan

private theorem basis_repr_comb3 {S : Type*} [AddCommGroup S] [Module ℝ S]
    (b : Module.Basis (Fin 3) ℝ S) (c₀ c₁ c₂ : ℝ) (i : Fin 3) :
    b.repr (c₀ • b 0 + c₁ • b 1 + c₂ • b 2) i = ![c₀, c₁, c₂] i := by
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
  fin_cases i <;> simp

@[simp] private theorem affineLineProdReal_ofEuclidean_toEuclidean (a b z : ℝ) (i : Fin 3) :
    (LieAlgebra.AffineLineProdReal.ofEuclidean (WithLp.toLp 2 ![a, b, z])).toEuclidean i =
      ![a, b, z] i := rfl

@[simp] private theorem affineLineProdReal_add_toEuclidean
    (x y : LieAlgebra.AffineLineProdReal) (i : Fin 3) :
    (x + y).toEuclidean i = x.toEuclidean i + y.toEuclidean i := rfl

@[simp] private theorem affineLineProdReal_smul_toEuclidean
    (r : ℝ) (x : LieAlgebra.AffineLineProdReal) (i : Fin 3) :
    (r • x).toEuclidean i = r * x.toEuclidean i := rfl

@[simp] private theorem affineLineProdReal_lie_toEuclidean
    (x y : LieAlgebra.AffineLineProdReal) (i : Fin 3) :
    ⁅x, y⁆.toEuclidean i =
      ![0, x.toEuclidean 0 * y.toEuclidean 1 - x.toEuclidean 1 * y.toEuclidean 0, 0] i := rfl

/-- **Canonical Bianchi type III Lie algebra isomorphism**: for any real Lie algebra `L` and
linearly independent generators `e₁, e₂, e₃ : L` with `[e₁, e₂] = e₁`, `[e₁, e₃] = c • e₁`, and
`[e₂, e₃] = 0`, the subalgebra `LieSubalgebra.lieSpan ℝ L {e₁, e₂, e₃}` is isomorphic as a real
Lie algebra (`≃ₗ⁅ℝ⁆`) to `LieAlgebra.AffineLineProdReal`
($\mathfrak{aff}(1, \mathbb{R}) \oplus \mathbb{R}$). -/
def bianchiIIISubalgebraEquivAffineLineProdReal
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e₁ e₂ e₃ : L) (c : ℝ)
    (hlin : LinearIndependent ℝ ![e₁, e₂, e₃])
    (h12 : ⁅e₁, e₂⁆ = e₁) (h13 : ⁅e₁, e₃⁆ = c • e₁) (h23 : ⁅e₂, e₃⁆ = 0) :
    ↥(LieSubalgebra.lieSpan ℝ L ({e₁, e₂, e₃} : Set L)) ≃ₗ⁅ℝ⁆
      LieAlgebra.AffineLineProdReal :=
  let S : LieSubalgebra ℝ L := LieSubalgebra.lieSpan ℝ L ({e₁, e₂, e₃} : Set L)
  let v₁ : S := ⟨e₁, LieSubalgebra.subset_lieSpan (by simp)⟩
  let v₂ : S := ⟨e₂, LieSubalgebra.subset_lieSpan (by simp)⟩
  let v₃ : S := ⟨e₃, LieSubalgebra.subset_lieSpan (by simp)⟩
  have hv_lin : LinearIndependent ℝ ![v₁, v₂, v₃] := by
    refine LinearIndependent.of_comp S.incl.toLinearMap ?_
    have hcomp : (S.incl.toLinearMap ∘ ![v₁, v₂, v₃]) = ![e₁, e₂, e₃] := by
      funext i
      fin_cases i <;> rfl
    rwa [hcomp]
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range ![v₁, v₂, v₃]) := by
    intro u _
    have hu : (u : L) ∈ S.toSubmodule := u.property
    rw [lieSubalgebra_lieSpan_three_eq_submodule_span e₁ e₂ e₃ c h12 h13 h23] at hu
    have hrange : ((S.incl : S →ₗ[ℝ] L) '' Set.range ![v₁, v₂, v₃]) =
        ({e₁, e₂, e₃} : Set L) := by
      ext y
      simp only [Set.mem_image, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
        fin_cases i <;> simp [v₁, v₂, v₃]
      · rintro (rfl | rfl | rfl)
        · exact ⟨v₁, ⟨0, rfl⟩, rfl⟩
        · exact ⟨v₂, ⟨1, rfl⟩, rfl⟩
        · exact ⟨v₃, ⟨2, rfl⟩, rfl⟩
    rw [← hrange, ← Submodule.map_span] at hu
    rcases Submodule.mem_map.mp hu with ⟨w, hw, hwu⟩
    exact Subtype.ext hwu ▸ hw
  let b : Module.Basis (Fin 3) ℝ S := Module.Basis.mk hv_lin hv_span
  have hb0 : b 0 = v₁ := Module.Basis.mk_apply hv_lin hv_span 0
  have hb1 : b 1 = v₂ := Module.Basis.mk_apply hv_lin hv_span 1
  have hb2 : b 2 = v₃ := Module.Basis.mk_apply hv_lin hv_span 2
  have hb_12 : ⁅b 0, b 1⁆ = b 0 := Subtype.ext (by simp [hb0, hb1, v₁, v₂, h12])
  have hb_13 : ⁅b 0, b 2⁆ = c • b 0 := Subtype.ext (by simp [hb0, hb2, v₁, v₃, h13])
  have hb_23 : ⁅b 1, b 2⁆ = 0 := Subtype.ext (by simp [hb1, hb2, v₂, v₃, h23])
  { toFun := fun u ↦ LieAlgebra.AffineLineProdReal.ofEuclidean
      (WithLp.toLp 2 ![-(b.repr u 1) - c * (b.repr u 2), b.repr u 0, b.repr u 2])
    invFun := fun w ↦
      (w.toEuclidean 1) • b 0 + (-(w.toEuclidean 0 + c * w.toEuclidean 2)) • b 1 +
        (w.toEuclidean 2) • b 2
    left_inv := fun u ↦ by
      refine b.ext_elem fun i ↦ ?_
      dsimp only
      rw [basis_repr_comb3]
      fin_cases i <;> simp
    right_inv := fun w ↦ by
      refine LieAlgebra.AffineLineProdReal.ext fun i ↦ ?_
      dsimp only
      rw [affineLineProdReal_ofEuclidean_toEuclidean]
      fin_cases i <;> simp
    map_add' := fun u v ↦ by
      refine LieAlgebra.AffineLineProdReal.ext fun i ↦ ?_
      fin_cases i <;> simp
      ring
    map_smul' := fun r u ↦ by
      refine LieAlgebra.AffineLineProdReal.ext fun i ↦ ?_
      fin_cases i <;> simp
      ring
    map_lie' := fun {u v} ↦ by
      have hbr : ⁅u, v⁆ =
          ((b.repr u 0 * b.repr v 1 - b.repr u 1 * b.repr v 0) +
            c * (b.repr u 0 * b.repr v 2 - b.repr u 2 * b.repr v 0)) • b 0 := by
        conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
        simp only [Fin.sum_univ_three, add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero,
          add_zero, zero_add, hb_12, hb_13, hb_23, ← lie_skew (b 1) (b 0),
          ← lie_skew (b 2) (b 0), ← lie_skew (b 2) (b 1), neg_zero, smul_neg, smul_smul]
        module
      refine LieAlgebra.AffineLineProdReal.ext fun i ↦ ?_
      dsimp only
      rw [hbr]
      fin_cases i <;> simp; ring }

/-- Explicit coordinate formula for the inverse of
`bianchiIIISubalgebraEquivAffineLineProdReal`. -/
theorem bianchiIIISubalgebraEquivAffineLineProdReal_apply_symm
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e₁ e₂ e₃ : L) (c : ℝ)
    (hlin : LinearIndependent ℝ ![e₁, e₂, e₃])
    (h12 : ⁅e₁, e₂⁆ = e₁) (h13 : ⁅e₁, e₃⁆ = c • e₁) (h23 : ⁅e₂, e₃⁆ = 0)
    (w : LieAlgebra.AffineLineProdReal) :
    ((bianchiIIISubalgebraEquivAffineLineProdReal e₁ e₂ e₃ c hlin h12 h13 h23).symm w : L) =
      (w.toEuclidean 1) • e₁ + (-(w.toEuclidean 0 + c * w.toEuclidean 2)) • e₂ +
        (w.toEuclidean 2) • e₃ := by
  dsimp [bianchiIIISubalgebraEquivAffineLineProdReal]
  simp [Module.Basis.mk_apply]

/-- Explicit coordinate formula for `bianchiIIISubalgebraEquivAffineLineProdReal` on any linear
combination `x₁ • e₁ + x₂ • e₂ + x₃ • e₃`. -/
theorem bianchiIIISubalgebraEquivAffineLineProdReal_apply
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e₁ e₂ e₃ : L) (c : ℝ)
    (hlin : LinearIndependent ℝ ![e₁, e₂, e₃])
    (h12 : ⁅e₁, e₂⁆ = e₁) (h13 : ⁅e₁, e₃⁆ = c • e₁) (h23 : ⁅e₂, e₃⁆ = 0)
    (u : LieSubalgebra.lieSpan ℝ L ({e₁, e₂, e₃} : Set L)) (x₁ x₂ x₃ : ℝ)
    (hu : (u : L) = x₁ • e₁ + x₂ • e₂ + x₃ • e₃) :
    bianchiIIISubalgebraEquivAffineLineProdReal e₁ e₂ e₃ c hlin h12 h13 h23 u =
      LieAlgebra.AffineLineProdReal.ofEuclidean
        (WithLp.toLp 2 ![-x₂ - c * x₃, x₁, x₃]) := by
  let e := bianchiIIISubalgebraEquivAffineLineProdReal e₁ e₂ e₃ c hlin h12 h13 h23
  let w := LieAlgebra.AffineLineProdReal.ofEuclidean
    (WithLp.toLp 2 ![-x₂ - c * x₃, x₁, x₃])
  change e u = w
  rw [← e.apply_symm_apply w]
  congr 1
  refine Subtype.ext ?_
  rw [hu, bianchiIIISubalgebraEquivAffineLineProdReal_apply_symm]
  simp only [w, affineLineProdReal_ofEuclidean_toEuclidean, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  module

/-- Any Lie subalgebra `LieSubalgebra.lieSpan ℝ L {e₀, e₁, e₃}` spanned by three mutually
commuting generators `e₀, e₁, e₃` is abelian (`IsLieAbelian`). -/
theorem isLieAbelian_lieSpan_three_of_bracket_eq_zero
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e₀ e₁ e₃ : L)
    (h01 : ⁅e₀, e₁⁆ = 0) (h03 : ⁅e₀, e₃⁆ = 0) (h13 : ⁅e₁, e₃⁆ = 0) :
    IsLieAbelian (LieSubalgebra.lieSpan ℝ L ({e₀, e₁, e₃} : Set L)) := by
  rw [LieSubalgebra.isLieAbelian_lieSpan_iff]
  intro x hx y hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · simp
  · exact h01
  · exact h03
  · rw [← lie_skew, h01, neg_zero]
  · simp
  · exact h13
  · rw [← lie_skew, h03, neg_zero]
  · rw [← lie_skew, h13, neg_zero]
  · simp

end BianchiIIILieSubalgebra

end PseudoRiemannian

end
