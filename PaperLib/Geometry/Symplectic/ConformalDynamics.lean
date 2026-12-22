module

public import Mathlib.Dynamics.Ergodic.Conservative
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Symplectic.Hamiltonian.SymplecticVectorField
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Interior
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure

import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Conformal Symplectic Vector Fields, Wedge-Power Lie Derivatives, and Poincaré Recurrence

On a smooth manifold $M$ modeled on a real normed space $E$, a smooth two-form
$\sigma \in \Omega^2(M)$ unifies Liouville fields ($c = 1$, `TauCeti.IsLiouvilleVectorField`) and
symplectic fields ($c = 0$ on closed $\sigma$, `TauCeti.SmoothTwoForm.symplecticVectorFields`) via
$\mathcal{L}_X \sigma = c\,\sigma$ (`TauCeti.SmoothTwoForm.IsConformalSymplecticVectorField`):

1. **Closure and commutators**: conformal symplectic fields are closed under linear operations, with
   unique scale when $\sigma$ is nondegenerate on a nonempty positive-dimensional manifold; when $E$
   is complete, $[X, Y]$ has Hamiltonian $X(H) - c H$ when $\iota_Y \sigma = dH$ for $C^2$ $H$; for
   closed $\sigma$, smooth conformal fields satisfy $d(\iota_{[X, Y]} \sigma) = 0$ and
   $\mathcal{L}_{[X, Y]} \sigma = 0$.
2. **Wedge powers and volume divergence**: $\sigma^{\wedge k}$ and $\mathrm{vol}_{\sigma, k}$
   commute with smooth pullbacks, rescale by $c^k$ under $f^* \sigma = c\,\tau$, and satisfy
   $\mathcal{L}_X(\sigma^{\wedge (k + 1)}) = (k + 1)\,\sigma^{\wedge k} \wedge
   (\mathcal{L}_X \sigma)$ for closed $\sigma$, giving divergence $k\,g(x)$, symplectic/Hamiltonian
   volume invariance, and $\mathcal{L}_X \mathrm{vol}_{\sigma, n} = 0 \iff c = 0$ when $n \neq 0$.
3. **Poincaré recurrence**: on compact $2n$-manifolds, $\mu_{\sigma, n}$ is finite, so
   differentiable homeomorphisms, symplectomorphisms, and complete Hamiltonian flows preserving
   $\sigma$ are conservative and exhibit measurable and open-set recurrence.

## Main declarations

- `TauCeti.SmoothTwoForm.IsConformalSymplecticVectorField`, `isConformalSymplecticVectorField_iff`,
  `isConformalSymplecticVectorField_one_iff`, `IsConformalSymplecticVectorField.smul`,
  `isConformalSymplecticVectorField_zero_iff_mem_symplecticVectorFields`,
  `IsConformalSymplecticVectorField.add`, `IsConformalSymplecticVectorField.eq_of_isNondegenerate`,
  `IsConformalSymplecticVectorField.isHamiltonianVectorField_mlieBracket`,
  `mlieBracket_eq_zero_of_isLiouvilleVectorField`,
  `IsConformalSymplecticVectorField.mextDeriv_interior_mlieBracket_eq_zero`,
  `IsConformalSymplecticVectorField.mlieDerivForm_mlieBracket_eq_zero`.
- `TauCeti.SmoothForm.mpullback_wedgePow_of_mpullback_eq_smul`,
  `TauCeti.SmoothTwoForm.mpullback_volumeForm_eq`, `mpullback_volumeForm_of_mpullback_eq_smul`,
  `TauCeti.SmoothForm.mlieDerivForm_wedgePow_succ`,
  `SmoothForm.mlieDerivForm_wedgePow_apply_of_mlieDerivForm_eq_smul`,
  `mlieDerivForm_volumeForm_apply_of_mlieDerivForm_eq_smul`,
  `mlieDerivForm_wedgePow_eq_zero_of_mem_symplecticVectorFields`,
  `mlieDerivForm_volumeForm_eq_zero_of_mem_symplecticVectorFields`,
  `IsConformalSymplecticVectorField.mlieDerivForm_volumeForm_eq_zero_iff`,
  `TauCeti.exists_smooth_isLiouvilleVectorField_mlieDerivForm_volumeForm_ne_zero`,
  `TauCeti.exists_smooth_symplecticVectorField_ne_zero_mlieDerivForm_volumeForm_eq_zero`.
- `TauCeti.SmoothTwoForm.isFiniteMeasure_liouvilleMeasure`,
  `Homeomorph.conservative_liouvilleMeasure`, `Diffeomorph.conservative_liouvilleMeasure`,
  `Homeomorph.exists_mem_iterate_mem_of_liouvilleMeasure_ne_zero`,
  `IsNondegenerate.exists_mem_iterate_mem_of_isOpen`,
  `IsSymplectic.conservative_globalFlowDiffeomorph_liouvilleMeasure`,
  `IsSymplectic.exists_mem_globalFlowDiffeomorph_mul_mem_of_isOpen`.
-/

@[expose] public section
noncomputable section

open Bundle Filter MeasureTheory Module Set VectorField
open scoped ContDiff Manifold Topology

/-! ### Conformal symplectic vector fields and commutator laws -/

namespace TauCeti
section LieDerivAndBracketHelpers
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

private theorem mlieDerivForm_zero_left (φ : RoughForm I M F k) :
    mlieDerivForm (0 : (x : M) → TangentSpace I x) φ = 0 := by
  funext x; rw [mlieDerivForm_def, VectorField.mpullbackWithin_zero]
  change lieDerivFormWithin (0 : E → E) (RoughForm.inChartAt φ x) (Set.range I)
    (extChartAt I x x) = (0 : E [⋀^Fin k]→L[ℝ] F)
  ext v; rw [lieDerivFormWithin_apply]; simp

private theorem mlieDerivForm_smul_left [IsManifold I 1 M] (a : ℝ) (φ : RoughForm I M F k)
    {X : (x : M) → TangentSpace I x}
    (hX : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M))) :
    mlieDerivForm (a • X) φ = a • mlieDerivForm X φ := by
  funext x
  let V' : E → E := VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm X (Set.range I)
  have hs := I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have hX' : DifferentiableWithinAt ℝ V' (Set.range I) (extChartAt I x x) := by
    simpa [V', Set.preimage_univ, Set.univ_inter] using (hX x).mdifferentiableWithinAt
      (s := Set.univ) |>.differentiableWithinAt_mpullbackWithin_extChartAt_symm
  rw [mlieDerivForm_def, Pi.smul_apply, mlieDerivForm_def, VectorField.mpullbackWithin_const_smul]
  change lieDerivFormWithin (a • V') (RoughForm.inChartAt φ x) (Set.range I) (extChartAt I x x) =
    a • lieDerivFormWithin V' (RoughForm.inChartAt φ x) (Set.range I) (extChartAt I x x)
  rw [lieDerivFormWithin_def, lieDerivFormWithin_def, fderivWithin_const_smul hs hX',
    Pi.smul_apply, map_smul, map_smul, smul_add]
end LieDerivAndBracketHelpers

namespace SmoothTwoForm
section ConformalHierarchy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {c c₁ c₂ : ℝ} {X Y : (x : M) → TangentSpace I x}

/-- A vector field $X$ on $M$ is a **conformal symplectic vector field** of $\sigma$ with scale
$c \in \mathbb{R}$ when $\mathcal{L}_X \sigma = c\,\sigma$. -/
def IsConformalSymplecticVectorField (σ : SmoothTwoForm I M) (c : ℝ)
    (X : (x : M) → TangentSpace I x) : Prop := mlieDerivForm X σ.val = c • σ.val

/-- Characterization of conformal symplectic vector fields of $\sigma$ with scale $c$. -/
@[simp, grind =]
theorem isConformalSymplecticVectorField_iff :
    σ.IsConformalSymplecticVectorField c X ↔ mlieDerivForm X σ.val = c • σ.val := Iff.rfl

/-- Scale $c = 1$ characterizes Liouville vector fields of $\sigma$. -/
@[grind =]
theorem isConformalSymplecticVectorField_one_iff :
    σ.IsConformalSymplecticVectorField 1 X ↔ IsLiouvilleVectorField σ.val X := by
  rw [isConformalSymplecticVectorField_iff, one_smul, isLiouvilleVectorField_iff]

/-- For closed $\sigma$, scale $c = 0$ on smooth fields characterizes `σ.symplecticVectorFields`. -/
theorem isConformalSymplecticVectorField_zero_iff_mem_symplecticVectorFields (hσ : σ.IsClosed)
    {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} :
    σ.IsConformalSymplecticVectorField 0 X ↔ X ∈ σ.symplecticVectorFields := by
  rw [isConformalSymplecticVectorField_iff, zero_smul,
    mem_symplecticVectorFields_iff_mlieDerivForm_eq_zero hσ]

/-- The zero vector field is conformal symplectic for any smooth two-form with scale $0$. -/
@[grind .]
theorem isConformalSymplecticVectorField_zero_vectorField (σ : SmoothTwoForm I M) :
    σ.IsConformalSymplecticVectorField 0 0 := by
  rw [isConformalSymplecticVectorField_iff, zero_smul, mlieDerivForm_zero_left]

/-- Scaling a differentiable conformal symplectic field of scale $c$ by $a$ gives scale $a c$. -/
theorem IsConformalSymplecticVectorField.smul (hX : σ.IsConformalSymplecticVectorField c X)
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M))) (a : ℝ) :
    σ.IsConformalSymplecticVectorField (a * c) (a • X) := by
  rw [isConformalSymplecticVectorField_iff, mlieDerivForm_smul_left a σ.val hXd,
    isConformalSymplecticVectorField_iff.1 hX, mul_smul]

/-- Adding two differentiable conformal symplectic vector fields adds their scales. -/
theorem IsConformalSymplecticVectorField.add (hX : σ.IsConformalSymplecticVectorField c₁ X)
    (hY : σ.IsConformalSymplecticVectorField c₂ Y)
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hYd : MDifferentiable I I.tangent (fun y ↦ (Y y : TangentBundle I M))) :
    σ.IsConformalSymplecticVectorField (c₁ + c₂) (X + Y) := by
  rw [isConformalSymplecticVectorField_iff]; funext x
  rw [mlieDerivForm_add_left σ.val (hXd x) (hYd x),
    congrFun (isConformalSymplecticVectorField_iff.1 hX) x,
    congrFun (isConformalSymplecticVectorField_iff.1 hY) x, add_smul, Pi.add_apply]

/-- Negating a differentiable conformal symplectic vector field negates its scale. -/
theorem IsConformalSymplecticVectorField.neg (hX : σ.IsConformalSymplecticVectorField c X)
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M))) :
    σ.IsConformalSymplecticVectorField (-c) (-X) := by
  simpa only [neg_one_mul, neg_one_smul] using hX.smul hXd (-1)

/-- Subtracting two differentiable conformal symplectic vector fields subtracts their scales. -/
theorem IsConformalSymplecticVectorField.sub (hX : σ.IsConformalSymplecticVectorField c₁ X)
    (hY : σ.IsConformalSymplecticVectorField c₂ Y)
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hYd : MDifferentiable I I.tangent (fun y ↦ (Y y : TangentBundle I M))) :
    σ.IsConformalSymplecticVectorField (c₁ - c₂) (X - Y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hX.add (hY.neg hYd) hXd (mdifferentiable_neg_section hYd)

/-- On a nonempty manifold modeled on a nontrivial normed space $E$, the conformal scale $c$ of any
vector field $X$ for a fiberwise nondegenerate two-form $\sigma$ is uniquely determined. -/
theorem IsConformalSymplecticVectorField.eq_of_isNondegenerate [Nontrivial E] [Nonempty M]
    (hσ : σ.IsNondegenerate) (h₁ : σ.IsConformalSymplecticVectorField c₁ X)
    (h₂ : σ.IsConformalSymplecticVectorField c₂ X) : c₁ = c₂ := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have h₁x := congrFun (isConformalSymplecticVectorField_iff.1 h₁) x
  have h₂x := congrFun (isConformalSymplecticVectorField_iff.1 h₂) x
  rw [Pi.smul_apply] at h₁x h₂x
  have heq : (c₁ - c₂) • σ.val x = 0 := by rw [sub_smul, ← h₁x, ← h₂x, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 heq).resolve_right (hσ.apply_ne_zero x))
end ConformalHierarchy

section CommutatorLaws
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M}

/-- **Conformal–Hamiltonian commutator law**: when $E$ is complete, if $X$ is a differentiable
conformal symplectic vector field of $\sigma$ with scale $c$ and $Y$ is a differentiable Hamiltonian
field of a $C^2$ function $H$, then $[X, Y]$ is a Hamiltonian vector field of $X(H) - c H$. -/
theorem IsConformalSymplecticVectorField.isHamiltonianVectorField_mlieBracket [CompleteSpace E]
    {c : ℝ} {H : M → ℝ} {X Y : (x : M) → TangentSpace I x}
    (hX : σ.IsConformalSymplecticVectorField c X) (hY : σ.IsHamiltonianVectorField H Y)
    (hH : ContMDiff I 𝓘(ℝ) 2 H)
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hYd : MDifferentiable I I.tangent (fun y ↦ (Y y : TangentBundle I M))) :
    σ.IsHamiltonianVectorField (fun x ↦ mvfderiv I H x (X x) - c * H x) (mlieBracket I X Y) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have h2 : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp
  refine isHamiltonianVectorField_iff.2 fun x v ↦ ?_
  let Z : (y : M) → TangentSpace I y := FiberBundle.extend E v
  have hZ : MDifferentiableAt I I.tangent (fun y ↦ (Z y : TangentBundle I M)) x :=
    FiberBundle.mdifferentiableAt_extend I E v
  have hZx : Z x = v := FiberBundle.extend_apply_self E v
  have hYd_x := hYd x
  have hL := mlieDerivForm_apply_vectorField (V := X) (X := ![Y, Z]) (σ.mdifferentiableAt x)
    (fun i ↦ by fin_cases i <;> assumption)
  have hLx : mlieDerivForm X σ.val x (fun i ↦ ![Y, Z] i x) = c * mvfderiv I H x v := by
    rw [isConformalSymplecticVectorField_iff.1 hX, Pi.smul_apply,
      smul_apply, smul_eq_mul,
      show (fun i ↦ ![Y, Z] i x) = ![Y x, v] by funext i; fin_cases i <;> simp [hZx],
      ← SmoothBundleForm.eval₂_apply, isHamiltonianVectorField_iff.1 hY x]
  have hfun : (fun y ↦ σ.val y fun i ↦ ![Y, Z] i y) = fun y ↦ mvfderiv I H y (Z y) := funext fun y ↦
    by rw [show (fun i ↦ ![Y, Z] i y) = ![Y y, Z y] by funext i; fin_cases i <;> rfl,
         ← SmoothBundleForm.eval₂_apply, isHamiltonianVectorField_iff.1 hY y]
  rw [hLx, hfun, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one,
    show Function.update (fun i ↦ ![Y, Z] i x) 0 (mlieBracket I X Y x) =
      ![mlieBracket I X Y x, v] by funext i; fin_cases i <;> simp [hZx],
    show Function.update (fun i ↦ ![Y, Z] i x) 1 (mlieBracket I X Z x) =
      ![Y x, mlieBracket I X Z x] by funext i; fin_cases i <;> rfl,
    ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply,
    isHamiltonianVectorField_iff.1 hY x, mvfderiv_mlieBracket (hH x) h2 (hXd x) hZ, hZx] at hL
  change SmoothBundleForm.eval₂ σ x (mlieBracket I X Y x) v =
    mvfderiv I ((fun y ↦ mvfderiv I H y (X y)) - c • H) x v
  rw [mvfderiv_sub (mdifferentiableAt_mvfderiv_apply (hH x) le_rfl (hXd x))
    (((hH x).mdifferentiableAt (by simp)).const_smul c), sub_apply, mvfderiv_const_smul_field,
    smul_apply, smul_eq_mul]; linarith

/-- If $X$ is a differentiable Liouville field of $\sigma$ and $H$ is $C^2$ with $X(H) = H$, then
$[X, Y]$ has Hamiltonian $0$ for every differentiable Hamiltonian field $Y$ of $H$. -/
theorem isHamiltonianVectorField_zero_mlieBracket_of_isLiouvilleVectorField [CompleteSpace E]
    {H : M → ℝ} {X Y : (x : M) → TangentSpace I x} (hX : IsLiouvilleVectorField σ.val X)
    (hY : σ.IsHamiltonianVectorField H Y) (hH : ContMDiff I 𝓘(ℝ) 2 H)
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hYd : MDifferentiable I I.tangent (fun y ↦ (Y y : TangentBundle I M)))
    (hhom : ∀ x, mvfderiv I H x (X x) = H x) :
    σ.IsHamiltonianVectorField 0 (mlieBracket I X Y) := by
  have hbr := (isConformalSymplecticVectorField_one_iff.2 hX).isHamiltonianVectorField_mlieBracket
    hY hH hXd hYd
  rwa [show (fun x ↦ mvfderiv I H x (X x) - 1 * H x) = 0 from
    funext fun x ↦ by rw [hhom x, one_mul, sub_self, Pi.zero_apply]] at hbr

/-- If $\sigma$ is fiberwise nondegenerate, $X$ is a differentiable Liouville field of $\sigma$, and
$H$ is $C^2$ with $X(H) = H$, then $[X, Y] = 0$ for any differentiable Hamiltonian field $Y$ of $H$.
-/
theorem mlieBracket_eq_zero_of_isLiouvilleVectorField [CompleteSpace E]
    (hσ : σ.IsNondegenerate) {H : M → ℝ} {X Y : (x : M) → TangentSpace I x}
    (hX : IsLiouvilleVectorField σ.val X) (hY : σ.IsHamiltonianVectorField H Y)
    (hH : ContMDiff I 𝓘(ℝ) 2 H)
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hYd : MDifferentiable I I.tangent (fun y ↦ (Y y : TangentBundle I M)))
    (hhom : ∀ x, mvfderiv I H x (X x) = H x) : mlieBracket I X Y = 0 := by
  have h0 := isHamiltonianVectorField_zero_mlieBracket_of_isLiouvilleVectorField
    hX hY hH hXd hYd hhom
  refine hσ.interior_injective ?_
  change RoughForm.interior (mlieBracket I X Y) σ.val = RoughForm.interior 0 σ.val
  rw [isHamiltonianVectorField_iff_interior_eq.1 h0, RoughForm.interior_zero_field]
  ext x v; rw [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  change mvfderiv I (fun _ : M ↦ (0 : ℝ)) x (v 0) = 0; rw [mvfderiv_const]; rfl

/-- **Derived symplectic commutator** (contraction form): for closed $\sigma$ and smooth conformal
symplectic vector fields $X$ and $Y$ with scales $c_1$ and $c_2$, $d(\iota_{[X, Y]} \sigma) = 0$. -/
theorem IsConformalSymplecticVectorField.mextDeriv_interior_mlieBracket_eq_zero
    (hσ : σ.IsClosed) {c₁ c₂ : ℝ} {X Y : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hX : σ.IsConformalSymplecticVectorField c₁ X)
    (hY : σ.IsConformalSymplecticVectorField c₂ Y) :
    mextDeriv (RoughForm.interior (mlieBracket I X Y) σ.val) = 0 := by
  have hXd := X.contMDiff.mdifferentiable (by simp)
  have hYd := Y.contMDiff.mdifferentiable (by simp)
  let f : M → ℝ := fun x ↦ σ.eval₂ x (Y x) (X x)
  have hf : ContMDiff I 𝓘(ℝ) 2 f := SmoothForm.contMDiff_apply (n := (2 : ℕ∞)) (b := id) σ
    (Y.contMDiff.of_le (by simp)) (X.contMDiff.of_le (by simp))
  let ω₁ : SmoothForm I M ℝ 1 := c₂ • σ.interiorₗ X + (-c₁) • σ.interiorₗ Y
  have hι : RoughForm.interior (mlieBracket I X Y) σ.val =
      ω₁.val + mextDeriv (RoughForm.ofFunction I f) := by
    ext x u; rw [show u = ![u 0] by funext i; fin_cases i; rfl]
    let Z : (y : M) → TangentSpace I y := FiberBundle.extend E (u 0)
    have hZ : MDifferentiableAt I I.tangent (fun y ↦ (Z y : TangentBundle I M)) x :=
      FiberBundle.mdifferentiableAt_extend I E (u 0)
    have hZx : Z x = u 0 := FiberBundle.extend_apply_self E (u 0)
    have hYd_x := hYd x
    have hL := mlieDerivForm_apply_vectorField (V := X) (X := ![Y, Z]) (σ.mdifferentiableAt x)
      (fun i ↦ by fin_cases i <;> assumption)
    have hLx : mlieDerivForm X σ.val x (fun i ↦ ![⇑Y, Z] i x) = c₁ * σ.val x ![Y x, u 0] := by
      rw [isConformalSymplecticVectorField_iff.1 hX, Pi.smul_apply,
        smul_apply, smul_eq_mul]
      congr 2; funext i; fin_cases i <;> simp [hZx]
    have hd := SmoothForm.mextDeriv_apply_one (φ := σ.interiorₗ Y) (hXd x) hZ
    have hdx : mextDeriv (σ.interiorₗ Y).val x ![X x, Z x] = c₂ * σ.val x ![X x, u 0] := by
      rw [coe_interiorₗ, ← SmoothForm.mlieDerivForm_eq_mextDeriv_interior hYd hσ,
        isConformalSymplecticVectorField_iff.1 hY, Pi.smul_apply,
        smul_apply, smul_eq_mul, hZx]
    have hfun : (fun y ↦ σ.val y fun i ↦ ![⇑Y, Z] i y) = fun y ↦ (σ.interiorₗ Y).val y ![Z y] := by
      funext y; rw [coe_interiorₗ, RoughForm.interior_apply]; congr 1; funext i; fin_cases i <;> rfl
    rw [hLx, hfun, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one,
      show Function.update (fun i ↦ ![⇑Y, Z] i x) 0 (mlieBracket I X Y x) =
        ![mlieBracket I X Y x, u 0] by funext i; fin_cases i <;> simp [hZx],
      show Function.update (fun i ↦ ![⇑Y, Z] i x) 1 (mlieBracket I X Z x) =
        ![Y x, mlieBracket I X Z x] by funext i; fin_cases i <;> rfl] at hL
    rw [hdx, show (fun y ↦ (σ.interiorₗ Y).val y ![X y]) = f from
      funext fun y ↦ by simp [f, SmoothBundleForm.eval₂_apply], hZx] at hd
    have hhd : c₂ * σ.val x ![X x, u 0] =
        mvfderiv I (fun y ↦ (σ.interiorₗ Y).val y ![Z y]) x (X x) -
        mvfderiv I f x (u 0) - σ.val x ![Y x, mlieBracket I X Z x] := by
      simpa [coe_interiorₗ] using hd
    simp only [ω₁, Submodule.coe_add, Submodule.coe_smul, coe_interiorₗ, RoughForm.interior_apply,
      Pi.add_apply, Pi.smul_apply, add_apply,
      smul_apply, smul_eq_mul, mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero]; linarith
  have hω₁ : mextDeriv ω₁.val = 0 := by
    rw [← mextDerivₗ_apply I 1 ω₁, show ω₁ = c₂ • σ.interiorₗ X + (-c₁) • σ.interiorₗ Y from rfl,
      map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
      mextDerivₗ_apply, mextDerivₗ_apply, coe_interiorₗ, coe_interiorₗ,
      ← SmoothForm.mlieDerivForm_eq_mextDeriv_interior hXd hσ,
      ← SmoothForm.mlieDerivForm_eq_mextDeriv_interior hYd hσ,
      isConformalSymplecticVectorField_iff.1 hX, isConformalSymplecticVectorField_iff.1 hY]
    ext x v
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, add_apply,
      smul_apply, FunLike.coe_zero, smul_eq_mul]; ring
  rw [hι]; funext x
  rw [mextDeriv_add ((ω₁.isSmoothForm.contDiffWithinAt_inChartAt_self x).differentiableWithinAt
      (by simp)) (((isSmoothForm_mextDeriv (isSmoothForm_ofFunction_iff.mpr hf) (n := 1)
      (by norm_num)).contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)),
    hω₁, mextDeriv_mextDeriv_ofFunction hf]; simp

private theorem mdifferentiable_mlieBracket_smooth
    (X Y : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    MDifferentiable I I.tangent (fun y ↦ (mlieBracket I X Y y : TangentBundle I M)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  intro x; rw [mdifferentiableAt_section_iff]
  let e := extChartAt I x
  have hs := (chartAt H x).open_source
  have he : ContMDiffOn I 𝓘(ℝ, E) ∞ e (chartAt H x).source :=
    fun _ hy ↦ (contMDiffAt_extChartAt' (n := ∞) hy).contMDiffWithinAt
  have hd1 := (he.contMDiffOn_mvfderiv_apply hs Y.contMDiff.contMDiffOn
    (by simp)).contMDiffOn_mvfderiv_apply hs X.contMDiff.contMDiffOn (by simp)
  have hd2 := (he.contMDiffOn_mvfderiv_apply hs X.contMDiff.contMDiffOn
    (by simp)).contMDiffOn_mvfderiv_apply hs Y.contMDiff.contMDiffOn (by simp)
  refine (((hd1.sub hd2).contMDiffAt (hs.mem_nhds (mem_chart_source H x))).mdifferentiableAt
    (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [chart_source_mem_nhds H x] with y hy
  have hf : ContMDiffAt I 𝓘(ℝ, E) 2 e y := (contMDiffAt_extChartAt' (n := ∞) hy).of_le (by simp)
  have hX' := X.contMDiff.mdifferentiableAt (x := y) (by simp)
  have hY' := Y.contMDiff.mdifferentiableAt (x := y) (by simp)
  have hXc : DifferentiableWithinAt ℝ
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm X (Set.range I))
      (Set.range I) (extChartAt I y y) := by
    simpa only [Set.preimage_univ, Set.univ_inter] using
      (hX'.mdifferentiableWithinAt
        (s := Set.univ)).differentiableWithinAt_mpullbackWithin_extChartAt_symm
  have hYc : DifferentiableWithinAt ℝ
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm Y (Set.range I))
      (Set.range I) (extChartAt I y y) := by
    simpa only [Set.preimage_univ, Set.univ_inter] using
      (hY'.mdifferentiableWithinAt
        (s := Set.univ)).differentiableWithinAt_mpullbackWithin_extChartAt_symm
  have hchart := TauCeti.fderivWithin_chart_apply_mpullbackWithin (p := e) (U := mlieBracket I X Y)
    (mem_extChartAt_target y)
  rw [extChartAt_to_inv, mpullbackWithin_extChartAt_symm_self] at hchart
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
      (trivializationAt E (TangentSpace I) x) (by simpa using hy),
    TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hy]
  change mvfderiv I e y (mlieBracket I X Y y) = _
  have hbr : mlieBracket I X Y y = lieBracketWithin ℝ
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm X (Set.range I))
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm Y (Set.range I))
      (Set.range I) (extChartAt I y y) := by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_apply, Set.preimage_univ, Set.univ_inter]
    exact congrArg (fun L : E →L[ℝ] E ↦ L _)
      ((congrArg (fun L : E →L[ℝ] E ↦ L.inverse) mfderiv_extChartAt_self).trans
        ContinuousLinearMap.inverse_id)
  rw [← hchart, hbr,
    fderivWithin_apply_lieBracket
      (contMDiffWithinAt_iff_contDiffWithinAt.mp (contMDiffAt_iff_source.mp hf)) (by simp)
      I.uniqueDiffOn (I.range_subset_closure_interior (Set.mem_range_self (f := I) _))
      (Set.mem_range_self (f := I) _) hXc hYc,
    fderivWithin_fderivWithin_chart_apply_mpullbackWithin (U := Y),
    fderivWithin_fderivWithin_chart_apply_mpullbackWithin (U := X)]

/-- **Derived symplectic commutator** (Lie derivative form): for closed $\sigma$ and smooth
conformal symplectic fields $X$ and $Y$, $\mathcal{L}_{[X, Y]} \sigma = 0$. -/
theorem IsConformalSymplecticVectorField.mlieDerivForm_mlieBracket_eq_zero
    (hσ : σ.IsClosed) {c₁ c₂ : ℝ} {X Y : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hX : σ.IsConformalSymplecticVectorField c₁ X)
    (hY : σ.IsConformalSymplecticVectorField c₂ Y) :
    mlieDerivForm (mlieBracket I X Y) σ.val = 0 := by
  rw [SmoothForm.mlieDerivForm_eq_mextDeriv_interior (mdifferentiable_mlieBracket_smooth X Y) hσ,
    hX.mextDeriv_interior_mlieBracket_eq_zero hσ hY]

/-- The Lie bracket $[X, Y]$ of smooth conformal symplectic fields of closed $\sigma$ has scale $0$.
-/
theorem IsConformalSymplecticVectorField.isConformalSymplecticVectorField_mlieBracket
    (hσ : σ.IsClosed) {c₁ c₂ : ℝ} {X Y : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hX : σ.IsConformalSymplecticVectorField c₁ X)
    (hY : σ.IsConformalSymplecticVectorField c₂ Y) :
    σ.IsConformalSymplecticVectorField 0 (mlieBracket I X Y) := by
  rw [isConformalSymplecticVectorField_iff, zero_smul]
  exact hX.mlieDerivForm_mlieBracket_eq_zero hσ hY
end CommutatorLaws
end SmoothTwoForm

/-! ### Wedge-power pullbacks, Cartan–Leibniz derivation, and conformal volume divergence -/

namespace SmoothForm
section PullbackWedgePow
variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- Conformal rescaling of wedge powers: if $f^* \varphi = c\,\psi$, then
$f^*(\varphi^{\wedge k}) = c^k\,\psi^{\wedge k}$. -/
theorem mpullback_wedgePow_of_mpullback_eq_smul {l : ℕ} {f : N → M} (hf : ContMDiff J I ∞ f)
    {φ : SmoothForm I M ℝ l} {ψ : SmoothForm J N ℝ l} {c : ℝ}
    (h : mpullback f hf φ = c • ψ) (k : ℕ) :
    mpullback f hf (φ.wedgePow k) = (c ^ k) • ψ.wedgePow k := by
  rw [mpullback_wedgePow, h]; apply Subtype.ext; funext x
  rw [wedgePow_apply, Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.wedgePow_smul,
    Submodule.coe_smul, Pi.smul_apply, wedgePow_apply]
end PullbackWedgePow

section WedgePowLieDeriv
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem coe_wedgePow_zero (σ : SmoothTwoForm I M) :
    (σ.wedgePow 0).val = RoughForm.ofFunction I (fun _ ↦ (1 : ℝ)) := by
  ext x v; rw [wedgePow_apply, ContinuousAlternatingMap.wedgePow_zero_apply,
    RoughForm.ofFunction_apply]

private theorem isClosed_wedgePow {σ : SmoothTwoForm I M} (hσ : σ.IsClosed) (k : ℕ) :
    (σ.wedgePow k).IsClosed := by
  rw [σ.wedgePow_eq_factorial_smul_volumeForm k]
  exact (isClosed_def _).mpr <| by
    rw [Submodule.coe_smul, mextDeriv_smul, (isClosed_def _).mp (σ.isClosed_volumeForm hσ k),
      smul_zero]

/-- **Intrinsic Cartan–Leibniz wedge-power Lie derivative**: for closed $\sigma$ and smooth $X$,
$\mathcal{L}_X(\sigma^{\wedge (k + 1)}) = (k + 1)\,\sigma^{\wedge k} \wedge (\mathcal{L}_X \sigma)$.
-/
theorem mlieDerivForm_wedgePow_succ {σ : SmoothTwoForm I M} (hσ : σ.IsClosed)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (k : ℕ) :
    mlieDerivForm X (σ.wedgePow (k + 1)).val =
      ((k + 1 : ℝ)) • RoughForm.wedge (σ.wedgePow k).val (mlieDerivForm X σ.val) := by
  have hXd := X.contMDiff.mdifferentiable (by simp)
  have hclosed_k : mextDeriv (σ.wedgePow k).val = 0 :=
    (isClosed_def _).mp (isClosed_wedgePow hσ k)
  rw [mlieDerivForm_eq_mextDeriv_interior hXd (isClosed_wedgePow hσ (k + 1))]
  let α : SmoothForm I M ℝ 1 := σ.interiorₗ X
  let ωk : SmoothForm I M ℝ (2 * k) := σ.wedgePow k
  have hcurry (y : M) : (σ.val y).curryLeftTopological (X y) = RoughForm.interior X σ.val y := by
    ext u; rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply, RoughForm.interior_apply]
  have hcast_eq : RoughForm.interior X (σ.wedgePow (k + 1)).val =
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_comm 1 (2 * k)) (((k : ℝ) + 1) • wedge α ωk)).val := by
    ext y w
    rw [RoughForm.interior_apply, wedgePow_apply,
      ContinuousAlternatingMap.wedgePow_succ_apply_vecCons, hcurry, cast_apply,
      Submodule.coe_smul, coe_wedge]
    simp only [Pi.smul_apply, smul_apply, smul_eq_mul,
      RoughForm.wedge_def, RoughForm.wedgeWith_apply', α, SmoothTwoForm.coe_interiorₗ, ωk,
      wedgePow_apply]
  rw [hcast_eq]; ext x v
  have hcast_d {a b : ℕ} (hab : a = b) (φ : SmoothForm I M ℝ a)
      (u : Fin (b + 1) → TangentSpace I x) :
      mextDeriv (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hab φ).val x u =
        mextDeriv φ.val x (u ∘ Fin.cast (congrArg (· + 1) hab)) := by subst hab; rfl
  rw [hcast_d, Submodule.coe_smul, mextDeriv_smul, coe_wedge, Pi.smul_apply,
    smul_apply, mextDeriv_wedge_apply α ωk x,
    show mextDeriv α.val = mlieDerivForm X σ.val by
      rw [SmoothTwoForm.coe_interiorₗ, ← mlieDerivForm_eq_mextDeriv_interior hXd hσ],
    hclosed_k, RoughForm.wedge_zero_right]
  simp only [Pi.smul_apply, smul_apply, Pi.zero_apply,
    FunLike.coe_zero, smul_zero, add_zero]
  congr 1; rw [RoughForm.wedge_comm, Even.neg_one_pow ⟨2 * k, by ring⟩, one_smul]; rfl

/-- Pointwise function-conformal wedge-power divergence: if $\sigma$ is closed and
$(\mathcal{L}_X \sigma)_x = g(x)\,\sigma_x$ for all $x$, then
$\bigl(\mathcal{L}_X(\sigma^{\wedge k})\bigr)_x = (k\,g(x))\,(\sigma^{\wedge k})_x$. -/
theorem mlieDerivForm_wedgePow_apply_of_mlieDerivForm_eq_smul {σ : SmoothTwoForm I M}
    (hσ : σ.IsClosed) {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} {g : M → ℝ}
    (hg : ∀ x, mlieDerivForm X σ.val x = g x • σ.val x) (k : ℕ) (x : M) :
    mlieDerivForm X (σ.wedgePow k).val x = ((k : ℝ) * g x) • (σ.wedgePow k).val x := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, zero_smul, mlieDerivForm_eq_interior_mextDeriv, coe_wedgePow_zero]
    ext v; rw [RoughForm.interior_apply, mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, mvfderiv_const]; rfl
  | succ m ih =>
    rw [mlieDerivForm_wedgePow_succ hσ X m, Pi.smul_apply, RoughForm.wedge_def,
      RoughForm.wedgeWith_apply', hg x, ContinuousAlternatingMap.pairedWedge_smul_right,
      wedgePow_apply, ← ContinuousAlternatingMap.wedgePow_succ, ← wedgePow_apply, smul_smul]
    congr 1; push_cast; ring
end WedgePowLieDeriv
end SmoothForm

namespace SmoothTwoForm
section VolumePullbackAndDivergence
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem volumeForm_eq_smul_wedgePow {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] (σ : SmoothTwoForm J N) (k : ℕ) :
    σ.volumeForm k = ((k.factorial : ℝ)⁻¹) • σ.wedgePow k := by
  apply Subtype.ext; funext x
  rw [SmoothTwoForm.volumeForm_apply, Submodule.coe_smul, Pi.smul_apply, SmoothForm.wedgePow_apply]

/-- Pullback commutes with $\mathrm{vol}_{\sigma, k}$: $f^*(\mathrm{vol}_{\sigma, k}) =
\mathrm{vol}_{f^* \sigma, k}$. -/
@[simp]
theorem mpullback_volumeForm_eq {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] (f : N → M) (hf : ContMDiff J I ∞ f) (σ : SmoothTwoForm I M) (k : ℕ) :
    SmoothForm.mpullback f hf (σ.volumeForm k) = volumeForm (SmoothForm.mpullback f hf σ) k := by
  rw [volumeForm_eq_smul_wedgePow σ k, map_smul, SmoothForm.mpullback_wedgePow,
    ← volumeForm_eq_smul_wedgePow (SmoothForm.mpullback f hf σ) k]

/-- Conformal rescaling of $\mathrm{vol}_{\sigma, k}$: if $f^* \sigma = c\,\tau$, then
$f^*(\mathrm{vol}_{\sigma, k}) = c^k\,\mathrm{vol}_{\tau, k}$. -/
theorem mpullback_volumeForm_of_mpullback_eq_smul {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] {f : N → M} (hf : ContMDiff J I ∞ f)
    {σ : SmoothTwoForm I M} {τ : SmoothTwoForm J N} {c : ℝ}
    (h : SmoothForm.mpullback f hf σ = c • τ) (k : ℕ) :
    SmoothForm.mpullback f hf (σ.volumeForm k) = (c ^ k) • τ.volumeForm k := by
  rw [volumeForm_eq_smul_wedgePow σ k, map_smul,
    SmoothForm.mpullback_wedgePow_of_mpullback_eq_smul hf h k, smul_comm,
    ← volumeForm_eq_smul_wedgePow τ k]

/-- Pointwise function-conformal symplectic volume divergence: if $\sigma$ is closed and
$(\mathcal{L}_X \sigma)_x = g(x)\,\sigma_x$ for all $x$, then
$(\mathcal{L}_X \mathrm{vol}_{\sigma, k})_x = (k\,g(x))\,(\mathrm{vol}_{\sigma, k})_x$. -/
theorem mlieDerivForm_volumeForm_apply_of_mlieDerivForm_eq_smul {σ : SmoothTwoForm I M}
    (hσ : σ.IsClosed) {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} {g : M → ℝ}
    (hg : ∀ x, mlieDerivForm X σ.val x = g x • σ.val x) (k : ℕ) (x : M) :
    mlieDerivForm X (σ.volumeForm k).val x = ((k : ℝ) * g x) • (σ.volumeForm k).val x := by
  rw [volumeForm_eq_smul_wedgePow σ k, Submodule.coe_smul, mlieDerivForm_smul, Pi.smul_apply,
    Pi.smul_apply, SmoothForm.mlieDerivForm_wedgePow_apply_of_mlieDerivForm_eq_smul hσ hg k x,
    smul_comm]

/-- Symplectic vector fields of closed $\sigma$ annihilate $\sigma^{\wedge k}$. -/
theorem mlieDerivForm_wedgePow_eq_zero_of_mem_symplecticVectorFields {σ : SmoothTwoForm I M}
    (hσ : σ.IsClosed) {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hX : X ∈ σ.symplecticVectorFields) (k : ℕ) : mlieDerivForm X (σ.wedgePow k).val = 0 := by
  have hL0 := (mem_symplecticVectorFields_iff_mlieDerivForm_eq_zero hσ).1 hX
  funext x
  rw [SmoothForm.mlieDerivForm_wedgePow_apply_of_mlieDerivForm_eq_smul hσ (g := fun _ ↦ 0)
    (fun y ↦ by rw [hL0, Pi.zero_apply, zero_smul]) k x, mul_zero, zero_smul, Pi.zero_apply]

/-- Symplectic vector fields of closed $\sigma$ annihilate $\mathrm{vol}_{\sigma, k}$. -/
theorem mlieDerivForm_volumeForm_eq_zero_of_mem_symplecticVectorFields {σ : SmoothTwoForm I M}
    (hσ : σ.IsClosed) {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hX : X ∈ σ.symplecticVectorFields) (k : ℕ) : mlieDerivForm X (σ.volumeForm k).val = 0 := by
  rw [volumeForm_eq_smul_wedgePow σ k, Submodule.coe_smul, mlieDerivForm_smul,
    mlieDerivForm_wedgePow_eq_zero_of_mem_symplecticVectorFields hσ hX k, smul_zero]

/-- Smooth Hamiltonian vector fields of closed $\sigma$ annihilate $\mathrm{vol}_{\sigma, k}$. -/
theorem mlieDerivForm_volumeForm_eq_zero_of_isHamiltonianVectorField {σ : SmoothTwoForm I M}
    (hσ : σ.IsClosed) {H : M → ℝ} (hH : ContMDiff I 𝓘(ℝ) ∞ H)
    {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} (hX : σ.IsHamiltonianVectorField H X) (k : ℕ) :
    mlieDerivForm X (σ.volumeForm k).val = 0 := by
  let φ : SmoothForm I M ℝ 0 :=
    ⟨RoughForm.ofFunction I H, (isSmoothForm_ofFunction_iff.mpr hH).mem_smoothBundleForms⟩
  have hφ : (fun y ↦ φ.val y 0) = H := funext fun y ↦ RoughForm.ofFunction_apply H y 0
  exact mlieDerivForm_volumeForm_eq_zero_of_mem_symplecticVectorFields hσ
    (mem_symplecticVectorFields_of_isHamiltonianVectorField (φ := φ) (hφ.symm ▸ hX)) k

/-- Constant-scale conformal volume divergence: for closed $\sigma$ and smooth conformal symplectic
$X$ of scale $c$, $\mathcal{L}_X \mathrm{vol}_{\sigma, n} = (n c)\,\mathrm{vol}_{\sigma, n}$. -/
theorem IsConformalSymplecticVectorField.mlieDerivForm_volumeForm {σ : SmoothTwoForm I M}
    (hσ : σ.IsClosed) {c : ℝ} {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hX : σ.IsConformalSymplecticVectorField c X) (n : ℕ) :
    mlieDerivForm X (σ.volumeForm n).val = ((n : ℝ) * c) • (σ.volumeForm n).val :=
  funext <| mlieDerivForm_volumeForm_apply_of_mlieDerivForm_eq_smul hσ (g := fun _ ↦ c)
    (fun y ↦ congrFun (isConformalSymplecticVectorField_iff.1 hX) y) n

/-- On a nonempty manifold modeled on $E$ of dimension $2n$ ($n \neq 0$) with closed nondegenerate
$\sigma$, a smooth conformal symplectic field $X$ of scale $c$ satisfies
$\mathcal{L}_X \mathrm{vol}_{\sigma, n} = 0 \iff c = 0$. -/
theorem IsConformalSymplecticVectorField.mlieDerivForm_volumeForm_eq_zero_iff
    [FiniteDimensional ℝ E] [Nonempty M] {σ : SmoothTwoForm I M} (hσ : σ.IsClosed)
    (hnd : σ.IsNondegenerate) {n : ℕ} (hn : finrank ℝ E = 2 * n) (hn₀ : n ≠ 0) {c : ℝ}
    {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} (hX : σ.IsConformalSymplecticVectorField c X) :
    mlieDerivForm X (σ.volumeForm n).val = 0 ↔ c = 0 := by
  rw [hX.mlieDerivForm_volumeForm hσ n]
  refine ⟨fun h0 ↦ ?_, fun hc ↦ by rw [hc, mul_zero, zero_smul]⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  exact (mul_eq_zero.1 ((smul_eq_zero.1 (congrFun h0 x)).resolve_right
    (hnd.volumeForm_apply_ne_zero hn x))).resolve_left (Nat.cast_ne_zero.mpr hn₀)
end VolumePullbackAndDivergence
end SmoothTwoForm

/-! ### Cotangent witnesses for conformal and symplectic volume dynamics -/

section CotangentWitnesses
local notation "W₀" => ℝ × StrongDual ℝ ℝ

/-- The radial Liouville vector field $Z(q, p) = (0, p)$ on $V \times V'$, bundled as a smooth
section of the tangent bundle. -/
def smoothCotangentLiouvilleField {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Cₛ^∞⟮𝓘(ℝ, V × StrongDual ℝ V); V × StrongDual ℝ V,
      TangentSpace 𝓘(ℝ, V × StrongDual ℝ V) (M := V × StrongDual ℝ V)⟯ where
  toFun := cotangentLiouvilleField
  contMDiff_toFun := (contMDiff_vectorSpace_iff_contDiff (V := cotangentLiouvilleField (V := V))).2
    (cotangentLiouvilleField (V := V)).contDiff

/-- Pointwise evaluation of `smoothCotangentLiouvilleField` at $(q, p) \in V \times V'$. -/
@[simp, grind =]
theorem smoothCotangentLiouvilleField_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : V × StrongDual ℝ V) : smoothCotangentLiouvilleField x = (0, x.2) := by
  change cotangentLiouvilleField x = (0, x.2); exact cotangentLiouvilleField_apply x

private theorem constSmooth_strongDualCotangentSymplecticForm_eq_extDeriv {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    (strongDualCotangentSymplecticForm (V := V)).constSmooth.val =
      extDeriv (-cotangentLiouvilleForm) := by
  funext x; apply ContinuousAlternatingMap.ext; intro v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  let u0 : V × StrongDual ℝ V := NormedSpace.fromTangentSpace x (v 0)
  let u1 : V × StrongDual ℝ V := NormedSpace.fromTangentSpace x (v 1)
  have h1 : (strongDualCotangentSymplecticForm (V := V)).constSmooth.val x v =
      strongDualCotangentSymplecticForm u0 u1 := by
    rw [hv, ← SmoothBundleForm.eval₂_apply, SymplecticForm.fromTangentSpace_constSmooth_apply]
  have hsmul := extDeriv_smul (x := x) (-1 : ℝ) (cotangentLiouvilleForm (V := V))
  rw [neg_one_smul, neg_one_smul] at hsmul
  have hneg : extDeriv (-cotangentLiouvilleForm) x ![u0, u1] =
      strongDualCotangentSymplecticForm u0 u1 := by
    rw [hsmul, neg_apply, neg_extDeriv_cotangentLiouvilleForm_apply]; rfl
  exact h1.trans (hneg.symm.trans (congrArg (extDeriv (-cotangentLiouvilleForm) x) hv.symm))

private theorem isLiouvilleVectorField_smoothCotangentLiouvilleField :
    IsLiouvilleVectorField (strongDualCotangentSymplecticForm (V := ℝ)).constSmooth.val
      (smoothCotangentLiouvilleField (V := ℝ)) := by
  change IsLiouvilleVectorField (strongDualCotangentSymplecticForm (V := ℝ)).constSmooth.val
    cotangentLiouvilleField
  rw [constSmooth_strongDualCotangentSymplecticForm_eq_extDeriv]
  exact isLiouvilleVectorField_cotangentLiouvilleField

/-- On $\mathbb{R} \times \mathrm{StrongDual}\,\mathbb{R}\,\mathbb{R}$, the radial Liouville field
is a smooth Liouville vector field with nonzero volume Lie derivative. -/
theorem exists_smooth_isLiouvilleVectorField_mlieDerivForm_volumeForm_ne_zero :
    ∃ Z : Cₛ^∞⟮𝓘(ℝ, W₀); W₀, TangentSpace 𝓘(ℝ, W₀) (M := W₀)⟯,
      IsLiouvilleVectorField (strongDualCotangentSymplecticForm (V := ℝ)).constSmooth.val Z ∧
        mlieDerivForm Z
          ((strongDualCotangentSymplecticForm (V := ℝ)).constSmooth.volumeForm 1).val ≠ 0 := by
  refine ⟨smoothCotangentLiouvilleField, isLiouvilleVectorField_smoothCotangentLiouvilleField, ?_⟩
  have hfin : finrank ℝ W₀ = 2 * 1 := by
    rw [((LinearEquiv.refl ℝ ℝ).prodCongr (LinearMap.toContinuousLinearMap.symm.trans
      (LinearMap.ringLmapEquivSelf ℝ ℝ ℝ))).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hconf := SmoothTwoForm.isConformalSymplecticVectorField_one_iff.2
    isLiouvilleVectorField_smoothCotangentLiouvilleField
  rw [Ne, hconf.mlieDerivForm_volumeForm_eq_zero_iff (SymplecticForm.isClosed_constSmooth _)
    (SymplecticForm.isNondegenerate_constSmooth _) hfin one_ne_zero]; exact one_ne_zero

/-- On $\mathbb{R} \times \mathrm{StrongDual}\,\mathbb{R}\,\mathbb{R}$, there exists a nonzero
smooth symplectic vector field whose volume Lie derivative vanishes. -/
theorem exists_smooth_symplecticVectorField_ne_zero_mlieDerivForm_volumeForm_eq_zero :
    ∃ X : Cₛ^∞⟮𝓘(ℝ, W₀); W₀, TangentSpace 𝓘(ℝ, W₀) (M := W₀)⟯,
      X ≠ 0 ∧
        X ∈ (strongDualCotangentSymplecticForm (V := ℝ)).constSmooth.symplecticVectorFields ∧
        mlieDerivForm X
          ((strongDualCotangentSymplecticForm (V := ℝ)).constSmooth.volumeForm 1).val = 0 := by
  let X : Cₛ^∞⟮𝓘(ℝ, W₀); W₀, TangentSpace 𝓘(ℝ, W₀) (M := W₀)⟯ :=
    { toFun := fun _ ↦ ((1 : ℝ), (0 : StrongDual ℝ ℝ))
      contMDiff_toFun := (contMDiff_vectorSpace_iff_contDiff
        (V := fun _ : W₀ ↦ ((1 : ℝ), (0 : StrongDual ℝ ℝ)))).2 contDiff_const }
  have hXmem :
      X ∈ (strongDualCotangentSymplecticForm (V := ℝ)).constSmooth.symplecticVectorFields := by
    let hH_clm : W₀ →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ))
    let φ : SmoothForm 𝓘(ℝ, W₀) W₀ ℝ 0 := ⟨RoughForm.ofFunction 𝓘(ℝ, W₀) hH_clm,
      (isSmoothForm_ofFunction_iff.mpr hH_clm.contMDiff).mem_smoothBundleForms⟩
    refine SmoothTwoForm.mem_symplecticVectorFields_of_isHamiltonianVectorField (φ := φ)
      (SmoothTwoForm.isHamiltonianVectorField_iff.2 fun x v ↦ ?_)
    have hφ : (fun y ↦ φ.val y 0) = hH_clm := funext fun y ↦ RoughForm.ofFunction_apply _ y 0
    let w : W₀ := NormedSpace.fromTangentSpace x v
    rw [hφ, TauCeti.mvfderiv_eq_fderiv_apply, hH_clm.fderiv,
      SymplecticForm.fromTangentSpace_constSmooth_apply]
    change strongDualCotangentSymplecticForm ((1 : ℝ), (0 : StrongDual ℝ ℝ)) w = w.2 1
    rw [strongDualCotangentSymplecticForm_apply]; simp
  refine ⟨X, fun h0 ↦ one_ne_zero (congrArg (fun s : Cₛ^∞⟮𝓘(ℝ, W₀); W₀,
    TangentSpace 𝓘(ℝ, W₀) (M := W₀)⟯ ↦ (s 0).1) h0), hXmem,
    SmoothTwoForm.mlieDerivForm_volumeForm_eq_zero_of_mem_symplecticVectorFields
      (SymplecticForm.isClosed_constSmooth _) hXmem 1⟩

/-- Non-vacuity witness for `IsConformalSymplecticVectorField` at scale $1$ on the cotangent plane:
the radial Liouville field satisfies it, whereas $0$ does not. -/
theorem exists_isConformalSymplecticVectorField_and_exists_not :
    (∃ Z : (x : W₀) → TangentSpace 𝓘(ℝ, W₀) x,
      (strongDualCotangentSymplecticForm (V := ℝ)).constSmooth.IsConformalSymplecticVectorField
        1 Z) ∧
    (∃ X : (x : W₀) → TangentSpace 𝓘(ℝ, W₀) x,
      ¬ (strongDualCotangentSymplecticForm (V := ℝ)).constSmooth.IsConformalSymplecticVectorField
        1 X) :=
  ⟨⟨smoothCotangentLiouvilleField (V := ℝ),
      SmoothTwoForm.isConformalSymplecticVectorField_one_iff.2
        isLiouvilleVectorField_smoothCotangentLiouvilleField⟩,
    ⟨0, fun h1 ↦ one_ne_zero (h1.eq_of_isNondegenerate
      (SymplecticForm.isNondegenerate_constSmooth _)
      (SmoothTwoForm.isConformalSymplecticVectorField_zero_vectorField _))⟩⟩
end CotangentWitnesses

/-! ### Poincaré recurrence on compact symplectic manifolds -/

namespace SmoothTwoForm
section FiniteLiouvilleMeasure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {n : ℕ} [Fact (finrank ℝ E = 2 * n)]

/-- On a compact smooth $2n$-manifold, $\mu_{\sigma, n}$ is a finite Borel measure. -/
theorem isFiniteMeasure_liouvilleMeasure (σ : SmoothTwoForm I M) :
    IsFiniteMeasure (σ.liouvilleMeasure n) := inferInstance
end FiniteLiouvilleMeasure
end SmoothTwoForm
end TauCeti

namespace Homeomorph
open TauCeti
section CompactRecurrence
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {n : ℕ} [Fact (finrank ℝ E = 2 * n)]

/-- On a compact $2n$-manifold, any differentiable homeomorphism $\Phi$ preserving $\sigma$ is
conservative with respect to $\mu_{\sigma, n}$. -/
theorem conservative_liouvilleMeasure {σ : SmoothTwoForm I M} (Φ : M ≃ₜ M)
    (hΦ : MDifferentiable I I Φ) (h : mpullback I I Φ σ.val = σ.val) :
    Conservative Φ (σ.liouvilleMeasure n) :=
  (Φ.measurePreserving_liouvilleMeasure (n := n) hΦ h).conservative

/-- **Measurable Poincaré recurrence** (ae form): for differentiable $\Phi$ preserving $\sigma$ on a
compact manifold and measurable $S \subseteq M$, $\mu_{\sigma, n}$-ae $x \in S$ visits $S$
infinitely often under iterates of $\Phi$. -/
theorem ae_mem_imp_frequently_iterate_mem_liouvilleMeasure {σ : SmoothTwoForm I M} (Φ : M ≃ₜ M)
    (hΦ : MDifferentiable I I Φ) (h : mpullback I I Φ σ.val = σ.val) {S : Set M}
    (hS : MeasurableSet S) :
    ∀ᵐ x ∂(σ.liouvilleMeasure n), x ∈ S → ∃ᶠ m in atTop, Φ^[m] x ∈ S :=
  (Φ.conservative_liouvilleMeasure (n := n) hΦ h).ae_mem_imp_frequently_image_mem
    hS.nullMeasurableSet

/-- **Measurable Poincaré recurrence** (existential form): for differentiable $\Phi$ preserving
$\sigma$ on a compact manifold and measurable $S \subseteq M$ with $\mu_{\sigma, n}(S) \neq 0$,
there exist $x \in S$ and $m \ge 1$ with $\Phi^{[m]}(x) \in S$. -/
theorem exists_mem_iterate_mem_of_liouvilleMeasure_ne_zero {σ : SmoothTwoForm I M} (Φ : M ≃ₜ M)
    (hΦ : MDifferentiable I I Φ) (h : mpullback I I Φ σ.val = σ.val) {S : Set M}
    (hS : MeasurableSet S) (hS₀ : σ.liouvilleMeasure n S ≠ 0) :
    ∃ x ∈ S, ∃ m ≥ 1, Φ^[m] x ∈ S := by
  obtain ⟨x, hxS, m, hm0, hmx⟩ :=
    (Φ.conservative_liouvilleMeasure (n := n) hΦ h).exists_mem_iterate_mem
      hS.nullMeasurableSet hS₀
  exact ⟨x, hxS, m, Nat.one_le_iff_ne_zero.mpr hm0, hmx⟩
end CompactRecurrence
end Homeomorph

namespace Diffeomorph
open TauCeti
section CompactSymplectomorphismRecurrence
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} [Fact (finrank ℝ E = 2 * n)]

/-- Any smooth self-diffeomorphism $\Phi$ of a Lindelöf manifold preserving $\sigma$ preserves
$\mu_{\sigma, n}$. -/
theorem measurePreserving_liouvilleMeasure [LindelofSpace M] {σ : SmoothTwoForm I M}
    (Φ : M ≃ₘ⟮I, I⟯ M) (h : SmoothForm.mpullback Φ Φ.contMDiff σ = σ) :
    MeasurePreserving Φ (σ.liouvilleMeasure n) (σ.liouvilleMeasure n) := by
  refine Φ.toHomeomorph.measurePreserving_liouvilleMeasure (Φ.mdifferentiable (by simp)) ?_
  have h' := congrArg Subtype.val h; rw [SmoothForm.coe_mpullback] at h'
  rwa [Diffeomorph.coe_toHomeomorph]

/-- On a compact $2n$-manifold, any smooth symplectomorphism $\Phi$ preserving $\sigma$ is
conservative with respect to $\mu_{\sigma, n}$. -/
theorem conservative_liouvilleMeasure [CompactSpace M] {σ : SmoothTwoForm I M}
    (Φ : M ≃ₘ⟮I, I⟯ M) (h : SmoothForm.mpullback Φ Φ.contMDiff σ = σ) :
    Conservative Φ (σ.liouvilleMeasure n) :=
  (Φ.measurePreserving_liouvilleMeasure (n := n) h).conservative
end CompactSymplectomorphismRecurrence
end Diffeomorph

namespace TauCeti.SmoothTwoForm
section OpenSetAndHamiltonianRecurrence
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- For fiberwise nondegenerate $\sigma$, every nonempty open $U \subseteq M$ satisfies
$\mu_{\sigma, n}(U) > 0$. -/
theorem IsNondegenerate.liouvilleMeasure_pos_of_isOpen {n : ℕ} [Fact (finrank ℝ E = 2 * n)]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {U : Set M} (hUo : IsOpen U)
    (hUne : U.Nonempty) : 0 < σ.liouvilleMeasure n U := by
  have : (σ.liouvilleMeasure n).IsOpenPosMeasure := hσ.isOpenPosMeasure_liouvilleMeasure
  exact hUo.measure_pos (σ.liouvilleMeasure n) hUne

/-- **Topological open-set Poincaré recurrence** (ae form): on a compact $2n$-manifold, for a
differentiable homeomorphism $\Phi$ preserving $\sigma$ and an open set $U \subseteq M$,
$\mu_{\sigma, n}$-ae $x \in U$ returns to $U$ infinitely often under iterates of $\Phi$. -/
theorem ae_mem_imp_frequently_iterate_mem_of_isOpen {n : ℕ}
    [Fact (finrank ℝ E = 2 * n)] (σ : SmoothTwoForm I M) (Φ : M ≃ₜ M)
    (hΦ : MDifferentiable I I Φ) (h : mpullback I I Φ σ.val = σ.val) {U : Set M} (hUo : IsOpen U) :
    ∀ᵐ x ∂(σ.liouvilleMeasure n), x ∈ U → ∃ᶠ m in atTop, Φ^[m] x ∈ U :=
  Φ.ae_mem_imp_frequently_iterate_mem_liouvilleMeasure hΦ h hUo.measurableSet

/-- **Topological open-set Poincaré recurrence** (existential form): for fiberwise nondegenerate
$\sigma$ on a compact manifold, differentiable $\Phi$ preserving $\sigma$, and nonempty open
$U \subseteq M$, there exist $x \in U$ and $m \ge 1$ such that $\Phi^{[m]}(x) \in U$. -/
theorem IsNondegenerate.exists_mem_iterate_mem_of_isOpen {n : ℕ} [Fact (finrank ℝ E = 2 * n)]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (Φ : M ≃ₜ M) (hΦ : MDifferentiable I I Φ)
    (h : mpullback I I Φ σ.val = σ.val) {U : Set M} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ x ∈ U, ∃ m ≥ 1, Φ^[m] x ∈ U :=
  Φ.exists_mem_iterate_mem_of_liouvilleMeasure_ne_zero (n := n) hΦ h hUo.measurableSet
    (hσ.liouvilleMeasure_pos_of_isOpen hUo hUne).ne'

/-- On a compact symplectic manifold, every time-$t$ global flow diffeomorphism of a complete
smooth Hamiltonian vector field is conservative with respect to $\mu_{\sigma, n}$. -/
theorem IsSymplectic.conservative_globalFlowDiffeomorph_liouvilleMeasure [T2Space M]
    [I.Boundaryless] {n : ℕ} [Fact (finrank ℝ E = 2 * n)] {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hc : IsCompleteVectorField (σ.hamiltonianVectorField f)) (t : ℝ) :
    Conservative
      (globalFlowDiffeomorph hc le_top
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField le_rfl (by simpa using hf)) t)
      (σ.liouvilleMeasure n) :=
  (hσ.measurePreserving_globalFlowDiffeomorph_liouvilleMeasure (n := n) hf hc t).conservative

/-- **Poincaré recurrence for complete Hamiltonian flows**: on a compact symplectic manifold, for
smooth $f$ with complete Hamiltonian field, $t \in \mathbb{R}$, and nonempty open $U \subseteq M$,
there exist $x \in U$ and $m \ge 1$ with $\varphi_{m t}(x) = (\varphi_t)^{[m]}(x) \in U$. -/
theorem IsSymplectic.exists_mem_globalFlowDiffeomorph_mul_mem_of_isOpen [T2Space M] [I.Boundaryless]
    {n : ℕ} [Fact (finrank ℝ E = 2 * n)] {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : IsCompleteVectorField (σ.hamiltonianVectorField f)) (t : ℝ)
    {U : Set M} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ x ∈ U, ∃ m : ℕ, 1 ≤ m ∧
      globalFlowDiffeomorph hc le_top
          (hσ.isNondegenerate.contMDiff_hamiltonianVectorField le_rfl (by simpa using hf))
          ((m : ℝ) * t) x ∈ U ∧
        (globalFlowDiffeomorph hc le_top
            (hσ.isNondegenerate.contMDiff_hamiltonianVectorField le_rfl (by simpa using hf))
            t)^[m] x =
          globalFlowDiffeomorph hc le_top
            (hσ.isNondegenerate.contMDiff_hamiltonianVectorField le_rfl (by simpa using hf))
            ((m : ℝ) * t) x := by
  let hv := hσ.isNondegenerate.contMDiff_hamiltonianVectorField (n := (⊤ : ℕ∞)) le_rfl
    (by simpa using hf)
  obtain ⟨x, hxU, m, hm0, hmx⟩ :=
    (hσ.conservative_globalFlowDiffeomorph_liouvilleMeasure (n := n) hf hc t).exists_mem_iterate_mem
      hUo.measurableSet.nullMeasurableSet
      (hσ.isNondegenerate.liouvilleMeasure_pos_of_isOpen (n := n) hUo hUne).ne'
  have hiter : ∀ k : ℕ, (globalFlowDiffeomorph hc le_top hv t)^[k] x =
      globalFlowDiffeomorph hc le_top hv ((k : ℝ) * t) x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, globalFlowDiffeomorph_apply,
        globalFlowDiffeomorph_apply, globalFlowDiffeomorph_apply, ← Flow.map_add]
      congr 1; push_cast; ring
  exact ⟨x, hxU, m, Nat.one_le_iff_ne_zero.mpr hm0, (hiter m) ▸ hmx, hiter m⟩
end OpenSetAndHamiltonianRecurrence
end TauCeti.SmoothTwoForm

end
