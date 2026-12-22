module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion

import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Levi-Civita Connection and Geodesic Acceleration for Ambient-Bilinear Metrics

Derives the Koszul formula, along-curve covariant derivative, and curve covariant acceleration for
any Riemannian metric on a $C^2$ manifold $M$ pulled back along a $C^2$ map $f : M \to F$ from a
smooth position-dependent symmetric bilinear form $B : F \to (F \toL[\mathbb{R}] F \toL[\mathbb{R}]
\mathbb{R})$.

## Main declarations

* `CovariantDerivative.IsLeviCivitaConnection.two_inner_apply_eq_ambientBilin`:
  Koszul pairing $2\langle \nabla_X Y, w \rangle$ expressed in terms of $B(f(x))$ and $B'_{f(x)}$.
* `CovariantDerivative.IsLeviCivitaConnection.two_inner_alongCurve_eq_ambientBilin`:
  Along-curve covariant derivative pairing $2\langle D_t V(t), w \rangle$.
* `CovariantDerivative.IsLeviCivitaConnection.two_inner_acceleration_eq_ambientBilin`:
  Covariant curve acceleration pairing $2\langle D_t \gamma'(t), w \rangle$.

## References

* Simon Mataigne, P.-A. Absil, Nina Miolane, *Bounds on geodesic distances on the Stiefel
  manifold for a family of Riemannian metrics*, arXiv:2408.07072 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Set VectorField
open scoped ContDiff Topology

noncomputable section

namespace CovariantDerivative.IsLeviCivitaConnection

open TauCeti.Manifold

section Helpers

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma hasDerivAt_ambientBilin_curve
    {g u v : ℝ → F} {t : ℝ} {g' u' v' : F}
    {B : F → F →L[ℝ] F →L[ℝ] ℝ} {B't : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ}
    (hB : HasFDerivAt B B't (g t)) (hg : HasDerivAt g g' t)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun r ↦ B (g r) (u r) (v r))
      (B't g' (u t) (v t) + B (g t) u' (v t) + B (g t) (u t) v') t :=
  (((hB.comp_hasDerivAt t hg).clm_apply hu).clm_apply hv).congr_deriv (by
    simp only [add_apply, Function.comp_apply])

private lemma ambientBilinDeriv_symm_of_symm
    {B : F → F →L[ℝ] F →L[ℝ] ℝ} {B'z : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ} {z : F}
    (hB : HasFDerivAt B B'z z) (hBsymm : ∀ y ξ η, B y ξ η = B y η ξ) (d ξ η : F) :
    B'z d ξ η = B'z d η ξ := by
  have hL (u v : F) :=
    (hB.clm_apply (hasFDerivAt_const u z)).clm_apply (hasFDerivAt_const v z)
  have hd := DFunLike.congr_fun
    (((funext fun y ↦ hBsymm y ξ η : (fun y ↦ B y ξ η) = fun y ↦ B y η ξ) ▸
      hL ξ η).unique (hL η ξ)) d
  simpa only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply, FunLike.coe_zero,
    Pi.zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply] using hd

end Helpers

section AmbientBilinear

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma mvfderiv_ambientBilin_apply {f u v : M → F} {x : M}
    {B : F → F →L[ℝ] F →L[ℝ] ℝ} {B'x : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ}
    (hB : HasFDerivAt B B'x (f x)) (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (hu : MDifferentiableAt I 𝓘(ℝ, F) u x) (hv : MDifferentiableAt I 𝓘(ℝ, F) v x)
    (ξ : TangentSpace I x) :
    mvfderiv I (fun y ↦ B (f y) (u y) (v y)) x ξ =
      B'x (mvfderiv I f x ξ) (u x) (v x) +
        B (f x) (mvfderiv I u x ξ) (v x) + B (f x) (u x) (mvfderiv I v x ξ) := by
  let g : M → F × (F × F) := fun y ↦ (f y, (u y, v y))
  have hg : HasMFDerivAt I 𝓘(ℝ, F × (F × F)) g x
      ((mvfderiv I f x).prod ((mvfderiv I u x).prod (mvfderiv I v x))) :=
    hf.hasMFDerivAt.prodMk (hu.hasMFDerivAt.prodMk hv.hasMFDerivAt)
  have hg' : mvfderiv I g x =
      (mvfderiv I f x).prod ((mvfderiv I u x).prod (mvfderiv I v x)) := by
    apply ContinuousLinearMap.ext; intro z
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply g x z, hg.mfderiv]; rfl
  let fst₁ := ContinuousLinearMap.fst ℝ F (F × F)
  let snd₁ := ContinuousLinearMap.snd ℝ F (F × F)
  let fst₂ := ContinuousLinearMap.fst ℝ F F
  let snd₂ := ContinuousLinearMap.snd ℝ F F
  have hB₃ := ((hB.comp (g x) fst₁.hasFDerivAt).clm_apply
    (fst₂.comp snd₁).hasFDerivAt).clm_apply (snd₂.comp snd₁).hasFDerivAt
  change mvfderiv I ((fun y : F × (F × F) ↦
    (((B ∘ ⇑fst₁) y) ((fst₂.comp snd₁) y)) ((snd₂.comp snd₁) y)) ∘ g) x ξ = _
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hB₃.differentiableAt
    hg.mdifferentiableAt, hB₃.fderiv, hg']
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Function.comp_apply, g, fst₁, snd₁, fst₂, snd₂]; ring

/-- **Ambient-bilinear Koszul formula.** For `C^2` `f : M → F` and symmetric `B` with derivative
`B'x` at `f x`, if `⟪v, w⟫ = B (f y) (df v) (df w)`, then
$2 \langle \nabla_X Y, w \rangle = 2 B(f(x))(D_X(df\,Y), df\,w) + B'_x(df\,X)(df\,Y, df\,w)
+ B'_x(df\,Y)(df\,w, df\,X) - B'_x(df\,w)(df\,X, df\,Y)$. -/
theorem two_inner_apply_eq_ambientBilin (hcov : cov.IsLeviCivitaConnection)
    {f : M → F} {x : M} {B : F → F →L[ℝ] F →L[ℝ] ℝ} {B'x : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (hB : HasFDerivAt B B'x (f x))
    (hBsymm : ∀ z ξ η, B z ξ η = B z η ξ)
    (hg : ∀ y (v w : TangentSpace I y),
      inner ℝ v w = B (f y) (mvfderiv I f y v) (mvfderiv I f y w))
    {X Y : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (w : TangentSpace I x) :
    2 * inner ℝ (cov Y x (X x)) w =
      2 * B (f x) (mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x (X x)) (mvfderiv I f x w) +
        B'x (mvfderiv I f x (X x)) (mvfderiv I f x (Y x)) (mvfderiv I f x w) +
        B'x (mvfderiv I f x (Y x)) (mvfderiv I f x w) (mvfderiv I f x (X x)) -
        B'x (mvfderiv I f x w) (mvfderiv I f x (X x)) (mvfderiv I f x (Y x)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have hn : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp [minSmoothness_of_isRCLikeNormedField]
  have hf1 : MDifferentiableAt I 𝓘(ℝ, F) f x :=
    (hf.of_le (by norm_num)).mdifferentiableAt one_ne_zero
  let Z : Π y : M, TangentSpace I y := FiberBundle.extend E w
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
  let D : (Π y : M, TangentSpace I y) → (Π y : M, TangentSpace I y) → F :=
    fun U V ↦ mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x (U x)
  have hdiff {U V W : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x)
      (hW : MDiffAt (T% W) x) :
      mvfderiv I (fun y ↦ inner ℝ (V y) (W y)) x (U x) =
        B'x (mvfderiv I f x (U x)) (mvfderiv I f x (V x)) (mvfderiv I f x (W x)) +
          B (f x) (D U V) (mvfderiv I f x (W x)) + B (f x) (mvfderiv I f x (V x)) (D U W) := by
    rw [show (fun y ↦ inner ℝ (V y) (W y)) =
      fun y ↦ B (f y) (mvfderiv I f y (V y)) (mvfderiv I f y (W y)) from funext fun y ↦ hg y _ _]
    exact mvfderiv_ambientBilin_apply hB hf1
      (TauCeti.mdifferentiableAt_mvfderiv_apply hf le_rfl hV)
      (TauCeti.mdifferentiableAt_mvfderiv_apply hf le_rfl hW) (U x)
  have hbracket {U V W : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x)
      (hV : MDiffAt (T% V) x) :
      inner ℝ (mlieBracket I U V x) (W x) =
        B (f x) (D U V) (mvfderiv I f x (W x)) - B (f x) (D V U) (mvfderiv I f x (W x)) := by
    rw [hg, mvfderiv_mlieBracket hf hn hU hV, map_sub, FunLike.coe_sub, Pi.sub_apply]
  have hk := hcov.two_inner_eq_koszul hX hY hZ
  rw [TauCeti.Manifold.koszul_apply, hdiff hY hZ, hdiff hZ hX, hdiff hX hY,
    hbracket hX hY, hbracket hX hZ, hbracket hY hZ] at hk
  have hw : Z x = w := by simp [Z]
  simp only [hw] at hk
  linarith [hBsymm (f x) (mvfderiv I f x (Y x)) (D X Z),
    hBsymm (f x) (D Y Z) (mvfderiv I f x (X x)), hBsymm (f x) (mvfderiv I f x w) (D Y X),
    hBsymm (f x) (D Z X) (mvfderiv I f x (Y x)), hBsymm (f x) (mvfderiv I f x (X x)) (D Z Y)]

/-- **Along-curve Levi-Civita derivative for an ambient-bilinear Riemannian metric.** -/
theorem two_inner_alongCurve_eq_ambientBilin (hcov : cov.IsLeviCivitaConnection)
    {f : M → F} {γ : ℝ → M} {V : ∀ r, TangentSpace I (γ r)} {t : ℝ} {a : F}
    {B : F → F →L[ℝ] F →L[ℝ] ℝ} {B't : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f (γ t)) (hB : HasFDerivAt B B't (f (γ t)))
    (hBsymm : ∀ z ξ η, B z ξ η = B z η ξ)
    (hg : ∀ x (v w : TangentSpace I x),
      inner ℝ v w = B (f x) (mvfderiv I f x v) (mvfderiv I f x w))
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t)
    (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t)
    (ha : HasDerivAt (fun r ↦ mvfderiv I f (γ r) (V r)) a t) (w : TangentSpace I (γ t)) :
    2 * inner ℝ (alongCurve cov γ V t) w =
      2 * B (f (γ t)) a (mvfderiv I f (γ t) w) +
        B't (mvfderiv I f (γ t) (curveVelocity I γ t))
          (mvfderiv I f (γ t) (V t)) (mvfderiv I f (γ t) w) +
        B't (mvfderiv I f (γ t) (V t))
          (mvfderiv I f (γ t) (curveVelocity I γ t)) (mvfderiv I f (γ t) w) -
        B't (mvfderiv I f (γ t) w)
          (mvfderiv I f (γ t) (curveVelocity I γ t)) (mvfderiv I f (γ t) (V t)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let Z := FiberBundle.extend E w; have hZ : MDiffAt (T% Z) (γ t) := mdifferentiableAt_extend I E w
  have hZcoord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ Z (γ r)) (γ t)) t :=
    differentiableAt_sectionCoord γ _ (hZ.comp t hγ)
      (mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hfγ : HasDerivAt (f ∘ γ) (mvfderiv I f (γ t) (curveVelocity I γ t)) t :=
    hasDerivAt_comp_curve ((hf.of_le (by norm_num)).mdifferentiableAt one_ne_zero)
      (hasMFDerivAt_curveVelocity hγ)
  have hZγ : HasDerivAt (fun r ↦ mvfderiv I f (γ r) (Z (γ r)))
      (mvfderiv I (fun y ↦ mvfderiv I f y (Z y)) (γ t) (curveVelocity I γ t)) t :=
    hasDerivAt_comp_curve (TauCeti.mdifferentiableAt_mvfderiv_apply hf (by simp) hZ)
      (hasMFDerivAt_curveVelocity hγ)
  have hderiv := (hcov.isMetricCompatible.hasDerivAt_inner_alongCurve hγ hV hZcoord).unique
    ((funext fun r ↦ hg (γ r) (V r) (Z (γ r)) : (fun r ↦ inner ℝ (V r) (Z (γ r))) =
      fun r ↦ B (f (γ r)) (mvfderiv I f (γ r) (V r)) (mvfderiv I f (γ r) (Z (γ r)))) ▸
      hasDerivAt_ambientBilin_curve hB hfγ ha hZγ)
  let X := FiberBundle.extend E (curveVelocity I γ t)
  have hX : MDiffAt (T% X) (γ t) := mdifferentiableAt_extend I E _
  have hXv : X (γ t) = curveVelocity I γ t := by simp [X]
  have hw : Z (γ t) = w := by simp [Z]
  have hkoszul := hcov.two_inner_apply_eq_ambientBilin hf hB hBsymm hg hX hZ (V t)
  rw [alongCurve_pullback cov γ _ (hasMFDerivAt_curveVelocity hγ) hZ] at hderiv
  simp only [hw, Function.comp_apply] at hderiv
  rw [hXv, hw, real_inner_comm (V t) (cov Z (γ t) (curveVelocity I γ t))] at hkoszul
  linarith [hBsymm (f (γ t))
      (mvfderiv I (fun y ↦ mvfderiv I f y (Z y)) (γ t) (curveVelocity I γ t))
      (mvfderiv I f (γ t) (V t)),
    ambientBilinDeriv_symm_of_symm hB hBsymm (mvfderiv I f (γ t) (curveVelocity I γ t))
      (mvfderiv I f (γ t) w) (mvfderiv I f (γ t) (V t)),
    ambientBilinDeriv_symm_of_symm hB hBsymm (mvfderiv I f (γ t) w)
      (mvfderiv I f (γ t) (V t)) (mvfderiv I f (γ t) (curveVelocity I γ t))]

/-- **Covariant curve-acceleration formula for an ambient-bilinear Riemannian metric**:
$2 \langle D_t \gamma'(t), w \rangle = 2 B(f(\gamma(t)))(\gamma_F''(t), df\,w)
+ 2 B'_t(\gamma_F'(t))(\gamma_F'(t), df\,w) - B'_t(df\,w)(\gamma_F'(t), \gamma_F'(t))$. -/
theorem two_inner_acceleration_eq_ambientBilin (hcov : cov.IsLeviCivitaConnection)
    {f : M → F} {γ : ℝ → M} {t : ℝ} {v' a' : F}
    {B : F → F →L[ℝ] F →L[ℝ] ℝ} {B't : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f (γ t)) (hB : HasFDerivAt B B't (f (γ t)))
    (hBsymm : ∀ z ξ η, B z ξ η = B z η ξ)
    (hg : ∀ x (v w : TangentSpace I x),
      inner ℝ v w = B (f x) (mvfderiv I f x v) (mvfderiv I f x w))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ)
    (hv' : mvfderiv I f (γ t) (curveVelocity I γ t) = v')
    (ha' : HasDerivAt (fun r ↦ mvfderiv I f (γ r) (curveVelocity I γ r)) a' t)
    (w : TangentSpace I (γ t)) :
    2 * inner ℝ (acceleration cov γ t) w =
      2 * B (f (γ t)) a' (mvfderiv I f (γ t) w) +
        2 * B't v' v' (mvfderiv I f (γ t) w) -
        B't (mvfderiv I f (γ t) w) v' v' := by
  have hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ t)) t :=
    differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) γ
      hγ.contMDiffOn isOpen_univ (mem_univ t)
  rw [acceleration_def, hcov.two_inner_alongCurve_eq_ambientBilin hf hB hBsymm hg
    ((hγ.of_le (by norm_num)).mdifferentiable one_ne_zero t) hV ha' w, hv']; ring

end AmbientBilinear
end CovariantDerivative.IsLeviCivitaConnection

end
