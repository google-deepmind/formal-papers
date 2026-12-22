module

public import PaperLib.Geometry.Lorentzian.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting

/-!
# Null Tetrads, Sachs Optical Tensors, and Newman--Penrose Spin Coefficients

Affinely parameterized null geodesic congruences, real and complex null tetrads, Sachs optical
expansion/twist/shear tensors, local smooth null tetrad completion, screen-independent shear-free
congruences, and Newman--Penrose spin coefficients $\rho, \sigma$ on 4D Lorentzian manifolds.

## Main declarations
* `Lorentzian.mvfderiv_g_eq`, `Lorentzian.leviCivita_torsionFree`,
  `Lorentzian.g_leviCivita_self_eq_zero_of_const`, `Lorentzian.g_mlieBracket_null_eq_zero`.
* `Lorentzian.IsNullGeodesicField`, `Lorentzian.IsNullTetrad`, `Lorentzian.tetrad_expand`,
  `Lorentzian.rotatedS`, `Lorentzian.rotatedAlpha`, `Lorentzian.nullExpansionScalar`,
  `Lorentzian.nullTwistTensor`, `Lorentzian.nullShearTensor`, `Lorentzian.IsShearFree`,
  `Lorentzian.isShearFree_iff_tetrad_eq`, `Lorentzian.restrictSection`,
  `Lorentzian.exists_nullTetrad_near_of_isNullGeodesicField`, `Lorentzian.isShearFree_of_same_null`,
  `Lorentzian.IsShearFreeNullCongruence`, `Lorentzian.isShearFreeNullCongruence_iff_forall`,
  `Lorentzian.npRho`, `Lorentzian.npSigma`, `Lorentzian.npSigma_eq_zero_iff_isShearFree`.

## References

* Govind Menon, Rakshak Adhikari, *Further Results on Null and Force-free Electromagnetic
  Fields*, arXiv:2603.14046 (2026) (source licensed under CC BY 4.0).
-/

public section
open Bundle Filter Module Set TopologicalSpace TauCeti TauCeti.Manifold VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology
noncomputable section
namespace Lorentzian
local notation "TVec(" I ", " E ", " M ")" => Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯
private theorem tetrad_linearIndependent {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (s l α n : V) (hss : B s s = 1) (hαα : B α α = 1)
    (hnl : B n l = -1) (hln : B l n = -1) (hll : B l l = 0) (hnn : B n n = 0) (hsl : B s l = 0)
    (hls : B l s = 0) (hsα : B s α = 0) (hαs : B α s = 0) (hsn : B s n = 0) (hns : B n s = 0)
    (hlα : B l α = 0) (hαl : B α l = 0) (hαn : B α n = 0) (hnα : B n α = 0) :
    LinearIndependent ℝ ![s, l, α, n] := by
  have hed : ∀ j i : Fin 4, B (![s, -n, α, -l] j) (![s, l, α, n] i) = if j = i then 1 else 0 :=
    fun j i ↦ by fin_cases j <;> fin_cases i <;>
      simp [hss, hαα, hnl, hln, hll, hnn, hsl, hls, hsα, hαs, hsn, hns, hlα, hαl, hαn, hnα]
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have h0 : B (![s, -n, α, -l] i) (∑ j : Fin 4, c j • ![s, l, α, n] j) = 0 := by rw [hc, map_zero]
  simpa [map_sum, map_smul, hed] using h0
section MetricFreeAndAlgebraic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Pointwise rotated spacelike vector $\hat s = \cos\Theta\, s + \sin\Theta\, \alpha$. -/
def rotatedSFun (s α : TVec(I, E, M)) (Θ : M → ℝ) (x : M) : TangentSpace I x :=
  Real.cos (Θ x) • s x + Real.sin (Θ x) • α x

@[simp, grind =] theorem rotatedSFun_apply (s α : TVec(I, E, M)) (Θ : M → ℝ) (x : M) :
    rotatedSFun s α Θ x = Real.cos (Θ x) • s x + Real.sin (Θ x) • α x := by rfl

/-- Pointwise rotated spacelike vector $\hat\alpha = -\sin\Theta\, s + \cos\Theta\, \alpha$. -/
def rotatedAlphaFun (s α : TVec(I, E, M)) (Θ : M → ℝ) (x : M) : TangentSpace I x :=
  (-Real.sin (Θ x)) • s x + Real.cos (Θ x) • α x

@[simp, grind =] theorem rotatedAlphaFun_apply (s α : TVec(I, E, M)) (Θ : M → ℝ) (x : M) :
    rotatedAlphaFun s α Θ x = (-Real.sin (Θ x)) • s x + Real.cos (Θ x) • α x := by rfl

/-- Smooth rotated spacelike vector field $\hat s = \cos\Theta\, s + \sin\Theta\, \alpha$. -/
def rotatedS (s α : TVec(I, E, M)) (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Θ) : TVec(I, E, M) :=
  ⟨rotatedSFun s α Θ, (ContMDiff.smul_section ((Real.contDiff_cos (n := ∞)).contMDiff.comp hΘ)
    s.contMDiff).add_section
    (ContMDiff.smul_section ((Real.contDiff_sin (n := ∞)).contMDiff.comp hΘ) α.contMDiff)⟩

@[simp, grind =] theorem rotatedS_apply (s α : TVec(I, E, M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Θ) (x : M) :
    rotatedS s α Θ hΘ x = Real.cos (Θ x) • s x + Real.sin (Θ x) • α x := by rfl

/-- Smooth rotated spacelike vector field $\hat\alpha = -\sin\Theta\, s + \cos\Theta\, \alpha$. -/
def rotatedAlpha (s α : TVec(I, E, M)) (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Θ) : TVec(I, E, M) :=
  ⟨rotatedAlphaFun s α Θ, (ContMDiff.smul_section
    ((Real.contDiff_sin (n := ∞)).contMDiff.comp hΘ).neg s.contMDiff).add_section
    (ContMDiff.smul_section ((Real.contDiff_cos (n := ∞)).contMDiff.comp hΘ) α.contMDiff)⟩

@[simp, grind =] theorem rotatedAlpha_apply (s α : TVec(I, E, M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Θ) (x : M) :
    rotatedAlpha s α Θ hΘ x = (-Real.sin (Θ x)) • s x + Real.cos (Θ x) • α x := by rfl

private theorem contMDiffAt_symm_tangentSpaceOpenEquiv {U : Opens M} {x₀ : U}
    (w : Π y : U, TangentSpace I (y : M))
    (hw : ContMDiffAt I I.tangent ∞ (fun y : U ↦ TotalSpace.mk' E (y : M) (w y)) x₀) :
    ContMDiffAt I I.tangent ∞
      (T% (fun y : U ↦ (tangentSpaceOpenEquiv (I := I) y).symm (w y))) x₀ := by
  rw [contMDiffAt_section_iff]; let eU := trivializationAt E (TangentSpace I : U → Type _) x₀
  let eM := trivializationAt E (TangentSpace I : M → Type _) (x₀ : M)
  have hev : (fun y : U ↦ (eU ⟨y, (tangentSpaceOpenEquiv (I := I) y).symm (w y)⟩).2) =ᶠ[𝓝 x₀]
      fun y : U ↦ (eM ⟨y.val, w y⟩).2 := by
    filter_upwards [eU.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x₀),
      continuousAt_subtypeVal.eventually (eM.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (x₀ : M))),
      eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x₀] with y hyU hyM hsymm
    set z : E := (eM ⟨y.val, w y⟩).2; have hmem :
        (⟨y.val, w y⟩ : TangentBundle I M) ∈ eM.source := hyM
    have hMz : eM.symmL ℝ y.val z = w y := by
      have happ : eM ⟨y.val, eM.symmL ℝ y.val z⟩ = eM ⟨y.val, w y⟩ := by
        rw [eM.symmL_apply hyM, eM.apply_mk_symm hyM]; exact Prod.ext (eM.coe_fst hmem).symm rfl
      exact (eM.continuousLinearEquivAt ℝ y.val hyM).injective (congrArg Prod.snd happ)
    have hUz : (tangentSpaceOpenEquiv (I := I) y).symm (w y) = eU.symmL ℝ y z :=
      (tangentSpaceOpenEquiv (I := I) y).injective (by
        rw [ContinuousLinearEquiv.apply_symm_apply, hsymm z, hMz])
    rw [hUz, eU.symmL_apply hyU, eU.apply_mk_symm hyU]
  exact ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_totalSpace_iff.mp hw).2 hev

private theorem contMDiffAt_g_apply {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] (gN : ContMDiffNondegenerateMetric (I := I) (M := N))
    {A B : Π y : N, TangentSpace I y} {y₀ : N}
    (hA : ContMDiffAt I I.tangent ∞ (T% A) y₀) (hB : ContMDiffAt I I.tangent ∞ (T% B) y₀) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y : N ↦ gN y (A y) (B y)) y₀ :=
  (contMDiffAt_totalSpace_iff.mp
    (ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : N ↦ ℝ) (gN.contMDiff y₀) hA hB)).2

/-- Restriction of a smooth tangent vector field on $M$ to an open submanifold $U$. -/
def restrictSection (U : Opens M) (X : TVec(I, E, M)) : TVec(I, E, U) :=
  ⟨fun x ↦ (tangentSpaceOpenEquiv (I := I) x).symm (X x.val), fun x₀ ↦
    contMDiffAt_symm_tangentSpaceOpenEquiv (fun y ↦ X y.val)
      ((X.contMDiff (x₀ : M)).comp x₀ contMDiff_subtypeVal.contMDiffAt)⟩

/-- Evaluation of `tangentSpaceOpenEquiv` on `restrictSection U X x`. -/
theorem tangentSpaceOpenEquiv_restrictSection (U : Opens M) (X : TVec(I, E, M)) (x : U) :
    tangentSpaceOpenEquiv (I := I) x (restrictSection U X x) = X x.val := by
  exact (tangentSpaceOpenEquiv (I := I) x).apply_symm_apply (X x.val)

@[simp, grind =] theorem restrictSection_apply (U : Opens M) (X : TVec(I, E, M)) (x : U) :
    restrictSection U X x = X x.val := by
  exact (tangentSpaceOpenEquiv_apply x (restrictSection U X x)).symm.trans
    (tangentSpaceOpenEquiv_restrictSection U X x)

/-- Pointwise identification of `restrictSection U X` with `VectorField.mpullback`. -/
theorem restrictSection_eq_mpullback (U : Opens M) (X : TVec(I, E, M)) (x : U) :
    restrictSection U X x = VectorField.mpullback I I Subtype.val X x := by
  rw [VectorField.mpullback_apply, mfderiv_subtype_val, ContinuousLinearMap.inverse_equiv]; rfl

/-- Compatibility of the Lie bracket of smooth tangent vector fields with `restrictSection`. -/
theorem mlieBracket_restrictSection [CompleteSpace E] (U : Opens M) (X Y : TVec(I, E, M)) (x : U) :
    tangentSpaceOpenEquiv (I := I) x
        (VectorField.mlieBracket I (restrictSection U X) (restrictSection U Y) x) =
      VectorField.mlieBracket I X Y x.val := by
  let _ : IsManifold I (minSmoothness ℝ 2) U := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hXeq : (restrictSection U X : Π y : U, TangentSpace I y) =
      VectorField.mpullback I I Subtype.val X := funext (restrictSection_eq_mpullback U X)
  have hYeq : (restrictSection U Y : Π y : U, TangentSpace I y) =
      VectorField.mpullback I I Subtype.val Y := funext (restrictSection_eq_mpullback U Y)
  have hmb := VectorField.mpullback_mlieBracket (I := I) (I' := I) (n := (∞ : ℕ∞ω))
    (f := (Subtype.val : U → M)) ((X.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
    ((Y.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
    contMDiff_subtypeVal.contMDiffAt (show minSmoothness ℝ 2 ≤ ∞ from by simp) (x₀ := x)
  rw [← hXeq, ← hYeq] at hmb; refine (congrArg (tangentSpaceOpenEquiv (I := I) x) hmb.symm).trans ?_
  rw [VectorField.mpullback_apply, mfderiv_subtype_val, ContinuousLinearMap.inverse_equiv]
  exact (tangentSpaceOpenEquiv (I := I) x).apply_symm_apply _

/-- Complex screen polarization vector $m = \frac{1}{\sqrt{2}}(s + i\alpha)$. -/
def npPolarizationM (s α : TVec(I, E, M)) (x : M) : TangentSpace I x × TangentSpace I x :=
  ((1 / Real.sqrt 2) • s x, (1 / Real.sqrt 2) • α x)

@[simp, grind =] theorem npPolarizationM_apply (s α : TVec(I, E, M)) (x : M) :
    npPolarizationM s α x = ((1 / Real.sqrt 2) • s x, (1 / Real.sqrt 2) • α x) := by rfl

/-- Conjugate complex screen polarization vector $\bar m = \frac{1}{\sqrt{2}}(s - i\alpha)$. -/
def npPolarizationMBar (s α : TVec(I, E, M)) (x : M) : TangentSpace I x × TangentSpace I x :=
  ((1 / Real.sqrt 2) • s x, (-(1 / Real.sqrt 2)) • α x)

@[simp, grind =] theorem npPolarizationMBar_apply (s α : TVec(I, E, M)) (x : M) :
    npPolarizationMBar s α x = ((1 / Real.sqrt 2) • s x, (-(1 / Real.sqrt 2)) • α x) := by rfl
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
/-- Smooth null tetrad $(s, l, \alpha, n)$ in signature $(-, +, +, +)$ with $g(n, l) = -1$. -/
def IsNullTetrad (s l α n : TVec(I, E, M)) : Prop :=
  ∀ x : M, g x (s x) (s x) = 1 ∧ g x (α x) (α x) = 1 ∧ g x (n x) (l x) = -1 ∧
    g x (l x) (l x) = 0 ∧ g x (n x) (n x) = 0 ∧ g x (s x) (l x) = 0 ∧
    g x (s x) (α x) = 0 ∧ g x (s x) (n x) = 0 ∧ g x (l x) (α x) = 0 ∧ g x (α x) (n x) = 0

@[simp, grind =] theorem isNullTetrad_iff (s l α n : TVec(I, E, M)) :
    IsNullTetrad g s l α n ↔ ∀ x : M, g x (s x) (s x) = 1 ∧ g x (α x) (α x) = 1 ∧
      g x (n x) (l x) = -1 ∧ g x (l x) (l x) = 0 ∧ g x (n x) (n x) = 0 ∧ g x (s x) (l x) = 0 ∧
      g x (s x) (α x) = 0 ∧ g x (s x) (n x) = 0 ∧ g x (l x) (α x) = 0 ∧ g x (α x) (n x) = 0 := by
  rfl

/-- Expansion $w = g(w, s) s - g(w, n) l + g(w, \alpha) \alpha - g(w, l) n$ in a 4D null tetrad. -/
theorem tetrad_expand (h4 : Module.finrank ℝ E = 4) {s l α n : TVec(I, E, M)}
    (htet : IsNullTetrad g s l α n) (x : M) (w : TangentSpace I x) :
    w = g x w (s x) • s x - g x w (n x) • l x + g x w (α x) • α x - g x w (l x) • n x := by
  obtain ⟨hss, hαα, hnl, hll, hnn, hsl, hsα, hsn, hlα, hαn⟩ := htet x
  have hln := (g.apply_comm x (l x) (n x)).trans hnl
  have hls := (g.apply_comm x (l x) (s x)).trans hsl
  have hαs := (g.apply_comm x (α x) (s x)).trans hsα
  have hns := (g.apply_comm x (n x) (s x)).trans hsn
  have hαl := (g.apply_comm x (α x) (l x)).trans hlα
  have hnα := (g.apply_comm x (n x) (α x)).trans hαn
  let b := basisOfLinearIndependentOfCardEqFinrank (tetrad_linearIndependent (g x).toBilinForm
    (s x) (l x) (α x) (n x) hss hαα hnl hln hll hnn hsl hls hsα hαs hsn hns hlα hαl hαn hnα)
    (by rw [TauCeti.finrank_tangentSpace, h4]; simp)
  have hw : w = b.repr w 0 • s x + b.repr w 1 • l x + b.repr w 2 • α x + b.repr w 3 • n x := by
    simpa [b, Fin.sum_univ_four, add_assoc] using (b.sum_repr w).symm
  rw [hw]; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    hss, hsl, hsα, hsn, hls, hll, hlα, hln, hαs, hαl, hαα, hαn, hns, hnl, hnα, hnn]; module

/-- At every point $x \in M$, the four vectors $(s_x, l_x, \alpha_x, n_x)$ of a smooth null
tetrad are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_of_isNullTetrad {s l α n : TVec(I, E, M)}
    (htet : IsNullTetrad g s l α n) (x : M) :
    LinearIndependent ℝ ![s x, l x, α x, n x] := by
  obtain ⟨hss, hαα, hnl, hll, hnn, hsl, hsα, hsn, hlα, hαn⟩ := htet x
  exact tetrad_linearIndependent (g x).toBilinForm (s x) (l x) (α x) (n x)
    hss hαα hnl ((g.apply_comm x (l x) (n x)).trans hnl) hll hnn
    hsl ((g.apply_comm x (l x) (s x)).trans hsl)
    hsα ((g.apply_comm x (α x) (s x)).trans hsα)
    hsn ((g.apply_comm x (n x) (s x)).trans hsn)
    hlα ((g.apply_comm x (α x) (l x)).trans hlα)
    hαn ((g.apply_comm x (n x) (α x)).trans hαn)

/-- In any smooth null tetrad $(s, l, \alpha, n)$, $(l_x, s_x)$ is linearly independent. -/
theorem linearIndependent_l_s_of_isNullTetrad {s l α n : TVec(I, E, M)}
    (htet : IsNullTetrad g s l α n) (x : M) : LinearIndependent ℝ ![l x, s x] := by
  obtain ⟨hss, _, hnl, _, _, hsl, _, hsn, _, _⟩ := htet x
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  have hn0 : g x (n x) (∑ j : Fin 2, c j • ![l x, s x] j) = 0 := by rw [hc, map_zero]
  have hs0 : g x (s x) (∑ j : Fin 2, c j • ![l x, s x] j) = 0 := by rw [hc, map_zero]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
    smul_eq_mul, hnl, (g.apply_comm x (n x) (s x)).trans hsn, hsl, hss, mul_neg, mul_one,
    mul_zero, add_zero, zero_add] at hn0 hs0
  exact Fin.forall_fin_two.mpr ⟨neg_eq_zero.mp hn0, hs0⟩

/-- Pointwise orthogonal screen rotation $(c^2 + s_n^2 = 1)$ preserves all null-tetrad pairings. -/
theorem isNullTetradAt_orthoRotation {x : M} (s l α n : TangentSpace I x)
    (htet : g x s s = 1 ∧ g x α α = 1 ∧ g x n l = -1 ∧ g x l l = 0 ∧ g x n n = 0 ∧
      g x s l = 0 ∧ g x s α = 0 ∧ g x s n = 0 ∧ g x l α = 0 ∧ g x α n = 0)
    {c sn : ℝ} (hcs : c ^ 2 + sn ^ 2 = 1) :
    let sh := c • s + sn • α; let ah := (-sn) • s + c • α
    g x sh sh = 1 ∧ g x ah ah = 1 ∧ g x n l = -1 ∧ g x l l = 0 ∧ g x n n = 0 ∧
      g x sh l = 0 ∧ g x sh ah = 0 ∧ g x sh n = 0 ∧ g x l ah = 0 ∧ g x ah n = 0 := by
  obtain ⟨hss, hαα, hnl, hll, hnn, hsl, hsα, hsn, hlα, hαn⟩ := htet
  have hls := (g.apply_comm x l s).trans hsl; have hαs := (g.apply_comm x α s).trans hsα
  have hαl := (g.apply_comm x α l).trans hlα
  refine ⟨?_, ?_, hnl, hll, hnn, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hss, hαα, hsl, hls, hsα, hαs, hsn, hlα, hαl, hαn] <;>
    (first | linear_combination hcs | linear_combination -hcs | ring)

/-- Rotating $(s, \alpha)$ by a smooth angle $\Theta$ preserves `IsNullTetrad`. -/
theorem isNullTetrad_rotatedFrame {s l α n : TVec(I, E, M)} (htet : IsNullTetrad g s l α n)
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Θ) :
    IsNullTetrad g (rotatedS s α Θ hΘ) l (rotatedAlpha s α Θ hΘ) n := fun x ↦
  isNullTetradAt_orthoRotation g (s x) (l x) (α x) (n x) (htet x) (Real.cos_sq_add_sin_sq (Θ x))

/-- Restricting a smooth null tetrad to an open subset $U$ yields a smooth null tetrad on $U$. -/
theorem isNullTetrad_restrict (U : Opens M) {s l α n : TVec(I, E, M)}
    (htet : IsNullTetrad g s l α n) :
    IsNullTetrad (g.restrictOpenTangentSpace U)
      (restrictSection U s) (restrictSection U l) (restrictSection U α) (restrictSection U n) := by
  intro x; simp only [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    tangentSpaceOpenEquiv_restrictSection]; exact htet x.val

/-- Transverse screen projector $h(u) = g(s, u) s + g(\alpha, u) \alpha$. -/
def transverseProj (s α : TVec(I, E, M)) (x : M) (u : TangentSpace I x) : TangentSpace I x :=
  g x (s x) u • s x + g x (α x) u • α x

@[simp, grind =] theorem transverseProj_apply (s α : TVec(I, E, M)) (x : M) (u : TangentSpace I x) :
    transverseProj g s α x u = g x (s x) u • s x + g x (α x) u • α x := by rfl

/-- Transverse screen metric $h(u, v) = g(s, u) g(s, v) + g(\alpha, u) g(\alpha, v)$. -/
def transverseMetric (s α : TVec(I, E, M)) (x : M) (u v : TangentSpace I x) : ℝ :=
  g x (s x) u * g x (s x) v + g x (α x) u * g x (α x) v

@[simp, grind =] theorem transverseMetric_apply (s α : TVec(I, E, M)) (x : M)
    (u v : TangentSpace I x) :
    transverseMetric g s α x u v = g x (s x) u * g x (s x) v + g x (α x) u * g x (α x) v := by rfl

/-- Complexified metric pairing $g_{\mathbb{C}}(u_1 + i u_2, v_1 + i v_2)$ at $x$. -/
def complexMetricPair (x : M) (u v : TangentSpace I x × TangentSpace I x) : ℂ :=
  ⟨g x u.1 v.1 - g x u.2 v.2, g x u.1 v.2 + g x u.2 v.1⟩

@[simp, grind =] theorem complexMetricPair_apply (x : M)
    (u v : TangentSpace I x × TangentSpace I x) :
    complexMetricPair g x u v = ⟨g x u.1 v.1 - g x u.2 v.2, g x u.1 v.2 + g x u.2 v.1⟩ := by rfl
end MetricFreeAndAlgebraic
section LeviCivitaAndOptical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
/-- Directional derivative of $y \mapsto g_y(Y_y, Z_y)$ via the Levi-Civita connection. -/
theorem mvfderiv_g_eq (Y Z : TVec(I, E, M)) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ g y (Y y) (Z y)) x v =
      g x (g.leviCivitaConnection Y x v) (Z x) + g x (Y x) (g.leviCivitaConnection Z x v) :=
  (g.isLeviCivitaConnection_leviCivitaConnection).isMetricCompatible.mvfderiv_eq
    ((Y.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
    ((Z.contMDiff.mdifferentiable (by simp)).mdifferentiableAt) v

/-- Torsion-free identity $\nabla_X Y - \nabla_Y X = [X, Y]$ for `g.leviCivitaConnection`. -/
theorem leviCivita_torsionFree (X Y : TVec(I, E, M)) (x : M) :
    g.leviCivitaConnection Y x (X x) - g.leviCivitaConnection X x (Y x) = mlieBracket I X Y x :=
  (CovariantDerivative.isTorsionFree_iff _).mp
    ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr
      (g.isLeviCivitaConnection_leviCivitaConnection).torsion)
    ((X.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
    ((Y.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)

/-- If $g(U, U)$ is constant on $M$, then $g(\nabla_v U, U) = 0$ for every tangent vector $v$. -/
theorem g_leviCivita_self_eq_zero_of_const (U : TVec(I, E, M)) {c : ℝ}
    (hUU : ∀ x, g x (U x) (U x) = c) (x : M) (v : TangentSpace I x) :
    g x (g.leviCivitaConnection U x v) (U x) = 0 := by
  have hder : mvfderiv I (fun y ↦ g y (U y) (U y)) x v = 0 := by
    rw [show (fun y ↦ g y (U y) (U y)) = fun _ ↦ c from funext hUU, mvfderiv_const]; simp
  linarith [mvfderiv_g_eq g U U x v, g.apply_comm x (U x) (g.leviCivitaConnection U x v)]

/-- If $g(U, V) = 0$ everywhere on $M$, then $g(\nabla_w U, V) + g(U, \nabla_w V) = 0$. -/
theorem g_leviCivita_add_symm_eq_zero_of_ortho (U V : TVec(I, E, M))
    (hUV : ∀ x, g x (U x) (V x) = 0) (x : M) (w : TangentSpace I x) :
    g x (g.leviCivitaConnection U x w) (V x) + g x (U x) (g.leviCivitaConnection V x w) = 0 := by
  have hder : mvfderiv I (fun y ↦ g y (U y) (V y)) x w = 0 := by
    rw [show (fun y ↦ g y (U y) (V y)) = fun _ ↦ (0 : ℝ) from funext hUV, mvfderiv_const]; simp
  rwa [mvfderiv_g_eq g U V x w] at hder

/-- If $l$ is null and geodesic ($\nabla_l l = 0$) and $g(l, u) = 0$, then $g([l, u], l) = 0$. -/
theorem g_mlieBracket_null_eq_zero (l u : TVec(I, E, M)) (hll : ∀ x, g x (l x) (l x) = 0)
    (hgeod : ∀ x, g.leviCivitaConnection l x (l x) = 0) (hlu : ∀ x, g x (l x) (u x) = 0) (x : M) :
    g x (mlieBracket I l u x) (l x) = 0 := by
  have hs := g_leviCivita_add_symm_eq_zero_of_ortho g u l
    (fun y ↦ (g.apply_comm y (u y) (l y)).trans (hlu y)) x (l x)
  rw [hgeod x, map_zero, add_zero] at hs; rw [← leviCivita_torsionFree g l u x, map_sub, sub_apply,
    hs, g_leviCivita_self_eq_zero_of_const g l hll x (u x), sub_zero]

/-- Smoothness of $x \mapsto g_x((\nabla_X Y)_x, Z_x)$ for smooth tangent vector fields. -/
theorem contMDiff_g_leviCivita_pair (Y X Z : TVec(I, E, M)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ g x (g.leviCivitaConnection Y x (X x)) (Z x)) := by
  let _ := (g.isLeviCivitaConnection_leviCivitaConnection).contMDiffCovariantDerivative le_rfl
  have hcov := CovariantDerivative.contMDiff_apply g.leviCivitaConnection X.contMDiff Y.contMDiff
  exact fun x ↦ contMDiffAt_g_apply g (hcov x) (Z.contMDiff x)

/-- An affinely parameterized smooth null geodesic vector field $l$ on $(M, g)$. -/
def IsNullGeodesicField (l : TVec(I, E, M)) : Prop :=
  ∀ x : M, g x (l x) (l x) = 0 ∧ l x ≠ 0 ∧ g.leviCivitaConnection l x (l x) = 0

@[simp, grind =] theorem isNullGeodesicField_iff (l : TVec(I, E, M)) :
    IsNullGeodesicField g l ↔
      ∀ x : M, g x (l x) (l x) = 0 ∧ l x ≠ 0 ∧ g.leviCivitaConnection l x (l x) = 0 := by rfl

/-- Diagonal covariant derivative identity for $u = c_1 s + c_2 \alpha$. -/
theorem cov_diag_linear_comb (l s α : TVec(I, E, M)) (x : M) (c₁ c₂ : ℝ) :
    g x (g.leviCivitaConnection l x (c₁ • s x + c₂ • α x)) (c₁ • s x + c₂ • α x) =
      c₁ ^ 2 * g x (g.leviCivitaConnection l x (s x)) (s x) +
        c₂ ^ 2 * g x (g.leviCivitaConnection l x (α x)) (α x) +
        c₁ * c₂ * (g x (g.leviCivitaConnection l x (s x)) (α x) +
          g x (g.leviCivitaConnection l x (α x)) (s x)) := by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring

/-- Difference of diagonal covariant derivatives under a spatial screen rotation by $\theta$. -/
theorem rotated_cov_diag_diff_eq (l s α : TVec(I, E, M)) (x : M) (θ : ℝ) :
    g x (g.leviCivitaConnection l x (Real.cos θ • s x + Real.sin θ • α x))
        (Real.cos θ • s x + Real.sin θ • α x) -
      g x (g.leviCivitaConnection l x ((-Real.sin θ) • s x + Real.cos θ • α x))
        ((-Real.sin θ) • s x + Real.cos θ • α x) =
      Real.cos (2 * θ) * (g x (g.leviCivitaConnection l x (s x)) (s x) -
        g x (g.leviCivitaConnection l x (α x)) (α x)) +
      Real.sin (2 * θ) * (g x (g.leviCivitaConnection l x (s x)) (α x) +
        g x (g.leviCivitaConnection l x (α x)) (s x)) := by
  rw [cov_diag_linear_comb g l s α x (Real.cos θ) (Real.sin θ),
    cov_diag_linear_comb g l s α x (-Real.sin θ) (Real.cos θ),
    Real.cos_two_mul', Real.sin_two_mul]; ring

/-- Sachs expansion scalar $\theta = \frac{1}{2}(g(\nabla_s l, s) + g(\nabla_\alpha l, \alpha))$. -/
def nullExpansionScalar (l s α : TVec(I, E, M)) (x : M) : ℝ :=
  (1 / 2 : ℝ) *
    (g x (g.leviCivitaConnection l x (s x)) (s x) + g x (g.leviCivitaConnection l x (α x)) (α x))

theorem nullExpansionScalar_def (l s α : TVec(I, E, M)) :
    nullExpansionScalar g l s α = fun x ↦ (1 / 2 : ℝ) *
      (g x (g.leviCivitaConnection l x (s x)) (s x) +
        g x (g.leviCivitaConnection l x (α x)) (α x)) := by rfl

@[simp, grind =] theorem nullExpansionScalar_apply (l s α : TVec(I, E, M)) (x : M) :
    nullExpansionScalar g l s α x = (1 / 2 : ℝ) *
      (g x (g.leviCivitaConnection l x (s x)) (s x) +
        g x (g.leviCivitaConnection l x (α x)) (α x)) := by rfl

/-- Projected optical deformation tensor $B(u, v) = g(\nabla_{h(u)} l, h(v))$. -/
def opticalDecompTensor (l s α : TVec(I, E, M)) (x : M) (u v : TangentSpace I x) : ℝ :=
  g x (g.leviCivitaConnection l x (transverseProj g s α x u)) (transverseProj g s α x v)

theorem opticalDecompTensor_def (l s α : TVec(I, E, M)) (x : M) (u v : TangentSpace I x) :
    opticalDecompTensor g l s α x u v =
      g x (g.leviCivitaConnection l x (transverseProj g s α x u))
        (transverseProj g s α x v) := by rfl

/-- Expansion of the projected optical deformation tensor in the screen basis $(s, \alpha)$. -/
theorem opticalDecompTensor_eq (l s α : TVec(I, E, M)) (x : M) (u v : TangentSpace I x) :
    opticalDecompTensor g l s α x u v =
      g x (s x) u * g x (s x) v * g x (g.leviCivitaConnection l x (s x)) (s x) +
        g x (s x) u * g x (α x) v * g x (g.leviCivitaConnection l x (s x)) (α x) +
        g x (α x) u * g x (s x) v * g x (g.leviCivitaConnection l x (α x)) (s x) +
        g x (α x) u * g x (α x) v * g x (g.leviCivitaConnection l x (α x)) (α x) := by
  simp only [opticalDecompTensor, transverseProj_apply, map_add, map_smul,
    add_apply, smul_apply, smul_eq_mul]; ring

/-- Sachs null twist (vorticity) tensor $\omega(u, v) = \frac{1}{2}(B(v, u) - B(u, v))$. -/
def nullTwistTensor (l s α : TVec(I, E, M)) (x : M) (u v : TangentSpace I x) : ℝ :=
  (1 / 2 : ℝ) * (opticalDecompTensor g l s α x v u - opticalDecompTensor g l s α x u v)

theorem nullTwistTensor_def (l s α : TVec(I, E, M)) (x : M) (u v : TangentSpace I x) :
    nullTwistTensor g l s α x u v = (1 / 2 : ℝ) *
      (opticalDecompTensor g l s α x v u - opticalDecompTensor g l s α x u v) := by rfl

/-- Screen expansion of twice the null twist tensor in $(s, \alpha)$. -/
theorem nullTwistTensor_eq_tetrad (l s α : TVec(I, E, M)) (x : M) (u v : TangentSpace I x) :
    2 * nullTwistTensor g l s α x u v =
      (g x (g.leviCivitaConnection l x (α x)) (s x) -
        g x (g.leviCivitaConnection l x (s x)) (α x)) *
        (g x (s x) u * g x (α x) v - g x (α x) u * g x (s x) v) := by
  rw [nullTwistTensor, opticalDecompTensor_eq, opticalDecompTensor_eq]; ring

/-- Sachs null shear tensor $\sigma(u, v) = \frac{1}{2}(B(u, v) + B(v, u)) - \theta h(u, v)$. -/
def nullShearTensor (l s α : TVec(I, E, M)) (x : M) (u v : TangentSpace I x) : ℝ :=
  (1 / 2 : ℝ) * (opticalDecompTensor g l s α x u v + opticalDecompTensor g l s α x v u) -
    nullExpansionScalar g l s α x * transverseMetric g s α x u v

theorem nullShearTensor_def (l s α : TVec(I, E, M)) (x : M) (u v : TangentSpace I x) :
    nullShearTensor g l s α x u v =
      (1 / 2 : ℝ) * (opticalDecompTensor g l s α x u v + opticalDecompTensor g l s α x v u) -
        nullExpansionScalar g l s α x * transverseMetric g s α x u v := by rfl

/-- Screen expansion of twice the null shear tensor in $(s, \alpha)$. -/
theorem nullShearTensor_eq_tetrad (l s α : TVec(I, E, M)) (x : M) (u v : TangentSpace I x) :
    2 * nullShearTensor g l s α x u v =
      (g x (g.leviCivitaConnection l x (s x)) (s x) -
        g x (g.leviCivitaConnection l x (α x)) (α x)) *
        (g x (s x) u * g x (s x) v - g x (α x) u * g x (α x) v) +
      (g x (g.leviCivitaConnection l x (α x)) (s x) +
        g x (g.leviCivitaConnection l x (s x)) (α x)) *
        (g x (s x) u * g x (α x) v + g x (α x) u * g x (s x) v) := by
  rw [nullShearTensor, opticalDecompTensor_eq g l s α x u v, opticalDecompTensor_eq g l s α x v u,
    nullExpansionScalar_apply, transverseMetric_apply]; ring

/-- Vanishing of the Sachs null shear tensor with respect to $(s, \alpha)$. -/
def IsShearFree (l s α : TVec(I, E, M)) : Prop :=
  ∀ x (u v : TangentSpace I x), nullShearTensor g l s α x u v = 0

@[simp, grind =] theorem isShearFree_iff (l s α : TVec(I, E, M)) :
    IsShearFree g l s α ↔ ∀ x (u v : TangentSpace I x), nullShearTensor g l s α x u v = 0 := by rfl

/-- In a null tetrad $(s, l, \alpha, n)$, zero shear is equivalent to $g(\nabla_s l, s) =
g(\nabla_\alpha l, \alpha)$ and $g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s) = 0$. -/
theorem isShearFree_iff_tetrad_eq {s l α n : TVec(I, E, M)} (htet : IsNullTetrad g s l α n) :
    IsShearFree g l s α ↔
      (∀ x : M, g x (g.leviCivitaConnection l x (s x)) (s x) =
        g x (g.leviCivitaConnection l x (α x)) (α x)) ∧
      (∀ x : M, g x (g.leviCivitaConnection l x (s x)) (α x) +
        g x (g.leviCivitaConnection l x (α x)) (s x) = 0) := by
  rw [isShearFree_iff, ← forall_and]; refine ⟨fun h x ↦ ?_, fun h x u v ↦ ?_⟩
  · obtain ⟨hss, hαα, _, _, _, _, hsα, _, _, _⟩ := htet x
    have h1 := nullShearTensor_eq_tetrad g l s α x (s x) (s x)
    have h2 := nullShearTensor_eq_tetrad g l s α x (s x) (α x)
    simp only [h x, mul_zero, hss, hαα, hsα, (g.apply_comm x (α x) (s x)).trans hsα] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · have hexp := nullShearTensor_eq_tetrad g l s α x u v
    rw [(h x).1, sub_self, zero_mul, zero_add, add_comm, (h x).2, zero_mul] at hexp; linarith

private theorem g_restrict_leviCivita_eq_ambient (Q : Opens M) (Y : TVec(I, E, M))
    (X Z : Π z : Q, TangentSpace I z) (z : Q) :
    (g.restrictOpenTangentSpace Q) z
        ((g.restrictOpenTangentSpace Q).leviCivitaConnection (restrictSection Q Y) z (X z))
        (Z z) =
      g z.val (g.leviCivitaConnection Y z.val (tangentSpaceOpenEquiv (I := I) z (X z)))
        (tangentSpaceOpenEquiv (I := I) z (Z z)) := by
  have hYeq : (restrictSection Q Y : Π y : Q, TangentSpace I y) =
      VectorField.mpullback I I Subtype.val Y := funext (restrictSection_eq_mpullback Q Y)
  rw [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply, hYeq,
    ContMDiffNondegenerateMetric.IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback
      g (U := Q) (g.restrictOpenTangentSpace Q).isLeviCivitaConnection_leviCivitaConnection
      g.isLeviCivitaConnection_leviCivitaConnection
      ((Y.contMDiff.mdifferentiable (by simp)).mdifferentiableAt) (X z)]

/-- Compatibility of the restricted metric and its Levi-Civita connection with `restrictSection`. -/
theorem g_restrictOpenTangentSpace_leviCivita (U : Opens M) (Y X Z : TVec(I, E, M)) (x : U) :
    (g.restrictOpenTangentSpace U) x
        ((g.restrictOpenTangentSpace U).leviCivitaConnection
          (restrictSection U Y) x (restrictSection U X x)) (restrictSection U Z x) =
      g x.val (g.leviCivitaConnection Y x.val (X x.val)) (Z x.val) := by
  rw [g_restrict_leviCivita_eq_ambient, tangentSpaceOpenEquiv_restrictSection,
    tangentSpaceOpenEquiv_restrictSection]

/-- Restricting a null geodesic vector field $l$ to $U$ yields a null geodesic field on $U$. -/
theorem isNullGeodesicField_restrict (U : Opens M) {l : TVec(I, E, M)}
    (hgeod : IsNullGeodesicField g l) :
    IsNullGeodesicField (g.restrictOpenTangentSpace U) (restrictSection U l) := by
  intro x; obtain ⟨hll, hlnz, hnab⟩ := hgeod x.val
  refine ⟨?_, fun h0 ↦ hlnz (by rw [← tangentSpaceOpenEquiv_restrictSection U l x, h0, map_zero]),
    (tangentSpaceOpenEquiv (I := I) x).injective ?_⟩
  · rw [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
      tangentSpaceOpenEquiv_restrictSection, hll]
  · have hleq := funext (restrictSection_eq_mpullback U l)
    rw [hleq,
      ContMDiffNondegenerateMetric.IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback
        g (U := U) (g.restrictOpenTangentSpace U).isLeviCivitaConnection_leviCivitaConnection
        g.isLeviCivitaConnection_leviCivitaConnection
        ((l.contMDiff.mdifferentiable (by simp)).mdifferentiableAt) _,
      ← hleq, tangentSpaceOpenEquiv_restrictSection, hnab, map_zero]

/-- Restricting a shear-free null tetrad to an open subset $U$ preserves `IsShearFree`. -/
theorem isShearFree_restrict (U : Opens M) {s l α n : TVec(I, E, M)}
    (htet : IsNullTetrad g s l α n) (hshear : IsShearFree g l s α) :
    IsShearFree (g.restrictOpenTangentSpace U)
      (restrictSection U l) (restrictSection U s) (restrictSection U α) := by
  rw [isShearFree_iff_tetrad_eq _ (isNullTetrad_restrict g U htet)]
  obtain ⟨h1, h2⟩ := (isShearFree_iff_tetrad_eq g htet).mp hshear
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    rw [g_restrictOpenTangentSpace_leviCivita, g_restrictOpenTangentSpace_leviCivita]
  exacts [h1 x.val, h2 x.val]

/-- Any affinely parameterized null geodesic vector field $l$ on a 4D Lorentzian manifold $(M, g)$
of signature $(3, 1)$ locally extends around every $x_0 \in M$ to a smooth null tetrad. -/
theorem exists_nullTetrad_near_of_isNullGeodesicField
    (hg : IsLorentzianMetric 3 g) (h4 : Module.finrank ℝ E = 4) (l : TVec(I, E, M))
    (hgeod : IsNullGeodesicField g l) (x₀ : M) :
    ∃ (U : Opens M) (_ : x₀ ∈ U) (s α n : TVec(I, E, U)),
      IsNullTetrad (g.restrictOpenTangentSpace U) s (restrictSection U l) α n := by
  have h4x₀ : Module.finrank ℝ (TangentSpace I x₀) = 4 := by rw [TauCeti.finrank_tangentSpace, h4]
  have hll := fun y ↦ (hgeod y).1; obtain ⟨w₀, hw₀_ne⟩ : ∃ w₀, g x₀ w₀ (l x₀) ≠ 0 := by
    by_contra h; push Not at h; exact (hgeod x₀).2.1 ((g.nondegenerate x₀).2 (l x₀) h)
  let c₀ := -(g x₀ w₀ (l x₀))⁻¹; let n₀ := c₀ • w₀ + ((1 / 2 : ℝ) * c₀ ^ 2 * g x₀ w₀ w₀) • l x₀
  have hn₀l : g x₀ n₀ (l x₀) = -1 := by
    simp only [n₀, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hll x₀, mul_zero,
      add_zero, c₀]; field_simp [hw₀_ne]
  have hn₀n : g x₀ n₀ n₀ = 0 := by
    simp only [n₀, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hll x₀,
      g.apply_comm x₀ (l x₀) w₀]
    have hc0 : c₀ * g x₀ w₀ (l x₀) = -1 := by dsimp only [c₀]; field_simp [hw₀_ne]
    linear_combination ((1 / 2 : ℝ) * c₀ ^ 2 * g x₀ w₀ w₀ * 2) * hc0
  have hT₀ : g x₀ (l x₀ + n₀) (l x₀ + n₀) < 0 := by
    simp only [map_add, add_apply, hll x₀, hn₀n, g.apply_comm x₀ (l x₀) n₀, hn₀l]; norm_num
  let φ : TangentSpace I x₀ →ₗ[ℝ] ℝ × ℝ :=
    ⟨⟨fun v ↦ (g x₀ (l x₀) v, g x₀ n₀ v), fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
  have hker_dim : 2 ≤ Module.finrank ℝ (LinearMap.ker φ) := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    have : Module.finrank ℝ (LinearMap.range φ) ≤ 2 := by simpa using Submodule.finrank_le φ.range
    omega
  have hker_eq : ∀ {u}, u ∈ LinearMap.ker φ → g x₀ u (l x₀) = 0 ∧ g x₀ u n₀ = 0 := fun {u} hu ↦
    ⟨(g.apply_comm x₀ u (l x₀)).trans ((congrArg Prod.fst (LinearMap.mem_ker.mp hu)).trans
      Prod.fst_zero), (g.apply_comm x₀ u n₀).trans
      ((congrArg Prod.snd (LinearMap.mem_ker.mp hu)).trans Prod.snd_zero)⟩
  have hker_perp : ∀ u ∈ LinearMap.ker φ, g x₀ (l x₀ + n₀) u = 0 := fun u hu ↦ by
    rw [map_add, add_apply, (g.apply_comm x₀ (l x₀) u).trans (hker_eq hu).1,
      (g.apply_comm x₀ n₀ u).trans (hker_eq hu).2, add_zero]
  obtain ⟨⟨u₁, hu₁_ker⟩, hu₁ne⟩ := (Module.finrank_pos_iff_exists_ne_zero).mp
    (by omega : 0 < Module.finrank ℝ (LinearMap.ker φ))
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hu₁ne (Subtype.ext h0)
  have hu₁_pos : 0 < g x₀ u₁ u₁ := hg.pos_of_ortho_timelike hT₀ (hker_perp u₁ hu₁_ker) hu₁_ne
  obtain ⟨u₂, hu₂_ker, hu₂_not⟩ : ∃ u₂ ∈ LinearMap.ker φ, u₂ ∉ Submodule.span ℝ {u₁} := by
    by_contra hsub; push Not at hsub
    have h1 : Module.finrank ℝ (Submodule.span ℝ {u₁}) = 1 := finrank_span_singleton hu₁_ne
    have h2 := Submodule.finrank_mono (hsub : LinearMap.ker φ ≤ Submodule.span ℝ {u₁}); omega
  let v₂ : TangentSpace I x₀ := u₂ - (g x₀ u₂ u₁ / g x₀ u₁ u₁) • u₁
  have hv₂_ker : v₂ ∈ φ.ker := φ.ker.sub_mem hu₂_ker (φ.ker.smul_mem _ hu₁_ker)
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ hu₂_not
    ((sub_eq_zero.mp h0) ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  have hv₂_pos : 0 < g x₀ v₂ v₂ := hg.pos_of_ortho_timelike hT₀ (hker_perp v₂ hv₂_ker) hv₂_ne
  have hv₂_u₁ : g x₀ v₂ u₁ = 0 := by simp only [v₂, map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul, div_mul_cancel₀ _ hu₁_pos.ne', sub_self]
  let bE : Module.Basis (Fin 4) ℝ E := (Module.finBasis ℝ E).reindex (finCongr h4)
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hx₀e : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x₀
  have hlf := e.isLocalFrameOn_localFrame_baseSet I ∞ bE; let bx₀ := hlf.toBasisAt hx₀e
  let extVec (v : TangentSpace I x₀) (y : M) := ∑ i : Fin 4, bx₀.repr v i • e.localFrame bE i y
  have hext_at : ∀ v, extVec v x₀ = v := fun v ↦ by
    simpa only [extVec, ← hlf.toBasisAt_coe hx₀e] using bx₀.sum_repr v
  have hext_sm : ∀ v {y}, y ∈ e.baseSet → ContMDiffAt I I.tangent ∞ (T% (extVec v)) y :=
    fun v {y} hy ↦ by
      have hf := fun i ↦ contMDiffAt_const (c := bx₀.repr v i).smul_section
        (hlf.contMDiffAt e.open_baseSet hy i)
      have heq : extVec v = fun z ↦ (bx₀.repr v 0 • e.localFrame bE 0 z +
          bx₀.repr v 1 • e.localFrame bE 1 z) + (bx₀.repr v 2 • e.localFrame bE 2 z +
          bx₀.repr v 3 • e.localFrame bE 3 z) := by
        funext z; simp [extVec, Fin.sum_univ_four, add_assoc]
      exact heq ▸ ((hf 0).add_section (hf 1)).add_section ((hf 2).add_section (hf 3))
  let W := extVec w₀; let S₀ := extVec u₁; let A₀ := extVec v₂
  let f₁ : M → ℝ := fun y ↦ g y (W y) (l y); let cFun : M → ℝ := fun y ↦ -(f₁ y)⁻¹
  let N_raw (y : M) := cFun y • W y + ((1 / 2 : ℝ) * (cFun y) ^ 2 * g y (W y) (W y)) • l y
  let sProj : (Π y : M, TangentSpace I y) → Π y : M, TangentSpace I y := fun Z y ↦
    Z y + g y (Z y) (N_raw y) • l y + g y (Z y) (l y) • N_raw y
  let normSec (X : Π y : M, TangentSpace I y) (y : M) := (Real.sqrt (g y (X y) (X y)))⁻¹ • X y
  let P₁ := sProj S₀; let B_raw := sProj A₀; let s_raw := normSec P₁
  let P₂ (y : M) := B_raw y + (-1 : ℝ) • (g y (B_raw y) (s_raw y) • s_raw y)
  let α_raw := normSec P₂; let f₂ (y : M) := g y (P₁ y) (P₁ y); let f₃ (y : M) := g y (P₂ y) (P₂ y)
  have hf₁_sm {y} (hy : y ∈ e.baseSet) := contMDiffAt_g_apply g (hext_sm w₀ hy) (l.contMDiff _)
  have hN_sm : ∀ {y}, y ∈ e.baseSet → f₁ y ≠ 0 → ContMDiffAt I I.tangent ∞ (T% N_raw) y :=
    fun hye hy ↦ ((hf₁_sm hye).inv₀ hy).neg.smul_section (hext_sm w₀ hye) |>.add_section
      (((contMDiffAt_const.mul (((hf₁_sm hye).inv₀ hy).neg.pow 2)).mul
        (contMDiffAt_g_apply g (hext_sm w₀ hye) (hext_sm w₀ hye))).smul_section (l.contMDiff _))
  have hsProj_sm : ∀ {Z : Π y : M, TangentSpace I y} {y : M},
      ContMDiffAt I I.tangent ∞ (T% Z) y → y ∈ e.baseSet → f₁ y ≠ 0 →
      ContMDiffAt I I.tangent ∞ (T% (sProj Z)) y := fun hZ hye hy ↦
    (hZ.add_section ((contMDiffAt_g_apply g hZ (hN_sm hye hy)).smul_section
      (l.contMDiff _))).add_section
      ((contMDiffAt_g_apply g hZ (l.contMDiff _)).smul_section (hN_sm hye hy))
  have hnorm_sm : ∀ {X : Π y : M, TangentSpace I y} {y : M},
      ContMDiffAt I I.tangent ∞ (T% X) y → 0 < g y (X y) (X y) →
      ContMDiffAt I I.tangent ∞ (T% (normSec X)) y := fun {X y} hX hpos ↦
    (((Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp y (contMDiffAt_g_apply g hX hX)).inv₀
      (Real.sqrt_ne_zero'.mpr hpos)).smul_section hX
  have hf₂_sm : ∀ {y}, y ∈ e.baseSet → f₁ y ≠ 0 → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f₂ y := fun hye hy ↦
    contMDiffAt_g_apply g (hsProj_sm (hext_sm u₁ hye) hye hy) (hsProj_sm (hext_sm u₁ hye) hye hy)
  have hP₂_sm : ∀ {y}, y ∈ e.baseSet → f₁ y ≠ 0 → 0 < f₂ y →
      ContMDiffAt I I.tangent ∞ (T% P₂) y := fun hye hy1 hy2 ↦
    let hs := hnorm_sm (hsProj_sm (hext_sm u₁ hye) hye hy1) hy2
    (hsProj_sm (hext_sm v₂ hye) hye hy1).add_section (contMDiffAt_const.smul_section
      ((contMDiffAt_g_apply g (hsProj_sm (hext_sm v₂ hye) hye hy1) hs).smul_section hs))
  have hf₃_sm : ∀ {y}, y ∈ e.baseSet → f₁ y ≠ 0 → 0 < f₂ y → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f₃ y :=
    fun hye hy1 hy2 ↦ contMDiffAt_g_apply g (hP₂_sm hye hy1 hy2) (hP₂_sm hye hy1 hy2)
  have hf₁_at : f₁ x₀ = g x₀ w₀ (l x₀) := by simp only [f₁, W, hext_at w₀]
  have hN_at : N_raw x₀ = n₀ := by simp only [N_raw, cFun, hf₁_at, W, hext_at w₀, n₀, c₀]
  have hsProj_at : ∀ {u}, u ∈ LinearMap.ker φ → sProj (extVec u) x₀ = u := fun {u} hu ↦ by
    dsimp only [sProj]
    rw [hext_at u, hN_at, (hker_eq hu).1, (hker_eq hu).2, zero_smul, zero_smul, add_zero, add_zero]
  have hP₂_at : P₂ x₀ = v₂ := by
    have hbs : g x₀ (B_raw x₀) (s_raw x₀) = 0 := by
      dsimp only [B_raw, s_raw, P₁, normSec, S₀, A₀]
      rw [hsProj_at hv₂_ker, hsProj_at hu₁_ker, map_smul, smul_eq_mul, hv₂_u₁, mul_zero]
    dsimp only [P₂, B_raw, A₀]; rw [hbs, zero_smul, smul_zero, add_zero, hsProj_at hv₂_ker]
  have hx₀_ne1 : f₁ x₀ ≠ 0 := hf₁_at ▸ hw₀_ne
  have hx₀_pos2 : 0 < f₂ x₀ := by simpa only [f₂, P₁, S₀, hsProj_at hu₁_ker] using hu₁_pos
  have hx₀_pos3 : 0 < f₃ x₀ := by simpa only [f₃, hP₂_at] using hv₂_pos
  have hev : ∀ᶠ y in 𝓝 x₀, y ∈ e.baseSet ∧ f₁ y ≠ 0 ∧ 0 < f₂ y ∧ 0 < f₃ y := by
    filter_upwards [e.open_baseSet.mem_nhds hx₀e,
      (hf₁_sm hx₀e).continuousAt.eventually_ne hx₀_ne1,
      continuousAt_const.eventually_lt (hf₂_sm hx₀e hx₀_ne1).continuousAt hx₀_pos2,
      continuousAt_const.eventually_lt (hf₃_sm hx₀e hx₀_ne1 hx₀_pos2).continuousAt hx₀_pos3] with
      y h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨V, hV_cond, hV_open, hx₀V⟩ := eventually_nhds_iff.mp hev; let U : Opens M := ⟨V, hV_open⟩
  let mkSec : ∀ (X : Π y : M, TangentSpace I y),
      (∀ y ∈ V, ContMDiffAt I I.tangent ∞ (T% X) y) → TVec(I, E, U) := fun X hX ↦
    ⟨fun y ↦ (tangentSpaceOpenEquiv (I := I) y).symm (X y.val), fun y₀ ↦
      contMDiffAt_symm_tangentSpaceOpenEquiv (fun y ↦ X y.val)
        ((hX y₀.val y₀.property).comp y₀ contMDiff_subtypeVal.contMDiffAt)⟩
  have hmk : ∀ X hX (y : U), tangentSpaceOpenEquiv (I := I) y (mkSec X hX y) = X y.val :=
    fun _ _ _ ↦ ContinuousLinearEquiv.apply_symm_apply _ _
  refine ⟨U, hx₀V,
    mkSec s_raw (fun y hy ↦ hnorm_sm (hsProj_sm (hext_sm u₁ (hV_cond y hy).1)
      (hV_cond y hy).1 (hV_cond y hy).2.1) (hV_cond y hy).2.2.1),
    mkSec α_raw (fun y hy ↦ hnorm_sm (hP₂_sm (hV_cond y hy).1 (hV_cond y hy).2.1
      (hV_cond y hy).2.2.1) (hV_cond y hy).2.2.2),
    mkSec N_raw (fun y hy ↦ hN_sm (hV_cond y hy).1 (hV_cond y hy).2.1), fun y ↦ ?_⟩
  obtain ⟨_, hw1, hw2, hw3⟩ := hV_cond y.val y.property
  have hNl : g y.val (N_raw y.val) (l y.val) = -1 := by
    simp only [N_raw, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hll y.val, mul_zero,
      add_zero, cFun]; change -(f₁ y.val)⁻¹ * f₁ y.val = -1; field_simp [hw1]
  have hNn : g y.val (N_raw y.val) (N_raw y.val) = 0 := by
    simp only [N_raw, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hll y.val,
      g.apply_comm y.val (l y.val) (W y.val)]
    have hc : cFun y.val * g y.val (W y.val) (l y.val) = -1 := by
      change -(f₁ y.val)⁻¹ * f₁ y.val = -1; field_simp [hw1]
    linear_combination ((1 / 2 : ℝ) * (cFun y.val) ^ 2 * g y.val (W y.val) (W y.val) * 2) * hc
  have hsProj_orth : ∀ Z, g y.val (sProj Z y.val) (l y.val) = 0 ∧
      g y.val (sProj Z y.val) (N_raw y.val) = 0 :=
    fun Z ↦ ⟨(by simp only [sProj, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hll y.val, hNl]; ring), (by simp only [sProj, map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, hNn, g.apply_comm y.val (l y.val) (N_raw y.val), hNl]; ring)⟩
  have hnorm_unit : ∀ {X : Π z : M, TangentSpace I z}, 0 < g y.val (X y.val) (X y.val) →
      g y.val (normSec X y.val) (normSec X y.val) = 1 := fun hp ↦ by
    simp only [normSec, map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hnorm_orth : ∀ {X : Π z : M, TangentSpace I z} {v},
      g y.val (X y.val) v = 0 → g y.val (normSec X y.val) v = 0 := fun h ↦ by
    simp only [normSec, map_smul, smul_apply, smul_eq_mul, h, mul_zero]
  have hsl : g y.val (s_raw y.val) (l y.val) = 0 := hnorm_orth (hsProj_orth S₀).1
  have hsN : g y.val (s_raw y.val) (N_raw y.val) = 0 := hnorm_orth (hsProj_orth S₀).2
  have hss : g y.val (s_raw y.val) (s_raw y.val) = 1 := hnorm_unit hw2
  have hP₂_orth : ∀ {v}, g y.val (B_raw y.val) v = 0 → g y.val (s_raw y.val) v = 0 →
      g y.val (α_raw y.val) v = 0 := fun hb hs ↦ hnorm_orth (by
    simp only [P₂, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hb, hs, mul_zero,
      add_zero])
  have hαs : g y.val (α_raw y.val) (s_raw y.val) = 0 := hnorm_orth (by
    simp only [P₂, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hss, mul_one]; ring)
  simp only [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply, hmk,
    tangentSpaceOpenEquiv_restrictSection]
  exact ⟨hss, hnorm_unit hw3, hNl, hll y.val, hNn, hsl,
    (g.apply_comm y.val (s_raw y.val) (α_raw y.val)).trans hαs, hsN,
    (g.apply_comm y.val (l y.val) (α_raw y.val)).trans (hP₂_orth (hsProj_orth A₀).1 hsl),
    hP₂_orth (hsProj_orth A₀).2 hsN⟩

/-- Screen-independence of zero null shear for a 4D null geodesic congruence $l$. -/
theorem isShearFree_of_same_null (h4 : Module.finrank ℝ E = 4)
    {s₁ l α₁ n₁ s₂ α₂ n₂ : TVec(I, E, M)}
    (htet₁ : IsNullTetrad g s₁ l α₁ n₁) (htet₂ : IsNullTetrad g s₂ l α₂ n₂)
    (hgeod : IsNullGeodesicField g l) (hshear₁ : IsShearFree g l s₁ α₁) :
    IsShearFree g l s₂ α₂ := by
  rw [isShearFree_iff_tetrad_eq g htet₂, ← forall_and]
  obtain ⟨heq₁, hcross₁⟩ := (isShearFree_iff_tetrad_eq g htet₁).mp hshear₁; intro x
  obtain ⟨hss₁, hαα₁, _, hll, _, hsl₁, hsα₁, _, hlα₁, _⟩ := htet₁ x
  obtain ⟨hss₂, hαα₂, _, _, _, hsl₂, hsα₂, _, hlα₂, _⟩ := htet₂ x
  have hs₂_exp := tetrad_expand g h4 htet₁ x (s₂ x); rw [hsl₂, zero_smul, sub_zero] at hs₂_exp
  have hα₂_exp := tetrad_expand g h4 htet₁ x (α₂ x)
  rw [(g.apply_comm x (α₂ x) (l x)).trans hlα₂, zero_smul, sub_zero] at hα₂_exp
  have horth : ∀ u₁ u₂ c v₁ v₂ d : ℝ,
      g x (u₁ • s₁ x - c • l x + u₂ • α₁ x) (v₁ • s₁ x - d • l x + v₂ • α₁ x) =
        u₁ * v₁ + u₂ * v₂ := fun _ _ _ _ _ _ ↦ by
    simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul, hss₁,
      hsl₁, hsα₁, (g.apply_comm x (l x) (s₁ x)).trans hsl₁, hll, hlα₁,
      (g.apply_comm x (α₁ x) (s₁ x)).trans hsα₁, (g.apply_comm x (α₁ x) (l x)).trans hlα₁, hαα₁]
    ring
  rw [hs₂_exp, horth] at hss₂; rw [hα₂_exp, horth] at hαα₂; rw [hs₂_exp, hα₂_exp, horth] at hsα₂
  have hbilin : ∀ u₁ u₂ c v₁ v₂ d : ℝ,
      g x (g.leviCivitaConnection l x (u₁ • s₁ x - c • l x + u₂ • α₁ x))
          (v₁ • s₁ x - d • l x + v₂ • α₁ x) =
        u₁ * v₁ * g x (g.leviCivitaConnection l x (s₁ x)) (s₁ x) +
        u₂ * v₂ * g x (g.leviCivitaConnection l x (α₁ x)) (α₁ x) +
        u₁ * v₂ * g x (g.leviCivitaConnection l x (s₁ x)) (α₁ x) +
        u₂ * v₁ * g x (g.leviCivitaConnection l x (α₁ x)) (s₁ x) := fun _ _ _ _ _ _ ↦ by
    simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
      (hgeod x).2.2, map_zero, zero_apply,
      g_leviCivita_self_eq_zero_of_const g l (fun y ↦ (hgeod y).1) x]; ring
  set P := g x (g.leviCivitaConnection l x (s₁ x)) (s₁ x)
  have hRS : g x (g.leviCivitaConnection l x (α₁ x)) (s₁ x) =
      -g x (g.leviCivitaConnection l x (s₁ x)) (α₁ x) := by linarith [hcross₁ x]
  refine ⟨?_, ?_⟩ <;> rw [hs₂_exp, hα₂_exp, hbilin, hbilin, ← heq₁ x, hRS]
  · linear_combination P * hss₂ - P * hαα₂
  · linear_combination 2 * P * hsα₂

/-- Screen-independent shear-free null congruence $l$: locally admits a shear-free null tetrad. -/
def IsShearFreeNullCongruence (l : TVec(I, E, M)) : Prop :=
  ∀ x₀ : M, ∃ (U : Opens M) (_ : x₀ ∈ U) (s α n : TVec(I, E, U)),
    IsNullTetrad (g.restrictOpenTangentSpace U) s (restrictSection U l) α n ∧
      IsShearFree (g.restrictOpenTangentSpace U) (restrictSection U l) s α

@[simp, grind =] theorem isShearFreeNullCongruence_iff (l : TVec(I, E, M)) :
    IsShearFreeNullCongruence g l ↔
      ∀ x₀ : M, ∃ (U : Opens M) (_ : x₀ ∈ U) (s α n : TVec(I, E, U)),
        IsNullTetrad (g.restrictOpenTangentSpace U) s (restrictSection U l) α n ∧
          IsShearFree (g.restrictOpenTangentSpace U) (restrictSection U l) s α := by rfl

/-- Any globally defined shear-free null tetrad witnesses `IsShearFreeNullCongruence g l`. -/
theorem isShearFreeNullCongruence_of_global_tetrad {s l α n : TVec(I, E, M)}
    (htet : IsNullTetrad g s l α n) (hshear : IsShearFree g l s α) :
    IsShearFreeNullCongruence g l := fun _ ↦
  ⟨⊤, trivial, restrictSection ⊤ s, restrictSection ⊤ α, restrictSection ⊤ n,
    isNullTetrad_restrict g ⊤ htet, isShearFree_restrict g ⊤ htet hshear⟩

/-- On a 4D Lorentzian manifold $(M, g)$, a null geodesic congruence $l$ satisfies
`IsShearFreeNullCongruence` iff every local smooth null tetrad completion of $l$ is shear-free. -/
theorem isShearFreeNullCongruence_iff_forall
    (hg : IsLorentzianMetric 3 g) (h4 : Module.finrank ℝ E = 4) (l : TVec(I, E, M))
    (hgeod : IsNullGeodesicField g l) :
    IsShearFreeNullCongruence g l ↔
      ∀ (U : Opens M) (s α n : TVec(I, E, U)),
        IsNullTetrad (g.restrictOpenTangentSpace U) s (restrictSection U l) α n →
        IsShearFree (g.restrictOpenTangentSpace U) (restrictSection U l) s α := by
  let restr : ∀ {A B : Opens M} (hAB : A ≤ B), TVec(I, E, B) → TVec(I, E, A) :=
    fun {A B} hAB Z ↦ ⟨fun y ↦ (tangentSpaceOpenEquiv (I := I) y).symm
        (tangentSpaceOpenEquiv (I := I) (Opens.inclusion hAB y) (Z (Opens.inclusion hAB y))),
      fun y₀ ↦ contMDiffAt_symm_tangentSpaceOpenEquiv _ <| by
        have htm : ContMDiff I I.tangent ∞
            (fun z : B ↦ TotalSpace.mk' E (z : M) (tangentSpaceOpenEquiv (I := I) z (Z z))) :=
          ((contMDiff_subtypeVal (I := I) (U := B)).contMDiff_tangentMap le_rfl).comp
            Z.contMDiff |>.congr fun z ↦ (tangentMap_subtype_val ⟨z, Z z⟩).symm
        exact (htm (Opens.inclusion hAB y₀)).comp y₀ (contMDiff_inclusion hAB).contMDiffAt⟩
  have hrestr_apply : ∀ {A B : Opens M} (hAB : A ≤ B) (Z : TVec(I, E, B)) (y : A),
      tangentSpaceOpenEquiv (I := I) y (restr hAB Z y) =
        tangentSpaceOpenEquiv (I := I) (Opens.inclusion hAB y) (Z (Opens.inclusion hAB y)) :=
    fun _ _ _ ↦ ContinuousLinearEquiv.apply_symm_apply _ _
  have hcov_restr : ∀ {A B : Opens M} (hAB : A ≤ B) (X Y : TVec(I, E, B)) (y : A),
      (g.restrictOpenTangentSpace A) y
          ((g.restrictOpenTangentSpace A).leviCivitaConnection (restrictSection A l) y
            (restr hAB X y)) (restr hAB Y y) =
        (g.restrictOpenTangentSpace B) (Opens.inclusion hAB y)
          ((g.restrictOpenTangentSpace B).leviCivitaConnection (restrictSection B l)
            (Opens.inclusion hAB y) (X (Opens.inclusion hAB y)))
          (Y (Opens.inclusion hAB y)) := fun {A B} hAB X Y y ↦ by
    rw [g_restrict_leviCivita_eq_ambient g A l, g_restrict_leviCivita_eq_ambient g B l,
      hrestr_apply hAB X y, hrestr_apply hAB Y y]
  have hrestr_tet : ∀ {A B : Opens M} (hAB : A ≤ B) {s' α' n' : TVec(I, E, B)},
      IsNullTetrad (g.restrictOpenTangentSpace B) s' (restrictSection B l) α' n' →
      IsNullTetrad (g.restrictOpenTangentSpace A)
        (restr hAB s') (restrictSection A l) (restr hAB α') (restr hAB n') := by
    intro A B hAB s' α' n' htet' y
    simpa only [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
      tangentSpaceOpenEquiv_restrictSection, hrestr_apply] using htet' (Opens.inclusion hAB y)
  refine ⟨fun hsf U s α n htetU ↦ ?_, fun h x₀ ↦ ?_⟩
  · rw [isShearFree_iff_tetrad_eq _ htetU, ← forall_and]; intro x
    obtain ⟨V, hxV, sV, αV, nV, htetV, hshearV⟩ := hsf x.val
    let W : Opens M := U ⊓ V; let xW : W := ⟨x.val, x.property, hxV⟩
    have hWU : W ≤ U := inf_le_left; have hWV : W ≤ V := inf_le_right
    have hxU_eq : Opens.inclusion hWU xW = x := Subtype.ext rfl; have htetW₂ := hrestr_tet hWV htetV
    have hshearW₂ : IsShearFree (g.restrictOpenTangentSpace W) (restrictSection W l)
        (restr hWV sV) (restr hWV αV) := by
      rw [isShearFree_iff_tetrad_eq _ htetW₂]
      obtain ⟨hv1, hv2⟩ := (isShearFree_iff_tetrad_eq _ htetV).mp hshearV
      exact ⟨fun y ↦ by rw [hcov_restr hWV sV sV y, hcov_restr hWV αV αV y]; exact hv1 _,
        fun y ↦ by rw [hcov_restr hWV sV αV y, hcov_restr hWV αV sV y]; exact hv2 _⟩
    have hshearW₁ := isShearFree_of_same_null (g.restrictOpenTangentSpace W) h4
      htetW₂ (hrestr_tet hWU htetU) (isNullGeodesicField_restrict g W hgeod) hshearW₂
    obtain ⟨hw1, hw2⟩ := (isShearFree_iff_tetrad_eq _ (hrestr_tet hWU htetU)).mp hshearW₁
    have e1 := hw1 xW; rw [hcov_restr hWU s s xW, hcov_restr hWU α α xW, hxU_eq] at e1
    have e2 := hw2 xW; rw [hcov_restr hWU s α xW, hcov_restr hWU α s xW, hxU_eq] at e2
    exact ⟨e1, e2⟩
  · obtain ⟨U, hx₀U, s, α, n, htet⟩ :=
      exists_nullTetrad_near_of_isNullGeodesicField g hg h4 l hgeod x₀
    exact ⟨U, hx₀U, s, α, n, htet, h U s α n htet⟩

/-- Newman--Penrose spin coefficient $\rho = -m^a \bar m^b \nabla_b l_a$. -/
def npRho (l s α : TVec(I, E, M)) (x : M) : ℂ :=
  -complexMetricPair g x (g.leviCivitaConnection l x (npPolarizationMBar s α x).1,
    g.leviCivitaConnection l x (npPolarizationMBar s α x).2) (npPolarizationM s α x)

theorem npRho_def (l s α : TVec(I, E, M)) (x : M) :
    npRho g l s α x = -complexMetricPair g x
      (g.leviCivitaConnection l x (npPolarizationMBar s α x).1,
        g.leviCivitaConnection l x (npPolarizationMBar s α x).2) (npPolarizationM s α x) := by rfl

/-- Newman--Penrose shear spin coefficient $\sigma_{\mathrm{NP}} = -m^a m^b \nabla_b l_a$. -/
def npSigma (l s α : TVec(I, E, M)) (x : M) : ℂ :=
  -complexMetricPair g x (g.leviCivitaConnection l x (npPolarizationM s α x).1,
    g.leviCivitaConnection l x (npPolarizationM s α x).2) (npPolarizationM s α x)

theorem npSigma_def (l s α : TVec(I, E, M)) (x : M) :
    npSigma g l s α x = -complexMetricPair g x
      (g.leviCivitaConnection l x (npPolarizationM s α x).1,
        g.leviCivitaConnection l x (npPolarizationM s α x).2) (npPolarizationM s α x) := by rfl

private theorem inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]

/-- Explicit real and imaginary parts of $\rho$ in the real screen frame $(s, \alpha)$. -/
theorem npRho_eq (l s α : TVec(I, E, M)) (x : M) :
    npRho g l s α x = ⟨-(1 / 2 : ℝ) * (g x (g.leviCivitaConnection l x (s x)) (s x) +
        g x (g.leviCivitaConnection l x (α x)) (α x)),
      -(1 / 2 : ℝ) * (g x (g.leviCivitaConnection l x (s x)) (α x) -
        g x (g.leviCivitaConnection l x (α x)) (s x))⟩ := by
  apply Complex.ext <;> simp only [npRho, npPolarizationM_apply, npPolarizationMBar_apply,
    complexMetricPair_apply, Complex.neg_re, Complex.neg_im, map_smul, smul_apply, smul_eq_mul] <;>
    (ring_nf; rw [inv_sqrt_two_sq]; ring)

/-- Real part identity $\mathrm{Re}(\rho) = -\theta$. -/
theorem npRho_re_eq_neg_nullExpansionScalar (l s α : TVec(I, E, M)) (x : M) :
    (npRho g l s α x).re = -nullExpansionScalar g l s α x := by
  rw [npRho_eq, nullExpansionScalar_apply]; simp [neg_mul]

/-- Explicit real and imaginary parts of $\sigma_{\mathrm{NP}}$ in $(s, \alpha)$. -/
theorem npSigma_eq (l s α : TVec(I, E, M)) (x : M) :
    npSigma g l s α x = ⟨-(1 / 2 : ℝ) * (g x (g.leviCivitaConnection l x (s x)) (s x) -
        g x (g.leviCivitaConnection l x (α x)) (α x)),
      -(1 / 2 : ℝ) * (g x (g.leviCivitaConnection l x (s x)) (α x) +
        g x (g.leviCivitaConnection l x (α x)) (s x))⟩ := by
  apply Complex.ext <;> simp only [npSigma, npPolarizationM_apply, complexMetricPair_apply,
    Complex.neg_re, Complex.neg_im, map_smul, smul_apply, smul_eq_mul] <;>
    (ring_nf; rw [inv_sqrt_two_sq]; ring)

/-- In a null tetrad $(s, l, \alpha, n)$, $\sigma_{\mathrm{NP}} = 0$ iff `IsShearFree g l s α`. -/
theorem npSigma_eq_zero_iff_isShearFree {s l α n : TVec(I, E, M)} (htet : IsNullTetrad g s l α n) :
    (∀ x : M, npSigma g l s α x = 0) ↔ IsShearFree g l s α := by
  rw [isShearFree_iff_tetrad_eq g htet, ← forall_and]; refine forall_congr' fun x ↦ ?_
  rw [npSigma_eq, Complex.ext_iff]; simp [neg_mul, sub_eq_zero]
end LeviCivitaAndOptical
end Lorentzian
end
