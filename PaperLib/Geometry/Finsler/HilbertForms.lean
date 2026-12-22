module

public import PaperLib.Geometry.Finsler.SCurvature
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Esymm
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Trace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Exact
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
import TauCeti.Analysis.Normed.Module.Alternating.Wedge

/-!
# Finsler Adapted Exterior Algebra, Hilbert Forms, and Volume Forms

Finsler tangent-bundle exterior algebra on `E × E` (`E = EuclideanSpace ℝ (Fin n)`): adapted
horizontal/vertical coframes (`dx^i`, `δy^i = dy^i + N^i_j dx^j`), wedge powers and interior
products, the determinant--wedge power formula for adapted two-forms, Hilbert one- and two-forms
(`d_J F`, `dd_J F`), canonical symplectic and contact volume forms (`Ω'_F`, `Ω_F`), the exact
relation `Ω'_F = -F^(n - 1) • (dF ∧ Ω_F)` and contraction `Ω_F = -F^(-n) • i_C Ω'_F` for all
`n ≥ 1`, and a dimension-3 sign counterexample showing `(-1)^(n - 1)` has the wrong sign for odd
`n`.

All results are proved from standard Lean axioms.

## References

* Ioan Bucataru, Oana Constantinescu, Georgeta Cretu, *First integrals for Finsler metrics with
  vanishing $\chi$-curvature*, arXiv:2204.05678 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace FinslerGeometry

open ContinuousAlternatingMap (pairedWedge wedgePow wedge curryLeft constOfIsEmpty wedge_def
  wedge_comm wedge_assoc wedge_smul_left wedge_smul_right wedge_add_left wedge_add_right
  wedgePow_smul wedgePow_succ wedgePow_zero_apply pairedWedge_zero_left pairedWedge_zero_right
  pairedWedge_apply_zero_left pairedWedge_apply_zero_right curryLeft_smul curryLeft_zero
  curryLeft_apply_apply curryLeft_pairedWedge)
open ContinuousLinearMap (fst snd inl inr compL)

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "T𝔼" n:max => EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-! ### 1. Adapted Coframe, Wedge Powers, and Bilinear Two-Forms on `E × E` -/

section AdaptedExteriorAlgebra

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private noncomputable abbrev stdVec (i : Fin n) : 𝔼 n := EuclideanSpace.single i (1 : ℝ)

private lemma fin1_eq {α : Type*} (v : Fin 1 → α) : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl

private lemma fin2_eq {α : Type*} (v : Fin 2 → α) : v = ![v 0, v 1] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma neg_one_pow_tri_succ (m : ℕ) :
    (-1 : ℝ) ^ ((m + 1) * (m + 2) / 2) = -((-1 : ℝ) ^ (m * (m - 1) / 2)) := by
  have h : (m + 1) * (m + 2) / 2 = m * (m - 1) / 2 + (2 * m + 1) := by
    rw [show (m + 1) * (m + 2) = m * (m - 1) + 2 * (2 * m + 1) by
        cases m with | zero => norm_num | succ _ => simp; ring,
      Nat.add_mul_div_left _ _ (by norm_num)]
  rw [h, pow_add, pow_succ, pow_mul]; norm_num

private lemma mat_mulVec_self_eq_zero {B : 𝔼 n →L[ℝ] 𝔼 n →L[ℝ] ℝ} {y : 𝔼 n}
    (hBy : ∀ u, B u y = 0) :
    (of fun i j : Fin n ↦ B (stdVec i) (stdVec j)) *ᵥ (fun i ↦ y i) = 0 :=
  funext fun i ↦ by
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply]
    have hs : ∑ j : Fin n, B (stdVec i) (stdVec j) * y j =
        B (stdVec i) (∑ j : Fin n, y j • stdVec j) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    rw [hs, show (∑ j : Fin n, y j • stdVec j) = y by
      ext k; simp [stdVec, EuclideanSpace.single, Pi.single_apply], hBy]

private lemma euler_homog_one {f : 𝔼 n → ℝ} {y : 𝔼 n} (hd : DifferentiableAt ℝ f y)
    (hhom : ∀ t : ℝ, 0 < t → f (t • y) = t * f y) : fderiv ℝ f y y = f y := by
  have hd' : HasFDerivAt f (fderiv ℝ f y) ((1 : ℝ) • y) := by simpa using hd.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ f (t • y)) (fderiv ℝ f y y) 1 := by
    have := hd'.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id' (1 : ℝ)).smul_const y)
    rwa [one_smul] at this
  have h2 : HasDerivAt (fun t : ℝ ↦ t * f y) (f y) 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).mul_const (f y)
  exact (h1.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    exact (hhom t ht).symm)).unique h2

/-- Geodesic spray vector field `G(x, y) = (y, -2 • sprayCoeff F x y)` on `E × E`. -/
@[expose] noncomputable def sprayVector (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) : T𝔼 n :=
  (y, -(2 : ℝ) • sprayCoeff F x y)

/-- Unfolding lemma for `FinslerGeometry.sprayVector`. -/
theorem sprayVector_def (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    sprayVector F x y = (y, -(2 : ℝ) • sprayCoeff F x y) := rfl

/-- Reeb vector field `G / F` on `T₀U`. -/
@[expose] noncomputable def reebVector (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) : T𝔼 n :=
  (F x y)⁻¹ • sprayVector F x y

/-- Unfolding lemma for `FinslerGeometry.reebVector`. -/
theorem reebVector_def (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    reebVector F x y = (F x y)⁻¹ • sprayVector F x y := rfl

/-- Liouville (dilation) vector field `C(x, y) = (0, y)` on `E × E`. -/
@[expose] def liouvilleVector (_x y : 𝔼 n) : T𝔼 n := (0, y)

/-- Unfolding lemma for `FinslerGeometry.liouvilleVector`. -/
theorem liouvilleVector_def (x y : 𝔼 n) : liouvilleVector x y = (0, y) := rfl

/-- Horizontal projection `dx : E × E →L[ℝ] E`. -/
@[expose] def horizProj (n : ℕ) : T𝔼 n →L[ℝ] 𝔼 n := fst ℝ (𝔼 n) (𝔼 n)

/-- Evaluation lemma for `FinslerGeometry.horizProj`. -/
@[simp] theorem horizProj_apply (n : ℕ) (v : T𝔼 n) : horizProj n v = v.1 := rfl

/-- Adapted vertical projection `δy(u, w) = w + N(x, y) u` on `E × E`. -/
@[expose] noncomputable def vertCovector (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) : T𝔼 n →L[ℝ] 𝔼 n :=
  snd ℝ (𝔼 n) (𝔼 n) + (nonlinearConn F x y).comp (horizProj n)

/-- Evaluation lemma for `FinslerGeometry.vertCovector`. -/
@[simp] theorem vertCovector_apply (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) (v : T𝔼 n) :
    vertCovector F x y v = v.2 + nonlinearConn F x y v.1 := rfl

/-- Continuous `1`-form associated to a continuous linear functional `L : V →L[ℝ] ℝ`. -/
@[expose] def oneFormOfCLM (L : V →L[ℝ] ℝ) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) L

private lemma oneFormOfCLM_apply (L : V →L[ℝ] ℝ) (v : Fin 1 → V) : oneFormOfCLM L v = L (v 0) :=
  rfl

private noncomputable def oneFormOfCLML (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    (W →L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := oneFormOfCLM, map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
    1 fun L ↦ by
      rw [one_mul, ContinuousAlternatingMap.opNorm_le_iff (norm_nonneg L)]
      intro v; simp only [Fin.prod_univ_one]; exact L.le_opNorm (v 0)

/-- Semi-basic `1`-form `α ∘ fst` on `E × E` induced by a covector `α : E →L[ℝ] ℝ`. -/
@[expose] noncomputable def semiBasicOneForm (α : 𝔼 n →L[ℝ] ℝ) : T𝔼 n [⋀^Fin 1]→L[ℝ] ℝ :=
  oneFormOfCLM (α.comp (horizProj n))

/-- Evaluation lemma for `FinslerGeometry.semiBasicOneForm`. -/
@[simp] theorem semiBasicOneForm_apply (α : 𝔼 n →L[ℝ] ℝ) (v : Fin 1 → T𝔼 n) :
    semiBasicOneForm α v = α (v 0).1 := rfl

/-- Coordinate horizontal `1`-form `dx^i` on `E × E`. -/
@[expose] noncomputable def coordDx (i : Fin n) : T𝔼 n [⋀^Fin 1]→L[ℝ] ℝ :=
  semiBasicOneForm (EuclideanSpace.proj i)

/-- Coordinate vertical `1`-form `dy^i` on `E × E`. -/
@[expose] noncomputable def coordDy (i : Fin n) : T𝔼 n [⋀^Fin 1]→L[ℝ] ℝ :=
  oneFormOfCLM ((EuclideanSpace.proj i).comp (snd ℝ _ _))

/-- Adapted vertical `1`-form `δy^i = dy^i + N^i_j dx^j` on `E × E`. -/
@[expose] noncomputable def adaptedDeltaY (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) (i : Fin n) :
    T𝔼 n [⋀^Fin 1]→L[ℝ] ℝ := oneFormOfCLM ((EuclideanSpace.proj i).comp (vertCovector F x y))

/-- Adapted `2`-form `B_{ij} δy^i ∧ dx^j` associated to a bilinear form `B : E →L[ℝ] E →L[ℝ] ℝ`. -/
noncomputable def adaptedTwoForm (F : 𝔼 n → 𝔼 n → ℝ) (B : 𝔼 n →L[ℝ] 𝔼 n →L[ℝ] ℝ) (x y : 𝔼 n) :
    T𝔼 n [⋀^Fin 2]→L[ℝ] ℝ :=
  TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ _ ℝ
    ((B.comp (vertCovector F x y)).flip.comp (horizProj n)).flip

/-- Evaluation formula for `FinslerGeometry.adaptedTwoForm`. -/
@[simp] theorem adaptedTwoForm_apply (F : 𝔼 n → 𝔼 n → ℝ) (B : 𝔼 n →L[ℝ] 𝔼 n →L[ℝ] ℝ)
    (x y : 𝔼 n) (p q : T𝔼 n) :
    adaptedTwoForm F B x y ![p, q] =
      B (vertCovector F x y p) q.1 - B (vertCovector F x y q) p.1 := by
  rw [adaptedTwoForm, TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply]; rfl

/-- Additivity of `adaptedTwoForm` in the bilinear form argument. -/
theorem adaptedTwoForm_add (F : 𝔼 n → 𝔼 n → ℝ) (B₁ B₂ : 𝔼 n →L[ℝ] 𝔼 n →L[ℝ] ℝ) (x y : 𝔼 n) :
    adaptedTwoForm F (B₁ + B₂) x y = adaptedTwoForm F B₁ x y + adaptedTwoForm F B₂ x y := by
  ext v; rw [fin2_eq v]; simp only [adaptedTwoForm_apply, add_apply]; ring

/-- Scalar homogeneity of `adaptedTwoForm` in the bilinear form argument. -/
theorem adaptedTwoForm_smul (F : 𝔼 n → 𝔼 n → ℝ) (c : ℝ) (B : 𝔼 n →L[ℝ] 𝔼 n →L[ℝ] ℝ) (x y : 𝔼 n) :
    adaptedTwoForm F (c • B) x y = c • adaptedTwoForm F B x y := by
  ext v; rw [fin2_eq v]; simp only [adaptedTwoForm_apply, smul_apply, smul_eq_mul]; ring

/-- Reindexing a continuous alternating map along an equality of degrees. -/
@[expose] def castDeg {a b : ℕ} (h : a = b) (φ : V [⋀^Fin a]→L[ℝ] ℝ) : V [⋀^Fin b]→L[ℝ] ℝ := h ▸ φ

@[simp] theorem castDeg_apply {a b : ℕ} (h : a = b) (φ : V [⋀^Fin a]→L[ℝ] ℝ) (v : Fin b → V) :
    castDeg h φ v = φ (v ∘ Fin.cast h) := by subst h; rfl

@[simp] theorem castDeg_smul {a b : ℕ} (h : a = b) (c : ℝ) (φ : V [⋀^Fin a]→L[ℝ] ℝ) :
    castDeg h (c • φ) = c • castDeg h φ := by subst h; rfl

@[simp] theorem castDeg_add {a b : ℕ} (h : a = b) (φ ψ : V [⋀^Fin a]→L[ℝ] ℝ) :
    castDeg h (φ + ψ) = castDeg h φ + castDeg h ψ := by subst h; rfl

@[simp] theorem castDeg_zero {a b : ℕ} (h : a = b) :
    castDeg h (0 : V [⋀^Fin a]→L[ℝ] ℝ) = 0 := by subst h; rfl

/-- Composition of two degree reindexings. -/
theorem castDeg_castDeg {a b c : ℕ} (h1 : a = b) (h2 : b = c) (φ : V [⋀^Fin a]→L[ℝ] ℝ) :
    castDeg h2 (castDeg h1 φ) = castDeg (h1.trans h2) φ := by subst h1; subst h2; rfl

/-- Degree reindexing commutes with finite sums. -/
theorem castDeg_sum {ι : Type*} {a b : ℕ} (h : a = b) (s : Finset ι)
    (f : ι → V [⋀^Fin a]→L[ℝ] ℝ) : castDeg h (∑ i ∈ s, f i) = ∑ i ∈ s, castDeg h (f i) := by
  subst h; rfl

private lemma wedge_castDeg_left {a b l : ℕ} (h : a = b) (φ : V [⋀^Fin a]→L[ℝ] ℝ)
    (ψ : V [⋀^Fin l]→L[ℝ] ℝ) (v : Fin (b + l) → V) :
    (castDeg h φ).wedge ψ v = φ.wedge ψ (v ∘ Fin.cast (by omega)) := by subst h; rfl

/-- Evaluation of a wedge product with a degree-reindexed right factor. -/
theorem wedge_castDeg_right {k a b : ℕ} (h : a = b) (φ : V [⋀^Fin k]→L[ℝ] ℝ)
    (ψ : V [⋀^Fin a]→L[ℝ] ℝ) (v : Fin (k + b) → V) :
    φ.wedge (castDeg h ψ) v = φ.wedge ψ (v ∘ Fin.cast (by omega)) := by subst h; rfl

private lemma castDeg_wedgePow {a b : ℕ} (h : a = b) (η : V [⋀^Fin 2]→L[ℝ] ℝ) :
    castDeg (by omega : 2 * a = 2 * b) (η.wedgePow a) = η.wedgePow b := by subst h; rfl

private lemma wedgePow_succ_eq_wedge (η : V [⋀^Fin 2]→L[ℝ] ℝ) (m : ℕ) :
    η.wedgePow (m + 1) = (η.wedgePow m).wedge η := by rw [wedgePow_succ, wedge_def]

private lemma wedgePow_one (η : V [⋀^Fin 2]→L[ℝ] ℝ) : η.wedgePow 1 = castDeg (by omega) η := by
  ext v; rw [wedgePow_succ, pairedWedge_apply_zero_left]; simp [wedgePow_zero_apply]

private lemma extDeriv_constOfIsEmpty_apply (f : V → ℝ) (x v : V) :
    extDeriv (fun p ↦ constOfIsEmpty ℝ V (Fin 0) (f p)) x ![v] = fderiv ℝ f x v := by
  rw [← TauCeti.differentialOneForm_eq_extDeriv,
    show ![v] = fun _ ↦ v from funext fun i ↦ by fin_cases i; rfl,
      TauCeti.differentialOneForm_apply]

/-- Interior product of `α ∧ ψ` with `v` when `i_v ψ = 0`. -/
theorem curryLeft_wedge_one {l : ℕ} (α : V [⋀^Fin 1]→L[ℝ] ℝ) (ψ : V [⋀^Fin l]→L[ℝ] ℝ)
    (v : V) (hψ : ∀ m (hm : l = m + 1), (castDeg hm ψ).curryLeft v = 0) :
    (castDeg (by omega : 1 + l = l + 1) (α.wedge ψ)).curryLeft v = α ![v] • ψ := by
  cases l with
  | zero =>
    ext w; rw [curryLeft_apply_apply, castDeg_apply, wedge_def, pairedWedge_apply_zero_right,
      smul_apply]; simp only [ContinuousLinearMap.mul_apply', smul_eq_mul]
    exact congrArg₂ (· * ·) (congrArg α (funext fun i ↦ by fin_cases i; rfl))
      (congrArg ψ (Subsingleton.elim _ _))
  | succ m =>
    ext w; rw [curryLeft_apply_apply, castDeg_apply, smul_apply]
    have hcur : (α.wedge ψ) (vecCons v w ∘ Fin.cast (by omega : 1 + (m + 1) = m + 1 + 1)) =
        ((α.wedge ψ).curryLeft v) (w ∘ Fin.cast (by omega : 1 + m = m + 1)) := by
      rw [curryLeft_apply_apply]; congr 1; funext i
      cases i using Fin.cases with | zero => rfl | succ _ => rfl
    have h0 : ψ.curryLeft v = 0 := by simpa [castDeg] using hψ m rfl
    rw [hcur, wedge_def, curryLeft_pairedWedge (ContinuousLinearMap.mul ℝ ℝ), h0,
      pairedWedge_zero_right]
    simp only [FunLike.coe_zero, Pi.zero_apply, pairedWedge_apply_zero_left,
      ContinuousLinearMap.mul_apply', curryLeft_apply_apply, smul_eq_mul, mul_zero, add_zero]
    exact congrArg₂ (· * ·) (congrArg α (funext fun i ↦ by fin_cases i; rfl))
      (congrArg ψ (funext fun _ ↦ rfl))

/-- Interior product of a wedge power `η^k` with `v` vanishes if `i_v η = 0`. -/
theorem curryLeft_wedgePow_eq_zero {k : ℕ} (η : V [⋀^Fin 2]→L[ℝ] ℝ) (v : V)
    (hη : ∀ w, η ![v, w] = 0) (m : ℕ) (hm : 2 * k = m + 1) :
    (castDeg hm (η.wedgePow k)).curryLeft v = 0 := by
  cases k with
  | zero => omega
  | succ r =>
    have h0 := ContinuousAlternatingMap.curryLeftTopological_wedgePow_succ_eq_zero η r hη
    rw [← ContinuousAlternatingMap.curryLeft_eq_curryLeftTopological] at h0
    ext w; rw [curryLeft_apply_apply, castDeg_apply]
    have h := congrArg (fun φ ↦ φ (w ∘ Fin.cast (by omega))) h0; rw [curryLeft_apply_apply] at h
    convert h using 1; congr 1; funext i; cases i using Fin.cases with | zero => rfl | succ _ => rfl

/-- Interior product of `φ ∧ ψ` with `v` vanishes if `i_v φ = 0` and `i_v ψ = 0`. -/
theorem curryLeft_wedge_eq_zero {k l : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℝ)
    (ψ : V [⋀^Fin l]→L[ℝ] ℝ) (v : V)
    (hφ : ∀ m (hm : k = m + 1), (castDeg hm φ).curryLeft v = 0)
    (hψ : ∀ m (hm : l = m + 1), (castDeg hm ψ).curryLeft v = 0)
    (m : ℕ) (hm : k + l = m + 1) : (castDeg hm (φ.wedge ψ)).curryLeft v = 0 := by
  cases k with
  | zero =>
    cases l with
    | zero => omega
    | succ r =>
      obtain rfl : m = r := by omega
      have h0 : ψ.curryLeft v = 0 := by simpa [castDeg] using hψ m rfl
      ext w; rw [curryLeft_apply_apply, castDeg_apply, wedge_def, pairedWedge_apply_zero_left]
      have h := congrArg (fun θ ↦ θ w) h0; rw [curryLeft_apply_apply] at h
      have hw : (vecCons v w ∘ Fin.cast hm) ∘ Fin.cast (Nat.zero_add _).symm = vecCons v w :=
        funext fun i ↦ by cases i using Fin.cases with | zero => rfl | succ _ => rfl
      simp [hw, h]
  | succ p =>
    cases l with
    | zero =>
      obtain rfl : m = p := by omega
      have h0 : φ.curryLeft v = 0 := by simpa [castDeg] using hφ m rfl
      ext w; rw [curryLeft_apply_apply, castDeg_apply, wedge_def, pairedWedge_apply_zero_right]
      have h := congrArg (fun θ ↦ θ w) h0; rw [curryLeft_apply_apply] at h; simp [h]
    | succ q =>
      have hp0 : φ.curryLeft v = 0 := by simpa [castDeg] using hφ p rfl
      have hq0 : ψ.curryLeft v = 0 := by simpa [castDeg] using hψ q rfl
      ext w; rw [curryLeft_apply_apply, castDeg_apply]
      have hcur : (φ.wedge ψ) (vecCons v w ∘ Fin.cast (by omega)) =
          ((φ.wedge ψ).curryLeft v) (w ∘ Fin.cast (by omega : p + 1 + q = m)) := by
        rw [curryLeft_apply_apply]; congr 1; funext i
        cases i using Fin.cases with | zero => rfl | succ _ => rfl
      rw [hcur, wedge_def, curryLeft_pairedWedge (ContinuousLinearMap.mul ℝ ℝ), hp0, hq0,
        pairedWedge_zero_left, pairedWedge_zero_right]; simp

/-- Binomial expansion for `ContinuousAlternatingMap.wedgePow` of a sum of two `2`-forms. -/
theorem wedgePow_add (η₁ η₂ : V [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) :
    (η₁ + η₂).wedgePow k = ∑ a : Fin (k + 1), (k.choose a.val : ℝ) •
      castDeg (by omega) ((η₁.wedgePow a.val).wedge (η₂.wedgePow (k - a.val))) := by
  induction k with
  | zero =>
    ext v; rw [Fin.sum_univ_one]; simp [wedge_def, pairedWedge_apply_zero_right,
      wedgePow_zero_apply]
  | succ m ih =>
    have hmul1 : ∀ a : Fin (m + 1),
        (castDeg (by omega : 2 * a.val + 2 * (m - a.val) = 2 * m)
          ((η₁.wedgePow a.val).wedge (η₂.wedgePow (m - a.val)))).wedge η₁ =
        castDeg (by omega) ((η₁.wedgePow (a.val + 1)).wedge (η₂.wedgePow (m - a.val))) := fun a ↦ by
      ext v; have hswap : (η₂.wedgePow (m - a.val)).wedge η₁ =
          castDeg (by omega) (η₁.wedge (η₂.wedgePow (m - a.val))) := by
        ext u; rw [wedge_comm, castDeg_apply,
          show (-1 : ℝ) ^ (2 * (m - a.val) * 2) = 1 by rw [mul_comm, pow_mul]; norm_num, one_smul]
      rw [wedge_castDeg_left, wedge_assoc, hswap, wedge_castDeg_right, castDeg_apply]
      have ha := (wedge_assoc (η₁.wedgePow a.val) η₁
        (η₂.wedgePow (m - a.val)) (v ∘ Fin.cast (by omega))).symm
      rwa [← wedgePow_succ_eq_wedge] at ha
    have hmul2 : ∀ a : Fin (m + 1),
        (castDeg (by omega : 2 * a.val + 2 * (m - a.val) = 2 * m)
          ((η₁.wedgePow a.val).wedge (η₂.wedgePow (m - a.val)))).wedge η₂ =
        castDeg (by omega) ((η₁.wedgePow a.val).wedge (η₂.wedgePow (m + 1 - a.val))) := fun a ↦ by
      ext v; rw [wedge_castDeg_left, wedge_assoc, ← wedgePow_succ_eq_wedge,
        (castDeg_wedgePow (by omega : m + 1 - a.val = m - a.val + 1) η₂).symm,
        wedge_castDeg_right, castDeg_apply]; rfl
    rw [wedgePow_succ_eq_wedge, ih, wedge_add_right, ContinuousAlternatingMap.wedge_sum_left,
      ContinuousAlternatingMap.wedge_sum_left]
    simp_rw [wedge_smul_left, hmul1, hmul2]
    let term : ∀ (r : ℕ), r ≤ m + 1 → V [⋀^Fin (2 * (m + 1))]→L[ℝ] ℝ := fun r hr ↦
      castDeg (by omega) ((η₁.wedgePow r).wedge (η₂.wedgePow (m + 1 - r)))
    have hcast1 : ∀ a : Fin (m + 1),
        castDeg (by omega) ((η₁.wedgePow (a.val + 1)).wedge (η₂.wedgePow (m - a.val))) =
          term (a.val + 1) (by omega) := fun a ↦ by
      ext v; simp only [term, castDeg_apply]
      rw [← castDeg_wedgePow (by omega : m + 1 - (a.val + 1) = m - a.val) η₂,
        wedge_castDeg_right]; rfl
    simp_rw [hcast1]
    change (∑ a : Fin (m + 1), (m.choose a.val : ℝ) • term (a.val + 1) (by omega)) +
      (∑ a : Fin (m + 1), (m.choose a.val : ℝ) • term a.val (by omega)) =
      ∑ a : Fin (m + 2), ((m + 1).choose a.val : ℝ) • term a.val (by omega)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.val_last, Fin.val_zero, Fin.val_castSucc, Fin.val_succ,
      Nat.choose_self, Nat.choose_zero_right, Nat.cast_one]
    have hmid : ∑ a : Fin m, ((m + 1).choose (a.val + 1) : ℝ) • term (a.val + 1) (by omega) =
        (∑ a : Fin m, (m.choose a.val : ℝ) • term (a.val + 1) (by omega)) +
        (∑ a : Fin m, (m.choose (a.val + 1) : ℝ) • term (a.val + 1) (by omega)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [Nat.choose_succ_succ, Nat.cast_add, add_smul]
    rw [hmid]; abel

/-- Any `k`-th wedge power (`k ≥ 2`) of a rank-one `2`-form `α ∧ β` vanishes. -/
theorem wedgePow_wedge_one_one_eq_zero (α β : V [⋀^Fin 1]→L[ℝ] ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (α.wedge β).wedgePow k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  induction m with
  | zero =>
    have hbb : β.wedge β = 0 := by
      ext z; rw [fin2_eq z, ContinuousAlternatingMap.wedge_apply_one_one]; change _ = 0; ring
    have hba : β.wedge (α.wedge β) = 0 := by
      have hcomm : β.wedge α = -(α.wedge β) := by
        ext w; rw [fin2_eq w, ContinuousAlternatingMap.wedge_apply_one_one,
          neg_apply, ContinuousAlternatingMap.wedge_apply_one_one]; ring
      have h0 : (α.wedge β).wedge β = 0 := by
        ext w; rw [wedge_assoc, hbb, wedge_def, pairedWedge_zero_right]; rfl
      ext u
      have hba_u : (β.wedge (α.wedge β)) u = ((β.wedge α).wedge β) (u ∘ Fin.cast (by omega)) := by
        simpa using (wedge_assoc β α β (u ∘ Fin.cast (by omega))).symm
      rw [hba_u, hcomm, ← neg_one_smul ℝ (α.wedge β), wedge_smul_left, h0]; simp
    ext v; rw [wedgePow_succ_eq_wedge, wedgePow_one, wedge_castDeg_left, wedge_assoc, hba,
      wedge_def, pairedWedge_zero_right]; rfl
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, wedgePow_succ_eq_wedge, ih (by omega),
      wedge_def, pairedWedge_zero_left]

/-- Binomial collapse for `(η + c • α ∧ β)^m` when `η^m = 0` and `m ≥ 1`. -/
theorem wedgePow_add_rankOne_eq {m : ℕ} (hm : 1 ≤ m) (η : V [⋀^Fin 2]→L[ℝ] ℝ)
    (α β : V [⋀^Fin 1]→L[ℝ] ℝ) (c : ℝ) (hη0 : η.wedgePow m = 0) :
    (η + c • α.wedge β).wedgePow m = (m : ℝ) • c •
      castDeg (by omega : 2 + 2 * (m - 1) = 2 * m) ((α.wedge β).wedge (η.wedgePow (m - 1))) := by
  rw [wedgePow_add, Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin (m + 1))]
  · have hpow1 : (c • α.wedge β).wedgePow (m - (m - 1)) =
        castDeg (by omega : 2 = 2 * (m - (m - 1))) (c • α.wedge β) := by
      rw [← castDeg_wedgePow (by omega : 1 = m - (m - 1)), wedgePow_one, castDeg_castDeg]
    rw [show m.choose (m - 1) = m by cases m with | zero => omega | succ _ => simp, hpow1]
    ext v
    rw [smul_apply, smul_apply,
      smul_apply, castDeg_apply, castDeg_apply, wedge_castDeg_right,
      wedge_smul_right, smul_apply, wedge_comm,
      show (-1 : ℝ) ^ (2 * (m - 1) * 2) = 1 by rw [mul_comm, pow_mul]; norm_num, one_smul]
    rfl
  · intro a _ hne; by_cases ha : a.val = m
    · obtain rfl : a = Fin.last m := Fin.ext ha
      simp only [Fin.val_last, hη0, wedge_def, pairedWedge_zero_left, castDeg_zero, smul_zero]
    · have : a.val ≠ m - 1 := fun h ↦ hne (Fin.ext h)
      rw [wedgePow_smul, wedgePow_wedge_one_one_eq_zero α β (by omega), smul_zero,
        wedge_def, pairedWedge_zero_right, castDeg_zero, smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma wedge_one_apply {l : ℕ} (α : V [⋀^Fin 1]→L[ℝ] ℝ) (ψ : V [⋀^Fin l]→L[ℝ] ℝ)
    (v : Fin (1 + l) → V) :
    α.wedge ψ v = ∑ i : Fin (l + 1), (-1 : ℝ) ^ (i : ℕ) * α ![v (Fin.cast (by omega) i)] *
      ψ (fun j : Fin l ↦ v (Fin.cast (by omega) (i.succAbove j))) := by
  induction l with
  | zero =>
    rw [Fin.sum_univ_one, wedge_def, pairedWedge_apply_zero_right]
    simp only [Fin.val_zero, pow_zero, one_mul, ContinuousLinearMap.mul_apply']
    exact congrArg₂ (· * ·) (congrArg α (funext fun i ↦ by fin_cases i; rfl))
      (congrArg ψ (Subsingleton.elim _ _))
  | succ m ih =>
    let w : Fin (1 + m) → V := fun j ↦ v (Fin.cast (by omega) j.succ)
    have hcons : v = vecCons (v 0) w := funext fun i ↦ by
      cases i using Fin.cases with | zero => simp | succ _ => simp only [cons_val_succ, w]; congr 1
    have hlhs : α.wedge ψ v = (pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α ψ).curryLeft (v 0) w := by
      rw [wedge_def, curryLeft_apply_apply]; exact congrArg _ hcons
    rw [hlhs, curryLeft_pairedWedge (ContinuousLinearMap.mul ℝ ℝ)]
    have h1 : pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (α.curryLeft (v 0)) ψ (w ∘ Fin.cast (by omega)) =
        α ![v 0] * ψ (fun j : Fin (m + 1) ↦
          v (Fin.cast (by omega) ((0 : Fin (m + 2)).succAbove j))) := by
      rw [pairedWedge_apply_zero_left]
      simp only [ContinuousLinearMap.mul_apply', curryLeft_apply_apply]
      congr 1; congr 1; funext i; fin_cases i; rfl
    have h2 : pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        α (ψ.curryLeft (v 0)) w = ∑ j : Fin (m + 1), (-1 : ℝ) ^ (j : ℕ) *
          α ![v (Fin.cast (by omega) j.succ)] *
          ψ (fun k : Fin (m + 1) ↦ v (Fin.cast (by omega) (j.succ.succAbove k))) := by
      rw [← wedge_def, ih]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; rw [curryLeft_apply_apply]; congr 1; funext k
      cases k using Fin.cases with
      | zero => simp
      | succ r =>
        simp only [cons_val_succ, w]; congr 1; apply Fin.ext
        simp only [Fin.succAbove, Fin.val_cast, Fin.val_succ]
        by_cases h : r.val < j.val
        · simp [show r.castSucc < j by simp [Fin.lt_def, h]]
        · simp [show ¬ (r.castSucc < j) by simp [Fin.lt_def]; omega]
    rw [h1, h2, pow_one, neg_one_smul, ← sub_eq_add_neg]; conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, mul_neg, mul_one,
      neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]; rfl

private noncomputable def stdProdBasis (n : ℕ) : Module.Basis (Fin (2 * n)) ℝ (T𝔼 n) :=
  ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).reindex
    ((finSumFinEquiv (m := n) (n := n)).trans (finCongr (by omega : n + n = 2 * n)))

/-- Canonical coordinate volume `2n`-form `dx¹ ∧ ... ∧ dxⁿ ∧ dy¹ ∧ ... ∧ dyⁿ` on `E × E`. -/
noncomputable def coordVolumeForm (n : ℕ) : T𝔼 n [⋀^Fin (2 * n)]→L[ℝ] ℝ :=
  (stdProdBasis n).continuousDet

/-- `coordVolumeForm n` is nonzero. -/
theorem coordVolumeForm_ne_zero (n : ℕ) : coordVolumeForm n ≠ 0 := fun h0 ↦ by
  have h1 : coordVolumeForm n (stdProdBasis n) = 1 := by
    rw [coordVolumeForm, Module.Basis.continuousDet_apply, Module.Basis.det_self]
  rw [h0] at h1; exact zero_ne_one h1

/-- Any top-degree `2n`-form on `E × E` annihilated by a nonzero vector `(0, y)` vanishes. -/
theorem topForm_eq_zero_of_curryLeft_liouville_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {θ : T𝔼 n [⋀^Fin (2 * n)]→L[ℝ] ℝ} {y : 𝔼 n} (hy : y ≠ 0)
    (hcur : (castDeg (by omega : 2 * n = (2 * n - 1) + 1) θ).curryLeft (0, y) = 0) : θ = 0 := by
  have htop : θ = θ (stdProdBasis n) • coordVolumeForm n := by
    have h := (stdProdBasis n).topFormEquiv.symm_apply_apply θ
    rw [Module.Basis.topFormEquiv_apply, Module.Basis.topFormEquiv_symm_eq_smul] at h; exact h.symm
  obtain ⟨k, hk⟩ : ∃ k : Fin n, y k ≠ 0 := by
    by_contra hall; push Not at hall; exact hy (by ext i; exact hall i)
  have hdet_ne : (castDeg (by omega : 2 * n = (2 * n - 1) + 1)
      (coordVolumeForm n)).curryLeft (0, y) ≠ 0 := fun hzero ↦ by
    let z0 : Fin (2 * n) := ⟨0, by omega⟩; let idx : Fin (2 * n) := ⟨n + k.val, by omega⟩
    let σ : Equiv.Perm (Fin (2 * n)) := Equiv.swap z0 idx
    let rest : Fin (2 * n - 1) → T𝔼 n := fun j ↦ stdProdBasis n (σ (Fin.cast (by omega) j.succ))
    have hval := congrArg (fun φ ↦ φ rest) hzero
    rw [curryLeft_apply_apply, castDeg_apply, coordVolumeForm,
      Module.Basis.continuousDet_apply] at hval
    change (stdProdBasis n).det (vecCons (0, y) rest ∘ Fin.cast (by omega)) = 0 at hval
    have hswap : (vecCons (0, y) rest ∘ Fin.cast (by omega)) =
        (Function.update (stdProdBasis n) idx (0, y)) ∘ σ := funext fun i ↦ by
      by_cases hi : i = z0
      · subst hi; simp [show Fin.cast (by omega : 2 * n = (2 * n - 1) + 1) z0 = 0 from rfl,
          σ, Function.update_self]
      · have hσi : σ i ≠ idx := fun h ↦ hi (σ.injective (by simpa [σ] using h))
        let j : Fin (2 * n - 1) := ⟨i.val - 1, by omega⟩
        have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp only [Function.comp_apply,
          show Fin.cast (by omega : 2 * n = (2 * n - 1) + 1) i = j.succ from
            Fin.ext (by simp [j]; omega), cons_val_succ, rest,
          show Fin.cast (by omega : (2 * n - 1) + 1 = 2 * n) j.succ = i from
            Fin.ext (by simp [j]; omega), Function.update_of_ne hσi]
    rw [hswap, (stdProdBasis n).det.map_swap _
        (fun h ↦ by have := congrArg Fin.val h; simp [z0, idx] at this; omega),
      Module.Basis.det_apply] at hval
    have hupd : (stdProdBasis n).toMatrix (Function.update (stdProdBasis n) idx (0, y)) =
        (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ).updateCol idx
          ((stdProdBasis n).repr (0, y)) := by
      ext i j; by_cases hj : j = idx
      · subst hj; simp [Module.Basis.toMatrix_apply, updateCol_self]
      · simp [Module.Basis.toMatrix_apply, Function.update_of_ne hj, updateCol_ne hj,
          Matrix.one_apply, Finsupp.single_apply]
    rw [hupd, ← cramer_apply, cramer_eq_adjugate_mulVec, adjugate_one, one_mulVec] at hval
    let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
      (finSumFinEquiv (m := n) (n := n)).trans (finCongr (by omega))
    have hrepr : (stdProdBasis n).repr (0, y) idx = y k := by
      rw [show idx = e (Sum.inr k) from Fin.ext (by simp [idx, e]; omega), stdProdBasis,
        Module.Basis.repr_reindex_apply]
      change (((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).repr (0, y)) (e.symm (e (Sum.inr k))) = y k
      rw [Equiv.symm_apply_apply]; simp [Module.Basis.prod_repr_inr]
    rw [hrepr] at hval; exact hk (neg_eq_zero.mp hval)
  rw [htop] at hcur ⊢; rw [castDeg_smul, curryLeft_smul, smul_apply] at hcur
  rcases smul_eq_zero.mp hcur with hc | hd
  · rw [hc, zero_smul]
  · exact absurd hd hdet_ne

private lemma wedgePow_adapted_eval_aux (η : V [⋀^Fin 2]→L[ℝ] ℝ) :
    ∀ {k : ℕ} (u w : Fin k → V) (M : Matrix (Fin k) (Fin k) ℝ),
      (∀ i j, η ![u i, u j] = 0) → (∀ i j, η ![w i, w j] = 0) → (∀ i j, η ![w i, u j] = M i j) →
      η.wedgePow k (Fin.append u w ∘ Fin.cast (by omega)) =
        (-1 : ℝ) ^ (k * (k + 1) / 2) * (k.factorial : ℝ) * M.det := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ _; simp [wedgePow_zero_apply]
  | succ m ih =>
    intro u w M huu hww hwu
    let rest : Fin (2 * m + 1) → V := Fin.append (u ∘ Fin.succ) w ∘ Fin.cast (by omega)
    have hcons : (Fin.append u w ∘ Fin.cast (by omega : 2 * (m + 1) = (m + 1) + (m + 1))) =
        vecCons (u 0) rest := funext fun i ↦ by
      cases i using Fin.cases with
      | zero =>
        simp only [Function.comp_apply, cons_val_zero, Fin.append, Fin.addCases]
        split_ifs with h <;> [rfl; exact absurd (by simp) h]
      | succ j =>
        simp only [cons_val_succ, rest, Function.comp_apply, Fin.append, Fin.addCases]
        split_ifs with h1 h2 h2
        · congr 1
        · simp at h1 h2; omega
        · simp at h1 h2; omega
        · simp only [eq_rec_constant]; congr 1; exact Fin.ext (by simp)
    rw [hcons, ContinuousAlternatingMap.wedgePow_succ_apply_vecCons,
      ← ContinuousAlternatingMap.curryLeft_eq_curryLeftTopological, ← wedge_def, wedge_one_apply]
    have hrc : ∀ i : Fin (2 * m + 1), (rest ∘ Fin.cast (by omega : 1 + 2 * m = 2 * m + 1))
        (Fin.cast (by omega : 2 * m + 1 = 1 + 2 * m) i) = rest i := fun i ↦ by
      simp only [Function.comp_apply]; congr 1
    have hsplit : ∑ i : Fin (2 * m + 1), (-1 : ℝ) ^ (i : ℕ) *
        (η.curryLeft (u 0)) ![(rest ∘ Fin.cast (by omega : 1 + 2 * m = 2 * m + 1))
          (Fin.cast (by omega : 2 * m + 1 = 1 + 2 * m) i)] *
        η.wedgePow m (fun j : Fin (2 * m) ↦ (rest ∘ Fin.cast (by omega : 1 + 2 * m = 2 * m + 1))
          (Fin.cast (by omega : 2 * m + 1 = 1 + 2 * m) (i.succAbove j))) =
        ∑ b : Fin (m + 1), (-1 : ℝ) ^ (m + b.val) * (-M b 0) *
          ((-1 : ℝ) ^ (m * (m + 1) / 2) * (m.factorial : ℝ) *
            (M.submatrix b.succAbove Fin.succ).det) := by
      simp_rw [hrc]
      let e : Fin m ⊕ Fin (m + 1) ≃ Fin (2 * m + 1) :=
        (finSumFinEquiv (m := m) (n := m + 1)).trans (finCongr (by omega))
      rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
      have h0 : ∑ a : Fin m, (-1 : ℝ) ^ (e (Sum.inl a) : ℕ) *
          (η.curryLeft (u 0)) ![rest (e (Sum.inl a))] *
          η.wedgePow m (fun j : Fin (2 * m) ↦ rest ((e (Sum.inl a)).succAbove j)) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by
          rw [show rest (e (Sum.inl a)) = u a.succ by
              simp [e, rest, Fin.append, Fin.addCases, a.isLt],
            curryLeft_apply_apply,
            show η (vecCons (u 0) ![u a.succ]) = 0 from huu 0 a.succ, mul_zero, zero_mul]
      rw [h0, zero_add]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hev : (e (Sum.inr b) : ℕ) = m + b.val := by simp [e]
      have hwu0 : (η.curryLeft (u 0)) ![w b] = -M b 0 := by
        rw [curryLeft_apply_apply, show vecCons (u 0) ![w b] =
          ![w b, u 0] ∘ Equiv.swap (0 : Fin 2) 1
          from funext fun i ↦ by fin_cases i <;> rfl]
        change η.toAlternatingMap (![w b, u 0] ∘ Equiv.swap (0 : Fin 2) 1) = -M b 0
        rw [η.toAlternatingMap.map_swap ![w b, u 0] (i := 0) (j := 1) (by decide)]
        exact congrArg Neg.neg (hwu b 0)
      have hsub : (fun j : Fin (2 * m) ↦ rest ((e (Sum.inr b)).succAbove j)) =
          Fin.append (u ∘ Fin.succ) (w ∘ b.succAbove) ∘ Fin.cast (by omega) := funext fun j ↦ by
        by_cases hj : j.val < m
        · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hev]; omega)]
          simp only [rest, Function.comp_apply, Fin.append, Fin.addCases, Fin.val_cast,
            Fin.val_castSucc, hj, ↓reduceDIte]; congr 1
        · by_cases hjb : j.val < m + b.val
          · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hev]; omega)]
            simp only [rest, Function.comp_apply, Fin.append, Fin.addCases, Fin.val_cast,
              Fin.val_castSucc, hj, ↓reduceDIte, eq_rec_constant]
            congr 1; apply Fin.ext
            rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]; simp
          · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hev]; omega)]
            simp only [rest, Function.comp_apply, Fin.append, Fin.addCases, Fin.val_cast,
              Fin.val_succ, hj, ↓reduceDIte, show ¬ (j.val + 1 < m) by omega, eq_rec_constant]
            congr 1; apply Fin.ext
            rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; simp; omega
      rw [hev, show rest (e (Sum.inr b)) = w b by
          simp [e, rest, Fin.append, Fin.addCases, show ¬ (m + b.val < m) by omega],
        hwu0, hsub, ih (u ∘ Fin.succ) (w ∘ b.succAbove) (M.submatrix b.succAbove Fin.succ)
          (fun _ _ ↦ huu _ _) (fun _ _ ↦ hww _ _) (fun _ _ ↦ hwu _ _)]
    rw [hsplit, show (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) by
        rw [show (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) by ring,
          Nat.add_mul_div_left _ _ (by norm_num)],
      pow_add, Nat.factorial_succ, Nat.cast_mul, det_succ_column_zero M]
    have hpull : ∑ b : Fin (m + 1), (-1 : ℝ) ^ (m + b.val) * (-M b 0) *
        ((-1 : ℝ) ^ (m * (m + 1) / 2) * (m.factorial : ℝ) *
          (M.submatrix b.succAbove Fin.succ).det) =
        (-1 : ℝ) ^ (m * (m + 1) / 2) * (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) *
          ∑ b : Fin (m + 1), (-1 : ℝ) ^ (b : ℕ) * M b 0 *
            (M.submatrix b.succAbove Fin.succ).det := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by rw [pow_add, pow_succ]; ring
    rw [hpull]; push_cast; ring

/-- **Determinant--Wedge Power Formula for Adapted Two-Forms.** -/
theorem wedgePow_adaptedTwoForm_eq_det_smul (F : 𝔼 n → 𝔼 n → ℝ) (B : 𝔼 n →L[ℝ] 𝔼 n →L[ℝ] ℝ)
    (x y : 𝔼 n) :
    (((-1 : ℝ) ^ (n * (n + 1) / 2)) / (n.factorial : ℝ)) • (adaptedTwoForm F B x y).wedgePow n =
      (of fun i j : Fin n ↦
        B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))).det •
        coordVolumeForm n := by
  let u : Fin n → T𝔼 n := fun i ↦ horizLift F x y (stdVec i)
  let w : Fin n → T𝔼 n := fun i ↦ vertLift (stdVec i)
  let b_adapt : Fin (2 * n) → T𝔼 n := Fin.append u w ∘ Fin.cast (by omega)
  have hdet_adapt : (stdProdBasis n).det b_adapt = 1 := by
    rw [Module.Basis.det_apply]
    let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
      (finSumFinEquiv (m := n) (n := n)).trans (finCongr (by omega))
    rw [← det_reindex_self e.symm]
    have hrepr : ∀ (p : T𝔼 n) (s : Fin n ⊕ Fin n),
        (stdProdBasis n).repr p (e s) = match s with | Sum.inl i => p.1 i | Sum.inr i => p.2 i := by
      intro p s; rw [stdProdBasis, Module.Basis.repr_reindex_apply]
      change (((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).repr p) (e.symm (e s)) = _
      rw [Equiv.symm_apply_apply]
      rcases s with i | i <;> simp [Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr]
    have hblk : reindex e.symm e.symm ((stdProdBasis n).toMatrix b_adapt) =
        fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0
          (of fun i j : Fin n ↦ -(nonlinearConn F x y (stdVec j) i)) 1 := by
      ext a b; simp only [reindex_apply, Equiv.symm_symm, submatrix_apply,
        Module.Basis.toMatrix_apply, hrepr]
      rcases a with i | i <;> rcases b with j | j
      · rw [show b_adapt (e (Sum.inl j)) = u j by
          simp [b_adapt, e, Fin.append, Fin.addCases, j.isLt]]
        simp [u, horizLift_apply, stdVec, EuclideanSpace.single, Matrix.one_apply]
      · rw [show b_adapt (e (Sum.inr j)) = w j by simp [b_adapt, e, Fin.append, Fin.addCases]]
        simp [w, vertLift_apply]
      · rw [show b_adapt (e (Sum.inl j)) = u j by
          simp [b_adapt, e, Fin.append, Fin.addCases, j.isLt]]
        simp [u, horizLift_apply]
      · rw [show b_adapt (e (Sum.inr j)) = w j by simp [b_adapt, e, Fin.append, Fin.addCases]]
        simp [w, vertLift_apply, stdVec, EuclideanSpace.single, Matrix.one_apply]
    rw [hblk, det_fromBlocks_zero₁₂, det_one, one_mul]
  have heval := wedgePow_adapted_eval_aux (adaptedTwoForm F B x y) u w
    (of fun i j ↦ B (stdVec i) (stdVec j))
    (fun _ _ ↦ by simp [u, horizLift_apply, vertCovector, horizProj])
    (fun _ _ ↦ by simp [w, vertLift_apply])
    (fun _ _ ↦ by simp [u, w, horizLift_apply, vertLift_apply, vertCovector, horizProj])
  have htop : (adaptedTwoForm F B x y).wedgePow n =
      ((adaptedTwoForm F B x y).wedgePow n (stdProdBasis n)) • coordVolumeForm n := by
    have h := (stdProdBasis n).topFormEquiv.symm_apply_apply ((adaptedTwoForm F B x y).wedgePow n)
    rw [Module.Basis.topFormEquiv_apply, Module.Basis.topFormEquiv_symm_eq_smul] at h; exact h.symm
  have hcoeff : (adaptedTwoForm F B x y).wedgePow n (stdProdBasis n) =
      (-1 : ℝ) ^ (n * (n + 1) / 2) * (n.factorial : ℝ) *
        (of fun i j : Fin n ↦ B (stdVec i) (stdVec j)).det := by
    have h := congrArg (fun φ ↦ φ b_adapt) htop
    rw [heval, smul_apply, coordVolumeForm,
      Module.Basis.continuousDet_apply, hdet_adapt, smul_eq_mul, mul_one] at h; exact h.symm
  rw [htop, hcoeff, smul_smul]; congr 1
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]; rw [← pow_mul, mul_comm (n * (n + 1) / 2) 2, pow_mul]; norm_num

end AdaptedExteriorAlgebra

/-! ### 2. Hilbert, Symplectic, and Contact Volume Forms -/

section HilbertAndVolumeForms

variable {n : ℕ}

/-- Hilbert `1`-form `d_J F = (∂F/∂y^i) dx^i` on `E × E`. -/
noncomputable def hilbertOneForm (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) : T𝔼 n [⋀^Fin 1]→L[ℝ] ℝ :=
  semiBasicOneForm (fderiv ℝ (F x) y)

@[simp] theorem hilbertOneForm_apply (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) (v : T𝔼 n) :
    hilbertOneForm F x y ![v] = fderiv ℝ (F x) y v.1 := by
  simp [hilbertOneForm, semiBasicOneForm, oneFormOfCLM_apply, horizProj]

/-- Hilbert `2`-form `dd_J F` on `E × E`. -/
noncomputable def hilbertTwoForm (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) : T𝔼 n [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv (fun p ↦ hilbertOneForm F p.1 p.2) (x, y)

/-- Unfolding lemma for `FinslerGeometry.hilbertTwoForm`. -/
theorem hilbertTwoForm_def (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    hilbertTwoForm F x y = extDeriv (fun p ↦ hilbertOneForm F p.1 p.2) (x, y) := by
  rw [hilbertTwoForm]

/-- Canonical `1`-form `d_J (1/2 F²) = F • d_J F` on `E × E`. -/
noncomputable def halfSqOneForm (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) : T𝔼 n [⋀^Fin 1]→L[ℝ] ℝ :=
  F x y • hilbertOneForm F x y

@[simp] theorem halfSqOneForm_apply (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) (v : T𝔼 n) :
    halfSqOneForm F x y ![v] = F x y * fderiv ℝ (F x) y v.1 := by simp [halfSqOneForm, smul_eq_mul]

/-- Symplectic `2`-form `d(F • d_J F) = d(d_J (1/2 F²))` on `E × E`. -/
noncomputable def symplecticTwoForm (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) : T𝔼 n [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv (fun p ↦ halfSqOneForm F p.1 p.2) (x, y)

/-- Contact volume `(2n - 1)`-form `Ω_F = (-1)^((n-1)(n-2)/2) / (n-1)! • d_J F ∧ (dd_J F)^(n-1)`. -/
noncomputable def contactVolumeForm (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    T𝔼 n [⋀^Fin (2 * n - 1)]→L[ℝ] ℝ :=
  if _ : 1 ≤ n then
    (((-1 : ℝ) ^ ((n - 1) * (n - 2) / 2)) / ((n - 1).factorial : ℝ)) •
      castDeg (by omega : 1 + 2 * (n - 1) = 2 * n - 1)
        ((hilbertOneForm F x y).wedge ((hilbertTwoForm F x y).wedgePow (n - 1)))
  else 0

/-- Unfolding lemma for `FinslerGeometry.contactVolumeForm` when `1 ≤ n`. -/
theorem contactVolumeForm_def (hn : 1 ≤ n) (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    contactVolumeForm F x y =
      (((-1 : ℝ) ^ ((n - 1) * (n - 2) / 2)) / ((n - 1).factorial : ℝ)) •
        castDeg (by omega : 1 + 2 * (n - 1) = 2 * n - 1)
          ((hilbertOneForm F x y).wedge ((hilbertTwoForm F x y).wedgePow (n - 1))) := by
  simp [contactVolumeForm, hn]

/-- Symplectic volume `2n`-form `Ω'_F = (-1)^(n(n+1)/2) / n! • (symplecticTwoForm F x y)^(∧ n)`. -/
noncomputable def symplecticVolumeForm (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) :
    T𝔼 n [⋀^Fin (2 * n)]→L[ℝ] ℝ :=
  (((-1 : ℝ) ^ (n * (n + 1) / 2)) / (n.factorial : ℝ)) • (symplecticTwoForm F x y).wedgePow n

private noncomputable abbrev dFormF (F : 𝔼 n → 𝔼 n → ℝ) (x y : 𝔼 n) : T𝔼 n [⋀^Fin 1]→L[ℝ] ℝ :=
  extDeriv (fun p ↦ constOfIsEmpty ℝ (T𝔼 n) (Fin 0) (F p.1 p.2)) (x, y)

private lemma hasFDerivAt_prod_left (x y : 𝔼 n) :
    HasFDerivAt (fun z : 𝔼 n ↦ (z, y)) (inl ℝ (𝔼 n) (𝔼 n)) x :=
  (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)

private lemma hasFDerivAt_prod_right (x y : 𝔼 n) :
    HasFDerivAt (fun w : 𝔼 n ↦ (x, w)) (inr ℝ (𝔼 n) (𝔼 n)) y :=
  (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)

variable {F : 𝔼 n → 𝔼 n → ℝ} {U : Set (𝔼 n)} {x y : 𝔼 n}

private lemma contDiffAt_uncurry_F (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) : ContDiffAt ℝ ∞ (Function.uncurry F) (x, y) :=
  hF.1.contDiffAt ((hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩)

private lemma fderiv_F_eq_comp_inr (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) :
    fderiv ℝ (F x) y = (fderiv ℝ (Function.uncurry F) (x, y)).comp (inr ℝ (𝔼 n) (𝔼 n)) :=
  (((contDiffAt_uncurry_F hU hF hx hy).differentiableAt (by simp)).hasFDerivAt.comp y
    (hasFDerivAt_prod_right x y)).fderiv

/-- Smoothness of the Hilbert `1`-form on the slit tangent bundle `U ×ˢ {0}ᶜ`. -/
theorem contDiffAt_hilbertOneForm (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : T𝔼 n ↦ hilbertOneForm F p.1 p.2) (x, y) := by
  let L : (T𝔼 n →L[ℝ] ℝ) →L[ℝ] (T𝔼 n [⋀^Fin 1]→L[ℝ] ℝ) :=
    (oneFormOfCLML _).comp ((compL ℝ _ _ ℝ).flip ((inr ℝ (𝔼 n) _).comp (horizProj n)))
  refine (L.contDiff.contDiffAt.comp (x, y)
    ((contDiffAt_uncurry_F hU hF hx hy).fderiv_right (m := ∞) (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
  ext v; rw [fin1_eq v, hilbertOneForm_apply, fderiv_F_eq_comp_inr hU hF hp.1 hp.2]
  simp [L, oneFormOfCLML, oneFormOfCLM_apply, horizProj]

private lemma contDiffAt_uncurry_halfSq (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) : ContDiffAt ℝ ∞ (fun p : T𝔼 n ↦ halfSq (F p.1) p.2) (x, y) :=
  (contDiffAt_const (c := (1 / 2 : ℝ))).mul ((contDiffAt_uncurry_F hU hF hx hy).pow 2)

/-- Euler homogeneity identity for a Minkowski norm: `DF₀(y)(y) = F₀(y)`. -/
theorem fderiv_F_apply_self {F₀ : 𝔼 n → ℝ} (hF₀ : IsMinkowskiNorm F₀) (hy : y ≠ 0) :
    fderiv ℝ F₀ y y = F₀ y :=
  euler_homog_one ((hF₀.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt
    (by simp)) fun t ht ↦ by simpa using hF₀.2.2.2.1 (Set.mem_compl_singleton_iff.mpr hy) ht

private lemma dFormF_liouville (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) : dFormF F x y ![liouvilleVector x y] = F x y := by
  rw [dFormF, extDeriv_constOfIsEmpty_apply (fun p : T𝔼 n ↦ F p.1 p.2)]
  change fderiv ℝ (Function.uncurry F) (x, y) (liouvilleVector x y) = F x y
  simpa [liouvilleVector] using (DFunLike.congr_fun (fderiv_F_eq_comp_inr hU hF hx hy) y).symm.trans
    (fderiv_F_apply_self (hF.2 x hx) hy)

/-- Chain rule for `halfSq F₀`: `D(1/2 F₀²)(y) = F₀(y) • DF₀(y)`. -/
theorem fderiv_halfSq_eq_mul_fderiv_F {F₀ : 𝔼 n → ℝ} (hF₀ : IsMinkowskiNorm F₀) (hy : y ≠ 0) :
    fderiv ℝ (halfSq F₀) y = F₀ y • fderiv ℝ F₀ y := by
  have hd := (hF₀.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt
    (by simp)
  have h := ((hd.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).fderiv
  ext v; change fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * F₀ z ^ 2) y v = _
  rw [DFunLike.congr_fun h v]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, pow_one]; ring

/-- Decomposition of the symplectic `2`-form: `d(F • d_J F) = F • dd_J F + dF ∧ d_J F`. -/
theorem symplecticTwoForm_eq (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) :
    symplecticTwoForm F x y = F x y • hilbertTwoForm F x y +
      (extDeriv (fun p ↦ constOfIsEmpty ℝ (T𝔼 n) (Fin 0) (F p.1 p.2))
        (x, y)).wedge (hilbertOneForm F x y) := by
  have hsm : (fun p : T𝔼 n ↦ halfSqOneForm F p.1 p.2) =
      (Function.uncurry F) • (fun p ↦ hilbertOneForm F p.1 p.2) := rfl
  rw [symplecticTwoForm, hsm, TauCeti.extDeriv_function_smul
    ((contDiffAt_uncurry_F hU hF hx hy).differentiableAt (by simp))
    ((contDiffAt_hilbertOneForm hU hF hx hy).differentiableAt (by simp))]
  ext v; rw [fin2_eq v, add_apply, add_apply,
    smul_apply, smul_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair,
    ContinuousAlternatingMap.wedge_apply_one_one,
    extDeriv_constOfIsEmpty_apply (fun p : T𝔼 n ↦ F p.1 p.2),
    extDeriv_constOfIsEmpty_apply (fun p : T𝔼 n ↦ F p.1 p.2)]
  simp only [hilbertTwoForm, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, Function.uncurry]
  rw [show (fun _ : Fin 1 ↦ v 1) = ![v 1] from funext fun i ↦ by fin_cases i; rfl,
    show (fun _ : Fin 1 ↦ v 0) = ![v 0] from funext fun i ↦ by fin_cases i; rfl]; rfl

/-- Vertical second derivative of `1/2 F²` recovers the fundamental tensor `g_{ij}`. -/
theorem fderiv2_halfSq_vert (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) (w u : 𝔼 n) :
    fderiv ℝ (fderiv ℝ (fun p : T𝔼 n ↦ halfSq (F p.1) p.2)) (x, y) (0, w) (0, u) =
      fundamentalTensor (F x) y w u := by
  let L : T𝔼 n → ℝ := fun p ↦ halfSq (F p.1) p.2
  have hL_fd := ((contDiffAt_uncurry_halfSq hU hF hx hy).fderiv_right
    (m := 1) (by simp)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (halfSq (F x)) z) y :=
    (((contDiffOn_const.mul ((hF.2 x hx).contDiffOn.pow 2)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).fderiv_right (m := 1) (by simp)).differentiableAt
      (by simp)
  have heq : (fun z ↦ fderiv ℝ (halfSq (F x)) z u) =ᶠ[𝓝 y] fun z ↦ fderiv ℝ L (x, z) (0, u) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    exact DFunLike.congr_fun (((contDiffAt_uncurry_halfSq hU hF hx hz).differentiableAt
      (by simp)).hasFDerivAt.comp z (hasFDerivAt_prod_right x z)).fderiv u
  have h1 := (((ContinuousLinearMap.apply ℝ ℝ ((0 : 𝔼 n), u)).hasFDerivAt.comp (x, y)
    hL_fd.hasFDerivAt).comp y (hasFDerivAt_prod_right x y)).fderiv
  have h2 := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp y hd2.hasFDerivAt).fderiv
  exact DFunLike.congr_fun (h1.symm.trans (heq.fderiv_eq.symm.trans h2)) w

/-- Coordinate-free adapted representation of the symplectic `2`-form:
`symplecticTwoForm F x y = adaptedTwoForm F (fundamentalTensor (F x) y) x y`. -/
theorem symplecticTwoForm_eq_adaptedTwoForm (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) :
    symplecticTwoForm F x y = adaptedTwoForm F (fundamentalTensor (F x) y) x y := by
  let L : T𝔼 n → ℝ := fun p ↦ halfSq (F p.1) p.2
  have hL_cd := contDiffAt_uncurry_halfSq hU hF hx hy
  have hL_fd := (hL_cd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hhs_diff : DifferentiableAt ℝ (fun p : T𝔼 n ↦ halfSqOneForm F p.1 p.2) (x, y) :=
    ((contDiffAt_uncurry_F hU hF hx hy).differentiableAt (by simp)).smul
      ((contDiffAt_hilbertOneForm hU hF hx hy).differentiableAt (by simp))
  have hd2 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (halfSq (F x)) z) y :=
    (((contDiffOn_const.mul ((hF.2 x hx).contDiffOn.pow 2)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).fderiv_right (m := 1) (by simp)).differentiableAt
      (by simp)
  have hL2 : ∀ (a : T𝔼 n) (u : 𝔼 n),
      fderiv ℝ (fun p : T𝔼 n ↦ halfSqOneForm F p.1 p.2 ![(u, 0)]) (x, y) a =
        fderiv ℝ (fderiv ℝ L) (x, y) a (0, u) := fun a u ↦ by
    have heq : (fun p : T𝔼 n ↦ halfSqOneForm F p.1 p.2 ![(u, 0)]) =ᶠ[𝓝 (x, y)]
        fun p ↦ fderiv ℝ L p (0, u) := by
      filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds ⟨hx, hy⟩] with p hp
      have h1 := DFunLike.congr_fun (((contDiffAt_uncurry_halfSq hU hF hp.1 hp.2).differentiableAt
        (by simp)).hasFDerivAt.comp p.2 (hasFDerivAt_prod_right p.1 p.2)).fderiv u
      change fderiv ℝ (halfSq (F p.1)) p.2 u = fderiv ℝ L p (0, u) at h1
      rw [fderiv_halfSq_eq_mul_fderiv_F (hF.2 p.1 hp.1) hp.2] at h1
      simpa [halfSqOneForm_apply, smul_eq_mul] using h1
    rw [heq.fderiv_eq]
    exact DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ ((0 : 𝔼 n), u)).hasFDerivAt.comp
      (x, y) hL_fd.hasFDerivAt).fderiv) a
  have hhoriz : ∀ a b : 𝔼 n, fderiv ℝ (fderiv ℝ L) (x, y) (a, 0) (0, b) =
      fundamentalTensor (F x) y b (nonlinearConn F x y a) +
        fderiv ℝ (halfSq (F x)) y (berwaldConn F x y b a) := by
    intro a b; rw [(hL_cd.isSymmSndFDerivAt (by simp)).eq]
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ (a, (0 : 𝔼 n))).hasFDerivAt.comp
      (x, y) hL_fd.hasFDerivAt).comp y (hasFDerivAt_prod_right x y)
    have heq : (fun w ↦ fderiv ℝ L (x, w) (a, 0)) =ᶠ[𝓝 y]
        fun w ↦ fderiv ℝ (halfSq (F x)) w (nonlinearConn F x w a) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with w hw
      have hc := DFunLike.congr_fun (((contDiffAt_uncurry_halfSq hU hF hx hw).differentiableAt
        (by simp)).hasFDerivAt.comp x (hasFDerivAt_prod_left x w)).fderiv a
      exact hc.symm.trans (sub_eq_zero.mp (horizDeriv_halfSq_eq_zero hU hF hx hw a))
    have hN := ((hF.contDiffOn_nonlinearConn hU hx).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
    have hprod := hd2.hasFDerivAt.clm_apply
      ((ContinuousLinearMap.apply ℝ (𝔼 n) a).hasFDerivAt.comp y hN.hasFDerivAt)
    have hres := DFunLike.congr_fun (h1.fderiv.symm.trans (heq.fderiv_eq.trans hprod.fderiv)) b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.inr_apply, add_apply, ContinuousLinearMap.flip_apply] at hres
    rw [hres, add_comm]; rfl
  ext v; rw [fin2_eq v, symplecticTwoForm,
    TauCeti.extDeriv_apply_pair_of_differentiableAt hhs_diff, adaptedTwoForm_apply]
  have hconv : ∀ p q : T𝔼 n,
      fderiv ℝ (fun r : T𝔼 n ↦ halfSqOneForm F r.1 r.2 fun _ ↦ q) (x, y) p =
        fderiv ℝ (fderiv ℝ L) (x, y) (p.1, 0) (0, q.1) + fundamentalTensor (F x) y p.2 q.1 := by
    intro p q
    have : (fun r : T𝔼 n ↦ halfSqOneForm F r.1 r.2 fun _ ↦ q) =
        fun r ↦ halfSqOneForm F r.1 r.2 ![(q.1, 0)] := funext fun r ↦ by
      rw [show (fun _ : Fin 1 ↦ q) = ![q] from funext fun i ↦ by fin_cases i; rfl,
        halfSqOneForm_apply, halfSqOneForm_apply]
    rw [this, hL2 p q.1]; conv_lhs => rw [show p = (p.1, 0) + (0, p.2) by ext <;> simp]
    rw [map_add, add_apply, fderiv2_halfSq_vert hU hF hx hy]
  rw [hconv (v 0) (v 1), hconv (v 1) (v 0), hhoriz (v 0).1 (v 1).1, hhoriz (v 1).1 (v 0).1,
    hF.berwaldConn_symm hU hx hy (v 0).1 (v 1).1,
    (hF.2 x hx).fundamentalTensor_symm hy (v 1).1 (nonlinearConn F x y (v 0).1),
    (hF.2 x hx).fundamentalTensor_symm hy (v 0).1 (nonlinearConn F x y (v 1).1)]
  simp [vertCovector, horizProj, map_add]; ring

/-- Adapted representation of the Hilbert `2`-form:
`hilbertTwoForm F x y = adaptedTwoForm F ((F x y)⁻¹ • angularTensor (F x) y) x y`. -/
theorem hilbertTwoForm_eq_adaptedTwoForm (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) :
    hilbertTwoForm F x y = adaptedTwoForm F ((F x y)⁻¹ • angularTensor (F x) y) x y := by
  have hFne : F x y ≠ 0 := ne_of_gt ((hF.2 x hx).2.2.1 y hy)
  have hdF_val : ∀ v : T𝔼 n,
      fderiv ℝ (Function.uncurry F) (x, y) v = fderiv ℝ (F x) y (vertCovector F x y v) := by
    intro v; have hFd := (contDiffAt_uncurry_F hU hF hx hy).differentiableAt (by simp)
    rw [show v = (v.1, 0) + (0, v.2) by ext <;> simp, map_add]
    have h1 : fderiv ℝ (Function.uncurry F) (x, y) (v.1, 0) =
        fderiv ℝ (F x) y (nonlinearConn F x y v.1) := by
      have hhor := sub_eq_zero.mp (horizDeriv_halfSq_eq_zero hU hF hx hy v.1)
      have hL1 := DFunLike.congr_fun
        ((((hFd.hasFDerivAt.comp x (hasFDerivAt_prod_left x y)).pow 2).const_mul
          (1 / 2 : ℝ)).fderiv) v.1
      change fderiv ℝ (fun z ↦ halfSq (F z) y) x v.1 = _ at hL1
      rw [hL1, fderiv_halfSq_eq_mul_fderiv_F (hF.2 x hx) hy] at hhor
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        Function.comp_apply, Function.uncurry, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub,
        pow_one] at hhor
      exact mul_left_cancel₀ hFne (by linarith)
    rw [h1, show fderiv ℝ (Function.uncurry F) (x, y) (0, v.2) = fderiv ℝ (F x) y v.2 by
      rw [fderiv_F_eq_comp_inr hU hF hx hy]; rfl]
    simp [vertCovector, horizProj, map_add, add_comm]
  have hsym := symplecticTwoForm_eq hU hF hx hy
  rw [symplecticTwoForm_eq_adaptedTwoForm hU hF hx hy] at hsym
  apply smul_right_injective _ hFne; dsimp only
  rw [adaptedTwoForm_smul, smul_smul, mul_inv_cancel₀ hFne, one_smul]
  ext v; have hv := fin2_eq v; have hev := congrArg (fun φ ↦ φ v) hsym
  rw [hv, adaptedTwoForm_apply, add_apply,
    smul_apply, ContinuousAlternatingMap.wedge_apply_one_one,
    extDeriv_constOfIsEmpty_apply (fun p : T𝔼 n ↦ F p.1 p.2),
    extDeriv_constOfIsEmpty_apply (fun p : T𝔼 n ↦ F p.1 p.2)] at hev
  change _ = F x y • hilbertTwoForm F x y ![v 0, v 1] +
    (fderiv ℝ (Function.uncurry F) (x, y) (v 0) * hilbertOneForm F x y ![v 1] -
      fderiv ℝ (Function.uncurry F) (x, y) (v 1) * hilbertOneForm F x y ![v 0]) at hev
  simp only [hilbertOneForm_apply, hdF_val, smul_eq_mul] at hev
  rw [hv, smul_apply, adaptedTwoForm_apply,
    angularTensor_apply, angularTensor_apply, smul_eq_mul]
  have hself : ∀ u, fundamentalTensor (F x) y y u = F x y * fderiv ℝ (F x) y u := fun u ↦ by
    rw [(hF.2 x hx).fundamentalTensor_apply_self_left hy,
      fderiv_halfSq_eq_mul_fderiv_F (hF.2 x hx) hy]; rfl
  simp only [hself, show ∀ a b : ℝ, (F x y ^ 2)⁻¹ * (F x y * a * (F x y * b)) = a * b from
    fun a b ↦ by field_simp [hFne]]; linarith

/-- The symplectic volume form equals `det(g_{ij}) • coordVolumeForm n`. -/
theorem symplecticVolumeForm_eq_det_mul (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hx : x ∈ U) (hy : y ≠ 0) :
    symplecticVolumeForm F x y = (fundamentalMatrix (F x) y).det • coordVolumeForm n := by
  rw [symplecticVolumeForm, symplecticTwoForm_eq_adaptedTwoForm hU hF hx hy,
    wedgePow_adaptedTwoForm_eq_det_smul, fundamentalMatrix_def]

/-- Top wedge power of an adapted `2`-form vanishes if its bilinear form annihilates `y ≠ 0`. -/
theorem adaptedTwoForm_wedgePow_eq_zero_of_apply_self (F : 𝔼 n → 𝔼 n → ℝ)
    (B : 𝔼 n →L[ℝ] 𝔼 n →L[ℝ] ℝ) (hy : y ≠ 0) (hBy : ∀ u, B u y = 0) :
    (adaptedTwoForm F B x y).wedgePow n = 0 := by
  have hdet0 : (of fun i j : Fin n ↦ B (stdVec i) (stdVec j)).det = 0 :=
    exists_mulVec_eq_zero_iff.mp
      ⟨fun i ↦ y i, fun h ↦ hy (by ext i; exact congrFun h i), mat_mulVec_self_eq_zero hBy⟩
  have h := wedgePow_adaptedTwoForm_eq_det_smul F B x y; rw [hdet0, zero_smul] at h
  exact (smul_eq_zero.mp h).resolve_left
    (div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))

/-- **Exact Symplectic--Contact Volume Form Relation.** For every `n ≥ 1`,
`Ω'_F = - F^(n - 1) • (dF ∧ Ω_F)` (the sign is `-1` for all `n ≥ 1`, never `(-1)^(n - 1)`). -/
theorem symplecticVolumeForm_eq_neg_wedge_contactVolumeForm (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hn : 1 ≤ n) (hx : x ∈ U) (hy : y ≠ 0) :
    symplecticVolumeForm F x y =
      -(F x y ^ (n - 1)) • castDeg (by omega : 1 + (2 * n - 1) = 2 * n)
        ((extDeriv (fun p ↦ constOfIsEmpty ℝ (T𝔼 n) (Fin 0) (F p.1 p.2))
          (x, y)).wedge (contactVolumeForm F x y)) := by
  have hh0 : (F x y • hilbertTwoForm F x y).wedgePow n = 0 := by
    rw [wedgePow_smul, hilbertTwoForm_eq_adaptedTwoForm hU hF hx hy,
      adaptedTwoForm_wedgePow_eq_zero_of_apply_self F _ hy
        (fun u ↦ by simp [(hF.2 x hx).angularTensor_apply_self_right hy u]), smul_zero]
  rw [symplecticVolumeForm, symplecticTwoForm_eq hU hF hx hy,
    show (dFormF F x y).wedge (hilbertOneForm F x y) =
      (1 : ℝ) • (dFormF F x y).wedge (hilbertOneForm F x y) by simp,
    wedgePow_add_rankOne_eq hn _ (dFormF F x y) (hilbertOneForm F x y) 1 hh0, one_smul,
    wedgePow_smul, wedge_smul_right, castDeg_smul, contactVolumeForm]
  simp only [hn, ↓reduceDIte, wedge_smul_right, castDeg_smul, smul_smul]
  rw [show castDeg (by omega : 2 + 2 * (n - 1) = 2 * n)
        (((dFormF F x y).wedge (hilbertOneForm F x y)).wedge
          ((hilbertTwoForm F x y).wedgePow (n - 1))) =
      castDeg (by omega : 1 + (2 * n - 1) = 2 * n) ((dFormF F x y).wedge
        (castDeg (by omega : 1 + 2 * (n - 1) = 2 * n - 1)
          ((hilbertOneForm F x y).wedge ((hilbertTwoForm F x y).wedgePow (n - 1))))) by
      ext v; rw [castDeg_apply, castDeg_apply, wedge_castDeg_right, wedge_assoc]; rfl]
  congr 1; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmf0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  simp only [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 by omega, neg_one_pow_tri_succ,
    Nat.factorial_succ, Nat.cast_mul, show m + 1 - 2 = m - 1 by omega]; field_simp [hm1, hmf0]

/-- Contraction relation: `Ω_F = - F^(-n) • i_C Ω'_F` for every `n ≥ 1`. -/
theorem contactVolumeForm_eq_neg_inv_pow_curryLeft_symplecticVolumeForm (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hn : 1 ≤ n) (hx : x ∈ U) (hy : y ≠ 0) :
    contactVolumeForm F x y = -((F x y ^ n)⁻¹) •
      (castDeg (by omega : 2 * n = (2 * n - 1) + 1) (symplecticVolumeForm F x y)).curryLeft
        (liouvilleVector x y) := by
  have hFne : F x y ≠ 0 := ne_of_gt ((hF.2 x hx).2.2.1 y hy)
  have hcur : ∀ m (hm : 2 * n - 1 = m + 1),
      (castDeg hm (contactVolumeForm F x y)).curryLeft (liouvilleVector x y) = 0 := fun m hm ↦ by
    rw [contactVolumeForm]; simp only [hn, ↓reduceDIte]
    rw [castDeg_smul, curryLeft_smul, smul_apply, castDeg_castDeg]
    obtain rfl : m = 2 * (n - 1) := by omega
    rw [curryLeft_wedge_one _ _ _ (curryLeft_wedgePow_eq_zero _ _ fun w ↦ by
      rw [hilbertTwoForm_eq_adaptedTwoForm hU hF hx hy, adaptedTwoForm_apply]
      simp [liouvilleVector, vertCovector, horizProj,
        (hF.2 x hx).angularTensor_apply_self_left hy])]
    simp [liouvilleVector]
  rw [symplecticVolumeForm_eq_neg_wedge_contactVolumeForm hU hF hn hx hy, castDeg_smul,
    curryLeft_smul, smul_apply, smul_smul, castDeg_castDeg,
    curryLeft_wedge_one (dFormF F x y) (contactVolumeForm F x y) (liouvilleVector x y) hcur,
    dFormF_liouville hU hF hx hy, smul_smul]
  have hp : F x y ^ (n - 1) * F x y = F x y ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [show -((F x y ^ n)⁻¹) * -(F x y ^ (n - 1)) * F x y = 1 by field_simp [hFne]; linarith [hp],
    one_smul]

/-- **Dimension-3 Sign Counterexample.** For the Euclidean metric on `ℝ³`, `(-1)^(3 - 1) = +1`
yields the opposite sign to the exact identity `Ω'_F = - F^(n - 1) • (dF ∧ Ω_F)`. -/
theorem contactVolumeForm_dim_three_sign_counterexample :
    let F : 𝔼 3 → 𝔼 3 → ℝ := fun _ y ↦ ‖y‖
    let x : 𝔼 3 := 0; let y : 𝔼 3 := EuclideanSpace.single 0 (1 : ℝ)
    symplecticVolumeForm F x y ≠
      ((-1 : ℝ) ^ (3 - 1) * F x y ^ (3 - 1)) • castDeg (by omega : 1 + (2 * 3 - 1) = 2 * 3)
        ((extDeriv (fun p ↦ constOfIsEmpty ℝ (T𝔼 3) (Fin 0) (F p.1 p.2))
          (x, y)).wedge (contactVolumeForm F x y)) := by
  intro F x y hbad
  have hy : y ≠ 0 := fun h ↦ by have := congrFun (congrArg WithLp.ofLp h) 0; simp [y] at this
  have hF : IsSmoothFinslerMetricOn F Set.univ := isSmoothFinslerMetric_euclidean
  have hexact := symplecticVolumeForm_eq_neg_wedge_contactVolumeForm isOpen_univ hF (by omega)
    (Set.mem_univ x) hy
  have hdet : symplecticVolumeForm F x y = coordVolumeForm 3 := by
    rw [symplecticVolumeForm_eq_det_mul isOpen_univ hF (Set.mem_univ x) hy]
    change (fundamentalMatrix (fun v : 𝔼 3 ↦ ‖v‖) y).det • coordVolumeForm 3 = _
    rw [fundamentalMatrix_norm, det_one, one_smul]
  rw [show F x y = 1 by simp [F, y]] at hexact hbad
  simp only [one_pow, mul_one, show (-1 : ℝ) ^ (3 - 1) = 1 by norm_num, one_smul] at hexact hbad
  have hzero : (2 : ℝ) • symplecticVolumeForm F x y = 0 := by
    ext v; rw [smul_apply, smul_eq_mul, two_mul]
    have h1 := congrArg (fun φ ↦ φ v) hexact; have h2 := congrArg (fun φ ↦ φ v) hbad
    rw [smul_apply, smul_eq_mul] at h1
    change symplecticVolumeForm F x y v + symplecticVolumeForm F x y v = 0; linarith
  rw [hdet] at hzero
  exact coordVolumeForm_ne_zero 3 ((smul_eq_zero.mp hzero).resolve_left (by norm_num))

end HilbertAndVolumeForms

end FinslerGeometry
